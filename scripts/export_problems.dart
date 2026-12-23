// Exports lean/problems.json (hand-kept metadata) to assets/problems.json
// (what the app reads), taking each problem's proof status from
// lean/check-report.json.
//
//   dart run scripts/export_problems.dart            # check with Lean first
//   dart run scripts/export_problems.dart --no-lean  # reuse the last report
//
// Only a "kernel-checked" result in that report makes a problem `proved`; see
// scripts/check_proofs.lua for what it means. A `proved` written by hand in
// lean/problems.json is an error. If any file the report was made from has
// changed since, its results are exported as `stale`, never as `proved`.
import 'dart:convert';
import 'dart:io';

Future<void> main(List<String> args) async {
  final useLean = !args.contains('--no-lean');
  final root = File.fromUri(Platform.script).parent.parent;
  final lean = '${root.path}/lean';

  if (useLean) {
    final p = await Process.start('lua', [
      '${root.path}/scripts/check_proofs.lua',
    ], mode: ProcessStartMode.inheritStdio);
    if (await p.exitCode != 0) {
      stderr.writeln('error: the proof check failed; nothing was exported');
      exit(1);
    }
  }

  final report = _readJson('$lean/check-report.json') as Map<String, dynamic>;
  final inputs = (report['inputs'] as Map).cast<String, String>();
  final meta = _readJson('$lean/problems.json') as Map<String, dynamic>;

  final List<Map<String, dynamic>> problems;
  try {
    problems = exportProblems(
      problems: (meta['problems'] as List).cast<Map<String, dynamic>>(),
      report: report,
      reviews: (_readJson('$lean/reviews.json') as List)
          .cast<Map<String, dynamic>>(),
      fresh: await _unchanged(inputs, lean),
      readLean: (path) => File('$lean/$path').readAsStringSync().trim(),
    );
  } on FormatException catch (e) {
    stderr.writeln('error: ${e.message}');
    exit(1);
  }

  final json = const JsonEncoder.withIndent('  ').convert({
    'generated': DateTime.now().toUtc().toIso8601String(),
    'problems': problems,
  });
  File('${root.path}/assets/problems.json').writeAsStringSync('$json\n');
  stdout.writeln('wrote assets/problems.json (${problems.length} problems)');
}

dynamic _readJson(String path) => jsonDecode(File(path).readAsStringSync());

/// Whether every file the report was made from still has the same SHA-256.
Future<bool> _unchanged(Map<String, String> inputs, String dir) async {
  if (inputs.isEmpty) return false;
  for (final path in inputs.keys) {
    if (!File('$dir/$path').existsSync()) return false;
  }
  final tool = Platform.isMacOS ? ['shasum', '-a', '256'] : ['sha256sum'];
  final r = await Process.run(tool.first, [
    ...tool.skip(1),
    ...inputs.keys,
  ], workingDirectory: dir);
  if (r.exitCode != 0) return false;
  final now = <String, String>{};
  for (final line in const LineSplitter().convert(r.stdout as String)) {
    final i = line.indexOf(' ');
    now[line.substring(i).trimLeft()] = line.substring(0, i);
  }
  return inputs.entries.every((e) => now[e.key] == e.value);
}

/// Applies the check report and the human reviews to the hand-kept problems.
/// Throws [FormatException] rather than guess a status.
List<Map<String, dynamic>> exportProblems({
  required List<Map<String, dynamic>> problems,
  required Map<String, dynamic> report,
  required List<Map<String, dynamic>> reviews,
  required bool fresh,
  required String Function(String path) readLean,
}) {
  final results = report['results'] as Map<String, dynamic>;
  final inputs = report['inputs'] as Map<String, dynamic>;
  return [
    for (final p in problems)
      _export(p, report, results, inputs, reviews, fresh, readLean),
  ];
}

Map<String, dynamic> _export(
  Map<String, dynamic> problem,
  Map<String, dynamic> report,
  Map<String, dynamic> results,
  Map<String, dynamic> inputs,
  List<Map<String, dynamic>> reviews,
  bool fresh,
  String Function(String path) readLean,
) {
  final q = Map<String, dynamic>.from(problem);
  final id = q['id'];
  for (final key in ['check', 'review']) {
    if (q.containsKey(key)) {
      throw FormatException('$id: "$key" may not be written by hand');
    }
  }
  if (q['status'] == 'proved') {
    throw FormatException(
      '$id: "proved" may not be written by hand; only the proof check sets it',
    );
  }
  final module = q.remove('module') as String?;
  if (module == null) return q;

  q['lean'] = readLean('LeanBoard/Proofs/$module.lean');
  final result = results[id] as Map<String, dynamic>?;
  if (fresh && result == null) {
    throw FormatException('$id: missing from lean/check-report.json');
  }
  if (fresh && (result!['decl'] != q['decl'] || result['module'] != module)) {
    throw FormatException('$id: the last check was of a different proof');
  }
  final level = fresh ? result!['level'] as String : 'stale';
  q['check'] = {
    'level': level,
    if (fresh) ...{
      'axioms': result!['axioms'],
      'reason': result['reason'],
      'toolchain': report['toolchain'],
      'mathlibRev': report['mathlibRev'],
      'checkedAt': report['checkedAt'],
    },
  };
  if (level == 'kernel-checked') q['status'] = 'proved';

  // A review counts only for the exact statement the person read, and for the
  // definitions that give it its meaning: "defs" in the entry, file to hash.
  final file = 'LeanBoard/Statements/$module.lean';
  for (final r in reviews) {
    if (!fresh || r['file'] != file || r['sha256'] != inputs[file]) continue;
    final read = r['defs'] as Map<String, dynamic>? ?? const {};
    final defs = RegExp(
      r'^import LeanBoard\.Defs\.(\w+)',
      multiLine: true,
    ).allMatches(readLean(file)).map((m) => 'LeanBoard/Defs/${m[1]}.lean');
    if (defs.every((d) => read[d] != null && read[d] == inputs[d])) {
      q['review'] = {'by': r['by'], 'date': r['date']};
    }
  }
  return q;
}
