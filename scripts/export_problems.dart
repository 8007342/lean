// Exports lean/problems.json (hand-kept metadata) to assets/problems.json
// (what the app reads), checking each problem's `decl` with `#print axioms`.
//
//   dart run scripts/export_problems.dart            # check axioms with lake
//   dart run scripts/export_problems.dart --no-lean  # metadata only
//
// A declaration whose axioms do not include `sorryAx` is marked `proved`.
// One that depends on `sorryAx` keeps its declared status (statement or
// partial), never `proved`. Without `--no-lean` a missing `lake`, a failed
// build or a declaration missing from the output is an error: the export
// never guesses a status.
import 'dart:convert';
import 'dart:io';

Future<void> main(List<String> args) async {
  final useLean = !args.contains('--no-lean');
  final root = File.fromUri(Platform.script).parent.parent;
  final leanDir = Directory('${root.path}/lean');
  final meta = jsonDecode(
    File('${leanDir.path}/problems.json').readAsStringSync(),
  ) as Map<String, dynamic>;
  final problems = (meta['problems'] as List).cast<Map<String, dynamic>>();

  final decls = [
    for (final p in problems)
      if (p['decl'] != null) p['decl'] as String,
  ];
  final axioms = useLean && decls.isNotEmpty
      ? await printAxioms(leanDir, decls)
      : <String, List<String>>{};

  final out = <Map<String, dynamic>>[];
  for (final p in problems) {
    final q = Map<String, dynamic>.from(p);
    final file = q.remove('leanFile') as String?;
    if (file != null) {
      q['lean'] = File('${leanDir.path}/$file').readAsStringSync().trim();
    }
    final decl = q['decl'] as String?;
    if (useLean && decl != null) {
      final ax = axioms[decl];
      if (ax == null) {
        stderr.writeln('error: no #print axioms output for $decl');
        exit(1);
      }
      q['axioms'] = ax;
      if (!ax.contains('sorryAx')) q['status'] = 'proved';
    }
    out.add(q);
  }

  final json = const JsonEncoder.withIndent('  ').convert({
    'generated': DateTime.now().toUtc().toIso8601String(),
    'axiomsChecked': useLean,
    'problems': out,
  });
  File('${root.path}/assets/problems.json').writeAsStringSync('$json\n');
  stdout.writeln(
    'wrote assets/problems.json (${out.length} problems, '
    'axioms ${useLean ? 'checked' : 'NOT checked'})',
  );
}

/// Runs `lake env lean` on a generated file of `#print axioms` commands and
/// returns decl -> axioms.
Future<Map<String, List<String>>> printAxioms(
  Directory leanDir,
  List<String> decls,
) async {
  final dir = Directory('${leanDir.path}/.lake/export')
    ..createSync(recursive: true);
  final check = File('${dir.path}/PrintAxioms.lean');
  check.writeAsStringSync(
    ['import LeanBoard', for (final d in decls) '#print axioms $d'].join('\n'),
  );

  final r = await Process.run('lake', [
    'env',
    'lean',
    check.path,
  ], workingDirectory: leanDir.path);
  if (r.exitCode != 0) {
    stderr.writeln(
      'error: lake env lean failed (exit ${r.exitCode}). '
      'Run `lake exe cache get && lake build` in lean/ first, '
      'or pass --no-lean.\n${r.stdout}${r.stderr}',
    );
    exit(1);
  }
  return parseAxioms(r.stdout as String);
}

/// Parses Lean's `#print axioms` messages:
///   'A.b' depends on axioms: [propext, sorryAx]
///   'A.b' does not depend on any axioms
Map<String, List<String>> parseAxioms(String output) {
  final res = <String, List<String>>{};
  final dep = RegExp(
    r"'([^']+)' depends on axioms: \[([^\]]*)\]",
    dotAll: true,
  );
  final none = RegExp(r"'([^']+)' does not depend on any axioms");
  for (final m in dep.allMatches(output)) {
    res[m[1]!] = m[2]!
        .split(',')
        .map((s) => s.trim())
        .where((s) => s.isNotEmpty)
        .toList();
  }
  for (final m in none.allMatches(output)) {
    res[m[1]!] = const [];
  }
  return res;
}
