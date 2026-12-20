/// A problem on the progress board, as exported to `assets/problems.json`
/// by `scripts/export_problems.dart`.
library;

enum ProblemStatus {
  /// Known problem, no Lean statement yet.
  open('open', 'Open'),

  /// Lean statement exists (here or upstream); proof is `sorry`.
  statement('statement', 'Statement formalized'),

  /// Some lemmas proved, main theorem still depends on `sorryAx`.
  partial('partial', 'Partial'),

  /// Kernel-checked here against the trusted statement, with only the standard
  /// axioms (`scripts/check_proofs.lua`).
  proved('proved', 'Proved');

  const ProblemStatus(this.id, this.label);
  final String id;
  final String label;

  static ProblemStatus parse(String id) => ProblemStatus.values.firstWhere(
    (s) => s.id == id,
    orElse: () => throw FormatException('unknown status "$id"'),
  );
}

class Problem {
  const Problem({
    required this.id,
    required this.title,
    required this.status,
    required this.latex,
    required this.lean,
    required this.source,
    this.sourceUrl,
    this.licence,
    this.decl,
    this.dependsOn = const [],
    this.notes,
    this.check,
    this.review,
  });

  final String id;
  final String title;
  final ProblemStatus status;

  /// Informal statement, LaTeX (rendered with flutter_math_fork).
  final String latex;

  /// Lean source of the statement, shown in a code view.
  final String lean;
  final String source;
  final String? sourceUrl;
  final String? licence;

  /// Fully qualified Lean declaration the proof check looks at.
  final String? decl;
  final List<String> dependsOn;
  final String? notes;

  /// Result of this project's own proof check; null when there is no Lean here.
  final ProofCheck? check;

  /// The person who compared the Lean statement with its source, if anyone has.
  final ({String by, String date})? review;

  factory Problem.fromJson(Map<String, dynamic> j) => Problem(
    id: j['id'] as String,
    title: j['title'] as String,
    status: ProblemStatus.parse(j['status'] as String),
    latex: j['latex'] as String,
    lean: j['lean'] as String? ?? '',
    source: j['source'] as String,
    sourceUrl: j['sourceUrl'] as String?,
    licence: j['licence'] as String?,
    decl: j['decl'] as String?,
    dependsOn: (j['dependsOn'] as List?)?.cast<String>() ?? const [],
    notes: j['notes'] as String?,
    check: switch (j['check']) {
      final Map<String, dynamic> c => ProofCheck.fromJson(c),
      _ => null,
    },
    review: switch (j['review']) {
      {'by': final String by, 'date': final String date} => (
        by: by,
        date: date,
      ),
      _ => null,
    },
  );
}

class ProofCheck {
  const ProofCheck({
    required this.level,
    this.axioms = const [],
    this.reason = '',
    this.toolchain,
    this.checkedAt,
  });

  final String level;
  final List<String> axioms;
  final String reason;
  final String? toolchain;
  final String? checkedAt;

  factory ProofCheck.fromJson(Map<String, dynamic> j) => ProofCheck(
    level: j['level'] as String,
    axioms: (j['axioms'] as List?)?.cast<String>() ?? const [],
    reason: j['reason'] as String? ?? '',
    toolchain: j['toolchain'] as String?,
    checkedAt: j['checkedAt'] as String?,
  );

  /// One plain sentence for the problem page.
  String get summary => switch (level) {
    'kernel-checked' =>
      'Checked here by the Lean kernel'
          '${toolchain == null ? '' : ' (${toolchain!.split(':').last})'}'
          '${checkedAt == null ? '' : ' on ${checkedAt!.split('T').first}'}.',
    'has-sorry' => 'Not proved yet: the proof still has gaps (sorry).',
    'extra-axioms' =>
      'Not counted as proved: it relies on extra axioms (${axioms.join(', ')}).',
    'stale' => 'Needs a new check: its files changed since the last one.',
    _ => 'Not counted as proved: $reason.',
  };
}

class Board {
  const Board({required this.generated, required this.problems});
  final String generated;
  final List<Problem> problems;

  factory Board.fromJson(Map<String, dynamic> j) => Board(
    generated: j['generated'] as String? ?? '',
    problems: (j['problems'] as List)
        .map((e) => Problem.fromJson(e as Map<String, dynamic>))
        .toList(),
  );

  Map<ProblemStatus, int> get counts => {
    for (final s in ProblemStatus.values)
      s: problems.where((p) => p.status == s).length,
  };
}
