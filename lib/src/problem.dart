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

  /// `#print axioms` shows no `sorryAx`.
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

  /// Fully qualified Lean declaration checked with `#print axioms`.
  final String? decl;
  final List<String> dependsOn;
  final String? notes;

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
  );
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
