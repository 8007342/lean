import 'dart:math' as math;
import 'dart:ui';

import 'package:flame/game.dart';

import 'problem.dart';

Color statusColor(ProblemStatus s) => switch (s) {
  ProblemStatus.open => const Color(0xFF9E9E9E),
  ProblemStatus.statement => const Color(0xFF42A5F5),
  ProblemStatus.partial => const Color(0xFFFFB300),
  ProblemStatus.proved => const Color(0xFF66BB6A),
};

/// Pure layout: Mathlib at the centre, problems on a ring, edges from
/// `dependsOn` (or to the root when a problem has no dependencies).
class GraphLayout {
  GraphLayout(this.problems, Size size) {
    final c = Offset(size.width / 2, size.height / 2);
    final r = math.max(0.0, math.min(size.width, size.height) / 2 - 18);
    positions['mathlib'] = c;
    for (var i = 0; i < problems.length; i++) {
      final a = -math.pi / 2 + 2 * math.pi * i / math.max(1, problems.length);
      positions[problems[i].id] = c + Offset(math.cos(a), math.sin(a)) * r;
    }
    for (final p in problems) {
      final deps = p.dependsOn.where(positions.containsKey).toList();
      for (final d in deps.isEmpty ? ['mathlib'] : deps) {
        edges.add((d, p.id));
      }
    }
  }

  final List<Problem> problems;
  final Map<String, Offset> positions = {};
  final List<(String, String)> edges = [];
}

/// A small Flame scene: the dependency graph, with pulses travelling from
/// Mathlib towards each problem; proved problems glow steadily.
class ProofGraphGame extends FlameGame {
  ProofGraphGame(this.problems);

  final List<Problem> problems;
  double _t = 0;
  GraphLayout? _layout;

  @override
  Color backgroundColor() => const Color(0xFF101418);

  @override
  void onGameResize(Vector2 size) {
    super.onGameResize(size);
    _layout = GraphLayout(problems, Size(size.x, size.y));
  }

  @override
  void update(double dt) {
    super.update(dt);
    _t += dt;
  }

  @override
  void render(Canvas canvas) {
    super.render(canvas);
    final layout = _layout;
    if (layout == null) return;
    final byId = {for (final p in problems) p.id: p};
    final edgePaint = Paint()
      ..color = const Color(0x55FFFFFF)
      ..strokeWidth = 1.5;
    for (final (from, to) in layout.edges) {
      final a = layout.positions[from]!, b = layout.positions[to]!;
      canvas.drawLine(a, b, edgePaint);
      final p = byId[to]!;
      final phase = (_t * 0.5 + to.hashCode % 100 / 100) % 1.0;
      canvas.drawCircle(
        Offset.lerp(a, b, phase)!,
        2.5,
        Paint()..color = statusColor(p.status),
      );
    }
    canvas.drawCircle(
      layout.positions['mathlib']!,
      12,
      Paint()..color = const Color(0xFFE0E0E0),
    );
    for (final p in problems) {
      final glow = p.status == ProblemStatus.proved
          ? 1.0
          : 0.6 + 0.4 * math.sin(_t * 2 + p.id.hashCode);
      canvas.drawCircle(
        layout.positions[p.id]!,
        8,
        Paint()..color = statusColor(p.status).withValues(alpha: glow),
      );
    }
  }
}
