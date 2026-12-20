import 'package:flame/game.dart';
import 'package:flutter/material.dart';
import 'package:flutter_math_fork/flutter_math.dart';

import 'open_page.dart';
import 'problem.dart';
import 'proof_graph.dart';

class BoardPage extends StatelessWidget {
  const BoardPage({super.key, required this.board, this.showGraph = true});

  final Board board;

  /// Tests turn the Flame scene off (it never settles: it animates forever).
  final bool showGraph;

  @override
  Widget build(BuildContext context) {
    final counts = board.counts;
    return Scaffold(
      appBar: AppBar(title: const Text('Lean progress board')),
      body: ListView(
        children: [
          if (showGraph)
            SizedBox(
              height: 200,
              child: GameWidget(game: ProofGraphGame(board.problems)),
            ),
          Padding(
            padding: const EdgeInsets.all(12),
            child: Wrap(
              spacing: 8,
              runSpacing: 4,
              children: [
                for (final s in ProblemStatus.values)
                  Chip(
                    avatar: CircleAvatar(backgroundColor: statusColor(s)),
                    label: Text('${s.label}: ${counts[s]}'),
                  ),
              ],
            ),
          ),
          for (final p in board.problems) ProblemTile(problem: p),
          if (board.generated.isNotEmpty)
            Padding(
              padding: const EdgeInsets.all(12),
              child: Text(
                'Data generated ${board.generated}',
                style: Theme.of(context).textTheme.bodySmall,
              ),
            ),
        ],
      ),
    );
  }
}

class ProblemTile extends StatelessWidget {
  const ProblemTile({super.key, required this.problem});
  final Problem problem;

  @override
  Widget build(BuildContext context) => ListTile(
    leading: CircleAvatar(backgroundColor: statusColor(problem.status)),
    title: Text(problem.title),
    subtitle: Text('${problem.status.label} · ${problem.source}'),
    onTap: () {
      if (openProblemPage(problem.id)) return;
      Navigator.of(context).push(
        MaterialPageRoute<void>(builder: (_) => ProblemPage(problem: problem)),
      );
    },
  );
}

class ProblemPage extends StatelessWidget {
  const ProblemPage({super.key, required this.problem});
  final Problem problem;

  @override
  Widget build(BuildContext context) {
    final text = Theme.of(context).textTheme;
    return Scaffold(
      appBar: AppBar(title: Text(problem.title)),
      body: ListView(
        padding: const EdgeInsets.all(16),
        children: [
          Text(problem.status.label, style: text.labelLarge),
          if (problem.check case final check?) ...[
            const SizedBox(height: 4),
            Text(check.summary, style: text.bodySmall),
            Text(
              problem.review == null
                  ? 'No human has proof-read the Lean statement yet.'
                  : 'Lean statement reviewed by ${problem.review!.by} '
                        'on ${problem.review!.date}.',
              style: text.bodySmall,
            ),
          ],
          const SizedBox(height: 12),
          SingleChildScrollView(
            scrollDirection: Axis.horizontal,
            child: Math.tex(
              problem.latex,
              mathStyle: MathStyle.text,
              textStyle: text.bodyLarge,
              onErrorFallback: (e) => Text(problem.latex),
            ),
          ),
          const SizedBox(height: 16),
          Text('Lean', style: text.titleSmall),
          const SizedBox(height: 4),
          Container(
            key: const Key('lean-code'),
            padding: const EdgeInsets.all(12),
            color: const Color(0xFF1E1E1E),
            child: SingleChildScrollView(
              scrollDirection: Axis.horizontal,
              child: SelectableText(
                problem.lean,
                style: const TextStyle(
                  fontFamily: 'monospace',
                  color: Color(0xFFD4D4D4),
                  fontSize: 13,
                ),
              ),
            ),
          ),
          const SizedBox(height: 16),
          Text('Source: ${problem.source}', style: text.bodySmall),
          if (problem.sourceUrl != null)
            SelectableText(problem.sourceUrl!, style: text.bodySmall),
          if (problem.licence != null)
            Text('Licence: ${problem.licence}', style: text.bodySmall),
          if (problem.notes != null) ...[
            const SizedBox(height: 8),
            Text(problem.notes!, style: text.bodyMedium),
          ],
        ],
      ),
    );
  }
}
