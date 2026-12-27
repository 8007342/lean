import 'dart:convert';
import 'dart:io';

import 'package:flutter/material.dart';
import 'package:flutter_math_fork/flutter_math.dart';
import 'package:flutter_test/flutter_test.dart';
import 'package:lean_board/main.dart';
import 'package:lean_board/src/problem.dart';
import 'package:lean_board/src/proof_graph.dart';

import '../scripts/export_problems.dart' show exportProblems;

Board loadAsset() => Board.fromJson(
  jsonDecode(File('assets/problems.json').readAsStringSync())
      as Map<String, dynamic>,
);

void main() {
  test('assets/problems.json parses and lists the first problems', () {
    final board = loadAsset();
    final ids = board.problems.map((p) => p.id).toSet();
    expect(
      ids,
      containsAll([
        'erdos-1084-easy-upper-d2',
        'erdos-889-v0-gt-1',
        'erdos-269-infinite',
        'mathlib-sperner',
        'erdos-835',
      ]),
    );
    expect(ids.length, board.problems.length, reason: 'ids are unique');
    for (final p in board.problems) {
      expect(p.lean, isNotEmpty, reason: p.id);
    }
  });

  test('unknown status is rejected', () {
    expect(() => ProblemStatus.parse('done'), throwsFormatException);
  });

  group('export', () {
    const file = 'LeanBoard/Statements/X.lean';
    Map<String, dynamic> export({
      Map<String, dynamic> problem = const {'module': 'X'},
      String level = 'kernel-checked',
      bool fresh = true,
      List<Map<String, dynamic>> reviews = const [],
      String source = 'theorem x',
    }) => exportProblems(
      problems: [
        {'id': 'x', 'status': 'statement', 'decl': 'D.x', ...problem},
      ],
      report: {
        'inputs': {file: 'abc', 'LeanBoard/Defs/D.lean': 'def'},
        'results': {
          'x': {
            'decl': 'D.x',
            'module': 'X',
            'level': level,
            'axioms': <String>[],
            'reason': '',
          },
        },
      },
      reviews: reviews,
      fresh: fresh,
      readLean: (_) => source,
    ).single;

    test('only a kernel-checked result is proved', () {
      expect(export()['status'], 'proved');
      for (final l in ['has-sorry', 'extra-axioms', 'rejected']) {
        expect(export(level: l)['status'], 'statement', reason: l);
      }
    });

    test('a stale report proves nothing', () {
      final p = export(fresh: false);
      expect(p['status'], 'statement');
      expect((p['check'] as Map)['level'], 'stale');
    });

    test('hand-written results are refused', () {
      for (final p in <Map<String, dynamic>>[
        {'status': 'proved'},
        {'status': 'proved', 'module': 'X'},
        {
          'check': {'level': 'kernel-checked'},
        },
        {
          'review': {'by': 'x', 'date': 'y'},
        },
      ]) {
        expect(() => export(problem: p), throwsFormatException, reason: '$p');
      }
    });

    test('a problem missing from the report is refused', () {
      expect(
        () => export(problem: {'module': 'X', 'id': 'y'}),
        throwsFormatException,
      );
    });

    test('an entry pointed at another proof is refused', () {
      for (final p in [
        {'module': 'Y'},
        {'module': 'X', 'decl': 'D.y'},
      ]) {
        expect(() => export(problem: p), throwsFormatException, reason: '$p');
      }
    });

    test('a review counts only for the same statement file', () {
      Map<String, dynamic> review(String sha) => {
        'file': file,
        'sha256': sha,
        'by': 'A person',
        'date': '2026-12-20',
      };
      expect(export(reviews: [review('abc')])['review'], isNotNull);
      expect(export(reviews: [review('old')])['review'], isNull);
      expect(export()['review'], isNull);
    });

    test('a review counts only with the definitions the person read', () {
      Map<String, dynamic>? read(Map<String, String>? defs) => export(
        source: 'import LeanBoard.Defs.D\n',
        reviews: [
          {
            'file': file,
            'sha256': 'abc',
            'by': 'A person',
            'date': '2026-12-20',
            'defs': ?defs,
          },
        ],
      )['review'];
      expect(read({'LeanBoard/Defs/D.lean': 'def'}), isNotNull);
      expect(read({'LeanBoard/Defs/D.lean': 'old'}), isNull);
      expect(read(null), isNull);
    });
  });

  testWidgets(
    'a checked problem says how, and that no human has proof-read it',
    (t) async {
      await t.pumpWidget(LeanBoardApp(board: loadAsset()));
      await t.tap(find.textContaining('Example: the primes'));
      await t.pumpAndSettle();
      expect(find.textContaining('Checked here by the Lean kernel'), findsOne);
      expect(find.textContaining('No human has proof-read'), findsOne);
    },
  );

  test('graph layout places every problem and the Mathlib root', () {
    final board = loadAsset();
    final l = GraphLayout(board.problems, const Size(360, 200));
    expect(l.positions.length, board.problems.length + 1);
    expect(l.edges.length, board.problems.length);
    for (final o in l.positions.values) {
      expect(o.dx, inInclusiveRange(0, 360));
      expect(o.dy, inInclusiveRange(0, 200));
    }
  });

  testWidgets('board lists problems; detail renders LaTeX and Lean', (t) async {
    t.view.physicalSize = const Size(390, 844);
    t.view.devicePixelRatio = 1;
    addTearDown(t.view.reset);
    await t.pumpWidget(LeanBoardApp(board: loadAsset()));
    expect(find.text('Lean progress board'), findsOneWidget);
    await t.scrollUntilVisible(find.textContaining('Erdős 835'), 200);
    await t.ensureVisible(find.textContaining('Erdős 835')); // built is not yet in view: the list grows
    await t.pumpAndSettle();
    await t.tap(find.textContaining('Erdős 835'));
    await t.pumpAndSettle();
    expect(find.byType(Math), findsOneWidget);
    expect(find.byKey(const Key('lean-code')), findsOneWidget);
    // The licence is below the Lean code, which is built only when scrolled to.
    await t.dragUntilVisible(
      find.textContaining('Licence: Apache-2.0'),
      find.byType(ListView),
      const Offset(0, -300),
    );
    expect(find.textContaining('Licence: Apache-2.0'), findsOneWidget);
  });
}
