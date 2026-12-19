import 'dart:convert';
import 'dart:io';

import 'package:flutter/material.dart';
import 'package:flutter_math_fork/flutter_math.dart';
import 'package:flutter_test/flutter_test.dart';
import 'package:lean_board/main.dart';
import 'package:lean_board/src/problem.dart';
import 'package:lean_board/src/proof_graph.dart';

import '../scripts/export_problems.dart' show parseAxioms;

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

  test('parseAxioms reads both #print axioms forms', () {
    final ax = parseAxioms(
      "'A.x' depends on axioms: [propext, sorryAx]\n"
      "'A.y' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
      "'A.z' does not depend on any axioms\n",
    );
    expect(ax['A.x'], ['propext', 'sorryAx']);
    expect(ax['A.y'], ['propext', 'Classical.choice', 'Quot.sound']);
    expect(ax['A.z'], isEmpty);
  });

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
    await t.tap(find.textContaining('Erdős 835'));
    await t.pumpAndSettle();
    expect(find.byType(Math), findsOneWidget);
    expect(find.byKey(const Key('lean-code')), findsOneWidget);
    expect(find.textContaining('Apache-2.0'), findsOneWidget);
  });
}
