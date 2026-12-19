import 'dart:convert';

import 'package:flutter/material.dart';
import 'package:flutter/services.dart';

import 'src/board_page.dart';
import 'src/problem.dart';

void main() => runApp(const LeanBoardApp());

class LeanBoardApp extends StatelessWidget {
  const LeanBoardApp({super.key, this.board});

  /// Injected by tests; otherwise loaded from assets/problems.json.
  final Board? board;

  @override
  Widget build(BuildContext context) => MaterialApp(
    title: 'Lean progress board',
    theme: ThemeData(
      colorSchemeSeed: const Color(0xFF42A5F5),
      brightness: Brightness.dark,
    ),
    home: board != null
        ? BoardPage(board: board!, showGraph: false)
        : FutureBuilder<Board>(
            future: rootBundle
                .loadString('assets/problems.json')
                .then(
                  (s) => Board.fromJson(jsonDecode(s) as Map<String, dynamic>),
                ),
            builder: (context, snap) {
              if (snap.hasError) {
                return Scaffold(body: Center(child: Text('${snap.error}')));
              }
              if (!snap.hasData) {
                return const Scaffold(
                  body: Center(child: CircularProgressIndicator()),
                );
              }
              return BoardPage(board: snap.data!);
            },
          ),
  );
}
