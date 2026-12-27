import 'dart:convert';
import 'dart:io';

import 'package:flutter_math_fork/flutter_math.dart';
import 'package:flutter_test/flutter_test.dart';

/// The board shows the raw LaTeX if it cannot read a formula. That must not happen without notice.
void main() {
  test('the board can read the formula of every problem', () {
    final problems =
        (jsonDecode(File('assets/problems.json').readAsStringSync())
                as Map<String, dynamic>)['problems']
            as List<dynamic>;
    expect(problems, isNotEmpty);
    for (final p in problems.cast<Map<String, dynamic>>()) {
      final formula = Math.tex(p['latex'] as String);
      expect(formula.parseError, isNull, reason: '${p['id']}');
      expect(formula.ast, isNotNull, reason: '${p['id']}');
    }
    // The test can fail: this is not LaTeX.
    expect(Math.tex(r'\frac{1').parseError, isNotNull);
  });
}
