import 'dart:js_interop';

@JS('window.location.assign')
external void _assign(String url);

bool openProblemPage(String id) {
  _assign('/p/$id/');
  return true;
}
