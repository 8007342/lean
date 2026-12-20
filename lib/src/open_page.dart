/// Opens a problem's static page (`/p/<id>/`, written by
/// `scripts/build-pages.mjs`) on the web. Returns false elsewhere.
library;

export 'open_page_other.dart' if (dart.library.js_interop) 'open_page_web.dart';
