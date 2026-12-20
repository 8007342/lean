// Joins the static site (site/) and the Flutter board (build/web, built with --base-href /board/)
// into build/site, the folder that wrangler.jsonc serves. Run by scripts/build-web.sh.
import { cpSync, existsSync, readFileSync, rmSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const at = (...p) => join(root, ...p);
for (const f of ['site/index.html', 'site/site.css', 'build/web/index.html']) {
  if (!existsSync(at(f))) throw new Error(`missing ${f}`);
}
if (!readFileSync(at('build/web/index.html'), 'utf8').includes('<base href="/board/">')) {
  throw new Error('the board was not built with --base-href /board/');
}
rmSync(at('build/site'), { recursive: true, force: true });
cpSync(at('site'), at('build/site'), { recursive: true });
cpSync(at('build/web'), at('build/site/board'), { recursive: true });
console.log('build/site: the site at /, the board at /board/');
