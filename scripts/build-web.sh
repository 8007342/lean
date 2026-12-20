#!/usr/bin/env bash
# Builds the whole site into build/site (served by wrangler.jsonc): the static pages from site/ at "/",
# and the Flutter board at /board/. Nothing else builds the app: wrangler.jsonc has no build command.
# Shape copied from 8007342/demon_attack scripts/build-web.sh.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Workers Builds may run non-production builds on other branches; only main deploys.
if [[ -n "${WORKERS_CI_BRANCH:-}" && "$WORKERS_CI_BRANCH" != "main" ]]; then
  echo "Skipping the web build: Workers Builds branch '$WORKERS_CI_BRANCH' is not production (main)." >&2
  exit 1
fi

flutter_version="$(tr -d '[:space:]' < .flutter-version)"
flutter_bin="$(command -v flutter || true)"
installed_version=""
if [[ -n "$flutter_bin" ]]; then
  installed_version="$("$flutter_bin" --version --machine | node -e 'let d="";process.stdin.on("data",c=>d+=c);process.stdin.on("end",()=>console.log(JSON.parse(d).frameworkVersion));')"
fi

if [[ "$installed_version" != "$flutter_version" ]]; then
  sdk_dir="$PWD/.cache/flutter-$flutter_version"
  if [[ ! -x "$sdk_dir/bin/flutter" ]]; then
    mkdir -p .cache
    download_dir="$(mktemp -d "$PWD/.cache/flutter-download.XXXXXX")"
    trap 'rm -rf "$download_dir"' EXIT
    git clone --depth 1 --branch "$flutter_version" https://github.com/flutter/flutter.git "$download_dir/sdk"
    mv "$download_dir/sdk" "$sdk_dir"
  fi
  flutter_bin="$sdk_dir/bin/flutter"
fi

"$flutter_bin" config --no-analytics
"$flutter_bin" pub get --enforce-lockfile
"$flutter_bin" build web --release --base-href /board/ --no-web-resources-cdn
node scripts/assemble-site.mjs
