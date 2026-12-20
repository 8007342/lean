# Deployment

## Purpose

Serve the site and the board at lean.tlatoani.net from Cloudflare.

## Requirements

### Requirement: Static-assets Worker
`wrangler.jsonc` SHALL serve `./build/site` on the custom domain `lean.tlatoani.net`, with
workers.dev and preview URLs off. `build/site` holds the static site (`site/`) at `/` and the
Flutter board at `/board/`. `wrangler.jsonc` SHALL have no build command, so that the app is built
once per deploy, by `npm run build`.

#### Scenario: an unknown address
- **WHEN** a visitor opens an address with no file behind it
- **THEN** lean.tlatoani.net serves the static page "Page not found"

### Requirement: Releases come from main
A push to `main` SHALL deploy the site through Cloudflare Workers Builds. Pushes to other branches SHALL
NOT deploy. The repository SHALL have no GitHub Actions.

#### Scenario: a release
- **WHEN** `dev` is merged into `main` and pushed
- **THEN** Workers Builds builds that commit and lean.tlatoani.net serves it

#### Scenario: a work branch
- **WHEN** a commit is pushed to `dev` or a work branch
- **THEN** the public site does not change

### Requirement: Problem pages are committed
Generated pages (`site/index.html`, `site/p`, `site/millennium`, `site/centilean`, `site/problems`, `site/blob`, `site/404.html`) SHALL be committed, so that the deploy build needs neither Lean nor git history.

#### Scenario: an outdated page
- **WHEN** a page no longer matches its sources
- **THEN** the page check fails before a release
