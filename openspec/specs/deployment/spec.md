# Deployment

## Purpose

Serve the web build at lean.tlatoani.net from Cloudflare.

## Requirements

### Requirement: Static-assets Worker
`wrangler.jsonc` SHALL serve `./build/web` as a single-page application on the custom
domain `lean.tlatoani.net`, with workers.dev and preview URLs off.

#### Scenario: an unknown address
- **WHEN** a visitor opens an address with no file behind it
- **THEN** lean.tlatoani.net serves the board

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
Generated problem pages SHALL be committed, so that the deploy build needs neither Lean nor git history.

#### Scenario: an outdated page
- **WHEN** a page no longer matches its sources
- **THEN** the page check fails before a release
