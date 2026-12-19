# Deployment

## Purpose

Serve the web build at lean.tlatoani.net from Cloudflare.

## Requirements

### Requirement: Static-assets Worker
`wrangler.jsonc` SHALL serve `./build/web` as a single-page application on the custom
domain `lean.tlatoani.net`, with workers.dev and preview URLs off.

#### Scenario: deploy
- **WHEN** the operator runs `npm ci && npm run build && npx wrangler deploy`
- **THEN** lean.tlatoani.net serves the board

### Requirement: No automated cloud builds
The repository SHALL have no GitHub Actions; deploys are manual operator or forge steps.

#### Scenario: a push
- **WHEN** a commit is pushed
- **THEN** no cloud build starts unless Workers Builds was deliberately connected
