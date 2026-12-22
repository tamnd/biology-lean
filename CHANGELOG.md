# Changelog

All notable changes to biology-lean are in this file. The versions follow the milestones of the handbook.

## Unreleased

### Added

- The library `C1` with Chapter 2, why cells are small: the surface over the volume of a sphere, of a cube and of a body of any shape that grows; the mean square displacement of a random walk of independent steps; the crossing time; and the largest round cell that diffusion can feed.

## v0.1.0 (2026-12-22)

### Added

- The package `Biology` on Lean v4.36.0 and Mathlib v4.36.0, with the library `BiologyCore`. The structure and the tools come from [tamnd/physics3-lean](https://github.com/tamnd/physics3-lean) (Apache 2.0), without Physlib.
- The attribute `@[book "kind:slug"]`, which ties a declaration to a label of the handbook.
- `lake exe bookexport`, which writes `book.json`; `lake exe checkaxioms`; and `lake exe checkimports` with the graph of the 260 volumes in `volumes.json`.
- `external.json`, the list of cited theorems of other projects. It is empty.
- Tests of the attribute, golden files of `bookexport`, and `BiologyTest/Tie.lean`, a small model of two alleles that shows how a model and its theorem are written.
- `scripts/ci.sh`, which runs all checks, and the CI workflow.
- The release workflow. For each tag it writes `book.json` from a clean checkout and attaches it to the release.
