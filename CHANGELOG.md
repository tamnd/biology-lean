# Changelog

All notable changes to biology-lean are in this file. The versions follow the milestones of the handbook.

## Unreleased

## v0.11.0 (2026-12-29)

This release has the library of Volume E1 Evolution. Each statement was compared with the text of the volume on the main branch of the handbook.

### Added

- The library `E1` with five chapters: the chance that a culture has no mutant, and its limit (Chapter 4); the ratio of two clones under selection, and the share of the fitter clone, which tends to 1 (Chapter 5); the change of an allele share under selection, the Price equation and the breeder's equation (Chapter 6); the mean share of a neutral variant and the fall of variety under random draws (Chapter 7); and the ratio of a clone to the sexual females, which doubles in each generation, so it is the ratio at the start times 2^t after t generations (Chapter 10). `Biology.E1.Witnesses` makes an instance of each model.

## v0.10.0 (2026-12-28)

This release has the first two volume libraries, C1 and F4. The version follows the milestone of the handbook, so it goes from v0.1.0 to v0.10.0.

### Added

- The library `C1` with Chapter 2, why cells are small: the surface over the volume of a sphere, of a cube and of a body of any shape that grows; the mean square displacement of a random walk of independent steps; the crossing time; and the largest round cell that diffusion can feed.
- The library `F4` with five chapters: the variance of a mean of looks at one unit (Chapter 4); the variance of a mean of independent measurements and the standard error (Chapter 8); the p value of the permutation test (Chapter 9); its rate of false alarms, which is at most the line when the labels are exchangeable (Chapter 10); and the chi-square statistic, which for two groups is the square of the standardised count (Chapter 12). `Biology.F4.Witnesses` makes an instance of each model from tosses of a fair coin.

## v0.1.0 (2026-12-22)

### Added

- The package `Biology` on Lean v4.36.0 and Mathlib v4.36.0, with the library `BiologyCore`. The structure and the tools come from [tamnd/physics3-lean](https://github.com/tamnd/physics3-lean) (Apache 2.0), without Physlib.
- The attribute `@[book "kind:slug"]`, which ties a declaration to a label of the handbook.
- `lake exe bookexport`, which writes `book.json`; `lake exe checkaxioms`; and `lake exe checkimports` with the graph of the 260 volumes in `volumes.json`.
- `external.json`, the list of cited theorems of other projects. It is empty.
- Tests of the attribute, golden files of `bookexport`, and `BiologyTest/Tie.lean`, a small model of two alleles that shows how a model and its theorem are written.
- `scripts/ci.sh`, which runs all checks, and the CI workflow.
- The release workflow. For each tag it writes `book.json` from a clean checkout and attaches it to the release.
