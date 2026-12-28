# biology-lean

biology-lean is the Lean 4 source of Biology 3.0, an open handbook of all of biology for self-learners. It builds on Mathlib. A Lean box of the handbook ties a result of a model, a step of a derivation or the correctness of an algorithm to a Lean declaration here. Lean checks the mathematics of a model. It does not check that the model describes a living thing: data and experiments do that, and the book shows them beside the box. The handbook is in [tamnd/biology-handbook](https://github.com/tamnd/biology-handbook).

## Versions

| Part | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` (file `lean-toolchain`) |
| Mathlib | tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (files `lakefile.toml` and `lake-manifest.json`) |

The Lean toolchain and the Mathlib pin are the same as in [tamnd/math3-lean](https://github.com/tamnd/math3-lean), so that a theorem of Math 3.0 and its use in Biology 3.0 refer to the same name. The pins move when math3-lean moves, in one pull request. Do not run `lake update` outside such a move: it changes all dependencies at once.

Mathlib is the only dependency. Many small Lean projects on biology exist, each on its own toolchain. The handbook cites their theorems through `external.json` and does not import them.

## Layout

The package is `Biology`. It has one library for Core and one library for each volume that has Lean.

| Library | Modules | Namespace | What it holds |
| --- | --- | --- | --- |
| `BiologyCore` | `Biology.Core`, `Biology/Core/` | `Biology` | What two or more volumes need. It imports only Lean and Mathlib |
| `C1` | `Biology.C1`, `Biology/C1/` | `Biology.C1` | C1 Cell Biology: one file for each chapter with Lean boxes, now Chapter 2 |
| `E1` | `Biology.E1`, `Biology/E1/` | `Biology.E1` | E1 Evolution: one file for each chapter with Lean boxes, now Chapters 4, 5, 6, 7 and 10, and `Witnesses.lean` with an instance of each model |
| `F4` | `Biology.F4`, `Biology/F4/` | `Biology.F4` | F4 Experiments and Statistics: one file for each chapter with Lean boxes, now Chapters 4, 8, 9, 10 and 12, and `Witnesses.lean` with an instance of each model |
| `BiologyTest` | `BiologyTest/` | `BiologyTest` | The tests: the attribute `book`, the golden fixture of `bookexport`, and a small model on the real numbers |

`volumes.json` lists all 260 volumes of the roadmap of the handbook, with their shelf, level and prerequisites. A volume gets its library `Biology.<code>` (folder `Biology/<code>/`, namespace `Biology.<code>`) with its first chapter. A volume imports only Mathlib, `Biology.Core` and the volumes that the roadmap names as its prerequisites. The libraries `Exercises` and `Solutions` come with the first volume that has exercises, as in math3-lean.

## Build

Lean builds on server3 or server4, in `~/biology/biology-lean`. Get the compiled Mathlib from the Mathlib cache first. Without the cache, Lake builds Mathlib from source, and that takes hours.

```sh
lake exe cache get
lake build
```

To run all checks in order, as CI does, run `scripts/ci.sh`.

## The link to the book

A declaration that states something from the book carries the attribute `book` with the label of the book:

```lean
/-- **Proposition (the genotype frequencies add to 1).** The numbers $p^2$, $2pq$ and $q^2$ add to
1. Assumed: two alleles with frequencies that add to 1. Not claimed: that a population has these
genotype frequencies. -/
@[book "prop:genotype-sum"]
theorem TwoAlleles.genotype_sum (a : TwoAlleles) : a.p ^ 2 + 2 * a.p * a.q + a.q ^ 2 = 1 := by
  linear_combination (a.p + a.q + 1) * a.add_eq_one
```

A label has the form `kind:slug`. The kind is one of `law`, `mod`, `def`, `der`, `thm`, `prop`, `lem`, `cor`, `alg` and `exr` (the label prefixes of the handbook for the blocks that can have a tie), and the slug has lower case letters, digits and hyphens. The attribute rejects any other form when the file is built. Only a declaration in the namespace `Biology` (or `BiologyTest`) can carry the attribute.

`lake exe bookexport` writes `book.json`. It has one entry for each tied declaration: the name, the label, the kind, the library and the volume, the module, the file and the lines, the statement as Lean prints it, the docstring, the axioms that the proof uses, and whether the proof is complete. It also gives the pins of Lean and Mathlib. The file has no time stamp, so the same commit always gives the same file. The handbook reads it to put a Lean mark after each statement with a Lean box. Each release has the `book.json` of its tag as an asset.

## Models, and what a theorem assumes

A model is a structure whose assumptions are named fields, and a theorem takes the structure as input. Each structure has an example that meets all its fields, so that no theorem is true only because its assumptions contradict each other. The docstring of each tied theorem says what is assumed and what is not claimed. `BiologyTest/Tie.lean` shows the form.

## Theorems of other projects

`external.json` lists theorems of other Lean projects that the handbook cites: the repository, the commit, the file, the name, the statement, the toolchain, the licence and the date on which we built that commit. An entry with no build date cannot appear in a book. The list is empty at this version.

## The checks

`scripts/ci.sh` runs these checks: `checkimports` before the build, and `checkaxioms` after it. Each one also runs on files that must fail, so that a check that stops working is seen at once.

`lake exe checkimports` reads the imports of each file, before any build, and compares them with the graph of volumes in `volumes.json`. A volume may import Lean, Std, Batteries, Mathlib (narrow modules, never `Mathlib` as a whole), `Biology.Core`, its own modules, and the volumes that it requires, directly or through other volumes. So a file of G2 may import G1 and C1 but not L1. Core imports no volume. The program also checks `volumes.json` itself (known shelves, known prerequisites, no cycle), and that each volume with a library block in `lakefile.toml` has a root file that imports each module of its folder.

`lake exe checkaxioms` imports the libraries and collects the axioms of each declaration of the package. It fails when a declaration uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` leaves the axiom `sorryAx`, so it fails too. The one exception is a stub in `Exercises`, which may use `sorryAx` if it carries no label.

Before the build, `scripts/ci.sh` also scans the text. It fails on an em dash or an en dash, and on `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by` and `@[extern]` in the main libraries and in `Solutions`.

## Continuous integration

The workflow `.github/workflows/ci.yml` runs `scripts/ci.sh` on a GitHub-hosted runner with the Mathlib cache. The repository is public, so no job runs on a self-hosted machine. Each pull request also gives the result of `scripts/ci.sh` on server3 or server4.

## License

Apache 2.0, as Mathlib. See [LICENSE](LICENSE).
