/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Lean.Elab.Command

/-!
# The attribute `book`

`@[book "thm:mendel-ratio"]` ties a declaration to a label of the handbook. The label has
the form `kind:slug`. The kind is one of `law`, `mod`, `def`, `der`, `thm`, `prop`, `lem`, `cor`,
`alg` and `exr`: the label prefixes of the handbook for the blocks that can have a tie. The slug
has lower case letters, digits and hyphens, as `mendel-ratio`.

The attribute is a parametric attribute: an environment extension that stores one label for each
declaration and exports it with the module. The program `lake exe bookexport` reads the labels of
all imported modules and writes `book.json`.

An attribute that `initialize` registers works in the modules that import this module, not in this
module itself. So each volume imports `Biology.Core`, and the tests are in `BiologyTest`.
-/

namespace Biology

open Lean

namespace Book

/-- The kinds of label, the part before the colon. -/
def labelKinds : List String :=
  ["law", "mod", "def", "der", "thm", "prop", "lem", "cor", "alg", "exr"]

/-- A slug is not empty, has only lower case ASCII letters, digits and hyphens, and does not
start or end with a hyphen. -/
def isSlug (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c.isLower || c.isDigit || c == '-') &&
    !s.startsWith "-" && !s.endsWith "-"

/-- A label is `kind:slug`, with a kind of `labelKinds`. -/
def isLabel (s : String) : Bool :=
  match s.splitOn ":" with
  | [k, slug] => labelKinds.contains k && isSlug slug
  | _ => false

/-- The namespaces whose declarations may carry `@[book]`: `Biology` for the libraries and
`BiologyTest` for the tests. -/
def mayCarryLabel (decl : Name) : Bool :=
  (`Biology).isPrefixOf decl || (`BiologyTest).isPrefixOf decl

/-- Reads the label of a `book` attribute and checks its form. -/
def getLabel (stx : Syntax) : AttrM String := do
  let some s := stx[1].isStrLit?
    | throwErrorAt stx "expected a label in quotes, as `@[book \"thm:mendel-ratio\"]`"
  unless isLabel s do
    throwErrorAt stx[1] "`{s}` is not a book label: write `kind:slug`, with a kind of \
      {", ".intercalate labelKinds} and a slug of lower case letters, digits and hyphens"
  return s

/-- The axioms that the main libraries may use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module that holds the declaration `n`, for a declaration of an imported module. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun idx => env.header.moduleNames[idx.toNat]!

/-- The place of a module in the package: its library and its volume. The library is
`BiologyCore`, the code of a volume, `Exercises`, `Solutions` or `BiologyTest`. The volume is the
code of the volume, also for exercises and solutions, or empty. A module outside the package
gives `none`. -/
def placeOf (m : Name) : Option (String × String) :=
  match m.components.map (·.toString) with
  | ["Biology", "Exercises"] => some ("Exercises", "")
  | ["Biology", "Solutions"] => some ("Solutions", "")
  | "Biology" :: "Exercises" :: v :: _ => some ("Exercises", v)
  | "Biology" :: "Solutions" :: v :: _ => some ("Solutions", v)
  | "Biology" :: "Core" :: _ => some ("BiologyCore", "")
  | "Biology" :: v :: _ => some (v, v)
  | "BiologyTest" :: _ => some ("BiologyTest", "")
  | _ => none

end Book

/-- `@[book "thm:mendel-ratio"]` ties a declaration to a label of the handbook. -/
syntax (name := book) "book " str : attr

/-- The labels of the declarations that carry `@[book]`. -/
initialize bookAttr : ParametricAttribute String ←
  registerParametricAttribute {
    name := `book
    descr := "ties a declaration to a label of the Biology 3.0 handbook"
    getParam := fun decl stx => do
      unless Book.mayCarryLabel decl do
        throwError "only a declaration in the namespace `Biology` can carry `@[book]`"
      Book.getLabel stx }

end Biology
