/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Biology.Core

/-!
# A tie to a statement on the real numbers

This module checks that the package builds on Mathlib, and it shows the form of a model: a
structure with its assumptions as named fields, an example that meets them, and a theorem that
takes the structure as input. The golden file `tests/golden/tie.json` holds the expected output of
`lake exe bookexport --no-git --out build/tie.json BiologyTest.Tie`, and
`lake exe checkaxioms BiologyTest.Tie` finds no `sorry` and no new axiom.
-/

namespace BiologyTest

/-- **Model (two alleles).** A gene has two alleles, with the frequencies $p$ and $q$ in the
population. Neither is negative, and together they are 1. -/
@[book "mod:two-alleles"]
structure TwoAlleles where
  /-- The frequency of the first allele. -/
  p : ℝ
  /-- The frequency of the second allele. -/
  q : ℝ
  p_nonneg : 0 ≤ p
  q_nonneg : 0 ≤ q
  add_eq_one : p + q = 1

/-- A witness: a population where all copies are the first allele meets the assumptions. -/
example : TwoAlleles := ⟨1, 0, zero_le_one, le_rfl, add_zero 1⟩

/-- **Proposition (the genotype frequencies add to 1).** The numbers $p^2$, $2pq$ and $q^2$ add to
1. Assumed: two alleles with frequencies that add to 1. Not claimed: that a population has these
genotype frequencies. -/
@[book "prop:genotype-sum"]
theorem TwoAlleles.genotype_sum (a : TwoAlleles) : a.p ^ 2 + 2 * a.p * a.q + a.q ^ 2 = 1 := by
  linear_combination (a.p + a.q + 1) * a.add_eq_one

end BiologyTest
