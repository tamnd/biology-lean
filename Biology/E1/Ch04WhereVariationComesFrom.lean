/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Biology.Core

/-!
# E1 Chapter 4: Where variation comes from

This module states and proves the Lean box of Chapter 4 of the volume E1.

* When each of `N` cells mutates on its own with the chance `m / N`, the chance that the culture has
  no mutant is `(1 - m / N) ^ N`. It tends to `exp (-m)` when the number of cells grows.

Lean checks this model. That mutations to resistance arise before the cells meet the phage is the
result of the experiment of Luria and Delbrück, and not of this theorem.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Biology.E1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {m : ℝ}

/-- The model of a culture of `N` cells. Each cell mutates with the chance `m / N`, and the cells
are independent. -/
structure MutatingCulture (P : Measure Ω) (N : ℕ) (m : ℝ) where
  /-- The event that cell `i` mutates. -/
  mutates : Fin N → Set Ω
  /-- Each of these events has a chance. -/
  measurable : ∀ i, MeasurableSet (mutates i)
  /-- All cells have the same chance of a mutation, `m / N`. -/
  chance : ∀ i, P.real (mutates i) = m / N
  /-- Each cell mutates on its own: no cell changes the chance of another. -/
  indep : iIndepSet mutates P

namespace MutatingCulture

/-- The event that no cell of the culture mutates. -/
def noMutant (C : MutatingCulture P N m) : Set Ω := {ω | ∀ i, ω ∉ C.mutates i}

/-- The number of cells that mutate. -/
noncomputable def count (C : MutatingCulture P N m) (ω : Ω) : ℝ :=
  ∑ i, (C.mutates i).indicator (fun _ => 1) ω

/-- The number `m` is the mean number of mutants in a culture. -/
theorem integral_count (C : MutatingCulture P N m) (hN : 0 < N) : ∫ ω, C.count ω ∂P = m := by
  have : IsProbabilityMeasure P := C.indep.isProbabilityMeasure
  have hN' : (N : ℝ) ≠ 0 := by positivity
  unfold count
  rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (C.measurable i)]
  simp_rw [integral_indicator_const (1 : ℝ) (C.measurable _), C.chance]
  simp only [smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- The chance that a culture of `N` cells has no mutant is `(1 - m / N) ^ N`. -/
theorem prob_noMutant (C : MutatingCulture P N m) : P.real C.noMutant = (1 - m / N) ^ N := by
  have : IsProbabilityMeasure P := C.indep.isProbabilityMeasure
  have hset : C.noMutant = ⋂ i, (C.mutates i)ᶜ := by
    ext ω
    simp [noMutant]
  have hind := ((iIndepSet_iff_iIndep _ _).1 C.indep).meas_iInter
    (s := fun i => (C.mutates i)ᶜ)
    fun i => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl
  rw [measureReal_def, hset, hind, ENNReal.toReal_prod]
  have hone : ∀ i, (P (C.mutates i)ᶜ).toReal = 1 - m / N := fun i => by
    rw [← measureReal_def, probReal_compl_eq_one_sub (C.measurable i), C.chance]
  simp [hone]

/-- **Proposition (the chance of a culture with no mutant).** Take larger and larger cultures whose
mean number of mutants is always $m$. In a culture of $N$ cells, each cell mutates with the chance
$m/N$. Then the chance that the culture has no mutant is $(1 - m/N)^N$, and this chance tends to
$e^{-m}$ when $N$ grows. Assumed: each cell mutates on its own, with the same chance as each other
cell. Not claimed: how near a culture of a given size is to the limit. Not claimed either: that the
cells of a real culture are independent, or that a mutation does not depend on the need of the
cell; the experiment tests that. -/
@[book "prop:e1-04-no-mutant"]
theorem prob_noMutant_and_tendsto {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (C : ∀ k, MutatingCulture (P k) (N k) m) :
    (∀ k, (P k).real (C k).noMutant = (1 - m / N k) ^ N k) ∧
      Tendsto (fun k => (P k).real (C k).noMutant) atTop (𝓝 (Real.exp (-m))) := by
  refine ⟨fun k => (C k).prob_noMutant, ?_⟩
  simp_rw [fun k => (C k).prob_noMutant]
  refine ((Real.tendsto_one_add_div_pow_exp (-m)).comp hN).congr fun k => ?_
  simp only [Function.comp_apply]
  ring

end MutatingCulture

end Biology.E1
