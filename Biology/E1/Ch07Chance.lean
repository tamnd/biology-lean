/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Biology.Core

/-!
# E1 Chapter 7: Chance

This module states and proves the Lean boxes of Chapter 7 of the volume E1. Each of the `N` copies
of a gene in the next generation is a copy of one that is drawn at random from this generation.

* The expected share of a variant in the next generation is its share now.
* The expected chance that two random copies differ falls by the factor `1 - 1 / N`.

Lean checks this model. In a real population parents differ in their number of offspring for more
reasons than random draws, so the `N` that fits the data is often smaller than the count.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Biology.E1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {α : Type*} [DecidableEq α]

/-- The model of one generation of drift. The next generation has `N` copies of the gene, as this
one, and each copy has one source in this generation, drawn at random with replacement. -/
structure RandomDraws (P : Measure Ω) (N : ℕ) where
  /-- The source of copy `i` of the next generation. -/
  source : Fin N → Ω → Fin N
  /-- Each source is a random variable. -/
  measurable : ∀ i, Measurable (source i)
  /-- No selection: each copy of this generation has the same chance `1 / N` to be the source. -/
  uniform : ∀ i j, P.real {ω | source i ω = j} = 1 / N
  /-- With replacement: the draw for one copy says nothing about the draw for another. -/
  indep : Pairwise fun i j => source i ⟂ᵢ[P] source j

/-- The share of the variant `a` in a generation, where `type i` is the variant of copy `i`. -/
noncomputable def variantShare (type : Fin N → α) (a : α) : ℝ := (#{i | type i = a} : ℝ) / N

/-- The chance that two random copies of a generation differ. The two copies are drawn with
replacement, so all `N ^ 2` pairs count, also a copy with itself. -/
noncomputable def variety (type : Fin N → α) : ℝ :=
  (#{x : Fin N × Fin N | type x.1 ≠ type x.2} : ℝ) / N ^ 2

/-- The variety as a sum over pairs. -/
theorem variety_eq_sum (type : Fin N → α) :
    variety type = (∑ i, ∑ j, if type i ≠ type j then (1 : ℝ) else 0) / N ^ 2 := by
  rw [variety, ← Fintype.sum_prod_type' fun i j => if type i ≠ type j then (1 : ℝ) else 0]
  rw [sum_boole]

/-- The share as a sum over copies. -/
theorem variantShare_eq_sum (type : Fin N → α) (a : α) :
    variantShare type a = (∑ i, if type i = a then (1 : ℝ) else 0) / N := by
  rw [variantShare, sum_boole]

namespace RandomDraws

/-- The next generation: each copy has the variant of its source, with no mutation. -/
def next (D : RandomDraws P N) (type : Fin N → α) (ω : Ω) (i : Fin N) : α := type (D.source i ω)

/-- The mean of a number over one random draw is the mean over the population. -/
theorem integral_source [IsProbabilityMeasure P] (D : RandomDraws P N) (g : Fin N → ℝ)
    (i : Fin N) : ∫ ω, g (D.source i ω) ∂P = (∑ j, g j) / N := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) (D.measurable i).aemeasurable).2 ‹_›
  rw [← integral_map (D.measurable i).aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    integral_fintype .of_finite, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [map_measureReal_apply (D.measurable i) (measurableSet_singleton j)]
  change P.real {ω | D.source i ω = j} • g j = _
  rw [D.uniform, smul_eq_mul]
  ring

/-- The mean of a number over two different draws is the mean over all pairs. -/
theorem integral_two_sources [IsProbabilityMeasure P] (D : RandomDraws P N)
    (g : Fin N → Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∫ ω, g (D.source i ω) (D.source j ω) ∂P = (∑ a, ∑ b, g a b) / N ^ 2 := by
  have hm : Measurable fun ω => (D.source i ω, D.source j ω) :=
    (D.measurable i).prodMk (D.measurable j)
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hm.aemeasurable).2 ‹_›
  have h := integral_map hm.aemeasurable
    (measurable_of_finite fun x : Fin N × Fin N => g x.1 x.2).aestronglyMeasurable (μ := P)
  rw [← h, integral_fintype .of_finite, Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun b _ => ?_
  have hpair : (P.map fun ω => (D.source i ω, D.source j ω)).real {(a, b)} = 1 / N * (1 / N) := by
    rw [map_measureReal_apply hm (measurableSet_singleton _)]
    have hset : (fun ω => (D.source i ω, D.source j ω)) ⁻¹' {(a, b)} =
        D.source i ⁻¹' {a} ∩ D.source j ⁻¹' {b} := by
      ext ω
      simp
    rw [hset, measureReal_def, (D.indep hij).measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton a) (measurableSet_singleton b), ENNReal.toReal_mul]
    exact congrArg₂ (· * ·) (D.uniform i a) (D.uniform j b)
  rw [hpair, smul_eq_mul]
  ring

/-- **Proposition (chance keeps the mean share).** Let each of the $N$ copies of a gene in the next
generation be a copy of one that is drawn at random from the $N$ copies now. Then the expected share
of a variant in the next generation is its share now. Assumed: each copy has the same chance
$1/N$ to be drawn, so the variant is neutral, the draws are independent with replacement, and there
is no mutation. There can be more than two variants. Not claimed: that the share itself stays; in
one population it moves up or down at random, and only its mean over many populations stays. -/
@[book "prop:e1-07-mean-share-stays"]
theorem integral_variantShare_next [IsProbabilityMeasure P] (D : RandomDraws P N)
    (type : Fin N → α) (a : α) :
    ∫ ω, variantShare (D.next type ω) a ∂P = variantShare type a := by
  have hint : ∀ g : Fin N → ℝ, ∀ i, Integrable (fun ω => g (D.source i ω)) P := fun g i => by
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) (D.measurable i).aemeasurable).2 ‹_›
    exact (Integrable.of_finite (μ := P.map (D.source i)) (f := g)).comp_measurable (D.measurable i)
  have hnext : ∀ ω, variantShare (D.next type ω) a =
      (∑ i, if type (D.source i ω) = a then (1 : ℝ) else 0) / N := fun ω => variantShare_eq_sum _ a
  simp_rw [hnext]
  rw [variantShare_eq_sum, integral_div,
    integral_finsetSum _ fun i _ => hint (fun j => if type j = a then 1 else 0) i]
  simp_rw [D.integral_source fun j => if type j = a then (1 : ℝ) else 0]
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- **Proposition (chance uses up variety).** Let each of the $N$ copies of a gene in the next
generation be a copy of one that is drawn at random from the $N$ copies now. Draw two copies of one
generation at random with replacement, and ask for the chance that they differ. The expected value
of this chance in the next generation is its value now times $1 - 1/N$. Assumed: each copy has the
same chance $1/N$ to be drawn, the draws are independent with replacement, and there is no mutation.
There can be more than two variants. Not claimed: that the variety falls in each single population,
since by chance it can also rise in one generation. -/
@[book "prop:e1-07-variety-falls"]
theorem integral_variety_next [IsProbabilityMeasure P] (D : RandomDraws P N) (type : Fin N → α) :
    ∫ ω, variety (D.next type ω) ∂P = (1 - 1 / N) * variety type := by
  let d : Fin N → Fin N → ℝ := fun a b => if type a ≠ type b then 1 else 0
  have hint : ∀ i j, Integrable (fun ω => d (D.source i ω) (D.source j ω)) P := fun i j => by
    have hm : Measurable fun ω => (D.source i ω, D.source j ω) :=
      (D.measurable i).prodMk (D.measurable j)
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) hm.aemeasurable).2 ‹_›
    exact (Integrable.of_finite (μ := P.map fun ω => (D.source i ω, D.source j ω))
      (f := fun x => d x.1 x.2)).comp_measurable hm
  have hpair : ∀ i j, ∫ ω, d (D.source i ω) (D.source j ω) ∂P =
      if i = j then 0 else variety type := fun i j => by
    split_ifs with h
    · simp [d, h]
    · rw [D.integral_two_sources d h, variety_eq_sum]
  have hnext : ∀ ω, variety (D.next type ω) =
      (∑ i, ∑ j, d (D.source i ω) (D.source j ω)) / N ^ 2 := fun ω => variety_eq_sum _
  simp_rw [hnext]
  rw [integral_div, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j, hpair]
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [variety]
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    have hrow : ∀ i : Fin N, (∑ j, if i = j then 0 else variety type) =
        (N - 1) * variety type := fun i => by
      have h : ∀ j, (if i = j then 0 else variety type) =
          variety type - if i = j then variety type else 0 := fun j => by split_ifs <;> simp
      simp_rw [h]
      rw [sum_sub_distrib, sum_ite_eq]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mem_univ, ite_true]
      ring
    simp_rw [hrow]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end RandomDraws

end Biology.E1
