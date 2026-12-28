/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Moments.Variance
import Biology.Core

/-!
# F4 Chapter 4: The unit

This module states and proves the Lean box of Chapter 4 of the volume F4.

* The variance of the mean of `m` looks at one unit is `σ ^ 2 / m * (1 + (m - 1) * r)`, where `r` is
  the correlation of two looks at the same unit.

Lean checks this model. How alike two cells of one mouse are is a question for measurement.
-/

open MeasureTheory ProbabilityTheory

namespace Biology.F4

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

/-- The model of repeated looks at one unit, as `m` cells of one mouse. Each look has the same
variance `var`, and each two different looks have the same correlation `corr`. -/
structure ClusteredLooks (P : Measure Ω) (m : ℕ) where
  /-- The number that look `i` gives. -/
  look : Fin m → Ω → ℝ
  /-- The variance of a single look, `σ ^ 2` in the book. -/
  var : ℝ
  /-- The correlation of two looks at the unit, `r` in the book. -/
  corr : ℝ
  /-- Each look has a finite mean square. -/
  memLp : ∀ i, MemLp (look i) 2 P
  /-- All looks have the same variance. -/
  sameVar : ∀ i, Var[look i; P] = var
  /-- Two different looks have the covariance `r * σ ^ 2`. -/
  alike : ∀ i j, i ≠ j → cov[look i, look j; P] = corr * var

namespace ClusteredLooks

/-- The mean of the `m` looks. -/
noncomputable def mean (L : ClusteredLooks P m) (ω : Ω) : ℝ := (∑ i, L.look i ω) / m

/-- **Proposition (the variance of a mean of alike looks).** Average $m$ looks at one unit. Let each
look have the variance $\sigma^2$, and let each two of them have the correlation $r$. Then the
variance of the average is $\frac{\sigma^2}{m} (1 + (m - 1) r)$. Assumed: one variance for all looks
and one correlation for all pairs of looks. The looks may have any law with a finite mean square.
Not claimed: the value of $r$ in a tissue, which data must give. -/
@[book "prop:f4-04-alike-looks"]
theorem variance_mean [IsFiniteMeasure P] (L : ClusteredLooks P m) (hm : 0 < m) :
    Var[L.mean; P] = L.var / m * (1 + (m - 1) * L.corr) := by
  have hrow : ∀ i, ∑ j, cov[L.look i, L.look j; P] = L.var + (m - 1) * (L.corr * L.var) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), covariance_self (L.memLp i).aemeasurable,
      L.sameVar, Finset.sum_congr rfl fun j hj => L.alike i j (Finset.ne_of_mem_erase hj).symm]
    simp [Finset.card_erase_of_mem, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hm.ne')]
  have hmean : L.mean = fun ω => (∑ i, L.look i ω) * (m : ℝ)⁻¹ := by
    ext ω
    simp [mean, div_eq_mul_inv]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [hmean, variance_mul_const, variance_fun_sum L.memLp]
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- When the looks are not alike, `r = 0`, the variance falls as one over the number of looks. -/
theorem variance_mean_of_corr_zero [IsFiniteMeasure P] (L : ClusteredLooks P m) (hm : 0 < m)
    (h : L.corr = 0) : Var[L.mean; P] = L.var / m := by
  rw [L.variance_mean hm, h]
  ring

/-- When all looks at the unit are the same, `r = 1`, a hundred looks are worth one. -/
theorem variance_mean_of_corr_one [IsFiniteMeasure P] (L : ClusteredLooks P m) (hm : 0 < m)
    (h : L.corr = 1) : Var[L.mean; P] = L.var := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [L.variance_mean hm, h]
  field_simp
  ring

/-- A witness of the model: a unit with the value `U` and an error `E i` of its own for each look.
The unit value has the variance `b` and each error has the variance `w`, and all of them have no
correlation with each other. The correlation of two looks is then `b / (b + w)`: the share of the
variance that lies between the units. -/
noncomputable def ofUnitAndError [IsFiniteMeasure P] (U : Ω → ℝ) (E : Fin m → Ω → ℝ) {b w : ℝ}
    (hbw : b + w ≠ 0) (hU : MemLp U 2 P) (hE : ∀ i, MemLp (E i) 2 P) (hUvar : Var[U; P] = b)
    (hEvar : ∀ i, Var[E i; P] = w) (hUE : ∀ i, cov[U, E i; P] = 0)
    (hEE : ∀ i j, i ≠ j → cov[E i, E j; P] = 0) : ClusteredLooks P m where
  look i := U + E i
  var := b + w
  corr := b / (b + w)
  memLp i := hU.add (hE i)
  sameVar i := by rw [variance_add hU (hE i), hUvar, hEvar, hUE]; ring
  alike i j hij := by
    rw [covariance_add_left hU (hE i) (hU.add (hE j)), covariance_add_right hU hU (hE j),
      covariance_add_right (hE i) hU (hE j), covariance_self hU.aemeasurable, hUvar, hUE,
      covariance_comm, hUE, hEE i j hij]
    field_simp
    ring

end ClusteredLooks

end Biology.F4
