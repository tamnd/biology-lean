/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Moments.Variance
import Biology.Core

/-!
# F4 Chapter 8: How sure are you?

This module states and proves the Lean box of Chapter 8 of the volume F4.

* The variance of the mean of `n` independent measurements is `σ ^ 2 / n`, so its standard deviation
  is `σ / √n`: the standard error of the mean.
* Four times the sample gives half the standard error.

Lean checks these models. Whether the units of a study are independent depends on its design.
-/

open MeasureTheory ProbabilityTheory

namespace Biology.F4

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- The standard error of the mean of `n` independent units whose standard deviation is `s`. The
book puts the standard deviation of the sample in the place of `s`. -/
@[book "def:f4-08-standard-error"]
noncomputable def standardError (s : ℝ) (n : ℕ) : ℝ := s / √n

/-- To halve the standard error, take four times the sample. -/
theorem standardError_four_mul (s : ℝ) (n : ℕ) :
    standardError s (4 * n) = standardError s n / 2 := by
  have h : √(4 * n : ℝ) = 2 * √n := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  unfold standardError
  push_cast
  rw [h, div_div, mul_comm]

/-- The model of a sample: `n` units, each measured once. The measurements are independent in pairs
and have the same variance. -/
structure IndependentSample (P : Measure Ω) (n : ℕ) where
  /-- The measurement of unit `i`. -/
  unit : Fin n → Ω → ℝ
  /-- The standard deviation of one measurement, `σ` in the book. -/
  sd : ℝ
  /-- A standard deviation is not negative. -/
  sd_nonneg : 0 ≤ sd
  /-- Each measurement has a finite mean square. -/
  memLp : ∀ i, MemLp (unit i) 2 P
  /-- All measurements have the same spread. -/
  sameSpread : ∀ i, Var[unit i; P] = sd ^ 2
  /-- Two different units are independent. -/
  indep : Pairwise fun i j => unit i ⟂ᵢ[P] unit j

namespace IndependentSample

/-- The sample mean. -/
noncomputable def mean (S : IndependentSample P n) (ω : Ω) : ℝ := (∑ i, S.unit i ω) / n

/-- **Proposition (the variance of a mean).** The mean of $n$ independent measurements, each with
the variance $\sigma^2$, has the variance $\sigma^2 / n$. Assumed: the units are independent in
pairs and have the same variance. The measurements may have any law with a finite mean square, not
only the normal curve. Not claimed: that the units of a study are independent; its design says
that. -/
@[book "prop:f4-08-variance-of-mean"]
theorem variance_mean [IsProbabilityMeasure P] (S : IndependentSample P n) (hn : 0 < n) :
    Var[S.mean; P] = S.sd ^ 2 / n := by
  have hmean : S.mean = fun ω => (∑ i, S.unit i) ω * (n : ℝ)⁻¹ := by
    ext ω
    simp [mean, div_eq_mul_inv]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [hmean, variance_mul_const,
    IndepFun.variance_sum (fun i _ => S.memLp i) fun i _ j _ hij => S.indep hij]
  simp_rw [S.sameSpread]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The standard deviation of the sample mean is the standard error `σ / √n`. -/
theorem sqrt_variance_mean [IsProbabilityMeasure P] (S : IndependentSample P n) (hn : 0 < n) :
    √(Var[S.mean; P]) = standardError S.sd n := by
  rw [S.variance_mean hn, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq S.sd_nonneg, standardError]

end IndependentSample

end Biology.F4
