/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Moments.Variance
import Biology.Core

/-!
# F4 Chapter 12: Counts

This module states and proves the Lean box of Chapter 12 of the volume F4.

* The chi-square statistic of counts against expected counts.
* The count of `n` independent yes or no units, each with the chance `p` of a yes, has the variance
  `n * p * (1 - p)`. So the share has the standard deviation `√(p * (1 - p) / n)`.
* For two groups the chi-square statistic is the square of the standardised count: how many standard
  deviations the count is from its expectation.

Lean checks these models. The law of the chi-square statistic in a large sample is not in Mathlib,
and this module does not claim it.
-/

open MeasureTheory ProbabilityTheory

namespace Biology.F4

/-- The chi-square statistic of the observed counts `O` against the expected counts `E`. -/
@[book "def:f4-12-chi-square"]
noncomputable def chiSquare {κ : Type*} [Fintype κ] (O E : κ → ℝ) : ℝ :=
  ∑ k, (O k - E k) ^ 2 / E k

/-- The standard error of a proportion `p` in a sample of `n` units. -/
noncomputable def proportionError (p : ℝ) (n : ℕ) : ℝ := √(p * (1 - p) / n)

/-- **Proposition (chi-square with two groups).** Sort $n$ units into two groups, with the expected
shares $p$ and $1 - p$, and let $k$ units fall in the first group. Then the chi-square statistic is
the square of $(k - np) / \sqrt{np(1 - p)}$. Assumed: $n > 0$ and $0 < p < 1$. The statement is
algebra and holds for each count. The root is the standard deviation of the count only when the
units are independent and each falls in the first group with the chance $p$: see
`YesNoSample.variance_count`. Not claimed: how often chance gives a value of a given
size, for which the book cites the chi-square curve. -/
@[book "prop:f4-12-two-groups"]
theorem chiSquare_two_groups {n p : ℝ} (k : ℝ) (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1) :
    chiSquare ![k, n - k] ![n * p, n * (1 - p)] = ((k - n * p) / √(n * p * (1 - p))) ^ 2 := by
  have hq : 0 < 1 - p := sub_pos.2 hp1
  rw [div_pow, Real.sq_sqrt (by positivity)]
  simp only [chiSquare, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The pea cross of the chapter: 118 purple and 42 white against 120 and 40 give
2 / 15, or 0.13. -/
example : chiSquare ![118, 42] ![120, 40] = 2 / 15 := by
  norm_num [chiSquare, Fin.sum_univ_two]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- The model of a count: `n` units, each a yes (1) or a no (0). The units are independent in pairs,
and each is a yes with the same chance. -/
structure YesNoSample (P : Measure Ω) (n : ℕ) where
  /-- The value of unit `i`: 1 for a yes and 0 for a no. -/
  unit : Fin n → Ω → ℝ
  /-- The chance of a yes. -/
  chance : ℝ
  /-- Each unit is a random variable. -/
  measurable : ∀ i, Measurable (unit i)
  /-- Each unit is a yes or a no. -/
  yes_or_no : ∀ i ω, unit i ω = 0 ∨ unit i ω = 1
  /-- The mean of a unit is its chance of a yes, the same for all units. -/
  sameChance : ∀ i, ∫ ω, unit i ω ∂P = chance
  /-- Two different units are independent. -/
  indep : Pairwise fun i j => unit i ⟂ᵢ[P] unit j

namespace YesNoSample

/-- The number of units that are a yes. -/
def count (S : YesNoSample P n) (ω : Ω) : ℝ := ∑ i, S.unit i ω

theorem memLp_unit [IsProbabilityMeasure P] (S : YesNoSample P n) (i : Fin n) :
    MemLp (S.unit i) 2 P :=
  MemLp.of_bound (S.measurable i).aestronglyMeasurable 1 <| .of_forall fun ω => by
    rcases S.yes_or_no i ω with h | h <;> simp [h]

/-- The variance of one yes or no unit is `p * (1 - p)`. -/
theorem variance_unit [IsProbabilityMeasure P] (S : YesNoSample P n) (i : Fin n) :
    Var[S.unit i; P] = S.chance * (1 - S.chance) := by
  have hsq : S.unit i ^ 2 = S.unit i := by
    ext ω
    rcases S.yes_or_no i ω with h | h <;> simp [h]
  rw [variance_eq_sub (S.memLp_unit i), hsq, S.sameChance]
  ring

/-- The count has the variance `n * p * (1 - p)`, so the root in the standardised count is the
standard deviation of the count. -/
theorem variance_count [IsProbabilityMeasure P] (S : YesNoSample P n) :
    Var[S.count; P] = n * S.chance * (1 - S.chance) := by
  have hcount : S.count = ∑ i, S.unit i := by
    ext ω
    simp [count]
  rw [hcount, IndepFun.variance_sum (fun i _ => S.memLp_unit i) fun i _ j _ hij => S.indep hij]
  simp_rw [S.variance_unit]
  simp [mul_assoc]

/-- The standard deviation of the share of yes units is the standard error of a proportion. The book
puts the share of the sample in the place of the chance `p`. -/
theorem sqrt_variance_share [IsProbabilityMeasure P] (S : YesNoSample P n) (hn : 0 < n) :
    √(Var[fun ω => S.count ω / n; P]) = proportionError S.chance n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp_rw [div_eq_mul_inv]
  rw [variance_mul_const, S.variance_count, proportionError]
  congr 1
  field_simp

end YesNoSample

end Biology.F4
