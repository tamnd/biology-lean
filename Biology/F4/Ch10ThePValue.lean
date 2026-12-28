/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Biology.F4.Ch09TheShuffle

/-!
# F4 Chapter 10: The p value

This module states and proves the Lean box of Chapter 10 of the volume F4.

* When the labels are exchangeable, the chance that the p value of the permutation test is at or
  below `α` is at most `α`. So the line `α` bounds the rate of false alarms.
* Independent measurements with one law are exchangeable.

Lean checks these models. Whether the labels of a study are exchangeable under the claim that the
treatment did nothing depends on how the treatment was given.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Biology.F4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The model of an experiment whose treatment does nothing: the measurements of the units are
exchangeable. A shuffle of the labels does not change the law of the measurements. -/
structure ExchangeableUnits (P : Measure Ω) (ι : Type*) where
  /-- The measurements, one for each unit. -/
  value : Ω → ι → ℝ
  /-- The measurements are random variables. -/
  measurable : Measurable value
  /-- Each shuffle of the units leaves the law of the measurements as it is. -/
  exchangeable : ∀ σ : Equiv.Perm ι, P.map (fun ω => value ω ∘ σ) = P.map value

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_shuffle (σ : Equiv.Perm ι) : Measurable fun x : ι → ℝ => x ∘ σ :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i)

/-- The p value is a random variable when the statistic is one. -/
theorem measurable_permPValue {T : (ι → ℝ) → ℝ} (hT : Measurable T) :
    Measurable (permPValue T) := by
  have h : permPValue T = fun x => (∑ σ : Equiv.Perm ι,
      Set.indicator {y | T y ≤ T (y ∘ σ)} (fun _ => (1 : ℝ)) x) /
        Fintype.card (Equiv.Perm ι) := by
    ext x
    simp [permPValue, Set.indicator_apply]
  rw [h]
  refine (Finset.measurable_sum _ fun σ _ => measurable_const.indicator ?_).div_const _
  exact measurableSet_le hT (hT.comp (measurable_shuffle σ))

namespace ExchangeableUnits

/-- **Proposition (the false alarms of a permutation test).** Let the treatment do nothing, so that
the labels are exchangeable. Draw the line at $\alpha$ and call a result significant when its
permutation p value is at or below $\alpha$. Then the chance of a false alarm is at most $\alpha$.
Assumed: $\alpha \ge 0$, a shuffle of the labels does not change the law of the measurements, and
the p value counts all shuffles. The statistic may be any measurable one, and the measurements may
have any law. Not claimed: that the rate is equal to $\alpha$; in a small sample it is often below.
Not claimed either: that a study without random assignment has exchangeable labels. -/
@[book "prop:f4-10-false-alarms"]
theorem prob_permPValue_le [IsProbabilityMeasure P] (E : ExchangeableUnits P ι)
    {T : (ι → ℝ) → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | permPValue T (E.value ω) ≤ α} ≤ α := by
  set N : ℝ := (Fintype.card (Equiv.Perm ι) : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hS : MeasurableSet {x : ι → ℝ | permPValue T x ≤ α} :=
    measurableSet_le (measurable_permPValue hT) measurable_const
  have hshuffle : ∀ σ : Equiv.Perm ι, Measurable fun ω => E.value ω ∘ σ := fun σ =>
    (measurable_shuffle σ).comp E.measurable
  have hsame : ∀ σ : Equiv.Perm ι, P.real {ω | permPValue T (E.value ω ∘ σ) ≤ α} =
      P.real {ω | permPValue T (E.value ω) ≤ α} := fun σ => by
    have h := congrArg (fun μ => μ.real {x : ι → ℝ | permPValue T x ≤ α}) (E.exchangeable σ)
    simp only [map_measureReal_apply (hshuffle σ) hS, map_measureReal_apply E.measurable hS] at h
    exact h
  have hmeas : ∀ σ : Equiv.Perm ι, MeasurableSet {ω | permPValue T (E.value ω ∘ σ) ≤ α} :=
    fun σ => hshuffle σ hS
  have hsum : N * P.real {ω | permPValue T (E.value ω) ≤ α} =
      ∫ ω, (#{σ : Equiv.Perm ι | permPValue T (E.value ω ∘ σ) ≤ α} : ℝ) ∂P := by
    have hcount : ∀ ω, (#{σ : Equiv.Perm ι | permPValue T (E.value ω ∘ σ) ≤ α} : ℝ) =
        ∑ σ : Equiv.Perm ι,
          Set.indicator {ω | permPValue T (E.value ω ∘ σ) ≤ α} (fun _ => (1 : ℝ)) ω := fun ω => by
      simp [Set.indicator_apply]
    simp_rw [hcount]
    rw [integral_finsetSum _ fun σ _ => (integrable_const _).indicator (hmeas σ)]
    simp_rw [integral_indicator_const (1 : ℝ) (hmeas _), hsame]
    simp [hNdef]
  have hle : N * P.real {ω | permPValue T (E.value ω) ≤ α} ≤ N * α := by
    rw [hsum]
    calc _ ≤ ∫ _, N * α ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun ω => by positivity)
            (integrable_const _) (.of_forall fun ω => ?_)
          simpa only [mul_comm] using card_permPValue_le T (E.value ω) hα
      _ = N * α := by simp
  exact le_of_mul_le_mul_left hle hN

/-- A witness of the model: independent units whose measurements have one law are exchangeable. So
the test holds its line for each sample of independent units that the treatment does not touch. -/
noncomputable def ofIndependent [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hlaw : ∀ i j, P.map (X i) = P.map (X j)) :
    ExchangeableUnits P ι where
  value ω i := X i ω
  measurable := Measurable.of_eval hX
  exchangeable σ := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 hind
    have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX (σ i)).aemeasurable).1
      (hind.precomp σ.injective)
    have h3 : (fun ω => (fun i => X i ω) ∘ σ) = fun ω i => X (σ i) ω := rfl
    rw [h3, h1]
    refine h2.trans ?_
    congr 1
    ext i : 1
    exact hlaw _ _

end ExchangeableUnits

end Biology.F4
