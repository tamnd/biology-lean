/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Biology.Core

/-!
# F4 Chapter 9: The shuffle

This module holds the Lean box of Chapter 9 of the volume F4.

* The p value of the permutation test: the share of the shuffles of the measurements whose statistic
  is at least as large as the statistic of the real data.
* When chance deals the labels over fixed measurements, the share of the deals whose p value is at
  or below `α` is at most `α`. Chapter 10 uses this to bound the rate of false alarms.
-/

open Finset

namespace Biology.F4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The p value of a permutation test. The data are one number for each unit, in the order of the
labels, so to shuffle the labels is to permute the numbers. The statistic `T` is any number worked
out from the data in that order, such as the mean of the first group minus the mean of the second.
The p value is the share of the shuffles that give a statistic at least as large as the real one.
For a two-sided test, take the absolute value in `T`. The book counts deals and not shuffles. Each
deal of three units against three comes from 36 shuffles, so when `T` depends only on which units
are in which group, the two shares are the same. Not claimed: anything on the estimate of this share
from a random part of the shuffles. -/
@[book "def:f4-09-permutation-test"]
noncomputable def permPValue (T : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  (#{σ : Equiv.Perm ι | T x ≤ T (x ∘ σ)} : ℝ) / Fintype.card (Equiv.Perm ι)

/-- In a finite list of numbers, call the rank of a number how many numbers of the list are at least
as large. At most `k` places of the list have a rank of at most `k`. -/
theorem card_rank_le {G : Type*} [Fintype G] (t : G → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    (#{g | (#{h | t g ≤ t h} : ℝ) ≤ k} : ℝ) ≤ k := by
  rcases (univ.filter fun g => (#{h | t g ≤ t h} : ℝ) ≤ k).eq_empty_or_nonempty with h | h
  · simpa [h] using hk
  · obtain ⟨g, hg, hmin⟩ := exists_min_image _ t h
    refine le_trans ?_ (mem_filter.1 hg).2
    exact_mod_cast card_le_card fun a ha => mem_filter.2 ⟨mem_univ a, hmin a ha⟩

/-- The p value after the shuffle `σ` compares the statistic of `σ` with those of all shuffles. -/
theorem permPValue_comp (T : (ι → ℝ) → ℝ) (x : ι → ℝ) (σ : Equiv.Perm ι) :
    permPValue T (x ∘ σ) =
      (#{τ : Equiv.Perm ι | T (x ∘ σ) ≤ T (x ∘ τ)} : ℝ) / Fintype.card (Equiv.Perm ι) := by
  unfold permPValue
  congr 2
  refine card_equiv (Equiv.mulLeft σ) fun τ => ?_
  simp [Function.comp_assoc]

/-- The measurements are fixed, and chance deals the labels: the share of the deals whose p value is
at or below `α` is at most `α`. -/
theorem card_permPValue_le (T : (ι → ℝ) → ℝ) (x : ι → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (#{σ : Equiv.Perm ι | permPValue T (x ∘ σ) ≤ α} : ℝ) ≤ α * Fintype.card (Equiv.Perm ι) := by
  have hN : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := by exact_mod_cast Fintype.card_pos
  simp_rw [permPValue_comp, div_le_iff₀ hN]
  exact card_rank_le (fun σ : Equiv.Perm ι => T (x ∘ σ)) (by positivity)

/-- The six roots of the chapter: 11, 14, 17, 20, 23 and 26 mm. Of the 20 ways to choose three
treated roots, one has a sum of at least 20 + 23 + 26. So the one-sided p value is 1 in 20. -/
example : #(powersetCard 3 {11, 14, 17, 20, 23, 26}) = 20 ∧
    #{s ∈ powersetCard 3 {11, 14, 17, 20, 23, 26} | 20 + 23 + 26 ≤ ∑ i ∈ s, i} = 1 := by
  decide

end Biology.F4
