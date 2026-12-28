/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Biology.Core

/-!
# E1 Chapter 5: Selection seen in the wild

This module states and proves the Lean boxes of Chapter 5 of the volume E1.

* The ratio of two clones is multiplied by the relative fitness `w` in each generation.
* When `w` is above 1, the share of the first clone tends to 1.

Lean checks this model. The finches and the moths of the chapter are not clones, and only data say
whether a relative fitness stays constant.
-/

open Filter
open scoped Topology

namespace Biology.E1

/-- The model of two clones that grow side by side. In generation `t` each member of the second
clone leaves `young t` members, and each member of the first clone leaves `fitness` times as many.
The number `young t` can change from one generation to the next, as when food is short. -/
structure TwoClones where
  /-- The size of the first clone in each generation. -/
  first : ℕ → ℝ
  /-- The size of the second clone in each generation. -/
  second : ℕ → ℝ
  /-- How many members one member of the second clone leaves in the next generation. -/
  young : ℕ → ℝ
  /-- The relative fitness of the first clone, `w` in the book. It is the same in all
  generations. -/
  fitness : ℝ
  /-- The size of a clone is not negative. -/
  first_nonneg : 0 ≤ first 0
  /-- The second clone is there at the start. -/
  second_pos : 0 < second 0
  /-- The second clone does not die out. -/
  young_pos : ∀ t, 0 < young t
  /-- The next generation of the first clone, with no mutation and no chance. -/
  first_next : ∀ t, first (t + 1) = fitness * young t * first t
  /-- The next generation of the second clone, with no mutation and no chance. -/
  second_next : ∀ t, second (t + 1) = young t * second t

namespace TwoClones

/-- The share of the first clone in generation `t`. -/
noncomputable def share (C : TwoClones) (t : ℕ) : ℝ := C.first t / (C.first t + C.second t)

theorem second_pos_all (C : TwoClones) (t : ℕ) : 0 < C.second t := by
  induction t with
  | zero => exact C.second_pos
  | succ t ih => rw [C.second_next]; exact mul_pos (C.young_pos t) ih

/-- **Proposition (selection multiplies the ratio).** Let two clones grow side by side, and let the
first have the constant relative fitness $w$. After $t$ generations the ratio of the first clone to
the second is the ratio at the start times $w^t$. Assumed: the relative fitness is the same in each
generation, no member of one clone becomes a member of the other by mutation, and chance plays no
part. The number of young for each member can change from one generation to the next. Not claimed:
that the relative fitness of two real clones stays constant. -/
@[book "prop:e1-05-odds-multiply"]
theorem ratio_eq (C : TwoClones) (t : ℕ) :
    C.first t / C.second t = C.first 0 / C.second 0 * C.fitness ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := (C.young_pos t).ne'
    have h2 := (C.second_pos_all t).ne'
    calc C.first (t + 1) / C.second (t + 1) = C.first t / C.second t * C.fitness := by
          rw [C.first_next, C.second_next]
          field_simp
      _ = C.first 0 / C.second 0 * C.fitness ^ (t + 1) := by rw [ih]; ring

/-- **Proposition (the fitter clone takes over).** Let the first of two clones have a constant
relative fitness $w$ above 1 and a share above 0 at the start. Then its share tends to 1. Assumed:
the relative fitness is the same in each generation, there is no mutation from one clone to the
other, and chance plays no part. Not claimed: that the second clone is ever gone, because in this
model its share stays above 0. Not claimed either: that a rare fitter clone survives in a real
population, where chance can remove it. -/
@[book "prop:e1-05-fitter-clone-wins"]
theorem tendsto_share (C : TwoClones) (hw : 1 < C.fitness) (h0 : 0 < C.share 0) :
    Tendsto C.share atTop (𝓝 1) := by
  have hfirst : 0 < C.first 0 := by
    refine C.first_nonneg.lt_of_ne fun h => ?_
    simp [share, ← h] at h0
  have hshare : ∀ t, C.share t = 1 - (C.first 0 / C.second 0 * C.fitness ^ t + 1)⁻¹ := fun t => by
    have h2 := C.second_pos_all t
    have hr : 0 ≤ C.first 0 / C.second 0 * C.fitness ^ t := by
      have := C.second_pos
      positivity
    rw [← C.ratio_eq] at hr ⊢
    have h1 : 0 ≤ C.first t := by
      have := mul_nonneg hr h2.le
      rwa [div_mul_cancel₀ _ h2.ne'] at this
    unfold share
    field_simp
    ring
  have hlim : Tendsto (fun t => C.first 0 / C.second 0 * C.fitness ^ t + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ <|
      (tendsto_pow_atTop_atTop_of_one_lt hw).const_mul_atTop (div_pos hfirst C.second_pos)
  have h := hlim.inv_tendsto_atTop.const_sub 1
  rw [sub_zero] at h
  exact h.congr fun t => (hshare t).symm

end TwoClones

end Biology.E1
