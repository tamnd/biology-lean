/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Biology.Core

/-!
# E1 Chapter 10: Why most animals and plants have sex

This module states and proves the Lean box of Chapter 10 of the volume E1.

* A clone of females that makes only daughters doubles its ratio to the sexual females in each
  generation, when each mother has the same number of young and half of the sexual young are sons.

Lean checks this model. The model is the puzzle and not its answer: sex is common, so in nature at
least one of the assumptions fails, or sex has a gain that the model leaves out.
-/

namespace Biology.E1

/-- The model of a clone of females beside a sexual population. In generation `t` each mother has
`young t` young, in the clone and in the sexual population, and the same share `survival t` of all
young lives to breed. The young of the clone are all daughters. Fathers do nothing for the number of
young. -/
structure CloneBesideSex where
  /-- The number of females of the clone. -/
  clone : ℕ → ℝ
  /-- The number of females of the sexual population. -/
  females : ℕ → ℝ
  /-- The number of males of the sexual population. -/
  males : ℕ → ℝ
  /-- The number of young of each mother, the same for the two kinds of mother. -/
  young : ℕ → ℝ
  /-- The share of the young that live to breed, the same for all young. -/
  survival : ℕ → ℝ
  /-- The number of daughters that the sexual mothers bear. -/
  daughters : ℕ → ℝ
  /-- The number of sons that the sexual mothers bear. -/
  sons : ℕ → ℝ
  /-- There are sexual females at the start. -/
  females_pos : 0 < females 0
  /-- Each mother has some young. -/
  young_pos : ∀ t, 0 < young t
  /-- Some young live to breed. -/
  survival_pos : ∀ t, 0 < survival t
  /-- Each sexual young is a daughter or a son. -/
  daughters_add_sons : ∀ t, daughters t + sons t = young t * females t
  /-- One half of the sexual young are sons. -/
  half_sons : ∀ t, sons t = young t * females t / 2
  /-- All young of the clone are daughters. -/
  clone_next : ∀ t, clone (t + 1) = survival t * (young t * clone t)
  /-- The daughters that live are the next sexual females. -/
  females_next : ∀ t, females (t + 1) = survival t * daughters t
  /-- The sons that live are the next males. -/
  males_next : ∀ t, males (t + 1) = survival t * sons t

namespace CloneBesideSex

theorem females_succ (C : CloneBesideSex) (t : ℕ) :
    C.females (t + 1) = C.survival t * (C.young t * C.females t / 2) := by
  have h1 := C.daughters_add_sons t
  have h2 := C.half_sons t
  rw [C.females_next, show C.daughters t = C.young t * C.females t / 2 by linarith]

theorem females_pos_all (C : CloneBesideSex) (t : ℕ) : 0 < C.females t := by
  induction t with
  | zero => exact C.females_pos
  | succ t ih =>
    have := C.young_pos t
    have := C.survival_pos t
    rw [C.females_succ]
    positivity

/-- In one generation the ratio of the clone females to the sexual females doubles. -/
theorem ratio_succ (C : CloneBesideSex) (t : ℕ) :
    C.clone (t + 1) / C.females (t + 1) = 2 * (C.clone t / C.females t) := by
  have h1 := (C.young_pos t).ne'
  have h2 := (C.survival_pos t).ne'
  have h3 := (C.females_pos_all t).ne'
  rw [C.clone_next, C.females_succ]
  field_simp

/-- After `t` generations the ratio of the clone females to the sexual females is `2 ^ t` times the
ratio at the start. -/
theorem ratio_eq (C : CloneBesideSex) (t : ℕ) :
    C.clone t / C.females t = 2 ^ t * (C.clone 0 / C.females 0) := by
  induction t with
  | zero => simp
  | succ t ih => rw [C.ratio_succ, ih]; ring

/-- **Proposition (the cost of sons).** Let a clone of females that makes only daughters live beside
a sexual population. Then the ratio of the clone females to the sexual females doubles in each
generation, so after $t$ generations it is the ratio at the start times $2^t$. Assumed: each mother
has the same number of young in the clone and in the sexual population, one half of the sexual young
are sons, all young survive equally well, and males give no care, so a mother without a mate has as
many young as a mother with one. The number of young and their survival can change from one
generation to the next. Not claimed: that a real clone doubles its ratio. Sex is common, so data
must show which of the assumptions fails. -/
@[book "prop:e1-10-cost-of-sex"]
theorem cost_of_sex (C : CloneBesideSex) :
    (∀ t, C.clone (t + 1) / C.females (t + 1) = 2 * (C.clone t / C.females t)) ∧
      ∀ t, C.clone t / C.females t = C.clone 0 / C.females 0 * 2 ^ t :=
  ⟨C.ratio_succ, fun t => by rw [C.ratio_eq, mul_comm]⟩

end CloneBesideSex

end Biology.E1
