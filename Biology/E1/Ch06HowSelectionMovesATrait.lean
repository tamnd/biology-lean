/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Biology.Core

/-!
# E1 Chapter 6: How selection moves a trait

This module states and proves the Lean boxes of Chapter 6 of the volume E1.

* The change of the share of an allele under selection on one gene with two alleles.
* The Price equation: the change of the mean of a trait is a part from selection plus a part from
  the change between parent and offspring.
* The breeder's equation: the response is `h2` times the selection differential, when the mean of
  the offspring follows a line in the value of the parents.

Lean checks these models. Whether mating is random, and whether offspring follow a line, are
questions for data.
-/

open Finset

namespace Biology.E1

/-! ### One gene with two alleles -/

/-- The two alleles of a gene. -/
inductive Allele
  /-- The allele `A`, whose share is `p`. -/
  | A
  /-- The allele `a`, whose share is `q`. -/
  | a
  deriving DecidableEq

instance : Fintype Allele := ⟨{.A, .a}, fun x => by cases x <;> simp⟩

theorem sum_allele (f : Allele → ℝ) : ∑ x, f x = f .A + f .a := by
  rw [show (univ : Finset Allele) = {.A, .a} from rfl, sum_pair (by decide)]

/-- The fitness of the genotype with the alleles `x` and `y`: `w11` for `AA`, `w12` for `Aa`, and
`w22` for `aa`. It does not matter which parent gave which allele. -/
def genotypeFitness (w11 w12 w22 : ℝ) : Allele → Allele → ℝ
  | .A, .A => w11
  | .A, .a => w12
  | .a, .A => w12
  | .a, .a => w22

/-- The share of `A` among the gametes of the genotype with the alleles `x` and `y`: 1 for `AA`, one
half for `Aa`, and 0 for `aa`. -/
noncomputable def gameteShare (x y : Allele) : ℝ :=
  ((if x = .A then 1 else 0) + (if y = .A then 1 else 0)) / 2

/-- The model of one generation of selection on one gene with two alleles. -/
structure OneGeneSelection where
  /-- The share of each allele among the gametes of this generation. -/
  share : Allele → ℝ
  /-- A share is not negative. -/
  share_nonneg : ∀ x, 0 ≤ share x
  /-- There are only two alleles. -/
  share_sum : share .A + share .a = 1
  /-- The share of the zygotes with the allele `x` from the egg and `y` from the sperm. -/
  zygote : Allele → Allele → ℝ
  /-- Random mating: the allele of the egg says nothing about the allele of the sperm. -/
  random_mating : ∀ x y, zygote x y = share x * share y
  /-- The fitness of the genotype `AA`. -/
  w11 : ℝ
  /-- The fitness of the genotype `Aa`. -/
  w12 : ℝ
  /-- The fitness of the genotype `aa`. -/
  w22 : ℝ
  /-- The mean fitness is above 0, so some zygotes leave gametes. -/
  mean_pos : 0 < ∑ x, ∑ y, zygote x y * genotypeFitness w11 w12 w22 x y

namespace OneGeneSelection

/-- The share of the allele `A`. -/
def p (S : OneGeneSelection) : ℝ := S.share .A

/-- The share of the allele `a`. -/
def q (S : OneGeneSelection) : ℝ := S.share .a

/-- The mean fitness of the zygotes. -/
noncomputable def meanFitness (S : OneGeneSelection) : ℝ :=
  ∑ x, ∑ y, S.zygote x y * genotypeFitness S.w11 S.w12 S.w22 x y

/-- The share of `A` among the gametes of the next generation. Each zygote gives gametes in
proportion to its fitness, with no mutation. -/
noncomputable def nextShare (S : OneGeneSelection) : ℝ :=
  (∑ x, ∑ y, S.zygote x y * genotypeFitness S.w11 S.w12 S.w22 x y * gameteShare x y) /
    S.meanFitness

/-- The mean fitness is `p ^ 2 * w11 + 2 * p * q * w12 + q ^ 2 * w22`. -/
theorem meanFitness_eq (S : OneGeneSelection) :
    S.meanFitness = S.p ^ 2 * S.w11 + 2 * S.p * S.q * S.w12 + S.q ^ 2 * S.w22 := by
  simp only [meanFitness, sum_allele, S.random_mating, genotypeFitness, p, q]
  ring

/-- **Proposition (the change of an allele share under selection).** Let one gene have the alleles
$A$ and $a$ with the shares $p$ and $q$, and let the genotypes $AA$, $Aa$ and $aa$ have the
fitnesses $w_{11}$, $w_{12}$ and $w_{22}$. In one generation the share of $A$ changes by
$pq (p (w_{11} - w_{12}) + q (w_{12} - w_{22})) / \bar w$, where
$\bar w = p^2 w_{11} + 2pq w_{12} + q^2 w_{22}$ is the mean fitness. Assumed: random mating, half of
the gametes of $Aa$ carry $A$, no mutation, no part for chance, and a mean fitness above 0. Not
claimed: that a real population mates at random or that the fitnesses stay constant. -/
@[book "prop:e1-06-allele-change"]
theorem nextShare_sub (S : OneGeneSelection) :
    S.nextShare - S.p =
      S.p * S.q * (S.p * (S.w11 - S.w12) + S.q * (S.w12 - S.w22)) /
        (S.p ^ 2 * S.w11 + 2 * S.p * S.q * S.w12 + S.q ^ 2 * S.w22) := by
  have hW : S.meanFitness ≠ 0 := S.mean_pos.ne'
  have hq : S.q = 1 - S.p := by
    have := S.share_sum
    unfold p q
    linarith
  have hnum : S.nextShare = (S.p ^ 2 * S.w11 + S.p * S.q * S.w12) / S.meanFitness := by
    simp only [nextShare, sum_allele, S.random_mating, genotypeFitness, gameteShare, p, q]
    congr 1
    simp only [reduceCtorEq, reduceIte]
    ring
  rw [hnum, ← S.meanFitness_eq, eq_div_iff hW, sub_mul, div_mul_cancel₀ _ hW, S.meanFitness_eq, hq]
  ring

end OneGeneSelection

/-! ### The Price equation -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mean of a number over a finite population. -/
noncomputable def popMean (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

/-- The covariance of two numbers over a finite population: the mean of the product of the two
distances from the mean. -/
noncomputable def popCov (f g : ι → ℝ) : ℝ :=
  popMean fun i => (f i - popMean f) * (g i - popMean g)

/-- The covariance is the mean of the product minus the product of the means. -/
theorem popCov_eq [Nonempty ι] (f g : ι → ℝ) :
    popCov f g = popMean (fun i => f i * g i) - popMean f * popMean g := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∑ i, (f i - popMean f) * (g i - popMean g) =
      ∑ i, f i * g i - popMean g * ∑ i, f i - popMean f * ∑ i, g i +
        Fintype.card ι * (popMean f * popMean g) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    ring
  unfold popCov
  rw [popMean, h]
  simp only [popMean]
  field_simp
  ring

/-- The model of two generations of a finite population: the parents `ι`, the offspring `κ`, a trait
for each of them, and who comes from whom. An offspring can have one parent, or two parents with
the part one half each. The trait of an offspring can be any number. -/
structure Descent (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- The trait of each parent, `z` in the book. -/
  parentTrait : ι → ℝ
  /-- The trait of each offspring. -/
  youngTrait : κ → ℝ
  /-- The part of parent `i` in offspring `k`: 1 for a single parent, one half for each of two. -/
  part : κ → ι → ℝ
  /-- A part is not negative. -/
  part_nonneg : ∀ k i, 0 ≤ part k i
  /-- Each offspring has its parents in this population: its parts add to 1. -/
  part_sum : ∀ k, ∑ i, part k i = 1
  /-- There is at least one offspring, so the mean fitness is above 0. -/
  young_exist : Nonempty κ

namespace Descent

/-- The fitness of parent `i`, `w` in the book: the number of its offspring, each counted with the
part of the parent in it. -/
def fitness (D : Descent ι κ) (i : ι) : ℝ := ∑ k, D.part k i

/-- The mean trait of the offspring of parent `i`, minus the trait of the parent. -/
noncomputable def change (D : Descent ι κ) (i : ι) : ℝ :=
  (∑ k, D.part k i * D.youngTrait k) / D.fitness i - D.parentTrait i

theorem parents_exist (D : Descent ι κ) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨k⟩ := D.young_exist
  simpa using D.part_sum k

/-- The fitnesses of all parents add to the number of offspring. -/
theorem sum_fitness (D : Descent ι κ) : ∑ i, D.fitness i = Fintype.card κ := by
  unfold fitness
  rw [sum_comm]
  simp [D.part_sum]

/-- The mean fitness is above 0. -/
theorem meanFitness_pos (D : Descent ι κ) : 0 < popMean D.fitness := by
  have := D.parents_exist
  have := D.young_exist
  rw [popMean, D.sum_fitness]
  have h1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  positivity

/-- The fitness times the change is the sum over the offspring, also for a parent with none. -/
theorem fitness_mul_change (D : Descent ι κ) (i : ι) :
    D.fitness i * D.change i =
      ∑ k, D.part k i * D.youngTrait k - D.fitness i * D.parentTrait i := by
  unfold change
  by_cases h : D.fitness i = 0
  · have hz : ∀ k, D.part k i = 0 := fun k =>
      (sum_eq_zero_iff_of_nonneg fun k _ => D.part_nonneg k i).1 h k (mem_univ k)
    simp [h, hz]
  · field_simp

/-- **Proposition (the Price equation).** Take a finite population of parents with the trait $z$ and
the fitness $w$, which is the number of offspring. The mean of the trait changes from the parents to
the offspring by $\mathrm{cov}(w, z) / \bar w$ plus the mean of $w \, \Delta z$ over the parents,
divided by $\bar w$. Here $\Delta z$ is the mean trait of the offspring of a parent minus the trait
of that parent. The first part is selection, and the second part is the change from parent to
offspring. Assumed: a finite population, each offspring has its parents in this population, and
there is at least one offspring, so the mean fitness is above 0. With two parents, each counts the
offspring as one half. Not claimed: a cause of the covariance, or the value of either part in later
generations. -/
@[book "prop:e1-06-price"]
theorem price (D : Descent ι κ) :
    popMean D.youngTrait - popMean D.parentTrait =
      popCov D.fitness D.parentTrait / popMean D.fitness +
        popMean (fun i => D.fitness i * D.change i) / popMean D.fitness := by
  have := D.parents_exist
  have := D.young_exist
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hk : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hyoung : ∑ i, ∑ k, D.part k i * D.youngTrait k = ∑ k, D.youngTrait k := by
    rw [sum_comm]
    simp_rw [← sum_mul, D.part_sum, one_mul]
  have hchange : ∑ i, D.fitness i * D.change i =
      ∑ k, D.youngTrait k - ∑ i, D.fitness i * D.parentTrait i := by
    simp_rw [D.fitness_mul_change]
    rw [sum_sub_distrib, hyoung]
  rw [popCov_eq]
  simp only [popMean, hchange, D.sum_fitness]
  field_simp
  ring

/-- Each offspring has one parent, as in a clone or in the line of the mothers. -/
def ofParent [DecidableEq ι] [Nonempty κ] (z : ι → ℝ) (y : κ → ℝ) (parent : κ → ι) :
    Descent ι κ where
  parentTrait := z
  youngTrait := y
  part k i := if parent k = i then 1 else 0
  part_nonneg k i := by split_ifs <;> norm_num
  part_sum k := by simp
  young_exist := inferInstance

/-- With one parent for each offspring, the fitness is the number of offspring. -/
theorem fitness_ofParent [DecidableEq ι] [Nonempty κ] (z : ι → ℝ) (y : κ → ℝ) (parent : κ → ι)
    (i : ι) : (ofParent z y parent).fitness i = #{k | parent k = i} := by
  simp [fitness, ofParent]

/-- Each offspring has a mother and a father, with the part one half each. -/
noncomputable def ofCouple [DecidableEq ι] [Nonempty κ] (z : ι → ℝ) (y : κ → ℝ)
    (mother father : κ → ι) : Descent ι κ where
  parentTrait := z
  youngTrait := y
  part k i := ((if mother k = i then 1 else 0) + (if father k = i then 1 else 0)) / 2
  part_nonneg k i := by positivity
  part_sum k := by
    rw [← sum_div, sum_add_distrib]
    norm_num
  young_exist := inferInstance

/-! ### The breeder's equation -/

/-- The value of the parents of offspring `k`: the trait of its one parent, or the mean of the
traits of its two parents. -/
def parentValue (D : Descent ι κ) (k : κ) : ℝ := ∑ i, D.part k i * D.parentTrait i

/-- With one parent for each offspring, the value is the trait of that parent. -/
theorem parentValue_ofParent [DecidableEq ι] [Nonempty κ] (z : ι → ℝ) (y : κ → ℝ) (parent : κ → ι)
    (k : κ) : (ofParent z y parent).parentValue k = z (parent k) := by
  simp [parentValue, ofParent]

/-- The mean trait of all offspring whose parents have the value `v`. -/
noncomputable def meanOfYoungFrom (D : Descent ι κ) (v : ℝ) : ℝ :=
  (∑ k with D.parentValue k = v, D.youngTrait k) / #{k | D.parentValue k = v}

/-- The selection differential, `S` in the book: the mean trait of the parents, each counted by its
fitness, minus the mean trait of the whole population before selection. -/
noncomputable def selectionDifferential (D : Descent ι κ) : ℝ :=
  (∑ i, D.fitness i * D.parentTrait i) / (∑ i, D.fitness i) - popMean D.parentTrait

/-- The response, `R` in the book: the mean trait of the offspring minus the mean trait of the
population of the parents before selection. -/
noncomputable def response (D : Descent ι κ) : ℝ := popMean D.youngTrait - popMean D.parentTrait

/-- The selection differential is the first part of the Price equation. -/
theorem selectionDifferential_eq_cov (D : Descent ι κ) :
    D.selectionDifferential = popCov D.fitness D.parentTrait / popMean D.fitness := by
  have := D.parents_exist
  have := D.young_exist
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hk : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [popCov_eq, selectionDifferential]
  simp only [popMean, D.sum_fitness]
  field_simp

/-- The sum of the parent values over the offspring counts each parent by its fitness. -/
theorem sum_parentValue (D : Descent ι κ) :
    ∑ k, D.parentValue k = ∑ i, D.fitness i * D.parentTrait i := by
  unfold parentValue fitness
  rw [sum_comm]
  simp_rw [sum_mul]

end Descent

/-- The model of the breeder's equation: two generations in which the mean of the offspring of
parents with the value `v` lies on a line in `v`. The line goes through the mean of the population
and has the slope `h2`. -/
structure LinearInheritance (ι κ : Type*) [Fintype ι] [Fintype κ] extends Descent ι κ where
  /-- The slope of the line of offspring on parents, `h ^ 2` in the book. -/
  h2 : ℝ
  /-- For each value of the parents that occurs, the mean of the offspring is on the line. -/
  regression : ∀ k, toDescent.meanOfYoungFrom (toDescent.parentValue k) =
    popMean parentTrait + h2 * (toDescent.parentValue k - popMean parentTrait)

namespace LinearInheritance

/-- **Proposition (the breeder's equation).** Let the mean of the offspring of parents with the
value $z$ be the mean of the population plus $h^2$ times the distance of $z$ from that mean. Then
the response $R$ is $h^2 S$, where $S$ is the selection differential: the mean of the parents, each
counted by its number of offspring, minus the mean of the population. Assumed: the regression of
offspring on parents is this line, for all parent values that occur, and the surroundings do not
change the mean from one generation to the next. For offspring with two parents, the value $z$ is
the mean of the two. Each single offspring can lie off the line. Not claimed: that the line of a
real population is straight, or that $h^2$ stays the same in later generations. -/
@[book "prop:e1-06-breeders-equation"]
theorem response_eq (L : LinearInheritance ι κ) :
    L.response = L.h2 * L.selectionDifferential := by
  classical
  have := L.young_exist
  have hk : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set μ := popMean L.parentTrait with hμ
  have hsum : ∑ k, L.youngTrait k = ∑ k, (μ + L.h2 * (L.parentValue k - μ)) := by
    have hmaps : ∀ k ∈ (univ : Finset κ), L.parentValue k ∈ univ.image L.parentValue :=
      fun k hk => mem_image_of_mem _ hk
    rw [← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨k, -, rfl⟩ := mem_image.1 hv
    have hc : (#{j | L.parentValue j = L.parentValue k} : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.2 ⟨k, by simp⟩).ne'
    have hline := L.regression k
    rw [Descent.meanOfYoungFrom, div_eq_iff hc] at hline
    rw [hline, sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul,
      mul_comm]
  rw [Descent.response, Descent.selectionDifferential, L.sum_fitness, ← L.sum_parentValue, ← hμ,
    popMean, hsum]
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

end LinearInheritance

end Biology.E1
