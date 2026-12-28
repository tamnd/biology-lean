/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Probability.UniformOn
import Biology.E1.Ch04WhereVariationComesFrom
import Biology.E1.Ch05SelectionInTheWild
import Biology.E1.Ch06HowSelectionMovesATrait
import Biology.E1.Ch07Chance
import Biology.E1.Ch10WhySex

/-!
# E1: a witness for each model

A theorem on a model with no instance says nothing. This module gives an instance of each model of
the volume: cultures of independent cells, two clones, one gene under selection, two generations of
a small population, random draws, and a clone beside a sexual population. The numbers are made up.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Biology.E1

/-! ### Chapter 4: cultures of independent cells -/

/-- One cell that mutates (`true`) with the chance `p`. -/
noncomputable def cellLaw (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem isProbabilityMeasure_cellLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (cellLaw p) :=
  ⟨by simp [cellLaw, ← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]⟩

theorem measurableSet_cell {N : ℕ} (i : Fin N) :
    MeasurableSet {ω : Fin N → Bool | ω i = true} :=
  show MeasurableSet ((fun ω : Fin N → Bool => ω i) ⁻¹' {true}) from
    measurable_pi_apply i (measurableSet_singleton true)

/-- In a product measure each cell has the chance of its own law. -/
theorem prob_cell {N : ℕ} (μ : Measure Bool) [IsProbabilityMeasure μ] (i : Fin N) :
    (Measure.pi fun _ : Fin N => μ).real {ω | ω i = true} = μ.real {true} :=
  (measurePreserving_eval (fun _ : Fin N => μ) i).measureReal_preimage
    (measurableSet_singleton true).nullMeasurableSet

/-- In a product measure the cells are independent. -/
theorem iIndepSet_cell {N : ℕ} (μ : Measure Bool) [IsProbabilityMeasure μ] :
    iIndepSet (fun i : Fin N => {ω : Fin N → Bool | ω i = true}) (Measure.pi fun _ => μ) := by
  have hind : iIndepFun (fun (i : Fin N) (ω : Fin N → Bool) => ω i) (Measure.pi fun _ => μ) :=
    iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id
  rw [iIndepSet_iff_meas_biInter measurableSet_cell]
  intro s
  have h := hind.measure_inter_preimage_eq_mul s (sets := fun _ => {true})
    fun _ _ => measurableSet_singleton true
  simpa only [Set.preimage, Set.mem_singleton_iff] using h

/-- A culture of `N` independent cells, for each mean number `m` of mutants from 0 to `N`. -/
noncomputable def independentCells {N : ℕ} {m : ℝ} (hN : 0 < N) (h0 : 0 ≤ m) (h1 : m ≤ N) :
    MutatingCulture (Measure.pi fun _ : Fin N => cellLaw (m / N)) N m :=
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 ≤ m / N := by positivity
  have := isProbabilityMeasure_cellLaw hp0 ((div_le_one hN').2 h1)
  { mutates := fun i => {ω | ω i = true}
    measurable := measurableSet_cell
    chance := fun i => by
      rw [prob_cell]
      simp [cellLaw, measureReal_def, hp0]
    indep := iIndepSet_cell _ }

/-- Larger and larger cultures with the same mean number `m` of mutants. The first culture has at
least `m` cells, so each chance `m / N` is at most 1. -/
noncomputable def growingCultures {m : ℝ} (h0 : 0 ≤ m) (k : ℕ) :
    MutatingCulture (Measure.pi fun _ : Fin (k + (⌈m⌉₊ + 1)) => cellLaw (m / ↑(k + (⌈m⌉₊ + 1))))
      (k + (⌈m⌉₊ + 1)) m :=
  independentCells (by omega) h0 <| (Nat.le_ceil m).trans (by exact_mod_cast (by omega))

/-- The cultures of the witness meet the assumptions of the proposition of Chapter 4, for each mean
number of mutants. -/
example {m : ℝ} (h0 : 0 ≤ m) :
    Tendsto (fun k => (Measure.pi fun _ : Fin (k + (⌈m⌉₊ + 1)) =>
      cellLaw (m / ↑(k + (⌈m⌉₊ + 1)))).real (growingCultures h0 k).noMutant)
      atTop (𝓝 (Real.exp (-m))) :=
  (MutatingCulture.prob_noMutant_and_tendsto (tendsto_add_atTop_nat _) (growingCultures h0)).2

/-! ### Chapter 5: two clones -/

/-- Two clones from the sizes `a` and `b`, where each member of the second leaves `g` members and
each member of the first leaves `w * g`. -/
def steadyClones (a b w g : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hg : 0 < g) : TwoClones where
  first t := a * (w * g) ^ t
  second t := b * g ^ t
  young _ := g
  fitness := w
  first_nonneg := by simpa using ha
  second_pos := by simpa using hb
  young_pos _ := hg
  first_next t := by ring
  second_next t := by ring

/-- One cell in a hundred with the relative fitness 11 / 10: its share tends to 1. -/
example : Tendsto (steadyClones 1 99 (11 / 10) 2 (by norm_num) (by norm_num) (by norm_num)).share
    atTop (𝓝 1) :=
  TwoClones.tendsto_share _ (by norm_num [steadyClones])
    (by norm_num [steadyClones, TwoClones.share])

/-! ### Chapter 6: one gene, and two generations -/

/-- One gene with the shares `p` and `1 - p`, for each `p` from 0 to 1 and all fitnesses above 0. -/
def oneGene (p w11 w12 w22 : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (h11 : 0 < w11) (h12 : 0 < w12)
    (h22 : 0 < w22) : OneGeneSelection where
  share
    | .A => p
    | .a => 1 - p
  share_nonneg
    | .A => h0
    | .a => sub_nonneg.2 h1
  share_sum := by ring
  zygote x y := (match x with | .A => p | .a => 1 - p) * (match y with | .A => p | .a => 1 - p)
  random_mating x y := by cases x <;> cases y <;> rfl
  w11 := w11
  w12 := w12
  w22 := w22
  mean_pos := by
    simp only [sum_allele, genotypeFitness]
    have hq : 0 ≤ 1 - p := sub_nonneg.2 h1
    rcases h0.eq_or_lt with rfl | hp
    · simpa using h22
    · positivity

/-- With the shares one half and the fitnesses 3, 2 and 1, the share of `A` goes from 1 / 2 to
5 / 8. -/
example : (oneGene (1 / 2) 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).nextShare = 5 / 8 := by
  norm_num [OneGeneSelection.nextShare, OneGeneSelection.meanFitness, sum_allele, oneGene,
    genotypeFitness, gameteShare]

/-- Two parents with the traits 0 and 4. The first has one offspring with the trait 1, and the
second has two offspring with the traits 2 and 4. -/
def smallFamily : Descent (Fin 2) (Fin 3) := .ofParent ![0, 4] ![1, 2, 4] ![0, 1, 1]

/-- The values of the parents of the three offspring. -/
theorem smallFamily_parentValue (k : Fin 3) : smallFamily.parentValue k = ![0, 4, 4] k := by
  rw [smallFamily, Descent.parentValue_ofParent]
  fin_cases k <;> rfl

/-- The first parent has one offspring and the second has two. -/
theorem smallFamily_fitness (i : Fin 2) : smallFamily.fitness i = ![1, 2] i := by
  have h : ∀ i : Fin 2, Finset.card {k : Fin 3 | (![0, 1, 1] : Fin 3 → Fin 2) k = i} =
      (![1, 2] : Fin 2 → ℕ) i := by decide
  rw [smallFamily, Descent.fitness_ofParent, h]
  fin_cases i <;> simp

theorem smallFamily_mean : popMean smallFamily.parentTrait = 2 := by
  norm_num [popMean, smallFamily, Descent.ofParent, Fin.sum_univ_two]

/-- In the small population the mean of the offspring lies on a line with the slope one half, and
the two offspring of the second parent lie off the line. -/
noncomputable def smallLine : LinearInheritance (Fin 2) (Fin 3) where
  toDescent := smallFamily
  h2 := 1 / 2
  regression k := by
    have h0 : smallFamily.meanOfYoungFrom 0 = 1 := by
      have hs : ({k | smallFamily.parentValue k = 0} : Finset (Fin 3)) = {0} := by
        ext k
        rw [Finset.mem_filter, smallFamily_parentValue]
        fin_cases k <;> simp
      rw [Descent.meanOfYoungFrom, hs]
      simp [smallFamily, Descent.ofParent]
    have h4 : smallFamily.meanOfYoungFrom 4 = 3 := by
      have hs : ({k | smallFamily.parentValue k = 4} : Finset (Fin 3)) = {1, 2} := by
        ext k
        rw [Finset.mem_filter, smallFamily_parentValue]
        fin_cases k <;> simp
      rw [Descent.meanOfYoungFrom, hs, Finset.sum_pair (by decide), Finset.card_pair (by decide)]
      norm_num [smallFamily, Descent.ofParent]
    rw [smallFamily_mean, smallFamily_parentValue]
    fin_cases k
    · refine h0.trans ?_
      norm_num
    · refine h4.trans ?_
      norm_num
    · refine h4.trans ?_
      norm_num

/-- The selection differential of the small population is 2 / 3, and the response is 1 / 3. Neither
is 0, so the witness is not the case with no selection. -/
example : smallLine.selectionDifferential = 2 / 3 ∧ smallLine.response = 1 / 3 := by
  change smallFamily.selectionDifferential = 2 / 3 ∧ smallFamily.response = 1 / 3
  rw [Descent.selectionDifferential, Descent.response, smallFamily_mean]
  simp_rw [smallFamily_fitness]
  constructor <;>
    norm_num [smallFamily, Descent.ofParent, popMean, Fin.sum_univ_two, Fin.sum_univ_three]

/-! ### Chapter 7: random draws -/

/-- `N` independent draws with replacement, each with the same chance for all `N` copies. -/
noncomputable def drawLaw (N : ℕ) : Measure (Fin N → Fin N) :=
  Measure.pi fun _ => uniformOn Set.univ

instance (N : ℕ) [NeZero N] : IsProbabilityMeasure (drawLaw N) := by
  unfold drawLaw
  infer_instance

/-- The model of drift, for each size `N` above 0. -/
noncomputable def fairDraws (N : ℕ) [NeZero N] : RandomDraws (drawLaw N) N where
  source i ω := ω i
  measurable := measurable_pi_apply
  uniform i j := by
    have h := (measurePreserving_eval (fun _ : Fin N => (uniformOn Set.univ : Measure (Fin N))) i)
      |>.measureReal_preimage (measurableSet_singleton j).nullMeasurableSet
    refine h.trans ?_
    simp [measureReal_def, uniformOn_univ]
  indep _ _ hij := (iIndepFun_pi (μ := fun _ : Fin N => (uniformOn Set.univ : Measure (Fin N)))
    (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hij

/-- Ten copies, two of them of one variant: the chance that two random copies differ is 0.32 now,
and its expected value in the next generation is 0.288. -/
example : variety (fun i : Fin 10 => decide (i < 2)) = 0.32 ∧
    ∫ ω, variety ((fairDraws 10).next (fun i : Fin 10 => decide (i < 2)) ω) ∂drawLaw 10 =
      0.288 := by
  have h : variety (fun i : Fin 10 => decide (i < 2)) = 0.32 := by
    have hc : Finset.card {x : Fin 10 × Fin 10 | decide (x.1 < 2) ≠ decide (x.2 < 2)} = 32 := by
      decide
    rw [variety, hc]
    norm_num
  refine ⟨h, ?_⟩
  rw [RandomDraws.integral_variety_next, h]
  norm_num

/-! ### Chapter 10: a clone beside a sexual population -/

/-- One clone female beside a hundred sexual females and a hundred males. Each mother has four
young, and one half of the young live to breed. The sexual population stays as it is, and the clone
doubles. -/
noncomputable def oneCloneFemale : CloneBesideSex where
  clone t := 2 ^ t
  females _ := 100
  males _ := 100
  young _ := 4
  survival _ := 1 / 2
  daughters _ := 200
  sons _ := 200
  females_pos := by norm_num
  young_pos _ := by norm_num
  survival_pos _ := by norm_num
  daughters_add_sons _ := by norm_num
  half_sons _ := by norm_num
  clone_next t := by ring
  females_next _ := by norm_num
  males_next _ := by norm_num

end Biology.E1
