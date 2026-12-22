/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance
import Biology.Core

/-!
# C1 Chapter 2: Why cells are small

This module states and proves the Lean boxes of Chapter 2 of the volume C1.

* Surface over volume. It is `3 / r` for a ball of radius `r` and `6 / a` for a cube of edge `a`.
  For a body of any shape, when all lengths grow by the factor `L`, it falls by the factor `L`. A
  cube cut into `k ^ 3` equal cubes has `k` times the surface.
* The random walk. A molecule makes independent steps with one law and the mean zero. The mean
  square displacement after `n` steps is `n` times that of one step. In numbers with units, it is
  `2 d D t` in `d` dimensions.
* The crossing time `L ^ 2 / (2 d D)`, at which the mean square displacement is `L ^ 2`. It grows
  as the square of the length.
* The largest round cell that lives on what diffuses to it has the radius `√(3 D c / m)`.

Lean checks these models. Measurements of cells and of molecules say where the models hold.

Each declaration that carries a statement of the book has the attribute `@[book "<label>"]` with
the label of the book.
-/

open MeasureTheory ProbabilityTheory Module
open scoped Pointwise ENNReal NNReal

namespace Biology.C1

/-! ### Surface over volume -/

/-- Space with three dimensions and the usual distance. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The volume of a body `B`, a set of points of space. -/
noncomputable def bodyVolume (B : Set Space) : ℝ := (volume B).toReal

/-- The surface of a body `B`: the size of its border, by the Hausdorff measure of dimension 2.
Mathlib leaves out the constant factor `π / 4` of this measure, the same for each body, so a
comparison of two bodies does not depend on it. -/
noncomputable def bodySurface (B : Set Space) : ℝ := (μH[2] (frontier B)).toReal

/-- When all lengths of a body grow by the factor `L`, its volume grows by `L ^ 3`. -/
theorem bodyVolume_smul {L : ℝ} (hL : 0 < L) (B : Set Space) :
    bodyVolume (L • B) = L ^ 3 * bodyVolume B := by
  unfold bodyVolume
  rw [Measure.addHaar_smul_of_nonneg _ hL.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- When all lengths of a body grow by the factor `L`, its surface grows by `L ^ 2`. -/
theorem bodySurface_smul {L : ℝ} (hL : 0 < L) (B : Set Space) :
    bodySurface (L • B) = L ^ 2 * bodySurface B := by
  have hf : frontier (L • B) = L • frontier B :=
    ((Homeomorph.smulOfNeZero L hL.ne').image_frontier B).symm
  unfold bodySurface
  rw [hf, Measure.hausdorffMeasure_smul₀ zero_le_two hL.ne', ENNReal.toReal_smul, NNReal.smul_def,
    smul_eq_mul]
  congr 1
  simp [abs_of_pos hL]

/-- **Theorem (surface over volume falls as one over the length).** Let all lengths of a body grow
by the factor $L > 0$, with no change of shape. Then the surface for each unit of volume is
$1/L$ times what it was. Assumed: the large body is an exact copy of the small one at another
scale. The body may have any shape. Not claimed: that a cell keeps its shape when it grows; flat,
long and folded cells do not. -/
@[book "thm:surface-volume-scaling"]
theorem surface_div_volume_smul {L : ℝ} (hL : 0 < L) (B : Set Space) :
    bodySurface (L • B) / bodyVolume (L • B) = 1 / L * (bodySurface B / bodyVolume B) := by
  rw [bodySurface_smul hL, bodyVolume_smul hL]
  have := hL.ne'
  field_simp

/-- The volume of a ball of radius `r` is `4 / 3 * π * r ^ 3`. -/
theorem bodyVolume_ball (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    bodyVolume (Metric.ball x r) = 4 / 3 * Real.pi * r ^ 3 := by
  unfold bodyVolume
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The surface of a sphere of radius `r`, by the formula of school geometry. -/
noncomputable def sphereSurface (r : ℝ) : ℝ := 4 * Real.pi * r ^ 2

/-- The formula for the surface of a sphere agrees with the volume of the ball: it is the rate at
which the volume grows with the radius. A thin skin has the volume surface times thickness. -/
theorem hasDerivAt_bodyVolume_ball {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => bodyVolume (Metric.ball (0 : Space) s)) (sphereSurface r) r := by
  have h : HasDerivAt (fun s : ℝ => 4 / 3 * Real.pi * s ^ 3) (sphereSurface r) r := by
    refine ((hasDerivAt_pow 3 r).const_mul (4 / 3 * Real.pi)).congr_deriv ?_
    unfold sphereSurface
    norm_num
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with s hs
  exact bodyVolume_ball 0 hs.le

/-- **Proposition (surface over volume of a sphere).** A round cell of radius $r$ has the surface
$4 \pi r^2$, the volume $\tfrac43 \pi r^3$ and so the surface $3/r$ for each unit of volume.
Assumed: the cell is a perfect ball with a smooth skin. The volume is that of the ball in Mathlib,
and the surface is the school formula, which is the rate of growth of that volume with the radius.
Not claimed: that a real cell is round or smooth. -/
@[book "prop:sphere-surface-volume"]
theorem sphere_surface_div_volume (x : Space) {r : ℝ} (hr : 0 < r) :
    sphereSurface r / bodyVolume (Metric.ball x r) = 3 / r := by
  rw [bodyVolume_ball x hr.le]
  unfold sphereSurface
  have := Real.pi_pos.ne'
  field_simp

/-- A cube of edge `a`: the points of space whose three coordinates are between `0` and `a`. -/
def cube (a : ℝ) : Set Space := {x | ∀ i, x i ∈ Set.Icc 0 a}

/-- The volume of a cube of edge `a` is `a ^ 3`. -/
theorem bodyVolume_cube {a : ℝ} (ha : 0 ≤ a) : bodyVolume (cube a) = a ^ 3 := by
  have h : cube a = (WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' Set.Icc 0 (fun _ => a) := by
    ext x
    simp [cube, Set.mem_Icc, Pi.le_def, forall_and]
  unfold bodyVolume
  rw [h, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [ENNReal.toReal_pow, ENNReal.toReal_ofReal ha]

/-- The surface of a cube of edge `a`: six square faces. -/
def cubeSurface (a : ℝ) : ℝ := 6 * a ^ 2

/-- **Proposition (surface over volume of a cube).** A cube of edge $a$ has six faces of area
$a^2$, the volume $a^3$ and so the surface $6/a$ for each unit of volume. Assumed: flat faces and
sharp edges, as in a cube of gelatin. The volume is that of the set of points in Mathlib, and the
surface is six times the area of a square. Not claimed: that a cell is a cube. -/
@[book "prop:cube-surface-volume"]
theorem cube_surface_div_volume {a : ℝ} (ha : 0 < a) :
    cubeSurface a / bodyVolume (cube a) = 6 / a := by
  rw [bodyVolume_cube ha.le]
  unfold cubeSurface
  field_simp

/-- **Proposition (cut a cube into small cubes).** Cut a cube of edge $a$ into $k^3$ equal cubes
of edge $a/k$. The total volume stays the same, and the total surface is $k$ times as large. Two
pieces along each edge make 8 cubes with twice the surface, and four pieces along each edge make 64
cubes with four times the surface. Assumed: the cuts lose nothing. Not claimed: that a cell which
divides keeps its total volume at all times. -/
@[book "prop:cube-cut"]
theorem cube_cut {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ 3 * bodyVolume (cube (a / k)) = bodyVolume (cube a) ∧
      (k : ℝ) ^ 3 * cubeSurface (a / k) = k * cubeSurface a := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [bodyVolume_cube ha, bodyVolume_cube (by positivity)]
  unfold cubeSurface
  constructor <;> field_simp

/-! ### The random walk -/

/-- **Model (a random walk).** A molecule in a space of $d$ dimensions makes the steps
$X_0, X_1, X_2, \dots$. Four things are assumed. The size of a step has a finite mean square. The
steps are independent: a step does not depend on the other steps. All steps have one law. The mean
step is zero, so there is no current and no pull. The model leaves out walls, obstacles and
binding. -/
@[book "mod:random-walk"]
structure RandomWalk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ) where
  /-- The step number `i`, a random vector. -/
  step : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Each step has a finite mean square. -/
  memLp : ∀ i, MemLp (step i) 2 P
  /-- The steps are independent. -/
  indep : iIndepFun step P
  /-- Each step has the law of the first step. -/
  sameLaw : ∀ i, IdentDistrib (step i) (step 0) P P
  /-- The mean step is zero. -/
  mean_zero : P[step 0] = 0

namespace RandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

/-- The place of the molecule after `n` steps, from a start at zero. -/
def position (W : RandomWalk P d) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ Finset.range n, W.step i ω

/-- The mean square displacement after `n` steps: the mean of the square of the distance from the
start. -/
noncomputable def msd (W : RandomWalk P d) (n : ℕ) : ℝ := ∫ ω, ‖W.position n ω‖ ^ 2 ∂P

/-- The mean square length of one step. -/
noncomputable def stepSq (W : RandomWalk P d) : ℝ := ∫ ω, ‖W.step 0 ω‖ ^ 2 ∂P

theorem stepSq_nonneg (W : RandomWalk P d) : 0 ≤ W.stepSq :=
  integral_nonneg fun _ => sq_nonneg _

/-- The mean of each step is zero, for each coordinate. -/
theorem integral_step_apply [IsProbabilityMeasure P] (W : RandomWalk P d) (i : ℕ) (k : Fin d) :
    ∫ ω, W.step i ω k ∂P = 0 := by
  have h0 : ∫ ω, W.step i ω ∂P = 0 := (W.sameLaw i).integral_eq.trans W.mean_zero
  have hint : Integrable (W.step i) P := (W.memLp i).integrable one_le_two
  have h := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint
  rw [h0, map_zero] at h
  exact h

/-- The mean square of one coordinate of the place is the sum of the mean squares of that
coordinate of the steps: for independent steps with mean zero, the variances add. -/
theorem integral_position_apply_sq [IsProbabilityMeasure P] (W : RandomWalk P d) (n : ℕ)
    (k : Fin d) :
    ∫ ω, W.position n ω k ^ 2 ∂P = ∑ i ∈ Finset.range n, ∫ ω, W.step i ω k ^ 2 ∂P := by
  have hL : ∀ i, MemLp (fun ω => W.step i ω k) 2 P := fun i => (W.memLp i).eval_piLp k
  have hvar : ∀ i, Var[fun ω => W.step i ω k; P] = ∫ ω, W.step i ω k ^ 2 ∂P := fun i =>
    variance_of_integral_eq_zero (hL i).aemeasurable (W.integral_step_apply i k)
  have hpos : (fun ω => W.position n ω k) = ∑ i ∈ Finset.range n, fun ω => W.step i ω k := by
    ext ω
    simp [position]
  have hmean : ∫ ω, W.position n ω k ∂P = 0 := by
    have : ∀ ω, W.position n ω k = ∑ i ∈ Finset.range n, W.step i ω k := fun ω => by
      simp [position]
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ => (hL i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => W.integral_step_apply i k
  have hm : AEMeasurable (fun ω => W.position n ω k) P := by
    rw [hpos]
    exact Finset.aemeasurable_sum _ fun i _ => (hL i).aemeasurable
  have hind : Set.Pairwise ↑(Finset.range n)
      fun i j => (fun ω => W.step i ω k) ⟂ᵢ[P] (fun ω => W.step j ω k) := fun i _ j _ hij =>
    (W.indep.indepFun hij).comp (φ := fun x : EuclideanSpace ℝ (Fin d) => x k)
      (ψ := fun x : EuclideanSpace ℝ (Fin d) => x k) (by fun_prop) (by fun_prop)
  rw [← variance_of_integral_eq_zero hm hmean, hpos,
    IndepFun.variance_sum (fun i _ => hL i) hind]
  exact Finset.sum_congr rfl fun i _ => hvar i

/-- **Theorem (the mean square displacement of a random walk).** After $n$ steps the mean of the
square of the distance from the start is $n$ times the mean square length of one step. So a
molecule goes twice as far, in this sense, only in four times the steps. Assumed: the steps are
independent, have one law with a finite mean square, and have the mean zero, in any number of
dimensions. Not claimed: where one single molecule is, or that a molecule in a crowded cell makes
independent steps. -/
@[book "thm:random-walk-msd"]
theorem msd_eq [IsProbabilityMeasure P] (W : RandomWalk P d) (n : ℕ) :
    W.msd n = n * W.stepSq := by
  have hsplit : ∀ f : Ω → EuclideanSpace ℝ (Fin d), MemLp f 2 P →
      ∫ ω, ‖f ω‖ ^ 2 ∂P = ∑ k, ∫ ω, f ω k ^ 2 ∂P := fun f hf => by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integral_finsetSum _ fun k _ => (hf.eval_piLp k).integrable_sq
  have hpos : MemLp (W.position n) 2 P := memLp_finsetSum _ fun i _ => W.memLp i
  have hsame : ∀ i, ∫ ω, ‖W.step i ω‖ ^ 2 ∂P = W.stepSq := fun i =>
    ((W.sameLaw i).comp (u := fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2)
      (by fun_prop)).integral_eq
  unfold msd
  rw [hsplit _ hpos]
  simp_rw [W.integral_position_apply_sq n]
  rw [Finset.sum_comm]
  simp_rw [← hsplit _ (W.memLp _), hsame]
  simp

/-- **Corollary (unit steps).** When each step has the length 1, the mean square displacement after
$n$ steps is $n$. Assumed: the model of the random walk, and steps of length 1 in any direction
that chance picks. This is the check of the simulation `walk`; the theorem is on real numbers and
does not check the program. -/
@[book "cor:unit-step-walk"]
theorem msd_of_unit_step [IsProbabilityMeasure P] (W : RandomWalk P d)
    (h : ∀ᵐ ω ∂P, ‖W.step 0 ω‖ = 1) (n : ℕ) : W.msd n = n := by
  have h1 : W.stepSq = 1 := by
    unfold stepSq
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (h.mono fun ω hω => by simp [hω])]
    simp
  rw [W.msd_eq, h1, mul_one]

/-- The diffusion coefficient of a walk in `d` dimensions whose steps take the time `τ`: the mean
square step over `2 d τ`. -/
noncomputable def diffusionCoeff (W : RandomWalk P d) (τ : ℝ) : ℝ := W.stepSq / (2 * d * τ)

/-- **Corollary (the law of diffusion).** Let each step take the time $\tau$, and let
$D = \langle a^2 \rangle / (2 d \tau)$ be the diffusion coefficient, with $\langle a^2 \rangle$ the
mean square length of a step and $d$ the number of dimensions. At the time $t = n \tau$ the mean
square displacement is $2 d D t$. Assumed: the model of the random walk and steps of equal
duration. Not claimed: that $D$ is the same in water and in a cell; it is measured. -/
@[book "cor:diffusion-law"]
theorem msd_eq_diffusion [IsProbabilityMeasure P] (W : RandomWalk P d) (hd : 0 < d) {τ : ℝ}
    (hτ : 0 < τ) (n : ℕ) : W.msd n = 2 * d * W.diffusionCoeff τ * (n * τ) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have := hτ.ne'
  rw [W.msd_eq]
  unfold diffusionCoeff
  field_simp

end RandomWalk

/-- A step of one unit to the right or to the left along a line, each with the chance one half. -/
noncomputable def coinStep : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 (-1))

instance : IsProbabilityMeasure coinStep :=
  ⟨by simp [coinStep, ENNReal.inv_two_add_inv_two]⟩

/-- A witness: the walk of a coin meets all the assumptions of the model. It goes one unit to the
right or to the left at each step, so its steps have the length 1. -/
theorem exists_coinWalk : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (W : RandomWalk P 1), ∀ᵐ ω ∂P, ‖W.step 0 ω‖ = 1 := by
  obtain ⟨Ω, mΩ, P, X, hX, hlaw, hind, hP⟩ := exists_iid ℕ coinStep
  have hnorm : ∀ᵐ x ∂coinStep, ‖x‖ = 1 := by
    rw [coinStep, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff (c := 2⁻¹) (by simp),
      Measure.ae_ennreal_smul_measure_iff (c := 2⁻¹) (by simp), ae_dirac_eq, ae_dirac_eq]
    simp
  have hnormX : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ = 1 := fun i =>
    (hlaw i).ae_iff (p := fun x => ‖x‖ = 1)
      (measurableSet_setOfPred.1 (measurableSet_eq_fun measurable_norm measurable_const)) |>.2
      hnorm
  have hmem : ∀ i, MemLp (X i) 2 P := fun i =>
    MemLp.of_bound (hX i).aestronglyMeasurable 1 ((hnormX i).mono fun ω h => h.le)
  refine ⟨Ω, mΩ, P, hP, ⟨X, hmem, hind, fun i => (hlaw i).identDistrib (hlaw 0), ?_⟩, hnormX 0⟩
  have hint : ∀ a : EuclideanSpace ℝ (Fin 1),
      Integrable (fun x => x) ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) := fun a =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [(hlaw 0).integral_eq, coinStep, integral_add_measure (hint _) (hint _),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ← smul_add]
  ext i
  simp [Subsingleton.elim i 0]

/-! ### The crossing time -/

/-- The crossing time of a length `L` by diffusion with the coefficient `D` in `d` dimensions. -/
noncomputable def crossingTime (d : ℕ) (D L : ℝ) : ℝ := L ^ 2 / (2 * d * D)

/-- **Derivation (the time to cross a length).** By the law of diffusion the mean square
displacement at the time $t$ is $2 d D t$. It is $L^2$ at exactly one time, $t = L^2/(2 d D)$.
Assumed: $D > 0$ and at least one dimension. This time is the scale of a crossing. Not claimed:
that each molecule needs this time; some are much faster and some much slower. -/
@[book "der:crossing-time"]
theorem msd_eq_sq_iff_crossingTime {d : ℕ} (hd : 0 < d) {D : ℝ} (hD : 0 < D) (L t : ℝ) :
    2 * d * D * t = L ^ 2 ↔ t = crossingTime d D L := by
  unfold crossingTime
  rw [eq_div_iff (by positivity), mul_comm]

/-- **Theorem (the crossing time grows as the square of the length).** Let the mean square
displacement of diffusing molecules be $L^2$ at the time $t$, and $(kL)^2$ at the time $t'$. Then
$t' = k^2 t$: ten times the length takes a hundred times as long. Assumed: the law of diffusion
with the same $D > 0$ over both lengths. Not claimed: that large cells wait so long; many stir
their contents or carry the cargo with motors. -/
@[book "thm:crossing-time-square"]
theorem crossingTime_sq {d : ℕ} (hd : 0 < d) {D : ℝ} (hD : 0 < D) {L k t t' : ℝ}
    (ht : 2 * d * D * t = L ^ 2) (ht' : 2 * d * D * t' = (k * L) ^ 2) : t' = k ^ 2 * t := by
  have h : 2 * d * D ≠ 0 := by positivity
  apply mul_left_cancel₀ h
  linear_combination ht' - k ^ 2 * ht

/-- **Proposition (the steps that a walk needs).** Let the mean square step of a random walk be
$a^2 > 0$. Its mean square displacement has reached $L^2$ after $n$ steps exactly when
$n \ge (L/a)^2$. So a length of 100 steps needs 10,000 steps. Assumed: the model of the random
walk. Not claimed: when one molecule first arrives. -/
@[book "prop:steps-to-cross"]
theorem RandomWalk.sq_le_msd_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (W : RandomWalk P d) {a : ℝ} (ha : 0 < a)
    (hstep : W.stepSq = a ^ 2) (L : ℝ) (n : ℕ) : L ^ 2 ≤ W.msd n ↔ (L / a) ^ 2 ≤ n := by
  rw [W.msd_eq, hstep, div_pow, div_le_iff₀ (by positivity)]

/-- **Proposition (two sizes of cell).** The time $R^2/(6D)$ for a protein with
$D = 10\ \mu m^2/s$ to leave a ball: about 0.42 s for the radius $5\ \mu m$ (between 0.41 s and
0.42 s), and more than one hour, 3600 s, for the radius $500\ \mu m$. Assumed: diffusion in three
dimensions with this $D$, lengths in micrometres and times in seconds. The value of $D$ is an
input, not a result. -/
@[book "prop:leave-cell-numbers"]
theorem crossingTime_numbers :
    0.41 < crossingTime 3 10 5 ∧ crossingTime 3 10 5 < 0.42 ∧ 3600 < crossingTime 3 10 500 := by
  unfold crossingTime
  norm_num

/-! ### The largest cell that diffusion can feed -/

/-- **Model (a round cell that diffusion feeds).** A round cell of radius $R$ is in still water. Far
away the food has the concentration $c$, and at the skin it is zero, because the cell takes in
each molecule that arrives. The cell uses the amount $m$ in each unit of its volume and of time. -/
@[book "mod:fed-cell"]
structure FedCell where
  /-- The diffusion coefficient of the food in the water. -/
  D : ℝ
  /-- The concentration of the food far from the cell. -/
  c : ℝ
  /-- The use of food for each unit of volume and of time. -/
  m : ℝ
  D_pos : 0 < D
  c_pos : 0 < c
  m_pos : 0 < m

/-- A witness: all three numbers are 1. -/
example : FedCell := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩

namespace FedCell

/-- What diffusion brings to the cell in each unit of time, `4 π D R c`, the steady flow into a ball
that takes in all that arrives. The formula is an assumption of the model. -/
noncomputable def supply (F : FedCell) (R : ℝ) : ℝ := 4 * Real.pi * F.D * R * F.c

/-- What the cell uses in each unit of time: `m` times its volume. -/
noncomputable def need (F : FedCell) (R : ℝ) : ℝ := F.m * bodyVolume (Metric.ball 0 R)

/-- **Theorem (the largest cell that diffusion can feed).** The supply $4 \pi D R c$ grows with the
radius, and the need $\tfrac43 \pi R^3 m$ grows with its cube. The supply covers the need exactly
when $R \le \sqrt{3 D c / m}$. Assumed: still water, a round cell that takes in all that arrives,
and the known formula for the steady flow to a ball. Not claimed: the size of a real cell; many
stir the water or use less inside. -/
@[book "thm:largest-fed-cell"]
theorem need_le_supply_iff (F : FedCell) {R : ℝ} (hR : 0 < R) :
    F.need R ≤ F.supply R ↔ R ≤ √(3 * F.D * F.c / F.m) := by
  have hm := F.m_pos
  have hD := F.D_pos
  have hc := F.c_pos
  have hk : 0 < 4 / 3 * Real.pi * R := by positivity
  rw [Real.le_sqrt' hR, le_div_iff₀ hm, need, supply, bodyVolume_ball 0 hR.le]
  constructor
  · intro h
    refine le_of_mul_le_mul_left ?_ hk
    linarith
  · intro h
    have := mul_le_mul_of_nonneg_left h hk.le
    linarith

end FedCell

end Biology.C1
