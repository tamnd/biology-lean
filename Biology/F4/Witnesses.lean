/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Biology.F4.Ch04TheUnit
import Biology.F4.Ch08HowSureAreYou
import Biology.F4.Ch10ThePValue
import Biology.F4.Ch12Counts

/-!
# F4: a witness for each model

The theorems of this volume are about four models: looks at one unit, a sample of independent
measurements, exchangeable units, and a sample of yes or no units. A theorem on a model with no
instance says nothing. This module gives an instance of each model, made from tosses of a fair coin.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Biology.F4

/-- One toss of a fair coin. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The value of a toss: 1 for heads and 0 for tails. -/
def coinValue (b : Bool) : ℝ := if b then 1 else 0

/-- `n` independent tosses of a fair coin. -/
noncomputable def tosses (n : ℕ) : Measure (Fin n → Bool) := Measure.pi fun _ => coin

instance (n : ℕ) : IsProbabilityMeasure (tosses n) := by
  unfold tosses
  infer_instance

/-- The law of each toss is the law of the coin. -/
theorem map_toss {n : ℕ} (i : Fin n) : (tosses n).map (fun ω => ω i) = coin :=
  (measurePreserving_eval (fun _ : Fin n => coin) i).map_eq

theorem measurable_toss {n : ℕ} (i : Fin n) :
    Measurable fun ω : Fin n → Bool => coinValue (ω i) :=
  (measurable_of_finite coinValue).comp (measurable_pi_apply i)

theorem iIndepFun_toss (n : ℕ) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → Bool) => coinValue (ω i)) (tosses n) :=
  iIndepFun_pi (X := fun _ => coinValue) fun _ => (measurable_of_finite coinValue).aemeasurable

/-- The mean of a toss is one half. -/
theorem integral_toss {n : ℕ} (i : Fin n) : ∫ ω, coinValue (ω i) ∂tosses n = 1 / 2 := by
  have h := integral_map (μ := tosses n) (measurable_pi_apply i).aemeasurable
    (measurable_of_finite coinValue).aestronglyMeasurable
  have hint : ∀ b : Bool, Integrable coinValue ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun b =>
    Integrable.smul_measure .of_finite (by simp)
  rw [← h, map_toss, coin, integral_add_measure (hint _) (hint _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [coinValue]

/-- The tosses of a fair coin are a yes or no sample with the chance one half. -/
noncomputable def coinYesNo (n : ℕ) : YesNoSample (tosses n) n where
  unit i ω := coinValue (ω i)
  chance := 1 / 2
  measurable := measurable_toss
  yes_or_no i ω := by cases ω i <;> simp [coinValue]
  sameChance := integral_toss
  indep _ _ hij := (iIndepFun_toss n).indepFun hij

/-- The variance of a toss is one quarter. -/
theorem variance_toss {n : ℕ} (i : Fin n) :
    Var[fun ω => coinValue (ω i); tosses n] = 1 / 4 := by
  have h := (coinYesNo n).variance_unit i
  norm_num [coinYesNo] at h ⊢
  exact h

/-- The tosses of a fair coin are an independent sample with the standard deviation one half. -/
noncomputable def coinSample (n : ℕ) : IndependentSample (tosses n) n where
  unit i ω := coinValue (ω i)
  sd := 1 / 2
  sd_nonneg := by norm_num
  memLp := (coinYesNo n).memLp_unit
  sameSpread i := by rw [variance_toss]; norm_num
  indep _ _ hij := (iIndepFun_toss n).indepFun hij

/-- The tosses of a fair coin are exchangeable. -/
noncomputable def coinExchangeable (n : ℕ) : ExchangeableUnits (tosses n) (Fin n) :=
  .ofIndependent (fun i ω => coinValue (ω i)) measurable_toss (iIndepFun_toss n) fun i j => by
    have h : ∀ k : Fin n, (tosses n).map (fun ω => coinValue (ω k)) = coin.map coinValue :=
      fun k => by
        rw [← map_toss k, Measure.map_map (measurable_of_finite coinValue) (measurable_pi_apply k)]
        rfl
    rw [h i, h j]

/-- Looks at one unit, from `m + 1` tosses: the first toss is the value of the unit, and each look
adds a toss of its own. -/
noncomputable def coinLooks (m : ℕ) : ClusteredLooks (tosses (m + 1)) m :=
  .ofUnitAndError (b := 1 / 4) (w := 1 / 4) (fun ω => coinValue (ω 0))
    (fun i ω => coinValue (ω i.succ)) (by norm_num) ((coinYesNo (m + 1)).memLp_unit 0)
    (fun i => (coinYesNo (m + 1)).memLp_unit i.succ) (variance_toss 0)
    (fun i => variance_toss i.succ)
    (fun i => ((iIndepFun_toss (m + 1)).indepFun (Fin.succ_ne_zero i).symm).covariance_eq_zero
      ((coinYesNo (m + 1)).memLp_unit 0) ((coinYesNo (m + 1)).memLp_unit i.succ))
    fun i j hij => ((iIndepFun_toss (m + 1)).indepFun
      fun h => hij (Fin.succ_injective m h)).covariance_eq_zero
      ((coinYesNo (m + 1)).memLp_unit i.succ) ((coinYesNo (m + 1)).memLp_unit j.succ)

/-- Two of these looks have the correlation one half, so the model holds more than the two easy
cases `r = 0` and `r = 1`. -/
theorem coinLooks_corr (m : ℕ) : (coinLooks m).corr = 1 / 2 := by
  norm_num [coinLooks, ClusteredLooks.ofUnitAndError]

end Biology.F4
