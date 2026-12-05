module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Overman, "Planning Against Learning
   in Rank-1 Games", arXiv:2608.18067, https://arxiv.org/abs/2608.18067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18067.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Train-Then-Harvest Minimal Dynamic Advantage

Formalizes Section 4 and Appendix A.4 (`app:train-harvest`) of William Overman,
*"Planning Against Learning in Rank-1 Games"* (`arXiv:2608.18067`):

- Principal Lambert `W` function on `[0, ∞)` characterized by `W(x) exp(W(x)) = x`
  (`main.tex:283`).
- **Example `ex:train-harvest`** (`main.tex:260-281`, `app:train-harvest` `main.tex:966-985`):
  the 2×2 rank-one game `A = [[0, 0], [0, 1]]`, `B = [[0, 1], [0, 0]]`, exact reward
  `R(τ) = (T - τ) σ(η τ)` for train-then-harvest, and optimality of placing all training
  before harvesting among all measurable admissible strategies.
- **Proposition `prop:lambert`** (`main.tex:285-304`, `main.tex:986-1010`): closed-form unique
  optimal switch time `τ*` and optimal value `R*_cont(0, T, A, B)` in both regimes
  `η T ≤ 2` and `η T > 2`.
- **Proposition `prop:linear-gap`** (`main.tex:308-321`, `main.tex:1012-1032`): for `L ∈ (2, 4]`
  and `η = L / T`, constant play attains at most `T / 2`, while dynamic play strictly
  outperforms constant play by `(W(e^{L - 1}) / L - 1 / 2) T > 0`.
-/

public section

open Finset Matrix MeasureTheory Set
open Cslib.GameTheory

namespace Papers.arxiv_2608_18067

section LambertW

/-- Auxiliary strictly increasing map `w ↦ w * exp w` on `[0, ∞)`. -/
private noncomputable def wew (w : ℝ) : ℝ := w * Real.exp w

private theorem strictMonoOn_wew : StrictMonoOn wew (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  simp only [wew]
  have ha0 : 0 ≤ a := ha
  have hexp : Real.exp a < Real.exp b := Real.exp_lt_exp.2 hab
  have h1 : a * Real.exp a ≤ a * Real.exp b :=
    mul_le_mul_of_nonneg_left hexp.le ha0
  have h2 : a * Real.exp b < b * Real.exp b :=
    mul_lt_mul_of_pos_right hab (Real.exp_pos b)
  exact h1.trans_lt h2

private theorem exists_wew_eq {x : ℝ} (hx : 0 ≤ x) : ∃ w ≥ 0, w * Real.exp w = x := by
  have hcont : ContinuousOn wew (Icc (0 : ℝ) x) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have h0 : wew 0 = 0 := by simp [wew]
  have hx_le : x ≤ wew x := by
    simp only [wew]
    have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
    nlinarith
  have hmem : x ∈ Icc (wew 0) (wew x) := ⟨h0.symm ▸ hx, hx_le⟩
  obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc hx hcont hmem
  exact ⟨w, hw.1, hweq⟩

/-- Principal branch of the Lambert `W` function on `[0, ∞)`, characterized by
`lambertW x ≥ 0` and `lambertW x * exp (lambertW x) = x` for `x ≥ 0` (`main.tex:283`). -/
noncomputable def lambertW (x : ℝ) : ℝ :=
  if h : 0 ≤ x then (exists_wew_eq h).choose else 0

/-- `lambertW x ≥ 0` for every `x : ℝ`. -/
theorem lambertW_nonneg (x : ℝ) : 0 ≤ lambertW x := by
  rw [lambertW]
  split_ifs with h
  · exact (exists_wew_eq h).choose_spec.1
  · exact le_refl 0

/-- Defining identity `lambertW x * exp (lambertW x) = x` for `x ≥ 0` (`main.tex:283`). -/
theorem lambertW_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    lambertW x * Real.exp (lambertW x) = x := by
  rw [lambertW, dite_eq_left hx]
  exact (exists_wew_eq hx).choose_spec.2

/-- Uniqueness characterization of `lambertW` on `[0, ∞)`. -/
theorem lambertW_eq_iff {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) :
    lambertW x = w ↔ w * Real.exp w = x := by
  constructor
  · rintro rfl
    exact lambertW_mul_exp hx
  · intro h
    exact strictMonoOn_wew.injOn (lambertW_nonneg x) hw
      ((lambertW_mul_exp hx).trans h.symm)

/-- `lambertW (w * exp w) = w` for `w ≥ 0`. -/
theorem lambertW_self_mul_exp {w : ℝ} (hw : 0 ≤ w) :
    lambertW (w * Real.exp w) = w :=
  (lambertW_eq_iff (mul_nonneg hw (Real.exp_pos w).le) hw).2 rfl

/-- `lambertW` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_lambertW : StrictMonoOn lambertW (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  by_contra hle
  push Not at hle
  have h1 : wew (lambertW b) ≤ wew (lambertW a) :=
    strictMonoOn_wew.monotoneOn (lambertW_nonneg b) (lambertW_nonneg a) hle
  simp only [wew, lambertW_mul_exp ha, lambertW_mul_exp hb] at h1
  linarith

/-- For `x > exp 1`, we have `1 < lambertW x`. -/
theorem one_lt_lambertW_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) : 1 < lambertW x := by
  have he1 : lambertW (Real.exp 1) = 1 := by
    have := lambertW_self_mul_exp zero_le_one
    simpa only [one_mul] using this
  rw [← he1]
  exact strictMonoOn_lambertW (Real.exp_pos 1).le ((Real.exp_pos 1).le.trans hx.le) hx

/-- For `x > 0`, `0 < lambertW x`. -/
theorem lambertW_pos {x : ℝ} (hx : 0 < x) : 0 < lambertW x := by
  have h0 : lambertW 0 = 0 := (lambertW_eq_iff (le_refl 0) (le_refl 0)).2 (by simp)
  rw [← h0]
  exact strictMonoOn_lambertW (le_refl 0) hx.le hx

end LambertW

section TrainHarvestSetup

/-- Optimizer payoff matrix `A = [[0, 0], [0, 1]]` of Example `ex:train-harvest`
(`eq:train-matrices`, `main.tex:264`). -/
def trainHarvestA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Learner payoff matrix `B = [[0, 1], [0, 0]]` of Example `ex:train-harvest`
(`eq:train-matrices`, `main.tex:266`). -/
def trainHarvestB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Entries of `trainHarvestA`. -/
@[simp]
theorem trainHarvestA_apply (i j : Fin 2) :
    trainHarvestA i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  rw [trainHarvestA, Matrix.of_apply]

/-- Entries of `trainHarvestB`. -/
@[simp]
theorem trainHarvestB_apply (i j : Fin 2) :
    trainHarvestB i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [trainHarvestB, Matrix.of_apply]

/-- Rank-one factorization `A + B = 1 * (0, 1)` (`main.tex:271`). -/
theorem trainHarvest_factorization :
    IsRankOneFactorization trainHarvestA trainHarvestB
      (fun _ ↦ 1) (fun j ↦ if j = 1 then 1 else 0) := by
  rw [isRankOneFactorization_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]

/-- The train-then-harvest game has rank exactly `1` (`main.tex:272`). -/
theorem trainHarvest_rank_eq_one : gameRank trainHarvestA trainHarvestB = 1 := by
  refine gameRank_eq_one_of_factorization trainHarvest_factorization ?_ ?_
  · intro h; have := congrFun h 0; norm_num at this
  · intro h; have := congrFun h 1; simp at this

/-- The train-then-harvest strategy: play row `0` (train) for `t < τ`, then row `1` (harvest)
(`main.tex:273-274`). -/
noncomputable def trainHarvestStrategy (τ : ℝ) : ℝ → Fin 2 → ℝ :=
  fun t i ↦ if t < τ then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)

/-- The train-then-harvest strategy is admissible for every `T` and `τ`. -/
theorem isAdmissibleStrategy_trainHarvestStrategy (T τ : ℝ) :
    IsAdmissibleStrategy T (trainHarvestStrategy τ) := by
  rw [isAdmissibleStrategy_iff]
  refine ⟨Measurable.of_eval fun i ↦ ?_, fun t _ ↦ ?_⟩
  · have hmeas : MeasurableSet (Iio τ) := measurableSet_Iio
    change Measurable (fun t ↦ if t ∈ Iio τ then (if i = 0 then (1 : ℝ) else 0)
      else (if i = 1 then 1 else 0))
    exact Measurable.ite hmeas measurable_const measurable_const
  · refine isMixedStrategy_iff.2 ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp only [trainHarvestStrategy] <;> split_ifs <;> norm_num
    · rw [Fin.sum_univ_two]
      simp only [trainHarvestStrategy]
      split_ifs <;> simp_all

/-- Closed-form train-then-harvest reward `R(τ) = (T - τ) σ(η τ)` (`eq:train-reward`,
`main.tex:275`). -/
noncomputable def trainHarvestReward (η T τ : ℝ) : ℝ :=
  (T - τ) * Real.sigmoid (η * τ)

/-- Equation lemma for `trainHarvestReward`. -/
theorem trainHarvestReward_eq (η T τ : ℝ) :
    trainHarvestReward η T τ = (T - τ) * Real.sigmoid (η * τ) := by
  rw [trainHarvestReward]

/-- Learner column-2 probability in train-then-harvest equals `Real.sigmoid (η * cumPlay x t 0)`. -/
theorem trainHarvest_learnerStrategy_one (η : ℝ) (x : ℝ → Fin 2 → ℝ) (t : ℝ) :
    learnerStrategy η trainHarvestB 0 x t 1 = Real.sigmoid (η * cumPlay x t 0) := by
  rw [learnerStrategy_eq_stateStrategy, stateStrategy_eq, softmax_eq, Fin.sum_univ_two]
  have h0 : (0 + trainHarvestBᵀ *ᵥ cumPlay x t) 0 = 0 := by
    simp [Matrix.mulVec, dotProduct]
  have h1 : (0 + trainHarvestBᵀ *ᵥ cumPlay x t) 1 = cumPlay x t 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [h0, h1, mul_zero, Real.exp_zero, Real.sigmoid_def]
  have hexp : Real.exp (η * cumPlay x t 0) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg]
  field_simp [hexp]
  ring

/-- Instantaneous payoff in train-then-harvest (`eq:train-functional`, `main.tex:975`). -/
theorem trainHarvest_contReward_eq {T : ℝ} (hT : 0 ≤ T) (η : ℝ) {x : ℝ → Fin 2 → ℝ}
    (hx : IsAdmissibleStrategy T x) :
    contReward η 0 T trainHarvestA trainHarvestB x =
      ∫ t in (0 : ℝ)..T, (1 - x t 0) * Real.sigmoid (η * cumPlay x t 0) := by
  rw [contReward_eq]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  have hxt := hx.isMixedStrategy ht
  have hsum : x t 0 + x t 1 = 1 := by simpa [Fin.sum_univ_two] using hxt.sum_eq_one
  have hx1 : x t 1 = 1 - x t 0 := by linarith
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, trainHarvestA_apply,
    zero_ne_one, false_and, ↓reduceIte, zero_mul, mul_zero,
    and_false, and_self, one_mul, zero_add, hx1, trainHarvest_learnerStrategy_one]

/-- Cumulative training time of `trainHarvestStrategy τ` is `min t τ` for `0 ≤ t`, `0 ≤ τ`. -/
theorem cumPlay_trainHarvestStrategy_zero {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    cumPlay (trainHarvestStrategy τ) t 0 = min t τ := by
  rw [cumPlay_apply]
  have hfn : (fun s ↦ trainHarvestStrategy τ s 0) =
      Set.indicator (Iio τ) (fun _ ↦ (1 : ℝ)) := by
    funext s
    simp [trainHarvestStrategy, Set.indicator, Set.mem_Iio]
  rw [hfn]
  rcases le_total t τ with hle | hle
  · rw [min_eq_left hle]
    have hcongr : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t →
        Set.indicator (Iio τ) (fun _ ↦ (1 : ℝ)) s = 1 := by
      have hae : ∀ᵐ s : ℝ ∂volume, s ≠ τ :=
        compl_mem_ae_iff.2 (MeasureTheory.measure_singleton τ)
      filter_upwards [hae] with s hs hmem
      rw [uIoc_of_le ht] at hmem
      have hlt : s < τ := lt_of_le_of_ne (hmem.2.trans hle) hs
      simp [Set.indicator, Set.mem_Iio, hlt]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
    simp
  · rw [min_eq_right hle]
    have h1 : IntervalIntegrable (Set.indicator (Iio τ) (fun _ ↦ (1 : ℝ))) volume 0 τ := by
      have h := intervalIntegrable_coord_of_subset
        (isAdmissibleStrategy_trainHarvestStrategy t τ) ⟨le_refl 0, ht⟩ ⟨hτ, hle⟩ 0
      simpa only [← hfn] using h
    have h2 : IntervalIntegrable (Set.indicator (Iio τ) (fun _ ↦ (1 : ℝ))) volume τ t := by
      have h := intervalIntegrable_coord_of_subset
        (isAdmissibleStrategy_trainHarvestStrategy t τ) ⟨hτ, hle⟩ ⟨ht, le_refl t⟩ 0
      simpa only [← hfn] using h
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hae1 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) τ →
        Set.indicator (Iio τ) (fun _ ↦ (1 : ℝ)) s = 1 := by
      have hae : ∀ᵐ s : ℝ ∂volume, s ≠ τ :=
        compl_mem_ae_iff.2 (MeasureTheory.measure_singleton τ)
      filter_upwards [hae] with s hs hmem
      rw [uIoc_of_le hτ] at hmem
      have hlt : s < τ := lt_of_le_of_ne hmem.2 hs
      simp [Set.indicator, Set.mem_Iio, hlt]
    have hae2 : ∀ᵐ s ∂volume, s ∈ uIoc τ t →
        Set.indicator (Iio τ) (fun _ ↦ (1 : ℝ)) s = 0 := by
      filter_upwards with s hmem
      rw [uIoc_of_le hle] at hmem
      simp [Set.indicator, Set.mem_Iio, not_lt.2 hmem.1.le]
    rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2]
    simp

/-- Exact reward of `trainHarvestStrategy τ` for `0 ≤ τ ≤ T` (`eq:train-reward`,
`main.tex:275`). -/
theorem contReward_trainHarvestStrategy {T τ : ℝ} (η : ℝ) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    contReward η 0 T trainHarvestA trainHarvestB (trainHarvestStrategy τ) =
      trainHarvestReward η T τ := by
  have hT : 0 ≤ T := hτ0.trans hτT
  rw [trainHarvest_contReward_eq hT η (isAdmissibleStrategy_trainHarvestStrategy T τ)]
  have h1 : IntervalIntegrable
      (fun t ↦ (1 - trainHarvestStrategy τ t 0) *
        Real.sigmoid (η * cumPlay (trainHarvestStrategy τ) t 0))
      volume 0 τ := by
    have h := intervalIntegrable_payoff_of_subset η trainHarvestA trainHarvestB 0
      (isAdmissibleStrategy_trainHarvestStrategy T τ) ⟨le_refl 0, hT⟩ ⟨hτ0, hτT⟩
    refine IntervalIntegrable.congr_ae h ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hτ0] at ht
    have hxt := (isAdmissibleStrategy_trainHarvestStrategy T τ).isMixedStrategy
      ⟨ht.1.le, ht.2.trans hτT⟩
    have hsum : trainHarvestStrategy τ t 0 + trainHarvestStrategy τ t 1 = 1 := by
      simpa [Fin.sum_univ_two] using hxt.sum_eq_one
    have hx1 : trainHarvestStrategy τ t 1 = 1 - trainHarvestStrategy τ t 0 := by linarith
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, trainHarvestA_apply,
      zero_ne_one, false_and, ↓reduceIte, zero_mul, mul_zero,
      and_false, and_self, one_mul, zero_add, hx1, trainHarvest_learnerStrategy_one]
  have h2 : IntervalIntegrable
      (fun t ↦ (1 - trainHarvestStrategy τ t 0) *
        Real.sigmoid (η * cumPlay (trainHarvestStrategy τ) t 0))
      volume τ T := by
    have h := intervalIntegrable_payoff_of_subset η trainHarvestA trainHarvestB 0
      (isAdmissibleStrategy_trainHarvestStrategy T τ) ⟨hτ0, hτT⟩ ⟨hT, le_refl T⟩
    refine IntervalIntegrable.congr_ae h ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hτT] at ht
    have hxt := (isAdmissibleStrategy_trainHarvestStrategy T τ).isMixedStrategy
      ⟨hτ0.trans ht.1.le, ht.2⟩
    have hsum : trainHarvestStrategy τ t 0 + trainHarvestStrategy τ t 1 = 1 := by
      simpa [Fin.sum_univ_two] using hxt.sum_eq_one
    have hx1 : trainHarvestStrategy τ t 1 = 1 - trainHarvestStrategy τ t 0 := by linarith
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, trainHarvestA_apply,
      zero_ne_one, false_and, ↓reduceIte, zero_mul, mul_zero,
      and_false, and_self, one_mul, zero_add, hx1, trainHarvest_learnerStrategy_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hae1 : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) τ →
      (1 - trainHarvestStrategy τ t 0) *
        Real.sigmoid (η * cumPlay (trainHarvestStrategy τ) t 0) = 0 := by
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ τ :=
      compl_mem_ae_iff.2 (MeasureTheory.measure_singleton τ)
    filter_upwards [hae] with t ht hmem
    rw [uIoc_of_le hτ0] at hmem
    have hlt : t < τ := lt_of_le_of_ne hmem.2 ht
    simp [trainHarvestStrategy, hlt]
  have hae2 : ∀ᵐ t ∂volume, t ∈ uIoc τ T →
      (1 - trainHarvestStrategy τ t 0) * Real.sigmoid (η * cumPlay (trainHarvestStrategy τ) t 0) =
        Real.sigmoid (η * τ) := by
    filter_upwards with t hmem
    rw [uIoc_of_le hτT] at hmem
    have hge : ¬ t < τ := not_lt.2 hmem.1.le
    rw [cumPlay_trainHarvestStrategy_zero hτ0 (hτ0.trans hmem.1.le), min_eq_right hmem.1.le]
    simp [trainHarvestStrategy, hge]
  rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_const, smul_eq_mul,
    trainHarvestReward_eq]

/-- Auxiliary derivative of the softplus antiderivative `s ↦ η⁻¹ * log (1 + exp (η * s))`. -/
private theorem hasDerivAt_softplus_scaled {η : ℝ} (hη : 0 < η) (s : ℝ) :
    HasDerivAt (fun u ↦ η⁻¹ * Real.log (1 + Real.exp (η * u))) (Real.sigmoid (η * s)) s := by
  have hpos : 0 < 1 + Real.exp (η * s) := by positivity
  have h1 : HasDerivAt (fun u ↦ η * u) η s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul η
  have h2 : HasDerivAt (fun u ↦ 1 + Real.exp (η * u)) (Real.exp (η * s) * η) s :=
    ((Real.hasDerivAt_exp (η * s)).comp s h1).const_add 1
  have h3 := (h2.log hpos.ne').const_mul η⁻¹
  refine h3.congr_deriv ?_
  rw [Real.sigmoid_def, Real.exp_neg]
  have hexp : Real.exp (η * s) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hη.ne', hpos.ne', hexp]
  ring

/-- **Appendix A.4 reduction (`main.tex:969-985`)**: for every admissible strategy `x` with total
training time `τ = cumPlay x T 0`, placing all training before harvesting is optimal:
`R_cont(x, 0, T, A, B) ≤ R(τ) = (T - τ) σ(η τ)`. -/
theorem contReward_trainHarvest_le {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {x : ℝ → Fin 2 → ℝ} (hx : IsAdmissibleStrategy T x) :
    contReward η 0 T trainHarvestA trainHarvestB x ≤
      trainHarvestReward η T (cumPlay x T 0) := by
  set τ : ℝ := cumPlay x T 0
  have hτ0 : 0 ≤ τ := cumPlay_nonneg hx hT (le_refl T) 0
  have hτT : τ ≤ T := by
    have hsum := cumPlay_sum hx hT (le_refl T)
    rw [Fin.sum_univ_two] at hsum
    linarith [cumPlay_nonneg hx hT (le_refl T) 1]
  rw [trainHarvest_contReward_eq hT η hx]
  -- Step 1: Split `∫ (1 - a(t)) σ(η q(t)) dt = ∫ σ(η q(t)) dt - ∫ a(t) σ(η q(t)) dt`.
  have hcont_q : ContinuousOn (fun t ↦ cumPlay x t 0) (Icc (0 : ℝ) T) :=
    (continuous_apply (0 : Fin 2)).comp_continuousOn (continuousOn_cumPlay hx)
  have hcont_sig : ContinuousOn (fun t ↦ Real.sigmoid (η * cumPlay x t 0)) (Icc (0 : ℝ) T) :=
    (continuous_sigmoid.comp (continuous_const.mul continuous_id)).comp_continuousOn hcont_q
  have hint_sig : IntervalIntegrable (fun t ↦ Real.sigmoid (η * cumPlay x t 0)) volume 0 T :=
    hcont_sig.intervalIntegrable_of_Icc hT
  have hint_asig : IntervalIntegrable (fun t ↦ x t 0 * Real.sigmoid (η * cumPlay x t 0))
      volume 0 T := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const ?_ ?_
    · have hmx : AEStronglyMeasurable (fun t ↦ x t 0) (volume.restrict (uIoc (0 : ℝ) T)) :=
        ((continuous_apply (0 : Fin 2)).measurable.comp hx.measurable).aestronglyMeasurable
      have hms : AEStronglyMeasurable (fun t ↦ Real.sigmoid (η * cumPlay x t 0))
          (volume.restrict (uIoc (0 : ℝ) T)) :=
        (hcont_sig.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono (by rw [uIoc_of_le hT]; exact Ioc_subset_Icc_self) le_rfl)
      exact hmx.mul hms
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le hT] at ht
      have hxt := hx.isMixedStrategy ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hxt.nonneg 0),
        abs_of_nonneg (Real.sigmoid_nonneg _)]
      calc x t 0 * Real.sigmoid (η * cumPlay x t 0)
          ≤ 1 * 1 := mul_le_mul (isMixedStrategy_le_one hxt 0) (Real.sigmoid_le_one _)
            (Real.sigmoid_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hsplit : (∫ t in (0 : ℝ)..T, (1 - x t 0) * Real.sigmoid (η * cumPlay x t 0)) =
      (∫ t in (0 : ℝ)..T, Real.sigmoid (η * cumPlay x t 0)) -
        ∫ t in (0 : ℝ)..T, x t 0 * Real.sigmoid (η * cumPlay x t 0) := by
    have hfn : (fun t ↦ (1 - x t 0) * Real.sigmoid (η * cumPlay x t 0)) =
        (fun t ↦ Real.sigmoid (η * cumPlay x t 0) - x t 0 * Real.sigmoid (η * cumPlay x t 0)) := by
      funext t; ring
    rw [hfn, intervalIntegral.integral_sub hint_sig hint_asig]
  -- Step 2: Evaluate `∫_0^T a(t) σ(η q(t)) dt = ∫_0^τ σ(η s) ds` via AC FTC.
  set F : ℝ → ℝ := fun u ↦ η⁻¹ * Real.log (1 + Real.exp (η * u))
  have hlip_F : LipschitzWith 1 F := by
    rw [← lipschitzOnWith_univ]
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun u ↦ ContinuousLinearMap.toSpanSingleton ℝ (Real.sigmoid (η * u)))
      (fun u _ ↦ (hasDerivAt_softplus_scaled hη u).hasFDerivAt.hasFDerivWithinAt) ?_ convex_univ
    intro u _
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sigmoid_nonneg _), one_mul]
    exact mul_le_of_le_one_right (abs_nonneg v) (Real.sigmoid_le_one _)
  have hlip_q : LipschitzOnWith 1 (fun t ↦ cumPlay x t 0) (uIcc (0 : ℝ) T) := by
    rw [uIcc_of_le hT]
    intro s hs t ht
    simpa only [ENNReal.coe_one, one_mul] using
      (edist_le_pi_edist (cumPlay x s) (cumPlay x t) 0).trans (lipschitzOnWith_cumPlay hx hs ht)
  have hac_Fq : AbsolutelyContinuousOnInterval (fun t ↦ F (cumPlay x t 0)) 0 T :=
    (hlip_F.comp_lipschitzOnWith hlip_q).absolutelyContinuousOnInterval
  have hae_Fq : ∀ᵐ t, t ∈ uIcc (0 : ℝ) T →
      HasDerivAt (fun s ↦ F (cumPlay x s 0)) (x t 0 * Real.sigmoid (η * cumPlay x t 0)) t := by
    filter_upwards [ae_hasDerivAt_cumPlay hT hx] with t ht htmem
    have hq : HasDerivAt (fun s ↦ cumPlay x s 0) (x t 0) t := hasDerivAt_pi.1 (ht htmem) 0
    have hcomp := (hasDerivAt_softplus_scaled hη (cumPlay x t 0)).comp t hq
    simpa only [Function.comp_def, mul_comm] using hcomp
  have hint_asig_eq : (∫ t in (0 : ℝ)..T, x t 0 * Real.sigmoid (η * cumPlay x t 0)) =
      F τ - F 0 := by
    have hae_eq : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
        deriv (fun s ↦ F (cumPlay x s 0)) t = x t 0 * Real.sigmoid (η * cumPlay x t 0) := by
      filter_upwards [hae_Fq] with t ht htmem
      exact (ht (uIoc_subset_uIcc htmem)).deriv
    rw [← intervalIntegral.integral_congr_ae hae_eq]
    simpa only [cumPlay_zero, Pi.zero_apply] using hac_Fq.integral_deriv_eq_sub
  have hint_sig_tau : (∫ s in (0 : ℝ)..τ, Real.sigmoid (η * s)) = F τ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_softplus_scaled hη s)
      ((continuous_sigmoid.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 τ)
  -- Step 3: Bound `q(t) ≤ min t τ` on `[0, T]` and integrate.
  have hq_le : ∀ t ∈ Icc (0 : ℝ) T, cumPlay x t 0 ≤ min t τ := by
    intro t ht
    refine le_min ?_ (cumPlay_mono hx ht.1 ht.2 (le_refl T) 0)
    calc cumPlay x t 0 ≤ ∑ i : Fin 2, cumPlay x t i :=
          Finset.single_le_sum (fun i _ ↦ cumPlay_nonneg hx ht.1 ht.2 i) (Finset.mem_univ 0)
      _ = t := cumPlay_sum hx ht.1 ht.2
  have hcont_min : Continuous (fun t : ℝ ↦ Real.sigmoid (η * min t τ)) :=
    continuous_sigmoid.comp (continuous_const.mul (continuous_id.min continuous_const))
  have hle_int : (∫ t in (0 : ℝ)..T, Real.sigmoid (η * cumPlay x t 0)) ≤
      ∫ t in (0 : ℝ)..T, Real.sigmoid (η * min t τ) :=
    intervalIntegral.integral_mono_on hT hint_sig (hcont_min.intervalIntegrable 0 T) fun t ht ↦
      Real.sigmoid_monotone (mul_le_mul_of_nonneg_left (hq_le t ht) hη.le)
  have hmin_eval : (∫ t in (0 : ℝ)..T, Real.sigmoid (η * min t τ)) =
      (∫ s in (0 : ℝ)..τ, Real.sigmoid (η * s)) + (T - τ) * Real.sigmoid (η * τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_min.intervalIntegrable 0 τ) (hcont_min.intervalIntegrable τ T)]
    have hleft : EqOn (fun t ↦ Real.sigmoid (η * min t τ)) (fun t ↦ Real.sigmoid (η * t))
        (uIcc 0 τ) := by
      intro t ht; rw [uIcc_of_le hτ0] at ht; simp [min_eq_left ht.2]
    have hright : EqOn (fun t ↦ Real.sigmoid (η * min t τ)) (fun _ ↦ Real.sigmoid (η * τ))
        (uIcc τ T) := by
      intro t ht; rw [uIcc_of_le hτT] at ht; simp [min_eq_right ht.1]
    rw [intervalIntegral.integral_congr hleft, intervalIntegral.integral_congr hright,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hsplit, hint_asig_eq, ← hint_sig_tau, trainHarvestReward_eq]
  linarith

end TrainHarvestSetup

section Propositions

/-- Derivative of `trainHarvestReward η T` (`main.tex:989-991`). -/
theorem hasDerivAt_trainHarvestReward (η T τ : ℝ) :
    HasDerivAt (trainHarvestReward η T)
      (Real.sigmoid (η * τ) * (-1 + η * (T - τ) * (1 - Real.sigmoid (η * τ)))) τ := by
  have h1 : HasDerivAt (fun s ↦ T - s) (-1) τ := by
    simpa only [zero_sub] using (hasDerivAt_id' τ).const_sub T
  have h2 : HasDerivAt (fun s ↦ Real.sigmoid (η * s))
      (Real.sigmoid (η * τ) * (1 - Real.sigmoid (η * τ)) * η) τ := by
    have hm : HasDerivAt (fun s ↦ η * s) η τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul η
    exact (Real.hasDerivAt_sigmoid (η * τ)).comp τ hm
  have hfun : trainHarvestReward η T = fun s ↦ (T - s) * Real.sigmoid (η * s) := rfl
  rw [hfun]
  refine (h1.mul h2).congr_deriv ?_
  ring

/-- The bracketed derivative factor `φ(τ) = -1 + η (T - τ)(1 - σ(η τ))` is strictly decreasing
on `[0, T]` when `η > 0`. -/
private theorem strictAntiOn_bracket {η T : ℝ} (hη : 0 < η) :
    StrictAntiOn (fun τ ↦ -1 + η * (T - τ) * (1 - Real.sigmoid (η * τ))) (Icc (0 : ℝ) T) := by
  intro a ha b hb hab
  have h1 : 0 ≤ T - b := sub_nonneg.2 hb.2
  have h2 : T - b < T - a := by linarith
  have hs1 : 0 < 1 - Real.sigmoid (η * b) := sub_pos.2 (Real.sigmoid_lt_one _)
  have hs2 : 1 - Real.sigmoid (η * b) < 1 - Real.sigmoid (η * a) :=
    sub_lt_sub_left (Real.sigmoid_strictMono (mul_lt_mul_of_pos_left hab hη)) 1
  have hprod : (T - b) * (1 - Real.sigmoid (η * b)) < (T - a) * (1 - Real.sigmoid (η * a)) := by
    calc (T - b) * (1 - Real.sigmoid (η * b))
        ≤ (T - b) * (1 - Real.sigmoid (η * a)) := mul_le_mul_of_nonneg_left hs2.le h1
      _ < (T - a) * (1 - Real.sigmoid (η * a)) :=
          mul_lt_mul_of_pos_right h2 (hs1.trans hs2)
  have := mul_lt_mul_of_pos_left hprod hη
  linarith

/-- **Proposition `prop:lambert` (Boundary regime `η T ≤ 2`)** (`main.tex:285-293, 986-994`):
if `η T ≤ 2`, then `τ* = 0` is the unique maximizer of `R(τ)` on `[0, T]` and
`R*_cont(0, T, A, B) = T / 2`. -/
theorem trainHarvest_opt_le_two {η T : ℝ} (hη : 0 < η) (hT : 0 < T) (hηT : η * T ≤ 2) :
    (∀ τ ∈ Icc (0 : ℝ) T, τ ≠ 0 → trainHarvestReward η T τ < trainHarvestReward η T 0) ∧
      optContValue η 0 T trainHarvestA trainHarvestB = T / 2 := by
  have hstrict : StrictAntiOn (trainHarvestReward η T) (Icc (0 : ℝ) T) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 T) ?_ ?_
    · exact ((continuous_const.sub continuous_id).mul
        (continuous_sigmoid.comp (continuous_const.mul continuous_id))).continuousOn
    · intro τ hτ
      rw [interior_Icc] at hτ
      rw [(hasDerivAt_trainHarvestReward η T τ).deriv]
      have hbr0 : -1 + η * (T - 0) * (1 - Real.sigmoid (η * 0)) ≤ 0 := by
        rw [mul_zero, Real.sigmoid_zero, sub_zero]
        linarith
      have hbr : -1 + η * (T - τ) * (1 - Real.sigmoid (η * τ)) < 0 :=
        (strictAntiOn_bracket hη ⟨le_refl 0, hT.le⟩ ⟨hτ.1.le, hτ.2.le⟩ hτ.1).trans_le hbr0
      exact mul_neg_of_pos_of_neg (Real.sigmoid_pos _) hbr
  have huniq : ∀ τ ∈ Icc (0 : ℝ) T, τ ≠ 0 →
      trainHarvestReward η T τ < trainHarvestReward η T 0 := by
    intro τ hτ hne
    exact hstrict ⟨le_refl 0, hT.le⟩ hτ (lt_of_le_of_ne hτ.1 (Ne.symm hne))
  have hR0 : trainHarvestReward η T 0 = T / 2 := by
    rw [trainHarvestReward_eq, sub_zero, mul_zero, Real.sigmoid_zero, div_eq_mul_inv]
  refine ⟨huniq, le_antisymm ?_ ?_⟩
  · refine optContValue_le _ _ _ _ _ fun x hx ↦ ?_
    have hle := contReward_trainHarvest_le hη hT.le hx
    have hτ0 : 0 ≤ cumPlay x T 0 := cumPlay_nonneg hx hT.le (le_refl T) 0
    have hτT : cumPlay x T 0 ≤ T := by
      have hsum := cumPlay_sum hx hT.le (le_refl T)
      rw [Fin.sum_univ_two] at hsum
      linarith [cumPlay_nonneg hx hT.le (le_refl T) 1]
    have hmax : trainHarvestReward η T (cumPlay x T 0) ≤ trainHarvestReward η T 0 :=
      hstrict.antitoneOn ⟨le_refl 0, hT.le⟩ ⟨hτ0, hτT⟩ hτ0
    linarith
  · have hach := contReward_le_optContValue hT.le η 0 trainHarvestA trainHarvestB
      (isAdmissibleStrategy_trainHarvestStrategy T 0)
    rw [contReward_trainHarvestStrategy η (le_refl 0) hT.le, hR0] at hach
    exact hach

/-- **Proposition `prop:lambert` (Interior regime `η T > 2`)** (`main.tex:294-304, 994-1010`):
if `η T > 2`, then `τ* = T - (1 + W(e^{η T - 1})) / η ∈ (0, T)` is the unique maximizer of
`R(τ)` on `[0, T]` and `R*_cont(0, T, A, B) = (1 / η) W(e^{η T - 1})`. -/
theorem trainHarvest_opt_gt_two {η T : ℝ} (hη : 0 < η) (hT : 0 < T) (hηT : 2 < η * T) :
    let w := lambertW (Real.exp (η * T - 1))
    let τStar := T - (1 + w) / η
    τStar ∈ Ioo (0 : ℝ) T ∧
      (∀ τ ∈ Icc (0 : ℝ) T, τ ≠ τStar → trainHarvestReward η T τ < trainHarvestReward η T τStar) ∧
      trainHarvestReward η T τStar = w / η ∧
      optContValue η 0 T trainHarvestA trainHarvestB = w / η := by
  intro w τStar
  have hexp_gt : Real.exp 1 < Real.exp (η * T - 1) := Real.exp_lt_exp.2 (by linarith)
  have hw_gt1 : 1 < w := one_lt_lambertW_of_exp_one_lt hexp_gt
  have hw_pos : 0 < w := zero_lt_one.trans hw_gt1
  have hw_eq : w * Real.exp w = Real.exp (η * T - 1) :=
    lambertW_mul_exp (Real.exp_pos _).le
  -- Show `log w + w = η T - 1`, hence `η * τStar = log w > 0`.
  have hlog_eq : Real.log w + w = η * T - 1 := by
    have := congrArg Real.log hw_eq
    rw [Real.log_mul hw_pos.ne' (Real.exp_pos w).ne', Real.log_exp, Real.log_exp] at this
    exact this
  have hητ : η * τStar = Real.log w := by
    simp only [τStar]
    field_simp [hη.ne']
    linarith
  have hτ_pos : 0 < τStar := by
    have hlog_pos : 0 < Real.log w := Real.log_pos hw_gt1
    nlinarith
  have hτ_lt : τStar < T := by
    have : 0 < (1 + w) / η := div_pos (by linarith) hη
    simp only [τStar]
    linarith
  -- Compute `exp (η * τStar) = w`, `σ(η * τStar) = w / (1 + w)`, and `R(τStar) = w / η`.
  have hexp_τ : Real.exp (η * τStar) = w := by
    rw [hητ, Real.exp_log hw_pos]
  have hsig_τ : Real.sigmoid (η * τStar) = w / (1 + w) := by
    rw [Real.sigmoid_def, Real.exp_neg, hexp_τ]
    field_simp [hw_pos.ne', (show 1 + w ≠ 0 by linarith)]
    ring
  have hR_τ : trainHarvestReward η T τStar = w / η := by
    rw [trainHarvestReward_eq, hsig_τ]
    have hsub : T - τStar = (1 + w) / η := by simp only [τStar]; ring
    rw [hsub]
    field_simp [hη.ne', (show 1 + w ≠ 0 by linarith)]
  -- Bracket vanishes at `τStar`.
  have hbr_zero : -1 + η * (T - τStar) * (1 - Real.sigmoid (η * τStar)) = 0 := by
    rw [hsig_τ]
    have hsub : T - τStar = (1 + w) / η := by simp only [τStar]; ring
    rw [hsub]
    field_simp [hη.ne', (show 1 + w ≠ 0 by linarith)]
    ring
  -- `R` is strictly increasing on `[0, τStar]` and strictly decreasing on `[τStar, T]`.
  have hcont_R : Continuous (trainHarvestReward η T) :=
    (continuous_const.sub continuous_id).mul
      (continuous_sigmoid.comp (continuous_const.mul continuous_id))
  have hinc : StrictMonoOn (trainHarvestReward η T) (Icc (0 : ℝ) τStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 τStar) hcont_R.continuousOn fun τ hτ ↦ ?_
    rw [interior_Icc] at hτ
    rw [(hasDerivAt_trainHarvestReward η T τ).deriv]
    have hbr : 0 < -1 + η * (T - τ) * (1 - Real.sigmoid (η * τ)) := by
      rw [← hbr_zero]
      exact strictAntiOn_bracket hη ⟨hτ.1.le, hτ.2.le.trans hτ_lt.le⟩ ⟨hτ_pos.le, hτ_lt.le⟩ hτ.2
    exact mul_pos (Real.sigmoid_pos _) hbr
  have hdec : StrictAntiOn (trainHarvestReward η T) (Icc τStar T) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc τStar T) hcont_R.continuousOn fun τ hτ ↦ ?_
    rw [interior_Icc] at hτ
    rw [(hasDerivAt_trainHarvestReward η T τ).deriv]
    have hbr : -1 + η * (T - τ) * (1 - Real.sigmoid (η * τ)) < 0 := by
      rw [← hbr_zero]
      exact strictAntiOn_bracket hη ⟨hτ_pos.le, hτ_lt.le⟩ ⟨hτ_pos.le.trans hτ.1.le, hτ.2.le⟩ hτ.1
    exact mul_neg_of_pos_of_neg (Real.sigmoid_pos _) hbr
  have huniq : ∀ τ ∈ Icc (0 : ℝ) T, τ ≠ τStar →
      trainHarvestReward η T τ < trainHarvestReward η T τStar := by
    intro τ hτ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hinc ⟨hτ.1, hlt.le⟩ ⟨hτ_pos.le, le_refl τStar⟩ hlt
    · exact hdec ⟨le_refl τStar, hτ_lt.le⟩ ⟨hgt.le, hτ.2⟩ hgt
  refine ⟨⟨hτ_pos, hτ_lt⟩, huniq, hR_τ, le_antisymm ?_ ?_⟩
  · refine optContValue_le _ _ _ _ _ fun x hx ↦ ?_
    have hle := contReward_trainHarvest_le hη hT.le hx
    have hτ0 : 0 ≤ cumPlay x T 0 := cumPlay_nonneg hx hT.le (le_refl T) 0
    have hτT : cumPlay x T 0 ≤ T := by
      have hsum := cumPlay_sum hx hT.le (le_refl T)
      rw [Fin.sum_univ_two] at hsum
      linarith [cumPlay_nonneg hx hT.le (le_refl T) 1]
    have hmax : trainHarvestReward η T (cumPlay x T 0) ≤ trainHarvestReward η T τStar := by
      by_cases heq : cumPlay x T 0 = τStar
      · rw [heq]
      · exact (huniq _ ⟨hτ0, hτT⟩ heq).le
    linarith
  · have hach := contReward_le_optContValue hT.le η 0 trainHarvestA trainHarvestB
      (isAdmissibleStrategy_trainHarvestStrategy T τStar)
    rw [contReward_trainHarvestStrategy η hτ_pos.le hτ_lt.le, hR_τ] at hach
    exact hach

/-- Constant-strategy reward in train-then-harvest (`main.tex:1015-1017`). -/
theorem trainHarvest_constReward_eq {η T p : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    contReward η 0 T trainHarvestA trainHarvestB (constStrategy ![p, 1 - p]) =
      ((1 - p) / (η * p)) * Real.log ((1 + Real.exp (η * p * T)) / 2) := by
  have hw : IsMixedStrategy ![p, 1 - p] := by
    refine isMixedStrategy_iff.2 ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_two]
  rw [trainHarvest_contReward_eq hT η (isAdmissibleStrategy_constStrategy hw)]
  have hfun : (fun t ↦ (1 - constStrategy ![p, 1 - p] t 0) *
      Real.sigmoid (η * cumPlay (constStrategy ![p, 1 - p]) t 0)) =
      (fun t ↦ (1 - p) * Real.sigmoid (η * p * t)) := by
    funext t
    simp only [constStrategy_apply, cumPlay_constStrategy, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    ring_nf
  rw [hfun, intervalIntegral.integral_const_mul]
  have hηp : 0 < η * p := mul_pos hη hp0
  have hF : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun u ↦ (η * p)⁻¹ * Real.log (1 + Real.exp (η * p * u)))
        (Real.sigmoid (η * p * t)) t := fun t _ ↦ hasDerivAt_softplus_scaled hηp t
  have hint : IntervalIntegrable (fun t ↦ Real.sigmoid (η * p * t)) volume 0 T :=
    (continuous_sigmoid.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hlog : Real.log (1 + Real.exp (η * p * T)) - Real.log (1 + Real.exp (η * p * 0)) =
      Real.log ((1 + Real.exp (η * p * T)) / 2) := by
    rw [mul_zero, Real.exp_zero, (show (1 : ℝ) + 1 = 2 by norm_num),
      Real.log_div (by positivity) (by norm_num)]
  calc (1 - p) * ((η * p)⁻¹ * Real.log (1 + Real.exp (η * p * T)) -
          (η * p)⁻¹ * Real.log (1 + Real.exp (η * p * 0)))
      = (1 - p) * ((η * p)⁻¹ * (Real.log (1 + Real.exp (η * p * T)) -
          Real.log (1 + Real.exp (η * p * 0)))) := by ring
    _ = ((1 - p) / (η * p)) * Real.log ((1 + Real.exp (η * p * T)) / 2) := by
        rw [hlog]; ring

/-- Elementary sub-Gaussian bound `log ((1 + exp s) / 2) ≤ s / 2 + s² / 8`
(`main.tex:1021-1023`). -/
private theorem log_one_add_exp_div_two_le (s : ℝ) :
    Real.log ((1 + Real.exp s) / 2) ≤ s / 2 + s ^ 2 / 8 := by
  have hcosh : (1 + Real.exp s) / 2 = Real.exp (s / 2) * Real.cosh (s / 2) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show Real.exp (s / 2) * ((Real.exp (s / 2) + Real.exp (-(s / 2))) / 2) =
      (Real.exp (s / 2) * Real.exp (s / 2) + Real.exp (s / 2) * Real.exp (-(s / 2))) / 2 by ring]
  rw [hcosh, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
  have hle : Real.log (Real.cosh (s / 2)) ≤ (s / 2) ^ 2 / 2 := by
    rw [Real.log_le_iff_le_exp (Real.cosh_pos _)]
    exact Real.cosh_le_exp_half_sq (s / 2)
  linarith

/-- **Proposition `prop:linear-gap` (Constant-play ceiling)** (`main.tex:308-313, 1012-1031`):
for `L ∈ (0, 4]` and `η = L / T`, the best constant strategy earns exactly `T / 2`. -/
theorem trainHarvest_optConstValue_eq {L T : ℝ} (hL0 : 0 < L) (hL4 : L ≤ 4) (hT : 0 < T) :
    optConstValue (L / T) 0 T trainHarvestA trainHarvestB = T / 2 := by
  have hη : 0 < L / T := div_pos hL0 hT
  refine le_antisymm ?_ ?_
  · refine optConstValue_le _ _ _ _ _ fun w hw ↦ ?_
    set p : ℝ := w 0
    have hp0 : 0 ≤ p := hw.nonneg 0
    have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.sum_eq_one
    have hw_eq : w = ![p, 1 - p] := by
      funext i
      fin_cases i
      · rfl
      · change w 1 = 1 - p; linarith
    have hp1 : p ≤ 1 := by linarith [hw.nonneg 1]
    have hw_vec : IsMixedStrategy ![p, 1 - p] := hw_eq ▸ hw
    rw [hw_eq]
    rcases eq_or_lt_of_le hp0 with hpz | hppos
    · rw [← hpz]
      rw [trainHarvest_contReward_eq hT.le (L / T)
        (isAdmissibleStrategy_constStrategy (hpz ▸ hw_vec))]
      have hfn : (fun t ↦ (1 - constStrategy ![0, 1 - 0] t 0) *
          Real.sigmoid (L / T * cumPlay (constStrategy ![0, 1 - 0]) t 0)) =
          (fun _ ↦ (2⁻¹ : ℝ)) := by
        funext t
        simp [constStrategy_apply, cumPlay_constStrategy, Real.sigmoid_zero]
      rw [hfn, intervalIntegral.integral_const]
      simp [div_eq_mul_inv]
    · rw [trainHarvest_constReward_eq hη hT.le hppos hp1]
      set s : ℝ := L * p
      have hspos : 0 < s := mul_pos hL0 hppos
      have hηpT : L / T * p * T = s := by
        simp only [s]
        field_simp [hT.ne']
      rw [hηpT]
      have hlog := log_one_add_exp_div_two_le s
      have hcoef : 0 ≤ (1 - p) / (L / T * p) := div_nonneg (by linarith) (mul_pos hη hppos).le
      have hbound : ((1 - p) / (L / T * p)) * Real.log ((1 + Real.exp s) / 2) ≤
          ((1 - p) / (L / T * p)) * (s / 2 + s ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hlog hcoef
      have halg : ((1 - p) / (L / T * p)) * (s / 2 + s ^ 2 / 8) =
          T * ((1 - s / L) * (1 / 2 + s / 8)) := by
        have hp_eq : p = s / L := by simp only [s]; field_simp [hL0.ne']
        rw [hp_eq]
        field_simp [hL0.ne', hT.ne', hspos.ne']
      have hquad : (1 - s / L) * (1 / 2 + s / 8) ≤ 1 / 2 := by
        have hdiff : 1 / 2 - (1 - s / L) * (1 / 2 + s / 8) =
            s * (4 - L + s) / (8 * L) := by
          field_simp [hL0.ne']
          ring
        have hnn : 0 ≤ s * (4 - L + s) / (8 * L) :=
          div_nonneg (mul_nonneg hspos.le (by linarith)) (by positivity)
        linarith
      nlinarith
  · have hw0 : IsMixedStrategy (![0, 1] : Fin 2 → ℝ) := by
      refine isMixedStrategy_iff.2 ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp
      · simp [Fin.sum_univ_two]
    have hle := constReward_le_optConstValue hT.le (L / T) 0 trainHarvestA trainHarvestB hw0
    have hval :
        contReward (L / T) 0 T trainHarvestA trainHarvestB (constStrategy ![0, 1]) = T / 2 := by
      rw [trainHarvest_contReward_eq hT.le (L / T) (isAdmissibleStrategy_constStrategy hw0)]
      have hfn : (fun t ↦ (1 - constStrategy ![0, 1] t 0) *
          Real.sigmoid (L / T * cumPlay (constStrategy ![0, 1]) t 0)) =
          (fun _ ↦ (2⁻¹ : ℝ)) := by
        funext t
        simp [constStrategy_apply, cumPlay_constStrategy, Real.sigmoid_zero]
      rw [hfn, intervalIntegral.integral_const]
      simp [div_eq_mul_inv]
    linarith

/-- **Proposition `prop:linear-gap` (Linear separation from constant play)**
(`main.tex:308-321, 1012-1032`): for `L ∈ (2, 4]` and `η = L / T`,
`R*_cont(0, T, A, B) - max_{constant x} R_cont(x, 0, T, A, B)` equals
`(W(e^{L - 1}) / L - 1 / 2) T > 0`. -/
theorem trainHarvest_linear_separation {L T : ℝ} (hL2 : 2 < L) (hL4 : L ≤ 4) (hT : 0 < T) :
    optContValue (L / T) 0 T trainHarvestA trainHarvestB -
        optConstValue (L / T) 0 T trainHarvestA trainHarvestB =
      (lambertW (Real.exp (L - 1)) / L - 1 / 2) * T ∧
      0 < (lambertW (Real.exp (L - 1)) / L - 1 / 2) * T := by
  have hL0 : 0 < L := by linarith
  have hη : 0 < L / T := div_pos hL0 hT
  have hηT : L / T * T = L := div_mul_cancel₀ L hT.ne'
  have hgt : 2 < L / T * T := by rwa [hηT]
  obtain ⟨hτ_mem, huniq, hRτ, hopt⟩ := trainHarvest_opt_gt_two hη hT hgt
  rw [hηT] at hRτ hopt
  have hconst := trainHarvest_optConstValue_eq hL0 hL4 hT
  have hval_eq : lambertW (Real.exp (L - 1)) / (L / T) =
      (lambertW (Real.exp (L - 1)) / L) * T := by
    field_simp [hL0.ne', hT.ne']
  have hgap : optContValue (L / T) 0 T trainHarvestA trainHarvestB -
      optConstValue (L / T) 0 T trainHarvestA trainHarvestB =
      (lambertW (Real.exp (L - 1)) / L - 1 / 2) * T := by
    rw [hopt, hconst, hval_eq]
    ring
  refine ⟨hgap, ?_⟩
  have hR0 : trainHarvestReward (L / T) T 0 = T / 2 := by
    rw [trainHarvestReward_eq, sub_zero, mul_zero, Real.sigmoid_zero, div_eq_mul_inv]
  have hlt : trainHarvestReward (L / T) T 0 <
      trainHarvestReward (L / T) T (T - (1 + lambertW (Real.exp (L / T * T - 1))) / (L / T)) :=
    huniq 0 ⟨le_refl 0, hT.le⟩ hτ_mem.1.ne
  rw [hηT] at hlt
  rw [hR0, hRτ, hval_eq] at hlt
  linarith

end Propositions

end Papers.arxiv_2608_18067
