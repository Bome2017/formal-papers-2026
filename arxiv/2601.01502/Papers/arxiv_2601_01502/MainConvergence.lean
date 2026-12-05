module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01502.Convergence
public import Papers.arxiv_2601_01502.Defs
public import Papers.arxiv_2601_01502.ProbTools
public import Papers.arxiv_2601_01502.Recursion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Main Finite-Time Convergence Guarantees for Multiscale Experience Replay

This module formalizes the step-size schedule bound (`claim_eta`) and finite-time convergence
guarantees (`thm_main_error_schedule`, `thm_main_error`, `thm_main_error_dynamic`) for Multiscale
Experience Replay (MER) in Nakul, Li, and Pananjady, *"Multiscale replay: A robust algorithm for
stochastic variational inequalities with a Markovian buffer"* (`arXiv:2601.01502`).

## Main declarations

- **Coefficient upper bound**: `merCoeffG_one_le`.
- **Step-size schedule bound**: `claim_eta`.
- **Main convergence guarantees**: `thm_main_error_schedule`, `thm_main_error`,
  `thm_main_error_dynamic`.

## Source correspondence

- `\label{claim:eta}`: `claim_eta`.
- `\label{thm:main_error}`: `thm_main_error_schedule`, `thm_main_error`,
  `thm_main_error_dynamic`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped InnerProductSpace MeasureTheory Topology ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2601_01502

section StepSizeAndMainTheorem

private lemma log_div_self_le_two_div {A x : ℝ} (hA : 0 < A) (hx1 : 1 ≤ x)
    (hxA : A * Real.log A ≤ x) :
    Real.log x / x ≤ 2 / A := by
  have hx_pos : 0 < x := by linarith
  by_cases hAe : A ≤ Real.exp 1
  · have hlog_le : Real.log x / x ≤ (Real.exp 1)⁻¹ := by
      have h1 : Real.log (x / Real.exp 1) ≤ x / Real.exp 1 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hx_pos (Real.exp_pos 1))
      rw [Real.log_div hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      have h2 : Real.log x ≤ x * (Real.exp 1)⁻¹ := by
        rw [div_eq_mul_inv] at h1; linarith
      exact (div_le_iff₀ hx_pos).mpr (by linarith)
    have hinv_le : (Real.exp 1)⁻¹ ≤ 2 / A := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) hA]
      linarith
    exact hlog_le.trans hinv_le
  · push Not at hAe
    have hlogA_gt1 : 1 < Real.log A := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hAe
    set y : ℝ := A * Real.log A
    have hy_gt_e : Real.exp 1 < y := by
      dsimp [y]
      nlinarith [Real.exp_pos 1]
    have hy_pos : 0 < y := (Real.exp_pos 1).trans hy_gt_e
    have hanti : Real.log x / x ≤ Real.log y / y := by
      have hmono : StrictAntiOn (fun t : ℝ ↦ Real.log t / t) (Set.Ici (Real.exp 1)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
        · have hsub : Set.Ici (Real.exp 1) ⊆ {0}ᶜ := fun t ht ↦
            (lt_of_lt_of_le (Real.exp_pos 1) ht).ne'
          exact (Real.continuousOn_log.mono hsub).div continuousOn_id fun t ht ↦ hsub ht
        · intro t ht
          rw [interior_Ici, Set.mem_Ioi] at ht
          have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
          have hd : HasDerivAt (fun u : ℝ ↦ Real.log u / u)
              ((t⁻¹ * t - Real.log t * 1) / t ^ 2) t :=
            (Real.hasDerivAt_log ht_pos.ne').div (hasDerivAt_id t) ht_pos.ne'
          have hlog_gt1 : 1 < Real.log t := by
            rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) ht
          have hnum : t⁻¹ * t - Real.log t * 1 < 0 := by
            rw [inv_mul_cancel₀ ht_pos.ne']; linarith
          rw [hd.deriv]
          exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos ht_pos)
      rcases eq_or_lt_of_le hxA with rfl | hlt
      · exact le_rfl
      · exact (hmono hy_gt_e.le (hy_gt_e.trans hlt).le hlt).le
    have hy_bound : Real.log y / y ≤ 2 / A := by
      have hlog_y : Real.log y = Real.log A + Real.log (Real.log A) :=
        Real.log_mul hA.ne' (by linarith)
      have hll : Real.log (Real.log A) ≤ Real.log A := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log A by linarith)]
      calc Real.log y / y
          = (Real.log A + Real.log (Real.log A)) / (A * Real.log A) := by rw [hlog_y]
        _ ≤ (2 * Real.log A) / (A * Real.log A) :=
            div_le_div_of_nonneg_right (by linarith) hy_pos.le
        _ = 2 / A := by
            have hlogA_ne : Real.log A ≠ 0 := by linarith
            field_simp [hA.ne', hlogA_ne]
    exact hanti.trans hy_bound

/-- Epoch step-size schedule inequality: under `1 ≤ Q₀` (where
`Q₀ = μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2))`), `0 ≤ τM`, `2 ^ k ≤ B`,
`2 ^ k ∣ B`, and the buffer-size threshold `A * Real.log A ≤ B` for
`A = 32 * p₁ * τM * (ζ ^ 2 + 16 * Lbar ^ 2) / (3 * μ ^ 2)`, the MER epoch step size satisfies
`η_k ≤ 3 * μ / (8 * (α_k + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))`. -/
theorem claim_eta {μ M D σ FstarNorm ζ Lbar τM : ℝ} {B k : ℕ}
    (hk : 1 ≤ k) (hBk : 2 ^ k ≤ B) (hdvd : 2 ^ k ∣ B)
    (hμ : 0 < μ) (hτM : 0 ≤ τM)
    (hQ₀ : 1 ≤ μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2)))
    (hB_thresh :
      let p1 := logExponent μ M D σ FstarNorm 1
      let A := 32 * p1 * τM * (ζ ^ 2 + 16 * Lbar ^ 2) / (3 * μ ^ 2)
      A * Real.log A ≤ (B : ℝ)) :
    let T_k := epochSteps k
    let τk := replayGap B k
    let αk := alphaParam τM (τk : ℝ)
    let pk := logExponent μ M D σ FstarNorm k
    merStepSize μ ζ Lbar pk (T_k : ℝ) ≤
      3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) := by
  intro T_k τk αk pk
  set p1 : ℝ := logExponent μ M D σ FstarNorm 1
  set Z : ℝ := ζ ^ 2 + 16 * Lbar ^ 2
  set A : ℝ := 32 * p1 * τM * Z / (3 * μ ^ 2)
  have hp_mono : pk ≤ p1 := logExponent_antitone_on_ge_one le_rfl hk hQ₀
  have hp1_ge1 : 1 ≤ p1 := by
    dsimp [p1]; rw [logExponent_def]
    have hlog2 : 0 < Real.log (2 ^ 1 : ℝ) := Real.log_pos (by norm_num)
    have hlogQ : 0 ≤ Real.log (μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2))) :=
      Real.log_nonneg hQ₀
    nlinarith [inv_pos.mpr hlog2]
  have hpk_ge1 : 1 ≤ pk := by
    dsimp [pk]; rw [logExponent_def]
    have hTk2 : (2 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast two_le_epochSteps hk
    have hlogTk : 0 < Real.log (2 ^ k : ℝ) := Real.log_pos (by linarith)
    have hlogQ : 0 ≤ Real.log (μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2))) :=
      Real.log_nonneg hQ₀
    nlinarith [inv_pos.mpr hlogTk]
  have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
  by_cases hZ0 : Z = 0
  · rw [merStepSize_def]
    refine (min_le_left _ _).trans ?_
    change 3 * μ / (16 * Z) ≤ 3 * μ / (8 * (αk + 1) * Z)
    rw [hZ0]; simp
  have hZ_pos : 0 < Z := lt_of_le_of_ne hZ_nn (Ne.symm hZ0)
  have hτk_pos : 1 ≤ τk := replayGap_pos hBk
  have hα_nn : 0 ≤ αk := alphaParam_nonneg hτM (Nat.cast_nonneg _)
  rcases le_or_gt αk 1 with hα_le1 | hα_gt1
  · calc merStepSize μ ζ Lbar pk (T_k : ℝ)
        ≤ 3 * μ / (16 * Z) := merStepSize_le_left μ ζ Lbar pk (T_k : ℝ)
      _ ≤ 3 * μ / (8 * (αk + 1) * Z) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          nlinarith
  · have hτM_pos : 0 < τM := by
      by_contra hle
      have h0 : τM = 0 := le_antisymm (not_lt.mp hle) hτM
      have hα0 : αk = 0 := by
        change alphaParam τM (τk : ℝ) = 0
        rw [alphaParam_def, h0, zero_div]
      linarith
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hB_ge2 : (2 : ℝ) ≤ (B : ℝ) := by
      have h2k : 2 ≤ 2 ^ k := two_le_epochSteps hk
      exact_mod_cast h2k.trans hBk
    have hlogB_div : Real.log (B : ℝ) / (B : ℝ) ≤ 2 / A :=
      log_div_self_le_two_div hA_pos (by linarith) hB_thresh
    have hTk_le_B : (T_k : ℝ) ≤ (B : ℝ) := by
      change ((epochSteps k : ℕ) : ℝ) ≤ (B : ℝ)
      rw [epochSteps_def]
      exact_mod_cast hBk
    have hTk_pos : (0 : ℝ) < (T_k : ℝ) := by
      have h2 : 2 ≤ T_k := two_le_epochSteps hk
      exact_mod_cast (by omega : 0 < T_k)
    have hlogTk_le : Real.log (T_k : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log hTk_pos hTk_le_B
    have hB_eq : (T_k : ℝ) * (τk : ℝ) = (B : ℝ) := by
      exact_mod_cast epochSteps_mul_replayGap_eq hdvd
    have hτk_rpos : (0 : ℝ) < (τk : ℝ) := Nat.cast_pos.mpr hτk_pos
    have hα_def : αk = τM / (τk : ℝ) := rfl
    have h2A : 2 / A = 3 * μ ^ 2 / (16 * p1 * τM * Z) := by
      dsimp [A]
      field_simp [hμ.ne', hZ_pos.ne', hτM_pos.ne', (show p1 ≠ 0 by linarith)]
      ring
    calc merStepSize μ ζ Lbar pk (T_k : ℝ)
        ≤ pk * Real.log (T_k : ℝ) / (μ * (T_k : ℝ)) := merStepSize_le_right _ _ _ _ _
      _ ≤ p1 * Real.log (B : ℝ) / (μ * (T_k : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hp_mono hlogTk_le (Real.log_nonneg (by exact_mod_cast epochSteps_pos k))
            (by linarith)
      _ = (p1 * (τk : ℝ) / μ) * (Real.log (B : ℝ) / (B : ℝ)) := by
          rw [← hB_eq]
          field_simp [hμ.ne', hTk_pos.ne', hτk_rpos.ne']
      _ ≤ (p1 * (τk : ℝ) / μ) * (3 * μ ^ 2 / (16 * p1 * τM * Z)) := by
          rw [← h2A]
          exact mul_le_mul_of_nonneg_left hlogB_div (by positivity)
      _ = 3 * μ / (16 * αk * Z) := by
          rw [hα_def]
          field_simp [hμ.ne', hZ_pos.ne', hτM_pos.ne', hτk_rpos.ne', (show p1 ≠ 0 by linarith)]
      _ ≤ 3 * μ / (8 * (αk + 1) * Z) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          nlinarith

/-- Upper bound `G_1 ≤ 1 + 2 * C / μ` on the initial-error coefficient under the step-size
caps. -/
theorem merCoeffG_one_le {C Lbar ζ μ η ρ : ℝ} {τk T_k K0 : ℕ}
    (hC_nn : 0 ≤ C) (hμ : 0 < μ) (hμL : μ ≤ Lbar) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hα_nn : 0 ≤ alphaParam (effectiveMixingTime C μ ρ) (τk : ℝ))
    (hK0_ub : (K0 : ℝ) ≤ alphaParam (effectiveMixingTime C μ ρ) (τk : ℝ) + 1)
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)))
    (hη2 : η ≤ 3 * μ / (8 * (alphaParam (effectiveMixingTime C μ ρ) (τk : ℝ) + 1) *
      (ζ ^ 2 + 16 * Lbar ^ 2))) :
    merCoeffG C Lbar ζ μ η ρ τk T_k K0 1 ≤ 1 + 2 * C / μ := by
  set αk : ℝ := alphaParam (effectiveMixingTime C μ ρ) (τk : ℝ)
  set Γ : ℕ → ℝ := merExpWeight μ η
  set κ : ℕ → ℕ := fun m ↦ min (m - 1) K0
  have hLbar_pos : 0 < Lbar := hμ.trans_le hμL
  have hden_pos : 0 < ζ ^ 2 + 16 * Lbar ^ 2 := by positivity
  have hΓ_nn : ∀ m, 0 ≤ Γ m := fun m ↦ by
    change 0 ≤ merExpWeight μ η m
    rw [merExpWeight_def]; exact pow_nonneg (by linarith [mul_nonneg hμ.le hη0]) m
  have hΓ_mono : ∀ {a b : ℕ}, a ≤ b → Γ a ≤ Γ b := fun {a b} hab ↦ by
    change merExpWeight μ η a ≤ merExpWeight μ η b
    rw [merExpWeight_def, merExpWeight_def]
    exact pow_le_pow_right₀ (by linarith [mul_nonneg hμ.le hη0]) hab
  have hΓ_K1 := merExpWeight_ceil_succ_le hK0_ub hα_nn hμ hμL hη0 hη2
  have hΓ1_le : Γ 1 ≤ Γ (K0 + 1) := hΓ_mono (by omega)
  have hη_le_inv : η ≤ 3 / (256 * μ) := by
    have h1 : μ * η ≤ 3 / 256 := by
      calc μ * η ≤ μ * (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) :=
            mul_le_mul_of_nonneg_left hη1 hμ.le
        _ ≤ μ * (3 * μ / (16 * (0 + 16 * Lbar ^ 2))) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) hμ.le
            linarith [sq_nonneg ζ]
        _ = (3 / 256 : ℝ) * (μ / Lbar) ^ 2 := by
            simp only [div_eq_mul_inv, mul_inv]; ring
        _ ≤ (3 / 256 : ℝ) * 1 ^ 2 :=
            mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (div_nonneg hμ.le hLbar_pos.le) zero_le_one).mpr
                ((div_le_one hLbar_pos).mpr hμL)) (by positivity)
        _ = 3 / 256 := by ring
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * μ)).mpr (by linarith)
  have hS1_card : ((Finset.Icc 2 T_k).filter (fun m ↦ m - κ m ≤ 1)).card ≤ K0 := by
    have hsub : (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m ≤ 1) ⊆ Finset.Icc 2 (K0 + 1) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hκ_le : κ m ≤ K0 := min_le_right _ _
      omega
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hS1_sum :
      ∑ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m ≤ 1),
        (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m ≤
      (K0 : ℝ) * ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ (K0 + 1)) := by
    have hnn : 0 ≤ (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 := by positivity
    have hterm : ∀ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m ≤ 1),
        (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m ≤
          (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ (K0 + 1) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hκ_le : κ m ≤ K0 := min_le_right _ _
      exact mul_le_mul_of_nonneg_left (hΓ_mono (by omega)) hnn
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS1_card) (mul_nonneg hnn (hΓ_nn _))
  have hS2_sub : (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1) ⊆
      Finset.Icc 2 (K0 + 1) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    have hκ_le : κ m ≤ K0 := min_le_right _ _
    omega
  have hS2_mix :
      ∑ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1),
        η * C * ρ ^ ((κ m + 1) * τk - 1) * Γ m ≤
      (K0 : ℝ) * (η * C * Γ (K0 + 1)) := by
    have hterm : ∀ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1),
        η * C * ρ ^ ((κ m + 1) * τk - 1) * Γ m ≤ η * C * Γ (K0 + 1) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hκ_le : κ m ≤ K0 := min_le_right _ _
      have hpow : ρ ^ ((κ m + 1) * τk - 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1
      calc η * C * ρ ^ ((κ m + 1) * τk - 1) * Γ m
          ≤ η * C * 1 * Γ (K0 + 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_nonneg hη0 hC_nn))
              (hΓ_mono (by omega)) (hΓ_nn m) (by positivity)
        _ = η * C * Γ (K0 + 1) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1)).card ≤ K0 :=
      (Finset.card_le_card hS2_sub).trans (by rw [Nat.card_Icc]; omega)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
      (mul_nonneg (mul_nonneg hη0 hC_nn) (hΓ_nn _))
  have hS2_quad :
      ∑ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1),
        (κ m : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m ≤
      (K0 : ℝ) ^ 2 * η ^ 2 * Lbar ^ 2 * Γ (K0 + 1) := by
    have hterm : ∀ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1),
        (κ m : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m ≤
          (K0 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ (K0 + 1) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hκ_le : κ m ≤ K0 := min_le_right _ _
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hκ_le) (sq_nonneg η)) (sq_nonneg Lbar))
        (hΓ_mono (by omega)) (hΓ_nn m) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1)).card ≤ K0 :=
      (Finset.card_le_card hS2_sub).trans (by rw [Nat.card_Icc]; omega)
    have hK0_nn : (0 : ℝ) ≤ (K0 : ℝ) := Nat.cast_nonneg K0
    calc (((Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1)).card : ℝ) *
          ((K0 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ (K0 + 1))
        ≤ (K0 : ℝ) * ((K0 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ (K0 + 1)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
            (mul_nonneg (mul_nonneg (mul_nonneg hK0_nn (sq_nonneg η)) (sq_nonneg Lbar))
              (hΓ_nn (K0 + 1)))
      _ = (K0 : ℝ) ^ 2 * η ^ 2 * Lbar ^ 2 * Γ (K0 + 1) := by ring
  have hquad_small :
      (η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) +
        (3 / 2 : ℝ) * (K0 : ℝ) * η ^ 2 * Lbar ^ 2 +
        (K0 : ℝ) ^ 2 * η ^ 2 * Lbar ^ 2) * Γ (K0 + 1) ≤ (1 / 4 : ℝ) := by
    have h1 : η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) ≤ 3 * μ * η / 16 := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1 hη0) (by positivity :
        0 ≤ ζ ^ 2 + 8 * Lbar ^ 2)
      have h2 : (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) * (ζ ^ 2 + 8 * Lbar ^ 2) ≤ 3 * μ / 16 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ζ, sq_nonneg Lbar, hμ.le]
      nlinarith
    have hK0_eta : (K0 : ℝ) * η * Lbar ^ 2 ≤ 3 * μ / 128 := by
      have ha_pos : 0 < αk + 1 := by linarith
      calc (K0 : ℝ) * η * Lbar ^ 2
          ≤ (αk + 1) * (3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) * Lbar ^ 2 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hK0_ub hη2 hη0 ha_pos.le) (sq_nonneg Lbar)
        _ = (3 * μ / 8) * (((αk + 1) / (αk + 1)) * (Lbar ^ 2 / (ζ ^ 2 + 16 * Lbar ^ 2))) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
        _ = (3 * μ / 8) * (Lbar ^ 2 / (ζ ^ 2 + 16 * Lbar ^ 2)) := by
            rw [div_self ha_pos.ne', one_mul]
        _ ≤ (3 * μ / 8) * (1 / 16) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ hden_pos (by positivity)]
            linarith [sq_nonneg ζ]
        _ = 3 * μ / 128 := by ring
    have hμ_eta : μ * η ≤ 3 / 256 := by
      have hm := mul_le_mul_of_nonneg_left hη_le_inv hμ.le
      have hr : μ * (3 / (256 * μ)) = 3 / 256 := by field_simp [hμ.ne']
      linarith
    have ha_pos : 0 < αk + 1 := by linarith
    have ha_nn : 0 ≤ (αk + 1) * μ := mul_nonneg ha_pos.le hμ.le
    have hK0_mu_eta : (K0 : ℝ) * μ * η ≤ 3 / 128 := by
      calc (K0 : ℝ) * μ * η
          ≤ (αk + 1) * μ * η :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK0_ub hμ.le) hη0
        _ ≤ (αk + 1) * μ * (3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) :=
            mul_le_mul_of_nonneg_left hη2 ha_nn
        _ = (3 / 8 : ℝ) * (((αk + 1) / (αk + 1)) * (μ ^ 2 / (ζ ^ 2 + 16 * Lbar ^ 2))) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
        _ = (3 / 8 : ℝ) * (μ ^ 2 / (ζ ^ 2 + 16 * Lbar ^ 2)) := by
            rw [div_self ha_pos.ne', one_mul]
        _ ≤ (3 / 8 : ℝ) * (1 / 16) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ hden_pos (by positivity)]
            have hms : μ ^ 2 ≤ Lbar ^ 2 := (sq_le_sq₀ hμ.le hLbar_pos.le).mpr hμL
            nlinarith [sq_nonneg ζ]
        _ = 3 / 128 := by ring
    have h2 : (3 / 2 : ℝ) * (K0 : ℝ) * η ^ 2 * Lbar ^ 2 ≤ 9 / 8192 := by
      calc (3 / 2 : ℝ) * (K0 : ℝ) * η ^ 2 * Lbar ^ 2
          = (3 / 2 : ℝ) * η * ((K0 : ℝ) * η * Lbar ^ 2) := by ring
        _ ≤ (3 / 2 : ℝ) * η * (3 * μ / 128) :=
            mul_le_mul_of_nonneg_left hK0_eta (by positivity)
        _ = (9 / 256 : ℝ) * (μ * η) := by ring
        _ ≤ (9 / 256 : ℝ) * (3 / 256) := mul_le_mul_of_nonneg_left hμ_eta (by positivity)
        _ = 27 / 65536 := by norm_num
        _ ≤ 9 / 8192 := by norm_num
    have h3 : (K0 : ℝ) ^ 2 * η ^ 2 * Lbar ^ 2 ≤ 9 / 8192 := by
      calc (K0 : ℝ) ^ 2 * η ^ 2 * Lbar ^ 2
          = ((K0 : ℝ) * η) * ((K0 : ℝ) * η * Lbar ^ 2) := by ring
        _ ≤ ((K0 : ℝ) * η) * (3 * μ / 128) :=
            mul_le_mul_of_nonneg_left hK0_eta (by positivity)
        _ = (3 / 128 : ℝ) * ((K0 : ℝ) * μ * η) := by ring
        _ ≤ (3 / 128 : ℝ) * (3 / 128) := mul_le_mul_of_nonneg_left hK0_mu_eta (by positivity)
        _ = 9 / 16384 := by norm_num
        _ ≤ 9 / 8192 := by norm_num
    have h1' : η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) ≤ 9 / 4096 := by
      have hm := mul_le_mul_of_nonneg_left hμ_eta (by positivity : (0 : ℝ) ≤ 3 / 16)
      linarith
    have hsum_br : η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) +
        (3 / 2 : ℝ) * (K0 : ℝ) * η ^ 2 * Lbar ^ 2 +
        (K0 : ℝ) ^ 2 * η ^ 2 * Lbar ^ 2 ≤ 1 / 64 := by linarith
    calc (η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) +
          (3 / 2 : ℝ) * (K0 : ℝ) * η ^ 2 * Lbar ^ 2 +
          (K0 : ℝ) ^ 2 * η ^ 2 * Lbar ^ 2) * Γ (K0 + 1)
        ≤ (1 / 64 : ℝ) * (33545 / 31991) :=
          mul_le_mul hsum_br hΓ_K1 (hΓ_nn _) (by positivity)
      _ ≤ 1 / 4 := by norm_num
  have hmix_total :
      (η * C * ρ ^ (τk - 1) * Γ 1 + (K0 : ℝ) * (η * C * Γ (K0 + 1))) ≤ 2 * C / μ := by
    have hpow : ρ ^ (τk - 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1
    have ht1 : η * C * ρ ^ (τk - 1) * Γ 1 ≤ η * C * Γ (K0 + 1) := by
      calc η * C * ρ ^ (τk - 1) * Γ 1
          ≤ η * C * 1 * Γ (K0 + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_nonneg hη0 hC_nn))
              hΓ1_le (hΓ_nn 1) (by positivity)
        _ = η * C * Γ (K0 + 1) := by ring
    have hK1_eta : ((K0 : ℝ) + 1) * η ≤ 3 / (32 * μ) := by
      have ha_pos : 0 < αk + 1 := by linarith
      have ha_nn : 0 ≤ (αk + 1) * μ := mul_nonneg ha_pos.le hμ.le
      have hK0_part : (K0 : ℝ) * η ≤ 3 / (128 * μ) := by
        have hK0_mu : (K0 : ℝ) * μ * η ≤ 3 / 128 := by
          calc (K0 : ℝ) * μ * η
              ≤ (αk + 1) * μ * η :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK0_ub hμ.le) hη0
            _ ≤ (αk + 1) * μ * (3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) :=
                mul_le_mul_of_nonneg_left hη2 ha_nn
            _ = (3 / 8 : ℝ) * (((αk + 1) / (αk + 1)) * (μ ^ 2 / (ζ ^ 2 + 16 * Lbar ^ 2))) := by
                simp only [div_eq_mul_inv, mul_inv]; ring
            _ = (3 / 8 : ℝ) * (μ ^ 2 / (ζ ^ 2 + 16 * Lbar ^ 2)) := by
                rw [div_self ha_pos.ne', one_mul]
            _ ≤ (3 / 8 : ℝ) * (1 / 16) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [div_le_div_iff₀ hden_pos (by positivity)]
                have hms : μ ^ 2 ≤ Lbar ^ 2 := (sq_le_sq₀ hμ.le hLbar_pos.le).mpr hμL
                nlinarith [sq_nonneg ζ]
            _ = 3 / 128 := by ring
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 128 * μ)]
        have hrew : (K0 : ℝ) * η * (128 * μ) = 128 * ((K0 : ℝ) * μ * η) := by ring
        rw [hrew]
        linarith
      have hsum_eta : (K0 : ℝ) * η + η ≤ 3 / (128 * μ) + 3 / (256 * μ) :=
        add_le_add hK0_part hη_le_inv
      have hrhs : 3 / (128 * μ) + 3 / (256 * μ) ≤ 3 / (32 * μ) := by
        have h1 : 3 / (128 * μ) + 3 / (256 * μ) = (9 / 256 : ℝ) / μ := by
          field_simp [hμ.ne']; ring
        have h2 : 3 / (32 * μ) = (3 / 32 : ℝ) / μ := by field_simp [hμ.ne']
        rw [h1, h2]
        exact div_le_div_of_nonneg_right (by norm_num) hμ.le
      calc ((K0 : ℝ) + 1) * η = (K0 : ℝ) * η + η := by ring
        _ ≤ 3 / (32 * μ) := hsum_eta.trans hrhs
    calc η * C * ρ ^ (τk - 1) * Γ 1 + (K0 : ℝ) * (η * C * Γ (K0 + 1))
        ≤ η * C * Γ (K0 + 1) + (K0 : ℝ) * (η * C * Γ (K0 + 1)) := by linarith
      _ = (((K0 : ℝ) + 1) * η) * C * Γ (K0 + 1) := by ring
      _ ≤ (3 / (32 * μ)) * C * (33545 / 31991) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hK1_eta hC_nn) hΓ_K1 (hΓ_nn _)
            (by positivity)
      _ ≤ 2 * C / μ := by
          have hpos : 0 ≤ C / μ := div_nonneg hC_nn hμ.le
          have hrew : (3 / (32 * μ)) * C * (33545 / 31991) =
              ((3 * 33545 / (32 * 31991) : ℝ)) * (C / μ) := by ring
          rw [hrew, show 2 * C / μ = 2 * (C / μ) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) hpos
  have hG1_eq : merCoeffG C Lbar ζ μ η ρ τk T_k K0 1 =
      ((1 / 2 : ℝ) + η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) + η * C * ρ ^ (τk - 1)) * Γ 1 +
        ∑ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m ≤ 1),
          (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m +
        (∑ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1),
          η * C * ρ ^ ((κ m + 1) * τk - 1) * Γ m +
         ∑ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1),
          (κ m : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m) := by
    have hG_def := merCoeffG_def C Lbar ζ μ η ρ τk T_k K0 1
    dsimp only at hG_def
    rw [hG_def]
    have hκ1 : min (1 - 1) K0 = 0 := by simp
    have hsum_eq :
        ∑ m ∈ (Finset.Icc (1 + 1) T_k).filter (fun m ↦ m - κ m = 1),
          (η * C * ρ ^ ((κ m + 1) * τk - 1) + (κ m : ℝ) * η ^ 2 * Lbar ^ 2) *
            merExpWeight μ η m =
        ∑ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1),
          η * C * ρ ^ ((κ m + 1) * τk - 1) * Γ m +
        ∑ m ∈ (Finset.Icc 2 T_k).filter (fun m ↦ m - κ m = 1),
          (κ m : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [κ, Γ]; ring
    rw [hsum_eq]
    simp only [hκ1, Nat.cast_zero, zero_div, add_zero, one_mul, ↓reduceIte, Nat.reduceAdd,
      κ, Γ]
  rw [hG1_eq]
  have hhalf : (1 / 2 : ℝ) * Γ 1 ≤ 3 / 4 := by
    calc (1 / 2 : ℝ) * Γ 1 ≤ (1 / 2 : ℝ) * Γ (K0 + 1) :=
          mul_le_mul_of_nonneg_left hΓ1_le (by positivity)
      _ ≤ (1 / 2 : ℝ) * (33545 / 31991) := mul_le_mul_of_nonneg_left hΓ_K1 (by positivity)
      _ ≤ 3 / 4 := by norm_num
  have hself_quad : η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) * Γ 1 ≤
      η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) * Γ (K0 + 1) :=
    mul_le_mul_of_nonneg_left hΓ1_le (by positivity)
  linarith [hhalf, hself_quad, hS1_sum, hS2_mix, hS2_quad, hquad_small, hmix_total]

private lemma inv_merExpWeight_epoch_bound
    {Lbar M μ σ ζ FstarNorm ρ CM D αk : ℝ} {k τk K0 : ℕ}
    (hk : 1 ≤ k) (hμ : 0 < μ) (hLbar_pos : 0 < Lbar) (hM_pos : 0 < M) (hρ_pos : 0 < ρ)
    (hα_nn : 0 ≤ αk)
    (hQ₀ : 1 ≤ μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2)))
    (hμ_eta_ub1 : μ * merStepSize μ ζ Lbar (logExponent μ M D σ FstarNorm k) (epochSteps k : ℝ) ≤
      3 / 256) :
    let T_k := epochSteps k
    let pk := logExponent μ M D σ FstarNorm k
    let η := merStepSize μ ζ Lbar pk (T_k : ℝ)
    M * (D ^ 2 + 1) * (merExpWeight μ η T_k)⁻¹ ≤
      M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
          (D ^ 2 + 1) +
        (6 / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) *
          (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2) := by
  intro T_k pk η
  set Γ : ℕ → ℝ := merExpWeight μ η
  set S_noise : ℝ := 6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2
  have hT_k_ge2 : 2 ≤ T_k := two_le_epochSteps hk
  have hTk_rpos : (0 : ℝ) < (T_k : ℝ) := by exact_mod_cast (by omega : 0 < T_k)
  have hpk_ge1 : 1 ≤ pk := by
    change 1 ≤ logExponent μ M D σ FstarNorm k
    rw [logExponent_def]
    have hTk2 : (2 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hT_k_ge2
    have hlogTk : 0 < Real.log (2 ^ k : ℝ) := Real.log_pos (by linarith)
    nlinarith [Real.log_nonneg hQ₀, inv_pos.mpr hlogTk]
  have hη_pos : 0 < η := by
    change 0 < merStepSize μ ζ Lbar pk (T_k : ℝ)
    rw [merStepSize_def]
    refine lt_min (by positivity) ?_
    have hTk2 : (2 : ℝ) ≤ (T_k : ℝ) := by exact_mod_cast hT_k_ge2
    have hlogTk : 0 < Real.log (T_k : ℝ) := Real.log_pos (by linarith)
    positivity
  have hΓTk_pos : 0 < Γ T_k := by
    change 0 < merExpWeight μ η T_k
    rw [merExpWeight_def]; exact pow_pos (by positivity) T_k
  have hS_nn : 0 ≤ S_noise := by
    dsimp [S_noise]
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity)
      (pow_nonneg hρ_pos.le _))) (by positivity)
  have hdet_nn : 0 ≤ M *
      (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
        (D ^ 2 + 1) :=
    mul_nonneg (mul_nonneg hM_pos.le (Real.rpow_nonneg (by positivity) _)) (by positivity)
  rcases le_total (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)))
      (pk * Real.log (T_k : ℝ) / (μ * (T_k : ℝ))) with hmin1 | hmin2
  · have hη_eq : η = 3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)) := by
      change merStepSize μ ζ Lbar pk (T_k : ℝ) = _
      rw [merStepSize_def]; exact min_eq_left hmin1
    have hden_pos : 0 < ζ ^ 2 + 16 * Lbar ^ 2 := by positivity
    have hbase_ge :
        1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) ≤
          1 + (259 / 256 : ℝ) * μ * η := by
      rw [hη_eq]
      have h1 : 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) ≤
          3 * μ ^ 2 / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have ha1 : 1 ≤ αk + 1 := by linarith
        calc 16 * (ζ ^ 2 + 16 * Lbar ^ 2) = 16 * 1 * (ζ ^ 2 + 16 * Lbar ^ 2) := by ring
          _ ≤ 16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 (by positivity))
                hden_pos.le
      have h2 : 3 * μ ^ 2 / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)) ≤
          (259 / 256 : ℝ) * μ * (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) := by
        have hrew : (259 / 256 : ℝ) * μ * (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) =
            (259 / 256 : ℝ) * (3 * μ ^ 2 / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) := by ring
        rw [hrew]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
      exact add_le_add_right (h1.trans h2) 1
    have hinv_pow : (Γ T_k)⁻¹ ≤
        (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) := by
      change (merExpWeight μ η T_k)⁻¹ ≤ _
      rw [merExpWeight_def, Real.rpow_neg (by positivity), Real.rpow_natCast]
      exact inv_anti₀ (pow_pos (by positivity) T_k)
        (pow_le_pow_left₀ (by positivity) hbase_ge T_k)
    have hmul : M * (D ^ 2 + 1) * (Γ T_k)⁻¹ ≤
        M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
          (D ^ 2 + 1) := by
      calc M * (D ^ 2 + 1) * (Γ T_k)⁻¹
          ≤ M * (D ^ 2 + 1) *
              (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_pow (mul_nonneg hM_pos.le (by positivity))
        _ = M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
              (D ^ 2 + 1) := by ring
    exact le_add_of_le_of_nonneg hmul (by positivity)
  · have hη_eq : η = pk * Real.log (T_k : ℝ) / (μ * (T_k : ℝ)) := by
      change merStepSize μ ζ Lbar pk (T_k : ℝ) = _
      rw [merStepSize_def]; exact min_eq_right hmin2
    have hμ_eta_eq : μ * η = pk * Real.log (T_k : ℝ) / (T_k : ℝ) := by
      rw [hη_eq]; field_simp [hμ.ne']
    have hstep_le : pk * Real.log (T_k : ℝ) / (T_k : ℝ) ≤ 3 / 256 := by
      rw [← hμ_eta_eq]; exact hμ_eta_ub1
    have hrpow_le : (Γ T_k)⁻¹ ≤ (T_k : ℝ) ^ (-pk) := by
      change (merExpWeight μ η T_k)⁻¹ ≤ _
      rw [merExpWeight_def]
      have hrew : (1 + (259 / 256 : ℝ) * μ * η) =
          1 + (259 / 256 : ℝ) * (pk * Real.log (T_k : ℝ) / (T_k : ℝ)) := by
        rw [← hμ_eta_eq]; ring
      rw [hrew, ← inv_pow]
      exact inv_one_add_mul_pow_le_rpow_neg hT_k_ge2 (zero_le_one.trans hpk_ge1) hstep_le
    have hQ_pos : 0 < μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2)) :=
      zero_lt_one.trans_le hQ₀
    have hTk_rpow : (T_k : ℝ) ^ (-pk) =
        (T_k : ℝ)⁻¹ * (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2) / (μ ^ 2 * M * max 1 (D ^ 2))) := by
      have hTk_cast : (T_k : ℝ) = (2 ^ k : ℝ) := by
        change ((epochSteps k : ℕ) : ℝ) = (2 ^ k : ℝ)
        rw [epochSteps_def]
        exact_mod_cast rfl
      rw [hTk_cast]
      exact rpow_neg_logExponent hk hQ_pos
    have hD_le : D ^ 2 + 1 ≤ 2 * max 1 (D ^ 2) := by
      rw [two_mul]
      exact add_le_add (le_max_right 1 (D ^ 2)) (le_max_left 1 (D ^ 2))
    have hmax_pos : 0 < max 1 (D ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hstoch : M * (D ^ 2 + 1) * (Γ T_k)⁻¹ ≤
        (6 / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise := by
      have hnoise_ge : 6 * σ ^ 2 + 4 * FstarNorm ^ 2 ≤ S_noise := by
        dsimp [S_noise]
        have hr : 0 ≤ 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) :=
          mul_nonneg (by positivity) (pow_nonneg hρ_pos.le _)
        calc 6 * σ ^ 2 + 4 * FstarNorm ^ 2
            = (6 * σ ^ 2 + 0) + 4 * FstarNorm ^ 2 := by ring
          _ ≤ (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1))) + 4 * FstarNorm ^ 2 :=
              add_le_add (add_le_add le_rfl hr) le_rfl
      have h1_le_K01 : (1 : ℝ) ≤ (K0 : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg K0)
      calc M * (D ^ 2 + 1) * (Γ T_k)⁻¹
          ≤ M * (2 * max 1 (D ^ 2)) * ((T_k : ℝ) ^ (-pk)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD_le hM_pos.le) hrpow_le
              (inv_nonneg.mpr hΓTk_pos.le) (by positivity)
        _ = (6 / (μ ^ 2 * (T_k : ℝ))) * 1 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2) := by
            rw [hTk_rpow]
            field_simp [hμ.ne', hM_pos.ne', hmax_pos.ne', hTk_rpos.ne']; ring
        _ ≤ (6 / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1_le_K01 (by positivity))
              hnoise_ge (by positivity) (by positivity)
    exact le_add_of_nonneg_of_le hdet_nn hstoch

private lemma main_bound_from_recursion_sums
    {Lbar C CM μ σ ζ FstarNorm ρ D : ℝ} {B k : ℕ}
    (hk : 1 ≤ k) (hBk : 2 ^ k ≤ B) (hdvd : 2 ^ k ∣ B)
    (hC_nn : 0 ≤ C) (hCM : 0 ≤ CM)
    (hμ : 0 < μ) (hμL : μ ≤ Lbar) (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hC_mu : C = 0 ∨ μ ≤ 18 * C)
    (hQ₀ : 1 ≤ μ ^ 2 * detPrefactor C CM μ * max 1 (D ^ 2) /
      (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2)))
    (hB_thresh :
      let p1 := logExponent μ (detPrefactor C CM μ) D σ FstarNorm 1
      let A := 32 * p1 * effectiveMixingTime C μ ρ * (ζ ^ 2 + 16 * Lbar ^ 2) / (3 * μ ^ 2)
      A * Real.log A ≤ (B : ℝ))
    {errFinal errInit S1 S2 : ℝ} (herrInit_nn : 0 ≤ errInit) (herrInit_le : errInit ≤ D ^ 2)
    (hS1_nn : 0 ≤ S1)
    (hS1_ub :
      let T_k := epochSteps k
      let τk := replayGap B k
      let τM := effectiveMixingTime C μ ρ
      let αk := alphaParam τM (τk : ℝ)
      let K0 := Nat.ceil αk
      let M := detPrefactor C CM μ
      let pk := logExponent μ M D σ FstarNorm k
      let η := merStepSize μ ζ Lbar pk (T_k : ℝ)
      S1 ≤ merExpWeight μ η (K0 + 1) / ((259 / 256 : ℝ) * μ * η))
    (hS2_nn : 0 ≤ S2)
    (hS2_ub :
      let T_k := epochSteps k
      let τk := replayGap B k
      let τM := effectiveMixingTime C μ ρ
      let M := detPrefactor C CM μ
      let pk := logExponent μ M D σ FstarNorm k
      let η := merStepSize μ ζ Lbar pk (T_k : ℝ)
      S2 ≤ ρ ^ (τM + (τk : ℝ) - 1) * (merExpWeight μ η (T_k + 1) / ((259 / 256 : ℝ) * μ * η)))
    {G1 A_Tk H : ℝ}
    (hA_ge :
      let T_k := epochSteps k
      let M := detPrefactor C CM μ
      let pk := logExponent μ M D σ FstarNorm k
      let η := merStepSize μ ζ Lbar pk (T_k : ℝ)
      (1 / 2 : ℝ) * merExpWeight μ η T_k ≤ A_Tk)
    (hG1_nn : 0 ≤ G1) (hG1_le : G1 ≤ 1 + 2 * C / μ)
    (hH_ub :
      let T_k := epochSteps k
      let τk := replayGap B k
      let τM := effectiveMixingTime C μ ρ
      let αk := alphaParam τM (τk : ℝ)
      let K0 := Nat.ceil αk
      let M := detPrefactor C CM μ
      let pk := logExponent μ M D σ FstarNorm k
      let η := merStepSize μ ζ Lbar pk (T_k : ℝ)
      H ≤ ((K0 : ℝ) + 1) * (merExpWeight μ η (T_k + 1) / ((259 / 256 : ℝ) * μ * η)))
    (hrec :
      let T_k := epochSteps k
      let τk := replayGap B k
      let M := detPrefactor C CM μ
      let pk := logExponent μ M D σ FstarNorm k
      let η := merStepSize μ ζ Lbar pk (T_k : ℝ)
      errFinal ≤
        (G1 / A_Tk) * errInit +
          (10 * η * CM / A_Tk) * (S1 + S2) +
          (H / A_Tk) * η ^ 2 *
            (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2)) :
    let T_k := epochSteps k
    let τk := replayGap B k
    let τM := effectiveMixingTime C μ ρ
    let αk := alphaParam τM (τk : ℝ)
    let M := detPrefactor C CM μ
    let pk := logExponent μ M D σ FstarNorm k
    errFinal ≤
      M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) *
          (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) * (D ^ 2 + 1) +
        20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
        (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * ((Nat.ceil αk : ℝ) + 1) *
          (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2) := by
  intro T_k τk τM αk M pk
  set K0 : ℕ := Nat.ceil αk
  set η : ℝ := merStepSize μ ζ Lbar pk (T_k : ℝ)
  set Γ : ℕ → ℝ := merExpWeight μ η
  set S_noise : ℝ := 6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2
  have hLbar_pos : 0 < Lbar := hμ.trans_le hμL
  have hT_k_ge2 : 2 ≤ T_k := two_le_epochSteps hk
  have hτM_nn : 0 ≤ τM := by
    rcases hC_mu with hC0 | hC18
    · change 0 ≤ effectiveMixingTime C μ ρ
      rw [effectiveMixingTime_def, hC0]; simp
    · exact effectiveMixingTime_nonneg hμ hC18 hρ_pos hρ_lt1
  have hα_nn : 0 ≤ αk := alphaParam_nonneg hτM_nn (Nat.cast_nonneg _)
  have hK0_ub : (K0 : ℝ) ≤ αk + 1 := (Nat.ceil_lt_add_one hα_nn).le
  have hM_pos : 0 < M := detPrefactor_pos hC_nn hμ
  have hpk_ge1 : 1 ≤ pk := by
    change 1 ≤ logExponent μ M D σ FstarNorm k
    rw [logExponent_def]
    have hTk2 : (2 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hT_k_ge2
    have hlogTk : 0 < Real.log (2 ^ k : ℝ) := Real.log_pos (by linarith)
    nlinarith [Real.log_nonneg hQ₀, inv_pos.mpr hlogTk]
  have hη_pos : 0 < η := by
    change 0 < merStepSize μ ζ Lbar pk (T_k : ℝ)
    rw [merStepSize_def]
    refine lt_min (by positivity) ?_
    have hTk2 : (2 : ℝ) ≤ (T_k : ℝ) := by exact_mod_cast hT_k_ge2
    have hlogTk : 0 < Real.log (T_k : ℝ) := Real.log_pos (by linarith)
    positivity
  have hη0 : 0 ≤ η := hη_pos.le
  have hη1 : η ≤ 3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)) := merStepSize_le_left _ _ _ _ _
  have hη2 : η ≤ 3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) :=
    claim_eta hk hBk hdvd hμ hτM_nn hQ₀ hB_thresh
  have hη_log : η ≤ pk * Real.log (T_k : ℝ) / (μ * (T_k : ℝ)) := merStepSize_le_right _ _ _ _ _
  have hΓ_pos : ∀ n, 0 < Γ n := fun n ↦ by
    change 0 < merExpWeight μ η n
    rw [merExpWeight_def]; exact pow_pos (by positivity) n
  have hΓTk_pos : 0 < Γ T_k := hΓ_pos T_k
  have hA_ge' : (1 / 2 : ℝ) * Γ T_k ≤ A_Tk := hA_ge
  have hA_pos : 0 < A_Tk := lt_of_lt_of_le (mul_pos (by positivity) hΓTk_pos) hA_ge'
  have hinv_A : A_Tk⁻¹ ≤ 2 / Γ T_k := by
    rw [inv_eq_one_div, div_le_div_iff₀ hA_pos hΓTk_pos]; linarith
  have hμ_eta_ub1 : μ * η ≤ 3 / 256 := by
    calc μ * η ≤ μ * (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) :=
          mul_le_mul_of_nonneg_left hη1 hμ.le
      _ ≤ μ * (3 * μ / (16 * (0 + 16 * Lbar ^ 2))) := by
          refine mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) hμ.le
          linarith [sq_nonneg ζ]
      _ = (3 / 256 : ℝ) * (μ / Lbar) ^ 2 := by simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (3 / 256 : ℝ) * 1 ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (div_nonneg hμ.le hLbar_pos.le) zero_le_one).mpr
              ((div_le_one hLbar_pos).mpr hμL)) (by positivity)
      _ = 3 / 256 := by ring
  have hμ_eta_ub2 : μ * η ≤ 3 / (128 * (αk + 1)) := by
    have ha_pos : 0 < αk + 1 := by linarith
    calc μ * η ≤ μ * (3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) :=
          mul_le_mul_of_nonneg_left hη2 hμ.le
      _ ≤ μ * (3 * μ / (8 * (αk + 1) * (0 + 16 * Lbar ^ 2))) := by
          refine mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) hμ.le
          nlinarith [sq_nonneg ζ]
      _ = (3 / (128 * (αk + 1))) * (μ / Lbar) ^ 2 := by
          field_simp [ha_pos.ne', hLbar_pos.ne']; ring
      _ ≤ (3 / (128 * (αk + 1))) * 1 ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (div_nonneg hμ.le hLbar_pos.le) zero_le_one).mpr
              ((div_le_one hLbar_pos).mpr hμL)) (by positivity)
      _ = 3 / (128 * (αk + 1)) := by ring
  have hTk_rpos : (0 : ℝ) < (T_k : ℝ) := by exact_mod_cast (by omega : 0 < T_k)
  have hΓ_succ : Γ (T_k + 1) = Γ T_k * (1 + (259 / 256 : ℝ) * μ * η) := by
    change merExpWeight μ η (T_k + 1) = merExpWeight μ η T_k * (1 + (259 / 256 : ℝ) * μ * η)
    rw [merExpWeight_def, merExpWeight_def, pow_succ]
  have hR1 : (G1 / A_Tk) * errInit ≤ M * D ^ 2 * (Γ T_k)⁻¹ := by
    have h2G1 : 2 * G1 ≤ M := by
      have hM_left : 2 + 4 * C / μ ≤ M := detPrefactor_ge_left C CM μ
      calc 2 * G1 ≤ 2 * (1 + 2 * C / μ) := mul_le_mul_of_nonneg_left hG1_le (by norm_num)
        _ = 2 + 4 * C / μ := by ring
        _ ≤ M := hM_left
    calc (G1 / A_Tk) * errInit = G1 * errInit * A_Tk⁻¹ := by ring
      _ ≤ G1 * errInit * (2 / Γ T_k) :=
          mul_le_mul_of_nonneg_left hinv_A (mul_nonneg hG1_nn herrInit_nn)
      _ = (2 * G1) * errInit * (Γ T_k)⁻¹ := by ring
      _ ≤ M * D ^ 2 * (Γ T_k)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2G1 herrInit_le herrInit_nn hM_pos.le)
            (inv_nonneg.mpr hΓTk_pos.le)
  have hR2_first : (10 * η * CM / A_Tk) * S1 ≤ M * (Γ T_k)⁻¹ := by
    have hΓK1 : Γ (K0 + 1) ≤ 33545 / 31991 :=
      merExpWeight_ceil_succ_le hK0_ub hα_nn hμ hμL hη0 hη2
    have h40CM : 40 * CM / μ ≤ M := detPrefactor_ge_right C CM μ
    have hS1_ub' : S1 ≤ Γ (K0 + 1) / ((259 / 256 : ℝ) * μ * η) := hS1_ub
    calc (10 * η * CM / A_Tk) * S1 = 10 * η * CM * A_Tk⁻¹ * S1 := by ring
      _ ≤ 10 * η * CM * (2 / Γ T_k) * (Γ (K0 + 1) / ((259 / 256 : ℝ) * μ * η)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_A (by positivity)) hS1_ub' hS1_nn
            (mul_nonneg (by positivity) (div_nonneg (by positivity) hΓTk_pos.le))
      _ = ((20 * 256 / 259 : ℝ) * Γ (K0 + 1)) * (CM / μ) * (Γ T_k)⁻¹ := by
          field_simp [hμ.ne', hη_pos.ne', hΓTk_pos.ne']; ring
      _ ≤ 40 * (CM / μ) * (Γ T_k)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hCM hμ.le))
            (inv_nonneg.mpr hΓTk_pos.le)
      _ = (40 * CM / μ) * (Γ T_k)⁻¹ := by ring
      _ ≤ M * (Γ T_k)⁻¹ := mul_le_mul_of_nonneg_right h40CM (inv_nonneg.mpr hΓTk_pos.le)
  have hR2_second : (10 * η * CM / A_Tk) * S2 ≤
      20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) := by
    have hS2_ub' : S2 ≤ ρ ^ (τM + (τk : ℝ) - 1) * (Γ (T_k + 1) / ((259 / 256 : ℝ) * μ * η)) :=
      hS2_ub
    calc (10 * η * CM / A_Tk) * S2 = 10 * η * CM * A_Tk⁻¹ * S2 := by ring
      _ ≤ 10 * η * CM * (2 / Γ T_k) *
            (ρ ^ (τM + (τk : ℝ) - 1) * (Γ (T_k + 1) / ((259 / 256 : ℝ) * μ * η))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_A (by positivity)) hS2_ub' hS2_nn
            (mul_nonneg (by positivity) (div_nonneg (by positivity) hΓTk_pos.le))
      _ = 20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * ((256 / 259 : ℝ) + μ * η) := by
          rw [hΓ_succ]; field_simp [hμ.ne', hη_pos.ne', hΓTk_pos.ne']; ring
      _ ≤ 20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hS_nn : 0 ≤ S_noise := by
    dsimp [S_noise]
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity)
      (pow_nonneg hρ_pos.le _))) (by positivity)
  have hK0_r_nn : (0 : ℝ) ≤ (K0 : ℝ) := Nat.cast_nonneg K0
  have hR3 : (H / A_Tk) * η ^ 2 * S_noise ≤
      (3 * pk * Real.log (T_k : ℝ) / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise := by
    have hH_ub' : H ≤ ((K0 : ℝ) + 1) * (Γ (T_k + 1) / ((259 / 256 : ℝ) * μ * η)) := hH_ub
    have hHA : (H / A_Tk) * η ^ 2 ≤
        3 * pk * Real.log (T_k : ℝ) / (μ ^ 2 * (T_k : ℝ)) * ((K0 : ℝ) + 1) := by
      have hdiv_log : η / μ ≤ pk * Real.log (T_k : ℝ) / (μ * (T_k : ℝ)) / μ :=
        div_le_div_of_nonneg_right hη_log hμ.le
      calc (H / A_Tk) * η ^ 2 = H * A_Tk⁻¹ * η ^ 2 := by ring
        _ ≤ (((K0 : ℝ) + 1) * (Γ (T_k + 1) / ((259 / 256 : ℝ) * μ * η))) *
              (2 / Γ T_k) * η ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hH_ub' hinv_A (inv_nonneg.mpr hA_pos.le)
                (mul_nonneg (by positivity) (div_nonneg (hΓ_pos (T_k + 1)).le (by positivity))))
              (sq_nonneg η)
        _ = (2 * ((256 / 259 : ℝ) + μ * η)) * (η / μ) * ((K0 : ℝ) + 1) := by
            rw [hΓ_succ]; field_simp [hμ.ne', hη_pos.ne', hΓTk_pos.ne']
        _ ≤ 3 * (η / μ) * ((K0 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hη0 hμ.le)) (by positivity)
        _ ≤ 3 * ((pk * Real.log (T_k : ℝ) / (μ * (T_k : ℝ))) / μ) * ((K0 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv_log (by positivity)) (by positivity)
        _ = 3 * pk * Real.log (T_k : ℝ) / (μ ^ 2 * (T_k : ℝ)) * ((K0 : ℝ) + 1) := by
            field_simp [hμ.ne']
    exact mul_le_mul_of_nonneg_right hHA hS_nn
  have hΓ_inv_cases :
      M * (D ^ 2 + 1) * (Γ T_k)⁻¹ ≤
        M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
            (D ^ 2 + 1) +
          (6 / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise :=
    inv_merExpWeight_epoch_bound hk hμ hLbar_pos hM_pos hρ_pos hα_nn hQ₀ hμ_eta_ub1
  have hsum_top : errFinal ≤
      (M * (D ^ 2 + 1) * (Γ T_k)⁻¹) +
        (20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1)))) +
        ((3 * pk * Real.log (T_k : ℝ) / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise) := by
    have hr : errFinal ≤
        (G1 / A_Tk) * errInit + (10 * η * CM / A_Tk) * (S1 + S2) +
          (H / A_Tk) * η ^ 2 * S_noise := hrec
    calc errFinal
        ≤ (G1 / A_Tk) * errInit +
            ((10 * η * CM / A_Tk) * S1 + (10 * η * CM / A_Tk) * S2) +
            (H / A_Tk) * η ^ 2 * S_noise := by rw [← mul_add]; exact hr
      _ ≤ M * D ^ 2 * (Γ T_k)⁻¹ +
            (M * (Γ T_k)⁻¹ +
              20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1)))) +
            (3 * pk * Real.log (T_k : ℝ) / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise :=
          add_le_add (add_le_add hR1 (add_le_add hR2_first hR2_second)) hR3
      _ = (M * (D ^ 2 + 1) * (Γ T_k)⁻¹) +
            (20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1)))) +
            ((3 * pk * Real.log (T_k : ℝ) / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise) := by
          ring
  have hR3_comb :
      (6 / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise +
        (3 * pk * Real.log (T_k : ℝ) / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise =
      (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise := by
    field_simp [hμ.ne', hTk_rpos.ne']; ring
  refine hsum_top.trans ?_
  calc (M * (D ^ 2 + 1) * (Γ T_k)⁻¹) +
          (20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1)))) +
          ((3 * pk * Real.log (T_k : ℝ) / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise)
      ≤ (M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
            (D ^ 2 + 1) +
          (6 / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise) +
          (20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1)))) +
          ((3 * pk * Real.log (T_k : ℝ) / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise) :=
        add_le_add (add_le_add hΓ_inv_cases le_rfl) le_rfl
    _ = M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
            (D ^ 2 + 1) +
          20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
          ((6 / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise +
            (3 * pk * Real.log (T_k : ℝ) / (μ ^ 2 * (T_k : ℝ))) * ((K0 : ℝ) + 1) * S_noise) := by
          ring
    _ = _ := by rw [hR3_comb]

section MainErrorTheorems

variable {Ω Ξ E : Type*}
  {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
  (ℱ : Filtration ℕ m₀) {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
  {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde μ σ ζ CM CB ρ1 ρ2 D : ℝ}
  (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde) (hF : IsLipschitzOnSet X F L)
  (xStar : E) (hxStar : xStar ∈ X) (hmono : IsGenStronglyMonotone X F xStar μ)
  (hμ : 0 < μ) (hμL : μ ≤ combinedLipschitz L L1Tilde)
  (hFtilde_meas : Measurable (Function.uncurry Ftilde))
  (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
  (ξ : ℕ → Ω → Ξ) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
  (hVar : HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ)
  (hopt : HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1)
  (hCM : 0 ≤ CM) (hρ1_0 : 0 < ρ1) (hρ1_1 : ρ1 < 1)
  (hdiff : HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2)
  (hCB : 0 ≤ CB) (hρ2_0 : 0 < ρ2) (hρ2_1 : ρ2 < 1)
  (hIntStarSq : ∀ n, Integrable (fun ω ↦ ‖Ftilde xStar (ξ n ω)‖ ^ 2) P)
  {B k : ℕ} (hk : 1 ≤ k) (hBk : 2 ^ k ≤ B) (hdvd : 2 ^ k ∣ B)

include hX_closed hX_conv hL hL1 hF hxStar hmono hμ hμL hFtilde_meas hFtilde hξ_adapt hVar
  hopt hCM hρ1_0 hρ1_1 hdiff hCB hρ2_0 hρ2_1 hIntStarSq hk hBk hdvd in
/-- Finite-time convergence guarantee for MER over any well-spaced sample schedule `s` satisfying
`τ_k ≤ s 1` and `s t + τ_k ≤ s (t + 1)` for `1 ≤ t < T_k`. -/
theorem thm_main_error_schedule
    (xInit : Ω → E) (hbound : HasBoundedDomainAndInit X xStar xInit D)
    (hxInit_meas : StronglyMeasurable[ℱ 0] xInit)
    (s : ℕ → ℕ)
    (hs0 : replayGap B k ≤ s 1)
    (hs_step : ∀ t, 1 ≤ t → t < epochSteps k → s t + replayGap B k ≤ s (t + 1))
    (hC_mu : combinedMixingConst CM CB = 0 ∨ μ ≤ 18 * combinedMixingConst CM CB)
    (hQ₀ : 1 ≤ μ ^ 2 * detPrefactor (combinedMixingConst CM CB) CM μ * max 1 (D ^ 2) /
      (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)))
    (hB_thresh :
      let p1 := logExponent μ (detPrefactor (combinedMixingConst CM CB) CM μ) D σ ‖F xStar‖ 1
      let A := 32 * p1 * effectiveMixingTime (combinedMixingConst CM CB) μ (max ρ1 ρ2) *
        (ζ ^ 2 + 16 * (combinedLipschitz L L1Tilde) ^ 2) / (3 * μ ^ 2)
      A * Real.log A ≤ (B : ℝ)) :
    let Lbar := combinedLipschitz L L1Tilde; let C := combinedMixingConst CM CB
    let ρ := max ρ1 ρ2; let T_k := epochSteps k; let τk := replayGap B k
    let τM := effectiveMixingTime C μ ρ; let αk := alphaParam τM (τk : ℝ)
    let M := detPrefactor C CM μ; let pk := logExponent μ M D σ ‖F xStar‖ k
    let ηk := merStepSize μ ζ Lbar pk (T_k : ℝ)
    ∫ ω, ‖scheduledEpochIterate X Ftilde ηk (xInit ω) (fun n ↦ ξ n ω) s (T_k + 1) -
        xStar‖ ^ 2 ∂P ≤
      M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
          (D ^ 2 + 1) +
        20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
        (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) *
          ((Nat.ceil αk : ℝ) + 1) *
          (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) := by
  intro Lbar C ρ T_k τk τM αk M pk ηk
  have hLbar_pos : 0 < Lbar := hμ.trans_le hμL
  have hC_nn : 0 ≤ C := combinedMixingConst_nonneg hCM hCB
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ1_0 (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt hρ1_1 hρ2_1
  have hρ_le1 : ρ ≤ 1 := hρ_lt1.le
  have hτM_nn : 0 ≤ τM := by
    rcases hC_mu with hC0 | hC18
    · change 0 ≤ effectiveMixingTime (combinedMixingConst CM CB) μ ρ
      rw [effectiveMixingTime_def, hC0]; simp
    · exact effectiveMixingTime_nonneg hμ hC18 hρ_pos hρ_lt1
  have hα_nn : 0 ≤ αk := alphaParam_nonneg hτM_nn (Nat.cast_nonneg _)
  set K0 : ℕ := Nat.ceil αk
  have hK0_ub : (K0 : ℝ) ≤ αk + 1 := (Nat.ceil_lt_add_one hα_nn).le
  have hpk_ge1 : 1 ≤ pk := by
    change 1 ≤ logExponent μ M D σ ‖F xStar‖ k
    rw [logExponent_def]
    have hTk2 : (2 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast two_le_epochSteps hk
    have hlogTk : 0 < Real.log (2 ^ k : ℝ) := Real.log_pos (by linarith)
    nlinarith [Real.log_nonneg hQ₀, inv_pos.mpr hlogTk]
  have hη_pos : 0 < ηk := by
    change 0 < merStepSize μ ζ Lbar pk (T_k : ℝ)
    rw [merStepSize_def]
    refine lt_min (by positivity) ?_
    have hTk2 : (2 : ℝ) ≤ (T_k : ℝ) := by exact_mod_cast two_le_epochSteps hk
    have hlogTk : 0 < Real.log (T_k : ℝ) := Real.log_pos (by linarith)
    positivity
  have hη0 : 0 ≤ ηk := hη_pos.le
  have hη1 : ηk ≤ 3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)) := merStepSize_le_left _ _ _ _ _
  have hη2 : ηk ≤ 3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) :=
    claim_eta hk hBk hdvd hμ hτM_nn hQ₀ hB_thresh
  have hΓ_pos : ∀ n, 0 < merExpWeight μ ηk n := fun n ↦ by
    rw [merExpWeight_def]; exact pow_pos (by positivity) n
  have hrec := recursion_proposition_schedule P ℱ hX_closed hX_conv hL hL1 hF xStar hxStar hmono
    hμ hμL hFtilde_meas hFtilde ξ hξ_adapt hVar hopt hCM hρ1_0 hρ1_1 hdiff hCB hρ2_0 hρ2_1
    hIntStarSq xInit hbound hxInit_meas s T_k τk (epochSteps_pos k) (replayGap_pos hBk) hs0 hs_step
    hC_mu hη0 hη1 hη2
  have herrInit_nn : 0 ≤ ∫ ω, ‖xInit ω - xStar‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have herrInit_le : ∫ ω, ‖xInit ω - xStar‖ ^ 2 ∂P ≤ D ^ 2 := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ xInit ω - xStar) P :=
      ((hxInit_meas.mono (ℱ.le 0)).sub stronglyMeasurable_const).aestronglyMeasurable
    have hInt : Integrable (fun ω ↦ ‖xInit ω - xStar‖ ^ 2) P :=
      Integrable.of_bound (hmeas.norm.pow 2) (D ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact norm_sub_sq_le_of_hasBoundedDomainAndInit hbound ω)
    calc ∫ ω, ‖xInit ω - xStar‖ ^ 2 ∂P
        ≤ ∫ _, D ^ 2 ∂P := integral_mono hInt (integrable_const _)
            fun ω ↦ norm_sub_sq_le_of_hasBoundedDomainAndInit hbound ω
      _ = D ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hS1_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 (min T_k K0), ρ ^ (t * τk - 1) * merExpWeight μ ηk t :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hρ_pos.le _) (hΓ_pos t).le
  have hS1_ub : ∑ t ∈ Finset.Icc 1 (min T_k K0), ρ ^ (t * τk - 1) * merExpWeight μ ηk t ≤
      merExpWeight μ ηk (K0 + 1) / ((259 / 256 : ℝ) * μ * ηk) := by
    have hsub : Finset.Icc 1 (min T_k K0) ⊆ Finset.Icc 1 K0 :=
      Finset.Icc_subset_Icc_right (min_le_right _ _)
    refine ((Finset.sum_le_sum fun t _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ (hΓ_pos t).le)).trans
      (geom_sum_merExpWeight hμ hη_pos 1 K0)
    calc ρ ^ (t * τk - 1) * merExpWeight μ ηk t ≤ 1 * merExpWeight μ ηk t :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hρ_pos.le hρ_le1) (hΓ_pos t).le
      _ = merExpWeight μ ηk t := one_mul _
  have hS2_nn : 0 ≤ ∑ t ∈ Finset.Icc (K0 + 1) T_k,
      ρ ^ (τM + (τk : ℝ) - 1) * merExpWeight μ ηk t :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (Real.rpow_nonneg hρ_pos.le _) (hΓ_pos t).le
  have hS2_ub : ∑ t ∈ Finset.Icc (K0 + 1) T_k, ρ ^ (τM + (τk : ℝ) - 1) * merExpWeight μ ηk t ≤
      ρ ^ (τM + (τk : ℝ) - 1) *
        (merExpWeight μ ηk (T_k + 1) / ((259 / 256 : ℝ) * μ * ηk)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_sum_merExpWeight hμ hη_pos (K0 + 1) T_k)
      (Real.rpow_nonneg hρ_pos.le _)
  have hG1_nn : 0 ≤ merCoeffG C Lbar ζ μ ηk ρ τk T_k K0 1 := by
    rw [merCoeffG_def]; dsimp only
    refine add_nonneg (add_nonneg (mul_nonneg ?_ (hΓ_pos 1).le) ?_) ?_
    · refine add_nonneg (by positivity) ?_; split_ifs <;> positivity
    · exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (hΓ_pos m).le
    · exact Finset.sum_nonneg fun m _ ↦ mul_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg hη0 hC_nn) (pow_nonneg hρ_pos.le _))
          (by positivity)) (hΓ_pos m).le
  have hG1_le : merCoeffG C Lbar ζ μ ηk ρ τk T_k K0 1 ≤ 1 + 2 * C / μ :=
    merCoeffG_one_le hC_nn hμ hμL hρ_pos hρ_le1 hα_nn hK0_ub hη0 hη1 hη2
  have hH_ub : merCoeffH μ ηk T_k K0 ≤
      ((K0 : ℝ) + 1) * (merExpWeight μ ηk (T_k + 1) / ((259 / 256 : ℝ) * μ * ηk)) := by
    refine (?_ : merCoeffH μ ηk T_k K0 ≤
      ((K0 : ℝ) + 1) * ∑ t ∈ Finset.Icc 1 T_k, merExpWeight μ ηk t).trans
      (mul_le_mul_of_nonneg_left (geom_sum_merExpWeight hμ hη_pos 1 T_k) (by positivity))
    rw [merCoeffH_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right ?_ (hΓ_pos t).le
    have hm : min ((t : ℝ) - 1) (K0 : ℝ) ≤ (K0 : ℝ) := min_le_right _ _
    linarith
  exact main_bound_from_recursion_sums hk hBk hdvd hC_nn hCM hμ hμL hρ_pos hρ_lt1 hC_mu
    hQ₀ hB_thresh herrInit_nn herrInit_le hS1_nn hS1_ub hS2_nn hS2_ub
    (merCoeffA_ge_half hμ hμL hη0 hη1 T_k) hG1_nn hG1_le hH_ub hrec

include hX_closed hX_conv hL hL1 hF hxStar hmono hμ hμL hFtilde_meas hFtilde hξ_adapt hVar
  hopt hCM hρ1_0 hρ1_1 hdiff hCB hρ2_0 hρ2_1 hIntStarSq hk hBk hdvd in
/-- Finite-time expected squared error bound for static-buffer MER at the end of epoch `k`
(`merIterate ... k (T_k + 1)`). -/
theorem thm_main_error
    (xInit : ℕ → Ω → E) (hbound : HasBoundedDomainAndInit X xStar (xInit k) D)
    (hxInit_meas : StronglyMeasurable[ℱ 0] (xInit k))
    (hC_mu : combinedMixingConst CM CB = 0 ∨ μ ≤ 18 * combinedMixingConst CM CB)
    (hQ₀ : 1 ≤ μ ^ 2 * detPrefactor (combinedMixingConst CM CB) CM μ * max 1 (D ^ 2) /
      (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)))
    (hB_thresh :
      let p1 := logExponent μ (detPrefactor (combinedMixingConst CM CB) CM μ) D σ ‖F xStar‖ 1
      let A := 32 * p1 * effectiveMixingTime (combinedMixingConst CM CB) μ (max ρ1 ρ2) *
        (ζ ^ 2 + 16 * (combinedLipschitz L L1Tilde) ^ 2) / (3 * μ ^ 2)
      A * Real.log A ≤ (B : ℝ)) :
    let Lbar := combinedLipschitz L L1Tilde; let C := combinedMixingConst CM CB
    let ρ := max ρ1 ρ2; let T_k := epochSteps k; let τk := replayGap B k
    let τM := effectiveMixingTime C μ ρ; let αk := alphaParam τM (τk : ℝ)
    let M := detPrefactor C CM μ; let pk := logExponent μ M D σ ‖F xStar‖ k
    let η : ℕ → ℝ := fun j ↦
      merStepSize μ ζ Lbar (logExponent μ M D σ ‖F xStar‖ j) (epochSteps j : ℝ)
    ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (T_k + 1) -
        xStar‖ ^ 2 ∂P ≤
      M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
          (D ^ 2 + 1) +
        20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) *
          (1 + 3 / (128 * (αk + 1))) +
        (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * ((Nat.ceil αk : ℝ) + 1) *
          (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) := by
  intro Lbar C ρ T_k τk τM αk M pk η
  have hs0 : τk ≤ 1 * τk := by simp
  have hs_step : ∀ t, 1 ≤ t → t < T_k → t * τk + τk ≤ (t + 1) * τk :=
    fun t _ _ ↦ by ring_nf; exact le_rfl
  have hsched := thm_main_error_schedule P ℱ hX_closed hX_conv hL hL1 hF xStar hxStar hmono
    hμ hμL hFtilde_meas hFtilde ξ hξ_adapt hVar hopt hCM hρ1_0 hρ1_1 hdiff hCB hρ2_0 hρ2_1
    hIntStarSq hk hBk hdvd (xInit k) hbound hxInit_meas (fun m ↦ m * τk) hs0 hs_step
    hC_mu hQ₀ hB_thresh
  have hlhs : ∫ ω, ‖scheduledEpochIterate X Ftilde (η k) (xInit k ω) (fun n ↦ ξ n ω)
      (fun m ↦ m * τk) (T_k + 1) - xStar‖ ^ 2 ∂P =
      ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (T_k + 1) -
        xStar‖ ^ 2 ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have heq := scheduledEpochIterate_static_eq_merIterate X Ftilde B η (fun j ↦ xInit j ω)
      (fun n ↦ ξ n ω) k (T_k + 1)
    change ‖scheduledEpochIterate X Ftilde (η k) (xInit k ω) (fun n ↦ ξ n ω)
        (fun m ↦ m * replayGap B k) (T_k + 1) - xStar‖ ^ 2 = _
    rw [heq]
  dsimp only at hsched
  change ∫ ω, ‖scheduledEpochIterate X Ftilde (η k) (xInit k ω) (fun n ↦ ξ n ω)
      (fun m ↦ m * τk) (T_k + 1) - xStar‖ ^ 2 ∂P ≤ _ at hsched
  rw [hlhs] at hsched
  exact hsched

include hX_closed hX_conv hL hL1 hF hxStar hmono hμ hμL hFtilde_meas hFtilde hξ_adapt hVar
  hopt hCM hρ1_0 hρ1_1 hdiff hCB hρ2_0 hρ2_1 hIntStarSq hk hBk hdvd in
/-- Dynamic-buffer finite-time convergence guarantee under `merDynamicIndexTrace` (delete-and-append
buffer): starting from any strictly increasing buffer index map `idx0` with `j + 1 ≤ idx0 j` and
strictly increasing fresh stream arrivals `nextStreamIdx`, the epoch `k` MER iterate satisfies the
exact same finite-time bound as in `thm_main_error`. -/
theorem thm_main_error_dynamic
    (idx0 : Fin B → ℕ) (nextStreamIdx : ℕ → ℕ)
    (hidx_mono : StrictMono idx0) (hidx_base : ∀ j : Fin B, j.val + 1 ≤ idx0 j)
    (hnext_mono : StrictMono nextStreamIdx) (hnext_gt : ∀ j : Fin B, idx0 j < nextStreamIdx 0)
    (xInit : Ω → E) (hbound : HasBoundedDomainAndInit X xStar xInit D)
    (hxInit_meas : StronglyMeasurable[ℱ 0] xInit)
    (hC_mu : combinedMixingConst CM CB = 0 ∨ μ ≤ 18 * combinedMixingConst CM CB)
    (hQ₀ : 1 ≤ μ ^ 2 * detPrefactor (combinedMixingConst CM CB) CM μ * max 1 (D ^ 2) /
      (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)))
    (hB_thresh :
      let p1 := logExponent μ (detPrefactor (combinedMixingConst CM CB) CM μ) D σ ‖F xStar‖ 1
      let A := 32 * p1 * effectiveMixingTime (combinedMixingConst CM CB) μ (max ρ1 ρ2) *
        (ζ ^ 2 + 16 * (combinedLipschitz L L1Tilde) ^ 2) / (3 * μ ^ 2)
      A * Real.log A ≤ (B : ℝ)) :
    let hB_eq : B = epochSteps k * replayGap B k := (epochSteps_mul_replayGap_eq hdvd).symm
    let pos := merEpochSlot hB_eq (replayGap_pos hBk) (epochSteps_pos k)
    let sDyn : ℕ → ℕ := fun m ↦
      if m = 0 then 0 else merDynamicIndexTrace idx0 pos nextStreamIdx (m - 1) (pos (m - 1))
    let αk := alphaParam (effectiveMixingTime (combinedMixingConst CM CB) μ (max ρ1 ρ2))
      (replayGap B k : ℝ)
    let M := detPrefactor (combinedMixingConst CM CB) CM μ
    let pk := logExponent μ M D σ ‖F xStar‖ k
    let ηk := merStepSize μ ζ (combinedLipschitz L L1Tilde) pk (epochSteps k : ℝ)
    ∫ ω, ‖scheduledEpochIterate X Ftilde ηk (xInit ω) (fun n ↦ ξ n ω) sDyn
        (epochSteps k + 1) - xStar‖ ^ 2 ∂P ≤
      M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) *
          (ζ ^ 2 + 16 * (combinedLipschitz L L1Tilde) ^ 2))) ^ (-(epochSteps k : ℝ)) *
          (D ^ 2 + 1) +
        20 * (CM * (max ρ1 ρ2) ^
            (effectiveMixingTime (combinedMixingConst CM CB) μ (max ρ1 ρ2) +
              (replayGap B k : ℝ) - 1) / μ) *
          (1 + 3 / (128 * (αk + 1))) +
        (3 * (2 + pk * Real.log (epochSteps k : ℝ)) / (μ ^ 2 * (epochSteps k : ℝ))) *
          ((Nat.ceil αk : ℝ) + 1) *
          (6 * σ ^ 2 + 25 * CM ^ 2 * (max ρ1 ρ2) ^ (2 * (replayGap B k - 1)) +
            4 * ‖F xStar‖ ^ 2) := by
  intro hB_eq pos sDyn αk M pk ηk
  set T_k := epochSteps k
  set τk := replayGap B k
  have hgap := merDynamic_epoch_index_gap hB_eq (replayGap_pos hBk) (epochSteps_pos k)
    idx0 nextStreamIdx hidx_mono hidx_base hnext_mono hnext_gt
  dsimp only at hgap
  have hs0 : τk ≤ sDyn 1 := by
    dsimp [sDyn]
    exact hgap.1
  have hs_step : ∀ t, 1 ≤ t → t < T_k → sDyn t + τk ≤ sDyn (t + 1) := by
    intro t ht1 htT
    have ht_ne : t ≠ 0 := by omega
    have hstep := hgap.2 (t - 1) (by omega)
    change merDynamicIndexTrace idx0 pos nextStreamIdx (t - 1) (pos (t - 1)) + τk ≤
      merDynamicIndexTrace idx0 pos nextStreamIdx (t - 1 + 1) (pos (t - 1 + 1)) at hstep
    rw [show t - 1 + 1 = t by omega] at hstep
    have lhs_eq : sDyn t = merDynamicIndexTrace idx0 pos nextStreamIdx (t - 1) (pos (t - 1)) := by
      dsimp [sDyn]; exact ite_eq_right (fun h ↦ absurd h ht_ne)
    have rhs_eq : sDyn (t + 1) = merDynamicIndexTrace idx0 pos nextStreamIdx t (pos t) := rfl
    rw [lhs_eq, rhs_eq]
    exact hstep
  exact thm_main_error_schedule P ℱ hX_closed hX_conv hL hL1 hF xStar hxStar hmono
    hμ hμL hFtilde_meas hFtilde ξ hξ_adapt hVar hopt hCM hρ1_0 hρ1_1 hdiff hCB hρ2_0 hρ2_1
    hIntStarSq hk hBk hdvd xInit hbound hxInit_meas sDyn hs0 hs_step hC_mu hQ₀ hB_thresh

end MainErrorTheorems

end StepSizeAndMainTheorem

end Papers.arxiv_2601_01502
