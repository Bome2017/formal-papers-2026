module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Sharayu Moharir, Neeraja
   Sahasrabudhe, "Opinion Dynamics with Memory Loss and Communication Delays", arXiv:2608.10491,
   https://arxiv.org/abs/2608.10491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10491.Defs
public import Papers.arxiv_2608_10491.CompanionSpectral
public import Papers.arxiv_2608_10491.BotDynamics

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Explicit Bot-Augmented Network Examples and Strategy Comparisons

Closed-form equilibrium computations, bot-strength thresholds, Sherman–Morrison inversion,
hub-and-spoke attachment comparisons, and two-bot cancellation classification for the
bot-augmented opinion dynamics model (`arXiv:2608.10491`), proved under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`sec:bots`):
* `\label{eg:two_nodes_one_bot}`:
  `twoNodeBotDet`, `det_one_sub_twoNodeBot`, `twoNodeBotDet_pos`, `twoNodes_oneBot_fixedPt_zero`,
  `twoNodes_oneBot_fixedPt_one`, `twoNodes_oneBot_shift_zero_iff`, `twoNodes_oneBot_shift_one_iff`.
* `\label{eg:general_network_same_bot_weight}`: `uniformBot_one_sub_pos`, `uniformBot_fixedPt_eq`,
  `uniformBot_fixedPt_alpha_zero`, `uniformBot_threshold_iff`.
* `\label{eg:complete_varying_bot}`: `completeVaryingBotNetwork`,
  `isStochasticBotNetwork_completeVaryingBot`, `inv_smul_one_sub_completeVaryingBot`,
  `completeVaryingBot_fixedPt_apply`, `completeVaryingBot_threshold_iff`.
* `\label{eg:HS_bot_tohub}`, `\label{eqn:fixed_pt_compare_hubspoke}`:
  `hubSpokeToHubNetwork`, `hubSpokeToAllNetwork`, `hubSpokeToHub_fixedPt_hub`,
  `hubSpokeToHub_fixedPt_spoke`, `hubSpokeToAll_fixedPt_hub`, `hubSpokeToAll_fixedPt_spoke`,
  `hubSpokeToHub_threshold_iff`, `hubSpokeToAll_threshold_iff`, `hubSpoke_spoke_sub_eq`,
  `hubSpoke_spoke_gt_iff`, `hubSpoke_spoke_lt_iff`.
* `\label{eg:two_nodes_two_bots}`: `twoBotsCoeffMatrix`, `twoBotsCoeffMatrix_eq_adjugate_mul`,
  `twoBots_cancellation_iff_coeffMatrix`, `det_twoBotsCoeffMatrix`,
  `det_twoBotsCoeffMatrix_eq_zero_iff`, `twoBots_det_zero_cases`,
  `twoBots_coeffMatrix_col_proportional`, `twoBots_ratio_case1`, `twoBots_ratio_case2`,
  `twoBots_ratio_case3`.

## Formalization Notes

See `README.md#formalization-notes` for Sherman–Morrison and the two-bot determinant sign.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2608_10491

private lemma one_sub_mul_pos_of_abs_lt (M : ℕ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    0 < 1 - c₂ * M := by
  linarith [mul_le_mul_of_nonneg_right (le_abs_self c₂) (Nat.cast_nonneg (α := ℝ) M)]

private lemma one_sub_scaled_pos_of_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (M : ℕ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) : 0 < 1 - c₂ * M * s := by
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self c₂) (Nat.cast_nonneg M)) hs0
  have h2 := mul_le_mul_of_nonneg_left hs1 (mul_nonneg (abs_nonneg c₂) (Nat.cast_nonneg M))
  linarith

private lemma div_sub_homo_eq {A D K η c₁ E : ℝ} (hD : D ≠ 0) (hE : E ≠ 0)
    (h : A * E - c₁ * D = K * (η * E - c₁)) : A / D - c₁ / E = K * (η - c₁ / E) / D := by
  field_simp [hD, hE]; linarith

private lemma homo_lt_div_iff {A D K η c₁ : ℝ} {M : ℕ} {c₂ : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hE : 0 < 1 - c₂ * M) (h : A * (1 - c₂ * M) - c₁ * D = K * (η * (1 - c₂ * M) - c₁)) :
    homoFixedPtScalar M c₁ c₂ < A / D ↔ homoFixedPtScalar M c₁ c₂ < η := by
  rw [← sub_pos, homoFixedPtScalar_def, div_sub_homo_eq hD.ne' hE.ne' h,
    div_pos_iff_of_pos_right hD, mul_pos_iff_of_pos_left hK, sub_pos]

/-! ### 1. Two-node network with a single bot -/

section TwoNodesOneBot

/-- Determinant of `I_2 - (c₂ * M) • G.regMatrix` for a two-node bot-augmented network. -/
def twoNodeBotDet {K : ℕ} (G : BotNetwork 2 K) (M : ℕ) (c₂ : ℝ) : ℝ :=
  1 - c₂ * M * (G.regMatrix 0 0 + G.regMatrix 1 1) +
    (c₂ * M) ^ 2 * (G.regMatrix 0 0 * G.regMatrix 1 1 - G.regMatrix 1 0 * G.regMatrix 0 1)

theorem twoNodeBotDet_def {K : ℕ} (G : BotNetwork 2 K) (M : ℕ) (c₂ : ℝ) :
    twoNodeBotDet G M c₂ = 1 - c₂ * M * (G.regMatrix 0 0 + G.regMatrix 1 1) +
      (c₂ * M) ^ 2 * (G.regMatrix 0 0 * G.regMatrix 1 1 - G.regMatrix 1 0 * G.regMatrix 0 1) := by
  rfl

/-- Identification of `(I_2 - (c₂ * M) • G.regMatrix).det` with `twoNodeBotDet G M c₂`. -/
theorem det_one_sub_twoNodeBot {K : ℕ} (G : BotNetwork 2 K) (M : ℕ) (c₂ : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix).det =
      twoNodeBotDet G M c₂ := by
  rw [Matrix.det_fin_two, twoNodeBotDet_def]; simp; ring

/-- Strict positivity of `twoNodeBotDet G M c₂` under stochasticity and `|c₂| * M < 1`. -/
theorem twoNodeBotDet_pos {K : ℕ} {G : BotNetwork 2 K} (hG : IsStochasticBotNetwork G)
    (M : ℕ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) : 0 < twoNodeBotDet G M c₂ := by
  have hsto := hG.regMatrix_isRowSubstochastic
  rw [twoNodeBotDet_def]; set a : ℝ := c₂ * (M : ℝ)
  have ha : |a| < 1 := by rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
  have hr0 : G.regMatrix 0 0 + G.regMatrix 0 1 ≤ 1 := by
    simpa [Fin.sum_univ_two] using hsto.rowSum_le_one 0
  have hr1 : G.regMatrix 1 0 + G.regMatrix 1 1 ≤ 1 := by
    simpa [Fin.sum_univ_two] using hsto.rowSum_le_one 1
  have hd0 : |a| * G.regMatrix 0 1 < 1 - a * G.regMatrix 0 0 := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self a) (hsto.nonneg 0 0),
      mul_le_mul_of_nonneg_left hr0 (abs_nonneg a)]
  have hd1 : |a| * G.regMatrix 1 0 < 1 - a * G.regMatrix 1 1 := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self a) (hsto.nonneg 1 1),
      mul_le_mul_of_nonneg_left hr1 (abs_nonneg a)]
  have hlt := mul_lt_mul'' hd0 hd1 (mul_nonneg (abs_nonneg a) (hsto.nonneg 0 1))
    (mul_nonneg (abs_nonneg a) (hsto.nonneg 1 0))
  rw [show |a| * G.regMatrix 0 1 * (|a| * G.regMatrix 1 0) =
      |a| ^ 2 * (G.regMatrix 1 0 * G.regMatrix 0 1) by ring, sq_abs] at hlt
  ring_nf at hlt ⊢; linarith

private lemma twoNodes_oneBot_fixedPt_eq {G : BotNetwork 2 1} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ =
      ![((1 - c₂ * M * G.regMatrix 1 1) * (G.regMatrix 0 0 + G.regMatrix 0 1) * c₁ +
            (c₂ * M * G.regMatrix 0 1) * (G.regMatrix 1 0 + G.regMatrix 1 1) * c₁ +
            G.strength 0 * (G.botMatrix 0 0 * (1 - c₂ * M * G.regMatrix 1 1) +
              c₂ * M * G.regMatrix 0 1 * G.botMatrix 1 0)) / twoNodeBotDet G M c₂,
        ((1 - c₂ * M * G.regMatrix 0 0) * (G.regMatrix 1 0 + G.regMatrix 1 1) * c₁ +
            (c₂ * M * G.regMatrix 1 0) * (G.regMatrix 0 0 + G.regMatrix 0 1) * c₁ +
            G.strength 0 * (G.botMatrix 1 0 * (1 - c₂ * M * G.regMatrix 0 0) +
              c₂ * M * G.regMatrix 1 0 * G.botMatrix 0 0)) / twoNodeBotDet G M c₂] := by
  have hD := (twoNodeBotDet_pos hG M hc₂).ne'
  symm; refine botFixedPt_unique hG M c₁ hc₂ ?_; ext i
  fin_cases i <;>
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, BotNetwork.botForcing_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
      field_simp [hD]; rw [twoNodeBotDet_def]; ring

/-- Closed-form equilibrium belief of node `0` in a two-node network with one bot. -/
theorem twoNodes_oneBot_fixedPt_zero {G : BotNetwork 2 1} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ 0 =
      ((1 - c₂ * M * G.regMatrix 1 1) * (G.regMatrix 0 0 + G.regMatrix 0 1) * c₁ +
          (c₂ * M * G.regMatrix 0 1) * (G.regMatrix 1 0 + G.regMatrix 1 1) * c₁ +
          G.strength 0 * (G.botMatrix 0 0 * (1 - c₂ * M * G.regMatrix 1 1) +
            c₂ * M * G.regMatrix 0 1 * G.botMatrix 1 0)) / twoNodeBotDet G M c₂ := by
  simpa using congrFun (twoNodes_oneBot_fixedPt_eq hG M c₁ hc₂) 0

/-- Closed-form equilibrium belief of node `1` in a two-node network with one bot. -/
theorem twoNodes_oneBot_fixedPt_one {G : BotNetwork 2 1} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ 1 =
      ((1 - c₂ * M * G.regMatrix 0 0) * (G.regMatrix 1 0 + G.regMatrix 1 1) * c₁ +
          (c₂ * M * G.regMatrix 1 0) * (G.regMatrix 0 0 + G.regMatrix 0 1) * c₁ +
          G.strength 0 * (G.botMatrix 1 0 * (1 - c₂ * M * G.regMatrix 0 0) +
            c₂ * M * G.regMatrix 1 0 * G.botMatrix 0 0)) / twoNodeBotDet G M c₂ := by
  simpa using congrFun (twoNodes_oneBot_fixedPt_eq hG M c₁ hc₂) 1

private lemma twoNodes_oneBot_rows {G : BotNetwork 2 1} (hG : IsStochasticBotNetwork G) :
    G.botMatrix 0 0 = 1 - G.regMatrix 0 0 - G.regMatrix 0 1 ∧
      G.botMatrix 1 0 = 1 - G.regMatrix 1 0 - G.regMatrix 1 1 := by
  have h := ((isStochasticBotNetwork_def G).mp hG).2.2.1
  have h0 := h 0; have h1 := h 1
  simp only [Fin.sum_univ_two, Fin.sum_univ_one] at h0 h1; exact ⟨by linarith, by linarith⟩

/-- Upward-shift threshold equivalence for node `0` in a two-node network with one bot. -/
theorem twoNodes_oneBot_shift_zero_iff {G : BotNetwork 2 1} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1)
    (hcoeff : 0 < G.botMatrix 0 0 * (1 - c₂ * M * G.regMatrix 1 1) +
      c₂ * M * G.regMatrix 0 1 * G.botMatrix 1 0) :
    homoFixedPtScalar M c₁ c₂ < G.fixedPt M c₁ c₂ 0 ↔
      homoFixedPtScalar M c₁ c₂ < G.strength 0 := by
  obtain ⟨hr0, hr1⟩ := twoNodes_oneBot_rows hG
  rw [twoNodes_oneBot_fixedPt_zero hG M c₁ hc₂]
  exact homo_lt_div_iff (twoNodeBotDet_pos hG M hc₂) hcoeff (one_sub_mul_pos_of_abs_lt M hc₂)
    (by rw [twoNodeBotDet_def, hr0, hr1]; ring)

/-- Upward-shift threshold equivalence for node `1` in a two-node network with one bot. -/
theorem twoNodes_oneBot_shift_one_iff {G : BotNetwork 2 1} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1)
    (hcoeff : 0 < G.botMatrix 1 0 * (1 - c₂ * M * G.regMatrix 0 0) +
      c₂ * M * G.regMatrix 1 0 * G.botMatrix 0 0) :
    homoFixedPtScalar M c₁ c₂ < G.fixedPt M c₁ c₂ 1 ↔
      homoFixedPtScalar M c₁ c₂ < G.strength 0 := by
  obtain ⟨hr0, hr1⟩ := twoNodes_oneBot_rows hG
  rw [twoNodes_oneBot_fixedPt_one hG M c₁ hc₂]
  exact homo_lt_div_iff (twoNodeBotDet_pos hG M hc₂) hcoeff (one_sub_mul_pos_of_abs_lt M hc₂)
    (by rw [twoNodeBotDet_def, hr0, hr1]; ring)

end TwoNodesOneBot

/-! ### 2. General network with uniform bot weight -/

section UniformBot

private lemma uniformBot_weight_bounds {N : ℕ} (hN : 0 < N) {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) {α : ℝ} (hα : ∀ i, G.botMatrix i 0 = α) : 0 ≤ α ∧ α ≤ 1 := by
  let i₀ : Fin N := ⟨0, hN⟩; have h := (isStochasticBotNetwork_def G).mp hG
  have hrow := h.2.2.1 i₀; rw [Fin.sum_univ_one, hα i₀] at hrow
  exact ⟨hα i₀ ▸ h.2.1 i₀ 0,
    by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ h.1 i₀ j]⟩

/-- Positivity of `1 - (1 - α) * M * c₂` for `α ∈ [0, 1]` and `|c₂| * M < 1`. -/
theorem uniformBot_one_sub_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (M : ℕ) {c₂ : ℝ}
    (hc₂ : |c₂| * M < 1) : 0 < 1 - (1 - α) * M * c₂ := by
  linarith [one_sub_scaled_pos_of_mem_Icc (s := 1 - α) (sub_nonneg.mpr hα1) (by linarith) M hc₂]

/-- Closed-form constant equilibrium vector for a general network with uniform bot weight `α`. -/
theorem uniformBot_fixedPt_eq {N : ℕ} {G : BotNetwork N 1} (hG : IsStochasticBotNetwork G)
    {α : ℝ} (hα : ∀ i, G.botMatrix i 0 = α) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ =
      fun _ ↦ ((1 - α) * c₁ + α * G.strength 0) / (1 - (1 - α) * M * c₂) := by
  cases Nat.eq_zero_or_pos N with
  | inl hN => subst hN; ext i; exact Fin.elim0 i
  | inr hN =>
    obtain ⟨hα0, hα1⟩ := uniformBot_weight_bounds hN hG hα
    have hden := (uniformBot_one_sub_pos hα0 hα1 M hc₂).ne'
    symm; refine botFixedPt_unique hG M c₁ hc₂ ?_; ext i
    have hrow : ∑ j : Fin N, G.regMatrix i j = 1 - α := by
      have hr := ((isStochasticBotNetwork_def G).mp hG).2.2.1 i
      rw [Fin.sum_univ_one, hα i] at hr; linarith
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      BotNetwork.botForcing_apply, Fin.sum_univ_one, hα i]
    simp only [← Finset.sum_mul, hrow]; field_simp [hden]; ring

/-- When `α = 0`, the uniform-bot equilibrium reduces to `homoFixedPtVec`. -/
theorem uniformBot_fixedPt_alpha_zero {N : ℕ} {G : BotNetwork N 1} (hG : IsStochasticBotNetwork G)
    (hα : ∀ i, G.botMatrix i 0 = 0) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ = homoFixedPtVec N M c₁ c₂ := by
  rw [uniformBot_fixedPt_eq hG hα M c₁ hc₂]; ext i
  rw [homoFixedPtVec_apply, homoFixedPtScalar_def]; ring_nf

/-- Bot-strength threshold equivalence for positive uniform bot weight `α > 0`. -/
theorem uniformBot_threshold_iff {N : ℕ} [NeZero N] {G : BotNetwork N 1}
    (hG : IsStochasticBotNetwork G) {α : ℝ} (hα : ∀ i, G.botMatrix i 0 = α)
    (hα_pos : 0 < α) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    homoFixedPtScalar M c₁ c₂ <
        ((1 - α) * c₁ + α * G.strength 0) / (1 - (1 - α) * M * c₂) ↔
      homoFixedPtScalar M c₁ c₂ < G.strength 0 := by
  have hα1 := (uniformBot_weight_bounds (Nat.pos_of_ne_zero (NeZero.ne N)) hG hα).2
  exact homo_lt_div_iff (uniformBot_one_sub_pos hα_pos.le hα1 M hc₂) hα_pos
    (one_sub_mul_pos_of_abs_lt M hc₂) (by ring)

end UniformBot

/-! ### 3. Complete symmetric network with varying bot weights -/

section CompleteVaryingBot

/-- Complete symmetric `N`-node network with varying bot weights `α` and uniform regular weights
`(1 - α i) / N`. -/
noncomputable def completeVaryingBotNetwork {N : ℕ} (α : Fin N → ℝ) (η : ℝ) : BotNetwork N 1 where
  regMatrix := Matrix.of fun i _ ↦ (1 - α i) / (N : ℝ)
  botMatrix := Matrix.of fun i _ ↦ α i
  strength := fun _ ↦ η

theorem completeVaryingBotNetwork_def {N : ℕ} (α : Fin N → ℝ) (η : ℝ) :
    completeVaryingBotNetwork α η =
      { regMatrix := Matrix.of fun i _ ↦ (1 - α i) / (N : ℝ)
        botMatrix := Matrix.of fun i _ ↦ α i
        strength := fun _ ↦ η } := by rfl

@[simp, grind =]
theorem completeVaryingBotNetwork_regMatrix_apply {N : ℕ} (α : Fin N → ℝ) (η : ℝ) (i j : Fin N) :
    (completeVaryingBotNetwork α η).regMatrix i j = (1 - α i) / (N : ℝ) := by rfl

@[simp, grind =]
theorem completeVaryingBotNetwork_botMatrix_apply {N : ℕ} (α : Fin N → ℝ) (η : ℝ)
    (i : Fin N) (k : Fin 1) : (completeVaryingBotNetwork α η).botMatrix i k = α i := by rfl

@[simp, grind =]
theorem completeVaryingBotNetwork_strength_apply {N : ℕ} (α : Fin N → ℝ) (η : ℝ) (k : Fin 1) :
    (completeVaryingBotNetwork α η).strength k = η := by rfl

/-- Stochasticity of `completeVaryingBotNetwork α η` for `N > 0`, `α i ∈ [0, 1]`, `η ∈ (0, 1]`. -/
theorem isStochasticBotNetwork_completeVaryingBot {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) {η : ℝ} (hη : 0 < η ∧ η ≤ 1) :
    IsStochasticBotNetwork (completeVaryingBotNetwork α η) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [isStochasticBotNetwork_def]
  refine ⟨fun i _ ↦ div_nonneg (sub_nonneg.mpr (hα i).2) (Nat.cast_nonneg N),
    fun i _ ↦ (hα i).1, fun i ↦ ?_, fun _ ↦ hη⟩
  simp [mul_div_cancel₀ _ hN0]

private lemma completeVaryingBot_denom_pos {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (M : ℕ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    0 < (N : ℝ) + c₂ * M * ((∑ k : Fin N, α k) - (N : ℝ)) := by
  have hsum_nn : 0 ≤ ∑ k : Fin N, α k := Finset.sum_nonneg fun k _ ↦ (hα k).1
  have hsum_le : ∑ k : Fin N, α k ≤ (N : ℝ) :=
    (Finset.sum_le_sum fun k _ ↦ (hα k).2).trans (by simp)
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self c₂) (Nat.cast_nonneg M)) (sub_nonneg.mpr hsum_le)
  have h2 := mul_le_mul_of_nonneg_left (show (N : ℝ) - ∑ k : Fin N, α k ≤ N by linarith)
    (mul_nonneg (abs_nonneg c₂) (Nat.cast_nonneg M))
  linarith [mul_lt_mul_of_pos_right hc₂ (Nat.cast_pos.mpr hN)]

private lemma completeVaryingBot_shermanMorrison_aux {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (M : ℕ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    let B : Matrix (Fin N) (Fin N) ℝ :=
      (N : ℝ) • 1 - (c₂ * (M : ℝ)) • Matrix.vecMulVec (fun i ↦ 1 - α i) (fun _ ↦ 1)
    IsUnit B ∧ B⁻¹ = (N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) +
      ((c₂ * M) / ((N : ℝ) * ((N : ℝ) + c₂ * M * ((∑ k : Fin N, α k) - (N : ℝ))))) •
        Matrix.vecMulVec (fun i ↦ 1 - α i) (fun _ ↦ 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hden := (completeVaryingBot_denom_pos hN hα M hc₂).ne'
  let A : Matrix (Fin N) (Fin N) ℝ := (N : ℝ) • 1
  let u : Fin N → ℝ := fun i ↦ 1 - α i; let v : Fin N → ℝ := fun _ ↦ 1
  have hA_mul : A * ((N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) = 1 := by
    simp [A, smul_smul, inv_mul_cancel₀ hN0]
  have hA : IsUnit A :=
    isUnit_iff_exists.mpr ⟨(N : ℝ)⁻¹ • 1, hA_mul, by simp [A, smul_smul, mul_inv_cancel₀ hN0]⟩
  have hA_inv : A⁻¹ = (N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) := Matrix.inv_eq_right_inv hA_mul
  have hA_u : A⁻¹ *ᵥ u = (N : ℝ)⁻¹ • u := by rw [hA_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hv_A : v ᵥ* A⁻¹ = (N : ℝ)⁻¹ • v := by rw [hA_inv, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hdot : v ⬝ᵥ (A⁻¹ *ᵥ u) = (N : ℝ)⁻¹ * ((N : ℝ) - ∑ k : Fin N, α k) := by
    rw [hA_u, dotProduct]; simp [v, u, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hcap : 1 + -(c₂ * (M : ℝ)) * (v ⬝ᵥ (A⁻¹ *ᵥ u)) =
      ((N : ℝ) + c₂ * M * ((∑ k : Fin N, α k) - (N : ℝ))) / (N : ℝ) := by
    rw [hdot]; field_simp [hN0]; ring
  have hd : 1 + -(c₂ * (M : ℝ)) * (v ⬝ᵥ (A⁻¹ *ᵥ u)) ≠ 0 := by rw [hcap]; exact div_ne_zero hden hN0
  have hlhs : A + (-(c₂ * (M : ℝ))) • Matrix.vecMulVec u v =
      (N : ℝ) • 1 - (c₂ * (M : ℝ)) • Matrix.vecMulVec u v := by rw [neg_smul, sub_eq_add_neg]
  refine ⟨by rw [← hlhs]; exact (Matrix.sherman_morrison_isUnit_add_smul_iff hA _ u v).mpr hd, ?_⟩
  rw [← hlhs, Matrix.sherman_morrison_inv_add_smul_vecMulVec hA _ hd, hcap, hA_u, hv_A, hA_inv]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.smul_apply, u, v]; field_simp [hN0, hden]; ring

/-- Repaired Sherman–Morrison inverse of `N I_N - c₂ M u 1_Nᵀ` with `u_i = 1 - α_i`. -/
theorem inv_smul_one_sub_completeVaryingBot {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (M : ℕ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    ((N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) -
        (c₂ * (M : ℝ)) • Matrix.vecMulVec (fun i ↦ 1 - α i) (fun _ ↦ 1))⁻¹ =
      (N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) +
        ((c₂ * M) / ((N : ℝ) * ((N : ℝ) + c₂ * M * ((∑ k : Fin N, α k) - (N : ℝ))))) •
          Matrix.vecMulVec (fun i ↦ 1 - α i) (fun _ ↦ 1) :=
  (completeVaryingBot_shermanMorrison_aux hN hα M hc₂).2

/-- Closed-form equilibrium belief of node `i` in `completeVaryingBotNetwork α η`. -/
theorem completeVaryingBot_fixedPt_apply {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (η : ℝ) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1)
    (i : Fin N) :
    (completeVaryingBotNetwork α η).fixedPt M c₁ c₂ i =
      ((N : ℝ) * (c₁ * (1 - α i)) +
          η * ((N : ℝ) * α i +
            c₂ * M * ((∑ j ∈ Finset.univ.erase i, α j) - ((N : ℝ) - 1) * α i))) /
        ((N : ℝ) + c₂ * M * ((∑ k : Fin N, α k) - (N : ℝ))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hden := (completeVaryingBot_denom_pos hN hα M hc₂).ne'
  obtain ⟨hunitB, hBinv⟩ := completeVaryingBot_shermanMorrison_aux hN hα M hc₂
  set B : Matrix (Fin N) (Fin N) ℝ :=
    (N : ℝ) • 1 - (c₂ * (M : ℝ)) • Matrix.vecMulVec (fun i ↦ 1 - α i) (fun _ ↦ 1)
  have hfac : (1 : Matrix (Fin N) (Fin N) ℝ) -
      (c₂ * (M : ℝ)) • (completeVaryingBotNetwork α η).regMatrix = (N : ℝ)⁻¹ • B := by
    ext r c; simp [B, Matrix.one_apply, Matrix.vecMulVec_apply]; split_ifs
    · field_simp [hN0]
    · field_simp [hN0]; ring
  have hinv : ((1 : Matrix (Fin N) (Fin N) ℝ) -
      (c₂ * (M : ℝ)) • (completeVaryingBotNetwork α η).regMatrix)⁻¹ = (N : ℝ) • B⁻¹ := by
    rw [hfac]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hN0, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitB)]
  have hforcing : ∀ j : Fin N,
      (completeVaryingBotNetwork α η).botForcing c₁ j = c₁ * (1 - α j) + α j * η := fun j ↦ by
    rw [BotNetwork.botForcing_apply, Fin.sum_univ_one]; simp [mul_div_cancel₀ _ hN0]
  rw [BotNetwork.fixedPt_def, hinv, hBinv, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, mul_one, mul_assoc, ← Finset.mul_sum, hforcing]
  have hsum_f : ∑ j : Fin N, (c₁ * (1 - α j) + α j * η) =
      c₁ * ((N : ℝ) - ∑ k : Fin N, α k) + η * ∑ k : Fin N, α k := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp; ring
  rw [hsum_f, Finset.sum_erase_eq_sub (Finset.mem_univ i)]; field_simp [hN0, hden]; ring

/-- Upward-shift threshold equivalence for every node of `completeVaryingBotNetwork α η`. -/
theorem completeVaryingBot_threshold_iff {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) (hα_pos : ∃ k : Fin N, 0 < α k) (η : ℝ) {M : ℕ} (hM : 0 < M)
    (c₁ : ℝ) {c₂ : ℝ} (hc₂_pos : 0 < c₂) (hc₂ : c₂ * M < 1) (i : Fin N) :
    homoFixedPtScalar M c₁ c₂ < (completeVaryingBotNetwork α η).fixedPt M c₁ c₂ i ↔
      homoFixedPtScalar M c₁ c₂ < η := by
  have hc₂_abs : |c₂| * M < 1 := by rwa [abs_of_pos hc₂_pos]
  obtain ⟨k₀, hk₀⟩ := hα_pos
  have hsum_pos : 0 < ∑ k : Fin N, α k :=
    lt_of_lt_of_le hk₀ (Finset.single_le_sum (fun k _ ↦ (hα k).1) (Finset.mem_univ k₀))
  have hcoeff : 0 < (N : ℝ) * (1 - c₂ * M) * α i + c₂ * M * ∑ k : Fin N, α k := by
    linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hc₂.le)) (hα i).1,
      mul_pos (mul_pos hc₂_pos (Nat.cast_pos.mpr hM)) hsum_pos]
  rw [completeVaryingBot_fixedPt_apply hN hα η M c₁ hc₂_abs i]
  exact homo_lt_div_iff (completeVaryingBot_denom_pos hN hα M hc₂_abs) hcoeff
    (one_sub_mul_pos_of_abs_lt M hc₂_abs)
    (by rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; ring)

end CompleteVaryingBot

/-! ### 4. Hub-and-spoke networks and bot-attachment strategy comparison -/

section HubAndSpoke

variable {N : ℕ} [NeZero N]

/-- Hub-and-spoke network where a single bot influences every node `i` with weight `sB i`. -/
def hubSpokeToAllNetwork (s₁ sB : Fin N → ℝ) (η : ℝ) : BotNetwork N 1 where
  regMatrix := Matrix.of fun i j ↦ if j = 0 then s₁ i else 0
  botMatrix := Matrix.of fun i _ ↦ sB i
  strength := fun _ ↦ η

theorem hubSpokeToAllNetwork_def (s₁ sB : Fin N → ℝ) (η : ℝ) :
    hubSpokeToAllNetwork s₁ sB η =
      { regMatrix := Matrix.of fun i j ↦ if j = 0 then s₁ i else 0
        botMatrix := Matrix.of fun i _ ↦ sB i
        strength := fun _ ↦ η } := by rfl

@[simp, grind =]
theorem hubSpokeToAllNetwork_regMatrix_apply (s₁ sB : Fin N → ℝ) (η : ℝ) (i j : Fin N) :
    (hubSpokeToAllNetwork s₁ sB η).regMatrix i j = if j = 0 then s₁ i else 0 := by rfl

@[simp, grind =]
theorem hubSpokeToAllNetwork_botMatrix_apply (s₁ sB : Fin N → ℝ) (η : ℝ) (i : Fin N) (k : Fin 1) :
    (hubSpokeToAllNetwork s₁ sB η).botMatrix i k = sB i := by rfl

@[simp, grind =]
theorem hubSpokeToAllNetwork_strength_apply (s₁ sB : Fin N → ℝ) (η : ℝ) (k : Fin 1) :
    (hubSpokeToAllNetwork s₁ sB η).strength k = η := by rfl

/-- Stochasticity of `hubSpokeToAllNetwork`. -/
theorem isStochasticBotNetwork_hubSpokeToAll {s₁ sB : Fin N → ℝ} {η : ℝ}
    (hs₁ : ∀ i, 0 ≤ s₁ i) (hsB : ∀ i, 0 ≤ sB i) (hsum : ∀ i, s₁ i + sB i = 1)
    (hη : 0 < η ∧ η ≤ 1) : IsStochasticBotNetwork (hubSpokeToAllNetwork s₁ sB η) := by
  rw [isStochasticBotNetwork_def]
  refine ⟨fun i j ↦ by
      rw [hubSpokeToAllNetwork_regMatrix_apply]; split_ifs; exacts [hs₁ i, le_rfl],
    fun i _ ↦ hsB i, fun i ↦ by simp [hsum i], fun _ ↦ hη⟩

/-- Hub-and-spoke network where a single bot influences only the hub `0` with weight `s₁B`. -/
def hubSpokeToHubNetwork (s₁₁ s₁B η : ℝ) : BotNetwork N 1 where
  regMatrix := Matrix.of fun i j ↦ if j = 0 then (if i = 0 then s₁₁ else 1) else 0
  botMatrix := Matrix.of fun i _ ↦ if i = 0 then s₁B else 0
  strength := fun _ ↦ η

theorem hubSpokeToHubNetwork_def (s₁₁ s₁B η : ℝ) :
    hubSpokeToHubNetwork (N := N) s₁₁ s₁B η =
      { regMatrix := Matrix.of fun i j ↦ if j = 0 then (if i = 0 then s₁₁ else 1) else 0
        botMatrix := Matrix.of fun i _ ↦ if i = 0 then s₁B else 0
        strength := fun _ ↦ η } := by rfl

@[simp, grind =]
theorem hubSpokeToHubNetwork_regMatrix_apply (s₁₁ s₁B η : ℝ) (i j : Fin N) :
    (hubSpokeToHubNetwork (N := N) s₁₁ s₁B η).regMatrix i j =
      if j = 0 then (if i = 0 then s₁₁ else 1) else 0 := by rfl

@[simp, grind =]
theorem hubSpokeToHubNetwork_botMatrix_apply (s₁₁ s₁B η : ℝ) (i : Fin N) (k : Fin 1) :
    (hubSpokeToHubNetwork (N := N) s₁₁ s₁B η).botMatrix i k = if i = 0 then s₁B else 0 := by rfl

@[simp, grind =]
theorem hubSpokeToHubNetwork_strength_apply (s₁₁ s₁B η : ℝ) (k : Fin 1) :
    (hubSpokeToHubNetwork (N := N) s₁₁ s₁B η).strength k = η := by rfl

private lemma hubSpokeToHub_eq_toAll (s₁₁ s₁B η : ℝ) :
    hubSpokeToHubNetwork (N := N) s₁₁ s₁B η =
      hubSpokeToAllNetwork (fun i ↦ if i = 0 then s₁₁ else 1)
        (fun i ↦ if i = 0 then s₁B else 0) η := by
  rw [hubSpokeToHubNetwork_def, hubSpokeToAllNetwork_def]

/-- Stochasticity of `hubSpokeToHubNetwork`. -/
theorem isStochasticBotNetwork_hubSpokeToHub {s₁₁ s₁B η : ℝ} (hs₁₁ : 0 ≤ s₁₁) (hs₁B : 0 ≤ s₁B)
    (hsum : s₁₁ + s₁B = 1) (hη : 0 < η ∧ η ≤ 1) :
    IsStochasticBotNetwork (hubSpokeToHubNetwork (N := N) s₁₁ s₁B η) := by
  rw [hubSpokeToHub_eq_toAll]
  exact isStochasticBotNetwork_hubSpokeToAll (fun i ↦ by split_ifs <;> linarith)
    (fun i ↦ by split_ifs <;> linarith) (fun i ↦ by split_ifs <;> linarith) hη

private lemma inv_one_sub_hubSpokeToAll_regMatrix (s₁ sB : Fin N → ℝ) (η : ℝ)
    (M : ℕ) (c₂ : ℝ) (hd : 1 - c₂ * M * s₁ 0 ≠ 0) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) -
        (c₂ * (M : ℝ)) • (hubSpokeToAllNetwork s₁ sB η).regMatrix)⁻¹ =
      (1 : Matrix (Fin N) (Fin N) ℝ) +
        ((c₂ * M) / (1 - c₂ * M * s₁ 0)) • (hubSpokeToAllNetwork s₁ sB η).regMatrix := by
  set R := (hubSpokeToAllNetwork s₁ sB η).regMatrix
  have hR2 : R * R = s₁ 0 • R := by
    ext i k; simp [R, Matrix.mul_apply, ite_mul]; split_ifs <;> ring
  refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hR2, smul_smul]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]; field_simp [hd]; ring

/-- Closed-form equilibrium belief of any node `i` (hub or spoke) in `hubSpokeToAllNetwork`. -/
theorem hubSpokeToAll_fixedPt_spoke (s₁ sB : Fin N → ℝ) (η : ℝ)
    (M : ℕ) (c₁ c₂ : ℝ) (hd : 1 - c₂ * M * s₁ 0 ≠ 0) (i : Fin N) :
    (hubSpokeToAllNetwork s₁ sB η).fixedPt M c₁ c₂ i =
      (c₁ * s₁ i + η * (sB i + c₂ * M * (s₁ i * sB 0 - s₁ 0 * sB i))) /
        (1 - c₂ * M * s₁ 0) := by
  rw [BotNetwork.fixedPt_def, inv_one_sub_hubSpokeToAll_regMatrix s₁ sB η M c₂ hd,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    hubSpokeToAllNetwork_regMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, BotNetwork.botForcing_apply, hubSpokeToAllNetwork_botMatrix_apply,
    hubSpokeToAllNetwork_strength_apply, Fin.sum_univ_one]
  field_simp [hd]; ring

/-- Closed-form equilibrium belief of the hub in `hubSpokeToAllNetwork`. -/
theorem hubSpokeToAll_fixedPt_hub (s₁ sB : Fin N → ℝ) (η : ℝ)
    (M : ℕ) (c₁ c₂ : ℝ) (hd : 1 - c₂ * M * s₁ 0 ≠ 0) :
    (hubSpokeToAllNetwork s₁ sB η).fixedPt M c₁ c₂ 0 =
      (c₁ * s₁ 0 + sB 0 * η) / (1 - c₂ * M * s₁ 0) := by
  rw [hubSpokeToAll_fixedPt_spoke s₁ sB η M c₁ c₂ hd 0]; congr 1; ring

/-- Closed-form equilibrium belief of the hub in `hubSpokeToHubNetwork`. -/
theorem hubSpokeToHub_fixedPt_hub (s₁₁ s₁B η : ℝ) (M : ℕ) (c₁ c₂ : ℝ)
    (hd : 1 - s₁₁ * c₂ * M ≠ 0) :
    (hubSpokeToHubNetwork (N := N) s₁₁ s₁B η).fixedPt M c₁ c₂ 0 =
      (s₁₁ * c₁ + s₁B * η) / (1 - s₁₁ * c₂ * M) := by
  rw [hubSpokeToHub_eq_toAll, hubSpokeToAll_fixedPt_hub _ _ η M c₁ c₂
    (by simp only [↓reduceIte]; exact fun h ↦ hd (by linear_combination h))]
  simp only [↓reduceIte]; congr 1 <;> ring

/-- Closed-form equilibrium belief of any spoke `i ≠ 0` in `hubSpokeToHubNetwork`. -/
theorem hubSpokeToHub_fixedPt_spoke (s₁₁ s₁B η : ℝ) (M : ℕ) (c₁ c₂ : ℝ)
    (hd : 1 - s₁₁ * c₂ * M ≠ 0) {i : Fin N} (hi : i ≠ 0) :
    (hubSpokeToHubNetwork (N := N) s₁₁ s₁B η).fixedPt M c₁ c₂ i =
      (c₁ + s₁B * η * c₂ * M) / (1 - s₁₁ * c₂ * M) := by
  rw [hubSpokeToHub_eq_toAll, hubSpokeToAll_fixedPt_spoke _ _ η M c₁ c₂
    (by simp only [↓reduceIte]; exact fun h ↦ hd (by linear_combination h)) i]
  simp only [hi, ↓reduceIte]; congr 1 <;> ring

/-- Upward-shift threshold equivalence for every node of `hubSpokeToHubNetwork`. -/
theorem hubSpokeToHub_threshold_iff {s₁₁ s₁B η : ℝ} (hs₁₁ : 0 ≤ s₁₁) (hs₁B : 0 < s₁B)
    (hsum : s₁₁ + s₁B = 1) {M : ℕ} (hM : 0 < M) (c₁ : ℝ) {c₂ : ℝ} (hc₂_pos : 0 < c₂)
    (hc₂ : c₂ * M < 1) (i : Fin N) :
    homoFixedPtScalar M c₁ c₂ < (hubSpokeToHubNetwork (N := N) s₁₁ s₁B η).fixedPt M c₁ c₂ i ↔
      homoFixedPtScalar M c₁ c₂ < η := by
  have hc₂_abs : |c₂| * M < 1 := by rwa [abs_of_pos hc₂_pos]
  have h1 := one_sub_mul_pos_of_abs_lt M hc₂_abs
  have hd_pos : 0 < 1 - s₁₁ * c₂ * M := by
    linarith [one_sub_scaled_pos_of_mem_Icc hs₁₁ (by linarith) M hc₂_abs]
  have hs₁₁_eq : s₁₁ = 1 - s₁B := by linarith
  by_cases hi : i = 0
  · subst hi; rw [hubSpokeToHub_fixedPt_hub s₁₁ s₁B η M c₁ c₂ hd_pos.ne']
    exact homo_lt_div_iff hd_pos hs₁B h1 (by rw [hs₁₁_eq]; ring)
  · rw [hubSpokeToHub_fixedPt_spoke s₁₁ s₁B η M c₁ c₂ hd_pos.ne' hi]
    exact homo_lt_div_iff hd_pos (mul_pos (mul_pos hs₁B hc₂_pos) (Nat.cast_pos.mpr hM)) h1
      (by rw [hs₁₁_eq]; ring)

/-- Upward-shift threshold equivalence for every node of `hubSpokeToAllNetwork` (`0 < sB 0`). -/
theorem hubSpokeToAll_threshold_iff {s₁ sB : Fin N → ℝ} {η : ℝ} (hs₁ : ∀ j, 0 ≤ s₁ j)
    (hsB : ∀ j, 0 ≤ sB j) (hsum : ∀ j, s₁ j + sB j = 1) (hsB0 : 0 < sB 0) {M : ℕ} (hM : 0 < M)
    (c₁ : ℝ) {c₂ : ℝ} (hc₂_pos : 0 < c₂) (hc₂ : c₂ * M < 1) (i : Fin N) :
    homoFixedPtScalar M c₁ c₂ < (hubSpokeToAllNetwork s₁ sB η).fixedPt M c₁ c₂ i ↔
      homoFixedPtScalar M c₁ c₂ < η := by
  have hc₂_abs : |c₂| * M < 1 := by rwa [abs_of_pos hc₂_pos]
  have h1 := one_sub_mul_pos_of_abs_lt M hc₂_abs
  have hd_pos := one_sub_scaled_pos_of_mem_Icc (hs₁ 0) (by linarith [hsB 0, hsum 0]) M hc₂_abs
  have hcoeff : 0 < (1 - c₂ * M) * sB i + c₂ * M * sB 0 := by
    linarith [mul_nonneg h1.le (hsB i), mul_pos (mul_pos hc₂_pos (Nat.cast_pos.mpr hM)) hsB0]
  rw [hubSpokeToAll_fixedPt_spoke s₁ sB η M c₁ c₂ hd_pos.ne' i]
  exact homo_lt_div_iff hd_pos hcoeff h1
    (by rw [show s₁ i = 1 - sB i by linarith [hsum i], show s₁ 0 = 1 - sB 0 by linarith [hsum 0]]
        ring)

/-- Exact difference between a spoke's equilibrium under hub-only vs. all-nodes bot attachment. -/
theorem hubSpoke_spoke_sub_eq {s₁₁ s₁B η : ℝ} {s₁ sB : Fin N → ℝ}
    (hs₁0 : s₁ 0 = s₁₁) (hsB0 : sB 0 = s₁B) (hsum0 : s₁₁ + s₁B = 1)
    {i : Fin N} (hi : i ≠ 0) (hsumi : s₁ i + sB i = 1)
    (M : ℕ) (c₁ c₂ : ℝ) (hd : 1 - c₂ * M * s₁₁ ≠ 0) :
    (hubSpokeToHubNetwork (N := N) s₁₁ s₁B η).fixedPt M c₁ c₂ i -
        (hubSpokeToAllNetwork s₁ sB η).fixedPt M c₁ c₂ i =
      sB i * (c₁ + η * (c₂ * M - 1)) / (1 - c₂ * M * s₁₁) := by
  rw [hubSpokeToHub_fixedPt_spoke s₁₁ s₁B η M c₁ c₂ (fun h ↦ hd (by linear_combination h)) hi,
    hubSpokeToAll_fixedPt_spoke s₁ sB η M c₁ c₂ (by rwa [hs₁0]) i, hs₁0, hsB0,
    show 1 - s₁₁ * c₂ * M = 1 - c₂ * M * s₁₁ by ring]
  field_simp [hd]
  rw [show s₁₁ = 1 - s₁B by linarith, show s₁ i = 1 - sB i by linarith]; ring

/-- Spoke-belief comparison (`hubSpokeToAll < hubSpokeToHub`): all-nodes attachment yields a
strictly lower spoke equilibrium than hub-only attachment iff `η < p^{(*)}`. -/
theorem hubSpoke_spoke_gt_iff {s₁₁ s₁B η : ℝ} {s₁ sB : Fin N → ℝ}
    (hs₁0 : s₁ 0 = s₁₁) (hsB0 : sB 0 = s₁B) (hs₁₁0 : 0 ≤ s₁₁) (hs₁₁1 : s₁₁ ≤ 1)
    (hsum0 : s₁₁ + s₁B = 1) {i : Fin N} (hi : i ≠ 0) (hsBi : 0 < sB i)
    (hsumi : s₁ i + sB i = 1) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    (hubSpokeToAllNetwork s₁ sB η).fixedPt M c₁ c₂ i <
        (hubSpokeToHubNetwork (N := N) s₁₁ s₁B η).fixedPt M c₁ c₂ i ↔
      η < homoFixedPtScalar M c₁ c₂ := by
  have h1 := one_sub_mul_pos_of_abs_lt M hc₂
  have hd := one_sub_scaled_pos_of_mem_Icc hs₁₁0 hs₁₁1 M hc₂
  rw [← sub_pos, hubSpoke_spoke_sub_eq hs₁0 hsB0 hsum0 hi hsumi M c₁ c₂ hd.ne',
    div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left hsBi, homoFixedPtScalar_def,
    lt_div_iff₀ h1]
  constructor <;> intro h <;> linarith

/-- Symmetric spoke-belief comparison (`hubSpokeToHub < hubSpokeToAll`): all-nodes attachment
yields a strictly higher spoke equilibrium than hub-only attachment iff `p^{(*)} < η`. -/
theorem hubSpoke_spoke_lt_iff {s₁₁ s₁B η : ℝ} {s₁ sB : Fin N → ℝ}
    (hs₁0 : s₁ 0 = s₁₁) (hsB0 : sB 0 = s₁B) (hs₁₁0 : 0 ≤ s₁₁) (hs₁₁1 : s₁₁ ≤ 1)
    (hsum0 : s₁₁ + s₁B = 1) {i : Fin N} (hi : i ≠ 0) (hsBi : 0 < sB i)
    (hsumi : s₁ i + sB i = 1) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    (hubSpokeToHubNetwork (N := N) s₁₁ s₁B η).fixedPt M c₁ c₂ i <
        (hubSpokeToAllNetwork s₁ sB η).fixedPt M c₁ c₂ i ↔
      homoFixedPtScalar M c₁ c₂ < η := by
  have h1 := one_sub_mul_pos_of_abs_lt M hc₂
  have hd := one_sub_scaled_pos_of_mem_Icc hs₁₁0 hs₁₁1 M hc₂
  rw [← sub_neg, ← neg_pos, hubSpoke_spoke_sub_eq hs₁0 hsB0 hsum0 hi hsumi M c₁ c₂ hd.ne',
    ← neg_div, ← mul_neg, div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left hsBi,
    homoFixedPtScalar_def, div_lt_iff₀ h1]
  constructor <;> intro h <;> linarith

end HubAndSpoke

/-! ### 5. Two-node network with two bots and cancellation classification -/

section TwoNodesTwoBots

/-- Cancellation coefficient matrix `C` for a two-node network with two bots. -/
def twoBotsCoeffMatrix (G : BotNetwork 2 2) (M : ℕ) (c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k ↦
    if i = 0 then
      G.botMatrix 0 k * (1 - c₂ * M * G.regMatrix 1 1) +
        c₂ * M * G.regMatrix 0 1 * G.botMatrix 1 k
    else
      G.botMatrix 1 k * (1 - c₂ * M * G.regMatrix 0 0) +
        c₂ * M * G.regMatrix 1 0 * G.botMatrix 0 k

theorem twoBotsCoeffMatrix_def (G : BotNetwork 2 2) (M : ℕ) (c₂ : ℝ) :
    twoBotsCoeffMatrix G M c₂ = Matrix.of fun i k ↦
      if i = 0 then
        G.botMatrix 0 k * (1 - c₂ * M * G.regMatrix 1 1) +
          c₂ * M * G.regMatrix 0 1 * G.botMatrix 1 k
      else
        G.botMatrix 1 k * (1 - c₂ * M * G.regMatrix 0 0) +
          c₂ * M * G.regMatrix 1 0 * G.botMatrix 0 k := by rfl

@[simp, grind =]
theorem twoBotsCoeffMatrix_zero (G : BotNetwork 2 2) (M : ℕ) (c₂ : ℝ) (k : Fin 2) :
    twoBotsCoeffMatrix G M c₂ 0 k =
      G.botMatrix 0 k * (1 - c₂ * M * G.regMatrix 1 1) +
        c₂ * M * G.regMatrix 0 1 * G.botMatrix 1 k := by rfl

@[simp, grind =]
theorem twoBotsCoeffMatrix_one (G : BotNetwork 2 2) (M : ℕ) (c₂ : ℝ) (k : Fin 2) :
    twoBotsCoeffMatrix G M c₂ 1 k =
      G.botMatrix 1 k * (1 - c₂ * M * G.regMatrix 0 0) +
        c₂ * M * G.regMatrix 1 0 * G.botMatrix 0 k := by rfl

/-- Factorization `twoBotsCoeffMatrix G M c₂ = (I_2 - (c₂ * M) • G.regMatrix).adjugate *
G.botMatrix`. -/
theorem twoBotsCoeffMatrix_eq_adjugate_mul (G : BotNetwork 2 2) (M : ℕ) (c₂ : ℝ) :
    twoBotsCoeffMatrix G M c₂ =
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (c₂ * (M : ℝ)) • G.regMatrix).adjugate * G.botMatrix := by
  ext i k; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  fin_cases i <;> simp [twoBotsCoeffMatrix_zero, twoBotsCoeffMatrix_one] <;> ring

/-- Cancellation equivalence via `twoBotsCoeffMatrix`. -/
theorem twoBots_cancellation_iff_coeffMatrix {G : BotNetwork 2 2}
    (hG : IsStochasticBotNetwork G) (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    G.fixedPt M c₁ c₂ = homoFixedPtVec 2 M c₁ c₂ ↔
      twoBotsCoeffMatrix G M c₂ *ᵥ G.centeredStrength M c₁ c₂ = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - (c₂ * (M : ℝ)) • G.regMatrix
  have hdet : A.det ≠ 0 := by
    rw [show A.det = twoNodeBotDet G M c₂ from det_one_sub_twoNodeBot G M c₂]
    exact (twoNodeBotDet_pos hG M hc₂).ne'
  rw [multiBot_fixedPt_eq_iff hG M c₁ hc₂, twoBotsCoeffMatrix_eq_adjugate_mul,
    ← Matrix.mulVec_mulVec]
  refine ⟨fun h ↦ by rw [h, Matrix.mulVec_zero], fun h ↦ ?_⟩
  have hmul := congrArg (A *ᵥ ·) h
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hmul
  exact (smul_eq_zero.mp hmul).resolve_left hdet

/-- Repaired determinant identity for `twoBotsCoeffMatrix G M c₂` (with a minus sign on
`G.regMatrix 0 1 * G.regMatrix 1 0`). -/
theorem det_twoBotsCoeffMatrix (G : BotNetwork 2 2) (M : ℕ) (c₂ : ℝ) :
    (twoBotsCoeffMatrix G M c₂).det =
      (G.botMatrix 0 0 * G.botMatrix 1 1 - G.botMatrix 0 1 * G.botMatrix 1 0) *
        (1 - c₂ * M * (G.regMatrix 0 0 + G.regMatrix 1 1) +
          (c₂ * M) ^ 2 *
            (G.regMatrix 0 0 * G.regMatrix 1 1 - G.regMatrix 0 1 * G.regMatrix 1 0)) := by
  rw [Matrix.det_fin_two, twoBotsCoeffMatrix_zero, twoBotsCoeffMatrix_zero,
    twoBotsCoeffMatrix_one, twoBotsCoeffMatrix_one]; ring

/-- Singularity characterization of `twoBotsCoeffMatrix G M c₂`. -/
theorem det_twoBotsCoeffMatrix_eq_zero_iff {G : BotNetwork 2 2}
    (hG : IsStochasticBotNetwork G) (M : ℕ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    (twoBotsCoeffMatrix G M c₂).det = 0 ↔
      G.botMatrix 0 0 * G.botMatrix 1 1 = G.botMatrix 0 1 * G.botMatrix 1 0 := by
  rw [det_twoBotsCoeffMatrix, show 1 - c₂ * M * (G.regMatrix 0 0 + G.regMatrix 1 1) +
      (c₂ * M) ^ 2 * (G.regMatrix 0 0 * G.regMatrix 1 1 - G.regMatrix 0 1 * G.regMatrix 1 0) =
      twoNodeBotDet G M c₂ by rw [twoNodeBotDet_def]; ring,
    mul_eq_zero, or_iff_left (twoNodeBotDet_pos hG M hc₂).ne', sub_eq_zero]

/-- Exhaustive three-case classification of singular bot-influence matrices in a stochastic
two-node two-bot network where every bot influences at least one node. -/
theorem twoBots_det_zero_cases {G : BotNetwork 2 2} (hG : IsStochasticBotNetwork G)
    (hinf : EveryBotInfluences G)
    (hdet : G.botMatrix 0 0 * G.botMatrix 1 1 = G.botMatrix 0 1 * G.botMatrix 1 0) :
    (G.botMatrix 0 0 = 0 ∧ G.botMatrix 0 1 = 0 ∧ 0 < G.botMatrix 1 0 ∧ 0 < G.botMatrix 1 1) ∨
      (G.botMatrix 1 0 = 0 ∧ G.botMatrix 1 1 = 0 ∧ 0 < G.botMatrix 0 0 ∧ 0 < G.botMatrix 0 1) ∨
      (0 < G.botMatrix 0 0 ∧ 0 < G.botMatrix 0 1 ∧
        0 < G.botMatrix 1 0 ∧ 0 < G.botMatrix 1 1) := by
  have hnn := ((isStochasticBotNetwork_def G).mp hG).2.1
  have hbot : ∀ k : Fin 2, 0 < G.botMatrix 0 k ∨ 0 < G.botMatrix 1 k := fun k ↦ by
    obtain ⟨i, hi⟩ := (everyBotInfluences_def G).mp hinf k; fin_cases i; exacts [.inl hi, .inr hi]
  rcases (hnn 0 0).eq_or_lt with h00 | h00
  · have h10 := (hbot 0).resolve_left (by linarith)
    have h01 : G.botMatrix 0 1 = 0 := by
      rw [← h00, zero_mul] at hdet; exact (mul_eq_zero.mp hdet.symm).resolve_right h10.ne'
    exact .inl ⟨h00.symm, h01, h10, (hbot 1).resolve_left (by linarith)⟩
  · rcases (hnn 1 0).eq_or_lt with h10 | h10
    · have h11 : G.botMatrix 1 1 = 0 := by
        rw [← h10, mul_zero] at hdet; exact (mul_eq_zero.mp hdet).resolve_left h00.ne'
      exact .inr (.inl ⟨h10.symm, h11, h00, (hbot 1).resolve_right (by linarith)⟩)
    · rcases (hnn 0 1).eq_or_lt with h01 | h01
      · have h11 := (hbot 1).resolve_left (by linarith)
        rw [← h01, zero_mul] at hdet; exact absurd hdet (mul_pos h00 h11).ne'
      · rcases (hnn 1 1).eq_or_lt with h11 | h11
        · rw [← h11, mul_zero] at hdet; exact absurd hdet.symm (mul_pos h01 h10).ne'
        · exact .inr (.inr ⟨h00, h01, h10, h11⟩)

/-- Column proportionality of `twoBotsCoeffMatrix` when `G.botMatrix` is singular with positive
second column. -/
theorem twoBots_coeffMatrix_col_proportional (G : BotNetwork 2 2) (M : ℕ) (c₂ : ℝ)
    (h01 : 0 < G.botMatrix 0 1) (h11 : 0 < G.botMatrix 1 1)
    (hdet : G.botMatrix 0 0 * G.botMatrix 1 1 = G.botMatrix 0 1 * G.botMatrix 1 0) :
    G.botMatrix 0 0 / G.botMatrix 0 1 = G.botMatrix 1 0 / G.botMatrix 1 1 ∧
      ∀ i : Fin 2, twoBotsCoeffMatrix G M c₂ i 0 =
        (G.botMatrix 0 0 / G.botMatrix 0 1) * twoBotsCoeffMatrix G M c₂ i 1 := by
  refine ⟨by field_simp [h01.ne', h11.ne']; exact hdet, fun i ↦ ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, twoBotsCoeffMatrix_zero]
    field_simp [h01.ne']; linear_combination -(c₂ * M * G.regMatrix 0 1) * hdet
  · simp only [Fin.mk_one, twoBotsCoeffMatrix_one]
    field_simp [h01.ne']; linear_combination -(1 - c₂ * M * G.regMatrix 0 0) * hdet

private lemma twoBots_ratio_of_row {G : BotNetwork 2 2} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1)
    (hfp : G.fixedPt M c₁ c₂ = homoFixedPtVec 2 M c₁ c₂)
    (hne : G.strength 1 ≠ homoFixedPtScalar M c₁ c₂) (i : Fin 2)
    (hi0 : 0 < G.botMatrix i 0) (hi1 : 0 < G.botMatrix i 1) :
    (G.strength 0 - homoFixedPtScalar M c₁ c₂) / (G.strength 1 - homoFixedPtScalar M c₁ c₂) =
        -G.botMatrix i 1 / G.botMatrix i 0 ∧
      (G.strength 0 - homoFixedPtScalar M c₁ c₂) /
        (G.strength 1 - homoFixedPtScalar M c₁ c₂) < 0 := by
  have hrow := congrFun ((multiBot_fixedPt_eq_iff hG M c₁ hc₂).mp hfp) i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, BotNetwork.centeredStrength_apply,
    Pi.zero_apply] at hrow
  have heq : (G.strength 0 - homoFixedPtScalar M c₁ c₂) /
      (G.strength 1 - homoFixedPtScalar M c₁ c₂) = -G.botMatrix i 1 / G.botMatrix i 0 := by
    field_simp [sub_ne_zero.mpr hne, hi0.ne']; linarith
  exact ⟨heq, by rw [heq]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hi1) hi0⟩

/-- Exact negative centered-strength ratio when both bots influence node `1` positively. -/
theorem twoBots_ratio_case1 {G : BotNetwork 2 2} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1)
    (hfp : G.fixedPt M c₁ c₂ = homoFixedPtVec 2 M c₁ c₂)
    (hne : G.strength 1 ≠ homoFixedPtScalar M c₁ c₂)
    (h10 : 0 < G.botMatrix 1 0) (h11 : 0 < G.botMatrix 1 1) :
    (G.strength 0 - homoFixedPtScalar M c₁ c₂) / (G.strength 1 - homoFixedPtScalar M c₁ c₂) =
        -G.botMatrix 1 1 / G.botMatrix 1 0 ∧
      (G.strength 0 - homoFixedPtScalar M c₁ c₂) /
        (G.strength 1 - homoFixedPtScalar M c₁ c₂) < 0 :=
  twoBots_ratio_of_row hG M c₁ hc₂ hfp hne 1 h10 h11

/-- Exact negative centered-strength ratio when both bots influence node `0` positively. -/
theorem twoBots_ratio_case2 {G : BotNetwork 2 2} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1)
    (hfp : G.fixedPt M c₁ c₂ = homoFixedPtVec 2 M c₁ c₂)
    (hne : G.strength 1 ≠ homoFixedPtScalar M c₁ c₂)
    (h00 : 0 < G.botMatrix 0 0) (h01 : 0 < G.botMatrix 0 1) :
    (G.strength 0 - homoFixedPtScalar M c₁ c₂) / (G.strength 1 - homoFixedPtScalar M c₁ c₂) =
        -G.botMatrix 0 1 / G.botMatrix 0 0 ∧
      (G.strength 0 - homoFixedPtScalar M c₁ c₂) /
        (G.strength 1 - homoFixedPtScalar M c₁ c₂) < 0 :=
  twoBots_ratio_of_row hG M c₁ hc₂ hfp hne 0 h00 h01

/-- Exact negative centered-strength ratio `-1 / λ` in the strictly positive cancellation case. -/
theorem twoBots_ratio_case3 {G : BotNetwork 2 2} (hG : IsStochasticBotNetwork G)
    (M : ℕ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1)
    (hfp : G.fixedPt M c₁ c₂ = homoFixedPtVec 2 M c₁ c₂)
    (hne : G.strength 1 ≠ homoFixedPtScalar M c₁ c₂)
    (h00 : 0 < G.botMatrix 0 0) (h01 : 0 < G.botMatrix 0 1) (h11 : 0 < G.botMatrix 1 1)
    (hdet : G.botMatrix 0 0 * G.botMatrix 1 1 = G.botMatrix 0 1 * G.botMatrix 1 0) :
    let lam : ℝ := G.botMatrix 0 0 / G.botMatrix 0 1
    lam = G.botMatrix 1 0 / G.botMatrix 1 1 ∧
      (G.strength 0 - homoFixedPtScalar M c₁ c₂) /
        (G.strength 1 - homoFixedPtScalar M c₁ c₂) = -1 / lam ∧
      (G.strength 0 - homoFixedPtScalar M c₁ c₂) /
        (G.strength 1 - homoFixedPtScalar M c₁ c₂) < 0 := by
  intro lam
  obtain ⟨heq, hneg⟩ := twoBots_ratio_case2 hG M c₁ hc₂ hfp hne h00 h01
  exact ⟨(twoBots_coeffMatrix_col_proportional G M c₂ h01 h11 hdet).1,
    heq.trans (by dsimp only [lam]; field_simp [h00.ne', h01.ne']), hneg⟩

end TwoNodesTwoBots

end Papers.arxiv_2608_10491
