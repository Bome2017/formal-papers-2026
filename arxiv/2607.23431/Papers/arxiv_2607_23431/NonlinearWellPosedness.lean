module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.Defs
public import Papers.arxiv_2607_23431.LinearSemigroup
public import Papers.arxiv_2607_23431.LinearEstimates
public import Papers.arxiv_2607_23431.Multilinear
public import Papers.arxiv_2607_23431.KimKwak
public import Papers.arxiv_2607_23431.MildSolutions

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Nonlinear Well-Posedness for the Damped BBM Equation

Local and global remainder estimates and small-data global well-posedness for the damped
Benjamin–Bona–Mahony equation and its generalized power nonlinearity on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$, proved under standard Lean axioms.

## Main declarations

* `prop3_3_estw`, `prop3_5_wt_est`, `prop3_7_wYlT`, `prop3_8_global_w_est`.
* `theorem1_3_well_posedness`, `theorem1_3_well_posedness_HPer`, `theorem1_3_well_posedness_L2`,
  `remark5_6_item1_well_posedness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology
open scoped NNReal

/-! ### Section 1: Local and Global Remainder Estimates -/

section RemainderEstimates

private theorem linearMildSol_yNorm_le_sqrt_data {β γ ℓ T : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ C_v > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Icc 0 T) →
      yNorm 0 T (linearMildSol β γ ℓ ϕ f) ≤
        C_v * Real.sqrt (‖ϕ‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
  obtain ⟨C_lin, hClin_pos, hlin⟩ := lemma3_6_shifted_linear_est (β := β) (γ := γ) (ℓ := ℓ) hγ
  refine ⟨Real.sqrt 2 * C_lin, by positivity, fun ϕ f hf ↦ ?_⟩
  set I : ℝ := ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hv1 := hlin 0 T le_rfl hT.le ϕ f (by rwa [zero_add]); rw [zero_add] at hv1
  have hcs : ‖ϕ‖ + Real.sqrt I ≤ Real.sqrt 2 * Real.sqrt (‖ϕ‖ ^ 2 + I) := by
    refine (pow_le_pow_iff_left₀ (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by linarith [sq_nonneg ‖ϕ‖])]
    linarith [add_sq_le (a := ‖ϕ‖) (b := Real.sqrt I), Real.sq_sqrt hI_nn]
  exact hv1.trans <| (mul_le_mul_of_nonneg_left hcs hClin_pos.le).trans_eq (by ring)

private theorem sq_add_le_of_sq_add_sqrt_le {a I c : ℝ} (hI : 0 ≤ I) (hc : c ≤ 1)
    (h : a ^ 2 + Real.sqrt I ≤ c) : a ^ 2 + I ≤ c := by
  have : Real.sqrt I ≤ 1 := by linarith [sq_nonneg a]
  nlinarith [Real.sq_sqrt hI, Real.sqrt_nonneg I]

/-- Small-data remainder bound on $[0, T]$ for $\ell \ge 0$, $T > 0$, and
$\gamma > \max(0, -\beta / (4\pi^2))$. -/
theorem prop3_3_estw {β γ ℓ T : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ c > 0, c < 1 ∧ ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Icc 0 T) →
      ‖ϕ‖ ^ 2 + Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) ≤ c →
        ∃ w : ℝ → HPerZero ℓ, IsRemainderMildSolOn hℓ β γ 0 T 0 (linearMildSol β γ ℓ ϕ f) w ∧
          (∀ w', IsRemainderMildSolOn hℓ β γ 0 T 0 (linearMildSol β γ ℓ ϕ f) w' →
            ∀ t ∈ Set.Icc 0 T, w' t = w t) ∧
          yNorm 0 T w ≤ Real.sqrt (‖ϕ‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
  obtain ⟨C_v, hCv_pos, hlin⟩ := linearMildSol_yNorm_le_sqrt_data (β := β) (γ := γ) (ℓ := ℓ) hγ hT
  set C_N : ℝ := bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ) β γ
  have hCN_pos : 0 < C_N := bbmDuhamelNonlinConst_pos 2 le_rfl (kimKwakExp_two_le hℓ) hγ
  set B : ℝ := C_N * (C_v + 1) ^ 2
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set c : ℝ := min (1 / 2) (1 / (4 * B ^ 2))
  refine ⟨c, by dsimp only [c]; positivity, (min_le_left _ _).trans_lt (by norm_num),
    fun ϕ f hf hsmall ↦ ?_⟩
  set I : ℝ := ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  set M' : ℝ := Real.sqrt (‖ϕ‖ ^ 2 + I)
  have hM'_nn : 0 ≤ M' := Real.sqrt_nonneg _
  have hM'_le : M' ≤ 1 / (2 * B) := by
    have h2 := (sq_add_le_of_sq_add_sqrt_le hI_nn
      ((min_le_left _ _).trans (by norm_num)) hsmall).trans (min_le_right _ _)
    calc M' ≤ Real.sqrt (1 / (4 * B ^ 2)) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt ((1 / (2 * B)) ^ 2) := by congr 1; field_simp; ring
      _ = 1 / (2 * B) := Real.sqrt_sq (by positivity)
  have hBM' : B * M' ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hM'_le hB_pos.le).trans_eq (by field_simp)
  have hv_le : yNorm 0 T (linearMildSol β γ ℓ ϕ f) ≤ C_v * M' := hlin ϕ f hf
  have hv_c : ContinuousOn (linearMildSol β γ ℓ ϕ f) (Set.Icc 0 (0 + T)) := by
    rw [zero_add]; exact linearMildSol_continuousOn hT.le ϕ hf
  have hself : bbmSemigroupConst β γ * ‖(0 : HPerZero ℓ)‖ +
      C_N * (yNorm 0 T (linearMildSol β γ ℓ ϕ f) + M') ^ 2 ≤ M' := by
    rw [norm_zero, mul_zero, zero_add]
    calc C_N * (yNorm 0 T (linearMildSol β γ ℓ ϕ f) + M') ^ 2
        ≤ C_N * ((C_v + 1) * M') ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (add_nonneg (yNorm_nonneg _ _ _) hM'_nn) (by linarith) 2) hCN_pos.le
      _ = (B * M') * M' := by dsimp only [B]; ring
      _ ≤ M' := by nlinarith
  have hcontr_bd : C_N * (yNorm 0 T (linearMildSol β γ ℓ ϕ f) + M') ≤ 1 / 2 := by
    have hCv1 : C_v + 1 ≤ (C_v + 1) ^ 2 := by nlinarith
    calc C_N * (yNorm 0 T (linearMildSol β γ ℓ ϕ f) + M')
        ≤ C_N * ((C_v + 1) ^ 2 * M') := mul_le_mul_of_nonneg_left (by nlinarith) hCN_pos.le
      _ = B * M' := by dsimp only [B]; ring
      _ ≤ 1 / 2 := hBM'
  obtain ⟨w, hw_sol, hw_uniq, hw_bd, _⟩ :=
    exists_remainderMildSolOn_ball hℓ hγ hT.le hM'_nn 0 hv_c hself hcontr_bd
  exact ⟨w, hw_sol, fun w' hw' t ht ↦ hw_uniq w' hw' t (by rwa [zero_add]), hw_bd⟩

/-- Space-time estimate for the time derivative $w_t$ of the unique small-data remainder mild
solution on $[0, T]$, together with `HasDerivAt` on $(0, T)$. -/
theorem prop3_5_wt_est {β γ ℓ T : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ c > 0, c < 1 ∧ ∃ C > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)),
      ContinuousOn f (Set.Icc 0 T) →
      ‖ϕ‖ ^ 2 + Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) ≤ c →
        ∃ w : ℝ → HPerZero ℓ, IsRemainderMildSolOn hℓ β γ 0 T 0 (linearMildSol β γ ℓ ϕ f) w ∧
          (∀ w', IsRemainderMildSolOn hℓ β γ 0 T 0 (linearMildSol β γ ℓ ϕ f) w' →
            ∀ t ∈ Set.Icc 0 T, w' t = w t) ∧
          yNorm 0 T (remainderMildSolDeriv hℓ β γ (linearMildSol β γ ℓ ϕ f) w) ≤
            C * Real.sqrt (‖ϕ‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) ∧
          ∀ t ∈ Set.Ioo 0 T,
            HasDerivAt w (remainderMildSolDeriv hℓ β γ (linearMildSol β γ ℓ ϕ f) w t) t := by
  obtain ⟨c, hc_pos, hc_lt1, h33⟩ := prop3_3_estw (β := β) (γ := γ) hℓ hγ hT
  obtain ⟨C_v, hCv_pos, hlin⟩ := linearMildSol_yNorm_le_sqrt_data (β := β) (γ := γ) (ℓ := ℓ) hγ hT
  set K₂ : ℝ := kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ)
  have hK₂_pos : 0 < K₂ := kimKwakConst_pos 2 le_rfl (kimKwakExp_two_le hℓ)
  set C : ℝ := (|β| + |γ| + 1) + K₂ * (C_v + 1) ^ 2
  refine ⟨c, hc_pos, hc_lt1, C, by dsimp only [C]; positivity, fun ϕ f hf hsmall ↦ ?_⟩
  obtain ⟨w, hw_sol, hw_uniq, hw_bd⟩ := h33 ϕ f hf hsmall
  set I : ℝ := ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  set M' : ℝ := Real.sqrt (‖ϕ‖ ^ 2 + I)
  have hM'_nn : 0 ≤ M' := Real.sqrt_nonneg _
  have hM'_le1 : M' ≤ 1 :=
    (Real.sqrt_le_sqrt
      ((sq_add_le_of_sq_add_sqrt_le hI_nn hc_lt1.le hsmall).trans hc_lt1.le)).trans_eq
      Real.sqrt_one
  have hv_le : yNorm 0 T (linearMildSol β γ ℓ ϕ f) ≤ C_v * M' := hlin ϕ f hf
  have hv_c : ContinuousOn (linearMildSol β γ ℓ ϕ f) (Set.Icc 0 (0 + T)) := by
    rw [zero_add]; exact linearMildSol_continuousOn hT.le ϕ hf
  have hwt := yNorm_remainderMildSolDeriv_le hℓ β γ hT.le hv_c
    ((isRemainderMildSolOn_iff ..).1 hw_sol).1
  have hsq_le : (yNorm 0 T (linearMildSol β γ ℓ ϕ f) + yNorm 0 T w) ^ 2 ≤ (C_v + 1) ^ 2 * M' := by
    have h1 := pow_le_pow_left₀ (add_nonneg (yNorm_nonneg _ _ _) (yNorm_nonneg _ _ _))
      (by linarith : yNorm 0 T (linearMildSol β γ ℓ ϕ f) + yNorm 0 T w ≤ (C_v + 1) * M') 2
    have hM'2 : M' ^ 2 ≤ M' := by nlinarith
    calc (yNorm 0 T (linearMildSol β γ ℓ ϕ f) + yNorm 0 T w) ^ 2
        ≤ ((C_v + 1) * M') ^ 2 := h1
      _ = (C_v + 1) ^ 2 * M' ^ 2 := mul_pow _ _ 2
      _ ≤ (C_v + 1) ^ 2 * M' := mul_le_mul_of_nonneg_left hM'2 (sq_nonneg _)
  have hwt_bd : yNorm 0 T (remainderMildSolDeriv hℓ β γ (linearMildSol β γ ℓ ϕ f) w) ≤ C * M' := by
    have h1 := mul_le_mul_of_nonneg_left hw_bd (show 0 ≤ |β| + |γ| + 1 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsq_le hK₂_pos.le
    dsimp only [C]; linarith
  exact ⟨w, hw_sol, hw_uniq, hwt_bd, fun t ht ↦ hw_sol.hasDerivAt hv_c (by rwa [zero_add])⟩

/-- Local shifted remainder contraction on $[\tau, \tau + T]$ with constants $K > 1$ and $\eta > 0$
independent of $\tau$. -/
theorem prop3_7_wYlT {β γ ℓ T : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ K > 1, ∃ η > 0, ∀ (τ : ℝ), 0 ≤ τ → ∀ (w₀ : HPerZero ℓ) (v : ℝ → HPerZero ℓ),
      ContinuousOn v (Set.Icc τ (τ + T)) → Real.sqrt (‖w₀‖ ^ 2 + yNorm τ T v ^ 2) ≤ η →
        ∃ w : ℝ → HPerZero ℓ, IsRemainderMildSolOn hℓ β γ τ T w₀ v w ∧
          (∀ w', IsRemainderMildSolOn hℓ β γ τ T w₀ v w' →
            ∀ t ∈ Set.Icc τ (τ + T), w' t = w t) ∧
          yNorm τ T w ≤ K * Real.sqrt (‖w₀‖ ^ 2 + yNorm τ T v ^ 2) ∧
          (0 < Real.sqrt (‖w₀‖ ^ 2 + yNorm τ T v ^ 2) →
            yNorm τ T w < K * Real.sqrt (‖w₀‖ ^ 2 + yNorm τ T v ^ 2)) ∧
          (w₀.IsReal → (∀ t ∈ Set.Icc τ (τ + T), (v t).IsReal) →
            ∀ t ∈ Set.Icc τ (τ + T), (w t).IsReal) := by
  set C_S : ℝ := bbmSemigroupConst β γ
  have hCS_gt : 1 < C_S := bbmSemigroupConst_gt_one hγ
  set C_N : ℝ := bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ) β γ
  have hCN_pos : 0 < C_N := bbmDuhamelNonlinConst_pos 2 le_rfl (kimKwakExp_two_le hℓ) hγ
  set K : ℝ := 3 * C_S
  set η : ℝ := min (C_S / (C_N * (1 + 2 * C_S) ^ 2)) (1 / (2 * C_N * (1 + 2 * C_S)))
  refine ⟨K, by dsimp only [K]; linarith, η, by dsimp only [η]; positivity,
    fun τ _hτ w₀ v hv hsmall ↦ ?_⟩
  set E₀ : ℝ := Real.sqrt (‖w₀‖ ^ 2 + yNorm τ T v ^ 2)
  have hE₀_nn : 0 ≤ E₀ := Real.sqrt_nonneg _
  have hw₀_le : ‖w₀‖ ≤ E₀ := (Real.sqrt_sq (norm_nonneg w₀)).symm.le.trans <|
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hv_le : yNorm τ T v ≤ E₀ := (Real.sqrt_sq (yNorm_nonneg _ _ _)).symm.le.trans <|
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  set R : ℝ := (2 * C_S) * E₀
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hself : C_S * ‖w₀‖ + C_N * (yNorm τ T v + R) ^ 2 ≤ R := by
    have h1 := mul_le_mul_of_nonneg_left hw₀_le (show 0 ≤ C_S by linarith)
    have h2 : C_N * (yNorm τ T v + R) ^ 2 ≤ C_S * E₀ := by
      calc C_N * (yNorm τ T v + R) ^ 2
          ≤ C_N * ((1 + 2 * C_S) * E₀) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (add_nonneg (yNorm_nonneg _ _ _) hR_nn) (by dsimp only [R]; linarith) 2) hCN_pos.le
        _ = (C_N * (1 + 2 * C_S) ^ 2 * E₀) * E₀ := by ring
        _ ≤ (C_N * (1 + 2 * C_S) ^ 2 * (C_S / (C_N * (1 + 2 * C_S) ^ 2))) * E₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hsmall.trans (min_le_left _ _)) (by positivity)) hE₀_nn
        _ = C_S * E₀ := by field_simp
    dsimp only [R]; linarith
  have hcontr_bd : C_N * (yNorm τ T v + R) ≤ 1 / 2 := by
    calc C_N * (yNorm τ T v + R)
        ≤ C_N * ((1 + 2 * C_S) * E₀) :=
          mul_le_mul_of_nonneg_left (by dsimp only [R]; linarith) hCN_pos.le
      _ ≤ C_N * ((1 + 2 * C_S) * (1 / (2 * C_N * (1 + 2 * C_S)))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hsmall.trans (min_le_right _ _)) (by positivity)) hCN_pos.le
      _ = 1 / 2 := by field_simp
  obtain ⟨w, hw_sol, hw_uniq, hw_bd, hw_real⟩ :=
    exists_remainderMildSolOn_ball hℓ hγ hT.le hR_nn w₀ hv hself hcontr_bd
  refine ⟨w, hw_sol, hw_uniq, hw_bd.trans (by dsimp only [R, K]; nlinarith),
    fun hE₀_pos ↦ hw_bd.trans_lt (by dsimp only [R, K]; nlinarith), hw_real⟩

/-- Global remainder well-posedness and quadratic space-time estimate on $[0, \infty)$ for
$\ell \ge 0$, $T > 0$, and $\gamma > \max(0, -\beta / (4\pi^2))$. -/
theorem prop3_8_global_w_est {β γ ℓ T : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ η > 0, ∃ C' > 0, ∀ (v : ℝ → HPerZero ℓ) (M_v : ℝ), 0 ≤ M_v → M_v ≤ η →
      ContinuousOn v (Set.Ici 0) → (∀ t : ℝ, 0 ≤ t → yNorm t T v ≤ M_v) →
        ∃ w : ℝ → HPerZero ℓ, IsRemainderMildSol hℓ β γ v w ∧
          (∀ w', IsRemainderMildSol hℓ β γ v w' → ∀ t : ℝ, 0 ≤ t → w' t = w t) ∧
          (∀ τ : ℝ, 0 ≤ τ →
            yNorm τ T w + yNorm τ T (remainderMildSolDeriv hℓ β γ v w) ≤ C' * M_v ^ 2) ∧
          ((∀ t : ℝ, 0 ≤ t → (v t).IsReal) → ∀ t : ℝ, 0 ≤ t → (w t).IsReal) := by
  obtain ⟨K, hK_gt, η₃₇, hη₃₇_pos, h37⟩ := prop3_7_wYlT (β := β) (γ := γ) hℓ hγ hT
  have hω := bbmDecayRate_pos hγ
  set eT : ℝ := Real.exp (-bbmDecayRate β γ * T)
  have heT_lt1 : eT < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set ξ : ℝ := (1 + eT) / 2
  have h1_sub_ξ : 0 < 1 - ξ := by dsimp only [ξ]; linarith
  have heT_lt_ξ : 0 < ξ - eT := by dsimp only [ξ]; linarith
  set C_S : ℝ := bbmSemigroupConst β γ
  have hCS_pos : 0 < C_S := by linarith [bbmSemigroupConst_gt_one hγ]
  set C_N : ℝ := bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ) β γ
  have hCN_pos : 0 < C_N := bbmDuhamelNonlinConst_pos 2 le_rfl (kimKwakExp_two_le hℓ) hγ
  set A₂ : ℝ := 2 * C_N * (1 + K ^ 2)
  set C₀ : ℝ := A₂ / (1 - ξ)
  have hC₀_pos : 0 < C₀ := div_pos (by dsimp only [A₂]; positivity) h1_sub_ξ
  set C_grid : ℝ := C_S * C₀ + 2 * C_N * (1 + 2 * K ^ 2)
  have hCgrid_pos : 0 < C_grid := by dsimp only [C_grid]; positivity
  set K₂ : ℝ := kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ)
  have hK₂_pos : 0 < K₂ := kimKwakConst_pos 2 le_rfl (kimKwakExp_two_le hℓ)
  set C' : ℝ := 3 * C_grid * (1 + (|β| + |γ| + 1)) + 4 * K₂
  set η : ℝ := min (min 1 (min (η₃₇ / 2) (1 / C₀)))
    (min (1 / (3 * C_grid)) ((ξ - eT) / (2 * C_N * K ^ 2 * C₀)))
  refine ⟨η, by dsimp only [η]; positivity, C', by dsimp only [C']; positivity,
    fun v M_v hMv_nn hMv_le hv hv_bd ↦ ?_⟩
  have hMv_le1 : M_v ≤ 1 := (hMv_le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hMv_η₃₇ : 2 * M_v ≤ η₃₇ := by
    linarith [((hMv_le.trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)]
  have hC₀Mv : C₀ * M_v ≤ 1 :=
    (mul_le_mul_of_nonneg_left (((hMv_le.trans (min_le_left _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)) hC₀_pos.le).trans_eq (mul_one_div_cancel hC₀_pos.ne')
  have h3CgMv : 3 * C_grid * M_v ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((hMv_le.trans (min_le_right _ _)).trans (min_le_left _ _))
      (by positivity)).trans_eq (mul_one_div_cancel (by positivity))
  have hquad_contr : 2 * C_N * K ^ 2 * (C₀ * M_v ^ 2) ≤ ξ - eT := by
    have h1 := mul_le_mul_of_nonneg_left (by nlinarith : M_v ^ 2 ≤ M_v)
      (show 0 ≤ 2 * C_N * K ^ 2 * C₀ by positivity)
    have h2 : (2 * C_N * K ^ 2 * C₀) * M_v ≤ ξ - eT :=
      (mul_le_mul_of_nonneg_left
        ((hMv_le.trans (min_le_right _ _)).trans (min_le_right _ _))
        (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    calc 2 * C_N * K ^ 2 * (C₀ * M_v ^ 2)
        = (2 * C_N * K ^ 2 * C₀) * M_v ^ 2 := by ring
      _ ≤ (2 * C_N * K ^ 2 * C₀) * M_v := h1
      _ ≤ ξ - eT := h2
  have hξ_eq : ξ * C₀ + A₂ = C₀ := by dsimp only [C₀]; field_simp; ring
  have hG_cont : ∀ {a b : ℝ} {w : ℝ → HPerZero ℓ}, 0 ≤ a → ContinuousOn w (Set.Icc a b) →
      ContinuousOn (fun s ↦ -bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w s))
        (Set.Icc a b) := fun {a b w} ha hw ↦ by
    have hv_ab : ContinuousOn v (Set.Icc a b) := hv.mono fun _ hs ↦ ha.trans hs.1
    exact (continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (hv_ab.add hw)).neg
  obtain ⟨w, hw_c, hw_eq, hw_y_all, hw_real⟩ := stitch_grid_duhamel (β := β) (γ := γ) (ℓ := ℓ)
    (B := C_grid * M_v ^ 2) hT (by positivity) (fun w₀ ↦ ‖w₀‖ ≤ C₀ * M_v ^ 2)
    (∀ t : ℝ, 0 ≤ t → (v t).IsReal) 0 (by rw [norm_zero]; positivity)
    (fun s z ↦ -bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + z)) hG_cont fun k w₀ hw₀ ↦ by
      have hkT : 0 ≤ (k : ℝ) * T := by positivity
      have hgrid_end : (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
      have hw₀_le_Mv : ‖w₀‖ ≤ M_v :=
        hw₀.trans <| (show C₀ * M_v ^ 2 = (C₀ * M_v) * M_v by ring).le.trans <|
          (mul_le_mul_of_nonneg_right hC₀Mv hMv_nn).trans_eq (one_mul M_v)
      have hv_k := hv_bd ((k : ℝ) * T) hkT
      have hE₀_le : Real.sqrt (‖w₀‖ ^ 2 + yNorm ((k : ℝ) * T) T v ^ 2) ≤ η₃₇ := by
        have ha := pow_le_pow_left₀ (norm_nonneg _) hw₀_le_Mv 2
        have hb := pow_le_pow_left₀ (yNorm_nonneg _ _ _) hv_k 2
        exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg M_v] :
          ‖w₀‖ ^ 2 + yNorm ((k : ℝ) * T) T v ^ 2 ≤ (2 * M_v) ^ 2)).trans <|
          (Real.sqrt_sq (by positivity)).le.trans hMv_η₃₇
      have hv_kc : ContinuousOn v (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
        hv.mono fun _ hs ↦ hkT.trans hs.1
      obtain ⟨w_loc, hsol, _, hy_bd, _, hreal_loc⟩ := h37 ((k : ℝ) * T) hkT w₀ v hv_kc hE₀_le
      have ⟨hsol_c, hsol_eq⟩ := (isRemainderMildSolOn_iff ..).1 hsol
      have hvw_c : ContinuousOn (fun s ↦ v s + w_loc s)
          (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) := hv_kc.add hsol_c
      have hsq_y : yNorm ((k : ℝ) * T) T w_loc ^ 2 ≤ K ^ 2 * (‖w₀‖ ^ 2 + M_v ^ 2) := by
        have h1 := pow_le_pow_left₀ (yNorm_nonneg _ _ _) hy_bd 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (yNorm_nonneg _ _ _) hv_k 2)) (sq_nonneg K))
      have hN_y : yNorm ((k : ℝ) * T) T (duhamelInt β γ ℓ ((k : ℝ) * T)
          (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w_loc s))) ≤
          2 * C_N * K ^ 2 * ‖w₀‖ ^ 2 + A₂ * M_v ^ 2 := by
        have h1 := yNorm_duhamelInt_bbmNonlin_le le_rfl (kimKwakExp_two_le hℓ) hγ hT.le hvw_c
        have ha := pow_le_pow_left₀ (yNorm_nonneg _ _ _) (yNorm_add_le hv_kc hsol_c) 2
        have h2ab := add_sq_le (a := yNorm ((k : ℝ) * T) T v) (b := yNorm ((k : ℝ) * T) T w_loc)
        have hvs := pow_le_pow_left₀ (yNorm_nonneg _ _ _) hv_k 2
        calc _ ≤ C_N * (2 * (M_v ^ 2 + K ^ 2 * (‖w₀‖ ^ 2 + M_v ^ 2))) :=
              h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCN_pos.le)
          _ = 2 * C_N * K ^ 2 * ‖w₀‖ ^ 2 + A₂ * M_v ^ 2 := by dsimp only [A₂]; ring
      have hc2 := duhamelInt_continuousOn (β := β) (γ := γ) hT.le
        (continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) hvw_c)
      have hy_grid : yNorm ((k : ℝ) * T) T w_loc ≤ C_grid * M_v ^ 2 := by
        rw [yNorm_congr hsol_eq]
        have htri := (yNorm_sub_le (continuousOn_semigroup_sub w₀) hc2).trans
          (add_le_add (yNorm_semigroup_le hγ ((k : ℝ) * T) hT.le w₀) hN_y)
        have h1 := mul_le_mul_of_nonneg_left hw₀ hCS_pos.le
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw₀_le_Mv 2)
          (show 0 ≤ 2 * C_N * K ^ 2 by positivity)
        dsimp only [C_grid, A₂] at *; linarith
      have hend : ‖w_loc (((k + 1 : ℕ) : ℝ) * T)‖ ≤ C₀ * M_v ^ 2 := by
        have hmem : ((k + 1 : ℕ) : ℝ) * T ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T) := by
          rw [hgrid_end]; exact ⟨by linarith, le_rfl⟩
        rw [hsol_eq _ hmem, show ((k + 1 : ℕ) : ℝ) * T - (k : ℝ) * T = T by linarith]
        have h1 := norm_bbmSemigroupOp_apply_le β γ ℓ hT.le w₀
        have h2 := (norm_le_yNorm hc2 hmem).trans hN_y
        have h3 : 2 * C_N * K ^ 2 * ‖w₀‖ ^ 2 ≤ (ξ - eT) * ‖w₀‖ :=
          (show 2 * C_N * K ^ 2 * ‖w₀‖ ^ 2 = (2 * C_N * K ^ 2 * ‖w₀‖) * ‖w₀‖ by ring).le.trans <|
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hw₀ (by positivity)).trans hquad_contr) (norm_nonneg _)
        have h5 := mul_le_mul_of_nonneg_left hw₀ (show 0 ≤ ξ by dsimp only [ξ, eT]; positivity)
        have h6 : ξ * (C₀ * M_v ^ 2) + A₂ * M_v ^ 2 = C₀ * M_v ^ 2 := by
          calc _ = (ξ * C₀ + A₂) * M_v ^ 2 := by ring
            _ = C₀ * M_v ^ 2 := by rw [hξ_eq]
        exact (norm_sub_le _ _).trans (by linarith)
      exact ⟨w_loc, hsol_c, fun t ht ↦ by rw [duhamelInt_neg, ← sub_eq_add_neg]; exact hsol_eq t ht,
        hy_grid, hend, fun hw₀_r hv_r t ht ↦
          hreal_loc hw₀_r (fun s hs ↦ hv_r s (hkT.trans hs.1)) t (by rwa [hgrid_end])⟩
  have hw_sol : IsRemainderMildSol hℓ β γ v w := (isRemainderMildSol_iff ..).2 ⟨hw_c, fun t ht ↦ by
    simpa only [map_zero, zero_add, duhamelInt_neg] using hw_eq t ht⟩
  refine ⟨w, hw_sol, fun w' hw' ↦ isRemainderMildSol_unique hv hw' hw_sol, fun τ hτ ↦ ?_,
    fun hv_r ↦ hw_real HPerZero.isReal_zero hv_r⟩
  have hwy := hw_y_all τ hτ; have hvy := hv_bd τ hτ
  have hwt := yNorm_remainderMildSolDeriv_le hℓ β γ hT.le (hv.mono fun _ hs ↦ hτ.trans hs.1)
    (hw_c.mono fun _ hs ↦ hτ.trans hs.1)
  have hwy_le_Mv : yNorm τ T w ≤ M_v := hwy.trans (by nlinarith)
  have hsq_le : (yNorm τ T v + yNorm τ T w) ^ 2 ≤ 4 * M_v ^ 2 :=
    (pow_le_pow_left₀ (add_nonneg (yNorm_nonneg _ _ _) (yNorm_nonneg _ _ _))
      (by linarith : yNorm τ T v + yNorm τ T w ≤ 2 * M_v) 2).trans_eq (by ring)
  have h1 := mul_le_mul_of_nonneg_left hwy (show 0 ≤ |β| + |γ| + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsq_le hK₂_pos.le
  dsimp only [C']; linarith

end RemainderEstimates

/-! ### Section 2: Global Well-Posedness -/

section GlobalWellPosedness

private theorem yNorm_mono_Icc_zero {E : Type*} [NormedAddCommGroup E] {τ T : ℝ}
    (hτ : 0 ≤ τ) {u : ℝ → E} (hu : ContinuousOn u (Set.Icc 0 (τ + T))) :
    yNorm τ T u ≤ yNorm 0 (τ + T) u := by
  have hsub : Set.Icc τ (τ + T) ⊆ Set.Icc 0 (0 + (τ + T)) := by
    rw [zero_add]; exact Set.Icc_subset_Icc hτ le_rfl
  rw [yNorm_def, yNorm_def, l2NormIcc_def, l2NormIcc_def]
  exact add_le_add (supNormIcc_le (supNormIcc_nonneg _ _ _) fun s hs ↦
      norm_le_supNormIcc (by rwa [zero_add]) (hsub hs)) <|
    Real.sqrt_le_sqrt <| setIntegral_mono_set
      (by rw [zero_add]; exact (hu.norm.pow 2).integrableOn_Icc)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hsub)

/-- Global small-data well-posedness for the damped BBM equation for all $\ell \ge 0$,
$\gamma > \max(0, -\beta / (4\pi^2))$, and $T > 0$. -/
theorem theorem1_3_well_posedness {β γ ℓ T : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ δ > 0, ∃ C > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (M_f : ℝ),
      0 ≤ M_f → ContinuousOn f (Set.Ici 0) → (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) → ‖ϕ‖ + M_f ≤ δ →
        ∃ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f u ∧
          (∀ u', IsBBMMildSol hℓ β γ ϕ f u' → ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
          (∀ τ : ℝ, 0 ≤ τ → yNorm τ T u ≤ C * (‖ϕ‖ + M_f)) ∧
          (ϕ.IsReal → (∀ t : ℝ, 0 ≤ t → (f t).IsReal) → ∀ t : ℝ, 0 ≤ t → (u t).IsReal) := by
  obtain ⟨C_lin, hClin_pos, hlin⟩ := remark3_4_linfty (β := β) (γ := γ) (ℓ := ℓ) hγ hT.le
  obtain ⟨η, hη_pos, C', hC'_pos, h38⟩ := prop3_8_global_w_est (β := β) (γ := γ) hℓ hγ hT
  set δ : ℝ := min (η / C_lin) (1 / C_lin)
  set C : ℝ := C_lin * (1 + C')
  refine ⟨δ, by dsimp only [δ]; positivity, C, by dsimp only [C]; positivity,
    fun ϕ f M_f hMf_nn hf hf_bd hsmall ↦ ?_⟩
  let v := linearMildSol β γ ℓ ϕ f
  set M_v : ℝ := C_lin * (‖ϕ‖ + M_f)
  have hMv_nn : 0 ≤ M_v := mul_nonneg hClin_pos.le (add_nonneg (norm_nonneg _) hMf_nn)
  have hMv_le_η : M_v ≤ η := (mul_le_mul_of_nonneg_left (hsmall.trans (min_le_left _ _))
    hClin_pos.le).trans_eq (mul_div_cancel₀ _ hClin_pos.ne')
  have hMv_le1 : M_v ≤ 1 := (mul_le_mul_of_nonneg_left (hsmall.trans (min_le_right _ _))
    hClin_pos.le).trans_eq (mul_one_div_cancel hClin_pos.ne')
  have hv_c : ContinuousOn v (Set.Ici 0) := linearMildSol_continuousOn_Ici ϕ hf
  have hv_bd : ∀ t : ℝ, 0 ≤ t → yNorm t T v ≤ M_v := fun t ht ↦
    hlin t ht ϕ f M_f hMf_nn (hf.mono fun _ hs ↦ hs.1) (fun s hs ↦ hf_bd s hs.1)
  obtain ⟨w, hw_sol, _, hw_bd, hw_real⟩ := h38 v M_v hMv_nn hMv_le_η hv_c hv_bd
  have hu_sol := (isBBMMildSol_iff_remainder hℓ ϕ hf w).2 hw_sol
  refine ⟨fun t ↦ v t + w t, hu_sol, fun u' hu' ↦ isGenBBMMildSol_unique hf hu' hu_sol,
    fun τ hτ ↦ ?_, fun hϕ_r hf_r t ht ↦ ?_⟩
  · have hwy : yNorm τ T w ≤ C' * M_v ^ 2 :=
      (le_add_of_nonneg_right (yNorm_nonneg _ _ _)).trans (hw_bd τ hτ)
    calc yNorm τ T (fun t ↦ v t + w t)
        ≤ yNorm τ T v + yNorm τ T w :=
          yNorm_add_le (hv_c.mono fun _ hs ↦ hτ.trans hs.1)
            (((isRemainderMildSol_iff ..).1 hw_sol).1.mono fun _ hs ↦ hτ.trans hs.1)
      _ ≤ M_v + C' * M_v := (add_le_add (hv_bd τ hτ) hwy).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith) hC'_pos.le))
      _ = C * (‖ϕ‖ + M_f) := by dsimp only [C, M_v]; ring
  · have hv_r : ∀ s : ℝ, 0 ≤ s → (v s).IsReal := fun s hs ↦
      linearMildSol_isReal hs hϕ_r (hf.mono fun _ hr ↦ hr.1) (fun r hr ↦ hf_r r hr.1)
    exact (hv_r t ht).add (hw_real hv_r t ht)

/-- Global small-data well-posedness stated directly with $H^\ell_{\mathrm{per},0}$-valued forcing
$f$, yielding the sharpened $H^{\ell-2}$ forcing norm bound on $Y^\ell_{\tau,T}$. -/
theorem theorem1_3_well_posedness_HPer {β γ ℓ T : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ δ > 0, ∃ C > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero ℓ) (M_f M_f2 : ℝ),
      0 ≤ M_f → 0 ≤ M_f2 → ContinuousOn f (Set.Ici 0) → (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) →
      (∀ t : ℝ, 0 ≤ t → ‖HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ) (f t)‖ ≤ M_f2) →
      ‖ϕ‖ + M_f ≤ δ → ∃ u : ℝ → HPerZero ℓ,
        IsBBMMildSol hℓ β γ ϕ (fun t ↦ HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ) (f t)) u ∧
        (∀ u', IsBBMMildSol hℓ β γ ϕ
            (fun t ↦ HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ) (f t)) u' →
          ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
        (∀ τ : ℝ, 0 ≤ τ → yNorm τ T u ≤ C * (‖ϕ‖ + M_f2)) ∧
        (ϕ.IsReal → (∀ t : ℝ, 0 ≤ t → (f t).IsReal) → ∀ t : ℝ, 0 ≤ t → (u t).IsReal) := by
  obtain ⟨δ, hδ_pos, C, hC_pos, h13⟩ := theorem1_3_well_posedness (β := β) (γ := γ) hℓ hγ hT
  refine ⟨δ, hδ_pos, C, hC_pos, fun ϕ f M_f M_f2 hMf_nn hMf2_nn hf hf_bd hf2_bd hsmall ↦ ?_⟩
  obtain ⟨u, hu_sol, hu_uniq, hu_bd, hu_real⟩ :=
    h13 ϕ (fun t ↦ HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ) (f t))
      (min M_f M_f2) (le_min hMf_nn hMf2_nn)
      ((HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ)).continuous.comp_continuousOn hf)
      (fun t ht ↦ le_min ((HPerZero.norm_inclusion_le _ (f t)).trans (hf_bd t ht)) (hf2_bd t ht))
      (by linarith [min_le_left M_f M_f2])
  exact ⟨u, hu_sol, hu_uniq, fun τ hτ ↦
    (hu_bd τ hτ).trans (mul_le_mul_of_nonneg_left (by linarith [min_le_right M_f M_f2]) hC_pos.le),
    fun hϕ_r hf_r ↦ hu_real hϕ_r (fun t ht ↦ HPerZero.inclusion_isReal _ (hf_r t ht))⟩

/-- Global small-data well-posedness for $L^2$-in-time forcing $f \in L^2([0, \infty); H^{\ell-2})$,
with both $\delta > 0$ and $C > 0$ independent of $\tau \ge 0$ and $T \ge 0$. -/
theorem theorem1_3_well_posedness_L2 {β γ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    ∃ δ > 0, ∃ C > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (M_f : ℝ),
      0 ≤ M_f → ContinuousOn f (Set.Ici 0) →
      (∀ T : ℝ, 0 ≤ T → Real.sqrt (∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2) ≤ M_f) → ‖ϕ‖ + M_f ≤ δ →
        ∃ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f u ∧
          (∀ u', IsBBMMildSol hℓ β γ ϕ f u' → ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
          (∀ τ T : ℝ, 0 ≤ τ → 0 ≤ T → yNorm τ T u ≤ C * (‖ϕ‖ + M_f)) ∧
          (ϕ.IsReal → (∀ t : ℝ, 0 ≤ t → (f t).IsReal) → ∀ t : ℝ, 0 ≤ t → (u t).IsReal) := by
  obtain ⟨K, hK_gt, η, hη_pos, hloc⟩ :=
    exists_genBBMMildSolOn_of_small 2 le_rfl (kimKwakExp_two_le hℓ) hγ
  refine ⟨η, hη_pos, K, by linarith, fun ϕ f M_f _hMf_nn hf hf_l2 hsmall ↦ ?_⟩
  have hsol_L (L : ℝ) (hL : 0 ≤ L) :
      ∃ uL : ℝ → HPerZero ℓ, IsBBMMildSolOn hℓ β γ 0 L ϕ f uL ∧
        (∀ u', IsBBMMildSolOn hℓ β γ 0 L ϕ f u' → ∀ t ∈ Set.Icc 0 L, u' t = uL t) ∧
        yNorm 0 L uL ≤ K * (‖ϕ‖ + M_f) ∧
        (ϕ.IsReal → (∀ t ∈ Set.Icc 0 L, (f t).IsReal) → ∀ t ∈ Set.Icc 0 L, (uL t).IsReal) := by
    have hl2_le : l2NormIcc 0 L f ≤ M_f := by
      rw [l2NormIcc_eq_intervalIntegral hL, zero_add]; exact hf_l2 L hL
    obtain ⟨uL, h1, h2, h3, h4⟩ := hloc 0 L hL ϕ f (hf.mono fun _ hs ↦ hs.1) (by linarith)
    exact ⟨uL, h1, fun u' hu' t ht ↦ h2 u' hu' t (by rwa [zero_add]),
      h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)),
      fun hϕ_r hf_r t ht ↦ h4 hϕ_r (fun s hs ↦ hf_r s (by rwa [zero_add] at hs)) t
        (by rwa [zero_add])⟩
  let uL (L : ℝ) (hL : 0 ≤ L) : ℝ → HPerZero ℓ := (hsol_L L hL).choose
  have huL_sol (L : ℝ) (hL : 0 ≤ L) : IsBBMMildSolOn hℓ β γ 0 L ϕ f (uL L hL) :=
    (hsol_L L hL).choose_spec.1
  have huL_uniq (L : ℝ) (hL : 0 ≤ L) :
      ∀ u', IsBBMMildSolOn hℓ β γ 0 L ϕ f u' → ∀ t ∈ Set.Icc 0 L, u' t = uL L hL t :=
    (hsol_L L hL).choose_spec.2.1
  have hcompat {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₁₂ : L₁ ≤ L₂) :
      ∀ t ∈ Set.Icc 0 L₁, uL L₂ (hL₁.trans hL₁₂) t = uL L₁ hL₁ t := by
    have ⟨hs_c, hs_eq⟩ := (isGenBBMMildSolOn_iff ..).1 (huL_sol L₂ (hL₁.trans hL₁₂))
    exact huL_uniq L₁ hL₁ _ <| (isGenBBMMildSolOn_iff ..).2
      ⟨hs_c.mono (Set.Icc_subset_Icc_right (by linarith)),
        fun t ht ↦ hs_eq t ⟨ht.1, by linarith [ht.2]⟩⟩
  let u : ℝ → HPerZero ℓ := fun t ↦ uL (max 0 t + 1) (by positivity) t
  have hu_eq (L : ℝ) (hL : 0 ≤ L) : ∀ t ∈ Set.Icc 0 L, u t = uL L hL t := fun t ht ↦
    (hcompat (L₂ := max L (max 0 t + 1)) (by positivity : 0 ≤ max 0 t + 1)
      (le_max_right L _) t ⟨ht.1, by linarith [le_max_right (0 : ℝ) t]⟩).symm.trans
      (hcompat (L₂ := max L (max 0 t + 1)) hL (le_max_left L _) t ht)
  have hu_c : ContinuousOn u (Set.Ici 0) := continuousOn_Ici_of_Icc_cover fun t ht ↦
    ⟨t + 1, by linarith,
      (((isGenBBMMildSolOn_iff ..).1 (huL_sol (t + 1) (by linarith))).1.mono
        (by rw [zero_add])).congr fun s hs ↦ hu_eq (t + 1) (by linarith) s hs⟩
  have hu_sol : IsBBMMildSol hℓ β γ ϕ f u := (isGenBBMMildSol_iff ..).2 ⟨hu_c, fun t ht ↦ by
    have h := ((isGenBBMMildSolOn_iff ..).1 (huL_sol t ht)).2 t ⟨ht, by linarith⟩
    rw [sub_zero, ← hu_eq t ht t ⟨ht, le_rfl⟩] at h
    exact h.trans (by congr 1; exact duhamelInt_congr ht fun s hs ↦ by rw [hu_eq t ht s hs])⟩
  refine ⟨u, hu_sol, fun u' hu' ↦ isGenBBMMildSol_unique hf hu' hu_sol, fun τ T hτ hT ↦ ?_,
    fun hϕ_r hf_r t ht ↦ by
      rw [hu_eq t ht t ⟨ht, le_rfl⟩]
      exact (hsol_L t ht).choose_spec.2.2.2 hϕ_r (fun s hs ↦ hf_r s hs.1) t ⟨ht, le_rfl⟩⟩
  exact (yNorm_mono_Icc_zero hτ (hu_c.mono fun _ hs ↦ hs.1)).trans <|
    (yNorm_congr fun s hs ↦ hu_eq (τ + T) (by linarith) s (by rwa [zero_add] at hs)).le.trans
      (hsol_L (τ + T) (by linarith)).choose_spec.2.2.1

/-- Global small-data well-posedness for the generalized damped BBM equation for every integer
$p \ge 2$, every regularity $\ell \ge (p - 2)/(2p)$, $\gamma > \max(0, -\beta / (4\pi^2))$, and
$T > 0$. -/
theorem remark5_6_item1_well_posedness (p : ℕ) (hp : 2 ≤ p) {β γ ℓ T : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ δ > 0, ∃ C > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (M_f : ℝ),
      0 ≤ M_f → ContinuousOn f (Set.Ici 0) → (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) → ‖ϕ‖ + M_f ≤ δ →
        ∃ u : ℝ → HPerZero ℓ, IsGenBBMMildSol p hp hℓ β γ ϕ f u ∧
          (∀ u', IsGenBBMMildSol p hp hℓ β γ ϕ f u' → ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
          (∀ τ : ℝ, 0 ≤ τ → yNorm τ T u ≤ C * (‖ϕ‖ + M_f)) ∧
          (ϕ.IsReal → (∀ t : ℝ, 0 ≤ t → (f t).IsReal) → ∀ t : ℝ, 0 ≤ t → (u t).IsReal) := by
  obtain ⟨K, hK_gt, η_loc, hη_loc_pos, hloc⟩ := exists_genBBMMildSolOn_of_small p hp hℓ hγ
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  set eT : ℝ := Real.exp (-ω * T)
  have h1_sub_eT : 0 < 1 - eT := by linarith [Real.exp_lt_one_iff.2 (by nlinarith : -ω * T < 0)]
  set C_N : ℝ := bbmDuhamelNonlinConst p hp hℓ β γ
  have hCN_pos : 0 < C_N := bbmDuhamelNonlinConst_pos p hp hℓ hγ
  set C_B : ℝ := max 1 ((1 / ω + 1) / (1 - eT))
  have hCB_ge1 : 1 ≤ C_B := le_max_left _ _
  set A : ℝ := K * (C_B + Real.sqrt T)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set δ : ℝ := min (min (η_loc / (C_B + Real.sqrt T)) (1 / A)) (1 / (C_N * A ^ 2))
  refine ⟨δ, by dsimp only [δ]; positivity, 3 * A, by positivity,
    fun ϕ f M_f hMf_nn hf hf_bd hsmall ↦ ?_⟩
  set D : ℝ := ‖ϕ‖ + M_f
  have hD_nn : 0 ≤ D := add_nonneg (norm_nonneg _) hMf_nn
  have hAD_le1 : A * D ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((hsmall.trans (min_le_left _ _)).trans (min_le_right _ _))
      hA_pos.le).trans_eq (mul_one_div_cancel hA_pos.ne')
  have hCNAD : C_N * A ^ 2 * D ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hsmall.trans (min_le_right _ _)) (by positivity)).trans_eq
      (mul_one_div_cancel (by positivity))
  have hCB_step : eT * C_B + (1 / ω + 1) ≤ C_B := by
    linarith [(div_le_iff₀ h1_sub_eT).1 (le_max_right 1 ((1 / ω + 1) / (1 - eT)))]
  have hϕ_bd : ‖ϕ‖ ≤ C_B * D :=
    (show ‖ϕ‖ ≤ 1 * D by dsimp only [D]; linarith).trans (mul_le_mul_of_nonneg_right hCB_ge1 hD_nn)
  have hG_cont : ∀ {a b : ℝ} {u : ℝ → HPerZero ℓ}, 0 ≤ a → ContinuousOn u (Set.Icc a b) →
      ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u s))
        (Set.Icc a b) := fun {a b u} ha hu ↦ by
    have hf_ab : ContinuousOn f (Set.Icc a b) := hf.mono fun _ hs ↦ ha.trans hs.1
    exact (continuousOn_invHelmholtzSubTwo hf_ab).sub (continuousOn_bbmNonlin p hp hℓ hu)
  obtain ⟨u, hu_c, hu_eq, hu_bd, hu_real⟩ := stitch_grid_duhamel (β := β) (γ := γ) (ℓ := ℓ)
    (B := A * D) hT (by positivity) (fun u₀ ↦ ‖u₀‖ ≤ C_B * D)
    (∀ t : ℝ, 0 ≤ t → (f t).IsReal) ϕ hϕ_bd
    (fun s z ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ z) hG_cont fun k u₀ hu₀ ↦ by
      have hkT : 0 ≤ (k : ℝ) * T := by positivity
      have hgrid_end : (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
      have hf_k : ContinuousOn f (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
        hf.mono fun _ hs ↦ hkT.trans hs.1
      have hl2_f : l2NormIcc ((k : ℝ) * T) T f ≤ Real.sqrt T * M_f :=
        (l2NormIcc_le_sqrt_mul_supNormIcc hf_k).trans <|
          mul_le_mul_of_nonneg_left (supNormIcc_le hMf_nn fun s hs ↦ hf_bd s (hkT.trans hs.1))
            (Real.sqrt_nonneg T)
      have hMf_D : M_f ≤ D := by dsimp only [D]; linarith [norm_nonneg ϕ]
      have hE_le : ‖u₀‖ + l2NormIcc ((k : ℝ) * T) T f ≤ (C_B + Real.sqrt T) * D := by
        linarith [mul_le_mul_of_nonneg_left hMf_D (Real.sqrt_nonneg T)]
      have hE_η : ‖u₀‖ + l2NormIcc ((k : ℝ) * T) T f ≤ η_loc :=
        hE_le.trans <| (mul_le_mul_of_nonneg_left
          ((hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)) (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
      obtain ⟨u_loc, hsol, _, hy_bd, hreal_loc⟩ := hloc ((k : ℝ) * T) T hT.le u₀ f hf_k hE_η
      have ⟨hsol_c, hsol_eq⟩ := (isGenBBMMildSolOn_iff ..).1 hsol
      have hy_AD : yNorm ((k : ℝ) * T) T u_loc ≤ A * D :=
        hy_bd.trans <| (mul_le_mul_of_nonneg_left hE_le (by linarith)).trans_eq
          (by dsimp only [A]; ring)
      have hend : ‖u_loc (((k + 1 : ℕ) : ℝ) * T)‖ ≤ C_B * D := by
        have hmem : ((k + 1 : ℕ) : ℝ) * T ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T) := by
          rw [hgrid_end]; exact ⟨by linarith, le_rfl⟩
        have hIf_k : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s))
            (Set.Icc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)) :=
          continuousOn_invHelmholtzSubTwo (by rw [← hgrid_end]; exact hf_k)
        have hN_k : ContinuousOn (fun s ↦ bbmNonlin p hp hℓ (u_loc s))
            (Set.Icc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)) :=
          continuousOn_bbmNonlin p hp hℓ (by rw [← hgrid_end]; exact hsol_c)
        rw [hsol_eq _ hmem, show ((k + 1 : ℕ) : ℝ) * T - (k : ℝ) * T = T by linarith,
          duhamelInt_sub (by linarith) hIf_k hN_k]
        set t1 := bbmSemigroupOp β γ ℓ T u₀
        set t2 := duhamelInt β γ ℓ ((k : ℝ) * T) (fun s ↦ invHelmholtzSubTwo ℓ (f s))
          (((k + 1 : ℕ) : ℝ) * T)
        set t3 := duhamelInt β γ ℓ ((k : ℝ) * T) (fun s ↦ bbmNonlin p hp hℓ (u_loc s))
          (((k + 1 : ℕ) : ℝ) * T)
        have h1 : ‖t1‖ ≤ eT * (C_B * D) :=
          (norm_bbmSemigroupOp_apply_le β γ ℓ hT.le u₀).trans
            (mul_le_mul_of_nonneg_left hu₀ (Real.exp_pos _).le)
        have h2 : ‖t2‖ ≤ (1 / ω) * M_f :=
          norm_duhamelInt_le_of_bound hγ (by linarith) hMf_nn hIf_k
            fun s hs ↦ by rw [norm_invHelmholtzSubTwo]; exact hf_bd s (hkT.trans hs.1)
        have h3 : ‖t3‖ ≤ D := by
          have hN1 := (norm_le_yNorm (duhamelInt_continuousOn (β := β) (γ := γ) hT.le
            (continuousOn_bbmNonlin p hp hℓ hsol_c)) hmem).trans
            (yNorm_duhamelInt_bbmNonlin_le hp hℓ hγ hT.le hsol_c)
          have hpow := pow_le_pow_of_le_one (mul_nonneg hA_pos.le hD_nn) hAD_le1 hp
          calc ‖t3‖ ≤ C_N * (A * D) ^ 2 := hN1.trans <| (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (yNorm_nonneg _ _ _) hy_AD p) hCN_pos.le).trans
                (mul_le_mul_of_nonneg_left hpow hCN_pos.le)
            _ = (C_N * A ^ 2 * D) * D := by ring
            _ ≤ D := (mul_le_mul_of_nonneg_right hCNAD hD_nn).trans_eq (one_mul D)
        have htri : ‖t1 + (t2 - t3)‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ :=
          (norm_add_le t1 (t2 - t3)).trans (by linarith [norm_sub_le t2 t3])
        have hMf_le := mul_le_mul_of_nonneg_left hMf_D (show 0 ≤ 1 / ω by positivity)
        calc ‖t1 + (t2 - t3)‖ ≤ (eT * C_B + (1 / ω + 1)) * D := by nlinarith
          _ ≤ C_B * D := mul_le_mul_of_nonneg_right hCB_step hD_nn
      exact ⟨u_loc, hsol_c, hsol_eq, hy_AD, hend, fun hu₀_r hf_r t ht ↦
        hreal_loc hu₀_r (fun s hs ↦ hf_r s (hkT.trans hs.1)) t (by rwa [hgrid_end])⟩
  have hu_sol : IsGenBBMMildSol p hp hℓ β γ ϕ f u := (isGenBBMMildSol_iff ..).2 ⟨hu_c, hu_eq⟩
  exact ⟨u, hu_sol, fun u' hu' ↦ isGenBBMMildSol_unique hf hu' hu_sol,
    fun τ hτ ↦ by simpa only [mul_assoc] using hu_bd τ hτ, hu_real⟩

end GlobalWellPosedness

end Papers.arxiv_2607_23431
