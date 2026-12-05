module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.DalembertInversion

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Sobolev Well-Posedness and Uniform Exponential Stability (Lemma 2)

Complete constructive formalization under standard Lean axioms of the $H^1(0, D) \times L^2(0, D)$
global well-posedness, uniqueness, and uniform exponential stability statement of Lemma 2
(`\label{Lema:2}`, `\eqref{eq:34}`–`\eqref{eq:35}`), together with the uniform classical
closed-loop and averaged exponential decay corollaries (`\eqref{eq:output4}`) and a nontrivial
compatible initial-data witness, for Muchave, Coutinho, Oliveira, and Krstić
(`arXiv:2601.02607v1`).

## Main declarations

- `Papers.arxiv_2601_02607.lemma2_sobolev_wellPosed_and_exp_stable`:
  global existence, uniqueness, and uniform exponential stability in
  $\mathbb{R} \times H^1(0, D) \times L^2(0, D)$ (`\label{Lema:2}`,
  `\eqref{eq:34}`–`\eqref{eq:35}`).
- `Papers.arxiv_2601_02607.uniform_stateEnergyOmega_exp_decay`:
  trajectory-uniform exponential decay of `stateEnergyOmega` on smooth `IsDistributedErrorSystem`
  solutions (`\eqref{eq:34}`).
- `Papers.arxiv_2601_02607.uniform_averagedStateEnergyOmega_exp_decay`:
  trajectory-uniform exponential decay of the averaged closed-loop energy (`\eqref{eq:output4}`).
- `Papers.arxiv_2601_02607.exists_nonzero_compatibleH1InitialData`:
  concrete non-zero `IsCompatibleH1InitialData` witness with `sobolevEnergyOmega > 0`.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 3.1 (`\label{Lema:2}`, lines 481–514, `\eqref{eq:30}`–`\eqref{eq:35}`) and
  Section 3.2 (`\eqref{eq:output4}`).

## Formalization Notes

- Incorporates zero-order Dirichlet trace compatibility `IsCompatibleH1InitialData` required by
  1D Sobolev continuity ($H^1(0, D) \hookrightarrow C([0, D])$); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

noncomputable section

private theorem initial_Z_sq_le {D c₀ KBar : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀) (hK : KBar < 0)
    (ϑ₀ : ℝ) (u₀ : H1Ioo D) (v₀ : L2Ioo D)
    (hCompat : IsCompatibleH1InitialData D c₀ KBar hD ϑ₀ u₀ v₀) :
    sobolevBacksteppingZ D c₀ ϑ₀ u₀ v₀ ^ 2 ≤
      12 * max 1 (max (D ^ 5 / 4 + D ^ 5 * c₀ ^ 4) (D ^ 5 * c₀ ^ 2)) *
        sobolevEnergyOmega D ϑ₀ u₀ v₀ := by
  set lam := -D * KBar
  have hLamPos : 0 < lam := backsteppingLambda_pos hD hK
  set E₀ := sobolevEnergyOmega D ϑ₀ u₀ v₀
  set Z₀ := sobolevBacksteppingZ D c₀ ϑ₀ u₀ v₀
  set C_Z := 12 * max 1 (max (D ^ 5 / 4 + D ^ 5 * c₀ ^ 4) (D ^ 5 * c₀ ^ 2))
  have hE₀_nn : 0 ≤ E₀ := sobolevEnergyOmega_nonneg D ϑ₀ u₀ v₀
  have hU0'_sq : (∫ y in (0 : ℝ)..D, TauCeti.W1p.gradient u₀ y ^ 2) ≤ E₀ := by
    have hG : ‖TauCeti.W1p.gradient u₀‖ ^ 2 = ∫ y in (0 : ℝ)..D, TauCeti.W1p.gradient u₀ y ^ 2 :=
      norm_lp_sq_eq_intervalIntegral_Ioo hD.le _
    dsimp only [E₀]; rw [sobolevEnergyOmega_apply, ← hG]
    linarith [sq_nonneg ϑ₀, sq_nonneg ‖v₀‖]
  have hV0_sq : (∫ y in (0 : ℝ)..D, v₀ y ^ 2) ≤ E₀ := by
    have hV : ‖v₀‖ ^ 2 = ∫ y in (0 : ℝ)..D, v₀ y ^ 2 :=
      norm_lp_sq_eq_intervalIntegral_Ioo hD.le _
    dsimp only [E₀]; rw [← hV, sobolevEnergyOmega_apply]
    linarith [sq_nonneg ϑ₀, sq_nonneg ‖TauCeti.W1p.gradient u₀‖]
  have hDenZ : 1 ≤ 1 + c₀ * lam * D := by linarith [mul_pos (mul_pos hc₀ hLamPos) hD]
  have hIntG_sq : (∫ y in (0 : ℝ)..D, backsteppingG D y ^ 2) = D ^ 5 * (2 / 15) := by
    have hEq : (fun y ↦ backsteppingG D y ^ 2) =
        fun y ↦ D ^ 4 / 4 - (D ^ 2 / 2) * y ^ 2 + y ^ 4 / 4 := funext fun y ↦ by
      rw [backsteppingG_apply]; ring
    rw [hEq]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ D ^ 4 / 4) volume 0 D := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun y : ℝ ↦ (D ^ 2 / 2) * y ^ 2) volume 0 D :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 D
    have h3 : IntervalIntegrable (fun y : ℝ ↦ y ^ 4 / 4) volume 0 D :=
      ((continuous_id.pow 4).div_const 4).intervalIntegrable 0 D
    rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      integral_pow, integral_pow]
    norm_num; ring
  have hW1 : (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u₀ y) =
      D * (KBar * Z₀ - c₀ * ∫ y in Ioo (0 : ℝ) D, v₀ y) -
        ∫ y in Ioo (0 : ℝ) D, y * TauCeti.W1p.gradient u₀ y := by
    have hC := hCompat
    rw [isCompatibleH1InitialData_iff, sobolevIdealControlLaw_apply] at hC
    rw [integral_value_eq_boundary_sub_mul_grad hD u₀, hC]
  have hIdZ : (1 + c₀ * lam * D) * Z₀ =
      ϑ₀ + (-(D ^ 2 * c₀ ^ 2 * ∫ y in Ioo (0 : ℝ) D, v₀ y)) +
        (-(D * c₀ * ∫ y in Ioo (0 : ℝ) D, y * TauCeti.W1p.gradient u₀ y)) +
        ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v₀ y := by
    have hZdef : Z₀ = ϑ₀ + D * c₀ * (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u₀ y) +
        ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v₀ y := by
      dsimp only [Z₀]; rw [sobolevBacksteppingZ_apply, deriv_backsteppingG_self]; ring
    rw [hW1] at hZdef; dsimp only [lam]; linear_combination hZdef
  have hGCont : Continuous (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
  have hG_mem : MemLp (backsteppingG D) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
      (hGCont.continuousOn (s := Icc 0 D))
  have hId_mem : MemLp (fun y : ℝ ↦ y) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
      (continuous_id.continuousOn (s := Icc 0 D))
  have hB_gv : (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v₀ y) ^ 2 ≤
      (D ^ 5 * (2 / 15)) * E₀ := by
    have h := sq_integral_mul_le_Ioo hD.le hG_mem (Lp.memLp v₀)
    rw [hIntG_sq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hV0_sq (by positivity))
  have hB_yu' : (∫ y in Ioo (0 : ℝ) D, y * TauCeti.W1p.gradient u₀ y) ^ 2 ≤
      (D ^ 3 / 3) * E₀ := by
    have h := sq_integral_mul_le_Ioo hD.le hId_mem (Lp.memLp (TauCeti.W1p.gradient u₀))
    rw [show (∫ y in (0 : ℝ)..D, y ^ 2) = D ^ 3 / 3 by rw [integral_pow]; norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_left hU0'_sq (by positivity))
  have hB_v : (∫ y in Ioo (0 : ℝ) D, v₀ y) ^ 2 ≤ D * E₀ :=
    (sq_integral_le_mul_sq_Ioo hD.le (Lp.memLp v₀)).trans (mul_le_mul_of_nonneg_left hV0_sq hD.le)
  have hϑ0_sq : ϑ₀ ^ 2 ≤ E₀ := by
    dsimp only [E₀]; rw [sobolevEnergyOmega_apply]
    linarith [sq_nonneg ‖TauCeti.W1p.gradient u₀‖, sq_nonneg ‖v₀‖]
  have hRHS_sq : ((1 + c₀ * lam * D) * Z₀) ^ 2 ≤
      4 * (1 + D ^ 5 * c₀ ^ 4 + D ^ 5 * c₀ ^ 2 / 3 + D ^ 5 * (2 / 15)) * E₀ := by
    rw [hIdZ]
    have h4 := sq_add_four_le ϑ₀ (-(D ^ 2 * c₀ ^ 2 * ∫ y in Ioo (0 : ℝ) D, v₀ y))
      (-(D * c₀ * ∫ y in Ioo (0 : ℝ) D, y * TauCeti.W1p.gradient u₀ y))
      (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v₀ y)
    have hT2 := mul_le_mul_of_nonneg_left hB_v (sq_nonneg (D ^ 2 * c₀ ^ 2))
    have hT3 := mul_le_mul_of_nonneg_left hB_yu' (sq_nonneg (D * c₀))
    rw [neg_sq, neg_sq, mul_pow, mul_pow] at h4
    linarith
  have hC : 4 * (1 + D ^ 5 * c₀ ^ 4 + D ^ 5 * c₀ ^ 2 / 3 + D ^ 5 * (2 / 15)) ≤ C_Z := by
    dsimp only [C_Z]
    set M := max 1 (max (D ^ 5 / 4 + D ^ 5 * c₀ ^ 4) (D ^ 5 * c₀ ^ 2))
    have hA : 1 ≤ M := le_max_left _ _
    have hB : D ^ 5 / 4 + D ^ 5 * c₀ ^ 4 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hC' : D ^ 5 * c₀ ^ 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have h0 : 0 ≤ D ^ 5 := pow_nonneg hD.le 5
    linarith
  have hZ_le_mul : Z₀ ^ 2 ≤ ((1 + c₀ * lam * D) * Z₀) ^ 2 := by
    rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg Z₀) (one_le_pow₀ hDenZ)
  exact hZ_le_mul.trans (hRHS_sq.trans (mul_le_mul_of_nonneg_right hC hE₀_nn))

private theorem waveExistence_uv_pt_bound {c₀ lam Cg Cgp p1 p2 gm gmp z : ℝ}
    (h1c2 : 1 - c₀ ^ 2 ≠ 0) (hCg : 0 ≤ Cg) (hCgp : 0 ≤ Cgp)
    (hgm : |gm| ≤ Cg) (hgmp : |gmp| ≤ Cgp) :
    let wx := p1 + p2 + gmp * z
    let wt := p1 - p2 - lam * gm * z
    let ux := (wx - c₀ * wt) / (1 - c₀ ^ 2)
    let v := (wt - c₀ * wx) / (1 - c₀ ^ 2)
    ux ^ 2 + v ^ 2 ≤
      (4 / (1 - c₀ ^ 2) ^ 2) * ((1 + c₀ ^ 2) * ((p1 + p2) ^ 2 + (p1 - p2) ^ 2) +
        (1 + c₀ ^ 2) * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2) * z ^ 2) := by
  intro wx wt ux v
  have hSum1 : ux ^ 2 + v ^ 2 = ((wx - c₀ * wt) ^ 2 + (wt - c₀ * wx) ^ 2) / (1 - c₀ ^ 2) ^ 2 := by
    dsimp only [ux, v]; rw [div_pow, div_pow, ← add_div]
  have hCS1 : (wx - c₀ * wt) ^ 2 + (wt - c₀ * wx) ^ 2 ≤ 2 * (1 + c₀ ^ 2) * (wx ^ 2 + wt ^ 2) := by
    nlinarith [sq_nonneg (wx + c₀ * wt), sq_nonneg (wt + c₀ * wx)]
  have hgpSq : (gmp * z) ^ 2 ≤ Cgp ^ 2 * z ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_of_nonneg hCgp]; exact hgmp)) (sq_nonneg _)
  have hgSq : (lam * gm * z) ^ 2 ≤ lam ^ 2 * Cg ^ 2 * z ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by rw [abs_of_nonneg hCg]; exact hgm)) (sq_nonneg _)) (sq_nonneg _)
  have hWx_sq : wx ^ 2 ≤ 2 * (p1 + p2) ^ 2 + 2 * Cgp ^ 2 * z ^ 2 := by
    dsimp only [wx]; nlinarith [sq_nonneg ((p1 + p2) - gmp * z)]
  have hWt_sq : wt ^ 2 ≤ 2 * (p1 - p2) ^ 2 + 2 * lam ^ 2 * Cg ^ 2 * z ^ 2 := by
    dsimp only [wt]; nlinarith [sq_nonneg ((p1 - p2) + lam * gm * z)]
  rw [hSum1, div_le_iff₀ (sq_pos_of_ne_zero h1c2)]
  have h2 : 2 * (1 + c₀ ^ 2) * (wx ^ 2 + wt ^ 2) ≤
      2 * (1 + c₀ ^ 2) * (2 * (p1 + p2) ^ 2 + 2 * Cgp ^ 2 * z ^ 2 +
        (2 * (p1 - p2) ^ 2 + 2 * lam ^ 2 * Cg ^ 2 * z ^ 2)) :=
    mul_le_mul_of_nonneg_left (add_le_add hWx_sq hWt_sq) (by positivity)
  have hF : (4 / (1 - c₀ ^ 2) ^ 2) * ((1 + c₀ ^ 2) * ((p1 + p2) ^ 2 + (p1 - p2) ^ 2) +
        (1 + c₀ ^ 2) * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2) * z ^ 2) * (1 - c₀ ^ 2) ^ 2 =
      2 * (1 + c₀ ^ 2) * (2 * (p1 + p2) ^ 2 + 2 * Cgp ^ 2 * z ^ 2 +
        (2 * (p1 - p2) ^ 2 + 2 * lam ^ 2 * Cg ^ 2 * z ^ 2)) := by
    field_simp [h1c2]; ring
  linarith

private theorem waveExistence_w_sq_bounds {D c₀ KBar Z₀ Cg Cgp C_Z : ℝ} (hD : 0 < D)
    (hCg : 0 ≤ Cg) (hCgp : 0 ≤ Cgp) (hGBound : ∀ y ∈ Icc (0 : ℝ) D,
      |backsteppingGamma D c₀ KBar y| ≤ Cg ∧ |deriv (backsteppingGamma D c₀ KBar) y| ≤ Cgp)
    (ϑ₀ : ℝ) (u₀ : H1Ioo D) (v₀ : L2Ioo D) (hZ0_sq : Z₀ ^ 2 ≤ C_Z * sobolevEnergyOmega D ϑ₀ u₀ v₀) :
    let E₀ := sobolevEnergyOmega D ϑ₀ u₀ v₀
    let lam := -D * KBar
    let w₀' := dalembertW0' D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀) v₀
    let w₁ := dalembertW1 D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀) v₀
    (∫ y in (0 : ℝ)..D, w₀' y ^ 2) ≤ 3 * (1 + c₀ ^ 2 + D * Cgp ^ 2 * C_Z) * E₀ ∧
    (∫ y in (0 : ℝ)..D, w₁ y ^ 2) ≤ 3 * (1 + c₀ ^ 2 + D * lam ^ 2 * Cg ^ 2 * C_Z) * E₀ := by
  intro E₀ lam w₀' w₁
  have hu₀'_mem : MemLp (TauCeti.W1p.gradient u₀) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    Lp.memLp _
  have hv₀_mem : MemLp v₀ 2 (volume.restrict (Ioo (0 : ℝ) D)) := Lp.memLp _
  have hw₀'_mem := dalembertW0'_memLp (D := D) (c₀ := c₀) (KBar := KBar) (Z₀ := Z₀) hu₀'_mem hv₀_mem
  have hw₁_mem := dalembertW1_memLp (D := D) (c₀ := c₀) (KBar := KBar) (Z₀ := Z₀) hu₀'_mem hv₀_mem
  have hU0'_sq : (∫ y in (0 : ℝ)..D, TauCeti.W1p.gradient u₀ y ^ 2) ≤ E₀ := by
    rw [← norm_lp_sq_eq_intervalIntegral_Ioo hD.le]; dsimp only [E₀]; rw [sobolevEnergyOmega_apply]
    linarith [sq_nonneg ϑ₀, sq_nonneg ‖v₀‖]
  have hV0_sq : (∫ y in (0 : ℝ)..D, v₀ y ^ 2) ≤ E₀ := by
    rw [← norm_lp_sq_eq_intervalIntegral_Ioo hD.le]; dsimp only [E₀]; rw [sobolevEnergyOmega_apply]
    linarith [sq_nonneg ϑ₀, sq_nonneg ‖TauCeti.W1p.gradient u₀‖]
  refine ⟨?_, ?_⟩
  · have h1 := integral_sq_le_three_Ioo hD hw₀'_mem hu₀'_mem hv₀_mem
      (k := 3) (c := 1) (d := Cgp ^ 2 * Z₀ ^ 2) (e := c₀ ^ 2) fun y hy ↦ by
        have h3 := sq_add_three_le (TauCeti.W1p.gradient u₀ y)
          (-(deriv (backsteppingGamma D c₀ KBar) y * Z₀)) (c₀ * v₀ y)
        have hgp := (hGBound y (Ioo_subset_Icc_self hy)).2
        have hgpSq : (deriv (backsteppingGamma D c₀ KBar) y * Z₀) ^ 2 ≤ Cgp ^ 2 * Z₀ ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right
            (sq_le_sq.mpr (by rw [abs_of_nonneg hCgp]; exact hgp)) (sq_nonneg _)
        have hEq : dalembertW0' D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀) v₀ y =
            TauCeti.W1p.gradient u₀ y + -(deriv (backsteppingGamma D c₀ KBar) y * Z₀) +
              c₀ * v₀ y := by rw [dalembertW0'_apply]; ring
        rw [hEq]; refine h3.trans ?_; rw [neg_sq, mul_pow, one_mul]; linarith
    have hV_c := mul_le_mul_of_nonneg_left hV0_sq (sq_nonneg c₀)
    have hZ_c := mul_le_mul_of_nonneg_left hZ0_sq (mul_nonneg hD.le (sq_nonneg Cgp))
    rw [one_mul] at h1
    nlinarith
  · have h1 := integral_sq_le_three_Ioo hD hw₁_mem hv₀_mem hu₀'_mem
      (k := 3) (c := 1) (d := lam ^ 2 * Cg ^ 2 * Z₀ ^ 2) (e := c₀ ^ 2) fun y hy ↦ by
        have h3 := sq_add_three_le (v₀ y) (lam * backsteppingGamma D c₀ KBar y * Z₀)
          (c₀ * TauCeti.W1p.gradient u₀ y)
        have hg := (hGBound y (Ioo_subset_Icc_self hy)).1
        have hgSq : (lam * backsteppingGamma D c₀ KBar y * Z₀) ^ 2 ≤
            lam ^ 2 * Cg ^ 2 * Z₀ ^ 2 := by
          rw [mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (sq_le_sq.mpr (by rw [abs_of_nonneg hCg]; exact hg)) (sq_nonneg _)) (sq_nonneg _)
        rw [dalembertW1_apply]; refine h3.trans ?_; rw [mul_pow, one_mul]; linarith
    have hG_c := mul_le_mul_of_nonneg_left hU0'_sq (sq_nonneg c₀)
    have hZ_c := mul_le_mul_of_nonneg_left hZ0_sq
      (mul_nonneg hD.le (mul_nonneg (sq_nonneg lam) (sq_nonneg Cg)))
    rw [one_mul] at h1
    nlinarith

private theorem waveExistence_uv_decay {D c₀ KBar Z₀ Cg Cgp C_Z C_w ρ E₀ : ℝ}
    (hD : 0 < D) (hc₀ : 0 < c₀) (hc1 : c₀ ≠ 1) (hCg : 0 ≤ Cg) (hCgp : 0 ≤ Cgp)
    (hGBound : ∀ y ∈ Icc (0 : ℝ) D,
      |backsteppingGamma D c₀ KBar y| ≤ Cg ∧ |deriv (backsteppingGamma D c₀ KBar) y| ≤ Cgp)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D)))
    {u : ℝ → H1Ioo D} {v : ℝ → L2Ioo D} {t : ℝ} (ht : 0 ≤ t)
    (hu_ae : (TauCeti.W1p.gradient (u t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ dalembertUx D c₀ KBar Z₀ w₀' w₁ x t)
    (hv_ae : (v t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ dalembertV D c₀ KBar Z₀ w₀' w₁ x t)
    (hW_decay : (∫ y in (0 : ℝ)..D, (riemannP D c₀ w₀' w₁ (t + y) +
        riemannP D c₀ w₀' w₁ (t + 2 * D - y)) ^ 2) +
      (∫ y in (0 : ℝ)..D, (riemannP D c₀ w₀' w₁ (t + y) -
        riemannP D c₀ w₀' w₁ (t + 2 * D - y)) ^ 2) ≤ C_w * E₀ * Real.exp (-ρ * t))
    (hZ_decay : (Z₀ * Real.exp (-(-D * KBar) * t)) ^ 2 ≤ C_Z * E₀ * Real.exp (-ρ * t)) :
    let lam := -D * KBar
    ‖TauCeti.W1p.gradient (u t)‖ ^ 2 + ‖v t‖ ^ 2 ≤
      ((4 * (1 + c₀ ^ 2) / (1 - c₀ ^ 2) ^ 2) *
        (C_w + D * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2) * C_Z)) * E₀ * Real.exp (-ρ * t) := by
  intro lam
  set P := riemannP D c₀ w₀' w₁
  set Z_t := Z₀ * Real.exp (-lam * t)
  set ux_fn : ℝ → ℝ := fun x ↦ dalembertUx D c₀ KBar Z₀ w₀' w₁ x t
  set v_fn : ℝ → ℝ := fun x ↦ dalembertV D c₀ KBar Z₀ w₀' w₁ x t
  have h1c2 : 1 - c₀ ^ 2 ≠ 0 := by
    rw [show 1 - c₀ ^ 2 = (1 - c₀) * (1 + c₀) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by linarith)
  have hUx_mem : MemLp ux_fn 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    (((invWaveJ_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ ht).1.sub
      (invWaveJ_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ ht).2).const_mul
        (1 / 2)).ae_eq (.of_forall fun x ↦ (dalembertUx_apply _ _ _ _ _ _ _ _).symm)
  have hV_mem : MemLp v_fn 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    (((invWaveJ_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ ht).1.add
      (invWaveJ_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ ht).2).const_mul
        (1 / 2)).ae_eq (.of_forall fun x ↦ (dalembertV_apply _ _ _ _ _ _ _ _).symm)
  have hGrad_sq : ‖TauCeti.W1p.gradient (u t)‖ ^ 2 = ∫ y in (0 : ℝ)..D, ux_fn y ^ 2 :=
    norm_lp_sq_eq_intervalIntegral_ae hD.le hu_ae
  have hV_sq : ‖v t‖ ^ 2 = ∫ y in (0 : ℝ)..D, v_fn y ^ 2 :=
    norm_lp_sq_eq_intervalIntegral_ae hD.le hv_ae
  have hPaddM : MemLp (fun y ↦ P (t + y)) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    (riemannP_memLp_Ioo (c₀ := c₀) hD hw₀' hw₁ t (t + D) ht).comp_measurePreserving
      (by simpa [add_zero] using measurePreserving_add_left_restrict (d := t) (a := 0) (b := D))
  have hPsubM : MemLp (fun y ↦ P (t + 2 * D - y)) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    (riemannP_memLp_Ioo (c₀ := c₀) hD hw₀' hw₁ (t + D) (t + 2 * D)
      (by linarith)).comp_measurePreserving
      (by simpa [sub_self, show t + 2 * D - (t + D) = D by ring] using
        measurePreserving_sub_left_restrict (c := t + 2 * D) (a := t + D) (b := t + 2 * D))
  have hIp1 := sq_intervalIntegrable_of_memLp_Ioo hD.le (hPaddM.add hPsubM)
  have hIp2 := sq_intervalIntegrable_of_memLp_Ioo hD.le (hPaddM.sub hPsubM)
  have hIx_int := sq_intervalIntegrable_of_memLp_Ioo hD.le hUx_mem
  have hIv_int := sq_intervalIntegrable_of_memLp_Ioo hD.le hV_mem
  have hPt_sum : ∀ y ∈ Ioo (0 : ℝ) D, ux_fn y ^ 2 + v_fn y ^ 2 ≤
      (4 / (1 - c₀ ^ 2) ^ 2) * ((1 + c₀ ^ 2) *
          ((P (t + y) + P (t + 2 * D - y)) ^ 2 + (P (t + y) - P (t + 2 * D - y)) ^ 2) +
        (1 + c₀ ^ 2) * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2) * Z_t ^ 2) := fun y hy ↦ by
    have hJp := invWaveJ_add_eq_target_plus (D := D) hc₀ hc1 w₀' w₁ (Z₀ := Z₀) (KBar := KBar)
      hy.1.le ht
    have hJm := invWaveJ_sub_eq_target_minus hD hc₀ hc1 w₀' w₁ (Z₀ := Z₀) (KBar := KBar)
      hy.2.le ht
    have hB := waveExistence_uv_pt_bound (lam := lam) (p1 := P (t + y)) (p2 := P (t + 2 * D - y))
      (gm := backsteppingGamma D c₀ KBar y) (gmp := deriv (backsteppingGamma D c₀ KBar) y)
      (z := Z_t) h1c2 hCg hCgp
      (hGBound y (Ioo_subset_Icc_self hy)).1 (hGBound y (Ioo_subset_Icc_self hy)).2
    have hUx_eq : ux_fn y =
        ((P (t + y) + P (t + 2 * D - y) + deriv (backsteppingGamma D c₀ KBar) y * Z_t) -
          c₀ * (P (t + y) - P (t + 2 * D - y) -
            lam * backsteppingGamma D c₀ KBar y * Z_t)) / (1 - c₀ ^ 2) := by
      dsimp only [ux_fn, P, Z_t, lam]; rw [dalembertUx_apply, hJp, hJm]; ring
    have hV_eq : v_fn y =
        ((P (t + y) - P (t + 2 * D - y) - lam * backsteppingGamma D c₀ KBar y * Z_t) -
          c₀ * (P (t + y) + P (t + 2 * D - y) +
            deriv (backsteppingGamma D c₀ KBar) y * Z_t)) / (1 - c₀ ^ 2) := by
      dsimp only [v_fn, P, Z_t, lam]; rw [dalembertV_apply, hJp, hJm]; ring
    dsimp only at hB; rw [hUx_eq, hV_eq]; exact hB
  have hRHS_int1 : IntegrableOn (fun y ↦ ux_fn y ^ 2 + v_fn y ^ 2) (Ioo 0 D) volume :=
    hUx_mem.integrable_sq.add hV_mem.integrable_sq
  have hRHS_int2 : IntegrableOn (fun y ↦ (4 / (1 - c₀ ^ 2) ^ 2) * ((1 + c₀ ^ 2) *
        ((P (t + y) + P (t + 2 * D - y)) ^ 2 + (P (t + y) - P (t + 2 * D - y)) ^ 2) +
      (1 + c₀ ^ 2) * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2) * Z_t ^ 2)) (Ioo 0 D) volume :=
    ((((((hPaddM.add hPsubM).integrable_sq).add
      ((hPaddM.sub hPsubM).integrable_sq)).const_mul (1 + c₀ ^ 2)).add
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))).const_mul _)
  have hMono : (∫ y in (0 : ℝ)..D, ux_fn y ^ 2 + v_fn y ^ 2) ≤
      ∫ y in (0 : ℝ)..D, (4 / (1 - c₀ ^ 2) ^ 2) * ((1 + c₀ ^ 2) *
        ((P (t + y) + P (t + 2 * D - y)) ^ 2 + (P (t + y) - P (t + 2 * D - y)) ^ 2) +
        (1 + c₀ ^ 2) * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2) * Z_t ^ 2) := by
    rw [intervalIntegral_zero_eq_setIntegral_Ioo hD.le,
      intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
    refine integral_mono_ae hRHS_int1 hRHS_int2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy; exact hPt_sum y hy
  let hcZ := (1 + c₀ ^ 2) * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2) * Z_t ^ 2
  have hA1 := intervalIntegral.integral_add ((hIp1.add hIp2).const_mul (1 + c₀ ^ 2))
    (intervalIntegrable_const (c := hcZ))
  have hA2 := intervalIntegral.integral_add hIp1 hIp2
  simp only [Pi.add_apply, Pi.sub_apply] at hA1 hA2
  rw [hGrad_sq, hV_sq, ← intervalIntegral.integral_add hIx_int hIv_int]
  rw [intervalIntegral.integral_const_mul, hA1, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, intervalIntegral.integral_const_mul, hA2] at hMono
  have hM1 := mul_le_mul_of_nonneg_left hW_decay (by positivity : 0 ≤ 1 + c₀ ^ 2)
  have hM2 := mul_le_mul_of_nonneg_left hZ_decay
    (by positivity : 0 ≤ D * ((1 + c₀ ^ 2) * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2)))
  have hM3 := mul_le_mul_of_nonneg_left (by linarith :
    (1 + c₀ ^ 2) * ((∫ y in (0 : ℝ)..D, (P (t + y) + P (t + 2 * D - y)) ^ 2) +
        ∫ y in (0 : ℝ)..D, (P (t + y) - P (t + 2 * D - y)) ^ 2) +
      D * ((1 + c₀ ^ 2) * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2) * Z_t ^ 2) ≤
    (1 + c₀ ^ 2) * (C_w * E₀ * Real.exp (-ρ * t)) +
      D * ((1 + c₀ ^ 2) * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2) * (C_Z * E₀ * Real.exp (-ρ * t))))
    (by positivity : 0 ≤ 4 / (1 - c₀ ^ 2) ^ 2)
  refine hMono.trans (hM3.trans ?_)
  exact le_of_eq (by ring)

private theorem waveExistence_vartheta_decay {D c₀ KBar C_Z C_uv ρ E₀ : ℝ}
    (hD : 0 < D)
    {ϑ : ℝ → ℝ} {u : ℝ → H1Ioo D} {v : ℝ → L2Ioo D} {Z_t : ℝ} {t : ℝ}
    (hDirD : TauCeti.W1p.intervalRepresentativeL hD (u t) ⟨D, right_mem_Icc.mpr hD.le⟩ =
      sobolevIdealControlLaw D c₀ KBar (ϑ t) (u t) (v t))
    (hZ_eq : sobolevBacksteppingZ D c₀ (ϑ t) (u t) (v t) = Z_t)
    (hZ_decay : Z_t ^ 2 ≤ C_Z * E₀ * Real.exp (-ρ * t))
    (hUV_decay : ‖TauCeti.W1p.gradient (u t)‖ ^ 2 + ‖v t‖ ^ 2 ≤
      C_uv * E₀ * Real.exp (-ρ * t)) :
    ϑ t ^ 2 ≤ 3 * (C_Z + 3 * D ^ 4 * c₀ ^ 2 * (KBar ^ 2 * C_Z + (c₀ ^ 2 * D + D) * C_uv) +
      (D ^ 5 / 4) * C_uv) * E₀ * Real.exp (-ρ * t) := by
  have hGCont : Continuous (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
  have hUx_sq : (∫ y in (0 : ℝ)..D, TauCeti.W1p.gradient (u t) y ^ 2) ≤
      C_uv * E₀ * Real.exp (-ρ * t) := by
    rw [← norm_lp_sq_eq_intervalIntegral_Ioo hD.le]
    linarith [hUV_decay, sq_nonneg ‖v t‖]
  have hV_sq : (∫ y in (0 : ℝ)..D, v t y ^ 2) ≤ C_uv * E₀ * Real.exp (-ρ * t) := by
    rw [← norm_lp_sq_eq_intervalIntegral_Ioo hD.le]
    linarith [hUV_decay, sq_nonneg ‖TauCeti.W1p.gradient (u t)‖]
  have hU_int_sq : (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) ^ 2 ≤
      3 * D ^ 2 * (KBar ^ 2 * Z_t ^ 2 + c₀ ^ 2 * D * (∫ y in (0 : ℝ)..D, v t y ^ 2) +
        D * ∫ y in (0 : ℝ)..D, TauCeti.W1p.gradient (u t) y ^ 2) := by
    have hW1 : (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) =
        D * (KBar * Z_t) + (-(D * c₀ * ∫ y in Ioo (0 : ℝ) D, v t y)) +
          (-(∫ y in Ioo (0 : ℝ) D, y * TauCeti.W1p.gradient (u t) y)) := by
      rw [integral_value_eq_boundary_sub_mul_grad hD (u t), hDirD,
        sobolevIdealControlLaw_apply, hZ_eq]; ring
    have h3 := sq_add_three_le (D * (KBar * Z_t))
      (-(D * c₀ * ∫ y in Ioo (0 : ℝ) D, v t y))
      (-(∫ y in Ioo (0 : ℝ) D, y * TauCeti.W1p.gradient (u t) y))
    rw [← hW1] at h3
    have hBv := sq_integral_le_mul_sq_Ioo hD.le (Lp.memLp (v t))
    have hId_mem : MemLp (fun y : ℝ ↦ y) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
      memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
        (continuous_id.continuousOn (s := Icc 0 D))
    have hByu' : (∫ y in Ioo (0 : ℝ) D, y * TauCeti.W1p.gradient (u t) y) ^ 2 ≤
        (D ^ 3 / 3) * ∫ y in (0 : ℝ)..D, TauCeti.W1p.gradient (u t) y ^ 2 := by
      have h := sq_integral_mul_le_Ioo hD.le hId_mem (Lp.memLp (TauCeti.W1p.gradient (u t)))
      rwa [show (∫ y in (0 : ℝ)..D, y ^ 2) = D ^ 3 / 3 by rw [integral_pow]; norm_num] at h
    have hS2 : (-(D * c₀ * ∫ y in Ioo (0 : ℝ) D, v t y)) ^ 2 ≤
        D ^ 2 * (c₀ ^ 2 * D * ∫ y in (0 : ℝ)..D, v t y ^ 2) := by
      rw [neg_sq, mul_pow, mul_pow]
      linarith [mul_le_mul_of_nonneg_left hBv (mul_nonneg (sq_nonneg D) (sq_nonneg c₀))]
    have hS3 : (-(∫ y in Ioo (0 : ℝ) D, y * TauCeti.W1p.gradient (u t) y)) ^ 2 ≤
        D ^ 2 * (D * ∫ y in (0 : ℝ)..D, TauCeti.W1p.gradient (u t) y ^ 2) := by
      rw [neg_sq]
      have hIntPos : 0 ≤ ∫ y in (0 : ℝ)..D, TauCeti.W1p.gradient (u t) y ^ 2 :=
        intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
      have hDle : D ^ 3 / 3 ≤ D ^ 3 := by nlinarith [pow_nonneg hD.le 3]
      exact hByu'.trans ((mul_le_mul_of_nonneg_right hDle hIntPos).trans_eq (by ring))
    have hS1 : (D * (KBar * Z_t)) ^ 2 = D ^ 2 * (KBar ^ 2 * Z_t ^ 2) := by ring
    linarith
  have hIntG_sq : (∫ y in (0 : ℝ)..D, backsteppingG D y ^ 2) = D ^ 5 * (2 / 15) := by
    have hEq : (fun y ↦ backsteppingG D y ^ 2) =
        fun y ↦ D ^ 4 / 4 - (D ^ 2 / 2) * y ^ 2 + y ^ 4 / 4 := funext fun y ↦ by
      rw [backsteppingG_apply]; ring
    rw [hEq]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ D ^ 4 / 4) volume 0 D := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun y : ℝ ↦ (D ^ 2 / 2) * y ^ 2) volume 0 D :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 D
    have h3 : IntervalIntegrable (fun y : ℝ ↦ y ^ 4 / 4) volume 0 D :=
      ((continuous_id.pow 4).div_const 4).intervalIntegrable 0 D
    rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      integral_pow, integral_pow]
    norm_num; ring
  have hG_mem : MemLp (backsteppingG D) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
      (hGCont.continuousOn (s := Icc 0 D))
  have hBgv : (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y) ^ 2 ≤
      (D ^ 5 / 4) * C_uv * E₀ * Real.exp (-ρ * t) := by
    have h := sq_integral_mul_le_Ioo hD.le hG_mem (Lp.memLp (v t))
    rw [hIntG_sq] at h
    have h1 := h.trans (mul_le_mul_of_nonneg_left hV_sq (by positivity))
    have hUV_nn : 0 ≤ C_uv * E₀ * Real.exp (-ρ * t) :=
      le_trans (add_nonneg (sq_nonneg _) (sq_nonneg _)) hUV_decay
    have hpos : 0 ≤ D ^ 5 * (C_uv * E₀ * Real.exp (-ρ * t)) :=
      mul_nonneg (pow_nonneg hD.le 5) hUV_nn
    linarith
  have hϑ_3 : ϑ t ^ 2 ≤ 3 * (Z_t ^ 2 +
        (D * c₀) ^ 2 * (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) ^ 2 +
        (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y) ^ 2) := by
    have hEq : ϑ t = Z_t + (-(D * c₀ * ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y)) +
        (-(∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y)) := by
      have hZ' := hZ_eq
      rw [sobolevBacksteppingZ_apply, deriv_backsteppingG_self] at hZ'; linarith
    rw [hEq]
    exact (sq_add_three_le Z_t (-(D * c₀ * ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y))
      (-(∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y))).trans_eq (by ring)
  have hU_bound : (D * c₀) ^ 2 * (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) ^ 2 ≤
      3 * D ^ 4 * c₀ ^ 2 * (KBar ^ 2 * C_Z + (c₀ ^ 2 * D + D) * C_uv) * E₀ *
        Real.exp (-ρ * t) := by
    have a1 := mul_le_mul_of_nonneg_left hZ_decay (sq_nonneg KBar)
    have a2 := mul_le_mul_of_nonneg_left hV_sq (mul_nonneg (sq_nonneg c₀) hD.le)
    have a3 := mul_le_mul_of_nonneg_left hUx_sq hD.le
    have h1 : KBar ^ 2 * Z_t ^ 2 + c₀ ^ 2 * D * (∫ y in (0 : ℝ)..D, v t y ^ 2) +
          D * ∫ y in (0 : ℝ)..D, TauCeti.W1p.gradient (u t) y ^ 2 ≤
        (KBar ^ 2 * C_Z + (c₀ ^ 2 * D + D) * C_uv) * E₀ * Real.exp (-ρ * t) := by linarith
    exact (mul_le_mul_of_nonneg_left (hU_int_sq.trans (mul_le_mul_of_nonneg_left h1
      (by positivity))) (sq_nonneg (D * c₀))).trans_eq (by ring)
  have h1 : 3 * (Z_t ^ 2 +
        (D * c₀) ^ 2 * (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) ^ 2 +
        (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y) ^ 2) ≤
      3 * (C_Z * E₀ * Real.exp (-ρ * t) +
        3 * D ^ 4 * c₀ ^ 2 * (KBar ^ 2 * C_Z + (c₀ ^ 2 * D + D) * C_uv) * E₀ * Real.exp (-ρ * t) +
        (D ^ 5 / 4) * C_uv * E₀ * Real.exp (-ρ * t)) := by linarith
  exact hϑ_3.trans (h1.trans_eq (by ring))

private theorem exists_weakClosedLoopErrorSolution_constructive {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar) :
    ∃ κ > 0, ∃ ρ > 0, ∀ (ϑ₀ : ℝ) (u₀ : H1Ioo D) (v₀ : L2Ioo D),
      IsCompatibleH1InitialData D c₀ KBar hParams.1 ϑ₀ u₀ v₀ →
      ∃ (ϑ : ℝ → ℝ) (u : ℝ → H1Ioo D) (v : ℝ → L2Ioo D),
        IsWeakClosedLoopErrorSolution D c₀ KBar hParams.1 ϑ u v ∧
        ϑ 0 = ϑ₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧
        ∀ t ≥ 0, sobolevEnergyOmega D (ϑ t) (u t) (v t) ≤
          κ * sobolevEnergyOmega D ϑ₀ u₀ v₀ * Real.exp (-ρ * t) := by
  rcases hParams with ⟨hD, hc₀, hc1, hK, hDenom⟩
  have hParams' : IsAdmissibleBacksteppingParams D c₀ KBar := ⟨hD, hc₀, hc1, hK, hDenom⟩
  set lam := -D * KBar
  have hLamPos : 0 < lam := backsteppingLambda_pos hD hK
  set μ : ℝ := riemannMu c₀
  have hμ_abs : |μ| < 1 := abs_riemannMu_lt_one hc₀
  have hμ_sq_lt : μ ^ 2 < 1 := by
    rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg μ) hμ_abs (by decide)
  have hμ_ne0 : μ ≠ 0 := by
    intro h0; dsimp only [μ] at h0; rw [riemannMu_apply] at h0
    exact hc1 (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (by linarith)))
  have hμ_sq_pos : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ_ne0
  set ρw : ℝ := (-Real.log (μ ^ 2)) / (2 * D)
  have hρw_pos : 0 < ρw := div_pos (neg_pos.mpr (Real.log_neg hμ_sq_pos hμ_sq_lt)) (by linarith)
  set ρ : ℝ := min (2 * lam) ρw
  have hρ_pos : 0 < ρ := lt_min (by positivity) hρw_pos
  have hMuPowLe : ∀ t ≥ 0, (μ ^ 2) ^ Int.toNat ⌊t / (2 * D)⌋ ≤
      (1 / μ ^ 2) * Real.exp (-ρ * t) := fun t ht ↦
    riemannMu_pow_exp_le hD hc₀ hc1 (min_le_right _ _) ht
  have hGammaCont : Continuous (backsteppingGamma D c₀ KBar) := by
    rw [backsteppingGamma_def]; fun_prop
  have hGamma'Cont : Continuous (deriv (backsteppingGamma D c₀ KBar)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).continuousAt
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hGammaCont.continuousOn (s := Icc 0 D))
  obtain ⟨Mgp, hMgp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hGamma'Cont.continuousOn (s := Icc 0 D))
  set Cg : ℝ := max Mg 0; set Cgp : ℝ := max Mgp 0
  have hGBound : ∀ y ∈ Icc (0 : ℝ) D, |backsteppingGamma D c₀ KBar y| ≤ Cg ∧
      |deriv (backsteppingGamma D c₀ KBar) y| ≤ Cgp := fun y hy ↦
    ⟨(hMg y hy).trans (le_max_left _ _), (hMgp y hy).trans (le_max_left _ _)⟩
  set C_Z : ℝ := 12 * max 1 (max (D ^ 5 / 4 + D ^ 5 * c₀ ^ 4) (D ^ 5 * c₀ ^ 2))
  set C_w0p : ℝ := 3 * (1 + c₀ ^ 2 + D * Cgp ^ 2 * C_Z)
  set C_w1 : ℝ := 3 * (1 + c₀ ^ 2 + D * lam ^ 2 * Cg ^ 2 * C_Z)
  set C_w : ℝ := (1 / μ ^ 2) * (C_w0p + C_w1)
  set C_uv : ℝ := (4 * (1 + c₀ ^ 2) / (1 - c₀ ^ 2) ^ 2) *
    (C_w + D * (Cgp ^ 2 + lam ^ 2 * Cg ^ 2) * C_Z)
  set C_th : ℝ := 3 * (C_Z + 3 * D ^ 4 * c₀ ^ 2 * (KBar ^ 2 * C_Z + (c₀ ^ 2 * D + D) * C_uv) +
    (D ^ 5 / 4) * C_uv)
  set κ : ℝ := max 1 (C_th + C_uv)
  refine ⟨κ, by positivity, ρ, hρ_pos, fun ϑ₀ u₀ v₀ hCompat ↦ ?_⟩
  obtain ⟨ϑ, u, v, hSol, hϑ0, hu0, hv0, hZ_eq, hDirD, _, hu_ae, hv_ae⟩ :=
    exists_dalembert_weakClosedLoopErrorSolution hParams' ϑ₀ u₀ v₀ hCompat
  refine ⟨ϑ, u, v, hSol, hϑ0, hu0, hv0, fun t ht ↦ ?_⟩
  set Z₀ := sobolevBacksteppingZ D c₀ ϑ₀ u₀ v₀
  set E₀ := sobolevEnergyOmega D ϑ₀ u₀ v₀
  have hE₀_nn : 0 ≤ E₀ := sobolevEnergyOmega_nonneg D ϑ₀ u₀ v₀
  have hZ0_sq : Z₀ ^ 2 ≤ C_Z * E₀ := initial_Z_sq_le hD hc₀ hK ϑ₀ u₀ v₀ hCompat
  set w₀' := dalembertW0' D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀) v₀
  set w₁ := dalembertW1 D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀) v₀
  obtain ⟨hw0'_sq, hw1_sq⟩ := waveExistence_w_sq_bounds hD (le_max_right _ _) (le_max_right _ _)
    hGBound ϑ₀ u₀ v₀ hZ0_sq
  have hW_decay : (∫ y in (0 : ℝ)..D, (riemannP D c₀ w₀' w₁ (t + y) +
        riemannP D c₀ w₀' w₁ (t + 2 * D - y)) ^ 2) +
      (∫ y in (0 : ℝ)..D, (riemannP D c₀ w₀' w₁ (t + y) -
        riemannP D c₀ w₀' w₁ (t + 2 * D - y)) ^ 2) ≤ C_w * E₀ * Real.exp (-ρ * t) := by
    have h1 := intervalIntegral_sq_le_add_twoD hD hc₀
      (dalembertW0'_memLp (D := D) (c₀ := c₀) (KBar := KBar) (Z₀ := Z₀)
        (Lp.memLp (TauCeti.W1p.gradient u₀)) (Lp.memLp v₀))
      (dalembertW1_memLp (D := D) (c₀ := c₀) (KBar := KBar) (Z₀ := Z₀)
        (Lp.memLp (TauCeti.W1p.gradient u₀)) (Lp.memLp v₀)) ht
    have h2 : ((∫ y in (0 : ℝ)..D, w₀' y ^ 2) + ∫ y in (0 : ℝ)..D, w₁ y ^ 2) *
          (μ ^ 2) ^ Int.toNat ⌊t / (2 * D)⌋ ≤
        ((C_w0p + C_w1) * E₀) * ((1 / μ ^ 2) * Real.exp (-ρ * t)) :=
      mul_le_mul (by linarith) (hMuPowLe t ht) (pow_nonneg hμ_sq_pos.le _) (by positivity)
    exact h1.trans (h2.trans_eq (by dsimp only [C_w]; ring))
  have hZ_decay : (Z₀ * Real.exp (-lam * t)) ^ 2 ≤ C_Z * E₀ * Real.exp (-ρ * t) := by
    have hρ1 : ρ ≤ 2 * lam := min_le_left _ _
    have hExpLe : Real.exp (-2 * lam * t) ≤ Real.exp (-ρ * t) := by
      rw [Real.exp_le_exp]; nlinarith
    calc (Z₀ * Real.exp (-lam * t)) ^ 2 = Z₀ ^ 2 * Real.exp (-2 * lam * t) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (C_Z * E₀) * Real.exp (-ρ * t) :=
        mul_le_mul hZ0_sq hExpLe (Real.exp_pos _).le (by positivity)
  have hUV_decay := waveExistence_uv_decay hD hc₀ hc1 (le_max_right _ _) (le_max_right _ _)
    hGBound
    (dalembertW0'_memLp (D := D) (c₀ := c₀) (KBar := KBar) (Z₀ := Z₀)
      (Lp.memLp (TauCeti.W1p.gradient u₀)) (Lp.memLp v₀))
    (dalembertW1_memLp (D := D) (c₀ := c₀) (KBar := KBar) (Z₀ := Z₀)
      (Lp.memLp (TauCeti.W1p.gradient u₀)) (Lp.memLp v₀))
    ht (hu_ae t ht) (hv_ae t ht) hW_decay hZ_decay
  have hϑ_decay := waveExistence_vartheta_decay hD (hDirD t ht) (hZ_eq t ht)
    hZ_decay hUV_decay
  have h1 : sobolevEnergyOmega D (ϑ t) (u t) (v t) ≤ (C_th + C_uv) * E₀ * Real.exp (-ρ * t) := by
    rw [sobolevEnergyOmega_apply]; dsimp only [C_th, C_uv] at *; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hE₀_nn)
    (Real.exp_pos _).le)

/-! ### Public Well-Posedness, Uniform Stability, and Nontrivial Data Theorems -/

/-- **Lemma 2, Sobolev global well-posedness and uniform exponential stability**:
under `IsAdmissibleBacksteppingParams D c₀ KBar`, there exist universal constants $\kappa > 0$ and
$\rho > 0$ (independent of initial data) such that for every zero-order compatible initial state
$(\vartheta_0, u_0, v_0) \in \mathbb{R} \times H^1(0, D) \times L^2(0, D)$ satisfying
`IsCompatibleH1InitialData D c₀ KBar hParams.1 ϑ₀ u₀ v₀`, there exists a unique weak closed-loop
solution $(\vartheta, u, v)$ on $[0, \infty)$ with initial condition $(\vartheta(0), u(0), v(0)) =
(\vartheta_0, u_0, v_0)$, and it satisfies $\Omega(t) \le \kappa\,\Omega(0)\,e^{-\rho t}$ for all
$t \ge 0$ (`\eqref{eq:34}`–`\eqref{eq:35}`). -/
theorem lemma2_sobolev_wellPosed_and_exp_stable {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar) :
    ∃ κ > 0, ∃ ρ > 0, ∀ (ϑ₀ : ℝ)
      (u₀ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
      (v₀ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))),
      IsCompatibleH1InitialData D c₀ KBar hParams.1 ϑ₀ u₀ v₀ →
      ∃ (ϑ : ℝ → ℝ)
        (u : ℝ → TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
        (v : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))),
        IsWeakClosedLoopErrorSolution D c₀ KBar hParams.1 ϑ u v ∧
        ϑ 0 = ϑ₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧
        (∀ t ≥ 0, sobolevEnergyOmega D (ϑ t) (u t) (v t) ≤
          κ * sobolevEnergyOmega D ϑ₀ u₀ v₀ * Real.exp (-ρ * t)) ∧
        (∀ (ϑ' : ℝ → ℝ)
           (u' : ℝ → TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
           (v' : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))),
           IsWeakClosedLoopErrorSolution D c₀ KBar hParams.1 ϑ' u' v' →
           ϑ' 0 = ϑ₀ → u' 0 = u₀ → v' 0 = v₀ →
           ∀ t ≥ 0, ϑ' t = ϑ t ∧ u' t = u t ∧ v' t = v t) := by
  obtain ⟨κ, hκ, ρ, hρ, hExist⟩ := exists_weakClosedLoopErrorSolution_constructive hParams
  refine ⟨κ, hκ, ρ, hρ, fun ϑ₀ u₀ v₀ hCompat ↦ ?_⟩
  obtain ⟨ϑ, u, v, hSol, hϑ0, hu0, hv0, hDecay⟩ := hExist ϑ₀ u₀ v₀ hCompat
  refine ⟨ϑ, u, v, hSol, hϑ0, hu0, hv0, hDecay, fun ϑ' u' v' hSol' hϑ0' hu0' hv0' ↦ ?_⟩
  exact weakClosedLoopErrorSolution_unique hParams.1 hParams.2.1.le hSol' hSol
    (hϑ0'.trans hϑ0.symm) (hu0'.trans hu0.symm) (hv0'.trans hv0.symm)

/-- **Uniform exponential stability (`\eqref{eq:34}`) for classical solutions**: under
`IsAdmissibleBacksteppingParams D c₀ KBar`, there exist universal constants $\kappa > 0$ and
$\rho > 0$ independent of $(\vartheta, u)$ such that every $C^2$ closed-loop solution of
`IsDistributedErrorSystem` satisfies $\Omega(t) \le \kappa\,\Omega(0)\,e^{-\rho t}$ for all
$t \ge 0$. -/
theorem uniform_stateEnergyOmega_exp_decay {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar) :
    ∃ κ > 0, ∃ ρ > 0, ∀ {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ},
      IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u) →
      ContDiff ℝ 2 (Function.uncurry u) →
      ∀ t ≥ 0, stateEnergyOmega D ϑ u t ≤ κ * stateEnergyOmega D ϑ u 0 * Real.exp (-ρ * t) := by
  obtain ⟨κ, hκ, ρ, hρ, hExist⟩ := lemma2_sobolev_wellPosed_and_exp_stable hParams
  refine ⟨κ, hκ, ρ, hρ, fun {ϑ u} hSys hSmooth t ht ↦ ?_⟩
  obtain ⟨uW, vW, hWeak, _, hEnergy⟩ := exists_weakClosedLoopErrorSolution_of_smooth hParams.1 hSys
    hSmooth
  obtain ⟨ϑ', u', v', hSol', hϑ0', hu0', hv0', hDecay', hUniq⟩ :=
    hExist (ϑ 0) (uW 0) (vW 0) hWeak.isCompatibleH1InitialData
  obtain ⟨hϑEq, huEq, hvEq⟩ := hUniq ϑ uW vW hWeak rfl rfl rfl t ht
  rw [← hEnergy t, hϑEq, huEq, hvEq]
  exact (hDecay' t ht).trans_eq (by rw [hEnergy 0])

/-- **Uniform exponential stability of the averaged closed-loop system (`\eqref{eq:output4}`)**:
under `IsAdmissibleBacksteppingParams D c₀ (K * H)`, there exist universal constants $\kappa > 0$
and $\rho > 0$ independent of $(\vartheta_{\mathrm{av}}, u_{\mathrm{av}})$ such that every $C^2$
solution of the averaged closed-loop system satisfies
$\Omega(t) \le \kappa\,\Omega(0)\,e^{-\rho t}$ for all $t \ge 0$. -/
theorem uniform_averagedStateEnergyOmega_exp_decay {D c₀ K H : ℝ}
    (hAdm : IsAdmissibleBacksteppingParams D c₀ (K * H)) :
    ∃ κ > 0, ∃ ρ > 0, ∀ {ϑAv : ℝ → ℝ} {uAv : ℝ → ℝ → ℝ},
      IsDistributedErrorSystem D ϑAv uAv
        (averagedControlLaw D c₀ K (fun s ↦ H * ϑAv s) (fun _ ↦ H) uAv) →
      ContDiff ℝ 2 (Function.uncurry uAv) →
      ∀ t ≥ 0,
        stateEnergyOmega D ϑAv uAv t ≤ κ * stateEnergyOmega D ϑAv uAv 0 * Real.exp (-ρ * t) := by
  obtain ⟨κ, hκ, ρ, hρ, hDec⟩ := uniform_stateEnergyOmega_exp_decay hAdm
  refine ⟨κ, hκ, ρ, hρ, fun {ϑAv uAv} hSys hSmooth t ht ↦ ?_⟩
  rw [show averagedControlLaw D c₀ K (fun s ↦ H * ϑAv s) (fun _ ↦ H) uAv =
      idealControlLaw D c₀ (K * H) ϑAv uAv from
    funext fun s ↦ averagedControlLaw_eq_idealControlLaw D c₀ K H ϑAv uAv s] at hSys
  exact hDec hSys hSmooth t ht

/-- Nontriviality witness: for any admissible backstepping parameter tuple `(D, c₀, KBar)`, there
exists non-zero zero-order compatible initial data `(ϑ₀, u₀, v₀)` with strictly positive
Sobolev energy `sobolevEnergyOmega D ϑ₀ u₀ v₀ > 0`. -/
theorem exists_nonzero_compatibleH1InitialData {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar) :
    ∃ (ϑ₀ : ℝ)
      (u₀ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
      (v₀ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))),
      IsCompatibleH1InitialData D c₀ KBar hParams.1 ϑ₀ u₀ v₀ ∧
      0 < sobolevEnergyOmega D ϑ₀ u₀ v₀ := by
  rcases hParams with ⟨hD, hc₀, hc1, hK, hDenom⟩
  set lam := -D * KBar
  have h1c2 : 1 - c₀ ^ 2 ≠ 0 := by
    rw [show 1 - c₀ ^ 2 = (1 - c₀) * (1 + c₀) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by linarith)
  set vFn : ℝ → ℝ := fun x ↦
    (-lam * backsteppingGamma D c₀ KBar x - c₀ * deriv (backsteppingGamma D c₀ KBar) x) /
      (1 - c₀ ^ 2)
  set uxFn : ℝ → ℝ := fun x ↦
    (deriv (backsteppingGamma D c₀ KBar) x + c₀ * lam * backsteppingGamma D c₀ KBar x) /
      (1 - c₀ ^ 2)
  set uFn : ℝ → ℝ := fun x ↦ backsteppingGamma D c₀ KBar x - c₀ * ∫ y in (0 : ℝ)..x, vFn y
  have hGammaCont : Continuous (backsteppingGamma D c₀ KBar) := by
    rw [backsteppingGamma_def]; fun_prop
  have hGamma'Cont : Continuous (deriv (backsteppingGamma D c₀ KBar)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).continuousAt
  have hvCont : Continuous vFn :=
    ((continuous_const.mul hGammaCont).sub (continuous_const.mul hGamma'Cont)).div_const _
  have huxCont : Continuous uxFn :=
    (hGamma'Cont.add (continuous_const.mul hGammaCont)).div_const _
  have huDeriv : ∀ x, HasDerivAt uFn (uxFn x) x := fun x ↦ by
    have h1 := (hasDerivAt_backsteppingGamma D c₀ KBar x).congr_deriv
      (deriv_backsteppingGamma D c₀ KBar x).symm
    have h2 := (intervalIntegral.integral_hasDerivAt_right (hvCont.intervalIntegrable 0 x)
      (hvCont.stronglyMeasurableAtFilter _ _) hvCont.continuousAt).const_mul c₀
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [vFn, uxFn]; field_simp [h1c2]; ring
  have huCont : Continuous uFn := continuous_iff_continuousAt.mpr fun x ↦ (huDeriv x).continuousAt
  have huMem := memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    (huCont.continuousOn (s := Icc 0 D))
  have huxMem := memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    (huxCont.continuousOn (s := Icc 0 D))
  have hvMem := memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    (hvCont.continuousOn (s := Icc 0 D))
  have hWeak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ uFn uxFn 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (huCont.locallyIntegrable.locallyIntegrableOn _)
      (huxCont.locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ by simpa using (huDeriv x).hasFDerivAt.hasLineDerivAt 1
  let u₀ : H1Ioo D := TauCeti.W1p.mk (huMem.toLp uFn) (huxMem.toLp uxFn) <| by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun dir ↦ ?_
    have hsm := hWeak.smul_direction dir
    simp only [smul_eq_mul, mul_one] at hsm
    refine (hsm.congr_ae huMem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [huxMem.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]
  let v₀ : L2Ioo D := hvMem.toLp vFn
  let ϑ₀ : ℝ :=
    1 + deriv (backsteppingG D) D * c₀ * (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u₀ y) -
      ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v₀ y
  have hZ1 : sobolevBacksteppingZ D c₀ ϑ₀ u₀ v₀ = 1 := by
    rw [sobolevBacksteppingZ_apply]; dsimp only [ϑ₀]; ring
  have hCompat : IsCompatibleH1InitialData D c₀ KBar hD ϑ₀ u₀ v₀ := by
    rw [isCompatibleH1InitialData_iff, sobolevIdealControlLaw_apply, hZ1, mul_one]
    have hRepFn : TauCeti.W1p.intervalRepresentativeL hD u₀ =
        ⟨fun x : Icc (0 : ℝ) D ↦ uFn x.1, huCont.comp continuous_subtype_val⟩ := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
      simp only [u₀, TauCeti.W1p.value_mk]
      filter_upwards [huMem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with y hy hyI
      rw [hy]; simp [projIcc_of_mem hD.le (Ioo_subset_Icc_self hyI)]
    have hRep : TauCeti.W1p.intervalRepresentativeL hD u₀ ⟨D, right_mem_Icc.mpr hD.le⟩ = uFn D :=
      DFunLike.congr_fun hRepFn ⟨D, right_mem_Icc.mpr hD.le⟩
    have hVInt : (∫ y in Ioo (0 : ℝ) D, v₀ y) = ∫ y in (0 : ℝ)..D, vFn y := by
      rw [← intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
      dsimp only [v₀]; rw [intervalIntegral_zero_eq_setIntegral_Ioo hD.le, setIntegral_toLp_eq,
        ← intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
    rw [hRep, hVInt]; dsimp only [uFn]; rw [backsteppingGamma_self (by simpa [lam] using hDenom)]
  refine ⟨ϑ₀, u₀, v₀, hCompat, ?_⟩
  rw [sobolevEnergyOmega_apply]
  have hSumPos : 0 < ‖TauCeti.W1p.gradient u₀‖ ^ 2 + ‖v₀‖ ^ 2 := by
    by_contra hLe
    have hZ0 : ‖TauCeti.W1p.gradient u₀‖ ^ 2 = 0 ∧ ‖v₀‖ ^ 2 = 0 := by
      have ha : 0 ≤ ‖TauCeti.W1p.gradient u₀‖ ^ 2 := sq_nonneg _
      have hb : 0 ≤ ‖v₀‖ ^ 2 := sq_nonneg _
      exact ⟨by linarith, by linarith⟩
    have hV0_zero : v₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hZ0.2)
    have hUx_zero : TauCeti.W1p.gradient u₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hZ0.1)
    have hvFn_ae : vFn =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] 0 := by
      have hV0' : (hvMem.toLp vFn : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] (0 : L2Ioo D) := by
        change (v₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] (0 : L2Ioo D)
        rw [hV0_zero]
      filter_upwards [hvMem.coeFn_toLp,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) D)), hV0'] with y h1 h2 h3
      exact (h1.symm.trans (h3.trans h2))
    have huxFn_ae : uxFn =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] 0 := by
      have hG : TauCeti.W1p.gradient u₀ = huxMem.toLp uxFn := TauCeti.W1p.gradient_mk _ _ _
      have hU0' : (huxMem.toLp uxFn : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
          (0 : L2Ioo D) := by
        rw [← hG, hUx_zero]
      filter_upwards [huxMem.coeFn_toLp,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) D)), hU0'] with y h1 h2 h3
      exact (h1.symm.trans (h3.trans h2))
    have hy : D / 2 ∈ Ioo (0 : ℝ) D := ⟨half_pos hD, half_lt_self hD⟩
    set y : ℝ := D / 2
    have hv_zero_Ioo : ∀ z ∈ Ioo (0 : ℝ) D, vFn z = 0 := fun z hz ↦
      Measure.eqOn_of_ae_eq hvFn_ae hvCont.continuousOn continuousOn_const
        (by rw [interior_Ioo, closure_Ioo hD.ne]; exact Ioo_subset_Icc_self) hz
    have hux_zero_Ioo : ∀ z ∈ Ioo (0 : ℝ) D, uxFn z = 0 := fun z hz ↦
      Measure.eqOn_of_ae_eq huxFn_ae huxCont.continuousOn continuousOn_const
        (by rw [interior_Ioo, closure_Ioo hD.ne]; exact Ioo_subset_Icc_self) hz
    have hv0 : vFn y = 0 := hv_zero_Ioo y hy
    have hux0 : uxFn y = 0 := hux_zero_Ioo y hy
    have hGam0 : backsteppingGamma D c₀ KBar y = 0 := by
      dsimp only [vFn, uxFn] at hv0 hux0
      have hvNum : -lam * backsteppingGamma D c₀ KBar y -
          c₀ * deriv (backsteppingGamma D c₀ KBar) y = 0 := by
        simpa [h1c2] using (div_eq_zero_iff.mp hv0).resolve_right h1c2
      have huxNum : deriv (backsteppingGamma D c₀ KBar) y +
          c₀ * lam * backsteppingGamma D c₀ KBar y = 0 := by
        simpa [h1c2] using (div_eq_zero_iff.mp hux0).resolve_right h1c2
      have hComb : lam * (1 - c₀ ^ 2) * backsteppingGamma D c₀ KBar y = 0 := by
        linear_combination -(c₀ * huxNum + hvNum)
      have hLamPos := backsteppingLambda_pos hD hK
      exact (mul_eq_zero.mp hComb).resolve_left (mul_ne_zero hLamPos.ne' h1c2)
    have hGam'0 : deriv (backsteppingGamma D c₀ KBar) y = 0 := by
      dsimp only [uxFn] at hux0
      have huxNum : deriv (backsteppingGamma D c₀ KBar) y +
          c₀ * lam * backsteppingGamma D c₀ KBar y = 0 := by
        simpa [h1c2] using (div_eq_zero_iff.mp hux0).resolve_right h1c2
      rw [hGam0] at huxNum; linarith
    have hCombo := (gamma_deriv_pm_lam_mul (D := D) (c₀ := c₀) (KBar := KBar) (x := y) hc1).2
    rw [hGam0, hGam'0, mul_zero, add_zero] at hCombo
    have h00 : (-D * KBar) * (1 - c₀) * backsteppingGamma D c₀ KBar 0 *
        Real.exp ((-D * KBar) * y) = 0 := hCombo.symm
    have hLamPos := backsteppingLambda_pos hD hK
    have h1c : 1 - c₀ ≠ 0 := sub_ne_zero.mpr hc1.symm
    have hGamAt0 : backsteppingGamma D c₀ KBar 0 = 0 := by
      have := ((mul_eq_zero.mp h00).resolve_right (Real.exp_ne_zero _))
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hLamPos.ne' h1c)
    rw [backsteppingGamma_apply, backsteppingR_apply] at hGamAt0
    simp only [mul_zero, Real.exp_zero] at hGamAt0
    have hNum0 := (div_eq_zero_iff.mp hGamAt0).resolve_right (by simpa [lam] using hDenom)
    have h2 : (1 + (1 + c₀) / (1 - c₀) * 1) = 2 / (1 - c₀) := by field_simp [h1c]; ring
    rw [h2] at hNum0
    exact (mul_ne_zero hK.ne (div_ne_zero two_ne_zero h1c)) hNum0
  linarith [sq_nonneg ϑ₀]

end

end Papers.arxiv_2601_02607
