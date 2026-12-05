module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17878.RestartedAcg

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul

/-!
# Restarted ACG: Erratum 2 Counterexample and LASSO Non-Vacuity Witness

Explicit 1D counterexample disproving the printed `1 / 2` logarithmic coefficient in
`\label{prop:inner_to_outer}` (`\eqref{eq:bound}`), together with a nontrivial LASSO non-vacuity
witness for Algorithm 2 (`RestartedAcg.lean`), proved under standard Lean axioms.

## Main declarations

- `exists_counterexample_prop_inner_to_outer_unrepaired`: counterexample on `H = ℝ` showing
  `restartedAcgPrintedBound 2 1 100 (7 / 10) = 8` while `restartedAcgInnerStop` fails for every
  `1 ≤ j ≤ 8`.
- `exists_nontrivial_restartedAcg_witness`: nontrivial LASSO witness (`K = 3`, `w 0 ≠ xStar`)
  satisfying `IsRestartedAcgPrefix` and the outer convergence bound.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`), Subsection 5.1 & Appendix D.2.

## Formalization Notes

- Statement discrepancy in `\label{prop:inner_to_outer}` (`\eqref{eq:bound}`): the printed
  logarithmic coefficient `1 / 4 + (1 / 2) * √(2 * λ * (L_f - μ_f) / (1 + λ * μ_f))` is too
  small by a factor of `1 / 2` on the radical (witnessed in
  `exists_counterexample_prop_inner_to_outer_unrepaired` for `f x = x ^ 2`, `h = 0`, `L_f = 2`,
  `μ_f = 1`, `λ = 100`, `σ = 7 / 10`).
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### Erratum 2 counterexample and LASSO non-vacuity witness -/

section CounterexampleAndWitness

private lemma acgThetaStep_ce_eq (u : ℝ) :
    let g := restartedAcgSubSmooth (fun x : ℝ ↦ x ^ 2) 100 1
    let grad_g := restartedAcgSubGrad (fun x : ℝ ↦ 2 * x) 100 1
    ∀ j : ℕ, acgThetaStep g grad_g 0 1 (101 / 100) 1 j u =
      g u - 1 / 2 * (u - acgTildeX g grad_g 0 1 (101 / 100) 1 j) ^ 2 := by
  intro g grad_g j
  have hη : (Real.toNNReal (2 * (1 : ℝ) + 101 / 100)⁻¹ : ℝ) = 100 / 301 := by
    rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
  have hty : acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1) =
      (100 * acgTildeX g grad_g 0 1 (101 / 100) 1 j + 1) / 301 := by
    rw [acgTildeY_succ, TauCeti.proxGradStep_zero_regularizer, hη]
    simp only [grad_g, restartedAcgSubGrad_apply, smul_eq_mul]
    ring
  rw [acgThetaStep_apply, acgGamma_apply, acgU_succ, hty]
  simp only [Pi.zero_apply, add_zero, EReal.toReal_coe, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs, smul_eq_mul, g, grad_g, restartedAcgSubSmooth_apply,
    restartedAcgSubGrad_apply]
  ring

private lemma acgACum_mul_sub_acgTheta_mono (u : ℝ) :
    let g := restartedAcgSubSmooth (fun x : ℝ ↦ x ^ 2) 100 1
    let grad_g := restartedAcgSubGrad (fun x : ℝ ↦ 2 * x) 100 1
    ∀ j : ℕ,
      acgACum 1 (101 / 100) j * (g u - acgTheta g grad_g 0 1 (101 / 100) 1 j u) ≤
        acgACum 1 (101 / 100) (j + 1) *
          (g u - acgTheta g grad_g 0 1 (101 / 100) 1 (j + 1) u) := by
  intro g grad_g j
  have hA_pos : 0 < acgACum 1 (101 / 100) (j + 1) :=
    acgACum_succ_pos (L := 1) (μ := 101 / 100) one_pos (by norm_num) j
  have ha_nn : 0 ≤ acgA 1 (101 / 100) j := (acgA_pos (L := 1) (μ := 101 / 100) one_pos
    (by norm_num) j).le
  rw [acgTheta_succ_apply]
  simp only [mul_sub]
  rw [mul_div_cancel₀ _ hA_pos.ne', acgACum_succ, acgThetaStep_ce_eq]
  have hsq : 0 ≤ acgA 1 (101 / 100) j * (1 / 2 *
      (u - acgTildeX g grad_g 0 1 (101 / 100) 1 j) ^ 2) := by positivity
  linarith

private lemma acgStep_ce_scalars {A_lo A_hi t_lo t_hi sr_lo sr_hi a_lo a_hi A2_lo A2_hi t2_lo
    t2_hi A t a A2 t2 : ℝ}
    (hA_nn : 0 ≤ A_lo) (ht_nn : 0 ≤ t_lo) (hsr_nn : 0 ≤ sr_lo) (hsr_hi_nn : 0 ≤ sr_hi)
    (hA : A ∈ Icc A_lo A_hi) (ht : t ∈ Icc t_lo t_hi)
    (hsr_lo : sr_lo ^ 2 ≤ t_lo ^ 2 + 8 * t_lo * A_lo)
    (hsr_hi : t_hi ^ 2 + 8 * t_hi * A_hi ≤ sr_hi ^ 2)
    (ha_lo : a_lo ≤ (t_lo + sr_lo) / 4) (ha_hi : (t_hi + sr_hi) / 4 ≤ a_hi)
    (hA2_lo : A2_lo ≤ A_lo + a_lo) (hA2_hi : A_hi + a_hi ≤ A2_hi)
    (ht2_lo : t2_lo ≤ t_lo + (101 / 100) * a_lo) (ht2_hi : t_hi + (101 / 100) * a_hi ≤ t2_hi)
    (ha_eq : a = (t + Real.sqrt (t ^ 2 + 8 * t * A)) / 4)
    (hA2_eq : A2 = A + a) (ht2_eq : t2 = t + (101 / 100) * a) :
    a ∈ Icc a_lo a_hi ∧ A2 ∈ Icc A2_lo A2_hi ∧ t2 ∈ Icc t2_lo t2_hi := by
  subst ha_eq hA2_eq ht2_eq
  have ht_pos : 0 ≤ t := ht_nn.trans ht.1
  have hA_pos : 0 ≤ A := hA_nn.trans hA.1
  have hrad_lo : t_lo ^ 2 + 8 * t_lo * A_lo ≤ t ^ 2 + 8 * t * A := by nlinarith [ht.1, hA.1]
  have hrad_hi : t ^ 2 + 8 * t * A ≤ t_hi ^ 2 + 8 * t_hi * A_hi := by nlinarith [ht.2, hA.2]
  have hsr1 : sr_lo ≤ Real.sqrt (t ^ 2 + 8 * t * A) := by
    rw [← Real.sqrt_sq hsr_nn]; exact Real.sqrt_le_sqrt (hsr_lo.trans hrad_lo)
  have hsr2 : Real.sqrt (t ^ 2 + 8 * t * A) ≤ sr_hi :=
    Real.sqrt_le_iff.2 ⟨hsr_hi_nn, hrad_hi.trans hsr_hi⟩
  have ha_lo' : a_lo ≤ (t + Real.sqrt (t ^ 2 + 8 * t * A)) / 4 := by
    linarith only [ha_lo, ht.1, hsr1]
  have ha_hi' : (t + Real.sqrt (t ^ 2 + 8 * t * A)) / 4 ≤ a_hi := by
    linarith only [ha_hi, ht.2, hsr2]
  exact ⟨⟨ha_lo', ha_hi'⟩,
    ⟨by linarith only [hA2_lo, hA.1, ha_lo'], by linarith only [hA2_hi, hA.2, ha_hi']⟩,
    ⟨by linarith only [ht2_lo, ht.1, ha_lo'], by linarith only [ht2_hi, ht.2, ha_hi']⟩⟩

private lemma acgStep_ce_tx_ty_y2 {A_lo A_hi y_lo y_hi x_lo x_hi a_lo a_hi A2_lo A2_hi tx_lo tx_hi
    ty_lo ty_hi y2_lo y2_hi A y x a A2 tx ty y2 : ℝ}
    (hA_nn : 0 ≤ A_lo) (hy_nn : 0 ≤ y_lo) (ha_nn : 0 ≤ a_lo) (hA2_pos : 0 < A2_lo)
    (hA : A ∈ Icc A_lo A_hi) (hy : y ∈ Icc y_lo y_hi) (hx : x ∈ Icc x_lo x_hi)
    (ha_mem : a ∈ Icc a_lo a_hi) (hA2_mem : A2 ∈ Icc A2_lo A2_hi)
    (htx_lo : tx_lo ≤ min ((A_lo * y_lo + min (a_lo * x_lo) (a_hi * x_lo)) / A2_lo)
      ((A_lo * y_lo + min (a_lo * x_lo) (a_hi * x_lo)) / A2_hi))
    (htx_hi : max ((A_hi * y_hi + max (a_lo * x_hi) (a_hi * x_hi)) / A2_lo)
      ((A_hi * y_hi + max (a_lo * x_hi) (a_hi * x_hi)) / A2_hi) ≤ tx_hi)
    (hty_lo : ty_lo ≤ (100 * tx_lo + 1) / 301) (hty_hi : (100 * tx_hi + 1) / 301 ≤ ty_hi)
    (hy2_lo : y2_lo ≤ min y_lo ty_lo)
    (hy2_hi : max y_hi ty_hi ≤ y2_hi ∨
      (ty_hi ≤ y2_hi ∧ (1 : ℝ) / 201 ≤ y_lo ∧
        max ((ty_lo - 1 / 201) ^ 2) ((ty_hi - 1 / 201) ^ 2) < (y_lo - 1 / 201) ^ 2))
    (htx_eq : tx = (A / A2) * y + (a / A2) * x)
    (hty_eq : ty = (100 * tx + 1) / 301)
    (hy2_eq : y2 = if y ^ 2 + (200 : ℝ)⁻¹ * (y - 1) ^ 2 ≤
        ty ^ 2 + (200 : ℝ)⁻¹ * (ty - 1) ^ 2 then y else ty) :
    tx ∈ Icc tx_lo tx_hi ∧ ty ∈ Icc ty_lo ty_hi ∧ y2 ∈ Icc y2_lo y2_hi := by
  subst htx_eq hty_eq hy2_eq
  have hA2_pos' : 0 < A2 := lt_of_lt_of_le hA2_pos hA2_mem.1
  have h1 := hy_nn.trans hy.1; have h2 := hA_nn.trans hA.1
  have hAy_lo : A_lo * y_lo ≤ A * y := by nlinarith only [hA.1, hy.1, hy_nn, hA_nn]
  have hAy_hi : A * y ≤ A_hi * y_hi := by nlinarith only [hA.2, hy.2, h1, h2]
  have ha1 : 0 ≤ a := ha_nn.trans ha_mem.1
  have hax_lo : min (a_lo * x_lo) (a_hi * x_lo) ≤ a * x := by
    rcases le_or_gt 0 x_lo with hx0 | hx0
    · exact (min_le_left _ _).trans (by nlinarith only [ha_mem.1, hx.1, hx0, ha_nn])
    · exact (min_le_right _ _).trans (by nlinarith only [ha_mem.2, hx.1, ha1, hx0])
  have hax_hi : a * x ≤ max (a_lo * x_hi) (a_hi * x_hi) := by
    rcases le_or_gt 0 x_hi with hx0 | hx0
    · exact (by nlinarith only [ha_mem.2, hx.2, ha1, hx0] : a * x ≤ a_hi * x_hi).trans
        (le_max_right _ _)
    · exact (by nlinarith only [ha_mem.1, hx.2, ha_nn, hx0] : a * x ≤ a_lo * x_hi).trans
        (le_max_left _ _)
  have hnum_lo : A_lo * y_lo + min (a_lo * x_lo) (a_hi * x_lo) ≤ A * y + a * x := by
    linarith only [hAy_lo, hax_lo]
  have hnum_hi : A * y + a * x ≤ A_hi * y_hi + max (a_lo * x_hi) (a_hi * x_hi) := by
    linarith only [hAy_hi, hax_hi]
  have htx_eq' : (A / A2) * y + (a / A2) * x = (A * y + a * x) / A2 := by ring
  have htx_mem : (A / A2) * y + (a / A2) * x ∈ Icc tx_lo tx_hi := by
    rw [htx_eq']
    constructor
    · refine htx_lo.trans ?_
      rcases le_or_gt 0 (A_lo * y_lo + min (a_lo * x_lo) (a_hi * x_lo)) with hn | hn
      · exact (min_le_right _ _).trans (div_le_div₀ (hn.trans hnum_lo) hnum_lo hA2_pos' hA2_mem.2)
      · refine (min_le_left _ _).trans ?_
        calc (A_lo * y_lo + min (a_lo * x_lo) (a_hi * x_lo)) / A2_lo
            ≤ (A_lo * y_lo + min (a_lo * x_lo) (a_hi * x_lo)) / A2 :=
              (div_le_div_iff₀ hA2_pos hA2_pos').2 (by nlinarith only [hA2_mem.1, hn])
          _ ≤ (A * y + a * x) / A2 := div_le_div_of_nonneg_right hnum_lo hA2_pos'.le
    · refine le_trans ?_ htx_hi
      rcases le_or_gt 0 (A_hi * y_hi + max (a_lo * x_hi) (a_hi * x_hi)) with hn | hn
      · exact (div_le_div₀ hn hnum_hi hA2_pos hA2_mem.1).trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        have hA2_hi_pos : 0 < A2_hi := hA2_pos'.trans_le hA2_mem.2
        calc (A * y + a * x) / A2
            ≤ (A_hi * y_hi + max (a_lo * x_hi) (a_hi * x_hi)) / A2 :=
              div_le_div_of_nonneg_right hnum_hi hA2_pos'.le
          _ ≤ (A_hi * y_hi + max (a_lo * x_hi) (a_hi * x_hi)) / A2_hi :=
              (div_le_div_iff₀ hA2_pos' hA2_hi_pos).2 (by nlinarith only [hA2_mem.2, hn])
  have hty_mem : (100 * ((A / A2) * y + (a / A2) * x) + 1) / 301 ∈ Icc ty_lo ty_hi :=
    ⟨by linarith only [hty_lo, htx_mem.1], by linarith only [hty_hi, htx_mem.2]⟩
  set ty := (100 * ((A / A2) * y + (a / A2) * x) + 1) / 301
  have hy2_mem : (if y ^ 2 + (200 : ℝ)⁻¹ * (y - 1) ^ 2 ≤
      ty ^ 2 + (200 : ℝ)⁻¹ * (ty - 1) ^ 2 then y else ty) ∈ Icc y2_lo y2_hi := by
    rcases hy2_hi with hy2_hi | ⟨hty_ub, hy_low, hsq_lt⟩
    · split_ifs <;> refine ⟨hy2_lo.trans ?_, le_trans ?_ hy2_hi⟩
      · exact (min_le_left _ _).trans hy.1
      · exact hy.2.trans (le_max_left _ _)
      · exact (min_le_right _ _).trans hty_mem.1
      · exact hty_mem.2.trans (le_max_right _ _)
    · have hty_sq : (ty - 1 / 201) ^ 2 ≤
          max ((ty_lo - 1 / 201) ^ 2) ((ty_hi - 1 / 201) ^ 2) := by
        rcases le_or_gt ty (1 / 201) with htyc | htyc
        · refine le_trans ?_ (le_max_left _ _)
          have h1' : (0 : ℝ) ≤ 1 / 201 - ty := by linarith
          have h2' : 1 / 201 - ty ≤ 1 / 201 - ty_lo := by linarith [hty_mem.1]
          nlinarith
        · refine le_trans ?_ (le_max_right _ _)
          have h1' : (0 : ℝ) ≤ ty - 1 / 201 := by linarith
          have h2' : ty - 1 / 201 ≤ ty_hi - 1 / 201 := by linarith [hty_mem.2]
          nlinarith
      have hy_sq : (y_lo - 1 / 201) ^ 2 ≤ (y - 1 / 201) ^ 2 := by
        have h1' : (0 : ℝ) ≤ y_lo - 1 / 201 := by linarith
        have h2' : y_lo - 1 / 201 ≤ y - 1 / 201 := by linarith [hy.1]
        nlinarith
      have hnot : ¬ (y ^ 2 + (200 : ℝ)⁻¹ * (y - 1) ^ 2 ≤
          ty ^ 2 + (200 : ℝ)⁻¹ * (ty - 1) ^ 2) := by
        have hlt_sq : (ty - 1 / 201) ^ 2 < (y - 1 / 201) ^ 2 :=
          lt_of_le_of_lt hty_sq (lt_of_lt_of_le hsq_lt hy_sq)
        nlinarith
      simp only [hnot, ↓reduceIte]
      exact ⟨(hy2_lo.trans (min_le_right _ _)).trans hty_mem.1, hty_mem.2.trans hty_ub⟩
  exact ⟨htx_mem, hty_mem, hy2_mem⟩

private lemma acgStep_ce_x2 {A_lo A_hi y_lo y_hi a_lo a_hi A2_lo A2_hi ty_lo ty_hi x2_lo x2_hi
    A y a A2 ty : ℝ}
    (hA_nn : 0 ≤ A_lo) (hy_nn : 0 ≤ y_lo) (ha_nn : 0 ≤ a_lo) (hA2_pos : 0 < A2_lo)
    (hty_nn : 0 ≤ ty_lo) (hd_pos : 0 < A2_lo * (101 / 100) + 1)
    (hA : A ∈ Icc A_lo A_hi) (hy : y ∈ Icc y_lo y_hi)
    (ha_mem : a ∈ Icc a_lo a_hi) (hA2_mem : A2 ∈ Icc A2_lo A2_hi) (hty_mem : ty ∈ Icc ty_lo ty_hi)
    (hx2_lo : x2_lo ≤ min (((301 / 100) * a_lo * ty_lo - 2 * A_hi * a_hi * y_hi / A2_lo) /
      (A2_lo * (101 / 100) + 1)) (((301 / 100) * a_lo * ty_lo -
        2 * A_hi * a_hi * y_hi / A2_lo) / (A2_hi * (101 / 100) + 1)))
    (hx2_hi : max (((301 / 100) * a_hi * ty_hi - 2 * A_lo * a_lo * y_lo / A2_hi) /
      (A2_lo * (101 / 100) + 1)) (((301 / 100) * a_hi * ty_hi -
        2 * A_lo * a_lo * y_lo / A2_hi) / (A2_hi * (101 / 100) + 1)) ≤ x2_hi) :
    (A2 * (101 / 100) + 1)⁻¹ * ((301 / 100) * a * ty - 2 * A * a / A2 * y) ∈ Icc x2_lo x2_hi := by
  have hA2_pos' : 0 < A2 := lt_of_lt_of_le hA2_pos hA2_mem.1
  have hA_nn' : 0 ≤ A := hA_nn.trans hA.1
  have ha_nn' : 0 ≤ a := ha_nn.trans ha_mem.1
  have hy_nn' : 0 ≤ y := hy_nn.trans hy.1
  have hty_nn' : 0 ≤ ty := hty_nn.trans hty_mem.1
  have h1 : (301 / 100) * a_lo * ty_lo ≤ (301 / 100) * a * ty := by
    nlinarith only [ha_mem.1, hty_mem.1, ha_nn, hty_nn]
  have h2 : (301 / 100) * a * ty ≤ (301 / 100) * a_hi * ty_hi := by
    nlinarith only [ha_mem.2, hty_mem.2, ha_nn', hty_nn']
  have hAa_hi : A * a ≤ A_hi * a_hi := mul_le_mul hA.2 ha_mem.2 ha_nn' (hA_nn'.trans hA.2)
  have hAay_hi : 2 * A * a * y ≤ 2 * A_hi * a_hi * y_hi := by
    rw [show 2 * A * a * y = (2 * (A * a)) * y by ring,
      show 2 * A_hi * a_hi * y_hi = (2 * (A_hi * a_hi)) * y_hi by ring]
    exact mul_le_mul (by linarith only [hAa_hi]) hy.2 hy_nn'
      (by nlinarith only [hAa_hi, hA_nn', ha_nn'])
  have hAa_lo : A_lo * a_lo ≤ A * a := mul_le_mul hA.1 ha_mem.1 ha_nn hA_nn'
  have hAay_lo : 2 * A_lo * a_lo * y_lo ≤ 2 * A * a * y := by
    rw [show 2 * A_lo * a_lo * y_lo = (2 * (A_lo * a_lo)) * y_lo by ring,
      show 2 * A * a * y = (2 * (A * a)) * y by ring]
    exact mul_le_mul (by linarith only [hAa_lo]) hy.1 hy_nn (by positivity)
  have h3 : 2 * A * a * y / A2 ≤ 2 * A_hi * a_hi * y_hi / A2_lo :=
    div_le_div₀ ((by positivity : 0 ≤ 2 * A * a * y).trans hAay_hi) hAay_hi hA2_pos hA2_mem.1
  have h4 : 2 * A_lo * a_lo * y_lo / A2_hi ≤ 2 * A * a * y / A2 :=
    div_le_div₀ (by positivity) hAay_lo hA2_pos' hA2_mem.2
  have hnum_lo : (301 / 100) * a_lo * ty_lo - 2 * A_hi * a_hi * y_hi / A2_lo ≤
      (301 / 100) * a * ty - 2 * A * a / A2 * y := by
    rw [show 2 * A * a / A2 * y = 2 * A * a * y / A2 by ring]; linarith only [h1, h3]
  have hnum_hi : (301 / 100) * a * ty - 2 * A * a / A2 * y ≤
      (301 / 100) * a_hi * ty_hi - 2 * A_lo * a_lo * y_lo / A2_hi := by
    rw [show 2 * A * a / A2 * y = 2 * A * a * y / A2 by ring]; linarith only [h2, h4]
  have hden_lo : A2_lo * (101 / 100) + 1 ≤ A2 * (101 / 100) + 1 := by linarith only [hA2_mem.1]
  have hden_hi : A2 * (101 / 100) + 1 ≤ A2_hi * (101 / 100) + 1 := by linarith only [hA2_mem.2]
  have hden_pos : 0 < A2 * (101 / 100) + 1 := by linarith only [hd_pos, hden_lo]
  rw [inv_mul_eq_div]
  constructor
  · refine hx2_lo.trans ?_
    rcases le_or_gt 0 ((301 / 100) * a_lo * ty_lo - 2 * A_hi * a_hi * y_hi / A2_lo) with hn | hn
    · exact (min_le_right _ _).trans (div_le_div₀ (hn.trans hnum_lo) hnum_lo hden_pos hden_hi)
    · refine (min_le_left _ _).trans ?_
      calc ((301 / 100) * a_lo * ty_lo - 2 * A_hi * a_hi * y_hi / A2_lo) /
            (A2_lo * (101 / 100) + 1)
          ≤ ((301 / 100) * a_lo * ty_lo - 2 * A_hi * a_hi * y_hi / A2_lo) /
              (A2 * (101 / 100) + 1) :=
            (div_le_div_iff₀ hd_pos hden_pos).2 (by nlinarith only [hden_lo, hn])
        _ ≤ ((301 / 100) * a * ty - 2 * A * a / A2 * y) / (A2 * (101 / 100) + 1) :=
            div_le_div_of_nonneg_right hnum_lo hden_pos.le
  · refine le_trans ?_ hx2_hi
    rcases le_or_gt 0 ((301 / 100) * a_hi * ty_hi - 2 * A_lo * a_lo * y_lo / A2_hi) with hn | hn
    · exact (div_le_div₀ hn hnum_hi hd_pos hden_lo).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have hden_hi_pos : 0 < A2_hi * (101 / 100) + 1 := hden_pos.trans_le hden_hi
      calc ((301 / 100) * a * ty - 2 * A * a / A2 * y) / (A2 * (101 / 100) + 1)
          ≤ ((301 / 100) * a_hi * ty_hi - 2 * A_lo * a_lo * y_lo / A2_hi) /
              (A2 * (101 / 100) + 1) := div_le_div_of_nonneg_right hnum_hi hden_pos.le
        _ ≤ ((301 / 100) * a_hi * ty_hi - 2 * A_lo * a_lo * y_lo / A2_hi) /
              (A2_hi * (101 / 100) + 1) :=
            (div_le_div_iff₀ hden_pos hden_hi_pos).2 (by nlinarith only [hden_hi, hn])

private lemma acgStep_ce_bounds {A_lo A_hi t_lo t_hi y_lo y_hi x_lo x_hi : ℝ}
    {sr_lo sr_hi a_lo a_hi A2_lo A2_hi t2_lo t2_hi tx_lo tx_hi ty_lo ty_hi y2_lo y2_hi
      x2_lo x2_hi : ℝ}
    {A t y x a A2 t2 tx ty y2 x2 : ℝ}
    (hA_nn : 0 ≤ A_lo) (ht_nn : 0 ≤ t_lo) (hy_nn : 0 ≤ y_lo)
    (hsr_nn : 0 ≤ sr_lo) (hsr_hi_nn : 0 ≤ sr_hi) (ha_nn : 0 ≤ a_lo) (hA2_pos : 0 < A2_lo)
    (hty_nn : 0 ≤ ty_lo) (hd_pos : 0 < A2_lo * (101 / 100) + 1)
    (hA : A ∈ Icc A_lo A_hi) (ht : t ∈ Icc t_lo t_hi)
    (hy : y ∈ Icc y_lo y_hi) (hx : x ∈ Icc x_lo x_hi)
    (hsr_lo : sr_lo ^ 2 ≤ t_lo ^ 2 + 8 * t_lo * A_lo)
    (hsr_hi : t_hi ^ 2 + 8 * t_hi * A_hi ≤ sr_hi ^ 2)
    (ha_lo : a_lo ≤ (t_lo + sr_lo) / 4) (ha_hi : (t_hi + sr_hi) / 4 ≤ a_hi)
    (hA2_lo : A2_lo ≤ A_lo + a_lo) (hA2_hi : A_hi + a_hi ≤ A2_hi)
    (ht2_lo : t2_lo ≤ t_lo + (101 / 100) * a_lo) (ht2_hi : t_hi + (101 / 100) * a_hi ≤ t2_hi)
    (htx_lo : tx_lo ≤ min ((A_lo * y_lo + min (a_lo * x_lo) (a_hi * x_lo)) / A2_lo)
      ((A_lo * y_lo + min (a_lo * x_lo) (a_hi * x_lo)) / A2_hi))
    (htx_hi : max ((A_hi * y_hi + max (a_lo * x_hi) (a_hi * x_hi)) / A2_lo)
      ((A_hi * y_hi + max (a_lo * x_hi) (a_hi * x_hi)) / A2_hi) ≤ tx_hi)
    (hty_lo : ty_lo ≤ (100 * tx_lo + 1) / 301) (hty_hi : (100 * tx_hi + 1) / 301 ≤ ty_hi)
    (hy2_lo : y2_lo ≤ min y_lo ty_lo)
    (hy2_hi : max y_hi ty_hi ≤ y2_hi ∨
      (ty_hi ≤ y2_hi ∧ (1 : ℝ) / 201 ≤ y_lo ∧
        max ((ty_lo - 1 / 201) ^ 2) ((ty_hi - 1 / 201) ^ 2) < (y_lo - 1 / 201) ^ 2))
    (hx2_lo : x2_lo ≤ min (((301 / 100) * a_lo * ty_lo - 2 * A_hi * a_hi * y_hi / A2_lo) /
      (A2_lo * (101 / 100) + 1)) (((301 / 100) * a_lo * ty_lo -
        2 * A_hi * a_hi * y_hi / A2_lo) / (A2_hi * (101 / 100) + 1)))
    (hx2_hi : max (((301 / 100) * a_hi * ty_hi - 2 * A_lo * a_lo * y_lo / A2_hi) /
      (A2_lo * (101 / 100) + 1)) (((301 / 100) * a_hi * ty_hi -
        2 * A_lo * a_lo * y_lo / A2_hi) / (A2_hi * (101 / 100) + 1)) ≤ x2_hi)
    (hrec : a = (t + Real.sqrt (t ^ 2 + 8 * t * A)) / 4 ∧ A2 = A + a ∧
      t2 = t + (101 / 100) * a ∧ tx = (A / A2) * y + (a / A2) * x ∧
      ty = (100 * tx + 1) / 301 ∧
      y2 = (if y ^ 2 + (200 : ℝ)⁻¹ * (y - 1) ^ 2 ≤
          ty ^ 2 + (200 : ℝ)⁻¹ * (ty - 1) ^ 2 then y else ty) ∧
      x2 = (A2 * (101 / 100) + 1)⁻¹ * ((301 / 100) * a * ty - 2 * A * a / A2 * y)) :
    a ∈ Icc a_lo a_hi ∧ A2 ∈ Icc A2_lo A2_hi ∧ t2 ∈ Icc t2_lo t2_hi ∧
      tx ∈ Icc tx_lo tx_hi ∧ ty ∈ Icc ty_lo ty_hi ∧ y2 ∈ Icc y2_lo y2_hi ∧
      x2 ∈ Icc x2_lo x2_hi := by
  rcases hrec with ⟨ha_eq, hA2_eq, ht2_eq, htx_eq, hty_eq, hy2_eq, hx2_eq⟩
  obtain ⟨ha_mem, hA2_mem, ht2_mem⟩ :=
    acgStep_ce_scalars hA_nn ht_nn hsr_nn hsr_hi_nn hA ht hsr_lo hsr_hi ha_lo ha_hi
      hA2_lo hA2_hi ht2_lo ht2_hi ha_eq hA2_eq ht2_eq
  obtain ⟨htx_mem, hty_mem, hy2_mem⟩ :=
    acgStep_ce_tx_ty_y2 hA_nn hy_nn ha_nn hA2_pos hA hy hx ha_mem hA2_mem htx_lo htx_hi
      hty_lo hty_hi hy2_lo hy2_hi htx_eq hty_eq hy2_eq
  have hx2_mem : x2 ∈ Icc x2_lo x2_hi := by
    rw [hx2_eq]
    exact acgStep_ce_x2 hA_nn hy_nn ha_nn hA2_pos hty_nn hd_pos hA hy ha_mem hA2_mem hty_mem
      hx2_lo hx2_hi
  exact ⟨ha_mem, hA2_mem, ht2_mem, htx_mem, hty_mem, hy2_mem, hx2_mem⟩

private lemma ce_not_innerStop_of_bounds {A_lo A_hi y_lo y_hi x_lo x_hi d : ℝ} {m : ℕ}
    (hh : IsClosedProperConvex (0 : ℝ → EReal))
    (hf_sc : StrongConvexOn univ (1 : ℝ) (fun x : ℝ ↦ x ^ 2))
    (hf_lip : TauCeti.HasLipschitzGrad 2 (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x))
    (hA_lo : 0 < A_lo) (hy_lo : 0 ≤ y_lo) (hy_hi : y_hi ≤ 1) (hx_hi : x_hi ≤ 1)
    (hd_lo : 1 / 201 - d ≤ x_lo) (hd_hi : x_hi ≤ 1 / 201 + d)
    (hA : acgACum 1 (101 / 100) (m + 1) ∈ Icc A_lo A_hi)
    (hy : acgY (restartedAcgSubSmooth (fun x : ℝ ↦ x ^ 2) 100 1)
      (restartedAcgSubGrad (fun x : ℝ ↦ 2 * x) 100 1) 0 1 (101 / 100) 1 (m + 1) ∈ Icc y_lo y_hi)
    (hx : acgX (restartedAcgSubSmooth (fun x : ℝ ↦ x ^ 2) 100 1)
      (restartedAcgSubGrad (fun x : ℝ ↦ 2 * x) 100 1) 0 1 (101 / 100) 1 (m + 1) ∈ Icc x_lo x_hi)
    (hdom : (7 / 10 : ℝ) < (100 / A_hi * (1 - x_hi)) ^ 2 - 201 * d ^ 2) :
    ¬ restartedAcgInnerStop (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x) 0 2 1 100 (7 / 10) 1
      (m + 1) := by
  intro hstop
  rw [restartedAcgInnerStop_iff] at hstop
  obtain ⟨_, hstop⟩ := hstop
  set g := restartedAcgSubSmooth (fun x : ℝ ↦ x ^ 2) 100 1
  set grad_g := restartedAcgSubGrad (fun x : ℝ ↦ 2 * x) 100 1
  change ‖(100 : ℝ) • acgS g grad_g 0 (2 - 1) (1 + (100 : ℝ)⁻¹) 1 (m + 1)‖ ^ 2 +
      2 * 100 * (TauCeti.compositeObj g 0 (acgY g grad_g 0 (2 - 1) (1 + (100 : ℝ)⁻¹) 1 (m + 1)) -
        acgTheta g grad_g 0 (2 - 1) (1 + (100 : ℝ)⁻¹) 1 (m + 1)
          (acgX g grad_g 0 (2 - 1) (1 + (100 : ℝ)⁻¹) 1 (m + 1))) ≤
    (7 / 10 : ℝ) * ‖acgY g grad_g 0 (2 - 1) (1 + (100 : ℝ)⁻¹) 1 (m + 1) - 1‖ ^ 2 at hstop
  rw [show (2 - 1 : ℝ) = 1 by norm_num, show (1 + (100 : ℝ)⁻¹ : ℝ) = 101 / 100 by norm_num] at hstop
  set A := acgACum 1 (101 / 100) (m + 1)
  set y := acgY g grad_g 0 1 (101 / 100) 1 (m + 1)
  set x := acgX g grad_g 0 1 (101 / 100) 1 (m + 1)
  have hA_pos : 0 < A := lt_of_lt_of_le hA_lo hA.1
  have hA_hi_pos : 0 < A_hi := lt_of_lt_of_le hA_pos hA.2
  have hg_eq : ∀ u : ℝ, g u = u ^ 2 + (200 : ℝ)⁻¹ * (u - 1) ^ 2 := fun u ↦ by
    simp only [g, restartedAcgSubSmooth_apply, Real.norm_eq_abs, sq_abs]; ring
  have hg_sc : StrongConvexOn univ (101 / 100 : ℝ) g := by
    have h1 := strongConvexOn_restartedAcgSubSmooth (lam := 100) (1 : ℝ) hf_sc
    rwa [show (1 + (100 : ℝ)⁻¹ : ℝ) = 101 / 100 by norm_num] at h1
  have hg_lip : TauCeti.HasLipschitzGrad (1 + 101 / 100) g grad_g := by
    have h1 := hasLipschitzGrad_restartedAcgSubSmooth (μ_f := 1) (lam := 100) (1 : ℝ) hf_lip
      (by norm_num)
    rwa [show (2 - 1 : ℝ) + (1 + (100 : ℝ)⁻¹) = 1 + 101 / 100 by norm_num] at h1
  have hΘ_le : acgTheta g grad_g 0 1 (101 / 100) 1 (m + 1) x ≤ g x := by
    have h1 := acgTheta_succ_le (x₀ := (1 : ℝ)) hh one_pos (by norm_num) hg_sc hg_lip
      (EReal.coe_ne_top 0) m (EReal.coe_ne_top 0) (u := x)
    simpa [TauCeti.compositeObj_def] using h1
  have hgy_ge : (1 / 201 : ℝ) ≤ g y := by
    rw [hg_eq]; nlinarith [sq_nonneg (y - 1 / 201)]
  have hgx_le : g x ≤ 1 / 201 + 201 / 200 * d ^ 2 := by
    rw [hg_eq]
    have hd_sq : (x - 1 / 201) ^ 2 ≤ d ^ 2 := by nlinarith [hx.1, hx.2, hd_lo, hd_hi]
    nlinarith [show x ^ 2 + 200⁻¹ * (x - 1) ^ 2 =
      1 / 201 + 201 / 200 * (x - 1 / 201) ^ 2 by ring]
  have hgap_lb : -201 * d ^ 2 ≤
      2 * 100 * (TauCeti.compositeObj g (0 : ℝ → EReal) y -
        acgTheta g grad_g 0 1 (101 / 100) 1 (m + 1) x) := by
    have hcomp : TauCeti.compositeObj g (0 : ℝ → EReal) y = g y := by
      simp [TauCeti.compositeObj_def]
    rw [hcomp]
    linarith only [hΘ_le, hgy_ge, hgx_le]
  have hs_lb : (100 / A_hi * (1 - x_hi)) ^ 2 ≤
      ‖(100 : ℝ) • acgS g grad_g 0 1 (101 / 100) 1 (m + 1)‖ ^ 2 := by
    rw [acgS_def, smul_smul, norm_smul,
      show acgACum 1 (101 / 100) (m + 1) = A from rfl,
      show acgX g grad_g 0 1 (101 / 100) 1 (m + 1) = x from rfl,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 hA_pos.le)),
      Real.norm_eq_abs, ← div_eq_mul_inv]
    have h1x : 1 - x_hi ≤ |1 - x| := by
      rw [abs_of_nonneg (by linarith [hx.2, hx_hi])]; linarith only [hx.2]
    have hnorm : 100 / A_hi * (1 - x_hi) ≤ 100 / A * |1 - x| :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hA_pos hA.2) h1x (by linarith)
        (by positivity)
    exact pow_le_pow_left₀ (by positivity) hnorm 2
  have hrhs_ub : (7 / 10 : ℝ) * ‖y - 1‖ ^ 2 ≤ 7 / 10 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [hy.1, hy.2, hy_lo, hy_hi]
  linarith only [hstop, hgap_lb, hs_lb, hrhs_ub, hdom]

/-- Counterexample to the unrepaired logarithmic bound in `\label{prop:inner_to_outer}`
(`\eqref{eq:bound}`): on `H = ℝ` with `f x = x ^ 2` (`L_f = 2`, `μ_f = 1`), `h = 0`, `tv = 1`,
`lam = 100`, and `σ = 7 / 10`, all standing assumptions hold and `restartedAcgPrintedBound`
evaluates to `8`, yet `restartedAcgInnerStop` fails for every `1 ≤ j ≤ 8`. -/
theorem exists_counterexample_prop_inner_to_outer_unrepaired :
    ∃ (f grad_f : ℝ → ℝ) (h : ℝ → EReal) (L_f μ_f lam σ tv : ℝ),
      IsClosedProperConvex h ∧ 0 < L_f ∧ 0 ≤ μ_f ∧ 2 * μ_f ≤ L_f ∧
      StrongConvexOn univ μ_f f ∧ TauCeti.HasLipschitzGrad L_f f grad_f ∧
      (L_f - μ_f)⁻¹ ≤ lam ∧ 0 < σ ∧ σ < 1 ∧ h tv ≠ ⊤ ∧
      restartedAcgPrintedBound L_f μ_f lam σ = 8 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ restartedAcgPrintedBound L_f μ_f lam σ →
        ¬ restartedAcgInnerStop f grad_f h L_f μ_f lam σ tv j := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let grad_f : ℝ → ℝ := fun x ↦ 2 * x
  let h : ℝ → EReal := 0
  have hh : IsClosedProperConvex h :=
    isClosedProperConvex_coe (convexOn_const 0 convex_univ) continuous_const
  have hf_sc : StrongConvexOn univ (1 : ℝ) f := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun x : ℝ ↦ x ^ 2 - 1 / 2 * ‖x‖ ^ 2) = fun x ↦ 1 / 2 * x ^ 2 := by
      ext x; simp [Real.norm_eq_abs, sq_abs]; ring
    rw [heq]
    exact (Even.convexOn_pow (by decide : Even 2)).smul (by norm_num)
  have hf_lip : TauCeti.HasLipschitzGrad 2 f grad_f := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · refine ((hasDerivAt_id' x).pow 2).hasFDerivAt.congr_fderiv ?_
      ext; simp [grad_f, RCLike.inner_apply, conj_trivial]
    · simp only [grad_f, Real.norm_eq_abs]
      rw [show (2 * x - 2 * y : ℝ) = 2 * (x - y) by ring, abs_mul, abs_of_pos (by norm_num)]
  have hbound : restartedAcgPrintedBound 2 1 100 (7 / 10) = 8 := by
    rw [restartedAcgPrintedBound_def]
    have hM : (10 * (7 / 10 : ℝ)⁻¹ * 100 * (2 - 1)) = 10000 / 7 := by norm_num
    have hrad : (2 * (100 : ℝ) * (2 - 1) / (1 + 100 * 1)) = 200 / 101 := by norm_num
    rw [hM, hrad]
    have hsq_lo : (1407 / 1000 : ℝ) < Real.sqrt (200 / 101) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsq_hi : Real.sqrt (200 / 101) < 1408 / 1000 :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hlog_lo : (7 : ℝ) < Real.log (10000 / 7) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      calc Real.exp 7 = Real.exp (((7 : ℕ) : ℝ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 7 := Real.exp_nat_mul 1 7
        _ < (2.7182818286 : ℝ) ^ 7 := by gcongr; exact Real.exp_one_lt_d9
        _ < 10000 / 7 := by norm_num
    have hlog_hi : Real.log (10000 / 7) < 22 / 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hpow : (10000 / 7 : ℝ) ^ 3 < (Real.exp (22 / 3)) ^ 3 := by
        have hexp : (Real.exp (22 / 3)) ^ 3 = (Real.exp 1) ^ 22 := by
          rw [← Real.exp_nat_mul, show (3 : ℕ) * (22 / 3 : ℝ) = ((22 : ℕ) : ℝ) * 1 by norm_num,
            Real.exp_nat_mul]
        rw [hexp]
        calc (10000 / 7 : ℝ) ^ 3 < (2.7182818283 : ℝ) ^ 22 := by norm_num
          _ < (Real.exp 1) ^ 22 := by gcongr; exact Real.exp_one_gt_d9
      exact lt_of_pow_lt_pow_left₀ 3 (Real.exp_pos _).le hpow
    have h1 : (6 : ℝ) < (1 / 4 + 1 / 2 * Real.sqrt (200 / 101)) * Real.log (10000 / 7) := by
      have hm := mul_lt_mul' (by linarith : (1 / 4 + 1 / 2 * (1407 / 1000) : ℝ) ≤
          1 / 4 + 1 / 2 * Real.sqrt (200 / 101)) hlog_lo (by norm_num) (by positivity)
      linarith
    have h2 : (1 / 4 + 1 / 2 * Real.sqrt (200 / 101)) * Real.log (10000 / 7) < 7 := by
      have hm := mul_lt_mul'' (by linarith : (1 / 4 + 1 / 2 * Real.sqrt (200 / 101)) <
          1 / 4 + 1 / 2 * (1408 / 1000)) hlog_hi (by positivity) (Real.log_nonneg (by norm_num))
      linarith
    have h3 : (7 : ℝ) ≤ 2 * Real.sqrt (10000 / 7) := by
      have : (7 / 2 : ℝ) < Real.sqrt (10000 / 7) := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    have hmin : min (2 * Real.sqrt (10000 / 7))
        ((1 / 4 + 1 / 2 * Real.sqrt (200 / 101)) * Real.log (10000 / 7)) =
        (1 / 4 + 1 / 2 * Real.sqrt (200 / 101)) * Real.log (10000 / 7) :=
      min_eq_right (h2.le.trans h3)
    rw [hmin]
    have hceil : Nat.ceil ((1 / 4 + 1 / 2 * Real.sqrt (200 / 101)) * Real.log (10000 / 7)) = 7 :=
      Nat.ceil_eq_iff (by norm_num) |>.2 ⟨by linarith only [h1], h2.le⟩
    omega
  refine ⟨f, grad_f, h, 2, 1, 100, 7 / 10, 1, hh, by norm_num, by norm_num, by norm_num,
    hf_sc, hf_lip, by norm_num, by norm_num, by norm_num, EReal.coe_ne_top 0, hbound, ?_⟩
  rw [hbound]
  intro j hj1 hj8
  set g := restartedAcgSubSmooth f 100 1
  set grad_g := restartedAcgSubGrad grad_f 100 1
  have hg_eq : ∀ u : ℝ, g u = u ^ 2 + (200 : ℝ)⁻¹ * (u - 1) ^ 2 := fun u ↦ by
    simp only [g, restartedAcgSubSmooth_apply, f, Real.norm_eq_abs, sq_abs]; ring
  have hstep_rec : ∀ j : ℕ,
      acgA 1 (101 / 100) j = (acgTau 1 (101 / 100) j +
          Real.sqrt (acgTau 1 (101 / 100) j ^ 2 +
            8 * acgTau 1 (101 / 100) j * acgACum 1 (101 / 100) j)) / 4 ∧
        acgACum 1 (101 / 100) (j + 1) = acgACum 1 (101 / 100) j + acgA 1 (101 / 100) j ∧
        acgTau 1 (101 / 100) (j + 1) =
          acgTau 1 (101 / 100) j + (101 / 100) * acgA 1 (101 / 100) j ∧
        acgTildeX g grad_g 0 1 (101 / 100) 1 j =
          (acgACum 1 (101 / 100) j / acgACum 1 (101 / 100) (j + 1)) *
            acgY g grad_g 0 1 (101 / 100) 1 j +
          (acgA 1 (101 / 100) j / acgACum 1 (101 / 100) (j + 1)) *
            acgX g grad_g 0 1 (101 / 100) 1 j ∧
        acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1) =
          (100 * acgTildeX g grad_g 0 1 (101 / 100) 1 j + 1) / 301 ∧
        acgY g grad_g 0 1 (101 / 100) 1 (j + 1) =
          (if (acgY g grad_g 0 1 (101 / 100) 1 j) ^ 2 +
                (200 : ℝ)⁻¹ * (acgY g grad_g 0 1 (101 / 100) 1 j - 1) ^ 2 ≤
              (acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1)) ^ 2 +
                (200 : ℝ)⁻¹ * (acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1) - 1) ^ 2 then
              acgY g grad_g 0 1 (101 / 100) 1 j
            else acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1)) ∧
        acgX g grad_g 0 1 (101 / 100) 1 (j + 1) =
          (acgACum 1 (101 / 100) (j + 1) * (101 / 100) + 1)⁻¹ *
            ((301 / 100) * acgA 1 (101 / 100) j *
                acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1) -
              2 * acgACum 1 (101 / 100) j * acgA 1 (101 / 100) j /
                acgACum 1 (101 / 100) (j + 1) * acgY g grad_g 0 1 (101 / 100) 1 j) := by
    intro j
    have ha : acgA 1 (101 / 100) j = (acgTau 1 (101 / 100) j +
        Real.sqrt (acgTau 1 (101 / 100) j ^ 2 + 8 * acgTau 1 (101 / 100) j *
          acgACum 1 (101 / 100) j)) / 4 := by
      rw [acgA_def]; ring_nf
    have htx : acgTildeX g grad_g 0 1 (101 / 100) 1 j =
        (acgACum 1 (101 / 100) j / acgACum 1 (101 / 100) (j + 1)) *
          acgY g grad_g 0 1 (101 / 100) 1 j +
        (acgA 1 (101 / 100) j / acgACum 1 (101 / 100) (j + 1)) *
          acgX g grad_g 0 1 (101 / 100) 1 j := by
      rw [acgTildeX_def, acgMix_def, smul_eq_mul, smul_eq_mul]
    have hη : (Real.toNNReal (2 * (1 : ℝ) + 101 / 100)⁻¹ : ℝ) = 100 / 301 := by
      rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
    have hty : acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1) =
        (100 * acgTildeX g grad_g 0 1 (101 / 100) 1 j + 1) / 301 := by
      rw [acgTildeY_succ, TauCeti.proxGradStep_zero_regularizer, hη]
      simp only [grad_g, restartedAcgSubGrad_apply, smul_eq_mul]; ring
    have hy : acgY g grad_g 0 1 (101 / 100) 1 (j + 1) =
        if (acgY g grad_g 0 1 (101 / 100) 1 j) ^ 2 +
            (200 : ℝ)⁻¹ * (acgY g grad_g 0 1 (101 / 100) 1 j - 1) ^ 2 ≤
          (acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1)) ^ 2 +
            (200 : ℝ)⁻¹ * (acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1) - 1) ^ 2 then
          acgY g grad_g 0 1 (101 / 100) 1 j
        else acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1) := by
      rw [acgY_succ]
      simp only [TauCeti.erealCompositeObj_def, Pi.zero_apply, add_zero, EReal.coe_le_coe_iff,
        hg_eq]
    have hx : acgX g grad_g 0 1 (101 / 100) 1 (j + 1) =
        (acgACum 1 (101 / 100) (j + 1) * (101 / 100) + 1)⁻¹ *
          ((301 / 100) * acgA 1 (101 / 100) j *
              acgTildeY g grad_g 0 1 (101 / 100) 1 (j + 1) -
            2 * acgACum 1 (101 / 100) j * acgA 1 (101 / 100) j /
              acgACum 1 (101 / 100) (j + 1) * acgY g grad_g 0 1 (101 / 100) 1 j) := by
      rw [acgX_succ, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring_nf
    exact ⟨ha, acgACum_succ _ _ j, acgTau_succ _ _ j, htx, hty, hy, hx⟩
  -- Propagate verified `1 / 10000` rational intervals across steps `j = 0..7`
  have h0A : acgACum 1 (101 / 100) 0 ∈ Icc (0 : ℝ) 0 := by simp
  have h0t : acgTau 1 (101 / 100) 0 ∈ Icc (1 : ℝ) 1 := by simp
  have h0y : acgY g grad_g 0 1 (101 / 100) 1 0 ∈ Icc (1 : ℝ) 1 := by simp
  have h0x : acgX g grad_g 0 1 (101 / 100) 1 0 ∈ Icc (1 : ℝ) 1 := by simp
  obtain ⟨ha0, hA1, ht1, htx0, hty1, hy1, hx1⟩ :=
    acgStep_ce_bounds (A_lo := 0) (A_hi := 0) (t_lo := 1) (t_hi := 1) (y_lo := 1)
      (y_hi := 1) (x_lo := 1) (x_hi := 1) (sr_lo := 1) (sr_hi := 1) (a_lo := 1 / 2)
      (a_hi := 1 / 2) (A2_lo := 1 / 2) (A2_hi := 1 / 2) (t2_lo := 301 / 200) (t2_hi := 301 / 200)
      (tx_lo := 1) (tx_hi := 1) (ty_lo := 671 / 2000) (ty_hi := 839 / 2500)
      (y2_lo := 671 / 2000) (y2_hi := 839 / 2500) (x2_lo := 671 / 2000) (x2_hi := 839 / 2500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h0A h0t h0y h0x (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by right; norm_num)
      (by norm_num) (by norm_num) (hstep_rec 0)
  obtain ⟨ha1, hA2, ht2, htx1, hty2, hy2, hx2⟩ :=
    acgStep_ce_bounds (A_lo := 1 / 2) (A_hi := 1 / 2) (t_lo := 301 / 200)
      (t_hi := 301 / 200) (y_lo := 671 / 2000) (y_hi := 839 / 2500) (x_lo := 671 / 2000)
      (x_hi := 839 / 2500) (sr_lo := 28783 / 10000) (sr_hi := 1799 / 625) (a_lo := 5479 / 5000)
      (a_hi := 10959 / 10000) (A2_lo := 7979 / 5000) (A2_hi := 15959 / 10000)
      (t2_lo := 26117 / 10000) (t2_hi := 26119 / 10000) (tx_lo := 1677 / 5000)
      (tx_hi := 3357 / 10000) (ty_lo := 1147 / 10000) (ty_hi := 1149 / 10000)
      (y2_lo := 1147 / 10000) (y2_hi := 1149 / 10000) (x2_lo := 283 / 5000) (x2_hi := 57 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA1 ht1 hy1 hx1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by right; norm_num)
      (by norm_num) (by norm_num) (hstep_rec 1)
  obtain ⟨_, hA3, ht3, _, _, hy3, hx3⟩ :=
    acgStep_ce_bounds (A_lo := 7979 / 5000) (A_hi := 15959 / 10000)
      (t_lo := 26117 / 10000) (t_hi := 26119 / 10000) (y_lo := 1147 / 10000)
      (y_hi := 1149 / 10000) (x_lo := 283 / 5000) (x_hi := 57 / 1000) (sr_lo := 31687 / 5000)
      (sr_hi := 63379 / 10000) (a_lo := 5593 / 2500) (a_hi := 179 / 80) (A2_lo := 3833 / 1000)
      (A2_hi := 19167 / 5000) (t2_lo := 6089 / 1250) (t2_hi := 24359 / 5000)
      (tx_lo := 807 / 10000) (tx_hi := 203 / 2500) (ty_lo := 301 / 10000) (ty_hi := 303 / 10000)
      (y2_lo := 301 / 10000) (y2_hi := 303 / 10000) (x2_lo := -3 / 1250) (x2_hi := -19 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA2 ht2 hy2 hx2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by right; norm_num)
      (by norm_num) (by norm_num) (hstep_rec 2)
  obtain ⟨_, hA4, ht4, _, _, hy4, hx4⟩ :=
    acgStep_ce_bounds (A_lo := 3833 / 1000) (A_hi := 19167 / 5000)
      (t_lo := 6089 / 1250) (t_hi := 24359 / 5000) (y_lo := 301 / 10000) (y_hi := 303 / 10000)
      (x_lo := -3 / 1250) (x_hi := -19 / 10000) (sr_lo := 131567 / 10000)
      (sr_hi := 131583 / 10000) (a_lo := 45069 / 10000) (a_hi := 11269 / 2500)
      (A2_lo := 83399 / 10000) (A2_hi := 8341 / 1000) (t2_lo := 94231 / 10000)
      (t2_hi := 18849 / 2000) (tx_lo := 1 / 80) (tx_hi := 13 / 1000) (ty_lo := 37 / 5000)
      (ty_hi := 77 / 10000) (y2_lo := 37 / 5000) (y2_hi := 77 / 10000) (x2_lo := -27 / 10000)
      (x2_hi := -21 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA3 ht3 hy3 hx3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right; norm_num) (by norm_num) (by norm_num) (hstep_rec 3)
  obtain ⟨_, hA5, ht5, _, _, hy5, hx5⟩ :=
    acgStep_ce_bounds (A_lo := 83399 / 10000) (A_hi := 8341 / 1000)
      (t_lo := 94231 / 10000) (t_hi := 18849 / 2000) (y_lo := 37 / 5000) (y_hi := 77 / 10000)
      (x_lo := -27 / 10000) (x_hi := -21 / 10000) (sr_lo := 267861 / 10000)
      (sr_hi := 2679 / 100) (a_lo := 90523 / 10000) (a_hi := 90537 / 10000)
      (A2_lo := 86961 / 5000) (A2_hi := 173947 / 10000) (t2_lo := 185659 / 10000)
      (t2_hi := 23211 / 1250) (tx_lo := 21 / 10000) (tx_hi := 13 / 5000) (ty_lo := 1 / 250)
      (ty_hi := 21 / 5000) (y2_lo := 1 / 250) (y2_hi := 21 / 5000) (x2_lo := 11 / 5000)
      (x2_hi := 7 / 2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA4 ht4 hy4 hx4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right; norm_num) (by norm_num) (by norm_num) (hstep_rec 4)
  obtain ⟨_, hA6, ht6, _, _, hy6, hx6⟩ :=
    acgStep_ce_bounds (A_lo := 86961 / 5000) (A_hi := 173947 / 10000)
      (t_lo := 185659 / 10000) (t_hi := 23211 / 1250) (y_lo := 1 / 250) (y_hi := 21 / 5000)
      (x_lo := 11 / 5000) (x_hi := 7 / 2500) (sr_lo := 541101 / 10000) (sr_hi := 541183 / 10000)
      (a_lo := 18169 / 1000) (a_hi := 90859 / 5000) (A2_lo := 88903 / 2500)
      (A2_hi := 71133 / 2000) (t2_lo := 73833 / 2000) (t2_hi := 46153 / 1250)
      (tx_lo := 3 / 1000) (tx_hi := 7 / 2000) (ty_lo := 43 / 10000) (ty_hi := 9 / 2000)
      (y2_lo := 1 / 250) (y2_hi := 9 / 2000) (x2_lo := 43 / 10000) (x2_hi := 3 / 625)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA5 ht5 hy5 hx5 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left; norm_num)
      (by norm_num) (by norm_num) (hstep_rec 5)
  obtain ⟨_, hA7, ht7, _, _, hy7, hx7⟩ :=
    acgStep_ce_bounds (A_lo := 88903 / 2500) (A_hi := 71133 / 2000)
      (t_lo := 73833 / 2000) (t_hi := 46153 / 1250) (y_lo := 1 / 250) (y_hi := 9 / 2000)
      (x_lo := 43 / 10000) (x_hi := 3 / 625) (sr_lo := 544637 / 5000) (sr_hi := 272361 / 2500)
      (a_lo := 364609 / 10000) (a_hi := 364667 / 10000) (A2_lo := 720221 / 10000)
      (A2_hi := 180083 / 2500) (t2_lo := 36871 / 500) (t2_hi := 368769 / 5000)
      (tx_lo := 41 / 10000) (tx_hi := 47 / 10000) (ty_lo := 23 / 5000) (ty_hi := 49 / 10000)
      (y2_lo := 1 / 250) (y2_hi := 49 / 10000) (x2_lo := 23 / 5000) (x2_hi := 27 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA6 ht6 hy6 hx6 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by left; norm_num)
      (by norm_num) (by norm_num) (hstep_rec 6)
  obtain ⟨_, hA8, _, _, _, hy8, hx8⟩ :=
    acgStep_ce_bounds (A_lo := 720221 / 10000) (A_hi := 180083 / 2500)
      (t_lo := 36871 / 500) (t_hi := 368769 / 5000) (y_lo := 1 / 250) (y_hi := 49 / 10000)
      (x_lo := 23 / 5000) (x_hi := 27 / 5000) (sr_lo := 2189207 / 10000)
      (sr_hi := 2189553 / 10000) (a_lo := 91457 / 1250) (a_hi := 731773 / 10000)
      (A2_lo := 1451877 / 10000) (A2_hi := 290421 / 2000) (t2_lo := 184549 / 1250)
      (t2_hi := 1476629 / 10000) (tx_lo := 43 / 10000) (tx_hi := 13 / 2500)
      (ty_lo := 47 / 10000) (ty_hi := 51 / 10000) (y2_lo := 1 / 250) (y2_hi := 51 / 10000)
      (x2_lo := 23 / 5000) (x2_hi := 57 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA7 ht7
      hy7 hx7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by left; norm_num) (by norm_num) (by norm_num) (hstep_rec 7)
  have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ce_not_innerStop_of_bounds (d := 1) hh hf_sc hf_lip (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA1 hy1 hx1 (by norm_num)
  · exact ce_not_innerStop_of_bounds (d := 1 / 10) hh hf_sc hf_lip (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA2 hy2 hx2 (by norm_num)
  · exact ce_not_innerStop_of_bounds (d := 1 / 100) hh hf_sc hf_lip (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA3 hy3 hx3 (by norm_num)
  · exact ce_not_innerStop_of_bounds (d := 1 / 100) hh hf_sc hf_lip (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA4 hy4 hx4 (by norm_num)
  · exact ce_not_innerStop_of_bounds (d := 1 / 100) hh hf_sc hf_lip (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA5 hy5 hx5 (by norm_num)
  · exact ce_not_innerStop_of_bounds (d := 1 / 100) hh hf_sc hf_lip (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA6 hy6 hx6 (by norm_num)
  · exact ce_not_innerStop_of_bounds (d := 1 / 100) hh hf_sc hf_lip (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA7 hy7 hx7 (by norm_num)
  · intro hstop
    rw [restartedAcgInnerStop_iff] at hstop
    obtain ⟨_, hstop⟩ := hstop
    change ‖(100 : ℝ) • acgS g grad_g 0 (2 - 1) (1 + (100 : ℝ)⁻¹) 1 8‖ ^ 2 +
        2 * 100 * (TauCeti.compositeObj g 0 (acgY g grad_g 0 (2 - 1) (1 + (100 : ℝ)⁻¹) 1 8) -
          acgTheta g grad_g 0 (2 - 1) (1 + (100 : ℝ)⁻¹) 1 8
            (acgX g grad_g 0 (2 - 1) (1 + (100 : ℝ)⁻¹) 1 8)) ≤
      (7 / 10 : ℝ) * ‖acgY g grad_g 0 (2 - 1) (1 + (100 : ℝ)⁻¹) 1 8 - 1‖ ^ 2 at hstop
    rw [show (2 - 1 : ℝ) = 1 by norm_num,
      show (1 + (100 : ℝ)⁻¹ : ℝ) = 101 / 100 by norm_num] at hstop
    -- Lower bound LHS and upper bound RHS at `j = 8`
    set A8 := acgACum 1 (101 / 100) 8
    set y8 := acgY g grad_g 0 1 (101 / 100) 1 8
    set x8 := acgX g grad_g 0 1 (101 / 100) 1 8
    have hA8_pos : 0 < A8 := by linarith [hA8.1]
    have htx0_eq : acgTildeX g grad_g 0 1 (101 / 100) 1 0 = 1 := by linarith only [htx0.1, htx0.2]
    have htx1_eq : acgTildeX g grad_g 0 1 (101 / 100) 1 1 ∈ Icc (1677 / 5000 : ℝ) (3357 / 10000) :=
      htx1
    have hmono : acgACum 1 (101 / 100) 2 * (g x8 - acgTheta g grad_g 0 1 (101 / 100) 1 2 x8) ≤
        A8 * (g x8 - acgTheta g grad_g 0 1 (101 / 100) 1 8 x8) := by
      have hm := acgACum_mul_sub_acgTheta_mono x8
      exact (hm 2).trans ((hm 3).trans ((hm 4).trans ((hm 5).trans ((hm 6).trans (hm 7)))))
    have hA2_sub : acgACum 1 (101 / 100) 2 * (g x8 - acgTheta g grad_g 0 1 (101 / 100) 1 2 x8) =
        acgA 1 (101 / 100) 0 / 2 * (x8 - 1) ^ 2 +
          acgA 1 (101 / 100) 1 / 2 * (x8 - acgTildeX g grad_g 0 1 (101 / 100) 1 1) ^ 2 := by
      have hA1_ne : acgACum 1 (101 / 100) 1 ≠ 0 := by linarith [hA1.1]
      have hA2_ne : acgACum 1 (101 / 100) 2 ≠ 0 := by linarith [hA2.1]
      rw [acgTheta_succ_apply, acgTheta_succ_apply, acgTheta_zero_apply, acgACum_zero, zero_mul,
        zero_add, mul_div_cancel₀ _ hA1_ne, mul_sub, mul_div_cancel₀ _ hA2_ne, acgACum_succ,
        acgACum_succ, acgACum_zero, zero_add, acgThetaStep_ce_eq, acgThetaStep_ce_eq, htx0_eq]
      ring
    have hdiff_2 : (3 / 10 : ℝ) ≤ A8 * (g x8 - acgTheta g grad_g 0 1 (101 / 100) 1 8 x8) := by
      have h1 : (99 / 100 : ℝ) ^ 2 ≤ (x8 - 1) ^ 2 := by nlinarith [hx8.2]
      have h2 : (32 / 100 : ℝ) ^ 2 ≤ (x8 - acgTildeX g grad_g 0 1 (101 / 100) 1 1) ^ 2 := by
        nlinarith [hx8.2, htx1_eq.1]
      have h3 : (1 / 2 : ℝ) * (1 / 2) * (99 / 100) ^ 2 ≤
          acgA 1 (101 / 100) 0 / 2 * (x8 - 1) ^ 2 := by nlinarith [ha0.1]
      have h4 : (5479 / 5000 : ℝ) / 2 * (32 / 100) ^ 2 ≤
          acgA 1 (101 / 100) 1 / 2 * (x8 - acgTildeX g grad_g 0 1 (101 / 100) 1 1) ^ 2 := by
        nlinarith [ha1.1]
      linarith only [hmono, hA2_sub, h3, h4]
    have htheta_diff : (299 / 1000 : ℝ) ≤
        A8 * (g y8 - acgTheta g grad_g 0 1 (101 / 100) 1 8 x8) := by
      have hgy_ge : (1 / 201 : ℝ) ≤ g y8 := by
        rw [hg_eq]; nlinarith [sq_nonneg (y8 - 1 / 201)]
      have hgx_le : g x8 ≤ 1 / 201 + 201 / 200 * (1 / 1000) ^ 2 := by
        rw [hg_eq]
        have hd : (x8 - 1 / 201) ^ 2 ≤ (1 / 1000) ^ 2 := by nlinarith [hx8.1, hx8.2]
        nlinarith [show x8 ^ 2 + 200⁻¹ * (x8 - 1) ^ 2 =
          1 / 201 + 201 / 200 * (x8 - 1 / 201) ^ 2 by ring]
      have hsub : g x8 - g y8 ≤ 201 / 200 * (1 / 1000) ^ 2 := by linarith only [hgy_ge, hgx_le]
      have hA_sub : A8 * (g x8 - g y8) ≤ (290421 / 2000) * (201 / 200 * (1 / 1000) ^ 2) :=
        (mul_le_mul_of_nonneg_left hsub hA8_pos.le).trans
          (mul_le_mul_of_nonneg_right hA8.2 (by positivity))
      have hid : A8 * (g y8 - acgTheta g grad_g 0 1 (101 / 100) 1 8 x8) =
          A8 * (g x8 - acgTheta g grad_g 0 1 (101 / 100) 1 8 x8) - A8 * (g x8 - g y8) := by ring
      linarith only [hdiff_2, hA_sub, hid]
    have hgap_lb : (41 / 100 : ℝ) ≤ 2 * 100 * (TauCeti.compositeObj g 0 y8 -
        acgTheta g grad_g 0 1 (101 / 100) 1 8 x8) := by
      have hcomp : TauCeti.compositeObj g (0 : ℝ → EReal) y8 = g y8 := by
        simp [TauCeti.compositeObj_def]
      rw [hcomp]
      have hA_div : (299 / 1000 : ℝ) / (290421 / 2000) ≤
          g y8 - acgTheta g grad_g 0 1 (101 / 100) 1 8 x8 := by
        calc (299 / 1000 : ℝ) / (290421 / 2000)
            ≤ (299 / 1000 : ℝ) / A8 := div_le_div_of_nonneg_left (by norm_num) hA8_pos hA8.2
          _ ≤ A8 * (g y8 - acgTheta g grad_g 0 1 (101 / 100) 1 8 x8) / A8 :=
                div_le_div_of_nonneg_right htheta_diff hA8_pos.le
          _ = g y8 - acgTheta g grad_g 0 1 (101 / 100) 1 8 x8 :=
                mul_div_cancel_left₀ _ hA8_pos.ne'
      linarith only [hA_div]
    have hs_lb : (46 / 100 : ℝ) ≤ ‖(100 : ℝ) • acgS g grad_g 0 1 (101 / 100) 1 8‖ ^ 2 := by
      rw [acgS_def, smul_smul, norm_smul,
        show acgACum 1 (101 / 100) 8 = A8 from rfl,
        show acgX g grad_g 0 1 (101 / 100) 1 8 = x8 from rfl,
        Real.norm_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 hA8_pos.le)),
        Real.norm_eq_abs, ← div_eq_mul_inv]
      have h1x : (99 / 100 : ℝ) ≤ |1 - x8| := by
        rw [abs_of_pos (by linarith [hx8.2])]; linarith only [hx8.2]
      have hnorm : (100 / (290421 / 2000) * (99 / 100) : ℝ) ≤ 100 / A8 * |1 - x8| :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hA8_pos hA8.2) h1x (by norm_num)
          (by positivity)
      have hsq := pow_le_pow_left₀ (by norm_num) hnorm 2
      linarith only [hsq]
    have hrhs_ub : (7 / 10 : ℝ) * ‖y8 - 1‖ ^ 2 ≤ 7 / 10 := by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [hy8.1, hy8.2]
    linarith only [hstop, hgap_lb, hs_lb, hrhs_ub]

/-- Concrete LASSO non-vacuity witness on `H = ℝ`: `f x = x ^ 2 - 4 * x`, `h x = |x|`,
`L_f = 4`, `μ_f = 1`, `lam = 1`, `σ = 1 / 2`, `w 0 = 0`, `xStar = 3 / 2`, and `K = 3` outer
iterations each executing `j_inner k = restartedAcgInnerBound 4 1 1 (1 / 2)` inner ACG steps. -/
theorem exists_nontrivial_restartedAcg_witness :
    ∃ (f grad_f : ℝ → ℝ) (h : ℝ → EReal) (L_f μ_f lam σ : ℝ) (v w tv : ℕ → ℝ)
      (j_inner : ℕ → ℕ) (K : ℕ) (xStar : ℝ),
      w 0 ≠ xStar ∧ 1 ≤ K ∧
      IsRestartedAcgPrefix f grad_f h L_f μ_f lam σ v w tv j_inner K ∧
      (∀ u : ℝ, TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h u) ∧
      TauCeti.compositeObj f h (w K) - TauCeti.compositeObj f h xStar ≤
        min (2 * ‖w 0 - xStar‖ ^ 2 / (lam * (K : ℝ) ^ 2))
          (‖w 0 - xStar‖ ^ 2 / (2 * lam) *
            ((1 + Real.sqrt (lam * μ_f) / 2) ^ (2 * (K - 1)))⁻¹) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 - 4 * x
  let grad_f : ℝ → ℝ := fun x ↦ 2 * x - 4
  let h : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  have hh : IsClosedProperConvex h := by
    have heq : h = fun x : ℝ ↦ ((‖x‖ : ℝ) : EReal) := by ext x; simp [h, Real.norm_eq_abs]
    exact heq ▸ isClosedProperConvex_coe (convexOn_norm convex_univ)
      continuous_norm
  have hf_sc : StrongConvexOn univ (1 : ℝ) f := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun x : ℝ ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun x ↦ 1 / 2 * x ^ 2 + (-4 * x) := by
      ext x; simp [f, Real.norm_eq_abs, sq_abs]; ring
    rw [heq]
    exact ((Even.convexOn_pow (by decide : Even 2)).smul (by norm_num)).add
      ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hf_lip : TauCeti.HasLipschitzGrad 4 f grad_f := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := (((hasDerivAt_id' x).pow 2).sub ((hasDerivAt_id' x).const_mul 4)).hasFDerivAt
      refine h1.congr_fderiv ?_
      ext; simp [grad_f, RCLike.inner_apply, conj_trivial]
    · simp only [grad_f, Real.norm_eq_abs]
      rw [show (2 * x - 4 - (2 * y - 4) : ℝ) = 2 * (x - y) by ring, abs_mul,
        abs_of_pos (by norm_num)]
      nlinarith [abs_nonneg (x - y)]
  let J := restartedAcgInnerBound 4 1 1 (1 / 2)
  let vw : ℕ → ℝ × ℝ := Nat.rec (0, 0) fun k p ↦
    let tv_k := floraTildeX 1 1 k p.1 p.2
    let g := restartedAcgSubSmooth f 1 tv_k
    let grad_g := restartedAcgSubGrad grad_f 1 tv_k
    let y_j := acgY g grad_g h (4 - 1) (1 + 1⁻¹) tv_k J
    let x_j := acgX g grad_g h (4 - 1) (1 + 1⁻¹) tv_k J
    let s_j := acgS g grad_g h (4 - 1) (1 + 1⁻¹) tv_k J
    let A_j := acgACum (4 - 1) (1 + 1⁻¹) J
    (restartedAcgNextV 1 1 k p.1 x_j s_j A_j, restartedAcgNextW f h p.2 y_j)
  let v : ℕ → ℝ := fun k ↦ (vw k).1
  let w : ℕ → ℝ := fun k ↦ (vw k).2
  let tv : ℕ → ℝ := fun k ↦ floraTildeX 1 1 k (v k) (w k)
  have hpref : IsRestartedAcgPrefix f grad_f h 4 1 1 (1 / 2) v w tv (fun _ ↦ J) 3 := by
    rw [isRestartedAcgPrefix_iff]
    refine ⟨hh, hf_sc, hf_lip, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, EReal.coe_ne_top _, rfl, fun k _ ↦ ?_⟩
    rw [isRestartedAcgStep_iff]
    exact ⟨rfl, restartedAcg_innerStop_of_ge_innerBound hh (by norm_num) (by norm_num) (by norm_num)
      hf_sc hf_lip (by norm_num) (by norm_num) (by norm_num) (EReal.coe_ne_top _) le_rfl, rfl, rfl⟩
  have hxStar : ∀ u : ℝ, TauCeti.erealCompositeObj f h (3 / 2) ≤
      TauCeti.erealCompositeObj f h u := fun u ↦ by
    change (((3 / 2 : ℝ) ^ 2 - 4 * (3 / 2) : ℝ) : EReal) + ((|(3 / 2 : ℝ)| : ℝ) : EReal) ≤
      ((u ^ 2 - 4 * u : ℝ) : EReal) + ((|u| : ℝ) : EReal)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [abs_of_pos (by norm_num)]
    nlinarith [le_abs_self u, sq_nonneg (u - 3 / 2)]
  exact ⟨f, grad_f, h, 4, 1, 1, 1 / 2, v, w, tv, fun _ ↦ J, 3, 3 / 2,
    by simp [w, vw]; norm_num, by omega, hpref, hxStar,
    restartedAcg_obj_gap_le_of_prefix hpref hxStar (by omega) le_rfl⟩

end CounterexampleAndWitness

end Papers.arxiv_2602_17878

end
