module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Papers.arxiv_2607_03031.RapidStabilization
import Papers.arxiv_2607_03031.WellPosednessL2
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Cut-Off Operators and Quantitative Cut-Off Rapid Stabilization

This module formalizes the Appendix C smooth cut-off construction and Proposition C.1 under
standard Lean axioms:

1. **Smooth cut-off operators (`chiCutoff`, `cutoffOp`)**: `C^∞` cut-off `χ_r` and globally
   Lipschitz cut-off operator `F_r(u) = u χ_r(|u|)` with uniform Lipschitz constant independent
   of `r > 0`, satisfying the control bound `\eqref{F-boun}`:
   `|F_{ρ_ℓ}(K_ℓ(y, a))| ≤ min(1, √(2 ‖(y, a)‖_{\mathcal{H}}))`.
2. **Quantitative rapid stabilization with cut-off feedback
   (`cutoffFeedback_quantitative_stabilization`, Proposition C.1 `\label{qu-ra-sta-ne}`)**: for
   `ℓ > 2 π^2` and `‖(y₀, a₀)‖_{\mathcal{H}} < ρ_ℓ^3`, the closed-loop Allen–Cahn system with
   `u(t) = F_{ρ_ℓ}(K_ℓ(y(t), a(t)))` admits a unique global mild solution satisfying
   `|u(t)| + ‖(y(t), a(t))‖_{\mathcal{H}} ≤ exp(D' ℓ^{2/3}) e^{-ℓ(t-s)} ‖(y₀, a₀)‖_{\mathcal{H}}`.

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`:
- Appendix C (`\eqref{F-boun}`, Step 1, Proposition C.1 `\label{qu-ra-sta-ne}`): `chiCutoff`,
  `cutoffOp`, `exists_cutoffOp_lipschitz`, `abs_cutoffOp_modalFeedback_le`,
  `cutoffFeedback_quantitative_stabilization`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

public section

noncomputable section

namespace Papers.arxiv_2607_03031

/-! ### Section 1: Smooth Cut-Off Functions `χ_r` and `F_r` -/

/-- Smooth cut-off function `χ_r(x) = smoothTransition (2 - x / r)` for `r > 0`
(`χ_r = 1` on `(-∞, r]`, `χ_r = 0` on `[2 r, +∞)`). -/
def chiCutoff (r x : ℝ) : ℝ := by
  exact if 0 < r then Real.smoothTransition (2 - x / r) else 0

private lemma chiCutoff_def (r x : ℝ) :
    chiCutoff r x = if 0 < r then Real.smoothTransition (2 - x / r) else 0 := by rfl

private lemma chiCutoff_of_pos {r : ℝ} (hr : 0 < r) (x : ℝ) :
    chiCutoff r x = Real.smoothTransition (2 - x / r) := by
  rw [chiCutoff_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- Nonnegativity `0 ≤ chiCutoff r x`. -/
theorem chiCutoff_nonneg (r x : ℝ) : 0 ≤ chiCutoff r x := by
  rw [chiCutoff_def]; split_ifs
  · exact Real.smoothTransition.nonneg _
  · exact le_rfl

/-- Upper bound `chiCutoff r x ≤ 1`. -/
theorem chiCutoff_le_one (r x : ℝ) : chiCutoff r x ≤ 1 := by
  rw [chiCutoff_def]; split_ifs
  · exact Real.smoothTransition.le_one _
  · exact zero_le_one

/-- `chiCutoff r x = 1` for `x ≤ r` when `0 < r`. -/
theorem chiCutoff_eq_one_of_le {r x : ℝ} (hr : 0 < r) (hx : x ≤ r) : chiCutoff r x = 1 := by
  rw [chiCutoff_of_pos hr]
  apply Real.smoothTransition.one_of_one_le
  have : x / r ≤ 1 := (div_le_one hr).mpr hx
  linarith

/-- `chiCutoff r x = 0` for `2 * r ≤ x` when `0 < r`. -/
theorem chiCutoff_eq_zero_of_le {r x : ℝ} (hr : 0 < r) (hx : 2 * r ≤ x) : chiCutoff r x = 0 := by
  rw [chiCutoff_of_pos hr]
  apply Real.smoothTransition.zero_of_nonpos
  have : 2 ≤ x / r := (le_div_iff₀ hr).mpr hx
  linarith

/-- Smoothness `ContDiff ℝ ⊤ (chiCutoff r)` for every `r : ℝ`. -/
theorem contDiff_chiCutoff (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (chiCutoff r) := by
  by_cases hr : 0 < r
  · have heq : chiCutoff r = fun x ↦ Real.smoothTransition (2 - x / r) :=
      funext (chiCutoff_of_pos hr)
    rw [heq]
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const r))
  · have heq : chiCutoff r = fun _ ↦ 0 := funext fun x ↦ by
      rw [chiCutoff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    rw [heq]; exact contDiff_const

/-- Smooth cut-off saturation operator `F_r(u) = u χ_r(|u|)`. -/
def cutoffOp (r u : ℝ) : ℝ := u * chiCutoff r |u|

/-- Definitional unfolding of `cutoffOp`. -/
theorem cutoffOp_def (r u : ℝ) : cutoffOp r u = u * chiCutoff r |u| := by rfl

@[simp]
theorem cutoffOp_zero (r : ℝ) : cutoffOp r 0 = 0 := by
  simp [cutoffOp_def]

/-- Odd symmetry `cutoffOp r (-u) = -cutoffOp r u`. -/
theorem cutoffOp_neg (r u : ℝ) : cutoffOp r (-u) = -cutoffOp r u := by
  simp [cutoffOp_def, abs_neg]

/-- Pointwise bound `|cutoffOp r u| ≤ |u|`. -/
theorem abs_cutoffOp_le (r u : ℝ) : |cutoffOp r u| ≤ |u| := by
  rw [cutoffOp_def, abs_mul, abs_of_nonneg (chiCutoff_nonneg r |u|)]
  exact mul_le_of_le_one_right (abs_nonneg u) (chiCutoff_le_one r |u|)

/-- Identity region `cutoffOp r u = u` when `|u| ≤ r` and `0 < r`. -/
theorem cutoffOp_eq_self {r u : ℝ} (hr : 0 < r) (hu : |u| ≤ r) : cutoffOp r u = u := by
  rw [cutoffOp_def, chiCutoff_eq_one_of_le hr hu, mul_one]

/-- Zeroing region `cutoffOp r u = 0` when `2 * r ≤ |u|` and `0 < r`. -/
theorem cutoffOp_eq_zero {r u : ℝ} (hr : 0 < r) (hu : 2 * r ≤ |u|) : cutoffOp r u = 0 := by
  rw [cutoffOp_def, chiCutoff_eq_zero_of_le hr hu, mul_zero]

/-- Uniform bound `|cutoffOp r u| ≤ 2 * r` for `0 < r`. -/
theorem abs_cutoffOp_le_two_mul {r : ℝ} (hr : 0 < r) (u : ℝ) : |cutoffOp r u| ≤ 2 * r := by
  rcases le_total |u| (2 * r) with hle | hge
  · exact (abs_cutoffOp_le r u).trans hle
  · rw [cutoffOp_eq_zero hr hge, abs_zero]; positivity

private lemma cutoffOp_hasDerivAt_of_pos {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    {Cχ : ℝ} (hCχ : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ Cχ) :
    ∃ d : ℝ, HasDerivAt (cutoffOp r) d u ∧ |d| ≤ 1 + 2 * Cχ := by
  have hev : cutoffOp r =ᶠ[𝓝 u] fun x ↦ x * Real.smoothTransition (2 - x / r) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
    rw [cutoffOp_def, chiCutoff_of_pos hr, abs_of_pos hx]
  have hinner := ((hasDerivAt_id' u).div_const r).const_sub (2 : ℝ)
  have hχ :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable
      one_ne_zero).differentiableAt.hasDerivAt (x := 2 - u / r)).comp u hinner
  have hmul := (hasDerivAt_id' u).mul hχ
  refine ⟨1 * Real.smoothTransition (2 - u / r) +
      u * (deriv Real.smoothTransition (2 - u / r) * -(1 / r)),
    hmul.congr_of_eventuallyEq hev, ?_⟩
  have hCχ_nn : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hterm1 : |1 * Real.smoothTransition (2 - u / r)| ≤ 1 := by
    rw [one_mul]; exact Real.smoothTransition.abs_le_one _
  have hterm2 : |u * (deriv Real.smoothTransition (2 - u / r) * -(1 / r))| ≤ 2 * Cχ := by
    rcases le_or_gt u (2 * r) with hu_le | hu_gt
    · have hur : u / r ≤ 2 := (div_le_iff₀ hr).mpr hu_le
      have hdur : |u * -(1 / r)| ≤ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos hu, abs_of_pos (one_div_pos.mpr hr), mul_one_div]
        exact hur
      calc |u * (deriv Real.smoothTransition (2 - u / r) * -(1 / r))|
          = |u * -(1 / r)| * ‖deriv Real.smoothTransition (2 - u / r)‖ := by
              rw [Real.norm_eq_abs, ← abs_mul]; congr 1; ring
        _ ≤ 2 * Cχ := mul_le_mul hdur (hCχ _) (norm_nonneg _) zero_le_two
    · have hneg : 2 - u / r < 0 := by
        have : 2 < u / r := (lt_div_iff₀ hr).mpr hu_gt
        linarith
      rw [Real.smoothTransition.deriv_of_neg hneg, zero_mul, mul_zero, abs_zero]
      positivity
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Uniform global Lipschitz bound for `cutoffOp r` independent of `r > 0`. -/
theorem exists_cutoffOp_lipschitz :
    ∃ L_chi : ℝ, 0 ≤ L_chi ∧ ∀ {r : ℝ}, 0 < r → ∀ u₁ u₂ : ℝ,
      |cutoffOp r u₁ - cutoffOp r u₂| ≤ L_chi * |u₁ - u₂| := by
  obtain ⟨Cχ, hCχ⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hCχ_nn : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  refine ⟨1 + 2 * Cχ, by positivity, fun {r} hr u₁ u₂ ↦ ?_⟩
  have hderiv : ∀ u : ℝ, ∃ d : ℝ, HasDerivAt (cutoffOp r) d u ∧ |d| ≤ 1 + 2 * Cχ := by
    intro u
    by_cases h0 : |u| < r
    · have hev : cutoffOp r =ᶠ[𝓝 u] fun x ↦ x := by
        filter_upwards [(isOpen_Ioo.preimage continuous_abs).mem_nhds
          (show |u| ∈ Ioo (-r) r from ⟨by linarith [abs_nonneg u], h0⟩)] with x hx
        exact cutoffOp_eq_self hr hx.2.le
      exact ⟨1, (hasDerivAt_id' u).congr_of_eventuallyEq hev, by rw [abs_one]; linarith⟩
    · have hur : r ≤ |u| := not_lt.mp h0
      rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
      · obtain ⟨d, hd, hdb⟩ := cutoffOp_hasDerivAt_of_pos hr (neg_pos.mpr hu_neg) hCχ
        have hd_neg := ((hd.comp u (hasDerivAt_id' u).neg).neg).congr_deriv (by ring)
        have hfev : cutoffOp r =ᶠ[𝓝 u] (-fun x ↦ cutoffOp r (-x)) :=
          Eventually.of_forall fun x ↦ by simp [cutoffOp_neg]
        exact ⟨d, hd_neg.congr_of_eventuallyEq hfev, hdb⟩
      · exfalso; rw [abs_zero] at hur; linarith
      · exact cutoffOp_hasDerivAt_of_pos hr hu_pos hCχ
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [abs_sub_comm (cutoffOp r u₁), abs_sub_comm u₁ u₂]
    exact this u₂ u₁ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hcont : ContinuousOn (cutoffOp r) (Icc u₁ u₂) := fun x _ ↦
      (hderiv x).choose_spec.1.continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Ioo u₁ u₂,
        HasDerivAt (cutoffOp r) ((hderiv x).choose) x := fun x _ ↦ (hderiv x).choose_spec.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (cutoffOp r) _ hlt hcont hdiff
    have hsub : cutoffOp r u₂ - cutoffOp r u₁ = (hderiv c).choose * (u₂ - u₁) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm (cutoffOp r u₁), abs_sub_comm u₁ u₂, hsub, abs_mul,
      abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (hderiv c).choose_spec.2 (sub_pos.mpr hlt).le

/-- Pointwise bound `\eqref{F-boun}`:
`|cutoffOp r (K ya)| ≤ min 1 (Real.sqrt (2 * ‖ya‖))` whenever `0 < r ≤ 1 / 2` and
`‖K‖ ≤ r⁻¹`. -/
theorem abs_cutoffOp_modalFeedback_le {r : ℝ} (hr_pos : 0 < r) (hr_half : r ≤ 1 / 2)
    {K : StateSpaceH →L[ℝ] ℝ} (hK : ‖K‖ ≤ r⁻¹) (ya : StateSpaceH) :
    |cutoffOp r (K ya)| ≤ min 1 (Real.sqrt (2 * ‖ya‖)) := by
  rcases le_or_gt |K ya| (2 * r) with hle | hgt
  · have h1 : |cutoffOp r (K ya)| ≤ 1 :=
      (abs_cutoffOp_le r (K ya)).trans (hle.trans (by linarith))
    have h2 : |cutoffOp r (K ya)| ≤ Real.sqrt (2 * ‖ya‖) := by
      refine (abs_cutoffOp_le r (K ya)).trans (Real.le_sqrt_of_sq_le ?_)
      have hK_bd : |K ya| ≤ r⁻¹ * ‖ya‖ := by
        simpa only [Real.norm_eq_abs] using (K.le_opNorm ya).trans
          (mul_le_mul_of_nonneg_right hK (norm_nonneg ya))
      calc |K ya| ^ 2 = |K ya| * |K ya| := sq _
        _ ≤ (2 * r) * (r⁻¹ * ‖ya‖) :=
            mul_le_mul hle hK_bd (abs_nonneg _) (by positivity)
        _ = 2 * ‖ya‖ := by field_simp [hr_pos.ne']
    exact le_min h1 h2
  · rw [cutoffOp_eq_zero hr_pos hgt.le, abs_zero]
    exact le_min zero_le_one (Real.sqrt_nonneg _)

/-! ### Section 2: Quantitative Rapid Stabilization with Cut-Off Feedback (Proposition C.1) -/

/-- Upper bound `exp(-D' λ^{2/3}) ≤ 1 / 2` for `D' ≥ 1` and `λ > 2 π^2`. -/
theorem exp_neg_rpow_two_thirds_le_half {D' lam : ℝ} (hD' : 1 ≤ D') (hlam : 2 * Real.pi ^ 2 < lam) :
    Real.exp (-D' * lam ^ (2 / 3 : ℝ)) ≤ 1 / 2 := by
  have hlam_gt8 : (8 : ℝ) < lam := by nlinarith [Real.pi_gt_three]
  have h8 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have hrpow_ge : 4 ≤ lam ^ (2 / 3 : ℝ) :=
    h8 ▸ Real.rpow_le_rpow (by norm_num) hlam_gt8.le (by norm_num)
  have harg : 1 ≤ D' * lam ^ (2 / 3 : ℝ) := by nlinarith
  have hexp_ge2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  calc Real.exp (-D' * lam ^ (2 / 3 : ℝ))
      = (Real.exp (D' * lam ^ (2 / 3 : ℝ)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) (Real.exp_le_exp.mpr harg)
    _ ≤ 1 / 2 := by rw [← one_div]; exact one_div_le_one_div_of_le zero_lt_two hexp_ge2

/-- **Proposition C.1 (`\label{qu-ra-sta-ne}`, Quantitative rapid stabilization with cut-off
feedback)**: there exists `D' ≥ 1` such that for every `λ > 2 π^2`, setting
`ρ = exp(-D' λ^{2/3})`, we have `ρ ≤ 1/2`, `‖K_λ‖ ≤ ρ⁻¹`, the bound `\eqref{F-boun}` holds,
and for every `s : ℝ` and initial state `ya₀ ∈ \mathcal{H}` with `‖ya₀‖ < ρ^3`, the closed-loop
Allen–Cahn system with `u(t) = F_ρ(K_λ(y(t), a(t)))` admits a unique global mild solution on
`[s, +∞)` satisfying `|u(t)| + ‖ya(t)‖ ≤ exp(D' λ^{2/3}) exp(-λ (t - s)) ‖ya₀‖`. -/
theorem cutoffFeedback_quantitative_stabilization :
    ∃ D' : ℝ, 1 ≤ D' ∧ ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
      let ρ := Real.exp (-D' * lam ^ (2 / 3 : ℝ))
      ρ ≤ 1 / 2 ∧
      ‖modalFeedbackLaw lam‖ ≤ ρ⁻¹ ∧
      (∀ ya : StateSpaceH,
        |cutoffOp ρ (modalFeedbackLaw lam ya)| ≤ min 1 (Real.sqrt (2 * ‖ya‖))) ∧
      ∀ (s : ℝ) (ya₀ : StateSpaceH),
        ‖ya₀‖ < ρ ^ 3 →
        let F := fun ya : StateSpaceH ↦ cutoffOp ρ (modalFeedbackLaw lam ya)
        ∃ ya : ℝ → StateSpaceH,
          IsAllenCahnMildSolFrom s ya₀ (fun t ↦ F (ya t)) ya ∧
          (∀ ya' : ℝ → StateSpaceH,
            IsAllenCahnMildSolFrom s ya₀ (fun t ↦ F (ya' t)) ya' →
            Set.EqOn ya' ya (Ici s)) ∧
          ∀ t ≥ s,
            |F (ya t)| + ‖ya t‖ ≤
              Real.exp (D' * lam ^ (2 / 3 : ℝ)) * Real.exp (-lam * (t - s)) * ‖ya₀‖ := by
  obtain ⟨D', hD', hrpow⟩ := exists_quantitative_rapid_stabilization_rpow (p := 2) (by norm_num)
  obtain ⟨L_chi, hLchi_nn, hLchi⟩ := exists_cutoffOp_lipschitz
  have hexp_eq : (2 : ℝ) / (2 + 1) = 2 / 3 := by norm_num
  refine ⟨D', hD', fun {lam} hlam ↦ ?_⟩
  obtain ⟨hK_bd, hstab⟩ := hrpow hlam
  rw [hexp_eq] at hK_bd
  set ρ := Real.exp (-D' * lam ^ (2 / 3 : ℝ))
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_half : ρ ≤ 1 / 2 := exp_neg_rpow_two_thirds_le_half hD' hlam
  have hρ_inv : ρ⁻¹ = Real.exp (D' * lam ^ (2 / 3 : ℝ)) := by
    rw [← Real.exp_neg]; congr 1; ring
  have hK_inv : ‖modalFeedbackLaw lam‖ ≤ ρ⁻¹ := hρ_inv ▸ hK_bd
  have hFboun : ∀ ya : StateSpaceH,
      |cutoffOp ρ (modalFeedbackLaw lam ya)| ≤ min 1 (Real.sqrt (2 * ‖ya‖)) :=
    abs_cutoffOp_modalFeedback_le hρ_pos hρ_half hK_inv
  refine ⟨hρ_half, hK_inv, hFboun, fun s ya₀ hya₀ ↦ ?_⟩
  have hρ_le_one : ρ ≤ 1 := hρ_half.trans (by norm_num)
  have hya₀_le : ‖ya₀‖ ≤ Real.exp (-D' * lam ^ ((2 : ℝ) / (2 + 1))) := by
    rw [hexp_eq]
    have hpow : ρ ^ 3 ≤ ρ := by
      have : ρ ^ 3 = ρ * ρ ^ 2 := by ring
      nlinarith [sq_nonneg ρ, show ρ ^ 2 ≤ 1 by nlinarith]
    exact hya₀.le.trans hpow
  obtain ⟨ya, hsol_lin, _, hdecay⟩ := hstab s ya₀ hya₀_le
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hinactive : ∀ t ≥ s, |modalFeedbackLaw lam (ya t)| ≤ ρ := fun t ht ↦ by
    have hd := hdecay t ht
    rw [hexp_eq, ← hρ_inv] at hd
    have hexp_le : Real.exp (-lam * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
    have h1 : |modalFeedbackLaw lam (ya t)| ≤ ρ⁻¹ * Real.exp (-lam * (t - s)) * ‖ya₀‖ :=
      (le_add_of_nonneg_right (norm_nonneg (ya t))).trans hd
    calc |modalFeedbackLaw lam (ya t)|
        ≤ ρ⁻¹ * 1 * ‖ya₀‖ := h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hρ_pos.le)) (norm_nonneg _))
      _ ≤ ρ⁻¹ * ρ ^ 3 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hya₀.le (inv_nonneg.mpr hρ_pos.le)
      _ = ρ ^ 2 := by field_simp [hρ_pos.ne']
      _ ≤ ρ := by nlinarith
  let F : StateSpaceH → ℝ := fun z ↦ cutoffOp ρ (modalFeedbackLaw lam z)
  have hF_lip : ∀ z₁ z₂ : StateSpaceH,
      |F z₁ - F z₂| ≤ (L_chi * ‖modalFeedbackLaw lam‖) * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    calc |F z₁ - F z₂|
        ≤ L_chi * |modalFeedbackLaw lam z₁ - modalFeedbackLaw lam z₂| := hLchi hρ_pos _ _
      _ = L_chi * ‖modalFeedbackLaw lam (z₁ - z₂)‖ := by rw [map_sub, Real.norm_eq_abs]
      _ ≤ L_chi * (‖modalFeedbackLaw lam‖ * ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left ((modalFeedbackLaw lam).le_opNorm _) hLchi_nn
      _ = (L_chi * ‖modalFeedbackLaw lam‖) * ‖z₁ - z₂‖ := by ring
  have hsol_F : IsAllenCahnMildSolFrom s ya₀ (fun t ↦ F (ya t)) ya := by
    rw [isAllenCahnMildSolFrom_def] at hsol_lin ⊢
    intro T hT
    have hcon : (fun τ ↦ modalFeedbackLaw lam (ya τ)) =ᵐ[volume.restrict (Ioo s T)]
        (fun τ ↦ F (ya τ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      exact (cutoffOp_eq_self hρ_pos (hinactive τ hτ.1.le)).symm
    exact (isAllenCahnMildSolOn_congr_control hT hcon).mp (hsol_lin T hT)
  refine ⟨ya, hsol_F, fun ya' hya' t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact eqOn_allenCahnMildSolOn_lipschitzFeedback ht (by positivity) F hF_lip
      ((isAllenCahnMildSolFrom_def _ _ _ _).mp hya' t ht)
      ((isAllenCahnMildSolFrom_def _ _ _ _).mp hsol_F t ht) (right_mem_Icc.mpr ht)
  · have hFeq : F (ya t) = modalFeedbackLaw lam (ya t) :=
      cutoffOp_eq_self hρ_pos (hinactive t ht)
    change |F (ya t)| + ‖ya t‖ ≤ _
    rw [hFeq]
    simpa only [hexp_eq] using hdecay t ht

end Papers.arxiv_2607_03031

end

end
