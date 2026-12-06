module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_10736.TubeGeometry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Frequency Rescaling, Box-Plot Bridge Indicator, and Open Bridge Window Sets

Formalization of the frequency-rescaling convention (`paper4.tex`, Section 3, lines 283--288)
and the temporal bridge-window and box-plot indicator definitions (`Section 3`, "Results",
lines 532--596; Figure 6, lines 582--588) of Johannes Hagel,
*Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion* (`arXiv:2601.10736v1`).

## Main declarations

- **Frequency rescaling (`w > 0` to `w = 1`)**:
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAccel_rescaled_sol`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelAuxResidual_rescaled`,
  `Papers.arxiv_2601_10736.Dynamics.bouquetHagelInvariant_rescaled`.
- **Box-plot bridge indicator and window sets**:
  `Papers.arxiv_2601_10736.Dynamics.bridgeIndicator`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeIndicator_eq_one_iff`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeIndicator_eq_zero_iff`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeIndicator_eq_one_iff_bridgeDiscriminant_neg`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeIndicator_eq_zero_iff_bridgeDiscriminant_nonneg`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeIndicator_nonneg`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeIndicator_le_one`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeWindowSet`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeWindowSet_def`,
  `Papers.arxiv_2601_10736.Dynamics.mem_bridgeWindowSet_iff`,
  `Papers.arxiv_2601_10736.Dynamics.uniqueRootWindowSet`,
  `Papers.arxiv_2601_10736.Dynamics.uniqueRootWindowSet_def`,
  `Papers.arxiv_2601_10736.Dynamics.mem_uniqueRootWindowSet_iff`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeWindowSet_subset_uniqueRootWindowSet`,
  `Papers.arxiv_2601_10736.Dynamics.continuous_bridgeDiscriminant`,
  `Papers.arxiv_2601_10736.Dynamics.isOpen_bridgeWindowSet`.

## Source correspondence

From `paper4.tex` (`arXiv:2601.10736v1`):
- Frequency rescaling convention `\tau = \omega t` (`Section 3`, lines 283--288):
  `bouquetHagelAccel_rescaled_sol`, `bouquetHagelAuxResidual_rescaled`,
  `bouquetHagelInvariant_rescaled`.
- Box-plot indicator (`0` or `1`) and open bridge intervals (`Section 3`, "Results",
  lines 533--539 and 575--595; Figure 6, lines 582--588):
  `bridgeIndicator`, `bridgeWindowSet`, `uniqueRootWindowSet`, `isOpen_bridgeWindowSet`.
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

open scoped ContDiff

/-! ### 1. Frequency Rescaling Between General `w > 0` and `w = 1` -/

private lemma hasDerivAt_div_const (w t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s / w) w⁻¹ t := by
  simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const w⁻¹

private lemma deriv_comp_div_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (w t : ℝ) :
    deriv (fun s ↦ f (s / w)) t = w⁻¹ * deriv f (t / w) := by
  have hd : HasDerivAt (f ∘ fun s ↦ s / w) (deriv f (t / w) * w⁻¹) t :=
    (hf (t / w)).hasDerivAt.comp t (hasDerivAt_div_const w t)
  exact hd.deriv.trans (mul_comm _ _)

private lemma deriv_const_mul_comp_div {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c w t : ℝ) :
    deriv (fun s ↦ c * f (s / w)) t = c * (deriv f (t / w) * w⁻¹) := by
  have hd : HasDerivAt (f ∘ fun s ↦ s / w) (deriv f (t / w) * w⁻¹) t :=
    (hf (t / w)).hasDerivAt.comp t (hasDerivAt_div_const w t)
  exact (hd.const_mul c).deriv

private lemma deriv2_comp_div_const {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (w t : ℝ) :
    deriv^[2] (fun s ↦ f (s / w)) t = w⁻¹ ^ 2 * deriv^[2] f (t / w) := by
  change deriv (deriv (fun s ↦ f (s / w))) t = _
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  rw [show deriv (fun s ↦ f (s / w)) = fun s ↦ w⁻¹ * deriv f (s / w)
    from funext (deriv_comp_div_const hf1 w)]
  have hd1 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  rw [deriv_const_mul_comp_div hd1 w⁻¹ w t, Function.iterate_succ_apply', Function.iterate_one]
  ring

private lemma deriv3_comp_div_const {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (w t : ℝ) :
    deriv^[3] (fun s ↦ f (s / w)) t = w⁻¹ ^ 3 * deriv^[3] f (t / w) := by
  change deriv (deriv^[2] (fun s ↦ f (s / w))) t = _
  rw [show deriv^[2] (fun s ↦ f (s / w)) = fun s ↦ w⁻¹ ^ 2 * deriv^[2] f (s / w)
    from funext (deriv2_comp_div_const (hf.of_le (by norm_num)) w)]
  have hd2 : Differentiable ℝ (deriv^[2] f) := hf.deriv'.differentiable_deriv_two
  rw [deriv_const_mul_comp_div hd2 (w⁻¹ ^ 2) w t, ← Function.iterate_succ_apply' deriv 2 f]
  ring

/-- Rescaling `t = w τ` transforms any global solution `z` of the frequency-`w` physical equation
`z'' + w² z + g(τ) z² = 0` into a global solution `t ↦ z (t / w)` of the normalized `w = 1`
equation with rescaled coupling `t ↦ w⁻² g (t / w)` (`paper4.tex`, Section 3, lines 283--288). -/
theorem bouquetHagelAccel_rescaled_sol {w : ℝ} (hw : w ≠ 0) {g z : ℝ → ℝ}
    (hz : IsGlobalSecondOrderSol (bouquetHagelAccel w g) z) :
    IsGlobalSecondOrderSol (bouquetHagelAccel 1 (fun t ↦ w⁻¹ ^ 2 * g (t / w)))
      (fun t ↦ z (t / w)) := by
  rw [isGlobalSecondOrderSol_iff] at hz
  rcases hz with ⟨hz1, hz2, hode⟩
  have hdiv_diff : Differentiable ℝ (fun t : ℝ ↦ t / w) :=
    fun t ↦ (hasDerivAt_div_const w t).differentiableAt
  have h1 : Differentiable ℝ (fun t ↦ z (t / w)) := hz1.comp hdiv_diff
  have hderiv_eq : deriv (fun t ↦ z (t / w)) = fun t ↦ w⁻¹ * deriv z (t / w) :=
    funext (deriv_comp_div_const hz1 w)
  have h2 : Differentiable ℝ (deriv (fun t ↦ z (t / w))) := by
    rw [hderiv_eq]
    intro t
    have hd : HasDerivAt (deriv z ∘ fun s ↦ s / w) (deriv (deriv z) (t / w) * w⁻¹) t :=
      (hz2 (t / w)).hasDerivAt.comp t (hasDerivAt_div_const w t)
    exact (hd.const_mul w⁻¹).differentiableAt
  rw [isGlobalSecondOrderSol_iff]
  refine ⟨h1, h2, fun t ↦ ?_⟩
  have h2_eq : deriv (deriv (fun s ↦ z (s / w))) t = w⁻¹ ^ 2 * deriv (deriv z) (t / w) := by
    rw [hderiv_eq, deriv_const_mul_comp_div hz2 w⁻¹ w t]
    ring
  rw [h2_eq, hode (t / w), bouquetHagelAccel_apply, bouquetHagelAccel_apply]
  field_simp [hw]

/-- Auxiliary equation rescaling (`paper4.tex`, Section 3, lines 283--288): for `w > 0`, setting
`α̃₂(t) = w^(4/5) α₂(t / w)` and `ε̃ = w^(-1/5) ε` rescales `bouquetHagelAuxResidual` to
`w = 1` up to the positive factor `w^(-11/5)`. -/
theorem bouquetHagelAuxResidual_rescaled {w ε : ℝ} (hw : 0 < w) {α₂ : ℝ → ℝ}
    (hα₂ : ContDiff ℝ 3 α₂) (t : ℝ) :
    bouquetHagelAuxResidual 1 (w ^ (-(1 / 5 : ℝ)) * ε) 0
        (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w)) t =
      w ^ (-(11 / 5 : ℝ)) * bouquetHagelAuxResidual w ε 0 α₂ (t / w) := by
  have hw_ne : w ≠ 0 := hw.ne'
  have hdiv_cd : ContDiff ℝ 3 (fun s : ℝ ↦ s / w) := by
    simpa [div_eq_mul_inv] using contDiff_id.mul contDiff_const
  have hcomp_cd : ContDiff ℝ 3 (fun s ↦ α₂ (s / w)) := hα₂.comp hdiv_cd
  have hd1 : deriv (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w)) t =
      w ^ (4 / 5 : ℝ) * (w⁻¹ * deriv α₂ (t / w)) := by
    have h := (((hcomp_cd.differentiable (by simp)) t).hasDerivAt.const_mul
      (w ^ (4 / 5 : ℝ))).deriv
    rw [h, deriv_comp_div_const (hα₂.differentiable (by simp)) w t]
  have hd3 : deriv^[3] (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w)) t =
      w ^ (4 / 5 : ℝ) * (w⁻¹ ^ 3 * deriv^[3] α₂ (t / w)) := by
    have hcmul : deriv^[3] (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w)) t =
        w ^ (4 / 5 : ℝ) * deriv^[3] (fun s ↦ α₂ (s / w)) t := by
      change deriv (deriv^[2] (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w))) t = _
      have hd1_fn : deriv (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w)) =
          fun s ↦ w ^ (4 / 5 : ℝ) * deriv (fun r ↦ α₂ (r / w)) s := by
        ext s
        exact (((hcomp_cd.differentiable (by simp)) s).hasDerivAt.const_mul
          (w ^ (4 / 5 : ℝ))).deriv
      have hd2_fn : deriv^[2] (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w)) =
          fun s ↦ w ^ (4 / 5 : ℝ) * deriv^[2] (fun r ↦ α₂ (r / w)) s := by
        change deriv (deriv (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w))) = _
        rw [hd1_fn]
        ext s
        exact (((hcomp_cd.of_le (by norm_num)).differentiable_deriv_two s).hasDerivAt.const_mul
          (w ^ (4 / 5 : ℝ))).deriv
      rw [hd2_fn]
      exact ((hcomp_cd.deriv'.differentiable_deriv_two t).hasDerivAt.const_mul
        (w ^ (4 / 5 : ℝ))).deriv
    rw [hcmul, deriv3_comp_div_const hα₂ w t]
  have hrpow_base : (w ^ (4 / 5 : ℝ) * α₂ (t / w)) ^ (-(5 / 2 : ℝ)) =
      w ^ (-2 : ℝ) * (α₂ (t / w)) ^ (-(5 / 2 : ℝ)) := by
    have hw_pow_pos : 0 < w ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hw _
    have hw_pow_eq : (w ^ (4 / 5 : ℝ)) ^ (-(5 / 2 : ℝ)) = w ^ (-2 : ℝ) := by
      rw [← Real.rpow_mul hw.le]; congr 1; norm_num
    rw [← hw_pow_eq]
    rcases lt_trichotomy (α₂ (t / w)) 0 with hx | hx | hx
    · have hprod_neg : w ^ (4 / 5 : ℝ) * α₂ (t / w) < 0 := mul_neg_of_pos_of_neg hw_pow_pos hx
      have hcos : Real.cos (-(5 / 2 : ℝ) * Real.pi) = 0 := by
        have : -(5 / 2 : ℝ) * Real.pi = -Real.pi / 2 + (-1 : ℤ) * (2 * Real.pi) := by ring
        rw [this, Real.cos_add_int_mul_two_pi]; simp [neg_div]
      rw [Real.rpow_def_of_neg hprod_neg, Real.rpow_def_of_neg hx, hcos]
      ring
    · simp [hx, Real.zero_rpow (by norm_num : -(5 / 2 : ℝ) ≠ 0)]
    · exact Real.mul_rpow hw_pow_pos.le hx.le
  have h1 : w ^ (4 / 5 : ℝ) * (w⁻¹ ^ 3) = w ^ (-(11 / 5 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hw.le, ← Real.rpow_add hw]
    congr 1; norm_num
  have h2 : w ^ (4 / 5 : ℝ) * w⁻¹ = w ^ (-(11 / 5 : ℝ)) * w ^ 2 := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hw, ← Real.rpow_natCast, ← Real.rpow_add hw]
    congr 1; norm_num
  have h3 : w ^ (-(1 / 5 : ℝ)) * w ^ (-2 : ℝ) = w ^ (-(11 / 5 : ℝ)) := by
    rw [← Real.rpow_add hw]
    congr 1; norm_num
  rw [bouquetHagelAuxResidual_apply, bouquetHagelAuxResidual_apply, hd3, hd1, hrpow_base]
  simp only [one_mul, zero_mul, add_zero]
  rw [show w * (t / w) = t by field_simp [hw_ne]]
  calc
    w ^ (4 / 5 : ℝ) * (w⁻¹ ^ 3 * deriv^[3] α₂ (t / w)) +
        4 * 1 ^ 2 * (w ^ (4 / 5 : ℝ) * (w⁻¹ * deriv α₂ (t / w))) -
        w ^ (-(1 / 5 : ℝ)) * ε * Real.cos t *
          (w ^ (-2 : ℝ) * (α₂ (t / w)) ^ (-(5 / 2 : ℝ)))
      = (w ^ (4 / 5 : ℝ) * w⁻¹ ^ 3) * deriv^[3] α₂ (t / w) +
          4 * (w ^ (4 / 5 : ℝ) * w⁻¹) * deriv α₂ (t / w) -
          (w ^ (-(1 / 5 : ℝ)) * w ^ (-2 : ℝ)) *
            (ε * Real.cos t * (α₂ (t / w)) ^ (-(5 / 2 : ℝ))) := by ring
    _ = w ^ (-(11 / 5 : ℝ)) * deriv^[3] α₂ (t / w) +
          4 * (w ^ (-(11 / 5 : ℝ)) * w ^ 2) * deriv α₂ (t / w) -
          w ^ (-(11 / 5 : ℝ)) * (ε * Real.cos t * (α₂ (t / w)) ^ (-(5 / 2 : ℝ))) := by
        rw [h1, h2, h3]
    _ = w ^ (-(11 / 5 : ℝ)) *
          (deriv^[3] α₂ (t / w) + 4 * w ^ 2 * deriv α₂ (t / w) -
            ε * Real.cos t * (α₂ (t / w)) ^ (-(5 / 2 : ℝ))) := by ring

/-- Frequency rescaling of `bouquetHagelInvariant` (`paper4.tex`, Section 3, lines 283--288):
for `w > 0`, setting `α̃₂(t) = w^(4/5) α₂(t / w)`, `ε̃ = w^(-1/5) ε`, `z̃(t) = z(t / w)`, and
`p̃(t) = w⁻¹ p(t / w)` rescales `bouquetHagelInvariant` to `w = 1` up to the positive factor
`w^(-6/5)`. -/
theorem bouquetHagelInvariant_rescaled {w ε : ℝ} (hw : 0 < w) {α₂ z p : ℝ → ℝ}
    (hα₂ : ContDiff ℝ 2 α₂) (t : ℝ) :
    bouquetHagelInvariant 1
        (bouquetHagelAlpha1 1 (w ^ (-(1 / 5 : ℝ)) * ε) 0)
        (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w))
        (bouquetHagelCoupling (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w)))
        (z (t / w), w⁻¹ * p (t / w), t) =
      w ^ (-(6 / 5 : ℝ)) *
        bouquetHagelInvariant w (bouquetHagelAlpha1 w ε 0) α₂
          (bouquetHagelCoupling α₂) (z (t / w), p (t / w), t / w) := by
  have hw_ne : w ≠ 0 := hw.ne'
  have hdiv_cd : ContDiff ℝ 2 (fun s : ℝ ↦ s / w) := by
    simpa [div_eq_mul_inv] using contDiff_id.mul contDiff_const
  have hcomp_cd : ContDiff ℝ 2 (fun s ↦ α₂ (s / w)) := hα₂.comp hdiv_cd
  have hd1 : deriv (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w)) t =
      w ^ (4 / 5 : ℝ) * (w⁻¹ * deriv α₂ (t / w)) := by
    have h := (((hcomp_cd.differentiable (by simp)) t).hasDerivAt.const_mul
      (w ^ (4 / 5 : ℝ))).deriv
    rw [h, deriv_comp_div_const (hα₂.differentiable (by simp)) w t]
  have hd2 : deriv^[2] (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w)) t =
      w ^ (4 / 5 : ℝ) * (w⁻¹ ^ 2 * deriv^[2] α₂ (t / w)) := by
    change deriv (deriv (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w))) t = _
    have hd1_fn : deriv (fun s ↦ w ^ (4 / 5 : ℝ) * α₂ (s / w)) =
        fun s ↦ w ^ (4 / 5 : ℝ) * deriv (fun r ↦ α₂ (r / w)) s := by
      ext s
      exact (((hcomp_cd.differentiable (by simp)) s).hasDerivAt.const_mul
        (w ^ (4 / 5 : ℝ))).deriv
    rw [hd1_fn]
    have h := ((hcomp_cd.differentiable_deriv_two t).hasDerivAt.const_mul
      (w ^ (4 / 5 : ℝ))).deriv
    rw [h]
    change w ^ (4 / 5 : ℝ) * deriv^[2] (fun r ↦ α₂ (r / w)) t = _
    rw [deriv2_comp_div_const hα₂ w t]
  have hrpow_base : (w ^ (4 / 5 : ℝ) * α₂ (t / w)) ^ (-(5 / 2 : ℝ)) =
      w ^ (-2 : ℝ) * (α₂ (t / w)) ^ (-(5 / 2 : ℝ)) := by
    have hw_pow_pos : 0 < w ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hw _
    have hw_pow_eq : (w ^ (4 / 5 : ℝ)) ^ (-(5 / 2 : ℝ)) = w ^ (-2 : ℝ) := by
      rw [← Real.rpow_mul hw.le]; congr 1; norm_num
    rw [← hw_pow_eq]
    rcases lt_trichotomy (α₂ (t / w)) 0 with hx | hx | hx
    · have hprod_neg : w ^ (4 / 5 : ℝ) * α₂ (t / w) < 0 := mul_neg_of_pos_of_neg hw_pow_pos hx
      have hcos : Real.cos (-(5 / 2 : ℝ) * Real.pi) = 0 := by
        have : -(5 / 2 : ℝ) * Real.pi = -Real.pi / 2 + (-1 : ℤ) * (2 * Real.pi) := by ring
        rw [this, Real.cos_add_int_mul_two_pi]; simp [neg_div]
      rw [Real.rpow_def_of_neg hprod_neg, Real.rpow_def_of_neg hx, hcos]
      ring
    · simp [hx, Real.zero_rpow (by norm_num : -(5 / 2 : ℝ) ≠ 0)]
    · exact Real.mul_rpow hw_pow_pos.le hx.le
  have h1 : w ^ (4 / 5 : ℝ) * w⁻¹ ^ 2 = w ^ (-(6 / 5 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hw.le, ← Real.rpow_add hw]
    congr 1; norm_num
  have h2 : w ^ (-(1 / 5 : ℝ)) * w⁻¹ = w ^ (-(6 / 5 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hw]
    congr 1; norm_num
  have h3 : w ^ (4 / 5 : ℝ) = w ^ (-(6 / 5 : ℝ)) * w ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hw]
    congr 1; norm_num
  have h4 : w ^ (-(1 / 5 : ℝ)) = w ^ (-(6 / 5 : ℝ)) * w := by
    symm
    nth_rw 2 [← Real.rpow_one w]
    rw [← Real.rpow_add hw]
    congr 1; norm_num
  have h5 : w ^ (4 / 5 : ℝ) * w ^ (-2 : ℝ) = w ^ (-(6 / 5 : ℝ)) := by
    rw [← Real.rpow_add hw]
    congr 1; norm_num
  rw [bouquetHagelInvariant_apply, bouquetHagelInvariant_apply,
    bouquetHagelCoupling_apply, bouquetHagelCoupling_apply,
    bouquetHagelAlpha1_apply, bouquetHagelAlpha1_apply,
    deriv_bouquetHagelAlpha1, deriv_bouquetHagelAlpha1,
    hd1, hd2, hrpow_base]
  simp only [one_mul, zero_mul, add_zero, zero_sub]
  rw [show w * (t / w) = t by field_simp [hw_ne]]
  calc
    (w ^ (4 / 5 : ℝ) * α₂ (t / w)) * (w⁻¹ * p (t / w)) ^ 2 -
        w ^ (4 / 5 : ℝ) * (w⁻¹ * deriv α₂ (t / w)) * z (t / w) * (w⁻¹ * p (t / w)) +
        w ^ (-(1 / 5 : ℝ)) * ε * Real.cos t / 2 * (w⁻¹ * p (t / w)) +
        (1 ^ 2 * (w ^ (4 / 5 : ℝ) * α₂ (t / w)) +
          1 / 2 * (w ^ (4 / 5 : ℝ) * (w⁻¹ ^ 2 * deriv^[2] α₂ (t / w)))) * z (t / w) ^ 2 -
        -(w ^ (-(1 / 5 : ℝ)) * ε * Real.sin t) / 2 * z (t / w) +
        2 / 3 * (w ^ (4 / 5 : ℝ) * α₂ (t / w)) *
          (w ^ (-2 : ℝ) * (α₂ (t / w)) ^ (-(5 / 2 : ℝ))) * z (t / w) ^ 3
      = (w ^ (4 / 5 : ℝ) * w⁻¹ ^ 2) * (α₂ (t / w) * p (t / w) ^ 2) -
          (w ^ (4 / 5 : ℝ) * w⁻¹ ^ 2) * (deriv α₂ (t / w) * z (t / w) * p (t / w)) +
          (w ^ (-(1 / 5 : ℝ)) * w⁻¹) * (ε * Real.cos t / 2 * p (t / w)) +
          (w ^ (4 / 5 : ℝ) * α₂ (t / w) +
            1 / 2 * (w ^ (4 / 5 : ℝ) * w⁻¹ ^ 2) * deriv^[2] α₂ (t / w)) * z (t / w) ^ 2 +
          1 / 2 * w ^ (-(1 / 5 : ℝ)) * (ε * Real.sin t * z (t / w)) +
          2 / 3 * (w ^ (4 / 5 : ℝ) * w ^ (-2 : ℝ)) *
            (α₂ (t / w) * (α₂ (t / w)) ^ (-(5 / 2 : ℝ)) * z (t / w) ^ 3) := by ring
    _ = w ^ (-(6 / 5 : ℝ)) * (α₂ (t / w) * p (t / w) ^ 2) -
          w ^ (-(6 / 5 : ℝ)) * (deriv α₂ (t / w) * z (t / w) * p (t / w)) +
          w ^ (-(6 / 5 : ℝ)) * (ε * Real.cos t / 2 * p (t / w)) +
          ((w ^ (-(6 / 5 : ℝ)) * w ^ 2) * α₂ (t / w) +
            1 / 2 * w ^ (-(6 / 5 : ℝ)) * deriv^[2] α₂ (t / w)) * z (t / w) ^ 2 +
          1 / 2 * (w ^ (-(6 / 5 : ℝ)) * w) * (ε * Real.sin t * z (t / w)) +
          2 / 3 * w ^ (-(6 / 5 : ℝ)) *
            (α₂ (t / w) * (α₂ (t / w)) ^ (-(5 / 2 : ℝ)) * z (t / w) ^ 3) := by
        rw [h1, h2, h5, h3, h4]
    _ = w ^ (-(6 / 5 : ℝ)) *
          (α₂ (t / w) * p (t / w) ^ 2 - deriv α₂ (t / w) * z (t / w) * p (t / w) +
            ε * Real.cos t / 2 * p (t / w) +
            (w ^ 2 * α₂ (t / w) + 1 / 2 * deriv^[2] α₂ (t / w)) * z (t / w) ^ 2 -
            w * -(ε * Real.sin t) / 2 * z (t / w) +
            2 / 3 * α₂ (t / w) * (α₂ (t / w)) ^ (-(5 / 2 : ℝ)) * z (t / w) ^ 3) := by ring

/-! ### 2. Box-Plot Bridge Indicator and Open Bridge Window Sets -/

/-- Boolean box-plot bridge indicator taking value `1` on bridge times (`IsBridgeTime ε y K t`)
and `0` otherwise (`paper4.tex`, Figure 6, lines 582--588). -/
noncomputable def bridgeIndicator (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) : ℝ :=
  @ite _ (IsBridgeTime ε y K t) (Classical.propDecidable _) 1 0

@[simp]
theorem bridgeIndicator_eq_one_iff (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    bridgeIndicator ε y K t = 1 ↔ IsBridgeTime ε y K t := by
  unfold bridgeIndicator
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun h' ↦ absurd h' h⟩

@[simp]
theorem bridgeIndicator_eq_zero_iff (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    bridgeIndicator ε y K t = 0 ↔ ¬ IsBridgeTime ε y K t := by
  unfold bridgeIndicator
  split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun hn ↦ absurd h hn⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Whenever `0 < y t`, the box-plot bridge indicator equals `1` if and only if
`bridgeDiscriminant ε y K t < 0`. -/
theorem bridgeIndicator_eq_one_iff_bridgeDiscriminant_neg {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    (ε K : ℝ) :
    bridgeIndicator ε y K t = 1 ↔ bridgeDiscriminant ε y K t < 0 :=
  (bridgeIndicator_eq_one_iff ε y K t).trans (isBridgeTime_iff_bridgeDiscriminant_neg hy ε K)

/-- Whenever `0 < y t`, the box-plot bridge indicator equals `0` if and only if
`0 ≤ bridgeDiscriminant ε y K t`. -/
theorem bridgeIndicator_eq_zero_iff_bridgeDiscriminant_nonneg {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t)
    (ε K : ℝ) :
    bridgeIndicator ε y K t = 0 ↔ 0 ≤ bridgeDiscriminant ε y K t := by
  rw [bridgeIndicator_eq_zero_iff, isBridgeTime_iff_bridgeDiscriminant_neg hy ε K, not_lt]

theorem bridgeIndicator_nonneg (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    0 ≤ bridgeIndicator ε y K t := by
  unfold bridgeIndicator
  split_ifs <;> norm_num

theorem bridgeIndicator_le_one (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    bridgeIndicator ε y K t ≤ 1 := by
  unfold bridgeIndicator
  split_ifs <;> norm_num

/-- Set of non-degenerate bridge times `{t ∈ ℝ | IsBridgeTime ε y K t}`. -/
def bridgeWindowSet (ε : ℝ) (y : ℝ → ℝ) (K : ℝ) : Set ℝ := {t | IsBridgeTime ε y K t}

theorem bridgeWindowSet_def (ε : ℝ) (y : ℝ → ℝ) (K : ℝ) :
    bridgeWindowSet ε y K = {t | IsBridgeTime ε y K t} := by
  unfold bridgeWindowSet; rfl

@[simp, grind =]
theorem mem_bridgeWindowSet_iff (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    t ∈ bridgeWindowSet ε y K ↔ IsBridgeTime ε y K t := by
  unfold bridgeWindowSet; exact Set.mem_ofPred

/-- Set of times at which `z ↦ momentumDisc ε y K z t` has a unique real root. -/
def uniqueRootWindowSet (ε : ℝ) (y : ℝ → ℝ) (K : ℝ) : Set ℝ := {t | HasUniqueRealDiscRoot ε y K t}

theorem uniqueRootWindowSet_def (ε : ℝ) (y : ℝ → ℝ) (K : ℝ) :
    uniqueRootWindowSet ε y K = {t | HasUniqueRealDiscRoot ε y K t} := by
  unfold uniqueRootWindowSet; rfl

@[simp, grind =]
theorem mem_uniqueRootWindowSet_iff (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    t ∈ uniqueRootWindowSet ε y K ↔ HasUniqueRealDiscRoot ε y K t := by
  unfold uniqueRootWindowSet; exact Set.mem_ofPred

theorem bridgeWindowSet_subset_uniqueRootWindowSet (ε : ℝ) (y : ℝ → ℝ) (K : ℝ) :
    bridgeWindowSet ε y K ⊆ uniqueRootWindowSet ε y K := by
  intro t ht
  rw [mem_bridgeWindowSet_iff, isBridgeTime_iff] at ht
  rw [mem_uniqueRootWindowSet_iff]
  exact ht.1

/-- Continuity of `t ↦ bridgeDiscriminant ε y K t` whenever `y` is `C²` and strictly positive. -/
theorem continuous_bridgeDiscriminant {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hpos : ∀ t, 0 < y t)
    (ε K : ℝ) :
    Continuous (bridgeDiscriminant ε y K) := by
  have hy0 : Continuous y := hy.continuous
  have hy1 : Continuous (deriv y) := hy.differentiable_deriv_two.continuous
  have hy2 : Continuous (deriv^[2] y) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have hy2' : ContDiff ℝ (1 + 1) y := hy.of_le (by norm_num)
    have hy1' : ContDiff ℝ 1 (deriv y) := hy2'.deriv'
    have hy0' : ContDiff ℝ 0 (deriv (deriv y)) := hy1'.deriv'
    exact hy0'.continuous
  have hA1 : Continuous (invariantCoeffA1 ε) := by
    rw [invariantCoeffA1_def]; exact continuous_const.mul Real.continuous_sin
  have hA2 : Continuous (invariantCoeffA2 ε) := by
    rw [invariantCoeffA2_def]; exact continuous_const.mul Real.continuous_cos
  have hA3 : Continuous (invariantCoeffA3 y) := by
    rw [invariantCoeffA3_def]; exact hy0.add (continuous_const.mul hy2)
  have hA4 : Continuous (invariantCoeffA4 y) := by
    rw [invariantCoeffA4_def]; exact hy1.neg
  have hA5 : Continuous (invariantCoeffA5 y) := by
    rw [invariantCoeffA5_def]; exact hy0
  have hA6 : Continuous (invariantCoeffA6 y) := by
    rw [invariantCoeffA6_def]
    exact (continuous_const.mul hy0).mul (hy0.rpow continuous_const fun t ↦ Or.inl (hpos t).ne')
  have ha : Continuous (fun t ↦ (momentumDiscCubic ε y K t).a) := by
    simp_rw [momentumDiscCubic_a]; exact (continuous_const.mul hA5).mul hA6
  have hb : Continuous (fun t ↦ (momentumDiscCubic ε y K t).b) := by
    simp_rw [momentumDiscCubic_b]; exact (hA4.pow 2).sub ((continuous_const.mul hA5).mul hA3)
  have hc : Continuous (fun t ↦ (momentumDiscCubic ε y K t).c) := by
    simp_rw [momentumDiscCubic_c]
    exact ((continuous_const.mul hA2).mul hA4).sub ((continuous_const.mul hA5).mul hA1)
  have hd : Continuous (fun t ↦ (momentumDiscCubic ε y K t).d) := by
    simp_rw [momentumDiscCubic_d]
    exact (hA2.pow 2).add ((continuous_const.mul hA5).mul continuous_const)
  have hfun : bridgeDiscriminant ε y K = fun t ↦
      let P := momentumDiscCubic ε y K t
      18 * P.a * P.b * P.c * P.d - 4 * P.b ^ 3 * P.d + P.b ^ 2 * P.c ^ 2 -
        4 * P.a * P.c ^ 3 - 27 * P.a ^ 2 * P.d ^ 2 :=
    funext (bridgeDiscriminant_eq_remark_formula ε y K)
  rw [hfun]
  exact (((((continuous_const.mul ha).mul hb).mul hc).mul hd).sub
    ((continuous_const.mul (hb.pow 3)).mul hd) |>.add ((hb.pow 2).mul (hc.pow 2)) |>.sub
    ((continuous_const.mul ha).mul (hc.pow 3)) |>.sub
    ((continuous_const.mul (ha.pow 2)).mul (hd.pow 2)))

/-- When `y` is `C²` and strictly positive everywhere, `bridgeWindowSet ε y K` is open in `ℝ`, so
every bridge window decomposes into open intervals (`paper4.tex`, Section 3, lines 533--539). -/
theorem isOpen_bridgeWindowSet {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hpos : ∀ t, 0 < y t)
    (ε K : ℝ) :
    IsOpen (bridgeWindowSet ε y K) := by
  have heq : bridgeWindowSet ε y K = {t | bridgeDiscriminant ε y K t < 0} := by
    ext t
    exact isBridgeTime_iff_bridgeDiscriminant_neg (hpos t) ε K
  rw [heq]
  exact isOpen_lt (continuous_bridgeDiscriminant hy hpos ε K) continuous_const

end Papers.arxiv_2601_10736.Dynamics

end
