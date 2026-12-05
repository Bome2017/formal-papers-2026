module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. I. Jafarov, S. M. Nagiyev, J. Van der
   Jeugt, "Impact of the non-canonical approach to the exact solution of the ideal
   one-dimensional electron gas confined with an anisotropic quantum wire of oscillator-shaped
   profile", arXiv:2605.08986 (v1), https://arxiv.org/abs/2605.08986v1, DOI:
   https://doi.org/10.1140/epjp/s13360-026-07764-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08986.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Non-Canonical Angular Sector and Commutation Relations

Formalizes the non-canonical momentum commutation relations, origin singularity neutralization,
Pöschl–Teller angular ODE reduction, hypergeometric Gegenbauer representation, exact angular
eigenfunctions, `\hat{R}`-parity and `\sqrt{2}` normalization counterexamples with sharp repairs,
and angular `L²([0, 2π])` orthonormality (`arXiv:2605.08986v1`), under standard Lean axioms.

## Source correspondence

* `eij-smn-jvdj-qw-pdm-epjp-final.tex` (`arXiv:2605.08986v1`),
  Section 4 (lines 384–552, 617–622): `\label{p-ncan}`, `\label{scheq-09-m}`..
  `\label{scheq-15-m}`, and Gegenbauer orthogonality.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Complex Set Filter MeasureTheory
open scoped Nat Topology

section NonCanonicalCommutation

private lemma hasDerivAt_abs_rpow {x p : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p / x * |x| ^ p) x := by
  rcases hx.lt_or_gt with hx_neg | hx_pos
  · have h_abs : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 x] (fun t : ℝ ↦ (-t) ^ p) := by
      filter_upwards [eventually_lt_nhds hx_neg] with t ht; rw [abs_of_neg ht]
    have h_nx : 0 < -x := neg_pos.mpr hx_neg
    have h_pow :=
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl h_nx.ne')).comp x (hasDerivAt_id' x).neg
    refine (h_pow.congr_of_eventuallyEq h_abs).congr_deriv ?_
    rw [abs_of_neg hx_neg, show p - 1 = p + (-1) by ring, Real.rpow_add h_nx, Real.rpow_neg_one]
    field_simp [hx, h_nx.ne']
  · have h_abs : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 x] (fun t : ℝ ↦ t ^ p) := by
      filter_upwards [eventually_gt_nhds hx_pos] with t ht; rw [abs_of_pos ht]
    refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx_pos.ne')).congr_of_eventuallyEq
      h_abs).congr_deriv ?_
    rw [abs_of_pos hx_pos, show p - 1 = p + (-1) by ring, Real.rpow_add hx_pos, Real.rpow_neg_one]
    field_simp [hx]

/-- At `\gamma = 1/2`, `momNonCanX2D` reduces to `momCanX2D`. -/
theorem momNonCanX2D_half (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    momNonCanX2D ℏ (1 / 2) u x y = momCanX2D ℏ u x y := by simp [momNonCanX2D_def]

/-- At `\gamma = 1/2`, `momNonCanY2D` reduces to `momCanY2D`. -/
theorem momNonCanY2D_half (ℏ : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    momNonCanY2D ℏ (1 / 2) u x y = momCanY2D ℏ u x y := by simp [momNonCanY2D_def]

/-- Non-canonical commutation relation
`[\hat{p}_x^p, \hat{x}] = -i\hbar [1 + (2\gamma - 1)\hat{R}]` away from `x = 0`. -/
theorem momNonCanX2D_comm_x {ℏ γ : ℝ} {u : ℝ × ℝ → ℂ} {x y : ℝ} (hx : x ≠ 0)
    (hu : DifferentiableAt ℝ (fun t : ℝ ↦ u (t, y)) x) :
    momNonCanX2D ℏ γ (fun p ↦ (p.1 : ℂ) * u p) x y - (x : ℂ) * momNonCanX2D ℏ γ u x y =
      -(Complex.I * (ℏ : ℂ)) * (u (x, y) + ((2 * γ - 1 : ℝ) : ℂ) * reflectionXY u x y) := by
  have h_prod := (hasDerivAt_id' x).ofReal_comp.fun_mul hu.hasDerivAt
  rw [momNonCanX2D_def, momNonCanX2D_def, momCanX2D_def, momCanX2D_def, partialX2D_def,
    partialX2D_def]
  dsimp only; rw [h_prod.deriv, reflectionXY_apply, reflectionXY_apply]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast; field_simp [hxC]; ring

/-- Non-canonical commutation relation
`[\hat{p}_y^p, \hat{y}] = -i\hbar [1 + (2\gamma - 1)\hat{R}]` away from `y = 0`. -/
theorem momNonCanY2D_comm_y {ℏ γ : ℝ} {u : ℝ × ℝ → ℂ} {x y : ℝ} (hy : y ≠ 0)
    (hu : DifferentiableAt ℝ (fun t : ℝ ↦ u (x, t)) y) :
    momNonCanY2D ℏ γ (fun p ↦ (p.2 : ℂ) * u p) x y - (y : ℂ) * momNonCanY2D ℏ γ u x y =
      -(Complex.I * (ℏ : ℂ)) * (u (x, y) + ((2 * γ - 1 : ℝ) : ℂ) * reflectionXY u x y) := by
  have h_prod := (hasDerivAt_id' y).ofReal_comp.fun_mul hu.hasDerivAt
  rw [momNonCanY2D_def, momNonCanY2D_def, momCanY2D_def, momCanY2D_def, partialY2D_def,
    partialY2D_def]
  dsimp only; rw [h_prod.deriv, reflectionXY_apply, reflectionXY_apply]
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  push_cast; field_simp [hyC]; ring

/-- Cancellation of the `1 / x` singularity in `\hat{p}_x^p` on wavefunctions with factor
`|x|^{\gamma - 1/2}` and `\hat{R}`-even cofactor `v(-x, -y) = v(x, y)`. -/
theorem momNonCanX2D_rpow_factor {ℏ γ : ℝ} {v : ℝ × ℝ → ℂ} {x y : ℝ} (hx : x ≠ 0)
    (hR : reflectionXY v x y = v (x, y)) (hv : DifferentiableAt ℝ (fun t : ℝ ↦ v (t, y)) x) :
    momNonCanX2D ℏ γ (fun p ↦ ((|p.1| ^ (γ - 1 / 2) : ℝ) : ℂ) * v p) x y =
      -(Complex.I * (ℏ : ℂ)) * ((|x| ^ (γ - 1 / 2) : ℝ) : ℂ) * partialX2D v x y := by
  have h_prod := (hasDerivAt_abs_rpow (p := γ - 1 / 2) hx).ofReal_comp.fun_mul hv.hasDerivAt
  rw [momNonCanX2D_def, momCanX2D_def, partialX2D_def, partialX2D_def]
  dsimp only; rw [h_prod.deriv, reflectionXY_apply]
  rw [reflectionXY_apply] at hR; rw [hR, abs_neg]; push_cast; ring

/-- Cancellation of the `1 / y` singularity in `\hat{p}_y^p` on wavefunctions with factor
`|y|^{\gamma - 1/2}` and `\hat{R}`-even cofactor `v(-x, -y) = v(x, y)`. -/
theorem momNonCanY2D_rpow_factor {ℏ γ : ℝ} {v : ℝ × ℝ → ℂ} {x y : ℝ} (hy : y ≠ 0)
    (hR : reflectionXY v x y = v (x, y)) (hv : DifferentiableAt ℝ (fun t : ℝ ↦ v (x, t)) y) :
    momNonCanY2D ℏ γ (fun p ↦ ((|p.2| ^ (γ - 1 / 2) : ℝ) : ℂ) * v p) x y =
      -(Complex.I * (ℏ : ℂ)) * ((|y| ^ (γ - 1 / 2) : ℝ) : ℂ) * partialY2D v x y := by
  have h_prod := (hasDerivAt_abs_rpow (p := γ - 1 / 2) hy).ofReal_comp.fun_mul hv.hasDerivAt
  rw [momNonCanY2D_def, momCanY2D_def, partialY2D_def, partialY2D_def]
  dsimp only; rw [h_prod.deriv, reflectionXY_apply]
  rw [reflectionXY_apply] at hR; rw [hR, abs_neg]; push_cast; ring

/-- Origin singularity neutralization for `1/2 < \gamma`:
`\hat{p}_x^p(|x|^{\gamma - 1/2} v) \to 0` as `x \to 0` (`x \ne 0`) when `v` is `\hat{R}`-even
and `C^1` near `x = 0`. -/
theorem tendsto_momNonCanX2D_rpow_factor_zero {ℏ γ : ℝ} (hγ : 1 / 2 < γ)
    {v : ℝ × ℝ → ℂ} {y : ℝ} {c : ℂ} (hR : ∀ t ≠ 0, reflectionXY v t y = v (t, y))
    (hv : ∀ᶠ t in 𝓝[≠] 0, DifferentiableAt ℝ (fun s : ℝ ↦ v (s, y)) t)
    (hlim : Tendsto (fun t : ℝ ↦ partialX2D v t y) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun x : ℝ ↦
      momNonCanX2D ℏ γ (fun p ↦ ((|p.1| ^ (γ - 1 / 2) : ℝ) : ℂ) * v p) x y)
      (𝓝[≠] 0) (𝓝 0) := by
  have h_ev : (fun x : ℝ ↦
      momNonCanX2D ℏ γ (fun p ↦ ((|p.1| ^ (γ - 1 / 2) : ℝ) : ℂ) * v p) x y) =ᶠ[𝓝[≠] 0]
      (fun x : ℝ ↦ -(Complex.I * (ℏ : ℂ)) * ((|x| ^ (γ - 1 / 2) : ℝ) : ℂ) *
        partialX2D v x y) := by
    filter_upwards [self_mem_nhdsWithin, hv] with x hx hvx
    exact momNonCanX2D_rpow_factor hx (hR x hx) hvx
  have h_abs : Tendsto (fun x : ℝ ↦ |x| ^ (γ - 1 / 2)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h_lim := (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.rpow_const
      (p := γ - 1 / 2) (Or.inr (by linarith))
    rwa [abs_zero, Real.zero_rpow (by linarith : γ - 1 / 2 ≠ 0)] at h_lim
  have h_cabs : Tendsto (fun x : ℝ ↦ ((|x| ^ (γ - 1 / 2) : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp h_abs).mono_left nhdsWithin_le_nhds
  refine Tendsto.congr' h_ev.symm ?_
  simpa using ((tendsto_const_nhds (x := -(Complex.I * (ℏ : ℂ)))).mul h_cabs).mul hlim

end NonCanonicalCommutation

section PoschlTellerReduction

private lemma hasDerivAt_one_sub_sq_rpow (A : ℝ) {η : ℝ} (h_pos : 0 < 1 - η ^ 2) :
    let χ : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ A
    (∀ᶠ t in 𝓝 η, DifferentiableAt ℝ χ t) ∧
    (deriv χ =ᶠ[𝓝 η] fun t ↦ -2 * A * t * (1 - t ^ 2) ^ (A - 1)) ∧
    HasDerivAt (fun t ↦ -2 * A * t * (1 - t ^ 2) ^ (A - 1))
      (-2 * A * (1 - η ^ 2) ^ (A - 1) +
        (-2 * A * η) * ((A - 1) * (1 - η ^ 2) ^ (A - 2) * (-2 * η))) η := by
  intro χ
  have h_ev_pos : ∀ᶠ t in 𝓝 η, 0 < 1 - t ^ 2 :=
    (continuous_const.sub (continuous_pow 2)).continuousAt.eventually (Ioi_mem_nhds h_pos)
  have h_d1 : ∀ {t : ℝ}, 0 < 1 - t ^ 2 →
      HasDerivAt χ (-2 * A * t * (1 - t ^ 2) ^ (A - 1)) t := fun {t} ht ↦ by
    have h_base : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    exact (h_base.rpow_const (Or.inl ht.ne')).congr_deriv (by ring)
  have h_base_η : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * η) η :=
    ((hasDerivAt_const η (1 : ℝ)).fun_sub (hasDerivAt_pow 2 η)).congr_deriv (by ring)
  have h_pow1_η : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ (A - 1))
      ((A - 1) * (1 - η ^ 2) ^ (A - 2) * (-2 * η)) η :=
    (h_base_η.rpow_const (p := A - 1) (Or.inl h_pos.ne')).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h_ev_pos] with t ht; exact (h_d1 ht).differentiableAt
  · filter_upwards [h_ev_pos] with t ht; exact (h_d1 ht).deriv
  · exact (((hasDerivAt_id' η).const_mul (-2 * A)).fun_mul h_pow1_η).congr_deriv (by ring)

/-- Transformation of the Pöschl–Teller angular differential operator under `\eta = \cos(2\theta)`
away from `\cos\theta = 0` and `\sin\theta = 0`. -/
theorem poschlTellerODE_comp_cos_two (γ mu : ℝ) {ψ : ℝ → ℝ} {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    (hψ : ∀ᶠ η in 𝓝 (Real.cos (2 * θ)), DifferentiableAt ℝ ψ η)
    (hψ' : DifferentiableAt ℝ (deriv ψ) (Real.cos (2 * θ))) :
    deriv (deriv (fun t : ℝ ↦ ψ (Real.cos (2 * t)))) θ -
        (γ - 1 / 2) * (γ + 1 / 2) * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) *
          ψ (Real.cos (2 * θ)) +
        mu ^ 2 * ψ (Real.cos (2 * θ)) =
      4 * (1 - Real.cos (2 * θ) ^ 2) * deriv (deriv ψ) (Real.cos (2 * θ)) -
        4 * Real.cos (2 * θ) * deriv ψ (Real.cos (2 * θ)) +
        (mu ^ 2 - (4 * γ ^ 2 - 1) / (1 - Real.cos (2 * θ) ^ 2)) * ψ (Real.cos (2 * θ)) := by
  have h_cont : ContinuousAt (fun t : ℝ ↦ Real.cos (2 * t)) θ :=
    Real.continuous_cos.continuousAt.comp (continuous_const_mul 2).continuousAt
  have h_cos2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t :=
    fun t ↦ ((Real.hasDerivAt_cos (2 * t)).comp t
      (by simpa using (hasDerivAt_id' t).const_mul 2)).congr_deriv (by ring)
  have h_d1_ev : deriv (fun t : ℝ ↦ ψ (Real.cos (2 * t))) =ᶠ[𝓝 θ]
      (fun t : ℝ ↦ (-2 * Real.sin (2 * t)) * deriv ψ (Real.cos (2 * t))) := by
    filter_upwards [h_cont.tendsto.eventually hψ] with t ht
    have hd : HasDerivAt (fun s : ℝ ↦ ψ (Real.cos (2 * s)))
        (deriv ψ (Real.cos (2 * t)) * (-2 * Real.sin (2 * t))) t :=
      ht.hasDerivAt.comp t (h_cos2 t)
    rw [hd.deriv, mul_comm]
  have h_sin2 : HasDerivAt (fun t : ℝ ↦ -2 * Real.sin (2 * t)) (-4 * Real.cos (2 * θ)) θ :=
    (((Real.hasDerivAt_sin (2 * θ)).comp θ
      (by simpa using (hasDerivAt_id' θ).const_mul 2)).const_mul (-2)).congr_deriv (by ring)
  have h_dψ := hψ'.hasDerivAt
  have h_dd := h_dψ.comp θ (h_cos2 θ)
  change HasDerivAt (fun t : ℝ ↦ deriv ψ (Real.cos (2 * t)))
      (deriv (deriv ψ) (Real.cos (2 * θ)) * (-2 * Real.sin (2 * θ))) θ at h_dd
  rw [h_d1_ev.deriv_eq, (h_sin2.fun_mul h_dd).deriv]
  have h_sin2_eq : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * θ)]
  have h_trig_inv : 1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2 =
      4 / (1 - Real.cos (2 * θ) ^ 2) := by
    rw [← h_sin2_eq, Real.sin_two_mul]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp [hcos, hsin]; linear_combination 4 * hsc
  rw [h_trig_inv]
  linear_combination 4 * deriv (deriv ψ) (Real.cos (2 * θ)) * h_sin2_eq

/-- Product-rule expansion under the boundary substitution `\Phi(\eta) = \chi(\eta)\xi(\eta)`. -/
theorem scheq12_product_rule (γ mu : ℝ) {χ ξ : ℝ → ℝ} {η : ℝ}
    (hχ : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ χ t)
    (hξ : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ ξ t)
    (hχ' : DifferentiableAt ℝ (deriv χ) η) (hξ' : DifferentiableAt ℝ (deriv ξ) η) :
    4 * (1 - η ^ 2) * deriv (deriv (fun t : ℝ ↦ χ t * ξ t)) η -
        4 * η * deriv (fun t : ℝ ↦ χ t * ξ t) η +
        (mu ^ 2 - (4 * γ ^ 2 - 1) / (1 - η ^ 2)) * (χ η * ξ η) =
      4 * (1 - η ^ 2) * χ η * deriv (deriv ξ) η +
        4 * (2 * (1 - η ^ 2) * deriv χ η - η * χ η) * deriv ξ η +
        (4 * (1 - η ^ 2) * deriv (deriv χ) η - 4 * η * deriv χ η +
          (mu ^ 2 - (4 * γ ^ 2 - 1) / (1 - η ^ 2)) * χ η) * ξ η := by
  have h_d1_ev : deriv (fun t : ℝ ↦ χ t * ξ t) =ᶠ[𝓝 η]
      (fun t : ℝ ↦ deriv χ t * ξ t + χ t * deriv ξ t) := by
    filter_upwards [hχ, hξ] with t htχ htξ
    exact (htχ.hasDerivAt.fun_mul htξ.hasDerivAt).deriv
  have h_d2 : HasDerivAt (fun t : ℝ ↦ deriv χ t * ξ t + χ t * deriv ξ t)
      (deriv (deriv χ) η * ξ η + deriv χ η * deriv ξ η +
        (deriv χ η * deriv ξ η + χ η * deriv (deriv ξ) η)) η :=
    (hχ'.hasDerivAt.fun_mul hξ.self_of_nhds.hasDerivAt).fun_add
      (hχ.self_of_nhds.hasDerivAt.fun_mul hξ'.hasDerivAt)
  rw [h_d1_ev.deriv_eq, h_d2.deriv, h_d1_ev.eq_of_nhds]; ring

/-- Quadratic indicial equation `4A^2 - 2A - (\gamma^2 - 1/4) = 0`. -/
theorem chi_ansatz_quadratic (γ A : ℝ) :
    4 * A ^ 2 - 2 * A - (γ ^ 2 - 1 / 4) = 0 ↔
      A = (1 + 2 * γ) / 4 ∨ A = (1 - 2 * γ) / 4 := by
  have h_fac : 4 * A ^ 2 - 2 * A - (γ ^ 2 - 1 / 4) =
      4 * (A - (1 + 2 * γ) / 4) * (A - (1 - 2 * γ) / 4) := by ring
  rw [h_fac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]; norm_num

/-- Verification that `A = (1 + 2\gamma) / 4` solves `4A^2 - 2A - (\gamma^2 - 1/4) = 0`. -/
theorem chi_ansatz_root (γ : ℝ) :
    4 * ((1 + 2 * γ) / 4) ^ 2 - 2 * ((1 + 2 * γ) / 4) - (γ ^ 2 - 1 / 4) = 0 :=
  (chi_ansatz_quadratic γ ((1 + 2 * γ) / 4)).mpr (Or.inl rfl)

/-- Reduction via `\chi(\eta) = (1 - \eta^2)^{(\gamma + 1/2)/2}` to the Gegenbauer-form ODE
for `|\eta| < 1`. -/
theorem scheq13_rpow_reduction (γ mu : ℝ) {ξ : ℝ → ℝ} {η : ℝ} (hη : |η| < 1)
    (hξ : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ ξ t) (hξ' : DifferentiableAt ℝ (deriv ξ) η) :
    let χ : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ ((γ + 1 / 2) / 2)
    4 * (1 - η ^ 2) * deriv (deriv (fun t : ℝ ↦ χ t * ξ t)) η -
        4 * η * deriv (fun t : ℝ ↦ χ t * ξ t) η +
        (mu ^ 2 - (4 * γ ^ 2 - 1) / (1 - η ^ 2)) * (χ η * ξ η) =
      4 * χ η * ((1 - η ^ 2) * deriv (deriv ξ) η - (2 * γ + 2) * η * deriv ξ η +
        ((mu / 2) ^ 2 - (γ + 1 / 2) ^ 2) * ξ η) := by
  intro χ; set A : ℝ := (γ + 1 / 2) / 2
  have h_pos : 0 < 1 - η ^ 2 := by nlinarith [abs_lt.mp hη]
  obtain ⟨hχ, hχ'_ev, h_mul_η⟩ := hasDerivAt_one_sub_sq_rpow A h_pos
  have hχ' : DifferentiableAt ℝ (deriv χ) η :=
    h_mul_η.differentiableAt.congr_of_eventuallyEq hχ'_ev
  rw [scheq12_product_rule γ mu hχ hξ hχ' hξ', hχ'_ev.deriv_eq, h_mul_η.deriv, hχ'_ev.eq_of_nhds]
  have h_rpow1 : (1 - η ^ 2) ^ (A - 1) = (1 - η ^ 2) ^ A / (1 - η ^ 2) := by
    rw [show A - 1 = A + (-1) by ring, Real.rpow_add h_pos, Real.rpow_neg_one, div_eq_mul_inv]
  have h_rpow2 : (1 - η ^ 2) ^ (A - 2) = (1 - η ^ 2) ^ A / (1 - η ^ 2) ^ 2 := by
    rw [show A - 2 = A + (-2) by ring, Real.rpow_add h_pos, Real.rpow_neg h_pos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  rw [h_rpow1, h_rpow2]; dsimp only [χ, A]; field_simp [h_pos.ne']; ring

/-- Pointwise evaluation of the Gegenbauer second-order ODE. -/
theorem gegenbauerPoly_eval_ode (lam : ℝ) (m : ℕ) (η : ℝ) :
    (1 - η ^ 2) * deriv (deriv (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam m).eval t)) η -
      (2 * lam + 1) * η * deriv (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam m).eval t) η +
      (m : ℝ) * ((m : ℝ) + 2 * lam) * (Polynomial.gegenbauerPoly ℝ lam m).eval η = 0 := by
  have h_d1 : (deriv fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam m).eval t) =
      fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam m).derivative.eval t := by
    ext t; exact (Polynomial.gegenbauerPoly ℝ lam m).deriv
  have h_d2 : deriv (deriv fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam m).eval t) η =
      (Polynomial.gegenbauerPoly ℝ lam m).derivative.derivative.eval η := by
    rw [h_d1]; exact (Polynomial.gegenbauerPoly ℝ lam m).derivative.deriv
  rw [h_d2, (Polynomial.gegenbauerPoly ℝ lam m).deriv]
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] using
    congrArg (Polynomial.eval η) (Polynomial.gegenbauerPoly_ode ℝ lam m)

/-- Eigenvalue matching `(m^{(o)} / 2)^2 - (\gamma + 1/2)^2 = m(m + 2(\gamma + 1/2))`. -/
theorem nonCanonicalOddQuantumNum_eigenvalue (γ : ℝ) (m : ℕ) :
    (nonCanonicalOddQuantumNum γ m / 2) ^ 2 - (γ + 1 / 2) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 2 * (γ + 1 / 2)) := by rw [nonCanonicalOddQuantumNum_def]; ring

/-- Eigenvalue matching `(m^{(e)} / 2)^2 - (\gamma - 1/2)^2 = m(m + 2(\gamma - 1/2))`. -/
theorem nonCanonicalEvenQuantumNum_eigenvalue (γ : ℝ) (m : ℕ) :
    (nonCanonicalEvenQuantumNum γ m / 2) ^ 2 - (γ - 1 / 2) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 2 * (γ - 1 / 2)) := by rw [nonCanonicalEvenQuantumNum_def]; ring

/-- Hypergeometric representation of `C_m^{\lambda}(\eta)` for `0 < \lambda`. -/
theorem gegenbauerPoly_eval_eq_ordinaryHypergeometric {lam : ℝ} (hlam : 0 < lam)
    (m : ℕ) (η : ℝ) :
    (Polynomial.gegenbauerPoly ℝ lam m).eval η =
      ((ascPochhammer ℝ m).eval (2 * lam) / (m ! : ℝ)) *
        ordinaryHypergeometric (-(m : ℝ)) ((m : ℝ) + 2 * lam) (lam + 1 / 2) ((1 - η) / 2) := by
  have hα : ∀ k < m, (lam - 1 / 2) + 1 + (k : ℝ) ≠ 0 := fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h_jac := Polynomial.jacobiPoly_eval_eq_ordinaryHypergeometric
    (K := ℝ) (lam - 1 / 2) (lam - 1 / 2) m hα η
  have h_bridge := congrArg (Polynomial.eval η)
    (Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly hlam m)
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h_bridge
  have h_poch : ∀ s : ℝ, (m ! : ℝ) * Ring.choose (s + m - 1) m = (ascPochhammer ℝ m).eval s :=
    fun s ↦ by
      have h1 : (m ! : ℝ) * Ring.multichoose s m = (ascPochhammer ℕ m).smeval s := by
        simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer s m
      rwa [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval] at h1
  have h_poch1 := h_poch (lam + 1 / 2)
  rw [show (lam + 1 / 2) + (m : ℝ) - 1 = (m : ℝ) + lam - 1 / 2 by ring] at h_poch1
  have h_poch2 := h_poch (2 * lam)
  rw [show (2 * lam) + (m : ℝ) - 1 = (m : ℝ) + 2 * lam - 1 by ring] at h_poch2
  have h_poch1_ne : (ascPochhammer ℝ m).eval (lam + 1 / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hkc⟩; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have h_cho1_ne : Ring.choose ((m : ℝ) + lam - 1 / 2) m ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h_poch1; exact h_poch1_ne h_poch1.symm
  rw [h_bridge, h_jac, show lam - 1 / 2 + (m : ℝ) = (m : ℝ) + lam - 1 / 2 by ring,
    show (m : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 = (m : ℝ) + 2 * lam by ring,
    show (lam - 1 / 2 : ℝ) + 1 = lam + 1 / 2 by ring,
    show Ring.choose ((m : ℝ) + 2 * lam - 1) m = (ascPochhammer ℝ m).eval (2 * lam) / (m ! : ℝ)
      from (eq_div_iff hm_ne).mpr (by rw [mul_comm]; exact h_poch2)]
  rw [← mul_assoc, div_mul_cancel₀ _ h_cho1_ne]

end PoschlTellerReduction

section AngularEigenfunctionsAndParityErratum

private noncomputable def phiGeg (lam : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  (1 - Real.cos (2 * θ) ^ 2) ^ (lam / 2) *
    (Polynomial.gegenbauerPoly ℝ lam m).eval (Real.cos (2 * θ))

private lemma phiGeg_ode (lam : ℝ) (m : ℕ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    deriv (deriv (phiGeg lam m)) θ -
        (lam - 1) * lam * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) * phiGeg lam m θ +
        (2 * (m : ℝ) + 2 * lam) ^ 2 * phiGeg lam m θ = 0 := by
  set γ : ℝ := lam - 1 / 2; set mu : ℝ := 2 * (m : ℝ) + 2 * lam; set η : ℝ := Real.cos (2 * θ)
  have h_sin2_eq : Real.sin (2 * θ) ^ 2 = 1 - η ^ 2 := by
    dsimp [η]; linarith [Real.sin_sq_add_cos_sq (2 * θ)]
  have h_sin2_pos : 0 < 1 - η ^ 2 := by
    rw [← h_sin2_eq, Real.sin_two_mul]
    exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hsin) hcos)
  have hη : |η| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  set χ : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ ((γ + 1 / 2) / 2)
  set ξ : ℝ → ℝ := fun t ↦ (Polynomial.gegenbauerPoly ℝ lam m).eval t
  set ψ : ℝ → ℝ := fun t ↦ χ t * ξ t
  have h_eq : phiGeg lam m = fun t ↦ ψ (Real.cos (2 * t)) := by ext t; simp [phiGeg, ψ, χ, ξ, γ]
  obtain ⟨hχ, hχ'_ev, h_mul_η⟩ := hasDerivAt_one_sub_sq_rpow ((γ + 1 / 2) / 2) h_sin2_pos
  have hξ : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ ξ t :=
    Filter.Eventually.of_forall fun _ ↦ (Polynomial.gegenbauerPoly ℝ lam m).differentiableAt
  have hχ' : DifferentiableAt ℝ (deriv χ) η :=
    h_mul_η.differentiableAt.congr_of_eventuallyEq hχ'_ev
  have hξ' : DifferentiableAt ℝ (deriv ξ) η := by
    have h_eq' : deriv ξ = fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam m).derivative.eval t := by
      ext t; exact (Polynomial.gegenbauerPoly ℝ lam m).deriv
    rw [h_eq']; exact (Polynomial.gegenbauerPoly ℝ lam m).derivative.differentiableAt
  have hψ : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ ψ t := by
    filter_upwards [hχ, hξ] with t htχ htξ; exact htχ.mul htξ
  have hψ_deriv_ev : deriv ψ =ᶠ[𝓝 η] (fun t : ℝ ↦ deriv χ t * ξ t + χ t * deriv ξ t) := by
    filter_upwards [hχ, hξ] with t htχ htξ; exact (htχ.hasDerivAt.fun_mul htξ.hasDerivAt).deriv
  have hψ' : DifferentiableAt ℝ (deriv ψ) η :=
    ((hχ'.fun_mul hξ.self_of_nhds).fun_add (hχ.self_of_nhds.fun_mul hξ')).congr_of_eventuallyEq
      hψ_deriv_ev
  rw [h_eq]
  change deriv (deriv (fun t : ℝ ↦ ψ (Real.cos (2 * t)))) θ -
      (lam - 1) * lam * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) * ψ η + mu ^ 2 * ψ η = 0
  rw [show (lam - 1) * lam = (γ - 1 / 2) * (γ + 1 / 2) by dsimp [γ]; ring,
    poschlTellerODE_comp_cos_two γ mu hcos hsin hψ hψ']
  change 4 * (1 - η ^ 2) * deriv (deriv (fun t ↦ χ t * ξ t)) η -
      4 * η * deriv (fun t ↦ χ t * ξ t) η +
      (mu ^ 2 - (4 * γ ^ 2 - 1) / (1 - η ^ 2)) * (χ η * ξ η) = 0
  rw [scheq13_rpow_reduction γ mu hη hξ hξ', show 2 * γ + 2 = 2 * lam + 1 by dsimp [γ]; ring,
    show (mu / 2) ^ 2 - (γ + 1 / 2) ^ 2 = (m : ℝ) * ((m : ℝ) + 2 * lam) by dsimp [mu, γ]; ring]
  dsimp [ξ]; rw [gegenbauerPoly_eval_ode lam m η, mul_zero]

private lemma eventually_nonneg_iff_of_ne_zero {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContinuousAt f θ) (hne : f θ ≠ 0) :
    ∀ᶠ t in 𝓝 θ, (0 ≤ f t ↔ 0 ≤ f θ) := by
  rcases hne.lt_or_gt with h | h
  · filter_upwards [hf.eventually (Iio_mem_nhds h)] with t ht; simp [not_le.mpr ht, not_le.mpr h]
  · filter_upwards [hf.eventually (Ioi_mem_nhds h)] with t ht; simp [ht.le, h.le]

private lemma oddParityPhaseSign_eventuallyEq (m : ℕ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    oddParityPhaseSign m =ᶠ[𝓝 θ] fun _ ↦ oddParityPhaseSign m θ := by
  have hs := eventually_nonneg_iff_of_ne_zero Real.continuous_sin.continuousAt hsin
  have hp := eventually_nonneg_iff_of_ne_zero
    (Real.continuous_cos.continuousAt.fun_mul Real.continuous_sin.continuousAt)
    (mul_ne_zero hcos hsin)
  filter_upwards [hs, hp] with t hts htp
  simp [oddParityPhaseSign_def, paperPhaseSign_def, hts, htp]

private lemma paperPhaseSign_eventuallyEq (m : ℕ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    paperPhaseSign m =ᶠ[𝓝 θ] fun _ ↦ paperPhaseSign m θ := by
  have hp := eventually_nonneg_iff_of_ne_zero
    (Real.continuous_cos.continuousAt.fun_mul Real.continuous_sin.continuousAt)
    (mul_ne_zero hcos hsin)
  filter_upwards [hp] with t htp; simp [paperPhaseSign_def, htp]

private lemma angularWavefn_ode_of_norm (f normFn : ℝ → ℝ) (lam : ℝ) (m : ℕ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    (h_norm_ev : normFn =ᶠ[𝓝 θ] fun _ ↦ normFn θ)
    (h_eq : ∀ t, f t = normFn t * phiGeg lam m t) :
    deriv (deriv f) θ - (lam - 1) * lam * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) * f θ =
      -((2 * (m : ℝ) + 2 * lam) ^ 2) * f θ := by
  have h_fn_ev : f =ᶠ[𝓝 θ] fun t ↦ normFn θ * phiGeg lam m t := by
    filter_upwards [h_norm_ev] with t ht; rw [h_eq t, ht]
  have h_d1 : deriv f =ᶠ[𝓝 θ] fun t ↦ normFn θ * deriv (phiGeg lam m) t := by
    filter_upwards [h_fn_ev.deriv] with t ht; rw [ht, deriv_const_mul_field]
  rw [h_d1.deriv_eq, deriv_const_mul_field, h_eq θ]
  linear_combination normFn θ * phiGeg_ode lam m hcos hsin

/-- Exact Pöschl–Teller angular ODE for `nonCanonicalOddAngularWavefn` on open quadrants
`\cos\theta \ne 0, \sin\theta \ne 0`. -/
theorem nonCanonicalOddAngularWavefn_ode (γ : ℝ) (m : ℕ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    deriv (deriv (nonCanonicalOddAngularWavefn γ m)) θ -
        (γ - 1 / 2) * (γ + 1 / 2) * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) *
          nonCanonicalOddAngularWavefn γ m θ =
      -(nonCanonicalOddQuantumNum γ m ^ 2) * nonCanonicalOddAngularWavefn γ m θ := by
  have h := angularWavefn_ode_of_norm (nonCanonicalOddAngularWavefn γ m)
    (nonCanonicalOddAngNorm γ m) (γ + 1 / 2) m hcos hsin
    (by filter_upwards [oddParityPhaseSign_eventuallyEq m hcos hsin] with t ht
        rw [nonCanonicalOddAngNorm_def, nonCanonicalOddAngNorm_def, ht])
    fun t ↦ by rw [nonCanonicalOddAngularWavefn_def, phiGeg, mul_assoc]
  rwa [show γ + 1 / 2 - 1 = γ - 1 / 2 by ring,
    show 2 * (m : ℝ) + 2 * (γ + 1 / 2) = nonCanonicalOddQuantumNum γ m by
      rw [nonCanonicalOddQuantumNum_def]; ring] at h

/-- Exact Pöschl–Teller angular ODE for `nonCanonicalEvenAngularWavefn` on open quadrants
`\cos\theta \ne 0, \sin\theta \ne 0`. -/
theorem nonCanonicalEvenAngularWavefn_ode (γ : ℝ) (m : ℕ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    deriv (deriv (nonCanonicalEvenAngularWavefn γ m)) θ -
        (γ - 1 / 2) * (γ - 3 / 2) * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) *
          nonCanonicalEvenAngularWavefn γ m θ =
      -(nonCanonicalEvenQuantumNum γ m ^ 2) * nonCanonicalEvenAngularWavefn γ m θ := by
  have h := angularWavefn_ode_of_norm (nonCanonicalEvenAngularWavefn γ m)
    (nonCanonicalEvenAngNorm γ m) (γ - 1 / 2) m hcos hsin
    (by filter_upwards [paperPhaseSign_eventuallyEq m hcos hsin] with t ht
        rw [nonCanonicalEvenAngNorm_def, nonCanonicalEvenAngNorm_def, ht])
    fun t ↦ by rw [nonCanonicalEvenAngularWavefn_def, phiGeg, mul_assoc]
  rwa [show γ - 1 / 2 - 1 = γ - 3 / 2 by ring, mul_comm (γ - 3 / 2) (γ - 1 / 2),
    show 2 * (m : ℝ) + 2 * (γ - 1 / 2) = nonCanonicalEvenQuantumNum γ m by
      rw [nonCanonicalEvenQuantumNum_def]; ring] at h

/-- Literal `nonCanonicalOddAngularWavefnPaper` also satisfies the odd-sector angular ODE on
open quadrants. -/
theorem nonCanonicalOddAngularWavefnPaper_ode (γ : ℝ) (m : ℕ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    deriv (deriv (nonCanonicalOddAngularWavefnPaper γ m)) θ -
        (γ - 1 / 2) * (γ + 1 / 2) * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) *
          nonCanonicalOddAngularWavefnPaper γ m θ =
      -(nonCanonicalOddQuantumNum γ m ^ 2) * nonCanonicalOddAngularWavefnPaper γ m θ := by
  have h := angularWavefn_ode_of_norm (nonCanonicalOddAngularWavefnPaper γ m)
    (nonCanonicalOddAngNormPaper γ m) (γ + 1 / 2) m hcos hsin
    (by filter_upwards [paperPhaseSign_eventuallyEq m hcos hsin] with t ht
        rw [nonCanonicalOddAngNormPaper_def, nonCanonicalOddAngNormPaper_def, ht])
    fun t ↦ by rw [nonCanonicalOddAngularWavefnPaper_def, phiGeg, mul_assoc]
  rwa [show γ + 1 / 2 - 1 = γ - 1 / 2 by ring,
    show 2 * (m : ℝ) + 2 * (γ + 1 / 2) = nonCanonicalOddQuantumNum γ m by
      rw [nonCanonicalOddQuantumNum_def]; ring] at h

/-- Literal `nonCanonicalEvenAngularWavefnPaper` also satisfies the even-sector angular ODE on
open quadrants. -/
theorem nonCanonicalEvenAngularWavefnPaper_ode (γ : ℝ) (m : ℕ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    deriv (deriv (nonCanonicalEvenAngularWavefnPaper γ m)) θ -
        (γ - 1 / 2) * (γ - 3 / 2) * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) *
          nonCanonicalEvenAngularWavefnPaper γ m θ =
      -(nonCanonicalEvenQuantumNum γ m ^ 2) * nonCanonicalEvenAngularWavefnPaper γ m θ := by
  have h := angularWavefn_ode_of_norm (nonCanonicalEvenAngularWavefnPaper γ m)
    (nonCanonicalEvenAngNormPaper γ m) (γ - 1 / 2) m hcos hsin
    (by filter_upwards [paperPhaseSign_eventuallyEq m hcos hsin] with t ht
        rw [nonCanonicalEvenAngNormPaper_def, nonCanonicalEvenAngNormPaper_def, ht])
    fun t ↦ by rw [nonCanonicalEvenAngularWavefnPaper_def, phiGeg, mul_assoc]
  rwa [show γ - 1 / 2 - 1 = γ - 3 / 2 by ring, mul_comm (γ - 3 / 2) (γ - 1 / 2),
    show 2 * (m : ℝ) + 2 * (γ - 1 / 2) = nonCanonicalEvenQuantumNum γ m by
      rw [nonCanonicalEvenQuantumNum_def]; ring] at h

private lemma cos_two_add_two_pi (θ : ℝ) :
    Real.cos (2 * (θ + 2 * Real.pi)) = Real.cos (2 * θ) := by
  rw [show 2 * (θ + 2 * Real.pi) = (2 * θ + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi]

/-- `2\pi`-periodicity of `nonCanonicalOddAngularWavefn`. -/
@[simp]
theorem nonCanonicalOddAngularWavefn_add_two_pi (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalOddAngularWavefn γ m (θ + 2 * Real.pi) =
      nonCanonicalOddAngularWavefn γ m θ := by
  rw [nonCanonicalOddAngularWavefn_def, nonCanonicalOddAngularWavefn_def,
    nonCanonicalOddAngNorm_def, nonCanonicalOddAngNorm_def, oddParityPhaseSign_add_two_pi,
    cos_two_add_two_pi]

/-- `2\pi`-periodicity of `nonCanonicalEvenAngularWavefn`. -/
@[simp]
theorem nonCanonicalEvenAngularWavefn_add_two_pi (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalEvenAngularWavefn γ m (θ + 2 * Real.pi) =
      nonCanonicalEvenAngularWavefn γ m θ := by
  rw [nonCanonicalEvenAngularWavefn_def, nonCanonicalEvenAngularWavefn_def,
    nonCanonicalEvenAngNorm_def, nonCanonicalEvenAngNorm_def, paperPhaseSign_add_two_pi,
    cos_two_add_two_pi]

/-- Literal source phase `paperPhaseSign` is `1` on quadrant I `(0, \pi/2)`. -/
theorem paperPhaseSign_quadI (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    paperPhaseSign m θ = 1 := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  simp [paperPhaseSign_def, (mul_pos hc hs).le]

/-- Literal source phase `paperPhaseSign` is `(-1)^m` on quadrant II `(\pi/2, \pi)`. -/
theorem paperPhaseSign_quadII (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (Real.pi / 2) Real.pi) :
    paperPhaseSign m θ = (-1 : ℝ) ^ m := by
  have hc : Real.cos θ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos]) hθ.2
  simp [paperPhaseSign_def, not_le.mpr (mul_neg_of_neg_of_pos hc hs)]

/-- Parity defect of literal `paperPhaseSign`: `paperPhaseSign` is `\pi`-periodic with `+1` sign
rather than flipping sign under `\theta \mapsto \theta + \pi`. -/
@[simp]
theorem paperPhaseSign_add_pi (m : ℕ) (θ : ℝ) :
    paperPhaseSign m (θ + Real.pi) = paperPhaseSign m θ := by
  simp [paperPhaseSign_def, Real.cos_add_pi, Real.sin_add_pi]

/-- Literal source phase `paperPhaseSign` is `1` on quadrant III `(\pi, 3\pi/2)`. -/
theorem paperPhaseSign_quadIII (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo Real.pi (3 * Real.pi / 2)) :
    paperPhaseSign m θ = 1 := by
  rw [show θ = (θ - Real.pi) + Real.pi by ring, paperPhaseSign_add_pi]
  exact paperPhaseSign_quadI m ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Literal source phase `paperPhaseSign` is `(-1)^m` on quadrant IV `(3\pi/2, 2\pi)`. -/
theorem paperPhaseSign_quadIV (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (3 * Real.pi / 2) (2 * Real.pi)) :
    paperPhaseSign m θ = (-1 : ℝ) ^ m := by
  rw [show θ = (θ - Real.pi) + Real.pi by ring, paperPhaseSign_add_pi]
  exact paperPhaseSign_quadII m ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Literal `nonCanonicalOddAngularWavefnPaper` satisfies `\Phi^{(o),paper}(\theta + \pi) =
+\Phi^{(o),paper}(\theta)` (`+1` parity under `\hat{R}`), contradicting odd `\hat{R}`-parity. -/
theorem nonCanonicalOddAngularWavefnPaper_add_pi (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalOddAngularWavefnPaper γ m (θ + Real.pi) =
      nonCanonicalOddAngularWavefnPaper γ m θ := by
  rw [nonCanonicalOddAngularWavefnPaper_def, nonCanonicalOddAngularWavefnPaper_def,
    nonCanonicalOddAngNormPaper_def, nonCanonicalOddAngNormPaper_def, paperPhaseSign_add_pi,
    show 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Concrete witness refuting odd `\hat{R}`-parity of `nonCanonicalOddAngularWavefnPaper` at
`\gamma = 3/2, m = 0, \theta = \pi/4`. -/
theorem nonCanonicalOddAngularWavefnPaper_parity_counterexample :
    nonCanonicalOddAngularWavefnPaper (3 / 2) 0 (Real.pi / 4) ≠ 0 ∧
      nonCanonicalOddAngularWavefnPaper (3 / 2) 0 (Real.pi / 4 + Real.pi) ≠
        -nonCanonicalOddAngularWavefnPaper (3 / 2) 0 (Real.pi / 4) := by
  have h_pos : 0 < nonCanonicalOddAngularWavefnPaper (3 / 2) 0 (Real.pi / 4) := by
    have hc : Real.cos (2 * (Real.pi / 4)) = 0 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hq : paperPhaseSign 0 (Real.pi / 4) = 1 :=
      paperPhaseSign_quadI 0 ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [nonCanonicalOddAngularWavefnPaper_def, nonCanonicalOddAngNormPaper_def, hq, hc]
    norm_num; positivity
  refine ⟨h_pos.ne', ?_⟩
  rw [nonCanonicalOddAngularWavefnPaper_add_pi]; linarith

/-- Repaired phase `oddParityPhaseSign` flips sign under `\theta \mapsto \theta + \pi` whenever
`\sin\theta \ne 0`. -/
theorem oddParityPhaseSign_add_pi {m : ℕ} {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    oddParityPhaseSign m (θ + Real.pi) = -oddParityPhaseSign m θ := by
  rw [oddParityPhaseSign_def, oddParityPhaseSign_def, paperPhaseSign_add_pi, Real.sin_add_pi]
  rcases hsin.lt_or_gt with h | h
  · simp [not_le.mpr h, (neg_pos.mpr h).le]
  · simp [h.le, not_le.mpr (neg_lt_zero.mpr h)]

/-- Repaired odd angular wavefunction `nonCanonicalOddAngularWavefn` satisfies the exact
odd-sector parity `\Phi_m^{(o)}(\theta + \pi) = -\Phi_m^{(o)}(\theta)` when `\sin\theta \ne 0`.
-/
theorem nonCanonicalOddAngularWavefn_add_pi (γ : ℝ) (m : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    nonCanonicalOddAngularWavefn γ m (θ + Real.pi) = -nonCanonicalOddAngularWavefn γ m θ := by
  rw [nonCanonicalOddAngularWavefn_def, nonCanonicalOddAngularWavefn_def,
    nonCanonicalOddAngNorm_def, nonCanonicalOddAngNorm_def, oddParityPhaseSign_add_pi hsin,
    show 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi by ring, Real.cos_add_two_pi]
  ring

/-- Repaired even angular wavefunction `nonCanonicalEvenAngularWavefn` satisfies the exact
even-sector parity `\Phi_m^{(e)}(\theta + \pi) = +\Phi_m^{(e)}(\theta)`. -/
theorem nonCanonicalEvenAngularWavefn_add_pi (γ : ℝ) (m : ℕ) (θ : ℝ) :
    nonCanonicalEvenAngularWavefn γ m (θ + Real.pi) = nonCanonicalEvenAngularWavefn γ m θ := by
  rw [nonCanonicalEvenAngularWavefn_def, nonCanonicalEvenAngularWavefn_def,
    nonCanonicalEvenAngNorm_def, nonCanonicalEvenAngNorm_def, paperPhaseSign_add_pi,
    show 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi by ring, Real.cos_add_two_pi]

end AngularEigenfunctionsAndParityErratum

section AngularOrthogonalityAndNormErratum

/-- Gegenbauer polynomial orthogonality relation for `0 < \lambda`. -/
theorem gegenbauerPoly_orthogonality {lam : ℝ} (hlam : 0 < lam) (m m' : ℕ) :
    ∫ η in (-1 : ℝ)..1, (1 - η ^ 2) ^ (lam - 1 / 2) *
        (Polynomial.gegenbauerPoly ℝ lam m).eval η *
        (Polynomial.gegenbauerPoly ℝ lam m').eval η =
      if m = m' then
        Real.pi * Real.Gamma ((m : ℝ) + 2 * lam) * (2 : ℝ) ^ (1 - 2 * lam) /
          ((Real.Gamma lam) ^ 2 * ((m : ℝ) + lam) * (m ! : ℝ))
      else 0 := by
  split_ifs with h
  · subst h
    have h_eq : ∫ η in (-1 : ℝ)..1, (1 - η ^ 2) ^ (lam - 1 / 2) *
        (Polynomial.gegenbauerPoly ℝ lam m).eval η *
        (Polynomial.gegenbauerPoly ℝ lam m).eval η =
        ∫ η in (-1 : ℝ)..1, (1 - η ^ 2) ^ (lam - 1 / 2) *
          ((Polynomial.gegenbauerPoly ℝ lam m).eval η) ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [h_eq, Polynomial.integral_gegenbauerPoly_sq hlam m]; ring
  · exact Polynomial.integral_gegenbauerPoly_mul_eq_zero hlam h

private lemma continuous_phiGeg {lam : ℝ} (hlam : 0 < lam) (m : ℕ) : Continuous (phiGeg lam m) :=
  ((continuous_const.sub ((Real.continuous_cos.comp (continuous_const_mul 2)).pow 2)).rpow_const
    fun _ ↦ Or.inr (by linarith)).mul
      ((Polynomial.gegenbauerPoly ℝ lam m).differentiable.continuous.comp
        (Real.continuous_cos.comp (continuous_const_mul 2)))

private lemma phiGeg_add_pi_div_two (lam : ℝ) (m : ℕ) (θ : ℝ) :
    phiGeg lam m (θ + Real.pi / 2) = (-1 : ℝ) ^ m * phiGeg lam m θ := by
  rw [phiGeg, phiGeg, show 2 * (θ + Real.pi / 2) = 2 * θ + Real.pi by ring, Real.cos_add_pi,
    neg_sq, Polynomial.gegenbauerPoly_eval_neg]; ring

private lemma integral_phiGeg_quadI_mul_eq {lam : ℝ} (hlam : 0 < lam) (m m' : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), phiGeg lam m θ * phiGeg lam m' θ =
      if m = m' then
        (1 / 2 : ℝ) * (Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((m : ℝ) + 2 * lam) /
          ((m ! : ℝ) * ((m : ℝ) + lam) * (Real.Gamma lam) ^ 2))
      else 0 := by
  have h_congr : ∫ θ in (0 : ℝ)..(Real.pi / 2), phiGeg lam m θ * phiGeg lam m' θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin (2 * θ)) ^ (2 * lam) *
        (Polynomial.gegenbauerPoly ℝ lam m).eval (Real.cos (2 * θ)) *
        (Polynomial.gegenbauerPoly ℝ lam m').eval (Real.cos (2 * θ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 by rw [ae_iff]; simp] with θ hθ_ne hθ
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hsin2 : 0 < Real.sin (2 * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [lt_of_le_of_ne hθ.2 hθ_ne])
    have h_pow : (1 - Real.cos (2 * θ) ^ 2) ^ (lam / 2) *
        (1 - Real.cos (2 * θ) ^ 2) ^ (lam / 2) = (Real.sin (2 * θ)) ^ (2 * lam) := by
      rw [show 1 - Real.cos (2 * θ) ^ 2 = Real.sin (2 * θ) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (2 * θ)],
        ← Real.rpow_natCast (Real.sin (2 * θ)) 2, ← Real.rpow_mul hsin2.le,
        ← Real.rpow_add hsin2]
      congr 1; push_cast; ring
    rw [phiGeg, phiGeg]
    linear_combination (Polynomial.gegenbauerPoly ℝ lam m).eval (Real.cos (2 * θ)) *
      (Polynomial.gegenbauerPoly ℝ lam m').eval (Real.cos (2 * θ)) * h_pow
  have h_sub := intervalIntegral.integral_comp_mul_left
    (fun u ↦ (Real.sin u) ^ (2 * lam) *
      (Polynomial.gegenbauerPoly ℝ lam m).eval (Real.cos u) *
      (Polynomial.gegenbauerPoly ℝ lam m').eval (Real.cos u))
    (two_ne_zero : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := Real.pi / 2)
  rw [mul_zero, show 2 * (Real.pi / 2) = Real.pi by ring, smul_eq_mul, ← one_div] at h_sub
  rw [h_congr, h_sub]
  split_ifs with h
  · subst h
    have h_eq : ∫ u in (0 : ℝ)..Real.pi, (Real.sin u) ^ (2 * lam) *
        (Polynomial.gegenbauerPoly ℝ lam m).eval (Real.cos u) *
        (Polynomial.gegenbauerPoly ℝ lam m).eval (Real.cos u) =
        ∫ u in (0 : ℝ)..Real.pi, (Real.sin u) ^ (2 * lam) *
          ((Polynomial.gegenbauerPoly ℝ lam m).eval (Real.cos u)) ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [h_eq, Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_sq hlam m]
  · rw [Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_mul_eq_zero hlam h, mul_zero]

private lemma integral_phiGeg_quad_shift_mul (lam : ℝ) (m m' k : ℕ) :
    ∫ θ in ((k : ℝ) * (Real.pi / 2))..((k : ℝ) * (Real.pi / 2) + Real.pi / 2),
        phiGeg lam m θ * phiGeg lam m' θ =
      ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m') ^ k *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), phiGeg lam m θ * phiGeg lam m' θ := by
  have h_shift := (intervalIntegral.integral_comp_add_right
    (fun θ ↦ phiGeg lam m θ * phiGeg lam m' θ) ((k : ℝ) * (Real.pi / 2))
    (a := (0 : ℝ)) (b := Real.pi / 2)).symm
  rw [zero_add, add_comm (Real.pi / 2)] at h_shift; rw [h_shift]
  have h_step : ∀ j : ℕ, ∀ θ : ℝ,
      phiGeg lam m (θ + (j : ℝ) * (Real.pi / 2)) *
        phiGeg lam m' (θ + (j : ℝ) * (Real.pi / 2)) =
      ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m') ^ j * (phiGeg lam m θ * phiGeg lam m' θ) := fun j θ ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show θ + ((j + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          (θ + (j : ℝ) * (Real.pi / 2)) + Real.pi / 2 by push_cast; ring,
        phiGeg_add_pi_div_two, phiGeg_add_pi_div_two, pow_succ']
      linear_combination ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m') * ih
  simp_rw [h_step k, intervalIntegral.integral_const_mul]

private lemma integral_phiGeg_sq_two_pi {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), phiGeg lam m θ ^ 2 =
      2 * (Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((m : ℝ) + 2 * lam) /
        ((m ! : ℝ) * ((m : ℝ) + lam) * (Real.Gamma lam) ^ 2)) := by
  have hc : Continuous (fun θ : ℝ ↦ phiGeg lam m θ ^ 2) := (continuous_phiGeg hlam m).pow 2
  have h_q : ∀ k : ℕ, ∫ θ in ((k : ℝ) * (Real.pi / 2))..((k : ℝ) * (Real.pi / 2) + Real.pi / 2),
      phiGeg lam m θ ^ 2 = ∫ θ in (0 : ℝ)..(Real.pi / 2), phiGeg lam m θ ^ 2 := fun k ↦ by
    have h := integral_phiGeg_quad_shift_mul lam m m k
    have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← sq, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
    rw [h1, one_pow, one_mul] at h; simpa only [sq] using h
  have h1 := h_q 1; norm_num at h1
  have h2 := h_q 2; norm_num at h2
  rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
    show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring] at h2
  have h3 := h_q 3; norm_num at h3
  rw [show (3 : ℝ) * (Real.pi / 2) = 3 * Real.pi / 2 by ring,
    show 3 * Real.pi / 2 + Real.pi / 2 = 2 * Real.pi by ring] at h3
  have h_quadI := integral_phiGeg_quadI_mul_eq hlam m m
  simp only [↓reduceIte, ← sq] at h_quadI
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2 * Real.pi)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (Real.pi / 2)) (hc.intervalIntegrable (Real.pi / 2) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable Real.pi (3 * Real.pi / 2))
      (hc.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi)),
    h1, h2, h3, h_quadI]; ring

private lemma oddParityPhaseSign_quadI (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    oddParityPhaseSign m θ = 1 := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  simp [oddParityPhaseSign_def, hs.le, paperPhaseSign_quadI m hθ]

private lemma oddParityPhaseSign_quadII (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (Real.pi / 2) Real.pi) :
    oddParityPhaseSign m θ = (-1 : ℝ) ^ m := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos]) hθ.2
  simp [oddParityPhaseSign_def, hs.le, paperPhaseSign_quadII m hθ]

private lemma oddParityPhaseSign_quadIII (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo Real.pi (3 * Real.pi / 2)) : oddParityPhaseSign m θ = -1 := by
  have hsub : θ - Real.pi ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsin : Real.sin (θ - Real.pi) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hsub.1 (by linarith [hsub.2, Real.pi_pos])).ne'
  rw [show θ = (θ - Real.pi) + Real.pi by ring, oddParityPhaseSign_add_pi hsin,
    oddParityPhaseSign_quadI m hsub]

private lemma oddParityPhaseSign_quadIV (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo (3 * Real.pi / 2) (2 * Real.pi)) :
    oddParityPhaseSign m θ = -((-1 : ℝ) ^ m) := by
  have hsub : θ - Real.pi ∈ Ioo (Real.pi / 2) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsin : Real.sin (θ - Real.pi) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hsub.1, Real.pi_pos]) hsub.2).ne'
  rw [show θ = (θ - Real.pi) + Real.pi by ring, oddParityPhaseSign_add_pi hsin,
    oddParityPhaseSign_quadII m hsub]

private lemma intervalIntegrable_on_Ioo {f g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (c : ℝ)
    (hab : a ≤ b) (h_eq : ∀ θ ∈ Ioo a b, f θ = c * g θ) :
    IntervalIntegrable f volume a b ∧ ∫ θ in a..b, f θ = c * ∫ θ in a..b, g θ := by
  have h_ae : f =ᶠ[ae (volume.restrict (Set.uIoc a b))] fun θ ↦ c * g θ := by
    have hnb : ∀ᵐ θ ∂volume, θ ≠ b := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hnb, ae_restrict_mem measurableSet_uIoc] with θ hne hmem
    rw [Set.uIoc_of_le hab] at hmem
    exact h_eq θ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  refine ⟨((hg.intervalIntegrable a b).const_mul c).congr_ae h_ae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict h_ae),
    intervalIntegral.integral_const_mul]

private lemma integral_phase_phiGeg_mul_eq_zero {lam : ℝ} (hlam : 0 < lam)
    (s : ℕ → ℝ → ℝ)
    (hs1 : ∀ m, ∃ c, ∀ θ ∈ Ioo 0 (Real.pi / 2), s m θ = c)
    (hs2 : ∀ m, ∃ c, ∀ θ ∈ Ioo (Real.pi / 2) Real.pi, s m θ = c)
    (hs3 : ∀ m, ∃ c, ∀ θ ∈ Ioo Real.pi (3 * Real.pi / 2), s m θ = c)
    (hs4 : ∀ m, ∃ c, ∀ θ ∈ Ioo (3 * Real.pi / 2) (2 * Real.pi), s m θ = c)
    {m m' : ℕ} (hmm' : m ≠ m') :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (s m θ * phiGeg lam m θ) * (s m' θ * phiGeg lam m' θ) = 0 := by
  have hc : Continuous (fun θ : ℝ ↦ phiGeg lam m θ * phiGeg lam m' θ) :=
    (continuous_phiGeg hlam m).mul (continuous_phiGeg hlam m')
  have hqI : ∫ θ in (0 : ℝ)..(Real.pi / 2), phiGeg lam m θ * phiGeg lam m' θ = 0 := by
    have h := integral_phiGeg_quadI_mul_eq hlam m m'; simpa [hmm'] using h
  have hq : ∀ (a b c : ℝ), a ≤ b → ∀ (k : ℕ), a = (k : ℝ) * (Real.pi / 2) →
      b = a + Real.pi / 2 → (∀ θ ∈ Ioo a b, s m θ * s m' θ = c) →
      IntervalIntegrable (fun θ ↦ (s m θ * phiGeg lam m θ) * (s m' θ * phiGeg lam m' θ))
        volume a b ∧
      ∫ θ in a..b, (s m θ * phiGeg lam m θ) * (s m' θ * phiGeg lam m' θ) = 0 := by
    intro a b c hab k ha hb hs_const
    obtain ⟨hi, hint⟩ := intervalIntegrable_on_Ioo
      (f := fun θ ↦ (s m θ * phiGeg lam m θ) * (s m' θ * phiGeg lam m' θ))
      hc c hab fun θ hθ ↦ by rw [← hs_const θ hθ]; ring
    refine ⟨hi, ?_⟩
    rw [hint, hb, ha, integral_phiGeg_quad_shift_mul, hqI, mul_zero, mul_zero]
  rcases hs1 m with ⟨c1m, hc1m⟩; rcases hs1 m' with ⟨c1m', hc1m'⟩
  rcases hs2 m with ⟨c2m, hc2m⟩; rcases hs2 m' with ⟨c2m', hc2m'⟩
  rcases hs3 m with ⟨c3m, hc3m⟩; rcases hs3 m' with ⟨c3m', hc3m'⟩
  rcases hs4 m with ⟨c4m, hc4m⟩; rcases hs4 m' with ⟨c4m', hc4m'⟩
  have h1 := hq 0 (Real.pi / 2) (c1m * c1m') (by positivity) 0 (by norm_num) (by ring)
    fun θ hθ ↦ by rw [hc1m θ hθ, hc1m' θ hθ]
  have h2 := hq (Real.pi / 2) Real.pi (c2m * c2m') (by linarith [Real.pi_pos]) 1
    (by norm_num) (by ring) fun θ hθ ↦ by rw [hc2m θ hθ, hc2m' θ hθ]
  have h3 := hq Real.pi (3 * Real.pi / 2) (c3m * c3m') (by linarith [Real.pi_pos]) 2
    (by norm_num; ring) (by ring) fun θ hθ ↦ by rw [hc3m θ hθ, hc3m' θ hθ]
  have h4 := hq (3 * Real.pi / 2) (2 * Real.pi) (c4m * c4m') (by linarith [Real.pi_pos]) 3
    (by norm_num; ring) (by ring) fun θ hθ ↦ by rw [hc4m θ hθ, hc4m' θ hθ]
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h2.1) (h3.1.trans h4.1),
    ← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1,
    ← intervalIntegral.integral_add_adjacent_intervals h3.1 h4.1, h1.2, h2.2, h3.2, h4.2]; ring

private lemma integral_angWavefn_sq_eq {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (scaleSq : ℝ)
    (f s : ℝ → ℝ) (hs : ∀ θ, s θ ^ 2 = 1)
    (h_eq : ∀ θ, f θ ^ 2 = scaleSq * (2 ^ (lam - 1) * s θ * Real.Gamma lam *
      Real.sqrt (((m : ℝ) + lam) * (m ! : ℝ) /
        (Real.pi * Real.Gamma ((m : ℝ) + 2 * lam)))) ^ 2 * phiGeg lam m θ ^ 2) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ ^ 2 = scaleSq := by
  set c : ℝ := 2 ^ (lam - 1) * Real.Gamma lam *
    Real.sqrt (((m : ℝ) + lam) * (m ! : ℝ) / (Real.pi * Real.Gamma ((m : ℝ) + 2 * lam)))
  have h_fn : ∀ θ, f θ ^ 2 = (scaleSq * c ^ 2) * phiGeg lam m θ ^ 2 := fun θ ↦ by
    rw [h_eq θ, show (2 ^ (lam - 1) * s θ * Real.Gamma lam *
        Real.sqrt (((m : ℝ) + lam) * (m ! : ℝ) /
          (Real.pi * Real.Gamma ((m : ℝ) + 2 * lam)))) ^ 2 = s θ ^ 2 * c ^ 2 by dsimp [c]; ring,
      hs θ, one_mul, mul_assoc]
  simp_rw [h_fn, intervalIntegral.integral_const_mul, integral_phiGeg_sq_two_pi hlam m, mul_assoc]
  have h_g2 : Real.Gamma ((m : ℝ) + 2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h_pos_rad : 0 ≤ ((m : ℝ) + lam) * (m ! : ℝ) /
      (Real.pi * Real.Gamma ((m : ℝ) + 2 * lam)) := by
    have hg : 0 < Real.Gamma ((m : ℝ) + 2 * lam) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have h_ml : (m : ℝ) + lam ≠ 0 := by linarith
  have h_2pow : (2 ^ (lam - 1)) ^ 2 * 2 * (2 : ℝ) ^ (1 - 2 * lam) = 1 := by
    rw [sq, ← Real.rpow_add two_pos]
    conv_lhs => lhs; rhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show lam - 1 + (lam - 1) + 1 + (1 - 2 * lam) = 0 by ring, Real.rpow_zero]
  have h_mag : c ^ 2 * (2 * (Real.pi * (2 ^ (1 - 2 * lam) * Real.Gamma ((m : ℝ) + 2 * lam)) /
      ((m ! : ℝ) * (((m : ℝ) + lam) * Real.Gamma lam ^ 2)))) = 1 := by
    dsimp [c]; rw [mul_pow, mul_pow, Real.sq_sqrt h_pos_rad]
    have h_alg : (2 ^ (lam - 1)) ^ 2 * Real.Gamma lam ^ 2 *
        (((m : ℝ) + lam) * (m ! : ℝ) / (Real.pi * Real.Gamma ((m : ℝ) + 2 * lam))) *
        (2 * (Real.pi * (2 ^ (1 - 2 * lam) * Real.Gamma ((m : ℝ) + 2 * lam)) /
          ((m ! : ℝ) * (((m : ℝ) + lam) * Real.Gamma lam ^ 2)))) =
        (2 ^ (lam - 1)) ^ 2 * 2 * (2 : ℝ) ^ (1 - 2 * lam) := by
      field_simp [(Real.Gamma_pos_of_pos hlam).ne', h_g2,
        Nat.cast_ne_zero.mpr m.factorial_ne_zero, h_ml, Real.pi_pos.ne']
    rw [h_alg, h_2pow]
  rw [h_mag, mul_one]

private lemma two_rpow_sub_one_sq (x : ℝ) :
    (2 ^ (x - 1)) ^ 2 = (1 / 2 : ℝ) * (2 ^ (x - 1 / 2)) ^ 2 := by
  rw [sq, sq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
    show x - 1 + (x - 1) = -1 + (x - 1 / 2 + (x - 1 / 2)) by ring,
    Real.rpow_add two_pos, Real.rpow_neg_one]; norm_num

/-- Normalization defect for the literal odd angular wavefunction:
`nonCanonicalOddAngularWavefnPaper` has `L²([0, 2\pi])` squared norm `1 / 2` instead of `1`
for `\gamma \ge 1/2`. -/
theorem integral_nonCanonicalOddAngularWavefnPaper_sq {γ : ℝ} (hγ : 1 / 2 ≤ γ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), nonCanonicalOddAngularWavefnPaper γ m θ ^ 2 = 1 / 2 := by
  refine integral_angWavefn_sq_eq (by linarith : 0 < γ + 1 / 2) m (1 / 2) _
    (paperPhaseSign m) (paperPhaseSign_sq m) fun θ ↦ ?_
  rw [nonCanonicalOddAngularWavefnPaper_def, nonCanonicalOddAngNormPaper_def,
    show γ + 1 / 2 - 1 = γ - 1 / 2 by ring,
    show (m : ℝ) + (γ + 1 / 2) = (m : ℝ) + γ + 1 / 2 by ring,
    show (m : ℝ) + 2 * (γ + 1 / 2) = (m : ℝ) + 2 * γ + 1 by ring]
  simp only [mul_pow]; rw [two_rpow_sub_one_sq γ]; dsimp [phiGeg]; ring

/-- Concrete witness that `nonCanonicalOddAngularWavefnPaper` is not unit-normalized in
`L²([0, 2\pi])` at `\gamma = 3/2, m = 0`. -/
theorem nonCanonicalOddAngularWavefnPaper_norm_counterexample :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), nonCanonicalOddAngularWavefnPaper (3 / 2) 0 θ ^ 2 ≠ 1 := by
  rw [integral_nonCanonicalOddAngularWavefnPaper_sq (by norm_num)]; norm_num

/-- Normalization defect for the literal even angular wavefunction:
`nonCanonicalEvenAngularWavefnPaper` has `L²([0, 2\pi])` squared norm `1 / 2` instead of `1`
for `\gamma > 1/2`. -/
theorem integral_nonCanonicalEvenAngularWavefnPaper_sq {γ : ℝ} (hγ : 1 / 2 < γ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), nonCanonicalEvenAngularWavefnPaper γ m θ ^ 2 = 1 / 2 := by
  refine integral_angWavefn_sq_eq (by linarith : 0 < γ - 1 / 2) m (1 / 2) _
    (paperPhaseSign m) (paperPhaseSign_sq m) fun θ ↦ ?_
  have h2 := two_rpow_sub_one_sq (γ - 1)
  rw [show γ - 1 - 1 = γ - 2 by ring, show γ - 1 - 1 / 2 = γ - 3 / 2 by ring] at h2
  rw [nonCanonicalEvenAngularWavefnPaper_def, nonCanonicalEvenAngNormPaper_def,
    show γ - 1 / 2 - 1 = γ - 3 / 2 by ring,
    show (m : ℝ) + (γ - 1 / 2) = (m : ℝ) + γ - 1 / 2 by ring,
    show (m : ℝ) + 2 * (γ - 1 / 2) = (m : ℝ) + 2 * γ - 1 by ring]
  simp only [mul_pow]; rw [h2]; dsimp [phiGeg]; ring

/-- Concrete witness that `nonCanonicalEvenAngularWavefnPaper` is not unit-normalized in
`L²([0, 2\pi])` at `\gamma = 3/2, m = 0`. -/
theorem nonCanonicalEvenAngularWavefnPaper_norm_counterexample :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), nonCanonicalEvenAngularWavefnPaper (3 / 2) 0 θ ^ 2 ≠ 1 := by
  rw [integral_nonCanonicalEvenAngularWavefnPaper_sq (by norm_num)]; norm_num

/-- Exact `L²([0, 2\pi])` unit normalization of `nonCanonicalOddAngularWavefn` (`1/2 \le \gamma`).
-/
theorem integral_nonCanonicalOddAngularWavefn_sq {γ : ℝ} (hγ : 1 / 2 ≤ γ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), nonCanonicalOddAngularWavefn γ m θ ^ 2 = 1 := by
  refine integral_angWavefn_sq_eq (by linarith : 0 < γ + 1 / 2) m 1 _
    (oddParityPhaseSign m) (oddParityPhaseSign_sq m) fun θ ↦ ?_
  rw [nonCanonicalOddAngularWavefn_def, nonCanonicalOddAngNorm_def,
    show γ + 1 / 2 - 1 = γ - 1 / 2 by ring,
    show (m : ℝ) + (γ + 1 / 2) = (m : ℝ) + γ + 1 / 2 by ring,
    show (m : ℝ) + 2 * (γ + 1 / 2) = (m : ℝ) + 2 * γ + 1 by ring]
  dsimp [phiGeg]; ring

/-- Exact `L²([0, 2\pi])` orthonormality of `nonCanonicalOddAngularWavefn` (`1/2 \le \gamma`). -/
theorem integral_nonCanonicalOddAngularWavefn_mul {γ : ℝ} (hγ : 1 / 2 ≤ γ) (m m' : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        nonCanonicalOddAngularWavefn γ m θ * nonCanonicalOddAngularWavefn γ m' θ =
      if m = m' then 1 else 0 := by
  split_ifs with h
  · subst h; simp_rw [← sq]; exact integral_nonCanonicalOddAngularWavefn_sq hγ m
  · set cm : ℝ := 2 ^ (γ - 1 / 2) * Real.Gamma (γ + 1 / 2) *
      Real.sqrt (((m : ℝ) + γ + 1 / 2) * (m ! : ℝ) /
        (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ + 1)))
    set cm' : ℝ := 2 ^ (γ - 1 / 2) * Real.Gamma (γ + 1 / 2) *
      Real.sqrt (((m' : ℝ) + γ + 1 / 2) * (m' ! : ℝ) /
        (Real.pi * Real.Gamma ((m' : ℝ) + 2 * γ + 1)))
    have h_eq : ∀ θ : ℝ,
        nonCanonicalOddAngularWavefn γ m θ * nonCanonicalOddAngularWavefn γ m' θ =
          (cm * cm') * ((oddParityPhaseSign m θ * phiGeg (γ + 1 / 2) m θ) *
            (oddParityPhaseSign m' θ * phiGeg (γ + 1 / 2) m' θ)) := fun θ ↦ by
      rw [nonCanonicalOddAngularWavefn_def, nonCanonicalOddAngularWavefn_def,
        nonCanonicalOddAngNorm_def, nonCanonicalOddAngNorm_def]
      dsimp [phiGeg, cm, cm']; ring
    simp_rw [h_eq, intervalIntegral.integral_const_mul]
    rw [integral_phase_phiGeg_mul_eq_zero (by linarith : 0 < γ + 1 / 2) oddParityPhaseSign
      (fun k ↦ ⟨1, fun θ hθ ↦ oddParityPhaseSign_quadI k hθ⟩)
      (fun k ↦ ⟨(-1 : ℝ) ^ k, fun θ hθ ↦ oddParityPhaseSign_quadII k hθ⟩)
      (fun k ↦ ⟨-1, fun θ hθ ↦ oddParityPhaseSign_quadIII k hθ⟩)
      (fun k ↦ ⟨-((-1 : ℝ) ^ k), fun θ hθ ↦ oddParityPhaseSign_quadIV k hθ⟩) h, mul_zero]

/-- Exact `L²([0, 2\pi])` unit normalization of `nonCanonicalEvenAngularWavefn` (`1/2 < \gamma`).
-/
theorem integral_nonCanonicalEvenAngularWavefn_sq {γ : ℝ} (hγ : 1 / 2 < γ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), nonCanonicalEvenAngularWavefn γ m θ ^ 2 = 1 := by
  refine integral_angWavefn_sq_eq (by linarith : 0 < γ - 1 / 2) m 1 _
    (paperPhaseSign m) (paperPhaseSign_sq m) fun θ ↦ ?_
  rw [nonCanonicalEvenAngularWavefn_def, nonCanonicalEvenAngNorm_def,
    show γ - 1 / 2 - 1 = γ - 3 / 2 by ring,
    show (m : ℝ) + (γ - 1 / 2) = (m : ℝ) + γ - 1 / 2 by ring,
    show (m : ℝ) + 2 * (γ - 1 / 2) = (m : ℝ) + 2 * γ - 1 by ring]
  dsimp [phiGeg]; ring

/-- Exact `L²([0, 2\pi])` orthonormality of `nonCanonicalEvenAngularWavefn` (`1/2 < \gamma`). -/
theorem integral_nonCanonicalEvenAngularWavefn_mul {γ : ℝ} (hγ : 1 / 2 < γ) (m m' : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        nonCanonicalEvenAngularWavefn γ m θ * nonCanonicalEvenAngularWavefn γ m' θ =
      if m = m' then 1 else 0 := by
  split_ifs with h
  · subst h; simp_rw [← sq]; exact integral_nonCanonicalEvenAngularWavefn_sq hγ m
  · set cm : ℝ := 2 ^ (γ - 3 / 2) * Real.Gamma (γ - 1 / 2) *
      Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
        (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1)))
    set cm' : ℝ := 2 ^ (γ - 3 / 2) * Real.Gamma (γ - 1 / 2) *
      Real.sqrt (((m' : ℝ) + γ - 1 / 2) * (m' ! : ℝ) /
        (Real.pi * Real.Gamma ((m' : ℝ) + 2 * γ - 1)))
    have h_eq : ∀ θ : ℝ,
        nonCanonicalEvenAngularWavefn γ m θ * nonCanonicalEvenAngularWavefn γ m' θ =
          (cm * cm') * ((paperPhaseSign m θ * phiGeg (γ - 1 / 2) m θ) *
            (paperPhaseSign m' θ * phiGeg (γ - 1 / 2) m' θ)) := fun θ ↦ by
      rw [nonCanonicalEvenAngularWavefn_def, nonCanonicalEvenAngularWavefn_def,
        nonCanonicalEvenAngNorm_def, nonCanonicalEvenAngNorm_def]
      dsimp [phiGeg, cm, cm']; ring
    simp_rw [h_eq, intervalIntegral.integral_const_mul]
    rw [integral_phase_phiGeg_mul_eq_zero (by linarith : 0 < γ - 1 / 2) paperPhaseSign
      (fun k ↦ ⟨1, fun θ hθ ↦ paperPhaseSign_quadI k hθ⟩)
      (fun k ↦ ⟨(-1 : ℝ) ^ k, fun θ hθ ↦ paperPhaseSign_quadII k hθ⟩)
      (fun k ↦ ⟨1, fun θ hθ ↦ paperPhaseSign_quadIII k hθ⟩)
      (fun k ↦ ⟨(-1 : ℝ) ^ k, fun θ hθ ↦ paperPhaseSign_quadIV k hθ⟩) h, mul_zero]

/-- Cross-sector `L²([0, 2\pi])` orthogonality between repaired even and odd angular wavefunctions
for `1/2 < \gamma`, enabled by the `\hat{R}`-parity repair. -/
theorem integral_nonCanonicalEvenAngularWavefn_mul_odd {γ : ℝ} (hγ : 1 / 2 < γ) (m m' : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      nonCanonicalEvenAngularWavefn γ m θ * nonCanonicalOddAngularWavefn γ m' θ = 0 := by
  set f : ℝ → ℝ := fun θ ↦
    nonCanonicalEvenAngularWavefn γ m θ * nonCanonicalOddAngularWavefn γ m' θ
  have hc : Continuous (fun θ : ℝ ↦ phiGeg (γ - 1 / 2) m θ * phiGeg (γ + 1 / 2) m' θ) :=
    (continuous_phiGeg (by linarith) m).mul (continuous_phiGeg (by linarith) m')
  set Ce : ℝ := 2 ^ (γ - 3 / 2) * Real.Gamma (γ - 1 / 2) *
    Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
      (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1)))
  set Co : ℝ := 2 ^ (γ - 1 / 2) * Real.Gamma (γ + 1 / 2) *
    Real.sqrt (((m' : ℝ) + γ + 1 / 2) * (m' ! : ℝ) /
      (Real.pi * Real.Gamma ((m' : ℝ) + 2 * γ + 1)))
  have h_prod : ∀ {a b : ℝ}, a ≤ b → ∀ {c : ℝ},
      (∀ θ ∈ Ioo a b, paperPhaseSign m θ * oddParityPhaseSign m' θ = c) →
      IntervalIntegrable f volume a b := fun {a b} hab {c} h_c ↦
    (intervalIntegrable_on_Ioo hc (Ce * Co * c) hab fun θ hθ ↦ by
      dsimp [f]; rw [nonCanonicalEvenAngularWavefn_def, nonCanonicalOddAngularWavefn_def,
        nonCanonicalEvenAngNorm_def, nonCanonicalOddAngNorm_def, ← h_c θ hθ]
      dsimp [Ce, Co, phiGeg]; ring).1
  have hi1 := h_prod (by positivity : (0 : ℝ) ≤ Real.pi / 2) fun θ hθ ↦ by
    rw [paperPhaseSign_quadI m hθ, oddParityPhaseSign_quadI m' hθ]
  have hi2 := h_prod (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi) fun θ hθ ↦ by
    rw [paperPhaseSign_quadII m hθ, oddParityPhaseSign_quadII m' hθ]
  have hi3 := h_prod (by linarith [Real.pi_pos] : Real.pi ≤ 3 * Real.pi / 2) fun θ hθ ↦ by
    rw [paperPhaseSign_quadIII m hθ, oddParityPhaseSign_quadIII m' hθ]
  have hi4 := h_prod (by linarith [Real.pi_pos] : 3 * Real.pi / 2 ≤ 2 * Real.pi)
    fun θ hθ ↦ by rw [paperPhaseSign_quadIV m hθ, oddParityPhaseSign_quadIV m' hθ]
  have h_split : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
      (∫ θ in (0 : ℝ)..Real.pi, f θ) + ∫ θ in Real.pi..(2 * Real.pi), f θ :=
    (intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) (hi3.trans hi4)).symm
  have h_shift :
      ∫ θ in Real.pi..(2 * Real.pi), f θ = ∫ θ in (0 : ℝ)..Real.pi, f (θ + Real.pi) := by
    have h := (intervalIntegral.integral_comp_add_right
      f Real.pi (a := (0 : ℝ)) (b := Real.pi)).symm
    rwa [zero_add, ← two_mul] at h
  have h_neg : ∫ θ in (0 : ℝ)..Real.pi, f (θ + Real.pi) = -(∫ θ in (0 : ℝ)..Real.pi, f θ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ θ ∂volume, θ ≠ Real.pi by rw [ae_iff]; simp] with θ hne hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    have hsin : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hne)).ne'
    dsimp [f]
    rw [nonCanonicalEvenAngularWavefn_add_pi, nonCanonicalOddAngularWavefn_add_pi _ _ hsin]; ring
  rw [h_split, h_shift, h_neg, add_neg_cancel]

end AngularOrthogonalityAndNormErratum

end Papers.arxiv_2605_08986
