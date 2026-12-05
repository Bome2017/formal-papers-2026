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

public import Papers.arxiv_2605_08986.CylindricalOperators
public import Papers.arxiv_2605_08986.NonCanonicalAngular

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Non-Canonical Polar Reduction and Contact-Transformed Radial ODEs

Formalization of the Section 4 non-canonical polar kinetic energy reduction (`\label{scheq-04-m}`..
`\label{scheq-11-m}`) and contact-point radial ODE transformations of `arXiv:2605.08986v1`,
under standard Lean axioms.

## Source correspondence

* `eij-smn-jvdj-qw-pdm-epjp-final.tex` (`arXiv:2605.08986v1`),
  Section 4 (lines 413–575): `\label{scheq-04-m}`..`\label{scheq-11-m}`,
  `\label{r-even-01}`..`\label{r-odd-02}`.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Complex Set Filter
open scoped Nat Topology

section NonCanonicalPolarReduction

private lemma vonRoosNonCan_1d_alg (ℏ γ g g' x q h dqv dqvr v vr : ℂ)
    (hg : g ≠ 0) (hx : x ≠ 0) (hqh : q ^ 2 * h = g⁻¹)
    (hqh' : q ^ 2 * (-(1 / 2) * h * (g' / g)) = -(1 / 2) * g⁻¹ * (g' / g)) :
    (1 / 2) * q *
        (-(Complex.I * ℏ) *
            ((-(1 / 2) * h * (g' / g)) * (-(Complex.I * ℏ) * dqv +
                Complex.I * ℏ * ((γ - 1 / 2) / x) * (q * vr)) +
              h * (-(Complex.I * ℏ) * 0 +
                Complex.I * ℏ * (-((γ - 1 / 2) / x ^ 2) * (q * vr) +
                  ((γ - 1 / 2) / x) * dqvr))) +
          Complex.I * ℏ * ((γ - 1 / 2) / x) *
            (h * (-(Complex.I * ℏ) * (-dqvr) +
              Complex.I * ℏ * ((γ - 1 / 2) / (-x)) * (q * v)))) -
      (1 / 2) * q * (-(Complex.I * ℏ) *
        ((-(1 / 2) * h * (g' / g)) * (-(Complex.I * ℏ) * dqv))) =
      -(ℏ ^ 2 / (2 * g)) *
        (-(((γ - 1 / 2) ^ 2 / x ^ 2)) * v +
          (((γ - 1 / 2) / x ^ 2 + (1 / 2) * (γ - 1 / 2) * (g' / g) / x)) * vr) := by
  have h1 :
      (1 / 2) * q *
          (-(Complex.I * ℏ) *
              ((-(1 / 2) * h * (g' / g)) * (-(Complex.I * ℏ) * dqv +
                  Complex.I * ℏ * ((γ - 1 / 2) / x) * (q * vr)) +
                h * (-(Complex.I * ℏ) * 0 +
                  Complex.I * ℏ * (-((γ - 1 / 2) / x ^ 2) * (q * vr) +
                    ((γ - 1 / 2) / x) * dqvr))) +
            Complex.I * ℏ * ((γ - 1 / 2) / x) *
              (h * (-(Complex.I * ℏ) * (-dqvr) +
                Complex.I * ℏ * ((γ - 1 / 2) / (-x)) * (q * v)))) -
        (1 / 2) * q * (-(Complex.I * ℏ) *
          ((-(1 / 2) * h * (g' / g)) * (-(Complex.I * ℏ) * dqv))) =
        (1 / 2) * ℏ ^ 2 *
          ((q ^ 2 * (-(1 / 2) * h * (g' / g))) * ((γ - 1 / 2) / x) * vr +
            (q ^ 2 * h) * (-((γ - 1 / 2) / x ^ 2)) * vr +
            (q ^ 2 * h) * ((γ - 1 / 2) ^ 2 / x ^ 2) * v) := by
    field_simp [hx]; rw [Complex.I_sq]; ring
  rw [h1, hqh', hqh]; field_simp [hg, hx]; ring

private lemma deriv_apply_contDiffAt2 {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h2 : deriv f = fun t ↦ fderiv ℝ f t 1 := by ext t; rw [← fderiv_apply_one_eq_deriv]
  rw [h2]; exact (ContinuousLinearMap.apply ℝ ℂ 1).differentiableAt.comp x h1

private lemma vonRoosNonCan_1d_expand {g : ℝ → ℝ} {v vr : ℝ → ℂ} {ℏ γ x : ℝ}
    (hx : x ≠ 0) (hg : ContDiffAt ℝ 2 g x) (hg_pos : 0 < g x)
    (hv : ContDiffAt ℝ 2 v x) (hvr : ContDiffAt ℝ 2 vr x) :
    let q : ℝ → ℂ := fun t ↦ ((g t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)
    let h : ℝ → ℂ := fun t ↦ ((g t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    let u1 : ℝ → ℂ := fun t ↦ h t *
      (-(Complex.I * (ℏ : ℂ)) * deriv (fun s ↦ q s * v s) t +
        Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / t : ℝ) : ℂ) * (q t * vr t))
    let u1_neg : ℂ := h x *
      (-(Complex.I * (ℏ : ℂ)) * (-deriv (fun s ↦ q s * vr s) x) +
        Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / (-x) : ℝ) : ℂ) * (q x * v x))
    (1 / 2 : ℂ) * q x *
        (-(Complex.I * (ℏ : ℂ)) * deriv u1 x +
          Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / x : ℝ) : ℂ) * u1_neg) =
      (1 / 2 : ℂ) * q x *
          (-(Complex.I * (ℏ : ℂ)) *
            deriv (fun t ↦ h t * (-(Complex.I * (ℏ : ℂ)) * deriv (fun s ↦ q s * v s) t)) x) -
        ((ℏ : ℂ) ^ 2 / (2 * (g x : ℂ))) *
          (-(((γ - 1 / 2) ^ 2 / x ^ 2 : ℝ) : ℂ) * v x +
            (((γ - 1 / 2) / x ^ 2 +
              (1 / 2) * (γ - 1 / 2) * (deriv g x / g x) / x : ℝ) : ℂ) * vr x) := by
  intro q h u1 u1_neg
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hq_cd : ContDiffAt ℝ 2 q x :=
    ((hg.rpow_const_of_ne hg_pos.ne').continuousLinearMap_comp Complex.ofRealCLM)
  have hh_deriv : HasDerivAt h (-(1 / 2 : ℂ) * h x * ((deriv g x / g x : ℝ) : ℂ)) x := by
    have hr := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hg_pos.ne')).comp x
      hg1.hasDerivAt
    have hpow : g x ^ (-(1 / 2 : ℝ) - 1) = g x ^ (-(1 / 2 : ℝ)) / g x := by
      rw [Real.rpow_sub hg_pos, Real.rpow_one]
    refine hr.ofReal_comp.congr_deriv ?_; dsimp [h]; rw [hpow]; push_cast; ring
  have hd_qv : DifferentiableAt ℝ (deriv (fun s ↦ q s * v s)) x :=
    deriv_apply_contDiffAt2 (hq_cd.mul hv)
  have hd_can : DifferentiableAt ℝ (fun t ↦ h t * (-(Complex.I * (ℏ : ℂ)) *
      deriv (fun s ↦ q s * v s) t)) x := hh_deriv.differentiableAt.mul (hd_qv.const_mul _)
  have h_inv : HasDerivAt (fun t : ℝ ↦ (((γ - 1 / 2) / t : ℝ) : ℂ))
      ((-((γ - 1 / 2) / x ^ 2) : ℝ) : ℂ) x :=
    ((hasDerivAt_inv hx).const_mul (γ - 1 / 2) |>.congr_deriv
      (by simp [div_eq_mul_inv])).ofReal_comp
  have hqvr : DifferentiableAt ℝ (fun s ↦ q s * vr s) x :=
    (hq_cd.differentiableAt (by norm_num)).mul (hvr.differentiableAt (by norm_num))
  have hd_extra : HasDerivAt
      (fun t ↦ h t * (Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / t : ℝ) : ℂ) * (q t * vr t)))
      ((-(1 / 2 : ℂ) * h x * ((deriv g x / g x : ℝ) : ℂ)) *
          (Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / x : ℝ) : ℂ) * (q x * vr x)) +
        h x * (Complex.I * (ℏ : ℂ) *
          (((-((γ - 1 / 2) / x ^ 2) : ℝ) : ℂ) * (q x * vr x) +
            (((γ - 1 / 2) / x : ℝ) : ℂ) * deriv (fun s ↦ q s * vr s) x))) x := by
    have hprod := (h_inv.fun_mul hqvr.hasDerivAt).const_mul (Complex.I * (ℏ : ℂ))
    have hfun : (fun t ↦ h t * (Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / t : ℝ) : ℂ) * (q t * vr t))) =
        fun t ↦ h t * (Complex.I * (ℏ : ℂ) * ((((γ - 1 / 2) / t : ℝ) : ℂ) * (q t * vr t))) := by
      ext t; ring
    rw [hfun]
    exact (hh_deriv.fun_mul hprod).congr_deriv (by ring)
  have hu1_eq : u1 =
      (fun t ↦ h t * (-(Complex.I * (ℏ : ℂ)) * deriv (fun s ↦ q s * v s) t)) +
        (fun t ↦ h t * (Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / t : ℝ) : ℂ) * (q t * vr t))) := by
    ext t; dsimp [u1]; ring
  rw [hu1_eq, deriv_add hd_can hd_extra.differentiableAt, hd_extra.deriv]
  have hd_can_val : deriv (fun t ↦ h t * (-(Complex.I * (ℏ : ℂ)) *
      deriv (fun s ↦ q s * v s) t)) x =
      (-(1 / 2 : ℂ) * h x * ((deriv g x / g x : ℝ) : ℂ)) *
          (-(Complex.I * (ℏ : ℂ)) * deriv (fun s ↦ q s * v s) x) +
        h x * (-(Complex.I * (ℏ : ℂ)) * deriv (deriv (fun s ↦ q s * v s)) x) :=
    (hh_deriv.fun_mul (hd_qv.hasDerivAt.const_mul _)).deriv
  have hqh : q x ^ 2 * h x = (g x : ℂ)⁻¹ := by
    have hr : (g x ^ (-(1 / 4 : ℝ))) ^ 2 * g x ^ (-(1 / 2 : ℝ)) = (g x)⁻¹ := by
      rw [sq, ← Real.rpow_add hg_pos, ← Real.rpow_add hg_pos,
        show -(1 / 4 : ℝ) + -(1 / 4 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    dsimp [q, h]; exact_mod_cast hr
  have hqh' : q x ^ 2 * (-(1 / 2 : ℂ) * h x * ((deriv g x / g x : ℝ) : ℂ)) =
      -(1 / 2 : ℂ) * (g x : ℂ)⁻¹ * ((deriv g x / g x : ℝ) : ℂ) := by
    calc q x ^ 2 * (-(1 / 2 : ℂ) * h x * ((deriv g x / g x : ℝ) : ℂ))
        = -(1 / 2 : ℂ) * (q x ^ 2 * h x) * ((deriv g x / g x : ℝ) : ℂ) := by ring
      _ = -(1 / 2 : ℂ) * (g x : ℂ)⁻¹ * ((deriv g x / g x : ℝ) : ℂ) := by rw [hqh]
  set D0 := deriv (deriv (fun s ↦ q s * v s)) x
  rw [hd_can_val]; dsimp only [u1_neg]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  have h_cancel :
      (1 / 2 : ℂ) * q x *
          (-(Complex.I * (ℏ : ℂ)) *
            ((-(1 / 2 : ℂ) * h x * (((deriv g x : ℝ) : ℂ) / (g x : ℂ))) *
                (-(Complex.I * (ℏ : ℂ)) * deriv (fun s ↦ q s * v s) x) +
              h x * (-(Complex.I * (ℏ : ℂ)) * D0))) =
        (1 / 2 : ℂ) * q x *
          (-(Complex.I * (ℏ : ℂ)) *
            ((-(1 / 2 : ℂ) * h x * (((deriv g x : ℝ) : ℂ) / (g x : ℂ))) *
              (-(Complex.I * (ℏ : ℂ)) * deriv (fun s ↦ q s * v s) x))) +
        (1 / 2 : ℂ) * q x *
          (-(Complex.I * (ℏ : ℂ)) * (h x * (-(Complex.I * (ℏ : ℂ)) * D0))) := by ring
  rw [h_cancel]
  have halg := vonRoosNonCan_1d_alg (ℏ : ℂ) (γ : ℂ) (g x : ℂ) ((deriv g x : ℝ) : ℂ) (x : ℂ)
    (q x) (h x) (deriv (fun s ↦ q s * v s) x) (deriv (fun s ↦ q s * vr s) x) (v x) (vr x)
    (Complex.ofReal_ne_zero.mpr hg_pos.ne') (Complex.ofReal_ne_zero.mpr hx)
    (by simpa [Complex.ofReal_div] using hqh)
    (by simpa [Complex.ofReal_div] using hqh')
  linear_combination halg

private lemma deriv_neg_slice {g : ℝ → ℝ} {vr : ℝ → ℂ} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hg_pos : 0 < g x) (hvr : ContDiffAt ℝ 2 vr x) :
    deriv (fun s ↦ ((g (-s) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vr (-s)) (-x) =
      -deriv (fun s ↦ ((g s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vr s) x := by
  let f : ℝ → ℂ := fun s ↦ ((g s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vr s
  have hq_da : DifferentiableAt ℝ (fun s ↦ ((g s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) x :=
    ((hg.rpow_const_of_ne hg_pos.ne').continuousLinearMap_comp
      Complex.ofRealCLM).differentiableAt (by norm_num)
  have hd : HasDerivAt f (deriv f x) (- -x) := by
    rw [neg_neg]
    exact (hq_da.fun_mul (hvr.differentiableAt (by norm_num))).hasDerivAt
  have hcomp : HasDerivAt (f ∘ Neg.neg) ((-1 : ℝ) • deriv f x) (-x) :=
    hd.scomp (-x) (hasDerivAt_neg (-x))
  exact hcomp.deriv.trans (by simp [f])

/-- Polar reduction of the 2D non-canonical von Roos kinetic energy operator (`\ref{scheq-04-m}`,
lines 415–421) on open quadrants `\rho > 0`, `\cos\theta \ne 0`, `\sin\theta \ne 0`. -/
theorem vonRoosNonCanKinetic2D_polar {M : ℝ → ℝ} {u : ℝ × ℝ → ℂ} {ℏ γ ρ θ : ℝ}
    (hρ : 0 < ρ) (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    (hM : ContDiffAt ℝ 2 M ρ) (hM_pos : 0 < M ρ)
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ))
    (hu_refl : ContDiffAt ℝ 2 u (-(ρ * Real.cos θ), -(ρ * Real.sin θ))) :
    vonRoosNonCanKinetic2D M ℏ γ u (ρ * Real.cos θ) (ρ * Real.sin θ) =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (deriv (fun r ↦ deriv (fun s ↦ u (s * Real.cos θ, s * Real.sin θ)) r) ρ +
          ((1 / ρ - deriv M ρ / M ρ : ℝ) : ℂ) *
            deriv (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) ρ +
          ((-(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
            (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
            (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) -
            (γ - 1 / 2) ^ 2 / ρ ^ 2 *
              (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) : ℝ) : ℂ) *
            u (ρ * Real.cos θ, ρ * Real.sin θ) +
          (((γ - 1 / 2) * (1 / ρ) * (deriv M ρ / M ρ) +
            (γ - 1 / 2) / ρ ^ 2 *
              (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) : ℝ) : ℂ) *
            u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)) +
          ((1 / ρ ^ 2 : ℝ) : ℂ) *
            deriv (fun η ↦ deriv (fun ξ ↦ u (ρ * Real.cos ξ, ρ * Real.sin ξ)) η) θ) := by
  let x := ρ * Real.cos θ; let y := ρ * Real.sin θ
  have hx : x ≠ 0 := mul_ne_zero hρ.ne' hcos
  have hy : y ≠ 0 := mul_ne_zero hρ.ne' hsin
  let gx : ℝ → ℝ := fun t ↦ M (Real.sqrt (t ^ 2 + y ^ 2))
  let gy : ℝ → ℝ := fun t ↦ M (Real.sqrt (x ^ 2 + t ^ 2))
  let vx : ℝ → ℂ := fun t ↦ u (t, y); let vy : ℝ → ℂ := fun t ↦ u (x, t)
  let vrx : ℝ → ℂ := fun t ↦ u (-t, -y); let vry : ℝ → ℂ := fun t ↦ u (-x, -t)
  have hmCart := contDiffAt_radial (θ := θ) hρ hM
  have hgx : ContDiffAt ℝ 2 gx x := by
    change ContDiffAt ℝ 2 ((fun q : ℝ × ℝ ↦ M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) ∘
      fun t : ℝ ↦ (t, y)) x
    exact hmCart.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hgy : ContDiffAt ℝ 2 gy y := by
    change ContDiffAt ℝ 2 ((fun q : ℝ × ℝ ↦ M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) ∘
      fun t : ℝ ↦ (x, t)) y
    exact hmCart.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hsq : x ^ 2 + y ^ 2 = ρ ^ 2 := by
    dsimp [x, y]; linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
  have hgx_val : gx x = M ρ := by simp [gx, hsq, Real.sqrt_sq hρ.le]
  have hgy_val : gy y = M ρ := by simp [gy, hsq, Real.sqrt_sq hρ.le]
  have hgx_pos : 0 < gx x := hgx_val.symm ▸ hM_pos
  have hgy_pos : 0 < gy y := hgy_val.symm ▸ hM_pos
  have hvx : ContDiffAt ℝ 2 vx x := by
    change ContDiffAt ℝ 2 (u ∘ fun t : ℝ ↦ (t, y)) x
    exact hu.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hvy : ContDiffAt ℝ 2 vy y := by
    change ContDiffAt ℝ 2 (u ∘ fun t : ℝ ↦ (x, t)) y
    exact hu.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hvrx : ContDiffAt ℝ 2 vrx x := by
    change ContDiffAt ℝ 2 (u ∘ fun t : ℝ ↦ (-t, -y)) x
    exact hu_refl.comp x ((contDiffAt_id.neg).prodMk contDiffAt_const)
  have hvry : ContDiffAt ℝ 2 vry y := by
    change ContDiffAt ℝ 2 (u ∘ fun t : ℝ ↦ (-x, -t)) y
    exact hu_refl.comp y (contDiffAt_const.prodMk (contDiffAt_id.neg))
  have h1x := vonRoosNonCan_1d_expand (ℏ := ℏ) (γ := γ) hx hgx hgx_pos hvx hvrx
  have h1y := vonRoosNonCan_1d_expand (ℏ := ℏ) (γ := γ) hy hgy hgy_pos hvy hvry
  have h_neg_x : deriv (fun t ↦ ((M (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      u (t, -y)) (-x) = -deriv (fun s ↦ ((gx s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vrx s) x := by
    simpa [gx, vrx] using deriv_neg_slice hgx hgx_pos hvrx
  have h_neg_y : deriv (fun t ↦ ((M (Real.sqrt (x ^ 2 + t ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      u (-x, t)) (-y) = -deriv (fun s ↦ ((gy s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vry s) y := by
    simpa [gy, vry] using deriv_neg_slice hgy hgy_pos hvry
  have h_sum : vonRoosNonCanKinetic2D M ℏ γ u x y =
      vonRoosCanKinetic2D M ℏ u x y -
        ((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
          ((-(((γ - 1 / 2) ^ 2 / x ^ 2 : ℝ) : ℂ) + -(((γ - 1 / 2) ^ 2 / y ^ 2 : ℝ) : ℂ)) *
              u (x, y) +
            (((γ - 1 / 2) / x ^ 2 + (1 / 2) * (γ - 1 / 2) * (deriv gx x / M ρ) / x : ℝ) : ℂ) *
              u (-x, -y) +
            (((γ - 1 / 2) / y ^ 2 + (1 / 2) * (γ - 1 / 2) * (deriv gy y / M ρ) / y : ℝ) : ℂ) *
              u (-x, -y)) := by
    have hx_t :
        (1 / 2 : ℂ) * ((M ρ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          (-(Complex.I * (ℏ : ℂ)) *
              deriv (fun t ↦ ((gx t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (-(Complex.I * (ℏ : ℂ)) *
                    deriv (fun s ↦ ((gx s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vx s) t +
                  Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / t : ℝ) : ℂ) *
                    (((gx t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vrx t))) x +
            Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / x : ℝ) : ℂ) *
              (((M ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (-(Complex.I * (ℏ : ℂ)) *
                    (-deriv (fun s ↦ ((gx s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vrx s) x) +
                  Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / (-x) : ℝ) : ℂ) *
                    (((M ρ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vx x)))) =
          (1 / 2 : ℂ) * ((M ρ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
            (-(Complex.I * (ℏ : ℂ)) *
              deriv (fun t ↦ ((gx t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (-(Complex.I * (ℏ : ℂ)) *
                  deriv (fun s ↦ ((gx s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vx s) t)) x) -
            ((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
              (-(((γ - 1 / 2) ^ 2 / x ^ 2 : ℝ) : ℂ) * vx x +
                (((γ - 1 / 2) / x ^ 2 +
                  (1 / 2) * (γ - 1 / 2) * (deriv gx x / M ρ) / x : ℝ) : ℂ) * vrx x) := by
      simpa [hgx_val] using h1x
    have hy_t :
        (1 / 2 : ℂ) * ((M ρ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          (-(Complex.I * (ℏ : ℂ)) *
              deriv (fun t ↦ ((gy t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (-(Complex.I * (ℏ : ℂ)) *
                    deriv (fun s ↦ ((gy s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vy s) t +
                  Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / t : ℝ) : ℂ) *
                    (((gy t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vry t))) y +
            Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / y : ℝ) : ℂ) *
              (((M ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (-(Complex.I * (ℏ : ℂ)) *
                    (-deriv (fun s ↦ ((gy s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vry s) y) +
                  Complex.I * (ℏ : ℂ) * (((γ - 1 / 2) / (-y) : ℝ) : ℂ) *
                    (((M ρ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vy y)))) =
          (1 / 2 : ℂ) * ((M ρ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
            (-(Complex.I * (ℏ : ℂ)) *
              deriv (fun t ↦ ((gy t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (-(Complex.I * (ℏ : ℂ)) *
                  deriv (fun s ↦ ((gy s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * vy s) t)) y) -
            ((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
              (-(((γ - 1 / 2) ^ 2 / y ^ 2 : ℝ) : ℂ) * vy y +
                (((γ - 1 / 2) / y ^ 2 +
                  (1 / 2) * (γ - 1 / 2) * (deriv gy y / M ρ) / y : ℝ) : ℂ) * vry y) := by
      simpa [hgy_val] using h1y
    have hM_xy : Real.sqrt (x ^ 2 + y ^ 2) = ρ := by rw [hsq, Real.sqrt_sq hρ.le]
    rw [vonRoosNonCanKinetic2D_def, vonRoosCanKinetic2D_def]
    simp only [momNonCanX2D_def, momNonCanY2D_def, momCanX2D_def, momCanY2D_def,
      partialX2D_def, partialY2D_def, reflectionXY_apply, neg_sq, neg_neg, hM_xy, h_neg_x, h_neg_y]
    change (1 / 2 : ℂ) * ((M ρ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (_ + _) =
      (1 / 2 : ℂ) * ((M ρ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (_ + _) - _
    dsimp only [gx, gy, vx, vy, vrx, vry] at hx_t hy_t ⊢
    linear_combination hx_t + hy_t
  have hgx_rad : deriv gx x = Real.cos θ * deriv M ρ :=
    partialX2D_radial hρ (hM.of_le (by norm_num))
  have hgy_rad : deriv gy y = Real.sin θ * deriv M ρ :=
    partialY2D_radial hρ (hM.of_le (by norm_num))
  have h_trig : 1 / x ^ 2 + 1 / y ^ 2 =
      (1 / ρ ^ 2) * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) := by
    dsimp [x, y]; field_simp [hρ.ne', hcos, hsin]
  have h_m : (1 / 2 : ℝ) * (γ - 1 / 2) * (deriv gx x / M ρ) / x +
      (1 / 2 : ℝ) * (γ - 1 / 2) * (deriv gy y / M ρ) / y =
      (γ - 1 / 2) * (1 / ρ) * (deriv M ρ / M ρ) := by
    rw [hgx_rad, hgy_rad]; dsimp [x, y]; have hM_ne : M ρ ≠ 0 := hM_pos.ne'
    field_simp [hρ.ne', hcos, hsin, hM_ne]; ring
  rw [show (ρ * Real.cos θ, ρ * Real.sin θ) = (x, y) from rfl, h_sum]
  dsimp only [x, y]
  rw [vonRoosCanKinetic2D_polar hρ hM hM_pos hu]
  have h_c1 : -(((γ - 1 / 2) ^ 2 / (ρ * Real.cos θ) ^ 2 : ℝ) : ℂ) +
      -(((γ - 1 / 2) ^ 2 / (ρ * Real.sin θ) ^ 2 : ℝ) : ℂ) =
      ((-(γ - 1 / 2) ^ 2 / ρ ^ 2 * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) : ℝ) : ℂ) := by
    norm_cast
    calc -((γ - 1 / 2) ^ 2 / (ρ * Real.cos θ) ^ 2) +
          -((γ - 1 / 2) ^ 2 / (ρ * Real.sin θ) ^ 2)
        = -(γ - 1 / 2) ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) := by dsimp [x, y]; ring
      _ = -(γ - 1 / 2) ^ 2 / ρ ^ 2 * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) := by
          rw [h_trig]; ring
  have h_c2 :
      (((γ - 1 / 2) / (ρ * Real.cos θ) ^ 2 +
          (1 / 2) * (γ - 1 / 2) * (deriv gx (ρ * Real.cos θ) / M ρ) / (ρ * Real.cos θ) : ℝ) : ℂ) +
        (((γ - 1 / 2) / (ρ * Real.sin θ) ^ 2 +
          (1 / 2) * (γ - 1 / 2) * (deriv gy (ρ * Real.sin θ) / M ρ) / (ρ * Real.sin θ) : ℝ) : ℂ) =
      (((γ - 1 / 2) * (1 / ρ) * (deriv M ρ / M ρ) +
        (γ - 1 / 2) / ρ ^ 2 * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) : ℝ) : ℂ) := by
    norm_cast
    calc ((γ - 1 / 2) / (ρ * Real.cos θ) ^ 2 +
            (1 / 2) * (γ - 1 / 2) * (deriv gx (ρ * Real.cos θ) / M ρ) / (ρ * Real.cos θ)) +
          ((γ - 1 / 2) / (ρ * Real.sin θ) ^ 2 +
            (1 / 2) * (γ - 1 / 2) * (deriv gy (ρ * Real.sin θ) / M ρ) / (ρ * Real.sin θ))
        = ((1 / 2) * (γ - 1 / 2) * (deriv gx x / M ρ) / x +
            (1 / 2) * (γ - 1 / 2) * (deriv gy y / M ρ) / y) +
          (γ - 1 / 2) * (1 / x ^ 2 + 1 / y ^ 2) := by dsimp [x, y]; ring
      _ = (γ - 1 / 2) * (1 / ρ) * (deriv M ρ / M ρ) +
          (γ - 1 / 2) / ρ ^ 2 * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) := by
          rw [h_m, h_trig]; ring
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one] at h_c1 h_c2 ⊢
  linear_combination -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
    (h_c1 * u (ρ * Real.cos θ, ρ * Real.sin θ) + h_c2 * u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)))

private lemma deriv_ofReal_mul_const (P : ℝ → ℝ) (c : ℂ) (ρ : ℝ) (hP : ContDiffAt ℝ 2 P ρ) :
    deriv (fun r ↦ (P r : ℂ) * c) ρ = ((deriv P ρ : ℝ) : ℂ) * c ∧
      deriv (fun r ↦ deriv (fun s ↦ (P s : ℂ) * c) r) ρ =
        ((deriv (deriv P) ρ : ℝ) : ℂ) * c := by
  refine ⟨(((hP.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).mul_const c).deriv, ?_⟩
  have hev : (fun r ↦ deriv (fun s ↦ (P s : ℂ) * c) r) =ᶠ[𝓝 ρ]
      (fun r ↦ ((deriv P r : ℝ) : ℂ) * c) := by
    filter_upwards [hP.eventually (by norm_num)] with r hr
    exact (((hr.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).mul_const c).deriv
  rw [hev.deriv_eq]
  have hd2 : DifferentiableAt ℝ (deriv P) ρ := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ P) ρ :=
      (hP.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have h2 : deriv P = fun t ↦ fderiv ℝ P t 1 := by ext t; rw [← fderiv_apply_one_eq_deriv]
    rw [h2]; exact (ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp ρ h1
  exact ((hd2.hasDerivAt.ofReal_comp).mul_const c).deriv

private lemma deriv_ofReal_real (f : ℝ → ℝ) (θ : ℝ) :
    deriv (fun ξ ↦ (f ξ : ℂ)) θ = ((deriv f θ : ℝ) : ℂ) := by
  by_cases hd : DifferentiableAt ℝ f θ
  · exact (hd.hasDerivAt.ofReal_comp).deriv
  · have hnd : ¬DifferentiableAt ℝ (fun ξ ↦ (f ξ : ℂ)) θ := fun h ↦ by
      have hre : f = Complex.re ∘ fun ξ ↦ (f ξ : ℂ) := by ext ξ; simp
      exact hd (hre ▸ Complex.reCLM.differentiableAt.comp θ h)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd,
      Complex.ofReal_zero]

private lemma vonRoosNonCanKinetic2D_polar_product_base {M P Φ : ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    {ℏ γ ρ θ : ℝ} (hρ : 0 < ρ) (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    (hM : ContDiffAt ℝ 2 M ρ) (hM_pos : 0 < M ρ) (hP : ContDiffAt ℝ 2 P ρ)
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ))
    (hu_refl : ContDiffAt ℝ 2 u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)))
    (hprod : ∀ᶠ q in 𝓝 (ρ, θ), u (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
      (P q.1 : ℂ) * (Φ q.2 : ℂ)) :
    vonRoosNonCanKinetic2D M ℏ γ u (ρ * Real.cos θ) (ρ * Real.sin θ) =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (((deriv (deriv P) ρ : ℝ) : ℂ) * (Φ θ : ℂ) +
          ((1 / ρ - deriv M ρ / M ρ : ℝ) : ℂ) * (((deriv P ρ : ℝ) : ℂ) * (Φ θ : ℂ)) +
          ((-(1 / 4 : ℝ) * (deriv (deriv M) ρ / M ρ) +
            (7 / 16 : ℝ) * (deriv M ρ / M ρ) ^ 2 -
            (1 / 4 : ℝ) * (1 / ρ) * (deriv M ρ / M ρ) -
            (γ - 1 / 2) ^ 2 / ρ ^ 2 *
              (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) : ℝ) : ℂ) *
            ((P ρ : ℂ) * (Φ θ : ℂ)) +
          (((γ - 1 / 2) * (1 / ρ) * (deriv M ρ / M ρ) +
            (γ - 1 / 2) / ρ ^ 2 *
              (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) : ℝ) : ℂ) *
            u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)) +
          ((1 / ρ ^ 2 : ℝ) : ℂ) * ((P ρ : ℂ) * ((deriv (deriv Φ) θ : ℝ) : ℂ))) := by
  have hpol := vonRoosNonCanKinetic2D_polar (ℏ := ℏ) (γ := γ) hρ hcos hsin hM hM_pos hu hu_refl
  have hev_r : (fun r ↦ u (r * Real.cos θ, r * Real.sin θ)) =ᶠ[𝓝 ρ]
      (fun r ↦ (P r : ℂ) * (Φ θ : ℂ)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hprod
  have hev_dr : (fun r ↦ deriv (fun s ↦ u (s * Real.cos θ, s * Real.sin θ)) r) =ᶠ[𝓝 ρ]
      (fun r ↦ deriv (fun s ↦ (P s : ℂ) * (Φ θ : ℂ)) r) := by
    rcases eventually_nhds_iff.mp hprod with ⟨O, hOU, hOopen, hOmem⟩
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hOopen.mem_nhds hOmem)] with r hr
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hOopen.mem_nhds hr)] with s hs
    exact hOU (s, θ) hs
  have hev_dθ : (fun η ↦ deriv (fun ξ ↦ u (ρ * Real.cos ξ, ρ * Real.sin ξ)) η) =ᶠ[𝓝 θ]
      (fun η ↦ (P ρ : ℂ) * ((deriv Φ η : ℝ) : ℂ)) := by
    rcases eventually_nhds_iff.mp hprod with ⟨O, hOU, hOopen, hOmem⟩
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hOopen.mem_nhds hOmem)] with η hη
    have hξ : (fun ξ ↦ u (ρ * Real.cos ξ, ρ * Real.sin ξ)) =ᶠ[𝓝 η]
        (fun ξ ↦ (P ρ : ℂ) * (Φ ξ : ℂ)) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hOopen.mem_nhds hη)] with ξ hξ
      exact hOU (ρ, ξ) hξ
    rw [hξ.deriv_eq, deriv_const_mul_field, deriv_ofReal_real]
  obtain ⟨hP1, hP2⟩ := deriv_ofReal_mul_const P (Φ θ : ℂ) ρ hP
  have hΦ2 : deriv (fun η ↦ deriv (fun ξ ↦ u (ρ * Real.cos ξ, ρ * Real.sin ξ)) η) θ =
      (P ρ : ℂ) * ((deriv (deriv Φ) θ : ℝ) : ℂ) := by
    rw [hev_dθ.deriv_eq, deriv_const_mul_field, deriv_ofReal_real]
  rw [hpol, hev_dr.deriv_eq, hev_r.deriv_eq, hP1, hP2, hΦ2, mem_of_mem_nhds hprod]

/-- Separated `\hat{R}`-even reduction (`\ref{scheq-05-m}`–`\ref{scheq-09-m}`, lines 424–454). -/
theorem vonRoosNonCanKinetic2D_polar_even_product {M P Φ : ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    {ℏ γ ρ θ : ℝ} (m : ℕ) (hρ : 0 < ρ) (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    (hM : ContDiffAt ℝ 2 M ρ) (hM_pos : 0 < M ρ) (hP : ContDiffAt ℝ 2 P ρ)
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ))
    (hu_refl : ContDiffAt ℝ 2 u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)))
    (hprod : ∀ᶠ q in 𝓝 (ρ, θ), u (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
      (P q.1 : ℂ) * (Φ q.2 : ℂ))
    (h_even : u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)) = (P ρ : ℂ) * (Φ θ : ℂ))
    (h_ang : deriv (deriv Φ) θ -
        (γ - 1 / 2) * (γ - 3 / 2) * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) * Φ θ =
      -(nonCanonicalEvenQuantumNum γ m ^ 2) * Φ θ) :
    vonRoosNonCanKinetic2D M ℏ γ u (ρ * Real.cos θ) (ρ * Real.sin θ) =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (((deriv (deriv P) ρ + (1 / ρ - deriv M ρ / M ρ) * deriv P ρ +
          (-(1 / 4) * (deriv (deriv M) ρ / M ρ) + (7 / 16) * (deriv M ρ / M ρ) ^ 2 +
            (γ - 3 / 4) * (1 / ρ) * (deriv M ρ / M ρ) -
            nonCanonicalEvenQuantumNum γ m ^ 2 / ρ ^ 2) * P ρ) * Φ θ : ℝ) : ℂ) := by
  rw [vonRoosNonCanKinetic2D_polar_product_base (ℏ := ℏ) (γ := γ) hρ hcos hsin hM hM_pos hP
    hu hu_refl hprod, h_even]
  have hang_c : ((deriv (deriv Φ) θ : ℝ) : ℂ) =
      (((γ - 1 / 2) * (γ - 3 / 2) * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) * Φ θ -
        nonCanonicalEvenQuantumNum γ m ^ 2 * Φ θ : ℝ) : ℂ) := by congr 1; linarith
  rw [hang_c]; push_cast; ring

/-- Separated `\hat{R}`-odd reduction (`\ref{scheq-05-m}`, `\ref{scheq-07-m}`, `\ref{scheq-10-m}`,
`\ref{scheq-11-m}`, lines 424–461). -/
theorem vonRoosNonCanKinetic2D_polar_odd_product {M P Φ : ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    {ℏ γ ρ θ : ℝ} (m : ℕ) (hρ : 0 < ρ) (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    (hM : ContDiffAt ℝ 2 M ρ) (hM_pos : 0 < M ρ) (hP : ContDiffAt ℝ 2 P ρ)
    (hu : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ))
    (hu_refl : ContDiffAt ℝ 2 u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)))
    (hprod : ∀ᶠ q in 𝓝 (ρ, θ), u (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
      (P q.1 : ℂ) * (Φ q.2 : ℂ))
    (h_odd : u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)) = -((P ρ : ℂ) * (Φ θ : ℂ)))
    (h_ang : deriv (deriv Φ) θ -
        (γ - 1 / 2) * (γ + 1 / 2) * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) * Φ θ =
      -(nonCanonicalOddQuantumNum γ m ^ 2) * Φ θ) :
    vonRoosNonCanKinetic2D M ℏ γ u (ρ * Real.cos θ) (ρ * Real.sin θ) =
      -((ℏ : ℂ) ^ 2 / (2 * (M ρ : ℂ))) *
        (((deriv (deriv P) ρ + (1 / ρ - deriv M ρ / M ρ) * deriv P ρ +
          (-(1 / 4) * (deriv (deriv M) ρ / M ρ) + (7 / 16) * (deriv M ρ / M ρ) ^ 2 -
            (γ - 1 / 4) * (1 / ρ) * (deriv M ρ / M ρ) -
            nonCanonicalOddQuantumNum γ m ^ 2 / ρ ^ 2) * P ρ) * Φ θ : ℝ) : ℂ) := by
  rw [vonRoosNonCanKinetic2D_polar_product_base (ℏ := ℏ) (γ := γ) hρ hcos hsin hM hM_pos hP
    hu hu_refl hprod, h_odd]
  have hang_c : ((deriv (deriv Φ) θ : ℝ) : ℂ) =
      (((γ - 1 / 2) * (γ + 1 / 2) * (1 / Real.cos θ ^ 2 + 1 / Real.sin θ ^ 2) * Φ θ -
        nonCanonicalOddQuantumNum γ m ^ 2 * Φ θ : ℝ) : ℂ) := by congr 1; linarith
  rw [hang_c]; push_cast; ring

end NonCanonicalPolarReduction

section NonCanonicalRadialODEs

private lemma pdm_radial_coeff_alg {m₀ ω ℏ a E ρ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (hρ : 0 < ρ) :
    2 * pdmMass m₀ ω ℏ a ρ * E / ℏ ^ 2 -
        pdmMass m₀ ω ℏ a ρ ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 2 =
      (2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) -
        (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) := by
  rw [pdmMass_eq_rpow_of_pos a hρ]
  have hlam_pos := lambda0_pos hm₀ hω hℏ
  have hlam_sq : m₀ * ω / ℏ = (lambda0 m₀ ω ℏ) ^ 2 := (lambda0_sq hm₀.le hω.le hℏ.le).symm
  have hpow_lam : ((lambda0 m₀ ω ℏ) ^ 2) ^ 2 * ((lambda0 m₀ ω ℏ) ^ (2 * a)) ^ 2 =
      (lambda0 m₀ ω ℏ) ^ (4 * a + 4) := by
    rw [← Real.rpow_natCast (lambda0 m₀ ω ℏ ^ 2) 2,
      ← Real.rpow_natCast (lambda0 m₀ ω ℏ ^ (2 * a)) 2,
      ← Real.rpow_natCast (lambda0 m₀ ω ℏ) 2,
      ← Real.rpow_mul hlam_pos.le, ← Real.rpow_mul hlam_pos.le, ← Real.rpow_add hlam_pos]
    congr 1; push_cast; ring
  have hpow_ρ : (ρ ^ (2 * a)) ^ 2 * ρ ^ 2 = ρ ^ (4 * a + 2) := by
    rw [← Real.rpow_natCast (ρ ^ (2 * a)) 2, ← Real.rpow_natCast ρ 2,
      ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
    congr 1; push_cast; ring
  have h2 : (m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a)) ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 2 =
      (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) := by
    calc (m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a)) ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 2
        = (m₀ * ω / ℏ) ^ 2 * ((lambda0 m₀ ω ℏ) ^ (2 * a)) ^ 2 * ((ρ ^ (2 * a)) ^ 2 * ρ ^ 2) := by
          ring
      _ = (((lambda0 m₀ ω ℏ) ^ 2) ^ 2 * ((lambda0 m₀ ω ℏ) ^ (2 * a)) ^ 2) *
            ((ρ ^ (2 * a)) ^ 2 * ρ ^ 2) := by rw [hlam_sq]
      _ = (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) := by rw [hpow_lam, hpow_ρ]
  rw [h2]; ring

/-- Substitution of `pdmMass` into the non-canonical even radial equation (`\ref{scheq-08-m}`)
yields (`\ref{scheq-16-m}`, line 557). -/
theorem nonCanonicalEvenRadialODE_eq {m₀ ω ℏ a γ E ρ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (hρ : 0 < ρ) (m : ℕ) (P : ℝ → ℝ) :
    deriv (deriv P) ρ + (1 / ρ - deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) * deriv P ρ +
        (-(1 / 4) * (deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ) +
          (7 / 16) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) ^ 2 +
          (γ - 3 / 4) * (1 / ρ) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) +
          2 * pdmMass m₀ ω ℏ a ρ * E / ℏ ^ 2 -
          nonCanonicalEvenQuantumNum γ m ^ 2 / ρ ^ 2 -
          pdmMass m₀ ω ℏ a ρ ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 2) * P ρ =
      deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) -
          (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          (nonCanonicalEvenQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 - (2 * γ - 1) * a) / ρ ^ 2) *
          P ρ := by
  rw [deriv_pdmMass_div hm₀ hω hℏ a hρ, deriv_deriv_pdmMass_div hm₀ hω hℏ a hρ]
  have hpot := pdm_radial_coeff_alg (a := a) (E := E) hm₀ hω hℏ hρ
  have h_ang : -(1 / 4 : ℝ) * (2 * a * (2 * a - 1) / ρ ^ 2) +
      (7 / 16 : ℝ) * (2 * a / ρ) ^ 2 + (γ - 3 / 4) * (1 / ρ) * (2 * a / ρ) -
      nonCanonicalEvenQuantumNum γ m ^ 2 / ρ ^ 2 =
      -((nonCanonicalEvenQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 - (2 * γ - 1) * a) / ρ ^ 2) := by
    field_simp [hρ.ne']; ring
  linear_combination (hpot + h_ang) * P ρ

/-- Substitution of `pdmMass` into the non-canonical odd radial equation (`\ref{scheq-10-m}`)
yields (`\ref{scheq-17-m}`, line 562). -/
theorem nonCanonicalOddRadialODE_eq {m₀ ω ℏ a γ E ρ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (hρ : 0 < ρ) (m : ℕ) (P : ℝ → ℝ) :
    deriv (deriv P) ρ + (1 / ρ - deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) * deriv P ρ +
        (-(1 / 4) * (deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ) +
          (7 / 16) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) ^ 2 -
          (γ - 1 / 4) * (1 / ρ) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) +
          2 * pdmMass m₀ ω ℏ a ρ * E / ℏ ^ 2 -
          nonCanonicalOddQuantumNum γ m ^ 2 / ρ ^ 2 -
          pdmMass m₀ ω ℏ a ρ ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 2) * P ρ =
      deriv (deriv P) ρ + (1 - 2 * a) * (1 / ρ) * deriv P ρ +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) -
          (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          (nonCanonicalOddQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 + (2 * γ - 1) * a) / ρ ^ 2) *
          P ρ := by
  rw [deriv_pdmMass_div hm₀ hω hℏ a hρ, deriv_deriv_pdmMass_div hm₀ hω hℏ a hρ]
  have hpot := pdm_radial_coeff_alg (a := a) (E := E) hm₀ hω hℏ hρ
  have h_ang : -(1 / 4 : ℝ) * (2 * a * (2 * a - 1) / ρ ^ 2) +
      (7 / 16 : ℝ) * (2 * a / ρ) ^ 2 - (γ - 1 / 4) * (1 / ρ) * (2 * a / ρ) -
      nonCanonicalOddQuantumNum γ m ^ 2 / ρ ^ 2 =
      -((nonCanonicalOddQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 + (2 * γ - 1) * a) / ρ ^ 2) := by
    field_simp [hρ.ne']; ring
  linear_combination (hpot + h_ang) * P ρ

private lemma contact_radial_operator_transform {m₀ ω ℏ a E C ρ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hρ : 0 < ρ)
    {Q : ℝ → ℝ} (hQ : ContDiffAt ℝ 2 Q (contactCoord m₀ ω ℏ a ρ)) :
    let ξ := contactCoord m₀ ω ℏ a ρ
    deriv (deriv (fun r ↦ Q (contactCoord m₀ ω ℏ a r))) ρ +
        (1 - 2 * a) * (1 / ρ) * deriv (fun r ↦ Q (contactCoord m₀ ω ℏ a r)) ρ +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) -
          (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) - C / ρ ^ 2) * Q ξ =
      ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
        (deriv (deriv Q) ξ + (1 - a) / ((a + 1) * ξ) * deriv Q ξ +
          ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ) / (a + 1) - ξ ^ 2 -
            C / ((a + 1) ^ 2 * ξ ^ 2)) * Q ξ) := by
  intro ξ
  have ha1 : a + 1 ≠ 0 := by linarith
  have hlam_pos := lambda0_pos hm₀ hω hℏ
  set c : ℝ := (lambda0 m₀ ω ℏ) ^ (a + 1) / Real.sqrt (a + 1)
  have hc_pos : 0 < c := div_pos (Real.rpow_pos_of_pos hlam_pos _) (Real.sqrt_pos.mpr (by linarith))
  have hc_sq : c ^ 2 = (lambda0 m₀ ω ℏ) ^ (2 * a + 2) / (a + 1) := by
    dsimp [c]; rw [div_pow, Real.sq_sqrt (by linarith), sq, ← Real.rpow_add hlam_pos]
    congr 1; ring_nf
  have hd_ξ : ∀ {r : ℝ}, 0 < r →
      HasDerivAt (contactCoord m₀ ω ℏ a) (c * (a + 1) * r ^ a) r := fun {r} hr ↦
    (hasDerivAt_contactCoord m₀ ω ℏ a hr).congr_deriv (by dsimp [c]; ring)
  have hQ_ev : ∀ᶠ r in 𝓝 ρ, ContDiffAt ℝ 2 Q (contactCoord m₀ ω ℏ a r) :=
    (hasDerivAt_contactCoord m₀ ω ℏ a hρ).continuousAt.eventually (hQ.eventually (by norm_num))
  have hd1_ev : deriv (fun r ↦ Q (contactCoord m₀ ω ℏ a r)) =ᶠ[𝓝 ρ]
      (fun r ↦ deriv Q (contactCoord m₀ ω ℏ a r) * (c * (a + 1) * r ^ a)) := by
    filter_upwards [eventually_gt_nhds hρ, hQ_ev] with r hr hQr
    exact ((hQr.differentiableAt (by norm_num)).hasDerivAt.comp r (hd_ξ hr)).deriv
  have hdQ_da : DifferentiableAt ℝ (deriv Q) ξ := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ Q) ξ :=
      (hQ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have h2 : deriv Q = fun t ↦ fderiv ℝ Q t 1 := by ext t; rw [← fderiv_apply_one_eq_deriv]
    rw [h2]; exact (ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp ξ h1
  have hd_pow_a : HasDerivAt (fun r ↦ c * (a + 1) * r ^ a)
      (c * (a + 1) * (a * ρ ^ (a - 1))) ρ :=
    ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hρ.ne')).const_mul _).congr_deriv (by ring)
  have hd2 : deriv (deriv (fun r ↦ Q (contactCoord m₀ ω ℏ a r))) ρ =
      (deriv (deriv Q) ξ * (c * (a + 1) * ρ ^ a)) * (c * (a + 1) * ρ ^ a) +
        deriv Q ξ * (c * (a + 1) * (a * ρ ^ (a - 1))) := by
    rw [hd1_ev.deriv_eq]; exact ((hdQ_da.hasDerivAt.comp ρ (hd_ξ hρ)).fun_mul hd_pow_a).deriv
  rw [hd2, hd1_ev.eq_of_nhds]
  have hρ_a1 : ρ ^ (a - 1) = ρ ^ a / ρ := by rw [Real.rpow_sub hρ, Real.rpow_one]
  have hρ_2a : (ρ ^ a) ^ 2 = ρ ^ (2 * a) := by rw [sq, ← Real.rpow_add hρ]; congr 1; ring
  have hξ_sq : contactCoord m₀ ω ℏ a ρ ^ 2 =
      (lambda0 m₀ ω ℏ) ^ (2 * a + 2) / (a + 1) * ρ ^ (2 * a + 2) := by
    rw [contactCoord_sq ha hρ.le, show 2 * (a + 1) = 2 * a + 2 by ring]
  have hρa1_ne : ρ ^ (a + 1) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  have hρ2a_ne : ρ ^ (2 * a) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  have hlam_ne : (lambda0 m₀ ω ℏ) ^ (2 * a + 2) ≠ 0 := (Real.rpow_pos_of_pos hlam_pos _).ne'
  have h_d2 : (c * (a + 1) * ρ ^ a) * (c * (a + 1) * ρ ^ a) =
      (lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a) := by
    calc (c * (a + 1) * ρ ^ a) * (c * (a + 1) * ρ ^ a)
        = c ^ 2 * (a + 1) ^ 2 * (ρ ^ a) ^ 2 := by ring
      _ = ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) / (a + 1)) * (a + 1) ^ 2 * ρ ^ (2 * a) := by
          rw [hc_sq, hρ_2a]
      _ = (lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a) := by field_simp [ha1]
  have h_d1 : c * (a + 1) * (a * ρ ^ (a - 1)) +
      (1 - 2 * a) * (1 / ρ) * (c * (a + 1) * ρ ^ a) =
      ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
        ((1 - a) / ((a + 1) * contactCoord m₀ ω ℏ a ρ)) := by
    have h_ρ_pow : ρ ^ a / ρ * ρ ^ (a + 1) = ρ ^ (2 * a) := by
      rw [← hρ_a1, ← Real.rpow_add hρ]; congr 1; ring
    have h_lhs : c * (a + 1) * (a * ρ ^ (a - 1)) +
        (1 - 2 * a) * (1 / ρ) * (c * (a + 1) * ρ ^ a) =
        c * (a + 1) * (1 - a) * (ρ ^ a / ρ) := by rw [hρ_a1]; field_simp [hρ.ne']; ring
    rw [h_lhs, contactCoord_def]
    calc c * (a + 1) * (1 - a) * (ρ ^ a / ρ)
        = c ^ 2 * (a + 1) * (1 - a) * (ρ ^ a / ρ * ρ ^ (a + 1)) / (c * ρ ^ (a + 1)) := by
          field_simp [hc_pos.ne', hρ.ne', hρa1_ne]
      _ = ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) / (a + 1)) * (a + 1) * (1 - a) * ρ ^ (2 * a) /
            (c * ρ ^ (a + 1)) := by rw [hc_sq, h_ρ_pow]
      _ = ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
            ((1 - a) / ((a + 1) * (c * ρ ^ (a + 1)))) := by
          field_simp [ha1, hc_pos.ne', hρa1_ne]
  have h_e : ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
      ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ) / (a + 1)) =
      (2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) := by
    have hlam_add : (lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ) =
        (lambda0 m₀ ω ℏ) ^ (2 * a) := by rw [← Real.rpow_add hlam_pos]; congr 1; ring
    calc ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
          ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ) / (a + 1))
        = (2 * m₀ * E / ℏ ^ 2) *
            ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ)) * ρ ^ (2 * a) := by
          field_simp [ha1]
      _ = (2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) := by rw [hlam_add]
  have h_w : ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
      contactCoord m₀ ω ℏ a ρ ^ 2 = (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) := by
    rw [hξ_sq]
    have hlam_add : (lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (lambda0 m₀ ω ℏ) ^ (2 * a + 2) =
        (lambda0 m₀ ω ℏ) ^ (4 * a + 4) := by rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have hρ_add : ρ ^ (2 * a) * ρ ^ (2 * a + 2) = ρ ^ (4 * a + 2) := by
      rw [← Real.rpow_add hρ]; congr 1; ring
    calc ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
          ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) / (a + 1) * ρ ^ (2 * a + 2))
        = ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (lambda0 m₀ ω ℏ) ^ (2 * a + 2)) *
            (ρ ^ (2 * a) * ρ ^ (2 * a + 2)) := by field_simp [ha1]
      _ = (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) := by rw [hlam_add, hρ_add]
  have h_c : ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
      (C / ((a + 1) ^ 2 * contactCoord m₀ ω ℏ a ρ ^ 2)) = C / ρ ^ 2 := by
    rw [hξ_sq, show ρ ^ (2 * a + 2) = ρ ^ (2 * a) * ρ ^ 2 by rw [Real.rpow_add hρ]; norm_cast]
    field_simp [ha1, hlam_ne, hρ2a_ne, hρ.ne']
  dsimp only [ξ]
  have h_expand :
      (lambda0 m₀ ω ℏ ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
        (deriv (deriv Q) (contactCoord m₀ ω ℏ a ρ) +
          (1 - a) / ((a + 1) * contactCoord m₀ ω ℏ a ρ) * deriv Q (contactCoord m₀ ω ℏ a ρ) +
          ((2 * m₀ * E / ℏ ^ 2) * lambda0 m₀ ω ℏ ^ (-2 : ℝ) / (a + 1) -
            contactCoord m₀ ω ℏ a ρ ^ 2 -
            C / ((a + 1) ^ 2 * contactCoord m₀ ω ℏ a ρ ^ 2)) * Q (contactCoord m₀ ω ℏ a ρ)) =
      (lambda0 m₀ ω ℏ ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
          deriv (deriv Q) (contactCoord m₀ ω ℏ a ρ) +
        ((lambda0 m₀ ω ℏ ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
          ((1 - a) / ((a + 1) * contactCoord m₀ ω ℏ a ρ))) * deriv Q (contactCoord m₀ ω ℏ a ρ) +
        ((lambda0 m₀ ω ℏ ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
            ((2 * m₀ * E / ℏ ^ 2) * lambda0 m₀ ω ℏ ^ (-2 : ℝ) / (a + 1)) -
          (lambda0 m₀ ω ℏ ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) * contactCoord m₀ ω ℏ a ρ ^ 2 -
          (lambda0 m₀ ω ℏ ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
            (C / ((a + 1) ^ 2 * contactCoord m₀ ω ℏ a ρ ^ 2))) *
          Q (contactCoord m₀ ω ℏ a ρ) := by ring
  rw [h_expand, h_e, h_w, h_c, ← h_d1, ← h_d2]
  ring

/-- Contact point transformation (`\ref{cpt}`) maps (`\ref{scheq-16-m}`) to (`\ref{r-even-01}`). -/
theorem nonCanonicalEvenRadialODE_contact {m₀ ω ℏ a γ E ρ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hρ : 0 < ρ) (m : ℕ)
    {Q : ℝ → ℝ} (hQ : ContDiffAt ℝ 2 Q (contactCoord m₀ ω ℏ a ρ)) :
    let ξ := contactCoord m₀ ω ℏ a ρ
    deriv (deriv (fun r ↦ Q (contactCoord m₀ ω ℏ a r))) ρ +
        (1 - 2 * a) * (1 / ρ) * deriv (fun r ↦ Q (contactCoord m₀ ω ℏ a r)) ρ +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) -
          (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          (nonCanonicalEvenQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 - (2 * γ - 1) * a) / ρ ^ 2) *
          Q ξ =
      ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
        (deriv (deriv Q) ξ + (1 - a) / ((a + 1) * ξ) * deriv Q ξ +
          ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ) / (a + 1) - ξ ^ 2 -
            (nonCanonicalEvenQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 - (2 * γ - 1) * a) /
              ((a + 1) ^ 2 * ξ ^ 2)) * Q ξ) :=
  contact_radial_operator_transform hm₀ hω hℏ ha hρ hQ

/-- Contact point transformation (`\ref{cpt}`) maps (`\ref{scheq-17-m}`) to (`\ref{r-odd-01}`). -/
theorem nonCanonicalOddRadialODE_contact {m₀ ω ℏ a γ E ρ : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hρ : 0 < ρ) (m : ℕ)
    {Q : ℝ → ℝ} (hQ : ContDiffAt ℝ 2 Q (contactCoord m₀ ω ℏ a ρ)) :
    let ξ := contactCoord m₀ ω ℏ a ρ
    deriv (deriv (fun r ↦ Q (contactCoord m₀ ω ℏ a r))) ρ +
        (1 - 2 * a) * (1 / ρ) * deriv (fun r ↦ Q (contactCoord m₀ ω ℏ a r)) ρ +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (2 * a) * ρ ^ (2 * a) -
          (lambda0 m₀ ω ℏ) ^ (4 * a + 4) * ρ ^ (4 * a + 2) -
          (nonCanonicalOddQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 + (2 * γ - 1) * a) / ρ ^ 2) *
          Q ξ =
      ((lambda0 m₀ ω ℏ) ^ (2 * a + 2) * (a + 1) * ρ ^ (2 * a)) *
        (deriv (deriv Q) ξ + (1 - a) / ((a + 1) * ξ) * deriv Q ξ +
          ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ) / (a + 1) - ξ ^ 2 -
            (nonCanonicalOddQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 + (2 * γ - 1) * a) /
              ((a + 1) ^ 2 * ξ ^ 2)) * Q ξ) :=
  contact_radial_operator_transform hm₀ hω hℏ ha hρ hQ

/-- Compact form equivalence between (`\ref{r-even-01}`) and (`\ref{r-even-02}`). -/
theorem nonCanonicalEvenRadialODE_contact_compact {m₀ ω ℏ a γ E ξ : ℝ}
    (ha : -1 < a) (hξ : ξ ≠ 0) (m : ℕ) (Q Q' Q'' : ℝ) :
    Q'' + (1 - a) / ((a + 1) * ξ) * Q' +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ) / (a + 1) - ξ ^ 2 -
          (nonCanonicalEvenQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 - (2 * γ - 1) * a) /
            ((a + 1) ^ 2 * ξ ^ 2)) * Q =
      Q'' + (1 - a) / ((a + 1) * ξ) * Q' +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ) * (a + 1) * ξ ^ 2 -
            (a + 1) ^ 2 * ξ ^ 4 - nonCanonicalEvenQuantumNum γ m ^ 2 +
            3 / 4 * a ^ 2 + (2 * γ - 1) * a) / ((a + 1) ^ 2 * ξ ^ 2) * Q := by
  have ha1 : a + 1 ≠ 0 := by linarith
  field_simp [ha1, hξ]; ring

/-- Compact form equivalence between (`\ref{r-odd-01}`) and (`\ref{r-odd-02}`). -/
theorem nonCanonicalOddRadialODE_contact_compact {m₀ ω ℏ a γ E ξ : ℝ}
    (ha : -1 < a) (hξ : ξ ≠ 0) (m : ℕ) (Q Q' Q'' : ℝ) :
    Q'' + (1 - a) / ((a + 1) * ξ) * Q' +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ) / (a + 1) - ξ ^ 2 -
          (nonCanonicalOddQuantumNum γ m ^ 2 - 3 / 4 * a ^ 2 + (2 * γ - 1) * a) /
            ((a + 1) ^ 2 * ξ ^ 2)) * Q =
      Q'' + (1 - a) / ((a + 1) * ξ) * Q' +
        ((2 * m₀ * E / ℏ ^ 2) * (lambda0 m₀ ω ℏ) ^ (-2 : ℝ) * (a + 1) * ξ ^ 2 -
            (a + 1) ^ 2 * ξ ^ 4 - nonCanonicalOddQuantumNum γ m ^ 2 +
            3 / 4 * a ^ 2 - (2 * γ - 1) * a) / ((a + 1) ^ 2 * ξ ^ 2) * Q := by
  have ha1 : a + 1 ≠ 0 := by linarith
  field_simp [ha1, hξ]; ring

end NonCanonicalRadialODEs

end Papers.arxiv_2605_08986
