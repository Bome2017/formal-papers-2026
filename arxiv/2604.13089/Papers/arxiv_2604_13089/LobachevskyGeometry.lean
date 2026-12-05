module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Analytic Geometry in the Lobachevsky Plane (Polar Coordinates & Asymptotics)

This module formalizes Section 2 of Alexander Shnirelman's paper *On the Structure of Asymptotic
Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`), establishing the polar-coordinate distance
formulas and large-scale asymptotic expansions on the Poincaré disk model `TauCeti.PoincareDisc`
of the Lobachevsky plane.

## Main declarations

- `Papers.«arxiv-2604.13089».poincarePolarPoint`: the point in `TauCeti.PoincareDisc` with
  polar parameter $\rho \in \mathbb{R}$ and angle $\varphi \in \mathbb{R}$, given in complex
  coordinates by $z = \tanh(\rho / 2) e^{i\varphi}$.
- `Papers.«arxiv-2604.13089».dist_poincarePolarPoint_origin` and
  `Papers.«arxiv-2604.13089».two_mul_dist_poincarePolarPoint_origin_of_nonneg`: the distance in
  `TauCeti.PoincareDisc` from the origin to `poincarePolarPoint ρ φ` equals $|\rho| / 2$ (so
  the curvature-$-1$ distance $2 d$ equals $|\rho|$).
- `Papers.«arxiv-2604.13089».cosh_two_mul_dist_poincarePolarPoint`: hyperbolic law of cosines in
  polar coordinates:
  $\cosh(2 d(x_1, x_2)) = (1 - \varepsilon^2 / 2)\cosh(\rho_1 - \rho_2)
    + (\varepsilon^2 / 2)\cosh(\rho_1 + \rho_2)$
  where $\varepsilon^2 = 1 - \cos(\varphi_1 - \varphi_2)$.
- `Papers.«arxiv-2604.13089».polarCrossRatioSq`,
  `Papers.«arxiv-2604.13089».polarCrossRatioSq_eq_tanh_sq_dist`: exact identity
  $1 - 8 / ((2 - \varepsilon^2)(t + t^{-1})^2 + \varepsilon^2(s + s^{-1})^2)
    = \tanh^2 d(x_1, x_2) = A^2$
  from equations (2.1) and (2.4)–(2.5).
- `Papers.«arxiv-2604.13089».dist_poincarePolarPoint_eq_log_cosh`: exact logarithmic distance
  formula $d(x_1, x_2) = \log(\cosh d + \sqrt{\cosh^2 d - 1})$.
- `Papers.«arxiv-2604.13089».rescaled_two_mul_dist_poincarePolarPoint_asymptotic` and
  `Papers.«arxiv-2604.13089».rescaled_two_mul_dist_poincarePolarPoint_uniform_bound`: the
  asymptotic scaling estimate
  $N^{-1} (2 d(x_1, x_2)) = \max(|R_1 - R_2|, R_1 + R_2 - 2\Phi) + O(1/N)$
  for $\rho_i = N R_i$ and $\varphi_1 - \varphi_2 = e^{-N\Phi}$.

## Source correspondence

- `main.tex`, Section 2 (`Analytic geometry in the Lobachevsky
  plane`, lines 295–368), equations (2.1)–(2.12).
-/

public section

open Real Complex
open scoped Topology

namespace Papers.arxiv_2604_13089

/-! ### Polar Coordinates in `TauCeti.PoincareDisc` -/

private lemma abs_tanh_lt_one (t : ℝ) : |Real.tanh t| < 1 := by
  rw [abs_lt]
  exact ⟨Real.neg_one_lt_tanh t, Real.tanh_lt_one t⟩

/-- Point in the Poincaré disk `TauCeti.PoincareDisc` with polar parameter $\rho \in \mathbb{R}$
and angle $\varphi \in \mathbb{R}$, given in complex coordinates by
$z = \tanh(\rho / 2) e^{i\varphi}$. -/
noncomputable def poincarePolarPoint (ρ φ : ℝ) : TauCeti.PoincareDisc :=
  Complex.UnitDisc.toPoincare
    ⟨(Real.tanh (ρ / 2) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I), by
      rw [Subsemigroup.mem_unitBall, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact abs_tanh_lt_one (ρ / 2)⟩

/-- Complex coordinate of `poincarePolarPoint ρ φ` in the open unit disk. -/
theorem coe_toUnitDisc_poincarePolarPoint (ρ φ : ℝ) :
    (TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ φ) : ℂ) =
      (Real.tanh (ρ / 2) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
  congrArg Subtype.val (TauCeti.PoincareDisc.toUnitDisc_toPoincare _)

/-- Euclidean norm of `poincarePolarPoint ρ φ` in the unit disk is $|\tanh(\rho / 2)|$. -/
theorem norm_toUnitDisc_poincarePolarPoint (ρ φ : ℝ) :
    ‖(TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ φ) : ℂ)‖ = |Real.tanh (ρ / 2)| := by
  rw [coe_toUnitDisc_poincarePolarPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The distance in `TauCeti.PoincareDisc` from the origin `Complex.UnitDisc.toPoincare 0` to
`poincarePolarPoint ρ φ` equals $|\rho| / 2$ (so the curvature-$-1$ distance $2 d$ equals
$|\rho|$). -/
theorem dist_poincarePolarPoint_origin (ρ φ : ℝ) :
    dist (poincarePolarPoint ρ φ) (Complex.UnitDisc.toPoincare 0) = |ρ| / 2 := by
  rw [TauCeti.PoincareDisc.dist_toPoincare_zero_right, norm_toUnitDisc_poincarePolarPoint]
  rcases le_total 0 ρ with hρ | hρ
  · have ht : 0 ≤ Real.tanh (ρ / 2) := Real.tanh_nonneg (by linarith)
    rw [abs_of_nonneg ht, abs_of_nonneg hρ, Real.artanh_tanh]
  · have ht : Real.tanh (ρ / 2) ≤ 0 := by
      have hpos : 0 ≤ Real.tanh (-(ρ / 2)) := Real.tanh_nonneg (by linarith)
      rw [Real.tanh_neg] at hpos
      linarith
    rw [abs_of_nonpos ht, abs_of_nonpos hρ, ← Real.tanh_neg, Real.artanh_tanh]
    ring

/-- For $\rho \ge 0$, the curvature-$-1$ Lobachevsky distance $2 d$ from the origin to
`poincarePolarPoint ρ φ` equals $\rho$. -/
theorem two_mul_dist_poincarePolarPoint_origin_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    2 * dist (poincarePolarPoint ρ φ) (Complex.UnitDisc.toPoincare 0) = ρ := by
  rw [dist_poincarePolarPoint_origin, abs_of_nonneg hρ]
  ring

/-! ### Exact Hyperbolic Law of Cosines & Polar Formulas (2.1)–(2.5) -/

private lemma norm_one_sub_star_mul_polar (ρ₁ φ₁ ρ₂ φ₂ : ℝ) :
    ‖1 - (starRingEnd ℂ) (TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₂ φ₂) : ℂ) *
      (TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₁ φ₁) : ℂ)‖ ^ 2 =
      1 - 2 * Real.tanh (ρ₁ / 2) * Real.tanh (ρ₂ / 2) * Real.cos (φ₁ - φ₂) +
        Real.tanh (ρ₁ / 2) ^ 2 * Real.tanh (ρ₂ / 2) ^ 2 := by
  rw [coe_toUnitDisc_poincarePolarPoint, coe_toUnitDisc_poincarePolarPoint]
  set r₁ := Real.tanh (ρ₁ / 2)
  set r₂ := Real.tanh (ρ₂ / 2)
  have hstar :
      (starRingEnd ℂ) ((r₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)) =
        (r₂ : ℂ) * Complex.exp ((-φ₂ : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp
  rw [hstar]
  have hprod :
      ((r₂ : ℂ) * Complex.exp ((-φ₂ : ℂ) * Complex.I)) *
        ((r₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) =
      ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I) := by
    have hmul1 :
        ((r₂ : ℂ) * Complex.exp ((-φ₂ : ℂ) * Complex.I)) *
          ((r₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) =
        ((r₁ : ℂ) * (r₂ : ℂ)) *
          (Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((-φ₂ : ℂ) * Complex.I)) := by ring
    rw [hmul1, ← Complex.ofReal_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hprod, Complex.sq_norm, Complex.normSq_apply]
  have hre :
      (1 - ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)).re =
        1 - r₁ * r₂ * Real.cos (φ₁ - φ₂) := by
    rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    ring
  have him :
      (1 - ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I)).im =
        -(r₁ * r₂ * Real.sin (φ₁ - φ₂)) := by
    rw [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im]
    ring
  rw [hre, him]
  have hcs := Real.cos_sq_add_sin_sq (φ₁ - φ₂)
  calc
    (1 - r₁ * r₂ * Real.cos (φ₁ - φ₂)) * (1 - r₁ * r₂ * Real.cos (φ₁ - φ₂)) +
        -(r₁ * r₂ * Real.sin (φ₁ - φ₂)) * -(r₁ * r₂ * Real.sin (φ₁ - φ₂))
      = 1 - 2 * r₁ * r₂ * Real.cos (φ₁ - φ₂) +
          r₁ ^ 2 * r₂ ^ 2 * (Real.cos (φ₁ - φ₂) ^ 2 + Real.sin (φ₁ - φ₂) ^ 2) := by ring
    _ = 1 - 2 * r₁ * r₂ * Real.cos (φ₁ - φ₂) + r₁ ^ 2 * r₂ ^ 2 := by rw [hcs, mul_one]

private lemma one_sub_tanh_sq_half (ρ : ℝ) :
    1 - Real.tanh (ρ / 2) ^ 2 = (Real.cosh (ρ / 2) ^ 2)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (by positivity),
    Real.cosh_sq_sub_sinh_sq, inv_eq_one_div]

private lemma cosh_eq_two_mul_cosh_sq_half_sub_one (x : ℝ) :
    Real.cosh x = 2 * Real.cosh (x / 2) ^ 2 - 1 := by
  have h1 := Real.cosh_two_mul (x / 2)
  have h2 : 2 * (x / 2) = x := by ring
  rw [h2] at h1
  linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]

private lemma cosh_eq_cosh_sq_add_sinh_sq (x : ℝ) :
    Real.cosh x = Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2 := by
  have h1 := Real.cosh_two_mul (x / 2)
  have h2 : 2 * (x / 2) = x := by ring
  rw [h2] at h1
  exact h1

private lemma sinh_eq_two_mul_sinh_half_cosh_half (x : ℝ) :
    Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
  have h1 := Real.sinh_two_mul (x / 2)
  have h2 : 2 * (x / 2) = x := by ring
  rw [h2] at h1
  exact h1

/-- Exact hyperbolic law of cosines in polar coordinates on `TauCeti.PoincareDisc` (under the
curvature-$-1$ normalization $2 d(x_1, x_2)$):
$\cosh(2 d(x_1, x_2)) = \cosh \rho_1 \cosh \rho_2
  - \sinh \rho_1 \sinh \rho_2 \cos(\varphi_1 - \varphi_2)
  = (1 - \varepsilon^2 / 2)\cosh(\rho_1 - \rho_2) + (\varepsilon^2 / 2)\cosh(\rho_1 + \rho_2)$
where $\varepsilon^2 = 1 - \cos(\varphi_1 - \varphi_2)$. -/
theorem cosh_two_mul_dist_poincarePolarPoint (ρ₁ φ₁ ρ₂ φ₂ : ℝ) :
    Real.cosh (2 * dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)) =
      (1 - (1 - Real.cos (φ₁ - φ₂)) / 2) * Real.cosh (ρ₁ - ρ₂) +
        ((1 - Real.cos (φ₁ - φ₂)) / 2) * Real.cosh (ρ₁ + ρ₂) := by
  have hz₁ : ‖(TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₁ φ₁) : ℂ)‖ < 1 := by
    rw [norm_toUnitDisc_poincarePolarPoint]; exact abs_tanh_lt_one _
  have hz₂ : ‖(TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₂ φ₂) : ℂ)‖ < 1 := by
    rw [norm_toUnitDisc_poincarePolarPoint]; exact abs_tanh_lt_one _
  rw [TauCeti.PoincareDisc.dist_eq,
    cosh_eq_two_mul_cosh_sq_half_sub_one (2 * TauCeti.hyperbolicDist _ _)]
  have htwo :
      2 * TauCeti.hyperbolicDist
        (TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₁ φ₁) : ℂ)
        (TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₂ φ₂) : ℂ) / 2 =
      TauCeti.hyperbolicDist
        (TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₁ φ₁) : ℂ)
        (TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₂ φ₂) : ℂ) := by ring
  rw [htwo, TauCeti.cosh_hyperbolicDist hz₁ hz₂]
  have hpos1 : 0 < 1 - ‖(TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₁ φ₁) : ℂ)‖ ^ 2 := by
    nlinarith [norm_nonneg (TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₁ φ₁) : ℂ)]
  have hpos2 : 0 < 1 - ‖(TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₂ φ₂) : ℂ)‖ ^ 2 := by
    nlinarith [norm_nonneg (TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₂ φ₂) : ℂ)]
  have hc1 : Real.cosh (ρ₁ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hc2 : Real.cosh (ρ₂ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hsq1 : Real.sinh (ρ₁ / 2) ^ 2 = Real.cosh (ρ₁ / 2) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (ρ₁ / 2)]
  have hsq2 : Real.sinh (ρ₂ / 2) ^ 2 = Real.cosh (ρ₂ / 2) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (ρ₂ / 2)]
  rw [div_pow, Real.sq_sqrt (mul_pos hpos1 hpos2).le, norm_one_sub_star_mul_polar,
    norm_toUnitDisc_poincarePolarPoint, norm_toUnitDisc_poincarePolarPoint,
    sq_abs, sq_abs, one_sub_tanh_sq_half, one_sub_tanh_sq_half,
    Real.cosh_sub, Real.cosh_add,
    cosh_eq_cosh_sq_add_sinh_sq ρ₁, cosh_eq_cosh_sq_add_sinh_sq ρ₂,
    sinh_eq_two_mul_sinh_half_cosh_half ρ₁, sinh_eq_two_mul_sinh_half_cosh_half ρ₂,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc1, hc2]
  linear_combination
    -2 * (Real.cosh (ρ₂ / 2) ^ 2 - Real.sinh (ρ₂ / 2) ^ 2) * hsq1 - 2 * hsq2

/-- The polar cross-ratio parameter
$A_{\mathrm{polar}}^2 = 1 - \frac{8}{(2 - \varepsilon^2)(t + 1/t)^2 + \varepsilon^2(s + 1/s)^2}$
from equations (2.4)–(2.5), where $s = e^{(\rho_1 + \rho_2)/2}$, $t = e^{(\rho_1 - \rho_2)/2}$,
and $\varepsilon^2 = 1 - \cos(\varphi_1 - \varphi_2)$. -/
noncomputable def polarCrossRatioSq (ρ₁ φ₁ ρ₂ φ₂ : ℝ) : ℝ :=
  let s := Real.exp ((ρ₁ + ρ₂) / 2)
  let t := Real.exp ((ρ₁ - ρ₂) / 2)
  let epsSq := 1 - Real.cos (φ₁ - φ₂)
  1 - 8 / ((2 - epsSq) * (t + t⁻¹) ^ 2 + epsSq * (s + s⁻¹) ^ 2)

/-- Exact identification of the polar expression (2.4): `polarCrossRatioSq ρ₁ φ₁ ρ₂ φ₂` equals
$\tanh^2 d(x_1, x_2) = A^2$, matching equation (2.1) with $d = \frac{1}{2}\log\frac{1+A}{1-A}$. -/
theorem polarCrossRatioSq_eq_tanh_sq_dist (ρ₁ φ₁ ρ₂ φ₂ : ℝ) :
    polarCrossRatioSq ρ₁ φ₁ ρ₂ φ₂ =
      Real.tanh (dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)) ^ 2 := by
  set d := dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)
  set s := Real.exp ((ρ₁ + ρ₂) / 2)
  set t := Real.exp ((ρ₁ - ρ₂) / 2)
  set epsSq := 1 - Real.cos (φ₁ - φ₂)
  have ht_sq : (t + t⁻¹) ^ 2 = 2 * Real.cosh (ρ₁ - ρ₂) + 2 := by
    have ht_inv : t⁻¹ = Real.exp (-((ρ₁ - ρ₂) / 2)) := (Real.exp_neg _).symm
    have h1 : t ^ 2 = Real.exp (ρ₁ - ρ₂) := by
      dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : (t⁻¹) ^ 2 = Real.exp (-(ρ₁ - ρ₂)) := by
      rw [ht_inv, ← Real.exp_nat_mul]; congr 1; ring
    have h3 : t * t⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
    rw [Real.cosh_eq]
    calc
      (t + t⁻¹) ^ 2 = t ^ 2 + 2 * (t * t⁻¹) + (t⁻¹) ^ 2 := by ring
      _ = Real.exp (ρ₁ - ρ₂) + 2 + Real.exp (-(ρ₁ - ρ₂)) := by rw [h1, h2, h3]; ring
      _ = 2 * ((Real.exp (ρ₁ - ρ₂) + Real.exp (-(ρ₁ - ρ₂))) / 2) + 2 := by ring
  have hs_sq : (s + s⁻¹) ^ 2 = 2 * Real.cosh (ρ₁ + ρ₂) + 2 := by
    have hs_inv : s⁻¹ = Real.exp (-((ρ₁ + ρ₂) / 2)) := (Real.exp_neg _).symm
    have h1 : s ^ 2 = Real.exp (ρ₁ + ρ₂) := by
      dsimp [s]; rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : (s⁻¹) ^ 2 = Real.exp (-(ρ₁ + ρ₂)) := by
      rw [hs_inv, ← Real.exp_nat_mul]; congr 1; ring
    have h3 : s * s⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
    rw [Real.cosh_eq]
    calc
      (s + s⁻¹) ^ 2 = s ^ 2 + 2 * (s * s⁻¹) + (s⁻¹) ^ 2 := by ring
      _ = Real.exp (ρ₁ + ρ₂) + 2 + Real.exp (-(ρ₁ + ρ₂)) := by rw [h1, h2, h3]; ring
      _ = 2 * ((Real.exp (ρ₁ + ρ₂) + Real.exp (-(ρ₁ + ρ₂))) / 2) + 2 := by ring
  have hcosh : Real.cosh (2 * d) = (1 - epsSq / 2) * Real.cosh (ρ₁ - ρ₂) +
      (epsSq / 2) * Real.cosh (ρ₁ + ρ₂) :=
    cosh_two_mul_dist_poincarePolarPoint ρ₁ φ₁ ρ₂ φ₂
  have hdenom :
      (2 - epsSq) * (t + t⁻¹) ^ 2 + epsSq * (s + s⁻¹) ^ 2 = 4 * (Real.cosh (2 * d) + 1) := by
    rw [ht_sq, hs_sq, hcosh]; ring
  have hcd_pos : 0 < Real.cosh (2 * d) + 1 := by linarith [Real.cosh_pos (2 * d)]
  have hhalf : Real.cosh (2 * d) = 2 * Real.cosh d ^ 2 - 1 := by
    have h1 := cosh_eq_two_mul_cosh_sq_half_sub_one (2 * d)
    have h2 : 2 * d / 2 = d := by ring
    rwa [h2] at h1
  have hsq_half : Real.sinh d ^ 2 = Real.cosh d ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq d]
  have hc2 : Real.cosh d ≠ 0 := (Real.cosh_pos _).ne'
  dsimp [polarCrossRatioSq]
  rw [hdenom, Real.tanh_eq_sinh_div_cosh, div_pow, hsq_half, hhalf]
  field_simp [hc2, hcd_pos.ne']
  ring

/-- Exact distance formula in terms of $C = \cosh d(x_1, x_2)$:
$d(x_1, x_2) = \log(C + \sqrt{C^2 - 1}) = \mathrm{arcosh}(C)$. -/
theorem dist_poincarePolarPoint_eq_log_cosh (ρ₁ φ₁ ρ₂ φ₂ : ℝ) :
    dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂) =
      Real.log (Real.cosh (dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)) +
        Real.sqrt
          (Real.cosh (dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)) ^ 2 - 1)) := by
  set d := dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)
  have hd : 0 ≤ d := dist_nonneg
  have hsq : Real.cosh d ^ 2 - 1 = Real.sinh d ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq d]
  rw [hsq, Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hd), Real.cosh_add_sinh, Real.log_exp]

/-! ### Asymptotic Bounds & Rescaled Limit (2.6)–(2.12) -/

/-- Two-sided quantitative bound relating
`2 * dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)` to
$\log(e^{|\rho_1 - \rho_2|} + (1 - \cos(\varphi_1 - \varphi_2)) e^{\rho_1 + \rho_2})$ for
$\rho_1, \rho_2 \ge 0$ (equation (2.10)). -/
theorem abs_two_mul_dist_poincarePolarPoint_sub_log_le
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (φ₁ φ₂ : ℝ) :
    |2 * dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂) -
      Real.log (Real.exp |ρ₁ - ρ₂| + (1 - Real.cos (φ₁ - φ₂)) * Real.exp (ρ₁ + ρ₂))| ≤
      Real.log 8 := by
  set d := 2 * dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)
  set C := Real.cosh d
  set E := Real.exp |ρ₁ - ρ₂| + (1 - Real.cos (φ₁ - φ₂)) * Real.exp (ρ₁ + ρ₂)
  have hE_pos : 0 < E := by
    have h1 : 0 < Real.exp |ρ₁ - ρ₂| := Real.exp_pos _
    have h2 : 0 ≤ (1 - Real.cos (φ₁ - φ₂)) * Real.exp (ρ₁ + ρ₂) :=
      mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.exp_pos _).le
    linarith
  have hC_ge_one : 1 ≤ C := Real.one_le_cosh d
  have hd_eq : d = Real.log (C + Real.sqrt (C ^ 2 - 1)) := by
    have hd0 : 0 ≤ d := mul_nonneg zero_le_two dist_nonneg
    have hsq : Real.cosh d ^ 2 - 1 = Real.sinh d ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq d]
    rw [hsq, Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hd0), Real.cosh_add_sinh, Real.log_exp]
  have hC_formula : C = (1 - (1 - Real.cos (φ₁ - φ₂)) / 2) * Real.cosh (ρ₁ - ρ₂) +
      ((1 - Real.cos (φ₁ - φ₂)) / 2) * Real.cosh (ρ₁ + ρ₂) :=
    cosh_two_mul_dist_poincarePolarPoint ρ₁ φ₁ ρ₂ φ₂
  have heps0 : 0 ≤ 1 - Real.cos (φ₁ - φ₂) := sub_nonneg.mpr (Real.cos_le_one _)
  have heps2 : 1 - Real.cos (φ₁ - φ₂) ≤ 2 := by linarith [Real.neg_one_le_cos (φ₁ - φ₂)]
  have hcosh_ub (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (neg_le_abs u), Real.exp_le_exp.mpr (le_abs_self u)]
  have hcosh_lb (u : ℝ) : Real.exp |u| / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu]; linarith [Real.exp_pos u]
  have habs_le_add : |ρ₁ - ρ₂| ≤ ρ₁ + ρ₂ := by
    rw [abs_le]; constructor <;> linarith
  have hneg_add_le : -(ρ₁ + ρ₂) ≤ |ρ₁ - ρ₂| := by
    linarith [abs_nonneg (ρ₁ - ρ₂)]
  have hcosh_add_le : Real.cosh (ρ₁ + ρ₂) ≤ Real.exp (ρ₁ + ρ₂) + Real.exp |ρ₁ - ρ₂| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-(ρ₁ + ρ₂)) ≤ Real.exp |ρ₁ - ρ₂| := Real.exp_le_exp.mpr hneg_add_le
    have hpos_sum : 0 < Real.exp (ρ₁ + ρ₂) + Real.exp (-(ρ₁ + ρ₂)) := by positivity
    linarith
  have hC_upper : C + Real.sqrt (C ^ 2 - 1) ≤ 8 * E := by
    have hsqrt_le : Real.sqrt (C ^ 2 - 1) ≤ C :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hterm1 : (1 - (1 - Real.cos (φ₁ - φ₂)) / 2) * Real.cosh (ρ₁ - ρ₂) ≤
        1 * Real.exp |ρ₁ - ρ₂| :=
      mul_le_mul (by linarith) (hcosh_ub _) (Real.cosh_pos _).le zero_le_one
    have hterm2 : ((1 - Real.cos (φ₁ - φ₂)) / 2) * Real.cosh (ρ₁ + ρ₂) ≤
        ((1 - Real.cos (φ₁ - φ₂)) / 2) * (Real.exp (ρ₁ + ρ₂) + Real.exp |ρ₁ - ρ₂|) :=
      mul_le_mul_of_nonneg_left hcosh_add_le (by positivity)
    have hterm2' : ((1 - Real.cos (φ₁ - φ₂)) / 2) * Real.exp |ρ₁ - ρ₂| ≤
        1 * Real.exp |ρ₁ - ρ₂| :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hC_le : C ≤ 2 * E := by
      rw [hC_formula]
      dsimp [E]
      linarith [mul_nonneg heps0 (Real.exp_pos (ρ₁ + ρ₂)).le]
    linarith
  have hC_lower : E ≤ 8 * (C + Real.sqrt (C ^ 2 - 1)) := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (C ^ 2 - 1) := Real.sqrt_nonneg _
    have h1 : Real.exp |ρ₁ - ρ₂| / 2 ≤ Real.cosh (ρ₁ - ρ₂) := hcosh_lb _
    have h2 : Real.exp (ρ₁ + ρ₂) / 2 ≤ Real.cosh (ρ₁ + ρ₂) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(ρ₁ + ρ₂))]
    have hE_le_8C : E ≤ 8 * C := by
      rw [hC_formula]
      dsimp [E]
      rcases le_total (1 - Real.cos (φ₁ - φ₂)) 1 with heps1 | heps1
      · have hpart1 : (1 - (1 - Real.cos (φ₁ - φ₂)) / 2) * (Real.exp |ρ₁ - ρ₂| / 2) ≤
            (1 - (1 - Real.cos (φ₁ - φ₂)) / 2) * Real.cosh (ρ₁ - ρ₂) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have hpart2 : ((1 - Real.cos (φ₁ - φ₂)) / 2) * (Real.exp (ρ₁ + ρ₂) / 2) ≤
            ((1 - Real.cos (φ₁ - φ₂)) / 2) * Real.cosh (ρ₁ + ρ₂) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have hpos_exp : 0 ≤ Real.exp |ρ₁ - ρ₂| := (Real.exp_pos _).le
        have hpos_exp2 : 0 ≤ Real.exp (ρ₁ + ρ₂) := (Real.exp_pos _).le
        nlinarith
      · have hexp_mono : Real.exp |ρ₁ - ρ₂| ≤ Real.exp (ρ₁ + ρ₂) := Real.exp_le_exp.mpr habs_le_add
        have hnonneg1 : 0 ≤ (1 - (1 - Real.cos (φ₁ - φ₂)) / 2) * Real.cosh (ρ₁ - ρ₂) :=
          mul_nonneg (by linarith) (Real.cosh_pos _).le
        have hpart2 : (1 / 2) * (Real.exp (ρ₁ + ρ₂) / 2) ≤
            ((1 - Real.cos (φ₁ - φ₂)) / 2) * Real.cosh (ρ₁ + ρ₂) :=
          mul_le_mul (by linarith) h2 (by positivity) (by positivity)
        have hpos_exp2 : 0 ≤ Real.exp (ρ₁ + ρ₂) := (Real.exp_pos _).le
        nlinarith
    linarith
  have hCS_pos : 0 < C + Real.sqrt (C ^ 2 - 1) := by linarith [Real.sqrt_nonneg (C ^ 2 - 1)]
  rw [hd_eq, abs_le]
  constructor
  · have hlog1 : Real.log E ≤ Real.log (8 * (C + Real.sqrt (C ^ 2 - 1))) :=
      Real.log_le_log hE_pos hC_lower
    rw [Real.log_mul (by norm_num) hCS_pos.ne'] at hlog1
    linarith
  · have hlog2 : Real.log (C + Real.sqrt (C ^ 2 - 1)) ≤ Real.log (8 * E) :=
      Real.log_le_log hCS_pos hC_upper
    rw [Real.log_mul (by norm_num) hE_pos.ne'] at hlog2
    linarith

private lemma one_sub_cos_ge_quarter_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 / 4 ≤ 1 - Real.cos x := by
  have hsin : (3 : ℝ) / 8 * x ≤ Real.sin (x / 2) := by
    rcases eq_or_lt_of_le hx0 with rfl | hxp
    · simp
    · have hgt : x / 2 - (x / 2) ^ 3 / 6 < Real.sin (x / 2) :=
        Real.sin_gt_sub_cube (by linarith)
      nlinarith [sq_nonneg x]
  have h1c : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at this
    linarith
  rw [h1c]
  nlinarith

/-- Quantitative $O(1/N)$ bound for equation (2.12): when $\rho_i = N R_i$ ($R_1, R_2 \ge 0$,
$N > 0$) and $\varphi_1 - \varphi_2 = e^{-N\Phi}$ with $\Phi > 0$, the rescaled curvature-$-1$
distance $N^{-1} (2 d(x_1, x_2))$ lies within $O(1/N)$ of
$\max(|R_1 - R_2|, R_1 + R_2 - 2\Phi)$. -/
theorem rescaled_two_mul_dist_poincarePolarPoint_uniform_bound
    {R₁ R₂ Φ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hΦ : 0 < Φ) {N : ℝ} (hN : 0 < N) :
    |N⁻¹ * (2 * dist (poincarePolarPoint (N * R₁) (Real.exp (-N * Φ)))
        (poincarePolarPoint (N * R₂) 0)) -
      max |R₁ - R₂| (R₁ + R₂ - 2 * Φ)| ≤
      N⁻¹ * (Real.log 8 + Real.log 2 + 2) := by
  set φ := Real.exp (-N * Φ)
  set d := 2 * dist (poincarePolarPoint (N * R₁) φ) (poincarePolarPoint (N * R₂) 0)
  set M := max |R₁ - R₂| (R₁ + R₂ - 2 * Φ)
  set E := Real.exp |N * R₁ - N * R₂| + (1 - Real.cos (φ - 0)) * Real.exp (N * R₁ + N * R₂)
  have h1 : |d - Real.log E| ≤ Real.log 8 :=
    abs_two_mul_dist_poincarePolarPoint_sub_log_le
      (mul_nonneg hN.le hR₁) (mul_nonneg hN.le hR₂) φ 0
  have hφ_pos : 0 < φ := Real.exp_pos _
  have hφ_lt_one : φ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hcos_ub : 1 - Real.cos φ ≤ φ ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := φ)
    linarith
  have hφ_sq : φ ^ 2 = Real.exp (-2 * N * Φ) := by
    dsimp [φ]; rw [sq, ← Real.exp_add]; congr 1; ring
  have habs_N : |N * R₁ - N * R₂| = N * |R₁ - R₂| := by
    rw [← mul_sub, abs_mul, abs_of_pos hN]
  have hterm2_ub : (1 - Real.cos (φ - 0)) * Real.exp (N * R₁ + N * R₂) ≤
      Real.exp (N * (R₁ + R₂ - 2 * Φ)) := by
    rw [sub_zero]
    calc
      (1 - Real.cos φ) * Real.exp (N * R₁ + N * R₂)
        ≤ (φ ^ 2 / 2) * Real.exp (N * R₁ + N * R₂) :=
          mul_le_mul_of_nonneg_right hcos_ub (Real.exp_pos _).le
      _ ≤ φ ^ 2 * Real.exp (N * R₁ + N * R₂) := by
          have : 0 ≤ φ ^ 2 := sq_nonneg _
          nlinarith [Real.exp_pos (N * R₁ + N * R₂)]
      _ = Real.exp (-2 * N * Φ + (N * R₁ + N * R₂)) := by rw [hφ_sq, ← Real.exp_add]
      _ = Real.exp (N * (R₁ + R₂ - 2 * Φ)) := by congr 1; ring
  have hE_ub : Real.log E ≤ N * M + Real.log 2 := by
    have hE_le : E ≤ 2 * Real.exp (N * M) := by
      dsimp [E]
      have ha : Real.exp |N * R₁ - N * R₂| ≤ Real.exp (N * M) := by
        rw [habs_N]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hN.le)
      have hb : (1 - Real.cos (φ - 0)) * Real.exp (N * R₁ + N * R₂) ≤ Real.exp (N * M) :=
        hterm2_ub.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hN.le))
      linarith
    have hE_pos : 0 < E := by
      have : 0 ≤ (1 - Real.cos (φ - 0)) * Real.exp (N * R₁ + N * R₂) :=
        mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.exp_pos _).le
      linarith [Real.exp_pos |N * R₁ - N * R₂|]
    have hlog := Real.log_le_log hE_pos hE_le
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hE_lb : N * M - 2 ≤ Real.log E := by
    rcases le_total (R₁ + R₂ - 2 * Φ) |R₁ - R₂| with hcase | hcase
    · have hM_eq : M = |R₁ - R₂| := max_eq_left hcase
      have hE_ge : Real.exp (N * M) ≤ E := by
        dsimp [E]
        have : 0 ≤ (1 - Real.cos (φ - 0)) * Real.exp (N * R₁ + N * R₂) :=
          mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.exp_pos _).le
        rw [hM_eq, ← habs_N]
        linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hE_ge
      rw [Real.log_exp] at hlog
      linarith
    · have hM_eq : M = R₁ + R₂ - 2 * Φ := max_eq_right hcase
      have hcos_ge : φ ^ 2 / 4 ≤ 1 - Real.cos φ :=
        one_sub_cos_ge_quarter_sq hφ_pos.le hφ_lt_one.le
      have hE_ge : Real.exp (N * M - 2) ≤ E := by
        dsimp [E]
        rw [sub_zero]
        have h1_le : (1 : ℝ) / 4 * Real.exp (N * M) ≤
            (1 - Real.cos φ) * Real.exp (N * R₁ + N * R₂) := by
          have heq : φ ^ 2 * Real.exp (N * R₁ + N * R₂) = Real.exp (N * M) := by
            rw [hφ_sq, ← Real.exp_add, hM_eq]; congr 1; ring
          calc
            (1 : ℝ) / 4 * Real.exp (N * M) = (φ ^ 2 / 4) * Real.exp (N * R₁ + N * R₂) := by
              rw [← heq]; ring
            _ ≤ (1 - Real.cos φ) * Real.exp (N * R₁ + N * R₂) :=
              mul_le_mul_of_nonneg_right hcos_ge (Real.exp_pos _).le
        have h2_le : Real.exp (N * M - 2) ≤ (1 : ℝ) / 4 * Real.exp (N * M) := by
          have h4 : (1 : ℝ) / 4 = Real.exp (-Real.log 4) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
          rw [h4, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith
        linarith [Real.exp_pos |N * R₁ - N * R₂|]
      have hlog := Real.log_le_log (Real.exp_pos _) hE_ge
      rw [Real.log_exp] at hlog
      exact hlog
  have hlogE_abs : |Real.log E - N * M| ≤ Real.log 2 + 2 := by
    rw [abs_le]; constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hd_abs : |d - N * M| ≤ Real.log 8 + Real.log 2 + 2 := by
    have htri := abs_sub_le d (Real.log E) (N * M)
    rw [abs_le] at h1 hlogE_abs ⊢
    constructor <;> linarith
  have hmul :
      N⁻¹ * (2 * dist (poincarePolarPoint (N * R₁) φ) (poincarePolarPoint (N * R₂) 0)) - M =
      N⁻¹ * (d - N * M) := by
    dsimp [d]
    rw [mul_sub, ← mul_assoc N⁻¹ N M, inv_mul_cancel₀ hN.ne', one_mul]
  rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  exact mul_le_mul_of_nonneg_left hd_abs (inv_nonneg.mpr hN.le)

/-- Asymptotic convergence (equation (2.12)): for $R_1, R_2 \ge 0$ and $\Phi > 0$,
$\lim_{N \to \infty} N^{-1} (2 d((\rho_1, \varphi_1), (\rho_2, \varphi_2))) =
\max(|R_1 - R_2|, R_1 + R_2 - 2\Phi)$
where $\rho_i = N R_i$ and $\varphi_1 - \varphi_2 = e^{-N\Phi}$. -/
theorem rescaled_two_mul_dist_poincarePolarPoint_asymptotic
    {R₁ R₂ Φ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hΦ : 0 < Φ) :
    Filter.Tendsto
      (fun N : ℝ ↦ N⁻¹ * (2 * dist (poincarePolarPoint (N * R₁) (Real.exp (-N * Φ)))
        (poincarePolarPoint (N * R₂) 0)))
      Filter.atTop
      (𝓝 (max |R₁ - R₂| (R₁ + R₂ - 2 * Φ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := Real.log 8 + Real.log 2 + 2
  have hC_pos : 0 < C := by
    have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  refine ⟨max 1 (C / ε + 1), fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN)
  have hN_gt : C / ε < N := lt_of_lt_of_le (by linarith [le_max_right (1 : ℝ) (C / ε + 1)]) hN
  rw [Real.dist_eq]
  refine (rescaled_two_mul_dist_poincarePolarPoint_uniform_bound hR₁ hR₂ hΦ hN_pos).trans_lt ?_
  rw [inv_mul_lt_iff₀ hN_pos]
  exact (div_lt_iff₀ hε).mp hN_gt

/-- Counterexample illustrating the factor-of-two curvature normalization discrepancy between
equation (2.1) ($d = \frac{1}{2}\log\frac{1+A}{1-A}$, curvature $-4$) and the radial distance
identification (`main.tex:309`) at $(\rho, \varphi) = (1, 0)$: $d(0, (1, 0)) = 1/2 \ne 1$, while
$2 d(0, (1, 0)) = 1$. -/
theorem poincare_dist_factor_two_counterexample :
    dist (poincarePolarPoint 1 0) (Complex.UnitDisc.toPoincare 0) ≠ 1 ∧
      2 * dist (poincarePolarPoint 1 0) (Complex.UnitDisc.toPoincare 0) = 1 := by
  have h1 := two_mul_dist_poincarePolarPoint_origin_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 0
  exact ⟨by linarith, h1⟩

/-- Counterexample at $N = 1, R_1 = 2, R_2 = 1$ showing that $(t + 1/t)^2$ with
$t = e^{N(R_1 - R_2)/2}$ equals $e^{N(R_1 - R_2)} + 2 + e^{-N(R_1 - R_2)}$, differing from the
sign typo $e^{N(R_1 - R_2)} + 2 + e^{N(R_1 - R_2)}$ printed in equation (2.7) (`main.tex:334`). -/
theorem eq_2_7_exponent_sign_counterexample :
    (Real.exp ((1 : ℝ) * (2 - 1) / 2) + (Real.exp ((1 : ℝ) * (2 - 1) / 2))⁻¹) ^ 2 ≠
      Real.exp ((1 : ℝ) * (2 - 1)) + 2 + Real.exp ((1 : ℝ) * (2 - 1)) := by
  have hexp_half : Real.exp ((1 : ℝ) * (2 - 1) / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hinv_half : (Real.exp ((1 : ℝ) * (2 - 1) / 2))⁻¹ ^ 2 = Real.exp (-1) := by
    rw [inv_pow, hexp_half, Real.exp_neg]
  have hmul : Real.exp ((1 : ℝ) * (2 - 1) / 2) * (Real.exp ((1 : ℝ) * (2 - 1) / 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.exp_ne_zero _)
  have hsq :
      (Real.exp ((1 : ℝ) * (2 - 1) / 2) + (Real.exp ((1 : ℝ) * (2 - 1) / 2))⁻¹) ^ 2 =
      Real.exp 1 + 2 + Real.exp (-1) := by
    calc
      (Real.exp ((1 : ℝ) * (2 - 1) / 2) + (Real.exp ((1 : ℝ) * (2 - 1) / 2))⁻¹) ^ 2 =
          Real.exp ((1 : ℝ) * (2 - 1) / 2) ^ 2 +
            2 * (Real.exp ((1 : ℝ) * (2 - 1) / 2) * (Real.exp ((1 : ℝ) * (2 - 1) / 2))⁻¹) +
            (Real.exp ((1 : ℝ) * (2 - 1) / 2))⁻¹ ^ 2 := by ring
      _ = Real.exp 1 + 2 + Real.exp (-1) := by rw [hexp_half, hmul, hinv_half]; ring
  have hne : Real.exp (-1 : ℝ) ≠ Real.exp 1 := by
    intro h
    have := Real.exp_injective h
    linarith
  have hone : (1 : ℝ) * (2 - 1) = 1 := by ring
  rw [hsq, hone]
  intro heq
  apply hne
  linarith

end Papers.arxiv_2604_13089
