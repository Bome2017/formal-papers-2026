module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runkai Feng, Jie Shen, Haijun Yu, "Fast
   Jacobi Spectral Methods and Closure Approximations for the Homogeneous FENE Model of Complex
   Fluids", arXiv:2602.07752, https://arxiv.org/abs/2602.07752. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2602_07752.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Spherical Harmonics and Fast Jacobi Galerkin Discretization

Formalizes the spherical coordinate frame and radial mapping $r^2 = (1 + p)/2$ (Section 2), the
orthonormal real spherical harmonics and head-tail symmetry reduction to even degrees $l$
(Section 4.1), and the JG1 ($C^1$) and JGinf ($C^\infty$) Jacobi radial bases together with their
exact radial matrix bandedness (bandwidths 7, 5, 5, 5) and angular block-decoupling of the
Galerkin mass, stiffness, and potential operators (Sections 4.2–4.3) of Feng, Shen, and Yu
(`arXiv:2602.07752`), using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07752

open MeasureTheory Polynomial Set
open scoped InnerProductSpace Polynomial Real

/-! ### Spherical Coordinate Frame and Radial Coordinate Mapping -/

/-- Radial unit vector $\hat{\bm{r}}(\theta, \varphi) = (\sin\theta\cos\varphi,
\sin\theta\sin\varphi, \cos\theta)^\top$ in spherical coordinates. -/
def rHat (θ φ : ℝ) : ConfigSpace :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Defining formula for `rHat`. -/
theorem rHat_def (θ φ : ℝ) :
    rHat θ φ = WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by
  rfl

/-- Polar unit vector $\hat{\bm{\theta}}(\theta, \varphi) = (\cos\theta\cos\varphi,
\cos\theta\sin\varphi, -\sin\theta)^\top$ in spherical coordinates. -/
def thetaHat (θ φ : ℝ) : ConfigSpace :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- Defining formula for `thetaHat`. -/
theorem thetaHat_def (θ φ : ℝ) :
    thetaHat θ φ =
      WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] := by
  rfl

/-- Azimuthal unit vector $\hat{\bm{\varphi}}(\varphi) = (-\sin\varphi, \cos\varphi, 0)^\top$
in spherical coordinates. -/
def phiHat (φ : ℝ) : ConfigSpace :=
  WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0]

/-- Defining formula for `phiHat`. -/
theorem phiHat_def (φ : ℝ) :
    phiHat φ = WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0] := by
  rfl

private lemma inner_fin3 (u v : ConfigSpace) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three]; ring

/-- Unit norm of the radial frame vector: $|\hat{\bm{r}}(\theta, \varphi)| = 1$. -/
theorem norm_rHat (θ φ : ℝ) : ‖rHat θ φ‖ = 1 := by
  have hsq : ‖rHat θ φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin3]
    simp only [rHat_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (rHat θ φ)]

/-- Unit norm of the polar frame vector: $|\hat{\bm{\theta}}(\theta, \varphi)| = 1$. -/
theorem norm_thetaHat (θ φ : ℝ) : ‖thetaHat θ φ‖ = 1 := by
  have hsq : ‖thetaHat θ φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin3]
    simp only [thetaHat_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (thetaHat θ φ)]

/-- Unit norm of the azimuthal frame vector: $|\hat{\bm{\varphi}}(\varphi)| = 1$. -/
theorem norm_phiHat (φ : ℝ) : ‖phiHat φ‖ = 1 := by
  have hsq : ‖phiHat φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin3]
    simp only [phiHat_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  nlinarith [norm_nonneg (phiHat φ)]

/-- Orthogonality $\langle \hat{\bm{r}}(\theta, \varphi), \hat{\bm{\theta}}(\theta, \varphi)
\rangle = 0$. -/
theorem inner_rHat_thetaHat (θ φ : ℝ) : ⟪rHat θ φ, thetaHat θ φ⟫_ℝ = 0 := by
  rw [inner_fin3]
  simp only [rHat_def, thetaHat_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination Real.sin θ * Real.cos θ * Real.sin_sq_add_cos_sq φ

/-- Orthogonality $\langle \hat{\bm{r}}(\theta, \varphi), \hat{\bm{\varphi}}(\varphi)
\rangle = 0$. -/
theorem inner_rHat_phiHat (θ φ : ℝ) : ⟪rHat θ φ, phiHat φ⟫_ℝ = 0 := by
  rw [inner_fin3]
  simp only [rHat_def, phiHat_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Orthogonality $\langle \hat{\bm{\theta}}(\theta, \varphi), \hat{\bm{\varphi}}(\varphi)
\rangle = 0$. -/
theorem inner_thetaHat_phiHat (θ φ : ℝ) : ⟪thetaHat θ φ, phiHat φ⟫_ℝ = 0 := by
  rw [inner_fin3]
  simp only [thetaHat_def, phiHat_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Generalized Jacobi-weighted radial inner product
$\int_{-1}^1 f(p) g(p) (1 - p)^\alpha (1 + p)^\beta\,\mathrm{d}p$. -/
def radialInner (α β : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ p in (-1 : ℝ)..1, f p * g p * (1 - p) ^ α * (1 + p) ^ β

/-- Defining formula for `radialInner`. -/
theorem radialInner_def (α β : ℝ) (f g : ℝ → ℝ) :
    radialInner α β f g = ∫ p in (-1 : ℝ)..1, f p * g p * (1 - p) ^ α * (1 + p) ^ β := by
  rfl

/-- Generalized mapped spherical inner product
$(h, g)_{\alpha,\beta} = \int_{-1}^1 \int_0^\pi \int_0^{2\pi}
h(p,\theta,\varphi) g(p,\theta,\varphi) (1 - p)^\alpha (1 + p)^\beta \sin\theta
\,\mathrm{d}\varphi\,\mathrm{d}\theta\,\mathrm{d}p$. -/
def mappedInner (α β : ℝ) (h g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in (-1 : ℝ)..1,
    (∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), h p θ φ * g p θ φ) * Real.sin θ) *
      (1 - p) ^ α * (1 + p) ^ β

/-- Defining formula for `mappedInner`. -/
theorem mappedInner_def (α β : ℝ) (h g : ℝ → ℝ → ℝ → ℝ) :
    mappedInner α β h g =
      ∫ p in (-1 : ℝ)..1,
        (∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), h p θ φ * g p θ φ) * Real.sin θ) *
          (1 - p) ^ α * (1 + p) ^ β := by
  rfl

/-- Chain rule for the radial coordinate map $p(r) = 2 r^2 - 1$: $g_r = 4 r g_p$. -/
theorem hasDerivAt_radial_map {g : ℝ → ℝ} {g' r : ℝ} (hg : HasDerivAt g g' (2 * r ^ 2 - 1)) :
    HasDerivAt (fun x ↦ g (2 * x ^ 2 - 1)) (4 * r * g') r := by
  have hp : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 - 1) (4 * r) r :=
    (((hasDerivAt_pow 2 r).const_mul (2 : ℝ)).sub_const (1 : ℝ)).congr_deriv (by ring)
  exact (hg.comp r hp).congr_deriv (by ring)

/-- Radial substitution $r^2 = (1 + p)/2$ ($p = 2r^2 - 1$) transforming the spherical radial
integral $\int_0^1 F(2r^2 - 1)(1 - r^2)^s r^2\,\mathrm{d}r$ to the mapped Jacobi weight
$2^{-(s + 5/2)} \int_{-1}^1 F(p)(1 - p)^s (1 + p)^{1/2}\,\mathrm{d}p$. -/
theorem integral_radial_substitution (s : ℝ) (F : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..1, F (2 * r ^ 2 - 1) * (1 - r ^ 2) ^ s * r ^ 2 =
      (2 : ℝ) ^ (-(s + 5 / 2 : ℝ)) *
        ∫ p in (-1 : ℝ)..1, F p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  let φ : ℝ → ℝ := fun r ↦ 2 * r ^ 2 - 1
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext p; simp only [mem_image, mem_Ioo, φ]; constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩; constructor <;> nlinarith
    · rintro ⟨hp0, hp1⟩
      refine ⟨Real.sqrt ((1 + p) / 2), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' (by norm_num)]; linarith
      · rw [Real.sq_sqrt (by linarith)]; ring
  have hinj : InjOn φ (Ioo (0 : ℝ) 1) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    dsimp [φ] at h; nlinarith [hr₁.1, hr₂.1]
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (4 * r) (Ioo (0 : ℝ) 1) r := fun r _ ↦
    ((((hasDerivAt_pow 2 r).const_mul (2 : ℝ)).sub_const (1 : ℝ)).congr_deriv (by ring)
      ).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hrp1 : (1 - φ r) ^ s = (2 : ℝ) ^ s * (1 - r ^ 2) ^ s := by
    rw [show 1 - φ r = 2 * (1 - r ^ 2) by dsimp [φ]; ring, Real.mul_rpow (by norm_num) h1r.le]
  have hrp2 : (1 + φ r) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * r := by
    rw [show 1 + φ r = 2 * r ^ 2 by dsimp [φ]; ring, Real.mul_rpow (by norm_num) (sq_nonneg r),
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le]; norm_num
  have h2pow : (2 : ℝ) ^ (-(s + 5 / 2 : ℝ)) * (4 * (2 : ℝ) ^ s * (2 : ℝ) ^ (1 / 2 : ℝ)) = 1 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -(s + 5 / 2 : ℝ) + (2 + s + 1 / 2) = 0 by ring, Real.rpow_zero]
  simp only [smul_eq_mul, abs_of_pos (by linarith [hr.1] : 0 < 4 * r), hrp1, hrp2]
  linear_combination -(F (2 * r ^ 2 - 1) * (1 - r ^ 2) ^ s * r ^ 2) * h2pow

/-! ### Real Spherical Harmonics and Head-Tail Symmetry -/

/-- Normalized azimuthal Fourier basis $e_m^v(\varphi)$ on $[0, 2\pi)$ for $v \in \{0, 1\}$ and
$m \ge v$. -/
def azimuthalBasis (m : ℕ) (v : Fin 2) (φ : ℝ) : ℝ :=
  if v = 0 then
    if m = 0 then 1 / Real.sqrt (2 * π)
    else (1 / Real.sqrt π) * Real.cos ((m : ℝ) * φ)
  else
    if m = 0 then 0
    else (1 / Real.sqrt π) * Real.sin ((m : ℝ) * φ)

/-- Defining formula for `azimuthalBasis`. -/
theorem azimuthalBasis_def (m : ℕ) (v : Fin 2) (φ : ℝ) :
    azimuthalBasis m v φ =
      if v = 0 then
        if m = 0 then 1 / Real.sqrt (2 * π)
        else (1 / Real.sqrt π) * Real.cos ((m : ℝ) * φ)
      else
        if m = 0 then 0
        else (1 / Real.sqrt π) * Real.sin ((m : ℝ) * φ) := by
  rfl

private lemma integral_cos_two_pi (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * φ) = if k = 0 then 2 * π else 0 := by
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := π)
    (fun u ↦ Real.cos ((k : ℝ) * u)) (by norm_num : (2 : ℝ) ≠ 0)
  rw [show (fun φ : ℝ ↦ Real.cos ((k : ℝ) * (2 * φ))) =
      fun φ ↦ Real.cos (((2 * k : ℤ) : ℝ) * φ) by ext φ; push_cast; ring_nf,
    mul_zero, smul_eq_mul, TauCeti.integral_cos_int_mul (2 * k)] at h
  simp only [show (2 * k = (0 : ℤ)) ↔ k = 0 by omega] at h
  split_ifs at h ⊢ <;> linarith

private lemma integral_sin_two_pi (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * φ) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * π) Real.sin
      (Int.cast_ne_zero.mpr hk)
    rw [mul_zero, integral_sin, Real.cos_zero,
      show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring,
      Real.cos_int_mul_pi, show (-1 : ℝ) ^ (2 * k) = 1 by rw [zpow_mul]; norm_num,
      sub_self, smul_zero] at h
    exact h

private lemma integral_cos_mul_sin_two_pi (m₁ m₂ : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos ((m₁ : ℝ) * φ) * Real.sin ((m₂ : ℝ) * φ) = 0 := by
  rw [show (fun φ : ℝ ↦ Real.cos ((m₁ : ℝ) * φ) * Real.sin ((m₂ : ℝ) * φ)) =
      fun φ ↦ Real.sin (((m₁ + m₂ : ℤ) : ℝ) * φ) / 2 -
        Real.sin (((m₁ - m₂ : ℤ) : ℝ) * φ) / 2 by
        ext φ; push_cast; rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_sin_two_pi, integral_sin_two_pi]; ring

private lemma integral_cos_mul_cos_two_pi (m₁ m₂ : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos ((m₁ : ℝ) * φ) * Real.cos ((m₂ : ℝ) * φ) =
      (if m₁ = m₂ then π else 0) + (if m₁ = -m₂ then π else 0) := by
  rw [show (fun φ : ℝ ↦ Real.cos ((m₁ : ℝ) * φ) * Real.cos ((m₂ : ℝ) * φ)) =
      fun φ ↦ Real.cos (((m₁ - m₂ : ℤ) : ℝ) * φ) / 2 +
        Real.cos (((m₁ + m₂ : ℤ) : ℝ) * φ) / 2 by
        ext φ; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_two_pi, integral_cos_two_pi]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]; split_ifs <;> ring

private lemma integral_sin_mul_sin_two_pi (m₁ m₂ : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.sin ((m₁ : ℝ) * φ) * Real.sin ((m₂ : ℝ) * φ) =
      (if m₁ = m₂ then π else 0) - (if m₁ = -m₂ then π else 0) := by
  rw [show (fun φ : ℝ ↦ Real.sin ((m₁ : ℝ) * φ) * Real.sin ((m₂ : ℝ) * φ)) =
      fun φ ↦ Real.cos (((m₁ - m₂ : ℤ) : ℝ) * φ) / 2 -
        Real.cos (((m₁ + m₂ : ℤ) : ℝ) * φ) / 2 by
        ext φ; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_two_pi, integral_cos_two_pi]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]; split_ifs <;> ring

private lemma azimuthalBasis_zero_eq (m : ℕ) (φ : ℝ) :
    azimuthalBasis m 0 φ =
      (if m = 0 then 1 / Real.sqrt (2 * π) else 1 / Real.sqrt π) * Real.cos ((m : ℝ) * φ) := by
  rw [azimuthalBasis_def]; simp only [↓reduceIte]; split_ifs with hm <;> simp [hm]

private lemma azimuthalBasis_one_eq {m : ℕ} (hm : m ≠ 0) (φ : ℝ) :
    azimuthalBasis m 1 φ = (1 / Real.sqrt π) * Real.sin ((m : ℝ) * φ) := by
  rw [azimuthalBasis_def]; simp [hm]

/-- $L^2([0, 2\pi))$ orthonormality of the azimuthal basis $e_m^v(\varphi)$ for valid indices
$m \ge v$ and $m' \ge v'$. -/
theorem azimuthalBasis_orthonormal {m m' : ℕ} {v v' : Fin 2} (hv : v.val ≤ m) (hv' : v'.val ≤ m') :
    ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ =
      if (v, m) = (v', m') then 1 else 0 := by
  have hpi : 0 < π := Real.pi_pos
  match v, v' with
  | 0, 0 =>
    simp_rw [azimuthalBasis_zero_eq]
    rw [show (fun φ ↦ (if m = 0 then 1 / √(2 * π) else 1 / √π) * Real.cos (↑m * φ) *
          ((if m' = 0 then 1 / √(2 * π) else 1 / √π) * Real.cos (↑m' * φ))) =
        fun φ ↦ ((if m = 0 then 1 / √(2 * π) else 1 / √π) *
            (if m' = 0 then 1 / √(2 * π) else 1 / √π)) *
          (Real.cos (((m : ℤ) : ℝ) * φ) * Real.cos (((m' : ℤ) : ℝ) * φ)) by
          ext φ; push_cast; ring,
      intervalIntegral.integral_const_mul, integral_cos_mul_cos_two_pi]
    simp only [Prod.mk.injEq, true_and, Int.ofNat_inj]
    have hsq1 : √π * √π = π := Real.mul_self_sqrt hpi.le
    have hsq2 : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
    by_cases hm : m = 0 <;> by_cases hm' : m' = 0
    · subst hm; subst hm'; simp only [↓reduceIte, Int.ofNat_zero, neg_zero]
      field_simp [Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2 * π)]; linarith
    · subst hm; simp [hm', Ne.symm hm']
    · subst hm'; simp [hm]
    · have hneg : (m : ℤ) ≠ -(m' : ℤ) := by omega
      simp only [hm, hm', ↓reduceIte, hneg, add_zero]
      split_ifs with heq
      · field_simp [Real.sqrt_ne_zero'.mpr hpi]; linarith
      · ring
  | 0, 1 =>
    have hm' : m' ≠ 0 := by simp only [Fin.val_one] at hv'; omega
    simp_rw [azimuthalBasis_zero_eq, azimuthalBasis_one_eq hm']
    rw [show (fun φ ↦ (if m = 0 then 1 / √(2 * π) else 1 / √π) * Real.cos (↑m * φ) *
          (1 / √π * Real.sin (↑m' * φ))) =
        fun φ ↦ ((if m = 0 then 1 / √(2 * π) else 1 / √π) * (1 / √π)) *
          (Real.cos (((m : ℤ) : ℝ) * φ) * Real.sin (((m' : ℤ) : ℝ) * φ)) by
          ext φ; push_cast; ring,
      intervalIntegral.integral_const_mul, integral_cos_mul_sin_two_pi, mul_zero]
    simp
  | 1, 0 =>
    have hm : m ≠ 0 := by simp only [Fin.val_one] at hv; omega
    simp_rw [azimuthalBasis_one_eq hm, azimuthalBasis_zero_eq]
    rw [show (fun φ ↦ 1 / √π * Real.sin (↑m * φ) *
          ((if m' = 0 then 1 / √(2 * π) else 1 / √π) * Real.cos (↑m' * φ))) =
        fun φ ↦ (1 / √π * (if m' = 0 then 1 / √(2 * π) else 1 / √π)) *
          (Real.cos (((m' : ℤ) : ℝ) * φ) * Real.sin (((m : ℤ) : ℝ) * φ)) by
          ext φ; push_cast; ring,
      intervalIntegral.integral_const_mul, integral_cos_mul_sin_two_pi, mul_zero]
    simp
  | 1, 1 =>
    have hm : m ≠ 0 := by simp only [Fin.val_one] at hv; omega
    have hm' : m' ≠ 0 := by simp only [Fin.val_one] at hv'; omega
    simp_rw [azimuthalBasis_one_eq hm, azimuthalBasis_one_eq hm']
    rw [show (fun φ ↦ 1 / √π * Real.sin (↑m * φ) * (1 / √π * Real.sin (↑m' * φ))) =
        fun φ ↦ (1 / √π * (1 / √π)) *
          (Real.sin (((m : ℤ) : ℝ) * φ) * Real.sin (((m' : ℤ) : ℝ) * φ)) by
          ext φ; push_cast; ring,
      intervalIntegral.integral_const_mul, integral_sin_mul_sin_two_pi]
    have hneg : (m : ℤ) ≠ -(m' : ℤ) := by omega
    have hsq1 : √π * √π = π := Real.mul_self_sqrt hpi.le
    simp only [hneg, ↓reduceIte, sub_zero, Prod.mk.injEq, true_and, Int.ofNat_inj]
    split_ifs with heq
    · field_simp [Real.sqrt_ne_zero'.mpr hpi]; linarith
    · ring

/-- Parity shift of the azimuthal basis under $\varphi \mapsto \pi + \varphi$. -/
theorem azimuthalBasis_shift_pi (m : ℕ) (v : Fin 2) (φ : ℝ) :
    azimuthalBasis m v (π + φ) = (-1 : ℝ) ^ m * azimuthalBasis m v φ := by
  simp only [azimuthalBasis_def]
  split_ifs with hv hm hm
  · simp [hm]
  · rw [show (m : ℝ) * (π + φ) = (m : ℝ) * φ + (m : ℝ) * π by ring, Real.cos_add_nat_mul_pi]; ring
  · simp
  · rw [show (m : ℝ) * (π + φ) = (m : ℝ) * φ + (m : ℝ) * π by ring, Real.sin_add_nat_mul_pi]; ring

/-- Polar normalization constant $C_l^m = \sqrt{\frac{(2l+1)(l-m)!}{2(l+m)!}}$. -/
def sphNormCoeff (l m : ℕ) : ℝ :=
  Real.sqrt (((2 * (l : ℝ) + 1) * ((l - m).factorial : ℝ)) / (2 * ((l + m).factorial : ℝ)))

/-- Defining formula for `sphNormCoeff`. -/
theorem sphNormCoeff_def (l m : ℕ) :
    sphNormCoeff l m =
      Real.sqrt (((2 * (l : ℝ) + 1) * ((l - m).factorial : ℝ)) /
        (2 * ((l + m).factorial : ℝ))) := by
  rfl

/-- Normalized associated Legendre function $C_l^m P_l^m(x)$. -/
def normAssocLegendre (l m : ℕ) (x : ℝ) : ℝ :=
  sphNormCoeff l m * Real.assocLegendre l (m : ℤ) x

/-- Defining formula for `normAssocLegendre`. -/
theorem normAssocLegendre_def (l m : ℕ) (x : ℝ) :
    normAssocLegendre l m x = sphNormCoeff l m * Real.assocLegendre l (m : ℤ) x := by
  rfl

/-- Real spherical harmonics $Y_{lm}^v(\theta, \varphi) = C_l^m P_l^m(\cos\theta) e_m^v(\varphi)$
for $v \in \{0, 1\}$, $v \le m \le l$. -/
def realSphericalHarmonic (l m : ℕ) (v : Fin 2) (θ φ : ℝ) : ℝ :=
  normAssocLegendre l m (Real.cos θ) * azimuthalBasis m v φ

/-- Defining formula for `realSphericalHarmonic`. -/
theorem realSphericalHarmonic_def (l m : ℕ) (v : Fin 2) (θ φ : ℝ) :
    realSphericalHarmonic l m v θ φ =
      normAssocLegendre l m (Real.cos θ) * azimuthalBasis m v φ := by
  rfl

/-- Standard $L^2(\mathbb{S}^2)$ inner product
$(f, g)_{\sin\theta} = \int_0^\pi \int_0^{2\pi} f(\theta, \varphi) g(\theta, \varphi)
\sin\theta\,\mathrm{d}\varphi\,\mathrm{d}\theta$. -/
def sphereInner (f g : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), f θ φ * g θ φ) * Real.sin θ

/-- Defining formula for `sphereInner`. -/
theorem sphereInner_def (f g : ℝ → ℝ → ℝ) :
    sphereInner f g =
      ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), f θ φ * g θ φ) * Real.sin θ := by
  rfl

private lemma continuous_assocLegendre_nat (l m : ℕ) :
    Continuous fun x : ℝ ↦ Real.assocLegendre l (m : ℤ) x := by
  rw [show (fun x : ℝ ↦ Real.assocLegendre l (m : ℤ) x) =
      fun x ↦ (-1 : ℝ) ^ m * (1 - x ^ 2) ^ ((m : ℝ) / 2) *
        ((Polynomial.derivative^[m]) (Polynomial.legendre l)).eval x by
      ext x; exact Real.assocLegendre_natCast l m x]
  exact (continuous_const.mul (Continuous.rpow_const (continuous_const.sub (continuous_id.pow 2))
    fun _ ↦ Or.inr (by positivity))).mul
      ((Polynomial.derivative^[m]) (Polynomial.legendre l)).continuous

private lemma integral_cos_mul_sin_eq_Icc {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ θ in (0 : ℝ)..π, f (Real.cos θ) * Real.sin θ = ∫ x in (-1 : ℝ)..1, f x := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := π)
    (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := f)
    (fun θ _ ↦ Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn hf
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hsub
  have hneg : ∫ θ in (0 : ℝ)..π, (f ∘ Real.cos) θ * -Real.sin θ =
      -(∫ θ in (0 : ℝ)..π, f (Real.cos θ) * Real.sin θ) := by
    rw [show (fun θ ↦ (f ∘ Real.cos) θ * -Real.sin θ) = fun θ ↦ -(f (Real.cos θ) * Real.sin θ) by
      ext θ; simp, intervalIntegral.integral_neg]
  linarith

/-- $L^2(\mathbb{S}^2)$ orthonormality of the real spherical harmonics $Y_{lm}^v$ for valid
indices $v \le m \le l$ and $v' \le m' \le l'$. -/
theorem sphereInner_realSphericalHarmonic {l l' m m' : ℕ} {v v' : Fin 2}
    (hv : v.val ≤ m) (hm : m ≤ l) (hv' : v'.val ≤ m') (hm' : m' ≤ l') :
    sphereInner (realSphericalHarmonic l m v) (realSphericalHarmonic l' m' v') =
      if (v, l, m) = (v', l', m') then 1 else 0 := by
  rw [sphereInner_def]
  have hsep :
      (∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π),
          realSphericalHarmonic l m v θ φ * realSphericalHarmonic l' m' v' θ φ) * Real.sin θ) =
      (∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ) *
        (∫ θ in (0 : ℝ)..π,
          normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) *
            Real.sin θ) := by
    simp_rw [show ∀ θ, (∫ φ in (0 : ℝ)..(2 * π),
          realSphericalHarmonic l m v θ φ * realSphericalHarmonic l' m' v' θ φ) * Real.sin θ =
        (∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ) *
          (normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) *
            Real.sin θ) by
        intro θ
        rw [show (fun φ ↦ realSphericalHarmonic l m v θ φ * realSphericalHarmonic l' m' v' θ φ) =
            fun φ ↦ (normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ)) *
              (azimuthalBasis m v φ * azimuthalBasis m' v' φ) by
              ext φ; simp only [realSphericalHarmonic_def]; ring,
          intervalIntegral.integral_const_mul]; ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hsep, azimuthalBasis_orthonormal hv hv']
  by_cases hvm : (v, m) = (v', m')
  · rcases Prod.mk.inj hvm with ⟨rfl, rfl⟩
    simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and, and_true]
    rw [show (fun θ ↦ normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m (Real.cos θ) *
          Real.sin θ) =
        fun θ ↦ (sphNormCoeff l m * sphNormCoeff l' m) *
          (Real.assocLegendre l (m : ℤ) (Real.cos θ) *
            Real.assocLegendre l' (m : ℤ) (Real.cos θ) * Real.sin θ) by
          ext θ; simp only [normAssocLegendre_def]; ring,
      intervalIntegral.integral_const_mul,
      integral_cos_mul_sin_eq_Icc
        (f := fun x ↦ Real.assocLegendre l (m : ℤ) x * Real.assocLegendre l' (m : ℤ) x)
        ((continuous_assocLegendre_nat l m).mul (continuous_assocLegendre_nat l' m))]
    by_cases hl : l = l'
    · subst hl; simp only [↓reduceIte]
      rw [SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_self (by simp [hm]),
        show sphNormCoeff l m * sphNormCoeff l m = (sphNormCoeff l m) ^ 2 by ring,
        sphNormCoeff_def, Real.sq_sqrt (by positivity),
        show ((l : ℤ) + (m : ℤ)).toNat = l + m by omega,
        show ((l : ℤ) - (m : ℤ)).toNat = l - m by omega]
      have h2l1 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
      have hf1 : ((l - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((l + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h2l1, hf1, hf2]
    · simp only [hl, ↓reduceIte]
      rw [SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne (m : ℤ) hl,
        mul_zero]
  · have hne : (v, l, m) ≠ (v', l', m') := fun h ↦ hvm (by
      rcases Prod.mk.inj h with ⟨rfl, hlm⟩; rcases Prod.mk.inj hlm with ⟨_, rfl⟩; rfl)
    simp [hvm, hne]

/-- Antipodal parity of real spherical harmonics:
$Y_{lm}^v(\pi - \theta, \pi + \varphi) = (-1)^l Y_{lm}^v(\theta, \varphi)$. -/
theorem realSphericalHarmonic_parity (l m : ℕ) (v : Fin 2) (θ φ : ℝ) :
    realSphericalHarmonic l m v (π - θ) (π + φ) =
      (-1 : ℝ) ^ l * realSphericalHarmonic l m v θ φ := by
  rw [realSphericalHarmonic_def, realSphericalHarmonic_def, normAssocLegendre_def,
    normAssocLegendre_def, Real.cos_pi_sub, Real.assocLegendre_neg, azimuthalBasis_shift_pi]
  have hpow : (-1 : ℝ) ^ (l + (m : ℤ).natAbs) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ l := by
    simp only [Int.natAbs_natCast, pow_add]
    rw [mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, mul_one]
  linear_combination
    (sphNormCoeff l m * Real.assocLegendre l (m : ℤ) (Real.cos θ) * azimuthalBasis m v φ) * hpow

/-- Truncated real spherical harmonic expansion up to degree $L$:
$\sum_{l=0}^L \sum_{v \in \{0,1\}} \sum_{m=v}^l c_{lm}^v Y_{lm}^v(\theta, \varphi)$. -/
def sphExpansion (L : ℕ) (c : ℕ → ℕ → Fin 2 → ℝ) (θ φ : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (L + 1), ∑ v : Fin 2, ∑ m ∈ Finset.Icc v.val l,
    c l m v * realSphericalHarmonic l m v θ φ

/-- Defining formula for `sphExpansion`. -/
theorem sphExpansion_def (L : ℕ) (c : ℕ → ℕ → Fin 2 → ℝ) (θ φ : ℝ) :
    sphExpansion L c θ φ =
      ∑ l ∈ Finset.range (L + 1), ∑ v : Fin 2, ∑ m ∈ Finset.Icc v.val l,
        c l m v * realSphericalHarmonic l m v θ φ := by
  rfl

private lemma continuous_realSphericalHarmonic (l m : ℕ) (v : Fin 2) :
    Continuous fun p : ℝ × ℝ ↦ realSphericalHarmonic l m v p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ ↦ normAssocLegendre l m (Real.cos p.1) := by
    unfold normAssocLegendre
    exact continuous_const.mul
      ((continuous_assocLegendre_nat l m).comp (Real.continuous_cos.comp continuous_fst))
  have h2 : Continuous fun p : ℝ × ℝ ↦ azimuthalBasis m v p.2 := by
    have ha : Continuous (azimuthalBasis m v) := by unfold azimuthalBasis; split_ifs <;> fun_prop
    exact ha.comp continuous_snd
  exact h1.mul h2

private lemma sphereInner_finset_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous fun p : ℝ × ℝ ↦ f i p.1 p.2)
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) :
    sphereInner (fun θ φ ↦ ∑ i ∈ s, f i θ φ) g = ∑ i ∈ s, sphereInner (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphereInner_def]
  | insert a s ha ih =>
    have hfa : Continuous fun p : ℝ × ℝ ↦ f a p.1 p.2 := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous fun p : ℝ × ℝ ↦ ∑ i ∈ s, f i p.1 p.2 :=
      continuous_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : sphereInner (fun θ φ ↦ f a θ φ + ∑ i ∈ s, f i θ φ) g =
        sphereInner (f a) g + sphereInner (fun θ φ ↦ ∑ i ∈ s, f i θ φ) g := by
      simp only [sphereInner_def]
      have h1 (θ : ℝ) :
          (∫ φ in (0 : ℝ)..(2 * π), (f a θ φ + ∑ i ∈ s, f i θ φ) * g θ φ) * Real.sin θ =
          (∫ φ in (0 : ℝ)..(2 * π), f a θ φ * g θ φ) * Real.sin θ +
            (∫ φ in (0 : ℝ)..(2 * π), (∑ i ∈ s, f i θ φ) * g θ φ) * Real.sin θ := by
        simp_rw [add_mul]
        have hfa' : Continuous fun φ ↦ f a θ φ * g θ φ :=
          (hfa.comp (continuous_const.prodMk continuous_id)).mul
            (hg.comp (continuous_const.prodMk continuous_id))
        have hfs' : Continuous fun φ ↦ (∑ i ∈ s, f i θ φ) * g θ φ :=
          (hfs.comp (continuous_const.prodMk continuous_id)).mul
            (hg.comp (continuous_const.prodMk continuous_id))
        rw [intervalIntegral.integral_add
          (hfa'.intervalIntegrable _ _) (hfs'.intervalIntegrable _ _)]
        ring
      simp_rw [h1]
      exact intervalIntegral.integral_add
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hfa.mul hg) 0 (2 * π)).mul Real.continuous_sin |>.intervalIntegrable _ _)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hfs.mul hg) 0 (2 * π)).mul Real.continuous_sin |>.intervalIntegrable _ _)
    simp_rw [Finset.sum_insert ha]
    rw [hadd, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Head-tail symmetry characterization (Section 4.1): a truncated spherical harmonic expansion
satisfies $h(\theta, \varphi) = h(\pi - \theta, \pi + \varphi)$ for all $(\theta, \varphi)$
if and only if every odd-degree coefficient $c_{lm}^v$ vanishes. -/
theorem headTailSymmetry_iff_odd_zero (L : ℕ) (c : ℕ → ℕ → Fin 2 → ℝ) :
    (∀ θ φ, sphExpansion L c θ φ = sphExpansion L c (π - θ) (π + φ)) ↔
      ∀ l ≤ L, Odd l → ∀ (v : Fin 2) (m : ℕ), v.val ≤ m → m ≤ l → c l m v = 0 := by
  constructor
  · intro hsym l₀ hl₀ hodd v₀ m₀ hv₀ hm₀
    have hdiff : ∀ θ φ,
        ∑ l ∈ Finset.range (L + 1), ∑ v : Fin 2, ∑ m ∈ Finset.Icc v.val l,
          (c l m v * (1 - (-1 : ℝ) ^ l)) * realSphericalHarmonic l m v θ φ = 0 := by
      intro θ φ
      have h0 : sphExpansion L c θ φ - sphExpansion L c (π - θ) (π + φ) = 0 :=
        sub_eq_zero.mpr (hsym θ φ)
      rw [sphExpansion_def, sphExpansion_def] at h0
      rw [← h0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [realSphericalHarmonic_parity]; ring
    have h0 : sphereInner (fun θ φ ↦ ∑ l ∈ Finset.range (L + 1), ∑ v : Fin 2,
          ∑ m ∈ Finset.Icc v.val l,
            (c l m v * (1 - (-1 : ℝ) ^ l)) * realSphericalHarmonic l m v θ φ)
        (realSphericalHarmonic l₀ m₀ v₀) = 0 := by
      rw [sphereInner_def]; simp_rw [hdiff]; simp
    have hg := continuous_realSphericalHarmonic l₀ m₀ v₀
    rw [sphereInner_finset_sum_left _ _ _
        (fun l _ ↦ continuous_finsetSum _ fun v _ ↦ continuous_finsetSum _ fun m _ ↦
          continuous_const.mul (continuous_realSphericalHarmonic l m v)) hg] at h0
    have h1 : ∀ l ∈ Finset.range (L + 1),
        sphereInner (fun θ φ ↦ ∑ v : Fin 2, ∑ m ∈ Finset.Icc v.val l,
          (c l m v * (1 - (-1 : ℝ) ^ l)) * realSphericalHarmonic l m v θ φ)
          (realSphericalHarmonic l₀ m₀ v₀) =
        ∑ v : Fin 2, ∑ m ∈ Finset.Icc v.val l,
          (c l m v * (1 - (-1 : ℝ) ^ l)) *
            sphereInner (realSphericalHarmonic l m v) (realSphericalHarmonic l₀ m₀ v₀) := by
      intro l _
      rw [sphereInner_finset_sum_left _ _ _
        (fun v _ ↦ continuous_finsetSum _ fun m _ ↦
          continuous_const.mul (continuous_realSphericalHarmonic l m v)) hg]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [sphereInner_finset_sum_left _ _ _
        (fun m _ ↦ continuous_const.mul (continuous_realSphericalHarmonic l m v)) hg]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [sphereInner_def, mul_assoc, intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_eq_single l₀] at h0
    · rw [Finset.sum_eq_single v₀, Finset.sum_eq_single m₀] at h0
      · rw [sphereInner_realSphericalHarmonic hv₀ hm₀ hv₀ hm₀, hodd.neg_one_pow] at h0
        simp only [↓reduceIte, mul_one] at h0; linarith
      · intro m hm hne; rw [Finset.mem_Icc] at hm
        rw [sphereInner_realSphericalHarmonic hm.1 hm.2 hv₀ hm₀]; simp [hne]
      · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hv₀, hm₀⟩) h
      · intro v _ hne; refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        rw [sphereInner_realSphericalHarmonic hm.1 hm.2 hv₀ hm₀]; simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ v₀) h
    · intro l _ hne; refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [sphereInner_realSphericalHarmonic hm.1 hm.2 hv₀ hm₀]; simp [hne]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  · intro hodd θ φ
    simp only [sphExpansion_def]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun m hm ↦ ?_
    rw [realSphericalHarmonic_parity]
    rcases Nat.even_or_odd l with hev | hod
    · rw [hev.neg_one_pow]; ring
    · rw [Finset.mem_Icc] at hm
      rw [hodd l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hod v m hm.1 hm.2]; ring

/-! ### JG1 and JGinf Jacobi Radial Bases and Bandedness Theorems -/

/-- JG1 ($C^1$-continuous) radial basis polynomials $\phi_{ln}(p)$ (Section 4.2):
$J_n^{s-2, 1/2}(p)$ for $l = 0$ and $(1 + p) J_n^{s-2, 3/2}(p)$ for $l > 0$. -/
def jg1Poly (s : ℝ) (l n : ℕ) : ℝ[X] :=
  if l = 0 then Polynomial.jacobiPoly ℝ (s - 2) (1 / 2) n
  else (1 + Polynomial.X) * Polynomial.jacobiPoly ℝ (s - 2) (3 / 2) n

/-- Defining formula for `jg1Poly`. -/
theorem jg1Poly_def (s : ℝ) (l n : ℕ) :
    jg1Poly s l n =
      if l = 0 then Polynomial.jacobiPoly ℝ (s - 2) (1 / 2) n
      else (1 + Polynomial.X) * Polynomial.jacobiPoly ℝ (s - 2) (3 / 2) n := by
  rfl

/-- JGinf ($C^\infty$-continuous) radial basis polynomials $\psi_{ln}(p)$ (Section 4.3):
$J_n^{s-2, 1/2}(p)$ for $l = 0$ and $(1 + p)^l J_n^{s-2, 2l - 1/2}(p)$ for $l > 0$. -/
def jgInfPoly (s : ℝ) (l n : ℕ) : ℝ[X] :=
  if l = 0 then Polynomial.jacobiPoly ℝ (s - 2) (1 / 2) n
  else (1 + Polynomial.X) ^ l * Polynomial.jacobiPoly ℝ (s - 2) (2 * (l : ℝ) - 1 / 2) n

/-- Defining formula for `jgInfPoly`. -/
theorem jgInfPoly_def (s : ℝ) (l n : ℕ) :
    jgInfPoly s l n =
      if l = 0 then Polynomial.jacobiPoly ℝ (s - 2) (1 / 2) n
      else (1 + Polynomial.X) ^ l * Polynomial.jacobiPoly ℝ (s - 2) (2 * (l : ℝ) - 1 / 2) n := by
  rfl

/-- Radial mass matrix entry $(O_l)_n^{n'} = (\Phi_{ln}, \Phi_{ln'})_{s, 1/2}$. -/
def radialMass (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l n n' : ℕ) : ℝ :=
  radialInner s (1 / 2) (Φ l n).eval (Φ l n').eval

/-- Defining formula for `radialMass`. -/
theorem radialMass_def (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l n n' : ℕ) :
    radialMass s Φ l n n' = radialInner s (1 / 2) (Φ l n).eval (Φ l n').eval := by
  rfl

/-- Radial stiffness matrix entry $(P_l)_n^{n'} = ((1 + p)\Phi_{ln}', \Phi_{ln'}')_{s, 1/2}$. -/
def radialStiff (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l n n' : ℕ) : ℝ :=
  radialInner s (1 / 2) (fun p ↦ (1 + p) * (Φ l n).derivative.eval p) (Φ l n').derivative.eval

/-- Defining formula for `radialStiff`. -/
theorem radialStiff_def (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l n n' : ℕ) :
    radialStiff s Φ l n n' =
      radialInner s (1 / 2) (fun p ↦ (1 + p) * (Φ l n).derivative.eval p)
        (Φ l n').derivative.eval := by
  rfl

/-- Radial angular-stiffness matrix entry
$(Q_l)_n^{n'} = (\frac{1}{1+p}\Phi_{ln}, \Phi_{ln'})_{s, 1/2}$. -/
def radialAng (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l n n' : ℕ) : ℝ :=
  ∫ p in (-1 : ℝ)..1,
    ((Φ l n).eval p * (Φ l n').eval p / (1 + p)) * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ)

/-- Defining formula for `radialAng`. -/
theorem radialAng_def (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l n n' : ℕ) :
    radialAng s Φ l n n' =
      ∫ p in (-1 : ℝ)..1,
        ((Φ l n).eval p * (Φ l n').eval p / (1 + p)) * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) := by
  rfl

/-- Radial FENE potential matrix entry
$(R_l)_n^{n'} = (\frac{1+p}{1-p}\Phi_{ln}, \Phi_{ln'}')_{s, 1/2}$. -/
def radialPot (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l n n' : ℕ) : ℝ :=
  ∫ p in (-1 : ℝ)..1,
    ((1 + p) / (1 - p)) * (Φ l n).eval p * (Φ l n').derivative.eval p *
      (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ)

/-- Defining formula for `radialPot`. -/
theorem radialPot_def (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l n n' : ℕ) :
    radialPot s Φ l n n' =
      ∫ p in (-1 : ℝ)..1,
        ((1 + p) / (1 - p)) * (Φ l n).eval p * (Φ l n').derivative.eval p *
          (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) := by
  rfl

/-- Cross-mode convection radial matrix entry
$(S_{ll'})_n^{n'} = ((1 + p)\Phi_{ln}, \Phi_{l'n'}')_{s, 1/2}$. -/
def radialConvS (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l l' n n' : ℕ) : ℝ :=
  radialInner s (1 / 2) (fun p ↦ (1 + p) * (Φ l n).eval p) (Φ l' n').derivative.eval

/-- Defining formula for `radialConvS`. -/
theorem radialConvS_def (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l l' n n' : ℕ) :
    radialConvS s Φ l l' n n' =
      radialInner s (1 / 2) (fun p ↦ (1 + p) * (Φ l n).eval p) (Φ l' n').derivative.eval := by
  rfl

/-- Cross-mode overlap radial matrix entry
$(O_{ll'})_n^{n'} = (\Phi_{ln}, \Phi_{l'n'})_{s, 1/2}$. -/
def radialCrossO (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l l' n n' : ℕ) : ℝ :=
  radialInner s (1 / 2) (Φ l n).eval (Φ l' n').eval

/-- Defining formula for `radialCrossO`. -/
theorem radialCrossO_def (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (l l' n n' : ℕ) :
    radialCrossO s Φ l l' n n' = radialInner s (1 / 2) (Φ l n).eval (Φ l' n').eval := by
  rfl

private def ibpOp (α β : ℝ) (P : ℝ[X]) : ℝ[X] :=
  (C (-α) * (1 + X) + C β * (1 - X)) * P + (1 - X) * (1 + X) * P.derivative

private lemma integral_Ioo_congr_unit {f g : ℝ → ℝ} (h : ∀ p ∈ Ioo (-1 : ℝ) 1, f p = g p) :
    ∫ p in (-1 : ℝ)..1, f p = ∫ p in (-1 : ℝ)..1, g p := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma jacobi_weighted_ibp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (P Q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * P.eval x * Q.derivative.eval x =
      -∫ x in (-1 : ℝ)..1,
        (1 - x) ^ (α - 1) * (1 + x) ^ (β - 1) * (ibpOp α β P).eval x * Q.eval x := by
  let F : ℝ → ℝ := fun x ↦ (1 - x) ^ α * (1 + x) ^ β * P.eval x * Q.eval x
  let f1 : ℝ → ℝ := fun x ↦ (1 - x) ^ α * (1 + x) ^ β * P.eval x * Q.derivative.eval x
  let f2 : ℝ → ℝ := fun x ↦ (1 - x) ^ (α - 1) * (1 + x) ^ (β - 1) * (ibpOp α β P).eval x * Q.eval x
  have hcont : ContinuousOn F (Icc (-1) 1) :=
    ((((Continuous.rpow_const (continuous_const.sub continuous_id) fun _ ↦ Or.inr hα.le).mul
      (Continuous.rpow_const (continuous_const.add continuous_id) fun _ ↦ Or.inr hβ.le)).mul
      P.continuous).mul Q.continuous).continuousOn
  have hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (f1 x + f2 x) x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t ↦ (1 - t) ^ α) (-α * (1 - x) ^ (α - 1)) x :=
      ((Real.hasDerivAt_rpow_const (p := α) (Or.inl h1x.ne')).comp x
        ((hasDerivAt_id x).const_sub 1)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t ↦ (1 + t) ^ β) (β * (1 + x) ^ (β - 1)) x :=
      ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hx1.ne')).comp x
        ((hasDerivAt_id x).const_add 1)).congr_deriv (by ring)
    refine (((hd1.mul hd2).mul (P.hasDerivAt x)).mul (Q.hasDerivAt x)).congr_deriv ?_
    have hr1 : (1 - x) ^ α = (1 - x) * (1 - x) ^ (α - 1) := by
      rw [mul_comm, ← Real.rpow_add_one h1x.ne', sub_add_cancel]
    have hr2 : (1 + x) ^ β = (1 + x) * (1 + x) ^ (β - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hx1.ne', sub_add_cancel]
    dsimp only [f1, f2, ibpOp]
    simp only [Pi.mul_apply, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one]
    rw [hr1, hr2]; ring
  have hint1 : IntervalIntegrable f1 volume (-1) 1 := by
    simpa [f1, mul_assoc] using Polynomial.intervalIntegrable_jacobiWeight_mul
      (by linarith : -1 < α) (by linarith : -1 < β)
      (P.continuous.mul Q.derivative.continuous).continuousOn
  have hint2 : IntervalIntegrable f2 volume (-1) 1 := by
    simpa [f2, mul_assoc] using Polynomial.intervalIntegrable_jacobiWeight_mul
      (by linarith : -1 < α - 1) (by linarith : -1 < β - 1)
      ((ibpOp α β P).continuous.mul Q.continuous).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv
    (hint1.add hint2)
  have hF1 : F 1 = 0 := by simp [F, Real.zero_rpow hα.ne']
  have hFm1 : F (-1) = 0 := by simp [F, Real.zero_rpow hβ.ne']
  rw [hF1, hFm1, sub_zero, intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

private lemma deg_one_sub : (1 - X : ℝ[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
  le_trans (Polynomial.degree_sub_le _ _) (max_le (by simp) (by simp))

private lemma deg_one_add : (1 + X : ℝ[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
  le_trans (Polynomial.degree_add_le _ _) (max_le (by simp) (by simp))

private lemma deg_mul_le {P Q : ℝ[X]} {a b : ℕ}
    (hP : P.degree ≤ (a : WithBot ℕ)) (hQ : Q.degree ≤ (b : WithBot ℕ)) :
    (P * Q).degree ≤ ((a + b : ℕ) : WithBot ℕ) := by
  simpa [Nat.cast_add] using le_trans (Polynomial.degree_mul_le P Q) (add_le_add hP hQ)

private lemma deg_deriv_le {P : ℝ[X]} {n : ℕ} (hP : P.degree ≤ (n : WithBot ℕ)) :
    P.derivative.degree ≤ (n : WithBot ℕ) :=
  le_trans Polynomial.degree_le_natDegree
    (Nat.cast_le.mpr (le_trans (Polynomial.natDegree_derivative_le P)
      (le_trans (Nat.sub_le _ _) (Polynomial.natDegree_le_of_degree_le hP))))

private lemma deg_deriv_mul_le {P R : ℝ[X]} {a n : ℕ}
    (hR : R.degree ≤ (a : WithBot ℕ)) (hP : P.degree ≤ (n : WithBot ℕ)) :
    (R * P.derivative).degree ≤ ((a - 1 + n : ℕ) : WithBot ℕ) := by
  by_cases hn : P.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.derivative_C, mul_zero,
      Polynomial.degree_zero]; exact bot_le
  · have hle : P.natDegree ≤ n := Polynomial.natDegree_le_of_degree_le hP
    have hd : P.derivative.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) :=
      le_trans Polynomial.degree_le_natDegree
        (Nat.cast_le.mpr (le_trans (Polynomial.natDegree_derivative_le P) (by omega)))
    exact le_trans (deg_mul_le hR hd) (Nat.cast_le.mpr (by omega))

private lemma deg_ibpOp_le (α β : ℝ) {P : ℝ[X]} {n : ℕ} (hP : P.degree ≤ (n : WithBot ℕ)) :
    (ibpOp α β P).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
  refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
  · have hlin : (C (-α) * (1 + X) + C β * (1 - X) : ℝ[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
      le_trans (Polynomial.degree_add_le _ _)
        (max_le (by simpa using deg_mul_le (a := 0) Polynomial.degree_C_le deg_one_add)
          (by simpa using deg_mul_le (a := 0) Polynomial.degree_C_le deg_one_sub))
    simpa [add_comm] using deg_mul_le hlin hP
  · simpa [add_comm] using deg_deriv_mul_le (deg_mul_le deg_one_sub deg_one_add) hP

private lemma deriv_pow_one_add_mul (k : ℕ) (hk : 0 < k) (P : ℝ[X]) :
    ((1 + X) ^ k * P).derivative =
      (1 + X) ^ (k - 1) * (C (k : ℝ) * P + (1 + X) * P.derivative) := by
  have hk1 : k = (k - 1) + 1 := by omega
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_one, Polynomial.derivative_X, zero_add, mul_one]
  conv_rhs => rw [mul_add, ← mul_assoc, ← mul_assoc, ← pow_succ, ← hk1]
  ring

private lemma deg_deriv_factor_le (k : ℕ) {P : ℝ[X]} {n : ℕ} (hP : P.degree ≤ (n : WithBot ℕ)) :
    (C (k : ℝ) * P + (1 + X) * P.derivative).degree ≤ (n : WithBot ℕ) :=
  le_trans (Polynomial.degree_add_le _ _)
    (max_le (by simpa only [zero_add] using deg_mul_le (a := 0) Polynomial.degree_C_le hP)
      (by simpa only [Nat.sub_self, zero_add] using deg_deriv_mul_le deg_one_add hP))

private def jacobiBeta (k : ℕ) : ℝ := if k = 0 then 1 / 2 else 2 * (k : ℝ) - 1 / 2

private lemma jacobiBeta_gt_neg_one (k : ℕ) : -1 < jacobiBeta k := by
  unfold jacobiBeta; split_ifs with hk
  · norm_num
  · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
    linarith

private def radialBasisPoly (s : ℝ) (k n : ℕ) : ℝ[X] :=
  (1 + X) ^ k * Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n

private lemma jg1Poly_eq_basis (s : ℝ) (l n : ℕ) :
    jg1Poly s l n = radialBasisPoly s (if l = 0 then 0 else 1) n := by
  by_cases hl : l = 0 <;> simp [jg1Poly, radialBasisPoly, jacobiBeta, hl]; norm_num

private lemma jgInfPoly_eq_basis (s : ℝ) (l n : ℕ) :
    jgInfPoly s l n = radialBasisPoly s l n := by
  by_cases hl : l = 0 <;> simp [jgInfPoly, radialBasisPoly, jacobiBeta, hl]

private lemma radialMass_basis_eq_zero {s : ℝ} (hs : 1 < s) (k n n' : ℕ)
    (h : 3 < Nat.dist n n') :
    radialInner s (1 / 2) (radialBasisPoly s k n).eval (radialBasisPoly s k n').eval = 0 := by
  wlog hlt : n' < n generalizing n n'
  · rw [radialInner_def, show (fun p ↦ (radialBasisPoly s k n).eval p *
          (radialBasisPoly s k n').eval p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ)) =
        fun p ↦ (radialBasisPoly s k n').eval p * (radialBasisPoly s k n).eval p *
          (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) by ext p; ring, ← radialInner_def]
    exact this n' n (by rw [Nat.dist_comm]; exact h) (by rw [Nat.dist] at h; omega)
  have hgap : n' + 3 < n := by rw [Nat.dist] at h; omega
  rw [radialInner_def]
  let Q : ℝ[X] := (1 - X) ^ 2 * (1 + X) ^ (if k = 0 then 0 else 1) *
    Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n'
  have heq : ∫ p in (-1 : ℝ)..1,
      (radialBasisPoly s k n).eval p * (radialBasisPoly s k n').eval p *
        (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) =
      ∫ p in (-1 : ℝ)..1,
        (1 - p) ^ (s - 2) * (1 + p) ^ (jacobiBeta k) * Q.eval p *
          (Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n).eval p := by
    refine integral_Ioo_congr_unit fun p hp ↦ ?_
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hp1 : 0 < 1 + p := by linarith [hp.1]
    have hr1 : (1 - p) ^ (s - 2) * (1 - p) ^ 2 = (1 - p) ^ s := by
      rw [← Real.rpow_natCast (1 - p) 2, ← Real.rpow_add h1p]; ring_nf
    have hr2 : (1 + p) ^ (jacobiBeta k) * (1 + p) ^ (if k = 0 then 0 else 1) =
        (1 + p) ^ k * (1 + p) ^ k * (1 + p) ^ (1 / 2 : ℝ) := by
      by_cases hk : k = 0
      · subst hk; simp [jacobiBeta]
      · simp only [hk, ↓reduceIte, jacobiBeta, pow_one]
        rw [← Real.rpow_add_one hp1.ne', ← Real.rpow_natCast (1 + p) k, ← Real.rpow_add hp1,
          ← Real.rpow_add hp1]; congr 1; ring
    simp only [radialBasisPoly, Q, eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
    rw [← hr1]
    linear_combination
      -(Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n).eval p *
        (Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n').eval p *
        (1 - p) ^ (s - 2) * (1 - p) ^ 2 * hr2
  rw [heq]
  refine Polynomial.integral_jacobiWeight_mul_poly_eq_zero (by linarith) (jacobiBeta_gt_neg_one k) n
    ?_
  have h1 : ((1 - X : ℝ[X]) ^ 2).degree ≤ ((2 : ℕ) : WithBot ℕ) := by
    rw [sq]; exact deg_mul_le deg_one_sub deg_one_sub
  have h2 : ((1 + X : ℝ[X]) ^ (if k = 0 then 0 else 1)).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
    split_ifs <;> [simp; simpa using deg_one_add]
  exact lt_of_le_of_lt (deg_mul_le (deg_mul_le h1 h2) (Polynomial.degree_jacobiPoly_le ℝ _ _ _))
    (Nat.cast_lt.mpr (by omega))

private lemma radialStiff_basis_eq_zero {s : ℝ} (hs : 1 < s) (k n n' : ℕ)
    (h : 2 < Nat.dist n n') :
    radialInner s (1 / 2)
      (fun p ↦ (1 + p) * (radialBasisPoly s k n).derivative.eval p)
      (radialBasisPoly s k n').derivative.eval = 0 := by
  wlog hlt : n' < n generalizing n n'
  · rw [radialInner_def, show (fun p ↦ (1 + p) * (radialBasisPoly s k n).derivative.eval p *
          (radialBasisPoly s k n').derivative.eval p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ)) =
        fun p ↦ (1 + p) * (radialBasisPoly s k n').derivative.eval p *
          (radialBasisPoly s k n).derivative.eval p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) by
        ext p; ring, ← radialInner_def]
    exact this n' n (by rw [Nat.dist_comm]; exact h) (by rw [Nat.dist] at h; omega)
  have hgap : n' + 2 < n := by rw [Nat.dist] at h; omega
  rw [radialInner_def]
  let J := Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n
  let J' := Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n'
  let A : ℝ[X] := if k = 0 then J'.derivative else C (k : ℝ) * J' + (1 + X) * J'.derivative
  let β₁ : ℝ := if k = 0 then 3 / 2 else (k : ℝ) + 1 / 2
  have hβ₁ : 0 < β₁ := by dsimp [β₁]; split_ifs <;> positivity
  have hrew : ∫ p in (-1 : ℝ)..1,
      (1 + p) * (radialBasisPoly s k n).derivative.eval p *
        (radialBasisPoly s k n').derivative.eval p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) =
      ∫ p in (-1 : ℝ)..1,
        (1 - p) ^ s * (1 + p) ^ β₁ * A.eval p * (radialBasisPoly s k n).derivative.eval p := by
    refine integral_Ioo_congr_unit fun p hp ↦ ?_
    have hp1 : 0 < 1 + p := by linarith [hp.1]
    by_cases hk : k = 0
    · subst hk
      have hr : (1 + p) ^ (3 / 2 : ℝ) = (1 + p) * (1 + p) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one hp1.ne']; ring
      simp only [radialBasisPoly, pow_zero, one_mul, A, β₁, ↓reduceIte, J']
      rw [hr]; ring
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hr : (1 + p) ^ ((k : ℝ) + 1 / 2) =
          (1 + p) * (1 + p) ^ (k - 1) * (1 + p) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (1 + p) (k - 1), mul_comm (1 + p), ← Real.rpow_add_one hp1.ne',
          ← Real.rpow_add hp1, Nat.cast_sub hkpos, Nat.cast_one]; congr 1; ring
      have hd' := deriv_pow_one_add_mul k hkpos J'
      simp only [A, β₁, hk, ↓reduceIte]
      change (1 + p) * (radialBasisPoly s k n).derivative.eval p *
          (((1 + X) ^ k * J').derivative.eval p) * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) = _
      rw [hd', eval_mul, eval_pow, eval_add, eval_one, eval_X, hr]; ring
  rw [hrew, jacobi_weighted_ibp (by linarith) hβ₁, neg_eq_zero]
  let Q : ℝ[X] := (1 - X) * ibpOp s β₁ A
  have hrew2 : ∫ p in (-1 : ℝ)..1,
      (1 - p) ^ (s - 1) * (1 + p) ^ (β₁ - 1) * (ibpOp s β₁ A).eval p *
        (radialBasisPoly s k n).eval p =
      ∫ p in (-1 : ℝ)..1,
        (1 - p) ^ (s - 2) * (1 + p) ^ (jacobiBeta k) * Q.eval p * J.eval p := by
    refine integral_Ioo_congr_unit fun p hp ↦ ?_
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hp1 : 0 < 1 + p := by linarith [hp.1]
    have hr1 : (1 - p) ^ (s - 1) = (1 - p) ^ (s - 2) * (1 - p) := by
      rw [← Real.rpow_add_one h1p.ne']; ring_nf
    have hr2 : (1 + p) ^ (β₁ - 1) * (1 + p) ^ k = (1 + p) ^ (jacobiBeta k) := by
      by_cases hk : k = 0
      · subst hk; simp only [β₁, jacobiBeta, ↓reduceIte, pow_zero, mul_one]; norm_num
      · simp only [β₁, jacobiBeta, hk, ↓reduceIte]
        rw [← Real.rpow_natCast (1 + p) k, ← Real.rpow_add hp1]; congr 1; ring
    simp only [radialBasisPoly, Q, J, eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
    rw [hr1, ← hr2]; ring
  rw [hrew2]
  refine Polynomial.integral_jacobiWeight_mul_poly_eq_zero (by linarith) (jacobiBeta_gt_neg_one k) n
    ?_
  have hAdeg : A.degree ≤ (n' : WithBot ℕ) := by
    dsimp [A]; split_ifs
    · exact deg_deriv_le (Polynomial.degree_jacobiPoly_le ℝ _ _ _)
    · exact deg_deriv_factor_le k (Polynomial.degree_jacobiPoly_le ℝ _ _ _)
  exact lt_of_le_of_lt (deg_mul_le deg_one_sub (deg_ibpOp_le s β₁ hAdeg))
    (Nat.cast_lt.mpr (by omega))

private lemma radialAng_basis_eq_zero {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 0 < k) (n n' : ℕ)
    (h : 2 < Nat.dist n n') :
    ∫ p in (-1 : ℝ)..1,
      ((radialBasisPoly s k n).eval p * (radialBasisPoly s k n').eval p / (1 + p)) *
        (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) = 0 := by
  wlog hlt : n' < n generalizing n n'
  · rw [show (fun p ↦ ((radialBasisPoly s k n).eval p * (radialBasisPoly s k n').eval p / (1 + p)) *
          (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ)) =
        fun p ↦ ((radialBasisPoly s k n').eval p * (radialBasisPoly s k n).eval p / (1 + p)) *
          (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) by ext p; ring]
    exact this n' n (by rw [Nat.dist_comm]; exact h) (by rw [Nat.dist] at h; omega)
  have hgap : n' + 2 < n := by rw [Nat.dist] at h; omega
  let Q : ℝ[X] := (1 - X) ^ 2 * Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n'
  have heq : ∫ p in (-1 : ℝ)..1,
      ((radialBasisPoly s k n).eval p * (radialBasisPoly s k n').eval p / (1 + p)) *
        (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) =
      ∫ p in (-1 : ℝ)..1,
        (1 - p) ^ (s - 2) * (1 + p) ^ (jacobiBeta k) * Q.eval p *
          (Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n).eval p := by
    refine integral_Ioo_congr_unit fun p hp ↦ ?_
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hp1 : 0 < 1 + p := by linarith [hp.1]
    have hr1 : (1 - p) ^ (s - 2) * (1 - p) ^ 2 = (1 - p) ^ s := by
      rw [← Real.rpow_natCast (1 - p) 2, ← Real.rpow_add h1p]; ring_nf
    have hr2 : (1 + p) ^ (jacobiBeta k) * (1 + p) =
        (1 + p) ^ k * (1 + p) ^ k * (1 + p) ^ (1 / 2 : ℝ) := by
      simp only [jacobiBeta, hk.ne', ↓reduceIte]
      rw [← Real.rpow_add_one hp1.ne', ← Real.rpow_natCast (1 + p) k, ← Real.rpow_add hp1,
        ← Real.rpow_add hp1]; congr 1; ring
    simp only [radialBasisPoly, Q, eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
    field_simp [hp1.ne']
    linear_combination -((jacobiPoly ℝ (s - 2) (jacobiBeta k) n).eval p *
      (jacobiPoly ℝ (s - 2) (jacobiBeta k) n').eval p) *
      ((1 - p) ^ s * hr2 + (1 + p) ^ (jacobiBeta k) * (1 + p) * hr1)
  rw [heq]
  refine Polynomial.integral_jacobiWeight_mul_poly_eq_zero (by linarith) (jacobiBeta_gt_neg_one k) n
    ?_
  have h1 : ((1 - X : ℝ[X]) ^ 2).degree ≤ ((2 : ℕ) : WithBot ℕ) := by
    rw [sq]; exact deg_mul_le deg_one_sub deg_one_sub
  exact lt_of_le_of_lt (deg_mul_le h1 (Polynomial.degree_jacobiPoly_le ℝ _ _ _))
    (Nat.cast_lt.mpr (by omega))

private lemma radialPot_basis_eq_zero {s : ℝ} (hs : 1 < s) (k n n' : ℕ)
    (h : 2 < Nat.dist n n') :
    ∫ p in (-1 : ℝ)..1,
      ((1 + p) / (1 - p)) * (radialBasisPoly s k n).eval p *
        (radialBasisPoly s k n').derivative.eval p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) = 0 := by
  let J := Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n
  let J' := Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n'
  rcases lt_or_ge n' n with hlt | hle
  · have hgap : n' + 2 < n := by rw [Nat.dist] at h; omega
    let A : ℝ[X] := if k = 0 then J'.derivative else C (k : ℝ) * J' + (1 + X) * J'.derivative
    let Q : ℝ[X] := (1 - X) * (1 + X) * A
    have heq : ∫ p in (-1 : ℝ)..1,
        ((1 + p) / (1 - p)) * (radialBasisPoly s k n).eval p *
          (radialBasisPoly s k n').derivative.eval p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) =
        ∫ p in (-1 : ℝ)..1,
          (1 - p) ^ (s - 2) * (1 + p) ^ (jacobiBeta k) * Q.eval p * J.eval p := by
      refine integral_Ioo_congr_unit fun p hp ↦ ?_
      have h1p : 0 < 1 - p := sub_pos.mpr hp.2
      have hp1 : 0 < 1 + p := by linarith [hp.1]
      have hr1 : (1 - p) ^ s = (1 - p) ^ (s - 2) * (1 - p) ^ 2 := by
        rw [← Real.rpow_natCast (1 - p) 2, ← Real.rpow_add h1p]; ring_nf
      by_cases hk : k = 0
      · subst hk
        simp only [radialBasisPoly, pow_zero, one_mul, jacobiBeta, ↓reduceIte, A, Q, J, J',
          eval_mul, eval_sub, eval_add, eval_one, eval_X]
        rw [hr1]; field_simp [h1p.ne']
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        have hd' := deriv_pow_one_add_mul k hkpos J'
        have hr2 : (1 + p) ^ (jacobiBeta k) =
            (1 + p) ^ k * (1 + p) ^ (k - 1) * (1 + p) ^ (1 / 2 : ℝ) := by
          simp only [jacobiBeta, hk, ↓reduceIte]
          rw [← Real.rpow_natCast (1 + p) k, ← Real.rpow_natCast (1 + p) (k - 1),
            ← Real.rpow_add hp1, ← Real.rpow_add hp1, Nat.cast_sub hkpos, Nat.cast_one]
          congr 1; ring
        simp only [A, Q, hk, ↓reduceIte]
        change (1 + p) / (1 - p) * ((1 + X) ^ k * J).eval p *
            ((1 + X) ^ k * J').derivative.eval p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) = _
        rw [hd']
        simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
        rw [hr1, hr2]; field_simp [h1p.ne']
    rw [heq]
    refine Polynomial.integral_jacobiWeight_mul_poly_eq_zero (by linarith) (jacobiBeta_gt_neg_one k)
      n ?_
    have hAdeg : A.degree ≤ (n' : WithBot ℕ) := by
      dsimp [A]; split_ifs
      · exact deg_deriv_le (Polynomial.degree_jacobiPoly_le ℝ _ _ _)
      · exact deg_deriv_factor_le k (Polynomial.degree_jacobiPoly_le ℝ _ _ _)
    exact lt_of_le_of_lt (deg_mul_le (deg_mul_le deg_one_sub deg_one_add) hAdeg)
      (Nat.cast_lt.mpr (by omega))
  · have hgap : n + 2 < n' := by rw [Nat.dist] at h; omega
    have hrew : ∫ p in (-1 : ℝ)..1,
        ((1 + p) / (1 - p)) * (radialBasisPoly s k n).eval p *
          (radialBasisPoly s k n').derivative.eval p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) =
        ∫ p in (-1 : ℝ)..1,
          (1 - p) ^ (s - 1) * (1 + p) ^ ((k : ℝ) + 3 / 2) * J.eval p *
            (radialBasisPoly s k n').derivative.eval p := by
      refine integral_Ioo_congr_unit fun p hp ↦ ?_
      have h1p : 0 < 1 - p := sub_pos.mpr hp.2
      have hp1 : 0 < 1 + p := by linarith [hp.1]
      have hr1 : (1 - p) ^ s / (1 - p) = (1 - p) ^ (s - 1) := by
        rw [Real.rpow_sub h1p, Real.rpow_one]
      have hr2 : (1 + p) ^ ((k : ℝ) + 3 / 2) =
          (1 + p) * (1 + p) ^ k * (1 + p) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (1 + p) k, mul_comm (1 + p), ← Real.rpow_add_one hp1.ne',
          ← Real.rpow_add hp1]; congr 1; ring
      simp only [radialBasisPoly, J, eval_mul, eval_pow, eval_add, eval_one, eval_X]
      rw [hr2]
      have : (1 + p) / (1 - p) * ((1 + p) ^ k * J.eval p) *
          ((1 + X) ^ k * J').derivative.eval p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) =
        ((1 - p) ^ s / (1 - p)) * ((1 + p) * (1 + p) ^ k * (1 + p) ^ (1 / 2 : ℝ)) *
          J.eval p * ((1 + X) ^ k * J').derivative.eval p := by ring
      rw [this, hr1]
    rw [hrew, jacobi_weighted_ibp (by linarith) (by positivity), neg_eq_zero]
    let Q : ℝ[X] := (1 + X) ^ (if k = 0 then 0 else 1) * ibpOp (s - 1) ((k : ℝ) + 3 / 2) J
    have hrew2 : ∫ p in (-1 : ℝ)..1,
        (1 - p) ^ ((s - 1) - 1) * (1 + p) ^ (((k : ℝ) + 3 / 2) - 1) *
          (ibpOp (s - 1) ((k : ℝ) + 3 / 2) J).eval p * (radialBasisPoly s k n').eval p =
        ∫ p in (-1 : ℝ)..1,
          (1 - p) ^ (s - 2) * (1 + p) ^ (jacobiBeta k) * Q.eval p * J'.eval p := by
      refine integral_Ioo_congr_unit fun p hp ↦ ?_
      have hp1 : 0 < 1 + p := by linarith [hp.1]
      have hr2 : (1 + p) ^ (jacobiBeta k) * (1 + p) ^ (if k = 0 then 0 else 1) =
          (1 + p) ^ (((k : ℝ) + 3 / 2) - 1) * (1 + p) ^ k := by
        by_cases hk : k = 0
        · subst hk; simp only [jacobiBeta, ↓reduceIte, pow_zero, mul_one, Nat.cast_zero]; norm_num
        · simp only [jacobiBeta, hk, ↓reduceIte, pow_one]
          rw [← Real.rpow_add_one hp1.ne', ← Real.rpow_natCast (1 + p) k, ← Real.rpow_add hp1]
          congr 1; ring
      simp only [radialBasisPoly, Q, J', eval_mul, eval_pow, eval_add, eval_one, eval_X]
      rw [show (s - 1) - 1 = s - 2 by ring]
      linear_combination
        -((1 - p) ^ (s - 2) * (ibpOp (s - 1) ((k : ℝ) + 3 / 2) J).eval p *
          (Polynomial.jacobiPoly ℝ (s - 2) (jacobiBeta k) n').eval p) * hr2
    rw [hrew2]
    refine Polynomial.integral_jacobiWeight_mul_poly_eq_zero (by linarith) (jacobiBeta_gt_neg_one k)
      n' ?_
    have h1 : ((1 + X : ℝ[X]) ^ (if k = 0 then 0 else 1)).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
      split_ifs <;> [simp; simpa using deg_one_add]
    exact lt_of_le_of_lt
      (deg_mul_le h1 (deg_ibpOp_le _ _ (Polynomial.degree_jacobiPoly_le ℝ _ _ _)))
      (Nat.cast_lt.mpr (by omega))

/-- **JG1 mass bandedness (bandwidth 7)**: $(O_l)_n^{n'} = 0$ for $|n - n'| > 3$ when $s > 1$. -/
theorem jg1_radialMass_eq_zero_of_dist_gt_three {s : ℝ} (hs : 1 < s) (l n n' : ℕ)
    (h : 3 < Nat.dist n n') : radialMass s (jg1Poly s) l n n' = 0 := by
  rw [radialMass_def, jg1Poly_eq_basis, jg1Poly_eq_basis]
  exact radialMass_basis_eq_zero hs _ n n' h

/-- **JG1 stiffness bandedness (bandwidth 5)**: $(P_l)_n^{n'} = 0$ for $|n - n'| > 2$ when
$s > 1$. -/
theorem jg1_radialStiff_eq_zero_of_dist_gt_two {s : ℝ} (hs : 1 < s) (l n n' : ℕ)
    (h : 2 < Nat.dist n n') : radialStiff s (jg1Poly s) l n n' = 0 := by
  rw [radialStiff_def, jg1Poly_eq_basis, jg1Poly_eq_basis]
  exact radialStiff_basis_eq_zero hs _ n n' h

/-- **JG1 angular-stiffness bandedness (bandwidth 5)**: $(Q_l)_n^{n'} = 0$ for $l > 0$ and
$|n - n'| > 2$ when $s > 1$. -/
theorem jg1_radialAng_eq_zero_of_dist_gt_two {s : ℝ} (hs : 1 < s) {l : ℕ} (hl : 0 < l) (n n' : ℕ)
    (h : 2 < Nat.dist n n') : radialAng s (jg1Poly s) l n n' = 0 := by
  rw [radialAng_def]
  simp only [jg1Poly_eq_basis, hl.ne', ↓reduceIte]
  exact radialAng_basis_eq_zero hs (by norm_num) n n' h

/-- **JG1 potential bandedness (bandwidth 5)**: $(R_l)_n^{n'} = 0$ for $|n - n'| > 2$ when
$s > 1$. -/
theorem jg1_radialPot_eq_zero_of_dist_gt_two {s : ℝ} (hs : 1 < s) (l n n' : ℕ)
    (h : 2 < Nat.dist n n') : radialPot s (jg1Poly s) l n n' = 0 := by
  rw [radialPot_def]; simp_rw [jg1Poly_eq_basis]; exact radialPot_basis_eq_zero hs _ n n' h

/-- **JGinf mass bandedness (bandwidth 7)**: $(O_l)_n^{n'} = 0$ for $|n - n'| > 3$ when
$s > 1$. -/
theorem jgInf_radialMass_eq_zero_of_dist_gt_three {s : ℝ} (hs : 1 < s) (l n n' : ℕ)
    (h : 3 < Nat.dist n n') : radialMass s (jgInfPoly s) l n n' = 0 := by
  rw [radialMass_def, jgInfPoly_eq_basis, jgInfPoly_eq_basis]
  exact radialMass_basis_eq_zero hs l n n' h

/-- **JGinf stiffness bandedness (bandwidth 5)**: $(P_l)_n^{n'} = 0$ for $|n - n'| > 2$ when
$s > 1$. -/
theorem jgInf_radialStiff_eq_zero_of_dist_gt_two {s : ℝ} (hs : 1 < s) (l n n' : ℕ)
    (h : 2 < Nat.dist n n') : radialStiff s (jgInfPoly s) l n n' = 0 := by
  rw [radialStiff_def, jgInfPoly_eq_basis, jgInfPoly_eq_basis]
  exact radialStiff_basis_eq_zero hs l n n' h

/-- **JGinf angular-stiffness bandedness (bandwidth 5)**: $(Q_l)_n^{n'} = 0$ for $l > 0$ and
$|n - n'| > 2$ when $s > 1$. -/
theorem jgInf_radialAng_eq_zero_of_dist_gt_two {s : ℝ} (hs : 1 < s) {l : ℕ} (hl : 0 < l)
    (n n' : ℕ) (h : 2 < Nat.dist n n') : radialAng s (jgInfPoly s) l n n' = 0 := by
  rw [radialAng_def]; simp_rw [jgInfPoly_eq_basis]; exact radialAng_basis_eq_zero hs hl n n' h

/-- **JGinf potential bandedness (bandwidth 5)**: $(R_l)_n^{n'} = 0$ for $|n - n'| > 2$ when
$s > 1$. -/
theorem jgInf_radialPot_eq_zero_of_dist_gt_two {s : ℝ} (hs : 1 < s) (l n n' : ℕ)
    (h : 2 < Nat.dist n n') : radialPot s (jgInfPoly s) l n n' = 0 := by
  rw [radialPot_def]; simp_rw [jgInfPoly_eq_basis]; exact radialPot_basis_eq_zero hs l n n' h

/-! ### Decoupled Galerkin Matrices $\mathcal{A}$, $\mathcal{B}$, and $\mathcal{C}$ -/

/-- Decoupled Galerkin mass matrix entry
$A_{vlmn}^{v'l'm'n'} = \delta_{vv'}\delta_{ll'}\delta_{mm'} (O_l)_n^{n'}$. -/
def galerkinA (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (v : Fin 2) (l m n : ℕ) (v' : Fin 2)
    (l' m' n' : ℕ) : ℝ :=
  if (v, l, m) = (v', l', m') then radialMass s Φ l n n' else 0

/-- Defining formula for `galerkinA`. -/
theorem galerkinA_def (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (v : Fin 2) (l m n : ℕ) (v' : Fin 2)
    (l' m' n' : ℕ) :
    galerkinA s Φ v l m n v' l' m' n' =
      if (v, l, m) = (v', l', m') then radialMass s Φ l n n' else 0 := by
  rfl

/-- Decoupled Galerkin stiffness matrix entry
$B_{vlmn}^{v'l'm'n'} = \delta_{vv'}\delta_{ll'}\delta_{mm'}(8(P_l)_n^{n'} +
2l(l+1)(Q_l)_n^{n'})$. -/
def galerkinB (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (v : Fin 2) (l m n : ℕ) (v' : Fin 2)
    (l' m' n' : ℕ) : ℝ :=
  if (v, l, m) = (v', l', m') then
    8 * radialStiff s Φ l n n' + 2 * (l : ℝ) * (l + 1) * radialAng s Φ l n n'
  else 0

/-- Defining formula for `galerkinB`. -/
theorem galerkinB_def (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (v : Fin 2) (l m n : ℕ) (v' : Fin 2)
    (l' m' n' : ℕ) :
    galerkinB s Φ v l m n v' l' m' n' =
      if (v, l, m) = (v', l', m') then
        8 * radialStiff s Φ l n n' + 2 * (l : ℝ) * (l + 1) * radialAng s Φ l n n'
      else 0 := by
  rfl

/-- Decoupled Galerkin potential matrix entry
$C_{vlmn}^{v'l'm'n'} = \delta_{vv'}\delta_{ll'}\delta_{mm'}(4(R_l)_n^{n'})$. -/
def galerkinC (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (v : Fin 2) (l m n : ℕ) (v' : Fin 2)
    (l' m' n' : ℕ) : ℝ :=
  if (v, l, m) = (v', l', m') then 4 * radialPot s Φ l n n' else 0

/-- Defining formula for `galerkinC`. -/
theorem galerkinC_def (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (v : Fin 2) (l m n : ℕ) (v' : Fin 2)
    (l' m' n' : ℕ) :
    galerkinC s Φ v l m n v' l' m' n' =
      if (v, l, m) = (v', l', m') then 4 * radialPot s Φ l n n' else 0 := by
  rfl

/-- The mapped inner product of two tensor-product basis functions
$\Phi_{ln}(p) Y_{lm}^v(\theta, \varphi)$ and $\Phi_{l'n'}(p) Y_{l'm'}^{v'}(\theta, \varphi)$
decouples to `galerkinA`. -/
theorem mappedInner_basis_eq_galerkinA (s : ℝ) (Φ : ℕ → ℕ → ℝ[X])
    {v v' : Fin 2} {l l' m m' : ℕ} (n n' : ℕ)
    (hv : v.val ≤ m) (hm : m ≤ l) (hv' : v'.val ≤ m') (hm' : m' ≤ l') :
    mappedInner s (1 / 2)
        (fun p θ φ ↦ (Φ l n).eval p * realSphericalHarmonic l m v θ φ)
        (fun p θ φ ↦ (Φ l' n').eval p * realSphericalHarmonic l' m' v' θ φ) =
      galerkinA s Φ v l m n v' l' m' n' := by
  rw [mappedInner_def, galerkinA_def]
  simp_rw [show ∀ p,
      (∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π),
          (Φ l n).eval p * realSphericalHarmonic l m v θ φ *
            ((Φ l' n').eval p * realSphericalHarmonic l' m' v' θ φ)) * Real.sin θ) *
        (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ) =
      sphereInner (realSphericalHarmonic l m v) (realSphericalHarmonic l' m' v') *
        ((Φ l n).eval p * (Φ l' n').eval p * (1 - p) ^ s * (1 + p) ^ (1 / 2 : ℝ)) by
    intro p
    simp_rw [show ∀ θ, (∫ φ in (0 : ℝ)..(2 * π),
          (Φ l n).eval p * realSphericalHarmonic l m v θ φ *
            ((Φ l' n').eval p * realSphericalHarmonic l' m' v' θ φ)) * Real.sin θ =
        ((Φ l n).eval p * (Φ l' n').eval p) *
          ((∫ φ in (0 : ℝ)..(2 * π),
            realSphericalHarmonic l m v θ φ * realSphericalHarmonic l' m' v' θ φ) *
              Real.sin θ) by
      intro θ
      rw [show (fun φ ↦ (Φ l n).eval p * realSphericalHarmonic l m v θ φ *
            ((Φ l' n').eval p * realSphericalHarmonic l' m' v' θ φ)) =
          fun φ ↦ ((Φ l n).eval p * (Φ l' n').eval p) *
            (realSphericalHarmonic l m v θ φ * realSphericalHarmonic l' m' v' θ φ) by ext φ; ring,
        intervalIntegral.integral_const_mul]; ring]
    rw [intervalIntegral.integral_const_mul, ← sphereInner_def]; ring]
  rw [intervalIntegral.integral_const_mul, sphereInner_realSphericalHarmonic hv hm hv' hm']
  split_ifs with heq
  · rcases Prod.mk.inj heq with ⟨rfl, hlm⟩; rcases Prod.mk.inj hlm with ⟨rfl, rfl⟩
    rw [one_mul, radialMass_def, radialInner_def]
  · simp

/-- Angular block-diagonality of `galerkinA`. -/
theorem galerkinA_eq_zero_of_ne_angular (s : ℝ) (Φ : ℕ → ℕ → ℝ[X])
    {v v' : Fin 2} {l l' m m' : ℕ} (n n' : ℕ) (h : (v, l, m) ≠ (v', l', m')) :
    galerkinA s Φ v l m n v' l' m' n' = 0 := by simp [galerkinA_def, h]

/-- Angular block-diagonality of `galerkinB`. -/
theorem galerkinB_eq_zero_of_ne_angular (s : ℝ) (Φ : ℕ → ℕ → ℝ[X])
    {v v' : Fin 2} {l l' m m' : ℕ} (n n' : ℕ) (h : (v, l, m) ≠ (v', l', m')) :
    galerkinB s Φ v l m n v' l' m' n' = 0 := by simp [galerkinB_def, h]

/-- Angular block-diagonality of `galerkinC`. -/
theorem galerkinC_eq_zero_of_ne_angular (s : ℝ) (Φ : ℕ → ℕ → ℝ[X])
    {v v' : Fin 2} {l l' m m' : ℕ} (n n' : ℕ) (h : (v, l, m) ≠ (v', l', m')) :
    galerkinC s Φ v l m n v' l' m' n' = 0 := by simp [galerkinC_def, h]

/-- Radial bandedness (bandwidth 7) of `galerkinA` for the JG1 basis. -/
theorem galerkinA_jg1_eq_zero_of_dist_gt_three {s : ℝ} (hs : 1 < s)
    (v : Fin 2) (l m n : ℕ) (v' : Fin 2) (l' m' n' : ℕ) (h : 3 < Nat.dist n n') :
    galerkinA s (jg1Poly s) v l m n v' l' m' n' = 0 := by
  rw [galerkinA_def]; split_ifs
  · exact jg1_radialMass_eq_zero_of_dist_gt_three hs l n n' h
  · rfl

/-- Radial bandedness (bandwidth 5) of `galerkinB` for the JG1 basis (including $l = 0$). -/
theorem galerkinB_jg1_eq_zero_of_dist_gt_two {s : ℝ} (hs : 1 < s)
    (v : Fin 2) (l m n : ℕ) (v' : Fin 2) (l' m' n' : ℕ) (h : 2 < Nat.dist n n') :
    galerkinB s (jg1Poly s) v l m n v' l' m' n' = 0 := by
  rw [galerkinB_def]; split_ifs
  · rw [jg1_radialStiff_eq_zero_of_dist_gt_two hs l n n' h]
    by_cases hl : l = 0
    · simp [hl]
    · rw [jg1_radialAng_eq_zero_of_dist_gt_two hs (Nat.pos_of_ne_zero hl) n n' h]; ring
  · rfl

/-- Radial bandedness (bandwidth 5) of `galerkinC` for the JG1 basis. -/
theorem galerkinC_jg1_eq_zero_of_dist_gt_two {s : ℝ} (hs : 1 < s)
    (v : Fin 2) (l m n : ℕ) (v' : Fin 2) (l' m' n' : ℕ) (h : 2 < Nat.dist n n') :
    galerkinC s (jg1Poly s) v l m n v' l' m' n' = 0 := by
  rw [galerkinC_def]; split_ifs
  · rw [jg1_radialPot_eq_zero_of_dist_gt_two hs l n n' h, mul_zero]
  · rfl

/-- Radial bandedness (bandwidth 7) of `galerkinA` for the JGinf basis. -/
theorem galerkinA_jgInf_eq_zero_of_dist_gt_three {s : ℝ} (hs : 1 < s)
    (v : Fin 2) (l m n : ℕ) (v' : Fin 2) (l' m' n' : ℕ) (h : 3 < Nat.dist n n') :
    galerkinA s (jgInfPoly s) v l m n v' l' m' n' = 0 := by
  rw [galerkinA_def]; split_ifs
  · exact jgInf_radialMass_eq_zero_of_dist_gt_three hs l n n' h
  · rfl

/-- Radial bandedness (bandwidth 5) of `galerkinB` for the JGinf basis (including $l = 0$). -/
theorem galerkinB_jgInf_eq_zero_of_dist_gt_two {s : ℝ} (hs : 1 < s)
    (v : Fin 2) (l m n : ℕ) (v' : Fin 2) (l' m' n' : ℕ) (h : 2 < Nat.dist n n') :
    galerkinB s (jgInfPoly s) v l m n v' l' m' n' = 0 := by
  rw [galerkinB_def]; split_ifs
  · rw [jgInf_radialStiff_eq_zero_of_dist_gt_two hs l n n' h]
    by_cases hl : l = 0
    · simp [hl]
    · rw [jgInf_radialAng_eq_zero_of_dist_gt_two hs (Nat.pos_of_ne_zero hl) n n' h]; ring
  · rfl

/-- Radial bandedness (bandwidth 5) of `galerkinC` for the JGinf basis. -/
theorem galerkinC_jgInf_eq_zero_of_dist_gt_two {s : ℝ} (hs : 1 < s)
    (v : Fin 2) (l m n : ℕ) (v' : Fin 2) (l' m' n' : ℕ) (h : 2 < Nat.dist n n') :
    galerkinC s (jgInfPoly s) v l m n v' l' m' n' = 0 := by
  rw [galerkinC_def]; split_ifs
  · rw [jgInf_radialPot_eq_zero_of_dist_gt_two hs l n n' h, mul_zero]
  · rfl

end Papers.arxiv_2602_07752
