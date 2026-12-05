module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrice Koehl, Stephan Tillmann, "An
   Edge-Based Formulation for the Exact Computation of High-Order Zernike Moments of 2D Shapes
   and Images", arXiv:2607.11158, https://arxiv.org/abs/2607.11158. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.DiskBasis
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Right-Sided Quaternion Zernike Moments and Image Reconstruction

This module formalizes the quaternion color-image representation, right-sided Quaternion Zernike
Moments (QZM), truncated moment reconstruction, and normalized mean-square reconstruction error
from `arXiv:2607.11158v1`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_11158.rgbPureQuaternion` and `Papers.arxiv_2607_11158.rgbAxisMu`:
  pure-quaternion RGB pixel encoding $R i + G j + B k$ and the unit space-diagonal axis
  $\mu = (i + j + k)/\sqrt{3}$, together with the Euler formula `exp_smul_rgbAxisMu`, angle
  addition `exp_smul_rgbAxisMu_add`, and isometric $\mathbb{R}$-algebra embedding
  `embedComplexAlongMu`.
* `Papers.arxiv_2607_11158.quaternionZernikeBasis`,
  `Papers.arxiv_2607_11158.quaternionZernikeMoment`, and
  `Papers.arxiv_2607_11158.quaternionZernikeMomentUnnormalized`: the smooth $L^2$-normalized
  quaternion Zernike basis $V_{n,m}^{\mathbb{H}}(z)$, the orthonormal right-sided moment
  compatible with reconstruction, and the $((n+1)/\pi)$-scaled moment.
* `Papers.arxiv_2607_11158.quaternionZernikeRecon` and
  `Papers.arxiv_2607_11158.quaternionNormalizedMSE`: truncated quaternion Zernike image
  reconstruction and discrete normalized mean-square error $\epsilon^2$.
-/

public section

namespace Papers.arxiv_2607_11158

open Finset Polynomial MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

/-! ### Section 1: Pure RGB Quaternions, Space-Diagonal Axis, and Complex-Slice Embedding -/

/-- Pure-quaternion encoding $R i + G j + B k$ of a three-channel RGB color value. -/
def rgbPureQuaternion (r g b : ℝ) : Quaternion ℝ :=
  ⟨0, r, g, b⟩

/-- Unapplied definitional expansion of `rgbPureQuaternion`. -/
theorem rgbPureQuaternion_def :
    rgbPureQuaternion = fun r g b : ℝ ↦ (⟨0, r, g, b⟩ : Quaternion ℝ) := by
  rfl

/-- Pointwise evaluation of `rgbPureQuaternion`. -/
@[simp, grind =]
theorem rgbPureQuaternion_apply (r g b : ℝ) :
    rgbPureQuaternion r g b = ⟨0, r, g, b⟩ := by
  rfl

/-- Real part of `rgbPureQuaternion` vanishes. -/
@[grind =]
theorem rgbPureQuaternion_re (r g b : ℝ) :
    (rgbPureQuaternion r g b).re = 0 := by
  rfl

/-- First imaginary component (`i`-channel) of `rgbPureQuaternion`. -/
@[grind =]
theorem rgbPureQuaternion_imI (r g b : ℝ) :
    (rgbPureQuaternion r g b).imI = r := by
  rfl

/-- Second imaginary component (`j`-channel) of `rgbPureQuaternion`. -/
@[grind =]
theorem rgbPureQuaternion_imJ (r g b : ℝ) :
    (rgbPureQuaternion r g b).imJ = g := by
  rfl

/-- Third imaginary component (`k`-channel) of `rgbPureQuaternion`. -/
@[grind =]
theorem rgbPureQuaternion_imK (r g b : ℝ) :
    (rgbPureQuaternion r g b).imK = b := by
  rfl

/-- Quaternion conjugation negates any pure RGB quaternion. -/
@[grind =]
theorem star_rgbPureQuaternion (r g b : ℝ) :
    star (rgbPureQuaternion r g b) = -rgbPureQuaternion r g b := by
  ext <;> simp

/-- Squared Euclidean norm of `rgbPureQuaternion r g b` equals $r^2 + g^2 + b^2$. -/
theorem normSq_rgbPureQuaternion (r g b : ℝ) :
    ‖rgbPureQuaternion r g b‖ ^ 2 = r ^ 2 + g ^ 2 + b ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp

/-- The unit pure-quaternion space-diagonal axis $\mu = \frac{i + j + k}{\sqrt{3}}$. -/
noncomputable def rgbAxisMu : Quaternion ℝ :=
  ⟨0, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹⟩

/-- Definitional expansion of `rgbAxisMu`. -/
theorem rgbAxisMu_def :
    rgbAxisMu = (⟨0, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹⟩ : Quaternion ℝ) := by
  rfl

/-- Real part of `rgbAxisMu` vanishes. -/
@[simp, grind =]
theorem rgbAxisMu_re : rgbAxisMu.re = 0 := by
  rfl

/-- First imaginary component of `rgbAxisMu`. -/
@[simp, grind =]
theorem rgbAxisMu_imI : rgbAxisMu.imI = (Real.sqrt 3)⁻¹ := by
  rfl

/-- Second imaginary component of `rgbAxisMu`. -/
@[simp, grind =]
theorem rgbAxisMu_imJ : rgbAxisMu.imJ = (Real.sqrt 3)⁻¹ := by
  rfl

/-- Third imaginary component of `rgbAxisMu`. -/
@[simp, grind =]
theorem rgbAxisMu_imK : rgbAxisMu.imK = (Real.sqrt 3)⁻¹ := by
  rfl

/-- Conjugating `rgbAxisMu` negates it. -/
@[simp, grind =]
theorem star_rgbAxisMu : star rgbAxisMu = -rgbAxisMu := by
  ext <;> simp [rgbAxisMu_def]

private lemma inv_sqrt_three_mul_self :
    (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

private lemma inv_sqrt_three_sq :
    ((Real.sqrt 3)⁻¹) ^ 2 = (3 : ℝ)⁻¹ := by
  rw [sq, inv_sqrt_three_mul_self]

/-- Algebraic norm-square of `rgbAxisMu` equals `1`. -/
@[simp, grind =]
theorem quaternionNormSq_rgbAxisMu : Quaternion.normSq rgbAxisMu = 1 := by
  rw [Quaternion.normSq_def', rgbAxisMu_re, rgbAxisMu_imI, rgbAxisMu_imJ, rgbAxisMu_imK,
    inv_sqrt_three_sq]
  norm_num

/-- Norm of the space-diagonal axis `rgbAxisMu` equals `1`. -/
@[simp, grind =]
theorem norm_rgbAxisMu : ‖rgbAxisMu‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, quaternionNormSq_rgbAxisMu, Real.sqrt_one]

/-- Self-product $\mu \cdot \mu = -1$ in `Quaternion ℝ`. -/
@[simp, grind =]
theorem rgbAxisMu_mul_self : rgbAxisMu * rgbAxisMu = -1 := by
  have h := Quaternion.sq_eq_neg_normSq.mpr rgbAxisMu_re
  simpa [sq, quaternionNormSq_rgbAxisMu] using h

/-- Square $\mu^2 = -1$ in `Quaternion ℝ`. -/
@[simp, grind =]
theorem rgbAxisMu_sq : rgbAxisMu ^ 2 = -1 := by
  rw [sq, rgbAxisMu_mul_self]

/-- Euler formula $\exp(\theta \mu) = \cos\theta + (\sin\theta)\mu$ along the space-diagonal axis,
derived from `Quaternion.exp_of_re_eq_zero`. -/
theorem exp_smul_rgbAxisMu (θ : ℝ) :
    NormedSpace.exp (θ • rgbAxisMu) = (Real.cos θ : Quaternion ℝ) + Real.sin θ • rgbAxisMu := by
  rw [Quaternion.exp_of_re_eq_zero (θ • rgbAxisMu) (by simp), norm_smul, Real.norm_eq_abs,
    norm_rgbAxisMu, mul_one, Real.cos_abs, smul_smul]
  congr 2
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.sin_neg]
    field_simp [hlt.ne]
  · simp
  · rw [abs_of_pos hgt]
    field_simp [hgt.ne']

/-- Euler formula with negated angle $\exp(-\theta \mu) = \cos\theta - (\sin\theta)\mu$. -/
theorem exp_neg_smul_rgbAxisMu (θ : ℝ) :
    NormedSpace.exp ((-θ) • rgbAxisMu) = (Real.cos θ : Quaternion ℝ) - Real.sin θ • rgbAxisMu := by
  rw [exp_smul_rgbAxisMu, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]

/-- Quaternion conjugation of $\exp(\theta \mu)$ reverses the angle. -/
theorem star_exp_smul_rgbAxisMu (θ : ℝ) :
    star (NormedSpace.exp (θ • rgbAxisMu)) = NormedSpace.exp ((-θ) • rgbAxisMu) := by
  rw [exp_smul_rgbAxisMu, exp_neg_smul_rgbAxisMu]
  ext <;> simp

/-- Unit norm $\|\exp(\theta \mu)\| = 1$ for all $\theta \in \mathbb{R}$. -/
@[grind =]
theorem norm_exp_smul_rgbAxisMu (θ : ℝ) :
    ‖NormedSpace.exp (θ • rgbAxisMu)‖ = 1 := by
  simp [Quaternion.norm_exp]

/-- Angle-addition law $\exp((\alpha + \beta)\mu) = \exp(\alpha\mu)\exp(\beta\mu)$ along $\mu$. -/
theorem exp_smul_rgbAxisMu_add (α β : ℝ) :
    NormedSpace.exp ((α + β) • rgbAxisMu) =
      NormedSpace.exp (α • rgbAxisMu) * NormedSpace.exp (β • rgbAxisMu) := by
  let +nondep : NormedAlgebra ℚ (Quaternion ℝ) := .restrictScalars ℚ ℝ (Quaternion ℝ)
  rw [add_smul, NormedSpace.exp_add_of_commute]
  exact (Commute.refl rgbAxisMu).smul_left α |>.smul_right β

/-- Isometric $\mathbb{R}$-algebra embedding $\mathbb{C} \hookrightarrow \mathbb{H}$ sending
$x + i y \mapsto x + y \mu$. -/
noncomputable def embedComplexAlongMu : ℂ →ₐ[ℝ] Quaternion ℝ where
  toFun z := (z.re : Quaternion ℝ) + z.im • rgbAxisMu
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, Quaternion.coe_add, add_smul]
    abel
  map_mul' z w := by
    ext
    · simp [rgbAxisMu_def]; ring_nf; rw [inv_sqrt_three_sq]; ring
    · simp [rgbAxisMu_def]; ring
    · simp [rgbAxisMu_def]; ring
    · simp [rgbAxisMu_def]; ring
  commutes' r := by simp

/-- Definitional expansion of `embedComplexAlongMu`. -/
theorem embedComplexAlongMu_def (z : ℂ) :
    embedComplexAlongMu z = (z.re : Quaternion ℝ) + z.im • rgbAxisMu := by
  rfl

/-- Coordinatewise formula for `embedComplexAlongMu`. -/
@[simp, grind =]
theorem embedComplexAlongMu_apply (z : ℂ) :
    embedComplexAlongMu z =
      ⟨z.re, z.im * (Real.sqrt 3)⁻¹, z.im * (Real.sqrt 3)⁻¹, z.im * (Real.sqrt 3)⁻¹⟩ := by
  ext <;> simp [embedComplexAlongMu_def, rgbAxisMu_def]

/-- `embedComplexAlongMu` maps real scalars $(r : \mathbb{C})$ to $(r : \mathbb{H})$. -/
@[grind =]
theorem embedComplexAlongMu_ofReal (r : ℝ) :
    embedComplexAlongMu (r : ℂ) = (r : Quaternion ℝ) :=
  embedComplexAlongMu.commutes r

/-- `embedComplexAlongMu` sends `Complex.I` to the space-diagonal axis `rgbAxisMu`. -/
@[grind =]
theorem embedComplexAlongMu_I :
    embedComplexAlongMu Complex.I = rgbAxisMu := by
  ext <;> simp [rgbAxisMu_def]

/-- `embedComplexAlongMu` intertwines complex conjugation and quaternion conjugation. -/
theorem embedComplexAlongMu_conj (z : ℂ) :
    embedComplexAlongMu (starRingEnd ℂ z) = star (embedComplexAlongMu z) := by
  ext <;> simp

/-- `embedComplexAlongMu` preserves algebraic norm-squares. -/
theorem normSq_embedComplexAlongMu (z : ℂ) :
    Quaternion.normSq (embedComplexAlongMu z) = Complex.normSq z := by
  rw [Quaternion.normSq_def', Complex.normSq_apply, embedComplexAlongMu_apply]
  dsimp only
  calc z.re ^ 2 + (z.im * (Real.sqrt 3)⁻¹) ^ 2 + (z.im * (Real.sqrt 3)⁻¹) ^ 2 +
        (z.im * (Real.sqrt 3)⁻¹) ^ 2
      = z.re * z.re + z.im * z.im * (3 * ((Real.sqrt 3)⁻¹) ^ 2) := by ring
    _ = z.re * z.re + z.im * z.im := by
        rw [inv_sqrt_three_sq]
        ring

/-- `embedComplexAlongMu` is a norm isometry from `ℂ` into `Quaternion ℝ`. -/
@[grind =]
theorem norm_embedComplexAlongMu (z : ℂ) :
    ‖embedComplexAlongMu z‖ = ‖z‖ := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_embedComplexAlongMu,
    Complex.norm_def]

/-- `embedComplexAlongMu` as a `LinearIsometry` over `ℝ`. -/
noncomputable def embedComplexAlongMuLI : ℂ →ₗᵢ[ℝ] Quaternion ℝ where
  toLinearMap := embedComplexAlongMu.toLinearMap
  norm_map' := norm_embedComplexAlongMu

/-- Definitional expansion of `embedComplexAlongMuLI`. -/
theorem embedComplexAlongMuLI_def :
    embedComplexAlongMuLI = ⟨embedComplexAlongMu.toLinearMap, norm_embedComplexAlongMu⟩ := by
  rfl

/-- Pointwise evaluation of `embedComplexAlongMuLI`. -/
@[simp, grind =]
theorem embedComplexAlongMuLI_apply (z : ℂ) :
    embedComplexAlongMuLI z = embedComplexAlongMu z := by
  rfl

/-- `embedComplexAlongMu` sends the complex unit-circle phase $e^{i\theta}$ to $\exp(\theta\mu)$. -/
theorem embedComplexAlongMu_exp_I_mul (θ : ℝ) :
    embedComplexAlongMu (Complex.exp (Complex.I * θ)) = NormedSpace.exp (θ • rgbAxisMu) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, map_add, map_mul, embedComplexAlongMu_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, embedComplexAlongMu_ofReal,
    embedComplexAlongMu_ofReal, exp_smul_rgbAxisMu, Algebra.smul_def, Quaternion.algebraMap_def]

/-- Smoothness of `embedComplexAlongMu` as a continuous $\mathbb{R}$-linear map. -/
theorem contDiff_embedComplexAlongMu {k : WithTop ℕ∞} :
    ContDiff ℝ k embedComplexAlongMu :=
  embedComplexAlongMuLI.toContinuousLinearMap.contDiff

/-! ### Section 2: Quaternion Zernike Basis and Right-Sided Moments -/

private lemma star_real_smul (r : ℝ) (q : Quaternion ℝ) :
    star (r • q) = r • star q := by
  ext <;> simp

/-- The $L^2$-normalized quaternion Zernike disk basis function
$V_{n,m}^{\mathbb{H}}(z) = \iota_\mu(Z_n^m(z))$ along the space-diagonal axis
$\mu = (i + j + k)/\sqrt{3}$. -/
@[expose] noncomputable def quaternionZernikeBasis (n : ℕ) (m : ℤ) (z : ℂ) : Quaternion ℝ :=
  embedComplexAlongMu (Zernike.basis n m z)

/-- Unapplied definitional expansion of `quaternionZernikeBasis`. -/
theorem quaternionZernikeBasis_def (n : ℕ) (m : ℤ) :
    quaternionZernikeBasis n m = fun z : ℂ ↦ embedComplexAlongMu (Zernike.basis n m z) := rfl

/-- Pointwise evaluation of `quaternionZernikeBasis`. -/
@[simp, grind =]
theorem quaternionZernikeBasis_apply (n : ℕ) (m : ℤ) (z : ℂ) :
    quaternionZernikeBasis n m z = embedComplexAlongMu (Zernike.basis n m z) := rfl

/-- Vanishing of `quaternionZernikeBasis n m` outside `Zernike.Admissible n m`. -/
theorem quaternionZernikeBasis_of_not_admissible {n : ℕ} {m : ℤ}
    (h : ¬ Zernike.Admissible n m) (z : ℂ) :
    quaternionZernikeBasis n m z = 0 := by
  rw [quaternionZernikeBasis_apply, Zernike.basis_of_not_admissible h, map_zero]

/-- Global $C^\infty$ smoothness of `quaternionZernikeBasis n m` on $\mathbb{C}$ over
$\mathbb{R}$. -/
theorem contDiff_quaternionZernikeBasis (n : ℕ) (m : ℤ) :
    ContDiff ℝ ∞ (quaternionZernikeBasis n m) :=
  contDiff_embedComplexAlongMu.comp (Zernike.contDiff_basis n m)

/-- Continuity of `quaternionZernikeBasis n m` on $\mathbb{C}$. -/
theorem continuous_quaternionZernikeBasis (n : ℕ) (m : ℤ) :
    Continuous (quaternionZernikeBasis n m) :=
  (contDiff_quaternionZernikeBasis n m).continuous

/-- Polar coordinate formula
$V_{n,m}^{\mathbb{H}}(r e^{i\theta}) = \sqrt{\frac{n+1}{\pi}} R_n^m(r) e^{\mu m \theta}$
for $r \ge 0$. -/
theorem quaternionZernikeBasis_circleMap {n : ℕ} {m : ℤ} {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    quaternionZernikeBasis n m (circleMap 0 r θ) =
      (Real.sqrt (((n : ℝ) + 1) / Real.pi) * (Zernike.radialPoly ℝ n m).eval r) •
        NormedSpace.exp (((m : ℝ) * θ) • rgbAxisMu) := by
  rw [quaternionZernikeBasis_apply, Zernike.basis_circleMap hr θ, map_mul,
    embedComplexAlongMu_ofReal,
    show Complex.I * (m : ℂ) * (θ : ℂ) =
        Complex.I * (((m : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
    embedComplexAlongMu_exp_I_mul]
  ext <;> simp

/-- Quaternion conjugation symmetry
$\overline{V_{n,m}^{\mathbb{H}}(z)} = V_{n,-m}^{\mathbb{H}}(z)$. -/
theorem star_quaternionZernikeBasis (n : ℕ) (m : ℤ) (z : ℂ) :
    star (quaternionZernikeBasis n m z) = quaternionZernikeBasis n (-m) z := by
  rw [quaternionZernikeBasis_apply, ← embedComplexAlongMu_conj, Zernike.basis_conj,
    quaternionZernikeBasis_apply]

/-- Rotational equivariance
$V_{n,m}^{\mathbb{H}}(e^{i\alpha} z) = V_{n,m}^{\mathbb{H}}(z)\, \exp((m\alpha)\mu)$. -/
theorem quaternionZernikeBasis_rot (n : ℕ) (m : ℤ) (α : ℝ) (z : ℂ) :
    quaternionZernikeBasis n m (Complex.exp (Complex.I * α) * z) =
      quaternionZernikeBasis n m z * NormedSpace.exp (((m : ℝ) * α) • rgbAxisMu) := by
  rw [quaternionZernikeBasis_apply, Zernike.basis_rot, mul_comm, map_mul,
    show Complex.I * (m : ℂ) * (α : ℂ) = Complex.I * (((m : ℝ) * α : ℝ) : ℂ) by push_cast; ring,
    embedComplexAlongMu_exp_I_mul, quaternionZernikeBasis_apply]

/-- The $L^2$-normalized right-sided Quaternion Zernike Moment
$\int_{|z| \le 1} f(z)\,\overline{V_{n,m}^{\mathbb{H}}(z)}\,\mathrm{d}A(z)$. -/
@[expose] noncomputable def quaternionZernikeMoment (n : ℕ) (m : ℤ) (f : ℂ → Quaternion ℝ) :
    Quaternion ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) 1, f z * star (quaternionZernikeBasis n m z)

/-- Definitional expansion of `quaternionZernikeMoment`. -/
theorem quaternionZernikeMoment_def (n : ℕ) (m : ℤ) (f : ℂ → Quaternion ℝ) :
    quaternionZernikeMoment n m f =
      ∫ z in Metric.closedBall (0 : ℂ) 1, f z * star (quaternionZernikeBasis n m z) := rfl

/-- The unnormalized right-sided Quaternion Zernike Moment with prefactor $(n + 1) / \pi$:
$$QZ_n^m(f) = \frac{n + 1}{\pi} \iint_{|z| \le 1}
  f(z)\, R_n^m(|z|)\, e^{-\mu m \arg z}\,\mathrm{d}A(z).$$ -/
@[expose] noncomputable def quaternionZernikeMomentUnnormalized (n : ℕ) (m : ℤ)
    (f : ℂ → Quaternion ℝ) : Quaternion ℝ :=
  (((n : ℝ) + 1) / Real.pi) •
    ∫ z in Metric.closedBall (0 : ℂ) 1,
      f z * star (embedComplexAlongMu
        ((((Zernike.radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
          (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs)))

/-- Definitional expansion of `quaternionZernikeMomentUnnormalized`. -/
theorem quaternionZernikeMomentUnnormalized_def (n : ℕ) (m : ℤ) (f : ℂ → Quaternion ℝ) :
    quaternionZernikeMomentUnnormalized n m f =
      (((n : ℝ) + 1) / Real.pi) •
        ∫ z in Metric.closedBall (0 : ℂ) 1,
          f z * star (embedComplexAlongMu
            ((((Zernike.radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
              (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs))) := rfl

/-- Exact scaling relation between the unnormalized $(n + 1)/\pi$ moment and the
$L^2$-orthonormal Quaternion Zernike Moment. -/
theorem quaternionZernikeMomentUnnormalized_eq_sqrt_smul
    (n : ℕ) (m : ℤ) (f : ℂ → Quaternion ℝ) :
    quaternionZernikeMomentUnnormalized n m f =
      Real.sqrt (((n : ℝ) + 1) / Real.pi) • quaternionZernikeMoment n m f := by
  set c : ℝ := Real.sqrt (((n : ℝ) + 1) / Real.pi)
  have hint :
      quaternionZernikeMoment n m f =
        c • ∫ z in Metric.closedBall (0 : ℂ) 1,
          f z * star (embedComplexAlongMu
            ((((Zernike.radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) *
              (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs))) := by
    rw [quaternionZernikeMoment_def, ← MeasureTheory.integral_smul]
    refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
    have hsmul : ∀ (r : ℝ) (q : Quaternion ℝ), (r : Quaternion ℝ) * q = r • q :=
      fun r q ↦ by ext <;> simp
    rw [quaternionZernikeBasis_apply, Zernike.basis_apply, mul_assoc, map_mul,
      embedComplexAlongMu_ofReal, hsmul, star_real_smul, mul_smul_comm]
  rw [hint, smul_smul, Real.mul_self_sqrt (by positivity), quaternionZernikeMomentUnnormalized_def]

private lemma closedBall_zero_eq_annulus (R : ℝ) :
    Metric.closedBall (0 : ℂ) R = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} := by
  ext z; simp [dist_eq_norm]

/-- Polar integral representation of `quaternionZernikeMoment n m f` for quaternion-valued
fields continuous on the closed unit disk. -/
theorem quaternionZernikeMoment_eq_circleMap {n : ℕ} {m : ℤ} {f : ℂ → Quaternion ℝ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)) :
    quaternionZernikeMoment n m f =
      Real.sqrt (((n : ℝ) + 1) / Real.pi) •
        ∫ r in (0 : ℝ)..1,
          (r * (Zernike.radialPoly ℝ n m).eval r) •
            ∫ θ in -Real.pi..Real.pi,
              f (circleMap 0 r θ) * NormedSpace.exp ((-(m : ℝ) * θ) • rgbAxisMu) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ f z * star (quaternionZernikeBasis n m z))
      {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} := by
    rw [← closedBall_zero_eq_annulus]
    exact hf.mul (continuous_star.comp (continuous_quaternionZernikeBasis n m)).continuousOn
  rw [quaternionZernikeMoment_def, closedBall_zero_eq_annulus,
    TauCeti.integral_annulus_eq_integral_circleMap (le_rfl (a := (0 : ℝ))) zero_le_one hcont]
  set c : ℝ := Real.sqrt (((n : ℝ) + 1) / Real.pi)
  have hcongr : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      r • (∫ θ in -Real.pi..Real.pi,
        f (circleMap 0 r θ) * star (quaternionZernikeBasis n m (circleMap 0 r θ))) =
      c • ((r * (Zernike.radialPoly ℝ n m).eval r) •
        ∫ θ in -Real.pi..Real.pi,
          f (circleMap 0 r θ) * NormedSpace.exp ((-(m : ℝ) * θ) • rgbAxisMu)) := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hθ : (fun θ : ℝ ↦
          f (circleMap 0 r θ) * star (quaternionZernikeBasis n m (circleMap 0 r θ))) =
        fun θ : ℝ ↦
          (c * (Zernike.radialPoly ℝ n m).eval r) •
            (f (circleMap 0 r θ) * NormedSpace.exp ((-(m : ℝ) * θ) • rgbAxisMu)) := by
      funext θ
      rw [quaternionZernikeBasis_circleMap hr.1 θ, star_real_smul,
        star_exp_smul_rgbAxisMu, neg_mul, mul_smul_comm]
    rw [hθ, intervalIntegral.integral_smul, smul_smul, smul_smul]
    congr 1; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul]

private noncomputable def rotEquiv (α : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.exp (Complex.I * α) * z
  invFun z := Complex.exp (-Complex.I * α) * z
  left_inv z := by simp only [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
  right_inv z := by simp only [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
  map_add' z w := mul_add _ _ _
  map_smul' r z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  norm_map' z := by
    dsimp; rw [norm_mul, mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Rotational equivariance of right-sided Quaternion Zernike Moments under planar rotation
$z \mapsto e^{-i\alpha} z$. -/
theorem quaternionZernikeMoment_rot (n : ℕ) (m : ℤ) (α : ℝ) (f : ℂ → Quaternion ℝ) :
    quaternionZernikeMoment n m (fun z ↦ f (Complex.exp (-Complex.I * α) * z)) =
      quaternionZernikeMoment n m f * NormedSpace.exp ((-(m : ℝ) * α) • rgbAxisMu) := by
  let e := rotEquiv (-α)
  have hpre : e ⁻¹' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right]
  let u : Quaternion ℝ := NormedSpace.exp ((-(m : ℝ) * α) • rgbAxisMu)
  let R : Quaternion ℝ →L[ℝ] Quaternion ℝ := (ContinuousLinearMap.mul ℝ (Quaternion ℝ)).flip u
  have hset := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun w : ℂ ↦ (f w * star (quaternionZernikeBasis n m w)) * u) (Metric.closedBall (0 : ℂ) 1)
  rw [hpre] at hset
  rw [quaternionZernikeMoment_def, quaternionZernikeMoment_def]
  have hez : ∀ z : ℂ, e z = Complex.exp (-Complex.I * α) * z := fun z ↦ by simp [e, rotEquiv]
  have hcongr :
      (fun z : ℂ ↦ f (Complex.exp (-Complex.I * α) * z) * star (quaternionZernikeBasis n m z)) =
        fun z : ℂ ↦ (f (e z) * star (quaternionZernikeBasis n m (e z))) * u := by
    funext z
    have hz : z = Complex.exp (Complex.I * α) * e z := by
      rw [hez]; simp only [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
    have hcomm : u * star (quaternionZernikeBasis n m (e z)) =
        star (quaternionZernikeBasis n m (e z)) * u := by
      rw [star_quaternionZernikeBasis, quaternionZernikeBasis_apply]
      dsimp [u]
      rw [← embedComplexAlongMu_exp_I_mul, ← map_mul, mul_comm, map_mul]
    have hbas : star (quaternionZernikeBasis n m z) =
        star (quaternionZernikeBasis n m (e z)) * u := by
      conv_lhs => rw [hz]
      rw [quaternionZernikeBasis_rot, star_mul, star_exp_smul_rgbAxisMu,
        show -((m : ℝ) * α) = -(m : ℝ) * α by ring, hcomm]
    rw [hbas, hez, mul_assoc]
  rw [hcongr, hset]
  change (∫ z in Metric.closedBall (0 : ℂ) 1, R (f z * star (quaternionZernikeBasis n m z))) =
    R (∫ z in Metric.closedBall (0 : ℂ) 1, f z * star (quaternionZernikeBasis n m z))
  by_cases hint : IntegrableOn (fun z : ℂ ↦ f z * star (quaternionZernikeBasis n m z))
      (Metric.closedBall (0 : ℂ) 1)
  · exact R.integral_comp_comm hint
  · have hnot : ¬ IntegrableOn
        (fun z : ℂ ↦ R (f z * star (quaternionZernikeBasis n m z)))
        (Metric.closedBall (0 : ℂ) 1) := by
      intro hR
      let uinv : Quaternion ℝ := NormedSpace.exp (((m : ℝ) * α) • rgbAxisMu)
      let Rinv : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
        (ContinuousLinearMap.mul ℝ (Quaternion ℝ)).flip uinv
      have huu : u * uinv = 1 := by
        dsimp [u, uinv]
        rw [← exp_smul_rgbAxisMu_add]
        simp
      refine hint ((Rinv.integrable_comp hR).congr (Filter.Eventually.of_forall fun z ↦ ?_))
      change (f z * star (quaternionZernikeBasis n m z)) * u * uinv =
        f z * star (quaternionZernikeBasis n m z)
      rw [mul_assoc, huu, mul_one]
    rw [MeasureTheory.integral_undef hnot, MeasureTheory.integral_undef hint, map_zero]

/-! ### Section 3: Truncated Quaternion Reconstruction and Normalized MSE -/

/-- Truncated Quaternion Zernike reconstruction up to radial order $M$:
$$\hat{f}_M(z) = \sum_{n=0}^{M} \sum_{m=-n}^{n} c_n^m\, V_{n,m}^{\mathbb{H}}(z),$$
where terms with $n - |m|$ odd vanish automatically. -/
@[expose] noncomputable def quaternionZernikeRecon (M : ℕ) (c : ℕ → ℤ → Quaternion ℝ) (z : ℂ) :
    Quaternion ℝ :=
  ∑ n ∈ Finset.range (M + 1),
    ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      c n m * quaternionZernikeBasis n m z

/-- Unapplied definitional expansion of `quaternionZernikeRecon`. -/
theorem quaternionZernikeRecon_def (M : ℕ) (c : ℕ → ℤ → Quaternion ℝ) :
    quaternionZernikeRecon M c = fun z : ℂ ↦
      ∑ n ∈ Finset.range (M + 1),
        ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          c n m * quaternionZernikeBasis n m z := rfl

/-- Pointwise evaluation of `quaternionZernikeRecon`. -/
@[simp, grind =]
theorem quaternionZernikeRecon_apply (M : ℕ) (c : ℕ → ℤ → Quaternion ℝ) (z : ℂ) :
    quaternionZernikeRecon M c z =
      ∑ n ∈ Finset.range (M + 1),
        ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          c n m * quaternionZernikeBasis n m z := rfl

private lemma integral_quaternionZernikeBasis_mul_star (n p : ℕ) (m q : ℤ) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
        quaternionZernikeBasis p q z * star (quaternionZernikeBasis n m z)) =
      if Zernike.Admissible n m ∧ n = p ∧ m = q then 1 else 0 := by
  have hcongr : ∀ z : ℂ,
      quaternionZernikeBasis p q z * star (quaternionZernikeBasis n m z) =
        embedComplexAlongMuLI.toContinuousLinearMap
          (starRingEnd ℂ (Zernike.basis n m z) * Zernike.basis p q z) := fun z ↦ by
    rw [quaternionZernikeBasis_apply, quaternionZernikeBasis_apply, ← embedComplexAlongMu_conj,
      ← map_mul, mul_comm]
    rfl
  simp_rw [hcongr]
  have hint : IntegrableOn
      (fun z : ℂ ↦ starRingEnd ℂ (Zernike.basis n m z) * Zernike.basis p q z)
      (Metric.closedBall (0 : ℂ) 1) :=
    ((Complex.conjCLE.continuous.comp (Zernike.continuous_basis n m)).mul
      (Zernike.continuous_basis p q)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  rw [embedComplexAlongMuLI.toContinuousLinearMap.integral_comp_comm hint,
    Zernike.integral_conj_basis_mul_basis_general]
  split_ifs <;> ext <;> simp

/-- Exact finite-order moment recovery: for every admissible index $(n, m)$ with $n \le M$, the
$(n, m)$-th right-sided Quaternion Zernike Moment of `quaternionZernikeRecon M c` equals
`c n m`. -/
theorem quaternionZernikeRecon_moment_eq {M n : ℕ} {m : ℤ}
    (hnM : n ≤ M) (hnm : Zernike.Admissible n m) (c : ℕ → ℤ → Quaternion ℝ) :
    quaternionZernikeMoment n m (quaternionZernikeRecon M c) = c n m := by
  rw [quaternionZernikeMoment_def]
  have hterm_int : ∀ p ∈ Finset.range (M + 1), ∀ q ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
      IntegrableOn (fun z : ℂ ↦
        (c p q * quaternionZernikeBasis p q z) * star (quaternionZernikeBasis n m z))
        (Metric.closedBall (0 : ℂ) 1) := fun p _ q _ ↦
    ((continuous_const.mul (continuous_quaternionZernikeBasis p q)).mul
      (continuous_star.comp (continuous_quaternionZernikeBasis n m))).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1)
  have hsum : ∀ z : ℂ,
      quaternionZernikeRecon M c z * star (quaternionZernikeBasis n m z) =
        ∑ p ∈ Finset.range (M + 1),
          ∑ q ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
            (c p q * quaternionZernikeBasis p q z) * star (quaternionZernikeBasis n m z) := by
    intro z
    rw [quaternionZernikeRecon_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_mul _ _ _
  simp_rw [hsum]
  have hfin_int : ∀ (s : Finset ℤ) (g : ℤ → ℂ → Quaternion ℝ),
      (∀ q ∈ s, IntegrableOn (g q) (Metric.closedBall (0 : ℂ) 1)) →
      IntegrableOn (fun z : ℂ ↦ ∑ q ∈ s, g q z) (Metric.closedBall (0 : ℂ) 1) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' has ih =>
      simp only [Finset.sum_insert has]
      exact (hg a (Finset.mem_insert_self a s')).add
        (ih fun q hq ↦ hg q (Finset.mem_insert_of_mem hq))
  rw [MeasureTheory.integral_finsetSum _ fun p hp ↦ hfin_int _ _ (hterm_int p hp)]
  have hinner : ∀ p ∈ Finset.range (M + 1),
      (∫ z in Metric.closedBall (0 : ℂ) 1,
        ∑ q ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
          (c p q * quaternionZernikeBasis p q z) * star (quaternionZernikeBasis n m z)) =
      if p = n then c n m else 0 := by
    intro p hp
    rw [MeasureTheory.integral_finsetSum _ fun q hq ↦ hterm_int p hp q hq]
    have hq_term : ∀ q ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          (c p q * quaternionZernikeBasis p q z) * star (quaternionZernikeBasis n m z)) =
        if p = n ∧ q = m then c n m else 0 := by
      intro q _
      let L : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
        ContinuousLinearMap.mul ℝ (Quaternion ℝ) (c p q)
      have hint_pq : IntegrableOn
          (fun z : ℂ ↦ quaternionZernikeBasis p q z * star (quaternionZernikeBasis n m z))
          (Metric.closedBall (0 : ℂ) 1) :=
        ((continuous_quaternionZernikeBasis p q).mul
          (continuous_star.comp (continuous_quaternionZernikeBasis n m))).continuousOn
          |>.integrableOn_compact (isCompact_closedBall 0 1)
      have hL : (∫ z in Metric.closedBall (0 : ℂ) 1,
          (c p q * quaternionZernikeBasis p q z) * star (quaternionZernikeBasis n m z)) =
          c p q * ∫ z in Metric.closedBall (0 : ℂ) 1,
            quaternionZernikeBasis p q z * star (quaternionZernikeBasis n m z) := by
        simpa [L, mul_assoc] using L.integral_comp_comm hint_pq
      rw [hL, integral_quaternionZernikeBasis_mul_star]
      by_cases hpq : p = n ∧ q = m
      · obtain ⟨rfl, rfl⟩ := hpq
        simp only [hnm, and_self, ↓reduceIte, mul_one]
      · have hnot : ¬ (Zernike.Admissible n m ∧ n = p ∧ m = q) := by
          rintro ⟨_, rfl, rfl⟩; exact hpq ⟨rfl, rfl⟩
        simp only [hnot, hpq, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hq_term]
    by_cases hpn : p = n
    · subst hpn
      have hm_mem : m ∈ Finset.Icc (-(p : ℤ)) (p : ℤ) := by
        rw [Finset.mem_Icc]; have := hnm.1; omega
      rw [Finset.sum_eq_single m]
      · simp
      · intro q _ hqm
        simp only [true_and, hqm, ↓reduceIte]
      · intro hnot; exact False.elim (hnot hm_mem)
    · simp [hpn]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_eq_single n]
  · simp
  · intro p _ hpn; simp [hpn]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hnM)))

private lemma integral_closedBall_one :
    (∫ _z in Metric.closedBall (0 : ℂ) 1, (1 : ℝ)) = Real.pi := by
  rw [closedBall_zero_eq_annulus,
    TauCeti.integral_annulus_eq_integral_circleMap (le_rfl (a := (0 : ℝ))) zero_le_one
      continuousOn_const]
  simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, mul_one,
    intervalIntegral.integral_mul_const, integral_id]
  norm_num; ring

/-- Inserting the unnormalized $(n + 1)/\pi$ moments directly into the $\sqrt{(n + 1)/\pi}$-scaled
reconstruction formula without normalizing the extra factor rescales the constant pure-red image
$f(z) = i$ by $(\sqrt{\pi})^{-1} \ne 1$. -/
theorem quaternionZernikeRecon_unnormalized_const_imI (z : ℂ) :
    quaternionZernikeRecon 0
        (fun n m ↦ quaternionZernikeMomentUnnormalized n m (fun _ ↦ rgbPureQuaternion 1 0 0))
        z =
      (Real.sqrt Real.pi)⁻¹ • rgbPureQuaternion 1 0 0 ∧
    quaternionZernikeRecon 0
        (fun n m ↦ quaternionZernikeMomentUnnormalized n m (fun _ ↦ rgbPureQuaternion 1 0 0))
        z ≠
      rgbPureQuaternion 1 0 0 := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hbasis00 : ∀ w : ℂ,
      quaternionZernikeBasis 0 0 w = (((Real.sqrt Real.pi)⁻¹ : ℝ) : Quaternion ℝ) := fun w ↦ by
    rw [quaternionZernikeBasis_apply, Zernike.basis_zero_zero, Real.sqrt_inv,
      embedComplexAlongMu_ofReal]
  have hmul_real : ∀ (r : ℝ) (q : Quaternion ℝ), q * (r : Quaternion ℝ) = r • q := fun r q ↦ by
    ext <;> simp [mul_comm]
  have hmom00 :
      quaternionZernikeMoment 0 0 (fun _ ↦ rgbPureQuaternion 1 0 0) =
        Real.sqrt Real.pi • rgbPureQuaternion 1 0 0 := by
    rw [quaternionZernikeMoment_def]
    have hconst : ∀ w : ℂ,
        rgbPureQuaternion 1 0 0 * star (quaternionZernikeBasis 0 0 w) =
          (Real.sqrt Real.pi)⁻¹ • rgbPureQuaternion 1 0 0 := fun w ↦ by
      rw [hbasis00, show star (((Real.sqrt Real.pi)⁻¹ : ℝ) : Quaternion ℝ) =
          (((Real.sqrt Real.pi)⁻¹ : ℝ) : Quaternion ℝ) by ext <;> simp, hmul_real]
    have hvol : (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) 1) = Real.pi := by
      simpa [MeasureTheory.setIntegral_const] using integral_closedBall_one
    simp_rw [hconst]
    rw [MeasureTheory.setIntegral_const, hvol, smul_smul]
    congr 1
    calc Real.pi * (Real.sqrt Real.pi)⁻¹
        = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt Real.pi)⁻¹ := by
            rw [Real.mul_self_sqrt Real.pi_pos.le]
      _ = Real.sqrt Real.pi := by rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
  have hunnorm00 :
      quaternionZernikeMomentUnnormalized 0 0 (fun _ ↦ rgbPureQuaternion 1 0 0) =
        rgbPureQuaternion 1 0 0 := by
    rw [quaternionZernikeMomentUnnormalized_eq_sqrt_smul, hmom00]
    norm_num [Real.sqrt_inv, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne']
  have hrecon :
      quaternionZernikeRecon 0
          (fun n m ↦ quaternionZernikeMomentUnnormalized n m (fun _ ↦ rgbPureQuaternion 1 0 0))
          z =
        (Real.sqrt Real.pi)⁻¹ • rgbPureQuaternion 1 0 0 := by
    rw [quaternionZernikeRecon_apply, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, hunnorm00, hbasis00,
      hmul_real]
  refine ⟨hrecon, ?_⟩
  rw [hrecon]
  intro heq
  have himI := congrArg QuaternionAlgebra.imI heq
  change (Real.sqrt Real.pi)⁻¹ * (1 : ℝ) = (1 : ℝ) at himI
  have hsqrt_gt : 1 < Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  have hinv_lt : (Real.sqrt Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
  linarith

/-- Discrete normalized mean-square error $\epsilon^2$ between a reference quaternion image $I_0$
and a reconstructed image $I_c$ on a finite pixel grid $\iota$. -/
@[expose] noncomputable def quaternionNormalizedMSE {ι : Type*} [Fintype ι]
    (I₀ Ic : ι → Quaternion ℝ) : ℝ :=
  (∑ p : ι, ‖I₀ p - Ic p‖ ^ 2) / (∑ p : ι, ‖I₀ p‖ ^ 2)

/-- Unapplied definitional expansion of `quaternionNormalizedMSE`. -/
theorem quaternionNormalizedMSE_def {ι : Type*} [Fintype ι] :
    quaternionNormalizedMSE (ι := ι) =
      fun I₀ Ic ↦ (∑ p : ι, ‖I₀ p - Ic p‖ ^ 2) / (∑ p : ι, ‖I₀ p‖ ^ 2) := rfl

/-- Pointwise evaluation of `quaternionNormalizedMSE`. -/
@[simp, grind =]
theorem quaternionNormalizedMSE_apply {ι : Type*} [Fintype ι]
    (I₀ Ic : ι → Quaternion ℝ) :
    quaternionNormalizedMSE I₀ Ic =
      (∑ p : ι, ‖I₀ p - Ic p‖ ^ 2) / (∑ p : ι, ‖I₀ p‖ ^ 2) := rfl

/-- Nonnegativity of `quaternionNormalizedMSE`. -/
theorem quaternionNormalizedMSE_nonneg {ι : Type*} [Fintype ι]
    (I₀ Ic : ι → Quaternion ℝ) :
    0 ≤ quaternionNormalizedMSE I₀ Ic :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero reconstruction error when $I_c = I_0$. -/
@[grind =]
theorem quaternionNormalizedMSE_self {ι : Type*} [Fintype ι]
    (I₀ : ι → Quaternion ℝ) :
    quaternionNormalizedMSE I₀ I₀ = 0 := by
  simp [quaternionNormalizedMSE_apply]

/-- For any nonzero reference quaternion image $I_0$, `quaternionNormalizedMSE I₀ Ic = 0` holds
if and only if $I_c = I_0$ pixelwise. -/
theorem quaternionNormalizedMSE_eq_zero_iff {ι : Type*} [Fintype ι]
    {I₀ Ic : ι → Quaternion ℝ} (hI₀ : ∃ p : ι, I₀ p ≠ 0) :
    quaternionNormalizedMSE I₀ Ic = 0 ↔ Ic = I₀ := by
  obtain ⟨p₀, hp₀⟩ := hI₀
  have hden_pos : 0 < ∑ p : ι, ‖I₀ p‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨p₀, Finset.mem_univ p₀, sq_pos_of_pos (norm_pos_iff.mpr hp₀)⟩
  rw [quaternionNormalizedMSE_apply, div_eq_zero_iff]
  simp only [hden_pos.ne', or_false, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun p ↦ (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (h p (Finset.mem_univ p))))).symm, by rintro rfl p _; simp⟩


end Papers.arxiv_2607_11158
