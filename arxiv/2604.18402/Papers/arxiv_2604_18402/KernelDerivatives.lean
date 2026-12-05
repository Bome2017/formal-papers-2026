module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, Houman Owhadi, "Adaptive Kernel Selection for
Kernelized Diffusion Maps", arXiv:2604.18402 (v1), https://arxiv.org/abs/2604.18402v1, published in
Physica A: Statistical Mechanics and its Applications 700 (2026) 131853,
https://doi.org/10.1016/j.physa.2026.131853. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gaussian Kernel Derivatives and Infinitesimal Generator Actions

This module formalizes under standard Lean axioms the differential calculus of isotropic and
diagonal anisotropic Gaussian kernels and the explicit action of diffusion, Ornstein–Uhlenbeck,
and one-dimensional overdamped Langevin generators on Gaussian kernels from Section 2.4 and
Appendix D of Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, and Houman Owhadi,
*"Adaptive Kernel Selection for Kernelized Diffusion Maps"* (`arXiv:2604.18402v1`).

## Main declarations

- **Coordinate partial derivatives and Laplacian**:
  `KernelizedDiffusionMaps.partialCoord`, `KernelizedDiffusionMaps.secondPartialCoord`,
  `KernelizedDiffusionMaps.laplacian` (with `_def` unfolding lemmas).
- **Isotropic Gaussian kernel (`\ref{app:isotropic-gaussian}`)**:
  `KernelizedDiffusionMaps.isoGaussianKernel`, `KernelizedDiffusionMaps.isoGaussianKernel_symm`,
  `KernelizedDiffusionMaps.isoGaussianKernel_pos`, `KernelizedDiffusionMaps.isoGaussianKernel_self`,
  `KernelizedDiffusionMaps.isoGaussianKernel_le_one`,
  `KernelizedDiffusionMaps.isoGaussianKernel_sub_comm`,
  `KernelizedDiffusionMaps.hasFDerivAt_isoGaussianKernel`,
  `KernelizedDiffusionMaps.fderiv_isoGaussianKernel`,
  `KernelizedDiffusionMaps.partialCoord_isoGaussianKernel`,
  `KernelizedDiffusionMaps.secondPartialCoord_isoGaussianKernel_diag`,
  `KernelizedDiffusionMaps.laplacian_isoGaussianKernel`.
- **Diagonal anisotropic Gaussian kernel (`\ref{app:anisotropic-gaussian}`)**:
  `KernelizedDiffusionMaps.anisoGaussianKernel`,
  `KernelizedDiffusionMaps.anisoGaussianKernel_symm`,
  `KernelizedDiffusionMaps.anisoGaussianKernel_pos`,
  `KernelizedDiffusionMaps.anisoGaussianKernel_self`,
  `KernelizedDiffusionMaps.anisoGaussianKernel_le_one`,
  `KernelizedDiffusionMaps.anisoGaussianKernel_const_eq_isoGaussianKernel`,
  `KernelizedDiffusionMaps.anisoGaussianKernel_const`,
  `KernelizedDiffusionMaps.hasFDerivAt_anisoGaussianKernel`,
  `KernelizedDiffusionMaps.fderiv_anisoGaussianKernel`,
  `KernelizedDiffusionMaps.partialCoord_anisoGaussianKernel`,
  `KernelizedDiffusionMaps.secondPartialCoord_anisoGaussianKernel_diag`,
  `KernelizedDiffusionMaps.laplacian_anisoGaussianKernel`,
  `KernelizedDiffusionMaps.aniso2DParams`,
  `KernelizedDiffusionMaps.laplacian_anisoGaussianKernel_twoD`.
- **Diffusion, Ornstein–Uhlenbeck, and 1D Langevin generators (`\eqref{eq:generator}`,
  `\ref{app:generator-on-kernels}`)**:
  `KernelizedDiffusionMaps.diffusionGenerator`, `KernelizedDiffusionMaps.ouGenerator`,
  `KernelizedDiffusionMaps.ouGenerator_eq_diffusionGenerator`,
  `KernelizedDiffusionMaps.ouGenerator_anisoGaussianKernel`,
  `KernelizedDiffusionMaps.ouGenerator_isoGaussianKernel`,
  `KernelizedDiffusionMaps.gaussian1D`, `KernelizedDiffusionMaps.gaussian1D_le_one`,
  `KernelizedDiffusionMaps.langevin1DGenerator`,
  `KernelizedDiffusionMaps.hasDerivAt_gaussian1D`, `KernelizedDiffusionMaps.deriv_gaussian1D`,
  `KernelizedDiffusionMaps.secondDeriv_gaussian1D`,
  `KernelizedDiffusionMaps.langevin1DGenerator_gaussian1D`.

## Source correspondence

In `main_19042026.tex` (`arXiv:2604.18402v1`):

- Section 2.4 (`\eqref{eq:generator}`, lines 311–335):
  `KernelizedDiffusionMaps.diffusionGenerator`.
- Appendix D.1 (`\ref{app:isotropic-gaussian}`, `\eqref{eq:app_grad_iso}`–`\eqref{eq:app_lap_iso}`,
  lines 1494–1505): `KernelizedDiffusionMaps.isoGaussianKernel`,
  `KernelizedDiffusionMaps.hasFDerivAt_isoGaussianKernel`,
  `KernelizedDiffusionMaps.fderiv_isoGaussianKernel`,
  `KernelizedDiffusionMaps.partialCoord_isoGaussianKernel`,
  `KernelizedDiffusionMaps.secondPartialCoord_isoGaussianKernel_diag`,
  `KernelizedDiffusionMaps.laplacian_isoGaussianKernel`.
- Appendix D.2 (`\ref{app:anisotropic-gaussian}`,
  `\eqref{eq:app_grad_aniso}`–`\eqref{eq:app_lap_aniso}`, lines 1507–1519):
  `KernelizedDiffusionMaps.anisoGaussianKernel`,
  `KernelizedDiffusionMaps.hasFDerivAt_anisoGaussianKernel`,
  `KernelizedDiffusionMaps.fderiv_anisoGaussianKernel`,
  `KernelizedDiffusionMaps.partialCoord_anisoGaussianKernel`,
  `KernelizedDiffusionMaps.secondPartialCoord_anisoGaussianKernel_diag`,
  `KernelizedDiffusionMaps.laplacian_anisoGaussianKernel`,
  `KernelizedDiffusionMaps.aniso2DParams`,
  `KernelizedDiffusionMaps.laplacian_anisoGaussianKernel_twoD`.
- Appendix D.3 (`\ref{app:generator-on-kernels}`, `\eqref{eq:app_ou_generator_kernel}`,
  lines 1520–1553): `KernelizedDiffusionMaps.ouGenerator`,
  `KernelizedDiffusionMaps.ouGenerator_eq_diffusionGenerator`,
  `KernelizedDiffusionMaps.ouGenerator_anisoGaussianKernel`,
  `KernelizedDiffusionMaps.ouGenerator_isoGaussianKernel`,
  `KernelizedDiffusionMaps.gaussian1D`, `KernelizedDiffusionMaps.langevin1DGenerator`,
  `KernelizedDiffusionMaps.deriv_gaussian1D`, `KernelizedDiffusionMaps.secondDeriv_gaussian1D`,
  `KernelizedDiffusionMaps.langevin1DGenerator_gaussian1D`.

## Formalization Notes

None.
-/

@[expose] public section

namespace KernelizedDiffusionMaps

/-! ### Coordinate partial derivatives and Laplacian -/

/-- First coordinate partial derivative $\partial_{x_j} f(x)$ of a scalar function
$f : \mathbb{R}^d \to \mathbb{R}$, defined via the Fréchet derivative evaluated on the $j$-th
standard basis vector. -/
noncomputable def partialCoord {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- Definitional formula for `KernelizedDiffusionMaps.partialCoord`. -/
theorem partialCoord_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    partialCoord f x j = fderiv ℝ f x (EuclideanSpace.single j 1) :=
  rfl

/-- Second coordinate partial derivative $\partial_{x_j x_l}^2 f(x)$ obtained by differentiating
$y \mapsto \partial_{x_l} f(y)$ along coordinate $j$. -/
noncomputable def secondPartialCoord {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j l : Fin d) : ℝ :=
  partialCoord (fun y ↦ partialCoord f y l) x j

/-- Definitional formula for `KernelizedDiffusionMaps.secondPartialCoord`. -/
theorem secondPartialCoord_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j l : Fin d) :
    secondPartialCoord f x j l = partialCoord (fun y ↦ partialCoord f y l) x j :=
  rfl

/-- Euclidean Laplacian $\Delta f(x) = \sum_{j=1}^d \partial_{x_j x_j}^2 f(x)$. -/
noncomputable def laplacian {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, secondPartialCoord f x j j

/-- Definitional formula for `KernelizedDiffusionMaps.laplacian`. -/
theorem laplacian_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    laplacian f x = ∑ j : Fin d, secondPartialCoord f x j j :=
  rfl

/-! ### Private calculus helpers on `EuclideanSpace ℝ (Fin d)` -/

private lemma innerSL_single_apply {d : ℕ} (j : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) y = y.ofLp j := by
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp

private lemma hasFDerivAt_coord {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j)
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x := by
  have h := (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt (x := x)
  have hfn : (⇑(innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j :=
    funext (innerSL_single_apply j)
  rw [hfn] at h
  exact h

private lemma secondPartialCoord_diag_of_partialCoord {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → ℝ} {k' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {c : ℝ} {x z : EuclideanSpace ℝ (Fin d)} {j : Fin d}
    (hk : HasFDerivAt k k' x)
    (hk'_single : k' (EuclideanSpace.single j 1) = -((x.ofLp j - z.ofLp j) / c) * k x)
    (hpartial : ∀ y, partialCoord k y j = -((y.ofLp j - z.ofLp j) / c) * k y) :
    secondPartialCoord k x j j =
      ((x.ofLp j - z.ofLp j) ^ 2 / c ^ 2 - 1 / c) * k x := by
  have hf_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (-(1 / c)) * (y.ofLp j - z.ofLp j)) =
      fun y ↦ -((y.ofLp j - z.ofLp j) / c) := by
    ext y
    ring
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -((y.ofLp j - z.ofLp j) / c))
      ((-(1 / c)) • innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x := by
    have h1 := ((hasFDerivAt_coord x j).sub_const (z.ofLp j)).const_mul (-(1 / c))
    rw [hf_eq] at h1
    exact h1
  have hprod := hf.mul hk
  have hfun : (fun y ↦ partialCoord k y j) =
      fun y ↦ (-((y.ofLp j - z.ofLp j) / c)) * k y :=
    funext hpartial
  rw [secondPartialCoord_def, partialCoord_def, hfun]
  change (fderiv ℝ ((fun y ↦ -((y.ofLp j - z.ofLp j) / c)) * k) x)
    (EuclideanSpace.single j 1) = _
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hk'_single, innerSL_single_apply]
  have hsingle : (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp j = 1 := by
    simp [EuclideanSpace.single]
  rw [hsingle]
  ring

/-! ### Isotropic Gaussian kernel (`\ref{app:isotropic-gaussian}`) -/

/-- Isotropic Gaussian kernel $k(x, z) = \exp(-\|x - z\|^2 / (2\sigma^2))$ on $\mathbb{R}^d$. -/
noncomputable def isoGaussianKernel {d : ℕ} (σ : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - z‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional formula for `KernelizedDiffusionMaps.isoGaussianKernel`. -/
theorem isoGaussianKernel_def {d : ℕ} (σ : ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    isoGaussianKernel σ x z = Real.exp (-‖x - z‖ ^ 2 / (2 * σ ^ 2)) :=
  rfl

/-- Symmetry of the isotropic Gaussian kernel: $k(x, z) = k(z, x)$. -/
theorem isoGaussianKernel_symm {d : ℕ} (σ : ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    isoGaussianKernel σ x z = isoGaussianKernel σ z x := by
  rw [isoGaussianKernel_def, isoGaussianKernel_def, norm_sub_rev]

/-- Strict positivity of the isotropic Gaussian kernel: $0 < k(x, z)$. -/
theorem isoGaussianKernel_pos {d : ℕ} (σ : ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    0 < isoGaussianKernel σ x z :=
  Real.exp_pos _

/-- Diagonal evaluation of the isotropic Gaussian kernel: $k(x, x) = 1$. -/
@[simp]
theorem isoGaussianKernel_self {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isoGaussianKernel σ x x = 1 := by
  rw [isoGaussianKernel_def]
  simp

/-- Upper bound $k(x, z) \le 1$ for the isotropic Gaussian kernel when $\sigma \ne 0$. -/
theorem isoGaussianKernel_le_one {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) :
    isoGaussianKernel σ x z ≤ 1 := by
  rw [isoGaussianKernel_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (le_of_lt (mul_pos two_pos (sq_pos_of_ne_zero hσ)))

/-- Subtraction-commutativity of the isotropic Gaussian kernel:
$k(x - y, z) = k(x - z, y)$. -/
theorem isoGaussianKernel_sub_comm {d : ℕ} (σ : ℝ)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    isoGaussianKernel σ (x - y) z = isoGaussianKernel σ (x - z) y := by
  have hvec : x - y - z = x - z - y := by abel
  rw [isoGaussianKernel_def, isoGaussianKernel_def, hvec]

/-- Fréchet derivative of $x \mapsto k(x, z)$ for the isotropic Gaussian kernel
(`\eqref{eq:app_grad_iso}`). -/
theorem hasFDerivAt_isoGaussianKernel {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ isoGaussianKernel σ y z)
      (-(isoGaussianKernel σ x z / σ ^ 2) • innerSL ℝ (x - z)) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - z)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const z
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - z‖ ^ 2)
      (2 • innerSL ℝ (x - z)) x := by
    have h := hsub.norm_sq
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have hexp1d : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / (2 * σ ^ 2)))
      (Real.exp (-‖x - z‖ ^ 2 / (2 * σ ^ 2)) * ((-1) / (2 * σ ^ 2))) (‖x - z‖ ^ 2) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t / (2 * σ ^ 2))
        ((-1) / (2 * σ ^ 2)) (‖x - z‖ ^ 2) :=
      (hasDerivAt_id (‖x - z‖ ^ 2)).neg.div_const (2 * σ ^ 2)
    exact (Real.hasDerivAt_exp _).comp (‖x - z‖ ^ 2) hlin
  have hcomp := hexp1d.comp_hasFDerivAt x hsq
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have h2σ2 : 2 * σ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hσ2
  have hcoeff : Real.exp (-‖x - z‖ ^ 2 / (2 * σ ^ 2)) * ((-1) / (2 * σ ^ 2)) * 2 =
      -(isoGaussianKernel σ x z / σ ^ 2) := by
    rw [← isoGaussianKernel_def]
    have hmul : isoGaussianKernel σ x z * ((-1) / (2 * σ ^ 2)) * 2 =
        (-(isoGaussianKernel σ x z * 2)) / (2 * σ ^ 2) := by
      ring
    rw [hmul, ← neg_div, div_eq_div_iff h2σ2 hσ2]
    ring
  have hmap : (Real.exp (-‖x - z‖ ^ 2 / (2 * σ ^ 2)) * ((-1) / (2 * σ ^ 2))) •
      (2 • innerSL ℝ (x - z)) =
      -(isoGaussianKernel σ x z / σ ^ 2) • innerSL ℝ (x - z) := by
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← mul_assoc, hcoeff]
  rw [hmap] at hcomp
  exact hcomp

/-- Explicit formula for `fderiv ℝ (fun y ↦ isoGaussianKernel σ y z) x`. -/
theorem fderiv_isoGaussianKernel {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ isoGaussianKernel σ y z) x =
      -(isoGaussianKernel σ x z / σ ^ 2) • innerSL ℝ (x - z) :=
  (hasFDerivAt_isoGaussianKernel hσ x z).fderiv

/-- Coordinate partial derivative $\partial_{x_j} k(x, z) = -\frac{x_j - z_j}{\sigma^2} k(x, z)$
of the isotropic Gaussian kernel. -/
theorem partialCoord_isoGaussianKernel {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    partialCoord (fun y ↦ isoGaussianKernel σ y z) x j =
      -((x.ofLp j - z.ofLp j) / σ ^ 2) * isoGaussianKernel σ x z := by
  rw [partialCoord_def, fderiv_isoGaussianKernel hσ x z]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, PiLp.sub_apply]
  ring

/-- Diagonal second partial derivative
$\partial_{x_j x_j}^2 k(x, z) = \left(\frac{(x_j - z_j)^2}{\sigma^4} - \frac{1}{\sigma^2}\right)
k(x, z)$ of the isotropic Gaussian kernel. -/
theorem secondPartialCoord_isoGaussianKernel_diag {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    secondPartialCoord (fun y ↦ isoGaussianKernel σ y z) x j j =
      ((x.ofLp j - z.ofLp j) ^ 2 / σ ^ 4 - 1 / σ ^ 2) * isoGaussianKernel σ x z := by
  have hk'_single : (-(isoGaussianKernel σ x z / σ ^ 2) • innerSL ℝ (x - z))
      (EuclideanSpace.single j 1) =
      -((x.ofLp j - z.ofLp j) / σ ^ 2) * isoGaussianKernel σ x z := by
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, PiLp.sub_apply]
    ring
  have h := secondPartialCoord_diag_of_partialCoord (hasFDerivAt_isoGaussianKernel hσ x z)
    hk'_single (fun y ↦ partialCoord_isoGaussianKernel hσ y z j)
  have hpow : (σ ^ 2) ^ 2 = σ ^ 4 := by ring
  simpa only [hpow] using h

/-- Laplacian
$\Delta_x k(x, z) = \left(\frac{\|x - z\|^2}{\sigma^4} - \frac{d}{\sigma^2}\right) k(x, z)$
of the isotropic Gaussian kernel (`\eqref{eq:app_lap_iso}`). -/
theorem laplacian_isoGaussianKernel {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun y ↦ isoGaussianKernel σ y z) x =
      (‖x - z‖ ^ 2 / σ ^ 4 - (d : ℝ) / σ ^ 2) * isoGaussianKernel σ x z := by
  rw [laplacian_def,
    Finset.sum_congr rfl fun j _ ↦ secondPartialCoord_isoGaussianKernel_diag hσ x z j,
    ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hnorm : ∑ j : Fin d, (x.ofLp j - z.ofLp j) ^ 2 = ‖x - z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hnorm]
  simp [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]

/-! ### Diagonal anisotropic Gaussian kernel (`\ref{app:anisotropic-gaussian}`) -/

/-- Diagonal anisotropic Gaussian kernel
$k(x, z) = \exp\!\left(-\frac{1}{2} \sum_{j=1}^d \frac{(x_j - z_j)^2}{\sigma_j^2}\right)$
with coordinate bandwidths $\sigma = (\sigma_1, \dots, \sigma_d)$. -/
noncomputable def anisoGaussianKernel {d : ℕ} (σ : Fin d → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(1 / 2) * ∑ j : Fin d, (x.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 2)

/-- Definitional formula for `KernelizedDiffusionMaps.anisoGaussianKernel`. -/
theorem anisoGaussianKernel_def {d : ℕ} (σ : Fin d → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    anisoGaussianKernel σ x z =
      Real.exp (-(1 / 2) * ∑ j : Fin d, (x.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 2) :=
  rfl

/-- Symmetry of the diagonal anisotropic Gaussian kernel: $k(x, z) = k(z, x)$. -/
theorem anisoGaussianKernel_symm {d : ℕ} (σ : Fin d → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    anisoGaussianKernel σ x z = anisoGaussianKernel σ z x := by
  rw [anisoGaussianKernel_def, anisoGaussianKernel_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : (x.ofLp j - z.ofLp j) ^ 2 = (z.ofLp j - x.ofLp j) ^ 2 := by ring
  rw [hsq]

/-- Strict positivity of the diagonal anisotropic Gaussian kernel: $0 < k(x, z)$. -/
theorem anisoGaussianKernel_pos {d : ℕ} (σ : Fin d → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    0 < anisoGaussianKernel σ x z :=
  Real.exp_pos _

/-- Diagonal evaluation of the diagonal anisotropic Gaussian kernel: $k(x, x) = 1$. -/
@[simp]
theorem anisoGaussianKernel_self {d : ℕ} (σ : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    anisoGaussianKernel σ x x = 1 := by
  rw [anisoGaussianKernel_def]
  simp

/-- Upper bound $k(x, z) \le 1$ for the diagonal anisotropic Gaussian kernel when $\sigma_j \ne 0$
for all $j$. -/
theorem anisoGaussianKernel_le_one {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) :
    anisoGaussianKernel σ x z ≤ 1 := by
  rw [anisoGaussianKernel_def, Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ j : Fin d, (x.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (le_of_lt (sq_pos_of_ne_zero (hσ j)))
  linarith

/-- Reduction of the diagonal anisotropic Gaussian kernel to the isotropic Gaussian kernel when
all coordinate bandwidths equal $\sigma_0$. -/
theorem anisoGaussianKernel_const_eq_isoGaussianKernel {d : ℕ} {σ : Fin d → ℝ} {σ₀ : ℝ}
    (hσ : ∀ j, σ j = σ₀) (x z : EuclideanSpace ℝ (Fin d)) :
    anisoGaussianKernel σ x z = isoGaussianKernel σ₀ x z := by
  rw [anisoGaussianKernel_def, isoGaussianKernel_def]
  have hsum : (∑ j : Fin d, (x.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 2) =
      ‖x - z‖ ^ 2 / σ₀ ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hσ j], ← Finset.sum_div,
      EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hsum]
  ring_nf

/-- Specialization of `anisoGaussianKernel_const_eq_isoGaussianKernel` to the constant bandwidth
function `fun _ ↦ σ₀`. -/
@[simp]
theorem anisoGaussianKernel_const {d : ℕ} (σ₀ : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    anisoGaussianKernel (fun _ ↦ σ₀) x z = isoGaussianKernel σ₀ x z :=
  anisoGaussianKernel_const_eq_isoGaussianKernel (fun _ ↦ rfl) x z

/-- Fréchet derivative of $x \mapsto k(x, z)$ for the diagonal anisotropic Gaussian kernel. -/
theorem hasFDerivAt_anisoGaussianKernel {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ anisoGaussianKernel σ y z)
      (∑ j : Fin d,
        (-((x.ofLp j - z.ofLp j) / (σ j) ^ 2) * anisoGaussianKernel σ x z) •
          innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 2)
        (((1 / (σ j) ^ 2) * (2 * (x.ofLp j - z.ofLp j))) •
          innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x := by
    intro j _
    have hpow := (hasDerivAt_pow 2 (x.ofLp j - z.ofLp j)).comp_hasFDerivAt x
      ((hasFDerivAt_coord x j).sub_const (z.ofLp j))
    have hpow_d : (((2 : ℕ) : ℝ) * (x.ofLp j - z.ofLp j) ^ (2 - 1)) •
        innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) =
        (2 * (x.ofLp j - z.ofLp j)) • innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) := by
      norm_num
    rw [hpow_d] at hpow
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp j - z.ofLp j) ^ 2) _ x at hpow
    have hdiv := hpow.const_mul (1 / (σ j) ^ 2)
    rw [smul_smul] at hdiv
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        (1 / (σ j) ^ 2) * (y.ofLp j - z.ofLp j) ^ 2) =
        fun y ↦ (y.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 2 := by
      ext y
      ring
    rw [hfun] at hdiv
    exact hdiv
  have hsum := HasFDerivAt.sum hterm
  have hsum_fn : (∑ j : Fin d,
      fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 2) =
      fun y ↦ ∑ j : Fin d, (y.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 2 := by
    ext y
    simp
  rw [hsum_fn] at hsum
  have hquad := hsum.const_mul (-(1 / 2 : ℝ))
  have hexp := (Real.hasDerivAt_exp
    (-(1 / 2) * ∑ j : Fin d, (x.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 2)).comp_hasFDerivAt x hquad
  have hmap : Real.exp (-(1 / 2) * ∑ j : Fin d, (x.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 2) •
      ((-(1 / 2 : ℝ)) • ∑ j : Fin d, (((1 / (σ j) ^ 2) * (2 * (x.ofLp j - z.ofLp j))) •
        innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))) =
      ∑ j : Fin d, (-((x.ofLp j - z.ofLp j) / (σ j) ^ 2) * anisoGaussianKernel σ x z) •
        innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) := by
    rw [← anisoGaussianKernel_def, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    have hσj : (σ j) ^ 2 ≠ 0 := pow_ne_zero 2 (hσ j)
    have h2σj : 2 * (σ j) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hσj
    have hscal : anisoGaussianKernel σ x z * (-(1 / 2)) *
        (1 / (σ j) ^ 2 * (2 * (x.ofLp j - z.ofLp j))) =
        (-((x.ofLp j - z.ofLp j) * 2) / (2 * (σ j) ^ 2)) * anisoGaussianKernel σ x z := by
      ring
    rw [hscal]
    congr 1
    rw [← neg_div, div_eq_div_iff h2σj hσj]
    ring
  rw [hmap] at hexp
  exact hexp

/-- Explicit formula for `fderiv ℝ (fun y ↦ anisoGaussianKernel σ y z) x`. -/
theorem fderiv_anisoGaussianKernel {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ anisoGaussianKernel σ y z) x =
      ∑ j : Fin d,
        (-((x.ofLp j - z.ofLp j) / (σ j) ^ 2) * anisoGaussianKernel σ x z) •
          innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) :=
  (hasFDerivAt_anisoGaussianKernel hσ x z).fderiv

/-- Coordinate partial derivative
$\partial_{x_j} k(x, z) = -\frac{x_j - z_j}{\sigma_j^2} k(x, z)$
of the diagonal anisotropic Gaussian kernel (`\eqref{eq:app_grad_aniso}`). -/
theorem partialCoord_anisoGaussianKernel {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    partialCoord (fun y ↦ anisoGaussianKernel σ y z) x j =
      -((x.ofLp j - z.ofLp j) / (σ j) ^ 2) * anisoGaussianKernel σ x z := by
  rw [partialCoord_def, fderiv_anisoGaussianKernel hσ x z, sum_apply]
  have hsingle : ∀ l : Fin d,
      ((-((x.ofLp l - z.ofLp l) / (σ l) ^ 2) * anisoGaussianKernel σ x z) •
        innerSL ℝ (EuclideanSpace.single l (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ)) =
      if l = j then
        -((x.ofLp j - z.ofLp j) / (σ j) ^ 2) * anisoGaussianKernel σ x z
      else (0 : ℝ) := by
    intro l
    rw [smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_left l (1 : ℝ) (EuclideanSpace.single j (1 : ℝ))]
    simp only [map_one, one_mul, PiLp.single_apply]
    split_ifs with hlj
    · subst hlj
      ring
    · ring
  simp_rw [hsingle]
  simp

/-- Diagonal second partial derivative
$\partial_{x_j x_j}^2 k(x, z) = \left(\frac{(x_j - z_j)^2}{\sigma_j^4} - \frac{1}{\sigma_j^2}\right)
k(x, z)$ of the diagonal anisotropic Gaussian kernel. -/
theorem secondPartialCoord_anisoGaussianKernel_diag {d : ℕ} {σ : Fin d → ℝ}
    (hσ : ∀ j, σ j ≠ 0) (x z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    secondPartialCoord (fun y ↦ anisoGaussianKernel σ y z) x j j =
      ((x.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 4 - 1 / (σ j) ^ 2) *
        anisoGaussianKernel σ x z := by
  have hk'_single :
      (∑ l : Fin d,
        (-((x.ofLp l - z.ofLp l) / (σ l) ^ 2) * anisoGaussianKernel σ x z) •
          innerSL ℝ (EuclideanSpace.single l (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ)) =
      -((x.ofLp j - z.ofLp j) / (σ j) ^ 2) * anisoGaussianKernel σ x z := by
    rw [← fderiv_anisoGaussianKernel hσ x z, ← partialCoord_def]
    exact partialCoord_anisoGaussianKernel hσ x z j
  have h := secondPartialCoord_diag_of_partialCoord (hasFDerivAt_anisoGaussianKernel hσ x z)
    hk'_single (fun y ↦ partialCoord_anisoGaussianKernel hσ y z j)
  have hpow : ((σ j) ^ 2) ^ 2 = (σ j) ^ 4 := by ring
  simpa only [hpow] using h

/-- Laplacian
$\Delta_x k(x, z) = \sum_{j=1}^d \left(\frac{(x_j - z_j)^2}{\sigma_j^4} -
\frac{1}{\sigma_j^2}\right) k(x, z)$ of the diagonal anisotropic Gaussian kernel
(`\eqref{eq:app_lap_aniso}`). -/
theorem laplacian_anisoGaussianKernel {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) :
    laplacian (fun y ↦ anisoGaussianKernel σ y z) x =
      ∑ j : Fin d,
        ((x.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 4 - 1 / (σ j) ^ 2) *
          anisoGaussianKernel σ x z := by
  rw [laplacian_def]
  exact Finset.sum_congr rfl fun j _ ↦ secondPartialCoord_anisoGaussianKernel_diag hσ x z j

/-- Two-dimensional anisotropic bandwidth parametrization
$(\sigma_x, \sigma_y) = (\sigma r, \sigma / r)$ used in the anisotropic kernel dictionary
(`\S D.2`). -/
noncomputable def aniso2DParams (σ r : ℝ) : Fin 2 → ℝ :=
  ![σ * r, σ / r]

/-- Definitional formula for `KernelizedDiffusionMaps.aniso2DParams`. -/
theorem aniso2DParams_def (σ r : ℝ) :
    aniso2DParams σ r = ![σ * r, σ / r] :=
  rfl

/-- First coordinate of `KernelizedDiffusionMaps.aniso2DParams`: $\sigma_0 = \sigma r$. -/
@[simp]
theorem aniso2DParams_zero (σ r : ℝ) : aniso2DParams σ r 0 = σ * r :=
  rfl

/-- Second coordinate of `KernelizedDiffusionMaps.aniso2DParams`: $\sigma_1 = \sigma / r$. -/
@[simp]
theorem aniso2DParams_one (σ r : ℝ) : aniso2DParams σ r 1 = σ / r :=
  rfl

/-- Specialization of `laplacian_anisoGaussianKernel` to the 2D anisotropic parametrization
$(\sigma_x, \sigma_y) = (\sigma r, \sigma / r)$ for $\sigma \ne 0$ and $r \ne 0$. -/
theorem laplacian_anisoGaussianKernel_twoD {σ r : ℝ} (hσ : σ ≠ 0) (hr : r ≠ 0)
    (x z : EuclideanSpace ℝ (Fin 2)) :
    laplacian (fun y ↦ anisoGaussianKernel (aniso2DParams σ r) y z) x =
      (((x.ofLp 0 - z.ofLp 0) ^ 2 / (σ * r) ^ 4 - 1 / (σ * r) ^ 2) +
        ((x.ofLp 1 - z.ofLp 1) ^ 2 / (σ / r) ^ 4 - 1 / (σ / r) ^ 2)) *
        anisoGaussianKernel (aniso2DParams σ r) x z := by
  have hparams : ∀ j : Fin 2, aniso2DParams σ r j ≠ 0 := by
    intro j
    fin_cases j
    · exact mul_ne_zero hσ hr
    · exact div_ne_zero hσ hr
  rw [laplacian_anisoGaussianKernel hparams x z, Fin.sum_univ_two]
  simp only [aniso2DParams_zero, aniso2DParams_one]
  ring

/-! ### Infinitesimal generator actions (`\eqref{eq:generator}`, `\S D.3`) -/

/-- Infinitesimal generator
$(\mathcal{G}f)(x) = b(x)^\top \nabla f(x) + \frac{1}{2} \mathrm{tr}(a(x) \nabla^2 f(x))$
of the diffusion process $dX_t = b(X_t)\,dt + \sigma(X_t)\,dW_t$ with diffusion matrix
$a = \sigma\sigma^\top$ (`\eqref{eq:generator}`). -/
noncomputable def diffusionGenerator {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (b x) +
    (1 / 2) * ∑ j : Fin d, ∑ l : Fin d, a x j l * secondPartialCoord f x j l

/-- Definitional formula for `KernelizedDiffusionMaps.diffusionGenerator`. -/
theorem diffusionGenerator_def {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    diffusionGenerator b a f x =
      fderiv ℝ f x (b x) +
        (1 / 2) * ∑ j : Fin d, ∑ l : Fin d, a x j l * secondPartialCoord f x j l :=
  rfl

/-- Ornstein–Uhlenbeck infinitesimal generator
$(\mathcal{G}f)(x) = -(Ax) \cdot \nabla f(x) + \Delta f(x)$
associated with $dX_t = -A X_t\,dt + \sqrt{2}\,dW_t$. -/
noncomputable def ouGenerator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -fderiv ℝ f x (A.toEuclideanLin x) + laplacian f x

/-- Definitional formula for `KernelizedDiffusionMaps.ouGenerator`. -/
theorem ouGenerator_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ouGenerator A f x = -fderiv ℝ f x (A.toEuclideanLin x) + laplacian f x :=
  rfl

/-- The Ornstein–Uhlenbeck generator `ouGenerator A` agrees with the general diffusion generator
`diffusionGenerator` for drift $b(x) = -Ax$ and constant diffusion matrix $a(x) = 2 I_d$. -/
theorem ouGenerator_eq_diffusionGenerator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ouGenerator A f x =
      diffusionGenerator (fun y ↦ -(A.toEuclideanLin y)) (fun _ ↦ (2 : ℝ) • 1) f x := by
  rw [ouGenerator_def, diffusionGenerator_def, laplacian_def, map_neg]
  congr 1
  have hrow : ∀ j : Fin d,
      (∑ l : Fin d, ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) j l *
        secondPartialCoord f x j l) =
      2 * secondPartialCoord f x j j := by
    intro j
    have hentry : ∀ l : Fin d,
        ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) j l * secondPartialCoord f x j l =
        if j = l then 2 * secondPartialCoord f x j j else 0 := by
      intro l
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs with hjl
      · subst hjl
        ring
      · ring
    simp_rw [hentry]
    simp
  rw [Finset.sum_congr rfl fun j _ ↦ hrow j, ← Finset.mul_sum]
  ring

/-- Action of the diagonal Ornstein–Uhlenbeck generator $A = \mathrm{diag}(\alpha)$ on the
diagonal anisotropic Gaussian kernel (`\eqref{eq:app_ou_generator_kernel}`). -/
theorem ouGenerator_anisoGaussianKernel {d : ℕ} (α : Fin d → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ j, σ j ≠ 0) (x z : EuclideanSpace ℝ (Fin d)) :
    ouGenerator (Matrix.diagonal α) (fun y ↦ anisoGaussianKernel σ y z) x =
      (∑ j : Fin d,
        (α j * x.ofLp j * ((x.ofLp j - z.ofLp j) / (σ j) ^ 2) +
          ((x.ofLp j - z.ofLp j) ^ 2 / (σ j) ^ 4 - 1 / (σ j) ^ 2))) *
        anisoGaussianKernel σ x z := by
  rw [ouGenerator_def, fderiv_anisoGaussianKernel hσ x z, laplacian_anisoGaussianKernel hσ x z,
    sum_apply, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiag : (WithLp.toLp 2 (Matrix.mulVec (Matrix.diagonal α) x.ofLp)).ofLp j =
      α j * x.ofLp j :=
    Matrix.mulVec_diagonal α x.ofLp j
  rw [smul_apply, smul_eq_mul, innerSL_single_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, hdiag]
  ring

/-- Action of the isotropic Ornstein–Uhlenbeck generator $A = c I_d$ on the isotropic Gaussian
kernel. -/
theorem ouGenerator_isoGaussianKernel {d : ℕ} (c : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x z : EuclideanSpace ℝ (Fin d)) :
    ouGenerator (c • (1 : Matrix (Fin d) (Fin d) ℝ)) (fun y ↦ isoGaussianKernel σ y z) x =
      (c * inner ℝ x (x - z) / σ ^ 2 + (‖x - z‖ ^ 2 / σ ^ 4 - (d : ℝ) / σ ^ 2)) *
        isoGaussianKernel σ x z := by
  rw [ouGenerator_def, fderiv_isoGaussianKernel hσ x z, laplacian_isoGaussianKernel hσ x z,
    Matrix.toEuclideanLin, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply, inner_smul_right,
    real_inner_comm (x - z) x]
  ring

/-- One-dimensional Gaussian kernel $k(x, z) = \exp(-(x - z)^2 / (2\sigma^2))$ on $\mathbb{R}$. -/
noncomputable def gaussian1D (σ x z : ℝ) : ℝ :=
  Real.exp (-(x - z) ^ 2 / (2 * σ ^ 2))

/-- Definitional formula for `KernelizedDiffusionMaps.gaussian1D`. -/
theorem gaussian1D_def (σ x z : ℝ) :
    gaussian1D σ x z = Real.exp (-(x - z) ^ 2 / (2 * σ ^ 2)) :=
  rfl

/-- Symmetry of the one-dimensional Gaussian kernel: $k(x, z) = k(z, x)$. -/
theorem gaussian1D_symm (σ x z : ℝ) :
    gaussian1D σ x z = gaussian1D σ z x := by
  rw [gaussian1D_def, gaussian1D_def]
  have hsq : (x - z) ^ 2 = (z - x) ^ 2 := by ring
  rw [hsq]

/-- Strict positivity of the one-dimensional Gaussian kernel: $0 < k(x, z)$. -/
theorem gaussian1D_pos (σ x z : ℝ) :
    0 < gaussian1D σ x z :=
  Real.exp_pos _

/-- Diagonal evaluation of the one-dimensional Gaussian kernel: $k(x, x) = 1$. -/
@[simp]
theorem gaussian1D_self (σ x : ℝ) :
    gaussian1D σ x x = 1 := by
  rw [gaussian1D_def]
  simp

/-- Upper bound $k(x, z) \le 1$ for the one-dimensional Gaussian kernel when $\sigma \ne 0$. -/
theorem gaussian1D_le_one {σ : ℝ} (hσ : σ ≠ 0) (x z : ℝ) :
    gaussian1D σ x z ≤ 1 := by
  rw [gaussian1D_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (le_of_lt (mul_pos two_pos (sq_pos_of_ne_zero hσ)))

/-- One-dimensional overdamped Langevin generator
$(\mathcal{G}f)(x) = -V'(x) f'(x) + f''(x)$ associated with
$dX_t = -V'(X_t)\,dt + \sqrt{2}\,dW_t$ (`\S D.3`). -/
noncomputable def langevin1DGenerator (V' : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -V' x * deriv f x + deriv (deriv f) x

/-- Definitional formula for `KernelizedDiffusionMaps.langevin1DGenerator`. -/
theorem langevin1DGenerator_def (V' : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    langevin1DGenerator V' f x = -V' x * deriv f x + deriv (deriv f) x :=
  rfl

/-- Derivative `HasDerivAt` of $y \mapsto \exp(-(y - z)^2 / (2\sigma^2))$ on $\mathbb{R}$. -/
theorem hasDerivAt_gaussian1D {σ : ℝ} (hσ : σ ≠ 0) (x z : ℝ) :
    HasDerivAt (fun y ↦ gaussian1D σ y z)
      (-((x - z) / σ ^ 2) * gaussian1D σ x z) x := by
  have hpow := (hasDerivAt_pow 2 (x - z)).comp x ((hasDerivAt_id x).sub_const z)
  have hpow_d : ((2 : ℕ) : ℝ) * (x - z) ^ (2 - 1) * 1 = 2 * (x - z) := by norm_num
  rw [hpow_d] at hpow
  have hquad : HasDerivAt (fun y : ℝ ↦ -(y - z) ^ 2 / (2 * σ ^ 2))
      (-(2 * (x - z)) / (2 * σ ^ 2)) x :=
    hpow.neg.div_const (2 * σ ^ 2)
  have hexp := (Real.hasDerivAt_exp (-(x - z) ^ 2 / (2 * σ ^ 2))).comp x hquad
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have h2σ2 : 2 * σ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hσ2
  have hcoeff : Real.exp (-(x - z) ^ 2 / (2 * σ ^ 2)) * (-(2 * (x - z)) / (2 * σ ^ 2)) =
      -((x - z) / σ ^ 2) * gaussian1D σ x z := by
    rw [← gaussian1D_def, mul_comm, ← neg_div]
    congr 1
    rw [div_eq_div_iff h2σ2 hσ2]
    ring
  rw [hcoeff] at hexp
  exact hexp

/-- First derivative $\partial_x k(x, z) = -\frac{x - z}{\sigma^2} k(x, z)$ of the one-dimensional
Gaussian kernel. -/
theorem deriv_gaussian1D {σ : ℝ} (hσ : σ ≠ 0) (x z : ℝ) :
    deriv (fun y ↦ gaussian1D σ y z) x =
      -((x - z) / σ ^ 2) * gaussian1D σ x z :=
  (hasDerivAt_gaussian1D hσ x z).deriv

/-- Second derivative
$\partial_{xx}^2 k(x, z) = \left(\frac{(x - z)^2}{\sigma^4} - \frac{1}{\sigma^2}\right) k(x, z)$
of the one-dimensional Gaussian kernel. -/
theorem secondDeriv_gaussian1D {σ : ℝ} (hσ : σ ≠ 0) (x z : ℝ) :
    deriv (deriv (fun y ↦ gaussian1D σ y z)) x =
      ((x - z) ^ 2 / σ ^ 4 - 1 / σ ^ 2) * gaussian1D σ x z := by
  have hfun : deriv (fun y ↦ gaussian1D σ y z) =
      fun y ↦ -((y - z) / σ ^ 2) * gaussian1D σ y z :=
    funext fun y ↦ deriv_gaussian1D hσ y z
  have hf_eq : (fun y : ℝ ↦ (-(1 / σ ^ 2)) * (y - z)) = fun y ↦ -((y - z) / σ ^ 2) := by
    ext y
    ring
  have hf : HasDerivAt (fun y : ℝ ↦ -((y - z) / σ ^ 2)) (-(1 / σ ^ 2)) x := by
    have h1 := ((hasDerivAt_id' x).sub_const z).const_mul (-(1 / σ ^ 2))
    rw [mul_one, hf_eq] at h1
    exact h1
  have hprod := hf.mul (hasDerivAt_gaussian1D hσ x z)
  rw [hfun]
  change deriv ((fun y ↦ -((y - z) / σ ^ 2)) * (fun y ↦ gaussian1D σ y z)) x = _
  rw [hprod.deriv]
  ring

/-- Action of the 1D overdamped Langevin generator $(\mathcal{G}f)(x) = -V'(x)f'(x) + f''(x)$ on
the one-dimensional Gaussian kernel (`\S D.3`). -/
theorem langevin1DGenerator_gaussian1D (V' : ℝ → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x z : ℝ) :
    langevin1DGenerator V' (fun y ↦ gaussian1D σ y z) x =
      (-V' x * (-(x - z) / σ ^ 2) + ((x - z) ^ 2 / σ ^ 4 - 1 / σ ^ 2)) *
        gaussian1D σ x z := by
  rw [langevin1DGenerator_def, deriv_gaussian1D hσ x z, secondDeriv_gaussian1D hσ x z]
  ring

end KernelizedDiffusionMaps
