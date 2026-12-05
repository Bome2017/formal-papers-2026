module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziang Liu, Zheyu Wu, Bruno Clerckx,
   "Microwave Linear Analog Computer (MiLAC)-Aided MIMO Radar Sensing: Transmit Beamforming
   Design and DoA Estimation", arXiv:2605.21020 (v1), https://arxiv.org/abs/2605.21020v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Uniform Planar Array Steering Geometry and Fisher Information Matrix Derivatives

This module formalizes the uniform planar array (UPA) geometry, electrical angles, 1-indexed
ceiling/remainder grid coordinates, 1D and 2D Kronecker steering vectors, per-target and composite
round-trip steering matrices, and the exact electrical-angle and physical-angle derivative
identities used to construct the Fisher information matrix (FIM) for MiLAC-aided MIMO radar
sensing under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_21020.wavenumber`: carrier wavenumber $\kappa = 2\pi / \lambda$.
- `Papers.arxiv_2605_21020.psiX`, `Papers.arxiv_2605_21020.psiY`: directional electrical angles
  $\psi_x = \kappa d_x \sin\vartheta \cos\varphi$ and
  $\psi_y = \kappa d_y \sin\vartheta \sin\varphi$.
- `Papers.arxiv_2605_21020.gridCoordY`, `Papers.arxiv_2605_21020.gridCoordX`: 1-indexed ceiling
  and remainder planar coordinates $n_y = \lceil n / N_x \rceil$ and
  $n_x = n - (n_y - 1) N_x$, together with reconstruction and 0-indexed `Fin Ny × Fin Nx`
  correspondence theorems.
- `Papers.arxiv_2605_21020.steeringVecX`, `Papers.arxiv_2605_21020.steeringVecY`,
  `Papers.arxiv_2605_21020.steeringVec2D`, `Papers.arxiv_2605_21020.rxSteeringVec2D`:
  1D and 2D Kronecker array steering vectors and their unit-modulus and inner-product properties.
- `Papers.arxiv_2605_21020.roundTripSteering`, `Papers.arxiv_2605_21020.compositeSteering`,
  `Papers.arxiv_2605_21020.targetRoundTripSteering`,
  `Papers.arxiv_2605_21020.compositeSteeringPhysical`: per-target and multi-target composite
  round-trip steering matrices.
- `Papers.arxiv_2605_21020.diagDx`, `Papers.arxiv_2605_21020.diagDy`,
  `Papers.arxiv_2605_21020.derivGenPsiX`, `Papers.arxiv_2605_21020.derivGenPsiY`:
  diagonal index matrices $\mathbf{D}_x, \mathbf{D}_y$ and Kronecker derivative generators
  $\mathbf{D}_{\psi_x} = j(\mathbf{I}_{N_y} \otimes \mathbf{D}_x)$ and
  $\mathbf{D}_{\psi_y} = j(\mathbf{D}_y \otimes \mathbf{I}_{N_x})$.
- `Papers.arxiv_2605_21020.roundTripDerivPsiX`, `Papers.arxiv_2605_21020.roundTripDerivPsiY`,
  `Papers.arxiv_2605_21020.roundTripDerivTheta`, `Papers.arxiv_2605_21020.roundTripDerivPhi`:
  electrical-angle and physical-angle derivative matrices of the round-trip steering matrix,
  together with `HasDerivAt` proofs via the product rule and chain rule.

## Source correspondence

- Section II-A: equation (1) for `wavenumber`, `psiX`,
  and `psiY`; equations (2)–(5) for `steeringVec2D`, `rxSteeringVec2D`, `steeringVecX`, and
  `steeringVecY`; equation (6) and equation (44) for
  `gridCoordY` and `gridCoordX`; equation (7) and equation (18) for `roundTripSteering` and
  `compositeSteering`.
- Appendix A: equations (48)–(61) for `diagDx`, `diagDy`,
  `derivGenPsiX`, `derivGenPsiY`, `roundTripDerivPsiX`, `roundTripDerivPsiY`, `psiXDerivTheta`,
  `psiYDerivTheta`, `psiXDerivPhi`, `psiYDerivPhi`, `roundTripDerivTheta`, `roundTripDerivPhi`,
  and their `HasDerivAt` and Kronecker product identities.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2605_21020

open Matrix
open scoped Kronecker

/-! ### Section 1: Wavenumber and Electrical Angles -/

/-- The carrier wavenumber $\kappa = 2\pi / \lambda$ associated with wavelength $\lambda$. -/
noncomputable def wavenumber (wavelength : ℝ) : ℝ :=
  2 * Real.pi / wavelength

theorem wavenumber_def (wavelength : ℝ) :
    wavenumber wavelength = 2 * Real.pi / wavelength := by rfl

/-- The $x$-axis electrical angle $\psi_x = \kappa d_x \sin\vartheta \cos\varphi$ of a target
at elevation angle $\vartheta$ and azimuth angle $\varphi$. -/
noncomputable def psiX (κ dx ϑ φ : ℝ) : ℝ :=
  κ * dx * Real.sin ϑ * Real.cos φ

theorem psiX_def (κ dx ϑ φ : ℝ) :
    psiX κ dx ϑ φ = κ * dx * Real.sin ϑ * Real.cos φ := by rfl

/-- The $y$-axis electrical angle $\psi_y = \kappa d_y \sin\vartheta \sin\varphi$ of a target
at elevation angle $\vartheta$ and azimuth angle $\varphi$. -/
noncomputable def psiY (κ dy ϑ φ : ℝ) : ℝ :=
  κ * dy * Real.sin ϑ * Real.sin φ

theorem psiY_def (κ dy ϑ φ : ℝ) :
    psiY κ dy ϑ φ = κ * dy * Real.sin ϑ * Real.sin φ := by rfl

/-- At half-wavelength antenna spacing $d_x = \lambda / 2$ with $\lambda \neq 0$, the product of
the wavenumber $\kappa = 2\pi / \lambda$ and spacing $d_x$ equals $\pi$. -/
theorem wavenumber_mul_half_wavelength {wavelength dx : ℝ}
    (hw : wavelength ≠ 0) (hdx : dx = wavelength / 2) :
    wavenumber wavelength * dx = Real.pi := by
  rw [wavenumber_def, hdx]
  field_simp [hw]

/-- At half-wavelength spacing $d_x = \lambda / 2$ with $\kappa = 2\pi / \lambda$ and
$\lambda \neq 0$, the product $\kappa d_x$ simplifies to $\pi$. -/
theorem kappa_mul_half_wavelength {κ wavelength dx : ℝ}
    (hκ : κ = wavenumber wavelength) (hw : wavelength ≠ 0) (hdx : dx = wavelength / 2) :
    κ * dx = Real.pi := by
  rw [hκ]
  exact wavenumber_mul_half_wavelength hw hdx

/-- At half-wavelength spacing $d_x = \lambda / 2$, the $x$-axis electrical angle specializes to
$\pi \sin\vartheta \cos\varphi$. -/
theorem psiX_half_wavelength {wavelength dx : ℝ} (ϑ φ : ℝ)
    (hw : wavelength ≠ 0) (hdx : dx = wavelength / 2) :
    psiX (wavenumber wavelength) dx ϑ φ = Real.pi * Real.sin ϑ * Real.cos φ := by
  rw [psiX_def, wavenumber_mul_half_wavelength hw hdx]

/-- At half-wavelength spacing $d_y = \lambda / 2$, the $y$-axis electrical angle specializes to
$\pi \sin\vartheta \sin\varphi$. -/
theorem psiY_half_wavelength {wavelength dy : ℝ} (ϑ φ : ℝ)
    (hw : wavelength ≠ 0) (hdy : dy = wavelength / 2) :
    psiY (wavenumber wavelength) dy ϑ φ = Real.pi * Real.sin ϑ * Real.sin φ := by
  rw [psiY_def, wavenumber_mul_half_wavelength hw hdy]

/-- Normalized sum-of-squares identity
$(\psi_x / d_x)^2 + (\psi_y / d_y)^2 = (\kappa \sin\vartheta)^2$ connecting the directional
electrical angles to the elevation angle $\vartheta$. -/
theorem psiX_div_sq_add_psiY_div_sq (κ dx dy ϑ φ : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0) :
    (psiX κ dx ϑ φ / dx) ^ 2 + (psiY κ dy ϑ φ / dy) ^ 2 = (κ * Real.sin ϑ) ^ 2 := by
  have hx : psiX κ dx ϑ φ / dx = κ * Real.sin ϑ * Real.cos φ := by
    rw [psiX_def]
    field_simp [hdx]
  have hy : psiY κ dy ϑ φ / dy = κ * Real.sin ϑ * Real.sin φ := by
    rw [psiY_def]
    field_simp [hdy]
  rw [hx, hy]
  calc
    (κ * Real.sin ϑ * Real.cos φ) ^ 2 + (κ * Real.sin ϑ * Real.sin φ) ^ 2
        = (κ * Real.sin ϑ) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = (κ * Real.sin ϑ) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = (κ * Real.sin ϑ) ^ 2 := mul_one _

/-! ### Section 2: 1-Indexed Ceiling and Remainder Planar Coordinates -/

/-- The 1-indexed $y$-coordinate $n_y = \lceil n / N_x \rceil$ of a 1-indexed linear array or
time-slot index $n$ with row width $N_x$. -/
noncomputable def gridCoordY (Nx n : ℕ) : ℤ :=
  ⌈(n : ℝ) / (Nx : ℝ)⌉

theorem gridCoordY_def (Nx n : ℕ) :
    gridCoordY Nx n = ⌈(n : ℝ) / (Nx : ℝ)⌉ := by rfl

/-- The 1-indexed $x$-coordinate $n_x = n - (n_y - 1) N_x$ of a 1-indexed linear array or
time-slot index $n$ with row width $N_x$. -/
noncomputable def gridCoordX (Nx n : ℕ) : ℤ :=
  (n : ℤ) - (gridCoordY Nx n - 1) * (Nx : ℤ)

theorem gridCoordX_def (Nx n : ℕ) :
    gridCoordX Nx n = (n : ℤ) - (gridCoordY Nx n - 1) * (Nx : ℤ) := by rfl

/-- Exact division-reconstruction identity $(n_y - 1) N_x + n_x = n$ for the 1-indexed planar
grid coordinates. -/
@[simp, grind =]
theorem gridCoord_reconstruct (Nx n : ℕ) :
    (gridCoordY Nx n - 1) * (Nx : ℤ) + gridCoordX Nx n = (n : ℤ) := by
  rw [gridCoordX_def]
  ring

/-- For a 0-indexed row index `ny` and column index `nx : Fin Nx`, the 1-indexed linear index
`ny * Nx + nx.val + 1` has $y$-coordinate `gridCoordY Nx (ny * Nx + nx.val + 1) = ny + 1`. -/
@[simp, grind =]
theorem gridCoordY_mul_add_fin {Nx : ℕ} (ny : ℕ) (nx : Fin Nx) :
    gridCoordY Nx (ny * Nx + nx.val + 1) = (ny : ℤ) + 1 := by
  rw [gridCoordY_def, Int.ceil_eq_iff]
  have hNx_pos : (0 : ℝ) < (Nx : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro h0
    subst h0
    exact Fin.elim0 nx))
  have hNx_ne : (Nx : ℝ) ≠ 0 := ne_of_gt hNx_pos
  have h_div : ((ny * Nx + nx.val + 1 : ℕ) : ℝ) / (Nx : ℝ) =
      (ny : ℝ) + ((nx.val : ℝ) + 1) / (Nx : ℝ) := by
    push_cast
    rw [add_assoc, add_div, mul_div_cancel_right₀ (ny : ℝ) hNx_ne]
  rw [h_div]
  push_cast
  constructor
  · have hpos : (0 : ℝ) < ((nx.val : ℝ) + 1) / (Nx : ℝ) := by
      apply div_pos
      · positivity
      · exact hNx_pos
    linarith
  · have hle : ((nx.val : ℝ) + 1) / (Nx : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hNx_pos, one_mul]
      have hlt : nx.val + 1 ≤ Nx := Nat.succ_le_of_lt nx.isLt
      exact_mod_cast hlt
    linarith

/-- For a 0-indexed row index `ny` and column index `nx : Fin Nx`, the 1-indexed linear index
`ny * Nx + nx.val + 1` has $x$-coordinate `gridCoordX Nx (ny * Nx + nx.val + 1) = nx.val + 1`. -/
@[simp, grind =]
theorem gridCoordX_mul_add_fin {Nx : ℕ} (ny : ℕ) (nx : Fin Nx) :
    gridCoordX Nx (ny * Nx + nx.val + 1) = (nx.val : ℤ) + 1 := by
  rw [gridCoordX_def, gridCoordY_mul_add_fin]
  push_cast
  ring

/-- For 0-indexed `(ny, nx) : Fin Ny × Fin Nx` and `n = ny.val * Nx + nx.val + 1`, the 1-indexed
$y$-coordinate is `ny.val + 1`. -/
theorem gridCoordY_of_fin {Nx Ny : ℕ} (ny : Fin Ny) (nx : Fin Nx) :
    gridCoordY Nx (ny.val * Nx + nx.val + 1) = (ny.val : ℤ) + 1 :=
  gridCoordY_mul_add_fin ny.val nx

/-- For 0-indexed `(ny, nx) : Fin Ny × Fin Nx` and `n = ny.val * Nx + nx.val + 1`, the 1-indexed
$x$-coordinate is `nx.val + 1`. -/
theorem gridCoordX_of_fin {Nx Ny : ℕ} (ny : Fin Ny) (nx : Fin Nx) :
    gridCoordX Nx (ny.val * Nx + nx.val + 1) = (nx.val : ℤ) + 1 :=
  gridCoordX_mul_add_fin ny.val nx

/-- The 1-indexed $x$-coordinate of `ny.val * Nx + nx.val + 1` is at least `1`. -/
theorem one_le_gridCoordX_of_fin {Nx Ny : ℕ} (ny : Fin Ny) (nx : Fin Nx) :
    1 ≤ gridCoordX Nx (ny.val * Nx + nx.val + 1) := by
  rw [gridCoordX_of_fin]
  omega

/-- The 1-indexed $x$-coordinate of `ny.val * Nx + nx.val + 1` is at most `Nx`. -/
theorem gridCoordX_of_fin_le {Nx Ny : ℕ} (ny : Fin Ny) (nx : Fin Nx) :
    gridCoordX Nx (ny.val * Nx + nx.val + 1) ≤ (Nx : ℤ) := by
  rw [gridCoordX_of_fin]
  have h := nx.isLt
  omega

/-- The 1-indexed $y$-coordinate of `ny.val * Nx + nx.val + 1` is at least `1`. -/
theorem one_le_gridCoordY_of_fin {Nx Ny : ℕ} (ny : Fin Ny) (nx : Fin Nx) :
    1 ≤ gridCoordY Nx (ny.val * Nx + nx.val + 1) := by
  rw [gridCoordY_of_fin]
  omega

/-- The 1-indexed $y$-coordinate of `ny.val * Nx + nx.val + 1` is at most `Ny`. -/
theorem gridCoordY_of_fin_le {Nx Ny : ℕ} (ny : Fin Ny) (nx : Fin Nx) :
    gridCoordY Nx (ny.val * Nx + nx.val + 1) ≤ (Ny : ℤ) := by
  rw [gridCoordY_of_fin]
  have h := ny.isLt
  omega

/-! ### Section 3: 1D and 2D Kronecker Steering Vectors and Round-Trip Steering Matrices -/

/-- The 1D $x$-axis array steering vector $\boldsymbol{a}_x(\psi_x) \in \mathbb{C}^{N_x}$ with
0-indexed entries $[\boldsymbol{a}_x(\psi_x)]_{n_x} = e^{j \psi_x n_x}$ (corresponding to 1-indexed
$e^{j \psi_x (n_x - 1)}$ for $n_x = 1, \dots, N_x$). -/
noncomputable def steeringVecX (Nx : ℕ) (ψx : ℝ) : Fin Nx → ℂ :=
  fun nx ↦ Complex.exp (Complex.I * (ψx : ℂ) * ((nx : ℕ) : ℂ))

theorem steeringVecX_def (Nx : ℕ) (ψx : ℝ) :
    steeringVecX Nx ψx =
      fun nx : Fin Nx ↦ Complex.exp (Complex.I * (ψx : ℂ) * ((nx : ℕ) : ℂ)) := by rfl

@[simp, grind =]
theorem steeringVecX_apply (Nx : ℕ) (ψx : ℝ) (nx : Fin Nx) :
    steeringVecX Nx ψx nx = Complex.exp (Complex.I * (ψx : ℂ) * ((nx : ℕ) : ℂ)) := by rfl

/-- The 1D $y$-axis array steering vector $\boldsymbol{a}_y(\psi_y) \in \mathbb{C}^{N_y}$ with
0-indexed entries $[\boldsymbol{a}_y(\psi_y)]_{n_y} = e^{j \psi_y n_y}$ (corresponding to 1-indexed
$e^{j \psi_y (n_y - 1)}$ for $n_y = 1, \dots, N_y$). -/
noncomputable def steeringVecY (Ny : ℕ) (ψy : ℝ) : Fin Ny → ℂ :=
  fun ny ↦ Complex.exp (Complex.I * (ψy : ℂ) * ((ny : ℕ) : ℂ))

theorem steeringVecY_def (Ny : ℕ) (ψy : ℝ) :
    steeringVecY Ny ψy =
      fun ny : Fin Ny ↦ Complex.exp (Complex.I * (ψy : ℂ) * ((ny : ℕ) : ℂ)) := by rfl

@[simp, grind =]
theorem steeringVecY_apply (Ny : ℕ) (ψy : ℝ) (ny : Fin Ny) :
    steeringVecY Ny ψy ny = Complex.exp (Complex.I * (ψy : ℂ) * ((ny : ℕ) : ℂ)) := by rfl

/-- The 2D transmit UPA Kronecker steering vector
$\boldsymbol{a}(\psi_x, \psi_y) = \boldsymbol{a}_y(\psi_y) \otimes \boldsymbol{a}_x(\psi_x)$
indexed by `Fin Ny × Fin Nx`. -/
noncomputable def steeringVec2D (Nx Ny : ℕ) (ψx ψy : ℝ) : Fin Ny × Fin Nx → ℂ :=
  fun p ↦ steeringVecY Ny ψy p.1 * steeringVecX Nx ψx p.2

theorem steeringVec2D_def (Nx Ny : ℕ) (ψx ψy : ℝ) :
    steeringVec2D Nx Ny ψx ψy = fun p ↦ steeringVecY Ny ψy p.1 * steeringVecX Nx ψx p.2 := by rfl

@[simp, grind =]
theorem steeringVec2D_apply (Nx Ny : ℕ) (ψx ψy : ℝ) (p : Fin Ny × Fin Nx) :
    steeringVec2D Nx Ny ψx ψy p = steeringVecY Ny ψy p.1 * steeringVecX Nx ψx p.2 := by rfl

/-- The 2D receive UPA Kronecker steering vector
$\boldsymbol{b}(\psi_x, \psi_y) = \boldsymbol{a}_y(\psi_y) \otimes \boldsymbol{a}_x(\psi_x)$,
which coincides with the transmit steering vector for the co-located UPA. -/
noncomputable def rxSteeringVec2D (Nx Ny : ℕ) (ψx ψy : ℝ) : Fin Ny × Fin Nx → ℂ :=
  steeringVec2D Nx Ny ψx ψy

theorem rxSteeringVec2D_def (Nx Ny : ℕ) (ψx ψy : ℝ) :
    rxSteeringVec2D Nx Ny ψx ψy = steeringVec2D Nx Ny ψx ψy := by rfl

@[simp, grind =]
theorem rxSteeringVec2D_apply (Nx Ny : ℕ) (ψx ψy : ℝ) (p : Fin Ny × Fin Nx) :
    rxSteeringVec2D Nx Ny ψx ψy p = steeringVec2D Nx Ny ψx ψy p := by rfl

/-- Exponential combine formula for the 2D Kronecker steering vector entries. -/
theorem steeringVec2D_eq_exp (Nx Ny : ℕ) (ψx ψy : ℝ) (p : Fin Ny × Fin Nx) :
    steeringVec2D Nx Ny ψx ψy p =
      Complex.exp (Complex.I * ((ψy : ℂ) * ((p.1 : ℕ) : ℂ) + (ψx : ℂ) * ((p.2 : ℕ) : ℂ))) := by
  rw [steeringVec2D_apply, steeringVecY_apply, steeringVecX_apply, ← Complex.exp_add]
  congr 1
  ring

/-- Each entry of the 1D $x$-axis steering vector has unit modulus. -/
@[grind =]
theorem norm_steeringVecX (Nx : ℕ) (ψx : ℝ) (nx : Fin Nx) :
    ‖steeringVecX Nx ψx nx‖ = 1 := by
  rw [steeringVecX_apply]
  have h : Complex.I * (ψx : ℂ) * ((nx : ℕ) : ℂ) =
      (((ψx * (nx : ℕ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (ψx * (nx : ℕ))

/-- Each entry of the 1D $y$-axis steering vector has unit modulus. -/
@[grind =]
theorem norm_steeringVecY (Ny : ℕ) (ψy : ℝ) (ny : Fin Ny) :
    ‖steeringVecY Ny ψy ny‖ = 1 := by
  rw [steeringVecY_apply]
  have h : Complex.I * (ψy : ℂ) * ((ny : ℕ) : ℂ) =
      (((ψy * (ny : ℕ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (ψy * (ny : ℕ))

/-- Each entry of the 2D Kronecker steering vector has unit modulus. -/
@[grind =]
theorem norm_steeringVec2D (Nx Ny : ℕ) (ψx ψy : ℝ) (p : Fin Ny × Fin Nx) :
    ‖steeringVec2D Nx Ny ψx ψy p‖ = 1 := by
  rw [steeringVec2D_apply, norm_mul, norm_steeringVecY, norm_steeringVecX, mul_one]

/-- Each entry of the 2D receive steering vector has unit modulus. -/
@[grind =]
theorem norm_rxSteeringVec2D (Nx Ny : ℕ) (ψx ψy : ℝ) (p : Fin Ny × Fin Nx) :
    ‖rxSteeringVec2D Nx Ny ψx ψy p‖ = 1 :=
  norm_steeringVec2D Nx Ny ψx ψy p

/-- Pointwise conjugate-product identity for `steeringVecX`. -/
@[grind =]
theorem star_steeringVecX_mul_self (Nx : ℕ) (ψx : ℝ) (nx : Fin Nx) :
    star (steeringVecX Nx ψx nx) * steeringVecX Nx ψx nx = 1 := by
  rw [mul_comm, RCLike.star_def, Complex.mul_conj', norm_steeringVecX,
    Complex.ofReal_one, one_pow]

/-- Pointwise conjugate-product identity for `steeringVecY`. -/
@[grind =]
theorem star_steeringVecY_mul_self (Ny : ℕ) (ψy : ℝ) (ny : Fin Ny) :
    star (steeringVecY Ny ψy ny) * steeringVecY Ny ψy ny = 1 := by
  rw [mul_comm, RCLike.star_def, Complex.mul_conj', norm_steeringVecY,
    Complex.ofReal_one, one_pow]

/-- Pointwise conjugate-product identity for `steeringVec2D`. -/
@[grind =]
theorem star_steeringVec2D_mul_self (Nx Ny : ℕ) (ψx ψy : ℝ) (p : Fin Ny × Fin Nx) :
    star (steeringVec2D Nx Ny ψx ψy p) * steeringVec2D Nx Ny ψx ψy p = 1 := by
  rw [mul_comm, RCLike.star_def, Complex.mul_conj', norm_steeringVec2D,
    Complex.ofReal_one, one_pow]

/-- Euclidean squared norm $\boldsymbol{a}_x(\psi_x)^H \boldsymbol{a}_x(\psi_x) = N_x$. -/
@[simp, grind =]
theorem star_dotProduct_steeringVecX (Nx : ℕ) (ψx : ℝ) :
    star (steeringVecX Nx ψx) ⬝ᵥ steeringVecX Nx ψx = (Nx : ℂ) := by
  unfold dotProduct
  simp only [Pi.star_apply, star_steeringVecX_mul_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Euclidean squared norm $\boldsymbol{a}_y(\psi_y)^H \boldsymbol{a}_y(\psi_y) = N_y$. -/
@[simp, grind =]
theorem star_dotProduct_steeringVecY (Ny : ℕ) (ψy : ℝ) :
    star (steeringVecY Ny ψy) ⬝ᵥ steeringVecY Ny ψy = (Ny : ℂ) := by
  unfold dotProduct
  simp only [Pi.star_apply, star_steeringVecY_mul_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Euclidean squared norm
$\boldsymbol{a}(\psi_x, \psi_y)^H \boldsymbol{a}(\psi_x, \psi_y) = N_y N_x$. -/
@[simp, grind =]
theorem star_dotProduct_steeringVec2D (Nx Ny : ℕ) (ψx ψy : ℝ) :
    star (steeringVec2D Nx Ny ψx ψy) ⬝ᵥ steeringVec2D Nx Ny ψx ψy = (Ny * Nx : ℂ) := by
  unfold dotProduct
  simp only [Pi.star_apply, star_steeringVec2D_mul_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]

/-- The per-target round-trip steering matrix
$\mathbf{A}_k(\psi_x, \psi_y) =
\boldsymbol{b}(\psi_x, \psi_y) \boldsymbol{a}(\psi_x, \psi_y)^\top$. -/
noncomputable def roundTripSteering (Nx Ny : ℕ) (ψx ψy : ℝ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  Matrix.vecMulVec (rxSteeringVec2D Nx Ny ψx ψy) (steeringVec2D Nx Ny ψx ψy)

theorem roundTripSteering_def (Nx Ny : ℕ) (ψx ψy : ℝ) :
    roundTripSteering Nx Ny ψx ψy =
      Matrix.vecMulVec (rxSteeringVec2D Nx Ny ψx ψy) (steeringVec2D Nx Ny ψx ψy) := by rfl

@[simp, grind =]
theorem roundTripSteering_apply (Nx Ny : ℕ) (ψx ψy : ℝ) (p q : Fin Ny × Fin Nx) :
    roundTripSteering Nx Ny ψx ψy p q =
      steeringVec2D Nx Ny ψx ψy p * steeringVec2D Nx Ny ψx ψy q := by rfl

/-- The round-trip steering matrix $\mathbf{A}_k(\psi_x, \psi_y)$ is complex symmetric
($\mathbf{A}_k^\top = \mathbf{A}_k$). -/
@[simp, grind =]
theorem transpose_roundTripSteering (Nx Ny : ℕ) (ψx ψy : ℝ) :
    (roundTripSteering Nx Ny ψx ψy)ᵀ = roundTripSteering Nx Ny ψx ψy := by
  ext p q
  simp [mul_comm]

/-- The composite round-trip steering matrix
$\mathbf{A} = \frac{1}{2} \sum_{k=1}^K \alpha_{r,k} \mathbf{A}_k(\psi_{x,k}, \psi_{y,k})$. -/
noncomputable def compositeSteering {K : ℕ} (Nx Ny : ℕ) (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (1 / 2 : ℂ) • ∑ k : Fin K, αr k • roundTripSteering Nx Ny (ψx k) (ψy k)

theorem compositeSteering_def {K : ℕ} (Nx Ny : ℕ) (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ) :
    compositeSteering Nx Ny αr ψx ψy =
      (1 / 2 : ℂ) • ∑ k : Fin K, αr k • roundTripSteering Nx Ny (ψx k) (ψy k) := by rfl

@[simp, grind =]
theorem compositeSteering_apply {K : ℕ} (Nx Ny : ℕ) (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ)
    (p q : Fin Ny × Fin Nx) :
    compositeSteering Nx Ny αr ψx ψy p q =
      (1 / 2 : ℂ) * ∑ k : Fin K, αr k * roundTripSteering Nx Ny (ψx k) (ψy k) p q := by
  simp [compositeSteering_def, Matrix.sum_apply]

/-- The composite round-trip steering matrix $\mathbf{A}$ is complex symmetric. -/
@[simp, grind =]
theorem transpose_compositeSteering {K : ℕ} (Nx Ny : ℕ) (αr : Fin K → ℂ) (ψx ψy : Fin K → ℝ) :
    (compositeSteering Nx Ny αr ψx ψy)ᵀ = compositeSteering Nx Ny αr ψx ψy := by
  ext p q
  simp [mul_comm]

/-- The per-target round-trip steering matrix expressed directly as a function of the physical
elevation angle $\vartheta$ and azimuth angle $\varphi$. -/
noncomputable def targetRoundTripSteering (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  roundTripSteering Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ)

theorem targetRoundTripSteering_def (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ) :
    targetRoundTripSteering Nx Ny κ dx dy ϑ φ =
      roundTripSteering Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ) := by rfl

@[simp, grind =]
theorem targetRoundTripSteering_apply (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ) (p q : Fin Ny × Fin Nx) :
    targetRoundTripSteering Nx Ny κ dx dy ϑ φ p q =
      roundTripSteering Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ) p q := by rfl

@[simp, grind =]
theorem transpose_targetRoundTripSteering (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ) :
    (targetRoundTripSteering Nx Ny κ dx dy ϑ φ)ᵀ =
      targetRoundTripSteering Nx Ny κ dx dy ϑ φ :=
  transpose_roundTripSteering Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ)

/-- The composite round-trip steering matrix parameterized by physical target elevation and
azimuth angles $(\vartheta_k, \varphi_k)$. -/
noncomputable def compositeSteeringPhysical {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  compositeSteering Nx Ny αr (fun k ↦ psiX κ dx (ϑ k) (φ k)) (fun k ↦ psiY κ dy (ϑ k) (φ k))

theorem compositeSteeringPhysical_def {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) :
    compositeSteeringPhysical Nx Ny κ dx dy αr ϑ φ =
      compositeSteering Nx Ny αr
        (fun k ↦ psiX κ dx (ϑ k) (φ k)) (fun k ↦ psiY κ dy (ϑ k) (φ k)) := by rfl

@[simp, grind =]
theorem transpose_compositeSteeringPhysical {K : ℕ} (Nx Ny : ℕ) (κ dx dy : ℝ)
    (αr : Fin K → ℂ) (ϑ φ : Fin K → ℝ) :
    (compositeSteeringPhysical Nx Ny κ dx dy αr ϑ φ)ᵀ =
      compositeSteeringPhysical Nx Ny κ dx dy αr ϑ φ :=
  transpose_compositeSteering Nx Ny αr _ _

/-! ### Section 4: Appendix A — Fisher Information Matrix Derivative Generators and Calculus -/

/-- The diagonal index matrix $\mathbf{D}_x = \mathrm{diag}(0, 1, \dots, N_x - 1)$. -/
def diagDx (Nx : ℕ) : Matrix (Fin Nx) (Fin Nx) ℂ :=
  Matrix.diagonal (fun nx : Fin Nx ↦ ((nx : ℕ) : ℂ))

theorem diagDx_def (Nx : ℕ) :
    diagDx Nx = Matrix.diagonal (fun nx : Fin Nx ↦ ((nx : ℕ) : ℂ)) := by rfl

@[simp, grind =]
theorem transpose_diagDx (Nx : ℕ) : (diagDx Nx)ᵀ = diagDx Nx :=
  Matrix.diagonal_transpose _

@[simp, grind =]
theorem mulVec_diagDx (Nx : ℕ) (v : Fin Nx → ℂ) (nx : Fin Nx) :
    (diagDx Nx *ᵥ v) nx = ((nx : ℕ) : ℂ) * v nx := by
  rw [diagDx_def, Matrix.mulVec_diagonal]

/-- The diagonal index matrix $\mathbf{D}_y = \mathrm{diag}(0, 1, \dots, N_y - 1)$. -/
def diagDy (Ny : ℕ) : Matrix (Fin Ny) (Fin Ny) ℂ :=
  Matrix.diagonal (fun ny : Fin Ny ↦ ((ny : ℕ) : ℂ))

theorem diagDy_def (Ny : ℕ) :
    diagDy Ny = Matrix.diagonal (fun ny : Fin Ny ↦ ((ny : ℕ) : ℂ)) := by rfl

@[simp, grind =]
theorem transpose_diagDy (Ny : ℕ) : (diagDy Ny)ᵀ = diagDy Ny :=
  Matrix.diagonal_transpose _

@[simp, grind =]
theorem mulVec_diagDy (Ny : ℕ) (v : Fin Ny → ℂ) (ny : Fin Ny) :
    (diagDy Ny *ᵥ v) ny = ((ny : ℕ) : ℂ) * v ny := by
  rw [diagDy_def, Matrix.mulVec_diagonal]

/-- The Kronecker electrical-angle derivative generator
$\mathbf{D}_{\psi_x} = j (\mathbf{I}_{N_y} \otimes \mathbf{D}_x)$. -/
def derivGenPsiX (Nx Ny : ℕ) : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  Complex.I • ((1 : Matrix (Fin Ny) (Fin Ny) ℂ) ⊗ₖ diagDx Nx)

theorem derivGenPsiX_def (Nx Ny : ℕ) :
    derivGenPsiX Nx Ny = Complex.I • ((1 : Matrix (Fin Ny) (Fin Ny) ℂ) ⊗ₖ diagDx Nx) := by rfl

/-- The Kronecker electrical-angle derivative generator
$\mathbf{D}_{\psi_y} = j (\mathbf{D}_y \otimes \mathbf{I}_{N_x})$. -/
def derivGenPsiY (Nx Ny : ℕ) : Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  Complex.I • (diagDy Ny ⊗ₖ (1 : Matrix (Fin Nx) (Fin Nx) ℂ))

theorem derivGenPsiY_def (Nx Ny : ℕ) :
    derivGenPsiY Nx Ny = Complex.I • (diagDy Ny ⊗ₖ (1 : Matrix (Fin Nx) (Fin Nx) ℂ)) := by rfl

/-- Diagonal characterization of
$\mathbf{D}_{\psi_x} = j (\mathbf{I}_{N_y} \otimes \mathbf{D}_x)$. -/
theorem derivGenPsiX_eq_diagonal (Nx Ny : ℕ) :
    derivGenPsiX Nx Ny =
      Matrix.diagonal (fun p : Fin Ny × Fin Nx ↦ Complex.I * ((p.2 : ℕ) : ℂ)) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  rw [derivGenPsiX_def, Matrix.smul_apply, Matrix.kroneckerMap_apply, diagDx_def]
  by_cases h1 : p1 = q1
  · subst h1
    by_cases h2 : p2 = q2
    · subst h2
      simp
    · have hpq : (⟨p1, p2⟩ : Fin Ny × Fin Nx) ≠ ⟨p1, q2⟩ := by
        intro h
        exact h2 (Prod.ext_iff.mp h).2
      simp [h2, hpq]
  · have hpq : (⟨p1, p2⟩ : Fin Ny × Fin Nx) ≠ ⟨q1, q2⟩ := by
      intro h
      exact h1 (Prod.ext_iff.mp h).1
    simp [h1, hpq]

/-- Diagonal characterization of
$\mathbf{D}_{\psi_y} = j (\mathbf{D}_y \otimes \mathbf{I}_{N_x})$. -/
theorem derivGenPsiY_eq_diagonal (Nx Ny : ℕ) :
    derivGenPsiY Nx Ny =
      Matrix.diagonal (fun p : Fin Ny × Fin Nx ↦ Complex.I * ((p.1 : ℕ) : ℂ)) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  rw [derivGenPsiY_def, Matrix.smul_apply, Matrix.kroneckerMap_apply, diagDy_def]
  by_cases h1 : p1 = q1
  · subst h1
    by_cases h2 : p2 = q2
    · subst h2
      simp
    · have hpq : (⟨p1, p2⟩ : Fin Ny × Fin Nx) ≠ ⟨p1, q2⟩ := by
        intro h
        exact h2 (Prod.ext_iff.mp h).2
      simp [h2, hpq]
  · have hpq : (⟨p1, p2⟩ : Fin Ny × Fin Nx) ≠ ⟨q1, q2⟩ := by
      intro h
      exact h1 (Prod.ext_iff.mp h).1
    simp [h1, hpq]

/-- The derivative generator $\mathbf{D}_{\psi_x}$ is symmetric
($\mathbf{D}_{\psi_x}^\top = \mathbf{D}_{\psi_x}$). -/
@[simp, grind =]
theorem transpose_derivGenPsiX (Nx Ny : ℕ) :
    (derivGenPsiX Nx Ny)ᵀ = derivGenPsiX Nx Ny := by
  rw [derivGenPsiX_eq_diagonal, Matrix.diagonal_transpose]

/-- The derivative generator $\mathbf{D}_{\psi_y}$ is symmetric
($\mathbf{D}_{\psi_y}^\top = \mathbf{D}_{\psi_y}$). -/
@[simp, grind =]
theorem transpose_derivGenPsiY (Nx Ny : ℕ) :
    (derivGenPsiY Nx Ny)ᵀ = derivGenPsiY Nx Ny := by
  rw [derivGenPsiY_eq_diagonal, Matrix.diagonal_transpose]

@[simp, grind =]
theorem mulVec_derivGenPsiX (Nx Ny : ℕ) (v : Fin Ny × Fin Nx → ℂ) (p : Fin Ny × Fin Nx) :
    (derivGenPsiX Nx Ny *ᵥ v) p = Complex.I * ((p.2 : ℕ) : ℂ) * v p := by
  rw [derivGenPsiX_eq_diagonal, Matrix.mulVec_diagonal]

@[simp, grind =]
theorem mulVec_derivGenPsiY (Nx Ny : ℕ) (v : Fin Ny × Fin Nx → ℂ) (p : Fin Ny × Fin Nx) :
    (derivGenPsiY Nx Ny *ᵥ v) p = Complex.I * ((p.1 : ℕ) : ℂ) * v p := by
  rw [derivGenPsiY_eq_diagonal, Matrix.mulVec_diagonal]

/-- Helper derivative for $t \mapsto \exp(j c t)$ with respect to a real parameter $t$. -/
private theorem hasDerivAt_exp_I_mul_const (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ Complex.exp (Complex.I * (t' : ℂ) * c))
      (Complex.I * c * Complex.exp (Complex.I * (t : ℂ) * c)) t := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ (t' : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t' : ℝ ↦ Complex.I * (t' : ℂ) * c) (Complex.I * c) t := by
    convert (h1.const_mul Complex.I).mul_const c using 1
    ring
  have h3 := h2.cexp
  convert h3 using 1
  ring

/-- Entrywise derivative $\frac{\partial [\boldsymbol{a}_x(\psi_x)]_{n_x}}{\partial \psi_x} =
[j \mathbf{D}_x \boldsymbol{a}_x(\psi_x)]_{n_x}$. -/
theorem hasDerivAt_steeringVecX_apply (Nx : ℕ) (ψx : ℝ) (nx : Fin Nx) :
    HasDerivAt (fun ψx' : ℝ ↦ steeringVecX Nx ψx' nx)
      ((Complex.I • diagDx Nx *ᵥ steeringVecX Nx ψx) nx) ψx := by
  rw [Pi.smul_apply, mulVec_diagDx, smul_eq_mul, steeringVecX_apply, ← mul_assoc]
  exact hasDerivAt_exp_I_mul_const ((nx : ℕ) : ℂ) ψx

/-- Vector derivative $\frac{\partial \boldsymbol{a}_x(\psi_x)}{\partial \psi_x} =
j \mathbf{D}_x \boldsymbol{a}_x(\psi_x)$. -/
theorem hasDerivAt_steeringVecX (Nx : ℕ) (ψx : ℝ) :
    HasDerivAt (steeringVecX Nx) (Complex.I • diagDx Nx *ᵥ steeringVecX Nx ψx) ψx := by
  rw [hasDerivAt_pi]
  exact hasDerivAt_steeringVecX_apply Nx ψx

/-- Entrywise derivative $\frac{\partial [\boldsymbol{a}_y(\psi_y)]_{n_y}}{\partial \psi_y} =
[j \mathbf{D}_y \boldsymbol{a}_y(\psi_y)]_{n_y}$. -/
theorem hasDerivAt_steeringVecY_apply (Ny : ℕ) (ψy : ℝ) (ny : Fin Ny) :
    HasDerivAt (fun ψy' : ℝ ↦ steeringVecY Ny ψy' ny)
      ((Complex.I • diagDy Ny *ᵥ steeringVecY Ny ψy) ny) ψy := by
  rw [Pi.smul_apply, mulVec_diagDy, smul_eq_mul, steeringVecY_apply, ← mul_assoc]
  exact hasDerivAt_exp_I_mul_const ((ny : ℕ) : ℂ) ψy

/-- Vector derivative $\frac{\partial \boldsymbol{a}_y(\psi_y)}{\partial \psi_y} =
j \mathbf{D}_y \boldsymbol{a}_y(\psi_y)$. -/
theorem hasDerivAt_steeringVecY (Ny : ℕ) (ψy : ℝ) :
    HasDerivAt (steeringVecY Ny) (Complex.I • diagDy Ny *ᵥ steeringVecY Ny ψy) ψy := by
  rw [hasDerivAt_pi]
  exact hasDerivAt_steeringVecY_apply Ny ψy

/-- Kronecker derivative factorization
$\boldsymbol{a}_y(\psi_y) \otimes (j \mathbf{D}_x \boldsymbol{a}_x(\psi_x)) =
\mathbf{D}_{\psi_x} \boldsymbol{a}(\psi_x, \psi_y)$. -/
theorem kronecker_deriv_steeringVec2D_psiX (Nx Ny : ℕ) (ψx ψy : ℝ) :
    (fun p : Fin Ny × Fin Nx ↦
      steeringVecY Ny ψy p.1 * (Complex.I • diagDx Nx *ᵥ steeringVecX Nx ψx) p.2) =
      derivGenPsiX Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy := by
  ext p
  rw [mulVec_derivGenPsiX, Pi.smul_apply, mulVec_diagDx,
    steeringVec2D_apply, smul_eq_mul]
  ring

/-- Kronecker derivative factorization
$(j \mathbf{D}_y \boldsymbol{a}_y(\psi_y)) \otimes \boldsymbol{a}_x(\psi_x) =
\mathbf{D}_{\psi_y} \boldsymbol{a}(\psi_x, \psi_y)$. -/
theorem kronecker_deriv_steeringVec2D_psiY (Nx Ny : ℕ) (ψx ψy : ℝ) :
    (fun p : Fin Ny × Fin Nx ↦
      (Complex.I • diagDy Ny *ᵥ steeringVecY Ny ψy) p.1 * steeringVecX Nx ψx p.2) =
      derivGenPsiY Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy := by
  ext p
  rw [mulVec_derivGenPsiY, Pi.smul_apply, mulVec_diagDy,
    steeringVec2D_apply, smul_eq_mul]
  ring

/-- Entrywise derivative of the 2D Kronecker steering vector with respect to $\psi_x$:
$\frac{\partial \boldsymbol{a}(\psi_x, \psi_y)}{\partial \psi_x} =
\mathbf{D}_{\psi_x} \boldsymbol{a}(\psi_x, \psi_y)$. -/
theorem hasDerivAt_steeringVec2D_psiX_apply (Nx Ny : ℕ) (ψx ψy : ℝ) (p : Fin Ny × Fin Nx) :
    HasDerivAt (fun ψx' : ℝ ↦ steeringVec2D Nx Ny ψx' ψy p)
      ((derivGenPsiX Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy) p) ψx := by
  rw [← kronecker_deriv_steeringVec2D_psiX]
  exact (hasDerivAt_steeringVecX_apply Nx ψx p.2).const_mul (steeringVecY Ny ψy p.1)

/-- Vector derivative $\frac{\partial \boldsymbol{a}(\psi_x, \psi_y)}{\partial \psi_x} =
\mathbf{D}_{\psi_x} \boldsymbol{a}(\psi_x, \psi_y)$. -/
theorem hasDerivAt_steeringVec2D_psiX (Nx Ny : ℕ) (ψx ψy : ℝ) :
    HasDerivAt (fun ψx' : ℝ ↦ steeringVec2D Nx Ny ψx' ψy)
      (derivGenPsiX Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy) ψx := by
  rw [hasDerivAt_pi]
  exact hasDerivAt_steeringVec2D_psiX_apply Nx Ny ψx ψy

/-- Entrywise derivative of the 2D Kronecker steering vector with respect to $\psi_y$:
$\frac{\partial \boldsymbol{a}(\psi_x, \psi_y)}{\partial \psi_y} =
\mathbf{D}_{\psi_y} \boldsymbol{a}(\psi_x, \psi_y)$. -/
theorem hasDerivAt_steeringVec2D_psiY_apply (Nx Ny : ℕ) (ψx ψy : ℝ) (p : Fin Ny × Fin Nx) :
    HasDerivAt (fun ψy' : ℝ ↦ steeringVec2D Nx Ny ψx ψy' p)
      ((derivGenPsiY Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy) p) ψy := by
  rw [← kronecker_deriv_steeringVec2D_psiY]
  exact (hasDerivAt_steeringVecY_apply Ny ψy p.1).mul_const (steeringVecX Nx ψx p.2)

/-- Vector derivative $\frac{\partial \boldsymbol{a}(\psi_x, \psi_y)}{\partial \psi_y} =
\mathbf{D}_{\psi_y} \boldsymbol{a}(\psi_x, \psi_y)$. -/
theorem hasDerivAt_steeringVec2D_psiY (Nx Ny : ℕ) (ψx ψy : ℝ) :
    HasDerivAt (fun ψy' : ℝ ↦ steeringVec2D Nx Ny ψx ψy')
      (derivGenPsiY Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy) ψy := by
  rw [hasDerivAt_pi]
  exact hasDerivAt_steeringVec2D_psiY_apply Nx Ny ψx ψy

/-- Electrical-angle derivative matrix
$\dot{\mathbf{A}}_{\psi_x}(\psi_x, \psi_y) = \mathbf{D}_{\psi_x} \mathbf{A} +
\mathbf{A} \mathbf{D}_{\psi_x}$ of the round-trip steering matrix with respect to $\psi_x$. -/
noncomputable def roundTripDerivPsiX (Nx Ny : ℕ) (ψx ψy : ℝ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  derivGenPsiX Nx Ny * roundTripSteering Nx Ny ψx ψy +
    roundTripSteering Nx Ny ψx ψy * derivGenPsiX Nx Ny

theorem roundTripDerivPsiX_def (Nx Ny : ℕ) (ψx ψy : ℝ) :
    roundTripDerivPsiX Nx Ny ψx ψy =
      derivGenPsiX Nx Ny * roundTripSteering Nx Ny ψx ψy +
        roundTripSteering Nx Ny ψx ψy * derivGenPsiX Nx Ny := by rfl

/-- Electrical-angle derivative matrix
$\dot{\mathbf{A}}_{\psi_y}(\psi_x, \psi_y) = \mathbf{D}_{\psi_y} \mathbf{A} +
\mathbf{A} \mathbf{D}_{\psi_y}$ of the round-trip steering matrix with respect to $\psi_y$. -/
noncomputable def roundTripDerivPsiY (Nx Ny : ℕ) (ψx ψy : ℝ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  derivGenPsiY Nx Ny * roundTripSteering Nx Ny ψx ψy +
    roundTripSteering Nx Ny ψx ψy * derivGenPsiY Nx Ny

theorem roundTripDerivPsiY_def (Nx Ny : ℕ) (ψx ψy : ℝ) :
    roundTripDerivPsiY Nx Ny ψx ψy =
      derivGenPsiY Nx Ny * roundTripSteering Nx Ny ψx ψy +
        roundTripSteering Nx Ny ψx ψy * derivGenPsiY Nx Ny := by rfl

@[simp, grind =]
theorem roundTripDerivPsiX_apply (Nx Ny : ℕ) (ψx ψy : ℝ) (p q : Fin Ny × Fin Nx) :
    roundTripDerivPsiX Nx Ny ψx ψy p q =
      (derivGenPsiX Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy) p * steeringVec2D Nx Ny ψx ψy q +
        steeringVec2D Nx Ny ψx ψy p * (derivGenPsiX Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy) q := by
  rw [roundTripDerivPsiX_def, Matrix.add_apply, derivGenPsiX_eq_diagonal,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, roundTripSteering_apply]
  ring

@[simp, grind =]
theorem roundTripDerivPsiY_apply (Nx Ny : ℕ) (ψx ψy : ℝ) (p q : Fin Ny × Fin Nx) :
    roundTripDerivPsiY Nx Ny ψx ψy p q =
      (derivGenPsiY Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy) p * steeringVec2D Nx Ny ψx ψy q +
        steeringVec2D Nx Ny ψx ψy p * (derivGenPsiY Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy) q := by
  rw [roundTripDerivPsiY_def, Matrix.add_apply, derivGenPsiY_eq_diagonal,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, roundTripSteering_apply]
  ring

/-- Outer-product decomposition
$(\mathbf{D}_{\psi_x}\boldsymbol{b})\boldsymbol{a}^\top +
\boldsymbol{b}(\mathbf{D}_{\psi_x}\boldsymbol{a})^\top =
\mathbf{D}_{\psi_x}\mathbf{A} + \mathbf{A}\mathbf{D}_{\psi_x}$,
derived using the symmetry $\mathbf{D}_{\psi_x}^\top = \mathbf{D}_{\psi_x}$. -/
theorem vecMulVec_derivGenPsiX_eq_roundTripDerivPsiX (Nx Ny : ℕ) (ψx ψy : ℝ) :
    Matrix.vecMulVec (derivGenPsiX Nx Ny *ᵥ rxSteeringVec2D Nx Ny ψx ψy)
        (steeringVec2D Nx Ny ψx ψy) +
      Matrix.vecMulVec (rxSteeringVec2D Nx Ny ψx ψy)
        (derivGenPsiX Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy) =
      roundTripDerivPsiX Nx Ny ψx ψy := by
  ext p q
  simp [Matrix.vecMulVec_apply]

/-- Outer-product decomposition
$(\mathbf{D}_{\psi_y}\boldsymbol{b})\boldsymbol{a}^\top +
\boldsymbol{b}(\mathbf{D}_{\psi_y}\boldsymbol{a})^\top =
\mathbf{D}_{\psi_y}\mathbf{A} + \mathbf{A}\mathbf{D}_{\psi_y}$,
derived using the symmetry $\mathbf{D}_{\psi_y}^\top = \mathbf{D}_{\psi_y}$. -/
theorem vecMulVec_derivGenPsiY_eq_roundTripDerivPsiY (Nx Ny : ℕ) (ψx ψy : ℝ) :
    Matrix.vecMulVec (derivGenPsiY Nx Ny *ᵥ rxSteeringVec2D Nx Ny ψx ψy)
        (steeringVec2D Nx Ny ψx ψy) +
      Matrix.vecMulVec (rxSteeringVec2D Nx Ny ψx ψy)
        (derivGenPsiY Nx Ny *ᵥ steeringVec2D Nx Ny ψx ψy) =
      roundTripDerivPsiY Nx Ny ψx ψy := by
  ext p q
  simp [Matrix.vecMulVec_apply]

@[simp, grind =]
theorem transpose_roundTripDerivPsiX (Nx Ny : ℕ) (ψx ψy : ℝ) :
    (roundTripDerivPsiX Nx Ny ψx ψy)ᵀ = roundTripDerivPsiX Nx Ny ψx ψy := by
  rw [roundTripDerivPsiX_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_derivGenPsiX, transpose_roundTripSteering, add_comm]

@[simp, grind =]
theorem transpose_roundTripDerivPsiY (Nx Ny : ℕ) (ψx ψy : ℝ) :
    (roundTripDerivPsiY Nx Ny ψx ψy)ᵀ = roundTripDerivPsiY Nx Ny ψx ψy := by
  rw [roundTripDerivPsiY_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_derivGenPsiY, transpose_roundTripSteering, add_comm]

/-- Entrywise derivative of the round-trip steering matrix $\mathbf{A}(\psi_x, \psi_y)$ with
respect to $\psi_x$:
$\frac{\partial \mathbf{A}}{\partial \psi_x} = \mathbf{D}_{\psi_x}\mathbf{A} +
\mathbf{A}\mathbf{D}_{\psi_x}$. -/
theorem hasDerivAt_roundTripSteering_psiX (Nx Ny : ℕ) (ψx ψy : ℝ) (p q : Fin Ny × Fin Nx) :
    HasDerivAt (fun ψx' : ℝ ↦ roundTripSteering Nx Ny ψx' ψy p q)
      (roundTripDerivPsiX Nx Ny ψx ψy p q) ψx := by
  rw [roundTripDerivPsiX_apply]
  exact (hasDerivAt_steeringVec2D_psiX_apply Nx Ny ψx ψy p).mul
    (hasDerivAt_steeringVec2D_psiX_apply Nx Ny ψx ψy q)

/-- Entrywise derivative of the round-trip steering matrix $\mathbf{A}(\psi_x, \psi_y)$ with
respect to $\psi_y$:
$\frac{\partial \mathbf{A}}{\partial \psi_y} = \mathbf{D}_{\psi_y}\mathbf{A} +
\mathbf{A}\mathbf{D}_{\psi_y}$. -/
theorem hasDerivAt_roundTripSteering_psiY (Nx Ny : ℕ) (ψx ψy : ℝ) (p q : Fin Ny × Fin Nx) :
    HasDerivAt (fun ψy' : ℝ ↦ roundTripSteering Nx Ny ψx ψy' p q)
      (roundTripDerivPsiY Nx Ny ψx ψy p q) ψy := by
  rw [roundTripDerivPsiY_apply]
  exact (hasDerivAt_steeringVec2D_psiY_apply Nx Ny ψx ψy p).mul
    (hasDerivAt_steeringVec2D_psiY_apply Nx Ny ψx ψy q)

/-! ### Physical-Angle Partial Derivatives and Chain Rule -/

/-- Partial derivative $\frac{\partial \psi_x}{\partial \vartheta} =
\kappa d_x \cos\vartheta \cos\varphi$. -/
noncomputable def psiXDerivTheta (κ dx ϑ φ : ℝ) : ℝ :=
  κ * dx * Real.cos ϑ * Real.cos φ

theorem psiXDerivTheta_def (κ dx ϑ φ : ℝ) :
    psiXDerivTheta κ dx ϑ φ = κ * dx * Real.cos ϑ * Real.cos φ := by rfl

/-- Partial derivative $\frac{\partial \psi_y}{\partial \vartheta} =
\kappa d_y \cos\vartheta \sin\varphi$. -/
noncomputable def psiYDerivTheta (κ dy ϑ φ : ℝ) : ℝ :=
  κ * dy * Real.cos ϑ * Real.sin φ

theorem psiYDerivTheta_def (κ dy ϑ φ : ℝ) :
    psiYDerivTheta κ dy ϑ φ = κ * dy * Real.cos ϑ * Real.sin φ := by rfl

/-- Partial derivative $\frac{\partial \psi_x}{\partial \varphi} =
-\kappa d_x \sin\vartheta \sin\varphi$. -/
noncomputable def psiXDerivPhi (κ dx ϑ φ : ℝ) : ℝ :=
  -κ * dx * Real.sin ϑ * Real.sin φ

theorem psiXDerivPhi_def (κ dx ϑ φ : ℝ) :
    psiXDerivPhi κ dx ϑ φ = -κ * dx * Real.sin ϑ * Real.sin φ := by rfl

/-- Partial derivative $\frac{\partial \psi_y}{\partial \varphi} =
\kappa d_y \sin\vartheta \cos\varphi$. -/
noncomputable def psiYDerivPhi (κ dy ϑ φ : ℝ) : ℝ :=
  κ * dy * Real.sin ϑ * Real.cos φ

theorem psiYDerivPhi_def (κ dy ϑ φ : ℝ) :
    psiYDerivPhi κ dy ϑ φ = κ * dy * Real.sin ϑ * Real.cos φ := by rfl

/-- Calculus proof that $\frac{\partial \psi_x}{\partial \vartheta} =
\kappa d_x \cos\vartheta \cos\varphi$. -/
theorem hasDerivAt_psiX_theta (κ dx ϑ φ : ℝ) :
    HasDerivAt (fun ϑ' : ℝ ↦ psiX κ dx ϑ' φ) (psiXDerivTheta κ dx ϑ φ) ϑ := by
  unfold psiX psiXDerivTheta
  exact ((Real.hasDerivAt_sin ϑ).const_mul (κ * dx)).mul_const (Real.cos φ)

/-- Calculus proof that $\frac{\partial \psi_y}{\partial \vartheta} =
\kappa d_y \cos\vartheta \sin\varphi$. -/
theorem hasDerivAt_psiY_theta (κ dy ϑ φ : ℝ) :
    HasDerivAt (fun ϑ' : ℝ ↦ psiY κ dy ϑ' φ) (psiYDerivTheta κ dy ϑ φ) ϑ := by
  unfold psiY psiYDerivTheta
  exact ((Real.hasDerivAt_sin ϑ).const_mul (κ * dy)).mul_const (Real.sin φ)

/-- Calculus proof that $\frac{\partial \psi_x}{\partial \varphi} =
-\kappa d_x \sin\vartheta \sin\varphi$. -/
theorem hasDerivAt_psiX_phi (κ dx ϑ φ : ℝ) :
    HasDerivAt (fun φ' : ℝ ↦ psiX κ dx ϑ φ') (psiXDerivPhi κ dx ϑ φ) φ := by
  unfold psiX psiXDerivPhi
  convert (Real.hasDerivAt_cos φ).const_mul (κ * dx * Real.sin ϑ) using 1
  ring

/-- Calculus proof that $\frac{\partial \psi_y}{\partial \varphi} =
\kappa d_y \sin\vartheta \cos\varphi$. -/
theorem hasDerivAt_psiY_phi (κ dy ϑ φ : ℝ) :
    HasDerivAt (fun φ' : ℝ ↦ psiY κ dy ϑ φ') (psiYDerivPhi κ dy ϑ φ) φ := by
  unfold psiY psiYDerivPhi
  exact (Real.hasDerivAt_sin φ).const_mul (κ * dy * Real.sin ϑ)

/-- Elevation-angle derivative matrix
$\dot{\mathbf{A}}_{\vartheta} = \frac{\partial \psi_x}{\partial \vartheta}
\frac{\partial \mathbf{A}}{\partial \psi_x} +
\frac{\partial \psi_y}{\partial \vartheta} \frac{\partial \mathbf{A}}{\partial \psi_y}$. -/
noncomputable def roundTripDerivTheta (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (psiXDerivTheta κ dx ϑ φ : ℂ) •
      roundTripDerivPsiX Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ) +
    (psiYDerivTheta κ dy ϑ φ : ℂ) •
      roundTripDerivPsiY Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ)

theorem roundTripDerivTheta_def (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ) :
    roundTripDerivTheta Nx Ny κ dx dy ϑ φ =
      (psiXDerivTheta κ dx ϑ φ : ℂ) •
          roundTripDerivPsiX Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ) +
        (psiYDerivTheta κ dy ϑ φ : ℂ) •
          roundTripDerivPsiY Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ) := by rfl

/-- Azimuth-angle derivative matrix
$\dot{\mathbf{A}}_{\varphi} = \frac{\partial \psi_x}{\partial \varphi}
\frac{\partial \mathbf{A}}{\partial \psi_x} +
\frac{\partial \psi_y}{\partial \varphi} \frac{\partial \mathbf{A}}{\partial \psi_y}$. -/
noncomputable def roundTripDerivPhi (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℂ :=
  (psiXDerivPhi κ dx ϑ φ : ℂ) •
      roundTripDerivPsiX Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ) +
    (psiYDerivPhi κ dy ϑ φ : ℂ) •
      roundTripDerivPsiY Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ)

theorem roundTripDerivPhi_def (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ) :
    roundTripDerivPhi Nx Ny κ dx dy ϑ φ =
      (psiXDerivPhi κ dx ϑ φ : ℂ) •
          roundTripDerivPsiX Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ) +
        (psiYDerivPhi κ dy ϑ φ : ℂ) •
          roundTripDerivPsiY Nx Ny (psiX κ dx ϑ φ) (psiY κ dy ϑ φ) := by rfl

@[simp, grind =]
theorem transpose_roundTripDerivTheta (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ) :
    (roundTripDerivTheta Nx Ny κ dx dy ϑ φ)ᵀ = roundTripDerivTheta Nx Ny κ dx dy ϑ φ := by
  rw [roundTripDerivTheta_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, transpose_roundTripDerivPsiX, transpose_roundTripDerivPsiY]

@[simp, grind =]
theorem transpose_roundTripDerivPhi (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ) :
    (roundTripDerivPhi Nx Ny κ dx dy ϑ φ)ᵀ = roundTripDerivPhi Nx Ny κ dx dy ϑ φ := by
  rw [roundTripDerivPhi_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, transpose_roundTripDerivPsiX, transpose_roundTripDerivPsiY]

/-- Helper chain-rule lemma for a complex exponential of two real-valued differentiable phase
functions $\psi_x(t)$ and $\psi_y(t)$. -/
private theorem hasDerivAt_steeringVec2D_comp {ψx ψy : ℝ → ℝ} {dψx dψy : ℝ} {t : ℝ}
    (Nx Ny : ℕ) (p : Fin Ny × Fin Nx)
    (hx : HasDerivAt ψx dψx t) (hy : HasDerivAt ψy dψy t) :
    HasDerivAt (fun t' : ℝ ↦ steeringVec2D Nx Ny (ψx t') (ψy t') p)
      ((dψx : ℂ) * (derivGenPsiX Nx Ny *ᵥ steeringVec2D Nx Ny (ψx t) (ψy t)) p +
        (dψy : ℂ) * (derivGenPsiY Nx Ny *ᵥ steeringVec2D Nx Ny (ψx t) (ψy t)) p) t := by
  have hY : HasDerivAt (fun t' : ℝ ↦ steeringVecY Ny (ψy t') p.1)
      ((dψy : ℂ) * ((Complex.I • diagDy Ny *ᵥ steeringVecY Ny (ψy t)) p.1)) t := by
    have hcomp := (hasDerivAt_steeringVecY_apply Ny (ψy t) p.1).scomp t hy
    rw [Complex.real_smul] at hcomp
    exact hcomp
  have hX : HasDerivAt (fun t' : ℝ ↦ steeringVecX Nx (ψx t') p.2)
      ((dψx : ℂ) * ((Complex.I • diagDx Nx *ᵥ steeringVecX Nx (ψx t)) p.2)) t := by
    have hcomp := (hasDerivAt_steeringVecX_apply Nx (ψx t) p.2).scomp t hx
    rw [Complex.real_smul] at hcomp
    exact hcomp
  have h_eq : (dψx : ℂ) * (derivGenPsiX Nx Ny *ᵥ steeringVec2D Nx Ny (ψx t) (ψy t)) p +
      (dψy : ℂ) * (derivGenPsiY Nx Ny *ᵥ steeringVec2D Nx Ny (ψx t) (ψy t)) p =
      ((dψy : ℂ) * (Complex.I • diagDy Ny *ᵥ steeringVecY Ny (ψy t)) p.1) *
        steeringVecX Nx (ψx t) p.2 +
      steeringVecY Ny (ψy t) p.1 *
        ((dψx : ℂ) * (Complex.I • diagDx Nx *ᵥ steeringVecX Nx (ψx t)) p.2) := by
    rw [mulVec_derivGenPsiX, mulVec_derivGenPsiY, Pi.smul_apply, Pi.smul_apply,
      mulVec_diagDx, mulVec_diagDy, steeringVec2D_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [h_eq]
  exact hY.mul hX

/-- Helper chain-rule lemma for the $(p, q)$-entry of `roundTripSteering` composed with two
differentiable electrical-angle trajectories $\psi_x(t)$ and $\psi_y(t)$. -/
private theorem hasDerivAt_roundTripSteering_comp {ψx ψy : ℝ → ℝ} {dψx dψy : ℝ} {t : ℝ}
    (Nx Ny : ℕ) (p q : Fin Ny × Fin Nx)
    (hx : HasDerivAt ψx dψx t) (hy : HasDerivAt ψy dψy t) :
    HasDerivAt (fun t' : ℝ ↦ roundTripSteering Nx Ny (ψx t') (ψy t') p q)
      (((dψx : ℂ) • roundTripDerivPsiX Nx Ny (ψx t) (ψy t) +
        (dψy : ℂ) • roundTripDerivPsiY Nx Ny (ψx t) (ψy t)) p q) t := by
  have hp := hasDerivAt_steeringVec2D_comp Nx Ny p hx hy
  have hq := hasDerivAt_steeringVec2D_comp Nx Ny q hx hy
  have h_eq : ((dψx : ℂ) • roundTripDerivPsiX Nx Ny (ψx t) (ψy t) +
      (dψy : ℂ) • roundTripDerivPsiY Nx Ny (ψx t) (ψy t)) p q =
      ((dψx : ℂ) * (derivGenPsiX Nx Ny *ᵥ steeringVec2D Nx Ny (ψx t) (ψy t)) p +
        (dψy : ℂ) * (derivGenPsiY Nx Ny *ᵥ steeringVec2D Nx Ny (ψx t) (ψy t)) p) *
        steeringVec2D Nx Ny (ψx t) (ψy t) q +
      steeringVec2D Nx Ny (ψx t) (ψy t) p *
        ((dψx : ℂ) * (derivGenPsiX Nx Ny *ᵥ steeringVec2D Nx Ny (ψx t) (ψy t)) q +
        (dψy : ℂ) * (derivGenPsiY Nx Ny *ᵥ steeringVec2D Nx Ny (ψx t) (ψy t)) q) := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      roundTripDerivPsiX_apply, roundTripDerivPsiY_apply]
    ring
  rw [h_eq]
  exact hp.mul hq

/-- Chain-rule proof that the derivative of the per-target round-trip steering matrix with respect
to the elevation angle $\vartheta$ is $\dot{\mathbf{A}}_\vartheta =
\frac{\partial \psi_x}{\partial \vartheta} \frac{\partial \mathbf{A}}{\partial \psi_x} +
\frac{\partial \psi_y}{\partial \vartheta} \frac{\partial \mathbf{A}}{\partial \psi_y}$. -/
theorem hasDerivAt_targetRoundTripSteering_theta (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ)
    (p q : Fin Ny × Fin Nx) :
    HasDerivAt (fun ϑ' : ℝ ↦ targetRoundTripSteering Nx Ny κ dx dy ϑ' φ p q)
      (roundTripDerivTheta Nx Ny κ dx dy ϑ φ p q) ϑ :=
  hasDerivAt_roundTripSteering_comp Nx Ny p q
    (hasDerivAt_psiX_theta κ dx ϑ φ) (hasDerivAt_psiY_theta κ dy ϑ φ)

/-- Chain-rule proof that the derivative of the per-target round-trip steering matrix with respect
to the azimuth angle $\varphi$ is $\dot{\mathbf{A}}_\varphi =
\frac{\partial \psi_x}{\partial \varphi} \frac{\partial \mathbf{A}}{\partial \psi_x} +
\frac{\partial \psi_y}{\partial \varphi} \frac{\partial \mathbf{A}}{\partial \psi_y}$. -/
theorem hasDerivAt_targetRoundTripSteering_phi (Nx Ny : ℕ) (κ dx dy ϑ φ : ℝ)
    (p q : Fin Ny × Fin Nx) :
    HasDerivAt (fun φ' : ℝ ↦ targetRoundTripSteering Nx Ny κ dx dy ϑ φ' p q)
      (roundTripDerivPhi Nx Ny κ dx dy ϑ φ p q) φ :=
  hasDerivAt_roundTripSteering_comp Nx Ny p q
    (hasDerivAt_psiX_phi κ dx ϑ φ) (hasDerivAt_psiY_phi κ dy ϑ φ)

end Papers.arxiv_2605_21020
