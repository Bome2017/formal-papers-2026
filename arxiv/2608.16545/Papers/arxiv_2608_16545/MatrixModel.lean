module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva-Maria Graefe, "Imaginary Barrier, Real
   Transfer: Non-Hermitian Dynamical Tunnelling", arXiv:2608.16545 (v1),
   https://arxiv.org/abs/2608.16545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Complex.Sqrt

/-!
# Minimal 3 x 3 Non-Hermitian Matrix Model

Formalization of the minimal three-state non-Hermitian matrix model from Eva-Maria Graefe,
*"Imaginary Barrier, Real Transfer: Non-Hermitian Dynamical Tunnelling"* (`arXiv:2608.16545v1`),
under standard Lean axioms.

## Main declarations

* `threeSiteHamiltonian`: `3 × 3` matrix Hamiltonian `K` with coupling `v` and loss `γ`.
* `leftSiteVec`, `centerSiteVec`, `rightSiteVec`, `antisymEigvec`, `antisymUnitVec`: site basis
  and antisymmetric zero-mode vectors in `EuclideanSpace ℂ (Fin 3)`.
* `eigZero`, `eigPlus`, `eigMinus`: eigenvalues `0` and `-iγ ± √(2v² - γ²)`.
* `charpoly_threeSiteHamiltonian`, `hasEigenvalue_toEuclideanLin_iff`: spectrum of `K`.
* `paper_eigvecPlus_erratum`, `paper_eigvecMinus_erratum`: Case-1 erratum disproofs for
  Eq. (`eqn_3x3eigvec`).
* `eigvecPlus`, `eigvecMinus`, `eigenspace_*_eq_span`: repaired eigenvectors `(v, -λ_±, v)^T`
  and exact 1-dimensional eigenspaces.
* `not_diagonalizable_matrix_at_ep`, `iSup_eigenspace_ne_top_at_ep`: exceptional point
  non-diagonalizability at `γ = √2 * v`.
* `diagBasisMatrix`, `threeSiteHamiltonian_eq_conj_diagonal`: diagonalization away from `√2 * v`.
* `eigPlus_im_neg`, `eigMinus_im_neg`, `tendsto_eigPlus_im_atTop`,
  `tendsto_eigMinus_im_atTop`: negative imaginary parts and resonance trapping as `γ → ∞`.

## Source correspondence

* `dynamical_tunneling_absorbing_barrier.tex:120-137` (Eqs. `eqn-Ham3x3`, `eqn_3x3eigvec`,
  Fig. `fig_3x3_eig`), and `dynamical_tunneling_absorbing_barrier.tex:146-149`.

## Formalization Notes

* Eq. (`eqn_3x3eigvec`) (`dynamical_tunneling_absorbing_barrier.tex:134-135`, `arXiv:2608.16545v1`)
  writes `φ_± = (v, λ_±, v)^T` for the eigenvectors of `K`. Since Eq. (`eqn-Ham3x3`) has `-v`
  off-diagonals, `(K *ᵥ φ_±)_0 = -v λ_±`, so `K *ᵥ φ_± ≠ λ_± • φ_±` (and for `v > 0, γ > 0`,
  `φ_±` is not an eigenvector for any eigenvalue). The true eigenvectors are `(v, -λ_±, v)^T`.
-/

public section

namespace Papers.arxiv_2608_16545

open scoped ComplexOrder Matrix

/-! ### Hamiltonian Matrix and Canonical Site Vectors -/

/-- The `3 × 3` non-Hermitian tight-binding Hamiltonian with coupling `v` and central loss `γ`. -/
def threeSiteHamiltonian (v γ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, -(v : ℂ), 0], ![-(v : ℂ), -2 * Complex.I * (γ : ℂ), -(v : ℂ)], ![0, -(v : ℂ), 0]]

theorem threeSiteHamiltonian_def (v γ : ℝ) :
    threeSiteHamiltonian v γ = Matrix.of
      ![![0, -(v : ℂ), 0], ![-(v : ℂ), -2 * Complex.I * (γ : ℂ), -(v : ℂ)],
        ![0, -(v : ℂ), 0]] := by
  rfl

@[simp]
theorem threeSiteHamiltonian_apply (v γ : ℝ) (i j : Fin 3) :
    threeSiteHamiltonian v γ i j =
      ![![0, -(v : ℂ), 0], ![-(v : ℂ), -2 * Complex.I * (γ : ℂ), -(v : ℂ)],
        ![0, -(v : ℂ), 0]] i j := by
  rfl

/-- Unit vector localized at the left site (`index 0`). -/
noncomputable def leftSiteVec : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
theorem leftSiteVec_def : leftSiteVec = EuclideanSpace.single 0 1 := by rfl
@[simp] theorem leftSiteVec_apply (i : Fin 3) : leftSiteVec i = if i = 0 then 1 else 0 := by
  simp [leftSiteVec]

/-- Unit vector localized at the central absorbing site (`index 1`). -/
noncomputable def centerSiteVec : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
theorem centerSiteVec_def : centerSiteVec = EuclideanSpace.single 1 1 := by rfl
@[simp] theorem centerSiteVec_apply (i : Fin 3) : centerSiteVec i = if i = 1 then 1 else 0 := by
  simp [centerSiteVec]

/-- Unit vector localized at the right site (`index 2`). -/
noncomputable def rightSiteVec : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
theorem rightSiteVec_def : rightSiteVec = EuclideanSpace.single 2 1 := by rfl
@[simp] theorem rightSiteVec_apply (i : Fin 3) : rightSiteVec i = if i = 2 then 1 else 0 := by
  simp [rightSiteVec]

/-- Unnormalized antisymmetric zero-energy eigenvector `(1, 0, -1)^T`. -/
def antisymEigvec : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![(1 : ℂ), 0, -1]
theorem antisymEigvec_def : antisymEigvec = WithLp.toLp 2 ![(1 : ℂ), 0, -1] := by rfl
@[simp] theorem antisymEigvec_apply (i : Fin 3) : antisymEigvec i = ![(1 : ℂ), 0, -1] i := by rfl
theorem antisymEigvec_one : antisymEigvec 1 = 0 := by rfl
theorem antisymEigvec_ne_zero : antisymEigvec ≠ 0 := by
  intro h; have h0 : antisymEigvec 0 = 0 := by rw [h]; rfl
  simp at h0

/-- Normalized antisymmetric zero-energy eigenvector `(1 / √2) • (1, 0, -1)^T`. -/
noncomputable def antisymUnitVec : EuclideanSpace ℂ (Fin 3) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • antisymEigvec
theorem antisymUnitVec_def : antisymUnitVec = ((Real.sqrt 2)⁻¹ : ℂ) • antisymEigvec := by rfl
@[simp] theorem antisymUnitVec_apply (i : Fin 3) :
    antisymUnitVec i = ((Real.sqrt 2)⁻¹ : ℂ) * ![(1 : ℂ), 0, -1] i := by rfl
theorem antisymUnitVec_one : antisymUnitVec 1 = 0 := by simp
theorem norm_antisymUnitVec : ‖antisymUnitVec‖ = 1 := by
  have hsq : ‖antisymUnitVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [antisymUnitVec_apply]; norm_num
  nlinarith [norm_nonneg antisymUnitVec]

/-! ### Eigenvalues and Characteristic Polynomial -/

/-- The dark-state eigenvalue `λ₀ = 0`. -/
def eigZero : ℂ := 0
theorem eigZero_def : eigZero = 0 := by rfl
@[simp] theorem eigZero_eq_zero : eigZero = 0 := by rfl

/-- The symmetric branch eigenvalue `λ₊ = -iγ + √(2v² - γ²)`. -/
noncomputable def eigPlus (v γ : ℝ) : ℂ :=
  -Complex.I * (γ : ℂ) + Complex.sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ)
theorem eigPlus_def (v γ : ℝ) :
    eigPlus v γ = -Complex.I * (γ : ℂ) + Complex.sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ) := by rfl

/-- The second symmetric branch eigenvalue `λ₋ = -iγ - √(2v² - γ²)`. -/
noncomputable def eigMinus (v γ : ℝ) : ℂ :=
  -Complex.I * (γ : ℂ) - Complex.sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ)
theorem eigMinus_def (v γ : ℝ) :
    eigMinus v γ = -Complex.I * (γ : ℂ) - Complex.sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ) := by rfl

theorem eigPlus_sq_add (v γ : ℝ) :
    eigPlus v γ ^ 2 + 2 * Complex.I * (γ : ℂ) * eigPlus v γ - 2 * (v : ℂ) ^ 2 = 0 := by
  rw [eigPlus_def]
  have hsq := Complex.sq_sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ)
  have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  push_cast at hsq ⊢; linear_combination hsq - (γ : ℂ) ^ 2 * hI

theorem eigMinus_sq_add (v γ : ℝ) :
    eigMinus v γ ^ 2 + 2 * Complex.I * (γ : ℂ) * eigMinus v γ - 2 * (v : ℂ) ^ 2 = 0 := by
  rw [eigMinus_def]
  have hsq := Complex.sq_sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ)
  have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  push_cast at hsq ⊢; linear_combination hsq - (γ : ℂ) ^ 2 * hI

theorem eigPlus_add_eigMinus (v γ : ℝ) :
    eigPlus v γ + eigMinus v γ = -2 * Complex.I * (γ : ℂ) := by
  rw [eigPlus_def, eigMinus_def]; ring

theorem eigPlus_mul_eigMinus (v γ : ℝ) :
    eigPlus v γ * eigMinus v γ = -2 * (v : ℂ) ^ 2 := by
  rw [eigPlus_def, eigMinus_def]
  have hsq := Complex.sq_sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ)
  have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  push_cast at hsq ⊢; linear_combination -hsq + (γ : ℂ) ^ 2 * hI

theorem eigPlus_sub_eigMinus (v γ : ℝ) :
    eigPlus v γ - eigMinus v γ = 2 * Complex.sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ) := by
  rw [eigPlus_def, eigMinus_def]; ring

theorem eigPlus_ne_zero {v : ℝ} (hv : v ≠ 0) (γ : ℝ) : eigPlus v γ ≠ 0 := by
  intro h; have hmul := eigPlus_mul_eigMinus v γ; rw [h, zero_mul] at hmul
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hv))) hmul.symm

theorem eigMinus_ne_zero {v : ℝ} (hv : v ≠ 0) (γ : ℝ) : eigMinus v γ ≠ 0 := by
  intro h; have hmul := eigPlus_mul_eigMinus v γ; rw [h, mul_zero] at hmul
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hv))) hmul.symm

theorem eigPlus_ne_eigMinus {v γ : ℝ} (h : 2 * v ^ 2 - γ ^ 2 ≠ 0) :
    eigPlus v γ ≠ eigMinus v γ := by
  intro heq
  have hsub := eigPlus_sub_eigMinus v γ; rw [heq, sub_self] at hsub
  have hsqrt : Complex.sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ) = 0 :=
    mul_left_cancel₀ (two_ne_zero' ℂ) (by simpa using hsub.symm)
  have hsq := Complex.sq_sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ)
  rw [hsqrt, zero_pow two_ne_zero] at hsq
  exact Complex.ofReal_ne_zero.mpr h hsq.symm

theorem charpoly_threeSiteHamiltonian (v γ : ℝ) :
    (threeSiteHamiltonian v γ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C (2 * Complex.I * (γ : ℂ)) * Polynomial.X -
        Polynomial.C (2 * (v : ℂ) ^ 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, threeSiteHamiltonian_apply,
    map_mul, map_pow, map_ofNat]
  ring

theorem charpoly_threeSiteHamiltonian_eq_prod (v γ : ℝ) :
    (threeSiteHamiltonian v γ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (eigPlus v γ)) *
        (Polynomial.X - Polynomial.C (eigMinus v γ)) := by
  rw [charpoly_threeSiteHamiltonian]
  have hCadd : Polynomial.C (eigPlus v γ) + Polynomial.C (eigMinus v γ) =
      -Polynomial.C (2 * Complex.I * (γ : ℂ)) := by
    rw [← map_add, eigPlus_add_eigMinus, ← map_neg]; congr 1; ring
  have hCmul : Polynomial.C (eigPlus v γ) * Polynomial.C (eigMinus v γ) =
      -Polynomial.C (2 * (v : ℂ) ^ 2) := by
    rw [← map_mul, eigPlus_mul_eigMinus, ← map_neg]; congr 1; ring
  linear_combination Polynomial.X ^ 2 * hCadd - Polynomial.X * hCmul

theorem hasEigenvalue_toEuclideanLin_iff (v γ : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (threeSiteHamiltonian v γ).toEuclideanLin μ ↔
      μ = 0 ∨ μ = eigPlus v γ ∨ μ = eigMinus v γ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.charpoly_toLin, charpoly_threeSiteHamiltonian_eq_prod]
  simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero, or_assoc]

/-! ### Antisymmetric Mode, Case-1 Erratum Disproof, and Repaired Eigenvectors -/

theorem mulVec_antisymEigvec (v γ : ℝ) : threeSiteHamiltonian v γ *ᵥ ![(1 : ℂ), 0, -1] = 0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem toEuclideanLin_antisymEigvec (v γ : ℝ) :
    (threeSiteHamiltonian v γ).toEuclideanLin antisymEigvec = 0 := by
  ext i; rw [Matrix.toLpLin_apply, antisymEigvec_def]; simp [mulVec_antisymEigvec]

theorem hasEigenvector_zero_antisymEigvec (v γ : ℝ) :
    Module.End.HasEigenvector (threeSiteHamiltonian v γ).toEuclideanLin 0 antisymEigvec := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, zero_smul]
  exact ⟨toEuclideanLin_antisymEigvec v γ, antisymEigvec_ne_zero⟩

theorem toEuclideanLin_antisymUnitVec (v γ : ℝ) :
    (threeSiteHamiltonian v γ).toEuclideanLin antisymUnitVec = 0 := by
  rw [antisymUnitVec_def, map_smul, toEuclideanLin_antisymEigvec, smul_zero]

theorem hasEigenvector_zero_antisymUnitVec (v γ : ℝ) :
    Module.End.HasEigenvector (threeSiteHamiltonian v γ).toEuclideanLin 0 antisymUnitVec := by
  refine ⟨by rw [Module.End.mem_eigenspace_iff, zero_smul]; exact toEuclideanLin_antisymUnitVec v γ,
    ?_⟩
  intro h; have hn : ‖antisymUnitVec‖ = 0 := by rw [h, norm_zero]
  linarith [norm_antisymUnitVec]

private theorem paper_eigvec_erratum_aux {v γ : ℝ} {lam : ℂ} (hv : 0 < v) (hlam : lam ≠ 0) :
    threeSiteHamiltonian v γ *ᵥ ![(v : ℂ), lam, v] ≠ lam • ![(v : ℂ), lam, v] := by
  intro h
  have h0 : -(v : ℂ) * lam = lam * v := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun h 0
  have heq : 2 * (v : ℂ) * lam = 0 := by linear_combination -h0
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hv.ne')) hlam) heq

private theorem paper_eigvec_not_eigenvector_aux {v γ : ℝ} {lam : ℂ} (hv : 0 < v) (hγ : 0 < γ)
    (hlam : lam ≠ 0) (hsq : lam ^ 2 + 2 * Complex.I * (γ : ℂ) * lam - 2 * (v : ℂ) ^ 2 = 0)
    (μ : ℂ) : threeSiteHamiltonian v γ *ᵥ ![(v : ℂ), lam, v] ≠ μ • ![(v : ℂ), lam, v] := by
  intro h
  have h0 : -(v : ℂ) * lam = μ * v := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun h 0
  have h1 : -((v : ℂ) * v) + -(2 * Complex.I * γ * lam) + -((v : ℂ) * v) = μ * lam := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun h 1
  have hμ : μ = -lam :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hv.ne') (by linear_combination h0.symm)
  rw [hμ] at h1
  have h0' : 4 * Complex.I * (γ : ℂ) * lam = 0 := by linear_combination hsq - h1
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hγ.ne')) hlam) h0'

/-- Case-1 erratum disproof for Eq. (`eqn_3x3eigvec`)
(`dynamical_tunneling_absorbing_barrier.tex:134-135`): `(v, λ₊, v)^T` is not a `λ₊`-eigenvector
of `threeSiteHamiltonian v γ` for `v > 0`. -/
theorem paper_eigvecPlus_erratum {v : ℝ} (hv : 0 < v) (γ : ℝ) :
    threeSiteHamiltonian v γ *ᵥ ![(v : ℂ), eigPlus v γ, v] ≠
      eigPlus v γ • ![(v : ℂ), eigPlus v γ, v] :=
  paper_eigvec_erratum_aux hv (eigPlus_ne_zero hv.ne' γ)

/-- Case-1 erratum disproof for Eq. (`eqn_3x3eigvec`): `(v, λ₋, v)^T` is not a `λ₋`-eigenvector
of `threeSiteHamiltonian v γ` for `v > 0`. -/
theorem paper_eigvecMinus_erratum {v : ℝ} (hv : 0 < v) (γ : ℝ) :
    threeSiteHamiltonian v γ *ᵥ ![(v : ℂ), eigMinus v γ, v] ≠
      eigMinus v γ • ![(v : ℂ), eigMinus v γ, v] :=
  paper_eigvec_erratum_aux hv (eigMinus_ne_zero hv.ne' γ)

/-- Stronger Case-1 disproof: for `v > 0` and `γ > 0`, `(v, λ₊, v)^T` is not an eigenvector of
`threeSiteHamiltonian v γ` for any eigenvalue `μ : ℂ`. -/
theorem paper_eigvecPlus_not_eigenvector {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) (μ : ℂ) :
    threeSiteHamiltonian v γ *ᵥ ![(v : ℂ), eigPlus v γ, v] ≠
      μ • ![(v : ℂ), eigPlus v γ, v] :=
  paper_eigvec_not_eigenvector_aux hv hγ (eigPlus_ne_zero hv.ne' γ) (eigPlus_sq_add v γ) μ

/-- Stronger Case-1 disproof: for `v > 0` and `γ > 0`, `(v, λ₋, v)^T` is not an eigenvector of
`threeSiteHamiltonian v γ` for any eigenvalue `μ : ℂ`. -/
theorem paper_eigvecMinus_not_eigenvector {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) (μ : ℂ) :
    threeSiteHamiltonian v γ *ᵥ ![(v : ℂ), eigMinus v γ, v] ≠
      μ • ![(v : ℂ), eigMinus v γ, v] :=
  paper_eigvec_not_eigenvector_aux hv hγ (eigMinus_ne_zero hv.ne' γ) (eigMinus_sq_add v γ) μ

/-- Sharp repaired eigenvector for `eigPlus v γ`: `(v, -λ₊, v)^T`. -/
noncomputable def eigvecPlus (v γ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![(v : ℂ), -eigPlus v γ, v]
theorem eigvecPlus_def (v γ : ℝ) :
    eigvecPlus v γ = WithLp.toLp 2 ![(v : ℂ), -eigPlus v γ, v] := by rfl
@[simp] theorem eigvecPlus_apply (v γ : ℝ) (i : Fin 3) :
    eigvecPlus v γ i = ![(v : ℂ), -eigPlus v γ, v] i := by rfl

/-- Sharp repaired eigenvector for `eigMinus v γ`: `(v, -λ₋, v)^T`. -/
noncomputable def eigvecMinus (v γ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![(v : ℂ), -eigMinus v γ, v]
theorem eigvecMinus_def (v γ : ℝ) :
    eigvecMinus v γ = WithLp.toLp 2 ![(v : ℂ), -eigMinus v γ, v] := by rfl
@[simp] theorem eigvecMinus_apply (v γ : ℝ) (i : Fin 3) :
    eigvecMinus v γ i = ![(v : ℂ), -eigMinus v γ, v] i := by rfl

private theorem mulVec_eigvec_aux {v γ : ℝ} {lam : ℂ}
    (hsq : lam ^ 2 + 2 * Complex.I * (γ : ℂ) * lam - 2 * (v : ℂ) ^ 2 = 0) :
    threeSiteHamiltonian v γ *ᵥ ![(v : ℂ), -lam, v] = lam • ![(v : ℂ), -lam, v] := by
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination hsq
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem mulVec_eigvecPlus (v γ : ℝ) :
    threeSiteHamiltonian v γ *ᵥ ![(v : ℂ), -eigPlus v γ, v] =
      eigPlus v γ • ![(v : ℂ), -eigPlus v γ, v] := mulVec_eigvec_aux (eigPlus_sq_add v γ)

theorem mulVec_eigvecMinus (v γ : ℝ) :
    threeSiteHamiltonian v γ *ᵥ ![(v : ℂ), -eigMinus v γ, v] =
      eigMinus v γ • ![(v : ℂ), -eigMinus v γ, v] := mulVec_eigvec_aux (eigMinus_sq_add v γ)

theorem toEuclideanLin_eigvecPlus (v γ : ℝ) :
    (threeSiteHamiltonian v γ).toEuclideanLin (eigvecPlus v γ) =
      eigPlus v γ • eigvecPlus v γ := by
  ext i; rw [Matrix.toLpLin_apply, eigvecPlus_def]; simp [mulVec_eigvecPlus]

theorem toEuclideanLin_eigvecMinus (v γ : ℝ) :
    (threeSiteHamiltonian v γ).toEuclideanLin (eigvecMinus v γ) =
      eigMinus v γ • eigvecMinus v γ := by
  ext i; rw [Matrix.toLpLin_apply, eigvecMinus_def]; simp [mulVec_eigvecMinus]

theorem eigvecPlus_ne_zero {v : ℝ} (hv : v ≠ 0) (γ : ℝ) : eigvecPlus v γ ≠ 0 := by
  intro h; have h0 : eigvecPlus v γ 0 = 0 := by rw [h]; rfl
  simp only [eigvecPlus_apply, Matrix.cons_val_zero] at h0
  exact Complex.ofReal_ne_zero.mpr hv h0

theorem eigvecMinus_ne_zero {v : ℝ} (hv : v ≠ 0) (γ : ℝ) : eigvecMinus v γ ≠ 0 := by
  intro h; have h0 : eigvecMinus v γ 0 = 0 := by rw [h]; rfl
  simp only [eigvecMinus_apply, Matrix.cons_val_zero] at h0
  exact Complex.ofReal_ne_zero.mpr hv h0

theorem hasEigenvector_eigPlus {v : ℝ} (hv : 0 < v) (γ : ℝ) :
    Module.End.HasEigenvector (threeSiteHamiltonian v γ).toEuclideanLin
      (eigPlus v γ) (eigvecPlus v γ) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨toEuclideanLin_eigvecPlus v γ, eigvecPlus_ne_zero hv.ne' γ⟩

theorem hasEigenvector_eigMinus {v : ℝ} (hv : 0 < v) (γ : ℝ) :
    Module.End.HasEigenvector (threeSiteHamiltonian v γ).toEuclideanLin
      (eigMinus v γ) (eigvecMinus v γ) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨toEuclideanLin_eigvecMinus v γ, eigvecMinus_ne_zero hv.ne' γ⟩

/-! ### Eigenspace Characterizations -/

theorem eigenspace_zero_eq_span {v : ℝ} (hv : v ≠ 0) (γ : ℝ) :
    Module.End.eigenspace (threeSiteHamiltonian v γ).toEuclideanLin 0 =
      Submodule.span ℂ {antisymEigvec} := by
  apply le_antisymm
  · intro x hx
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hx
    have h0 : -(v : ℂ) * x 1 = 0 := by
      have h := congr_arg (fun y ↦ y 0) hx
      rw [Matrix.toLpLin_apply] at h
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    have hx1 : x 1 = 0 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hv) (by simpa using h0)
    have h1 : -(v : ℂ) * x 0 + -(v : ℂ) * x 2 = 0 := by
      have h := congr_arg (fun y ↦ y 1) hx
      rw [Matrix.toLpLin_apply] at h
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx1] using h
    have hx2 : x 2 = -x 0 :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hv) (by linear_combination -h1)
    rw [Submodule.mem_span_singleton]; refine ⟨x 0, ?_⟩
    ext i; fin_cases i <;> simp [hx1, hx2]
  · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, zero_smul]
    exact toEuclideanLin_antisymEigvec v γ

private theorem eigenspace_branch_eq_span {v γ : ℝ} (hv : v ≠ 0) {lam : ℂ} (hlam : lam ≠ 0)
    (heig : (threeSiteHamiltonian v γ).toEuclideanLin (WithLp.toLp 2 ![(v : ℂ), -lam, v]) =
      lam • WithLp.toLp 2 ![(v : ℂ), -lam, v]) :
    Module.End.eigenspace (threeSiteHamiltonian v γ).toEuclideanLin lam =
      Submodule.span ℂ {WithLp.toLp 2 ![(v : ℂ), -lam, v]} := by
  apply le_antisymm
  · intro x hx; rw [Module.End.mem_eigenspace_iff] at hx
    have h0 : -(v : ℂ) * x 1 = lam * x 0 := by
      have h := congr_arg (fun y ↦ y 0) hx
      rw [Matrix.toLpLin_apply] at h
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    have h2 : -(v : ℂ) * x 1 = lam * x 2 := by
      have h := congr_arg (fun y ↦ y 2) hx
      rw [Matrix.toLpLin_apply] at h
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
    have hx2 : x 2 = x 0 := mul_left_cancel₀ hlam (by linear_combination h0 - h2)
    have hx1 : x 1 = -(x 0 / (v : ℂ)) * lam := by
      apply mul_left_cancel₀ hvC
      calc (v : ℂ) * x 1 = -(lam * x 0) := by linear_combination -h0
        _ = (v : ℂ) * (-(x 0 / (v : ℂ)) * lam) := by field_simp [hvC]
    rw [Submodule.mem_span_singleton]; refine ⟨x 0 / (v : ℂ), ?_⟩
    ext i; fin_cases i <;> simp [hvC, hx1, hx2]
  · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]; exact heig

theorem eigenspace_plus_eq_span {v : ℝ} (hv : v ≠ 0) (γ : ℝ) :
    Module.End.eigenspace (threeSiteHamiltonian v γ).toEuclideanLin (eigPlus v γ) =
      Submodule.span ℂ {eigvecPlus v γ} := by
  rw [eigvecPlus_def]
  exact eigenspace_branch_eq_span hv (eigPlus_ne_zero hv γ)
    (by simpa [eigvecPlus_def] using toEuclideanLin_eigvecPlus v γ)

theorem eigenspace_minus_eq_span {v : ℝ} (hv : v ≠ 0) (γ : ℝ) :
    Module.End.eigenspace (threeSiteHamiltonian v γ).toEuclideanLin (eigMinus v γ) =
      Submodule.span ℂ {eigvecMinus v γ} := by
  rw [eigvecMinus_def]
  exact eigenspace_branch_eq_span hv (eigMinus_ne_zero hv γ)
    (by simpa [eigvecMinus_def] using toEuclideanLin_eigvecMinus v γ)

theorem finrank_eigenspace_zero {v : ℝ} (hv : v ≠ 0) (γ : ℝ) :
    Module.finrank ℂ (Module.End.eigenspace (threeSiteHamiltonian v γ).toEuclideanLin 0) = 1 := by
  rw [eigenspace_zero_eq_span hv γ, finrank_span_singleton antisymEigvec_ne_zero]

theorem finrank_eigenspace_plus {v : ℝ} (hv : v ≠ 0) (γ : ℝ) :
    Module.finrank ℂ
      (Module.End.eigenspace (threeSiteHamiltonian v γ).toEuclideanLin (eigPlus v γ)) = 1 := by
  rw [eigenspace_plus_eq_span hv γ, finrank_span_singleton (eigvecPlus_ne_zero hv γ)]

theorem finrank_eigenspace_minus {v : ℝ} (hv : v ≠ 0) (γ : ℝ) :
    Module.finrank ℂ
      (Module.End.eigenspace (threeSiteHamiltonian v γ).toEuclideanLin (eigMinus v γ)) = 1 := by
  rw [eigenspace_minus_eq_span hv γ, finrank_span_singleton (eigvecMinus_ne_zero hv γ)]

/-! ### Exceptional Point (`γ = √2 * v`) and Non-Diagonalizability -/

private theorem discriminant_at_ep (v : ℝ) : 2 * v ^ 2 - (Real.sqrt 2 * v) ^ 2 = 0 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

theorem eigPlus_at_ep (v : ℝ) :
    eigPlus v (Real.sqrt 2 * v) = -Complex.I * (Real.sqrt 2 : ℂ) * (v : ℂ) := by
  rw [eigPlus_def, discriminant_at_ep]; simp [Complex.ofReal_mul]; ring

theorem eigMinus_at_ep (v : ℝ) :
    eigMinus v (Real.sqrt 2 * v) = -Complex.I * (Real.sqrt 2 : ℂ) * (v : ℂ) := by
  rw [eigMinus_def, discriminant_at_ep]; simp [Complex.ofReal_mul]; ring

theorem eigPlus_eq_eigMinus_at_ep (v : ℝ) :
    eigPlus v (Real.sqrt 2 * v) = eigMinus v (Real.sqrt 2 * v) := by
  rw [eigPlus_at_ep, eigMinus_at_ep]

theorem eigvecPlus_eq_eigvecMinus_at_ep (v : ℝ) :
    eigvecPlus v (Real.sqrt 2 * v) = eigvecMinus v (Real.sqrt 2 * v) := by
  rw [eigvecPlus_def, eigvecMinus_def, eigPlus_eq_eigMinus_at_ep]

theorem charpoly_at_ep (v : ℝ) :
    (threeSiteHamiltonian v (Real.sqrt 2 * v)).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (-Complex.I * (Real.sqrt 2 : ℂ) * v)) ^ 2 := by
  rw [charpoly_threeSiteHamiltonian_eq_prod, eigPlus_at_ep, eigMinus_at_ep]; ring

theorem finrank_eigenspace_at_ep {v : ℝ} (hv : v ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace
      (threeSiteHamiltonian v (Real.sqrt 2 * v)).toEuclideanLin
      (-Complex.I * (Real.sqrt 2 : ℂ) * v)) = 1 := by
  rw [← eigPlus_at_ep]; exact finrank_eigenspace_plus hv (Real.sqrt 2 * v)

theorem iSup_eigenspace_ne_top_at_ep {v : ℝ} (hv : v ≠ 0) :
    (⨆ μ : ℂ, Module.End.eigenspace
      (threeSiteHamiltonian v (Real.sqrt 2 * v)).toEuclideanLin μ) ≠ ⊤ := by
  let f := (threeSiteHamiltonian v (Real.sqrt 2 * v)).toEuclideanLin
  let μ₀ : ℂ := -Complex.I * (Real.sqrt 2 : ℂ) * v
  have hsup : (⨆ μ : ℂ, Module.End.eigenspace f μ) =
      Module.End.eigenspace f 0 ⊔ Module.End.eigenspace f μ₀ := by
    apply le_antisymm
    · refine iSup_le fun μ ↦ ?_
      by_cases h0 : μ = 0
      · subst h0; exact le_sup_left
      · by_cases h1 : μ = μ₀
        · subst h1; exact le_sup_right
        · have hne : ¬ Module.End.HasEigenvalue f μ := by
            rw [hasEigenvalue_toEuclideanLin_iff, eigPlus_at_ep, eigMinus_at_ep]; tauto
          rw [Module.End.hasEigenvalue_iff, not_not] at hne; rw [hne]; exact bot_le
    · exact sup_le (le_iSup (Module.End.eigenspace f) 0) (le_iSup (Module.End.eigenspace f) μ₀)
  intro htop
  have hfin : Module.finrank ℂ (↥(⨆ μ : ℂ, Module.End.eigenspace f μ)) ≤ 2 := by
    rw [hsup]
    have hle := Submodule.finrank_sup_add_finrank_inf_eq
      (Module.End.eigenspace f 0) (Module.End.eigenspace f μ₀)
    have hr0 : Module.finrank ℂ (Module.End.eigenspace f 0) = 1 :=
      finrank_eigenspace_zero hv (Real.sqrt 2 * v)
    have hr1 : Module.finrank ℂ (Module.End.eigenspace f μ₀) = 1 := finrank_eigenspace_at_ep hv
    omega
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin; omega

theorem not_exists_eigenvector_basis_at_ep {v : ℝ} (hv : v ≠ 0) :
    ¬ ∃ (b : Module.Basis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) (d : Fin 3 → ℂ),
        ∀ i, (threeSiteHamiltonian v (Real.sqrt 2 * v)).toEuclideanLin (b i) = d i • b i := by
  rintro ⟨b, d, hd⟩; apply iSup_eigenspace_ne_top_at_ep hv
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]; rintro x ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (d i) ((Module.End.mem_eigenspace_iff).mpr (hd i))

theorem not_diagonalizable_matrix_at_ep {v : ℝ} (hv : v ≠ 0) :
    ¬ ∃ (U : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℂ),
        IsUnit U.det ∧ threeSiteHamiltonian v (Real.sqrt 2 * v) * U = U * Matrix.diagonal d := by
  rintro ⟨U, d, hU, hmul⟩; apply iSup_eigenspace_ne_top_at_ep hv; rw [eq_top_iff]; intro x _
  let y := U⁻¹.toEuclideanLin x
  have hx : x = ∑ j : Fin 3, y j • U.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℂ j) := by
    calc x = (U * U⁻¹).toEuclideanLin x := by simp [Matrix.mul_nonsing_inv U hU]
      _ = U.toEuclideanLin y := by ext i; simp [y, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = U.toEuclideanLin (∑ j : Fin 3, y j • EuclideanSpace.basisFun (Fin 3) ℂ j) := by
        congr 1; symm
        simpa [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℂ).sum_repr y
      _ = ∑ j : Fin 3, y j • U.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℂ j) := by
        simp [map_sum, map_smul]
  rw [hx]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (d j) ?_; rw [Module.End.mem_eigenspace_iff]; ext i
  have heq : (threeSiteHamiltonian v (Real.sqrt 2 * v) * U).toEuclideanLin
      (EuclideanSpace.basisFun (Fin 3) ℂ j) i =
      (U * Matrix.diagonal d).toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℂ j) i := by
    rw [hmul]
  simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_diagonal,
    EuclideanSpace.basisFun_apply] using heq

/-! ### Diagonalization Away from the Exceptional Point -/

/-- Matrix whose columns are `(1, 0, -1)^T`, `(v, -λ₊, v)^T`, and `(v, -λ₋, v)^T`. -/
noncomputable def diagBasisMatrix (v γ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![(1 : ℂ), (v : ℂ), (v : ℂ)], ![0, -eigPlus v γ, -eigMinus v γ], ![-1, (v : ℂ), (v : ℂ)]]
theorem diagBasisMatrix_def (v γ : ℝ) :
    diagBasisMatrix v γ = Matrix.of
      ![![(1 : ℂ), (v : ℂ), (v : ℂ)], ![0, -eigPlus v γ, -eigMinus v γ],
        ![-1, (v : ℂ), (v : ℂ)]] := by rfl
@[simp] theorem diagBasisMatrix_apply (v γ : ℝ) (i j : Fin 3) :
    diagBasisMatrix v γ i j =
      ![![(1 : ℂ), (v : ℂ), (v : ℂ)], ![0, -eigPlus v γ, -eigMinus v γ],
        ![-1, (v : ℂ), (v : ℂ)]] i j := by rfl

theorem diagBasisMatrix_det (v γ : ℝ) :
    (diagBasisMatrix v γ).det = -4 * (v : ℂ) * Complex.sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]
  simp [diagBasisMatrix_apply]
  have hsub := eigPlus_sub_eigMinus v γ
  push_cast at hsub
  linear_combination -2 * (v : ℂ) * hsub

theorem diagBasisMatrix_det_ne_zero {v γ : ℝ} (hv : v ≠ 0) (hγ : 2 * v ^ 2 - γ ^ 2 ≠ 0) :
    (diagBasisMatrix v γ).det ≠ 0 := by
  rw [diagBasisMatrix_det]
  refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hv)) ?_
  intro hsqrt; have hsq := Complex.sq_sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ)
  rw [hsqrt, zero_pow two_ne_zero] at hsq
  exact Complex.ofReal_ne_zero.mpr hγ hsq.symm

theorem diagBasisMatrix_det_ne_zero_of_pos {v γ : ℝ} (hv : 0 < v) (hγ0 : 0 ≤ γ)
    (hγ : γ ≠ Real.sqrt 2 * v) : (diagBasisMatrix v γ).det ≠ 0 := by
  apply diagBasisMatrix_det_ne_zero hv.ne'
  intro hzero
  have hsq : γ ^ 2 = (Real.sqrt 2 * v) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact hγ ((sq_eq_sq₀ hγ0 (mul_nonneg (Real.sqrt_nonneg 2) hv.le)).mp hsq)

theorem linearIndependent_eigvecs {v γ : ℝ} (hv : 0 < v) (hγ0 : 0 ≤ γ)
    (hγ : γ ≠ Real.sqrt 2 * v) :
    LinearIndependent ℂ ![antisymEigvec, eigvecPlus v γ, eigvecMinus v γ] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hU : IsUnit (diagBasisMatrix v γ).det :=
    (diagBasisMatrix_det_ne_zero_of_pos hv hγ0 hγ).isUnit
  have hmul : diagBasisMatrix v γ *ᵥ c = 0 := by
    ext i
    have hi : (∑ j : Fin 3, c j • ![antisymEigvec, eigvecPlus v γ, eigvecMinus v γ] j) i = 0 := by
      rw [hc]; rfl
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hi
  have h0 : c = 0 := by
    calc c = ((diagBasisMatrix v γ)⁻¹ * diagBasisMatrix v γ) *ᵥ c := by
          rw [Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  intro i; rw [h0]; rfl

theorem threeSiteHamiltonian_mul_diagBasisMatrix (v γ : ℝ) :
    threeSiteHamiltonian v γ * diagBasisMatrix v γ =
      diagBasisMatrix v γ * Matrix.diagonal ![0, eigPlus v γ, eigMinus v γ] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination eigPlus_sq_add v γ
  · linear_combination eigMinus_sq_add v γ

theorem threeSiteHamiltonian_eq_conj_diagonal {v γ : ℝ} (hv : 0 < v) (hγ0 : 0 ≤ γ)
    (hγ : γ ≠ Real.sqrt 2 * v) :
    threeSiteHamiltonian v γ =
      diagBasisMatrix v γ * Matrix.diagonal ![0, eigPlus v γ, eigMinus v γ] *
        (diagBasisMatrix v γ)⁻¹ := by
  have hU : IsUnit (diagBasisMatrix v γ).det :=
    (diagBasisMatrix_det_ne_zero_of_pos hv hγ0 hγ).isUnit
  rw [← threeSiteHamiltonian_mul_diagBasisMatrix, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU,
    Matrix.mul_one]

/-! ### Imaginary Parts and Resonance Trapping -/

private theorem sqrt_discriminant_of_le_ep {v γ : ℝ} (hγ : γ ^ 2 ≤ 2 * v ^ 2) :
    Complex.sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ) = (Real.sqrt (2 * v ^ 2 - γ ^ 2) : ℂ) := by
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hγ)), Complex.ofReal_re]

private theorem sqrt_discriminant_of_ep_le {v γ : ℝ} (hγ : 2 * v ^ 2 ≤ γ ^ 2) :
    Complex.sqrt ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ) =
      Complex.I * (Real.sqrt (γ ^ 2 - 2 * v ^ 2) : ℂ) := by
  have hnonneg : (0 : ℂ) ≤ ((γ ^ 2 - 2 * v ^ 2 : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (sub_nonneg.mpr hγ)
  have heq : ((2 * v ^ 2 - γ ^ 2 : ℝ) : ℂ) = -((γ ^ 2 - 2 * v ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, Complex.sqrt_neg_of_nonneg hnonneg, Complex.sqrt_of_nonneg hnonneg, Complex.ofReal_re]

theorem eigPlus_re_of_le_ep {v γ : ℝ} (hγ : γ ^ 2 ≤ 2 * v ^ 2) :
    (eigPlus v γ).re = Real.sqrt (2 * v ^ 2 - γ ^ 2) := by
  rw [eigPlus_def, sqrt_discriminant_of_le_ep hγ]; simp

theorem eigMinus_re_of_le_ep {v γ : ℝ} (hγ : γ ^ 2 ≤ 2 * v ^ 2) :
    (eigMinus v γ).re = -Real.sqrt (2 * v ^ 2 - γ ^ 2) := by
  rw [eigMinus_def, sqrt_discriminant_of_le_ep hγ]; simp

theorem eigPlus_im_of_le_ep {v γ : ℝ} (hγ : γ ^ 2 ≤ 2 * v ^ 2) : (eigPlus v γ).im = -γ := by
  rw [eigPlus_def, sqrt_discriminant_of_le_ep hγ]; simp

theorem eigMinus_im_of_le_ep {v γ : ℝ} (hγ : γ ^ 2 ≤ 2 * v ^ 2) : (eigMinus v γ).im = -γ := by
  rw [eigMinus_def, sqrt_discriminant_of_le_ep hγ]; simp

theorem eigPlus_re_of_ep_le {v γ : ℝ} (hγ : 2 * v ^ 2 ≤ γ ^ 2) : (eigPlus v γ).re = 0 := by
  rw [eigPlus_def, sqrt_discriminant_of_ep_le hγ]; simp

theorem eigMinus_re_of_ep_le {v γ : ℝ} (hγ : 2 * v ^ 2 ≤ γ ^ 2) : (eigMinus v γ).re = 0 := by
  rw [eigMinus_def, sqrt_discriminant_of_ep_le hγ]; simp

theorem eigPlus_im_of_ep_le {v γ : ℝ} (hγ : 2 * v ^ 2 ≤ γ ^ 2) :
    (eigPlus v γ).im = -γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2) := by
  rw [eigPlus_def, sqrt_discriminant_of_ep_le hγ]; simp

theorem eigMinus_im_of_ep_le {v γ : ℝ} (hγ : 2 * v ^ 2 ≤ γ ^ 2) :
    (eigMinus v γ).im = -γ - Real.sqrt (γ ^ 2 - 2 * v ^ 2) := by
  rw [eigMinus_def, sqrt_discriminant_of_ep_le hγ]; simp

theorem eigPlus_im_eq_div {v γ : ℝ} (hv : 0 < v) (hγ : Real.sqrt 2 * v < γ) :
    (eigPlus v γ).im = -2 * v ^ 2 / (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2)) := by
  have h2 : 2 * v ^ 2 ≤ γ ^ 2 := by
    have hsq := sq_lt_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg 2) hv.le]) hγ
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; exact hsq.le
  rw [eigPlus_im_of_ep_le h2]
  have hden : 0 < γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2) :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg 2) hv.le) hγ)
      (Real.sqrt_nonneg _)
  field_simp [hden.ne']; linear_combination Real.sq_sqrt (sub_nonneg.mpr h2)

theorem eigPlus_im_neg {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) : (eigPlus v γ).im < 0 := by
  by_cases hle : γ ^ 2 ≤ 2 * v ^ 2
  · rw [eigPlus_im_of_le_ep hle]; linarith
  · have hlt : 2 * v ^ 2 < γ ^ 2 := lt_of_not_ge hle
    rw [eigPlus_im_of_ep_le hlt.le]
    have hsqrt : Real.sqrt (γ ^ 2 - 2 * v ^ 2) < γ := by
      conv_rhs => rw [← Real.sqrt_sq hγ.le]
      exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hlt.le) (by linarith [sq_pos_of_pos hv])
    linarith

theorem eigMinus_im_neg (v : ℝ) {γ : ℝ} (hγ : 0 < γ) : (eigMinus v γ).im < 0 := by
  by_cases hle : γ ^ 2 ≤ 2 * v ^ 2
  · rw [eigMinus_im_of_le_ep hle]; linarith
  · have hlt : 2 * v ^ 2 < γ ^ 2 := lt_of_not_ge hle
    rw [eigMinus_im_of_ep_le hlt.le]; linarith [Real.sqrt_nonneg (γ ^ 2 - 2 * v ^ 2)]

private theorem two_mul_sq_le_sq {v γ : ℝ} (hγ : Real.sqrt 2 * |v| + 1 ≤ γ) :
    2 * v ^ 2 ≤ γ ^ 2 := by
  have hsq : (Real.sqrt 2 * |v|) ^ 2 ≤ γ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg v)) (by linarith) 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at hsq; exact hsq

/-- Resonance trapping: as `γ → ∞`, the long-lived mode's decay rate `(eigPlus v γ).im → 0`. -/
theorem tendsto_eigPlus_im_atTop (v : ℝ) :
    Filter.Tendsto (fun γ ↦ (eigPlus v γ).im) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun γ : ℝ ↦ -2 * v ^ 2 * γ⁻¹) Filter.atTop (nhds 0) := by
    convert (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-2 * v ^ 2) using 1
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max (Real.sqrt 2 * |v| + 1) 1)] with γ hγ
    have hγ1 : 1 ≤ γ := le_trans (le_max_right _ _) hγ
    have h2 : 2 * v ^ 2 ≤ γ ^ 2 := two_mul_sq_le_sq (le_trans (le_max_left _ _) hγ)
    rw [eigPlus_im_of_ep_le h2]
    have hden : 0 < γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2) :=
      add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    have him : -γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2) =
        -2 * v ^ 2 * (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2))⁻¹ := by
      rw [← div_eq_mul_inv]; field_simp [hden.ne']
      linear_combination Real.sq_sqrt (sub_nonneg.mpr h2)
    rw [him]
    have hinv_le : (γ + Real.sqrt (γ ^ 2 - 2 * v ^ 2))⁻¹ ≤ γ⁻¹ :=
      (inv_le_inv₀ hden (by linarith)).mpr (by linarith [Real.sqrt_nonneg (γ ^ 2 - 2 * v ^ 2)])
    exact mul_le_mul_of_nonpos_left hinv_le (by nlinarith [sq_nonneg v])
  · filter_upwards [Filter.eventually_ge_atTop (Real.sqrt 2 * |v| + 1)] with γ hγ
    rw [eigPlus_im_of_ep_le (two_mul_sq_le_sq hγ)]
    have hγ0 : 0 ≤ γ := by linarith [mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg v)]
    have hsqrt : Real.sqrt (γ ^ 2 - 2 * v ^ 2) ≤ γ := by
      conv_rhs => rw [← Real.sqrt_sq hγ0]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
    linarith

/-- Resonance trapping: as `γ → ∞`, the short-lived mode's decay rate `(eigMinus v γ).im → -∞`. -/
theorem tendsto_eigMinus_im_atTop (v : ℝ) :
    Filter.Tendsto (fun γ ↦ (eigMinus v γ).im) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atTop_atBot]
  intro b
  refine ⟨max (-b) (Real.sqrt 2 * |v| + 1), fun γ hγ ↦ ?_⟩
  rw [eigMinus_im_of_ep_le (two_mul_sq_le_sq (le_trans (le_max_right _ _) hγ))]
  linarith [le_trans (le_max_left _ _) hγ, Real.sqrt_nonneg (γ ^ 2 - 2 * v ^ 2)]

end Papers.arxiv_2608_16545
