module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grigori, Daniel Kressner, Nian Shao,
   Igor Simunec, "Restoring Similarity in Randomized Krylov Methods with Applications to
   Eigenvalue Problems and Matrix Functions", arXiv:2601.10248,
   https://arxiv.org/abs/2601.10248, DOI: https://doi.org/10.1137/26m1841641. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Spectral.HolomorphicCalculus

/-!
# Holomorphic Matrix Functions and Numerical-Range Well-Definedness (`arXiv:2601.10248`)

This module provides the Riesz–Dunford holomorphic matrix-function interface used in Section 4
(`\label{sec:matrix-functions}`, `matrix-functions.tex`, lines 5–18) of *Restoring Similarity in
Randomized Krylov Methods with Applications to Eigenvalue Problems and Matrix Functions*
(`arXiv:2601.10248`):

- `matFun` via `ContinuousLinearMap.holoCalc` on `Matrix.toEuclideanCLM`;
- spectral inclusion `spectrum ℂ (Matrix.toEuclideanCLM M) ⊆ M.numericalRange` and automatic
  well-definedness of `matFun D f A` and `matFun D f (Qᴴ * A * Q)` whenever
  `A.numericalRange ⊆ D`;
- similarity equivariance `matFun_conj` / `matFun_conj_inv` and polynomial agreement
  `matFun_polynomial`.

## Main declarations

- `Papers.arxiv_2601_10248.matFun`,
  `Papers.arxiv_2601_10248.toEuclideanCLM_matFun`,
  `Papers.arxiv_2601_10248.toEuclideanLin_matFun`,
  `Papers.arxiv_2601_10248.matFun_congr`,
  `Papers.arxiv_2601_10248.spectrum_toEuclideanCLM_subset_numericalRange`,
  `Papers.arxiv_2601_10248.spectrum_toEuclideanCLM_subset_of_numericalRange_subset`,
  `Papers.arxiv_2601_10248.numericalRange_conjTranspose_mul_mul_subset_of_subset`,
  `Papers.arxiv_2601_10248.spectrum_toEuclideanCLM_conjTranspose_mul_mul_subset`,
  `Papers.arxiv_2601_10248.spectrum_toEuclideanCLM_conj`,
  `Papers.arxiv_2601_10248.spectrum_toEuclideanCLM_conj_inv`,
  `Papers.arxiv_2601_10248.matFun_conj`,
  `Papers.arxiv_2601_10248.matFun_conj_inv`,
  `Papers.arxiv_2601_10248.matFun_polynomial`.

## Source correspondence

- `matrix-functions.tex`, lines 5–18 (`W(A) ⊆ D`, `f(A)`):
  `matFun`, `spectrum_toEuclideanCLM_subset_numericalRange`,
  `spectrum_toEuclideanCLM_subset_of_numericalRange_subset`,
  `spectrum_toEuclideanCLM_conjTranspose_mul_mul_subset`, `matFun_conj`, `matFun_polynomial`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2601_10248

/-! ### Private Algebraic Helpers -/

private lemma mul_nonsing_inv_self_cancel {k R : Type*} [Fintype k] [DecidableEq k]
    [CommRing R] {M : Matrix k k R} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma nonsing_inv_mul_self_cancel {k R : Type*} [Fintype k] [DecidableEq k]
    [CommRing R] {M : Matrix k k R} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private noncomputable def euclideanCLEOfIsUnit {k : Type*} [Fintype k] [DecidableEq k]
    {R : Matrix k k ℂ} (hR : IsUnit R) : EuclideanSpace ℂ k ≃L[ℂ] EuclideanSpace ℂ k :=
  { toLinearMap := (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) R).toLinearMap
    invFun := Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) R⁻¹
    left_inv := fun x ↦ by
      have h : (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) R⁻¹ *
          Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) R) x = x := by
        rw [← map_mul, nonsing_inv_mul_self_cancel hR, map_one, one_apply_eq_self]
      exact h
    right_inv := fun x ↦ by
      have h : (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) R *
          Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) R⁻¹) x = x := by
        rw [← map_mul, mul_nonsing_inv_self_cancel hR, map_one, one_apply_eq_self]
      exact h
    continuous_toFun := (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) R).continuous
    continuous_invFun := (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) R⁻¹).continuous }

private lemma euclideanCLEOfIsUnit_conj {k : Type*} [Fintype k] [DecidableEq k]
    {R : Matrix k k ℂ} (hR : IsUnit R) (M : Matrix k k ℂ) :
    (euclideanCLEOfIsUnit hR).conjContinuousAlgEquiv (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M) =
      Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (R * M * R⁻¹) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) R *
      Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M *
      Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) R⁻¹) x =
    Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (R * M * R⁻¹) x
  rw [← map_mul, ← map_mul]

/-! ### 1. Holomorphic Matrix Functions and Numerical-Range Well-Definedness -/

section HolomorphicMatrixFunction

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-- Holomorphic matrix function `f(M)` on `Matrix k k ℂ` defined via the Riesz–Dunford
holomorphic functional calculus `ContinuousLinearMap.holoCalc` on `Matrix.toEuclideanCLM`. -/
noncomputable def matFun (D : Set ℂ) (f : ℂ → ℂ) (M : Matrix k k ℂ) : Matrix k k ℂ :=
  (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ)).symm
    (ContinuousLinearMap.holoCalc D f (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M))

/-- Definitional expansion of `matFun`. -/
theorem matFun_def (D : Set ℂ) (f : ℂ → ℂ) (M : Matrix k k ℂ) :
    matFun D f M = (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ)).symm
      (ContinuousLinearMap.holoCalc D f (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M)) := rfl

/-- Converting `matFun D f M` to a continuous linear operator recovers `holoCalc`. -/
@[simp, grind =]
theorem toEuclideanCLM_matFun (D : Set ℂ) (f : ℂ → ℂ) (M : Matrix k k ℂ) :
    Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (matFun D f M) =
      ContinuousLinearMap.holoCalc D f (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M) :=
  (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ)).apply_symm_apply _

/-- Converting `matFun D f M` to a Euclidean linear map recovers `(holoCalc ...).toLinearMap`. -/
@[simp, grind =]
theorem toEuclideanLin_matFun (D : Set ℂ) (f : ℂ → ℂ) (M : Matrix k k ℂ) :
    (matFun D f M).toEuclideanLin =
      (ContinuousLinearMap.holoCalc D f
        (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M)).toLinearMap := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_matFun]

/-- Congruence in the holomorphic function on `D` for `matFun`. -/
theorem matFun_congr {D : Set ℂ} {f g : ℂ → ℂ} {M : Matrix k k ℂ}
    (hD : IsOpen D) (hMD : spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M) ⊆ D)
    (hfg : Set.EqOn f g D) :
    matFun D f M = matFun D g M := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ))
  rw [toEuclideanCLM_matFun, toEuclideanCLM_matFun]
  exact ContinuousLinearMap.holoCalc_congr hD hMD hfg

/-- **Spectral inclusion in the numerical range**: for every `M : Matrix k k ℂ`,
`spectrum ℂ (Matrix.toEuclideanCLM M) ⊆ M.numericalRange`. -/
theorem spectrum_toEuclideanCLM_subset_numericalRange (M : Matrix k k ℂ) :
    spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M) ⊆ M.numericalRange := by
  intro μ hμ
  rw [spectrum.mem_iff] at hμ
  have hnot : ¬ IsUnit (μ • (1 : Matrix k k ℂ) - M) := by
    intro hunit
    apply hμ
    have heq : algebraMap ℂ (EuclideanSpace ℂ k →L[ℂ] EuclideanSpace ℂ k) μ -
        Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M =
        Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (μ • (1 : Matrix k k ℂ) - M) := by
      rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_one]
    rw [heq]
    exact hunit.map (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ)).toRingHom
  have hninj : ¬ Function.Injective (μ • (1 : Matrix k k ℂ) - M).mulVec :=
    mt Matrix.mulVec_injective_iff_isUnit.mp hnot
  have hex : ∃ v : k → ℂ, v ≠ 0 ∧ (μ • (1 : Matrix k k ℂ) - M) *ᵥ v = 0 := by
    by_contra hno
    apply hninj
    intro x y hxy
    by_contra hne
    apply hno
    refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
    rw [Matrix.mulVec_sub, hxy, sub_self]
  obtain ⟨v, hv_ne, hv_eq⟩ := hex
  have hMv : M *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  exact Matrix.mem_numericalRange_of_mulVec_eq_smul hMv hv_ne

/-- If `A.numericalRange ⊆ D`, then `spectrum ℂ (Matrix.toEuclideanCLM A) ⊆ D`. -/
theorem spectrum_toEuclideanCLM_subset_of_numericalRange_subset {A : Matrix n n ℂ} {D : Set ℂ}
    (hAD : A.numericalRange ⊆ D) :
    spectrum ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) ⊆ D :=
  (spectrum_toEuclideanCLM_subset_numericalRange A).trans hAD

/-- When `Qᴴ * Q = 1` and `A.numericalRange ⊆ D`, `(Qᴴ * A * Q).numericalRange ⊆ D`. -/
theorem numericalRange_conjTranspose_mul_mul_subset_of_subset {A : Matrix n n ℂ}
    {Q : Matrix n k ℂ} {D : Set ℂ} (hQ : Qᴴ * Q = 1) (hAD : A.numericalRange ⊆ D) :
    (Qᴴ * A * Q).numericalRange ⊆ D :=
  (Matrix.numericalRange_conjTranspose_mul_mul_subset hQ A).trans hAD

/-- When `Qᴴ * Q = 1` and `A.numericalRange ⊆ D`,
`spectrum ℂ (Matrix.toEuclideanCLM (Qᴴ * A * Q)) ⊆ D`. -/
theorem spectrum_toEuclideanCLM_conjTranspose_mul_mul_subset {A : Matrix n n ℂ}
    {Q : Matrix n k ℂ} {D : Set ℂ} (hQ : Qᴴ * Q = 1) (hAD : A.numericalRange ⊆ D) :
    spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (Qᴴ * A * Q)) ⊆ D :=
  (spectrum_toEuclideanCLM_subset_numericalRange _).trans
    (numericalRange_conjTranspose_mul_mul_subset_of_subset hQ hAD)

/-- **Spectrum invariance under similarity**: for invertible `R : Matrix k k ℂ`,
`spectrum ℂ (Matrix.toEuclideanCLM (R * M * R⁻¹)) = spectrum ℂ (Matrix.toEuclideanCLM M)`. -/
theorem spectrum_toEuclideanCLM_conj (M : Matrix k k ℂ) {R : Matrix k k ℂ} (hR : IsUnit R) :
    spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (R * M * R⁻¹)) =
      spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M) := by
  rw [← euclideanCLEOfIsUnit_conj hR M]
  exact AlgEquiv.spectrum_eq (euclideanCLEOfIsUnit hR).conjContinuousAlgEquiv.toAlgEquiv _

/-- **Inverse-conjugation spectrum invariance**: for invertible `R : Matrix k k ℂ`,
`spectrum ℂ (Matrix.toEuclideanCLM (R⁻¹ * M * R)) = spectrum ℂ (Matrix.toEuclideanCLM M)`. -/
theorem spectrum_toEuclideanCLM_conj_inv (M : Matrix k k ℂ) {R : Matrix k k ℂ} (hR : IsUnit R) :
    spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (R⁻¹ * M * R)) =
      spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M) := by
  have hR_inv : IsUnit R⁻¹ := by
    refine IsUnit.of_mul_eq_one R ?_
    exact nonsing_inv_mul_self_cancel hR
  have hRR : (R⁻¹)⁻¹ = R := Matrix.inv_eq_right_inv (nonsing_inv_mul_self_cancel hR)
  simpa only [hRR] using spectrum_toEuclideanCLM_conj M hR_inv

/-- **Similarity equivariance**: for invertible `R`, `IsOpen D`,
`spectrum ℂ (Matrix.toEuclideanCLM M) ⊆ D`, and `DifferentiableOn ℂ f D`,
`matFun D f (R * M * R⁻¹) = R * matFun D f M * R⁻¹`. -/
theorem matFun_conj {D : Set ℂ} {f : ℂ → ℂ} (M : Matrix k k ℂ) {R : Matrix k k ℂ}
    (hR : IsUnit R) (hD : IsOpen D)
    (hMD : spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M) ⊆ D)
    (hf : DifferentiableOn ℂ f D) :
    matFun D f (R * M * R⁻¹) = R * matFun D f M * R⁻¹ := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ))
  rw [toEuclideanCLM_matFun, ← euclideanCLEOfIsUnit_conj hR M]
  change ContinuousLinearMap.holoCalc D f
      ((euclideanCLEOfIsUnit hR).toContinuousLinearMap ∘L
        Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M ∘L
        (euclideanCLEOfIsUnit hR).symm.toContinuousLinearMap) = _
  rw [ContinuousLinearMap.holoCalc_conj (euclideanCLEOfIsUnit hR) hD hMD hf]
  have hres : (euclideanCLEOfIsUnit hR).toContinuousLinearMap ∘L
      ContinuousLinearMap.holoCalc D f (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M) ∘L
      (euclideanCLEOfIsUnit hR).symm.toContinuousLinearMap =
      (euclideanCLEOfIsUnit hR).conjContinuousAlgEquiv
        (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) (matFun D f M)) := by
    rw [toEuclideanCLM_matFun]
    rfl
  rw [hres, euclideanCLEOfIsUnit_conj hR (matFun D f M)]

/-- **Inverse-conjugation similarity equivariance**:
`matFun D f (R⁻¹ * M * R) = R⁻¹ * matFun D f M * R`. -/
theorem matFun_conj_inv {D : Set ℂ} {f : ℂ → ℂ} (M : Matrix k k ℂ) {R : Matrix k k ℂ}
    (hR : IsUnit R) (hD : IsOpen D)
    (hMD : spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M) ⊆ D)
    (hf : DifferentiableOn ℂ f D) :
    matFun D f (R⁻¹ * M * R) = R⁻¹ * matFun D f M * R := by
  have hR_inv : IsUnit R⁻¹ := IsUnit.of_mul_eq_one R (nonsing_inv_mul_self_cancel hR)
  have hRR : (R⁻¹)⁻¹ = R := Matrix.inv_eq_right_inv (nonsing_inv_mul_self_cancel hR)
  simpa only [hRR] using matFun_conj M hR_inv hD hMD hf

/-- **Polynomial agreement**: when `IsOpen D` and `spectrum ℂ (Matrix.toEuclideanCLM M) ⊆ D`,
`matFun D (fun z ↦ p.eval z) M = Polynomial.aeval M p`. -/
theorem matFun_polynomial {D : Set ℂ} (M : Matrix k k ℂ) (hD : IsOpen D)
    (hMD : spectrum ℂ (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ) M) ⊆ D) (p : ℂ[X]) :
    matFun D (fun z ↦ p.eval z) M = Polynomial.aeval M p := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ))
  rw [toEuclideanCLM_matFun, ContinuousLinearMap.holoCalc_polynomial hD hMD p]
  exact Polynomial.aeval_algHom_apply
    (Matrix.toEuclideanCLM (n := k) (𝕜 := ℂ)).toAlgEquiv.toAlgHom M p

end HolomorphicMatrixFunction

end Papers.arxiv_2601_10248
