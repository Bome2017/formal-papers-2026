module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2605_14157.FactorizationAndInvertibility
public import TauCeti.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple

import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shared Spectral, Eigenspace, and Cubic Polynomial Utilities

Paper-local shared bridges for `Papers.«arxiv-2605.14157»`, deduplicating helpers across the
eigenvalue-bound and preconditioning modules:

1. **Spectral extremals and singular-value Rayleigh bounds**: `minEig_*`, `maxEig_*`,
   `minRowSingularValue_*`, `maxRowSingularValue_*`, `abs_dotProduct_transpose_le`,
   `posDef_inv_dotProduct_le`, `sub_smul_one_dotProduct`.
2. **Hermitian conjugation, real spectra, and multiplicity bridges**: `eigenvalues_congr`,
   `card_eigenvalues_eq_card_eigenvaluesInc`, `eigenvalues_ne_zero_of_isUnit`,
   `inv_mul_transpose_ne_zero`, `posDef_conj_hermitian`, `mem_spectrum_real_of_conj_hermitian`,
   `rootMultiplicity_charpoly_eq_finrank_of_conj_hermitian`, `mem_roots_of_mulVec_eq_smul`,
   `countP_bind_finset`, `posSemidef_fin_one`, `exists_unit_eigenvector_tridiag`.
3. **Cubic root localization and multiplicity utilities**:
   `polynomial_exists_root_Icc_of_mul_nonpos`, `degree_cubic_tail_lt`, `cubic_monic_and_natDegree`,
   `cubic_pos_of_ge`, `cubic_neg_of_le`, `roots_eq_of_three_distinct_lt`, `cubic_large_bounds`,
   `cubic_roots_countP_of_three_roots`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Sections 4.3 and 5
  (lines 1161–1988).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial
open scoped BigOperators Finset MatrixOrder

/-! ### 1. Spectral Bridges and Rayleigh Bounds -/

section SpectralBridges

section MatrixEig

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem minEig_eq_minEigenvalue {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    minEig hM = hM.minEigenvalue := by
  rw [minEig_def, Matrix.IsHermitian.minEigenvalue_def]

theorem maxEig_eq_maxEigenvalue {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    maxEig hM = hM.maxEigenvalue := by
  rw [maxEig_def, Matrix.IsHermitian.maxEigenvalue_def]

theorem minEig_le_maxEig {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    minEig hM ≤ maxEig hM := by
  rw [minEig_eq_minEigenvalue, maxEig_eq_maxEigenvalue]
  exact hM.minEigenvalue_le_maxEigenvalue

theorem minEig_mul_dotProduct_le {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (x : n → ℝ) : minEig hM * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [minEig_eq_minEigenvalue]
  exact hM.minEigenvalue_mul_dotProduct_le x

theorem dotProduct_le_maxEig_mul {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (x : n → ℝ) : x ⬝ᵥ (M *ᵥ x) ≤ maxEig hM * (x ⬝ᵥ x) := by
  rw [maxEig_eq_maxEigenvalue]
  exact hM.dotProduct_le_maxEigenvalue_mul x

theorem minEig_pos_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) :
    0 < minEig hM.isHermitian := by
  rw [minEig_eq_minEigenvalue]
  exact hM.minEigenvalue_pos

theorem minEig_nonneg_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    0 ≤ minEig hM.isHermitian := by
  rw [minEig_eq_minEigenvalue, ← Matrix.IsHermitian.posSemidef_iff_minEigenvalue_nonneg]
  exact hM

end MatrixEig

section RowSV

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Nonempty m]

theorem minRowSingularValue_nonneg (B : Matrix m n ℝ) :
    0 ≤ minRowSingularValue B := by
  rw [minRowSingularValue_def]; exact Real.sqrt_nonneg _

theorem maxRowSingularValue_nonneg (B : Matrix m n ℝ) :
    0 ≤ maxRowSingularValue B := by
  rw [maxRowSingularValue_def]; exact Real.sqrt_nonneg _

theorem minRowSingularValue_le_maxRowSingularValue (B : Matrix m n ℝ) :
    minRowSingularValue B ≤ maxRowSingularValue B := by
  rw [minRowSingularValue_def, maxRowSingularValue_def]
  exact Real.sqrt_le_sqrt (minEig_le_maxEig _)

theorem minRowSingularValue_pos_of_hasFullRowRank {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    0 < minRowSingularValue B := by
  classical
  rw [minRowSingularValue_def]
  refine Real.sqrt_pos.mpr (minEig_pos_of_posDef ?_)
  change (B * Bᵀ).PosDef
  exact hB.posDef_mul_transpose

theorem sq_minRowSingularValue_mul_dotProduct_le_transpose (B : Matrix m n ℝ) (y : m → ℝ) :
    minRowSingularValue B ^ 2 * (y ⬝ᵥ y) ≤ (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := by
  have hpsd := Matrix.posSemidef_transpose_mul_self Bᵀ
  have hnonneg : 0 ≤ minEig hpsd.isHermitian := minEig_nonneg_of_posSemidef hpsd
  rw [minRowSingularValue_def, Real.sq_sqrt hnonneg]
  have hquad : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ ((Bᵀᵀ * Bᵀ) *ᵥ y) := by
    rw [transpose_transpose, ← mulVec_mulVec, ← dotProduct_transpose_mulVec_comm B]
  rw [hquad]
  exact minEig_mul_dotProduct_le hpsd.isHermitian y

theorem dotProduct_transpose_mulVec_le_sq_maxRowSingularValue (B : Matrix m n ℝ) (y : m → ℝ) :
    (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) ≤ maxRowSingularValue B ^ 2 * (y ⬝ᵥ y) := by
  have hpsd := Matrix.posSemidef_transpose_mul_self Bᵀ
  have hnonneg : 0 ≤ maxEig hpsd.isHermitian :=
    (minEig_nonneg_of_posSemidef hpsd).trans (minEig_le_maxEig _)
  rw [maxRowSingularValue_def, Real.sq_sqrt hnonneg]
  have hquad : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ ((Bᵀᵀ * Bᵀ) *ᵥ y) := by
    rw [transpose_transpose, ← mulVec_mulVec, ← dotProduct_transpose_mulVec_comm B]
  rw [hquad]
  exact dotProduct_le_maxEig_mul hpsd.isHermitian y

end RowSV

theorem abs_dotProduct_transpose_le {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hB : ∀ y : m → ℝ, (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) ≤ σ ^ 2 * (y ⬝ᵥ y))
    (x : n → ℝ) (y : m → ℝ) :
    |x ⬝ᵥ (Bᵀ *ᵥ y)| ≤ σ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hcs : (x ⬝ᵥ (Bᵀ *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (Bᵀ *ᵥ y)
  calc |x ⬝ᵥ (Bᵀ *ᵥ y)|
    _ = Real.sqrt ((x ⬝ᵥ (Bᵀ *ᵥ y)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((x ⬝ᵥ x) * ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y))) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (x ⬝ᵥ x) * Real.sqrt ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) :=
        Real.sqrt_mul (dotProduct_self_nonneg_real x) _
    _ ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (σ ^ 2 * (y ⬝ᵥ y)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB y)) (Real.sqrt_nonneg _)
    _ = σ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
        rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]; ring

theorem posDef_inv_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) {c : ℝ} (hc : 0 < c)
    (hH_lo : ∀ u : n → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (H *ᵥ u)) (u : n → ℝ) :
    u ⬝ᵥ (H⁻¹ *ᵥ u) ≤ c⁻¹ * (u ⬝ᵥ u) := by
  set w : n → ℝ := H⁻¹ *ᵥ u
  have hHw : H *ᵥ w = u := by
    rw [show w = H⁻¹ *ᵥ u from rfl, mulVec_mulVec,
      mul_nonsing_inv H ((H.isUnit_iff_isUnit_det).mp hH.isUnit), one_mulVec]
  have hw_lo : c * (w ⬝ᵥ w) ≤ u ⬝ᵥ w := by
    have h1 := hH_lo w; rwa [hHw, dotProduct_comm w u] at h1
  have huw_nn : 0 ≤ u ⬝ᵥ w := (mul_nonneg hc.le (dotProduct_self_nonneg_real w)).trans hw_lo
  have hcs : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  have hmul : c * (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (u ⬝ᵥ w) := by
    have h1 := mul_le_mul_of_nonneg_left hcs hc.le
    have h2 := mul_le_mul_of_nonneg_left hw_lo (dotProduct_self_nonneg_real u)
    linarith
  have hcuw : c * (u ⬝ᵥ w) ≤ u ⬝ᵥ u := by
    by_cases h0 : u ⬝ᵥ w = 0
    · rw [h0, mul_zero]; exact dotProduct_self_nonneg_real u
    · have hpos : 0 < u ⬝ᵥ w := lt_of_le_of_ne huw_nn (Ne.symm h0); nlinarith
  have hle := mul_le_mul_of_nonneg_left hcuw (inv_pos.mpr hc).le
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hle

theorem sub_smul_one_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (lam : ℝ) (u : n → ℝ) :
    u ⬝ᵥ ((A - lam • 1) *ᵥ u) = u ⬝ᵥ (A *ᵥ u) - lam * (u ⬝ᵥ u) := by
  simp [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

end SpectralBridges

/-! ### 2. Hermitian Conjugation, Real Spectra, and Eigenvector Helpers -/

section EigenHelpers

theorem eigenvalues_congr {α : Type*} [Fintype α] [DecidableEq α]
    {M N : Matrix α α ℝ} (h : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    hM.eigenvalues = hN.eigenvalues := by
  subst h; rfl

theorem card_eigenvalues_eq_card_eigenvaluesInc {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    #{k : α | P (hM.eigenvalues k)} =
      #{j : Fin (Fintype.card α) | P (hM.eigenvaluesInc j)} := by
  let e : Fin (Fintype.card α) ≃ α := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine Finset.card_bij (fun k _ ↦ (e.symm k).rev) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective (Fin.rev_injective h))
    (fun j hj ↦ ⟨e j.rev, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues, e] using hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues, e] using hj

theorem eigenvalues_ne_zero_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hUnit : IsUnit M) (hM : M.IsHermitian) (k : α) :
    hM.eigenvalues k ≠ 0 := by
  have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hUnit).ne_zero
  rw [hM.det_eq_prod_eigenvalues] at hdet
  intro hk0
  exact hdet (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk0]))

theorem inv_mul_transpose_ne_zero {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) {B : Matrix m n ℝ} (hB : B.HasFullRowRank)
    {y : m → ℝ} (hy : y ≠ 0) : (M * Bᵀ) *ᵥ y ≠ 0 := fun h0 ↦
  hy <| hB.transpose_mulVec_eq_zero_iff.mp <|
    mulVec_injective_of_isUnit hM <| (mulVec_mulVec y M Bᵀ).trans (h0.trans (mulVec_zero M).symm)

theorem posDef_conj_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {P A₀ : Matrix n n ℝ} (hP : P.PosDef) (hA₀ : A₀.IsSymm) :
    let S := CFC.sqrt P
    let M := hP.invSqrt * A₀ * hP.invSqrt
    IsUnit S ∧ M.IsHermitian ∧ S * (P⁻¹ * A₀) = M * S := by
  intro S M
  refine ⟨isUnit_iff_exists_inv.mpr ⟨hP.invSqrt, hP.sqrt_mul_invSqrt⟩,
    hP.isSymm_invSqrt_mul_mul_invSqrt hA₀, ?_⟩
  calc S * (P⁻¹ * A₀) = S * ((hP.invSqrt * hP.invSqrt) * A₀) := by rw [hP.invSqrt_mul_invSqrt]
    _ = (S * hP.invSqrt) * (hP.invSqrt * A₀) := by simp only [Matrix.mul_assoc]
    _ = hP.invSqrt * A₀ * (hP.invSqrt * S) := by
        rw [hP.sqrt_mul_invSqrt, hP.invSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_one]
    _ = M * S := by simp only [M, Matrix.mul_assoc]

theorem mem_spectrum_real_of_conj_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {S K M : Matrix n n ℝ} (hS : IsUnit S) (hM : M.IsHermitian) (hconj : S * K = M * S)
    {z : ℂ} (hz : z ∈ spectrum ℂ (K.map Complex.ofReal)) :
    ∃ μ : ℝ, z = (μ : ℂ) ∧ ∃ v : n → ℝ, v ≠ 0 ∧ K *ᵥ v = μ • v := by
  have hchar : M.charpoly = K.charpoly :=
    Matrix.charpoly_eq_of_mul_eq_mul ((isUnit_iff_isUnit_det S).mp hS).ne_zero hconj.symm
  have hMC : (M.map Complex.ofReal).IsHermitian := by
    ext i j; simpa using hM.apply i j
  have hcharC : (K.map Complex.ofReal).charpoly = (M.map Complex.ofReal).charpoly := by
    change (K.map Complex.ofRealHom).charpoly = (M.map Complex.ofRealHom).charpoly
    rw [Matrix.charpoly_map, Matrix.charpoly_map, hchar]
  have hzM : z ∈ spectrum ℂ (M.map Complex.ofReal) := by
    rwa [Matrix.mem_spectrum_iff_isRoot_charpoly, ← hcharC,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [hMC.spectrum_eq_image_range] at hzM
  rcases hzM with ⟨μ, _, rfl⟩
  have hrootC : ((K.map Complex.ofRealHom).charpoly).IsRoot (μ : ℂ) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  have hroot : K.charpoly.IsRoot μ := by
    rw [Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map] at hrootC
    change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom μ) K.charpoly = 0 at hrootC
    rw [Polynomial.eval₂_hom] at hrootC
    exact Complex.ofReal_injective hrootC
  exact ⟨μ, rfl, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot)⟩

theorem rootMultiplicity_charpoly_eq_finrank_of_conj_hermitian {n : Type*} [Fintype n]
    [DecidableEq n] {S K M : Matrix n n ℝ} (hS : IsUnit S) (hM : M.IsHermitian)
    (hconj : S * K = M * S) (μ : ℝ) :
    K.charpoly.rootMultiplicity μ = Module.finrank ℝ (Module.End.eigenspace K.mulVecLin μ) := by
  let _ : Invertible S := hS.invertible
  have hchar : M.charpoly = K.charpoly :=
    Matrix.charpoly_eq_of_mul_eq_mul ((isUnit_iff_isUnit_det S).mp hS).ne_zero hconj.symm
  let eLP : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  have hconjLP : M.mulVecLin = eLP.conj M.toEuclideanLin := by
    ext v i; simp [eLP, LinearEquiv.conj_apply]
  have hcharLP : M.toEuclideanLin.charpoly = M.charpoly := by
    rw [← Matrix.charpoly_toLin' M]
    change M.toEuclideanLin.charpoly = M.mulVecLin.charpoly
    rw [hconjLP, LinearEquiv.charpoly_conj]
  have hmult : M.toEuclideanLin.charpoly.rootMultiplicity μ =
      Module.finrank ℝ (Module.End.eigenspace M.toEuclideanLin μ) :=
    (isSymmetric_toEuclideanLin_iff.mpr hM).isFinitelySemisimple.rootMultiplicity_charpoly μ
  have hSK : K * S⁻¹ = S⁻¹ * M := by
    calc K * S⁻¹ = (S⁻¹ * S) * K * S⁻¹ := by rw [inv_mul_of_invertible, Matrix.one_mul]
      _ = S⁻¹ * (M * S) * S⁻¹ := by rw [Matrix.mul_assoc S⁻¹ S K, hconj]
      _ = S⁻¹ * M := by simp only [Matrix.mul_assoc, mul_inv_of_invertible, Matrix.mul_one]
  let eEig : Module.End.eigenspace K.mulVecLin μ ≃ₗ[ℝ]
      Module.End.eigenspace M.toEuclideanLin μ :=
    { toFun := fun v ↦ ⟨eLP.symm (S *ᵥ v.1), by
        rw [Module.End.mem_eigenspace_iff]
        have hv : K *ᵥ v.1 = μ • v.1 := Module.End.mem_eigenspace_iff.mp v.2
        have hMv : M *ᵥ (S *ᵥ v.1) = μ • (S *ᵥ v.1) := by
          rw [mulVec_mulVec, ← hconj, ← mulVec_mulVec, hv, mulVec_smul]
        exact eLP.injective (by simpa [eLP] using hMv)⟩
      map_add' := fun u v ↦ by ext i; simp [eLP, mulVec_add]
      map_smul' := fun c v ↦ by ext i; simp [eLP, mulVec_smul]
      invFun := fun w ↦ ⟨S⁻¹ *ᵥ eLP w.1, by
        rw [Module.End.mem_eigenspace_iff]
        have hw : M *ᵥ eLP w.1 = μ • eLP w.1 := by
          simpa [eLP] using congr_arg eLP (Module.End.mem_eigenspace_iff.mp w.2)
        change K *ᵥ (S⁻¹ *ᵥ eLP w.1) = μ • (S⁻¹ *ᵥ eLP w.1)
        rw [mulVec_mulVec, hSK, ← mulVec_mulVec, hw, mulVec_smul]⟩
      left_inv := fun v ↦ by
        ext i; change (S⁻¹ *ᵥ (S *ᵥ v.1)) i = v.1 i
        rw [mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
      right_inv := fun w ↦ by
        ext i; change (S *ᵥ (S⁻¹ *ᵥ (eLP w.1))) i = (w.1.ofLp) i
        rw [mulVec_mulVec, mul_inv_of_invertible, one_mulVec]; rfl }
  rw [← hchar, ← hcharLP, hmult]
  exact eEig.finrank_eq.symm

theorem mem_roots_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0) (heig : K *ᵥ v = μ • v) :
    μ ∈ K.charpoly.roots :=
  (Polynomial.mem_roots K.charpoly_monic.ne_zero).mpr
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩))

theorem countP_bind_finset {α : Type*} (s : Finset α)
    (f : α → Multiset ℝ) (P : ℝ → Prop) [DecidablePred P] :
    (s.val.bind f).countP P = ∑ a ∈ s, (f a).countP P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, Multiset.countP_add, ih,
      Finset.sum_insert ha]

theorem posSemidef_fin_one {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero]
  calc x 0 * (c * x 0) = x 0 ^ 2 * c := by ring
    _ ≥ 0 := mul_nonneg (sq_nonneg _) hc

theorem exists_unit_eigenvector_tridiag {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}
    (hT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian) (k : (n₁ ⊕ n₂) ⊕ n₃) :
    ∃ (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (x₃ : n₃ → ℝ),
      x₁ ⬝ᵥ x₁ + x₂ ⬝ᵥ x₂ + x₃ ⬝ᵥ x₃ = 1 ∧
      A₁ *ᵥ x₁ + B₁ᵀ *ᵥ x₂ = hT.eigenvalues k • x₁ ∧
      B₁ *ᵥ x₁ - A₂ *ᵥ x₂ + B₂ᵀ *ᵥ x₃ = hT.eigenvalues k • x₂ ∧
      B₂ *ᵥ x₂ + A₃ *ᵥ x₃ = hT.eigenvalues k • x₃ := by
  set v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ := (hT.eigenvectorBasis k).ofLp
  set x₁ : n₁ → ℝ := v ∘ Sum.inl ∘ Sum.inl
  set x₂ : n₂ → ℝ := v ∘ Sum.inl ∘ Sum.inr
  set x₃ : n₃ → ℝ := v ∘ Sum.inr
  have hv_vec : Matrix.vec3 x₁ x₂ x₃ = v := (eq_vec3 v).symm
  have hv_norm : x₁ ⬝ᵥ x₁ + x₂ ⬝ᵥ x₂ + x₃ ⬝ᵥ x₃ = 1 := by
    have hsq : ‖hT.eigenvectorBasis k‖ ^ 2 = 1 := by
      rw [hT.eigenvectorBasis.orthonormal.1 k, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    have hsum : ∑ r : (n₁ ⊕ n₂) ⊕ n₃, ‖v r‖ ^ 2 = v ⬝ᵥ v := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    change ∑ r : (n₁ ⊕ n₂) ⊕ n₃, ‖v r‖ ^ 2 = 1 at hsq
    rwa [hsum, ← hv_vec, Matrix.dotProduct_vec3] at hsq
  have heig : tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ x₂ x₃ =
      hT.eigenvalues k • Matrix.vec3 x₁ x₂ x₃ := by
    rw [hv_vec]; exact hT.mulVec_eigenvectorBasis k
  conv_lhs at heig => rw [tridiagMatrix_def]
  rw [Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_smul, Matrix.vec3_ext_iff] at heig
  simp only [zero_mulVec, add_zero, zero_add, neg_mulVec, ← sub_eq_add_neg] at heig
  exact ⟨x₁, x₂, x₃, hv_norm, heig⟩

end EigenHelpers

/-! ### 3. Cubic Polynomial Localization Helpers -/

section CubicHelpers

theorem polynomial_exists_root_Icc_of_mul_nonpos (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b)
    (h : p.eval a * p.eval b ≤ 0) : ∃ c ∈ Set.Icc a b, p.eval c = 0 := by
  by_cases hle : p.eval a ≤ p.eval b
  · refine intermediate_value_Icc hab p.continuousOn ?_
    rcases mul_nonpos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
  · refine intermediate_value_Icc' hab p.continuousOn ?_
    rcases mul_nonpos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩

theorem degree_cubic_tail_lt (a b c : ℝ) :
    (C a * X ^ 2 + (C b * X + C c)).degree < (X ^ 3 : ℝ[X]).degree := by
  rw [degree_X_pow]
  have h2 : (C a * X ^ 2).degree < ((3 : ℕ) : WithBot ℕ) :=
    (degree_C_mul_X_pow_le 2 a).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  have h1 : (C b * X).degree < ((3 : ℕ) : WithBot ℕ) := by
    rw [← pow_one X]
    exact (degree_C_mul_X_pow_le 1 b).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  have h0 : (C c).degree < ((3 : ℕ) : WithBot ℕ) :=
    degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  exact (degree_add_le _ _).trans_lt (max_lt h2 ((degree_add_le _ _).trans_lt (max_lt h1 h0)))

theorem cubic_monic_and_natDegree (a b c : ℝ) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by
  have hdeg := degree_cubic_tail_lt a b c
  rw [show X ^ 3 + C a * X ^ 2 + C b * X + C c = X ^ 3 + (C a * X ^ 2 + (C b * X + C c)) by ring]
  exact ⟨(monic_X_pow 3).add_of_left hdeg,
    by rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]⟩

theorem cubic_pos_of_ge (a b c x : ℝ) (hx : 1 + |a| + |b| + |c| ≤ x) :
    0 < x ^ 3 + a * x ^ 2 + b * x + c := by
  have hx1 : 1 ≤ x := by have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c; linarith
  have ha : |a * x ^ 2| ≤ |a| * x ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  have hb : |b * x| ≤ |b| * x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg b)
  have hc : |c| ≤ |c| * x ^ 2 := le_mul_of_one_le_right (abs_nonneg c) (one_le_pow₀ hx1)
  have htri : |a * x ^ 2 + b * x + c| ≤ (|a| + |b| + |c|) * x ^ 2 := by
    linarith [abs_add_le (a * x ^ 2 + b * x) c, abs_add_le (a * x ^ 2) (b * x)]
  have hlow := (abs_le.mp htri).1
  have hlead : (|a| + |b| + |c|) * x ^ 2 + 1 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
  linarith

theorem cubic_neg_of_le (a b c x : ℝ) (hx : x ≤ -(1 + |a| + |b| + |c|)) :
    x ^ 3 + a * x ^ 2 + b * x + c < 0 := by
  have hy : 1 + |(-a)| + |b| + |(-c)| ≤ -x := by rw [abs_neg, abs_neg]; linarith
  have hpos := cubic_pos_of_ge (-a) b (-c) (-x) hy
  have hneg : -(x ^ 3 + a * x ^ 2 + b * x + c) =
      (-x) ^ 3 + (-a) * (-x) ^ 2 + b * (-x) + (-c) := by ring
  linarith

theorem roots_eq_of_three_distinct_lt {p : ℝ[X]} (hdeg : p.natDegree = 3) (hp : p ≠ 0)
    {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hr₁ : p.eval r₁ = 0) (hr₂ : p.eval r₂ = 0) (hr₃ : p.eval r₃ = 0) :
    p.roots = {r₁, r₂, r₃} := by
  obtain ⟨t₁, ht₁⟩ := Multiset.exists_cons_of_mem ((Polynomial.mem_roots hp).mpr hr₁)
  have hm₂ : r₂ ∈ t₁ := by
    have := (Polynomial.mem_roots hp).mpr hr₂
    rw [ht₁, Multiset.mem_cons] at this; exact this.resolve_left h12.ne'
  obtain ⟨t₂, ht₂⟩ := Multiset.exists_cons_of_mem hm₂
  have hm₃ : r₃ ∈ t₂ := by
    have := (Polynomial.mem_roots hp).mpr hr₃
    rw [ht₁, ht₂, Multiset.mem_cons, Multiset.mem_cons] at this
    exact (this.resolve_left (h12.trans h23).ne').resolve_left h23.ne'
  obtain ⟨t₃, ht₃⟩ := Multiset.exists_cons_of_mem hm₃
  have hcard : p.roots.card ≤ 3 := hdeg ▸ Polynomial.card_roots' p
  rw [ht₁, ht₂, ht₃, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons] at hcard
  have ht₃0 : t₃ = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [ht₁, ht₂, ht₃, ht₃0]; rfl

theorem cubic_large_bounds (p : ℝ[X]) (a b c m : ℝ)
    (heval : ∀ x : ℝ, p.eval x = x ^ 3 + a * x ^ 2 + b * x + c)
    (hm : 0 ≤ m) (hp0 : 0 < p.eval 0) :
    let M := 1 + |a| + |b| + |c| + m
    m ≤ M ∧ 0 < p.eval M ∧ ∃ r₁ : ℝ, r₁ < 0 ∧ p.eval r₁ = 0 := by
  intro M
  have hnn : 0 ≤ |a| + |b| + |c| :=
    add_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg c)
  have hm_le : m ≤ M := by dsimp [M]; linarith
  have hnegM : p.eval (-M) < 0 := by
    rw [heval]; exact cubic_neg_of_le a b c (-M) (by dsimp [M]; linarith)
  have hposM : 0 < p.eval M := by
    rw [heval]; exact cubic_pos_of_ge a b c M (by dsimp [M]; linarith)
  obtain ⟨r₁, hr₁_Icc, hr₁_eval⟩ := polynomial_exists_root_Icc_of_mul_nonpos p
    (by linarith : -M ≤ 0) (mul_nonpos_of_nonpos_of_nonneg hnegM.le hp0.le)
  exact ⟨hm_le, hposM, r₁, lt_of_le_of_ne hr₁_Icc.2 (fun h0 ↦ by rw [h0] at hr₁_eval; linarith),
    hr₁_eval⟩

theorem cubic_roots_countP_of_three_roots {p : ℝ[X]} (hdeg : p.natDegree = 3) (hp : p ≠ 0)
    {r₁ r₂ r₃ : ℝ} (hr₁ : r₁ < 0) (hr₂ : 0 < r₂) (h23 : r₂ < r₃)
    (e₁ : p.eval r₁ = 0) (e₂ : p.eval r₂ = 0) (e₃ : p.eval r₃ = 0) :
    p.roots = {r₁, r₂, r₃} ∧ p.roots.countP (· < 0) = 1 ∧ p.roots.countP (0 < ·) = 2 := by
  have hroots : p.roots = {r₁, r₂, r₃} :=
    roots_eq_of_three_distinct_lt hdeg hp (hr₁.trans hr₂) h23 e₁ e₂ e₃
  have hr₃ : 0 < r₃ := hr₂.trans h23
  refine ⟨hroots, ?_, ?_⟩
  · rw [hroots, Multiset.insert_eq_cons, Multiset.insert_eq_cons, ← Multiset.cons_zero]
    simp [-Multiset.cons_zero, hr₁, hr₂.not_gt, hr₃.not_gt]
  · rw [hroots, Multiset.insert_eq_cons, Multiset.insert_eq_cons, ← Multiset.cons_zero]
    simp [-Multiset.cons_zero, hr₁.not_gt, hr₂, hr₃]

end CubicHelpers

end Papers.arxiv_2605_14157
