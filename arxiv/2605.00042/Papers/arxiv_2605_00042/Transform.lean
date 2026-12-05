module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamian Li, Bing-Zhao Li, "Manifold
   Fractional Harmonic Transform for 3D Point Clouds", arXiv:2605.00042 (v1),
   https://arxiv.org/abs/2605.00042v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2605_00042.Preliminaries

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Normalized Orthogonal Point Cloud Manifold Fractional Harmonic Transform

This module formalizes Section 3.1 (`Optimal-Design-layout.tex:376-837`, `arXiv:2605.00042v1`):
the unnormalized Jordan-form PMFHT (`eq:JORDAN_pmfht`), the normalized orthogonal PMHT matrix
`F_M = Hᵀ B^{1/2}`, its unitary spectral decomposition `F_M = V Ω V^*`, the normalized
fractional harmonic transform `F_M^{(α)} = V Ω^α V^*`, and all fundamental theorems and
properties (zero/one order reductions, index additivity, unitarity, inverse symmetry,
root-of-unity periodicity, Parseval's theorem, boundedness, and Algorithm 1).

## Main declarations

- Jordan-power formulation (`Papers.arxiv_2605_00042`): `pmhtMatrixUnnorm`,
  `pmhtMatrixUnnorm_mul_self`, `genBinomialCoeff`, `jordanBlockFracPow`, `pmfhtJordanMatrix`,
  `pmfhtJordanForward`, `pmfhtJordanInverse`, `pmfhtJordan_exists_decomposition`.
- Normalized PMHT & spectral decomposition (`Papers.arxiv_2605_00042`): `pmhtMatrix`,
  `pmhtMatrixC`, `pmhtMatrix_mem_orthogonalGroup`, `pmhtMatrix_transpose_eq`,
  `pmhtWeightedForward`, `pmhtWeightedInverse`, `pmhtWeightedInverse_pmhtWeightedForward`,
  `pmhtMatrixC_mem_unitaryGroup`, `pmhtSpectralV`, `pmhtSpectralOmega`, `pmhtSpectralDecomp_eq`,
  `norm_pmhtSpectralOmega_eq_one`.
- Normalized PMFHT & transforms (`Papers.arxiv_2605_00042`): `massMatrixC`, `massMatrixSqrtC`,
  `massMatrixInvSqrtC`, `ofRealVec`, `pmfhtMatrix`, `pmfhtMatrix_eq_of_unitary_decomp`,
  `pmfhtForward`, `pmfhtInverse`, `pmfhtMatrix_zero`, `pmfhtMatrix_one`, `pmfhtForward_zero`,
  `pmfhtForward_one`, `pmfhtInverse_pmfhtForward`, `pmfhtForward_pmfhtInverse`.
- Properties & Theorems (`Papers.arxiv_2605_00042`): `pmfhtMatrix_add`,
  `pmfhtMatrix_mem_unitaryGroup`, `pmfhtMatrix_conjTranspose_mul_self`,
  `pmfhtMatrix_neg_eq_conjTranspose`, `IsPMFHTPeriodic`, `pmfhtMatrix_periodic_of_pow_eq_one`,
  `pmfhtMatrix_periodic_iff_isRootOfUnity`, `manifoldInner`, `manifoldInnerReal`, `parseval_pmfht`,
  `parseval_pmfht_real`, `energy_conservation_pmfht`, `boundedness_pmfht`, `boundedness_pmfht_real`,
  `pmfhtForwardCLM`, `algPMFHTNormalizedOrthogonal`.

## Source correspondence

From `Optimal-Design-layout.tex` (`\label{sec:3}`,
`arXiv:2605.00042v1`):
- Definition (`\label{eq:JORDAN_pmfht}`, L379-415): `pmhtMatrixUnnorm`, `jordanBlockFracPow`,
  `pmfhtJordanMatrix`, `pmfhtJordanForward`, `pmfhtJordanInverse`.
- Definition (`\label{definition:PMFHT,eq:PMFHT}`, L436-470) & Remark (L471-487): `pmhtMatrix`,
  `pmhtWeightedForward`, `pmhtWeightedInverse`, `pmhtSpectralV`, `pmhtSpectralOmega`,
  `pmfhtMatrix`, `pmfhtMatrix_eq_of_unitary_decomp`, `pmfhtForward`, `pmfhtInverse`,
  `pmfhtForward_zero`, `pmfhtForward_one`.
- Property (Index additivity, L505-515): `pmfhtMatrix_add`.
- Property (Unitarity, L631-650) & Remark (L652-662): `pmfhtMatrix_mem_unitaryGroup`,
  `pmfhtMatrix_conjTranspose_mul_self`, `pmfhtMatrix_neg_eq_conjTranspose`.
- Property (Periodicity, L686-710) & Remark (L712-717): `IsPMFHTPeriodic`,
  `pmfhtMatrix_periodic_of_pow_eq_one`, `pmfhtMatrix_periodic_iff_isRootOfUnity`.
- Theorem (Parseval's Theorem, L749-781): `parseval_pmfht`,
  `parseval_pmfht_real`, `energy_conservation_pmfht`.
- Theorem (Boundedness Theorem, L782-796): `boundedness_pmfht`,
  `boundedness_pmfht_real`, `pmfhtForwardCLM`.
- Algorithm (`\label{alg:PMFHT_normalized_orthogonal}`, L822-837):
  `algPMFHTNormalizedOrthogonal`.

## Formalization Notes

None for Section 3.1.
-/

public section
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Papers.arxiv_2605_00042

/-! ### 1. Unnormalized PMHT and Jordan Canonical Power Formulation -/

section JordanPMFHT

/-- Unnormalized point cloud manifold harmonic matrix `F_M = Hᵀ B`. -/
def pmhtMatrixUnnorm {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Hᵀ * massMatrix b

theorem pmhtMatrixUnnorm_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    pmhtMatrixUnnorm H b = Hᵀ * massMatrix b :=
  pmhtMatrixUnnorm.eq_1 H b

/-- When `Hᵀ B H = I`, `H` is the two-sided inverse of `F_M = Hᵀ B`. -/
theorem pmhtMatrixUnnorm_mul_self {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hH : Hᵀ * massMatrix b * H = 1) :
    pmhtMatrixUnnorm H b * H = 1 ∧ H * pmhtMatrixUnnorm H b = 1 := by
  rw [pmhtMatrixUnnorm_def]
  exact ⟨hH, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp hH⟩

/-- Generalized binomial coefficient `(α choose k) = ∏_{j < k} (α - j) / k!`. -/
def genBinomialCoeff (α : ℂ) (k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, (α - j)) / (k.factorial : ℂ)

@[simp]
theorem genBinomialCoeff_zero (α : ℂ) : genBinomialCoeff α 0 = 1 := by
  simp [genBinomialCoeff]

@[simp]
theorem genBinomialCoeff_one (α : ℂ) : genBinomialCoeff α 1 = α := by
  simp [genBinomialCoeff]

/-- Fractional power `J(r, μ)^α` of an upper Jordan block via the Taylor series of `(μ I + N)^α`. -/
def jordanBlockFracPow (r : ℕ) (μ : ℂ) (α : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) ≤ j then
      genBinomialCoeff (α : ℂ) ((j : ℕ) - i) * μ ^ ((α : ℂ) - (((j : ℕ) - i : ℕ) : ℂ))
    else 0

theorem jordanBlockFracPow_zero (r : ℕ) (μ : ℂ) :
    jordanBlockFracPow r μ 0 = 1 := by
  ext i j
  rw [jordanBlockFracPow, Matrix.of_apply, Matrix.one_apply]
  split_ifs with hij h0 h0'
  · subst h0
    simp
  · have hgt : 0 < (j : ℕ) - (i : ℕ) :=
      Nat.sub_pos_of_lt (lt_of_le_of_ne hij (Fin.val_injective.ne h0))
    have h0mem : 0 ∈ Finset.range ((j : ℕ) - (i : ℕ)) := Finset.mem_range.mpr hgt
    have hprod : ∏ k ∈ Finset.range ((j : ℕ) - (i : ℕ)), ((0 : ℝ) - (k : ℂ)) = 0 :=
      Finset.prod_eq_zero h0mem (by simp)
    rw [Complex.ofReal_zero] at hprod ⊢
    rw [genBinomialCoeff, hprod, zero_div, zero_mul]
  · exact absurd (by subst h0'; exact le_rfl) hij
  · rfl

theorem jordanBlockFracPow_one (r : ℕ) (μ : ℂ) :
    jordanBlockFracPow r μ 1 = Matrix.upperJordanBlock r μ := by
  ext i j
  rw [jordanBlockFracPow, Matrix.of_apply, Matrix.upperJordanBlock_apply]
  by_cases hij : (i : ℕ) ≤ j
  · simp only [hij, ↓reduceIte]
    by_cases h0 : i = j
    · subst h0
      simp [Complex.cpow_one]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : (j : ℕ) = (i : ℕ) + 1
      · simp only [h1, ↓reduceIte, show (i : ℕ) + 1 - (i : ℕ) = 1 by omega]
        simp
      · simp only [h1, ↓reduceIte]
        have h1mem : 1 ∈ Finset.range ((j : ℕ) - (i : ℕ)) := Finset.mem_range.mpr (by omega)
        have hprod : ∏ k ∈ Finset.range ((j : ℕ) - (i : ℕ)), ((1 : ℂ) - k) = 0 :=
          Finset.prod_eq_zero h1mem (by simp)
        rw [Complex.ofReal_one, genBinomialCoeff, hprod, zero_div, zero_mul]
  · have h0 : i ≠ j := fun h ↦ hij (by subst h; exact le_rfl)
    have h1 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hij (by omega)
    simp [hij, h0, h1]

/-- Jordan-canonical-form PMFHT matrix `F_M^{(α)} = P diag(J_1^α, ..., J_p^α) P⁻¹`. -/
def pmfhtJordanMatrix {N p : ℕ} (P : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = N) (α : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  P.val * Matrix.sigmaBlockDiag r hsum (fun i ↦ jordanBlockFracPow (r i) (μ i) α) * P.inv

/-- Forward unnormalized Jordan-form PMFHT `F_M^{(α)} f`. -/
def pmfhtJordanForward {N p : ℕ} (P : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = N) (α : ℝ) (f : Fin N → ℂ) :
    Fin N → ℂ :=
  pmfhtJordanMatrix P r μ hsum α *ᵥ f

/-- Inverse unnormalized Jordan-form PMFHT `(F_M^{(α)})⁻¹ \hat{f}`. -/
def pmfhtJordanInverse {N p : ℕ} (P : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = N) (α : ℝ) (fhat : Fin N → ℂ) :
    Fin N → ℂ :=
  (pmfhtJordanMatrix P r μ hsum α)⁻¹ *ᵥ fhat

theorem pmfhtJordan_exists_decomposition {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = N),
      (∀ i, 0 < r i) ∧ Matrix.IsSimilar A (Matrix.jordanNormalMatrix r μ hsum) :=
  Matrix.exists_isSimilar_jordanNormalMatrix A

end JordanPMFHT

/-! ### 2. Normalized PMHT Matrix and Unitary Spectral Decomposition -/

section NormalizedPMHT

/-- Complex mass matrix `B` on `ℂ^N`. -/
def massMatrixC {N : ℕ} (b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (massMatrix b).map Complex.ofReal

@[simp]
theorem massMatrixC_apply {N : ℕ} (b : Fin N → ℝ) (i j : Fin N) :
    massMatrixC b i j = if i = j then (b i : ℂ) else 0 := by
  rw [massMatrixC, Matrix.map_apply, massMatrix_apply]
  split_ifs <;> simp

/-- Complex square root mass matrix `B^{1/2}` on `ℂ^N`. -/
def massMatrixSqrtC {N : ℕ} (b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (massMatrixSqrt b).map Complex.ofReal

@[simp]
theorem massMatrixSqrtC_apply {N : ℕ} (b : Fin N → ℝ) (i j : Fin N) :
    massMatrixSqrtC b i j = if i = j then (Real.sqrt (b i) : ℂ) else 0 := by
  rw [massMatrixSqrtC, Matrix.map_apply, massMatrixSqrt_apply]
  split_ifs <;> simp

/-- Complex inverse square root mass matrix `B^{-1/2}` on `ℂ^N`. -/
def massMatrixInvSqrtC {N : ℕ} (b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (massMatrixInvSqrt b).map Complex.ofReal

@[simp]
theorem massMatrixInvSqrtC_apply {N : ℕ} (b : Fin N → ℝ) (i j : Fin N) :
    massMatrixInvSqrtC b i j = if i = j then ((Real.sqrt (b i))⁻¹ : ℂ) else 0 := by
  rw [massMatrixInvSqrtC, Matrix.map_apply, massMatrixInvSqrt_apply]
  split_ifs <;> simp

theorem massMatrixSqrtC_mul_self {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) :
    massMatrixSqrtC b * massMatrixSqrtC b = massMatrixC b := by
  ext i j
  simp only [Matrix.mul_apply, massMatrixSqrtC_apply, massMatrixC_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt (hb i)]
    · simp [hij]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem massMatrixInvSqrtC_mul_massMatrixSqrtC {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    massMatrixInvSqrtC b * massMatrixSqrtC b = 1 := by
  ext i j
  simp only [Matrix.mul_apply, massMatrixInvSqrtC_apply, massMatrixSqrtC_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      have hs : Real.sqrt (b i) ≠ 0 := (Real.sqrt_pos.mpr (hb i)).ne'
      simp [hs]
    · simp [hij]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem massMatrixSqrtC_mul_massMatrixInvSqrtC {N : ℕ} {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) :
    massMatrixSqrtC b * massMatrixInvSqrtC b = 1 := by
  ext i j
  simp only [Matrix.mul_apply, massMatrixSqrtC_apply, massMatrixInvSqrtC_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      have hs : Real.sqrt (b i) ≠ 0 := (Real.sqrt_pos.mpr (hb i)).ne'
      simp [hs]
    · simp [hij]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem isHermitian_massMatrixSqrtC {N : ℕ} (b : Fin N → ℝ) :
    (massMatrixSqrtC b).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem isHermitian_massMatrixC {N : ℕ} (b : Fin N → ℝ) :
    (massMatrixC b).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Lift a real vector `f : Fin N → ℝ` to a complex vector `Fin N → ℂ`. -/
def ofRealVec {N : ℕ} (f : Fin N → ℝ) : Fin N → ℂ :=
  fun i ↦ (f i : ℂ)

@[simp]
theorem ofRealVec_apply {N : ℕ} (f : Fin N → ℝ) (i : Fin N) :
    ofRealVec f i = (f i : ℂ) :=
  ofRealVec.eq_1 f i

/-- Normalized point cloud manifold harmonic matrix `F_M = Hᵀ B^{1/2}`. -/
def pmhtMatrix {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Hᵀ * massMatrixSqrt b

theorem pmhtMatrix_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    pmhtMatrix H b = Hᵀ * massMatrixSqrt b :=
  pmhtMatrix.eq_1 H b

theorem pmhtMatrix_transpose_eq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    (pmhtMatrix H b)ᵀ = massMatrixSqrt b * H := by
  rw [pmhtMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    (massMatrixSqrt_isSymm b).eq]

/-- Weighted forward manifold harmonic transform `\hat{f} = F_M (B^{1/2} f)`. -/
def pmhtWeightedForward {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (f : Fin N → ℝ) : Fin N → ℝ :=
  pmhtMatrix H b *ᵥ (massMatrixSqrt b *ᵥ f)

/-- Weighted inverse manifold harmonic transform `f = B^{-1/2} F_Mᵀ \hat{f}`. -/
def pmhtWeightedInverse {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (fhat : Fin N → ℝ) : Fin N → ℝ :=
  massMatrixInvSqrt b *ᵥ ((pmhtMatrix H b)ᵀ *ᵥ fhat)

theorem pmhtWeightedInverse_pmhtWeightedForward {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (f : Fin N → ℝ) :
    pmhtWeightedInverse H b (pmhtWeightedForward H b f) = f := by
  have horth : (pmhtMatrix H b)ᵀ * pmhtMatrix H b = 1 := by
    apply (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp
    rw [pmhtMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      (massMatrixSqrt_isSymm b).eq]
    calc Hᵀ * massMatrixSqrt b * (massMatrixSqrt b * H)
        = Hᵀ * (massMatrixSqrt b * massMatrixSqrt b) * H := by simp only [Matrix.mul_assoc]
      _ = Hᵀ * massMatrix b * H := by rw [massMatrixSqrt_mul_self (fun i ↦ (hb i).le)]
      _ = 1 := hH
  simp only [pmhtWeightedInverse, pmhtWeightedForward]
  rw [Matrix.mulVec_mulVec (massMatrixSqrt b *ᵥ f), horth, Matrix.one_mulVec,
    Matrix.mulVec_mulVec f, massMatrixInvSqrt_mul_massMatrixSqrt hb, Matrix.one_mulVec]

/-- Complexification of `pmhtMatrix H b` to `Matrix (Fin N) (Fin N) ℂ`. -/
def pmhtMatrixC {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (pmhtMatrix H b).map Complex.ofReal

theorem pmhtMatrixC_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    pmhtMatrixC H b = (pmhtMatrix H b).map Complex.ofReal :=
  pmhtMatrixC.eq_1 H b

/-- Orthogonality of the normalized PMHT matrix `F_M = Hᵀ B^{1/2}` when `Hᵀ B H = I`. -/
theorem pmhtMatrix_mem_orthogonalGroup {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hH : Hᵀ * massMatrix b * H = 1) :
    pmhtMatrix H b ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, pmhtMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_transpose, (massMatrixSqrt_isSymm b).eq]
  calc Hᵀ * massMatrixSqrt b * (massMatrixSqrt b * H)
      = Hᵀ * (massMatrixSqrt b * massMatrixSqrt b) * H := by simp only [Matrix.mul_assoc]
    _ = Hᵀ * massMatrix b * H := by rw [massMatrixSqrt_mul_self hb]
    _ = 1 := hH

theorem pmhtMatrixC_mem_unitaryGroup {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hH : Hᵀ * massMatrix b * H = 1) :
    pmhtMatrixC H b ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have horth := pmhtMatrix_mem_orthogonalGroup hb hH
  rw [Matrix.mem_orthogonalGroup_iff] at horth
  rw [Matrix.mem_unitaryGroup_iff, pmhtMatrixC_def, star_eq_conjTranspose]
  ext i j
  have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ (M i j : ℂ)) horth
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply,
    apply_ite Complex.ofReal, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_zero] at hij ⊢
  exact hij

theorem isStarNormal_pmhtMatrixC {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hH : Hᵀ * massMatrix b * H = 1) :
    IsStarNormal (pmhtMatrixC H b) := by
  have hu := pmhtMatrixC_mem_unitaryGroup hb hH
  rw [isStarNormal_iff, commute_iff_eq]
  rw [Matrix.mem_unitaryGroup_iff.mp hu, Matrix.mem_unitaryGroup_iff'.mp hu]

private theorem exists_pmhtSpectralDecomp {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) :
    ∃ (V : Matrix (Fin N) (Fin N) ℂ) (Ω : Fin N → ℂ),
      V ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      (∀ i, ‖Ω i‖ = 1) ∧
      pmhtMatrixC H b = V * Matrix.diagonal Ω * star V := by
  have hnorm := isStarNormal_pmhtMatrixC (fun i ↦ (hb i).le) hH
  obtain ⟨V, hV, Ω, hEq⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star
      (pmhtMatrixC H b)).mp hnorm
  have hU := pmhtMatrixC_mem_unitaryGroup (fun i ↦ (hb i).le) hH
  have hdiag : Matrix.diagonal Ω = star V * pmhtMatrixC H b * V := by
    calc Matrix.diagonal Ω
        = (star V * V) * Matrix.diagonal Ω * (star V * V) := by
            rw [Matrix.mem_unitaryGroup_iff'.mp hV, Matrix.one_mul, Matrix.mul_one]
      _ = star V * (V * Matrix.diagonal Ω * star V) * V := by simp only [Matrix.mul_assoc]
      _ = star V * pmhtMatrixC H b * V := by rw [hEq]
  have hdiagU : Matrix.diagonal Ω ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [hdiag, Matrix.mem_unitaryGroup_iff]
    have hV1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
    have hV2 : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    have hU1 : pmhtMatrixC H b * star (pmhtMatrixC H b) = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    calc (star V * pmhtMatrixC H b * V) * star (star V * pmhtMatrixC H b * V)
        = star V * pmhtMatrixC H b * (V * star V) * star (pmhtMatrixC H b) * V := by
            simp only [star_mul, star_star, Matrix.mul_assoc]
      _ = star V * (pmhtMatrixC H b * star (pmhtMatrixC H b)) * V := by
            rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = star V * V := by rw [hU1, Matrix.mul_one]
      _ = 1 := hV2
  have hnorm1 : ∀ i, ‖Ω i‖ = 1 := by
    intro i
    have hunit : Matrix.diagonal Ω ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := hdiagU
    rw [Matrix.diagonal_mem_unitary] at hunit
    have hi : Ω i * star (Ω i) = 1 := congrFun (Unitary.mem_iff.mp hunit).2 i
    rw [Complex.star_def, Complex.mul_conj] at hi
    have hre := congrArg Complex.re hi
    rw [Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at hre
    nlinarith [norm_nonneg (Ω i)]
  exact ⟨V, Ω, hV, hnorm1, hEq⟩

/-- Unitary eigenvector matrix `V` in the spectral decomposition `F_M = V Ω V^*`. -/
def pmhtSpectralV {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) : Matrix (Fin N) (Fin N) ℂ :=
  (exists_pmhtSpectralDecomp hb hH).choose

/-- Unit-circle eigenvalues `Ω = (ω_1, ..., ω_N)` of `F_M = V Ω V^*`. -/
def pmhtSpectralOmega {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) : Fin N → ℂ :=
  (exists_pmhtSpectralDecomp hb hH).choose_spec.choose

theorem pmhtSpectralV_mem_unitaryGroup {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) :
    pmhtSpectralV H b hb hH ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  (exists_pmhtSpectralDecomp hb hH).choose_spec.choose_spec.1

theorem norm_pmhtSpectralOmega_eq_one {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (i : Fin N) :
    ‖pmhtSpectralOmega H b hb hH i‖ = 1 :=
  (exists_pmhtSpectralDecomp hb hH).choose_spec.choose_spec.2.1 i

theorem pmhtSpectralOmega_ne_zero {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (i : Fin N) :
    pmhtSpectralOmega H b hb hH i ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_pmhtSpectralOmega_eq_one hb hH i]
  exact one_ne_zero

theorem pmhtSpectralDecomp_eq {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) :
    pmhtMatrixC H b =
      pmhtSpectralV H b hb hH * Matrix.diagonal (pmhtSpectralOmega H b hb hH) *
        star (pmhtSpectralV H b hb hH) :=
  (exists_pmhtSpectralDecomp hb hH).choose_spec.choose_spec.2.2

end NormalizedPMHT

/-! ### 3. Normalized PMFHT Matrix, Transforms, and Fundamental Properties -/

section PMFHTCore

/-- Normalized order-`α` point cloud manifold fractional harmonic matrix
`F_M^{(α)} = V Ω^α V^*`. -/
def pmfhtMatrix {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  pmhtSpectralV H b hb hH *
    Matrix.diagonal (fun i ↦ pmhtSpectralOmega H b hb hH i ^ (α : ℂ)) *
    star (pmhtSpectralV H b hb hH)

theorem pmfhtMatrix_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) :
    pmfhtMatrix H b hb hH α =
      pmhtSpectralV H b hb hH *
        Matrix.diagonal (fun i ↦ pmhtSpectralOmega H b hb hH i ^ (α : ℂ)) *
        star (pmhtSpectralV H b hb hH) :=
  pmfhtMatrix.eq_1 H b hb hH α

/-- Canonical basis-independence of `pmfhtMatrix`: any unitary diagonalization
`pmhtMatrixC H b = V * diagonal Ω * star V` produces the exact same fractional matrix
`V * diagonal (Ω ^ α) * star V`. -/
theorem pmfhtMatrix_eq_of_unitary_decomp {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1)
    {V : Matrix (Fin N) (Fin N) ℂ} {Ω : Fin N → ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hDecomp : pmhtMatrixC H b = V * Matrix.diagonal Ω * star V) (α : ℝ) :
    pmfhtMatrix H b hb hH α =
      V * Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)) * star V := by
  let V₀ := pmhtSpectralV H b hb hH
  let Ω₀ := pmhtSpectralOmega H b hb hH
  have hV₀1 : V₀ * star V₀ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (pmhtSpectralV_mem_unitaryGroup hb hH)
  have hV₀2 : star V₀ * V₀ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (pmhtSpectralV_mem_unitaryGroup hb hH)
  have hV1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hV2 : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  let W := star V₀ * V
  have hEq : V₀ * Matrix.diagonal Ω₀ * star V₀ = V * Matrix.diagonal Ω * star V := by
    rw [← pmhtSpectralDecomp_eq hb hH, hDecomp]
  have hInter : Matrix.diagonal Ω₀ * W = W * Matrix.diagonal Ω := by
    calc Matrix.diagonal Ω₀ * W
        = (star V₀ * V₀) * Matrix.diagonal Ω₀ * (star V₀ * V) := by
            rw [hV₀2, Matrix.one_mul]
      _ = star V₀ * (V₀ * Matrix.diagonal Ω₀ * star V₀) * V := by simp only [Matrix.mul_assoc]
      _ = star V₀ * (V * Matrix.diagonal Ω * star V) * V := by rw [hEq]
      _ = W * Matrix.diagonal Ω * (star V * V) := by simp only [W, Matrix.mul_assoc]
      _ = W * Matrix.diagonal Ω := by rw [hV2, Matrix.mul_one]
  have hInterPow : Matrix.diagonal (fun i ↦ Ω₀ i ^ (α : ℂ)) * W =
      W * Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)) := by
    ext i j
    have hij := congrFun (congrFun hInter i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hw : W i j = 0
    · simp [hw]
    · have hΩ : Ω₀ i = Ω j := mul_right_cancel₀ hw (hij.trans (mul_comm (W i j) (Ω j)))
      rw [hΩ, mul_comm]
  rw [pmfhtMatrix_def]
  change V₀ * Matrix.diagonal (fun i ↦ Ω₀ i ^ (α : ℂ)) * star V₀ = _
  calc V₀ * Matrix.diagonal (fun i ↦ Ω₀ i ^ (α : ℂ)) * star V₀
      = V₀ * Matrix.diagonal (fun i ↦ Ω₀ i ^ (α : ℂ)) * star V₀ * (V * star V) := by
          rw [hV1, Matrix.mul_one]
    _ = V₀ * (Matrix.diagonal (fun i ↦ Ω₀ i ^ (α : ℂ)) * W) * star V := by
          simp only [W, Matrix.mul_assoc]
    _ = (V₀ * star V₀) * V * Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)) * star V := by
          rw [hInterPow]; simp only [W, Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)) * star V := by
          rw [hV₀1, Matrix.one_mul]

/-- Forward order-`α` PMFHT of a signal `f`: `\hat{f}^{(α)} = F_M^{(α)} (B^{1/2} f)`. -/
def pmfhtForward {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℂ) :
    Fin N → ℂ :=
  pmfhtMatrix H b hb hH α *ᵥ (massMatrixSqrtC b *ᵥ f)

theorem pmfhtForward_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℂ) :
    pmfhtForward H b hb hH α f = pmfhtMatrix H b hb hH α *ᵥ (massMatrixSqrtC b *ᵥ f) :=
  pmfhtForward.eq_1 H b hb hH α f

/-- Inverse order-`α` PMFHT of a spectrum `\hat{f}`: `B^{-1/2} F_M^{(-α)} \hat{f}`. -/
def pmfhtInverse {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (fhat : Fin N → ℂ) :
    Fin N → ℂ :=
  massMatrixInvSqrtC b *ᵥ (pmfhtMatrix H b hb hH (-α) *ᵥ fhat)

theorem pmfhtInverse_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (fhat : Fin N → ℂ) :
    pmfhtInverse H b hb hH α fhat =
      massMatrixInvSqrtC b *ᵥ (pmfhtMatrix H b hb hH (-α) *ᵥ fhat) :=
  pmfhtInverse.eq_1 H b hb hH α fhat

private lemma norm_cpow_of_norm_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) (α : ℝ) :
    ‖ω ^ (α : ℂ)‖ = 1 := by
  have hne : ω ≠ 0 := by rw [← norm_ne_zero_iff, hω]; exact one_ne_zero
  rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp]
  have hre : (Complex.log ω * (α : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.log_re, hω, Real.log_one, zero_mul]
  rw [hre, Real.exp_zero]

private lemma star_cpow_of_norm_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) (α : ℝ) :
    star (ω ^ (α : ℂ)) = ω ^ ((-α : ℝ) : ℂ) := by
  have h1 : ‖ω ^ (α : ℂ)‖ = 1 := norm_cpow_of_norm_eq_one hω α
  have hmul : (ω ^ (α : ℂ)) * star (ω ^ (α : ℂ)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  have hne : ω ^ (α : ℂ) ≠ 0 := by rw [← norm_ne_zero_iff, h1]; exact one_ne_zero
  rw [Complex.ofReal_neg, Complex.cpow_neg]
  exact mul_left_cancel₀ hne (by rw [hmul, mul_inv_cancel₀ hne])

/-- Index additivity of fractional matrix powers: `F_M^{(α)} F_M^{(β)} = F_M^{(α + β)}`. -/
theorem pmfhtMatrix_add {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α β : ℝ) :
    pmfhtMatrix H b hb hH α * pmfhtMatrix H b hb hH β = pmfhtMatrix H b hb hH (α + β) := by
  let V := pmhtSpectralV H b hb hH
  let Ω := pmhtSpectralOmega H b hb hH
  have hV : star V * V = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (pmhtSpectralV_mem_unitaryGroup hb hH)
  rw [pmfhtMatrix_def, pmfhtMatrix_def, pmfhtMatrix_def]
  change V * Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)) * star V *
      (V * Matrix.diagonal (fun i ↦ Ω i ^ (β : ℂ)) * star V) =
    V * Matrix.diagonal (fun i ↦ Ω i ^ ((α + β : ℝ) : ℂ)) * star V
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star V) V, hV, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 1; congr 1; congr 1; ext i
  rw [Complex.ofReal_add, Complex.cpow_add _ _ (pmhtSpectralOmega_ne_zero hb hH i)]

/-- Zero-order PMFHT matrix equals the identity. -/
@[simp]
theorem pmfhtMatrix_zero {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) :
    pmfhtMatrix H b hb hH 0 = 1 := by
  rw [pmfhtMatrix_def]
  simp only [Complex.ofReal_zero, Complex.cpow_zero, Matrix.diagonal_one, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp (pmhtSpectralV_mem_unitaryGroup hb hH)

/-- First-order PMFHT matrix reduces to the normalized PMHT matrix `F_M`. -/
@[simp]
theorem pmfhtMatrix_one {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) :
    pmfhtMatrix H b hb hH 1 = pmhtMatrixC H b := by
  rw [pmfhtMatrix_def, pmhtSpectralDecomp_eq hb hH]
  simp only [Complex.ofReal_one, Complex.cpow_one]

/-- Zero-order PMFHT yields the energy-normalized spatial signal `B^{1/2} f`. -/
@[simp]
theorem pmfhtForward_zero {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (f : Fin N → ℂ) :
    pmfhtForward H b hb hH 0 f = massMatrixSqrtC b *ᵥ f := by
  rw [pmfhtForward_def, pmfhtMatrix_zero hb hH, Matrix.one_mulVec]

/-- First-order PMFHT on a real signal `f` reduces to the standard PMHT `Hᵀ B f`. -/
theorem pmfhtForward_one {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (f : Fin N → ℝ) :
    pmfhtForward H b hb hH 1 (ofRealVec f) = ofRealVec (pmhtCoeffs H b f) := by
  rw [pmfhtForward_def, pmfhtMatrix_one hb hH, Matrix.mulVec_mulVec]
  have hmat : pmhtMatrixC H b * massMatrixSqrtC b = (Hᵀ * massMatrix b).map Complex.ofReal := by
    rw [pmhtMatrixC_def, pmhtMatrix_def, massMatrixSqrtC]
    ext i j
    have hmul : (Hᵀ * massMatrixSqrt b * massMatrixSqrt b) i j = (Hᵀ * massMatrix b) i j := by
      rw [Matrix.mul_assoc, massMatrixSqrt_mul_self (fun k ↦ (hb k).le)]
    have hcast := congrArg Complex.ofReal hmul
    simpa only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      using hcast
  rw [hmat]
  ext i
  simp [Matrix.mulVec, dotProduct, pmhtCoeffs_def]

/-- Exact reconstruction: applying the inverse order-`α` PMFHT to `\hat{f}^{(α)}` recovers `f`. -/
theorem pmfhtInverse_pmfhtForward {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℂ) :
    pmfhtInverse H b hb hH α (pmfhtForward H b hb hH α f) = f := by
  rw [pmfhtInverse_def, pmfhtForward_def, Matrix.mulVec_mulVec (massMatrixSqrtC b *ᵥ f),
    pmfhtMatrix_add hb hH (-α) α, neg_add_cancel, pmfhtMatrix_zero hb hH, Matrix.one_mulVec,
    Matrix.mulVec_mulVec f, massMatrixInvSqrtC_mul_massMatrixSqrtC hb, Matrix.one_mulVec]

/-- Forward PMFHT applied to the inverse PMFHT recovers the spectrum `\hat{f}`. -/
theorem pmfhtForward_pmfhtInverse {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (fhat : Fin N → ℂ) :
    pmfhtForward H b hb hH α (pmfhtInverse H b hb hH α fhat) = fhat := by
  rw [pmfhtForward_def, pmfhtInverse_def,
    Matrix.mulVec_mulVec (pmfhtMatrix H b hb hH (-α) *ᵥ fhat),
    massMatrixSqrtC_mul_massMatrixInvSqrtC hb, Matrix.one_mulVec, Matrix.mulVec_mulVec fhat,
    pmfhtMatrix_add hb hH α (-α), add_neg_cancel, pmfhtMatrix_zero hb hH, Matrix.one_mulVec]

/-- Unitarity of the PMFHT matrix: for every `α ∈ ℝ`, `F_M^{(α)}` belongs to `U(N)`. -/
theorem pmfhtMatrix_mem_unitaryGroup {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) :
    pmfhtMatrix H b hb hH α ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  let V := pmhtSpectralV H b hb hH
  let Ω := pmhtSpectralOmega H b hb hH
  have hV1 : V * star V = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (pmhtSpectralV_mem_unitaryGroup hb hH)
  have hV2 : star V * V = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (pmhtSpectralV_mem_unitaryGroup hb hH)
  have hdiag : Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)) *
      star (Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ))) = 1 := by
    rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      rw [star_cpow_of_norm_eq_one (norm_pmhtSpectralOmega_eq_one hb hH i) α,
        ← Complex.cpow_add _ _ (pmhtSpectralOmega_ne_zero hb hH i),
        ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, Complex.cpow_zero]
    · simp [h]
  rw [Matrix.mem_unitaryGroup_iff, pmfhtMatrix_def]
  have hstar :
      star (V * Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)) * star V) =
        V * star (Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ))) * star V := by
    simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [hstar]
  calc (V * Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)) * star V) *
        (V * star (Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ))) * star V)
      = V * Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)) * (star V * V) *
          star (Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ))) * star V := by
          simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)) *
          star (Matrix.diagonal (fun i ↦ Ω i ^ (α : ℂ)))) * star V := by
          rw [hV2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = V * star V := by rw [hdiag, Matrix.mul_one]
    _ = 1 := hV1

/-- Unitary equation `(F_M^{(α)})ᴴ * F_M^{(α)} = I`. -/
theorem pmfhtMatrix_conjTranspose_mul_self {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) :
    (pmfhtMatrix H b hb hH α)ᴴ * pmfhtMatrix H b hb hH α = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (pmfhtMatrix_mem_unitaryGroup hb hH α)

/-- Inverse transform symmetry: `F_M^{(-α)} = (F_M^{(α)})ᴴ`. -/
theorem pmfhtMatrix_neg_eq_conjTranspose {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) :
    pmfhtMatrix H b hb hH (-α) = (pmfhtMatrix H b hb hH α)ᴴ := by
  calc pmfhtMatrix H b hb hH (-α)
      = pmfhtMatrix H b hb hH (-α) * ((pmfhtMatrix H b hb hH α) * (pmfhtMatrix H b hb hH α)ᴴ) := by
          have hU := Matrix.mem_unitaryGroup_iff.mp (pmfhtMatrix_mem_unitaryGroup hb hH α)
          rw [← star_eq_conjTranspose, hU, Matrix.mul_one]
    _ = (pmfhtMatrix H b hb hH (-α) * pmfhtMatrix H b hb hH α) * (pmfhtMatrix H b hb hH α)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (pmfhtMatrix H b hb hH α)ᴴ := by
          rw [pmfhtMatrix_add hb hH (-α) α, neg_add_cancel, pmfhtMatrix_zero hb hH, Matrix.one_mul]

/-- Integer-order periodicity predicate for the PMFHT: there exists `k ≥ 1` such that
`F_M^{(α + k)} = F_M^{(α)}` for all `α ∈ ℝ`. -/
def IsPMFHTPeriodic {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ α : ℝ, pmfhtMatrix H b hb hH (α + k) = pmfhtMatrix H b hb hH α

theorem isPMFHTPeriodic_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) :
    IsPMFHTPeriodic H b hb hH =
      (∃ k : ℕ, 0 < k ∧ ∀ α : ℝ, pmfhtMatrix H b hb hH (α + k) = pmfhtMatrix H b hb hH α) :=
  IsPMFHTPeriodic.eq_1 H b hb hH

/-- Periodicity sufficient condition: if `ω_i^k = 1` for all `i`, then
`F_M^{(α + k)} = F_M^{(α)}` for all `α ∈ ℝ`. -/
theorem pmfhtMatrix_periodic_of_pow_eq_one {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) {k : ℕ}
    (hk : ∀ i : Fin N, pmhtSpectralOmega H b hb hH i ^ k = 1) (α : ℝ) :
    pmfhtMatrix H b hb hH (α + k) = pmfhtMatrix H b hb hH α := by
  have hkId : pmfhtMatrix H b hb hH (k : ℝ) = 1 := by
    rw [pmfhtMatrix_def]
    have hdiag : Matrix.diagonal (fun i ↦ pmhtSpectralOmega H b hb hH i ^ ((k : ℝ) : ℂ)) = 1 := by
      ext i j
      by_cases h : i = j
      · subst h
        have hcast : ((k : ℝ) : ℂ) = (k : ℂ) := by norm_cast
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, hcast, Complex.cpow_natCast, hk i]
      · simp [h]
    rw [hdiag, Matrix.mul_one]
    exact Matrix.mem_unitaryGroup_iff.mp (pmhtSpectralV_mem_unitaryGroup hb hH)
  rw [← pmfhtMatrix_add hb hH α k, hkId, Matrix.mul_one]

/-- Periodicity characterization: the PMFHT has a positive integer period `k` in the fractional
order if and only if every eigenvalue `ω_i` of `F_M` is a root of unity. -/
theorem pmfhtMatrix_periodic_iff_isRootOfUnity {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {b : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) :
    IsPMFHTPeriodic H b hb hH ↔
      ∀ i : Fin N, ∃ k : ℕ, 0 < k ∧ pmhtSpectralOmega H b hb hH i ^ k = 1 := by
  rw [isPMFHTPeriodic_def]
  constructor
  · rintro ⟨k, hk0, hper⟩ i
    refine ⟨k, hk0, ?_⟩
    have h0 := hper 0
    rw [zero_add, pmfhtMatrix_zero hb hH, pmfhtMatrix_def] at h0
    let V := pmhtSpectralV H b hb hH
    have hV1 : star V * V = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (pmhtSpectralV_mem_unitaryGroup hb hH)
    have hdiag :
        Matrix.diagonal (fun j ↦ pmhtSpectralOmega H b hb hH j ^ ((k : ℝ) : ℂ)) = 1 := by
      let D := Matrix.diagonal (fun j ↦ pmhtSpectralOmega H b hb hH j ^ ((k : ℝ) : ℂ))
      have hconj : star V * (V * D * star V) * V = D := by
        calc star V * (V * D * star V) * V
            = (star V * V) * D * (star V * V) := by simp only [Matrix.mul_assoc]
          _ = D := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
      calc D = star V * (V * D * star V) * V := hconj.symm
        _ = star V * 1 * V := by rw [h0]
        _ = 1 := by rw [Matrix.mul_one, hV1]
    have hii := congrFun (congrFun hdiag i) i
    have hcast : ((k : ℝ) : ℂ) = (k : ℂ) := by norm_cast
    simpa [hcast, Complex.cpow_natCast] using hii
  · intro hroots
    choose k hk0 hkpow using hroots
    let K : ℕ := ∏ i : Fin N, k i
    have hKpos : 0 < K := Finset.prod_pos fun i _ ↦ hk0 i
    refine ⟨K, hKpos, fun α ↦ pmfhtMatrix_periodic_of_pow_eq_one hb hH (fun i ↦ ?_) α⟩
    have hdvd : k i ∣ K := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, hkpow i, one_pow]

end PMFHTCore

/-! ### 4. Parseval's Theorem, Energy Conservation, Boundedness, and Normalized Algorithm -/

section EnergyAndBoundedness

/-- Manifold weighted inner product `⟨f, g⟩_B = f^* B g` on `ℂ^N`. -/
def manifoldInner {N : ℕ} (b : Fin N → ℝ) (f g : Fin N → ℂ) : ℂ :=
  star f ⬝ᵥ (massMatrixC b *ᵥ g)

theorem manifoldInner_def {N : ℕ} (b : Fin N → ℝ) (f g : Fin N → ℂ) :
    manifoldInner b f g = star f ⬝ᵥ (massMatrixC b *ᵥ g) :=
  manifoldInner.eq_1 b f g

/-- Real manifold weighted inner product `⟨f, g⟩_B = fᵀ B g` on `ℝ^N`. -/
def manifoldInnerReal {N : ℕ} (b : Fin N → ℝ) (f g : Fin N → ℝ) : ℝ :=
  f ⬝ᵥ (massMatrix b *ᵥ g)

theorem manifoldInnerReal_def {N : ℕ} (b : Fin N → ℝ) (f g : Fin N → ℝ) :
    manifoldInnerReal b f g = f ⬝ᵥ (massMatrix b *ᵥ g) :=
  manifoldInnerReal.eq_1 b f g

theorem manifoldInner_ofRealVec {N : ℕ} (b : Fin N → ℝ) (f g : Fin N → ℝ) :
    manifoldInner b (ofRealVec f) (ofRealVec g) = (manifoldInnerReal b f g : ℂ) := by
  rw [manifoldInner_def, manifoldInnerReal_def]
  simp only [dotProduct, Matrix.mulVec, massMatrixC_apply, massMatrix_apply, ofRealVec_apply,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Parseval's theorem for the PMFHT: the Euclidean inner product in the `α`-order fractional
spectral domain equals the `B`-weighted manifold inner product `⟨f, g⟩_B`. -/
theorem parseval_pmfht {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g : Fin N → ℂ) :
    inner ℂ (WithLp.toLp 2 (pmfhtForward H b hb hH α f))
        (WithLp.toLp 2 (pmfhtForward H b hb hH α g)) =
      manifoldInner b f g := by
  let F := pmfhtMatrix H b hb hH α
  let u := massMatrixSqrtC b *ᵥ f
  let v := massMatrixSqrtC b *ᵥ g
  have hF : Fᴴ * F = 1 := pmfhtMatrix_conjTranspose_mul_self hb hH α
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  change star (F *ᵥ u) ⬝ᵥ (F *ᵥ v) = star f ⬝ᵥ (massMatrixC b *ᵥ g)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hF, Matrix.vecMul_one]
  have hB : (massMatrixSqrtC b)ᴴ * massMatrixSqrtC b = massMatrixC b := by
    have hh : (massMatrixSqrtC b)ᴴ = massMatrixSqrtC b := isHermitian_massMatrixSqrtC b
    rw [hh, massMatrixSqrtC_mul_self (fun i ↦ (hb i).le)]
  change star (massMatrixSqrtC b *ᵥ f) ⬝ᵥ (massMatrixSqrtC b *ᵥ g) = _
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hB,
    ← Matrix.dotProduct_mulVec]

/-- Real-signal specialization of Parseval's theorem. -/
theorem parseval_pmfht_real {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f g : Fin N → ℝ) :
    inner ℂ (WithLp.toLp 2 (pmfhtForward H b hb hH α (ofRealVec f)))
        (WithLp.toLp 2 (pmfhtForward H b hb hH α (ofRealVec g))) =
      (manifoldInnerReal b f g : ℂ) := by
  rw [parseval_pmfht hb hH α (ofRealVec f) (ofRealVec g), manifoldInner_ofRealVec]

/-- Energy conservation of the PMFHT: `‖\hat{f}^{(α)}‖₂² = fᵀ B f`. -/
theorem energy_conservation_pmfht {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℝ) :
    ‖WithLp.toLp 2 (pmfhtForward H b hb hH α (ofRealVec f))‖ ^ 2 =
      manifoldInnerReal b f f := by
  have hp := congrArg RCLike.re (parseval_pmfht_real hb hH α f f)
  rw [inner_self_eq_norm_sq, RCLike.re_eq_complex_re, Complex.ofReal_re] at hp
  exact hp

/-- Complex-signal energy conservation: `‖\hat{f}^{(α)}‖₂² = Re ⟨f, f⟩_B`. -/
theorem energy_conservation_pmfht_complex {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℂ) :
    ‖WithLp.toLp 2 (pmfhtForward H b hb hH α f)‖ ^ 2 = (manifoldInner b f f).re := by
  have hp := congrArg RCLike.re (parseval_pmfht hb hH α f f)
  rw [inner_self_eq_norm_sq, RCLike.re_eq_complex_re] at hp
  exact hp

/-- Norm identity for the PMFHT: `‖\hat{f}^{(α)}‖₂ = ‖B^{1/2} f‖₂`. -/
theorem boundedness_pmfht_norm_eq {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℂ) :
    ‖WithLp.toLp 2 (pmfhtForward H b hb hH α f)‖ =
      ‖WithLp.toLp 2 (massMatrixSqrtC b *ᵥ f)‖ := by
  have h1 : ‖WithLp.toLp 2 (pmfhtForward H b hb hH α f)‖ ^ 2 =
      ‖WithLp.toLp 2 (pmfhtForward H b hb hH 0 f)‖ ^ 2 := by
    rw [energy_conservation_pmfht_complex hb hH α f,
      energy_conservation_pmfht_complex hb hH 0 f]
  rw [pmfhtForward_zero hb hH f] at h1
  nlinarith [norm_nonneg (WithLp.toLp 2 (pmfhtForward H b hb hH α f)),
    norm_nonneg (WithLp.toLp 2 (massMatrixSqrtC b *ᵥ f))]

/-- Boundedness of the PMFHT: `‖\hat{f}^{(α)}‖₂ ≤ ‖B^{1/2}‖₂ ‖f‖₂`. -/
theorem boundedness_pmfht {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℂ) :
    ‖WithLp.toLp 2 (pmfhtForward H b hb hH α f)‖ ≤
      ‖massMatrixSqrtC b‖ * ‖WithLp.toLp 2 f‖ := by
  rw [boundedness_pmfht_norm_eq hb hH α f]
  exact (massMatrixSqrtC b).l2_opNorm_mulVec (WithLp.toLp 2 f)

/-- Real-signal boundedness of the PMFHT:
`‖\hat{f}^{(α)}‖₂ = ‖B^{1/2} f‖₂ ≤ ‖B^{1/2}‖₂ ‖f‖₂`. -/
theorem boundedness_pmfht_real {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (f : Fin N → ℝ) :
    ‖WithLp.toLp 2 (pmfhtForward H b hb hH α (ofRealVec f))‖ =
        ‖WithLp.toLp 2 (massMatrixSqrt b *ᵥ f)‖ ∧
      ‖WithLp.toLp 2 (pmfhtForward H b hb hH α (ofRealVec f))‖ ≤
        ‖massMatrixSqrt b‖ * ‖WithLp.toLp 2 f‖ := by
  have heq : ‖WithLp.toLp 2 (pmfhtForward H b hb hH α (ofRealVec f))‖ =
      ‖WithLp.toLp 2 (massMatrixSqrt b *ᵥ f)‖ := by
    have hsq1 := energy_conservation_pmfht hb hH α f
    have hsq2 : ‖WithLp.toLp 2 (massMatrixSqrt b *ᵥ f)‖ ^ 2 = manifoldInnerReal b f f := by
      rw [EuclideanSpace.norm_sq_eq]
      have hB : massMatrixSqrt b * massMatrixSqrt b = massMatrix b :=
        massMatrixSqrt_mul_self (fun i ↦ (hb i).le)
      have hdot : (massMatrixSqrt b *ᵥ f) ⬝ᵥ (massMatrixSqrt b *ᵥ f) =
           f ⬝ᵥ (massMatrix b *ᵥ f) := by
        calc (massMatrixSqrt b *ᵥ f) ⬝ᵥ (massMatrixSqrt b *ᵥ f)
            = (f ᵥ* (massMatrixSqrt b)ᵀ) ⬝ᵥ (massMatrixSqrt b *ᵥ f) := by
                rw [Matrix.vecMul_transpose]
          _ = (f ᵥ* massMatrixSqrt b) ⬝ᵥ (massMatrixSqrt b *ᵥ f) := by
                rw [(massMatrixSqrt_isSymm b).eq]
          _ = ((f ᵥ* massMatrixSqrt b) ᵥ* massMatrixSqrt b) ⬝ᵥ f := by
                rw [Matrix.dotProduct_mulVec]
          _ = (f ᵥ* (massMatrixSqrt b * massMatrixSqrt b)) ⬝ᵥ f := by
                rw [Matrix.vecMul_vecMul]
          _ = f ⬝ᵥ (massMatrix b *ᵥ f) := by
                rw [hB, ← Matrix.dotProduct_mulVec]
      rw [manifoldInnerReal_def, ← hdot]
      simp only [Real.norm_eq_abs, sq_abs, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (pmfhtForward H b hb hH α (ofRealVec f))),
      norm_nonneg (WithLp.toLp 2 (massMatrixSqrt b *ᵥ f))]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (massMatrixSqrt b).l2_opNorm_mulVec (WithLp.toLp 2 f)

/-- Bounded linear operator on `EuclideanSpace ℂ (Fin N)` representing the order-`α` PMFHT. -/
def pmfhtForwardCLM {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (pmfhtMatrix H b hb hH α * massMatrixSqrtC b)

theorem pmfhtForwardCLM_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (f : EuclideanSpace ℂ (Fin N)) :
    (pmfhtForwardCLM H b hb hH α f).ofLp = pmfhtForward H b hb hH α f.ofLp := by
  rw [pmfhtForwardCLM, Matrix.ofLp_toEuclideanCLM, ← Matrix.mulVec_mulVec, pmfhtForward_def]

/-- End-to-end normalized orthogonal PMFHT computation from point cloud `P`, positive Voronoi
weights `b`, heat scale `t`, and fractional order `α`. -/
def algPMFHTNormalizedOrthogonal {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (t α : ℝ) (f : Fin N → ℂ) : Fin N → ℂ :=
  pmfhtForward (pmhbMatrix P b t) b hb (pmhbMatrix_orthogonality P hb t) α f

theorem algPMFHTNormalizedOrthogonal_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (t α : ℝ) (f : Fin N → ℂ) :
    algPMFHTNormalizedOrthogonal P b hb t α f =
      pmfhtForward (pmhbMatrix P b t) b hb (pmhbMatrix_orthogonality P hb t) α f :=
  algPMFHTNormalizedOrthogonal.eq_1 P b hb t α f

theorem algPMFHTNormalizedOrthogonal_energy {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (t α : ℝ) (f : Fin N → ℝ) :
    ‖WithLp.toLp 2 (algPMFHTNormalizedOrthogonal P b hb t α (ofRealVec f))‖ ^ 2 =
      manifoldInnerReal b f f := by
  rw [algPMFHTNormalizedOrthogonal_def]
  exact energy_conservation_pmfht hb (pmhbMatrix_orthogonality P hb t) α f

end EnergyAndBoundedness

end Papers.arxiv_2605_00042
