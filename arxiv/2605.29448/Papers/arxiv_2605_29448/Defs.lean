module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff A. Bilmes, Gantavya Bhatt, Arnav M.
   Das, "How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral
   Functions", arXiv:2605.29448 (v2), https://arxiv.org/abs/2605.29448v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Optimization.SubmodularityRatio.WeakSubmodularity
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Shared Definitions for Spectral Submodularity, Weak Matrix Monotonicity, and the Vendi Score

Canonical definitions and API lemmas for the paper *How Much Is a Dataset Worth? Scaling Laws,
the Vendi Score, and Matrix Spectral Functions* (`arXiv:2605.29448v2`).

## Main declarations

- Principal submatrices and outer-product Gram matrices: `principalSubmatrix`, `rowSubmatrix`,
  `outerGram`, `trace_cfc_mul_transpose`.
- Matrix spectral functions: `matrixSpectralFun`, `outerMatrixSpectralFun`,
  `outerMatrixSpectralFun_eq_matrixSpectralFun`.
- Matrix monotonicity, weak matrix monotonicity, and Loewner matrices: `IsMatrixMonotoneOn`,
  `IsMatrixAntitoneOn`, `IsWeaklyMatrixMonotoneOn`, `IsWeaklyMatrixAntitoneOn`,
  `IsNegWeaklyMatrixMonotoneOn`, `loewnerMatrix`.
- Weak DR submodularity: `IsWeaklyDRSubmodular`, `IsWeaklyDRSubmodularOn`.
- Vendi score and analytical scalar families: `logVendiScore`, `vendiScore`,
  `renyiVendiScore`, `xi1`, `xi2`, `xi3`, `xi4`, `phi1`, `phi2`, `phi3`.

## Source correspondence

- Section 3: `principalSubmatrix`,
  `matrixSpectralFun`, `outerGram`, `outerMatrixSpectralFun`, `IsMatrixMonotoneOn`,
  `IsMatrixAntitoneOn`.
- Section 3.1: `xi1`, `xi2`, `xi3`, `xi4`, `logVendiScore`, `vendiScore`.
- Section 3.2: `IsWeaklyDRSubmodular`,
  `IsWeaklyDRSubmodularOn`, `IsWeaklyMatrixMonotoneOn`, `IsWeaklyMatrixAntitoneOn`,
  `IsNegWeaklyMatrixMonotoneOn`, `phi1`, `phi2`, `phi3`.
- Appendix E: `renyiVendiScore`.
- Appendix F: `loewnerMatrix`.

## Formalization notes

None (all definitions in this module match the compiled source, with domain intervals
explicitly tracked for totalized operations).
-/

public section

noncomputable section

open Matrix Set Real
open scoped MatrixOrder

namespace Papers.arxiv_2605_29448

/-! ### Principal Submatrices and Outer-Product Gram Matrices -/

section Submatrices

/-- Principal submatrix of `B : Matrix E E R` indexed by `X : Finset E`. -/
def principalSubmatrix {E R : Type*} (B : Matrix E E R) (X : Finset E) : Matrix X X R :=
  B.submatrix Subtype.val Subtype.val

theorem principalSubmatrix_def {E R : Type*} (B : Matrix E E R) (X : Finset E) :
    principalSubmatrix B X = B.submatrix Subtype.val Subtype.val := by rfl

@[simp]
theorem principalSubmatrix_apply {E R : Type*} (B : Matrix E E R) (X : Finset E) (i j : X) :
    principalSubmatrix B X i j = B i.1 j.1 := by rfl

theorem isSymm_principalSubmatrix {E R : Type*} {B : Matrix E E R}
    (hB : B.IsSymm) (X : Finset E) : (principalSubmatrix B X).IsSymm := by
  ext i j
  exact congr_fun₂ hB.eq i.1 j.1

theorem isHermitian_principalSubmatrix {E R : Type*} [Star R] {B : Matrix E E R}
    (hB : B.IsHermitian) (X : Finset E) : (principalSubmatrix B X).IsHermitian :=
  hB.submatrix Subtype.val

theorem posSemidef_principalSubmatrix {E R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {B : Matrix E E R} (hB : B.PosSemidef) (X : Finset E) :
    (principalSubmatrix B X).PosSemidef :=
  hB.submatrix Subtype.val

theorem posDef_principalSubmatrix {E R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {B : Matrix E E R} (hB : B.PosDef) (X : Finset E) :
    (principalSubmatrix B X).PosDef :=
  hB.submatrix Subtype.coe_injective

/-- Row submatrix of design matrix `D : Matrix E ι R` indexed by `X : Finset E`. -/
def rowSubmatrix {E ι R : Type*} (D : Matrix E ι R) (X : Finset E) : Matrix X ι R :=
  D.submatrix Subtype.val id

theorem rowSubmatrix_def {E ι R : Type*} (D : Matrix E ι R) (X : Finset E) :
    rowSubmatrix D X = D.submatrix Subtype.val id := by rfl

@[simp]
theorem rowSubmatrix_apply {E ι R : Type*} (D : Matrix E ι R) (X : Finset E)
    (i : X) (j : ι) : rowSubmatrix D X i j = D i.1 j := by rfl

/-- Outer-product Gram matrix `D[X]ᵀ * D[X]` associated with subset `X : Finset E` of a
design matrix `D : Matrix E ι R`. -/
def outerGram {E ι R : Type*} [NonUnitalNonAssocSemiring R]
    (D : Matrix E ι R) (X : Finset E) : Matrix ι ι R :=
  (rowSubmatrix D X)ᵀ * rowSubmatrix D X

theorem outerGram_def {E ι R : Type*} [NonUnitalNonAssocSemiring R]
    (D : Matrix E ι R) (X : Finset E) :
    outerGram D X = (rowSubmatrix D X)ᵀ * rowSubmatrix D X := by rfl

@[simp]
theorem outerGram_empty {E ι R : Type*} [NonUnitalNonAssocSemiring R]
    (D : Matrix E ι R) : outerGram D ∅ = 0 := by
  ext i j
  simp [outerGram_def, Matrix.mul_apply]

theorem outerGram_eq_sum_vecMulVec {E ι R : Type*} [CommSemiring R]
    (D : Matrix E ι R) (X : Finset E) :
    outerGram D X = ∑ k ∈ X, Matrix.vecMulVec (D k) (D k) := by
  ext i j
  simp only [outerGram_def, Matrix.mul_apply, Matrix.transpose_apply, rowSubmatrix_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply]
  simpa using (Finset.sum_coe_sort X (fun k ↦ D k i * D k j))

theorem outerGram_insert {E ι R : Type*} [DecidableEq E] [CommSemiring R]
    (D : Matrix E ι R) {X : Finset E} {s : E} (hs : s ∉ X) :
    outerGram D (insert s X) = outerGram D X + Matrix.vecMulVec (D s) (D s) := by
  rw [outerGram_eq_sum_vecMulVec, Finset.sum_insert hs, outerGram_eq_sum_vecMulVec, add_comm]

theorem outerGram_posSemidef {E ι : Type*} (D : Matrix E ι ℝ) (X : Finset E) :
    (outerGram D X).PosSemidef := by
  simpa [outerGram_def] using Matrix.posSemidef_conjTranspose_mul_self (rowSubmatrix D X)

theorem outerGram_mono {E ι : Type*} (D : Matrix E ι ℝ) :
    Monotone (outerGram D) := by
  classical
  intro X Y hXY
  rw [Matrix.le_iff]
  have hdiff : outerGram D Y - outerGram D X = outerGram D (Y \ X) := by
    rw [outerGram_eq_sum_vecMulVec, outerGram_eq_sum_vecMulVec, outerGram_eq_sum_vecMulVec,
      ← Finset.sum_sdiff hXY, add_sub_cancel_right]
  rw [hdiff]
  exact outerGram_posSemidef D (Y \ X)

theorem principalSubmatrix_mul_transpose {E ι R : Type*} [Fintype ι] [CommSemiring R]
    (D : Matrix E ι R) (X : Finset E) :
    principalSubmatrix (D * Dᵀ) X = rowSubmatrix D X * (rowSubmatrix D X)ᵀ := by
  ext i j
  simp [rowSubmatrix_def, Matrix.mul_apply]

/-- Eigenvalue duality for trace spectral functions: for any real matrix `M : Matrix m n ℝ`
and scalar function `ϕ` vanishing at `0`, `tr(ϕ(M * Mᵀ)) = tr(ϕ(Mᵀ * M))`. -/
theorem trace_cfc_mul_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) :
    (cfc ϕ (M * Mᵀ)).trace = (cfc ϕ (Mᵀ * M)).trace := by
  have h1 : (M * Mᵀ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  have h2 : (Mᵀ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  rw [h1.trace_cfc, h2.trace_cfc]
  rcases le_total (Fintype.card m) (Fintype.card n) with hle | hle
  · have hchar : (Mᵀ * M).charpoly = Polynomial.X ^ (Fintype.card n - Fintype.card m) *
        (M * Mᵀ).charpoly := Matrix.charpoly_mul_comm_of_le Mᵀ M hle
    have hsum := h2.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul h1 hchar ϕ
    simpa [hϕ0] using hsum.symm
  · have hchar : (M * Mᵀ).charpoly = Polynomial.X ^ (Fintype.card m - Fintype.card n) *
        (Mᵀ * M).charpoly := Matrix.charpoly_mul_comm_of_le M Mᵀ hle
    have hsum := h1.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul h2 hchar ϕ
    simpa [hϕ0] using hsum

end Submatrices

/-! ### Matrix Spectral Functions -/

section MatrixSpectral

/-- Matrix spectral set function `f(X) = tr(ϕ(B_X))` formed from principal submatrices of
`B : Matrix E E ℝ`. -/
def matrixSpectralFun {E : Type*} (ϕ : ℝ → ℝ) (B : Matrix E E ℝ) (X : Finset E) : ℝ :=
  by classical exact (cfc ϕ (principalSubmatrix B X)).trace

theorem matrixSpectralFun_def {E : Type*} [DecidableEq E] (ϕ : ℝ → ℝ)
    (B : Matrix E E ℝ) (X : Finset E) :
    matrixSpectralFun ϕ B X = (cfc ϕ (principalSubmatrix B X)).trace := by
  classical
  simp only [matrixSpectralFun]
  convert rfl

@[simp]
theorem matrixSpectralFun_empty {E : Type*} (ϕ : ℝ → ℝ) (B : Matrix E E ℝ) :
    matrixSpectralFun ϕ B ∅ = 0 := by
  simp [matrixSpectralFun, Matrix.trace]

theorem matrixSpectralFun_congr {E : Type*} [DecidableEq E] {ϕ₁ ϕ₂ : ℝ → ℝ}
    (B : Matrix E E ℝ) (X : Finset E)
    (h : ∀ x ∈ spectrum ℝ (principalSubmatrix B X), ϕ₁ x = ϕ₂ x) :
    matrixSpectralFun ϕ₁ B X = matrixSpectralFun ϕ₂ B X := by
  rw [matrixSpectralFun_def, matrixSpectralFun_def, cfc_congr h]

theorem matrixSpectralFun_add_const {E : Type*} (ϕ : ℝ → ℝ) (c : ℝ)
    {B : Matrix E E ℝ} (hB : B.IsSymm) (X : Finset E) :
    matrixSpectralFun (fun x ↦ ϕ x + c) B X = matrixSpectralFun ϕ B X + X.card * c := by
  classical
  have hBX : (principalSubmatrix B X).IsHermitian := isHermitian_principalSubmatrix hB X
  rw [matrixSpectralFun_def, matrixSpectralFun_def, hBX.trace_cfc, hBX.trace_cfc]
  simp [Finset.sum_add_distrib]

/-- Outer-product matrix spectral set function `f(X) = tr(ϕ(D[X]ᵀ D[X]))` on a design
matrix `D : Matrix E ι ℝ`. -/
def outerMatrixSpectralFun {E ι : Type*} [Fintype ι] [DecidableEq ι]
    (ϕ : ℝ → ℝ) (D : Matrix E ι ℝ) (X : Finset E) : ℝ :=
  (cfc ϕ (outerGram D X)).trace

theorem outerMatrixSpectralFun_def {E ι : Type*} [Fintype ι] [DecidableEq ι]
    (ϕ : ℝ → ℝ) (D : Matrix E ι ℝ) (X : Finset E) :
    outerMatrixSpectralFun ϕ D X = (cfc ϕ (outerGram D X)).trace := by rfl

@[simp]
theorem outerMatrixSpectralFun_empty_of_map_zero {E ι : Type*} [Fintype ι] [DecidableEq ι]
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) (D : Matrix E ι ℝ) :
    outerMatrixSpectralFun ϕ D ∅ = 0 := by
  simp [outerMatrixSpectralFun_def, outerGram_empty, hϕ0]

theorem outerMatrixSpectralFun_eq_matrixSpectralFun {E ι : Type*} [Fintype ι]
    [DecidableEq ι] {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) (D : Matrix E ι ℝ) (X : Finset E) :
    outerMatrixSpectralFun ϕ D X = matrixSpectralFun ϕ (D * Dᵀ) X := by
  classical
  rw [outerMatrixSpectralFun_def, outerGram_def, matrixSpectralFun_def,
    principalSubmatrix_mul_transpose]
  exact (trace_cfc_mul_transpose (rowSubmatrix D X) hϕ0).symm

end MatrixSpectral

/-! ### Matrix Monotonicity, Weak Matrix Monotonicity, and Loewner Matrices -/

section MatrixMonotonicity

/-- A scalar function `ψ : ℝ → ℝ` is *matrix monotone* on `s ⊆ ℝ` if `A ≤ B` implies
`cfc ψ A ≤ cfc ψ B` for all real symmetric matrices `A, B` of arbitrary finite size with
spectra in `s`. -/
def IsMatrixMonotoneOn (ψ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
    A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → A ≤ B → cfc ψ A ≤ cfc ψ B

theorem isMatrixMonotoneOn_def (ψ : ℝ → ℝ) (s : Set ℝ) :
    IsMatrixMonotoneOn ψ s =
      ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
        A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → A ≤ B →
          cfc ψ A ≤ cfc ψ B := by rfl

/-- A scalar function `ψ : ℝ → ℝ` is *matrix antitone* on `s ⊆ ℝ` if `A ≤ B` implies
`cfc ψ B ≤ cfc ψ A` for all real symmetric matrices `A, B` of arbitrary finite size with
spectra in `s`. -/
def IsMatrixAntitoneOn (ψ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
    A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → A ≤ B → cfc ψ B ≤ cfc ψ A

theorem isMatrixAntitoneOn_def (ψ : ℝ → ℝ) (s : Set ℝ) :
    IsMatrixAntitoneOn ψ s =
      ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
        A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → A ≤ B →
          cfc ψ B ≤ cfc ψ A := by rfl

theorem isMatrixAntitoneOn_iff_neg (ψ : ℝ → ℝ) (s : Set ℝ) :
    IsMatrixAntitoneOn ψ s ↔ IsMatrixMonotoneOn (fun x ↦ -ψ x) s := by
  constructor <;> intro h m A B hA hB hsA hsB hAB
  · rw [cfc_neg, cfc_neg]
    exact neg_le_neg (h m A B hA hB hsA hsB hAB)
  · have := h m A B hA hB hsA hsB hAB
    rw [cfc_neg, cfc_neg] at this
    exact neg_le_neg_iff.mp this

/-- Transfer matrix monotonicity from `Fin m` to any finite index type `ι`. -/
theorem IsMatrixMonotoneOn.cfc_le_cfc {ψ : ℝ → ℝ} {s : Set ℝ}
    (hψ : IsMatrixMonotoneOn ψ s) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hsA : spectrum ℝ A ⊆ s) (hsB : spectrum ℝ B ⊆ s) (hAB : A ≤ B) :
    cfc ψ A ≤ cfc ψ B := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let U : Matrix (Fin (Fintype.card ι)) ι ℝ := Matrix.of fun i j ↦ if e j = i then 1 else 0
  have hU_tmul : Uᵀ * U = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, mul_ite, mul_one,
      mul_zero]
    by_cases h : j₁ = j₂ <;> simp [Matrix.one_apply, h]
  let A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := U * A * Uᵀ
  let B' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := U * B * Uᵀ
  have hA' : A'.IsSymm := by
    change A'.IsHermitian
    simpa [A'] using Matrix.isHermitian_conjTranspose_mul_mul Uᵀ hA
  have hB' : B'.IsSymm := by
    change B'.IsHermitian
    simpa [B'] using Matrix.isHermitian_conjTranspose_mul_mul Uᵀ hB
  have hA_eq : A' = Matrix.reindexAlgEquiv ℝ ℝ e A := by
    ext i₁ i₂
    simp only [A', U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp_rw [← e.eq_symm_apply]
    simp
  have hB_eq : B' = Matrix.reindexAlgEquiv ℝ ℝ e B := by
    ext i₁ i₂
    simp only [B', U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp_rw [← e.eq_symm_apply]
    simp
  have hspecA' : spectrum ℝ A' ⊆ s := by
    rw [hA_eq, AlgEquiv.spectrum_eq]
    exact hsA
  have hspecB' : spectrum ℝ B' ⊆ s := by
    rw [hB_eq, AlgEquiv.spectrum_eq]
    exact hsB
  have hAB' : A' ≤ B' := by
    rw [Matrix.le_iff] at hAB ⊢
    have hdiff : B' - A' = U * (B - A) * Uᵀ := by
      simp [A', B', Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    simpa using Matrix.PosSemidef.mul_mul_conjTranspose_same hAB U
  have hcfc' := hψ (Fintype.card ι) A' B' hA' hB' hspecA' hspecB' hAB'
  have hcfcA : cfc ψ A = Uᵀ * cfc ψ A' * U := by
    have hmul : A' * U = U * A := by simp [A', Matrix.mul_assoc, hU_tmul]
    have hc := Matrix.IsHermitian.cfc_mul_eq_mul_cfc (A := A') (B := A) hA' hA hmul ψ
    calc
      cfc ψ A = (Uᵀ * U) * cfc ψ A := by rw [hU_tmul, Matrix.one_mul]
      _ = Uᵀ * (U * cfc ψ A) := by rw [Matrix.mul_assoc]
      _ = Uᵀ * (cfc ψ A' * U) := by rw [hc]
      _ = Uᵀ * cfc ψ A' * U := by rw [Matrix.mul_assoc]
  have hcfcB : cfc ψ B = Uᵀ * cfc ψ B' * U := by
    have hmul : B' * U = U * B := by simp [B', Matrix.mul_assoc, hU_tmul]
    have hc := Matrix.IsHermitian.cfc_mul_eq_mul_cfc (A := B') (B := B) hB' hB hmul ψ
    calc
      cfc ψ B = (Uᵀ * U) * cfc ψ B := by rw [hU_tmul, Matrix.one_mul]
      _ = Uᵀ * (U * cfc ψ B) := by rw [Matrix.mul_assoc]
      _ = Uᵀ * (cfc ψ B' * U) := by rw [hc]
      _ = Uᵀ * cfc ψ B' * U := by rw [Matrix.mul_assoc]
  rw [hcfcA, hcfcB, Matrix.le_iff]
  rw [Matrix.le_iff] at hcfc'
  have hdiff : Uᵀ * cfc ψ B' * U - Uᵀ * cfc ψ A' * U = Uᵀ * (cfc ψ B' - cfc ψ A') * U := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  simpa using Matrix.PosSemidef.conjTranspose_mul_mul_same hcfc' U

/-- A scalar function `ψ : ℝ → ℝ` is `ζ`-weakly matrix monotone on `s ⊆ ℝ` (`ζ ∈ [0, 1]`) if
`A ≤ B` implies `ζ • cfc ψ A ≤ cfc ψ B`. -/
def IsWeaklyMatrixMonotoneOn (ζ : ℝ) (ψ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ζ ∈ Icc (0 : ℝ) 1 ∧
    ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
      A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → A ≤ B →
        ζ • cfc ψ A ≤ cfc ψ B

theorem isWeaklyMatrixMonotoneOn_def (ζ : ℝ) (ψ : ℝ → ℝ) (s : Set ℝ) :
    IsWeaklyMatrixMonotoneOn ζ ψ s =
      (ζ ∈ Icc (0 : ℝ) 1 ∧
        ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
          A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → A ≤ B →
            ζ • cfc ψ A ≤ cfc ψ B) := by rfl

/-- A scalar function `ψ : ℝ → ℝ` is `ζ`-weakly matrix antitone on `s ⊆ ℝ` (`ζ ∈ [0, 1]`) if
`A ≤ B` implies `ζ • cfc ψ B ≤ cfc ψ A`. -/
def IsWeaklyMatrixAntitoneOn (ζ : ℝ) (ψ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ζ ∈ Icc (0 : ℝ) 1 ∧
    ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
      A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → A ≤ B →
        ζ • cfc ψ B ≤ cfc ψ A

theorem isWeaklyMatrixAntitoneOn_def (ζ : ℝ) (ψ : ℝ → ℝ) (s : Set ℝ) :
    IsWeaklyMatrixAntitoneOn ζ ψ s =
      (ζ ∈ Icc (0 : ℝ) 1 ∧
        ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
          A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → A ≤ B →
            ζ • cfc ψ B ≤ cfc ψ A) := by rfl

/-- A non-positive scalar function `g : ℝ → ℝ` is `ζ`-weakly matrix monotone on `s ⊆ ℝ`
(`ζ ∈ [0, 1]`) if `A ≤ B` implies `cfc g A ≤ ζ • cfc g B` (equivalently `-g` is `ζ`-weakly
matrix antitone, and `(1 / ζ) • cfc g A ≤ cfc g B` when `ζ > 0`). -/
def IsNegWeaklyMatrixMonotoneOn (ζ : ℝ) (g : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ζ ∈ Icc (0 : ℝ) 1 ∧ (∀ x ∈ s, g x ≤ 0) ∧
    ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
      A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → A ≤ B →
        cfc g A ≤ ζ • cfc g B

theorem isNegWeaklyMatrixMonotoneOn_def (ζ : ℝ) (g : ℝ → ℝ) (s : Set ℝ) :
    IsNegWeaklyMatrixMonotoneOn ζ g s =
      (ζ ∈ Icc (0 : ℝ) 1 ∧ (∀ x ∈ s, g x ≤ 0) ∧
        ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ),
          A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s → A ≤ B →
            cfc g A ≤ ζ • cfc g B) := by rfl

theorem isNegWeaklyMatrixMonotoneOn_iff_antitone {ζ : ℝ} {ψ : ℝ → ℝ} {s : Set ℝ} :
    IsNegWeaklyMatrixMonotoneOn ζ (fun x ↦ -ψ x) s ↔
      (∀ x ∈ s, 0 ≤ ψ x) ∧ IsWeaklyMatrixAntitoneOn ζ ψ s := by
  constructor
  · rintro ⟨hζ, hnonpos, hle⟩
    refine ⟨fun x hx ↦ by simpa using hnonpos x hx, hζ, fun m A B hA hB hsA hsB hAB ↦ ?_⟩
    have := hle m A B hA hB hsA hsB hAB
    rw [cfc_neg, cfc_neg, smul_neg] at this
    exact neg_le_neg_iff.mp this
  · rintro ⟨hnonneg, hζ, hle⟩
    refine ⟨hζ, fun x hx ↦ neg_nonpos.mpr (hnonneg x hx), fun m A B hA hB hsA hsB hAB ↦ ?_⟩
    rw [cfc_neg, cfc_neg, smul_neg]
    exact neg_le_neg (hle m A B hA hB hsA hsB hAB)

theorem isNegWeaklyMatrixMonotoneOn_inv_smul {ζ : ℝ} (hζ : 0 < ζ) {g : ℝ → ℝ} {s : Set ℝ}
    (hg : IsNegWeaklyMatrixMonotoneOn ζ g s) {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hsA : spectrum ℝ A ⊆ s) (hsB : spectrum ℝ B ⊆ s)
    (hAB : A ≤ B) : (1 / ζ) • cfc g A ≤ cfc g B := by
  have hle := hg.2.2 m A B hA hB hsA hsB hAB
  rw [Matrix.le_iff] at hle ⊢
  have hmul : (1 / ζ) • (ζ • cfc g B - cfc g A) = cfc g B - (1 / ζ) • cfc g A := by
    rw [smul_sub, smul_smul, one_div_mul_cancel hζ.ne', one_smul]
  rw [← hmul]
  exact hle.smul (one_div_nonneg.mpr hζ.le)

/-- Loewner divided-difference matrix `L_ψ(x_1, ..., x_m)` with diagonal entries
`deriv ψ (x i)` and off-diagonal entries `(ψ (x i) - ψ (x j)) / (x i - x j)`. -/
def loewnerMatrix (ψ : ℝ → ℝ) {m : ℕ} (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then deriv ψ (x i) else (ψ (x i) - ψ (x j)) / (x i - x j)

theorem loewnerMatrix_def (ψ : ℝ → ℝ) {m : ℕ} (x : Fin m → ℝ) :
    loewnerMatrix ψ x =
      Matrix.of fun i j ↦ if i = j then deriv ψ (x i) else (ψ (x i) - ψ (x j)) / (x i - x j) :=
  by rfl

@[simp]
theorem loewnerMatrix_apply_diag (ψ : ℝ → ℝ) {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    loewnerMatrix ψ x i i = deriv ψ (x i) := by
  simp [loewnerMatrix_def]

theorem loewnerMatrix_apply_of_ne (ψ : ℝ → ℝ) {m : ℕ} (x : Fin m → ℝ) {i j : Fin m}
    (hij : i ≠ j) :
    loewnerMatrix ψ x i j = (ψ (x i) - ψ (x j)) / (x i - x j) := by
  simp [loewnerMatrix_def, hij]

theorem loewnerMatrix_eq_of_dslope (ψ : ℝ → ℝ) {m : ℕ} {x : Fin m → ℝ}
    (hx : Function.Injective x) :
    loewnerMatrix ψ x = Matrix.of fun i j ↦ dslope ψ (x i) (x j) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [loewnerMatrix_apply_diag]
  · rw [loewnerMatrix_apply_of_ne ψ x hij, Matrix.of_apply,
      dslope_of_ne _ (hx.ne hij).symm, slope_def_field]
    have h1 : x j - x i ≠ 0 := sub_ne_zero.mpr (hx.ne (Ne.symm hij))
    have h2 : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij)
    field_simp
    ring

theorem isSymm_loewnerMatrix (ψ : ℝ → ℝ) {m : ℕ} (x : Fin m → ℝ) :
    (loewnerMatrix ψ x).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.transpose_apply, loewnerMatrix_apply_of_ne ψ x hij,
      loewnerMatrix_apply_of_ne ψ x (Ne.symm hij)]
    by_cases hx : x i = x j
    · simp [hx]
    · have h1 : x i - x j ≠ 0 := sub_ne_zero.mpr hx
      have h2 : x j - x i ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      field_simp
      ring

theorem loewnerMatrix_isHermitian (ψ : ℝ → ℝ) {m : ℕ} (x : Fin m → ℝ) :
    (loewnerMatrix ψ x).IsHermitian :=
  isSymm_loewnerMatrix ψ x

end MatrixMonotonicity

/-! ### Weak DR Submodularity -/

section WeakDR

/-- A set function `f : Finset E → ℝ` is `ζ`-weakly DR submodular (`ζ ∈ [0, 1]`) if
`ζ * marginalReturn f s Y ≤ marginalReturn f s X` for all `X ⊆ Y` and `s ∉ Y`. -/
def IsWeaklyDRSubmodular {E : Type*} [DecidableEq E] (ζ : ℝ) (f : Finset E → ℝ) : Prop :=
  ζ ∈ Icc (0 : ℝ) 1 ∧
    ∀ X Y : Finset E, X ⊆ Y → ∀ s ∉ Y, ζ * marginalReturn f s Y ≤ marginalReturn f s X

theorem isWeaklyDRSubmodular_def {E : Type*} [DecidableEq E] (ζ : ℝ) (f : Finset E → ℝ) :
    IsWeaklyDRSubmodular ζ f =
      (ζ ∈ Icc (0 : ℝ) 1 ∧
        ∀ X Y : Finset E, X ⊆ Y → ∀ s ∉ Y, ζ * marginalReturn f s Y ≤ marginalReturn f s X) :=
  by rfl

/-- Restricted `ζ`-weakly DR submodularity on subsets of a finite ground set `U : Finset E`. -/
def IsWeaklyDRSubmodularOn {E : Type*} [DecidableEq E] (ζ : ℝ) (f : Finset E → ℝ)
    (U : Finset E) : Prop :=
  ζ ∈ Icc (0 : ℝ) 1 ∧
    ∀ X Y : Finset E, X ⊆ Y → Y ⊆ U → ∀ s ∈ U \ Y,
      ζ * marginalReturn f s Y ≤ marginalReturn f s X

theorem isWeaklyDRSubmodularOn_def {E : Type*} [DecidableEq E] (ζ : ℝ) (f : Finset E → ℝ)
    (U : Finset E) :
    IsWeaklyDRSubmodularOn ζ f U =
      (ζ ∈ Icc (0 : ℝ) 1 ∧
        ∀ X Y : Finset E, X ⊆ Y → Y ⊆ U → ∀ s ∈ U \ Y,
          ζ * marginalReturn f s Y ≤ marginalReturn f s X) := by rfl

theorem IsWeaklyDRSubmodular.on {E : Type*} [DecidableEq E] {ζ : ℝ} {f : Finset E → ℝ}
    (hf : IsWeaklyDRSubmodular ζ f) (U : Finset E) : IsWeaklyDRSubmodularOn ζ f U :=
  ⟨hf.1, fun X Y hXY _ s hs ↦ hf.2 X Y hXY s (Finset.mem_sdiff.mp hs).2⟩

theorem isWeaklyDRSubmodular_one_iff_isSubmodular {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} : IsWeaklyDRSubmodular 1 f ↔ TauCeti.IsSubmodular f := by
  rw [isSubmodular_iff_marginalReturn_antitone, isWeaklyDRSubmodular_def]
  constructor
  · rintro ⟨_, h⟩ S T hST e he
    simpa only [one_mul] using h S T hST e he
  · intro h
    refine ⟨Set.right_mem_Icc.mpr zero_le_one, fun X Y hXY s hs ↦ ?_⟩
    simpa only [one_mul] using h hXY hs

end WeakDR

/-! ### Vendi Score and Analytical Scalar Families -/

section VendiAndFamilies

/-- Shannon log Vendi score `log Vendi(X) = tr(-B_X log(B_X))`. -/
def logVendiScore {E : Type*} (B : Matrix E E ℝ) (X : Finset E) : ℝ :=
  matrixSpectralFun Real.negMulLog B X

theorem logVendiScore_def {E : Type*} (B : Matrix E E ℝ) (X : Finset E) :
    logVendiScore B X = matrixSpectralFun Real.negMulLog B X := by rfl

@[simp]
theorem logVendiScore_empty {E : Type*} (B : Matrix E E ℝ) :
    logVendiScore B ∅ = 0 :=
  matrixSpectralFun_empty Real.negMulLog B

/-- Shannon Vendi score `Vendi(X) = exp(log Vendi(X))`. -/
def vendiScore {E : Type*} (B : Matrix E E ℝ) (X : Finset E) : ℝ :=
  Real.exp (logVendiScore B X)

theorem vendiScore_def {E : Type*} (B : Matrix E E ℝ) (X : Finset E) :
    vendiScore B X = Real.exp (logVendiScore B X) := by rfl

@[simp]
theorem vendiScore_empty {E : Type*} (B : Matrix E E ℝ) :
    vendiScore B ∅ = 1 := by
  simp [vendiScore_def]

/-- Generalized Rényi Vendi score of order `α ≥ 0`. At `α = 1`, this coincides with the Shannon
Vendi score; at `α = 0`, it equals the number of positive eigenvalues (`rank B_X`); for
`α > 0, α ≠ 1`, it equals `exp ((1 / (1 - α)) * log (tr (B_X ^ α)))`. -/
def renyiVendiScore {E : Type*} (α : ℝ) (B : Matrix E E ℝ) (X : Finset E) : ℝ :=
  by classical
    exact if α = 1 then vendiScore B X
      else if α = 0 then ((principalSubmatrix B X).rank : ℝ)
      else Real.exp ((1 / (1 - α)) *
        Real.log (cfc (fun x : ℝ ↦ x ^ α) (principalSubmatrix B X)).trace)

theorem renyiVendiScore_def {E : Type*} [DecidableEq E] (α : ℝ) (B : Matrix E E ℝ)
    (X : Finset E) :
    renyiVendiScore α B X =
      if α = 1 then vendiScore B X
      else if α = 0 then ((principalSubmatrix B X).rank : ℝ)
      else Real.exp ((1 / (1 - α)) *
        Real.log (cfc (fun x : ℝ ↦ x ^ α) (principalSubmatrix B X)).trace) := by
  classical
  simp only [renyiVendiScore]
  convert rfl

@[simp]
theorem renyiVendiScore_one {E : Type*} (B : Matrix E E ℝ) (X : Finset E) :
    renyiVendiScore 1 B X = vendiScore B X := by
  classical
  simp [renyiVendiScore]

@[simp]
theorem renyiVendiScore_zero {E : Type*} (B : Matrix E E ℝ) (X : Finset E) :
    renyiVendiScore 0 B X = by classical exact ((principalSubmatrix B X).rank : ℝ) := by
  classical
  simp [renyiVendiScore_def]

/-- First analytical spectral family `ξ₁(x) = -(t + x) log(t + x)`. -/
def xi1 (t x : ℝ) : ℝ := -((t + x) * Real.log (t + x))

/-- Second analytical spectral family `ξ₂(x) = log(t + x)`. -/
def xi2 (t x : ℝ) : ℝ := Real.log (t + x)

/-- Third analytical spectral family `ξ₃(x) = x ^ η`. -/
def xi3 (η x : ℝ) : ℝ := x ^ η

/-- Fourth analytical spectral family `ξ₄(x) = - (x ^ η)`. -/
def xi4 (η x : ℝ) : ℝ := -(x ^ η)

/-- First weakly matrix monotone concave family `φ₁(x) = 1 - (x + β) ^ (-α)`. -/
def phi1 (α β x : ℝ) : ℝ := 1 - (x + β) ^ (-α)

/-- Second weakly matrix monotone concave family `φ₂(x) = 1 - exp (-x)`. -/
def phi2 (x : ℝ) : ℝ := 1 - Real.exp (-x)

/-- Third weakly matrix monotone concave family `φ₃(x) = x / (1 + x ^ α) ^ (1 / α)`. -/
def phi3 (α x : ℝ) : ℝ := x / (1 + x ^ α) ^ (1 / α)

@[simp] theorem xi1_apply (t x : ℝ) : xi1 t x = -((t + x) * Real.log (t + x)) := by rfl
@[simp] theorem xi2_apply (t x : ℝ) : xi2 t x = Real.log (t + x) := by rfl
@[simp] theorem xi3_apply (η x : ℝ) : xi3 η x = x ^ η := by rfl
@[simp] theorem xi4_apply (η x : ℝ) : xi4 η x = -(x ^ η) := by rfl
@[simp] theorem phi1_apply (α β x : ℝ) : phi1 α β x = 1 - (x + β) ^ (-α) := by rfl
@[simp] theorem phi2_apply (x : ℝ) : phi2 x = 1 - Real.exp (-x) := by rfl
@[simp] theorem phi3_apply (α x : ℝ) : phi3 α x = x / (1 + x ^ α) ^ (1 / α) := by rfl

end VendiAndFamilies

end Papers.arxiv_2605_29448
