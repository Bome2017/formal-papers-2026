module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Yesypenko, "Quasi-Optimal Randomized
   Recovery of $\mathcal{H}^2$ Matrices", arXiv:2610.04574, https://arxiv.org/abs/2610.04574.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Preliminaries, Adaptive Box Trees, and Nested Coordinate Spaces

Foundational infrastructure for multilevel $\mathcal{H}^2$ matrix approximation in Lean with
standard axioms: orthonormal-column and rectangular unitary matrix lemmas, Frobenius norm
isometries, entrywise mask restriction, one-level index splits (`BoxSurvIdx`, `BoxResIdx`), and
the adaptive box hierarchy `AdaptiveTree` with leaf partition theorems and near-neighbor masks.

## Main declarations

* `Papers.arxiv_2610_04574.IsOrthonormalCols`, `Papers.arxiv_2610_04574.IsUnitaryMatrix`,
  `Papers.arxiv_2610_04574.maskMatrix`: matrix orthogonality, block-column identities
  (`fromCols_conjTranspose_mul`, `fromCols_mul_conjTranspose`), Frobenius isometries, and
  entrywise masks.
* `Papers.arxiv_2610_04574.BoxSurvIdx`, `Papers.arxiv_2610_04574.BoxResIdx`: surviving and
  residual coordinate index types for a single compression level.
* `Papers.arxiv_2610_04574.AdaptiveTree`, `Papers.arxiv_2610_04574.LevelNear`: adaptive
  box hierarchy, descendant leaves, partition refinements, physical coordinate equivalences
  (`levelPhysEquiv`), and near-neighbor masks (`physNearMask`).

## Source correspondence

Corresponds to `main_flat.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_04574

theorem nested_sigma_ext {α : Type*} {P : α → Prop} {β : Type*} {Q : α → β → Prop}
    {R : β → Type*} {x y : Σ a : {a : α // P a}, Σ b : {b : β // Q a.1 b}, R b.1}
    (ha : x.1.1 = y.1.1) (hb : x.2.1.1 = y.2.1.1) (hr : x.2.2 ≍ y.2.2) : x = y := by
  rcases x with ⟨⟨a₁, _⟩, ⟨⟨b₁, _⟩, r₁⟩⟩; rcases y with ⟨⟨a₂, _⟩, ⟨⟨b₂, _⟩, r₂⟩⟩
  dsimp at ha hb hr; subst ha; subst hb; cases hr; rfl

/-! ### 1. Orthonormal Columns, Frobenius Isometries, Masks, and One-Level Index Splits -/

section Preliminaries

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A matrix `U : Matrix m k 𝕜` has orthonormal columns when `Uᴴ * U = 1`. -/
def IsOrthonormalCols {m k : Type*} [Fintype m] [DecidableEq k] (U : Matrix m k 𝕜) : Prop :=
  Uᴴ * U = 1

theorem isOrthonormalCols_def {m k : Type*} [Fintype m] [DecidableEq k] (U : Matrix m k 𝕜) :
    IsOrthonormalCols U = (Uᴴ * U = 1) := by rfl

@[simp, grind =]
theorem isOrthonormalCols_iff {m k : Type*} [Fintype m] [DecidableEq k] {U : Matrix m k 𝕜} :
    IsOrthonormalCols U ↔ Uᴴ * U = 1 := by rfl

/-- A rectangular-typed matrix `U : Matrix m n 𝕜` is unitary when `Uᴴ * U = 1` and `U * Uᴴ = 1`. -/
def IsUnitaryMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : Matrix m n 𝕜) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1

theorem isUnitaryMatrix_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : Matrix m n 𝕜) : IsUnitaryMatrix U = (Uᴴ * U = 1 ∧ U * Uᴴ = 1) := by rfl

@[simp, grind =]
theorem isUnitaryMatrix_iff {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U : Matrix m n 𝕜} : IsUnitaryMatrix U ↔ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by rfl

section MatrixUnitary

variable {l m n m' n' k₁ k₂ l₁ l₂ : Type*}

theorem IsUnitaryMatrix.isOrthonormalCols [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U : Matrix m n 𝕜} (hU : IsUnitaryMatrix U) : IsOrthonormalCols U := hU.1

theorem IsUnitaryMatrix.conjTranspose [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U : Matrix m n 𝕜} (hU : IsUnitaryMatrix U) : IsUnitaryMatrix Uᴴ :=
  ⟨by simpa using hU.2, by simpa using hU.1⟩

theorem isOrthonormalCols_one (m : Type*) [Fintype m] [DecidableEq m] :
    IsOrthonormalCols (1 : Matrix m m 𝕜) := by simp [IsOrthonormalCols]

theorem isUnitaryMatrix_one (m : Type*) [Fintype m] [DecidableEq m] :
    IsUnitaryMatrix (1 : Matrix m m 𝕜) := by simp [IsUnitaryMatrix]

theorem IsOrthonormalCols.mul [Fintype l] [Fintype m] [DecidableEq m] [DecidableEq n]
    {U : Matrix l m 𝕜} {V : Matrix m n 𝕜}
    (hU : IsOrthonormalCols U) (hV : IsOrthonormalCols V) : IsOrthonormalCols (U * V) := by
  rw [isOrthonormalCols_iff, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U V, hU, Matrix.one_mul, hV]

theorem IsUnitaryMatrix.mul [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix l m 𝕜} {V : Matrix m n 𝕜}
    (hU : IsUnitaryMatrix U) (hV : IsUnitaryMatrix V) : IsUnitaryMatrix (U * V) :=
  ⟨hU.isOrthonormalCols.mul hV.isOrthonormalCols,
    by simpa using hV.conjTranspose.isOrthonormalCols.mul hU.conjTranspose.isOrthonormalCols⟩

theorem isOrthonormalCols_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {mf nf : o → Type*} [∀ i, Fintype (mf i)] [∀ i, DecidableEq (nf i)]
    {M : ∀ i, Matrix (mf i) (nf i) 𝕜} (hM : ∀ i, IsOrthonormalCols (M i)) :
    IsOrthonormalCols (Matrix.blockDiagonal' M) := by
  rw [isOrthonormalCols_iff, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  have h1 : (fun i ↦ (M i)ᴴ * M i) = (1 : ∀ i, Matrix (nf i) (nf i) 𝕜) := funext fun i ↦ hM i
  rw [h1, Matrix.blockDiagonal'_one]

theorem isUnitaryMatrix_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {mf nf : o → Type*} [∀ i, Fintype (mf i)] [∀ i, DecidableEq (mf i)]
    [∀ i, Fintype (nf i)] [∀ i, DecidableEq (nf i)]
    {M : ∀ i, Matrix (mf i) (nf i) 𝕜} (hM : ∀ i, IsUnitaryMatrix (M i)) :
    IsUnitaryMatrix (Matrix.blockDiagonal' M) :=
  ⟨isOrthonormalCols_blockDiagonal' fun i ↦ (hM i).isOrthonormalCols, by
    simpa [Matrix.blockDiagonal'_conjTranspose] using
      isOrthonormalCols_blockDiagonal' fun i ↦ (hM i).conjTranspose.isOrthonormalCols⟩

theorem IsOrthonormalCols.submatrix_equiv [Fintype m] [Fintype m'] [DecidableEq n] [DecidableEq n']
    {U : Matrix m n 𝕜} (hU : IsOrthonormalCols U) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    IsOrthonormalCols (U.submatrix e₁ e₂) := by
  rw [isOrthonormalCols_iff, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    hU, Matrix.submatrix_one_equiv]

theorem IsUnitaryMatrix.submatrix_equiv [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    {U : Matrix m n 𝕜} (hU : IsUnitaryMatrix U) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    IsUnitaryMatrix (U.submatrix e₁ e₂) :=
  ⟨hU.isOrthonormalCols.submatrix_equiv e₁ e₂, by
    simpa [Matrix.conjTranspose_submatrix] using
      hU.conjTranspose.isOrthonormalCols.submatrix_equiv e₂ e₁⟩

@[simp] theorem conjTranspose_fromCols (U₁ : Matrix m k₁ 𝕜) (U₂ : Matrix m k₂ 𝕜) :
    (Matrix.fromCols U₁ U₂)ᴴ = Matrix.fromRows U₁ᴴ U₂ᴴ := by ext (i | i) j <;> rfl

@[simp] theorem conjTranspose_fromRows (U₁ : Matrix m k₁ 𝕜) (U₂ : Matrix n k₁ 𝕜) :
    (Matrix.fromRows U₁ U₂)ᴴ = Matrix.fromCols U₁ᴴ U₂ᴴ := by ext i (j | j) <;> rfl

theorem fromCols_conjTranspose_mul [Fintype m]
    (U₁ : Matrix m k₁ 𝕜) (U₂ : Matrix m k₂ 𝕜) (V₁ : Matrix m l₁ 𝕜) (V₂ : Matrix m l₂ 𝕜) :
    (Matrix.fromCols U₁ U₂)ᴴ * Matrix.fromCols V₁ V₂ =
      Matrix.fromBlocks (U₁ᴴ * V₁) (U₁ᴴ * V₂) (U₂ᴴ * V₁) (U₂ᴴ * V₂) := by
  rw [conjTranspose_fromCols, Matrix.fromRows_mul_fromCols]

theorem fromCols_mul_conjTranspose [Fintype k₁] [Fintype k₂]
    (U₁ : Matrix m k₁ 𝕜) (U₂ : Matrix m k₂ 𝕜) (V₁ : Matrix n k₁ 𝕜) (V₂ : Matrix n k₂ 𝕜) :
    Matrix.fromCols U₁ U₂ * (Matrix.fromCols V₁ V₂)ᴴ = U₁ * V₁ᴴ + U₂ * V₂ᴴ := by
  rw [conjTranspose_fromCols, Matrix.fromCols_mul_fromRows]

theorem isOrthonormalCols_fromCols_iff [Fintype m] [DecidableEq k₁] [DecidableEq k₂]
    (U₁ : Matrix m k₁ 𝕜) (U₂ : Matrix m k₂ 𝕜) :
    IsOrthonormalCols (Matrix.fromCols U₁ U₂) ↔
      IsOrthonormalCols U₁ ∧ U₁ᴴ * U₂ = 0 ∧ IsOrthonormalCols U₂ := by
  rw [isOrthonormalCols_iff, fromCols_conjTranspose_mul, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj]
  refine ⟨fun ⟨h11, h12, _, h22⟩ ↦ ⟨h11, h12, h22⟩, fun ⟨h11, h12, h22⟩ ↦ ⟨h11, h12, ?_, h22⟩⟩
  rw [← Matrix.conjTranspose_conjTranspose U₁, ← Matrix.conjTranspose_mul, h12,
    Matrix.conjTranspose_zero]

theorem isUnitaryMatrix_fromCols_iff [Fintype m] [DecidableEq m] [Fintype k₁] [DecidableEq k₁]
    [Fintype k₂] [DecidableEq k₂] (U₁ : Matrix m k₁ 𝕜) (U₂ : Matrix m k₂ 𝕜) :
    IsUnitaryMatrix (Matrix.fromCols U₁ U₂) ↔
      IsOrthonormalCols U₁ ∧ U₁ᴴ * U₂ = 0 ∧ IsOrthonormalCols U₂ ∧
        U₁ * U₁ᴴ + U₂ * U₂ᴴ = 1 := by
  rw [isUnitaryMatrix_iff, ← isOrthonormalCols_iff, isOrthonormalCols_fromCols_iff,
    fromCols_mul_conjTranspose, and_assoc, and_assoc]

theorem ofReal_frobenius_norm_sq [Fintype m] [Fintype n] (X : Matrix m n 𝕜) :
    ((‖X‖ ^ 2 : ℝ) : 𝕜) = (Xᴴ * X).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

theorem IsOrthonormalCols.frobenius_norm_mul_sq [Fintype l] [Fintype m] [DecidableEq m]
    [Fintype n] {U : Matrix l m 𝕜} (hU : IsOrthonormalCols U) (M : Matrix m n 𝕜) :
    ‖U * M‖ ^ 2 = ‖M‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [ofReal_frobenius_norm_sq, ofReal_frobenius_norm_sq, Matrix.conjTranspose_mul]
  have hprod : Mᴴ * Uᴴ * (U * M) = Mᴴ * M := by
    calc
      Mᴴ * Uᴴ * (U * M) = Mᴴ * (Uᴴ * U) * M := by simp only [Matrix.mul_assoc]
      _ = Mᴴ * M := by rw [hU, Matrix.mul_one]
  rw [hprod]

theorem IsOrthonormalCols.frobenius_norm_mul [Fintype l] [Fintype m] [DecidableEq m]
    [Fintype n] {U : Matrix l m 𝕜} (hU : IsOrthonormalCols U) (M : Matrix m n 𝕜) :
    ‖U * M‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]; exact hU.frobenius_norm_mul_sq M

theorem IsOrthonormalCols.frobenius_norm_mul_conjTranspose [Fintype m] [Fintype n]
    [Fintype l] [DecidableEq l] {V : Matrix n l 𝕜} (hV : IsOrthonormalCols V)
    (M : Matrix m l 𝕜) : ‖M * Vᴴ‖ = ‖M‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose (M * Vᴴ), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hV.frobenius_norm_mul,
    Matrix.frobenius_norm_conjTranspose]

theorem frobenius_norm_conj_of_orthonormalCols [Fintype m] [Fintype n] [Fintype k₁]
    [DecidableEq k₁] [Fintype l₁] [DecidableEq l₁] {U : Matrix m k₁ 𝕜} {V : Matrix n l₁ 𝕜}
    (hU : IsOrthonormalCols U) (hV : IsOrthonormalCols V) (C : Matrix k₁ l₁ 𝕜) :
    ‖U * C * Vᴴ‖ = ‖C‖ := by
  rw [hV.frobenius_norm_mul_conjTranspose, hU.frobenius_norm_mul]

theorem frobenius_norm_add_sum_sq_of_orthogonal {ι : Type*} [Fintype m] [Fintype n]
    (W₀ : Matrix m n 𝕜) (s : Finset ι) (M : ι → Matrix m n 𝕜)
    (hW : ∀ i ∈ s, ⟪W₀, M i⟫_𝕜 = 0)
    (hM : (s : Set ι).Pairwise fun i j ↦ ⟪M i, M j⟫_𝕜 = 0) :
    ‖W₀ + ∑ i ∈ s, M i‖ ^ 2 = ‖W₀‖ ^ 2 + ∑ i ∈ s, ‖M i‖ ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hWt : ∀ i ∈ t, ⟪W₀, M i⟫_𝕜 = 0 := fun i hi ↦ hW i (Finset.mem_cons_of_mem hi)
    have hMt : (t : Set ι).Pairwise fun i j ↦ ⟪M i, M j⟫_𝕜 = 0 :=
      hM.mono fun _ hx ↦ Finset.mem_cons_of_mem hx
    rw [Finset.sum_cons, Finset.sum_cons]
    have h_rearr : W₀ + (M a + ∑ i ∈ t, M i) = (W₀ + ∑ i ∈ t, M i) + M a := by abel
    have h_orth : ⟪W₀ + ∑ i ∈ t, M i, M a⟫_𝕜 = 0 := by
      rw [inner_add_left, hW a (Finset.mem_cons_self a t), zero_add, sum_inner]
      refine Finset.sum_eq_zero fun i hi ↦ hM (Finset.mem_cons_of_mem hi)
        (Finset.mem_cons_self a t) ?_
      rintro rfl; exact hat hi
    rw [h_rearr, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth,
      ← sq, ← sq, ih hWt hMt]
    ring

end MatrixUnitary

section MaskMatrix

variable {I J α : Type*} [DecidableEq I] [DecidableEq J]

/-- Entrywise restriction `[M]_S` of a matrix `M` to an index mask `S : Finset (I × J)`. -/
def maskMatrix [Zero α] (S : Finset (I × J)) (M : Matrix I J α) : Matrix I J α :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then M i j else 0

theorem maskMatrix_def [Zero α] (S : Finset (I × J)) (M : Matrix I J α) :
    maskMatrix S M = Matrix.of fun i j ↦ if (i, j) ∈ S then M i j else 0 := by rfl

@[simp, grind =]
theorem maskMatrix_apply [Zero α] (S : Finset (I × J)) (M : Matrix I J α) (i : I) (j : J) :
    maskMatrix S M i j = if (i, j) ∈ S then M i j else 0 := by rfl

theorem maskMatrix_add [AddZeroClass α] (S : Finset (I × J)) (M N : Matrix I J α) :
    maskMatrix S (M + N) = maskMatrix S M + maskMatrix S N := by
  ext i j; by_cases h : (i, j) ∈ S <;> simp [h]

theorem maskMatrix_sub [AddGroup α] (S : Finset (I × J)) (M N : Matrix I J α) :
    maskMatrix S (M - N) = maskMatrix S M - maskMatrix S N := by
  ext i j; by_cases h : (i, j) ∈ S <;> simp [h]

theorem maskMatrix_sdiff [AddGroup α] {S₁ S₂ : Finset (I × J)} (h : S₂ ⊆ S₁)
    (M : Matrix I J α) : maskMatrix (S₁ \ S₂) M = maskMatrix S₁ M - maskMatrix S₂ M := by
  ext i j
  by_cases h2 : (i, j) ∈ S₂
  · simp [h2, h h2]
  · by_cases h1 : (i, j) ∈ S₁ <;> simp [h1, h2]

theorem maskMatrix_compl [Fintype I] [Fintype J] [AddGroup α] (S : Finset (I × J))
    (M : Matrix I J α) : maskMatrix Sᶜ M = M - maskMatrix S M := by
  ext i j; by_cases h : (i, j) ∈ S <;> simp [h]

end MaskMatrix

/-- Surviving coordinate index type for box `b` relative to a compressed subset `proc`. -/
inductive BoxSurvIdx {B : Type*} (proc : Finset B) (Dom : B → Type*) (k : B → ℕ) (b : B) :
    Type _
  | compressed (hb : b ∈ proc) (i : Fin (k b)) : BoxSurvIdx proc Dom k b
  | uncompressed (hb : b ∉ proc) (i : Dom b) : BoxSurvIdx proc Dom k b

/-- Equivalence between compressed `BoxSurvIdx` and `Fin (k b)`. -/
def BoxSurvIdx.compressedEquiv {B : Type*} {proc : Finset B} {Dom : B → Type*} {k : B → ℕ}
    {b : B} (hb : b ∈ proc) : BoxSurvIdx proc Dom k b ≃ Fin (k b) where
  toFun | .compressed _ i => i | .uncompressed hnot _ => False.elim (hnot hb)
  invFun i := .compressed hb i
  left_inv x := by cases x with | compressed _ _ => rfl | uncompressed hn _ => exact (hn hb).elim
  right_inv _ := rfl

@[simp, grind =] theorem BoxSurvIdx.compressedEquiv_apply {B : Type*} {proc : Finset B}
    {Dom : B → Type*} {k : B → ℕ} {b : B} (hb : b ∈ proc) (hb' : b ∈ proc) (i : Fin (k b)) :
    BoxSurvIdx.compressedEquiv hb (.compressed hb' i : BoxSurvIdx proc Dom k b) = i := rfl

@[simp, grind =] theorem BoxSurvIdx.compressedEquiv_symm_apply {B : Type*} {proc : Finset B}
    {Dom : B → Type*} {k : B → ℕ} {b : B} (hb : b ∈ proc) (i : Fin (k b)) :
    (BoxSurvIdx.compressedEquiv hb).symm i = (.compressed hb i : BoxSurvIdx proc Dom k b) := rfl

/-- Equivalence between uncompressed `BoxSurvIdx` and `Dom b`. -/
def BoxSurvIdx.uncompressedEquiv {B : Type*} {proc : Finset B} {Dom : B → Type*} {k : B → ℕ}
    {b : B} (hb : b ∉ proc) : BoxSurvIdx proc Dom k b ≃ Dom b where
  toFun | .compressed hin _ => False.elim (hb hin) | .uncompressed _ i => i
  invFun i := .uncompressed hb i
  left_inv x := by cases x with | compressed hin _ => exact (hb hin).elim | uncompressed _ _ => rfl
  right_inv _ := rfl

@[simp, grind =] theorem BoxSurvIdx.uncompressedEquiv_apply {B : Type*} {proc : Finset B}
    {Dom : B → Type*} {k : B → ℕ} {b : B} (hb : b ∉ proc) (hb' : b ∉ proc) (i : Dom b) :
    BoxSurvIdx.uncompressedEquiv hb (.uncompressed hb' i : BoxSurvIdx proc Dom k b) = i := rfl

@[simp, grind =] theorem BoxSurvIdx.uncompressedEquiv_symm_apply {B : Type*} {proc : Finset B}
    {Dom : B → Type*} {k : B → ℕ} {b : B} (hb : b ∉ proc) (i : Dom b) :
    (BoxSurvIdx.uncompressedEquiv hb).symm i = (.uncompressed hb i : BoxSurvIdx proc Dom k b) :=
  rfl

instance instDecidableEqBoxSurvIdx {B : Type*} [DecidableEq B] {proc : Finset B} {Dom : B → Type*}
    [∀ b, DecidableEq (Dom b)] {k : B → ℕ} {b : B} : DecidableEq (BoxSurvIdx proc Dom k b) :=
  if hb : b ∈ proc then (BoxSurvIdx.compressedEquiv hb).decidableEq
  else (BoxSurvIdx.uncompressedEquiv hb).decidableEq

instance instFintypeBoxSurvIdx {B : Type*} [DecidableEq B] (proc : Finset B)
    (Dom : B → Type*) [∀ b, Fintype (Dom b)] (k : B → ℕ) (b : B) :
    Fintype (BoxSurvIdx proc Dom k b) :=
  if hb : b ∈ proc then Fintype.ofEquiv (Fin (k b)) (BoxSurvIdx.compressedEquiv hb).symm
  else Fintype.ofEquiv (Dom b) (BoxSurvIdx.uncompressedEquiv hb).symm

/-- Residual coordinate index type for box `b` relative to a compressed subset `proc`. -/
inductive BoxResIdx {B : Type*} (proc : Finset B) (Res : B → Type*) (b : B) : Type _
  | compressed (hb : b ∈ proc) (r : Res b) : BoxResIdx proc Res b

/-- Equivalence between compressed `BoxResIdx` and `Res b`. -/
def BoxResIdx.compressedEquiv {B : Type*} {proc : Finset B} {Res : B → Type*}
    {b : B} (hb : b ∈ proc) : BoxResIdx proc Res b ≃ Res b where
  toFun | .compressed _ r => r
  invFun r := .compressed hb r
  left_inv x := by cases x; rfl
  right_inv _ := rfl

@[simp, grind =] theorem BoxResIdx.compressedEquiv_apply {B : Type*} {proc : Finset B}
    {Res : B → Type*} {b : B} (hb : b ∈ proc) (hb' : b ∈ proc) (r : Res b) :
    BoxResIdx.compressedEquiv hb (.compressed hb' r : BoxResIdx proc Res b) = r := rfl

@[simp, grind =] theorem BoxResIdx.compressedEquiv_symm_apply {B : Type*} {proc : Finset B}
    {Res : B → Type*} {b : B} (hb : b ∈ proc) (r : Res b) :
    (BoxResIdx.compressedEquiv hb).symm r = (.compressed hb r : BoxResIdx proc Res b) := rfl

theorem BoxResIdx.isEmpty_of_not_mem {B : Type*} {proc : Finset B} {Res : B → Type*}
    {b : B} (hb : b ∉ proc) : IsEmpty (BoxResIdx proc Res b) :=
  ⟨fun | .compressed hin _ => hb hin⟩

instance instDecidableEqBoxResIdx {B : Type*} [DecidableEq B] {proc : Finset B} {Res : B → Type*}
    [∀ b, DecidableEq (Res b)] {b : B} : DecidableEq (BoxResIdx proc Res b) :=
  if hb : b ∈ proc then (BoxResIdx.compressedEquiv hb).decidableEq
  else fun x ↦ (BoxResIdx.isEmpty_of_not_mem hb).elim x

instance instFintypeBoxResIdx {B : Type*} [DecidableEq B] (proc : Finset B)
    (Res : B → Type*) [∀ b, Fintype (Res b)] (b : B) : Fintype (BoxResIdx proc Res b) :=
  if hb : b ∈ proc then Fintype.ofEquiv (Res b) (BoxResIdx.compressedEquiv hb).symm
  else @Fintype.ofIsEmpty _ (BoxResIdx.isEmpty_of_not_mem hb)

end Preliminaries

/-! ### 2. Adaptive Box Tree, Level Partitions, and Nested Near-Neighbor Masks -/

/-- An adaptive box hierarchy of maximum leaf depth `L` over a finite box set `Box`. -/
structure AdaptiveTree (Box : Type*) [Fintype Box] [DecidableEq Box] where
  /-- Maximum leaf depth in the tree. -/
  L : ℕ
  /-- Depth level of each box. -/
  lev : Box → ℕ
  /-- Parent box (`none` iff root at level `0`). -/
  parent : Box → Option Box
  /-- Finite set of child boxes of a box. -/
  children : Box → Finset Box
  lev_le : ∀ τ, lev τ ≤ L
  parent_eq_none_iff : ∀ τ, parent τ = none ↔ lev τ = 0
  mem_children_iff_parent : ∀ τ ν, ν ∈ children τ ↔ parent ν = some τ
  children_lev : ∀ {τ ν}, ν ∈ children τ → lev ν = lev τ + 1

namespace AdaptiveTree

variable {Box : Type*} [Fintype Box] [DecidableEq Box] (T : AdaptiveTree Box)

/-- Predicate asserting that `τ` is a leaf box (has no children). -/
def IsLeaf (τ : Box) : Prop := T.children τ = ∅
theorem isLeaf_def (τ : Box) : T.IsLeaf τ = (T.children τ = ∅) := by rfl
@[simp, grind =] theorem isLeaf_iff {τ : Box} : T.IsLeaf τ ↔ T.children τ = ∅ := by rfl

instance instDecidablePredIsLeaf : DecidablePred T.IsLeaf :=
  fun τ ↦ inferInstanceAs (Decidable (T.children τ = ∅))

/-- Finset of all leaf boxes in `T`. -/
def leaves : Finset Box := Finset.univ.filter T.IsLeaf
@[simp, grind =] theorem mem_leaves_iff {τ : Box} : τ ∈ T.leaves ↔ T.IsLeaf τ := by simp [leaves]
/-- Subtype of leaf boxes in `T`. -/
abbrev Leaf : Type _ := {lf : Box // T.IsLeaf lf}

theorem isLeaf_of_lev_eq_L {τ : Box} (h : T.lev τ = T.L) : T.IsLeaf τ := by
  rw [isLeaf_iff, Finset.eq_empty_iff_forall_notMem]
  intro ν hν; have := T.children_lev hν; have := T.lev_le ν; omega

theorem exists_parent_of_pos {ν : Box} (hpos : 0 < T.lev ν) :
    ∃ τ, T.parent ν = some τ ∧ ν ∈ T.children τ ∧ T.lev ν = T.lev τ + 1 := by
  cases hp : T.parent ν with
  | none => have := (T.parent_eq_none_iff ν).mp hp; omega
  | some τ =>
    have hmem : ν ∈ T.children τ := (T.mem_children_iff_parent τ ν).mpr hp
    exact ⟨τ, rfl, hmem, T.children_lev hmem⟩

/-- Unique ancestor of `τ` at level `min ℓ (T.lev τ)`. -/
def ancestorAt (T : AdaptiveTree Box) (ℓ : ℕ) (τ : Box) : Box :=
  if T.lev τ ≤ ℓ then τ
  else match hp : T.parent τ with
    | none => τ
    | some ρ =>
      have : T.lev ρ < T.lev τ := by
        have := T.children_lev ((T.mem_children_iff_parent ρ τ).mpr hp); omega
      ancestorAt T ℓ ρ
termination_by T.lev τ

theorem ancestorAt_of_lev_le {ℓ : ℕ} {τ : Box} (h : T.lev τ ≤ ℓ) :
    T.ancestorAt ℓ τ = τ := by rw [ancestorAt]; simp [h]

theorem ancestorAt_of_lt_lev {ℓ : ℕ} {τ ρ : Box} (hlt : ℓ < T.lev τ)
    (hp : T.parent τ = some ρ) : T.ancestorAt ℓ τ = T.ancestorAt ℓ ρ := by
  rw [ancestorAt]; split_ifs with hle
  · omega
  · split <;> simp_all

theorem lev_ancestorAt_eq_min (ℓ : ℕ) (τ : Box) :
    T.lev (T.ancestorAt ℓ τ) = min ℓ (T.lev τ) := by
  induction hn : T.lev τ using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    by_cases hle : T.lev τ ≤ ℓ
    · rw [T.ancestorAt_of_lev_le hle]; omega
    · push Not at hle
      obtain ⟨ρ, hp, _, hlev⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev τ)
      rw [T.ancestorAt_of_lt_lev hle hp, ih (T.lev ρ) (by omega) ρ rfl]; omega

theorem isLeaf_imp_not_lt_of_ancestorAt_eq {ℓ : ℕ} {τ x : Box} (hLeaf : T.IsLeaf τ)
    (hlt : ℓ < T.lev x) (hanc : T.ancestorAt ℓ x = τ) : False := by
  induction hn : T.lev x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨ρ, hp, hmem, hlev⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev x)
    rw [T.ancestorAt_of_lt_lev hlt hp] at hanc
    by_cases hρ : T.lev ρ ≤ ℓ
    · rw [T.ancestorAt_of_lev_le hρ] at hanc; subst hanc
      rw [isLeaf_iff] at hLeaf; simp [hLeaf] at hmem
    · push Not at hρ; exact ih (T.lev ρ) (by omega) hρ hanc rfl

theorem ancestorAt_trans {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) (τ : Box) :
    T.ancestorAt ℓ₁ (T.ancestorAt ℓ₂ τ) = T.ancestorAt ℓ₁ τ := by
  induction hn : T.lev τ using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    by_cases h₂ : T.lev τ ≤ ℓ₂
    · rw [T.ancestorAt_of_lev_le h₂]
    · push Not at h₂
      obtain ⟨ρ, hp, _, hlev⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev τ)
      rw [T.ancestorAt_of_lt_lev h₂ hp, T.ancestorAt_of_lt_lev (by omega) hp]
      exact ih (T.lev ρ) (by omega) ρ rfl

/-- Set of descendant leaves of a box `τ`. -/
def descLeaves (T : AdaptiveTree Box) (τ : Box) : Finset T.Leaf :=
  if h : T.IsLeaf τ then {⟨τ, h⟩}
  else
    (T.children τ).attach.biUnion fun ⟨ν, hν⟩ ↦
      have : T.L - T.lev ν < T.L - T.lev τ := by
        have := T.children_lev hν; have := T.lev_le ν; omega
      descLeaves T ν
termination_by T.L - T.lev τ

theorem descLeaves_of_isLeaf {τ : Box} (h : T.IsLeaf τ) : T.descLeaves τ = {⟨τ, h⟩} := by
  rw [descLeaves]; split_ifs; rfl

theorem descLeaves_of_not_isLeaf {τ : Box} (h : ¬ T.IsLeaf τ) :
    T.descLeaves τ = (T.children τ).biUnion T.descLeaves := by
  rw [descLeaves, dite_eq_right_iff.mpr fun hL ↦ (h hL).elim]; ext lf; simp

theorem mem_descLeaves_iff_ancestorAt {τ : Box} {lf : T.Leaf} :
    lf ∈ T.descLeaves τ ↔ T.lev τ ≤ T.lev lf.1 ∧ T.ancestorAt (T.lev τ) lf.1 = τ := by
  induction hd : T.L - T.lev τ using Nat.strong_induction_on generalizing τ with
  | _ d ih =>
    by_cases hLeaf : T.IsLeaf τ
    · rw [T.descLeaves_of_isLeaf hLeaf, Finset.mem_singleton, Subtype.ext_iff]
      refine ⟨fun h ↦ ?_, fun ⟨hle, hanc⟩ ↦ ?_⟩
      · subst h; exact ⟨le_rfl, T.ancestorAt_of_lev_le le_rfl⟩
      · rcases eq_or_lt_of_le hle with heq | hlt
        · change lf.1 = τ; rw [← hanc, T.ancestorAt_of_lev_le heq.ge]
        · exact (T.isLeaf_imp_not_lt_of_ancestorAt_eq hLeaf hlt hanc).elim
    · rw [T.descLeaves_of_not_isLeaf hLeaf, Finset.mem_biUnion]
      constructor
      · rintro ⟨ν, hν, hmem⟩
        have hlevν := T.children_lev hν; have h2 := T.lev_le ν
        have hih := (ih (T.L - T.lev ν) (by omega) rfl).mp hmem
        refine ⟨by omega, ?_⟩
        rw [← T.ancestorAt_trans (by omega : T.lev τ ≤ T.lev ν) lf.1, hih.2]
        rw [T.ancestorAt_of_lt_lev (by omega) ((T.mem_children_iff_parent τ ν).mp hν),
          T.ancestorAt_of_lev_le le_rfl]
      · rintro ⟨hle, hanc⟩
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [T.ancestorAt_of_lev_le heq.ge] at hanc; subst hanc; exact (hLeaf lf.2).elim
        · let ν := T.ancestorAt (T.lev τ + 1) lf.1
          have hlevν : T.lev ν = T.lev τ + 1 := by rw [T.lev_ancestorAt_eq_min]; omega
          obtain ⟨ρ, hp, hmemρ, _⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev ν)
          have hτ : τ = ρ := by
            have h1 := T.ancestorAt_trans (by omega : T.lev τ ≤ T.lev τ + 1) lf.1
            rw [hanc, T.ancestorAt_of_lt_lev (by omega : T.lev τ < T.lev ν) hp,
              T.ancestorAt_of_lev_le (by have := T.children_lev hmemρ; omega)] at h1
            exact h1.symm
          subst hτ
          refine ⟨ν, hmemρ, (ih (T.L - T.lev ν) (by have := T.lev_le ν; omega) rfl).mpr ?_⟩
          rw [hlevν]; exact ⟨by omega, rfl⟩

/-- Finset of boxes strictly at depth `ℓ`. -/
def levelBoxes (ℓ : ℕ) : Finset Box := Finset.univ.filter fun τ ↦ T.lev τ = ℓ
@[simp, grind =] theorem mem_levelBoxes_iff {ℓ : ℕ} {τ : Box} :
    τ ∈ T.levelBoxes ℓ ↔ T.lev τ = ℓ := by simp [levelBoxes]

/-- Adaptive box partition at level `ℓ`: depth-`ℓ` boxes together with coarser leaves. -/
def partitionBoxes (ℓ : ℕ) : Finset Box :=
  Finset.univ.filter fun τ ↦ T.lev τ = ℓ ∨ (T.IsLeaf τ ∧ T.lev τ < ℓ)
@[simp, grind =] theorem mem_partitionBoxes_iff {ℓ : ℕ} {τ : Box} :
    τ ∈ T.partitionBoxes ℓ ↔ T.lev τ = ℓ ∨ (T.IsLeaf τ ∧ T.lev τ < ℓ) := by simp [partitionBoxes]

theorem levelBoxes_subset_partitionBoxes (ℓ : ℕ) : T.levelBoxes ℓ ⊆ T.partitionBoxes ℓ :=
  fun _ hτ ↦ T.mem_partitionBoxes_iff.mpr (Or.inl (T.mem_levelBoxes_iff.mp hτ))

theorem mem_sdiff_levelBoxes_iff {ℓ : ℕ} {τ : Box} :
    τ ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ ↔ T.IsLeaf τ ∧ T.lev τ < ℓ := by
  simp only [Finset.mem_sdiff, mem_partitionBoxes_iff, mem_levelBoxes_iff]
  refine ⟨?_, fun ⟨hL, hlt⟩ ↦ ⟨Or.inr ⟨hL, hlt⟩, hlt.ne⟩⟩
  rintro ⟨h1 | h2, hne⟩
  · exact (hne h1).elim
  · exact h2

@[simp] theorem partitionBoxes_zero : T.partitionBoxes 0 = T.levelBoxes 0 := by ext τ; simp

theorem partitionBoxes_L : T.partitionBoxes T.L = T.leaves := by
  ext τ; simp only [mem_partitionBoxes_iff, mem_leaves_iff]
  refine ⟨?_, fun hLeaf ↦ ?_⟩
  · rintro (hL | ⟨hLeaf, _⟩)
    · exact T.isLeaf_of_lev_eq_L hL
    · exact hLeaf
  · rcases eq_or_lt_of_le (T.lev_le τ) with hL | hlt
    · exact Or.inl hL
    · exact Or.inr ⟨hLeaf, hlt⟩

theorem ancestorAt_leaf_mem_partitionBoxes (ℓ : ℕ) (lf : T.Leaf) :
    T.ancestorAt ℓ lf.1 ∈ T.partitionBoxes ℓ := by
  rw [mem_partitionBoxes_iff]
  by_cases hlt : T.lev lf.1 < ℓ
  · rw [T.ancestorAt_of_lev_le hlt.le]; exact Or.inr ⟨lf.2, hlt⟩
  · left; rw [T.lev_ancestorAt_eq_min]; omega

theorem mem_descLeaves_ancestorAt_leaf (ℓ : ℕ) (lf : T.Leaf) :
    lf ∈ T.descLeaves (T.ancestorAt ℓ lf.1) := by
  rw [T.mem_descLeaves_iff_ancestorAt]
  have hmin := T.lev_ancestorAt_eq_min ℓ lf.1
  refine ⟨by omega, ?_⟩
  rw [hmin]
  by_cases hle : T.lev lf.1 ≤ ℓ
  · rw [Nat.min_eq_right hle, T.ancestorAt_of_lev_le le_rfl, T.ancestorAt_of_lev_le hle]
  · rw [Nat.min_eq_left (by omega)]

theorem eq_ancestorAt_of_mem_partitionBoxes {ℓ : ℕ} {τ : Box} {lf : T.Leaf}
    (hτ : τ ∈ T.partitionBoxes ℓ) (hlf : lf ∈ T.descLeaves τ) :
    τ = T.ancestorAt ℓ lf.1 := by
  rcases T.mem_partitionBoxes_iff.mp hτ with hlev | ⟨hLeaf, hlt⟩
  · rw [T.mem_descLeaves_iff_ancestorAt, hlev] at hlf; exact hlf.2.symm
  · have hmem : lf ∈ ({⟨τ, hLeaf⟩} : Finset T.Leaf) := T.descLeaves_of_isLeaf hLeaf ▸ hlf
    have heq : lf.1 = τ := congrArg Subtype.val (Finset.mem_singleton.mp hmem)
    rw [heq, T.ancestorAt_of_lev_le hlt.le]

theorem partitionBoxes_pairwiseDisjoint_descLeaves (ℓ : ℕ) :
    (T.partitionBoxes ℓ : Set Box).PairwiseDisjoint T.descLeaves := by
  intro τ₁ hτ₁ τ₂ hτ₂ hne
  change Disjoint (T.descLeaves τ₁) (T.descLeaves τ₂)
  rw [Finset.disjoint_left]
  intro lf h₁ h₂
  exact hne ((T.eq_ancestorAt_of_mem_partitionBoxes hτ₁ h₁).trans
    (T.eq_ancestorAt_of_mem_partitionBoxes hτ₂ h₂).symm)

theorem partitionBoxes_biUnion_descLeaves (ℓ : ℕ) :
    (T.partitionBoxes ℓ).biUnion T.descLeaves = Finset.univ := by
  ext lf; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact ⟨T.ancestorAt ℓ lf.1, T.ancestorAt_leaf_mem_partitionBoxes ℓ lf,
    T.mem_descLeaves_ancestorAt_leaf ℓ lf⟩

theorem partitionBoxes_refines {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {τ : Box} (hτ : τ ∈ T.partitionBoxes ℓ) :
    (T.IsLeaf τ ∧ τ ∈ T.partitionBoxes (ℓ - 1) ∧ τ ∉ T.levelBoxes ℓ) ∨
      (τ ∈ T.levelBoxes ℓ ∧ ∃! ρ, ρ ∈ T.levelBoxes (ℓ - 1) ∧ ¬ T.IsLeaf ρ ∧ τ ∈ T.children ρ) := by
  rcases T.mem_partitionBoxes_iff.mp hτ with hlev | ⟨hLeaf, hlt⟩
  · right
    refine ⟨T.mem_levelBoxes_iff.mpr hlev, ?_⟩
    obtain ⟨ρ, hp, hmem, hlevρ⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev τ)
    have hnotLeaf : ¬ T.IsLeaf ρ := Finset.nonempty_iff_ne_empty.mp ⟨τ, hmem⟩
    refine ⟨ρ, ⟨T.mem_levelBoxes_iff.mpr (by omega), hnotLeaf, hmem⟩, fun ρ' ⟨_, _, hmem'⟩ ↦ ?_⟩
    exact Option.some.inj (((T.mem_children_iff_parent ρ' τ).mp hmem').symm.trans hp)
  · left
    refine ⟨hLeaf, T.mem_partitionBoxes_iff.mpr ?_, by simp [hlt.ne]⟩
    rcases eq_or_lt_of_le (by omega : T.lev τ ≤ ℓ - 1) with heq | hlt'
    · exact Or.inl heq
    · exact Or.inr ⟨hLeaf, hlt'⟩

/-! #### Physical Coordinate Spaces and Equivalences -/

/-- Global physical index type across all leaves of `T`. -/
abbrev TotalPhysIdx (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) : Type _ :=
  Σ lf : T.Leaf, PhysIdx lf

/-- Physical index type restricted to descendant leaves of box `τ`. -/
abbrev BoxPhysIdx (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) (τ : Box) : Type _ :=
  Σ lf : T.descLeaves τ, PhysIdx lf.1

/-- Canonical inclusion of box `τ` physical indices into global physical indices. -/
def boxPhysIncl (T : AdaptiveTree Box) {PhysIdx : T.Leaf → Type*} (τ : Box)
    (p : T.BoxPhysIdx PhysIdx τ) : T.TotalPhysIdx PhysIdx := ⟨p.1.1, p.2⟩

theorem boxPhysIncl_injective {PhysIdx : T.Leaf → Type*} (τ : Box) :
    Function.Injective (T.boxPhysIncl (PhysIdx := PhysIdx) τ) := by
  rintro ⟨⟨lf₁, _⟩, i₁⟩ ⟨⟨lf₂, _⟩, i₂⟩ h; cases h; rfl

/-- Equivalence identifying `BoxPhysIdx lf.1` with `PhysIdx lf` for a leaf `lf`. -/
def leafBoxPhysEquiv (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) (lf : T.Leaf) :
    T.BoxPhysIdx PhysIdx lf.1 ≃ PhysIdx lf where
  toFun p :=
    Equiv.cast (congrArg PhysIdx
      (Finset.mem_singleton.mp ((T.descLeaves_of_isLeaf lf.2) ▸ p.1.2))) p.2
  invFun i := ⟨⟨lf, by rw [T.descLeaves_of_isLeaf lf.2]; exact Finset.mem_singleton_self _⟩, i⟩
  left_inv := by
    rintro ⟨⟨lf', hlf'⟩, i⟩
    have hmem : lf' = lf := Finset.mem_singleton.mp ((T.descLeaves_of_isLeaf lf.2) ▸ hlf')
    subst hmem; rfl
  right_inv _ := rfl

@[simp] theorem boxPhysIncl_leafBoxPhysEquiv_symm (PhysIdx : T.Leaf → Type*) (lf : T.Leaf)
    (i : PhysIdx lf) :
    T.boxPhysIncl lf.1 ((T.leafBoxPhysEquiv PhysIdx lf).symm i) = ⟨lf, i⟩ := by rfl

/-- Equivalence decomposing `BoxPhysIdx` of a nonleaf box over its children. -/
def nonleafBoxPhysEquiv (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) {τ : Box}
    (h : ¬ T.IsLeaf τ) :
    (Σ ν : T.children τ, T.BoxPhysIdx PhysIdx ν.1) ≃ T.BoxPhysIdx PhysIdx τ where
  toFun x :=
    ⟨⟨x.2.1.1, by
      rw [T.descLeaves_of_not_isLeaf h, Finset.mem_biUnion]
      exact ⟨x.1.1, x.1.2, x.2.1.2⟩⟩, x.2.2⟩
  invFun p :=
    let ν : Box := T.ancestorAt (T.lev τ + 1) p.1.1.1
    have hlf := T.mem_descLeaves_iff_ancestorAt.mp p.1.2
    have hlt : T.lev τ < T.lev p.1.1.1 := by
      rcases eq_or_lt_of_le hlf.1 with heq | hlt
      · exfalso
        have hanc := hlf.2; rw [T.ancestorAt_of_lev_le heq.ge] at hanc
        exact h (hanc ▸ p.1.1.2)
      · exact hlt
    have hνmem : ν ∈ T.children τ := by
      have hlevν : T.lev ν = T.lev τ + 1 := by rw [T.lev_ancestorAt_eq_min]; omega
      obtain ⟨ρ, hp, hmemρ, _⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev ν)
      have h1 := T.ancestorAt_trans (by omega : T.lev τ ≤ T.lev τ + 1) p.1.1.1
      rw [hlf.2, T.ancestorAt_of_lt_lev (by omega : T.lev τ < T.lev ν) hp,
        T.ancestorAt_of_lev_le (by have := T.children_lev hmemρ; omega)] at h1
      exact h1 ▸ hmemρ
    have hlfν : p.1.1 ∈ T.descLeaves ν := by
      rw [T.mem_descLeaves_iff_ancestorAt]
      have hlevν : T.lev ν = T.lev τ + 1 := by rw [T.lev_ancestorAt_eq_min]; omega
      rw [hlevν]; exact ⟨by omega, rfl⟩
    ⟨⟨ν, hνmem⟩, ⟨⟨p.1.1, hlfν⟩, p.2⟩⟩
  left_inv := by
    rintro ⟨⟨ν, hν⟩, ⟨⟨lf, hlf⟩, i⟩⟩
    have hνeq : T.ancestorAt (T.lev τ + 1) lf.1 = ν := by
      have h1 := (T.mem_descLeaves_iff_ancestorAt.mp hlf).2
      rw [T.children_lev hν] at h1; exact h1
    refine nested_sigma_ext (α := Box) (P := (· ∈ T.children τ)) (β := T.Leaf)
      (Q := fun b lf ↦ lf ∈ T.descLeaves b) (R := PhysIdx) hνeq rfl HEq.rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

@[simp] theorem boxPhysIncl_nonleafBoxPhysEquiv (PhysIdx : T.Leaf → Type*) {τ : Box}
    (h : ¬ T.IsLeaf τ) (x : Σ ν : T.children τ, T.BoxPhysIdx PhysIdx ν.1) :
    T.boxPhysIncl τ (T.nonleafBoxPhysEquiv PhysIdx h x) = T.boxPhysIncl x.1.1 x.2 := by rfl

/-- Equivalence partitioning `TotalPhysIdx` across boxes of `T.partitionBoxes ℓ`. -/
def levelPhysEquiv (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*) (ℓ : ℕ) :
    (Σ τ : T.partitionBoxes ℓ, T.BoxPhysIdx PhysIdx τ.1) ≃ T.TotalPhysIdx PhysIdx where
  toFun x := ⟨x.2.1.1, x.2.2⟩
  invFun p :=
    ⟨⟨T.ancestorAt ℓ p.1.1, T.ancestorAt_leaf_mem_partitionBoxes ℓ p.1⟩,
      ⟨⟨p.1, T.mem_descLeaves_ancestorAt_leaf ℓ p.1⟩, p.2⟩⟩
  left_inv := by
    rintro ⟨⟨τ, hτ⟩, ⟨⟨lf, hlf⟩, i⟩⟩
    have hτeq : T.ancestorAt ℓ lf.1 = τ := (T.eq_ancestorAt_of_mem_partitionBoxes hτ hlf).symm
    refine nested_sigma_ext (α := Box) (P := (· ∈ T.partitionBoxes ℓ)) (β := T.Leaf)
      (Q := fun b lf ↦ lf ∈ T.descLeaves b) (R := PhysIdx) hτeq rfl HEq.rfl
  right_inv := by rintro ⟨_, _⟩; rfl

@[simp] theorem levelPhysEquiv_apply (PhysIdx : T.Leaf → Type*) (ℓ : ℕ)
    (x : Σ τ : T.partitionBoxes ℓ, T.BoxPhysIdx PhysIdx τ.1) :
    T.levelPhysEquiv PhysIdx ℓ x = T.boxPhysIncl x.1.1 x.2 := by rfl

@[simp] theorem levelPhysEquiv_symm_boxPhysIncl (PhysIdx : T.Leaf → Type*) {ℓ : ℕ} {τ : Box}
    (hτ : τ ∈ T.partitionBoxes ℓ) (p : T.BoxPhysIdx PhysIdx τ) :
    (T.levelPhysEquiv PhysIdx ℓ).symm (T.boxPhysIncl τ p) = ⟨⟨τ, hτ⟩, p⟩ :=
  (T.levelPhysEquiv PhysIdx ℓ).injective <| by
    rw [(T.levelPhysEquiv PhysIdx ℓ).apply_symm_apply, levelPhysEquiv_apply]

@[simp] theorem levelPhysEquiv_symm_fst (PhysIdx : T.Leaf → Type*) (ℓ : ℕ)
    (p : T.TotalPhysIdx PhysIdx) :
    ((T.levelPhysEquiv PhysIdx ℓ).symm p).1.1 = T.ancestorAt ℓ p.1.1 := by rfl

end AdaptiveTree

/-- Levelwise reflexive, symmetric near-neighbor relation starting from `ℓ₀ ≤ T.L`. -/
structure LevelNear {Box : Type*} [Fintype Box] [DecidableEq Box] (T : AdaptiveTree Box) where
  /-- Coarsest transformed level `ℓ₀ ≤ T.L`. -/
  ℓ₀ : ℕ
  ℓ₀_le : ℓ₀ ≤ T.L
  /-- Level-`ℓ` near-neighbor set `N_ℓ(τ)` within `T.partitionBoxes ℓ`. -/
  near : ℕ → Box → Finset Box
  near_subset_partition : ∀ {ℓ τ}, ℓ₀ ≤ ℓ → ℓ ≤ T.L → τ ∈ T.partitionBoxes ℓ →
    near ℓ τ ⊆ T.partitionBoxes ℓ
  self_mem_near : ∀ {ℓ τ}, ℓ₀ ≤ ℓ → ℓ ≤ T.L → τ ∈ T.partitionBoxes ℓ → τ ∈ near ℓ τ
  near_symm : ∀ {ℓ τ σ}, ℓ₀ ≤ ℓ → ℓ ≤ T.L →
    τ ∈ T.partitionBoxes ℓ → σ ∈ T.partitionBoxes ℓ → (σ ∈ near ℓ τ ↔ τ ∈ near ℓ σ)

namespace LevelNear

variable {Box : Type*} [Fintype Box] [DecidableEq Box] {T : AdaptiveTree Box} (N : LevelNear T)

/-- Physical matrix index pairs belonging to level-`ℓ` near-neighbor boxes. -/
def physNearMask (PhysIdx : T.Leaf → Type*) [∀ lf, Fintype (PhysIdx lf)] (ℓ : ℕ) :
    Finset (T.TotalPhysIdx PhysIdx × T.TotalPhysIdx PhysIdx) :=
  Finset.univ.filter fun pq ↦ T.ancestorAt ℓ pq.2.1.1 ∈ N.near ℓ (T.ancestorAt ℓ pq.1.1.1)

@[simp, grind =] theorem mem_physNearMask_iff {PhysIdx : T.Leaf → Type*}
    [∀ lf, Fintype (PhysIdx lf)]
    {ℓ : ℕ} {p q : T.TotalPhysIdx PhysIdx} :
    (p, q) ∈ N.physNearMask PhysIdx ℓ ↔
      T.ancestorAt ℓ q.1.1 ∈ N.near ℓ (T.ancestorAt ℓ p.1.1) := by simp [physNearMask]

theorem mem_physNearMask_boxPhysIncl_iff {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)]
    {ℓ : ℕ} {τ σ : Box}
    (hτ : τ ∈ T.partitionBoxes ℓ) (hσ : σ ∈ T.partitionBoxes ℓ)
    (p : T.BoxPhysIdx PhysIdx τ) (q : T.BoxPhysIdx PhysIdx σ) :
    (T.boxPhysIncl τ p, T.boxPhysIncl σ q) ∈ N.physNearMask PhysIdx ℓ ↔ σ ∈ N.near ℓ τ := by
  rw [mem_physNearMask_iff]
  have h1 := T.eq_ancestorAt_of_mem_partitionBoxes hτ p.1.2
  have h2 := T.eq_ancestorAt_of_mem_partitionBoxes hσ q.1.2
  simp [AdaptiveTree.boxPhysIncl, ← h1, ← h2]

/-- Nestedness of near-neighbor relations: ancestors of near boxes remain near. -/
def IsNestedNear : Prop :=
  ∀ {ℓ τ σ}, N.ℓ₀ < ℓ → ℓ ≤ T.L → τ ∈ T.partitionBoxes ℓ → σ ∈ N.near ℓ τ →
    T.ancestorAt (ℓ - 1) σ ∈ N.near (ℓ - 1) (T.ancestorAt (ℓ - 1) τ)

theorem physNearMask_subset_of_isNestedNear {PhysIdx : T.Leaf → Type*}
    [∀ lf, Fintype (PhysIdx lf)]
    (hNest : N.IsNestedNear) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ < ℓ) (hℓ : ℓ ≤ T.L) :
    N.physNearMask PhysIdx ℓ ⊆ N.physNearMask PhysIdx (ℓ - 1) := by
  rintro ⟨p, q⟩ hpq
  rw [mem_physNearMask_iff] at hpq ⊢
  have hstep := hNest hℓ₀ hℓ (T.ancestorAt_leaf_mem_partitionBoxes ℓ p.1) hpq
  rwa [T.ancestorAt_trans (by omega) p.1.1, T.ancestorAt_trans (by omega) q.1.1] at hstep

end LevelNear

/-! ### Box Subblock Extraction and Block-Diagonal Contractions -/

section SubblockHelpers

variable {Box : Type*} [Fintype Box] [DecidableEq Box]

/-- Submatrix of physical matrix `A` on row box `τ` and column box `σ`. -/
def boxSubblock {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*} {𝕜 : Type*}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (τ σ : Box) :
    Matrix (T.BoxPhysIdx PhysIdx τ) (T.BoxPhysIdx PhysIdx σ) 𝕜 :=
  A.submatrix (T.boxPhysIncl τ) (T.boxPhysIncl σ)

theorem boxSubblock_def {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*} {𝕜 : Type*}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (τ σ : Box) :
    boxSubblock A τ σ = A.submatrix (T.boxPhysIncl τ) (T.boxPhysIncl σ) := by rfl

@[simp, grind =]
theorem boxSubblock_apply {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*} {𝕜 : Type*}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (τ σ : Box)
    (p : T.BoxPhysIdx PhysIdx τ) (q : T.BoxPhysIdx PhysIdx σ) :
    boxSubblock A τ σ p q = A (T.boxPhysIncl τ p) (T.boxPhysIncl σ q) := by rfl

@[simp]
theorem boxSubblock_add {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*} {𝕜 : Type*} [Add 𝕜]
    (A B : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (τ σ : Box) :
    boxSubblock (A + B) τ σ = boxSubblock A τ σ + boxSubblock B τ σ := by rfl

@[simp]
theorem boxSubblock_sub {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*} {𝕜 : Type*} [Sub 𝕜]
    (A B : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (τ σ : Box) :
    boxSubblock (A - B) τ σ = boxSubblock A τ σ - boxSubblock B τ σ := by rfl

@[simp]
theorem boxSubblock_conjTranspose {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
    {𝕜 : Type*} [Star 𝕜]
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) (τ σ : Box) :
    (boxSubblock A τ σ)ᴴ = boxSubblock Aᴴ σ τ := by rfl

theorem boxSubblock_level_blockDiagonal' {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
    {𝕜 : Type*} [RCLike 𝕜] {ℓ : ℕ}
    {Col₁ Col₂ : T.partitionBoxes ℓ → Type*} [∀ b, Fintype (Col₁ b)] [∀ b, Fintype (Col₂ b)]
    (F : ∀ b : T.partitionBoxes ℓ, Matrix (T.BoxPhysIdx PhysIdx b.1) (Col₁ b) 𝕜)
    (G : ∀ b : T.partitionBoxes ℓ, Matrix (T.BoxPhysIdx PhysIdx b.1) (Col₂ b) 𝕜)
    (C : Matrix (Σ b, Col₁ b) (Σ b, Col₂ b) 𝕜)
    {τ σ : Box} (hτ : τ ∈ T.partitionBoxes ℓ) (hσ : σ ∈ T.partitionBoxes ℓ) :
    boxSubblock
      ((Matrix.blockDiagonal' F).submatrix (T.levelPhysEquiv PhysIdx ℓ).symm id * C *
        ((Matrix.blockDiagonal' G).submatrix (T.levelPhysEquiv PhysIdx ℓ).symm id)ᴴ) τ σ =
      F ⟨τ, hτ⟩ * C.submatrix (fun i ↦ ⟨⟨τ, hτ⟩, i⟩) (fun j ↦ ⟨⟨σ, hσ⟩, j⟩) *
        (G ⟨σ, hσ⟩)ᴴ := by
  classical
  ext p q
  simp only [boxSubblock, Matrix.submatrix_apply, Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.conjTranspose_apply, id_eq, T.levelPhysEquiv_symm_boxPhysIncl PhysIdx hτ p,
    T.levelPhysEquiv_symm_boxPhysIncl PhysIdx hσ q]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single ⟨τ, hτ⟩]
  · simp only [Matrix.blockDiagonal'_apply_eq]
    have hinner : ∀ i : Col₁ ⟨τ, hτ⟩,
        (∑ x : Σ b : T.partitionBoxes ℓ, Col₂ b,
          C ⟨⟨τ, hτ⟩, i⟩ x * star (Matrix.blockDiagonal' G ⟨⟨σ, hσ⟩, q⟩ x)) =
        ∑ j : Col₂ ⟨σ, hσ⟩, C ⟨⟨τ, hτ⟩, i⟩ ⟨⟨σ, hσ⟩, j⟩ * star (G ⟨σ, hσ⟩ q j) := fun i ↦ by
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single ⟨σ, hσ⟩]
      · simp only [Matrix.blockDiagonal'_apply_eq]
      · intro b _ hb; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hb.symm, star_zero, mul_zero]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ ?_]
    · exact Finset.sum_comm (f := fun i j ↦
        F ⟨τ, hτ⟩ p i * (C ⟨⟨τ, hτ⟩, i⟩ ⟨⟨σ, hσ⟩, j⟩ * star (G ⟨σ, hσ⟩ q j))) |>.trans
        (Finset.sum_congr rfl fun j _ ↦ by simp only [Finset.sum_mul, mul_assoc])
    · rw [← Finset.mul_sum, hinner i, Finset.mul_sum]
  · intro c _ hc; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc.symm, zero_mul]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

theorem levelInner_blockDiagonal'_submatrix {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*}
    [∀ lf, Fintype (PhysIdx lf)] {𝕜 : Type*} [RCLike 𝕜] {ℓ : ℕ}
    {Col₁ Col₂ : T.partitionBoxes ℓ → Type*}
    (F : ∀ b : T.partitionBoxes ℓ, Matrix (T.BoxPhysIdx PhysIdx b.1) (Col₁ b) 𝕜)
    (G : ∀ b : T.partitionBoxes ℓ, Matrix (T.BoxPhysIdx PhysIdx b.1) (Col₂ b) 𝕜)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (b₁ b₂ : T.partitionBoxes ℓ) :
    (((Matrix.blockDiagonal' F).submatrix (T.levelPhysEquiv PhysIdx ℓ).symm id)ᴴ * A *
      (Matrix.blockDiagonal' G).submatrix (T.levelPhysEquiv PhysIdx ℓ).symm id).submatrix
        (fun i ↦ ⟨b₁, i⟩) (fun j ↦ ⟨b₂, j⟩) =
      (F b₁)ᴴ * boxSubblock A b₁.1 b₂.1 * G b₂ := by
  classical
  ext i j
  simp only [boxSubblock, Matrix.submatrix_apply, Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.conjTranspose_apply, id_eq]
  rw [← (T.levelPhysEquiv PhysIdx ℓ).sum_comp, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Finset.sum_eq_single b₁]
  · simp only [AdaptiveTree.levelPhysEquiv_apply]
    have hinner : ∀ p : T.BoxPhysIdx PhysIdx b₁.1,
        (∑ y : T.TotalPhysIdx PhysIdx,
          A (T.boxPhysIncl b₁.1 p) y *
            Matrix.blockDiagonal' G ((T.levelPhysEquiv PhysIdx ℓ).symm y) ⟨b₂, j⟩) =
        ∑ q : T.BoxPhysIdx PhysIdx b₂.1,
          A (T.boxPhysIncl b₁.1 p) (T.boxPhysIncl b₂.1 q) * G b₂ q j := fun p ↦ by
      rw [← (T.levelPhysEquiv PhysIdx ℓ).sum_comp, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        Finset.sum_eq_single b₂]
      · simp only [Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]; rfl
      · intro c _ hc; refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hc, mul_zero]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun p _ ↦ ?_]
    · exact (Finset.sum_comm (f := fun p q ↦
        star (F b₁ p i) * (A (T.boxPhysIncl b₁.1 p) (T.boxPhysIncl b₂.1 q) * G b₂ q j))).trans
        (Finset.sum_congr rfl fun q _ ↦ by simp only [Finset.sum_mul, mul_assoc])
    · rw [T.levelPhysEquiv_symm_boxPhysIncl PhysIdx b₁.2 p, Matrix.blockDiagonal'_apply_eq,
        hinner p, Finset.mul_sum]
  · intro c _ hc; refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hc, star_zero, zero_mul]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

end SubblockHelpers

end Papers.arxiv_2610_04574
