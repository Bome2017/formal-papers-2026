module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.TensorRank
public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount

import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rectangular 3-Tensors, Matrix Slice Spaces, and Rank-2 Classification

This module formalizes the rectangular $3$-tensor infrastructure, matrix row/column subspace
helpers, rank-$2$ slice-space characterization, and Step 1 of Appendix C
(`\label{proof:CountingNbTrank2}`, lines 1958–1967) of Eimear Byrne, Alain Couvreur, and Lucien
François, *"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`), serving as the base for
`Papers.arxiv-2604.16105.TensorCounting`:

1. **Rectangular 3-Tensors and `PiTensorProduct.tensorRank` Bridge**:
   - Rectangular $3$-tensors `Tensor3Rect k m n F`, elementary tensors `elementaryRectTensor`,
     tensor-rank `rectTensorRank`, linear equivalence `tensor3RectToPiTensorEquiv` onto
     $\bigotimes_{j \in \mathrm{Fin}\,3} F^{d_j}$, exact agreement with
     `PiTensorProduct.tensorRank` (`rectTensorRank_eq_piTensorProduct_tensorRank`), and
     specialization to `Tensor3 n F` (`rectTensorRank_eq_tensorRank3`,
     `rectSliceSpace_eq_sliceSpace1`).

2. **Outer-Product Matrices, Row/Column Spaces, and Rank-2 Slice-Space Classification**:
   - Matrix row and column spaces `matRowSpace`, `matColSpace`, subspace row and column spans
     `subspaceRowSpace`, `subspaceColSpace`, and rectangular matrix blocks `lineMatrixSubspace`.
   - Characterization `rectTensorRank_eq_two_iff` of tensor-rank $2$ via `rectSliceSpace`,
     splitting into $1$-dimensional spaces spanned by a rank-$2$ matrix and $2$-dimensional spaces
     spanned by two rank-$1$ matrices.

3. **Step 1 Slice-Space Fiber Enumeration**:
   - Exact cardinality `natCard_rectSliceSpace_eq` of rectangular tensors with a given
     $t$-dimensional slice space via `Matrix.natCard_fin_rank_eq`.

## Main declarations

- `Papers.arxiv_2604_16105.Tensor3Rect`,
  `Papers.arxiv_2604_16105.elementaryRectTensor`,
  `Papers.arxiv_2604_16105.HasRectTensorRankLe`,
  `Papers.arxiv_2604_16105.rectTensorRank`,
  `Papers.arxiv_2604_16105.tensor3RectToPiTensorEquiv`,
  `Papers.arxiv_2604_16105.rectTensorRank_eq_piTensorProduct_tensorRank`,
  `Papers.arxiv_2604_16105.rectSliceSpace`
- `Papers.arxiv_2604_16105.outerRectMatrix`,
  `Papers.arxiv_2604_16105.matRowSpace`,
  `Papers.arxiv_2604_16105.matColSpace`,
  `Papers.arxiv_2604_16105.subspaceRowSpace`,
  `Papers.arxiv_2604_16105.subspaceColSpace`,
  `Papers.arxiv_2604_16105.lineMatrixSubspace`
- `Papers.arxiv_2604_16105.rectTensorRank_eq_two_iff`,
  `Papers.arxiv_2604_16105.natCard_rectSliceSpace_eq`

## Source correspondence

- Appendix C (`\label{proof:CountingNbTrank2}`, lines 1958–1967): rectangular tensor notation,
  rank-$2$ characterization via the first slice space, and Step 1 fiber count via
  $\mathrm{rankCount}(q, k, t, t)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_16105

open scoped Matrix BigOperators TensorProduct

section RectTensorBridge

variable {F : Type*} [Field F]

/-- Coordinate rectangular $3$-tensor of shape $k \times m \times n$ over $F$. -/
abbrev Tensor3Rect (k m n : ℕ) (F : Type*) := Fin k → Fin m → Fin n → F

/-- Elementary rectangular $3$-tensor $a \otimes b \otimes c \in F^k \otimes F^m \otimes F^n$
with $(a \otimes b \otimes c)_{t, i, j} = a_t b_i c_j$. -/
def elementaryRectTensor {k m n : ℕ} (a : Fin k → F) (b : Fin m → F) (c : Fin n → F) :
    Tensor3Rect k m n F :=
  fun t i j ↦ a t * b i * c j

@[simp, grind =] lemma elementaryRectTensor_apply {k m n : ℕ} (a : Fin k → F) (b : Fin m → F)
    (c : Fin n → F) (t : Fin k) (i : Fin m) (j : Fin n) :
    elementaryRectTensor a b c t i j = a t * b i * c j := by
  rfl

/-- Predicate that a rectangular $3$-tensor $\Gamma$ is a sum of $R$ elementary rectangular
$3$-tensors. -/
def HasRectTensorRankLe {k m n : ℕ} (Γ : Tensor3Rect k m n F) (R : ℕ) : Prop :=
  ∃ (a : Fin R → Fin k → F) (b : Fin R → Fin m → F) (c : Fin R → Fin n → F),
    Γ = ∑ r : Fin R, elementaryRectTensor (a r) (b r) (c r)

lemma hasRectTensorRankLe_iff {k m n : ℕ} (Γ : Tensor3Rect k m n F) (R : ℕ) :
    HasRectTensorRankLe Γ R ↔
      ∃ (a : Fin R → Fin k → F) (b : Fin R → Fin m → F) (c : Fin R → Fin n → F),
        Γ = ∑ r : Fin R, elementaryRectTensor (a r) (b r) (c r) := by
  rfl

/-- The tensor-rank $\mathrm{trank}(\Gamma)$ of a rectangular $3$-tensor $\Gamma$. -/
noncomputable def rectTensorRank {k m n : ℕ} (Γ : Tensor3Rect k m n F) : ℕ :=
  sInf {R : ℕ | HasRectTensorRankLe Γ R}

theorem rectTensorRank_def {k m n : ℕ} (Γ : Tensor3Rect k m n F) :
    rectTensorRank Γ = sInf {R : ℕ | HasRectTensorRankLe Γ R} := by
  rfl

private def rectTriple {k m n : ℕ} (a : Fin k → F) (b : Fin m → F) (c : Fin n → F) :
    ∀ j : Fin 3, Fin (![k, m, n] j) → F
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

variable (F) in
private def finThreeRectPiEquiv (k m n : ℕ) :
    ((∀ j : Fin 3, Fin (![k, m, n] j)) → F) ≃ₗ[F] Tensor3Rect k m n F where
  toFun g t i j := g fun l ↦ match l with
    | ⟨0, _⟩ => t
    | ⟨1, _⟩ => i
    | ⟨2, _⟩ => j
  invFun Γ p := Γ (p 0) (p 1) (p 2)
  left_inv g := funext fun p ↦ congr_arg g (funext fun l ↦ by fin_cases l <;> rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (F) in
/-- Canonical $F$-linear isomorphism $F^k \otimes F^m \otimes F^n \simeqₗ[F]
\bigotimes_{j : \mathrm{Fin}\,3} F^{d_j}$ via `PiTensorProduct.piFunEquiv`. -/
noncomputable def tensor3RectToPiTensorEquiv (k m n : ℕ) :
    Tensor3Rect k m n F ≃ₗ[F] (⨂[F] j : Fin 3, (Fin (![k, m, n] j) → F)) :=
  ((PiTensorProduct.piFunEquiv (R := F) (fun j : Fin 3 ↦ Fin (![k, m, n] j))).trans
    (finThreeRectPiEquiv F k m n)).symm

@[simp, grind =] lemma tensor3RectToPiTensorEquiv_symm_tprod {k m n : ℕ}
    (v : ∀ j : Fin 3, Fin (![k, m, n] j) → F) :
    (tensor3RectToPiTensorEquiv F k m n).symm (⨂ₜ[F] j, v j) =
      elementaryRectTensor (v 0) (v 1) (v 2) := by
  ext t i j
  change (PiTensorProduct.piFunEquiv (R := F) (fun l : Fin 3 ↦ Fin (![k, m, n] l))
    (⨂ₜ[F] l, v l)) (fun l ↦ match l with | ⟨0, _⟩ => t | ⟨1, _⟩ => i | ⟨2, _⟩ => j) = _
  rw [PiTensorProduct.piFunEquiv_tprod_apply, Fin.prod_univ_three]
  rfl

/-- Exact equivalence between `HasRectTensorRankLe Γ R` and `PiTensorProduct.HasTensorRankAtMost`
on `tensor3RectToPiTensorEquiv F k m n Γ`. -/
theorem hasRectTensorRankLe_iff_hasTensorRankAtMost {k m n : ℕ}
    (Γ : Tensor3Rect k m n F) (R : ℕ) :
    HasRectTensorRankLe Γ R ↔
      PiTensorProduct.HasTensorRankAtMost F (fun j : Fin 3 ↦ Fin (![k, m, n] j) → F) R
        (tensor3RectToPiTensorEquiv F k m n Γ) := by
  rw [PiTensorProduct.hasTensorRankAtMost_iff, hasRectTensorRankLe_iff]
  constructor
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨fun r ↦ rectTriple (a r) (b r) (c r), ?_⟩
    apply (tensor3RectToPiTensorEquiv F k m n).symm.injective
    rw [LinearEquiv.symm_apply_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tensor3RectToPiTensorEquiv_symm_tprod]
    rfl
  · rintro ⟨f, hf⟩
    refine ⟨fun r ↦ f r 0, fun r ↦ f r 1, fun r ↦ f r 2, ?_⟩
    have h := congr_arg (tensor3RectToPiTensorEquiv F k m n).symm hf
    rw [LinearEquiv.symm_apply_apply, map_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ ↦ tensor3RectToPiTensorEquiv_symm_tprod (f r)

/-- Exact equality between `rectTensorRank Γ` and `PiTensorProduct.tensorRank` of
`tensor3RectToPiTensorEquiv F k m n Γ`. -/
theorem rectTensorRank_eq_piTensorProduct_tensorRank {k m n : ℕ} (Γ : Tensor3Rect k m n F) :
    rectTensorRank Γ =
      PiTensorProduct.tensorRank F (fun j : Fin 3 ↦ Fin (![k, m, n] j) → F)
        (tensor3RectToPiTensorEquiv F k m n Γ) := by
  rw [rectTensorRank_def, PiTensorProduct.tensorRank_def]
  congr 1; ext R
  exact hasRectTensorRankLe_iff_hasTensorRankAtMost Γ R

lemma rectTensorRank_le_iff {k m n : ℕ} (Γ : Tensor3Rect k m n F) (R : ℕ) :
    rectTensorRank Γ ≤ R ↔ HasRectTensorRankLe Γ R := by
  rw [rectTensorRank_eq_piTensorProduct_tensorRank, PiTensorProduct.tensorRank_le_iff,
    hasRectTensorRankLe_iff_hasTensorRankAtMost]

lemma hasRectTensorRankLe_rectTensorRank {k m n : ℕ} (Γ : Tensor3Rect k m n F) :
    HasRectTensorRankLe Γ (rectTensorRank Γ) :=
  (rectTensorRank_le_iff Γ (rectTensorRank Γ)).mp le_rfl

lemma rectTensorRank_le_of_hasRectTensorRankLe {k m n : ℕ} {Γ : Tensor3Rect k m n F} {R : ℕ}
    (h : HasRectTensorRankLe Γ R) : rectTensorRank Γ ≤ R :=
  (rectTensorRank_le_iff Γ R).mpr h

@[simp, grind =] lemma rectTensorRank_zero {k m n : ℕ} :
    rectTensorRank (0 : Tensor3Rect k m n F) = 0 := by
  rw [rectTensorRank_eq_piTensorProduct_tensorRank, map_zero]
  exact PiTensorProduct.tensorRank_eq_zero_iff.mpr rfl

@[simp, grind =] lemma rectTensorRank_eq_zero_iff {k m n : ℕ}
    (Γ : Tensor3Rect k m n F) :
    rectTensorRank Γ = 0 ↔ Γ = 0 := by
  rw [rectTensorRank_eq_piTensorProduct_tensorRank, PiTensorProduct.tensorRank_eq_zero_iff]
  exact (tensor3RectToPiTensorEquiv F k m n).map_eq_zero_iff

/-- Characterization of rectangular $3$-tensors of tensor-rank $1$ via nonzero pure factors. -/
theorem rectTensorRank_eq_one_iff {k m n : ℕ} (Γ : Tensor3Rect k m n F) :
    rectTensorRank Γ = 1 ↔
      ∃ (a : Fin k → F) (b : Fin m → F) (c : Fin n → F),
        a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ Γ = elementaryRectTensor a b c := by
  rw [rectTensorRank_eq_piTensorProduct_tensorRank, PiTensorProduct.tensorRank_eq_one_iff,
    PiTensorProduct.mem_puncturedSegreCone_iff]
  constructor
  · rintro ⟨h, hh, hEq⟩
    rw [PiTensorProduct.mem_nonzeroFactors_iff] at hh
    refine ⟨h 0, h 1, h 2, hh 0, hh 1, hh 2, ?_⟩
    have h' := congr_arg (tensor3RectToPiTensorEquiv F k m n).symm hEq
    rw [LinearEquiv.symm_apply_apply, tensor3RectToPiTensorEquiv_symm_tprod] at h'
    exact h'.symm
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    refine ⟨rectTriple a b c, PiTensorProduct.mem_nonzeroFactors_iff.mpr fun j ↦ ?_, ?_⟩
    · fin_cases j <;> assumption
    · apply (tensor3RectToPiTensorEquiv F k m n).symm.injective
      rw [LinearEquiv.symm_apply_apply, tensor3RectToPiTensorEquiv_symm_tprod]
      rfl

/-- Agreement between `rectTensorRank` on `Tensor3Rect n n n F` and `tensorRank3` on
`Tensor3 n F`. -/
theorem rectTensorRank_eq_tensorRank3 {n : ℕ} (Γ : Tensor3 n F) :
    rectTensorRank Γ = tensorRank3 Γ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, b, c, h⟩ := hasTensorRankLe_tensorRank3 Γ
    refine rectTensorRank_le_of_hasRectTensorRankLe ⟨a, b, c, ?_⟩
    conv_lhs => rw [h]
    exact Finset.sum_congr rfl fun r _ ↦ by
      ext i₁ i₂ i₃; simp [elementaryRectTensor_apply, elementaryTensor3_apply]
  · obtain ⟨a, b, c, h⟩ := hasRectTensorRankLe_rectTensorRank Γ
    refine tensorRank3_le_of_hasTensorRankLe ⟨a, b, c, ?_⟩
    conv_lhs => rw [h]
    exact Finset.sum_congr rfl fun r _ ↦ by
      ext i₁ i₂ i₃; simp [elementaryRectTensor_apply, elementaryTensor3_apply]

/-- The $m \times n$ slice space $\mathrm{ss}(\Gamma) \le F^{m \times n}$ spanned by the $k$
slices $(\Gamma[t, :, :])_{t \in \mathrm{Fin}\,k}$ of a rectangular $3$-tensor $\Gamma$. -/
def rectSliceSpace {k m n : ℕ} (Γ : Tensor3Rect k m n F) :
    Submodule F (Matrix (Fin m) (Fin n) F) :=
  Submodule.span F (Set.range fun t : Fin k ↦ Matrix.of fun i j ↦ Γ t i j)

theorem rectSliceSpace_def {k m n : ℕ} (Γ : Tensor3Rect k m n F) :
    rectSliceSpace Γ =
      Submodule.span F (Set.range fun t : Fin k ↦ Matrix.of fun i j ↦ Γ t i j) := by
  rfl

/-- When $k = m = n$, `rectSliceSpace` coincides with `sliceSpace1`. -/
theorem rectSliceSpace_eq_sliceSpace1 {n : ℕ} (Γ : Tensor3 n F) :
    rectSliceSpace Γ = sliceSpace1 Γ := by
  rw [rectSliceSpace_def, sliceSpace1_def]
  refine congr_arg (Submodule.span F) (congr_arg Set.range ?_)
  ext t i j; simp [slice1_apply]

end RectTensorBridge

/-! ### Outer-Product Matrices, Row/Column Spaces, and Rank-One Subspaces -/

section MatrixRankHelpers

variable {F : Type*} [Field F]

/-- Rectangular outer-product matrix $b^\top c \in F^{m \times n}$ with entries $b_i c_j$. -/
def outerRectMatrix {m n : ℕ} (b : Fin m → F) (c : Fin n → F) :
    Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j ↦ b i * c j

@[simp, grind =] lemma outerRectMatrix_apply {m n : ℕ} (b : Fin m → F) (c : Fin n → F)
    (i : Fin m) (j : Fin n) :
    outerRectMatrix b c i j = b i * c j := by
  rfl

private lemma outerRectMatrix_eq_mul {m n : ℕ} (b : Fin m → F) (c : Fin n → F) :
    outerRectMatrix b c =
      Matrix.of (fun i (_ : Fin 1) ↦ b i) * Matrix.of (fun (_ : Fin 1) j ↦ c j) := by
  ext i j; simp [Matrix.mul_apply]

private lemma outerRectMatrix_eq_zero_iff {m n : ℕ} (b : Fin m → F) (c : Fin n → F) :
    outerRectMatrix b c = 0 ↔ b = 0 ∨ c = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · exact Or.inl hb
    · right
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      ext j
      have hij : b i * c j = 0 := congr_fun (congr_fun h i) j
      exact (mul_eq_zero.mp hij).resolve_left hi
  · rintro (rfl | rfl) <;> ext i j <;> simp

private lemma rank_outerRectMatrix_le_one {m n : ℕ} (b : Fin m → F) (c : Fin n → F) :
    (outerRectMatrix b c).rank ≤ 1 :=
  (Matrix.rank_le_iff_exists_eq_mul (outerRectMatrix b c) 1).mpr
    ⟨_, _, outerRectMatrix_eq_mul b c⟩

private lemma rank_le_one_iff_exists_outerRectMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank ≤ 1 ↔ ∃ b c, A = outerRectMatrix b c := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  constructor
  · rintro ⟨L, R, hA⟩
    refine ⟨fun i ↦ L i 0, fun j ↦ R 0 j, ?_⟩
    ext i j; simp [hA, Matrix.mul_apply]
  · rintro ⟨b, c, rfl⟩
    exact ⟨_, _, outerRectMatrix_eq_mul b c⟩

private lemma rank_eq_two_exists_sum_outerRectMatrix {m n : ℕ} {B : Matrix (Fin m) (Fin n) F}
    (hB : B.rank = 2) :
    ∃ (b₁ b₂ : Fin m → F) (c₁ c₂ : Fin n → F),
      B = outerRectMatrix b₁ c₁ + outerRectMatrix b₂ c₂ := by
  obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_fin_rank B
  let e : Fin B.rank ≃ Fin 2 := finCongr hB
  refine ⟨fun i ↦ L i (e.symm 0), fun i ↦ L i (e.symm 1),
    fun j ↦ R (e.symm 0) j, fun j ↦ R (e.symm 1) j, ?_⟩
  ext i j
  have hentry := congr_fun (congr_fun hLR i) j
  rw [Matrix.mul_apply, ← e.symm.sum_comp (fun t ↦ L i t * R t j), Fin.sum_univ_two] at hentry
  simpa [outerRectMatrix_apply] using hentry

/-- The row space $\mathrm{Span}_F\{A[i, :] \mid i \in \mathrm{Fin}\,m\} \le F^n$ of a matrix
$A \in F^{m \times n}$. -/
def matRowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range A.row)

theorem matRowSpace_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    matRowSpace A = Submodule.span F (Set.range A.row) := by
  rfl

/-- The column space $\mathrm{Span}_F\{A[:, j] \mid j \in \mathrm{Fin}\,n\} \le F^m$ of a
matrix $A \in F^{m \times n}$. -/
def matColSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Submodule F (Fin m → F) :=
  Submodule.span F (Set.range A.col)

theorem matColSpace_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    matColSpace A = Submodule.span F (Set.range A.col) := by
  rfl

/-- The row space of a subspace $V \le F^{m \times n}$, defined as $\sum_{A \in V}
\mathrm{rowSpace}(A) \le F^n$. -/
def subspaceRowSpace {m n : ℕ} (V : Submodule F (Matrix (Fin m) (Fin n) F)) :
    Submodule F (Fin n → F) :=
  ⨆ A ∈ V, matRowSpace A

theorem subspaceRowSpace_def {m n : ℕ} (V : Submodule F (Matrix (Fin m) (Fin n) F)) :
    subspaceRowSpace V = ⨆ A ∈ V, matRowSpace A := by
  rfl

/-- The column space of a subspace $V \le F^{m \times n}$, defined as $\sum_{A \in V}
\mathrm{colSpace}(A) \le F^m$. -/
def subspaceColSpace {m n : ℕ} (V : Submodule F (Matrix (Fin m) (Fin n) F)) :
    Submodule F (Fin m → F) :=
  ⨆ A ∈ V, matColSpace A

theorem subspaceColSpace_def {m n : ℕ} (V : Submodule F (Matrix (Fin m) (Fin n) F)) :
    subspaceColSpace V = ⨆ A ∈ V, matColSpace A := by
  rfl

lemma finrank_matColSpace_eq_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (matColSpace A) = A.rank := by
  rw [matColSpace_def, ← Matrix.rank_eq_finrank_span_cols]

lemma finrank_matRowSpace_eq_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (matRowSpace A) = A.rank := by
  rw [matRowSpace_def, ← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]; rfl

lemma matrix_rank_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank = 0 ↔ A = 0 := by
  rw [← finrank_matColSpace_eq_rank, Submodule.finrank_eq_zero, matColSpace_def,
    Submodule.span_eq_bot]
  constructor
  · intro h; ext i j
    exact congr_fun (h (A.col j) ⟨j, rfl⟩) i
  · rintro rfl _ ⟨j, rfl⟩; ext i; simp

lemma rank_outerRectMatrix_eq_one {m n : ℕ} {b : Fin m → F} {c : Fin n → F}
    (hb : b ≠ 0) (hc : c ≠ 0) : (outerRectMatrix b c).rank = 1 := by
  have hle := rank_outerRectMatrix_le_one b c
  have hne0 : outerRectMatrix b c ≠ 0 := by
    intro h0; rcases (outerRectMatrix_eq_zero_iff b c).mp h0 with rfl | rfl <;> contradiction
  have hrank_ne : (outerRectMatrix b c).rank ≠ 0 :=
    fun hr ↦ hne0 ((matrix_rank_eq_zero_iff _).mp hr)
  omega

lemma rank_eq_one_iff_exists_outerRectMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank = 1 ↔ ∃ b c, b ≠ 0 ∧ c ≠ 0 ∧ A = outerRectMatrix b c := by
  constructor
  · intro h
    obtain ⟨b, c, rfl⟩ := (rank_le_one_iff_exists_outerRectMatrix A).mp h.le
    have hne0 : outerRectMatrix b c ≠ 0 := fun h0 ↦ by
      rw [h0, Matrix.rank_zero] at h; omega
    have hbc : b ≠ 0 ∧ c ≠ 0 := by
      have := (outerRectMatrix_eq_zero_iff b c).not.mp hne0
      push Not at this; exact this
    exact ⟨b, c, hbc.1, hbc.2, rfl⟩
  · rintro ⟨b, c, hb, hc, rfl⟩
    exact rank_outerRectMatrix_eq_one hb hc

lemma matColSpace_smul {m n : ℕ} {c : F} (hc : c ≠ 0)
    (A : Matrix (Fin m) (Fin n) F) :
    matColSpace (c • A) = matColSpace A := by
  rw [matColSpace_def, matColSpace_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    have hcol : (c • A).col j = c • A.col j := rfl
    rw [hcol]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    have hcol : A.col j = c⁻¹ • (c • A).col j := by
      ext i; simp [smul_eq_mul, inv_mul_cancel_left₀ hc]
    rw [hcol]; exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨j, rfl⟩)

lemma matRowSpace_smul {m n : ℕ} {c : F} (hc : c ≠ 0)
    (A : Matrix (Fin m) (Fin n) F) :
    matRowSpace (c • A) = matRowSpace A := by
  rw [matRowSpace_def, matRowSpace_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    have hrow : (c • A).row i = c • A.row i := rfl
    rw [hrow]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have hrow : A.row i = c⁻¹ • (c • A).row i := by
      ext j; simp [smul_eq_mul, inv_mul_cancel_left₀ hc]
    rw [hrow]; exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨i, rfl⟩)

private lemma rank_smul_eq {m n : ℕ} {c : F} (hc : c ≠ 0) (A : Matrix (Fin m) (Fin n) F) :
    (c • A).rank = A.rank := by
  rw [← finrank_matColSpace_eq_rank, matColSpace_smul hc, finrank_matColSpace_eq_rank]

lemma matColSpace_outerRectMatrix {m n : ℕ} (b : Fin m → F) {c : Fin n → F}
    (hc : c ≠ 0) :
    matColSpace (outerRectMatrix b c) = F ∙ b := by
  rw [matColSpace_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    have hcol : (outerRectMatrix b c).col j = c j • b := by
      ext i; simp [outerRectMatrix_apply, mul_comm]
    rw [hcol]; exact Submodule.smul_mem _ (c j) (Submodule.subset_span (Set.mem_singleton b))
  · rintro _ hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
    have hb : b = (c j)⁻¹ • (outerRectMatrix b c).col j := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, outerRectMatrix_apply]
      rw [mul_left_comm, inv_mul_cancel₀ hj, mul_one]
    exact (congrArg (· ∈ Submodule.span F (Set.range (outerRectMatrix b c).col)) hb).mpr
      (Submodule.smul_mem _ (c j)⁻¹ (Submodule.subset_span (Set.mem_range_self j)))

lemma matRowSpace_outerRectMatrix {m n : ℕ} {b : Fin m → F} (hb : b ≠ 0)
    (c : Fin n → F) :
    matRowSpace (outerRectMatrix b c) = F ∙ c := by
  rw [matRowSpace_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    have hrow : (outerRectMatrix b c).row i = b i • c := by
      ext j; simp [outerRectMatrix_apply]
    rw [hrow]; exact Submodule.smul_mem _ (b i) (Submodule.subset_span (Set.mem_singleton c))
  · rintro _ hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    have hc : c = (b i)⁻¹ • (outerRectMatrix b c).row i := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.row_apply, outerRectMatrix_apply]
      rw [← mul_assoc, inv_mul_cancel₀ hi, one_mul]
    exact (congrArg (· ∈ Submodule.span F (Set.range (outerRectMatrix b c).row)) hc).mpr
      (Submodule.smul_mem _ (b i)⁻¹ (Submodule.subset_span (Set.mem_range_self i)))

private lemma matRowSpace_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F) :
    matRowSpace (A + B) ≤ matRowSpace A ⊔ matRowSpace B := by
  rw [matRowSpace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hrow : (A + B).row i = A.row i + B.row i := rfl
  rw [hrow]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))

private lemma matColSpace_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F) :
    matColSpace (A + B) ≤ matColSpace A ⊔ matColSpace B := by
  rw [matColSpace_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hcol : (A + B).col j = A.col j + B.col j := rfl
  rw [hcol]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))

private lemma matRowSpace_smul_le {m n : ℕ} (c : F) (A : Matrix (Fin m) (Fin n) F) :
    matRowSpace (c • A) ≤ matRowSpace A := by
  rw [matRowSpace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hrow : (c • A).row i = c • A.row i := rfl
  rw [hrow]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)

private lemma matColSpace_smul_le {m n : ℕ} (c : F) (A : Matrix (Fin m) (Fin n) F) :
    matColSpace (c • A) ≤ matColSpace A := by
  rw [matColSpace_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hcol : (c • A).col j = c • A.col j := rfl
  rw [hcol]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)

lemma subspaceRowSpace_span_pair {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin n) F) :
    subspaceRowSpace (Submodule.span F ({A₁, A₂} : Set (Matrix (Fin m) (Fin n) F))) =
      matRowSpace A₁ ⊔ matRowSpace A₂ := by
  rw [subspaceRowSpace_def]
  refine le_antisymm (iSup₂_le fun M hM ↦ ?_) (sup_le ?_ ?_)
  · rw [Submodule.mem_span_pair] at hM
    rcases hM with ⟨c₁, c₂, rfl⟩
    exact (matRowSpace_add_le _ _).trans
      (sup_le ((matRowSpace_smul_le c₁ A₁).trans le_sup_left)
        ((matRowSpace_smul_le c₂ A₂).trans le_sup_right))
  · exact le_iSup₂ (f := fun A _ ↦ matRowSpace A) A₁
      (Submodule.subset_span (Set.mem_insert A₁ {A₂}))
  · exact le_iSup₂ (f := fun A _ ↦ matRowSpace A) A₂
      (Submodule.subset_span (Set.mem_insert_of_mem A₁ rfl))

lemma subspaceColSpace_span_pair {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin n) F) :
    subspaceColSpace (Submodule.span F ({A₁, A₂} : Set (Matrix (Fin m) (Fin n) F))) =
      matColSpace A₁ ⊔ matColSpace A₂ := by
  rw [subspaceColSpace_def]
  refine le_antisymm (iSup₂_le fun M hM ↦ ?_) (sup_le ?_ ?_)
  · rw [Submodule.mem_span_pair] at hM
    rcases hM with ⟨c₁, c₂, rfl⟩
    exact (matColSpace_add_le _ _).trans
      (sup_le ((matColSpace_smul_le c₁ A₁).trans le_sup_left)
        ((matColSpace_smul_le c₂ A₂).trans le_sup_right))
  · exact le_iSup₂ (f := fun A _ ↦ matColSpace A) A₁
      (Submodule.subset_span (Set.mem_insert A₁ {A₂}))
  · exact le_iSup₂ (f := fun A _ ↦ matColSpace A) A₂
      (Submodule.subset_span (Set.mem_insert_of_mem A₁ rfl))

/-- The subspace of $m \times n$ matrices over $F$ whose columns lie in $L \le F^m$ and whose
rows lie in $M \le F^n$. -/
def lineMatrixSubspace {m n : ℕ} (L : Submodule F (Fin m → F))
    (M : Submodule F (Fin n → F)) : Submodule F (Matrix (Fin m) (Fin n) F) where
  carrier := {A : Matrix (Fin m) (Fin n) F | matColSpace A ≤ L ∧ matRowSpace A ≤ M}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, matColSpace_def, matRowSpace_def, Submodule.span_le, Submodule.span_le]
    constructor <;> rintro _ ⟨_, rfl⟩ <;> exact Submodule.zero_mem _
  add_mem' {A B} hA hB :=
    ⟨(matColSpace_add_le A B).trans (sup_le hA.1 hB.1),
     (matRowSpace_add_le A B).trans (sup_le hA.2 hB.2)⟩
  smul_mem' c {A} hA :=
    ⟨(matColSpace_smul_le c A).trans hA.1,
     (matRowSpace_smul_le c A).trans hA.2⟩

@[simp, grind =] lemma mem_lineMatrixSubspace {m n : ℕ} (L : Submodule F (Fin m → F))
    (M : Submodule F (Fin n → F)) (A : Matrix (Fin m) (Fin n) F) :
    A ∈ lineMatrixSubspace L M ↔ matColSpace A ≤ L ∧ matRowSpace A ≤ M := by
  rfl

lemma outerRectMatrix_mem_lineMatrixSubspace {m n : ℕ}
    {L : Submodule F (Fin m → F)} {M : Submodule F (Fin n → F)}
    {u : Fin m → F} {v : Fin n → F} (hu : u ∈ L) (hv : v ∈ M) :
    outerRectMatrix u v ∈ lineMatrixSubspace L M := by
  rw [mem_lineMatrixSubspace]
  constructor
  · rw [matColSpace_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hcol : (outerRectMatrix u v).col j = v j • u := by
      ext i; simp [outerRectMatrix_apply, mul_comm]
    rw [hcol]; exact Submodule.smul_mem L (v j) hu
  · rw [matRowSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hrow : (outerRectMatrix u v).row i = u i • v := by
      ext j; simp [outerRectMatrix_apply]
    rw [hrow]; exact Submodule.smul_mem M (u i) hv

/-- Linear equivalence between $P \le F^m$ and the space of rank-at-most-1 matrices with column
space in $P$ and row space in $F \cdot v$ ($v \ne 0$). -/
noncomputable def lineMatrixSubspace_eq_equiv {m n : ℕ}
    (P : Submodule F (Fin m → F)) {v : Fin n → F} (hv : v ≠ 0) :
    P ≃ₗ[F] lineMatrixSubspace P (F ∙ v) where
  toFun u := ⟨outerRectMatrix u.1 v,
    outerRectMatrix_mem_lineMatrixSubspace u.2 (Submodule.subset_span (Set.mem_singleton v))⟩
  map_add' u₁ u₂ := Subtype.ext (by ext i j; simp [outerRectMatrix_apply, add_mul])
  map_smul' c u := Subtype.ext (by ext i j; simp [outerRectMatrix_apply, mul_assoc])
  invFun A := by
    have hv' : ∃ j₀ : Fin n, v j₀ ≠ 0 := Function.ne_iff.mp hv
    let j₀ : Fin n := Classical.choose hv'
    refine ⟨(v j₀)⁻¹ • A.1.col j₀, Submodule.smul_mem P _ ?_⟩
    exact A.2.1 (Submodule.subset_span ⟨j₀, rfl⟩)
  left_inv u := by
    have hj₀ : v (Classical.choose (Function.ne_iff.mp hv)) ≠ 0 :=
      Classical.choose_spec (Function.ne_iff.mp hv)
    ext i
    simp [outerRectMatrix_apply, mul_comm (u.1 i), inv_mul_cancel_left₀ hj₀]
  right_inv A := by
    let j₀ : Fin n := Classical.choose (Function.ne_iff.mp hv)
    have hj₀ : v j₀ ≠ 0 := Classical.choose_spec (Function.ne_iff.mp hv)
    ext i j
    have hrow_mem : A.1.row i ∈ F ∙ v := A.2.2 (Submodule.subset_span ⟨i, rfl⟩)
    rw [Submodule.mem_span_singleton] at hrow_mem
    rcases hrow_mem with ⟨c, hc⟩
    have hj₀_val : A.1 i j₀ = c * v j₀ := by
      have := congr_fun hc j₀; simpa [smul_eq_mul] using this.symm
    have hj_val : A.1 i j = c * v j := by
      have := congr_fun hc j; simpa [smul_eq_mul] using this.symm
    change ((v j₀)⁻¹ * A.1 i j₀) * v j = A.1 i j
    rw [hj₀_val, hj_val, mul_comm c (v j₀), ← mul_assoc, inv_mul_cancel₀ hj₀, one_mul]

/-- Linear equivalence between $Q \le F^n$ and the space of rank-at-most-1 matrices with column
space in $F \cdot u$ ($u \ne 0$) and row space in $Q$. -/
noncomputable def lineMatrixSubspace_symm_equiv {m n : ℕ}
    {u : Fin m → F} (hu : u ≠ 0) (Q : Submodule F (Fin n → F)) :
    Q ≃ₗ[F] lineMatrixSubspace (F ∙ u) Q where
  toFun v := ⟨outerRectMatrix u v.1,
    outerRectMatrix_mem_lineMatrixSubspace (Submodule.subset_span (Set.mem_singleton u)) v.2⟩
  map_add' v₁ v₂ := Subtype.ext (by ext i j; simp [outerRectMatrix_apply, mul_add])
  map_smul' c v := Subtype.ext (by ext i j; simp [outerRectMatrix_apply, mul_left_comm])
  invFun A := by
    have hu' : ∃ i₀ : Fin m, u i₀ ≠ 0 := Function.ne_iff.mp hu
    let i₀ : Fin m := Classical.choose hu'
    refine ⟨(u i₀)⁻¹ • A.1.row i₀, Submodule.smul_mem Q _ ?_⟩
    exact A.2.2 (Submodule.subset_span ⟨i₀, rfl⟩)
  left_inv v := by
    have hi₀ : u (Classical.choose (Function.ne_iff.mp hu)) ≠ 0 :=
      Classical.choose_spec (Function.ne_iff.mp hu)
    ext j
    simp [outerRectMatrix_apply, inv_mul_cancel_left₀ hi₀]
  right_inv A := by
    let i₀ : Fin m := Classical.choose (Function.ne_iff.mp hu)
    have hi₀ : u i₀ ≠ 0 := Classical.choose_spec (Function.ne_iff.mp hu)
    ext i j
    have hcol_mem : A.1.col j ∈ F ∙ u := A.2.1 (Submodule.subset_span ⟨j, rfl⟩)
    rw [Submodule.mem_span_singleton] at hcol_mem
    rcases hcol_mem with ⟨c, hc⟩
    have hi₀_val : A.1 i₀ j = c * u i₀ := by
      have := congr_fun hc i₀; simpa [smul_eq_mul] using this.symm
    have hi_val : A.1 i j = c * u i := by
      have := congr_fun hc i; simpa [smul_eq_mul] using this.symm
    change u i * ((u i₀)⁻¹ * A.1 i₀ j) = A.1 i j
    rw [hi₀_val, hi_val]
    calc u i * ((u i₀)⁻¹ * (c * u i₀)) = c * u i * ((u i₀)⁻¹ * u i₀) := by ring
      _ = c * u i := by rw [inv_mul_cancel₀ hi₀, mul_one]

lemma lineMatrixSubspace_span_singleton {m n : ℕ} {u : Fin m → F} {v : Fin n → F}
    (hv : v ≠ 0) :
    lineMatrixSubspace (F ∙ u) (F ∙ v) = F ∙ outerRectMatrix u v := by
  refine le_antisymm ?_ ?_
  · intro A hA
    let e := lineMatrixSubspace_eq_equiv (F ∙ u) hv
    have hmem : (e.symm ⟨A, hA⟩).1 ∈ F ∙ u := (e.symm ⟨A, hA⟩).2
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hEq : (⟨A, hA⟩ : lineMatrixSubspace (F ∙ u) (F ∙ v)) = e (e.symm ⟨A, hA⟩) :=
      (e.apply_symm_apply ⟨A, hA⟩).symm
    have hA_eq : A = c • outerRectMatrix u v := by
      have hval : A = (e (e.symm ⟨A, hA⟩)).1 := congrArg Subtype.val hEq
      conv_lhs => rw [hval]
      ext i j
      have hcomp := congr_fun hc i
      change (e.symm ⟨A, hA⟩).1 i * v j = c * (u i * v j)
      have hc' : c * u i = (e.symm ⟨A, hA⟩).1 i := hcomp
      rw [← hc']; ring
    rw [hA_eq, Submodule.mem_span_singleton]; exact ⟨c, rfl⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact outerRectMatrix_mem_lineMatrixSubspace
      (Submodule.subset_span (Set.mem_singleton u))
      (Submodule.subset_span (Set.mem_singleton v))

lemma exists_span_singleton_of_finrank_eq_one {V : Type*} [AddCommGroup V]
    [Module F V] {L : Submodule F V} (hL : Module.finrank F L = 1) :
    ∃ u : V, u ≠ 0 ∧ L = F ∙ u := by
  have : FiniteDimensional F L := FiniteDimensional.of_finrank_pos (by omega)
  have hbot : L ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hL; omega
  obtain ⟨u, huL, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine ⟨u, hu0, ?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huL))
    (by rw [finrank_span_singleton hu0, hL])).symm

lemma rank_linearCombination_eq_two {m n : ℕ}
    {u₁ u₂ : Fin m → F} {v₁ v₂ : Fin n → F}
    (hu : LinearIndependent F ![u₁, u₂]) (hv : LinearIndependent F ![v₁, v₂])
    {c₁ c₂ : F} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (c₁ • outerRectMatrix u₁ v₁ + c₂ • outerRectMatrix u₂ v₂).rank = 2 := by
  let L : Matrix (Fin m) (Fin 2) F := Matrix.of fun i a ↦ ![u₁, u₂] a i
  let R : Matrix (Fin 2) (Fin n) F := Matrix.of fun a j ↦ ![c₁ • v₁, c₂ • v₂] a j
  have hLR : c₁ • outerRectMatrix u₁ v₁ + c₂ • outerRectMatrix u₂ v₂ = L * R := by
    ext i j
    simp [L, R, Matrix.mul_apply, Fin.sum_univ_two, outerRectMatrix_apply]
    ring
  have hL : L.rank = Fintype.card (Fin 2) := by
    rw [Matrix.rank_eq_finrank_span_cols, Fintype.card_fin]
    have hcol : L.col = ![u₁, u₂] := by ext a i; fin_cases a <;> rfl
    rw [hcol, finrank_span_eq_card hu, Fintype.card_fin]
  have hR_li : LinearIndependent F ![c₁ • v₁, c₂ • v₂] := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg a
    have hg' : (g 0 * c₁) • v₁ + (g 1 * c₂) • v₂ = 0 := by
      simpa [Fin.sum_univ_two, mul_smul] using hg
    have hv' := hv ![g 0 * c₁, g 1 * c₂] (by simpa [Fin.sum_univ_two] using hg')
    fin_cases a
    · exact (mul_eq_zero.mp (hv' 0)).resolve_right hc₁
    · exact (mul_eq_zero.mp (hv' 1)).resolve_right hc₂
  have hR : R.rank = 2 := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    have hcol : Rᵀ.col = ![c₁ • v₁, c₂ • v₂] := by ext a j; fin_cases a <;> rfl
    rw [hcol, finrank_span_eq_card hR_li, Fintype.card_fin]
  rw [hLR, Matrix.rank_mul_eq_right_of_rank_eq_card L R hL, hR]

lemma linearIndependent_pair_of_finrank_eq_one_ne {V : Type*} [AddCommGroup V]
    [Module F V] {u₁ u₂ : V} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hne : F ∙ u₁ ≠ F ∙ u₂) :
    LinearIndependent F ![u₁, u₂] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg a ↦ ?_
  rw [Fin.sum_univ_two] at hg
  have hg0 : g 0 = 0 := by
    by_contra h0
    have hmem : u₁ ∈ F ∙ u₂ := by
      rw [show u₁ = (-(g 0)⁻¹ * g 1) • u₂ by
        have := congrArg ((g 0)⁻¹ • ·) hg
        simp only [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ h0, one_smul] at this
        have h1 := eq_neg_of_add_eq_zero_left this
        simpa [neg_smul, mul_smul] using h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u₂))
    exact hne (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
      (by rw [finrank_span_singleton hu₁, finrank_span_singleton hu₂]))
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hg
    exact (smul_eq_zero.mp hg).resolve_right hu₂
  fin_cases a <;> assumption

end MatrixRankHelpers

/-! ### Rank-2 Classification via the $m \times n$ Slice Space -/

section RankTwoClassification

variable {F : Type*} [Field F]

lemma rectSliceSpace_le_of_hasRectTensorRankLe {k m n : ℕ}
    {Γ : Tensor3Rect k m n F} {R : ℕ}
    (a : Fin R → Fin k → F) (b : Fin R → Fin m → F) (c : Fin R → Fin n → F)
    (hΓ : Γ = ∑ r : Fin R, elementaryRectTensor (a r) (b r) (c r)) :
    rectSliceSpace Γ ≤
      Submodule.span F (Set.range fun r : Fin R ↦ outerRectMatrix (b r) (c r)) := by
  rw [rectSliceSpace_def, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  have hslice : (Matrix.of fun i j ↦ Γ t i j) =
      ∑ r : Fin R, a r t • outerRectMatrix (b r) (c r) := by
    ext i j
    have hval := congr_fun (congr_fun (congr_fun hΓ t) i) j
    simp only [Finset.sum_apply, elementaryRectTensor_apply] at hval
    simp [hval, Matrix.sum_apply, outerRectMatrix_apply, mul_assoc]
  dsimp only
  rw [hslice]
  exact Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

lemma hasRectTensorRankLe_of_rectSliceSpace_le_span {k m n : ℕ}
    {Γ : Tensor3Rect k m n F} {R : ℕ}
    (b : Fin R → Fin m → F) (c : Fin R → Fin n → F)
    (hle : rectSliceSpace Γ ≤
      Submodule.span F (Set.range fun r : Fin R ↦ outerRectMatrix (b r) (c r))) :
    HasRectTensorRankLe Γ R := by
  have hslice : ∀ t : Fin k, ∃ a : Fin R → F,
      (Matrix.of fun i j ↦ Γ t i j) = ∑ r : Fin R, a r • outerRectMatrix (b r) (c r) := by
    intro t
    have ht : (Matrix.of fun i j ↦ Γ t i j) ∈
        Submodule.span F (Set.range fun r : Fin R ↦ outerRectMatrix (b r) (c r)) :=
      hle (by rw [rectSliceSpace_def]; exact Submodule.subset_span ⟨t, rfl⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at ht
    rcases ht with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  choose a ha using hslice
  refine ⟨fun r t ↦ a t r, b, c, ?_⟩
  ext t i j
  have hval := congr_fun (congr_fun (ha t) i) j
  simpa [elementaryRectTensor_apply, outerRectMatrix_apply, Matrix.sum_apply,
    Finset.sum_apply, mul_assoc] using hval

/-- Classification of rectangular $3$-tensors of tensor-rank $2$ via `rectSliceSpace`
(Appendix C, lines 1962–1964). -/
theorem rectTensorRank_eq_two_iff {k m n : ℕ} (Γ : Tensor3Rect k m n F) :
    rectTensorRank Γ = 2 ↔
      (Module.finrank F (rectSliceSpace Γ) = 1 ∧
        ∃ B : Matrix (Fin m) (Fin n) F, rectSliceSpace Γ = F ∙ B ∧ B.rank = 2) ∨
      (Module.finrank F (rectSliceSpace Γ) = 2 ∧
        ∃ A₁ A₂ : Matrix (Fin m) (Fin n) F,
          A₁.rank = 1 ∧ A₂.rank = 1 ∧ rectSliceSpace Γ = Submodule.span F {A₁, A₂}) := by
  classical
  constructor
  · intro hrank
    have hle2 : HasRectTensorRankLe Γ 2 := (rectTensorRank_le_iff Γ 2).mp hrank.le
    rcases hle2 with ⟨a, b, c, hΓ⟩
    have hne0 : Γ ≠ 0 := fun h0 ↦ by rw [h0, rectTensorRank_zero] at hrank; omega
    have hnot_le1 : ¬ rectTensorRank Γ ≤ 1 := by omega
    have hsp_le := rectSliceSpace_le_of_hasRectTensorRankLe a b c hΓ
    have hterm_ne0 : ∀ r : Fin 2, elementaryRectTensor (a r) (b r) (c r) ≠ 0 := by
      intro r hr
      apply hnot_le1
      refine rectTensorRank_le_of_hasRectTensorRankLe
        ⟨fun _ ↦ a (1 - r), fun _ ↦ b (1 - r), fun _ ↦ c (1 - r), ?_⟩
      have h01 : r = 0 ∨ r = 1 := by fin_cases r <;> simp
      rcases h01 with rfl | rfl
      · rw [hΓ, Fin.sum_univ_two, hr, zero_add, Fin.sum_univ_one]; rfl
      · rw [hΓ, Fin.sum_univ_two, hr, add_zero, Fin.sum_univ_one]; rfl
    have hA_rank : ∀ r : Fin 2, (outerRectMatrix (b r) (c r)).rank = 1 := fun r ↦ by
      apply rank_outerRectMatrix_eq_one <;> intro h0
      · apply hterm_ne0 r; ext t i j; simp [h0]
      · apply hterm_ne0 r; ext t i j; simp [h0]
    have hdim_le2 : Module.finrank F (rectSliceSpace Γ) ≤ 2 := by
      refine (Submodule.finrank_mono hsp_le).trans ?_
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    have hdim_pos : 0 < Module.finrank F (rectSliceSpace Γ) := by
      rw [Module.finrank_pos_iff]
      have hne_bot : rectSliceSpace Γ ≠ ⊥ := by
        intro hbot
        apply hne0
        ext t i j
        have ht : (Matrix.of fun i j ↦ Γ t i j) ∈ rectSliceSpace Γ := by
          rw [rectSliceSpace_def]; exact Submodule.subset_span ⟨t, rfl⟩
        rw [hbot, Submodule.mem_bot] at ht
        exact congr_fun (congr_fun ht i) j
      exact Submodule.nontrivial_iff_ne_bot.mpr hne_bot
    have hdim_cases : Module.finrank F (rectSliceSpace Γ) = 1 ∨
        Module.finrank F (rectSliceSpace Γ) = 2 := by omega
    rcases hdim_cases with hdim1 | hdim2
    · left
      obtain ⟨B, _, hBsp⟩ := exists_span_singleton_of_finrank_eq_one hdim1
      refine ⟨hdim1, B, hBsp, ?_⟩
      have hB_mem : B ∈ rectSliceSpace Γ := hBsp ▸ Submodule.subset_span (Set.mem_singleton B)
      have hB_sp := hsp_le hB_mem
      rw [Submodule.mem_span_range_iff_exists_fun] at hB_sp
      rcases hB_sp with ⟨α, hα⟩
      rw [Fin.sum_univ_two] at hα
      have hB_le2 : B.rank ≤ 2 := by
        rw [← hα]
        refine (Matrix.rank_add_le _ _).trans ?_
        have hr0 : (α 0 • outerRectMatrix (b 0) (c 0)).rank ≤ 1 := by
          by_cases h0 : α 0 = 0
          · simp [h0]
          · rw [rank_smul_eq h0, hA_rank 0]
        have hr1 : (α 1 • outerRectMatrix (b 1) (c 1)).rank ≤ 1 := by
          by_cases h1 : α 1 = 0
          · simp [h1]
          · rw [rank_smul_eq h1, hA_rank 1]
        omega
      have hB_ne1 : B.rank ≠ 1 := by
        intro hB1
        obtain ⟨b', c', _, _, rfl⟩ := (rank_eq_one_iff_exists_outerRectMatrix B).mp hB1
        apply hnot_le1
        refine rectTensorRank_le_of_hasRectTensorRankLe (R := 1) ?_
        refine hasRectTensorRankLe_of_rectSliceSpace_le_span (fun _ ↦ b') (fun _ ↦ c') ?_
        rw [hBsp, Set.range_const, Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span (Set.mem_singleton _)
      have hB_ne0 : B.rank ≠ 0 := by
        rw [ne_eq, matrix_rank_eq_zero_iff]
        intro hB0
        rw [hB0, Submodule.span_zero_singleton] at hBsp
        rw [hBsp, finrank_bot] at hdim1
        omega
      omega
    · right
      refine ⟨hdim2, outerRectMatrix (b 0) (c 0), outerRectMatrix (b 1) (c 1),
        hA_rank 0, hA_rank 1, ?_⟩
      have hrange : Set.range (fun r : Fin 2 ↦ outerRectMatrix (b r) (c r)) =
          {outerRectMatrix (b 0) (c 0), outerRectMatrix (b 1) (c 1)} := by
        ext M; simp [Fin.exists_fin_two, eq_comm]
      rw [hrange] at hsp_le
      have hdim_span_le : Module.finrank F
          (Submodule.span F ({outerRectMatrix (b 0) (c 0), outerRectMatrix (b 1) (c 1)} :
            Set (Matrix (Fin m) (Fin n) F))) ≤ 2 := by
        refine (finrank_span_le_card _).trans ?_
        simpa using Finset.card_le_two (a := outerRectMatrix (b 0) (c 0))
          (b := outerRectMatrix (b 1) (c 1))
      have hdim_span_ge : 2 ≤ Module.finrank F
          (Submodule.span F ({outerRectMatrix (b 0) (c 0), outerRectMatrix (b 1) (c 1)} :
            Set (Matrix (Fin m) (Fin n) F))) := by
        calc 2 = Module.finrank F (rectSliceSpace Γ) := hdim2.symm
          _ ≤ _ := Submodule.finrank_mono hsp_le
      exact Submodule.eq_of_le_of_finrank_eq hsp_le (by omega)
  · rintro (⟨_, B, hBsp, hBrank⟩ | ⟨hdim2, A₁, A₂, hA₁, hA₂, hsp⟩)
    · obtain ⟨b₁, b₂, c₁, c₂, hB_sum⟩ := rank_eq_two_exists_sum_outerRectMatrix hBrank
      have hle2 : rectTensorRank Γ ≤ 2 := by
        refine rectTensorRank_le_of_hasRectTensorRankLe
          (hasRectTensorRankLe_of_rectSliceSpace_le_span ![b₁, b₂] ![c₁, c₂] ?_)
        rw [hBsp, Submodule.span_singleton_le_iff_mem, hB_sum]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
      have hnot_le1 : ¬ rectTensorRank Γ ≤ 1 := by
        intro hle1
        rcases (rectTensorRank_le_iff Γ 1).mp hle1 with ⟨a, b, c, hΓ⟩
        have hle := rectSliceSpace_le_of_hasRectTensorRankLe a b c hΓ
        have hB_mem : B ∈ rectSliceSpace Γ := hBsp ▸ Submodule.subset_span (Set.mem_singleton B)
        have hB_sp := hle hB_mem
        have hrange1 : (Set.range fun r : Fin 1 ↦ outerRectMatrix (b r) (c r)) =
            {outerRectMatrix (b 0) (c 0)} := by
          ext M; simp [Fin.exists_fin_one, eq_comm]
        rw [hrange1, Submodule.mem_span_singleton] at hB_sp
        rcases hB_sp with ⟨α, rfl⟩
        have hrank_le : (α • outerRectMatrix (b 0) (c 0)).rank ≤ 1 := by
          by_cases h0 : α = 0
          · simp [h0]
          · rw [rank_smul_eq h0]; exact rank_outerRectMatrix_le_one (b 0) (c 0)
        omega
      omega
    · obtain ⟨b₁, c₁, _, _, rfl⟩ := (rank_eq_one_iff_exists_outerRectMatrix A₁).mp hA₁
      obtain ⟨b₂, c₂, _, _, rfl⟩ := (rank_eq_one_iff_exists_outerRectMatrix A₂).mp hA₂
      have hle2 : rectTensorRank Γ ≤ 2 := by
        refine rectTensorRank_le_of_hasRectTensorRankLe
          (hasRectTensorRankLe_of_rectSliceSpace_le_span ![b₁, b₂] ![c₁, c₂] ?_)
        rw [hsp, Submodule.span_le]
        rintro M (rfl | rfl)
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
      have hnot_le1 : ¬ rectTensorRank Γ ≤ 1 := by
        intro hle1
        rcases (rectTensorRank_le_iff Γ 1).mp hle1 with ⟨a, b, c, hΓ⟩
        have hle := rectSliceSpace_le_of_hasRectTensorRankLe a b c hΓ
        have hrange1 : (Set.range fun r : Fin 1 ↦ outerRectMatrix (b r) (c r)) =
            {outerRectMatrix (b 0) (c 0)} := by
          ext M; simp [Fin.exists_fin_one, eq_comm]
        have hdim_le1 : Module.finrank F (rectSliceSpace Γ) ≤ 1 := by
          refine (Submodule.finrank_mono hle).trans ?_
          rw [hrange1]
          exact (finrank_span_le_card _).trans (by simp)
        omega
      omega

end RankTwoClassification

section Step1SliceSpaceCount

variable {F : Type*} [Field F] [Fintype F]

/-- Step 1 of Appendix C (`\label{proof:CountingNbTrank2}`, lines 1966–1967): for any
$t$-dimensional subspace $V \le F^{m \times n}$, the number of rectangular tensors
$\Gamma \in F^{k \times m \times n}$ with `rectSliceSpace Γ = V` equals
`Matrix.rankCount (Fintype.card F) k t t`. -/
theorem natCard_rectSliceSpace_eq {k m n t : ℕ}
    (V : Submodule F (Matrix (Fin m) (Fin n) F)) (hV : Module.finrank F V = t) :
    Nat.card {Γ : Tensor3Rect k m n F // rectSliceSpace Γ = V} =
      Matrix.rankCount (Fintype.card F) k t t := by
  classical
  let b := Module.finBasisOfFinrankEq F V hV
  let φ : (Fin t → F) →ₗ[F] Matrix (Fin m) (Fin n) F :=
    V.subtype.comp b.equivFun.symm.toLinearMap
  have hφ_inj : Function.Injective φ := V.injective_subtype.comp b.equivFun.symm.injective
  have hφ_range : (⊤ : Submodule F (Fin t → F)).map φ = V := by
    ext A
    simp only [Submodule.mem_map, Submodule.mem_top, true_and, φ, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, Submodule.coe_subtype]
    exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ (b.equivFun.symm c).2,
      fun hA ↦ ⟨b.equivFun ⟨A, hA⟩, congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩⟩
  have hslice_eq : ∀ (M : Matrix (Fin k) (Fin t) F) (t' : Fin k),
      (Matrix.of fun i j ↦ (b.equivFun.symm (M.row t')).1 i j) = φ (M.row t') := fun M t' ↦ by
    ext i j; rfl
  have hrank_iff : ∀ M : Matrix (Fin k) (Fin t) F,
      rectSliceSpace (fun t' i j ↦ (b.equivFun.symm (M.row t')).1 i j) = V ↔ M.rank = t := by
    intro M
    have hsp : rectSliceSpace (fun t' i j ↦ (b.equivFun.symm (M.row t')).1 i j) =
        (matRowSpace M).map φ := by
      rw [rectSliceSpace_def, matRowSpace_def, Submodule.map_span, ← Set.range_comp]
      refine congr_arg (Submodule.span F) (congr_arg Set.range (funext fun t' ↦ ?_))
      exact hslice_eq M t'
    rw [hsp, ← hφ_range, (Submodule.map_injective_of_injective hφ_inj).eq_iff]
    constructor
    · intro htop
      rw [← finrank_matRowSpace_eq_rank, htop, finrank_top, Module.finrank_fin_fun]
    · intro hr
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_matRowSpace_eq_rank, hr, Module.finrank_fin_fun]
  have hmem : ∀ (Γ : {Γ : Tensor3Rect k m n F // rectSliceSpace Γ = V}) (t' : Fin k),
      (Matrix.of fun i j ↦ Γ.1 t' i j) ∈ V := by
    intro ⟨Γ, hΓ⟩ t'
    dsimp only
    rw [← hΓ, rectSliceSpace_def]
    exact Submodule.subset_span ⟨t', rfl⟩
  let toMat : {Γ : Tensor3Rect k m n F // rectSliceSpace Γ = V} → Matrix (Fin k) (Fin t) F :=
    fun Γ ↦ Matrix.of fun t' s ↦ b.equivFun ⟨Matrix.of fun i j ↦ Γ.1 t' i j, hmem Γ t'⟩ s
  have hback : ∀ (Γ : {Γ : Tensor3Rect k m n F // rectSliceSpace Γ = V}) (t' : Fin k)
      (i : Fin m) (j : Fin n),
      (b.equivFun.symm ((toMat Γ).row t')).1 i j = Γ.1 t' i j := fun Γ t' i j ↦ by
    have hrow : (toMat Γ).row t' = b.equivFun ⟨Matrix.of fun i j ↦ Γ.1 t' i j, hmem Γ t'⟩ :=
      rfl
    rw [hrow, b.equivFun.symm_apply_apply]
    rfl
  let e : {Γ : Tensor3Rect k m n F // rectSliceSpace Γ = V} ≃
      {M : Matrix (Fin k) (Fin t) F // M.rank = t} :=
    { toFun := fun Γ ↦ ⟨toMat Γ, (hrank_iff (toMat Γ)).mp (by
        have heq : (fun t' i j ↦ (b.equivFun.symm ((toMat Γ).row t')).1 i j) = Γ.1 :=
          funext fun t' ↦ funext fun i ↦ funext fun j ↦ hback Γ t' i j
        rw [heq]; exact Γ.2)⟩
      invFun := fun M ↦ ⟨fun t' i j ↦ (b.equivFun.symm (M.1.row t')).1 i j,
        (hrank_iff M.1).mpr M.2⟩
      left_inv := fun Γ ↦ Subtype.ext (funext fun t' ↦ funext fun i ↦ funext fun j ↦
        hback Γ t' i j)
      right_inv := fun M ↦ Subtype.ext (by
        ext t' s
        have hmem_inv : (⟨Matrix.of fun i j ↦ (b.equivFun.symm (M.1.row t')).1 i j,
            hmem ⟨_, (hrank_iff M.1).mpr M.2⟩ t'⟩ : V) = b.equivFun.symm (M.1.row t') :=
          Subtype.ext rfl
        change b.equivFun ⟨Matrix.of fun i j ↦ (b.equivFun.symm (M.1.row t')).1 i j, _⟩ s =
          M.1 t' s
        rw [hmem_inv, b.equivFun.apply_symm_apply]; rfl) }
  rw [Nat.card_congr e, Matrix.natCard_fin_rank_eq]

end Step1SliceSpaceCount

end Papers.arxiv_2604_16105
