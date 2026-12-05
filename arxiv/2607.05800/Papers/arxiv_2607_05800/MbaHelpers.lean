module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.DisplacementAlg
public import Papers.arxiv_2607_05800.StrassenInv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Helper Primitives for MBA Divide-and-Conquer Structured Inversion

This module provides the block-regularity invariants, zero-cost block-column slicing/shifting
operations, block-LDU inverse application (`applyBlockLduInvM` / `applyBlockLduInvTM`), and
Schur-complement / full-inverse Stein displacement generator builders (`buildSchurDispGenM` /
`buildInvDispGenM`) together with their exact evaluation and field-operation cost bounds.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Strong block regularity and zero-cost block-column slicing/shifting -/

/-- Pair of Beneš conditioner parameter vectors for `s × s` Strassen inversion. -/
abbrev BenesPair (s : ℕ) (F : Type) :=
  (Fin (benesParamCount s) → F) × (Fin (benesParamCount s) → F)

/-- Strong block regularity: every leading `(r * s) × (r * s)` block (`r ≤ q`) has nonzero
determinant. -/
@[expose] def IsStronglyBlockRegular {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) : Prop :=
  ∀ (r : ℕ) (hr : r ≤ q), (leadingBlock (r * s) (Nat.mul_le_mul_right s hr) A).det ≠ 0

/-- Every strongly block-regular matrix over a field is invertible. -/
theorem isStronglyBlockRegular_isUnit {F : Type} [Field F] {q s : ℕ}
    {A : Matrix (Fin (q * s)) (Fin (q * s)) F} (hA : IsStronglyBlockRegular A) :
    IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hq := hA q le_rfl
  have heq : leadingBlock (q * s) (Nat.mul_le_mul_right s le_rfl) A = A := by ext i j; simp
  rwa [heq] at hq

/-- Splitting a strongly block-regular matrix at `k₁ + k₂ = q` yields strongly block-regular
leading block `A₁₁` and Schur complement `S = A₂₂ - A₂₁ A₁₁⁻¹ A₁₂`. -/
theorem isStronglyBlockRegular_split {F : Type} [Field F] {k₁ k₂ q s : ℕ}
    (h : k₁ + k₂ = q) {A : Matrix (Fin (q * s)) (Fin (q * s)) F}
    (hA : IsStronglyBlockRegular A) :
    let e := blockSplitEquiv h s
    let A₁₁ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
    let A₁₂ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
    let A₂₁ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
    let A₂₂ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    IsStronglyBlockRegular A₁₁ ∧ IsStronglyBlockRegular (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) := by
  intro e A₁₁ A₁₂ A₂₁ A₂₂
  have h11 : IsStronglyBlockRegular A₁₁ := by
    intro r hr
    have heq : leadingBlock (r * s) (Nat.mul_le_mul_right s hr) A₁₁ =
        leadingBlock (r * s) (Nat.mul_le_mul_right s (by omega : r ≤ q)) A := by
      ext i j
      simp only [leadingBlock_apply, A₁₁, Matrix.submatrix_apply, Function.comp_apply]
      congr 1
    rw [heq]; exact hA r (by omega)
  refine ⟨h11, ?_⟩
  have hA₁₁_unit : IsUnit A₁₁ := isStronglyBlockRegular_isUnit h11
  have hA₁₁_det : A₁₁.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A₁₁).mp hA₁₁_unit)
  set S := A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂
  intro j hj
  let ej : Fin (k₁ * s) ⊕ Fin (j * s) ≃ Fin ((k₁ + j) * s) :=
    finSumFinEquiv.trans (finCongr (by rw [← add_mul]))
  let A₁₂' : Matrix (Fin (k₁ * s)) (Fin (j * s)) F :=
    A₁₂.submatrix id (fun c => ⟨c.1, lt_of_lt_of_le c.2 (Nat.mul_le_mul_right s hj)⟩)
  let A₂₁' : Matrix (Fin (j * s)) (Fin (k₁ * s)) F :=
    A₂₁.submatrix (fun r => ⟨r.1, lt_of_lt_of_le r.2 (Nat.mul_le_mul_right s hj)⟩) id
  let A₂₂' : Matrix (Fin (j * s)) (Fin (j * s)) F :=
    leadingBlock (j * s) (Nat.mul_le_mul_right s hj) A₂₂
  have hS_sub :
      leadingBlock (j * s) (Nat.mul_le_mul_right s hj) S = A₂₂' - A₂₁' * A₁₁⁻¹ * A₁₂' := by
    ext r c
    simp only [S, leadingBlock_apply, Matrix.sub_apply, A₂₂', A₂₁', A₁₂', Matrix.mul_apply,
      Matrix.submatrix_apply, id_eq]
  have hblk : (leadingBlock ((k₁ + j) * s) (Nat.mul_le_mul_right s (by omega : k₁ + j ≤ q))
      A).submatrix ej ej = Matrix.fromBlocks A₁₁ A₁₂' A₂₁' A₂₂' := by
    ext r c
    rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, leadingBlock_apply, A₁₁,
        Function.comp_apply, ej, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
      congr 1
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, leadingBlock_apply, A₁₂', A₁₂,
        id_eq, Function.comp_apply, ej, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply]
      congr 1
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, leadingBlock_apply, A₂₁', A₂₁,
        id_eq, Function.comp_apply, ej, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply]
      congr 1
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, leadingBlock_apply, A₂₂', A₂₂,
        Function.comp_apply, ej, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply]
      congr 1
  have hdet : (leadingBlock ((k₁ + j) * s) (Nat.mul_le_mul_right s (by omega : k₁ + j ≤ q)) A).det =
      A₁₁.det * (leadingBlock (j * s) (Nat.mul_le_mul_right s hj) S).det := by
    let _ : Invertible A₁₁ := Matrix.invertibleOfIsUnitDet A₁₁ (isUnit_iff_ne_zero.mpr hA₁₁_det)
    rw [← Matrix.det_submatrix_equiv_self ej, hblk, Matrix.det_fromBlocks₁₁ A₁₁ A₁₂' A₂₁' A₂₂',
      Matrix.invOf_eq_nonsing_inv A₁₁, hS_sub]
  intro hS0
  have hfull := hA (k₁ + j) (by omega)
  rw [hdet, hS0, mul_zero] at hfull
  exact hfull rfl

/-- Zero-pad a top `(k₁ * s) × s` block-column to `(q * s) × s`. -/
def padTopBlocks {R : Type*} [Zero R] {k₁ k₂ q s : ℕ} (_h : k₁ + k₂ = q)
    (X : Matrix (Fin (k₁ * s)) (Fin s) R) : Matrix (Fin (q * s)) (Fin s) R :=
  blockColOf fun i => if hi : i.1 < k₁ then toBlockCol X ⟨i.1, hi⟩ else 0

/-- Zero-pad a bottom `(k₂ * s) × s` block-column to `(q * s) × s`. -/
def padBotBlocks {R : Type*} [Zero R] {k₁ k₂ q s : ℕ} (h : k₁ + k₂ = q)
    (X : Matrix (Fin (k₂ * s)) (Fin s) R) : Matrix (Fin (q * s)) (Fin s) R :=
  blockColOf fun i => if hi : k₁ ≤ i.1 then toBlockCol X ⟨i.1 - k₁, by have := i.2; omega⟩ else 0

/-- Slice the top `k₁` blocks of a `(q * s) × s` block-column. -/
def sliceTopBlocks {R : Type*} {k₁ k₂ q s : ℕ} (h : k₁ + k₂ = q)
    (Y : Matrix (Fin (q * s)) (Fin s) R) : Matrix (Fin (k₁ * s)) (Fin s) R :=
  blockColOf fun i => toBlockCol Y ⟨i.1, by omega⟩

/-- Slice the bottom `k₂` blocks of a `(q * s) × s` block-column. -/
def sliceBotBlocks {R : Type*} {k₁ k₂ q s : ℕ} (h : k₁ + k₂ = q)
    (Y : Matrix (Fin (q * s)) (Fin s) R) : Matrix (Fin (k₂ * s)) (Fin s) R :=
  blockColOf fun i => toBlockCol Y ⟨k₁ + i.1, by omega⟩

/-- Stack top `(k₁ * s) × s` and bottom `(k₂ * s) × s` block-columns into `(q * s) × s`. -/
def stackBlocks {R : Type*} {k₁ k₂ q s : ℕ} (h : k₁ + k₂ = q)
    (Y₁ : Matrix (Fin (k₁ * s)) (Fin s) R) (Y₂ : Matrix (Fin (k₂ * s)) (Fin s) R) :
    Matrix (Fin (q * s)) (Fin s) R :=
  blockColOf fun i =>
    if hi : i.1 < k₁ then toBlockCol Y₁ ⟨i.1, hi⟩
    else toBlockCol Y₂ ⟨i.1 - k₁, by have := i.2; omega⟩

/-- Zero-cost block down-shift `Z_{0, q} * X`. -/
def shiftDownCol {R : Type*} [Zero R] {q s : ℕ}
    (X : Matrix (Fin (q * s)) (Fin s) R) : Matrix (Fin (q * s)) (Fin s) R :=
  blockColOf fun i => if hi : 1 ≤ i.1 then toBlockCol X ⟨i.1 - 1, by omega⟩ else 0

/-- Zero-cost block up-shift `Z_{0, q}ᵀ * X`. -/
def shiftUpCol {R : Type*} [Zero R] {q s : ℕ}
    (X : Matrix (Fin (q * s)) (Fin s) R) : Matrix (Fin (q * s)) (Fin s) R :=
  blockColOf fun i => if hi : i.1 + 1 < q then toBlockCol X ⟨i.1 + 1, hi⟩ else 0

/-- `shiftDownCol X` equals `blockShift q s * X`. -/
theorem shiftDownCol_eq {R : Type*} [Semiring R] {q s : ℕ}
    (X : Matrix (Fin (q * s)) (Fin s) R) :
    shiftDownCol X = blockShift q s * X := by
  conv_rhs => rw [← blockColOf_toBlockCol X]
  rw [blockShift_eq_blockMatrixOf, blockMatrixOf_mul_blockColOf, shiftDownCol]
  congr 1; funext i
  by_cases hi : 1 ≤ i.1
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · rw [ite_eq_left (by dsimp only; omega)]; simp
    · intro j _ hj
      have hne : i.1 ≠ j.1 + 1 := fun h => hj (Fin.ext (by dsimp only; omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hi]
    exact (Finset.sum_eq_zero fun j _ => by simp [show i.1 ≠ j.1 + 1 by omega]).symm

/-- `shiftUpCol X` equals `(blockShift q s)ᵀ * X`. -/
theorem shiftUpCol_eq {R : Type*} [Semiring R] {q s : ℕ}
    (X : Matrix (Fin (q * s)) (Fin s) R) :
    shiftUpCol X = (blockShift q s)ᵀ * X := by
  have hT : (blockShift (R := R) q s)ᵀ =
      blockMatrixOf fun i j => if j.1 = i.1 + 1 then 1 else 0 := by
    apply blockMatrixOf_ext; intro i j
    rw [blockEntry_transpose, blockShift_eq_blockMatrixOf, blockEntry_blockMatrixOf,
      blockEntry_blockMatrixOf]
    split_ifs <;> simp
  conv_rhs => rw [hT, ← blockColOf_toBlockCol X]
  rw [blockMatrixOf_mul_blockColOf, shiftUpCol]
  congr 1; funext i
  by_cases hi : i.1 + 1 < q
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
    · simp
    · intro j _ hj
      have hne : j.1 ≠ i.1 + 1 := fun h => hj (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hi]
    exact (Finset.sum_eq_zero fun j _ => by
      have hne : j.1 ≠ i.1 + 1 := by have := j.2; omega
      simp [hne]).symm

private theorem sliceTopBlocks_eq_submatrix {R : Type*} {k₁ k₂ q s : ℕ} (h : k₁ + k₂ = q)
    (Y : Matrix (Fin (q * s)) (Fin s) R) :
    sliceTopBlocks h Y = Y.submatrix (blockSplitEquiv h s ∘ Sum.inl) id := by
  ext r c
  obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective r
  simp only [sliceTopBlocks, blockColOf_apply, toBlockCol_apply, Matrix.submatrix_apply,
    Function.comp_apply, id_eq, blockSplitEquiv_inl_blockIdx]

private theorem sliceBotBlocks_eq_submatrix {R : Type*} {k₁ k₂ q s : ℕ} (h : k₁ + k₂ = q)
    (Y : Matrix (Fin (q * s)) (Fin s) R) :
    sliceBotBlocks h Y = Y.submatrix (blockSplitEquiv h s ∘ Sum.inr) id := by
  ext r c
  obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective r
  simp only [sliceBotBlocks, blockColOf_apply, toBlockCol_apply, Matrix.submatrix_apply,
    Function.comp_apply, id_eq, blockSplitEquiv_inr_blockIdx]

private theorem padTopBlocks_submatrix {R : Type*} [Zero R] {k₁ k₂ q s : ℕ} (h : k₁ + k₂ = q)
    (X : Matrix (Fin (k₁ * s)) (Fin s) R) :
    (padTopBlocks h X).submatrix (blockSplitEquiv h s) id =
      Matrix.of (Sum.elim (fun r c => X r c) (fun _ _ => 0)) := by
  ext r c
  rcases r with r₁ | r₂
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective r₁
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inl,
      blockSplitEquiv_inl_blockIdx, padTopBlocks, blockColOf_apply, dite_eq_left i.2,
      toBlockCol_apply]
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective r₂
    have hnot : ¬ k₁ + i.1 < k₁ := by omega
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inr,
      blockSplitEquiv_inr_blockIdx, padTopBlocks, blockColOf_apply, dite_eq_right hnot,
      Matrix.zero_apply]

private theorem padBotBlocks_submatrix {R : Type*} [Zero R] {k₁ k₂ q s : ℕ} (h : k₁ + k₂ = q)
    (X : Matrix (Fin (k₂ * s)) (Fin s) R) :
    (padBotBlocks h X).submatrix (blockSplitEquiv h s) id =
      Matrix.of (Sum.elim (fun _ _ => 0) (fun r c => X r c)) := by
  ext r c
  rcases r with r₁ | r₂
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective r₁
    have hnot : ¬ k₁ ≤ i.1 := by have := i.2; omega
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inl,
      blockSplitEquiv_inl_blockIdx, padBotBlocks, blockColOf_apply, dite_eq_right hnot,
      Matrix.zero_apply]
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective r₂
    have hge : k₁ ≤ k₁ + i.1 := by omega
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inr,
      blockSplitEquiv_inr_blockIdx, padBotBlocks, blockColOf_apply, dite_eq_left hge,
      toBlockCol_apply]
    congr 1; congr 1; apply Prod.ext
    · exact Fin.ext (by dsimp only; omega)
    · rfl

private theorem stackBlocks_submatrix {R : Type*} {k₁ k₂ q s : ℕ} (h : k₁ + k₂ = q)
    (Y₁ : Matrix (Fin (k₁ * s)) (Fin s) R) (Y₂ : Matrix (Fin (k₂ * s)) (Fin s) R) :
    (stackBlocks h Y₁ Y₂).submatrix (blockSplitEquiv h s) id =
      Matrix.of (Sum.elim (fun r c => Y₁ r c) (fun r c => Y₂ r c)) := by
  ext r c
  rcases r with r₁ | r₂
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective r₁
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inl,
      blockSplitEquiv_inl_blockIdx, stackBlocks, blockColOf_apply, dite_eq_left i.2,
      toBlockCol_apply]
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective r₂
    have hnot : ¬ k₁ + i.1 < k₁ := by omega
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inr,
      blockSplitEquiv_inr_blockIdx, stackBlocks, blockColOf_apply, dite_eq_right hnot,
      toBlockCol_apply]
    congr 1; congr 1; apply Prod.ext
    · exact Fin.ext (by dsimp only; omega)
    · rfl

private theorem slice_mul_pad_identities {R : Type*} [Semiring R] {k₁ k₂ q s : ℕ} (h : k₁ + k₂ = q)
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) :
    let e := blockSplitEquiv h s
    (∀ X, sliceTopBlocks h (A * padTopBlocks h X) =
      A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) * X) ∧
    (∀ X, sliceTopBlocks h (A * padBotBlocks h X) =
      A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) * X) ∧
    (∀ X, sliceBotBlocks h (A * padTopBlocks h X) =
      A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) * X) ∧
    (∀ X, sliceBotBlocks h (A * padBotBlocks h X) =
      A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) * X) := by
  intro e
  refine ⟨fun X => ?_, fun X => ?_, fun X => ?_, fun X => ?_⟩
  · rw [sliceTopBlocks_eq_submatrix]
    ext r c
    simp only [Matrix.submatrix_apply, Function.comp_apply, id_eq, Matrix.mul_apply]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hbot : (∑ x : Fin (k₂ * s), A (e (Sum.inl r)) (e (Sum.inr x)) *
        padTopBlocks h X (e (Sum.inr x)) c) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx := congrFun (congrFun (padTopBlocks_submatrix h X) (Sum.inr x)) c
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inr] at hx
      rw [hx, mul_zero]
    rw [hbot, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := congrFun (congrFun (padTopBlocks_submatrix h X) (Sum.inl x)) c
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inl] at hx
    rw [hx]
  · rw [sliceTopBlocks_eq_submatrix]
    ext r c
    simp only [Matrix.submatrix_apply, Function.comp_apply, id_eq, Matrix.mul_apply]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have htop : (∑ x : Fin (k₁ * s), A (e (Sum.inl r)) (e (Sum.inl x)) *
        padBotBlocks h X (e (Sum.inl x)) c) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx := congrFun (congrFun (padBotBlocks_submatrix h X) (Sum.inl x)) c
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inl] at hx
      rw [hx, mul_zero]
    rw [htop, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := congrFun (congrFun (padBotBlocks_submatrix h X) (Sum.inr x)) c
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inr] at hx
    rw [hx]
  · rw [sliceBotBlocks_eq_submatrix]
    ext r c
    simp only [Matrix.submatrix_apply, Function.comp_apply, id_eq, Matrix.mul_apply]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hbot : (∑ x : Fin (k₂ * s), A (e (Sum.inr r)) (e (Sum.inr x)) *
        padTopBlocks h X (e (Sum.inr x)) c) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx := congrFun (congrFun (padTopBlocks_submatrix h X) (Sum.inr x)) c
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inr] at hx
      rw [hx, mul_zero]
    rw [hbot, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := congrFun (congrFun (padTopBlocks_submatrix h X) (Sum.inl x)) c
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inl] at hx
    rw [hx]
  · rw [sliceBotBlocks_eq_submatrix]
    ext r c
    simp only [Matrix.submatrix_apply, Function.comp_apply, id_eq, Matrix.mul_apply]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have htop : (∑ x : Fin (k₁ * s), A (e (Sum.inr r)) (e (Sum.inl x)) *
        padBotBlocks h X (e (Sum.inl x)) c) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx := congrFun (congrFun (padBotBlocks_submatrix h X) (Sum.inl x)) c
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inl] at hx
      rw [hx, mul_zero]
    rw [htop, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := congrFun (congrFun (padBotBlocks_submatrix h X) (Sum.inr x)) c
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inr] at hx
    rw [hx]

/-! ### Block-LDU inverse application and displacement generator builders -/

/-- Apply `A⁻¹` to a `(q * s) × s` block-column `V` using block LDU from `A₁₁⁻¹` and `S⁻¹`. -/
noncomputable def applyBlockLduInvM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {k₁ k₂ q s α : ℕ} (h : k₁ + k₂ = q)
    (g : DispGen q s α F) (g₁₁Inv : DispGen k₁ s (α + 1) F) (gSInv : DispGen k₂ s (α + 2) F)
    (V : Matrix (Fin (q * s)) (Fin s) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin (q * s)) (Fin s) F) := do
  let V₁ := sliceTopBlocks h V
  let V₂ := sliceBotBlocks h V
  let u₁ ← applyDispMinusM hmm g₁₁Inv V₁
  let Au₁ ← applyDispPlusM hmm g (padTopBlocks h u₁)
  let r₂ ← matSubM V₂ (sliceBotBlocks h Au₁)
  let y₂ ← applyDispMinusM hmm gSInv r₂
  let Ay₂ ← applyDispPlusM hmm g (padBotBlocks h y₂)
  let w₁ ← applyDispMinusM hmm g₁₁Inv (sliceTopBlocks h Ay₂)
  let y₁ ← matSubM u₁ w₁
  pure (stackBlocks h y₁ y₂)

/-- Apply `(A⁻¹)ᵀ` to a `(q * s) × s` block-column `V` using transposed block LDU. -/
noncomputable def applyBlockLduInvTM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {k₁ k₂ q s α : ℕ} (h : k₁ + k₂ = q)
    (g : DispGen q s α F) (g₁₁Inv : DispGen k₁ s (α + 1) F) (gSInv : DispGen k₂ s (α + 2) F)
    (V : Matrix (Fin (q * s)) (Fin s) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin (q * s)) (Fin s) F) := do
  let V₁ := sliceTopBlocks h V
  let V₂ := sliceBotBlocks h V
  let u₁ ← applyDispMinusM hmm g₁₁Inv.transpose V₁
  let ATu₁ ← applyDispPlusM hmm g.transpose (padTopBlocks h u₁)
  let r₂ ← matSubM V₂ (sliceBotBlocks h ATu₁)
  let y₂ ← applyDispMinusM hmm gSInv.transpose r₂
  let ATy₂ ← applyDispPlusM hmm g.transpose (padBotBlocks h y₂)
  let w₁ ← applyDispMinusM hmm g₁₁Inv.transpose (sliceTopBlocks h ATy₂)
  let y₁ ← matSubM u₁ w₁
  pure (stackBlocks h y₁ y₂)

/-- Build the width-`(α + 1)` `dispPlus` generator of the Schur complement
`S = A₂₂ - A₂₁ A₁₁⁻¹ A₁₂` in `FreeM (FieldOpQuery F)`. -/
noncomputable def buildSchurDispGenM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {k₁ k₂ q s α : ℕ} (h : k₁ + k₂ = q)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (g : DispGen q s α F) (g₁₁Inv : DispGen k₁ s (α + 1) F) :
    FreeM (FieldOpQuery F) (DispGen k₂ s (α + 1) F) := do
  let e0₁ : Matrix (Fin (k₁ * s)) (Fin s) F := blockUnitCol ⟨0, hk₁⟩
  let eL₁ : Matrix (Fin (k₁ * s)) (Fin s) F := blockUnitCol ⟨k₁ - 1, by omega⟩
  let e0₂ : Matrix (Fin (k₂ * s)) (Fin s) F := blockUnitCol ⟨0, hk₂⟩
  let t0 ← applyDispMinusM hmm g₁₁Inv.transpose e0₁
  let t0A ← applyDispPlusM hmm g.transpose (padTopBlocks h t0)
  let e0X1T := sliceBotBlocks h t0A
  let tL ← applyDispMinusM hmm g₁₁Inv.transpose eL₁
  let tLA ← applyDispPlusM hmm g.transpose (padTopBlocks h tL)
  let eLX1T := sliceBotBlocks h tLA
  let Gmain ← seqFinM fun l : Fin α => do
    let G1l : Matrix (Fin (k₁ * s)) (Fin s) F := blockColOf fun i => g.G l ⟨i.1, by omega⟩
    let G2l : Matrix (Fin (k₂ * s)) (Fin s) F := blockColOf fun i => g.G l ⟨k₁ + i.1, by omega⟩
    let u ← applyDispMinusM hmm g₁₁Inv G1l
    let Au ← applyDispPlusM hmm g (padTopBlocks h u)
    let diff ← matSubM G2l (sliceBotBlocks h Au)
    pure (toBlockCol diff)
  let Hmain ← seqFinM fun l : Fin α => do
    let H1lT : Matrix (Fin (k₁ * s)) (Fin s) F := blockColOf fun i => (g.H l ⟨i.1, by omega⟩)ᵀ
    let H2lT : Matrix (Fin (k₂ * s)) (Fin s) F := blockColOf fun i => (g.H l ⟨k₁ + i.1, by omega⟩)ᵀ
    let zH1T := shiftUpCol H1lT
    let u ← applyDispMinusM hmm g₁₁Inv.transpose zH1T
    let Au ← applyDispPlusM hmm g.transpose (padTopBlocks h u)
    let termZ := shiftDownCol (sliceBotBlocks h Au)
    let c0 := (g.H l ⟨0, by omega⟩)ᵀ
    let term0Blocks ← seqFinM fun j : Fin k₂ => matMulFastM hmm (toBlockCol e0X1T j) c0
    let d1 ← matSubM H2lT (blockColOf term0Blocks)
    let d2 ← matSubM d1 termZ
    pure fun j : Fin k₂ => (toBlockCol d2 j)ᵀ
  let AeL ← applyDispPlusM hmm g (padTopBlocks h eL₁)
  let A11eL := sliceTopBlocks h AeL
  let A21eL := sliceBotBlocks h AeL
  let uL ← applyDispMinusM hmm g₁₁Inv (shiftDownCol A11eL)
  let AuL ← applyDispPlusM hmm g (padTopBlocks h uL)
  let ell1 ← matSubM (shiftDownCol A21eL) (sliceBotBlocks h AuL)
  let cornerBlock : Matrix (Fin (k₂ * s)) (Fin s) F :=
    blockColOf fun i => if i = ⟨0, hk₂⟩ then toBlockCol A11eL ⟨k₁ - 1, by omega⟩ else 0
  let ell ← matAddM ell1 cornerBlock
  let rRowT ← matAddM e0₂ (shiftDownCol eLX1T)
  pure
    { G := fun l => if hl : l.1 < α then Gmain ⟨l.1, hl⟩ else toBlockCol ell
      H := fun l =>
        if hl : l.1 < α then Hmain ⟨l.1, hl⟩
        else fun j => (toBlockCol rRowT j)ᵀ }

/-- Build the compressed width-`(α + 1)` `dispMinus` generator of `A⁻¹` using `applyBlockLduInvM`
and `applyBlockLduInvTM`. -/
noncomputable def buildInvDispGenM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {k₁ k₂ q s α : ℕ} (h : k₁ + k₂ = q) (hq : 1 ≤ q)
    (g : DispGen q s α F) (g₁₁Inv : DispGen k₁ s (α + 1) F) (gSInv : DispGen k₂ s (α + 2) F) :
    FreeM (FieldOpQuery F) (DispGen q s (α + 1) F) := do
  let eL : Matrix (Fin (q * s)) (Fin s) F := blockUnitCol ⟨q - 1, by omega⟩
  let Gmain ← seqFinM fun l : Fin α => do
    let v ← applyBlockLduInvM hmm h g g₁₁Inv gSInv (shiftUpCol (blockColOf (g.G l)))
    pure (toBlockCol v)
  let Hmain ← seqFinM fun l : Fin α => do
    let w ← applyBlockLduInvTM hmm h g g₁₁Inv gSInv (blockColOf fun j => (g.H l j)ᵀ)
    let wz := shiftUpCol w
    pure fun j : Fin q => (toBlockCol wz j)ᵀ
  let Glast ← applyBlockLduInvM hmm h g g₁₁Inv gSInv eL
  let ATeL ← applyDispPlusM hmm g.transpose eL
  let wLast ← applyBlockLduInvTM hmm h g g₁₁Inv gSInv (shiftDownCol ATeL)
  let HlastT ← matSubM eL (shiftUpCol wLast)
  pure
    { G := fun l => if hl : l.1 < α then Gmain ⟨l.1, hl⟩ else toBlockCol Glast
      H := fun l =>
        if hl : l.1 < α then Hmain ⟨l.1, hl⟩
        else fun j => (toBlockCol HlastT j)ᵀ }

/-! ### Exact evaluation of the block-LDU and generator builders -/

/-- Exact evaluation of `applyBlockLduInvM`: computes `A⁻¹ * V`. -/
theorem eval_applyBlockLduInvM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {k₁ k₂ q s α : ℕ} (h : k₁ + k₂ = q)
    (A : Matrix (Fin (q * s)) (Fin (q * s)) F) (hA : IsUnit A)
    (g : DispGen q s α F) (hg : dispPlus A = dispOuter g)
    (g₁₁Inv : DispGen k₁ s (α + 1) F) (gSInv : DispGen k₂ s (α + 2) F)
    (hA₁₁ : IsUnit (A.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl)))
    (hg₁₁ : dispMinus (A.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl))⁻¹ = dispOuter g₁₁Inv)
    (hS : IsUnit (A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inr) -
      A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inl) *
        (A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹ *
        A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inr)))
    (hgS : dispMinus (A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inr) -
      A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inl) *
        (A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹ *
        A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inr))⁻¹ =
      dispOuter gSInv)
    (V : Matrix (Fin (q * s)) (Fin s) F) :
    (applyBlockLduInvM hmm h g g₁₁Inv gSInv V).eval fieldOpOracle = A⁻¹ * V := by
  let e := blockSplitEquiv h s
  let A₁₁ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let A₁₂ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let A₂₁ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  let A₂₂ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  let S := A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂
  have hmatA : matOfDispPlus g = A := matOfDispPlus_eq_of_dispPlus A g hg
  have hmat11 : matOfDispMinus g₁₁Inv = A₁₁⁻¹ := matOfDispMinus_eq_of_dispMinus A₁₁⁻¹ g₁₁Inv hg₁₁
  have hmatS : matOfDispMinus gSInv = S⁻¹ := matOfDispMinus_eq_of_dispMinus S⁻¹ gSInv hgS
  obtain ⟨_, hA12_mul, hA21_mul, _⟩ := slice_mul_pad_identities h A
  simp only [applyBlockLduInvM, eval_bind, eval_applyDispMinusM, eval_applyDispPlusM, eval_matSubM,
    eval_pure, hmatA, hmat11, hmatS, hA12_mul, hA21_mul]
  let V₁ := sliceTopBlocks h V
  let V₂ := sliceBotBlocks h V
  let y₂ := S⁻¹ * (V₂ - A₂₁ * (A₁₁⁻¹ * V₁))
  let y₁ := A₁₁⁻¹ * V₁ - A₁₁⁻¹ * (A₁₂ * y₂)
  have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hA11_inv : A₁₁ * A₁₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A₁₁ ((Matrix.isUnit_iff_isUnit_det A₁₁).mp hA₁₁)
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hmul_eq : A * stackBlocks h y₁ y₂ = V := by
    have h1 : A₁₁ * y₁ + A₁₂ * y₂ = V₁ := by
      simp only [y₁, Matrix.mul_sub, ← Matrix.mul_assoc, hA11_inv, Matrix.one_mul, sub_add_cancel]
    have h2 : A₂₁ * y₁ + A₂₂ * y₂ = V₂ := by
      calc A₂₁ * y₁ + A₂₂ * y₂
          = A₂₁ * (A₁₁⁻¹ * V₁) + S * y₂ := by
              simp only [y₁, S, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
        _ = A₂₁ * (A₁₁⁻¹ * V₁) + (V₂ - A₂₁ * (A₁₁⁻¹ * V₁)) := by
              simp only [y₂, ← Matrix.mul_assoc, hS_inv, Matrix.one_mul]
        _ = V₂ := by abel
    have hV_sub :
        V.submatrix e id = Matrix.of (Sum.elim (fun r c => V₁ r c) (fun r c => V₂ r c)) := by
      ext r c
      rcases r with r₁ | r₂
      · simp [V₁, sliceTopBlocks_eq_submatrix, e]
      · simp [V₂, sliceBotBlocks_eq_submatrix, e]
    have hsub : (A * stackBlocks h y₁ y₂).submatrix e id = V.submatrix e id := by
      ext r c
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      rw [← e.sum_comp, Fintype.sum_sum_type]
      have hstack := stackBlocks_submatrix h y₁ y₂
      have hinl : ∀ x, stackBlocks h y₁ y₂ (e (Sum.inl x)) c = y₁ x c := fun x => by
        simpa [e] using congrFun (congrFun hstack (Sum.inl x)) c
      have hinr : ∀ x, stackBlocks h y₁ y₂ (e (Sum.inr x)) c = y₂ x c := fun x => by
        simpa [e] using congrFun (congrFun hstack (Sum.inr x)) c
      simp only [hinl, hinr]
      rcases r with r₁ | r₂
      · have := congrFun (congrFun h1 r₁) c
        have hV := congrFun (congrFun hV_sub (Sum.inl r₁)) c
        simpa [Matrix.add_apply, Matrix.mul_apply, A₁₁, A₁₂] using this.trans hV.symm
      · have := congrFun (congrFun h2 r₂) c
        have hV := congrFun (congrFun hV_sub (Sum.inr r₂)) c
        simpa [Matrix.add_apply, Matrix.mul_apply, A₂₁, A₂₂] using this.trans hV.symm
    ext r c
    have := congrFun (congrFun hsub (e.symm r)) c
    simpa [Matrix.submatrix_apply] using this
  calc stackBlocks h y₁ y₂
      = (A⁻¹ * A) * stackBlocks h y₁ y₂ := by rw [hAA, Matrix.one_mul]
    _ = A⁻¹ * (A * stackBlocks h y₁ y₂) := Matrix.mul_assoc _ _ _
    _ = A⁻¹ * V := by rw [hmul_eq]

/-- Exact evaluation of `applyBlockLduInvTM`: computes `(A⁻¹)ᵀ * V`. -/
theorem eval_applyBlockLduInvTM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {k₁ k₂ q s α : ℕ} (h : k₁ + k₂ = q)
    (A : Matrix (Fin (q * s)) (Fin (q * s)) F) (hA : IsUnit A)
    (g : DispGen q s α F) (hg : dispPlus A = dispOuter g)
    (g₁₁Inv : DispGen k₁ s (α + 1) F) (gSInv : DispGen k₂ s (α + 2) F)
    (hA₁₁ : IsUnit (A.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl)))
    (hg₁₁ : dispMinus (A.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl))⁻¹ = dispOuter g₁₁Inv)
    (hS : IsUnit (A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inr) -
      A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inl) *
        (A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹ *
        A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inr)))
    (hgS : dispMinus (A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inr) -
      A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inl) *
        (A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹ *
        A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inr))⁻¹ =
      dispOuter gSInv)
    (V : Matrix (Fin (q * s)) (Fin s) F) :
    (applyBlockLduInvTM hmm h g g₁₁Inv gSInv V).eval fieldOpOracle = (A⁻¹)ᵀ * V := by
  have inv_transpose : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) F), IsUnit M → (Mᵀ)⁻¹ = (M⁻¹)ᵀ := by
    intro n M hM
    have hMT : IsUnit Mᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢; simpa only [Matrix.det_transpose] using hM
    have hMM' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
    have hMT_inv : Mᵀ * (Mᵀ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Mᵀ ((Matrix.isUnit_iff_isUnit_det Mᵀ).mp hMT)
    calc (Mᵀ)⁻¹ = (M⁻¹)ᵀ * Mᵀ * (Mᵀ)⁻¹ := by
            rw [← Matrix.transpose_mul, hMM', Matrix.transpose_one, Matrix.one_mul]
      _ = (M⁻¹)ᵀ * (Mᵀ * (Mᵀ)⁻¹) := Matrix.mul_assoc _ _ _
      _ = (M⁻¹)ᵀ := by rw [hMT_inv, Matrix.mul_one]
  have hAT : IsUnit Aᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢; simpa only [Matrix.det_transpose] using hA
  have hinvT : (Aᵀ)⁻¹ = (A⁻¹)ᵀ := inv_transpose A hA
  have hgT : dispPlus Aᵀ = dispOuter g.transpose := by
    rw [dispPlus_transpose, hg, dispOuter_transpose]
  have hA11T : IsUnit (Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl)) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hA₁₁ ⊢
    have : Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl) =
        (A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))ᵀ := rfl
    rw [this, Matrix.det_transpose]; exact hA₁₁
  have hinv11T : (Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl))⁻¹ =
      ((A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹)ᵀ :=
    inv_transpose _ hA₁₁
  have hg11T : dispMinus (Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl))⁻¹ = dispOuter g₁₁Inv.transpose := by
    rw [hinv11T, dispMinus_transpose, hg₁₁, dispOuter_transpose]
  have hST_eq : Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inr) -
      Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inl) *
        (Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹ *
        Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inr) =
      (A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inr) -
        A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inl) *
          (A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹ *
          A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inr))ᵀ := by
    rw [hinv11T]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc]
    rfl
  have hST : IsUnit (Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inr) -
      Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inl) *
        (Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹ *
        Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inr)) := by
    rw [hST_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hgST : dispMinus (Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inr)
      (blockSplitEquiv h s ∘ Sum.inr) -
      Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inl) *
        (Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹ *
        Aᵀ.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inr))⁻¹ =
      dispOuter gSInv.transpose := by
    rw [hST_eq, inv_transpose _ hS, dispMinus_transpose, hgS, dispOuter_transpose]
  have heval := eval_applyBlockLduInvM hmm h Aᵀ hAT g.transpose hgT g₁₁Inv.transpose
    gSInv.transpose hA11T hg11T hST hgST V
  rw [hinvT] at heval
  exact heval

/-- Exact evaluation of `buildSchurDispGenM`: returns an exact `dispPlus` generator of `S`. -/
theorem eval_buildSchurDispGenM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {k₁ k₂ q s α : ℕ} (h : k₁ + k₂ = q)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (A : Matrix (Fin (q * s)) (Fin (q * s)) F) (g : DispGen q s α F)
    (hg : dispPlus A = dispOuter g)
    (hA₁₁ : IsUnit (A.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl)))
    (g₁₁Inv : DispGen k₁ s (α + 1) F)
    (hg₁₁ : dispMinus (A.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl))⁻¹ = dispOuter g₁₁Inv) :
    let e := blockSplitEquiv h s
    let S := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) -
      A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) *
        (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))⁻¹ *
        A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
    dispPlus S = dispOuter ((buildSchurDispGenM hmm h hk₁ hk₂ g g₁₁Inv).eval fieldOpOracle) := by
  intro e S
  let A₁₁ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let A₁₂ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let A₂₁ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  have hmatA : matOfDispPlus g = A := matOfDispPlus_eq_of_dispPlus A g hg
  have hmatAT : matOfDispPlus g.transpose = Aᵀ := by
    apply matOfDispPlus_eq_of_dispPlus; rw [dispPlus_transpose, hg, dispOuter_transpose]
  have hmat11 : matOfDispMinus g₁₁Inv = A₁₁⁻¹ := matOfDispMinus_eq_of_dispMinus A₁₁⁻¹ g₁₁Inv hg₁₁
  have hmat11T : matOfDispMinus g₁₁Inv.transpose = (A₁₁⁻¹)ᵀ := by
    apply matOfDispMinus_eq_of_dispMinus; rw [dispMinus_transpose, hg₁₁, dispOuter_transpose]
  obtain ⟨hA11_mul, _, hA21_mul, _⟩ := slice_mul_pad_identities h A
  obtain ⟨_, _, hAT21_mul, _⟩ := slice_mul_pad_identities h Aᵀ
  have hAT21_eq : Aᵀ.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) = A₁₂ᵀ := rfl
  have hschur := dispPlus_schur_eq h hk₁ hk₂ A g hg hA₁₁
  dsimp only at hschur
  rw [hschur]
  congr 1
  simp only [buildSchurDispGenM, eval_bind, eval_applyDispMinusM, eval_applyDispPlusM,
    eval_seqFinM, eval_matSubM, eval_matAddM, eval_matMulFastM, eval_pure,
    hmatA, hmatAT, hmat11, hmat11T, hA11_mul, hA21_mul, hAT21_mul,
    shiftDownCol_eq, shiftUpCol_eq]
  apply DispGen.ext
  · funext l
    by_cases hl : l.1 < α
    · simp only [dite_eq_left hl]
      congr 1; dsimp only [A₁₁, A₂₁, e]; simp only [Matrix.mul_assoc]
    · simp only [dite_eq_right hl]
      congr 1
      have hcorner : blockColOf (fun i : Fin k₂ =>
          if i = ⟨0, hk₂⟩ then
            toBlockCol (A₁₁ * blockUnitCol ⟨k₁ - 1, by omega⟩) ⟨k₁ - 1, by omega⟩
          else 0) =
          blockUnitCol ⟨0, hk₂⟩ * ((blockUnitCol ⟨k₁ - 1, by omega⟩)ᵀ *
            (A₁₁ * blockUnitCol ⟨k₁ - 1, by omega⟩)) := by
        ext r c
        obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective r
        simp only [blockColOf_apply, Matrix.mul_apply, blockUnitCol_eq_blockColOf]
        by_cases hi : i = ⟨0, hk₂⟩
        · simp only [ite_eq_left hi, Matrix.one_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true, toBlockCol_apply, Matrix.transpose_apply]
          rw [← (blockIdxEquiv k₁ s).sum_comp, Fintype.sum_prod_type,
            Finset.sum_eq_single ⟨k₁ - 1, by omega⟩]
          · simp [blockColOf_apply, Matrix.one_apply, eq_comm, Matrix.mul_apply]
          · intro k _ hk; exact Finset.sum_eq_zero fun x _ => by simp [blockColOf_apply, hk]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · simp [hi]
      rw [hcorner]; dsimp only [A₁₁, A₂₁, e]; simp only [Matrix.mul_assoc]
  · funext l
    by_cases hl : l.1 < α
    · simp only [dite_eq_left hl]
      funext j
      congr 1
      have hterm0 : blockColOf (fun j' : Fin k₂ =>
          toBlockCol (A₁₂ᵀ * ((A₁₁⁻¹)ᵀ * blockUnitCol ⟨0, hk₁⟩)) j' *
            (g.H ⟨l.1, hl⟩ ⟨0, by omega⟩)ᵀ) =
          (((blockRowOf fun j' : Fin k₁ => g.H ⟨l.1, hl⟩ ⟨j'.1, by omega⟩) *
            blockUnitCol ⟨0, hk₁⟩) *
            ((blockUnitCol ⟨0, hk₁⟩)ᵀ * (A₁₁⁻¹ * A₁₂)))ᵀ := by
        have hH0 : (blockRowOf fun j' : Fin k₁ => g.H ⟨l.1, hl⟩ ⟨j'.1, by omega⟩) *
            blockUnitCol ⟨0, hk₁⟩ = g.H ⟨l.1, hl⟩ ⟨0, by omega⟩ := by
          ext a b
          simp only [Matrix.mul_apply, blockRowOf_entry, blockUnitCol_eq_blockColOf,
            blockColOf_entry]
          rw [← (blockIdxEquiv k₁ s).sum_comp, Fintype.sum_prod_type,
            Finset.sum_eq_single ⟨0, hk₁⟩]
          · simp [Matrix.one_apply]
          · intro k _ hk; exact Finset.sum_eq_zero fun x _ => by simp [hk]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        rw [hH0]
        ext r c
        obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective r
        simp only [blockColOf_apply, toBlockCol_apply, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_apply]
      have hH2 : blockColOf (fun i : Fin k₂ => (g.H ⟨l.1, hl⟩ ⟨k₁ + i.1, by omega⟩)ᵀ) =
          (blockRowOf fun i : Fin k₂ => g.H ⟨l.1, hl⟩ ⟨k₁ + i.1, by omega⟩)ᵀ := by
        ext r c; simp [blockColOf_entry, blockRowOf_entry]
      have hH1 : blockColOf (fun i : Fin k₁ => (g.H ⟨l.1, hl⟩ ⟨i.1, by omega⟩)ᵀ) =
          (blockRowOf fun i : Fin k₁ => g.H ⟨l.1, hl⟩ ⟨i.1, by omega⟩)ᵀ := by
        ext r c; simp [blockColOf_entry, blockRowOf_entry]
      rw [hAT21_eq, hterm0, hH2, hH1]
      congr 1
      dsimp only [A₁₁, A₁₂, e]
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    · simp only [dite_eq_right hl]
      funext j
      congr 2
      rw [hAT21_eq]
      dsimp only [A₁₁, A₁₂, e]
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]

/-- `buildSchurDispGenM` depends on `g₁₁Inv` only through the matrices `matOfDispMinus g₁₁Inv`
and `matOfDispMinus g₁₁Inv.transpose`. -/
theorem eval_buildSchurDispGenM_indep {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {k₁ k₂ q s α : ℕ} (h : k₁ + k₂ = q)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (g : DispGen q s α F) (g1 g2 : DispGen k₁ s (α + 1) F)
    (hm : matOfDispMinus g1 = matOfDispMinus g2)
    (hmT : matOfDispMinus g1.transpose = matOfDispMinus g2.transpose) :
    (buildSchurDispGenM hmm h hk₁ hk₂ g g1).eval fieldOpOracle =
      (buildSchurDispGenM hmm h hk₁ hk₂ g g2).eval fieldOpOracle := by
  simp only [buildSchurDispGenM, eval_bind, eval_applyDispMinusM, eval_applyDispPlusM,
    eval_seqFinM, eval_matSubM, eval_matAddM, eval_matMulFastM, eval_pure, hm, hmT]

/-- Exact evaluation of `buildInvDispGenM`: returns an exact `dispMinus` generator of `A⁻¹`. -/
theorem eval_buildInvDispGenM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {k₁ k₂ q s α : ℕ} (h : k₁ + k₂ = q) (hq : 1 ≤ q)
    (A : Matrix (Fin (q * s)) (Fin (q * s)) F) (hA : IsUnit A)
    (g : DispGen q s α F) (hg : dispPlus A = dispOuter g)
    (g₁₁Inv : DispGen k₁ s (α + 1) F) (gSInv : DispGen k₂ s (α + 2) F)
    (hA₁₁ : IsUnit (A.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl)))
    (hg₁₁ : dispMinus (A.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl))⁻¹ = dispOuter g₁₁Inv)
    (hS : IsUnit (A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inr) -
      A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inl) *
        (A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹ *
        A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inr)))
    (hgS : dispMinus (A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inr) -
      A.submatrix (blockSplitEquiv h s ∘ Sum.inr) (blockSplitEquiv h s ∘ Sum.inl) *
        (A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inl))⁻¹ *
        A.submatrix (blockSplitEquiv h s ∘ Sum.inl) (blockSplitEquiv h s ∘ Sum.inr))⁻¹ =
      dispOuter gSInv) :
    dispMinus A⁻¹ =
      dispOuter ((buildInvDispGenM hmm h hq g g₁₁Inv gSInv).eval fieldOpOracle) := by
  have hinv := dispMinus_inv_eq hq A hA g hg
  dsimp only at hinv
  rw [hinv]
  congr 1
  have hmatAT : matOfDispPlus g.transpose = Aᵀ := by
    apply matOfDispPlus_eq_of_dispPlus; rw [dispPlus_transpose, hg, dispOuter_transpose]
  have hldu := fun V => eval_applyBlockLduInvM hmm h A hA g hg g₁₁Inv gSInv hA₁₁ hg₁₁ hS hgS V
  have hlduT := fun V => eval_applyBlockLduInvTM hmm h A hA g hg g₁₁Inv gSInv hA₁₁ hg₁₁ hS hgS V
  simp only [buildInvDispGenM, eval_bind, eval_seqFinM, eval_applyDispPlusM, eval_matSubM,
    eval_pure, hldu, hlduT, hmatAT, shiftUpCol_eq, shiftDownCol_eq]
  apply DispGen.ext
  · funext l
    by_cases hl : l.1 < α
    · simp only [dite_eq_left hl]; congr 1; simp only [Matrix.mul_assoc]
    · simp only [dite_eq_right hl]
  · funext l
    by_cases hl : l.1 < α
    · simp only [dite_eq_left hl]; funext j; congr 2
      have hH : blockColOf (fun j' : Fin q => (g.H ⟨l.1, hl⟩ j')ᵀ) =
          (blockRowOf (g.H ⟨l.1, hl⟩))ᵀ := by ext r c; simp [blockColOf_entry, blockRowOf_entry]
      rw [hH]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    · simp only [dite_eq_right hl]; funext j; congr 2
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]

/-! ### Field-operation cost bounds of the helpers -/

private theorem sq_le_c_mul_rpow_omega {ω c : ℝ} {s : ℕ} (hω : 2 ≤ ω) (hc : 1 ≤ c) (hs : 1 ≤ s) :
    ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hpow : (s : ℝ) ^ (2 : ℝ) ≤ (s : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hs1 hω
  rw [Real.rpow_two] at hpow
  have hnn : 0 ≤ (s : ℝ) ^ ω := by positivity
  push_cast; nlinarith

/-- Worst-case field-operation cost of `applyBlockLduInvM`. -/
theorem countQueries_applyBlockLduInvM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {k₁ k₂ q s α : ℕ}
    (h : k₁ + k₂ = q) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (g : DispGen q s α F) (g₁₁Inv : DispGen k₁ s (α + 1) F) (gSInv : DispGen k₂ s (α + 2) F)
    (V : Matrix (Fin (q * s)) (Fin s) F) :
    ((applyBlockLduInvM hmm h g g₁₁Inv gSInv V).countQueries fieldOpOracle : ℝ) ≤
      28832 * ((α + 2 : ℕ) : ℝ) * (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) := by
  have hsq : ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := sq_le_c_mul_rpow_omega hω hc hs
  have hlog_mono : ∀ m ≤ q, ((Nat.clog 2 (m + 2) + 1 : ℕ) : ℝ) ^ 3 ≤
      ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 := fun m hm => by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
  have hstep_disp : ∀ {m β : ℕ} (_hm : m ≤ q) (_hβ : β ≤ α + 2) (cv : ℝ),
      cv ≤ 2883 * (β : ℝ) * ((m + 1 : ℕ) : ℝ) * ((Nat.clog 2 (m + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) →
      cv ≤ 5766 * ((α + 2 : ℕ) : ℝ) * (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) := by
    intro m β hm hβ cv hcv
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * q)
    have hβR : (β : ℝ) ≤ ((α + 2 : ℕ) : ℝ) := by exact_mod_cast hβ
    have h1 := mul_le_mul hβR hm1 (by positivity) (by positivity)
    have h2 := mul_le_mul h1 (hlog_mono m hm) (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2883 * (c * (s : ℝ) ^ ω) by positivity)
    linarith
  have hdispP : ∀ (X : Matrix (Fin (q * s)) (Fin s) F),
      ((applyDispPlusM hmm g X).countQueries fieldOpOracle : ℝ) ≤
        5766 * ((α + 2 : ℕ) : ℝ) * (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
          (c * (s : ℝ) ^ ω) := fun X =>
    hstep_disp le_rfl (by omega) _ (countQueries_applyDispPlusM_le hmm hω hc hs g X)
  have hdispM1 : ∀ (X : Matrix (Fin (k₁ * s)) (Fin s) F),
      ((applyDispMinusM hmm g₁₁Inv X).countQueries fieldOpOracle : ℝ) ≤
        5766 * ((α + 2 : ℕ) : ℝ) * (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
          (c * (s : ℝ) ^ ω) := fun X =>
    hstep_disp (by omega) (by omega) _ (countQueries_applyDispMinusM_le hmm hω hc hs g₁₁Inv X)
  have hdispM2 : ∀ (X : Matrix (Fin (k₂ * s)) (Fin s) F),
      ((applyDispMinusM hmm gSInv X).countQueries fieldOpOracle : ℝ) ≤
        5766 * ((α + 2 : ℕ) : ℝ) * (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
          (c * (s : ℝ) ^ ω) := fun X =>
    hstep_disp (by omega) le_rfl _ (countQueries_applyDispMinusM_le hmm hω hc hs gSInv X)
  have hsubM : ∀ {n : ℕ} (X Y : Matrix (Fin n) (Fin s) F),
      ((matSubM X Y).countQueries fieldOpOracle : ℝ) = ((n * s : ℕ) : ℝ) :=
    fun X Y => by exact_mod_cast countQueries_matSubM X Y
  simp only [countQueries_eq_cost_one] at hdispP hdispM1 hdispM2 hsubM
  simp only [applyBlockLduInvM, countQueries_eq_cost_one, cost_bind, cost_pure, add_zero,
    Nat.cast_add, hsubM]
  have hc1 := hdispM1 (sliceTopBlocks h V)
  have hc2 := hdispP (padTopBlocks h ((applyDispMinusM hmm g₁₁Inv (sliceTopBlocks h V)).eval
    fieldOpOracle))
  have hc4 := hdispM2 ((matSubM (sliceBotBlocks h V) (sliceBotBlocks h
    ((applyDispPlusM hmm g (padTopBlocks h
      ((applyDispMinusM hmm g₁₁Inv (sliceTopBlocks h V)).eval fieldOpOracle))).eval
        fieldOpOracle))).eval fieldOpOracle)
  have hc5 := hdispP (padBotBlocks h ((applyDispMinusM hmm gSInv
    ((matSubM (sliceBotBlocks h V) (sliceBotBlocks h
      ((applyDispPlusM hmm g (padTopBlocks h
        ((applyDispMinusM hmm g₁₁Inv (sliceTopBlocks h V)).eval fieldOpOracle))).eval
          fieldOpOracle))).eval fieldOpOracle)).eval fieldOpOracle))
  have hc6 := hdispM1 (sliceTopBlocks h ((applyDispPlusM hmm g (padBotBlocks h
    ((applyDispMinusM hmm gSInv ((matSubM (sliceBotBlocks h V) (sliceBotBlocks h
      ((applyDispPlusM hmm g (padTopBlocks h
        ((applyDispMinusM hmm g₁₁Inv (sliceTopBlocks h V)).eval fieldOpOracle))).eval
          fieldOpOracle))).eval fieldOpOracle)).eval fieldOpOracle))).eval fieldOpOracle))
  have hsub_le : ((k₂ * s * s : ℕ) : ℝ) + ((k₁ * s * s : ℕ) : ℝ) ≤
      ((α + 2 : ℕ) : ℝ) * (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
    have hsum : ((k₂ * s * s : ℕ) : ℝ) + ((k₁ * s * s : ℕ) : ℝ) = (q : ℝ) * ((s * s : ℕ) : ℝ) := by
      have : k₂ * s * s + k₁ * s * s = q * (s * s) := by rw [← h]; ring
      exact_mod_cast this
    rw [hsum]
    have hlog1 : (1 : ℝ) ≤ ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
    have ha1 : (1 : ℝ) ≤ ((α + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ α + 2)
    have h1 : (q : ℝ) * ((s * s : ℕ) : ℝ) ≤ (q : ℝ) * (c * (s : ℝ) ^ ω) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : (1 : ℝ) ≤ ((α + 2 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 := by nlinarith
    have hnn : 0 ≤ (q : ℝ) * (c * (s : ℝ) ^ ω) := by positivity
    nlinarith
  push_cast at hc1 hc2 hc4 hc5 hc6 hsub_le ⊢
  linarith

/-- Worst-case field-operation cost of `applyBlockLduInvTM`. -/
theorem countQueries_applyBlockLduInvTM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {k₁ k₂ q s α : ℕ}
    (h : k₁ + k₂ = q) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (g : DispGen q s α F) (g₁₁Inv : DispGen k₁ s (α + 1) F) (gSInv : DispGen k₂ s (α + 2) F)
    (V : Matrix (Fin (q * s)) (Fin s) F) :
    ((applyBlockLduInvTM hmm h g g₁₁Inv gSInv V).countQueries fieldOpOracle : ℝ) ≤
      28832 * ((α + 2 : ℕ) : ℝ) * (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) :=
  countQueries_applyBlockLduInvM_le hmm hω hc h hq hs g.transpose g₁₁Inv.transpose
    gSInv.transpose V

/-- Worst-case field-operation cost of `buildSchurDispGenM`. -/
theorem countQueries_buildSchurDispGenM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {k₁ k₂ q s α : ℕ}
    (h : k₁ + k₂ = q) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hs : 1 ≤ s)
    (g : DispGen q s α F) (g₁₁Inv : DispGen k₁ s (α + 1) F) :
    ((buildSchurDispGenM hmm h hk₁ hk₂ g g₁₁Inv).countQueries fieldOpOracle : ℝ) ≤
      30000 * ((α + 2 : ℕ) : ℝ) ^ 2 * (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) := by
  have hsq : ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := sq_le_c_mul_rpow_omega hω hc hs
  have hlog1 : (1 : ℝ) ≤ ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
  set B := (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω)
  have hBnn : 0 ≤ B := by positivity
  have hdisp_le : ∀ {m β : ℕ} (_hm : m ≤ q) (_hβ : β ≤ α + 1) (cv : ℝ),
      cv ≤ 2883 * (β : ℝ) * ((m + 1 : ℕ) : ℝ) * ((Nat.clog 2 (m + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) →
      cv ≤ 5766 * ((α + 2 : ℕ) : ℝ) * B := by
    intro m β hm hβ cv hcv
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * q)
    have hβR : (β : ℝ) ≤ ((α + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : β ≤ α + 2)
    have hlogm : ((Nat.clog 2 (m + 2) + 1 : ℕ) : ℝ) ^ 3 ≤
        ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1) 3
    have h1 := mul_le_mul hβR hm1 (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hlogm (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2883 * (c * (s : ℝ) ^ ω) by positivity)
    dsimp only [B]; linarith
  have hdispP : ∀ (g' : DispGen q s α F) (X : Matrix (Fin (q * s)) (Fin s) F),
      ((applyDispPlusM hmm g' X).countQueries fieldOpOracle : ℝ) ≤
        5766 * ((α + 2 : ℕ) : ℝ) * B := fun g' X =>
    hdisp_le le_rfl (by omega) _ (countQueries_applyDispPlusM_le hmm hω hc hs g' X)
  have hdispM : ∀ (g' : DispGen k₁ s (α + 1) F) (X : Matrix (Fin (k₁ * s)) (Fin s) F),
      ((applyDispMinusM hmm g' X).countQueries fieldOpOracle : ℝ) ≤
        5766 * ((α + 2 : ℕ) : ℝ) * B := fun g' X =>
    hdisp_le (by omega) le_rfl _ (countQueries_applyDispMinusM_le hmm hω hc hs g' X)
  have hk2_ss : ((k₂ * s * s : ℕ) : ℝ) ≤ B := by
    have hk2R : (k₂ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : k₂ ≤ q)
    have h1 := mul_le_mul hk2R hsq (by positivity) (by positivity)
    have hcast : ((k₂ * s * s : ℕ) : ℝ) = (k₂ : ℝ) * ((s * s : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; dsimp only [B]; nlinarith [show 0 ≤ (q : ℝ) * (c * (s : ℝ) ^ ω) by positivity]
  have hk2_cs : ((k₂ : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) ≤ B := by
    have hk2R : (k₂ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : k₂ ≤ q)
    have h1 : (k₂ : ℝ) * (c * (s : ℝ) ^ ω) ≤ (q : ℝ) * (c * (s : ℝ) ^ ω) :=
      mul_le_mul_of_nonneg_right hk2R (by positivity)
    dsimp only [B]; nlinarith [show 0 ≤ (q : ℝ) * (c * (s : ℝ) ^ ω) by positivity]
  have hsubM : ∀ (X Y : Matrix (Fin (k₂ * s)) (Fin s) F),
      ((matSubM X Y).countQueries fieldOpOracle : ℝ) = ((k₂ * s * s : ℕ) : ℝ) :=
    fun X Y => by exact_mod_cast countQueries_matSubM X Y
  have haddM : ∀ (X Y : Matrix (Fin (k₂ * s)) (Fin s) F),
      ((matAddM X Y).countQueries fieldOpOracle : ℝ) = ((k₂ * s * s : ℕ) : ℝ) :=
    fun X Y => by exact_mod_cast countQueries_matAddM X Y
  simp only [countQueries_eq_cost_one] at hdispP hdispM hsubM haddM
  have hGm_step : ∀ (G1l : Matrix (Fin (k₁ * s)) (Fin s) F) (G2l : Matrix (Fin (k₂ * s)) (Fin s) F),
      (((applyDispMinusM hmm g₁₁Inv G1l).cost fieldOpOracle (fun _ => (1 : ℕ)) +
        ((applyDispPlusM hmm g (padTopBlocks h
          ((applyDispMinusM hmm g₁₁Inv G1l).eval fieldOpOracle))).cost fieldOpOracle
            (fun _ => (1 : ℕ)) +
         (matSubM G2l (sliceBotBlocks h ((applyDispPlusM hmm g (padTopBlocks h
           ((applyDispMinusM hmm g₁₁Inv G1l).eval fieldOpOracle))).eval fieldOpOracle))).cost
             fieldOpOracle (fun _ => (1 : ℕ))) : ℕ) : ℝ) ≤
        11533 * ((α + 2 : ℕ) : ℝ) * B := fun G1l G2l => by
    rw [Nat.cast_add, Nat.cast_add, hsubM]
    have h1 := hdispM g₁₁Inv G1l
    have h2 := hdispP g (padTopBlocks h ((applyDispMinusM hmm g₁₁Inv G1l).eval fieldOpOracle))
    have ha2 : (1 : ℝ) ≤ ((α + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ α + 2)
    nlinarith
  have hHm_step : ∀ (e0X1T H2lT : Matrix (Fin (k₂ * s)) (Fin s) F)
      (zH1T : Matrix (Fin (k₁ * s)) (Fin s) F) (c0 : Matrix (Fin s) (Fin s) F),
      (((applyDispMinusM hmm g₁₁Inv.transpose zH1T).cost fieldOpOracle (fun _ => (1 : ℕ)) +
        ((applyDispPlusM hmm g.transpose (padTopBlocks h
          ((applyDispMinusM hmm g₁₁Inv.transpose zH1T).eval fieldOpOracle))).cost fieldOpOracle
            (fun _ => (1 : ℕ)) +
         ((∑ j : Fin k₂, (matMulFastM hmm (toBlockCol e0X1T j) c0).cost fieldOpOracle
           (fun _ => (1 : ℕ))) +
          ((matSubM H2lT (blockColOf ((seqFinM fun j : Fin k₂ =>
            matMulFastM hmm (toBlockCol e0X1T j) c0).eval fieldOpOracle))).cost fieldOpOracle
              (fun _ => (1 : ℕ)) +
           (matSubM ((matSubM H2lT (blockColOf ((seqFinM fun j : Fin k₂ =>
             matMulFastM hmm (toBlockCol e0X1T j) c0).eval fieldOpOracle))).eval fieldOpOracle)
            (shiftDownCol (sliceBotBlocks h ((applyDispPlusM hmm g.transpose (padTopBlocks h
              ((applyDispMinusM hmm g₁₁Inv.transpose zH1T).eval fieldOpOracle))).eval
                fieldOpOracle)))).cost fieldOpOracle (fun _ => (1 : ℕ))))) : ℕ) : ℝ) ≤
        11535 * ((α + 2 : ℕ) : ℝ) * B := fun e0X1T H2lT zH1T c0 => by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, hsubM, hsubM]
    have h1 := hdispM g₁₁Inv.transpose zH1T
    have h2 := hdispP g.transpose (padTopBlocks h
      ((applyDispMinusM hmm g₁₁Inv.transpose zH1T).eval fieldOpOracle))
    have h3 : (((∑ j : Fin k₂, (matMulFastM hmm (toBlockCol e0X1T j) c0).cost fieldOpOracle
        (fun _ => (1 : ℕ))) : ℕ) : ℝ) ≤ ((k₂ : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) := by
      rw [Nat.cast_sum]
      calc _ ≤ ∑ _j : Fin k₂, (c * (s : ℝ) ^ ω) :=
            Finset.sum_le_sum fun j _ => countQueries_matMulFastM_le hmm hs _ _
        _ = ((k₂ : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) := by simp
    have ha2 : (1 : ℝ) ≤ ((α + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ α + 2)
    nlinarith
  have hgoal_rhs : 30000 * ((α + 2 : ℕ) : ℝ) ^ 2 * (q : ℝ) *
      ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) =
      30000 * ((α + 2 : ℕ) : ℝ) ^ 2 * B := by dsimp only [B]; ring
  rw [hgoal_rhs]
  simp only [buildSchurDispGenM, countQueries_eq_cost_one, cost_bind, cost_seqFinM, cost_pure,
    add_zero, Nat.cast_add, hsubM, haddM]
  have hsum_le : ∀ (f : Fin α → ℕ) (C : ℝ), (∀ l, (f l : ℝ) ≤ C) →
      ((∑ l, f l : ℕ) : ℝ) ≤ (α : ℝ) * C := fun f C hf => by
    rw [Nat.cast_sum]
    exact (Finset.sum_le_sum fun l _ => hf l).trans (by simp)
  have hsumG := hsum_le _ (11533 * ((α + 2 : ℕ) : ℝ) * B) (fun l => hGm_step
    (blockColOf fun i => g.G l ⟨i.1, by omega⟩) (blockColOf fun i => g.G l ⟨k₁ + i.1, by omega⟩))
  have hsumH := hsum_le _ (11535 * ((α + 2 : ℕ) : ℝ) * B) (fun l => hHm_step
    (sliceBotBlocks h ((applyDispPlusM hmm g.transpose (padTopBlocks h
      ((applyDispMinusM hmm g₁₁Inv.transpose (blockUnitCol ⟨0, hk₁⟩)).eval fieldOpOracle))).eval
        fieldOpOracle))
    (blockColOf fun i => (g.H l ⟨k₁ + i.1, by omega⟩)ᵀ)
    (shiftUpCol (blockColOf fun i => (g.H l ⟨i.1, by omega⟩)ᵀ))
    (g.H l ⟨0, by omega⟩)ᵀ)
  have h1 := hdispM g₁₁Inv.transpose (blockUnitCol ⟨0, hk₁⟩)
  have h2 := hdispP g.transpose (padTopBlocks h
    ((applyDispMinusM hmm g₁₁Inv.transpose (blockUnitCol ⟨0, hk₁⟩)).eval fieldOpOracle))
  have h3 := hdispM g₁₁Inv.transpose (blockUnitCol ⟨k₁ - 1, by omega⟩)
  have h4 := hdispP g.transpose (padTopBlocks h
    ((applyDispMinusM hmm g₁₁Inv.transpose (blockUnitCol ⟨k₁ - 1, by omega⟩)).eval fieldOpOracle))
  have h5 := hdispP g (padTopBlocks h (blockUnitCol ⟨k₁ - 1, by omega⟩))
  have h6 := hdispM g₁₁Inv (shiftDownCol (sliceTopBlocks h
    ((applyDispPlusM hmm g (padTopBlocks h (blockUnitCol ⟨k₁ - 1, by omega⟩))).eval fieldOpOracle)))
  have h7 := hdispP g (padTopBlocks h ((applyDispMinusM hmm g₁₁Inv (shiftDownCol (sliceTopBlocks h
    ((applyDispPlusM hmm g (padTopBlocks h (blockUnitCol ⟨k₁ - 1, by omega⟩))).eval
      fieldOpOracle)))).eval fieldOpOracle))
  have hpoly : 23068 * (α : ℝ) * ((α + 2 : ℕ) : ℝ) + 40362 * ((α + 2 : ℕ) : ℝ) + 3 ≤
      30000 * ((α + 2 : ℕ) : ℝ) ^ 2 := by
    have ha_eq : ((α + 2 : ℕ) : ℝ) = (α : ℝ) + 2 := by push_cast; ring
    rw [ha_eq]; nlinarith [show (0 : ℝ) ≤ (α : ℝ) by positivity]
  push_cast at hsumG hsumH h1 h2 h3 h4 h5 h6 h7 hpoly hk2_ss ⊢
  nlinarith

/-- Worst-case field-operation cost of `buildInvDispGenM`. -/
theorem countQueries_buildInvDispGenM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {k₁ k₂ q s α : ℕ}
    (h : k₁ + k₂ = q) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (g : DispGen q s α F) (g₁₁Inv : DispGen k₁ s (α + 1) F) (gSInv : DispGen k₂ s (α + 2) F) :
    ((buildInvDispGenM hmm h hq g g₁₁Inv gSInv).countQueries fieldOpOracle : ℝ) ≤
      70000 * ((α + 2 : ℕ) : ℝ) ^ 2 * (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) := by
  have hsq : ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := sq_le_c_mul_rpow_omega hω hc hs
  have hlog1 : (1 : ℝ) ≤ ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
  set B := (q : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω)
  have hBnn : 0 ≤ B := by positivity
  have hldu : ∀ (V : Matrix (Fin (q * s)) (Fin s) F),
      ((applyBlockLduInvM hmm h g g₁₁Inv gSInv V).countQueries fieldOpOracle : ℝ) ≤
        28832 * ((α + 2 : ℕ) : ℝ) * B := fun V => by
    have h1 := countQueries_applyBlockLduInvM_le hmm hω hc h hq hs g g₁₁Inv gSInv V
    dsimp only [B]; linarith
  have hlduT : ∀ (V : Matrix (Fin (q * s)) (Fin s) F),
      ((applyBlockLduInvTM hmm h g g₁₁Inv gSInv V).countQueries fieldOpOracle : ℝ) ≤
        28832 * ((α + 2 : ℕ) : ℝ) * B := fun V => by
    have h1 := countQueries_applyBlockLduInvTM_le hmm hω hc h hq hs g g₁₁Inv gSInv V
    dsimp only [B]; linarith
  have hsubM : ∀ (X Y : Matrix (Fin (q * s)) (Fin s) F),
      ((matSubM X Y).countQueries fieldOpOracle : ℝ) ≤ B := fun X Y => by
    have h1 : ((matSubM X Y).countQueries fieldOpOracle : ℝ) = (q : ℝ) * ((s * s : ℕ) : ℝ) := by
      rw [countQueries_matSubM]; push_cast; ring
    rw [h1]
    have h2 : (q : ℝ) * ((s * s : ℕ) : ℝ) ≤ (q : ℝ) * (c * (s : ℝ) ^ ω) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    dsimp only [B]; nlinarith [show 0 ≤ (q : ℝ) * (c * (s : ℝ) ^ ω) by positivity]
  simp only [countQueries_eq_cost_one] at hldu hlduT hsubM
  have hgoal_rhs : 70000 * ((α + 2 : ℕ) : ℝ) ^ 2 * (q : ℝ) *
      ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) =
      70000 * ((α + 2 : ℕ) : ℝ) ^ 2 * B := by dsimp only [B]; ring
  rw [hgoal_rhs]
  simp only [buildInvDispGenM, countQueries_eq_cost_one, cost_bind, cost_seqFinM, cost_pure,
    add_zero, Nat.cast_add]
  have hc_Gm : (((∑ l : Fin α, (applyBlockLduInvM hmm h g g₁₁Inv gSInv
      (shiftUpCol (blockColOf (g.G l)))).cost fieldOpOracle (fun _ => (1 : ℕ))) : ℕ) : ℝ) ≤
      (α : ℝ) * (28832 * ((α + 2 : ℕ) : ℝ) * B) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _l : Fin α, (28832 * ((α + 2 : ℕ) : ℝ) * B) :=
          Finset.sum_le_sum fun l _ => hldu _
      _ = (α : ℝ) * (28832 * ((α + 2 : ℕ) : ℝ) * B) := by simp
  have hc_Hm : (((∑ l : Fin α, (applyBlockLduInvTM hmm h g g₁₁Inv gSInv
      (blockColOf fun j => (g.H l j)ᵀ)).cost fieldOpOracle (fun _ => (1 : ℕ))) : ℕ) : ℝ) ≤
      (α : ℝ) * (28832 * ((α + 2 : ℕ) : ℝ) * B) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _l : Fin α, (28832 * ((α + 2 : ℕ) : ℝ) * B) :=
          Finset.sum_le_sum fun l _ => hlduT _
      _ = (α : ℝ) * (28832 * ((α + 2 : ℕ) : ℝ) * B) := by simp
  have hc_Gl := hldu (blockUnitCol ⟨q - 1, by omega⟩)
  have hc_AT : (((applyDispPlusM hmm g.transpose (blockUnitCol ⟨q - 1, by omega⟩)).cost
      fieldOpOracle (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤ 5766 * ((α + 2 : ℕ) : ℝ) * B := by
    have hAT := countQueries_applyDispPlusM_le hmm hω hc hs g.transpose
      (blockUnitCol ⟨q - 1, by omega⟩)
    have hq1 : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ 2 * q)
    have hα : (α : ℝ) ≤ ((α + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : α ≤ α + 2)
    have h1 := mul_le_mul hα hq1 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) by positivity)
    simp only [countQueries_eq_cost_one] at hAT
    dsimp only [B]; linarith
  have hc_wL := hlduT (shiftDownCol ((applyDispPlusM hmm g.transpose
    (blockUnitCol ⟨q - 1, by omega⟩)).eval fieldOpOracle))
  have hc_sub := hsubM (blockUnitCol ⟨q - 1, by omega⟩) (shiftUpCol
    ((applyBlockLduInvTM hmm h g g₁₁Inv gSInv (shiftDownCol ((applyDispPlusM hmm g.transpose
      (blockUnitCol ⟨q - 1, by omega⟩)).eval fieldOpOracle))).eval fieldOpOracle))
  have hpoly : 57664 * (α : ℝ) * ((α + 2 : ℕ) : ℝ) + 63430 * ((α + 2 : ℕ) : ℝ) + 1 ≤
      70000 * ((α + 2 : ℕ) : ℝ) ^ 2 := by
    have ha_eq : ((α + 2 : ℕ) : ℝ) = (α : ℝ) + 2 := by push_cast; ring
    rw [ha_eq]; nlinarith [show (0 : ℝ) ≤ (α : ℝ) by positivity]
  push_cast at hc_Gm hc_Hm hc_Gl hc_AT hc_wL hc_sub hpoly ⊢
  nlinarith

end Papers.arxiv_2607_05800
