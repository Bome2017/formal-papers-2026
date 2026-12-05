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

public import Papers.arxiv_2607_05800.FastPolyMatMul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stein Displacement Algebra and Fast Structured Matrix-Block Products

This module develops the block Stein displacement operators `dispPlus A = A - Z A Zᵀ` and
`dispMinus B = B - Zᵀ B Z` on `(q * s) × (q * s)` matrices over any commutative ring or field,
together with:

- `DispGen`: width-`α` displacement generators `(G, H)` and `DispGen.transpose`;
- `matOfDispPlus`, `matOfDispMinus`, `matOfDispPlus_eq_of_dispPlus`,
  `matOfDispMinus_eq_of_dispMinus`: exact Gohberg–Semencul-style reconstruction from `dispPlus` and
  `dispMinus` over every ring (including characteristic `2`);
- `toeplitzDispGen`: exact width-2 `dispPlus` generator of any block-Toeplitz matrix (in particular
  `blockToeplitzOfHankel`);
- `dispMinus_inv_eq`: exact width-`(α + 1)` `dispMinus` generator of `A⁻¹` from a width-`α`
  `dispPlus` generator of `A`;
- `dispPlus_schur_eq`: exact width-`(α + 1)` `dispPlus` generator of the Schur complement
  `S = A₂₂ - A₂₁ A₁₁⁻¹ A₁₂` from a width-`α` `dispPlus` generator of `A`;
- `applyDispPlusM`, `applyDispMinusM`: fast `FreeM (FieldOpQuery F)` application of structured
  matrices to `(q * s) × s` blocks in `O(α * q * (log (q + 2))^3 * c * s^ω)` field operations.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Block-vector / block-matrix helpers -/

/-- Assemble a `s × (q * s)` block-row matrix from `q` blocks of size `s × s`. -/
@[expose] def blockRowOf {R : Type*} {q s : ℕ}
    (V : Fin q → Matrix (Fin s) (Fin s) R) : Matrix (Fin s) (Fin (q * s)) R :=
  Matrix.of fun a c =>
    let cp := (blockIdxEquiv q s).symm c
    V cp.1 a cp.2

/-- Entry formula for `blockRowOf` at arbitrary column `c`. -/
theorem blockRowOf_entry {R : Type*} {q s : ℕ}
    (V : Fin q → Matrix (Fin s) (Fin s) R) (a : Fin s) (c : Fin (q * s)) :
    blockRowOf V a c = V ((blockIdxEquiv q s).symm c).1 a ((blockIdxEquiv q s).symm c).2 :=
  rfl

/-- Entry formula for `blockRowOf` at block column `(j, b)`. -/
theorem blockRowOf_apply {R : Type*} {q s : ℕ}
    (V : Fin q → Matrix (Fin s) (Fin s) R) (a : Fin s) (j : Fin q) (b : Fin s) :
    blockRowOf V a (blockIdxEquiv q s (j, b)) = V j a b := by
  simp [blockRowOf]

/-- Reverse the block ordering `i ↦ q - 1 - i` on `Fin q → M_s(R)`. -/
@[expose] def revBlocks {R : Type*} {q s : ℕ}
    (V : Fin q → Matrix (Fin s) (Fin s) R) : Fin q → Matrix (Fin s) (Fin s) R :=
  fun i => V ⟨q - 1 - i.1, by have := i.2; omega⟩

/-- Entry formula for `revBlocks`. -/
theorem revBlocks_apply {R : Type*} {q s : ℕ}
    (V : Fin q → Matrix (Fin s) (Fin s) R) (i : Fin q) :
    revBlocks V i = V ⟨q - 1 - i.1, by have := i.2; omega⟩ :=
  rfl

/-- Unit block-column `E_idx` with `I_s` in block `idx` and `0` elsewhere. -/
@[expose] def blockUnitCol {R : Type*} [Zero R] [One R] {q s : ℕ} (idx : Fin q) :
    Matrix (Fin (q * s)) (Fin s) R :=
  blockColOf fun i => if i = idx then 1 else 0

/-- Block-column characterization of `blockUnitCol`. -/
theorem blockUnitCol_eq_blockColOf {R : Type*} [Zero R] [One R] {q s : ℕ} (idx : Fin q) :
    blockUnitCol (R := R) (s := s) idx = blockColOf fun i => if i = idx then 1 else 0 :=
  rfl

/-- Unit block-row `E_idxᵀ` with `I_s` in block `idx` and `0` elsewhere. -/
@[expose] def blockUnitRow {R : Type*} [Zero R] [One R] {q s : ℕ} (idx : Fin q) :
    Matrix (Fin s) (Fin (q * s)) R :=
  blockRowOf fun j => if j = idx then 1 else 0

theorem blockUnitCol_transpose {R : Type*} [Zero R] [One R] {q s : ℕ} (idx : Fin q) :
    (blockUnitCol (R := R) (s := s) idx)ᵀ = blockUnitRow (R := R) (s := s) idx := by
  ext a c
  simp only [Matrix.transpose_apply, blockUnitCol, blockUnitRow, blockColOf_entry,
    blockRowOf_entry]
  split_ifs <;> simp [Matrix.one_apply, eq_comm]

theorem blockColOf_mul_blockRowOf_apply {R : Type*} [Semiring R] {q₁ q₂ s : ℕ}
    (G : Fin q₁ → Matrix (Fin s) (Fin s) R) (H : Fin q₂ → Matrix (Fin s) (Fin s) R)
    (i : Fin q₁) (a : Fin s) (j : Fin q₂) (b : Fin s) :
    (blockColOf G * blockRowOf H) (blockIdxEquiv q₁ s (i, a)) (blockIdxEquiv q₂ s (j, b)) =
      (G i * H j) a b := by
  simp only [Matrix.mul_apply, blockColOf_apply, blockRowOf_apply]

theorem blockColOf_mul_blockRowOf {R : Type*} [Semiring R] {q s : ℕ}
    (G H : Fin q → Matrix (Fin s) (Fin s) R) :
    blockColOf G * blockRowOf H = blockMatrixOf fun i j => G i * H j := by
  ext r c
  simp only [Matrix.mul_apply, blockColOf_entry, blockRowOf_entry, blockMatrixOf_entry]

theorem blockRowOf_eq_transpose_blockColOf {R : Type*} {q s : ℕ}
    (H : Fin q → Matrix (Fin s) (Fin s) R) :
    blockRowOf H = (blockColOf fun j => (H j)ᵀ)ᵀ := by
  ext a c; simp [blockRowOf_entry, blockColOf_entry]

theorem blockMatrixOf_blockEntry {R : Type*} {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) :
    blockMatrixOf (blockEntry A) = A := by
  ext r c
  simp [blockMatrixOf_entry, blockEntry_apply]

theorem blockEntry_blockMatrixOf {R : Type*} {q s : ℕ}
    (B : Fin q → Fin q → Matrix (Fin s) (Fin s) R) (i j : Fin q) :
    blockEntry (blockMatrixOf B) i j = B i j := by
  ext a b; simp [blockEntry_apply, blockMatrixOf_apply]

theorem blockMatrixOf_ext {R : Type*} {q s : ℕ}
    {A B : Matrix (Fin (q * s)) (Fin (q * s)) R}
    (h : ∀ i j : Fin q, blockEntry A i j = blockEntry B i j) : A = B := by
  rw [← blockMatrixOf_blockEntry A, ← blockMatrixOf_blockEntry B]
  congr 1; funext i j; exact h i j

theorem blockEntry_add {R : Type*} [Add R] {q s : ℕ}
    (A B : Matrix (Fin (q * s)) (Fin (q * s)) R) (i j : Fin q) :
    blockEntry (A + B) i j = blockEntry A i j + blockEntry B i j := by
  ext a b; rfl

theorem blockEntry_sub {R : Type*} [Sub R] {q s : ℕ}
    (A B : Matrix (Fin (q * s)) (Fin (q * s)) R) (i j : Fin q) :
    blockEntry (A - B) i j = blockEntry A i j - blockEntry B i j := by
  ext a b; rfl

theorem blockEntry_sum {R ι : Type*} [AddCommMonoid R] {q s : ℕ}
    (S : Finset ι) (f : ι → Matrix (Fin (q * s)) (Fin (q * s)) R) (i j : Fin q) :
    blockEntry (∑ l ∈ S, f l) i j = ∑ l ∈ S, blockEntry (f l) i j := by
  ext a b; simp [blockEntry_apply]

theorem blockEntry_transpose {R : Type*} {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (i j : Fin q) :
    blockEntry Aᵀ i j = (blockEntry A j i)ᵀ := by
  ext a b; rfl

theorem blockEntry_mul {R : Type*} [Semiring R] {q s : ℕ}
    (A B : Matrix (Fin (q * s)) (Fin (q * s)) R) (i j : Fin q) :
    blockEntry (A * B) i j = ∑ k : Fin q, blockEntry A i k * blockEntry B k j := by
  have h := blockMatrixOf_mul (blockEntry A) (blockEntry B)
  rw [blockMatrixOf_blockEntry, blockMatrixOf_blockEntry] at h
  rw [h, blockEntry_blockMatrixOf]

/-! ### Block down-shift matrix `Z_{0, q}` and Stein displacement operators -/

/-- Strictly lower-triangular block down-shift `Z_{0, q}` with `(i + 1, i)` block `I_s`. -/
@[expose] def blockShift {R : Type*} [Zero R] [One R] (q s : ℕ) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  blockMatrixOf fun i j => if i.1 = j.1 + 1 then 1 else 0

/-- Block-matrix characterization of `blockShift`. -/
theorem blockShift_eq_blockMatrixOf {R : Type*} [Zero R] [One R] (q s : ℕ) :
    blockShift (R := R) q s = blockMatrixOf fun i j => if i.1 = j.1 + 1 then 1 else 0 :=
  rfl

theorem blockShift_mul_transpose {R : Type*} [Ring R] {q s : ℕ} (hq : 1 ≤ q) :
    blockShift (R := R) q s * (blockShift (R := R) q s)ᵀ =
      1 - blockUnitCol (R := R) (s := s) (⟨0, hq⟩ : Fin q) *
        blockUnitRow (R := R) (s := s) (⟨0, hq⟩ : Fin q) := by
  apply blockMatrixOf_ext; intro i j
  rw [blockEntry_mul]
  have h1 : ∀ k : Fin q, blockEntry (blockShift (R := R) q s) i k =
      if i.1 = k.1 + 1 then 1 else 0 := fun k => by rw [blockShift, blockEntry_blockMatrixOf]
  have h2 : ∀ k : Fin q, blockEntry (blockShift (R := R) q s)ᵀ k j =
      if j.1 = k.1 + 1 then 1 else 0 := fun k => by
    rw [blockEntry_transpose, blockShift, blockEntry_blockMatrixOf]
    split_ifs <;> simp
  simp only [h1, h2]
  have hsub : blockEntry (1 - blockUnitCol (R := R) (s := s) (⟨0, hq⟩ : Fin q) *
      blockUnitRow (R := R) (s := s) (⟨0, hq⟩ : Fin q)) i j =
      (if i = j then (1 : Matrix (Fin s) (Fin s) R) else 0) -
        (if i = ⟨0, hq⟩ ∧ j = ⟨0, hq⟩ then 1 else 0) := by
    rw [blockEntry_sub, blockUnitCol, blockUnitRow, blockColOf_mul_blockRowOf,
      blockEntry_blockMatrixOf]
    congr 1
    · ext a b
      simp only [blockEntry_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    · by_cases hi : i = ⟨0, hq⟩ <;> by_cases hj : j = ⟨0, hq⟩ <;> simp [hi, hj]
  rw [hsub]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, hq⟩ := Fin.ext hi0
    have hlhs : (∑ k : Fin q, (if i.1 = k.1 + 1 then (1 : Matrix (Fin s) (Fin s) R) else 0) *
        (if j.1 = k.1 + 1 then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hi0]
    rw [hlhs]
    by_cases hj0 : j = ⟨0, hq⟩
    · simp [hi_eq, hj0]
    · simp [hi_eq, hj0, Ne.symm hj0]
  · have hi_ne : i ≠ ⟨0, hq⟩ := fun h => hi0 (congrArg Fin.val h)
    have hlt : i.1 - 1 < q := by have := i.2; omega
    rw [Finset.sum_eq_single ⟨i.1 - 1, hlt⟩]
    · have heqi : i.1 = i.1 - 1 + 1 := by omega
      have hjiff : j.1 = i.1 - 1 + 1 ↔ i = j := by
        constructor
        · intro h; exact Fin.ext (by omega)
        · intro h; subst h; omega
      rw [ite_eq_left heqi]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left heqi]; simp [hi_ne]
      · rw [ite_eq_right (mt hjiff.mp hij)]; simp [hij, hi_ne]
    · intro k _ hk
      have hne : i.1 ≠ k.1 + 1 := fun h => hk (Fin.ext (by dsimp only; omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem blockShift_transpose_mul {R : Type*} [Ring R] {q s : ℕ} (hq : 1 ≤ q) :
    (blockShift (R := R) q s)ᵀ * blockShift (R := R) q s =
      1 - blockUnitCol (R := R) (s := s) (⟨q - 1, by omega⟩ : Fin q) *
        blockUnitRow (R := R) (s := s) (⟨q - 1, by omega⟩ : Fin q) := by
  apply blockMatrixOf_ext; intro i j
  rw [blockEntry_mul]
  have h1 : ∀ k : Fin q, blockEntry (blockShift (R := R) q s)ᵀ i k =
      if k.1 = i.1 + 1 then 1 else 0 := fun k => by
    rw [blockEntry_transpose, blockShift, blockEntry_blockMatrixOf]
    split_ifs <;> simp
  have h2 : ∀ k : Fin q, blockEntry (blockShift (R := R) q s) k j =
      if k.1 = j.1 + 1 then 1 else 0 := fun k => by rw [blockShift, blockEntry_blockMatrixOf]
  simp only [h1, h2]
  have hsub : blockEntry (1 - blockUnitCol (R := R) (s := s) (⟨q - 1, by omega⟩ : Fin q) *
      blockUnitRow (R := R) (s := s) (⟨q - 1, by omega⟩ : Fin q)) i j =
      (if i = j then (1 : Matrix (Fin s) (Fin s) R) else 0) -
        (if i = ⟨q - 1, by omega⟩ ∧ j = ⟨q - 1, by omega⟩ then 1 else 0) := by
    rw [blockEntry_sub, blockUnitCol, blockUnitRow, blockColOf_mul_blockRowOf,
      blockEntry_blockMatrixOf]
    congr 1
    · ext a b
      simp only [blockEntry_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    · by_cases hi : i = ⟨q - 1, by omega⟩ <;> by_cases hj : j = ⟨q - 1, by omega⟩ <;>
        simp [hi, hj]
  rw [hsub]
  by_cases hiL : i.1 = q - 1
  · have hi_eq : i = ⟨q - 1, by omega⟩ := Fin.ext hiL
    have hlhs : (∑ k : Fin q, (if k.1 = i.1 + 1 then (1 : Matrix (Fin s) (Fin s) R) else 0) *
        (if k.1 = j.1 + 1 then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have : k.1 ≠ i.1 + 1 := by have := k.2; omega
        simp [this]
    rw [hlhs]
    by_cases hjL : j = ⟨q - 1, by omega⟩
    · simp [hi_eq, hjL]
    · simp [hi_eq, hjL, Ne.symm hjL]
  · have hi_ne : i ≠ ⟨q - 1, by omega⟩ := fun h => hiL (congrArg Fin.val h)
    have hlt : i.1 + 1 < q := by have := i.2; omega
    rw [Finset.sum_eq_single ⟨i.1 + 1, hlt⟩]
    · by_cases hij : i = j
      · subst hij; simp [hi_ne]
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hi_ne, hne]
    · intro k _ hk
      have hne : k.1 ≠ i.1 + 1 := fun h => hk (Fin.ext (by dsimp only; exact h))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem blockShift_mul_unitCol_last {R : Type*} [Semiring R] {q s : ℕ} (hq : 1 ≤ q) :
    blockShift (R := R) q s * blockUnitCol (R := R) (s := s) (⟨q - 1, by omega⟩ : Fin q) = 0 := by
  rw [blockUnitCol, blockShift, blockMatrixOf_mul_blockColOf]
  ext r c
  obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv q s).surjective r
  simp only [blockColOf_apply, Matrix.zero_apply, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = ⟨q - 1, by omega⟩
  · subst hj
    have hne : i.1 ≠ q - 1 + 1 := by have := i.2; omega
    simp [hne]
  · simp [hj]

/-- Forward Stein displacement `∇_+(A) = A - Z_{0, q} A Z_{0, q}ᵀ`. -/
@[expose] def dispPlus {R : Type*} [Ring R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) : Matrix (Fin (q * s)) (Fin (q * s)) R :=
  A - blockShift q s * A * (blockShift q s)ᵀ

/-- Backward Stein displacement `∇_-(B) = B - Z_{0, q}ᵀ B Z_{0, q}`. -/
@[expose] def dispMinus {R : Type*} [Ring R] {q s : ℕ}
    (B : Matrix (Fin (q * s)) (Fin (q * s)) R) : Matrix (Fin (q * s)) (Fin (q * s)) R :=
  B - (blockShift q s)ᵀ * B * blockShift q s

theorem dispPlus_transpose {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) :
    dispPlus Aᵀ = (dispPlus A)ᵀ := by
  simp only [dispPlus, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

theorem dispMinus_transpose {R : Type*} [CommRing R] {q s : ℕ}
    (B : Matrix (Fin (q * s)) (Fin (q * s)) R) :
    dispMinus Bᵀ = (dispMinus B)ᵀ := by
  simp only [dispMinus, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

theorem blockEntry_dispPlus {R : Type*} [Ring R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (i j : Fin q) :
    blockEntry (dispPlus A) i j =
      if h : 1 ≤ i.1 ∧ 1 ≤ j.1 then
        blockEntry A i j - blockEntry A ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
      else blockEntry A i j := by
  rw [dispPlus, blockEntry_sub, blockEntry_mul]
  have h1 : ∀ k : Fin q, blockEntry (blockShift (R := R) q s * A) i k =
      if h : 1 ≤ i.1 then blockEntry A ⟨i.1 - 1, by omega⟩ k else 0 := fun k => by
    rw [blockEntry_mul]
    by_cases hi : 1 ≤ i.1
    · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · rw [blockShift, blockEntry_blockMatrixOf, ite_eq_left (by dsimp only; omega), one_mul]
      · intro l _ hl
        rw [blockShift, blockEntry_blockMatrixOf]
        have hne : i.1 ≠ l.1 + 1 := fun h => hl (Fin.ext (by dsimp only; omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hi]
      exact Finset.sum_eq_zero fun l _ => by
        rw [blockShift, blockEntry_blockMatrixOf]; simp [show i.1 ≠ l.1 + 1 by omega]
  have h2 : ∀ k : Fin q, blockEntry (blockShift (R := R) q s)ᵀ k j =
      if j.1 = k.1 + 1 then 1 else 0 := fun k => by
    rw [blockEntry_transpose, blockShift, blockEntry_blockMatrixOf]
    split_ifs <;> simp
  simp only [h1, h2]
  by_cases hj : 1 ≤ j.1
  · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
    · rw [ite_eq_left (by dsimp only; omega), mul_one]
      by_cases hi : 1 ≤ i.1
      · simp [hi, hj]
      · simp [hi]
    · intro k _ hk
      have hne : j.1 ≠ k.1 + 1 := fun h => hk (Fin.ext (by dsimp only; omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hsum0 : (∑ k : Fin q, (if h : 1 ≤ i.1 then blockEntry A ⟨i.1 - 1, by omega⟩ k else 0) *
        (if j.1 = k.1 + 1 then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [show j.1 ≠ k.1 + 1 by omega]
    rw [hsum0, sub_zero]
    simp [hj]

theorem blockEntry_dispMinus {R : Type*} [Ring R] {q s : ℕ}
    (B : Matrix (Fin (q * s)) (Fin (q * s)) R) (i j : Fin q) :
    blockEntry (dispMinus B) i j =
      if h : i.1 + 1 < q ∧ j.1 + 1 < q then
        blockEntry B i j - blockEntry B ⟨i.1 + 1, h.1⟩ ⟨j.1 + 1, h.2⟩
      else blockEntry B i j := by
  rw [dispMinus, blockEntry_sub, blockEntry_mul]
  have h1 : ∀ k : Fin q, blockEntry ((blockShift (R := R) q s)ᵀ * B) i k =
      if h : i.1 + 1 < q then blockEntry B ⟨i.1 + 1, h⟩ k else 0 := fun k => by
    rw [blockEntry_mul]
    by_cases hi : i.1 + 1 < q
    · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · rw [blockEntry_transpose, blockShift, blockEntry_blockMatrixOf]; simp
      · intro l _ hl
        rw [blockEntry_transpose, blockShift, blockEntry_blockMatrixOf]
        have hne : l.1 ≠ i.1 + 1 := fun h => hl (Fin.ext (by dsimp only; exact h))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hi]
      exact Finset.sum_eq_zero fun l _ => by
        rw [blockEntry_transpose, blockShift, blockEntry_blockMatrixOf]
        have hne : l.1 ≠ i.1 + 1 := by have := l.2; omega
        simp [hne]
  have h2 : ∀ k : Fin q, blockEntry (blockShift (R := R) q s) k j =
      if k.1 = j.1 + 1 then 1 else 0 := fun k => by rw [blockShift, blockEntry_blockMatrixOf]
  simp only [h1, h2]
  by_cases hj : j.1 + 1 < q
  · rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
    · simp only [ite_true, mul_one]
      by_cases hi : i.1 + 1 < q
      · simp [hi, hj]
      · simp [hi]
    · intro k _ hk
      have hne : k.1 ≠ j.1 + 1 := fun h => hk (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hsum0 : (∑ k : Fin q, (if h : i.1 + 1 < q then blockEntry B ⟨i.1 + 1, h⟩ k else 0) *
        (if k.1 = j.1 + 1 then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hne : k.1 ≠ j.1 + 1 := by have := k.2; omega
        simp [hne]
    rw [hsum0, sub_zero]
    simp [hj]

/-! ### Displacement generators and exact Gohberg–Semencul reconstruction -/

/-- Width-`α` block displacement generator `(G, H)` for a `(q * s) × (q * s)` matrix. -/
@[ext]
structure DispGen (q s α : ℕ) (R : Type*) where
  /-- Left generator block-columns `G_l` (`l : Fin α`). -/
  G : Fin α → Fin q → Matrix (Fin s) (Fin s) R
  /-- Right generator block-rows `H_l` (`l : Fin α`). -/
  H : Fin α → Fin q → Matrix (Fin s) (Fin s) R

/-- Transpose a displacement generator: `(G, H) ↦ (Hᵀ, Gᵀ)`. -/
@[expose] def DispGen.transpose {q s α : ℕ} {R : Type*} (g : DispGen q s α R) :
    DispGen q s α R where
  G := fun l i => (g.H l i)ᵀ
  H := fun l i => (g.G l i)ᵀ

/-- Outer product `∑_{l < α} G_l * H_l` represented by a displacement generator. -/
@[expose] def dispOuter {R : Type*} [Semiring R] {q s α : ℕ} (g : DispGen q s α R) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  ∑ l : Fin α, blockColOf (g.G l) * blockRowOf (g.H l)

theorem blockEntry_dispOuter {R : Type*} [Semiring R] {q s α : ℕ}
    (g : DispGen q s α R) (i j : Fin q) :
    blockEntry (dispOuter g) i j = ∑ l : Fin α, g.G l i * g.H l j := by
  rw [dispOuter, blockEntry_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [blockColOf_mul_blockRowOf, blockEntry_blockMatrixOf]

theorem dispOuter_transpose {R : Type*} [CommRing R] {q s α : ℕ} (g : DispGen q s α R) :
    (dispOuter g)ᵀ = dispOuter g.transpose := by
  apply blockMatrixOf_ext; intro i j
  rw [blockEntry_transpose, blockEntry_dispOuter, blockEntry_dispOuter, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [DispGen.transpose, Matrix.transpose_mul]

/-- Reconstruct a matrix from its `dispPlus` generator: `∑_{l < α} L(G_l) * U(H_l)`. -/
@[expose] def matOfDispPlus {R : Type*} [Semiring R] {q s α : ℕ} (g : DispGen q s α R) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  ∑ l : Fin α, blockLowerTriToeplitz (g.G l) * blockUpperTriToeplitz (g.H l)

/-- Reconstruct a matrix from its `dispMinus` generator: `∑_{l < α} U(rev G_l) * L(rev H_l)`. -/
@[expose] def matOfDispMinus {R : Type*} [Semiring R] {q s α : ℕ} (g : DispGen q s α R) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  ∑ l : Fin α,
    blockUpperTriToeplitz (revBlocks (g.G l)) * blockLowerTriToeplitz (revBlocks (g.H l))

private theorem blockEntry_lower_mul_upper {R : Type*} [Semiring R] {q s : ℕ}
    (G H : Fin q → Matrix (Fin s) (Fin s) R) (i j : Fin q) :
    blockEntry (blockLowerTriToeplitz G * blockUpperTriToeplitz H) i j =
      ∑ k : Fin q,
        if h : k.1 ≤ i.1 ∧ k.1 ≤ j.1 then
          G ⟨i.1 - k.1, by have := i.2; omega⟩ * H ⟨j.1 - k.1, by have := j.2; omega⟩
        else 0 := by
  rw [blockLowerTriToeplitz_eq_blockMatrixOf, blockUpperTriToeplitz_eq_blockMatrixOf,
    blockMatrixOf_mul, blockEntry_blockMatrixOf]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hi : k.1 ≤ i.1 <;> by_cases hj : k.1 ≤ j.1 <;> simp [hi, hj]

/-- Exact `dispPlus` reconstruction: if `dispPlus A = dispOuter g`, then `A = matOfDispPlus g`. -/
theorem matOfDispPlus_eq_of_dispPlus {R : Type*} [Ring R] {q s α : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (g : DispGen q s α R)
    (hg : dispPlus A = dispOuter g) :
    matOfDispPlus g = A := by
  have hentry : ∀ (m : ℕ) (hm : m < q) (j : Fin q),
      blockEntry (matOfDispPlus g) ⟨m, hm⟩ j = blockEntry A ⟨m, hm⟩ j := by
    intro m
    induction m with
    | zero =>
        intro hm j
        have h0 := congrArg (fun M => blockEntry M ⟨0, hm⟩ j) hg
        rw [blockEntry_dispPlus, blockEntry_dispOuter] at h0
        dsimp only at h0
        rw [dite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 1 ≤ j.1))] at h0
        rw [matOfDispPlus, blockEntry_sum, h0]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [blockEntry_lower_mul_upper, Finset.sum_eq_single ⟨0, hm⟩]
        · simp
        · intro k _ hk
          have hne : ¬ (k.1 ≤ 0 ∧ k.1 ≤ j.1) := fun h => hk (Fin.ext (by dsimp only; omega))
          exact dite_eq_right hne
        · intro h; exact (h (Finset.mem_univ _)).elim
    | succ m ih =>
        intro hm j
        have hstep := congrArg (fun M => blockEntry M ⟨m + 1, hm⟩ j) hg
        rw [blockEntry_dispPlus, blockEntry_dispOuter] at hstep
        by_cases hj0 : j.1 = 0
        · have hj_not : ¬ (1 ≤ m + 1 ∧ 1 ≤ j.1) := by omega
          rw [dite_eq_right hj_not] at hstep
          rw [matOfDispPlus, blockEntry_sum, hstep]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [blockEntry_lower_mul_upper, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro k _ hk
            have hne : ¬ (k.1 ≤ m + 1 ∧ k.1 ≤ j.1) := fun h => hk (Fin.ext (by dsimp only; omega))
            exact dite_eq_right hne
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hge : 1 ≤ m + 1 ∧ 1 ≤ j.1 := by omega
          rw [dite_eq_left hge] at hstep
          have hqpos : 0 < q := by omega
          have hsplit : ∀ f : Fin q → Matrix (Fin s) (Fin s) R,
              (∑ k : Fin q, f k) = f ⟨0, hqpos⟩ +
                ∑ k : Fin (q - 1), f ⟨k.1 + 1, by have := k.2; omega⟩ := by
            intro f
            let e : Fin (q - 1 + 1) ≃ Fin q := finCongr (by omega)
            rw [← e.sum_comp f, Fin.sum_univ_succ]
            rfl
          have hprev := ih (by omega : m < q) ⟨j.1 - 1, by omega⟩
          have htail : ∀ l : Fin α,
              (∑ k : Fin (q - 1),
                if h : k.1 + 1 ≤ m + 1 ∧ k.1 + 1 ≤ j.1 then
                  g.G l ⟨m + 1 - (k.1 + 1), by omega⟩ * g.H l ⟨j.1 - (k.1 + 1), by omega⟩
                else 0) =
              blockEntry (blockLowerTriToeplitz (g.G l) * blockUpperTriToeplitz (g.H l))
                ⟨m, by omega⟩ ⟨j.1 - 1, by omega⟩ := fun l => by
            rw [blockEntry_lower_mul_upper]
            let e2 : Fin (q - 1 + 1) ≃ Fin q := finCongr (by omega)
            rw [← e2.sum_comp, Fin.sum_univ_castSucc]
            have hlast0 : (if h : (e2 (Fin.last (q - 1))).1 ≤ m ∧
                (e2 (Fin.last (q - 1))).1 ≤ j.1 - 1 then
                g.G l ⟨m - (e2 (Fin.last (q - 1))).1, by omega⟩ *
                  g.H l ⟨j.1 - 1 - (e2 (Fin.last (q - 1))).1, by omega⟩ else 0) = 0 := by
              have hval : (e2 (Fin.last (q - 1))).1 = q - 1 := by simp [e2]
              have hno : ¬ ((e2 (Fin.last (q - 1))).1 ≤ m ∧
                  (e2 (Fin.last (q - 1))).1 ≤ j.1 - 1) := by omega
              rw [dite_eq_right hno]
            rw [hlast0, add_zero]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hkval : (e2 k.castSucc).1 = k.1 := by simp [e2]
            have hiff : (k.1 + 1 ≤ m + 1 ∧ k.1 + 1 ≤ j.1) ↔
                ((e2 k.castSucc).1 ≤ m ∧ (e2 k.castSucc).1 ≤ j.1 - 1) := by omega
            by_cases hc : k.1 + 1 ≤ m + 1 ∧ k.1 + 1 ≤ j.1
            · rw [dite_eq_left hc, dite_eq_left (hiff.mp hc)]
              congr 1
              · congr 1; exact Fin.ext (by dsimp only; omega)
              · congr 1; exact Fin.ext (by dsimp only; omega)
            · rw [dite_eq_right hc, dite_eq_right (mt hiff.mpr hc)]
          rw [matOfDispPlus, blockEntry_sum]
          have hsum_eq : (∑ l : Fin α,
              blockEntry (blockLowerTriToeplitz (g.G l) * blockUpperTriToeplitz (g.H l))
                ⟨m + 1, hm⟩ j) =
              (∑ l : Fin α, g.G l ⟨m + 1, hm⟩ * g.H l j) +
              blockEntry (matOfDispPlus g) ⟨m, by omega⟩ ⟨j.1 - 1, by omega⟩ := by
            rw [matOfDispPlus, blockEntry_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [blockEntry_lower_mul_upper, hsplit, htail l]
            simp
          rw [hsum_eq, hprev, ← hstep]
          have hsub : (⟨m + 1 - 1, by omega⟩ : Fin q) = ⟨m, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hsub, sub_add_cancel]
  apply blockMatrixOf_ext; intro i j
  exact hentry i.1 i.2 j

private theorem blockEntry_upper_mul_lower_rev {R : Type*} [Semiring R] {q s : ℕ}
    (G H : Fin q → Matrix (Fin s) (Fin s) R) (i j : Fin q) :
    blockEntry (blockUpperTriToeplitz (revBlocks G) * blockLowerTriToeplitz (revBlocks H)) i j =
      ∑ k : Fin q,
        if h : i.1 + k.1 < q ∧ j.1 + k.1 < q then
          G ⟨i.1 + k.1, h.1⟩ * H ⟨j.1 + k.1, h.2⟩
        else 0 := by
  rw [blockUpperTriToeplitz_eq_blockMatrixOf, blockLowerTriToeplitz_eq_blockMatrixOf,
    blockMatrixOf_mul, blockEntry_blockMatrixOf]
  let rev : Fin q ≃ Fin q :=
    { toFun := fun k => ⟨q - 1 - k.1, by have := k.2; omega⟩
      invFun := fun k => ⟨q - 1 - k.1, by have := k.2; omega⟩
      left_inv := fun k => Fin.ext (by have := k.2; dsimp only; omega)
      right_inv := fun k => Fin.ext (by have := k.2; dsimp only; omega) }
  rw [← rev.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [rev, Equiv.coe_fn_mk, revBlocks]
  have hiff1 : i.1 ≤ q - 1 - k.1 ↔ i.1 + k.1 < q := by have := i.2; have := k.2; omega
  have hiff2 : j.1 ≤ q - 1 - k.1 ↔ j.1 + k.1 < q := by have := j.2; have := k.2; omega
  by_cases hi : i.1 + k.1 < q <;> by_cases hj : j.1 + k.1 < q
  · rw [dite_eq_left (hiff1.mpr hi), dite_eq_left (hiff2.mpr hj), dite_eq_left ⟨hi, hj⟩]
    congr 1
    · congr 1; exact Fin.ext (by have := i.2; have := k.2; dsimp only; omega)
    · congr 1; exact Fin.ext (by have := j.2; have := k.2; dsimp only; omega)
  · rw [dite_eq_left (hiff1.mpr hi), dite_eq_right (mt hiff2.mp hj), mul_zero,
      dite_eq_right (by tauto)]
  · rw [dite_eq_right (mt hiff1.mp hi), zero_mul, dite_eq_right (by tauto)]
  · rw [dite_eq_right (mt hiff1.mp hi), zero_mul, dite_eq_right (by tauto)]

/-- Exact `dispMinus` reconstruction: if `dispMinus B = dispOuter g`, then
`B = matOfDispMinus g`. -/
theorem matOfDispMinus_eq_of_dispMinus {R : Type*} [Ring R] {q s α : ℕ}
    (B : Matrix (Fin (q * s)) (Fin (q * s)) R) (g : DispGen q s α R)
    (hg : dispMinus B = dispOuter g) :
    matOfDispMinus g = B := by
  have hentry : ∀ (d : ℕ) (hd : d < q) (j : Fin q),
      blockEntry (matOfDispMinus g) ⟨q - 1 - d, by omega⟩ j =
        blockEntry B ⟨q - 1 - d, by omega⟩ j := by
    intro d
    induction d with
    | zero =>
        intro hd j
        have h0 := congrArg (fun M => blockEntry M ⟨q - 1 - 0, by omega⟩ j) hg
        rw [blockEntry_dispMinus, blockEntry_dispOuter] at h0
        have hnot : ¬ (q - 1 - 0 + 1 < q ∧ j.1 + 1 < q) := by omega
        rw [dite_eq_right hnot] at h0
        rw [matOfDispMinus, blockEntry_sum, h0]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [blockEntry_upper_mul_lower_rev, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [hd]
        · intro k _ hk
          have hne : ¬ (q - 1 - 0 + k.1 < q ∧ j.1 + k.1 < q) := fun h =>
            hk (Fin.ext (by dsimp only; omega))
          exact dite_eq_right hne
        · intro h; exact (h (Finset.mem_univ _)).elim
    | succ d ih =>
        intro hd j
        set i : Fin q := ⟨q - 1 - (d + 1), by omega⟩
        have hstep := congrArg (fun M => blockEntry M i j) hg
        rw [blockEntry_dispMinus, blockEntry_dispOuter] at hstep
        by_cases hjL : j.1 + 1 < q
        · have hlt : i.1 + 1 < q ∧ j.1 + 1 < q := ⟨by dsimp only [i]; omega, hjL⟩
          rw [dite_eq_left hlt] at hstep
          have hqpos : 0 < q := by omega
          have hsplit : ∀ f : Fin q → Matrix (Fin s) (Fin s) R,
              (∑ k : Fin q, f k) = f ⟨0, hqpos⟩ +
                ∑ k : Fin (q - 1), f ⟨k.1 + 1, by have := k.2; omega⟩ := by
            intro f
            let e : Fin (q - 1 + 1) ≃ Fin q := finCongr (by omega)
            rw [← e.sum_comp f, Fin.sum_univ_succ]
            rfl
          have hprev := ih (by omega : d < q) ⟨j.1 + 1, hjL⟩
          have htail : ∀ l : Fin α,
              (∑ k : Fin (q - 1),
                if h : i.1 + (k.1 + 1) < q ∧ j.1 + (k.1 + 1) < q then
                  g.G l ⟨i.1 + (k.1 + 1), h.1⟩ * g.H l ⟨j.1 + (k.1 + 1), h.2⟩
                else 0) =
              blockEntry (blockUpperTriToeplitz (revBlocks (g.G l)) *
                blockLowerTriToeplitz (revBlocks (g.H l)))
                ⟨q - 1 - d, by omega⟩ ⟨j.1 + 1, hjL⟩ := fun l => by
            rw [blockEntry_upper_mul_lower_rev]
            let e2 : Fin (q - 1 + 1) ≃ Fin q := finCongr (by omega)
            rw [← e2.sum_comp, Fin.sum_univ_castSucc]
            have hlast0 : (if h : q - 1 - d + (e2 (Fin.last (q - 1))).1 < q ∧
                j.1 + 1 + (e2 (Fin.last (q - 1))).1 < q then
                g.G l ⟨q - 1 - d + (e2 (Fin.last (q - 1))).1, h.1⟩ *
                  g.H l ⟨j.1 + 1 + (e2 (Fin.last (q - 1))).1, h.2⟩ else 0) = 0 := by
              have hval : (e2 (Fin.last (q - 1))).1 = q - 1 := by simp [e2]
              have hno : ¬ (q - 1 - d + (e2 (Fin.last (q - 1))).1 < q ∧
                  j.1 + 1 + (e2 (Fin.last (q - 1))).1 < q) := by omega
              rw [dite_eq_right hno]
            rw [hlast0, add_zero]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hkval : (e2 k.castSucc).1 = k.1 := by simp [e2]
            have hi_eq : i.1 + 1 = q - 1 - d := by dsimp only [i]; omega
            have hiff : (i.1 + (k.1 + 1) < q ∧ j.1 + (k.1 + 1) < q) ↔
                (q - 1 - d + (e2 k.castSucc).1 < q ∧ j.1 + 1 + (e2 k.castSucc).1 < q) := by omega
            by_cases hc : i.1 + (k.1 + 1) < q ∧ j.1 + (k.1 + 1) < q
            · rw [dite_eq_left hc, dite_eq_left (hiff.mp hc)]
              congr 1
              · congr 1; exact Fin.ext (by dsimp only; omega)
              · congr 1; exact Fin.ext (by dsimp only; omega)
            · rw [dite_eq_right hc, dite_eq_right (mt hiff.mpr hc)]
          rw [matOfDispMinus, blockEntry_sum]
          have hsum_eq : (∑ l : Fin α,
              blockEntry (blockUpperTriToeplitz (revBlocks (g.G l)) *
                blockLowerTriToeplitz (revBlocks (g.H l))) i j) =
              (∑ l : Fin α, g.G l i * g.H l j) +
              blockEntry (matOfDispMinus g) ⟨q - 1 - d, by omega⟩ ⟨j.1 + 1, hjL⟩ := by
            rw [matOfDispMinus, blockEntry_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [blockEntry_upper_mul_lower_rev, hsplit, htail l]
            simp
          rw [hsum_eq, hprev, ← hstep]
          have hsub : (⟨i.1 + 1, hlt.1⟩ : Fin q) = ⟨q - 1 - d, by omega⟩ :=
            Fin.ext (by dsimp only [i]; omega)
          rw [hsub, sub_add_cancel]
        · have hnot : ¬ (i.1 + 1 < q ∧ j.1 + 1 < q) := fun h => hjL h.2
          rw [dite_eq_right hnot] at hstep
          rw [matOfDispMinus, blockEntry_sum, hstep]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [blockEntry_upper_mul_lower_rev, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro k _ hk
            have hne : ¬ (i.1 + k.1 < q ∧ j.1 + k.1 < q) := fun h =>
              hk (Fin.ext (by dsimp only; have := j.2; omega))
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
  apply blockMatrixOf_ext; intro i j
  have h := hentry (q - 1 - i.1) (by have := i.2; omega) j
  have hi : (⟨q - 1 - (q - 1 - i.1), by have := i.2; omega⟩ : Fin q) = i :=
    Fin.ext (by dsimp only; have := i.2; omega)
  rwa [hi] at h

/-! ### Exact generators for block-Toeplitz matrices, inverses, and Schur complements -/

/-- Width-2 `dispPlus` generator of any block-Toeplitz matrix given its block row 0 and column 0. -/
@[expose] def toeplitzDispGen {R : Type*} [Zero R] [One R] {q s : ℕ} (_hq : 1 ≤ q)
    (row0 col0 : Fin q → Matrix (Fin s) (Fin s) R) : DispGen q s 2 R where
  G := fun l i =>
    if l.1 = 0 then (if i.1 = 0 then 1 else 0)
    else (if i.1 = 0 then 0 else col0 i)
  H := fun l j =>
    if l.1 = 0 then row0 j
    else (if j.1 = 0 then 1 else 0)

theorem dispPlus_eq_toeplitzDispGen {R : Type*} [Ring R] {q s : ℕ} (hq : 1 ≤ q)
    (T : Matrix (Fin (q * s)) (Fin (q * s)) R)
    (hToep : ∀ (i j : Fin q) (hi : 1 ≤ i.1) (hj : 1 ≤ j.1),
      blockEntry T i j = blockEntry T ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩) :
    dispPlus T = dispOuter (toeplitzDispGen hq (fun j => blockEntry T ⟨0, hq⟩ j)
      (fun i => blockEntry T i ⟨0, hq⟩)) := by
  apply blockMatrixOf_ext; intro i j
  rw [blockEntry_dispPlus, blockEntry_dispOuter, Fin.sum_univ_two]
  simp only [toeplitzDispGen, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false]
  by_cases hi : i.1 = 0
  · have hi_eq : i = ⟨0, hq⟩ := Fin.ext hi
    have hnot : ¬ (1 ≤ i.1 ∧ 1 ≤ j.1) := by omega
    rw [dite_eq_right hnot, hi_eq]; simp
  · by_cases hj : j.1 = 0
    · have hj_eq : j = ⟨0, hq⟩ := Fin.ext hj
      have hnot : ¬ (1 ≤ i.1 ∧ 1 ≤ j.1) := by omega
      rw [dite_eq_right hnot, hj_eq]; simp [hi]
    · have hge : 1 ≤ i.1 ∧ 1 ≤ j.1 := by omega
      rw [dite_eq_left hge, hToep i j hge.1 hge.2, sub_self]
      simp [hi, hj]

/-- Exact inverse Stein displacement identity (`α → α + 1`): if `dispPlus A = dispOuter g` and
`A` is invertible, then
`dispMinus A⁻¹ = (A⁻¹ Zᵀ G)(H A⁻¹ Z) + (A⁻¹ E_{q-1})(E_{q-1}ᵀ - E_{q-1}ᵀ A Zᵀ A⁻¹ Z)`. -/
theorem dispMinus_inv_eq {F : Type} [Field F] {q s α : ℕ} (hq : 1 ≤ q)
    (A : Matrix (Fin (q * s)) (Fin (q * s)) F) (hA : IsUnit A)
    (g : DispGen q s α F) (hg : dispPlus A = dispOuter g) :
    let eL : Matrix (Fin (q * s)) (Fin s) F := blockUnitCol ⟨q - 1, by omega⟩
    let Z : Matrix (Fin (q * s)) (Fin (q * s)) F := blockShift q s
    let gInv : DispGen q s (α + 1) F :=
      { G := fun l =>
          if h : l.1 < α then toBlockCol (A⁻¹ * Zᵀ * blockColOf (g.G ⟨l.1, h⟩))
          else toBlockCol (A⁻¹ * eL)
        H := fun l =>
          if h : l.1 < α then fun j => (toBlockCol ((blockRowOf (g.H ⟨l.1, h⟩) * A⁻¹ * Z)ᵀ) j)ᵀ
          else fun j => (toBlockCol ((eLᵀ - eLᵀ * A * Zᵀ * A⁻¹ * Z)ᵀ) j)ᵀ }
    dispMinus A⁻¹ = dispOuter gInv := by
  intro eL Z gInv
  have hAA : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hAA' : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hZZ : Zᵀ * Z = 1 - eL * eLᵀ := by
    simpa only [Z, eL, blockUnitCol_transpose] using blockShift_transpose_mul (R := F) (s := s) hq
  have hrow : ∀ X : Matrix (Fin s) (Fin (q * s)) F,
      blockRowOf (fun j => (toBlockCol Xᵀ j)ᵀ) = X := fun X => by
    ext a c; simp [blockRowOf_entry, toBlockCol_apply]
  have hout : dispOuter gInv =
      A⁻¹ * Zᵀ * dispOuter g * A⁻¹ * Z +
        (A⁻¹ * eL) * (eLᵀ - eLᵀ * A * Zᵀ * A⁻¹ * Z) := by
    rw [dispOuter, Fin.sum_univ_castSucc]
    have hmain : (∑ l : Fin α,
        blockColOf (gInv.G l.castSucc) * blockRowOf (gInv.H l.castSucc)) =
        A⁻¹ * Zᵀ * dispOuter g * A⁻¹ * Z := by
      rw [dispOuter, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hG : blockColOf (gInv.G l.castSucc) = A⁻¹ * Zᵀ * blockColOf (g.G l) := by
        simp only [gInv, Fin.val_castSucc, dite_eq_left l.2, blockColOf_toBlockCol]
      have hH : blockRowOf (gInv.H l.castSucc) = blockRowOf (g.H l) * A⁻¹ * Z := by
        simp only [gInv, Fin.val_castSucc, dite_eq_left l.2]
        exact hrow _
      rw [hG, hH]
      simp only [Matrix.mul_assoc]
    have hlast : blockColOf (gInv.G (Fin.last α)) * blockRowOf (gInv.H (Fin.last α)) =
        (A⁻¹ * eL) * (eLᵀ - eLᵀ * A * Zᵀ * A⁻¹ * Z) := by
      have hnot : ¬ (Fin.last α).1 < α := by simp
      have hG : blockColOf (gInv.G (Fin.last α)) = A⁻¹ * eL := by
        simp only [gInv, dite_eq_right hnot, blockColOf_toBlockCol]
      have hH : blockRowOf (gInv.H (Fin.last α)) = eLᵀ - eLᵀ * A * Zᵀ * A⁻¹ * Z := by
        simp only [gInv, dite_eq_right hnot]
        exact hrow _
      rw [hG, hH]
    rw [hmain, hlast]
  rw [hout, ← hg, dispPlus, dispMinus]
  calc A⁻¹ - Zᵀ * A⁻¹ * Z
      = A⁻¹ * (1 - eL * eLᵀ) - A⁻¹ * (1 - eL * eLᵀ) * A * Zᵀ * A⁻¹ * Z +
          A⁻¹ * eL * eLᵀ - A⁻¹ * eL * eLᵀ * A * Zᵀ * A⁻¹ * Z := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_assoc, hAA]
          abel
    _ = A⁻¹ * (Zᵀ * Z) - A⁻¹ * (Zᵀ * Z) * A * Zᵀ * A⁻¹ * Z +
          (A⁻¹ * eL) * (eLᵀ - eLᵀ * A * Zᵀ * A⁻¹ * Z) := by
          rw [← hZZ]
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
          abel
    _ = A⁻¹ * Zᵀ * (A - Z * A * Zᵀ) * A⁻¹ * Z +
          (A⁻¹ * eL) * (eLᵀ - eLᵀ * A * Zᵀ * A⁻¹ * Z) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hAA', Matrix.mul_one]

/-! ### Block-split equivalence and Schur-complement Stein displacement -/

/-- Block-preserving split equivalence `Fin (k₁ * s) ⊕ Fin (k₂ * s) ≃ Fin (q * s)` for
`k₁ + k₂ = q`. -/
@[expose] def blockSplitEquiv {k₁ k₂ q : ℕ} (h : k₁ + k₂ = q) (s : ℕ) :
    Fin (k₁ * s) ⊕ Fin (k₂ * s) ≃ Fin (q * s) :=
  finSumFinEquiv.trans (finCongr (by rw [← add_mul, h]))

theorem blockSplitEquiv_inl_val {k₁ k₂ q : ℕ} (h : k₁ + k₂ = q) (s : ℕ) (x : Fin (k₁ * s)) :
    (blockSplitEquiv h s (Sum.inl x)).1 = x.1 := by
  simp [blockSplitEquiv]

theorem blockSplitEquiv_inr_val {k₁ k₂ q : ℕ} (h : k₁ + k₂ = q) (s : ℕ) (x : Fin (k₂ * s)) :
    (blockSplitEquiv h s (Sum.inr x)).1 = k₁ * s + x.1 := by
  simp [blockSplitEquiv]

theorem blockSplitEquiv_inl_blockIdx {k₁ k₂ q : ℕ} (h : k₁ + k₂ = q) (s : ℕ)
    (i : Fin k₁) (a : Fin s) :
    blockSplitEquiv h s (Sum.inl (blockIdxEquiv k₁ s (i, a))) =
      blockIdxEquiv q s (⟨i.1, by omega⟩, a) :=
  Fin.ext (by simp [blockSplitEquiv_inl_val])

theorem blockSplitEquiv_inr_blockIdx {k₁ k₂ q : ℕ} (h : k₁ + k₂ = q) (s : ℕ)
    (i : Fin k₂) (a : Fin s) :
    blockSplitEquiv h s (Sum.inr (blockIdxEquiv k₂ s (i, a))) =
      blockIdxEquiv q s (⟨k₁ + i.1, by omega⟩, a) :=
  Fin.ext (by simp [blockSplitEquiv_inr_val, add_mul, add_assoc])

/-- Corner rank-`s` matrix `R = E₀^{(k₂)} * (E_{k₁ - 1}^{(k₁)})ᵀ` inside `blockShift q s`. -/
@[expose] def blockCorner {R : Type*} [Semiring R] {k₁ k₂ s : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    Matrix (Fin (k₂ * s)) (Fin (k₁ * s)) R :=
  blockUnitCol (s := s) (⟨0, hk₂⟩ : Fin k₂) * blockUnitRow (s := s) (⟨k₁ - 1, by omega⟩ : Fin k₁)

theorem blockShift_submatrix_split {R : Type*} [Semiring R] {k₁ k₂ q s : ℕ}
    (h : k₁ + k₂ = q) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (blockShift (R := R) q s).submatrix (blockSplitEquiv h s) (blockSplitEquiv h s) =
      Matrix.fromBlocks (blockShift k₁ s) 0 (blockCorner hk₁ hk₂) (blockShift k₂ s) := by
  ext r c
  rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective r₁
    obtain ⟨⟨j, b⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective c₁
    simp [Matrix.submatrix_apply, blockSplitEquiv_inl_blockIdx, blockShift]
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective r₁
    obtain ⟨⟨j, b⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective c₂
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      blockSplitEquiv_inl_blockIdx, blockSplitEquiv_inr_blockIdx, blockShift, blockMatrixOf_apply]
    have hne : i.1 ≠ k₁ + j.1 + 1 := by have := i.2; omega
    simp [hne]
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective r₂
    obtain ⟨⟨j, b⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective c₁
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, blockCorner,
      blockSplitEquiv_inl_blockIdx, blockSplitEquiv_inr_blockIdx, blockShift, blockMatrixOf_apply]
    simp only [blockUnitCol, blockUnitRow, Matrix.mul_apply]
    have hiff : k₁ + i.1 = j.1 + 1 ↔ i = ⟨0, hk₂⟩ ∧ j = ⟨k₁ - 1, by omega⟩ := by
      constructor
      · intro heq
        have hi0 : i.1 = 0 := by have := j.2; omega
        have hjL : j.1 = k₁ - 1 := by omega
        exact ⟨Fin.ext hi0, Fin.ext hjL⟩
      · rintro ⟨hi, hj⟩
        subst hi; subst hj; dsimp only; omega
    have hmul : (∑ x : Fin s,
        blockColOf (fun i' : Fin k₂ => if i' = ⟨0, hk₂⟩ then (1 : Matrix (Fin s) (Fin s) R) else 0)
          (blockIdxEquiv k₂ s (i, a)) x *
        blockRowOf (fun j' : Fin k₁ =>
          if j' = ⟨k₁ - 1, by omega⟩ then (1 : Matrix (Fin s) (Fin s) R) else 0)
          x (blockIdxEquiv k₁ s (j, b))) =
        if i = ⟨0, hk₂⟩ ∧ j = ⟨k₁ - 1, by omega⟩ then
          (1 : Matrix (Fin s) (Fin s) R) a b
        else 0 := by
      simp only [blockColOf_apply, blockRowOf_apply]
      by_cases hi : i = ⟨0, hk₂⟩ <;> by_cases hj : j = ⟨k₁ - 1, by omega⟩
      · simp [hi, hj, Matrix.one_apply]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    rw [hmul]
    simp only [hiff]
    split_ifs <;> rfl
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective r₂
    obtain ⟨⟨j, b⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective c₂
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
      blockSplitEquiv_inr_blockIdx, blockShift, blockMatrixOf_apply]
    have hiff : k₁ + i.1 = k₁ + j.1 + 1 ↔ i.1 = j.1 + 1 := by omega
    simp [hiff]

/-- Exact `dispPlus` generator of the leading `k₁ × k₁` block `A₁₁` (same width `α`). -/
@[expose] def dispGenLeading {R : Type*} {k₁ k₂ q s α : ℕ} (h : k₁ + k₂ = q)
    (g : DispGen q s α R) :
    DispGen k₁ s α R where
  G := fun l i => g.G l ⟨i.1, by omega⟩
  H := fun l j => g.H l ⟨j.1, by omega⟩

theorem dispPlus_leading_eq {R : Type*} [Ring R] {k₁ k₂ q s α : ℕ}
    (h : k₁ + k₂ = q) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (g : DispGen q s α R)
    (hg : dispPlus A = dispOuter g) :
    let e := blockSplitEquiv h s
    dispPlus (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) = dispOuter (dispGenLeading h g) := by
  intro e
  let A₁₁ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let A₁₂ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let A₂₁ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  let A₂₂ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  have hA_blk : A.submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext r c; rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂ <;> rfl
  have hZ_blk := blockShift_submatrix_split (R := R) (s := s) h hk₁ hk₂
  have hZT_blk : (blockShift (R := R) q s)ᵀ.submatrix e e =
      Matrix.fromBlocks (blockShift k₁ s)ᵀ (blockCorner hk₁ hk₂)ᵀ 0 (blockShift k₂ s)ᵀ := by
    ext r c
    have h1 := congrFun (congrFun hZ_blk c) r
    rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂ <;> simpa using h1
  have hsub : (dispPlus A).submatrix e e = (dispOuter g).submatrix e e := by rw [hg]
  have h11 : ((dispPlus A).submatrix e e).submatrix Sum.inl Sum.inl = dispPlus A₁₁ := by
    have hds : (dispPlus A).submatrix e e =
        A.submatrix e e - (blockShift q s * A * (blockShift q s)ᵀ).submatrix e e := rfl
    rw [hds]
    have hmul : (blockShift q s * A * (blockShift q s)ᵀ).submatrix e e =
        (blockShift q s).submatrix e e * (A.submatrix e e) * ((blockShift q s)ᵀ.submatrix e e) := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ e, ← Matrix.submatrix_mul_equiv _ _ _ e]
    rw [hmul, hZ_blk, hA_blk, hZT_blk, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext r c; simp [dispPlus]
  have hout11 : ((dispOuter g).submatrix e e).submatrix Sum.inl Sum.inl =
      dispOuter (dispGenLeading h g) := by
    apply blockMatrixOf_ext; intro i j
    ext a b
    simp only [blockEntry_apply, Matrix.submatrix_apply, e,
      blockSplitEquiv_inl_blockIdx, dispOuter, Matrix.sum_apply, blockColOf_mul_blockRowOf,
      blockMatrixOf_apply, dispGenLeading]
  rw [← h11, hsub, hout11]

private theorem schur_disp_main_id {R : Type*} [Ring R] {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) R) (A₁₂ : Matrix (Fin n₁) (Fin n₂) R)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) R) (A₂₂ : Matrix (Fin n₂) (Fin n₂) R)
    (Z₁ : Matrix (Fin n₁) (Fin n₁) R) (Z₂ : Matrix (Fin n₂) (Fin n₂) R)
    (Rmat : Matrix (Fin n₂) (Fin n₁) R) (X₁ : Matrix (Fin n₁) (Fin n₂) R)
    (Y₁ : Matrix (Fin n₂) (Fin n₁) R) (hAX : A₁₁ * X₁ = A₁₂) (hYX : Y₁ * A₁₂ = A₂₁ * X₁) :
    (A₂₂ - A₂₁ * X₁ - Z₂ * (A₂₂ - A₂₁ * X₁) * Z₂ᵀ) +
      (Z₂ * A₂₁ - (Y₁ * Z₁ - Rmat) * A₁₁) * (Z₁ᵀ * X₁ - Rmatᵀ - X₁ * Z₂ᵀ) =
      (A₂₂ - ((Rmat * A₁₁ + Z₂ * A₂₁) * Rmatᵀ + (Rmat * A₁₂ + Z₂ * A₂₂) * Z₂ᵀ)) -
        Y₁ * (A₁₂ - (Z₁ * A₁₁ * Rmatᵀ + Z₁ * A₁₂ * Z₂ᵀ)) -
        (A₂₁ - (Rmat * A₁₁ * Z₁ᵀ + Z₂ * A₂₁ * Z₁ᵀ)) * X₁ +
        Y₁ * (A₁₁ - Z₁ * A₁₁ * Z₁ᵀ) * X₁ := by
  have hAXZ : A₁₁ * (X₁ * Z₂ᵀ) = A₁₂ * Z₂ᵀ := by rw [← Matrix.mul_assoc, hAX]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc, hAX, hAXZ, hYX]
  abel

/-- Exact `dispPlus` generator of the Schur complement `S = A₂₂ - A₂₁ A₁₁⁻¹ A₁₂` (width `α + 1`). -/
theorem dispPlus_schur_eq {F : Type} [Field F] {k₁ k₂ q s α : ℕ}
    (h : k₁ + k₂ = q) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (A : Matrix (Fin (q * s)) (Fin (q * s)) F) (g : DispGen q s α F)
    (hg : dispPlus A = dispOuter g)
    (hA₁₁ : IsUnit (A.submatrix (blockSplitEquiv h s ∘ Sum.inl)
      (blockSplitEquiv h s ∘ Sum.inl))) :
    let e := blockSplitEquiv h s
    let A₁₁ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
    let A₁₂ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
    let A₂₁ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
    let A₂₂ := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    let S := A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂
    let Z₁ : Matrix (Fin (k₁ * s)) (Fin (k₁ * s)) F := blockShift k₁ s
    let Z₂ : Matrix (Fin (k₂ * s)) (Fin (k₂ * s)) F := blockShift k₂ s
    let e0₁ : Matrix (Fin (k₁ * s)) (Fin s) F := blockUnitCol ⟨0, hk₁⟩
    let eL₁ : Matrix (Fin (k₁ * s)) (Fin s) F := blockUnitCol ⟨k₁ - 1, by omega⟩
    let e0₂ : Matrix (Fin (k₂ * s)) (Fin s) F := blockUnitCol ⟨0, hk₂⟩
    let X₁ := A₁₁⁻¹ * A₁₂
    let Y₁ := A₂₁ * A₁₁⁻¹
    let G₁ : Fin α → Matrix (Fin (k₁ * s)) (Fin s) F :=
      fun l => blockColOf fun i => g.G l ⟨i.1, by omega⟩
    let G₂ : Fin α → Matrix (Fin (k₂ * s)) (Fin s) F :=
      fun l => blockColOf fun i => g.G l ⟨k₁ + i.1, by omega⟩
    let H₁ : Fin α → Matrix (Fin s) (Fin (k₁ * s)) F :=
      fun l => blockRowOf fun j => g.H l ⟨j.1, by omega⟩
    let H₂ : Fin α → Matrix (Fin s) (Fin (k₂ * s)) F :=
      fun l => blockRowOf fun j => g.H l ⟨k₁ + j.1, by omega⟩
    let ell : Matrix (Fin (k₂ * s)) (Fin s) F :=
      Z₂ * (A₂₁ * eL₁) - Y₁ * (Z₁ * (A₁₁ * eL₁)) + e0₂ * (eL₁ᵀ * (A₁₁ * eL₁))
    let rRow : Matrix (Fin s) (Fin (k₂ * s)) F :=
      e0₂ᵀ + (eL₁ᵀ * X₁) * Z₂ᵀ
    let gS : DispGen k₂ s (α + 1) F :=
      { G := fun l =>
          if hl : l.1 < α then toBlockCol (G₂ ⟨l.1, hl⟩ - Y₁ * G₁ ⟨l.1, hl⟩)
          else toBlockCol ell
        H := fun l =>
          if hl : l.1 < α then
            fun j => (toBlockCol ((H₂ ⟨l.1, hl⟩ - (H₁ ⟨l.1, hl⟩ * e0₁) * (e0₁ᵀ * X₁) -
              (H₁ ⟨l.1, hl⟩ * Z₁ * X₁) * Z₂ᵀ)ᵀ) j)ᵀ
          else fun j => (toBlockCol rRowᵀ j)ᵀ }
    dispPlus S = dispOuter gS := by
  intro e A₁₁ A₁₂ A₂₁ A₂₂ S Z₁ Z₂ e0₁ eL₁ e0₂ X₁ Y₁ G₁ G₂ H₁ H₂ ell rRow gS
  have hAA : A₁₁⁻¹ * A₁₁ = 1 :=
    Matrix.nonsing_inv_mul A₁₁ ((Matrix.isUnit_iff_isUnit_det A₁₁).mp hA₁₁)
  have hAA' : A₁₁ * A₁₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A₁₁ ((Matrix.isUnit_iff_isUnit_det A₁₁).mp hA₁₁)
  let Rmat : Matrix (Fin (k₂ * s)) (Fin (k₁ * s)) F := blockCorner hk₁ hk₂
  have hR_eq : Rmat = e0₂ * eL₁ᵀ := by
    simp only [Rmat, blockCorner, e0₂, eL₁, blockUnitCol_transpose]
  have hZ₁_eL : Z₁ * eL₁ = 0 := blockShift_mul_unitCol_last hk₁
  have heL_Z₁T : eL₁ᵀ * Z₁ᵀ = 0 := by rw [← Matrix.transpose_mul, hZ₁_eL, Matrix.transpose_zero]
  have hZ₁Z₁T : Z₁ * Z₁ᵀ = 1 - e0₁ * e0₁ᵀ := by
    simpa only [Z₁, e0₁, blockUnitCol_transpose] using
      blockShift_mul_transpose (R := F) (s := s) hk₁
  have hZ₁TZ₁ : Z₁ᵀ * Z₁ = 1 - eL₁ * eL₁ᵀ := by
    simpa only [Z₁, eL₁, blockUnitCol_transpose] using
      blockShift_transpose_mul (R := F) (s := s) hk₁
  have heLT_eL : eL₁ᵀ * eL₁ = 1 := by
    ext a b
    simp only [eL₁, blockUnitCol, Matrix.mul_apply, Matrix.transpose_apply, blockColOf_entry]
    rw [← (blockIdxEquiv k₁ s).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single ⟨k₁ - 1, by omega⟩]
    · by_cases hab : a = b <;> simp [Matrix.one_apply, hab, eq_comm]
    · intro k _ hk; exact Finset.sum_eq_zero fun x _ => by simp [hk]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hA_blk : A.submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext r c; rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂ <;> rfl
  have hZ_blk : (blockShift (R := F) q s).submatrix e e = Matrix.fromBlocks Z₁ 0 Rmat Z₂ :=
    blockShift_submatrix_split h hk₁ hk₂
  have hZT_blk : (blockShift (R := F) q s)ᵀ.submatrix e e = Matrix.fromBlocks Z₁ᵀ Rmatᵀ 0 Z₂ᵀ := by
    ext r c
    have h1 := congrFun (congrFun hZ_blk c) r
    rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂ <;> simpa using h1
  have hmul_blk : (blockShift q s * A * (blockShift q s)ᵀ).submatrix e e =
      Matrix.fromBlocks Z₁ 0 Rmat Z₂ * Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        Matrix.fromBlocks Z₁ᵀ Rmatᵀ 0 Z₂ᵀ := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ e, ← Matrix.submatrix_mul_equiv _ _ _ e,
      hZ_blk, hA_blk, hZT_blk]
  have hout_blk : (dispOuter g).submatrix e e =
      Matrix.fromBlocks (∑ l : Fin α, G₁ l * H₁ l) (∑ l : Fin α, G₁ l * H₂ l)
        (∑ l : Fin α, G₂ l * H₁ l) (∑ l : Fin α, G₂ l * H₂ l) := by
    ext r c
    rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
    · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective r₁
      obtain ⟨⟨j, b⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective c₁
      simp [Matrix.submatrix_apply, e, blockSplitEquiv_inl_blockIdx, dispOuter,
        blockColOf_mul_blockRowOf_apply, G₁, H₁]
    · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective r₁
      obtain ⟨⟨j, b⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective c₂
      simp [Matrix.submatrix_apply, e, blockSplitEquiv_inl_blockIdx, blockSplitEquiv_inr_blockIdx,
        dispOuter, blockColOf_mul_blockRowOf_apply, G₁, H₂]
    · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective r₂
      obtain ⟨⟨j, b⟩, rfl⟩ := (blockIdxEquiv k₁ s).surjective c₁
      simp [Matrix.submatrix_apply, e, blockSplitEquiv_inl_blockIdx, blockSplitEquiv_inr_blockIdx,
        dispOuter, blockColOf_mul_blockRowOf_apply, G₂, H₁]
    · obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective r₂
      obtain ⟨⟨j, b⟩, rfl⟩ := (blockIdxEquiv k₂ s).surjective c₂
      simp [Matrix.submatrix_apply, e, blockSplitEquiv_inr_blockIdx, dispOuter,
        blockColOf_mul_blockRowOf_apply, G₂, H₂]
  have hdisp_blk : (dispPlus A).submatrix e e = (dispOuter g).submatrix e e := by rw [hg]
  have hds : (dispPlus A).submatrix e e =
      A.submatrix e e - (blockShift q s * A * (blockShift q s)ᵀ).submatrix e e := rfl
  have hfb_sub : ∀ (P₁₁ Q₁₁ : Matrix (Fin (k₁ * s)) (Fin (k₁ * s)) F)
      (P₁₂ Q₁₂ : Matrix (Fin (k₁ * s)) (Fin (k₂ * s)) F)
      (P₂₁ Q₂₁ : Matrix (Fin (k₂ * s)) (Fin (k₁ * s)) F)
      (P₂₂ Q₂₂ : Matrix (Fin (k₂ * s)) (Fin (k₂ * s)) F),
      Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ - Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ =
        Matrix.fromBlocks (P₁₁ - Q₁₁) (P₁₂ - Q₁₂) (P₂₁ - Q₂₁) (P₂₂ - Q₂₂) := by
    intro P₁₁ Q₁₁ P₁₂ Q₁₂ P₂₁ Q₂₁ P₂₂ Q₂₂
    ext r c; rcases r with r | r <;> rcases c with c | c <;> rfl
  rw [hds, hA_blk, hmul_blk, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, hfb_sub, hout_blk] at hdisp_blk
  obtain ⟨hb11', hb12', hb21', hb22'⟩ := Matrix.fromBlocks_inj.mp hdisp_blk
  have hb11 : A₁₁ - Z₁ * A₁₁ * Z₁ᵀ = ∑ l : Fin α, G₁ l * H₁ l := by
    simpa [Matrix.mul_assoc] using hb11'
  have hb12 : A₁₂ - (Z₁ * A₁₁ * Rmatᵀ + Z₁ * A₁₂ * Z₂ᵀ) = ∑ l : Fin α, G₁ l * H₂ l := by
    simpa [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add] using hb12'
  have hb21 : A₂₁ - (Rmat * A₁₁ * Z₁ᵀ + Z₂ * A₂₁ * Z₁ᵀ) = ∑ l : Fin α, G₂ l * H₁ l := by
    simpa [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add] using hb21'
  have hb22 : A₂₂ - ((Rmat * A₁₁ + Z₂ * A₂₁) * Rmatᵀ + (Rmat * A₁₂ + Z₂ * A₂₂) * Z₂ᵀ) =
      ∑ l : Fin α, G₂ l * H₂ l := by
    simpa [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add] using hb22'
  -- Factor `L_diff * R_diff`
  let Ldiff : Matrix (Fin (k₂ * s)) (Fin (k₁ * s)) F :=
    Z₂ * A₂₁ - (Y₁ * Z₁ - Rmat) * A₁₁
  let Rdiff : Matrix (Fin (k₁ * s)) (Fin (k₂ * s)) F :=
    Z₁ᵀ * X₁ - Rmatᵀ - X₁ * Z₂ᵀ
  have hYA : Y₁ * A₁₁ = A₂₁ := by simp only [Y₁, Matrix.mul_assoc, hAA, Matrix.mul_one]
  have hAX : A₁₁ * X₁ = A₁₂ := by simp only [X₁, ← Matrix.mul_assoc, hAA', Matrix.one_mul]
  have hYX : Y₁ * A₁₂ = A₂₁ * X₁ := by simp only [Y₁, X₁, Matrix.mul_assoc]
  have hS_eq : S = A₂₂ - A₂₁ * X₁ := by simp only [S, X₁, Matrix.mul_assoc]
  have hmain_id : dispPlus S + Ldiff * Rdiff =
      ∑ l : Fin α, (G₂ l - Y₁ * G₁ l) * (H₂ l - H₁ l * X₁) := by
    have hrhs : (∑ l : Fin α, (G₂ l - Y₁ * G₁ l) * (H₂ l - H₁ l * X₁)) =
        (∑ l : Fin α, G₂ l * H₂ l) - Y₁ * (∑ l : Fin α, G₁ l * H₂ l) -
        (∑ l : Fin α, G₂ l * H₁ l) * X₁ + Y₁ * (∑ l : Fin α, G₁ l * H₁ l) * X₁ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Finset.sum_sub_distrib, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]
      abel
    rw [hrhs, ← hb11, ← hb12, ← hb21, ← hb22, hS_eq]
    exact schur_disp_main_id A₁₁ A₁₂ A₂₁ A₂₂ Z₁ Z₂ Rmat X₁ Y₁ hAX hYX
  have hLdiff_Z₁T : Ldiff * Z₁ᵀ = -∑ l : Fin α, (G₂ l - Y₁ * G₁ l) * H₁ l := by
    have h1 : (∑ l : Fin α, (G₂ l - Y₁ * G₁ l) * H₁ l) =
        (∑ l : Fin α, G₂ l * H₁ l) - Y₁ * (∑ l : Fin α, G₁ l * H₁ l) := by
      simp only [Matrix.sub_mul, Finset.sum_sub_distrib, Matrix.mul_sum, Matrix.mul_assoc]
    rw [h1, ← hb21, ← hb11]
    simp only [Ldiff, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hYA]
    abel
  have hLdiff_eL : Ldiff * eL₁ = ell := by
    simp only [Ldiff, ell, hR_eq, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hLdiff_decomp : Ldiff = -(∑ l : Fin α, (G₂ l - Y₁ * G₁ l) * (H₁ l * Z₁)) + ell * eL₁ᵀ := by
    calc Ldiff = Ldiff * (Z₁ᵀ * Z₁) + Ldiff * (eL₁ * eL₁ᵀ) := by
            rw [hZ₁TZ₁, Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
      _ = (Ldiff * Z₁ᵀ) * Z₁ + (Ldiff * eL₁) * eL₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = -(∑ l : Fin α, (G₂ l - Y₁ * G₁ l) * (H₁ l * Z₁)) + ell * eL₁ᵀ := by
            rw [hLdiff_Z₁T, hLdiff_eL, Matrix.neg_mul, Matrix.sum_mul]
            congr 2; refine Finset.sum_congr rfl fun l _ => Matrix.mul_assoc _ _ _
  have hZ₁_Rdiff : Z₁ * Rdiff = X₁ - e0₁ * (e0₁ᵀ * X₁) - Z₁ * X₁ * Z₂ᵀ := by
    have hZ₁R : Z₁ * Rmatᵀ = 0 := by
      rw [hR_eq, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, hZ₁_eL,
        Matrix.zero_mul]
    rw [show Rdiff = Z₁ᵀ * X₁ - Rmatᵀ - X₁ * Z₂ᵀ from rfl, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc, hZ₁Z₁T, hZ₁R, sub_zero, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Z₁ X₁ Z₂ᵀ]
  have heL_Rdiff : eL₁ᵀ * Rdiff = -rRow := by
    have heLR : eL₁ᵀ * Rmatᵀ = e0₂ᵀ := by
      rw [hR_eq, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, heLT_eL,
        Matrix.one_mul]
    rw [show Rdiff = Z₁ᵀ * X₁ - Rmatᵀ - X₁ * Z₂ᵀ from rfl, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc, heL_Z₁T, Matrix.zero_mul, heLR, zero_sub, sub_eq_add_neg, ← neg_add,
      ← Matrix.mul_assoc]
  have hrow : ∀ X : Matrix (Fin s) (Fin (k₂ * s)) F,
      blockRowOf (fun j => (toBlockCol Xᵀ j)ᵀ) = X := fun X => by
    ext a c; simp [blockRowOf_entry, toBlockCol_apply]
  have hout_gS : dispOuter gS =
      (∑ l : Fin α, (G₂ l - Y₁ * G₁ l) *
        (H₂ l - (H₁ l * e0₁) * (e0₁ᵀ * X₁) - (H₁ l * Z₁ * X₁) * Z₂ᵀ)) +
      ell * rRow := by
    rw [dispOuter, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hG : blockColOf (gS.G l.castSucc) = G₂ l - Y₁ * G₁ l := by
        simp only [gS, Fin.val_castSucc, dite_eq_left l.2, blockColOf_toBlockCol]
      have hH : blockRowOf (gS.H l.castSucc) =
          H₂ l - (H₁ l * e0₁) * (e0₁ᵀ * X₁) - (H₁ l * Z₁ * X₁) * Z₂ᵀ := by
        simp only [gS, Fin.val_castSucc, dite_eq_left l.2]
        exact hrow _
      rw [hG, hH]
    · have hnot : ¬ (Fin.last α).1 < α := by simp
      have hG : blockColOf (gS.G (Fin.last α)) = ell := by
        simp only [gS, dite_eq_right hnot, blockColOf_toBlockCol]
      have hH : blockRowOf (gS.H (Fin.last α)) = rRow := by
        simp only [gS, dite_eq_right hnot]
        exact hrow _
      rw [hG, hH]
  rw [hout_gS]
  have hdisp_eq : dispPlus S =
      (∑ l : Fin α, (G₂ l - Y₁ * G₁ l) * (H₂ l - H₁ l * X₁)) - Ldiff * Rdiff := by
    rw [← hmain_id, add_sub_cancel_right]
  rw [hdisp_eq, hLdiff_decomp, Matrix.add_mul, Matrix.neg_mul, Matrix.sum_mul, sub_add_eq_sub_sub,
    sub_neg_eq_add, ← Finset.sum_add_distrib]
  have h1 : ∀ l : Fin α,
      (G₂ l - Y₁ * G₁ l) * (H₂ l - H₁ l * X₁) +
        (G₂ l - Y₁ * G₁ l) * (H₁ l * Z₁) * Rdiff =
      (G₂ l - Y₁ * G₁ l) *
        (H₂ l - (H₁ l * e0₁) * (e0₁ᵀ * X₁) - (H₁ l * Z₁ * X₁) * Z₂ᵀ) := fun l => by
    rw [Matrix.mul_assoc (G₂ l - Y₁ * G₁ l), ← Matrix.mul_add]
    congr 1
    rw [Matrix.mul_assoc (H₁ l) Z₁ Rdiff, hZ₁_Rdiff, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  simp only [h1, Matrix.mul_assoc ell eL₁ᵀ Rdiff, heL_Rdiff, Matrix.mul_neg, sub_neg_eq_add]

/-! ### Fast monadic application of displacement-structured matrices -/

/-- Sum `α` matrices of size `m × n` sequentially in `FreeM (FieldOpQuery F)`. -/
def matSumRectFinM {F : Type} [Zero F] {m n : ℕ} :
    {α : ℕ} → (Fin α → Matrix (Fin m) (Fin n) F) → FreeM (FieldOpQuery F) (Matrix (Fin m) (Fin n) F)
  | 0, _ => pure 0
  | _ + 1, f => do
      let tail ← matSumRectFinM fun i => f i.succ
      matAddM (f 0) tail

theorem eval_matSumRectFinM {F : Type} [Field F] [DecidableEq F] {m n : ℕ} :
    ∀ {α : ℕ} (f : Fin α → Matrix (Fin m) (Fin n) F),
      (matSumRectFinM f).eval fieldOpOracle = ∑ i : Fin α, f i
  | 0, _ => by simp [matSumRectFinM]
  | _ + 1, f => by
      simp only [matSumRectFinM, eval_bind, eval_matAddM, eval_matSumRectFinM, Fin.sum_univ_succ]

theorem countQueries_matSumRectFinM {F : Type} [Field F] [DecidableEq F] {m n : ℕ} :
    ∀ {α : ℕ} (f : Fin α → Matrix (Fin m) (Fin n) F),
      (matSumRectFinM f).countQueries fieldOpOracle = α * (m * n)
  | 0, _ => by simp [matSumRectFinM, countQueries]
  | α + 1, f => by
      have ih := countQueries_matSumRectFinM (fun i : Fin α => f i.succ)
      simp only [matSumRectFinM, countQueries_eq_cost_one, cost_bind] at ih ⊢
      have hadd : (matAddM (f 0)
          ((matSumRectFinM fun i : Fin α => f i.succ).eval fieldOpOracle)).cost
          fieldOpOracle (fun _ => (1 : ℕ)) = m * n := countQueries_matAddM _ _
      rw [ih, hadd]
      ring

/-- Fast application of `matOfDispPlus g` to a `(q * s) × s` block `X` via `2 * α` calls to
`fastPolyMatMulM`. -/
noncomputable def applyDispPlusM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s α : ℕ}
    (g : DispGen q s α F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin (q * s)) (Fin s) F) := do
  let terms ← seqFinM fun l : Fin α => do
    let W ← applyBlockUpperTriToeplitzM hmm (g.H l) X
    applyBlockLowerTriToeplitzM hmm (g.G l) W
  matSumRectFinM terms

theorem eval_applyDispPlusM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s α : ℕ}
    (g : DispGen q s α F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    (applyDispPlusM hmm g X).eval fieldOpOracle = matOfDispPlus g * X := by
  simp only [applyDispPlusM, eval_bind, eval_seqFinM, eval_applyBlockUpperTriToeplitzM,
    eval_applyBlockLowerTriToeplitzM, eval_matSumRectFinM, matOfDispPlus, Matrix.sum_mul,
    Matrix.mul_assoc]

theorem countQueries_applyDispPlusM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {q s α : ℕ} (hs : 1 ≤ s)
    (g : DispGen q s α F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    ((applyDispPlusM hmm g X).countQueries fieldOpOracle : ℝ) ≤
      2883 * (α : ℝ) * ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) := by
  have hsq : ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hpow : (s : ℝ) ^ (2 : ℝ) ≤ (s : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hs1 hω
    rw [Real.rpow_two] at hpow
    have hnn : 0 ≤ (s : ℝ) ^ ω := by positivity
    push_cast; nlinarith
  have hlog3 : (1 : ℝ) ≤ ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
  simp only [applyDispPlusM, countQueries_eq_cost_one, cost_bind, cost_seqFinM]
  have hterms : (((∑ l : Fin α,
      ((applyBlockUpperTriToeplitzM hmm (g.H l) X).cost fieldOpOracle (fun _ => (1 : ℕ)) +
       (applyBlockLowerTriToeplitzM hmm (g.G l)
         ((applyBlockUpperTriToeplitzM hmm (g.H l) X).eval fieldOpOracle)).cost fieldOpOracle
         (fun _ => (1 : ℕ)))) : ℕ) : ℝ) ≤
      2882 * (α : ℝ) * ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _l : Fin α, (2882 * ((q + 1 : ℕ) : ℝ) *
            ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω)) :=
          Finset.sum_le_sum fun l _ => by
            rw [Nat.cast_add]
            have h1 := countQueries_applyBlockUpperTriToeplitzM_le hmm hω hc hs (g.H l) X
            have h2 := countQueries_applyBlockLowerTriToeplitzM_le hmm hω hc hs (g.G l)
              ((applyBlockUpperTriToeplitzM hmm (g.H l) X).eval fieldOpOracle)
            simp only [countQueries_eq_cost_one] at h1 h2
            linarith
      _ = 2882 * (α : ℝ) * ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
            (c * (s : ℝ) ^ ω) := by simp; ring
  have hsum_c : ∀ (T : Fin α → Matrix (Fin (q * s)) (Fin s) F),
      (matSumRectFinM T).cost fieldOpOracle (fun _ => (1 : ℕ)) = α * (q * s * s) :=
    fun T => countQueries_matSumRectFinM T
  have hsum_R : ((α * (q * s * s) : ℕ) : ℝ) ≤
      (α : ℝ) * ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
    have hq_le : (q : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hnn_cs : 0 ≤ c * (s : ℝ) ^ ω := by positivity
    have h1 : (q : ℝ) * ((s * s : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) :=
      mul_le_mul hq_le hsq (by positivity) (by positivity)
    have h2 : ((q + 1 : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) ≤
        ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
      have : 0 ≤ ((q + 1 : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) := by positivity
      nlinarith
    have h3 : (α : ℝ) * ((q : ℝ) * ((s * s : ℕ) : ℝ)) ≤
        (α : ℝ) * (((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
          (c * (s : ℝ) ^ ω)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have hcast : ((α * (q * s * s) : ℕ) : ℝ) = (α : ℝ) * ((q : ℝ) * ((s * s : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hcast]; linarith
  rw [Nat.cast_add, hsum_c]
  linarith

/-- Fast application of `matOfDispMinus g` to a `(q * s) × s` block `X` via `2 * α` calls to
`fastPolyMatMulM`. -/
noncomputable def applyDispMinusM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s α : ℕ}
    (g : DispGen q s α F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin (q * s)) (Fin s) F) := do
  let terms ← seqFinM fun l : Fin α => do
    let W ← applyBlockLowerTriToeplitzM hmm (revBlocks (g.H l)) X
    applyBlockUpperTriToeplitzM hmm (revBlocks (g.G l)) W
  matSumRectFinM terms

theorem eval_applyDispMinusM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s α : ℕ}
    (g : DispGen q s α F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    (applyDispMinusM hmm g X).eval fieldOpOracle = matOfDispMinus g * X := by
  simp only [applyDispMinusM, eval_bind, eval_seqFinM, eval_applyBlockLowerTriToeplitzM,
    eval_applyBlockUpperTriToeplitzM, eval_matSumRectFinM, matOfDispMinus, Matrix.sum_mul,
    Matrix.mul_assoc]

theorem countQueries_applyDispMinusM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {q s α : ℕ} (hs : 1 ≤ s)
    (g : DispGen q s α F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    ((applyDispMinusM hmm g X).countQueries fieldOpOracle : ℝ) ≤
      2883 * (α : ℝ) * ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) := by
  have hsq : ((s * s : ℕ) : ℝ) ≤ c * (s : ℝ) ^ ω := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hpow : (s : ℝ) ^ (2 : ℝ) ≤ (s : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hs1 hω
    rw [Real.rpow_two] at hpow
    have hnn : 0 ≤ (s : ℝ) ^ ω := by positivity
    push_cast; nlinarith
  have hlog3 : (1 : ℝ) ≤ ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
  simp only [applyDispMinusM, countQueries_eq_cost_one, cost_bind, cost_seqFinM]
  have hterms : (((∑ l : Fin α,
      ((applyBlockLowerTriToeplitzM hmm (revBlocks (g.H l)) X).cost fieldOpOracle
          (fun _ => (1 : ℕ)) +
       (applyBlockUpperTriToeplitzM hmm (revBlocks (g.G l))
         ((applyBlockLowerTriToeplitzM hmm (revBlocks (g.H l)) X).eval fieldOpOracle)).cost
         fieldOpOracle (fun _ => (1 : ℕ)))) : ℕ) : ℝ) ≤
      2882 * (α : ℝ) * ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
        (c * (s : ℝ) ^ ω) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _l : Fin α, (2882 * ((q + 1 : ℕ) : ℝ) *
            ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω)) :=
          Finset.sum_le_sum fun l _ => by
            rw [Nat.cast_add]
            have h1 := countQueries_applyBlockLowerTriToeplitzM_le hmm hω hc hs
              (revBlocks (g.H l)) X
            have h2 := countQueries_applyBlockUpperTriToeplitzM_le hmm hω hc hs
              (revBlocks (g.G l))
              ((applyBlockLowerTriToeplitzM hmm (revBlocks (g.H l)) X).eval fieldOpOracle)
            simp only [countQueries_eq_cost_one] at h1 h2
            linarith
      _ = 2882 * (α : ℝ) * ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
            (c * (s : ℝ) ^ ω) := by simp; ring
  have hsum_c : ∀ (T : Fin α → Matrix (Fin (q * s)) (Fin s) F),
      (matSumRectFinM T).cost fieldOpOracle (fun _ => (1 : ℕ)) = α * (q * s * s) :=
    fun T => countQueries_matSumRectFinM T
  have hsum_R : ((α * (q * s * s) : ℕ) : ℝ) ≤
      (α : ℝ) * ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
    have hq_le : (q : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : (q : ℝ) * ((s * s : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) :=
      mul_le_mul hq_le hsq (by positivity) (by positivity)
    have h2 : ((q + 1 : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) ≤
        ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
      have : 0 ≤ ((q + 1 : ℕ) : ℝ) * (c * (s : ℝ) ^ ω) := by positivity
      nlinarith
    have h3 : (α : ℝ) * ((q : ℝ) * ((s * s : ℕ) : ℝ)) ≤
        (α : ℝ) * (((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 *
          (c * (s : ℝ) ^ ω)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have hcast : ((α * (q * s * s) : ℕ) : ℝ) = (α : ℝ) * ((q : ℝ) * ((s * s : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hcast]; linarith
  rw [Nat.cast_add, hsum_c]
  linarith

end Papers.arxiv_2607_05800
