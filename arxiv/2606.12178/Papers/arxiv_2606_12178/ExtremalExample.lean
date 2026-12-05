module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Lobatskii, Yakov Shubin, "On the
   maximum number of vectors in $\{0,\pm1\}^n$ with forbidden inner products", arXiv:2606.12178,
   https://arxiv.org/abs/2606.12178. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12178.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Configuration of Size `8n - 48`

Formalizes Section 3 of Lobatskii and Shubin (`arXiv:2606.12178`): an explicit suitable family
`M ⊂ {0, ±1}^n` of size `8n - 48` for `n > 6`, built from head blocks `H₁, H₂` and tail `P'`.
Also proves joint non-vacuity of `IsSuitable`, `IsSnake`, and `IsSerpentarium` for `10 ≤ n`.

## Source correspondence

`eng_main.tex`, Section 3 (`P'`, `H_1`, `H_2`, `\mathcal{M}`).
-/

public section

namespace Papers.arxiv_2606_12178

/-! ### Tail positions `P'` -/

/-- The set `P'` of positive unit vectors supported on coordinates `i ≥ 6`. -/
def tailPositions (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ.filter fun i : Fin n ↦ 6 ≤ i.val).image unitPos

theorem tailPositions_def (n : ℕ) :
    tailPositions n = (Finset.univ.filter fun i : Fin n ↦ 6 ≤ i.val).image unitPos := by rfl

theorem mem_tailPositions_iff {n : ℕ} {a : Fin n → ℤ} :
    a ∈ tailPositions n ↔ ∃ i : Fin n, 6 ≤ i.val ∧ a = unitPos i := by
  rw [tailPositions_def, Finset.mem_image]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩⟩

@[simp] theorem unitPos_mem_tailPositions_iff {n : ℕ} {i : Fin n} :
    unitPos i ∈ tailPositions n ↔ 6 ≤ i.val := by
  rw [mem_tailPositions_iff]
  refine ⟨fun ⟨j, hj, hij⟩ ↦ ?_, fun hi ↦ ⟨i, hi, rfl⟩⟩; rw [unitPos_inj] at hij; omega

theorem tailPositions_subset_positions (n : ℕ) : tailPositions n ⊆ positions n := by
  intro a ha; rcases mem_tailPositions_iff.mp ha with ⟨i, _, rfl⟩; exact unitPos_mem_positions i

theorem isTernarySeq_of_mem_tailPositions {n : ℕ} {a : Fin n → ℤ} (ha : a ∈ tailPositions n) :
    Combinatorics.IsTernarySeq a :=
  isTernarySeq_of_mem_positions (tailPositions_subset_positions n ha)

theorem dotProduct_self_of_mem_tailPositions {n : ℕ} {a : Fin n → ℤ} (ha : a ∈ tailPositions n) :
    a ⬝ᵥ a = 1 :=
  dotProduct_self_of_mem_positions (tailPositions_subset_positions n ha)

theorem neg_not_mem_tailPositions {n : ℕ} {a : Fin n → ℤ} (ha : a ∈ tailPositions n) :
    -a ∉ tailPositions n := by
  rcases mem_tailPositions_iff.mp ha with ⟨i, _, rfl⟩
  intro hneg; rcases mem_tailPositions_iff.mp hneg with ⟨j, _, hj⟩
  exact unitPos_ne_neg_unitPos j i hj.symm

theorem card_tailPositions {n : ℕ} (hn : 6 ≤ n) : (tailPositions n).card = n - 6 := by
  rw [tailPositions_def, Finset.card_image_of_injective _ (fun _ _ h ↦ unitPos_inj.mp h)]
  have himg : Finset.univ.filter (fun i : Fin n ↦ 6 ≤ i.val) =
      (Finset.univ : Finset (Fin (n - 6))).image fun k ↦ ⟨k.val + 6, by omega⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hi ↦ ⟨⟨i.val - 6, by omega⟩, Fin.ext (by simp [Nat.sub_add_cancel hi])⟩, ?_⟩
    rintro ⟨k, rfl⟩; simp
  rw [himg, Finset.card_image_of_injective, Finset.card_fin]
  intro k₁ k₂ hk; exact Fin.ext (by have := congrArg Fin.val hk; dsimp at this; omega)

theorem dotProduct_eq_ite_of_mem_tailPositions {n : ℕ} {a b : Fin n → ℤ}
    (ha : a ∈ tailPositions n) (hb : b ∈ tailPositions n) : a ⬝ᵥ b = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp [dotProduct_self_of_mem_tailPositions ha]
  · have hz := (dotProduct_eq_zero_iff_of_mem_positions (tailPositions_subset_positions n ha)
      (tailPositions_subset_positions n hb)).mpr
      ⟨hab, fun h ↦ neg_not_mem_tailPositions hb (h ▸ ha)⟩
    simp [hab, hz]

/-! ### Head blocks `H₁` and `H₂` -/

/-- The `k`-th row `g_{k+1}` of `H₁`, supported on coordinates `{0, 1, 2}`. -/
def hadamardHead1 (n : ℕ) (k : Fin 4) : Fin n → ℤ := fun i ↦
  if i.val = 0 then (if k.val = 0 ∨ k.val = 1 then 1 else -1)
  else if i.val = 1 then (if k.val = 0 ∨ k.val = 2 then 1 else -1)
  else if i.val = 2 then (if k.val = 0 ∨ k.val = 3 then 1 else -1) else 0

theorem hadamardHead1_def (n : ℕ) (k : Fin 4) :
    hadamardHead1 n k = fun i ↦
      if i.val = 0 then (if k.val = 0 ∨ k.val = 1 then 1 else -1)
      else if i.val = 1 then (if k.val = 0 ∨ k.val = 2 then 1 else -1)
      else if i.val = 2 then (if k.val = 0 ∨ k.val = 3 then 1 else -1) else 0 := by rfl

theorem hadamardHead1_apply (n : ℕ) (k : Fin 4) (i : Fin n) :
    hadamardHead1 n k i =
      if i.val = 0 then (if k.val = 0 ∨ k.val = 1 then 1 else -1)
      else if i.val = 1 then (if k.val = 0 ∨ k.val = 2 then 1 else -1)
      else if i.val = 2 then (if k.val = 0 ∨ k.val = 3 then 1 else -1) else 0 := by rfl

/-- The `k`-th row `h_{k+1}` of `H₂`, supported on coordinates `{3, 4, 5}`. -/
def hadamardHead2 (n : ℕ) (k : Fin 4) : Fin n → ℤ := fun i ↦
  if i.val = 3 then (if k.val = 0 ∨ k.val = 1 then 1 else -1)
  else if i.val = 4 then (if k.val = 0 ∨ k.val = 2 then 1 else -1)
  else if i.val = 5 then (if k.val = 0 ∨ k.val = 3 then 1 else -1) else 0

theorem hadamardHead2_def (n : ℕ) (k : Fin 4) :
    hadamardHead2 n k = fun i ↦
      if i.val = 3 then (if k.val = 0 ∨ k.val = 1 then 1 else -1)
      else if i.val = 4 then (if k.val = 0 ∨ k.val = 2 then 1 else -1)
      else if i.val = 5 then (if k.val = 0 ∨ k.val = 3 then 1 else -1) else 0 := by rfl

theorem hadamardHead2_apply (n : ℕ) (k : Fin 4) (i : Fin n) :
    hadamardHead2 n k i =
      if i.val = 3 then (if k.val = 0 ∨ k.val = 1 then 1 else -1)
      else if i.val = 4 then (if k.val = 0 ∨ k.val = 2 then 1 else -1)
      else if i.val = 5 then (if k.val = 0 ∨ k.val = 3 then 1 else -1) else 0 := by rfl

/-- The `4 × n` matrix `H₁` whose rows are `hadamardHead1 n k`. -/
def hadamardMatrix1 (n : ℕ) : Matrix (Fin 4) (Fin n) ℤ := Matrix.of (hadamardHead1 n)

theorem hadamardMatrix1_def (n : ℕ) : hadamardMatrix1 n = Matrix.of (hadamardHead1 n) := by rfl

@[simp] theorem hadamardMatrix1_apply (n : ℕ) (k : Fin 4) (i : Fin n) :
    hadamardMatrix1 n k i = hadamardHead1 n k i := by rfl

/-- The `4 × n` matrix `H₂` whose rows are `hadamardHead2 n k`. -/
def hadamardMatrix2 (n : ℕ) : Matrix (Fin 4) (Fin n) ℤ := Matrix.of (hadamardHead2 n)

theorem hadamardMatrix2_def (n : ℕ) : hadamardMatrix2 n = Matrix.of (hadamardHead2 n) := by rfl

@[simp] theorem hadamardMatrix2_apply (n : ℕ) (k : Fin 4) (i : Fin n) :
    hadamardMatrix2 n k i = hadamardHead2 n k i := by rfl

theorem hadamardHead1_apply_of_three_le {n : ℕ} (k : Fin 4) {i : Fin n} (hi : 3 ≤ i.val) :
    hadamardHead1 n k i = 0 := by rw [hadamardHead1_apply]; split_ifs <;> omega

theorem hadamardHead2_apply_of_lt_three_or_six_le {n : ℕ} (k : Fin 4) {i : Fin n}
    (hi : i.val < 3 ∨ 6 ≤ i.val) : hadamardHead2 n k i = 0 := by
  rw [hadamardHead2_apply]; split_ifs <;> omega

theorem isTernarySeq_hadamardHead1 (n : ℕ) (k : Fin 4) :
    Combinatorics.IsTernarySeq (hadamardHead1 n k) := by
  rw [Combinatorics.isTernarySeq_iff]; intro i; rw [hadamardHead1_apply]; split_ifs <;> simp

theorem isTernarySeq_hadamardHead2 (n : ℕ) (k : Fin 4) :
    Combinatorics.IsTernarySeq (hadamardHead2 n k) := by
  rw [Combinatorics.isTernarySeq_iff]; intro i; rw [hadamardHead2_apply]; split_ifs <;> simp

private theorem sum_fin_three {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (f : Fin n → ℤ) (hf : ∀ i : Fin n, i ≠ a → i ≠ b → i ≠ c → f i = 0) :
    ∑ i : Fin n, f i = f a + f b + f c := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c})]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simpa using hbc
    · simp [hab, hac]
  · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hf i hi.1 hi.2.1 hi.2.2

private theorem sum_fin_012 {n : ℕ} (hn : 6 < n) (f : Fin n → ℤ)
    (hf : ∀ i : Fin n, 3 ≤ i.val → f i = 0) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ :=
  sum_fin_three (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) f
    fun i h0 h1 h2 ↦ hf i (by simp only [ne_eq, Fin.ext_iff] at h0 h1 h2; omega)

private theorem sum_fin_345 {n : ℕ} (hn : 6 < n) (f : Fin n → ℤ)
    (hf : ∀ i : Fin n, i.val < 3 ∨ 6 ≤ i.val → f i = 0) :
    ∑ i : Fin n, f i = f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ :=
  sum_fin_three (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) f
    fun i h3 h4 h5 ↦ hf i (by simp only [ne_eq, Fin.ext_iff] at h3 h4 h5; omega)

theorem hadamardHead1_dot_self {n : ℕ} (hn : 6 < n) (k : Fin 4) :
    hadamardHead1 n k ⬝ᵥ hadamardHead1 n k = 3 := by
  change ∑ i : Fin n, hadamardHead1 n k i * hadamardHead1 n k i = 3
  rw [sum_fin_012 hn _ fun i hi ↦ by simp [hadamardHead1_apply_of_three_le k hi]]
  fin_cases k <;> simp [hadamardHead1_apply]

theorem hadamardHead2_dot_self {n : ℕ} (hn : 6 < n) (k : Fin 4) :
    hadamardHead2 n k ⬝ᵥ hadamardHead2 n k = 3 := by
  change ∑ i : Fin n, hadamardHead2 n k i * hadamardHead2 n k i = 3
  rw [sum_fin_345 hn _ fun i hi ↦ by simp [hadamardHead2_apply_of_lt_three_or_six_le k hi]]
  fin_cases k <;> simp [hadamardHead2_apply]

theorem hadamardHead1_dot_ne {n : ℕ} (hn : 6 < n) {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) :
    hadamardHead1 n k₁ ⬝ᵥ hadamardHead1 n k₂ = -1 := by
  change ∑ i : Fin n, hadamardHead1 n k₁ i * hadamardHead1 n k₂ i = -1
  rw [sum_fin_012 hn _ fun i hi ↦ by simp [hadamardHead1_apply_of_three_le k₁ hi]]
  fin_cases k₁ <;> fin_cases k₂ <;> simp_all [hadamardHead1_apply]

theorem hadamardHead2_dot_ne {n : ℕ} (hn : 6 < n) {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) :
    hadamardHead2 n k₁ ⬝ᵥ hadamardHead2 n k₂ = -1 := by
  change ∑ i : Fin n, hadamardHead2 n k₁ i * hadamardHead2 n k₂ i = -1
  rw [sum_fin_345 hn _ fun i hi ↦ by simp [hadamardHead2_apply_of_lt_three_or_six_le k₁ hi]]
  fin_cases k₁ <;> fin_cases k₂ <;> simp_all [hadamardHead2_apply]

theorem hadamardHead1_dot_hadamardHead2 {n : ℕ} (k₁ k₂ : Fin 4) :
    hadamardHead1 n k₁ ⬝ᵥ hadamardHead2 n k₂ = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i.val < 3
  · rw [hadamardHead2_apply_of_lt_three_or_six_le k₂ (Or.inl hi), mul_zero]
  · rw [hadamardHead1_apply_of_three_le k₁ (by omega), zero_mul]

theorem hadamardHead1_dot_tail {n : ℕ} (k : Fin 4) {a : Fin n → ℤ} (ha : a ∈ tailPositions n) :
    hadamardHead1 n k ⬝ᵥ a = 0 := by
  rcases mem_tailPositions_iff.mp ha with ⟨i, hi, rfl⟩
  rw [dotProduct_unitPos_right]; exact hadamardHead1_apply_of_three_le k (by omega)

theorem hadamardHead2_dot_tail {n : ℕ} (k : Fin 4) {a : Fin n → ℤ} (ha : a ∈ tailPositions n) :
    hadamardHead2 n k ⬝ᵥ a = 0 := by
  rcases mem_tailPositions_iff.mp ha with ⟨i, hi, rfl⟩
  rw [dotProduct_unitPos_right]; exact hadamardHead2_apply_of_lt_three_or_six_le k (Or.inr hi)

/-! ### Extremal snakes, families, suitability, and cardinality -/

/-- The `k`-th snake of the first type: `{hadamardHead1 n k + a | a ∈ tailPositions n}`. -/
def extremalSnake1 (n : ℕ) (k : Fin 4) : Finset (Fin n → ℤ) :=
  (tailPositions n).image fun a ↦ hadamardHead1 n k + a

/-- The `k`-th snake of the second type: `{hadamardHead2 n k - a | a ∈ tailPositions n}`. -/
def extremalSnake2 (n : ℕ) (k : Fin 4) : Finset (Fin n → ℤ) :=
  (tailPositions n).image fun a ↦ hadamardHead2 n k - a

/-- The first-type family `{g + a | g ∈ G, a ∈ P'}`. -/
def extremalFamily1 (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ : Finset (Fin 4)).biUnion (extremalSnake1 n)

/-- The second-type family `{h - a | h ∈ H, a ∈ P'}`. -/
def extremalFamily2 (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ : Finset (Fin 4)).biUnion (extremalSnake2 n)

/-- The extremal family `M = extremalFamily1 n ∪ extremalFamily2 n`. -/
def extremalSet (n : ℕ) : Finset (Fin n → ℤ) :=
  extremalFamily1 n ∪ extremalFamily2 n

theorem extremalSnake1_def (n : ℕ) (k : Fin 4) :
    extremalSnake1 n k = (tailPositions n).image fun a ↦ hadamardHead1 n k + a := by rfl

theorem extremalSnake2_def (n : ℕ) (k : Fin 4) :
    extremalSnake2 n k = (tailPositions n).image fun a ↦ hadamardHead2 n k - a := by rfl

theorem extremalFamily1_def (n : ℕ) :
    extremalFamily1 n = (Finset.univ : Finset (Fin 4)).biUnion (extremalSnake1 n) := by rfl

theorem extremalFamily2_def (n : ℕ) :
    extremalFamily2 n = (Finset.univ : Finset (Fin 4)).biUnion (extremalSnake2 n) := by rfl

theorem extremalSet_def (n : ℕ) :
    extremalSet n = extremalFamily1 n ∪ extremalFamily2 n := by rfl

@[simp] theorem mem_extremalSnake1_iff {n : ℕ} {k : Fin 4} {v : Fin n → ℤ} :
    v ∈ extremalSnake1 n k ↔ ∃ a ∈ tailPositions n, hadamardHead1 n k + a = v := by
  rw [extremalSnake1_def, Finset.mem_image]

@[simp] theorem mem_extremalSnake2_iff {n : ℕ} {k : Fin 4} {v : Fin n → ℤ} :
    v ∈ extremalSnake2 n k ↔ ∃ a ∈ tailPositions n, hadamardHead2 n k - a = v := by
  rw [extremalSnake2_def, Finset.mem_image]

@[simp] theorem mem_extremalFamily1_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ extremalFamily1 n ↔ ∃ k : Fin 4, v ∈ extremalSnake1 n k := by
  rw [extremalFamily1_def, Finset.mem_biUnion]; simp

@[simp] theorem mem_extremalFamily2_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ extremalFamily2 n ↔ ∃ k : Fin 4, v ∈ extremalSnake2 n k := by
  rw [extremalFamily2_def, Finset.mem_biUnion]; simp

@[simp] theorem mem_extremalSet_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ extremalSet n ↔ v ∈ extremalFamily1 n ∨ v ∈ extremalFamily2 n := by
  rw [extremalSet_def, Finset.mem_union]

theorem extremalSnake1_subset_extremalSet (n : ℕ) (k : Fin 4) :
    extremalSnake1 n k ⊆ extremalSet n :=
  fun _ hv ↦ mem_extremalSet_iff.mpr (Or.inl (mem_extremalFamily1_iff.mpr ⟨k, hv⟩))

theorem extremalSnake2_subset_extremalSet (n : ℕ) (k : Fin 4) :
    extremalSnake2 n k ⊆ extremalSet n :=
  fun _ hv ↦ mem_extremalSet_iff.mpr (Or.inr (mem_extremalFamily2_iff.mpr ⟨k, hv⟩))

private theorem isTernarySeq_head_add_or_sub {n : ℕ} {g a : Fin n → ℤ}
    (hg : Combinatorics.IsTernarySeq g)
    (hg6 : ∀ i : Fin n, 6 ≤ i.val → g i = 0) (ha : a ∈ tailPositions n) :
    Combinatorics.IsTernarySeq (g + a) ∧ Combinatorics.IsTernarySeq (g - a) := by
  rcases mem_tailPositions_iff.mp ha with ⟨i, hi, rfl⟩
  refine ⟨Combinatorics.isTernarySeq_iff.mpr fun j ↦ ?_,
    Combinatorics.isTernarySeq_iff.mpr fun j ↦ ?_⟩ <;> by_cases hji : j = i
  · subst hji; rw [Pi.add_apply, hg6 j hi, unitPos_apply]; simp
  · simp only [Pi.add_apply, unitPos_apply, hji, ↓reduceIte, add_zero]
    exact Combinatorics.isTernarySeq_iff.mp hg j
  · subst hji; rw [Pi.sub_apply, hg6 j hi, unitPos_apply]; simp
  · simp only [Pi.sub_apply, unitPos_apply, hji, ↓reduceIte, sub_zero]
    exact Combinatorics.isTernarySeq_iff.mp hg j

private theorem dot_add_of_orth {n : ℕ} {g₁ g₂ a₁ a₂ : Fin n → ℤ} (h₁ : g₁ ⬝ᵥ a₂ = 0)
    (h₂ : g₂ ⬝ᵥ a₁ = 0) : (g₁ + a₁) ⬝ᵥ (g₂ + a₂) = g₁ ⬝ᵥ g₂ + a₁ ⬝ᵥ a₂ := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, h₁, dotProduct_comm a₁ g₂, h₂]; ring

private theorem head1_add_dot {n : ℕ} (k₁ k₂ : Fin 4) {a₁ a₂ : Fin n → ℤ}
    (ha₁ : a₁ ∈ tailPositions n) (ha₂ : a₂ ∈ tailPositions n) :
    (hadamardHead1 n k₁ + a₁) ⬝ᵥ (hadamardHead1 n k₂ + a₂) =
      hadamardHead1 n k₁ ⬝ᵥ hadamardHead1 n k₂ + a₁ ⬝ᵥ a₂ :=
  dot_add_of_orth (hadamardHead1_dot_tail k₁ ha₂) (hadamardHead1_dot_tail k₂ ha₁)

private theorem head2_sub_dot {n : ℕ} (k₁ k₂ : Fin 4) {a₁ a₂ : Fin n → ℤ}
    (ha₁ : a₁ ∈ tailPositions n) (ha₂ : a₂ ∈ tailPositions n) :
    (hadamardHead2 n k₁ - a₁) ⬝ᵥ (hadamardHead2 n k₂ - a₂) =
      hadamardHead2 n k₁ ⬝ᵥ hadamardHead2 n k₂ + a₁ ⬝ᵥ a₂ := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hadamardHead2_dot_tail k₁ ha₂,
    dotProduct_comm a₁ (hadamardHead2 n k₂), hadamardHead2_dot_tail k₂ ha₁]; ring

theorem extremalFamily1_dot_self {n : ℕ} (hn : 6 < n) {u : Fin n → ℤ}
    (hu : u ∈ extremalFamily1 n) : Combinatorics.IsTernarySeq u ∧ u ⬝ᵥ u = 4 := by
  rcases mem_extremalFamily1_iff.mp hu with ⟨k, hu⟩
  rcases mem_extremalSnake1_iff.mp hu with ⟨a, ha, rfl⟩
  refine ⟨(isTernarySeq_head_add_or_sub (isTernarySeq_hadamardHead1 n k)
    (fun i hi ↦ hadamardHead1_apply_of_three_le k (by omega)) ha).1, ?_⟩
  rw [head1_add_dot k k ha ha, hadamardHead1_dot_self hn k,
    dotProduct_self_of_mem_tailPositions ha]; norm_num

theorem extremalFamily2_dot_self {n : ℕ} (hn : 6 < n) {u : Fin n → ℤ}
    (hu : u ∈ extremalFamily2 n) : Combinatorics.IsTernarySeq u ∧ u ⬝ᵥ u = 4 := by
  rcases mem_extremalFamily2_iff.mp hu with ⟨k, hu⟩
  rcases mem_extremalSnake2_iff.mp hu with ⟨a, ha, rfl⟩
  refine ⟨(isTernarySeq_head_add_or_sub (isTernarySeq_hadamardHead2 n k)
    (fun i hi ↦ hadamardHead2_apply_of_lt_three_or_six_le k (Or.inr hi)) ha).2, ?_⟩
  rw [head2_sub_dot k k ha ha, hadamardHead2_dot_self hn k,
    dotProduct_self_of_mem_tailPositions ha]; norm_num

theorem extremalSnake1_dot_eq_three {n : ℕ} (hn : 6 < n) {k : Fin 4} {u v : Fin n → ℤ}
    (hu : u ∈ extremalSnake1 n k) (hv : v ∈ extremalSnake1 n k) (hne : u ≠ v) : u ⬝ᵥ v = 3 := by
  rcases mem_extremalSnake1_iff.mp hu with ⟨a₁, ha₁, rfl⟩
  rcases mem_extremalSnake1_iff.mp hv with ⟨a₂, ha₂, rfl⟩
  rw [head1_add_dot k k ha₁ ha₂, hadamardHead1_dot_self hn k,
    dotProduct_eq_ite_of_mem_tailPositions ha₁ ha₂]
  simp [show a₁ ≠ a₂ from fun h ↦ hne (by rw [h])]

theorem extremalSnake2_dot_eq_three {n : ℕ} (hn : 6 < n) {k : Fin 4} {u v : Fin n → ℤ}
    (hu : u ∈ extremalSnake2 n k) (hv : v ∈ extremalSnake2 n k) (hne : u ≠ v) : u ⬝ᵥ v = 3 := by
  rcases mem_extremalSnake2_iff.mp hu with ⟨a₁, ha₁, rfl⟩
  rcases mem_extremalSnake2_iff.mp hv with ⟨a₂, ha₂, rfl⟩
  rw [head2_sub_dot k k ha₁ ha₂, hadamardHead2_dot_self hn k,
    dotProduct_eq_ite_of_mem_tailPositions ha₁ ha₂]
  simp [show a₁ ≠ a₂ from fun h ↦ hne (by rw [h])]

theorem extremalSnake1_diff_dot {n : ℕ} (hn : 6 < n) {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂)
    {u v : Fin n → ℤ} (hu : u ∈ extremalSnake1 n k₁) (hv : v ∈ extremalSnake1 n k₂) :
    u ⬝ᵥ v = -1 ∨ u ⬝ᵥ v = 0 := by
  rcases mem_extremalSnake1_iff.mp hu with ⟨a₁, ha₁, rfl⟩
  rcases mem_extremalSnake1_iff.mp hv with ⟨a₂, ha₂, rfl⟩
  rw [head1_add_dot k₁ k₂ ha₁ ha₂, hadamardHead1_dot_ne hn hne,
    dotProduct_eq_ite_of_mem_tailPositions ha₁ ha₂]; split_ifs <;> simp

theorem extremalSnake2_diff_dot {n : ℕ} (hn : 6 < n) {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂)
    {u v : Fin n → ℤ} (hu : u ∈ extremalSnake2 n k₁) (hv : v ∈ extremalSnake2 n k₂) :
    u ⬝ᵥ v = -1 ∨ u ⬝ᵥ v = 0 := by
  rcases mem_extremalSnake2_iff.mp hu with ⟨a₁, ha₁, rfl⟩
  rcases mem_extremalSnake2_iff.mp hv with ⟨a₂, ha₂, rfl⟩
  rw [head2_sub_dot k₁ k₂ ha₁ ha₂, hadamardHead2_dot_ne hn hne,
    dotProduct_eq_ite_of_mem_tailPositions ha₁ ha₂]; split_ifs <;> simp

theorem extremalFamily1_dot_extremalFamily2 {n : ℕ} {u v : Fin n → ℤ}
    (hu : u ∈ extremalFamily1 n) (hv : v ∈ extremalFamily2 n) : u ⬝ᵥ v = -1 ∨ u ⬝ᵥ v = 0 := by
  rcases mem_extremalFamily1_iff.mp hu with ⟨k₁, hu⟩
  rcases mem_extremalFamily2_iff.mp hv with ⟨k₂, hv⟩
  rcases mem_extremalSnake1_iff.mp hu with ⟨a₁, ha₁, rfl⟩
  rcases mem_extremalSnake2_iff.mp hv with ⟨a₂, ha₂, rfl⟩
  rw [sub_eq_add_neg, dot_add_of_orth
    (by rw [dotProduct_neg, hadamardHead1_dot_tail k₁ ha₂, neg_zero])
    (hadamardHead2_dot_tail k₂ ha₁), hadamardHead1_dot_hadamardHead2, dotProduct_neg,
    dotProduct_eq_ite_of_mem_tailPositions ha₁ ha₂]; split_ifs <;> simp

/-- For `n > 6`, `extremalSet n` is a suitable family. -/
theorem isSuitable_extremalSet {n : ℕ} (hn : 6 < n) : IsSuitable (extremalSet n) := by
  rw [isSuitable_iff]
  refine ⟨fun m hm ↦ (mem_extremalSet_iff.mp hm).elim (extremalFamily1_dot_self hn)
    (extremalFamily2_dot_self hn), fun u hu v hv huv ↦ ?_⟩
  have hmem : ∀ {z : ℤ}, z = -1 ∨ z = 0 → z ∈ ({-4, -3, -2, -1, 0, 3} : Finset ℤ) := by
    rintro z (rfl | rfl) <;> simp
  rcases mem_extremalSet_iff.mp hu with hu1 | hu2 <;>
    rcases mem_extremalSet_iff.mp hv with hv1 | hv2
  · rcases mem_extremalFamily1_iff.mp hu1 with ⟨k₁, huk₁⟩
    rcases mem_extremalFamily1_iff.mp hv1 with ⟨k₂, hvk₂⟩
    by_cases hk : k₁ = k₂
    · subst hk; rw [extremalSnake1_dot_eq_three hn huk₁ hvk₂ huv]; simp
    · exact hmem (extremalSnake1_diff_dot hn hk huk₁ hvk₂)
  · exact hmem (extremalFamily1_dot_extremalFamily2 hu1 hv2)
  · rw [dotProduct_comm]; exact hmem (extremalFamily1_dot_extremalFamily2 hv1 hu2)
  · rcases mem_extremalFamily2_iff.mp hu2 with ⟨k₁, huk₁⟩
    rcases mem_extremalFamily2_iff.mp hv2 with ⟨k₂, hvk₂⟩
    by_cases hk : k₁ = k₂
    · subst hk; rw [extremalSnake2_dot_eq_three hn huk₁ hvk₂ huv]; simp
    · exact hmem (extremalSnake2_diff_dot hn hk huk₁ hvk₂)

theorem disjoint_extremalSnake1 {n : ℕ} (hn : 6 < n) {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) :
    Disjoint (extremalSnake1 n k₁) (extremalSnake1 n k₂) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  have := extremalSnake1_diff_dot hn hne hu₁ hu₂
  have := (extremalFamily1_dot_self hn (mem_extremalFamily1_iff.mpr ⟨k₁, hu₁⟩)).2; omega

theorem disjoint_extremalSnake2 {n : ℕ} (hn : 6 < n) {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) :
    Disjoint (extremalSnake2 n k₁) (extremalSnake2 n k₂) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  have := extremalSnake2_diff_dot hn hne hu₁ hu₂
  have := (extremalFamily2_dot_self hn (mem_extremalFamily2_iff.mpr ⟨k₁, hu₁⟩)).2; omega

theorem disjoint_extremalFamily1_extremalFamily2 {n : ℕ} (hn : 6 < n) :
    Disjoint (extremalFamily1 n) (extremalFamily2 n) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  have := extremalFamily1_dot_extremalFamily2 hu₁ hu₂
  have := (extremalFamily1_dot_self hn hu₁).2; omega

theorem card_extremalSnake1 {n : ℕ} (hn : 6 ≤ n) (k : Fin 4) :
    (extremalSnake1 n k).card = n - 6 := by
  rw [extremalSnake1_def, Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h),
    card_tailPositions hn]

theorem card_extremalSnake2 {n : ℕ} (hn : 6 ≤ n) (k : Fin 4) :
    (extremalSnake2 n k).card = n - 6 := by
  rw [extremalSnake2_def, Finset.card_image_of_injective _ (fun _ _ h ↦ sub_right_inj.mp h),
    card_tailPositions hn]

theorem card_extremalFamily1 {n : ℕ} (hn : 6 < n) : (extremalFamily1 n).card = 4 * (n - 6) := by
  rw [extremalFamily1_def, Finset.card_biUnion (fun _ _ _ _ h ↦ disjoint_extremalSnake1 hn h)]
  simp [card_extremalSnake1 (by omega : 6 ≤ n)]

theorem card_extremalFamily2 {n : ℕ} (hn : 6 < n) : (extremalFamily2 n).card = 4 * (n - 6) := by
  rw [extremalFamily2_def, Finset.card_biUnion (fun _ _ _ _ h ↦ disjoint_extremalSnake2 hn h)]
  simp [card_extremalSnake2 (by omega : 6 ≤ n)]

/-- For `n > 6`, the extremal configuration has cardinality `8n - 48`. -/
theorem card_extremalSet {n : ℕ} (hn : 6 < n) : (extremalSet n).card = 8 * n - 48 := by
  rw [extremalSet_def, Finset.card_union_of_disjoint (disjoint_extremalFamily1_extremalFamily2 hn),
    card_extremalFamily1 hn, card_extremalFamily2 hn]; omega

theorem card_extremalSet_int {n : ℕ} (hn : 6 < n) :
    ((extremalSet n).card : ℤ) = 8 * (n : ℤ) - 48 := by rw [card_extremalSet hn]; omega

/-- For every `n > 6`, there exists a suitable family of cardinality `8n - 48`. -/
theorem exists_isSuitable_card_eq {n : ℕ} (hn : 6 < n) :
    ∃ M : Finset (Fin n → ℤ), IsSuitable M ∧ M.card = 8 * n - 48 :=
  ⟨extremalSet n, isSuitable_extremalSet hn, card_extremalSet hn⟩

/-! ### Serpentaria decomposition and non-vacuity (`n ≥ 10`) -/

private theorem isSerpentarium_of_snakes {n : ℕ} (hn : 10 ≤ n)
    (S : Fin 4 → Finset (Fin n → ℤ)) (h : Fin 4 → Fin n → ℤ)
    (hsub : ∀ k, S k ⊆ extremalSet n) (hcard : ∀ k, (S k).card = n - 6)
    (hdisj : ∀ {k₁ k₂}, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂))
    (hclass : ∀ k, ∃ u ∈ S k,
      (∀ v ∈ S k, 3 ≤ u ⬝ᵥ v) ∧ (∀ v ∈ extremalSet n, v ∉ S k → u ⬝ᵥ v ≤ 0))
    (htern : ∀ k, Combinatorics.IsTernarySeq (h k)) (hself : ∀ k, h k ⬝ᵥ h k = 3)
    (hmem_dot : ∀ k, ∀ v ∈ S k, v ⬝ᵥ h k = 3)
    (hne_dot : ∀ {k₁ k₂}, k₁ ≠ k₂ → h k₁ ⬝ᵥ h k₂ = -1) :
    IsSerpentarium (extremalSet n) ((Finset.univ : Finset (Fin 4)).image S) := by
  have hS : ∀ k, IsSnake (extremalSet n) (S k) ∧ snakeHead (S k) = h k := fun k ↦ by
    have hs : IsSnake (extremalSet n) (S k) := by
      rw [isSnake_iff]; refine ⟨hsub k, ?_, h k, htern k, hself k, hmem_dot k⟩
      rw [hcard k]; omega
    exact ⟨hs, snakeHead_eq_of_witness (isSuitable_extremalSet (by omega)) hs
      ⟨htern k, hself k, hmem_dot k⟩⟩
  have hq : ∀ k, S k ∈ quotClasses (extremalSet n) := fun k ↦ by
    rcases hclass k with ⟨u, huS, hge, hle⟩
    have heq : S k = classOf (extremalSet n) u := by
      ext v; rw [mem_classOf_iff]
      refine ⟨fun hv ↦ ⟨hsub k hv, hge v hv⟩, fun ⟨hvM, h3⟩ ↦ ?_⟩
      by_contra hvS; have := hle v hvM hvS; omega
    rw [heq]; exact classOf_mem_quotClasses (hsub k huS)
  have hinj : Function.Injective S := fun k₁ k₂ heq ↦ by
    by_contra hk; rcases hclass k₁ with ⟨u, hu, _⟩
    exact Finset.disjoint_left.mp (hdisj hk) hu (heq ▸ hu)
  rw [isSerpentarium_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · intro F hF; rcases Finset.mem_image.mp hF with ⟨k, _, rfl⟩; exact hq k
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · intro F hF; rcases Finset.mem_image.mp hF with ⟨k, _, rfl⟩
    refine ⟨(hS k).1, ?_⟩; rw [hcard k]; omega
  · intro F₁ hF₁ F₂ hF₂ hneF
    rcases Finset.mem_image.mp hF₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hF₂ with ⟨k₂, _, rfl⟩
    have hk : k₁ ≠ k₂ := fun e ↦ hneF (by rw [e])
    rw [areCompatibleSnakes_iff, (hS k₁).2, (hS k₂).2]
    exact ⟨(hS k₁).1, (hS k₂).1, by rw [hne_dot hk]⟩

/-- For `n ≥ 10`, the eight snakes of `extremalSet n` form two disjoint serpentaria, showing
that `IsSuitable`, `IsSnake`, and `IsSerpentarium` are jointly non-vacuous. -/
theorem extremalSet_exists_two_disjoint_serpentaria {n : ℕ} (hn : 10 ≤ n) :
    ∃ 𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ)),
      IsSerpentarium (extremalSet n) 𝒮₁ ∧
        IsSerpentarium (extremalSet n) 𝒮₂ ∧ Disjoint 𝒮₁ 𝒮₂ := by
  have ha₀ : unitPos ⟨6, by omega⟩ ∈ tailPositions n := unitPos_mem_tailPositions_iff.mpr (by simp)
  refine ⟨(Finset.univ : Finset (Fin 4)).image (extremalSnake1 n),
    (Finset.univ : Finset (Fin 4)).image (extremalSnake2 n), ?_, ?_, ?_⟩
  · refine isSerpentarium_of_snakes hn (extremalSnake1 n) (hadamardHead1 n)
      (extremalSnake1_subset_extremalSet n) (card_extremalSnake1 (by omega))
      (fun h ↦ disjoint_extremalSnake1 (by omega) h) (fun k ↦ ?_)
      (isTernarySeq_hadamardHead1 n) (hadamardHead1_dot_self (by omega)) (fun k v hv ↦ ?_)
      (fun h ↦ hadamardHead1_dot_ne (by omega) h)
    · have huS : hadamardHead1 n k + unitPos ⟨6, by omega⟩ ∈ extremalSnake1 n k :=
        mem_extremalSnake1_iff.mpr ⟨_, ha₀, rfl⟩
      refine ⟨_, huS, fun v hv ↦ ?_, fun v hvM hvS ↦ ?_⟩
      · by_cases huv : hadamardHead1 n k + unitPos ⟨6, by omega⟩ = v
        · subst huv; have h4 := (extremalFamily1_dot_self (by omega)
            (mem_extremalFamily1_iff.mpr ⟨k, huS⟩)).2; omega
        · rw [extremalSnake1_dot_eq_three (by omega) huS hv huv]
      · rcases mem_extremalSet_iff.mp hvM with hv1 | hv2
        · rcases mem_extremalFamily1_iff.mp hv1 with ⟨k', hvk'⟩
          have hk : k ≠ k' := fun e ↦ hvS (e ▸ hvk')
          have := extremalSnake1_diff_dot (by omega) hk huS hvk'; omega
        · have := extremalFamily1_dot_extremalFamily2
            (mem_extremalFamily1_iff.mpr ⟨k, huS⟩) hv2; omega
    · rcases mem_extremalSnake1_iff.mp hv with ⟨a, ha, rfl⟩
      rw [add_dotProduct, hadamardHead1_dot_self (by omega) k, dotProduct_comm a,
        hadamardHead1_dot_tail k ha]; ring
  · refine isSerpentarium_of_snakes hn (extremalSnake2 n) (hadamardHead2 n)
      (extremalSnake2_subset_extremalSet n) (card_extremalSnake2 (by omega))
      (fun h ↦ disjoint_extremalSnake2 (by omega) h) (fun k ↦ ?_)
      (isTernarySeq_hadamardHead2 n) (hadamardHead2_dot_self (by omega)) (fun k v hv ↦ ?_)
      (fun h ↦ hadamardHead2_dot_ne (by omega) h)
    · have huS : hadamardHead2 n k - unitPos ⟨6, by omega⟩ ∈ extremalSnake2 n k :=
        mem_extremalSnake2_iff.mpr ⟨_, ha₀, rfl⟩
      refine ⟨_, huS, fun v hv ↦ ?_, fun v hvM hvS ↦ ?_⟩
      · by_cases huv : hadamardHead2 n k - unitPos ⟨6, by omega⟩ = v
        · subst huv; have h4 := (extremalFamily2_dot_self (by omega)
            (mem_extremalFamily2_iff.mpr ⟨k, huS⟩)).2; omega
        · rw [extremalSnake2_dot_eq_three (by omega) huS hv huv]
      · rcases mem_extremalSet_iff.mp hvM with hv1 | hv2
        · have := extremalFamily1_dot_extremalFamily2 hv1
            (mem_extremalFamily2_iff.mpr ⟨k, huS⟩); rw [dotProduct_comm] at this; omega
        · rcases mem_extremalFamily2_iff.mp hv2 with ⟨k', hvk'⟩
          have hk : k ≠ k' := fun e ↦ hvS (e ▸ hvk')
          have := extremalSnake2_diff_dot (by omega) hk huS hvk'; omega
    · rcases mem_extremalSnake2_iff.mp hv with ⟨a, ha, rfl⟩
      rw [sub_dotProduct, hadamardHead2_dot_self (by omega) k, dotProduct_comm a,
        hadamardHead2_dot_tail k ha]; ring
  · rw [Finset.disjoint_left]; intro S hS₁ hS₂
    rcases Finset.mem_image.mp hS₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨k₂, _, heq⟩
    have hu₁ : hadamardHead1 n k₁ + unitPos ⟨6, by omega⟩ ∈ extremalFamily1 n :=
      mem_extremalFamily1_iff.mpr ⟨k₁, mem_extremalSnake1_iff.mpr ⟨_, ha₀, rfl⟩⟩
    have hu₂ : hadamardHead1 n k₁ + unitPos ⟨6, by omega⟩ ∈ extremalFamily2 n :=
      mem_extremalFamily2_iff.mpr ⟨k₂, heq ▸ mem_extremalSnake1_iff.mpr ⟨_, ha₀, rfl⟩⟩
    exact Finset.disjoint_left.mp (disjoint_extremalFamily1_extremalFamily2 (by omega)) hu₁ hu₂

end Papers.arxiv_2606_12178
