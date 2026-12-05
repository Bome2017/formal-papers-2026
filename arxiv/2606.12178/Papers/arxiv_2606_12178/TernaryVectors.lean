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

public import PaperLib.Combinatorics.LegendrePair.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ternary Vectors, Positions, and Support Reconstruction

Foundational definitions and APIs for ternary vectors in $\{0, \pm 1\}^n$ (reusing canonical
`Combinatorics.IsTernarySeq`), coordinate supports $\mathrm{supp}(v)$, signed positions $P_n$,
position sets $p(v)$ and $p(F)$, and vector reconstruction $u(P')$ from Section 2 of Lobatskii and
Shubin (`arXiv:2606.12178`).

## Main declarations

- `unitPos`: positive standard basis position vector in `Fin n → ℤ`.
- `vecSupp`: coordinate support `{i | v i ≠ 0}`.
- `positions`: the set `P_n` of ternary vectors with `(a, a) = 1`.
- `posSet`, `familyPosSet`: position sets `p(v)` and `p(F)`.
- `vecOfPositions`, `HasNoOpposite`: vector reconstruction `u(P')` and opposite-free families.

## Source correspondence

`eng_main.tex`:
- `{0, \pm 1}^n`: `Combinatorics.IsTernarySeq`.
- `vecSupp`: `\supp(v)`.
- `positions`: `P = P_n`.
- `posSet`, `familyPosSet`: `p(v)`, `p(F)`.
- `vecOfPositions`: `u(P')`.

## Formalization Notes

None for Section 2 (see `README.md#formalization-notes` for Section 1).
-/

public section

namespace Papers.arxiv_2606_12178

/-! ### Ternary vectors and unit positions -/

private theorem isTernarySeq_neg_iff {n : ℕ} {v : Fin n → ℤ} :
    Combinatorics.IsTernarySeq (-v) ↔ Combinatorics.IsTernarySeq v := by
  simp only [Combinatorics.isTernarySeq_iff, Pi.neg_apply]
  constructor
  · intro h i
    rcases h i with hi | hi | hi
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  · intro h i
    rcases h i with hi | hi | hi
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)

/-- The `i`-th positive standard basis vector in `ℤ^n`. -/
def unitPos {n : ℕ} (i : Fin n) : Fin n → ℤ :=
  fun j ↦ if j = i then 1 else 0

@[simp]
theorem unitPos_apply {n : ℕ} (i j : Fin n) :
    unitPos i j = if j = i then 1 else 0 := by
  rfl

theorem isTernarySeq_unitPos {n : ℕ} (i : Fin n) :
    Combinatorics.IsTernarySeq (unitPos i) := by
  intro j
  simp only [unitPos_apply]
  split_ifs <;> simp

@[simp]
theorem unitPos_inj {n : ℕ} {i j : Fin n} : unitPos i = unitPos j ↔ i = j := by
  constructor
  · intro h
    have hij := congrFun h i
    simp only [unitPos_apply, ↓reduceIte] at hij
    split_ifs at hij with heq
    · exact heq
    · simp at hij
  · rintro rfl
    rfl

@[simp]
theorem unitPos_ne_neg_unitPos {n : ℕ} (i j : Fin n) : unitPos i ≠ -unitPos j := by
  intro h
  have hi := congrFun h i
  simp only [unitPos_apply, ↓reduceIte, Pi.neg_apply] at hi
  split_ifs at hi; omega

theorem neg_unitPos_inj {n : ℕ} {i j : Fin n} : -unitPos i = -unitPos j ↔ i = j := by
  rw [neg_inj, unitPos_inj]

@[simp]
theorem dotProduct_unitPos_right {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    v ⬝ᵥ unitPos i = v i := by
  simp [dotProduct, unitPos_apply]

@[simp]
theorem unitPos_dotProduct_left {n : ℕ} (i : Fin n) (v : Fin n → ℤ) :
    unitPos i ⬝ᵥ v = v i := by
  rw [dotProduct_comm, dotProduct_unitPos_right]

theorem dotProduct_neg_unitPos_right {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    v ⬝ᵥ (-unitPos i) = -v i := by
  rw [dotProduct_neg, dotProduct_unitPos_right]

theorem neg_unitPos_dotProduct_left {n : ℕ} (i : Fin n) (v : Fin n → ℤ) :
    (-unitPos i) ⬝ᵥ v = -v i := by
  rw [dotProduct_comm, dotProduct_neg_unitPos_right]

/-- The support `{i | v i ≠ 0}` of a vector `v : Fin n → ℤ`. -/
def vecSupp {n : ℕ} (v : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ v i ≠ 0

@[simp]
theorem mem_vecSupp {n : ℕ} {v : Fin n → ℤ} {i : Fin n} :
    i ∈ vecSupp v ↔ v i ≠ 0 := by
  simp [vecSupp]

@[simp]
theorem vecSupp_neg {n : ℕ} (v : Fin n → ℤ) : vecSupp (-v) = vecSupp v := by
  ext i
  simp

theorem sq_eq_ite_of_isTernarySeq {n : ℕ} {v : Fin n → ℤ}
    (hv : Combinatorics.IsTernarySeq v) (i : Fin n) :
    v i * v i = if v i ≠ 0 then 1 else 0 := by
  rcases hv i with hi | hi | hi <;> simp [hi]

theorem dotProduct_self_eq_card_vecSupp_of_isTernarySeq {n : ℕ} {v : Fin n → ℤ}
    (hv : Combinatorics.IsTernarySeq v) : v ⬝ᵥ v = (vecSupp v).card := by
  calc
    v ⬝ᵥ v = ∑ i : Fin n, v i * v i := rfl
    _ = ∑ i : Fin n, (if v i ≠ 0 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ sq_eq_ite_of_isTernarySeq hv i
    _ = ((vecSupp v).card : ℤ) := by
      simp [vecSupp, Finset.sum_ite]

/-! ### The set `P_n` of positions -/

/-- The set `P_n` of positions in `{0, ±1}^n`, i.e., ternary vectors with `(a, a) = 1`. -/
def positions (n : ℕ) : Finset (Fin n → ℤ) :=
  ((Finset.univ : Finset (Fin n)).image unitPos) ∪
    ((Finset.univ : Finset (Fin n)).image fun i ↦ -unitPos i)

theorem positions_def (n : ℕ) :
    positions n = ((Finset.univ : Finset (Fin n)).image unitPos) ∪
      ((Finset.univ : Finset (Fin n)).image fun i ↦ -unitPos i) := by
  rfl

theorem mem_positions_iff_exists {n : ℕ} {a : Fin n → ℤ} :
    a ∈ positions n ↔ ∃ i : Fin n, a = unitPos i ∨ a = -unitPos i := by
  simp only [positions, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

@[simp]
theorem unitPos_mem_positions {n : ℕ} (i : Fin n) : unitPos i ∈ positions n :=
  mem_positions_iff_exists.mpr ⟨i, Or.inl rfl⟩

theorem neg_unitPos_mem_positions {n : ℕ} (i : Fin n) : -unitPos i ∈ positions n :=
  mem_positions_iff_exists.mpr ⟨i, Or.inr rfl⟩

theorem mem_positions_iff {n : ℕ} {a : Fin n → ℤ} :
    a ∈ positions n ↔ Combinatorics.IsTernarySeq a ∧ a ⬝ᵥ a = 1 := by
  constructor
  · intro ha
    rcases mem_positions_iff_exists.mp ha with ⟨i, rfl | rfl⟩
    · exact ⟨isTernarySeq_unitPos i, by simp⟩
    · exact ⟨isTernarySeq_neg_iff.mpr (isTernarySeq_unitPos i), by simp⟩
  · rintro ⟨ha, hdot⟩
    have hcard : (vecSupp a).card = 1 := by
      have h1 := dotProduct_self_eq_card_vecSupp_of_isTernarySeq ha
      omega
    rcases Finset.card_eq_one.mp hcard with ⟨i, hi⟩
    have hai : a i ≠ 0 := by
      rw [← mem_vecSupp, hi]
      exact Finset.mem_singleton_self i
    have hzero : ∀ j : Fin n, j ≠ i → a j = 0 := by
      intro j hj
      by_contra hne
      have hjmem : j ∈ vecSupp a := mem_vecSupp.mpr hne
      rw [hi, Finset.mem_singleton] at hjmem
      exact hj hjmem
    rcases ha i with h1 | h0 | h1
    · refine mem_positions_iff_exists.mpr ⟨i, Or.inl ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj
        simp [h1]
      · simp [hj, hzero j hj]
    · exact absurd h0 hai
    · refine mem_positions_iff_exists.mpr ⟨i, Or.inr ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj
        simp [h1]
      · simp [hj, hzero j hj]

@[simp]
theorem neg_mem_positions_iff {n : ℕ} {a : Fin n → ℤ} :
    -a ∈ positions n ↔ a ∈ positions n := by
  rw [mem_positions_iff, mem_positions_iff, isTernarySeq_neg_iff, neg_dotProduct, dotProduct_neg,
    neg_neg]

theorem isTernarySeq_of_mem_positions {n : ℕ} {a : Fin n → ℤ} (ha : a ∈ positions n) :
    Combinatorics.IsTernarySeq a :=
  (mem_positions_iff.mp ha).1

theorem dotProduct_self_of_mem_positions {n : ℕ} {a : Fin n → ℤ} (ha : a ∈ positions n) :
    a ⬝ᵥ a = 1 :=
  (mem_positions_iff.mp ha).2

theorem neg_ne_self_of_mem_positions {n : ℕ} {a : Fin n → ℤ} (ha : a ∈ positions n) :
    -a ≠ a := by
  rcases mem_positions_iff_exists.mp ha with ⟨i, rfl | rfl⟩
  · exact (unitPos_ne_neg_unitPos i i).symm
  · intro h
    rw [neg_neg] at h
    exact unitPos_ne_neg_unitPos i i h

@[simp]
theorem card_positions (n : ℕ) : (positions n).card = 2 * n := by
  rw [positions_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ unitPos_inj.mp h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ neg_unitPos_inj.mp h),
      Finset.card_fin]
    omega
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha1 ha2
    rcases ha1 with ⟨i, rfl⟩
    rcases ha2 with ⟨j, hj⟩
    exact unitPos_ne_neg_unitPos i j hj.symm

theorem dotProduct_eq_one_iff_of_mem_positions {n : ℕ} {a b : Fin n → ℤ}
    (ha : a ∈ positions n) (hb : b ∈ positions n) : a ⬝ᵥ b = 1 ↔ a = b := by
  rcases mem_positions_iff_exists.mp ha with ⟨i, rfl | rfl⟩ <;>
    rcases mem_positions_iff_exists.mp hb with ⟨j, rfl | rfl⟩
  · by_cases hij : i = j
    · subst hij; simp
    · simp [unitPos_apply, hij, Ne.symm hij, unitPos_inj]
  · by_cases hij : i = j
    · subst hij; simp [unitPos_ne_neg_unitPos]
    · simp [unitPos_apply, Ne.symm hij, unitPos_ne_neg_unitPos]
  · by_cases hij : i = j
    · subst hij; simp [(unitPos_ne_neg_unitPos i i).symm]
    · simp [unitPos_apply, Ne.symm hij, (unitPos_ne_neg_unitPos j i).symm]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [unitPos_apply, hij, Ne.symm hij]

theorem dotProduct_eq_neg_one_iff_of_mem_positions {n : ℕ} {a b : Fin n → ℤ}
    (ha : a ∈ positions n) (hb : b ∈ positions n) : a ⬝ᵥ b = -1 ↔ a = -b := by
  have h := dotProduct_eq_one_iff_of_mem_positions ha (neg_mem_positions_iff.mpr hb)
  rw [dotProduct_neg, neg_eq_iff_eq_neg, eq_comm] at h
  rw [eq_comm]
  exact h

theorem dotProduct_eq_zero_iff_of_mem_positions {n : ℕ} {a b : Fin n → ℤ}
    (ha : a ∈ positions n) (hb : b ∈ positions n) :
    a ⬝ᵥ b = 0 ↔ a ≠ b ∧ a ≠ -b := by
  rcases mem_positions_iff_exists.mp ha with ⟨i, rfl | rfl⟩ <;>
    rcases mem_positions_iff_exists.mp hb with ⟨j, rfl | rfl⟩
  · by_cases hij : i = j
    · subst hij; simp
    · simp [unitPos_apply, hij, Ne.symm hij, unitPos_ne_neg_unitPos]
  · by_cases hij : i = j
    · subst hij; simp [unitPos_ne_neg_unitPos]
    · simp [unitPos_apply, hij, Ne.symm hij, unitPos_ne_neg_unitPos]
  · by_cases hij : i = j
    · subst hij; simp [(unitPos_ne_neg_unitPos i i).symm]
    · simp [unitPos_apply, hij, Ne.symm hij, (unitPos_ne_neg_unitPos j i).symm]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [unitPos_apply, hij, Ne.symm hij, (unitPos_ne_neg_unitPos j i).symm]

theorem dotProduct_of_mem_positions_cases {n : ℕ} {a b : Fin n → ℤ}
    (ha : a ∈ positions n) (hb : b ∈ positions n) :
    a ⬝ᵥ b = 1 ∨ a ⬝ᵥ b = -1 ∨ a ⬝ᵥ b = 0 := by
  by_cases h1 : a = b
  · exact Or.inl ((dotProduct_eq_one_iff_of_mem_positions ha hb).mpr h1)
  · by_cases h2 : a = -b
    · exact Or.inr (Or.inl ((dotProduct_eq_neg_one_iff_of_mem_positions ha hb).mpr h2))
    · exact Or.inr (Or.inr ((dotProduct_eq_zero_iff_of_mem_positions ha hb).mpr ⟨h1, h2⟩))

/-! ### Position sets `p(v)`, `p(F)` and vector reconstruction `u(P')` -/

/-- The set `p(v)` of positions occurring in `v` (i.e. `a ∈ P_n` with `(v, a) = 1`). -/
def posSet {n : ℕ} (v : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  (positions n).filter fun a ↦ v ⬝ᵥ a = 1

@[simp]
theorem mem_posSet_iff {n : ℕ} {v a : Fin n → ℤ} :
    a ∈ posSet v ↔ a ∈ positions n ∧ v ⬝ᵥ a = 1 := by
  simp [posSet]

theorem posSet_subset_positions {n : ℕ} (v : Fin n → ℤ) :
    posSet v ⊆ positions n :=
  Finset.filter_subset _ _

theorem neg_not_mem_posSet {n : ℕ} {v a : Fin n → ℤ} (ha : a ∈ posSet v) :
    -a ∉ posSet v := by
  rw [mem_posSet_iff] at ha ⊢
  rintro ⟨_, hneg⟩
  rw [dotProduct_neg, ha.2] at hneg
  omega

theorem unitPos_mem_posSet_iff {n : ℕ} {v : Fin n → ℤ} {i : Fin n} :
    unitPos i ∈ posSet v ↔ v i = 1 := by
  simp [mem_posSet_iff]

theorem neg_unitPos_mem_posSet_iff {n : ℕ} {v : Fin n → ℤ} {i : Fin n} :
    -unitPos i ∈ posSet v ↔ v i = -1 := by
  simp only [mem_posSet_iff, neg_unitPos_mem_positions, dotProduct_neg_unitPos_right, true_and]
  omega

theorem mem_posSet_or_neg_mem_posSet_iff_of_isTernarySeq {n : ℕ} {v : Fin n → ℤ}
    (hv : Combinatorics.IsTernarySeq v) (i : Fin n) :
    i ∈ vecSupp v ↔ unitPos i ∈ posSet v ∨ -unitPos i ∈ posSet v := by
  rw [mem_vecSupp, unitPos_mem_posSet_iff, neg_unitPos_mem_posSet_iff]
  rcases hv i with hi | hi | hi <;> simp [hi]

theorem card_posSet_of_isTernarySeq {n : ℕ} {v : Fin n → ℤ}
    (hv : Combinatorics.IsTernarySeq v) : (posSet v).card = (vecSupp v).card := by
  let f : Fin n → Fin n → ℤ := fun i ↦ if v i = 1 then unitPos i else -unitPos i
  have himg : posSet v = (vecSupp v).image f := by
    ext a
    simp only [mem_posSet_iff, Finset.mem_image, mem_vecSupp, f]
    constructor
    · rintro ⟨ha, hva⟩
      rcases mem_positions_iff_exists.mp ha with ⟨i, rfl | rfl⟩
      · simp only [dotProduct_unitPos_right] at hva
        exact ⟨i, by omega, by simp [hva]⟩
      · simp only [dotProduct_neg_unitPos_right] at hva
        exact ⟨i, by omega, by simp [show v i = -1 by omega, show (-1 : ℤ) ≠ 1 by decide]⟩
    · rintro ⟨i, hvi, rfl⟩
      rcases hv i with hi | hi | hi
      · exact ⟨by simp [hi], by simp [hi]⟩
      · exact absurd hi hvi
      · exact ⟨by simp [hi], by simp [hi]⟩
  rw [himg, Finset.card_image_of_injOn]
  intro i _ j _ hij
  dsimp [f] at hij
  split_ifs at hij with h1 h2
  · exact unitPos_inj.mp hij
  · exact absurd hij (unitPos_ne_neg_unitPos i j)
  · exact absurd hij.symm (unitPos_ne_neg_unitPos j i)
  · exact neg_unitPos_inj.mp hij

theorem card_posSet_int_of_isTernarySeq {n : ℕ} {v : Fin n → ℤ}
    (hv : Combinatorics.IsTernarySeq v) : ((posSet v).card : ℤ) = v ⬝ᵥ v := by
  rw [card_posSet_of_isTernarySeq hv, dotProduct_self_eq_card_vecSupp_of_isTernarySeq hv]

/-- The set `p(F) = ⋃_{v ∈ F} p(v)` of positions occurring in a family `F`. -/
def familyPosSet {n : ℕ} (F : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  F.biUnion posSet

@[simp]
theorem mem_familyPosSet_iff {n : ℕ} {F : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    a ∈ familyPosSet F ↔ ∃ v ∈ F, a ∈ posSet v := by
  simp [familyPosSet]

theorem posSet_subset_familyPosSet {n : ℕ} {F : Finset (Fin n → ℤ)} {v : Fin n → ℤ}
    (hv : v ∈ F) : posSet v ⊆ familyPosSet F :=
  fun _ ha ↦ mem_familyPosSet_iff.mpr ⟨v, hv, ha⟩

theorem familyPosSet_subset_positions {n : ℕ} (F : Finset (Fin n → ℤ)) :
    familyPosSet F ⊆ positions n := by
  intro a ha
  rcases mem_familyPosSet_iff.mp ha with ⟨v, _, hav⟩
  exact posSet_subset_positions v hav

/-- The vector `u(P') = ∑_{a ∈ P'} a` reconstructed from a set of positions `P'`. -/
def vecOfPositions {n : ℕ} (P' : Finset (Fin n → ℤ)) : Fin n → ℤ :=
  ∑ a ∈ P', a

theorem vecOfPositions_def {n : ℕ} (P' : Finset (Fin n → ℤ)) :
    vecOfPositions P' = ∑ a ∈ P', a := by
  rfl

@[simp]
theorem vecOfPositions_empty {n : ℕ} :
    vecOfPositions (∅ : Finset (Fin n → ℤ)) = 0 := by
  simp [vecOfPositions]

theorem vecOfPositions_apply {n : ℕ} (P' : Finset (Fin n → ℤ)) (i : Fin n) :
    vecOfPositions P' i = ∑ a ∈ P', a i := by
  simp [vecOfPositions, Finset.sum_apply]

theorem vecOfPositions_dotProduct_left {n : ℕ} (P' : Finset (Fin n → ℤ)) (v : Fin n → ℤ) :
    vecOfPositions P' ⬝ᵥ v = ∑ a ∈ P', a ⬝ᵥ v := by
  rw [vecOfPositions_def, dotProduct_comm, dotProduct_sum]
  exact Finset.sum_congr rfl fun a _ ↦ dotProduct_comm v a

theorem dotProduct_vecOfPositions_right {n : ℕ} (v : Fin n → ℤ) (P' : Finset (Fin n → ℤ)) :
    v ⬝ᵥ vecOfPositions P' = ∑ a ∈ P', v ⬝ᵥ a := by
  rw [vecOfPositions_def, dotProduct_sum]

theorem vecOfPositions_apply_of_subset_positions {n : ℕ} {P' : Finset (Fin n → ℤ)}
    (hP' : P' ⊆ positions n) (i : Fin n) :
    vecOfPositions P' i =
      (if unitPos i ∈ P' then (1 : ℤ) else 0) - if -unitPos i ∈ P' then 1 else 0 := by
  rw [vecOfPositions_apply]
  have hsum :
      ∑ a ∈ P', a i =
        ∑ a ∈ P', ((if a = unitPos i then (1 : ℤ) else 0) - if a = -unitPos i then 1 else 0) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rcases mem_positions_iff_exists.mp (hP' ha) with ⟨j, rfl | rfl⟩
    · by_cases hji : j = i
      · subst hji
        simp [unitPos_ne_neg_unitPos]
      · have hne1 : unitPos j ≠ unitPos i := fun h ↦ hji (unitPos_inj.mp h)
        have hne2 : unitPos j ≠ -unitPos i := unitPos_ne_neg_unitPos j i
        simp [unitPos_apply, Ne.symm hji, hne1, hne2]
    · by_cases hji : j = i
      · subst hji
        simp [(unitPos_ne_neg_unitPos j j).symm]
      · have hne1 : -unitPos j ≠ unitPos i := (unitPos_ne_neg_unitPos i j).symm
        have hne2 : -unitPos j ≠ -unitPos i := fun h ↦ hji (neg_unitPos_inj.mp h)
        simp [unitPos_apply, Ne.symm hji, hne1, hne2]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

theorem isTernarySeq_vecOfPositions {n : ℕ} {P' : Finset (Fin n → ℤ)}
    (hP' : P' ⊆ positions n) : Combinatorics.IsTernarySeq (vecOfPositions P') := by
  intro i
  rw [vecOfPositions_apply_of_subset_positions hP' i]
  split_ifs <;> simp

theorem vecOfPositions_posSet_of_isTernarySeq {n : ℕ} {v : Fin n → ℤ}
    (hv : Combinatorics.IsTernarySeq v) : vecOfPositions (posSet v) = v := by
  ext i
  rw [vecOfPositions_apply_of_subset_positions (posSet_subset_positions v) i]
  simp only [unitPos_mem_posSet_iff, neg_unitPos_mem_posSet_iff]
  rcases hv i with hi | hi | hi <;> simp [hi]

/-- A set of positions `P'` has no opposite pairs if `a ∈ P' → -a ∉ P'`. -/
def HasNoOpposite {n : ℕ} (P' : Finset (Fin n → ℤ)) : Prop :=
  ∀ a ∈ P', -a ∉ P'

theorem hasNoOpposite_posSet {n : ℕ} (v : Fin n → ℤ) : HasNoOpposite (posSet v) :=
  fun _ ha ↦ neg_not_mem_posSet ha

theorem posSet_vecOfPositions {n : ℕ} {P' : Finset (Fin n → ℤ)}
    (hP' : P' ⊆ positions n) (hno : HasNoOpposite P') :
    posSet (vecOfPositions P') = P' := by
  ext a
  rw [mem_posSet_iff]
  constructor
  · rintro ⟨ha, hva⟩
    rcases mem_positions_iff_exists.mp ha with ⟨i, rfl | rfl⟩
    · simp only [dotProduct_unitPos_right] at hva
      rw [vecOfPositions_apply_of_subset_positions hP' i] at hva
      by_cases h1 : unitPos i ∈ P'
      · exact h1
      · split_ifs at hva <;> omega
    · simp only [dotProduct_neg_unitPos_right] at hva
      rw [vecOfPositions_apply_of_subset_positions hP' i] at hva
      by_cases h1 : -unitPos i ∈ P'
      · exact h1
      · split_ifs at hva <;> omega
  · intro ha
    refine ⟨hP' ha, ?_⟩
    rw [vecOfPositions_dotProduct_left]
    have hsum : ∑ b ∈ P', b ⬝ᵥ a = ∑ b ∈ P', (if b = a then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      by_cases hba : b = a
      · subst hba
        simp [dotProduct_self_of_mem_positions (hP' ha)]
      · have hne : b ≠ -a := by
          intro h
          subst h
          exact hno a ha hb
        simp [hba, (dotProduct_eq_zero_iff_of_mem_positions (hP' hb) (hP' ha)).mpr ⟨hba, hne⟩]
    rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]

theorem dotProduct_self_vecOfPositions {n : ℕ} {P' : Finset (Fin n → ℤ)}
    (hP' : P' ⊆ positions n) (hno : HasNoOpposite P') :
    vecOfPositions P' ⬝ᵥ vecOfPositions P' = P'.card := by
  rw [← card_posSet_int_of_isTernarySeq (isTernarySeq_vecOfPositions hP'),
    posSet_vecOfPositions hP' hno]

private theorem sum_ite_mem_eq_card_filter {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    ∑ a ∈ s, (if p a then (1 : ℤ) else 0) = ((s.filter p).card : ℤ) := by
  simp

theorem dotProduct_eq_card_posSet_sub_of_isTernarySeq {n : ℕ} {u v : Fin n → ℤ}
    (hu : Combinatorics.IsTernarySeq u) (hv : Combinatorics.IsTernarySeq v) :
    u ⬝ᵥ v =
      ((posSet u ∩ posSet v).card : ℤ) -
        (((posSet u).filter fun a ↦ -a ∈ posSet v).card : ℤ) := by
  have huvec : u = vecOfPositions (posSet u) := (vecOfPositions_posSet_of_isTernarySeq hu).symm
  conv_lhs => rw [huvec]
  rw [vecOfPositions_dotProduct_left]
  have hterm : ∀ a ∈ posSet u,
      a ⬝ᵥ v = (if a ∈ posSet v then (1 : ℤ) else 0) - if -a ∈ posSet v then 1 else 0 := by
    intro a ha
    have haP := posSet_subset_positions u ha
    rcases mem_positions_iff_exists.mp haP with ⟨i, rfl | rfl⟩
    · simp only [unitPos_dotProduct_left, unitPos_mem_posSet_iff, neg_unitPos_mem_posSet_iff]
      rcases hv i with hi | hi | hi <;> simp [hi]
    · simp only [neg_unitPos_dotProduct_left, neg_unitPos_mem_posSet_iff, neg_neg,
        unitPos_mem_posSet_iff]
      rcases hv i with hi | hi | hi <;> simp [hi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    sum_ite_mem_eq_card_filter, sum_ite_mem_eq_card_filter, Finset.filter_mem_eq_inter]

theorem dotProduct_le_card_inter_posSet_of_isTernarySeq {n : ℕ} {u v : Fin n → ℤ}
    (hu : Combinatorics.IsTernarySeq u) (hv : Combinatorics.IsTernarySeq v) :
    u ⬝ᵥ v ≤ ((posSet u ∩ posSet v).card : ℤ) := by
  rw [dotProduct_eq_card_posSet_sub_of_isTernarySeq hu hv]
  omega

theorem card_inter_posSet_eq_of_dot_eq_self_of_isTernarySeq {n : ℕ} {u v : Fin n → ℤ}
    (hu : Combinatorics.IsTernarySeq u) (hv : Combinatorics.IsTernarySeq v)
    (huv : u ⬝ᵥ v = u ⬝ᵥ u) : posSet u ⊆ posSet v := by
  have h1 : u ⬝ᵥ v ≤ ((posSet u ∩ posSet v).card : ℤ) :=
    dotProduct_le_card_inter_posSet_of_isTernarySeq hu hv
  have h2 : (posSet u ∩ posSet v).card ≤ (posSet u).card :=
    Finset.card_le_card Finset.inter_subset_left
  have h3 : ((posSet u).card : ℤ) = u ⬝ᵥ u := card_posSet_int_of_isTernarySeq hu
  have hcard : (posSet u ∩ posSet v).card = (posSet u).card := by omega
  have heq : posSet u ∩ posSet v = posSet u :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  intro a ha
  rw [← heq] at ha
  exact (Finset.mem_inter.mp ha).2

theorem eq_of_posSet_subset_of_card_eq_of_isTernarySeq {n : ℕ} {u v : Fin n → ℤ}
    (hu : Combinatorics.IsTernarySeq u) (hv : Combinatorics.IsTernarySeq v)
    (hsub : posSet u ⊆ posSet v) (hcard : (posSet u).card = (posSet v).card) : u = v := by
  have heq : posSet u = posSet v := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← vecOfPositions_posSet_of_isTernarySeq hu, ← vecOfPositions_posSet_of_isTernarySeq hv, heq]

theorem sub_pos_of_isTernarySeq {n : ℕ} {v a : Fin n → ℤ}
    (hv : Combinatorics.IsTernarySeq v) (ha : a ∈ posSet v) :
    Combinatorics.IsTernarySeq (v - a) ∧ (v - a) ⬝ᵥ (v - a) = v ⬝ᵥ v - 1 ∧
      posSet (v - a) = (posSet v).erase a := by
  have haP := posSet_subset_positions v ha
  have hva : v ⬝ᵥ a = 1 := (mem_posSet_iff.mp ha).2
  have haa : a ⬝ᵥ a = 1 := dotProduct_self_of_mem_positions haP
  have htern : Combinatorics.IsTernarySeq (v - a) := by
    intro i
    rcases mem_positions_iff_exists.mp haP with ⟨j, rfl | rfl⟩
    · by_cases hij : i = j
      · subst hij
        simp only [unitPos_mem_posSet_iff] at ha
        simp [ha]
      · simp [unitPos_apply, hij, hv i]
    · by_cases hij : i = j
      · subst hij
        simp only [neg_unitPos_mem_posSet_iff] at ha
        simp [ha]
      · simp [unitPos_apply, hij, hv i]
  have hdot : (v - a) ⬝ᵥ (v - a) = v ⬝ᵥ v - 1 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm a v, hva, haa]
    ring
  have hpos : posSet (v - a) = (posSet v).erase a := by
    ext b
    simp only [mem_posSet_iff, Finset.mem_erase, sub_dotProduct]
    constructor
    · rintro ⟨hbP, hvb⟩
      have hba : a ⬝ᵥ b = 0 := by
        rcases dotProduct_of_mem_positions_cases haP hbP with h | h | h
        · have heq := (dotProduct_eq_one_iff_of_mem_positions haP hbP).mp h
          subst heq
          rw [hva, haa] at hvb
          omega
        · have hneg := (dotProduct_eq_neg_one_iff_of_mem_positions haP hbP).mp h
          have hbneg : b = -a := by
            rw [hneg, neg_neg]
          subst hbneg
          rw [dotProduct_neg, hva, dotProduct_neg, haa] at hvb
          omega
        · exact h
      have hne : b ≠ a := by
        intro heq
        subst heq
        rw [haa] at hba
        omega
      refine ⟨hne, hbP, ?_⟩
      linarith
    · rintro ⟨hne, hbP, hvb⟩
      refine ⟨hbP, ?_⟩
      have hne2 : b ≠ -a := by
        intro heq
        subst heq
        exact neg_not_mem_posSet ha (mem_posSet_iff.mpr ⟨hbP, hvb⟩)
      have hba : b ⬝ᵥ a = 0 := (dotProduct_eq_zero_iff_of_mem_positions hbP haP).mpr ⟨hne, hne2⟩
      rw [dotProduct_comm a b, hba, hvb]
      ring
  exact ⟨htern, hdot, hpos⟩

theorem add_pos_of_isTernarySeq {n : ℕ} {h a : Fin n → ℤ}
    (hh : Combinatorics.IsTernarySeq h) (ha : a ∈ positions n)
    (h1 : a ∉ posSet h) (h2 : -a ∉ posSet h) :
    Combinatorics.IsTernarySeq (h + a) ∧ (h + a) ⬝ᵥ (h + a) = h ⬝ᵥ h + 1 ∧
      posSet (h + a) = insert a (posSet h) := by
  have hha : h ⬝ᵥ a = 0 := by
    rcases mem_positions_iff_exists.mp ha with ⟨i, rfl | rfl⟩
    · simp only [unitPos_mem_posSet_iff] at h1
      simp only [neg_unitPos_mem_posSet_iff] at h2
      rcases hh i with hi | hi | hi
      · exact absurd hi h1
      · simp [hi]
      · exact absurd hi h2
    · simp only [neg_unitPos_mem_posSet_iff] at h1
      simp only [neg_neg, unitPos_mem_posSet_iff] at h2
      rcases hh i with hi | hi | hi
      · exact absurd hi h2
      · simp [hi]
      · exact absurd hi h1
  have haa : a ⬝ᵥ a = 1 := dotProduct_self_of_mem_positions ha
  have htern : Combinatorics.IsTernarySeq (h + a) := by
    intro i
    rcases mem_positions_iff_exists.mp ha with ⟨j, rfl | rfl⟩
    · by_cases hij : i = j
      · subst hij
        simp only [dotProduct_unitPos_right] at hha
        simp [hha]
      · simp [unitPos_apply, hij, hh i]
    · by_cases hij : i = j
      · subst hij
        simp only [dotProduct_neg_unitPos_right] at hha
        simp [show h i = 0 by omega]
      · simp [unitPos_apply, hij, hh i]
  have hdot : (h + a) ⬝ᵥ (h + a) = h ⬝ᵥ h + 1 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm a h, hha, haa]
    ring
  have hpos : posSet (h + a) = insert a (posSet h) := by
    ext b
    simp only [mem_posSet_iff, Finset.mem_insert, add_dotProduct]
    constructor
    · rintro ⟨hbP, hhb⟩
      by_cases hba : b = a
      · exact Or.inl hba
      · refine Or.inr ⟨hbP, ?_⟩
        by_cases hbaneg : b = -a
        · subst hbaneg
          rw [dotProduct_neg, dotProduct_neg, haa] at hhb
          have hbpos : a ∈ posSet h := by
            refine mem_posSet_iff.mpr ⟨ha, ?_⟩
            linarith
          exact absurd hbpos h1
        · have hab : a ⬝ᵥ b = 0 :=
            (dotProduct_eq_zero_iff_of_mem_positions ha hbP).mpr ⟨Ne.symm hba, fun heq ↦
              hbaneg (by rw [heq, neg_neg])⟩
          linarith
    · rintro (rfl | ⟨hbP, hhb⟩)
      · refine ⟨ha, ?_⟩
        linarith
      · refine ⟨hbP, ?_⟩
        have hba : b ≠ a := fun heq ↦ h1 (heq ▸ mem_posSet_iff.mpr ⟨hbP, hhb⟩)
        have hbaneg : b ≠ -a := fun heq ↦ h2 (heq ▸ mem_posSet_iff.mpr ⟨hbP, hhb⟩)
        have hab : b ⬝ᵥ a = 0 :=
          (dotProduct_eq_zero_iff_of_mem_positions hbP ha).mpr ⟨hba, hbaneg⟩
        rw [dotProduct_comm a b, hab, hhb]
        ring
  exact ⟨htern, hdot, hpos⟩

end Papers.arxiv_2606_12178
