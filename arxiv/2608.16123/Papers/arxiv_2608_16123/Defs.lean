module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Vaughn, "A Simple Las Vegas
   Algorithm for Sparse Nonnegative Convolution", arXiv:2608.16123,
   https://arxiv.org/abs/2608.16123. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import CslibFrontier.Foundations.Algebra.DFT
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Sparse Nonnegative Convolution: Core Definitions and Support Bounds

Core definitions and preliminary results from Sections 2–3 of Trevor Vaughn,
"A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution" (`arXiv:2608.16123`).

## Main definitions

- `supp`, `l1Norm`, `linfNorm`: support, $\ell_1$-norm, and $\ell_\infty$-norm of nonnegative
  integer vectors `Fin n → ℕ`.
- `conv`, `cyclicConvNat`: ordinary convolution `A ⋆ B` and cyclic convolution `P ⋆_m Q`.
- `SparseVec`, `ValidSparse`, `sparseEval`, `Represents`, `toSparse`: sparse index-value list
  representations of vectors.
- `coalesceSortedM`: `TimeM ℕ`-tracked sorting and coalescing of key-value records via
  `Cslib.Algorithms.Lean.TimeM.mergeSort`.

## Main results

- `l1Norm_conv`: $\|A \star B\|_1 = \|A\|_1 \|B\|_1$.
- `input_support_bounds` (`lem:input_support`): for nonzero `A, B : Fin n → ℕ`,
  `a + b - 1 ≤ t ≤ a * b` and `max a b ≤ t`.
- `coalesceSortedM_represents`, `coalesceSortedM_time_le`: correctness and
  $O(k \log(k + 2))$ operation bound for sparse record aggregation.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean

/-! ### Nonnegative vectors, norms, and convolutions -/

/-- The support of a nonnegative integer vector `V : Fin n → ℕ`. -/
def supp {n : ℕ} (V : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ V i ≠ 0

/-- Filter characterization of `supp V`. -/
theorem supp_eq_filter {n : ℕ} (V : Fin n → ℕ) :
    supp V = Finset.univ.filter fun i ↦ V i ≠ 0 := by
  rfl

/-- Membership in `supp V`. -/
@[simp]
theorem mem_supp_iff {n : ℕ} {V : Fin n → ℕ} {i : Fin n} : i ∈ supp V ↔ V i ≠ 0 := by
  simp [supp]

/-- Positivity characterization of support membership. -/
theorem mem_supp_iff_pos {n : ℕ} {V : Fin n → ℕ} {i : Fin n} : i ∈ supp V ↔ 0 < V i := by
  simp [supp, Nat.pos_iff_ne_zero]

/-- The support of the zero vector is empty. -/
@[simp]
theorem supp_zero {n : ℕ} : supp (0 : Fin n → ℕ) = ∅ := by
  ext i; simp

/-- The support is empty iff the vector is identically zero. -/
theorem supp_eq_empty_iff {n : ℕ} {V : Fin n → ℕ} : supp V = ∅ ↔ V = 0 := by
  constructor
  · intro h; ext i
    have hi : i ∉ supp V := by rw [h]; simp
    simpa [mem_supp_iff] using hi
  · rintro rfl; exact supp_zero

/-- The support is nonempty iff the vector is nonzero. -/
theorem supp_nonempty_iff {n : ℕ} {V : Fin n → ℕ} : (supp V).Nonempty ↔ V ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, supp_eq_empty_iff]

/-- The support cardinality is at most the vector length. -/
theorem card_supp_le {n : ℕ} (V : Fin n → ℕ) : (supp V).card ≤ n := by
  simpa using Finset.card_le_univ (supp V)

/-- The $\ell_1$-norm $\|V\|_1 = \sum_{i \in [n]} V_i$ of a nonnegative integer vector. -/
def l1Norm {n : ℕ} (V : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, V i

/-- Sum characterization of `l1Norm V`. -/
theorem l1Norm_eq_sum {n : ℕ} (V : Fin n → ℕ) : l1Norm V = ∑ i : Fin n, V i := by
  rfl

/-- The $\ell_1$-norm of the zero vector is zero. -/
@[simp]
theorem l1Norm_zero {n : ℕ} : l1Norm (0 : Fin n → ℕ) = 0 := by
  simp [l1Norm]

/-- The $\ell_1$-norm sums over `supp V`. -/
theorem l1Norm_eq_sum_supp {n : ℕ} (V : Fin n → ℕ) :
    l1Norm V = ∑ i ∈ supp V, V i := by
  unfold l1Norm
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simpa [mem_supp_iff] using hi

/-- The $\ell_1$-norm is zero iff the vector is identically zero. -/
theorem l1Norm_eq_zero_iff {n : ℕ} {V : Fin n → ℕ} : l1Norm V = 0 ↔ V = 0 := by
  simp [l1Norm, Finset.sum_eq_zero_iff, funext_iff]

/-- The $\ell_\infty$-norm $\|V\|_\infty = \max_{i \in [n]} V_i$ of a nonnegative integer vector. -/
def linfNorm {n : ℕ} (V : Fin n → ℕ) : ℕ :=
  Finset.univ.sup V

/-- Every coordinate is bounded by `linfNorm V`. -/
theorem le_linfNorm {n : ℕ} (V : Fin n → ℕ) (i : Fin n) : V i ≤ linfNorm V :=
  Finset.le_sup (Finset.mem_univ i)

/-- The $\ell_1$-norm is bounded by `|supp V| * ‖V‖_∞`. -/
theorem l1Norm_le_card_supp_mul_linfNorm {n : ℕ} (V : Fin n → ℕ) :
    l1Norm V ≤ (supp V).card * linfNorm V := by
  rw [l1Norm_eq_sum_supp]
  calc ∑ i ∈ supp V, V i
      ≤ ∑ _i ∈ supp V, linfNorm V := Finset.sum_le_sum fun i _ ↦ le_linfNorm V i
    _ = (supp V).card * linfNorm V := by simp

/-- The $\ell_1$-norm is bounded by `n * ‖V‖_∞`. -/
theorem l1Norm_le_len_mul_linfNorm {n : ℕ} (V : Fin n → ℕ) :
    l1Norm V ≤ n * linfNorm V :=
  (l1Norm_le_card_supp_mul_linfNorm V).trans (Nat.mul_le_mul_right _ (card_supp_le V))

/-- Ordinary convolution `A ⋆ B : Fin (2 * n - 1) → ℕ` of two nonnegative integer vectors
`A, B : Fin n → ℕ`, defined by `(A ⋆ B)_z = ∑_{x + y = z} A_x B_y`. -/
def conv {n : ℕ} (A B : Fin n → ℕ) (z : Fin (2 * n - 1)) : ℕ :=
  ∑ x : Fin n, ∑ y : Fin n, if x.val + y.val = z.val then A x * B y else 0

/-- Pointwise evaluation formula for `conv`. -/
theorem conv_apply {n : ℕ} (A B : Fin n → ℕ) (z : Fin (2 * n - 1)) :
    conv A B z = ∑ x : Fin n, ∑ y : Fin n, if x.val + y.val = z.val then A x * B y else 0 := by
  rfl

/-- Convolution with zero on the left is zero. -/
@[simp]
theorem conv_zero_left {n : ℕ} (B : Fin n → ℕ) : conv 0 B = 0 := by
  ext z; simp [conv]

/-- Convolution with zero on the right is zero. -/
@[simp]
theorem conv_zero_right {n : ℕ} (A : Fin n → ℕ) : conv A 0 = 0 := by
  ext z; simp [conv]

/-- A coordinate `z` lies in `supp (conv A B)` iff `z = x + y` for some `x ∈ supp A`,
`y ∈ supp B`. -/
theorem mem_supp_conv_iff {n : ℕ} {A B : Fin n → ℕ} {z : Fin (2 * n - 1)} :
    z ∈ supp (conv A B) ↔ ∃ x ∈ supp A, ∃ y ∈ supp B, x.val + y.val = z.val := by
  rw [mem_supp_iff_pos]
  simp only [conv, Finset.sum_pos_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, y, hpos⟩
    split_ifs at hpos with hxy
    · exact ⟨x, mem_supp_iff_pos.mpr (Nat.pos_of_mul_pos_right hpos),
        y, mem_supp_iff_pos.mpr (Nat.pos_of_mul_pos_left hpos), hxy⟩
    · omega
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x, y, ?_⟩
    simp only [hxy, ↓reduceIte]
    exact Nat.mul_pos (mem_supp_iff_pos.mp hx) (mem_supp_iff_pos.mp hy)

/-- The $\ell_1$-norm is multiplicative under nonnegative convolution:
`‖A ⋆ B‖₁ = ‖A‖₁ * ‖B‖₁`. -/
theorem l1Norm_conv {n : ℕ} (A B : Fin n → ℕ) :
    l1Norm (conv A B) = l1Norm A * l1Norm B := by
  unfold l1Norm conv
  rw [Finset.sum_comm]
  trans ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin (2 * n - 1),
      if x.val + y.val = z.val then A x * B y else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hlt : x.val + y.val < 2 * n - 1 := by omega
    rw [Finset.sum_eq_single ⟨x.val + y.val, hlt⟩]
    · simp
    · intro z _ hne
      have : x.val + y.val ≠ z.val := fun h ↦ hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Cyclic convolution of two length-`m` nonnegative integer vectors, matching `Cslib.cyclicConv`
over any commutative ring. -/
def cyclicConvNat {m : ℕ} (P Q : Fin m → ℕ) (r : Fin m) : ℕ :=
  ∑ x : Fin m, P x * Q (r - x)

/-- Casting `cyclicConvNat` into any commutative ring yields `Cslib.cyclicConv`. -/
theorem natCast_cyclicConvNat {R : Type*} [CommRing R] {m : ℕ}
    (P Q : Fin m → ℕ) (r : Fin m) :
    (cyclicConvNat P Q r : R) =
      Cslib.cyclicConv (fun i ↦ (P i : R)) (fun i ↦ (Q i : R)) r := by
  simp [cyclicConvNat, Cslib.cyclicConv]

/-- Double-sum characterization of cyclic convolution:
`(P ⋆_m Q)_r = ∑_{x, y ∈ Fin m, x + y = r} P_x Q_y`. -/
theorem cyclicConvNat_eq_sum {m : ℕ} (P Q : Fin m → ℕ) (r : Fin m) :
    cyclicConvNat P Q r =
      ∑ x : Fin m, ∑ y : Fin m, if x + y = r then P x * Q y else 0 := by
  have : NeZero m := ⟨(Nat.pos_of_ne_zero fun h0 ↦ (h0 ▸ r).elim0).ne'⟩
  unfold cyclicConvNat
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (r - x)]
  · simp [add_sub_cancel]
  · intro y _ hne
    have : x + y ≠ r := fun h ↦ hne (by rw [← h, add_sub_cancel_left])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Folding an ordinary convolution `conv P Q` modulo `m` recovers `cyclicConvNat P Q`. -/
theorem cyclicConvNat_eq_fold_conv {m : ℕ} (P Q : Fin m → ℕ) (r : Fin m) :
    cyclicConvNat P Q r =
      conv P Q ⟨r.val, by omega⟩ +
        if h : r.val + m < 2 * m - 1 then conv P Q ⟨r.val + m, h⟩ else 0 := by
  have hm_ne0 : m ≠ 0 := fun h0 ↦ (h0 ▸ r).elim0
  rw [cyclicConvNat_eq_sum]
  unfold conv
  split_ifs with h
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hxy_lt : x.val + y.val < 2 * m := by omega
    by_cases h1 : x.val + y.val = r.val
    · have h2 : x.val + y.val ≠ r.val + m := by omega
      have hmod : x + y = r := Fin.ext (by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt r.isLt])
      simp [h1, hmod, hm_ne0]
    · by_cases h2 : x.val + y.val = r.val + m
      · have hmod : x + y = r := Fin.ext (by
          rw [Fin.val_add, h2, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt])
        simp [h2, hmod, hm_ne0]
      · have hmod : x + y ≠ r := by
          intro heq
          have hv : (x.val + y.val) % m = r.val := by
            have := congrArg Fin.val heq
            simpa [Fin.val_add] using this
          by_cases hlt : x.val + y.val < m
          · rw [Nat.mod_eq_of_lt hlt] at hv; exact h1 hv
          · have hlt2 : x.val + y.val - m < m := by omega
            have hsub : (x.val + y.val) % m = x.val + y.val - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            rw [hsub] at hv; exact h2 (by omega)
        simp [h1, h2, hmod]
  · rw [add_zero]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hxy_lt : x.val + y.val < 2 * m - 1 := by omega
    have hr_eq : r.val = m - 1 := by omega
    have hiff : x + y = r ↔ x.val + y.val = r.val := by
      constructor
      · intro heq
        have hv : (x.val + y.val) % m = r.val := by
          have := congrArg Fin.val heq
          simpa [Fin.val_add] using this
        by_cases hlt : x.val + y.val < m
        · rwa [Nat.mod_eq_of_lt hlt] at hv
        · have hlt2 : x.val + y.val - m < m := by omega
          have hsub : (x.val + y.val) % m = x.val + y.val - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
          rw [hsub] at hv; omega
      · intro heq
        exact Fin.ext (by rw [Fin.val_add, heq, Nat.mod_eq_of_lt r.isLt])
    simp [hiff]

/-! ### Lemma `lem:input_support`: Input support bounds -/

/-- Upper bound `|supp (A ⋆ B)| ≤ |supp A| * |supp B|`. -/
theorem card_supp_conv_le {n : ℕ} (A B : Fin n → ℕ) :
    (supp (conv A B)).card ≤ (supp A).card * (supp B).card := by
  let f : Fin n × Fin n → Fin (2 * n - 1) := fun p ↦ ⟨p.1.val + p.2.val, by omega⟩
  have hsub : supp (conv A B) ⊆ (supp A ×ˢ supp B).image f := by
    intro z hz
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_supp_conv_iff.mp hz
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, Fin.ext hxy⟩
  calc (supp (conv A B)).card
      ≤ ((supp A ×ˢ supp B).image f).card := Finset.card_le_card hsub
    _ ≤ (supp A ×ˢ supp B).card := Finset.card_image_le
    _ = (supp A).card * (supp B).card := Finset.card_product _ _

/-- Lower bound `|supp A| + |supp B| - 1 ≤ |supp (A ⋆ B)|` for nonzero `A, B`. -/
theorem le_card_supp_conv {n : ℕ} {A B : Fin n → ℕ}
    (hA : (supp A).Nonempty) (hB : (supp B).Nonempty) :
    (supp A).card + (supp B).card - 1 ≤ (supp (conv A B)).card := by
  let xMax := (supp A).max' hA
  let yMin := (supp B).min' hB
  have hxMax_mem : xMax ∈ supp A := Finset.max'_mem (supp A) hA
  have hyMin_mem : yMin ∈ supp B := Finset.min'_mem (supp B) hB
  let S₁ : Finset (Fin (2 * n - 1)) :=
    (supp A).image fun x ↦ ⟨x.val + yMin.val, by omega⟩
  let S₂ : Finset (Fin (2 * n - 1)) :=
    ((supp B).erase yMin).image fun y ↦ ⟨xMax.val + y.val, by omega⟩
  have hS₁_sub : S₁ ⊆ supp (conv A B) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact mem_supp_conv_iff.mpr ⟨x, hx, yMin, hyMin_mem, rfl⟩
  have hS₂_sub : S₂ ⊆ supp (conv A B) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact mem_supp_conv_iff.mpr ⟨xMax, hxMax_mem, y, Finset.mem_of_mem_erase hy, rfl⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hz₂
    have hxy_eq : xMax.val + y.val = x.val + yMin.val := congrArg Fin.val hEq
    have hx_le : x.val ≤ xMax.val := Finset.le_max' (supp A) x hx
    have hy_ne : y ≠ yMin := (Finset.mem_erase.mp hy).1
    have hy_ge : yMin.val ≤ y.val := Finset.min'_le (supp B) y (Finset.mem_of_mem_erase hy)
    have hy_gt : yMin.val < y.val := lt_of_le_of_ne hy_ge (fun h ↦ hy_ne (Fin.ext h.symm))
    omega
  have hS₁_card : S₁.card = (supp A).card := by
    apply Finset.card_image_of_injective
    intro x₁ x₂ h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hS₂_card : S₂.card = (supp B).card - 1 := by
    rw [Finset.card_image_of_injective, Finset.card_erase_of_mem hyMin_mem]
    intro y₁ y₂ h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hcard : S₁.card + S₂.card ≤ (supp (conv A B)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
  have hB_pos : 1 ≤ (supp B).card := Finset.Nonempty.card_pos hB
  omega

/-- **Lemma `lem:input_support` (Vaughn, `main.tex:178-181`)**: for nonzero nonnegative vectors
`A, B : Fin n → ℕ` with `a = |supp A|`, `b = |supp B|`, and `t = |supp (A ⋆ B)|`, we have
`a + b - 1 ≤ t ≤ a * b` and `max a b ≤ t`. -/
theorem input_support_bounds {n : ℕ} {A B : Fin n → ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (supp A).card + (supp B).card - 1 ≤ (supp (conv A B)).card ∧
      (supp (conv A B)).card ≤ (supp A).card * (supp B).card ∧
      max (supp A).card (supp B).card ≤ (supp (conv A B)).card := by
  have hA' : (supp A).Nonempty := supp_nonempty_iff.mpr hA
  have hB' : (supp B).Nonempty := supp_nonempty_iff.mpr hB
  have hlo := le_card_supp_conv hA' hB'
  have hhi := card_supp_conv_le A B
  have ha : 1 ≤ (supp A).card := Finset.Nonempty.card_pos hA'
  have hb : 1 ≤ (supp B).card := Finset.Nonempty.card_pos hB'
  refine ⟨hlo, hhi, ?_⟩
  omega

/-! ### Sparse vector representations -/

/-- A sparse vector represented as a list of `(index, value)` pairs. -/
abbrev SparseVec := List (ℕ × ℕ)

/-- A sparse list `L` is valid for dimension `n` when all indices lie in `[n]`, all values are
strictly positive, and indices are pairwise distinct. -/
def ValidSparse (n : ℕ) (L : SparseVec) : Prop :=
  (∀ p ∈ L, p.1 < n ∧ 0 < p.2) ∧ (L.map Prod.fst).Nodup

/-- Characterization of `ValidSparse n L`. -/
theorem validSparse_iff (n : ℕ) (L : SparseVec) :
    ValidSparse n L ↔ (∀ p ∈ L, p.1 < n ∧ 0 < p.2) ∧ (L.map Prod.fst).Nodup := by
  rfl

/-- Entries of a valid sparse list have in-range keys and positive values. -/
theorem ValidSparse.bounds {n : ℕ} {L : SparseVec} (h : ValidSparse n L) {p : ℕ × ℕ}
    (hp : p ∈ L) : p.1 < n ∧ 0 < p.2 :=
  h.1 p hp

/-- Keys of a valid sparse list are pairwise distinct. -/
theorem ValidSparse.nodup {n : ℕ} {L : SparseVec} (h : ValidSparse n L) :
    (L.map Prod.fst).Nodup :=
  h.2

/-- Value of a key-value list `L` at coordinate `k`, summing all entries with key `k`. -/
def sparseEval (L : SparseVec) (k : ℕ) : ℕ :=
  ((L.filter fun p ↦ p.1 = k).map Prod.snd).sum

/-- `sparseEval` of the empty list is zero. -/
@[simp]
theorem sparseEval_nil (k : ℕ) : sparseEval [] k = 0 := by simp [sparseEval]

/-- `sparseEval` on a cons. -/
theorem sparseEval_cons (p : ℕ × ℕ) (L : SparseVec) (k : ℕ) :
    sparseEval (p :: L) k = (if p.1 = k then p.2 else 0) + sparseEval L k := by
  unfold sparseEval
  by_cases h : p.1 = k <;> simp [h]

/-- `sparseEval` is additive under list concatenation. -/
theorem sparseEval_append (L₁ L₂ : SparseVec) (k : ℕ) :
    sparseEval (L₁ ++ L₂) k = sparseEval L₁ k + sparseEval L₂ k := by
  simp [sparseEval, List.filter_append]

/-- `sparseEval` is invariant under list permutations. -/
theorem sparseEval_perm {L₁ L₂ : SparseVec} (h : L₁.Perm L₂) (k : ℕ) :
    sparseEval L₁ k = sparseEval L₂ k := by
  unfold sparseEval
  exact ((h.filter _).map Prod.snd).sum_eq

/-- If `(k, v) ∈ L` and keys in `L` are distinct, then `sparseEval L k = v`. -/
theorem sparseEval_of_mem_nodup {L : SparseVec} (hnd : (L.map Prod.fst).Nodup)
    {k v : ℕ} (hmem : (k, v) ∈ L) : sparseEval L k = v := by
  induction L with
  | nil => simp at hmem
  | cons p rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [sparseEval_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hzero : sparseEval rest k = 0 := by
        unfold sparseEval
        have hf : rest.filter (fun q ↦ q.1 = k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq
          simp only [decide_eq_true_eq]
          intro hqk
          exact hnd.1 (List.mem_map.mpr ⟨q, hq, hqk⟩)
        simp [hf]
      simp [hzero]
    · have hp : p.1 ≠ k := fun heq ↦ hnd.1 (List.mem_map.mpr ⟨(k, v), hrest, heq.symm⟩)
      simp [hp, ih hnd.2 hrest]

/-- If `k` is not a key of `L`, then `sparseEval L k = 0`. -/
theorem sparseEval_eq_zero_of_not_mem {L : SparseVec} {k : ℕ} (hk : k ∉ L.map Prod.fst) :
    sparseEval L k = 0 := by
  unfold sparseEval
  have hf : L.filter (fun p ↦ p.1 = k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [decide_eq_true_eq]
    intro hpk
    exact hk (List.mem_map.mpr ⟨p, hp, hpk⟩)
  simp [hf]

/-- `L` faithfully represents `V : Fin n → ℕ` as a sparse vector. -/
def Represents {n : ℕ} (L : SparseVec) (V : Fin n → ℕ) : Prop :=
  ValidSparse n L ∧ ∀ i : Fin n, sparseEval L i.val = V i

/-- Characterization of `Represents L V`. -/
theorem represents_iff {n : ℕ} (L : SparseVec) (V : Fin n → ℕ) :
    Represents L V ↔ ValidSparse n L ∧ ∀ i : Fin n, sparseEval L i.val = V i := by
  rfl

/-- A faithful sparse representation is valid. -/
theorem Represents.valid {n : ℕ} {L : SparseVec} {V : Fin n → ℕ} (h : Represents L V) :
    ValidSparse n L :=
  h.1

/-- A faithful sparse representation evaluates to `V i` at every coordinate `i`. -/
theorem Represents.eval {n : ℕ} {L : SparseVec} {V : Fin n → ℕ} (h : Represents L V) (i : Fin n) :
    sparseEval L i.val = V i :=
  h.2 i

/-- The empty list represents the zero vector. -/
theorem represents_nil_zero (n : ℕ) : Represents [] (0 : Fin n → ℕ) := by
  refine ⟨⟨by simp, by simp⟩, fun _ ↦ ?_⟩
  simp [sparseEval]

/-- The length of a valid sparse representation equals `|supp V|`. -/
theorem Represents.length_eq_card_supp {n : ℕ} {L : SparseVec} {V : Fin n → ℕ}
    (h : Represents L V) : L.length = (supp V).card := by
  have hmap : (L.map Prod.fst).toFinset = (supp V).image Fin.val := by
    ext k
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, mem_supp_iff_pos]
    constructor
    · rintro ⟨⟨k', v⟩, hmem, rfl⟩
      have ⟨hkn, hvpos⟩ := h.1.1 (k', v) hmem
      refine ⟨⟨k', hkn⟩, ?_, rfl⟩
      rw [← h.2 ⟨k', hkn⟩, sparseEval_of_mem_nodup h.1.2 hmem]
      exact hvpos
    · rintro ⟨i, hi, rfl⟩
      by_contra hnot
      have hz := sparseEval_eq_zero_of_not_mem (L := L) (k := i.val) (by
        intro hmem; exact hnot (by simpa using hmem))
      rw [h.2 i] at hz
      omega
  have hcard1 : L.length = (L.map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup h.1.2, List.length_map]
  have hcard2 : ((supp V).image Fin.val).card = (supp V).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  rw [hcard1, hmap, hcard2]

/-- The sum of stored values in a valid sparse representation equals `l1Norm V`. -/
theorem Represents.sum_snd_eq_l1Norm {n : ℕ} {L : SparseVec} {V : Fin n → ℕ}
    (h : Represents L V) : (L.map Prod.snd).sum = l1Norm V := by
  have hsum : ∀ (M : SparseVec), (∀ p ∈ M, p.1 < n) →
      (M.map Prod.snd).sum = ∑ i : Fin n, sparseEval M i.val := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons p rest ih =>
      intro hlt
      rw [List.map_cons, List.sum_cons, ih (fun q hq ↦ hlt q (List.mem_cons_of_mem _ hq))]
      have hp : p.1 < n := hlt p List.mem_cons_self
      simp_rw [sparseEval_cons, Finset.sum_add_distrib]
      congr 1
      symm
      rw [Finset.sum_eq_single ⟨p.1, hp⟩]
      · simp
      · intro i _ hne
        have : p.1 ≠ i.val := fun heq ↦ hne (Fin.ext heq.symm)
        simp [this]
      · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hsum L (fun p hp ↦ (h.1.1 p hp).1)]
  unfold l1Norm
  exact Finset.sum_congr rfl fun i _ ↦ h.2 i

/-- A valid sparse representation is empty iff the represented vector is zero. -/
theorem Represents.isEmpty_iff {n : ℕ} {L : SparseVec} {V : Fin n → ℕ}
    (h : Represents L V) : L.isEmpty = true ↔ V = 0 := by
  rw [List.isEmpty_iff, ← List.length_eq_zero_iff, h.length_eq_card_supp,
    Finset.card_eq_zero, supp_eq_empty_iff]

/-- Canonical dense vector decoded from a valid sparse list. -/
def denseOfSparse (n : ℕ) (L : SparseVec) : Fin n → ℕ :=
  fun i ↦ sparseEval L i.val

/-- Pointwise evaluation of `denseOfSparse`. -/
theorem denseOfSparse_apply (n : ℕ) (L : SparseVec) (i : Fin n) :
    denseOfSparse n L i = sparseEval L i.val := by
  rfl

/-- Every `ValidSparse n L` represents `denseOfSparse n L`. -/
theorem ValidSparse.represents_denseOfSparse {n : ℕ} {L : SparseVec} (h : ValidSparse n L) :
    Represents L (denseOfSparse n L) := by
  exact ⟨h, fun _ ↦ rfl⟩

/-- Canonical sparse list of a dense vector `V : Fin n → ℕ`. -/
def toSparse {n : ℕ} (V : Fin n → ℕ) : SparseVec :=
  (List.finRange n).filterMap fun i ↦ if V i = 0 then none else some (i.val, V i)

/-- `toSparse V` faithfully represents `V`. -/
theorem toSparse_represents {n : ℕ} (V : Fin n → ℕ) : Represents (toSparse V) V := by
  have hmem : ∀ p, p ∈ toSparse V ↔ ∃ i : Fin n, V i ≠ 0 ∧ p = (i.val, V i) := by
    intro p
    simp only [toSparse, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h0 : V i = 0
      · simp [h0] at hi
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hi
        exact ⟨i, h0, hi.symm⟩
    · rintro ⟨i, h0, rfl⟩
      exact ⟨i, by simp [h0]⟩
  have hnd : ((toSparse V).map Prod.fst).Nodup := by
    have hsub : (toSparse V).map Prod.fst =
        ((List.finRange n).filter fun i ↦ V i ≠ 0).map Fin.val := by
      unfold toSparse
      induction List.finRange n with
      | nil => simp
      | cons i rest ih =>
        by_cases h0 : V i = 0
        · simp [h0, ih]
        · simp [h0, ih]
    rw [hsub]
    exact (List.nodup_finRange n |>.filter _).map Fin.val_injective
  refine ⟨⟨fun p hp ↦ ?_, hnd⟩, fun i ↦ ?_⟩
  · obtain ⟨i, h0, rfl⟩ := (hmem p).mp hp
    exact ⟨i.isLt, Nat.pos_of_ne_zero h0⟩
  · by_cases h0 : V i = 0
    · rw [h0]
      apply sparseEval_eq_zero_of_not_mem
      intro hk
      obtain ⟨p, hp, hpk⟩ := List.mem_map.mp hk
      obtain ⟨j, hj0, rfl⟩ := (hmem p).mp hp
      have hij : j = i := Fin.ext hpk
      exact hj0 (hij ▸ h0)
    · exact sparseEval_of_mem_nodup hnd ((hmem (i.val, V i)).mpr ⟨i, h0, rfl⟩)

/-! ### Cost-tracked sorting and coalescing via `Cslib.Algorithms.Lean.TimeM.mergeSort` -/

/-- Linear pass combining adjacent equal keys in a key-sorted list and dropping zero sums. -/
private def combineAdjAux : ℕ → ℕ → List (ℕ ×ₗ ℕ) → TimeM ℕ SparseVec
  | k, acc, [] => do
    TimeM.tick 1
    return if acc = 0 then [] else [(k, acc)]
  | k, acc, p :: rest => do
    TimeM.tick 1
    let p' := ofLex p
    if p'.1 = k then
      combineAdjAux k (acc + p'.2) rest
    else
      let tail ← combineAdjAux p'.1 p'.2 rest
      return if acc = 0 then tail else (k, acc) :: tail

/-- Linear pass coalescing adjacent equal keys in a key-sorted list. -/
private def combineAdjM : List (ℕ ×ₗ ℕ) → TimeM ℕ SparseVec
  | [] => do
    TimeM.tick 1
    return []
  | p :: rest =>
    let p' := ofLex p
    combineAdjAux p'.1 p'.2 rest

private theorem combineAdjAux_time (k acc : ℕ) (xs : List (ℕ ×ₗ ℕ)) :
    (combineAdjAux k acc xs).time = xs.length + 1 := by
  induction xs generalizing k acc with
  | nil => simp [combineAdjAux]
  | cons p rest ih =>
    unfold combineAdjAux
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    by_cases hp : (ofLex p).1 = k
    · simp only [hp, ↓reduceIte]
      rw [ih]; omega
    · simp only [hp, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, add_zero]
      rw [ih]; omega

private theorem combineAdjM_time (xs : List (ℕ ×ₗ ℕ)) :
    (combineAdjM xs).time ≤ xs.length + 1 := by
  cases xs with
  | nil => simp [combineAdjM]
  | cons p rest =>
    simp only [combineAdjM, combineAdjAux_time, List.length_cons]
    omega

private theorem combineAdjAux_sparseEval (k acc : ℕ) (xs : List (ℕ ×ₗ ℕ)) (q : ℕ) :
    sparseEval (combineAdjAux k acc xs).ret q =
      (if k = q then acc else 0) + sparseEval (xs.map ofLex) q := by
  induction xs generalizing k acc with
  | nil =>
    unfold combineAdjAux
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.map_nil, sparseEval_nil, add_zero]
    by_cases h0 : acc = 0
    · simp [h0]
    · by_cases hkq : k = q <;> simp [h0, sparseEval_cons, hkq]
  | cons p rest ih =>
    unfold combineAdjAux
    simp only [TimeM.ret_bind, List.map_cons, sparseEval_cons]
    by_cases hp : (ofLex p).1 = k
    · simp only [hp, ↓reduceIte]
      rw [ih]
      by_cases hkq : k = q
      · simp [hkq]; omega
      · simp [hkq]
    · simp only [hp, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      by_cases h0 : acc = 0
      · simp only [h0, ↓reduceIte]
        rw [ih]
        by_cases hkq : k = q <;> simp [hkq]
      · simp only [h0, ↓reduceIte]
        rw [sparseEval_cons, ih]

private theorem combineAdjM_sparseEval (xs : List (ℕ ×ₗ ℕ)) (q : ℕ) :
    sparseEval (combineAdjM xs).ret q = sparseEval (xs.map ofLex) q := by
  cases xs with
  | nil => simp [combineAdjM]
  | cons p rest =>
    simp only [combineAdjM, combineAdjAux_sparseEval, List.map_cons, sparseEval_cons]

private theorem combineAdjAux_pos (k acc : ℕ) (xs : List (ℕ ×ₗ ℕ)) :
    ∀ r ∈ (combineAdjAux k acc xs).ret, 0 < r.2 := by
  induction xs generalizing k acc with
  | nil =>
    unfold combineAdjAux
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    by_cases h0 : acc = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, List.mem_singleton]
      intro r hr; rw [hr]; omega
  | cons p rest ih =>
    unfold combineAdjAux
    simp only [TimeM.ret_bind]
    by_cases hp : (ofLex p).1 = k
    · simp only [hp, ↓reduceIte]; exact ih _ _
    · simp only [hp, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      by_cases h0 : acc = 0
      · simp only [h0, ↓reduceIte]; exact ih _ _
      · simp only [h0, ↓reduceIte]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | htail
        · omega
        · exact ih _ _ r htail

private theorem combineAdjAux_keys_mem (k acc : ℕ) (xs : List (ℕ ×ₗ ℕ)) :
    ∀ r ∈ (combineAdjAux k acc xs).ret, r.1 = k ∨ ∃ p ∈ xs, (ofLex p).1 = r.1 := by
  induction xs generalizing k acc with
  | nil =>
    unfold combineAdjAux
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    by_cases h0 : acc = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, List.mem_singleton]
      intro r hr; left; rw [hr]
  | cons p rest ih =>
    unfold combineAdjAux
    simp only [TimeM.ret_bind]
    by_cases hp : (ofLex p).1 = k
    · simp only [hp, ↓reduceIte]
      intro r hr
      rcases ih _ _ r hr with h1 | ⟨q, hq, hqr⟩
      · exact Or.inl h1
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqr⟩
    · simp only [hp, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      by_cases h0 : acc = 0
      · simp only [h0, ↓reduceIte]
        intro r hr
        rcases ih _ _ r hr with h1 | ⟨q, hq, hqr⟩
        · exact Or.inr ⟨p, List.mem_cons_self, h1.symm⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqr⟩
      · simp only [h0, ↓reduceIte]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | htail
        · exact Or.inl rfl
        · rcases ih _ _ r htail with h1 | ⟨q, hq, hqr⟩
          · exact Or.inr ⟨p, List.mem_cons_self, h1.symm⟩
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqr⟩

private theorem fst_le_of_lex_le {a b : ℕ ×ₗ ℕ} (h : a ≤ b) : (ofLex a).1 ≤ (ofLex b).1 := by
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

private theorem combineAdjAux_keys_gt (k acc : ℕ) (xs : List (ℕ ×ₗ ℕ))
    (hle : ∀ p ∈ xs, k ≤ (ofLex p).1) :
    ∀ r ∈ (combineAdjAux k acc xs).ret, k ≤ r.1 := by
  intro r hr
  rcases combineAdjAux_keys_mem k acc xs r hr with h1 | ⟨p, hp, hpr⟩
  · omega
  · rw [← hpr]; exact hle p hp

private theorem combineAdjAux_pairwise_lt (k acc : ℕ) (xs : List (ℕ ×ₗ ℕ))
    (hsort : List.Pairwise (· ≤ ·) xs)
    (hle : ∀ p ∈ xs, k ≤ (ofLex p).1) :
    ((combineAdjAux k acc xs).ret.map Prod.fst).Pairwise (· < ·) := by
  induction xs generalizing k acc with
  | nil =>
    unfold combineAdjAux
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    by_cases h0 : acc = 0 <;> simp [h0]
  | cons p rest ih =>
    have hsort' := List.pairwise_cons.mp hsort
    unfold combineAdjAux
    simp only [TimeM.ret_bind]
    by_cases hp : (ofLex p).1 = k
    · simp only [hp, ↓reduceIte]
      exact ih k (acc + (ofLex p).2) hsort'.2 (fun q hq ↦ hle q (List.mem_cons_of_mem _ hq))
    · simp only [hp, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have htail := ih (ofLex p).1 (ofLex p).2 hsort'.2
        (fun q hq ↦ fst_le_of_lex_le (hsort'.1 q hq))
      by_cases h0 : acc = 0
      · simp only [h0, ↓reduceIte]; exact htail
      · simp only [h0, ↓reduceIte, List.map_cons, List.pairwise_cons]
        refine ⟨?_, htail⟩
        intro k' hk'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk'
        have hr_ge : (ofLex p).1 ≤ r.1 :=
          combineAdjAux_keys_gt (ofLex p).1 (ofLex p).2 rest
            (fun q hq ↦ fst_le_of_lex_le (hsort'.1 q hq)) r hr
        have hkp : k ≤ (ofLex p).1 := hle p List.mem_cons_self
        omega

/-- Sort an arbitrary list of `(index, value)` records by key using
`Cslib.Algorithms.Lean.TimeM.mergeSort` and sum duplicate keys, dropping zero entries. -/
def coalesceSortedM (xs : List (ℕ × ℕ)) : TimeM ℕ SparseVec := do
  TimeM.tick xs.length
  let lexList : List (ℕ ×ₗ ℕ) := xs.map toLex
  let sorted ← TimeM.mergeSort lexList
  combineAdjM sorted

/-- `coalesceSortedM` preserves `sparseEval` at every coordinate. -/
theorem coalesceSortedM_sparseEval (xs : List (ℕ × ℕ)) (q : ℕ) :
    sparseEval (coalesceSortedM xs).ret q = sparseEval xs q := by
  unfold coalesceSortedM
  simp only [TimeM.ret_bind]
  rw [combineAdjM_sparseEval]
  have hperm : (TimeM.mergeSort (xs.map toLex)).ret.Perm (xs.map toLex) :=
    TimeM.mergeSort_perm (xs.map toLex)
  have hperm' : ((TimeM.mergeSort (xs.map toLex)).ret.map ofLex).Perm xs := by
    have hmap := hperm.map ofLex
    rw [List.map_map] at hmap
    have hid : (ofLex ∘ toLex : ℕ × ℕ → ℕ × ℕ) = id := by funext x; rfl
    simpa [hid] using hmap
  exact sparseEval_perm hperm' q

/-- Every output entry of `coalesceSortedM` has strictly positive value. -/
theorem coalesceSortedM_pos (xs : List (ℕ × ℕ)) :
    ∀ p ∈ (coalesceSortedM xs).ret, 0 < p.2 := by
  unfold coalesceSortedM
  simp only [TimeM.ret_bind]
  cases h : (TimeM.mergeSort (xs.map toLex)).ret with
  | nil => simp [combineAdjM]
  | cons q rest =>
    simpa [combineAdjM] using combineAdjAux_pos (ofLex q).1 (ofLex q).2 rest

/-- Every output key of `coalesceSortedM` appears among the input keys. -/
theorem coalesceSortedM_key_mem (xs : List (ℕ × ℕ)) :
    ∀ p ∈ (coalesceSortedM xs).ret, ∃ q ∈ xs, q.1 = p.1 := by
  unfold coalesceSortedM
  simp only [TimeM.ret_bind]
  have hperm := TimeM.mergeSort_perm (xs.map toLex)
  cases h : (TimeM.mergeSort (xs.map toLex)).ret with
  | nil => simp [combineAdjM]
  | cons hd tl =>
    intro p hp
    have hmem_sort : ∃ r ∈ hd :: tl, (ofLex r).1 = p.1 := by
      rcases combineAdjAux_keys_mem (ofLex hd).1 (ofLex hd).2 tl p
          (by simpa [combineAdjM] using hp) with h1 | ⟨r, hr, hreq⟩
      · exact ⟨hd, List.mem_cons_self, h1.symm⟩
      · exact ⟨r, List.mem_cons_of_mem _ hr, hreq⟩
    obtain ⟨r, hr, hreq⟩ := hmem_sort
    rw [← h] at hr
    have hr' : r ∈ xs.map toLex := hperm.subset hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
    exact ⟨q, hq, hreq⟩

/-- Output keys of `coalesceSortedM` are strictly increasing. -/
theorem coalesceSortedM_pairwise_lt (xs : List (ℕ × ℕ)) :
    ((coalesceSortedM xs).ret.map Prod.fst).Pairwise (· < ·) := by
  unfold coalesceSortedM
  simp only [TimeM.ret_bind]
  have hsort : List.Pairwise (· ≤ ·) (TimeM.mergeSort (xs.map toLex)).ret :=
    TimeM.mergeSort_sorted (xs.map toLex)
  cases h : (TimeM.mergeSort (xs.map toLex)).ret with
  | nil => simp [combineAdjM]
  | cons hd tl =>
    rw [h] at hsort
    have hsort' := List.pairwise_cons.mp hsort
    exact combineAdjAux_pairwise_lt (ofLex hd).1 (ofLex hd).2 tl hsort'.2
      (fun q hq ↦ fst_le_of_lex_le (hsort'.1 q hq))

/-- Output keys of `coalesceSortedM` are strictly increasing, hence `Nodup`. -/
theorem coalesceSortedM_nodup (xs : List (ℕ × ℕ)) :
    ((coalesceSortedM xs).ret.map Prod.fst).Nodup :=
  (coalesceSortedM_pairwise_lt xs).imp fun {_ _} hab ↦ ne_of_lt hab

/-- If all records in `xs` have keys `< n` and aggregate to `V`, then `coalesceSortedM xs`
produces a valid sparse representation of `V`. -/
theorem coalesceSortedM_represents {n : ℕ} {xs : List (ℕ × ℕ)} {V : Fin n → ℕ}
    (hkeys : ∀ p ∈ xs, p.1 < n) (heval : ∀ i : Fin n, sparseEval xs i.val = V i) :
    Represents (coalesceSortedM xs).ret V := by
  refine ⟨⟨fun p hp ↦ ?_, coalesceSortedM_nodup xs⟩, fun i ↦ ?_⟩
  · obtain ⟨q, hq, hqk⟩ := coalesceSortedM_key_mem xs p hp
    exact ⟨hqk ▸ hkeys q hq, coalesceSortedM_pos xs p hp⟩
  · rw [coalesceSortedM_sparseEval, heval]

/-- Operation count of `coalesceSortedM`: at most `k * ⌈log₂ k⌉ + 2 * k + 1` where `k = xs.length`.
-/
theorem coalesceSortedM_time_le (xs : List (ℕ × ℕ)) :
    (coalesceSortedM xs).time ≤ xs.length * Nat.clog 2 xs.length + 2 * xs.length + 1 := by
  unfold coalesceSortedM
  simp only [TimeM.time_bind, TimeM.time_tick]
  have hms : (TimeM.mergeSort (xs.map toLex)).time ≤
      (xs.map toLex).length * Nat.clog 2 (xs.map toLex).length :=
    TimeM.mergeSort_time (xs.map toLex)
  have hlen : (TimeM.mergeSort (xs.map toLex)).ret.length = xs.length := by
    rw [TimeM.mergeSort_same_length, List.length_map]
  have hcomb : (combineAdjM (TimeM.mergeSort (xs.map toLex)).ret).time ≤ xs.length + 1 := by
    simpa [hlen] using combineAdjM_time (TimeM.mergeSort (xs.map toLex)).ret
  simp only [List.length_map] at hms
  omega

private theorem combineAdjAux_length_le (k acc : ℕ) (xs : List (ℕ ×ₗ ℕ)) :
    (combineAdjAux k acc xs).ret.length ≤ xs.length + 1 := by
  induction xs generalizing k acc with
  | nil =>
    unfold combineAdjAux
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    by_cases h0 : acc = 0 <;> simp [h0]
  | cons p rest ih =>
    unfold combineAdjAux
    simp only [TimeM.ret_bind]
    by_cases hp : (ofLex p).1 = k
    · simp only [hp, ↓reduceIte]
      have := ih k (acc + (ofLex p).2)
      simp only [List.length_cons]; omega
    · simp only [hp, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have := ih (ofLex p).1 (ofLex p).2
      by_cases h0 : acc = 0
      · simp only [h0, ↓reduceIte, List.length_cons]; omega
      · simp only [h0, ↓reduceIte, List.length_cons]; omega

/-- `coalesceSortedM` never increases the number of records. -/
theorem coalesceSortedM_length_le (xs : List (ℕ × ℕ)) :
    (coalesceSortedM xs).ret.length ≤ xs.length := by
  unfold coalesceSortedM
  simp only [TimeM.ret_bind]
  have hlen : (TimeM.mergeSort (xs.map toLex)).ret.length = xs.length := by
    rw [TimeM.mergeSort_same_length, List.length_map]
  cases h : (TimeM.mergeSort (xs.map toLex)).ret with
  | nil => simp [combineAdjM]
  | cons hd tl =>
    rw [h, List.length_cons] at hlen
    have := combineAdjAux_length_le (ofLex hd).1 (ofLex hd).2 tl
    simp only [combineAdjM]; omega

end Papers.arxiv_2608_16123
