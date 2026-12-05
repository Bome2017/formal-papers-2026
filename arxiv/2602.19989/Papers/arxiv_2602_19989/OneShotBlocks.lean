module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2602_19989.Errata

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Block Indexing, Quarter Partitions, and Concatenated Block Sequences

Provides the deterministic indexing, quarter-slice, and block-concatenation infrastructure for the
one-shot splitting and ordering construction (`arXiv:2602.19989v1`, Section 2.3):

1. **Interleaved block and quarter indexing (`blockOfIdx`, `quarterOfIdx`, `idxOfBlockQuarter`,
   `blockQuarterEquiv`, `partsOfBlock`)**: explicit bijection `Fin (4 * s) ≃ Fin s × Fin 4`
   matching the deterministic ordering `(D_0^{(0)}, D_0^{(1)}, ..., D_{s-1}^{(0)}, D_{s-1}^{(1)},
   D_0^{(2)}, ...)`.
2. **Quarter slices and balanced 4-partitions (`quarterFin`, `permBlockSet`, `splitBlockSet`)**:
   extraction of size-`q` quarter subsets of `D_ℓ` from permutations and balanced `4`-partitions.
3. **Concatenated block sequence (`revConcatBlocks`, `revConcatBlocks_isOrdering`)**:
   concatenation `rev p, t_0, ..., t_{M-1}, n` of reversed `p`, `M` length-`q` blocks `t`, and `n`,
   preserving `Finset.IsOrdering` and block sums.

## Main declarations

* `Papers.arxiv_2602_19989.blockOfIdx`, `Papers.arxiv_2602_19989.quarterOfIdx`,
  `Papers.arxiv_2602_19989.idxOfBlockQuarter`, `Papers.arxiv_2602_19989.blockQuarterEquiv`,
  `Papers.arxiv_2602_19989.partsOfBlock`: interleaved `4 * s` block-quarter bijection.
* `Papers.arxiv_2602_19989.quarterFin`, `Papers.arxiv_2602_19989.permBlockSet`,
  `Papers.arxiv_2602_19989.splitBlockSet`: quarter subsets and cardinality/sum API.
* `Papers.arxiv_2602_19989.revConcatBlocks`: concatenation `rev p, t_0, ..., t_{M-1}, n`.

## Source correspondence

* Section 2.3 of `new.tex`
  (`arXiv:2602.19989v1`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

/-! ### 1. Interleaved Block and Quarter Indexing -/

/-- The underlying dissociated block `ℓ : Fin s` containing interleaved quarter block
`idx : Fin (4 * s)`. -/
@[expose] def blockOfIdx {s : ℕ} (idx : Fin (4 * s)) : Fin s :=
  if h : idx.1 < 2 * s then ⟨idx.1 / 2, by omega⟩
  else ⟨(idx.1 - 2 * s) / 2, by have := idx.2; omega⟩

/-- The quarter index `k : Fin 4` of interleaved quarter block `idx : Fin (4 * s)`. -/
@[expose] def quarterOfIdx {s : ℕ} (idx : Fin (4 * s)) : Fin 4 :=
  if h : idx.1 < 2 * s then ⟨idx.1 % 2, by omega⟩
  else ⟨2 + (idx.1 - 2 * s) % 2, by omega⟩

/-- The interleaved quarter block index `idx : Fin (4 * s)` corresponding to `(ℓ, k)`. -/
@[expose] def idxOfBlockQuarter {s : ℕ} (ℓ : Fin s) (k : Fin 4) : Fin (4 * s) :=
  if h : k.1 < 2 then ⟨2 * ℓ.1 + k.1, by have := ℓ.2; omega⟩
  else ⟨2 * s + 2 * ℓ.1 + (k.1 - 2), by have := ℓ.2; have := k.2; omega⟩

@[simp]
theorem blockOfIdx_idxOfBlockQuarter {s : ℕ} (ℓ : Fin s) (k : Fin 4) :
    blockOfIdx (idxOfBlockQuarter ℓ k) = ℓ := by
  dsimp only [blockOfIdx, idxOfBlockQuarter]
  have hℓ := ℓ.2
  have hk := k.2
  split_ifs with h1 h2 h3
  · exact Fin.ext (by dsimp only; omega)
  · dsimp only at h2; omega
  · dsimp only at h3; omega
  · exact Fin.ext (by dsimp only; omega)

@[simp]
theorem quarterOfIdx_idxOfBlockQuarter {s : ℕ} (ℓ : Fin s) (k : Fin 4) :
    quarterOfIdx (idxOfBlockQuarter ℓ k) = k := by
  dsimp only [quarterOfIdx, idxOfBlockQuarter]
  have hℓ := ℓ.2
  have hk := k.2
  split_ifs with h1 h2 h3
  · exact Fin.ext (by dsimp only; omega)
  · dsimp only at h2; omega
  · dsimp only at h3; omega
  · exact Fin.ext (by dsimp only; omega)

@[simp]
theorem idxOfBlockQuarter_block_quarter {s : ℕ} (idx : Fin (4 * s)) :
    idxOfBlockQuarter (blockOfIdx idx) (quarterOfIdx idx) = idx := by
  dsimp only [idxOfBlockQuarter, blockOfIdx, quarterOfIdx]
  have hidx := idx.2
  split_ifs with h1 h2 h3
  · exact Fin.ext (by dsimp only; omega)
  · dsimp only at h2; omega
  · dsimp only at h3; omega
  · exact Fin.ext (by dsimp only; omega)

/-- Equivalence between `Fin (4 * s)` and `Fin s × Fin 4` given by `(blockOfIdx, quarterOfIdx)`. -/
def blockQuarterEquiv (s : ℕ) : Fin (4 * s) ≃ Fin s × Fin 4 where
  toFun idx := (blockOfIdx idx, quarterOfIdx idx)
  invFun p := idxOfBlockQuarter p.1 p.2
  left_inv := idxOfBlockQuarter_block_quarter
  right_inv p := Prod.ext (blockOfIdx_idxOfBlockQuarter p.1 p.2)
    (quarterOfIdx_idxOfBlockQuarter p.1 p.2)

/-- The `4`-element finset of interleaved quarter indices belonging to `D_ℓ`. -/
def partsOfBlock {s : ℕ} (ℓ : Fin s) : Finset (Fin (4 * s)) :=
  Finset.univ.filter (fun idx : Fin (4 * s) ↦ blockOfIdx idx = ℓ)

@[simp, grind =]
theorem mem_partsOfBlock_iff {s : ℕ} (ℓ : Fin s) (idx : Fin (4 * s)) :
    idx ∈ partsOfBlock ℓ ↔ blockOfIdx idx = ℓ := by
  simp [partsOfBlock]

theorem card_partsOfBlock {s : ℕ} (ℓ : Fin s) : #(partsOfBlock ℓ) = 4 := by
  conv_rhs => rw [← Fintype.card_fin 4]
  refine Finset.card_bij (fun idx _ ↦ quarterOfIdx idx) (fun _ _ ↦ Finset.mem_univ _)
    (fun idx₁ h₁ idx₂ h₂ hq ↦ ?_) (fun k _ ↦ ⟨idxOfBlockQuarter ℓ k, ?_, ?_⟩)
  · have hb : blockOfIdx idx₁ = blockOfIdx idx₂ :=
      (mem_partsOfBlock_iff ℓ idx₁).mp h₁ |>.trans ((mem_partsOfBlock_iff ℓ idx₂).mp h₂).symm
    exact (blockQuarterEquiv s).injective (Prod.ext hb hq)
  · rw [mem_partsOfBlock_iff, blockOfIdx_idxOfBlockQuarter]
  · exact quarterOfIdx_idxOfBlockQuarter ℓ k

theorem partsOfBlock_disjoint {s : ℕ} :
    Pairwise (fun ℓ₁ ℓ₂ : Fin s ↦ Disjoint (partsOfBlock ℓ₁) (partsOfBlock ℓ₂)) := by
  intro ℓ₁ ℓ₂ hne
  rw [Finset.disjoint_left]
  intro idx h₁ h₂
  rw [mem_partsOfBlock_iff] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

theorem blockOfIdx_even_succ_eq {s : ℕ} (idx : ℕ) (hidx : idx + 1 < 4 * s) (heven : idx % 2 = 0) :
    blockOfIdx (⟨idx + 1, hidx⟩ : Fin (4 * s)) =
      blockOfIdx (⟨idx, Nat.lt_of_succ_lt hidx⟩ : Fin (4 * s)) := by
  dsimp only [blockOfIdx]
  split_ifs with h1 h2 h3
  · exact Fin.ext (by dsimp only; omega)
  · omega
  · omega
  · exact Fin.ext (by dsimp only; omega)

theorem quarterOfIdx_even_succ_ne {s : ℕ} (idx : ℕ) (hidx : idx + 1 < 4 * s) (heven : idx % 2 = 0) :
    quarterOfIdx (⟨idx + 1, hidx⟩ : Fin (4 * s)) ≠
      quarterOfIdx (⟨idx, Nat.lt_of_succ_lt hidx⟩ : Fin (4 * s)) := by
  dsimp only [quarterOfIdx]
  intro hEq
  split_ifs at hEq with h1 h2 h3
  · have hv := congrArg Fin.val hEq; dsimp only at hv; omega
  · omega
  · omega
  · have hv := congrArg Fin.val hEq; dsimp only at hv; omega

theorem blockOfIdx_odd_succ_ne {s : ℕ} (hs : 2 ≤ s) (r : Fin (2 * s - 1)) :
    blockOfIdx (⟨2 * r.1 + 1, by have := r.2; omega⟩ : Fin (4 * s)) ≠
      blockOfIdx (⟨2 * r.1 + 2, by have := r.2; omega⟩ : Fin (4 * s)) := by
  dsimp only [blockOfIdx]
  intro hEq
  have h2r : 2 * r.1 + 2 ≤ 4 * s - 1 := by have := r.2; omega
  split_ifs at hEq with h1 h2 h3
  · have hv := congrArg Fin.val hEq; dsimp only at hv; omega
  · have hv := congrArg Fin.val hEq; dsimp only at hv; omega
  · omega
  · have hv := congrArg Fin.val hEq; dsimp only at hv; omega

theorem blockOfIdx_zero {s : ℕ} (hs : 0 < s) :
    blockOfIdx (⟨0, by omega⟩ : Fin (4 * s)) = ⟨0, hs⟩ := by
  dsimp only [blockOfIdx]
  rw [dite_eq_left (by omega)]

theorem blockOfIdx_last {s : ℕ} (hs : 0 < s) :
    blockOfIdx (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) = ⟨s - 1, by omega⟩ := by
  dsimp only [blockOfIdx]
  split_ifs with h1
  · omega
  · exact Fin.ext (by dsimp only; omega)

theorem idxOfBlockQuarter_zero_zero {s : ℕ} (hs : 0 < s) :
    idxOfBlockQuarter (⟨0, hs⟩ : Fin s) 0 = ⟨0, by omega⟩ := by
  dsimp only [idxOfBlockQuarter]
  split_ifs with h1
  · exact Fin.ext (by dsimp only; omega)
  · omega

theorem idxOfBlockQuarter_last_three {s : ℕ} (hs : 0 < s) :
    idxOfBlockQuarter (⟨s - 1, by omega⟩ : Fin s) 3 = ⟨4 * s - 1, by omega⟩ := by
  dsimp only [idxOfBlockQuarter]
  split_ifs with h1
  · omega
  · exact Fin.ext (by dsimp only; omega)

/-! ### 2. Quarter Slices and Balanced 4-Partition Helpers -/

/-- The `k`-th quarter `[k * q, (k + 1) * q)` inside `Fin (4 * q)`. -/
def quarterFin (q : ℕ) (k : Fin 4) : Finset (Fin (4 * q)) :=
  Finset.univ.filter (fun j : Fin (4 * q) ↦ k.1 * q ≤ j.1 ∧ j.1 < (k.1 + 1) * q)

theorem mem_quarterFin_iff {q : ℕ} (k : Fin 4) (j : Fin (4 * q)) :
    j ∈ quarterFin q k ↔ k.1 * q ≤ j.1 ∧ j.1 < (k.1 + 1) * q := by
  simp [quarterFin]

theorem card_quarterFin (q : ℕ) (k : Fin 4) : #(quarterFin q k) = q := by
  conv_rhs => rw [← Fintype.card_fin q]
  refine Finset.card_bij (fun j hj ↦ ⟨j.1 - k.1 * q, by
      have h := (mem_quarterFin_iff k j).mp hj
      have hlt : j.1 < k.1 * q + q := by simpa [Nat.succ_mul] using h.2
      omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ h₁ j₂ h₂ hEq ↦ by
      have hm₁ := (mem_quarterFin_iff k j₁).mp h₁
      have hm₂ := (mem_quarterFin_iff k j₂).mp h₂
      have hv := congrArg (Fin.val : Fin q → ℕ) hEq
      dsimp only at hv
      exact Fin.ext (by omega))
    (fun r _ ↦ ⟨⟨k.1 * q + r.1, by
      have hk : k.1 + 1 ≤ 4 := k.2
      have hmul : (k.1 + 1) * q ≤ 4 * q := Nat.mul_le_mul_right q hk
      rw [Nat.succ_mul] at hmul
      omega⟩,
      (mem_quarterFin_iff k _).mpr ⟨Nat.le_add_right _ _, by
        dsimp only; rw [Nat.succ_mul]; omega⟩,
      Fin.ext (by dsimp only; omega)⟩)

theorem quarterFin_disjoint (q : ℕ) :
    Pairwise (fun k₁ k₂ : Fin 4 ↦ Disjoint (quarterFin q k₁) (quarterFin q k₂)) := by
  intro k₁ k₂ hne
  rw [Finset.disjoint_left]
  intro j h₁ h₂
  rw [mem_quarterFin_iff] at h₁ h₂
  have hv : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have hmul : (k₁.1 + 1) * q ≤ k₂.1 * q := Nat.mul_le_mul_right q (by omega)
    omega
  · have hmul : (k₂.1 + 1) * q ≤ k₁.1 * q := Nat.mul_le_mul_right q (by omega)
    omega

/-- The `k`-th quarter subset of `D` induced by permutation `π : Equiv.Perm (Fin m)`. -/
noncomputable def permBlockSet {G : Type*} [DecidableEq G] {m q : ℕ} (hq : m = 4 * q)
    {D : Finset G} (e : Fin m ≃ D) (π : Equiv.Perm (Fin m)) (k : Fin 4) : Finset G :=
  (quarterFin q k).image (fun j : Fin (4 * q) ↦ (e (π ⟨j.1, by omega⟩)).1)

@[simp, grind =]
theorem mem_permBlockSet_iff {G : Type*} [DecidableEq G] {m q : ℕ} (hq : m = 4 * q)
    {D : Finset G} (e : Fin m ≃ D) (π : Equiv.Perm (Fin m)) (k : Fin 4) (x : G) :
    x ∈ permBlockSet hq e π k ↔
      ∃ j ∈ quarterFin q k, (e (π ⟨j.1, by omega⟩)).1 = x := by
  simp [permBlockSet]

theorem permBlockSet_subset {G : Type*} [DecidableEq G] {m q : ℕ} (hq : m = 4 * q)
    {D : Finset G} (e : Fin m ≃ D) (π : Equiv.Perm (Fin m)) (k : Fin 4) :
    permBlockSet hq e π k ⊆ D := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
  exact (e _).2

theorem card_permBlockSet {G : Type*} [DecidableEq G] {m q : ℕ} (hq : m = 4 * q)
    {D : Finset G} (e : Fin m ≃ D) (π : Equiv.Perm (Fin m)) (k : Fin 4) :
    #(permBlockSet hq e π k) = q := by
  rw [permBlockSet]
  rw [Finset.card_image_of_injective (quarterFin q k)
    (fun (j₁ j₂ : Fin (4 * q)) hEq ↦ by
      have h1 := π.injective (e.injective (Subtype.ext hEq))
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h1))]
  exact card_quarterFin q k

theorem permBlockSet_disjoint {G : Type*} [DecidableEq G] {m q : ℕ} (hq : m = 4 * q)
    {D : Finset G} (e : Fin m ≃ D) (π : Equiv.Perm (Fin m)) :
    Pairwise (fun k₁ k₂ : Fin 4 ↦ Disjoint (permBlockSet hq e π k₁) (permBlockSet hq e π k₂)) := by
  intro k₁ k₂ hne
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨j₁, hj₁, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨j₂, hj₂, hEq⟩
  have h1 := π.injective (e.injective (Subtype.ext hEq))
  have hj_eq : j₁ = j₂ := Fin.ext (congrArg (Fin.val : Fin m → ℕ) h1).symm
  exact Finset.disjoint_left.mp (quarterFin_disjoint q hne) hj₁ (hj_eq ▸ hj₂)

theorem sum_permBlockSet_eq {G : Type*} [AddCommMonoid G] [DecidableEq G] {m q : ℕ} (hq : m = 4 * q)
    {D : Finset G} (e : Fin m ≃ D) (π : Equiv.Perm (Fin m)) (k : Fin 4) :
    ∑ x ∈ permBlockSet hq e π k, x =
      ∑ j ∈ quarterFin q k, (e (π ⟨j.1, by omega⟩)).1 := by
  rw [permBlockSet]
  exact Finset.sum_image fun (j₁ : Fin (4 * q)) _ (j₂ : Fin (4 * q)) _ hEq ↦
    Fin.ext (congrArg (Fin.val : Fin m → ℕ) (π.injective (e.injective (Subtype.ext hEq))))

theorem sum_permBlockSet_univ {G : Type*} [AddCommMonoid G] [DecidableEq G] {m q : ℕ}
    (hq : m = 4 * q) {D : Finset G} (e : Fin m ≃ D) (π : Equiv.Perm (Fin m)) :
    ∑ k : Fin 4, ∑ x ∈ permBlockSet hq e π k, x = ∑ d ∈ D, d := by
  simp_rw [sum_permBlockSet_eq hq e π]
  rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ quarterFin_disjoint q hne)]
  have hunion : Finset.univ.biUnion (quarterFin q) = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_quarterFin_iff]
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · exact absurd j.2 (by omega)
    · refine ⟨⟨j.1 / q, Nat.div_lt_of_lt_mul (mul_comm 4 q ▸ j.2)⟩,
        Nat.div_mul_le_self j.1 q, ?_⟩
      dsimp only
      have hlt : j.1 < (j.1 / q) * q + q := Nat.lt_div_mul_add hq_pos
      simpa [Nat.succ_mul] using hlt
  rw [hunion]
  let φ : Fin (4 * q) → G := fun j ↦ (e (π ⟨j.1, by omega⟩)).1
  have hφ_inj : Function.Injective φ := fun j₁ j₂ hEq ↦
    Fin.ext (congrArg (Fin.val : Fin m → ℕ) (π.injective (e.injective (Subtype.ext hEq))))
  have hcast : Finset.univ.image φ = D := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact (e _).2
    · rw [Finset.card_image_of_injective Finset.univ hφ_inj, Finset.card_univ,
        Fintype.card_fin, ← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
      omega
  have hsum_img : ∑ x ∈ Finset.univ.image φ, x = ∑ j : Fin (4 * q), φ j :=
    Finset.sum_image fun j₁ _ j₂ _ hEq ↦ hφ_inj hEq
  conv_rhs => rw [← hcast]
  exact hsum_img.symm

/-- The `k`-th part of `D` induced by a partition `f : D → Fin 4`. -/
def splitBlockSet {G : Type*} [DecidableEq G] (D : Finset G) (f : D → Fin 4) (k : Fin 4) :
    Finset G :=
  (D.attach.filter (fun d ↦ f d = k)).image Subtype.val

@[simp, grind =]
theorem mem_splitBlockSet_iff {G : Type*} [DecidableEq G] (D : Finset G) (f : D → Fin 4)
    (k : Fin 4) (x : G) :
    x ∈ splitBlockSet D f k ↔ ∃ hx : x ∈ D, f ⟨x, hx⟩ = k := by
  simp only [splitBlockSet, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨y, hy, hfy, rfl⟩
    exact ⟨hy, hfy⟩
  · rintro ⟨hx, hfx⟩
    exact ⟨x, hx, hfx, rfl⟩

theorem splitBlockSet_subset {G : Type*} [DecidableEq G] (D : Finset G) (f : D → Fin 4)
    (k : Fin 4) : splitBlockSet D f k ⊆ D := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨d, _, rfl⟩
  exact d.2

theorem card_splitBlockSet {G : Type*} [DecidableEq G] {D : Finset G} {q : ℕ} (hDq : #D = 4 * q)
    {f : D → Fin 4} (hf : f ∈ D.balancedQuadPartitions) (k : Fin 4) :
    #(splitBlockSet D f k) = q := by
  have hbal := (Finset.mem_balancedQuadPartitions_iff D f).mp hf k
  rw [splitBlockSet, Finset.card_image_of_injective _ Subtype.coe_injective]
  have hcard : #(D.attach.filter (fun d ↦ f d = k)) =
      #(Finset.univ.filter (fun d : D ↦ f d = k)) :=
    Finset.card_bij (fun d _ ↦ d) (fun d hd ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩)
      (fun _ _ _ _ h ↦ h)
      (fun d hd ↦ ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        (Finset.mem_filter.mp hd).2⟩, rfl⟩)
  rw [hcard]
  omega

theorem splitBlockSet_disjoint {G : Type*} [DecidableEq G] (D : Finset G) (f : D → Fin 4) :
    Pairwise (fun k₁ k₂ : Fin 4 ↦ Disjoint (splitBlockSet D f k₁) (splitBlockSet D f k₂)) := by
  intro k₁ k₂ hne
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨d₁, hd₁, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨d₂, hd₂, hEq⟩
  have hd : d₁ = d₂ := Subtype.ext hEq.symm
  rw [hd] at hd₁
  exact hne ((Finset.mem_filter.mp hd₁).2.symm.trans (Finset.mem_filter.mp hd₂).2)

theorem sum_splitBlockSet_eq {G : Type*} [AddCommMonoid G] [DecidableEq G] (D : Finset G)
    (f : D → Fin 4) (k : Fin 4) :
    ∑ x ∈ splitBlockSet D f k, x = ∑ d ∈ D.attach.filter (fun d ↦ f d = k), d.1 := by
  rw [splitBlockSet, Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]

theorem sum_splitBlockSet_univ {G : Type*} [AddCommMonoid G] [DecidableEq G] (D : Finset G)
    (f : D → Fin 4) :
    ∑ k : Fin 4, ∑ x ∈ splitBlockSet D f k, x = ∑ d ∈ D, d := by
  simp_rw [sum_splitBlockSet_eq]
  rw [Finset.sum_fiberwise_of_maps_to (fun d _ ↦ Finset.mem_univ (f d)) (fun d : D ↦ d.1)]
  exact D.sum_attach (fun d ↦ d)

/-! ### 3. Concatenation of Reversed `p`, `M` Equal-Size Blocks `t`, and `n` -/

private lemma pos_of_lt_mul_right {x M q : ℕ} (hx : x < M * q) : 0 < q :=
  Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hx; omega

private lemma div_lt_of_lt_mul_comm {off M q : ℕ} (h : off < M * q) : off / q < M :=
  Nat.div_lt_of_lt_mul (mul_comm M q ▸ h)

private lemma div_mul_add_mod {a q : ℕ} : (a / q) * q + a % q = a := by
  rw [mul_comm (a / q) q, Nat.div_add_mod]

/-- Concatenation `rev p, t_0, ..., t_{M-1}, n` of reversed `p : Fin m_p → G`, `M` blocks
`t : Fin M → Fin q → G` of length `q`, and `n : Fin m_n → G`. -/
def revConcatBlocks {G : Type*} {m_p M q m_n : ℕ}
    (p : Fin m_p → G) (t : Fin M → Fin q → G) (n : Fin m_n → G) :
    Fin (m_p + M * q + m_n) → G :=
  fun i ↦
    if h1 : i.1 < m_p then p ⟨m_p - 1 - i.1, by omega⟩
    else if h2 : i.1 < m_p + M * q then
      t ⟨(i.1 - m_p) / q, div_lt_of_lt_mul_comm (show i.1 - m_p < M * q by omega)⟩
        ⟨(i.1 - m_p) % q, Nat.mod_lt _ (pos_of_lt_mul_right (show i.1 - m_p < M * q by omega))⟩
    else n ⟨i.1 - (m_p + M * q), by omega⟩

theorem revConcatBlocks_lt_mp {G : Type*} {m_p M q m_n : ℕ}
    (p : Fin m_p → G) (t : Fin M → Fin q → G) (n : Fin m_n → G)
    (i : Fin (m_p + M * q + m_n)) (hi : i.1 < m_p) :
    revConcatBlocks p t n i = p ⟨m_p - 1 - i.1, by omega⟩ := by
  dsimp only [revConcatBlocks]
  exact dite_eq_left hi

theorem revConcatBlocks_mid {G : Type*} {m_p M q m_n : ℕ}
    (p : Fin m_p → G) (t : Fin M → Fin q → G) (n : Fin m_n → G)
    (idx : Fin M) (r : Fin q) :
    revConcatBlocks p t n ⟨m_p + idx.1 * q + r.1, by
        have := idx.2; have := r.2; nlinarith⟩ = t idx r := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le r.1) r.2
  have h1 : ¬ (m_p + idx.1 * q + r.1 < m_p) := by omega
  have h2 : m_p + idx.1 * q + r.1 < m_p + M * q := by
    have := idx.2; have := r.2; nlinarith
  dsimp only [revConcatBlocks]
  rw [dite_eq_right h1, dite_eq_left h2]
  have hoff : m_p + idx.1 * q + r.1 - m_p = q * idx.1 + r.1 := by ring_nf; omega
  have hdiv : (m_p + idx.1 * q + r.1 - m_p) / q = idx.1 := by
    rw [hoff, Nat.mul_add_div hq, Nat.div_eq_of_lt r.2, add_zero]
  have hmod : (m_p + idx.1 * q + r.1 - m_p) % q = r.1 := by
    rw [hoff, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  congr 1 <;> exact Fin.ext (by assumption)

theorem revConcatBlocks_ge_mid {G : Type*} {m_p M q m_n : ℕ}
    (p : Fin m_p → G) (t : Fin M → Fin q → G) (n : Fin m_n → G)
    (i : Fin (m_p + M * q + m_n)) (hi : m_p + M * q ≤ i.1) :
    revConcatBlocks p t n i = n ⟨i.1 - (m_p + M * q), by omega⟩ := by
  dsimp only [revConcatBlocks]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Sum of `revConcatBlocks p t n` over the `idx`-th block `[m_p + idx * q, m_p + (idx + 1) * q)`
equals `∑ r : Fin q, t idx r`. -/
theorem sum_revConcatBlocks_block {G : Type*} [AddCommMonoid G] {m_p M q m_n : ℕ}
    (p : Fin m_p → G) (t : Fin M → Fin q → G) (n : Fin m_n → G) (idx : Fin M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (m_p + M * q + m_n) ↦
        m_p + idx.1 * q ≤ i.1 ∧ i.1 < m_p + (idx.1 + 1) * q),
      revConcatBlocks p t n i = ∑ r : Fin q, t idx r := by
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - (m_p + idx.1 * q), by
      have h := (Finset.mem_filter.mp hi).2
      rw [Nat.succ_mul] at h
      omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ h₁ i₂ h₂ hEq ↦ by
      have hm₁ := (Finset.mem_filter.mp h₁).2
      have hm₂ := (Finset.mem_filter.mp h₂).2
      have hv := congrArg (Fin.val : Fin q → ℕ) hEq
      dsimp only at hv
      exact Fin.ext (by omega))
    (fun r _ ↦ ⟨⟨m_p + idx.1 * q + r.1, by have := idx.2; have := r.2; nlinarith⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
        have := r.2; nlinarith⟩,
      Fin.ext (by dsimp only; omega)⟩)
    (fun i hi ↦ by
      have hm := (Finset.mem_filter.mp hi).2
      have hsucc := hm.2
      rw [Nat.succ_mul] at hsucc
      have hi_eq : i = ⟨m_p + idx.1 * q + (i.1 - (m_p + idx.1 * q)), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      conv_lhs => rw [hi_eq]
      exact revConcatBlocks_mid p t n idx ⟨i.1 - (m_p + idx.1 * q), by omega⟩)

/-- If `p` orders `P`, `n` orders `N`, `t idx` orders `T idx`, and `{P, N} ∪ {T idx}` are pairwise
disjoint with union `A`, then `revConcatBlocks p t n` (cast to `Fin #A`) orders `A`. -/
theorem revConcatBlocks_isOrdering {G : Type*} [DecidableEq G] {M q : ℕ}
    {P N A : Finset G} {T : Fin M → Finset G}
    {p : Fin #P → G} (hp : P.IsOrdering p)
    {t : Fin M → Fin q → G}
    (ht_ord : ∀ idx : Fin M, Function.Injective (t idx) ∧ ∀ r : Fin q, t idx r ∈ T idx)
    {n : Fin #N → G} (hn : N.IsOrdering n)
    (hPN : Disjoint P N)
    (hPT : ∀ idx : Fin M, Disjoint P (T idx))
    (hNT : ∀ idx : Fin M, Disjoint N (T idx))
    (hTT : Pairwise (fun i j : Fin M ↦ Disjoint (T i) (T j)))
    (hunion : P ∪ N ∪ Finset.univ.biUnion T = A)
    (hcard : #P + M * q + #N = #A) :
    A.IsOrdering (revConcatBlocks p t n ∘ Fin.cast hcard.symm) := by
  refine ⟨fun i₁ i₂ hEq ↦ Fin.cast_injective hcard.symm ?_, fun i ↦ ?_⟩
  · set j₁ := Fin.cast hcard.symm i₁
    set j₂ := Fin.cast hcard.symm i₂
    change revConcatBlocks p t n j₁ = revConcatBlocks p t n j₂ at hEq
    by_cases h1p : j₁.1 < #P <;> by_cases h2p : j₂.1 < #P
    · rw [revConcatBlocks_lt_mp _ _ _ _ h1p, revConcatBlocks_lt_mp _ _ _ _ h2p] at hEq
      have hinj := congrArg (Fin.val : Fin #P → ℕ) (hp.1 hEq)
      exact Fin.ext (by dsimp only at hinj; omega)
    · rw [revConcatBlocks_lt_mp _ _ _ _ h1p] at hEq
      have hm1 : p ⟨#P - 1 - j₁.1, by omega⟩ ∈ P := hp.2 _
      by_cases h2m : j₂.1 < #P + M * q
      · have hq : 0 < q := pos_of_lt_mul_right (by omega : j₂.1 - #P < M * q)
        have hdm2 : ((j₂.1 - #P) / q) * q + (j₂.1 - #P) % q = j₂.1 - #P := div_mul_add_mod
        have hj₂_eq : j₂ = ⟨#P + ((j₂.1 - #P) / q) * q + (j₂.1 - #P) % q, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        let idx₂ : Fin M := ⟨(j₂.1 - #P) / q, div_lt_of_lt_mul_comm (by omega)⟩
        let r₂ : Fin q := ⟨(j₂.1 - #P) % q, Nat.mod_lt _ hq⟩
        rw [hj₂_eq, revConcatBlocks_mid p t n idx₂ r₂] at hEq
        exact absurd (hEq ▸ hm1)
          (Finset.disjoint_left.mp (hPT idx₂) |>.mt (fun h ↦ h ((ht_ord idx₂).2 r₂)))
      · rw [revConcatBlocks_ge_mid _ _ _ _ (by omega)] at hEq
        exact absurd (hEq ▸ hm1) (Finset.disjoint_left.mp hPN |>.mt (fun h ↦ h (hn.2 _)))
    · rw [revConcatBlocks_lt_mp _ _ _ _ h2p] at hEq
      have hm2 : p ⟨#P - 1 - j₂.1, by omega⟩ ∈ P := hp.2 _
      by_cases h1m : j₁.1 < #P + M * q
      · have hq : 0 < q := pos_of_lt_mul_right (by omega : j₁.1 - #P < M * q)
        have hdm1 : ((j₁.1 - #P) / q) * q + (j₁.1 - #P) % q = j₁.1 - #P := div_mul_add_mod
        have hj₁_eq : j₁ = ⟨#P + ((j₁.1 - #P) / q) * q + (j₁.1 - #P) % q, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        let idx₁ : Fin M := ⟨(j₁.1 - #P) / q, div_lt_of_lt_mul_comm (by omega)⟩
        let r₁ : Fin q := ⟨(j₁.1 - #P) % q, Nat.mod_lt _ hq⟩
        rw [hj₁_eq, revConcatBlocks_mid p t n idx₁ r₁] at hEq
        exact absurd (hEq.symm ▸ hm2)
          (Finset.disjoint_left.mp (hPT idx₁) |>.mt (fun h ↦ h ((ht_ord idx₁).2 r₁)))
      · rw [revConcatBlocks_ge_mid _ _ _ _ (by omega)] at hEq
        exact absurd (hEq.symm ▸ hm2) (Finset.disjoint_left.mp hPN |>.mt (fun h ↦ h (hn.2 _)))
    · by_cases h1m : j₁.1 < #P + M * q <;> by_cases h2m : j₂.1 < #P + M * q
      · have hq : 0 < q := pos_of_lt_mul_right (by omega : j₁.1 - #P < M * q)
        have hdm1 : ((j₁.1 - #P) / q) * q + (j₁.1 - #P) % q = j₁.1 - #P := div_mul_add_mod
        have hdm2 : ((j₂.1 - #P) / q) * q + (j₂.1 - #P) % q = j₂.1 - #P := div_mul_add_mod
        have hj₁_eq : j₁ = ⟨#P + ((j₁.1 - #P) / q) * q + (j₁.1 - #P) % q, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hj₂_eq : j₂ = ⟨#P + ((j₂.1 - #P) / q) * q + (j₂.1 - #P) % q, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        let idx₁ : Fin M := ⟨(j₁.1 - #P) / q, div_lt_of_lt_mul_comm (by omega)⟩
        let r₁ : Fin q := ⟨(j₁.1 - #P) % q, Nat.mod_lt _ hq⟩
        let idx₂ : Fin M := ⟨(j₂.1 - #P) / q, div_lt_of_lt_mul_comm (by omega)⟩
        let r₂ : Fin q := ⟨(j₂.1 - #P) % q, Nat.mod_lt _ hq⟩
        rw [hj₁_eq, hj₂_eq, revConcatBlocks_mid p t n idx₁ r₁,
          revConcatBlocks_mid p t n idx₂ r₂] at hEq
        by_cases hidx : idx₁ = idx₂
        · rw [hidx] at hEq
          have hr := congrArg (Fin.val : Fin q → ℕ) ((ht_ord idx₂).1 hEq)
          have hdiv : (j₁.1 - #P) / q = (j₂.1 - #P) / q := congrArg (Fin.val : Fin M → ℕ) hidx
          have hmod : (j₁.1 - #P) % q = (j₂.1 - #P) % q := hr
          have heq_sub : j₁.1 - #P = j₂.1 - #P := by
            rw [← Nat.div_add_mod (j₁.1 - #P) q, ← Nat.div_add_mod (j₂.1 - #P) q, hdiv, hmod]
          exact Fin.ext (by omega)
        · exact absurd (hEq ▸ (ht_ord idx₁).2 r₁)
            (Finset.disjoint_left.mp (hTT hidx) |>.mt (fun h ↦ h ((ht_ord idx₂).2 r₂)))
      · have hq : 0 < q := pos_of_lt_mul_right (by omega : j₁.1 - #P < M * q)
        have hdm1 : ((j₁.1 - #P) / q) * q + (j₁.1 - #P) % q = j₁.1 - #P := div_mul_add_mod
        have hj₁_eq : j₁ = ⟨#P + ((j₁.1 - #P) / q) * q + (j₁.1 - #P) % q, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        let idx₁ : Fin M := ⟨(j₁.1 - #P) / q, div_lt_of_lt_mul_comm (by omega)⟩
        let r₁ : Fin q := ⟨(j₁.1 - #P) % q, Nat.mod_lt _ hq⟩
        rw [hj₁_eq, revConcatBlocks_mid p t n idx₁ r₁,
          revConcatBlocks_ge_mid _ _ _ _ (by omega)] at hEq
        exact absurd (hEq ▸ (ht_ord idx₁).2 r₁)
          (Finset.disjoint_left.mp (hNT idx₁).symm |>.mt (fun h ↦ h (hn.2 _)))
      · have hq : 0 < q := pos_of_lt_mul_right (by omega : j₂.1 - #P < M * q)
        have hdm2 : ((j₂.1 - #P) / q) * q + (j₂.1 - #P) % q = j₂.1 - #P := div_mul_add_mod
        have hj₂_eq : j₂ = ⟨#P + ((j₂.1 - #P) / q) * q + (j₂.1 - #P) % q, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        let idx₂ : Fin M := ⟨(j₂.1 - #P) / q, div_lt_of_lt_mul_comm (by omega)⟩
        let r₂ : Fin q := ⟨(j₂.1 - #P) % q, Nat.mod_lt _ hq⟩
        rw [revConcatBlocks_ge_mid _ _ _ _ (by omega), hj₂_eq,
          revConcatBlocks_mid p t n idx₂ r₂] at hEq
        exact absurd (hEq.symm ▸ (ht_ord idx₂).2 r₂)
          (Finset.disjoint_left.mp (hNT idx₂).symm |>.mt (fun h ↦ h (hn.2 _)))
      · rw [revConcatBlocks_ge_mid _ _ _ _ (by omega),
          revConcatBlocks_ge_mid _ _ _ _ (by omega)] at hEq
        have hinj := congrArg (Fin.val : Fin #N → ℕ) (hn.1 hEq)
        exact Fin.ext (by dsimp only at hinj; omega)
  · set j := Fin.cast hcard.symm i
    change revConcatBlocks p t n j ∈ A
    rw [← hunion]
    by_cases h1p : j.1 < #P
    · rw [revConcatBlocks_lt_mp _ _ _ _ h1p]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (hp.2 _))
    · by_cases h1m : j.1 < #P + M * q
      · have hq : 0 < q := pos_of_lt_mul_right (by omega : j.1 - #P < M * q)
        have hdm : ((j.1 - #P) / q) * q + (j.1 - #P) % q = j.1 - #P := div_mul_add_mod
        have hj_eq : j = ⟨#P + ((j.1 - #P) / q) * q + (j.1 - #P) % q, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        let idx : Fin M := ⟨(j.1 - #P) / q, div_lt_of_lt_mul_comm (by omega)⟩
        let r : Fin q := ⟨(j.1 - #P) % q, Nat.mod_lt _ hq⟩
        rw [hj_eq, revConcatBlocks_mid p t n idx r]
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, (ht_ord idx).2 r⟩)
      · rw [revConcatBlocks_ge_mid _ _ _ _ (by omega)]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (hn.2 _))

end Papers.arxiv_2602_19989
