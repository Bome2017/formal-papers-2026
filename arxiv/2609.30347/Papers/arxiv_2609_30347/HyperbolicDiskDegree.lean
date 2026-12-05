module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30347.TriangulatedDisk

import Mathlib.Tactic.Ring

/-!
# Ring-Word Vertex Types and Graph Degrees in $\{3, q\}$ Hyperbolic Disks

Formalizes the correspondence between the ring-growth substitution system `ringWord` and the
combinatorial vertex degrees of `hyperbolicDiskGraph` from Section 3 of
`arXiv:2609.30347v1`.

## Main declarations

* `ringWordAt`, `ringWordAt_zero_eq`, `ringWordAt_succ_eq_vType_iff`: vertex type (`.eType` or
  `.vType`) at index `i` of `ringWord q (k + 1)`, proving that every ring-$1$ vertex is `.eType`
  and that in ring $k + 2$ a vertex is `.vType` if and only if it is the shared child
  `ringChildOffset q (k + 1) (parentIndex q k i)`.
* `inwardNeighbors`, `sameRingNeighbors`, `outwardNeighbors`: partition of the neighbor finset
  of a ring vertex `.inr ⟨k, i⟩` in `hyperbolicDiskGraph` into inward spokes, same-ring rim
  neighbors, and outward spokes.
* `card_inwardNeighbors_eq_one_iff`, `card_inwardNeighbors_eq_two_iff`, `card_sameRingNeighbors`,
  `card_outwardNeighbors_of_interior`: exact inward (`1` vs `2`), same-ring (`2`), and outward
  (`q - 3` vs `q - 4`) neighbor counts governed by `ringWordAt`.
* `degree_center_eq`, `degree_interior_ring_eq`, `degree_boundary_ring_eq`: every interior
  vertex of `hyperbolicDiskGraph` has degree `q`, while boundary ring vertices have degree `3`
  (`.eType`) or `4` (`.vType`).

## Source correspondence

* `curvature-percolation-homology.tex`, Section 3.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

/-! ### Ring-word vertex type correspondence -/

/-- Vertex type (`.eType` or `.vType`) at index `i` in ring $k + 1$ (`ringWord q (k + 1)`),
defaulting to `.eType` outside the word length. -/
@[expose]
def ringWordAt (q k i : ℕ) : RingVertexType :=
  (ringWord q (k + 1)).getD i .eType

theorem ringWordAt_def (q k i : ℕ) :
    ringWordAt q k i = (ringWord q (k + 1)).getD i .eType := rfl

/-- Every vertex in ring $1$ is of type `.eType`. -/
theorem ringWordAt_zero_eq (q i : ℕ) (hi : i < q) : ringWordAt q 0 i = .eType := by
  rw [ringWordAt_def, zero_add, ringWord_one]
  simp [List.getD_eq_getElem?_getD, hi]

private def substWordOffset (q : ℕ) (w : List RingVertexType) (l : ℕ) : ℕ :=
  ∑ m ∈ Finset.range l, (ringSubst q (w.getD m .eType)).length

private lemma substWordOffset_zero (q : ℕ) (w : List RingVertexType) :
    substWordOffset q w 0 = 0 := by
  simp [substWordOffset]

private lemma substWordOffset_succ_cons (q : ℕ) (x : RingVertexType)
    (xs : List RingVertexType) (l : ℕ) :
    substWordOffset q (x :: xs) (l + 1) =
      (ringSubst q x).length + substWordOffset q xs l := by
  simp only [substWordOffset, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
  ring

private lemma ringSubst_length_pos (q : ℕ) (x : RingVertexType) :
    0 < (ringSubst q x).length := by
  cases x <;> simp

private lemma ringSubst_getD_eq_vType_iff (q : ℕ) (x : RingVertexType) {i : ℕ}
    (hi : i < (ringSubst q x).length) :
    (ringSubst q x).getD i .eType = .vType ↔ i = 0 := by
  cases i with
  | zero =>
    cases x <;> simp
  | succ j =>
    cases x <;>
      simp only [ringSubst_eType, ringSubst_vType, List.getD_cons_succ, List.length_cons,
        List.length_replicate] at hi ⊢
    · have hj : j < q - 5 := by omega
      simp [List.getD_eq_getElem?_getD, hj]
    · have hj : j < q - 6 := by omega
      simp [List.getD_eq_getElem?_getD, hj]

private lemma list_flatMap_ringSubst_getD_eq_vType_iff (q : ℕ)
    (w : List RingVertexType) (i : ℕ) :
    (w.flatMap (ringSubst q)).getD i .eType = .vType ↔
      ∃ l < w.length, i = substWordOffset q w l := by
  induction w generalizing i with
  | nil =>
    simp [substWordOffset]
  | cons x xs ih =>
    rw [List.flatMap_cons]
    set a : ℕ := (ringSubst q x).length
    have ha : 0 < a := ringSubst_length_pos q x
    by_cases hi : i < a
    · have hget :
          ((ringSubst q x ++ xs.flatMap (ringSubst q)).getD i .eType) =
            (ringSubst q x).getD i .eType := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      rw [hget, ringSubst_getD_eq_vType_iff q x hi]
      constructor
      · rintro rfl
        exact ⟨0, Nat.succ_pos _, (substWordOffset_zero q (x :: xs)).symm⟩
      · rintro ⟨l, _, hl⟩
        cases l with
        | zero =>
          rw [substWordOffset_zero] at hl
          exact hl
        | succ m =>
          rw [substWordOffset_succ_cons] at hl
          omega
    · have hle : a ≤ i := Nat.le_of_not_lt hi
      have hget :
          ((ringSubst q x ++ xs.flatMap (ringSubst q)).getD i .eType) =
            (xs.flatMap (ringSubst q)).getD (i - a) .eType := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right hle]
      rw [hget, ih (i - a)]
      constructor
      · rintro ⟨l', hl', heq⟩
        refine ⟨l' + 1, Nat.succ_lt_succ hl', ?_⟩
        rw [substWordOffset_succ_cons]
        omega
      · rintro ⟨l, hl, heq⟩
        cases l with
        | zero =>
          rw [substWordOffset_zero] at heq
          omega
        | succ m =>
          rw [substWordOffset_succ_cons] at heq
          refine ⟨m, Nat.lt_of_succ_lt_succ hl, ?_⟩
          omega

private lemma substChildrenCount_eType (q : ℕ) :
    substChildrenCount q .eType = q - 4 := rfl

private lemma substChildrenCount_vType (q : ℕ) :
    substChildrenCount q .vType = q - 5 := rfl

private lemma substChildrenCount_eq_length {q : ℕ} (hq : 7 ≤ q) (x : RingVertexType) :
    substChildrenCount q x = (ringSubst q x).length := by
  cases x
  · rw [substChildrenCount_eType, ringSubst_eType, List.length_cons, List.length_replicate]
    omega
  · rw [substChildrenCount_vType, ringSubst_vType, List.length_cons, List.length_replicate]
    omega

private lemma ringChildOffset_apply (q k j : ℕ) :
    ringChildOffset q k j =
      ∑ m ∈ Finset.range j, substChildrenCount q ((ringWord q k).getD m .eType) := rfl

private lemma ringChildOffset_eq_substWordOffset {q : ℕ} (hq : 7 ≤ q) (k l : ℕ) :
    ringChildOffset q (k + 1) l = substWordOffset q (ringWord q (k + 1)) l := by
  rw [ringChildOffset_apply]
  simp only [substWordOffset]
  exact Finset.sum_congr rfl fun m _ ↦ substChildrenCount_eq_length hq _

/-- In ring $k + 2$ ($q \ge 7$), vertex `i` has type `.vType` if and only if it is the first
(shared) child `ringChildOffset q (k + 1) (parentIndex q k i)` of its parent in ring $k + 1$. -/
theorem ringWordAt_succ_eq_vType_iff {q : ℕ} (hq : 7 ≤ q) (k : ℕ) {i : ℕ}
    (hi : i < ringCount q (k + 2)) :
    ringWordAt q (k + 1) i = .vType ↔
      i = ringChildOffset q (k + 1) (parentIndex q k i) := by
  rw [ringWordAt_def, show k + 1 + 1 = k + 2 by omega, ringWord_succ_two, ringWordSubst_def,
    list_flatMap_ringSubst_getD_eq_vType_iff, ringWord_length hq k]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [← ringChildOffset_eq_substWordOffset hq k l,
      parentIndex_ringChildOffset hq k l hl]
  · intro h
    refine ⟨parentIndex q k i, parentIndex_lt hq k i, ?_⟩
    rw [← ringChildOffset_eq_substWordOffset hq k]
    exact h

/-! ### Private `ringChildOffset` and `parentIndex` bounds -/

private lemma ringChildOffset_succ (q k j : ℕ) :
    ringChildOffset q k (j + 1) =
      ringChildOffset q k j + substChildrenCount q ((ringWord q k).getD j .eType) := by
  rw [ringChildOffset_apply, ringChildOffset_apply, Finset.sum_range_succ]

private lemma ringChildOffset_parentIndex_le {q : ℕ} (hq : 7 ≤ q) (k i : ℕ) :
    ringChildOffset q (k + 1) (parentIndex q k i) ≤ i := by
  have hpos := ringCount_pos hq (k + 1)
  simp only [parentIndex_def, hpos, ↓reduceDIte]
  have hmem := Finset.max'_mem
    ((Finset.range (ringCount q (k + 1))).filter
      (fun j ↦ ringChildOffset q (k + 1) j ≤ i))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, by simp [ringChildOffset_zero]⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma lt_ringChildOffset_parentIndex_succ {q : ℕ} (hq : 7 ≤ q) (k : ℕ) {i : ℕ}
    (hi : i < ringCount q (k + 2)) :
    i < ringChildOffset q (k + 1) (parentIndex q k i + 1) := by
  by_contra hle
  push Not at hle
  have hjlt := parentIndex_lt hq k i
  by_cases hlast : parentIndex q k i + 1 = ringCount q (k + 1)
  · rw [hlast, ringChildOffset_end hq k] at hle
    omega
  · have hpos := ringCount_pos hq (k + 1)
    have hmem : parentIndex q k i + 1 ∈
        (Finset.range (ringCount q (k + 1))).filter
          (fun j ↦ ringChildOffset q (k + 1) j ≤ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    have hmax : parentIndex q k i + 1 ≤ parentIndex q k i := by
      simp only [parentIndex_def, hpos, ↓reduceDIte] at hmem ⊢
      exact Finset.le_max' _ _ hmem
    omega

/-! ### Neighbor finset partitions for ring vertices -/

/-- Neighbors of ring vertex `.inr ⟨k, i⟩` strictly inside ring $k + 1$ (the center `.inl ()`
when $k = 0$, or adjacent vertices in ring $k$ when $k > 0$). -/
def inwardNeighbors {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) : Finset (HyperbolicDiskVertex q N) :=
  ((hyperbolicDiskGraph (N := N) hq).neighborFinset (.inr ⟨k, i⟩)).filter
    (fun v ↦ (match v with | .inl () => true | .inr ⟨k', _⟩ => decide (k'.1 < k.1)) = true)

theorem inwardNeighbors_def {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    inwardNeighbors hq k i =
      ((hyperbolicDiskGraph (N := N) hq).neighborFinset (.inr ⟨k, i⟩)).filter
        (fun v ↦
          (match v with | .inl () => true | .inr ⟨k', _⟩ => decide (k'.1 < k.1)) = true) := by
  unfold inwardNeighbors
  rfl

/-- Neighbors of ring vertex `.inr ⟨k, i⟩` lying on the same ring $k + 1$. -/
def sameRingNeighbors {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) : Finset (HyperbolicDiskVertex q N) :=
  ((hyperbolicDiskGraph (N := N) hq).neighborFinset (.inr ⟨k, i⟩)).filter
    (fun v ↦ (match v with | .inl () => false | .inr ⟨k', _⟩ => decide (k'.1 = k.1)) = true)

theorem sameRingNeighbors_def {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    sameRingNeighbors hq k i =
      ((hyperbolicDiskGraph (N := N) hq).neighborFinset (.inr ⟨k, i⟩)).filter
        (fun v ↦
          (match v with | .inl () => false | .inr ⟨k', _⟩ => decide (k'.1 = k.1)) = true) := by
  unfold sameRingNeighbors
  rfl

/-- Neighbors of ring vertex `.inr ⟨k, i⟩` strictly outside ring $k + 1$ (adjacent vertices in
ring $k + 2$ when $k + 1 < N$, empty on the boundary ring). -/
def outwardNeighbors {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) : Finset (HyperbolicDiskVertex q N) :=
  ((hyperbolicDiskGraph (N := N) hq).neighborFinset (.inr ⟨k, i⟩)).filter
    (fun v ↦ (match v with | .inl () => false | .inr ⟨k', _⟩ => decide (k.1 < k'.1)) = true)

theorem outwardNeighbors_def {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    outwardNeighbors hq k i =
      ((hyperbolicDiskGraph (N := N) hq).neighborFinset (.inr ⟨k, i⟩)).filter
        (fun v ↦
          (match v with | .inl () => false | .inr ⟨k', _⟩ => decide (k.1 < k'.1)) = true) := by
  unfold outwardNeighbors
  rfl

private lemma mem_inwardNeighbors {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) (v : HyperbolicDiskVertex q N) :
    v ∈ inwardNeighbors hq k i ↔
      (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨k, i⟩) v ∧
        match v with | .inl () => True | .inr ⟨k', _⟩ => k'.1 < k.1 := by
  rw [inwardNeighbors_def, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  rcases v with ⟨⟩ | ⟨k', i'⟩ <;> simp

private lemma mem_sameRingNeighbors {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) (v : HyperbolicDiskVertex q N) :
    v ∈ sameRingNeighbors hq k i ↔
      (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨k, i⟩) v ∧
        match v with | .inl () => False | .inr ⟨k', _⟩ => k'.1 = k.1 := by
  rw [sameRingNeighbors_def, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  rcases v with ⟨⟩ | ⟨k', i'⟩ <;> simp

private lemma mem_outwardNeighbors {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) (v : HyperbolicDiskVertex q N) :
    v ∈ outwardNeighbors hq k i ↔
      (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨k, i⟩) v ∧
        match v with | .inl () => False | .inr ⟨k', _⟩ => k.1 < k'.1 := by
  rw [outwardNeighbors_def, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  rcases v with ⟨⟩ | ⟨k', i'⟩ <;> simp

private lemma disjoint_inward_sameRing {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    Disjoint (inwardNeighbors hq k i) (sameRingNeighbors hq k i) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_inwardNeighbors] at hv1
  rw [mem_sameRingNeighbors] at hv2
  rcases v with ⟨⟩ | ⟨k', _⟩
  · exact hv2.2
  · omega

private lemma disjoint_inward_outward {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    Disjoint (inwardNeighbors hq k i) (outwardNeighbors hq k i) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_inwardNeighbors] at hv1
  rw [mem_outwardNeighbors] at hv2
  rcases v with ⟨⟩ | ⟨k', _⟩
  · exact hv2.2
  · omega

private lemma disjoint_sameRing_outward {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    Disjoint (sameRingNeighbors hq k i) (outwardNeighbors hq k i) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_sameRingNeighbors] at hv1
  rw [mem_outwardNeighbors] at hv2
  rcases v with ⟨⟩ | ⟨k', _⟩
  · exact hv1.2
  · omega

private lemma neighborFinset_ring_eq_union {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    (hyperbolicDiskGraph (N := N) hq).neighborFinset (.inr ⟨k, i⟩) =
      inwardNeighbors hq k i ∪ sameRingNeighbors hq k i ∪ outwardNeighbors hq k i := by
  ext v
  simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, mem_inwardNeighbors,
    mem_sameRingNeighbors, mem_outwardNeighbors]
  rcases v with ⟨⟩ | ⟨k', i'⟩
  · simp
  · constructor
    · intro hadj
      rcases lt_trichotomy k'.1 k.1 with hlt | heq | hgt
      · left; left; exact ⟨hadj, hlt⟩
      · left; right; exact ⟨hadj, heq⟩
      · right; exact ⟨hadj, hgt⟩
    · rintro ((⟨hadj, _⟩ | ⟨hadj, _⟩) | ⟨hadj, _⟩) <;> exact hadj

private lemma degree_ring_eq_sum {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    (hyperbolicDiskGraph (N := N) hq).degree (.inr ⟨k, i⟩) =
      (inwardNeighbors hq k i).card + (sameRingNeighbors hq k i).card +
        (outwardNeighbors hq k i).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_ring_eq_union hq k i]
  have h12 : Disjoint (inwardNeighbors hq k i) (sameRingNeighbors hq k i) :=
    disjoint_inward_sameRing hq k i
  have h123 : Disjoint (inwardNeighbors hq k i ∪ sameRingNeighbors hq k i)
      (outwardNeighbors hq k i) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_inward_outward hq k i, disjoint_sameRing_outward hq k i⟩
  rw [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]

/-! ### Inward neighbor cardinality and ring-word type -/

private lemma inwardNeighbors_zero_eq {q N : ℕ} (hq : 7 ≤ q) {k : Fin N} (hk0 : k.1 = 0)
    (i : Fin (ringCount q (k.1 + 1))) :
    inwardNeighbors hq k i = {.inl ()} := by
  ext v
  rw [mem_inwardNeighbors, Finset.mem_singleton]
  rcases v with ⟨⟩ | ⟨k', i'⟩
  · simp [hyperbolicDiskGraph_adj, hk0]
  · simp [hk0]

private lemma vertex_inr_eq {q N : ℕ} {k₁ k₂ : Fin N}
    {i₁ : Fin (ringCount q (k₁.1 + 1))} {i₂ : Fin (ringCount q (k₂.1 + 1))}
    (hk : k₁ = k₂) (hi : i₁.1 = i₂.1) :
    (Sum.inr ⟨k₁, i₁⟩ : HyperbolicDiskVertex q N) = .inr ⟨k₂, i₂⟩ := by
  subst hk
  exact congrArg Sum.inr (congrArg (Sigma.mk k₁) (Fin.ext hi))

private lemma card_inwardNeighbors_eq {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    (inwardNeighbors hq k i).card =
      if ringWordAt q k.1 i.1 = .eType then 1 else 2 := by
  by_cases hk0 : k.1 = 0
  · rw [inwardNeighbors_zero_eq hq hk0 i, Finset.card_singleton]
    have hrc : ringCount q (k.1 + 1) = q := by rw [hk0, zero_add, ringCount_one]
    have hiq : i.1 < q := lt_of_lt_of_eq i.2 hrc
    have hwa : ringWordAt q k.1 i.1 = ringWordAt q 0 i.1 := by simp only [ringWordAt_def, hk0]
    rw [hwa, ringWordAt_zero_eq q i.1 hiq]
    rfl
  · obtain ⟨d, hkd⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    let kd : Fin N := ⟨d, by omega⟩
    let r₁ : ℕ := ringCount q (d + 1)
    let hr₁ : 0 < r₁ := ringCount_pos hq (d + 1)
    let j : ℕ := parentIndex q d i.1
    let p₁ : Fin r₁ := ⟨j, parentIndex_lt hq d i.1⟩
    let p₂ : Fin r₁ := cyclicPrev hr₁ p₁
    have hpne : p₁ ≠ p₂ := (cyclicPrev_ne_self (by
      have := ringCount_ge_seven hq d; omega : 2 ≤ r₁) p₁).symm
    have hrc : ringCount q (k.1 + 1) = ringCount q (d + 2) := by rw [hkd]
    have hi_bound : i.1 < ringCount q (d + 2) := lt_of_lt_of_eq i.2 hrc
    have hwa : ringWordAt q k.1 i.1 = ringWordAt q (d + 1) i.1 := by
      simp only [ringWordAt_def, hkd]
    have hvtype :
        ringWordAt q k.1 i.1 = .vType ↔ i.1 = ringChildOffset q (d + 1) j := by
      rw [hwa]
      exact ringWordAt_succ_eq_vType_iff hq d hi_bound
    have hmem_iff : ∀ v : HyperbolicDiskVertex q N,
        v ∈ inwardNeighbors hq k i ↔
          v = .inr ⟨kd, p₁⟩ ∨
            (i.1 = ringChildOffset q (d + 1) j ∧ v = .inr ⟨kd, p₂⟩) := by
      intro v
      rw [mem_inwardNeighbors]
      constructor
      · rcases v with ⟨⟩ | ⟨k', i'⟩
        · simp [hyperbolicDiskGraph_adj, hkd]
        · rintro ⟨hadj, hk'⟩
          have hadj' :
              (hyperbolicDiskGraph (N := N) hq).Adj (.inr ⟨k', i'⟩) (.inr ⟨k, i⟩) :=
            hadj.symm
          rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at hadj'
          split_ifs at hadj' with h1 h2 h3
          · exfalso; have := congrArg Fin.val h1; omega
          · have hk'_eq : k' = kd := Fin.ext (by dsimp [kd]; omega)
            have hkd_val : k'.1 = d := by rw [hk'_eq]
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj'
            rcases hadj' with hpar | ⟨hshared, hprev⟩
            · left
              refine vertex_inr_eq hk'_eq ?_
              dsimp [p₁, j]
              rw [hpar, hkd_val]
            · right
              have hshared' : i.1 = ringChildOffset q (d + 1) j := by
                dsimp [j]
                rw [← hkd_val]
                exact hshared
              refine ⟨hshared', vertex_inr_eq hk'_eq ?_⟩
              have hprev_val := congrArg Fin.val hprev
              dsimp [p₂, p₁, j, r₁] at hprev_val ⊢
              rw [hprev_val, cyclicPrev_val, cyclicPrev_val, hkd_val]
          · omega
      · rintro (rfl | ⟨hshared, rfl⟩)
        · refine ⟨?_, by dsimp [kd]; omega⟩
          rw [SimpleGraph.adj_comm, hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring]
          split_ifs with h1 h2 h3
          · exfalso; have := congrArg Fin.val h1; dsimp [kd] at this; omega
          · simp only [Bool.or_eq_true, beq_iff_eq]
            left; rfl
          · exfalso; dsimp [kd] at h2; omega
          · exfalso; dsimp [kd] at h2; omega
        · refine ⟨?_, by dsimp [kd]; omega⟩
          rw [SimpleGraph.adj_comm, hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring]
          split_ifs with h1 h2 h3
          · exfalso; have := congrArg Fin.val h1; dsimp [kd] at this; omega
          · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            right
            exact ⟨hshared, rfl⟩
          · exfalso; dsimp [kd] at h2; omega
          · exfalso; dsimp [kd] at h2; omega
    by_cases hshared : i.1 = ringChildOffset q (d + 1) j
    · have hset : inwardNeighbors hq k i = {.inr ⟨kd, p₁⟩, .inr ⟨kd, p₂⟩} := by
        ext v
        rw [hmem_iff v]
        simp [hshared]
      have hv_eq : ringWordAt q k.1 i.1 = .vType := hvtype.mpr hshared
      rw [hset, Finset.card_pair (fun h ↦ hpne (by
        simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
        exact h)), hv_eq]
      rfl
    · have hset : inwardNeighbors hq k i = {.inr ⟨kd, p₁⟩} := by
        ext v
        rw [hmem_iff v]
        simp [hshared]
      have hv_ne : ringWordAt q k.1 i.1 ≠ .vType := fun h ↦ hshared (hvtype.mp h)
      have hv_eq : ringWordAt q k.1 i.1 = .eType := by
        cases h : ringWordAt q k.1 i.1 with
        | eType => rfl
        | vType => exact absurd h hv_ne
      rw [hset, Finset.card_singleton, hv_eq]
      rfl

/-- A ring vertex has exactly one inward spoke if and only if its letter in `ringWord` is
`.eType`. -/
theorem card_inwardNeighbors_eq_one_iff {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    (inwardNeighbors hq k i).card = 1 ↔ ringWordAt q k.1 i.1 = .eType := by
  rw [card_inwardNeighbors_eq hq k i]
  cases ringWordAt q k.1 i.1 <;> simp

/-- A ring vertex has exactly two inward spokes if and only if its letter in `ringWord` is
`.vType`. -/
theorem card_inwardNeighbors_eq_two_iff {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    (inwardNeighbors hq k i).card = 2 ↔ ringWordAt q k.1 i.1 = .vType := by
  rw [card_inwardNeighbors_eq hq k i]
  cases ringWordAt q k.1 i.1 <;> simp

/-! ### Same-ring and outward neighbor cardinalities -/

private lemma sameRingNeighbors_eq {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    sameRingNeighbors hq k i =
      {.inr ⟨k, cyclicNext (ringCount_pos hq (k.1 + 1)) i⟩,
       .inr ⟨k, cyclicPrev (ringCount_pos hq (k.1 + 1)) i⟩} := by
  ext v
  rw [mem_sameRingNeighbors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rcases v with ⟨⟩ | ⟨k', i'⟩
    · simp
    · rintro ⟨hadj, hk'⟩
      have hk_eq : k' = k := Fin.ext hk'
      rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at hadj
      split_ifs at hadj with hk_sym h1 h2
      · simp only [Bool.or_eq_true, beq_iff_eq] at hadj
        have hr := ringCount_pos hq (k.1 + 1)
        have hrc : ringCount q (k'.1 + 1) = ringCount q (k.1 + 1) := by rw [hk_eq]
        rcases hadj with hnext | hprev
        · left
          refine vertex_inr_eq hk_eq ?_
          rw [cyclicNext_val]
          exact hnext.symm
        · right
          have hcn : cyclicNext hr ⟨i'.1, hrc ▸ i'.2⟩ = i := by
            ext
            rw [cyclicNext_val]
            exact hprev
          have hiprev :
              (⟨i'.1, hrc ▸ i'.2⟩ : Fin (ringCount q (k.1 + 1))) = cyclicPrev hr i := by
            calc (⟨i'.1, hrc ▸ i'.2⟩ : Fin (ringCount q (k.1 + 1)))
                = cyclicPrev hr (cyclicNext hr ⟨i'.1, hrc ▸ i'.2⟩) :=
                  (cyclicPrev_cyclicNext hr _).symm
              _ = cyclicPrev hr i := by rw [hcn]
          exact vertex_inr_eq hk_eq (congrArg Fin.val hiprev)
      · exact absurd hk_eq.symm hk_sym
      · exact absurd hk_eq.symm hk_sym
  · rintro (rfl | rfl)
    · exact ⟨adj_ring_next hq k i, rfl⟩
    · refine ⟨?_, rfl⟩
      have hr := ringCount_pos hq (k.1 + 1)
      have hnext := adj_ring_next hq k (cyclicPrev hr i)
      rw [cyclicNext_cyclicPrev hr] at hnext
      exact hnext.symm

/-- Every ring vertex has exactly two neighbors on the same ring. -/
theorem card_sameRingNeighbors {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    (sameRingNeighbors hq k i).card = 2 := by
  rw [sameRingNeighbors_eq hq k i]
  refine Finset.card_pair fun h ↦ ?_
  have hr7 := ringCount_ge_seven hq k.1
  have hval : (cyclicNext (ringCount_pos hq (k.1 + 1)) i).1 =
      (cyclicPrev (ringCount_pos hq (k.1 + 1)) i).1 := by
    simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact congrArg Fin.val h
  exact cyclicNext_ne_cyclicPrev (by omega) i (Fin.ext hval)

private lemma outwardNeighbors_of_boundary {q N : ℕ} (hq : 7 ≤ q) {k : Fin N}
    (hk : k.1 + 1 = N) (i : Fin (ringCount q (k.1 + 1))) :
    outwardNeighbors hq k i = ∅ := by
  ext v
  rw [mem_outwardNeighbors]
  rcases v with ⟨⟩ | ⟨k', i'⟩
  · simp
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro _
    omega

/-- An interior ring vertex ($k + 1 < N$) has $q - 3$ outward neighbors if it is `.eType`, and
$q - 4$ outward neighbors if it is `.vType`. -/
theorem card_outwardNeighbors_of_interior {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (hk : k.1 + 1 < N) (i : Fin (ringCount q (k.1 + 1))) :
    (outwardNeighbors hq k i).card =
      if ringWordAt q k.1 i.1 = .eType then q - 3 else q - 4 := by
  let k₂ : Fin N := ⟨k.1 + 1, hk⟩
  let r₁ : ℕ := ringCount q (k.1 + 1)
  let hr₁ : 0 < r₁ := ringCount_pos hq (k.1 + 1)
  let r₂ : ℕ := ringCount q (k.1 + 2)
  let xShared : Fin r₂ :=
    ⟨ringChildOffset q (k.1 + 1) (cyclicNext hr₁ i).1,
      ringChildOffset_lt_end hq k.1 (cyclicNext hr₁ i).2⟩
  let block : Finset (Fin r₂) :=
    Finset.univ.filter (fun x : Fin r₂ ↦ parentIndex q k.1 x.1 = i.1)
  let blockVerts : Finset (HyperbolicDiskVertex q N) :=
    block.image (fun x ↦ (.inr ⟨k₂, x⟩ : HyperbolicDiskVertex q N))
  have hout_eq : outwardNeighbors hq k i = insert (.inr ⟨k₂, xShared⟩) blockVerts := by
    ext v
    rw [mem_outwardNeighbors, Finset.mem_insert, Finset.mem_image]
    rcases v with ⟨⟩ | ⟨k', x⟩
    · simp
    · constructor
      · rintro ⟨hadj, hk'⟩
        rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at hadj
        have hne_kk : k ≠ k' := by
          intro h; have := congrArg Fin.val h; omega
        simp only [hne_kk, ↓reduceDIte] at hadj
        by_cases hstep : k.1 + 1 = k'.1
        · have hk'_eq : k' = k₂ := Fin.ext (by dsimp [k₂]; exact hstep.symm)
          subst hk'_eq
          simp only [hstep, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true,
            beq_iff_eq] at hadj
          rcases hadj with hp | ⟨hchild, hprev⟩
          · right
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.symm⟩, rfl⟩
          · left
            have hcn : cyclicNext hr₁ i =
                ⟨parentIndex q k.1 x.1, parentIndex_lt hq k.1 x.1⟩ := by
              calc cyclicNext hr₁ i
                  = cyclicNext hr₁
                      (cyclicPrev hr₁ ⟨parentIndex q k.1 x.1, parentIndex_lt hq k.1 x.1⟩) :=
                    by rw [← hprev]
                _ = ⟨parentIndex q k.1 x.1, parentIndex_lt hq k.1 x.1⟩ :=
                    cyclicNext_cyclicPrev (by omega) _
            have hx_val : x.1 = xShared.1 := by
              dsimp [xShared]
              rw [hchild, hcn]
            congr 2
            exact Fin.ext hx_val
        · have hnot : ¬ (k'.1 + 1 = k.1) := by omega
          simp [hstep, hnot] at hadj
      · rintro (hsh | ⟨x', hx', hxv⟩)
        · simp only [Sum.inr.injEq, Sigma.mk.injEq] at hsh
          rcases hsh with ⟨rfl, hx⟩
          rw [heq_iff_eq] at hx
          subst hx
          refine ⟨?_, by dsimp [k₂]; omega⟩
          let k' : Fin (N - 1) := ⟨k.1, by omega⟩
          have hshared := adj_parent_shared hq k' (cyclicNext hr₁ i)
          rw [cyclicPrev_cyclicNext (by exact hr₁)] at hshared
          have hleft_eq : (⟨⟨k'.1, by omega⟩, i⟩ :
              Σ m : Fin N, Fin (ringCount q (m.1 + 1))) = ⟨k, i⟩ :=
            Sigma.ext (Fin.ext rfl) HEq.rfl
          have hright_eq : (⟨⟨k'.1 + 1, by omega⟩,
              ⟨ringChildOffset q (k'.1 + 1) (cyclicNext hr₁ i).1,
                ringChildOffset_lt_end hq k'.1 (cyclicNext hr₁ i).2⟩⟩ :
              Σ m : Fin N, Fin (ringCount q (m.1 + 1))) = ⟨k₂, xShared⟩ :=
            Sigma.ext (Fin.ext rfl) HEq.rfl
          rw [hleft_eq, hright_eq] at hshared
          exact hshared
        · simp only [Sum.inr.injEq, Sigma.mk.injEq] at hxv
          rcases hxv with ⟨rfl, hx⟩
          rw [heq_iff_eq] at hx
          subst hx
          rw [Finset.mem_filter] at hx'
          refine ⟨?_, by dsimp [k₂]; omega⟩
          let k' : Fin (N - 1) := ⟨k.1, by omega⟩
          have hup := adj_parent_upward hq k' x'
          have hp_eq : (⟨parentIndex q k'.1 x'.1, parentIndex_lt hq k'.1 x'.1⟩ : Fin r₁) = i :=
            Fin.ext hx'.2
          have hleft_eq : (⟨⟨k'.1, by omega⟩,
              ⟨parentIndex q k'.1 x'.1, parentIndex_lt hq k'.1 x'.1⟩⟩ :
              Σ m : Fin N, Fin (ringCount q (m.1 + 1))) = ⟨k, i⟩ :=
            Sigma.ext (Fin.ext rfl) (heq_of_eq hp_eq)
          have hright_eq : (⟨⟨k'.1 + 1, by omega⟩, x'⟩ :
              Σ m : Fin N, Fin (ringCount q (m.1 + 1))) = ⟨k₂, x'⟩ :=
            Sigma.ext (Fin.ext rfl) HEq.rfl
          rw [hleft_eq, hright_eq] at hup
          exact hup
  have hnot_mem : (.inr ⟨k₂, xShared⟩ : HyperbolicDiskVertex q N) ∉ blockVerts := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x', hx', hxv⟩
    simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hxv
    rw [Finset.mem_filter] at hx'
    have hpar : parentIndex q k.1 xShared.1 = (cyclicNext hr₁ i).1 :=
      parentIndex_ringChildOffset hq k.1 (cyclicNext hr₁ i).1 (cyclicNext hr₁ i).2
    have hpar' : parentIndex q k.1 xShared.1 = i.1 := by
      rw [← hxv]; exact hx'.2
    have hr7 := ringCount_ge_seven hq k.1
    exact cyclicNext_ne_self (by omega) i (Fin.ext (hpar.symm.trans hpar'))
  have hblock_card :
      block.card = substChildrenCount q (ringWordAt q k.1 i.1) := by
    let a : ℕ := ringChildOffset q (k.1 + 1) i.1
    let b : ℕ := ringChildOffset q (k.1 + 1) (i.1 + 1)
    have hb_le : b ≤ r₂ := by
      have hmono := ringChildOffset_mono q (k.1 + 1) (show i.1 + 1 ≤ r₁ by omega)
      rw [ringChildOffset_end hq k.1] at hmono
      exact hmono
    have hbij : block.card = (Finset.Ico a b).card := by
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_Ico]
        have hlo := ringChildOffset_parentIndex_le hq k.1 x.1
        have hhi := lt_ringChildOffset_parentIndex_succ hq k.1 x.2
        rw [hx.2] at hlo hhi
        exact ⟨hlo, hhi⟩
      · intro x₁ _ x₂ _ h
        exact Fin.ext h
      · intro n hn
        rw [Finset.mem_Ico] at hn
        have hn_lt : n < r₂ := lt_of_lt_of_le hn.2 hb_le
        refine ⟨⟨n, hn_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact parentIndex_eq_of_mem hq k.1 i.1 n i.2 hn.1 hn.2
    rw [hbij, Nat.card_Ico, show b = a + substChildrenCount q (ringWordAt q k.1 i.1) from by
      dsimp [a, b]
      rw [ringChildOffset_succ, ringWordAt_def]]
    omega
  have hinj :
      Function.Injective (fun x : Fin r₂ ↦ (.inr ⟨k₂, x⟩ : HyperbolicDiskVertex q N)) := by
    intro x₁ x₂ h
    simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact h
  rw [hout_eq, Finset.card_insert_of_notMem hnot_mem,
    Finset.card_image_of_injective _ hinj, hblock_card]
  cases ringWordAt q k.1 i.1
  · rw [substChildrenCount_eType]; simp; omega
  · rw [substChildrenCount_vType]; simp; omega

/-! ### Total vertex degrees -/

/-- The central vertex `.inl ()` of `hyperbolicDiskGraph` has degree $q$ whenever $N \ge 1$. -/
theorem degree_center_eq {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    (hyperbolicDiskGraph (N := N) hq).degree (.inl ()) = q := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let k0 : Fin N := ⟨0, hN⟩
  have hset : (hyperbolicDiskGraph (N := N) hq).neighborFinset (.inl ()) =
      Finset.univ.image (fun i : Fin (ringCount q 1) ↦
        (.inr ⟨k0, i⟩ : HyperbolicDiskVertex q N)) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    rcases v with ⟨⟩ | ⟨k, i⟩
    · simp
    · constructor
      · intro hadj
        rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_center_ring] at hadj
        simp only [beq_iff_eq] at hadj
        have hk0 : k = k0 := Fin.ext hadj
        subst hk0
        exact ⟨i, Finset.mem_univ _, rfl⟩
      · rintro ⟨i', _, hv⟩
        simp only [Sum.inr.injEq, Sigma.mk.injEq] at hv
        rcases hv with ⟨rfl, hi⟩
        rw [heq_iff_eq] at hi
        subst hi
        exact adj_center_ring0 hq hN i'
  have hinj : Function.Injective
      (fun i : Fin (ringCount q 1) ↦ (.inr ⟨k0, i⟩ : HyperbolicDiskVertex q N)) := by
    intro i₁ i₂ h
    simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact h
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin, ringCount_one]

/-- Every interior ring vertex `.inr ⟨k, i⟩` ($k + 1 < N$) of `hyperbolicDiskGraph` has degree
$q$. -/
theorem degree_interior_ring_eq {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (hk : k.1 + 1 < N) (i : Fin (ringCount q (k.1 + 1))) :
    (hyperbolicDiskGraph (N := N) hq).degree (.inr ⟨k, i⟩) = q := by
  rw [degree_ring_eq_sum hq k i, card_inwardNeighbors_eq hq k i,
    card_sameRingNeighbors hq k i, card_outwardNeighbors_of_interior hq k hk i]
  cases ringWordAt q k.1 i.1 <;> simp <;> omega

/-- Every boundary ring vertex `.inr ⟨k, i⟩` ($k + 1 = N$) of `hyperbolicDiskGraph` has degree
$3$ if it is `.eType` and $4$ if it is `.vType`. -/
theorem degree_boundary_ring_eq {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (hk : k.1 + 1 = N) (i : Fin (ringCount q (k.1 + 1))) :
    (hyperbolicDiskGraph (N := N) hq).degree (.inr ⟨k, i⟩) =
      if ringWordAt q k.1 i.1 = .eType then 3 else 4 := by
  rw [degree_ring_eq_sum hq k i, card_inwardNeighbors_eq hq k i,
    card_sameRingNeighbors hq k i, outwardNeighbors_of_boundary hq hk i, Finset.card_empty]
  cases ringWordAt q k.1 i.1 <;> simp

end Papers.arxiv_2609_30347
