module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingshan Li, "On the K\H{o}nig-Egerv\'{a}ry
   theorem for $k$-trees", arXiv:2611.11207 (v1), https://arxiv.org/abs/2611.11207. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11207.NecessityBranchSubdivision
public import Papers.arxiv_2611_11207.NecessitySubdivision

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith

/-!
# Completion of the Necessity Direction ($\mathcal{J}_k \subseteq \mathcal{H}_k$)

This file completes the necessity direction of the König-Egerváry theorem for $k$-trees by
constructing the $k$-subdivision structure on nontrivial blocks $B$ of $G \in \mathcal{J}_k$
whose induced subgraph is not $2$-regular, and combining all cases (Claims 1–3 and the $2$-regular
and non-$2$-regular large-block cases) to prove `InClassJ G k → InClassH G k`.

## Main declarations

- `Papers.«arxiv-2611.11207».necessity_large_block_not_two_reg`: $k$-subdivision of a nontrivial
  block of order $> k$ that is not $2$-regular.
- `Papers.«arxiv-2611.11207».necessity_inClassH_of_inClassJ`: the full necessity theorem
  $\mathcal{J}_k \subseteq \mathcal{H}_k$ for $k \ge 3$.

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 3 (lines 338–354,
  $k$-subdivision of large nontrivial blocks and $\mathcal{J}_k \subseteq \mathcal{H}_k$),
  `arXiv:2611.11207v1`.
-/

namespace Papers.arxiv_2611_11207

open SimpleGraph
open scoped Graph

public section

/-! ### Branch and Degree-2 Neighborhood Helpers -/

private lemma no_adj_branch_branch {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    {u v : ↥B} (hu : isBranch G B u) (hv : isBranch G B v) :
    ¬ (G.induce B).Adj u v := by
  intro hadj
  have hd : isDart G B (u, v) := (isDart_iff G B (u, v)).mpr ⟨hu, hadj⟩
  obtain ⟨_, _, hl2, _, h1q, _, hnob⟩ := walkOfDart_props hk hG hB hBk hnotreg hd
  have hdvd := walkOfDart_length_dvd hk hG hB hBk hnotreg hd
  have hpos : 0 < (walkOfDart G (u, v)).length - 1 := by omega
  have hk_le : k ≤ (walkOfDart G (u, v)).length - 1 := Nat.le_of_dvd hpos hdvd
  have h1_lt : 1 + 1 < (walkOfDart G (u, v)).length := by omega
  have h1_eq : (walkOfDart G (u, v))[1] = v := by
    have := List.getElem?_eq_getElem (by omega : 1 < (walkOfDart G (u, v)).length)
    rw [h1q] at this; exact Option.some.inj this.symm
  have hnot := hnob 1 (by omega) (by omega) h1_lt
  rw [h1_eq] at hnot
  exact hnot hv

private lemma degree_two_neighbors {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hvc : (G.induce B).IsVertexConnected 2) {u w₁ w₂ : ↥B}
    (hu : ¬ isBranch G B u)
    (hw₁ : (G.induce B).Adj u w₁) (hw₂ : (G.induce B).Adj u w₂) (hne : w₁ ≠ w₂)
    {z : ↥B} (hz : (G.induce B).Adj u z) : z = w₁ ∨ z = w₂ := by
  have hdeg := (not_isBranch_deg_eq_two hvc hu).1
  have hsub : {w₁, w₂} ⊆ (G.induce B).neighborSet u := by
    rintro x (rfl | rfl)
    · exact hw₁
    · exact hw₂
  have heq : {w₁, w₂} = (G.induce B).neighborSet u :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne]; exact hdeg.le) (Set.toFinite _)
  have hmem : z ∈ ({w₁, w₂} : Set ↥B) := by rw [heq]; exact hz
  exact hmem

private lemma branch_has_dart {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hvc : (G.induce B).IsVertexConnected 2) {u : ↥B} (hu : isBranch G B u) :
    ∃ d : ↥B × ↥B, isDart G B d ∧ d.1 = u := by
  have hdeg := two_le_ncard_neighborSet_induce hvc u
  have hne : ((G.induce B).neighborSet u).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  obtain ⟨w, hw⟩ := hne
  exact ⟨(u, w), (isDart_iff G B (u, w)).mpr ⟨hu, hw⟩, rfl⟩

/-! ### Segment Decomposition along Maximal Branch-to-Branch Paths -/

private structure Seg {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) (B : Set V) where
  d : ↥B × ↥B
  hd : isDart G B d
  j : ℕ
  hj : (j + 1) * k ≤ (walkOfDart G d).length - 1

private lemma seg_ext {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {s₁ s₂ : Seg G k B} (hd : s₁.d = s₂.d) (hj : s₁.j = s₂.j) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hd; cases hj; rfl

private lemma walkOfDart_len_ge_add_one {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    {d : ↥B × ↥B} (hd : isDart G B d) :
    ∃ p : ℕ, 1 ≤ p ∧ (walkOfDart G d).length - 1 = p * k := by
  have hl2 := (walkOfDart_props hk hG hB hBk hnotreg hd).2.2.1
  obtain ⟨p, hp⟩ := walkOfDart_length_dvd hk hG hB hBk hnotreg hd
  rw [mul_comm] at hp
  have hp1 : 1 ≤ p := by
    by_contra h0; have : p = 0 := by omega
    rw [this, zero_mul] at hp; omega
  exact ⟨p, hp1, hp⟩

private noncomputable def revSeg {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    (s : Seg G k B) : Seg G k B :=
  let p := ((walkOfDart G s.d).length - 1) / k
  have hrev := revDart_spec hk hG hB hBk hnotreg s.hd
  { d := revDart G s.d
    hd := hrev.1
    j := p - 1 - s.j
    hj := by
      obtain ⟨p₀, hp₀1, hp₀⟩ := walkOfDart_len_ge_add_one hk hG hB hBk hnotreg s.hd
      have hp_eq : p = p₀ := by dsimp [p]; rw [hp₀, Nat.mul_div_cancel _ (by omega)]
      have hsj : s.j + 1 ≤ p := by
        have h1 : (s.j + 1) * k ≤ p * k := by rw [hp_eq, ← hp₀]; exact s.hj
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      have hlen : (walkOfDart G (revDart G s.d)).length = (walkOfDart G s.d).length := by
        rw [hrev.2.1, List.length_reverse]
      rw [hlen, hp₀, ← hp_eq]
      have hsub : p - 1 - s.j + 1 = p - s.j := by omega
      rw [hsub]
      exact Nat.mul_le_mul_right k (by omega) }

private lemma revSeg_revSeg {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    (s : Seg G k B) :
    revSeg hk hG hB hBk hnotreg (revSeg hk hG hB hBk hnotreg s) = s := by
  have hrev := revDart_spec hk hG hB hBk hnotreg s.hd
  obtain ⟨p₀, hp₀1, hp₀⟩ := walkOfDart_len_ge_add_one hk hG hB hBk hnotreg s.hd
  have hp_eq : ((walkOfDart G s.d).length - 1) / k = p₀ := by
    rw [hp₀, Nat.mul_div_cancel _ (by omega)]
  have hlen : (walkOfDart G (revDart G s.d)).length = (walkOfDart G s.d).length := by
    rw [hrev.2.1, List.length_reverse]
  have hsj : s.j + 1 ≤ p₀ := by
    have h1 : (s.j + 1) * k ≤ p₀ * k := by rw [← hp₀]; exact s.hj
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  apply seg_ext
  · exact hrev.2.2.1
  · dsimp [revSeg]
    rw [hlen, hp_eq]
    omega

private lemma seg_j_lt_len {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {B : Set V} (hk : 3 ≤ k) (s : Seg G k B) :
    s.j * k < (walkOfDart G s.d).length := by
  have h1 : s.j * k ≤ (s.j + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ s.j)
  have h2 := s.hj
  have h3 : k ≤ (s.j + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos s.j)
  omega

private lemma seg_succ_lt_len {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {B : Set V} (hk : 3 ≤ k) (s : Seg G k B) :
    (s.j + 1) * k < (walkOfDart G s.d).length := by
  have h2 := s.hj
  have h3 : k ≤ (s.j + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos s.j)
  omega

private lemma seg_piece_lt_len {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {B : Set V} (s : Seg G k B) {t : ℕ} (ht : t < k - 1) :
    s.j * k + 1 + t < (walkOfDart G s.d).length := by
  have h1 : s.j * k + 1 + t < (s.j + 1) * k := by rw [Nat.add_mul, one_mul]; omega
  have h2 := s.hj
  omega

private noncomputable def segStart {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) {B : Set V} (s : Seg G k B) : V :=
  ((walkOfDart G s.d)[s.j * k]'(seg_j_lt_len hk s)).1

private noncomputable def segEnd {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) {B : Set V} (s : Seg G k B) : V :=
  ((walkOfDart G s.d)[(s.j + 1) * k]'(seg_succ_lt_len hk s)).1

private noncomputable def segAtt1 {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) {B : Set V} (s : Seg G k B) : V :=
  ((walkOfDart G s.d)[s.j * k + 1 + 0]'(seg_piece_lt_len s (t := 0) (by omega))).1

private noncomputable def segAtt2 {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) {B : Set V} (s : Seg G k B) : V :=
  ((walkOfDart G s.d)[s.j * k + 1 + (k - 2)]'(seg_piece_lt_len s (by omega))).1

private noncomputable def piecesSet {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {B : Set V} (s : Seg G k B) : Set V :=
  {v : V | ∃ (t : ℕ) (ht : t < k - 1),
    v = ((walkOfDart G s.d)[s.j * k + 1 + t]'(seg_piece_lt_len s ht)).1}

private lemma seg_rev_params {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    (s : Seg G k B) :
    ∃ p : ℕ, 1 ≤ p ∧ (walkOfDart G s.d).length - 1 = p * k ∧
      ((walkOfDart G s.d).length - 1) / k = p ∧ s.j + 1 ≤ p ∧
      walkOfDart G (revDart G s.d) = (walkOfDart G s.d).reverse := by
  have hrev := revDart_spec hk hG hB hBk hnotreg s.hd
  obtain ⟨p, hp1, hp⟩ := walkOfDart_len_ge_add_one hk hG hB hBk hnotreg s.hd
  have hp_div : ((walkOfDart G s.d).length - 1) / k = p := by
    rw [hp, Nat.mul_div_cancel _ (by omega)]
  have hsj : s.j + 1 ≤ p := by
    have h1 : (s.j + 1) * k ≤ p * k := by rw [← hp]; exact s.hj
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  exact ⟨p, hp1, hp, hp_div, hsj, hrev.2.1⟩

private lemma segStart_revSeg {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    (s : Seg G k B) :
    segStart hk (revSeg hk hG hB hBk hnotreg s) = segEnd hk s := by
  obtain ⟨p, _, hp, hp_div, hsj, hrev_eq⟩ := seg_rev_params hk hG hB hBk hnotreg s
  dsimp [segStart, revSeg, segEnd]
  congr 1
  simp only [hrev_eq, List.getElem_reverse, hp_div]
  congr 1
  have hmul : (p - 1 - s.j) * k + (s.j + 1) * k = p * k := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

private lemma segEnd_revSeg {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    (s : Seg G k B) :
    segEnd hk (revSeg hk hG hB hBk hnotreg s) = segStart hk s := by
  obtain ⟨p, _, hp, hp_div, hsj, hrev_eq⟩ := seg_rev_params hk hG hB hBk hnotreg s
  dsimp [segEnd, revSeg, segStart]
  congr 1
  simp only [hrev_eq, List.getElem_reverse, hp_div]
  congr 1
  have hsub : p - 1 - s.j + 1 = p - s.j := by omega
  have hmul : (p - s.j) * k + s.j * k = p * k := by
    rw [← Nat.add_mul]; congr 1; omega
  rw [hsub]
  omega

private lemma piecesSet_revSeg {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    (s : Seg G k B) :
    piecesSet (revSeg hk hG hB hBk hnotreg s) = piecesSet s := by
  obtain ⟨p, _, hp, hp_div, hsj, hrev_eq⟩ := seg_rev_params hk hG hB hBk hnotreg s
  have hsub_mul : (p - 1 - s.j) * k + (s.j + 1) * k = p * k := by
    rw [← Nat.add_mul]; congr 1; omega
  have hs_mul : (s.j + 1) * k = s.j * k + k := by rw [Nat.add_mul, one_mul]
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨k - 2 - t, by omega, ?_⟩
    dsimp [revSeg]
    simp only [hrev_eq, List.getElem_reverse, hp_div]
    congr 2
    omega
  · rintro ⟨t, ht, rfl⟩
    refine ⟨k - 2 - t, by omega, ?_⟩
    dsimp [revSeg]
    simp only [hrev_eq, List.getElem_reverse, hp_div]
    congr 2
    omega

/-! ### Subdivision Construction for Non-2-Regular Large Blocks -/

/-- If `G ∈ \mathcal{J}_k` (`k ≥ 3`) and `B` is a nontrivial block with `k < B.ncard` whose
induced subgraph `G[B]` is not `2`-regular, then `G[B]` is a `k`-subdivision of a multigraph `H`
containing all cut-vertices in `B`. -/
theorem necessity_large_block_not_two_reg {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2) :
    ∃ H : Graph V V, IsSub G B k H ∧ ∀ x ∈ cutVerticesIn G B, x ∈ V(H) := by
  classical
  have hvc : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two
  let segSetoid : Setoid (Seg G k B) :=
    { r := fun s₁ s₂ ↦ s₁ = s₂ ∨ s₁ = revSeg hk hG hB hBk hnotreg s₂
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := by
            rintro a b (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (revSeg_revSeg hk hG hB hBk hnotreg _).symm
          trans := by
            rintro a b c (rfl | rfl) (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (revSeg_revSeg hk hG hB hBk hnotreg _) } }
  let VH : Set V :=
    {v : V | ∃ (d : ↥B × ↥B) (_ : isDart G B d) (j : ℕ)
      (hj : j * k < (walkOfDart G d).length), v = ((walkOfDart G d)[j * k]'hj).1}
  let segLink (s : Seg G k B) (u v : V) : Prop :=
    (u = segStart hk s ∧ v = segEnd hk s) ∨ (u = segEnd hk s ∧ v = segStart hk s)
  have hlink_wd : ∀ s₁ s₂ : Seg G k B, s₁ ≈ s₂ →
      ∀ u v, segLink s₁ u v = segLink s₂ u v := by
    intro s₁ s₂ h u v
    apply propext
    rcases h with rfl | rfl
    · exact Iff.rfl
    · dsimp [segLink]
      rw [segStart_revSeg, segEnd_revSeg, or_comm]
  let H₀ : Graph V (Quotient segSetoid) :=
    { vertexSet := VH
      edgeSet := Set.univ
      IsLink := fun e u v ↦ Quotient.liftOn e (fun s ↦ segLink s u v)
        (fun s₁ s₂ h ↦ hlink_wd s₁ s₂ h u v)
      isLink_symm := fun e _ ↦ ⟨fun u v h ↦ by
        induction e using Quotient.ind with
        | _ s =>
          change segLink s v u
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [segLink]⟩
      eq_or_eq_of_isLink_of_isLink := fun e u₁ v₁ u₂ v₂ h₁ h₂ ↦ by
        induction e using Quotient.ind with
        | _ s =>
          change segLink s u₁ v₁ at h₁
          change segLink s u₂ v₂ at h₂
          rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      edge_mem_iff_exists_isLink := fun e ↦ by
        constructor
        · intro _
          induction e using Quotient.ind with
          | _ s => exact ⟨segStart hk s, segEnd hk s, Or.inl ⟨rfl, rfl⟩⟩
        · intro _; exact Set.mem_univ _
      left_mem_of_isLink := fun e u v h ↦ by
        induction e using Quotient.ind with
        | _ s =>
          change segLink s u v at h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact ⟨s.d, s.hd, s.j, seg_j_lt_len hk s, rfl⟩
          · exact ⟨s.d, s.hd, s.j + 1, seg_succ_lt_len hk s, rfl⟩ }
  have hpieces_wd : ∀ s₁ s₂ : Seg G k B, s₁ ≈ s₂ → piecesSet s₁ = piecesSet s₂ := by
    intro s₁ s₂ h
    rcases h with rfl | rfl
    · rfl
    · exact piecesSet_revSeg hk hG hB hBk hnotreg _
  let pieces (e : E(H₀)) : Set V := Quotient.liftOn e.1 piecesSet hpieces_wd
  let ep (e : E(H₀)) : V × V := (segStart hk e.1.out, segEnd hk e.1.out)
  let att (e : E(H₀)) : V × V := (segAtt1 hk e.1.out, segAtt2 hk e.1.out)
  have hpieces_out : ∀ e : E(H₀), pieces e = piecesSet e.1.out := fun e ↦ by
    dsimp [pieces]
    conv_lhs => rw [← Quotient.out_eq e.1]
    rfl
  have hVH_sub : V(H₀) ⊆ B := by
    rintro v ⟨d, _, j, hj, rfl⟩
    exact ((walkOfDart G d)[j * k]'hj).2
  have hpieces_not_VH : ∀ e : E(H₀), ∀ v ∈ pieces e, v ∉ V(H₀) := by
    intro e v hv hvH
    rw [hpieces_out] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    obtain ⟨d₁, hd₁, j₁, hj₁, heq⟩ := hvH
    set s := e.1.out
    have hsub_eq : (walkOfDart G d₁)[j₁ * k]'hj₁ =
        (walkOfDart G s.d)[s.j * k + 1 + t]'(seg_piece_lt_len s ht) :=
      Subtype.ext heq.symm
    obtain ⟨_, _, _, _, _, _, hnob₁⟩ := walkOfDart_props hk hG hB hBk hnotreg hd₁
    obtain ⟨_, _, _, _, _, _, hnob₂⟩ := walkOfDart_props hk hG hB hBk hnotreg s.hd
    have hj₂_pos : 0 < s.j * k + 1 + t := by omega
    have hj₂_lt : s.j * k + 1 + t + 1 < (walkOfDart G s.d).length := by
      have := s.hj; rw [Nat.add_mul, one_mul] at this; omega
    have hnot_br2 : ¬ isBranch G B ((walkOfDart G s.d)[s.j * k + 1 + t]'(seg_piece_lt_len s ht)) :=
      hnob₂ _ (seg_piece_lt_len s ht) hj₂_pos hj₂_lt
    have hnot_br1 : ¬ isBranch G B ((walkOfDart G d₁)[j₁ * k]'hj₁) := by
      rw [hsub_eq]; exact hnot_br2
    have hP₁_ne : walkOfDart G d₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h0_br1 : isBranch G B ((walkOfDart G d₁)[0]'(by omega)) := by
      have h0q := (walkOfDart_props hk hG hB hBk hnotreg hd₁).2.2.2.1
      have := List.getElem?_eq_getElem (by omega : 0 < (walkOfDart G d₁).length)
      rw [h0q] at this
      rw [Option.some.inj this.symm]
      exact ((isDart_iff G B d₁).mp hd₁).1
    have hL_br1 : isBranch G B ((walkOfDart G d₁)[(walkOfDart G d₁).length - 1]'(by omega)) := by
      rw [← List.getLast_eq_getElem hP₁_ne]
      exact (walkOfDart_props hk hG hB hBk hnotreg hd₁).2.2.2.2.2.1 hP₁_ne
    have hj₁_pos : 0 < j₁ * k := by
      by_contra h0; have : j₁ * k = 0 := by omega
      apply hnot_br1
      convert h0_br1 using 2
    have hj₁_lt : j₁ * k + 1 < (walkOfDart G d₁).length := by
      by_contra hge
      have heq_last : j₁ * k = (walkOfDart G d₁).length - 1 := by omega
      apply hnot_br1
      convert hL_br1 using 2
    have hd_or := dart_eq_or_rev_of_mem hk hG hB hBk hnotreg hd₁ s.hd
      hj₁_pos hj₁_lt hj₂_pos hj₂_lt hsub_eq
    rcases hd_or with ⟨_, hidx⟩ | ⟨_, hsum⟩
    · have hmod := congrArg (· % k) hidx
      have h1 : (s.j * k + 1 + t) % k = 1 + t := by
        rw [show s.j * k + 1 + t = (1 + t) + s.j * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mul_mod_left, h1] at hmod
      omega
    · obtain ⟨p₂, _, hp₂⟩ := walkOfDart_len_ge_add_one hk hG hB hBk hnotreg s.hd
      rw [hp₂] at hsum
      have hmod := congrArg (· % k) hsum
      have h1 : (j₁ * k + (s.j * k + 1 + t)) % k = 1 + t := by
        rw [show j₁ * k + (s.j * k + 1 + t) = (1 + t) + (j₁ + s.j) * k by
          rw [Nat.add_mul]; omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mul_mod_left] at hmod
      omega
  have hpieces_sub : ∀ e : E(H₀), pieces e ⊆ B \ V(H₀) := by
    intro e v hv
    refine ⟨?_, hpieces_not_VH e v hv⟩
    rw [hpieces_out] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    exact ((walkOfDart G e.1.out.d)[e.1.out.j * k + 1 + t]'(seg_piece_lt_len e.1.out ht)).2
  have hpieces_card : ∀ e : E(H₀), (pieces e).Finite ∧ (pieces e).ncard = k - 1 := by
    intro e
    set s := e.1.out
    have hnd := (walkOfDart_props hk hG hB hBk hnotreg s.hd).1
    let f : Fin (k - 1) → V := fun t ↦
      ((walkOfDart G s.d)[s.j * k + 1 + t.1]'(seg_piece_lt_len s t.2)).1
    have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
      have h1 := hnd.getElem_inj_iff.mp (Subtype.ext h)
      exact Fin.ext (by omega)
    have hf_img : pieces e = Set.range f := by
      rw [hpieces_out]
      ext v
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
      · rintro ⟨⟨t, ht⟩, rfl⟩; exact ⟨t, ht, rfl⟩
    rw [hf_img]
    exact ⟨Set.toFinite _, by rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]⟩
  have hpieces_path : ∀ e : E(H₀), ∃ (φ : G.induce (pieces e) ≃g pathGraph (k - 1))
      (h1 : (att e).1 ∈ pieces e) (h2 : (att e).2 ∈ pieces e),
      (φ ⟨(att e).1, h1⟩).1 = 0 ∧ (φ ⟨(att e).2, h2⟩).1 = k - 2 := by
    intro e
    set s := e.1.out
    have hnd := (walkOfDart_props hk hG hB hBk hnotreg s.hd).1
    have hch := (walkOfDart_props hk hG hB hBk hnotreg s.hd).2.1
    have hnob := (walkOfDart_props hk hG hB hBk hnotreg s.hd).2.2.2.2.2.2
    have h1 : (att e).1 ∈ pieces e := by
      rw [hpieces_out]; exact ⟨0, by omega, rfl⟩
    have h2 : (att e).2 ∈ pieces e := by
      rw [hpieces_out]; exact ⟨k - 2, by omega, rfl⟩
    have hmem_of : ∀ t (ht : t < k - 1),
        ((walkOfDart G s.d)[s.j * k + 1 + t]'(seg_piece_lt_len s ht)).1 ∈ pieces e := by
      intro t ht; rw [hpieces_out]; exact ⟨t, ht, rfl⟩
    have hchoose_t : ∀ v : pieces e,
        ∃ (t : ℕ) (ht : t < k - 1),
          v.1 = ((walkOfDart G s.d)[s.j * k + 1 + t]'(seg_piece_lt_len s ht)).1 := by
      intro v
      have hv : v.1 ∈ piecesSet s := by rw [← hpieces_out]; exact v.2
      exact hv
    let ψ : pathGraph (k - 1) ≃g G.induce (pieces e) :=
      { toFun := fun t ↦
          ⟨((walkOfDart G s.d)[s.j * k + 1 + t.1]'(seg_piece_lt_len s t.2)).1,
            hmem_of t.1 t.2⟩
        invFun := fun v ↦ ⟨(hchoose_t v).choose, (hchoose_t v).choose_spec.1⟩
        left_inv := fun t ↦ Fin.ext (by
          let v : pieces e :=
            ⟨((walkOfDart G s.d)[s.j * k + 1 + t.1]'(seg_piece_lt_len s t.2)).1,
              hmem_of t.1 t.2⟩
          have hspec := (hchoose_t v).choose_spec.2
          have h1 := hnd.getElem_inj_iff.mp (Subtype.ext hspec)
          have h2 : s.j * k + 1 + (hchoose_t v).choose = s.j * k + 1 + t.1 := h1.symm
          exact Nat.add_left_cancel h2)
        right_inv := fun v ↦ Subtype.ext (hchoose_t v).choose_spec.2.symm
        map_rel_iff' := fun {t₁ t₂} ↦ by
          change G.Adj
            ((walkOfDart G s.d)[s.j * k + 1 + t₁.1]'(seg_piece_lt_len s t₁.2)).1
            ((walkOfDart G s.d)[s.j * k + 1 + t₂.1]'(seg_piece_lt_len s t₂.2)).1 ↔
            (pathGraph (k - 1)).Adj t₁ t₂
          have h_ind : G.Adj
              ((walkOfDart G s.d)[s.j * k + 1 + t₁.1]'(seg_piece_lt_len s t₁.2)).1
              ((walkOfDart G s.d)[s.j * k + 1 + t₂.1]'(seg_piece_lt_len s t₂.2)).1 ↔
              (G.induce B).Adj
                ((walkOfDart G s.d)[s.j * k + 1 + t₁.1]'(seg_piece_lt_len s t₁.2))
                ((walkOfDart G s.d)[s.j * k + 1 + t₂.1]'(seg_piece_lt_len s t₂.2)) :=
            Iff.rfl
          rw [h_ind, pathGraph_adj]
          have hlt1 : s.j * k + 1 + t₁.1 + 1 < (walkOfDart G s.d).length := by
            have := s.hj; rw [Nat.add_mul, one_mul] at this; have := t₁.2; omega
          have hlt2 : s.j * k + 1 + t₂.1 + 1 < (walkOfDart G s.d).length := by
            have := s.hj; rw [Nat.add_mul, one_mul] at this; have := t₂.2; omega
          constructor
          · intro hadj
            have hnob1 := hnob (s.j * k + 1 + t₁.1) (seg_piece_lt_len s t₁.2) (by omega) hlt1
            have hadj_m : (G.induce B).Adj
                ((walkOfDart G s.d)[s.j * k + 1 + t₁.1]'(seg_piece_lt_len s t₁.2))
                ((walkOfDart G s.d)[s.j * k + t₁.1]'(by omega)) :=
              adjChain_getElem_symm hch (by omega) (seg_piece_lt_len s t₁.2) (by omega)
            have hadj_p : (G.induce B).Adj
                ((walkOfDart G s.d)[s.j * k + 1 + t₁.1]'(seg_piece_lt_len s t₁.2))
                ((walkOfDart G s.d)[s.j * k + 1 + t₁.1 + 1]'hlt1) :=
              adjChain_getElem hch (seg_piece_lt_len s t₁.2) hlt1 rfl
            have hne_mp :
                (walkOfDart G s.d)[s.j * k + t₁.1]'(by omega) ≠
                (walkOfDart G s.d)[s.j * k + 1 + t₁.1 + 1]'hlt1 := by
              intro h
              have := hnd.getElem_inj_iff.mp h
              omega
            rcases degree_two_neighbors hvc hnob1 hadj_m hadj_p hne_mp hadj with h | h
            · have := hnd.getElem_inj_iff.mp h; exact Or.inr (by omega)
            · have := hnd.getElem_inj_iff.mp h; exact Or.inl (by omega)
          · rintro (h | h)
            · have ht_eq : (t₁ : ℕ) + 1 = t₂ := h
              exact adjChain_getElem hch (seg_piece_lt_len s t₁.2)
                (seg_piece_lt_len s t₂.2) (by omega)
            · have ht_eq : (t₂ : ℕ) + 1 = t₁ := h
              exact adjChain_getElem_symm hch (seg_piece_lt_len s t₂.2)
                (seg_piece_lt_len s t₁.2) (by omega) }
    refine ⟨ψ.symm, h1, h2, ?_, ?_⟩
    · have h_eq : (⟨(att e).1, h1⟩ : pieces e) = ψ ⟨0, by omega⟩ :=
        Subtype.ext (by dsimp [ψ, att, segAtt1, s])
      exact congrArg Fin.val (ψ.symm_apply_eq.mpr h_eq)
    · have h_eq : (⟨(att e).2, h2⟩ : pieces e) = ψ ⟨k - 2, by omega⟩ :=
        Subtype.ext (by dsimp [ψ, att, segAtt2, s])
      exact congrArg Fin.val (ψ.symm_apply_eq.mpr h_eq)
  have hpieces_disj : Pairwise fun e₁ e₂ : E(H₀) ↦ Disjoint (pieces e₁) (pieces e₂) := by
    intro e₁ e₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    rw [hpieces_out] at hv₁ hv₂
    obtain ⟨t₁, ht₁, rfl⟩ := hv₁
    obtain ⟨t₂, ht₂, heq⟩ := hv₂
    set s₁ := e₁.1.out
    set s₂ := e₂.1.out
    have hsub_eq : (walkOfDart G s₁.d)[s₁.j * k + 1 + t₁]'(seg_piece_lt_len s₁ ht₁) =
        (walkOfDart G s₂.d)[s₂.j * k + 1 + t₂]'(seg_piece_lt_len s₂ ht₂) :=
      Subtype.ext heq
    have hi₁ : 0 < s₁.j * k + 1 + t₁ := by omega
    have hi₁' : s₁.j * k + 1 + t₁ + 1 < (walkOfDart G s₁.d).length := by
      have := s₁.hj; rw [Nat.add_mul, one_mul] at this; omega
    have hi₂ : 0 < s₂.j * k + 1 + t₂ := by omega
    have hi₂' : s₂.j * k + 1 + t₂ + 1 < (walkOfDart G s₂.d).length := by
      have := s₂.hj; rw [Nat.add_mul, one_mul] at this; omega
    have hd_or := dart_eq_or_rev_of_mem hk hG hB hBk hnotreg s₁.hd s₂.hd hi₁ hi₁' hi₂ hi₂' hsub_eq
    have he₁_eq : e₁.1 = Quotient.mk segSetoid s₁ := (Quotient.out_eq e₁.1).symm
    have he₂_eq : e₂.1 = Quotient.mk segSetoid s₂ := (Quotient.out_eq e₂.1).symm
    rcases hd_or with ⟨hd_eq, hidx⟩ | ⟨hd_eq, hsum⟩
    · have hj_eq : s₁.j = s₂.j := by
        have h1 : (s₁.j * k + 1 + t₁) / k = s₁.j := by
          rw [show s₁.j * k + 1 + t₁ = (1 + t₁) + s₁.j * k by omega,
            Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        have h2 : (s₂.j * k + 1 + t₂) / k = s₂.j := by
          rw [show s₂.j * k + 1 + t₂ = (1 + t₂) + s₂.j * k by omega,
            Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        rw [← h1, ← h2, hidx]
      have hs_eq : s₁ = s₂ := seg_ext hd_eq hj_eq
      apply hne; apply Subtype.ext; rw [he₁_eq, he₂_eq, hs_eq]
    · obtain ⟨p₂, hp₂1, hp₂⟩ := walkOfDart_len_ge_add_one hk hG hB hBk hnotreg s₂.hd
      have hp₂_div : ((walkOfDart G s₂.d).length - 1) / k = p₂ := by
        rw [hp₂, Nat.mul_div_cancel _ (by omega)]
      rw [hp₂] at hsum
      have h_mul_eq : (s₁.j + s₂.j + 1) * k = p₂ * k → s₁.j = p₂ - 1 - s₂.j := fun h ↦ by
        have := Nat.eq_of_mul_eq_mul_right (by omega) h
        omega
      have hrem : 2 + t₁ + t₂ = k := by
        have hmod := congrArg (· % k) hsum
        have h1 : (s₁.j * k + 1 + t₁ + (s₂.j * k + 1 + t₂)) % k = (2 + t₁ + t₂) % k := by
          rw [show s₁.j * k + 1 + t₁ + (s₂.j * k + 1 + t₂) =
            (2 + t₁ + t₂) + (s₁.j + s₂.j) * k by rw [Nat.add_mul]; omega,
            Nat.add_mul_mod_self_right]
        rw [h1, Nat.mul_mod_left] at hmod
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
        rcases q with _ | _ | q
        · omega
        · simp only [zero_add, mul_one] at hq; exact hq
        · exfalso
          have h2k : 2 * k ≤ 2 + t₁ + t₂ := by
            calc 2 * k = k * 2 := Nat.mul_comm 2 k
              _ ≤ k * (q + 2) := Nat.mul_le_mul_left k (by omega)
              _ = k * (q + 1 + 1) := rfl
              _ = 2 + t₁ + t₂ := hq.symm
          omega
      have hs_j : s₁.j = p₂ - 1 - s₂.j := by
        apply h_mul_eq
        rw [Nat.add_mul, Nat.add_mul, one_mul]
        omega
      have hs_eq : s₁ = revSeg hk hG hB hBk hnotreg s₂ := by
        apply seg_ext hd_eq
        dsimp [revSeg]
        rw [hp₂_div]
        exact hs_j
      apply hne; apply Subtype.ext; rw [he₁_eq, he₂_eq]
      exact Quotient.sound (Or.inr hs_eq)
  have hpieces_union : (⋃ e : E(H₀), pieces e) = B \ V(H₀) := by
    ext v
    constructor
    · rintro ⟨_, ⟨e, rfl⟩, hv⟩
      exact hpieces_sub e hv
    · rintro ⟨hvB, hvVH⟩
      have hnot_br : ¬ isBranch G B ⟨v, hvB⟩ := by
        intro hbr
        obtain ⟨d, hd, hdx⟩ := branch_has_dart hvc hbr
        apply hvVH
        have hl2 := (walkOfDart_props hk hG hB hBk hnotreg hd).2.2.1
        have h0q := (walkOfDart_props hk hG hB hBk hnotreg hd).2.2.2.1
        refine ⟨d, hd, 0, by omega, ?_⟩
        have := List.getElem?_eq_getElem (by omega : 0 < (walkOfDart G d).length)
        rw [h0q] at this
        have h0_val : ((walkOfDart G d)[0]'(by omega)).1 = d.1.1 :=
          congrArg Subtype.val (Option.some.inj this).symm
        rw [hdx] at h0_val
        have h0_idx :
            ((walkOfDart G d)[0 * k]'(by omega)).1 = ((walkOfDart G d)[0]'(by omega)).1 := by
          simp only [Nat.zero_mul]
        exact h0_val.symm.trans h0_idx.symm
      obtain ⟨d, hd, hmem⟩ := exists_dart_mem_walkOfDart hk hG hB hBk hnotreg hnot_br
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨i, hi, heq_v⟩ := hmem
      obtain ⟨p, hp1, hp⟩ := walkOfDart_len_ge_add_one hk hG hB hBk hnotreg hd
      have hP_ne : walkOfDart G d ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h0_br : isBranch G B ((walkOfDart G d)[0]'(by omega)) := by
        have h0q := (walkOfDart_props hk hG hB hBk hnotreg hd).2.2.2.1
        have := List.getElem?_eq_getElem (by omega : 0 < (walkOfDart G d).length)
        rw [h0q] at this
        rw [Option.some.inj this.symm]
        exact ((isDart_iff G B d).mp hd).1
      have hL_br : isBranch G B ((walkOfDart G d)[(walkOfDart G d).length - 1]'(by omega)) := by
        rw [← List.getLast_eq_getElem hP_ne]
        exact (walkOfDart_props hk hG hB hBk hnotreg hd).2.2.2.2.2.1 hP_ne
      have hi_pos : 0 < i := by
        by_contra h0; have : i = 0 := by omega
        subst this; exact hnot_br (heq_v ▸ h0_br)
      have hi_lt : i < (walkOfDart G d).length - 1 := by
        by_contra hge
        have : i = (walkOfDart G d).length - 1 := by omega
        subst this; exact hnot_br (heq_v ▸ hL_br)
      have hi_mod : i % k ≠ 0 := by
        intro hmod
        apply hvVH
        have hle_i : (i / k) * k ≤ i := by
          have := Nat.div_add_mod i k; rw [mul_comm] at this; omega
        have hlt_len : (i / k) * k < (walkOfDart G d).length := Nat.lt_of_le_of_lt hle_i hi
        refine ⟨d, hd, i / k, hlt_len, ?_⟩
        have hdiv : (i / k) * k = i := by
          have := Nat.div_add_mod i k; rw [hmod, add_zero, mul_comm] at this; exact this
        have heq_sub : (walkOfDart G d)[(i / k) * k]'hlt_len = (walkOfDart G d)[i]'hi := by
          simp only [hdiv]
        exact ((congrArg Subtype.val heq_sub).trans (congrArg Subtype.val heq_v)).symm
      have hi_pk : i < p * k := by rw [← hp]; exact hi_lt
      have hj_lt : i / k < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr hi_pk
      let s : Seg G k B :=
        { d := d
          hd := hd
          j := i / k
          hj := by rw [hp]; exact Nat.mul_le_mul_right k hj_lt }
      let e : E(H₀) := ⟨Quotient.mk segSetoid s, Set.mem_univ _⟩
      refine Set.mem_iUnion.mpr ⟨e, ?_⟩
      have hmem_s : v ∈ piecesSet s := by
        refine ⟨i % k - 1, by have := Nat.mod_lt i (by omega : 0 < k); omega, ?_⟩
        have hidx : s.j * k + 1 + (i % k - 1) = i := by
          have hdiv := Nat.div_add_mod i k
          have h1 : 1 ≤ i % k := Nat.pos_of_ne_zero hi_mod
          dsimp [s]; rw [mul_comm] at hdiv; omega
        have heq_sub : (walkOfDart G d)[s.j * k + 1 + (i % k - 1)]'
            (seg_piece_lt_len s (by have := Nat.mod_lt i (by omega : 0 < k); omega)) =
            (walkOfDart G d)[i]'hi := by
          simp only [hidx]
        exact ((congrArg Subtype.val heq_sub).trans (congrArg Subtype.val heq_v)).symm
      have h_out : pieces e = piecesSet s := by dsimp [pieces, e]
      rw [h_out]
      exact hmem_s
  have hlinks : ∀ e : E(H₀), H₀.IsLink e.1 (ep e).1 (ep e).2 := by
    intro e
    have hq : e.1 = Quotient.mk segSetoid e.1.out := (Quotient.out_eq e.1).symm
    change Quotient.liftOn e.1 (fun s ↦ segLink s (ep e).1 (ep e).2) _
    rw [hq]
    exact Or.inl ⟨rfl, rfl⟩
  have hadj_V_piece : ∀ e : E(H₀), ∀ w ∈ V(H₀), ∀ z ∈ pieces e,
      G.Adj w z ↔ (w = (ep e).1 ∧ z = (att e).1) ∨ (w = (ep e).2 ∧ z = (att e).2) := by
    intro e w hw z hz
    rw [hpieces_out] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    set s := e.1.out
    have hnd := (walkOfDart_props hk hG hB hBk hnotreg s.hd).1
    have hch := (walkOfDart_props hk hG hB hBk hnotreg s.hd).2.1
    have hnob := (walkOfDart_props hk hG hB hBk hnotreg s.hd).2.2.2.2.2.2
    have hlt : s.j * k + 1 + t + 1 < (walkOfDart G s.d).length := by
      have := s.hj; rw [Nat.add_mul, one_mul] at this; omega
    constructor
    · intro hadj_wz
      have hwB : w ∈ B := hVH_sub hw
      have h_ind : (G.induce B).Adj
          ((walkOfDart G s.d)[s.j * k + 1 + t]'(seg_piece_lt_len s ht)) ⟨w, hwB⟩ :=
        hadj_wz.symm
      have hnob_t := hnob (s.j * k + 1 + t) (seg_piece_lt_len s ht) (by omega) hlt
      have hadj_m : (G.induce B).Adj
          ((walkOfDart G s.d)[s.j * k + 1 + t]'(seg_piece_lt_len s ht))
          ((walkOfDart G s.d)[s.j * k + t]'(by omega)) :=
        adjChain_getElem_symm hch (by omega) (seg_piece_lt_len s ht) (by omega)
      have hadj_p : (G.induce B).Adj
          ((walkOfDart G s.d)[s.j * k + 1 + t]'(seg_piece_lt_len s ht))
          ((walkOfDart G s.d)[s.j * k + 1 + t + 1]'hlt) :=
        adjChain_getElem hch (seg_piece_lt_len s ht) hlt rfl
      have hne_mp :
          (walkOfDart G s.d)[s.j * k + t]'(by omega) ≠
          (walkOfDart G s.d)[s.j * k + 1 + t + 1]'hlt := fun h ↦ by
        have := hnd.getElem_inj_iff.mp h; omega
      rcases degree_two_neighbors hvc hnob_t hadj_m hadj_p hne_mp h_ind with h | h
      · have hw_eq : w = ((walkOfDart G s.d)[s.j * k + t]'(by omega)).1 :=
          congrArg Subtype.val h
        by_cases ht0 : t = 0
        · left
          subst ht0
          refine ⟨?_, rfl⟩
          rw [hw_eq]; rfl
        · exfalso
          have hmem : w ∈ pieces e := by
            rw [hpieces_out]
            refine ⟨t - 1, by omega, ?_⟩
            have hidx : e.1.out.j * k + 1 + (t - 1) = s.j * k + t := by dsimp only [s]; omega
            rw [hw_eq]; simp only [hidx]; rfl
          exact hpieces_not_VH e w hmem hw
      · have hw_eq : w = ((walkOfDart G s.d)[s.j * k + 1 + t + 1]'hlt).1 :=
          congrArg Subtype.val h
        by_cases htk : t = k - 2
        · right
          subst htk
          refine ⟨?_, rfl⟩
          rw [hw_eq]
          dsimp [ep, segEnd]
          have hidx : (e.1.out.j + 1) * k = s.j * k + 1 + (k - 2) + 1 := by
            dsimp only [s]; rw [Nat.add_mul, one_mul]; omega
          simp only [hidx]; rfl
        · exfalso
          have hmem : w ∈ pieces e := by
            rw [hpieces_out]
            refine ⟨t + 1, by omega, ?_⟩
            rw [hw_eq]; congr 2
          exact hpieces_not_VH e w hmem hw
    · rintro (⟨rfl, hz1⟩ | ⟨rfl, hz2⟩)
      · have hsub : (walkOfDart G s.d)[s.j * k + 1 + t]'(seg_piece_lt_len s ht) =
            (walkOfDart G s.d)[s.j * k + 1 + 0]'(seg_piece_lt_len s (t := 0) (by omega)) :=
          Subtype.ext hz1
        have hidx := hnd.getElem_inj_iff.mp hsub
        have ht0 : t = 0 := by omega
        subst ht0
        exact adjChain_getElem hch (seg_j_lt_len hk s) (seg_piece_lt_len s ht) rfl
      · have hsub : (walkOfDart G s.d)[s.j * k + 1 + t]'(seg_piece_lt_len s ht) =
            (walkOfDart G s.d)[s.j * k + 1 + (k - 2)]'(seg_piece_lt_len s (by omega)) :=
          Subtype.ext hz2
        have hidx := hnd.getElem_inj_iff.mp hsub
        have htk : t = k - 2 := by omega
        subst htk
        exact adjChain_getElem_symm hch (seg_piece_lt_len s ht) (seg_succ_lt_len hk s)
          (by rw [Nat.add_mul, one_mul]; omega)
  have hno_V_adj : ∀ u ∈ V(H₀), ∀ v ∈ V(H₀), ¬ G.Adj u v := by
    rintro u ⟨d₁, hd₁, j₁, hj₁, rfl⟩ v ⟨d₂, hd₂, j₂, hj₂, rfl⟩ hadj
    have h_ind : (G.induce B).Adj ((walkOfDart G d₁)[j₁ * k]'hj₁)
        ((walkOfDart G d₂)[j₂ * k]'hj₂) := hadj
    by_cases hbr1 : isBranch G B ((walkOfDart G d₁)[j₁ * k]'hj₁)
    · by_cases hbr2 : isBranch G B ((walkOfDart G d₂)[j₂ * k]'hj₂)
      · exact no_adj_branch_branch hk hG hB hBk hnotreg hbr1 hbr2 h_ind
      · have hnd₂ := (walkOfDart_props hk hG hB hBk hnotreg hd₂).1
        have hch₂ := (walkOfDart_props hk hG hB hBk hnotreg hd₂).2.1
        have hl₂ := (walkOfDart_props hk hG hB hBk hnotreg hd₂).2.2.1
        have hP₂_ne : walkOfDart G d₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have h0_br2 : isBranch G B ((walkOfDart G d₂)[0]'(by omega)) := by
          have h0q := (walkOfDart_props hk hG hB hBk hnotreg hd₂).2.2.2.1
          have := List.getElem?_eq_getElem (by omega : 0 < (walkOfDart G d₂).length)
          rw [h0q] at this; rw [Option.some.inj this.symm]
          exact ((isDart_iff G B d₂).mp hd₂).1
        have hL_br2 : isBranch G B
            ((walkOfDart G d₂)[(walkOfDart G d₂).length - 1]'(by omega)) := by
          rw [← List.getLast_eq_getElem hP₂_ne]
          exact (walkOfDart_props hk hG hB hBk hnotreg hd₂).2.2.2.2.2.1 hP₂_ne
        have hj₂_pos : 0 < j₂ * k := by
          by_contra h0; have : j₂ * k = 0 := by omega
          apply hbr2; convert h0_br2 using 2
        have hj₂_lt : j₂ * k + 1 < (walkOfDart G d₂).length := by
          by_contra hge
          have : j₂ * k = (walkOfDart G d₂).length - 1 := by omega
          apply hbr2; convert hL_br2 using 2
        obtain ⟨p₂, _, hp₂⟩ := walkOfDart_len_ge_add_one hk hG hB hBk hnotreg hd₂
        have hadj_m : (G.induce B).Adj ((walkOfDart G d₂)[j₂ * k]'hj₂)
            ((walkOfDart G d₂)[j₂ * k - 1]'(by omega)) :=
          adjChain_getElem_symm hch₂ (by omega) hj₂ (by omega)
        have hadj_p : (G.induce B).Adj ((walkOfDart G d₂)[j₂ * k]'hj₂)
            ((walkOfDart G d₂)[j₂ * k + 1]'hj₂_lt) :=
          adjChain_getElem hch₂ hj₂ hj₂_lt rfl
        have hne_mp : (walkOfDart G d₂)[j₂ * k - 1]'(by omega) ≠
            (walkOfDart G d₂)[j₂ * k + 1]'hj₂_lt := fun h ↦ by
          have := hnd₂.getElem_inj_iff.mp h; omega
        have hj₂_1 : 1 ≤ j₂ := by
          by_contra h0; have : j₂ = 0 := by omega
          rw [this, zero_mul] at hj₂_pos; omega
        have hj₂_lt_p : j₂ < p₂ := by
          have h1 : j₂ * k < p₂ * k := by rw [← hp₂]; omega
          exact (Nat.mul_lt_mul_right (by omega)).mp h1
        rcases degree_two_neighbors hvc hbr2 hadj_m hadj_p hne_mp h_ind.symm with h | h
        · let s' : Seg G k B :=
            { d := d₂, hd := hd₂, j := j₂ - 1
              hj := by
                rw [Nat.sub_add_cancel hj₂_1, hp₂]
                exact Nat.mul_le_mul_right k hj₂_lt_p.le }
          let e' : E(H₀) := ⟨Quotient.mk segSetoid s', Set.mem_univ _⟩
          have hmul : (j₂ - 1) * k + k = j₂ * k := by
            calc (j₂ - 1) * k + k = (j₂ - 1 + 1) * k := by rw [Nat.add_mul, one_mul]
              _ = j₂ * k := by rw [Nat.sub_add_cancel hj₂_1]
          have hu_piece : ((walkOfDart G d₁)[j₁ * k]'hj₁).1 ∈ pieces e' := by
            have hmem_s' : ((walkOfDart G d₁)[j₁ * k]'hj₁).1 ∈ piecesSet s' := by
              refine ⟨k - 2, by omega, ?_⟩
              have heq_u : ((walkOfDart G d₁)[j₁ * k]'hj₁).1 =
                  ((walkOfDart G d₂)[j₂ * k - 1]'(by omega)).1 := congrArg Subtype.val h
              rw [heq_u]; congr 2; dsimp [s']; omega
            have h_out : piecesSet e'.1.out = piecesSet s' := by
              rw [← hpieces_out]; rfl
            rw [hpieces_out, h_out]; exact hmem_s'
          exact (hpieces_sub e' hu_piece).2 ⟨d₁, hd₁, j₁, hj₁, rfl⟩
        · let s' : Seg G k B :=
            { d := d₂, hd := hd₂, j := j₂
              hj := by rw [hp₂]; exact Nat.mul_le_mul_right k hj₂_lt_p }
          let e' : E(H₀) := ⟨Quotient.mk segSetoid s', Set.mem_univ _⟩
          have hu_piece : ((walkOfDart G d₁)[j₁ * k]'hj₁).1 ∈ pieces e' := by
            have hmem_s' : ((walkOfDart G d₁)[j₁ * k]'hj₁).1 ∈ piecesSet s' := by
              refine ⟨0, by omega, ?_⟩
              have heq_u : ((walkOfDart G d₁)[j₁ * k]'hj₁).1 =
                  ((walkOfDart G d₂)[j₂ * k + 1]'hj₂_lt).1 := congrArg Subtype.val h
              rw [heq_u]
            have h_out : piecesSet e'.1.out = piecesSet s' := by
              rw [← hpieces_out]; rfl
            rw [hpieces_out, h_out]; exact hmem_s'
          exact (hpieces_sub e' hu_piece).2 ⟨d₁, hd₁, j₁, hj₁, rfl⟩
    · have hnd₁ := (walkOfDart_props hk hG hB hBk hnotreg hd₁).1
      have hch₁ := (walkOfDart_props hk hG hB hBk hnotreg hd₁).2.1
      have hl₁ := (walkOfDart_props hk hG hB hBk hnotreg hd₁).2.2.1
      have hP₁_ne : walkOfDart G d₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h0_br1 : isBranch G B ((walkOfDart G d₁)[0]'(by omega)) := by
        have h0q := (walkOfDart_props hk hG hB hBk hnotreg hd₁).2.2.2.1
        have := List.getElem?_eq_getElem (by omega : 0 < (walkOfDart G d₁).length)
        rw [h0q] at this; rw [Option.some.inj this.symm]
        exact ((isDart_iff G B d₁).mp hd₁).1
      have hL_br1 : isBranch G B
          ((walkOfDart G d₁)[(walkOfDart G d₁).length - 1]'(by omega)) := by
        rw [← List.getLast_eq_getElem hP₁_ne]
        exact (walkOfDart_props hk hG hB hBk hnotreg hd₁).2.2.2.2.2.1 hP₁_ne
      have hj₁_pos : 0 < j₁ * k := by
        by_contra h0; have : j₁ * k = 0 := by omega
        apply hbr1; convert h0_br1 using 2
      have hj₁_lt : j₁ * k + 1 < (walkOfDart G d₁).length := by
        by_contra hge
        have : j₁ * k = (walkOfDart G d₁).length - 1 := by omega
        apply hbr1; convert hL_br1 using 2
      obtain ⟨p₁, _, hp₁⟩ := walkOfDart_len_ge_add_one hk hG hB hBk hnotreg hd₁
      have hadj_m : (G.induce B).Adj ((walkOfDart G d₁)[j₁ * k]'hj₁)
          ((walkOfDart G d₁)[j₁ * k - 1]'(by omega)) :=
        adjChain_getElem_symm hch₁ (by omega) hj₁ (by omega)
      have hadj_p : (G.induce B).Adj ((walkOfDart G d₁)[j₁ * k]'hj₁)
          ((walkOfDart G d₁)[j₁ * k + 1]'hj₁_lt) :=
        adjChain_getElem hch₁ hj₁ hj₁_lt rfl
      have hne_mp : (walkOfDart G d₁)[j₁ * k - 1]'(by omega) ≠
          (walkOfDart G d₁)[j₁ * k + 1]'hj₁_lt := fun h ↦ by
        have := hnd₁.getElem_inj_iff.mp h; omega
      have hj₁_1 : 1 ≤ j₁ := by
        by_contra h0; have : j₁ = 0 := by omega
        rw [this, zero_mul] at hj₁_pos; omega
      have hj₁_lt_p : j₁ < p₁ := by
        have h1 : j₁ * k < p₁ * k := by rw [← hp₁]; omega
        exact (Nat.mul_lt_mul_right (by omega)).mp h1
      rcases degree_two_neighbors hvc hbr1 hadj_m hadj_p hne_mp h_ind with h | h
      · let s' : Seg G k B :=
          { d := d₁, hd := hd₁, j := j₁ - 1
            hj := by rw [Nat.sub_add_cancel hj₁_1, hp₁]; exact Nat.mul_le_mul_right k hj₁_lt_p.le }
        let e' : E(H₀) := ⟨Quotient.mk segSetoid s', Set.mem_univ _⟩
        have hmul : (j₁ - 1) * k + k = j₁ * k := by
          calc (j₁ - 1) * k + k = (j₁ - 1 + 1) * k := by rw [Nat.add_mul, one_mul]
            _ = j₁ * k := by rw [Nat.sub_add_cancel hj₁_1]
        have hv_piece : ((walkOfDart G d₂)[j₂ * k]'hj₂).1 ∈ pieces e' := by
          have hmem_s' : ((walkOfDart G d₂)[j₂ * k]'hj₂).1 ∈ piecesSet s' := by
            refine ⟨k - 2, by omega, ?_⟩
            have heq_v : ((walkOfDart G d₂)[j₂ * k]'hj₂).1 =
                ((walkOfDart G d₁)[j₁ * k - 1]'(by omega)).1 := congrArg Subtype.val h
            rw [heq_v]; congr 2; dsimp [s']; omega
          have h_out : piecesSet e'.1.out = piecesSet s' := by
            rw [← hpieces_out]; rfl
          rw [hpieces_out, h_out]; exact hmem_s'
        exact (hpieces_sub e' hv_piece).2 ⟨d₂, hd₂, j₂, hj₂, rfl⟩
      · let s' : Seg G k B :=
          { d := d₁, hd := hd₁, j := j₁
            hj := by rw [hp₁]; exact Nat.mul_le_mul_right k hj₁_lt_p }
        let e' : E(H₀) := ⟨Quotient.mk segSetoid s', Set.mem_univ _⟩
        have hv_piece : ((walkOfDart G d₂)[j₂ * k]'hj₂).1 ∈ pieces e' := by
          have hmem_s' : ((walkOfDart G d₂)[j₂ * k]'hj₂).1 ∈ piecesSet s' := by
            refine ⟨0, by omega, ?_⟩
            have heq_v : ((walkOfDart G d₂)[j₂ * k]'hj₂).1 =
                ((walkOfDart G d₁)[j₁ * k + 1]'hj₁_lt).1 := congrArg Subtype.val h
            rw [heq_v]
          have h_out : piecesSet e'.1.out = piecesSet s' := by
            rw [← hpieces_out]; rfl
          rw [hpieces_out, h_out]; exact hmem_s'
        exact (hpieces_sub e' hv_piece).2 ⟨d₂, hd₂, j₂, hj₂, rfl⟩
  have hno_P_adj : ∀ e₁ e₂ : E(H₀), e₁ ≠ e₂ →
      ∀ z₁ ∈ pieces e₁, ∀ z₂ ∈ pieces e₂, ¬ G.Adj z₁ z₂ := by
    intro e₁ e₂ hne z₁ hz₁ z₂ hz₂ hadj
    rw [hpieces_out] at hz₁
    obtain ⟨t₁, ht₁, rfl⟩ := hz₁
    set s₁ := e₁.1.out
    have hch₁ := (walkOfDart_props hk hG hB hBk hnotreg s₁.hd).2.1
    have hnd₁ := (walkOfDart_props hk hG hB hBk hnotreg s₁.hd).1
    have hnob₁ := (walkOfDart_props hk hG hB hBk hnotreg s₁.hd).2.2.2.2.2.2
    have hlt₁ : s₁.j * k + 1 + t₁ + 1 < (walkOfDart G s₁.d).length := by
      have := s₁.hj; rw [Nat.add_mul, one_mul] at this; omega
    have hz₂B : z₂ ∈ B := (hpieces_sub e₂ hz₂).1
    have h_ind : (G.induce B).Adj
        ((walkOfDart G s₁.d)[s₁.j * k + 1 + t₁]'(seg_piece_lt_len s₁ ht₁)) ⟨z₂, hz₂B⟩ := hadj
    have hnob_t := hnob₁ (s₁.j * k + 1 + t₁) (seg_piece_lt_len s₁ ht₁) (by omega) hlt₁
    have hadj_m : (G.induce B).Adj
        ((walkOfDart G s₁.d)[s₁.j * k + 1 + t₁]'(seg_piece_lt_len s₁ ht₁))
        ((walkOfDart G s₁.d)[s₁.j * k + t₁]'(by omega)) :=
      adjChain_getElem_symm hch₁ (by omega) (seg_piece_lt_len s₁ ht₁) (by omega)
    have hadj_p : (G.induce B).Adj
        ((walkOfDart G s₁.d)[s₁.j * k + 1 + t₁]'(seg_piece_lt_len s₁ ht₁))
        ((walkOfDart G s₁.d)[s₁.j * k + 1 + t₁ + 1]'hlt₁) :=
      adjChain_getElem hch₁ (seg_piece_lt_len s₁ ht₁) hlt₁ rfl
    have hne_mp : (walkOfDart G s₁.d)[s₁.j * k + t₁]'(by omega) ≠
        (walkOfDart G s₁.d)[s₁.j * k + 1 + t₁ + 1]'hlt₁ := fun h ↦ by
      have := hnd₁.getElem_inj_iff.mp h; omega
    rcases degree_two_neighbors hvc hnob_t hadj_m hadj_p hne_mp h_ind with h | h
    · have hz₂_eq : z₂ = ((walkOfDart G s₁.d)[s₁.j * k + t₁]'(by omega)).1 :=
        congrArg Subtype.val h
      by_cases ht0 : t₁ = 0
      · subst ht0
        have hz₂_VH : z₂ ∈ V(H₀) := by
          refine ⟨s₁.d, s₁.hd, s₁.j, seg_j_lt_len hk s₁, ?_⟩
          rw [hz₂_eq]; rfl
        exact (hpieces_sub e₂ hz₂).2 hz₂_VH
      · have hz₂_e₁ : z₂ ∈ pieces e₁ := by
          rw [hpieces_out]
          refine ⟨t₁ - 1, by omega, ?_⟩
          rw [hz₂_eq]; congr 2; dsimp only [s₁]; omega
        exact (hpieces_disj hne).le_bot ⟨hz₂_e₁, hz₂⟩
    · have hz₂_eq : z₂ = ((walkOfDart G s₁.d)[s₁.j * k + 1 + t₁ + 1]'hlt₁).1 :=
        congrArg Subtype.val h
      by_cases htk : t₁ = k - 2
      · subst htk
        have hz₂_VH : z₂ ∈ V(H₀) := by
          refine ⟨s₁.d, s₁.hd, s₁.j + 1, seg_succ_lt_len hk s₁, ?_⟩
          rw [hz₂_eq]; congr 2; rw [Nat.add_mul, one_mul]; omega
        exact (hpieces_sub e₂ hz₂).2 hz₂_VH
      · have hz₂_e₁ : z₂ ∈ pieces e₁ := by
          rw [hpieces_out]
          refine ⟨t₁ + 1, by omega, ?_⟩
          rw [hz₂_eq]; congr 2
        exact (hpieces_disj hne).le_bot ⟨hz₂_e₁, hz₂⟩
  have hsub₀ : IsSub G B k H₀ :=
    (isSub_def G B k H₀).mpr ⟨hk, hVH_sub, pieces, ep, att, hpieces_sub, hpieces_card,
      hpieces_path, hpieces_disj, hpieces_union, hlinks, hadj_V_piece, hno_V_adj, hno_P_adj⟩
  obtain ⟨H, hsub, hVeq, _, _⟩ := hsub₀.exists_edgeType_self
  refine ⟨H, hsub, fun x hx ↦ ?_⟩
  rw [hVeq]
  obtain ⟨hxB, hbr⟩ := isBranch_of_mem_cutVerticesIn hB hx
  obtain ⟨d, hd, hdx⟩ := branch_has_dart hvc hbr
  have hl2 := (walkOfDart_props hk hG hB hBk hnotreg hd).2.2.1
  have h0q := (walkOfDart_props hk hG hB hBk hnotreg hd).2.2.2.1
  refine ⟨d, hd, 0, by omega, ?_⟩
  have := List.getElem?_eq_getElem (by omega : 0 < (walkOfDart G d).length)
  rw [h0q] at this
  have h0_val : ((walkOfDart G d)[0]'(by omega)).1 = d.1.1 :=
    congrArg Subtype.val (Option.some.inj this).symm
  rw [hdx] at h0_val
  have h0_idx : ((walkOfDart G d)[0 * k]'(by omega)).1 = ((walkOfDart G d)[0]'(by omega)).1 := by
    simp only [Nat.zero_mul]
  exact h0_val.symm.trans h0_idx.symm

/-! ### Full Necessity Theorem ($\mathcal{J}_k \subseteq \mathcal{H}_k$) -/

/-- **Necessity direction of the König-Egerváry theorem for $k$-trees** (Section 3,
$\mathcal{J}_k \subseteq \mathcal{H}_k$): every finite graph `G` in $\mathcal{J}_k$ ($k \ge 3$)
belongs to the structural class $\mathcal{H}_k$. -/
theorem necessity_inClassH_of_inClassJ {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) : InClassH G k := by
  rw [inClassH_def]
  intro B hB
  rcases claim1_ncard_le_or_two_mul_le (by omega) hG hB.isVertexConnected_two with hle | h2k
  · rcases claim3_of_ncard_le hk hG hB hle with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    have hBk : k < B.ncard := by omega
    by_cases hreg : ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
        (G.induce B).degree v = 2
    · exact necessity_large_block_two_reg hk hG hB hBk h2k hreg
    · exact necessity_large_block_not_two_reg hk hG hB hBk hreg

end

end Papers.arxiv_2611_11207
