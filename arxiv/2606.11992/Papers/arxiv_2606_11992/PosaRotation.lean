module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.Defs
public import Papers.arxiv_2606_11992.TwoFactors

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Bipartite Pósa Rotation-Extension

This module formalizes the bipartite Pósa rotation lemma in Section 3.4 of arXiv:2606.11992v1
(*On the hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):

1. **Invariants of Pósa rotations**: Preservation of path simplicity, vertex support, and path
   length under `ReachableByPosaRotations`, and construction of a single Pósa rotation from a
   non-path chord.
2. **Bipartite Pósa rotation lemma** (Lemma 3.12, including Claim 3.13 and
   Claim 3.14 `N_R(X) ⊆ X'`): In a connected
   non-Hamiltonian `(α n, 2)`-expander `R ≤ G`, any balanced strongly maximal path `P` yields more
   than `α n` vertices `x ∈ A` (or `B`), each paired with more than `α n` non-adjacent vertices
   `y ∈ B` (or `A`) connected by a strongly maximal path `Q` on `V(P)`.

## Main declarations

* `Papers.«arxiv-2606.11992».ReachableByPosaRotations.isPath`,
  `Papers.«arxiv-2606.11992».ReachableByPosaRotations.support_toFinset`,
  `Papers.«arxiv-2606.11992».ReachableByPosaRotations.length_eq`,
  `Papers.«arxiv-2606.11992».ReachableByPosaRotations.trans`: invariants of two-sided Pósa
  rotations.
* `Papers.«arxiv-2606.11992».IsStronglyMaximalPath.of_reachable`,
  `Papers.«arxiv-2606.11992».IsStronglyMaximalPath.reverse`: transfer of strong maximality
  under two-sided Pósa rotations.
* `Papers.«arxiv-2606.11992».bipartite_posa_rotation_left`,
  `Papers.«arxiv-2606.11992».bipartite_posa_rotation_right`: Lemma 3.12.

## Source correspondence

* `arxiv__1_.tex` (Section 3.4, lines 624–675).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Finset SimpleGraph

section PosaBasics

variable {V : Type*} [DecidableEq V]

/-- Every path obtained by a sequence of two-sided Pósa rotations is a simple path. -/
theorem ReachableByPosaRotations.isPath {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    {P : G.Walk u₁ v₁} {Q : G.Walk u₂ v₂} (h : ReachableByPosaRotations G P Q) : Q.IsPath := by
  induction h with
  | refl _ hP => exact hP
  | rev _ ih => exact ih.reverse
  | step _ hrot _ => exact hrot.2.1

/-- Every path obtained by two-sided Pósa rotations has the same vertex support as `P`. -/
theorem ReachableByPosaRotations.support_toFinset {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    {P : G.Walk u₁ v₁} {Q : G.Walk u₂ v₂} (h : ReachableByPosaRotations G P Q) :
    Q.support.toFinset = P.support.toFinset := by
  induction h with
  | refl _ _ => rfl
  | rev _ ih => rw [Walk.support_reverse, List.toFinset_reverse, ih]
  | step _ hrot ih => exact hrot.2.2.1.trans ih

/-- Every path obtained by two-sided Pósa rotations has the same length as `P`. -/
theorem ReachableByPosaRotations.length_eq {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    {P : G.Walk u₁ v₁} {Q : G.Walk u₂ v₂} (h : ReachableByPosaRotations G P Q) :
    Q.length = P.length := by
  have hP : P.IsPath := by
    induction h with
    | refl _ hP => exact hP
    | rev _ ih => exact ih
    | step _ _ ih => exact ih
  have hQ : Q.IsPath := h.isPath
  have hsupp : #Q.support.toFinset = #P.support.toFinset := by rw [h.support_toFinset]
  rw [List.toFinset_card_of_nodup hQ.support_nodup, List.toFinset_card_of_nodup hP.support_nodup,
    Walk.length_support, Walk.length_support] at hsupp
  omega

/-- Transitivity of `ReachableByPosaRotations`. -/
theorem ReachableByPosaRotations.trans {G : SimpleGraph V} {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    {P₁ : G.Walk u₁ v₁} {P₂ : G.Walk u₂ v₂} {P₃ : G.Walk u₃ v₃}
    (h₁₂ : ReachableByPosaRotations G P₁ P₂) (h₂₃ : ReachableByPosaRotations G P₂ P₃) :
    ReachableByPosaRotations G P₁ P₃ := by
  induction h₂₃ with
  | refl _ _ => exact h₁₂
  | rev _ ih => exact ReachableByPosaRotations.rev (ih h₁₂)
  | step _ hrot ih => exact ReachableByPosaRotations.step (ih h₁₂) hrot

/-- Two-sided Pósa-rotation reachability preserves strong maximality. -/
theorem IsStronglyMaximalPath.of_reachable {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    {P : G.Walk u₁ v₁} {Q : G.Walk u₂ v₂}
    (hP : IsStronglyMaximalPath G P) (hPQ : ReachableByPosaRotations G P Q) :
    IsStronglyMaximalPath G Q := by
  refine ⟨hPQ.isPath, ?_, ?_⟩
  · intro x C hC hCeq
    exact hP.2.1 x C hC (hCeq.trans hPQ.support_toFinset)
  · intro a b R hQR z hz
    rw [hPQ.support_toFinset] at hz
    exact hP.2.2 a b R (hPQ.trans hQR) z hz

/-- Reversal preserves strong maximality. -/
theorem IsStronglyMaximalPath.reverse {G : SimpleGraph V} {u v : V}
    {P : G.Walk u v} (hP : IsStronglyMaximalPath G P) :
    IsStronglyMaximalPath G P.reverse :=
  hP.of_reachable (.rev (.refl P hP.1))

/-- Performing one Pósa rotation at an internal vertex `y ∈ P.support` (`y ≠ u`) when `G.Adj v y`
and `s(v, y) ∉ P.edges`. -/
theorem exists_posaRotation_of_adj {G : SimpleGraph V} {u v y : V}
    {P : G.Walk u v} (hP : P.IsPath) (hy : y ∈ P.support) (hyu : y ≠ u)
    (hadj : G.Adj v y) (hnot_edge : s(v, y) ∉ P.edges) :
    ∃ (z : V) (Q : G.Walk u z),
      IsPosaRotation G P Q ∧ s(y, z) ∈ P.edges ∧
      (∀ e ∈ P.edges, e ∈ Q.edges ∨ e = s(y, z)) := by
  have hyv : y ≠ v := hadj.ne.symm
  let P₁ : G.Walk u y := P.takeUntil y hy
  let P₂ : G.Walk y v := P.dropUntil y hy
  have hspec : P₁.append P₂ = P := P.take_spec hy
  have hP₁ : P₁.IsPath := hP.takeUntil hy
  have hP₂ : P₂.IsPath := hP.dropUntil hy
  cases hP₂_eq : P₂ with
  | nil =>
    exact absurd rfl hyv
  | @cons _ z _ hadj_yz P₃ =>
    have hP₃ : P₃.IsPath := by
      rw [hP₂_eq] at hP₂
      exact hP₂.of_cons
    have hzv : z ≠ v := by
      rintro rfl
      apply hnot_edge
      rw [← hspec, hP₂_eq, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inl Sym2.eq_swap)
    let Q : G.Walk u z := P₁.append (Walk.cons hadj.symm P₃.reverse)
    have hP_edges : P.edges = P₁.edges ++ s(y, z) :: P₃.edges := by
      rw [← hspec, hP₂_eq, Walk.edges_append, Walk.edges_cons]
    have hQ_edges : Q.edges = P₁.edges ++ s(v, y) :: P₃.edges.reverse := by
      simp [Q, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, Sym2.eq_swap]
    have hP_supp : P.support = P₁.support.dropLast ++ y :: P₃.support := by
      rw [← hspec, hP₂_eq, Walk.support_append_eq_support_dropLast_append, Walk.support_cons]
    have hQ_supp : Q.support = P₁.support.dropLast ++ y :: P₃.support.reverse := by
      simp [Q, Walk.support_append_eq_support_dropLast_append, Walk.support_cons,
        Walk.support_reverse]
    have hsupp_eq : Q.support.toFinset = P.support.toFinset := by
      ext w
      simp [hQ_supp, hP_supp]
    have hQ_path : Q.IsPath := by
      rw [Walk.isPath_def Q, hQ_supp, List.nodup_append]
      have hnodup_P := List.nodup_append.mp (hP_supp ▸ hP.support_nodup)
      have hnodup_tail := List.nodup_cons.mp hnodup_P.2.1
      refine ⟨hnodup_P.1, List.nodup_cons.mpr ⟨?_, List.nodup_reverse.mpr hnodup_tail.2⟩, ?_⟩
      · simpa using hnodup_tail.1
      · intro a ha b hb
        have hb' : b ∈ y :: P₃.support := by simpa using hb
        exact hnodup_P.2.2 a ha b hb'
    refine ⟨z, Q, ⟨hP, hQ_path, hsupp_eq, P₁.length, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · have hlen_P : P.length = P₁.length + (1 + P₃.length) := by
        rw [← hspec, hP₂_eq, Walk.length_append, Walk.length_cons]
        omega
      have hP₃_pos : 1 ≤ P₃.length := by
        cases hP₃_eq : P₃ with
        | nil => exact absurd rfl hzv
        | cons _ _ => simp
      omega
    · rw [Walk.getVert_length_takeUntil hy]
      exact hadj
    · have hget : P.getVert (P₁.length + 1) = (P₁.append P₂).getVert (P₁.length + 1) := by
        rw [hspec]
      simp [hget, Walk.getVert_append, hP₂_eq]
    · intro e he
      rw [hQ_edges, List.mem_append, List.mem_cons, List.mem_reverse] at he
      rw [Walk.getVert_length_takeUntil hy, hP_edges, List.mem_append, List.mem_cons]
      rcases he with h1 | rfl | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr (Or.inr h3))
    · rw [hP_edges, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inl rfl)
    · intro e he
      rw [hP_edges, List.mem_append, List.mem_cons] at he
      rw [hQ_edges, List.mem_append, List.mem_cons, List.mem_reverse]
      rcases he with h1 | rfl | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr (Or.inr h3))

end PosaBasics

section BipartitePosa

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetry of `IsBipartiteExpander` upon swapping parts `(A, B)`. -/
theorem IsBipartiteExpander.symm {H : SimpleGraph V} {A B : Finset V} {α : ℝ} {n : ℕ}
    (h : IsBipartiteExpander H A B α n) : IsBipartiteExpander H B A α n :=
  ⟨h.2, h.1⟩

/-- Along a walk in a bipartite graph with parts `(A, B)`, vertices at even distance from a vertex
in `B` lie in `B` and vertices at odd distance lie in `A`. -/
theorem walk_getVert_bipartite_parity {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) {u v : V} (P : G.Walk u v) (huB : u ∈ B) :
    ∀ k ≤ P.length, (Even k → P.getVert k ∈ B) ∧ (Odd k → P.getVert k ∈ A) := by
  intro k hk
  induction k with
  | zero =>
    rw [Walk.getVert_zero]
    exact ⟨fun _ ↦ huB, fun h ↦ by simp at h⟩
  | succ m ih =>
    have hm : m < P.length := by omega
    have hadj : G.Adj (P.getVert m) (P.getVert (m + 1)) := P.adj_getVert_succ hm
    obtain ⟨ih_even, ih_odd⟩ := ih (by omega)
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have hm_odd : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      exact hbal.mem_right_of_adj_left (ih_odd hm_odd) hadj
    · have hm_even : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      exact hbal.mem_left_of_adj_right (ih_even hm_even) hadj.symm

/-- A balanced path in a balanced bipartite graph has odd length and endpoints on opposite sides. -/
theorem balanced_path_odd_length_and_opposite_sides {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) {u v : V} {P : G.Walk u v}
    (hP : P.IsPath) (hP_bal : #(P.support.toFinset ∩ A) = #(P.support.toFinset ∩ B)) :
    Odd P.length ∧ ((u ∈ B ∧ v ∈ A) ∨ (u ∈ A ∧ v ∈ B)) := by
  have hpart : P.support.toFinset ∩ A ∪ P.support.toFinset ∩ B = P.support.toFinset := by
    rw [← Finset.inter_union_distrib_left, hbal.2.1, Finset.inter_univ]
  have hdisj : Disjoint (P.support.toFinset ∩ A) (P.support.toFinset ∩ B) :=
    (Finset.disjoint_coe.mp hbal.1.disjoint).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hcard : P.length + 1 = 2 * #(P.support.toFinset ∩ A) := by
    conv_lhs =>
      rw [← Walk.length_support, ← List.toFinset_card_of_nodup hP.support_nodup, ← hpart,
        Finset.card_union_of_disjoint hdisj, hP_bal]
    omega
  have hodd : Odd P.length := ⟨#(P.support.toFinset ∩ A) - 1, by omega⟩
  refine ⟨hodd, ?_⟩
  have hu_all : u ∈ A ∨ u ∈ B := by
    have : u ∈ A ∪ B := by rw [hbal.2.1]; exact Finset.mem_univ u
    exact Finset.mem_union.mp this
  rcases hu_all with huA | huB
  · refine Or.inr ⟨huA, ?_⟩
    rw [← P.getVert_length]
    exact (walk_getVert_bipartite_parity hbal.symm P huA P.length le_rfl).2 hodd
  · refine Or.inl ⟨huB, ?_⟩
    rw [← P.getVert_length]
    exact (walk_getVert_bipartite_parity hbal P huB P.length le_rfl).2 hodd

/-- Paths reachable from `P` via Pósa rotations keeping initial vertex `u` fixed. -/
private inductive FixedStartPosa (G : SimpleGraph V) (u : V) :
    ∀ {v w : V}, G.Walk u v → G.Walk u w → Prop
  | refl {v : V} (P : G.Walk u v) (hP : P.IsPath) : FixedStartPosa G u P P
  | step {v₁ v₂ v₃ : V} {P₁ : G.Walk u v₁} {P₂ : G.Walk u v₂} {P₃ : G.Walk u v₃} :
      FixedStartPosa G u P₁ P₂ → IsPosaRotation G P₂ P₃ → FixedStartPosa G u P₁ P₃

omit [Fintype V] in
private lemma FixedStartPosa.to_reachable {G : SimpleGraph V} {u v w : V}
    {P : G.Walk u v} {Q : G.Walk u w} (h : FixedStartPosa G u P Q) :
    ReachableByPosaRotations G P Q := by
  induction h with
  | refl P hP => exact .refl P hP
  | step _ hrot ih => exact .step ih hrot

/-- **One-sided core of Lemma 3.12**:
Starting from a strongly maximal path `P₀ : R.Walk u₀ w₀` with `u₀ ∈ B` and `w₀ ∈ A` in an
`(α n, 2)`-expander `R ≤ G`, the set `X ⊆ A` of endpoints reachable via Pósa rotations has size
strictly greater than `α n`. -/
theorem card_posa_endpoints_gt {G R : SimpleGraph V} {A B : Finset V} {α : ℝ} {n : ℕ}
    (hRG : R ≤ G) (hbal : IsBalancedBipartite G A B n)
    (hexp : IsBipartiteExpander R A B α n)
    {u₀ w₀ : V} {P₀ : R.Walk u₀ w₀} (hu₀B : u₀ ∈ B) (hw₀A : w₀ ∈ A)
    (hP₀_max : IsStronglyMaximalPath R P₀) :
    α * (n : ℝ) <
      (#((by
        classical
        exact A.filter fun x ↦ ∃ (Q : R.Walk u₀ x), ReachableByPosaRotations R P₀ Q) : Finset V) :
        ℝ) := by
  classical
  have hbalR : IsBalancedBipartite R A B n :=
    ⟨⟨hbal.1.disjoint, fun {_ _} hadj ↦ hbal.1.mem_of_adj (hRG hadj)⟩, hbal.2⟩
  let X : Finset V := A.filter fun x ↦ ∃ (Q : R.Walk u₀ x), FixedStartPosa R u₀ P₀ Q
  let X' : Finset V := B.filter fun b ↦ ∃ x ∈ X, s(x, b) ∈ P₀.edges
  have hw₀X : w₀ ∈ X :=
    Finset.mem_filter.mpr ⟨hw₀A, ⟨P₀, FixedStartPosa.refl P₀ hP₀_max.1⟩⟩
  have hX_pos : 1 ≤ #X := Finset.card_pos.mpr ⟨w₀, hw₀X⟩
  -- Claim 3.13: every newly created edge has its `B`-endpoint in `X'`.
  have hstep : ∀ {v₂ v₃ : V} {Q₂ : R.Walk u₀ v₂} {Q₃ : R.Walk u₀ v₃},
      FixedStartPosa R u₀ P₀ Q₂ → IsPosaRotation R Q₂ Q₃ →
      (∀ a ∈ A, ∀ b ∈ B, s(a, b) ∈ Q₂.edges → s(a, b) ∉ P₀.edges → b ∈ X') →
      ∀ a ∈ A, ∀ b ∈ B, s(a, b) ∈ Q₃.edges → s(a, b) ∉ P₀.edges → b ∈ X' := by
    intro v₂ v₃ Q₂ Q₃ h₁₂ hrot ih
    have ⟨_, _, _, i, hi, hadj_v₂y, hv₃, hedges⟩ := hrot
    set y := Q₂.getVert i
    have hv₂A : v₂ ∈ A := by
      have hlen_odd : Odd Q₂.length := by
        rw [h₁₂.to_reachable.length_eq]
        have hP₀_len_odd : Odd P₀.length := by
          by_contra hnot_odd
          rw [Nat.not_odd_iff_even] at hnot_odd
          have hw₀B : w₀ ∈ B := by
            rw [← P₀.getVert_length]
            exact (walk_getVert_bipartite_parity hbalR P₀ hu₀B P₀.length le_rfl).1 hnot_odd
          exact Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbalR.1.disjoint) hw₀A hw₀B
        exact hP₀_len_odd
      rw [← Q₂.getVert_length]
      exact (walk_getVert_bipartite_parity hbalR Q₂ hu₀B Q₂.length le_rfl).2 hlen_odd
    have hyB : y ∈ B := hbalR.mem_right_of_adj_left hv₂A hadj_v₂y
    have hv₃A : v₃ ∈ A := by
      rw [hv₃]
      exact hbalR.mem_left_of_adj_right hyB (Q₂.adj_getVert_succ (i := i) (by omega)).symm
    have hv₃X : v₃ ∈ X :=
      Finset.mem_filter.mpr ⟨hv₃A, ⟨Q₃, FixedStartPosa.step h₁₂ hrot⟩⟩
    have hy_adj_v₃ : s(y, v₃) ∈ Q₂.edges := by
      rw [hv₃]
      exact Q₂.mk_mem_edges_iff_exists.mpr ⟨i, by omega, rfl⟩
    have hyX' : y ∈ X' := by
      by_cases hmemP₀ : s(v₃, y) ∈ P₀.edges
      · exact Finset.mem_filter.mpr ⟨hyB, ⟨v₃, hv₃X, hmemP₀⟩⟩
      · exact ih v₃ hv₃A y hyB (Sym2.eq_swap ▸ hy_adj_v₃) hmemP₀
    intro a haA b hbB he hnotP₀
    rcases hedges _ he with hQ₂ | hnew
    · exact ih a haA b hbB hQ₂ hnotP₀
    · rw [Sym2.eq_iff] at hnew
      rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hyX'
      · exact (Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbalR.1.disjoint) haA hyB).elim
  have hinvariant : ∀ {x : V} (Q : R.Walk u₀ x), FixedStartPosa R u₀ P₀ Q →
      ∀ a ∈ A, ∀ b ∈ B, s(a, b) ∈ Q.edges → s(a, b) ∉ P₀.edges → b ∈ X' := by
    intro x Q hPQ
    induction hPQ with
    | refl _ _ =>
      intro a _ b _ he hnot
      exact absurd he hnot
    | step h₁₂ hrot ih =>
      exact hstep h₁₂ hrot (ih hP₀_max hw₀X hX_pos hstep)
  -- Claim 3.14: `N_R(X) ⊆ X'`.
  have hNR_sub : extNeighbors R X ⊆ X' := by
    intro y hy
    rw [mem_extNeighbors_iff] at hy
    obtain ⟨hy_notX, x, hxX, hadj_xy⟩ := hy
    obtain ⟨hxA, Q, hPQ⟩ := Finset.mem_filter.mp hxX
    have hyB : y ∈ B := hbalR.mem_right_of_adj_left hxA hadj_xy
    have hy_in_Q : y ∈ Q.support := by
      by_contra hy_out
      have hy_out_P₀ : y ∉ P₀.support.toFinset := by
        rw [← hPQ.to_reachable.support_toFinset, List.mem_toFinset]
        exact hy_out
      exact hP₀_max.2.2 u₀ x Q hPQ.to_reachable y hy_out_P₀ hadj_xy
    by_cases hxy_Q : s(x, y) ∈ Q.edges
    · by_cases hxy_P₀ : s(x, y) ∈ P₀.edges
      · exact Finset.mem_filter.mpr ⟨hyB, ⟨x, hxX, hxy_P₀⟩⟩
      · exact hinvariant Q hPQ x hxA y hyB hxy_Q hxy_P₀
    · have hy_ne_u₀ : y ≠ u₀ := by
        intro hy_eq
        subst hy_eq
        let C : R.Walk x x := Walk.cons hadj_xy Q
        have hC_cyc : C.IsCycle :=
          (Walk.cons_isCycle_iff Q hadj_xy).mpr ⟨hPQ.to_reachable.isPath, hxy_Q⟩
        have hC_supp : C.support.toFinset = P₀.support.toFinset := by
          rw [← hPQ.to_reachable.support_toFinset]
          ext w
          simp [C, Walk.end_mem_support Q]
        exact hP₀_max.2.1 x C hC_cyc hC_supp
      obtain ⟨z, Q', hrot, hyz_Q, _⟩ :=
        exists_posaRotation_of_adj hPQ.to_reachable.isPath hy_in_Q hy_ne_u₀ hadj_xy hxy_Q
      have hPQ' : FixedStartPosa R u₀ P₀ Q' := FixedStartPosa.step hPQ hrot
      have hzA : z ∈ A := by
        have hlen_odd : Odd Q'.length := by
          rw [hPQ'.to_reachable.length_eq]
          by_contra hnot_odd
          rw [Nat.not_odd_iff_even] at hnot_odd
          have hw₀B : w₀ ∈ B := by
            rw [← P₀.getVert_length]
            exact (walk_getVert_bipartite_parity hbalR P₀ hu₀B P₀.length le_rfl).1 hnot_odd
          exact Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbalR.1.disjoint) hw₀A hw₀B
        rw [← Q'.getVert_length]
        exact (walk_getVert_bipartite_parity hbalR Q' hu₀B Q'.length le_rfl).2 hlen_odd
      have hzX : z ∈ X := Finset.mem_filter.mpr ⟨hzA, ⟨Q', hPQ'⟩⟩
      by_cases hzy_P₀ : s(z, y) ∈ P₀.edges
      · exact Finset.mem_filter.mpr ⟨hyB, ⟨z, hzX, hzy_P₀⟩⟩
      · exact hinvariant Q hPQ z hzA y hyB (Sym2.eq_swap ▸ hyz_Q) hzy_P₀
  -- Bound `#X' ≤ 2 * #X - 1` using path neighbor indices along `P₀`.
  have hX'_card : #X' ≤ 2 * #X - 1 := by
    let idxOf : V → ℕ := fun x ↦
      if hx : x ∈ P₀.support then (P₀.takeUntil x hx).length else 0
    have hidx_spec : ∀ x ∈ X, idxOf x ≤ P₀.length ∧ P₀.getVert (idxOf x) = x ∧ 1 ≤ idxOf x := by
      intro x hxX
      obtain ⟨hxA, Q, hPQ⟩ := Finset.mem_filter.mp hxX
      have hx_in : x ∈ P₀.support := by
        rw [← List.mem_toFinset, ← hPQ.to_reachable.support_toFinset]
        exact List.mem_toFinset.mpr (Walk.end_mem_support Q)
      have hidx_eq : idxOf x = (P₀.takeUntil x hx_in).length := by
        simp [idxOf, hx_in]
      have hget_x : P₀.getVert (idxOf x) = x := by
        rw [hidx_eq, Walk.getVert_length_takeUntil hx_in]
      refine ⟨hidx_eq ▸ P₀.length_takeUntil_le_length hx_in, hget_x, ?_⟩
      by_contra h0
      have hzero : idxOf x = 0 := by omega
      have hget0 : P₀.getVert (idxOf x) = u₀ := by rw [hzero, Walk.getVert_zero]
      rw [hget_x] at hget0
      exact Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbalR.1.disjoint) (hget0 ▸ hxA) hu₀B
    let leftN : Finset V := (X.filter fun x ↦ 1 ≤ idxOf x).image fun x ↦ P₀.getVert (idxOf x - 1)
    let rightN : Finset V :=
      (X.filter fun x ↦ idxOf x + 1 ≤ P₀.length).image fun x ↦ P₀.getVert (idxOf x + 1)
    have hX'_sub : X' ⊆ leftN ∪ rightN := by
      intro b hbX'
      obtain ⟨_, x, hxX, hxb_P₀⟩ := Finset.mem_filter.mp hbX'
      obtain ⟨k, hk, hpair⟩ := P₀.mk_mem_edges_iff_exists.mp hxb_P₀
      obtain ⟨hidx_le, hidx_get, hidx_pos⟩ := hidx_spec x hxX
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
      · have hk_eq : k = idxOf x :=
          hP₀_max.1.getVert_injOn (Set.mem_ofPred.mpr (by omega))
            (Set.mem_ofPred.mpr hidx_le) (hk0.trans hidx_get.symm)
        rw [Finset.mem_union]
        right
        refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, by rw [← hk_eq]; omega⟩, ?_⟩
        rw [← hk_eq, hk1]
      · have hk1_eq : k + 1 = idxOf x :=
          hP₀_max.1.getVert_injOn (Set.mem_ofPred.mpr (by omega))
            (Set.mem_ofPred.mpr hidx_le) (hk1.trans hidx_get.symm)
        rw [Finset.mem_union]
        left
        refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, hidx_pos⟩, ?_⟩
        have hk_sub : idxOf x - 1 = k := by omega
        rw [hk_sub, hk0]
    have hw₀_not_right : w₀ ∉ X.filter fun x ↦ idxOf x + 1 ≤ P₀.length := by
      intro hw₀_mem
      have hle := (Finset.mem_filter.mp hw₀_mem).2
      have hx_in : w₀ ∈ P₀.support := Walk.end_mem_support P₀
      have hidx_w₀ : idxOf w₀ = P₀.length := by
        have heq : idxOf w₀ = (P₀.takeUntil w₀ hx_in).length := by
          simp [idxOf, hx_in]
        exact hP₀_max.1.getVert_injOn
          (Set.mem_ofPred.mpr (heq ▸ P₀.length_takeUntil_le_length hx_in))
          (Set.mem_ofPred.mpr le_rfl)
          ((heq ▸ Walk.getVert_length_takeUntil hx_in).trans P₀.getVert_length.symm)
      omega
    have hright_card : #(X.filter fun x ↦ idxOf x + 1 ≤ P₀.length) ≤ #X - 1 := by
      have hsub : (X.filter fun x ↦ idxOf x + 1 ≤ P₀.length) ⊆ X.erase w₀ := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hx).1⟩
        rintro rfl
        exact hw₀_not_right hx
      exact (Finset.card_le_card hsub).trans (Finset.card_erase_of_mem hw₀X).le
    calc
      #X' ≤ #(leftN ∪ rightN) := Finset.card_le_card hX'_sub
      _ ≤ #leftN + #rightN := Finset.card_union_le _ _
      _ ≤ #(X.filter fun x ↦ 1 ≤ idxOf x) + #(X.filter fun x ↦ idxOf x + 1 ≤ P₀.length) :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ #X + (#X - 1) := Nat.add_le_add (Finset.card_filter_le _ _) hright_card
      _ = 2 * #X - 1 := by omega
  -- Conclude `α * n < #X_reach` from `X ⊆ X_reach` and `(α n, 2)`-expansion of `R`.
  have hX_sub : X ⊆ A.filter fun x ↦ ∃ (Q : R.Walk u₀ x), ReachableByPosaRotations R P₀ Q := by
    intro x hx
    obtain ⟨hxA, Q, hQ⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxA, Q, hQ.to_reachable⟩
  have hX_card : #X ≤ #(A.filter fun x ↦
      ∃ (Q : R.Walk u₀ x), ReachableByPosaRotations R P₀ Q) := Finset.card_le_card hX_sub
  by_contra hle
  push Not at hle
  have hX_le : (#X : ℝ) ≤ α * (n : ℝ) := le_trans (by exact_mod_cast hX_card) hle
  have hexp_X : 2 * #X ≤ #(extNeighbors R X) :=
    hexp.1 X (Finset.filter_subset _ _) hX_le
  have hsub_card : #(extNeighbors R X) ≤ #X' := Finset.card_le_card hNR_sub
  omega

/-- **Lemma 3.12 (`A`-side)**:
In a connected non-Hamiltonian `(α n, 2)`-expander `R ≤ G`, any balanced strongly maximal path `P`
yields a subset `S ⊆ A` of size strictly greater than `α n` such that each `s ∈ S` has a subset
`T_s ⊆ B` of size strictly greater than `α n` with `¬ R.Adj s t` and a strongly maximal path
`Q : R.Walk s t` on `V(P)` for every `t ∈ T_s`. -/
theorem bipartite_posa_rotation_left {G R : SimpleGraph V} {A B : Finset V} {α : ℝ} {n : ℕ}
    (hRG : R ≤ G) (hconn : R.Connected) (hbal : IsBalancedBipartite G A B n)
    (hexp : IsBipartiteExpander R A B α n) (hα : 0 < α) (hn : 2 ≤ n)
    {u v : V} {P : R.Walk u v}
    (hP_bal : #(P.support.toFinset ∩ A) = #(P.support.toFinset ∩ B))
    (hP_max : IsStronglyMaximalPath R P) :
    ∃ (S : Finset V) (T : V → Finset V),
      S ⊆ A ∧ α * (n : ℝ) < (#S : ℝ) ∧
      ∀ s ∈ S, T s ⊆ B ∧ α * (n : ℝ) < (#(T s) : ℝ) ∧
        ∀ t ∈ T s, ¬ R.Adj s t ∧
          ∃ (Q : R.Walk s t), Q.support.toFinset = P.support.toFinset ∧
            IsStronglyMaximalPath R Q := by
  classical
  have hbalR : IsBalancedBipartite R A B n :=
    ⟨⟨hbal.1.disjoint, fun {_ _} hadj ↦ hbal.1.mem_of_adj (hRG hadj)⟩, hbal.2⟩
  have hP_len_ge2 : 2 ≤ P.length := by
    by_contra hlt
    have hcard_lt : #P.support.toFinset < Fintype.card V := by
      have h1 : #P.support.toFinset ≤ P.support.length := List.toFinset_card_le P.support
      have h2 : P.support.length = P.length + 1 := Walk.length_support P
      have h3 : Fintype.card V = 2 * n := hbal.card_eq
      omega
    have hex_out : ∃ z : V, z ∉ P.support.toFinset := by
      by_contra hall
      push Not at hall
      have huniv : P.support.toFinset = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr hall
      rw [huniv, Finset.card_univ] at hcard_lt
      omega
    obtain ⟨z, hz_out⟩ := hex_out
    have hex_edge : ∃ a ∈ P.support.toFinset, ∃ b ∉ P.support.toFinset, R.Adj a b := by
      have hreach : ∀ {w : V} (W : R.Walk w z), w ∈ P.support.toFinset →
          ∃ a ∈ P.support.toFinset, ∃ b ∉ P.support.toFinset, R.Adj a b := by
        intro w W hw
        induction W with
        | nil => exact absurd hw hz_out
        | @cons w y _ hadj W' ih =>
          by_cases hy : y ∈ P.support.toFinset
          · exact ih hz_out hy
          · exact ⟨w, hw, y, hy, hadj⟩
      exact hreach (hconn u z).some (List.mem_toFinset.mpr (Walk.start_mem_support P))
    obtain ⟨a, ha_in, b, hb_out, hadj_ab⟩ := hex_edge
    cases hP_eq : P with
    | nil =>
      have ha_eq : a = u := by simpa [hP_eq] using ha_in
      rcases ha_eq with rfl
      exact hP_max.2.2 a a P (.refl P hP_max.1) b hb_out hadj_ab
    | @cons _ w _ hadj_uw P' =>
      cases hP'_eq : P' with
      | nil =>
        have ha_eq : a = u ∨ a = v := by simpa [hP_eq, hP'_eq] using ha_in
        rcases ha_eq with rfl | rfl
        · exact hP_max.2.2 v a P.reverse (.rev (.refl P hP_max.1)) b hb_out hadj_ab
        · exact hP_max.2.2 u a P (.refl P hP_max.1) b hb_out hadj_ab
      | cons _ _ =>
        rw [hP_eq, hP'_eq, Walk.length_cons, Walk.length_cons] at hlt
        omega
  obtain ⟨_, hsides⟩ :=
    balanced_path_odd_length_and_opposite_sides hbalR hP_max.1 hP_bal
  -- Orient `P` as `P₀ : R.Walk u₀ w₀` with `u₀ ∈ B` and `w₀ ∈ A`.
  have hex_oriented : ∃ (u₀ w₀ : V) (P₀ : R.Walk u₀ w₀),
      u₀ ∈ B ∧ w₀ ∈ A ∧ P₀.support.toFinset = P.support.toFinset ∧ IsStronglyMaximalPath R P₀ := by
    rcases hsides with ⟨huB, hvA⟩ | ⟨huA, hvB⟩
    · exact ⟨u, v, P, huB, hvA, rfl, hP_max⟩
    · have hrev_supp : P.reverse.support.toFinset = P.support.toFinset := by
        rw [Walk.support_reverse, List.toFinset_reverse]
      exact ⟨v, u, P.reverse, hvB, huA, hrev_supp, hP_max.reverse⟩
  obtain ⟨u₀, w₀, P₀, hu₀B, hw₀A, hP₀_supp, hP₀_max⟩ := hex_oriented
  let S : Finset V := A.filter fun s ↦ ∃ (P₁ : R.Walk u₀ s), ReachableByPosaRotations R P₀ P₁
  have hS_gt : α * (n : ℝ) < (#S : ℝ) :=
    card_posa_endpoints_gt hRG hbal hexp hu₀B hw₀A hP₀_max
  have _hS_nonempty : S.Nonempty := Finset.card_pos.mp
    (Nat.cast_pos.mp (lt_trans (mul_pos hα (by exact_mod_cast (by omega : 0 < n))) hS_gt))
  let T : V → Finset V := fun s ↦
    if hs : s ∈ S then
      let P₁ := (Finset.mem_filter.mp hs).2.choose
      B.filter fun t ↦ ∃ (Q : R.Walk s t), ReachableByPosaRotations R P₁.reverse Q
    else ∅
  refine ⟨S, T, Finset.filter_subset _ _, hS_gt, fun s hsS ↦ ?_⟩
  have hsA : s ∈ A := (Finset.mem_filter.mp hsS).1
  let P₁ : R.Walk u₀ s := (Finset.mem_filter.mp hsS).2.choose
  have hP₁_reach : ReachableByPosaRotations R P₀ P₁ := (Finset.mem_filter.mp hsS).2.choose_spec
  have hP₁_rev_supp : P₁.reverse.support.toFinset = P.support.toFinset := by
    rw [Walk.support_reverse, List.toFinset_reverse, hP₁_reach.support_toFinset, hP₀_supp]
  have hP₁_rev_max : IsStronglyMaximalPath R P₁.reverse :=
    hP₀_max.of_reachable (.rev hP₁_reach)
  have hT_eq :
      T s = B.filter fun t ↦ ∃ (Q : R.Walk s t), ReachableByPosaRotations R P₁.reverse Q := by
    dsimp only [T]
    rw [dite_eq_left hsS]
  have hT_gt : α * (n : ℝ) < (#(T s) : ℝ) := by
    rw [hT_eq]
    exact card_posa_endpoints_gt hRG hbal.symm hexp.symm hsA hu₀B hP₁_rev_max
  refine ⟨by rw [hT_eq]; exact Finset.filter_subset _ _, hT_gt, fun t htT ↦ ?_⟩
  rw [hT_eq] at htT
  obtain ⟨_, Q, hQ_reach⟩ := Finset.mem_filter.mp htT
  have hQ_supp : Q.support.toFinset = P.support.toFinset :=
    hQ_reach.support_toFinset.trans hP₁_rev_supp
  have hQ_max : IsStronglyMaximalPath R Q := hP₁_rev_max.of_reachable hQ_reach
  have hnot_adj : ¬ R.Adj s t := by
    intro hadj_st
    have hQ_len : 2 ≤ Q.length := by
      have hcard : #Q.support.toFinset = #P.support.toFinset := by rw [hQ_supp]
      rw [List.toFinset_card_of_nodup hQ_max.1.support_nodup,
        List.toFinset_card_of_nodup hP_max.1.support_nodup,
        Walk.length_support, Walk.length_support] at hcard
      omega
    have hst_not_Q : s(s, t) ∉ Q.edges := by
      intro hmem
      obtain ⟨k, hk, hpair⟩ := Q.mk_mem_edges_iff_exists.mp hmem
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
      · have hk_eq0 : k = 0 :=
          hQ_max.1.getVert_injOn (Set.mem_ofPred.mpr (by omega))
            (Set.mem_ofPred.mpr (Nat.zero_le _)) (hk0.trans Q.getVert_zero.symm)
        have hk1_eq : k + 1 = Q.length :=
          hQ_max.1.getVert_injOn (Set.mem_ofPred.mpr (by omega))
            (Set.mem_ofPred.mpr le_rfl) (hk1.trans Q.getVert_length.symm)
        omega
      · have hk_eq : k = Q.length :=
          hQ_max.1.getVert_injOn (Set.mem_ofPred.mpr (by omega))
            (Set.mem_ofPred.mpr le_rfl) (hk0.trans Q.getVert_length.symm)
        omega
    let C : R.Walk t t := Walk.cons hadj_st.symm Q
    have hC_cyc : C.IsCycle :=
      (Walk.cons_isCycle_iff Q hadj_st.symm).mpr ⟨hQ_max.1, Sym2.eq_swap ▸ hst_not_Q⟩
    have hC_supp : C.support.toFinset = P.support.toFinset := by
      rw [← hQ_supp]
      ext w
      simp [C, Walk.end_mem_support Q]
    exact hP_max.2.1 t C hC_cyc hC_supp
  exact ⟨hnot_adj, Q, hQ_supp, hQ_max⟩

/-- **Lemma 3.12 (`B`-side)**:
Symmetric form with `S ⊆ B` and `T s ⊆ A`. -/
theorem bipartite_posa_rotation_right {G R : SimpleGraph V} {A B : Finset V} {α : ℝ} {n : ℕ}
    (hRG : R ≤ G) (hconn : R.Connected) (hbal : IsBalancedBipartite G A B n)
    (hexp : IsBipartiteExpander R A B α n) (hα : 0 < α) (hn : 2 ≤ n)
    {u v : V} {P : R.Walk u v}
    (hP_bal : #(P.support.toFinset ∩ A) = #(P.support.toFinset ∩ B))
    (hP_max : IsStronglyMaximalPath R P) :
    ∃ (S : Finset V) (T : V → Finset V),
      S ⊆ B ∧ α * (n : ℝ) < (#S : ℝ) ∧
      ∀ s ∈ S, T s ⊆ A ∧ α * (n : ℝ) < (#(T s) : ℝ) ∧
        ∀ t ∈ T s, ¬ R.Adj s t ∧
          ∃ (Q : R.Walk s t), Q.support.toFinset = P.support.toFinset ∧
            IsStronglyMaximalPath R Q := by
  have hP_bal' : #(P.support.toFinset ∩ B) = #(P.support.toFinset ∩ A) := hP_bal.symm
  exact bipartite_posa_rotation_left hRG hconn hbal.symm hexp.symm hα hn hP_bal' hP_max

end BipartitePosa

end Papers.arxiv_2606_11992
