module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Taranchuk, "$K_{2, t+1}$-free
   graphs containing an optimal number of $K_{t, t}$'s", arXiv:2606.02855,
   https://arxiv.org/abs/2606.02855v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteBipartiteCopy
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Positivity

/-!
# Upper Bound on $K_{t, t}$ Copies in $K_{2, t+1}$-Free Graphs

This module formalizes Proposition 2.1 and its double-counting proof from
Vladislav Taranchuk, *"$K_{2, t+1}$-free graphs containing an optimal number of $K_{t, t}$'s"*
(`arXiv:2606.02855v1`), under standard Lean axioms.

Given a finite $K_{2, t+1}$-free simple graph $G$ and an integer $t \ge 2$:
1. Every pair of distinct vertices $x \ne y$ in $G$ has at most $t$ common neighbors; when they
   have $t$ common neighbors, $\{x, y\}$ and their common neighborhood form a $K_{2, t}$ subgraph.
2. Any $2$-element subset $P \subseteq V(G)$ lies in a part of at most one unlabelled copy of
   $K_{t, t}$ in $G$: if $P = \{x, y\} \subseteq M$, then the opposite part $N$ must equal the
   entire common neighborhood of $x$ and $y$, and since $|N| = t \ge 2$, choosing distinct
   $u, v \in N$ symmetrically forces $M$ to equal the common neighborhood of $u$ and $v$.
3. Double counting pairs $(p, P)$ where $p = \{M, N\}$ is an unlabelled $K_{t, t}$ in $G$ and $P$
   is a $2$-element subset contained in $M$ or $N$ yields
   $2 \binom{t}{2} N(K_{t, t}, G) \le \binom{|V(G)|}{2}$, and hence
   $\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) \le \binom{n}{2} / (2 \binom{t}{2})$.
4. At $t = 2, n = 4$, the complete graph $K_4$ is $K_{2, 3}$-free and contains exactly
   $3 = \binom{4}{2} / (2 \binom{2}{2})$ copies of $K_{2, 2}$, witnessing exact sharpness of
   Proposition 2.1.

## Main declarations

* `Papers.arxiv_2606_02855.card_commonNeighbors_le_of_free`: common-neighborhood bound
  $|N_G(x) \cap N_G(y)| \le t$ for distinct vertices $x \ne y$ in a $K_{2, t+1}$-free graph.
* `Papers.arxiv_2606_02855.eq_commonNeighbors_of_isCompleteBipartiteSubgraphWith`,
  `Papers.arxiv_2606_02855.eq_of_isCompleteBipartiteSubgraphWith_of_subset`,
  `Papers.arxiv_2606_02855.unique_completeBipartitePair_of_pair`: uniqueness of the $K_{t, t}$
  subgraph containing any $2$-element vertex subset on one side.
* `Papers.arxiv_2606_02855.card_pairs_in_completeBipartitePair`,
  `Papers.arxiv_2606_02855.two_mul_choose_mul_copyCount_le`: exact fiber count $2 \binom{t}{2}$
  and double-counting bound $2 \binom{t}{2} N(K_{t, t}, G) \le \binom{|V|}{2}$.
* `Papers.arxiv_2606_02855.two_mul_choose_mul_generalizedExtremalNumber_le`,
  `Papers.arxiv_2606_02855.prop_upBound`,
  `Papers.arxiv_2606_02855.generalizedExtremalNumber_cast_le_choose_div`,
  `Papers.arxiv_2606_02855.generalizedExtremalNumber_cast_le_mul_sub_div`,
  `Papers.arxiv_2606_02855.generalizedExtremalNumber_cast_le_sq_div`,
  `Papers.arxiv_2606_02855.isBigO_generalizedExtremalNumber`: Proposition 2.1, its expanded
  rational forms, and the $O(n^2)$ asymptotic bound.
* `Papers.arxiv_2606_02855.generalizedExtremalNumber_four_two_eq`,
  `Papers.arxiv_2606_02855.prop_upBound_eq_four_two`: exact sharpness witness at $t = 2, n = 4$.

## Source correspondence

* Section 2, introductory remark on $O(n^2)$ (`Turan__1_.tex`, line 111):
  `isBigO_generalizedExtremalNumber`.
* Section 2, Proposition 2.1 (`\label{P: UpBound}`, `Turan__1_.tex`, lines 113–127):
  `card_commonNeighbors_le_of_free`, `unique_completeBipartitePair_of_pair`,
  `two_mul_choose_mul_copyCount_le`, `two_mul_choose_mul_generalizedExtremalNumber_le`,
  `prop_upBound`, `generalizedExtremalNumber_cast_le_choose_div`,
  `generalizedExtremalNumber_cast_le_mul_sub_div`, `generalizedExtremalNumber_cast_le_sq_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02855

open SimpleGraph Finset Filter
open scoped Asymptotics Topology

/-! ### 1. Common Neighborhoods in $K_{2, t+1}$-Free Graphs -/

private lemma card_le_of_forall_adj_pair {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (hF : (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free G) {x y : V} (hxy : x ≠ y)
    {S : Finset V} (hS : ∀ z ∈ S, G.Adj x z ∧ G.Adj y z) :
    #S ≤ t := by
  classical
  by_contra! hlt
  obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  have hcomp : G.IsCompleteBetween ({x, y} : Finset V) C := by
    intro u hu v hv
    have hv' := hS v (hCsub hv)
    rcases mem_insert.mp (mem_coe.mp hu) with rfl | hu'
    · exact hv'.1
    · exact (mem_singleton.mp hu') ▸ hv'.2
  exact hF ⟨Copy.completeBipartiteGraph ({x, y} : Finset V) C
    (by rw [card_pair hxy, Fintype.card_fin]) (by rw [hCcard, Fintype.card_fin]) hcomp⟩

/-- In a finite $K_{2, t+1}$-free simple graph $G$, any two distinct vertices $x \ne y$ share at
most $t$ common neighbors. -/
theorem card_commonNeighbors_le_of_free {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hF : (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free G) {x y : V} (hxy : x ≠ y) :
    #(G.neighborFinset x ∩ G.neighborFinset y) ≤ t := by
  refine card_le_of_forall_adj_pair hF hxy fun z hz ↦ ?_
  rwa [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz

/-- When two distinct vertices $x \ne y$ share $t$ common neighbors, $\{x, y\}$ together with their
common neighborhood forms a copy of $K_{2, t}$ in $G$. -/
noncomputable def copyCompleteBipartiteTwoOfCardCommonNeighborsEq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {x y : V} (hxy : x ≠ y)
    (hcard : #(G.neighborFinset x ∩ G.neighborFinset y) = t) :
    Copy (completeBipartiteGraph (Fin 2) (Fin t)) G :=
  Copy.completeBipartiteGraph ({x, y} : Finset V) (G.neighborFinset x ∩ G.neighborFinset y)
    (by rw [card_pair hxy, Fintype.card_fin]) (by rw [hcard, Fintype.card_fin])
    (fun _ hu _ hv ↦ by
      rw [mem_coe, mem_inter, mem_neighborFinset, mem_neighborFinset] at hv
      rcases mem_insert.mp (mem_coe.mp hu) with rfl | hu'
      · exact hv.1
      · exact (mem_singleton.mp hu') ▸ hv.2)

/-! ### 2. Uniqueness of $K_{t, t}$ Containing a Vertex Pair on One Side -/

/-- If $(M, N)$ are the two parts of a $K_{t, t}$ subgraph in a $K_{2, t+1}$-free graph $G$ and
$x, y \in M$ are distinct vertices, then $N$ is forced to equal the entire common neighborhood of
$x$ and $y$ in $G$. -/
theorem eq_commonNeighbors_of_isCompleteBipartiteSubgraphWith {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hF : (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free G)
    {M N : Finset V} (hMN : G.IsCompleteBipartiteSubgraphWith t M N)
    {x y : V} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) :
    N = G.neighborFinset x ∩ G.neighborFinset y := by
  rcases (isCompleteBipartiteSubgraphWith_iff G t M N).mp hMN with ⟨_, hN, _, hcomp⟩
  have hsub : N ⊆ G.neighborFinset x ∩ G.neighborFinset y := fun z hz ↦ by
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
    exact ⟨hcomp hx hz, hcomp hy hz⟩
  exact eq_of_subset_of_card_le hsub (hN ▸ card_commonNeighbors_le_of_free hF hxy)

private lemma right_eq_of_isCompleteBipartiteSubgraphWith {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (hF : (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free G) {M₁ N₁ M₂ N₂ : Finset V}
    (h₁ : G.IsCompleteBipartiteSubgraphWith t M₁ N₁)
    (h₂ : G.IsCompleteBipartiteSubgraphWith t M₂ N₂)
    {x y : V} (hx₁ : x ∈ M₁) (hy₁ : y ∈ M₁) (hx₂ : x ∈ M₂) (hy₂ : y ∈ M₂) (hxy : x ≠ y) :
    N₁ = N₂ := by
  classical
  rcases (isCompleteBipartiteSubgraphWith_iff G t M₁ N₁).mp h₁ with ⟨_, hN₁, _, hcomp₁⟩
  rcases (isCompleteBipartiteSubgraphWith_iff G t M₂ N₂).mp h₂ with ⟨_, hN₂, _, hcomp₂⟩
  have hunion : #(N₁ ∪ N₂) ≤ t := card_le_of_forall_adj_pair hF hxy fun z hz ↦ by
    rcases mem_union.mp hz with hz₁ | hz₂
    · exact ⟨hcomp₁ hx₁ hz₁, hcomp₁ hy₁ hz₁⟩
    · exact ⟨hcomp₂ hx₂ hz₂, hcomp₂ hy₂ hz₂⟩
  exact (eq_of_subset_of_card_le subset_union_left (hN₁.symm ▸ hunion)).trans
    (eq_of_subset_of_card_le subset_union_right (hN₂.symm ▸ hunion)).symm

/-- For $t \ge 2$ in a $K_{2, t+1}$-free graph $G$, if two ordered $K_{t, t}$ bipartitions
$(M_1, N_1)$ and $(M_2, N_2)$ both contain the same $2$-element subset $P$ in their left part, then
$M_1 = M_2$ and $N_1 = N_2$. -/
theorem eq_of_isCompleteBipartiteSubgraphWith_of_subset {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (ht : 2 ≤ t) (hF : (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free G)
    {M₁ N₁ M₂ N₂ P : Finset V} (h₁ : G.IsCompleteBipartiteSubgraphWith t M₁ N₁)
    (h₂ : G.IsCompleteBipartiteSubgraphWith t M₂ N₂)
    (hP : #P = 2) (hPM₁ : P ⊆ M₁) (hPM₂ : P ⊆ M₂) :
    M₁ = M₂ ∧ N₁ = N₂ := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hP
  have hx₁ : x ∈ M₁ := hPM₁ (mem_insert_self x {y})
  have hy₁ : y ∈ M₁ := hPM₁ (mem_insert_of_mem (mem_singleton_self y))
  have hx₂ : x ∈ M₂ := hPM₂ (mem_insert_self x {y})
  have hy₂ : y ∈ M₂ := hPM₂ (mem_insert_of_mem (mem_singleton_self y))
  have hN : N₁ = N₂ := right_eq_of_isCompleteBipartiteSubgraphWith hF h₁ h₂ hx₁ hy₁ hx₂ hy₂ hxy
  have hN₁_gt : 1 < #N₁ := ((isCompleteBipartiteSubgraphWith_iff G t M₁ N₁).mp h₁).2.1.symm ▸ ht
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hN₁_gt
  exact ⟨right_eq_of_isCompleteBipartiteSubgraphWith hF h₁.symm h₂.symm
    hu hv (hN ▸ hu) (hN ▸ hv) huv, hN⟩

/-- Uniqueness of the unlabelled $K_{t, t}$ copy ($t \ge 2$) in a $K_{2, t+1}$-free graph $G$
containing a given $2$-element subset $P \subseteq V$ inside one of its parts. -/
theorem unique_completeBipartitePair_of_pair {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (ht : 2 ≤ t) (hF : (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free G)
    {p₁ p₂ : Sym2 (Finset V)} (hp₁ : G.IsCompleteBipartitePair t p₁)
    (hp₂ : G.IsCompleteBipartitePair t p₂) {P : Finset V} (hP : #P = 2)
    (hm₁ : ∃ M ∈ p₁, P ⊆ M) (hm₂ : ∃ M ∈ p₂, P ⊆ M) :
    p₁ = p₂ := by
  induction p₁ using Sym2.ind with
  | _ M₁ N₁ =>
    induction p₂ using Sym2.ind with
    | _ M₂ N₂ =>
      rw [isCompleteBipartitePair_mk_iff] at hp₁ hp₂
      rcases hm₁ with ⟨K₁, hK₁, hPK₁⟩
      rcases hm₂ with ⟨K₂, hK₂, hPK₂⟩
      rcases Sym2.mem_iff.mp hK₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hK₂ with rfl | rfl
      · obtain ⟨rfl, rfl⟩ :=
          eq_of_isCompleteBipartiteSubgraphWith_of_subset ht hF hp₁ hp₂ hP hPK₁ hPK₂
        rfl
      · obtain ⟨rfl, rfl⟩ :=
          eq_of_isCompleteBipartiteSubgraphWith_of_subset ht hF hp₁ hp₂.symm hP hPK₁ hPK₂
        exact Sym2.eq_swap
      · obtain ⟨rfl, rfl⟩ :=
          eq_of_isCompleteBipartiteSubgraphWith_of_subset ht hF hp₁.symm hp₂ hP hPK₁ hPK₂
        exact Sym2.eq_swap
      · obtain ⟨rfl, rfl⟩ :=
          eq_of_isCompleteBipartiteSubgraphWith_of_subset ht hF hp₁.symm hp₂.symm hP hPK₁ hPK₂
        rfl

/-! ### 3. Double Counting Over Vertex Pairs -/

private lemma disjoint_powersetCard_two_of_disjoint {V : Type*} {M N : Finset V}
    (hMN : Disjoint M N) : Disjoint (M.powersetCard 2) (N.powersetCard 2) := by
  rw [Finset.disjoint_left]
  intro P hPM hPN
  rw [mem_powersetCard] at hPM hPN
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #P)
  exact Finset.disjoint_left.mp hMN (hPM.1 hx) (hPN.1 hx)

/-- Every unlabelled $K_{t, t}$ subgraph $p = \{M, N\}$ in $G$ contains exactly $2 \binom{t}{2}$
$2$-element vertex subsets $P \in \binom{V}{2}$ lying inside one of the two parts of $p$. -/
theorem card_pairs_in_completeBipartitePair {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℕ}
    {p : Sym2 (Finset V)} (hp : G.IsCompleteBipartitePair t p) :
    Nat.card {P : Finset V // P ∈ (univ : Finset V).powersetCard 2 ∧ ∃ M ∈ p, P ⊆ M} =
      2 * t.choose 2 := by
  classical
  induction p using Sym2.ind with
  | _ M N =>
    rcases (isCompleteBipartiteSubgraphWith_iff G t M N).mp
      ((isCompleteBipartitePair_mk_iff G t M N).mp hp) with ⟨hM, hN, hdisj, _⟩
    have hset : univ.filter (fun P : Finset V ↦
        P ∈ (univ : Finset V).powersetCard 2 ∧ ∃ K ∈ s(M, N), P ⊆ K) =
        M.powersetCard 2 ∪ N.powersetCard 2 := by
      ext P
      simp only [mem_filter, mem_univ, mem_powersetCard, subset_univ, true_and, Sym2.mem_iff,
        mem_union]
      exact ⟨fun ⟨hP, _, hK, hPK⟩ ↦ hK.elim (fun h ↦ .inl ⟨h ▸ hPK, hP⟩)
        (fun h ↦ .inr ⟨h ▸ hPK, hP⟩),
        fun h ↦ h.elim (fun ⟨hPM, hP⟩ ↦ ⟨hP, M, .inl rfl, hPM⟩)
          (fun ⟨hPN, hP⟩ ↦ ⟨hP, N, .inr rfl, hPN⟩)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset,
      card_union_of_disjoint (disjoint_powersetCard_two_of_disjoint hdisj),
      card_powersetCard, card_powersetCard, hM, hN, two_mul]

/-- Double-counting bound on any finite $K_{2, t+1}$-free simple graph $G$ for $t \ge 2$:
$2 \binom{t}{2} N(K_{t, t}, G) \le \binom{|V(G)|}{2}$. -/
theorem two_mul_choose_mul_copyCount_le {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (ht : 2 ≤ t) (hF : (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free G) :
    2 * t.choose 2 * G.copyCount (completeBipartiteGraph (Fin t) (Fin t)) ≤
      (Fintype.card V).choose 2 := by
  classical
  let s : Finset (Sym2 (Finset V)) := univ.filter (G.IsCompleteBipartitePair t)
  let pairs : Finset (Finset V) := (univ : Finset V).powersetCard 2
  let r : Sym2 (Finset V) → Finset V → Prop := fun p P ↦ ∃ M ∈ p, P ⊆ M
  have habove : ∀ p ∈ s, 2 * t.choose 2 ≤ #(pairs.bipartiteAbove r p) := fun p hp ↦ by
    have hcard := card_pairs_in_completeBipartitePair (mem_filter.mp hp).2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    have heq : pairs.bipartiteAbove r p = univ.filter (fun P : Finset V ↦
        P ∈ (univ : Finset V).powersetCard 2 ∧ ∃ M ∈ p, P ⊆ M) := by
      ext P; simp [bipartiteAbove, pairs, r]
    rw [heq, hcard]
  have hbelow : ∀ P ∈ pairs, #(s.bipartiteBelow r P) ≤ 1 := fun P hP ↦
    card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
      rw [mem_bipartiteBelow, mem_filter] at hp₁ hp₂
      exact unique_completeBipartitePair_of_pair ht hF hp₁.1.2 hp₂.1.2
        (mem_powersetCard.mp hP).2 hp₁.2 hp₂.2
  have hmul := card_mul_le_card_mul r habove hbelow
  have hs_card : #s = G.copyCount (completeBipartiteGraph (Fin t) (Fin t)) := by
    rw [copyCount_completeBipartiteGraph_self_eq G (by omega : 1 ≤ t),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rwa [hs_card, card_powersetCard, card_univ, mul_one, mul_comm] at hmul

/-! ### 4. Generalized Turán Upper Bounds and Asymptotic Forms -/

private lemma free_completeBipartiteGraph_bot {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).Free (⊥ : SimpleGraph (Fin n)) := by
  rintro ⟨f⟩
  exact f.toHom.map_adj
    (show (completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl ⟨0, ha⟩) (.inr ⟨0, hb⟩) by simp)

private lemma free_of_card_lt {W V : Type*} [Fintype W] [Fintype V]
    (hlt : Fintype.card V < Fintype.card W) (H : SimpleGraph W) (G : SimpleGraph V) :
    H.Free G := fun ⟨f⟩ ↦ absurd (Fintype.card_le_of_injective f f.injective) (not_le.mpr hlt)

/-- When $n < 2t$ and $t \ge 1$, no $n$-vertex graph can contain $K_{t, t}$, so
$\mathrm{ex}(n, K_{t, t}, F) = 0$. -/
theorem generalizedExtremalNumber_eq_zero_of_lt {t n : ℕ} (ht : 1 ≤ t) (hlt : n < 2 * t)
    {U : Type*} (F : SimpleGraph U) :
    generalizedExtremalNumber n (completeBipartiteGraph (Fin t) (Fin t)) F = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [generalizedExtremalNumber_le_iff]
  intro G _
  rw [copyCount_completeBipartiteGraph_self_eq G ht]
  have hemp : IsEmpty {p : Sym2 (Finset (Fin n)) // G.IsCompleteBipartitePair t p} := by
    refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    induction p using Sym2.ind with
    | _ M N =>
      rcases (isCompleteBipartiteSubgraphWith_iff G t M N).mp
        ((isCompleteBipartitePair_mk_iff G t M N).mp hp) with ⟨hM, hN, hdisj, _⟩
      have hcard : #(M ∪ N) ≤ Fintype.card (Fin n) := card_le_univ (M ∪ N)
      rw [card_union_of_disjoint hdisj, hM, hN, Fintype.card_fin] at hcard
      omega
  exact (@Nat.card_of_isEmpty _ hemp).le

/-- Integer cleared-denominator bound for all $n \in \mathbb{N}$ and $t \ge 2$:
$2 \binom{t}{2} \mathrm{ex}(n, K_{t, t}, K_{2, t+1}) \le \binom{n}{2}$. -/
theorem two_mul_choose_mul_generalizedExtremalNumber_le {t n : ℕ} (ht : 2 ≤ t) :
    2 * t.choose 2 * generalizedExtremalNumber n
      (completeBipartiteGraph (Fin t) (Fin t)) (completeBipartiteGraph (Fin 2) (Fin (t + 1))) ≤
      n.choose 2 := by
  obtain ⟨G, hFree, hEq⟩ := exists_free_copyCount_eq_generalizedExtremalNumber
    (n := n) (H := completeBipartiteGraph (Fin t) (Fin t))
    (F := completeBipartiteGraph (Fin 2) (Fin (t + 1)))
    ⟨⊥, free_completeBipartiteGraph_bot (by decide) (by omega)⟩
  have hbound := two_mul_choose_mul_copyCount_le ht hFree
  rwa [hEq, Fintype.card_fin] at hbound

private lemma choose_two_div_two_mul_choose_two (t n : ℕ) :
    (n.choose 2 : ℝ) / (2 * (t.choose 2 : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) / (2 * (t : ℝ) * ((t : ℝ) - 1)) := by
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  have hden : (2 : ℝ) * ((t : ℝ) * ((t : ℝ) - 1) / 2) = (t : ℝ) * ((t : ℝ) - 1) := by ring
  rw [hden, div_div, mul_assoc]

private lemma two_mul_choose_two_eq (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, mul_comm]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd

/-- For positive integers $t, n$ with $2 \le t \le n$,
$\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) \le \binom{n}{2} / (2 \binom{t}{2})$. -/
theorem prop_upBound {t n : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) :
    (generalizedExtremalNumber n
      (completeBipartiteGraph (Fin t) (Fin t)) (completeBipartiteGraph (Fin 2) (Fin (t + 1))) :
      ℝ) ≤ (n.choose 2 : ℝ) / (2 * (t.choose 2 : ℝ)) := by
  rw [choose_two_div_two_mul_choose_two]
  have ht1 : 1 ≤ t := by omega
  have hn1 : 1 ≤ n := ht1.trans htn
  have hnat : 2 * (t * (t - 1)) * generalizedExtremalNumber n
      (completeBipartiteGraph (Fin t) (Fin t)) (completeBipartiteGraph (Fin 2) (Fin (t + 1))) ≤
      n * (n - 1) := by
    have h := Nat.mul_le_mul_left 2 (two_mul_choose_mul_generalizedExtremalNumber_le (n := n) ht)
    rw [← mul_assoc, two_mul_choose_two_eq n] at h
    have hcoeff : 2 * (2 * t.choose 2) = 2 * (t * (t - 1)) := by rw [two_mul_choose_two_eq t]
    rwa [hcoeff] at h
  have hcast : (2 * (t : ℝ) * ((t : ℝ) - 1)) * (generalizedExtremalNumber n
      (completeBipartiteGraph (Fin t) (Fin t)) (completeBipartiteGraph (Fin 2) (Fin (t + 1))) :
      ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have hr : (((2 * (t * (t - 1)) * generalizedExtremalNumber n
        (completeBipartiteGraph (Fin t) (Fin t))
        (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℕ) : ℝ)) ≤
        ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_sub ht1, Nat.cast_sub hn1, mul_assoc] using hr
  have hden : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) - 1) := by
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have ht_sub : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  rw [le_div_iff₀ hden]
  linarith

/-- Real upper bound $\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) \le \binom{n}{2} / (2 \binom{t}{2})$
valid for all $n \in \mathbb{N}$ and $t \ge 2$. -/
theorem generalizedExtremalNumber_cast_le_choose_div {t n : ℕ} (ht : 2 ≤ t) :
    (generalizedExtremalNumber n
      (completeBipartiteGraph (Fin t) (Fin t)) (completeBipartiteGraph (Fin 2) (Fin (t + 1))) :
      ℝ) ≤ (n.choose 2 : ℝ) / (2 * (t.choose 2 : ℝ)) := by
  rcases le_or_gt t n with htn | hlt
  · exact prop_upBound ht htn
  · rw [generalizedExtremalNumber_eq_zero_of_lt (by omega) (by omega), Nat.cast_zero]
    positivity

/-- Expanded rational upper bound for all $n \in \mathbb{N}$ and $t \ge 2$:
$\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) \le \frac{n(n - 1)}{2 t (t - 1)}$. -/
theorem generalizedExtremalNumber_cast_le_mul_sub_div {t n : ℕ} (ht : 2 ≤ t) :
    (generalizedExtremalNumber n
      (completeBipartiteGraph (Fin t) (Fin t)) (completeBipartiteGraph (Fin 2) (Fin (t + 1))) :
      ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (t : ℝ) * ((t : ℝ) - 1)) := by
  rw [← choose_two_div_two_mul_choose_two]
  exact generalizedExtremalNumber_cast_le_choose_div ht

/-- Monomial upper bound for all $n \in \mathbb{N}$ and $t \ge 2$:
$\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) \le \frac{n^2}{2 t (t - 1)}$. -/
theorem generalizedExtremalNumber_cast_le_sq_div {t n : ℕ} (ht : 2 ≤ t) :
    (generalizedExtremalNumber n
      (completeBipartiteGraph (Fin t) (Fin t)) (completeBipartiteGraph (Fin 2) (Fin (t + 1))) :
      ℝ) ≤ (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) := by
  refine (generalizedExtremalNumber_cast_le_mul_sub_div ht).trans ?_
  have ht' : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Asymptotic $O(n^2)$ upper bound on $\mathrm{ex}(n, K_{t, t}, K_{2, t+1})$ for $t \ge 2$. -/
theorem isBigO_generalizedExtremalNumber {t : ℕ} (ht : 2 ≤ t) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n
      (completeBipartiteGraph (Fin t) (Fin t)) (completeBipartiteGraph (Fin 2) (Fin (t + 1))) :
      ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / (2 * (t : ℝ) * ((t : ℝ) - 1))) ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
    one_div_mul_eq_div]
  exact generalizedExtremalNumber_cast_le_sq_div ht

/-! ### 5. Exact Sharpness Witness at $t = 2, n = 4$ -/

/-- Exact evaluation $\mathrm{ex}(4, K_{2, 2}, K_{2, 3}) = 3$, attained by the complete graph
$K_4$. -/
theorem generalizedExtremalNumber_four_two_eq :
    generalizedExtremalNumber 4
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 2) (Fin 3)) = 3 := by
  apply le_antisymm
  · have hup : 2 * (2 : ℕ).choose 2 * generalizedExtremalNumber 4
        (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 2) (Fin 3)) ≤
        (4 : ℕ).choose 2 :=
      two_mul_choose_mul_generalizedExtremalNumber_le (t := 2) (n := 4) (by decide)
    have hc2 : (2 : ℕ).choose 2 = 1 := by decide
    have hc4 : (4 : ℕ).choose 2 = 6 := by decide
    rw [hc2, hc4] at hup
    omega
  · have hfree : (completeBipartiteGraph (Fin 2) (Fin 3)).Free (⊤ : SimpleGraph (Fin 4)) :=
      free_of_card_lt (by simp) _ _
    have hle := copyCount_le_generalizedExtremalNumber
      (H := completeBipartiteGraph (Fin 2) (Fin 2)) (Fintype.card_fin 4) hfree
    rwa [copyCount_completeBipartiteGraph_two_top_four] at hle

/-- Exact equality $\mathrm{ex}(4, K_{2, 2}, K_{2, 3}) = \binom{4}{2} / (2 \binom{2}{2}) = 3$
witnessing sharpness of the upper bound at $t = 2, n = 4$. -/
theorem prop_upBound_eq_four_two :
    (generalizedExtremalNumber 4
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 2) (Fin 3)) : ℝ) =
      ((4 : ℕ).choose 2 : ℝ) / (2 * ((2 : ℕ).choose 2 : ℝ)) := by
  rw [generalizedExtremalNumber_four_two_eq]
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  have hc4 : (4 : ℕ).choose 2 = 6 := by decide
  rw [hc2, hc4]
  norm_num

end Papers.arxiv_2606_02855
