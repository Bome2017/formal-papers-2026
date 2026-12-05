module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prarthana Agrawal, Abdurrahman Hadi Erturk,
   Ard A. Louis, "Counting Connected and Disconnected Ways to Assemble a Jigsaw Puzzle",
   arXiv:2607.11923 (v1), https://arxiv.org/abs/2607.11923. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm

import Mathlib.Data.Finset.Card

/-!
# Graph-Theoretic Definitions for Jigsaw Puzzle Assembly Sequences

This module formalizes the foundational definitions and structural identities from Sections 3–4 of
Prarthana Agrawal, Abdurrahman Hadi Erturk, and Ard A. Louis, *Counting Connected and Disconnected
Ways to Assemble a Jigsaw Puzzle* (`puzzle_paper_arxiv.tex`,
`arXiv:2607.11923v1`).

Representing a jigsaw puzzle as a finite simple graph $G = (V, E)$, an assembly sequence is a
bijection $\pi : \mathrm{Fin}\,|V| \simeq V$. A non-initial vertex $v = \pi(k)$ ($k > 0$) is
*bad* if it appears before all of its neighbors in $G$, thereby initiating a new disconnected
component. We formalize single-seed connected assembly sequences (successive vertex orderings,
counted by $\sigma(G)$), multi-seed connected assembly sequences starting from an independent seed
set $S$ (counted by $\tau(G, S)$), multi-component assembly sequences with $k$ bad vertices
(counted by $A_k(G)$), the closed-neighborhood coefficients $a(I)$ and $b(I)$, and the successive
ordering polynomial $P_G(x)$.

## Main declarations

- `Papers.arxiv_2607_11923.VertexOrdering`, `Papers.arxiv_2607_11923.prefixSet`:
  Linear vertex orderings $\pi : \mathrm{Fin}\,|V| \simeq V$ and initial $k$-prefixes.
- `Papers.arxiv_2607_11923.IsSuccessiveOrdering`, `Papers.arxiv_2607_11923.sigma`:
  Single-seed connected assembly sequences and their count $\sigma(G)$.
- `Papers.arxiv_2607_11923.IsBadVertex`, `Papers.arxiv_2607_11923.badVertices`,
  `Papers.arxiv_2607_11923.multiComponentCount`:
  Bad vertices and the count $A_k(G)$ of assembly sequences introducing $k$ additional
  disconnected components.
- `Papers.arxiv_2607_11923.IsMultiSeedConnected`, `Papers.arxiv_2607_11923.tau`:
  Multi-seed connected assembly sequences starting from an independent seed set $S$ and their
  count $\tau(G, S)$.
- `Papers.arxiv_2607_11923.aCoeff`, `Papers.arxiv_2607_11923.bCoeff`,
  `Papers.arxiv_2607_11923.successiveOrderingPoly`:
  Closed-neighborhood coefficients $a(I)$ and $b(I)$, and the successive ordering polynomial
  $P_G(x)$.
- `Papers.arxiv_2607_11923.isSuccessiveOrdering_iff_no_badVertex`,
  `Papers.arxiv_2607_11923.multiComponentCount_zero_eq_sigma`,
  `Papers.arxiv_2607_11923.isIndepSet_badVertices`,
  `Papers.arxiv_2607_11923.badVertices_eq_erase_first_of_isMultiSeedConnected`:
  Equivalence between connected assembly and having no bad vertices, independence of bad vertex
  sets, and exact characterization of bad vertices in multi-seed connected assemblies.

## Source correspondence

- `puzzle_paper_arxiv.tex`, Section 3, Section 4.1, Section 4.2,
  Section 4.3, and Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2607_11923

open Finset Polynomial SimpleGraph
open scoped Nat

section CoreDefs

/-- A linear ordering of the vertices of a finite graph with $|V|$ vertices. -/
abbrev VertexOrdering (V : Type*) [Fintype V] := Fin (Fintype.card V) ≃ V

/-- The total number of linear vertex orderings of a finite vertex set $V$ is $|V|!$. -/
theorem card_vertexOrdering (V : Type*) [Fintype V] [Fintype (VertexOrdering V)] :
    Fintype.card (VertexOrdering V) = (Fintype.card V)! := by
  classical
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivFin V)),
    Fintype.card_perm, Fintype.card_fin]

variable {V : Type*} [Fintype V]

/-- The set of the first $k$ vertices placed in the linear ordering $\pi$. -/
def prefixSet (π : VertexOrdering V) (k : ℕ) : Finset V :=
  Finset.univ.filter fun v : V ↦ (π.symm v : ℕ) < k

@[simp]
theorem mem_prefixSet {π : VertexOrdering V} {k : ℕ} {v : V} :
    v ∈ prefixSet π k ↔ (π.symm v : ℕ) < k := by
  simp [prefixSet]

/-- The first $k$ vertices placed in $\pi$ have cardinality $k$ whenever $k \le |V|$. -/
theorem card_prefixSet_of_le (π : VertexOrdering V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    (prefixSet π k).card = k := by
  classical
  have hbij : prefixSet π k =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) < k).image π := by
    ext v
    simp only [mem_prefixSet, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hv
      exact ⟨π.symm v, hv, π.apply_symm_apply v⟩
    · rintro ⟨i, hi, rfl⟩
      simpa using hi
  rw [hbij, card_image_of_injective _ π.injective]
  have hfin : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) < k) =
      (Finset.range k).attachFin (fun m hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) hk) := by
    ext i
    simp
  rw [hfin, Finset.card_attachFin, Finset.card_range]

/-- For a nonempty vertex set, the prefix of length $1$ is the singleton of the first vertex. -/
theorem prefixSet_one (π : VertexOrdering V) (hV : 0 < Fintype.card V) :
    prefixSet π 1 = {π ⟨0, hV⟩} := by
  ext v
  simp only [mem_prefixSet, mem_singleton, Nat.lt_one_iff]
  constructor
  · intro hv
    have h0 : π.symm v = ⟨0, hV⟩ := Fin.ext hv
    simpa using congrArg π h0
  · rintro rfl
    simp

/-- Advancing from $k$ to $k + 1$ ($k < |V|$) inserts the $(k + 1)$-st vertex into `prefixSet`. -/
theorem prefixSet_succ_of_lt [DecidableEq V] (π : VertexOrdering V) {k : ℕ}
    (hk : k < Fintype.card V) :
    prefixSet π (k + 1) = insert (π ⟨k, hk⟩) (prefixSet π k) := by
  ext v
  simp only [mem_prefixSet, mem_insert]
  constructor
  · intro hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
    · exact Or.inr hlt
    · left
      have hk' : π.symm v = ⟨k, hk⟩ := Fin.ext heq
      simpa using congrArg π hk'
  · rintro (rfl | hlt)
    · simp
    · exact Nat.lt_succ_of_lt hlt

/-- A linear ordering $\pi$ is a single-seed connected assembly sequence (a successive vertex
ordering) if for every $1 \le k \le |V|$, the first $k$ vertices induce a connected subgraph of
$G$. -/
def IsSuccessiveOrdering (G : SimpleGraph V) (π : VertexOrdering V) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V → (G.induce (prefixSet π k : Set V)).Connected

/-- The number $\sigma(G)$ of single-seed connected assembly sequences (successive vertex
orderings) of $G$. -/
noncomputable def sigma (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decEq V
  let _ := Classical.propDecidable
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  (Finset.univ.filter (IsSuccessiveOrdering G)).card

/-- A vertex $v \in V$ is *bad* in the ordering $\pi$ if it is not the first vertex placed and
it appears before all of its neighbors in $G$, thus initiating a new disconnected component. -/
def IsBadVertex (G : SimpleGraph V) (π : VertexOrdering V) (v : V) : Prop :=
  0 < (π.symm v : ℕ) ∧ ∀ u : V, G.Adj v u → π.symm v < π.symm u

/-- The finset of bad vertices of a linear ordering $\pi$. -/
noncomputable def badVertices (G : SimpleGraph V) (π : VertexOrdering V) : Finset V :=
  let _ := Classical.propDecidable
  Finset.univ.filter (IsBadVertex G π)

@[simp]
theorem mem_badVertices {G : SimpleGraph V} {π : VertexOrdering V} {v : V} :
    v ∈ badVertices G π ↔ IsBadVertex G π v := by
  classical
  simp [badVertices]

/-- The number $A_k(G)$ of multi-component assembly sequences with exactly $k$ bad vertices
(introducing $k$ additional disconnected components after the initial seed vertex). -/
noncomputable def multiComponentCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  let _ := Classical.decEq V
  let _ := Classical.propDecidable
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  (Finset.univ.filter fun π : VertexOrdering V ↦ (badVertices G π).card = k).card

/-- A linear ordering $\pi$ is a multi-seed connected assembly sequence starting from a seed set
$S \subseteq V$ if the first $|S|$ vertices belong to $S$ and every subsequent vertex is adjacent
to at least one earlier vertex. -/
def IsMultiSeedConnected (G : SimpleGraph V) (S : Finset V) (π : VertexOrdering V) : Prop :=
  (∀ i : Fin (Fintype.card V), (i : ℕ) < S.card → π i ∈ S) ∧
    (∀ i : Fin (Fintype.card V), S.card ≤ (i : ℕ) →
      ∃ u : V, G.Adj (π i) u ∧ π.symm u < i)

/-- The number $\tau(G, S)$ of multi-seed connected assembly sequences starting from $S$. -/
noncomputable def tau (G : SimpleGraph V) (S : Finset V) : ℕ :=
  let _ := Classical.decEq V
  let _ := Classical.propDecidable
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  (Finset.univ.filter (IsMultiSeedConnected G S)).card

/-- Subset inclusion of `I` into its closed neighborhood `G.finsetClosedNeighborFinset I`. -/
theorem subset_finsetClosedNeighborFinset [DecidableEq V] (G : SimpleGraph V) (I : Finset V) :
    I ⊆ G.finsetClosedNeighborFinset I := by
  intro u hu
  exact (G.mem_finsetClosedNeighborFinset I u).mpr (Or.inl hu)

/-- Monotonicity of the closed neighborhood `G.finsetClosedNeighborFinset`. -/
theorem finsetClosedNeighborFinset_mono [DecidableEq V] (G : SimpleGraph V) {I J : Finset V}
    (hIJ : I ⊆ J) :
    G.finsetClosedNeighborFinset I ⊆ G.finsetClosedNeighborFinset J := by
  intro u hu
  rcases (G.mem_finsetClosedNeighborFinset I u).mp hu with h | ⟨v, hv, hadj⟩
  · exact (G.mem_finsetClosedNeighborFinset J u).mpr (Or.inl (hIJ h))
  · exact (G.mem_finsetClosedNeighborFinset J u).mpr (Or.inr ⟨v, hIJ hv, hadj⟩)

/-- A nonempty subset has a strictly positive closed-neighborhood cardinality. -/
theorem card_finsetClosedNeighborFinset_pos [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    (hI : I.Nonempty) :
    0 < (G.finsetClosedNeighborFinset I).card :=
  lt_of_lt_of_le (Finset.card_pos.mpr hI)
    (Finset.card_le_card (subset_finsetClosedNeighborFinset G I))

/-- The number $a(I) = |V \setminus N_G[I]| = |V| - |N_G[I]|$ of valid initial vertices
outside the closed neighborhood of $I$. -/
noncomputable def aCoeff (G : SimpleGraph V) (I : Finset V) : ℕ :=
  let _ := Classical.decEq V
  Fintype.card V - (G.finsetClosedNeighborFinset I).card

theorem aCoeff_eq_card_sdiff [DecidableEq V] (G : SimpleGraph V) (I : Finset V) :
    aCoeff G I = (Finset.univ \ G.finsetClosedNeighborFinset I).card := by
  unfold aCoeff
  rw [Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›]
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- The conditional probability factor $b(I)$ defined recursively by $b(\emptyset) = 1$ and
$b(I) = \frac{1}{|N_G[I]|} \sum_{v \in I} b(I \setminus \{v\})$ for $I \neq \emptyset$. -/
noncomputable def bCoeff (G : SimpleGraph V) (I : Finset V) : ℚ :=
  let _ := Classical.decEq V
  if h : I = ∅ then 1
  else (1 / ((G.finsetClosedNeighborFinset I).card : ℚ)) *
    ∑ v : I, bCoeff G (I.erase v.1)
termination_by I.card
decreasing_by
  exact Finset.card_erase_lt_of_mem v.2

@[simp]
theorem bCoeff_empty (G : SimpleGraph V) : bCoeff G ∅ = 1 := by
  rw [bCoeff]
  simp

theorem bCoeff_eq_of_nonempty [DecidableEq V] (G : SimpleGraph V) {I : Finset V}
    (hI : I.Nonempty) :
    bCoeff G I = (1 / ((G.finsetClosedNeighborFinset I).card : ℚ)) *
      ∑ v ∈ I, bCoeff G (I.erase v) := by
  rw [bCoeff]
  simp only [hI.ne_empty, ↓reduceDIte]
  have hdec : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
  rw [hdec, Finset.sum_coe_sort I (fun v ↦ bCoeff G (I.erase v))]

/-- The successive ordering polynomial
$P_G(x) = \sum_{I \subseteq V \text{ independent}} \frac{a(I)}{|V|} b(I) x^{|I|}$. -/
noncomputable def successiveOrderingPoly (G : SimpleGraph V) : Polynomial ℚ :=
  ∑ I ∈ G.indepFinsets,
    Polynomial.C (((aCoeff G I : ℚ) / (Fintype.card V : ℚ)) * bCoeff G I) *
      Polynomial.X ^ I.card

end CoreDefs

section StructuralProperties

variable {V : Type*} [Fintype V]

/-- A linear vertex ordering is single-seed connected (a successive vertex ordering) if and only
if it contains no bad vertices. -/
theorem isSuccessiveOrdering_iff_no_badVertex (G : SimpleGraph V) (π : VertexOrdering V) :
    IsSuccessiveOrdering G π ↔ ∀ v : V, ¬IsBadVertex G π v := by
  classical
  constructor
  · intro hsucc v ⟨hpos, hbad⟩
    set k : ℕ := (π.symm v : ℕ)
    have hk_lt : k < Fintype.card V := (π.symm v).isLt
    have hV : 0 < Fintype.card V := lt_trans hpos hk_lt
    have hconn := hsucc (k + 1) (Nat.le_add_left 1 k) (Nat.succ_le_of_lt hk_lt)
    have hx0_mem : π ⟨0, hV⟩ ∈ prefixSet π (k + 1) := mem_prefixSet.mpr (by simp)
    have hxv_mem : v ∈ prefixSet π (k + 1) := mem_prefixSet.mpr (Nat.lt_succ_self k)
    have hne : (⟨v, hxv_mem⟩ : prefixSet π (k + 1)) ≠ ⟨π ⟨0, hV⟩, hx0_mem⟩ := by
      intro heq
      have hv0 : v = π ⟨0, hV⟩ := congrArg Subtype.val heq
      have : k = 0 := by simp [k, hv0]
      omega
    obtain ⟨w⟩ := hconn.preconnected ⟨v, hxv_mem⟩ ⟨π ⟨0, hV⟩, hx0_mem⟩
    rcases w with _ | @⟨_, u, _, hadj, _⟩
    · exact hne rfl
    · have hu_mem : (π.symm u.1 : ℕ) < k + 1 := mem_prefixSet.mp u.2
      have hu_ne : u.1 ≠ v := fun h ↦ hadj.ne (Subtype.ext h.symm)
      have hu_lt : π.symm u.1 < π.symm v := by
        rw [Fin.lt_def]
        have hu_ne_k : (π.symm u.1 : ℕ) ≠ k := by
          intro heq
          apply hu_ne
          have hfin : π.symm u.1 = π.symm v := Fin.ext heq
          exact π.symm.injective hfin
        omega
      exact not_lt_of_gt hu_lt (hbad u.1 hadj)
  · intro hnobad k hk1 hkn
    induction k, hk1 using Nat.le_induction with
    | base =>
      have hV : 0 < Fintype.card V := lt_of_lt_of_le Nat.zero_lt_one hkn
      have hsub : Subsingleton (prefixSet π 1) := by
        refine ⟨fun a b ↦ Subtype.ext ?_⟩
        have ha : a.1 ∈ ({π ⟨0, hV⟩} : Finset V) := prefixSet_one π hV ▸ a.2
        have hb : b.1 ∈ ({π ⟨0, hV⟩} : Finset V) := prefixSet_one π hV ▸ b.2
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      have : Nonempty (prefixSet π 1) :=
        ⟨⟨π ⟨0, hV⟩, by rw [prefixSet_one π hV]; exact Finset.mem_singleton_self _⟩⟩
      exact Connected.mk (fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a)
    | succ m hm1 ih =>
      have hm_lt : m < Fintype.card V := Nat.lt_of_succ_le hkn
      have hm_le : m ≤ Fintype.card V := le_of_lt hm_lt
      have hih := ih hm_le
      set vm : V := π ⟨m, hm_lt⟩
      have hvm_not_bad : ¬IsBadVertex G π vm := hnobad vm
      have hvm_pos : 0 < (π.symm vm : ℕ) := by
        simpa [vm] using Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
      have hex : ∃ u : V, G.Adj vm u ∧ π.symm u < π.symm vm := by
        by_contra hall
        push Not at hall
        apply hvm_not_bad
        refine ⟨hvm_pos, fun u hadj ↦ ?_⟩
        exact lt_of_le_of_ne (hall u hadj) (fun heq ↦ hadj.ne (π.symm.injective heq))
      obtain ⟨u, hadj, hult⟩ := hex
      have hu_pref : u ∈ prefixSet π m := by
        rw [mem_prefixSet]
        have hlt_nat : (π.symm u : ℕ) < (π.symm vm : ℕ) := Fin.lt_def.mp hult
        simpa [vm] using hlt_nat
      have hsub_pref : prefixSet π m ⊆ prefixSet π (m + 1) := by
        rw [prefixSet_succ_of_lt π hm_lt]
        exact Finset.subset_insert _ _
      let u' : prefixSet π (m + 1) := ⟨u, hsub_pref hu_pref⟩
      have : Nonempty (prefixSet π (m + 1)) := ⟨u'⟩
      have hreach_all : ∀ x : prefixSet π (m + 1),
          (G.induce (prefixSet π (m + 1) : Set V)).Reachable x u' := by
        intro x
        have hx : x.1 ∈ insert vm (prefixSet π m) := by
          rw [← prefixSet_succ_of_lt π hm_lt]
          exact x.2
        rcases Finset.mem_insert.mp hx with hxeq | hxold
        · have hx_eq_vm : x = ⟨vm, by
            rw [prefixSet_succ_of_lt π hm_lt]
            exact Finset.mem_insert_self _ _⟩ := Subtype.ext hxeq
          rw [hx_eq_vm]
          exact Adj.reachable hadj
        · obtain ⟨w⟩ := hih.preconnected ⟨x.1, hxold⟩ ⟨u, hu_pref⟩
          let emb : G.induce (prefixSet π m : Set V) →g
              G.induce (prefixSet π (m + 1) : Set V) :=
            { toFun := fun z ↦ ⟨z.1, hsub_pref z.2⟩
              map_rel' := fun h ↦ h }
          exact ⟨w.map emb⟩
      refine Connected.mk ?_
      intro x y
      exact (hreach_all x).trans (hreach_all y).symm

/-- For $k = 0$, the multi-component assembly count $A_0(G)$ coincides with $\sigma(G)$. -/
theorem multiComponentCount_zero_eq_sigma (G : SimpleGraph V) :
    multiComponentCount G 0 = sigma G := by
  classical
  unfold multiComponentCount sigma
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  refine Finset.card_bij (fun π _ ↦ π) ?_ ?_ ?_
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem, mem_badVertices] at hπ ⊢
    exact (isSuccessiveOrdering_iff_no_badVertex G π).mpr hπ
  · intro _ _ _ _ h
    exact h
  · intro π hπ
    refine ⟨π, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem, mem_badVertices] at hπ ⊢
    exact (isSuccessiveOrdering_iff_no_badVertex G π).mp hπ

/-- The set of bad vertices of any linear ordering is an independent set of $G$. -/
theorem isIndepSet_badVertices (G : SimpleGraph V) (π : VertexOrdering V) :
    G.IsIndepSet (badVertices G π : Set V) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_badVertices] at hu hv
  have h1 : π.symm u < π.symm v := hu.2 v hadj
  have h2 : π.symm v < π.symm u := hv.2 u hadj.symm
  exact lt_asymm h1 h2

/-- When $V$ is nonempty, strictly fewer than $|V|$ vertices can be bad in any ordering
(since the first vertex is never bad). -/
theorem card_badVertices_lt [Nonempty V] (G : SimpleGraph V) (π : VertexOrdering V) :
    (badVertices G π).card < Fintype.card V := by
  have h0 : π ⟨0, Fintype.card_pos⟩ ∉ badVertices G π := by
    simp [IsBadVertex]
  exact Finset.card_lt_card ⟨Finset.subset_univ _, fun h ↦ h0 (h (Finset.mem_univ _))⟩

/-- The number of bad vertices in any ordering cannot exceed the independence number
$\alpha(G)$. -/
theorem card_badVertices_le_indepNum (G : SimpleGraph V) (π : VertexOrdering V) :
    (badVertices G π).card ≤ G.indepNum :=
  (isIndepSet_badVertices G π).card_le_indepNum

/-- For a nonempty graph, the counts $A_k(G)$ ($0 \le k < |V|$) partition all $|V|!$ vertex
orderings. -/
theorem sum_multiComponentCount_eq_factorial [Nonempty V] (G : SimpleGraph V) :
    ∑ k ∈ Finset.range (Fintype.card V), multiComponentCount G k = (Fintype.card V)! := by
  unfold multiComponentCount
  let _ := Classical.decEq V
  let _ := Classical.propDecidable
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  rw [← Finset.card_biUnion]
  · have hcard : ((Finset.range (Fintype.card V)).biUnion fun k ↦
        Finset.univ.filter fun π : VertexOrdering V ↦ (badVertices G π).card = k).card =
        (Finset.univ : Finset (VertexOrdering V)).card := by
      congr 1
      ext π
      simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨(badVertices G π).card, card_badVertices_lt G π, rfl⟩
    exact hcard.trans (card_vertexOrdering V)
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun π hpi hpj ↦ ?_
    rw [mem_filter] at hpi hpj
    exact hij (hpi.2.symm.trans hpj.2)

/-- In a multi-seed connected assembly sequence starting from a nonempty independent seed set $S$,
the set of bad vertices is precisely $S \setminus \{\pi(0)\}$. -/
theorem badVertices_eq_erase_first_of_isMultiSeedConnected [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (hSne : S.Nonempty) {π : VertexOrdering V}
    (hπ : IsMultiSeedConnected G S π) :
    badVertices G π = S.erase (π ⟨0, lt_of_lt_of_le (Finset.card_pos.mpr hSne)
      (Finset.card_le_univ S)⟩) := by
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hV_pos : 0 < Fintype.card V := lt_of_lt_of_le (Finset.card_pos.mpr hSne) hS_le
  have hpref_eq : prefixSet π S.card = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [mem_prefixSet] at hv
      have hmem := hπ.1 (π.symm v) hv
      simpa using hmem
    · rw [card_prefixSet_of_le π hS_le]
  ext v
  simp only [mem_badVertices, Finset.mem_erase]
  constructor
  · rintro ⟨hpos, hbad⟩
    have hv_ne0 : v ≠ π ⟨0, hV_pos⟩ := by
      intro heq
      have : (π.symm v : ℕ) = 0 := by
        simpa using congrArg (fun x : V ↦ (π.symm x : ℕ)) heq
      omega
    refine ⟨hv_ne0, ?_⟩
    by_contra hvS
    have hv_not_pref : v ∉ prefixSet π S.card := hpref_eq.symm ▸ hvS
    rw [mem_prefixSet, not_lt] at hv_not_pref
    obtain ⟨u, hadj, hult⟩ := hπ.2 (π.symm v) hv_not_pref
    rw [π.apply_symm_apply] at hadj
    exact not_lt_of_gt hult (hbad u hadj)
  · rintro ⟨hv_ne0, hvS⟩
    have hv_pref : (π.symm v : ℕ) < S.card := by
      rw [← mem_prefixSet, hpref_eq]
      exact hvS
    refine ⟨?_, ?_⟩
    · by_contra hzero
      rw [not_lt, Nat.le_zero] at hzero
      apply hv_ne0
      have hfin : π.symm v = ⟨0, hV_pos⟩ := Fin.ext hzero
      simpa using congrArg π hfin
    · intro u hadj
      have hu_not_S : u ∉ S := fun huS ↦ hS hvS huS (G.ne_of_adj hadj) hadj
      have hu_ge : S.card ≤ (π.symm u : ℕ) := by
        rw [← not_lt, ← mem_prefixSet, hpref_eq]
        exact hu_not_S
      exact Fin.lt_def.mpr (lt_of_lt_of_le hv_pref hu_ge)

end StructuralProperties

end Papers.arxiv_2607_11923

end
