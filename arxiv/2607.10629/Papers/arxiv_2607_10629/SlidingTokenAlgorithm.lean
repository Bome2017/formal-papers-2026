module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, "Independent Set
   Reconfiguration via Dilworth Decompositions", arXiv:2607.10629 (v2),
   https://arxiv.org/abs/2607.10629v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10629.SlidingTokenCanonical

/-!
# Section 4 (Part 5): Computable BFS Characterization of $M_I(v)$ and Algorithm 2

This module completes the algorithmic formalization of Section 4 (`st.tex:3`, `25-30`, `130-134`)
and Theorem 3 of Ziad Ismaili Alaoui, *Independent Set Reconfiguration via
Dilworth Decompositions* (`arXiv:2607.10629v2`), in Lean with standard Lean axioms:

1. **Graph-theoretic connected-component characterization of $M_I(v)$ (`st.tex:3`, `130`)**:
   Deleting all other tokens $t \in I \setminus \{v\}$ together with their closed neighborhoods
   $\Gamma[t]$ yields the free vertex set `freeVertices G I v`. We prove that for any independent
   set $I$ and token $v \in I$, $u \in M_I(v)$ holds if and only if $u \in \mathrm{freeVertices}\,
   G\, I\, v$ lies in the connected component of $v$ in the induced subgraph
   `G.induce (freeVertices G I v : Set V)` (`mem_reachableDestST_iff_reachable_induce`).
2. **Computable BFS construction of $M_I(v)$ (`reachableDestSTComp`)**:
   Iterating `Fintype.card V` frontier-expansion steps inside `freeVertices G I v` computes
   `reachableDestST G I v` without classical choice (`reachableDestSTComp_eq_reachableDestST`) and
   provides a computable `Decidable` instance for `MemReachableDestST G I v`.
3. **Computable Algorithm 2 (`canonicalAlgSTComp`, `decideSlidingTokenComp`)**:
   Every subroutine of Algorithm 2 (`leftNormaliseSTComp`, `transferAToBSTComp`,
   `transferBToASTComp`, `halfPassAToBComp`, `halfPassBToAComp`, `passSTComp`, `canonicalAlgSTComp`,
   and `decideSlidingTokenComp`) is defined computably for any `[DecidableRel G.Adj]`, proved
   extensionally equal to its specification in `SlidingTokenLeftNorm`–`SlidingTokenCanonical`,
   accompanied by explicit polynomial pass/transfer bounds (`st.tex:130-132`) and executable
   verification on the 12-vertex Figure 1 threshold signed graph (`figIntroGraph`).

## Source correspondence

- `st.tex:3`, `130` — connected-component characterization and $O(n^2)$ computation of $M_I(v)$.
- `st.tex:25-30` — Algorithm 2 (`\textsc{Sliding-Token-Reachability}` and `Canonical`).
- `st.tex:130-134`, `intro.tex:81-84` — $O(k)$ transfers per half-pass, $O(kn)$ bound on
  non-terminal passes, and Theorem 3: computable polynomial-time Sliding Token
  decision procedure on Dilworth-2 and threshold signed graphs
  (`exists_decideSlidingTokenComp_of_isThresholdSignedGraph`).
-/

@[expose] public section

namespace Papers.arxiv_2607_10629

open SimpleGraph

variable {V : Type*}

/-! ### 1. Induced-Subgraph Connected-Component Characterization of $M_I(v)$ (`st.tex:3`, `130`) -/

/-- The finite set of vertices remaining after deleting every other token $t \in I \setminus \{v\}$
and its closed neighborhood $\Gamma[t]$. -/
def freeVertices [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (v : V) : Finset V :=
  Finset.univ.filter (fun u ↦ ∀ t ∈ I.erase v, u ≠ t ∧ ¬ G.Adj u t)

theorem freeVertices_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (v : V) :
    freeVertices G I v = Finset.univ.filter (fun u ↦ ∀ t ∈ I.erase v, u ≠ t ∧ ¬ G.Adj u t) := by
  unfold freeVertices; rfl

@[simp, grind =] theorem mem_freeVertices [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I : Finset V} {v u : V} :
    u ∈ freeVertices G I v ↔ ∀ t ∈ I.erase v, u ≠ t ∧ ¬ G.Adj u t := by
  simp [freeVertices]

theorem mem_freeVertices_iff_forall_notMem_closedNeighborhood [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V} {v u : V} :
    u ∈ freeVertices G I v ↔ ∀ t ∈ I.erase v, u ∉ closedNeighborhood G t := by
  simp only [mem_freeVertices, mem_closedNeighborhood, not_or]
  constructor
  · intro h t ht; exact ⟨(h t ht).1, fun hadj ↦ (h t ht).2 hadj.symm⟩
  · intro h t ht; exact ⟨(h t ht).1, fun hadj ↦ (h t ht).2 hadj.symm⟩

theorem self_mem_freeVertices [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {v : V} (hv : v ∈ I) :
    v ∈ freeVertices G I v := by
  rw [mem_freeVertices]
  intro t ht
  rcases Finset.mem_erase.mp ht with ⟨htv, htI⟩
  exact ⟨htv.symm, hI hv htI htv.symm⟩

theorem isIndepSet_insert_erase_and_notMem_iff_mem_freeVertices [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {v u : V} :
    (G.IsIndepSet ((insert u (I.erase v) : Finset V) : Set V) ∧ u ∉ I.erase v) ↔
      u ∈ freeVertices G I v := by
  rw [mem_freeVertices]
  constructor
  · rintro ⟨hInd, hu_not⟩ t ht
    have hut : u ≠ t := fun h ↦ hu_not (h ▸ ht)
    exact ⟨hut, hInd (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem ht) hut⟩
  · intro hfree
    refine ⟨?_, fun hu_er ↦ (hfree u hu_er).1 rfl⟩
    intro a ha b hb hab hadj
    rcases Finset.mem_insert.mp ha with rfl | ha_er
    · rcases Finset.mem_insert.mp hb with rfl | hb_er
      · exact hab rfl
      · exact (hfree b hb_er).2 hadj
    · rcases Finset.mem_insert.mp hb with rfl | hb_er
      · exact (hfree a ha_er).2 hadj.symm
      · exact hI (Finset.mem_of_mem_erase ha_er) (Finset.mem_of_mem_erase hb_er) hab hadj

/-- On any independent set $I$, a single-token slide step `SingleTokenSlideStep G I v x y` holds
if and only if $x$ and $y$ are adjacent vertices in `freeVertices G I v`. -/
theorem singleTokenSlideStep_iff_adj_freeVertices [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {v x y : V} :
    SingleTokenSlideStep G I v x y ↔
      G.Adj x y ∧ x ∈ freeVertices G I v ∧ y ∈ freeVertices G I v := by
  constructor
  · intro hstep
    exact ⟨hstep.1,
      (isIndepSet_insert_erase_and_notMem_iff_mem_freeVertices hI).mp
        ⟨hstep.2.1, hstep.notMem_erase_left⟩,
      (isIndepSet_insert_erase_and_notMem_iff_mem_freeVertices hI).mp
        ⟨hstep.2.2, hstep.notMem_erase_right⟩⟩
  · rintro ⟨hadj, hx, hy⟩
    exact ⟨hadj,
      ((isIndepSet_insert_erase_and_notMem_iff_mem_freeVertices hI).mpr hx).1,
      ((isIndepSet_insert_erase_and_notMem_iff_mem_freeVertices hI).mpr hy).1⟩

/-- **Graph-Theoretic Connected-Component Characterization of $M_I(v)$ (`st.tex:3`, `130`)**:
For any independent set $I$ and token $v \in I$, a vertex $u$ belongs to $M_I(v)$
(`reachableDestST G I v`) if and only if $u$ lies in `freeVertices G I v` (surviving elimination of
all other tokens $t \in I \setminus \{v\}$ and their neighborhoods) and belongs to the connected
component of $v$ in the induced subgraph `G.induce (freeVertices G I v : Set V)`. -/
theorem mem_reachableDestST_iff_reachable_induce [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {v u : V} (hv : v ∈ I) :
    u ∈ reachableDestST G I v ↔
      ∃ hu : u ∈ freeVertices G I v,
        (G.induce (freeVertices G I v : Set V)).Reachable
          ⟨v, self_mem_freeVertices hI hv⟩ ⟨u, hu⟩ := by
  rw [mem_reachableDestST, memReachableDestST_iff]
  constructor
  · rintro ⟨_, _, hrel⟩
    have hgen : ∀ x : V, Relation.ReflTransGen (SingleTokenSlideStep G I v) v x →
        ∃ hx : x ∈ freeVertices G I v,
          (G.induce (freeVertices G I v : Set V)).Reachable
            ⟨v, self_mem_freeVertices hI hv⟩ ⟨x, hx⟩ := by
      intro x hx
      induction hx with
      | refl => exact ⟨self_mem_freeVertices hI hv, Reachable.refl _⟩
      | tail _ hstep ih =>
        rcases ih with ⟨hb_free, hreach⟩
        rcases (singleTokenSlideStep_iff_adj_freeVertices hI).mp hstep with ⟨hadj, _, hc_free⟩
        exact ⟨hc_free, hreach.trans (Adj.reachable (show (G.induce _).Adj ⟨_, hb_free⟩ ⟨_, hc_free⟩
          from hadj))⟩
    exact hgen u hrel
  · rintro ⟨hu, hreach⟩
    refine ⟨hI, hv, ?_⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    have hgen : ∀ a b : {x : V // x ∈ (freeVertices G I v : Set V)},
        Relation.ReflTransGen (G.induce (freeVertices G I v : Set V)).Adj a b →
        Relation.ReflTransGen (SingleTokenSlideStep G I v) a.1 b.1 := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hadj ih =>
        exact ih.tail ((singleTokenSlideStep_iff_adj_freeVertices hI).mpr ⟨hadj, by simp,
          by simp⟩)
    exact hgen ⟨v, self_mem_freeVertices hI hv⟩ ⟨u, hu⟩ hreach

/-! ### 2. Computable BFS Construction of $M_I(v)$ -/

/-- One breadth-first frontier expansion step inside `S : Finset V`, adding all vertices of `S`
adjacent in `G` to at least one vertex in `acc`. -/
def bfsStep [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S acc : Finset V) : Finset V :=
  acc ∪ S.filter (fun w ↦ ∃ x ∈ acc, G.Adj x w)

/-- Iterated BFS expansion for `k` rounds inside `S`. -/
def bfsIter [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ → Finset V → Finset V
  | 0, acc => acc
  | k + 1, acc => bfsIter G S k (bfsStep G S acc)

private theorem subset_bfsStep [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S acc : Finset V) : acc ⊆ bfsStep G S acc :=
  Finset.subset_union_left

private theorem bfsStep_mono [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {acc₁ acc₂ : Finset V} (h : acc₁ ⊆ acc₂) :
    bfsStep G S acc₁ ⊆ bfsStep G S acc₂ := by
  intro w hw
  rcases Finset.mem_union.mp hw with hw₁ | hw₂
  · exact Finset.mem_union_left _ (h hw₁)
  · rcases Finset.mem_filter.mp hw₂ with ⟨hwS, x, hx, hadj⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, x, h hx, hadj⟩)

private theorem bfsIter_mono [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (k : ℕ) {acc₁ acc₂ : Finset V} (h : acc₁ ⊆ acc₂) :
    bfsIter G S k acc₁ ⊆ bfsIter G S k acc₂ := by
  induction k generalizing acc₁ acc₂ with
  | zero => exact h
  | succ k ih => exact ih (bfsStep_mono G S h)

private theorem subset_bfsIter [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (k : ℕ) (acc : Finset V) :
    acc ⊆ bfsIter G S k acc := by
  induction k generalizing acc with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact (subset_bfsStep G S acc).trans (ih _)

private theorem bfsIter_succ_eq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (k : ℕ) (acc : Finset V) :
    bfsIter G S (k + 1) acc = bfsStep G S (bfsIter G S k acc) := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih => exact ih (bfsStep G S acc)

private theorem bfsIter_mem_of_walk [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {a b : {x : V // x ∈ (S : Set V)}}
    (p : (G.induce (S : Set V)).Walk a b) :
    b.1 ∈ bfsIter G S p.length {a.1} := by
  induction p with
  | nil => exact Finset.mem_singleton_self _
  | @cons u v w hadj p ih =>
    have hstep : v.1 ∈ bfsStep G S {u.1} := by
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp, u.1,
        Finset.mem_singleton_self _, hadj⟩)
    have hsub : ({v.1} : Finset V) ⊆ bfsStep G S {u.1} := Finset.singleton_subset_iff.mpr hstep
    exact bfsIter_mono G S p.length hsub ih

private theorem bfsIter_le_mono [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (acc : Finset V) :
    bfsIter G S k₁ acc ⊆ bfsIter G S k₂ acc := by
  induction hk with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    rw [bfsIter_succ_eq]
    exact ih.trans (subset_bfsStep G S _)

private theorem reachable_induce_of_mem_bfsIter [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) (k : ℕ) :
    ∀ u ∈ bfsIter G S k {v},
      ∃ hu : u ∈ S, (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
  induction k with
  | zero =>
    intro u hu
    rcases Finset.mem_singleton.mp hu with rfl
    exact ⟨hv, Reachable.refl _⟩
  | succ k ih =>
    rw [bfsIter_succ_eq]
    intro u hu
    rcases Finset.mem_union.mp hu with hu_prev | hu_new
    · exact ih u hu_prev
    · rcases Finset.mem_filter.mp hu_new with ⟨huS, x, hx_prev, hadj⟩
      rcases ih x hx_prev with ⟨hxS, hreach⟩
      exact ⟨huS, hreach.trans (Adj.reachable (show (G.induce _).Adj ⟨x, hxS⟩ ⟨u, huS⟩ from hadj))⟩

/-- Computable $O(n^2)$ construction of the single-token reachable destination set $M_I(v)$ via
BFS inside `freeVertices G I v`, directly implementing `st.tex:3`, `130`. -/
def reachableDestSTComp [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (v : V) : Finset V :=
  if G.IsIndepSet (I : Set V) ∧ v ∈ I then
    bfsIter G (freeVertices G I v) (Fintype.card V) {v}
  else ∅

theorem reachableDestSTComp_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (v : V) :
    reachableDestSTComp G I v =
      if G.IsIndepSet (I : Set V) ∧ v ∈ I then
        bfsIter G (freeVertices G I v) (Fintype.card V) {v}
      else ∅ := by
  unfold reachableDestSTComp; rfl

/-- Exact extensional equality between the computable BFS implementation `reachableDestSTComp` and
the relational specification `reachableDestST`. -/
theorem reachableDestSTComp_eq_reachableDestST [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (v : V) :
    reachableDestSTComp G I v = reachableDestST G I v := by
  unfold reachableDestSTComp
  split_ifs with h
  · rcases h with ⟨hI, hv⟩
    ext u
    rw [mem_reachableDestST_iff_reachable_induce hI hv]
    constructor
    · intro hu
      exact reachable_induce_of_mem_bfsIter (self_mem_freeVertices hI hv) (Fintype.card V) u hu
    · rintro ⟨hu, hreach⟩
      rcases hreach.exists_isPath with ⟨p, hp⟩
      have hlen : p.length ≤ Fintype.card V := by
        have h1 : p.length + 1 = p.support.length := by simp
        have h2 : p.support.length ≤ Fintype.card {x : V // x ∈ (freeVertices G I v : Set V)} := by
          simpa using hp.support_nodup.length_le_card
        have h3 : Fintype.card {x : V // x ∈ (freeVertices G I v : Set V)} ≤ Fintype.card V :=
          Fintype.card_subtype_le _
        omega
      exact bfsIter_le_mono G (freeVertices G I v) hlen {v} (bfsIter_mem_of_walk p)
  · ext u
    simp only [Finset.notMem_empty, mem_reachableDestST, memReachableDestST_iff, false_iff]
    intro hmem
    exact h ⟨hmem.1, hmem.2.1⟩

/-- Computable `Decidable` instance for single-token reachability $u \in M_I(v)$ via
`reachableDestSTComp`. -/
def decidableMemReachableDestST [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (v u : V) : Decidable (MemReachableDestST G I v u) :=
  decidable_of_iff (u ∈ reachableDestSTComp G I v)
    (by rw [reachableDestSTComp_eq_reachableDestST, mem_reachableDestST])

/-! ### 3. Computable Algorithm 2 (`Canonical` and `Sliding-Token-Reachability`) -/

namespace Dilworth2Decomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Dilworth2Decomposition G)

/-- Computable single-step left-normalisation on chain $A$. -/
def leftNormaliseChainAComp (I : Finset V) : Finset V :=
  if h : G.IsIndepSet (I : Set V) ∧ 0 < D.countA I then
    let rA := D.tokenAt I (D.countA I - 1)
      (lt_of_lt_of_le (Nat.sub_lt h.2 Nat.one_pos) (D.countA_le_card I))
    insert (D.leftmostA (reachableDestSTComp G I rA) rA) (I.erase rA)
  else I

/-- Computable single-step left-normalisation on chain $B$. -/
def leftNormaliseChainBComp (I : Finset V) : Finset V :=
  if h : G.IsIndepSet (I : Set V) ∧ D.countA I < I.card then
    let rB := D.tokenAt I (D.countA I) h.2
    insert (D.leftmostB (reachableDestSTComp G I rB) rB) (I.erase rB)
  else I

/-- Computable combined single step of two-chain left-normalisation. -/
def leftNormaliseStepComp (I : Finset V) : Finset V :=
  D.leftNormaliseChainBComp (D.leftNormaliseChainAComp I)

/-- Computable fuel-bounded loop for two-chain left-normalisation. -/
def leftNormaliseLoopComp : ℕ → Finset V → Finset V
  | 0, I => I
  | fuel + 1, I =>
    let I' := D.leftNormaliseStepComp I
    if I' = I then I else leftNormaliseLoopComp fuel I'

/-- Computable two-chain left-normalisation operator matching `D.leftNormaliseST`. -/
def leftNormaliseSTComp (I : Finset V) : Finset V :=
  D.leftNormaliseLoopComp (I.card * Fintype.card V) I

theorem leftNormaliseChainAComp_eq (I : Finset V) :
    D.leftNormaliseChainAComp I = D.leftNormaliseChainA I := by
  unfold leftNormaliseChainAComp
  split_ifs with h
  · dsimp only
    rw [(D.leftNormaliseChainA_of_pos h.1 h.2).1, reachableDestSTComp_eq_reachableDestST]
  · exact (D.leftNormaliseChainA_of_not h).symm

theorem leftNormaliseChainBComp_eq (I : Finset V) :
    D.leftNormaliseChainBComp I = D.leftNormaliseChainB I := by
  unfold leftNormaliseChainBComp
  split_ifs with h
  · dsimp only
    rw [(D.leftNormaliseChainB_of_lt h.1 h.2).1, reachableDestSTComp_eq_reachableDestST]
  · exact (D.leftNormaliseChainB_of_not h).symm

theorem leftNormaliseStepComp_eq (I : Finset V) :
    D.leftNormaliseStepComp I = D.leftNormaliseStep I := by
  unfold leftNormaliseStepComp
  rw [D.leftNormaliseStep_def, D.leftNormaliseChainAComp_eq, D.leftNormaliseChainBComp_eq]

theorem leftNormaliseLoopComp_eq (fuel : ℕ) (I : Finset V) :
    D.leftNormaliseLoopComp fuel I = D.leftNormaliseLoop fuel I := by
  induction fuel generalizing I with
  | zero => exact (D.leftNormaliseLoop_zero I).symm
  | succ fuel ih =>
    unfold leftNormaliseLoopComp
    rw [D.leftNormaliseLoop_succ]
    simp only [D.leftNormaliseStepComp_eq]
    split_ifs
    · rfl
    · exact ih _

theorem leftNormaliseSTComp_eq (I : Finset V) :
    D.leftNormaliseSTComp I = D.leftNormaliseST I := by
  unfold leftNormaliseSTComp
  rw [D.leftNormaliseST_def]
  exact D.leftNormaliseLoopComp_eq (I.card * Fintype.card V) I

/-- Computable Boolean check for `D.CanTransferAToBST I`. -/
def canTransferAToBSTBool (I : Finset V) : Bool :=
  if hA : 0 < D.countA I then
    let rA := D.tokenAt I (D.countA I - 1)
      (lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I))
    decide ((reachableDestSTComp G I rA ∩ D.setB).Nonempty)
  else false

theorem canTransferAToBSTBool_eq_true_iff (I : Finset V) :
    D.canTransferAToBSTBool I = true ↔ D.CanTransferAToBST I := by
  unfold canTransferAToBSTBool
  rw [D.canTransferAToBST_iff]
  split_ifs with hA
  · simp only [decide_eq_true_eq, reachableDestSTComp_eq_reachableDestST]
    exact ⟨fun h ↦ ⟨hA, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [hA]

/-- Computable single-token $A \to B$ transfer slide. -/
def transferSlideAToBSTComp (I : Finset V) : Finset V :=
  if hA : 0 < D.countA I then
    let hm : D.countA I - 1 < I.card :=
      lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
    let rA := D.tokenAt I (D.countA I - 1) hm
    let dest := reachableDestSTComp G I rA
    if (dest ∩ D.setB).Nonempty then
      insert (D.leftmostB dest rA) (I.erase rA)
    else I
  else I

/-- Computable greedy $A \to B$ transfer step followed by two-chain left-normalisation. -/
def transferAToBSTComp (I : Finset V) : Finset V :=
  if D.canTransferAToBSTBool I then D.leftNormaliseSTComp (D.transferSlideAToBSTComp I) else I

theorem transferSlideAToBSTComp_eq (I : Finset V) :
    D.transferSlideAToBSTComp I = D.transferSlideAToBST I := by
  unfold transferSlideAToBSTComp
  by_cases hcan : D.CanTransferAToBST I
  · rw [D.transferSlideAToBST_of_can hcan]
    rcases (D.canTransferAToBST_iff I).mp hcan with ⟨hA, hne⟩
    simp only [hA, ↓reduceDIte, reachableDestSTComp_eq_reachableDestST, hne, ↓reduceIte]
  · rw [D.transferSlideAToBST_of_not_can hcan]
    dsimp only
    split_ifs with hA hne
    · exfalso
      rw [reachableDestSTComp_eq_reachableDestST] at hne
      exact hcan ((D.canTransferAToBST_iff I).mpr ⟨hA, hne⟩)
    · rfl
    · rfl

theorem transferAToBSTComp_eq (I : Finset V) :
    D.transferAToBSTComp I = D.transferAToBST I := by
  unfold transferAToBSTComp
  by_cases hcan : D.CanTransferAToBST I
  · have hb : D.canTransferAToBSTBool I = true := (D.canTransferAToBSTBool_eq_true_iff I).mpr hcan
    rw [D.transferAToBST_of_can hcan]
    simp only [hb, ↓reduceIte, D.transferSlideAToBSTComp_eq, D.leftNormaliseSTComp_eq]
  · have hb : D.canTransferAToBSTBool I = false := by
      cases h : D.canTransferAToBSTBool I
      · rfl
      · exact (hcan ((D.canTransferAToBSTBool_eq_true_iff I).mp h)).elim
    rw [D.transferAToBST_of_not_can hcan]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]

/-- Computable Boolean check for `D.CanTransferBToAST I`. -/
def canTransferBToASTBool (I : Finset V) : Bool :=
  if hB : D.countA I < I.card then
    let rB := D.tokenAt I (D.countA I) hB
    decide ((reachableDestSTComp G I rB ∩ D.setA).Nonempty)
  else false

theorem canTransferBToASTBool_eq_true_iff (I : Finset V) :
    D.canTransferBToASTBool I = true ↔ D.CanTransferBToAST I := by
  unfold canTransferBToASTBool
  rw [D.canTransferBToAST_iff]
  split_ifs with hB
  · simp only [decide_eq_true_eq, reachableDestSTComp_eq_reachableDestST]
    exact ⟨fun h ↦ ⟨hB, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [hB]

/-- Computable single-token $B \to A$ transfer slide. -/
def transferSlideBToASTComp (I : Finset V) : Finset V :=
  if hB : D.countA I < I.card then
    let rB := D.tokenAt I (D.countA I) hB
    let dest := reachableDestSTComp G I rB
    if (dest ∩ D.setA).Nonempty then
      insert (D.leftmostA dest rB) (I.erase rB)
    else I
  else I

/-- Computable greedy $B \to A$ transfer step followed by two-chain left-normalisation. -/
def transferBToASTComp (I : Finset V) : Finset V :=
  if D.canTransferBToASTBool I then D.leftNormaliseSTComp (D.transferSlideBToASTComp I) else I

theorem transferSlideBToASTComp_eq (I : Finset V) :
    D.transferSlideBToASTComp I = D.transferSlideBToAST I := by
  unfold transferSlideBToASTComp
  by_cases hcan : D.CanTransferBToAST I
  · rw [D.transferSlideBToAST_of_can hcan]
    rcases (D.canTransferBToAST_iff I).mp hcan with ⟨hB, hne⟩
    simp only [hB, ↓reduceDIte, reachableDestSTComp_eq_reachableDestST, hne, ↓reduceIte]
  · rw [D.transferSlideBToAST_of_not_can hcan]
    dsimp only
    split_ifs with hB hne
    · exfalso
      rw [reachableDestSTComp_eq_reachableDestST] at hne
      exact hcan ((D.canTransferBToAST_iff I).mpr ⟨hB, hne⟩)
    · rfl
    · rfl

theorem transferBToASTComp_eq (I : Finset V) :
    D.transferBToASTComp I = D.transferBToAST I := by
  unfold transferBToASTComp
  by_cases hcan : D.CanTransferBToAST I
  · have hb : D.canTransferBToASTBool I = true := (D.canTransferBToASTBool_eq_true_iff I).mpr hcan
    rw [D.transferBToAST_of_can hcan]
    simp only [hb, ↓reduceIte, D.transferSlideBToASTComp_eq, D.leftNormaliseSTComp_eq]
  · have hb : D.canTransferBToASTBool I = false := by
      cases h : D.canTransferBToASTBool I
      · rfl
      · exact (hcan ((D.canTransferBToASTBool_eq_true_iff I).mp h)).elim
    rw [D.transferBToAST_of_not_can hcan]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]

/-- Computable bounded loop executing greedy $A \to B$ transfers until none is possible. -/
def halfPassAToBLoopComp : ℕ → Finset V → Finset V
  | 0, S => S
  | fuel + 1, S =>
    if D.canTransferAToBSTBool S then
      halfPassAToBLoopComp fuel (D.transferAToBSTComp S)
    else S

/-- Computable bounded loop executing greedy $B \to A$ transfers until none is possible. -/
def halfPassBToALoopComp : ℕ → Finset V → Finset V
  | 0, S => S
  | fuel + 1, S =>
    if D.canTransferBToASTBool S then
      halfPassBToALoopComp fuel (D.transferBToASTComp S)
    else S

/-- Computable $A \to B$ half-pass matching `D.halfPassAToB` (at most `I.card` transfers). -/
def halfPassAToBComp (I : Finset V) : Finset V :=
  D.halfPassAToBLoopComp I.card (D.leftNormaliseSTComp I)

/-- Computable $B \to A$ half-pass matching `D.halfPassBToA` (at most `I.card` transfers). -/
def halfPassBToAComp (I : Finset V) : Finset V :=
  D.halfPassBToALoopComp I.card (D.leftNormaliseSTComp I)

/-- Computable full pass matching `D.passST`. -/
def passSTComp (I : Finset V) : Finset V :=
  D.halfPassBToALoopComp I.card (D.halfPassAToBComp I)

theorem halfPassAToBLoopComp_eq (fuel : ℕ) (S : Finset V) :
    D.halfPassAToBLoopComp fuel S = D.halfPassAToBLoop fuel S := by
  induction fuel generalizing S with
  | zero => exact (D.halfPassAToBLoop_zero S).symm
  | succ fuel ih =>
    unfold halfPassAToBLoopComp
    rw [D.halfPassAToBLoop_succ]
    by_cases hcan : D.CanTransferAToBST S
    · have hb := (D.canTransferAToBSTBool_eq_true_iff S).mpr hcan
      simp only [hb, ↓reduceIte, hcan, D.transferAToBSTComp_eq]
      exact ih _
    · have hb : D.canTransferAToBSTBool S = false := by
        cases h : D.canTransferAToBSTBool S
        · rfl
        · exact (hcan ((D.canTransferAToBSTBool_eq_true_iff S).mp h)).elim
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hcan]

theorem halfPassBToALoopComp_eq (fuel : ℕ) (S : Finset V) :
    D.halfPassBToALoopComp fuel S = D.halfPassBToALoop fuel S := by
  induction fuel generalizing S with
  | zero => exact (D.halfPassBToALoop_zero S).symm
  | succ fuel ih =>
    unfold halfPassBToALoopComp
    rw [D.halfPassBToALoop_succ]
    by_cases hcan : D.CanTransferBToAST S
    · have hb := (D.canTransferBToASTBool_eq_true_iff S).mpr hcan
      simp only [hb, ↓reduceIte, hcan, D.transferBToASTComp_eq]
      exact ih _
    · have hb : D.canTransferBToASTBool S = false := by
        cases h : D.canTransferBToASTBool S
        · rfl
        · exact (hcan ((D.canTransferBToASTBool_eq_true_iff S).mp h)).elim
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hcan]

theorem halfPassAToBComp_eq (I : Finset V) : D.halfPassAToBComp I = D.halfPassAToB I := by
  unfold halfPassAToBComp
  rw [D.halfPassAToB_def, D.leftNormaliseSTComp_eq, D.halfPassAToBLoopComp_eq]

theorem halfPassBToAComp_eq (I : Finset V) : D.halfPassBToAComp I = D.halfPassBToA I := by
  unfold halfPassBToAComp
  rw [D.halfPassBToA_def, D.leftNormaliseSTComp_eq, D.halfPassBToALoopComp_eq]

theorem passSTComp_eq (I : Finset V) : D.passSTComp I = D.passST I := by
  unfold passSTComp
  rw [D.passST_def, D.halfPassAToBComp_eq, D.halfPassBToALoopComp_eq]

/-- Computable bounded-fuel loop of `Canonical`, running `D.passSTComp` until a pass leaves the
configuration unchanged. -/
def canonicalAlgLoopSTComp : ℕ → Finset V → Finset V
  | 0, I => I
  | fuel + 1, I =>
    let I' := D.passSTComp I
    if I' = I then I else canonicalAlgLoopSTComp fuel I'

/-- Exact count of non-terminal passes executed by `canonicalAlgLoopSTComp` within `fuel` steps. -/
def canonicalPassCountLoopST : ℕ → Finset V → ℕ
  | 0, _ => 0
  | fuel + 1, I =>
    let I' := D.passSTComp I
    if I' = I then 0 else 1 + canonicalPassCountLoopST fuel I'

/-- Computable `Canonical` procedure for Sliding Token (`st.tex:25-30`, `130-132`),
executing at most $|I| \cdot |V| = O(kn)$ non-terminal passes. -/
def canonicalAlgSTComp (I : Finset V) : Finset V :=
  D.canonicalAlgLoopSTComp (I.card * Fintype.card V) I

/-- Exact number of non-terminal passes performed by `D.canonicalAlgSTComp I`. -/
def canonicalPassCountST (I : Finset V) : ℕ :=
  D.canonicalPassCountLoopST (I.card * Fintype.card V) I

theorem canonicalAlgLoopSTComp_eq (fuel : ℕ) (I : Finset V) :
    D.canonicalAlgLoopSTComp fuel I = D.canonicalAlgLoopST fuel I := by
  induction fuel generalizing I with
  | zero => exact (D.canonicalAlgLoopST_zero I).symm
  | succ fuel ih =>
    unfold canonicalAlgLoopSTComp
    rw [D.canonicalAlgLoopST_succ]
    simp only [D.passSTComp_eq]
    split_ifs
    · rfl
    · exact ih _

theorem canonicalAlgSTComp_eq_canonicalAlgST (I : Finset V) :
    D.canonicalAlgSTComp I = D.canonicalAlgST I :=
  D.canonicalAlgLoopSTComp_eq (I.card * Fintype.card V) I

/-- **Correctness of Computable `Canonical` (`thm:can`, `st.tex:118-126`)**:
For every independent set $I$, the computable procedure `D.canonicalAlgSTComp I` returns the unique
maximum-weight canonical configuration `D.canonicalST I` in its reconfiguration component. -/
theorem canonicalAlgSTComp_eq_canonicalST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.canonicalAlgSTComp I = D.canonicalST I := by
  rw [D.canonicalAlgSTComp_eq_canonicalAlgST, D.canonicalAlgST_eq_canonicalST hI]

/-- On every independent set $I$, `D.canonicalAlgSTComp I` terminates at a true fixed point of
`D.passSTComp` before exhausting fuel. -/
theorem passSTComp_canonicalAlgSTComp_eq_self {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.passSTComp (D.canonicalAlgSTComp I) = D.canonicalAlgSTComp I := by
  rw [D.passSTComp_eq, D.canonicalAlgSTComp_eq_canonicalAlgST]
  exact D.passST_canonicalAlgST_eq_self hI

theorem passSTComp_iterate_canonicalPassCountLoopST (fuel : ℕ) (I : Finset V) :
    D.passSTComp^[D.canonicalPassCountLoopST fuel I] I = D.canonicalAlgLoopSTComp fuel I := by
  induction fuel generalizing I with
  | zero => rfl
  | succ fuel ih =>
    simp only [canonicalPassCountLoopST, canonicalAlgLoopSTComp]
    split_ifs with heq
    · rfl
    · rw [Nat.add_comm, Function.iterate_succ_apply]
      exact ih (D.passSTComp I)

/-- Iterating `D.passSTComp` exactly `D.canonicalPassCountST I` times starting from `I` produces
`D.canonicalAlgSTComp I`. -/
theorem passSTComp_iterate_canonicalPassCountST (I : Finset V) :
    D.passSTComp^[D.canonicalPassCountST I] I = D.canonicalAlgSTComp I :=
  D.passSTComp_iterate_canonicalPassCountLoopST (I.card * Fintype.card V) I

theorem canonicalPassCountLoopST_le_fuel (fuel : ℕ) (I : Finset V) :
    D.canonicalPassCountLoopST fuel I ≤ fuel := by
  induction fuel generalizing I with
  | zero => exact le_refl 0
  | succ fuel ih =>
    unfold canonicalPassCountLoopST
    dsimp only
    split_ifs
    · exact Nat.zero_le _
    · have := ih (D.passSTComp I); omega

/-- The number of non-terminal passes executed by `D.canonicalAlgSTComp I` is at most
$|I| \cdot |V| = O(kn)$ (`st.tex:132`). -/
theorem canonicalPassCountST_le_card_mul (I : Finset V) :
    D.canonicalPassCountST I ≤ I.card * Fintype.card V :=
  D.canonicalPassCountLoopST_le_fuel (I.card * Fintype.card V) I

/-- Computable Boolean decision procedure for Sliding Token reconfiguration (`st.tex:25-30`,
`130-134`) on any finite graph with `[DecidableRel G.Adj]` equipped with a Dilworth-2
decomposition `D`. -/
def decideSlidingTokenComp (I J : Finset V) : Bool :=
  decide (G.IsIndepSet (I : Set V)) &&
    decide (G.IsIndepSet (J : Set V)) &&
    decide (D.canonicalAlgSTComp I = D.canonicalAlgSTComp J)

/-- **Correctness of Computable `decideSlidingTokenComp`**:
`D.decideSlidingTokenComp I J = true` if and only if $I$ and $J$ are reachable from one another
under Sliding Token (`SlidingTokenReachable G I J`). -/
theorem decideSlidingTokenComp_eq_true_iff (I J : Finset V) :
    D.decideSlidingTokenComp I J = true ↔ SlidingTokenReachable G I J := by
  unfold decideSlidingTokenComp
  simp only [Bool.and_eq_true, decide_eq_true_eq, D.canonicalAlgSTComp_eq_canonicalAlgST]
  rw [D.slidingTokenReachable_iff_canonicalAlgST_eq]
  tauto

theorem decideSlidingTokenComp_eq_decideSlidingToken (I J : Finset V) :
    D.decideSlidingTokenComp I J = D.decideSlidingToken I J :=
  Bool.eq_iff_iff.mpr
    ((D.decideSlidingTokenComp_eq_true_iff I J).trans D.decideSlidingToken_eq_true_iff.symm)

/-- Computable decidability of `SlidingTokenReachable G I J` via `D.decideSlidingTokenComp`. -/
def decidableSlidingTokenReachable (I J : Finset V) : Decidable (SlidingTokenReachable G I J) :=
  decidable_of_iff (D.decideSlidingTokenComp I J = true) (D.decideSlidingTokenComp_eq_true_iff I J)

end Dilworth2Decomposition

/-! ### 4. Computable Theorem 3 (`thm:st`) and Executable Verification -/

/-- **Computable Polynomial-Time Sliding Token Decision Theorem on Dilworth-2 Graphs
(`thm:st`)**: For every finite Dilworth-2 graph $G$ with decidable adjacency, there exists a
Dilworth-2 decomposition $D$ such that the computable procedure `D.decideSlidingTokenComp` decides
`SlidingTokenReachable G I J`, and on every independent set $I$ (resp. $J$), iterating
`D.passSTComp` exactly `D.canonicalPassCountST I ≤ |I| · |V|` times reaches the true fixed point
`D.canonicalAlgSTComp I = D.canonicalST I` (`st.tex:130-134`). -/
theorem exists_decideSlidingTokenComp_of_isDilworth2Graph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsDilworth2Graph G) :
    ∃ D : Dilworth2Decomposition G, ∀ I J : Finset V,
      (D.decideSlidingTokenComp I J = true ↔ SlidingTokenReachable G I J) ∧
        (G.IsIndepSet (I : Set V) →
          D.canonicalAlgSTComp I = D.canonicalST I ∧
          D.passSTComp (D.canonicalAlgSTComp I) = D.canonicalAlgSTComp I ∧
          D.passSTComp^[D.canonicalPassCountST I] I = D.canonicalAlgSTComp I ∧
          D.canonicalPassCountST I ≤ I.card * Fintype.card V) ∧
        (G.IsIndepSet (J : Set V) →
          D.canonicalAlgSTComp J = D.canonicalST J ∧
          D.passSTComp (D.canonicalAlgSTComp J) = D.canonicalAlgSTComp J ∧
          D.passSTComp^[D.canonicalPassCountST J] J = D.canonicalAlgSTComp J ∧
          D.canonicalPassCountST J ≤ J.card * Fintype.card V) := by
  rcases nonempty_dilworth2Decomposition_iff.mpr (isDilworth2Graph_iff.mp hG) with ⟨D⟩
  exact ⟨D, fun I J ↦
    ⟨D.decideSlidingTokenComp_eq_true_iff I J,
      fun hI ↦ ⟨D.canonicalAlgSTComp_eq_canonicalST hI,
        D.passSTComp_canonicalAlgSTComp_eq_self hI,
        D.passSTComp_iterate_canonicalPassCountST I,
        D.canonicalPassCountST_le_card_mul I⟩,
      fun hJ ↦ ⟨D.canonicalAlgSTComp_eq_canonicalST hJ,
        D.passSTComp_canonicalAlgSTComp_eq_self hJ,
        D.passSTComp_iterate_canonicalPassCountST J,
        D.canonicalPassCountST_le_card_mul J⟩⟩⟩

/-- **Computable Polynomial-Time Sliding Token Decision Theorem on Threshold Signed Graphs
(`thm:st`)**: For every threshold signed graph $G$ with decidable adjacency, there exists a
Dilworth-2 decomposition $D$ such that the computable procedure `D.decideSlidingTokenComp` decides
`SlidingTokenReachable G I J` and reaches the fixed point `D.canonicalST` in at most $O(kn)$
passes. -/
theorem exists_decideSlidingTokenComp_of_isThresholdSignedGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsThresholdSignedGraph G) :
    ∃ D : Dilworth2Decomposition G, ∀ I J : Finset V,
      (D.decideSlidingTokenComp I J = true ↔ SlidingTokenReachable G I J) ∧
        (G.IsIndepSet (I : Set V) →
          D.canonicalAlgSTComp I = D.canonicalST I ∧
          D.passSTComp (D.canonicalAlgSTComp I) = D.canonicalAlgSTComp I ∧
          D.passSTComp^[D.canonicalPassCountST I] I = D.canonicalAlgSTComp I ∧
          D.canonicalPassCountST I ≤ I.card * Fintype.card V) ∧
        (G.IsIndepSet (J : Set V) →
          D.canonicalAlgSTComp J = D.canonicalST J ∧
          D.passSTComp (D.canonicalAlgSTComp J) = D.canonicalAlgSTComp J ∧
          D.passSTComp^[D.canonicalPassCountST J] J = D.canonicalAlgSTComp J ∧
          D.canonicalPassCountST J ≤ J.card * Fintype.card V) :=
  exists_decideSlidingTokenComp_of_isDilworth2Graph hG.isDilworth2Graph

/-- On the 12-vertex Figure 1 graph `figIntroGraph` (with computable adjacency
`instDecidableRelFigIntroGraphAdj`), the computable algorithm `decideSlidingTokenComp` certifies
that `{2, 6}` and `{0, 1}` are reachable under Sliding Token and share canonical configuration
`{0, 1}`. -/
theorem decideSlidingTokenComp_figIntroGraph_pair :
    figIntroDecomposition.decideSlidingTokenComp ({2, 6} : Finset (Fin 12))
        ({0, 1} : Finset (Fin 12)) = true ∧
      figIntroDecomposition.canonicalAlgSTComp ({2, 6} : Finset (Fin 12)) =
        figIntroDecomposition.canonicalAlgSTComp ({0, 1} : Finset (Fin 12)) := by
  have hpair := slidingTokenReachable_figIntroGraph_pair
  refine ⟨(figIntroDecomposition.decideSlidingTokenComp_eq_true_iff _ _).mpr hpair.1, ?_⟩
  rw [figIntroDecomposition.canonicalAlgSTComp_eq_canonicalAlgST,
    figIntroDecomposition.canonicalAlgSTComp_eq_canonicalAlgST]
  exact hpair.2.1

/-- The 4-vertex path graph $P_4$ ($0 - 1 - 2 - 3$) with computable adjacency, used to certify
direct Lean kernel execution (`rfl`) of `decideSlidingTokenComp` and `canonicalAlgSTComp`. -/
def p4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance instDecidableRelP4GraphAdj : DecidableRel p4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val)))

/-- Two-chain Dilworth-2 decomposition of $P_4$ with $A = [0, 1]$ and $B = [3, 2]$. -/
def p4Decomposition : Dilworth2Decomposition p4Graph where
  chainA := [0, 1]
  chainB := [3, 2]
  nodupA := by decide
  nodupB := by decide
  pairwiseA := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      rw [dominates_iff]
      intro w hw
      fin_cases w <;> simp [p4Graph] at hw ⊢
    · intro b hb; simp at hb
  pairwiseB := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      rw [dominates_iff]
      intro w hw
      fin_cases w <;> simp [p4Graph] at hw ⊢
    · intro b hb; simp at hb
  disjointAB := by decide
  coverAB := by decide

theorem isDilworth2Graph_p4Graph : IsDilworth2Graph p4Graph :=
  isDilworth2Graph_iff.mpr (nonempty_dilworth2Decomposition_iff.mp ⟨p4Decomposition⟩)

/-- Direct kernel-reduction witness (`decide` / `rfl`) certifying that `decideSlidingTokenComp` and
`canonicalAlgSTComp` execute purely computably on the non-trivial Dilworth-2 graph $P_4$:
`{1, 3}` and `{0, 2}` both reduce to canonical configuration `{0, 3}` and evaluate to `true`, while
`{0, 2}` and `{0}` evaluate to `false`. -/
theorem decideSlidingTokenComp_p4Graph_exec :
    p4Decomposition.decideSlidingTokenComp ({1, 3} : Finset (Fin 4)) ({0, 2} : Finset (Fin 4)) =
        true ∧
      p4Decomposition.canonicalAlgSTComp ({1, 3} : Finset (Fin 4)) = ({0, 3} : Finset (Fin 4)) ∧
      p4Decomposition.canonicalAlgSTComp ({0, 2} : Finset (Fin 4)) = ({0, 3} : Finset (Fin 4)) ∧
      p4Decomposition.decideSlidingTokenComp ({0, 2} : Finset (Fin 4)) ({0} : Finset (Fin 4)) =
        false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Papers.arxiv_2607_10629

end
