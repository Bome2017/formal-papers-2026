module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Jahanbekam, "Spanning Trees with Many
   Leaves in Graphs of Minimum Degree at Least 7", arXiv:2609.30354 (v1),
   https://arxiv.org/abs/2609.30354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30354.Algorithm

import Mathlib.Tactic.Linarith

/-!
# Computable Polynomial-Time Algorithm and Remark 11 Complexity Bounds

This module implements a fully computable deterministic realization of the multi-stage tree
expansion algorithm of Section 2 of Sogol Jahanbekam, *Spanning Trees with Many Leaves in Graphs
of Minimum Degree at Least 7* (`arXiv:2609.30354v1`), together with explicit polynomial-time
operation-count bounds formalizing Section 2 (line 95), Theorem 1 (line 40), and Remark 11
(lines 245–247).

## Main declarations

- **Computable tree state and decidable adjacency**:
  `Papers.«arxiv-2609.30354».TreeState`, `Papers.«arxiv-2609.30354».TreeState.toSubgraph`,
  `Papers.«arxiv-2609.30354».TreeState.attach`, `Papers.«arxiv-2609.30354».TreeState.expand`.
- **Computable stage search, execution, and final attachment**:
  `Papers.«arxiv-2609.30354».computeMaxDegreeVertex`,
  `Papers.«arxiv-2609.30354».findStageStep`,
  `Papers.«arxiv-2609.30354».computeStageRun`,
  `Papers.«arxiv-2609.30354».computeStageAt`,
  `Papers.«arxiv-2609.30354».computeFinalState`,
  `Papers.«arxiv-2609.30354».computableSpanningTree`,
  `Papers.«arxiv-2609.30354».computableStageRun`.
- **Polynomial-time complexity (Remark 11)**:
  `Papers.«arxiv-2609.30354».computableTotalCost`,
  `Papers.«arxiv-2609.30354».remark_polytime`.

## Source correspondence

- `jahanbekam-delta7-general.tex`, Section 2 (`\label{sec:alg}`,
  lines 75–98): `TreeState`, `computeMaxDegreeVertex`, `findStageStep`, `computeStageAt`,
  `computeFinalState`, `computableSpanningTree`.
- `jahanbekam-delta7-general.tex`, Remark 11 (lines 245–247) and
  Section 2 (line 95): `computableTotalCost`, `remark_polytime`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30354

open SimpleGraph

/-! ### 1. Computable Search Helper with Explicit Step Counter -/

section SearchHelper

/-- Linear list search returning both the first element satisfying `p` and the number of predicate
evaluations performed. -/
def findWithCost {α : Type*} (p : α → Bool) : List α → Option α × ℕ
  | [] => (none, 0)
  | a :: as =>
    if p a then
      (some a, 1)
    else
      let r := findWithCost p as
      (r.1, r.2 + 1)

theorem findWithCost_snd_le {α : Type*} (p : α → Bool) :
    ∀ l : List α, (findWithCost p l).2 ≤ l.length
  | [] => le_rfl
  | a :: as => by
    simp only [findWithCost, List.length_cons]
    split_ifs
    · omega
    · have ih := findWithCost_snd_le p as
      omega

theorem findWithCost_eq_some {α : Type*} {p : α → Bool} {a : α} :
    ∀ {l : List α}, (findWithCost p l).1 = some a → a ∈ l ∧ p a = true
  | [], h => by simp [findWithCost] at h
  | b :: bs, h => by
    simp only [findWithCost] at h
    split_ifs at h with hb
    · cases h
      exact ⟨List.mem_cons_self, hb⟩
    · obtain ⟨hmem, hp⟩ := findWithCost_eq_some h
      exact ⟨List.mem_cons_of_mem b hmem, hp⟩

theorem findWithCost_eq_none {α : Type*} {p : α → Bool} :
    ∀ {l : List α}, (findWithCost p l).1 = none → ∀ a ∈ l, p a = false
  | [], _, _, ha => nomatch ha
  | b :: bs, h, a, ha => by
    by_cases hb : p b = true
    · simp [findWithCost, hb] at h
    · have hb' : p b = false := Bool.eq_false_iff.mpr hb
      simp only [findWithCost, hb', Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp ha with rfl | hbs
      · exact hb'
      · exact findWithCost_eq_none h a hbs

end SearchHelper

/-! ### 2. Computable Rooted-Tree State `TreeState` and Equivalence with `Subgraph` -/

section TreeStateSec

variable {V : Type*}

/-- Computable rooted-subtree representation storing the active vertex finset `verts` and parent
pointer `parent : V → Option V`. -/
structure TreeState (V : Type*) where
  /-- Current vertex set `V(T)` of the subtree. -/
  verts : Finset V
  /-- Parent map: `parent v = some u` records the tree edge `{u, v}` where `u` is `v`'s parent. -/
  parent : V → Option V

namespace TreeState

/-- Underlying `G.Subgraph` determined by a `TreeState`. -/
def toSubgraph (G : SimpleGraph V) (s : TreeState V) : G.Subgraph where
  verts := (s.verts : Set V)
  Adj a b := a ∈ s.verts ∧ b ∈ s.verts ∧ G.Adj a b ∧ (s.parent a = some b ∨ s.parent b = some a)
  adj_sub h := h.2.2.1
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩

theorem toSubgraph_adj_iff (G : SimpleGraph V) (s : TreeState V) (a b : V) :
    (s.toSubgraph G).Adj a b ↔
      a ∈ s.verts ∧ b ∈ s.verts ∧ G.Adj a b ∧ (s.parent a = some b ∨ s.parent b = some a) := by
  rfl

/-- Computable decidability of adjacency in `s.toSubgraph G`. -/
instance instDecidableRelToSubgraphAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : TreeState V) : DecidableRel (s.toSubgraph G).Adj := fun a b ↦
  decidable_of_iff
    (a ∈ s.verts ∧ b ∈ s.verts ∧ G.Adj a b ∧ (s.parent a = some b ∨ s.parent b = some a))
    (toSubgraph_adj_iff G s a b).symm

/-- Computable decidability of adjacency in `(s.toSubgraph G).spanningCoe`. -/
instance instDecidableRelSpanningCoeAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : TreeState V) : DecidableRel (s.toSubgraph G).spanningCoe.Adj := fun a b ↦
  inferInstanceAs (Decidable ((s.toSubgraph G).Adj a b))

/-- Well-formedness invariant: every parent pointer links two vertices inside `s.verts` along an
edge of `G`. -/
def WellFormed (G : SimpleGraph V) (s : TreeState V) : Prop :=
  ∀ u v, s.parent u = some v → u ∈ s.verts ∧ v ∈ s.verts ∧ G.Adj v u

/-- Computable pendant attachment of a finset `S` along parent map `f`. -/
def attach [DecidableEq V] (s : TreeState V) (S : Finset V) (f : V → V) : TreeState V where
  verts := s.verts ∪ S
  parent w := if w ∈ S ∧ w ∉ s.verts then some (f w) else s.parent w

theorem wellFormed_attach [DecidableEq V] {G : SimpleGraph V} {s : TreeState V}
    (hwf : s.WellFormed G) {S : Finset V} {f : V → V}
    (hS : ∀ w ∈ S, w ∉ s.verts ∧ f w ∈ s.verts ∧ G.Adj (f w) w) :
    (s.attach S f).WellFormed G := by
  intro u v huv
  dsimp [attach] at huv ⊢
  split_ifs at huv with hu
  · cases huv
    have hspec := hS u hu.1
    exact ⟨Finset.mem_union_right _ hu.1, Finset.mem_union_left _ hspec.2.1, hspec.2.2⟩
  · obtain ⟨huV, hvV, hadj⟩ := hwf u v huv
    exact ⟨Finset.mem_union_left _ huV, Finset.mem_union_left _ hvV, hadj⟩

/-- Exact equality `(s.attach S f).toSubgraph G = attachPendant (s.toSubgraph G) S f`. -/
theorem toSubgraph_attach [DecidableEq V] {G : SimpleGraph V} {s : TreeState V}
    (hwf : s.WellFormed G) {S : Finset V} {f : V → V}
    (hS : ∀ w ∈ S, w ∉ s.verts ∧ f w ∈ s.verts ∧ G.Adj (f w) w) :
    (s.attach S f).toSubgraph G = attachPendant (s.toSubgraph G) S f := by
  have hS' : ∀ w ∈ S, w ∉ (s.toSubgraph G).verts ∧ f w ∈ (s.toSubgraph G).verts ∧ G.Adj (f w) w :=
    hS
  ext v
  · rw [mem_verts_attachPendant_of_valid hS']
    change v ∈ (s.verts ∪ S : Finset V) ↔ v ∈ s.verts ∨ v ∈ S
    exact Finset.mem_union
  · rename_i w
    rw [attachPendant_adj_of_valid hS']
    change (v ∈ s.verts ∪ S ∧ w ∈ s.verts ∪ S ∧ G.Adj v w ∧
        ((if v ∈ S ∧ v ∉ s.verts then some (f v) else s.parent v) = some w ∨
         (if w ∈ S ∧ w ∉ s.verts then some (f w) else s.parent w) = some v)) ↔
      (v ∈ s.verts ∧ w ∈ s.verts ∧ G.Adj v w ∧ (s.parent v = some w ∨ s.parent w = some v)) ∨
        (w ∈ S ∧ v = f w) ∨ (v ∈ S ∧ w = f v)
    constructor
    · rintro ⟨hvU, hwU, hadj, hpar⟩
      rcases hpar with hpv | hpw
      · split_ifs at hpv with hv
        · cases hpv
          exact Or.inr (Or.inr ⟨hv.1, rfl⟩)
        · obtain ⟨hvV, hwV, _⟩ := hwf v w hpv
          exact Or.inl ⟨hvV, hwV, hadj, Or.inl hpv⟩
      · split_ifs at hpw with hw
        · cases hpw
          exact Or.inr (Or.inl ⟨hw.1, rfl⟩)
        · obtain ⟨hwV, hvV, _⟩ := hwf w v hpw
          exact Or.inl ⟨hvV, hwV, hadj, Or.inr hpw⟩
    · rintro (⟨hvV, hwV, hadj, hpar⟩ | ⟨hwS, rfl⟩ | ⟨hvS, rfl⟩)
      · have hv_not : ¬(v ∈ S ∧ v ∉ s.verts) := fun h ↦ h.2 hvV
        have hw_not : ¬(w ∈ S ∧ w ∉ s.verts) := fun h ↦ h.2 hwV
        refine ⟨Finset.mem_union_left _ hvV, Finset.mem_union_left _ hwV, hadj, ?_⟩
        simp only [hv_not, hw_not, ↓reduceIte]
        exact hpar
      · have hspec := hS w hwS
        refine ⟨Finset.mem_union_left _ hspec.2.1, Finset.mem_union_right _ hwS, hspec.2.2,
          Or.inr ?_⟩
        simp [hwS, hspec.1]
      · have hspec := hS v hvS
        refine ⟨Finset.mem_union_right _ hvS, Finset.mem_union_left _ hspec.2.1, hspec.2.2.symm,
          Or.inl ?_⟩
        simp [hvS, hspec.1]

/-- Computable singleton tree state `{r}`. -/
def singleton (r : V) : TreeState V where
  verts := {r}
  parent _ := none

theorem wellFormed_singleton (G : SimpleGraph V) (r : V) : (singleton r).WellFormed G := by
  intro _ _ h
  cases h

theorem toSubgraph_singleton (G : SimpleGraph V) (r : V) :
    (singleton r).toSubgraph G = G.singletonSubgraph r := by
  ext v
  · simp [singleton, toSubgraph]
  · simp [singleton, toSubgraph]

variable [Fintype V] [DecidableEq V]

/-- Computable exterior vertex set `Z(s) = V \ V(s)`. -/
def extVertsC (s : TreeState V) : Finset V :=
  Finset.univ \ s.verts

theorem extVertsC_eq (G : SimpleGraph V) (s : TreeState V) :
    s.extVertsC = extVerts (s.toSubgraph G) := by
  ext v
  simp [extVertsC, toSubgraph]

/-- Computable exterior neighborhood `N_Z(v) = N_G(v) ∩ Z(s)`. -/
def nzNeighborsC (G : SimpleGraph V) [DecidableRel G.Adj] (s : TreeState V) (v : V) : Finset V :=
  (Finset.univ.filter (G.Adj v)) ∩ s.extVertsC

theorem nzNeighborsC_eq (G : SimpleGraph V) [DecidableRel G.Adj] (s : TreeState V) (v : V) :
    s.nzNeighborsC G v = nzNeighbors (s.toSubgraph G) v := by
  ext w
  simp [nzNeighborsC, extVertsC, toSubgraph]

/-- Computable degree of `v` in `s.toSubgraph G`. -/
def subDegreeC (G : SimpleGraph V) [DecidableRel G.Adj] (s : TreeState V) (v : V) : ℕ :=
  (Finset.univ.filter fun w ↦ (s.toSubgraph G).Adj v w).card

theorem subDegreeC_eq (G : SimpleGraph V) [DecidableRel G.Adj] (s : TreeState V) (v : V) :
    s.subDegreeC G v = subDegree (s.toSubgraph G) v := by
  rw [subDegreeC, subDegree_def]
  congr 1
  ext w
  simp

/-- Computable leaf finset `Y(s)` of `s.toSubgraph G`. -/
def treeLeavesC (G : SimpleGraph V) [DecidableRel G.Adj] (s : TreeState V) : Finset V :=
  s.verts.filter fun v ↦ s.subDegreeC G v = 1

theorem treeLeavesC_eq (G : SimpleGraph V) [DecidableRel G.Adj] (s : TreeState V) :
    s.treeLeavesC G = treeLeaves (s.toSubgraph G) := by
  ext v
  rw [treeLeavesC, Finset.mem_filter, subDegreeC_eq, mem_treeLeaves_iff]
  rfl

/-- Computable vertex expansion `expand(v)` on `TreeState`. -/
def expand (G : SimpleGraph V) [DecidableRel G.Adj] (s : TreeState V) (v : V) : TreeState V :=
  s.attach (s.nzNeighborsC G v) (fun _ ↦ v)

theorem wellFormed_expand {G : SimpleGraph V} [DecidableRel G.Adj] {s : TreeState V}
    (hwf : s.WellFormed G) {v : V} (hv : v ∈ s.verts) : (s.expand G v).WellFormed G :=
  TreeState.wellFormed_attach hwf fun w hw ↦ by
    rw [nzNeighborsC_eq, mem_nzNeighbors_iff] at hw
    exact ⟨hw.2, hv, hw.1⟩

theorem toSubgraph_expand {G : SimpleGraph V} [DecidableRel G.Adj] {s : TreeState V}
    (hwf : s.WellFormed G) {v : V} (hv : v ∈ s.verts) :
    (s.expand G v).toSubgraph G = expandVertex (s.toSubgraph G) v := by
  rw [expand, expandVertex_def, ← nzNeighborsC_eq G s v]
  exact TreeState.toSubgraph_attach hwf fun w hw ↦ by
    rw [nzNeighborsC_eq, mem_nzNeighbors_iff] at hw
    exact ⟨hw.2, hv, hw.1⟩

/-- Computable initial star state rooted at `r`. -/
def initStar (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : TreeState V :=
  (singleton r).expand G r

theorem wellFormed_initStar (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    (initStar G r).WellFormed G :=
  TreeState.wellFormed_expand (wellFormed_singleton G r) (Finset.mem_singleton_self r)

theorem toSubgraph_initStar (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    (initStar G r).toSubgraph G = initialStar G r := by
  rw [initStar, initialStar_def, ← toSubgraph_singleton G r]
  exact TreeState.toSubgraph_expand (wellFormed_singleton G r) (Finset.mem_singleton_self r)

end TreeState

end TreeStateSec

/-! ### 3. Computable Multi-Stage Algorithm and Polynomial-Time Complexity (Remark 11) -/

section ComputableAlgorithm

/-- Canonical sorted list of all vertices of `V`. -/
def allVerts (V : Type*) [Fintype V] [LinearOrder V] : List V :=
  Finset.univ.sort (· ≤ ·)

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem length_allVerts : (allVerts V).length = Fintype.card V := by
  rw [allVerts, Finset.length_sort, Finset.card_univ]

theorem mem_allVerts (v : V) : v ∈ allVerts V := by
  rw [allVerts, Finset.mem_sort]
  exact Finset.mem_univ v

/-- Computable selection of a vertex of maximum degree in `G` by a single linear pass over
`allVerts V`. -/
def computeMaxDegreeVertex [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : V :=
  match h : allVerts V with
  | [] => absurd (by rw [← length_allVerts, h]; rfl) (Fintype.card_ne_zero (α := V)).symm
  | v₀ :: vs => vs.foldl (fun best v ↦ if G.degree best < G.degree v then v else best) v₀

theorem degree_computeMaxDegreeVertex [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degree (computeMaxDegreeVertex G) = G.maxDegree := by
  have hfold : ∀ (l : List V) (acc : V),
      G.degree acc ≤
        G.degree (l.foldl (fun best v ↦ if G.degree best < G.degree v then v else best) acc) ∧
      ∀ v ∈ l, G.degree v ≤
        G.degree (l.foldl (fun best v ↦ if G.degree best < G.degree v then v else best) acc) := by
    intro l
    induction l with
    | nil =>
      intro acc
      exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
    | cons x xs ih =>
      intro acc
      dsimp only [List.foldl]
      set acc' := if G.degree acc < G.degree x then x else acc
      obtain ⟨h1, h2⟩ := ih acc'
      have hdeg_eq : ∀ u v : V, u = v → G.degree u = G.degree v := by
        rintro u _ rfl; rfl
      have hacc_hx : G.degree acc ≤ G.degree acc' ∧ G.degree x ≤ G.degree acc' := by
        by_cases h : G.degree acc < G.degree x
        · have heq : acc' = x := by simp [acc', h]
          rw [hdeg_eq acc' x heq]
          exact ⟨le_of_lt h, le_rfl⟩
        · have heq : acc' = acc := by simp [acc', h]
          rw [hdeg_eq acc' acc heq]
          exact ⟨le_rfl, le_of_not_gt h⟩
      refine ⟨hacc_hx.1.trans h1, fun v hv ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hxs
      · exact hacc_hx.2.trans h1
      · exact h2 v hxs
  apply le_antisymm (G.degree_le_maxDegree _)
  obtain ⟨vmax, hvmax⟩ := G.exists_maximal_degree_vertex
  rw [hvmax]
  unfold computeMaxDegreeVertex
  split
  · rename_i h
    exact absurd (by rw [← length_allVerts, h]; rfl) (Fintype.card_ne_zero (α := V)).symm
  · rename_i v₀ vs h
    have hvmem : vmax ∈ v₀ :: vs := h ▸ mem_allVerts vmax
    obtain ⟨h1, h2⟩ := hfold vs v₀
    rcases List.mem_cons.mp hvmem with rfl | hvs
    · exact h1
    · exact h2 vmax hvs

/-- Computable boolean test for extension `(E1_i)`. -/
def isValidE1Bool (G : SimpleGraph V) [DecidableRel G.Adj] (δ i : ℕ) (s : TreeState V)
    (p : V × V) : Bool :=
  decide (p.1 ∈ s.treeLeavesC G ∧ p.2 ∈ s.nzNeighborsC G p.1 ∧
    aDelta δ - i ≤ (s.nzNeighborsC G p.2).card)

/-- Computable boolean test for extension `(E2_i)`. -/
def isValidE2Bool (G : SimpleGraph V) [DecidableRel G.Adj] (δ i : ℕ) (s : TreeState V)
    (l : V) : Bool :=
  decide (l ∈ s.treeLeavesC G ∧ beta δ i + 1 ≤ (s.nzNeighborsC G l).card)

/-- Computable boolean test for extension `(E3)`. -/
def isValidE3Bool (G : SimpleGraph V) [DecidableRel G.Adj] (s : TreeState V)
    (t : V × V × V) : Bool :=
  decide (t.2.2 ∈ s.extVertsC ∧ (∀ v ∈ s.verts, ¬G.Adj t.2.2 v) ∧
    G.Adj t.2.2 t.2.1 ∧ G.Adj t.2.1 t.1 ∧ t.1 ∈ s.verts)

/-- Computable search for one available extension in stage `i`, returning both the updated state
(if any extension exists) and the number of candidate tuple checks performed. -/
def findStageStep (G : SimpleGraph V) [DecidableRel G.Adj] (δ i : ℕ) (s : TreeState V) :
    Option (TreeState V) × ℕ :=
  let vs := allVerts V
  let pairs := vs.flatMap fun l ↦ vs.map fun w ↦ (l, w)
  let r1 := findWithCost (isValidE1Bool G δ i s) pairs
  match r1.1 with
  | some (l, w) => (some ((s.expand G l).expand G w), r1.2)
  | none =>
    let r2 := findWithCost (isValidE2Bool G δ i s) vs
    match r2.1 with
    | some l => (some (s.expand G l), r1.2 + r2.2)
    | none =>
      if i = 0 then
        let triples := vs.flatMap fun l ↦ vs.flatMap fun u ↦ vs.map fun w ↦ (l, u, w)
        let r3 := findWithCost (isValidE3Bool G s) triples
        match r3.1 with
        | some (l, u, w) =>
          (some (((s.expand G l).expand G u).expand G w), r1.2 + r2.2 + r3.2)
        | none => (none, r1.2 + r2.2 + r3.2)
      else
        (none, r1.2 + r2.2)

private theorem length_pairs :
    ((allVerts V).flatMap fun l ↦ (allVerts V).map fun w ↦ (l, w)).length =
      Fintype.card V * Fintype.card V := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate, length_allVerts]

private theorem length_triples :
    ((allVerts V).flatMap fun l ↦ (allVerts V).flatMap fun u ↦
      (allVerts V).map fun w ↦ (l, u, w)).length =
      Fintype.card V * (Fintype.card V * Fintype.card V) := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate, length_allVerts]

/-- Remark 11 (polynomial-time extension search): each call to `findStageStep` inspects at most
`n^3 + n^2 + n` candidate tuples (`n = |V|`). -/
theorem findStageStep_cost_le (G : SimpleGraph V) [DecidableRel G.Adj] (δ i : ℕ)
    (s : TreeState V) :
    (findStageStep G δ i s).2 ≤
      Fintype.card V ^ 3 + Fintype.card V ^ 2 + Fintype.card V := by
  dsimp only [findStageStep]
  have h1 := findWithCost_snd_le (isValidE1Bool G δ i s)
    ((allVerts V).flatMap fun l ↦ (allVerts V).map fun w ↦ (l, w))
  rw [length_pairs] at h1
  have h2 := findWithCost_snd_le (isValidE2Bool G δ i s) (allVerts V)
  rw [length_allVerts] at h2
  have h3 := findWithCost_snd_le (isValidE3Bool G s)
    ((allVerts V).flatMap fun l ↦ (allVerts V).flatMap fun u ↦ (allVerts V).map fun w ↦ (l, u, w))
  rw [length_triples] at h3
  have hsq : Fintype.card V * Fintype.card V = Fintype.card V ^ 2 := by ring
  have hcu : Fintype.card V * (Fintype.card V * Fintype.card V) = Fintype.card V ^ 3 := by ring
  rw [hsq] at h1
  rw [hcu] at h3
  split
  · omega
  · split
    · omega
    · split_ifs
      · split <;> omega
      · omega

theorem findStageStep_spec {G : SimpleGraph V} [DecidableRel G.Adj] {δ i : ℕ} {s : TreeState V}
    (hwf : s.WellFormed G) :
    (∀ s', (findStageStep G δ i s).1 = some s' →
      s'.WellFormed G ∧ StageStep δ i (s.toSubgraph G) (s'.toSubgraph G)) ∧
    ((findStageStep G δ i s).1 = none → ¬HasStageStep δ i (s.toSubgraph G)) := by
  dsimp only [findStageStep]
  set vs := allVerts V
  set pairs := vs.flatMap fun l ↦ vs.map fun w ↦ (l, w)
  set r1 := findWithCost (isValidE1Bool G δ i s) pairs
  cases hr1 : r1.1 with
  | some p =>
    rcases p with ⟨l, w⟩
    obtain ⟨_, hp⟩ := findWithCost_eq_some hr1
    have hE1_raw : l ∈ s.treeLeavesC G ∧ w ∈ s.nzNeighborsC G l ∧
        aDelta δ - i ≤ (s.nzNeighborsC G w).card := by
      simpa [isValidE1Bool] using hp
    have hE1 : IsValidE1 δ i (s.toSubgraph G) l w :=
      ⟨by rw [← TreeState.treeLeavesC_eq]; exact hE1_raw.1,
       by rw [← TreeState.nzNeighborsC_eq]; exact hE1_raw.2.1,
       by rw [← TreeState.nzNeighborsC_eq]; exact hE1_raw.2.2⟩
    have hlV : l ∈ s.verts := (mem_treeLeaves_iff.mp hE1.1).1
    have hwf₁ : (s.expand G l).WellFormed G := TreeState.wellFormed_expand hwf hlV
    have hsub₁ : (s.expand G l).toSubgraph G = expandVertex (s.toSubgraph G) l :=
      TreeState.toSubgraph_expand hwf hlV
    have hwV₁ : w ∈ (s.expand G l).verts := Finset.mem_union_right _ hE1_raw.2.1
    refine ⟨fun s' hs' ↦ ?_, fun hnone ↦ by cases hnone⟩
    cases hs'
    refine ⟨TreeState.wellFormed_expand hwf₁ hwV₁, ?_⟩
    rw [TreeState.toSubgraph_expand hwf₁ hwV₁, hsub₁]
    exact StageStep.e1 hE1
  | none =>
    have hno1 : ∀ l w, ¬IsValidE1 δ i (s.toSubgraph G) l w := by
      intro l w hE1
      have hmem : (l, w) ∈ pairs :=
        List.mem_flatMap.mpr ⟨l, mem_allVerts l, List.mem_map.mpr ⟨w, mem_allVerts w, rfl⟩⟩
      have hf := findWithCost_eq_none hr1 (l, w) hmem
      have hE1' : l ∈ s.treeLeavesC G ∧ w ∈ s.nzNeighborsC G l ∧
          aDelta δ - i ≤ (s.nzNeighborsC G w).card := by
        rw [TreeState.treeLeavesC_eq, TreeState.nzNeighborsC_eq, TreeState.nzNeighborsC_eq]
        exact hE1
      have ht : isValidE1Bool G δ i s (l, w) = true := by
        simp [isValidE1Bool, hE1']
      rw [ht] at hf
      cases hf
    set r2 := findWithCost (isValidE2Bool G δ i s) vs
    cases hr2 : r2.1 with
    | some l =>
      obtain ⟨_, hp⟩ := findWithCost_eq_some hr2
      have hE2_raw : l ∈ s.treeLeavesC G ∧ beta δ i + 1 ≤ (s.nzNeighborsC G l).card := by
        simpa [isValidE2Bool] using hp
      have hE2 : IsValidE2 δ i (s.toSubgraph G) l :=
        ⟨by rw [← TreeState.treeLeavesC_eq]; exact hE2_raw.1,
         by rw [← TreeState.nzNeighborsC_eq]; exact hE2_raw.2⟩
      have hlV : l ∈ s.verts := (mem_treeLeaves_iff.mp hE2.1).1
      refine ⟨fun s' hs' ↦ ?_, fun hnone ↦ by cases hnone⟩
      cases hs'
      refine ⟨TreeState.wellFormed_expand hwf hlV, ?_⟩
      rw [TreeState.toSubgraph_expand hwf hlV]
      exact StageStep.e2 hE2
    | none =>
      have hno2 : ∀ l, ¬IsValidE2 δ i (s.toSubgraph G) l := by
        intro l hE2
        have hf := findWithCost_eq_none hr2 l (mem_allVerts l)
        have hE2' : l ∈ s.treeLeavesC G ∧ beta δ i + 1 ≤ (s.nzNeighborsC G l).card := by
          rw [TreeState.treeLeavesC_eq, TreeState.nzNeighborsC_eq]
          exact hE2
        have ht : isValidE2Bool G δ i s l = true := by
          simp [isValidE2Bool, hE2']
        rw [ht] at hf
        cases hf
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte]
        set triples := vs.flatMap fun l ↦ vs.flatMap fun u ↦ vs.map fun w ↦ (l, u, w)
        set r3 := findWithCost (isValidE3Bool G s) triples
        cases hr3 : r3.1 with
        | some t =>
          rcases t with ⟨l, u, w⟩
          obtain ⟨_, hp⟩ := findWithCost_eq_some hr3
          have hE3_raw : w ∈ s.extVertsC ∧ (∀ v ∈ s.verts, ¬G.Adj w v) ∧
              G.Adj w u ∧ G.Adj u l ∧ l ∈ s.verts := by
            simpa [isValidE3Bool] using hp
          have hE3 : IsValidE3 (s.toSubgraph G) l u w := by
            refine ⟨?_, ?_, hE3_raw.2.2.1, hE3_raw.2.2.2.1, hE3_raw.2.2.2.2⟩
            · rw [← TreeState.extVertsC_eq]; exact hE3_raw.1
            · exact hE3_raw.2.1
          have hlV : l ∈ s.verts := hE3_raw.2.2.2.2
          have hu_notT : u ∉ s.verts := fun huT ↦ hE3_raw.2.1 u huT hE3_raw.2.2.1
          have hu_nzl : u ∈ s.nzNeighborsC G l := by
            rw [TreeState.nzNeighborsC_eq, mem_nzNeighbors_iff]
            exact ⟨hE3_raw.2.2.2.1.symm, hu_notT⟩
          have hw_notT : w ∉ s.verts := by
            simpa [TreeState.extVertsC] using hE3_raw.1
          have hwf₁ : (s.expand G l).WellFormed G := TreeState.wellFormed_expand hwf hlV
          have hsub₁ : (s.expand G l).toSubgraph G = expandVertex (s.toSubgraph G) l :=
            TreeState.toSubgraph_expand hwf hlV
          have huV₁ : u ∈ (s.expand G l).verts := Finset.mem_union_right _ hu_nzl
          have hwf₂ : ((s.expand G l).expand G u).WellFormed G :=
            TreeState.wellFormed_expand hwf₁ huV₁
          have hsub₂ : ((s.expand G l).expand G u).toSubgraph G =
              expandVertex (expandVertex (s.toSubgraph G) l) u := by
            rw [TreeState.toSubgraph_expand hwf₁ huV₁, hsub₁]
          have hw_not_nzl : w ∉ s.nzNeighborsC G l := fun h ↦ by
            rw [TreeState.nzNeighborsC_eq, mem_nzNeighbors_iff] at h
            exact hE3_raw.2.1 l hlV h.1.symm
          have hw_nzu₁ : w ∈ (s.expand G l).nzNeighborsC G u := by
            rw [TreeState.nzNeighborsC_eq, hsub₁, mem_nzNeighbors_iff]
            refine ⟨hE3_raw.2.2.1.symm, fun hw1 ↦ ?_⟩
            rw [← mem_vertFinset_iff, vertFinset_expandVertex hlV, Finset.mem_union,
              mem_vertFinset_iff, ← TreeState.nzNeighborsC_eq] at hw1
            rcases hw1 with hwT | hwnz
            · exact hw_notT hwT
            · exact hw_not_nzl hwnz
          have hwV₂ : w ∈ ((s.expand G l).expand G u).verts := Finset.mem_union_right _ hw_nzu₁
          refine ⟨fun s' hs' ↦ ?_, fun hnone ↦ by cases hnone⟩
          cases hs'
          refine ⟨TreeState.wellFormed_expand hwf₂ hwV₂, ?_⟩
          rw [TreeState.toSubgraph_expand hwf₂ hwV₂, hsub₂]
          exact StageStep.e3 rfl hE3
        | none =>
          refine ⟨fun _ h ↦ (by cases h), fun _ hstep ↦ ?_⟩
          rcases hstep with ⟨l, w, hE1⟩ | ⟨l, hE2⟩ | ⟨_, l, u, w, hE3⟩
          · exact hno1 l w hE1
          · exact hno2 l hE2
          · have hmem : (l, u, w) ∈ triples :=
              List.mem_flatMap.mpr ⟨l, mem_allVerts l,
                List.mem_flatMap.mpr ⟨u, mem_allVerts u,
                  List.mem_map.mpr ⟨w, mem_allVerts w, rfl⟩⟩⟩
            have hf := findWithCost_eq_none hr3 (l, u, w) hmem
            have hE3' : w ∈ s.extVertsC ∧ (∀ v ∈ s.verts, ¬G.Adj w v) ∧
                G.Adj w u ∧ G.Adj u l ∧ l ∈ s.verts := by
              refine ⟨?_, hE3.2.1, hE3.2.2.1, hE3.2.2.2.1, hE3.2.2.2.2⟩
              rw [TreeState.extVertsC_eq]; exact hE3.1
            have ht : isValidE3Bool G s (l, u, w) = true := by
              rw [isValidE3Bool, decide_eq_true_iff]
              exact hE3'
            rw [ht] at hf
            cases hf
      · simp only [hi0, ↓reduceIte]
        refine ⟨fun _ h ↦ (by cases h), fun _ hstep ↦ ?_⟩
        rcases hstep with ⟨l, w, hE1⟩ | ⟨l, hE2⟩ | ⟨h0, _⟩
        · exact hno1 l w hE1
        · exact hno2 l hE2
        · exact hi0 h0

/-- Computable fuel-bounded loop for stage `i`, returning `(finalState, extCount, searchCost)`. -/
def computeStageLoop (G : SimpleGraph V) [DecidableRel G.Adj] (δ i : ℕ) :
    ℕ → TreeState V → TreeState V × ℕ × ℕ
  | 0, s => (s, 0, 0)
  | k + 1, s =>
    let r := findStageStep G δ i s
    match r.1 with
    | some s' =>
      let res := computeStageLoop G δ i k s'
      (res.1, res.2.1 + 1, r.2 + res.2.2)
    | none => (s, 0, r.2)

theorem computeStageLoop_spec {G : SimpleGraph V} [DecidableRel G.Adj] {δ i : ℕ} (hδ : 3 ≤ δ)
    (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    ∀ (k : ℕ) {s : TreeState V},
      s.WellFormed G →
      zCount (s.toSubgraph G) ≤ k →
      (s.toSubgraph G).IsSubtree →
      2 ≤ (vertFinset (s.toSubgraph G)).card →
      NoNonLeafExtNeighbor (s.toSubgraph G) →
      let res := computeStageLoop G δ i k s
      res.1.WellFormed G ∧
        StageExec δ i res.2.1 (s.toSubgraph G) (res.1.toSubgraph G) ∧
        ¬HasStageStep δ i (res.1.toSubgraph G) ∧
        res.2.2 ≤ (res.2.1 + 1) * (Fintype.card V ^ 3 + Fintype.card V ^ 2 + Fintype.card V)
  | 0, s, hwf, hk, hT, hcard, hinv => by
    have hz0 : zCount (s.toSubgraph G) = 0 := Nat.eq_zero_of_le_zero hk
    have hno : ¬HasStageStep δ i (s.toSubgraph G) := by
      intro hstep
      have hlt := (step_stageStep hδ hi hmindeg hT hcard hinv
        (stageStep_chooseStageStep δ i (s.toSubgraph G) hstep)).2.2.2.2.1
      omega
    exact ⟨hwf, StageExec.refl _, hno, Nat.zero_le _⟩
  | k + 1, s, hwf, hk, hT, hcard, hinv => by
    dsimp only [computeStageLoop]
    have hspec := findStageStep_spec (G := G) (δ := δ) (i := i) hwf
    have hcost := findStageStep_cost_le G δ i s
    cases hfind : (findStageStep G δ i s).1 with
    | some s' =>
      obtain ⟨hwf', hst⟩ := hspec.1 s' hfind
      obtain ⟨hT', hcard', hinv', _, hz', -⟩ := step_stageStep hδ hi hmindeg hT hcard hinv hst
      obtain ⟨hwf_end, hexec, hno, hcost_rest⟩ :=
        computeStageLoop_spec hδ hi hmindeg k hwf' (by omega) hT' hcard' hinv'
      refine ⟨hwf_end, StageExec.step hst hexec, hno, ?_⟩
      dsimp only
      set B := Fintype.card V ^ 3 + Fintype.card V ^ 2 + Fintype.card V
      have hmul : ((computeStageLoop G δ i k s').2.1 + 1 + 1) * B =
          B + ((computeStageLoop G δ i k s').2.1 + 1) * B := by ring
      omega
    | none =>
      refine ⟨hwf, StageExec.refl _, hspec.2 hfind, ?_⟩
      simpa using hcost

/-- Execute stage `i` computably starting from `s`, returning `(s_end, extCount, searchCost)`. -/
def computeStageRun (G : SimpleGraph V) [DecidableRel G.Adj] (δ i : ℕ) (s : TreeState V) :
    TreeState V × ℕ × ℕ :=
  computeStageLoop G δ i s.extVertsC.card s

/-- Stage-`i` computable state, extension count, and search cost (`0 ≤ i ≤ I_δ`). -/
def computeStageAt [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) :
    ℕ → TreeState V × ℕ × ℕ
  | 0 => computeStageRun G δ 0 (TreeState.initStar G (computeMaxDegreeVertex G))
  | i + 1 => computeStageRun G δ (i + 1) (computeStageAt G δ i).1

private theorem computeStageAt_invariants [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    ∀ {i : ℕ}, i ≤ iMax δ →
      let r := computeStageAt G δ i
      r.1.WellFormed G ∧
        (r.1.toSubgraph G).IsSubtree ∧
        2 ≤ (vertFinset (r.1.toSubgraph G)).card ∧
        NoNonLeafExtNeighbor (r.1.toSubgraph G) ∧
        ¬HasStageStep δ i (r.1.toSubgraph G) ∧
        r.2.2 ≤ (r.2.1 + 1) * (Fintype.card V ^ 3 + Fintype.card V ^ 2 + Fintype.card V) ∧
        (i = 0 → StageExec δ 0 r.2.1 (initialStar G (computeMaxDegreeVertex G))
          (r.1.toSubgraph G)) ∧
        (∀ j, i = j + 1 → StageExec δ (j + 1) r.2.1
          ((computeStageAt G δ j).1.toSubgraph G) (r.1.toSubgraph G))
  | 0, _ => by
    let r := computeMaxDegreeVertex G
    let s₀ := TreeState.initStar G r
    have hwf₀ : s₀.WellFormed G := TreeState.wellFormed_initStar G r
    have hsub₀ : s₀.toSubgraph G = initialStar G r := TreeState.toSubgraph_initStar G r
    have hdeg : δ ≤ G.degree r := hmindeg.trans (G.minDegree_le_degree r)
    have hT₀ : (s₀.toSubgraph G).IsSubtree := hsub₀ ▸ isSubtree_initialStar G r
    have hcard₀ : 2 ≤ (vertFinset (s₀.toSubgraph G)).card := by
      rw [hsub₀, card_vertFinset_initialStar]; omega
    have hinv₀ : NoNonLeafExtNeighbor (s₀.toSubgraph G) :=
      hsub₀ ▸ noNonLeafExtNeighbor_initialStar G r
    have hk : zCount (s₀.toSubgraph G) ≤ s₀.extVertsC.card := by
      rw [TreeState.extVertsC_eq, zCount_def]
    obtain ⟨hwf, hexec, hno, hcost⟩ :=
      computeStageLoop_spec hδ (Nat.zero_le _) hmindeg s₀.extVertsC.card hwf₀ hk hT₀ hcard₀ hinv₀
    obtain ⟨hT, hcard, hinv, -⟩ :=
      stageExec_spec hδ (Nat.zero_le _) hmindeg hT₀ hcard₀ hinv₀ hexec
    refine ⟨hwf, hT, hcard, hinv, hno, hcost, fun _ ↦ hsub₀ ▸ hexec, fun _ h ↦ by omega⟩
  | i + 1, hi => by
    obtain ⟨hwf_p, hT_p, hcard_p, hinv_p, -⟩ :=
      computeStageAt_invariants G hδ hmindeg (Nat.le_of_succ_le hi)
    have hk : zCount ((computeStageAt G δ i).1.toSubgraph G) ≤
        (computeStageAt G δ i).1.extVertsC.card := by
      rw [TreeState.extVertsC_eq, zCount_def]
    obtain ⟨hwf, hexec, hno, hcost⟩ :=
      computeStageLoop_spec hδ hi hmindeg (computeStageAt G δ i).1.extVertsC.card
        hwf_p hk hT_p hcard_p hinv_p
    obtain ⟨hT, hcard, hinv, -⟩ :=
      stageExec_spec hδ hi hmindeg hT_p hcard_p hinv_p hexec
    refine ⟨hwf, hT, hcard, hinv, hno, hcost, fun h ↦ by omega, fun j hj ↦ ?_⟩
    have hjeq : i = j := Nat.succ.inj hj
    subst hjeq
    exact hexec

/-- The computable multi-stage execution packaged as a `ValidStageRun`. -/
def computableStageRun [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) : ValidStageRun G δ where
  root := computeMaxDegreeVertex G
  root_maxDegree := degree_computeMaxDegreeVertex G
  tree i := (computeStageAt G δ i).1.toSubgraph G
  steps i := (computeStageAt G δ i).2.1
  stage0_exec := (computeStageAt_invariants G hδ hmindeg (Nat.zero_le _)).2.2.2.2.2.2.1 rfl
  stage0_done := (computeStageAt_invariants G hδ hmindeg (Nat.zero_le _)).2.2.2.2.1
  stageSucc_exec i hi := (computeStageAt_invariants G hδ hmindeg hi).2.2.2.2.2.2.2 i rfl
  stageSucc_done _ hi := (computeStageAt_invariants G hδ hmindeg hi).2.2.2.2.1

@[simp]
theorem computableStageRun_tree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) (i : ℕ) :
    (computableStageRun G hδ hmindeg).tree i = (computeStageAt G δ i).1.toSubgraph G := by
  rfl

@[simp]
theorem computableStageRun_steps [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) (i : ℕ) :
    (computableStageRun G hδ hmindeg).steps i = (computeStageAt G δ i).2.1 := by
  rfl

/-- Computable final attachment map `π_comp(q)`: scans `allVerts V` for the first leaf `l ∈ Y`
adjacent to `q`, returning both the chosen leaf and the number of vertices scanned. -/
def computeAttachLeaf [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : TreeState V)
    (q : V) : V × ℕ :=
  let r := findWithCost (fun l ↦ decide (l ∈ s.treeLeavesC G ∧ G.Adj q l)) (allVerts V)
  match r.1 with
  | some l => (l, r.2)
  | none => (computeMaxDegreeVertex G, r.2)

/-- Computable final tree state attaching every `q ∈ Z_{I_δ}` to its leaf neighbor `π_comp(q)`. -/
def computeFinalState [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) :
    TreeState V :=
  let s_end := (computeStageAt G δ (iMax δ)).1
  s_end.attach s_end.extVertsC (fun q ↦ (computeAttachLeaf G s_end q).1)

theorem isValidAttachMap_computeAttachLeaf [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    IsValidAttachMap G ((computeStageAt G δ (iMax δ)).1.toSubgraph G)
      (fun q ↦ (computeAttachLeaf G (computeStageAt G δ (iMax δ)).1 q).1) := by
  intro q hq
  let s_end := (computeStageAt G δ (iMax δ)).1
  have hq' : q ∈ extVerts ((computableStageRun G hδ hmindeg).tree (iMax δ)) := by
    rwa [computableStageRun_tree]
  have hex := (computableStageRun G hδ hmindeg).lem_struct_exists_neighbor_in_treeLeaves
    hconn hδ le_rfl hmindeg hq'
  rw [computableStageRun_tree] at hex
  dsimp only [computeAttachLeaf]
  set p : V → Bool := fun l ↦ decide (l ∈ s_end.treeLeavesC G ∧ G.Adj q l)
  cases hr : (findWithCost p (allVerts V)).1 with
  | some l =>
    dsimp only
    obtain ⟨_, hp⟩ := findWithCost_eq_some hr
    have hl : l ∈ s_end.treeLeavesC G ∧ G.Adj q l := by simpa [p] using hp
    exact ⟨by rw [← TreeState.treeLeavesC_eq]; exact hl.1, hl.2.symm⟩
  | none =>
    rcases hex with ⟨l, hlY, hadj⟩
    have hf := findWithCost_eq_none hr l (mem_allVerts l)
    have hlC : l ∈ s_end.treeLeavesC G := by
      rwa [TreeState.treeLeavesC_eq]
    have ht : p l = true := by
      simp [p, hlC, hadj]
    rw [ht] at hf
    cases hf

theorem toSubgraph_computeFinalState [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    (computeFinalState G δ).toSubgraph G =
      attachPendant ((computeStageAt G δ (iMax δ)).1.toSubgraph G)
        (extVerts ((computeStageAt G δ (iMax δ)).1.toSubgraph G))
        (fun q ↦ (computeAttachLeaf G (computeStageAt G δ (iMax δ)).1 q).1) := by
  have hwf := (computeStageAt_invariants G hδ hmindeg (le_rfl : iMax δ ≤ iMax δ)).1
  have hπ := isValidAttachMap_computeAttachLeaf hconn hδ hmindeg
  dsimp only [computeFinalState]
  rw [TreeState.extVertsC_eq]
  exact TreeState.toSubgraph_attach hwf (valid_of_isValidAttachMap (G := G) hπ)

/-- Fully computable spanning tree produced by the algorithm of Section 2, with automatically
synthesized decidable adjacency. -/
def computableSpanningTree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (δ : ℕ) (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    G.SpanningTree :=
  let : Nonempty V := hconn.nonempty
  { toSimpleGraph := ((computeFinalState G δ).toSubgraph G).spanningCoe
    le := ((computeFinalState G δ).toSubgraph G).spanningCoe_le
    isTree := by
      have heq := toSubgraph_computeFinalState hconn hδ hmindeg
      have hπ := isValidAttachMap_computeAttachLeaf hconn hδ hmindeg
      have hT : ((computeStageAt G δ (iMax δ)).1.toSubgraph G).IsSubtree :=
        (computeStageAt_invariants G hδ hmindeg le_rfl).2.1
      have htree := (finalSpanningTree hT hπ).isTree
      rwa [heq] }

theorem computableSpanningTree_toSimpleGraph_eq_state (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    let : Nonempty V := hconn.nonempty
    (computableSpanningTree G hconn δ hδ hmindeg).toSimpleGraph =
      ((computeFinalState G δ).toSubgraph G).spanningCoe := by
  rfl

/-- Computable `DecidableRel` instance for the output spanning tree `computableSpanningTree`,
eliminating any classical-decidability binder at call sites. -/
instance instDecidableRelComputableSpanningTreeAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (δ : ℕ) (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    DecidableRel (computableSpanningTree G hconn δ hδ hmindeg).toSimpleGraph.Adj := fun a b ↦
  let : Nonempty V := hconn.nonempty
  decidable_of_iff (((computeFinalState G δ).toSubgraph G).spanningCoe.Adj a b) (by
    rw [computableSpanningTree_toSimpleGraph_eq_state])

theorem computableSpanningTree_card_leaves_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    let : Nonempty V := hconn.nonempty
    yCount ((computableStageRun G hδ hmindeg).tree (iMax δ)) ≤
      (computableSpanningTree G hconn δ hδ hmindeg).toSimpleGraph.leaves.card := by
  let : Nonempty V := hconn.nonempty
  have hT : ((computableStageRun G hδ hmindeg).tree (iMax δ)).IsSubtree :=
    (computableStageRun G hδ hmindeg).isSubtree hδ le_rfl hmindeg
  have hπ : IsValidAttachMap G ((computableStageRun G hδ hmindeg).tree (iMax δ))
      (fun q ↦ (computeAttachLeaf G (computeStageAt G δ (iMax δ)).1 q).1) := by
    rw [computableStageRun_tree]
    exact isValidAttachMap_computeAttachLeaf hconn hδ hmindeg
  have hgraph : (computableSpanningTree G hconn δ hδ hmindeg).toSimpleGraph =
      (finalSpanningTree hT hπ).toSimpleGraph := by
    rw [computableSpanningTree_toSimpleGraph_eq_state,
      toSubgraph_computeFinalState hconn hδ hmindeg]
    rfl
  classical
  have hfin := @lem_final_of_validRun V _ G _ δ (computableStageRun G hδ hmindeg) hδ hmindeg
    (fun q ↦ (computeAttachLeaf G (computeStageAt G δ (iMax δ)).1 q).1) hπ _
  have hleaves : (computableSpanningTree G hconn δ hδ hmindeg).toSimpleGraph.leaves =
      (finalSpanningTree hT hπ).toSimpleGraph.leaves := by
    ext v
    rw [SimpleGraph.mem_leaves_iff, SimpleGraph.mem_leaves_iff,
      ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (computableSpanningTree G hconn δ hδ hmindeg).toSimpleGraph.neighborFinset v =
        (finalSpanningTree hT hπ).toSimpleGraph.neighborFinset v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hgraph]
    rw [hnb]
  rwa [hleaves]

/-- Total instrumented cost of the computable algorithm: initial max-degree scan (`n`), all
stage extension searches across `0 ≤ i ≤ I_δ`, and the final leaf-attachment scans for
`q ∈ Z_{I_δ}`. -/
def computableTotalCost [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) : ℕ :=
  Fintype.card V +
    (∑ i ∈ Finset.range (iMax δ + 1), (computeStageAt G δ i).2.2) +
    (∑ q ∈ (computeStageAt G δ (iMax δ)).1.extVertsC,
      (computeAttachLeaf G (computeStageAt G δ (iMax δ)).1 q).2)

/-- Remark 11 (lines 245–247) and Section 2 (line 95): for every `3 ≤ δ` and every connected
`n`-vertex graph `G` with `δ ≤ G.minDegree`:
1. each stage `0 ≤ i ≤ I_δ` executes at most `n` extensions;
2. across all stages combined, at most `n` extensions are executed;
3. the final attachment step attaches `|Z_{I_δ}| ≤ n` vertices (linear in `n`);
4. the total instrumented operation count is bounded by an explicit polynomial in `n`
   (note `I_δ + 1 ≤ δ ≤ n`). -/
theorem remark_polytime (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    let : Nonempty V := hconn.nonempty
    (∀ i ≤ iMax δ, (computeStageAt G δ i).2.1 ≤ Fintype.card V) ∧
      (∑ i ∈ Finset.range (iMax δ + 1), (computeStageAt G δ i).2.1) ≤ Fintype.card V ∧
      (computeStageAt G δ (iMax δ)).1.extVertsC.card ≤ Fintype.card V ∧
      computableTotalCost G δ ≤
        (2 * Fintype.card V) * (Fintype.card V ^ 3 + Fintype.card V ^ 2 + Fintype.card V) +
          Fintype.card V ^ 2 + Fintype.card V := by
  let : Nonempty V := hconn.nonempty
  set n := Fintype.card V
  set B := n ^ 3 + n ^ 2 + n
  have hstage_le : ∀ i ≤ iMax δ, (computeStageAt G δ i).2.1 ≤ n := fun i hi ↦ by
    simpa [computableStageRun_steps] using
      (computableStageRun G hδ hmindeg).steps_le_card hδ hi hmindeg
  have htot_steps : (∑ i ∈ Finset.range (iMax δ + 1), (computeStageAt G δ i).2.1) ≤ n := by
    simpa [computableStageRun_steps] using
      (computableStageRun G hδ hmindeg).totalSteps_le_card hδ hmindeg
  have hfinal_lin : (computeStageAt G δ (iMax δ)).1.extVertsC.card ≤ n :=
    Finset.card_le_univ _
  have hδ_lt_n : δ < n := by
    have hdeg := hmindeg.trans (G.minDegree_le_degree (computeMaxDegreeVertex G))
    have hlt := G.degree_lt_card_verts (computeMaxDegreeVertex G)
    omega
  have hiMax_le : iMax δ + 1 ≤ n := by
    have := iMax_eq_div hδ
    omega
  have hstages_cost :
      (∑ i ∈ Finset.range (iMax δ + 1), (computeStageAt G δ i).2.2) ≤ (2 * n) * B := by
    calc ∑ i ∈ Finset.range (iMax δ + 1), (computeStageAt G δ i).2.2
        ≤ ∑ i ∈ Finset.range (iMax δ + 1), ((computeStageAt G δ i).2.1 + 1) * B := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ iMax δ := by rw [Finset.mem_range] at hi; omega
          exact (computeStageAt_invariants G hδ hmindeg hi').2.2.2.2.2.1
      _ = (∑ i ∈ Finset.range (iMax δ + 1), ((computeStageAt G δ i).2.1 + 1)) * B := by
          rw [Finset.sum_mul]
      _ = ((∑ i ∈ Finset.range (iMax δ + 1), (computeStageAt G δ i).2.1) + (iMax δ + 1)) * B := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ ≤ (2 * n) * B := Nat.mul_le_mul_right B (by omega)
  have hattach_cost :
      (∑ q ∈ (computeStageAt G δ (iMax δ)).1.extVertsC,
        (computeAttachLeaf G (computeStageAt G δ (iMax δ)).1 q).2) ≤ n ^ 2 := by
    have hle : ∀ q ∈ (computeStageAt G δ (iMax δ)).1.extVertsC,
        (computeAttachLeaf G (computeStageAt G δ (iMax δ)).1 q).2 ≤ n := by
      intro q _
      dsimp only [computeAttachLeaf]
      split <;>
        exact (findWithCost_snd_le _ (allVerts V)).trans_eq length_allVerts
    calc ∑ q ∈ (computeStageAt G δ (iMax δ)).1.extVertsC,
            (computeAttachLeaf G (computeStageAt G δ (iMax δ)).1 q).2
        ≤ ∑ _q ∈ (computeStageAt G δ (iMax δ)).1.extVertsC, n := Finset.sum_le_sum hle
      _ = (computeStageAt G δ (iMax δ)).1.extVertsC.card * n := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n hfinal_lin
      _ = n ^ 2 := by ring
  refine ⟨hstage_le, htot_steps, hfinal_lin, ?_⟩
  dsimp only [computableTotalCost]
  omega

end ComputableAlgorithm

end Papers.arxiv_2609_30354
