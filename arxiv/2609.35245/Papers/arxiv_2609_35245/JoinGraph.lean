module

public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Join Graphs, Cograph Decomposition Trees, and Canonical Join Families

Formalization of Section 1 and Corollary 2.2 of Grégoire Beaudoire, Cédric Bentz, and Christophe
Picouleau, *Antimagicness of join graphs* (`cograph-4.tex`):
join-graph characterizations via bipartitions and complement disconnectedness, multi-way cograph
decomposition trees and alternating cotrees (Properties 1–4), Diner et al. cotree binarization,
connected cographs as join graphs, and canonical join-graph families including the wheel-graph
cograph threshold at $k = 5$.

## Main declarations

* `Papers.arxiv_2609_35245.IsJoinGraph`, `Papers.arxiv_2609_35245.isJoinGraph_def`,
  `Papers.arxiv_2609_35245.isJoinGraph_iff`, `Papers.arxiv_2609_35245.Iso.isJoinGraph_iff`,
  `Papers.arxiv_2609_35245.isJoinGraph_iff_exists_bipartition`,
  `Papers.arxiv_2609_35245.isJoinGraph_join`
* `Papers.arxiv_2609_35245.isJoinGraph_iff_not_preconnected_compl`,
  `Papers.arxiv_2609_35245.isJoinGraph_iff_not_connected_compl`,
  `Papers.arxiv_2609_35245.isJoinGraph_compl_iff_not_preconnected`,
  `Papers.arxiv_2609_35245.isJoinGraph_compl_iff_not_connected`,
  `Papers.arxiv_2609_35245.IsJoinGraph.connected`,
  `Papers.arxiv_2609_35245.IsJoinGraph.nontrivial`,
  `Papers.arxiv_2609_35245.IsJoinGraph.two_le_natCard`,
  `Papers.arxiv_2609_35245.IsJoinGraph.three_le_natCard_iff_isEmpty_iso_completeGraph_fin_two`
* `Papers.arxiv_2609_35245.CotreeOp`, `Papers.arxiv_2609_35245.CotreeDecomp`,
  `Papers.arxiv_2609_35245.CotreeDecomp.IsBranching`,
  `Papers.arxiv_2609_35245.CotreeDecomp.IsAlternating`,
  `Papers.arxiv_2609_35245.CotreeDecomp.IsBinary`,
  `Papers.arxiv_2609_35245.CotreeDecomp.IsBinary.isBranching`,
  `Papers.arxiv_2609_35245.CotreeDecomp.Vertex`,
  `Papers.arxiv_2609_35245.CotreeDecomp.toGraph`,
  `Papers.arxiv_2609_35245.CotreeDecomp.toGraph_isCograph`,
  `Papers.arxiv_2609_35245.CotreeDecomp.IsBranching.nonempty_vertex`
* `Papers.arxiv_2609_35245.CotreeDecomp.binarize`,
  `Papers.arxiv_2609_35245.CotreeDecomp.IsBranching.isBinary_binarize`,
  `Papers.arxiv_2609_35245.CotreeDecomp.IsBranching.binarize`,
  `Papers.arxiv_2609_35245.CotreeDecomp.binarizeIso`,
  `Papers.arxiv_2609_35245.isCograph_iff_exists_isAlternating_cotreeDecomp`,
  `Papers.arxiv_2609_35245.isCograph_iff_exists_isBranching_cotreeDecomp`,
  `Papers.arxiv_2609_35245.isCograph_iff_exists_isBinary_cotreeDecomp`
* `Papers.arxiv_2609_35245.IsCograph.exists_isCograph_join_iso_of_connected`,
  `Papers.arxiv_2609_35245.IsCograph.isJoinGraph_of_connected`
* `Papers.arxiv_2609_35245.isJoinGraph_completeGraph`,
  `Papers.arxiv_2609_35245.isJoinGraph_completeBipartiteGraph`,
  `Papers.arxiv_2609_35245.isJoinGraph_completeMultipartiteGraph`,
  `Papers.arxiv_2609_35245.connected_completeMultipartiteGraph`,
  `Papers.arxiv_2609_35245.isCograph_completeMultipartiteGraph`
* `Papers.arxiv_2609_35245.joinWheelGraph`, `Papers.arxiv_2609_35245.joinWheelGraph_def`,
  `Papers.arxiv_2609_35245.isJoinGraph_joinWheelGraph`,
  `Papers.arxiv_2609_35245.natCard_joinWheelGraph`,
  `Papers.arxiv_2609_35245.isCograph_joinWheelGraph_of_le_four`,
  `Papers.arxiv_2609_35245.not_isCograph_joinWheelGraph`,
  `Papers.arxiv_2609_35245.joinGraph_canonical_witnesses`

## Source correspondence

Corresponds to `cograph-4.tex`:
* Section 1 (`\label{intro}`, lines 107–111): `IsJoinGraph`, `isJoinGraph_def`, `isJoinGraph_iff`,
  `Iso.isJoinGraph_iff`, `isJoinGraph_iff_exists_bipartition`, `isJoinGraph_join`.
* Section 1 (lines 112–128, Properties 1–4): `CotreeOp`, `CotreeDecomp`,
  `CotreeDecomp.IsBranching`, `CotreeDecomp.IsAlternating`, `CotreeDecomp.Vertex`,
  `CotreeDecomp.toGraph`, `CotreeDecomp.toGraph_isCograph`,
  `CotreeDecomp.IsBranching.nonempty_vertex`,
  `isCograph_iff_exists_isAlternating_cotreeDecomp`,
  `isCograph_iff_exists_isBranching_cotreeDecomp`.
* Section 1 (lines 129–136, Diner et al. binarization): `CotreeDecomp.IsBinary`,
  `CotreeDecomp.IsBinary.isBranching`, `CotreeDecomp.binarize`,
  `CotreeDecomp.IsBranching.isBinary_binarize`, `CotreeDecomp.IsBranching.binarize`,
  `CotreeDecomp.binarizeIso`, `isCograph_iff_exists_isBinary_cotreeDecomp`.
* Section 1 (lines 137–139): `IsCograph.exists_isCograph_join_iso_of_connected`,
  `IsCograph.isJoinGraph_of_connected`.
* Section 1 & Corollary 2.2 (lines 141–142, 223–226):
  `isJoinGraph_iff_not_preconnected_compl`, `isJoinGraph_iff_not_connected_compl`,
  `isJoinGraph_compl_iff_not_preconnected`, `isJoinGraph_compl_iff_not_connected`,
  `IsJoinGraph.connected`, `IsJoinGraph.nontrivial`, `IsJoinGraph.two_le_natCard`,
  `IsJoinGraph.three_le_natCard_iff_isEmpty_iso_completeGraph_fin_two`,
  `isJoinGraph_completeGraph`, `isJoinGraph_completeBipartiteGraph`,
  `isJoinGraph_completeMultipartiteGraph`, `connected_completeMultipartiteGraph`,
  `isCograph_completeMultipartiteGraph`, `joinWheelGraph`, `joinWheelGraph_def`,
  `isJoinGraph_joinWheelGraph`, `natCard_joinWheelGraph`, `isCograph_joinWheelGraph_of_le_four`,
  `not_isCograph_joinWheelGraph`.
-/

public section

universe u

namespace Papers.arxiv_2609_35245

open SimpleGraph

/-! ### 1. Join Graphs and Structural Characterizations -/

section JoinGraph

/-- A simple graph `G : SimpleGraph V` is a *join graph* if it is isomorphic to the complete join
`G₁.join G₂` of two simple graphs on nonempty vertex types `V₁` and `V₂` in the same universe. -/
@[expose] def IsJoinGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (V₁ V₂ : Type u) (_ : Nonempty V₁) (_ : Nonempty V₂)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂), Nonempty (G₁.join G₂ ≃g G)

/-- Definitional unfolding of `Papers.arxiv_2609_35245.IsJoinGraph`. -/
theorem isJoinGraph_def {V : Type u} (G : SimpleGraph V) :
    IsJoinGraph G =
      (∃ (V₁ V₂ : Type u) (_ : Nonempty V₁) (_ : Nonempty V₂)
        (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂), Nonempty (G₁.join G₂ ≃g G)) := rfl

/-- Logical characterization of `Papers.arxiv_2609_35245.IsJoinGraph`. -/
@[grind =]
theorem isJoinGraph_iff {V : Type u} {G : SimpleGraph V} :
    IsJoinGraph G ↔
      ∃ (V₁ V₂ : Type u) (_ : Nonempty V₁) (_ : Nonempty V₂)
        (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂), Nonempty (G₁.join G₂ ≃g G) := Iff.rfl

/-- Graph isomorphisms within the same universe preserve and reflect
`Papers.arxiv_2609_35245.IsJoinGraph`. -/
theorem Iso.isJoinGraph_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsJoinGraph G ↔ IsJoinGraph H :=
  ⟨fun ⟨V₁, V₂, h₁, h₂, G₁, G₂, ⟨f⟩⟩ ↦ ⟨V₁, V₂, h₁, h₂, G₁, G₂, ⟨f.trans e⟩⟩,
   fun ⟨V₁, V₂, h₁, h₂, G₁, G₂, ⟨f⟩⟩ ↦ ⟨V₁, V₂, h₁, h₂, G₁, G₂, ⟨f.trans e.symm⟩⟩⟩

/-- Bipartition characterization of join graphs: `G` is a join graph if and only if its vertex set
admits a nontrivial proper subset `A` (`A.Nonempty` and `Aᶜ.Nonempty`) such that every vertex in
`A` is adjacent to every vertex outside `A`. -/
theorem isJoinGraph_iff_exists_bipartition {V : Type u} {G : SimpleGraph V} :
    IsJoinGraph G ↔
      ∃ A : Set V, A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v := by
  refine ⟨fun ⟨V₁, V₂, ⟨u₁⟩, ⟨u₂⟩, G₁, G₂, ⟨e⟩⟩ ↦ ?_, fun ⟨A, hAne, hAcne, hall⟩ ↦ ?_⟩
  · refine ⟨e '' Set.range Sum.inl, ⟨e (.inl u₁), ⟨.inl u₁, ⟨u₁, rfl⟩, rfl⟩⟩,
      ⟨e (.inr u₂), ?_⟩, ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      cases e.injective hx
    · rintro u v ⟨_, ⟨x, rfl⟩, rfl⟩ hv
      rcases hx : e.symm v with y | y
      · exfalso; apply hv
        refine ⟨.inl y, ⟨y, rfl⟩, ?_⟩
        rw [← hx, e.apply_symm_apply]
      · rw [← e.apply_symm_apply v, hx]
        exact e.map_adj_iff.mpr (join_adj_inl_inr x y)
  · exact ⟨A, ↥Aᶜ, hAne.to_subtype, hAcne.to_subtype, G.induce A, G.induce Aᶜ,
      ⟨induceComplJoinIso G A hall⟩⟩

/-- The complete join `G₁.join G₂` of two graphs on nonempty vertex types (in arbitrary universes)
is always a join graph. -/
theorem isJoinGraph_join {V₁ : Type*} {V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : IsJoinGraph (G₁.join G₂) := by
  rw [isJoinGraph_iff_exists_bipartition]
  obtain ⟨u₁⟩ := ‹Nonempty V₁›
  obtain ⟨u₂⟩ := ‹Nonempty V₂›
  refine ⟨Set.range Sum.inl, ⟨.inl u₁, u₁, rfl⟩, ⟨.inr u₂, ?_⟩, ?_⟩
  · rintro ⟨_, h⟩; cases h
  · rintro _ v ⟨u, rfl⟩ hv
    rcases v with v' | w
    · exact (hv ⟨v', rfl⟩).elim
    · exact join_adj_inl_inr u w

/-- A simple graph `G` is a join graph if and only if its complement `Gᶜ` is not preconnected. -/
theorem isJoinGraph_iff_not_preconnected_compl {V : Type*} {G : SimpleGraph V} :
    IsJoinGraph G ↔ ¬ Gᶜ.Preconnected := by
  rw [isJoinGraph_iff_exists_bipartition]
  refine ⟨fun ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, hall⟩ hc ↦ ?_, fun hdisc ↦ ?_⟩
  · obtain ⟨p⟩ := hc a b
    obtain ⟨d, -, hd_fst, hd_snd⟩ := p.exists_boundary_dart A ha hb
    exact d.adj.2 (hall hd_fst hd_snd)
  · obtain ⟨A, hAne, hAcne, hno⟩ := exists_clopen_split_of_not_preconnected hdisc
    refine ⟨A, hAne, hAcne, fun u v hu hv ↦ ?_⟩
    by_contra hnadj
    exact hno hu hv (by simp [ne_of_mem_of_not_mem hu hv, hnadj])

/-- On any nonempty vertex type, `G` is a join graph if and only if its complement `Gᶜ` is not
connected. -/
theorem isJoinGraph_iff_not_connected_compl {V : Type*} [Nonempty V] {G : SimpleGraph V} :
    IsJoinGraph G ↔ ¬ Gᶜ.Connected := by
  rw [isJoinGraph_iff_not_preconnected_compl]
  exact ⟨fun h hc ↦ h hc.preconnected, fun h hp ↦ h ⟨hp⟩⟩

/-- The complement `Gᶜ` of a graph `G` is a join graph if and only if `G` is not preconnected. -/
theorem isJoinGraph_compl_iff_not_preconnected {V : Type*} {G : SimpleGraph V} :
    IsJoinGraph Gᶜ ↔ ¬ G.Preconnected := by
  rw [isJoinGraph_iff_not_preconnected_compl, compl_compl]

/-- On any nonempty vertex type, `Gᶜ` is a join graph if and only if `G` is not connected. -/
theorem isJoinGraph_compl_iff_not_connected {V : Type*} [Nonempty V] {G : SimpleGraph V} :
    IsJoinGraph Gᶜ ↔ ¬ G.Connected := by
  rw [isJoinGraph_iff_not_connected_compl, compl_compl]

/-- Every join graph is connected. -/
theorem IsJoinGraph.connected {V : Type*} {G : SimpleGraph V} (h : IsJoinGraph G) :
    G.Connected :=
  G.connected_or_preconnected_compl.resolve_right (isJoinGraph_iff_not_preconnected_compl.mp h)

/-- Every join graph has a nontrivial vertex type (`|V| ≥ 2`). -/
theorem IsJoinGraph.nontrivial {V : Type*} {G : SimpleGraph V} (h : IsJoinGraph G) :
    Nontrivial V := by
  obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, _⟩ := isJoinGraph_iff_exists_bipartition.mp h
  exact ⟨⟨a, b, ne_of_mem_of_not_mem ha hb⟩⟩

/-- Every finite join graph has at least two vertices. -/
theorem IsJoinGraph.two_le_natCard {V : Type*} [Finite V] {G : SimpleGraph V} (h : IsJoinGraph G) :
    2 ≤ Nat.card V :=
  @Finite.one_lt_card V _ h.nontrivial

private lemma exists_iso_completeGraph_fin_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsJoinGraph G) (hcard : Nat.card V = 2) : Nonempty (G ≃g completeGraph (Fin 2)) := by
  obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, hall⟩ := isJoinGraph_iff_exists_bipartition.mp h
  have hab : a ≠ b := ne_of_mem_of_not_mem ha hb
  let f : Fin 2 → V := ![a, b]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let _ : Fintype V := Fintype.ofFinite V
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
  let iso : completeGraph (Fin 2) ≃g G :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (f i) (f j) ↔ (completeGraph (Fin 2)).Adj i j
        fin_cases i <;> fin_cases j
        · simp [f]
        · simp [f, hall ha hb]
        · simp [f, (hall ha hb).symm]
        · simp [f] }
  exact ⟨iso.symm⟩

/-- A finite join graph has at least three vertices if and only if it is not isomorphic to `K₂`. -/
theorem IsJoinGraph.three_le_natCard_iff_isEmpty_iso_completeGraph_fin_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : IsJoinGraph G) :
    3 ≤ Nat.card V ↔ IsEmpty (G ≃g completeGraph (Fin 2)) := by
  refine ⟨fun h3 ↦ ⟨fun e ↦ ?_⟩, fun hne ↦ ?_⟩
  · have h2 : Nat.card V = 2 := (Nat.card_congr e.toEquiv).trans (Nat.card_fin 2)
    omega
  · by_contra hlt
    have h2 : Nat.card V = 2 := by have := h.two_le_natCard; omega
    obtain ⟨e⟩ := exists_iso_completeGraph_fin_two h h2
    exact hne.false e

end JoinGraph

/-! ### 2. Cograph Decomposition Trees, Cotrees, and Diner et al. Binarization -/

section CotreeDecomp

/-- Label of an internal node of a cograph decomposition tree: disjoint union (`⊕`) or complete
join (`⊗`). -/
inductive CotreeOp : Type
  | unionOp
  | joinOp
  deriving DecidableEq

/-- Multi-way cograph decomposition tree whose leaves represent `K₁` and whose internal nodes carry
a `CotreeOp` (`unionOp` or `joinOp`) over an ordered list of child subtrees. -/
inductive CotreeDecomp : Type
  | leaf : CotreeDecomp
  | node : CotreeOp → List CotreeDecomp → CotreeDecomp

/-- Auxiliary predicate asserting that every tree in a list is branching (each internal node has at
least two children). -/
@[expose] def CotreeDecomp.isBranchingList : List CotreeDecomp → Prop
  | [] => True
  | .leaf :: cs => CotreeDecomp.isBranchingList cs
  | .node _ cs' :: cs =>
      2 ≤ cs'.length ∧ CotreeDecomp.isBranchingList cs' ∧ CotreeDecomp.isBranchingList cs

/-- A decomposition tree `T` is *branching* if every internal node has at least two children. -/
@[expose] def CotreeDecomp.IsBranching : CotreeDecomp → Prop
  | .leaf => True
  | .node _ cs => 2 ≤ cs.length ∧ CotreeDecomp.isBranchingList cs

private lemma isBranchingList_iff_forall {cs : List CotreeDecomp} :
    CotreeDecomp.isBranchingList cs ↔ ∀ c ∈ cs, c.IsBranching := by
  induction cs with
  | nil => simp [CotreeDecomp.isBranchingList]
  | cons c cs ih =>
    cases c with
    | leaf => simp [CotreeDecomp.isBranchingList, CotreeDecomp.IsBranching, ih]
    | node op cs' => simp [CotreeDecomp.isBranchingList, CotreeDecomp.IsBranching, ih, and_assoc]

@[simp]
theorem CotreeDecomp.isBranching_leaf : CotreeDecomp.leaf.IsBranching ↔ True := Iff.rfl

@[simp]
theorem CotreeDecomp.isBranching_node {op : CotreeOp} {cs : List CotreeDecomp} :
    (CotreeDecomp.node op cs).IsBranching ↔ 2 ≤ cs.length ∧ ∀ c ∈ cs, c.IsBranching := by
  rw [CotreeDecomp.IsBranching, isBranchingList_iff_forall]

/-- Auxiliary predicate asserting that no child of an `op`-node is an internal node labeled `op`,
and all descendants alternate strictly along root-to-leaf paths. -/
@[expose] def CotreeDecomp.isAlternatingList (op : CotreeOp) : List CotreeDecomp → Prop
  | [] => True
  | .leaf :: cs => CotreeDecomp.isAlternatingList op cs
  | .node op' cs' :: cs =>
      op' ≠ op ∧ CotreeDecomp.isAlternatingList op' cs' ∧ CotreeDecomp.isAlternatingList op cs

/-- A decomposition tree `T` is *alternating* (a canonical *cotree*) if no internal node has a
direct child labeled with the same operator (`unionOp` or `joinOp`). -/
@[expose] def CotreeDecomp.IsAlternating : CotreeDecomp → Prop
  | .leaf => True
  | .node op cs => CotreeDecomp.isAlternatingList op cs

private lemma isAlternatingList_iff_forall {op : CotreeOp} {cs : List CotreeDecomp} :
    CotreeDecomp.isAlternatingList op cs ↔
      ∀ c ∈ cs, c.IsAlternating ∧ ∀ op' cs', c = .node op' cs' → op' ≠ op := by
  induction cs generalizing op with
  | nil => simp [CotreeDecomp.isAlternatingList]
  | cons c cs ih =>
    cases c with
    | leaf => simp [CotreeDecomp.isAlternatingList, CotreeDecomp.IsAlternating, ih]
    | node op' cs' =>
      simp only [CotreeDecomp.isAlternatingList, List.mem_cons, forall_eq_or_imp,
        CotreeDecomp.IsAlternating, CotreeDecomp.node.injEq, ne_eq, ih]
      constructor
      · rintro ⟨hne, hcs', hcs⟩
        exact ⟨⟨hcs', fun _ _ ⟨h1, _⟩ ↦ h1 ▸ hne⟩, hcs⟩
      · rintro ⟨⟨hcs', hne⟩, hcs⟩
        exact ⟨hne op' cs' ⟨rfl, rfl⟩, hcs', hcs⟩

@[simp]
theorem CotreeDecomp.isAlternating_leaf : CotreeDecomp.leaf.IsAlternating ↔ True := Iff.rfl

@[simp]
theorem CotreeDecomp.isAlternating_node {op : CotreeOp} {cs : List CotreeDecomp} :
    (CotreeDecomp.node op cs).IsAlternating ↔
      ∀ c ∈ cs, c.IsAlternating ∧ ∀ op' cs', c = .node op' cs' → op' ≠ op :=
  isAlternatingList_iff_forall

/-- Auxiliary predicate asserting that every tree in a list is binary. -/
@[expose] def CotreeDecomp.isBinaryList : List CotreeDecomp → Prop
  | [] => True
  | .leaf :: cs => CotreeDecomp.isBinaryList cs
  | .node _ cs' :: cs =>
      cs'.length = 2 ∧ CotreeDecomp.isBinaryList cs' ∧ CotreeDecomp.isBinaryList cs

/-- A decomposition tree `T` is *binary* if every internal node has exactly two children. -/
@[expose] def CotreeDecomp.IsBinary : CotreeDecomp → Prop
  | .leaf => True
  | .node _ cs => cs.length = 2 ∧ CotreeDecomp.isBinaryList cs

private lemma isBinaryList_iff_forall {cs : List CotreeDecomp} :
    CotreeDecomp.isBinaryList cs ↔ ∀ c ∈ cs, c.IsBinary := by
  induction cs with
  | nil => simp [CotreeDecomp.isBinaryList]
  | cons c cs ih =>
    cases c with
    | leaf => simp [CotreeDecomp.isBinaryList, CotreeDecomp.IsBinary, ih]
    | node op cs' => simp [CotreeDecomp.isBinaryList, CotreeDecomp.IsBinary, ih, and_assoc]

@[simp]
theorem CotreeDecomp.isBinary_leaf : CotreeDecomp.leaf.IsBinary ↔ True := Iff.rfl

@[simp]
theorem CotreeDecomp.isBinary_node {op : CotreeOp} {cs : List CotreeDecomp} :
    (CotreeDecomp.node op cs).IsBinary ↔ cs.length = 2 ∧ ∀ c ∈ cs, c.IsBinary := by
  rw [CotreeDecomp.IsBinary, isBinaryList_iff_forall]

/-- Every binary decomposition tree is branching. -/
theorem CotreeDecomp.IsBinary.isBranching {T : CotreeDecomp} (h : T.IsBinary) : T.IsBranching := by
  refine CotreeDecomp.rec
    (motive_1 := fun T ↦ T.IsBinary → T.IsBranching)
    (motive_2 := fun cs ↦ (∀ c ∈ cs, c.IsBinary) → ∀ c ∈ cs, c.IsBranching)
    (fun _ ↦ trivial)
    (fun op cs ih hbin ↦ by
      rw [CotreeDecomp.isBinary_node] at hbin
      exact CotreeDecomp.isBranching_node.mpr ⟨by omega, ih hbin.2⟩)
    (fun _ _ hc ↦ (List.not_mem_nil hc).elim)
    (fun c cs ihc ihcs hmem d hd ↦ by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ihc (hmem d List.mem_cons_self)
      · exact ihcs (fun e he ↦ hmem e (List.mem_cons_of_mem c he)) d hd)
    T h

mutual
  /-- Vertex set of a decomposition tree `T`, corresponding bijectively to the leaves of `T`. -/
  @[expose] def CotreeDecomp.Vertex : CotreeDecomp → Type
    | .leaf => Unit
    | .node _ cs => Σ i : Fin cs.length, CotreeDecomp.vertexAt cs i

  /-- Leaf vertex type of the `i`-th child in a list of decomposition subtrees. -/
  @[expose] def CotreeDecomp.vertexAt : (cs : List CotreeDecomp) → Fin cs.length → Type
    | [], i => Fin.elim0 i
    | c :: _, ⟨0, _⟩ => c.Vertex
    | _ :: cs, ⟨k + 1, h⟩ => CotreeDecomp.vertexAt cs ⟨k, Nat.lt_of_succ_lt_succ h⟩
end

mutual
  /-- Simple graph represented by a cograph decomposition tree `T`, evaluating leaves to `K₁`,
  `unionOp` nodes to `sigmaSum`, and `joinOp` nodes to `sigmaJoin`. -/
  @[expose] def CotreeDecomp.toGraph : (T : CotreeDecomp) → SimpleGraph T.Vertex
    | .leaf => (⊥ : SimpleGraph Unit)
    | .node .unionOp cs => sigmaSum (CotreeDecomp.toGraphAt cs)
    | .node .joinOp cs => sigmaJoin (CotreeDecomp.toGraphAt cs)

  /-- Graph represented by the `i`-th child in a list of decomposition subtrees. -/
  @[expose] def CotreeDecomp.toGraphAt :
      (cs : List CotreeDecomp) → (i : Fin cs.length) → SimpleGraph (CotreeDecomp.vertexAt cs i)
    | [], i => Fin.elim0 i
    | c :: _, ⟨0, _⟩ => c.toGraph
    | _ :: cs, ⟨k + 1, h⟩ => CotreeDecomp.toGraphAt cs ⟨k, Nat.lt_of_succ_lt_succ h⟩
end

/-- Equality identifying `CotreeDecomp.vertexAt cs i` with `(cs[i]).Vertex`. -/
theorem CotreeDecomp.vertexAt_eq (cs : List CotreeDecomp) (i : Fin cs.length) :
    CotreeDecomp.vertexAt cs i = (cs[i]).Vertex := by
  induction cs with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    rcases i with ⟨_ | k, h⟩
    · rfl
    · exact ih ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Canonical graph isomorphism identifying `CotreeDecomp.toGraphAt cs i` with `(cs[i]).toGraph`. -/
def CotreeDecomp.toGraphAtIso (cs : List CotreeDecomp) (i : Fin cs.length) :
    CotreeDecomp.toGraphAt cs i ≃g (cs[i]).toGraph :=
  match cs, i with
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => Iso.refl
  | _ :: cs, ⟨k + 1, h⟩ => CotreeDecomp.toGraphAtIso cs ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Canonical vertex equivalence `(node op cs).Vertex ≃ Σ i : Fin cs.length, (cs[i]).Vertex`. -/
def CotreeDecomp.vertexNodeEquiv (op : CotreeOp) (cs : List CotreeDecomp) :
    (CotreeDecomp.node op cs).Vertex ≃ Σ i : Fin cs.length, (cs[i]).Vertex :=
  Equiv.sigmaCongrRight fun i ↦ (CotreeDecomp.toGraphAtIso cs i).toEquiv

/-- Canonical isomorphism `(node .unionOp cs).toGraph ≃g sigmaSum (fun i ↦ (cs[i]).toGraph)`. -/
def CotreeDecomp.toGraphNodeUnionIso (cs : List CotreeDecomp) :
    (CotreeDecomp.node .unionOp cs).toGraph ≃g
      sigmaSum (fun i : Fin cs.length ↦ (cs[i]).toGraph) :=
  Iso.sigmaSumCongr (CotreeDecomp.toGraphAtIso cs)

/-- Canonical isomorphism `(node .joinOp cs).toGraph ≃g sigmaJoin (fun i ↦ (cs[i]).toGraph)`. -/
def CotreeDecomp.toGraphNodeJoinIso (cs : List CotreeDecomp) :
    (CotreeDecomp.node .joinOp cs).toGraph ≃g
      sigmaJoin (fun i : Fin cs.length ↦ (cs[i]).toGraph) :=
  Iso.sigmaJoinCongr (CotreeDecomp.toGraphAtIso cs)

/-- Every cograph decomposition tree evaluates to a cograph. -/
theorem CotreeDecomp.toGraph_isCograph (T : CotreeDecomp) : T.toGraph.IsCograph :=
  CotreeDecomp.rec
    (motive_1 := fun T ↦ T.toGraph.IsCograph)
    (motive_2 := fun cs ↦ ∀ i : Fin cs.length, (CotreeDecomp.toGraphAt cs i).IsCograph)
    isCograph_bot
    (fun op cs ih ↦ by
      cases op
      · exact sigmaSum_isCograph_iff.mpr ih
      · exact sigmaJoin_isCograph_iff.mpr ih)
    (fun i ↦ Fin.elim0 i)
    (fun c cs ihc ihcs i ↦ by
      rcases i with ⟨_ | k, h⟩
      · exact ihc
      · exact ihcs ⟨k, Nat.lt_of_succ_lt_succ h⟩)
    T

/-- Every branching cograph decomposition tree has a nonempty vertex set. -/
theorem CotreeDecomp.IsBranching.nonempty_vertex {T : CotreeDecomp} (h : T.IsBranching) :
    Nonempty T.Vertex :=
  CotreeDecomp.rec
    (motive_1 := fun T ↦ T.IsBranching → Nonempty T.Vertex)
    (motive_2 := fun cs ↦ (∀ c ∈ cs, c.IsBranching) → ∀ i : Fin cs.length,
      Nonempty (CotreeDecomp.vertexAt cs i))
    (fun _ ↦ ⟨()⟩)
    (fun op cs ih hbr ↦ by
      rw [CotreeDecomp.isBranching_node] at hbr
      obtain ⟨v0⟩ := ih hbr.2 ⟨0, by omega⟩
      exact ⟨⟨⟨0, by omega⟩, v0⟩⟩)
    (fun _ i ↦ Fin.elim0 i)
    (fun c cs ihc ihcs hbr i ↦ by
      rcases i with ⟨_ | k, hlt⟩
      · exact ihc (hbr c List.mem_cons_self)
      · exact ihcs (fun d hd ↦ hbr d (List.mem_cons_of_mem c hd)) ⟨k, Nat.lt_of_succ_lt_succ hlt⟩)
    T h

/-- Diner et al. grouping step on an internal node `op` whose child list has already been
binarized: whenever `cs` has more than two children `t₁ :: t₂ :: t₃ :: rest`, group `t₁, t₂` under
a fresh node `node op [t₁, t₂]` of the same operator `op` and recurse. -/
@[expose] def CotreeDecomp.binarizeNode (op : CotreeOp) : List CotreeDecomp → CotreeDecomp
  | [] => .node op []
  | [t] => .node op [t]
  | [t₁, t₂] => .node op [t₁, t₂]
  | t₁ :: t₂ :: t₃ :: rest => CotreeDecomp.binarizeNode op (.node op [t₁, t₂] :: t₃ :: rest)
termination_by cs => cs.length

/-- Recursively binarize a list of decomposition subtrees. -/
@[expose] def CotreeDecomp.binarizeList : List CotreeDecomp → List CotreeDecomp
  | [] => []
  | .leaf :: cs => .leaf :: CotreeDecomp.binarizeList cs
  | .node op cs' :: cs =>
      CotreeDecomp.binarizeNode op (CotreeDecomp.binarizeList cs') :: CotreeDecomp.binarizeList cs

/-- Diner et al. cotree binarization: recursively binarize all child subtrees and group nodes with
more than two children into binary trees of the same operator. -/
@[expose] def CotreeDecomp.binarize : CotreeDecomp → CotreeDecomp
  | .leaf => .leaf
  | .node op cs => CotreeDecomp.binarizeNode op (CotreeDecomp.binarizeList cs)

@[simp]
theorem CotreeDecomp.binarize_leaf : CotreeDecomp.leaf.binarize = .leaf := rfl

private lemma binarizeList_eq_map (cs : List CotreeDecomp) :
    CotreeDecomp.binarizeList cs = cs.map CotreeDecomp.binarize := by
  induction cs with
  | nil => simp [CotreeDecomp.binarizeList]
  | cons c cs ih =>
    cases c with
    | leaf => simp [CotreeDecomp.binarizeList, CotreeDecomp.binarize, ih]
    | node op' cs' => simp [CotreeDecomp.binarizeList, CotreeDecomp.binarize, ih]

@[simp]
theorem CotreeDecomp.binarize_node (op : CotreeOp) (cs : List CotreeDecomp) :
    (CotreeDecomp.node op cs).binarize =
      CotreeDecomp.binarizeNode op (cs.map CotreeDecomp.binarize) := by
  simp [CotreeDecomp.binarize, binarizeList_eq_map]

private lemma binarizeNode_isBinary_and_isBranching (op : CotreeOp) :
    ∀ cs : List CotreeDecomp, 2 ≤ cs.length →
      (∀ c ∈ cs, c.IsBinary ∧ c.IsBranching) →
      (CotreeDecomp.binarizeNode op cs).IsBinary ∧
        (CotreeDecomp.binarizeNode op cs).IsBranching := by
  intro cs
  induction hn : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    intro hlen hall
    rcases cs with _ | ⟨t₁, _ | ⟨t₂, _ | ⟨t₃, rest⟩⟩⟩
    · simp at hn; omega
    · simp at hn; omega
    · rw [CotreeDecomp.binarizeNode]
      refine ⟨CotreeDecomp.isBinary_node.mpr ⟨rfl, fun c hc ↦ ?_⟩,
        CotreeDecomp.isBranching_node.mpr ⟨le_rfl, fun c hc ↦ ?_⟩⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact (hall _ List.mem_cons_self).1
        · obtain rfl := List.mem_singleton.mp hc
          exact (hall _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact (hall _ List.mem_cons_self).2
        · obtain rfl := List.mem_singleton.mp hc
          exact (hall _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    · rw [CotreeDecomp.binarizeNode]
      have hsub : (CotreeDecomp.node op [t₁, t₂] :: t₃ :: rest).length < n := by
        subst hn; simp
      have ht1 := hall t₁ List.mem_cons_self
      have ht2 := hall t₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpair_bin : (CotreeDecomp.node op [t₁, t₂]).IsBinary := by
        rw [CotreeDecomp.isBinary_node]
        exact ⟨rfl, fun c hc ↦ by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ht1.1
          · obtain rfl := List.mem_singleton.mp hc; exact ht2.1⟩
      have hpair_br : (CotreeDecomp.node op [t₁, t₂]).IsBranching := hpair_bin.isBranching
      refine ih _ hsub (.node op [t₁, t₂] :: t₃ :: rest) rfl (by simp) fun c hc ↦ ?_
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨hpair_bin, hpair_br⟩
      · exact hall c (List.mem_cons_of_mem t₁ (List.mem_cons_of_mem t₂ hc))

private lemma isBranching_binarize_both {T : CotreeDecomp} (h : T.IsBranching) :
    T.binarize.IsBinary ∧ T.binarize.IsBranching :=
  CotreeDecomp.rec
    (motive_1 := fun T ↦ T.IsBranching → T.binarize.IsBinary ∧ T.binarize.IsBranching)
    (motive_2 := fun cs ↦ (∀ c ∈ cs, c.IsBranching) →
      ∀ c ∈ cs.map CotreeDecomp.binarize, c.IsBinary ∧ c.IsBranching)
    (fun _ ↦ ⟨trivial, trivial⟩)
    (fun op cs ih hbr ↦ by
      rw [CotreeDecomp.isBranching_node] at hbr
      rw [CotreeDecomp.binarize_node]
      exact binarizeNode_isBinary_and_isBranching op _ (by simpa using hbr.1) (ih hbr.2))
    (fun _ _ hc ↦ (List.not_mem_nil hc).elim)
    (fun c cs ihc ihcs hbr d hd ↦ by
      rw [List.map_cons] at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ihc (hbr c List.mem_cons_self)
      · exact ihcs (fun e he ↦ hbr e (List.mem_cons_of_mem c he)) d hd)
    T h

/-- Diner et al. binarization of any branching decomposition tree is binary. -/
theorem CotreeDecomp.IsBranching.isBinary_binarize {T : CotreeDecomp} (h : T.IsBranching) :
    T.binarize.IsBinary :=
  (isBranching_binarize_both h).1

/-- Diner et al. binarization preserves the branching property of decomposition trees. -/
theorem CotreeDecomp.IsBranching.binarize {T : CotreeDecomp} (h : T.IsBranching) :
    T.binarize.IsBranching :=
  (isBranching_binarize_both h).2

private def groupTwoEquiv (op : CotreeOp) (t₁ t₂ : CotreeDecomp) (ts : List CotreeDecomp) :
    (CotreeDecomp.node op (.node op [t₁, t₂] :: ts)).Vertex ≃
      (CotreeDecomp.node op (t₁ :: t₂ :: ts)).Vertex where
  toFun
    | ⟨⟨0, _⟩, ⟨⟨0, _⟩, x⟩⟩ => ⟨⟨0, by simp⟩, x⟩
    | ⟨⟨0, _⟩, ⟨⟨1, _⟩, x⟩⟩ => ⟨⟨1, by simp⟩, x⟩
    | ⟨⟨k + 1, h⟩, x⟩ => ⟨⟨k + 2, by simpa using Nat.succ_lt_succ h⟩, x⟩
  invFun
    | ⟨⟨0, _⟩, x⟩ => ⟨⟨0, by simp⟩, ⟨⟨0, by simp⟩, x⟩⟩
    | ⟨⟨1, _⟩, x⟩ => ⟨⟨0, by simp⟩, ⟨⟨1, by simp⟩, x⟩⟩
    | ⟨⟨k + 2, h⟩, x⟩ => ⟨⟨k + 1, by simpa using Nat.lt_of_succ_lt_succ h⟩, x⟩
  left_inv x := by
    rcases x with ⟨⟨_ | k, hk⟩, y⟩
    · rcases y with ⟨⟨_ | _ | j, hj⟩, z⟩
      · rfl
      · rfl
      · simp at hj
    · rfl
  right_inv x := by
    rcases x with ⟨⟨_ | _ | k, hk⟩, y⟩
    · rfl
    · rfl
    · rfl

private lemma node_toGraph_adj_same (op : CotreeOp) (cs : List CotreeDecomp)
    (i : Fin cs.length) (u v : CotreeDecomp.vertexAt cs i) :
    (CotreeDecomp.node op cs).toGraph.Adj (⟨i, u⟩ : (CotreeDecomp.node op cs).Vertex)
      (⟨i, v⟩ : (CotreeDecomp.node op cs).Vertex) ↔ (CotreeDecomp.toGraphAt cs i).Adj u v := by
  cases op
  · change (sigmaSum (CotreeDecomp.toGraphAt cs)).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ _
    simp [sigmaSum_adj]
  · change (sigmaJoin (CotreeDecomp.toGraphAt cs)).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ _
    simp [sigmaJoin_adj]

private lemma node_toGraph_adj_ne (op : CotreeOp) (cs : List CotreeDecomp)
    (i j : Fin cs.length) (hij : i ≠ j)
    (u : CotreeDecomp.vertexAt cs i) (v : CotreeDecomp.vertexAt cs j) :
    (CotreeDecomp.node op cs).toGraph.Adj (⟨i, u⟩ : (CotreeDecomp.node op cs).Vertex)
      (⟨j, v⟩ : (CotreeDecomp.node op cs).Vertex) ↔ op = .joinOp := by
  cases op
  · change (sigmaSum (CotreeDecomp.toGraphAt cs)).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ _
    simp [sigmaSum_adj, hij]
  · change (sigmaJoin (CotreeDecomp.toGraphAt cs)).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ _
    simp [sigmaJoin_adj, hij]

private lemma groupTwoIso_adj (op : CotreeOp) (t₁ t₂ : CotreeDecomp) (ts : List CotreeDecomp) :
    ∀ x y : (CotreeDecomp.node op (.node op [t₁, t₂] :: ts)).Vertex,
      (CotreeDecomp.node op (t₁ :: t₂ :: ts)).toGraph.Adj
        (groupTwoEquiv op t₁ t₂ ts x) (groupTwoEquiv op t₁ t₂ ts y) ↔
      (CotreeDecomp.node op (.node op [t₁, t₂] :: ts)).toGraph.Adj x y
  | ⟨⟨0, h0⟩, ⟨⟨0, h1⟩, u⟩⟩, ⟨⟨0, h2⟩, ⟨⟨0, h3⟩, v⟩⟩ =>
    (node_toGraph_adj_same op (t₁ :: t₂ :: ts) 0 u v).trans
      ((node_toGraph_adj_same op [t₁, t₂] 0 u v).symm.trans
        (node_toGraph_adj_same op (.node op [t₁, t₂] :: ts) ⟨0, h0⟩
          ⟨⟨0, h1⟩, u⟩ ⟨⟨0, h3⟩, v⟩).symm)
  | ⟨⟨0, h0⟩, ⟨⟨0, h1⟩, u⟩⟩, ⟨⟨0, h2⟩, ⟨⟨1, h3⟩, v⟩⟩ =>
    (node_toGraph_adj_ne op (t₁ :: t₂ :: ts) 0 1 (by simp) u v).trans
      ((node_toGraph_adj_ne op [t₁, t₂] 0 1 (by simp) u v).symm.trans
        (node_toGraph_adj_same op (.node op [t₁, t₂] :: ts) ⟨0, h0⟩
          ⟨⟨0, h1⟩, u⟩ ⟨⟨1, h3⟩, v⟩).symm)
  | ⟨⟨0, h0⟩, ⟨⟨0, h1⟩, u⟩⟩, ⟨⟨m + 1, hm⟩, y'⟩ =>
    (node_toGraph_adj_ne op (t₁ :: t₂ :: ts) 0 ⟨m + 2, Nat.succ_lt_succ hm⟩
        (by simp [Fin.ext_iff]) u y').trans
      (node_toGraph_adj_ne op (.node op [t₁, t₂] :: ts) ⟨0, h0⟩ ⟨m + 1, hm⟩
        (by simp [Fin.ext_iff]) ⟨⟨0, h1⟩, u⟩ y').symm
  | ⟨⟨0, h0⟩, ⟨⟨1, h1⟩, u⟩⟩, ⟨⟨0, h2⟩, ⟨⟨0, h3⟩, v⟩⟩ =>
    (node_toGraph_adj_ne op (t₁ :: t₂ :: ts) 1 0 (by simp) u v).trans
      ((node_toGraph_adj_ne op [t₁, t₂] 1 0 (by simp) u v).symm.trans
        (node_toGraph_adj_same op (.node op [t₁, t₂] :: ts) ⟨0, h0⟩
          ⟨⟨1, h1⟩, u⟩ ⟨⟨0, h3⟩, v⟩).symm)
  | ⟨⟨0, h0⟩, ⟨⟨1, h1⟩, u⟩⟩, ⟨⟨0, h2⟩, ⟨⟨1, h3⟩, v⟩⟩ =>
    (node_toGraph_adj_same op (t₁ :: t₂ :: ts) 1 u v).trans
      ((node_toGraph_adj_same op [t₁, t₂] 1 u v).symm.trans
        (node_toGraph_adj_same op (.node op [t₁, t₂] :: ts) ⟨0, h0⟩
          ⟨⟨1, h1⟩, u⟩ ⟨⟨1, h3⟩, v⟩).symm)
  | ⟨⟨0, h0⟩, ⟨⟨1, h1⟩, u⟩⟩, ⟨⟨m + 1, hm⟩, y'⟩ =>
    (node_toGraph_adj_ne op (t₁ :: t₂ :: ts) 1 ⟨m + 2, Nat.succ_lt_succ hm⟩
        (by simp [Fin.ext_iff]) u y').trans
      (node_toGraph_adj_ne op (.node op [t₁, t₂] :: ts) ⟨0, h0⟩ ⟨m + 1, hm⟩
        (by simp [Fin.ext_iff]) ⟨⟨1, h1⟩, u⟩ y').symm
  | ⟨⟨0, _⟩, ⟨⟨j + 2, hj⟩, _⟩⟩, _ => False.elim (by simp at hj)
  | _, ⟨⟨0, _⟩, ⟨⟨j + 2, hj⟩, _⟩⟩ => False.elim (by simp at hj)
  | ⟨⟨k + 1, hk⟩, x'⟩, ⟨⟨0, h0⟩, ⟨⟨0, h1⟩, v⟩⟩ =>
    (node_toGraph_adj_ne op (t₁ :: t₂ :: ts) ⟨k + 2, Nat.succ_lt_succ hk⟩ 0
        (by simp [Fin.ext_iff]) x' v).trans
      (node_toGraph_adj_ne op (.node op [t₁, t₂] :: ts) ⟨k + 1, hk⟩ ⟨0, h0⟩
        (by simp [Fin.ext_iff]) x' ⟨⟨0, h1⟩, v⟩).symm
  | ⟨⟨k + 1, hk⟩, x'⟩, ⟨⟨0, h0⟩, ⟨⟨1, h1⟩, v⟩⟩ =>
    (node_toGraph_adj_ne op (t₁ :: t₂ :: ts) ⟨k + 2, Nat.succ_lt_succ hk⟩ 1
        (by simp [Fin.ext_iff]) x' v).trans
      (node_toGraph_adj_ne op (.node op [t₁, t₂] :: ts) ⟨k + 1, hk⟩ ⟨0, h0⟩
        (by simp [Fin.ext_iff]) x' ⟨⟨1, h1⟩, v⟩).symm
  | ⟨⟨k + 1, hk⟩, x'⟩, ⟨⟨m + 1, hm⟩, y'⟩ => by
    by_cases hkm : k = m
    · subst hkm
      exact (node_toGraph_adj_same op (t₁ :: t₂ :: ts) ⟨k + 2, Nat.succ_lt_succ hk⟩ x' y').trans
        (node_toGraph_adj_same op (.node op [t₁, t₂] :: ts) ⟨k + 1, hk⟩ x' y').symm
    · exact (node_toGraph_adj_ne op (t₁ :: t₂ :: ts)
          ⟨k + 2, Nat.succ_lt_succ hk⟩ ⟨m + 2, Nat.succ_lt_succ hm⟩
          (by simp [Fin.ext_iff, hkm]) x' y').trans
        (node_toGraph_adj_ne op (.node op [t₁, t₂] :: ts) ⟨k + 1, hk⟩ ⟨m + 1, hm⟩
          (by simp [Fin.ext_iff, hkm]) x' y').symm

private def groupTwoIso (op : CotreeOp) (t₁ t₂ : CotreeDecomp) (ts : List CotreeDecomp) :
    (CotreeDecomp.node op (.node op [t₁, t₂] :: ts)).toGraph ≃g
      (CotreeDecomp.node op (t₁ :: t₂ :: ts)).toGraph :=
  ⟨groupTwoEquiv op t₁ t₂ ts, fun {x y} ↦ groupTwoIso_adj op t₁ t₂ ts x y⟩

private def binarizeNodeIso (op : CotreeOp) :
    ∀ cs : List CotreeDecomp, (CotreeDecomp.binarizeNode op cs).toGraph ≃g
      (CotreeDecomp.node op cs).toGraph
  | [] => by rw [CotreeDecomp.binarizeNode]
  | [t] => by rw [CotreeDecomp.binarizeNode]
  | [t₁, t₂] => by rw [CotreeDecomp.binarizeNode]
  | t₁ :: t₂ :: t₃ :: rest => by
    rw [CotreeDecomp.binarizeNode]
    exact (binarizeNodeIso op (.node op [t₁, t₂] :: t₃ :: rest)).trans
      (groupTwoIso op t₁ t₂ (t₃ :: rest))
termination_by cs => cs.length

private def binarizeCongrIso (op : CotreeOp) (cs₁ cs₂ : List CotreeDecomp)
    (hlen : cs₁.length = cs₂.length)
    (e : ∀ i : Fin cs₁.length,
      CotreeDecomp.toGraphAt cs₁ i ≃g CotreeDecomp.toGraphAt cs₂ ⟨i.1, hlen ▸ i.isLt⟩) :
    (CotreeDecomp.node op cs₁).toGraph ≃g (CotreeDecomp.node op cs₂).toGraph := by
  let eqv : (CotreeDecomp.node op cs₁).Vertex ≃ (CotreeDecomp.node op cs₂).Vertex :=
    { toFun := fun ⟨i, x⟩ ↦ ⟨⟨i.1, hlen ▸ i.isLt⟩, e i x⟩
      invFun := fun ⟨j, y⟩ ↦ ⟨⟨j.1, hlen.symm ▸ j.isLt⟩, (e ⟨j.1, hlen.symm ▸ j.isLt⟩).symm y⟩
      left_inv := fun ⟨i, x⟩ ↦ by dsimp; rw [(e i).symm_apply_apply]
      right_inv := fun ⟨j, y⟩ ↦ by dsimp; rw [(e ⟨j.1, hlen.symm ▸ j.isLt⟩).apply_symm_apply] }
  refine ⟨eqv, fun {x y} ↦ ?_⟩
  rcases x with ⟨i, x'⟩; rcases y with ⟨j, y'⟩
  by_cases hij : i = j
  · subst hij
    exact (node_toGraph_adj_same op cs₂ ⟨i.1, hlen ▸ i.isLt⟩ (e i x') (e i y')).trans
      (((e i).map_adj_iff).trans (node_toGraph_adj_same op cs₁ i x' y').symm)
  · have hij' : (⟨i.1, hlen ▸ i.isLt⟩ : Fin cs₂.length) ≠ ⟨j.1, hlen ▸ j.isLt⟩ :=
      fun h ↦ hij (Fin.ext (Fin.mk.inj h))
    exact (node_toGraph_adj_ne op cs₂ ⟨i.1, hlen ▸ i.isLt⟩ ⟨j.1, hlen ▸ j.isLt⟩
        hij' (e i x') (e j y')).trans
      (node_toGraph_adj_ne op cs₁ i j hij x' y').symm

private def binarizeMapIso (cs : List CotreeDecomp)
    (h : ∀ i : Fin cs.length,
      (CotreeDecomp.toGraphAt (cs.map CotreeDecomp.binarize)
        ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (List.length_map _).symm⟩) ≃g
        CotreeDecomp.toGraphAt cs i)
    (op : CotreeOp) :
    (CotreeDecomp.node op (cs.map CotreeDecomp.binarize)).toGraph ≃g
      (CotreeDecomp.node op cs).toGraph :=
  binarizeCongrIso op (cs.map CotreeDecomp.binarize) cs (List.length_map _)
    fun i ↦ h ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (List.length_map _)⟩

private lemma binarizeIsoAndList (T : CotreeDecomp) :
    Nonempty (T.binarize.toGraph ≃g T.toGraph) :=
  CotreeDecomp.rec
    (motive_1 := fun T ↦ Nonempty (T.binarize.toGraph ≃g T.toGraph))
    (motive_2 := fun cs ↦ ∀ i : Fin cs.length,
      Nonempty ((CotreeDecomp.toGraphAt (cs.map CotreeDecomp.binarize)
        ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (List.length_map _).symm⟩) ≃g
        CotreeDecomp.toGraphAt cs i))
    ⟨Iso.refl⟩
    (fun op cs ih ↦ by
      rw [CotreeDecomp.binarize_node]
      exact ⟨(binarizeNodeIso op (cs.map CotreeDecomp.binarize)).trans
        (binarizeMapIso cs (fun i ↦ (ih i).some) op)⟩)
    (fun i ↦ Fin.elim0 i)
    (fun c cs ihc ihcs i ↦ by
      rcases i with ⟨_ | k, hk⟩
      · exact ihc
      · exact ihcs ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
    T

/-- Diner et al. cotree binarization preserves the represented simple graph up to isomorphism. -/
noncomputable def CotreeDecomp.binarizeIso (T : CotreeDecomp) : T.binarize.toGraph ≃g T.toGraph :=
  (binarizeIsoAndList T).some

private def opChildren : CotreeOp → CotreeDecomp → List CotreeDecomp
  | .unionOp, .node .unionOp cs => cs
  | .joinOp, .node .joinOp cs => cs
  | _, T => [T]

private def combineCotree (op : CotreeOp) (T₁ T₂ : CotreeDecomp) : CotreeDecomp :=
  .node op (opChildren op T₁ ++ opChildren op T₂)

private lemma opChildren_spec : ∀ {op : CotreeOp} {T : CotreeDecomp},
    T.IsBranching → T.IsAlternating →
    1 ≤ (opChildren op T).length ∧
      ∀ c ∈ opChildren op T, c.IsBranching ∧ c.IsAlternating ∧
        ∀ op' cs', c = .node op' cs' → op' ≠ op
  | .unionOp, .leaf, _, _ | .joinOp, .leaf, _, _ =>
    ⟨le_rfl, fun _ hc ↦ List.mem_singleton.mp hc ▸ ⟨trivial, trivial, fun _ _ h ↦ nomatch h⟩⟩
  | .unionOp, .node .unionOp _, hB, hA =>
    ⟨by have := (CotreeDecomp.isBranching_node.mp hB).1; dsimp [opChildren]; omega,
     fun c hc ↦ ⟨(CotreeDecomp.isBranching_node.mp hB).2 c hc,
       CotreeDecomp.isAlternating_node.mp hA c hc⟩⟩
  | .joinOp, .node .joinOp _, hB, hA =>
    ⟨by have := (CotreeDecomp.isBranching_node.mp hB).1; dsimp [opChildren]; omega,
     fun c hc ↦ ⟨(CotreeDecomp.isBranching_node.mp hB).2 c hc,
       CotreeDecomp.isAlternating_node.mp hA c hc⟩⟩
  | .unionOp, .node .joinOp _, hB, hA | .joinOp, .node .unionOp _, hB, hA =>
    ⟨le_rfl, fun _ hc ↦
      List.mem_singleton.mp hc ▸ ⟨hB, hA, fun _ _ h ↦ by cases h; decide⟩⟩

private lemma combineCotree_spec {op : CotreeOp} {T₁ T₂ : CotreeDecomp}
    (hB₁ : T₁.IsBranching) (hA₁ : T₁.IsAlternating)
    (hB₂ : T₂.IsBranching) (hA₂ : T₂.IsAlternating) :
    (combineCotree op T₁ T₂).IsBranching ∧ (combineCotree op T₁ T₂).IsAlternating := by
  obtain ⟨hl₁, hm₁⟩ := opChildren_spec (op := op) hB₁ hA₁
  obtain ⟨hl₂, hm₂⟩ := opChildren_spec (op := op) hB₂ hA₂
  have hall : ∀ c ∈ opChildren op T₁ ++ opChildren op T₂,
      c.IsBranching ∧ c.IsAlternating ∧ ∀ op' cs', c = .node op' cs' → op' ≠ op :=
    fun c hc ↦ (List.mem_append.mp hc).elim (hm₁ c) (hm₂ c)
  exact ⟨CotreeDecomp.isBranching_node.mpr
      ⟨by rw [List.length_append]; omega, fun c hc ↦ (hall c hc).1⟩,
    CotreeDecomp.isAlternating_node.mpr fun c hc ↦ (hall c hc).2⟩

private def opGraph {V W : Type*} :
    CotreeOp → SimpleGraph V → SimpleGraph W → SimpleGraph (V ⊕ W)
  | .unionOp => SimpleGraph.sum
  | .joinOp => SimpleGraph.join

private def opGraphCongr {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (op : CotreeOp) (f : G ≃g G') (g : H ≃g H') :
    opGraph op G H ≃g opGraph op G' H' :=
  match op with
  | .unionOp => Iso.sumCongr f g
  | .joinOp => Iso.joinCongr f g

private def opGraphAssoc {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (op : CotreeOp) :
    opGraph op (opGraph op G H) K ≃g opGraph op G (opGraph op H K) :=
  match op with
  | .unionOp => Iso.sumAssoc
  | .joinOp => Iso.joinAssoc

private def nodeSingletonIso (op : CotreeOp) (T : CotreeDecomp) :
    (CotreeDecomp.node op [T]).toGraph ≃g T.toGraph where
  toEquiv :=
    { toFun := fun | ⟨⟨0, _⟩, u⟩ => u | ⟨⟨_ + 1, hk⟩, _⟩ => False.elim (by simp at hk)
      invFun := fun u ↦ ⟨⟨0, Nat.zero_lt_one⟩, u⟩
      left_inv := fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨_ + 1, hk⟩, _⟩ => False.elim (by simp at hk)
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨_ | k, hk⟩, u⟩
    · rcases y with ⟨⟨_ | m, hm⟩, v⟩
      · exact (node_toGraph_adj_same op [T] ⟨0, hk⟩ u v).symm
      · simp at hm
    · simp at hk

private def nodeOpChildrenIso : (op : CotreeOp) → (T : CotreeDecomp) →
    (CotreeDecomp.node op (opChildren op T)).toGraph ≃g T.toGraph
  | .unionOp, .node .unionOp _ => Iso.refl
  | .joinOp, .node .joinOp _ => Iso.refl
  | .unionOp, .leaf => nodeSingletonIso .unionOp .leaf
  | .joinOp, .leaf => nodeSingletonIso .joinOp .leaf
  | .unionOp, .node .joinOp cs => nodeSingletonIso .unionOp (.node .joinOp cs)
  | .joinOp, .node .unionOp cs => nodeSingletonIso .joinOp (.node .unionOp cs)

private def nodeConsIso (op : CotreeOp) (c : CotreeDecomp) (xs : List CotreeDecomp) :
    (CotreeDecomp.node op (c :: xs)).toGraph ≃g
      opGraph op c.toGraph (CotreeDecomp.node op xs).toGraph where
  toEquiv :=
    { toFun := fun
        | ⟨⟨0, _⟩, u⟩ => .inl u
        | ⟨⟨k + 1, h⟩, u⟩ => .inr ⟨⟨k, Nat.lt_of_succ_lt_succ h⟩, u⟩
      invFun := fun
        | .inl u => ⟨⟨0, Nat.zero_lt_succ _⟩, u⟩
        | .inr ⟨⟨k, hk⟩, u⟩ => ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, u⟩
      left_inv := fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨_ + 1, _⟩, _⟩ => rfl
      right_inv := fun | .inl _ => rfl | .inr ⟨⟨_, _⟩, _⟩ => rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨_ | k, hk⟩, u⟩ <;> rcases y with ⟨⟨_ | m, hm⟩, v⟩
    · cases op
      · exact sum_adj_inl.trans (node_toGraph_adj_same .unionOp (c :: xs) ⟨0, hk⟩ u v).symm
      · exact join_adj_inl.trans (node_toGraph_adj_same .joinOp (c :: xs) ⟨0, hk⟩ u v).symm
    · cases op
      · exact iff_of_false (fun h ↦ nomatch h) fun h ↦
          nomatch (node_toGraph_adj_ne .unionOp (c :: xs) ⟨0, hk⟩ ⟨m + 1, hm⟩
            (by simp [Fin.ext_iff]) u v).mp h
      · exact iff_of_true (join_adj_inl_inr _ _)
          ((node_toGraph_adj_ne .joinOp (c :: xs) ⟨0, hk⟩ ⟨m + 1, hm⟩
            (by simp [Fin.ext_iff]) u v).mpr rfl)
    · cases op
      · exact iff_of_false (fun h ↦ nomatch h) fun h ↦
          nomatch (node_toGraph_adj_ne .unionOp (c :: xs) ⟨k + 1, hk⟩ ⟨0, hm⟩
            (by simp [Fin.ext_iff]) u v).mp h
      · exact iff_of_true (join_adj_inr_inl _ _)
          ((node_toGraph_adj_ne .joinOp (c :: xs) ⟨k + 1, hk⟩ ⟨0, hm⟩
            (by simp [Fin.ext_iff]) u v).mpr rfl)
    · have hadj : (CotreeDecomp.node op xs).toGraph.Adj
          ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, u⟩ ⟨⟨m, Nat.lt_of_succ_lt_succ hm⟩, v⟩ ↔
          (CotreeDecomp.node op (c :: xs)).toGraph.Adj ⟨⟨k + 1, hk⟩, u⟩ ⟨⟨m + 1, hm⟩, v⟩ := by
        by_cases hkm : k = m
        · subst hkm
          exact (node_toGraph_adj_same op xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ u v).trans
            (node_toGraph_adj_same op (c :: xs) ⟨k + 1, hk⟩ u v).symm
        · exact (node_toGraph_adj_ne op xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩
              ⟨m, Nat.lt_of_succ_lt_succ hm⟩ (by simp [Fin.ext_iff, hkm]) u v).trans
            (node_toGraph_adj_ne op (c :: xs) ⟨k + 1, hk⟩ ⟨m + 1, hm⟩
              (by simp [Fin.ext_iff, hkm]) u v).symm
      cases op
      · exact sum_adj_inr.trans hadj
      · exact join_adj_inr.trans hadj

private def nodeAppendIso (op : CotreeOp) :
    ∀ cs₁ cs₂ : List CotreeDecomp,
      (CotreeDecomp.node op (cs₁ ++ cs₂)).toGraph ≃g
        opGraph op (CotreeDecomp.node op cs₁).toGraph (CotreeDecomp.node op cs₂).toGraph
  | [], _ =>
    { toEquiv :=
        { toFun := Sum.inr
          invFun := fun | .inl x => Fin.elim0 x.1 | .inr y => y
          left_inv := fun _ ↦ rfl
          right_inv := fun | .inl x => Fin.elim0 x.1 | .inr _ => rfl }
      map_rel_iff' := match op with | .unionOp => sum_adj_inr | .joinOp => join_adj_inr }
  | c :: cs, cs₂ =>
    ((nodeConsIso op c (cs ++ cs₂)).trans
      (opGraphCongr op Iso.refl (nodeAppendIso op cs cs₂))).trans
      ((opGraphAssoc op).symm.trans (opGraphCongr op (nodeConsIso op c cs).symm Iso.refl))

private def combineCotreeIso (op : CotreeOp) (T₁ T₂ : CotreeDecomp) :
    (combineCotree op T₁ T₂).toGraph ≃g opGraph op T₁.toGraph T₂.toGraph :=
  (nodeAppendIso op (opChildren op T₁) (opChildren op T₂)).trans
    (opGraphCongr op (nodeOpChildrenIso op T₁) (nodeOpChildrenIso op T₂))

private lemma exists_isAlternating_cotreeDecomp_aux :
    ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [Nonempty W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsCograph →
      ∃ T : CotreeDecomp, T.IsBranching ∧ T.IsAlternating ∧ Nonempty (T.toGraph ≃g H) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H hcard hH
    classical
    by_cases hsub : Subsingleton W
    · let w₀ : W := Classical.arbitrary W
      exact ⟨.leaf, trivial, trivial,
        ⟨{ toEquiv := { toFun := fun _ ↦ w₀, invFun := fun _ ↦ ()
                        left_inv := fun _ ↦ rfl, right_inv := fun w ↦ Subsingleton.elim w₀ w }
           map_rel_iff' := iff_of_false (fun h ↦ H.loopless.irrefl w₀ h) id }⟩⟩
    · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      have split_step (op : CotreeOp) {A : Set W} (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty)
          (eA : opGraph op (H.induce A) (H.induce Aᶜ) ≃g H) :
          ∃ T : CotreeDecomp, T.IsBranching ∧ T.IsAlternating ∧ Nonempty (T.toGraph ≃g H) := by
        subst hcard
        obtain ⟨b, hb⟩ := hAcne; obtain ⟨a, ha⟩ := hAne
        have hltA := Fintype.card_lt_of_injective_of_notMem (Subtype.val : A → W)
          Subtype.coe_injective (b := b) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hb hx
        have hltAc := Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥Aᶜ → W)
          Subtype.coe_injective (b := a) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hx ha
        have : Nonempty A := ⟨⟨a, ha⟩⟩; have : Nonempty ↥Aᶜ := ⟨⟨b, hb⟩⟩
        obtain ⟨T₁, hB₁, hA₁, ⟨e₁⟩⟩ := ih _ hltA (H.induce A) rfl (hH.induce A)
        obtain ⟨T₂, hB₂, hA₂, ⟨e₂⟩⟩ := ih _ hltAc (H.induce Aᶜ) rfl (hH.induce Aᶜ)
        obtain ⟨hB, hA⟩ := combineCotree_spec (op := op) hB₁ hA₁ hB₂ hA₂
        exact ⟨combineCotree op T₁ T₂, hB, hA,
          ⟨((combineCotreeIso op T₁ T₂).trans (opGraphCongr op e₁ e₂)).trans eA⟩⟩
      rcases hH.not_preconnected_or_not_preconnected_compl with hdisc | hdiscC
      · obtain ⟨A, hAne, hAcne, hno⟩ := exists_clopen_split_of_not_preconnected hdisc
        exact split_step .unionOp hAne hAcne (induceComplSumIso H A hno)
      · obtain ⟨A, hAne, hAcne, hnoC⟩ := exists_clopen_split_of_not_preconnected hdiscC
        exact split_step .joinOp hAne hAcne (induceComplJoinIso H A fun u v hu hv ↦
          by_contra fun hnadj ↦ hnoC hu hv ⟨ne_of_mem_of_not_mem hu hv, hnadj⟩)

/-- Canonical cotree characterization of finite nonempty cographs: a simple graph `G` on a finite
nonempty vertex type `V` is a cograph if and only if it is isomorphic to the graph `T.toGraph`
represented by a branching, alternating cograph decomposition tree `T` (cotree). -/
theorem isCograph_iff_exists_isAlternating_cotreeDecomp {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} :
    G.IsCograph ↔
      ∃ T : CotreeDecomp, T.IsBranching ∧ T.IsAlternating ∧ Nonempty (T.toGraph ≃g G) :=
  ⟨fun hG ↦ by
    let _ : Fintype V := Fintype.ofFinite V
    exact exists_isAlternating_cotreeDecomp_aux (Fintype.card V) G rfl hG,
   fun ⟨T, _, _, ⟨e⟩⟩ ↦ e.isCograph_iff.mp T.toGraph_isCograph⟩

/-- Multi-way decomposition-tree characterization of finite nonempty cographs: a simple graph `G`
on a finite nonempty vertex type `V` is a cograph if and only if it is isomorphic to the graph
`T.toGraph` represented by a branching cograph decomposition tree `T`. -/
theorem isCograph_iff_exists_isBranching_cotreeDecomp {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} :
    G.IsCograph ↔ ∃ T : CotreeDecomp, T.IsBranching ∧ Nonempty (T.toGraph ≃g G) :=
  ⟨fun hG ↦
    let ⟨T, hB, _, he⟩ := isCograph_iff_exists_isAlternating_cotreeDecomp.mp hG
    ⟨T, hB, he⟩,
   fun ⟨T, _, ⟨e⟩⟩ ↦ e.isCograph_iff.mp T.toGraph_isCograph⟩

/-- Binary cotree characterization of finite nonempty cographs via Diner et al. binarization: a
simple graph `G` on a finite nonempty vertex type `V` is a cograph if and only if it is isomorphic
to the graph `T.toGraph` represented by a binary cograph decomposition tree `T`. -/
theorem isCograph_iff_exists_isBinary_cotreeDecomp {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} :
    G.IsCograph ↔ ∃ T : CotreeDecomp, T.IsBinary ∧ Nonempty (T.toGraph ≃g G) :=
  ⟨fun hG ↦
    let ⟨T, hB, ⟨e⟩⟩ := isCograph_iff_exists_isBranching_cotreeDecomp.mp hG
    ⟨T.binarize, hB.isBinary_binarize, ⟨T.binarizeIso.trans e⟩⟩,
   fun ⟨T, hBin, he⟩ ↦
    isCograph_iff_exists_isBranching_cotreeDecomp.mpr ⟨T, hBin.isBranching, he⟩⟩

/-- Every connected finite cograph on at least two vertices decomposes as a complete join
`G₁.join G₂` of two nonempty cographs. -/
theorem IsCograph.exists_isCograph_join_iso_of_connected {V : Type u} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsCograph) (hconn : G.Connected) :
    ∃ (V₁ V₂ : Type u) (_ : Nonempty V₁) (_ : Nonempty V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      G₁.IsCograph ∧ G₂.IsCograph ∧ Nonempty (G₁.join G₂ ≃g G) := by
  have hdiscC : ¬ Gᶜ.Connected :=
    (hG.not_connected_or_not_connected_compl).resolve_left (not_not.mpr hconn)
  have hnprec : ¬ Gᶜ.Preconnected := fun hp ↦ hdiscC ⟨hp⟩
  obtain ⟨A, hAne, hAcne, hno⟩ := exists_clopen_split_of_not_preconnected hnprec
  have hall : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v := fun u v hu hv ↦ by
    by_contra hnadj
    exact hno hu hv (by simp [ne_of_mem_of_not_mem hu hv, hnadj])
  exact ⟨A, ↥Aᶜ, hAne.to_subtype, hAcne.to_subtype, G.induce A, G.induce Aᶜ,
    hG.induce A, hG.induce Aᶜ, ⟨induceComplJoinIso G A hall⟩⟩

/-- Every connected finite cograph on at least two vertices is a join graph. -/
theorem IsCograph.isJoinGraph_of_connected {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsCograph) (hconn : G.Connected) : IsJoinGraph G :=
  isJoinGraph_iff_not_connected_compl.mpr
    ((hG.not_connected_or_not_connected_compl).resolve_left (not_not.mpr hconn))

end CotreeDecomp

/-! ### 3. Canonical Join-Graph Families and Wheel Cograph Threshold -/

section Families

/-- Every complete graph on a nontrivial vertex type (`|V| ≥ 2`) is a join graph. -/
theorem isJoinGraph_completeGraph {V : Type*} [Nontrivial V] :
    IsJoinGraph (completeGraph V) := by
  rw [isJoinGraph_iff_exists_bipartition]
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  refine ⟨{a}, ⟨a, rfl⟩, ⟨b, hab.symm⟩, fun u v hu hv ↦ ?_⟩
  exact (top_adj u v).mpr (fun h ↦ hv (h ▸ hu))

/-- Every complete bipartite graph `completeBipartiteGraph V₁ V₂` with nonempty parts is a join
graph. -/
theorem isJoinGraph_completeBipartiteGraph {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂] :
    IsJoinGraph (completeBipartiteGraph V₁ V₂) := by
  have heq : (⊥ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂) = completeBipartiteGraph V₁ V₂ := by
    ext (u | u) (v | v) <;> simp
  rw [← heq]
  exact isJoinGraph_join ⊥ ⊥

/-- Every complete multipartite graph with at least two nonempty parts is a join graph. -/
theorem isJoinGraph_completeMultipartiteGraph {ι : Type*} {V : ι → Type*}
    [Nontrivial ι] [∀ i, Nonempty (V i)] : IsJoinGraph (completeMultipartiteGraph V) := by
  rw [isJoinGraph_iff_exists_bipartition]
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne ι
  obtain ⟨u₀⟩ := ‹∀ i, Nonempty (V i)› i₀
  obtain ⟨u₁⟩ := ‹∀ i, Nonempty (V i)› i₁
  refine ⟨{x | x.1 = i₀}, ⟨⟨i₀, u₀⟩, rfl⟩, ⟨⟨i₁, u₁⟩, hi.symm⟩, fun u v hu hv ↦ ?_⟩
  change u.1 ≠ v.1
  exact fun h ↦ hv (h.symm.trans hu)

/-- Every complete multipartite graph with at least two nonempty parts is connected. -/
theorem connected_completeMultipartiteGraph {ι : Type*} {V : ι → Type*}
    [Nontrivial ι] [∀ i, Nonempty (V i)] : (completeMultipartiteGraph V).Connected :=
  isJoinGraph_completeMultipartiteGraph.connected

/-- Every complete multipartite graph is a cograph. -/
theorem isCograph_completeMultipartiteGraph {ι : Type*} {V : ι → Type*} :
    (completeMultipartiteGraph V).IsCograph :=
  (completeMultipartiteGraph.isCompleteMultipartite V).isCograph

/-- The wheel graph `W_k = C_k ⊗ K_1` with `k` rim vertices (`Fin k`) and one hub (`Unit`). -/
@[expose] def joinWheelGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Unit) :=
  (cycleGraph k).join (⊤ : SimpleGraph Unit)

/-- Definitional equality for `Papers.arxiv_2609_35245.joinWheelGraph`. -/
theorem joinWheelGraph_def (k : ℕ) :
    joinWheelGraph k = (cycleGraph k).join (⊤ : SimpleGraph Unit) := rfl

@[simp]
theorem joinWheelGraph_adj_inl_inl {k : ℕ} (i j : Fin k) :
    (joinWheelGraph k).Adj (.inl i) (.inl j) ↔ (cycleGraph k).Adj i j := Iff.rfl

@[simp]
theorem joinWheelGraph_adj_inl_inr {k : ℕ} (i : Fin k) (u : Unit) :
    (joinWheelGraph k).Adj (.inl i) (.inr u) := trivial

@[simp]
theorem joinWheelGraph_adj_inr_inl {k : ℕ} (u : Unit) (i : Fin k) :
    (joinWheelGraph k).Adj (.inr u) (.inl i) := trivial

theorem joinWheelGraph_adj_inr_inr {k : ℕ} (u v : Unit) :
    ¬ (joinWheelGraph k).Adj (.inr u) (.inr v) := by
  simp [joinWheelGraph, Subsingleton.elim u v]

/-- For `1 ≤ k`, the wheel graph `joinWheelGraph k` is a join graph. -/
theorem isJoinGraph_joinWheelGraph {k : ℕ} (hk : 1 ≤ k) : IsJoinGraph (joinWheelGraph k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [joinWheelGraph_def]
  exact isJoinGraph_join (cycleGraph k) (⊤ : SimpleGraph Unit)

/-- The wheel graph `joinWheelGraph k` has `k + 1` vertices. -/
theorem natCard_joinWheelGraph (k : ℕ) : Nat.card (Fin k ⊕ Unit) = k + 1 := by
  rw [Nat.card_sum, Nat.card_fin, Nat.card_unique]

/-- For `k ≤ 4`, the wheel graph `joinWheelGraph k` is a cograph. -/
theorem isCograph_joinWheelGraph_of_le_four {k : ℕ} (hk : k ≤ 4) :
    (joinWheelGraph k).IsCograph := by
  rw [joinWheelGraph_def, isCograph_join_iff]
  refine ⟨?_, isCograph_top⟩
  rcases le_or_gt k 3 with hk3 | hk4
  · rw [cycleGraph_eq_top_iff.mpr hk3]; exact isCograph_top
  · obtain rfl : k = 4 := by omega
    exact isCograph_cycleGraph_four

private lemma cycleGraph_not_adj_of_lt {k : ℕ} (hk : 5 ≤ k) {a b : ℕ}
    (ha : a < k) (hb : b < k) (hab1 : a + 1 < b) (hab2 : b + 1 < k + a) :
    ¬ (cycleGraph k).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  have : NeZero k := ⟨by omega⟩
  intro hadj
  have hv1 : ((1 : Fin k) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
  · have hval : b = (a + 1) % k := by simpa [Fin.val_add, hv1] using congrArg Fin.val h
    have hmod : (a + 1) % k = a + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · have hval : a = (b + 1) % k := by simpa [Fin.val_add, hv1] using congrArg Fin.val h
    rcases lt_or_ge (b + 1) k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hmod : (b + 1) % k = b + 1 - k := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval; omega

private lemma isInducedP4_cycleGraph_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    (cycleGraph k).IsInducedP4 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
  have : NeZero k := ⟨by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin k) + 1 = ⟨1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k)])
  have h12 : (⟨1, by omega⟩ : Fin k) + 1 = ⟨2, by omega⟩ :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k)])
  have h23 : (⟨2, by omega⟩ : Fin k) + 1 = ⟨3, by omega⟩ :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < k)])
  refine ⟨?_, ?_, ?_,
    cycleGraph_not_adj_of_lt hk (by omega) (by omega) (by omega) (by omega),
    cycleGraph_not_adj_of_lt hk (by omega) (by omega) (by omega) (by omega),
    cycleGraph_not_adj_of_lt hk (by omega) (by omega) (by omega) (by omega)⟩
  · simpa only [h01] using TauCeti.cycleGraph_adj_add_one (by omega) (⟨0, by omega⟩ : Fin k)
  · simpa only [h12] using TauCeti.cycleGraph_adj_add_one (by omega) (⟨1, by omega⟩ : Fin k)
  · simpa only [h23] using TauCeti.cycleGraph_adj_add_one (by omega) (⟨2, by omega⟩ : Fin k)

/-- For `5 ≤ k`, the wheel graph `joinWheelGraph k` is not a cograph (containing an induced `P₄`
along `{0, 1, 2, 3}` on its rim cycle). -/
theorem not_isCograph_joinWheelGraph {k : ℕ} (hk : 5 ≤ k) : ¬ (joinWheelGraph k).IsCograph := by
  intro h
  have emb := (isInducedP4_cycleGraph_of_five_le hk).pathGraphFourEmbedding
  exact h.false (Embedding.joinInl.comp emb)

/-- Concrete separation and binarization witnesses for join graphs: `W₄` is a cograph join graph,
`W₅` is a join graph that is not a cograph, `K₂` has `Nat.card = 2`, and the three-leaf join
tree binarizes into a branching binary cotree decomposition representing `K₃`. -/
theorem joinGraph_canonical_witnesses :
    IsJoinGraph (joinWheelGraph 4) ∧ (joinWheelGraph 4).IsCograph ∧
    IsJoinGraph (joinWheelGraph 5) ∧ ¬ (joinWheelGraph 5).IsCograph ∧
    IsJoinGraph (completeGraph (Fin 2)) ∧
    ¬ (3 ≤ Nat.card (Fin 2)) ∧
    let t3 := CotreeDecomp.node .joinOp [.leaf, .leaf, .leaf]
    t3.IsBranching ∧ t3.IsAlternating ∧ t3.binarize.IsBinary ∧ t3.binarize.IsBranching ∧
      Nonempty (t3.binarize.toGraph ≃g t3.toGraph) := by
  let t3 := CotreeDecomp.node .joinOp [.leaf, .leaf, .leaf]
  have ht3 : t3.IsBranching := by simp [t3]
  exact ⟨isJoinGraph_joinWheelGraph (by omega), isCograph_joinWheelGraph_of_le_four le_rfl,
    isJoinGraph_joinWheelGraph (by omega), not_isCograph_joinWheelGraph le_rfl,
    isJoinGraph_completeGraph, by simp,
    ht3, by simp, ht3.isBinary_binarize, ht3.binarize, ⟨t3.binarizeIso⟩⟩

end Families

end Papers.arxiv_2609_35245
