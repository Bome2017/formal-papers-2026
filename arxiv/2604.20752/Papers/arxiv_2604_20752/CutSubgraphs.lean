module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2604_20752.Basic

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Rat.Cast.Order

/-!
# Cut Subgraphs and Rooted-Tree Sector Decomposition

This module formalizes Section 5.1 (`def:cut`, `prop:cutdeg`) and the rooted-tree sector
edge/component decomposition supporting Section 5.2 (`sec:tree`) of Csilla Bujtás, Magda Dettlaff,
Hanna Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring of graphs"* (`arXiv:2604.20752`).

## Main declarations

- `cutEdgeSubgraph`, `IsCutSubgraph`, `IsCutSLeSubgraph`:
  edge-induced cut subgraph $[F]$, cut-$s$ subgraphs, and cut-$(s, \leqslant)$ subgraphs.
- `coloringOfCut`, `coloringOfCut_isMajorityCKColoring`:
  component coloring of $G - F$ associated to a cut-$(s, \leqslant)$ subgraph.
- `le_majorityCChromaticNum_iff_exists_isCutSLeSubgraph`,
  `majorityCChromaticNum_eq_sSup_isCutSLeSubgraph`:
  equivalence $\overline{\chi}_{\geqslant}(G) \ge s \iff G$ admits a cut-$(s, \leqslant)$
  subgraph (`prop:cutdeg`).
- `nonLeafChildrenFinset`, `sectorFinset`, `sectorEmb`, `restrictSectorEdges`,
  `assembleSectorEdges`, `deleteEdges_sector_ncard_components`, `card_childrenFinset_root`:
  rooted-tree child, sector, and cut-edge decomposition infrastructure used in `TreeCutDP` and
  `CutAndTreeAlgorithm`.

## Source correspondence

Corresponds to Section 5.1 (`def:cut`, `prop:cutdeg`, lines 947–999) and the rooted-tree
preliminaries of Section 5.2 (lines 1011–1015) of `arXiv:2604.20752`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-! ### Section 5.1: Cut Subgraphs (`def:cut`, `prop:cutdeg`) -/

section CutSubgraphs

variable {V : Type*}

/-- The subgraph `[F]` of `G` induced by an edge set `F`: its vertex set consists of all
endpoints of edges in `F`, and two such vertices are adjacent iff the pair belongs to `F` and is
an edge of `G`. -/
def cutEdgeSubgraph (G : SimpleGraph V) (F : Set (Sym2 V)) :
    SimpleGraph {v : V | ∃ e ∈ F, v ∈ e} where
  Adj u v := s(u.1, v.1) ∈ F ∧ G.Adj u.1 v.1
  symm := ⟨fun _ _ h ↦ ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ G.ne_of_adj h.2 rfl⟩

/-- Definitional expansion of `cutEdgeSubgraph`. -/
theorem cutEdgeSubgraph_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    cutEdgeSubgraph G F =
      { Adj := fun u v ↦ s(u.1, v.1) ∈ F ∧ G.Adj u.1 v.1
        symm := ⟨fun _ _ h ↦ ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.symm⟩⟩
        loopless := ⟨fun u h ↦ G.ne_of_adj h.2 rfl⟩ } :=
  rfl

/-- Adjacency characterization of `cutEdgeSubgraph`. -/
@[simp, grind =]
theorem cutEdgeSubgraph_adj {G : SimpleGraph V} {F : Set (Sym2 V)}
    {u v : {v : V | ∃ e ∈ F, v ∈ e}} :
    (cutEdgeSubgraph G F).Adj u v ↔ s(u.1, v.1) ∈ F ∧ G.Adj u.1 v.1 :=
  Iff.rfl

/-- Decidable adjacency on `cutEdgeSubgraph` when edge membership in `F` and adjacency in `G` are
decidable. -/
instance instDecidableRelCutEdgeSubgraphAdj (G : SimpleGraph V) (F : Set (Sym2 V))
    [DecidableRel G.Adj] [DecidablePred (· ∈ F)] :
    DecidableRel (cutEdgeSubgraph G F).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- A subset `F` of edges of `G` induces a *cut-$s$ subgraph* if `1 ≤ s` and deleting `F` from `G`
leaves at least `s` connected components. -/
def IsCutSubgraph (G : SimpleGraph V) (s : ℕ) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ 1 ≤ s ∧ s ≤ Nat.card (G.deleteEdges F).ConnectedComponent

/-- Definitional expansion of `IsCutSubgraph`. -/
theorem isCutSubgraph_def (G : SimpleGraph V) (s : ℕ) (F : Set (Sym2 V)) :
    IsCutSubgraph G s F =
      (F ⊆ G.edgeSet ∧ 1 ≤ s ∧ s ≤ Nat.card (G.deleteEdges F).ConnectedComponent) :=
  rfl

/-- Logical characterization of `IsCutSubgraph`. -/
@[simp, grind =]
theorem isCutSubgraph_iff {G : SimpleGraph V} {s : ℕ} {F : Set (Sym2 V)} :
    IsCutSubgraph G s F ↔
      F ⊆ G.edgeSet ∧ 1 ≤ s ∧ s ≤ Nat.card (G.deleteEdges F).ConnectedComponent :=
  Iff.rfl

/-- A subset `F` of edges of `G` induces a *cut-$(s, \leqslant)$ subgraph* if it is a cut-$s$
subgraph and every vertex incident to `F` has degree in `[F]` at most half its degree in `G`. -/
def IsCutSLeSubgraph [Fintype V] (G : SimpleGraph V) (s : ℕ) (F : Set (Sym2 V)) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (fun v : V ↦ ∃ e ∈ F, v ∈ e)
  let _ := Classical.decRel (cutEdgeSubgraph G F).Adj
  let _ := Classical.decRel G.Adj
  IsCutSubgraph G s F ∧
    ∀ x : {v : V | ∃ e ∈ F, v ∈ e}, 2 * (cutEdgeSubgraph G F).degree x ≤ G.degree x.1

/-- Definitional expansion of `IsCutSLeSubgraph`. -/
theorem isCutSLeSubgraph_def [Fintype V] (G : SimpleGraph V) (s : ℕ) (F : Set (Sym2 V)) :
    IsCutSLeSubgraph G s F =
      (let _ := Classical.decEq V
      let _ := Classical.decPred (fun v : V ↦ ∃ e ∈ F, v ∈ e)
      let _ := Classical.decRel (cutEdgeSubgraph G F).Adj
      let _ := Classical.decRel G.Adj
      IsCutSubgraph G s F ∧
        ∀ x : {v : V | ∃ e ∈ F, v ∈ e}, 2 * (cutEdgeSubgraph G F).degree x ≤ G.degree x.1) :=
  rfl

/-- Logical characterization of `IsCutSLeSubgraph` in terms of `Set.ncard`. -/
theorem isCutSLeSubgraph_iff [Fintype V] {G : SimpleGraph V} {s : ℕ} {F : Set (Sym2 V)} :
    IsCutSLeSubgraph G s F ↔
      IsCutSubgraph G s F ∧
        ∀ x : {v : V | ∃ e ∈ F, v ∈ e},
          2 * ((cutEdgeSubgraph G F).neighborSet x).ncard ≤ (G.neighborSet x.1).ncard := by
  simp only [isCutSLeSubgraph_def]
  simp_rw [← SimpleGraph.ncard_neighborSet]

/-- Characterization of `IsCutSLeSubgraph` using caller-supplied `Fintype` and `DecidableRel`
instances on `G` and `cutEdgeSubgraph G F`. -/
theorem isCutSLeSubgraph_iff_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} {F : Set (Sym2 V)} [(cutEdgeSubgraph G F).LocallyFinite] :
    IsCutSLeSubgraph G s F ↔
      IsCutSubgraph G s F ∧
        ∀ x : {v : V | ∃ e ∈ F, v ∈ e}, 2 * (cutEdgeSubgraph G F).degree x ≤ G.degree x.1 := by
  rw [isCutSLeSubgraph_iff]
  simp only [SimpleGraph.ncard_neighborSet]

/-- Rational half-degree characterization of `IsCutSLeSubgraph`. -/
theorem isCutSLeSubgraph_iff_div_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} {F : Set (Sym2 V)} [(cutEdgeSubgraph G F).LocallyFinite] :
    IsCutSLeSubgraph G s F ↔
      IsCutSubgraph G s F ∧
        ∀ x : {v : V | ∃ e ∈ F, v ∈ e},
          ((cutEdgeSubgraph G F).degree x : ℚ) ≤ (G.degree x.1 : ℚ) / 2 := by
  rw [isCutSLeSubgraph_iff_degree]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  constructor
  · intro h
    have hq : (2 : ℚ) * ((cutEdgeSubgraph G F).degree x : ℚ) ≤ (G.degree x.1 : ℚ) := by
      exact_mod_cast h
    linarith
  · intro h
    have hq : ((2 * (cutEdgeSubgraph G F).degree x : ℕ) : ℚ) ≤ (G.degree x.1 : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq

/-- The `Set.ncard` neighbor count of an incident vertex `x` in `cutEdgeSubgraph G F` equals
its `Set.ncard` neighbor count in `G.deleteEdges Fᶜ`. -/
theorem ncard_cutEdgeSubgraph_eq_deleteEdges_compl (G : SimpleGraph V) (F : Set (Sym2 V))
    (x : {v : V | ∃ e ∈ F, v ∈ e}) :
    ((cutEdgeSubgraph G F).neighborSet x).ncard = ((G.deleteEdges Fᶜ).neighborSet x.1).ncard := by
  have himg : Subtype.val '' (cutEdgeSubgraph G F).neighborSet x =
      (G.deleteEdges Fᶜ).neighborSet x.1 := by
    ext u
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, cutEdgeSubgraph_adj, Subtype.exists,
      exists_and_right, exists_eq_right, SimpleGraph.deleteEdges_adj, Set.mem_compl_iff, not_not]
    constructor
    · rintro ⟨⟨_, hF⟩, hadj⟩
      exact ⟨hadj, hF⟩
    · rintro ⟨hadj, hF⟩
      exact ⟨⟨⟨s(x.1, u), hF, Sym2.mem_mk_right x.1 u⟩, hF⟩, hadj⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- The degree of an incident vertex `x` in `cutEdgeSubgraph G F` equals its degree in
`G.deleteEdges Fᶜ`. -/
theorem degree_cutEdgeSubgraph_eq_deleteEdges_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Set (Sym2 V)) [DecidablePred (· ∈ F)]
    [(cutEdgeSubgraph G F).LocallyFinite] (x : {v : V | ∃ e ∈ F, v ∈ e}) :
    (cutEdgeSubgraph G F).degree x = (G.deleteEdges Fᶜ).degree x.1 := by
  classical
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet,
    ncard_cutEdgeSubgraph_eq_deleteEdges_compl]

/-- Canonical vertex coloring induced by the connected components of `G.deleteEdges F`, taking
values in `Fin (Nat.card (G.deleteEdges F).ConnectedComponent)`. -/
noncomputable def coloringOfCut [Fintype V] (G : SimpleGraph V) (F : Set (Sym2 V)) :
    V → Fin (Nat.card (G.deleteEdges F).ConnectedComponent) :=
  fun v ↦
    let _ : Fintype (G.deleteEdges F).ConnectedComponent := Fintype.ofFinite _
    let e := Fintype.equivFin (G.deleteEdges F).ConnectedComponent
    (e ((G.deleteEdges F).connectedComponentMk v)).cast (Nat.card_eq_fintype_card.symm)

/-- Two vertices receive the same `coloringOfCut` color iff they lie in the same connected
component of `G.deleteEdges F`. -/
theorem coloringOfCut_eq_iff [Fintype V] (G : SimpleGraph V) (F : Set (Sym2 V)) (u v : V) :
    coloringOfCut G F u = coloringOfCut G F v ↔
      (G.deleteEdges F).connectedComponentMk u = (G.deleteEdges F).connectedComponentMk v := by
  classical
  dsimp [coloringOfCut]
  let _ : Fintype (G.deleteEdges F).ConnectedComponent := Fintype.ofFinite _
  let e := Fintype.equivFin (G.deleteEdges F).ConnectedComponent
  constructor
  · intro h
    have hval : (e ((G.deleteEdges F).connectedComponentMk u)).val =
        (e ((G.deleteEdges F).connectedComponentMk v)).val :=
      congrArg (Fin.val (n := Nat.card (G.deleteEdges F).ConnectedComponent)) h
    exact e.injective (Fin.ext hval)
  · intro h
    exact congrArg (fun k ↦ Fin.cast Nat.card_eq_fintype_card.symm (e k)) h

/-- `coloringOfCut G F` is surjective onto `Fin (Nat.card (G.deleteEdges F).ConnectedComponent)`. -/
theorem coloringOfCut_surjective [Fintype V] (G : SimpleGraph V) (F : Set (Sym2 V)) :
    Function.Surjective (coloringOfCut G F) := by
  classical
  intro c
  let _ : Fintype (G.deleteEdges F).ConnectedComponent := Fintype.ofFinite _
  let e := Fintype.equivFin (G.deleteEdges F).ConnectedComponent
  let c' : Fin (Fintype.card (G.deleteEdges F).ConnectedComponent) :=
    c.cast Nat.card_eq_fintype_card
  obtain ⟨v, hv⟩ := (e.symm c').exists_rep
  refine ⟨v, ?_⟩
  apply Fin.ext
  dsimp [coloringOfCut]
  have hv' : (G.deleteEdges F).connectedComponentMk v = e.symm c' := hv
  rw [hv', Equiv.apply_symm_apply]
  rfl

/-- If `F` induces a cut-$(s, \leqslant)$ subgraph of `G`, then `coloringOfCut G F` is a
surjective majority $C$-coloring using `Nat.card (G.deleteEdges F).ConnectedComponent` colors. -/
theorem coloringOfCut_isMajorityCKColoring [Fintype V] {G : SimpleGraph V} {s : ℕ}
    {F : Set (Sym2 V)} (hF : IsCutSLeSubgraph G s F) :
    IsMajorityCKColoring G (Nat.card (G.deleteEdges F).ConnectedComponent)
      (coloringOfCut G F) := by
  classical
  refine ⟨coloringOfCut_surjective G F, ?_⟩
  rw [isMajorityCColoring_iff_compl_le]
  have hdeg_bound := (isCutSLeSubgraph_iff.mp hF).2
  intro v
  have hsum : #{u ∈ G.neighborFinset v | coloringOfCut G F u = coloringOfCut G F v} +
      #{u ∈ G.neighborFinset v | coloringOfCut G F u ≠ coloringOfCut G F v} = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_filter_add_card_filter_not (fun u ↦ coloringOfCut G F u = coloringOfCut G F v)
  suffices 2 * #{u ∈ G.neighborFinset v | coloringOfCut G F u ≠ coloringOfCut G F v} ≤ G.degree v by
    omega
  by_cases hv_empty : {u ∈ G.neighborFinset v | coloringOfCut G F u ≠ coloringOfCut G F v} = ∅
  · simp [hv_empty]
  · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hv_empty
    obtain ⟨hu₀_adj, hu₀_ne⟩ := Finset.mem_filter.mp hu₀
    have hu₀_del : ¬ (G.deleteEdges F).Adj v u₀ := by
      intro hadj
      apply hu₀_ne
      rw [coloringOfCut_eq_iff]
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
    have hs_mem : s(v, u₀) ∈ F := by
      rw [SimpleGraph.deleteEdges_adj] at hu₀_del
      by_contra hnot
      exact hu₀_del ⟨(G.mem_neighborFinset _ _).mp hu₀_adj, hnot⟩
    have hv_mem : ∃ e ∈ F, v ∈ e := ⟨s(v, u₀), hs_mem, Sym2.mem_mk_left v u₀⟩
    have hv_bound := hdeg_bound ⟨v, hv_mem⟩
    let _ : Fintype {v : V | ∃ e ∈ F, v ∈ e} := Fintype.ofFinite _
    let _ : (cutEdgeSubgraph G F).LocallyFinite := fun _ ↦ inferInstance
    rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet,
      degree_cutEdgeSubgraph_eq_deleteEdges_compl] at hv_bound
    dsimp only at hv_bound
    have hsub : {u ∈ G.neighborFinset v | coloringOfCut G F u ≠ coloringOfCut G F v} ⊆
        (G.deleteEdges Fᶜ).neighborFinset v := by
      intro u hu
      obtain ⟨hadj, hne⟩ := Finset.mem_filter.mp hu
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_compl_iff, not_not]
      have hadjG := (G.mem_neighborFinset _ _).mp hadj
      refine ⟨hadjG, ?_⟩
      by_contra hnotF
      apply hne
      rw [coloringOfCut_eq_iff]
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj
        ((G.deleteEdges_adj).mpr ⟨hadjG, hnotF⟩)).symm
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega

/-- Characterization of `s ≤ majorityCChromaticNum G` via cut-$(s, \leqslant)$ subgraphs
(`prop:cutdeg`). -/
theorem le_majorityCChromaticNum_iff_exists_isCutSLeSubgraph [Fintype V] (G : SimpleGraph V)
    {s : ℕ} (hs : 1 ≤ s) :
    s ≤ majorityCChromaticNum G ↔ ∃ F : Set (Sym2 V), IsCutSLeSubgraph G s F := by
  classical
  constructor
  · intro hle
    obtain ⟨φ, hsurj, hmaj⟩ := obs_basic_spectrum hs hle
    let F : Set (Sym2 V) := {e ∈ G.edgeSet | ∃ u v : V, e = s(u, v) ∧ φ u ≠ φ v}
    refine ⟨F, (isCutSLeSubgraph_iff).mpr ⟨⟨fun _ he ↦ he.1, hs, ?_⟩, ?_⟩⟩
    · have hadj_col : ∀ {u v : V}, (G.deleteEdges F).Adj u v → φ u = φ v := by
        intro u v huv
        rw [SimpleGraph.deleteEdges_adj] at huv
        by_contra hne
        exact huv.2 ⟨huv.1, u, v, rfl, hne⟩
      have hwalk_col : ∀ {u v : V}, (G.deleteEdges F).Walk u v → φ u = φ v := by
        intro u v w
        induction w with
        | nil => rfl
        | cons hadj _ ih => exact (hadj_col hadj).trans ih
      let g : (G.deleteEdges F).ConnectedComponent → Fin s :=
        ConnectedComponent.lift φ fun u v h _ ↦ hwalk_col h
      have hg_surj : Function.Surjective g := fun c ↦ by
        obtain ⟨v, hv⟩ := hsurj c
        exact ⟨(G.deleteEdges F).connectedComponentMk v, hv⟩
      let _ : Fintype (G.deleteEdges F).ConnectedComponent := Fintype.ofFinite _
      have hcard : Fintype.card (Fin s) ≤ Fintype.card (G.deleteEdges F).ConnectedComponent :=
        Fintype.card_le_of_surjective g hg_surj
      simpa [Nat.card_eq_fintype_card] using hcard
    · intro x
      let _ : Fintype {v : V | ∃ e ∈ F, v ∈ e} := Fintype.ofFinite _
      let _ : (cutEdgeSubgraph G F).LocallyFinite := fun _ ↦ inferInstance
      rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet,
        degree_cutEdgeSubgraph_eq_deleteEdges_compl]
      have hsub : (G.deleteEdges Fᶜ).neighborFinset x.1 ⊆
          {u ∈ G.neighborFinset x.1 | φ u ≠ φ x.1} := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_compl_iff,
          not_not] at hu
        obtain ⟨hadj, _, a, b, hab, hne⟩ := hu
        refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, ?_⟩
        rcases Sym2.eq_iff.mp hab with ⟨hx, hu'⟩ | ⟨hx, hu'⟩
        · rwa [hx, hu', ne_comm]
        · rwa [hx, hu']
      have hcompl := isMajorityCColoring_iff_compl_le.mp hmaj x.1
      have hsum : #{u ∈ G.neighborFinset x.1 | φ u = φ x.1} +
          #{u ∈ G.neighborFinset x.1 | φ u ≠ φ x.1} = G.degree x.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_filter_add_card_filter_not (fun u ↦ φ u = φ x.1)
      have hdeg := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      omega
  · rintro ⟨F, hF⟩
    have hs_comp : s ≤ Nat.card (G.deleteEdges F).ConnectedComponent :=
      ((isCutSLeSubgraph_iff.mp hF).1).2.2
    exact hs_comp.trans (coloringOfCut_isMajorityCKColoring hF).le_majorityCChromaticNum

/-- Supremum characterization of `majorityCChromaticNum` via cut-$(s, \leqslant)$ subgraphs. -/
theorem majorityCChromaticNum_eq_sSup_isCutSLeSubgraph [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    majorityCChromaticNum G = sSup {s : ℕ | ∃ F : Set (Sym2 V), IsCutSLeSubgraph G s F} := by
  have hne : {s : ℕ | ∃ F : Set (Sym2 V), IsCutSLeSubgraph G s F}.Nonempty := by
    refine ⟨1, (le_majorityCChromaticNum_iff_exists_isCutSLeSubgraph G le_rfl).mp
      (one_le_majorityCChromaticNum G)⟩
  have hbdd : BddAbove {s : ℕ | ∃ F : Set (Sym2 V), IsCutSLeSubgraph G s F} := by
    refine ⟨majorityCChromaticNum G, ?_⟩
    rintro s ⟨F, hF⟩
    have hs1 : 1 ≤ s := ((isCutSLeSubgraph_iff.mp hF).1).2.1
    exact (le_majorityCChromaticNum_iff_exists_isCutSLeSubgraph G hs1).mpr ⟨F, hF⟩
  apply le_antisymm
  · refine le_csSup hbdd ?_
    exact (le_majorityCChromaticNum_iff_exists_isCutSLeSubgraph G
      (one_le_majorityCChromaticNum G)).mp le_rfl
  · exact csSup_le hne fun s ⟨F, hF⟩ ↦
      (le_majorityCChromaticNum_iff_exists_isCutSLeSubgraph G
        ((isCutSLeSubgraph_iff.mp hF).1).2.1).mpr ⟨F, hF⟩

end CutSubgraphs

/-! ### Rooted-Tree Sector and Edge-Cut Decomposition Helpers -/

section RootedTreeSectors

variable {V : Type*}

/-- Every child of a non-root vertex `x` is distinct from `treeParent r x`. -/
theorem isChild_ne_treeParent {T : SimpleGraph V} {hT : T.IsTree} {r x y : V}
    (hx : x ≠ r) (hy : hT.IsChild r x y) : y ≠ hT.treeParent r x := by
  intro hEq
  have h1 := hy.vertexLength_eq
  have h2 := hT.vertexLength_treeParent_add_one hx
  rw [hEq] at h1
  omega

/-- At the root `r`, `childrenFinset r r` equals `neighborFinset r`. -/
theorem childrenFinset_root {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r : V) :
    hT.childrenFinset r r = T.neighborFinset r := by
  ext y
  rw [hT.mem_childrenFinset_iff, SimpleGraph.mem_neighborFinset]
  constructor
  · exact fun h ↦ h.adj
  · intro hadj
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with h | h
    · exact h
    · exact (h.ne_root rfl).elim

/-- At a non-root vertex `x ≠ r`, `childrenFinset r x` equals
`(neighborFinset x).erase (treeParent r x)`. -/
theorem childrenFinset_eq_erase [DecidableEq V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hx : x ≠ r) :
    hT.childrenFinset r x = (T.neighborFinset x).erase (hT.treeParent r x) := by
  ext y
  rw [hT.mem_childrenFinset_iff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  constructor
  · intro hy
    exact ⟨isChild_ne_treeParent hx hy, hy.adj⟩
  · rintro ⟨hne, hadj⟩
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with h | h
    · exact h
    · exact (hne ((hT.treeParent_eq_iff hx).mpr h).symm).elim

/-- At the root `r`, `(hT.childrenFinset r r).card = T.degree r`. -/
theorem card_childrenFinset_root {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r : V) :
    (hT.childrenFinset r r).card = T.degree r := by
  rw [childrenFinset_root, SimpleGraph.card_neighborFinset_eq_degree]

/-- At a non-root vertex `x ≠ r`, `(hT.childrenFinset r x).card + 1 = T.degree x`. -/
theorem card_childrenFinset_ne {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hx : x ≠ r) :
    (hT.childrenFinset r x).card + 1 = T.degree x := by
  classical
  rw [childrenFinset_eq_erase hT hx]
  have hmem : hT.treeParent r x ∈ T.neighborFinset x :=
    (T.mem_neighborFinset x _).mpr (hT.adj_treeParent hx).symm
  rw [Finset.card_erase_add_one hmem, SimpleGraph.card_neighborFinset_eq_degree]

/-- The total number of children across all vertices of a finite rooted tree `(T, r)` is
`|V| - 1`. -/
theorem sum_card_childrenFinset [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r : V) :
    ∑ x : V, (hT.childrenFinset r x).card = Fintype.card V - 1 := by
  classical
  have hcard_sigma :
      (∑ x : V, (hT.childrenFinset r x).card) =
        Fintype.card (Σ x : V, ↥(hT.childrenFinset r x)) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact (Fintype.card_coe (hT.childrenFinset r x)).symm
  let e : (Σ x : V, ↥(hT.childrenFinset r x)) ≃ {y : V // y ≠ r} :=
    { toFun := fun ⟨_, ⟨y, hy⟩⟩ ↦ ⟨y, ((hT.mem_childrenFinset_iff).mp hy).ne_root⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨hT.treeParent r y, ⟨y,
        (hT.mem_childrenFinset_iff).mpr (hT.isChild_treeParent hy)⟩⟩
      left_inv := fun ⟨x, ⟨y, hy⟩⟩ ↦ by
        have hchild : hT.IsChild r x y := (hT.mem_childrenFinset_iff).mp hy
        have hx : hT.treeParent r y = x := hT.isAncestor_treeParent_of_isChild hchild
        subst hx
        rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard_sigma, Fintype.card_congr e]
  have hr := Fintype.card_subtype_compl (p := fun y : V ↦ y = r)
  simp only [Fintype.card_subtype_eq] at hr
  omega

/-- The finite set of non-leaf children of `x` in the rooted tree `(T, r)`. -/
noncomputable def nonLeafChildrenFinset (T : SimpleGraph V) [T.LocallyFinite]
    (hT : T.IsTree) (r x : V) : Finset V :=
  (hT.childrenFinset r x).filter (fun y ↦ 1 < T.degree y)

/-- Definitional expansion of `nonLeafChildrenFinset`. -/
theorem nonLeafChildrenFinset_def (T : SimpleGraph V) [T.LocallyFinite]
    (hT : T.IsTree) (r x : V) :
    nonLeafChildrenFinset T hT r x = (hT.childrenFinset r x).filter (fun y ↦ 1 < T.degree y) :=
  rfl

/-- Every non-leaf child of `x` belongs to `hT.childrenFinset r x`. -/
theorem nonLeafChildrenFinset_subset_childrenFinset {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r x : V) :
    nonLeafChildrenFinset T hT r x ⊆ hT.childrenFinset r x :=
  Finset.filter_subset _ _

/-- Membership characterization of `nonLeafChildrenFinset`. -/
@[simp, grind =]
theorem mem_nonLeafChildrenFinset_iff {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {r x y : V} :
    y ∈ nonLeafChildrenFinset T hT r x ↔ hT.IsChild r x y ∧ 1 < T.degree y := by
  simp [nonLeafChildrenFinset_def, hT.mem_childrenFinset_iff]

/-- Every non-leaf child `y` of `x` has at least one child in `(T, r)`. -/
theorem nonLeafChild_nonempty_children {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {r x y : V}
    (hy : y ∈ nonLeafChildrenFinset T hT r x) : (hT.childrenFinset r y).Nonempty := by
  obtain ⟨hc, hdeg⟩ := mem_nonLeafChildrenFinset_iff.mp hy
  have hcard := card_childrenFinset_ne hT hc.ne_root
  exact Finset.card_pos.mp (by omega)

/-- Any child of `x` outside `nonLeafChildrenFinset` is a leaf of `T` (degree 1). -/
theorem leafChild_degree_eq_one {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {r x y : V} (hy : y ∈ hT.childrenFinset r x)
    (hnl : y ∉ nonLeafChildrenFinset T hT r x) : T.degree y = 1 := by
  have hc : hT.IsChild r x y := (hT.mem_childrenFinset_iff).mp hy
  have hle : T.degree y ≤ 1 := by
    by_contra hgt
    exact hnl (mem_nonLeafChildrenFinset_iff.mpr ⟨hc, by omega⟩)
  have hcard := card_childrenFinset_ne hT hc.ne_root
  omega

/-- Finite set of vertices in the sector `T(x)` of a finite rooted tree `(T, r)`. -/
noncomputable def sectorFinset [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V) :
    Finset V :=
  by classical exact Finset.univ.filter (fun v ↦ v ∈ hT.sector r x)

/-- Membership characterization of `sectorFinset`. -/
@[simp, grind =]
theorem mem_sectorFinset_iff [Fintype V] {T : SimpleGraph V} {hT : T.IsTree} {r x v : V} :
    v ∈ sectorFinset T hT r x ↔ v ∈ hT.sector r x := by
  classical simp [sectorFinset]

/-- Strictly smaller sector size for every child `c` of `x`. -/
theorem card_sectorFinset_lt_of_isChild [Fintype V] {T : SimpleGraph V} {hT : T.IsTree}
    {r x c : V} (hc : hT.IsChild r x c) :
    (sectorFinset T hT r c).card < (sectorFinset T hT r x).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, mem_sectorFinset_iff.mpr (hT.self_mem_sector r x),
      fun hmem ↦ hT.notMem_sector_of_isChild hc (mem_sectorFinset_iff.mp hmem)⟩
  · intro v hv
    rw [mem_sectorFinset_iff] at hv ⊢
    exact hT.isAncestor_trans hc.isAncestor hv

/-- Canonical embedding of the child sector `hT.sector r c` into `hT.sector r x`. -/
def sectorEmb {T : SimpleGraph V} {hT : T.IsTree} {r x c : V} (hc : hT.IsChild r x c) :
    hT.sector r c → hT.sector r x :=
  fun v ↦ ⟨v.1, hT.isAncestor_trans hc.isAncestor v.2⟩

/-- Coercion of `sectorEmb hc v` to `V` equals `v.1`. -/
@[simp, grind =]
theorem coe_sectorEmb {T : SimpleGraph V} {hT : T.IsTree} {r x c : V} (hc : hT.IsChild r x c)
    (v : hT.sector r c) : (sectorEmb hc v : V) = v.1 :=
  rfl

/-- `sectorEmb hc` is injective. -/
theorem sectorEmb_injective {T : SimpleGraph V} {hT : T.IsTree} {r x c : V}
    (hc : hT.IsChild r x c) : Function.Injective (sectorEmb hc) :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val ∘ (fun z : hT.sector r x ↦ z)) h)

/-- The degree of `x` in the induced subtree `T(x)` equals `(hT.childrenFinset r x).card`. -/
theorem degree_induce_sector_self {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r x : V) [(T.induce (hT.sector r x)).LocallyFinite] :
    (T.induce (hT.sector r x)).degree ⟨x, hT.self_mem_sector r x⟩ =
      (hT.childrenFinset r x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    change T.Adj x u.1 at hu
    rw [hT.mem_childrenFinset_iff]
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hu with h | h
    · exact h
    · exfalso
      exact hT.notMem_sector_of_isChild h (by simp)
  · intro u v _ _ huv
    exact Subtype.ext huv
  · intro c hc
    rw [hT.mem_childrenFinset_iff] at hc
    refine ⟨⟨c, hc.isAncestor⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hc.adj

/-- Every non-root vertex `z ≠ x` of the induced subtree `T(x)` has the same degree in `T(x)` as
in `T`. -/
theorem degree_induce_sector_ne {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r x : V) [(T.induce (hT.sector r x)).LocallyFinite]
    {z : hT.sector r x} (hz : z.1 ≠ x) :
    (T.induce (hT.sector r x)).degree z = T.degree z.1 := by
  let Tx := T.induce (hT.sector r x)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu
  · intro u v _ _ huv
    exact Subtype.ext huv
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hw_mem : w ∈ hT.sector r x := by
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with h | h
      · exact hT.isAncestor_trans z.2 h.isAncestor
      · have hz_ne : z.1 ≠ r := h.ne_root
        have hpar : w = hT.treeParent r z.1 := ((hT.treeParent_eq_iff hz_ne).mpr h).symm
        have hanc := (hT.isAncestor_iff_eq_or_isAncestor_treeParent hz_ne).mp z.2
        rcases hanc with heq | hanc'
        · exact (hz heq.symm).elim
        · rwa [hpar]
    exact ⟨⟨w, hw_mem⟩, (Tx.mem_neighborFinset z _).mpr hw, rfl⟩

/-- Any edge crossing out of the child sector `hT.sector r c` must cross `c — x`. -/
theorem adj_sector_boundary {T : SimpleGraph V} {hT : T.IsTree} {r x c a b : V}
    (hc : hT.IsChild r x c) (ha : a ∈ hT.sector r c) (hb : b ∉ hT.sector r c) (hadj : T.Adj a b) :
    a = c ∧ b = x := by
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with h | h
  · exact (hb (hT.isAncestor_trans ha h.isAncestor)).elim
  · have ha_ne : a ≠ r := h.ne_root
    have hpar : b = hT.treeParent r a := ((hT.treeParent_eq_iff ha_ne).mpr h).symm
    have hanc := (hT.isAncestor_iff_eq_or_isAncestor_treeParent ha_ne).mp ha
    rcases hanc with rfl | hanc'
    · exact ⟨rfl, by rw [hpar, hT.isAncestor_treeParent_of_isChild hc]⟩
    · exact (hb (hpar ▸ hanc')).elim

/-- Restriction of a cut-edge set on `T(x)` to a child sector `T(c)`. -/
def restrictSectorEdges {T : SimpleGraph V} {hT : T.IsTree} {r x c : V}
    (hc : hT.IsChild r x c) (F : Set (Sym2 (hT.sector r x))) : Set (Sym2 (hT.sector r c)) :=
  Sym2.map (sectorEmb hc) ⁻¹' F

/-- Membership characterization of `restrictSectorEdges`. -/
@[simp, grind =]
theorem mem_restrictSectorEdges_iff {T : SimpleGraph V} {hT : T.IsTree} {r x c : V}
    (hc : hT.IsChild r x c) (F : Set (Sym2 (hT.sector r x))) (e : Sym2 (hT.sector r c)) :
    e ∈ restrictSectorEdges hc F ↔ Sym2.map (sectorEmb hc) e ∈ F :=
  Iff.rfl

/-- Assembly of a cut-edge set on `T(x)` from a subset `I` of cut children of `x` and child-sector
edge sets `Fc c hc`. -/
def assembleSectorEdges {T : SimpleGraph V} {hT : T.IsTree} {r x : V}
    (I : Finset V) (Fc : ∀ c : V, hT.IsChild r x c → Set (Sym2 (hT.sector r c))) :
    Set (Sym2 (hT.sector r x)) :=
  {e : Sym2 (hT.sector r x) |
    ∃ (c : V) (hc : hT.IsChild r x c), c ∈ I ∧
      e = s(⟨x, hT.self_mem_sector r x⟩, ⟨c, hc.isAncestor⟩)} ∪
  {e : Sym2 (hT.sector r x) |
    ∃ (c : V) (hc : hT.IsChild r x c), e ∈ Sym2.map (sectorEmb hc) '' Fc c hc}

/-- Definitional expansion of `assembleSectorEdges`. -/
theorem assembleSectorEdges_def {T : SimpleGraph V} {hT : T.IsTree} {r x : V}
    (I : Finset V) (Fc : ∀ c : V, hT.IsChild r x c → Set (Sym2 (hT.sector r c))) :
    assembleSectorEdges I Fc =
      {e : Sym2 (hT.sector r x) |
        ∃ (c : V) (hc : hT.IsChild r x c), c ∈ I ∧
          e = s(⟨x, hT.self_mem_sector r x⟩, ⟨c, hc.isAncestor⟩)} ∪
      {e : Sym2 (hT.sector r x) |
        ∃ (c : V) (hc : hT.IsChild r x c), e ∈ Sym2.map (sectorEmb hc) '' Fc c hc} :=
  rfl

/-- Membership characterization of `assembleSectorEdges` for top edges incident to `x`. -/
theorem mem_assembleSectorEdges_top {T : SimpleGraph V} {hT : T.IsTree} {r x c : V}
    {I : Finset V} (Fc : ∀ c' : V, hT.IsChild r x c' → Set (Sym2 (hT.sector r c')))
    (hc : hT.IsChild r x c) :
    s(⟨x, hT.self_mem_sector r x⟩, ⟨c, hc.isAncestor⟩) ∈ assembleSectorEdges I Fc ↔ c ∈ I := by
  constructor
  · rintro (⟨c', hc', hc'I, heq⟩ | ⟨c', hc', u, -, hu⟩)
    · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · have h2' : c = c' := congrArg Subtype.val h2
        rwa [h2']
      · exfalso
        have h1' : x = c' := congrArg Subtype.val h1
        exact hT.notMem_sector_of_isChild hc' (h1' ▸ hT.self_mem_sector r x)
    · exfalso
      rcases u with ⟨a, b⟩
      change s(sectorEmb hc' a, sectorEmb hc' b) =
        s(⟨x, hT.self_mem_sector r x⟩, ⟨c, hc.isAncestor⟩) at hu
      rcases Sym2.eq_iff.mp hu with ⟨h1, _⟩ | ⟨_, h2⟩
      · have h1' : a.1 = x := congrArg Subtype.val h1
        exact hT.notMem_sector_of_isChild hc' (h1' ▸ a.2)
      · have h2' : b.1 = x := congrArg Subtype.val h2
        exact hT.notMem_sector_of_isChild hc' (h2' ▸ b.2)
  · intro hcI
    exact Or.inl ⟨c, hc, hcI, rfl⟩

/-- Restricting an assembled sector edge set back to child `c` recovers `Fc c hc`. -/
theorem restrictSectorEdges_assembleSectorEdges {T : SimpleGraph V} {hT : T.IsTree}
    {r x c : V} {I : Finset V}
    (Fc : ∀ c' : V, hT.IsChild r x c' → Set (Sym2 (hT.sector r c')))
    (hc : hT.IsChild r x c) :
    restrictSectorEdges hc (assembleSectorEdges I Fc) = Fc c hc := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [restrictSectorEdges, Set.mem_preimage, Sym2.map_mk]
  constructor
  · rintro (⟨c', hc', _, heq⟩ | ⟨c', hc', e', he', heq⟩)
    · exfalso
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · have h1' : u.1 = x := congrArg Subtype.val h1
        exact hT.notMem_sector_of_isChild hc (h1' ▸ u.2)
      · have h2' : v.1 = x := congrArg Subtype.val h2
        exact hT.notMem_sector_of_isChild hc (h2' ▸ v.2)
    · have hc_eq : c' = c := by
        rcases e' with ⟨a, b⟩
        change s(sectorEmb hc' a, sectorEmb hc' b) = s(sectorEmb hc u, sectorEmb hc v) at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have h1' : a.1 = u.1 := congrArg Subtype.val h1
          by_contra hne
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc' hc hne)
            a.2 (h1' ▸ u.2)
        · have h1' : a.1 = v.1 := congrArg Subtype.val h1
          by_contra hne
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc' hc hne)
            a.2 (h1' ▸ v.2)
      subst hc_eq
      have hsub : hc' = hc := Subsingleton.elim _ _
      have hinj : Function.Injective (Sym2.map (sectorEmb hc)) :=
        Sym2.map.injective (sectorEmb_injective hc)
      have heq' : Sym2.map (sectorEmb hc) e' = Sym2.map (sectorEmb hc) s(u, v) := by
        simpa [hsub] using heq
      have he_eq : e' = s(u, v) := hinj heq'
      have h_fc : Fc c' hc' = Fc c' hc := by
        congr 1
      rw [he_eq] at he'
      rwa [← h_fc]
  · intro he
    exact Or.inr ⟨c, hc, s(u, v), he, rfl⟩

/-- Assembled sector edges lie in `(T.induce (hT.sector r x)).edgeSet` whenever each child edge set
lies in `(T.induce (hT.sector r c)).edgeSet`. -/
theorem assembleSectorEdges_subset {T : SimpleGraph V} {hT : T.IsTree}
    {r x : V} {I : Finset V} (Fc : ∀ c : V, hT.IsChild r x c → Set (Sym2 (hT.sector r c)))
    (hFc : ∀ c (hc : hT.IsChild r x c), Fc c hc ⊆ (T.induce (hT.sector r c)).edgeSet) :
    assembleSectorEdges I Fc ⊆ (T.induce (hT.sector r x)).edgeSet := by
  rintro e (⟨c, hc, _, rfl⟩ | ⟨c, hc, e', he', rfl⟩)
  · exact hc.adj
  · rcases e' with ⟨u, v⟩
    exact hFc c hc he'

private lemma gx_walk_within_sector {T : SimpleGraph V} {hT : T.IsTree} {r x c : V}
    (hc : hT.IsChild r x c) (F : Set (Sym2 (hT.sector r x)))
    {u v : hT.sector r x} (w : ((T.induce (hT.sector r x)).deleteEdges F).Walk u v)
    (hall : ∀ z ∈ w.support, z.1 ∈ hT.sector r c) :
    ((T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)).Reachable
      ⟨u.1, hall u w.start_mem_support⟩ ⟨v.1, hall v w.end_mem_support⟩ := by
  induction w with
  | nil => exact .refl _
  | @cons a b d hadj tail ih =>
    have hb : b.1 ∈ hT.sector r c := hall b (List.mem_cons_of_mem a tail.start_mem_support)
    have htail : ∀ z ∈ tail.support, z.1 ∈ hT.sector r c :=
      fun z hz ↦ hall z (List.mem_cons_of_mem a hz)
    have hadj_c : ((T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)).Adj
        ⟨a.1, hall a (List.mem_cons_self ..)⟩ ⟨b.1, hb⟩ := by
      rw [SimpleGraph.deleteEdges_adj] at hadj ⊢
      exact ⟨hadj.1, fun hmem ↦ hadj.2 hmem⟩
    exact hadj_c.reachable.trans (ih htail)

private lemma gx_walk_from_sector {T : SimpleGraph V} {hT : T.IsTree} {r x c : V}
    (hc : hT.IsChild r x c) (F : Set (Sym2 (hT.sector r x)))
    {u v : hT.sector r x} (w : ((T.induce (hT.sector r x)).deleteEdges F).Walk u v)
    (hu : u.1 ∈ hT.sector r c) :
    (∀ z ∈ w.support, z.1 ∈ hT.sector r c) ∨
      (((T.induce (hT.sector r x)).deleteEdges F).Reachable u ⟨x, hT.self_mem_sector r x⟩ ∧
       ((T.induce (hT.sector r x)).deleteEdges F).Adj
         ⟨c, hc.isAncestor⟩ ⟨x, hT.self_mem_sector r x⟩ ∧
       ((T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)).Reachable
         ⟨u.1, hu⟩ ⟨c, hT.self_mem_sector r c⟩) := by
  induction w with
  | nil =>
    refine Or.inl fun z hz ↦ ?_
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hu
  | @cons a b d hadj tail ih =>
    by_cases hb : b.1 ∈ hT.sector r c
    · have hadj_c : ((T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)).Adj
          ⟨a.1, hu⟩ ⟨b.1, hb⟩ := by
        rw [SimpleGraph.deleteEdges_adj] at hadj ⊢
        exact ⟨hadj.1, fun hmem ↦ hadj.2 hmem⟩
      rcases ih hb with hstay | ⟨hrx, hcx, hrc⟩
      · refine Or.inl fun z hz ↦ ?_
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hu
        · exact hstay z hz'
      · exact Or.inr ⟨hadj.reachable.trans hrx, hcx, hadj_c.reachable.trans hrc⟩
    · rw [SimpleGraph.deleteEdges_adj] at hadj
      obtain ⟨hac_eq, hbx⟩ := adj_sector_boundary hc hu hb hadj.1
      have ha_eq : a = ⟨c, hc.isAncestor⟩ := Subtype.ext hac_eq
      have hb_eq : b = ⟨x, hT.self_mem_sector r x⟩ := Subtype.ext hbx
      have hadj' : ((T.induce (hT.sector r x)).deleteEdges F).Adj
          ⟨c, hc.isAncestor⟩ ⟨x, hT.self_mem_sector r x⟩ := by
        rw [← ha_eq, ← hb_eq, SimpleGraph.deleteEdges_adj]
        exact hadj
      refine Or.inr ⟨?_, hadj', ?_⟩
      · rw [ha_eq]
        exact hadj'.reachable
      · have hac : (⟨a.1, hu⟩ : hT.sector r c) = ⟨c, hT.self_mem_sector r c⟩ :=
          Subtype.ext hac_eq
        rw [hac]

private def sectorHom {T : SimpleGraph V} {hT : T.IsTree} {r x c : V} (hc : hT.IsChild r x c)
    (F : Set (Sym2 (hT.sector r x))) :
    ((T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)) →g
      ((T.induce (hT.sector r x)).deleteEdges F) where
  toFun := sectorEmb hc
  map_rel' {u v} h := by
    rw [SimpleGraph.deleteEdges_adj] at h ⊢
    exact ⟨h.1, h.2⟩

private lemma gx_walk_leaves_sector {T : SimpleGraph V} {hT : T.IsTree} {r x c : V}
    (hc : hT.IsChild r x c) (F : Set (Sym2 (hT.sector r x)))
    {u v : hT.sector r x} (w : ((T.induce (hT.sector r x)).deleteEdges F).Walk u v)
    (hu : u.1 ∈ hT.sector r c) (hle : ¬ ∀ z ∈ w.support, z.1 ∈ hT.sector r c) :
    ((T.induce (hT.sector r x)).deleteEdges F).Reachable u ⟨x, hT.self_mem_sector r x⟩ ∧
      ((T.induce (hT.sector r x)).deleteEdges F).Adj
        ⟨c, hc.isAncestor⟩ ⟨x, hT.self_mem_sector r x⟩ ∧
      ((T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)).Reachable
        ⟨u.1, hu⟩ ⟨c, hT.self_mem_sector r c⟩ := by
  rcases gx_walk_from_sector hc F w hu with hstay | hres
  · exact (hle hstay).elim
  · exact hres

private lemma gx_reachable_sector_iff {T : SimpleGraph V} {hT : T.IsTree} {r x c : V}
    (hc : hT.IsChild r x c) (F : Set (Sym2 (hT.sector r x))) (u v : hT.sector r c) :
    ((T.induce (hT.sector r x)).deleteEdges F).Reachable (sectorEmb hc u) (sectorEmb hc v) ↔
      ((T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)).Reachable u v := by
  constructor
  · rintro ⟨w⟩
    by_cases hstay : ∀ z ∈ w.support, z.1 ∈ hT.sector r c
    · exact gx_walk_within_sector hc F w hstay
    · have hrev : ¬ ∀ z ∈ w.reverse.support, z.1 ∈ hT.sector r c := by
        intro hr
        apply hstay
        intro z hz
        exact hr z (by simpa [SimpleGraph.Walk.support_reverse] using hz)
      obtain ⟨_, _, huc⟩ := gx_walk_leaves_sector hc F w u.2 hstay
      obtain ⟨_, _, hvc⟩ := gx_walk_leaves_sector hc F w.reverse v.2 hrev
      exact huc.trans hvc.symm
  · intro h
    exact h.map (sectorHom hc F)

private lemma gx_reachable_root_iff {T : SimpleGraph V} {hT : T.IsTree} {r x c : V}
    (hc : hT.IsChild r x c) (F : Set (Sym2 (hT.sector r x))) (u : hT.sector r c) :
    ((T.induce (hT.sector r x)).deleteEdges F).Reachable
        (sectorEmb hc u) ⟨x, hT.self_mem_sector r x⟩ ↔
      ((T.induce (hT.sector r x)).deleteEdges F).Adj
        ⟨c, hc.isAncestor⟩ ⟨x, hT.self_mem_sector r x⟩ ∧
      ((T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)).Reachable
        u ⟨c, hT.self_mem_sector r c⟩ := by
  constructor
  · rintro ⟨w⟩
    have hnot : ¬ ∀ z ∈ w.support, z.1 ∈ hT.sector r c := fun h ↦
      hT.notMem_sector_of_isChild hc (h ⟨x, hT.self_mem_sector r x⟩ w.end_mem_support)
    obtain ⟨_, hadj, huc⟩ := gx_walk_leaves_sector hc F w u.2 hnot
    exact ⟨hadj, huc⟩
  · rintro ⟨hadj, huc⟩
    exact (huc.map (sectorHom hc F)).trans hadj.reachable

private lemma gx_reachable_of_ne_child {T : SimpleGraph V} {hT : T.IsTree} {r x c₁ c₂ : V}
    (hc₁ : hT.IsChild r x c₁) (hc₂ : hT.IsChild r x c₂) (hne : c₁ ≠ c₂)
    (F : Set (Sym2 (hT.sector r x))) (u₁ : hT.sector r c₁) (u₂ : hT.sector r c₂)
    (hreach : ((T.induce (hT.sector r x)).deleteEdges F).Reachable
      (sectorEmb hc₁ u₁) (sectorEmb hc₂ u₂)) :
    ((T.induce (hT.sector r x)).deleteEdges F).Reachable
      (sectorEmb hc₁ u₁) ⟨x, hT.self_mem_sector r x⟩ := by
  rcases hreach with ⟨w⟩
  have hnot : ¬ ∀ z ∈ w.support, z.1 ∈ hT.sector r c₁ := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne)
      (h (sectorEmb hc₂ u₂) w.end_mem_support) u₂.2
  exact (gx_walk_leaves_sector hc₁ F w u₁.2 hnot).1

/-- Exact decomposition of the number of connected components of
`(T.induce (hT.sector r x)).deleteEdges F` across the children `c` of `x`. -/
theorem deleteEdges_sector_ncard_components [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (r x : V) (F : Set (Sym2 (hT.sector r x))) :
    Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent =
      1 + ∑ c : hT.childrenFinset r x,
        let hc : hT.IsChild r x c.1 := (hT.mem_childrenFinset_iff).mp c.2
        let Gc := (T.induce (hT.sector r c.1)).deleteEdges (restrictSectorEdges hc F)
        let _ := Classical.propDecidable
        if s(⟨x, hT.self_mem_sector r x⟩, ⟨c.1, hc.isAncestor⟩) ∈ F then
          Nat.card Gc.ConnectedComponent
        else
          Nat.card Gc.ConnectedComponent - 1 := by
  classical
  let Tx := T.induce (hT.sector r x)
  let Gx := Tx.deleteEdges F
  let hx : x ∈ hT.sector r x := hT.self_mem_sector r x
  let C₀ : Gx.ConnectedComponent := Gx.connectedComponentMk ⟨x, hx⟩
  let _ : Fintype Gx.ConnectedComponent := Fintype.ofFinite _
  let ChildPiece := Σ c : hT.childrenFinset r x,
    {K : ((T.induce (hT.sector r c.1)).deleteEdges
      (restrictSectorEdges ((hT.mem_childrenFinset_iff).mp c.2) F)).ConnectedComponent //
      s(⟨x, hx⟩, ⟨c.1, ((hT.mem_childrenFinset_iff).mp c.2).isAncestor⟩) ∈ F ∨
        K ≠ ((T.induce (hT.sector r c.1)).deleteEdges
          (restrictSectorEdges ((hT.mem_childrenFinset_iff).mp c.2) F)).connectedComponentMk
            ⟨c.1, hT.self_mem_sector r c.1⟩}
  let _ : Fintype ChildPiece := Fintype.ofFinite _
  let mapComp (c : hT.childrenFinset r x) :
      ((T.induce (hT.sector r c.1)).deleteEdges
        (restrictSectorEdges ((hT.mem_childrenFinset_iff).mp c.2) F)).ConnectedComponent →
      Gx.ConnectedComponent :=
    ConnectedComponent.lift
      (fun u ↦ Gx.connectedComponentMk (sectorEmb ((hT.mem_childrenFinset_iff).mp c.2) u))
      (fun _ _ w _ ↦ ConnectedComponent.eq.mpr
        (⟨w.map (sectorHom ((hT.mem_childrenFinset_iff).mp c.2) F)⟩))
  let toComp : Unit ⊕ ChildPiece → Gx.ConnectedComponent
    | .inl () => C₀
    | .inr ⟨c, ⟨K, _⟩⟩ => mapComp c K
  have htoComp_ne : ∀ (p : ChildPiece), toComp (.inr p) ≠ C₀ := by
    rintro ⟨⟨c, hc⟩, ⟨K, hK⟩⟩ heq
    have hc' : hT.IsChild r x c := (hT.mem_childrenFinset_iff).mp hc
    obtain ⟨u, rfl⟩ := K.exists_rep
    have hreach : Gx.Reachable (sectorEmb hc' u) ⟨x, hx⟩ := by
      change Gx.connectedComponentMk (sectorEmb hc' u) = Gx.connectedComponentMk ⟨x, hx⟩ at heq
      exact ConnectedComponent.eq.mp heq
    rw [gx_reachable_root_iff hc' F u] at hreach
    rcases hK with hF | hne
    · exact (SimpleGraph.deleteEdges_adj.mp hreach.1).2 (by rwa [Sym2.eq_swap])
    · exact hne (ConnectedComponent.eq.mpr hreach.2)
  have hbij : Function.Bijective toComp := by
    constructor
    · rintro (⟨⟩ | ⟨⟨c₁, hc₁⟩, ⟨K₁, hK₁⟩⟩) (⟨⟩ | ⟨⟨c₂, hc₂⟩, ⟨K₂, hK₂⟩⟩) heq
      · rfl
      · exact False.elim (htoComp_ne ⟨⟨c₂, hc₂⟩, ⟨K₂, hK₂⟩⟩ heq.symm)
      · exact False.elim (htoComp_ne ⟨⟨c₁, hc₁⟩, ⟨K₁, hK₁⟩⟩ heq)
      · have hc₁' : hT.IsChild r x c₁ := (hT.mem_childrenFinset_iff).mp hc₁
        have hc₂' : hT.IsChild r x c₂ := (hT.mem_childrenFinset_iff).mp hc₂
        obtain ⟨u₁, rfl⟩ := K₁.exists_rep
        obtain ⟨u₂, rfl⟩ := K₂.exists_rep
        have hreach : Gx.Reachable (sectorEmb hc₁' u₁) (sectorEmb hc₂' u₂) := by
          change Gx.connectedComponentMk (sectorEmb hc₁' u₁) =
            Gx.connectedComponentMk (sectorEmb hc₂' u₂) at heq
          exact ConnectedComponent.eq.mp heq
        by_cases hceq : c₁ = c₂
        · subst hceq
          rw [gx_reachable_sector_iff] at hreach
          congr 2
          exact Subtype.ext (ConnectedComponent.eq.mpr hreach)
        · exfalso
          have hrx := gx_reachable_of_ne_child hc₁' hc₂' hceq F u₁ u₂ hreach
          apply htoComp_ne ⟨⟨c₁, hc₁⟩, ⟨_, hK₁⟩⟩
          change Gx.connectedComponentMk (sectorEmb hc₁' u₁) = Gx.connectedComponentMk ⟨x, hx⟩
          exact ConnectedComponent.eq.mpr hrx
    · rintro K
      by_cases hK : K = C₀
      · exact ⟨.inl (), hK.symm⟩
      · obtain ⟨u, rfl⟩ := K.exists_rep
        have hux : u.1 ≠ x := fun h ↦ hK (congrArg Gx.connectedComponentMk (Subtype.ext h))
        obtain ⟨c, ⟨hc, huc⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := u.1)).mp ⟨u.2, hux⟩
        have hc_mem : c ∈ hT.childrenFinset r x := (hT.mem_childrenFinset_iff).mpr hc
        let Gc := (T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)
        let Kc : Gc.ConnectedComponent := Gc.connectedComponentMk ⟨u.1, huc⟩
        have hKc_prop : s(⟨x, hx⟩, ⟨c, hc.isAncestor⟩) ∈ F ∨
            Kc ≠ Gc.connectedComponentMk ⟨c, hT.self_mem_sector r c⟩ := by
          by_cases hF : s(⟨x, hx⟩, ⟨c, hc.isAncestor⟩) ∈ F
          · exact Or.inl hF
          · right
            intro heq
            apply hK
            apply ConnectedComponent.eq.mpr
            change Gx.Reachable (sectorEmb hc ⟨u.1, huc⟩) ⟨x, hx⟩
            rw [gx_reachable_root_iff hc F ⟨u.1, huc⟩]
            refine ⟨(SimpleGraph.deleteEdges_adj).mpr ⟨hc.adj.symm, ?_⟩,
              ConnectedComponent.eq.mp heq⟩
            rwa [Sym2.eq_swap]
        refine ⟨.inr ⟨⟨c, hc_mem⟩, ⟨Kc, hKc_prop⟩⟩, ?_⟩
        rfl
  let e := Equiv.ofBijective toComp hbij
  let _ : ∀ c : hT.childrenFinset r x, Fintype
      {K : ((T.induce (hT.sector r c.1)).deleteEdges
        (restrictSectorEdges ((hT.mem_childrenFinset_iff).mp c.2) F)).ConnectedComponent //
        s(⟨x, hx⟩, ⟨c.1, ((hT.mem_childrenFinset_iff).mp c.2).isAncestor⟩) ∈ F ∨
          K ≠ ((T.induce (hT.sector r c.1)).deleteEdges
            (restrictSectorEdges ((hT.mem_childrenFinset_iff).mp c.2) F)).connectedComponentMk
              ⟨c.1, hT.self_mem_sector r c.1⟩} := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit]
  have hsigma : Fintype.card ChildPiece = ∑ c : hT.childrenFinset r x,
      Fintype.card {K : ((T.induce (hT.sector r c.1)).deleteEdges
        (restrictSectorEdges ((hT.mem_childrenFinset_iff).mp c.2) F)).ConnectedComponent //
        s(⟨x, hx⟩, ⟨c.1, ((hT.mem_childrenFinset_iff).mp c.2).isAncestor⟩) ∈ F ∨
          K ≠ ((T.induce (hT.sector r c.1)).deleteEdges
            (restrictSectorEdges ((hT.mem_childrenFinset_iff).mp c.2) F)).connectedComponentMk
              ⟨c.1, hT.self_mem_sector r c.1⟩} := by
    let _ : Fintype ChildPiece := inferInstance
    convert Fintype.card_sigma (α := fun c : hT.childrenFinset r x ↦
      {K : ((T.induce (hT.sector r c.1)).deleteEdges
        (restrictSectorEdges ((hT.mem_childrenFinset_iff).mp c.2) F)).ConnectedComponent //
        s(⟨x, hx⟩, ⟨c.1, ((hT.mem_childrenFinset_iff).mp c.2).isAncestor⟩) ∈ F ∨
          K ≠ ((T.induce (hT.sector r c.1)).deleteEdges
            (restrictSectorEdges ((hT.mem_childrenFinset_iff).mp c.2) F)).connectedComponentMk
              ⟨c.1, hT.self_mem_sector r c.1⟩})
  rw [hsigma]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only
  have hc' : hT.IsChild r x c.1 := (hT.mem_childrenFinset_iff).mp c.2
  let Gc := (T.induce (hT.sector r c.1)).deleteEdges (restrictSectorEdges hc' F)
  let _ : Fintype Gc.ConnectedComponent := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  split_ifs with hF
  · have hsub_equiv : {K : Gc.ConnectedComponent //
        s(⟨x, hx⟩, ⟨c.1, hc'.isAncestor⟩) ∈ F ∨
          K ≠ Gc.connectedComponentMk ⟨c.1, hT.self_mem_sector r c.1⟩} ≃
        Gc.ConnectedComponent :=
      { toFun := Subtype.val
        invFun := fun K ↦ ⟨K, Or.inl hF⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.card_congr hsub_equiv
  · let K₀ := Gc.connectedComponentMk ⟨c.1, hT.self_mem_sector r c.1⟩
    have hsub_equiv : {K : Gc.ConnectedComponent //
        s(⟨x, hx⟩, ⟨c.1, hc'.isAncestor⟩) ∈ F ∨ K ≠ K₀} ≃ {K : Gc.ConnectedComponent // K ≠ K₀} :=
      { toFun := fun ⟨K, hK⟩ ↦ ⟨K, hK.resolve_left hF⟩
        invFun := fun ⟨K, hK⟩ ↦ ⟨K, Or.inr hK⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr hsub_equiv]
    have hr := Fintype.card_subtype_compl (p := fun K : Gc.ConnectedComponent ↦ K = K₀)
    simp only [Fintype.card_subtype_eq] at hr
    omega

/-- The cut-degree of `x` in `T(x)` equals the number of children `c` of `x` whose incident
edge `x—c` lies in `F`. -/
theorem ncard_deleteEdges_compl_self [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r x : V) (F : Set (Sym2 (hT.sector r x))) :
    let Tx := T.induce (hT.sector r x)
    ((Tx.deleteEdges Fᶜ).neighborSet ⟨x, hT.self_mem_sector r x⟩).ncard =
      let _ := Classical.propDecidable
      #{c ∈ (hT.childrenFinset r x).attach |
        s(⟨x, hT.self_mem_sector r x⟩,
          ⟨c.1, ((hT.mem_childrenFinset_iff).mp c.2).isAncestor⟩) ∈ F} := by
  classical
  dsimp only
  let _ : Fintype V := Fintype.ofFinite V
  let Tx := T.induce (hT.sector r x)
  let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
  rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun u hu ↦ ⟨u.1, (hT.mem_childrenFinset_iff).mpr (by
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hu
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hu.1 with h | h
      · exact h
      · exact (hT.notMem_sector_of_isChild h (by simp)).elim)⟩)
    ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_compl_iff,
      not_not] at hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu.2⟩
  · intro u v _ _ huv
    exact Subtype.ext (congrArg (Subtype.val ∘ (fun c : hT.childrenFinset r x ↦ c)) huv)
  · rintro ⟨c, hc⟩ hcf
    have hc' : hT.IsChild r x c := (hT.mem_childrenFinset_iff).mp hc
    have hF : s(⟨x, hT.self_mem_sector r x⟩, ⟨c, hc'.isAncestor⟩) ∈ F :=
      (Finset.mem_filter.mp hcf).2
    refine ⟨⟨c, hc'.isAncestor⟩, ?_, Subtype.ext rfl⟩
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_compl_iff, not_not]
    exact ⟨hc'.adj, hF⟩

/-- For any non-root vertex `z ≠ c` in the child sector `T(c)`, its cut-degree in `T(x)` equals
its cut-degree in `T(c)`. -/
theorem ncard_deleteEdges_compl_sector_ne {T : SimpleGraph V}
    (hT : T.IsTree) {r x c : V} (hc : hT.IsChild r x c) (F : Set (Sym2 (hT.sector r x)))
    {z : hT.sector r c} (hz : z.1 ≠ c) :
    (((T.induce (hT.sector r x)).deleteEdges Fᶜ).neighborSet (sectorEmb hc z)).ncard =
      (((T.induce (hT.sector r c)).deleteEdges
        (restrictSectorEdges hc F)ᶜ).neighborSet z).ncard := by
  classical
  have himg : sectorEmb hc ''
      ((T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)ᶜ).neighborSet z =
      ((T.induce (hT.sector r x)).deleteEdges Fᶜ).neighborSet (sectorEmb hc z) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj,
      Set.mem_compl_iff, not_not, mem_restrictSectorEdges_iff, Sym2.map_mk]
    constructor
    · rintro ⟨u, ⟨hadj, hF⟩, rfl⟩
      exact ⟨hadj, hF⟩
    · rintro ⟨hadj, hF⟩
      have hw : w.1 ∈ hT.sector r c := by
        by_contra hnot
        exact hz (adj_sector_boundary hc z.2 hnot hadj).1
      exact ⟨⟨w.1, hw⟩, ⟨hadj, hF⟩, Subtype.ext rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ (sectorEmb_injective hc)]

/-- The cut-degree of a child `c` in `T(x)` equals its cut-degree in `T(c)` plus `1` if `x—c ∈ F`
and `0` otherwise. -/
theorem ncard_deleteEdges_compl_sector_root [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r x c : V} (hc : hT.IsChild r x c) (F : Set (Sym2 (hT.sector r x))) :
    (((T.induce (hT.sector r x)).deleteEdges Fᶜ).neighborSet ⟨c, hc.isAncestor⟩).ncard =
      (((T.induce (hT.sector r c)).deleteEdges (restrictSectorEdges hc F)ᶜ).neighborSet
        ⟨c, hT.self_mem_sector r c⟩).ncard +
        (let _ := Classical.propDecidable
          if s(⟨x, hT.self_mem_sector r x⟩, ⟨c, hc.isAncestor⟩) ∈ F then 1 else 0) := by
  classical
  let Tx := T.induce (hT.sector r x)
  let Tc := T.induce (hT.sector r c)
  let N_c := (Tc.deleteEdges (restrictSectorEdges hc F)ᶜ).neighborSet ⟨c, hT.self_mem_sector r c⟩
  have hnot : ⟨x, hT.self_mem_sector r x⟩ ∉ sectorEmb hc '' N_c := by
    rintro ⟨u, _, hu⟩
    have hu' : u.1 = x := congrArg Subtype.val hu
    exact hT.notMem_sector_of_isChild hc (hu' ▸ u.2)
  split_ifs with hF
  · have himg : insert ⟨x, hT.self_mem_sector r x⟩ (sectorEmb hc '' N_c) =
        (Tx.deleteEdges Fᶜ).neighborSet ⟨c, hc.isAncestor⟩ := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_image, SimpleGraph.mem_neighborSet,
        SimpleGraph.deleteEdges_adj, Set.mem_compl_iff, not_not, N_c,
        mem_restrictSectorEdges_iff, Sym2.map_mk]
      constructor
      · rintro (rfl | ⟨u, ⟨hadj, huF⟩, rfl⟩)
        · exact ⟨hc.adj.symm, by rwa [Sym2.eq_swap]⟩
        · exact ⟨hadj, huF⟩
      · rintro ⟨hadj, hwF⟩
        by_cases hwx : w.1 = x
        · exact Or.inl (Subtype.ext hwx)
        · right
          have hw : w.1 ∈ hT.sector r c := by
            by_contra hnot_c
            exact hwx (adj_sector_boundary hc (hT.self_mem_sector r c) hnot_c hadj).2
          exact ⟨⟨w.1, hw⟩, ⟨hadj, hwF⟩, Subtype.ext rfl⟩
    rw [← himg, Set.ncard_insert_of_notMem hnot ((Set.toFinite N_c).image (sectorEmb hc)),
      Set.ncard_image_of_injective _ (sectorEmb_injective hc)]
  · have himg : sectorEmb hc '' N_c = (Tx.deleteEdges Fᶜ).neighborSet ⟨c, hc.isAncestor⟩ := by
      ext w
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj,
        Set.mem_compl_iff, not_not, N_c, mem_restrictSectorEdges_iff, Sym2.map_mk]
      constructor
      · rintro ⟨u, ⟨hadj, huF⟩, rfl⟩
        exact ⟨hadj, huF⟩
      · rintro ⟨hadj, hwF⟩
        have hwx : w.1 ≠ x := by
          intro hwx
          apply hF
          have hw_eq : w = ⟨x, hT.self_mem_sector r x⟩ := Subtype.ext hwx
          rw [hw_eq, Sym2.eq_swap] at hwF
          exact hwF
        have hw : w.1 ∈ hT.sector r c := by
          by_contra hnot_c
          exact hwx (adj_sector_boundary hc (hT.self_mem_sector r c) hnot_c hadj).2
        exact ⟨⟨w.1, hw⟩, ⟨hadj, hwF⟩, Subtype.ext rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ (sectorEmb_injective hc), Nat.add_zero]

/-- Greedy exchange inequality: for a `Nodup` list `L` sorted in nonincreasing order of `h`,
the sum of `h` over any subset `I ⊆ L` of size at most `k` is bounded by the sum over
`L.take (min L.length k)`. -/
theorem sum_subset_le_sum_take {α : Type*} (h : α → ℕ)
    {L : List α} (hnd : L.Nodup) (hsort : L.Pairwise (fun a b ↦ h b ≤ h a))
    {I : Finset α} (hIsub : ∀ a ∈ I, a ∈ L) {k : ℕ} (hIcard : I.card ≤ k) :
    ∑ a ∈ I, h a ≤ ((L.take (min L.length k)).map h).sum := by
  classical
  let m := min L.length k
  let J := (L.take m).toFinset
  have htake_nd : (L.take m).Nodup := hnd.sublist (List.take_sublist m L)
  have hJ_card : J.card = m := by
    rw [List.toFinset_card_of_nodup htake_nd, List.length_take]
    omega
  have hJ_sum : ∑ a ∈ J, h a = ((L.take m).map h).sum := by
    rw [← List.sum_toFinset _ htake_nd]
  rw [← hJ_sum]
  have hIm : I.card ≤ J.card := by
    rw [hJ_card]
    refine le_min ?_ hIcard
    have hsub : I ⊆ L.toFinset := fun a ha ↦ List.mem_toFinset.mpr (hIsub a ha)
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le L)
  have hsplit_I : ∑ a ∈ I \ J, h a + ∑ a ∈ I ∩ J, h a = ∑ a ∈ I, h a := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I J), Finset.sdiff_union_inter]
  have hsplit_J : ∑ a ∈ J \ I, h a + ∑ a ∈ I ∩ J, h a = ∑ a ∈ J, h a := by
    rw [Finset.inter_comm I J, ← Finset.sum_union (Finset.disjoint_sdiff_inter J I),
      Finset.sdiff_union_inter]
  have hdiff_card : (I \ J).card ≤ (J \ I).card := by
    have h1 : (I ∩ J).card + (I \ J).card = I.card := Finset.card_inter_add_card_sdiff I J
    have h2 : (I ∩ J).card + (J \ I).card = J.card := by
      rw [Finset.inter_comm]
      exact Finset.card_inter_add_card_sdiff J I
    omega
  suffices hdiff : ∑ a ∈ I \ J, h a ≤ ∑ a ∈ J \ I, h a by omega
  by_cases hne : (I \ J).Nonempty
  · obtain ⟨b₀, hb₀, hb₀_max⟩ := Finset.exists_max_image (I \ J) h hne
    have hle_all : ∀ a ∈ J \ I, h b₀ ≤ h a := by
      intro a ha
      have haJ : a ∈ L.take m := List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1
      have hbL : b₀ ∈ L := hIsub b₀ (Finset.mem_sdiff.mp hb₀).1
      have hb_not : b₀ ∉ L.take m := fun hmem ↦
        (Finset.mem_sdiff.mp hb₀).2 (List.mem_toFinset.mpr hmem)
      obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp haJ
      obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hbL
      have hi_m : i < m := by
        simp only [List.length_take, lt_min_iff] at hi_len
        exact hi_len.1
      have hi_L : i < L.length := by
        simp only [List.length_take, lt_min_iff] at hi_len
        exact hi_len.2
      have hm_j : m ≤ j := by
        by_contra hlt
        have hj_m : j < m := by omega
        apply hb_not
        rw [← hj_eq]
        exact List.mem_iff_getElem.mpr
          ⟨j, by simp [List.length_take, hj_len, hj_m], by simp [List.getElem_take]⟩
      have hij : i < j := lt_of_lt_of_le hi_m hm_j
      have hpw := (List.pairwise_iff_getElem.mp hsort) i j hi_L hj_len hij
      have hia : L[i] = a := by simpa [List.getElem_take] using hi_eq
      rwa [hia, hj_eq] at hpw
    calc ∑ a ∈ I \ J, h a
        ≤ ∑ _a ∈ I \ J, h b₀ := Finset.sum_le_sum fun b hb ↦ hb₀_max b hb
      _ = (I \ J).card * h b₀ := by simp
      _ ≤ (J \ I).card * h b₀ := Nat.mul_le_mul_right _ hdiff_card
      _ = ∑ _a ∈ J \ I, h b₀ := by simp
      _ ≤ ∑ a ∈ J \ I, h a := Finset.sum_le_sum fun a ha ↦ hle_all a ha
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Upper bound on the number of connected components of any deleted sector `T(x) - F`. -/
theorem bddAbove_ncard_components [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (r x : V) :
    BddAbove {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
      k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent} := by
  let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
  refine ⟨Fintype.card (hT.sector r x), ?_⟩
  rintro k ⟨F, rfl⟩
  let G := (T.induce (hT.sector r x)).deleteEdges F
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective G.connectedComponentMk fun K ↦ K.exists_rep

/-- A leaf child sector `T(c)` always has exactly one connected component after deleting any edge
set `Fc`. -/
theorem card_leaf_sector_components {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x c : V} (hc : hT.IsChild r x c)
    (hnot : c ∉ nonLeafChildrenFinset T hT r x) (Fc : Set (Sym2 (hT.sector r c))) :
    Nat.card ((T.induce (hT.sector r c)).deleteEdges Fc).ConnectedComponent = 1 := by
  have hc_mem : c ∈ hT.childrenFinset r x := (hT.mem_childrenFinset_iff).mpr hc
  have hleaf := leafChild_degree_eq_one hc_mem hnot
  have hchild_c : (hT.childrenFinset r c).card = 0 := by
    have := card_childrenFinset_ne hT hc.ne_root
    omega
  have hsec : hT.sector r c = {c} := by
    rw [hT.sector_eq_insert_biUnion_children]
    ext w
    simp only [Set.mem_insert_iff, Set.mem_iUnion, hT.mem_children_iff, exists_prop,
      Set.mem_singleton_iff, or_iff_left_iff_imp]
    rintro ⟨d, hd, _⟩
    have hd_mem : d ∈ hT.childrenFinset r c := (hT.mem_childrenFinset_iff).mpr hd
    rw [Finset.card_eq_zero.mp hchild_c] at hd_mem
    exact (Finset.notMem_empty _ hd_mem).elim
  have hsub : Subsingleton (hT.sector r c) := by
    constructor
    intro a b
    have ha : a.1 ∈ ({c} : Set V) := hsec ▸ a.2
    have hb : b.1 ∈ ({c} : Set V) := hsec ▸ b.2
    exact Subtype.ext (by simp_all)
  have hne : Nonempty (hT.sector r c) := ⟨⟨c, hT.self_mem_sector r c⟩⟩
  let G := (T.induce (hT.sector r c)).deleteEdges Fc
  have hsub_comp : Subsingleton G.ConnectedComponent := by
    constructor
    intro K₁ K₂
    obtain ⟨a, rfl⟩ := K₁.exists_rep
    obtain ⟨b, rfl⟩ := K₂.exists_rep
    rw [Subsingleton.elim a b]
  let _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨c, hT.self_mem_sector r c⟩⟩
  exact Nat.card_eq_one_iff_exists.mpr ⟨G.connectedComponentMk ⟨c, hT.self_mem_sector r c⟩,
    fun K ↦ Subsingleton.elim K _⟩

/-- For a leaf child `y` of `x`, the sector `hT.sector r y` is the singleton `{y}`. -/
theorem leaf_sector_eq_singleton {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x y : V} (hy : hT.IsChild r x y)
    (hnl : y ∉ nonLeafChildrenFinset T hT r x) :
    hT.sector r y = {y} := by
  have hy_mem : y ∈ hT.childrenFinset r x := (hT.mem_childrenFinset_iff).mpr hy
  have hleaf := leafChild_degree_eq_one hy_mem hnl
  have hch0 : (hT.childrenFinset r y).card = 0 := by
    have := card_childrenFinset_ne hT hy.ne_root; omega
  rw [hT.sector_eq_insert_biUnion_children]
  ext w
  simp only [Set.mem_insert_iff, Set.mem_iUnion, hT.mem_children_iff, exists_prop,
    Set.mem_singleton_iff, or_iff_left_iff_imp]
  rintro ⟨d, hd, _⟩
  have hd_mem : d ∈ hT.childrenFinset r y := (hT.mem_childrenFinset_iff).mpr hd
  rw [Finset.card_eq_zero.mp hch0] at hd_mem
  exact (Finset.notMem_empty _ hd_mem).elim

/-- The sum of a vertex weight `w` over all child sectors `sectorFinset T hT r c` (`c` child of
`x`) is bounded by the sum over `(sectorFinset T hT r x).erase x`. -/
theorem sum_sectorFinset_children_le [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (r x : V) (w : V → ℕ) :
    (∑ c ∈ hT.childrenFinset r x, ∑ v ∈ sectorFinset T hT r c, w v) ≤
      ∑ v ∈ (sectorFinset T hT r x).erase x, w v := by
  classical
  have hsub : ∀ c ∈ hT.childrenFinset r x,
      sectorFinset T hT r c ⊆ (sectorFinset T hT r x).erase x := by
    intro c hc v hv
    have hc' : hT.IsChild r x c := (hT.mem_childrenFinset_iff).mp hc
    rw [Finset.mem_erase, mem_sectorFinset_iff]
    rw [mem_sectorFinset_iff] at hv
    exact ⟨fun hvx ↦ hT.notMem_sector_of_isChild hc' (hvx ▸ hv),
      hT.isAncestor_trans hc'.isAncestor hv⟩
  have hdisj : (hT.childrenFinset r x : Set V).PairwiseDisjoint (sectorFinset T hT r) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (sectorFinset T hT r c₁) (sectorFinset T hT r c₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_sectorFinset_iff] at hv₁ hv₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
      ((hT.mem_childrenFinset_iff).mp hc₁) ((hT.mem_childrenFinset_iff).mp hc₂) hne) hv₁ hv₂
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset (Finset.biUnion_subset.mpr hsub)

/-- The root sector finset `sectorFinset T hT r r` is all of `Finset.univ`. -/
@[simp]
theorem sectorFinset_root_eq_univ [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    sectorFinset T hT r r = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true, mem_sectorFinset_iff]
  exact hT.isAncestor_root r v

/-- Helper identity for `List.map (fun a ↦ 1 + f a)`. -/
theorem list_sum_map_one_add {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map (fun a ↦ 1 + f a)).sum = l.length + (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

end RootedTreeSectors

end Papers.arxiv_2604_20752
