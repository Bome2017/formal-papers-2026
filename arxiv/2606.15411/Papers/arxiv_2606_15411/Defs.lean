module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharareh Alipour, Ermiya Farokhnejad,
   "Distributed Dominating Set With Optimal Rounds and Message Size in Bounded Arboricity
   Graphs", arXiv:2606.15411, https://arxiv.org/abs/2606.15411. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Preliminaries and Distributed Protocol for Bounded-Arboricity Dominating Set

This module formalizes the graph-theoretic preliminaries (Section 1.2) and the deterministic
1-bit-per-round synchronous distributed dominating-set algorithm (Section 2.1) from
Sharareh Alipour and Ermiya Farokhnejad, *Distributed Dominating Set With Optimal Rounds and
Message Size in Bounded Arboricity Graphs* (`arXiv:2606.15411`), together with the abstract
iteration decomposition (`S_i`, `C_i`, `D_i`, `D_i'`, `D_i''`) used in the approximation analysis.

## Main definitions

- `closedNeighborFinset`, `closedNeighborhood`, `closedNeighborhoodIn`, `inducedEdgeFinset`:
  closed neighborhoods `N^+(v)`, `N^+(U)`, `N^+(U, C)` and induced edge sets `E[U]`.
- `HasArboricityLe`, `arboricity`: forest-partition arboricity `α(G)` of a simple graph.
- `dominationNumber`: minimum cardinality of a dominating set (`SimpleGraph.IsDominatingSet`).
- `NodeState`, `numIters`, `numRounds`, `mdsProtocol`, `mdsOutput`: the deterministic synchronous
  port-numbered protocol (`Cslib.Distributed.LocalGraph.PortProtocol`) with 1-bit (`Bool`) messages,
  depending only on `Δ` and `β` (oblivious to the arboricity `α`).
- `residualDeg`, `vote`, `addedSet`, `iterSet`, `newlyDominated`, `optPart`, `optLocal`,
  `optCross`, `optLocalUnion`, `optCrossUnion`: the iteration and optimum-solution partitions.

## Main results

- `card_inducedEdgeFinset_le_mul_sub_one`: easy direction of Nash–Williams' theorem
  (`|E[U]| ≤ α * (|U| - 1)` for nonempty `U` in a graph of arboricity at most `α`).
- `nonempty_portNumbering`: every locally finite simple graph admits a `PortNumbering`.
- `exists_isDominatingSet_card_eq_dominationNumber` and `dominationNumber_le_card`:
  existence and minimality of an optimum dominating set `D⋆`.
-/

public section

namespace Papers.arxiv_2606_15411

open Cslib.Distributed.LocalGraph

/-! ### Graph neighborhoods, induced edges, arboricity, and domination number -/

section GraphPrelims

variable {V : Type*}

/-- Closed neighborhood `N^+(v) = N(v) ∪ {v}` of a vertex `v` in a locally finite simple graph. -/
def closedNeighborFinset (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (v : V) : Finset V :=
  insert v (G.neighborFinset v)

/-- Membership characterization for `closedNeighborFinset`. -/
theorem mem_closedNeighborFinset {G : SimpleGraph V} [DecidableEq V] [G.LocallyFinite]
    {u v : V} : u ∈ closedNeighborFinset G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNeighborFinset, SimpleGraph.mem_neighborFinset]

/-- Symmetry of membership in closed neighborhoods. -/
theorem mem_closedNeighborFinset_comm {G : SimpleGraph V} [DecidableEq V] [G.LocallyFinite]
    {u v : V} : u ∈ closedNeighborFinset G v ↔ v ∈ closedNeighborFinset G u := by
  simp only [mem_closedNeighborFinset, eq_comm, SimpleGraph.adj_comm]

/-- A vertex always lies in its own closed neighborhood. -/
@[simp]
theorem self_mem_closedNeighborFinset (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (v : V) : v ∈ closedNeighborFinset G v := by
  exact Finset.mem_insert_self v _

/-- Cardinality of the closed neighborhood `|N^+(v)| = deg(v) + 1`. -/
theorem card_closedNeighborFinset (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (v : V) : (closedNeighborFinset G v).card = G.degree v + 1 := by
  rw [closedNeighborFinset, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Closed neighborhood `N^+(U) = ⋃_{u ∈ U} N^+(u)` of a finite vertex subset `U`. -/
def closedNeighborhood (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (U : Finset V) : Finset V :=
  U.biUnion (closedNeighborFinset G)

/-- Membership characterization for `closedNeighborhood`. -/
theorem mem_closedNeighborhood {G : SimpleGraph V} [DecidableEq V] [G.LocallyFinite]
    {U : Finset V} {v : V} :
    v ∈ closedNeighborhood G U ↔ ∃ u ∈ U, v ∈ closedNeighborFinset G u := by
  simp [closedNeighborhood]

/-- Empty set has empty closed neighborhood. -/
@[simp]
theorem closedNeighborhood_empty (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite] :
    closedNeighborhood G ∅ = ∅ := by
  simp [closedNeighborhood]

/-- Singleton closed neighborhood coincides with `closedNeighborFinset`. -/
@[simp]
theorem closedNeighborhood_singleton (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (v : V) : closedNeighborhood G {v} = closedNeighborFinset G v := by
  simp [closedNeighborhood]

/-- Closed neighborhood distributes over union. -/
theorem closedNeighborhood_union (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (U W : Finset V) :
    closedNeighborhood G (U ∪ W) = closedNeighborhood G U ∪ closedNeighborhood G W := by
  simp [closedNeighborhood, Finset.union_biUnion]

/-- Monotonicity of `closedNeighborhood`. -/
@[gcongr]
theorem closedNeighborhood_mono (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    {U W : Finset V} (h : U ⊆ W) :
    closedNeighborhood G U ⊆ closedNeighborhood G W := by
  exact Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- Every subset is contained in its closed neighborhood. -/
theorem subset_closedNeighborhood (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (U : Finset V) : U ⊆ closedNeighborhood G U := by
  intro u hu
  exact mem_closedNeighborhood.mpr ⟨u, hu, self_mem_closedNeighborFinset G u⟩

/-- Dominating sets are exactly sets whose closed neighborhood is all of `V`. -/
theorem isDominatingSet_iff_closedNeighborhood_eq_univ [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {D : Finset V} :
    G.IsDominatingSet (D : Set V) ↔ closedNeighborhood G D = Finset.univ := by
  rw [SimpleGraph.isDominatingSet_iff, Finset.eq_univ_iff_forall]
  constructor
  · intro h v
    rcases h v with hv | ⟨s, hs, hvs⟩
    · exact mem_closedNeighborhood.mpr ⟨v, hv, self_mem_closedNeighborFinset G v⟩
    · exact mem_closedNeighborhood.mpr
        ⟨s, hs, mem_closedNeighborFinset.mpr (Or.inr hvs.symm)⟩
  · intro h v
    obtain ⟨s, hs, hvs⟩ := mem_closedNeighborhood.mp (h v)
    rcases mem_closedNeighborFinset.mp hvs with rfl | hsv
    · exact Or.inl hs
    · exact Or.inr ⟨s, hs, hsv.symm⟩

/-- Restricted closed neighborhood `N^+(U, C) = N^+(U) ∩ C`. -/
def closedNeighborhoodIn (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (U C : Finset V) : Finset V :=
  closedNeighborhood G U ∩ C

/-- Membership characterization for `closedNeighborhoodIn`. -/
theorem mem_closedNeighborhoodIn {G : SimpleGraph V} [DecidableEq V] [G.LocallyFinite]
    {U C : Finset V} {v : V} :
    v ∈ closedNeighborhoodIn G U C ↔ v ∈ closedNeighborhood G U ∧ v ∈ C := by
  simp [closedNeighborhoodIn]

/-- Cardinality of `N^+(U, C)` is bounded by the sum of `|N^+(u, C)|` over `u ∈ U`. -/
theorem card_closedNeighborhoodIn_le_sum (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (U C : Finset V) :
    (closedNeighborhoodIn G U C).card ≤
      ∑ u ∈ U, (closedNeighborhoodIn G {u} C).card := by
  have hsub : closedNeighborhoodIn G U C ⊆
      U.biUnion (fun u ↦ closedNeighborhoodIn G {u} C) := by
    intro v hv
    rw [mem_closedNeighborhoodIn, mem_closedNeighborhood] at hv
    obtain ⟨⟨u, hu, hvu⟩, hvC⟩ := hv
    exact Finset.mem_biUnion.mpr ⟨u, hu, by simp [closedNeighborhoodIn, hvu, hvC]⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Set of edges `E[U]` of `G` with both endpoints in `U`. -/
noncomputable def inducedEdgeFinset (G : SimpleGraph V) [Fintype V] (U : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ U)

/-- Membership characterization for `inducedEdgeFinset`. -/
theorem mem_inducedEdgeFinset [Fintype V] {G : SimpleGraph V} {U : Finset V} {e : Sym2 V} :
    e ∈ inducedEdgeFinset G U ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ U := by
  classical
  simp [inducedEdgeFinset]

/-- Membership of a pair edge `s(u, v)` in `inducedEdgeFinset`. -/
theorem sym2_mem_inducedEdgeFinset [Fintype V] {G : SimpleGraph V} {U : Finset V} {u v : V} :
    s(u, v) ∈ inducedEdgeFinset G U ↔ G.Adj u v ∧ u ∈ U ∧ v ∈ U := by
  rw [mem_inducedEdgeFinset, SimpleGraph.mem_edgeSet]
  constructor
  · intro ⟨h, hU⟩
    exact ⟨h, hU u (Sym2.mem_mk_left u v), hU v (Sym2.mem_mk_right u v)⟩
  · intro ⟨h, hu, hv⟩
    refine ⟨h, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hu
    · exact hv

/-- A graph has arboricity at most `α` if its edge set partitions into `α` forests
(pairwise edge-disjoint acyclic spanning subgraphs whose supremum is `G`). -/
def HasArboricityLe (G : SimpleGraph V) (α : ℕ) : Prop :=
  ∃ F : Fin α → SimpleGraph V,
    (∀ i, (F i).IsAcyclic) ∧
    (∀ i, F i ≤ G) ∧
    (⨆ i, F i = G) ∧
    Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)

/-- Characterization of `HasArboricityLe`. -/
theorem hasArboricityLe_iff {G : SimpleGraph V} {α : ℕ} :
    HasArboricityLe G α ↔
      ∃ F : Fin α → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧
        (∀ i, F i ≤ G) ∧
        (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  rfl

/-- Monotonicity of `HasArboricityLe` in `α`. -/
theorem HasArboricityLe.mono {G : SimpleGraph V} {α β : ℕ} (hαβ : α ≤ β)
    (h : HasArboricityLe G α) : HasArboricityLe G β := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := h
  refine ⟨fun i ↦ if hi : i.1 < α then F ⟨i.1, hi⟩ else ⊥, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hAcyc ⟨i.1, hi⟩
    · exact SimpleGraph.isAcyclic_bot
  · intro i
    dsimp only
    split_ifs with hi
    · exact hLe ⟨i.1, hi⟩
    · exact bot_le
  · apply le_antisymm
    · refine iSup_le fun i ↦ ?_
      dsimp only
      split_ifs with hi
      · exact hLe ⟨i.1, hi⟩
      · exact bot_le
    · rw [← hSup]
      refine iSup_le fun j ↦ ?_
      have hj : j.1 < β := lt_of_lt_of_le j.2 hαβ
      have hle : (if hi : j.1 < α then F ⟨j.1, hi⟩ else ⊥) ≤
          ⨆ i : Fin β, if hi : i.1 < α then F ⟨i.1, hi⟩ else ⊥ :=
        le_iSup (fun i : Fin β ↦ if hi : i.1 < α then F ⟨i.1, hi⟩ else ⊥) ⟨j.1, hj⟩
      simpa [j.2] using hle
  · intro i j hij
    dsimp only
    split_ifs with hi hj
    · exact hDisj (fun heq ↦ hij (Fin.ext (congrArg (Fin.val : Fin α → ℕ) heq)))
    · simp
    · simp
    · simp

/-- The arboricity `α(G)` of a finite graph: the smallest number of forests into which
the edges of `G` can be partitioned. -/
noncomputable def arboricity (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasArboricityLe G k}

/-- Every finite simple graph has a finite forest partition (one forest per edge). -/
theorem exists_hasArboricityLe [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, HasArboricityLe G k := by
  classical
  have := Fintype.ofFinite V
  let edges := G.edgeFinset
  let eEquiv : Fin edges.card ≃ edges := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨edges.card, fun i ↦ SimpleGraph.fromEdgeSet {(eEquiv i).1}, ?_, ?_, ?_, ?_⟩
  · intro i
    refine SimpleGraph.isAcyclic_iff_forall_not_isCycle.mpr fun v c hc ↦ ?_
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnd : c.edges.Nodup := hc.edges_nodup
    have hsub : ∀ e ∈ c.edges, e = (eEquiv i).1 := by
      intro e he
      have hmem := SimpleGraph.Walk.edges_subset_edgeSet c he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hmem
      exact hmem.1
    have hle : c.edges.length ≤ 1 := by
      cases hedg : c.edges with
      | nil => simp
      | cons a l =>
        cases l with
        | nil => simp
        | cons b rest =>
          exfalso
          have ha : a = (eEquiv i).1 := hsub a (by simp [hedg])
          have hb : b = (eEquiv i).1 := hsub b (by simp [hedg])
          rw [hedg, List.nodup_cons] at hnd
          exact hnd.1 (by simp [ha, hb])
    rw [SimpleGraph.Walk.length_edges] at hle
    omega
  · intro i u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    have hmem : s(u, v) ∈ G.edgeSet := by
      rw [huv.1]
      exact SimpleGraph.mem_edgeFinset.mp (eEquiv i).2
    rwa [SimpleGraph.mem_edgeSet] at hmem
  · apply le_antisymm
    · refine iSup_le fun i u v huv ↦ ?_
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      have hmem : s(u, v) ∈ G.edgeSet := by
        rw [huv.1]
        exact SimpleGraph.mem_edgeFinset.mp (eEquiv i).2
      rwa [SimpleGraph.mem_edgeSet] at hmem
    · intro u v huv
      have hmem : s(u, v) ∈ edges := SimpleGraph.mem_edgeFinset.mpr huv
      let i : Fin edges.card := eEquiv.symm ⟨s(u, v), hmem⟩
      have hle : SimpleGraph.fromEdgeSet {(eEquiv i).1} ≤
          ⨆ j, SimpleGraph.fromEdgeSet {(eEquiv j).1} :=
        le_iSup (fun j ↦ SimpleGraph.fromEdgeSet {(eEquiv j).1}) i
      apply hle
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, G.ne_of_adj huv⟩
      change s(u, v) = (eEquiv (eEquiv.symm ⟨s(u, v), hmem⟩)).1
      simp
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hei hej
    have h1 : e = (eEquiv i).1 := hei.1
    have h2 : e = (eEquiv j).1 := hej.1
    have hsub : eEquiv i = eEquiv j := Subtype.ext (h1.symm.trans h2)
    exact hij (eEquiv.injective hsub)

/-- A finite graph has arboricity at most `α` if and only if `arboricity G ≤ α`. -/
theorem hasArboricityLe_iff_arboricity_le [Finite V] {G : SimpleGraph V} {α : ℕ} :
    HasArboricityLe G α ↔ arboricity G ≤ α := by
  constructor
  · intro h
    exact Nat.sInf_le h
  · intro h
    have hne : {k : ℕ | HasArboricityLe G k}.Nonempty := exists_hasArboricityLe G
    exact (Nat.sInf_mem hne).mono h

/-- Every nonempty induced subgraph of an acyclic graph has at most `|U| - 1` edges. -/
private theorem card_inducedEdgeFinset_le_sub_one_of_isAcyclic [Fintype V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) :
    ∀ {n : ℕ} {U : Finset V}, U.card = n → U.Nonempty →
      (inducedEdgeFinset F U).card + 1 ≤ U.card := by
  intro n
  induction n with
  | zero =>
    intro U hcard hne
    exfalso
    exact (Finset.card_pos.mpr hne).ne' hcard
  | succ m ih =>
    intro U hcard hne
    classical
    by_cases hm : m = 0
    · subst hm
      have hcard1 : U.card = 1 := hcard
      have hempty : inducedEdgeFinset F U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨huv, hu, hv⟩ := sym2_mem_inducedEdgeFinset.mp he
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
          rw [hx, Finset.mem_singleton] at hu hv
          exact F.ne_of_adj huv (hu.trans hv.symm)
      rw [hempty, Finset.card_empty]
      omega
    · have : Nonempty {x // x ∈ U} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
      have hacyc_ind : (F.induce (U : Set V)).IsAcyclic := hF.induce (U : Set V)
      obtain ⟨⟨v, hvU⟩, hvdeg⟩ := hacyc_ind.exists_degree_le_one
      let U' := U.erase v
      have hU'card : U'.card = m := by
        rw [Finset.card_erase_of_mem hvU, hcard]
        omega
      have hU'ne : U'.Nonempty := Finset.card_pos.mp (by omega)
      have hih : (inducedEdgeFinset F U').card + 1 ≤ U'.card := ih hU'card hU'ne
      let inc := (inducedEdgeFinset F U).filter (fun e ↦ v ∈ e)
      have hsplit : inducedEdgeFinset F U ⊆ inducedEdgeFinset F U' ∪ inc := by
        intro e he
        rw [Finset.mem_union]
        by_cases hve : v ∈ e
        · exact Or.inr (Finset.mem_filter.mpr ⟨he, hve⟩)
        · left
          rw [mem_inducedEdgeFinset] at he ⊢
          refine ⟨he.1, fun w hw ↦ Finset.mem_erase.mpr ⟨?_, he.2 w hw⟩⟩
          intro hEq
          subst hEq
          exact hve hw
      have hinc_le : inc.card ≤ 1 := by
        have hbij : inc.card ≤ (F.induce (U : Set V)).degree ⟨v, hvU⟩ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub : inc ⊆ ((F.induce (U : Set V)).neighborFinset ⟨v, hvU⟩).image
              (fun w ↦ s(v, w.1)) := by
            intro e he
            rw [Finset.mem_filter] at he
            obtain ⟨heU, hve⟩ := he
            induction e using Sym2.ind with
            | _ a b =>
              obtain ⟨hab, haU, hbU⟩ := sym2_mem_inducedEdgeFinset.mp heU
              rw [Finset.mem_image]
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · exact ⟨⟨b, hbU⟩, (SimpleGraph.mem_neighborFinset ..).mpr hab, rfl⟩
              · exact ⟨⟨a, haU⟩, (SimpleGraph.mem_neighborFinset ..).mpr hab.symm,
                  Sym2.eq_swap⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        exact hbij.trans hvdeg
      have hle : (inducedEdgeFinset F U).card ≤ (inducedEdgeFinset F U').card + inc.card :=
        (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      omega

/-- Easy direction of Nash–Williams' formula (`eq:arboricity-formula`): if `G` has arboricity
at most `α`, then every nonempty induced subgraph on `U` has at most `α * (|U| - 1)` edges. -/
theorem card_inducedEdgeFinset_le_mul_sub_one [Fintype V] {G : SimpleGraph V} {α : ℕ}
    (hG : HasArboricityLe G α) {U : Finset V} (hU : U.Nonempty) :
    (inducedEdgeFinset G U).card ≤ α * (U.card - 1) := by
  classical
  obtain ⟨F, hAcyc, _, hSup, _⟩ := hG
  have hsub : inducedEdgeFinset G U ⊆
      Finset.univ.biUnion (fun i : Fin α ↦ inducedEdgeFinset (F i) U) := by
    intro e he
    rw [mem_inducedEdgeFinset] at he
    obtain ⟨heG, heU⟩ := he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := heG
      rw [← hSup, SimpleGraph.iSup_adj] at huv
      obtain ⟨i, hi⟩ := huv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        mem_inducedEdgeFinset.mpr ⟨hi, heU⟩⟩
  have hbi : (inducedEdgeFinset G U).card ≤
      ∑ i : Fin α, (inducedEdgeFinset (F i) U).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hbound : ∀ i : Fin α, (inducedEdgeFinset (F i) U).card ≤ U.card - 1 := by
    intro i
    have h := card_inducedEdgeFinset_le_sub_one_of_isAcyclic (hAcyc i) rfl hU
    omega
  calc (inducedEdgeFinset G U).card
      ≤ ∑ i : Fin α, (inducedEdgeFinset (F i) U).card := hbi
    _ ≤ ∑ _i : Fin α, (U.card - 1) := Finset.sum_le_sum fun i _ ↦ hbound i
    _ = α * (U.card - 1) := by simp

/-- Minimum dominating set size `OPT(G) = γ(G)` of a simple graph (minimum cardinality of a
finite dominating set), using `SimpleGraph.IsDominatingSet` from `CslibFrontier`. -/
noncomputable def dominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = k}

/-- Every finite dominating set has cardinality at least `dominationNumber G`. -/
theorem dominationNumber_le_card {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) : dominationNumber G ≤ D.card := by
  exact Nat.sInf_le ⟨D, hD, rfl⟩

/-- Every finite simple graph has a minimum dominating set achieving `dominationNumber G`. -/
theorem exists_isDominatingSet_card_eq_dominationNumber [Finite V] (G : SimpleGraph V) :
    ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = dominationNumber G := by
  have := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = k}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by
      simpa only [Finset.coe_univ] using G.isDominatingSet_univ, Finset.card_univ⟩
  exact Nat.sInf_mem hne

/-- Every locally finite simple graph admits a port numbering. -/
theorem nonempty_portNumbering (G : SimpleGraph V) [G.LocallyFinite] :
    Nonempty (PortNumbering G) := by
  refine ⟨⟨fun u ↦ Fintype.equivFinOfCardEq ?_⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.toFinset_card]
  rfl

end GraphPrelims

/-! ### 1-bit synchronous distributed dominating-set protocol (Section 2.1) -/

section ProtocolDefs

/-- Helper converting a proposition to `Bool` via classical choice (never exposed as an
instance). -/
private noncomputable def propToBool (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

private theorem propToBool_eq_true (p : Prop) : propToBool p = true ↔ p := by
  simp [propToBool]

/-- Local state of a node running the 1-bit synchronous dominating-set protocol. -/
@[ext]
structure NodeState where
  /-- Whether this node has joined the dominating set `S`. -/
  inSet : Bool
  /-- Whether this node is currently dominated (`∈ N^+(S)`). -/
  dom : Bool
  /-- For each local port index `p`, whether the neighbor across port `p` is dominated. -/
  nbrDom : ℕ → Bool
  /-- If this node voted for a neighbor in Step 2 of the current iteration, its port index. -/
  votePort : Option ℕ
  /-- Whether this node voted for itself in Step 2 of the current iteration. -/
  voteSelf : Bool

/-- Number of iterations `ℓ = ⌈log_β(Δ + 1)⌉` of the algorithm. -/
noncomputable def numIters (Δ : ℕ) (β : ℝ) : ℕ :=
  Nat.ceil (Real.logb β ((Δ : ℝ) + 1))

/-- Total number of synchronous 1-bit rounds `4 · ⌈log_β(Δ + 1)⌉` of the algorithm. -/
noncomputable def numRounds (Δ : ℕ) (β : ℝ) : ℕ :=
  4 * numIters Δ β

/-- Unfolding equation for `numRounds`. -/
theorem numRounds_eq (Δ : ℕ) (β : ℝ) : numRounds Δ β = 4 * numIters Δ β := by
  rfl

/-- Unfolding equation for `numIters`. -/
theorem numIters_eq (Δ : ℕ) (β : ℝ) : numIters Δ β = Nat.ceil (Real.logb β ((Δ : ℝ) + 1)) := by
  rfl

/-- Local residual degree `deg^(i)(u)` computed from a node's local state and degree `d`. -/
def localResidualDeg (d : ℕ) (st : NodeState) : ℕ :=
  (if st.dom then 0 else 1) +
    (Finset.univ.filter fun p : Fin d ↦ !st.nbrDom p.1).card

/-- Formula for `localResidualDeg`. -/
theorem localResidualDeg_eq (d : ℕ) (st : NodeState) :
    localResidualDeg d st =
      (if st.dom then 0 else 1) +
        (Finset.univ.filter fun p : Fin d ↦ !st.nbrDom p.1).card := by
  rfl

/-- Whether a node with degree `d` and local state `st` meets the iteration-`i` threshold
`(Δ + 1) / β^i`. -/
noncomputable def localIsCandidate (Δ : ℕ) (β : ℝ) (i d : ℕ) (st : NodeState) : Bool :=
  propToBool (((Δ : ℝ) + 1) / β ^ i ≤ (localResidualDeg d st : ℝ))

/-- Characterization of `localIsCandidate = true`. -/
theorem localIsCandidate_eq_true (Δ : ℕ) (β : ℝ) (i d : ℕ) (st : NodeState) :
    localIsCandidate Δ β i d st = true ↔
      ((Δ : ℝ) + 1) / β ^ i ≤ (localResidualDeg d st : ℝ) := by
  exact propToBool_eq_true _

/-- First port index `p : Fin d` with `incoming p = true`, if any. -/
def firstTruePort {d : ℕ} (incoming : Fin d → Bool) : Option ℕ :=
  (List.finRange d).find? (fun p ↦ incoming p) |>.map Fin.val

/-- If `firstTruePort incoming = some p`, then `p < d` and `incoming ⟨p, _⟩ = true`. -/
theorem firstTruePort_eq_some_spec {d : ℕ} {incoming : Fin d → Bool} {p : ℕ}
    (h : firstTruePort incoming = some p) :
    ∃ hp : p < d, incoming ⟨p, hp⟩ = true := by
  simp only [firstTruePort, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q.2, List.find?_some hq⟩

/-- `firstTruePort incoming = none` iff every port carries `false`. -/
theorem firstTruePort_eq_none_iff {d : ℕ} {incoming : Fin d → Bool} :
    firstTruePort incoming = none ↔ ∀ p : Fin d, incoming p = false := by
  simp only [firstTruePort, Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h p
    have hp := h p (List.mem_finRange p)
    cases hval : incoming p <;> simp_all
  · intro h p _
    simp [h p]

/-- Whether at least one incoming port bit is `true`. -/
def anyTruePort {d : ℕ} (incoming : Fin d → Bool) : Bool :=
  (List.finRange d).any (fun p ↦ incoming p)

/-- Characterization of `anyTruePort = true`. -/
theorem anyTruePort_eq_true {d : ℕ} {incoming : Fin d → Bool} :
    anyTruePort incoming = true ↔ ∃ p : Fin d, incoming p = true := by
  simp [anyTruePort, List.any_eq_true, List.mem_finRange]

/-- The deterministic 1-bit-per-round synchronous port-numbered distributed dominating-set
protocol of Section 2.1 (`mdsProtocol Δ β`).

Notice that its parameters are solely `Δ` and `β`: it requires no prior knowledge of the
arboricity `α`, no vertex identifiers (`I = Unit`), and sends strictly 1 bit (`M = Bool`) per
incident edge in every round. Each iteration `iter` occupies 4 rounds:
- round `4 * iter + 0` (Step 1): broadcast candidacy `deg^(iter+1)(u) ≥ (Δ + 1) / β^(iter+1)`;
  undominated nodes select a vote target `p_u ∈ N^+(u)` (preferring self, else smallest port);
- round `4 * iter + 1` (Step 2): send `true` only on the voted port; voted nodes enter `S`;
- round `4 * iter + 2` (Step 3): broadcast `inSet`; neighbors of `S` mark themselves dominated;
- round `4 * iter + 3` (Step 4): broadcast `dom`; nodes refresh `nbrDom`. -/
noncomputable def mdsProtocol (Δ : ℕ) (β : ℝ) : PortProtocol Unit NodeState Bool Bool where
  init _ _ :=
    { inSet := false
      dom := false
      nbrDom := fun _ ↦ false
      votePort := none
      voteSelf := false }
  send r d st p :=
    match r % 4 with
    | 0 => localIsCandidate Δ β (r / 4 + 1) d st
    | 1 => st.votePort == some p.1
    | 2 => st.inSet
    | _ => st.dom
  recv r d st incoming :=
    match r % 4 with
    | 0 =>
      if st.dom then
        { st with votePort := none, voteSelf := false }
      else if localIsCandidate Δ β (r / 4 + 1) d st then
        { st with votePort := none, voteSelf := true }
      else
        { st with votePort := firstTruePort incoming, voteSelf := false }
    | 1 =>
      let voted := st.voteSelf || anyTruePort incoming
      { st with
          inSet := st.inSet || voted
          dom := st.dom || voted
          votePort := none
          voteSelf := false }
    | 2 =>
      { st with dom := st.dom || anyTruePort incoming }
    | _ =>
      { st with nbrDom := fun p ↦ if h : p < d then incoming ⟨p, h⟩ else false }
  output st := st.inSet

/-- Initial state of `mdsProtocol`. -/
theorem mdsProtocol_init (Δ : ℕ) (β : ℝ) (d : ℕ) (x : Unit) :
    (mdsProtocol Δ β).init d x =
      { inSet := false, dom := false, nbrDom := fun _ ↦ false,
        votePort := none, voteSelf := false } := by
  rfl

/-- Output projection of `mdsProtocol`. -/
theorem mdsProtocol_output (Δ : ℕ) (β : ℝ) (st : NodeState) :
    (mdsProtocol Δ β).output st = st.inSet := by
  rfl

/-- Round `4 * k + 0` send bit (Step 1). -/
theorem mdsProtocol_send_mod0 (Δ : ℕ) (β : ℝ) (k d : ℕ) (st : NodeState) (p : Fin d) :
    (mdsProtocol Δ β).send (4 * k) d st p = localIsCandidate Δ β (k + 1) d st := by
  change (match (4 * k) % 4 with
    | 0 => localIsCandidate Δ β ((4 * k) / 4 + 1) d st
    | 1 => st.votePort == some p.1
    | 2 => st.inSet
    | _ => st.dom) = _
  have h1 : (4 * k) % 4 = 0 := by omega
  have h2 : (4 * k) / 4 + 1 = k + 1 := by omega
  rw [h1, h2]
  rfl

/-- Round `4 * k + 0` state update (Step 1). -/
theorem mdsProtocol_recv_mod0 (Δ : ℕ) (β : ℝ) (k d : ℕ) (st : NodeState)
    (incoming : Fin d → Bool) :
    (mdsProtocol Δ β).recv (4 * k) d st incoming =
      if st.dom then
        { st with votePort := none, voteSelf := false }
      else if localIsCandidate Δ β (k + 1) d st then
        { st with votePort := none, voteSelf := true }
      else
        { st with votePort := firstTruePort incoming, voteSelf := false } := by
  change (match (4 * k) % 4 with
    | 0 =>
      if st.dom then { st with votePort := none, voteSelf := false }
      else if localIsCandidate Δ β ((4 * k) / 4 + 1) d st then
        { st with votePort := none, voteSelf := true }
      else { st with votePort := firstTruePort incoming, voteSelf := false }
    | 1 => _
    | 2 => _
    | _ => _) = _
  have h1 : (4 * k) % 4 = 0 := by omega
  have h2 : (4 * k) / 4 + 1 = k + 1 := by omega
  rw [h1, h2]
  rfl

/-- Round `4 * k + 1` send bit (Step 2). -/
theorem mdsProtocol_send_mod1 (Δ : ℕ) (β : ℝ) (k d : ℕ) (st : NodeState) (p : Fin d) :
    (mdsProtocol Δ β).send (4 * k + 1) d st p = (st.votePort == some p.1) := by
  change (match (4 * k + 1) % 4 with
    | 0 => _
    | 1 => st.votePort == some p.1
    | 2 => _
    | _ => _) = _
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  rw [h1]
  rfl

/-- Round `4 * k + 1` state update (Step 2). -/
theorem mdsProtocol_recv_mod1 (Δ : ℕ) (β : ℝ) (k d : ℕ) (st : NodeState)
    (incoming : Fin d → Bool) :
    (mdsProtocol Δ β).recv (4 * k + 1) d st incoming =
      let voted := st.voteSelf || anyTruePort incoming
      { st with
          inSet := st.inSet || voted
          dom := st.dom || voted
          votePort := none
          voteSelf := false } := by
  change (match (4 * k + 1) % 4 with
    | 0 => _
    | 1 =>
      let voted := st.voteSelf || anyTruePort incoming
      { st with
          inSet := st.inSet || voted
          dom := st.dom || voted
          votePort := none
          voteSelf := false }
    | 2 => _
    | _ => _) = _
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  rw [h1]
  rfl

/-- Round `4 * k + 2` send bit (Step 3). -/
theorem mdsProtocol_send_mod2 (Δ : ℕ) (β : ℝ) (k d : ℕ) (st : NodeState) (p : Fin d) :
    (mdsProtocol Δ β).send (4 * k + 2) d st p = st.inSet := by
  change (match (4 * k + 2) % 4 with
    | 0 => _
    | 1 => _
    | 2 => st.inSet
    | _ => _) = _
  have h1 : (4 * k + 2) % 4 = 2 := by omega
  rw [h1]
  rfl

/-- Round `4 * k + 2` state update (Step 3). -/
theorem mdsProtocol_recv_mod2 (Δ : ℕ) (β : ℝ) (k d : ℕ) (st : NodeState)
    (incoming : Fin d → Bool) :
    (mdsProtocol Δ β).recv (4 * k + 2) d st incoming =
      { st with dom := st.dom || anyTruePort incoming } := by
  change (match (4 * k + 2) % 4 with
    | 0 => _
    | 1 => _
    | 2 => { st with dom := st.dom || anyTruePort incoming }
    | _ => _) = _
  have h1 : (4 * k + 2) % 4 = 2 := by omega
  rw [h1]
  rfl

/-- Round `4 * k + 3` send bit (Step 4). -/
theorem mdsProtocol_send_mod3 (Δ : ℕ) (β : ℝ) (k d : ℕ) (st : NodeState) (p : Fin d) :
    (mdsProtocol Δ β).send (4 * k + 3) d st p = st.dom := by
  change (match (4 * k + 3) % 4 with
    | 0 => _
    | 1 => _
    | 2 => _
    | _ => st.dom) = _
  have h1 : (4 * k + 3) % 4 = 3 := by omega
  rw [h1]
  rfl

/-- Round `4 * k + 3` state update (Step 4). -/
theorem mdsProtocol_recv_mod3 (Δ : ℕ) (β : ℝ) (k d : ℕ) (st : NodeState)
    (incoming : Fin d → Bool) :
    (mdsProtocol Δ β).recv (4 * k + 3) d st incoming =
      { st with nbrDom := fun p ↦ if h : p < d then incoming ⟨p, h⟩ else false } := by
  change (match (4 * k + 3) % 4 with
    | 0 => _
    | 1 => _
    | 2 => _
    | _ => { st with nbrDom := fun p ↦ if h : p < d then incoming ⟨p, h⟩ else false }) = _
  have h1 : (4 * k + 3) % 4 = 3 := by omega
  rw [h1]
  rfl

/-- Output dominating set `S` produced by `mdsProtocol Δ β` after `numRounds Δ β` rounds on
a finite port-numbered graph `(G, N)`. -/
noncomputable def mdsOutput {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (N : PortNumbering G) (Δ : ℕ) (β : ℝ) : Finset V :=
  Finset.univ.filter fun u ↦ (mdsProtocol Δ β).run N (fun _ ↦ ()) (numRounds Δ β) u = true

/-- Membership characterization for `mdsOutput`. -/
theorem mem_mdsOutput {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {N : PortNumbering G} {Δ : ℕ} {β : ℝ} {u : V} :
    u ∈ mdsOutput G N Δ β ↔
      (mdsProtocol Δ β).run N (fun _ ↦ ()) (numRounds Δ β) u = true := by
  simp [mdsOutput]

/-- Number of iterations is at least `1` whenever `1 ≤ Δ` and `1 < β`. -/
theorem one_le_numIters {Δ : ℕ} {β : ℝ} (hΔ : 1 ≤ Δ) (hβ : 1 < β) :
    1 ≤ numIters Δ β := by
  have hlog : 0 < Real.logb β ((Δ : ℝ) + 1) := by
    apply Real.logb_pos hβ
    have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlog).ne'

/-- At the final iteration `ℓ = numIters Δ β`, the threshold satisfies `(Δ + 1) / β^ℓ ≤ 1`. -/
theorem threshold_numIters_le_one {Δ : ℕ} {β : ℝ} (hβ : 1 < β) :
    ((Δ : ℝ) + 1) / β ^ (numIters Δ β) ≤ 1 := by
  have hβpos : 0 < β := by linarith
  have hpow_pos : 0 < β ^ (numIters Δ β) := pow_pos hβpos _
  rw [div_le_one hpow_pos]
  have hΔpos : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  have hceil : Real.logb β ((Δ : ℝ) + 1) ≤ (numIters Δ β : ℝ) :=
    Nat.le_ceil _
  calc (Δ : ℝ) + 1
      = β ^ Real.logb β ((Δ : ℝ) + 1) := (Real.rpow_logb hβpos hβ.ne' hΔpos).symm
    _ ≤ β ^ (numIters Δ β : ℝ) := Real.rpow_le_rpow_of_exponent_le hβ.le hceil
    _ = β ^ (numIters Δ β) := Real.rpow_natCast β _

end ProtocolDefs

/-! ### Abstract iteration sequence and optimum-solution partition (Section 2.3) -/

section ResidualDefs

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- Residual degree `deg_S(u) = |N^+(u) \ N^+(S)|` relative to a partial solution `S`. -/
def residualDeg (S : Finset V) (u : V) : ℕ :=
  (closedNeighborFinset G u \ closedNeighborhood G S).card

/-- Formula for `residualDeg`. -/
theorem residualDeg_eq (S : Finset V) (u : V) :
    residualDeg G S u = (closedNeighborFinset G u \ closedNeighborhood G S).card := by
  rfl

/-- Whether vertex `u` meets the iteration-`i` candidacy threshold relative to `S`. -/
noncomputable def isCandidate (Δ : ℕ) (β : ℝ) (S : Finset V) (i : ℕ) (u : V) : Bool :=
  propToBool (((Δ : ℝ) + 1) / β ^ i ≤ (residualDeg G S u : ℝ))

/-- Characterization of `isCandidate = true`. -/
theorem isCandidate_eq_true {Δ : ℕ} {β : ℝ} {S : Finset V} {i : ℕ} {u : V} :
    isCandidate G Δ β S i u = true ↔ ((Δ : ℝ) + 1) / β ^ i ≤ (residualDeg G S u : ℝ) := by
  exact propToBool_eq_true _

/-- Deterministic vote `p_u ∈ Option V` cast by vertex `u` in iteration `i` given current
solution `S` and port numbering `N`. -/
noncomputable def vote (N : PortNumbering G) (Δ : ℕ) (β : ℝ) (S : Finset V) (i : ℕ)
    (u : V) : Option V :=
  if u ∈ closedNeighborhood G S then
    none
  else if isCandidate G Δ β S i u then
    some u
  else
    match firstTruePort (fun p : Fin (G.degree u) ↦
        isCandidate G Δ β S i ((N.port u).symm p).1) with
    | none => none
    | some p =>
      if h : p < G.degree u then some ((N.port u).symm ⟨p, h⟩).1 else none

/-- Already dominated nodes do not cast a vote. -/
theorem vote_of_mem_closedNeighborhood {N : PortNumbering G} {Δ : ℕ} {β : ℝ} {S : Finset V}
    {i : ℕ} {u : V} (hu : u ∈ closedNeighborhood G S) :
    vote G N Δ β S i u = none := by
  simp [vote, hu]

/-- An undominated candidate node votes for itself. -/
theorem vote_of_isCandidate {N : PortNumbering G} {Δ : ℕ} {β : ℝ} {S : Finset V}
    {i : ℕ} {u : V} (hu : u ∉ closedNeighborhood G S)
    (hcand : isCandidate G Δ β S i u = true) :
    vote G N Δ β S i u = some u := by
  simp [vote, hu, hcand]

/-- An undominated non-candidate node votes for the first candidate neighbor by port index. -/
theorem vote_of_not_isCandidate {N : PortNumbering G} {Δ : ℕ} {β : ℝ} {S : Finset V}
    {i : ℕ} {u : V} (hu : u ∉ closedNeighborhood G S)
    (hcand : isCandidate G Δ β S i u = false) :
    vote G N Δ β S i u =
      match firstTruePort (fun p : Fin (G.degree u) ↦
          isCandidate G Δ β S i ((N.port u).symm p).1) with
      | none => none
      | some p =>
        if h : p < G.degree u then some ((N.port u).symm ⟨p, h⟩).1 else none := by
  simp only [vote, hu, hcand, Bool.false_eq_true, ↓reduceIte]
  rfl

end ResidualDefs

section AbstractIter

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- Cumulative solution `S_0 ∪ ⋯ ∪ S_k` after `k` iterations (`iterSet 0 = ∅`). -/
noncomputable def iterSet (N : PortNumbering G) (Δ : ℕ) (β : ℝ) : ℕ → Finset V
  | 0 => ∅
  | k + 1 =>
    iterSet N Δ β k ∪
      Finset.univ.filter fun v ↦
        ∃ u : V, vote G N Δ β (iterSet N Δ β k) (k + 1) u = some v

/-- Vertices `S_i` added during iteration `i` (`addedSet 0 = ∅`). -/
noncomputable def addedSet (N : PortNumbering G) (Δ : ℕ) (β : ℝ) : ℕ → Finset V
  | 0 => ∅
  | k + 1 =>
    Finset.univ.filter fun v ↦
      ∃ u : V, vote G N Δ β (iterSet G N Δ β k) (k + 1) u = some v

/-- Newly dominated vertices `C_i = N^+(S_i) \ N^+(S_0 ∪ ⋯ ∪ S_{i-1})` (`C_0 = ∅`). -/
noncomputable def newlyDominated (N : PortNumbering G) (Δ : ℕ) (β : ℝ) : ℕ → Finset V
  | 0 => ∅
  | k + 1 =>
    closedNeighborhood G (addedSet G N Δ β (k + 1)) \
      closedNeighborhood G (iterSet G N Δ β k)

/-- Partition piece `D_i = D⋆ ∩ (N^+(C_i) \ N^+(C_0 ∪ ⋯ ∪ C_{i-1}))` of a dominating set
`D⋆` (Section 2.3). -/
noncomputable def optPart (N : PortNumbering G) (Δ : ℕ) (β : ℝ) (Dstar : Finset V)
    (i : ℕ) : Finset V :=
  Dstar.filter fun v ↦
    v ∈ closedNeighborhood G (newlyDominated G N Δ β i) ∧
      ∀ r < i, v ∉ closedNeighborhood G (newlyDominated G N Δ β r)

/-- Local part `D_i'` of `D_i`: nodes in `D_i` not dominating any node in `C_{i+1} ∪ ⋯ ∪ C_ℓ`. -/
noncomputable def optLocal (N : PortNumbering G) (Δ : ℕ) (β : ℝ) (Dstar : Finset V)
    (i : ℕ) : Finset V :=
  (optPart G N Δ β Dstar i).filter fun v ↦
    ∀ j ∈ Finset.Ioc i (numIters Δ β),
      v ∉ closedNeighborhood G (newlyDominated G N Δ β j)

/-- Cross-iteration part `D_i'' = D_i \ D_i'` of `D_i`. -/
noncomputable def optCross (N : PortNumbering G) (Δ : ℕ) (β : ℝ) (Dstar : Finset V)
    (i : ℕ) : Finset V :=
  optPart G N Δ β Dstar i \ optLocal G N Δ β Dstar i

/-- Union `D' = ⋃_{j=1}^ℓ D_j'`. -/
noncomputable def optLocalUnion (N : PortNumbering G) (Δ : ℕ) (β : ℝ)
    (Dstar : Finset V) : Finset V :=
  (Finset.Icc 1 (numIters Δ β)).biUnion (optLocal G N Δ β Dstar)

/-- Union `D'' = ⋃_{i=1}^ℓ D_i''`. -/
noncomputable def optCrossUnion (N : PortNumbering G) (Δ : ℕ) (β : ℝ)
    (Dstar : Finset V) : Finset V :=
  (Finset.Icc 1 (numIters Δ β)).biUnion (optCross G N Δ β Dstar)

/-- `iterSet` at step `0` is empty. -/
@[simp]
theorem iterSet_zero (N : PortNumbering G) (Δ : ℕ) (β : ℝ) :
    iterSet G N Δ β 0 = ∅ := by
  rfl

/-- `iterSet` recurrence in terms of `addedSet`. -/
theorem iterSet_succ (N : PortNumbering G) (Δ : ℕ) (β : ℝ) (k : ℕ) :
    iterSet G N Δ β (k + 1) = iterSet G N Δ β k ∪ addedSet G N Δ β (k + 1) := by
  rfl

/-- `addedSet` at step `0` is empty. -/
@[simp]
theorem addedSet_zero (N : PortNumbering G) (Δ : ℕ) (β : ℝ) :
    addedSet G N Δ β 0 = ∅ := by
  rfl

/-- Membership characterization for `addedSet (k + 1)`. -/
theorem mem_addedSet_succ {N : PortNumbering G} {Δ : ℕ} {β : ℝ} {k : ℕ} {v : V} :
    v ∈ addedSet G N Δ β (k + 1) ↔
      ∃ u : V, vote G N Δ β (iterSet G N Δ β k) (k + 1) u = some v := by
  simp [addedSet]

/-- `newlyDominated` at step `0` is empty. -/
@[simp]
theorem newlyDominated_zero (N : PortNumbering G) (Δ : ℕ) (β : ℝ) :
    newlyDominated G N Δ β 0 = ∅ := by
  rfl

/-- Formula for `newlyDominated (k + 1)`. -/
theorem newlyDominated_succ (N : PortNumbering G) (Δ : ℕ) (β : ℝ) (k : ℕ) :
    newlyDominated G N Δ β (k + 1) =
      closedNeighborhood G (addedSet G N Δ β (k + 1)) \
        closedNeighborhood G (iterSet G N Δ β k) := by
  rfl

/-- Membership characterization for `optPart`. -/
theorem mem_optPart {N : PortNumbering G} {Δ : ℕ} {β : ℝ} {Dstar : Finset V} {i : ℕ} {v : V} :
    v ∈ optPart G N Δ β Dstar i ↔
      v ∈ Dstar ∧
      v ∈ closedNeighborhood G (newlyDominated G N Δ β i) ∧
      ∀ r < i, v ∉ closedNeighborhood G (newlyDominated G N Δ β r) := by
  simp [optPart]

/-- Membership characterization for `optLocal`. -/
theorem mem_optLocal {N : PortNumbering G} {Δ : ℕ} {β : ℝ} {Dstar : Finset V} {i : ℕ} {v : V} :
    v ∈ optLocal G N Δ β Dstar i ↔
      v ∈ optPart G N Δ β Dstar i ∧
      ∀ j, i < j → j ≤ numIters Δ β →
        v ∉ closedNeighborhood G (newlyDominated G N Δ β j) := by
  simp [optLocal, Finset.mem_Ioc]

/-- `optLocal` is a subset of `optPart`. -/
theorem optLocal_subset_optPart (N : PortNumbering G) (Δ : ℕ) (β : ℝ)
    (Dstar : Finset V) (i : ℕ) :
    optLocal G N Δ β Dstar i ⊆ optPart G N Δ β Dstar i := by
  exact Finset.filter_subset _ _

/-- `optCross` equals `optPart \ optLocal`. -/
theorem optCross_eq_sdiff (N : PortNumbering G) (Δ : ℕ) (β : ℝ)
    (Dstar : Finset V) (i : ℕ) :
    optCross G N Δ β Dstar i = optPart G N Δ β Dstar i \ optLocal G N Δ β Dstar i := by
  rfl

/-- Membership characterization for `optCross`. -/
theorem mem_optCross {N : PortNumbering G} {Δ : ℕ} {β : ℝ} {Dstar : Finset V} {i : ℕ} {v : V} :
    v ∈ optCross G N Δ β Dstar i ↔
      v ∈ optPart G N Δ β Dstar i ∧
      ∃ j, i < j ∧ j ≤ numIters Δ β ∧
        v ∈ closedNeighborhood G (newlyDominated G N Δ β j) := by
  rw [optCross_eq_sdiff, Finset.mem_sdiff, mem_optLocal]
  constructor
  · intro ⟨hpart, hnot⟩
    refine ⟨hpart, ?_⟩
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hpart, hnone⟩
  · intro ⟨hpart, j, h1, h2, h3⟩
    exact ⟨hpart, fun ⟨_, hall⟩ ↦ hall j h1 h2 h3⟩

/-- Formula for `optLocalUnion`. -/
theorem optLocalUnion_eq (N : PortNumbering G) (Δ : ℕ) (β : ℝ) (Dstar : Finset V) :
    optLocalUnion G N Δ β Dstar =
      (Finset.Icc 1 (numIters Δ β)).biUnion (optLocal G N Δ β Dstar) := by
  rfl

/-- Formula for `optCrossUnion`. -/
theorem optCrossUnion_eq (N : PortNumbering G) (Δ : ℕ) (β : ℝ) (Dstar : Finset V) :
    optCrossUnion G N Δ β Dstar =
      (Finset.Icc 1 (numIters Δ β)).biUnion (optCross G N Δ β Dstar) := by
  rfl

end AbstractIter

end Papers.arxiv_2606_15411
