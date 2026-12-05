module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, Leeja R,
   "Hardness and Tractability of T_{h+1}-Free Edge Deletion", arXiv:2602.00644,
   https://arxiv.org/abs/2602.00644, DOI: https://doi.org/10.1016/j.tcs.2026.116312. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.ModularWidth
public import PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import PaperLib.Combinatorics.StructuralDecomposition.Twin

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for `T_{h+1}`-Free Edge Deletion

This module defines the `T_{h+1}`-Free Edge Deletion problem and its directed analogue
`T_{h+1}`-Free Arc Deletion, together with the structural graph parameters (Definitions 1–10),
source reduction problems (`Unary Bin Packing`, `Hitting Set`), the equivalence with excluding
all `(h + 1)`-vertex trees, the polynomial-time boundary characterizations at `h = 1` and `h = 2`,
and basic optimality properties of minimum deletion sets.

## Main definitions

* `Papers.arxiv_2602_00644.HasBoundedComponents`,
  `Papers.arxiv_2602_00644.IsTFreeEdgeDeletionSet`,
  `Papers.arxiv_2602_00644.HasTFreeEdgeDeletion`,
  `Papers.arxiv_2602_00644.minTFreeEdgeDeletion`,
  `Papers.arxiv_2602_00644.IsOptimalTFreeEdgeDeletionSet`
* `Papers.arxiv_2602_00644.IsFeedbackVertexSet`,
  `Papers.arxiv_2602_00644.feedbackVertexSetNum`,
  `Papers.arxiv_2602_00644.IsTwinEdge`, `Papers.arxiv_2602_00644.IsTwinCover`,
  `Papers.arxiv_2602_00644.twinCoverNumber`,
  `Papers.arxiv_2602_00644.IsPathForest`, `Papers.arxiv_2602_00644.IsStarForest`,
  `Papers.arxiv_2602_00644.DisjointUnionOf`
* `Papers.arxiv_2602_00644.UnaryBinPackingInstance`,
  `Papers.arxiv_2602_00644.UnaryBinPackingYes`,
  `Papers.arxiv_2602_00644.HittingSetInstance`, `Papers.arxiv_2602_00644.HasHittingSet`
* `Papers.arxiv_2602_00644.DigraphIsAcyclic`, `Papers.arxiv_2602_00644.deleteArcs`,
  `Papers.arxiv_2602_00644.reachableSet`, `Papers.arxiv_2602_00644.HasBoundedReachability`,
  `Papers.arxiv_2602_00644.IsTFreeArcDeletionSet`,
  `Papers.arxiv_2602_00644.HasTFreeArcDeletion`

## Main results

* `Papers.arxiv_2602_00644.hasBoundedComponents_iff_no_tree_copy`
* `Papers.arxiv_2602_00644.hasTFreeEdgeDeletion_one_iff`
* `Papers.arxiv_2602_00644.hasTFreeEdgeDeletion_two_iff_matching`
* `Papers.arxiv_2602_00644.IsOptimalTFreeEdgeDeletionSet.not_reachable_of_mem`
* `Papers.arxiv_2602_00644.clusterVertexDeletionNumber_le_twinCoverNumber`
-/

public section

namespace Papers.arxiv_2602_00644

open SimpleGraph Finset

section CoreProblem

variable {V W : Type*}

/-- Every connected component of `G` has cardinality at most `h`. -/
@[expose]
def HasBoundedComponents (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∀ C : G.ConnectedComponent, Nat.card C.supp ≤ h

/-- A finite edge set `F` is a feasible `T_{h+1}`-free edge deletion set for `(G, h)` if
`F ⊆ E(G)` and every connected component of `G \ F` has size at most `h`. -/
@[expose]
def IsTFreeEdgeDeletionSet (G : SimpleGraph V) (h : ℕ) (F : Finset (Sym2 V)) : Prop :=
  (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ HasBoundedComponents (G.deleteEdges (F : Set (Sym2 V))) h

/-- `(G, k, h)` is a yes-instance of `T_{h+1}`-Free Edge Deletion if there exists a feasible
deletion set `F ⊆ E(G)` of cardinality at most `k`. -/
@[expose]
def HasTFreeEdgeDeletion (G : SimpleGraph V) (k h : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), IsTFreeEdgeDeletionSet G h F ∧ F.card ≤ k

/-- Minimum cardinality of a feasible `T_{h+1}`-free edge deletion set for `(G, h)`. -/
@[expose]
noncomputable def minTFreeEdgeDeletion (G : SimpleGraph V) (h : ℕ) : ℕ :=
  sInf {k : ℕ | HasTFreeEdgeDeletion G k h}

/-- `F` is an optimal `T_{h+1}`-free edge deletion set if it is feasible and has minimum
cardinality among all feasible deletion sets. -/
@[expose]
def IsOptimalTFreeEdgeDeletionSet (G : SimpleGraph V) (h : ℕ) (F : Finset (Sym2 V)) : Prop :=
  IsTFreeEdgeDeletionSet G h F ∧ ∀ F' : Finset (Sym2 V), IsTFreeEdgeDeletionSet G h F' →
    F.card ≤ F'.card

/-- Component size bound restated in terms of `Fintype.card` of the component support. -/
theorem hasBoundedComponents_iff_card_filter [Fintype V]
    ⦃G : SimpleGraph V⦄ [DecidableRel G.Reachable] {h : ℕ} :
    HasBoundedComponents G h ↔
      ∀ v : V, (Finset.univ.filter fun w ↦ G.Reachable v w).card ≤ h := by
  classical
  constructor
  · intro hB v
    have hcard := hB (G.connectedComponentMk v)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    have heq : (Finset.univ.filter fun w ↦ G.Reachable v w) =
        Finset.univ.filter (fun w ↦ w ∈ (G.connectedComponentMk v).supp) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConnectedComponent.mem_supp_iff,
        ConnectedComponent.eq]
      exact ⟨Reachable.symm, Reachable.symm⟩
    rw [heq]
    exact hcard
  · intro hF C
    induction C using ConnectedComponent.ind with
    | _ v =>
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have heq : Finset.univ.filter (fun w ↦ w ∈ (G.connectedComponentMk v).supp) =
          Finset.univ.filter (fun w ↦ G.Reachable v w) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConnectedComponent.mem_supp_iff,
          ConnectedComponent.eq]
        exact ⟨Reachable.symm, Reachable.symm⟩
      rw [heq]
      exact hF v

/-- Subgraphs inherit `HasBoundedComponents`. -/
theorem HasBoundedComponents.anti [Finite V] {G H : SimpleGraph V} (hle : H ≤ G) {h : ℕ}
    (hG : HasBoundedComponents G h) : HasBoundedComponents H h := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [hasBoundedComponents_iff_card_filter] at hG ⊢
  intro v
  refine le_trans (Finset.card_le_card fun w hw ↦ ?_) (hG v)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact hw.mono hle

/-- Induced subgraphs inherit `HasBoundedComponents`. -/
theorem HasBoundedComponents.induce [Finite V] {G : SimpleGraph V} {h : ℕ}
    (hG : HasBoundedComponents G h) (S : Set V) : HasBoundedComponents (G.induce S) h := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype S := Fintype.ofFinite S
  rw [hasBoundedComponents_iff_card_filter] at hG ⊢
  intro v
  have hinj : Function.Injective (Subtype.val : S → V) := Subtype.val_injective
  have hle : (Finset.univ.filter fun w : S ↦ (G.induce S).Reachable v w).card ≤
      (Finset.univ.filter fun w : V ↦ G.Reachable v.1 w).card := by
    calc
      (Finset.univ.filter fun w : S ↦ (G.induce S).Reachable v w).card
        = ((Finset.univ.filter fun w : S ↦ (G.induce S).Reachable v w).image Subtype.val).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter fun w : V ↦ G.Reachable v.1 w).card := by
          refine Finset.card_le_card fun x hx ↦ ?_
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact hw.map (SimpleGraph.Embedding.induce S).toHom
  exact hle.trans (hG v.1)

private lemma hasBoundedComponents_of_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (f : G₁ ≃g G₂) {h : ℕ} (h₁ : HasBoundedComponents G₁ h) : HasBoundedComponents G₂ h := by
  intro C
  induction C using ConnectedComponent.ind with
  | _ w =>
    have hcard : Nat.card (G₂.connectedComponentMk w).supp =
        Nat.card (G₁.connectedComponentMk (f.symm w)).supp := by
      refine Nat.card_congr ⟨fun x ↦ ⟨f.symm x.1, ?_⟩, fun y ↦ ⟨f y.1, ?_⟩,
        fun x ↦ Subtype.ext (f.apply_symm_apply x.1),
        fun y ↦ Subtype.ext (f.symm_apply_apply y.1)⟩
      · have hx := x.2
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx ⊢
        exact hx.map f.symm.toHom
      · have hy := y.2
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hy ⊢
        simpa using hy.map f.toHom
    rw [hcard]
    exact h₁ _

/-- `HasBoundedComponents` is preserved by graph isomorphisms. -/
theorem Iso.hasBoundedComponents_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {h : ℕ} : HasBoundedComponents G h ↔ HasBoundedComponents H h :=
  ⟨hasBoundedComponents_of_iso e, hasBoundedComponents_of_iso e.symm⟩

private lemma hasTFreeEdgeDeletion_of_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (f : G₁ ≃g G₂) {k h : ℕ} (h₁ : HasTFreeEdgeDeletion G₁ k h) :
    HasTFreeEdgeDeletion G₂ k h := by
  classical
  obtain ⟨F, ⟨hFsub, hFbnd⟩, hFcard⟩ := h₁
  let F' : Finset (Sym2 B) := F.image (Sym2.map f)
  refine ⟨F', ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have heG := hFsub (Finset.mem_coe.mpr he₀)
    induction e₀ using Sym2.ind with
    | _ u v =>
      change G₂.Adj (f u) (f v)
      exact f.map_rel_iff.mpr heG
  · have eDel : G₁.deleteEdges (F : Set (Sym2 A)) ≃g G₂.deleteEdges (F' : Set (Sym2 B)) :=
      { toEquiv := f.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          simp only [deleteEdges_adj, Finset.mem_coe, F', Finset.mem_image]
          constructor
          · rintro ⟨hadj, hnot⟩
            refine ⟨f.map_rel_iff.mp hadj, fun hmem ↦ hnot ⟨s(a, b), hmem, rfl⟩⟩
          · rintro ⟨hadj, hnot⟩
            refine ⟨f.map_rel_iff.mpr hadj, ?_⟩
            rintro ⟨e₀, he₀, heq⟩
            have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
            have : e₀ = s(a, b) := hinj (by simpa using heq)
            exact hnot (this ▸ he₀) }
    exact (Iso.hasBoundedComponents_iff eDel).mp hFbnd
  · exact (Finset.card_image_le).trans hFcard

/-- `HasTFreeEdgeDeletion` is preserved by graph isomorphisms. -/
theorem Iso.hasTFreeEdgeDeletion_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k h : ℕ} : HasTFreeEdgeDeletion G k h ↔ HasTFreeEdgeDeletion H k h :=
  ⟨hasTFreeEdgeDeletion_of_iso e, hasTFreeEdgeDeletion_of_iso e.symm⟩

/-- Every edgeless graph has components of size `1`, hence `HasBoundedComponents ⊥ h` for
`1 ≤ h`. -/
theorem hasBoundedComponents_bot {h : ℕ} (hh : 1 ≤ h) :
    HasBoundedComponents (⊥ : SimpleGraph V) h := by
  intro C
  induction C using ConnectedComponent.ind with
  | _ v =>
    have hsub : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
      ext w
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
      constructor
      · intro hr
        obtain ⟨p⟩ := hr
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim hadj
      · rintro rfl; exact Reachable.refl _
    rw [hsub, Nat.card_eq_fintype_card]
    simpa using hh

/-- Deleting all edges is feasible whenever `1 ≤ h`. -/
theorem isTFreeEdgeDeletionSet_edgeFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {h : ℕ} (hh : 1 ≤ h) :
    IsTFreeEdgeDeletionSet G h G.edgeFinset := by
  refine ⟨by simp, ?_⟩
  have hbot : G.deleteEdges (G.edgeFinset : Set (Sym2 V)) = ⊥ := by
    ext u v; simp
  rw [hbot]
  exact hasBoundedComponents_bot hh

/-- Existence of an optimal deletion set whenever `1 ≤ h` on a finite graph. -/
theorem exists_isOptimalTFreeEdgeDeletionSet [Finite V] (G : SimpleGraph V) {h : ℕ} (hh : 1 ≤ h) :
    ∃ F : Finset (Sym2 V), IsOptimalTFreeEdgeDeletionSet G h F := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hne : {k : ℕ | HasTFreeEdgeDeletion G k h}.Nonempty :=
    ⟨G.edgeFinset.card, G.edgeFinset, isTFreeEdgeDeletionSet_edgeFinset hh, le_rfl⟩
  have hmem : minTFreeEdgeDeletion G h ∈ {k : ℕ | HasTFreeEdgeDeletion G k h} :=
    Nat.sInf_mem hne
  obtain ⟨F, hF, hFcard⟩ := hmem
  refine ⟨F, hF, fun F' hF' ↦ hFcard.trans (Nat.sInf_le ⟨F', hF', le_rfl⟩)⟩

/-- Any optimal deletion set has cardinality equal to `minTFreeEdgeDeletion`. -/
theorem IsOptimalTFreeEdgeDeletionSet.card_eq {G : SimpleGraph V} {h : ℕ}
    {F : Finset (Sym2 V)} (hF : IsOptimalTFreeEdgeDeletionSet G h F) :
    F.card = minTFreeEdgeDeletion G h := by
  refine le_antisymm ?_ (Nat.sInf_le ⟨F, hF.1, le_rfl⟩)
  have hne : {k : ℕ | HasTFreeEdgeDeletion G k h}.Nonempty := ⟨F.card, F, hF.1, le_rfl⟩
  obtain ⟨F', hF', hF'card⟩ := Nat.sInf_mem hne
  exact (hF.2 F' hF').trans hF'card

/-- `HasTFreeEdgeDeletion G k h` holds iff `minTFreeEdgeDeletion G h ≤ k` (when `1 ≤ h`). -/
theorem hasTFreeEdgeDeletion_iff_min_le [Finite V] {G : SimpleGraph V} {k h : ℕ} (hh : 1 ≤ h) :
    HasTFreeEdgeDeletion G k h ↔ minTFreeEdgeDeletion G h ≤ k := by
  constructor
  · intro hH; exact Nat.sInf_le hH
  · intro hle
    obtain ⟨F, hF⟩ := exists_isOptimalTFreeEdgeDeletionSet G hh
    exact ⟨F, hF.1, hF.card_eq.symm ▸ hle⟩

/-- Deleting an edge whose endpoints remain in the same connected component does not alter
connected components; hence no edge of an optimal deletion set joins vertices in the same
connected component of `G \ F`. -/
theorem IsOptimalTFreeEdgeDeletionSet.not_reachable_of_mem {G : SimpleGraph V} {h : ℕ}
    {F : Finset (Sym2 V)} (hF : IsOptimalTFreeEdgeDeletionSet G h F)
    {u v : V} (huv : s(u, v) ∈ F) :
    ¬ (G.deleteEdges (F : Set (Sym2 V))).Reachable u v := by
  classical
  intro hreach
  let F' : Finset (Sym2 V) := F.erase s(u, v)
  have hF'sub : (F' : Set (Sym2 V)) ⊆ G.edgeSet :=
    (Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hF.1.1
  have hreach_iff : ∀ a b : V,
      (G.deleteEdges (F' : Set (Sym2 V))).Reachable a b ↔
        (G.deleteEdges (F : Set (Sym2 V))).Reachable a b := by
    intro a b
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hxyD := deleteEdges_adj.mp hxy
        have hxy' : (G.deleteEdges (F : Set (Sym2 V))).Reachable x y := by
          by_cases hmem : s(x, y) ∈ F
          · have hxeq : s(x, y) = s(u, v) := by
              by_contra hne
              have : s(x, y) ∈ F' := Finset.mem_erase.mpr ⟨hne, hmem⟩
              exact hxyD.2 (Finset.mem_coe.mpr this)
            rcases Sym2.eq_iff.mp hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach
            · exact hreach.symm
          · exact Adj.reachable
              (deleteEdges_adj.mpr ⟨hxyD.1, fun hm ↦ hmem (Finset.mem_coe.mp hm)⟩)
        exact hxy'.trans ih
    · intro hr
      exact hr.mono (deleteEdges_anti (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
  have hF'bnd : HasBoundedComponents (G.deleteEdges (F' : Set (Sym2 V))) h := by
    intro C
    induction C using ConnectedComponent.ind with
    | _ a =>
      have hsupp : ((G.deleteEdges (F' : Set (Sym2 V))).connectedComponentMk a).supp =
          ((G.deleteEdges (F : Set (Sym2 V))).connectedComponentMk a).supp := by
        ext b
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
        exact hreach_iff b a
      rw [hsupp]
      exact hF.1.2 _
  have hle := hF.2 F' ⟨hF'sub, hF'bnd⟩
  have hlt : F'.card < F.card := Finset.card_erase_lt_of_mem huv
  omega

/-- Corollary: inside any optimal deletion set `F`, every edge of `G` whose endpoints lie in the
same component of `G \ F` is retained in `G \ F`. -/
theorem IsOptimalTFreeEdgeDeletionSet.adj_of_reachable {G : SimpleGraph V} {h : ℕ}
    {F : Finset (Sym2 V)} (hF : IsOptimalTFreeEdgeDeletionSet G h F)
    {u v : V} (hadj : G.Adj u v)
    (hr : (G.deleteEdges (F : Set (Sym2 V))).Reachable u v) :
    (G.deleteEdges (F : Set (Sym2 V))).Adj u v :=
  deleteEdges_adj.mpr ⟨hadj, fun hmem ↦ hF.not_reachable_of_mem (Finset.mem_coe.mp hmem) hr⟩

/-- Any connected subgraph of `G` with at least `m` vertices contains an embedded tree on `Fin m`
(for `1 ≤ m`). -/
private lemma exists_tree_copy_of_card_component [Finite V] {G : SimpleGraph V}
    {C : G.ConnectedComponent} {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ Nat.card C.supp) :
    ∃ (T : SimpleGraph (Fin m)), T.IsTree ∧ Nonempty (T.Copy G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Cfin : Finset V := Finset.univ.filter fun v ↦ v ∈ C.supp
  have hCcard : Cfin.card = Nat.card C.supp := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hCmem : ∀ v, v ∈ Cfin ↔ v ∈ C.supp := fun v ↦ by simp [Cfin]
  have aux : ∀ k : ℕ, 1 ≤ k → k ≤ Cfin.card →
      ∃ (S : Finset V) (T : SimpleGraph S),
        S ⊆ Cfin ∧ S.card = k ∧ T.IsTree ∧ ∀ a b : S, T.Adj a b → G.Adj a.1 b.1 := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hk
      cases k with
      | zero =>
        have hne : Cfin.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v₀, hv₀⟩ := hne
        refine ⟨{v₀}, ⊥, Finset.singleton_subset_iff.mpr hv₀, Finset.card_singleton v₀, ?_, ?_⟩
        · refine ⟨⟨fun a b ↦ ?_⟩, isAcyclic_bot⟩
          have hab : a = b := Subtype.ext (by
            have ha := Finset.mem_singleton.mp a.2
            have hb := Finset.mem_singleton.mp b.2
            exact ha.trans hb.symm)
          subst hab; exact Reachable.refl a
        · intro a b hab; exact False.elim hab
      | succ k' =>
        obtain ⟨S, T, hSsub, hScard, hTtree, hTle⟩ := ih (by omega) (by omega)
        have hSlt : S.card < Cfin.card := by omega
        have hex_out : ∃ y ∈ Cfin, y ∉ S := by
          by_contra hall; push Not at hall
          have := Finset.card_le_card (fun y hy ↦ hall y hy)
          omega
        obtain ⟨y₀, hy₀C, hy₀S⟩ := hex_out
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x₀, hx₀S⟩ := hSne
        have hreach : G.Reachable x₀ y₀ := by
          have hxC : x₀ ∈ C.supp := (hCmem x₀).mp (hSsub hx₀S)
          have hyC : y₀ ∈ C.supp := (hCmem y₀).mp hy₀C
          rw [ConnectedComponent.mem_supp_iff] at hxC hyC
          exact ConnectedComponent.exact (hxC.trans hyC.symm)
        obtain ⟨p⟩ := hreach
        have hex_edge : ∃ x ∈ S, ∃ y ∈ Cfin, y ∉ S ∧ G.Adj x y := by
          have walk_exit : ∀ {u v : V} (w : G.Walk u v), u ∈ S → v ∉ S → v ∈ Cfin →
              ∃ a ∈ S, ∃ b ∈ Cfin, b ∉ S ∧ G.Adj a b := by
            intro u v w
            induction w with
            | nil => intro hu hv; exact (hv hu).elim
            | @cons a b c hab rest ihw =>
              intro ha hc hcC
              by_cases hb : b ∈ S
              · exact ihw hb hc hcC
              · have hbC : b ∈ Cfin := by
                  rw [hCmem, ConnectedComponent.mem_supp_iff]
                  have haC := (hCmem a).mp (hSsub ha)
                  rw [ConnectedComponent.mem_supp_iff] at haC
                  rw [← haC, ConnectedComponent.eq]
                  exact hab.symm.reachable
                exact ⟨a, ha, b, hbC, hb, hab⟩
          exact walk_exit p hx₀S hy₀S hy₀C
        obtain ⟨x, hxS, y, hyC, hyS, hxy⟩ := hex_edge
        let S' : Finset V := insert y S
        let T' : SimpleGraph S' :=
          { Adj := fun a b ↦
              (∃ (ha : a.1 ∈ S) (hb : b.1 ∈ S), T.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
              (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)
            symm := ⟨fun a b h ↦ by
              rcases h with ⟨ha, hb, hT⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact .inl ⟨hb, ha, hT.symm⟩
              · exact .inr (.inr ⟨h2, h1⟩)
              · exact .inr (.inl ⟨h2, h1⟩)⟩
            loopless := ⟨fun a h ↦ by
              rcases h with ⟨ha, _, hT⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact T.loopless.irrefl ⟨a.1, ha⟩ hT
              · exact hyS (h2 ▸ h1 ▸ hxS)
              · exact hyS (h1 ▸ h2 ▸ hxS)⟩ }
        have hS'sub : S' ⊆ Cfin := Finset.insert_subset_iff.mpr ⟨hyC, hSsub⟩
        have hS'card : S'.card = k' + 1 + 1 := by
          rw [Finset.card_insert_of_notMem hyS, hScard]
        have hT'le : ∀ a b : S', T'.Adj a b → G.Adj a.1 b.1 := by
          intro a b hab
          rcases hab with ⟨ha, hb, hT⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hTle ⟨a.1, ha⟩ ⟨b.1, hb⟩ hT
          · exact h1 ▸ h2 ▸ hxy
          · exact h1 ▸ h2 ▸ hxy.symm
        have hT'conn : T'.Connected := by
          have : Nonempty S' := ⟨⟨y, Finset.mem_insert_self y S⟩⟩
          refine ⟨fun a b ↦ ?_⟩
          have liftT : ∀ u v : S, T'.Reachable ⟨u.1, Finset.mem_insert_of_mem u.2⟩
              ⟨v.1, Finset.mem_insert_of_mem v.2⟩ := fun u v ↦ by
            obtain ⟨q⟩ := hTtree.1.preconnected u v
            induction q with
            | nil => exact Reachable.refl _
            | @cons p₁ p₂ p₃ hp _ ihq =>
              have hadj' : T'.Adj ⟨p₁.1, Finset.mem_insert_of_mem p₁.2⟩
                  ⟨p₂.1, Finset.mem_insert_of_mem p₂.2⟩ := Or.inl ⟨p₁.2, p₂.2, hp⟩
              exact hadj'.reachable.trans ihq
          have toX : ∀ u : S', T'.Reachable u ⟨x, Finset.mem_insert_of_mem hxS⟩ := fun u ↦ by
            rcases Finset.mem_insert.mp u.2 with huy | huS
            · have hadj' : T'.Adj u ⟨x, Finset.mem_insert_of_mem hxS⟩ :=
                Or.inr (Or.inr ⟨huy, rfl⟩)
              exact hadj'.reachable
            · exact liftT ⟨u.1, huS⟩ ⟨x, hxS⟩
          exact (toX a).trans (toX b).symm
        have hT'acyc : T'.IsAcyclic := by
          intro v c hc
          have hnot_y_deg : ∀ u : S', T'.Adj ⟨y, Finset.mem_insert_self y S⟩ u →
              u = ⟨x, Finset.mem_insert_of_mem hxS⟩ := by
            intro u hu
            rcases hu with ⟨hy, _, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (hyS hy).elim
            · dsimp at h1; rw [h1] at hyS; exact (hyS hxS).elim
            · exact Subtype.ext h2
          by_cases hy_mem : ⟨y, Finset.mem_insert_self y S⟩ ∈ c.support
          · have hrot := hc.rotate hy_mem
            set c' := c.rotate ⟨y, Finset.mem_insert_self y S⟩ hy_mem
            cases hc' : c' with
            | nil =>
              have hlen := hrot.three_le_length
              rw [hc'] at hlen; simp at hlen
            | @cons a b d hab rest =>
              have hb : b = ⟨x, Finset.mem_insert_of_mem hxS⟩ := hnot_y_deg b hab
              have hlast : T'.Adj (rest.penultimate) ⟨y, Finset.mem_insert_self y S⟩ := by
                have hne : ¬ rest.Nil := by
                  intro hnil
                  cases rest with
                  | nil => exact T'.ne_of_adj hab rfl
                  | cons _ _ => exact Walk.not_nil_cons hnil
                exact rest.adj_penultimate hne
              have hpen : rest.penultimate = ⟨x, Finset.mem_insert_of_mem hxS⟩ :=
                hnot_y_deg _ hlast.symm
              have hnodup := hrot.support_nodup
              rw [hc'] at hnodup
              cases rest with
              | nil => exact T'.ne_of_adj hab rfl
              | @cons _ b₂ _ hb₁₂ rest₂ =>
                cases rest₂ with
                | nil =>
                  have hlen := hrot.three_le_length
                  rw [hc'] at hlen; simp at hlen
                | @cons _ b₄ _ hb₃₄ rest₃ =>
                  have hpen_mem : (Walk.cons hb₁₂ (Walk.cons hb₃₄ rest₃)).penultimate ∈
                      (Walk.cons hb₃₄ rest₃).support := by
                    change (Walk.cons hb₃₄ rest₃).getVert rest₃.length ∈
                      (Walk.cons hb₃₄ rest₃).support
                    exact Walk.getVert_mem_support _ _
                  have hpen_in_tail : b ∈ (Walk.cons hb₃₄ rest₃).support := by
                    rw [hb, ← hpen]; exact hpen_mem
                  have hsupp :
                      (Walk.cons hab (Walk.cons hb₁₂ (Walk.cons hb₃₄ rest₃))).support.tail =
                        b :: b₂ :: (Walk.cons hb₃₄ rest₃).support.tail := rfl
                  have hmem_tail : b ∈ (b₂ :: (Walk.cons hb₃₄ rest₃).support.tail) := by
                    exact hpen_in_tail
                  rw [hsupp, List.nodup_cons] at hnodup
                  exact hnodup.1 hmem_tail
          · have hsubS : ∀ w ∈ c.support, w.1 ∈ S := fun w hw ↦ by
              rcases Finset.mem_insert.mp w.2 with hwy | hwS
              · have hwy' : w = ⟨y, Finset.mem_insert_self y S⟩ := Subtype.ext hwy
                exact (hy_mem (hwy' ▸ hw)).elim
              · exact hwS
            have liftBack : ∀ {a b : S'} (w : T'.Walk a b),
                (∀ u ∈ w.support, u.1 ∈ S) →
                ∃ (ha : a.1 ∈ S) (hb : b.1 ∈ S) (w₀ : T.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩),
                  w₀.length = w.length ∧ w₀.support.map (fun u : S ↦ u.1) =
                    w.support.map (fun u : S' ↦ u.1) ∧
                  w₀.edges.map (Sym2.map (fun u : S ↦ u.1)) =
                    w.edges.map (Sym2.map (fun u : S' ↦ u.1)) := by
              intro a b w
              induction w with
              | @nil u =>
                intro hw
                have hu : u.1 ∈ S := hw u (by simp)
                exact ⟨hu, hu, .nil, rfl, rfl, rfl⟩
              | @cons p q r hpq rest ihw =>
                intro hw
                have hp : p.1 ∈ S := hw p (by simp)
                have hrest : ∀ u ∈ rest.support, u.1 ∈ S := fun u hu ↦
                  hw u (List.mem_cons_of_mem p hu)
                obtain ⟨hq, hr, w₀, hlen, hsupp, hedges⟩ := ihw hrest
                have hpqT : T.Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
                  rcases hpq with ⟨_, _, hT⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hT
                  · exact (hyS (h2 ▸ hq)).elim
                  · exact (hyS (h1 ▸ hp)).elim
                refine ⟨hp, hr, .cons hpqT w₀, by simp [hlen], by simp [hsupp], by simp [hedges]⟩
            obtain ⟨hv, _, c₀, hlen, hsupp, hedges⟩ := liftBack c hsubS
            have hc₀_cyc : c₀.IsCycle := by
              rw [Walk.isCycle_def]
              refine ⟨⟨?_⟩, ?_, ?_⟩
              · have hne := hc.edges_nodup
                have : (c₀.edges.map (Sym2.map (fun u : S ↦ u.1))).Nodup := by
                  rw [hedges]; exact hne.map (Sym2.map.injective Subtype.val_injective)
                exact this.of_map _
              · intro hnil
                have hlen0 : c₀.length = 0 := by rw [hnil]; rfl
                have hpos := hc.three_le_length
                omega
              · have hnd := hc.support_nodup
                have htail : c₀.support.tail.map (fun u : S ↦ u.1) =
                    c.support.tail.map (fun u : S' ↦ u.1) := by
                  rw [List.map_tail, hsupp, ← List.map_tail]
                have : (c₀.support.tail.map (fun u : S ↦ u.1)).Nodup := by
                  rw [htail]; exact hnd.map Subtype.val_injective
                exact this.of_map _
            exact hTtree.isAcyclic c₀ hc₀_cyc
        exact ⟨S', T', hS'sub, hS'card, ⟨hT'conn, hT'acyc⟩, hT'le⟩
  obtain ⟨S, T, _, hScard, hTtree, hTle⟩ := aux m hm1 (hCcard ▸ hm)
  have e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let Tfin : SimpleGraph (Fin m) := T.comap e
  have isoT : Tfin ≃g T :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  refine ⟨Tfin, ?_, ⟨⟨⟨fun i ↦ (e i).1, fun {a b} hab ↦ hTle (e a) (e b) hab⟩,
    Subtype.val_injective.comp e.injective⟩⟩⟩
  exact ⟨isoT.connected_iff.mpr hTtree.1, isoT.isAcyclic_iff.mpr hTtree.2⟩

/-- Section 1 equivalence: a finite simple graph `G` has every connected component of size at most
`h` if and only if `G` excludes every tree on `h + 1` vertices as a subgraph (`T_{h+1}`-free). -/
theorem hasBoundedComponents_iff_no_tree_copy [Finite V] {G : SimpleGraph V} {h : ℕ} :
    HasBoundedComponents G h ↔
      ∀ (T : SimpleGraph (Fin (h + 1))), T.IsTree → IsEmpty (T.Copy G) := by
  constructor
  · intro hB T hT
    refine ⟨fun f ↦ ?_⟩
    let C := G.connectedComponentMk (f 0)
    have hsub : ∀ i : Fin (h + 1), f i ∈ C.supp := fun i ↦ by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact (hT.1.preconnected i 0).map f.toHom
    have hinj : Function.Injective (fun i : Fin (h + 1) ↦ (⟨f i, hsub i⟩ : C.supp)) :=
      fun i j hij ↦ f.injective (Subtype.mk.inj hij)
    have hcard : h + 1 ≤ Nat.card C.supp := by
      have := Nat.card_le_card_of_injective _ hinj
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using this
    have := hB C
    omega
  · intro hno C
    by_contra hgt
    push Not at hgt
    obtain ⟨T, hT, ⟨f⟩⟩ := exists_tree_copy_of_card_component (Nat.succ_pos h) hgt
    exact (hno T hT).false f

/-- Section 1 polynomial-time boundary (`h = 1`): `(G, k, 1)` is a yes-instance iff all edges of
`G` can be deleted, i.e., `|E(G)| ≤ k`. -/
theorem hasTFreeEdgeDeletion_one_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} :
    HasTFreeEdgeDeletion G k 1 ↔ G.edgeFinset.card ≤ k := by
  classical
  constructor
  · rintro ⟨F, ⟨_, hFbnd⟩, hFcard⟩
    have hsub : G.edgeFinset ⊆ F := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := mem_edgeFinset.mp he
        by_contra hnot
        have hdel : (G.deleteEdges (F : Set (Sym2 V))).Adj u v :=
          deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hnot (Finset.mem_coe.mp hm)⟩
        have hle := (hasBoundedComponents_iff_card_filter.mp hFbnd) u
        have htwo : ({u, v} : Finset V) ⊆
            Finset.univ.filter (fun w ↦ (G.deleteEdges (F : Set (Sym2 V))).Reachable u w) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hw with rfl | rfl
          · exact Reachable.refl _
          · exact hdel.reachable
        have hcard2 : 2 ≤ ({u, v} : Finset V).card := by
          rw [Finset.card_pair hadj.ne]
        have := (Finset.card_le_card htwo).trans hle
        omega
    exact (Finset.card_le_card hsub).trans hFcard
  · intro hle
    exact ⟨G.edgeFinset, isTFreeEdgeDeletionSet_edgeFinset le_rfl, hle⟩

/-- An edge set `M` is a matching in `G` if `M ⊆ E(G)` and distinct edges of `M` are vertex
disjoint. -/
@[expose]
def IsEdgeMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (M : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

/-- Section 1 polynomial-time boundary (`h = 2`): `(G, k, 2)` is a yes-instance iff `G` admits a
matching `M` with `|E(G)| - |M| ≤ k`. -/
theorem hasTFreeEdgeDeletion_two_iff_matching [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} :
    HasTFreeEdgeDeletion G k 2 ↔
      ∃ M : Finset (Sym2 V), IsEdgeMatching G M ∧ G.edgeFinset.card - M.card ≤ k := by
  classical
  constructor
  · rintro ⟨F, ⟨hFsub, hFbnd⟩, hFcard⟩
    let M : Finset (Sym2 V) := G.edgeFinset \ F
    have hMsub : (M : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      exact mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).1
    have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂) := by
      intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have h1 := Finset.mem_sdiff.mp he₁
          have h2 := Finset.mem_sdiff.mp he₂
          have hadj1 : (G.deleteEdges (F : Set (Sym2 V))).Adj a₁ b₁ :=
            deleteEdges_adj.mpr ⟨mem_edgeFinset.mp h1.1, fun hm ↦ h1.2 (Finset.mem_coe.mp hm)⟩
          have hadj2 : (G.deleteEdges (F : Set (Sym2 V))).Adj a₂ b₂ :=
            deleteEdges_adj.mpr ⟨mem_edgeFinset.mp h2.1, fun hm ↦ h2.2 (Finset.mem_coe.mp hm)⟩
          have exists_other : ∀ {x y : V}, (G.deleteEdges (F : Set (Sym2 V))).Adj x y →
              v ∈ s(x, y) → ∃ u, u ≠ v ∧ s(x, y) = s(v, u) ∧
                (G.deleteEdges (F : Set (Sym2 V))).Adj v u := by
            intro x y hadj hv
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact ⟨y, hadj.ne.symm, rfl, hadj⟩
            · exact ⟨x, hadj.ne, Sym2.eq_swap, hadj.symm⟩
          obtain ⟨u₁, hu₁v, he₁eq, hadj₁'⟩ := exists_other hadj1 hv₁
          obtain ⟨u₂, hu₂v, he₂eq, hadj₂'⟩ := exists_other hadj2 hv₂
          have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hne (by rw [he₁eq, he₂eq, h])
          have h3 : ({v, u₁, u₂} : Finset V) ⊆
              Finset.univ.filter (fun w ↦ (G.deleteEdges (F : Set (Sym2 V))).Reachable v w) := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hw with rfl | rfl | rfl
            · exact Reachable.refl _
            · exact hadj₁'.reachable
            · exact hadj₂'.reachable
          have hcard3 : ({v, u₁, u₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hu₁v.symm, hu₂v.symm]),
              Finset.card_pair hu₁₂]
          have hle := (Finset.card_le_card h3).trans
            ((hasBoundedComponents_iff_card_filter.mp hFbnd) v)
          omega
    refine ⟨M, ⟨hMsub, hMmatch⟩, ?_⟩
    have hFsubE : F ⊆ G.edgeFinset := fun e he ↦ mem_edgeFinset.mpr (hFsub (Finset.mem_coe.mpr he))
    have hcardM : M.card = G.edgeFinset.card - F.card := Finset.card_sdiff_of_subset hFsubE
    have hFleE : F.card ≤ G.edgeFinset.card := Finset.card_le_card hFsubE
    omega
  · rintro ⟨M, ⟨hMsub, hMmatch⟩, hMcard⟩
    let F : Finset (Sym2 V) := G.edgeFinset \ M
    have hMsubE : M ⊆ G.edgeFinset := fun e he ↦ mem_edgeFinset.mpr (hMsub (Finset.mem_coe.mpr he))
    have hFsub : (F : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      exact mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).1
    have hFcard : F.card = G.edgeFinset.card - M.card := Finset.card_sdiff_of_subset hMsubE
    refine ⟨F, ⟨hFsub, ?_⟩, hFcard ▸ hMcard⟩
    rw [hasBoundedComponents_iff_card_filter]
    intro v
    have adj_iff_M : ∀ a b : V, (G.deleteEdges (F : Set (Sym2 V))).Adj a b ↔ s(a, b) ∈ M := by
      intro a b
      simp only [deleteEdges_adj, Finset.mem_coe, F, Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet]
      constructor
      · rintro ⟨hab, hnot⟩
        by_contra hnotM
        exact hnot ⟨hab, hnotM⟩
      · intro hmem
        exact ⟨hMsub (Finset.mem_coe.mpr hmem), fun h ↦ h.2 hmem⟩
    have deg_le_one : ∀ a b₁ b₂ : V, s(a, b₁) ∈ M → s(a, b₂) ∈ M → b₁ = b₂ := by
      intro a b₁ b₂ h1 h2
      by_contra hne
      have hene : s(a, b₁) ≠ s(a, b₂) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1', h2'⟩
        · exact hne h
        · have hadj1 : G.Adj a b₁ := hMsub (Finset.mem_coe.mpr h1)
          exact G.ne_of_adj hadj1 h2'.symm
      exact hMmatch _ h1 _ h2 hene a ⟨Sym2.mem_mk_left a b₁, Sym2.mem_mk_left a b₂⟩
    by_cases hex : ∃ u : V, s(v, u) ∈ M
    · obtain ⟨u, huv⟩ := hex
      have hsub : (Finset.univ.filter fun w ↦ (G.deleteEdges (F : Set (Sym2 V))).Reachable v w) ⊆
          {v, u} := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨p⟩ := hw
        have walk_mem : ∀ {a b : V} (q : (G.deleteEdges (F : Set (Sym2 V))).Walk a b),
            (a = v ∨ a = u) → (b = v ∨ b = u) := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons x y z hxy _ ihq =>
            intro hx
            have hxyM : s(x, y) ∈ M := (adj_iff_M x y).mp hxy
            apply ihq
            rcases hx with rfl | rfl
            · exact .inr (deg_le_one x y u hxyM huv)
            · have huv' : s(x, v) ∈ M := Sym2.eq_swap ▸ huv
              exact .inl (deg_le_one x y v hxyM huv')
        simpa using walk_mem p (.inl rfl)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · push Not at hex
      have hsub : (Finset.univ.filter fun w ↦ (G.deleteEdges (F : Set (Sym2 V))).Reachable v w) ⊆
          {v} := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨p⟩ := hw
        cases p with
        | nil => simp
        | @cons _ b _ hvb _ => exact (hex b ((adj_iff_M _ b).mp hvb)).elim
      have hle2 : ({v} : Finset V).card ≤ 2 := by simp
      exact (Finset.card_le_card hsub).trans hle2

end CoreProblem

section StructuralParameters

variable {V : Type*}

/-- A simple graph is a *cluster graph* (`P₃`-free / disjoint union of cliques) if adjacency is
transitive on distinct vertices. -/
@[expose]
def IsClusterGraph {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ ⦃a b c : W⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c

/-- A vertex subset `S` is a *modulator* of `G` into a graph class `ℋ` if `G[V \ S]` belongs to
`ℋ`. -/
@[expose]
def IsModulator (ℋ : ∀ {W : Type}, SimpleGraph W → Prop) {V : Type}
    (G : SimpleGraph V) (S : Set V) : Prop :=
  ℋ (G.induce Sᶜ)

/-- Minimum cardinality of a finite modulator of `G` into a graph class `ℋ`. -/
@[expose]
noncomputable def distanceToClass (ℋ : ∀ {W : Type}, SimpleGraph W → Prop) {V : Type}
    (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsModulator ℋ G (S : Set V) ∧ S.card = k}

/-- Any finite modulator `S` bounds `distanceToClass ℋ G ≤ S.ncard`. -/
theorem IsModulator.distanceToClass_le {ℋ : ∀ {W : Type}, SimpleGraph W → Prop} {V : Type}
    {G : SimpleGraph V} {S : Set V} (hS : IsModulator ℋ G S) (hfin : S.Finite) :
    distanceToClass ℋ G ≤ S.ncard := by
  have hmem : hfin.toFinset.card ∈
      {k : ℕ | ∃ T : Finset V, IsModulator ℋ G (T : Set V) ∧ T.card = k} :=
    ⟨hfin.toFinset, by simpa [Set.Finite.coe_toFinset] using hS, rfl⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact Nat.sInf_le hmem

/-- Definition 10: the *cluster vertex deletion number* `cvd(G)`. -/
@[expose]
noncomputable def clusterVertexDeletionNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  distanceToClass IsClusterGraph G

/-- Definition 2: a vertex set `S` is a *feedback vertex set* of `G` if `G \ S` is acyclic. -/
@[expose]
def IsFeedbackVertexSet (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce Sᶜ).IsAcyclic

/-- Definition 2: the *feedback vertex set number* `fvs(G)`. -/
@[expose]
noncomputable def feedbackVertexSetNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsFeedbackVertexSet G (S : Set V) ∧ S.card = k}

/-- Ancestor relation in a rooted forest given by a parent map `parent : V → Option V`. -/
@[expose]
def IsParentAncestor {W : Type*} (parent : W → Option W) (u v : W) : Prop :=
  Relation.ReflTransGen (fun a b ↦ parent b = some a) u v

/-- Closure graph of a rooted forest given by `parent : W → Option W`: two distinct vertices are
adjacent iff one is an ancestor of the other. -/
@[expose]
def rootedForestClosure {W : Type*} (parent : W → Option W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ (IsParentAncestor parent u v ∨ IsParentAncestor parent v u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definition 3: `G` has treedepth at most `d` if there exists a rooted forest `parent` with
vertex depth function `dep : V → ℕ` bounded by `d` whose closure contains `G` as a subgraph. -/
@[expose]
def HasTreedepthLe {W : Type*} (G : SimpleGraph W) (d : ℕ) : Prop :=
  ∃ (parent : W → Option W) (dep : W → ℕ),
    (∀ v : W, match parent v with | none => dep v = 1 | some u => dep v = dep u + 1) ∧
    (∀ v : W, dep v ≤ d) ∧
    G ≤ rootedForestClosure parent

/-- Definition 3: the *treedepth* `td(G)` of a graph `G`. -/
@[expose]
noncomputable def treedepth {W : Type*} (G : SimpleGraph W) : ℕ :=
  sInf {d : ℕ | HasTreedepthLe G d}

/-- `HasTreedepthLe G d` implies `treedepth G ≤ d`. -/
theorem HasTreedepthLe.treedepth_le {W : Type*} {G : SimpleGraph W} {d : ℕ}
    (h : HasTreedepthLe G d) : treedepth G ≤ d :=
  Nat.sInf_le h

private lemma hasTreedepthLe_of_iso {X Y : Type*} {G₁ : SimpleGraph X} {G₂ : SimpleGraph Y}
    (f : G₁ ≃g G₂) {d : ℕ} (h : HasTreedepthLe G₁ d) : HasTreedepthLe G₂ d := by
  obtain ⟨p, dep, hdep, hbnd, hle⟩ := h
  refine ⟨fun y ↦ (p (f.symm y)).map f, fun y ↦ dep (f.symm y), fun y ↦ ?_,
    fun y ↦ hbnd (f.symm y), fun y₁ y₂ hadj ↦ ?_⟩
  · dsimp only
    cases hp : p (f.symm y) with
    | none =>
      simp only [Option.map_none]
      have := hdep (f.symm y); rw [hp] at this; exact this
    | some u =>
      simp only [Option.map_some, RelIso.symm_apply_apply]
      have := hdep (f.symm y); rw [hp] at this; exact this
  · have hadj₁ : G₁.Adj (f.symm y₁) (f.symm y₂) := f.symm.map_rel_iff.mpr hadj
    obtain ⟨hne, hanc⟩ := hle hadj₁
    refine ⟨fun h ↦ hne (by rw [h]), ?_⟩
    have lift : ∀ {a b : X}, IsParentAncestor p a b →
        IsParentAncestor (fun y ↦ (p (f.symm y)).map f) (f a) (f b) := by
      intro a b hr
      induction hr with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        dsimp only
        rw [RelIso.symm_apply_apply, hstep]
        rfl
    rcases hanc with h1 | h2
    · exact .inl (by simpa using lift h1)
    · exact .inr (by simpa using lift h2)

/-- `HasTreedepthLe` is invariant under graph isomorphism. -/
theorem Iso.hasTreedepthLe_iff {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (e : G ≃g H) {d : ℕ} : HasTreedepthLe G d ↔ HasTreedepthLe H d :=
  ⟨hasTreedepthLe_of_iso e, hasTreedepthLe_of_iso e.symm⟩

/-- Adding a finite vertex set `S` increases treedepth by at most `|S|`. -/
theorem hasTreedepthLe_add_card_of_induce_compl {G : SimpleGraph V}
    (S : Finset V) {d : ℕ} (h : HasTreedepthLe (G.induce (S : Set V)ᶜ) d) :
    HasTreedepthLe G (d + S.card) := by
  classical
  obtain ⟨p, dep, hdep, hbnd, hle⟩ := h
  by_cases hS : S.card = 0
  · have hSe : (S : Set V) = ∅ := by
      rw [Finset.card_eq_zero.mp hS]; simp
    let e : G.induce (S : Set V)ᶜ ≃g G :=
      { toFun := fun x ↦ x.1
        invFun := fun x ↦ ⟨x, by rw [hSe]; exact Set.notMem_empty x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [hS, add_zero]
    exact (Iso.hasTreedepthLe_iff e).mp ⟨p, dep, hdep, hbnd, hle⟩
  · have hpos : 0 < S.card := Nat.pos_of_ne_zero hS
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let lastS : V := (eS ⟨S.card - 1, Nat.sub_lt hpos zero_lt_one⟩).1
    let parent' : V → Option V := fun v ↦
      if hv : v ∈ S then
        let idx := eS.symm ⟨v, hv⟩
        if h0 : idx.val = 0 then none
        else some (eS ⟨idx.val - 1, by omega⟩).1
      else
        match p ⟨v, hv⟩ with
        | none => some lastS
        | some u => some u.1
    let dep' : V → ℕ := fun v ↦
      if hv : v ∈ S then (eS.symm ⟨v, hv⟩).val + 1
      else dep ⟨v, hv⟩ + S.card
    have hdep' : ∀ v : V, match parent' v with
        | none => dep' v = 1
        | some u => dep' v = dep' u + 1 := by
      intro v
      by_cases hv : v ∈ S
      · simp only [parent', dep', hv, ↓reduceDIte]
        by_cases h0 : (eS.symm ⟨v, hv⟩).val = 0
        · simp [h0]
        · simp only [h0, ↓reduceDIte]
          have hmem : (eS ⟨(eS.symm ⟨v, hv⟩).val - 1, by omega⟩).1 ∈ S := (eS _).2
          simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          omega
      · simp only [parent', dep', hv, ↓reduceDIte]
        have hv' := hdep ⟨v, hv⟩
        cases hp : p ⟨v, hv⟩ with
        | none =>
          rw [hp] at hv'
          have hlast_mem : lastS ∈ S := (eS ⟨S.card - 1, Nat.sub_lt hpos zero_lt_one⟩).2
          simp only [hlast_mem, ↓reduceDIte, lastS, Subtype.coe_eta, Equiv.symm_apply_apply]
          omega
        | some u =>
          rw [hp] at hv'
          have hu : u.1 ∉ S := u.2
          simp only [hu, ↓reduceDIte, Subtype.coe_eta]
          omega
    have hbnd' : ∀ v : V, dep' v ≤ d + S.card := by
      intro v
      by_cases hv : v ∈ S
      · simp only [dep', hv, ↓reduceDIte]
        have := (eS.symm ⟨v, hv⟩).isLt
        omega
      · simp only [dep', hv, ↓reduceDIte]
        have := hbnd ⟨v, hv⟩
        omega
    have hancS : ∀ i j : Fin S.card, i ≤ j →
        IsParentAncestor parent' (eS i).1 (eS j).1 := by
      intro i j hij
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
      induction k generalizing j with
      | zero =>
        have : i = j := Fin.ext (by omega)
        subst this; exact .refl
      | succ k ih =>
        have hj0 : j.val ≠ 0 := by omega
        let j' : Fin S.card := ⟨j.val - 1, by omega⟩
        have hij' : i ≤ j' := Fin.le_def.mpr (by dsimp [j']; omega)
        refine Relation.ReflTransGen.tail (ih j' hij' (by dsimp [j']; omega)) ?_
        have hmem : (eS j).1 ∈ S := (eS j).2
        simp only [parent', hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, hj0]
        rfl
    have hanc_last : ∀ v : V, v ∉ S → IsParentAncestor parent' lastS v := by
      intro v hv
      have aux : ∀ n : ℕ, ∀ w : ((S : Set V)ᶜ : Set V), dep w = n →
          IsParentAncestor parent' lastS w.1 := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro w hw
          have hdw := hdep w
          cases hp : p w with
          | none =>
            refine Relation.ReflTransGen.single ?_
            have hwS : w.1 ∉ S := w.2
            simp only [parent', hwS, ↓reduceDIte, Subtype.coe_eta, hp]
          | some u =>
            rw [hp] at hdw
            have hu : IsParentAncestor parent' lastS u.1 := ih (dep u) (by omega) u rfl
            refine Relation.ReflTransGen.tail hu ?_
            have hwS : w.1 ∉ S := w.2
            simp only [parent', hwS, ↓reduceDIte, Subtype.coe_eta, hp]
      exact aux (dep ⟨v, hv⟩) ⟨v, hv⟩ rfl
    have hanc_lift : ∀ {a b : ((S : Set V)ᶜ : Set V)},
        IsParentAncestor p a b → IsParentAncestor parent' a.1 b.1 := by
      intro a b hr
      induction hr with
      | refl => exact .refl
      | @tail x y _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        have hyS : y.1 ∉ S := y.2
        simp only [parent', hyS, ↓reduceDIte, Subtype.coe_eta, hstep]
    refine ⟨parent', dep', hdep', hbnd', fun u v hadj ↦ ⟨hadj.ne, ?_⟩⟩
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · let iu := eS.symm ⟨u, hu⟩
      let iv := eS.symm ⟨v, hv⟩
      rcases le_total iu iv with hle' | hle'
      · exact .inl (by simpa [iu, iv] using hancS iu iv hle')
      · exact .inr (by simpa [iu, iv] using hancS iv iu hle')
    · let iu := eS.symm ⟨u, hu⟩
      have h1 : IsParentAncestor parent' u lastS := by
        have hle' : iu ≤ ⟨S.card - 1, Nat.sub_lt hpos zero_lt_one⟩ :=
          Fin.le_def.mpr (by have := iu.isLt; dsimp; omega)
        simpa [iu, lastS] using hancS iu _ hle'
      exact .inl (h1.trans (hanc_last v hv))
    · let iv := eS.symm ⟨v, hv⟩
      have h1 : IsParentAncestor parent' v lastS := by
        have hle' : iv ≤ ⟨S.card - 1, Nat.sub_lt hpos zero_lt_one⟩ :=
          Fin.le_def.mpr (by have := iv.isLt; dsimp; omega)
        simpa [iv, lastS] using hancS iv _ hle'
      exact .inr (h1.trans (hanc_last u hu))
    · have hadj' : (G.induce (S : Set V)ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
      obtain ⟨_, hanc⟩ := hle hadj'
      rcases hanc with h1 | h2
      · exact .inl (hanc_lift h1)
      · exact .inr (hanc_lift h2)

/-- Definition 4: an edge `uv ∈ E(G)` is a *twin edge* if `N[u] = N[v]`, equivalently `u` and `v`
are true twins in `G`. -/
@[expose]
def IsTwinEdge (G : SimpleGraph V) (u v : V) : Prop :=
  G.IsTrueTwin u v

/-- Closed-neighborhood characterization of twin edges (Definition 4). -/
theorem isTwinEdge_iff_closedNeighborSet_eq {G : SimpleGraph V} {u v : V} :
    IsTwinEdge G u v ↔
      G.Adj u v ∧ insert u (G.neighborSet u) = insert v (G.neighborSet v) := by
  rw [IsTwinEdge, G.isTrueTwin_iff_insert_neighborSet_eq]
  constructor
  · rintro ⟨hne, heq⟩
    have hv : v ∈ insert u (G.neighborSet u) := heq ▸ Set.mem_insert v _
    rcases Set.mem_insert_iff.mp hv with rfl | hadj
    · exact (hne rfl).elim
    · exact ⟨hadj, heq⟩
  · rintro ⟨hadj, heq⟩
    exact ⟨hadj.ne, heq⟩

/-- Definition 5: a vertex set `X` is a *twin-cover* of `G` if every edge of `G` is either a twin
edge or incident to `X`. -/
@[expose]
def IsTwinCover (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → u ∈ X ∨ v ∈ X ∨ IsTwinEdge G u v

/-- Definition 5: the *twin-cover number* `tc(G)`. -/
@[expose]
noncomputable def twinCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ X : Finset V, IsTwinCover G (X : Set V) ∧ X.card = k}

/-- Every vertex cover is a twin cover. -/
theorem isTwinCover_of_isVertexCover {G : SimpleGraph V} {X : Set V}
    (hX : G.IsVertexCover X) : IsTwinCover G X := fun u v hadj ↦ by
  rcases hX hadj with hu | hv
  · exact .inl hu
  · exact .inr (.inl hv)

/-- Every twin cover is a cluster vertex deletion set (Figure 1: `tc → cvd`). -/
theorem isModulator_isClusterGraph_of_isTwinCover {V : Type} {G : SimpleGraph V} {X : Set V}
    (hX : IsTwinCover G X) : IsModulator IsClusterGraph G X := by
  intro a b c hab hbc hac
  have h1 : IsTwinEdge G a.1 b.1 := by
    rcases hX hab with ha | hb | ht
    · exact (a.2 ha).elim
    · exact (b.2 hb).elim
    · exact ht
  have hne : a.1 ≠ c.1 := fun h ↦ hac (Subtype.ext h)
  have hcb : c.1 ≠ b.1 := fun h ↦ G.ne_of_adj hbc h.symm
  have hca : c.1 ≠ a.1 := hne.symm
  exact (h1.2 c.1 hca hcb).mpr hbc

/-- `cvd(G) ≤ tc(G)` (Figure 1). -/
theorem clusterVertexDeletionNumber_le_twinCoverNumber {V : Type} [Finite V] (G : SimpleGraph V) :
    clusterVertexDeletionNumber G ≤ twinCoverNumber G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ X : Finset V, IsTwinCover G (X : Set V) ∧ X.card = k}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, fun u _ _ ↦ .inl (Finset.mem_coe.mpr (Finset.mem_univ u)), rfl⟩
  obtain ⟨X, hX, hXcard⟩ := Nat.sInf_mem hne
  rw [twinCoverNumber, ← hXcard, clusterVertexDeletionNumber]
  have hmod : IsModulator IsClusterGraph G (X : Set V) :=
    isModulator_isClusterGraph_of_isTwinCover hX
  exact (hmod.distanceToClass_le (Set.toFinite _)).trans (by simp [Set.ncard_coe_finset])

/-- A graph is a *path graph* (isomorphic to `pathGraph n` for some `n`). -/
@[expose]
def IsPathGraph {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ n : ℕ, Nonempty (H ≃g pathGraph n)

/-- A graph is a *path forest* (disjoint union of paths) if every connected component is
isomorphic to a path graph. -/
@[expose]
def IsPathForest {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ C : H.ConnectedComponent, IsPathGraph C.toSimpleGraph

/-- The canonical star graph on `Fin s` with center `0` (empty when `s = 0`). -/
@[expose]
def starGraph (s : ℕ) : SimpleGraph (Fin s) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- A graph is a *star graph* if it is isomorphic to `starGraph n` for some `n`. -/
@[expose]
def IsStarGraph {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ n : ℕ, Nonempty (H ≃g starGraph n)

/-- A graph is a *star forest* (disjoint union of stars) if every connected component is
isomorphic to a star graph. -/
@[expose]
def IsStarForest {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ C : H.ConnectedComponent, IsStarGraph C.toSimpleGraph

/-- The class of graphs whose connected components all belong to a graph class `ℱ`
(disjoint unions of graphs in `ℱ`). -/
@[expose]
def DisjointUnionOf (ℱ : ∀ {W : Type}, SimpleGraph W → Prop) {W : Type}
    (H : SimpleGraph W) : Prop :=
  ∀ C : H.ConnectedComponent, ℱ C.toSimpleGraph

/-- A vertex set `X` is a modulator to a clique if `G[V \ X]` is a clique (`vdc`). -/
@[expose]
def IsCliqueModulator (G : SimpleGraph V) (X : Set V) : Prop :=
  G.IsClique Xᶜ

/-- Vertex deletion distance to a clique (`vdc(G)`). -/
@[expose]
noncomputable def vertexDeletionToCliqueNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ X : Finset V, IsCliqueModulator G (X : Set V) ∧ X.card = k}

/-- Every clique modulator is a cluster vertex deletion set (Figure 1: `vdc → cvd`). -/
theorem isModulator_isClusterGraph_of_isCliqueModulator {V : Type} {G : SimpleGraph V} {X : Set V}
    (hX : IsCliqueModulator G X) : IsModulator IsClusterGraph G X := by
  intro a b c _ _ hac
  exact hX a.2 c.2 (fun h ↦ hac (Subtype.ext h))

/-- `cvd(G) ≤ vdc(G)` (Figure 1). -/
theorem clusterVertexDeletionNumber_le_vdc {V : Type} [Finite V] (G : SimpleGraph V) :
    clusterVertexDeletionNumber G ≤ vertexDeletionToCliqueNumber G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ X : Finset V, IsCliqueModulator G (X : Set V) ∧ X.card = k}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simp [IsCliqueModulator], rfl⟩
  obtain ⟨X, hX, hXcard⟩ := Nat.sInf_mem hne
  rw [vertexDeletionToCliqueNumber, ← hXcard, clusterVertexDeletionNumber]
  have hmod := isModulator_isClusterGraph_of_isCliqueModulator hX
  exact (hmod.distanceToClass_le (Set.toFinite _)).trans (by simp [Set.ncard_coe_finset])

/-- `starGraph s` is connected for `1 ≤ s`. -/
theorem connected_starGraph {s : ℕ} (hs : 1 ≤ s) : (starGraph s).Connected := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have toZero : ∀ w : Fin s, (starGraph s).Reachable w ⟨0, hs⟩ := fun w ↦ by
    by_cases h0 : w.val = 0
    · have : w = ⟨0, hs⟩ := Fin.ext h0
      subst this; exact Reachable.refl _
    · exact Adj.reachable (.inr ⟨rfl, h0⟩)
  exact (toZero u).trans (toZero v).symm

/-- `pathGraph s` is connected for `1 ≤ s`. -/
theorem connected_pathGraph {s : ℕ} (hs : 1 ≤ s) : (pathGraph s).Connected := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have toZero : ∀ n : ℕ, (hn : n < s) → (pathGraph s).Reachable ⟨0, hs⟩ ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk
      have hstep : (pathGraph s).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        rw [pathGraph_adj]; exact .inl rfl
      exact (ih (by omega)).trans hstep.reachable
  exact (toZero u.val u.isLt).symm.trans (toZero v.val v.isLt)

/-- Every star graph has treedepth at most `2`. -/
theorem hasTreedepthLe_starGraph_two (s : ℕ) : HasTreedepthLe (starGraph s) 2 := by
  cases s with
  | zero =>
    exact ⟨fun v ↦ Fin.elim0 v, fun v ↦ Fin.elim0 v, fun v ↦ Fin.elim0 v,
      fun v ↦ Fin.elim0 v, fun v ↦ Fin.elim0 v⟩
  | succ s' =>
    refine ⟨fun v ↦ if v.val = 0 then none else some 0,
      fun v ↦ if v.val = 0 then 1 else 2, fun v ↦ ?_, fun v ↦ ?_, fun u v hadj ↦ ?_⟩
    · by_cases h : v.val = 0 <;> simp [h]
    · by_cases h : v.val = 0 <;> simp [h]
    · refine ⟨hadj.ne, ?_⟩
      rcases hadj with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
      · have hu : u = 0 := Fin.ext hu0
        subst hu
        exact .inl (Relation.ReflTransGen.single (by simp [hv0]))
      · have hv : v = 0 := Fin.ext hv0
        subst hv
        exact .inr (Relation.ReflTransGen.single (by simp [hu0]))

/-- Every star forest has treedepth at most `2`. -/
theorem IsStarForest.hasTreedepthLe_two {W : Type*} {G : SimpleGraph W}
    (hG : IsStarForest G) : HasTreedepthLe G 2 := by
  classical
  have hcomp : ∀ C : G.ConnectedComponent, HasTreedepthLe C.toSimpleGraph 2 := fun C ↦ by
    obtain ⟨n, ⟨e⟩⟩ := hG C
    exact (Iso.hasTreedepthLe_iff e).mpr (hasTreedepthLe_starGraph_two n)
  choose pC depC hdepC hbndC hleC using hcomp
  let p : W → Option W := fun v ↦
    (pC (G.connectedComponentMk v) ⟨v, rfl⟩).map Subtype.val
  let dep : W → ℕ := fun v ↦
    depC (G.connectedComponentMk v) ⟨v, rfl⟩
  have hdep_cast : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (x : C₁.supp) (y : C₂.supp),
      x.1 = y.1 → depC C₁ x = depC C₂ y := by
    rintro C _ rfl x y hxy
    congr 1; exact Subtype.ext hxy
  have hp_cast : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (x : C₁.supp) (y : C₂.supp),
      x.1 = y.1 → (pC C₁ x).map Subtype.val = (pC C₂ y).map Subtype.val := by
    rintro C _ rfl x y hxy
    congr 2; exact Subtype.ext hxy
  refine ⟨p, dep, fun v ↦ ?_, fun v ↦ hbndC _ _, fun u v hadj ↦ ⟨hadj.ne, ?_⟩⟩
  · have hv := hdepC (G.connectedComponentMk v) ⟨v, rfl⟩
    dsimp only [p, dep]
    cases hp : pC (G.connectedComponentMk v) ⟨v, rfl⟩ with
    | none => rw [hp] at hv; exact hv
    | some w =>
      rw [hp] at hv
      simp only [Option.map_some]
      have hCw : G.connectedComponentMk w.1 = G.connectedComponentMk v := w.2
      rw [hdep_cast hCw ⟨w.1, rfl⟩ w rfl]
      exact hv
  · let C := G.connectedComponentMk u
    have hvC : v ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact hadj.symm.reachable
    have hadjC : C.toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hvC⟩ := hadj
    obtain ⟨_, hanc⟩ := hleC C hadjC
    have liftC : ∀ {a b : C.supp}, IsParentAncestor (pC C) a b → IsParentAncestor p a.1 b.1 := by
      intro a b hr
      induction hr with
      | refl => exact .refl
      | @tail x y _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        dsimp only [p]
        have hCy : G.connectedComponentMk y.1 = C := y.2
        rw [hp_cast hCy ⟨y.1, rfl⟩ y rfl, hstep]
        rfl
    rcases hanc with h1 | h2
    · exact .inl (liftC h1)
    · exact .inr (liftC h2)

end StructuralParameters

section SourceProblemsAndDirected

/-- An instance of **Unary Bin Packing** (Section 3): `n` items with integer sizes, `t` bins,
and capacity `C`. Validity (`1 ≤ sizes i`, `1 ≤ t`, `1 ≤ C`) is stated separately. -/
@[ext]
structure UnaryBinPackingInstance where
  /-- Number of items `N`. -/
  n : ℕ
  /-- Item sizes `a_1, ..., a_N`. -/
  sizes : Fin n → ℕ
  /-- Number of bins `t`. -/
  t : ℕ
  /-- Bin capacity `C`. -/
  C : ℕ

/-- Validity predicate for a `UnaryBinPackingInstance`: positive item sizes, bin count, and
capacity. -/
@[expose]
def UnaryBinPackingInstance.Valid (I : UnaryBinPackingInstance) : Prop :=
  (∀ i : Fin I.n, 1 ≤ I.sizes i) ∧ 1 ≤ I.t ∧ 1 ≤ I.C

/-- Total item size `a = ∑ i, a_i`. -/
@[expose]
def UnaryBinPackingInstance.totalSize (I : UnaryBinPackingInstance) : ℕ :=
  ∑ i : Fin I.n, I.sizes i

/-- Definitional unfolding lemma for `UnaryBinPackingInstance.totalSize`. -/
theorem UnaryBinPackingInstance.totalSize_eq (I : UnaryBinPackingInstance) :
    I.totalSize = ∑ i : Fin I.n, I.sizes i :=
  rfl

/-- Yes-instance predicate for **Unary Bin Packing**: there exists an assignment `γ : Fin n → Fin t`
such that every bin has total item size at most `C`. -/
@[expose]
def UnaryBinPackingYes (I : UnaryBinPackingInstance) : Prop :=
  ∃ γ : Fin I.n → Fin I.t,
    ∀ j : Fin I.t, ∑ i ∈ Finset.univ.filter (fun i ↦ γ i = j), I.sizes i ≤ I.C

/-- An instance of **Hitting Set** (Section 6): universe `Fin n`, family of `m` subsets, and
budget `k`. -/
@[ext]
structure HittingSetInstance where
  /-- Universe size `n`. -/
  n : ℕ
  /-- Number of sets in the family `ℱ`. -/
  m : ℕ
  /-- Family of subsets `F_1, ..., F_m ⊆ Fin n`. -/
  sets : Fin m → Finset (Fin n)
  /-- Budget `k`. -/
  k : ℕ

/-- Yes-instance predicate for **Hitting Set**: there exists `S ⊆ Fin n` with `|S| ≤ k` meeting
every set in the family. -/
@[expose]
def HasHittingSet (I : HittingSetInstance) : Prop :=
  ∃ S : Finset (Fin I.n), S.card ≤ I.k ∧ ∀ j : Fin I.m, (S ∩ I.sets j).Nonempty

/-- A digraph is a *directed acyclic graph* (DAG) if it contains no nonempty directed closed walk
(i.e. `Relation.TransGen D.Adj` is irreflexive). -/
@[expose]
def DigraphIsAcyclic {V : Type*} (D : Digraph V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen D.Adj v v

/-- Deleting a set of arcs `E'` from a digraph `D`. -/
@[expose]
def deleteArcs {V : Type*} (D : Digraph V) (E' : Set (V × V)) : Digraph V where
  Adj u v := D.Adj u v ∧ (u, v) ∉ E'

/-- Adjacency characterization for `deleteArcs`. -/
theorem deleteArcs_adj {V : Type*} (D : Digraph V) (E' : Set (V × V)) (u v : V) :
    (deleteArcs D E').Adj u v ↔ D.Adj u v ∧ (u, v) ∉ E' :=
  Iff.rfl

/-- The arc set of a digraph `D`. -/
@[expose]
def digraphArcSet {V : Type*} (D : Digraph V) : Set (V × V) :=
  {e | D.Adj e.1 e.2}

/-- Membership characterization for `digraphArcSet`. -/
theorem mem_digraphArcSet {V : Type*} (D : Digraph V) (e : V × V) :
    e ∈ digraphArcSet D ↔ D.Adj e.1 e.2 :=
  Iff.rfl

/-- The set of vertices reachable from `v` by directed paths (including `v`) in `D`. -/
@[expose]
def reachableSet {V : Type*} (D : Digraph V) (v : V) : Set V :=
  {w | Relation.ReflTransGen D.Adj v w}

/-- Membership characterization for `reachableSet`. -/
theorem mem_reachableSet {V : Type*} (D : Digraph V) (v w : V) :
    w ∈ reachableSet D v ↔ Relation.ReflTransGen D.Adj v w :=
  Iff.rfl

/-- Every vertex in `D` can reach at most `h` vertices. -/
@[expose]
def HasBoundedReachability {V : Type*} (D : Digraph V) (h : ℕ) : Prop :=
  ∀ v : V, Nat.card (reachableSet D v) ≤ h

/-- `E'` is a feasible `T_{h+1}`-free arc deletion set for `(D, h)`. -/
@[expose]
def IsTFreeArcDeletionSet {V : Type*} (D : Digraph V) (h : ℕ) (E' : Finset (V × V)) : Prop :=
  (E' : Set (V × V)) ⊆ digraphArcSet D ∧ HasBoundedReachability (deleteArcs D (E' : Set (V × V))) h

/-- `(D, k, h)` is a yes-instance of `T_{h+1}`-Free Arc Deletion (Section 6). -/
@[expose]
def HasTFreeArcDeletion {V : Type*} (D : Digraph V) (k h : ℕ) : Prop :=
  ∃ E' : Finset (V × V), IsTFreeArcDeletionSet D h E' ∧ E'.card ≤ k

end SourceProblemsAndDirected

end Papers.arxiv_2602_00644
