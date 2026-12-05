module

/- Source paper attribution (adapted work):
   Creators: Bill Jackson, Shin-ichi Tanigawa
   Title: Symmetric Powers of Matroids
   Source: arXiv:2607.06228 (https://arxiv.org/abs/2607.06228), arXiv math.CO (2026)
   Copyright: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Distributed without warranties of any kind (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.SparsityMatroid
public import Papers.arxiv_2607_06228.Properties

/-!
# Bicircular Matroids and Bipartite Incidence Matroids

This module formalizes Section 2.5 of Bill Jackson and Shin-ichi
Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`), constructing two concrete families
of matroids whose duals are symmetric powers of uniform matroids:

1. **Bicircular matroids on `Sym V 2`**: the looped complete multigraph `loopedCompleteGraph V`
   on `V` with edge set `Sym V 2`, the `(1, 0)`-count matroid `bicircularMatroid V`, the
   equivalence between `(1, 0)`-sparsity and unicyclic / at-most-one-cycle connected components,
   the diagonal base `diagSetSym V`, rank `|V|`, `DualMultilinearity` and `RRP` with respect
   to `unifOn Set.univ 1`, and the resulting second symmetric power `(bicircularMatroid V)✶` of
   `unifOn Set.univ (Nat.card V - 1)`.
2. **Bipartite incidence matroids on `Sym V k`**: the `k`-th bipartite incidence graph
   `incidenceGraph V k hk` on `Sym V (k - 1) ⊕ Sym V k`, the `k`-th incidence matroid
   `incidenceMatroid V k hk` as a transversal matroid, the base case `k = 1`, the rank formula
   `|\mathrm{Sym}_{k-1}(V)|`, `RRP`, single-letter and iterated word-contraction identifications,
   and Theorem `thm:transversal` (`incidenceMatroid_dualSymQPower` and
   `incidenceMatroid_dual_isSymPower`).

## Main declarations

- `loopedCompleteGraph`, `bicircularMatroid`,
  `isKLSparseSet_one_zero_tfae`, `bicircularMatroid_indep_iff_unicyclic`,
  `bicircularMatroid_indep_iff_at_most_one_cycle`,
  `bicircularMatroid_isBase_diagSetSym`, `bicircularMatroid_rank_eq`,
  `bicircularMatroid_dualMultilinearity`, `bicircularMatroid_rrp`,
  `bicircularMatroid_dual_isSymPower`.
- `incidenceSupport`, `incidenceGraph`, `incidenceMatroid`,
  `incidenceMatroid_one`, `incidenceMatroid_rank`, `incidenceMatroid_rrp`,
  `incidenceMatroid_contract_single`, `incidenceMatroid_contract_single_prepend`,
  `incidenceMatroid_dualSymQPower`, `incidenceMatroid_dual_isSymPower`.

## Source correspondence

In Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`,
Section 2.5):

- Lines 1020–1025: `loopedCompleteGraph`, `bicircularMatroid`,
  `isKLSparseSet_one_zero_tfae`, `bicircularMatroid_indep_iff_unicyclic`,
  `bicircularMatroid_dualMultilinearity`, `bicircularMatroid_rrp`,
  `bicircularMatroid_dual_isSymPower`.
- Lines 1031–1045: `incidenceSupport`, `incidenceGraph`,
  `incidenceMatroid`, `incidenceMatroid_one`.
- `\label{eq:rank_1}`: `incidenceMatroid_rank`, `incidenceMatroid_rrp`.
- `\label{thm:transversal}`: `incidenceMatroid_dualSymQPower`,
  `incidenceMatroid_dual_isSymPower`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function Matroid
open scoped Graph

namespace Papers.arxiv_2607_06228

section SharedHelpers

private lemma unifOn_univ_one_dual_eq (V : Type*) [Finite V] :
    (unifOn (Set.univ : Set V) 1)✶ = unifOn (Set.univ : Set V) (Nat.card V - 1) := by
  by_cases hV : IsEmpty V
  · refine ext_indep (by simp) fun I _ ↦ ?_
    have hI0 : I = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ hV.false x
    subst hI0; simp
  · have hpos : 1 ≤ (Set.univ : Set V).ncard := by
      rw [Set.ncard_univ]
      exact Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨not_isEmpty_iff.mp hV, ‹Finite V›⟩)
    simpa [Set.ncard_univ] using unifOn_dual_eq (E := (Set.univ : Set V)) Set.finite_univ hpos

private lemma unifOn_univ_one_coloops_of_two_le (V : Type*) [Finite V] (hV : 2 ≤ Nat.card V) :
    (unifOn (Set.univ : Set V) 1).coloops = ∅ := by
  ext v
  simp only [← isColoop_iff_mem_coloops, mem_empty_iff_false, iff_false]
  intro hv
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  have hle : (1 : ℕ∞) ≤ (Set.univ : Set V).encard := by
    rw [← Set.finite_univ.cast_ncard_eq, Set.ncard_univ]
    exact Nat.cast_le.mpr (by omega)
  have hB : (unifOn (Set.univ : Set V) 1).IsBase {w} :=
    (unifOn_isBase_iff_of_le hle).mpr ⟨subset_univ _, encard_singleton w⟩
  exact hw (mem_singleton_iff.mp (hB.coloops_subset hv)).symm

private lemma unifOn_univ_one_eq_freeOn (V : Type*) [Finite V] (hV : Nat.card V ≤ 1) :
    unifOn (Set.univ : Set V) 1 = freeOn (Set.univ : Set V) := by
  apply unifOn_eq_freeOn
  rw [← Set.finite_univ.cast_ncard_eq, Set.ncard_univ]
  exact Nat.cast_le.mpr hV

private lemma unifOn_univ_one_rank_of_nonempty (V : Type*) [Finite V] [Nonempty V] :
    (unifOn (Set.univ : Set V) 1).rank = 1 := by
  have hpos : 1 ≤ Nat.card V :=
    Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨‹Nonempty V›, ‹Finite V›⟩)
  rw [rank_def, unifOn_eRank_eq, ← Set.finite_univ.cast_ncard_eq, Set.ncard_univ,
    min_eq_right (Nat.cast_le.mpr hpos)]
  rfl

end SharedHelpers

section Bicircular

/-- The looped complete multigraph on `V` whose edge set is `Sym V 2`, with each `2`-word
`symPair x y` linking `x` and `y` (including loops `symPair x x = Sym.replicate 2 x`). -/
def loopedCompleteGraph (V : Type*) : Graph V (Sym V 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := e = symPair x y
  isLink_symm _ _ := { symm := fun x y h ↦ h.trans (symPair_comm x y) }
  eq_or_eq_of_isLink_of_isLink _ x y v w h1 h2 := by
    have hx : x ∈ symPair x y := (mem_symPair).mpr (Or.inl rfl)
    rw [← h1, h2, mem_symPair] at hx; exact hx
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ mem_univ e⟩
    obtain ⟨x, r, rfl⟩ := Sym.exists_eq_cons_of_succ e
    obtain ⟨y, t, rfl⟩ := Sym.exists_eq_cons_of_succ r
    rw [Sym.eq_nil_of_card_zero t]; exact ⟨x, y, rfl⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp]
lemma loopedCompleteGraph_vertexSet (V : Type*) : V(loopedCompleteGraph V) = Set.univ := rfl

@[simp]
lemma loopedCompleteGraph_edgeSet (V : Type*) : E(loopedCompleteGraph V) = Set.univ := rfl

@[simp]
lemma loopedCompleteGraph_isLink (V : Type*) (e : Sym V 2) (x y : V) :
    (loopedCompleteGraph V).IsLink e x y ↔ e = symPair x y := Iff.rfl

lemma loopedCompleteGraph_inc_iff (V : Type*) (e : Sym V 2) (x : V) :
    (loopedCompleteGraph V).Inc e x ↔ x ∈ e := by
  constructor
  · rintro ⟨y, rfl⟩; exact (mem_symPair).mpr (Or.inl rfl)
  · intro hx
    obtain ⟨t, ht⟩ := Sym.exists_cons_of_mem hx
    obtain ⟨y, z, hz⟩ := Sym.exists_eq_cons_of_succ t
    refine ⟨y, ?_⟩; rw [ht, hz, Sym.eq_nil_of_card_zero z]; rfl

lemma loopedCompleteGraph_edgeVertexSpan (V : Type*) (F : Set (Sym V 2)) :
    (loopedCompleteGraph V).edgeVertexSpan F = { x | ∃ e ∈ F, x ∈ e } := by
  ext x
  simp only [Graph.mem_edgeVertexSpan_iff_exists_inc, loopedCompleteGraph_inc_iff, mem_ofPred_eq]

private instance instFiniteEdgeSetLoopedCompleteGraph (V : Type*) [Finite V] :
    Finite E(loopedCompleteGraph V) := by
  rw [loopedCompleteGraph_edgeSet]; exact Set.finite_univ.to_subtype

/-- The bicircular matroid on `Sym V 2`, defined as the `(1, 0)`-count matroid on the looped
complete multigraph `loopedCompleteGraph V`. -/
noncomputable def bicircularMatroid (V : Type*) [Finite V] : Matroid (Sym V 2) :=
  (loopedCompleteGraph V).countMatroid 1 0 (by omega) (by omega)

lemma bicircularMatroid_def (V : Type*) [Finite V] :
    bicircularMatroid V = (loopedCompleteGraph V).countMatroid 1 0 (by omega) (by omega) := rfl

@[simp]
lemma bicircularMatroid_ground (V : Type*) [Finite V] :
    (bicircularMatroid V).E = Set.univ := by
  rw [bicircularMatroid_def, Graph.countMatroid_ground, loopedCompleteGraph_edgeSet]

@[simp]
lemma bicircularMatroid_indep_iff (V : Type*) [Finite V] {F : Set (Sym V 2)} :
    (bicircularMatroid V).Indep F ↔ (loopedCompleteGraph V).IsKLSparseSet 1 0 F := by
  rw [bicircularMatroid_def, Graph.countMatroid_indep_iff]

private lemma connectedComponent_sub_of_le {α β : Type*} {K H : Graph α β} (hKH : K ≤ H)
    (D : K.ConnectedComponent) : D.1 ≤ (Graph.ConnectedComponent.mapOfLE hKH D).1 := by
  refine ⟨fun x hx ↦ D.mem_vertexSet_mapOfLE hKH hx, fun e x y he ↦ ?_⟩
  exact (Graph.ConnectedComponent.mapOfLE hKH D).property.isInducedSubgraph.isLink_of_mem_mem
    ((he.mono D.property.le).mono hKH) (D.mem_vertexSet_mapOfLE hKH he.left_mem)
    (D.mem_vertexSet_mapOfLE hKH he.right_mem)

private lemma ncard_iUnion_of_pairwiseDisjoint {ι α : Type*} [Fintype ι] {f : ι → Set α}
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint f) (hfin : ∀ i, (f i).Finite) :
    (⋃ i : ι, f i).ncard = ∑ i : ι, (f i).ncard := by
  classical
  have htoFin : (⋃ i : ι, f i) =
      ((Finset.univ.biUnion fun i ↦ (hfin i).toFinset : Finset α) : Set α) := by
    ext x; simp
  rw [htoFin, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Set.ncard_coe_finset, (hfin i).coe_toFinset]
  · intro i _ j _ hij
    change Disjoint (hfin i).toFinset (hfin j).toFinset
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact (hdisj (mem_univ i) (mem_univ j) hij).notMem_of_mem_left
      ((hfin i).mem_toFinset.mp hxi) ((hfin j).mem_toFinset.mp hxj)

private lemma ncard_vertexSet_eq_sum_connectedComponent {α β : Type*} (K : Graph α β)
    [Finite V(K)] [Fintype K.ConnectedComponent] :
    V(K).ncard = ∑ D : K.ConnectedComponent, V(D.1).ncard := by
  have hunion : V(K) = ⋃ D : K.ConnectedComponent, V(D.1) := by
    ext x; simp only [mem_iUnion]
    exact ⟨fun hx ↦ ⟨K.connectedComponentOf x hx,
      Graph.mem_vertexSet_connectedComponentOf_self hx⟩,
      fun ⟨D, hxD⟩ ↦ D.property.le.vertexSet_mono hxD⟩
  rw [hunion]
  refine ncard_iUnion_of_pairwiseDisjoint (fun D₁ _ D₂ _ hne ↦ ?_) fun D ↦
    (Set.toFinite V(K)).subset D.property.le.vertexSet_mono
  rw [Function.onFun, Set.disjoint_left]
  exact fun x hx₁ hx₂ ↦ hne (Graph.ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂)

private lemma ncard_edgeSet_eq_sum_connectedComponent {α β : Type*} (K : Graph α β)
    [Finite E(K)] [Fintype K.ConnectedComponent] :
    E(K).ncard = ∑ D : K.ConnectedComponent, E(D.1).ncard := by
  have hunion : E(K) = ⋃ D : K.ConnectedComponent, E(D.1) := by
    ext e; simp only [mem_iUnion]
    constructor
    · intro he
      obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet he
      let D := K.connectedComponentOf x hxy.left_mem
      refine ⟨D, (D.property.isInducedSubgraph.isLink_of_mem_mem hxy
        (Graph.mem_vertexSet_connectedComponentOf_self hxy.left_mem)
        ((Graph.mem_vertexSet_connectedComponentOf_iff hxy.left_mem).mpr hxy.reachable)).edge_mem⟩
    · rintro ⟨D, heD⟩; exact D.property.le.edgeSet_mono heD
  rw [hunion]
  refine ncard_iUnion_of_pairwiseDisjoint (fun D₁ _ D₂ _ hne ↦ ?_) fun D ↦
    (Set.toFinite E(K)).subset D.property.le.edgeSet_mono
  rw [Function.onFun, Set.disjoint_left]
  intro e he₁ he₂
  obtain ⟨x, y, hxy₁⟩ := D₁.1.exists_isLink_of_mem_edgeSet he₁
  obtain ⟨u, w, huw₂⟩ := D₂.1.exists_isLink_of_mem_edgeSet he₂
  have hxD₂ : x ∈ V(D₂.1) := ((hxy₁.mono D₁.property.le).left_eq_or_eq
    (huw₂.mono D₂.property.le)).elim (· ▸ huw₂.left_mem) (· ▸ huw₂.right_mem)
  exact hne (Graph.ConnectedComponent.eq_of_mem_of_mem hxy₁.left_mem hxD₂)

/-- Graph-theoretic characterizations of `(1, 0)`-sparsity in `loopedCompleteGraph V`:
for `F : Set (Sym V 2)` with `H = (loopedCompleteGraph V).restrict F`, `(1, 0)`-sparsity is
equivalent to every connected component `C` of `H` having `|E(C)| ≤ |V(C)|`, cyclomatic number at
most `1`, a single-edge (or empty) deletion leaving a tree, and at most one cycle circuit. -/
theorem isKLSparseSet_one_zero_tfae (V : Type*) [Finite V] (F : Set (Sym V 2)) :
    let H := (loopedCompleteGraph V).restrict F
    List.TFAE
      [ (loopedCompleteGraph V).IsKLSparseSet 1 0 F,
        ∀ C : H.ConnectedComponent, E(C.1).ncard ≤ V(C.1).ncard,
        ∀ C : H.ConnectedComponent, C.1.cyclomaticNumber ≤ 1,
        ∀ C : H.ConnectedComponent,
          ∃ D : Set (Sym V 2), D ⊆ E(C.1) ∧ D.ncard ≤ 1 ∧ (C.1.deleteEdges D).IsTree,
        ∀ C : H.ConnectedComponent,
          ∀ C₁ C₂, C.1.cycleMatroid.IsCircuit C₁ → C.1.cycleMatroid.IsCircuit C₂ → C₁ = C₂ ] := by
  classical
  dsimp only
  let G := loopedCompleteGraph V
  let H := G.restrict F
  have hHE : E(H) = F := by simp [H, G]
  have hHVfin : Finite V(H) := by rw [show V(H) = Set.univ from rfl]; exact inferInstance
  have hHEfin : Finite E(H) := by rw [hHE]; exact Set.finite_univ.subset (subset_univ F)
  have hcomp_fin : ∀ C : H.ConnectedComponent, Finite V(C.1) ∧ Finite E(C.1) := fun C ↦
    ⟨(Set.toFinite V(H)).subset C.property.le.vertexSet_mono |>.to_subtype,
     (Set.toFinite E(H)).subset C.property.le.edgeSet_mono |>.to_subtype⟩
  tfae_have 1 → 2 := by
    intro hsp C
    rcases E(C.1).eq_empty_or_nonempty with h0 | hne
    · simp [h0]
    · have hsubF : E(C.1) ⊆ F := C.property.le.edgeSet_mono.trans hHE.subset
      have hspan : G.edgeVertexSpan E(C.1) ⊆ V(C.1) := fun x hx ↦ by
        obtain ⟨_, e, heC, hex⟩ := Graph.mem_edgeVertexSpan_iff.mp hx
        obtain ⟨u, w, huw⟩ := C.1.exists_isLink_of_mem_edgeSet heC
        exact (hex.eq_or_eq_of_isLink ((huw.mono C.property.le).mono Graph.restrict_le)).elim
          (· ▸ huw.left_mem) (· ▸ huw.right_mem)
      have hle := hsp.ncard_add_le hsubF hne
      have hVle : (G.edgeVertexSpan E(C.1)).ncard ≤ V(C.1).ncard :=
        Set.ncard_le_ncard hspan (Set.toFinite V(C.1))
      change E(C.1).ncard + 0 ≤ 1 * (G.edgeVertexSpan E(C.1)).ncard at hle
      omega
  tfae_have 2 ↔ 3 := by
    refine forall_congr' fun C ↦ ?_
    obtain ⟨_, _⟩ := hcomp_fin C
    have hadd := C.1.ncard_vertexSet_add_cyclomaticNumber
    have hc1 : C.1.componentCount = 1 := Graph.componentCount_eq_one_iff.mpr C.property.connected
    have hVpos : 1 ≤ V(C.1).ncard := (Set.ncard_pos (Set.toFinite _)).mpr C.property.nonempty
    omega
  tfae_have 3 → 4 := by
    intro hcyc C
    obtain ⟨_, _⟩ := hcomp_fin C
    obtain ⟨T, hT⟩ := C.property.connected.exists_isSpanningTree
    refine ⟨E(C.1) \ E(T), sdiff_subset, ?_, ?_⟩
    · rw [hT.isSpanningForest.ncard_sdiff_edgeSet_eq_cyclomaticNumber]; exact hcyc C
    · have hdel_eq : C.1.deleteEdges (E(C.1) \ E(T)) = T :=
        (Graph.Compatible.of_le_le Graph.deleteEdges_le hT.le).ext
          (by rw [Graph.vertexSet_deleteEdges, hT.vertexSet_eq])
          (by rw [Graph.edgeSet_deleteEdges, sdiff_sdiff_cancel_left hT.le.edgeSet_mono])
      rw [hdel_eq]; exact hT.isTree
  tfae_have 4 → 1 := by
    intro hdel
    rw [Graph.isKLSparseSet_iff]
    refine ⟨subset_univ F, Set.toFinite F, fun F' hF'F _ ↦ ?_⟩
    rw [Nat.add_zero, Nat.one_mul]
    let K : Graph V (Sym V 2) := (G.restrict F').induce (G.edgeVertexSpan F')
    have hKF' : E(K) = F' := by
      ext e; simp only [K, Graph.edgeSet_induce, Graph.restrict_isLink, mem_ofPred_eq]
      refine ⟨fun ⟨_, _, ⟨heF', _⟩, _, _⟩ ↦ heF', fun heF' ↦ ?_⟩
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (mem_univ e)
      exact ⟨x, y, ⟨heF', hxy⟩,
        Graph.mem_edgeVertexSpan_iff.mpr ⟨mem_univ _, e, heF', hxy.inc_left⟩,
        Graph.mem_edgeVertexSpan_iff.mpr ⟨mem_univ _, e, heF', hxy.inc_right⟩⟩
    have hsubV : G.edgeVertexSpan F' ⊆ V(G.restrict F') := by
      rw [Graph.vertexSet_restrict]; exact G.edgeVertexSpan_subset_vertexSet F'
    have hKH : K ≤ H := (Graph.induce_le hsubV).trans (G.restrict_mono_right hF'F)
    have hKVfin : Finite V(K) := Set.finite_univ.subset (subset_univ _) |>.to_subtype
    have hKEfin : Finite E(K) := (Set.toFinite F').subset (hKF' ▸ Subset.rfl) |>.to_subtype
    let _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
    have hle_comp : ∀ D : K.ConnectedComponent, E(D.1).ncard ≤ V(D.1).ncard := fun D ↦ by
      let C := Graph.ConnectedComponent.mapOfLE hKH D
      obtain ⟨S, hSE, hScard, hSTree⟩ := hdel C
      have hDfor : (D.1.deleteEdges S).IsForest :=
        hSTree.isForest.anti (Graph.deleteEdges_mono_left (connectedComponent_sub_of_le hKH D) S)
      have hDVfin : Finite V(D.1.deleteEdges S) := by
        rw [Graph.vertexSet_deleteEdges]
        exact (Set.toFinite V(K)).subset D.property.le.vertexSet_mono |>.to_subtype
      have hDdel_eq := hDfor.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
      rw [Graph.vertexSet_deleteEdges] at hDdel_eq
      have hDc_ne : (D.1.deleteEdges S).componentCount ≠ 0 :=
        (Graph.componentCount_eq_zero_iff).not.mpr
          (by rw [Graph.vertexSet_deleteEdges]; exact D.property.nonempty.ne_empty)
      have hDEfin : E(D.1).Finite := (Set.toFinite E(K)).subset D.property.le.edgeSet_mono
      have hDsub : E(D.1) ⊆ E(D.1.deleteEdges S) ∪ S := fun e he ↦ by
        rw [mem_union, Graph.edgeSet_deleteEdges, mem_sdiff]
        exact (em (e ∈ S)).symm.imp_left fun h ↦ ⟨he, h⟩
      have hSfin : S.Finite := (Set.toFinite E(H)).subset (hSE.trans C.property.le.edgeSet_mono)
      have h1 := Set.ncard_le_ncard hDsub
        ((hDEfin.subset Graph.deleteEdges_le.edgeSet_mono).union hSfin)
      have h2 := Set.ncard_union_le E(D.1.deleteEdges S) S
      omega
    have hsum : E(K).ncard ≤ V(K).ncard := by
      rw [ncard_edgeSet_eq_sum_connectedComponent K, ncard_vertexSet_eq_sum_connectedComponent K]
      exact Finset.sum_le_sum fun D _ ↦ hle_comp D
    change F'.ncard ≤ V(K).ncard
    rw [← hKF']
    exact hsum
  tfae_have 4 → 5 := by
    intro hdel C C₁ C₂ hC₁ hC₂
    obtain ⟨D, hDE, hDcard, hDTree⟩ := hdel C
    obtain ⟨_, _⟩ := hcomp_fin C
    have hDfin : D.Finite := (Set.toFinite E(C.1)).subset hDE
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hDcard with hD0 | hD1
    · have hDempty : D = ∅ := (Set.ncard_eq_zero hDfin).mp hD0
      rw [hDempty, Graph.deleteEdges_empty] at hDTree
      have hC₁_ind : C.1.cycleMatroid.Indep C₁ := by
        rw [Graph.cycleMatroid_indep_iff]
        exact ⟨C.1.cycleMatroid_ground ▸ hC₁.subset_ground, hDTree.isForest.anti Graph.restrict_le⟩
      exact (hC₁.not_indep hC₁_ind).elim
    · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp hD1
      have hInd : C.1.cycleMatroid.Indep (E(C.1) \ {e}) := by
        rw [Graph.cycleMatroid_indep_iff, Graph.restrict_edgeSet_sdiff_eq_deleteEdges]
        exact ⟨sdiff_subset, hDTree.isForest⟩
      have heC₁ : e ∈ C₁ := by_contra fun he ↦ hC₁.not_indep
        (hInd.subset fun x hx ↦ ⟨C.1.cycleMatroid_ground ▸ hC₁.subset_ground hx, (· ▸ hx |> he)⟩)
      have heC₂ : e ∈ C₂ := by_contra fun he ↦ hC₂.not_indep
        (hInd.subset fun x hx ↦ ⟨C.1.cycleMatroid_ground ▸ hC₂.subset_ground hx, (· ▸ hx |> he)⟩)
      by_contra hne
      obtain ⟨C₃, hC₃sub, hC₃⟩ := hC₁.elimination hC₂ hne e
      exact hC₃.not_indep (hInd.subset fun x hx ↦
        let ⟨hxU, hxe⟩ := hC₃sub hx
        ⟨hxU.elim (fun h ↦ C.1.cycleMatroid_ground ▸ hC₁.subset_ground h)
          (fun h ↦ C.1.cycleMatroid_ground ▸ hC₂.subset_ground h), hxe⟩)
  tfae_have 5 → 3 := by
    intro huniq C
    obtain ⟨_, _⟩ := hcomp_fin C
    by_contra hlt
    have hge2 : 2 ≤ C.1.cyclomaticNumber := by omega
    obtain ⟨T, hT⟩ := C.property.connected.exists_isSpanningTree
    have hdiff_card : 2 ≤ (E(C.1) \ E(T)).ncard := by
      rwa [hT.isSpanningForest.ncard_sdiff_edgeSet_eq_cyclomaticNumber]
    have hdiff_fin : (E(C.1) \ E(T)).Finite := (Set.toFinite E(C.1)).sdiff
    obtain ⟨e₁, he₁⟩ := (Set.ncard_pos hdiff_fin).mp (by omega)
    have hdiff1_pos : 1 ≤ ((E(C.1) \ E(T)) \ {e₁}).ncard := by
      have := Set.ncard_sdiff_singleton_add_one he₁ hdiff_fin; omega
    obtain ⟨e₂, he₂⟩ := (Set.ncard_pos hdiff_fin.sdiff).mp hdiff1_pos
    have hB : C.1.cycleMatroid.IsBase E(T) := by
      rw [C.property.connected.cycleMatroid_isBase_iff]
      have hTeq : C.1.restrict E(T) = T :=
        (Graph.Compatible.of_le_le Graph.restrict_le hT.le).ext
          (by rw [Graph.vertexSet_restrict, hT.vertexSet_eq])
          (by simp [hT.le.edgeSet_mono])
      exact ⟨hT.le.edgeSet_mono, by rw [hTeq]; exact hT⟩
    have he₁₂ : e₁ ≠ e₂ := fun h ↦ he₂.2 (mem_singleton_iff.mpr h.symm)
    have hC₁ := hB.fundCircuit_isCircuit (by simpa using he₁.1) he₁.2
    have hC₂ := hB.fundCircuit_isCircuit (by simpa using he₂.1.1) he₂.1.2
    have he₁_in := C.1.cycleMatroid.mem_fundCircuit e₁ E(T)
    rw [huniq C _ _ hC₁ hC₂] at he₁_in
    exact (mem_insert_iff.mp (C.1.cycleMatroid.fundCircuit_subset_insert e₂ E(T) he₁_in)).elim
      he₁₂ he₁.2
  tfae_finish

/-- Graph-theoretic characterization of independence in `bicircularMatroid V`: `F` is independent
iff every connected component of `(loopedCompleteGraph V).restrict F` becomes a tree upon deleting
at most one edge (equivalently, contains at most one cycle). -/
theorem bicircularMatroid_indep_iff_unicyclic (V : Type*) [Finite V] {F : Set (Sym V 2)} :
    (bicircularMatroid V).Indep F ↔
      ∀ C : ((loopedCompleteGraph V).restrict F).ConnectedComponent,
        ∃ D : Set (Sym V 2), D ⊆ E(C.1) ∧ D.ncard ≤ 1 ∧ (C.1.deleteEdges D).IsTree := by
  rw [bicircularMatroid_indep_iff]
  exact (isKLSparseSet_one_zero_tfae V F).out 1 4

/-- Every connected component of a `(1, 0)`-sparse restriction of `loopedCompleteGraph V` contains
at most one cycle circuit. -/
theorem bicircularMatroid_indep_iff_at_most_one_cycle (V : Type*) [Finite V] {F : Set (Sym V 2)} :
    (bicircularMatroid V).Indep F ↔
      ∀ C : ((loopedCompleteGraph V).restrict F).ConnectedComponent,
        ∀ C₁ C₂, C.1.cycleMatroid.IsCircuit C₁ → C.1.cycleMatroid.IsCircuit C₂ → C₁ = C₂ := by
  rw [bicircularMatroid_indep_iff]
  exact (isKLSparseSet_one_zero_tfae V F).out 1 5

private lemma edgeVertexSpan_diag_subset (V : Type*) {F' : Set (Sym V 2)}
    (hF' : F' ⊆ diagSetSym V) :
    F' ⊆ Sym.replicate 2 '' (loopedCompleteGraph V).edgeVertexSpan F' := by
  intro e he
  obtain ⟨a, rfl⟩ := (mem_diagSetSym).mp (hF' he)
  refine ⟨a, ?_, rfl⟩
  rw [loopedCompleteGraph_edgeVertexSpan]
  exact ⟨Sym.replicate 2 a, he, Sym.mem_replicate.mpr ⟨by omega, rfl⟩⟩

private lemma bicircularMatroid_indep_of_subset_diag (V : Type*) [Finite V] {F : Set (Sym V 2)}
    (hF : F ⊆ diagSetSym V) : (bicircularMatroid V).Indep F := by
  rw [bicircularMatroid_indep_iff, Graph.isKLSparseSet_iff]
  refine ⟨subset_univ F, Set.toFinite F, fun F' hF' _ ↦ ?_⟩
  rw [Nat.add_zero, Nat.one_mul]
  have hsub := edgeVertexSpan_diag_subset V (hF'.trans hF)
  have hfin : ((loopedCompleteGraph V).edgeVertexSpan F').Finite := Set.toFinite _
  have hle := Set.ncard_le_ncard hsub (hfin.image (Sym.replicate 2))
  rwa [Set.ncard_image_of_injective _ (Sym.replicate_right_injective (by omega))] at hle

/-- The diagonal loop set `diagSetSym V` is a base of `bicircularMatroid V`. -/
theorem bicircularMatroid_isBase_diagSetSym (V : Type*) [Finite V] :
    (bicircularMatroid V).IsBase (diagSetSym V) := by
  refine isBase_iff_maximal_indep.mpr ⟨bicircularMatroid_indep_of_subset_diag V Subset.rfl, ?_⟩
  intro J hJ hsub
  have hdiag_card : (diagSetSym V).ncard = Nat.card V := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr (diagEquiv V)).symm
  have hJcard : J.ncard ≤ Nat.card V := by
    rcases J.eq_empty_or_nonempty with rfl | hne
    · simp
    · have h1 := (bicircularMatroid_indep_iff V |>.mp hJ).self_ncard_add_le hne
      have h2 : ((loopedCompleteGraph V).edgeVertexSpan J).ncard ≤ Nat.card V := by
        rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (subset_univ _) Set.finite_univ
      omega
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite J)).symm.subset

/-- The rank of `bicircularMatroid V` equals `Nat.card V`. -/
theorem bicircularMatroid_rank_eq (V : Type*) [Finite V] :
    (bicircularMatroid V).rank = Nat.card V := by
  rw [← (bicircularMatroid_isBase_diagSetSym V).ncard_eq_rank, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (diagEquiv V)).symm

/-- The bicircular matroid satisfies the Rigidity Rank Property (`RRP`) with respect to
`unifOn Set.univ 1`. -/
theorem bicircularMatroid_rrp (V : Type*) [Finite V] :
    RRP (bicircularMatroid V) (unifOn Set.univ 1) := by
  rw [rrp_def, bicircularMatroid_rank_eq]
  by_cases hV : IsEmpty V
  · have hcard0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (Or.inl hV)
    have hr0 : (unifOn (Set.univ : Set V) 1).rank = 0 := by
      rw [rank_def, unifOn_eRank_eq, ← Set.finite_univ.cast_ncard_eq, Set.ncard_univ, hcard0]
      simp
    rw [hcard0, hr0, binomDiff_zero_right]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    rw [unifOn_univ_one_rank_of_nonempty V, binomDiff_def]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.card_ne_zero.mpr ⟨‹Nonempty V›, ‹Finite V›⟩)
    rw [hm, Nat.succ_eq_add_one]
    have hch : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
        Nat.add_comm]
    have h1 : m + 1 + 2 - 1 = m + 2 := by omega
    have h2 : m + 1 - 1 + 2 - 1 = m + 1 := by omega
    rw [h1, h2, hch]; omega

/-- The bicircular matroid satisfies Dual Multilinearity (`DualMultilinearity`) with respect to
`unifOn Set.univ 1`. -/
theorem bicircularMatroid_dualMultilinearity (V : Type*) [Finite V] :
    DualMultilinearity (bicircularMatroid V) (unifOn Set.univ 1) (by omega) := by
  classical
  let M := unifOn (Set.univ : Set V) 1
  let N := bicircularMatroid V
  have hk : (1 : ℕ) ≤ 2 := by omega
  by_cases hV : 2 ≤ Nat.card V
  · have hcol : M.coloops = ∅ := unifOn_univ_one_coloops_of_two_le V hV
    refine ⟨fun τ _ ↦ ?_, fun τ v hv ↦ by rw [hcol] at hv; exact hv.elim⟩
    obtain ⟨u, r, rfl⟩ := Sym.exists_eq_cons_of_succ τ
    rw [Sym.eq_nil_of_card_zero r]
    let τ₀ : Sym V (2 - 1) := symSingleton u
    let g := symPrepend hk τ₀
    let K := (symSlice hk τ₀ Set.univ)ᶜ
    let B₀ : Set (Sym V 2) := Sym.replicate 2 '' ({u}ᶜ : Set V)
    have hB₀_sub : B₀ ⊆ K := by
      rintro _ ⟨w, hw, rfl⟩ ⟨v, -, heq⟩
      have hmem : u ∈ Sym.replicate 2 w := by
        rw [← heq]; exact (mem_symPrepend hk).mpr (Or.inr (by simp [τ₀]))
      exact hw (Sym.mem_replicate.mp hmem).2.symm
    have hB₀_ind : N.Indep B₀ :=
      bicircularMatroid_indep_of_subset_diag V fun _ ⟨w, _, hw⟩ ↦
        (mem_diagSetSym).mpr ⟨w, hw.symm⟩
    have hB₀_card : B₀.ncard = Nat.card V - 1 := by
      rw [Set.ncard_image_of_injective _ (Sym.replicate_right_injective (by omega))]
      have huc := Set.ncard_sdiff_singleton_add_one (mem_univ u) Set.finite_univ
      rw [Set.ncard_univ, ← compl_eq_univ_sdiff] at huc; omega
    have hB₀_basis : N.IsBasis B₀ K := by
      refine hB₀_ind.isBasis_of_subset_of_subset_closure hB₀_sub fun e heK ↦ ?_
      by_contra hecl
      have he_not_B₀ : e ∉ B₀ := fun h ↦ hecl (N.mem_closure_of_mem' h (by simp [N]))
      have hins : (loopedCompleteGraph V).IsKLSparseSet 1 0 (insert e B₀) := by
        rw [← bicircularMatroid_indep_iff]
        exact (hB₀_ind.notMem_closure_iff_of_notMem he_not_B₀).mp hecl
      have hspan : (loopedCompleteGraph V).edgeVertexSpan (insert e B₀) ⊆ {u}ᶜ := by
        intro z hz; rw [loopedCompleteGraph_edgeVertexSpan] at hz
        obtain ⟨f, hf, hzf⟩ := hz; intro hzu; rw [hzu] at hzf
        rcases mem_insert_iff.mp hf with rfl | ⟨w, hw, rfl⟩
        · apply heK
          obtain ⟨t, ht⟩ := Sym.exists_cons_of_mem hzf
          obtain ⟨v, z', hz'⟩ := Sym.exists_eq_cons_of_succ t
          refine ⟨v, mem_univ v, Sym.ext ?_⟩
          rw [coe_symPrepend, coe_symSingleton, ht, hz', Sym.eq_nil_of_card_zero z',
            Sym.coe_cons, Sym.coe_cons, Sym.coe_nil]
          exact Multiset.cons_swap v u 0
        · exact hw (Sym.mem_replicate.mp hzf).2.symm
      have h1 := hins.self_ncard_add_le (insert_nonempty e B₀)
      rw [Set.ncard_insert_of_notMem he_not_B₀ (Set.toFinite B₀), hB₀_card] at h1
      have h2 : ((loopedCompleteGraph V).edgeVertexSpan (insert e B₀)).ncard ≤ Nat.card V - 1 := by
        have huc := Set.ncard_sdiff_singleton_add_one (mem_univ u) Set.finite_univ
        rw [Set.ncard_univ, ← compl_eq_univ_sdiff] at huc
        have hle := Set.ncard_le_ncard hspan (Set.finite_univ.subset (subset_univ _))
        omega
      omega
    have hgr : ((N ／ K).comap g).E = M.E := by
      ext v; simp [M, N, K, g]
    refine ext_indep hgr fun I _ ↦ ?_
    change ((N ／ K).comap g).Indep I ↔ M.Indep I
    rw [comap_indep_iff, hB₀_basis.contract_indep_iff, unifOn_indep_iff,
      and_iff_right (subset_univ I)]
    have hdisj : Disjoint K (g '' I) := by
      rw [Set.disjoint_left]; rintro e heK ⟨v, -, rfl⟩; exact heK ⟨v, mem_univ v, rfl⟩
    rw [and_iff_left (symPrepend_injective hk τ₀).injOn, and_iff_left hdisj]
    constructor
    · intro hInd
      by_contra hlt
      obtain ⟨J, hJI, hJcard⟩ :=
        Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.mp hlt))
      have hJfin : J.Finite := Set.finite_of_encard_eq_coe hJcard
      have hJncard : J.ncard = 2 := by
        rw [← Nat.cast_inj (R := ℕ∞), hJfin.cast_ncard_eq, hJcard]; rfl
      have hJind : (loopedCompleteGraph V).IsKLSparseSet 1 0 ((g '' J) ∪ B₀) := by
        rw [← bicircularMatroid_indep_iff]
        exact hInd.subset (union_subset_union_left B₀ (image_mono hJI))
      have hdisjJ : Disjoint (g '' J) B₀ := hdisj.symm.mono (image_mono hJI) hB₀_sub
      have hcard_union : ((g '' J) ∪ B₀).ncard = Nat.card V + 1 := by
        rw [Set.ncard_union_eq hdisjJ (hJfin.image g) (Set.toFinite B₀),
          Set.ncard_image_of_injective _ (symPrepend_injective hk τ₀), hJncard, hB₀_card]
        omega
      have hsp := hJind.self_ncard_add_le (Set.Nonempty.mono subset_union_left
        ((Set.ncard_pos hJfin).mp (by omega) |>.image g))
      have hVle : ((loopedCompleteGraph V).edgeVertexSpan ((g '' J) ∪ B₀)).ncard ≤ Nat.card V := by
        rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (subset_univ _) Set.finite_univ
      omega
    · intro hIcard
      rcases Set.encard_le_one_iff_subsingleton.mp hIcard with hsub
      rcases I.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simpa using hB₀_ind
      · have hIeq : I = {v} :=
          Set.Subset.antisymm (fun x hx ↦ hsub hx hv) (singleton_subset_iff.mpr hv)
        subst hIeq; rw [image_singleton, singleton_union]
        by_cases hvu : v = u
        · subst hvu
          refine bicircularMatroid_indep_of_subset_diag V fun e he ↦ ?_
          rcases mem_insert_iff.mp he with rfl | ⟨w, _, rfl⟩
          · refine (mem_diagSetSym).mpr ⟨v, Sym.ext ?_⟩
            rw [coe_symPrepend, coe_symSingleton, Sym.coe_replicate]; rfl
          · exact (mem_diagSetSym).mpr ⟨w, rfl⟩
        · rw [bicircularMatroid_indep_iff, Graph.isKLSparseSet_iff]
          refine ⟨subset_univ _, Set.toFinite _, fun F' hF' hF'ne ↦ ?_⟩
          rw [Nat.add_zero, Nat.one_mul]
          by_cases hgv : g v ∈ F'
          · let F'' := F' \ {g v}
            have hF''sub : F'' ⊆ B₀ := fun x ⟨hxF', hne⟩ ↦
              (mem_insert_iff.mp (hF' hxF')).resolve_left hne
            have hspan'' := edgeVertexSpan_diag_subset V
              (hF''sub.trans fun _ ⟨w, _, hw⟩ ↦ (mem_diagSetSym).mpr ⟨w, hw.symm⟩)
            have hu_not : u ∉ (loopedCompleteGraph V).edgeVertexSpan F'' := by
              rw [loopedCompleteGraph_edgeVertexSpan]; rintro ⟨f, hf, huf⟩
              obtain ⟨w, hw, rfl⟩ := hF''sub hf; exact hw (Sym.mem_replicate.mp huf).2.symm
            have hu_in : u ∈ (loopedCompleteGraph V).edgeVertexSpan F' := by
              rw [loopedCompleteGraph_edgeVertexSpan]
              exact ⟨g v, hgv, (mem_symPrepend hk).mpr (Or.inr (by simp [τ₀]))⟩
            have hVsub : insert u ((loopedCompleteGraph V).edgeVertexSpan F'') ⊆
                (loopedCompleteGraph V).edgeVertexSpan F' :=
              insert_subset hu_in ((loopedCompleteGraph V).edgeVertexSpan_mono sdiff_subset)
            have hF''card : F''.ncard + 1 = F'.ncard :=
              Set.ncard_sdiff_singleton_add_one hgv (Set.toFinite F')
            have h1 := Set.ncard_le_ncard hspan''
              ((Set.toFinite ((loopedCompleteGraph V).edgeVertexSpan F'')).image (Sym.replicate 2))
            rw [Set.ncard_image_of_injective _ (Sym.replicate_right_injective (by omega))] at h1
            have h2 := Set.ncard_le_ncard hVsub (Set.toFinite _)
            rw [Set.ncard_insert_of_notMem hu_not (Set.toFinite _)] at h2
            omega
          · have hF'sub : F' ⊆ B₀ := fun x hxF' ↦
              (mem_insert_iff.mp (hF' hxF')).resolve_left fun heq ↦ hgv (heq ▸ hxF')
            have hInd' := bicircularMatroid_indep_of_subset_diag V
              (hF'sub.trans fun _ ⟨w, _, hw⟩ ↦ (mem_diagSetSym).mpr ⟨w, hw.symm⟩)
            have hle := (bicircularMatroid_indep_iff V |>.mp hInd').self_ncard_add_le hF'ne
            rw [Nat.add_zero, Nat.one_mul] at hle
            exact hle
  · have hV1 : Nat.card V ≤ 1 := by omega
    have hMfree : M = freeOn (Set.univ : Set V) := unifOn_univ_one_eq_freeOn V hV1
    refine ⟨fun τ hτ ↦ ?_, fun τ v _ ↦ ?_⟩
    · exfalso
      obtain ⟨u, huτ⟩ := Sym.exists_mem τ
      have hu := hτ u huτ
      dsimp only [M] at hMfree
      rw [hMfree] at hu
      have hcol_u : (freeOn (Set.univ : Set V)).IsColoop u :=
        isColoop_iff_forall_mem_isBase.mpr fun B hB ↦
          (hB.eq_of_subset_indep (freeOn_indep_iff.mpr (subset_univ _)) hB.subset_ground) ▸
            mem_univ u
      exact hu.2 hcol_u
    · have hsub : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hV1
      have hB : N.IsBase (diagSetSym V) := bicircularMatroid_isBase_diagSetSym V
      have hU : diagSetSym V = Set.univ := by
        ext e; simp only [mem_diagSetSym, mem_univ, iff_true]
        obtain ⟨a, r, rfl⟩ := Sym.exists_eq_cons_of_succ e
        obtain ⟨b, t, rfl⟩ := Sym.exists_eq_cons_of_succ r
        rw [Sym.eq_nil_of_card_zero t, Subsingleton.elim b a]; exact ⟨a, rfl⟩
      rw [hU] at hB
      exact isColoop_iff_forall_mem_isBase.mpr fun B' hB' ↦
        (hB'.eq_of_subset_indep hB.indep
          (by rw [← bicircularMatroid_ground V]; exact hB'.subset_ground)) ▸ mem_univ _

/-- `(bicircularMatroid V)✶` is a second symmetric power of `unifOn Set.univ (Nat.card V - 1)`. -/
theorem bicircularMatroid_dual_isSymPower (V : Type*) [Finite V] :
    IsSymPower (bicircularMatroid V)✶ (unifOn Set.univ (Nat.card V - 1)) (by omega) := by
  have hM : (unifOn (Set.univ : Set V) 1)✶ = unifOn Set.univ (Nat.card V - 1) :=
    unifOn_univ_one_dual_eq V
  rw [← hM]
  refine ⟨multilinearity_symQPower_two ?_, ?_⟩
  · exact (dualMultilinearity_iff_dual (bicircularMatroid_ground V) (by omega)).mp
      (bicircularMatroid_dualMultilinearity V)
  · exact (rrp_iff_dual_spRankProp (unifOn_ground _ _) (bicircularMatroid_ground V)).mp
      (bicircularMatroid_rrp V)

end Bicircular

section Incidence

/-- The incidence support family `α ↦ { β ∈ Sym_k(V) | α ∣ β }` for `α : Sym V (k - 1)`. -/
def incidenceSupport (V : Type*) (k : ℕ) (hk : 1 ≤ k) : Sym V (k - 1) → Set (Sym V k) :=
  fun α ↦ symSlice hk α Set.univ

@[simp]
lemma mem_incidenceSupport {V : Type*} {k : ℕ} (hk : 1 ≤ k) (α : Sym V (k - 1)) (β : Sym V k) :
    β ∈ incidenceSupport V k hk α ↔ IsSubword α β :=
  mem_symSlice_univ_iff hk

lemma incidenceSupport_eq_symSlice {V : Type*} {k : ℕ} (hk : 1 ≤ k) (α : Sym V (k - 1)) :
    incidenceSupport V k hk α = symSlice hk α Set.univ := rfl

/-- The `k`-th bipartite incidence graph `B_{n,k}` on `Sym V (k - 1) ⊕ Sym V k`, in which
`(α, β)` is an edge whenever `IsSubword α β`. -/
def incidenceGraph (V : Type*) (k : ℕ) (hk : 1 ≤ k) :
    Graph (Sym V (k - 1) ⊕ Sym V k) (Sym V (k - 1) × Sym V k) where
  vertexSet := Set.univ
  edgeSet := { e | e.2 ∈ incidenceSupport V k hk e.1 }
  IsLink e x y := e.2 ∈ incidenceSupport V k hk e.1 ∧
    ((x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨ (x = Sum.inr e.2 ∧ y = Sum.inl e.1))
  isLink_symm _ _ := { symm := fun _ _ h ↦
    ⟨h.1, h.2.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩ }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨Sum.inl e.1, Sum.inr e.2, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h⟩ ↦ h.1⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp]
lemma incidenceGraph_vertexSet (V : Type*) (k : ℕ) (hk : 1 ≤ k) :
    V(incidenceGraph V k hk) = Set.univ := rfl

@[simp]
lemma incidenceGraph_edgeSet (V : Type*) (k : ℕ) (hk : 1 ≤ k) :
    E(incidenceGraph V k hk) = { e : Sym V (k - 1) × Sym V k | IsSubword e.1 e.2 } := by
  ext e; simp [incidenceGraph]

@[simp]
lemma incidenceGraph_isLink (V : Type*) (k : ℕ) (hk : 1 ≤ k)
    (e : Sym V (k - 1) × Sym V k) (x y : Sym V (k - 1) ⊕ Sym V k) :
    (incidenceGraph V k hk).IsLink e x y ↔ IsSubword e.1 e.2 ∧
      ((x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨ (x = Sum.inr e.2 ∧ y = Sum.inl e.1)) := by
  simp [incidenceGraph]

/-- Canonical vertex bipartition `(Sym V (k - 1), Sym V k)` of `incidenceGraph V k hk`. -/
theorem incidenceGraph_isBipartiteWith (V : Type*) (k : ℕ) (hk : 1 ≤ k) :
    (incidenceGraph V k hk).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  vertexSet_subset := by
    rintro (α | β) -
    · exact Or.inl ⟨α, rfl⟩
    · exact Or.inr ⟨β, rfl⟩
  mem_of_isLink e x y he := by
    rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨⟨e.1, rfl⟩, ⟨e.2, rfl⟩⟩
    · exact Or.inr ⟨⟨e.2, rfl⟩, ⟨e.1, rfl⟩⟩

theorem incidenceGraph_isBipartite (V : Type*) (k : ℕ) (hk : 1 ≤ k) :
    (incidenceGraph V k hk).IsBipartite :=
  (Graph.isBipartite_def _).mpr
    ⟨Set.range Sum.inl, Set.range Sum.inr, incidenceGraph_isBipartiteWith V k hk⟩

/-- The `k`-th incidence matroid `M(B_{n,k})` on `Sym V k`, defined as the transversal matroid
represented by `incidenceSupport V k hk`. -/
def incidenceMatroid (V : Type*) [Finite V] (k : ℕ) (hk : 1 ≤ k) : Matroid (Sym V k) :=
  Matroid.transversalMatroid Set.univ (incidenceSupport V k hk)

lemma incidenceMatroid_def (V : Type*) [Finite V] (k : ℕ) (hk : 1 ≤ k) :
    incidenceMatroid V k hk = Matroid.transversalMatroid Set.univ (incidenceSupport V k hk) := rfl

@[simp]
lemma incidenceMatroid_ground (V : Type*) [Finite V] (k : ℕ) (hk : 1 ≤ k) :
    (incidenceMatroid V k hk).E = Set.univ := rfl

@[simp]
lemma incidenceMatroid_indep_iff (V : Type*) [Finite V] (k : ℕ) (hk : 1 ≤ k)
    {I : Set (Sym V k)} :
    (incidenceMatroid V k hk).Indep I ↔
      Matroid.IsPartialTransversal (incidenceSupport V k hk) I := by
  rw [incidenceMatroid_def, transversalMatroid_indep_iff, and_iff_right (subset_univ I)]

/-- For `k = 1`, the incidence matroid `incidenceMatroid V 1 le_rfl` coincides with
`unifOn Set.univ 1`. -/
theorem incidenceMatroid_one (V : Type*) [Finite V] :
    incidenceMatroid V 1 le_rfl = unifOn Set.univ 1 := by
  refine ext_indep rfl fun I _ ↦ ?_
  rw [incidenceMatroid_indep_iff, isPartialTransversal_def, unifOn_indep_iff,
    and_iff_right (subset_univ I)]
  have hsub0 : Subsingleton (Sym V (1 - 1)) :=
    ⟨fun a b ↦ (Sym.eq_nil_of_card_zero a).trans (Sym.eq_nil_of_card_zero b).symm⟩
  constructor
  · rintro ⟨g, hg, -⟩
    have hsub : Subsingleton I := ⟨fun a b ↦ hg (Subsingleton.elim (g a) (g b))⟩
    exact Set.encard_le_one_iff_subsingleton.mpr fun a ha b hb ↦
      congrArg Subtype.val (hsub.elim ⟨a, ha⟩ ⟨b, hb⟩)
  · intro hle
    have hsub : I.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hle
    have : Subsingleton I := ⟨fun a b ↦ Subtype.ext (hsub a.2 b.2)⟩
    exact ⟨fun _ ↦ Sym.nil, fun a b _ ↦ Subsingleton.elim a b,
      fun a ↦ (mem_incidenceSupport le_rfl _ _).mpr (isSubword_zero Sym.nil a.1)⟩

/-- On a nonempty finite set `V`, the rank of `incidenceMatroid V k hk` equals
`Nat.card (Sym V (k - 1))` (`\eqref{eq:rank_1}`). -/
theorem incidenceMatroid_rank (V : Type*) [Finite V] [Nonempty V] (k : ℕ) (hk : 1 ≤ k) :
    (incidenceMatroid V k hk).rank = Nat.card (Sym V (k - 1)) := by
  apply le_antisymm
  · exact transversalMatroid_rank_le Set.univ (incidenceSupport V k hk)
  · obtain ⟨v⟩ := ‹Nonempty V›
    let f : Sym V (k - 1) → Sym V k := fun α ↦ symPrepend hk α v
    have hfinj : Injective f := fun α₁ α₂ h ↦ by
      have hm : (α₁ : Multiset V) = (α₂ : Multiset V) := by
        simpa only [f, ← Sym.coe_inj, coe_symPrepend, Multiset.cons_inj_right] using h
      exact Sym.ext hm
    let αx : Set.range f → Sym V (k - 1) := fun x ↦ x.2.choose
    have hαx : ∀ x : Set.range f, f (αx x) = x.1 := fun x ↦ x.2.choose_spec
    have hI_ind : (incidenceMatroid V k hk).Indep (Set.range f) := by
      rw [incidenceMatroid_indep_iff, isPartialTransversal_def]
      refine ⟨αx, fun x y heq ↦ Subtype.ext ?_, fun x ↦ ?_⟩
      · rw [← hαx x, ← hαx y, heq]
      · rw [mem_incidenceSupport, ← hαx x]
        exact isSubword_symPrepend_left hk _ v
    have hle : (incidenceMatroid V k hk).rk (Set.range f) ≤ (incidenceMatroid V k hk).rank :=
      (incidenceMatroid V k hk).rk_le_rank (Set.range f)
    rwa [hI_ind.rk_eq_ncard, Set.ncard_range_of_injective hfinj] at hle

private lemma binomDiff_one_eq_choose (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    binomDiff n k 1 = (n + (k - 1) - 1).choose (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [binomDiff_def]
  have h1 : m + 1 + (j + 1) - 1 = m + j + 1 := by omega
  have h2 : m + 1 - 1 + (j + 1) - 1 = m + j := by omega
  have h3 : m + 1 + (j + 1 - 1) - 1 = m + j := by omega
  have h4 : j + 1 - 1 = j := by omega
  rw [h1, h2, h3, h4, Nat.choose_succ_succ (m + j) j]
  omega

/-- For all `k ≥ 1`, `incidenceMatroid V k hk` satisfies the Rigidity Rank Property (`RRP`) with
respect to `unifOn Set.univ 1`. -/
theorem incidenceMatroid_rrp (V : Type*) [Finite V] (k : ℕ) (hk : 1 ≤ k) :
    RRP (incidenceMatroid V k hk) (unifOn Set.univ 1) := by
  change (incidenceMatroid V k hk).rank =
    binomDiff (Nat.card V) k (unifOn (Set.univ : Set V) 1).rank
  by_cases hV : IsEmpty V
  · have hcard0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (Or.inl hV)
    have hSymEmpty : IsEmpty (Sym V k) := ⟨fun s ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨v, _⟩ := Sym.exists_mem s
      exact hV.false v⟩
    have hrN : (incidenceMatroid V k hk).rank = 0 := by
      rw [rank_def, eRank_def, incidenceMatroid_ground,
        show (Set.univ : Set (Sym V k)) = ∅ from
          Set.eq_empty_of_forall_notMem fun s _ ↦ hSymEmpty.false s]
      simp
    have hrM : (unifOn (Set.univ : Set V) 1).rank = 0 := by
      rw [rank_def, unifOn_eRank_eq, ← Set.finite_univ.cast_ncard_eq, Set.ncard_univ, hcard0]
      simp
    rw [hrN, hrM, binomDiff_zero_right]
  · have hne : Nonempty V := not_isEmpty_iff.mp hV
    have hpos : 1 ≤ Nat.card V :=
      Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨hne, ‹Finite V›⟩)
    rw [incidenceMatroid_rank V k hk, Sym.natCard_sym_eq_choose,
      unifOn_univ_one_rank_of_nonempty V, binomDiff_one_eq_choose (Nat.card V) k hpos hk]

private lemma comap_contract_image_eq {α β : Type*} {M : Matroid β} {f : α → β}
    (hf : Injective f) (hME : M.E = Set.range f) (K : Set α) :
    (M ／ (f '' K)).comap f = M.comap f ／ K := by
  obtain ⟨B, hB⟩ := (M.comap f).exists_isBasis K (by simp [hME])
  have hB' : M.IsBasis (f '' B) (f '' K) := (comap_isBasis_iff.mp hB).1
  refine ext_indep (by ext x; simp [hME, hf.mem_set_image]) fun I _ ↦ ?_
  rw [comap_indep_iff, hB'.contract_indep_iff, hB.contract_indep_iff, comap_indep_iff,
    ← Set.image_union, and_iff_left hf.injOn, and_iff_left hf.injOn]
  constructor
  · rintro ⟨hInd, hDisj⟩; refine ⟨hInd, ?_⟩
    rw [Set.disjoint_left] at hDisj ⊢; exact fun x hxK hxI ↦ hDisj ⟨x, hxK, rfl⟩ ⟨x, hxI, rfl⟩
  · rintro ⟨hInd, hDisj⟩; refine ⟨hInd, ?_⟩
    rw [Set.disjoint_left] at hDisj ⊢; rintro _ ⟨x, hxK, rfl⟩ ⟨y, hyI, hyx⟩
    exact hDisj hxK ((hf hyx) ▸ hyI)

private lemma symOn_compl_singleton_eq_compl_range_symConcat {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    (v : V) :
    symOn ({v}ᶜ : Set V) k =
      (Set.range (symConcat (Nat.add_sub_cancel' hk) (symSingleton v)))ᶜ := by
  classical
  ext s
  simp only [mem_symOn, mem_compl_iff, mem_singleton_iff, mem_range, not_exists]
  constructor
  · intro hs β hβ
    have hv : v ∈ s := by
      rw [← hβ]; exact mem_symConcat.mpr (Or.inl (mem_symSingleton.mpr rfl))
    exact hs v hv rfl
  · intro hs u hu huv
    subst huv
    have hu' : u ∈ (s : Multiset V) := Sym.mem_coe.mpr hu
    have hcard : Multiset.card ((s : Multiset V).erase u) = k - 1 := by
      rw [Multiset.card_erase_of_mem hu', Sym.card_coe, Nat.pred_eq_sub_one]
    refine hs (Sym.mk _ hcard) (Sym.ext ?_)
    rw [coe_symConcat, coe_symSingleton, Sym.coe_mk, Multiset.singleton_add]
    exact Multiset.cons_erase hu'

private lemma incidenceMatroid_cast_indep {V : Type*} [Finite V] {k k' : ℕ}
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (heq : k = k') (J : Set (Sym V k)) :
    (incidenceMatroid V k' hk').Indep (Sym.cast heq '' J) ↔ (incidenceMatroid V k hk).Indep J := by
  subst heq; simp

/-- Single-letter contraction equivalence for `incidenceMatroid V k`: for `2 ≤ k` and `v : V`,
contracting `symOn ({v}ᶜ) k` from `incidenceMatroid V k hk` and pulling back along
`β ↦ v ⋅ β` yields `incidenceMatroid V (k - 1)`. -/
theorem incidenceMatroid_contract_single (V : Type*) [Finite V] {k : ℕ} (hk : 2 ≤ k) (v : V) :
    ((incidenceMatroid V k (by omega)) ／ symOn ({v}ᶜ) k).comap
        (symConcat (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symSingleton v)) =
      incidenceMatroid V (k - 1) (by omega) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hk2 : 1 ≤ k - 1 := by omega
  let g : Sym V (k - 1) → Sym V k := symConcat (Nat.add_sub_cancel' hk1) (symSingleton v)
  let C : Set (Sym V k) := symOn ({v}ᶜ) k
  let L₀ : Set (Sym V (k - 1)) := symOn ({v}ᶜ) (k - 1)
  have hC_eq : C = (Set.range g)ᶜ := symOn_compl_singleton_eq_compl_range_symConcat hk1 v
  have hg_inj : Injective g := fun _ _ h ↦ (symConcat_inj_right _ _).mp h
  have hg_mem : ∀ β : Sym V (k - 1), v ∈ g β := fun β ↦
    mem_symConcat.mpr (Or.inl (mem_symSingleton.mpr rfl))
  have hC_avoid : ∀ β ∈ C, v ∉ β := fun β hβ hv ↦ hβ v hv rfl
  have hno_edge : ∀ α : Sym V (k - 1), v ∈ α → ∀ β ∈ C, ¬ IsSubword α β :=
    fun α hα β hβ hsub ↦ hC_avoid β hβ (hsub.mem hα)
  by_cases hsub : Subsingleton V
  · have hC0 : C = ∅ := Set.eq_empty_of_forall_notMem fun s hs ↦ by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨u, hu⟩ := Sym.exists_mem (Sym.cast hm s)
      have hu' : u ∈ s := by rw [← Sym.mem_coe, ← Sym.coe_cast, Sym.mem_coe]; exact hu
      exact hs u hu' (Subsingleton.elim u v)
    change ((incidenceMatroid V k hk1 ／ C).comap g) = incidenceMatroid V (k - 1) hk2
    rw [hC0, contract_empty]
    refine ext_indep (by ext x; simp) fun I _ ↦ ?_
    rw [comap_indep_iff, and_iff_left hg_inj.injOn]
    have h_univ : ∀ {n : ℕ} (s : Sym V n), s = Sym.replicate n v := fun s ↦
      Sym.eq_replicate.mpr fun u _ ↦ Subsingleton.elim u v
    rcases I.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · simp
    · have hIeq : I = {Sym.replicate (k - 1) v} := Set.Subset.antisymm
        (fun x _ ↦ h_univ x) (singleton_subset_iff.mpr ((h_univ β₀) ▸ hβ₀))
      subst hIeq
      rw [image_singleton, incidenceMatroid_indep_iff, incidenceMatroid_indep_iff,
        isPartialTransversal_singleton_iff, isPartialTransversal_singleton_iff]
      refine iff_of_true ⟨Sym.replicate (k - 1) v, ?_⟩ ⟨Sym.replicate (k - 2) v, ?_⟩
      · rw [mem_incidenceSupport, h_univ (g (Sym.replicate (k - 1) v)),
          ← h_univ (symPrepend hk1 (Sym.replicate (k - 1) v) v)]
        exact isSubword_symPrepend_left hk1 (Sym.replicate (k - 1) v) v
      · rw [mem_incidenceSupport, h_univ (Sym.replicate (k - 1) v),
          ← h_univ (symPrepend hk2 (Sym.replicate (k - 2) v) v)]
        exact isSubword_symPrepend_left hk2 (Sym.replicate (k - 2) v) v
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨w, hw⟩ := exists_ne v
    let f : Sym V (k - 1) → Sym V k := fun α ↦ symPrepend hk1 α w
    have hfinj : Injective f := fun α₁ α₂ heq ↦ by
      have hm : (α₁ : Multiset V) = (α₂ : Multiset V) := by
        simpa only [f, ← Sym.coe_inj, coe_symPrepend, Multiset.cons_inj_right] using heq
      exact Sym.ext hm
    let B₀ : Set (Sym V k) := f '' L₀
    have hB₀_sub : B₀ ⊆ C := by
      rintro _ ⟨α, hα, rfl⟩ u hu hvu; subst hvu
      rcases (mem_symPrepend hk1).mp hu with rfl | huα
      · exact hw rfl
      · exact hα u huα rfl
    have hB₀_ind : (incidenceMatroid V k hk1).Indep B₀ := by
      rw [incidenceMatroid_indep_iff, isPartialTransversal_def]
      let αy : B₀ → Sym V (k - 1) := fun y ↦ y.2.choose
      have hαy : ∀ y : B₀, αy y ∈ L₀ ∧ f (αy y) = y.1 := fun y ↦ y.2.choose_spec
      refine ⟨αy, fun y₁ y₂ heq ↦ Subtype.ext ?_, fun y ↦ ?_⟩
      · rw [← (hαy y₁).2, ← (hαy y₂).2, heq]
      · rw [mem_incidenceSupport, ← (hαy y).2]
        exact isSubword_symPrepend_left hk1 _ w
    have hB₀_card : B₀.ncard = L₀.ncard := Set.ncard_image_of_injective L₀ hfinj
    have hB₀_basis : (incidenceMatroid V k hk1).IsBasis B₀ C := by
      refine hB₀_ind.isBasis_of_forall_insert hB₀_sub fun e ⟨heC, heB₀⟩ ↦ ?_
      rw [dep_iff, incidenceMatroid_ground]
      refine ⟨fun hins ↦ ?_, subset_univ _⟩
      rw [incidenceMatroid_indep_iff, isPartialTransversal_def] at hins
      obtain ⟨φ, hφ_inj, hφ_mem⟩ := hins
      have hφ_L₀ : ∀ y : ↑(insert e B₀), φ y ∈ L₀ := fun y u hu huv ↦ by
        subst huv
        exact hno_edge (φ y) hu y.1
          ((mem_insert_iff.mp y.2).elim (fun h ↦ h.symm ▸ heC) (fun hy ↦ hB₀_sub hy))
          ((mem_incidenceSupport hk1 _ _).mp (hφ_mem y))
      let ψ₀ : Sym V k → Sym V (k - 1) := fun y ↦
        if hy : y ∈ insert e B₀ then φ ⟨y, hy⟩ else Sym.replicate (k - 1) v
      have hψ₀_mem : ∀ y ∈ insert e B₀, ψ₀ y ∈ L₀ := fun y hy ↦ by
        dsimp only [ψ₀]; split_ifs; exact hφ_L₀ ⟨y, hy⟩
      have hψ₀_inj : (insert e B₀).InjOn ψ₀ := fun a ha b hb hab ↦ by
        dsimp only [ψ₀] at hab; split_ifs at hab; exact Subtype.mk.inj (hφ_inj hab)
      have hle := Set.ncard_le_ncard_of_injOn ψ₀ hψ₀_mem hψ₀_inj (Set.toFinite L₀)
      rw [Set.ncard_insert_of_notMem heB₀ (Set.toFinite B₀), hB₀_card] at hle; omega
    have hground : (((incidenceMatroid V k hk1) ／ C).comap g).E =
        (incidenceMatroid V (k - 1) hk2).E := by
      rw [comap_ground_eq, contract_ground, incidenceMatroid_ground, hC_eq,
        compl_eq_univ_sdiff, sdiff_sdiff_cancel_left (subset_univ _), preimage_range,
        incidenceMatroid_ground]
    refine ext_indep hground fun I _ ↦ ?_
    rw [comap_indep_iff, hB₀_basis.contract_indep_iff, and_iff_left hg_inj.injOn]
    have hdisj : Disjoint C (g '' I) := by
      rw [Set.disjoint_left]; rintro e heC ⟨β, -, rfl⟩; exact hC_avoid _ heC (hg_mem β)
    rw [and_iff_left hdisj]
    constructor
    · intro hInd
      rw [incidenceMatroid_indep_iff, isPartialTransversal_def] at hInd
      obtain ⟨φ, hφ_inj, hφ_mem⟩ := hInd
      let ψB : B₀ → L₀ := fun y ↦ ⟨φ ⟨y.1, Or.inr y.2⟩, fun u hu huv ↦ by
        subst huv
        exact hno_edge _ hu y.1 (hB₀_sub y.2)
          ((mem_incidenceSupport hk1 _ _).mp (hφ_mem ⟨y.1, Or.inr y.2⟩))⟩
      have hψB_inj : Injective ψB := fun a b hab ↦
        Subtype.ext (Subtype.mk.inj (hφ_inj (Subtype.mk.inj hab)))
      let _ : Fintype B₀ := Fintype.ofFinite _
      let _ : Fintype L₀ := Fintype.ofFinite _
      have hcardBL : Fintype.card B₀ = Fintype.card L₀ := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
          Nat.card_coe_set_eq, hB₀_card]
      have hψB_surj : Surjective ψB :=
        ((Fintype.bijective_iff_injective_and_card ψB).mpr ⟨hψB_inj, hcardBL⟩).2
      have hv_mem : ∀ β : I, v ∈ φ ⟨g β.1, Or.inl ⟨β.1, β.2, rfl⟩⟩ := fun β ↦ by
        by_contra hv_not
        obtain ⟨y, hy⟩ := hψB_surj ⟨_, fun u hu huv ↦ by
          rw [huv] at hu; exact hv_not hu⟩
        have hmem_eq : g β.1 = y.1 := (congrArg Subtype.val (hφ_inj (Subtype.mk.inj hy))).symm
        exact hdisj.notMem_of_mem_left (hB₀_sub y.2) ⟨β.1, β.2, hmem_eq⟩
      let τ : I → Sym V (k - 2) := fun β ↦
        ⟨(φ ⟨g β.1, Or.inl ⟨β.1, β.2, rfl⟩⟩ : Multiset V).erase v, by
          rw [Multiset.card_erase_of_mem (Sym.mem_coe.mpr (hv_mem β)), Sym.card_coe,
            Nat.pred_eq_sub_one]; omega⟩
      have hτ_eq : ∀ β : I, symConcat (by omega : 1 + (k - 2) = k - 1) (symSingleton v)
          (τ β) = φ ⟨g β.1, Or.inl ⟨β.1, β.2, rfl⟩⟩ := fun β ↦ Sym.ext <| by
        rw [coe_symConcat, coe_symSingleton, Sym.coe_mk, Multiset.singleton_add]
        exact Multiset.cons_erase (Sym.mem_coe.mpr (hv_mem β))
      rw [incidenceMatroid_indep_iff, isPartialTransversal_def]
      refine ⟨τ, fun a b hab ↦ Subtype.ext ?_, fun β ↦ ?_⟩
      · have h1 := congrArg
          (symConcat (by omega : 1 + (k - 2) = k - 1) (symSingleton v)) hab
        rw [hτ_eq a, hτ_eq b] at h1; exact hg_inj (Subtype.mk.inj (hφ_inj h1))
      · rw [mem_incidenceSupport, isSubword_def]
        have hsub' := (mem_incidenceSupport hk1 _ _).mp (hφ_mem ⟨g β.1, Or.inl ⟨β.1, β.2, rfl⟩⟩)
        rw [isSubword_def, ← hτ_eq β, coe_symConcat, coe_symConcat] at hsub'
        exact (add_le_add_iff_left _).mp hsub'
    · intro hInd
      rw [incidenceMatroid_indep_iff, isPartialTransversal_def] at hInd
      obtain ⟨t, ht_inj, ht_mem⟩ := hInd
      rw [incidenceMatroid_indep_iff, isPartialTransversal_def]
      have hyB : ∀ y : ↑(g '' I ∪ B₀), (¬ ∃ β : I, g β.1 = y.1) → ∃ α ∈ L₀, f α = y.1 :=
        fun y hy ↦ y.2.elim (fun ⟨β, hβ, heq⟩ ↦ (hy ⟨⟨β, hβ⟩, heq⟩).elim) id
      let φ : ↑(g '' I ∪ B₀) → Sym V (k - 1) := fun y ↦
        if hy : ∃ β : I, g β.1 = y.1 then
          symConcat (by omega : 1 + (k - 2) = k - 1) (symSingleton v) (t hy.choose)
        else (hyB y hy).choose
      have hφ_v : ∀ y (hy : ¬ ∃ β : I, g β.1 = y.1), φ y ∈ L₀ := fun y hy ↦ by
        dsimp only [φ]
        rw [dite_eq_right hy]
        exact (hyB y hy).choose_spec.1
      refine ⟨φ, fun y₁ y₂ heq ↦ Subtype.ext ?_, fun y ↦ ?_⟩
      · by_cases h₁ : ∃ β : I, g β.1 = y₁.1 <;> by_cases h₂ : ∃ β : I, g β.1 = y₂.1
        · dsimp only [φ] at heq
          rw [dite_eq_left h₁, dite_eq_left h₂] at heq
          rw [← h₁.choose_spec, ← h₂.choose_spec, ht_inj ((symConcat_inj_right _ _).mp heq)]
        · exfalso
          have hv1 : v ∈ φ y₁ := by
            dsimp only [φ]; rw [dite_eq_left h₁]
            exact mem_symConcat.mpr (Or.inl (mem_symSingleton.mpr rfl))
          exact hφ_v y₂ h₂ v (heq ▸ hv1) rfl
        · exfalso
          have hv2 : v ∈ φ y₂ := by
            dsimp only [φ]; rw [dite_eq_left h₂]
            exact mem_symConcat.mpr (Or.inl (mem_symSingleton.mpr rfl))
          exact hφ_v y₁ h₁ v (heq.symm ▸ hv2) rfl
        · dsimp only [φ] at heq
          rw [dite_eq_right h₁, dite_eq_right h₂] at heq
          rw [← (hyB y₁ h₁).choose_spec.2, ← (hyB y₂ h₂).choose_spec.2, heq]
      · by_cases hy : ∃ β : I, g β.1 = y.1
        · dsimp only [φ]
          rw [dite_eq_left hy, mem_incidenceSupport, isSubword_def, coe_symConcat]
          conv_rhs => rw [← hy.choose_spec]; dsimp only [g]; rw [coe_symConcat]
          exact add_le_add_right ((mem_incidenceSupport hk2 _ _).mp (ht_mem hy.choose)) _
        · dsimp only [φ]
          rw [dite_eq_right hy, mem_incidenceSupport]
          conv_rhs => rw [← (hyB y hy).choose_spec.2]
          exact isSubword_symPrepend_left hk1 _ w

/-- `symPrepend` formulation of single-letter contraction for `incidenceMatroid V k`:
for `2 ≤ k` and `v : V`, pulling back `(incidenceMatroid V k hk) ／ symOn ({v}ᶜ) k` along
`β ↦ symPrepend hk β v` yields `incidenceMatroid V (k - 1)`. -/
theorem incidenceMatroid_contract_single_prepend (V : Type*) [Finite V] {k : ℕ} (hk : 2 ≤ k)
    (v : V) :
    ((incidenceMatroid V k (by omega)) ／ symOn ({v}ᶜ) k).comap
        (fun β ↦ symPrepend (by omega : 1 ≤ k) β v) =
      incidenceMatroid V (k - 1) (by omega) := by
  have heq : (fun β ↦ symPrepend (by omega : 1 ≤ k) β v) =
      symConcat (Nat.add_sub_cancel' (by omega : 1 ≤ k)) (symSingleton v) := by
    funext β
    rw [symPrepend_eq_symConcat, ← symSingleton_eq_oneEquiv]
    exact symConcat_comm _ _ _ _
  rw [heq]
  exact incidenceMatroid_contract_single V hk v

private lemma incidenceMatroid_contract_word (V : Type*) [Finite V] :
    ∀ (i k : ℕ) (hk : 1 ≤ k) (hik : i ≤ k - 1) (α : Sym V i),
      ((incidenceMatroid V k hk) ／
        (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) {α} Set.univ)ᶜ).comap
          (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) α) =
        incidenceMatroid V (k - i) (by omega)
  | 0, k, hk, hik, α => by
    have hα : α = Sym.nil := Sym.eq_nil_of_card_zero α
    subst hα
    have hsub : k - 0 = k := Nat.sub_zero k
    have hrange : symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1)))
        {(Sym.nil : Sym V 0)} Set.univ = Set.univ := by
      ext s; simp only [mem_symMul, mem_singleton_iff, mem_univ, iff_true, exists_eq_left]
      exact ⟨Sym.cast hsub.symm s, trivial, Sym.ext (by simp)⟩
    rw [hrange, compl_univ, contract_empty]
    refine ext_indep (by ext x; simp) fun I _ ↦ ?_
    have hinj : Injective (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1)))
        (Sym.nil : Sym V 0)) := fun _ _ h ↦ (symConcat_inj_right _ _).mp h
    rw [comap_indep_iff, and_iff_left hinj.injOn]
    have himg : symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) Sym.nil '' I =
        Sym.cast hsub '' I := by
      ext s; simp only [mem_image]
      exact ⟨by rintro ⟨β, hβ, rfl⟩; exact ⟨β, hβ, Sym.ext (by simp)⟩,
        by rintro ⟨β, hβ, rfl⟩; exact ⟨β, hβ, Sym.ext (by simp)⟩⟩
    rw [himg]
    exact incidenceMatroid_cast_indep (by omega) hk hsub I
  | i + 1, k, hk, hik, α => by
    have hk2 : 2 ≤ k := by omega
    obtain ⟨v, α', rfl⟩ := Sym.exists_eq_cons_of_succ α
    let f₁ : Sym V (k - 1) → Sym V k :=
      symConcat (Nat.add_sub_cancel' hk) (symSingleton v)
    let f₂ : Sym V (k - (i + 1)) → Sym V (k - 1) :=
      symConcat (by omega : i + (k - (i + 1)) = k - 1) α'
    let f : Sym V (k - (i + 1)) → Sym V k :=
      symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) (v ::ₛ α')
    have hf_comp : f = f₁ ∘ f₂ := by
      funext β
      apply Sym.ext
      simp only [f, f₁, f₂, comp_apply, coe_symConcat, coe_symSingleton,
        Sym.coe_cons, ← Multiset.singleton_add, add_assoc]
    have hf₁_inj : Injective f₁ := fun _ _ h ↦ (symConcat_inj_right _ _).mp h
    have hf₂_inj : Injective f₂ := fun _ _ h ↦ (symConcat_inj_right _ _).mp h
    have hK₁ : (Set.range f₁)ᶜ = symOn ({v}ᶜ) k :=
      (symOn_compl_singleton_eq_compl_range_symConcat hk v).symm
    have hK_eq : (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1)))
        {v ::ₛ α'} Set.univ)ᶜ = (Set.range f₁)ᶜ ∪ f₁ '' (Set.range f₂)ᶜ := by
      have hmul_eq : symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1)))
          {v ::ₛ α'} Set.univ = Set.range f := by ext s; simp [f, mem_symMul]
      rw [hmul_eq, hf_comp]
      ext s; simp only [mem_compl_iff, mem_union, mem_image, mem_range, comp_apply]
      constructor
      · intro hs
        by_cases hs₁ : ∃ β, f₁ β = s
        · obtain ⟨β, rfl⟩ := hs₁
          exact Or.inr ⟨β, fun ⟨γ, hγ⟩ ↦ hs ⟨γ, congrArg f₁ hγ⟩, rfl⟩
        · exact Or.inl hs₁
      · rintro (hs₁ | ⟨β, hβ, rfl⟩) ⟨γ, hγ⟩
        · exact hs₁ ⟨f₂ γ, hγ⟩
        · exact hβ ⟨γ, hf₁_inj hγ⟩
    change ((incidenceMatroid V k hk) ／ (symMul _ {v ::ₛ α'} Set.univ)ᶜ).comap f = _
    rw [hK_eq, ← contract_contract, hf_comp]
    have hcomap_comp : ∀ (M : Matroid (Sym V k)),
        (M.comap (f₁ ∘ f₂)) = (M.comap f₁).comap f₂ := fun M ↦ by
      refine ext_indep (by ext x; simp) fun I _ ↦ ?_
      simp only [comap_indep_iff, Set.image_comp]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hf₁_inj.injOn⟩, h2.of_comp⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, hf₁_inj.injOn.comp h2 (Set.mapsTo_image f₂ I)⟩⟩
    rw [hcomap_comp]
    have hME : ((incidenceMatroid V k hk) ／ (Set.range f₁)ᶜ).E = Set.range f₁ := by
      rw [contract_ground, incidenceMatroid_ground, compl_eq_univ_sdiff,
        sdiff_sdiff_cancel_left (subset_univ _)]
    rw [comap_contract_image_eq hf₁_inj hME (Set.range f₂)ᶜ, hK₁,
      incidenceMatroid_contract_single V hk2 v]
    have hik' : i ≤ (k - 1) - 1 := by omega
    have hsub' : (k - 1) - i = k - (i + 1) := by omega
    have hih := incidenceMatroid_contract_word V i (k - 1) (by omega) hik' α'
    have hr₂ : Set.range f₂ =
        symMul (Nat.add_sub_of_le (Nat.le_trans hik' (Nat.sub_le (k - 1) 1)))
          {α'} Set.univ := by
      ext s; simp only [mem_range, mem_symMul, mem_singleton_iff, mem_univ, exists_eq_left]
      exact ⟨by rintro ⟨β, rfl⟩; exact ⟨Sym.cast hsub'.symm β, trivial, Sym.ext (by simp [f₂])⟩,
        by rintro ⟨β, -, rfl⟩; exact ⟨Sym.cast hsub' β, Sym.ext (by simp [f₂])⟩⟩
    rw [← hr₂] at hih
    refine ext_indep (by ext x; simp) fun I _ ↦ ?_
    have hstep := congrArg (fun K ↦ K.Indep (Sym.cast hsub'.symm '' I)) hih
    have hinj' : Injective
        (symConcat (Nat.add_sub_of_le (Nat.le_trans hik' (Nat.sub_le (k - 1) 1))) α') :=
      fun _ _ h ↦ (symConcat_inj_right _ _).mp h
    simp only [comap_indep_iff, and_iff_left hinj'.injOn] at hstep
    rw [comap_indep_iff, and_iff_left hf₂_inj.injOn]
    have himg2 : f₂ '' I =
        symConcat (Nat.add_sub_of_le (Nat.le_trans hik' (Nat.sub_le (k - 1) 1))) α' ''
          (Sym.cast hsub'.symm '' I) := by
      ext s; simp only [mem_image]
      exact ⟨by rintro ⟨β, hβ, rfl⟩; exact ⟨Sym.cast hsub'.symm β, ⟨β, hβ, rfl⟩,
            Sym.ext (by simp [f₂])⟩,
        by rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩; exact ⟨γ, hγ, Sym.ext (by simp [f₂])⟩⟩
    rw [himg2, hstep]
    exact incidenceMatroid_cast_indep (by omega) (by omega) hsub'.symm I

/-- **Theorem `thm:transversal` (dual symmetric Q-power part)**: for every `k ≥ 1`,
`incidenceMatroid V k hk` satisfies `DualSymQPower` with respect to `unifOn Set.univ 1`. -/
theorem incidenceMatroid_dualSymQPower (V : Type*) [Finite V] (k : ℕ) (hk : 1 ≤ k) :
    DualSymQPower (incidenceMatroid V k hk) (unifOn Set.univ 1) hk := by
  let M := unifOn (Set.univ : Set V) 1
  let N := incidenceMatroid V k hk
  refine ⟨fun i hi1 hik α₁ _ α₂ _ ↦ ?_, ?_⟩
  · rw [incidenceMatroid_contract_word V i k hk hik α₁,
      incidenceMatroid_contract_word V i k hk hik α₂]
  · by_cases hV : 2 ≤ Nat.card V
    · have hcol : M.coloops = ∅ := unifOn_univ_one_coloops_of_two_le V hV
      refine ⟨fun τ _ ↦ ?_, fun τ v hv ↦ by rw [hcol] at hv; exact hv.elim⟩
      have heq_slice : (symSlice hk τ Set.univ)ᶜ =
          (symMul (Nat.add_sub_of_le (Nat.sub_le k 1)) {τ} Set.univ)ᶜ := by
        congr 1; ext s
        simp only [mem_symSlice, mem_univ, true_and, mem_symMul, mem_singleton_iff,
          exists_eq_left]
        refine ⟨?_, ?_⟩
        · rintro ⟨v, hv⟩
          exact ⟨Sym.cast (by omega) (symSingleton v), Sym.ext (by
            rw [← hv, symPrepend_eq_symConcat, coe_symConcat, coe_symConcat,
              Sym.coe_cast, symSingleton_eq_oneEquiv])⟩
        · rintro ⟨β, hβ⟩
          exact ⟨Sym.oneEquiv.symm (Sym.cast (by omega) β), Sym.ext (by
            rw [← hβ, symPrepend_eq_symConcat, coe_symConcat, coe_symConcat,
              Equiv.apply_symm_apply, Sym.coe_cast])⟩
      have hsub1 : k - (k - 1) = 1 := by omega
      let emb : V → Sym V (k - (k - 1)) := fun v ↦ Sym.cast hsub1.symm (Sym.oneEquiv v)
      have hemb_inj : Injective emb := fun a b hab ↦ by
        have h1 := congrArg (fun s : Sym V (k - (k - 1)) ↦ (s : Multiset V)) hab
        simp only [emb, Sym.coe_cast] at h1
        exact Sym.oneEquiv.injective (Sym.ext h1)
      have hcomap : ((N ／ (symSlice hk τ Set.univ)ᶜ).comap (symPrepend hk τ)) =
          ((N ／ (symMul (Nat.add_sub_of_le (Nat.sub_le k 1)) {τ} Set.univ)ᶜ).comap
            (symConcat (Nat.add_sub_of_le (Nat.sub_le k 1)) τ)).comap emb := by
        rw [heq_slice]
        have hpx : ∀ x, symPrepend hk τ x =
            symConcat (Nat.add_sub_of_le (Nat.sub_le k 1)) τ (emb x) := fun x ↦ Sym.ext <| by
          rw [symPrepend_eq_symConcat, coe_symConcat, coe_symConcat, Sym.coe_cast]
        have hgr : ((N ／ (symMul (Nat.add_sub_of_le (Nat.sub_le k 1)) {τ} Set.univ)ᶜ).comap
            (symPrepend hk τ)).E =
            (((N ／ (symMul (Nat.add_sub_of_le (Nat.sub_le k 1)) {τ} Set.univ)ᶜ).comap
              (symConcat (Nat.add_sub_of_le (Nat.sub_le k 1)) τ)).comap emb).E := by
          ext x; simp [hpx x]
        refine ext_indep hgr fun I _ ↦ ?_
        simp only [comap_indep_iff]
        have himg : symPrepend hk τ '' I =
            symConcat (Nat.add_sub_of_le (Nat.sub_le k 1)) τ '' (emb '' I) := by
          ext s; simp only [mem_image]
          exact ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨emb v, ⟨v, hv, rfl⟩, (hpx v).symm⟩,
            by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, hpx v⟩⟩
        have hinj_c : Injective (symConcat (Nat.add_sub_of_le (Nat.sub_le k 1)) τ) :=
          fun _ _ h ↦ (symConcat_inj_right _ _).mp h
        rw [himg, and_iff_left (symPrepend_injective hk τ).injOn,
          and_iff_left hemb_inj.injOn, and_iff_left hinj_c.injOn]
      rw [hcomap, incidenceMatroid_contract_word V (k - 1) k hk le_rfl τ]
      have hgr2 : ((incidenceMatroid V (k - (k - 1)) (by omega)).comap emb).E = M.E := by
        ext x; simp [M]
      refine ext_indep hgr2 fun I _ ↦ ?_
      have hemb_img : emb '' I = Sym.cast hsub1.symm '' (Sym.oneEquiv '' I) := by
        ext s; simp only [mem_image]
        exact ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨Sym.oneEquiv v, ⟨v, hv, rfl⟩, rfl⟩,
          by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩⟩
      rw [comap_indep_iff, and_iff_left hemb_inj.injOn, hemb_img,
        incidenceMatroid_cast_indep (by omega) (by omega) hsub1.symm (Sym.oneEquiv '' I),
        incidenceMatroid_indep_iff, isPartialTransversal_def, unifOn_indep_iff,
        and_iff_right (subset_univ I)]
      have hsub0 : Subsingleton (Sym V (1 - 1)) :=
        ⟨fun a b ↦ (Sym.eq_nil_of_card_zero a).trans (Sym.eq_nil_of_card_zero b).symm⟩
      constructor
      · rintro ⟨g, hg, -⟩
        have hsub : Subsingleton (Sym.oneEquiv '' I) :=
          ⟨fun a b ↦ hg (Subsingleton.elim (g a) (g b))⟩
        have hsubI : Subsingleton I := ⟨fun a b ↦ Subtype.ext (Sym.oneEquiv.injective
          (Subtype.mk.inj (hsub.elim ⟨_, a.1, a.2, rfl⟩ ⟨_, b.1, b.2, rfl⟩)))⟩
        exact Set.encard_le_one_iff_subsingleton.mpr fun a ha b hb ↦
          congrArg Subtype.val (hsubI.elim ⟨a, ha⟩ ⟨b, hb⟩)
      · intro hle
        have hsubI : I.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hle
        have : Subsingleton (Sym.oneEquiv '' I) :=
          ⟨fun ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ ↦ by simp [hsubI ha hb]⟩
        exact ⟨fun _ ↦ Sym.nil, fun a b _ ↦ Subsingleton.elim a b,
          fun a ↦ (mem_incidenceSupport le_rfl _ _).mpr (isSubword_zero Sym.nil a.1)⟩
    · have hV1 : Nat.card V ≤ 1 := by omega
      have hMfree : M = freeOn (Set.univ : Set V) := unifOn_univ_one_eq_freeOn V hV1
      have hsub : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hV1
      refine ⟨fun τ hτ ↦ ?_, fun τ v _ ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos (k - 1) with hk0 | hkpos
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          have hτ_nil : τ = Sym.nil := Sym.eq_nil_of_card_zero τ
          subst hτ_nil
          have hslice : symSlice le_rfl (Sym.nil : Sym V 0) Set.univ = Set.univ := by
            ext s; rw [mem_symSlice_univ_iff le_rfl]; simp
          rw [hslice, compl_univ, contract_empty]
          have hgr3 : (N.comap (symPrepend le_rfl (Sym.nil : Sym V 0))).E = M.E := by
            ext x; simp [N, M]
          refine ext_indep hgr3 fun I _ ↦ ?_
          rw [comap_indep_iff, and_iff_left (symPrepend_injective le_rfl Sym.nil).injOn]
          change (incidenceMatroid V 1 le_rfl).Indep _ ↔ (unifOn Set.univ 1).Indep I
          rw [incidenceMatroid_one V, unifOn_indep_iff, unifOn_indep_iff,
            and_iff_right (subset_univ _), and_iff_right (subset_univ _),
            (symPrepend_injective le_rfl Sym.nil).encard_image]
        · exfalso
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
          obtain ⟨u, hu⟩ := Sym.exists_mem (Sym.cast hm τ)
          have hu_mem : u ∈ τ := by rw [← Sym.mem_coe, ← Sym.coe_cast, Sym.mem_coe]; exact hu
          have hu' := hτ u hu_mem
          dsimp only [M] at hMfree
          rw [hMfree] at hu'
          have hcol_u : (freeOn (Set.univ : Set V)).IsColoop u :=
            isColoop_iff_forall_mem_isBase.mpr fun B hB ↦
              (hB.eq_of_subset_indep (freeOn_indep_iff.mpr (subset_univ _)) hB.subset_ground) ▸
                mem_univ u
          exact hu'.2 hcol_u
      · have hB_eq : (Set.univ : Set (Sym V k)) = {symPrepend hk τ v} := by
          ext s; simp only [mem_univ, mem_singleton_iff, true_iff]; apply Sym.ext
          rw [Multiset.eq_replicate.mpr ⟨Sym.card_coe, fun z _ ↦ Subsingleton.elim z v⟩,
            Multiset.eq_replicate.mpr ⟨Sym.card_coe, fun z _ ↦ Subsingleton.elim z v⟩]
        have hInd_univ : N.Indep Set.univ := by
          change (incidenceMatroid V k hk).Indep Set.univ
          rw [hB_eq, incidenceMatroid_indep_iff, isPartialTransversal_singleton_iff]
          exact ⟨τ, (mem_incidenceSupport hk _ _).mpr (isSubword_symPrepend_left hk τ v)⟩
        have hB : N.IsBase Set.univ :=
          isBase_iff_maximal_indep.mpr ⟨hInd_univ, fun J _ _ ↦ subset_univ J⟩
        exact isColoop_iff_forall_mem_isBase.mpr fun B' hB' ↦
          (hB'.eq_of_subset_indep hB.indep hB'.subset_ground) ▸ mem_univ _

/-- **Theorem `thm:transversal` (symmetric-power conclusion)**: for every `k ≥ 1`, the dual
`(incidenceMatroid V k hk)✶` is a `k`-th symmetric power of `unifOn Set.univ (Nat.card V - 1)`.
-/
theorem incidenceMatroid_dual_isSymPower (V : Type*) [Finite V] (k : ℕ) (hk : 1 ≤ k) :
    IsSymPower (incidenceMatroid V k hk)✶ (unifOn Set.univ (Nat.card V - 1)) hk := by
  have hM : (unifOn (Set.univ : Set V) 1)✶ = unifOn Set.univ (Nat.card V - 1) :=
    unifOn_univ_one_dual_eq V
  rw [← hM]
  refine ⟨?_, ?_⟩
  · exact (dualSymQPower_iff_dual (incidenceMatroid_ground V k hk) hk).mp
      (incidenceMatroid_dualSymQPower V k hk)
  · exact (rrp_iff_dual_spRankProp (unifOn_ground _ _) (incidenceMatroid_ground V k hk)).mp
      (incidenceMatroid_rrp V k hk)

end Incidence

end Papers.arxiv_2607_06228
