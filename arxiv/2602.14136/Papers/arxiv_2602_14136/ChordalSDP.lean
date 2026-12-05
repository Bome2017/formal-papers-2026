module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ata Keskin, "Comparative Evaluation of SDP,
   SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow",
   arXiv:2602.14136, https://arxiv.org/abs/2602.14136v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14136.ShorSDP
public import Papers.arxiv_2602_14136.ChordalCompletion

/-!
# Chordal Semidefinite Relaxation for ACOPF, Junction Trees, and Equivalence to Shor's SDP

This module formalizes under standard Lean axioms the maximum-weight spanning tree
characterization of junction trees (clique trees) via the running intersection property, the
chordal clique-tree semidefinite programming (SDP) relaxation of AC optimal power flow (ACOPF),
canonical clique-entry selectors and their invariance under tree-overlap consistency, the
off-diagonal reference-bus imaginary-part discrepancy on chordal relaxations, the exact
bidirectional equivalence between the chordal SDP relaxation and Shor's complex Hermitian (and
hence real symmetric) SDP relaxation via positive semidefinite chordal matrix completion, and exact
rank-one voltage reconstruction via `chordalCompletedMatrix` and `chordalReconstructVoltage`,
following Ata Keskin, *Comparative Evaluation of SDP, SOCP, and QC Convex Relaxations for
Large-Scale Market-Based AC Optimal Power Flow* (`arXiv:2602.14136v1`).

## Main declarations

- `Papers.arxiv_2602_14136.cliqueIntersectionGraph`,
  `Papers.arxiv_2602_14136.cliqueTreeWeight`,
  `Papers.arxiv_2602_14136.cliqueTreeWeight_add_card_biUnion_le_sum_card`,
  `Papers.arxiv_2602_14136.cliqueTreeWeight_add_card_biUnion_eq_sum_card_iff`,
  `Papers.arxiv_2602_14136.isJunctionTree_on_maximalCliques_iff_max_cliqueTreeWeight`,
  `Papers.arxiv_2602_14136.isJunctionTree_iff_max_spanningTree_cliqueIntersectionGraph`:
  clique graph, total bag-intersection weight, double-counting tree upper bound and running
  intersection equality characterization, and maximum-weight spanning tree characterization of
  junction trees on finite chordal graphs.
- `Papers.arxiv_2602_14136.CliqueSelector`, `Papers.arxiv_2602_14136.CliqueSelector.diagEntry`,
  `Papers.arxiv_2602_14136.CliqueSelector.edgeEntry`,
  `Papers.arxiv_2602_14136.defaultCliqueSelector`: canonical clique-entry selector and its
  invariance across any pair of selectors under tree-overlap consistency.
- `Papers.arxiv_2602_14136.IsChordalSDPFeasible`,
  `Papers.arxiv_2602_14136.convex_isChordalSDPFeasible`,
  `Papers.arxiv_2602_14136.isChordalSDPFeasible_zero_active_flow_of_edge_im_zero`: chordal SDP
  feasibility over clique-indexed Hermitian PSD blocks, convexity, and active-flow vanishing under
  literal off-diagonal imaginary constraints at the reference bus.
- `Papers.arxiv_2602_14136.IsComplexShorFeasible.isChordalSDPFeasible`,
  `Papers.arxiv_2602_14136.chordalCompletedMatrix`,
  `Papers.arxiv_2602_14136.chordalReconstructVoltage`,
  `Papers.arxiv_2602_14136.IsChordalSDPFeasible.isComplexShorFeasible_chordalCompletedMatrix`,
  `Papers.arxiv_2602_14136.IsChordalSDPFeasible.exists_isComplexShorFeasible`,
  `Papers.arxiv_2602_14136.exists_isChordalSDPFeasible_iff_exists_isComplexShorFeasible`,
  `Papers.arxiv_2602_14136.exists_isChordalSDP_iff_isComplexShor_of_isJunctionTree`:
  principal-submatrix restriction, reverse-PEO PSD completion, and exact bidirectional equivalence
  to `IsComplexShorFeasible` on arbitrary chordal extensions and junction trees of symbolic
  Cholesky extensions.
- `Papers.arxiv_2602_14136.isConservativeACOPFFeasible_of_rankOne_chordalSDP`,
  `Papers.arxiv_2602_14136.eq_complexRankOneLift_of_posSemidef_of_connected`,
  `Papers.arxiv_2602_14136.sharpness_eq_complexRankOneLift_of_posSemidef_of_connected`,
  `Papers.arxiv_2602_14136.shorReconstructVoltage_eq_of_refBus_eq_one`,
  `Papers.arxiv_2602_14136.chordalCompletedMatrix_submatrix_eq`,
  `Papers.arxiv_2602_14136.chordalReconstructVoltage_submatrix_complexRankOneLift`,
  `Papers.arxiv_2602_14136.IsConservativeACOPFFeasible.chordalReconstructVoltage_submatrix`:
  exact ACOPF feasibility and voltage phasor recovery from `chordalCompletedMatrix` and
  `chordalReconstructVoltage` on rank-one completions and lifted ACOPF operating points, together
  with sharpness of connectivity and nonvanishing separator voltages.

## Source correspondence

- Section 4.4 (`Chordal SDP Relaxation`, lines 423–569):
  - Clique graph, maximum-weight spanning tree, and running intersection property (lines 423–433):
    `cliqueIntersectionGraph`, `cliqueTreeWeight`, `cliqueTreeWeight_def`,
    `cliqueTreeWeight_add_card_biUnion_le_sum_card`,
    `cliqueTreeWeight_add_card_biUnion_eq_sum_card_iff`,
    `isJunctionTree_on_maximalCliques_iff_max_cliqueTreeWeight`,
    `isJunctionTree_iff_max_spanningTree_cliqueIntersectionGraph`.
  - Clique selector and overlap consistency (`\label{chordal_V_bounds}`–`\label{chordal_ref1}`,
    lines 487–518):
    `CliqueSelector`, `defaultCliqueSelector`, `CliqueSelector.diagEntry_eq_of_tree`,
    `CliqueSelector.edgeEntry_eq_of_tree`, `IsChordalSDPFeasible`,
    `convex_isChordalSDPFeasible`.
  - Chordal–Shor equivalence and voltage reconstruction (lines 519–569):
    `IsComplexShorFeasible.isChordalSDPFeasible`, `chordalCompletedMatrix`,
    `chordalCompletedMatrix_def`, `chordalReconstructVoltage`, `chordalReconstructVoltage_def`,
    `IsChordalSDPFeasible.isComplexShorFeasible_chordalCompletedMatrix`,
    `IsChordalSDPFeasible.exists_isComplexShorFeasible`,
    `exists_isChordalSDPFeasible_iff_exists_isComplexShorFeasible`,
    `exists_isChordalSDP_iff_isComplexShor_of_isJunctionTree`,
    `isConservativeACOPFFeasible_of_rankOne_chordalSDP`,
    `eq_complexRankOneLift_of_posSemidef_of_connected`,
    `sharpness_eq_complexRankOneLift_of_posSemidef_of_connected`,
    `shorReconstructVoltage_eq_of_refBus_eq_one`,
    `chordalCompletedMatrix_submatrix_eq`,
    `chordalReconstructVoltage_submatrix_complexRankOneLift`,
    `IsConservativeACOPFFeasible.chordalReconstructVoltage_submatrix`.

## Formalization Notes

1. **Off-diagonal reference-bus imaginary-part constraints in chordal Shor SDP
   (`\label{chordal_ref1}`, Section 4.4, lines 513–514)**: Just as in the global complex Shor
   relaxation, imposing `\Im(W_{\eta(r^*, v) t}) = 0` at a lossless
   line incident to `net.refBus` forces zero active power flow `p_{r^* v t} = 0`
   (`isChordalSDPFeasible_zero_active_flow_of_edge_im_zero`). Moreover, the selector `\eta(r^*, v)`
   is only defined on edges incident to `r^*` (plus `v = r^*`) rather than all `v ∈ V`.
   Retaining `W_{\eta(r^*, r^*) t} = 1` in `IsChordalSDPFeasible` yields an exact relaxation
   equivalent to `IsComplexShorFeasible` and `IsRealShorFeasible`.
-/

@[expose] public section

open Matrix SimpleGraph
open scoped ComplexOrder

namespace Papers.arxiv_2602_14136

/-! ### 1. Maximum-Weight Spanning Trees and Running Intersection Junction Trees -/

section MaximumWeightJunctionTree

/-- The clique intersection graph $G_{\mathcal{C}}$ on the inclusion-maximal cliques of `G`, where
two distinct maximal cliques are adjacent whenever their intersection is nonempty. -/
def cliqueIntersectionGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph {K // K ∈ G.maximalCliquesFinset} where
  Adj K₁ K₂ := K₁ ≠ K₂ ∧ ((K₁.1 : Set V) ∩ K₂.1).Nonempty
  symm := ⟨fun _ _ ⟨hne, hv⟩ ↦ ⟨hne.symm, Set.inter_comm _ _ ▸ hv⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `cliqueIntersectionGraph`. -/
@[simp, grind =]
theorem cliqueIntersectionGraph_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K₁ K₂ : {K // K ∈ G.maximalCliquesFinset}} :
    (cliqueIntersectionGraph G).Adj K₁ K₂ ↔ K₁ ≠ K₂ ∧ ((K₁.1 : Set V) ∩ K₂.1).Nonempty :=
  Iff.rfl

/-- Total bag-intersection weight $\sum_{\{i, j\} \in \mathcal{E}_T} |C_i \cap C_j|$ of a finite
graph `T : SimpleGraph I` weighted by `cliqueIntersectionWeight (C i) (C j)`. -/
noncomputable def cliqueTreeWeight {V I : Type*} [Fintype I] (T : SimpleGraph I)
    (C : I → Finset V) : ℕ := by
  classical
  exact ∑ e ∈ T.edgeFinset,
    Sym2.lift ⟨fun i j ↦ cliqueIntersectionWeight (C i) (C j),
      fun i j ↦ by simp only [cliqueIntersectionWeight_apply, Finset.inter_comm]⟩ e

/-- Definitional expansion of `cliqueTreeWeight` under any `[Fintype T.edgeSet]` and
`[DecidableEq V]` instances. -/
theorem cliqueTreeWeight_def {V I : Type*} [Fintype I] [DecidableEq V] (T : SimpleGraph I)
    [Fintype T.edgeSet] (C : I → Finset V) :
    cliqueTreeWeight T C =
      ∑ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun i j ↦ cliqueIntersectionWeight (C i) (C j),
          fun i j ↦ by simp only [cliqueIntersectionWeight_apply, Finset.inter_comm]⟩ e := by
  rw [cliqueTreeWeight]
  refine Finset.sum_congr (by ext e; simp) fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Sym2.lift_mk, cliqueIntersectionWeight_apply]
    congr 1; ext v; simp

private lemma sum_card_bags_eq_sum_natCard_fiber {V I : Type*} [Fintype I] [DecidableEq V]
    (C : I → Finset V) :
    ∑ i : I, (C i).card = ∑ v ∈ Finset.univ.biUnion C, Nat.card {i : I | v ∈ C i} := by
  set S := Finset.univ.biUnion C
  classical
  have hcard (v : V) :
      Nat.card {i : I | v ∈ C i} = (Finset.univ.filter fun i : I ↦ v ∈ C i).card := by
    change Nat.card {i : I // v ∈ C i} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    ∑ i : I, (C i).card
      = ∑ i : I, (S.filter (· ∈ C i)).card := by
          refine Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
          ext v
          simp only [Finset.mem_filter, S, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun hv ↦ ⟨⟨i, hv⟩, hv⟩, And.right⟩
    _ = ∑ i : I, ∑ v ∈ S, (if v ∈ C i then 1 else 0) := by simp only [Finset.card_filter]
    _ = ∑ v ∈ S, ∑ i : I, (if v ∈ C i then 1 else 0) := Finset.sum_comm
    _ = ∑ v ∈ S, (Finset.univ.filter fun i : I ↦ v ∈ C i).card := by
          simp only [Finset.card_filter]
    _ = ∑ v ∈ S, Nat.card {i : I | v ∈ C i} :=
          Finset.sum_congr rfl fun v _ ↦ (hcard v).symm

private lemma cliqueTreeWeight_eq_sum_ncard_edgeSet_induce {V I : Type*} [Fintype I]
    [DecidableEq V] (T : SimpleGraph I) (C : I → Finset V) :
    cliqueTreeWeight T C =
      ∑ v ∈ Finset.univ.biUnion C, (T.induce {i : I | v ∈ C i}).edgeSet.ncard := by
  set S := Finset.univ.biUnion C
  classical
  have hedge_card (e : Sym2 I) :
      Sym2.lift ⟨fun i j ↦ cliqueIntersectionWeight (C i) (C j),
        fun i j ↦ by simp only [cliqueIntersectionWeight_apply, Finset.inter_comm]⟩ e =
        (S.filter fun v ↦ ∀ k ∈ e, v ∈ C k).card := by
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk, cliqueIntersectionWeight_apply]
      congr 1; ext v
      simp only [Finset.mem_inter, Finset.mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
        S, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hvi, hvj⟩ ↦ ⟨⟨i, hvi⟩, hvi, hvj⟩, fun ⟨_, hvi, hvj⟩ ↦ ⟨hvi, hvj⟩⟩
  have hinduce_card (v : V) :
      (T.edgeFinset.filter fun e ↦ ∀ k ∈ e, v ∈ C k).card =
        (T.induce {i : I | v ∈ C i}).edgeSet.ncard := by
    rw [← coe_edgeFinset (T.induce {i : I | v ∈ C i}), Set.ncard_coe_finset]
    let emb : Sym2 {i : I | v ∈ C i} ↪ Sym2 I :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.coe_injective⟩
    rw [← Finset.card_map emb]
    congr 1; ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
        forall_eq, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨hab, hva, hvb⟩ ↦ ⟨s(⟨a, hva⟩, ⟨b, hvb⟩), hab, rfl⟩, ?_⟩
      rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with
      | _ x y =>
        simp only [mem_edgeSet, induce_adj] at he'
        change s(x.1, y.1) = s(a, b) at heq
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨hx ▸ hy ▸ he', hx ▸ x.2, hy ▸ y.2⟩
        · exact ⟨(hx ▸ hy ▸ he').symm, hy ▸ y.2, hx ▸ x.2⟩
  calc
    cliqueTreeWeight T C
      = ∑ e ∈ T.edgeFinset, (S.filter fun v ↦ ∀ k ∈ e, v ∈ C k).card := by
          rw [cliqueTreeWeight_def]
          exact Finset.sum_congr rfl fun e _ ↦ hedge_card e
    _ = ∑ e ∈ T.edgeFinset, ∑ v ∈ S, (if ∀ k ∈ e, v ∈ C k then 1 else 0) := by
          simp only [Finset.card_filter]
    _ = ∑ v ∈ S, ∑ e ∈ T.edgeFinset, (if ∀ k ∈ e, v ∈ C k then 1 else 0) := Finset.sum_comm
    _ = ∑ v ∈ S, (T.edgeFinset.filter fun e ↦ ∀ k ∈ e, v ∈ C k).card := by
          simp only [Finset.card_filter]
    _ = ∑ v ∈ S, (T.induce {i : I | v ∈ C i}).edgeSet.ncard :=
          Finset.sum_congr rfl fun v _ ↦ hinduce_card v

/-- **Tree Bag-Intersection Upper Bound**: for any finite tree `T : SimpleGraph I` and bag family
`C : I → Finset V`, `cliqueTreeWeight T C + |\bigcup_i C_i| \le \sum_i |C_i|`. -/
theorem cliqueTreeWeight_add_card_biUnion_le_sum_card {V I : Type*} [Fintype I] [DecidableEq V]
    {T : SimpleGraph I} (hT : T.IsTree) (C : I → Finset V) :
    cliqueTreeWeight T C + (Finset.univ.biUnion C).card ≤ ∑ i : I, (C i).card := by
  rw [cliqueTreeWeight_eq_sum_ncard_edgeSet_induce, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, sum_card_bags_eq_sum_natCard_fiber]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  obtain ⟨i₀, -, hvi₀⟩ := Finset.mem_biUnion.mp hv
  have : Nonempty {i : I | v ∈ C i} := ⟨⟨i₀, hvi₀⟩⟩
  exact (hT.isAcyclic.induce {i : I | v ∈ C i}).ncard_edgeSet_add_one_le_card

/-- **Running Intersection Equality Characterization**: on any finite tree `T : SimpleGraph I`,
`cliqueTreeWeight T C + |\bigcup_i C_i| = \sum_i |C_i|` holds if and only if every covered vertex
`v` induces a connected subtree `T.induce {i : I | v ∈ C i}`. -/
theorem cliqueTreeWeight_add_card_biUnion_eq_sum_card_iff {V I : Type*} [Fintype I] [DecidableEq V]
    {T : SimpleGraph I} (hT : T.IsTree) (C : I → Finset V) :
    cliqueTreeWeight T C + (Finset.univ.biUnion C).card = ∑ i : I, (C i).card ↔
      ∀ v ∈ Finset.univ.biUnion C, (T.induce {i : I | v ∈ C i}).Connected := by
  rw [cliqueTreeWeight_eq_sum_ncard_edgeSet_induce, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, sum_card_bags_eq_sum_natCard_fiber]
  have hle (v : V) (hv : v ∈ Finset.univ.biUnion C) :
      (T.induce {i : I | v ∈ C i}).edgeSet.ncard + 1 ≤ Nat.card {i : I | v ∈ C i} := by
    obtain ⟨i₀, -, hvi₀⟩ := Finset.mem_biUnion.mp hv
    have : Nonempty {i : I | v ∈ C i} := ⟨⟨i₀, hvi₀⟩⟩
    exact (hT.isAcyclic.induce {i : I | v ∈ C i}).ncard_edgeSet_add_one_le_card
  rw [Finset.sum_eq_sum_iff_of_le hle]
  refine forall₂_congr fun v _ ↦ ?_
  have hacyc : (T.induce {i : I | v ∈ C i}).IsAcyclic := hT.isAcyclic.induce _
  have htree_iff : (T.induce {i : I | v ∈ C i}).IsTree ↔
      (T.induce {i : I | v ∈ C i}).Connected := by
    rw [isTree_iff, and_iff_left hacyc]
  rw [← htree_iff, isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card, and_iff_right hacyc]

/-- **Maximum-Weight Spanning Tree ↔ Junction Tree Characterization**: on the inclusion-maximal
cliques of a finite chordal graph `G`, a graph `T` forms a junction tree (clique tree satisfying the
running intersection property) if and only if `T` is a tree maximizing `cliqueTreeWeight` among all
trees on `{K // K ∈ G.maximalCliquesFinset}`. -/
theorem isJunctionTree_on_maximalCliques_iff_max_cliqueTreeWeight {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsChordal)
    (T : SimpleGraph {K // K ∈ G.maximalCliquesFinset}) :
    G.IsJunctionTree T (fun K ↦ (K.1 : Set V)) ↔
      T.IsTree ∧
        ∀ T' : SimpleGraph {K // K ∈ G.maximalCliquesFinset},
          T'.IsTree → cliqueTreeWeight T' Subtype.val ≤ cliqueTreeWeight T Subtype.val := by
  classical
  have hbiUnion :
      Finset.univ.biUnion (Subtype.val : {K // K ∈ G.maximalCliquesFinset} → Finset V) =
        Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨K, hK, hvK⟩ := G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp)
    exact ⟨⟨K, hK⟩, Finset.singleton_subset_iff.mp hvK⟩
  have hJT_eq {T₁ : SimpleGraph {K // K ∈ G.maximalCliquesFinset}}
      (hJT₁ : G.IsJunctionTree T₁ (fun K ↦ (K.1 : Set V))) :
      cliqueTreeWeight T₁ Subtype.val +
          (Finset.univ.biUnion (Subtype.val : {K // K ∈ G.maximalCliquesFinset} → Finset V)).card =
        ∑ K : {K // K ∈ G.maximalCliquesFinset}, K.1.card := by
    refine (cliqueTreeWeight_add_card_biUnion_eq_sum_card_iff hJT₁.isTree Subtype.val).mpr
      fun v _ ↦ ?_
    exact hJT₁.isTreeDecomposition.connected_fiber v
  refine ⟨fun hJT ↦ ⟨hJT.isTree, fun T' hT' ↦ ?_⟩, fun ⟨hT, hMax⟩ ↦ ?_⟩
  · have h1 := cliqueTreeWeight_add_card_biUnion_le_sum_card hT'
      (Subtype.val : {K // K ∈ G.maximalCliquesFinset} → Finset V)
    have h2 := hJT_eq hJT
    omega
  · obtain ⟨T₀, hJT₀⟩ := hG.exists_isJunctionTree_on_maximalCliques
    have h0 := hJT_eq hJT₀
    have hle := hMax T₀ hJT₀.isTree
    have hub := cliqueTreeWeight_add_card_biUnion_le_sum_card hT
      (Subtype.val : {K // K ∈ G.maximalCliquesFinset} → Finset V)
    have heq :
        cliqueTreeWeight T Subtype.val +
            (Finset.univ.biUnion
              (Subtype.val : {K // K ∈ G.maximalCliquesFinset} → Finset V)).card =
          ∑ K : {K // K ∈ G.maximalCliquesFinset}, K.1.card := by omega
    have hconn := (cliqueTreeWeight_add_card_biUnion_eq_sum_card_iff hT Subtype.val).mp heq
    refine ⟨⟨hT, hJT₀.isTreeDecomposition.iUnion_eq_univ,
      fun _ _ hadj ↦ hJT₀.isTreeDecomposition.exists_bag_of_adj hadj, fun v ↦ ?_⟩,
      hJT₀.bag_injective, hJT₀.bag_maximal_isClique,
      fun _ hS ↦ hJT₀.exists_bag_eq_of_maximal_isClique hS⟩
    exact (hconn v (hbiUnion.symm ▸ Finset.mem_univ v)).preconnected

/-- **Maximum-Weight Spanning Tree of the Clique Graph `G_C`**: on any connected finite chordal
graph `G`, a subgraph `T` on `{K // K ∈ G.maximalCliquesFinset}` is a junction tree if and only if
`T` is a spanning tree of `cliqueIntersectionGraph G` (`\mathcal{E}_T \subseteq \mathcal{E}_C`)
maximizing `cliqueTreeWeight` among all spanning trees of `cliqueIntersectionGraph G`. -/
theorem isJunctionTree_iff_max_spanningTree_cliqueIntersectionGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsChordal) (hConn : G.Connected)
    (T : SimpleGraph {K // K ∈ G.maximalCliquesFinset}) :
    G.IsJunctionTree T (fun K ↦ (K.1 : Set V)) ↔
      T ≤ cliqueIntersectionGraph G ∧ T.IsTree ∧
        ∀ T' ≤ cliqueIntersectionGraph G,
          T'.IsTree → cliqueTreeWeight T' Subtype.val ≤ cliqueTreeWeight T Subtype.val := by
  have hle_of_jt {T₁ : SimpleGraph {K // K ∈ G.maximalCliquesFinset}}
      (hJT₁ : G.IsJunctionTree T₁ (fun K ↦ (K.1 : Set V))) : T₁ ≤ cliqueIntersectionGraph G :=
    fun _ _ hadj ↦ ⟨T₁.ne_of_adj hadj, hJT₁.inter_nonempty_of_connected_of_adj hConn hadj⟩
  refine ⟨fun hJT ↦ ⟨hle_of_jt hJT, hJT.isTree, fun T' _ hT' ↦
    ((isJunctionTree_on_maximalCliques_iff_max_cliqueTreeWeight hG T).mp hJT).2 T' hT'⟩, ?_⟩
  rintro ⟨_, hT, hMax⟩
  obtain ⟨T₀, hJT₀⟩ := hG.exists_isJunctionTree_on_maximalCliques
  have hT₀_max := (isJunctionTree_on_maximalCliques_iff_max_cliqueTreeWeight hG T₀).mp hJT₀
  refine (isJunctionTree_on_maximalCliques_iff_max_cliqueTreeWeight hG T).mpr
    ⟨hT, fun T' hT' ↦ (hT₀_max.2 T' hT').trans (hMax T₀ (hle_of_jt hJT₀) hJT₀.isTree)⟩

end MaximumWeightJunctionTree

/-! ### 2. Chordal SDP Relaxation, Matrix Completion, and Exact Voltage Reconstruction -/

section ChordalShor

/-- Canonical clique-entry selector $\eta$ assigning to each bus `v` a clique `diagClique v`
containing `v` and to each edge `G.Adj v w` a clique `edgeClique hadj` containing both `v` and
`w`. -/
@[ext]
structure CliqueSelector {V I : Type*} (G : SimpleGraph V) (C : I → Finset V) where
  /-- Selected clique index $\eta(v, v)$ for diagonal entries. -/
  diagClique : V → I
  /-- Proof that `v ∈ C (diagClique v)`. -/
  mem_diagClique : ∀ v : V, v ∈ C (diagClique v)
  /-- Selected clique index $\eta(v, w)$ for adjacent bus pairs. -/
  edgeClique : ∀ {v w : V}, G.Adj v w → I
  /-- Proof that `v ∈ C (edgeClique hadj)`. -/
  fst_mem_edgeClique : ∀ {v w : V} (hadj : G.Adj v w), v ∈ C (edgeClique hadj)
  /-- Proof that `w ∈ C (edgeClique hadj)`. -/
  snd_mem_edgeClique : ∀ {v w : V} (hadj : G.Adj v w), w ∈ C (edgeClique hadj)

/-- Diagonal entry $W_{\eta(v, v)}$ selected from clique submatrices `W_clique`. -/
def CliqueSelector.diagEntry {V I : Type*} {G : SimpleGraph V} {C : I → Finset V}
    (η : CliqueSelector G C) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) (v : V) : ℂ :=
  W_clique (η.diagClique v) ⟨v, η.mem_diagClique v⟩ ⟨v, η.mem_diagClique v⟩

/-- Definitional expansion of `CliqueSelector.diagEntry`. -/
lemma CliqueSelector.diagEntry_def {V I : Type*} {G : SimpleGraph V} {C : I → Finset V}
    (η : CliqueSelector G C) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) (v : V) :
    η.diagEntry W_clique v =
      W_clique (η.diagClique v) ⟨v, η.mem_diagClique v⟩ ⟨v, η.mem_diagClique v⟩ := rfl

/-- Off-diagonal edge entry $W_{\eta(v, w)}$ selected from clique submatrices `W_clique`. -/
def CliqueSelector.edgeEntry {V I : Type*} {G : SimpleGraph V} {C : I → Finset V}
    (η : CliqueSelector G C) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) {v w : V}
    (hadj : G.Adj v w) : ℂ :=
  W_clique (η.edgeClique hadj) ⟨v, η.fst_mem_edgeClique hadj⟩ ⟨w, η.snd_mem_edgeClique hadj⟩

/-- Definitional expansion of `CliqueSelector.edgeEntry`. -/
lemma CliqueSelector.edgeEntry_def {V I : Type*} {G : SimpleGraph V} {C : I → Finset V}
    (η : CliqueSelector G C) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) {v w : V}
    (hadj : G.Adj v w) :
    η.edgeEntry W_clique hadj =
      W_clique (η.edgeClique hadj)
        ⟨v, η.fst_mem_edgeClique hadj⟩ ⟨w, η.snd_mem_edgeClique hadj⟩ := rfl

@[simp]
lemma CliqueSelector.diagEntry_add {V I : Type*} {G : SimpleGraph V} {C : I → Finset V}
    (η : CliqueSelector G C) (W₁ W₂ : ∀ i : I, Matrix (C i) (C i) ℂ) (v : V) :
    η.diagEntry (W₁ + W₂) v = η.diagEntry W₁ v + η.diagEntry W₂ v := rfl

@[simp]
lemma CliqueSelector.diagEntry_smul {V I : Type*} {G : SimpleGraph V} {C : I → Finset V}
    (η : CliqueSelector G C) (c : ℝ) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) (v : V) :
    η.diagEntry (c • W_clique) v = c • η.diagEntry W_clique v := rfl

@[simp]
lemma CliqueSelector.edgeEntry_add {V I : Type*} {G : SimpleGraph V} {C : I → Finset V}
    (η : CliqueSelector G C) (W₁ W₂ : ∀ i : I, Matrix (C i) (C i) ℂ) {v w : V}
    (hadj : G.Adj v w) :
    η.edgeEntry (W₁ + W₂) hadj = η.edgeEntry W₁ hadj + η.edgeEntry W₂ hadj := rfl

@[simp]
lemma CliqueSelector.edgeEntry_smul {V I : Type*} {G : SimpleGraph V} {C : I → Finset V}
    (η : CliqueSelector G C) (c : ℝ) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) {v w : V}
    (hadj : G.Adj v w) :
    η.edgeEntry (c • W_clique) hadj = c • η.edgeEntry W_clique hadj := rfl

/-- Canonical `CliqueSelector` constructed from any tree decomposition `(T_C, C)` of a chordal
supergraph `G_ext ≥ G`. -/
noncomputable def defaultCliqueSelector {V I : Type*} {G G_ext : SimpleGraph V}
    {T_C : SimpleGraph I} {C : I → Finset V} (hle : G ≤ G_ext)
    (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V))) : CliqueSelector G C where
  diagClique v := (hTD.exists_mem_of_vertex v).choose
  mem_diagClique v := (hTD.exists_mem_of_vertex v).choose_spec
  edgeClique hadj := (hTD.exists_bag_of_adj (hle hadj)).choose
  fst_mem_edgeClique hadj := (hTD.exists_bag_of_adj (hle hadj)).choose_spec.1
  snd_mem_edgeClique hadj := (hTD.exists_bag_of_adj (hle hadj)).choose_spec.2

/-- Under tree-overlap consistency and the running intersection property, `η.diagEntry W_clique v`
equals the clique-averaged entry `cliqueAveragedMatrix C W_clique v v`. -/
theorem CliqueSelector.diagEntry_eq_cliqueAveragedMatrix {V I : Type*} [Fintype I] [DecidableEq V]
    {G G_ext : SimpleGraph V} {T_C : SimpleGraph I} {C : I → Finset V}
    (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (η : CliqueSelector G C) {W_clique : ∀ i : I, Matrix (C i) (C i) ℂ}
    (htree : IsTreeOverlapConsistent T_C C W_clique) (v : V) :
    η.diagEntry W_clique v = cliqueAveragedMatrix C W_clique v v :=
  (cliqueAveragedMatrix_apply_eq_of_tree hTD htree (η.diagClique v)
    (η.mem_diagClique v) (η.mem_diagClique v)).symm

/-- Under tree-overlap consistency and the running intersection property,
`η.edgeEntry W_clique hadj` equals the clique-averaged entry `cliqueAveragedMatrix C W_clique v w`.
-/
theorem CliqueSelector.edgeEntry_eq_cliqueAveragedMatrix {V I : Type*} [Fintype I] [DecidableEq V]
    {G G_ext : SimpleGraph V} {T_C : SimpleGraph I} {C : I → Finset V}
    (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (η : CliqueSelector G C) {W_clique : ∀ i : I, Matrix (C i) (C i) ℂ}
    (htree : IsTreeOverlapConsistent T_C C W_clique) {v w : V} (hadj : G.Adj v w) :
    η.edgeEntry W_clique hadj = cliqueAveragedMatrix C W_clique v w :=
  (cliqueAveragedMatrix_apply_eq_of_tree hTD htree (η.edgeClique hadj)
    (η.fst_mem_edgeClique hadj) (η.snd_mem_edgeClique hadj)).symm

/-- Selector invariance on diagonal entries: any two selectors `η₁, η₂` read identical diagonal
entries under tree-overlap consistency and the running intersection property. -/
theorem CliqueSelector.diagEntry_eq_of_tree {V I : Type*} {G G_ext : SimpleGraph V}
    {T_C : SimpleGraph I} {C : I → Finset V}
    (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (η₁ η₂ : CliqueSelector G C) {W_clique : ∀ i : I, Matrix (C i) (C i) ℂ}
    (htree : IsTreeOverlapConsistent T_C C W_clique) (v : V) :
    η₁.diagEntry W_clique v = η₂.diagEntry W_clique v :=
  (isTreeOverlapConsistent_iff_isAllPairsOverlapConsistent hTD W_clique).mp htree
    (η₁.diagClique v) (η₂.diagClique v) v v
    (η₁.mem_diagClique v) (η₁.mem_diagClique v) (η₂.mem_diagClique v) (η₂.mem_diagClique v)

/-- Selector invariance on edge entries: any two selectors `η₁, η₂` read identical edge entries
under tree-overlap consistency and the running intersection property. -/
theorem CliqueSelector.edgeEntry_eq_of_tree {V I : Type*} {G G_ext : SimpleGraph V}
    {T_C : SimpleGraph I} {C : I → Finset V}
    (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (η₁ η₂ : CliqueSelector G C) {W_clique : ∀ i : I, Matrix (C i) (C i) ℂ}
    (htree : IsTreeOverlapConsistent T_C C W_clique) {v w : V} (hadj : G.Adj v w) :
    η₁.edgeEntry W_clique hadj = η₂.edgeEntry W_clique hadj :=
  (isTreeOverlapConsistent_iff_isAllPairsOverlapConsistent hTD W_clique).mp htree
    (η₁.edgeClique hadj) (η₂.edgeClique hadj) v w
    (η₁.fst_mem_edgeClique hadj) (η₁.snd_mem_edgeClique hadj)
    (η₂.fst_mem_edgeClique hadj) (η₂.snd_mem_edgeClique hadj)

/-- Chordal SDP network feasibility over clique-indexed Hermitian PSD matrices `(W_clique, pFlow,
qFlow)`, enforcing per-clique PSD and Hermitian constraints, tree-edge overlap consistency along
`T_C`, linear complex power flows via selector `η`, conservative SOCP thermal limits, squared
voltage magnitude bounds, and unit reference-bus normalization `W_{\eta(r^*, r^*) t} = 1`. -/
def IsChordalSDPFeasible {V I T : Type*} (net : PowerNetwork V) (T_C : SimpleGraph I)
    (C : I → Finset V) (η : CliqueSelector net.graph C)
    (W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ) (pFlow qFlow : V → V → T → ℝ) : Prop :=
  (∀ (t : T) (i : I), (W_clique t i).PosSemidef) ∧
  (∀ (t : T) (i : I), (W_clique t i).IsHermitian) ∧
  (∀ t : T, IsTreeOverlapConsistent T_C C (W_clique t)) ∧
  (∀ (v w : V) (t : T) (hadj : net.graph.Adj v w),
    pFlow v w t = (shorLiftedComplexFlow (net.seriesAdmittance v w)
      (η.diagEntry (W_clique t) v) (η.edgeEntry (W_clique t) hadj)).re) ∧
  (∀ (v w : V) (t : T) (hadj : net.graph.Adj v w),
    qFlow v w t = (shorLiftedComplexFlow (net.seriesAdmittance v w)
      (η.diagEntry (W_clique t) v) (η.edgeEntry (W_clique t) hadj)).im) ∧
  IsSOCPThermalBounded net pFlow qFlow ∧
  (∀ (v : V) (t : T), (net.vMin v) ^ 2 ≤ (η.diagEntry (W_clique t) v).re ∧
    (η.diagEntry (W_clique t) v).re ≤ (net.vMax v) ^ 2) ∧
  (∀ t : T, η.diagEntry (W_clique t) net.refBus = 1)

/-- Definitional expansion of `IsChordalSDPFeasible`. -/
lemma isChordalSDPFeasible_def {V I T : Type*} (net : PowerNetwork V) (T_C : SimpleGraph I)
    (C : I → Finset V) (η : CliqueSelector net.graph C)
    (W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ) (pFlow qFlow : V → V → T → ℝ) :
    IsChordalSDPFeasible net T_C C η W_clique pFlow qFlow ↔
      (∀ (t : T) (i : I), (W_clique t i).PosSemidef) ∧
      (∀ (t : T) (i : I), (W_clique t i).IsHermitian) ∧
      (∀ t : T, IsTreeOverlapConsistent T_C C (W_clique t)) ∧
      (∀ (v w : V) (t : T) (hadj : net.graph.Adj v w),
        pFlow v w t = (shorLiftedComplexFlow (net.seriesAdmittance v w)
          (η.diagEntry (W_clique t) v) (η.edgeEntry (W_clique t) hadj)).re) ∧
      (∀ (v w : V) (t : T) (hadj : net.graph.Adj v w),
        qFlow v w t = (shorLiftedComplexFlow (net.seriesAdmittance v w)
          (η.diagEntry (W_clique t) v) (η.edgeEntry (W_clique t) hadj)).im) ∧
      IsSOCPThermalBounded net pFlow qFlow ∧
      (∀ (v : V) (t : T), (net.vMin v) ^ 2 ≤ (η.diagEntry (W_clique t) v).re ∧
        (η.diagEntry (W_clique t) v).re ≤ (net.vMax v) ^ 2) ∧
      (∀ t : T, η.diagEntry (W_clique t) net.refBus = 1) := Iff.rfl

/-- Active-flow vanishing discrepancy on chordal SDP relaxations: if the literal off-diagonal
imaginary constraint `(η.edgeEntry (W_clique t) hadj).im = 0` is imposed at an incident lossless
line `(net.refBus, w)` (`net.gLine net.refBus w = 0`), then `pFlow net.refBus w t = 0`. -/
theorem isChordalSDPFeasible_zero_active_flow_of_edge_im_zero {V I T : Type*}
    {net : PowerNetwork V} {T_C : SimpleGraph I} {C : I → Finset V}
    {η : CliqueSelector net.graph C} {W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ}
    {pFlow qFlow : V → V → T → ℝ} (h : IsChordalSDPFeasible net T_C C η W_clique pFlow qFlow)
    {w : V} (t : T) (hadj : net.graph.Adj net.refBus w)
    (hg : net.gLine net.refBus w = 0) (him : (η.edgeEntry (W_clique t) hadj).im = 0) :
    pFlow net.refBus w t = 0 := by
  rcases h with ⟨-, -, -, hp, -, -, -, href⟩
  rw [hp net.refBus w t hadj, shorLiftedComplexFlow_apply, PowerNetwork.seriesAdmittance_apply, hg,
    href t]
  simp [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, him]

/-- Convexity of the chordal SDP feasible region over `(W_clique, pFlow, qFlow)`. -/
theorem convex_isChordalSDPFeasible {V I T : Type*} (net : PowerNetwork V)
    (T_C : SimpleGraph I) (C : I → Finset V) (η : CliqueSelector net.graph C) :
    Convex ℝ {x : (T → ∀ i : I, Matrix (C i) (C i) ℂ) × (V → V → T → ℝ) × (V → V → T → ℝ) |
      IsChordalSDPFeasible net T_C C η x.1 x.2.1 x.2.2} := by
  rintro ⟨W₁, p₁, q₁⟩ ⟨hpsd₁, hherm₁, htree₁, hp₁, hq₁, hsocp₁, hv₁, href₁⟩
    ⟨W₂, p₂, q₂⟩ ⟨hpsd₂, hherm₂, htree₂, hp₂, hq₂, hsocp₂, hv₂, href₂⟩ a b ha hb hab
  refine ⟨fun t i ↦ (posSemidef_real_smul_complex (hpsd₁ t i) ha).add
      (posSemidef_real_smul_complex (hpsd₂ t i) hb),
    fun t i ↦ (isHermitian_real_smul_complex (hherm₁ t i) a).add
      (isHermitian_real_smul_complex (hherm₂ t i) b),
    fun t i j hadj v w hvi hwi hvj hwj ↦ ?_,
    fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_,
    isSOCPThermalBounded_convex_combo hsocp₁ hsocp₂ ha hb hab, fun v t ↦ ?_, fun t ↦ ?_⟩
  · change (a : ℂ) * W₁ t i ⟨v, hvi⟩ ⟨w, hwi⟩ + (b : ℂ) * W₂ t i ⟨v, hvi⟩ ⟨w, hwi⟩ =
      (a : ℂ) * W₁ t j ⟨v, hvj⟩ ⟨w, hwj⟩ + (b : ℂ) * W₂ t j ⟨v, hvj⟩ ⟨w, hwj⟩
    have h1 : W₁ t i ⟨v, hvi⟩ ⟨w, hwi⟩ = W₁ t j ⟨v, hvj⟩ ⟨w, hwj⟩ :=
      htree₁ t hadj v w hvi hwi hvj hwj
    have h2 : W₂ t i ⟨v, hvi⟩ ⟨w, hwi⟩ = W₂ t j ⟨v, hvj⟩ ⟨w, hwj⟩ :=
      htree₂ t hadj v w hvi hwi hvj hwj
    rw [h1, h2]
  · change a * p₁ v w t + b * p₂ v w t =
      (shorLiftedComplexFlow (net.seriesAdmittance v w)
        ((a : ℂ) * η.diagEntry (W₁ t) v + (b : ℂ) * η.diagEntry (W₂ t) v)
        ((a : ℂ) * η.edgeEntry (W₁ t) hadj + (b : ℂ) * η.edgeEntry (W₂ t) hadj)).re
    change a * p₁ v w t + b * p₂ v w t =
      (shorLiftedComplexFlow (net.seriesAdmittance v w)
        (a • η.diagEntry (W₁ t) v + b • η.diagEntry (W₂ t) v)
        (a • η.edgeEntry (W₁ t) hadj + b • η.edgeEntry (W₂ t) hadj)).re
    rw [shorLiftedComplexFlow_add, shorLiftedComplexFlow_smul, shorLiftedComplexFlow_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re]
    have h1 := hp₁ v w t hadj; have h2 := hp₂ v w t hadj
    change p₁ v w t = _ at h1; change p₂ v w t = _ at h2
    rw [h1, h2]; rfl
  · change a * q₁ v w t + b * q₂ v w t =
      (shorLiftedComplexFlow (net.seriesAdmittance v w)
        (a • η.diagEntry (W₁ t) v + b • η.diagEntry (W₂ t) v)
        (a • η.edgeEntry (W₁ t) hadj + b • η.edgeEntry (W₂ t) hadj)).im
    rw [shorLiftedComplexFlow_add, shorLiftedComplexFlow_smul, shorLiftedComplexFlow_smul,
      Complex.add_im, Complex.smul_im, Complex.smul_im]
    have h1 := hq₁ v w t hadj; have h2 := hq₂ v w t hadj
    change q₁ v w t = _ at h1; change q₂ v w t = _ at h2
    rw [h1, h2]; rfl
  · change (net.vMin v) ^ 2 ≤ ((a : ℂ) * η.diagEntry (W₁ t) v +
        (b : ℂ) * η.diagEntry (W₂ t) v).re ∧
      ((a : ℂ) * η.diagEntry (W₁ t) v + (b : ℂ) * η.diagEntry (W₂ t) v).re ≤ (net.vMax v) ^ 2
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact real_interval_convex_combo (hv₁ v t) (hv₂ v t) ha hb hab
  · change (a : ℂ) * η.diagEntry (W₁ t) net.refBus +
      (b : ℂ) * η.diagEntry (W₂ t) net.refBus = 1
    have h1 := href₁ t; have h2 := href₂ t
    change η.diagEntry (W₁ t) net.refBus = 1 at h1
    change η.diagEntry (W₂ t) net.refBus = 1 at h2
    rw [h1, h2, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

/-- **Complex Shor → Chordal restriction**: restricting any global complex Shor feasible matrix
trajectory `W` to principal clique submatrices `W_clique t i := (W t).submatrix Subtype.val
Subtype.val` produces a feasible point of `IsChordalSDPFeasible` for any clique decomposition and
selector `η`. -/
theorem IsComplexShorFeasible.isChordalSDPFeasible {V I T : Type*} {net : PowerNetwork V}
    {W : T → Matrix V V ℂ} {pFlow qFlow : V → V → T → ℝ}
    (T_C : SimpleGraph I) (C : I → Finset V) (η : CliqueSelector net.graph C)
    (h : IsComplexShorFeasible net W pFlow qFlow) :
    IsChordalSDPFeasible net T_C C η
      (fun t i ↦ (W t).submatrix (Subtype.val : C i → V) Subtype.val) pFlow qFlow := by
  rcases h with ⟨hPSD, hHerm, hp, hq, hSOCP, hv, href⟩
  refine ⟨fun t i ↦ (hPSD t).submatrix Subtype.val, fun t i ↦ (hHerm t).submatrix Subtype.val,
    fun t _ _ _ _ _ _ _ _ _ ↦ rfl,
    fun v w t hadj ↦ hp v w t hadj, fun v w t hadj ↦ hq v w t hadj,
    hSOCP, fun v t ↦ hv v t, fun t ↦ href t⟩

/-- Global PSD completion of a chordal SDP matrix collection `W_clique`: first assemble the
clique-averaged partial matrix `cliqueAveragedMatrix C W_clique` on `G_ext`, then apply
`reversePEOCompletion` along a perfect elimination ordering `σ` of `G_ext`. -/
noncomputable def chordalCompletedMatrix {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G_ext : SimpleGraph V} [DecidableRel G_ext.Adj] (hChord : G_ext.IsChordal)
    (C : I → Finset V) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) : Matrix V V ℂ :=
  let n := Fintype.card V
  let σ : Fin n ≃ V := (isChordal_iff_exists_isPerfectElimination.mp hChord).choose
  reversePEOCompletion G_ext σ (cliqueAveragedMatrix C W_clique)

/-- Definitional expansion of `chordalCompletedMatrix`. -/
lemma chordalCompletedMatrix_def {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G_ext : SimpleGraph V} [DecidableRel G_ext.Adj] (hChord : G_ext.IsChordal)
    (C : I → Finset V) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) :
    chordalCompletedMatrix hChord C W_clique =
      reversePEOCompletion G_ext
        (isChordal_iff_exists_isPerfectElimination.mp hChord).choose
        (cliqueAveragedMatrix C W_clique) := rfl

/-- Dominant-eigenpair spectral voltage reconstruction from the completed global matrix of a
chordal SDP solution. -/
noncomputable def chordalReconstructVoltage {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G_ext : SimpleGraph V} [DecidableRel G_ext.Adj] (hChord : G_ext.IsChordal)
    (refBus : V) (C : I → Finset V) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) (v : V) : ℂ :=
  shorReconstructVoltage refBus (chordalCompletedMatrix hChord C W_clique) v

/-- Definitional expansion of `chordalReconstructVoltage`. -/
lemma chordalReconstructVoltage_def {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G_ext : SimpleGraph V} [DecidableRel G_ext.Adj] (hChord : G_ext.IsChordal)
    (refBus : V) (C : I → Finset V) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) :
    chordalReconstructVoltage hChord refBus C W_clique =
      shorReconstructVoltage refBus (chordalCompletedMatrix hChord C W_clique) := rfl

/-- Pointwise evaluation of `chordalReconstructVoltage`. -/
@[simp, grind =]
lemma chordalReconstructVoltage_apply {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G_ext : SimpleGraph V} [DecidableRel G_ext.Adj] (hChord : G_ext.IsChordal)
    (refBus : V) (C : I → Finset V) (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) (v : V) :
    chordalReconstructVoltage hChord refBus C W_clique v =
      shorReconstructVoltage refBus (chordalCompletedMatrix hChord C W_clique) v := rfl

/-- **Explicit Chordal SDP → Complex Shor Completion (`chordalCompletedMatrix`)**: for any finite
chordal supergraph `G_ext ≥ net.graph` and any tree decomposition `(T_C, C)` of `G_ext` covering
all maximal cliques of `G_ext`, completing any chordal SDP feasible trajectory `W_clique` via
`chordalCompletedMatrix` produces a feasible trajectory of `IsComplexShorFeasible` that agrees with
`W_clique` on every diagonal entry and every edge of `G_ext`. -/
theorem IsChordalSDPFeasible.isComplexShorFeasible_chordalCompletedMatrix
    {V I T : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {net : PowerNetwork V} {G_ext : SimpleGraph V} [DecidableRel G_ext.Adj]
    {T_C : SimpleGraph I} {C : I → Finset V} (hle : net.graph ≤ G_ext)
    (hChord : G_ext.IsChordal) (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (hCov : ∀ K ∈ G_ext.maximalCliquesFinset, ∃ i : I, K ⊆ C i)
    {η : CliqueSelector net.graph C} {W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ}
    {pFlow qFlow : V → V → T → ℝ}
    (h : IsChordalSDPFeasible net T_C C η W_clique pFlow qFlow) :
    IsComplexShorFeasible net (fun t ↦ chordalCompletedMatrix hChord C (W_clique t))
        pFlow qFlow ∧
      (∀ (t : T) (i : I) (v w : V) (hv : v ∈ C i) (hw : w ∈ C i),
        (v = w ∨ G_ext.Adj v w) →
          chordalCompletedMatrix hChord C (W_clique t) v w = W_clique t i ⟨v, hv⟩ ⟨w, hw⟩) := by
  rcases h with ⟨hPSD, -, htree, hp, hq, hSOCP, hv, href⟩
  let σ : Fin (Fintype.card V) ≃ V :=
    (isChordal_iff_exists_isPerfectElimination.mp hChord).choose
  have hσ : G_ext.IsPerfectElimination σ :=
    (isChordal_iff_exists_isPerfectElimination.mp hChord).choose_spec
  let W_part : T → Matrix V V ℂ := fun t ↦ cliqueAveragedMatrix C (W_clique t)
  have hmax_psd (t : T) (K : Finset V) (hK : K ∈ G_ext.maximalCliquesFinset) :
      ((W_part t).submatrix (Subtype.val : K → V) Subtype.val).PosSemidef := by
    obtain ⟨i₀, hKi₀⟩ := hCov K hK
    let f : K → C i₀ := fun x ↦ ⟨x.1, hKi₀ x.2⟩
    have hsub : (W_part t).submatrix (Subtype.val : K → V) Subtype.val =
        (W_clique t i₀).submatrix f f := by
      ext x y
      exact cliqueAveragedMatrix_apply_eq_of_tree hTD (htree t) i₀ (hKi₀ x.2) (hKi₀ y.2)
    exact hsub ▸ (hPSD t i₀).submatrix f
  have hW_psd (t : T) : (chordalCompletedMatrix hChord C (W_clique t)).PosSemidef :=
    posSemidef_reversePEOCompletion hσ (hmax_psd t)
  have hW_diag (t : T) (v : V) :
      chordalCompletedMatrix hChord C (W_clique t) v v = η.diagEntry (W_clique t) v := by
    have h1 := reversePEOCompletion_eq_of_eq_or_adj G_ext σ (W_part t) (Or.inl (rfl : v = v))
    have h2 := η.diagEntry_eq_cliqueAveragedMatrix hTD (htree t) v
    exact h1.symm.trans h2.symm
  have hW_edge (t : T) {v w : V} (hadj : net.graph.Adj v w) :
      chordalCompletedMatrix hChord C (W_clique t) v w = η.edgeEntry (W_clique t) hadj := by
    have h1 := reversePEOCompletion_eq_of_eq_or_adj G_ext σ (W_part t) (Or.inr (hle hadj))
    have h2 := η.edgeEntry_eq_cliqueAveragedMatrix hTD (htree t) hadj
    exact h1.symm.trans h2.symm
  refine ⟨⟨hW_psd, fun t ↦ (hW_psd t).isHermitian,
    fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, hSOCP, fun v t ↦ ?_, fun t ↦ ?_⟩, ?_⟩
  · dsimp only
    rw [hp v w t hadj, hW_diag t v, hW_edge t hadj]
  · dsimp only
    rw [hq v w t hadj, hW_diag t v, hW_edge t hadj]
  · dsimp only
    simpa [hW_diag t v] using hv v t
  · dsimp only
    rw [hW_diag t net.refBus, href t]
  · intro t i v w hv_i hw_i hvw
    have h1 := reversePEOCompletion_eq_of_eq_or_adj G_ext σ (W_part t) hvw
    have h2 := cliqueAveragedMatrix_apply_eq_of_tree hTD (htree t) i hv_i hw_i
    exact h1.symm.trans h2

/-- **Chordal SDP → Complex Shor PSD completion**: for any finite chordal supergraph `G_ext ≥
net.graph` and any tree decomposition `(T_C, C)` of `G_ext` covering all maximal cliques of `G_ext`
(including clique trees and merged clique trees), any chordal SDP feasible collection `W_clique`
completes to a global `W_hat : T → Matrix V V ℂ` satisfying `IsComplexShorFeasible net W_hat
pFlow qFlow` and agreeing with `W_clique` on every diagonal entry and every edge of `G_ext` (and
on all clique submatrices whenever every bag `C i` is a clique of `G_ext`). -/
theorem IsChordalSDPFeasible.exists_isComplexShorFeasible {V I T : Type*} [Fintype V]
    [Finite I] {net : PowerNetwork V} {G_ext : SimpleGraph V}
    {T_C : SimpleGraph I} {C : I → Finset V} (hle : net.graph ≤ G_ext)
    (hChord : G_ext.IsChordal) (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (hCov : ∀ K ∈ G_ext.maximalCliquesFinset, ∃ i : I, K ⊆ C i)
    {η : CliqueSelector net.graph C} {W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ}
    {pFlow qFlow : V → V → T → ℝ}
    (h : IsChordalSDPFeasible net T_C C η W_clique pFlow qFlow) :
    ∃ W_hat : T → Matrix V V ℂ,
      IsComplexShorFeasible net W_hat pFlow qFlow ∧
        (∀ (t : T) (i : I) (v w : V) (hv : v ∈ C i) (hw : w ∈ C i),
          (v = w ∨ G_ext.Adj v w) → W_hat t v w = W_clique t i ⟨v, hv⟩ ⟨w, hw⟩) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  exact ⟨fun t ↦ chordalCompletedMatrix hChord C (W_clique t),
    h.isComplexShorFeasible_chordalCompletedMatrix hle hChord hTD hCov⟩

/-- **Master Exact Equivalence (Chordal SDP ↔ Complex Shor SDP)**: for any finite chordal
supergraph `G_ext ≥ net.graph` and any tree decomposition `(T_C, C)` covering all maximal cliques
of `G_ext` (including clique trees and merged clique trees), `(pFlow, qFlow)` is feasible for
`IsChordalSDPFeasible` if and only if it is feasible for `IsComplexShorFeasible`. -/
theorem exists_isChordalSDPFeasible_iff_exists_isComplexShorFeasible {V I T : Type*} [Fintype V]
    [Finite I] (net : PowerNetwork V) {G_ext : SimpleGraph V}
    {T_C : SimpleGraph I} {C : I → Finset V} (hle : net.graph ≤ G_ext)
    (hChord : G_ext.IsChordal) (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (hCov : ∀ K ∈ G_ext.maximalCliquesFinset, ∃ i : I, K ⊆ C i)
    (η : CliqueSelector net.graph C) (pFlow qFlow : V → V → T → ℝ) :
    (∃ W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ,
        IsChordalSDPFeasible net T_C C η W_clique pFlow qFlow) ↔
      (∃ W : T → Matrix V V ℂ, IsComplexShorFeasible net W pFlow qFlow) :=
  ⟨fun ⟨_, h⟩ ↦
    let ⟨W_hat, hW, _⟩ := h.exists_isComplexShorFeasible hle hChord hTD hCov
    ⟨W_hat, hW⟩,
   fun ⟨_, h⟩ ↦ ⟨_, h.isChordalSDPFeasible T_C C η⟩⟩

/-- **Junction-Tree Equivalence on Symbolic Cholesky Extensions**: for any bus elimination
ordering `π : Fin n ≃ V` and any junction tree `(T_C, C)` of `G_ext := symbolicCholesky net.graph
π`, the chordal SDP relaxation `IsChordalSDPFeasible` is equivalent to `IsComplexShorFeasible`
(and hence to `IsRealShorFeasible`), with the exact completed global matrix agreeing with every
junction-tree clique block `W_clique t i`. -/
theorem exists_isChordalSDP_iff_isComplexShor_of_isJunctionTree
    {V I T : Type*} [Finite V] [Finite I] (net : PowerNetwork V) {n : ℕ}
    (π : Fin n ≃ V) {T_C : SimpleGraph I} {C : I → Finset V}
    (hJT : (symbolicCholesky net.graph π).IsJunctionTree T_C (fun i ↦ (C i : Set V)))
    (η : CliqueSelector net.graph C) (pFlow qFlow : V → V → T → ℝ) :
    (∃ W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ,
        IsChordalSDPFeasible net T_C C η W_clique pFlow qFlow) ↔
      (∃ W : T → Matrix V V ℂ, IsComplexShorFeasible net W pFlow qFlow) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine exists_isChordalSDPFeasible_iff_exists_isComplexShorFeasible net
    (le_symbolicCholesky net.graph π) (isChordal_symbolicCholesky net.graph π)
    hJT.isTreeDecomposition (fun K hK ↦ ?_) η pFlow qFlow
  obtain ⟨i, hi⟩ := hJT.exists_bag_eq_of_maximal_isClique
    ((symbolicCholesky net.graph π).maximal_isClique_of_mem_maximalCliquesFinset hK)
  exact ⟨i, fun v hv ↦ by rw [← Finset.mem_coe, hi]; exact hv⟩

/-- **Exactness of Chordal SDP under Rank-One Completions**: if `W_clique` is feasible for
`IsChordalSDPFeasible` and its global positive-semidefinite completion
`chordalCompletedMatrix hChord C (W_clique t)` has rank one (`complexRankOneLift v₀`) at each period
`t`, then `chordalReconstructVoltage` recovers a voltage trajectory `V_rec` satisfying unit
reference-bus normalization `V_rec net.refBus t = 1`, exact matrix lifting
`complexRankOneLift (V_rec · t) = chordalCompletedMatrix hChord C (W_clique t)`, and exact
`IsConservativeACOPFFeasible` feasibility. -/
theorem isConservativeACOPFFeasible_of_rankOne_chordalSDP
    {V I T : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {net : PowerNetwork V} {G_ext : SimpleGraph V} [DecidableRel G_ext.Adj]
    {T_C : SimpleGraph I} {C : I → Finset V} (hle : net.graph ≤ G_ext)
    (hChord : G_ext.IsChordal) (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (hCov : ∀ K ∈ G_ext.maximalCliquesFinset, ∃ i : I, K ⊆ C i)
    (hvMin : ∀ v : V, 0 ≤ net.vMin v) (hvMax : ∀ v : V, 0 ≤ net.vMax v)
    {η : CliqueSelector net.graph C} {W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ}
    {pFlow qFlow : V → V → T → ℝ}
    (h : IsChordalSDPFeasible net T_C C η W_clique pFlow qFlow)
    (hrank1 : ∀ t : T, ∃ v₀ : V → ℂ,
      chordalCompletedMatrix hChord C (W_clique t) = complexRankOneLift v₀) :
    let V_rec : V → T → ℂ :=
      fun v t ↦ chordalReconstructVoltage hChord net.refBus C (W_clique t) v
    (∀ t : T, V_rec net.refBus t = 1) ∧
      (∀ t : T, complexRankOneLift (V_rec · t) = chordalCompletedMatrix hChord C (W_clique t)) ∧
      IsConservativeACOPFFeasible net V_rec pFlow qFlow := by
  intro V_rec
  obtain ⟨hShor, -⟩ := h.isComplexShorFeasible_chordalCompletedMatrix hle hChord hTD hCov
  obtain ⟨hLift, hAC⟩ :=
    isConservativeACOPFFeasible_of_rankOne_complexShor hvMin hvMax hShor hrank1
  exact ⟨hAC.2.2.2, hLift, hAC⟩

/-- **Uniqueness of Positive-Semidefinite Completion for Nonvanishing Rank-One Lifts on Connected
Graphs**: if `G` is connected, `v₀ : V → ℂ` is nowhere zero, and `W : Matrix V V ℂ` is positive
semidefinite and agrees with `complexRankOneLift v₀` on all diagonal entries and edges of `G`, then
`W = complexRankOneLift v₀` globally. -/
theorem eq_complexRankOneLift_of_posSemidef_of_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hConn : G.Connected) {v₀ : V → ℂ} (hv₀ : ∀ v : V, v₀ v ≠ 0)
    {W : Matrix V V ℂ} (hPSD : W.PosSemidef)
    (hEq : ∀ v w : V, (v = w ∨ G.Adj v w) → W v w = complexRankOneLift v₀ v w) :
    W = complexRankOneLift v₀ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hedge (x : V) {u w : V} (hadj : G.Adj u w) :
      W x u * (star (v₀ u))⁻¹ = W x w * (star (v₀ w))⁻¹ := by
    let cu : ℂ := (star (v₀ u))⁻¹
    let cw : ℂ := (star (v₀ w))⁻¹
    let z : V → ℂ := fun k ↦ (if k = u then cu else 0) - (if k = w then cw else 0)
    have hWz (a : V) : (W *ᵥ z) a = W a u * cu - W a w * cw := by
      simp [z, mulVec, dotProduct, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
    have hsu : star (v₀ u) * cu = 1 := mul_inv_cancel₀ (star_ne_zero.mpr (hv₀ u))
    have hsw : star (v₀ w) * cw = 1 := mul_inv_cancel₀ (star_ne_zero.mpr (hv₀ w))
    have hrow_u : W u u * cu - W u w * cw = 0 := by
      rw [hEq u u (.inl rfl), hEq u w (.inr hadj), complexRankOneLift_apply,
        complexRankOneLift_apply, mul_assoc, hsu, mul_assoc, hsw, sub_self]
    have hrow_w : W w u * cu - W w w * cw = 0 := by
      rw [hEq w u (.inr hadj.symm), hEq w w (.inl rfl), complexRankOneLift_apply,
        complexRankOneLift_apply, mul_assoc, hsu, mul_assoc, hsw, sub_self]
    have hdot : star z ⬝ᵥ (W *ᵥ z) = 0 := by
      have hexp : star z ⬝ᵥ (W *ᵥ z) =
          star cu * (W u u * cu - W u w * cw) - star cw * (W w u * cu - W w w * cw) := by
        simp [dotProduct, hWz, z, sub_mul, apply_ite (starRingEnd ℂ), map_zero, ite_mul, zero_mul,
          Finset.sum_sub_distrib]
      rw [hexp, hrow_u, hrow_w, mul_zero, mul_zero, sub_self]
    have hker : W *ᵥ z = 0 := hPSD.dotProduct_mulVec_zero_iff.mp hdot
    have hx := congrFun hker x
    rw [hWz x, Pi.zero_apply] at hx
    exact sub_eq_zero.mp hx
  have hwalk (x : V) {u y : V} (p : G.Walk u y) :
      W x u * (star (v₀ u))⁻¹ = W x y * (star (v₀ y))⁻¹ := by
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hedge x hadj).trans ih
  ext x y
  obtain ⟨p⟩ := hConn x y
  have hxy := (hwalk x p).symm
  rw [hEq x x (.inl rfl), complexRankOneLift_apply, mul_assoc,
    mul_inv_cancel₀ (star_ne_zero.mpr (hv₀ x)), mul_one] at hxy
  calc
    W x y = W x y * ((star (v₀ y))⁻¹ * star (v₀ y)) := by
        rw [inv_mul_cancel₀ (star_ne_zero.mpr (hv₀ y)), mul_one]
    _ = (W x y * (star (v₀ y))⁻¹) * star (v₀ y) := (mul_assoc _ _ _).symm
    _ = v₀ x * star (v₀ y) := by rw [hxy]
    _ = complexRankOneLift v₀ x y := rfl

/-- Exact spectral voltage recovery on `complexRankOneLift v₀` whenever `v₀ refBus = 1`:
`shorReconstructVoltage refBus (complexRankOneLift v₀)` recovers `v₀` identically. -/
theorem shorReconstructVoltage_eq_of_refBus_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) {v₀ : V → ℂ} (href : v₀ refBus = 1) :
    shorReconstructVoltage refBus (complexRankOneLift v₀) = v₀ := by
  have href_lift : complexRankOneLift v₀ refBus refBus = 1 := by
    simp [complexRankOneLift_apply, href]
  obtain ⟨hrec_ref, hrec_lift⟩ := shorReconstructVoltage_complexRankOneLift refBus href_lift
  ext v
  have hv := congrArg (fun M ↦ M v refBus) hrec_lift
  rw [complexRankOneLift_apply, complexRankOneLift_apply, hrec_ref, href, star_one, mul_one,
    mul_one] at hv
  exact hv

/-- **Exact Chordal PSD Completion of Lifted Nonvanishing Voltages**: on any connected finite
chordal graph `G_ext` with bags `C : I → Finset V` covering all maximal cliques of `G_ext`,
restricting `complexRankOneLift v₀` (for nowhere-zero `v₀ : V → ℂ`) to clique submatrices and
applying `chordalCompletedMatrix` recovers `complexRankOneLift v₀` identically. -/
theorem chordalCompletedMatrix_submatrix_eq {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G_ext : SimpleGraph V} [DecidableRel G_ext.Adj] (hChord : G_ext.IsChordal)
    (hConn : G_ext.Connected) {C : I → Finset V}
    (hCov : ∀ K ∈ G_ext.maximalCliquesFinset, ∃ i : I, K ⊆ C i)
    {v₀ : V → ℂ} (hv₀ : ∀ v : V, v₀ v ≠ 0) :
    chordalCompletedMatrix hChord C
        (fun i : I ↦ (complexRankOneLift v₀).submatrix (Subtype.val : C i → V) Subtype.val) =
      complexRankOneLift v₀ := by
  let W_cl : ∀ i : I, Matrix (C i) (C i) ℂ :=
    fun i ↦ (complexRankOneLift v₀).submatrix (Subtype.val : C i → V) Subtype.val
  let σ : Fin (Fintype.card V) ≃ V :=
    (isChordal_iff_exists_isPerfectElimination.mp hChord).choose
  have hσ : G_ext.IsPerfectElimination σ :=
    (isChordal_iff_exists_isPerfectElimination.mp hChord).choose_spec
  have hcons : IsAllPairsOverlapConsistent C W_cl := fun _ _ _ _ _ _ _ _ ↦ rfl
  have hpart_cl {K : Finset V} (hK : K ∈ G_ext.maximalCliquesFinset) {v w : V}
      (hv : v ∈ K) (hw : w ∈ K) :
      cliqueAveragedMatrix C W_cl v w = complexRankOneLift v₀ v w := by
    obtain ⟨i₀, hKi₀⟩ := hCov K hK
    exact cliqueAveragedMatrix_apply_eq hcons i₀ (hKi₀ hv) (hKi₀ hw)
  have hmax_psd (K : Finset V) (hK : K ∈ G_ext.maximalCliquesFinset) :
      ((cliqueAveragedMatrix C W_cl).submatrix (Subtype.val : K → V) Subtype.val).PosSemidef := by
    have hsub :
        (cliqueAveragedMatrix C W_cl).submatrix (Subtype.val : K → V) (Subtype.val : K → V) =
          (complexRankOneLift v₀).submatrix (Subtype.val : K → V) (Subtype.val : K → V) := by
      ext x y; exact hpart_cl hK x.2 y.2
    exact hsub ▸ (posSemidef_complexRankOneLift v₀).submatrix Subtype.val
  have hPSD : (chordalCompletedMatrix hChord C W_cl).PosSemidef :=
    posSemidef_reversePEOCompletion hσ hmax_psd
  refine eq_complexRankOneLift_of_posSemidef_of_connected hConn hv₀ hPSD fun v w hvw ↦ ?_
  have h1 := reversePEOCompletion_eq_of_eq_or_adj G_ext σ (cliqueAveragedMatrix C W_cl) hvw
  have hcl_vw : G_ext.IsClique (({v, w} : Finset V) : Set V) := by
    rcases hvw with rfl | hadj
    · simp
    · rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
      exact ⟨isClique_singleton w, fun _ hx _ ↦ (Set.mem_singleton_iff.mp hx) ▸ hadj⟩
  obtain ⟨K, hK, hvwK⟩ := G_ext.exists_mem_maximalCliquesFinset_of_isClique hcl_vw
  exact h1.symm.trans (hpart_cl hK (hvwK (by simp)) (hvwK (by simp)))

/-- **Exact Chordal Voltage Reconstruction from Clique Submatrices**: on any connected finite
chordal graph `G_ext` with bags `C : I → Finset V` covering all maximal cliques of `G_ext`, for any
nowhere-zero voltage vector `v₀ : V → ℂ` normalized by `v₀ refBus = 1`, `chordalReconstructVoltage`
applied to the clique submatrices of `complexRankOneLift v₀` recovers `v₀` identically. -/
theorem chordalReconstructVoltage_submatrix_complexRankOneLift
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G_ext : SimpleGraph V} [DecidableRel G_ext.Adj] (hChord : G_ext.IsChordal)
    (hConn : G_ext.Connected) (refBus : V) {C : I → Finset V}
    (hCov : ∀ K ∈ G_ext.maximalCliquesFinset, ∃ i : I, K ⊆ C i)
    {v₀ : V → ℂ} (hv₀ : ∀ v : V, v₀ v ≠ 0) (href : v₀ refBus = 1) :
    chordalReconstructVoltage hChord refBus C
        (fun i : I ↦ (complexRankOneLift v₀).submatrix (Subtype.val : C i → V) Subtype.val) =
      v₀ := by
  rw [chordalReconstructVoltage_def, chordalCompletedMatrix_submatrix_eq hChord hConn hCov hv₀]
  exact shorReconstructVoltage_eq_of_refBus_eq_one refBus href

/-- **Exact Chordal Voltage Recovery for Feasible ACOPF Operating Points**: on any connected power
network (`net.graph.Connected`) with strictly positive minimum voltage bounds (`0 < net.vMin v`) and
any chordal extension `G_ext ≥ net.graph` covered by clique bags `C`, restricting the rank-one lift
of any `IsConservativeACOPFFeasible` trajectory `Vphasor` to `C` and applying
`chordalReconstructVoltage` recovers `Vphasor` identically at every bus and time period. -/
theorem IsConservativeACOPFFeasible.chordalReconstructVoltage_submatrix
    {V I T : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {net : PowerNetwork V} (hNetConn : net.graph.Connected)
    {G_ext : SimpleGraph V} [DecidableRel G_ext.Adj] (hle : net.graph ≤ G_ext)
    (hChord : G_ext.IsChordal) {C : I → Finset V}
    (hCov : ∀ K ∈ G_ext.maximalCliquesFinset, ∃ i : I, K ⊆ C i)
    (hvMin : ∀ v : V, 0 < net.vMin v)
    {Vphasor : V → T → ℂ} {pFlow qFlow : V → V → T → ℝ}
    (hAC : IsConservativeACOPFFeasible net Vphasor pFlow qFlow) (t : T) :
    chordalReconstructVoltage hChord net.refBus C
        (fun i : I ↦
          (complexRankOneLift (Vphasor · t)).submatrix (Subtype.val : C i → V) Subtype.val) =
      (Vphasor · t) :=
  chordalReconstructVoltage_submatrix_complexRankOneLift hChord (hNetConn.mono hle) net.refBus hCov
    (fun v ↦ norm_pos_iff.mp ((hvMin v).trans_le (hAC.2.1 v t).1)) (hAC.2.2.2 t)

/-- **Sharpness of Connectivity and Nonvanishing Voltages for Rank-One PSD Completion Uniqueness**:
1. On the disconnected chordal 2-bus graph `⊥ : SimpleGraph (Fin 2)`, the nowhere-zero normalized
   voltage `v₀ = ![1, 1]` (`v₀ 0 = 1`) admits the rank-2 identity matrix `1` as a positive
   semidefinite completion agreeing with `complexRankOneLift v₀` on all diagonals and edges of `⊥`,
   yet `(1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ complexRankOneLift v₀`.
2. On the connected chordal 3-bus path `pathGraph 3`, the separator-vanishing normalized voltage
   `v₀ = ![1, 0, 1]` (`v₀ 0 = 1`, `v₀ 1 = 0`) admits `Matrix.diagonal ![1, 0, 1]` as a positive
   semidefinite completion agreeing with `complexRankOneLift v₀` on all diagonals and edges of
   `pathGraph 3`, yet `Matrix.diagonal ![1, 0, 1] ≠ complexRankOneLift v₀`. -/
theorem sharpness_eq_complexRankOneLift_of_posSemidef_of_connected :
    ((⊥ : SimpleGraph (Fin 2)).IsChordal ∧
      (∀ v : Fin 2, (![1, 1] : Fin 2 → ℂ) v ≠ 0) ∧ (![1, 1] : Fin 2 → ℂ) 0 = 1 ∧
      ∃ W : Matrix (Fin 2) (Fin 2) ℂ, W.PosSemidef ∧
        (∀ v w : Fin 2, (v = w ∨ (⊥ : SimpleGraph (Fin 2)).Adj v w) →
          W v w = complexRankOneLift (![1, 1] : Fin 2 → ℂ) v w) ∧
        W ≠ complexRankOneLift (![1, 1] : Fin 2 → ℂ)) ∧
    ((pathGraph 3).IsChordal ∧ (pathGraph 3).Connected ∧ (![1, 0, 1] : Fin 3 → ℂ) 0 = 1 ∧
      ∃ W : Matrix (Fin 3) (Fin 3) ℂ, W.PosSemidef ∧
        (∀ v w : Fin 3, (v = w ∨ (pathGraph 3).Adj v w) →
          W v w = complexRankOneLift (![1, 0, 1] : Fin 3 → ℂ) v w) ∧
        W ≠ complexRankOneLift (![1, 0, 1] : Fin 3 → ℂ)) := by
  refine ⟨⟨isAcyclic_bot.isChordal, fun v ↦ by fin_cases v <;> simp, rfl, 1, PosSemidef.one,
    fun v w hvw ↦ ?_, fun heq ↦ ?_⟩,
    ⟨(isAcyclic_pathGraph 3).isChordal, (isTree_pathGraph_add_one 2).connected, rfl,
      Matrix.diagonal ![1, 0, 1], ?_, fun v w hvw ↦ ?_, fun heq ↦ ?_⟩⟩
  · rcases hvw with rfl | hadj
    · fin_cases v <;> simp [complexRankOneLift_apply]
    · exact hadj.elim
  · have h01 := congrArg (fun M ↦ M 0 1) heq
    simp [complexRankOneLift_apply] at h01
  · exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  · have hn02 : ¬ (pathGraph 3).Adj 0 2 := by decide
    have hn20 : ¬ (pathGraph 3).Adj 2 0 := by decide
    fin_cases v <;> fin_cases w <;> simp_all [complexRankOneLift_apply]
  · have h02 := congrArg (fun M ↦ M 0 2) heq
    simp [complexRankOneLift_apply] at h02

end ChordalShor

end Papers.arxiv_2602_14136
