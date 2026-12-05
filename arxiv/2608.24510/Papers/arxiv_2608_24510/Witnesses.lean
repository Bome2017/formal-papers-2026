module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.Approx
public import Papers.arxiv_2608_24510.Defs
public import Papers.arxiv_2608_24510.HypercubeMLA
public import Papers.arxiv_2608_24510.ThreePartitionSetup
public import Mathlib.Combinatorics.SimpleGraph.Star
import Papers.arxiv_2608_24510.Caterpillar
import Papers.arxiv_2608_24510.CliqueOpt
import Papers.arxiv_2608_24510.StructuralLemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate witnesses on multi-vertex graphs (`n ≥ 4`) and
multi-triple 3-Partition instances (`n = 2`, 6 items) demonstrating joint satisfiability and
non-vacuity of all main structures, predicates, and decision problems in
`Papers.arxiv_2608_24510`, proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2608_24510.witnessCat`: a 5-vertex non-path, non-star caterpillar with spine
  `[0, 1]`, two legs attached to `0` (`2, 3`), and one leg attached to `1` (`4`).
* `Papers.arxiv_2608_24510.witnessCatGraph`: concrete `Cslib.Complexity.Graph` encoding of
  `witnessCat`.

## Main results

* `Papers.arxiv_2608_24510.witnessCat_isFullDegreeCaterpillar`,
  `Papers.arxiv_2608_24510.witnessCat_isOptimal_top`: non-degenerate caterpillar and clique
  optimality witnesses on `Fin 5`.
* `Papers.arxiv_2608_24510.starGraph_4_isOptimalMLA`,
  `Papers.arxiv_2608_24510.hypercube_2_isOptimalMLA`,
  `Papers.arxiv_2608_24510.starfy_hypercube_2_witness`: non-degenerate optimal MLA and `Starfy`
  witnesses on `K_{1,3}` and `Q_2`.
* `Papers.arxiv_2608_24510.threePartition_yes_witness`,
  `Papers.arxiv_2608_24510.threePartition_no_witness`: 6-item YES and NO witnesses for
  `ThreePartition`.
* `Papers.arxiv_2608_24510.gic_witness_yes`, `Papers.arxiv_2608_24510.gic_witness_no`,
  `Papers.arxiv_2608_24510.gicFixed_witness_yes`, `Papers.arxiv_2608_24510.gicFixed_witness_no`,
  `Papers.arxiv_2608_24510.tic_witness_yes`, `Papers.arxiv_2608_24510.tic_witness_no`,
  `Papers.arxiv_2608_24510.ticLegged_witness_yes`,
  `Papers.arxiv_2608_24510.ticLegged_witness_no`,
  `Papers.arxiv_2608_24510.ticFixedHost_witness_yes`,
  `Papers.arxiv_2608_24510.ticFixedHost_witness_no`: 5-vertex YES and NO witnesses for every
  decision problem (`GiC`, `GiCFixed`, `TiC`, `TiCLegged`, `TiCFixedHost`).
-/

public section

namespace Papers.arxiv_2608_24510

open SimpleGraph Cslib.Complexity

/-! ### 5-vertex non-path, non-star caterpillar witness -/

/-- Spine-and-legs layout of a 5-vertex caterpillar on `Fin 5` with spine `[0, 1]`,
legs `2, 3` attached to `0`, and leg `4` attached to `1`. -/
def witnessCatLayout : CaterpillarLayout (Fin 5) where
  spine := [0, 1]
  segIdx
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 0
    | 4 => 1
  spine_ne_nil := by simp
  spine_nodup := by decide
  segIdx_spine i := by fin_cases i <;> rfl

/-- The concrete 5-vertex caterpillar on `Fin 5` (spine `0-1`, legs `0-2`, `0-3`, `1-4`). -/
def witnessCat : SimpleGraph (Fin 5) :=
  witnessCatLayout.toSimpleGraph

private theorem witnessCatLayout_legs_zero :
    witnessCatLayout.legs ⟨0, by decide⟩ = {2, 3} := by
  ext v
  rw [CaterpillarLayout.mem_legs]
  fin_cases v <;> decide

private theorem witnessCatLayout_legs_one :
    witnessCatLayout.legs ⟨1, by decide⟩ = {4} := by
  ext v
  rw [CaterpillarLayout.mem_legs]
  fin_cases v <;> decide

/-- `witnessCat` is a caterpillar (with 5 vertices, 2 spine vertices, and 3 legs). -/
theorem witnessCat_isCaterpillar : IsCaterpillar witnessCat :=
  witnessCatLayout.toSimpleGraph_isCaterpillar

/-- `witnessCat` is a degree-3 caterpillar. -/
theorem witnessCat_isDegreeCaterpillar : IsDegreeCaterpillar 3 witnessCat := by
  refine witnessCatLayout.toSimpleGraph_isDegreeCaterpillar ?_ (Or.inl (by omega))
  rw [CaterpillarLayout.hasMaxDegree_iff]
  intro i
  fin_cases i
  · rw [witnessCatLayout_legs_zero]; decide
  · rw [witnessCatLayout_legs_one]; decide

/-- `witnessCat` is a 2-legged caterpillar. -/
theorem witnessCat_isLeggedCaterpillar : IsLeggedCaterpillar 2 witnessCat := by
  refine witnessCatLayout.toSimpleGraph_isLeggedCaterpillar_of_hasMaxLegs ?_ (Or.inr ⟨?_, ?_⟩)
  · rw [CaterpillarLayout.hasMaxLegs_iff]
    intro i
    fin_cases i
    · rw [witnessCatLayout_legs_zero]; decide
    · rw [witnessCatLayout_legs_one]; decide
  · rw [witnessCatLayout_legs_zero]; decide
  · change 0 < (witnessCatLayout.legs ⟨1, by decide⟩).card
    rw [witnessCatLayout_legs_one]; decide

private theorem witnessCat_adj_iff (u v : Fin 5) :
    witnessCat.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := by
  unfold witnessCat
  simp only [CaterpillarLayout.toSimpleGraph_adj, CaterpillarLayout.isSpine_iff,
    CaterpillarLayout.isLeg_iff, CaterpillarLayout.spineVert_eq_get, witnessCatLayout]
  fin_cases u <;> fin_cases v <;> decide

private theorem witnessCat_degree (v : Fin 5) :
    (by classical exact witnessCat.degree v) =
      match v with
      | 0 => 3
      | 1 => 2
      | 2 => 1
      | 3 => 1
      | 4 => 1 := by
  classical
  match v with
  | 0 =>
    have hnb : witnessCat.neighborFinset (0 : Fin 5) = {1, 2, 3} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, witnessCat_adj_iff]
      fin_cases w <;> decide
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]; decide
  | 1 =>
    have hnb : witnessCat.neighborFinset (1 : Fin 5) = {0, 4} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, witnessCat_adj_iff]
      fin_cases w <;> decide
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]; decide
  | 2 =>
    have hnb : witnessCat.neighborFinset (2 : Fin 5) = {0} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, witnessCat_adj_iff]
      fin_cases w <;> decide
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]; decide
  | 3 =>
    have hnb : witnessCat.neighborFinset (3 : Fin 5) = {0} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, witnessCat_adj_iff]
      fin_cases w <;> decide
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]; decide
  | 4 =>
    have hnb : witnessCat.neighborFinset (4 : Fin 5) = {1} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, witnessCat_adj_iff]
      fin_cases w <;> decide
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]; decide

private theorem witnessCat_nonLeafSet : nonLeafSet witnessCat = {0, 1} := by
  classical
  ext v
  rw [mem_nonLeafSet_iff]
  have hd := witnessCat_degree v
  fin_cases v <;> simp_all

/-- `witnessCat` is a full degree-3 caterpillar on `Fin 5`. -/
theorem witnessCat_isFullDegreeCaterpillar : IsFullDegreeCaterpillar 3 witnessCat := by
  classical
  rw [isFullDegreeCaterpillar_iff]
  refine ⟨witnessCat_isDegreeCaterpillar, 1, fun v hv ↦ ?_⟩
  rw [witnessCat_nonLeafSet] at hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · left
    exact witnessCat_degree 0
  · right
    refine ⟨rfl, ?_⟩
    have hfilt :
        (witnessCat.neighborFinset (1 : Fin 5)).filter (fun w ↦ w ∈ nonLeafSet witnessCat) =
          {0} := by
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, witnessCat_adj_iff,
        witnessCat_nonLeafSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases w <;> decide
    rw [hfilt]; decide

/-- `witnessCat` is an optimal degree-3 caterpillar for the complete graph `K_5`
(instantiating Lemma `prop:opt_clique`). -/
theorem witnessCat_isOptimal_top :
    IsOptimalFor (degreeCaterpillars (Fin 5) 3) (⊤ : SimpleGraph (Fin 5)) witnessCat :=
  isOptimal_top_of_isFullDegreeCaterpillar (by omega) witnessCat_isFullDegreeCaterpillar

/-! ### Optimal MLA and Starfy witnesses on `K_{1,3}` and `Q_2` -/

/-- The 4-vertex star `K_{1,3}` achieves optimal MLA cost `4` (instantiating
Lemma `lm:star_into_path`). -/
theorem starGraph_4_isOptimalMLA :
    ∃ π : LinearArrangement (Fin 4),
      IsOptimalMLA (SimpleGraph.starGraph (0 : Fin 4)) π ∧
      mlaCost (SimpleGraph.starGraph (0 : Fin 4)) π = 4 := by
  let π : LinearArrangement (Fin 4) :=
    (Equiv.swap (0 : Fin 4) 1).trans (finCongr (Fintype.card_fin 4).symm)
  have hval : (π 0).val = 1 := by
    dsimp only [π]
    change (Equiv.swap (0 : Fin 4) 1 0).val = 1
    decide
  refine ⟨π, ?_, ?_⟩
  · rw [isOptimalMLA_starGraph_iff]
    right
    exact ⟨⟨2, rfl⟩, Or.inl (by omega)⟩
  · rw [mlaCost_starGraph, hval]
    have h2 := two_mul_starPathCost (n := 4) (j := 1) (by omega)
    omega

/-- The 4-vertex hypercube `Q_2` attains optimal MLA under the binary ordering
(instantiating `isOptimalMLA_hypercubeGraph_binary`). -/
theorem hypercube_2_isOptimalMLA :
    IsOptimalMLA (SimpleGraph.hypercubeGraph 2) (hypercubeBinaryArrangement 2) :=
  isOptimalMLA_hypercubeGraph_binary 2

/-- `starfyGraph` applied to `Q_2` with `Δ = 3` produces a valid degree-3 caterpillar. -/
theorem starfy_hypercube_2_witness :
    IsDegreeCaterpillar 3
      (starfyGraph (SimpleGraph.hypercubeGraph 2) (Δ := 3) (by omega)
        (hypercubeBinaryArrangement 2)) :=
  starfyGraph_isDegreeCaterpillar _ (by omega) _

/-! ### Non-degenerate 6-item `ThreePartition` witnesses -/

/-- Non-degenerate 6-item (`n = 2`) YES-instance of `ThreePartition`:
`[3, 3, 4, 3, 3, 4]` with target `B = 10`. -/
theorem threePartition_yes_witness :
    (⟨[3, 3, 4, 3, 3, 4], 10⟩ : ThreePartitionInstance) ∈ ThreePartition := by
  refine mem_ThreePartition_of_triples [(3, 3, 4), (3, 3, 4)]
    (by simp [flattenTriples_cons, flattenTriples_nil])
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> rfl) ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  dsimp only
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Non-degenerate 6-item (`n = 2`) NO-instance of `ThreePartition`:
`[3, 3, 3, 4, 4, 4]` with target `B = 10` (total sum `21 ≠ 20`). -/
theorem threePartition_no_witness :
    (⟨[3, 3, 3, 4, 4, 4], 10⟩ : ThreePartitionInstance) ∉ ThreePartition := by
  rw [mem_ThreePartition]
  rintro ⟨n, hlen, _, f, _, hf_sum⟩
  dsimp only at hlen hf_sum
  have hn : n = 2 := by simp at hlen; omega
  subst hn
  let xs : List ℕ := [3, 3, 3, 4, 4, 4]
  have hsum_all : (∑ i : Fin 6, xs[i.val]'i.isLt) = 21 := by
    rw [Fin.sum_univ_six]; decide
  have hpart : (∑ i : Fin 6, xs[i.val]'i.isLt) =
      ∑ j : Fin 2, ∑ i ∈ Finset.univ.filter fun i : Fin 6 ↦ f i = j, xs[i.val]'i.isLt := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp
    · intro j₁ _ j₂ _ hne; change Disjoint _ _
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have h20 : (∑ j : Fin 2, ∑ i ∈ Finset.univ.filter fun i : Fin 6 ↦ f i = j,
      xs[i.val]'i.isLt) = 20 := by
    have hcongr : ∀ j : Fin 2,
        (∑ i ∈ Finset.univ.filter fun i : Fin 6 ↦ f i = j, xs[i.val]'i.isLt) = 10 :=
      fun j ↦ hf_sum j
    rw [Finset.sum_congr rfl fun j _ ↦ hcongr j]
    simp
  omega

/-! ### Concrete 5-vertex `Graph` YES/NO witnesses for all five decision problems -/

/-- Concrete `Cslib.Complexity.Graph` encoding of the 5-vertex caterpillar `witnessCat`. -/
def witnessCatGraph : Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 1), (0, 2), (0, 3), (1, 4)]⟩

private def witnessCatIso : witnessCat ≃g witnessCatGraph.induced where
  toFun i := ⟨i.val, by
    fin_cases i <;> simp [witnessCatGraph]⟩
  invFun v := ⟨v.1, by
    have hv := v.2
    simp only [witnessCatGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h | h | h <;> rw [h] <;> omega⟩
  left_inv i := Fin.ext rfl
  right_inv v := Subtype.ext rfl
  map_rel_iff' := by
    intro u v
    change witnessCatGraph.induced.Adj ⟨u.val, _⟩ ⟨v.val, _⟩ ↔ witnessCat.Adj u v
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj, witnessCat_adj_iff]
    fin_cases u <;> fin_cases v <;> simp [witnessCatGraph]

private theorem witnessCatGraph_isTree : witnessCatGraph.induced.IsTree :=
  witnessCatIso.isTree_iff.mp witnessCatLayout.toSimpleGraph_isTree

private theorem witnessCatGraph_isDegreeCaterpillar :
    IsDegreeCaterpillar 3 witnessCatGraph.induced :=
  (isDegreeCaterpillar_iso witnessCatIso).mp witnessCat_isDegreeCaterpillar

private theorem witnessCatGraph_isLeggedCaterpillar :
    IsLeggedCaterpillar 2 witnessCatGraph.induced :=
  (isLeggedCaterpillar_iso witnessCatIso).mp witnessCat_isLeggedCaterpillar

private theorem witnessCatGraph_edgeCard :
    (by classical exact witnessCatGraph.induced.edgeFinset.card) = 4 := by
  classical
  have hcard_eq : witnessCatGraph.induced.edgeFinset.card = witnessCat.edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map witnessCatIso.symm e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rw [SimpleGraph.mem_edgeFinset]
        change s(witnessCatIso.symm u, witnessCatIso.symm v) ∈ witnessCat.edgeSet
        rw [SimpleGraph.mem_edgeSet]
        exact witnessCatIso.symm.map_rel_iff.mpr he
    · intro e₁ _ e₂ _ h
      have h' := congrArg (Sym2.map witnessCatIso) h
      simpa [Sym2.map_map] using h'
    · intro e he
      refine ⟨Sym2.map witnessCatIso e, ?_, by simp [Sym2.map_map]⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rw [SimpleGraph.mem_edgeFinset]
        change s(witnessCatIso u, witnessCatIso v) ∈ witnessCatGraph.induced.edgeSet
        rw [SimpleGraph.mem_edgeSet]
        exact witnessCatIso.map_rel_iff.mpr he
  rw [hcard_eq]
  have htree := witnessCatLayout.toSimpleGraph_isTree
  have h := htree.card_edgeFinset
  change witnessCat.edgeFinset.card + 1 = Fintype.card (Fin 5) at h
  simp only [Fintype.card_fin] at h
  omega

private theorem witnessCatGraph_cost_self :
    graphCost witnessCatGraph.induced witnessCatGraph.induced = 4 := by
  classical
  rw [graphCost_eq_sum_edgeFinset]
  have h1 : ∀ e ∈ witnessCatGraph.induced.edgeFinset,
      Sym2.lift ⟨fun u v ↦ witnessCatGraph.induced.dist u v,
        fun _ _ ↦ SimpleGraph.dist_comm⟩ e = 1 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact SimpleGraph.dist_eq_one_iff_adj.mpr he
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  exact witnessCatGraph_edgeCard

/-- Non-degenerate 5-vertex YES-instance of `GiC`. -/
theorem gic_witness_yes : (⟨witnessCatGraph, 3, 4⟩ : GiCInstance) ∈ GiC := by
  rw [mem_GiC]
  exact ⟨by decide, witnessCatGraph.induced, witnessCatGraph_isDegreeCaterpillar,
    le_of_eq witnessCatGraph_cost_self⟩

/-- Non-degenerate 5-vertex NO-instance of `GiC`. -/
theorem gic_witness_no : (⟨witnessCatGraph, 3, 3⟩ : GiCInstance) ∉ GiC := by
  classical
  rw [mem_GiC]
  rintro ⟨_, C, hC, hcost⟩
  have hconn := (isCaterpillar_iff.mp (isDegreeCaterpillar_iff.mp hC).1).1.1
  have hge := card_edgeFinset_le_graphCost (G := witnessCatGraph.induced) hconn
  have h4 := witnessCatGraph_edgeCard
  dsimp only at hcost h4
  omega

/-- Non-degenerate 5-vertex YES-instance of `GiCFixed 3`. -/
theorem gicFixed_witness_yes : (⟨witnessCatGraph, 4⟩ : GiCFixedInstance) ∈ GiCFixed 3 := by
  rw [mem_GiCFixed]
  exact ⟨witnessCatGraph.induced, witnessCatGraph_isDegreeCaterpillar,
    le_of_eq witnessCatGraph_cost_self⟩

/-- Non-degenerate 5-vertex NO-instance of `GiCFixed 3`. -/
theorem gicFixed_witness_no : (⟨witnessCatGraph, 3⟩ : GiCFixedInstance) ∉ GiCFixed 3 := by
  classical
  rw [mem_GiCFixed]
  rintro ⟨C, hC, hcost⟩
  have hconn := (isCaterpillar_iff.mp (isDegreeCaterpillar_iff.mp hC).1).1.1
  have hge := card_edgeFinset_le_graphCost (G := witnessCatGraph.induced) hconn
  have h4 := witnessCatGraph_edgeCard
  dsimp only at hcost h4
  omega

/-- Non-degenerate 5-vertex YES-instance of `TiC`. -/
theorem tic_witness_yes : (⟨witnessCatGraph, 3, 4⟩ : GiCInstance) ∈ TiC := by
  rw [mem_TiC]
  exact ⟨witnessCatGraph_isTree, by decide, witnessCatGraph.induced,
    witnessCatGraph_isDegreeCaterpillar, le_of_eq witnessCatGraph_cost_self⟩

/-- Non-degenerate 5-vertex NO-instance of `TiC`. -/
theorem tic_witness_no : (⟨witnessCatGraph, 3, 3⟩ : GiCInstance) ∉ TiC := by
  intro h
  rw [mem_TiC] at h
  exact gic_witness_no (mem_GiC.mpr h.2)

/-- Non-degenerate 5-vertex YES-instance of `TiCLegged`. -/
theorem ticLegged_witness_yes : (⟨witnessCatGraph, 2, 4⟩ : GiCInstance) ∈ TiCLegged := by
  rw [mem_TiCLegged]
  exact ⟨witnessCatGraph_isTree, witnessCatGraph.induced, witnessCatGraph_isLeggedCaterpillar,
    le_of_eq witnessCatGraph_cost_self⟩

/-- Non-degenerate 5-vertex NO-instance of `TiCLegged`. -/
theorem ticLegged_witness_no : (⟨witnessCatGraph, 2, 3⟩ : GiCInstance) ∉ TiCLegged := by
  classical
  rw [mem_TiCLegged]
  rintro ⟨_, C, hC, hcost⟩
  have hconn := (isCaterpillar_iff.mp (isLeggedCaterpillar_iff.mp hC).1).1.1
  have hge := card_edgeFinset_le_graphCost (G := witnessCatGraph.induced) hconn
  have h4 := witnessCatGraph_edgeCard
  dsimp only at hcost h4
  omega

/-- Non-degenerate 5-vertex YES-instance of `TiCFixedHost`. -/
theorem ticFixedHost_witness_yes :
    (⟨witnessCatGraph, witnessCatGraph, 4⟩ : TiCFixedHostInstance) ∈ TiCFixedHost := by
  rw [mem_TiCFixedHost]
  refine ⟨witnessCatGraph_isTree,
    (isLeggedCaterpillar_iff.mp witnessCatGraph_isLeggedCaterpillar).1, Equiv.refl _, ?_⟩
  have hcomap : witnessCatGraph.induced.comap (Equiv.refl _) = witnessCatGraph.induced := rfl
  rw [hcomap]
  exact le_of_eq witnessCatGraph_cost_self

/-- Non-degenerate 5-vertex NO-instance of `TiCFixedHost`. -/
theorem ticFixedHost_witness_no :
    (⟨witnessCatGraph, witnessCatGraph, 3⟩ : TiCFixedHostInstance) ∉ TiCFixedHost := by
  classical
  rw [mem_TiCFixedHost]
  rintro ⟨_, hhost, π, hcost⟩
  let e : witnessCatGraph.induced.comap π ≃g witnessCatGraph.induced :=
    { toEquiv := π, map_rel_iff' := Iff.rfl }
  have hconn := (e.isTree_iff.mpr (isCaterpillar_iff.mp hhost).1).1
  have hge := card_edgeFinset_le_graphCost (G := witnessCatGraph.induced) hconn
  have h4 := witnessCatGraph_edgeCard
  dsimp only at hcost h4
  omega

end Papers.arxiv_2608_24510
