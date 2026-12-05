module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Koshelev, "Modularity in planted
   partition model", arXiv:2609.07896, https://arxiv.org/abs/2609.07896, DOI:
   https://doi.org/10.1007/s10287-023-00466-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2609_07896.Modularity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Classical Unweighted Graph Modularity and the Planted Partition Model

This module formalizes Section 1's unweighted graph modularity definitions, `{0, 1}`-weight
specialization bridges, and the Planted Partition Random Graph Model of Mikhail Koshelev,
*Modularity in planted partition model* (`arXiv:2609.07896`):

1. **Classical unweighted graph modularity**: internal edge count `subsetEdges`, edge contribution
   `graphEdgeContribution`, degree tax `graphDegreeTax`, partition modularity
   `graphPartitionModularity`, and maximum modularity `graphModularity`, together with exact
   `{0, 1}`-weight bridges to `Modularity.lean` via `WeightedGraph.simpleGraphWeight` and concrete
   evaluations on edgeless (`⊥`) and complete (`⊤`) graphs.
2. **Planted Partition Model**: general cluster-size planted partition probability measure
   `plantedPartitionGen` on `Σ i : Fin k, Fin (n i)`, equal-cluster planted partition probability
   measure `plantedPartition n k p q` (`G(n, k, p, q)`) on `Fin (n * k)`, isomorphism pushforward
   between the two models, and reduction to the Erdős–Rényi model `G(V, p)` when `p = q` or
   `k = 1`.

## Main declarations

- `subsetEdges`, `interWeight_simpleGraphWeight`, `subsetWeight_simpleGraphWeight`,
  `totalWeight_simpleGraphWeight`, `weightedDegree_simpleGraphWeight`.
- `graphEdgeContribution`, `graphEdgeContribution_eq_weighted`, `graphEdgeContribution_eq_one_sub`,
  `graphDegreeTax`, `graphDegreeTax_eq_weighted`, `graphPartitionModularity`,
  `graphPartitionModularity_eq_weighted`, `graphModularity`, `graphModularity_eq_weighted`,
  `graphModularity_bot`, `graphModularity_top`.
- `plantedPartitionEdgeProbGen`, `plantedPartitionGen`, `plantedPartitionEdgeProb`,
  `plantedPartition`, `plantedPartition_eq_binomialRandom_of_eq`,
  `plantedPartition_one_eq_binomialRandom`, `clusterVertexEquiv`,
  `plantedPartition_eq_map_plantedPartitionGen`.

## Source correspondence

`main.tex` (Section 1, lines 73–126):
- Definition 1.1 (`main.tex:73-75`): `plantedPartitionGen`, `plantedPartition`,
  `plantedPartition_eq_map_plantedPartitionGen`.
- Definition 1.2 (`main.tex:87-93`): `graphEdgeContribution`, `graphEdgeContribution_eq_one_sub`.
- Definition 1.3 (`main.tex:95-97`): `graphDegreeTax`.
- Definition 1.4 (`main.tex:101-107`): `graphPartitionModularity`.
- Definition 1.5 (`main.tex:111-116`): `graphModularity`, `graphModularity_bot`,
  `graphModularity_top`.
- Weighted generalization (`main.tex:118-124`): `graphPartitionModularity_eq_weighted`,
  `graphModularity_eq_weighted`.
-/

public section

namespace Papers.arxiv_2609_07896

open Finset MeasureTheory ProbabilityTheory unitInterval WeightedGraph SimpleGraph
open scoped BigOperators ENNReal SimpleGraph

/-! ### 1. Internal Edge Counts and `{0, 1}`-Weight Bridges -/

section SubsetEdges

variable {V : Type*}

/-- Number of unordered edges of `G` with both endpoints in `A`. -/
noncomputable def subsetEdges (G : SimpleGraph V) (A : Finset V) : ℕ :=
  (G.edgeSet ∩ {e : Sym2 V | ∀ v ∈ e, v ∈ A}).ncard

/-- Definitional expansion of `subsetEdges`. -/
theorem subsetEdges_def (G : SimpleGraph V) (A : Finset V) :
    subsetEdges G A = (G.edgeSet ∩ {e : Sym2 V | ∀ v ∈ e, v ∈ A}).ncard := by
  rfl

/-- Finset-filter formula for `subsetEdges` on a finite vertex type. -/
theorem subsetEdges_eq_card_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    subsetEdges G A = #(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A) := by
  have hset : G.edgeSet ∩ {e : Sym2 V | ∀ v ∈ e, v ∈ A} =
      ↑(G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A) := by
    ext e
    simp [mem_edgeFinset]
  rw [subsetEdges_def, hset, Set.ncard_coe_finset]

@[simp, grind =]
theorem subsetEdges_empty (G : SimpleGraph V) : subsetEdges G ∅ = 0 := by
  have hempty : G.edgeSet ∩ {e : Sym2 V | ∀ v ∈ e, v ∈ (∅ : Finset V)} = ∅ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_inter_iff, mem_edgeSet, Set.mem_ofPred_eq, Finset.notMem_empty,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hall
    exact hall u (Sym2.mem_mk_left u v)
  rw [subsetEdges_def, hempty, Set.ncard_empty]

/-- Double-counting identity: `2 * subsetEdges G A` equals `#(G.interedges A A)`. -/
theorem two_mul_subsetEdges_eq_card_interedges [Finite V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    2 * subsetEdges G A = #(G.interedges A A) := by
  classical
  let _ := Fintype.ofFinite V
  rw [subsetEdges_eq_card_filter]
  let S := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A
  let T := G.interedges A A
  have hfib : ∀ e ∈ S, #(T.filter fun p : V × V ↦ s(p.1, p.2) = e) = 2 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    simp only [S, Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
    have huv : u ≠ v := G.ne_of_adj he.1
    have hu : u ∈ A := he.2 u (Sym2.mem_mk_left u v)
    have hv : v ∈ A := he.2 v (Sym2.mem_mk_right u v)
    have hset : (T.filter fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [T, Finset.mem_filter, SimpleGraph.mem_interedges_iff, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _, _⟩, hxy | hxy⟩
        · exact Or.inl hxy
        · exact Or.inr hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hu, hv, he.1⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hv, hu, he.1.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair (fun h ↦ huv (Prod.mk.inj h).1)]
  have hmap : ∀ p ∈ T, s(p.1, p.2) ∈ S := by
    rintro ⟨u, v⟩ hp
    simp only [T, SimpleGraph.mem_interedges_iff] at hp
    simp only [S, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    refine ⟨hp.2.2, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hp.1
    · exact hp.2.1
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hcard
  exact hcard.symm

/-- `interWeight (simpleGraphWeight G) A B` equals `#(G.interedges A B)`. -/
theorem interWeight_simpleGraphWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    interWeight (simpleGraphWeight G) A B = #(G.interedges A B) := by
  rw [interWeight_def, SimpleGraph.interedges, Rel.interedges, Finset.card_filter,
    Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [simpleGraphWeight_eq_ite]
  split_ifs <;> simp

/-- `subsetWeight (simpleGraphWeight G) A` equals `subsetEdges G A`. -/
theorem subsetWeight_simpleGraphWeight [Finite V] (G : SimpleGraph V) (A : Finset V) :
    subsetWeight (simpleGraphWeight G) A = subsetEdges G A := by
  classical
  rw [subsetWeight_def, interWeight_simpleGraphWeight,
    ← two_mul_subsetEdges_eq_card_interedges]
  push_cast
  ring

end SubsetEdges

/-! ### 2. Classical Unweighted Graph Modularity -/

section UnweightedModularity

variable {V : Type*} [Fintype V]

/-- `totalWeight (simpleGraphWeight G)` equals `G.edgeSet.ncard`. -/
theorem totalWeight_simpleGraphWeight (G : SimpleGraph V) :
    totalWeight (simpleGraphWeight G) = G.edgeSet.ncard := by
  classical
  rw [totalWeight_def, subsetWeight_simpleGraphWeight, subsetEdges_eq_card_filter]
  have hfilt : (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ (Finset.univ : Finset V)) =
      G.edgeFinset := by
    ext e; simp
  rw [hfilt, ← Set.ncard_coe_finset, coe_edgeFinset]

/-- `weightedDegree (simpleGraphWeight G) v` equals `G.degree v`. -/
theorem weightedDegree_simpleGraphWeight (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    weightedDegree (simpleGraphWeight G) v = G.degree v := by
  rw [weightedDegree_eq_sum]
  simp_rw [simpleGraphWeight_eq_ite]
  rw [Finset.sum_boole, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]

/-- Edge contribution of a vertex partition `P` of an unweighted finite graph `G`. -/
noncomputable def graphEdgeContribution [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  if G.edgeSet.ncard = 0 then 0
  else ∑ A ∈ P.parts, (subsetEdges G A : ℝ) / (G.edgeSet.ncard : ℝ)

/-- Definitional expansion of `graphEdgeContribution`. -/
theorem graphEdgeContribution_def [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    graphEdgeContribution G P =
      if G.edgeSet.ncard = 0 then 0
      else ∑ A ∈ P.parts, (subsetEdges G A : ℝ) / (G.edgeSet.ncard : ℝ) := by
  rfl

/-- Unweighted `graphEdgeContribution` agrees with `edgeContribution` on `simpleGraphWeight G`. -/
theorem graphEdgeContribution_eq_weighted [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    graphEdgeContribution G P = edgeContribution (simpleGraphWeight G) P := by
  rw [graphEdgeContribution_def, edgeContribution_def, totalWeight_simpleGraphWeight]
  simp_rw [subsetWeight_simpleGraphWeight, Nat.cast_eq_zero]

/-- Cut-complement rewrite `1 - ∑ A ∈ P.parts, #(G.interedges A Aᶜ) / (2 * |E(G)|)` for unweighted
edge contribution when `G` has at least one edge. -/
theorem graphEdgeContribution_eq_one_sub [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : 0 < G.edgeSet.ncard) (P : Finpartition (Finset.univ : Finset V)) :
    graphEdgeContribution G P =
      1 - ∑ A ∈ P.parts, (#(G.interedges A Aᶜ) : ℝ) / (2 * (G.edgeSet.ncard : ℝ)) := by
  have hw0 : totalWeight (simpleGraphWeight G) ≠ 0 := by
    rw [totalWeight_simpleGraphWeight]
    exact Nat.cast_ne_zero.mpr hG.ne'
  rw [graphEdgeContribution_eq_weighted, edgeContribution_eq_one_sub hw0,
    totalWeight_simpleGraphWeight]
  simp_rw [interWeight_simpleGraphWeight]

/-- Degree tax of a vertex partition `P` of an unweighted finite graph `G`. -/
noncomputable def graphDegreeTax [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  if G.edgeSet.ncard = 0 then 0
  else ∑ A ∈ P.parts,
    (∑ v ∈ A, ((G.neighborSet v).ncard : ℝ)) ^ 2 / (4 * (G.edgeSet.ncard : ℝ) ^ 2)

/-- Formula for `graphDegreeTax` in terms of `G.degree`. -/
theorem graphDegreeTax_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) :
    graphDegreeTax G P =
      if G.edgeSet.ncard = 0 then 0
      else ∑ A ∈ P.parts, (∑ v ∈ A, (G.degree v : ℝ)) ^ 2 / (4 * (G.edgeSet.ncard : ℝ) ^ 2) := by
  unfold graphDegreeTax
  have hdeg : ∀ v : V, (G.neighborSet v).ncard = G.degree v := fun v ↦ by
    have hc : (G.neighborSet v).ncard = #(G.neighborFinset v) := by
      convert Set.ncard_coe_finset (G.neighborFinset v)
      exact (G.coe_neighborFinset v).symm
    rw [hc, G.card_neighborFinset_eq_degree]
  simp_rw [hdeg]

/-- Unweighted `graphDegreeTax` agrees with `degreeTax` on `simpleGraphWeight G`. -/
theorem graphDegreeTax_eq_weighted [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    graphDegreeTax G P = degreeTax (simpleGraphWeight G) P := by
  classical
  rw [graphDegreeTax_def, degreeTax_def, totalWeight_simpleGraphWeight]
  simp_rw [weightedDegree_simpleGraphWeight, Nat.cast_eq_zero]

/-- Modularity `q_G(P) := graphEdgeContribution G P - graphDegreeTax G P` of a vertex partition `P`
of a finite simple graph `G`. -/
noncomputable def graphPartitionModularity [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  graphEdgeContribution G P - graphDegreeTax G P

/-- Definitional expansion of `graphPartitionModularity`. -/
theorem graphPartitionModularity_def [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    graphPartitionModularity G P = graphEdgeContribution G P - graphDegreeTax G P := by
  rfl

/-- Unweighted `graphPartitionModularity` agrees with `partitionModularity` on
`simpleGraphWeight G`. -/
theorem graphPartitionModularity_eq_weighted [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    graphPartitionModularity G P = partitionModularity (simpleGraphWeight G) P := by
  rw [graphPartitionModularity_def, partitionModularity_def,
    graphEdgeContribution_eq_weighted, graphDegreeTax_eq_weighted]

/-- Maximum modularity `q*(G) := max_P q_G(P)` of a finite simple graph over all partitions `P` of
its vertex set `V`. -/
noncomputable def graphModularity (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V
  Finset.univ.sup' Finset.univ_nonempty (graphPartitionModularity G)

/-- Definitional characterization of `graphModularity` with an arbitrary `DecidableEq V`. -/
theorem graphModularity_def [DecidableEq V] (G : SimpleGraph V) :
    graphModularity G = Finset.univ.sup' Finset.univ_nonempty (graphPartitionModularity G) := by
  unfold graphModularity
  have hd : Classical.decEq V = ‹DecidableEq V› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  exact hd ▸ rfl

/-- Unweighted `graphModularity G` coincides with `modularity (simpleGraphWeight G)`. -/
theorem graphModularity_eq_weighted (G : SimpleGraph V) :
    graphModularity G = modularity (simpleGraphWeight G) := by
  classical
  rw [graphModularity_def, modularity_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun P _ ↦
    graphPartitionModularity_eq_weighted G P

/-- Every vertex partition of `G` has modularity at most `graphModularity G`. -/
theorem graphPartitionModularity_le_graphModularity [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    graphPartitionModularity G P ≤ graphModularity G := by
  rw [graphModularity_def]
  exact Finset.le_sup' (graphPartitionModularity G) (Finset.mem_univ P)

/-- Upper-bound characterization of `graphModularity G`. -/
theorem graphModularity_le_iff [DecidableEq V] (G : SimpleGraph V) (c : ℝ) :
    graphModularity G ≤ c ↔
      ∀ P : Finpartition (Finset.univ : Finset V), graphPartitionModularity G P ≤ c := by
  rw [graphModularity_def, Finset.sup'_le_iff]
  simp

/-- Existence of an optimal vertex partition attaining `graphModularity G`. -/
theorem exists_graphPartitionModularity_eq_graphModularity [DecidableEq V] (G : SimpleGraph V) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      graphPartitionModularity G P = graphModularity G := by
  rw [graphModularity_def]
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (graphPartitionModularity G)
  exact ⟨P, hP.symm⟩

/-- Every finite simple graph has nonnegative modularity `0 ≤ graphModularity G`. -/
theorem graphModularity_nonneg (G : SimpleGraph V) : 0 ≤ graphModularity G := by
  rw [graphModularity_eq_weighted]
  exact modularity_nonneg _

/-- Every finite simple graph has modularity at most `1`. -/
theorem graphModularity_le_one (G : SimpleGraph V) : graphModularity G ≤ 1 := by
  classical
  rw [graphModularity_eq_weighted]
  exact modularity_le_one (isGraphWeight_simpleGraphWeight G).nonneg

/-- The edgeless graph `⊥` has modularity `0`. -/
@[simp]
theorem graphModularity_bot : graphModularity (⊥ : SimpleGraph V) = 0 := by
  rw [graphModularity_eq_weighted]
  apply modularity_of_totalWeight_eq_zero
  rw [totalWeight_simpleGraphWeight]
  simp

/-- Every complete graph `⊤` on a finite vertex set has modularity `0`. -/
@[simp]
theorem graphModularity_top : graphModularity (⊤ : SimpleGraph V) = 0 := by
  classical
  refine le_antisymm ?_ (graphModularity_nonneg ⊤)
  rw [graphModularity_le_iff]
  intro P
  by_cases hcard : Fintype.card V ≤ 1
  · have hall : ∀ u v : V, u = v := Fintype.card_le_one_iff.mp hcard
    have h0 : totalWeight (simpleGraphWeight (⊤ : SimpleGraph V)) = 0 := by
      rw [totalWeight_def, subsetWeight_def, interWeight_def]
      suffices (∑ u : V, ∑ v : V, simpleGraphWeight (⊤ : SimpleGraph V) u v) = 0 by
        linarith
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [hall u v]
      exact (isGraphWeight_simpleGraphWeight (⊤ : SimpleGraph V)).diag v
    rw [graphPartitionModularity_eq_weighted, partitionModularity_of_totalWeight_eq_zero h0]
  · have hcard2 : 2 ≤ Fintype.card V := by omega
    have hN2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard2
    have hN1 : 0 < (Fintype.card V : ℝ) - 1 := by linarith
    have hN0 : 0 < (Fintype.card V : ℝ) := by linarith
    have hinter : ∀ A : Finset V,
        interWeight (simpleGraphWeight (⊤ : SimpleGraph V)) A A =
          (A.card : ℝ) * ((A.card : ℝ) - 1) := by
      intro A
      rw [interWeight_simpleGraphWeight]
      have heq : ((⊤ : SimpleGraph V).interedges A A) = (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2) := by
        ext ⟨u, v⟩
        simp only [SimpleGraph.mem_interedges_iff, top_adj, Finset.mem_filter, Finset.mem_product,
          and_assoc]
      have hdiag : ((A ×ˢ A).filter (fun p : V × V ↦ p.1 = p.2)).card = A.card := by
        have himg : ((A ×ˢ A).filter (fun p : V × V ↦ p.1 = p.2)) =
            A.image (fun x ↦ (x, x)) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨hu, _⟩, huv⟩ ↦ ⟨u, hu, rfl, huv⟩,
            fun ⟨x, hx, hx1, hx2⟩ ↦ ⟨⟨hx1 ▸ hx, hx2 ▸ hx⟩, hx1.symm.trans hx2⟩⟩
        rw [himg, Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1)]
      have hadd := Finset.card_filter_add_card_filter_not (s := A ×ˢ A)
        (p := fun p : V × V ↦ p.1 = p.2)
      rw [hdiag, Finset.card_product] at hadd
      have hne : ((A ×ˢ A).filter (fun p : V × V ↦ p.1 ≠ p.2)).card =
          A.card * A.card - A.card :=
        Nat.eq_sub_of_add_eq' hadd
      rw [heq, hne, Nat.cast_sub (Nat.le_mul_self A.card), Nat.cast_mul]
      ring
    have htot : totalWeight (simpleGraphWeight (⊤ : SimpleGraph V)) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
      rw [totalWeight_def, subsetWeight_def, hinter Finset.univ, Finset.card_univ]
    have htot0 : totalWeight (simpleGraphWeight (⊤ : SimpleGraph V)) ≠ 0 := by
      rw [htot]; positivity
    have hreg : IsRegularWeight
        (simpleGraphWeight (⊤ : SimpleGraph V)) ((Fintype.card V : ℝ) - 1) := by
      refine ⟨(isGraphWeight_simpleGraphWeight _).isSymmWeight, fun u ↦ ?_⟩
      rw [weightedDegree_simpleGraphWeight, ← card_neighborFinset_eq_degree]
      have hnb : (⊤ : SimpleGraph V).neighborFinset u = Finset.univ.erase u := by
        ext v; simp [eq_comm]
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Nat.cast_sub (by omega), Nat.cast_one]
    have _hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [graphPartitionModularity_eq_weighted, partitionModularity_def]
    simp only [edgeContribution_def, htot0, ↓reduceIte,
      degreeTax_of_isRegularWeight hreg hN1, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun A _ ↦ ?_
    have hAN : (A.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ A
    rw [subsetWeight_def, hinter A, htot]
    have hterm : (A.card : ℝ) * ((A.card : ℝ) - 1) / 2 /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) -
        (A.card : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 =
        (A.card : ℝ) * ((A.card : ℝ) - (Fintype.card V : ℝ)) /
          ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) := by
      field_simp [hN0.ne', hN1.ne']
      ring
    rw [hterm]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)) (by positivity)

end UnweightedModularity

/-! ### 3. Planted Partition Random Graph Model -/

section PlantedPartitionModel

/-- Edge-probability assignment for the general Planted Partition Model on clusters of sizes
`n : Fin k → ℕ`: intra-cluster edges occur with probability `p` and inter-cluster edges occur with
probability `q`. -/
def plantedPartitionEdgeProbGen {k : ℕ} (n : Fin k → ℕ) (p q : unitInterval) :
    Sym2 (Σ i : Fin k, Fin (n i)) → unitInterval :=
  Sym2.lift ⟨fun u v ↦ if u.1 = v.1 then p else q, fun u v ↦ by simp [eq_comm]⟩

@[simp, grind =]
theorem plantedPartitionEdgeProbGen_mk {k : ℕ} (n : Fin k → ℕ) (p q : unitInterval)
    (u v : Σ i : Fin k, Fin (n i)) :
    plantedPartitionEdgeProbGen n p q s(u, v) = if u.1 = v.1 then p else q := by
  rfl

/-- General Planted Partition Model probability measure on `SimpleGraph (Σ i : Fin k, Fin (n i))`
with cluster sizes `n₁, …, nₖ`, intra-cluster probability `p`, and inter-cluster probability
`q`. -/
noncomputable def plantedPartitionGen (k : ℕ) (n : Fin k → ℕ) (p q : unitInterval) :
    Measure (SimpleGraph (Σ i : Fin k, Fin (n i))) :=
  inhomogeneousRandomMeasure (Σ i : Fin k, Fin (n i)) (plantedPartitionEdgeProbGen n p q)

/-- Definitional expansion of `plantedPartitionGen`. -/
theorem plantedPartitionGen_def (k : ℕ) (n : Fin k → ℕ) (p q : unitInterval) :
    plantedPartitionGen k n p q =
      inhomogeneousRandomMeasure (Σ i : Fin k, Fin (n i)) (plantedPartitionEdgeProbGen n p q) := by
  rfl

/-- `plantedPartitionGen k n p q` is a probability measure. -/
instance instIsProbabilityMeasurePlantedPartitionGen (k : ℕ) (n : Fin k → ℕ)
    (p q : unitInterval) :
    IsProbabilityMeasure (plantedPartitionGen k n p q) := by
  rw [plantedPartitionGen_def]
  infer_instance

/-- Edge-probability assignment for the equal-cluster Planted Partition Model `G(n, k, p, q)` on
`Fin (n * k)`: vertices `i` and `j` lie in the same cluster iff `i.1 / n = j.1 / n`. -/
def plantedPartitionEdgeProb (n k : ℕ) (p q : unitInterval) :
    Sym2 (Fin (n * k)) → unitInterval :=
  Sym2.lift ⟨fun i j ↦ if i.1 / n = j.1 / n then p else q, fun i j ↦ by simp [eq_comm]⟩

@[simp, grind =]
theorem plantedPartitionEdgeProb_mk (n k : ℕ) (p q : unitInterval) (i j : Fin (n * k)) :
    plantedPartitionEdgeProb n k p q s(i, j) = if i.1 / n = j.1 / n then p else q := by
  rfl

/-- Equal-cluster Planted Partition Model `G(n, k, p, q)` probability measure on
`SimpleGraph (Fin (n * k))`. -/
noncomputable def plantedPartition (n k : ℕ) (p q : unitInterval) :
    Measure (SimpleGraph (Fin (n * k))) :=
  inhomogeneousRandomMeasure (Fin (n * k)) (plantedPartitionEdgeProb n k p q)

/-- Definitional expansion of `plantedPartition`. -/
theorem plantedPartition_def (n k : ℕ) (p q : unitInterval) :
    plantedPartition n k p q =
      inhomogeneousRandomMeasure (Fin (n * k)) (plantedPartitionEdgeProb n k p q) := by
  rfl

/-- `plantedPartition n k p q` is a probability measure. -/
instance instIsProbabilityMeasurePlantedPartition (n k : ℕ) (p q : unitInterval) :
    IsProbabilityMeasure (plantedPartition n k p q) := by
  rw [plantedPartition_def]
  infer_instance

/-- When `p = q`, `plantedPartition n k p p` reduces to the classical Erdős–Rényi model
`G(Fin (n * k), p)`. -/
theorem plantedPartition_eq_binomialRandom_of_eq (n k : ℕ) (p : unitInterval) :
    plantedPartition n k p p = G(Fin (n * k), p) := by
  have hconst : plantedPartitionEdgeProb n k p p = fun _ ↦ p := by
    ext e
    induction e using Sym2.ind with | _ i j =>
    simp
  rw [plantedPartition_def, hconst, inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- When `k = 1`, `plantedPartition n 1 p q` reduces to the Erdős–Rényi model
`G(Fin (n * 1), p)`. -/
theorem plantedPartition_one_eq_binomialRandom (n : ℕ) (p q : unitInterval) :
    plantedPartition n 1 p q = G(Fin (n * 1), p) := by
  have hconst : plantedPartitionEdgeProb n 1 p q = fun _ ↦ p := by
    ext e
    induction e using Sym2.ind with | _ i j =>
    by_cases hn0 : n = 0
    · subst hn0; exact Fin.elim0 i
    · have hi : i.1 / n = 0 := Nat.div_eq_of_lt (by omega)
      have hj : j.1 / n = 0 := Nat.div_eq_of_lt (by omega)
      simp [hi, hj]
  rw [plantedPartition_def, hconst, inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- Canonical vertex bijection `(Σ _ : Fin k, Fin n) ≃ Fin (n * k)` sending `(c, j)` to
`c * n + j`. -/
def clusterVertexEquiv (n k : ℕ) : (Σ _ : Fin k, Fin n) ≃ Fin (n * k) :=
  (Equiv.sigmaEquivProd (Fin k) (Fin n)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm k n)))

@[simp]
theorem clusterVertexEquiv_val (n k : ℕ) (u : Σ _ : Fin k, Fin n) :
    (clusterVertexEquiv n k u).1 = u.1.1 * n + u.2.1 := by
  simp [clusterVertexEquiv, finProdFinEquiv]
  ring

/-- Under `clusterVertexEquiv n k` (`n ≥ 1`), division by `n` recovers the cluster index `u.1.1`. -/
theorem clusterVertexEquiv_div {n k : ℕ} (hn : 1 ≤ n) (u : Σ _ : Fin k, Fin n) :
    (clusterVertexEquiv n k u).1 / n = u.1.1 := by
  rw [clusterVertexEquiv_val, add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt u.2.2, zero_add]

/-- Equal-cluster `plantedPartition n k p q` is the pushforward of `plantedPartitionGen` with
constant cluster size `n` along `SimpleGraph.map (clusterVertexEquiv n k).toEmbedding`. -/
theorem plantedPartition_eq_map_plantedPartitionGen {n k : ℕ} (hn : 1 ≤ n)
    (p q : unitInterval) :
    plantedPartition n k p q =
      (plantedPartitionGen k (fun _ ↦ n) p q).map
        (SimpleGraph.map (clusterVertexEquiv n k).toEmbedding) := by
  let eV := clusterVertexEquiv n k
  let fG : SimpleGraph (Σ _ : Fin k, Fin n) ≃ SimpleGraph (Fin (n * k)) :=
    { toFun := SimpleGraph.map eV.toEmbedding
      invFun := SimpleGraph.comap eV.toEmbedding
      left_inv := fun G ↦ by
        ext u v
        simp only [comap_adj, Equiv.coe_toEmbedding]
        refine ⟨?_, fun huv ↦ ⟨eV.injective.ne (G.ne_of_adj huv), u, v, huv, rfl, rfl⟩⟩
        rintro ⟨_, a, b, hab, ha, hb⟩
        rwa [eV.injective ha, eV.injective hb] at hab
      right_inv := fun G ↦ by
        ext u v
        simp only [Equiv.coe_toEmbedding]
        refine ⟨?_, fun huv ↦ ⟨G.ne_of_adj huv, eV.symm u, eV.symm v, ?_,
          eV.apply_symm_apply u, eV.apply_symm_apply v⟩⟩
        · rintro ⟨_, a, b, hab, rfl, rfl⟩; simpa [comap_adj] using hab
        · simpa [comap_adj, eV.apply_symm_apply] using huv }
  change plantedPartition n k p q = (plantedPartitionGen k (fun _ ↦ n) p q).map fG
  ext S
  have hmS : MeasurableSet S := (Set.toFinite S).measurableSet
  rw [Measure.map_apply Measurable.of_discrete hmS, plantedPartition_def, plantedPartitionGen_def,
    inhomogeneousRandomMeasure_apply, inhomogeneousRandomMeasure_apply]
  refine (Fintype.sum_equiv fG _ _ fun G ↦ ?_).symm
  have hmem : G ∈ fG ⁻¹' S ↔ fG G ∈ S := Iff.rfl
  by_cases hG : fG G ∈ S
  · rw [Set.indicator_of_mem (hmem.mpr hG), Set.indicator_of_mem hG]
    congr 1
    classical
    rw [inhomogeneousWeight_def, inhomogeneousWeight_def]
    let eSym : Sym2 (Σ _ : Fin k, Fin n) ≃ Sym2 (Fin (n * k)) :=
      { toFun := Sym2.map eV
        invFun := Sym2.map eV.symm
        left_inv := fun x ↦ by induction x using Sym2.ind with | _ u v => simp
        right_inv := fun y ↦ by induction y using Sym2.ind with | _ u v => simp }
    have hbij : Finset.map eSym.toEmbedding (nonDiagSym2Finset (Σ _ : Fin k, Fin n)) =
        nonDiagSym2Finset (Fin (n * k)) := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_nonDiagSym2Finset_iff]
      refine ⟨?_, fun hy ↦ ⟨eSym.symm y, ?_, eSym.apply_symm_apply y⟩⟩
      · rintro ⟨x, hx, rfl⟩
        exact mt (Sym2.isDiag_map eV.injective).mp hx
      · exact mt (Sym2.isDiag_map eV.symm.injective).mp hy
    rw [← hbij, Finset.prod_map]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    induction x using Sym2.ind with | _ u v =>
    have heSym : eSym.toEmbedding s(u, v) = s(eV u, eV v) := rfl
    have hadj : s(eV u, eV v) ∈ (fG G).edgeSet ↔ s(u, v) ∈ G.edgeSet := by
      simp only [mem_edgeSet, fG, Equiv.coe_fn_mk, Equiv.coe_toEmbedding]
      refine ⟨?_, fun huv ↦ ⟨eV.injective.ne (G.ne_of_adj huv), u, v, huv, rfl, rfl⟩⟩
      rintro ⟨_, a, b, hab, ha, hb⟩
      rwa [eV.injective ha, eV.injective hb] at hab
    have hprob : plantedPartitionEdgeProb n k p q s(eV u, eV v) =
        plantedPartitionEdgeProbGen (fun _ ↦ n) p q s(u, v) := by
      simp only [eV, plantedPartitionEdgeProb_mk, plantedPartitionEdgeProbGen_mk,
        clusterVertexEquiv_div hn, Fin.ext_iff]
    rw [heSym, hprob]
    by_cases h : s(u, v) ∈ G.edgeSet <;> simp [hadj, h]
  · rw [Set.indicator_of_notMem (mt hmem.mp hG), Set.indicator_of_notMem hG]

end PlantedPartitionModel

end Papers.arxiv_2609_07896
