module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import CslibFrontier.Probability.PMF.Expect
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for Pivot-Based Correlation Clustering

This file formalizes Section 2 (`sec:preliminaries`) of David Rasmussen Lolck, Mikkel Thorup,
and Shuyi Yan, *"Pivot based correlation clustering in the presence of good clusters"*
(`arXiv:2603.12052`), including:

- Closed neighborhoods `N(v)` and closed degrees `d(v) = |N(v)|` on active vertex subsets `S ⊆ V`.
- Correlation clustering (`Finpartition S`), clustering disagreement cost, and optimal cost
  `optCostOn G S` / `optCost G`.
- `ε`-good clusters (`def:good`) and `ε`-good-on-average clusters (`def:avg-good`).
- Single-step peeling cost `stepAlgCostOn`, optimal cost decrease `stepOptDecrOn`, and
  **Lemma `lem:expected-step`** (`expected_step_approx`, citing Chawla–Makarychev–Schramm–
  Yaroslavtsev [CMSY15]): if every peeling step satisfies `E[ALG_t] ≤ α E[OPT_t]`, then the
  peeling algorithm is an `α`-approximation.
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

section GraphAndClustering

variable {V : Type*}

/-- Closed neighborhood `N_S(v)` of a vertex `v` restricted to an active vertex set `S`,
consisting of `v` itself (if `v ∈ S`) and all neighbors of `v` in `S`. -/
def closedNeighborOn (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (v : V) : Finset V :=
  S.filter fun w ↦ w = v ∨ G.Adj v w

/-- Closed degree `d_S(v) = |N_S(v)|` of a vertex `v` in an active vertex set `S`. -/
def closedDegreeOn (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (v : V) : ℕ :=
  #(closedNeighborOn G S v)

/-- Closed neighborhood `N(v)` in the full graph `G`, including `v` itself. -/
def closedNeighborFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) : Finset V :=
  closedNeighborOn G Finset.univ v

/-- Closed degree `d(v) = |N(v)|` in the full graph `G`. -/
def closedDegree (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) : ℕ :=
  #(closedNeighborFinset G v)

/-- `closedDegreeOn` equals the cardinality of `closedNeighborOn`. -/
theorem closedDegreeOn_eq_card (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    closedDegreeOn G S v = #(closedNeighborOn G S v) := by
  simp [closedDegreeOn]

/-- `closedDegree` equals the cardinality of `closedNeighborFinset`. -/
theorem closedDegree_eq_card (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) :
    closedDegree G v = #(closedNeighborFinset G v) := by
  simp [closedDegree]

section ClosedNeighborAPI

variable {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {S T : Finset V} {u v w : V}

/-- Membership characterization for `closedNeighborOn`. -/
theorem mem_closedNeighborOn :
    w ∈ closedNeighborOn G S v ↔ w ∈ S ∧ (w = v ∨ G.Adj v w) := by
  simp [closedNeighborOn]

/-- `closedNeighborOn G S v` is a subset of `S`. -/
theorem closedNeighborOn_subset : closedNeighborOn G S v ⊆ S :=
  filter_subset _ _

/-- Every vertex `v ∈ S` belongs to its own closed neighborhood `closedNeighborOn G S v`. -/
theorem mem_closedNeighborOn_self (hv : v ∈ S) : v ∈ closedNeighborOn G S v :=
  mem_closedNeighborOn.mpr ⟨hv, Or.inl rfl⟩

/-- Every vertex `v ∈ S` has nonempty closed neighborhood `closedNeighborOn G S v`. -/
theorem closedNeighborOn_nonempty (hv : v ∈ S) : (closedNeighborOn G S v).Nonempty :=
  ⟨v, mem_closedNeighborOn_self hv⟩

/-- Every vertex `v ∈ S` has positive closed degree `0 < closedDegreeOn G S v`. -/
theorem closedDegreeOn_pos (hv : v ∈ S) : 0 < closedDegreeOn G S v :=
  Finset.card_pos.mpr (closedNeighborOn_nonempty hv)

/-- Closed adjacency is symmetric on `S`. -/
theorem mem_closedNeighborOn_comm (hv : v ∈ S) (hw : w ∈ S) :
    w ∈ closedNeighborOn G S v ↔ v ∈ closedNeighborOn G S w := by
  simp only [mem_closedNeighborOn, hv, hw, true_and]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm),
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩

/-- Monotonicity of `closedNeighborOn` in the active vertex set. -/
theorem closedNeighborOn_mono (hST : S ⊆ T) :
    closedNeighborOn G S v ⊆ closedNeighborOn G T v := by
  intro w hw
  rw [mem_closedNeighborOn] at hw ⊢
  exact ⟨hST hw.1, hw.2⟩

/-- Monotonicity of `closedDegreeOn` in the active vertex set. -/
@[gcongr]
theorem closedDegreeOn_mono (hST : S ⊆ T) :
    closedDegreeOn G S v ≤ closedDegreeOn G T v :=
  Finset.card_le_card (closedNeighborOn_mono hST)

/-- Monotonicity of `closedNeighborOn` in the graph. -/
theorem closedNeighborOn_mono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (hG : G₁ ≤ G₂) :
    closedNeighborOn G₁ S v ⊆ closedNeighborOn G₂ S v := by
  intro w hw
  rw [mem_closedNeighborOn] at hw ⊢
  exact ⟨hw.1, hw.2.imp id (fun hadj ↦ hG hadj)⟩

/-- Restricting `closedNeighborOn G S v` to a subset `T ⊆ S` gives `closedNeighborOn G T v`. -/
theorem closedNeighborOn_inter_eq (hTS : T ⊆ S) :
    closedNeighborOn G S v ∩ T = closedNeighborOn G T v := by
  ext w
  simp only [mem_inter, mem_closedNeighborOn]
  exact ⟨fun ⟨⟨_, h⟩, hwT⟩ ↦ ⟨hwT, h⟩, fun ⟨hwT, h⟩ ↦ ⟨⟨hTS hwT, h⟩, hwT⟩⟩

/-- Membership characterization for `closedNeighborFinset`. -/
theorem mem_closedNeighborFinset [Fintype V] :
    w ∈ closedNeighborFinset G v ↔ w = v ∨ G.Adj v w := by
  simp [closedNeighborFinset, mem_closedNeighborOn]

/-- Every vertex belongs to its full closed neighborhood. -/
theorem mem_closedNeighborFinset_self [Fintype V] : v ∈ closedNeighborFinset G v :=
  mem_closedNeighborFinset.mpr (Or.inl rfl)

/-- Every vertex has nonempty full closed neighborhood. -/
theorem closedNeighborFinset_nonempty [Fintype V] : (closedNeighborFinset G v).Nonempty :=
  ⟨v, mem_closedNeighborFinset_self⟩

/-- Closed adjacency in the full graph is symmetric. -/
theorem mem_closedNeighborFinset_comm [Fintype V] :
    w ∈ closedNeighborFinset G v ↔ v ∈ closedNeighborFinset G w :=
  mem_closedNeighborOn_comm (mem_univ v) (mem_univ w)

/-- `closedNeighborFinset G v` equals `insert v (G.neighborFinset v)`. -/
theorem closedNeighborFinset_eq_insert [Fintype V] :
    closedNeighborFinset G v = insert v (G.neighborFinset v) := by
  ext w
  simp [mem_closedNeighborFinset, SimpleGraph.mem_neighborFinset]

/-- `closedDegree G v = G.degree v + 1`. -/
theorem closedDegree_eq_degree_add_one [Fintype V] :
    closedDegree G v = G.degree v + 1 := by
  rw [closedDegree, closedNeighborFinset_eq_insert,
    card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- `0 < closedDegree G v`. -/
theorem closedDegree_pos [Fintype V] : 0 < closedDegree G v := by
  rw [closedDegree_eq_degree_add_one]
  exact Nat.succ_pos _

/-- `closedDegreeOn G S v ≤ #S`. -/
theorem closedDegreeOn_le_card : closedDegreeOn G S v ≤ #S :=
  Finset.card_le_card closedNeighborOn_subset

/-- Sum of `closedDegree G v` over all vertices equals `2 * |E| + |V|`. -/
theorem sum_closedDegree_eq [Fintype V] :
    ∑ v : V, closedDegree G v = 2 * #G.edgeFinset + Fintype.card V := by
  classical
  simp_rw [closedDegree_eq_degree_add_one, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, SimpleGraph.sum_degrees_eq_twice_card_edges]

end ClosedNeighborAPI

section CostAndOptimality

/-- Helper: counting symmetric irreflexive relations over `S × S` is always even. -/
theorem even_sum_card_filter_symm_irrefl {R : V → V → Prop} [DecidableRel R]
    (S : Finset V) (hirrefl : ∀ u ∈ S, ¬ R u u)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, R u v → R v u) :
    Even (∑ u ∈ S, #{v ∈ S | R u v}) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∀ u ∈ s, ¬ R u u := fun u hu ↦ hirrefl u (mem_insert_of_mem hu)
    have h2 : ∀ u ∈ s, ∀ v ∈ s, R u v → R v u :=
      fun u hu v hv ↦ hsymm u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
    obtain ⟨k, hk⟩ := ih h1 h2
    have hsplit : ∑ u ∈ insert a s, #{v ∈ insert a s | R u v} =
        #{v ∈ s | R a v} + ∑ u ∈ s, (#{v ∈ s | R u v} + if R u a then 1 else 0) := by
      rw [Finset.sum_insert ha]
      have ha_self : ¬ R a a := hirrefl a (mem_insert_self a s)
      have ha_filt : #{v ∈ insert a s | R a v} = #{v ∈ s | R a v} := by
        rw [Finset.filter_insert]
        simp [ha_self]
      rw [ha_filt]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.filter_insert]
      split_ifs with hua
      · rw [Finset.card_insert_of_notMem (by simp [ha])]
      · simp
    rw [hsplit, Finset.sum_add_distrib, hk]
    have hsymm_a : ∑ u ∈ s, (if R u a then 1 else 0) = #{v ∈ s | R a v} := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hu, hua⟩ ↦ ⟨hu, hsymm u (mem_insert_of_mem hu) a (mem_insert_self a s) hua⟩,
        fun ⟨hu, hau⟩ ↦ ⟨hu, hsymm a (mem_insert_self a s) u (mem_insert_of_mem hu) hau⟩⟩
    rw [hsymm_a]
    refine ⟨#{v ∈ s | R a v} + k, ?_⟩
    omega

variable [DecidableEq V]

/-- Predicate indicating that ordered pair `(u, v)` violates the correlation clustering constraint
of partition `P` on graph `G`: either `(u, v)` is an edge across distinct clusters, or `(u, v)`
is a distinct non-edge within the same cluster. -/
@[expose] def pairDisagree (G : SimpleGraph V) {S : Finset V} (P : Finpartition S) (u v : V) :
    Prop :=
  u ≠ v ∧ ((G.Adj u v ∧ P.part u ≠ P.part v) ∨ (¬ G.Adj u v ∧ P.part u = P.part v))

/-- Decidability of `pairDisagree`. -/
instance instDecidablePairDisagree (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) (u v : V) : Decidable (pairDisagree G P u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Characterization of `pairDisagree` in terms of adjacency and cluster membership. -/
theorem pairDisagree_iff (G : SimpleGraph V) {S : Finset V} (P : Finpartition S) (u v : V) :
    pairDisagree G P u v ↔
      u ≠ v ∧ ((G.Adj u v ∧ P.part u ≠ P.part v) ∨ (¬ G.Adj u v ∧ P.part u = P.part v)) :=
  Iff.rfl

/-- `pairDisagree` is irreflexive. -/
theorem not_pairDisagree_self (G : SimpleGraph V) {S : Finset V} (P : Finpartition S) (u : V) :
    ¬ pairDisagree G P u u :=
  fun h ↦ h.1 rfl

/-- `pairDisagree` is symmetric. -/
theorem pairDisagree_symm {G : SimpleGraph V} {S : Finset V} {P : Finpartition S} {u v : V}
    (h : pairDisagree G P u v) : pairDisagree G P v u := by
  refine ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inl ⟨h1.1.symm, h1.2.symm⟩)
    (fun h2 ↦ Or.inr ⟨fun hadj ↦ h2.1 hadj.symm, h2.2.symm⟩)⟩

/-- Twice the correlation clustering cost of `P : Finpartition S` on `G`, counted over ordered
pairs `(u, v) ∈ S × S`. -/
def orderedDisagreeCostOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) : ℕ :=
  ∑ u ∈ S, #{v ∈ S | pairDisagree G P u v}

/-- Sum-of-filter-cardinalities formula for `orderedDisagreeCostOn`. -/
theorem orderedDisagreeCostOn_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    orderedDisagreeCostOn G S P = ∑ u ∈ S, #{v ∈ S | pairDisagree G P u v} := by
  simp [orderedDisagreeCostOn]

/-- Correlation clustering cost of a clustering `P : Finpartition S` on `G`: the number of
unordered pairs of vertices in `S` that either share an edge across different clusters or do not
share an edge inside the same cluster. -/
def clusteringCostOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) : ℕ :=
  orderedDisagreeCostOn G S P / 2

/-- Correlation clustering cost on the full vertex set `Finset.univ`. -/
def clusteringCost (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) : ℕ :=
  clusteringCostOn G Finset.univ P

/-- For any vertex `u ∈ C ∈ P.parts`, the vertices `v ∈ S` that disagree with `u` are precisely
the symmetric difference `closedNeighborOn G S u ∆ C`. -/
theorem filter_pairDisagree_eq_symmDiff (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V} (P : Finpartition S) (hC : C ∈ P.parts) {u : V} (hu : u ∈ C) :
    S.filter (fun v ↦ pairDisagree G P u v) = closedNeighborOn G S u ∆ C := by
  have huS : u ∈ S := P.subset hC hu
  have hpart_u : P.part u = C := P.part_eq_of_mem hC hu
  ext v
  simp only [Finset.mem_filter, Finset.mem_symmDiff, mem_closedNeighborOn, pairDisagree, hpart_u]
  by_cases hvS : v ∈ S
  · have hpart_v : P.part v = C ↔ v ∈ C := P.part_eq_iff_mem hC
    by_cases hvu : v = u
    · subst hvu
      simp [hu, hvS]
    · have huv : u ≠ v := Ne.symm hvu
      have hiff : C = P.part v ↔ v ∈ C := by
        rw [eq_comm, hpart_v]
      simp only [huv, ne_eq, not_false_eq_true, true_and, hvS, hvu, false_or, hiff]
      tauto
  · have hvC : v ∉ C := fun hvC ↦ hvS (P.subset hC hvC)
    simp [hvS, hvC]

/-- Exact sum-of-symmetric-differences formula for `orderedDisagreeCostOn`. -/
theorem orderedDisagreeCostOn_eq_sum_symmDiff (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    orderedDisagreeCostOn G S P =
      ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u ∆ C) := by
  unfold orderedDisagreeCostOn
  calc
    ∑ u ∈ S, #{v ∈ S | pairDisagree G P u v}
        = ∑ u ∈ P.parts.biUnion id, #{v ∈ S | pairDisagree G P u v} :=
          Finset.sum_congr P.biUnion_parts.symm fun _ _ ↦ rfl
    _ = ∑ C ∈ P.parts, ∑ u ∈ C, #{v ∈ S | pairDisagree G P u v} :=
          Finset.sum_biUnion P.supIndep.pairwiseDisjoint
    _ = ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u ∆ C) :=
          Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun u hu ↦ by
            rw [filter_pairDisagree_eq_symmDiff G P hC hu]

/-- `orderedDisagreeCostOn G S P` is always even. -/
theorem even_orderedDisagreeCostOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    Even (orderedDisagreeCostOn G S P) :=
  even_sum_card_filter_symm_irrefl S
    (fun u _ ↦ not_pairDisagree_self G P u)
    (fun _ _ _ _ h ↦ pairDisagree_symm h)

/-- `2 * clusteringCostOn G S P = orderedDisagreeCostOn G S P`. -/
theorem two_mul_clusteringCostOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    2 * clusteringCostOn G S P = orderedDisagreeCostOn G S P := by
  obtain ⟨k, hk⟩ := even_orderedDisagreeCostOn G S P
  unfold clusteringCostOn
  omega

/-- Twice the clustering cost equals the sum of `|N(u) ∆ C|` over all clusters and vertices. -/
theorem two_mul_clusteringCostOn_eq_sum_symmDiff (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    2 * clusteringCostOn G S P =
      ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u ∆ C) := by
  rw [two_mul_clusteringCostOn, orderedDisagreeCostOn_eq_sum_symmDiff]

/-- Twice the full-graph clustering cost equals the sum of `|N(u) ∆ C|`. -/
theorem two_mul_clusteringCost_eq_sum_symmDiff (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset V)) :
    2 * clusteringCost G P =
      ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborFinset G u ∆ C) :=
  two_mul_clusteringCostOn_eq_sum_symmDiff G Finset.univ P

/-- Unordered-pair characterization of `clusteringCostOn`: it equals the number of `2`-element
subsets `{u, v} ⊆ S` violating the clustering constraint. -/
theorem clusteringCostOn_eq_card_powersetCard (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    clusteringCostOn G S P =
      #((S.powersetCard 2).filter fun e ↦
        ∀ u ∈ e, ∀ v ∈ e, u ≠ v → pairDisagree G P u v) := by
  set F := (S.powersetCard 2).filter fun e ↦
    ∀ u ∈ e, ∀ v ∈ e, u ≠ v → pairDisagree G P u v
  set D := S.offDiag.filter (fun p ↦ pairDisagree G P p.1 p.2)
  have hD_card : #D = orderedDisagreeCostOn G S P := by
    unfold orderedDisagreeCostOn
    have hbi : D = S.biUnion fun u ↦
        (S.filter (fun v ↦ pairDisagree G P u v)).image (fun v ↦ (u, v)) := by
      ext ⟨u, v⟩
      simp only [D, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv, _⟩, hdis⟩
        exact ⟨u, hu, v, ⟨hv, hdis⟩, rfl, rfl⟩
      · rintro ⟨u', hu', v', ⟨hv', hdis⟩, rfl, rfl⟩
        exact ⟨⟨hu', hv', hdis.1⟩, hdis⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    · intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (Prod.mk.inj h2).1.symm
  have h2 : 2 * #F = #D := by
    have hmap : #D = ∑ e ∈ F, #{p ∈ D | ({p.1, p.2} : Finset V) = e} := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (s := D) (t := F) (g := fun p : V × V ↦ ({p.1, p.2} : Finset V))]
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
      · intro ⟨u, v⟩ hp
        simp only [D, Finset.mem_filter, Finset.mem_offDiag] at hp
        simp only [F, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, Finset.card_pair hp.1.2.2⟩, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hp.1.1; exact hp.1.2.1]
        · intro x hx y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hp.2
          · exact pairDisagree_symm hp.2
          · exact absurd rfl hxy
    rw [hmap]
    have hfiber_two : ∀ e ∈ F, #{p ∈ D | ({p.1, p.2} : Finset V) = e} = 2 := by
      intro e he
      simp only [F, Finset.mem_filter, Finset.mem_powersetCard] at he
      obtain ⟨⟨heS, hcard⟩, hdis⟩ := he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      have huS : u ∈ S := heS (by simp)
      have hvS : v ∈ S := heS (by simp)
      have hdis_uv : pairDisagree G P u v := hdis u (by simp) v (by simp) huv
      have hdis_vu : pairDisagree G P v u := pairDisagree_symm hdis_uv
      have heq : D.filter (fun p ↦ ({p.1, p.2} : Finset V) = {u, v}) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [D, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _, hab⟩, _⟩, hset⟩
          have ha : a ∈ ({u, v} : Finset V) := by rw [← hset]; simp
          have hb : b ∈ ({u, v} : Finset V) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨huS, hvS, huv⟩, hdis_uv⟩, rfl⟩
          · exact ⟨⟨⟨hvS, huS, huv.symm⟩, hdis_vu⟩, Finset.pair_comm _ _⟩
      rw [heq, Finset.card_pair]
      intro hpair
      exact huv (Prod.mk.inj hpair).1
    rw [Finset.sum_congr rfl hfiber_two, Finset.sum_const, smul_eq_mul, mul_comm]
  have h1 := two_mul_clusteringCostOn G S P
  omega

/-- Cost on the empty vertex set is `0`. -/
theorem clusteringCostOn_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (∅ : Finset V)) : clusteringCostOn G ∅ P = 0 := by
  simp [clusteringCostOn, orderedDisagreeCostOn]

/-- Cost on a singleton vertex set is `0`. -/
theorem clusteringCostOn_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (P : Finpartition ({v} : Finset V)) : clusteringCostOn G {v} P = 0 := by
  have h : orderedDisagreeCostOn G {v} P = 0 := by
    simp [orderedDisagreeCostOn, not_pairDisagree_self]
  simp [clusteringCostOn, h]

/-- Optimal correlation clustering cost on an active vertex subset `S`. -/
noncomputable def optCostOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (Finset.univ.image (clusteringCostOn G S)).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Optimal correlation clustering cost on the full graph `G`. -/
noncomputable def optCost (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  optCostOn G Finset.univ

/-- Predicate asserting that `P : Finpartition S` achieves the optimal clustering cost on `S`. -/
def IsOptimalClusteringOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) : Prop :=
  ∀ Q : Finpartition S, clusteringCostOn G S P ≤ clusteringCostOn G S Q

/-- Predicate asserting that `P` is an optimal clustering of the full graph `G`. -/
def IsOptimalClustering (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  IsOptimalClusteringOn G Finset.univ P

/-- Characterization of `IsOptimalClusteringOn` via comparing against every partition of `S`. -/
theorem isOptimalClusteringOn_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {P : Finpartition S} :
    IsOptimalClusteringOn G S P ↔
      ∀ Q : Finpartition S, clusteringCostOn G S P ≤ clusteringCostOn G S Q :=
  Iff.rfl

/-- Characterization of `IsOptimalClustering` via `IsOptimalClusteringOn` on `Finset.univ`. -/
theorem isOptimalClustering_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} :
    IsOptimalClustering G P ↔ IsOptimalClusteringOn G Finset.univ P :=
  Iff.rfl

/-- `clusteringCost` equals `clusteringCostOn` on `Finset.univ`. -/
theorem clusteringCost_eq_on (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) :
    clusteringCost G P = clusteringCostOn G Finset.univ P := by
  simp [clusteringCost]

/-- `optCost` equals `optCostOn` on `Finset.univ`. -/
theorem optCost_eq_on (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    optCost G = optCostOn G Finset.univ := by
  simp [optCost]

/-- Every clustering on `S` has cost at least `optCostOn G S`. -/
theorem optCostOn_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) :
    optCostOn G S ≤ clusteringCostOn G S P :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ P))

/-- Every clustering on `G` has cost at least `optCost G`. -/
theorem optCost_le (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) :
    optCost G ≤ clusteringCost G P :=
  optCostOn_le G P

/-- Existence of an optimal clustering on any finite subset `S`. -/
theorem exists_isOptimalClusteringOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ P : Finpartition S, IsOptimalClusteringOn G S P ∧ clusteringCostOn G S P = optCostOn G S := by
  have hmem := Finset.min'_mem (Finset.univ.image (clusteringCostOn G S))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  rw [Finset.mem_image] at hmem
  obtain ⟨P, _, hP⟩ := hmem
  refine ⟨P, fun Q ↦ ?_, hP⟩
  rw [hP]
  exact optCostOn_le G Q

/-- Existence of an optimal clustering on the full graph `G`. -/
theorem exists_isOptimalClustering (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    ∃ P : Finpartition (Finset.univ : Finset V),
      IsOptimalClustering G P ∧ clusteringCost G P = optCost G :=
  exists_isOptimalClusteringOn G Finset.univ

/-- Any optimal clustering on `S` achieves `optCostOn G S`. -/
theorem IsOptimalClusteringOn.cost_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {P : Finpartition S} (hP : IsOptimalClusteringOn G S P) :
    clusteringCostOn G S P = optCostOn G S := by
  obtain ⟨Q, _, hQ⟩ := exists_isOptimalClusteringOn G S
  exact le_antisymm (hQ ▸ hP Q) (optCostOn_le G P)

/-- Any optimal clustering of the full graph is an optimal clustering on `Finset.univ`. -/
theorem IsOptimalClustering.toOn {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalClustering G P) :
    IsOptimalClusteringOn G Finset.univ P :=
  hP

/-- Any optimal clustering on `G` achieves `optCost G`. -/
theorem IsOptimalClustering.cost_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalClustering G P) :
    clusteringCost G P = optCost G :=
  IsOptimalClusteringOn.cost_eq hP

/-- `optCostOn G ∅ = 0`. -/
theorem optCostOn_empty (G : SimpleGraph V) [DecidableRel G.Adj] : optCostOn G ∅ = 0 :=
  Nat.eq_zero_of_le_zero <|
    (optCostOn_le G ((Finpartition.empty (Finset V)).copy Finset.bot_eq_empty)).trans (by
      rw [clusteringCostOn_empty])

/-- `optCostOn G {v} = 0`. -/
theorem optCostOn_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    optCostOn G {v} = 0 :=
  Nat.eq_zero_of_le_zero <| (optCostOn_le G (Finpartition.indiscrete (singleton_ne_empty v))).trans
    (by rw [clusteringCostOn_singleton])

/-- Restricting a partition `P : Finpartition S` to a subset `T ⊆ S` preserves same-cluster
membership on `T`. -/
theorem part_restrict_eq_iff {S T : Finset V} (P : Finpartition S) (hTS : T ⊆ S)
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) :
    (P.restrict hTS).part u = (P.restrict hTS).part v ↔ P.part u = P.part v := by
  have huS : u ∈ S := hTS hu
  have hvS : v ∈ S := hTS hv
  have hmem_u : P.part u ∩ T ∈ (P.restrict hTS).parts := by
    rw [Finpartition.parts_restrict]
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨P.part u, P.part_mem.mpr huS, rfl⟩⟩
    exact Finset.Nonempty.ne_empty ⟨u, Finset.mem_inter.mpr ⟨P.mem_part huS, hu⟩⟩
  have hpart_u : (P.restrict hTS).part u = P.part u ∩ T :=
    (P.restrict hTS).part_eq_of_mem hmem_u (Finset.mem_inter.mpr ⟨P.mem_part huS, hu⟩)
  have hmem_v : P.part v ∩ T ∈ (P.restrict hTS).parts := by
    rw [Finpartition.parts_restrict]
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨P.part v, P.part_mem.mpr hvS, rfl⟩⟩
    exact Finset.Nonempty.ne_empty ⟨v, Finset.mem_inter.mpr ⟨P.mem_part hvS, hv⟩⟩
  have hpart_v : (P.restrict hTS).part v = P.part v ∩ T :=
    (P.restrict hTS).part_eq_of_mem hmem_v (Finset.mem_inter.mpr ⟨P.mem_part hvS, hv⟩)
  rw [hpart_u, hpart_v]
  constructor
  · intro heq
    have hu_in : u ∈ P.part v ∩ T := heq ▸ Finset.mem_inter.mpr ⟨P.mem_part huS, hu⟩
    exact (P.mem_part_iff_part_eq_part huS hvS).mp (Finset.mem_inter.mp hu_in).1
  · intro heq
    rw [heq]

/-- `pairDisagree` for a restricted partition agrees with `pairDisagree` for the original partition
on vertices inside `T`. -/
theorem pairDisagree_restrict_iff (G : SimpleGraph V) {S T : Finset V} (P : Finpartition S)
    (hTS : T ⊆ S) {u v : V} (hu : u ∈ T) (hv : v ∈ T) :
    pairDisagree G (P.restrict hTS) u v ↔ pairDisagree G P u v := by
  simp only [pairDisagree, ne_eq, part_restrict_eq_iff P hTS hu hv]

/-- Restricting a partition to a subset `T ⊆ S` never increases the correlation clustering cost. -/
theorem clusteringCostOn_restrict_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (P : Finpartition S) (hTS : T ⊆ S) :
    clusteringCostOn G T (P.restrict hTS) ≤ clusteringCostOn G S P := by
  have hord : orderedDisagreeCostOn G T (P.restrict hTS) ≤ orderedDisagreeCostOn G S P := by
    unfold orderedDisagreeCostOn
    calc
      ∑ u ∈ T, #{v ∈ T | pairDisagree G (P.restrict hTS) u v}
          = ∑ u ∈ T, #{v ∈ T | pairDisagree G P u v} := by
            refine Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card ?_
            ext v
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, (pairDisagree_restrict_iff G P hTS hu hv).mp h⟩,
              fun ⟨hv, h⟩ ↦ ⟨hv, (pairDisagree_restrict_iff G P hTS hu hv).mpr h⟩⟩
      _ ≤ ∑ u ∈ T, #{v ∈ S | pairDisagree G P u v} := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.card_le_card fun v hv ↦ ?_
            simp only [Finset.mem_filter] at hv ⊢
            exact ⟨hTS hv.1, hv.2⟩
      _ ≤ ∑ u ∈ S, #{v ∈ S | pairDisagree G P u v} :=
            Finset.sum_le_sum_of_subset hTS
  have h1 := two_mul_clusteringCostOn G T (P.restrict hTS)
  have h2 := two_mul_clusteringCostOn G S P
  omega

/-- Monotonicity of `optCostOn`: removing vertices never increases the optimal clustering cost. -/
theorem optCostOn_mono (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hTS : T ⊆ S) :
    optCostOn G T ≤ optCostOn G S := by
  obtain ⟨P, _, hP⟩ := exists_isOptimalClusteringOn G S
  rw [← hP]
  exact (optCostOn_le G (P.restrict hTS)).trans (clusteringCostOn_restrict_le G P hTS)

/-- Avoiding a cluster `C` equals restricting to `S \ C`. -/
theorem avoid_eq_restrict {S : Finset V} (P : Finpartition S) (C : Finset V) :
    P.avoid C = P.restrict (sdiff_subset : S \ C ⊆ S) := by
  ext A
  simp only [Finpartition.mem_avoid, Finpartition.parts_restrict, Finset.mem_erase,
    Finset.mem_image, Finset.bot_eq_empty]
  constructor
  · rintro ⟨d, hd, hnd, rfl⟩
    refine ⟨?_, d, hd, ?_⟩
    · intro hemp
      exact hnd (sdiff_eq_bot_iff.mp hemp)
    · ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨hx, _, hxc⟩ ↦ ⟨hx, hxc⟩, fun ⟨hx, hxc⟩ ↦ ⟨hx, P.subset hd hx, hxc⟩⟩
  · rintro ⟨hne, d, hd, rfl⟩
    refine ⟨d, hd, ?_, ?_⟩
    · intro hle
      apply hne
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
      intro hxd _ hxc
      exact hxc (hle hxd)
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      exact ⟨fun ⟨hxd, hxc⟩ ↦ ⟨hxd, P.subset hd hxd, hxc⟩, fun ⟨hxd, _, hxc⟩ ↦ ⟨hxd, hxc⟩⟩

/-- Avoiding a cluster `C` preserves same-cluster membership on `S \ C`. -/
theorem part_avoid_eq_iff {S : Finset V} (P : Finpartition S) (C : Finset V)
    {u v : V} (hu : u ∈ S \ C) (hv : v ∈ S \ C) :
    (P.avoid C).part u = (P.avoid C).part v ↔ P.part u = P.part v := by
  rw [avoid_eq_restrict]
  exact part_restrict_eq_iff P sdiff_subset hu hv

/-- Exact difference in ordered disagreements between `P` on `S` and `P.restrict hTS` on `T`:
it counts ordered disagreeing pairs with at least one endpoint in `S \ T`. -/
theorem orderedDisagreeCostOn_sub_restrict (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (P : Finpartition S) (hTS : T ⊆ S) :
    orderedDisagreeCostOn G S P - orderedDisagreeCostOn G T (P.restrict hTS) =
      (∑ u ∈ S \ T, #{v ∈ S | pairDisagree G P u v}) +
        ∑ u ∈ T, #{v ∈ S \ T | pairDisagree G P u v} := by
  have h1 : orderedDisagreeCostOn G S P =
      (∑ u ∈ S \ T, #{v ∈ S | pairDisagree G P u v}) +
        ∑ u ∈ T, (#{v ∈ T | pairDisagree G P u v} + #{v ∈ S \ T | pairDisagree G P u v}) := by
    unfold orderedDisagreeCostOn
    rw [← Finset.sum_sdiff hTS]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdisj : Disjoint (T.filter (pairDisagree G P u)) ((S \ T).filter (pairDisagree G P u)) :=
      Finset.disjoint_filter_filter disjoint_sdiff_self_right
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    by_cases hvT : v ∈ T
    · simp [hvT, hTS hvT]
    · simp [hvT]
  have h2 : orderedDisagreeCostOn G T (P.restrict hTS) =
      ∑ u ∈ T, #{v ∈ T | pairDisagree G P u v} := by
    unfold orderedDisagreeCostOn
    refine Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card ?_
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, (pairDisagree_restrict_iff G P hTS hu hv).mp h⟩,
      fun ⟨hv, h⟩ ↦ ⟨hv, (pairDisagree_restrict_iff G P hTS hu hv).mpr h⟩⟩
  rw [h1, h2, Finset.sum_add_distrib]
  omega

end CostAndOptimality

section GoodnessDefs

variable [DecidableEq V]

/-- **Definition `def:good` (L235)**: A cluster `C` is `ε`-good in active vertex set `S` if
`|N_S(u) ∆ C| ≤ ε |C|` for every `u ∈ C`. -/
def IsGoodClusterOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε : ℝ) (C : Finset V) : Prop :=
  ∀ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ) ≤ ε * (#C : ℝ)

/-- **Definition `def:good` (L235)**: A cluster `C` is `ε`-good in `G` if `|N(u) ∆ C| ≤ ε |C|`
for every `u ∈ C`. -/
def IsGoodCluster (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (ε : ℝ) (C : Finset V) : Prop :=
  IsGoodClusterOn G Finset.univ ε C

/-- **Definition `def:avg-good` (L239)**: A cluster `C` is `ε`-good-on-average in active vertex
set `S` if `∑ u ∈ C, |N_S(u) ∆ C| ≤ ε |C|^2`. -/
def IsAvgGoodClusterOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε : ℝ) (C : Finset V) : Prop :=
  (∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)) ≤ ε * (#C : ℝ) ^ 2

/-- **Definition `def:avg-good` (L239)**: A cluster `C` is `ε`-good-on-average in `G` if
`∑ u ∈ C, |N(u) ∆ C| ≤ ε |C|^2`. -/
def IsAvgGoodCluster (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (ε : ℝ) (C : Finset V) : Prop :=
  IsAvgGoodClusterOn G Finset.univ ε C

/-- Characterization of `IsGoodClusterOn`. -/
theorem isGoodClusterOn_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε : ℝ) (C : Finset V) :
    IsGoodClusterOn G S ε C ↔ ∀ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ) ≤ ε * (#C : ℝ) :=
  Iff.rfl

/-- Characterization of `IsGoodCluster` via `IsGoodClusterOn` on `Finset.univ`. -/
theorem isGoodCluster_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (ε : ℝ) (C : Finset V) :
    IsGoodCluster G ε C ↔ IsGoodClusterOn G Finset.univ ε C :=
  Iff.rfl

/-- Characterization of `IsAvgGoodClusterOn`. -/
theorem isAvgGoodClusterOn_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε : ℝ) (C : Finset V) :
    IsAvgGoodClusterOn G S ε C ↔
      (∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)) ≤ ε * (#C : ℝ) ^ 2 :=
  Iff.rfl

/-- Characterization of `IsAvgGoodCluster` via `IsAvgGoodClusterOn` on `Finset.univ`. -/
theorem isAvgGoodCluster_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (ε : ℝ) (C : Finset V) :
    IsAvgGoodCluster G ε C ↔ IsAvgGoodClusterOn G Finset.univ ε C :=
  Iff.rfl

/-- Every `ε`-good cluster is `ε`-good-on-average. -/
theorem IsGoodClusterOn.isAvgGood {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {ε : ℝ} (h : IsGoodClusterOn G S ε C) :
    IsAvgGoodClusterOn G S ε C := by
  calc
    (∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ))
        ≤ ∑ _u ∈ C, ε * (#C : ℝ) := Finset.sum_le_sum fun u hu ↦ h u hu
    _ = ε * (#C : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Monotonicity of `IsGoodClusterOn` in `ε`. -/
theorem IsGoodClusterOn.mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {ε₁ ε₂ : ℝ} (h : IsGoodClusterOn G S ε₁ C) (hε : ε₁ ≤ ε₂) :
    IsGoodClusterOn G S ε₂ C :=
  fun u hu ↦ (h u hu).trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

/-- Monotonicity of `IsAvgGoodClusterOn` in `ε`. -/
theorem IsAvgGoodClusterOn.mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {ε₁ ε₂ : ℝ} (h : IsAvgGoodClusterOn G S ε₁ C) (hε : ε₁ ≤ ε₂) :
    IsAvgGoodClusterOn G S ε₂ C :=
  h.trans (mul_le_mul_of_nonneg_right hε (sq_nonneg _))

/-- Deleting vertices outside `C` (shrinking `S` while keeping `C ⊆ S'`) never worsens
`N_S(u) ∆ C` for `u ∈ C`. -/
theorem symmDiff_closedNeighborOn_mono_outside (G : SimpleGraph V) [DecidableRel G.Adj]
    {S S' C : Finset V} (hsub : S' ⊆ S) (hCS' : C ⊆ S') {u : V} :
    closedNeighborOn G S' u ∆ C ⊆ closedNeighborOn G S u ∆ C := by
  intro w hw
  rw [Finset.mem_symmDiff] at hw ⊢
  rcases hw with ⟨hwN, hwC⟩ | ⟨hwC, hwN⟩
  · exact Or.inl ⟨closedNeighborOn_mono hsub hwN, hwC⟩
  · refine Or.inr ⟨hwC, fun hwNS ↦ hwN ?_⟩
    rw [mem_closedNeighborOn] at hwNS ⊢
    exact ⟨hCS' hwC, hwNS.2⟩

end GoodnessDefs

section PeelingAndExpectedStep

variable [DecidableEq V]

/-- Extend a partition `Q : Finpartition (S \ C)` by inserting a nonempty cluster `C ⊆ S` to
obtain a `Finpartition S`. -/
def extendCluster {S C : Finset V} (Q : Finpartition (S \ C))
    (hCne : C.Nonempty) (hCS : C ⊆ S) : Finpartition S :=
  Q.extend hCne.ne_empty disjoint_sdiff_self_left (sdiff_union_of_subset hCS)

/-- Parts of `extendCluster Q hCne hCS` are `insert C Q.parts`. -/
theorem parts_extendCluster {S C : Finset V} (Q : Finpartition (S \ C))
    (hCne : C.Nonempty) (hCS : C ⊆ S) :
    (extendCluster Q hCne hCS).parts = insert C Q.parts := by
  simp [extendCluster]

/-- Part lookup for `extendCluster`: vertices in `C` map to `C`, and vertices in `S \ C` keep
their part in `Q`. -/
theorem part_extendCluster_of_mem {S C : Finset V} (Q : Finpartition (S \ C))
    (hCne : C.Nonempty) (hCS : C ⊆ S) {u : V} (hu : u ∈ C) :
    (extendCluster Q hCne hCS).part u = C :=
  (extendCluster Q hCne hCS).part_eq_of_mem
    (by rw [parts_extendCluster]; exact Finset.mem_insert_self C Q.parts) hu

/-- Part lookup for `extendCluster` on `u ∈ S \ C`. -/
theorem part_extendCluster_of_mem_sdiff {S C : Finset V} (Q : Finpartition (S \ C))
    (hCne : C.Nonempty) (hCS : C ⊆ S) {u : V} (hu : u ∈ S \ C) :
    (extendCluster Q hCne hCS).part u = Q.part u :=
  (extendCluster Q hCne hCS).part_eq_of_mem
    (by rw [parts_extendCluster]; exact Finset.mem_insert_of_mem (Q.part_mem.mpr hu))
    (Q.mem_part hu)

/-- Number of constraints violated when peeling cluster `C ⊆ S` off `S` in one step:
internal non-edges inside `C` plus crossing edges between `C` and `S \ C`. -/
def stepAlgCostOn (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V) : ℕ :=
  (∑ u ∈ C, #(C \ closedNeighborOn G S u)) / 2 +
    ∑ u ∈ C, #(closedNeighborOn G S u \ C)

/-- Single-step peeling cost on the full graph `G`. -/
def stepAlgCost (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (C : Finset V) : ℕ :=
  stepAlgCostOn G Finset.univ C

/-- Decrease in optimal correlation clustering cost when removing cluster `C` from `S`. -/
noncomputable def stepOptDecrOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S C : Finset V) : ℕ :=
  optCostOn G S - optCostOn G (S \ C)

/-- Single-step optimal cost decrease on the full graph `G`. -/
noncomputable def stepOptDecr (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (C : Finset V) : ℕ :=
  stepOptDecrOn G Finset.univ C

/-- The sum of internal non-edge counts `∑ u ∈ C, #(C \ closedNeighborOn G S u)` is even. -/
theorem even_sum_internal_nonedges (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V} (hCS : C ⊆ S) :
    Even (∑ u ∈ C, #(C \ closedNeighborOn G S u)) := by
  have heq : ∑ u ∈ C, #(C \ closedNeighborOn G S u) =
      ∑ u ∈ C, #{v ∈ C | v ≠ u ∧ ¬ G.Adj u v} := by
    refine Finset.sum_congr rfl fun u _ ↦ congrArg Finset.card ?_
    ext v
    simp only [Finset.mem_sdiff, mem_closedNeighborOn, Finset.mem_filter]
    constructor
    · rintro ⟨hvC, hnot⟩
      refine ⟨hvC, fun hvu ↦ hnot ⟨hCS hvC, Or.inl hvu⟩, fun hadj ↦ hnot ⟨hCS hvC, Or.inr hadj⟩⟩
    · rintro ⟨hvC, hne, hnadj⟩
      exact ⟨hvC, fun h ↦ h.2.elim hne hnadj⟩
  rw [heq]
  exact even_sum_card_filter_symm_irrefl C
    (fun _ _ h ↦ h.1 rfl)
    (fun _ _ _ _ h ↦ ⟨h.1.symm, fun hadj ↦ h.2 hadj.symm⟩)

/-- Exact formula for `2 * stepAlgCostOn G S C` in terms of internal non-edges and crossing
edges. -/
theorem two_mul_stepAlgCostOn (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V} (hCS : C ⊆ S) :
    2 * stepAlgCostOn G S C =
      (∑ u ∈ C, #(C \ closedNeighborOn G S u)) +
        2 * ∑ u ∈ C, #(closedNeighborOn G S u \ C) := by
  obtain ⟨k, hk⟩ := even_sum_internal_nonedges G hCS
  unfold stepAlgCostOn
  omega

/-- Exact decomposition of `clusteringCostOn` when peeling a cluster `C ⊆ S` off `S`:
`cost(extendCluster Q C) = stepAlgCostOn G S C + cost(Q)`. -/
theorem clusteringCostOn_extendCluster (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V} (Q : Finpartition (S \ C)) (hCne : C.Nonempty) (hCS : C ⊆ S) :
    clusteringCostOn G S (extendCluster Q hCne hCS) =
      stepAlgCostOn G S C + clusteringCostOn G (S \ C) Q := by
  set P := extendCluster Q hCne hCS
  have hC_notMem : C ∉ Q.parts := by
    intro hCQ
    obtain ⟨x, hx⟩ := hCne
    exact (Finset.mem_sdiff.mp (Q.subset hCQ hx)).2 hx
  have h1 : 2 * clusteringCostOn G S P =
      (∑ u ∈ C, #(closedNeighborOn G S u ∆ C)) +
        ∑ D ∈ Q.parts, ∑ u ∈ D, #(closedNeighborOn G S u ∆ D) := by
    rw [two_mul_clusteringCostOn_eq_sum_symmDiff, parts_extendCluster,
      Finset.sum_insert hC_notMem]
  have h2 : ∑ u ∈ C, #(closedNeighborOn G S u ∆ C) =
      (∑ u ∈ C, #(C \ closedNeighborOn G S u)) +
        ∑ u ∈ C, #(closedNeighborOn G S u \ C) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, add_comm]
  have h3 : ∑ D ∈ Q.parts, ∑ u ∈ D, #(closedNeighborOn G S u ∆ D) =
      (∑ u ∈ S \ C, #(closedNeighborOn G S u ∩ C)) +
        2 * clusteringCostOn G (S \ C) Q := by
    rw [two_mul_clusteringCostOn_eq_sum_symmDiff]
    have hsplit : ∀ D ∈ Q.parts, ∀ u ∈ D,
        #(closedNeighborOn G S u ∆ D) =
          #(closedNeighborOn G S u ∩ C) + #(closedNeighborOn G (S \ C) u ∆ D) := by
      intro D hD u _
      have hDsub : D ⊆ S \ C := Q.subset hD
      have hdisj_DC : Disjoint D C :=
        Finset.disjoint_left.mpr fun x hxD hxC ↦ (Finset.mem_sdiff.mp (hDsub hxD)).2 hxC
      have hdisj_parts : Disjoint (closedNeighborOn G S u ∩ C)
          (closedNeighborOn G (S \ C) u ∆ D) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hxC : x ∈ C := (Finset.mem_inter.mp hx1).2
        rw [Finset.mem_symmDiff] at hx2
        rcases hx2 with ⟨hxN, _⟩ | ⟨hxD, _⟩
        · exact (Finset.mem_sdiff.mp (closedNeighborOn_subset hxN)).2 hxC
        · exact Finset.disjoint_left.mp hdisj_DC hxD hxC
      rw [← Finset.card_union_of_disjoint hdisj_parts]
      congr 1
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_inter,
        mem_closedNeighborOn, Finset.mem_sdiff]
      by_cases hxC : x ∈ C
      · have hxD : x ∉ D := fun h ↦ Finset.disjoint_left.mp hdisj_DC h hxC
        simp [hxC, hxD]
      · by_cases hxS : x ∈ S <;> simp [hxC, hxS]
    calc
      ∑ D ∈ Q.parts, ∑ u ∈ D, #(closedNeighborOn G S u ∆ D)
          = ∑ D ∈ Q.parts, ∑ u ∈ D,
              (#(closedNeighborOn G S u ∩ C) + #(closedNeighborOn G (S \ C) u ∆ D)) :=
            Finset.sum_congr rfl fun D hD ↦ Finset.sum_congr rfl fun u hu ↦ hsplit D hD u hu
      _ = (∑ D ∈ Q.parts, ∑ u ∈ D, #(closedNeighborOn G S u ∩ C)) +
            ∑ D ∈ Q.parts, ∑ u ∈ D, #(closedNeighborOn G (S \ C) u ∆ D) := by
            simp_rw [Finset.sum_add_distrib]
      _ = (∑ u ∈ S \ C, #(closedNeighborOn G S u ∩ C)) +
            ∑ D ∈ Q.parts, ∑ u ∈ D, #(closedNeighborOn G (S \ C) u ∆ D) := by
            congr 1
            calc
              ∑ D ∈ Q.parts, ∑ u ∈ D, #(closedNeighborOn G S u ∩ C)
                  = ∑ u ∈ Q.parts.biUnion id, #(closedNeighborOn G S u ∩ C) :=
                    (Finset.sum_biUnion Q.supIndep.pairwiseDisjoint).symm
              _ = ∑ u ∈ S \ C, #(closedNeighborOn G S u ∩ C) :=
                    Finset.sum_congr Q.biUnion_parts fun _ _ ↦ rfl
  have hsymm_cross : ∑ u ∈ S \ C, #(closedNeighborOn G S u ∩ C) =
      ∑ v ∈ C, #(closedNeighborOn G S v \ C) := by
    have hL : ∑ u ∈ S \ C, #(closedNeighborOn G S u ∩ C) =
        ∑ u ∈ S \ C, ∑ v ∈ C, if v ∈ closedNeighborOn G S u then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    have hR : ∑ v ∈ C, #(closedNeighborOn G S v \ C) =
        ∑ v ∈ C, ∑ u ∈ S \ C, if u ∈ closedNeighborOn G S v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_filter, mem_closedNeighborOn]
      tauto
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [mem_closedNeighborOn_comm (Finset.mem_sdiff.mp hu).1 (hCS hv)]
  have hstep := two_mul_stepAlgCostOn G hCS
  omega

/-- Exact subtraction formula for `stepOptDecrOn`. -/
theorem stepOptDecrOn_eq_sub (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V) :
    stepOptDecrOn G S C = optCostOn G S - optCostOn G (S \ C) := by
  simp [stepOptDecrOn]

/-- Cast of `stepOptDecrOn` to `ℝ` equals the exact difference of real optimal costs. -/
theorem stepOptDecrOn_cast (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V) :
    (stepOptDecrOn G S C : ℝ) = (optCostOn G S : ℝ) - (optCostOn G (S \ C) : ℝ) := by
  rw [stepOptDecrOn_eq_sub, Nat.cast_sub (optCostOn_mono G sdiff_subset)]

/-- A randomized cluster-peeling policy on finite subsets of `V`, together with the invariant
that every sampled cluster `C` is nonempty and contained in the current active set `S`. -/
structure PeelingPolicy (V : Type*) where
  /-- Single-step distribution over clusters peeled from a nonempty active set `S`. -/
  step : (S : Finset V) → S.Nonempty → PMF (Finset V)
  /-- Every cluster in the support of `step S hS` is nonempty and a subset of `S`. -/
  valid : ∀ (S : Finset V) (hS : S.Nonempty) (C : Finset V),
    C ∈ (step S hS).support → C.Nonempty ∧ C ⊆ S

/-- Recursive `PMF` over clusterings `Finpartition S` generated by repeatedly applying a
`PeelingPolicy` until the active set `S` is empty. -/
noncomputable def peelingAlgPMF (pol : PeelingPolicy V) (S : Finset V) : PMF (Finpartition S) :=
  if hS : S.Nonempty then
    (pol.step S hS).bind fun C ↦
      if hC : C.Nonempty ∧ C ⊆ S then
        (peelingAlgPMF pol (S \ C)).map (fun Q ↦ extendCluster Q hC.1 hC.2)
      else
        PMF.pure ⊤
  else
    PMF.pure ((Finpartition.empty (Finset V)).copy
      (Finset.not_nonempty_iff_eq_empty.mp hS).symm)
termination_by #S
decreasing_by
  have hlt : #(S \ C) < #S := Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hC.1)
  exact hlt

/-- **Lemma `lem:expected-step` (L248, citing [CMSY15])**: For any randomized cluster-peeling
algorithm whose single-step expected cost satisfies `E[ALG_t] ≤ α E[OPT_t]` at every reachable
nonempty active set `S ⊆ S₀`, the overall expected clustering cost is at most `α * OPT(S₀)`. -/
theorem expected_step_approx [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (pol : PeelingPolicy V) (α : ℝ) (S₀ : Finset V)
    (hstep : ∀ S ⊆ S₀, ∀ (hS : S.Nonempty),
      (∑ C : Finset V, ((pol.step S hS) C).toReal * (stepAlgCostOn G S C : ℝ)) ≤
        α * ∑ C : Finset V, ((pol.step S hS) C).toReal * (stepOptDecrOn G S C : ℝ)) :
    (∑ P : Finpartition S₀, (peelingAlgPMF pol S₀ P).toReal * (clusteringCostOn G S₀ P : ℝ)) ≤
      α * (optCostOn G S₀ : ℝ) := by
  suffices ∀ (n : ℕ) (S : Finset V), #S = n → S ⊆ S₀ →
      (∑ P : Finpartition S, (peelingAlgPMF pol S P).toReal * (clusteringCostOn G S P : ℝ)) ≤
        α * (optCostOn G S : ℝ) from
    this #S₀ S₀ rfl (Subset.refl _)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hSS₀
    by_cases hS : S.Nonempty
    · rw [peelingAlgPMF]
      simp only [hS, ↓reduceDIte]
      rw [Cslib.Probability.PMF.sum_bind_mul]
      have hterm : ∀ C : Finset V,
          ((pol.step S hS) C).toReal *
            (∑ P : Finpartition S,
              ((if hC : C.Nonempty ∧ C ⊆ S then
                  (peelingAlgPMF pol (S \ C)).map (fun Q ↦ extendCluster Q hC.1 hC.2)
                else PMF.pure ⊤) P).toReal * (clusteringCostOn G S P : ℝ)) ≤
          ((pol.step S hS) C).toReal *
            ((stepAlgCostOn G S C : ℝ) + α * (optCostOn G (S \ C) : ℝ)) := by
        intro C
        by_cases hsupp : C ∈ (pol.step S hS).support
        · have hC : C.Nonempty ∧ C ⊆ S := pol.valid S hS C hsupp
          simp only [hC.1, hC.2, and_self, ↓reduceDIte]
          rw [Cslib.Probability.PMF.sum_map_mul]
          have hlt : #(S \ C) < n := hcard ▸ Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hC.1)
          have hrec := ih #(S \ C) hlt (S \ C) rfl (sdiff_subset.trans hSS₀)
          have hsum_eq :
              ∑ Q : Finpartition (S \ C),
                (peelingAlgPMF pol (S \ C) Q).toReal *
                  (clusteringCostOn G S (extendCluster Q hC.1 hC.2) : ℝ) =
              (stepAlgCostOn G S C : ℝ) +
                ∑ Q : Finpartition (S \ C),
                  (peelingAlgPMF pol (S \ C) Q).toReal * (clusteringCostOn G (S \ C) Q : ℝ) := by
            simp_rw [clusteringCostOn_extendCluster G _ hC.1 hC.2, Nat.cast_add, mul_add,
              Finset.sum_add_distrib, ← Finset.sum_mul]
            have htot : ∑ Q : Finpartition (S \ C), (peelingAlgPMF pol (S \ C) Q).toReal = 1 := by
              have htsum := (peelingAlgPMF pol (S \ C)).tsum_coe
              rw [tsum_fintype] at htsum
              have hfin : ∀ Q : Finpartition (S \ C),
                  peelingAlgPMF pol (S \ C) Q ≠ ⊤ := fun Q ↦ PMF.apply_ne_top _ Q
              rw [← ENNReal.toReal_sum (fun Q _ ↦ hfin Q), htsum, ENNReal.toReal_one]
            rw [htot, one_mul]
          rw [hsum_eq]
          exact mul_le_mul_of_nonneg_left (add_le_add_right hrec _) ENNReal.toReal_nonneg
        · have hzero : (pol.step S hS) C = 0 := by
            simpa [PMF.mem_support_iff] using hsupp
          simp [hzero]
      have htot_step : ∑ C : Finset V, ((pol.step S hS) C).toReal = 1 := by
        have htsum := (pol.step S hS).tsum_coe
        rw [tsum_fintype] at htsum
        rw [← ENNReal.toReal_sum (fun C _ ↦ PMF.apply_ne_top _ C), htsum, ENNReal.toReal_one]
      calc
        ∑ C : Finset V, ((pol.step S hS) C).toReal * _
            ≤ ∑ C : Finset V, ((pol.step S hS) C).toReal *
                ((stepAlgCostOn G S C : ℝ) + α * (optCostOn G (S \ C) : ℝ)) :=
              Finset.sum_le_sum fun C _ ↦ hterm C
        _ = (∑ C : Finset V, ((pol.step S hS) C).toReal * (stepAlgCostOn G S C : ℝ)) +
              α * ∑ C : Finset V, ((pol.step S hS) C).toReal * (optCostOn G (S \ C) : ℝ) := by
              simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
        _ ≤ α * (∑ C : Finset V, ((pol.step S hS) C).toReal * (stepOptDecrOn G S C : ℝ)) +
              α * ∑ C : Finset V, ((pol.step S hS) C).toReal * (optCostOn G (S \ C) : ℝ) :=
              add_le_add_left (hstep S hSS₀ hS) _
        _ = α * ∑ C : Finset V, ((pol.step S hS) C).toReal * (optCostOn G S : ℝ) := by
              rw [← mul_add, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun C _ ↦ ?_
              rw [stepOptDecrOn_cast]
              ring
        _ = α * (optCostOn G S : ℝ) := by
              rw [← Finset.sum_mul, htot_step, one_mul]
    · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hSempty
      rw [peelingAlgPMF]
      simp only [hS, ↓reduceDIte, optCostOn_empty]
      simp [clusteringCostOn_empty]

end PeelingAndExpectedStep

end GraphAndClustering

end Papers.arxiv_2603_12052

end
