module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason LaRuez, Brendan Rooney, "Preferential
   Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs", arXiv:2608.09788,
   https://arxiv.org/abs/2608.09788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.Hypergraph.Wiener
public import Papers.arxiv_2608_09788.Simpliciality

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Preferential Attachment Models, Backward Extraction, and Null Models

Formalization of the generative hypergraph evolution model, backward-stepping parameter extraction,
boundary and acyclic regimes, linear and nonlinear preferential attachment kernels,
without-replacement step distributions, and degree- and layer-preserving null model transformations
from LaRuez and Rooney (`arXiv:2608.09788`) under standard Lean axioms.

## Main declarations

- `TimestampedHypergraph`, `prefixMulti`, `toHypergraph`, `newNodeCount`, `edgeSize`
- `backwardExtract`, `fittedRatio`, `fittedRatio_comp_perm`, `ofStepChoices`,
  `backwardExtract_ofStepChoices`
- `empiricalDegreeDist`, `unique_edge_of_forall_newNodeCount_eq`,
  `isAcyclic_toHypergraph_of_edgeSize_le`
- `nlpaWeight`, `nlpaTotalWeight`, `nlpaProb`, `nlpaProb_ratio_strictMono`,
  `tendsto_nlpaProb_zero_of_lt_max`, `tendsto_nlpaProb_one_of_strict_max`,
  `subsetAttachmentWeight`, `totalSubsetWeight`, `nlpaSubsetPMF`, `nlpaStepPMF`
- `swapNodeBetweenEdges`, `swapNodeBetweenEdges_card`, `swapNodeBetweenEdges_degree`,
  `layerPermute`, `layerPermute_const_simplicialFraction`,
  `layerPermute_const_landrySimplicialFraction`
- Concrete witnesses: `sampleEvolution`, `acyclicEvolution`, `boundaryEvolution`,
  `swapWitness_spec`, `layerPermuteWitness_spec`

## Source correspondence

- `\label{s:model.desc}` (`Simpliciality_Hypergraphs.tex`):
  `TimestampedHypergraph`, `ofStepChoices`, `nlpaProb_one`, acyclic case (`X_t = Y_t - 1`), and
  Avin et al. bound (`X_t ≤ 1`).
- `\label{rem:boundary}`: `empiricalDegreeDist_one_of_forall_newNodeCount_eq`,
  `fittedRatio_eq_one_of_forall_newNodeCount_eq`.
- `\label{s:nlpa}`: `nlpaWeight`, `nlpaProb`, `nlpaProb_ratio_strictMono`,
  `tendsto_nlpaProb_zero_of_lt_max`, `tendsto_nlpaProb_one_of_strict_max`, `nlpaStepPMF`.
- `\label{s:data.fitting}`: `backwardExtract`, `backwardExtract_eq`, `fittedRatio`,
  `fittedRatio_eq_card_verts_div_totalDegree`, `fittedRatio_comp_perm`.
- `\label{s:data.nullmodels}`: `swapNodeBetweenEdges`, `swapNodeBetweenEdges_card`,
  `swapNodeBetweenEdges_degree`, `layerPermute`, `layerPermute_ncard`,
  `layerPermute_const_simplicialFraction`, `layerPermute_const_landrySimplicialFraction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09788

open Filter Finset
open scoped Topology Hypergraph

/-! ### Timestamped Hypergraph Evolution and Multi-Hypergraph Carrier -/

section TimestampedEvolution

/-- A finite timestamped sequence of `T` nonempty hyperedges over vertex type `V`. -/
@[ext] structure TimestampedHypergraph (V : Type*) (T : ℕ) where
  /-- Hyperedge added at timestamp `t : Fin T`. -/
  edge : Fin T → Finset V
  /-- Every hyperedge added in the evolution is nonempty. -/
  nonempty_edge : ∀ t, (edge t).Nonempty

namespace TimestampedHypergraph

variable {V : Type*} {T : ℕ}

/-- The prefix multi-hypergraph `H_t` formed by the hyperedges with timestamps `i < t`. -/
noncomputable def prefixMulti (H : TimestampedHypergraph V T) (t : ℕ) :
    MultiHypergraph V (Fin T) where
  verts := let _ := Classical.decEq V
    (Finset.univ.filter (fun i : Fin T ↦ i.val < t)).biUnion H.edge
  edges := Finset.univ.filter (fun i : Fin T ↦ i.val < t)
  inc i := if i.val < t then H.edge i else ∅
  inc_subset_verts i hi := by
    let _ := Classical.decEq V
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hi).2)]
    exact Finset.subset_biUnion_of_mem H.edge hi
  inc_eq_empty_of_notMem i hi := by
    simp [show ¬ i.val < t from fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]

/-- Definitional unfolding of `TimestampedHypergraph.prefixMulti`. -/
lemma prefixMulti_def (H : TimestampedHypergraph V T) (t : ℕ) :
    (H.prefixMulti t).verts = (let _ := Classical.decEq V
      (Finset.univ.filter (fun i : Fin T ↦ i.val < t)).biUnion H.edge) ∧
      (H.prefixMulti t).edges = Finset.univ.filter (fun i : Fin T ↦ i.val < t) ∧
      ∀ i : Fin T, (H.prefixMulti t).inc i = if i.val < t then H.edge i else ∅ :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The active edge-index set of `H.prefixMulti t`. -/
@[simp, grind =] theorem prefixMulti_edges (H : TimestampedHypergraph V T) (t : ℕ) :
    (H.prefixMulti t).edges = Finset.univ.filter (fun i : Fin T ↦ i.val < t) := rfl

/-- The incidence map of `H.prefixMulti t`. -/
@[simp, grind =] theorem prefixMulti_inc (H : TimestampedHypergraph V T) (t : ℕ) (i : Fin T) :
    (H.prefixMulti t).inc i = if i.val < t then H.edge i else ∅ := rfl

/-- Membership characterization for `(H.prefixMulti t).verts`. -/
@[simp, grind =] theorem mem_prefixMulti_verts_iff {H : TimestampedHypergraph V T} {t : ℕ}
    {v : V} : v ∈ (H.prefixMulti t).verts ↔ ∃ i : Fin T, i.val < t ∧ v ∈ H.edge i := by
  classical
  change v ∈ @Finset.biUnion (Fin T) V (Classical.decEq V)
    (Finset.univ.filter (fun i : Fin T ↦ i.val < t)) H.edge ↔ _
  rw [Finset.mem_biUnion]; simp

/-- Under `[DecidableEq V]`, `(H.prefixMulti t).verts` equals the decidable `biUnion`. -/
theorem prefixMulti_verts_eq [DecidableEq V] (H : TimestampedHypergraph V T) (t : ℕ) :
    (H.prefixMulti t).verts =
      (Finset.univ.filter (fun i : Fin T ↦ i.val < t)).biUnion H.edge := by ext v; simp

/-- At `t = 0`, `H.prefixMulti 0` is the empty multi-hypergraph. -/
@[simp] theorem prefixMulti_zero (H : TimestampedHypergraph V T) :
    H.prefixMulti 0 = MultiHypergraph.empty := by ext x <;> simp

/-- Characterization of incident edge indices in `H.prefixMulti t`. -/
theorem mem_prefixMulti_incEdges_iff {H : TimestampedHypergraph V T} {t : ℕ} {v : V}
    {i : Fin T} : i ∈ (H.prefixMulti t).incEdges v ↔ i.val < t ∧ v ∈ H.edge i := by
  rw [MultiHypergraph.mem_incEdges_iff, prefixMulti_edges, prefixMulti_inc, Finset.mem_filter]
  exact ⟨fun ⟨⟨_, hi⟩, hv⟩ ↦ ⟨hi, by rwa [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)] at hv⟩,
    fun ⟨hi, hv⟩ ↦ ⟨⟨Finset.mem_univ _, hi⟩,
      by rwa [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)]⟩⟩

/-- Every vertex in `(H.prefixMulti t).verts` has positive degree in `H.prefixMulti t`. -/
theorem prefixMulti_degree_pos_of_mem {H : TimestampedHypergraph V T} {t : ℕ} {v : V}
    (hv : v ∈ (H.prefixMulti t).verts) : 0 < (H.prefixMulti t).degree v :=
  let ⟨i, hi, hvi⟩ := mem_prefixMulti_verts_iff.mp hv
  Finset.card_pos.mpr ⟨i, mem_prefixMulti_incEdges_iff.mpr ⟨hi, hvi⟩⟩

/-- Set-based simple hypergraph associated to `H` on vertex ground `Set.univ`. -/
def toHypergraph (H : TimestampedHypergraph V T) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := (fun i : Fin T ↦ (H.edge i : Set V)) '' Set.univ
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `TimestampedHypergraph.toHypergraph`. -/
lemma toHypergraph_def (H : TimestampedHypergraph V T) :
    H.toHypergraph = { vertexSet := Set.univ
                       edgeSet := (fun i : Fin T ↦ (H.edge i : Set V)) '' Set.univ
                       subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The vertex set of `H.toHypergraph` is `Set.univ`. -/
@[simp] theorem toHypergraph_vertexSet (H : TimestampedHypergraph V T) :
    V(H.toHypergraph) = Set.univ := rfl

/-- Membership characterization for `E(H.toHypergraph)`. -/
@[simp, grind =] theorem mem_toHypergraph_edgeSet_iff {H : TimestampedHypergraph V T}
    {e : Set V} : e ∈ E(H.toHypergraph) ↔ ∃ i : Fin T, (H.edge i : Set V) = e := by
  simp [toHypergraph_def]

/-- Bridge identifying `H.toHypergraph` with `hypergraphOfFinsets V (Finset.univ.image H.edge)`. -/
theorem toHypergraph_eq_hypergraphOfFinsets [DecidableEq V] (H : TimestampedHypergraph V T) :
    H.toHypergraph = hypergraphOfFinsets V (Finset.univ.image H.edge) := by
  ext x; · simp
  · simp only [mem_toHypergraph_edgeSet_iff, mem_edgeSet_hypergraphOfFinsets_iff,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨H.edge i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, hs⟩, hx⟩ ↦ ⟨i, hs ▸ hx⟩⟩

/-- Every timestamped hypergraph yields a simple hypergraph with nonempty edges. -/
theorem hasNonemptyEdges_toHypergraph (H : TimestampedHypergraph V T) :
    H.toHypergraph.HasNonemptyEdges := fun _ he ↦ by
  obtain ⟨i, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp he
  exact Finset.coe_nonempty.mpr (H.nonempty_edge i)

/-- When `H.edge` has no duplicate hyperedges, vertex degrees in `H.toHypergraph` equal degrees
in `H.prefixMulti T`. -/
theorem toHypergraph_degree_eq (H : TimestampedHypergraph V T) (hinj : Function.Injective H.edge)
    (v : V) : H.toHypergraph.degree v = (H.prefixMulti T).degree v := by
  classical
  rw [Hypergraph.degree_def, show H.toHypergraph.incEdges v =
      (fun i : Fin T ↦ (H.edge i : Set V)) ''
        (((H.prefixMulti T).incEdges v : Finset (Fin T)) : Set (Fin T)) by
    ext e; simp only [Hypergraph.mem_incEdges_iff, mem_toHypergraph_edgeSet_iff, Set.mem_image,
      Finset.mem_coe, mem_prefixMulti_incEdges_iff]
    exact ⟨by rintro ⟨⟨i, rfl⟩, hv⟩; exact ⟨i, ⟨i.isLt, hv⟩, rfl⟩,
      by rintro ⟨i, ⟨_, hv⟩, rfl⟩; exact ⟨⟨i, rfl⟩, hv⟩⟩,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ hinj (Finset.coe_injective h)),
    Set.ncard_coe_finset, MultiHypergraph.degree_def]

/-- Vertices already present strictly before timestamp `t : Fin T`. -/
def activeVertsBefore [DecidableEq V] (H : TimestampedHypergraph V T) (t : Fin T) : Finset V :=
  (Finset.univ.filter (fun i : Fin T ↦ i.val < t.val)).biUnion H.edge

/-- Definitional unfolding of `TimestampedHypergraph.activeVertsBefore`. -/
lemma activeVertsBefore_def [DecidableEq V] (H : TimestampedHypergraph V T) (t : Fin T) :
    H.activeVertsBefore t =
      (Finset.univ.filter (fun i : Fin T ↦ i.val < t.val)).biUnion H.edge := rfl

/-- Membership characterization for `H.activeVertsBefore t`. -/
@[simp, grind =] theorem mem_activeVertsBefore_iff [DecidableEq V]
    {H : TimestampedHypergraph V T} {t : Fin T} {v : V} :
    v ∈ H.activeVertsBefore t ↔ ∃ i : Fin T, i.val < t.val ∧ v ∈ H.edge i := by
  simp [activeVertsBefore_def]

/-- `H.activeVertsBefore t` coincides with `(H.prefixMulti t.val).verts`. -/
theorem activeVertsBefore_eq_prefixMulti_verts [DecidableEq V] (H : TimestampedHypergraph V T)
    (t : Fin T) : H.activeVertsBefore t = (H.prefixMulti t.val).verts := by ext v; simp

/-- Forward new-node count `X_t = |e_t \ V_{<t}|` at timestamp `t`. -/
def newNodeCount [DecidableEq V] (H : TimestampedHypergraph V T) (t : Fin T) : ℕ :=
  #(H.edge t \ H.activeVertsBefore t)

/-- Definitional unfolding of `TimestampedHypergraph.newNodeCount`. -/
lemma newNodeCount_def [DecidableEq V] (H : TimestampedHypergraph V T) (t : Fin T) :
    H.newNodeCount t = #(H.edge t \ H.activeVertsBefore t) := rfl

/-- Hyperedge size `Y_t = |e_t|` at timestamp `t`. -/
def edgeSize (H : TimestampedHypergraph V T) (t : Fin T) : ℕ := #(H.edge t)

/-- Definitional unfolding of `TimestampedHypergraph.edgeSize`. -/
lemma edgeSize_def (H : TimestampedHypergraph V T) (t : Fin T) : H.edgeSize t = #(H.edge t) := rfl

/-- Every hyperedge in `H` has size at least `1`. -/
theorem one_le_edgeSize (H : TimestampedHypergraph V T) (t : Fin T) : 1 ≤ H.edgeSize t :=
  (H.nonempty_edge t).card_pos

/-- At every timestamp `t`, `X_t ≤ Y_t`. -/
theorem newNodeCount_le_edgeSize [DecidableEq V] (H : TimestampedHypergraph V T) (t : Fin T) :
    H.newNodeCount t ≤ H.edgeSize t := Finset.card_le_card Finset.sdiff_subset

/-- At timestamp `0`, all vertices in the initial hyperedge are new: `X_0 = Y_0`. -/
theorem newNodeCount_zero_eq_edgeSize [DecidableEq V] (H : TimestampedHypergraph V T)
    (hT : 0 < T) : H.newNodeCount ⟨0, hT⟩ = H.edgeSize ⟨0, hT⟩ := by
  rw [newNodeCount_def, edgeSize_def, show H.activeVertsBefore ⟨0, hT⟩ = ∅ by ext v; simp,
    Finset.sdiff_empty]

/-- Partition of `(H.prefixMulti (t + 1)).verts` at step `t < T`. -/
theorem card_verts_prefixMulti_succ_of_lt [DecidableEq V] (H : TimestampedHypergraph V T)
    {t : ℕ} (ht : t < T) :
    #(H.prefixMulti (t + 1)).verts = #(H.prefixMulti t).verts + H.newNodeCount ⟨t, ht⟩ := by
  rw [show (H.prefixMulti (t + 1)).verts =
      (H.prefixMulti t).verts ∪ (H.edge ⟨t, ht⟩ \ (H.prefixMulti t).verts) by
    ext v; simp only [mem_prefixMulti_verts_iff, Finset.mem_union, Finset.mem_sdiff]
    refine ⟨?_, by rintro (⟨i, hi, hvi⟩ | ⟨hvt, _⟩) <;>
      first | exact ⟨i, Nat.lt_succ_of_lt hi, hvi⟩ | exact ⟨⟨t, ht⟩, Nat.lt_succ_self t, hvt⟩⟩
    rintro ⟨i, hi, hvi⟩; by_cases hit : i.val < t
    · exact Or.inl ⟨i, hit, hvi⟩
    · have hieq : i = ⟨t, ht⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt hi hit)
      by_cases hmem : ∃ j : Fin T, j.val < t ∧ v ∈ H.edge j
      · exact Or.inl hmem
      · exact Or.inr ⟨hieq ▸ hvi, hmem⟩,
    Finset.card_union_of_disjoint disjoint_sdiff_self_right, newNodeCount_def,
    activeVertsBefore_eq_prefixMulti_verts]

/-- Prefix cumulative node count `|V_t| = ∑_{i < t} X_i`. -/
theorem card_verts_prefixMulti_eq_sum_newNodeCount_filter [DecidableEq V]
    (H : TimestampedHypergraph V T) (t : ℕ) : #(H.prefixMulti t).verts =
      ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.val < t), H.newNodeCount i := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t < T
    · rw [card_verts_prefixMulti_succ_of_lt H ht, ih,
        show Finset.univ.filter (fun i : Fin T ↦ i.val < t + 1) =
          insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin T ↦ i.val < t)) by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm]
    · have hle : T ≤ t := Nat.le_of_not_lt ht
      have heqf : ∀ i : Fin T, (i.val < t + 1) ↔ (i.val < t) := fun i ↦
        ⟨fun _ ↦ lt_of_lt_of_le i.isLt hle, fun h ↦ Nat.lt_succ_of_lt h⟩
      rw [show (H.prefixMulti (t + 1)).verts = (H.prefixMulti t).verts by
          ext v; simp only [mem_prefixMulti_verts_iff, heqf],
        show Finset.univ.filter (fun i : Fin T ↦ i.val < t + 1) =
          Finset.univ.filter (fun i : Fin T ↦ i.val < t) by ext i; simp [heqf], ih]

/-- Total node count at time `T`: `|V_T| = ∑ t, X_t`. -/
theorem card_verts_prefixMulti_eq_sum_newNodeCount [DecidableEq V]
    (H : TimestampedHypergraph V T) :
    #(H.prefixMulti T).verts = ∑ t : Fin T, H.newNodeCount t := by
  rw [card_verts_prefixMulti_eq_sum_newNodeCount_filter]; congr 1; ext t; simp

/-- Prefix total hyperdegree identity `D_t = ∑_{v ∈ V_t} d_t(v) = ∑_{i < t} Y_i`. -/
theorem totalDegree_prefixMulti_eq_sum_edgeSize_filter (H : TimestampedHypergraph V T) (t : ℕ) :
    ∑ v ∈ (H.prefixMulti t).verts, (H.prefixMulti t).degree v =
      ∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ i.val < t), H.edgeSize i := by
  rw [MultiHypergraph.sum_degree_eq_sum_card_inc, prefixMulti_edges]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [prefixMulti_inc, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hi).2),
    edgeSize_def]

/-- Total hyperdegree identity at time `T`: `D_T = ∑_{v ∈ V_T} d_T(v) = ∑ t, Y_t`. -/
theorem totalDegree_prefixMulti_eq_sum_edgeSize (H : TimestampedHypergraph V T) :
    ∑ v ∈ (H.prefixMulti T).verts, (H.prefixMulti T).degree v = ∑ t : Fin T, H.edgeSize t := by
  rw [totalDegree_prefixMulti_eq_sum_edgeSize_filter]; congr 1; ext t; simp

end TimestampedHypergraph

end TimestampedEvolution

/-! ### Backward-Stepping Parameter Extraction Procedure -/

section BackwardExtraction

variable {V : Type*} {T : ℕ}

/-- Backward-stepping extraction at `t`: `(X_t, Y_t)` where `X_t` counts `v ∈ H.edge t` of
degree `1` in `H_{t+1}`, and `Y_t = #(H.edge t)`. -/
noncomputable def TimestampedHypergraph.backwardExtract (H : TimestampedHypergraph V T)
    (t : Fin T) : ℕ × ℕ :=
  (#((H.edge t).filter (fun v ↦ (H.prefixMulti (t.val + 1)).degree v = 1)), #(H.edge t))

/-- Definitional unfolding of `TimestampedHypergraph.backwardExtract`. -/
lemma TimestampedHypergraph.backwardExtract_def (H : TimestampedHypergraph V T) (t : Fin T) :
    H.backwardExtract t = (#((H.edge t).filter
      (fun v ↦ (H.prefixMulti (t.val + 1)).degree v = 1)), #(H.edge t)) := rfl

/-- A vertex `v ∈ H.edge t` has degree `1` in `H_{t+1}` iff it did not appear before `t`. -/
theorem TimestampedHypergraph.mem_edge_and_degree_eq_one_iff_notMem_before [DecidableEq V]
    (H : TimestampedHypergraph V T) (t : Fin T) (v : V) :
    v ∈ H.edge t ∧ (H.prefixMulti (t.val + 1)).degree v = 1 ↔
      v ∈ H.edge t ∧ v ∉ H.activeVertsBefore t := by
  constructor
  · rintro ⟨hvt, hdeg⟩; refine ⟨hvt, fun hmem ↦ ?_⟩
    obtain ⟨i, hit, hvi⟩ := TimestampedHypergraph.mem_activeVertsBefore_iff.mp hmem
    rw [MultiHypergraph.degree_def, Finset.card_eq_one] at hdeg; obtain ⟨s, hs⟩ := hdeg
    have hti : i = t := (Finset.mem_singleton.mp (hs ▸
      TimestampedHypergraph.mem_prefixMulti_incEdges_iff.mpr ⟨Nat.lt_succ_of_lt hit, hvi⟩)).trans
      (Finset.mem_singleton.mp (hs ▸ TimestampedHypergraph.mem_prefixMulti_incEdges_iff.mpr
        ⟨Nat.lt_succ_self _, hvt⟩)).symm
    omega
  · rintro ⟨hvt, hnot⟩
    refine ⟨hvt, by rw [MultiHypergraph.degree_def, show (H.prefixMulti (t.val + 1)).incEdges v =
        {t} from Finset.ext fun i ↦ by
      rw [TimestampedHypergraph.mem_prefixMulti_incEdges_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hi, hvi⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)).elim
        (fun hlt ↦ absurd (TimestampedHypergraph.mem_activeVertsBefore_iff.mpr ⟨i, hlt, hvi⟩) hnot)
        Fin.ext, fun h ↦ by subst h; exact ⟨Nat.lt_succ_self _, hvt⟩⟩, Finset.card_singleton]⟩

/-- `backwardExtract t` recovers the forward counts `(H.newNodeCount t, H.edgeSize t)`. -/
theorem TimestampedHypergraph.backwardExtract_eq [DecidableEq V]
    (H : TimestampedHypergraph V T) (t : Fin T) :
    (H.backwardExtract t).1 = H.newNodeCount t ∧ (H.backwardExtract t).2 = H.edgeSize t :=
  ⟨congrArg Finset.card (Finset.ext fun v ↦ by
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact H.mem_edge_and_degree_eq_one_iff_notMem_before t v), rfl⟩

/-- First component of `backwardExtract t` equals `newNodeCount t`. -/
@[simp] theorem TimestampedHypergraph.backwardExtract_fst [DecidableEq V]
    (H : TimestampedHypergraph V T) (t : Fin T) :
    (H.backwardExtract t).1 = H.newNodeCount t := (H.backwardExtract_eq t).1

/-- Second component of `backwardExtract t` equals `edgeSize t`. -/
@[simp] theorem TimestampedHypergraph.backwardExtract_snd (H : TimestampedHypergraph V T)
    (t : Fin T) : (H.backwardExtract t).2 = H.edgeSize t := rfl

/-- Summing extracted new-node counts gives the total vertex count `|V_T|`. -/
theorem TimestampedHypergraph.sum_backwardExtract_fst (H : TimestampedHypergraph V T) :
    ∑ t : Fin T, (H.backwardExtract t).1 = #(H.prefixMulti T).verts := by
  classical simp [card_verts_prefixMulti_eq_sum_newNodeCount]

/-- Summing extracted hyperedge sizes gives the total hyperdegree `D_T`. -/
theorem TimestampedHypergraph.sum_backwardExtract_snd (H : TimestampedHypergraph V T) :
    ∑ t : Fin T, (H.backwardExtract t).2 =
      ∑ v ∈ (H.prefixMulti T).verts, (H.prefixMulti T).degree v := by
  simp [totalDegree_prefixMulti_eq_sum_edgeSize]

/-- Fitted ratio `p̂ = (∑ X_t) / (∑ Y_t)` from backward-stepping extraction. -/
noncomputable def TimestampedHypergraph.fittedRatio (H : TimestampedHypergraph V T) : ℝ :=
  ((∑ t : Fin T, (H.backwardExtract t).1 : ℕ) : ℝ) /
    ((∑ t : Fin T, (H.backwardExtract t).2 : ℕ) : ℝ)

/-- Definitional unfolding of `TimestampedHypergraph.fittedRatio`. -/
lemma TimestampedHypergraph.fittedRatio_def (H : TimestampedHypergraph V T) :
    H.fittedRatio = ((∑ t : Fin T, (H.backwardExtract t).1 : ℕ) : ℝ) /
      ((∑ t : Fin T, (H.backwardExtract t).2 : ℕ) : ℝ) := rfl

/-- `fittedRatio` depends only on global vertex count and total hyperdegree: `p̂ = |V_T| / D_T`. -/
theorem TimestampedHypergraph.fittedRatio_eq_card_verts_div_totalDegree
    (H : TimestampedHypergraph V T) : H.fittedRatio = (#(H.prefixMulti T).verts : ℝ) /
      ((∑ v ∈ (H.prefixMulti T).verts, (H.prefixMulti T).degree v : ℕ) : ℝ) := by
  rw [fittedRatio_def, sum_backwardExtract_fst, sum_backwardExtract_snd]

/-- Permuting the timestamps of `H` leaves `fittedRatio` invariant. -/
theorem TimestampedHypergraph.fittedRatio_comp_perm (H : TimestampedHypergraph V T)
    (π : Equiv.Perm (Fin T)) :
    ({ edge := H.edge ∘ π, nonempty_edge := fun t ↦ H.nonempty_edge (π t) } :
        TimestampedHypergraph V T).fittedRatio = H.fittedRatio := by
  let H' : TimestampedHypergraph V T :=
    { edge := H.edge ∘ π, nonempty_edge := fun t ↦ H.nonempty_edge (π t) }
  have hv : (H'.prefixMulti T).verts = (H.prefixMulti T).verts := by
    ext v; simp only [mem_prefixMulti_verts_iff]
    exact ⟨fun ⟨i, _, h⟩ ↦ ⟨π i, (π i).isLt, h⟩,
      fun ⟨i, _, h⟩ ↦ ⟨π.symm i, (π.symm i).isLt, by simpa [H'] using h⟩⟩
  have hd : ∑ t : Fin T, (H'.backwardExtract t).2 = ∑ t : Fin T, (H.backwardExtract t).2 := by
    simp only [backwardExtract_snd, edgeSize_def]; exact Fintype.sum_equiv π _ _ fun _ ↦ rfl
  rw [fittedRatio_def, sum_backwardExtract_fst, hv, ← sum_backwardExtract_fst H, hd,
    ← fittedRatio_def]

/-- Whenever `0 < T`, the fitted ratio `H.fittedRatio` is strictly positive. -/
theorem TimestampedHypergraph.fittedRatio_pos (H : TimestampedHypergraph V T)
    (hT : 0 < T) : 0 < H.fittedRatio := by
  rw [fittedRatio_eq_card_verts_div_totalDegree, totalDegree_prefixMulti_eq_sum_edgeSize]
  have hV_pos : 0 < #(H.prefixMulti T).verts := let ⟨v, hv⟩ := H.nonempty_edge ⟨0, hT⟩
    Finset.card_pos.mpr ⟨v, mem_prefixMulti_verts_iff.mpr ⟨⟨0, hT⟩, hT, hv⟩⟩
  have hD_pos : 0 < ∑ t : Fin T, H.edgeSize t := lt_of_lt_of_le (H.one_le_edgeSize ⟨0, hT⟩)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hT⟩ : Fin T)))
  positivity

/-- The fitted ratio `H.fittedRatio` is always at most `1`. -/
theorem TimestampedHypergraph.fittedRatio_le_one (H : TimestampedHypergraph V T) :
    H.fittedRatio ≤ 1 := by
  classical
  rw [fittedRatio_def]
  refine div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.sum_le_sum fun t _ ↦ ?_)) (Nat.cast_nonneg _)
  rw [backwardExtract_fst, backwardExtract_snd]; exact H.newNodeCount_le_edgeSize t

/-- For `0 < T`, `H.fittedRatio < 1` iff some vertex has degree at least `2` in `H.prefixMulti T`.
-/
theorem TimestampedHypergraph.fittedRatio_lt_one_iff (H : TimestampedHypergraph V T) (hT : 0 < T) :
    H.fittedRatio < 1 ↔ ∃ v ∈ (H.prefixMulti T).verts, 2 ≤ (H.prefixMulti T).degree v := by
  rw [fittedRatio_eq_card_verts_div_totalDegree]
  have hD_pos : 0 < ∑ v ∈ (H.prefixMulti T).verts, (H.prefixMulti T).degree v := by
    rw [totalDegree_prefixMulti_eq_sum_edgeSize]
    exact lt_of_lt_of_le (H.one_le_edgeSize ⟨0, hT⟩)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hT⟩ : Fin T)))
  rw [div_lt_one (Nat.cast_pos.mpr hD_pos), Nat.cast_lt,
    show #(H.prefixMulti T).verts = ∑ _v ∈ (H.prefixMulti T).verts, 1 by simp]
  refine ⟨fun hlt ↦ ?_, fun ⟨v, hv, hd⟩ ↦
    Finset.sum_lt_sum (fun u hu ↦ prefixMulti_degree_pos_of_mem hu) ⟨v, hv, by omega⟩⟩
  by_contra hnot; push Not at hnot
  have hle := Finset.sum_le_sum fun v hv ↦ Nat.le_of_lt_succ (hnot v hv); omega

/-- Predicate asserting that `H` has prescribed step new-node counts `x` and edge sizes `y`. -/
def TimestampedHypergraph.IsGeneratedStepSeq [DecidableEq V] (H : TimestampedHypergraph V T)
    (x y : Fin T → ℕ) : Prop := ∀ t : Fin T, H.newNodeCount t = x t ∧ H.edgeSize t = y t

/-- Definitional unfolding of `TimestampedHypergraph.IsGeneratedStepSeq`. -/
lemma TimestampedHypergraph.isGeneratedStepSeq_def [DecidableEq V]
    (H : TimestampedHypergraph V T) (x y : Fin T → ℕ) :
    H.IsGeneratedStepSeq x y ↔ ∀ t : Fin T, H.newNodeCount t = x t ∧ H.edgeSize t = y t := Iff.rfl

/-- If `H.IsGeneratedStepSeq x y`, then `backwardExtract` recovers `(x t, y t)` at every step. -/
theorem TimestampedHypergraph.backwardExtract_eq_of_isGeneratedStepSeq [DecidableEq V]
    {H : TimestampedHypergraph V T} {x y : Fin T → ℕ} (hgen : H.IsGeneratedStepSeq x y)
    (t : Fin T) : H.backwardExtract t = (x t, y t) :=
  Prod.ext ((H.backwardExtract_fst t).trans (hgen t).1) ((H.backwardExtract_snd t).trans (hgen t).2)

/-- Construct a `TimestampedHypergraph` from explicit fresh sets `F t` and attachment `S t`. -/
def TimestampedHypergraph.ofStepChoices [DecidableEq V] (F S : Fin T → Finset V)
    (hne : ∀ t, (F t ∪ S t).Nonempty) : TimestampedHypergraph V T := ⟨fun t ↦ F t ∪ S t, hne⟩

/-- Active vertices strictly before timestamp `t` in `ofStepChoices F S hne` coincide with the
cumulative union of earlier fresh sets `F i` (`i < t`). -/
theorem TimestampedHypergraph.activeVertsBefore_ofStepChoices [DecidableEq V]
    (F S : Fin T → Finset V) (hne : ∀ t, (F t ∪ S t).Nonempty)
    (hS : ∀ t : Fin T, S t ⊆ (Finset.univ.filter (fun i : Fin T ↦ i.val < t.val)).biUnion F)
    (t : Fin T) : (ofStepChoices F S hne).activeVertsBefore t =
      (Finset.univ.filter (fun i : Fin T ↦ i.val < t.val)).biUnion F := by
  ext v; simp only [mem_activeVertsBefore_iff, ofStepChoices, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hit, hvi⟩ ↦ (Finset.mem_union.mp hvi).elim (fun hvF ↦ ⟨i, hit, hvF⟩) fun hvS ↦
      let ⟨j, hjf, hvj⟩ := Finset.mem_biUnion.mp (hS i hvS)
      ⟨j, (Finset.mem_filter.mp hjf).2.trans hit, hvj⟩,
    fun ⟨i, hit, hvF⟩ ↦ ⟨i, hit, Finset.mem_union_left _ hvF⟩⟩

/-- **Forward-backward round-trip theorem.** For `H = ofStepChoices F S hne` with pairwise
disjoint `F t` (`#F t = x t`) and `S t` (`#S t = y t - x t`, `x t ≤ y t`), `backwardExtract t`
recovers `(x t, y t)`. -/
theorem TimestampedHypergraph.backwardExtract_ofStepChoices [DecidableEq V]
    {F S : Fin T → Finset V} (hne : ∀ t, (F t ∪ S t).Nonempty)
    (hF_disj : ∀ i j : Fin T, i < j → Disjoint (F i) (F j))
    (hS_sub : ∀ t : Fin T, S t ⊆ (Finset.univ.filter (fun i : Fin T ↦ i.val < t.val)).biUnion F)
    {x y : Fin T → ℕ} (hxy : ∀ t, x t ≤ y t) (hFx : ∀ t, #(F t) = x t)
    (hSy : ∀ t, #(S t) = y t - x t) (t : Fin T) :
    (ofStepChoices F S hne).backwardExtract t = (x t, y t) := by
  have hact := activeVertsBefore_ofStepChoices F S hne hS_sub t
  have hdisj_Fa : Disjoint (F t) ((ofStepChoices F S hne).activeVertsBefore t) := by
    rw [hact, Finset.disjoint_biUnion_right]
    exact fun i hi ↦ (hF_disj i t (Finset.mem_filter.mp hi).2).symm
  refine Prod.ext (((ofStepChoices F S hne).backwardExtract_fst t).trans ?_)
    (((ofStepChoices F S hne).backwardExtract_snd t).trans ?_)
  · rw [newNodeCount_def]; change #((F t ∪ S t) \ (ofStepChoices F S hne).activeVertsBefore t) = x t
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisj_Fa,
      Finset.sdiff_eq_empty_iff_subset.mpr (hact ▸ hS_sub t), Finset.union_empty, hFx t]
  · rw [edgeSize_def]; change #(F t ∪ S t) = y t
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right (hact ▸ hS_sub t) hdisj_Fa),
      hFx t, hSy t, Nat.add_sub_of_le (hxy t)]

end BackwardExtraction

/-! ### Empirical Degree Distribution, Boundary Case `p = 1`, and Acyclic Case -/

section Regimes

variable {V E : Type*}

/-- Empirical hyperdegree distribution of a multi-hypergraph `M` at degree `d`. -/
noncomputable def empiricalDegreeDist (M : MultiHypergraph V E) (d : ℕ) : ℝ :=
  (#(M.verts.filter (fun v ↦ M.degree v = d)) : ℝ) / (#M.verts : ℝ)

/-- Definitional unfolding of `empiricalDegreeDist`. -/
lemma empiricalDegreeDist_def (M : MultiHypergraph V E) (d : ℕ) :
    empiricalDegreeDist M d =
      (#(M.verts.filter (fun v ↦ M.degree v = d)) : ℝ) / (#M.verts : ℝ) := rfl

/-- `empiricalDegreeDist M d` is always nonnegative. -/
theorem empiricalDegreeDist_nonneg (M : MultiHypergraph V E) (d : ℕ) :
    0 ≤ empiricalDegreeDist M d := by rw [empiricalDegreeDist_def]; positivity

/-- `empiricalDegreeDist M d` is at most `1`. -/
theorem empiricalDegreeDist_le_one (M : MultiHypergraph V E) (d : ℕ) :
    empiricalDegreeDist M d ≤ 1 := by
  rw [empiricalDegreeDist_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- When `M.verts` is nonempty and degrees are bounded by `D`, `empiricalDegreeDist M` sums to
`1` over `Finset.range (D + 1)`. -/
theorem sum_empiricalDegreeDist_eq_one (M : MultiHypergraph V E)
    (hne : M.verts.Nonempty) {D : ℕ} (hbound : ∀ v ∈ M.verts, M.degree v ≤ D) :
    ∑ d ∈ Finset.range (D + 1), empiricalDegreeDist M d = 1 := by
  classical
  simp only [empiricalDegreeDist_def, ← Finset.sum_div, ← Nat.cast_sum]
  rw [show ∑ d ∈ Finset.range (D + 1), #(M.verts.filter fun v ↦ M.degree v = d) = #M.verts by
    rw [← Finset.card_biUnion fun d₁ _ d₂ _ hne_d ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne_d ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)]
    congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hv, _⟩ ↦ hv, fun hv ↦ ⟨M.degree v, Nat.lt_succ_of_le (hbound v hv), hv, rfl⟩⟩,
    div_self (Nat.cast_ne_zero.mpr hne.card_pos.ne')]

section BoundaryAndAcyclic

variable {T : ℕ}

/-- In the degenerate `p = 1` regime (`X_t = Y_t`), each vertex of `H.prefixMulti T` belongs to
a unique hyperedge `H.edge t`. -/
theorem TimestampedHypergraph.unique_edge_of_forall_newNodeCount_eq [DecidableEq V]
    (H : TimestampedHypergraph V T) (hp1 : ∀ t : Fin T, H.newNodeCount t = H.edgeSize t)
    {v : V} (hv : v ∈ (H.prefixMulti T).verts) : ∃! t : Fin T, v ∈ H.edge t := by
  have hdisj : ∀ t : Fin T, Disjoint (H.edge t) (H.activeVertsBefore t) := fun t ↦
    Finset.sdiff_eq_self_iff_disjoint.mp (Finset.eq_of_subset_of_card_le Finset.sdiff_subset
      (by simpa [newNodeCount_def, edgeSize_def] using (hp1 t).symm.le))
  obtain ⟨t, _, hvt⟩ := mem_prefixMulti_verts_iff.mp hv; refine ⟨t, hvt, fun s hvs ↦ ?_⟩
  by_contra hst; rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact Finset.disjoint_left.mp (hdisj t) hvt (mem_activeVertsBefore_iff.mpr ⟨s, hlt, hvs⟩)
  · exact Finset.disjoint_left.mp (hdisj s) hvs (mem_activeVertsBefore_iff.mpr ⟨t, hgt, hvt⟩)

/-- In the degenerate `p = 1` regime (`X_t = Y_t`), every vertex in `(H.prefixMulti T).verts` has
degree `1`. -/
theorem TimestampedHypergraph.degree_eq_one_of_forall_newNodeCount_eq [DecidableEq V]
    (H : TimestampedHypergraph V T) (hp1 : ∀ t : Fin T, H.newNodeCount t = H.edgeSize t)
    {v : V} (hv : v ∈ (H.prefixMulti T).verts) : (H.prefixMulti T).degree v = 1 := by
  obtain ⟨t, hvt, huniq⟩ := H.unique_edge_of_forall_newNodeCount_eq hp1 hv
  rw [MultiHypergraph.degree_def, show (H.prefixMulti T).incEdges v = {t} from Finset.ext fun s ↦ by
    rw [mem_prefixMulti_incEdges_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, hvs⟩ ↦ huniq s hvs, fun h ↦ h ▸ ⟨t.isLt, hvt⟩⟩, Finset.card_singleton]

/-- In the degenerate `p = 1` regime with `0 < T`, `H.fittedRatio = 1`. -/
theorem TimestampedHypergraph.fittedRatio_eq_one_of_forall_newNodeCount_eq [DecidableEq V]
    (H : TimestampedHypergraph V T) (hT : 0 < T)
    (hp1 : ∀ t : Fin T, H.newNodeCount t = H.edgeSize t) : H.fittedRatio = 1 := by
  rw [fittedRatio_def, show ∑ t : Fin T, (H.backwardExtract t).1 =
      ∑ t : Fin T, (H.backwardExtract t).2 from Finset.sum_congr rfl fun t _ ↦ by
    rw [backwardExtract_fst, backwardExtract_snd, hp1 t]]
  have hden : 0 < ∑ t : Fin T, (H.backwardExtract t).2 := by
    simp only [backwardExtract_snd]
    exact lt_of_lt_of_le (H.one_le_edgeSize ⟨0, hT⟩)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hT⟩ : Fin T)))
  exact div_self (Nat.cast_ne_zero.mpr hden.ne')

/-- For `p = 1` (`X_t = Y_t`) and `0 < T`, `empiricalDegreeDist (H.prefixMulti T) 1 = 1`. -/
theorem TimestampedHypergraph.empiricalDegreeDist_one_of_forall_newNodeCount_eq [DecidableEq V]
    (H : TimestampedHypergraph V T) (hT : 0 < T)
    (hp1 : ∀ t : Fin T, H.newNodeCount t = H.edgeSize t) :
    empiricalDegreeDist (H.prefixMulti T) 1 = 1 := by
  rw [empiricalDegreeDist_def,
    Finset.filter_true_of_mem fun v hv ↦ H.degree_eq_one_of_forall_newNodeCount_eq hp1 hv]
  have hne : (H.prefixMulti T).verts.Nonempty := let ⟨v, hv⟩ := H.nonempty_edge ⟨0, hT⟩
    ⟨v, mem_prefixMulti_verts_iff.mpr ⟨⟨0, hT⟩, hT, hv⟩⟩
  exact div_self (Nat.cast_ne_zero.mpr hne.card_pos.ne')

/-- For `p = 1` (`X_t = Y_t`), `empiricalDegreeDist (H.prefixMulti T) d = 0` for `d ≠ 1`. -/
theorem TimestampedHypergraph.empiricalDegreeDist_ne_one_of_forall_newNodeCount_eq [DecidableEq V]
    (H : TimestampedHypergraph V T) (hp1 : ∀ t : Fin T, H.newNodeCount t = H.edgeSize t)
    {d : ℕ} (hd : d ≠ 1) : empiricalDegreeDist (H.prefixMulti T) d = 0 := by
  rw [empiricalDegreeDist_def, Finset.filter_eq_empty_iff.mpr fun v hv heq ↦
    hd (heq.symm.trans (H.degree_eq_one_of_forall_newNodeCount_eq hp1 hv))]; simp

/-- If `H.edgeSize t ≤ H.newNodeCount t + 1`, then `#(H.edge t ∩ H.activeVertsBefore t) ≤ 1`. -/
theorem TimestampedHypergraph.card_inter_activeVertsBefore_le_one_of_edgeSize_le [DecidableEq V]
    (H : TimestampedHypergraph V T) (hle : ∀ t : Fin T, H.edgeSize t ≤ H.newNodeCount t + 1)
    (t : Fin T) : #(H.edge t ∩ H.activeVertsBefore t) ≤ 1 := by
  have hsplit := Finset.card_sdiff_add_card_inter (H.edge t) (H.activeVertsBefore t)
  have h_le := hle t; rw [edgeSize_def, newNodeCount_def] at h_le; omega

/-- If `H.edgeSize t ≤ H.newNodeCount t + 1` at every step, then `H.toHypergraph` is linear. -/
theorem TimestampedHypergraph.isLinear_toHypergraph_of_edgeSize_le [DecidableEq V]
    (H : TimestampedHypergraph V T) (hle : ∀ t : Fin T, H.edgeSize t ≤ H.newNodeCount t + 1) :
    H.toHypergraph.IsLinear := by
  rw [Hypergraph.isLinear_def]; intro e₁ he₁ e₂ he₂ hne
  obtain ⟨t₁, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp he₁
  obtain ⟨t₂, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp he₂
  have hinter : ∀ i j : Fin T, i < j →
      ((H.edge i : Set V) ∩ (H.edge j : Set V)).Subsingleton := fun i j hij x hx y hy ↦ by
    have hcard : #(H.edge i ∩ H.edge j) ≤ 1 := (Finset.card_le_card fun v hv ↦ by
        have hv' := Finset.mem_inter.mp hv
        exact Finset.mem_inter.mpr ⟨hv'.2, mem_activeVertsBefore_iff.mpr ⟨i, hij, hv'.1⟩⟩).trans
      (H.card_inter_activeVertsBefore_le_one_of_edgeSize_le hle j)
    exact Finset.card_le_one.mp hcard _
      (Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hx.1, Finset.mem_coe.mp hx.2⟩) _
      (Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hy.1, Finset.mem_coe.mp hy.2⟩)
  rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg (fun i ↦ (H.edge i : Set V)) h)) with hlt | hgt
  · exact hinter t₁ t₂ hlt
  · rw [Set.inter_comm]; exact hinter t₂ t₁ hgt

/-- If `H.edgeSize t ≤ H.newNodeCount t + 1` at every step, `H.toHypergraph` is Berge acyclic. -/
theorem TimestampedHypergraph.isAcyclic_toHypergraph_of_edgeSize_le [DecidableEq V]
    (H : TimestampedHypergraph V T) (hle : ∀ t : Fin T, H.edgeSize t ≤ H.newNodeCount t + 1) :
    H.toHypergraph.IsAcyclic := by
  classical
  rw [Hypergraph.isAcyclic_iff_leviGraph_isAcyclic]; intro x c hc
  let filterE (e : E(H.toHypergraph)) : Finset (Fin T) :=
    Finset.univ.filter (fun t : Fin T ↦ (H.edge t : Set V) = e.1)
  have hfe : ∀ e : E(H.toHypergraph), (filterE e).Nonempty := fun e ↦
    let ⟨t, ht⟩ := mem_toHypergraph_edgeSet_iff.mp e.2
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  let firstTime (e : E(H.toHypergraph)) : Fin T := (filterE e).min' (hfe e)
  have hfeq : ∀ e : E(H.toHypergraph), (H.edge (firstTime e) : Set V) = e.1 := fun e ↦
    (Finset.mem_filter.mp (Finset.min'_mem (filterE e) (hfe e))).2
  have hfinj : Function.Injective firstTime := fun e₁ e₂ h ↦ by ext1; rw [← hfeq e₁, ← hfeq e₂, h]
  let S : Finset (Fin T) := (c.support.filterMap fun z ↦ match z with
    | Sum.inl _ => none | Sum.inr e => some (firstTime e)).toFinset
  have hS_ne : S.Nonempty := by
    cases x with
    | inr e => exact ⟨firstTime e, List.mem_toFinset.mpr
        (List.mem_filterMap.mpr ⟨Sum.inr e, c.start_mem_support, rfl⟩)⟩
    | inl _ =>
      have hadj := c.adj_getVert_succ (lt_of_lt_of_le (by decide : 0 < 3) hc.three_le_length)
      rw [c.getVert_zero] at hadj; rcases h1 : c.getVert 1 with _ | e
      · rw [h1] at hadj; exact False.elim hadj
      · exact ⟨firstTime e, List.mem_toFinset.mpr
          (List.mem_filterMap.mpr ⟨Sum.inr e, h1 ▸ c.getVert_mem_support 1, rfl⟩)⟩
  let tMax : Fin T := S.max' hS_ne
  obtain ⟨zMax, hzMax_supp, hzMax_eq⟩ :=
    List.mem_filterMap.mp (List.mem_toFinset.mp (S.max'_mem hS_ne))
  obtain ⟨eMax, rfl⟩ : ∃ eMax, zMax = Sum.inr eMax := by
    cases zMax with | inl _ => simp at hzMax_eq | inr e => exact ⟨e, rfl⟩
  have hte : firstTime eMax = tMax := Option.some.inj hzMax_eq
  let c' := c.rotate (Sum.inr eMax) hzMax_supp; have hc' : c'.IsCycle := hc.rotate hzMax_supp
  have hc'4 : 4 ≤ c'.length := Nat.cast_le.mp
    ((Hypergraph.four_le_egirth_leviGraph H.toHypergraph).trans hc'.egirth_le_length)
  have hadj0 := c'.adj_getVert_succ (i := 0) (by omega); rw [c'.getVert_zero] at hadj0
  have hadjL := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
  rw [show c'.length - 1 + 1 = c'.length by omega, c'.getVert_length] at hadjL
  obtain ⟨v₁, hv1⟩ : ∃ v, c'.getVert 1 = Sum.inl v := by
    cases h : c'.getVert 1 with
    | inl v => exact ⟨v, rfl⟩ | inr _ => rw [h] at hadj0; exact hadj0.elim
  obtain ⟨v₂, hv2⟩ : ∃ v, c'.getVert (c'.length - 1) = Sum.inl v := by
    cases h : c'.getVert (c'.length - 1) with
    | inl v => exact ⟨v, rfl⟩ | inr _ => rw [h] at hadjL; exact hadjL.elim
  rw [hv1] at hadj0; rw [hv2] at hadjL
  have hv_ne : (v₁ : V) ≠ (v₂ : V) := fun heq ↦ hc'.snd_ne_penultimate <| by
    change c'.getVert 1 = c'.getVert (c'.length - 1)
    rw [hv1, hv2, congrArg Sum.inl (Subtype.ext heq)]
  have hadj1 := c'.adj_getVert_succ (i := 1) (by omega); rw [hv1] at hadj1
  have hadj2 := c'.adj_getVert_succ (i := c'.length - 2) (by omega)
  rw [show c'.length - 2 + 1 = c'.length - 1 by omega, hv2] at hadj2
  obtain ⟨f₁, hf1⟩ : ∃ f, c'.getVert 2 = Sum.inr f := by
    cases h : c'.getVert 2 with
    | inr f => exact ⟨f, rfl⟩ | inl _ => rw [h] at hadj1; exact hadj1.elim
  obtain ⟨f₂, hf2⟩ : ∃ f, c'.getVert (c'.length - 2) = Sum.inr f := by
    cases h : c'.getVert (c'.length - 2) with
    | inr f => exact ⟨f, rfl⟩ | inl _ => rw [h] at hadj2; exact hadj2.elim
  rw [hf1] at hadj1; rw [hf2] at hadj2
  have hf1_ne : f₁ ≠ eMax := fun heq ↦ by
    have hor := (hc'.getVert_endpoint_iff (i := 2) (by omega)).mp (by rw [hf1, heq]); omega
  have hf2_ne : f₂ ≠ eMax := fun heq ↦ by
    have hor := (hc'.getVert_endpoint_iff (i := c'.length - 2) (by omega)).mp
      (by rw [hf2, heq]); omega
  have hmemS : ∀ f : E(H.toHypergraph), Sum.inr f ∈ c'.support →
      f ≠ eMax → firstTime f < tMax := fun f hsupp hne ↦ lt_of_le_of_ne
    (S.le_max' _ (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨Sum.inr f,
      (SimpleGraph.Walk.mem_support_rotate_iff c _ hzMax_supp).mp hsupp, rfl⟩)))
    fun h ↦ hne (hfinj (h.trans hte.symm))
  have hve : ∀ v : V(H.toHypergraph), (v : V) ∈ eMax.1 → (v : V) ∈ H.edge tMax :=
    fun v hv ↦ by rw [← hfeq eMax, hte] at hv; exact Finset.mem_coe.mp hv
  have hvb : ∀ (v : V(H.toHypergraph)) (f : E(H.toHypergraph)),
      firstTime f < tMax → (v : V) ∈ f.1 → (v : V) ∈ H.activeVertsBefore tMax :=
    fun v f hlt hv ↦ mem_activeVertsBefore_iff.mpr
      ⟨firstTime f, hlt, Finset.mem_coe.mp (by rwa [hfeq f])⟩
  have h2 := (Finset.card_pair hv_ne).symm.le.trans (Finset.card_le_card
    (show {(v₁ : V), (v₂ : V)} ⊆ H.edge tMax ∩ H.activeVertsBefore tMax by
      intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_inter.mpr ⟨hve v₁ hadj0, hvb v₁ f₁
          (hmemS f₁ (hf1 ▸ c'.getVert_mem_support 2) hf1_ne) hadj1⟩
      · rw [Finset.mem_singleton.mp hy']; exact Finset.mem_inter.mpr ⟨hve v₂ hadjL,
          hvb v₂ f₂ (hmemS f₂ (hf2 ▸ c'.getVert_mem_support (c'.length - 2)) hf2_ne) hadj2⟩))
  have h1 := H.card_inter_activeVertsBefore_le_one_of_edgeSize_le hle tMax; omega

private lemma TimestampedHypergraph.edgeSize_le_of_acyclicStep [DecidableEq V]
    (H : TimestampedHypergraph V T)
    (hstep : ∀ t : Fin T, 0 < t.val → H.newNodeCount t + 1 = H.edgeSize t) (t : Fin T) :
    H.edgeSize t ≤ H.newNodeCount t + 1 := by
  rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
  · have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le _) t.isLt
    rw [show t = ⟨0, hT⟩ from Fin.ext ht0, H.newNodeCount_zero_eq_edgeSize hT]; exact Nat.le_succ _
  · exact (hstep t htpos).ge

/-- **Wang et al. acyclic hypergraph model (`X_t = Y_t - 1` for `t > 0`)**: `H.toHypergraph` is
linear. -/
theorem TimestampedHypergraph.isLinear_toHypergraph_of_acyclicStep [DecidableEq V]
    (H : TimestampedHypergraph V T)
    (hstep : ∀ t : Fin T, 0 < t.val → H.newNodeCount t + 1 = H.edgeSize t) :
    H.toHypergraph.IsLinear :=
  H.isLinear_toHypergraph_of_edgeSize_le (H.edgeSize_le_of_acyclicStep hstep)

/-- **Wang et al. acyclic hypergraph model (`X_t = Y_t - 1` for `t > 0`)**: `H.toHypergraph` is
Berge acyclic. -/
theorem TimestampedHypergraph.isAcyclic_toHypergraph_of_acyclicStep [DecidableEq V]
    (H : TimestampedHypergraph V T)
    (hstep : ∀ t : Fin T, 0 < t.val → H.newNodeCount t + 1 = H.edgeSize t) :
    H.toHypergraph.IsAcyclic :=
  H.isAcyclic_toHypergraph_of_edgeSize_le (H.edgeSize_le_of_acyclicStep hstep)

/-- In the `p = 1` boundary regime (`X_t = Y_t`), `H.toHypergraph` is also Berge acyclic. -/
theorem TimestampedHypergraph.isAcyclic_toHypergraph_of_forall_newNodeCount_eq [DecidableEq V]
    (H : TimestampedHypergraph V T) (hp1 : ∀ t : Fin T, H.newNodeCount t = H.edgeSize t) :
    H.toHypergraph.IsAcyclic :=
  H.isAcyclic_toHypergraph_of_edgeSize_le fun t ↦ by rw [hp1 t]; omega

/-- **Avin et al. vertex-arrival bound (`X_t ≤ 1`)**: cumulative vertex count is at most `T`. -/
theorem TimestampedHypergraph.card_verts_prefixMulti_le_of_newNodeCount_le_one [DecidableEq V]
    (H : TimestampedHypergraph V T) (hle : ∀ t : Fin T, H.newNodeCount t ≤ 1) :
    #(H.prefixMulti T).verts ≤ T := by
  rw [card_verts_prefixMulti_eq_sum_newNodeCount]
  exact (Finset.sum_le_sum fun t _ ↦ hle t).trans (by simp)

/-- **Avin et al. shifted vertex-arrival bound**: if `X_t ≤ 1` for `t > 0`, then
`|V_T| ≤ Y_0 + (T - 1)` for `0 < T`. -/
theorem TimestampedHypergraph.card_verts_prefixMulti_le_of_step_le_one [DecidableEq V]
    (H : TimestampedHypergraph V T) (hT : 0 < T)
    (hle : ∀ t : Fin T, 0 < t.val → H.newNodeCount t ≤ 1) :
    #(H.prefixMulti T).verts ≤ H.edgeSize ⟨0, hT⟩ + (T - 1) := by
  rw [card_verts_prefixMulti_eq_sum_newNodeCount,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hT⟩), H.newNodeCount_zero_eq_edgeSize hT]
  exact Nat.add_le_add_left ((Finset.sum_le_sum fun t ht ↦ hle t (Nat.pos_of_ne_zero fun h0 ↦
    (Finset.mem_erase.mp ht).1 (Fin.ext h0))).trans (by simp)) _

end BoundaryAndAcyclic

end Regimes

/-! ### Linear & Nonlinear Preferential Attachment Kernel and Stochastic Step -/

section PreferentialAttachment

variable {V E : Type*}

/-- Nonlinear preferential attachment weight `d ^ α` for degree `d` and exponent `α`. -/
noncomputable def nlpaWeight (α : ℝ) (d : ℕ) : ℝ := (d : ℝ) ^ α

/-- Definitional unfolding of `nlpaWeight`. -/
lemma nlpaWeight_def (α : ℝ) (d : ℕ) : nlpaWeight α d = (d : ℝ) ^ α := rfl

/-- `nlpaWeight α d` is always nonnegative. -/
theorem nlpaWeight_nonneg (α : ℝ) (d : ℕ) : 0 ≤ nlpaWeight α d :=
  Real.rpow_nonneg (Nat.cast_nonneg d) α

/-- Total nonlinear preferential attachment weight `∑_{v ∈ V} d(v) ^ α` of a multi-hypergraph. -/
noncomputable def nlpaTotalWeight (α : ℝ) (M : MultiHypergraph V E) : ℝ :=
  ∑ v ∈ M.verts, nlpaWeight α (M.degree v)

/-- Definitional unfolding of `nlpaTotalWeight`. -/
lemma nlpaTotalWeight_def (α : ℝ) (M : MultiHypergraph V E) :
    nlpaTotalWeight α M = ∑ v ∈ M.verts, (M.degree v : ℝ) ^ α := rfl

/-- `nlpaTotalWeight α M` is always nonnegative. -/
theorem nlpaTotalWeight_nonneg (α : ℝ) (M : MultiHypergraph V E) :
    0 ≤ nlpaTotalWeight α M := Finset.sum_nonneg fun _ _ ↦ nlpaWeight_nonneg α _

/-- If some vertex in `M.verts` has positive degree, then `0 < nlpaTotalWeight α M`. -/
theorem nlpaTotalWeight_pos_of_exists (α : ℝ) (M : MultiHypergraph V E)
    (hex : ∃ v ∈ M.verts, 0 < M.degree v) : 0 < nlpaTotalWeight α M :=
  let ⟨_, hv, hdeg⟩ := hex
  lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hdeg) α)
    (Finset.single_le_sum (fun u _ ↦ nlpaWeight_nonneg α (M.degree u)) hv)

/-- If `M` has at least one nonempty hyperedge, then `0 < nlpaTotalWeight α M`. -/
theorem nlpaTotalWeight_pos_of_nonempty (α : ℝ) (M : MultiHypergraph V E)
    (hne_e : M.edges.Nonempty) (hne_inc : ∀ e ∈ M.edges, (M.inc e).Nonempty) :
    0 < nlpaTotalWeight α M :=
  let ⟨e, he⟩ := hne_e; let ⟨v, hv⟩ := hne_inc e he
  nlpaTotalWeight_pos_of_exists α M ⟨v, M.inc_subset_verts he hv,
    Finset.card_pos.mpr ⟨e, MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩⟩⟩

/-- Nonlinear preferential attachment probability `d(u)^α / ∑_{v ∈ V} d(v)^α` on `M.verts`. -/
noncomputable def nlpaProb [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E) (u : V) : ℝ :=
  if u ∈ M.verts then (M.degree u : ℝ) ^ α / nlpaTotalWeight α M else 0

/-- Definitional unfolding of `nlpaProb`. -/
lemma nlpaProb_def [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E) (u : V) :
    nlpaProb α M u = if u ∈ M.verts then (M.degree u : ℝ) ^ α / nlpaTotalWeight α M else 0 :=
  rfl

/-- Outside `M.verts`, `nlpaProb α M u = 0`. -/
@[simp] theorem nlpaProb_eq_zero_of_notMem [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E)
    {u : V} (hu : u ∉ M.verts) : nlpaProb α M u = 0 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)

/-- `nlpaProb α M u` is always nonnegative. -/
theorem nlpaProb_nonneg [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E) (u : V) :
    0 ≤ nlpaProb α M u := by
  rw [nlpaProb_def]; split_ifs
  · exact div_nonneg (nlpaWeight_nonneg α _) (nlpaTotalWeight_nonneg α M)
  · exact le_rfl

/-- Whenever `0 < nlpaTotalWeight α M`, `nlpaProb α M` sums to `1` over `M.verts`. -/
theorem sum_nlpaProb_eq_one [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E)
    (hpos : 0 < nlpaTotalWeight α M) : ∑ u ∈ M.verts, nlpaProb α M u = 1 := by
  rw [show ∑ u ∈ M.verts, nlpaProb α M u =
      ∑ u ∈ M.verts, (M.degree u : ℝ) ^ α / nlpaTotalWeight α M from
    Finset.sum_congr rfl fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hu),
    ← Finset.sum_div, ← nlpaTotalWeight_def, div_self hpos.ne']

/-- For any multi-hypergraph with at least one nonempty edge, `nlpaProb α M` sums to `1`. -/
theorem sum_nlpaProb_eq_one_of_nonempty [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E)
    (hne_e : M.edges.Nonempty) (hne_inc : ∀ e ∈ M.edges, (M.inc e).Nonempty) :
    ∑ u ∈ M.verts, nlpaProb α M u = 1 :=
  sum_nlpaProb_eq_one α M (nlpaTotalWeight_pos_of_nonempty α M hne_e hne_inc)

/-- At `α = 1`, `nlpaProb 1 M u = d(u) / ∑_{v ∈ V} d(v)`. -/
theorem nlpaProb_one [DecidableEq V] (M : MultiHypergraph V E) (u : V) :
    nlpaProb 1 M u = (M.degree u : ℝ) / ∑ v ∈ M.verts, (M.degree v : ℝ) := by
  rw [nlpaProb_def, nlpaTotalWeight_def,
    show (∑ v ∈ M.verts, (M.degree v : ℝ) ^ (1 : ℝ)) = ∑ v ∈ M.verts, (M.degree v : ℝ) from
      Finset.sum_congr rfl fun _ _ ↦ Real.rpow_one _]
  split_ifs with hu
  · rw [Real.rpow_one]
  · rw [M.degree_eq_zero_of_notMem hu, Nat.cast_zero, zero_div]

/-- At `α = 0`, `nlpaProb 0 M u = 1 / |M.verts|` for every `u ∈ M.verts`. -/
theorem nlpaProb_zero [DecidableEq V] (M : MultiHypergraph V E) {u : V} (hu : u ∈ M.verts) :
    nlpaProb 0 M u = 1 / (#M.verts : ℝ) := by
  rw [nlpaProb_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu), nlpaTotalWeight_def]; simp

/-- **Strict monotonicity of relative attachment odds.** If `0 < d(v) < d(u)` and `α₁ < α₂`, then
`nlpaProb α₁ M u / nlpaProb α₁ M v < nlpaProb α₂ M u / nlpaProb α₂ M v`. -/
theorem nlpaProb_ratio_strictMono [DecidableEq V] (M : MultiHypergraph V E) {u v : V}
    (hu : u ∈ M.verts) (hv : v ∈ M.verts) (hv_pos : 0 < M.degree v)
    (huv : M.degree v < M.degree u) {α₁ α₂ : ℝ} (hα : α₁ < α₂) :
    nlpaProb α₁ M u / nlpaProb α₁ M v < nlpaProb α₂ M u / nlpaProb α₂ M v := by
  have hratio : ∀ α : ℝ,
      nlpaProb α M u / nlpaProb α M v = ((M.degree u : ℝ) / (M.degree v : ℝ)) ^ α := fun α ↦ by
    rw [nlpaProb_def, nlpaProb_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hv),
      div_div_div_cancel_right₀ (nlpaTotalWeight_pos_of_exists α M ⟨v, hv, hv_pos⟩).ne',
      ← Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  rw [hratio α₁, hratio α₂]
  exact Real.rpow_lt_rpow_of_exponent_lt
    ((one_lt_div (Nat.cast_pos.mpr hv_pos)).mpr (Nat.cast_lt.mpr huv)) hα

/-- **Gelation kernel dominance (`α → ∞`).** Any vertex `u ∈ M.verts` with degree strictly below
some `w ∈ M.verts` has `nlpaProb α M u → 0` as `α → ∞`. -/
theorem tendsto_nlpaProb_zero_of_lt_max [DecidableEq V] (M : MultiHypergraph V E) {u w : V}
    (hu : u ∈ M.verts) (hw : w ∈ M.verts) (huw : M.degree u < M.degree w) :
    Tendsto (fun α : ℝ ↦ nlpaProb α M u) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos (M.degree u) with h0 | hpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    simp [nlpaProb_def, hu, h0, Real.zero_rpow hα.ne']
  · have hw_pos : 0 < M.degree w := hpos.trans huw
    let r : ℝ := (M.degree u : ℝ) / (M.degree w : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_rpow_atTop_of_base_lt_one r (neg_one_lt_zero.trans_le
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        ((div_lt_one (Nat.cast_pos.mpr hw_pos)).mpr (Nat.cast_lt.mpr huw)))
      (fun α ↦ nlpaProb_nonneg α M u) fun α ↦ ?_
    rw [nlpaProb_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu)]
    calc (M.degree u : ℝ) ^ α / nlpaTotalWeight α M
        ≤ (M.degree u : ℝ) ^ α / (M.degree w : ℝ) ^ α := div_le_div_of_nonneg_left
          (Real.rpow_nonneg (Nat.cast_nonneg _) α)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hw_pos) α)
          (Finset.single_le_sum (fun v _ ↦ nlpaWeight_nonneg α (M.degree v)) hw)
      _ = r ^ α := (Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) α).symm

/-- If `w ∈ M.verts` is the strict unique maximum-degree vertex with positive degree,
`nlpaProb α M w → 1` as `α → ∞`. -/
theorem tendsto_nlpaProb_one_of_strict_max [DecidableEq V] (M : MultiHypergraph V E) {w : V}
    (hw : w ∈ M.verts) (hw_pos : 0 < M.degree w)
    (hmax : ∀ u ∈ M.verts, u ≠ w → M.degree u < M.degree w) :
    Tendsto (fun α : ℝ ↦ nlpaProb α M w) atTop (𝓝 1) := by
  simp_rw [show ∀ α : ℝ, nlpaProb α M w = 1 - ∑ u ∈ M.verts.erase w, nlpaProb α M u from fun α ↦
    by have h1 := sum_nlpaProb_eq_one α M (nlpaTotalWeight_pos_of_exists α M ⟨w, hw, hw_pos⟩)
       rw [← Finset.add_sum_erase _ _ hw] at h1; linarith]
  have hsum0 : Tendsto (fun α : ℝ ↦ ∑ u ∈ M.verts.erase w, nlpaProb α M u) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _u ∈ M.verts.erase w, (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun u hu ↦ let ⟨hne, hum⟩ := Finset.mem_erase.mp hu
      tendsto_nlpaProb_zero_of_lt_max M hum hw (hmax u hum hne)
  simpa using tendsto_const_nhds.sub hsum0

/-- Product attachment weight `∏_{u ∈ S} d(u)^α` for choosing a subset `S` without replacement. -/
noncomputable def subsetAttachmentWeight (α : ℝ) (M : MultiHypergraph V E) (S : Finset V) : ℝ :=
  ∏ u ∈ S, nlpaWeight α (M.degree u)

/-- Definitional unfolding of `subsetAttachmentWeight`. -/
lemma subsetAttachmentWeight_def (α : ℝ) (M : MultiHypergraph V E) (S : Finset V) :
    subsetAttachmentWeight α M S = ∏ u ∈ S, (M.degree u : ℝ) ^ α := rfl

/-- `subsetAttachmentWeight α M S` is always nonnegative. -/
theorem subsetAttachmentWeight_nonneg (α : ℝ) (M : MultiHypergraph V E) (S : Finset V) :
    0 ≤ subsetAttachmentWeight α M S := Finset.prod_nonneg fun _ _ ↦ nlpaWeight_nonneg α _

/-- If every vertex in `S` has positive degree, then `0 < subsetAttachmentWeight α M S`. -/
theorem subsetAttachmentWeight_pos (α : ℝ) (M : MultiHypergraph V E) {S : Finset V}
    (hdeg : ∀ u ∈ S, 0 < M.degree u) : 0 < subsetAttachmentWeight α M S :=
  Finset.prod_pos fun u hu ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hdeg u hu)) α

/-- Total without-replacement attachment weight over all `k`-element subsets of `M.verts`. -/
noncomputable def totalSubsetWeight (α : ℝ) (M : MultiHypergraph V E)
    (k : ℕ) : ℝ := ∑ S ∈ M.verts.powersetCard k, subsetAttachmentWeight α M S

/-- Definitional unfolding of `totalSubsetWeight`. -/
lemma totalSubsetWeight_def (α : ℝ) (M : MultiHypergraph V E) (k : ℕ) :
    totalSubsetWeight α M k = ∑ S ∈ M.verts.powersetCard k, subsetAttachmentWeight α M S := rfl

/-- `totalSubsetWeight α M k` is always nonnegative. -/
theorem totalSubsetWeight_nonneg (α : ℝ) (M : MultiHypergraph V E) (k : ℕ) :
    0 ≤ totalSubsetWeight α M k := Finset.sum_nonneg fun _ _ ↦ subsetAttachmentWeight_nonneg α M _

/-- For `k = 1`, `totalSubsetWeight α M 1` equals `nlpaTotalWeight α M`. -/
theorem totalSubsetWeight_one (α : ℝ) (M : MultiHypergraph V E) :
    totalSubsetWeight α M 1 = nlpaTotalWeight α M := by
  rw [totalSubsetWeight_def, Finset.powersetCard_one, Finset.sum_map, nlpaTotalWeight_def]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [subsetAttachmentWeight_def]

/-- Whenever `k ≤ #{v ∈ M.verts | 0 < M.degree v}`, `0 < totalSubsetWeight α M k`. -/
theorem totalSubsetWeight_pos_of_le_card_filter_pos (α : ℝ)
    (M : MultiHypergraph V E) {k : ℕ}
    (hk : k ≤ #(M.verts.filter (fun v ↦ 0 < M.degree v))) : 0 < totalSubsetWeight α M k := by
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk
  exact lt_of_lt_of_le
    (subsetAttachmentWeight_pos α M fun u hu ↦ (Finset.mem_filter.mp (hS_sub hu)).2)
    (Finset.single_le_sum (fun A _ ↦ subsetAttachmentWeight_nonneg α M A)
      (Finset.mem_powersetCard.mpr ⟨hS_sub.trans (Finset.filter_subset _ _), hS_card⟩))

/-- Whenever all vertices in `M.verts` have positive degree and `k ≤ #M.verts`,
`0 < totalSubsetWeight α M k`. -/
theorem totalSubsetWeight_pos_of_le_card_verts (α : ℝ)
    (M : MultiHypergraph V E) (hdeg : ∀ v ∈ M.verts, 0 < M.degree v)
    {k : ℕ} (hk : k ≤ #M.verts) : 0 < totalSubsetWeight α M k :=
  totalSubsetWeight_pos_of_le_card_filter_pos α M (by rwa [Finset.filter_true_of_mem hdeg])

/-- For `H.prefixMulti t` and `k ≤ #(H.prefixMulti t).verts`,
`0 < totalSubsetWeight α (H.prefixMulti t) k`. -/
theorem TimestampedHypergraph.totalSubsetWeight_pos_prefixMulti {T : ℕ}
    (α : ℝ) (H : TimestampedHypergraph V T) (t : ℕ) {k : ℕ}
    (hk : k ≤ #(H.prefixMulti t).verts) : 0 < totalSubsetWeight α (H.prefixMulti t) k :=
  totalSubsetWeight_pos_of_le_card_verts α (H.prefixMulti t)
    (fun _ hv ↦ prefixMulti_degree_pos_of_mem hv) hk

/-- Without-replacement PMF over `k`-element subsets of `M.verts`. -/
noncomputable def nlpaSubsetPMF [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E) (k : ℕ)
    (htot : 0 < totalSubsetWeight α M k) : PMF (Finset V) :=
  PMF.ofFinset (fun S ↦ if S ∈ M.verts.powersetCard k
      then ENNReal.ofReal (subsetAttachmentWeight α M S / totalSubsetWeight α M k) else 0)
    (M.verts.powersetCard k)
    (by rw [Finset.sum_congr rfl fun S hS ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hS),
      ← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ div_nonneg (subsetAttachmentWeight_nonneg α M S)
        htot.le), ← Finset.sum_div, ← totalSubsetWeight_def, div_self htot.ne', ENNReal.ofReal_one])
    (fun S hS ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hS h))

/-- Evaluation formula for `nlpaSubsetPMF`. -/
theorem nlpaSubsetPMF_apply [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E) (k : ℕ)
    (htot : 0 < totalSubsetWeight α M k) (S : Finset V) : nlpaSubsetPMF α M k htot S =
      if S ∈ M.verts.powersetCard k
      then ENNReal.ofReal (subsetAttachmentWeight α M S / totalSubsetWeight α M k) else 0 := rfl

/-- Support characterization of `nlpaSubsetPMF`. -/
theorem mem_support_nlpaSubsetPMF_iff [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E) (k : ℕ)
    (htot : 0 < totalSubsetWeight α M k) (S : Finset V) :
    S ∈ (nlpaSubsetPMF α M k htot).support ↔
      S ∈ M.verts.powersetCard k ∧ 0 < subsetAttachmentWeight α M S := by
  rw [PMF.mem_support_iff, nlpaSubsetPMF_apply]
  by_cases hS : S ∈ M.verts.powersetCard k
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hS)]
    simp only [hS, true_and, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos_iff_of_pos_right htot
  · simp [hS]

/-- Stochastic one-step hyperedge distribution selecting `k` pre-existing vertices without
replacement via `nlpaSubsetPMF` and adjoining a disjoint batch `fresh`. -/
noncomputable def nlpaStepPMF [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E) (k : ℕ)
    (fresh : Finset V) (htot : 0 < totalSubsetWeight α M k) : PMF (Finset V) :=
  (nlpaSubsetPMF α M k htot).map (fun S ↦ S ∪ fresh)

/-- Definitional unfolding of `nlpaStepPMF`. -/
lemma nlpaStepPMF_def [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E) (k : ℕ)
    (fresh : Finset V) (htot : 0 < totalSubsetWeight α M k) :
    nlpaStepPMF α M k fresh htot = (nlpaSubsetPMF α M k htot).map (fun S ↦ S ∪ fresh) := rfl

/-- Every hyperedge in `(nlpaStepPMF ...).support` has cardinality `k + #fresh` when `fresh` is
disjoint from `M.verts`. -/
theorem nlpaStepPMF_card [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E) (k : ℕ)
    (fresh : Finset V) (htot : 0 < totalSubsetWeight α M k) (hdisj : Disjoint M.verts fresh)
    {e : Finset V} (he : e ∈ (nlpaStepPMF α M k fresh htot).support) :
    e.card = k + #fresh := by
  rw [nlpaStepPMF_def, PMF.mem_support_map_iff] at he; obtain ⟨S, hS_supp, rfl⟩ := he
  obtain ⟨hS_sub, hS_card⟩ :=
    Finset.mem_powersetCard.mp ((mem_support_nlpaSubsetPMF_iff α M k htot S).mp hS_supp).1
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hS_sub hdisj), hS_card]

/-- Exact probability of `S ∪ fresh` under `nlpaStepPMF` for `S ∈ M.verts.powersetCard k`. -/
theorem nlpaStepPMF_apply_union [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E) (k : ℕ)
    (fresh : Finset V) (htot : 0 < totalSubsetWeight α M k) (hdisj : Disjoint M.verts fresh)
    {S : Finset V} (hS : S ∈ M.verts.powersetCard k) : nlpaStepPMF α M k fresh htot (S ∪ fresh) =
      ENNReal.ofReal (subsetAttachmentWeight α M S / totalSubsetWeight α M k) := by
  rw [nlpaStepPMF_def, PMF.map_apply, tsum_eq_sum (s := M.verts.powersetCard k) fun A hA ↦
    by simp [nlpaSubsetPMF_apply, hA]]
  have hrm : ∀ {A : Finset V}, A ∈ M.verts.powersetCard k → (A ∪ fresh) \ fresh = A := fun hA ↦
    by rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.union_empty,
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left
        (Finset.mem_powersetCard.mp hA).1 hdisj)]
  have hsum : (∑ A ∈ M.verts.powersetCard k,
      @ite ENNReal (S ∪ fresh = A ∪ fresh) (Classical.propDecidable _)
        (nlpaSubsetPMF α M k htot A) 0) = nlpaSubsetPMF α M k htot S := by
    trans ∑ A ∈ M.verts.powersetCard k,
        @ite ENNReal (S = A) (Classical.propDecidable _) (nlpaSubsetPMF α M k htot A) 0
    · refine Finset.sum_congr rfl fun A hA ↦ ?_
      by_cases hSA : S = A
      · subst hSA; simp
      · simp [hSA, show S ∪ fresh ≠ A ∪ fresh from fun h ↦
          hSA (by rw [← hrm hS, ← hrm hA, h])]
    · rw [Finset.sum_eq_single S (fun A _ hne ↦ by simp [hne.symm])
        (fun hnot ↦ False.elim (hnot hS))]; simp
  rw [hsum, nlpaSubsetPMF_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hS)]

/-- At `k = 1`, `nlpaStepPMF` reduces to `nlpaProb α M u`. -/
theorem nlpaStepPMF_one_apply [DecidableEq V] (α : ℝ) (M : MultiHypergraph V E)
    (fresh : Finset V) (htot : 0 < totalSubsetWeight α M 1) (hdisj : Disjoint M.verts fresh)
    {u : V} (hu : u ∈ M.verts) :
    nlpaStepPMF α M 1 fresh htot ({u} ∪ fresh) = ENNReal.ofReal (nlpaProb α M u) := by
  rw [nlpaStepPMF_apply_union α M 1 fresh htot hdisj (Finset.mem_powersetCard.mpr
      ⟨Finset.singleton_subset_iff.mpr hu, Finset.card_singleton u⟩), totalSubsetWeight_one,
    nlpaProb_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu), subsetAttachmentWeight_def,
    Finset.prod_singleton]

end PreferentialAttachment

/-! ### Null Model Transformations -/

section NullModels

variable {V E : Type*}

/-- Predicate identifying a valid single-node swap `(u ↔ v)` between two distinct hyperedges
`e₁ ≠ e₂` of `M`. -/
def IsValidEdgeSwap (M : MultiHypergraph V E) (e₁ e₂ : E) (u v : V) : Prop :=
  e₁ ∈ M.edges ∧ e₂ ∈ M.edges ∧ e₁ ≠ e₂ ∧ u ∈ M.inc e₁ ∧ u ∉ M.inc e₂ ∧
    v ∈ M.inc e₂ ∧ v ∉ M.inc e₁

/-- Definitional unfolding of `IsValidEdgeSwap`. -/
lemma isValidEdgeSwap_def (M : MultiHypergraph V E) (e₁ e₂ : E) (u v : V) :
    IsValidEdgeSwap M e₁ e₂ u v ↔ e₁ ∈ M.edges ∧ e₂ ∈ M.edges ∧ e₁ ≠ e₂ ∧ u ∈ M.inc e₁ ∧
      u ∉ M.inc e₂ ∧ v ∈ M.inc e₂ ∧ v ∉ M.inc e₁ := Iff.rfl

/-- Incidence function for `swapNodeBetweenEdges`: swaps `u ↔ v` between `e₁` and `e₂` when
`IsValidEdgeSwap M e₁ e₂ u v` holds. -/
noncomputable def swapEdgeInc [DecidableEq V] (M : MultiHypergraph V E)
    (e₁ e₂ : E) (u v : V) (e : E) : Finset V :=
  @ite (Finset V) (IsValidEdgeSwap M e₁ e₂ u v) (Classical.propDecidable _)
    (@ite (Finset V) (e = e₁) (Classical.decEq E e e₁) (insert v ((M.inc e₁).erase u))
      (@ite (Finset V) (e = e₂) (Classical.decEq E e e₂) (insert u ((M.inc e₂).erase v))
        (M.inc e))) (M.inc e)

/-- Hyperdegree-preserving node swap between two hyperedges `e₁` and `e₂`. -/
noncomputable def swapNodeBetweenEdges [DecidableEq V] (M : MultiHypergraph V E)
    (e₁ e₂ : E) (u v : V) : MultiHypergraph V E where
  verts := M.verts
  edges := M.edges
  inc := swapEdgeInc M e₁ e₂ u v
  inc_subset_verts e he := by
    classical
    dsimp only [swapEdgeInc]; split_ifs with hval _ _
    · exact Finset.insert_subset_iff.mpr ⟨M.inc_subset_verts hval.2.1 hval.2.2.2.2.2.1,
        (Finset.erase_subset _ _).trans (M.inc_subset_verts hval.1)⟩
    · exact Finset.insert_subset_iff.mpr ⟨M.inc_subset_verts hval.1 hval.2.2.2.1,
        (Finset.erase_subset _ _).trans (M.inc_subset_verts hval.2.1)⟩
    all_goals exact M.inc_subset_verts he
  inc_eq_empty_of_notMem e he := by
    classical
    dsimp only [swapEdgeInc]; split_ifs with hval h1 h2
    · exact False.elim (he (h1 ▸ hval.1))
    · exact False.elim (he (h2 ▸ hval.2.1))
    all_goals exact M.inc_eq_empty_of_notMem he

/-- Definitional unfolding of `(swapNodeBetweenEdges M e₁ e₂ u v).inc e`. -/
lemma swapNodeBetweenEdges_inc_def [DecidableEq V] (M : MultiHypergraph V E)
    (e₁ e₂ : E) (u v : V) (e : E) :
    (swapNodeBetweenEdges M e₁ e₂ u v).inc e = swapEdgeInc M e₁ e₂ u v e := rfl

/-- Vertex set of `swapNodeBetweenEdges` coincides with `M.verts`. -/
@[simp] theorem swapNodeBetweenEdges_verts [DecidableEq V] (M : MultiHypergraph V E)
    (e₁ e₂ : E) (u v : V) : (swapNodeBetweenEdges M e₁ e₂ u v).verts = M.verts := rfl

/-- Edge-index set of `swapNodeBetweenEdges` coincides with `M.edges`. -/
@[simp] theorem swapNodeBetweenEdges_edges [DecidableEq V] (M : MultiHypergraph V E)
    (e₁ e₂ : E) (u v : V) : (swapNodeBetweenEdges M e₁ e₂ u v).edges = M.edges := rfl

/-- Under `IsValidEdgeSwap`, `inc e₁` becomes `insert v ((M.inc e₁).erase u)`. -/
theorem swapNodeBetweenEdges_inc_left [DecidableEq V] {M : MultiHypergraph V E}
    {e₁ e₂ : E} {u v : V} (h : IsValidEdgeSwap M e₁ e₂ u v) :
    (swapNodeBetweenEdges M e₁ e₂ u v).inc e₁ = insert v ((M.inc e₁).erase u) := by
  classical
  rw [swapNodeBetweenEdges_inc_def, swapEdgeInc,
    ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h),
    ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl)]

/-- Under `IsValidEdgeSwap`, `inc e₂` becomes `insert u ((M.inc e₂).erase v)`. -/
theorem swapNodeBetweenEdges_inc_right [DecidableEq V] {M : MultiHypergraph V E}
    {e₁ e₂ : E} {u v : V} (h : IsValidEdgeSwap M e₁ e₂ u v) :
    (swapNodeBetweenEdges M e₁ e₂ u v).inc e₂ = insert u ((M.inc e₂).erase v) := by
  classical
  rw [swapNodeBetweenEdges_inc_def, swapEdgeInc, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h),
    ite_eq_right_iff.mpr fun heq ↦ False.elim (h.2.2.1 heq.symm),
    ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl)]

/-- Under `IsValidEdgeSwap`, any edge `e ∉ {e₁, e₂}` retains its incidence set. -/
theorem swapNodeBetweenEdges_inc_of_ne [DecidableEq V] {M : MultiHypergraph V E}
    {e₁ e₂ e : E} {u v : V} (h : IsValidEdgeSwap M e₁ e₂ u v) (he₁ : e ≠ e₁) (he₂ : e ≠ e₂) :
    (swapNodeBetweenEdges M e₁ e₂ u v).inc e = M.inc e := by
  classical
  rw [swapNodeBetweenEdges_inc_def, swapEdgeInc, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h),
    ite_eq_right_iff.mpr fun heq ↦ False.elim (he₁ heq),
    ite_eq_right_iff.mpr fun heq ↦ False.elim (he₂ heq)]

/-- `swapNodeBetweenEdges` preserves every hyperedge cardinality. -/
theorem swapNodeBetweenEdges_card [DecidableEq V] (M : MultiHypergraph V E)
    (e₁ e₂ : E) (u v : V) (e : E) :
    #((swapNodeBetweenEdges M e₁ e₂ u v).inc e) = #(M.inc e) := by
  classical
  by_cases hval : IsValidEdgeSwap M e₁ e₂ u v
  · by_cases he₁ : e = e₁
    · subst he₁; rw [swapNodeBetweenEdges_inc_left hval, Finset.card_insert_of_notMem
        (fun hm ↦ hval.2.2.2.2.2.2 (Finset.mem_of_mem_erase hm)),
        Finset.card_erase_add_one hval.2.2.2.1]
    · by_cases he₂ : e = e₂
      · subst he₂; rw [swapNodeBetweenEdges_inc_right hval, Finset.card_insert_of_notMem
          (fun hm ↦ hval.2.2.2.2.1 (Finset.mem_of_mem_erase hm)),
          Finset.card_erase_add_one hval.2.2.2.2.2.1]
      · rw [swapNodeBetweenEdges_inc_of_ne hval he₁ he₂]
  · rw [swapNodeBetweenEdges_inc_def, swapEdgeInc, ite_eq_right_iff.mpr fun h ↦ False.elim (hval h)]

/-- `swapNodeBetweenEdges` preserves every vertex hyperdegree. -/
theorem swapNodeBetweenEdges_degree [DecidableEq V] (M : MultiHypergraph V E)
    (e₁ e₂ : E) (u v : V) (x : V) :
    (swapNodeBetweenEdges M e₁ e₂ u v).degree x = M.degree x := by
  classical
  by_cases hval : IsValidEdgeSwap M e₁ e₂ u v
  · obtain ⟨he₁M, he₂M, he₁₂, hu₁, hu₂, hv₂, hv₁⟩ := hval
    have hval' : IsValidEdgeSwap M e₁ e₂ u v := ⟨he₁M, he₂M, he₁₂, hu₁, hu₂, hv₂, hv₁⟩
    have huv : u ≠ v := fun heq ↦ hu₂ (heq ▸ hv₂)
    have hmem_inc : ∀ e, x ∈ (swapNodeBetweenEdges M e₁ e₂ u v).inc e ↔
        if e = e₁ then x ∈ insert v ((M.inc e₁).erase u)
        else if e = e₂ then x ∈ insert u ((M.inc e₂).erase v) else x ∈ M.inc e := fun e ↦ by
      by_cases he₁ : e = e₁
      · subst he₁; simp [swapNodeBetweenEdges_inc_left hval']
      · by_cases he₂ : e = e₂
        · subst he₂; simp [he₁, swapNodeBetweenEdges_inc_right hval']
        · simp [he₁, he₂, swapNodeBetweenEdges_inc_of_ne hval' he₁ he₂]
    by_cases hxu : x = u
    · subst hxu
      rw [MultiHypergraph.degree_def, show (swapNodeBetweenEdges M e₁ e₂ x v).incEdges x =
          insert e₂ ((M.incEdges x).erase e₁) from by
          ext e; rw [MultiHypergraph.mem_incEdges_iff, swapNodeBetweenEdges_edges, hmem_inc]
          split_ifs <;> simp_all [MultiHypergraph.mem_incEdges_iff],
        Finset.card_insert_of_notMem (fun hm ↦ hu₂ (MultiHypergraph.mem_incEdges_iff.mp
          (Finset.mem_of_mem_erase hm)).2),
        Finset.card_erase_add_one (MultiHypergraph.mem_incEdges_iff.mpr ⟨he₁M, hu₁⟩),
        MultiHypergraph.degree_def]
    · by_cases hxv : x = v
      · subst hxv
        rw [MultiHypergraph.degree_def, show (swapNodeBetweenEdges M e₁ e₂ u x).incEdges x =
            insert e₁ ((M.incEdges x).erase e₂) from by
            ext e; rw [MultiHypergraph.mem_incEdges_iff, swapNodeBetweenEdges_edges, hmem_inc]
            split_ifs <;> simp_all [MultiHypergraph.mem_incEdges_iff, huv.symm],
          Finset.card_insert_of_notMem (fun hm ↦ hv₁ (MultiHypergraph.mem_incEdges_iff.mp
            (Finset.mem_of_mem_erase hm)).2),
          Finset.card_erase_add_one (MultiHypergraph.mem_incEdges_iff.mpr ⟨he₂M, hv₂⟩),
          MultiHypergraph.degree_def]
      · rw [MultiHypergraph.degree_def, show (swapNodeBetweenEdges M e₁ e₂ u v).incEdges x =
            M.incEdges x from by
            ext e; rw [MultiHypergraph.mem_incEdges_iff, MultiHypergraph.mem_incEdges_iff,
              swapNodeBetweenEdges_edges, hmem_inc]
            split_ifs <;> simp_all, MultiHypergraph.degree_def]
  · rw [show swapNodeBetweenEdges M e₁ e₂ u v = M from MultiHypergraph.ext rfl rfl (funext fun e ↦
      by rw [swapNodeBetweenEdges_inc_def, swapEdgeInc,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hval h)])]

/-- Layer-preserving vertex permutation shuffling: applies `π (e.ncard)` to each `e ∈ E(H)`. -/
noncomputable def layerPermute (H : Hypergraph V) (π : ℕ → Equiv.Perm V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := (fun e : Set V ↦ (π e.ncard) '' e) '' E(H)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `layerPermute`. -/
lemma layerPermute_def (H : Hypergraph V) (π : ℕ → Equiv.Perm V) :
    layerPermute H π = { vertexSet := Set.univ
                         edgeSet := (fun e : Set V ↦ (π e.ncard) '' e) '' E(H)
                         subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The vertex set of `layerPermute H π` is `Set.univ`. -/
@[simp] theorem layerPermute_vertexSet (H : Hypergraph V) (π : ℕ → Equiv.Perm V) :
    V(layerPermute H π) = Set.univ := rfl

/-- Membership characterization for `E(layerPermute H π)`. -/
@[simp, grind =] theorem mem_layerPermute_edgeSet_iff {H : Hypergraph V} {π : ℕ → Equiv.Perm V}
    {f : Set V} : f ∈ E(layerPermute H π) ↔ ∃ e ∈ E(H), (π e.ncard) '' e = f := Iff.rfl

/-- `layerPermute` preserves hyperedge cardinality. -/
theorem layerPermute_ncard (π : ℕ → Equiv.Perm V) {e : Set V} :
    ((π e.ncard) '' e).ncard = e.ncard := Set.ncard_image_of_injective e (π e.ncard).injective

/-- Each size-`r` layer of `layerPermute H π` is the `π r`-image of the size-`r` layer of `H`. -/
theorem layerPermute_layer_eq (H : Hypergraph V) (π : ℕ → Equiv.Perm V) (r : ℕ) :
    {f ∈ E(layerPermute H π) | f.ncard = r} =
      (fun e : Set V ↦ (π r) '' e) '' {e ∈ E(H) | e.ncard = r} := by
  ext f; simp only [Set.mem_ofPred_eq, mem_layerPermute_edgeSet_iff, Set.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨e, he, rfl⟩, hcard⟩; rw [layerPermute_ncard] at hcard
    exact ⟨e, ⟨he, hcard⟩, by rw [hcard]⟩
  · rintro ⟨e, ⟨he, hcard⟩, rfl⟩
    exact ⟨⟨e, he, by rw [hcard]⟩, (Set.ncard_image_of_injective e (π r).injective).trans hcard⟩

/-- Every size-`r` layer of `layerPermute H π` has the same cardinality as in `H`. -/
theorem layerPermute_ncard_layer_eq (H : Hypergraph V) (π : ℕ → Equiv.Perm V) (r : ℕ) :
    {f ∈ E(layerPermute H π) | f.ncard = r}.ncard = {e ∈ E(H) | e.ncard = r}.ncard := by
  rw [layerPermute_layer_eq]
  exact Set.ncard_image_of_injective _ (Set.image_injective.mpr (π r).injective)

private lemma mem_layerPermute_const_iff {H : Hypergraph V} (σ : Equiv.Perm V) (s : Set V) :
    σ '' s ∈ E(layerPermute H (fun _ ↦ σ)) ↔ s ∈ E(H) :=
  ⟨fun ⟨_, ht, hte⟩ ↦ (Set.image_injective.mpr σ.injective hte) ▸ ht, fun hs ↦ ⟨s, hs, rfl⟩⟩

/-- A global vertex permutation `fun _ ↦ σ` preserves `IsDownwardlyClosed`. -/
theorem layerPermute_const_isDownwardlyClosed_iff {H : Hypergraph V} (σ : Equiv.Perm V)
    {e : Set V} :
    IsDownwardlyClosed (layerPermute H (fun _ ↦ σ)) (σ '' e) ↔ IsDownwardlyClosed H e := by
  rw [isDownwardlyClosed_def, isDownwardlyClosed_def, mem_layerPermute_const_iff]
  refine and_congr_right fun _ ↦ ⟨fun h s hs hse ↦ (mem_layerPermute_const_iff σ s).mp
      (h (σ '' s) (hs.image σ) ((σ.injective.injOn.image_ssubset_image_iff
        (Set.subset_univ _) (Set.subset_univ _)).mpr hse)), fun h s hs hse ↦ ?_⟩
  have hpre : s = σ '' (σ.symm '' s) := by rw [Set.image_image]; simp
  rw [hpre, mem_layerPermute_const_iff]; exact h (σ.symm '' s) (hs.image σ.symm)
    ((σ.injective.injOn.image_ssubset_image_iff (Set.subset_univ _)
      (Set.subset_univ _)).mp (hpre ▸ hse))

/-- A global vertex permutation `fun _ ↦ σ` preserves `IsDownwardlyClosedAbove k`. -/
theorem layerPermute_const_isDownwardlyClosedAbove_iff (k : ℕ) {H : Hypergraph V}
    (σ : Equiv.Perm V) {e : Set V} :
    IsDownwardlyClosedAbove k (layerPermute H (fun _ ↦ σ)) (σ '' e) ↔
      IsDownwardlyClosedAbove k H e := by
  rw [isDownwardlyClosedAbove_def, isDownwardlyClosedAbove_def, mem_layerPermute_const_iff]
  refine and_congr_right fun _ ↦ ⟨fun h s hsf hsk hse ↦ (mem_layerPermute_const_iff σ s).mp
      (h (σ '' s) (hsf.image σ) (by rwa [Set.ncard_image_of_injective s σ.injective])
        (Set.image_mono hse)), fun h s hsf hsk hse ↦ ?_⟩
  have hpre : s = σ '' (σ.symm '' s) := by rw [Set.image_image]; simp
  rw [hpre, mem_layerPermute_const_iff]
  refine h (σ.symm '' s) (hsf.image σ.symm)
    (by rwa [Set.ncard_image_of_injective _ σ.symm.injective]) ?_
  rintro x ⟨z, hzs, hzx⟩; obtain ⟨y, hye, hyz⟩ := hse hzs
  rw [← hzx, ← hyz, Equiv.symm_apply_apply]; exact hye

/-- A global vertex permutation `fun _ ↦ σ` preserves `simplicialFraction`. -/
theorem layerPermute_const_simplicialFraction (H : Hypergraph V) (σ : Equiv.Perm V) :
    simplicialFraction (layerPermute H (fun _ ↦ σ)) = simplicialFraction H := by
  rw [simplicialFraction_def, simplicialFraction_def, show downwardlyClosedEdges
      (layerPermute H (fun _ ↦ σ)) = (fun e : Set V ↦ σ '' e) '' downwardlyClosedEdges H by
    ext f; simp only [mem_downwardlyClosedEdges_iff, Set.mem_image]
    refine ⟨fun hc ↦ ?_, by rintro ⟨e, hc, rfl⟩; exact
      (layerPermute_const_isDownwardlyClosed_iff σ).mpr hc⟩
    obtain ⟨e, _, hfe⟩ := mem_layerPermute_edgeSet_iff.mp hc.mem_edgeSet
    subst hfe; change IsDownwardlyClosed (layerPermute H (fun _ ↦ σ)) (σ '' e) at hc
    exact ⟨e, (layerPermute_const_isDownwardlyClosed_iff σ).mp hc, rfl⟩,
    Hypergraph.size_def, show E(layerPermute H (fun _ ↦ σ)) = (fun e : Set V ↦ σ '' e) '' E(H)
      from rfl, Hypergraph.size_def,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr σ.injective),
    Set.ncard_image_of_injective _ (Set.image_injective.mpr σ.injective)]

/-- A global vertex permutation `fun _ ↦ σ` preserves `restrictedSimplicialFraction k m`. -/
theorem layerPermute_const_restrictedSimplicialFraction (k m : ℕ) (H : Hypergraph V)
    (σ : Equiv.Perm V) : restrictedSimplicialFraction k m (layerPermute H (fun _ ↦ σ)) =
      restrictedSimplicialFraction k m H := by
  rw [restrictedSimplicialFraction_def, restrictedSimplicialFraction_def,
    show restrictedDownwardlyClosedEdges k m (layerPermute H (fun _ ↦ σ)) =
      (fun e : Set V ↦ σ '' e) '' restrictedDownwardlyClosedEdges k m H by
      ext f; simp only [mem_restrictedDownwardlyClosedEdges_iff, mem_layerPermute_edgeSet_iff,
        Set.mem_image]
      exact ⟨by rintro ⟨⟨e, he, rfl⟩, hc1, hc2⟩; exact ⟨e, ⟨he,
            by rwa [Set.ncard_image_of_injective e σ.injective] at hc1,
            (layerPermute_const_isDownwardlyClosedAbove_iff k σ).mp hc2⟩, rfl⟩,
        by rintro ⟨e, ⟨he, hc1, hc2⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩,
            by rwa [Set.ncard_image_of_injective e σ.injective],
            (layerPermute_const_isDownwardlyClosedAbove_iff k σ).mpr hc2⟩⟩,
    show restrictedEdges m (layerPermute H (fun _ ↦ σ)) =
      (fun e : Set V ↦ σ '' e) '' restrictedEdges m H by
      ext f; simp only [mem_restrictedEdges_iff, mem_layerPermute_edgeSet_iff, Set.mem_image]
      exact ⟨by rintro ⟨⟨e, he, rfl⟩, hc⟩; exact ⟨e, ⟨he,
            by rwa [Set.ncard_image_of_injective e σ.injective] at hc⟩, rfl⟩,
        by rintro ⟨e, ⟨he, hc⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩,
            by rwa [Set.ncard_image_of_injective e σ.injective]⟩⟩,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr σ.injective),
    Set.ncard_image_of_injective _ (Set.image_injective.mpr σ.injective)]

/-- A global vertex permutation `fun _ ↦ σ` preserves `landrySimplicialFraction`. -/
theorem layerPermute_const_landrySimplicialFraction (H : Hypergraph V) (σ : Equiv.Perm V) :
    landrySimplicialFraction (layerPermute H (fun _ ↦ σ)) = landrySimplicialFraction H :=
  layerPermute_const_restrictedSimplicialFraction 2 3 H σ

end NullModels

/-! ### Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Concrete 3-step `TimestampedHypergraph (Fin 5) 3` with `X = ![3, 1, 0]` and `Y = ![3, 3, 3]`:
`e_0 = {0, 1, 2}`, `e_1 = {0, 1, 3}`, `e_2 = {0, 2, 3}` (vertex `4` stays inactive). -/
def sampleEvolution : TimestampedHypergraph (Fin 5) 3 where
  edge | 0 => {0, 1, 2} | 1 => {0, 1, 3} | 2 => {0, 2, 3}
  nonempty_edge t := by fin_cases t <;> decide

/-- Active vertex set of `sampleEvolution.prefixMulti 3` is `{0, 1, 2, 3}`. -/
lemma sampleEvolution_verts : (sampleEvolution.prefixMulti 3).verts = {0, 1, 2, 3} := by
  ext v; rw [TimestampedHypergraph.mem_prefixMulti_verts_iff]; fin_cases v <;> decide

private lemma degree_eq_card_of_incEdges_eq_fin3 {V : Type*}
    {M : MultiHypergraph V (Fin 3)} {v : V} {S : Finset (Fin 3)}
    (hS : ∀ e : Fin 3, (e ∈ M.edges ∧ v ∈ M.inc e) ↔ e ∈ S) : M.degree v = #S := by
  rw [MultiHypergraph.degree_def,
    show M.incEdges v = S from Finset.ext fun e ↦ MultiHypergraph.mem_incEdges_iff.trans (hS e)]

/-- Verification of `backwardExtract`, `fittedRatio = 4 / 9`, and `nlpaProb` at `α = 1, 2`. -/
theorem sampleEvolution_spec :
    sampleEvolution.backwardExtract 0 = (3, 3) ∧ sampleEvolution.backwardExtract 1 = (1, 3) ∧
      sampleEvolution.backwardExtract 2 = (0, 3) ∧ sampleEvolution.fittedRatio = 4 / 9 ∧
      nlpaProb 1 (sampleEvolution.prefixMulti 3) 0 = 1 / 3 ∧
      nlpaProb 1 (sampleEvolution.prefixMulti 3) 1 = 2 / 9 ∧
      nlpaProb 1 (sampleEvolution.prefixMulti 3) 4 = 0 ∧
      nlpaProb 2 (sampleEvolution.prefixMulti 3) 0 = 3 / 7 ∧
      nlpaProb 2 (sampleEvolution.prefixMulti 3) 1 = 4 / 21 := by
  let M := sampleEvolution.prefixMulti 3
  have ⟨hd0, hd1, hd2, hd3⟩ :
      M.degree 0 = 3 ∧ M.degree 1 = 2 ∧ M.degree 2 = 2 ∧ M.degree 3 = 2 :=
    ⟨degree_eq_card_of_incEdges_eq_fin3 (S := Finset.univ) (fun e ↦ by fin_cases e <;> decide),
     degree_eq_card_of_incEdges_eq_fin3 (S := {0, 1}) (fun e ↦ by fin_cases e <;> decide),
     degree_eq_card_of_incEdges_eq_fin3 (S := {0, 2}) (fun e ↦ by fin_cases e <;> decide),
     degree_eq_card_of_incEdges_eq_fin3 (S := {1, 2}) (fun e ↦ by fin_cases e <;> decide)⟩
  have hb : ∀ t : Fin 3, sampleEvolution.backwardExtract t = (![3, 1, 0] t, 3) := fun t ↦
    Prod.ext (by rw [TimestampedHypergraph.backwardExtract_fst]; fin_cases t <;> decide)
      (by rw [TimestampedHypergraph.backwardExtract_snd]; fin_cases t <;> decide)
  have hsum_deg : ∀ f : ℕ → ℝ, ∑ v ∈ M.verts, f (M.degree v) = f 3 + f 2 + f 2 + f 2 := fun f ↦
    by rw [sampleEvolution_verts]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hd0, hd1, hd2, hd3]; ring
  refine ⟨hb 0, hb 1, hb 2, (by rw [TimestampedHypergraph.fittedRatio_def, Fin.sum_univ_three,
      Fin.sum_univ_three, hb 0, hb 1, hb 2]; norm_num),
    (by rw [nlpaProb_one, hd0, hsum_deg (fun d ↦ (d : ℝ))]; norm_num),
    (by rw [nlpaProb_one, hd1, hsum_deg (fun d ↦ (d : ℝ))]; norm_num),
    nlpaProb_eq_zero_of_notMem 1 M (by rw [sampleEvolution_verts]; decide),
    (by rw [nlpaProb_def, ite_eq_left_iff.mpr fun h ↦ absurd (by rw [sampleEvolution_verts]; decide
        : (0 : Fin 5) ∈ M.verts) h, hd0, nlpaTotalWeight_def,
      hsum_deg (fun d ↦ (d : ℝ) ^ (2 : ℝ))]; norm_num),
    (by rw [nlpaProb_def, ite_eq_left_iff.mpr fun h ↦ absurd (by rw [sampleEvolution_verts]; decide
        : (1 : Fin 5) ∈ M.verts) h, hd1, nlpaTotalWeight_def,
      hsum_deg (fun d ↦ (d : ℝ) ^ (2 : ℝ))]; norm_num)⟩

/-- Positivity of the total `2`-subset attachment weight on `sampleEvolution.prefixMulti 3`. -/
lemma sampleEvolution_htot : 0 < totalSubsetWeight 1 (sampleEvolution.prefixMulti 3) 2 :=
  sampleEvolution.totalSubsetWeight_pos_prefixMulti 1 3 (by rw [sampleEvolution_verts]; decide)

/-- Non-vacuity witness for `nlpaStepPMF` on `sampleEvolution.prefixMulti 3`. -/
theorem sampleEvolution_nlpaStepPMF_card :
    ∀ e ∈ (nlpaStepPMF 1 (sampleEvolution.prefixMulti 3) 2 ({4} : Finset (Fin 5))
      sampleEvolution_htot).support, e.card = 3 := fun _ he ↦
  nlpaStepPMF_card 1 _ 2 {4} _ (by rw [sampleEvolution_verts]; decide) he

/-- Concrete 3-step acyclic witness on `Fin 6` satisfying `X_t + 1 = Y_t` for `t > 0`. -/
def acyclicEvolution : TimestampedHypergraph (Fin 6) 3 where
  edge | 0 => {0, 1, 2} | 1 => {2, 3, 4} | 2 => {4, 5}
  nonempty_edge t := by fin_cases t <;> decide

/-- `acyclicEvolution` satisfies `X_t + 1 = Y_t` (`t > 0`) and is linear and Berge acyclic. -/
theorem acyclicEvolution_spec :
    (∀ t : Fin 3, 0 < t.val → acyclicEvolution.newNodeCount t + 1 = acyclicEvolution.edgeSize t) ∧
      acyclicEvolution.toHypergraph.IsLinear ∧ acyclicEvolution.toHypergraph.IsAcyclic :=
  let hstep : ∀ t : Fin 3, 0 < t.val → acyclicEvolution.newNodeCount t + 1 =
      acyclicEvolution.edgeSize t := fun t ht ↦ by
    fin_cases t <;> first | exact absurd ht (by decide) | decide
  ⟨hstep, acyclicEvolution.isLinear_toHypergraph_of_acyclicStep hstep,
    acyclicEvolution.isAcyclic_toHypergraph_of_acyclicStep hstep⟩

/-- Concrete 2-step `p = 1` boundary witness on `Fin 4`: `e_0 = {0, 1}`, `e_1 = {2, 3}`. -/
def boundaryEvolution : TimestampedHypergraph (Fin 4) 2 where
  edge | 0 => {0, 1} | 1 => {2, 3}
  nonempty_edge t := by fin_cases t <;> decide

/-- `boundaryEvolution` has `X_t = Y_t`, `fittedRatio = 1`, and concentrated degree `1`. -/
theorem boundaryEvolution_spec :
    (∀ t : Fin 2, boundaryEvolution.newNodeCount t = boundaryEvolution.edgeSize t) ∧
      boundaryEvolution.fittedRatio = 1 ∧
      empiricalDegreeDist (boundaryEvolution.prefixMulti 2) 1 = 1 ∧
      empiricalDegreeDist (boundaryEvolution.prefixMulti 2) 2 = 0 :=
  let hp1 : ∀ t : Fin 2, boundaryEvolution.newNodeCount t = boundaryEvolution.edgeSize t :=
    fun t ↦ by fin_cases t <;> decide
  ⟨hp1, boundaryEvolution.fittedRatio_eq_one_of_forall_newNodeCount_eq (by decide) hp1,
    boundaryEvolution.empiricalDegreeDist_one_of_forall_newNodeCount_eq (by decide) hp1,
    boundaryEvolution.empiricalDegreeDist_ne_one_of_forall_newNodeCount_eq hp1 (by decide)⟩

/-- Concrete degree-preserving edge swap on `sampleEvolution.prefixMulti 3`. -/
theorem swapWitness_spec :
    let M := sampleEvolution.prefixMulti 3
    let M' := swapNodeBetweenEdges M 0 2 1 3
    M'.inc 0 = {0, 2, 3} ∧ M'.inc 2 = {0, 1, 2} ∧ M'.inc 0 ≠ M.inc 0 ∧
      (∀ e : Fin 3, #(M'.inc e) = #(M.inc e)) ∧ (∀ x : Fin 5, M'.degree x = M.degree x) := by
  dsimp only
  have hval : IsValidEdgeSwap (sampleEvolution.prefixMulti 3) 0 2 1 3 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h0 : (swapNodeBetweenEdges (sampleEvolution.prefixMulti 3) 0 2 1 3).inc 0 = {0, 2, 3} := by
    rw [swapNodeBetweenEdges_inc_left hval]; decide
  refine ⟨h0, (by rw [swapNodeBetweenEdges_inc_right hval]; decide), (by rw [h0]; decide),
    swapNodeBetweenEdges_card _ 0 2 1 3, swapNodeBetweenEdges_degree _ 0 2 1 3⟩

/-- Concrete layer-preserving permutation witness on `Fin 4` changing `landrySimplicialFraction`
from `1` to `0` while preserving layer sizes. -/
theorem layerPermuteWitness_spec :
    let H := hypergraphOfFinsets (Fin 4) {{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}}
    let π : ℕ → Equiv.Perm (Fin 4) := fun n ↦ if n = 3 then Equiv.swap 2 3 else 1
    landrySimplicialFraction H = 1 ∧ landrySimplicialFraction (layerPermute H π) = 0 ∧
      {f ∈ E(layerPermute H π) | f.ncard = 2}.ncard = {e ∈ E(H) | e.ncard = 2}.ncard ∧
      {f ∈ E(layerPermute H π) | f.ncard = 3}.ncard = {e ∈ E(H) | e.ncard = 3}.ncard := by
  dsimp only
  let E₀ : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}}
  let E₁ : Finset (Finset (Fin 4)) := {{0, 1, 3}, {0, 1}, {0, 2}, {1, 2}}
  let H := hypergraphOfFinsets (Fin 4) E₀
  let π : ℕ → Equiv.Perm (Fin 4) := fun n ↦ if n = 3 then Equiv.swap 2 3 else 1
  have hswap : Equiv.swap (2 : Fin 4) 3 '' (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) =
      (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [← Finset.coe_image,
      show ({0, 1, 2} : Finset (Fin 4)).image (Equiv.swap 2 3) = {0, 1, 3} by decide]
  have hπ2 : ∀ {s : Finset (Fin 4)}, s.card = 2 →
      (π (s : Set (Fin 4)).ncard) '' (s : Set (Fin 4)) = (s : Set (Fin 4)) := fun hs ↦ by
    rw [Set.ncard_coe_finset, hs]; dsimp [π]; simp
  have hperm_eq : layerPermute H π = hypergraphOfFinsets (Fin 4) E₁ := by
    ext x; · simp
    · simp only [mem_layerPermute_edgeSet_iff, mem_edgeSet_hypergraphOfFinsets_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨e, ⟨s, hs, rfl⟩, rfl⟩; by_cases hs0 : s = {0, 1, 2}
        · subst hs0; exact ⟨{0, 1, 3}, by decide,
            by rw [Set.ncard_coe_finset]; dsimp [π]; exact hswap.symm⟩
        · have ⟨hs1, hc2⟩ := (by decide : ∀ s ∈ E₀, s ≠ {0, 1, 2} → s ∈ E₁ ∧ s.card = 2) s hs hs0
          exact ⟨s, hs1, (hπ2 hc2).symm⟩
      · rintro ⟨s, hs, rfl⟩; by_cases hs1 : s = {0, 1, 3}
        · subst hs1; exact ⟨({0, 1, 2} : Finset (Fin 4)), ⟨{0, 1, 2}, by decide, rfl⟩,
            by rw [Set.ncard_coe_finset]; dsimp [π]; exact hswap⟩
        · have ⟨hs0, hc2⟩ := (by decide : ∀ s ∈ E₁, s ≠ {0, 1, 3} → s ∈ E₀ ∧ s.card = 2) s hs hs1
          exact ⟨(s : Set (Fin 4)), ⟨s, hs0, rfl⟩, hπ2 hc2⟩
  refine ⟨(by rw [landrySimplicialFraction_hypergraphOfFinsets,
      show (E₀.filter fun s ↦ 3 ≤ s.card ∧ dpDownwardClosed 2 E₀ s = true).card = 1 by decide,
      show (E₀.filter fun s ↦ 3 ≤ s.card).card = 1 by decide]; norm_num),
    (by rw [hperm_eq, landrySimplicialFraction_hypergraphOfFinsets,
          show (E₁.filter fun s ↦ 3 ≤ s.card ∧ dpDownwardClosed 2 E₁ s = true).card = 0 by decide]
        norm_num),
    layerPermute_ncard_layer_eq H π 2, layerPermute_ncard_layer_eq H π 3⟩

end ConcreteWitnesses

end Papers.arxiv_2608_09788
