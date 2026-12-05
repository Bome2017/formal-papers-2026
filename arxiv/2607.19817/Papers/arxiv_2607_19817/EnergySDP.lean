module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Shivaramakrishna Pragada,
   "Energy and independence number", arXiv:2607.19817, https://arxiv.org/abs/2607.19817.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.LinearAlgebra.Matrix.SpectralPart
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Closed-Neighbourhood Deletion, Spectral Parts, and SDP Formulation of Graph Energy

This module formalizes the graph-theoretic and spectral preliminaries from Kumar and Pragada,
*Energy and independence number* (`arXiv:2607.19817`), under standard Lean axioms, building on the
canonical closed-neighbourhood and deletion carriers `SimpleGraph.closedNeighborSet`,
`SimpleGraph.closedNeighborFinset`, and `SimpleGraph.deleteClosedNeighborhood` from
`PaperLib.Combinatorics.Domination`:

1. Cardinality and independence-number bounds under closed-neighbourhood deletion `G - N[v]`.
2. Positive and negative adjacency-eigenvalue sum formulas for `G.energy`.
3. Additivity of graph energy across disjoint graph sums `G₁ ⊕g G₂`, deletion isomorphisms for
   `G₁ ⊕g G₂`, and splitting of disconnected graphs.
4. Spectral positive/negative parts `P, Q` (`A(G) = P - Q`) and `B = P + Q` of the real adjacency
   matrix, together with the primal semidefinite formulation of graph energy.

## Main declarations

- **Closed-neighbourhood deletion helpers**:
  `instDecidablePredMemClosedNeighborSet`, `one_add_degree_le_card`,
  `card_compl_closedNeighborFinset`, `card_notMem_closedNeighborSet`,
  `indepNum_deleteClosedNeighborhood_add_one_le`, `indepNum_deleteClosedNeighborhood_le_sub_one`.
- **Positive and negative eigenvalue sum formulas for graph energy**:
  `energy_eq_two_mul_sum_pos_adjEigenvalues`, `energy_eq_neg_two_mul_sum_neg_adjEigenvalues`.
- **Disjoint sums and disconnected-graph splitting**:
  `energy_sum`, `isoDeleteClosedNeighborhoodSumInl`, `energy_deleteClosedNeighborhood_sum_inl`,
  `isoDeleteClosedNeighborhoodSumInr`, `energy_deleteClosedNeighborhood_sum_inr`,
  `exists_iso_sum_of_not_connected`.
- **Spectral positive/negative parts and SDP formulation of graph energy**:
  `adjPosPart`, `adjPosPart_def`, `adjNegPart`, `adjNegPart_def`, `adjAbsMatrix`,
  `adjAbsMatrix_def`, `adjPosPart_posSemidef`, `adjNegPart_posSemidef`,
  `adjAbsMatrix_posSemidef`, `isSymm_adjPosPart`, `isSymm_adjNegPart`, `isSymm_adjAbsMatrix`,
  `adjPosPart_sub_adjNegPart`, `adjPosPart_mul_adjNegPart`, `adjNegPart_mul_adjPosPart`,
  `two_smul_adjPosPart`, `two_smul_adjNegPart`, `adjAbsMatrix_sq`,
  `adjAbsMatrix_mul_self_apply_self`, `adjPosPart_apply_self`, `adjNegPart_apply_self`,
  `adjPosPart_apply_self_eq_adjNegPart`, `adjPosPart_apply_of_notMem_closedNeighborSet`,
  `adjNegPart_apply_of_notMem_closedNeighborSet`,
  `adjPosPart_apply_eq_adjNegPart_of_notMem_closedNeighborSet`, `trace_adjPosPart_eq_half_energy`,
  `two_mul_trace_adjPosPart_eq_energy`, `energySDPSet`, `energySDPSet_def`,
  `mem_energySDPSet_iff`, `adjPosPart_mem_energySDPSet`, `energySDPSet_nonempty`,
  `energy_le_two_mul_trace_of_mem_energySDPSet`, `isLeast_two_mul_trace_energySDPSet`,
  `isLeast_trace_energySDPSet`, `energy_eq_two_mul_sInf_trace`.

## Source correspondence

Corresponds to `energy_independence.tex`:
- Section 1 (notation and eigenvalue sum formulas, lines 83–89) and Section 3 (independence
  number under closed-neighbourhood deletion, lines 263–265):
  `SimpleGraph.closedNeighborSet`, `SimpleGraph.closedNeighborFinset`,
  `SimpleGraph.deleteClosedNeighborhood`, `one_add_degree_le_card`,
  `card_notMem_closedNeighborSet`, `indepNum_deleteClosedNeighborhood_add_one_le`,
  `indepNum_deleteClosedNeighborhood_le_sub_one`, `energy_eq_two_mul_sum_pos_adjEigenvalues`,
  `energy_eq_neg_two_mul_sum_neg_adjEigenvalues`.
- Section 2, `\label{lemma:SDP_formulation}`:
  `energySDPSet`, `adjPosPart_mem_energySDPSet`, `energy_le_two_mul_trace_of_mem_energySDPSet`,
  `isLeast_two_mul_trace_energySDPSet`, `isLeast_trace_energySDPSet`,
  `energy_eq_two_mul_sInf_trace`.
- Section 2, disconnected reduction in `\label{lemma:deletion}` (lines 153–160):
  `SimpleGraph.adjMatrix_sum`, `SimpleGraph.card_edgeFinset_sum`, `energy_sum`,
  `isoDeleteClosedNeighborhoodSumInl`, `energy_deleteClosedNeighborhood_sum_inl`,
  `isoDeleteClosedNeighborhoodSumInr`, `energy_deleteClosedNeighborhood_sum_inr`,
  `exists_iso_sum_of_not_connected`.
- Section 2, spectral decomposition `A = P - Q`, `B = P + Q`, and
  `\label{eq:trace_P_energy}` (lines 162–174):
  `adjPosPart`, `adjNegPart`, `adjAbsMatrix`, `adjPosPart_sub_adjNegPart`,
  `adjPosPart_mul_adjNegPart`, `adjNegPart_mul_adjPosPart`, `two_smul_adjPosPart`,
  `two_smul_adjNegPart`, `adjAbsMatrix_sq`, `adjAbsMatrix_mul_self_apply_self`,
  `adjPosPart_apply_self`, `adjNegPart_apply_self`, `adjPosPart_apply_self_eq_adjNegPart`,
  `adjPosPart_apply_of_notMem_closedNeighborSet`, `adjNegPart_apply_of_notMem_closedNeighborSet`,
  `adjPosPart_apply_eq_adjNegPart_of_notMem_closedNeighborSet`, `trace_adjPosPart_eq_half_energy`,
  `two_mul_trace_adjPosPart_eq_energy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19817

open scoped Matrix

/-! ### 1. Closed-Neighbourhood Deletion and Independence Number -/

section NeighborhoodsAndDeletion

/-- Scoped decidability of membership in `G.closedNeighborSet v` under `[DecidableEq V]` and
`[DecidableRel G.Adj]`. -/
scoped instance instDecidablePredMemClosedNeighborSet {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    DecidablePred (· ∈ G.closedNeighborSet v) :=
  fun u ↦ decidable_of_iff' (u = v ∨ G.Adj v u) (G.mem_closedNeighborSet v u)

/-- For every vertex `v` in a finite simple graph `G`, `1 + deg(v) ≤ |V|`. -/
theorem one_add_degree_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : 1 + G.degree v ≤ Fintype.card V := by
  classical
  have hle : (G.closedNeighborFinset v).card ≤ Fintype.card V := Finset.card_le_univ _
  rwa [G.card_closedNeighborFinset v, add_comm] at hle

/-- The cardinality of the complement `(G.closedNeighborFinset v)ᶜ` equals `|V| - 1 - deg(v)`. -/
theorem card_compl_closedNeighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.closedNeighborFinset v)ᶜ.card = Fintype.card V - 1 - G.degree v := by
  rw [Finset.card_compl, G.card_closedNeighborFinset v]; omega

/-- The vertex count `Fintype.card {u : V // u ∉ G.closedNeighborSet v}` of
`G.deleteClosedNeighborhood v` equals `|V| - 1 - deg(v)`. -/
theorem card_notMem_closedNeighborSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Fintype.card {u : V // u ∉ G.closedNeighborSet v} = Fintype.card V - 1 - G.degree v := by
  have heq :
      (Finset.univ.filter fun u : V ↦ u ∉ G.closedNeighborSet v) =
        (G.closedNeighborFinset v)ᶜ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      G.mem_closedNeighborSet, G.mem_closedNeighborFinset]
  rw [Fintype.card_subtype, heq, card_compl_closedNeighborFinset]

/-- Adding `v` to a maximum independent set of `G.deleteClosedNeighborhood v` produces an
independent set of `G`, yielding `α(G - N[v]) + 1 ≤ α(G)`. -/
theorem indepNum_deleteClosedNeighborhood_add_one_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (v : V) : (G.deleteClosedNeighborhood v).indepNum + 1 ≤ G.indepNum := by
  classical
  obtain ⟨s, hs⟩ := (G.deleteClosedNeighborhood v).exists_isNIndepSet_indepNum
  let t : Finset V := insert v (s.map (Function.Embedding.subtype _))
  have hv_not_mem : v ∉ s.map (Function.Embedding.subtype _) := by
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
    exact fun u _ huv ↦ u.2 ((G.mem_closedNeighborSet v u.1).mpr (Or.inl huv))
  have ht_card : t.card = (G.deleteClosedNeighborhood v).indepNum + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_mem, Finset.card_map, hs.card_eq]
  have ht_indep : G.IsIndepSet (t : Set V) := by
    intro x hx y hy hxy
    simp only [t, Finset.coe_insert, Finset.coe_map, Function.Embedding.coe_subtype,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with hxv | ⟨u, hu, rfl⟩ <;> rcases hy with hyv | ⟨w, hw, rfl⟩
    · exact (hxy (hxv.trans hyv.symm)).elim
    · rw [hxv]
      exact fun hadj ↦ w.2 ((G.mem_closedNeighborSet v w.1).mpr (Or.inr hadj))
    · rw [hyv]
      exact fun hadj ↦ u.2 ((G.mem_closedNeighborSet v u.1).mpr (Or.inr hadj.symm))
    · exact hs.isIndepSet hu hw fun h ↦ hxy (congrArg Subtype.val h)
  exact ht_card ▸ ht_indep.card_le_indepNum

/-- Subtracting `1` on the right from `indepNum_deleteClosedNeighborhood_add_one_le` gives
`α(G - N[v]) ≤ α(G) - 1`. -/
theorem indepNum_deleteClosedNeighborhood_le_sub_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (v : V) : (G.deleteClosedNeighborhood v).indepNum ≤ G.indepNum - 1 := by
  have h := indepNum_deleteClosedNeighborhood_add_one_le G v; omega

end NeighborhoodsAndDeletion

/-! ### 2. Positive and Negative Eigenvalue Sum Formulas for Graph Energy -/

section EigenvalueSumFormulas

private lemma sum_abs_eq_two_mul_sum_pos {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (h0 : ∑ i : ι, f i = 0) :
    ∑ i : ι, |f i| = 2 * ∑ i ∈ Finset.univ.filter (fun i : ι ↦ 0 < f i), f i := by
  have hs1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < f i) (|f ·|)).symm
  have hs2 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < f i) f).symm
  have hp : (∑ i ∈ Finset.univ.filter (fun i : ι ↦ 0 < f i), |f i|) =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ 0 < f i), f i :=
    Finset.sum_congr rfl fun i hi ↦ abs_of_pos (Finset.mem_filter.mp hi).2
  have hn : (∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ 0 < f i), |f i|) =
      -∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ 0 < f i), f i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ abs_of_nonpos (not_lt.mp (Finset.mem_filter.mp hi).2)
  linarith

/-- Because `∑ i, λᵢ(G) = 0`, the graph energy equals twice the sum of the strictly positive
adjacency eigenvalues: `E(G) = 2 * ∑_{λᵢ(G) > 0} λᵢ(G)`. -/
theorem energy_eq_two_mul_sum_pos_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy =
      2 * ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i),
        G.adjEigenvalues i := by
  rw [G.energy_def]
  exact sum_abs_eq_two_mul_sum_pos G.adjEigenvalues G.sum_adjEigenvalues_eq_zero

/-- Because `∑ i, λᵢ(G) = 0`, the graph energy equals `-2` times the sum of the strictly negative
adjacency eigenvalues: `E(G) = -2 * ∑_{λᵢ(G) < 0} λᵢ(G)`. -/
theorem energy_eq_neg_two_mul_sum_neg_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy =
      -2 * ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i < 0),
        G.adjEigenvalues i := by
  have hneg : ∑ i : Fin (Fintype.card V), (-G.adjEigenvalues i) = 0 := by
    rw [Finset.sum_neg_distrib, G.sum_adjEigenvalues_eq_zero, neg_zero]
  have h := sum_abs_eq_two_mul_sum_pos (fun i ↦ -G.adjEigenvalues i) hneg
  simp only [abs_neg, Left.neg_pos_iff, Finset.sum_neg_distrib] at h
  rw [G.energy_def, h]; ring

end EigenvalueSumFormulas

/-! ### 3. Disjoint Sums `G₁ ⊕g G₂` and Disconnected Decomposition -/

section DisjointSum

/-- Graph energy is additive across a disjoint sum `G₁ ⊕g G₂`:
`E(G₁ ⊕g G₂) = E(G₁) + E(G₂)`. -/
theorem energy_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (G₁ ⊕g G₂).energy = G₁.energy + G₂.energy := by
  have hcp : ((G₁ ⊕g G₂).adjMatrix ℝ).charpoly =
      (G₁.adjMatrix ℝ).charpoly * (G₂.adjMatrix ℝ).charpoly := by
    convert G₁.charpoly_adjMatrix_sum G₂ ℝ
  rw [SimpleGraph.energy_eq_charpolyEnergy, G₁.energy_eq_charpolyEnergy,
    G₂.energy_eq_charpolyEnergy]
  convert Matrix.charpolyEnergy_eq_add_of_charpoly_eq_charpoly_mul
    (G₂.adjMatrix ℝ).charpoly_monic.ne_zero hcp |>.trans
    (by rw [← Matrix.charpolyEnergy_def])

/-- Deleting the closed neighbourhood of a left vertex `Sum.inl v` from `G₁ ⊕g G₂` is canonically
isomorphic to `G₁.deleteClosedNeighborhood v ⊕g G₂`. -/
def isoDeleteClosedNeighborhoodSumInl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v : V₁) :
    (G₁ ⊕g G₂).deleteClosedNeighborhood (Sum.inl v) ≃g G₁.deleteClosedNeighborhood v ⊕g G₂ where
  toFun
    | ⟨Sum.inl u, hu⟩ => Sum.inl ⟨u, fun h ↦ hu <| by
        rw [SimpleGraph.mem_closedNeighborSet] at h ⊢
        exact h.elim (fun heq ↦ Or.inl (congrArg Sum.inl heq))
          fun hadj ↦ Or.inr (by simpa using hadj)⟩
    | ⟨Sum.inr w, _⟩ => Sum.inr w
  invFun
    | Sum.inl ⟨u, hu⟩ => ⟨Sum.inl u, fun h ↦ hu <| by
        rw [SimpleGraph.mem_closedNeighborSet] at h ⊢
        exact h.elim (fun heq ↦ Or.inl (Sum.inl.inj heq)) fun hadj ↦ Or.inr (by simpa using hadj)⟩
    | Sum.inr w => ⟨Sum.inr w, fun h ↦ by simp [SimpleGraph.mem_closedNeighborSet] at h⟩
  left_inv := by rintro ⟨u | w, h⟩ <;> rfl
  right_inv := by rintro (⟨u, h⟩ | w) <;> rfl
  map_rel_iff' := by rintro ⟨u₁ | w₁, h₁⟩ ⟨u₂ | w₂, h₂⟩ <;> simp

/-- For `v : V₁`, `E((G₁ ⊕g G₂) - N[Sum.inl v]) = E(G₁ - N[v]) + E(G₂)`. -/
theorem energy_deleteClosedNeighborhood_sum_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (v : V₁) :
    ((G₁ ⊕g G₂).deleteClosedNeighborhood (Sum.inl v)).energy =
      (G₁.deleteClosedNeighborhood v).energy + G₂.energy := by
  have heq := (isoDeleteClosedNeighborhoodSumInl G₁ G₂ v).energy_eq
  convert heq.trans (energy_sum (G₁.deleteClosedNeighborhood v) G₂)

/-- Deleting the closed neighbourhood of a right vertex `Sum.inr w` from `G₁ ⊕g G₂` is canonically
isomorphic to `G₁ ⊕g G₂.deleteClosedNeighborhood w`. -/
def isoDeleteClosedNeighborhoodSumInr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (w : V₂) :
    (G₁ ⊕g G₂).deleteClosedNeighborhood (Sum.inr w) ≃g G₁ ⊕g G₂.deleteClosedNeighborhood w where
  toFun
    | ⟨Sum.inl u, _⟩ => Sum.inl u
    | ⟨Sum.inr u, hu⟩ => Sum.inr ⟨u, fun h ↦ hu <| by
        rw [SimpleGraph.mem_closedNeighborSet] at h ⊢
        exact h.elim (fun heq ↦ Or.inl (congrArg Sum.inr heq))
          fun hadj ↦ Or.inr (by simpa using hadj)⟩
  invFun
    | Sum.inl u => ⟨Sum.inl u, fun h ↦ by simp [SimpleGraph.mem_closedNeighborSet] at h⟩
    | Sum.inr ⟨u, hu⟩ => ⟨Sum.inr u, fun h ↦ hu <| by
        rw [SimpleGraph.mem_closedNeighborSet] at h ⊢
        exact h.elim (fun heq ↦ Or.inl (Sum.inr.inj heq)) fun hadj ↦ Or.inr (by simpa using hadj)⟩
  left_inv := by rintro ⟨u | u, h⟩ <;> rfl
  right_inv := by rintro (u | ⟨u, h⟩) <;> rfl
  map_rel_iff' := by rintro ⟨u₁ | u₁, h₁⟩ ⟨u₂ | u₂, h₂⟩ <;> simp

/-- For `w : V₂`, `E((G₁ ⊕g G₂) - N[Sum.inr w]) = E(G₁) + E(G₂ - N[w])`. -/
theorem energy_deleteClosedNeighborhood_sum_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (w : V₂) :
    ((G₁ ⊕g G₂).deleteClosedNeighborhood (Sum.inr w)).energy =
      G₁.energy + (G₂.deleteClosedNeighborhood w).energy := by
  have heq := (isoDeleteClosedNeighborhoodSumInr G₁ G₂ w).energy_eq
  convert heq.trans (energy_sum G₁ (G₂.deleteClosedNeighborhood w))

/-- Any disconnected finite simple graph on `2 ≤ |V|` vertices splits as a nontrivial disjoint sum
`G ≃g (G.induce U) ⊕g (G.induce Uᶜ)` with `0 < |U| < |V|`. -/
theorem exists_iso_sum_of_not_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) (hconn : ¬ G.Connected) :
    ∃ U : Set V, ∃ _ : DecidablePred (· ∈ U),
      0 < Fintype.card U ∧ Fintype.card U < Fintype.card V ∧
        Nonempty (G ≃g (G.induce U) ⊕g (G.induce Uᶜ)) := by
  classical
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnot_all : ∃ w₀ : V, ¬ G.Reachable v₀ w₀ := by
    by_contra hall; push Not at hall
    exact hconn (G.connected_iff_exists_forall_reachable.mpr ⟨v₀, hall⟩)
  obtain ⟨w₀, hw₀⟩ := hnot_all
  let U : Set V := {u : V | G.Reachable v₀ u}
  refine ⟨U, inferInstance, ?_, ?_, ?_⟩
  · have : Nonempty U := ⟨⟨v₀, SimpleGraph.Reachable.rfl⟩⟩
    exact Fintype.card_pos
  · have : Nonempty ↑Uᶜ := ⟨⟨w₀, hw₀⟩⟩
    have hc_pos : 0 < Fintype.card ↑Uᶜ := Fintype.card_pos
    have hsum : Fintype.card U + Fintype.card ↑Uᶜ = Fintype.card V := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.Set.sumCompl U)
    omega
  · refine ⟨{
      toEquiv := (Equiv.Set.sumCompl U).symm
      map_rel_iff' := fun {a b} ↦ by
        let e := (Equiv.Set.sumCompl U).symm
        change ((G.induce U) ⊕g (G.induce Uᶜ)).Adj (e a) (e b) ↔ G.Adj a b
        have ha : (Equiv.Set.sumCompl U) (e a) = a := Equiv.apply_symm_apply _ a
        have hb : (Equiv.Set.sumCompl U) (e b) = b := Equiv.apply_symm_apply _ b
        rcases h1 : e a with ⟨u₁, hu₁⟩ | ⟨w₁, hw₁⟩ <;>
          rcases h2 : e b with ⟨u₂, hu₂⟩ | ⟨w₂, hw₂⟩
        · rw [h1, Equiv.Set.sumCompl_apply_inl] at ha
          rw [h2, Equiv.Set.sumCompl_apply_inl] at hb; subst ha hb; simp
        · rw [h1, Equiv.Set.sumCompl_apply_inl] at ha
          rw [h2, Equiv.Set.sumCompl_apply_inr] at hb; subst ha hb
          simp only [SimpleGraph.sum_adj, false_iff]
          exact fun hadj ↦ hw₂ (hu₁.trans hadj.reachable)
        · rw [h1, Equiv.Set.sumCompl_apply_inr] at ha
          rw [h2, Equiv.Set.sumCompl_apply_inl] at hb; subst ha hb
          simp only [SimpleGraph.sum_adj, false_iff]
          exact fun hadj ↦ hw₁ (hu₂.trans hadj.symm.reachable)
        · rw [h1, Equiv.Set.sumCompl_apply_inr] at ha
          rw [h2, Equiv.Set.sumCompl_apply_inr] at hb; subst ha hb; simp }⟩

end DisjointSum

/-! ### 4. Spectral Positive/Negative Parts and SDP Formulation of Graph Energy -/

section SpectralPartsAndSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The positive spectral part `P` in the Jordan decomposition `A(G) = P - Q` of the real
adjacency matrix of `G`. -/
noncomputable def adjPosPart (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.isHermitian_adjMatrix_real.posPart

/-- Definitional expansion of `adjPosPart`. -/
theorem adjPosPart_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjPosPart G = G.isHermitian_adjMatrix_real.posPart := by rfl

/-- The negative spectral part `Q` in the Jordan decomposition `A(G) = P - Q` of the real
adjacency matrix of `G`. -/
noncomputable def adjNegPart (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.isHermitian_adjMatrix_real.negPart

/-- Definitional expansion of `adjNegPart`. -/
theorem adjNegPart_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjNegPart G = G.isHermitian_adjMatrix_real.negPart := by rfl

/-- The spectral absolute-value matrix `B = P + Q` of the real adjacency matrix of `G`. -/
noncomputable def adjAbsMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  adjPosPart G + adjNegPart G

/-- Definitional expansion of `adjAbsMatrix`. -/
theorem adjAbsMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjAbsMatrix G = adjPosPart G + adjNegPart G := by rfl

/-- `adjPosPart G` is positive semidefinite. -/
theorem adjPosPart_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjPosPart G).PosSemidef := by
  rw [adjPosPart_def]; exact G.isHermitian_adjMatrix_real.posPart_posSemidef

/-- `adjNegPart G` is positive semidefinite. -/
theorem adjNegPart_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjNegPart G).PosSemidef := by
  rw [adjNegPart_def]; exact G.isHermitian_adjMatrix_real.negPart_posSemidef

/-- `adjAbsMatrix G` is positive semidefinite. -/
theorem adjAbsMatrix_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjAbsMatrix G).PosSemidef := by
  rw [adjAbsMatrix_def]; exact (adjPosPart_posSemidef G).add (adjNegPart_posSemidef G)

/-- `adjPosPart G` is symmetric. -/
theorem isSymm_adjPosPart (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjPosPart G).IsSymm := by
  rw [adjPosPart_def]; exact G.isHermitian_adjMatrix_real.posPart_transpose

/-- `adjNegPart G` is symmetric. -/
theorem isSymm_adjNegPart (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjNegPart G).IsSymm := by
  rw [adjNegPart_def]; exact G.isHermitian_adjMatrix_real.negPart_transpose

/-- `adjAbsMatrix G` is symmetric. -/
theorem isSymm_adjAbsMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjAbsMatrix G).IsSymm := by
  rw [adjAbsMatrix_def]; exact (isSymm_adjPosPart G).add (isSymm_adjNegPart G)

/-- Spectral Jordan decomposition of the real adjacency matrix: `P - Q = A(G)`. -/
theorem adjPosPart_sub_adjNegPart (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjPosPart G - adjNegPart G = G.adjMatrix ℝ := by
  rw [adjPosPart_def, adjNegPart_def]; exact G.isHermitian_adjMatrix_real.posPart_sub_negPart

/-- Orthogonality of positive and negative spectral parts: `P * Q = 0`. -/
@[simp]
theorem adjPosPart_mul_adjNegPart (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjPosPart G * adjNegPart G = 0 := by
  rw [adjPosPart_def, adjNegPart_def]; exact G.isHermitian_adjMatrix_real.posPart_mul_negPart

/-- Orthogonality of negative and positive spectral parts: `Q * P = 0`. -/
@[simp]
theorem adjNegPart_mul_adjPosPart (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjNegPart G * adjPosPart G = 0 := by
  rw [adjPosPart_def, adjNegPart_def]; exact G.isHermitian_adjMatrix_real.negPart_mul_posPart

/-- Expressing `2 • P` as `B + A(G)`. -/
theorem two_smul_adjPosPart (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 : ℝ) • adjPosPart G = adjAbsMatrix G + G.adjMatrix ℝ := by
  rw [adjAbsMatrix_def, ← adjPosPart_sub_adjNegPart G]; ext u v
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- Expressing `2 • Q` as `B - A(G)`. -/
theorem two_smul_adjNegPart (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 : ℝ) • adjNegPart G = adjAbsMatrix G - G.adjMatrix ℝ := by
  rw [adjAbsMatrix_def, ← adjPosPart_sub_adjNegPart G]; ext u v
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- Because `P * Q = Q * P = 0`, the square of `B = P + Q` equals the square of `A(G) = P - Q`. -/
theorem adjAbsMatrix_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjAbsMatrix G * adjAbsMatrix G = G.adjMatrix ℝ * G.adjMatrix ℝ := by
  rw [adjAbsMatrix_def, ← adjPosPart_sub_adjNegPart G, add_mul, mul_add, mul_add,
    sub_mul, mul_sub, mul_sub, adjPosPart_mul_adjNegPart, adjNegPart_mul_adjPosPart]; simp

/-- Diagonal entries of `B * B` equal the vertex degrees: `(B * B) v v = deg(v)`. -/
theorem adjAbsMatrix_mul_self_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (adjAbsMatrix G * adjAbsMatrix G) v v = (G.degree v : ℝ) := by
  rw [adjAbsMatrix_sq, G.adjMatrix_mul_self_apply_self]

/-- Because `A(G)` has zero diagonal, `P v v = (1 / 2) * B v v` for every vertex `v`. -/
theorem adjPosPart_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    adjPosPart G v v = (1 / 2 : ℝ) * adjAbsMatrix G v v := by
  have h := congr_fun (congr_fun (two_smul_adjPosPart G) v) v
  simp only [Matrix.smul_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
    G.loopless.irrefl v, ↓reduceIte, add_zero, smul_eq_mul] at h; linarith

/-- Because `A(G)` has zero diagonal, `Q v v = (1 / 2) * B v v` for every vertex `v`. -/
theorem adjNegPart_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    adjNegPart G v v = (1 / 2 : ℝ) * adjAbsMatrix G v v := by
  have h := congr_fun (congr_fun (two_smul_adjNegPart G) v) v
  simp only [Matrix.smul_apply, Matrix.sub_apply, SimpleGraph.adjMatrix_apply,
    G.loopless.irrefl v, ↓reduceIte, sub_zero, smul_eq_mul] at h; linarith

/-- For every vertex `v`, `P v v = Q v v`. -/
theorem adjPosPart_apply_self_eq_adjNegPart (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    adjPosPart G v v = adjNegPart G v v := by
  rw [adjPosPart_apply_self, adjNegPart_apply_self]

/-- Whenever `u ∉ G.closedNeighborSet v`, `P u v = (1 / 2) * B u v`. -/
theorem adjPosPart_apply_of_notMem_closedNeighborSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hu : u ∉ G.closedNeighborSet v) :
    adjPosPart G u v = (1 / 2 : ℝ) * adjAbsMatrix G u v := by
  have hna : ¬ G.Adj u v := fun hadj ↦
    hu ((G.mem_closedNeighborSet v u).mpr (Or.inr hadj.symm))
  have h := congr_fun (congr_fun (two_smul_adjPosPart G) u) v
  simp only [Matrix.smul_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply, hna,
    ↓reduceIte, add_zero, smul_eq_mul] at h; linarith

/-- Whenever `u ∉ G.closedNeighborSet v`, `Q u v = (1 / 2) * B u v`. -/
theorem adjNegPart_apply_of_notMem_closedNeighborSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hu : u ∉ G.closedNeighborSet v) :
    adjNegPart G u v = (1 / 2 : ℝ) * adjAbsMatrix G u v := by
  have hna : ¬ G.Adj u v := fun hadj ↦
    hu ((G.mem_closedNeighborSet v u).mpr (Or.inr hadj.symm))
  have h := congr_fun (congr_fun (two_smul_adjNegPart G) u) v
  simp only [Matrix.smul_apply, Matrix.sub_apply, SimpleGraph.adjMatrix_apply, hna,
    ↓reduceIte, sub_zero, smul_eq_mul] at h; linarith

/-- For every `u ∉ G.closedNeighborSet v`, `P u v = Q u v`. -/
theorem adjPosPart_apply_eq_adjNegPart_of_notMem_closedNeighborSet (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hu : u ∉ G.closedNeighborSet v) :
    adjPosPart G u v = adjNegPart G u v := by
  rw [adjPosPart_apply_of_notMem_closedNeighborSet G hu,
    adjNegPart_apply_of_notMem_closedNeighborSet G hu]

/-- The trace of `adjPosPart G` equals half the graph energy: `tr(P) = E(G) / 2`. -/
theorem trace_adjPosPart_eq_half_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjPosPart G).trace = G.energy / 2 := by
  let hA := G.isHermitian_adjMatrix_real
  rw [adjPosPart_def, hA.posPart_def, hA.trace_cfc]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hE : G.energy = ∑ v : V, |hA.eigenvalues v| := by
    rw [G.energy_def]
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ by rw [G.adjEigenvalues_def, hA.eigenvalues_apply_equivOfCardEq]
  have htr : ∑ v : V, hA.eigenvalues v = 0 := by
    simpa [G.trace_adjMatrix ℝ] using hA.trace_eq_sum_eigenvalues.symm
  have hmax : ∀ x : ℝ, max x 0 = (|x| + x) / 2 := fun x ↦ by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, abs_of_nonpos hx]; ring
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  simp_rw [hmax, ← Finset.sum_div, Finset.sum_add_distrib, ← hE, htr, add_zero]

/-- Twice the trace of `adjPosPart G` equals `G.energy`. -/
theorem two_mul_trace_adjPosPart_eq_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (adjPosPart G).trace = G.energy := by
  rw [trace_adjPosPart_eq_half_energy]; ring

end SpectralPartsAndSDP

/-! ### 5. Semidefinite Formulation of Graph Energy -/

section EnergySDP

/-- The feasible set `{M : Matrix V V ℝ | M ⪰ 0 ∧ M - A(G) ⪰ 0}` of the primal semidefinite
program for half the graph energy. -/
def energySDPSet {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : Set (Matrix V V ℝ) :=
  {M : Matrix V V ℝ | M.PosSemidef ∧ (M - G.adjMatrix ℝ).PosSemidef}

/-- Definitional expansion of `energySDPSet`. -/
theorem energySDPSet_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    energySDPSet G = {M : Matrix V V ℝ | M.PosSemidef ∧ (M - G.adjMatrix ℝ).PosSemidef} := by
  rfl

/-- Membership characterization for `energySDPSet`. -/
@[simp, grind =]
theorem mem_energySDPSet_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Matrix V V ℝ} :
    M ∈ energySDPSet G ↔ M.PosSemidef ∧ (M - G.adjMatrix ℝ).PosSemidef := by
  rw [energySDPSet_def]; exact Iff.rfl

/-- The SDP feasible set `energySDPSet G` is nonempty for every finite simple graph `G`. -/
theorem energySDPSet_nonempty {V : Type*} [Finite V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (energySDPSet G).Nonempty := by
  classical
  have := Fintype.ofFinite V
  refine ⟨adjPosPart G, adjPosPart_posSemidef G, ?_⟩
  rw [show adjPosPart G - G.adjMatrix ℝ = adjNegPart G by
    rw [← adjPosPart_sub_adjNegPart G, sub_sub_cancel]]
  exact adjNegPart_posSemidef G

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The positive spectral part `adjPosPart G` is feasible for `energySDPSet G`, since `P ⪰ 0` and
`P - A(G) = Q ⪰ 0`. -/
theorem adjPosPart_mem_energySDPSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjPosPart G ∈ energySDPSet G := by
  refine ⟨adjPosPart_posSemidef G, ?_⟩
  rw [show adjPosPart G - G.adjMatrix ℝ = adjNegPart G by
    rw [← adjPosPart_sub_adjNegPart G, sub_sub_cancel]]
  exact adjNegPart_posSemidef G

/-- Weak and strong SDP lower bound: for every `M ∈ energySDPSet G`, `G.energy ≤ 2 * M.trace`. -/
theorem energy_le_two_mul_trace_of_mem_energySDPSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Matrix V V ℝ} (hM : M ∈ energySDPSet G) : G.energy ≤ 2 * M.trace := by
  rcases hM with ⟨hM₀, hMA⟩
  obtain ⟨X, hX₀, hX₁, hX_eq⟩ := G.exists_posSemidef_le_one_trace_adjMatrix_mul_eq_energy_div_two
  have h1 : 0 ≤ (M * (1 - X)).trace := Matrix.trace_mul_nonneg_of_posSemidef hM₀ hX₁
  have h2 : 0 ≤ ((M - G.adjMatrix ℝ) * X).trace := Matrix.trace_mul_nonneg_of_posSemidef hMA hX₀
  have hid : M.trace - (G.adjMatrix ℝ * X).trace =
      (M * (1 - X)).trace + ((M - G.adjMatrix ℝ) * X).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]; ring
  linarith

/-- Semidefinite formulation of graph energy: `G.energy` is the minimum of `2 * tr(M)` over
`M ∈ energySDPSet G`, attained at `M = adjPosPart G`. -/
theorem isLeast_two_mul_trace_energySDPSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast ((fun M : Matrix V V ℝ ↦ 2 * M.trace) '' energySDPSet G) G.energy := by
  refine ⟨⟨adjPosPart G, adjPosPart_mem_energySDPSet G, two_mul_trace_adjPosPart_eq_energy G⟩, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact energy_le_two_mul_trace_of_mem_energySDPSet G hM

/-- Half-energy SDP minimization: `G.energy / 2` is the minimum of `tr(M)` over
`M ∈ energySDPSet G`, attained at `M = adjPosPart G`. -/
theorem isLeast_trace_energySDPSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast (Matrix.trace '' energySDPSet G) (G.energy / 2) := by
  refine ⟨⟨adjPosPart G, adjPosPart_mem_energySDPSet G, trace_adjPosPart_eq_half_energy G⟩, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  linarith [energy_le_two_mul_trace_of_mem_energySDPSet G hM]

/-- Infimum form of the semidefinite formulation of graph energy:
`G.energy = 2 * sInf (Matrix.trace '' energySDPSet G)`. -/
theorem energy_eq_two_mul_sInf_trace (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy = 2 * sInf (Matrix.trace '' energySDPSet G) := by
  rw [(isLeast_trace_energySDPSet G).csInf_eq]; ring

end EnergySDP

end Papers.arxiv_2607_19817
