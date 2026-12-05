module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_24740.Defs
public import Papers.arxiv_2608_24740.TriadPartitions
public import TauCeti.Combinatorics.Hypergraph.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2608_24740.BipartiteRegularity

/-!
# Crowded Triads Bound (`arXiv:2608.24740v1`)

This module formalizes the crowded-triads upper bound for $K_{1,2,2}$-free `3`-uniform hypergraphs
equipped with a $(\tau, t, \ell, \varepsilon)$-equitable partition from Basu--Reiher--Rödl--Schacht
(`arXiv:2608.24740v1`, `sparse-removal.tex`), proved under standard
Lean axioms.

## Main declarations

- `sum_supportedEdgeCount_crowded_slice_le`: upper bound $2 m^2 \sqrt{n} / (C \ell)$ on the total
  number of supported hyperedges across all crowded triads sharing a fixed left pair graph
  $P^{ij}_\alpha$ ($i \ne j$).
- `crowded_triads`: global upper bound $(2 / C) p n^3$ on the sum of supported hyperedge counts
  over all crowded quintuples in $\mathfrak{Q}_{\mathrm{cr}}(C, p)$.
- `card_biUnion_crowdedQuintuples_le`: corollary bounding the cardinality of the union of
  hyperedges supported by crowded triads by $(2 / C) p n^3$.

## Source correspondence

- Section 2 (`sparse-removal.tex`, lines 583–597, Proposition 2.4):
  `crowded_triads`, `card_biUnion_crowdedQuintuples_le`.
- Section 3 (`sparse-removal.tex`, lines 845–1042, Figure `\label{fig:paircount}`):
  `sum_supportedEdgeCount_crowded_slice_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset
open TauCeti (UniformHypergraph)

/-! ### 1. Auxiliary Combinatorial and Regularity Estimates -/

section PrivateHelpers

private lemma two_mul_choose_two_cast (d : ℕ) :
    2 * (d.choose 2 : ℝ) = (d : ℝ) ^ 2 - (d : ℝ) := by
  cases d with
  | zero => simp
  | succ m =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hdiv : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    have hmul : (2 : ℝ) * ((((m + 1) * m) / 2 : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdiv
    rw [hmul]
    push_cast
    ring

private lemma distinct_of_triple_edge {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {a b c : V} (he : ({a, b, c} : Finset V) ∈ H.edges) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hcard := H.edge_card _ he
  refine ⟨?_, ?_, ?_⟩ <;> intro hEq <;> subst hEq
  · have hle : #({a, a, c} : Finset V) ≤ 2 := by
      have hs : ({a, a, c} : Finset V) = {a, c} := by
        ext u; simp only [mem_insert, mem_singleton]; tauto
      rw [hs]; exact card_le_two
    omega
  · have hle : #({a, b, a} : Finset V) ≤ 2 := by
      have hs : ({a, b, a} : Finset V) = {a, b} := by
        ext u; simp only [mem_insert, mem_singleton]; tauto
      rw [hs]; exact card_le_two
    omega
  · have hle : #({a, b, b} : Finset V) ≤ 2 := by
      have hs : ({a, b, b} : Finset V) = {a, b} := by
        ext u; simp only [mem_insert, mem_singleton]; tauto
      rw [hs]; exact card_le_two
    omega

private lemma sum_choose_two_inter_pairNeighborhood_le {V : Type*} [Finite V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H) (v : V) (A B : Finset V) :
    ∑ y ∈ B, (#(A ∩ pairNeighborhood H v y)).choose 2 ≤ (#A).choose 2 := by
  let _ := Fintype.ofFinite V
  have hlink := (k122_free_iff_forall_vertexLink_c4_free H).mp hfree v
  have hcn := SimpleGraph.free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hlink
  let D : V → Finset V := fun y ↦ A ∩ pairNeighborhood H v y
  have hlhs : ∀ y ∈ B, (#(D y)).choose 2 = #((A.powersetCard 2).filter (· ⊆ D y)) := by
    intro y _
    rw [← card_powersetCard 2 (D y)]
    congr 1
    ext s
    simp only [mem_powersetCard, mem_filter]
    exact ⟨fun ⟨hsD, hc⟩ ↦ ⟨⟨hsD.trans inter_subset_left, hc⟩, hsD⟩,
      fun ⟨⟨_, hc⟩, hsD⟩ ↦ ⟨hsD, hc⟩⟩
  rw [sum_congr rfl hlhs]
  simp_rw [card_filter]
  rw [sum_comm, ← card_powersetCard 2 A, card_eq_sum_ones]
  refine sum_le_sum fun s hs ↦ ?_
  rw [← card_filter]
  rcases card_eq_two.mp (mem_powersetCard.mp hs).2 with ⟨x₁, x₂, hx₁₂, rfl⟩
  refine card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have hsub₁ := (mem_filter.mp hy₁).2
  have hsub₂ := (mem_filter.mp hy₂).2
  have he₁₁ : ({v, y₁, x₁} : Finset V) ∈ H.edges :=
    mem_pairNeighborhood_iff.mp ((mem_inter.mp (hsub₁ (mem_insert_self x₁ {x₂}))).2)
  have he₁₂ : ({v, y₁, x₂} : Finset V) ∈ H.edges :=
    mem_pairNeighborhood_iff.mp
      ((mem_inter.mp (hsub₁ (mem_insert_of_mem (mem_singleton_self x₂)))).2)
  have he₂₁ : ({v, y₂, x₁} : Finset V) ∈ H.edges :=
    mem_pairNeighborhood_iff.mp ((mem_inter.mp (hsub₂ (mem_insert_self x₁ {x₂}))).2)
  have he₂₂ : ({v, y₂, x₂} : Finset V) ∈ H.edges :=
    mem_pairNeighborhood_iff.mp
      ((mem_inter.mp (hsub₂ (mem_insert_of_mem (mem_singleton_self x₂)))).2)
  obtain ⟨hvy₁, hvx₁, hy₁x₁⟩ := distinct_of_triple_edge he₁₁
  obtain ⟨_, hvx₂, hy₁x₂⟩ := distinct_of_triple_edge he₁₂
  obtain ⟨hvy₂, _, hy₂x₁⟩ := distinct_of_triple_edge he₂₁
  obtain ⟨_, _, hy₂x₂⟩ := distinct_of_triple_edge he₂₂
  let u₁ : {w : V // w ≠ v} := ⟨x₁, hvx₁.symm⟩
  let u₂ : {w : V // w ≠ v} := ⟨x₂, hvx₂.symm⟩
  let w₁ : {w : V // w ≠ v} := ⟨y₁, hvy₁.symm⟩
  let w₂ : {w : V // w ≠ v} := ⟨y₂, hvy₂.symm⟩
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hx₁₂ (congrArg Subtype.val h)
  have hswap : ∀ a b : V, ({v, a, b} : Finset V) = {v, b, a} := by
    intro a b; ext z; simp only [mem_insert, mem_singleton]; tauto
  have hw₁_mem : w₁ ∈ (vertexLink H v).neighborFinset u₁ ∩ (vertexLink H v).neighborFinset u₂ := by
    rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      vertexLink_adj, vertexLink_adj]
    exact ⟨⟨fun h ↦ hy₁x₁ (congrArg Subtype.val h).symm, hswap x₁ y₁ ▸ he₁₁⟩,
      ⟨fun h ↦ hy₁x₂ (congrArg Subtype.val h).symm, hswap x₂ y₁ ▸ he₁₂⟩⟩
  have hw₂_mem : w₂ ∈ (vertexLink H v).neighborFinset u₁ ∩ (vertexLink H v).neighborFinset u₂ := by
    rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      vertexLink_adj, vertexLink_adj]
    exact ⟨⟨fun h ↦ hy₂x₁ (congrArg Subtype.val h).symm, hswap x₁ y₂ ▸ he₂₁⟩,
      ⟨fun h ↦ hy₂x₂ (congrArg Subtype.val h).symm, hswap x₂ y₂ ▸ he₂₂⟩⟩
  exact congrArg Subtype.val (card_le_one.mp (hcn hu₁₂) w₁ hw₁_mem w₂ hw₂_mem)

private lemma part_card_ge_mul_sqrt {V : Type*} [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ) (hτ : τ ≤ 1 / 4)
    (hn : (32 * ℓ * t) ^ 2 ≤ Fintype.card V)
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) (i : Fin t) :
    24 * (ℓ : ℝ) * Real.sqrt (Fintype.card V : ℝ) ≤ (#(P.part i) : ℝ) ∧
      0 < Fintype.card V := by
  set n := Fintype.card V
  have hn_pos : 0 < n := by
    have hbase : 1 ≤ 32 * ℓ * t := by nlinarith
    have hsq : 1 ≤ (32 * ℓ * t) ^ 2 := by nlinarith
    omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpart := hP.one_sub_tau_mul_card_le i
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h34 : (3 / 4 : ℝ) * (n : ℝ) ≤ (t : ℝ) * (#(P.part i) : ℝ) := by
    nlinarith
  have hn_cast : ((32 : ℝ) * (ℓ : ℝ) * (t : ℝ)) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hsqrt_ge : 32 * (ℓ : ℝ) * (t : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 32 * (ℓ : ℝ) * (t : ℝ))]
    exact Real.sqrt_le_sqrt hn_cast
  have hmul_sqrt : 32 * (ℓ : ℝ) * (t : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    calc
      32 * (ℓ : ℝ) * (t : ℝ) * Real.sqrt (n : ℝ)
        ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_nn
  have htm : (t : ℝ) * (24 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) ≤ (t : ℝ) * (#(P.part i) : ℝ) := by
    linarith
  exact ⟨le_of_mul_le_mul_left htm ht_pos, hn_pos⟩

private lemma lower_bound_supportedEdgeCount_of_crowded {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {C ε τ p : ℝ} (hC : 1 ≤ C) (hℓ : 1 ≤ ℓ)
    (hε : ε ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹)
    (hp : p = (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2))
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    (hP : IsEquitablePartition τ ε P) {i j k : Fin t} {α β : Fin ℓ}
    (hq : (i, j, k, α, β) ∈ crowdedQuintuples H P C p) :
    3 * (#(P.part i) : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 2) *
        (C / Real.sqrt (Fintype.card V : ℝ)) ≤
      (supportedEdgeCount H (P.triadOf i j k α β) : ℝ) := by
  rcases mk_mem_crowdedQuintuples_iff.mp hq with ⟨hij, _, hjk, hdens⟩
  rcases isEquitablePartition_iff.mp hP with ⟨hp_part, hε_pos, hreg⟩
  have hpart_eq := (isPairPartition_iff.mp hp_part).2.2.2.2.2.2.2.1
  set m : ℝ := (#(P.part i) : ℝ)
  have hj_eq : (#(P.part j) : ℝ) = m := congrArg (Nat.cast : ℕ → ℝ) (hpart_eq j i)
  have hk_eq : (#(P.part k) : ℝ) = m := congrArg (Nat.cast : ℕ → ℝ) (hpart_eq k i)
  have hℓ_one : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hL : IsBipartiteRegular (P.triadOf i j k α β).leftGraph
      (P.triadOf i j k α β).X (P.triadOf i j k α β).Y ε (1 / (ℓ : ℝ)) := by
    rw [VertexPairPartition.triadOf_leftGraph, VertexPairPartition.triadOf_X,
      VertexPairPartition.triadOf_Y]
    exact hreg i j hij α
  have hR : IsBipartiteRegular (P.triadOf i j k α β).rightGraph
      (P.triadOf i j k α β).Y (P.triadOf i j k α β).Z ε (1 / (ℓ : ℝ)) := by
    rw [VertexPairPartition.triadOf_rightGraph, VertexPairPartition.triadOf_Y,
      VertexPairPartition.triadOf_Z]
    exact hreg j k hjk β
  have htriad_ge := card_triadPaths_ge_of_regular hℓ hL hR
  simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
    VertexPairPartition.triadOf_Z, hj_eq, hk_eq] at htriad_ge
  have hcoeff : 3 / (4 * (ℓ : ℝ) ^ 2) ≤ 1 / (ℓ : ℝ) ^ 2 - 2 * ε / (ℓ : ℝ) := by
    have hdiv_le : 2 * ε / (ℓ : ℝ) ≤ 2 * ε := div_le_self (by positivity) hℓ_one
    have h2ε : 2 * ε ≤ 1 / (4 * (ℓ : ℝ) ^ 2) := by
      have h1 : 2 * ε ≤ 2 * (8 * (ℓ : ℝ) ^ 2)⁻¹ := by linarith
      have h2 : (2 : ℝ) * (8 * (ℓ : ℝ) ^ 2)⁻¹ = 1 / (4 * (ℓ : ℝ) ^ 2) := by ring
      linarith
    have h3 : (1 : ℝ) / (ℓ : ℝ) ^ 2 - 1 / (4 * (ℓ : ℝ) ^ 2) = 3 / (4 * (ℓ : ℝ) ^ 2) := by ring
    linarith
  have hm_nn : 0 ≤ m * m * m := by positivity
  have hpaths_ge :
      3 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2) ≤ (#(triadPaths (P.triadOf i j k α β)) : ℝ) := by
    calc
      3 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2)
        = (3 / (4 * (ℓ : ℝ) ^ 2)) * (m * m * m) := by ring
      _ ≤ (1 / (ℓ : ℝ) ^ 2 - 2 * ε / (ℓ : ℝ)) * (m * m * m) :=
          mul_le_mul_of_nonneg_right hcoeff hm_nn
      _ ≤ (#(triadPaths (P.triadOf i j k α β)) : ℝ) := htriad_ge
  have hp_sqrt : p = (Real.sqrt (Fintype.card V : ℝ))⁻¹ := by
    rw [hp, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
  have hCp_nn : 0 ≤ C * p := by
    rw [hp_sqrt]
    positivity
  rw [triadDensity_def] at hdens
  by_cases hpath0 : #(triadPaths (P.triadOf i j k α β)) = 0
  · simp only [hpath0, Nat.cast_zero, div_zero] at hpaths_ge hdens
    have hm3_zero : 3 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2) = 0 :=
      le_antisymm hpaths_ge (by positivity)
    rw [hm3_zero, zero_mul]
    positivity
  · have hpath_pos : (0 : ℝ) < (#(triadPaths (P.triadOf i j k α β)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpath0)
    have hsupp_ge :
        C * p * (#(triadPaths (P.triadOf i j k α β)) : ℝ) ≤
          (supportedEdgeCount H (P.triadOf i j k α β) : ℝ) :=
      (le_div_iff₀ hpath_pos).mp hdens
    calc
      3 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2) * (C / Real.sqrt (Fintype.card V : ℝ))
        = C * p * (3 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2)) := by
            rw [hp_sqrt, div_eq_mul_inv]
            ring
      _ ≤ C * p * (#(triadPaths (P.triadOf i j k α β)) : ℝ) :=
            mul_le_mul_of_nonneg_left hpaths_ge hCp_nn
      _ ≤ (supportedEdgeCount H (P.triadOf i j k α β) : ℝ) := hsupp_ge

private lemma sum_sq_left_neighborhood_le {V : Type*} [Fintype V]
    {t ℓ : ℕ} {ε τ : ℝ} (hℓ : 1 ≤ ℓ) (hε : ε ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹)
    {P : VertexPairPartition V t ℓ} (hP : IsEquitablePartition τ ε P)
    {i j : Fin t} (hij : i ≠ j) (α : Fin ℓ) :
    (∑ v ∈ P.part j,
        (#(@Finset.filter V (fun x ↦ (P.pairGraph i j α).Adj x v)
          (fun _ ↦ Classical.propDecidable _) (P.part i)) : ℝ) ^ 2) ≤
      5 * (#(P.part i) : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 2) := by
  classical
  rcases isEquitablePartition_iff.mp hP with ⟨hp_part, _, hreg⟩
  have hj_eq : (#(P.part j) : ℝ) = (#(P.part i) : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) ((isPairPartition_iff.mp hp_part).2.2.2.2.2.2.2.1 j i)
  have hsq := sum_sq_bipEdgeCount_singleton_le hℓ (hreg i j hij α)
  have hcongr :
      (∑ v ∈ P.part j,
          (#(@Finset.filter V (fun x ↦ (P.pairGraph i j α).Adj x v)
            (fun _ ↦ Classical.propDecidable _) (P.part i)) : ℝ) ^ 2) =
        ∑ v ∈ P.part j, (bipEdgeCount (P.pairGraph i j α) (P.part i) {v} : ℝ) ^ 2 := by
    refine sum_congr rfl fun v _ ↦ ?_
    rw [bipEdgeCount_singleton_right]
  rw [hcongr]
  have hcoeff : 1 / (ℓ : ℝ) ^ 2 + 2 * ε ≤ 5 / (4 * (ℓ : ℝ) ^ 2) := by
    have h1 : 2 * ε ≤ 2 * (8 * (ℓ : ℝ) ^ 2)⁻¹ := by linarith
    have h2 : (2 : ℝ) * (8 * (ℓ : ℝ) ^ 2)⁻¹ = 1 / (4 * (ℓ : ℝ) ^ 2) := by ring
    have h3 : (1 : ℝ) / (ℓ : ℝ) ^ 2 + 1 / (4 * (ℓ : ℝ) ^ 2) = 5 / (4 * (ℓ : ℝ) ^ 2) := by ring
    linarith
  calc
    (∑ v ∈ P.part j, (bipEdgeCount (P.pairGraph i j α) (P.part i) {v} : ℝ) ^ 2)
      ≤ (1 / (ℓ : ℝ) ^ 2 + 2 * ε) * (#(P.part i) : ℝ) ^ 2 * (#(P.part j) : ℝ) := hsq
    _ = (1 / (ℓ : ℝ) ^ 2 + 2 * ε) * (#(P.part i) : ℝ) ^ 3 := by
          rw [hj_eq]; ring
    _ ≤ (5 / (4 * (ℓ : ℝ) ^ 2)) * (#(P.part i) : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = 5 * (#(P.part i) : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 2) := by ring

private lemma pairwiseDisjoint_slice_right_neighbors {V : Type*} [Fintype V]
    {t ℓ : ℕ} {τ : ℝ} {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P)
    {j : Fin t} {I : Finset (Fin t × Fin ℓ)} (hI : ∀ kb ∈ I, j ≠ kb.1) (v : V) :
    (I : Set (Fin t × Fin ℓ)).PairwiseDisjoint fun kb ↦
      @Finset.filter V (fun y ↦ (P.pairGraph j kb.1 kb.2).Adj v y)
        (fun _ ↦ Classical.propDecidable _) (P.part kb.1) := by
  classical
  have hpart_disj := (isPairPartition_iff.mp hP).2.2.2.2.1
  have hgraph_disj := (isPairPartition_iff.mp hP).2.2.2.2.2.2.2.2.2.2.1
  intro kb₁ hkb₁ kb₂ hkb₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rcases mem_filter.mp hy₁ with ⟨hy_k₁, hadj₁⟩
  rcases mem_filter.mp hy₂ with ⟨hy_k₂, hadj₂⟩
  by_cases hk : kb₁.1 = kb₂.1
  · rcases kb₁ with ⟨k, β₁⟩
    rcases kb₂ with ⟨k₂, β₂⟩
    dsimp only at hk
    subst hk
    have hβ : β₁ ≠ β₂ := fun h ↦ hne (Prod.ext rfl h)
    have hjk : j ≠ k := hI (k, β₁) hkb₁
    have hdisj := hgraph_disj j k hjk hβ
    have hbot : (⊥ : SimpleGraph V).Adj v y := hdisj.le_bot ⟨hadj₁, hadj₂⟩
    exact (SimpleGraph.bot_adj v y).mp hbot
  · exact Finset.disjoint_left.mp (hpart_disj hk) hy_k₁ hy_k₂

private lemma supportedEdgeCount_triadOf_eq_sum_part {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ : ℝ} {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P)
    (H : UniformHypergraph 3 V) {i j k : Fin t}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (α β : Fin ℓ) :
    supportedEdgeCount H (P.triadOf i j k α β) =
      ∑ v ∈ P.part j,
        ∑ y ∈ @Finset.filter V (fun y ↦ (P.pairGraph j k β).Adj v y)
            (fun _ ↦ Classical.propDecidable _) (P.part k),
          #((@Finset.filter V (fun x ↦ (P.pairGraph i j α).Adj x v)
              (fun _ ↦ Classical.propDecidable _) (P.part i)) ∩
            pairNeighborhood H v y) := by
  classical
  rw [supportedEdgeCount_eq_card_filter_triadPaths H (hP.isDisjoint_triadOf hij hik hjk α β)]
  let N_A : V → Finset V := fun v ↦ (P.part i).filter fun x ↦ (P.pairGraph i j α).Adj x v
  let N_k : V → Finset V := fun v ↦ (P.part k).filter fun y ↦ (P.pairGraph j k β).Adj v y
  let S₁ := (P.part j).sigma N_k
  let S₂ := S₁.sigma fun vy ↦ N_A vy.1 ∩ pairNeighborhood H vy.1 vy.2
  have hrhs :
      (∑ v ∈ P.part j, ∑ y ∈ N_k v, #(N_A v ∩ pairNeighborhood H v y)) = #S₂ := by
    rw [card_sigma, sum_sigma]
  rw [hrhs]
  have hperm : ∀ x v y : V, ({x, v, y} : Finset V) = {v, y, x} := by
    intro x v y; ext u; simp only [mem_insert, mem_singleton]; tauto
  refine card_bij (fun p _ ↦ ⟨⟨p.2.1, p.2.2⟩, p.1⟩)
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_) (fun q hq ↦ ?_)
  · rcases mem_filter.mp hp with ⟨htriad, hedge⟩
    rcases mem_triadPaths_iff.mp htriad with ⟨hx, hv, hy, hadjL, hadjR⟩
    simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
      VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
      VertexPairPartition.triadOf_rightGraph] at hx hv hy hadjL hadjR
    rw [mem_sigma, mem_sigma, mem_filter, mem_inter, mem_filter, mem_pairNeighborhood_iff]
    exact ⟨⟨hv, hy, hadjR⟩, ⟨hx, hadjL⟩, hperm p.1 p.2.1 p.2.2 ▸ hedge⟩
  · rcases p₁ with ⟨x₁, v₁, y₁⟩
    rcases p₂ with ⟨x₂, v₂, y₂⟩
    have hvy : (⟨v₁, y₁⟩ : (_ : V) × V) = ⟨v₂, y₂⟩ := congrArg Sigma.fst hEq
    have hv : v₁ = v₂ := congrArg Sigma.fst hvy
    subst hv
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hvy
    subst hvy
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hEq
    rw [hEq]
  · rcases q with ⟨⟨v, y⟩, x⟩
    rw [mem_sigma, mem_sigma, mem_filter, mem_inter, mem_filter, mem_pairNeighborhood_iff] at hq
    rcases hq with ⟨⟨hv, hy, hadjR⟩, ⟨hx, hadjL⟩, hedge⟩
    refine ⟨(x, v, y), ?_, rfl⟩
    rw [mem_filter, mk_mem_triadPaths_iff]
    simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
      VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
      VertexPairPartition.triadOf_rightGraph]
    exact ⟨⟨hx, hv, hy, hadjL, hadjR⟩, (hperm x v y).symm ▸ hedge⟩

end PrivateHelpers

/-! ### 2. Crowded Slice Bound and Global Crowded-Triads Estimate -/

/-- For fixed distinct vertex-class indices `i ≠ j` and pair-graph index `α`, the total number of
hyperedges of a $K_{1,2,2}$-free `3`-uniform hypergraph `H` supported by crowded triads
`P.triadOf i j k α β` is at most `2 * #(P.part i) ^ 2 * √|V| / (C * ℓ)`. -/
theorem sum_supportedEdgeCount_crowded_slice_le {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {C ε τ p : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ)
    (hε : ε ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹) (hτ : τ ≤ 1 / 4)
    (hn : (32 * ℓ * t) ^ 2 ≤ Fintype.card V)
    (hp : p = (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2))
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H)
    {P : VertexPairPartition V t ℓ} (hP : IsEquitablePartition τ ε P)
    {i j : Fin t} (hij : i ≠ j) (α : Fin ℓ) :
    (∑ kb ∈ Finset.univ.filter (fun kb : Fin t × Fin ℓ ↦
        (i, j, kb.1, α, kb.2) ∈ crowdedQuintuples H P C p),
      (supportedEdgeCount H (P.triadOf i j kb.1 α kb.2) : ℝ)) ≤
      2 * (#(P.part i) : ℝ) ^ 2 * Real.sqrt (Fintype.card V : ℝ) / (C * (ℓ : ℝ)) := by
  classical
  set n := Fintype.card V
  set m : ℝ := (#(P.part i) : ℝ)
  set I : Finset (Fin t × Fin ℓ) :=
    Finset.univ.filter fun kb : Fin t × Fin ℓ ↦
      (i, j, kb.1, α, kb.2) ∈ crowdedQuintuples H P C p
  set E : ℝ := ∑ kb ∈ I, (supportedEdgeCount H (P.triadOf i j kb.1 α kb.2) : ℝ)
  have hC_pos : 0 < C := by linarith
  have hℓ_one : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  by_cases hI : I.Nonempty
  · rcases isEquitablePartition_iff.mp hP with ⟨hp_part, hε_pos, hreg⟩
    have hpart_eq := (isPairPartition_iff.mp hp_part).2.2.2.2.2.2.2.1
    obtain ⟨hm_ge, hn_pos⟩ := part_card_ge_mul_sqrt ht hℓ hτ hn hp_part i
    have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
    have hI_pos : (0 : ℝ) < (#I : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hI)
    have hI_mem : ∀ kb ∈ I, i ≠ kb.1 ∧ j ≠ kb.1 := by
      intro kb hkb
      rcases mk_mem_crowdedQuintuples_iff.mp (mem_filter.mp hkb).2 with ⟨_, hik, hjk, _⟩
      exact ⟨hik, hjk⟩
    -- Step 1: Lower bound on E from crowded triad densities.
    have hE_ge :
        (#I : ℝ) * (3 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2)) * (C / Real.sqrt (n : ℝ)) ≤ E := by
      have hterm : ∀ kb ∈ I,
          3 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2) * (C / Real.sqrt (n : ℝ)) ≤
            (supportedEdgeCount H (P.triadOf i j kb.1 α kb.2) : ℝ) :=
        fun kb hkb ↦
          lower_bound_supportedEdgeCount_of_crowded hC hℓ hε hp hP (mem_filter.mp hkb).2
      calc
        (#I : ℝ) * (3 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2)) * (C / Real.sqrt (n : ℝ))
          = ∑ _kb ∈ I, (3 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2) * (C / Real.sqrt (n : ℝ))) := by
              rw [sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ E := sum_le_sum hterm
    have hE_nn : 0 ≤ E := le_trans (by positivity) hE_ge
    -- Step 2: Neighborhood definitions A_v, B_v and upper/positivity bounds on S.
    let A_v : V → Finset V := fun v ↦ (P.part i).filter fun x ↦ (P.pairGraph i j α).Adj x v
    let N_kb : Fin t × Fin ℓ → V → Finset V :=
      fun kb v ↦ (P.part kb.1).filter fun y ↦ (P.pairGraph j kb.1 kb.2).Adj v y
    let B_v : V → Finset V := fun v ↦ I.biUnion fun kb ↦ N_kb kb v
    let S_nat : ℕ := ∑ v ∈ P.part j, #(B_v v)
    have hdisj_N : ∀ v : V, (I : Set (Fin t × Fin ℓ)).PairwiseDisjoint (N_kb · v) :=
      fun v ↦ pairwiseDisjoint_slice_right_neighbors hp_part (fun kb hkb ↦ (hI_mem kb hkb).2) v
    have hS_eq_bip :
        S_nat = ∑ kb ∈ I, bipEdgeCount (P.pairGraph j kb.1 kb.2) (P.part j) (P.part kb.1) := by
      have hcardB : ∀ v ∈ P.part j, #(B_v v) = ∑ kb ∈ I, #(N_kb kb v) :=
        fun v _ ↦ card_biUnion (hdisj_N v)
      rw [show S_nat = ∑ v ∈ P.part j, #(B_v v) from rfl, sum_congr rfl hcardB, sum_comm]
      refine sum_congr rfl fun kb _ ↦ ?_
      rw [bipEdgeCount_sum_left]
      exact sum_congr rfl fun v _ ↦ (bipEdgeCount_singleton_left _ v _).symm
    have hε_inv_ℓ : ε ≤ (8 * (ℓ : ℝ))⁻¹ := by
      refine hε.trans ?_
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith
    have hbip_bounds : ∀ kb ∈ I,
        7 * m ^ 2 / (8 * (ℓ : ℝ)) ≤
          (bipEdgeCount (P.pairGraph j kb.1 kb.2) (P.part j) (P.part kb.1) : ℝ) ∧
        (bipEdgeCount (P.pairGraph j kb.1 kb.2) (P.part j) (P.part kb.1) : ℝ) ≤
          9 * m ^ 2 / (8 * (ℓ : ℝ)) := by
      intro kb hkb
      have hjk : j ≠ kb.1 := (hI_mem kb hkb).2
      have hreg_jk := isBipartiteRegular_iff.mp (hreg j kb.1 hjk kb.2)
        (P.part j) Subset.rfl (P.part kb.1) Subset.rfl
      have hj_eq : (#(P.part j) : ℝ) = m := congrArg (Nat.cast : ℕ → ℝ) (hpart_eq j i)
      have hk_eq : (#(P.part kb.1) : ℝ) = m := congrArg (Nat.cast : ℕ → ℝ) (hpart_eq kb.1 i)
      rw [hj_eq, hk_eq] at hreg_jk
      rcases abs_le.mp hreg_jk with ⟨hlow, hhigh⟩
      have hε_eight : ε * (8 * (ℓ : ℝ)) ≤ 1 := by
        calc
          ε * (8 * (ℓ : ℝ)) ≤ (8 * (ℓ : ℝ))⁻¹ * (8 * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hε_inv_ℓ (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      have hε_le_div : ε ≤ 1 / (8 * (ℓ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        exact hε_eight
      have h7 : 7 / (8 * (ℓ : ℝ)) ≤ 1 / (ℓ : ℝ) - ε := by
        have hEq : (1 : ℝ) / (ℓ : ℝ) - 1 / (8 * (ℓ : ℝ)) = 7 / (8 * (ℓ : ℝ)) := by ring
        linarith
      have h9 : 1 / (ℓ : ℝ) + ε ≤ 9 / (8 * (ℓ : ℝ)) := by
        have hEq : (1 : ℝ) / (ℓ : ℝ) + 1 / (8 * (ℓ : ℝ)) = 9 / (8 * (ℓ : ℝ)) := by ring
        linarith
      constructor
      · calc
          7 * m ^ 2 / (8 * (ℓ : ℝ))
            = (7 / (8 * (ℓ : ℝ))) * (m * m) := by ring
          _ ≤ (1 / (ℓ : ℝ) - ε) * (m * m) := mul_le_mul_of_nonneg_right h7 (by positivity)
          _ ≤ (bipEdgeCount (P.pairGraph j kb.1 kb.2) (P.part j) (P.part kb.1) : ℝ) := by linarith
      · calc
          (bipEdgeCount (P.pairGraph j kb.1 kb.2) (P.part j) (P.part kb.1) : ℝ)
            ≤ (1 / (ℓ : ℝ) + ε) * (m * m) := by linarith
          _ ≤ (9 / (8 * (ℓ : ℝ))) * (m * m) := mul_le_mul_of_nonneg_right h9 (by positivity)
          _ = 9 * m ^ 2 / (8 * (ℓ : ℝ)) := by ring
    have hS_pos : (0 : ℝ) < (S_nat : ℝ) := by
      have hlow_sum :
          (#I : ℝ) * (7 * m ^ 2 / (8 * (ℓ : ℝ))) ≤ (S_nat : ℝ) := by
        rw [hS_eq_bip, Nat.cast_sum]
        calc
          (#I : ℝ) * (7 * m ^ 2 / (8 * (ℓ : ℝ)))
            = ∑ _kb ∈ I, (7 * m ^ 2 / (8 * (ℓ : ℝ))) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ kb ∈ I,
              (bipEdgeCount (P.pairGraph j kb.1 kb.2) (P.part j) (P.part kb.1) : ℝ) :=
            sum_le_sum fun kb hkb ↦ (hbip_bounds kb hkb).1
      exact lt_of_lt_of_le (by positivity) hlow_sum
    have hS_le : (S_nat : ℝ) ≤ (#I : ℝ) * (9 * m ^ 2 / (8 * (ℓ : ℝ))) := by
      rw [hS_eq_bip, Nat.cast_sum]
      calc
        (∑ kb ∈ I, (bipEdgeCount (P.pairGraph j kb.1 kb.2) (P.part j) (P.part kb.1) : ℝ))
          ≤ ∑ _kb ∈ I, (9 * m ^ 2 / (8 * (ℓ : ℝ))) :=
            sum_le_sum fun kb hkb ↦ (hbip_bounds kb hkb).2
        _ = (#I : ℝ) * (9 * m ^ 2 / (8 * (ℓ : ℝ))) := by rw [sum_const, nsmul_eq_mul]
    -- Step 3: Lower bound on E / S - 1.
    have hES_ge : 2 * C * m / (3 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) ≤ E / (S_nat : ℝ) := by
      rw [le_div_iff₀ hS_pos]
      calc
        2 * C * m / (3 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) * (S_nat : ℝ)
          ≤ 2 * C * m / (3 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) *
              ((#I : ℝ) * (9 * m ^ 2 / (8 * (ℓ : ℝ)))) :=
            mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ = (#I : ℝ) * (3 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2)) * (C / Real.sqrt (n : ℝ)) := by ring
        _ ≤ E := hE_ge
    have hCm_ge : 24 * (ℓ : ℝ) * Real.sqrt (n : ℝ) ≤ C * m := by
      calc
        24 * (ℓ : ℝ) * Real.sqrt (n : ℝ) ≤ 1 * m := by linarith
        _ ≤ C * m := mul_le_mul_of_nonneg_right hC (by positivity)
    have hone_le_Cm : 1 ≤ C * m / (24 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact hCm_ge
    have hES_sub_ge :
        5 * C * m / (8 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) ≤ E / (S_nat : ℝ) - 1 := by
      have hdiff :
          2 * C * m / (3 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) -
              C * m / (24 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) =
            5 * C * m / (8 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) := by ring
      linarith
    -- Step 4: Identity E = ∑_{v ∈ V_j} ∑_{y ∈ B_v} #(A_v ∩ N_H(v, y)) and C_4-free convexity.
    let D : V → V → Finset V := fun v y ↦ A_v v ∩ pairNeighborhood H v y
    have hE_double_nat :
        (∑ kb ∈ I, supportedEdgeCount H (P.triadOf i j kb.1 α kb.2)) =
          ∑ v ∈ P.part j, ∑ y ∈ B_v v, #(D v y) := by
      have hterm : ∀ kb ∈ I,
          supportedEdgeCount H (P.triadOf i j kb.1 α kb.2) =
            ∑ v ∈ P.part j, ∑ y ∈ N_kb kb v, #(D v y) :=
        fun kb hkb ↦
          supportedEdgeCount_triadOf_eq_sum_part hp_part H hij
            (hI_mem kb hkb).1 (hI_mem kb hkb).2 α kb.2
      rw [sum_congr rfl hterm, sum_comm]
      refine sum_congr rfl fun v _ ↦ ?_
      exact (sum_biUnion (hdisj_N v)).symm
    let pairsB := (P.part j).sigma B_v
    have hcard_pairsB : (#pairsB : ℝ) = (S_nat : ℝ) := by
      rw [card_sigma]
    have hsum_D_pairsB : (∑ q ∈ pairsB, (#(D q.1 q.2) : ℝ)) = E := by
      have hnat : (∑ q ∈ pairsB, #(D q.1 q.2)) =
          ∑ kb ∈ I, supportedEdgeCount H (P.triadOf i j kb.1 α kb.2) := by
        rw [sum_sigma, ← hE_double_nat]
      calc
        (∑ q ∈ pairsB, (#(D q.1 q.2) : ℝ))
          = ((∑ q ∈ pairsB, #(D q.1 q.2) : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
        _ = ((∑ kb ∈ I, supportedEdgeCount H (P.triadOf i j kb.1 α kb.2) : ℕ) : ℝ) := by
              rw [hnat]
        _ = E := Nat.cast_sum _ _
    have hconv_lower :
        E * (E / (S_nat : ℝ) - 1) ≤
          ∑ q ∈ pairsB, ((#(D q.1 q.2) : ℝ) ^ 2 - (#(D q.1 q.2) : ℝ)) := by
      have hcs :
          E ^ 2 ≤ (S_nat : ℝ) * ∑ q ∈ pairsB, (#(D q.1 q.2) : ℝ) ^ 2 := by
        rw [← hsum_D_pairsB, ← hcard_pairsB]
        exact sq_sum_le_card_mul_sum_sq
      have hdiv : E ^ 2 / (S_nat : ℝ) ≤ ∑ q ∈ pairsB, (#(D q.1 q.2) : ℝ) ^ 2 := by
        rw [div_le_iff₀ hS_pos]
        linarith
      rw [sum_sub_distrib, hsum_D_pairsB,
        show E * (E / (S_nat : ℝ) - 1) = E ^ 2 / (S_nat : ℝ) - E by ring]
      linarith
    have hchoose_upper :
        ∑ q ∈ pairsB, ((#(D q.1 q.2) : ℝ) ^ 2 - (#(D q.1 q.2) : ℝ)) ≤
          5 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2) := by
      rw [sum_sigma]
      have hv_bound : ∀ v ∈ P.part j,
          ∑ y ∈ B_v v, ((#(D v y) : ℝ) ^ 2 - (#(D v y) : ℝ)) ≤ (#(A_v v) : ℝ) ^ 2 := by
        intro v _
        have hch := sum_choose_two_inter_pairNeighborhood_le hfree v (A_v v) (B_v v)
        have hchR :
            2 * (∑ y ∈ B_v v, ((#(D v y)).choose 2 : ℝ)) ≤ 2 * ((#(A_v v)).choose 2 : ℝ) := by
          have hcast :
              (∑ y ∈ B_v v, ((#(D v y)).choose 2 : ℝ)) ≤ ((#(A_v v)).choose 2 : ℝ) := by
            exact_mod_cast hch
          linarith
        rw [mul_sum] at hchR
        simp_rw [two_mul_choose_two_cast] at hchR
        have hAnn : (0 : ℝ) ≤ (#(A_v v) : ℝ) := Nat.cast_nonneg _
        linarith
      exact (sum_le_sum hv_bound).trans (sum_sq_left_neighborhood_le hℓ hε hP hij α)
    -- Step 5: Combine lower and upper bounds to isolate E.
    have hprod_le :
        E * (5 * C * m / (8 * (ℓ : ℝ) * Real.sqrt (n : ℝ))) ≤
          5 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2) := by
      calc
        E * (5 * C * m / (8 * (ℓ : ℝ) * Real.sqrt (n : ℝ)))
          ≤ E * (E / (S_nat : ℝ) - 1) := mul_le_mul_of_nonneg_left hES_sub_ge hE_nn
        _ ≤ 5 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2) := hconv_lower.trans hchoose_upper
    have hfactor_pos : 0 < 5 * C * m / (8 * (ℓ : ℝ) * Real.sqrt (n : ℝ)) := by positivity
    have hident :
        (E - 2 * m ^ 2 * Real.sqrt (n : ℝ) / (C * (ℓ : ℝ))) *
            (5 * C * m / (8 * (ℓ : ℝ) * Real.sqrt (n : ℝ))) =
          E * (5 * C * m / (8 * (ℓ : ℝ) * Real.sqrt (n : ℝ))) -
            5 * m ^ 3 / (4 * (ℓ : ℝ) ^ 2) := by
      have hC_ne : C ≠ 0 := hC_pos.ne'
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
      have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := hn_sqrt_pos.ne'
      field_simp
      ring
    have hmul_nonpos :
        (E - 2 * m ^ 2 * Real.sqrt (n : ℝ) / (C * (ℓ : ℝ))) *
          (5 * C * m / (8 * (ℓ : ℝ) * Real.sqrt (n : ℝ))) ≤ 0 := by
      linarith
    have hsub_nonpos : E - 2 * m ^ 2 * Real.sqrt (n : ℝ) / (C * (ℓ : ℝ)) ≤ 0 := by
      by_contra! hpos
      have : 0 <
          (E - 2 * m ^ 2 * Real.sqrt (n : ℝ) / (C * (ℓ : ℝ))) *
            (5 * C * m / (8 * (ℓ : ℝ) * Real.sqrt (n : ℝ))) :=
        mul_pos hpos hfactor_pos
      linarith
    linarith
  · have hI_emp : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    have hE0 : E = 0 := by simp only [E, hI_emp, sum_empty]
    rw [hE0]
    positivity

/-- Total supported hyperedge count across all crowded triads `(i, j, k, α, β) ∈ Q_cr(C, p)` of a
`(τ, t, ℓ, ε)`-equitable partition of a $K_{1,2,2}$-free `3`-uniform hypergraph `H` is at most
`(2 / C) * p * |V| ^ 3`. -/
theorem crowded_triads {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {C ε τ p : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ)
    (hε : ε ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹) (hτ : τ ≤ 1 / 4)
    (hn : (32 * ℓ * t) ^ 2 ≤ Fintype.card V)
    (hp : p = (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2))
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H)
    {P : VertexPairPartition V t ℓ} (hP : IsEquitablePartition τ ε P) :
    (∑ q ∈ crowdedQuintuples H P C p,
      (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ)) ≤
      (2 / C) * p * (Fintype.card V : ℝ) ^ 3 := by
  classical
  set n := Fintype.card V
  let i₀ : Fin t := ⟨0, ht⟩
  set m : ℝ := (#(P.part i₀) : ℝ)
  have hp_part := hP.isPairPartition
  have hpart_eq := (isPairPartition_iff.mp hp_part).2.2.2.2.2.2.2.1
  have hn_pos : 0 < n := (part_card_ge_mul_sqrt ht hℓ hτ hn hp_part i₀).2
  have hC_pos : 0 < C := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  let IJ : Finset (Fin t × Fin t) := Finset.univ.filter fun ij : Fin t × Fin t ↦ ij.1 ≠ ij.2
  let IJA : Finset ((Fin t × Fin t) × Fin ℓ) := IJ ×ˢ (Finset.univ : Finset (Fin ℓ))
  let slice : (Fin t × Fin t) × Fin ℓ → Finset (Fin t × Fin ℓ) := fun ija ↦
    Finset.univ.filter fun kb : Fin t × Fin ℓ ↦
      (ija.1.1, ija.1.2, kb.1, ija.2, kb.2) ∈ crowdedQuintuples H P C p
  have hdecomp :
      (∑ q ∈ crowdedQuintuples H P C p,
          (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ)) =
        ∑ ija ∈ IJA,
          ∑ kb ∈ slice ija,
            (supportedEdgeCount H (P.triadOf ija.1.1 ija.1.2 kb.1 ija.2 kb.2) : ℝ) := by
    rw [sum_sigma' IJA slice
      (fun ija kb ↦ (supportedEdgeCount H (P.triadOf ija.1.1 ija.1.2 kb.1 ija.2 kb.2) : ℝ))]
    refine sum_bij
      (fun q _ ↦ ⟨((q.1, q.2.1), q.2.2.2.1), (q.2.2.1, q.2.2.2.2)⟩)
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ hEq ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
    · have hij := (mem_crowdedQuintuples_iff.mp hq).1
      rw [mem_sigma, mem_product, mem_filter, mem_filter]
      exact ⟨⟨⟨mem_univ _, hij⟩, mem_univ _⟩, mem_univ _, hq⟩
    · rcases q₁ with ⟨i₁, j₁, k₁, α₁, β₁⟩
      rcases q₂ with ⟨i₂, j₂, k₂, α₂, β₂⟩
      have hfst := congrArg Sigma.fst hEq
      have hij_eq := congrArg Prod.fst hfst
      have hi : i₁ = i₂ := congrArg Prod.fst hij_eq
      have hj : j₁ = j₂ := congrArg Prod.snd hij_eq
      have hα : α₁ = α₂ := congrArg Prod.snd hfst
      subst hi; subst hj; subst hα
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      rfl
    · rcases s with ⟨⟨⟨i, j⟩, α⟩, ⟨k, β⟩⟩
      rw [mem_sigma] at hs
      exact ⟨(i, j, k, α, β), (mem_filter.mp hs.2).2, rfl⟩
  rw [hdecomp]
  have hslice_le : ∀ ija ∈ IJA,
      (∑ kb ∈ slice ija,
          (supportedEdgeCount H (P.triadOf ija.1.1 ija.1.2 kb.1 ija.2 kb.2) : ℝ)) ≤
        2 * m ^ 2 * Real.sqrt (n : ℝ) / (C * (ℓ : ℝ)) := by
    intro ija hija
    have hij : ija.1.1 ≠ ija.1.2 := (mem_filter.mp (mem_product.mp hija).1).2
    have hmi : (#(P.part ija.1.1) : ℝ) = m :=
      congrArg (Nat.cast : ℕ → ℝ) (hpart_eq ija.1.1 i₀)
    rw [← hmi]
    exact sum_supportedEdgeCount_crowded_slice_le hC ht hℓ hε hτ hn hp hfree hP hij ija.2
  have hcard_IJA : (#IJA : ℝ) ≤ (t : ℝ) ^ 2 * (ℓ : ℝ) := by
    have hnat : #IJA ≤ t ^ 2 * ℓ := by
      rw [card_product, card_univ, Fintype.card_fin]
      refine Nat.mul_le_mul_right ℓ ?_
      calc
        #IJ ≤ #(Finset.univ : Finset (Fin t × Fin t)) := card_filter_le _ _
        _ = t * t := by rw [card_univ, Fintype.card_prod, Fintype.card_fin]
        _ = t ^ 2 := (sq t).symm
    exact_mod_cast hnat
  have htm_le : (t : ℝ) * m ≤ (n : ℝ) := by
    have hnat := hp_part.mul_card_part_le_card i₀
    have hcast : ((t * #(P.part i₀) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, m] using hcast
  have htm_sq : ((t : ℝ) * m) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) htm_le 2
  have hp_sqrt : p = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [hp, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
  have hn_pow : (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) = p * (n : ℝ) ^ 3 := by
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
    have hmul_self : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc
      (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)
        = ((Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ)) * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
            rw [inv_mul_cancel₀ hsqrt_ne, one_mul]
      _ = (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by
            ring
      _ = p * (n : ℝ) ^ 3 := by
            rw [hmul_self, hp_sqrt]
            ring
  calc
    (∑ ija ∈ IJA,
        ∑ kb ∈ slice ija,
          (supportedEdgeCount H (P.triadOf ija.1.1 ija.1.2 kb.1 ija.2 kb.2) : ℝ))
      ≤ ∑ _ija ∈ IJA, (2 * m ^ 2 * Real.sqrt (n : ℝ) / (C * (ℓ : ℝ))) :=
        sum_le_sum hslice_le
    _ = (#IJA : ℝ) * (2 * m ^ 2 * Real.sqrt (n : ℝ) / (C * (ℓ : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((t : ℝ) ^ 2 * (ℓ : ℝ)) * (2 * m ^ 2 * Real.sqrt (n : ℝ) / (C * (ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_IJA (by positivity)
    _ = (2 / C) * ((t : ℝ) * m) ^ 2 * Real.sqrt (n : ℝ) := by
        have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
        have hC_ne : C ≠ 0 := hC_pos.ne'
        field_simp
    _ ≤ (2 / C) * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left htm_sq (by positivity)
    _ = (2 / C) * p * (n : ℝ) ^ 3 := by
        rw [mul_assoc, hn_pow, ← mul_assoc]

/-- The union of hyperedges of `H` supported by crowded triads in `crowdedQuintuples H P C p` has
cardinality at most `(2 / C) * p * |V| ^ 3`. -/
theorem card_biUnion_crowdedQuintuples_le {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {C ε τ p : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ)
    (hε : ε ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹) (hτ : τ ≤ 1 / 4)
    (hn : (32 * ℓ * t) ^ 2 ≤ Fintype.card V)
    (hp : p = (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2))
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H)
    {P : VertexPairPartition V t ℓ} (hP : IsEquitablePartition τ ε P) :
    (#((crowdedQuintuples H P C p).biUnion fun q ↦
      supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) ≤
      (2 / C) * p * (Fintype.card V : ℝ) ^ 3 := by
  have hbi :
      #((crowdedQuintuples H P C p).biUnion fun q ↦
        supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) ≤
      ∑ q ∈ crowdedQuintuples H P C p,
        supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
    refine card_biUnion_le.trans ?_
    exact le_of_eq (sum_congr rfl fun q _ ↦ (supportedEdgeCount_def H _).symm)
  have hbiR :
      (#((crowdedQuintuples H P C p).biUnion fun q ↦
        supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) ≤
      ∑ q ∈ crowdedQuintuples H P C p,
        (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) := by
    exact_mod_cast hbi
  exact hbiR.trans (crowded_triads hC ht hℓ hε hτ hn hp hfree hP)

end Papers.arxiv_2608_24740
