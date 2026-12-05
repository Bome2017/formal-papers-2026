module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Graciela Nasini, Paola Tolomei,
and Luis Miguel Torres, "Double-Partition Coloring problem: a unified approach for conflict-free
coloring of hypergraphs and other coloring problems in graphs", arXiv:2610.09154 (v1),
https://arxiv.org/abs/2610.09154. Original paper copyright (c) 2026 Mauro Lucci, Graciela Nasini,
Paola Tolomei, Luis Miguel Torres, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import PaperLib.Computability.Complexity.WeightedIndependentSet
public import Papers.arxiv_2610_09154.RepresentativeSet
import Mathlib.Tactic.Linarith

/-!
# Branch-and-Price Pricing Problem, ILP Formulation, and Fixed-Weight Bounds

This module formalizes the column-generation pricing subproblem for the Double-Partition Coloring
Problem (DPCP), the exact algebraic reduction from the Weighted Stable Set Problem (WSSP) to the
pricing problem, the integer linear programming formulation `DPCP-PRI`, and the WSSP-based
fixed-weight pricing bounds and safe column-generation termination criterion from
`arXiv:2610.09154v1` under standard Lean axioms.

Given a finite graph `G : SimpleGraph V`, partitions `P Q : Set (Set V)` of `V`, and dual weights
`γ μ : Set V → ℝ`, each independent set `S : Finset V` contributes dual weight
`pricingWeight P Q γ μ S = ∑ p ∈ activeParts P S, γ p - ∑ q ∈ activeParts Q S, μ q` and has
reduced cost `reducedCost P Q γ μ S = 1 - pricingWeight P Q γ μ S`.

## Main declarations

- **Columns, pricing weight, and reduced cost (`Papers.arxiv_2610_09154`)**:
  `pricingWeight`, `reducedCost`, `reducedCost_lt_zero_iff`, `nonneg_reducedCost_iff`,
  `pricingWeight_congr_of_activeParts_eq`, `reducedCost_congr_of_activeParts_eq`,
  `HasImprovingColumn`, `hasImprovingColumn_iff_of_forall_mem_nonneg`.
- **Algebraic WSSP-to-pricing reduction (`Papers.arxiv_2610_09154`)**:
  `isPartition_singleton_univ`, `wsspDualGamma`, `wsspDualMu`, `pricingWeight_wssp`,
  `reducedCost_wssp`, `reducedCost_wssp_lt_zero_iff`,
  `exists_isIndepSet_reducedCost_lt_zero_iff_le_maxIndepSetWeight`.
- **Pricing ILP formulation `DPCP-PRI` (`Papers.arxiv_2610_09154`)**:
  `IsDPCPPRIFeasible`, `dpcpPRIObjective`, `isClique_singleton_union_neighborSet_inter`,
  `edge_mem_part_or_singleton_union_neighborSet_inter`,
  `pricingCliqueConstraints_iff_isIndepSet`, `pricingIndicatorS`, `pricingIndicatorZ`,
  `isDPCPPRIFeasible_pricingIndicator`, `dpcpPRIObjective_pricingIndicator`,
  `pricingSupport`, `isIndepSet_pricingSupport`, `dpcpPRIObjective_le_pricingWeight_pricingSupport`,
  `exists_isDPCPPRIFeasible_iff_exists_reducedCost_lt_zero`.
- **WSSP-based fixed-weight bounds & stopping criterion (`Papers.arxiv_2610_09154`)**:
  `fixedWeightPQ`, `fixedWeightP`, `sum_activeParts_eq_fixedWeightP`,
  `fixedWeightPQ_le_pricingWeight`, `pricingWeight_le_fixedWeightP`,
  `reducedCost_lt_zero_of_one_lt_fixedWeightPQ`,
  `pricingWeight_le_of_subset_of_activeParts_subset`,
  `pricingWeight_eq_add_sum_sdiff_of_activeParts_subset`,
  `nonneg_reducedCost_of_forall_fixedWeightP_le_one`,
  `not_hasImprovingColumn_of_forall_fixedWeightP_le_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- `\label{sec:branch-and-price-algo-pricing}` (lines 1182–1200): column active-part representation,
  column equivalence under equal active parts (`pricingWeight_congr_of_activeParts_eq`,
  `reducedCost_congr_of_activeParts_eq`), reduced cost (`pricingWeight`, `reducedCost`,
  `reducedCost_lt_zero_iff`), and restricted pricing problem (`HasImprovingColumn`).
- `\label{sec:branch-and-price-algo-pricing}` Proposition proof (lines 1223–1236): algebraic
  reduction from WSSP `(G, w, k)` to DPCP pricing on `(G, singletonPartition V, {Set.univ})` with
  `γ_v = w_v / (k - 1)` and `μ_V = 0` (`wsspDualGamma`, `wsspDualMu`, `reducedCost_wssp`,
  `exists_isIndepSet_reducedCost_lt_zero_iff_le_maxIndepSetWeight`; full polynomial-time
  `IsNPComplete` proof in `Papers/arxiv_2610_09154/PricingComplexity.lean`).
- `\label{PricingFormulation.Obj}`, `\label{PricingFormulation.B}` (lines 1246–1273): binary
  ILP formulation `DPCP-PRI` (`IsDPCPPRIFeasible`, `dpcpPRIObjective`), clique-cover equivalence
  (`isClique_singleton_union_neighborSet_inter`, `pricingCliqueConstraints_iff_isIndepSet`), and
  exact equivalence with negative-reduced-cost independent sets
  (`exists_isDPCPPRIFeasible_iff_exists_reducedCost_lt_zero`).
- WSSP-based pricing bounds and stopping criterion (lines 1301–1318): `fixedWeightPQ`,
  `fixedWeightP`, sandwich inequalities `fixedWeightPQ_le_pricingWeight` and
  `pricingWeight_le_fixedWeightP`, sufficient certificate
  `reducedCost_lt_zero_of_one_lt_fixedWeightPQ`, greedy intra-`Q` extension monotonicity
  `pricingWeight_le_of_subset_of_activeParts_subset`, and safe termination certificate
  `nonneg_reducedCost_of_forall_fixedWeightP_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09154

open SimpleGraph

/-! ### 1. Columns, Pricing Weight, and Reduced Cost -/

section ReducedCost

variable {V : Type*}

/-- Monotonicity of `activeParts` in the vertex subset `W`. -/
theorem activeParts_mono {Q : Set (Set V)} {W₁ W₂ : Set V} (hW : W₁ ⊆ W₂) :
    activeParts Q W₁ ⊆ activeParts Q W₂ :=
  fun _ ⟨hq, v, hvW, hvq⟩ ↦ ⟨hq, v, hW hvW, hvq⟩

@[simp]
theorem activeParts_empty (Q : Set (Set V)) : activeParts Q (∅ : Set V) = ∅ := by
  ext q; simp

/-- Dual contribution `w(S) = ∑_{p ∈ P(S)} γ_p - ∑_{q ∈ Q(S)} μ_q` of a finite vertex subset
`S : Finset V` with respect to subset families `P Q : Set (Set V)` and dual weights
`γ μ : Set V → ℝ`. -/
noncomputable def pricingWeight [Finite V] (P Q : Set (Set V)) (γ μ : Set V → ℝ)
    (S : Finset V) : ℝ :=
  ∑ p ∈ (Set.toFinite (activeParts P (S : Set V))).toFinset, γ p -
    ∑ q ∈ (Set.toFinite (activeParts Q (S : Set V))).toFinset, μ q

theorem pricingWeight_def [Finite V] (P Q : Set (Set V)) (γ μ : Set V → ℝ) (S : Finset V) :
    pricingWeight P Q γ μ S =
      ∑ p ∈ (Set.toFinite (activeParts P (S : Set V))).toFinset, γ p -
        ∑ q ∈ (Set.toFinite (activeParts Q (S : Set V))).toFinset, μ q := rfl

@[simp]
theorem pricingWeight_empty [Finite V] (P Q : Set (Set V)) (γ μ : Set V → ℝ) :
    pricingWeight P Q γ μ ∅ = 0 := by
  simp [pricingWeight]

/-- Reduced cost `c̄_S = 1 - (∑_{p ∈ P(S)} γ_p - ∑_{q ∈ Q(S)} μ_q)` of the column associated with
`S : Finset V` in the set-covering master problem. -/
noncomputable def reducedCost [Finite V] (P Q : Set (Set V)) (γ μ : Set V → ℝ)
    (S : Finset V) : ℝ :=
  1 - pricingWeight P Q γ μ S

theorem reducedCost_def [Finite V] (P Q : Set (Set V)) (γ μ : Set V → ℝ) (S : Finset V) :
    reducedCost P Q γ μ S = 1 - pricingWeight P Q γ μ S := rfl

@[simp]
theorem reducedCost_empty [Finite V] (P Q : Set (Set V)) (γ μ : Set V → ℝ) :
    reducedCost P Q γ μ ∅ = 1 := by
  simp [reducedCost]

/-- A column has strictly negative reduced cost if and only if its dual pricing weight strictly
exceeds `1`. -/
theorem reducedCost_lt_zero_iff [Finite V] {P Q : Set (Set V)} {γ μ : Set V → ℝ} {S : Finset V} :
    reducedCost P Q γ μ S < 0 ↔ 1 < pricingWeight P Q γ μ S := by
  rw [reducedCost_def, sub_lt_zero]

/-- A column has nonnegative reduced cost if and only if its dual pricing weight is at most `1`. -/
theorem nonneg_reducedCost_iff [Finite V] {P Q : Set (Set V)} {γ μ : Set V → ℝ} {S : Finset V} :
    0 ≤ reducedCost P Q γ μ S ↔ pricingWeight P Q γ μ S ≤ 1 := by
  rw [reducedCost_def, sub_nonneg]

/-- Two subsets `S₁, S₂ : Finset V` activating the exact same parts in `P` and `Q` correspond to
identical master-problem columns and therefore have equal `pricingWeight`. -/
theorem pricingWeight_congr_of_activeParts_eq [Finite V] {P Q : Set (Set V)} {γ μ : Set V → ℝ}
    {S₁ S₂ : Finset V} (hP : activeParts P (S₁ : Set V) = activeParts P (S₂ : Set V))
    (hQ : activeParts Q (S₁ : Set V) = activeParts Q (S₂ : Set V)) :
    pricingWeight P Q γ μ S₁ = pricingWeight P Q γ μ S₂ := by
  simp only [pricingWeight_def]
  congr 1 <;> apply Finset.sum_congr _ (fun _ _ ↦ rfl) <;> ext <;> simp [hP, hQ]

/-- Two subsets `S₁, S₂ : Finset V` activating the exact same parts in `P` and `Q` have equal
`reducedCost`. -/
theorem reducedCost_congr_of_activeParts_eq [Finite V] {P Q : Set (Set V)} {γ μ : Set V → ℝ}
    {S₁ S₂ : Finset V} (hP : activeParts P (S₁ : Set V) = activeParts P (S₂ : Set V))
    (hQ : activeParts Q (S₁ : Set V) = activeParts Q (S₂ : Set V)) :
    reducedCost P Q γ μ S₁ = reducedCost P Q γ μ S₂ := by
  rw [reducedCost_def, reducedCost_def, pricingWeight_congr_of_activeParts_eq hP hQ]

/-- Existence of an improving column for the restricted master problem: there is an independent
set `S` of `G` outside the current column pool `pool` with strictly negative reduced cost. -/
def HasImprovingColumn [Finite V] (G : SimpleGraph V) (P Q : Set (Set V)) (γ μ : Set V → ℝ)
    (pool : Set (Finset V)) : Prop :=
  ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S ∉ pool ∧ reducedCost P Q γ μ S < 0

theorem hasImprovingColumn_def [Finite V] (G : SimpleGraph V) (P Q : Set (Set V))
    (γ μ : Set V → ℝ) (pool : Set (Finset V)) :
    HasImprovingColumn G P Q γ μ pool =
      (∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S ∉ pool ∧ reducedCost P Q γ μ S < 0) := rfl

@[simp]
theorem hasImprovingColumn_empty_iff [Finite V] {G : SimpleGraph V} {P Q : Set (Set V)}
    {γ μ : Set V → ℝ} :
    HasImprovingColumn G P Q γ μ ∅ ↔
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ reducedCost P Q γ μ S < 0 := by
  simp [HasImprovingColumn]

/-- Whenever every generated column in `pool` already has nonnegative reduced cost (as holds at any
dual-feasible optimal solution of the restricted master LP), `HasImprovingColumn` coincides with
the unrestricted existence of a negative-reduced-cost independent set. -/
theorem hasImprovingColumn_iff_of_forall_mem_nonneg [Finite V] {G : SimpleGraph V}
    {P Q : Set (Set V)} {γ μ : Set V → ℝ} {pool : Set (Finset V)}
    (hpool : ∀ S ∈ pool, 0 ≤ reducedCost P Q γ μ S) :
    HasImprovingColumn G P Q γ μ pool ↔
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ reducedCost P Q γ μ S < 0 := by
  refine ⟨fun ⟨S, hind, _, hrc⟩ ↦ ⟨S, hind, hrc⟩, fun ⟨S, hind, hrc⟩ ↦ ⟨S, hind, ?_, hrc⟩⟩
  intro hmem
  exact (hpool S hmem).not_gt hrc

end ReducedCost

/-! ### 2. Exact Algebraic WSSP-to-Pricing Reduction -/

section WSSPReduction

variable {V : Type*}

/-- On a nonempty vertex type `V`, `{Set.univ}` forms the indiscrete single-part partition of
`V`. -/
theorem isPartition_singleton_univ [Nonempty V] : Setoid.IsPartition ({Set.univ} : Set (Set V)) :=
  ⟨fun h ↦ Set.univ_nonempty.ne_empty (Set.mem_singleton_iff.mp h).symm,
   fun _ ↦ ⟨Set.univ, ⟨rfl, trivial⟩, fun _ hp ↦ hp.1⟩⟩

/-- Every part of `singletonPartition V` induces a clique in any simple graph `G`. -/
theorem isClique_of_mem_singletonPartition (G : SimpleGraph V) {p : Set V}
    (hp : p ∈ singletonPartition V) : G.IsClique p := by
  obtain ⟨v, rfl⟩ := mem_singletonPartition_iff.mp hp
  exact Set.subsingleton_singleton.pairwise _

/-- Sum over `activeParts (singletonPartition V) S` collapses to summing `γ {v}` over `v ∈ S`. -/
theorem sum_activeParts_singletonPartition [Finite V] (γ : Set V → ℝ) (S : Finset V) :
    ∑ p ∈ (Set.toFinite (activeParts (singletonPartition V) (S : Set V))).toFinset, γ p =
      ∑ v ∈ S, γ {v} := by
  classical
  have heq : (Set.toFinite (activeParts (singletonPartition V) (S : Set V))).toFinset =
      S.image (fun v : V ↦ ({v} : Set V)) := by
    ext p
    simp only [Set.Finite.mem_toFinset, mem_activeParts_iff, mem_singletonPartition_iff,
      Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨v, rfl⟩, w, ⟨hwS, hwp⟩⟩
      rw [Set.mem_singleton_iff.mp hwp] at hwS
      exact ⟨v, hwS, rfl⟩
    · rintro ⟨v, hvS, rfl⟩
      exact ⟨⟨v, rfl⟩, v, hvS, rfl⟩
  rw [heq, Finset.sum_image fun _ _ _ _ h ↦ Set.singleton_injective h]

/-- Dual `P`-weights `γ_v = w_v / (k - 1)` for reducing a Weighted Stable Set instance `(G, w, k)`
to DPCP pricing on `(G, singletonPartition V, {Set.univ})`. -/
noncomputable def wsspDualGamma [Finite V] (w : V → ℕ) (k : ℕ) (p : Set V) : ℝ :=
  ∑ v ∈ (Set.toFinite p).toFinset, (w v : ℝ) / ((k : ℝ) - 1)

theorem wsspDualGamma_def [Finite V] (w : V → ℕ) (k : ℕ) (p : Set V) :
    wsspDualGamma w k p = ∑ v ∈ (Set.toFinite p).toFinset, (w v : ℝ) / ((k : ℝ) - 1) := rfl

@[simp]
theorem wsspDualGamma_singleton [Finite V] (w : V → ℕ) (k : ℕ) (v : V) :
    wsspDualGamma w k {v} = (w v : ℝ) / ((k : ℝ) - 1) := by
  have hfin : (Set.toFinite ({v} : Set V)).toFinset = {v} := by ext; simp
  rw [wsspDualGamma_def, hfin, Finset.sum_singleton]

/-- For `1 ≤ k`, `wsspDualGamma w k` takes nonnegative values on all subsets `p : Set V`. -/
theorem wsspDualGamma_nonneg [Finite V] (w : V → ℕ) {k : ℕ} (hk : 1 ≤ k) (p : Set V) :
    0 ≤ wsspDualGamma w k p := by
  refine Finset.sum_nonneg fun v _ ↦ div_nonneg (Nat.cast_nonneg _) ?_
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- Zero dual `Q`-weights `μ = 0` used in the WSSP-to-pricing reduction. -/
def wsspDualMu : Set V → ℝ := fun _ ↦ 0

theorem wsspDualMu_def : (wsspDualMu : Set V → ℝ) = fun _ ↦ 0 := rfl

@[simp]
theorem wsspDualMu_apply (q : Set V) : wsspDualMu q = 0 := rfl

/-- Under `P = singletonPartition V`, `Q = {Set.univ}`, `γ = wsspDualGamma w k`, and
`μ = wsspDualMu`, the pricing weight of `S : Finset V` equals `(∑ v ∈ S, w v) / (k - 1)`. -/
theorem pricingWeight_wssp [Finite V] (w : V → ℕ) (k : ℕ) (S : Finset V) :
    pricingWeight (singletonPartition V) {Set.univ} (wsspDualGamma w k) wsspDualMu S =
      (∑ v ∈ S, (w v : ℝ)) / ((k : ℝ) - 1) := by
  rw [pricingWeight_def, sum_activeParts_singletonPartition, Finset.sum_div]
  simp

/-- Under the WSSP-to-pricing dual assignment, the reduced cost of `S : Finset V` is
`1 - (∑ v ∈ S, w v) / (k - 1)`. -/
theorem reducedCost_wssp [Finite V] (w : V → ℕ) (k : ℕ) (S : Finset V) :
    reducedCost (singletonPartition V) {Set.univ} (wsspDualGamma w k) wsspDualMu S =
      1 - (∑ v ∈ S, (w v : ℝ)) / ((k : ℝ) - 1) := by
  rw [reducedCost_def, pricingWeight_wssp]

/-- For integer vertex weights `w : V → ℕ` and integer threshold `k ≥ 2`, `S : Finset V` has
strictly negative reduced cost in the WSSP pricing instance if and only if `k ≤ ∑ v ∈ S, w v`. -/
theorem reducedCost_wssp_lt_zero_iff [Finite V] (w : V → ℕ) {k : ℕ} (hk : 2 ≤ k) (S : Finset V) :
    reducedCost (singletonPartition V) {Set.univ} (wsspDualGamma w k) wsspDualMu S < 0 ↔
      k ≤ ∑ v ∈ S, w v := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [reducedCost_wssp, sub_lt_zero, lt_div_iff₀ hk_pos, one_mul, ← hk_cast, ← Nat.cast_sum,
    Nat.cast_lt]
  omega

/-- Exact algebraic WSSP-to-pricing reduction: for any finite graph `G : SimpleGraph V`, vertex
weights `w : V → ℕ`, and integer threshold `k ≥ 2`, `G` admits an independent set with strictly
negative reduced cost under `(singletonPartition V, {Set.univ}, wsspDualGamma w k, wsspDualMu)` if
and only if `k ≤ G.maxIndepSetWeight w`. -/
theorem exists_isIndepSet_reducedCost_lt_zero_iff_le_maxIndepSetWeight [Finite V]
    (G : SimpleGraph V) (w : V → ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (∃ S : Finset V,
      G.IsIndepSet (S : Set V) ∧
        reducedCost (singletonPartition V) {Set.univ} (wsspDualGamma w k) wsspDualMu S < 0) ↔
      k ≤ G.maxIndepSetWeight w := by
  rw [G.le_maxIndepSetWeight_iff w]
  exact exists_congr fun S ↦ and_congr_right fun _ ↦ reducedCost_wssp_lt_zero_iff w hk S

end WSSPReduction

/-! ### 3. Pricing Integer Linear Program (`DPCP-PRI`) -/

section PricingILP

variable {V : Type*}

private lemma eq_zero_or_eq_one_of_mem_pair {n : ℕ} (hn : n ∈ ({0, 1} : Set ℕ)) :
    n = 0 ∨ n = 1 := by
  simpa using hn

/-- When every part `p ∈ P` induces a clique in `G`, the neighborhood-augmented set
`{v} ∪ (G.neighborSet v ∩ p)` is also a clique in `G` for every `v : V` and `p ∈ P`. -/
theorem isClique_singleton_union_neighborSet_inter {G : SimpleGraph V} {P : Set (Set V)}
    (hcliq : ∀ p ∈ P, G.IsClique p) (v : V) {p : Set V} (hp : p ∈ P) :
    G.IsClique ({v} ∪ (G.neighborSet v ∩ p)) := by
  rintro x (hx | ⟨hxv, hxp⟩) y (hy | ⟨hyv, hyp⟩) hne
  · exact False.elim (hne (hx.trans hy.symm))
  · exact hx.symm ▸ hyv
  · exact hy.symm ▸ hxv.symm
  · exact hcliq p hp hxp hyp hne

/-- Every edge `{u, v}` of `G` is covered either by a part `p ∈ P` containing both `u` and `v`, or
by the clique `{u} ∪ (G.neighborSet u ∩ p)` for the distinct part `p = partOf hP v ≠ partOf hP u`.
-/
theorem edge_mem_part_or_singleton_union_neighborSet_inter {G : SimpleGraph V} {P : Set (Set V)}
    (hP : Setoid.IsPartition P) {u v : V} (hadj : G.Adj u v) :
    (∃ p ∈ P, u ∈ p ∧ v ∈ p) ∨
      ∃ p ∈ P, p ≠ partOf hP u ∧
        u ∈ {u} ∪ (G.neighborSet u ∩ p) ∧ v ∈ {u} ∪ (G.neighborSet u ∩ p) := by
  by_cases heq : partOf hP v = partOf hP u
  · exact Or.inl ⟨partOf hP u, partOf_mem hP u, mem_partOf hP u, heq ▸ mem_partOf hP v⟩
  · exact Or.inr ⟨partOf hP v, partOf_mem hP v, heq, Or.inl rfl, Or.inr ⟨hadj, mem_partOf hP v⟩⟩

private lemma sum_le_one_of_isClique_of_isIndepSet [Finite V] {G : SimpleGraph V} {s : V → ℕ}
    (hs_bin : ∀ v : V, s v ∈ ({0, 1} : Set ℕ)) (hind : G.IsIndepSet {v : V | s v = 1})
    {C : Set V} (hC : G.IsClique C) :
    ∑ v ∈ (Set.toFinite C).toFinset, s v ≤ 1 := by
  classical
  let T : Finset V := (Set.toFinite C).toFinset
  have hsum : ∑ v ∈ T, s v = (T.filter fun v ↦ s v = 1).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases eq_zero_or_eq_one_of_mem_pair (hs_bin v) with h | h <;> simp [h]
  rw [hsum]
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  simp only [Finset.mem_filter, T, Set.Finite.mem_toFinset] at hu hv
  by_contra hne
  exact hind hu.2 hv.2 hne (hC hu.1 hv.1 hne)

/-- Under `hP : Setoid.IsPartition P` and `hcliq : ∀ p ∈ P, G.IsClique p`, a binary assignment
`s : V → ℕ` satisfies the `P`-part and cross-part neighborhood clique inequalities of `DPCP-PRI`
if and only if `{v : V | s v = 1}` is an independent set in `G`. -/
theorem pricingCliqueConstraints_iff_isIndepSet [Finite V] {G : SimpleGraph V} {P : Set (Set V)}
    (hP : Setoid.IsPartition P) (hcliq : ∀ p ∈ P, G.IsClique p) {s : V → ℕ}
    (hs_bin : ∀ v : V, s v ∈ ({0, 1} : Set ℕ)) :
    ((∀ p ∈ P, ∑ v ∈ (Set.toFinite p).toFinset, s v ≤ 1) ∧
      (∀ v : V, ∀ p ∈ P, p ≠ partOf hP v →
        s v + ∑ u ∈ (Set.toFinite (G.neighborSet v ∩ p)).toFinset, s u ≤ 1)) ↔
      G.IsIndepSet {v : V | s v = 1} := by
  classical
  refine ⟨fun ⟨h1, h2⟩ u hu v hv hne hadj ↦ ?_, fun hind ↦ ⟨?_, ?_⟩⟩
  · rw [Set.mem_ofPred_eq] at hu hv
    rcases edge_mem_part_or_singleton_union_neighborSet_inter hP hadj with
      ⟨p, hp, hup, hvp⟩ | ⟨p, hp, hneP, -, hv_mem⟩
    · have hsub : ({u, v} : Finset V) ⊆ (Set.toFinite p).toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (Set.Finite.mem_toFinset _).mpr hup
        · rw [Finset.mem_singleton.mp hx']; exact (Set.Finite.mem_toFinset _).mpr hvp
      have hle := (Finset.sum_le_sum_of_subset hsub).trans (h1 p hp)
      rw [Finset.sum_pair hne, hu, hv] at hle
      omega
    · rcases hv_mem with rfl | hvn
      · exact hne rfl
      · have hv_fin : v ∈ (Set.toFinite (G.neighborSet u ∩ p)).toFinset :=
          (Set.Finite.mem_toFinset _).mpr hvn
        have hv_le : s v ≤ ∑ w ∈ (Set.toFinite (G.neighborSet u ∩ p)).toFinset, s w :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv_fin
        have hle := h2 u p hp hneP
        omega
  · exact fun p hp ↦ sum_le_one_of_isClique_of_isIndepSet hs_bin hind (hcliq p hp)
  · intro v p hp _
    have hnot : v ∉ (Set.toFinite (G.neighborSet v ∩ p)).toFinset := by simp
    have hfin : (Set.toFinite ({v} ∪ (G.neighborSet v ∩ p))).toFinset =
        insert v (Set.toFinite (G.neighborSet v ∩ p)).toFinset := by ext; simp
    rw [← Finset.sum_insert hnot, ← hfin]
    exact sum_le_one_of_isClique_of_isIndepSet hs_bin hind
      (isClique_singleton_union_neighborSet_inter hcliq v hp)

/-- Feasibility predicate for the binary pricing integer linear program `DPCP-PRI` with vertex
decision variables `s : V → ℕ` and `Q`-part activation variables `z : Set V → ℕ`. -/
def IsDPCPPRIFeasible [Finite V] (G : SimpleGraph V) {P Q : Set (Set V)}
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) (s : V → ℕ) (z : Set V → ℕ) : Prop :=
  (∀ v : V, s v ∈ ({0, 1} : Set ℕ)) ∧
    (∀ q ∈ Q, z q ∈ ({0, 1} : Set ℕ)) ∧
    (∀ p ∈ P, ∑ v ∈ (Set.toFinite p).toFinset, s v ≤ 1) ∧
    (∀ v : V, ∀ p ∈ P, p ≠ partOf hP v →
      s v + ∑ u ∈ (Set.toFinite (G.neighborSet v ∩ p)).toFinset, s u ≤ 1) ∧
    (∀ v : V, s v ≤ z (partOf hQ v))

theorem isDPCPPRIFeasible_def [Finite V] (G : SimpleGraph V) {P Q : Set (Set V)}
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) (s : V → ℕ) (z : Set V → ℕ) :
    IsDPCPPRIFeasible G hP hQ s z =
      ((∀ v : V, s v ∈ ({0, 1} : Set ℕ)) ∧
        (∀ q ∈ Q, z q ∈ ({0, 1} : Set ℕ)) ∧
        (∀ p ∈ P, ∑ v ∈ (Set.toFinite p).toFinset, s v ≤ 1) ∧
        (∀ v : V, ∀ p ∈ P, p ≠ partOf hP v →
          s v + ∑ u ∈ (Set.toFinite (G.neighborSet v ∩ p)).toFinset, s u ≤ 1) ∧
        (∀ v : V, s v ≤ z (partOf hQ v))) := rfl

/-- Objective function `∑_{p ∈ P} γ_p ∑_{v ∈ p} s_v - ∑_{q ∈ Q} μ_q z_q` of `DPCP-PRI`. -/
noncomputable def dpcpPRIObjective [Finite V] (P Q : Set (Set V)) (γ μ : Set V → ℝ)
    (s : V → ℕ) (z : Set V → ℕ) : ℝ :=
  ∑ p ∈ (Set.toFinite P).toFinset,
    γ p * (∑ v ∈ (Set.toFinite p).toFinset, (s v : ℝ)) -
    ∑ q ∈ (Set.toFinite Q).toFinset, μ q * (z q : ℝ)

theorem dpcpPRIObjective_def [Finite V] (P Q : Set (Set V)) (γ μ : Set V → ℝ)
    (s : V → ℕ) (z : Set V → ℕ) :
    dpcpPRIObjective P Q γ μ s z =
      ∑ p ∈ (Set.toFinite P).toFinset,
        γ p * (∑ v ∈ (Set.toFinite p).toFinset, (s v : ℝ)) -
        ∑ q ∈ (Set.toFinite Q).toFinset, μ q * (z q : ℝ) := rfl

/-- Binary vertex-membership indicator `s_v ∈ {0, 1}` of `S : Finset V` for `DPCP-PRI`. -/
noncomputable def pricingIndicatorS (S : Finset V) (v : V) : ℕ := by
  classical exact if v ∈ S then 1 else 0

theorem pricingIndicatorS_mem_pair (S : Finset V) (v : V) :
    pricingIndicatorS S v ∈ ({0, 1} : Set ℕ) := by
  classical simp only [pricingIndicatorS]; split_ifs <;> simp

@[simp]
theorem pricingIndicatorS_eq_one_iff {S : Finset V} {v : V} :
    pricingIndicatorS S v = 1 ↔ v ∈ S := by
  classical simp [pricingIndicatorS]

/-- Binary part-intersection indicator `z_q ∈ {0, 1}` of `S : Finset V` for `DPCP-PRI`. -/
noncomputable def pricingIndicatorZ (S : Finset V) (q : Set V) : ℕ := by
  classical exact if ((S : Set V) ∩ q).Nonempty then 1 else 0

theorem pricingIndicatorZ_mem_pair (S : Finset V) (q : Set V) :
    pricingIndicatorZ S q ∈ ({0, 1} : Set ℕ) := by
  classical simp only [pricingIndicatorZ]; split_ifs <;> simp

@[simp]
theorem pricingIndicatorZ_eq_one_iff {S : Finset V} {q : Set V} :
    pricingIndicatorZ S q = 1 ↔ ((S : Set V) ∩ q).Nonempty := by
  classical simp [pricingIndicatorZ]

/-- Support finset `{v : V | s v = 1}` induced by a vertex assignment `s : V → ℕ`. -/
noncomputable def pricingSupport [Finite V] (s : V → ℕ) : Finset V :=
  (Set.toFinite {v : V | s v = 1}).toFinset

@[simp]
theorem mem_pricingSupport_iff [Finite V] {s : V → ℕ} {v : V} :
    v ∈ pricingSupport s ↔ s v = 1 := by
  simp [pricingSupport]

@[simp]
theorem coe_pricingSupport [Finite V] (s : V → ℕ) :
    (pricingSupport s : Set V) = {v : V | s v = 1} := by
  ext; simp

@[simp]
theorem pricingSupport_pricingIndicatorS [Finite V] (S : Finset V) :
    pricingSupport (pricingIndicatorS S) = S := by
  ext; simp

private lemma dpcpPRI_firstSum_eq [Finite V] {P : Set (Set V)} (γ : Set V → ℝ) {s : V → ℕ}
    (hs_bin : ∀ v : V, s v ∈ ({0, 1} : Set ℕ))
    (hs_part : ∀ p ∈ P, ∑ v ∈ (Set.toFinite p).toFinset, s v ≤ 1) :
    ∑ p ∈ (Set.toFinite P).toFinset, γ p * (∑ v ∈ (Set.toFinite p).toFinset, (s v : ℝ)) =
      ∑ p ∈ (Set.toFinite (activeParts P (pricingSupport s : Set V))).toFinset, γ p := by
  classical
  have hsub : (Set.toFinite (activeParts P (pricingSupport s : Set V))).toFinset ⊆
      (Set.toFinite P).toFinset := by
    intro p hp; simp only [Set.Finite.mem_toFinset] at hp ⊢; exact hp.1
  rw [← Finset.inter_eq_right.mpr hsub, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpP : p ∈ P := (Set.Finite.mem_toFinset _).mp hp
  split_ifs with hact
  · obtain ⟨_, w, hwS, hwp⟩ := (Set.Finite.mem_toFinset _).mp hact
    have hw1 : s w = 1 := by simpa using hwS
    have hw_fin : w ∈ (Set.toFinite p).toFinset := (Set.Finite.mem_toFinset _).mpr hwp
    have hge : 1 ≤ ∑ v ∈ (Set.toFinite p).toFinset, s v :=
      hw1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw_fin
    have heq : ∑ v ∈ (Set.toFinite p).toFinset, s v = 1 := le_antisymm (hs_part p hpP) hge
    rw [← Nat.cast_sum, heq, Nat.cast_one, mul_one]
  · have hzero : ∀ v ∈ (Set.toFinite p).toFinset, (s v : ℝ) = 0 := fun v hv ↦ by
      have hvp : v ∈ p := (Set.Finite.mem_toFinset _).mp hv
      rcases eq_zero_or_eq_one_of_mem_pair (hs_bin v) with h0 | h1
      · simp [h0]
      · exfalso
        exact hact ((Set.Finite.mem_toFinset _).mpr ⟨hpP, v, by simpa using h1, hvp⟩)
    rw [Finset.sum_eq_zero hzero, mul_zero]

/-- For every independent set `S : Finset V` of `G`, its binary indicators
`(pricingIndicatorS S, pricingIndicatorZ S)` form a feasible solution of `DPCP-PRI`. -/
theorem isDPCPPRIFeasible_pricingIndicator [Finite V] {G : SimpleGraph V} {P Q : Set (Set V)}
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) (hcliq : ∀ p ∈ P, G.IsClique p)
    {S : Finset V} (hind : G.IsIndepSet (S : Set V)) :
    IsDPCPPRIFeasible G hP hQ (pricingIndicatorS S) (pricingIndicatorZ S) := by
  have hs_bin := pricingIndicatorS_mem_pair S
  have hind' : G.IsIndepSet {v : V | pricingIndicatorS S v = 1} := by simpa using hind
  obtain ⟨h1, h2⟩ := (pricingCliqueConstraints_iff_isIndepSet hP hcliq hs_bin).mpr hind'
  refine ⟨hs_bin, fun q _ ↦ pricingIndicatorZ_mem_pair S q, h1, h2, fun v ↦ ?_⟩
  rcases eq_zero_or_eq_one_of_mem_pair (hs_bin v) with h0 | h1
  · rw [h0]; exact Nat.zero_le _
  · have hvS : v ∈ S := pricingIndicatorS_eq_one_iff.mp h1
    have hz1 : pricingIndicatorZ S (partOf hQ v) = 1 :=
      pricingIndicatorZ_eq_one_iff.mpr ⟨v, hvS, mem_partOf hQ v⟩
    omega

/-- Under `hcliq : ∀ p ∈ P, G.IsClique p`, the `DPCP-PRI` objective at
`(pricingIndicatorS S, pricingIndicatorZ S)` equals `pricingWeight P Q γ μ S` for any independent
set `S : Finset V`. -/
theorem dpcpPRIObjective_pricingIndicator [Finite V] {G : SimpleGraph V} {P Q : Set (Set V)}
    (hcliq : ∀ p ∈ P, G.IsClique p) (γ μ : Set V → ℝ) {S : Finset V}
    (hind : G.IsIndepSet (S : Set V)) :
    dpcpPRIObjective P Q γ μ (pricingIndicatorS S) (pricingIndicatorZ S) =
      pricingWeight P Q γ μ S := by
  classical
  have hs_bin := pricingIndicatorS_mem_pair S
  have hind' : G.IsIndepSet {v : V | pricingIndicatorS S v = 1} := by simpa using hind
  have hs_part : ∀ p ∈ P, ∑ v ∈ (Set.toFinite p).toFinset, pricingIndicatorS S v ≤ 1 :=
    fun p hp ↦ sum_le_one_of_isClique_of_isIndepSet hs_bin hind' (hcliq p hp)
  rw [dpcpPRIObjective_def, pricingWeight_def, dpcpPRI_firstSum_eq γ hs_bin hs_part,
    pricingSupport_pricingIndicatorS]
  congr 1
  have hsub : (Set.toFinite (activeParts Q (S : Set V))).toFinset ⊆ (Set.toFinite Q).toFinset := by
    intro q hq; simp only [Set.Finite.mem_toFinset] at hq ⊢; exact hq.1
  rw [← Finset.inter_eq_right.mpr hsub, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqQ : q ∈ Q := (Set.Finite.mem_toFinset _).mp hq
  split_ifs with hact
  · obtain ⟨_, hnon⟩ := (Set.Finite.mem_toFinset _).mp hact
    rw [pricingIndicatorZ_eq_one_iff.mpr hnon, Nat.cast_one, mul_one]
  · rcases eq_zero_or_eq_one_of_mem_pair (pricingIndicatorZ_mem_pair S q) with h0 | h1
    · rw [h0, Nat.cast_zero, mul_zero]
    · exfalso
      exact hact ((Set.Finite.mem_toFinset _).mpr ⟨hqQ, pricingIndicatorZ_eq_one_iff.mp h1⟩)

/-- Every feasible solution `(s, z)` of `DPCP-PRI` induces an independent set `pricingSupport s` in
`G`. -/
theorem isIndepSet_pricingSupport [Finite V] {G : SimpleGraph V} {P Q : Set (Set V)}
    {hP : Setoid.IsPartition P} {hQ : Setoid.IsPartition Q} (hcliq : ∀ p ∈ P, G.IsClique p)
    {s : V → ℕ} {z : Set V → ℕ} (hfeas : IsDPCPPRIFeasible G hP hQ s z) :
    G.IsIndepSet (pricingSupport s : Set V) := by
  rw [coe_pricingSupport]
  exact (pricingCliqueConstraints_iff_isIndepSet hP hcliq hfeas.1).mp ⟨hfeas.2.2.1, hfeas.2.2.2.1⟩

/-- When `∀ q ∈ Q, 0 ≤ μ q`, any feasible solution `(s, z)` of `DPCP-PRI` has objective bounded
above by `pricingWeight P Q γ μ (pricingSupport s)`. -/
theorem dpcpPRIObjective_le_pricingWeight_pricingSupport [Finite V] {G : SimpleGraph V}
    {P Q : Set (Set V)} {hP : Setoid.IsPartition P} {hQ : Setoid.IsPartition Q}
    {γ μ : Set V → ℝ} (hμ : ∀ q ∈ Q, 0 ≤ μ q) {s : V → ℕ} {z : Set V → ℕ}
    (hfeas : IsDPCPPRIFeasible G hP hQ s z) :
    dpcpPRIObjective P Q γ μ s z ≤ pricingWeight P Q γ μ (pricingSupport s) := by
  rcases hfeas with ⟨hs_bin, hz_bin, hs_part, -, hsz⟩
  rw [dpcpPRIObjective_def, pricingWeight_def, dpcpPRI_firstSum_eq γ hs_bin hs_part]
  refine sub_le_sub_left ?_ _
  have hsub : (Set.toFinite (activeParts Q (pricingSupport s : Set V))).toFinset ⊆
      (Set.toFinite Q).toFinset := by
    intro q hq; simp only [Set.Finite.mem_toFinset] at hq ⊢; exact hq.1
  have hsum_le :
      ∑ q ∈ (Set.toFinite (activeParts Q (pricingSupport s : Set V))).toFinset,
        μ q * (z q : ℝ) ≤
      ∑ q ∈ (Set.toFinite Q).toFinset, μ q * (z q : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦
      mul_nonneg (hμ q ((Set.Finite.mem_toFinset _).mp hq)) (Nat.cast_nonneg (z q))
  refine le_trans ?_ hsum_le
  refine Finset.sum_le_sum fun q hq ↦ ?_
  obtain ⟨hqQ, v, hvS, hvq⟩ := (Set.Finite.mem_toFinset _).mp hq
  have hv1 : s v = 1 := by simpa using hvS
  have hpart : partOf hQ v = q := partOf_eq_of_mem hQ hqQ hvq
  have hz_ge : 1 ≤ z q := by have := hsz v; rw [hv1, hpart] at this; exact this
  have hz1 : z q = 1 := by
    rcases eq_zero_or_eq_one_of_mem_pair (hz_bin q hqQ) with h0 | h1 <;> omega
  rw [hz1, Nat.cast_one, mul_one]

/-- Exact equivalence between the integer linear program `DPCP-PRI` and the DPCP pricing problem:
under `hP : Setoid.IsPartition P`, `hQ : Setoid.IsPartition Q`, `hcliq : ∀ p ∈ P, G.IsClique p`,
and nonnegative dual `Q`-weights `∀ q ∈ Q, 0 ≤ μ q`, `DPCP-PRI` admits a feasible solution with
objective strictly exceeding `1` if and only if `G` admits an independent set with strictly
negative reduced cost. -/
theorem exists_isDPCPPRIFeasible_iff_exists_reducedCost_lt_zero [Finite V] {G : SimpleGraph V}
    {P Q : Set (Set V)} (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    (hcliq : ∀ p ∈ P, G.IsClique p) {γ μ : Set V → ℝ} (hμ : ∀ q ∈ Q, 0 ≤ μ q) :
    (∃ s : V → ℕ, ∃ z : Set V → ℕ,
      IsDPCPPRIFeasible G hP hQ s z ∧ 1 < dpcpPRIObjective P Q γ μ s z) ↔
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ reducedCost P Q γ μ S < 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, z, hfeas, hobj⟩
    refine ⟨pricingSupport s, isIndepSet_pricingSupport hcliq hfeas, reducedCost_lt_zero_iff.mpr
      (hobj.trans_le (dpcpPRIObjective_le_pricingWeight_pricingSupport hμ hfeas))⟩
  · rintro ⟨S, hind, hrc⟩
    refine ⟨pricingIndicatorS S, pricingIndicatorZ S,
      isDPCPPRIFeasible_pricingIndicator hP hQ hcliq hind, ?_⟩
    rw [dpcpPRIObjective_pricingIndicator hcliq γ μ hind]
    exact reducedCost_lt_zero_iff.mp hrc

end PricingILP

/-! ### 4. WSSP-Based Fixed-Weight Pricing Bounds and Safe Termination Criterion -/

section FixedWeightBounds

variable {V : Type*}

/-- Fixed-weight lower-bound functional `w_{PQ}(S) = ∑_{v ∈ S} (γ_{P(v)} - μ_{Q(v)})` assigning
each vertex `v` static weight `γ (partOf hP v) - μ (partOf hQ v)`. -/
noncomputable def fixedWeightPQ {P Q : Set (Set V)} (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) (γ μ : Set V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, (γ (partOf hP v) - μ (partOf hQ v))

theorem fixedWeightPQ_def {P Q : Set (Set V)} (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) (γ μ : Set V → ℝ) (S : Finset V) :
    fixedWeightPQ hP hQ γ μ S = ∑ v ∈ S, (γ (partOf hP v) - μ (partOf hQ v)) := rfl

@[simp]
theorem fixedWeightPQ_empty {P Q : Set (Set V)} (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) (γ μ : Set V → ℝ) :
    fixedWeightPQ hP hQ γ μ ∅ = 0 := by
  simp [fixedWeightPQ]

/-- Fixed-weight upper-bound functional `w_P(S) = ∑_{v ∈ S} γ_{P(v)}` ignoring dual `Q`-penalties.
-/
noncomputable def fixedWeightP {P : Set (Set V)} (hP : Setoid.IsPartition P)
    (γ : Set V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, γ (partOf hP v)

theorem fixedWeightP_def {P : Set (Set V)} (hP : Setoid.IsPartition P)
    (γ : Set V → ℝ) (S : Finset V) :
    fixedWeightP hP γ S = ∑ v ∈ S, γ (partOf hP v) := rfl

@[simp]
theorem fixedWeightP_empty {P : Set (Set V)} (hP : Setoid.IsPartition P) (γ : Set V → ℝ) :
    fixedWeightP hP γ ∅ = 0 := by
  simp [fixedWeightP]

/-- When `P` partitions `V` into cliques of `G`, every independent set `S : Finset V` meets each
part of `P` in at most one vertex, so `∑_{p ∈ P(S)} γ_p = w_P(S)`. -/
theorem sum_activeParts_eq_fixedWeightP [Finite V] {G : SimpleGraph V} {P : Set (Set V)}
    (hP : Setoid.IsPartition P) (hcliq : ∀ p ∈ P, G.IsClique p) (γ : Set V → ℝ) {S : Finset V}
    (hind : G.IsIndepSet (S : Set V)) :
    ∑ p ∈ (Set.toFinite (activeParts P (S : Set V))).toFinset, γ p = fixedWeightP hP γ S := by
  classical
  have heq : (Set.toFinite (activeParts P (S : Set V))).toFinset = S.image (partOf hP) := by
    ext p
    simp [activeParts_eq_image_partOf hP]
  have hinj : Set.InjOn (partOf hP) (S : Set V) := fun u hu v hv huv ↦ by
    by_contra hne
    exact hind hu hv hne
      (hcliq (partOf hP v) (partOf_mem hP v) (huv ▸ mem_partOf hP u) (mem_partOf hP v) hne)
  rw [heq, Finset.sum_image hinj, fixedWeightP_def]

private lemma sum_image_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    (S : Finset α) (g : α → β) {f : β → ℝ} (hf : ∀ x ∈ S, 0 ≤ f (g x)) :
    ∑ b ∈ S.image g, f b ≤ ∑ x ∈ S, f (g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    have hs : ∀ x ∈ s, 0 ≤ f (g x) := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have ha0 : 0 ≤ f (g a) := hf a (Finset.mem_insert_self a s)
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      exact (ih hs).trans (le_add_of_nonneg_left ha0)
    · rw [Finset.sum_insert hmem]
      exact add_le_add_right (ih hs) _

/-- Lower bound `w_{PQ}(S) ≤ w(S)` for any independent set `S : Finset V` when `P` partitions `V`
into cliques of `G` and `∀ q ∈ Q, 0 ≤ μ q`. -/
theorem fixedWeightPQ_le_pricingWeight [Finite V] {G : SimpleGraph V} {P Q : Set (Set V)}
    (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q) (hcliq : ∀ p ∈ P, G.IsClique p)
    {γ μ : Set V → ℝ} (hμ : ∀ q ∈ Q, 0 ≤ μ q) {S : Finset V} (hind : G.IsIndepSet (S : Set V)) :
    fixedWeightPQ hP hQ γ μ S ≤ pricingWeight P Q γ μ S := by
  classical
  rw [pricingWeight_def, sum_activeParts_eq_fixedWeightP hP hcliq γ hind, fixedWeightPQ_def,
    Finset.sum_sub_distrib, ← fixedWeightP_def]
  have heq : (Set.toFinite (activeParts Q (S : Set V))).toFinset = S.image (partOf hQ) := by
    ext q
    simp [activeParts_eq_image_partOf hQ]
  rw [heq]
  exact sub_le_sub_left (sum_image_le_sum_of_nonneg S (partOf hQ)
    fun v _ ↦ hμ (partOf hQ v) (partOf_mem hQ v)) _

/-- Upper bound `w(S) ≤ w_P(S)` for any independent set `S : Finset V` when `P` partitions `V`
into cliques of `G` and `∀ q ∈ Q, 0 ≤ μ q`. -/
theorem pricingWeight_le_fixedWeightP [Finite V] {G : SimpleGraph V} {P Q : Set (Set V)}
    (hP : Setoid.IsPartition P) (hcliq : ∀ p ∈ P, G.IsClique p) {γ μ : Set V → ℝ}
    (hμ : ∀ q ∈ Q, 0 ≤ μ q) {S : Finset V} (hind : G.IsIndepSet (S : Set V)) :
    pricingWeight P Q γ μ S ≤ fixedWeightP hP γ S := by
  rw [pricingWeight_def, sum_activeParts_eq_fixedWeightP hP hcliq γ hind]
  have hnonneg : 0 ≤ ∑ q ∈ (Set.toFinite (activeParts Q (S : Set V))).toFinset, μ q :=
    Finset.sum_nonneg fun q hq ↦ hμ q ((Set.Finite.mem_toFinset _).mp hq).1
  linarith

/-- Sufficient negative-reduced-cost certificate via `w_{PQ}`: if an independent set `S` satisfies
`1 < fixedWeightPQ hP hQ γ μ S`, then `reducedCost P Q γ μ S < 0`. -/
theorem reducedCost_lt_zero_of_one_lt_fixedWeightPQ [Finite V] {G : SimpleGraph V}
    {P Q : Set (Set V)} (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    (hcliq : ∀ p ∈ P, G.IsClique p) {γ μ : Set V → ℝ} (hμ : ∀ q ∈ Q, 0 ≤ μ q) {S : Finset V}
    (hind : G.IsIndepSet (S : Set V)) (hgt : 1 < fixedWeightPQ hP hQ γ μ S) :
    reducedCost P Q γ μ S < 0 :=
  reducedCost_lt_zero_iff.mpr (hgt.trans_le (fixedWeightPQ_le_pricingWeight hP hQ hcliq hμ hind))

/-- Greedy intra-`Q` extension monotonicity: extending `S ⊆ S'` using only vertices from `Q`-parts
already active in `S` (`activeParts Q S' ⊆ activeParts Q S`) cannot decrease `pricingWeight`
whenever `∀ p ∈ P, 0 ≤ γ p`. -/
theorem pricingWeight_le_of_subset_of_activeParts_subset [Finite V] {P Q : Set (Set V)}
    {γ μ : Set V → ℝ} (hγ : ∀ p ∈ P, 0 ≤ γ p) {S S' : Finset V} (hSS' : S ⊆ S')
    (hQsub : activeParts Q (S' : Set V) ⊆ activeParts Q (S : Set V)) :
    pricingWeight P Q γ μ S ≤ pricingWeight P Q γ μ S' := by
  have hQeq : activeParts Q (S : Set V) = activeParts Q (S' : Set V) :=
    Set.Subset.antisymm (activeParts_mono (Finset.coe_subset.mpr hSS')) hQsub
  have hQfin : (Set.toFinite (activeParts Q (S : Set V))).toFinset =
      (Set.toFinite (activeParts Q (S' : Set V))).toFinset := by ext; simp [hQeq]
  have hPsub : (Set.toFinite (activeParts P (S : Set V))).toFinset ⊆
      (Set.toFinite (activeParts P (S' : Set V))).toFinset := by
    intro p hp
    simp only [Set.Finite.mem_toFinset] at hp ⊢
    exact activeParts_mono (Finset.coe_subset.mpr hSS') hp
  rw [pricingWeight_def, pricingWeight_def, hQfin]
  exact sub_le_sub_right (Finset.sum_le_sum_of_subset_of_nonneg hPsub
    fun p hp _ ↦ hγ p ((Set.Finite.mem_toFinset _).mp hp).1) _

/-- Exact marginal gain of greedy intra-`Q` extension on an independent set `S'` when `P`
partitions `V` into cliques of `G`: every vertex `v ∈ S' \ S` contributes `γ (partOf hP v)` with
zero extra `Q`-penalty. -/
theorem pricingWeight_eq_add_sum_sdiff_of_activeParts_subset [Finite V] {G : SimpleGraph V}
    {P Q : Set (Set V)} (hP : Setoid.IsPartition P) (hcliq : ∀ p ∈ P, G.IsClique p)
    (γ μ : Set V → ℝ) {S S' : Finset V} (hSS' : S ⊆ S') (hind : G.IsIndepSet (S' : Set V))
    (hQsub : activeParts Q (S' : Set V) ⊆ activeParts Q (S : Set V)) :
    pricingWeight P Q γ μ S' = pricingWeight P Q γ μ S +
      ∑ v ∈ (Set.toFinite ((S' : Set V) \ (S : Set V))).toFinset, γ (partOf hP v) := by
  classical
  have hindS : G.IsIndepSet (S : Set V) := hind.mono (Finset.coe_subset.mpr hSS')
  have hQeq : activeParts Q (S : Set V) = activeParts Q (S' : Set V) :=
    Set.Subset.antisymm (activeParts_mono (Finset.coe_subset.mpr hSS')) hQsub
  have hQfin : (Set.toFinite (activeParts Q (S : Set V))).toFinset =
      (Set.toFinite (activeParts Q (S' : Set V))).toFinset := by ext; simp [hQeq]
  have hsdiff : (Set.toFinite ((S' : Set V) \ (S : Set V))).toFinset = S' \ S := by ext; simp
  rw [pricingWeight_def, pricingWeight_def, sum_activeParts_eq_fixedWeightP hP hcliq γ hind,
    sum_activeParts_eq_fixedWeightP hP hcliq γ hindS, hQfin, hsdiff, fixedWeightP_def,
    fixedWeightP_def, ← Finset.sum_sdiff hSS']
  ring

/-- Safe column-generation termination certificate: if every independent set `S : Finset V`
satisfies `fixedWeightP hP γ S ≤ 1` (equivalently, the maximum-weight independent set under `w_P`
has weight at most `1`), then every independent set has nonnegative reduced cost. -/
theorem nonneg_reducedCost_of_forall_fixedWeightP_le_one [Finite V] {G : SimpleGraph V}
    {P Q : Set (Set V)} (hP : Setoid.IsPartition P) (hcliq : ∀ p ∈ P, G.IsClique p)
    {γ μ : Set V → ℝ} (hμ : ∀ q ∈ Q, 0 ≤ μ q)
    (hterm : ∀ S : Finset V, G.IsIndepSet (S : Set V) → fixedWeightP hP γ S ≤ 1)
    {S : Finset V} (hind : G.IsIndepSet (S : Set V)) :
    0 ≤ reducedCost P Q γ μ S :=
  nonneg_reducedCost_iff.mpr ((pricingWeight_le_fixedWeightP hP hcliq hμ hind).trans (hterm S hind))

/-- Corollary of safe termination: when `fixedWeightP hP γ S ≤ 1` holds for all independent sets
`S`, no improving column exists for any column pool `pool`. -/
theorem not_hasImprovingColumn_of_forall_fixedWeightP_le_one [Finite V] {G : SimpleGraph V}
    {P Q : Set (Set V)} (hP : Setoid.IsPartition P) (hcliq : ∀ p ∈ P, G.IsClique p)
    {γ μ : Set V → ℝ} (hμ : ∀ q ∈ Q, 0 ≤ μ q) (pool : Set (Finset V))
    (hterm : ∀ S : Finset V, G.IsIndepSet (S : Set V) → fixedWeightP hP γ S ≤ 1) :
    ¬ HasImprovingColumn G P Q γ μ pool := by
  rintro ⟨S, hind, -, hrc⟩
  exact (nonneg_reducedCost_of_forall_fixedWeightP_le_one hP hcliq hμ hterm hind).not_gt hrc

end FixedWeightBounds

end Papers.arxiv_2610_09154
