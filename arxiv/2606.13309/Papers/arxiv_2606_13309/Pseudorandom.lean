module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Meiqin Wei, Gang Yang, "A
   complete solution to the biased Alon-Krivelevich-Spencer-Szabó criterion problem for the
   discrepancy game", arXiv:2606.13309, https://arxiv.org/abs/2606.13309. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13309.MainTheorem
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudorandom Graph Application

This module formalizes the biased pseudorandom graph application on the edge set of the complete
graph $K_n$ under standard Lean axioms. Applying the general finite-board discrepancy criterion
(`balancerGameWins_potential_le_one`) to an auxiliary hypergraph consisting of vertex stars and
disjoint $k$-by-$k$ bipartite edge sets (for $k = \lceil \eta n \rceil$), followed by a
double-counting averaging argument over $k$-subsets, yields a winning strategy for Balancer whose
claimed graph $G_B$ is near-regular around degree $\rho (n - 1)$ and has edge density within
$\eta$ of $\rho = p / (p + q)$ between all pairs of disjoint vertex sets of size at least
$\eta n$.

## Main declarations

- `Papers.arxiv_2606_13309.completeEdgeBoard`, `Papers.arxiv_2606_13309.claimedGraph`,
  `Papers.arxiv_2606_13309.bipartiteEdgeCount`: edge board of $K_n$, the subgraph `SimpleGraph`
  formed by Balancer's claimed edges, and the bipartite edge count $e_G(S, T)$.
- `Papers.arxiv_2606_13309.starEdges`, `Papers.arxiv_2606_13309.bipartiteEdges`,
  `Papers.arxiv_2606_13309.auxEdges`: star hyperedges $F_v$, bipartite hyperedges $F_{S,T}$,
  and the auxiliary edge family for the edge game on $K_n$.
- `Papers.arxiv_2606_13309.choose_le_exp_div`: binomial upper bound
  $\binom{n}{k} \le (e n / k)^k$ for $1 \le k \le n$.
- `Papers.arxiv_2606_13309.sum_powersetCard_bipartiteEdgeCount`,
  `Papers.arxiv_2606_13309.abs_bipartiteEdgeCount_div_sub_le_of_powersetCard`: double-counting
  averaging identity over $k$-subsets $S' \subseteq S$, $T' \subseteq T$ and the resulting
  large-set density transfer bound.
- `Papers.arxiv_2606_13309.pseudorandom_graph_game_absorbed` and
  `Papers.arxiv_2606_13309.pseudorandom_graph_game`: full pseudorandom graph theorem on $K_n$
  in both $O_{p,q}(1)$-explicit and absorbed forms.
- `Papers.arxiv_2606_13309.exists_pseudorandom_graph_game_params`: non-vacuity witness showing
  that the parameter regime is inhabited for all $p, q \ge 1$.

## Source correspondence

- Section 1 (`biased.tex`, lines 338–370, Theorem 1.5 / `\label{thm:pseudorandom}`):
  `pseudorandom_graph_game` and `pseudorandom_graph_game_absorbed`.
- Section 3 (`biased.tex`, lines 1302–1541): auxiliary hypergraph `auxEdges`, quadratic tail
  estimates on stars and bipartite pairs, `choose_le_exp_div`, and incomplete-round slack
  absorption.
- Section 3 (`biased.tex`, lines 1542–1604): double-counting averaging over $k$-subsets via
  `sum_powersetCard_bipartiteEdgeCount` and
  `abs_bipartiteEdgeCount_div_sub_le_of_powersetCard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13309

/-! ### Graph board, claimed subgraph, stars, and bipartite hyperedges -/

section GraphBoard

/-- The edge board $E(K_n)$ of the complete graph on `Fin n`. -/
def completeEdgeBoard (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

/-- Definitional unfolding of `completeEdgeBoard`. -/
lemma completeEdgeBoard_def (n : ℕ) :
    completeEdgeBoard n = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  rfl

/-- An unordered pair belongs to `completeEdgeBoard n` iff it is not a diagonal pair. -/
@[simp, grind =]
theorem mem_completeEdgeBoard {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ completeEdgeBoard n ↔ ¬ e.IsDiag := by
  rw [completeEdgeBoard_def, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top,
    Set.mem_compl_iff, Sym2.mem_diagSet]

/-- An unordered pair `s(u, v)` belongs to `completeEdgeBoard n` iff `u ≠ v`. -/
@[grind =]
theorem mem_completeEdgeBoard_mk {n : ℕ} {u v : Fin n} :
    s(u, v) ∈ completeEdgeBoard n ↔ u ≠ v := by
  simp

/-- The edge board of $K_n$ has cardinality $\binom{n}{2}$. -/
@[simp]
theorem card_completeEdgeBoard (n : ℕ) : (completeEdgeBoard n).card = n.choose 2 := by
  rw [completeEdgeBoard_def, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- The simple graph on `Fin n` formed by a claimed set of edges `B : Finset (Sym2 (Fin n))`. -/
def claimedGraph {n : ℕ} (B : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (B : Set (Sym2 (Fin n)))

/-- Definitional unfolding of `claimedGraph`. -/
lemma claimedGraph_def {n : ℕ} (B : Finset (Sym2 (Fin n))) :
    claimedGraph B = SimpleGraph.fromEdgeSet (B : Set (Sym2 (Fin n))) := by
  rfl

/-- Characterization of adjacency in `claimedGraph B`. -/
@[simp, grind =]
theorem claimedGraph_adj {n : ℕ} (B : Finset (Sym2 (Fin n))) (u v : Fin n) :
    (claimedGraph B).Adj u v ↔ u ≠ v ∧ s(u, v) ∈ B := by
  rw [claimedGraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, and_comm]

instance instDecidableRelClaimedGraphAdj {n : ℕ} (B : Finset (Sym2 (Fin n))) :
    DecidableRel (claimedGraph B).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ s(u, v) ∈ B) (claimedGraph_adj B u v).symm

/-- The `edgeFinset` of `claimedGraph B` equals `B ∩ completeEdgeBoard n`. -/
theorem edgeFinset_claimedGraph {n : ℕ} (B : Finset (Sym2 (Fin n))) :
    (claimedGraph B).edgeFinset = B ∩ completeEdgeBoard n := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, Finset.mem_inter, mem_completeEdgeBoard, claimedGraph_def,
    SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]

/-- Whenever `B ⊆ completeEdgeBoard n`, the `edgeFinset` of `claimedGraph B` is `B`. -/
theorem edgeFinset_claimedGraph_of_subset {n : ℕ} {B : Finset (Sym2 (Fin n))}
    (hB : B ⊆ completeEdgeBoard n) :
    (claimedGraph B).edgeFinset = B := by
  rw [edgeFinset_claimedGraph, Finset.inter_eq_left.mpr hB]

/-- Number of ordered pairs `(u, v) ∈ S × T` forming an edge in `G`. When `S` and `T` are
disjoint, this equals the number of edges of `G` with one endpoint in `S` and one in `T`. -/
def bipartiteEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card

/-- Definitional unfolding of `bipartiteEdgeCount`. -/
lemma bipartiteEdgeCount_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) :
    bipartiteEdgeCount G S T = ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card := by
  rfl

/-- Evaluative rewrite for `bipartiteEdgeCount`. -/
@[simp, grind =]
theorem bipartiteEdgeCount_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) :
    bipartiteEdgeCount G S T = ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card := by
  rfl

/-- The star hyperedge $F_v$ of all $K_n$-edges incident to `v : Fin n`. -/
def starEdges (n : ℕ) (v : Fin n) : Finset (Sym2 (Fin n)) :=
  (completeEdgeBoard n).filter (v ∈ ·)

/-- Definitional unfolding of `starEdges`. -/
lemma starEdges_def (n : ℕ) (v : Fin n) :
    starEdges n v = (completeEdgeBoard n).filter (v ∈ ·) := by
  rfl

/-- Membership characterization for `starEdges`. -/
@[simp, grind =]
theorem mem_starEdges {n : ℕ} {v : Fin n} {e : Sym2 (Fin n)} :
    e ∈ starEdges n v ↔ ¬ e.IsDiag ∧ v ∈ e := by
  rw [starEdges_def, Finset.mem_filter, mem_completeEdgeBoard]

/-- Every star hyperedge is a subset of `completeEdgeBoard n`. -/
theorem starEdges_subset_completeEdgeBoard (n : ℕ) (v : Fin n) :
    starEdges n v ⊆ completeEdgeBoard n :=
  Finset.filter_subset _ _

/-- `starEdges n v` equals the incidence finset of `v` in the complete graph on `Fin n`. -/
theorem starEdges_eq_incidenceFinset_top (n : ℕ) (v : Fin n) :
    starEdges n v = (⊤ : SimpleGraph (Fin n)).incidenceFinset v := by
  rw [starEdges_def, completeEdgeBoard_def, ← SimpleGraph.incidenceFinset_eq_filter]

/-- Every star hyperedge `starEdges n v` has cardinality `n - 1`. -/
@[simp]
theorem card_starEdges (n : ℕ) (v : Fin n) : (starEdges n v).card = n - 1 := by
  rw [starEdges_eq_incidenceFinset_top, SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.complete_graph_degree, Fintype.card_fin]

/-- For `B ⊆ completeEdgeBoard n`, `B ∩ starEdges n v` is the incidence finset of `v` in
`claimedGraph B`. -/
theorem inter_starEdges_eq_incidenceFinset {n : ℕ} {B : Finset (Sym2 (Fin n))}
    (hB : B ⊆ completeEdgeBoard n) (v : Fin n) :
    B ∩ starEdges n v = (claimedGraph B).incidenceFinset v := by
  rw [SimpleGraph.incidenceFinset_eq_filter, edgeFinset_claimedGraph_of_subset hB]
  ext e
  simp only [Finset.mem_inter, mem_starEdges, Finset.mem_filter]
  constructor
  · rintro ⟨heB, _, hv⟩
    exact ⟨heB, hv⟩
  · rintro ⟨heB, hv⟩
    exact ⟨heB, mem_completeEdgeBoard.mp (hB heB), hv⟩

/-- For `B ⊆ completeEdgeBoard n`, `(B ∩ starEdges n v).card = (claimedGraph B).degree v`. -/
theorem card_inter_starEdges {n : ℕ} {B : Finset (Sym2 (Fin n))}
    (hB : B ⊆ completeEdgeBoard n) (v : Fin n) :
    (B ∩ starEdges n v).card = (claimedGraph B).degree v := by
  rw [inter_starEdges_eq_incidenceFinset hB v, SimpleGraph.card_incidenceFinset_eq_degree]

/-- The bipartite hyperedge $F_{S,T}$ of unordered pairs joining `S` and `T`. -/
def bipartiteEdges (n : ℕ) (S T : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (S ×ˢ T).image fun p ↦ s(p.1, p.2)

/-- Definitional unfolding of `bipartiteEdges`. -/
lemma bipartiteEdges_def (n : ℕ) (S T : Finset (Fin n)) :
    bipartiteEdges n S T = (S ×ˢ T).image fun p ↦ s(p.1, p.2) := by
  rfl

/-- Membership characterization for `bipartiteEdges`. -/
@[simp, grind =]
theorem mem_bipartiteEdges {n : ℕ} {S T : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ bipartiteEdges n S T ↔ ∃ u ∈ S, ∃ v ∈ T, s(u, v) = e := by
  simp only [bipartiteEdges_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, v, ⟨hu, hv⟩, rfl⟩

/-- When `S` and `T` are disjoint, `bipartiteEdges n S T ⊆ completeEdgeBoard n`. -/
theorem bipartiteEdges_subset_completeEdgeBoard {n : ℕ} {S T : Finset (Fin n)}
    (hDisj : Disjoint S T) :
    bipartiteEdges n S T ⊆ completeEdgeBoard n := by
  intro e he
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_bipartiteEdges.mp he
  rw [mem_completeEdgeBoard_mk]
  exact fun hEq ↦ Finset.disjoint_left.mp hDisj hu (hEq ▸ hv)

private lemma injOn_mk_of_disjoint {n : ℕ} {S T : Finset (Fin n)} (hDisj : Disjoint S T) :
    Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2)) (S ×ˢ T : Finset (Fin n × Fin n)) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe] at h₁ h₂
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd h₂.2 (Finset.disjoint_left.mp hDisj h₁.1)

/-- When `S` and `T` are disjoint, `(bipartiteEdges n S T).card = S.card * T.card`. -/
theorem card_bipartiteEdges {n : ℕ} {S T : Finset (Fin n)} (hDisj : Disjoint S T) :
    (bipartiteEdges n S T).card = S.card * T.card := by
  rw [bipartiteEdges_def, Finset.card_image_of_injOn (injOn_mk_of_disjoint hDisj),
    Finset.card_product]

/-- When `S` and `T` are disjoint, `(B ∩ bipartiteEdges n S T).card` equals
`bipartiteEdgeCount (claimedGraph B) S T`. -/
theorem card_inter_bipartiteEdges {n : ℕ} (B : Finset (Sym2 (Fin n))) {S T : Finset (Fin n)}
    (hDisj : Disjoint S T) :
    (B ∩ bipartiteEdges n S T).card = bipartiteEdgeCount (claimedGraph B) S T := by
  have hImg :
      B ∩ bipartiteEdges n S T =
        ((S ×ˢ T).filter fun p ↦ (claimedGraph B).Adj p.1 p.2).image fun p ↦ s(p.1, p.2) := by
    ext e
    simp only [Finset.mem_inter, mem_bipartiteEdges, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, claimedGraph_adj]
    constructor
    · rintro ⟨heB, u, hu, v, hv, rfl⟩
      have hne : u ≠ v := fun hEq ↦ Finset.disjoint_left.mp hDisj hu (hEq ▸ hv)
      exact ⟨(u, v), ⟨⟨hu, hv⟩, hne, heB⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, _, heB⟩, rfl⟩
      exact ⟨heB, u, hu, v, hv, rfl⟩
  have hInj :
      Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
        (((S ×ˢ T).filter fun p ↦ (claimedGraph B).Adj p.1 p.2) : Set (Fin n × Fin n)) :=
    (injOn_mk_of_disjoint hDisj).mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)
  rw [hImg, Finset.card_image_of_injOn hInj, bipartiteEdgeCount_apply]

end GraphBoard

/-! ### Binomial bound and $k$-subset double-counting averaging -/

section BinomialAndAveraging

/-- Standard binomial upper bound $\binom{n}{k} \le (e n / k)^k$ for $1 \le k \le n$. -/
theorem choose_le_exp_div {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk.trans hkn)
  have hBinom :
      ((k : ℝ) / (n : ℝ)) ^ k * (n.choose k : ℝ) ≤ (1 + (k : ℝ) / (n : ℝ)) ^ n := by
    have hPow := add_pow ((k : ℝ) / (n : ℝ)) (1 : ℝ) n
    rw [add_comm ((k : ℝ) / (n : ℝ)) 1] at hPow
    rw [hPow]
    have hMem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
    have hSingle := Finset.single_le_sum
      (f := fun m ↦ ((k : ℝ) / (n : ℝ)) ^ m * (1 : ℝ) ^ (n - m) * (n.choose m : ℝ))
      (fun m _ ↦ by positivity) hMem
    simpa only [one_pow, mul_one] using hSingle
  have hExp : (1 + (k : ℝ) / (n : ℝ)) ^ n ≤ (Real.exp 1) ^ k := by
    have hOneExp : 1 + (k : ℝ) / (n : ℝ) ≤ Real.exp ((k : ℝ) / (n : ℝ)) := by
      linarith [Real.add_one_le_exp ((k : ℝ) / (n : ℝ))]
    calc
      (1 + (k : ℝ) / (n : ℝ)) ^ n
          ≤ (Real.exp ((k : ℝ) / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) hOneExp n
      _ = Real.exp ((n : ℝ) * ((k : ℝ) / (n : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((k : ℝ) * 1) := by
            congr 1
            rw [mul_div_cancel₀ _ hnPos.ne', mul_one]
      _ = (Real.exp 1) ^ k := by rw [Real.exp_nat_mul]
  have hProd : ((k : ℝ) / (n : ℝ)) ^ k * (n.choose k : ℝ) ≤ (Real.exp 1) ^ k :=
    hBinom.trans hExp
  have hMul := mul_le_mul_of_nonneg_left hProd (pow_nonneg (div_nonneg hnPos.le hkPos.le) k)
  have hLHS :
      ((n : ℝ) / (k : ℝ)) ^ k * (((k : ℝ) / (n : ℝ)) ^ k * (n.choose k : ℝ)) =
        (n.choose k : ℝ) := by
    have hOne : (n : ℝ) / (k : ℝ) * ((k : ℝ) / (n : ℝ)) = 1 := by
      field_simp [hnPos.ne', hkPos.ne']
    rw [← mul_assoc, ← mul_pow, hOne, one_pow, one_mul]
  have hRHS :
      ((n : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k =
        (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hLHS, hRHS] at hMul
  exact hMul

private lemma card_filter_mem_powersetCard {α : Type*} [DecidableEq α]
    {S : Finset α} {x : α} (hx : x ∈ S) {k : ℕ} (hk : 1 ≤ k) :
    ((S.powersetCard k).filter (x ∈ ·)).card = (S.card - 1).choose (k - 1) := by
  have hBij :
      ((S.powersetCard k).filter (x ∈ ·)).card = ((S.erase x).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun A _ ↦ A.erase x) ?_ ?_ ?_
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAPow, hxA⟩
      rcases Finset.mem_powersetCard.mp hAPow with ⟨hASub, hACard⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x hASub,
        by rw [Finset.card_erase_of_mem hxA, hACard]⟩
    · intro A₁ hA₁ A₂ hA₂ hEq
      have hx₁ : x ∈ A₁ := (Finset.mem_filter.mp hA₁).2
      have hx₂ : x ∈ A₂ := (Finset.mem_filter.mp hA₂).2
      rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, hEq]
    · intro B hB
      rcases Finset.mem_powersetCard.mp hB with ⟨hBSub, hBCard⟩
      have hxB : x ∉ B := fun hxMem ↦ Finset.notMem_erase x S (hBSub hxMem)
      refine ⟨insert x B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ?_,
        Finset.mem_insert_self x B⟩, Finset.erase_insert hxB⟩
      refine ⟨Finset.insert_subset_iff.mpr ⟨hx, hBSub.trans (Finset.erase_subset x S)⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hxB, hBCard]
      omega
  rw [hBij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

/-- Double-counting identity summing `bipartiteEdgeCount G S' T'` over all `k`-subsets
`S' ⊆ S` and `T' ⊆ T` (`1 ≤ k`). -/
theorem sum_powersetCard_bipartiteEdgeCount {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hk : 1 ≤ k) (S T : Finset (Fin n)) :
    ∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k, bipartiteEdgeCount G S' T' =
      (S.card - 1).choose (k - 1) * (T.card - 1).choose (k - 1) * bipartiteEdgeCount G S T := by
  let E : Finset (Fin n × Fin n) := (S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2
  have hTerm :
      ∀ S' ∈ S.powersetCard k, ∀ T' ∈ T.powersetCard k,
        bipartiteEdgeCount G S' T' =
          ∑ p ∈ E, (if p.1 ∈ S' then 1 else 0) * (if p.2 ∈ T' then 1 else 0) := by
    intro S' hS' T' hT'
    have hSSub : S' ⊆ S := (Finset.mem_powersetCard.mp hS').1
    have hTSub : T' ⊆ T := (Finset.mem_powersetCard.mp hT').1
    have hFilterEq :
        (S' ×ˢ T').filter (fun p ↦ G.Adj p.1 p.2) =
          E.filter (fun p ↦ p.1 ∈ S' ∧ p.2 ∈ T') := by
      ext p
      simp only [E, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hAdj⟩
        exact ⟨⟨⟨hSSub hp1, hTSub hp2⟩, hAdj⟩, hp1, hp2⟩
      · rintro ⟨⟨_, hAdj⟩, hp1, hp2⟩
        exact ⟨⟨hp1, hp2⟩, hAdj⟩
    rw [bipartiteEdgeCount_apply, hFilterEq, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp1 : p.1 ∈ S' <;> by_cases hp2 : p.2 ∈ T' <;> simp [hp1, hp2]
  calc
    ∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k, bipartiteEdgeCount G S' T'
        = ∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k,
            ∑ p ∈ E, (if p.1 ∈ S' then 1 else 0) * (if p.2 ∈ T' then 1 else 0) := by
          refine Finset.sum_congr rfl fun S' hS' ↦ Finset.sum_congr rfl fun T' hT' ↦ ?_
          exact hTerm S' hS' T' hT'
    _ = ∑ S' ∈ S.powersetCard k, ∑ p ∈ E, ∑ T' ∈ T.powersetCard k,
          (if p.1 ∈ S' then 1 else 0) * (if p.2 ∈ T' then 1 else 0) := by
          refine Finset.sum_congr rfl fun S' _ ↦ Finset.sum_comm
    _ = ∑ p ∈ E, ∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k,
          (if p.1 ∈ S' then 1 else 0) * (if p.2 ∈ T' then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ p ∈ E, (S.card - 1).choose (k - 1) * (T.card - 1).choose (k - 1) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpMem : p.1 ∈ S ∧ p.2 ∈ T := by
            have hpProd := (Finset.mem_filter.mp hp).1
            exact Finset.mem_product.mp hpProd
          rw [← Finset.sum_mul_sum, ← Finset.card_filter, ← Finset.card_filter,
            card_filter_mem_powersetCard hpMem.1 hk,
            card_filter_mem_powersetCard hpMem.2 hk]
    _ = E.card * ((S.card - 1).choose (k - 1) * (T.card - 1).choose (k - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = (S.card - 1).choose (k - 1) * (T.card - 1).choose (k - 1) * bipartiteEdgeCount G S T := by
          rw [mul_comm, bipartiteEdgeCount_apply]

private lemma choose_pred_div_choose {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((m - 1).choose (k - 1) : ℝ) / (m.choose k : ℝ) = (k : ℝ) / (m : ℝ) := by
  have hm : 1 ≤ m := hk.trans hkm
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hChoosePos : (0 : ℝ) < ((m' + 1).choose (k' + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkm)
  have hmPos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm
  have hNat := Nat.add_one_mul_choose_eq m' k'
  have hReal :
      ((m' + 1 : ℕ) : ℝ) * (m'.choose k' : ℝ) =
        ((m' + 1).choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) := by
    exact_mod_cast hNat
  simp only [Nat.add_sub_cancel]
  rw [div_eq_div_iff hChoosePos.ne' hmPos.ne']
  linarith

/-- Average identity for `bipartiteEdgeCount G S' T'` over all `k`-subsets `S' ⊆ S` and
`T' ⊆ T` when `1 ≤ k`, `k ≤ S.card`, and `k ≤ T.card`. -/
theorem avg_powersetCard_bipartiteEdgeCount {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hk : 1 ≤ k) {S T : Finset (Fin n)}
    (hkS : k ≤ S.card) (hkT : k ≤ T.card) :
    (∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k, (bipartiteEdgeCount G S' T' : ℝ)) /
        ((S.card.choose k : ℝ) * (T.card.choose k : ℝ)) =
      ((k : ℝ) ^ 2 / ((S.card : ℝ) * (T.card : ℝ))) * (bipartiteEdgeCount G S T : ℝ) := by
  have hSumNat :
      (∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k, (bipartiteEdgeCount G S' T' : ℝ)) =
        ((S.card - 1).choose (k - 1) : ℝ) * ((T.card - 1).choose (k - 1) : ℝ) *
          (bipartiteEdgeCount G S T : ℝ) := by
    exact_mod_cast sum_powersetCard_bipartiteEdgeCount G hk S T
  calc
    (∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k, (bipartiteEdgeCount G S' T' : ℝ)) /
        ((S.card.choose k : ℝ) * (T.card.choose k : ℝ))
        = (((S.card - 1).choose (k - 1) : ℝ) / (S.card.choose k : ℝ)) *
            (((T.card - 1).choose (k - 1) : ℝ) / (T.card.choose k : ℝ)) *
              (bipartiteEdgeCount G S T : ℝ) := by
          rw [hSumNat]
          ring
    _ = ((k : ℝ) / (S.card : ℝ)) * ((k : ℝ) / (T.card : ℝ)) * (bipartiteEdgeCount G S T : ℝ) := by
          rw [choose_pred_div_choose hk hkS, choose_pred_div_choose hk hkT]
    _ = ((k : ℝ) ^ 2 / ((S.card : ℝ) * (T.card : ℝ))) * (bipartiteEdgeCount G S T : ℝ) := by
          ring

/-- Averaging density transfer: if `|e_G(S', T') - ρ k^2| ≤ η k^2` for every pair of
`k`-subsets `S' ⊆ S` and `T' ⊆ T` (`1 ≤ k ≤ |S|, |T|`), then `|e_G(S, T) / (|S| |T|) - ρ| ≤ η`. -/
theorem abs_bipartiteEdgeCount_div_sub_le_of_powersetCard {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hk : 1 ≤ k) {S T : Finset (Fin n)}
    (hkS : k ≤ S.card) (hkT : k ≤ T.card) (ρ η : ℝ)
    (hBound : ∀ S' ∈ S.powersetCard k, ∀ T' ∈ T.powersetCard k,
      |(bipartiteEdgeCount G S' T' : ℝ) - ρ * (k : ℝ) ^ 2| ≤ η * (k : ℝ) ^ 2) :
    |(bipartiteEdgeCount G S T : ℝ) / ((S.card : ℝ) * (T.card : ℝ)) - ρ| ≤ η := by
  let M : ℝ := (S.card.choose k : ℝ) * (T.card.choose k : ℝ)
  have hMPos : 0 < M := by
    have h1 : 0 < S.card.choose k := Nat.choose_pos hkS
    have h2 : 0 < T.card.choose k := Nat.choose_pos hkT
    positivity
  have hAvgSub :
      (∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k, (bipartiteEdgeCount G S' T' : ℝ)) / M -
          ρ * (k : ℝ) ^ 2 =
        (∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k,
          ((bipartiteEdgeCount G S' T' : ℝ) - ρ * (k : ℝ) ^ 2)) / M := by
    have hNum :
        (∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k,
          ((bipartiteEdgeCount G S' T' : ℝ) - ρ * (k : ℝ) ^ 2)) =
          (∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k, (bipartiteEdgeCount G S' T' : ℝ)) -
            M * (ρ * (k : ℝ) ^ 2) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      dsimp [M]
      ring
    rw [hNum, sub_div, mul_div_cancel_left₀ _ hMPos.ne']
  have hAbsSum :
      |∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k,
          ((bipartiteEdgeCount G S' T' : ℝ) - ρ * (k : ℝ) ^ 2)| ≤
        M * (η * (k : ℝ) ^ 2) := by
    calc
      |∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k,
          ((bipartiteEdgeCount G S' T' : ℝ) - ρ * (k : ℝ) ^ 2)|
          ≤ ∑ S' ∈ S.powersetCard k,
              |∑ T' ∈ T.powersetCard k,
                ((bipartiteEdgeCount G S' T' : ℝ) - ρ * (k : ℝ) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k,
              |(bipartiteEdgeCount G S' T' : ℝ) - ρ * (k : ℝ) ^ 2| := by
            refine Finset.sum_le_sum fun S' _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S' ∈ S.powersetCard k, ∑ _T' ∈ T.powersetCard k, (η * (k : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun S' hS' ↦ Finset.sum_le_sum fun T' hT' ↦
              hBound S' hS' T' hT'
      _ = M * (η * (k : ℝ) ^ 2) := by
            simp_rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
            dsimp [M]
            ring
  have hAvgBound :
      |(∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k, (bipartiteEdgeCount G S' T' : ℝ)) / M -
          ρ * (k : ℝ) ^ 2| ≤ η * (k : ℝ) ^ 2 := by
    rw [hAvgSub, abs_div, abs_of_pos hMPos, div_le_iff₀ hMPos]
    linarith
  have hkSqPos : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  have hAvgEq := avg_powersetCard_bipartiteEdgeCount G hk hkS hkT
  have hFactor :
      (∑ S' ∈ S.powersetCard k, ∑ T' ∈ T.powersetCard k, (bipartiteEdgeCount G S' T' : ℝ)) / M -
          ρ * (k : ℝ) ^ 2 =
        (k : ℝ) ^ 2 * ((bipartiteEdgeCount G S T : ℝ) / ((S.card : ℝ) * (T.card : ℝ)) - ρ) := by
    rw [show M = (S.card.choose k : ℝ) * (T.card.choose k : ℝ) from rfl, hAvgEq]
    ring
  rw [hFactor, abs_mul, abs_of_pos hkSqPos, mul_comm η ((k : ℝ) ^ 2)] at hAvgBound
  exact le_of_mul_le_mul_left hAvgBound hkSqPos

end BinomialAndAveraging

/-! ### Auxiliary hypergraph and potential estimates -/

section AuxiliaryHypergraph

/-- Star edge family $\{F_v : v \in \mathrm{Fin}\, n\}$ of the auxiliary hypergraph on $K_n$. -/
def auxStarEdges (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  Finset.univ.image (starEdges n)

/-- Ordered pairs of disjoint $k$-subsets of `Fin n`. -/
def auxBipartitePairs (n k : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
    (Finset.univ : Finset (Fin n)).powersetCard k).filter fun p ↦ Disjoint p.1 p.2

/-- Bipartite edge family $\{F_{S,T} : |S|=|T|=k,\ S \cap T = \emptyset\}$ of the auxiliary
hypergraph on $K_n$. -/
def auxBipartiteEdges (n k : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  (auxBipartitePairs n k).image fun p ↦ bipartiteEdges n p.1 p.2

/-- Full auxiliary hypergraph edge family on `completeEdgeBoard n` for block size `k`. -/
def auxEdges (n k : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  auxStarEdges n ∪ auxBipartiteEdges n k

private lemma mem_auxStarEdges_of {n : ℕ} (v : Fin n) : starEdges n v ∈ auxStarEdges n :=
  Finset.mem_image_of_mem _ (Finset.mem_univ v)

private lemma mem_auxBipartitePairs_iff {n k : ℕ} {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ auxBipartitePairs n k ↔ p.1.card = k ∧ p.2.card = k ∧ Disjoint p.1 p.2 := by
  simp only [auxBipartitePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  tauto

private lemma mem_auxBipartiteEdges_of {n k : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = k) (hT : T.card = k) (hDisj : Disjoint S T) :
    bipartiteEdges n S T ∈ auxBipartiteEdges n k :=
  Finset.mem_image.mpr ⟨(S, T), mem_auxBipartitePairs_iff.mpr ⟨hS, hT, hDisj⟩, rfl⟩

private lemma auxEdges_subset_board (n k : ℕ) :
    ∀ e ∈ auxEdges n k, e ⊆ completeEdgeBoard n := by
  intro e he
  rcases Finset.mem_union.mp he with heStar | heBip
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp heStar
    exact starEdges_subset_completeEdgeBoard n v
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp heBip
    exact bipartiteEdges_subset_completeEdgeBoard (mem_auxBipartitePairs_iff.mp hp).2.2

private lemma disjoint_auxStarEdges_auxBipartiteEdges {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    Disjoint (auxStarEdges n) (auxBipartiteEdges n k) := by
  rw [Finset.disjoint_left]
  intro e heStar heBip
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp heStar
  obtain ⟨⟨S, T⟩, hp, hEq⟩ := Finset.mem_image.mp heBip
  obtain ⟨hS, hT, hDisj⟩ := mem_auxBipartitePairs_iff.mp hp
  dsimp only at hS hT hDisj hEq
  by_cases hk1 : k = 1
  · have hCard1 : (starEdges n v).card = n - 1 := card_starEdges n v
    have hCard2 : (bipartiteEdges n S T).card = k * k := by
      rw [card_bipartiteEdges hDisj, hS, hT]
    rw [← hEq, hCard2, hk1] at hCard1
    omega
  · have hk2 : 2 ≤ k := by omega
    have hSErase : (S.erase v).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.pred_card_le_card_erase (s := S) (a := v)
      omega
    have hTErase : (T.erase v).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.pred_card_le_card_erase (s := T) (a := v)
      omega
    obtain ⟨x, hx⟩ := hSErase
    obtain ⟨y, hy⟩ := hTErase
    rw [Finset.mem_erase] at hx hy
    have hMem : s(x, y) ∈ starEdges n v := by
      rw [← hEq]
      exact mem_bipartiteEdges.mpr ⟨x, hx.2, y, hy.2, rfl⟩
    have hv := (mem_starEdges.mp hMem).2
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hx.1 rfl
    · exact hy.1 rfl

private lemma card_auxStarEdges_le (n : ℕ) : (auxStarEdges n).card ≤ n := by
  calc
    (auxStarEdges n).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Finset.card_fin n

private lemma card_auxBipartiteEdges_le (n k : ℕ) :
    (auxBipartiteEdges n k).card ≤ n.choose k * n.choose k := by
  calc
    (auxBipartiteEdges n k).card ≤ (auxBipartitePairs n k).card := Finset.card_image_le
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
          (Finset.univ : Finset (Fin n)).powersetCard k).card :=
        Finset.card_filter_le _ _
    _ = n.choose k * n.choose k := by
        simp [Finset.card_product, Finset.card_powersetCard]

private lemma exp_neg_mul_rPlus_le_of_log_le {p q m : ℕ} {A x L : ℝ}
    (hLog : Real.log (rPlus p q x) ≤ A * x ^ 2) :
    Real.exp (-x * L) * (rPlus p q x) ^ m ≤ Real.exp (-x * L + (m : ℝ) * A * x ^ 2) := by
  have hRPos : 0 < rPlus p q x := rPlus_pos p q x
  have hRLe : rPlus p q x ≤ Real.exp (A * x ^ 2) := (Real.log_le_iff_le_exp hRPos).mp hLog
  have hPowLe : (rPlus p q x) ^ m ≤ (Real.exp (A * x ^ 2)) ^ m :=
    pow_le_pow_left₀ hRPos.le hRLe m
  have hPowEq : (Real.exp (A * x ^ 2)) ^ m = Real.exp ((m : ℝ) * A * x ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    Real.exp (-x * L) * (rPlus p q x) ^ m
        ≤ Real.exp (-x * L) * Real.exp ((m : ℝ) * A * x ^ 2) := by
          gcongr
          exact hPowEq ▸ hPowLe
    _ = Real.exp (-x * L + (m : ℝ) * A * x ^ 2) := by
          rw [← Real.exp_add]

private lemma exp_neg_mul_rMinus_le_of_log_le {p q m : ℕ} {A x L : ℝ}
    (hLog : Real.log (rMinus p q x) ≤ A * x ^ 2) :
    Real.exp (-x * L) * (rMinus p q x) ^ m ≤ Real.exp (-x * L + (m : ℝ) * A * x ^ 2) := by
  have hRPos : 0 < rMinus p q x := rMinus_pos p q x
  have hRLe : rMinus p q x ≤ Real.exp (A * x ^ 2) := (Real.log_le_iff_le_exp hRPos).mp hLog
  have hPowLe : (rMinus p q x) ^ m ≤ (Real.exp (A * x ^ 2)) ^ m :=
    pow_le_pow_left₀ hRPos.le hRLe m
  have hPowEq : (Real.exp (A * x ^ 2)) ^ m = Real.exp ((m : ℝ) * A * x ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    Real.exp (-x * L) * (rMinus p q x) ^ m
        ≤ Real.exp (-x * L) * Real.exp ((m : ℝ) * A * x ^ 2) := by
          gcongr
          exact hPowEq ▸ hPowLe
    _ = Real.exp (-x * L + (m : ℝ) * A * x ^ 2) := by
          rw [← Real.exp_add]

private lemma log_two_mul_le_four_sqrt {n : ℕ} :
    Real.log (2 * (n : ℝ)) ≤ 4 * Real.sqrt (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hnPos
  · simp
  have hnReal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnPos
  have hSqrtPos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hLogHalf : Real.log (2 * (n : ℝ)) = 2 * Real.log (Real.sqrt (2 * (n : ℝ))) := by
    rw [Real.log_sqrt (by positivity)]
    ring
  have hLogLe : Real.log (Real.sqrt (2 * (n : ℝ))) ≤ Real.sqrt (2 * (n : ℝ)) :=
    (Real.log_le_sub_one_of_pos hSqrtPos).trans (by linarith)
  have hSqrtLe : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h4 : Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt (4 * (n : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hEq4 : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    exact h4.trans_eq hEq4
  linarith

private lemma star_parameter_le_tau {p q n : ℕ} (hp : 0 < p) (hq : 0 < q) (hn3 : 3 ≤ n)
    {A K τ δ : ℝ} (hA : 0 < A) (hK : 0 < K) (hδ : 0 < δ)
    (hδDef : δ = 2 * A * τ / (K * ((p : ℝ) + (q : ℝ)))) (hNGe : 36 / δ ^ 4 ≤ (n : ℝ)) :
    (((p : ℝ) + (q : ℝ)) * K * Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ)))) /
        (2 * A * ((n : ℝ) - 1)) ≤ τ := by
  have hnRealGe3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hnRealPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hNm1Pos : 0 < (n : ℝ) - 1 := by linarith
  have h36Le : 36 ≤ (n : ℝ) * δ ^ 4 := (div_le_iff₀ (by positivity : 0 < δ ^ 4)).mp hNGe
  have hSqrtGe : 6 ≤ δ ^ 2 * Real.sqrt (n : ℝ) := by
    have hSq : (6 : ℝ) ^ 2 ≤ (δ ^ 2 * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnRealPos.le]
      nlinarith
    exact le_of_sq_le_sq hSq (by positivity)
  have hLog2nLe : Real.log (2 * (n : ℝ)) ≤ 4 * Real.sqrt (n : ℝ) := log_two_mul_le_four_sqrt
  have hNm1Ge : (2 / 3 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hSqrtN : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hnRealPos.le
  have hLogLeNm1 : Real.log (2 * (n : ℝ)) ≤ δ ^ 2 * ((n : ℝ) - 1) := by
    have h1 : 4 * Real.sqrt (n : ℝ) ≤ δ ^ 2 * ((2 / 3 : ℝ) * (n : ℝ)) := by
      calc
        (4 : ℝ) * Real.sqrt (n : ℝ)
            = (2 / 3 : ℝ) * (6 * Real.sqrt (n : ℝ)) := by ring
        _ ≤ (2 / 3 : ℝ) * ((δ ^ 2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) := by gcongr
        _ = δ ^ 2 * ((2 / 3 : ℝ) * (n : ℝ)) := by
              rw [mul_assoc, hSqrtN]
              ring
    have h2 : δ ^ 2 * ((2 / 3 : ℝ) * (n : ℝ)) ≤ δ ^ 2 * ((n : ℝ) - 1) := by gcongr
    exact hLog2nLe.trans (h1.trans h2)
  have hRadLe : ((n : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (δ * ((n : ℝ) - 1)) ^ 2 := by
    calc
      ((n : ℝ) - 1) * Real.log (2 * (n : ℝ))
          ≤ ((n : ℝ) - 1) * (δ ^ 2 * ((n : ℝ) - 1)) := by gcongr
      _ = (δ * ((n : ℝ) - 1)) ^ 2 := by ring
  have hSqrtBound :
      Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ))) ≤ δ * ((n : ℝ) - 1) :=
    (Real.sqrt_le_sqrt hRadLe).trans_eq (Real.sqrt_sq (by positivity))
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqPos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc
    ((p : ℝ) + (q : ℝ)) * K * Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ)))
        ≤ ((p : ℝ) + (q : ℝ)) * K * (δ * ((n : ℝ) - 1)) := by gcongr
    _ = τ * (2 * A * ((n : ℝ) - 1)) := by
        rw [hδDef]
        field_simp [hpqPos.ne', hK.ne']

private lemma two_mul_nat_mul_zpow_lt_quarter {n : ℕ} (hn3 : 3 ≤ n) :
    2 * (n : ℝ) * (2 * (n : ℝ)) ^ (-3 : ℤ) < 1 / 4 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hEq : 2 * (n : ℝ) * (2 * (n : ℝ)) ^ (-3 : ℤ) = 1 / (4 * (n : ℝ) ^ 2) := by
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp [hnPos.ne']
    ring
  rw [hEq, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma star_tail_le_zpow {p q n : ℕ} (hn3 : 3 ≤ n) {A K LStar tStar : ℝ}
    (hA : 0 < A) (hLDef : LStar = ((p : ℝ) + (q : ℝ)) * K *
      Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ))))
    (htDef : tStar = LStar / (2 * A * ((n : ℝ) - 1)))
    (hKStar : 3 ≤ ((p : ℝ) + (q : ℝ)) ^ 2 * K ^ 2 / (4 * A))
    (hQuad : Real.log (rPlus p q tStar) ≤ A * tStar ^ 2 ∧
      Real.log (rMinus p q tStar) ≤ A * tStar ^ 2) :
    Real.exp (-tStar * LStar) * (rPlus p q tStar) ^ (n - 1) ≤ (2 * (n : ℝ)) ^ (-3 : ℤ) ∧
      Real.exp (-tStar * LStar) * (rMinus p q tStar) ^ (n - 1) ≤ (2 * (n : ℝ)) ^ (-3 : ℤ) := by
  have hnRealGe3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hNm1Pos : 0 < (n : ℝ) - 1 := by linarith
  have hLog2nPos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hCastNm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hLStarSq :
      LStar ^ 2 = ((p : ℝ) + (q : ℝ)) ^ 2 * K ^ 2 * (((n : ℝ) - 1) * Real.log (2 * (n : ℝ))) := by
    rw [hLDef, mul_pow, Real.sq_sqrt (mul_nonneg hNm1Pos.le hLog2nPos.le)]
    ring
  have hExponent :
      -tStar * LStar + ((n - 1 : ℕ) : ℝ) * A * tStar ^ 2 =
        -(((p : ℝ) + (q : ℝ)) ^ 2 * K ^ 2 / (4 * A)) * Real.log (2 * (n : ℝ)) := by
    rw [hCastNm1, htDef]
    calc
      -(LStar / (2 * A * ((n : ℝ) - 1))) * LStar +
          ((n : ℝ) - 1) * A * (LStar / (2 * A * ((n : ℝ) - 1))) ^ 2
          = -(LStar ^ 2 / (4 * A * ((n : ℝ) - 1))) := by
            field_simp [hA.ne', hNm1Pos.ne']
            ring
      _ = -(((p : ℝ) + (q : ℝ)) ^ 2 * K ^ 2 / (4 * A)) * Real.log (2 * (n : ℝ)) := by
            rw [hLStarSq]
            field_simp [hA.ne', hNm1Pos.ne']
  have hExpBound :
      -tStar * LStar + ((n - 1 : ℕ) : ℝ) * A * tStar ^ 2 ≤ (-3 : ℤ) * Real.log (2 * (n : ℝ)) := by
    rw [hExponent]
    have hMul := mul_le_mul_of_nonneg_right hKStar hLog2nPos.le
    norm_num
    linarith
  have hZpowEq :
      Real.exp ((-3 : ℤ) * Real.log (2 * (n : ℝ))) = (2 * (n : ℝ)) ^ (-3 : ℤ) := by
    rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) (-3))]
  refine ⟨?_, ?_⟩
  · calc
      Real.exp (-tStar * LStar) * (rPlus p q tStar) ^ (n - 1)
          ≤ Real.exp (-tStar * LStar + ((n - 1 : ℕ) : ℝ) * A * tStar ^ 2) :=
            exp_neg_mul_rPlus_le_of_log_le hQuad.1
      _ ≤ Real.exp ((-3 : ℤ) * Real.log (2 * (n : ℝ))) := Real.exp_le_exp.mpr hExpBound
      _ = (2 * (n : ℝ)) ^ (-3 : ℤ) := hZpowEq
  · calc
      Real.exp (-tStar * LStar) * (rMinus p q tStar) ^ (n - 1)
          ≤ Real.exp (-tStar * LStar + ((n - 1 : ℕ) : ℝ) * A * tStar ^ 2) :=
            exp_neg_mul_rMinus_le_of_log_le hQuad.2
      _ ≤ Real.exp ((-3 : ℤ) * Real.log (2 * (n : ℝ))) := Real.exp_le_exp.mpr hExpBound
      _ = (2 * (n : ℝ)) ^ (-3 : ℤ) := hZpowEq

private lemma bip_count_mul_exp_lt_eighth {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {η γ C : ℝ} (hηPos : 0 < η) (hγPos : 0 < γ)
    (hLogGe1 : 1 ≤ Real.log (Real.exp 1 / η)) (hkGeEtaN : η * (n : ℝ) ≤ (k : ℝ))
    (hCγ : 5 / γ ≤ C) (hCond : C * Real.log (Real.exp 1 / η) ≤ η ^ 3 * (n : ℝ)) :
    ((auxBipartiteEdges n k).card : ℝ) * Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) < 1 / 8 := by
  have hkRealPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hBipCountBound : ((auxBipartiteEdges n k).card : ℝ) ≤ (Real.exp 1 / η) ^ (2 * k) := by
    have hChoose : (n.choose k : ℝ) ≤ (Real.exp 1 / η) ^ k := by
      have hRatio : Real.exp 1 * (n : ℝ) / (k : ℝ) ≤ Real.exp 1 / η := by
        rw [div_le_div_iff₀ hkRealPos hηPos]
        calc
          Real.exp 1 * (n : ℝ) * η = Real.exp 1 * (η * (n : ℝ)) := by ring
          _ ≤ Real.exp 1 * (k : ℝ) := mul_le_mul_of_nonneg_left hkGeEtaN (Real.exp_pos 1).le
      exact (choose_le_exp_div hk1 hkn).trans (pow_le_pow_left₀ (by positivity) hRatio k)
    have hSq : (n.choose k : ℝ) * (n.choose k : ℝ) ≤ (Real.exp 1 / η) ^ (2 * k) := by
      calc
        (n.choose k : ℝ) * (n.choose k : ℝ)
            ≤ (Real.exp 1 / η) ^ k * (Real.exp 1 / η) ^ k :=
              mul_le_mul hChoose hChoose (Nat.cast_nonneg _) (by positivity)
        _ = (Real.exp 1 / η) ^ (2 * k) := by rw [← pow_add, two_mul]
    have hCardLe : ((auxBipartiteEdges n k).card : ℝ) ≤ (n.choose k : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast card_auxBipartiteEdges_le n k
    exact hCardLe.trans hSq
  have hBasePos : 0 < Real.exp 1 / η := div_pos (Real.exp_pos 1) hηPos
  have hPowExp :
      (Real.exp 1 / η) ^ (2 * k) = Real.exp (2 * (k : ℝ) * Real.log (Real.exp 1 / η)) := by
    conv_lhs => rw [← Real.exp_log hBasePos]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hExpLe :
      2 * (k : ℝ) * Real.log (Real.exp 1 / η) - γ * η ^ 2 * (k : ℝ) ^ 2 ≤ -3 := by
    have hGammaC : 5 ≤ γ * C := by
      simpa only [mul_comm C γ] using (div_le_iff₀ hγPos).mp hCγ
    have hLogNonneg : 0 ≤ Real.log (Real.exp 1 / η) := by linarith
    have hLower : 5 * (k : ℝ) * Real.log (Real.exp 1 / η) ≤ γ * η ^ 2 * (k : ℝ) ^ 2 := by
      calc
        5 * (k : ℝ) * Real.log (Real.exp 1 / η)
            ≤ (γ * C) * (k : ℝ) * Real.log (Real.exp 1 / η) := by gcongr
        _ = γ * (C * Real.log (Real.exp 1 / η)) * (k : ℝ) := by ring
        _ ≤ γ * (η ^ 3 * (n : ℝ)) * (k : ℝ) := by gcongr
        _ = γ * η ^ 2 * (η * (n : ℝ)) * (k : ℝ) := by ring
        _ ≤ γ * η ^ 2 * (k : ℝ) * (k : ℝ) := by gcongr
        _ = γ * η ^ 2 * (k : ℝ) ^ 2 := by ring
    have hKLogGe1 : 1 ≤ (k : ℝ) * Real.log (Real.exp 1 / η) := by
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    linarith
  have hExpNeg3 : Real.exp (-3 : ℝ) < 1 / 8 := by
    have hExp3 : (8 : ℝ) < Real.exp (3 : ℝ) := by
      have hPow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
      have hEq3 : (Real.exp 1) ^ 3 = Real.exp (3 : ℝ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    rw [Real.exp_neg, ← one_div]
    exact (one_div_lt_one_div_of_lt (by positivity) hExp3).trans_eq (by norm_num)
  calc
    ((auxBipartiteEdges n k).card : ℝ) * Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2)
        ≤ Real.exp (2 * (k : ℝ) * Real.log (Real.exp 1 / η)) *
            Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) := by
          gcongr
          exact hPowExp ▸ hBipCountBound
    _ = Real.exp (2 * (k : ℝ) * Real.log (Real.exp 1 / η) - γ * η ^ 2 * (k : ℝ) ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp (-3 : ℝ) := Real.exp_le_exp.mpr hExpLe
    _ < 1 / 8 := hExpNeg3

private lemma degree_slack_absorbed {p q n : ℕ} (hn3 : 3 ≤ n) {K C : ℝ}
    (hKPos : 0 < K) (hCKpq : 2 * K + 2 * ((p : ℝ) + (q : ℝ)) ≤ C) :
    K * Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ))) + ((p : ℝ) + (q : ℝ) - 1) ≤
      C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hnRealGe3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hnRealPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLog2nPos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hSqrtStarLe :
      Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ))) ≤
        2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hLogSq : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      have hLe : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc
        Real.log (2 * (n : ℝ)) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hLe
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hRadLe : ((n : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤
        4 * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hLogNPos : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      have hStep1 : ((n : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul (by linarith) hLogSq hLog2nPos.le hnRealPos.le
      have hProdNonneg : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg hnRealPos.le hLogNPos
      linarith
    calc
      Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ)))
          ≤ Real.sqrt (4 * ((n : ℝ) * Real.log (n : ℝ))) := Real.sqrt_le_sqrt hRadLe
      _ = 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)]
  have hOneLeSqrt : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hLog3Gt1 : 1 < Real.log (3 : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    have hLogNGe1 : 1 ≤ Real.log (n : ℝ) := by
      calc
        (1 : ℝ) ≤ Real.log (3 : ℝ) := hLog3Gt1.le
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnRealGe3
    have hOneLeRad : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hOneLeRad
  have h1 : K * Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ))) ≤
      (2 * K) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    calc
      K * Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ)))
          ≤ K * (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hSqrtStarLe hKPos.le
      _ = (2 * K) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by ring
  have h2 :
      (p : ℝ) + (q : ℝ) - 1 ≤
        (2 * ((p : ℝ) + (q : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hSub : (p : ℝ) + (q : ℝ) - 1 ≤ 2 * ((p : ℝ) + (q : ℝ)) := by linarith
    calc
      (p : ℝ) + (q : ℝ) - 1 ≤ 2 * ((p : ℝ) + (q : ℝ)) := hSub
      _ = (2 * ((p : ℝ) + (q : ℝ))) * 1 := (mul_one _).symm
      _ ≤ (2 * ((p : ℝ) + (q : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hOneLeSqrt (by positivity)
  have h3 : (2 * K + 2 * ((p : ℝ) + (q : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
      C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hCKpq (Real.sqrt_nonneg _)
  linarith

end AuxiliaryHypergraph

/-! ### Main pseudorandom graph theorems -/

section MainPseudorandom

/-- Absorbed form of the pseudorandom graph game theorem on $K_n$: Balancer guarantees
degree deviation at most $C \sqrt{n \log n}$ and bipartite density deviation at most $\eta$
on all disjoint vertex subsets of size at least $\eta n$. -/
theorem pseudorandom_graph_game_absorbed {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ C > 0, ∃ η₀ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₀ → ∀ {n : ℕ}, 3 ≤ n →
      C * Real.log (Real.exp 1 / η) ≤ η ^ 3 * (n : ℝ) →
      let ρ : ℝ := (p : ℝ) / ((p : ℝ) + (q : ℝ))
      BalancerGameWins p q (completeEdgeBoard n)
        (fun B U ↦ B ∪ U = completeEdgeBoard n ∧ Disjoint B U ∧
          (∀ v : Fin n,
            |((claimedGraph B).degree v : ℝ) - ρ * ((n : ℝ) - 1)| ≤
              C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ∧
          (∀ S T : Finset (Fin n), Disjoint S T →
            η * (n : ℝ) ≤ (S.card : ℝ) → η * (n : ℝ) ≤ (T.card : ℝ) →
            |(bipartiteEdgeCount (claimedGraph B) S T : ℝ) /
                ((S.card : ℝ) * (T.card : ℝ)) - ρ| ≤ η)) := by
  obtain ⟨A, hA, τ, hτ, hQuad⟩ := exists_log_rPlus_rMinus_le_quadratic hp hq
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqPos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by positivity
  let K : ℝ := 4 * (A + 1)
  have hKPos : 0 < K := by positivity
  have hKStar : 3 ≤ ((p : ℝ) + (q : ℝ)) ^ 2 * K ^ 2 / (4 * A) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    have hpq2 : (2 : ℝ) ≤ (p : ℝ) + (q : ℝ) := by linarith
    have hSq : (4 : ℝ) ≤ ((p : ℝ) + (q : ℝ)) ^ 2 := by nlinarith
    have hKSq : 64 * A ≤ K ^ 2 := by
      dsimp [K]
      nlinarith [sq_nonneg (A - 1)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  let η₀ : ℝ := min (1 / 4) (4 * A * τ / ((p : ℝ) + (q : ℝ)))
  have hη₀Pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  let γ : ℝ := ((p : ℝ) + (q : ℝ)) ^ 2 / (16 * A)
  have hγPos : 0 < γ := by positivity
  let δ : ℝ := 2 * A * τ / (K * ((p : ℝ) + (q : ℝ)))
  have hδPos : 0 < δ := by positivity
  let C : ℝ := max (max 1 (36 / δ ^ 4)) (max (5 / γ) (2 * K + 2 * ((p : ℝ) + (q : ℝ))))
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCδ : 36 / δ ^ 4 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCγ : 5 / γ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCKpq : 2 * K + 2 * ((p : ℝ) + (q : ℝ)) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCPos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hCPos, η₀, hη₀Pos, ?_⟩
  intro η hηPos hηLe n hn3 hCond
  dsimp only
  let ρ : ℝ := (p : ℝ) / ((p : ℝ) + (q : ℝ))
  have hηQuarter : η ≤ 1 / 4 := hηLe.trans (min_le_left _ _)
  have hηTau : η ≤ 4 * A * τ / ((p : ℝ) + (q : ℝ)) := hηLe.trans (min_le_right _ _)
  have hLogEtaGe1 : 1 ≤ Real.log (Real.exp 1 / η) := by
    have hGe : Real.exp 1 ≤ Real.exp 1 / η := by
      rw [le_div_iff₀ hηPos]
      have : η ≤ 1 := by linarith
      nlinarith [Real.exp_pos 1]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 / η) := Real.log_le_log (Real.exp_pos 1) hGe
  have hEta3nGeC : C ≤ η ^ 3 * (n : ℝ) := by
    calc
      C = C * 1 := (mul_one C).symm
      _ ≤ C * Real.log (Real.exp 1 / η) := mul_le_mul_of_nonneg_left hLogEtaGe1 hCPos.le
      _ ≤ η ^ 3 * (n : ℝ) := hCond
  have hnRealGe3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hnRealPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hEtaPow3Lt1 : η ^ 3 ≤ η := by
    have hηSqLe : η ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hEtaPow3Le1 : η ^ 3 ≤ 1 := by nlinarith
  have hnGeC : C ≤ (n : ℝ) := by
    have : η ^ 3 * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hEtaPow3Le1 hnRealPos.le
    linarith
  have h1LeEtan : 1 ≤ η * (n : ℝ) := by
    have : η ^ 3 * (n : ℝ) ≤ η * (n : ℝ) := mul_le_mul_of_nonneg_right hEtaPow3Lt1 hnRealPos.le
    linarith
  let k : ℕ := Nat.ceil (η * (n : ℝ))
  have hkGeEtaN : η * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil (η * (n : ℝ))
  have hk1 : 1 ≤ k := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hkRealPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hkLeTwoEtan : (k : ℝ) ≤ 2 * η * (n : ℝ) := by
    have hLt := Nat.ceil_lt_add_one (by positivity : 0 ≤ η * (n : ℝ))
    change (k : ℝ) < η * (n : ℝ) + 1 at hLt
    linarith
  have h2kLen : 2 * k ≤ n := by
    have hReal : (2 * k : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hReal
  have hkn : k ≤ n := by omega
  let LStar : ℝ := ((p : ℝ) + (q : ℝ)) * K * Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ)))
  let tStar : ℝ := LStar / (2 * A * ((n : ℝ) - 1))
  let LBip : ℝ := ((p : ℝ) + (q : ℝ)) * (η / 2) * (k : ℝ) ^ 2
  let tBip : ℝ := LBip / (2 * A * (k : ℝ) ^ 2)
  let L : Finset (Sym2 (Fin n)) → ℝ := fun e ↦ if e ∈ auxStarEdges n then LStar else LBip
  let t : Finset (Sym2 (Fin n)) → ℝ := fun e ↦ if e ∈ auxStarEdges n then tStar else tBip
  have hNm1Pos : 0 < (n : ℝ) - 1 := by linarith
  have hLog2nPos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hLStarPos : 0 < LStar := by
    dsimp [LStar]
    have hSqrtPos : 0 < Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ))) :=
      Real.sqrt_pos.mpr (mul_pos hNm1Pos hLog2nPos)
    positivity
  have htStarPos : 0 < tStar := by dsimp [tStar]; positivity
  have htBipEq : tBip = ((p : ℝ) + (q : ℝ)) * η / (4 * A) := by
    dsimp [tBip, LBip]
    field_simp [hkRealPos.ne', hA.ne']
    ring
  have htBipPos : 0 < tBip := by rw [htBipEq]; positivity
  have htBipLeTau : tBip ≤ τ := by
    rw [htBipEq, div_le_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ (by positivity)).mp hηTau
    linarith
  have htStarLeTau : tStar ≤ τ :=
    star_parameter_le_tau hp hq hn3 hA hKPos hδPos rfl (hCδ.trans hnGeC)
  have hStarTerm :=
    star_tail_le_zpow hn3 hA rfl rfl hKStar (hQuad tStar ⟨htStarPos.le, htStarLeTau⟩)
  have hBipExponent :
      -tBip * LBip + ((k * k : ℕ) : ℝ) * A * tBip ^ 2 = -γ * η ^ 2 * (k : ℝ) ^ 2 := by
    push_cast
    rw [htBipEq]
    dsimp [LBip, γ]
    field_simp [hA.ne']
    ring
  have hBipUpperTerm :
      Real.exp (-tBip * LBip) * (rPlus p q tBip) ^ (k * k) ≤
        Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) := by
    have hQuadBip := (hQuad tBip ⟨htBipPos.le, htBipLeTau⟩).1
    have hExpLe := exp_neg_mul_rPlus_le_of_log_le (m := k * k) (L := LBip) hQuadBip
    rwa [hBipExponent] at hExpLe
  have hBipLowerTerm :
      Real.exp (-tBip * LBip) * (rMinus p q tBip) ^ (k * k) ≤
        Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) := by
    have hQuadBip := (hQuad tBip ⟨htBipPos.le, htBipLeTau⟩).2
    have hExpLe := exp_neg_mul_rMinus_le_of_log_le (m := k * k) (L := LBip) hQuadBip
    rwa [hBipExponent] at hExpLe
  have hDisjAux : Disjoint (auxStarEdges n) (auxBipartiteEdges n k) :=
    disjoint_auxStarEdges_auxBipartiteEdges hn3 hk1
  have hStarUpperSum :
      (∑ e ∈ auxStarEdges n, Real.exp (-(t e) * L e) * (rPlus p q (t e)) ^ e.card) ≤
        (n : ℝ) * (2 * (n : ℝ)) ^ (-3 : ℤ) := by
    have hEach : ∀ e ∈ auxStarEdges n,
        Real.exp (-(t e) * L e) * (rPlus p q (t e)) ^ e.card ≤ (2 * (n : ℝ)) ^ (-3 : ℤ) := by
      intro e he
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      have heMem := mem_auxStarEdges_of v
      simp only [t, L, heMem, ↓reduceIte, card_starEdges]
      exact hStarTerm.1
    calc
      (∑ e ∈ auxStarEdges n, Real.exp (-(t e) * L e) * (rPlus p q (t e)) ^ e.card)
          ≤ ∑ _e ∈ auxStarEdges n, (2 * (n : ℝ)) ^ (-3 : ℤ) := Finset.sum_le_sum hEach
      _ = ((auxStarEdges n).card : ℝ) * (2 * (n : ℝ)) ^ (-3 : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * (n : ℝ)) ^ (-3 : ℤ) := by
            gcongr
            exact_mod_cast card_auxStarEdges_le n
  have hStarLowerSum :
      (∑ e ∈ auxStarEdges n, Real.exp (-(t e) * L e) * (rMinus p q (t e)) ^ e.card) ≤
        (n : ℝ) * (2 * (n : ℝ)) ^ (-3 : ℤ) := by
    have hEach : ∀ e ∈ auxStarEdges n,
        Real.exp (-(t e) * L e) * (rMinus p q (t e)) ^ e.card ≤ (2 * (n : ℝ)) ^ (-3 : ℤ) := by
      intro e he
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      have heMem := mem_auxStarEdges_of v
      simp only [t, L, heMem, ↓reduceIte, card_starEdges]
      exact hStarTerm.2
    calc
      (∑ e ∈ auxStarEdges n, Real.exp (-(t e) * L e) * (rMinus p q (t e)) ^ e.card)
          ≤ ∑ _e ∈ auxStarEdges n, (2 * (n : ℝ)) ^ (-3 : ℤ) := Finset.sum_le_sum hEach
      _ = ((auxStarEdges n).card : ℝ) * (2 * (n : ℝ)) ^ (-3 : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * (n : ℝ)) ^ (-3 : ℤ) := by
            gcongr
            exact_mod_cast card_auxStarEdges_le n
  have hStarTotalLt :
      (∑ e ∈ auxStarEdges n, Real.exp (-(t e) * L e) * (rPlus p q (t e)) ^ e.card) +
        (∑ e ∈ auxStarEdges n, Real.exp (-(t e) * L e) * (rMinus p q (t e)) ^ e.card) < 1 / 4 := by
    have hQuarter := two_mul_nat_mul_zpow_lt_quarter hn3
    linarith
  have hBipSumEach :
      ((auxBipartiteEdges n k).card : ℝ) * Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) < 1 / 8 :=
    bip_count_mul_exp_lt_eighth hk1 hkn hηPos hγPos hLogEtaGe1 hkGeEtaN hCγ hCond
  have hBipUpperSum :
      (∑ e ∈ auxBipartiteEdges n k, Real.exp (-(t e) * L e) * (rPlus p q (t e)) ^ e.card) ≤
        ((auxBipartiteEdges n k).card : ℝ) * Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) := by
    have hEach : ∀ e ∈ auxBipartiteEdges n k,
        Real.exp (-(t e) * L e) * (rPlus p q (t e)) ^ e.card ≤
          Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) := by
      intro e he
      have heNotStar : e ∉ auxStarEdges n := Finset.disjoint_right.mp hDisjAux he
      obtain ⟨⟨S, T⟩, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hS, hT, hDisjST⟩ := mem_auxBipartitePairs_iff.mp hp
      simp only [t, L, heNotStar, ↓reduceIte, card_bipartiteEdges hDisjST, hS, hT]
      exact hBipUpperTerm
    calc
      (∑ e ∈ auxBipartiteEdges n k, Real.exp (-(t e) * L e) * (rPlus p q (t e)) ^ e.card)
          ≤ ∑ _e ∈ auxBipartiteEdges n k, Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) :=
            Finset.sum_le_sum hEach
      _ = ((auxBipartiteEdges n k).card : ℝ) * Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hBipLowerSum :
      (∑ e ∈ auxBipartiteEdges n k, Real.exp (-(t e) * L e) * (rMinus p q (t e)) ^ e.card) ≤
        ((auxBipartiteEdges n k).card : ℝ) * Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) := by
    have hEach : ∀ e ∈ auxBipartiteEdges n k,
        Real.exp (-(t e) * L e) * (rMinus p q (t e)) ^ e.card ≤
          Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) := by
      intro e he
      have heNotStar : e ∉ auxStarEdges n := Finset.disjoint_right.mp hDisjAux he
      obtain ⟨⟨S, T⟩, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hS, hT, hDisjST⟩ := mem_auxBipartitePairs_iff.mp hp
      simp only [t, L, heNotStar, ↓reduceIte, card_bipartiteEdges hDisjST, hS, hT]
      exact hBipLowerTerm
    calc
      (∑ e ∈ auxBipartiteEdges n k, Real.exp (-(t e) * L e) * (rMinus p q (t e)) ^ e.card)
          ≤ ∑ _e ∈ auxBipartiteEdges n k, Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) :=
            Finset.sum_le_sum hEach
      _ = ((auxBipartiteEdges n k).card : ℝ) * Real.exp (-γ * η ^ 2 * (k : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hBipTotalLt :
      (∑ e ∈ auxBipartiteEdges n k, Real.exp (-(t e) * L e) * (rPlus p q (t e)) ^ e.card) +
        (∑ e ∈ auxBipartiteEdges n k, Real.exp (-(t e) * L e) * (rMinus p q (t e)) ^ e.card) <
        1 / 4 := by
    linarith
  have hInit : totalPotential p q (auxEdges n k) L L t t ∅ ∅ ≤ 1 := by
    rw [totalPotential_empty_claims, auxEdges, Finset.sum_union hDisjAux,
      Finset.sum_union hDisjAux]
    linarith
  have hts : ∀ e ∈ auxEdges n k, 0 < t e ∧ 0 < t e := by
    intro e _
    by_cases he : e ∈ auxStarEdges n
    · simp only [t, he, ↓reduceIte]
      exact ⟨htStarPos, htStarPos⟩
    · simp only [t, he, ↓reduceIte]
      exact ⟨htBipPos, htBipPos⟩
  have hGame := balancerGameWins_potential_le_one hp hq (auxEdges_subset_board n k) hts hInit
  refine BalancerGameWins.mono (fun B U hWin ↦ ?_) hGame
  rcases hWin with ⟨hPart, hDisjBU, hBounds⟩
  refine ⟨hPart, hDisjBU, ?_, ?_⟩
  · intro v
    have hvMem : starEdges n v ∈ auxEdges n k :=
      Finset.mem_union_left _ (mem_auxStarEdges_of v)
    obtain ⟨hLow, hHigh⟩ := hBounds (starEdges n v) hvMem
    have hBSub : B ⊆ completeEdgeBoard n := hPart ▸ Finset.subset_union_left
    have hDegEq : ((B ∩ starEdges n v).card : ℝ) = ((claimedGraph B).degree v : ℝ) := by
      exact_mod_cast card_inter_starEdges hBSub v
    have hCardStar : ((starEdges n v).card : ℝ) = (n : ℝ) - 1 := by
      rw [card_starEdges, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hLEq : L (starEdges n v) / ((p : ℝ) + (q : ℝ)) =
        K * Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ))) := by
      simp only [L, mem_auxStarEdges_of v, ↓reduceIte, LStar]
      field_simp [hpqPos.ne']
    have hAbsStar :
        |((claimedGraph B).degree v : ℝ) - ρ * ((n : ℝ) - 1)| ≤
          K * Real.sqrt (((n : ℝ) - 1) * Real.log (2 * (n : ℝ))) + ((p : ℝ) + (q : ℝ) - 1) := by
      rw [abs_le]
      rw [hDegEq, hCardStar, hLEq] at hLow hHigh
      exact ⟨by linarith, by linarith⟩
    exact hAbsStar.trans (degree_slack_absorbed hn3 hKPos hCKpq)
  · intro S T hDisjST hSCard hTCard
    have hkS : k ≤ S.card := Nat.ceil_le.mpr hSCard
    have hkT : k ≤ T.card := Nat.ceil_le.mpr hTCard
    refine abs_bipartiteEdgeCount_div_sub_le_of_powersetCard (claimedGraph B) hk1 hkS hkT ρ η ?_
    intro S' hS' T' hT'
    rcases Finset.mem_powersetCard.mp hS' with ⟨hS'Sub, hS'Card⟩
    rcases Finset.mem_powersetCard.mp hT' with ⟨hT'Sub, hT'Card⟩
    have hDisj' : Disjoint S' T' := hDisjST.mono hS'Sub hT'Sub
    have heBip : bipartiteEdges n S' T' ∈ auxBipartiteEdges n k :=
      mem_auxBipartiteEdges_of hS'Card hT'Card hDisj'
    have heMem : bipartiteEdges n S' T' ∈ auxEdges n k := Finset.mem_union_right _ heBip
    have heNotStar : bipartiteEdges n S' T' ∉ auxStarEdges n :=
      Finset.disjoint_right.mp hDisjAux heBip
    obtain ⟨hLow, hHigh⟩ := hBounds (bipartiteEdges n S' T') heMem
    have hInterEq :
        ((B ∩ bipartiteEdges n S' T').card : ℝ) =
          (bipartiteEdgeCount (claimedGraph B) S' T' : ℝ) := by
      exact_mod_cast card_inter_bipartiteEdges B hDisj'
    have hCardBip : ((bipartiteEdges n S' T').card : ℝ) = (k : ℝ) ^ 2 := by
      rw [card_bipartiteEdges hDisj', hS'Card, hT'Card]
      push_cast
      ring
    have hLEq : L (bipartiteEdges n S' T') / ((p : ℝ) + (q : ℝ)) = (η / 2) * (k : ℝ) ^ 2 := by
      simp only [L, heNotStar, ↓reduceIte, LBip]
      field_simp [hpqPos.ne']
    have hSlackBip : (p : ℝ) + (q : ℝ) - 1 ≤ (η / 2) * (k : ℝ) ^ 2 := by
      have hEtaKSq : C ≤ η * (k : ℝ) ^ 2 := by
        have hNGe1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
        have hKSqGe : (η * (n : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hkGeEtaN 2
        calc
          C ≤ η ^ 3 * (n : ℝ) := hEta3nGeC
          _ = (η ^ 3 * (n : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (η ^ 3 * (n : ℝ)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_left hNGe1 (by positivity)
          _ = η * (η * (n : ℝ)) ^ 2 := by ring
          _ ≤ η * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hKSqGe hηPos.le
      have hTwoPQ : 2 * ((p : ℝ) + (q : ℝ) - 1) ≤ C := by linarith
      linarith
    rw [hInterEq, hCardBip, hLEq] at hLow hHigh
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Pseudorandom graph application in the $(p : q)$ edge game on $K_n$: for positive integers
$p, q$ with $\rho = p / (p + q)$, there exist constants $C = C(p, q) > 0$, $D = D(p, q) \ge 0$,
and $\eta_0 = \eta_0(p, q) > 0$ such that for all $0 < \eta \le \eta_0$ and $n \ge 3$ with
$\eta^3 n \ge C \log(e / \eta)$, Balancer has a winning strategy on `completeEdgeBoard n` building
`claimedGraph B` with every vertex degree within $C \sqrt{n \log n} + D$ of $\rho (n - 1)$ and
every pair of disjoint vertex sets $S, T$ of size at least $\eta n$ having edge density within
$\eta$ of $\rho$. -/
theorem pseudorandom_graph_game {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ C > 0, ∃ D ≥ 0, ∃ η₀ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₀ → ∀ {n : ℕ}, 3 ≤ n →
      C * Real.log (Real.exp 1 / η) ≤ η ^ 3 * (n : ℝ) →
      let ρ : ℝ := (p : ℝ) / ((p : ℝ) + (q : ℝ))
      BalancerGameWins p q (completeEdgeBoard n)
        (fun B U ↦ B ∪ U = completeEdgeBoard n ∧ Disjoint B U ∧
          (∀ v : Fin n,
            |((claimedGraph B).degree v : ℝ) - ρ * ((n : ℝ) - 1)| ≤
              C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + D) ∧
          (∀ S T : Finset (Fin n), Disjoint S T →
            η * (n : ℝ) ≤ (S.card : ℝ) → η * (n : ℝ) ≤ (T.card : ℝ) →
            |(bipartiteEdgeCount (claimedGraph B) S T : ℝ) /
                ((S.card : ℝ) * (T.card : ℝ)) - ρ| ≤ η)) := by
  obtain ⟨C, hCPos, η₀, hη₀Pos, hGame⟩ := pseudorandom_graph_game_absorbed hp hq
  refine ⟨C, hCPos, 0, le_rfl, η₀, hη₀Pos, fun η hηPos hηLe n hn3 hCond ↦ ?_⟩
  simpa using hGame hηPos hηLe hn3 hCond

/-- Joint non-vacuity witness for `pseudorandom_graph_game`: for any constants $C \in \mathbb{R}$
and $\eta_0 > 0$, the parameter constraints $0 < \eta \le \eta_0$, $3 \le n$, and
$C \log(e / \eta) \le \eta^3 n$ are simultaneously inhabited on a nonempty edge board
`completeEdgeBoard n`. -/
theorem exists_pseudorandom_graph_game_params (C : ℝ) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (η : ℝ) (n : ℕ), 0 < η ∧ η ≤ η₀ ∧ 3 ≤ n ∧
      C * Real.log (Real.exp 1 / η) ≤ η ^ 3 * (n : ℝ) ∧
      (completeEdgeBoard n).Nonempty := by
  let n : ℕ := max 3 (Nat.ceil (C * Real.log (Real.exp 1 / η₀) / η₀ ^ 3))
  have hn3 : 3 ≤ n := le_max_left _ _
  have hnCeil : Nat.ceil (C * Real.log (Real.exp 1 / η₀) / η₀ ^ 3) ≤ n := le_max_right _ _
  have hBound : C * Real.log (Real.exp 1 / η₀) / η₀ ^ 3 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnCeil)
  have hCond : C * Real.log (Real.exp 1 / η₀) ≤ η₀ ^ 3 * (n : ℝ) := by
    have hMul := (div_le_iff₀ (by positivity : 0 < η₀ ^ 3)).mp hBound
    linarith
  have hNonempty : (completeEdgeBoard n).Nonempty := by
    refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    rw [mem_completeEdgeBoard_mk]
    simp [Fin.ext_iff]
  exact ⟨η₀, n, hη₀, le_rfl, hn3, hCond, hNonempty⟩

end MainPseudorandom

end Papers.arxiv_2606_13309

