module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubin Shaikh, "Variance of random greedy
   independent sets in triangle-free graphs", arXiv:2609.14826,
   https://arxiv.org/abs/2609.14826. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2609_14826.CenteredEstimate
public import Papers.arxiv_2609_14826.CompleteBipartite
public import Papers.arxiv_2609_14826.EdgeLoss

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Sharp Variance Bound, Equality Classification, and Tree Extremality

Proof of the sharp finite-order variance upper bound and equality characterization for
triangle-free graphs, the extremal variance corollary for finite trees, the rescaled average-degree
formulation, and the finite-order improvement and asymptotic baseline-sharpness statements from
Mubin Shaikh, *"Variance of random greedy independent sets in triangle-free graphs"*
(`arXiv:2609.14826v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14826.exists_iso_completeBipartite_of_residualGraph_eq_bot`,
  `Papers.arxiv_2609_14826.greedyIndepVar_eq_edgeFinset_mul_coeffSeq_iff_of_residualGraph_eq_bot`:
  structural classification of triangle-free graphs whose first-choice residual graphs are all
  edgeless.
- `Papers.arxiv_2609_14826.greedyIndepVar_eq_zero_of_card_le_two`,
  `Papers.arxiv_2609_14826.greedyIndepVar_le_edgeFinset_mul_coeffSeq_sq`,
  `Papers.arxiv_2609_14826.greedyIndepVar_le_of_cliqueFree`,
  `Papers.arxiv_2609_14826.residualGraph_eq_bot_of_greedyIndepVar_eq`,
  `Papers.arxiv_2609_14826.greedyIndepVar_eq_iff_of_cliqueFree`,
  `Papers.arxiv_2609_14826.greedyIndepVar_eq_iff_bot_or_exists_starGraph`:
  sharp triangle-free variance inequality and equality characterization ($G = \bot$ or
  $G \cong K_{1, n-1}$).
- `Papers.arxiv_2609_14826.avgDegree`,
  `Papers.arxiv_2609_14826.variance_card_div_card_le_avgDegree`:
  average-degree rescaled variance bound for $X_G / n$.
- `Papers.arxiv_2609_14826.greedyIndepVar_le_of_isTree`,
  `Papers.arxiv_2609_14826.greedyIndepVar_eq_iff_of_isTree`,
  `Papers.arxiv_2609_14826.greedyIndepVar_eq_iff_exists_starGraph_of_isTree`:
  sharp tree variance bound $(n - 1)(n - 2)^2 / n^2$ and unique attainment by stars $K_{1, n-1}$
  (including the singleton $K_{1, 0}$).
- `Papers.arxiv_2609_14826.edgeFinset_sub_main_bound_eq`,
  `Papers.arxiv_2609_14826.tree_baseline_sub_main_bound_eq`,
  `Papers.arxiv_2609_14826.tendsto_tree_improvement_atTop`,
  `Papers.arxiv_2609_14826.tendsto_star_var_div_edge_atTop`,
  `Papers.arxiv_2609_14826.exists_starGraph_greedyIndepVar_gt_mul_edgeFinset`:
  finite-order improvements over $v(G) \le e(G)$ and asymptotic sharpness of coefficient $1$.

## Source correspondence

Source file: `variance-triangle-free-graphs.tex`
(`arXiv:2609.14826v1`):
- ,  (lines 37--43, proof lines 193--213):
  `greedyIndepVar_le_of_cliqueFree`, `greedyIndepVar_eq_iff_of_cliqueFree`,
  `greedyIndepVar_eq_iff_bot_or_exists_starGraph`, `residualGraph_eq_bot_of_greedyIndepVar_eq`,
  `exists_iso_completeBipartite_of_residualGraph_eq_bot`.
-  (lines 45--51, proof lines 215--217):
  `greedyIndepVar_le_of_isTree`, `greedyIndepVar_eq_iff_of_isTree`,
  `greedyIndepVar_eq_iff_exists_starGraph_of_isTree`.
- Average-degree display (lines 53--56): `avgDegree`, `variance_card_div_card_le_avgDegree`.
- Section 4 improvements and baseline sharpness (lines 221--228):
  `edgeFinset_sub_main_bound_eq`, `tree_baseline_sub_main_bound_eq`,
  `tendsto_tree_improvement_atTop`, `tendsto_star_var_div_edge_atTop`,
  `exists_starGraph_greedyIndepVar_gt_mul_edgeFinset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14826

open Filter Finset SimpleGraph Topology

/-! ### Triangle-Free Graphs with Edgeless Residual Subgraphs -/

section EdgelessResiduals

/-- In a graph whose every residual subgraph `G.residualGraph u` is edgeless, every vertex `v` is
adjacent to at least one endpoint of any edge `x y`. -/
theorem mem_neighborSet_or_mem_neighborSet_of_residualGraph_eq_bot {V : Type*}
    {G : SimpleGraph V} {x y : V} (hadj : G.Adj x y)
    (hres : ∀ u : V, G.residualGraph u = ⊥) (v : V) :
    v ∈ G.neighborSet y ∨ v ∈ G.neighborSet x := by
  by_cases hvx : v = x
  · exact Or.inl (hvx ▸ hadj.symm)
  by_cases hvy : v = y
  · exact Or.inr (hvy ▸ hadj)
  by_contra! hnot
  simp only [mem_neighborSet] at hnot
  have hxres : x ∈ G.residualVerts v :=
    mem_residualVerts_iff.mpr ⟨Ne.symm hvx, fun h ↦ hnot.2 h.symm⟩
  have hyres : y ∈ G.residualVerts v :=
    mem_residualVerts_iff.mpr ⟨Ne.symm hvy, fun h ↦ hnot.1 h.symm⟩
  have he : (G.residualGraph v).Adj ⟨x, hxres⟩ ⟨y, hyres⟩ := hadj
  rw [hres v, bot_adj] at he
  exact he

/-- In a triangle-free graph, the open neighborhoods of adjacent vertices `x` and `y` are
disjoint. -/
theorem disjoint_neighborSet_of_adj_of_cliqueFree {V : Type*} {G : SimpleGraph V}
    (h3 : G.CliqueFree 3) {x y : V} (hadj : G.Adj x y) :
    Disjoint (G.neighborSet y) (G.neighborSet x) := by
  rw [Set.disjoint_left]
  intro v hvy hvx
  have hind := G.isIndepSet_neighborSet_of_triangleFree h3 x
  exact hind hvx hadj (G.ne_of_adj hvy).symm hvy.symm

/-- In a triangle-free graph whose every residual subgraph `G.residualGraph u` is edgeless, every
vertex in `G.neighborSet y` is adjacent to every vertex in `G.neighborSet x` whenever
`G.Adj x y`. -/
theorem isCompleteBetween_neighborSet_of_residualGraph_eq_bot {V : Type*} {G : SimpleGraph V}
    (h3 : G.CliqueFree 3) {x y : V} (hadj : G.Adj x y)
    (hres : ∀ u : V, G.residualGraph u = ⊥) :
    G.IsCompleteBetween (G.neighborSet y) (G.neighborSet x) := by
  intro z hz w hw
  by_cases hzx : z = x
  · exact hzx ▸ hw
  have hdisj := disjoint_neighborSet_of_adj_of_cliqueFree h3 hadj
  have hzx_not : ¬G.Adj z x := fun hadj' ↦ Set.disjoint_left.mp hdisj hz hadj'.symm
  have hzw_ne : w ≠ z := fun heq ↦ Set.disjoint_left.mp hdisj (heq ▸ hz) hw
  by_contra hzw_not
  have hxres : x ∈ G.residualVerts z := mem_residualVerts_iff.mpr ⟨Ne.symm hzx, hzx_not⟩
  have hwres : w ∈ G.residualVerts z := mem_residualVerts_iff.mpr ⟨hzw_ne, hzw_not⟩
  have he : (G.residualGraph z).Adj ⟨x, hxres⟩ ⟨w, hwres⟩ := hw
  rw [hres z, bot_adj] at he
  exact he

/-- Explicit isomorphism `G ≃g completeBipartiteGraph (G.neighborFinset y) (G.neighborFinset x)`
for a triangle-free finite graph with an edge `x y` and edgeless residual subgraphs. -/
theorem iso_completeBipartite_neighborFinset_of_residualGraph_eq_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h3 : G.CliqueFree 3) {x y : V} (hadj : G.Adj x y)
    (hres : ∀ u : V, G.residualGraph u = ⊥) :
    Disjoint (G.neighborFinset y) (G.neighborFinset x) ∧
      (G.neighborFinset y).Nonempty ∧ (G.neighborFinset x).Nonempty ∧
      Nonempty (G ≃g completeBipartiteGraph (G.neighborFinset y) (G.neighborFinset x)) := by
  classical
  let A := G.neighborFinset y
  let B := G.neighborFinset x
  have hdisjSet : Disjoint (G.neighborSet y) (G.neighborSet x) :=
    disjoint_neighborSet_of_adj_of_cliqueFree h3 hadj
  have hdisj : Disjoint A B := by
    rw [← Finset.disjoint_coe]
    simpa [A, B] using hdisjSet
  have hAx : x ∈ A := (G.mem_neighborFinset y x).mpr hadj.symm
  have hBy : y ∈ B := (G.mem_neighborFinset x y).mpr hadj
  have hcov : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
    simpa [A, B] using mem_neighborSet_or_mem_neighborSet_of_residualGraph_eq_bot hadj hres v
  have hcomp : G.IsCompleteBetween (A : Set V) (B : Set V) := by
    simpa [A, B] using isCompleteBetween_neighborSet_of_residualGraph_eq_bot h3 hadj hres
  have hindA : G.IsIndepSet (A : Set V) := by
    simpa [A] using G.isIndepSet_neighborSet_of_triangleFree h3 y
  have hindB : G.IsIndepSet (B : Set V) := by
    simpa [B] using G.isIndepSet_neighborSet_of_triangleFree h3 x
  let eInv : completeBipartiteGraph A B ≃g G :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦ if hv : v ∈ A then Sum.inl ⟨v, hv⟩
        else Sum.inr ⟨v, (hcov v).resolve_left hv⟩
      left_inv := fun s ↦ by
        rcases s with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [hv]
        · have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hv
          simp [hvA]
      right_inv := fun v ↦ by
        by_cases hv : v ∈ A <;> simp [hv]
      map_rel_iff' := by
        intro s t
        rcases s with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases t with ⟨v, hv⟩ | ⟨v, hv⟩
        · change G.Adj u v ↔
            (completeBipartiteGraph A B).Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩)
          simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl,
            Bool.false_eq_true, and_false, false_and, or_self, iff_false]
          exact fun hadj' ↦ hindA hu hv (G.ne_of_adj hadj') hadj'
        · change G.Adj u v ↔
            (completeBipartiteGraph A B).Adj (Sum.inl ⟨u, hu⟩) (Sum.inr ⟨v, hv⟩)
          simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr,
            and_self, true_or, iff_true]
          exact hcomp hu hv
        · change G.Adj u v ↔
            (completeBipartiteGraph A B).Adj (Sum.inr ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩)
          simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inl,
            Sum.isRight_inr, Sum.isLeft_inl, Bool.false_eq_true, and_self, false_or, iff_true]
          exact (hcomp hv hu).symm
        · change G.Adj u v ↔
            (completeBipartiteGraph A B).Adj (Sum.inr ⟨u, hu⟩) (Sum.inr ⟨v, hv⟩)
          simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr,
            Bool.false_eq_true, false_and, and_false, or_self, iff_false]
          exact fun hadj' ↦ hindB hu hv (G.ne_of_adj hadj') hadj' }
  exact ⟨hdisj, ⟨x, hAx⟩, ⟨y, hBy⟩, ⟨eInv.symm⟩⟩

/-- Any finite triangle-free graph with at least one edge whose every residual subgraph is edgeless
is isomorphic to `completeBipartiteGraph A B` for nonempty disjoint sets `A, B : Finset V`. -/
theorem exists_iso_completeBipartite_of_residualGraph_eq_bot {V : Type*} [Finite V]
    {G : SimpleGraph V} (h3 : G.CliqueFree 3) (hedge : ∃ x y, G.Adj x y)
    (hres : ∀ u : V, G.residualGraph u = ⊥) :
    ∃ A B : Finset V, Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      Nonempty (G ≃g completeBipartiteGraph A B) := by
  let _ := Fintype.ofFinite V
  classical
  obtain ⟨x, y, hadj⟩ := hedge
  exact ⟨G.neighborFinset y, G.neighborFinset x,
    iso_completeBipartite_neighborFinset_of_residualGraph_eq_bot h3 hadj hres⟩

/-- For a triangle-free finite graph `G` whose every residual subgraph is edgeless,
`G.greedyIndepVar = e(G) * c_n^2` holds if and only if `G = ⊥` or
`G ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1))`. -/
theorem greedyIndepVar_eq_edgeFinset_mul_coeffSeq_iff_of_residualGraph_eq_bot
    {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (h3 : G.CliqueFree 3) (hres : ∀ u : V, G.residualGraph u = ⊥) :
    G.greedyIndepVar = (G.edgeFinset.card : ℝ) * coeffSeq (Fintype.card V) ^ 2 ↔
      G = ⊥ ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  by_cases hbot : G = ⊥
  · subst hbot
    simp [greedyIndepVar_bot]
  · have hedge : ∃ x y, G.Adj x y := by
      by_contra! hno
      exact hbot (by ext u v; simp [hno u v])
    classical
    obtain ⟨A, B, -, hAne, hBne, ⟨e⟩⟩ :=
      exists_iso_completeBipartite_of_residualGraph_eq_bot h3 hedge hres
    have hA_ne : Nonempty A := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
    have hB_ne : Nonempty B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
    have hcard : Fintype.card (A ⊕ B) = Fintype.card V := Fintype.card_congr e.symm.toEquiv
    have hiff := @greedyIndepVar_completeBipartite_eq_iff_iso_one A B _ _ hA_ne hB_ne _
    rw [← e.greedyIndepVar_eq, ← e.card_edgeFinset_eq, hcard] at hiff
    constructor
    · intro h
      obtain ⟨eOne⟩ := hiff.mp h
      exact Or.inr ⟨e.trans eOne⟩
    · rintro (rfl | hOne)
      · exact False.elim (hbot rfl)
      · obtain ⟨eOne⟩ := hOne
        exact hiff.mpr ⟨e.symm.trans eOne⟩

end EdgelessResiduals

/-! ### Sharp Triangle-Free Variance Bound and Equality Classification -/

section MainVarianceBound

private lemma cliqueFree_three_of_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 2) : G.CliqueFree 3 := by
  intro s hs
  have hle : s.card ≤ Fintype.card V := s.card_le_univ
  have heq : s.card = 3 := hs.card_eq
  omega

/-- Every finite simple graph on at most two vertices has deterministic greedy independent set
size (`G.greedyIndepVar = 0`). -/
theorem greedyIndepVar_eq_zero_of_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V ≤ 2) : G.greedyIndepVar = 0 := by
  by_cases h1 : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
    exact G.greedyIndepVar_of_subsingleton
  · have h2 : Fintype.card V = 2 := by omega
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    classical
    have hfree : G.CliqueFree 3 := cliqueFree_three_of_card_le_two G hn
    rw [greedyIndepVar_eq_avg_add_bias_sq G]
    have hres : ∀ u : V, (G.residualGraph u).greedyIndepVar = 0 := fun u ↦ by
      have hlt : Fintype.card (G.residualVerts u) < 2 := h2 ▸ G.card_residualVerts_lt u
      have : Subsingleton (G.residualVerts u) :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact (G.residualGraph u).greedyIndepVar_of_subsingleton
    have hbias : ∀ u : V, firstChoiceBias G u = 0 := fun u ↦ by
      have habs := firstChoiceBias_abs_le_coeffSeq_mul_degree G hfree (by omega) u
      rw [h2, coeffSeq_two, zero_mul] at habs
      exact abs_nonpos_iff.mp habs
    simp only [hres, hbias, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, add_zero]

private lemma greedyIndepVar_le_edgeFinset_mul_coeffSeq_sq_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
      Fintype.card V = n → G.CliqueFree 3 →
        G.greedyIndepVar ≤ (G.edgeFinset.card : ℝ) * coeffSeq n ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G _ hn hG
    by_cases hn2 : n ≤ 2
    · rw [greedyIndepVar_eq_zero_of_card_le_two G (hn ▸ hn2)]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      classical
      have hvar := greedyIndepVar_eq_avg_add_bias_sq G
      have hres_le : ∀ u : V, (G.residualGraph u).greedyIndepVar ≤
          coeffSeq n ^ 2 * ((G.residualGraph u).edgeFinset.card : ℝ) := fun u ↦ by
        let su := Fintype.card (G.residualVerts u)
        have hlt : su < n := hn ▸ G.card_residualVerts_lt u
        have hih := ih su hlt (G.residualGraph u) rfl (cliqueFree_residualGraph hG u)
        have hmono : coeffSeq su ^ 2 ≤ coeffSeq n ^ 2 :=
          pow_le_pow_left₀ (coeffSeq_nonneg su) (coeffSeq_mono hlt.le) 2
        calc
          (G.residualGraph u).greedyIndepVar
            ≤ ((G.residualGraph u).edgeFinset.card : ℝ) * coeffSeq su ^ 2 := hih
          _ ≤ ((G.residualGraph u).edgeFinset.card : ℝ) * coeffSeq n ^ 2 :=
              mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
          _ = coeffSeq n ^ 2 * ((G.residualGraph u).edgeFinset.card : ℝ) := mul_comm _ _
      have havg_res :
          (Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.residualGraph u).greedyIndepVar ≤
            coeffSeq n ^ 2 *
              ((Fintype.card V : ℝ)⁻¹ * ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ)) := by
        calc
          (Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.residualGraph u).greedyIndepVar
            ≤ (Fintype.card V : ℝ)⁻¹ *
                ∑ u : V, (coeffSeq n ^ 2 * ((G.residualGraph u).edgeFinset.card : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hres_le u)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = coeffSeq n ^ 2 *
                ((Fintype.card V : ℝ)⁻¹ *
                  ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ)) := by
              rw [← Finset.mul_sum, mul_left_comm]
      have havg_bias := avg_firstChoiceBias_sq_le G hG
      rw [hn] at havg_bias
      rw [hn] at havg_res hvar
      have hedges := avg_card_edgeFinset_residualGraph_add_avg_degree_sq_of_cliqueFree G hG
      rw [hn] at hedges
      have hmul_edges :
          coeffSeq n ^ 2 * ((n : ℝ)⁻¹ * ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ)) +
            coeffSeq n ^ 2 * ((n : ℝ)⁻¹ * ∑ u : V, (G.degree u : ℝ) ^ 2) =
            (G.edgeFinset.card : ℝ) * coeffSeq n ^ 2 := by
        rw [← mul_add, hedges, mul_comm]
      linarith

/-- For every finite triangle-free simple graph `G` of any order,
`G.greedyIndepVar ≤ G.edgeFinset.card * coeffSeq (Fintype.card V) ^ 2`. -/
theorem greedyIndepVar_le_edgeFinset_mul_coeffSeq_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.CliqueFree 3) :
    G.greedyIndepVar ≤ (G.edgeFinset.card : ℝ) * coeffSeq (Fintype.card V) ^ 2 :=
  greedyIndepVar_le_edgeFinset_mul_coeffSeq_sq_aux (Fintype.card V) G rfl hG

/-- Sharp finite-order variance bound for triangle-free graphs: if `G` is triangle-free and
`2 ≤ Fintype.card V`, then `G.greedyIndepVar ≤ e(G) * ((n - 2) / n)^2`. -/
theorem greedyIndepVar_le_of_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : G.CliqueFree 3) (hn : 2 ≤ Fintype.card V) :
    G.greedyIndepVar ≤
      (G.edgeFinset.card : ℝ) * (((Fintype.card V : ℝ) - 2) / (Fintype.card V : ℝ)) ^ 2 := by
  rw [← coeffSeq_of_two_le hn]
  exact greedyIndepVar_le_edgeFinset_mul_coeffSeq_sq G hG

/-- In a finite triangle-free graph `G` attaining equality `G.greedyIndepVar = e(G) * c_n^2`,
every first-choice residual subgraph `G.residualGraph u` is edgeless. -/
theorem residualGraph_eq_bot_of_greedyIndepVar_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (h3 : G.CliqueFree 3)
    (heq : G.greedyIndepVar = (G.edgeFinset.card : ℝ) * coeffSeq (Fintype.card V) ^ 2)
    (u₀ : V) : G.residualGraph u₀ = ⊥ := by
  by_contra hne_bot
  have hneV : Nonempty V := ⟨u₀⟩
  classical
  have hedge_u₀ : ∃ a b : G.residualVerts u₀, (G.residualGraph u₀).Adj a b := by
    by_contra! hno
    exact hne_bot (by ext a b; exact iff_of_false (hno a b) id)
  obtain ⟨a, b, hab⟩ := hedge_u₀
  have hab_ne : a ≠ b := (G.residualGraph u₀).ne_of_adj hab
  have hsu2 : 2 ≤ Fintype.card (G.residualVerts u₀) :=
    Fintype.one_lt_card_iff.mpr ⟨a, b, hab_ne⟩
  have hsu_lt : Fintype.card (G.residualVerts u₀) < Fintype.card V :=
    G.card_residualVerts_lt u₀
  have he_pos : (0 : ℝ) < ((G.residualGraph u₀).edgeFinset.card : ℝ) := by
    have hmem : s(a, b) ∈ (G.residualGraph u₀).edgeFinset :=
      (G.residualGraph u₀).mem_edgeFinset.mpr hab
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s(a, b), hmem⟩)
  have hc_lt : coeffSeq (Fintype.card (G.residualVerts u₀)) < coeffSeq (Fintype.card V) :=
    coeffSeq_lt_of_lt hsu2 hsu_lt
  have hsq_lt : coeffSeq (Fintype.card (G.residualVerts u₀)) ^ 2 <
      coeffSeq (Fintype.card V) ^ 2 :=
    pow_lt_pow_left₀ hc_lt (coeffSeq_nonneg _) two_ne_zero
  have hstrict_u₀ : (G.residualGraph u₀).greedyIndepVar <
      coeffSeq (Fintype.card V) ^ 2 * ((G.residualGraph u₀).edgeFinset.card : ℝ) := by
    calc
      (G.residualGraph u₀).greedyIndepVar
        ≤ ((G.residualGraph u₀).edgeFinset.card : ℝ) *
            coeffSeq (Fintype.card (G.residualVerts u₀)) ^ 2 :=
          greedyIndepVar_le_edgeFinset_mul_coeffSeq_sq (G.residualGraph u₀)
            (cliqueFree_residualGraph h3 u₀)
      _ < ((G.residualGraph u₀).edgeFinset.card : ℝ) * coeffSeq (Fintype.card V) ^ 2 :=
          mul_lt_mul_of_pos_left hsq_lt he_pos
      _ = coeffSeq (Fintype.card V) ^ 2 * ((G.residualGraph u₀).edgeFinset.card : ℝ) :=
          mul_comm _ _
  have hle_all : ∀ u : V, (G.residualGraph u).greedyIndepVar ≤
      coeffSeq (Fintype.card V) ^ 2 * ((G.residualGraph u).edgeFinset.card : ℝ) := fun u ↦ by
    have hlt : Fintype.card (G.residualVerts u) < Fintype.card V := G.card_residualVerts_lt u
    have hmono : coeffSeq (Fintype.card (G.residualVerts u)) ^ 2 ≤
        coeffSeq (Fintype.card V) ^ 2 :=
      pow_le_pow_left₀ (coeffSeq_nonneg _) (coeffSeq_mono hlt.le) 2
    calc
      (G.residualGraph u).greedyIndepVar
        ≤ ((G.residualGraph u).edgeFinset.card : ℝ) *
            coeffSeq (Fintype.card (G.residualVerts u)) ^ 2 :=
          greedyIndepVar_le_edgeFinset_mul_coeffSeq_sq (G.residualGraph u)
            (cliqueFree_residualGraph h3 u)
      _ ≤ ((G.residualGraph u).edgeFinset.card : ℝ) * coeffSeq (Fintype.card V) ^ 2 :=
          mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
      _ = coeffSeq (Fintype.card V) ^ 2 * ((G.residualGraph u).edgeFinset.card : ℝ) :=
          mul_comm _ _
  have hsum_lt : ∑ u : V, (G.residualGraph u).greedyIndepVar <
      coeffSeq (Fintype.card V) ^ 2 *
        ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum (fun u _ ↦ hle_all u) ⟨u₀, Finset.mem_univ u₀, hstrict_u₀⟩
  have hinv_pos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have havg_lt : (Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.residualGraph u).greedyIndepVar <
      coeffSeq (Fintype.card V) ^ 2 *
        ((Fintype.card V : ℝ)⁻¹ * ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ)) := by
    have := mul_lt_mul_of_pos_left hsum_lt hinv_pos
    rwa [mul_left_comm] at this
  have hvar := greedyIndepVar_eq_avg_add_bias_sq G
  have hbias := avg_firstChoiceBias_sq_le G h3
  have hedges := avg_card_edgeFinset_residualGraph_add_avg_degree_sq_of_cliqueFree G h3
  have hmul_edges :
      coeffSeq (Fintype.card V) ^ 2 *
          ((Fintype.card V : ℝ)⁻¹ * ∑ u : V, ((G.residualGraph u).edgeFinset.card : ℝ)) +
        coeffSeq (Fintype.card V) ^ 2 *
          ((Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.degree u : ℝ) ^ 2) =
        (G.edgeFinset.card : ℝ) * coeffSeq (Fintype.card V) ^ 2 := by
    rw [← mul_add, hedges, mul_comm]
  linarith

private lemma bot_or_exists_starGraph_of_card_eq_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h2 : Fintype.card V = 2) :
    G = ⊥ ∨ ∃ r : V, G = starGraph r := by
  by_cases hbot : G = ⊥
  · exact Or.inl hbot
  · right
    have hedge : ∃ x y : V, G.Adj x y := by
      by_contra! hno
      exact hbot (by ext u v; simp [hno u v])
    obtain ⟨x, y, hxy⟩ := hedge
    have hne : x ≠ y := G.ne_of_adj hxy
    classical
    have huniv : ({x, y} : Finset V) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, h2, Finset.card_pair hne])
    have hmem : ∀ z : V, z = x ∨ z = y := fun z ↦ by
      have hz : z ∈ ({x, y} : Finset V) := huniv.symm ▸ Finset.mem_univ z
      simpa using hz
    refine ⟨x, ?_⟩
    ext u v
    rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl
    · simp
    · simp [hne, hxy]
    · simp [hne.symm, hxy.symm]
    · simp

/-- Equality characterization in the sharp variance bound: for a finite triangle-free graph `G`
of order `n ≥ 2`, `G.greedyIndepVar = e(G) * ((n - 2) / n)^2` if and only if `G = ⊥` or
`G ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1))`. -/
theorem greedyIndepVar_eq_iff_of_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : G.CliqueFree 3) (hn : 2 ≤ Fintype.card V) :
    G.greedyIndepVar =
      (G.edgeFinset.card : ℝ) * (((Fintype.card V : ℝ) - 2) / (Fintype.card V : ℝ)) ^ 2 ↔
      G = ⊥ ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [← coeffSeq_of_two_le hn]
  rcases eq_or_lt_of_le hn with h2 | _h3
  · have hlhs : G.greedyIndepVar = 0 := greedyIndepVar_eq_zero_of_card_le_two G h2.symm.le
    have hrhs : (G.edgeFinset.card : ℝ) * coeffSeq (Fintype.card V) ^ 2 = 0 := by
      rw [← h2, coeffSeq_two, zero_pow two_ne_zero, mul_zero]
    rw [hlhs, hrhs]
    refine iff_of_true rfl ?_
    rcases bot_or_exists_starGraph_of_card_eq_two G h2.symm with hbot | ⟨r, hr⟩
    · exact Or.inl hbot
    · exact Or.inr (nonempty_iso_completeBipartite_one_iff_exists_starGraph.mpr ⟨r, hr⟩)
  · constructor
    · intro heq
      have hres : ∀ u : V, G.residualGraph u = ⊥ :=
        residualGraph_eq_bot_of_greedyIndepVar_eq hG heq
      exact (greedyIndepVar_eq_edgeFinset_mul_coeffSeq_iff_of_residualGraph_eq_bot hG hres).mp heq
    · rintro (rfl | hiso)
      · simp [greedyIndepVar_bot]
      · obtain ⟨r, rfl⟩ := nonempty_iso_completeBipartite_one_iff_exists_starGraph.mp hiso
        exact greedyIndepVar_starGraph_eq_edgeFinset_mul_coeffSeq r

/-- Equivalent equality characterization for triangle-free graphs of order `n ≥ 2` in terms of
`starGraph`: equality holds if and only if `G = ⊥` or `G = starGraph r` for some `r : V`. -/
theorem greedyIndepVar_eq_iff_bot_or_exists_starGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : G.CliqueFree 3) (hn : 2 ≤ Fintype.card V) :
    G.greedyIndepVar =
      (G.edgeFinset.card : ℝ) * (((Fintype.card V : ℝ) - 2) / (Fintype.card V : ℝ)) ^ 2 ↔
      G = ⊥ ∨ ∃ r : V, G = starGraph r := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [greedyIndepVar_eq_iff_of_cliqueFree G hG hn,
    nonempty_iso_completeBipartite_one_iff_exists_starGraph]

/-- Average vertex degree `2 * e(G) / n` of a finite simple graph `G`. -/
noncomputable def avgDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : ℝ :=
  2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

private lemma avgDegree_def_aux :
    @avgDegree = fun {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] ↦
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := rfl

/-- Definitional expansion of `avgDegree`. -/
theorem avgDegree_def :
    @avgDegree = fun {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] ↦
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) :=
  avgDegree_def_aux

private lemma avgDegree_eq_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    avgDegree G = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := rfl

@[simp, grind =]
theorem avgDegree_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    avgDegree G = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) :=
  avgDegree_eq_aux G

/-- Average-degree formulation of the triangle-free variance bound for the normalized independent
set density `X_G / n`: `Var(X_G / n) ≤ (avgDegree G / (2 * n)) * (1 - 2 / n)^2`. -/
theorem variance_card_div_card_le_avgDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : G.CliqueFree 3) (hn : 2 ≤ Fintype.card V) :
    let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
    ProbabilityTheory.variance
        (fun σ ↦ ((G.randomGreedyIndepSet σ).card : ℝ) / (Fintype.card V : ℝ))
        (ProbabilityTheory.uniformOn (Set.univ : Set (V ≃ Fin (Fintype.card V)))) ≤
      avgDegree G / (2 * (Fintype.card V : ℝ)) *
        (1 - 2 / (Fintype.card V : ℝ)) ^ 2 := by
  dsimp only
  let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hvar_scale :
      ProbabilityTheory.variance
        (fun σ ↦ ((G.randomGreedyIndepSet σ).card : ℝ) / (Fintype.card V : ℝ))
        (ProbabilityTheory.uniformOn (Set.univ : Set (V ≃ Fin (Fintype.card V)))) =
      G.greedyIndepVar * ((Fintype.card V : ℝ)⁻¹) ^ 2 := by
    simpa [div_eq_mul_inv, greedyIndepVar_def] using
      ProbabilityTheory.variance_mul_const ((Fintype.card V : ℝ)⁻¹)
        (fun σ ↦ ((G.randomGreedyIndepSet σ).card : ℝ))
        (ProbabilityTheory.uniformOn (Set.univ : Set (V ≃ Fin (Fintype.card V))))
  rw [hvar_scale, avgDegree_eq]
  have hmain := mul_le_mul_of_nonneg_right (greedyIndepVar_le_of_cliqueFree G hG hn)
    (sq_nonneg ((Fintype.card V : ℝ)⁻¹))
  refine hmain.trans_eq ?_
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  field_simp

end MainVarianceBound

/-! ### Extremal Variance Bound for Finite Trees -/

section TreeBound

/-- For every finite tree `T` of order `n`,
`T.greedyIndepVar ≤ (n - 1) * (n - 2)^2 / n^2`. -/
theorem greedyIndepVar_le_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) :
    T.greedyIndepVar ≤
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 /
        (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hne : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases eq_or_lt_of_le hpos with h1 | h2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    rw [T.greedyIndepVar_of_subsingleton, ← h1]
    norm_num
  · have hfree : T.CliqueFree 3 := hT.isAcyclic.cliqueFree_three
    have hedges : (T.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have hcard := hT.card_edgeFinset
      have hR : (T.edgeFinset.card : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hcard
      linarith
    calc
      T.greedyIndepVar
        ≤ (T.edgeFinset.card : ℝ) *
            (((Fintype.card V : ℝ) - 2) / (Fintype.card V : ℝ)) ^ 2 :=
          greedyIndepVar_le_of_cliqueFree T hfree h2
      _ = ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 /
            (Fintype.card V : ℝ) ^ 2 := by
          rw [hedges, div_pow, mul_div_assoc']

/-- For every finite tree `T` of order `n`, equality
`T.greedyIndepVar = (n - 1) * (n - 2)^2 / n^2` holds if and only if
`T ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1))` (with the singleton included as $K_{1, 0}$). -/
theorem greedyIndepVar_eq_iff_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) :
    T.greedyIndepVar =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 /
        (Fintype.card V : ℝ) ^ 2 ↔
      Nonempty (T ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  classical
  have hne : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases eq_or_lt_of_le hpos with h1 | h2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have ⟨r⟩ := hne
    have hstar : T = starGraph r := by
      ext u v
      have hu : u = r := Subsingleton.elim u r
      have hv : v = r := Subsingleton.elim v r
      subst hu hv
      simp
    have hlhs : T.greedyIndepVar = 0 := T.greedyIndepVar_of_subsingleton
    have hrhs : ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 /
        (Fintype.card V : ℝ) ^ 2 = 0 := by
      rw [← h1]
      norm_num
    rw [hlhs, hrhs]
    refine iff_of_true rfl ?_
    exact nonempty_iso_completeBipartite_one_iff_exists_starGraph.mpr ⟨r, hstar⟩
  · have hfree : T.CliqueFree 3 := hT.isAcyclic.cliqueFree_three
    have hedges_nat : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    have hedges : (T.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have hR : (T.edgeFinset.card : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hedges_nat
      linarith
    have hne_bot : T ≠ ⊥ := by
      obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp h2
      rintro rfl
      obtain ⟨p⟩ := hT.connected.preconnected x y
      cases p with
      | nil => exact hxy rfl
      | cons h _ => exact h
    have hrhs : ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 /
        (Fintype.card V : ℝ) ^ 2 =
        (T.edgeFinset.card : ℝ) *
          (((Fintype.card V : ℝ) - 2) / (Fintype.card V : ℝ)) ^ 2 := by
      rw [hedges, div_pow, mul_div_assoc']
    rw [hrhs, greedyIndepVar_eq_iff_of_cliqueFree T hfree h2]
    exact or_iff_right hne_bot

/-- Equivalent star-center formulation for finite trees: a finite tree `T` attains
`T.greedyIndepVar = (n - 1) * (n - 2)^2 / n^2` if and only if `T = starGraph r` for some `r : V`. -/
theorem greedyIndepVar_eq_iff_exists_starGraph_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) :
    T.greedyIndepVar =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 /
        (Fintype.card V : ℝ) ^ 2 ↔
      ∃ r : V, T = starGraph r := by
  have : Nonempty V := hT.connected.nonempty
  rw [greedyIndepVar_eq_iff_of_isTree T hT,
    nonempty_iso_completeBipartite_one_iff_exists_starGraph]

end TreeBound

/-! ### Finite-Order Improvements, Asymptotic Sharpness, and Concrete Witnesses -/

section ScopeAndSharpness

/-- For any nonempty finite graph `G` of order `n`, the improvement of the sharp bound
`e(G) * ((n - 2) / n)^2` over the baseline `e(G)` equals `4 * e(G) * (n - 1) / n^2`. -/
theorem edgeFinset_sub_main_bound_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (G.edgeFinset.card : ℝ) -
      (G.edgeFinset.card : ℝ) * (((Fintype.card V : ℝ) - 2) / (Fintype.card V : ℝ)) ^ 2 =
      4 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 := by
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  ring

/-- For any `n ≠ 0`, the improvement of the tree bound `(n - 1)(n - 2)^2 / n^2` over the
edge-count baseline `n - 1` equals `4 * (1 - 1 / n)^2`. -/
theorem tree_baseline_sub_main_bound_eq {n : ℕ} (hn : n ≠ 0) :
    ((n : ℝ) - 1) - ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 / (n : ℝ) ^ 2 =
      4 * (1 - 1 / (n : ℝ)) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp
  ring

/-- As `n → ∞`, the finite-order tree variance improvement `4 * (1 - 1 / n)^2` converges to `4`. -/
theorem tendsto_tree_improvement_atTop :
    Tendsto (fun n : ℕ ↦ 4 * (1 - 1 / (n : ℝ)) ^ 2) atTop (𝓝 4) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  have h2 : Tendsto (fun n : ℕ ↦ 4 * (1 - 1 / (n : ℝ)) ^ 2) atTop (𝓝 (4 * 1 ^ 2)) :=
    tendsto_const_nhds.mul (h1.pow 2)
  simpa using h2

/-- As `n → ∞`, the star variance-to-edge ratio `(1 - 2 / n)^2` converges to `1`. -/
theorem tendsto_star_var_div_edge_atTop :
    Tendsto (fun n : ℕ ↦ (1 - 2 / (n : ℝ)) ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - 2 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 2)
  rw [sub_zero] at h1
  simpa using h1.pow 2

/-- The coefficient `1` in the uniform triangle-free bound `v(G) ≤ e(G)` cannot be decreased
uniformly in `n`: for every `c < 1`, some connected star `starGraph (0 : Fin n)` with `n ≥ 3`
satisfies `c * e(K_{1, n-1}) < v(K_{1, n-1})`. -/
theorem exists_starGraph_greedyIndepVar_gt_mul_edgeFinset {c : ℝ} (hc : c < 1) :
    ∃ (n : ℕ) (hn : 3 ≤ n),
      let _ : NeZero n := ⟨by omega⟩
      let G := starGraph (0 : Fin n)
      G.IsTree ∧ G.CliqueFree 3 ∧ 0 < G.edgeFinset.card ∧
        c * (G.edgeFinset.card : ℝ) < G.greedyIndepVar := by
  have h_ev : ∀ᶠ n : ℕ in atTop, c < (1 - 2 / (n : ℝ)) ^ 2 :=
    tendsto_star_var_div_edge_atTop.eventually (Ioi_mem_nhds hc)
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  let n := max N 3
  have hn3 : 3 ≤ n := le_max_right N 3
  have hnN : N ≤ n := le_max_left N 3
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨n, hn3, isTree_starGraph (0 : Fin n),
    (isTree_starGraph (0 : Fin n)).isAcyclic.cliqueFree_three, ?_, ?_⟩
  · rw [card_edgeFinset_starGraph (0 : Fin n), Fintype.card_fin]
    omega
  · have hratio := greedyIndepVar_div_edgeFinset_starGraph (0 : Fin n)
      (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at hratio
    have he_pos : (0 : ℝ) < ((starGraph (0 : Fin n)).edgeFinset.card : ℝ) := by
      rw [card_edgeFinset_starGraph (0 : Fin n), Fintype.card_fin]
      exact_mod_cast (by omega : 0 < n - 1)
    have hlt : c < (starGraph (0 : Fin n)).greedyIndepVar /
        ((starGraph (0 : Fin n)).edgeFinset.card : ℝ) := by
      rw [hratio]
      exact hN n hnN
    exact (lt_div_iff₀ he_pos).mp hlt

/-- Non-vacuity witness on `Fin 4`: the connected 4-vertex star `starGraph (0 : Fin 4)` ($K_{1,3}$)
is a triangle-free tree with `3` edges and strictly positive greedy variance `3 / 4`, attaining
equality in both the triangle-free and tree bounds. -/
theorem starGraph_fin_four_witness :
    (starGraph (0 : Fin 4)).IsTree ∧
      (starGraph (0 : Fin 4)).CliqueFree 3 ∧
      (starGraph (0 : Fin 4)).edgeFinset.card = 3 ∧
      (starGraph (0 : Fin 4)).greedyIndepVar = 3 / 4 ∧
      (starGraph (0 : Fin 4)).greedyIndepVar =
        ((starGraph (0 : Fin 4)).edgeFinset.card : ℝ) *
          (((Fintype.card (Fin 4) : ℝ) - 2) / (Fintype.card (Fin 4) : ℝ)) ^ 2 := by
  have htree : (starGraph (0 : Fin 4)).IsTree := isTree_starGraph 0
  have hedge : (starGraph (0 : Fin 4)).edgeFinset.card = 3 := by
    rw [card_edgeFinset_starGraph (0 : Fin 4), Fintype.card_fin]
  have hvar : (starGraph (0 : Fin 4)).greedyIndepVar = 3 / 4 := by
    rw [greedyIndepVar_starGraph (0 : Fin 4), Fintype.card_fin]
    norm_num
  refine ⟨htree, htree.isAcyclic.cliqueFree_three, hedge, hvar, ?_⟩
  rw [hvar, hedge, Fintype.card_fin]
  norm_num

/-- Non-star complete bipartite witness `completeBipartiteGraph (Fin 2) (Fin 2)` ($C_4$): a
4-vertex triangle-free graph with positive edge count has zero greedy variance, strictly below the
4-vertex, 4-edge upper bound `4 * ((4 - 2) / 4)^2 = 1`. -/
theorem completeBipartite_two_two_witness :
    (completeBipartiteGraph (Fin 2) (Fin 2)).CliqueFree 3 ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).greedyIndepVar = 0 ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).greedyIndepVar <
        4 * (((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) - 2) /
          (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ)) ^ 2 := by
  have hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).CliqueFree 3 :=
    ((CompleteBipartiteGraph.bicoloring (Fin 2) (Fin 2)).colorable).cliqueFree (by decide)
  have hvar : (completeBipartiteGraph (Fin 2) (Fin 2)).greedyIndepVar = 0 := by
    rw [greedyIndepVar_completeBipartiteGraph, Fintype.card_fin]
    norm_num
  refine ⟨hfree, hvar, ?_⟩
  rw [hvar, Fintype.card_sum, Fintype.card_fin]
  norm_num

end ScopeAndSharpness

end Papers.arxiv_2609_14826

end
