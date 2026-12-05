module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Bojan Mohar, Shivaramakrishna
   Pragada, "An improved bound for the strong clique index of graphs", arXiv:2607.02698,
   https://arxiv.org/abs/2607.02698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongCliquePillar
public import Papers.arxiv_2607_02698.BipartiteBound
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improved Upper Bound for the Strong Clique Index of Graphs

This module combines the bipartite strong clique Ore-degree theorem
(`ncard_edgeSet_le_betaStar_mul_oreDegree_sq` and
`ncard_edgeSet_le_620_div_1987_mul_oreDegree_sq`) with Faron and Postle's conditional Ore-degree
reduction (`SimpleGraph.faron_postle_strongClique_oreDegree_reduction`) to establish the improved
general upper bounds on strong cliques and on the strong clique index `ω(L(G)^2)` of finite simple
graphs, together with the extremal inequality relating `h_t(Δ) - 1` to `ω(L(G)^t)` and the
pentagonal blowup tightness witnesses.

## Main Results

* `Papers.«arxiv-2607.02698».ncard_edgeSet_le_one_add_betaStar_div_four_mul_oreDegree_sq` and
  `Papers.«arxiv-2607.02698».ncard_edgeSet_le_2607_div_7948_mul_oreDegree_sq`: every strong clique
  subgraph `H ≤ G` satisfies `|E(H)| ≤ ((1 + β*) / 4) σ_G(H)^2 ≤ (2607 / 7948) σ_G(H)^2`.
* `Papers.«arxiv-2607.02698».strongCliqueIndex_le_one_add_betaStar_mul_maxDegree_sq`,
  `Papers.«arxiv-2607.02698».strongCliqueIndex_le_2607_div_1987_mul_maxDegree_sq`, and
  `Papers.«arxiv-2607.02698».cliqueNum_lineGraph_square_le_2607_div_1987_mul_maxDegree_sq`:
  for every finite simple graph `G`,
  `ω(L(G)^2) ≤ (1 + β*) Δ(G)^2 ≤ (2607 / 1987) Δ(G)^2 < (21 / 16) Δ(G)^2` (with strict inequality
  whenever `1 ≤ Δ(G)`).
* `Papers.«arxiv-2607.02698».cliqueNum_lineGraph_graphPower_le_two_mul_add_one_pow`,
  `Papers.«arxiv-2607.02698».edgeDegDiamNum_sub_one_eq_sSup`, and
  `Papers.«arxiv-2607.02698».edgeDegDiamNum_sub_one_le_sSup_cliqueNum`: elementary closed-ball
  upper bound `ω(L(G)^t) ≤ 2 (Δ + 1)^t` and the extremal inequality
  `h_t(Δ) - 1 = max_G { |E(G)| : Δ(G) ≤ Δ, L(G)^t = ⊤ } ≤ max_G { ω(L(G)^t) : Δ(G) ≤ Δ }`,
  proved solely under standard Lean axioms.
* `Papers.«arxiv-2607.02698».faron_postle_bound`,
  `Papers.«arxiv-2607.02698».faron_postle_conditional_bound`,
  `Papers.«arxiv-2607.02698».chung_gyarfas_tuza_trotter_bound`, and
  `Papers.«arxiv-2607.02698».cambie_batenburg_verclos_kang_bound`: paper-namespace exports for the
  cited external bounds on `ω(L(G)^2)`, `h_2(Δ)`, and `ω(L(G)^t)`, together with tightness and
  non-vacuity witnesses on the pentagonal blowups `C_5^{(t)}` under standard Lean axioms.

## Axiom Footprint

The closed-ball clique bound, the extremal `h_t(Δ) - 1` inequality, the `t = 1` evaluation, the
numerical comparisons, and the pentagonal blowup witnesses rely solely on standard Lean axioms.
The general strong clique Ore-degree and `2607 / 1987` maximum-degree bounds use Faron and
Postle's conditional reduction `SimpleGraph.faron_postle_strongClique_oreDegree_reduction` on top
of standard Lean axioms; the literature bridges for `h_2(Δ)` and `ω(L(G)^t)` correspondingly use
`SimpleGraph.chung_gyarfas_tuza_trotter_lineGraph_square_top` and
`SimpleGraph.cambie_batenburg_verclos_kang_lineGraph_power_cliqueNum_le`.

## Source correspondence

Corresponds to `arXiv:2607.02698v1` (`line_graph.tex`):
* `\label{conj:chi_line_square}`, `\label{conj:omega_line_square}`, and
  `\label{conj:bipartite_subgraph}` (`line_graph.tex`, lines 85–97 & 112–125):
  `strong_clique_conjecture_implications`, `cycleFiveBlowup_tightness_and_gap`,
  `cycleFiveBlowup_two_witness`.
* `\label{thm:Faron_Postle_bound}` and `\label{thm:conditional_result}` (`line_graph.tex`, lines
  100–102 & 118–122): `faron_postle_bound`, `faron_postle_conditional_bound`.
* `\label{cor:omega_line_square}` (`line_graph.tex`, lines 138–146):
  `ncard_edgeSet_le_one_add_betaStar_div_four_mul_oreDegree_sq`,
  `ncard_edgeSet_le_2607_div_7948_mul_oreDegree_sq`,
  `strongCliqueIndex_le_2607_div_1987_mul_maxDegree_sq`,
  `cliqueNum_lineGraph_square_le_2607_div_1987_mul_maxDegree_sq`,
  `strongClique_coeff_comparisons`, `strongCliqueIndex_le_21_div_16_mul_maxDegree_sq`.
* `\label{eq:h_t_definition}` and Section 1.2 (`line_graph.tex`, lines 151–162):
  `edgeDegDiamNum_sub_one_eq_sSup`, `edgeDegDiamNum_sub_one_le_sSup_cliqueNum`,
  `edgeDegDiamNum_one_eq`, `edgeDegDiamNum_one_of_ne_two`,
  `edgeDegDiamNum_one_two_counterexample`, `chung_gyarfas_tuza_trotter_bound`,
  `cambie_batenburg_verclos_kang_bound`, `cambie_batenburg_verclos_kang_edgeDegDiamNum_bound`.
-/

public section

namespace Papers.arxiv_2607_02698

open SimpleGraph

/-! ### Strong Clique Ore-Degree Bounds (`(1 + β*) / 4` and `2607 / 7948`) -/

/-- The optimal quartic parameter `betaStar` lies in Faron and Postle's admissible interval
`[1 / 4, 1 / 3]`. -/
theorem betaStar_mem_faronPostle_Icc : betaStar ∈ Set.Icc (1 / 4 : ℝ) (1 / 3) := by
  refine ⟨quarter_lt_betaStar.le, betaStar_le_620_div_1987.trans ?_⟩
  norm_num

/-- **Optimal Quartic Strong Clique Ore-Degree Bound**: every strong clique subgraph `H ≤ G` of a
finite simple graph `G` satisfies `|E(H)| ≤ ((1 + β*) / 4) σ_G(H)^2`. -/
theorem ncard_edgeSet_le_one_add_betaStar_div_four_mul_oreDegree_sq
    {V : Type*} [Finite V] (G : SimpleGraph V) (H : G.Subgraph)
    (hH : H.IsStrongClique) :
    (H.edgeSet.ncard : ℝ) ≤ ((1 + betaStar) / 4) * (H.oreDegree : ℝ) ^ 2 := by
  have hIcc := betaStar_mem_faronPostle_Icc
  refine faron_postle_strongClique_oreDegree_reduction G H hH hIcc.1 hIcc.2 ?_
  intro H' hle hB _
  have hB_ind : H'.toInducedSubgraph.coe.IsBipartite :=
    (H'.isBipartite_coe_toInducedSubgraph).mpr hB
  have hS_ind : H'.toInducedSubgraph.IsStrongClique :=
    (hH.mono hle).toInducedSubgraph
  simpa only [H'.ncard_edgeSet_toInducedSubgraph] using
    ncard_edgeSet_le_betaStar_mul_oreDegree_sq
      (G.induce H'.verts) H'.toInducedSubgraph hB_ind hS_ind

/-- **Explicit Rational Strong Clique Ore-Degree Bound**: every strong clique subgraph `H ≤ G` of
a finite simple graph `G` satisfies `|E(H)| ≤ (2607 / 7948) σ_G(H)^2`. -/
theorem ncard_edgeSet_le_2607_div_7948_mul_oreDegree_sq
    {V : Type*} [Finite V] (G : SimpleGraph V) (H : G.Subgraph)
    (hH : H.IsStrongClique) :
    (H.edgeSet.ncard : ℝ) ≤ (2607 / 7948 : ℝ) * (H.oreDegree : ℝ) ^ 2 := by
  have hcoeff : (1 + betaStar) / 4 ≤ (2607 / 7948 : ℝ) := by
    linarith [betaStar_le_620_div_1987]
  exact (ncard_edgeSet_le_one_add_betaStar_div_four_mul_oreDegree_sq G H hH).trans
    (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

/-! ### Improved Upper Bounds on the Strong Clique Index `ω(L(G)^2)` -/

/-- **Optimal Quartic Strong Clique Index Bound**: for every finite simple graph `G`,
`ω(L(G)^2) ≤ (1 + β*) Δ(G)^2`. -/
theorem strongCliqueIndex_le_one_add_betaStar_mul_maxDegree_sq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.strongCliqueIndex : ℝ) ≤ (1 + betaStar) * (G.maxDegree : ℝ) ^ 2 := by
  obtain ⟨H, hH, hcard⟩ := G.exists_isStrongClique_ncard_edgeSet_eq
  rw [← hcard]
  have hred := ncard_edgeSet_le_one_add_betaStar_div_four_mul_oreDegree_sq G H hH
  have hore : (H.oreDegree : ℝ) ≤ 2 * (G.maxDegree : ℝ) := by
    exact_mod_cast H.oreDegree_le_two_mul_maxDegree G
  have hsq : (H.oreDegree : ℝ) ^ 2 ≤ (2 * (G.maxDegree : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hore 2
  have hpos : (0 : ℝ) ≤ (1 + betaStar) / 4 := by
    linarith [betaStar_nonneg]
  calc
    (H.edgeSet.ncard : ℝ) ≤ ((1 + betaStar) / 4) * (H.oreDegree : ℝ) ^ 2 := hred
    _ ≤ ((1 + betaStar) / 4) * (2 * (G.maxDegree : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hpos
    _ = (1 + betaStar) * (G.maxDegree : ℝ) ^ 2 := by ring

/-- **Improved Rational Upper Bound on the Strong Clique Index**: for every finite simple graph
`G`, `G.strongCliqueIndex ≤ (2607 / 1987) Δ(G)^2`. -/
theorem strongCliqueIndex_le_2607_div_1987_mul_maxDegree_sq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.strongCliqueIndex : ℝ) ≤ (2607 / 1987 : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  have hcoeff : 1 + betaStar ≤ (2607 / 1987 : ℝ) := by
    linarith [betaStar_le_620_div_1987]
  exact (strongCliqueIndex_le_one_add_betaStar_mul_maxDegree_sq G).trans
    (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

/-- **Improved Rational Upper Bound on `ω(L(G)^2)`**: for every finite simple graph `G`, the
clique number of the square of the line graph satisfies
`((G.lineGraph.graphPower 2).cliqueNum : ℝ) ≤ (2607 / 1987) Δ(G)^2`. -/
theorem cliqueNum_lineGraph_square_le_2607_div_1987_mul_maxDegree_sq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.lineGraph.graphPower 2).cliqueNum : ℝ) ≤
      (2607 / 1987 : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  rw [← G.strongCliqueIndex_def]
  exact strongCliqueIndex_le_2607_div_1987_mul_maxDegree_sq G

/-- Exact rational comparisons `620 / 1987 < 5 / 16` and `2607 / 1987 < 21 / 16 < 4 / 3`
relating the bipartite and general strong clique coefficients to `5 / 16`, `21 / 16`, and Faron
and Postle's `4 / 3` bound. -/
theorem strongClique_coeff_comparisons :
    (620 / 1987 : ℝ) < 5 / 16 ∧
      (2607 / 1987 : ℝ) < 21 / 16 ∧
      (21 / 16 : ℝ) < 4 / 3 := by
  norm_num

/-- Weakened dyadic comparison bound `G.strongCliqueIndex ≤ (21 / 16) Δ(G)^2` for every finite
simple graph `G`. -/
theorem strongCliqueIndex_le_21_div_16_mul_maxDegree_sq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.strongCliqueIndex : ℝ) ≤ (21 / 16 : ℝ) * (G.maxDegree : ℝ) ^ 2 :=
  (strongCliqueIndex_le_2607_div_1987_mul_maxDegree_sq G).trans
    (mul_le_mul_of_nonneg_right strongClique_coeff_comparisons.2.1.le (sq_nonneg _))

/-- Strict dyadic comparison bound `G.strongCliqueIndex < (21 / 16) Δ(G)^2` for every finite
simple graph `G` with `1 ≤ Δ(G)`. -/
theorem strongCliqueIndex_lt_21_div_16_mul_maxDegree_sq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 1 ≤ G.maxDegree) :
    (G.strongCliqueIndex : ℝ) < (21 / 16 : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp hΔ)
  have hsq_pos : (0 : ℝ) < (G.maxDegree : ℝ) ^ 2 := pow_pos hΔ_pos 2
  exact (strongCliqueIndex_le_2607_div_1987_mul_maxDegree_sq G).trans_lt
    (mul_lt_mul_of_pos_right strongClique_coeff_comparisons.2.1 hsq_pos)

/-! ### Closed-Ball Clique Bound and Edge Degree-Diameter Extremal Inequality -/

private lemma adj_or_eq_of_mem_edge_local {V : Type*} {G : SimpleGraph V} {e : G.edgeSet}
    {x y : V} (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)) : x = y ∨ G.Adj x y := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at he
    simp only [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr he
    · exact Or.inr he.symm
    · exact Or.inl rfl

private lemma exists_mem_edist_le_of_lineGraph_walk_local {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (p : G.lineGraph.Walk e₁ e₂) :
    ∃ x ∈ (e₁ : Sym2 V), ∃ y ∈ (e₂ : Sym2 V),
      G.edist x y ≤ ((p.length - 1 : ℕ) : ℕ∞) := by
  induction p with
  | @nil e =>
    rcases e with ⟨e, _⟩
    induction e using Sym2.ind with
    | _ a b =>
      exact ⟨a, Sym2.mem_mk_left a b, a, Sym2.mem_mk_left a b, by simp⟩
  | @cons e₁ e' e₂ hadj q ih =>
    cases q with
    | nil =>
      obtain ⟨_, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj
      exact ⟨w, hw₁, w, hw₂, by simp⟩
    | cons hadj' r =>
      obtain ⟨_, x, hx₁, hx'⟩ := lineGraph_adj_iff_exists.mp hadj
      obtain ⟨x', hx'', y, hy₂, hdist⟩ := ih
      refine ⟨x, hx₁, y, hy₂, ?_⟩
      have hxx' : G.edist x x' ≤ 1 := by
        rcases adj_or_eq_of_mem_edge_local hx' hx'' with rfl | hG
        · simp
        · exact (edist_eq_one_iff_adj.mpr hG).le
      calc
        G.edist x y ≤ G.edist x x' + G.edist x' y := G.edist_triangle
        _ ≤ 1 + (((Walk.cons hadj' r).length - 1 : ℕ) : ℕ∞) := add_le_add hxx' hdist
        _ = (((Walk.cons hadj (Walk.cons hadj' r)).length - 1 : ℕ) : ℕ∞) := by
          simp only [Walk.length_cons]
          norm_cast
          omega

private lemma card_edist_ball_le_local {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∀ (k : ℕ) (x : V),
      (Finset.univ.filter (fun y : V ↦ G.edist x y ≤ k)).card ≤ (Δ + 1) ^ k
  | 0, x => by
    classical
    have hsub : Finset.univ.filter (fun y : V ↦ G.edist x y ≤ (0 : ℕ)) ⊆ {x} := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero, nonpos_iff_eq_zero,
        edist_eq_zero_iff] at hy
      exact Finset.mem_singleton.mpr hy.symm
    exact (Finset.card_le_card hsub).trans (by simp)
  | k + 1, x => by
    classical
    let ballk : Finset V := Finset.univ.filter (fun y : V ↦ G.edist x y ≤ k)
    have hsub : Finset.univ.filter (fun y : V ↦ G.edist x y ≤ ((k + 1 : ℕ) : ℕ∞)) ⊆
        ballk.biUnion (fun z ↦ insert z (G.neighborFinset z)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hne_top : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) hy
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
      have hplen : p.reverse.length ≤ k + 1 := by
        rw [Walk.length_reverse]
        rw [← hp] at hy
        exact_mod_cast hy
      cases hrev : p.reverse with
      | nil =>
        refine Finset.mem_biUnion.mpr ⟨x, ?_, Finset.mem_insert_self x _⟩
        simp [ballk]
      | @cons _ z _ hadj q =>
        rw [hrev, Walk.length_cons] at hplen
        have hxz : G.edist x z ≤ k := by
          calc
            G.edist x z ≤ (q.reverse.length : ℕ∞) := q.reverse.edist_le
            _ = (q.length : ℕ∞) := by rw [Walk.length_reverse]
            _ ≤ k := by exact_mod_cast Nat.le_of_succ_le_succ hplen
        refine Finset.mem_biUnion.mpr ⟨z, ?_,
          Finset.mem_insert_of_mem ((G.mem_neighborFinset z y).mpr hadj.symm)⟩
        simp [ballk, hxz]
    have hstep : ∀ z ∈ ballk, (insert z (G.neighborFinset z)).card ≤ Δ + 1 := fun z _ ↦
      (Finset.card_insert_le z (G.neighborFinset z)).trans
        (Nat.add_le_add_right ((G.card_neighborFinset_eq_degree z).trans_le (hΔ z)) 1)
    calc
      (Finset.univ.filter (fun y : V ↦ G.edist x y ≤ ((k + 1 : ℕ) : ℕ∞))).card ≤
          (ballk.biUnion (fun z ↦ insert z (G.neighborFinset z))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ z ∈ ballk, (insert z (G.neighborFinset z)).card := Finset.card_biUnion_le
      _ ≤ ballk.card * (Δ + 1) := by simpa using Finset.sum_le_card_nsmul ballk _ (Δ + 1) hstep
      _ ≤ (Δ + 1) ^ k * (Δ + 1) :=
        Nat.mul_le_mul_right (Δ + 1) (card_edist_ball_le_local G hΔ k x)
      _ = (Δ + 1) ^ (k + 1) := (pow_succ (Δ + 1) k).symm

/-- **Elementary Closed-Ball Upper Bound on `ω(L(G)^t)`** (under standard Lean axioms): for every
finite simple graph `G` of maximum degree at most `Δ` and every `t : ℕ`,
`(G.lineGraph.graphPower t).cliqueNum ≤ 2 * (Δ + 1)^t`. -/
theorem cliqueNum_lineGraph_graphPower_le_two_mul_add_one_pow
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) :
    (G.lineGraph.graphPower t).cliqueNum ≤ 2 * (Δ + 1) ^ t := by
  classical
  obtain ⟨s, hs⟩ := (G.lineGraph.graphPower t).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  cases t with
  | zero =>
    have hsub : s.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      by_contra hne
      have hadj := hs.isClique ha hb hne
      rw [graphPower_zero] at hadj
      exact hadj
    exact hsub.trans (by simp)
  | succ k =>
    by_cases hempty : s = ∅
    · simp [hempty]
    · obtain ⟨e₀, he₀s⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hdeg : ∀ v, G.degree v ≤ Δ := fun v ↦ (G.degree_le_maxDegree v).trans hΔ
      rcases e₀ with ⟨e₀, he₀G⟩
      induction e₀ using Sym2.ind with
      | _ u₀ v₀ =>
        let ball : V → Finset V := fun x ↦
          Finset.univ.filter (fun y : V ↦ G.edist x y ≤ k)
        let B : Finset V := ball u₀ ∪ ball v₀
        have hcov : s.image Subtype.val ⊆ B.biUnion (fun y ↦ G.incidenceFinset y) := by
          intro e heImg
          obtain ⟨e', he's, rfl⟩ := Finset.mem_image.mp heImg
          have hle : G.lineGraph.edist ⟨s(u₀, v₀), he₀G⟩ e' ≤ ((k + 1 : ℕ) : ℕ∞) := by
            by_cases hne : (⟨s(u₀, v₀), he₀G⟩ : G.edgeSet) = e'
            · rw [hne]
              simp
            · exact (graphPower_adj.mp (hs.isClique he₀s he's hne)).2
          have hne_top : G.lineGraph.edist ⟨s(u₀, v₀), he₀G⟩ e' ≠ ⊤ :=
            ne_top_of_le_ne_top (by simp) hle
          obtain ⟨p, hp⟩ := G.lineGraph.exists_walk_of_edist_ne_top hne_top
          have hplen : p.length - 1 ≤ k := by
            rw [← hp] at hle
            have hnat : p.length ≤ k + 1 := by exact_mod_cast hle
            omega
          obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_edist_le_of_lineGraph_walk_local p
          have hxyk : G.edist x y ≤ k := hxy.trans (Nat.cast_le.mpr hplen)
          have hyB : y ∈ B := by
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_union_left _ (by simp [ball, hxyk])
            · exact Finset.mem_union_right _ (by simp [ball, hxyk])
          exact Finset.mem_biUnion.mpr ⟨y, hyB, G.mem_incidenceFinset.mpr ⟨e'.2, hy⟩⟩
        have hinc : ∀ y ∈ B, (G.incidenceFinset y).card ≤ Δ := fun y _ ↦
          (G.card_incidenceFinset_eq_degree y).trans_le (hdeg y)
        have hBcard : B.card ≤ 2 * (Δ + 1) ^ k := by
          calc
            B.card ≤ (ball u₀).card + (ball v₀).card := Finset.card_union_le _ _
            _ ≤ (Δ + 1) ^ k + (Δ + 1) ^ k :=
              add_le_add (card_edist_ball_le_local G hdeg k u₀)
                (card_edist_ball_le_local G hdeg k v₀)
            _ = 2 * (Δ + 1) ^ k := (two_mul _).symm
        calc
          s.card = (s.image Subtype.val).card :=
            (Finset.card_image_of_injective s Subtype.val_injective).symm
          _ ≤ (B.biUnion (fun y ↦ G.incidenceFinset y)).card := Finset.card_le_card hcov
          _ ≤ ∑ y ∈ B, (G.incidenceFinset y).card := Finset.card_biUnion_le
          _ ≤ B.card * Δ := by simpa using Finset.sum_le_card_nsmul B _ Δ hinc
          _ ≤ (2 * (Δ + 1) ^ k) * (Δ + 1) := Nat.mul_le_mul hBcard (Nat.le_succ Δ)
          _ = 2 * (Δ + 1) ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

/-- The set of achievable clique numbers `ω(L(G)^t)` over all finite simple graphs `G` of maximum
degree at most `Δ` is bounded above by `2 * (Δ + 1)^t`. -/
theorem bddAbove_lineGraph_graphPower_cliqueNum_set (t Δ : ℕ) :
    BddAbove {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.maxDegree ≤ Δ ∧ (G.lineGraph.graphPower t).cliqueNum = m} := by
  refine ⟨2 * (Δ + 1) ^ t, ?_⟩
  rintro m ⟨n, G, inst, hΔ, rfl⟩
  exact @cliqueNum_lineGraph_graphPower_le_two_mul_add_one_pow _ _ G inst t Δ hΔ

/-- Zero belongs to the set of achievable clique numbers `ω(L(G)^t)` among finite graphs of
maximum degree at most `Δ`, witnessed by the empty graph on `Fin 0`. -/
theorem zero_mem_lineGraph_graphPower_cliqueNum_set (t Δ : ℕ) :
    0 ∈ {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.maxDegree ≤ Δ ∧ (G.lineGraph.graphPower t).cliqueNum = m} := by
  refine ⟨0, ⊥, inferInstance, by simp, ?_⟩
  have hEmpty : IsEmpty (⊥ : SimpleGraph (Fin 0)).edgeSet := ⟨fun ⟨_, he⟩ ↦ by simp at he⟩
  exact cliqueNum_of_isEmpty _

/-- Equivalence between `SimpleGraph.edgeDegDiamSet t Δ` and the maximum-degree formulation on
finite simple graphs `G : SimpleGraph (Fin n)` with `G.maxDegree ≤ Δ` and `L(G)^t = ⊤`. -/
theorem edgeDegDiamSet_eq_maxDegree_set (t Δ : ℕ) :
    edgeDegDiamSet t Δ =
      {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.maxDegree ≤ Δ ∧ G.lineGraph.graphPower t = ⊤ ∧ G.edgeSet.ncard = m} := by
  ext m
  rw [mem_edgeDegDiamSet_iff]
  constructor
  · rintro ⟨n, G, hdeg, hcomp, rfl⟩
    classical
    refine ⟨n, G, inferInstance, ?_, hcomp, rfl⟩
    refine G.maxDegree_le_of_forall_degree_le Δ fun v ↦ ?_
    rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hdeg v
  · rintro ⟨n, G, inst, hmax, hcomp, rfl⟩
    let _ : DecidableRel G.Adj := inst
    refine ⟨n, G, fun v ↦ ?_, hcomp, rfl⟩
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact (G.degree_le_maxDegree v).trans hmax

/-- **Extremal Characterization of `h_t(Δ) - 1`**: for all `t, Δ : ℕ`,
`h_t(Δ) - 1 = sSup (edgeDegDiamSet t Δ)`. -/
theorem edgeDegDiamNum_sub_one_eq_sSup (t Δ : ℕ) :
    edgeDegDiamNum t Δ - 1 = sSup (edgeDegDiamSet t Δ) := by
  rw [edgeDegDiamNum_def]
  omega

/-- Every graph with `L(G)^t = ⊤` has `ω(L(G)^t) = |E(G)|`, so the supremum of edge counts in
`edgeDegDiamSet t Δ` is at most the supremum of `ω(L(G)^t)` over finite graphs of maximum degree
at most `Δ`. -/
theorem sSup_edgeDegDiamSet_le_sSup_cliqueNum (t Δ : ℕ) :
    sSup (edgeDegDiamSet t Δ) ≤
      sSup {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.maxDegree ≤ Δ ∧ (G.lineGraph.graphPower t).cliqueNum = m} := by
  refine csSup_le_csSup (bddAbove_lineGraph_graphPower_cliqueNum_set t Δ)
    ⟨0, zero_mem_edgeDegDiamSet t Δ⟩ ?_
  intro m hm
  rw [edgeDegDiamSet_eq_maxDegree_set] at hm
  obtain ⟨n, G, inst, hmax, hcomp, rfl⟩ := hm
  refine ⟨n, G, inst, hmax, ?_⟩
  rw [hcomp, cliqueNum_top, Nat.card_coe_set_eq]

/-- **Edge Degree-Diameter Clique-Number Upper Bound**: for all `t, Δ : ℕ`,
`h_t(Δ) - 1 ≤ max_G { ω(L(G)^t) : Δ(G) ≤ Δ }` (proved solely under standard Lean axioms). -/
theorem edgeDegDiamNum_sub_one_le_sSup_cliqueNum (t Δ : ℕ) :
    edgeDegDiamNum t Δ - 1 ≤
      sSup {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.maxDegree ≤ Δ ∧ (G.lineGraph.graphPower t).cliqueNum = m} := by
  rw [edgeDegDiamNum_sub_one_eq_sSup]
  exact sSup_edgeDegDiamSet_le_sSup_cliqueNum t Δ

/-- Both suprema in the `h_t(Δ) - 1` extremal relation are attained as genuine maxima in `ℕ`. -/
theorem isGreatest_edgeDegDiam_and_cliqueNum_sets (t Δ : ℕ) :
    IsGreatest (edgeDegDiamSet t Δ) (edgeDegDiamNum t Δ - 1) ∧
      IsGreatest {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.maxDegree ≤ Δ ∧ (G.lineGraph.graphPower t).cliqueNum = m}
        (sSup {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
          G.maxDegree ≤ Δ ∧ (G.lineGraph.graphPower t).cliqueNum = m}) := by
  rw [edgeDegDiamNum_sub_one_eq_sSup]
  refine ⟨⟨Nat.sSup_mem ⟨0, zero_mem_edgeDegDiamSet t Δ⟩ (bddAbove_edgeDegDiamSet t Δ),
      fun _ hm ↦ le_csSup (bddAbove_edgeDegDiamSet t Δ) hm⟩,
    ⟨Nat.sSup_mem ⟨0, zero_mem_lineGraph_graphPower_cliqueNum_set t Δ⟩
        (bddAbove_lineGraph_graphPower_cliqueNum_set t Δ),
      fun _ hm ↦ le_csSup (bddAbove_lineGraph_graphPower_cliqueNum_set t Δ) hm⟩⟩

/-- Exact `t = 1` evaluation of `h_1(Δ)`: `h_1(Δ) = Δ + 1` for every `Δ ≠ 2`, while at `Δ = 2`
the triangle `K_3` has three pairwise incident edges so `h_1(2) = 4`. -/
theorem edgeDegDiamNum_one_eq (Δ : ℕ) :
    edgeDegDiamNum 1 Δ = if Δ = 2 then 4 else Δ + 1 :=
  SimpleGraph.edgeDegDiamNum_one Δ

/-- For every `Δ ≠ 2`, `h_1(Δ) = Δ + 1`. -/
theorem edgeDegDiamNum_one_of_ne_two {Δ : ℕ} (hΔ : Δ ≠ 2) :
    edgeDegDiamNum 1 Δ = Δ + 1 := by
  rw [edgeDegDiamNum_one_eq, ite_eq_right_iff.mpr fun h ↦ False.elim (hΔ h)]

/-- At `Δ = 2`, the triangle `K_3` on `Fin 3` satisfies `Δ(K_3) = 2`, `|E(K_3)| = 3`, and
`L(K_3)^1 = ⊤`, witnessing `h_1(2) = 4 ≠ 2 + 1`. -/
theorem edgeDegDiamNum_one_two_counterexample :
    (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).lineGraph.graphPower 1 = ⊤ ∧
      edgeDegDiamNum 1 2 = 4 ∧
      edgeDegDiamNum 1 2 ≠ 2 + 1 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · ext ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    simp only [graphPower_one, top_adj, ne_eq, Subtype.mk.injEq, lineGraph_adj_iff_exists]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hab : a ≠ b := (mem_edgeSet _).mp he₁
        have hcd : c ≠ d := (mem_edgeSet _).mp he₂
        revert hab hcd hne
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  · rw [edgeDegDiamNum_one_eq]
    rfl
  · rw [edgeDegDiamNum_one_eq]
    decide

/-! ### Cited Literature Bounds and Pentagonal Blowup Tightness Witnesses -/

/-- **Faron–Postle Strong Clique Bound** (Faron–Postle 2019): every finite simple graph `G`
satisfies `ω(L(G)^2) ≤ (4 / 3) Δ(G)^2`. -/
theorem faron_postle_bound
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.strongCliqueIndex : ℝ) ≤ (4 / 3 : ℝ) * (G.maxDegree : ℝ) ^ 2 :=
  SimpleGraph.faron_postle_strongCliqueIndex_le G

/-- **Faron–Postle Conditional Ore-Degree Reduction** (Faron–Postle 2019): for any strong clique
`H ≤ G` and `β ∈ [1 / 4, 1 / 3]`, if every strictly smaller bipartite subgraph `H' ≤ H` satisfies
`|E(H')| ≤ β σ_{G[V(H')]}(H')^2`, then `|E(H)| ≤ ((1 + β) / 4) σ_G(H)^2`. -/
theorem faron_postle_conditional_bound
    {V : Type*} [Finite V] (G : SimpleGraph V) (H : G.Subgraph)
    (hH : H.IsStrongClique) {β : ℝ} (hβ_lo : (1 / 4 : ℝ) ≤ β) (hβ_hi : β ≤ 1 / 3)
    (hbip : ∀ H' : G.Subgraph, H' ≤ H → H'.coe.IsBipartite →
      H'.edgeSet.ncard < H.edgeSet.ncard →
        (H'.edgeSet.ncard : ℝ) ≤ β * (H'.toInducedSubgraph.oreDegree : ℝ) ^ 2) :
    (H.edgeSet.ncard : ℝ) ≤ ((1 + β) / 4) * (H.oreDegree : ℝ) ^ 2 :=
  SimpleGraph.faron_postle_strongClique_oreDegree_reduction G H hH hβ_lo hβ_hi hbip

/-- The Erdős–Nešetřil Strong Chromatic Index Conjecture implies the Strong Clique Conjecture, and
Faron and Postle's Bipartite Strong Clique Conjecture likewise implies the Strong Clique
Conjecture. -/
theorem strong_clique_conjecture_implications :
    (ErdosNesetrilStrongChromaticConjecture → StrongCliqueConjecture) ∧
      (FaronPostleBipartiteConjecture → StrongCliqueConjecture) :=
  ⟨ErdosNesetrilStrongChromaticConjecture.strongCliqueConjecture,
    FaronPostleBipartiteConjecture.strongCliqueConjecture⟩

/-- **Chung–Gyárfás–Tuza–Trotter Bound on `h_2(Δ)`** (Chung–Gyárfás–Tuza–Trotter 1990): for every
`Δ : ℕ`, `h_2(Δ) ≤ (5 / 4) Δ^2 + 1`. -/
theorem chung_gyarfas_tuza_trotter_bound (Δ : ℕ) :
    (edgeDegDiamNum 2 Δ : ℝ) ≤ (5 / 4 : ℝ) * (Δ : ℝ) ^ 2 + 1 :=
  SimpleGraph.edgeDegDiamNum_two_le Δ

/-- **Cambie–Cames van Batenburg–de Joannis de Verclos–Kang Distance-`t` Line-Graph Clique Bound**
(Cambie et al. 2022): for every `t ≥ 1` and every finite simple graph `G`,
`ω(L(G)^t) ≤ (3 / 2) Δ(G)^t`. -/
theorem cambie_batenburg_verclos_kang_bound
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) :
    ((G.lineGraph.graphPower t).cliqueNum : ℝ) ≤ (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ t :=
  SimpleGraph.cambie_batenburg_verclos_kang_lineGraph_power_cliqueNum_le G ht

/-- Deduction of `h_t(Δ) ≤ (3 / 2) Δ^t + 1` for `t ≥ 1` directly from the extremal inequality
`edgeDegDiamNum_sub_one_le_sSup_cliqueNum` and `cambie_batenburg_verclos_kang_bound`. -/
theorem cambie_batenburg_verclos_kang_edgeDegDiamNum_bound {t : ℕ} (ht : 1 ≤ t) (Δ : ℕ) :
    (edgeDegDiamNum t Δ : ℝ) ≤ (3 / 2 : ℝ) * (Δ : ℝ) ^ t + 1 := by
  have hpos : 1 ≤ edgeDegDiamNum t Δ := edgeDegDiamNum_pos t Δ
  have hsub := edgeDegDiamNum_sub_one_le_sSup_cliqueNum t Δ
  obtain ⟨⟨n, G, inst, hmax, hclq⟩, _⟩ := (isGreatest_edgeDegDiam_and_cliqueNum_sets t Δ).2
  let _ : DecidableRel G.Adj := inst
  have hle_nat : edgeDegDiamNum t Δ - 1 ≤ (G.lineGraph.graphPower t).cliqueNum := by
    rwa [hclq]
  have hle_real : ((edgeDegDiamNum t Δ - 1 : ℕ) : ℝ) ≤
      ((G.lineGraph.graphPower t).cliqueNum : ℝ) := Nat.cast_le.mpr hle_nat
  have hcbvk := cambie_batenburg_verclos_kang_bound G ht
  have hpow : (G.maxDegree : ℝ) ^ t ≤ (Δ : ℝ) ^ t :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hmax) t
  have hcast_sub : ((edgeDegDiamNum t Δ - 1 : ℕ) : ℝ) = (edgeDegDiamNum t Δ : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 3 / 2)]

/-- Tightness of `(5 / 4) Δ^2` for both the strong clique index and the strong chromatic index on
the balanced pentagonal blowup `C_5^{(t)}`, together with strict separation below
`(2607 / 1987) Δ^2` for every `t ≥ 1` (proved solely under standard Lean axioms). -/
theorem cycleFiveBlowup_tightness_and_gap {t : ℕ} (ht : 1 ≤ t) :
    2 ≤ (cycleFiveBlowup t).maxDegree ∧
      ((cycleFiveBlowup t).strongCliqueIndex : ℝ) =
        (5 / 4 : ℝ) * ((cycleFiveBlowup t).maxDegree : ℝ) ^ 2 ∧
      (((cycleFiveBlowup t).strongChromaticIndex).toNat : ℝ) =
        (5 / 4 : ℝ) * ((cycleFiveBlowup t).maxDegree : ℝ) ^ 2 ∧
      ((cycleFiveBlowup t).strongCliqueIndex : ℝ) <
        (2607 / 1987 : ℝ) * ((cycleFiveBlowup t).maxDegree : ℝ) ^ 2 := by
  have hmax : 2 ≤ (cycleFiveBlowup t).maxDegree := by
    rw [maxDegree_cycleFiveBlowup]
    omega
  have hclq : ((cycleFiveBlowup t).strongCliqueIndex : ℝ) =
      (5 / 4 : ℝ) * ((cycleFiveBlowup t).maxDegree : ℝ) ^ 2 :=
    strongCliqueIndex_cycleFiveBlowup t
  have hchi_nat : ((cycleFiveBlowup t).strongChromaticIndex).toNat = 5 * t ^ 2 := by
    rw [strongChromaticIndex_def, lineGraph_cycleFiveBlowup_graphPower_two_eq_top,
      chromaticNumber_top_eq_enat_card]
    have hcard : ENat.card (cycleFiveBlowup t).edgeSet = ((5 * t ^ 2 : ℕ) : ℕ∞) := by
      rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq, ncard_edgeSet_cycleFiveBlowup]
    rw [hcard]
    rfl
  have hchi : (((cycleFiveBlowup t).strongChromaticIndex).toNat : ℝ) =
      (5 / 4 : ℝ) * ((cycleFiveBlowup t).maxDegree : ℝ) ^ 2 := by
    rw [hchi_nat, maxDegree_cycleFiveBlowup]
    push_cast
    ring
  have hsq_pos : (0 : ℝ) < ((cycleFiveBlowup t).maxDegree : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < ((cycleFiveBlowup t).maxDegree : ℝ) := by
      exact_mod_cast (by omega : 0 < (cycleFiveBlowup t).maxDegree)
    exact pow_pos hpos 2
  have hlt : ((cycleFiveBlowup t).strongCliqueIndex : ℝ) <
      (2607 / 1987 : ℝ) * ((cycleFiveBlowup t).maxDegree : ℝ) ^ 2 := by
    rw [hclq]
    exact mul_lt_mul_of_pos_right (by norm_num : (5 / 4 : ℝ) < 2607 / 1987) hsq_pos
  exact ⟨hmax, hclq, hchi, hlt⟩

/-- Concrete non-degenerate intended-domain witness on `C_5^{(2)}` (`Δ = 4`, `20` edges) under
standard Lean axioms: `(cycleFiveBlowup 2).maxDegree = 4`,
`(cycleFiveBlowup 2).strongCliqueIndex = 20`, and `20 = (5 / 4) * 4^2 < (2607 / 1987) * 4^2`. -/
theorem cycleFiveBlowup_two_witness :
    (cycleFiveBlowup 2).maxDegree = 4 ∧
      (cycleFiveBlowup 2).strongCliqueIndex = 20 ∧
      ((cycleFiveBlowup 2).strongCliqueIndex : ℝ) =
        (5 / 4 : ℝ) * ((cycleFiveBlowup 2).maxDegree : ℝ) ^ 2 ∧
      ((cycleFiveBlowup 2).strongCliqueIndex : ℝ) <
        (2607 / 1987 : ℝ) * ((cycleFiveBlowup 2).maxDegree : ℝ) ^ 2 := by
  have h := cycleFiveBlowup_tightness_and_gap (t := 2) (by decide)
  refine ⟨?_, ?_, h.2.1, h.2.2.2⟩
  · rw [maxDegree_cycleFiveBlowup]
  · rw [strongCliqueIndex_cycleFiveBlowup_nat]
    norm_num

end Papers.arxiv_2607_02698
