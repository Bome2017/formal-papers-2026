module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O. D.
   Andriantiana, Valisoa R. M. Rakotonarivo, Zekhaya B. Shozi, "Ratio of the number of
   $\mathbf{1}$-nearly independent vertex subsets and the Merrifield-Simmons index",
   arXiv:2604.11813 (v1), https://arxiv.org/abs/2604.11813v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2604_11813.Preliminaries

/-!
# Lower Bounds on the Nearly Independent Ratio $Q(G)$

This module formalizes Section 3 ("Lower bounds") of Audace A. V. Dossou-Olory, Eric O. D.
Andriantiana, Valisoa R. M. Rakotonarivo, and Zekhaya B. Shozi, *"Ratio of the number of
$\mathbf{1}$-nearly independent vertex subsets and the Merrifield-Simmons index"*
(`arXiv:2604.11813v1`), under standard Lean axioms.

## Main declarations

- **General lower bound and non-monotonicity under edge deletion**:
  `nearlyIndepRatio_bot_fin_le`, `nearlyIndepRatio_eq_bot_fin_iff`,
  `merrifieldSimmonsIndex_pathGraph_four`, `nearlyIndepCount_one_pathGraph_four`,
  `nearlyIndepRatio_pathGraph_four`, `pathGraphFourDeleteMiddleIso`,
  `nearlyIndepCount_one_two_copies_top_fin_two`, `merrifieldSimmonsIndex_two_copies_top_fin_two`,
  `nearlyIndepRatio_two_copies_top_fin_two`, `nearlyIndepRatio_pathGraph_four_lt_deleteEdges`.
- **Connected graphs and trees**:
  `nearlyIndepRatio_finStarGraph_le_of_connected`,
  `nearlyIndepRatio_eq_finStarGraph_iff_of_connected`,
  `nearlyIndepRatio_eq_star_formula_iff_of_connected`,
  `nearlyIndepRatio_finStarGraph_le_of_isTree`,
  `nearlyIndepRatio_eq_finStarGraph_iff_of_isTree`.
- **Graphs of maximum degree $1$ and second-smallest ratio over general graphs**:
  `exists_iso_copies_k2_sum_bot_of_maxDegree_eq_one`,
  `one_third_le_nearlyIndepRatio_of_maxDegree_eq_one`,
  `nearlyIndepRatio_eq_one_third_iff_of_maxDegree_eq_one`,
  `nearlyIndepRatio_finStarGraph_strictAntiOn`, `nearlyIndepRatio_finStarGraph_le_of_ne_bot`.
- **Maximum-degree lower bounds, $\Delta = 2$ equality analysis, and universal star bound**:
  `min_one_third_nearlyIndepRatio_finStarGraph_le`, `counterexample_maxDegree_two_equality`,
  `one_third_lt_nearlyIndepRatio_of_maxDegree_eq_two`,
  `two_fifths_le_nearlyIndepRatio_of_maxDegree_eq_two`,
  `nearlyIndepRatio_eq_two_fifths_iff_of_maxDegree_eq_two`,
  `nearlyIndepRatio_eq_min_iff`, `nearlyIndepRatio_eq_min_iff_of_maxDegree_ne_two`,
  `nearlyIndepRatio_finStarGraph_maxDegree_succ_le`,
  `nearlyIndepRatio_eq_finStarGraph_maxDegree_succ_iff`.

## Source correspondence

- `Ratio.tex`, Section 3 (`\label{Sec:LOW}`, lines 249–439):
  - `\label{thm:lower-bound-for-sigma-ratio-general-graphs}` (lines 253–260):
    `nearlyIndepRatio_bot_fin_le`, `nearlyIndepRatio_eq_bot_fin_iff`.
  - Edge-deletion example $P_4$ vs $2K_2$ (lines 263–268):
    `nearlyIndepRatio_pathGraph_four`, `nearlyIndepRatio_two_copies_top_fin_two`,
    `nearlyIndepRatio_pathGraph_four_lt_deleteEdges`.
  - `\label{thm:lower-bound-for-sigma-ratio-of-connected-graphs}` (lines 272–302):
    `nearlyIndepRatio_finStarGraph_le_of_connected`,
    `nearlyIndepRatio_eq_finStarGraph_iff_of_connected`,
    `nearlyIndepRatio_eq_star_formula_iff_of_connected`.
  - `\label{cor:lower-bound-for-sigma-ratio-of-trees}` (lines 307–314):
    `nearlyIndepRatio_finStarGraph_le_of_isTree`,
    `nearlyIndepRatio_eq_finStarGraph_iff_of_isTree`.
  - `\label{thm:lower-bound-for-sigma-ratio-of-general-graphs-of-max-degree-1}` (lines 319–343):
    `exists_iso_copies_k2_sum_bot_of_maxDegree_eq_one`,
    `one_third_le_nearlyIndepRatio_of_maxDegree_eq_one`,
    `nearlyIndepRatio_eq_one_third_iff_of_maxDegree_eq_one`.
  - `\label{Thm:DiscMin}` (lines 349–380): `nearlyIndepRatio_finStarGraph_strictAntiOn`,
    `nearlyIndepRatio_finStarGraph_le_of_ne_bot`.
  - Unlabeled maximum-degree theorem (lines 388–436):
    `min_one_third_nearlyIndepRatio_finStarGraph_le`, `nearlyIndepRatio_eq_min_iff`,
    `nearlyIndepRatio_finStarGraph_maxDegree_succ_le`,
    `nearlyIndepRatio_eq_finStarGraph_maxDegree_succ_iff`.

## Formalization Notes

In `arXiv:2604.11813v1`, Section 3, lines 388–394, the unlabeled theorem on graphs of maximum
degree $\Delta$ states that $\sigma_1(G)/\sigma_0(G) \ge \min\{1/3, \sigma_1(S_{\Delta+1}) /
\sigma_0(S_{\Delta+1})\}$ with equality if and only if $G \cong S_{\Delta+1} \cup
\overline{K_{|V(G)| - \Delta - 1}}$. The inequality holds unconditionally for every finite simple
graph (`min_one_third_nearlyIndepRatio_finStarGraph_le`). However, when $\Delta = 2$,
$Q(S_3) = 2/5 > 1/3$, so $\min\{1/3, Q(S_3)\} = 1/3$ is strictly smaller than $Q(G)$ for every
graph of maximum degree $2$ (`one_third_lt_nearlyIndepRatio_of_maxDegree_eq_two`), and in
particular $G = S_3$ has $\Delta(S_3) = 2$ and $Q(S_3) = 2/5 \ne 1/3$
(`counterexample_maxDegree_two_equality`); in lines 397–401 of the proof, the base case
$n = \Delta + 1$ gives $Q(G) \ge Q(S_{\Delta+1})$, which equals $\min\{1/3, Q(S_{\Delta+1})\}$
for all $\Delta \ne 2$ ($\Delta \in \{0, 1\}$ or $\Delta \ge 3$) where $Q(S_{\Delta+1}) \le 1/3$,
but strictly exceeds the minimum when $\Delta = 2$. We prove both the exact characterization of
equality in the $\min\{1/3, Q(S_{\Delta+1})\}$ bound via the condition $\Delta \ne 2$
(`nearlyIndepRatio_eq_min_iff`) and the sharp bound $Q(G) \ge Q(S_{\Delta+1})$ with equality if
and only if $G \cong S_{\Delta+1} \cup \overline{K_{|V(G)| - \Delta - 1}}$ across all $\Delta \ge 0$
on nonempty finite graphs (`nearlyIndepRatio_finStarGraph_maxDegree_succ_le`,
`nearlyIndepRatio_eq_finStarGraph_maxDegree_succ_iff`).
-/

public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2604_11813

/-! ### 1. General Lower Bound and Non-Monotonicity Under Edge Deletion -/

section GeneralLowerBound

variable {V : Type*}

/-- Every finite graph `G` satisfies $Q(\overline{K_{|V|}}) = 0 \le Q(G)$. -/
theorem nearlyIndepRatio_bot_fin_le [Fintype V] (G : SimpleGraph V) :
    nearlyIndepRatio (⊥ : SimpleGraph (Fin (Fintype.card V))) ≤ nearlyIndepRatio G := by
  rw [nearlyIndepRatio_bot]
  exact nearlyIndepRatio_nonneg G

/-- Equality $Q(G) = Q(\overline{K_{|V|}})$ holds if and only if $G$ is isomorphic to
$\overline{K_{|V|}}$. -/
theorem nearlyIndepRatio_eq_bot_fin_iff [Fintype V] (G : SimpleGraph V) :
    nearlyIndepRatio G = nearlyIndepRatio (⊥ : SimpleGraph (Fin (Fintype.card V))) ↔
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin (Fintype.card V)))) := by
  rw [nearlyIndepRatio_bot, nearlyIndepRatio_eq_zero_iff]
  refine ⟨fun hbot ↦ ?_, fun ⟨iso⟩ ↦ ?_⟩
  · subst hbot
    exact ⟨{ toEquiv := Fintype.equivFin V, map_rel_iff' := Iff.rfl }⟩
  · ext u v
    rw [← iso.map_rel_iff]
    exact Iff.rfl

/-- Decidable adjacency instance for the model star graph `finStarGraph n`. -/
instance instDecidableRelFinStarGraphAdj (n : ℕ) : DecidableRel (finStarGraph n).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ (x.1 = 0 ∨ y.1 = 0)) finStarGraph_adj.symm

private noncomputable def pathGraphFourDeleteZeroIso :
    deleteVerts (SimpleGraph.pathGraph 4) {(0 : Fin 4)} ≃g finStarGraph 3 :=
  ({ toEquiv :=
       { toFun := fun y : Fin 3 ↦
           match y with
           | 0 => ⟨2, by simp [mem_complFinset]⟩
           | 1 => ⟨1, by simp [mem_complFinset]⟩
           | 2 => ⟨3, by simp [mem_complFinset]⟩
         invFun := fun x ↦ if x.1 = 2 then 0 else if x.1 = 1 then 1 else 2
         left_inv := fun y ↦ by fin_cases y <;> decide
         right_inv := fun ⟨x, hx⟩ ↦ by
           have hx0 : x ≠ 0 := by simpa [mem_complFinset] using hx
           fin_cases x <;> simp_all }
     map_rel_iff' := fun {x y} ↦ by
       fin_cases x <;> fin_cases y <;>
         (change (SimpleGraph.pathGraph 4).Adj _ _ ↔ (finStarGraph 3).Adj _ _; decide) } :
    finStarGraph 3 ≃g deleteVerts (SimpleGraph.pathGraph 4) {(0 : Fin 4)}).symm

private noncomputable def pathGraphFourDeleteClosedZeroIso :
    deleteVerts (SimpleGraph.pathGraph 4)
      ((SimpleGraph.pathGraph 4).closedNeighborSet 0) ≃g (⊤ : SimpleGraph (Fin 2)) :=
  ({ toEquiv :=
       { toFun := fun y : Fin 2 ↦
           if y = 0 then ⟨2, by simp [mem_complFinset, SimpleGraph.mem_closedNeighborSet,
             SimpleGraph.pathGraph_adj]⟩
           else ⟨3, by simp [mem_complFinset, SimpleGraph.mem_closedNeighborSet,
             SimpleGraph.pathGraph_adj]⟩
         invFun := fun x ↦ if x.1 = 2 then 0 else 1
         left_inv := fun y ↦ by fin_cases y <;> decide
         right_inv := fun ⟨x, hx⟩ ↦ by
           have hx' := mem_complFinset.mp hx
           fin_cases x
           · exact False.elim (hx' (Or.inl rfl))
           · exact False.elim (hx' (Or.inr (by decide)))
           · simp
           · simp }
     map_rel_iff' := fun {x y} ↦ by
       fin_cases x <;> fin_cases y <;>
         (change (SimpleGraph.pathGraph 4).Adj _ _ ↔ (⊤ : SimpleGraph (Fin 2)).Adj _ _; decide) } :
    (⊤ : SimpleGraph (Fin 2)) ≃g deleteVerts (SimpleGraph.pathGraph 4)
      ((SimpleGraph.pathGraph 4).closedNeighborSet 0)).symm

private noncomputable def pathGraphFourDeleteClosedZeroOneIso :
    deleteVerts (SimpleGraph.pathGraph 4)
      ((SimpleGraph.pathGraph 4).closedNeighborSet 0 ∪
        (SimpleGraph.pathGraph 4).closedNeighborSet 1) ≃g (⊥ : SimpleGraph (Fin 1)) :=
  ({ toEquiv :=
       { toFun := fun _ : Fin 1 ↦ ⟨3, by
           simp [mem_complFinset, SimpleGraph.mem_closedNeighborSet, SimpleGraph.pathGraph_adj]⟩
         invFun := fun _ ↦ 0
         left_inv := fun y ↦ by fin_cases y; rfl
         right_inv := fun ⟨x, hx⟩ ↦ by
           have hx' := mem_complFinset.mp hx
           fin_cases x
           · exact False.elim (hx' (Or.inl (Or.inl rfl)))
           · exact False.elim (hx' (Or.inr (Or.inl rfl)))
           · exact False.elim (hx' (Or.inr (Or.inr (by decide))))
           · rfl }
     map_rel_iff' := fun {x y} ↦ by
       fin_cases x; fin_cases y
       change (SimpleGraph.pathGraph 4).Adj _ _ ↔ (⊥ : SimpleGraph (Fin 1)).Adj _ _; decide } :
    (⊥ : SimpleGraph (Fin 1)) ≃g deleteVerts (SimpleGraph.pathGraph 4)
      ((SimpleGraph.pathGraph 4).closedNeighborSet 0 ∪
        (SimpleGraph.pathGraph 4).closedNeighborSet 1)).symm

/-- Closed form $\sigma_0(P_4) = 8$ for the 4-vertex path graph. -/
theorem merrifieldSimmonsIndex_pathGraph_four :
    (SimpleGraph.pathGraph 4).merrifieldSimmonsIndex = 8 := by
  rw [merrifieldSimmonsIndex_eq_deleteVerts_add (SimpleGraph.pathGraph 4) 0,
    pathGraphFourDeleteZeroIso.merrifieldSimmonsIndex_eq,
    merrifieldSimmonsIndex_finStarGraph (by decide),
    pathGraphFourDeleteClosedZeroIso.merrifieldSimmonsIndex_eq,
    PaperLib.SimpleGraph.merrifieldSimmonsIndex_top, Fintype.card_fin]; norm_num

/-- Closed form $\sigma_1(P_4) = 5$ for the 4-vertex path graph. -/
theorem nearlyIndepCount_one_pathGraph_four :
    nearlyIndepCount (SimpleGraph.pathGraph 4) 1 = 5 := by
  have hN : openNeighborFinset (SimpleGraph.pathGraph 4) 0 = {1} := by
    refine openNeighborFinset_eq_singleton_of_unique_adj (by decide) fun w hw ↦ ?_
    fin_cases w <;> simp_all [SimpleGraph.pathGraph_adj]
  rw [nearlyIndepCount_one_eq_deleteVerts_add (SimpleGraph.pathGraph 4) 0,
    nearlyIndepCount_congr pathGraphFourDeleteZeroIso 1, nearlyIndepCount_one_finStarGraph,
    nearlyIndepCount_congr pathGraphFourDeleteClosedZeroIso 1, nearlyIndepCount_one_top_fin_two,
    hN, Finset.sum_singleton, pathGraphFourDeleteClosedZeroOneIso.merrifieldSimmonsIndex_eq,
    PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot, Fintype.card_fin]; norm_num

/-- Exact ratio $Q(P_4) = 5 / 8$ for the 4-vertex path graph. -/
theorem nearlyIndepRatio_pathGraph_four :
    nearlyIndepRatio (SimpleGraph.pathGraph 4) = 5 / 8 := by
  rw [nearlyIndepRatio_def, nearlyIndepCount_one_pathGraph_four,
    merrifieldSimmonsIndex_pathGraph_four]; norm_num

/-- Deleting the middle edge `{1, 2}` from $P_4$ yields a graph isomorphic to $2K_2$. -/
def pathGraphFourDeleteMiddleIso :
    (SimpleGraph.pathGraph 4).deleteEdges {s((1 : Fin 4), (2 : Fin 4))} ≃g
      ((⊥ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) where
  toEquiv :=
    { toFun := fun | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
      invFun := fun | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 3
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl }
  map_rel_iff' := fun {x y} ↦ by
    fin_cases x <;> fin_cases y <;> (rw [PaperLib.SimpleGraph.bot_boxProd_adj]; decide)

/-- Closed form $\sigma_1(2K_2) = 6$. -/
theorem nearlyIndepCount_one_two_copies_top_fin_two :
    nearlyIndepCount ((⊥ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) 1 = 6 := by
  rw [nearlyIndepCount_one_bot_boxProd, nearlyIndepCount_one_top_fin_two,
    PaperLib.SimpleGraph.merrifieldSimmonsIndex_top, Fintype.card_fin]; norm_num

/-- Closed form $\sigma_0(2K_2) = 9$. -/
theorem merrifieldSimmonsIndex_two_copies_top_fin_two :
    ((⊥ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).merrifieldSimmonsIndex = 9 := by
  rw [PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot_boxProd,
    PaperLib.SimpleGraph.merrifieldSimmonsIndex_top, Fintype.card_fin]; norm_num

/-- Exact ratio $Q(2K_2) = 6 / 9$. -/
theorem nearlyIndepRatio_two_copies_top_fin_two :
    nearlyIndepRatio ((⊥ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) = 6 / 9 := by
  rw [nearlyIndepRatio_def, nearlyIndepCount_one_two_copies_top_fin_two,
    merrifieldSimmonsIndex_two_copies_top_fin_two]; norm_num

/-- Deleting the middle edge of $P_4$ strictly increases the ratio $Q$:
$Q(P_4) = 5/8 < 6/9 = Q(P_4 - \{1, 2\})$. -/
theorem nearlyIndepRatio_pathGraph_four_lt_deleteEdges :
    nearlyIndepRatio (SimpleGraph.pathGraph 4) <
      nearlyIndepRatio ((SimpleGraph.pathGraph 4).deleteEdges {s((1 : Fin 4), (2 : Fin 4))}) := by
  rw [nearlyIndepRatio_pathGraph_four, nearlyIndepRatio_congr pathGraphFourDeleteMiddleIso,
    nearlyIndepRatio_two_copies_top_fin_two]; norm_num

end GeneralLowerBound

/-! ### 2. Lower Bounds for Connected Graphs and Trees -/

section ConnectedAndTrees

variable {V : Type*} [Fintype V]

/-- Every connected graph `G` of order `n = Fintype.card V` satisfies $Q(S_n) \le Q(G)$. -/
theorem nearlyIndepRatio_finStarGraph_le_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    nearlyIndepRatio (finStarGraph (Fintype.card V)) ≤ nearlyIndepRatio G := by
  have : Nonempty V := hG.nonempty
  have hposG : (0 : ℝ) < (G.merrifieldSimmonsIndex : ℝ) :=
    Nat.cast_pos.mpr G.one_le_merrifieldSimmonsIndex
  have hposS : (0 : ℝ) < ((finStarGraph (Fintype.card V)).merrifieldSimmonsIndex : ℝ) :=
    Nat.cast_pos.mpr (finStarGraph (Fintype.card V)).one_le_merrifieldSimmonsIndex
  have h1 : (nearlyIndepCount (finStarGraph (Fintype.card V)) 1 : ℝ) ≤
      (nearlyIndepCount G 1 : ℝ) :=
    Nat.cast_le.mpr (nearlyIndepCount_one_finStarGraph_le_of_connected hG)
  have h0 : (G.merrifieldSimmonsIndex : ℝ) ≤
      ((finStarGraph (Fintype.card V)).merrifieldSimmonsIndex : ℝ) :=
    Nat.cast_le.mpr (merrifieldSimmonsIndex_le_finStarGraph_of_connected hG)
  rw [nearlyIndepRatio_def, nearlyIndepRatio_def, div_le_div_iff₀ hposS hposG]
  exact mul_le_mul h1 h0 (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For a connected graph `G` of order `n = Fintype.card V`, $Q(G) = (n - 1)/(2^{n-1} + 1)$ holds
if and only if `G = SimpleGraph.starGraph r` for some vertex `r : V`. -/
theorem nearlyIndepRatio_eq_star_formula_iff_of_connected {G : SimpleGraph V}
    (hG : G.Connected) :
    nearlyIndepRatio G =
      ((Fintype.card V - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (Fintype.card V - 1) + 1) ↔
      ∃ r : V, G = SimpleGraph.starGraph r := by
  have : Nonempty V := hG.nonempty
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hnot
    have h1_ge : Fintype.card V - 1 ≤ nearlyIndepCount G 1 := by
      simpa [nearlyIndepCount_one_finStarGraph] using
        nearlyIndepCount_one_finStarGraph_le_of_connected hG
    have h1_ne : nearlyIndepCount G 1 ≠ Fintype.card V - 1 :=
      mt (nearlyIndepCount_one_eq_card_sub_one_iff_of_connected hG).mp hnot
    have h1_strict : Fintype.card V ≤ nearlyIndepCount G 1 := by omega
    have h0_le : G.merrifieldSimmonsIndex ≤ 2 ^ (Fintype.card V - 1) + 1 := by
      simpa [merrifieldSimmonsIndex_finStarGraph hn_pos] using
        merrifieldSimmonsIndex_le_finStarGraph_of_connected hG
    have h0_ne : G.merrifieldSimmonsIndex ≠ 2 ^ (Fintype.card V - 1) + 1 :=
      mt (merrifieldSimmonsIndex_eq_two_pow_add_one_iff_of_connected hG).mp hnot
    have h0_strict : G.merrifieldSimmonsIndex ≤ 2 ^ (Fintype.card V - 1) := by omega
    have hposG : (0 : ℝ) < (G.merrifieldSimmonsIndex : ℝ) :=
      Nat.cast_pos.mpr G.one_le_merrifieldSimmonsIndex
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card V - 1) := by positivity
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card V - 1) + 1 := by positivity
    have hrat_ge : (Fintype.card V : ℝ) / (2 : ℝ) ^ (Fintype.card V - 1) ≤ nearlyIndepRatio G := by
      rw [nearlyIndepRatio_def, div_le_div_iff₀ hpow_pos hposG]
      have hc1 : (Fintype.card V : ℝ) ≤ (nearlyIndepCount G 1 : ℝ) := Nat.cast_le.mpr h1_strict
      have hc0 : (G.merrifieldSimmonsIndex : ℝ) ≤ (2 : ℝ) ^ (Fintype.card V - 1) := by
        exact_mod_cast h0_strict
      exact mul_le_mul hc1 hc0 hposG.le (Nat.cast_nonneg _)
    have hrat_gt :
        ((Fintype.card V - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (Fintype.card V - 1) + 1) <
          (Fintype.card V : ℝ) / (2 : ℝ) ^ (Fintype.card V - 1) := by
      rw [Nat.cast_sub hn_pos, Nat.cast_one, div_lt_div_iff₀ hden_pos hpow_pos]
      have hn_real : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr hn_pos
      linarith
    linarith
  · rintro ⟨r, rfl⟩
    exact nearlyIndepRatio_starGraph r

/-- For a connected graph `G` of order `n = Fintype.card V`, $Q(G) = Q(S_n)$ holds if and only if
`G` is isomorphic to $S_n$. -/
theorem nearlyIndepRatio_eq_finStarGraph_iff_of_connected {G : SimpleGraph V}
    (hG : G.Connected) :
    nearlyIndepRatio G = nearlyIndepRatio (finStarGraph (Fintype.card V)) ↔
      Nonempty (G ≃g finStarGraph (Fintype.card V)) := by
  have : Nonempty V := hG.nonempty
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub hn_pos, Nat.cast_one]
  rw [nearlyIndepRatio_finStarGraph hn_pos, ← hsub,
    nearlyIndepRatio_eq_star_formula_iff_of_connected hG, nonempty_iso_finStarGraph_iff]

/-- Every tree `T` of order `n = Fintype.card V` satisfies $Q(S_n) \le Q(T)$. -/
theorem nearlyIndepRatio_finStarGraph_le_of_isTree {T : SimpleGraph V} (hT : T.IsTree) :
    nearlyIndepRatio (finStarGraph (Fintype.card V)) ≤ nearlyIndepRatio T :=
  nearlyIndepRatio_finStarGraph_le_of_connected hT.connected

/-- For a tree `T` of order `n = Fintype.card V`, $Q(T) = Q(S_n)$ holds if and only if `T` is
isomorphic to $S_n$. -/
theorem nearlyIndepRatio_eq_finStarGraph_iff_of_isTree {T : SimpleGraph V} (hT : T.IsTree) :
    nearlyIndepRatio T = nearlyIndepRatio (finStarGraph (Fintype.card V)) ↔
      Nonempty (T ≃g finStarGraph (Fintype.card V)) :=
  nearlyIndepRatio_eq_finStarGraph_iff_of_connected hT.connected

end ConnectedAndTrees

/-! ### 3. Maximum Degree $1$ and Component Decomposition -/

section MaxDegreeOne

/-- Closed form $\Delta(S_n) = n - 1$ for every `n : ℕ`. -/
@[simp]
theorem maxDegree_finStarGraph (n : ℕ) : (finStarGraph n).maxDegree = n - 1 := by
  rcases n with _ | m
  · simp
  · rcases m with _ | k
    · simp
    · have huniv : (finStarGraph (k + 2)).IsUniversal 0 := fun w hw ↦
        finStarGraph_adj.mpr ⟨hw, Or.inl rfl⟩
      have hdeg0 : (finStarGraph (k + 2)).degree 0 = k + 1 := by
        have h := ((finStarGraph (k + 2)).degree_eq_card_sub_one 0).mpr huniv
        rwa [Fintype.card_fin] at h
      have hlt : (finStarGraph (k + 2)).maxDegree < k + 2 := by
        simpa [Fintype.card_fin] using (finStarGraph (k + 2)).maxDegree_lt_card_verts
      have hge : k + 1 ≤ (finStarGraph (k + 2)).maxDegree :=
        hdeg0 ▸ (finStarGraph (k + 2)).degree_le_maxDegree 0
      change (finStarGraph (k + 2)).maxDegree = k + 1
      omega

/-- In particular, $\Delta(S_3) = 2$. -/
theorem maxDegree_finStarGraph_three : (finStarGraph 3).maxDegree = 2 := by
  rw [maxDegree_finStarGraph]

private instance instDecidableRelComapAdj {α β : Type*} (f : α → β) (G : SimpleGraph β)
    [DecidableRel G.Adj] : DecidableRel (G.comap f).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj (f x) (f y)))

private theorem degree_le_of_embedding {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} {G : SimpleGraph β} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H ↪g G) (x : α) : H.degree x ≤ G.degree (f x) := by
  rw [← H.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  exact Fintype.card_le_of_embedding (f.mapNeighborSet x)

private theorem maxDegree_le_of_embedding {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} {G : SimpleGraph β} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H ↪g G) : H.maxDegree ≤ G.maxDegree := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
  exact (degree_le_of_embedding f x).trans (G.degree_le_maxDegree (f x))

private theorem degree_compGraph_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.ConnectedComponent) (x : compFinset C) :
    (compGraph C).degree x = G.degree x.1 := by
  let emb : compGraph C ↪g G := SimpleGraph.Embedding.comap
    (Function.Embedding.subtype (· ∈ compFinset C)) G
  refine (SimpleGraph.Embedding.degree_eq_of_neighborSet_subset_range (f := emb) ?_).symm
  intro w hw
  have hadj : G.Adj x.1 w := hw
  have hxC : G.connectedComponentMk x.1 = C := mem_compFinset.mp x.2
  have hwC : w ∈ C := (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    hadj.symm).trans hxC
  exact ⟨⟨w, mem_compFinset.mpr hwC⟩, rfl⟩

private theorem maxDegree_compGraph_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.ConnectedComponent) :
    (compGraph C).maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_embedding
    (SimpleGraph.Embedding.comap (Function.Embedding.subtype (· ∈ compFinset C)) G)

private theorem exists_compGraph_maxDegree_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ C ∈ connectedComponentsFinset G, (compGraph C).maxDegree = G.maxDegree := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let C := G.connectedComponentMk v
  have hvC : v ∈ compFinset C := mem_compFinset.mpr rfl
  refine ⟨C, mem_connectedComponentsFinset G C, le_antisymm (maxDegree_compGraph_le C) ?_⟩
  rw [hv, ← degree_compGraph_eq C ⟨v, hvC⟩]
  exact (compGraph C).degree_le_maxDegree ⟨v, hvC⟩

private noncomputable def isolatedEdgeIsoSum {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) (hu : ∀ w, G.Adj u w → w = v) (hv : ∀ w, G.Adj v w → w = u) :
    G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g deleteVerts G ({u, v} : Set V) := by
  classical
  have huv : u ≠ v := G.ne_of_adj hadj
  exact
    ({ toEquiv :=
         { toFun := fun | Sum.inl 0 => u | Sum.inl 1 => v | Sum.inr z => z.1
           invFun := fun x ↦
             if hxu : x = u then Sum.inl 0
             else if hxv : x = v then Sum.inl 1
             else Sum.inr ⟨x, mem_complFinset.mpr (by simp [hxu, hxv])⟩
           left_inv := fun p ↦ by
             rcases p with i | ⟨z, hz⟩
             · fin_cases i <;> simp [huv.symm]
             · have hz' : z ≠ u ∧ z ≠ v := by simpa [mem_complFinset] using hz
               simp [hz'.1, hz'.2]
           right_inv := fun x ↦ by
             by_cases hxu : x = u
             · subst hxu; simp
             · by_cases hxv : x = v
               · subst hxv; simp [huv.symm]
               · simp [hxu, hxv] }
       map_rel_iff' := fun {p q} ↦ by
         rcases p with i | ⟨z, hz⟩ <;> rcases q with j | ⟨w, hw⟩
         · fin_cases i <;> fin_cases j
           · exact iff_of_false (G.loopless.irrefl _) (by simp)
           · exact iff_of_true hadj (by simp)
           · exact iff_of_true hadj.symm (by simp)
           · exact iff_of_false (G.loopless.irrefl _) (by simp)
         · have hw' : w ≠ u ∧ w ≠ v := by simpa [mem_complFinset] using hw
           fin_cases i
           · exact iff_of_false (fun h ↦ hw'.2 (hu w h)) (by simp)
           · exact iff_of_false (fun h ↦ hw'.1 (hv w h)) (by simp)
         · have hz' : z ≠ u ∧ z ≠ v := by simpa [mem_complFinset] using hz
           fin_cases j
           · exact iff_of_false (fun h ↦ hz'.2 (hu z h.symm)) (by simp)
           · exact iff_of_false (fun h ↦ hz'.1 (hv z h.symm)) (by simp)
         · simp } :
      ((⊤ : SimpleGraph (Fin 2)) ⊕g deleteVerts G ({u, v} : Set V)) ≃g G).symm

private def zeroCopiesBoxProdSumIso (m : ℕ) :
    (((⊥ : SimpleGraph (Fin 0)) □ (⊤ : SimpleGraph (Fin 2))) ⊕g
      (⊥ : SimpleGraph (Fin m))) ≃g (⊥ : SimpleGraph (Fin m)) where
  toEquiv :=
    { toFun := fun | Sum.inl ⟨i, _⟩ => Fin.elim0 i | Sum.inr k => k
      invFun := Sum.inr
      left_inv := fun p ↦ by cases p with | inl q => exact Fin.elim0 q.1 | inr _ => rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {p q} ↦ by
    rcases p with ⟨i, _⟩ | _
    · exact Fin.elim0 i
    · rcases q with ⟨j, _⟩ | _
      · exact Fin.elim0 j
      · simp

private def addOneCopiesBoxProdIso (t : ℕ) :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g ((⊥ : SimpleGraph (Fin t)) □ (⊤ : SimpleGraph (Fin 2)))) ≃g
      ((⊥ : SimpleGraph (Fin (t + 1))) □ (⊤ : SimpleGraph (Fin 2))) where
  toEquiv :=
    { toFun := fun | Sum.inl j => (0, j) | Sum.inr (i, j) => (i.succ, j)
      invFun := fun ⟨i, j⟩ ↦ Fin.cases (Sum.inl j) (fun k ↦ Sum.inr (k, j)) i
      left_inv := fun p ↦ by rcases p with j | ⟨i, j⟩ <;> simp
      right_inv := fun ⟨i, j⟩ ↦ by refine Fin.cases ?_ ?_ i <;> simp }
  map_rel_iff' := fun {p q} ↦ by
    rcases p with _ | ⟨i₁, _⟩ <;> rcases q with _ | ⟨i₂, _⟩
    · simp
    · simp [(Fin.succ_ne_zero i₂).symm]
    · simp [Fin.succ_ne_zero i₁]
    · simp [Fin.succ_inj]

private def sumAssocIso {α β γ : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    (G₃ : SimpleGraph γ) : (G₁ ⊕g (G₂ ⊕g G₃)) ≃g ((G₁ ⊕g G₂) ⊕g G₃) where
  toEquiv := (Equiv.sumAssoc α β γ).symm
  map_rel_iff' := fun {x y} ↦ by rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp

private def finCongrBotIso {a b : ℕ} (h : a = b) :
    (⊥ : SimpleGraph (Fin a)) ≃g (⊥ : SimpleGraph (Fin b)) where
  toEquiv := finCongr h
  map_rel_iff' := Iff.rfl

private theorem exists_iso_copies_k2_sum_bot_of_maxDegree_le_one_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.maxDegree ≤ 1 →
      ∃ t, 2 * t ≤ n ∧
        Nonempty (H ≃g ((⊥ : SimpleGraph (Fin t)) □ (⊤ : SimpleGraph (Fin 2))) ⊕g
          (⊥ : SimpleGraph (Fin (n - 2 * t)))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hcard hΔ
    by_cases hbot : H = ⊥
    · refine ⟨0, Nat.zero_le n, ?_⟩
      let isoBot : H ≃g (⊥ : SimpleGraph (Fin (n - 2 * 0))) :=
        { toEquiv := Fintype.equivFinOfCardEq (by omega)
          map_rel_iff' := fun {x y} ↦ by simp [hbot] }
      exact ⟨isoBot.trans (zeroCopiesBoxProdSumIso (n - 2 * 0)).symm⟩
    · have hex_edge : ∃ u v : W, H.Adj u v := by
        by_contra hno; push Not at hno; exact hbot (by ext u v; simp [hno u v])
      obtain ⟨u, v, hadj⟩ := hex_edge
      have hu_deg : H.degree u = 1 :=
        le_antisymm ((H.degree_le_maxDegree u).trans hΔ) hadj.degree_pos_left
      have hv_deg : H.degree v = 1 :=
        le_antisymm ((H.degree_le_maxDegree v).trans hΔ) hadj.symm.degree_pos_left
      obtain ⟨_, _, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu_deg
      obtain ⟨_, _, hv_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv_deg
      have hu_only : ∀ w, H.Adj u w → w = v := fun w hw ↦
        (hu_uniq w hw).trans (hu_uniq v hadj).symm
      have hv_only : ∀ w, H.Adj v w → w = u := fun w hw ↦
        (hv_uniq w hw).trans (hv_uniq u hadj.symm).symm
      let H' := deleteVerts H ({u, v} : Set W)
      have hcard' : Fintype.card (complFinset ({u, v} : Set W)) = n - 2 := by
        rw [card_complFinset_pair (H.ne_of_adj hadj), hcard]
      have hn2 : 2 ≤ n := by
        classical
        have hc2 := Finset.card_le_card (Finset.subset_univ ({u, v} : Finset W))
        rwa [Finset.card_pair (H.ne_of_adj hadj), Finset.card_univ, hcard] at hc2
      have hΔ' : H'.maxDegree ≤ 1 :=
        (maxDegree_le_of_embedding (SimpleGraph.Embedding.comap
          (Function.Embedding.subtype (· ∈ complFinset ({u, v} : Set W))) H)).trans hΔ
      obtain ⟨t', ht'_le, ⟨iso'⟩⟩ := ih (n - 2) (by omega) H' hcard' hΔ'
      refine ⟨t' + 1, by omega, ?_⟩
      exact ⟨((isolatedEdgeIsoSum hadj hu_only hv_only).trans
        (SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl iso')).trans
        ((sumAssocIso _ _ _).trans (SimpleGraph.Iso.sumCongr
          (addOneCopiesBoxProdIso t') (finCongrBotIso (by omega))))⟩

/-- Every finite graph `G` of maximum degree $\Delta(G) = 1$ decomposes as
$G \cong tK_2 \cup \overline{K_{|V| - 2t}}$ for some $t \ge 1$ with $2t \le |V|$. -/
theorem exists_iso_copies_k2_sum_bot_of_maxDegree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree = 1) :
    ∃ t ≥ 1, 2 * t ≤ Fintype.card V ∧
      Nonempty (G ≃g ((⊥ : SimpleGraph (Fin t)) □ (⊤ : SimpleGraph (Fin 2))) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - 2 * t)))) := by
  obtain ⟨t, ht_le, ⟨iso⟩⟩ :=
    exists_iso_copies_k2_sum_bot_of_maxDegree_le_one_aux (Fintype.card V) G rfl hΔ.le
  have ht_pos : 1 ≤ t := by
    rcases t with _ | _
    · exfalso
      have hQ0 : nearlyIndepRatio G = 0 := by
        rw [nearlyIndepRatio_congr iso, nearlyIndepRatio_sum_bot, nearlyIndepRatio_bot_boxProd]
        simp
      have hdeg0 : G.maxDegree = 0 :=
        SimpleGraph.maxDegree_eq_zero_iff.mpr (nearlyIndepRatio_eq_zero_iff.mp hQ0)
      omega
    · omega
  exact ⟨t, ht_pos, ht_le, ⟨iso⟩⟩

private def oneCopyBoxProdIso {W : Type*} (H : SimpleGraph W) :
    ((⊥ : SimpleGraph (Fin 1)) □ H) ≃g H where
  toEquiv :=
    { toFun := Prod.snd, invFun := (0, ·), right_inv := fun _ ↦ rfl
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i; rfl }
  map_rel_iff' := fun {p q} ↦ by
    rcases p with ⟨i, _⟩; rcases q with ⟨j, _⟩; fin_cases i; fin_cases j; simp

/-- Every finite graph `G` with maximum degree $\Delta(G) = 1$ satisfies $1 / 3 \le Q(G)$. -/
theorem one_third_le_nearlyIndepRatio_of_maxDegree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree = 1) :
    (1 : ℝ) / 3 ≤ nearlyIndepRatio G := by
  obtain ⟨t, ht, _, ⟨iso⟩⟩ := exists_iso_copies_k2_sum_bot_of_maxDegree_eq_one hΔ
  rw [nearlyIndepRatio_congr iso, nearlyIndepRatio_sum_bot, nearlyIndepRatio_bot_boxProd,
    nearlyIndepRatio_top_fin_two]
  have ht' : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  linarith

/-- For a finite graph `G` with maximum degree $\Delta(G) = 1$, $Q(G) = 1 / 3$ holds if and only if
$G \cong K_2 \cup \overline{K_{|V| - 2}}$. -/
theorem nearlyIndepRatio_eq_one_third_iff_of_maxDegree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree = 1) :
    nearlyIndepRatio G = (1 : ℝ) / 3 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))) := by
  refine ⟨fun heq ↦ ?_, fun ⟨iso⟩ ↦ ?_⟩
  · obtain ⟨t, ht, _, ⟨iso⟩⟩ := exists_iso_copies_k2_sum_bot_of_maxDegree_eq_one hΔ
    rw [nearlyIndepRatio_congr iso, nearlyIndepRatio_sum_bot, nearlyIndepRatio_bot_boxProd,
      nearlyIndepRatio_top_fin_two] at heq
    have ht1 : t = 1 := Nat.cast_inj.mp (by push_cast; linarith : (t : ℝ) = (1 : ℕ))
    subst ht1; change Nonempty (G ≃g _ ⊕g (⊥ : SimpleGraph (Fin (Fintype.card V - 2 * 1))))
    exact ⟨iso.trans (SimpleGraph.Iso.sumCongr (oneCopyBoxProdIso _) SimpleGraph.Iso.refl)⟩
  · rw [nearlyIndepRatio_congr iso, nearlyIndepRatio_sum_bot, nearlyIndepRatio_top_fin_two]

end MaxDegreeOne

/-! ### 4. Second-Smallest Ratio Over General Graphs of Order $n \ge 4$ -/

section DisconnectedMin

private theorem nearlyIndepRatio_finStarGraph_succ_lt {j : ℕ} (hj : 3 ≤ j) :
    nearlyIndepRatio (finStarGraph (j + 1)) < nearlyIndepRatio (finStarGraph j) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
  rw [nearlyIndepRatio_finStarGraph (by omega), nearlyIndepRatio_finStarGraph (by omega)]
  have hsub1 : (m + 3 + 1) - 1 = m + 3 := by omega
  have hsub2 : (m + 3) - 1 = m + 2 := by omega
  rw [hsub1, hsub2]
  have hpow : (2 : ℝ) ^ (m + 3) = 2 * (2 : ℝ) ^ (m + 2) := by ring
  have h2m : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith [show (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity), hpow]; push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

private theorem nearlyIndepRatio_finStarGraph_add_lt {a : ℕ} (ha : 3 ≤ a) :
    ∀ d : ℕ, nearlyIndepRatio (finStarGraph (a + (d + 1))) < nearlyIndepRatio (finStarGraph a)
  | 0 => nearlyIndepRatio_finStarGraph_succ_lt ha
  | d + 1 => by
    have hstep := nearlyIndepRatio_finStarGraph_succ_lt (le_trans ha (Nat.le_add_right a (d + 1)))
    rw [show a + (d + 1 + 1) = a + (d + 1) + 1 by omega]
    exact hstep.trans (nearlyIndepRatio_finStarGraph_add_lt ha d)

/-- The star ratio $j \mapsto Q(S_j) = (j - 1)/(2^{j-1} + 1)$ is strictly decreasing for integers
$j \ge 3$. -/
theorem nearlyIndepRatio_finStarGraph_strictAntiOn :
    StrictAntiOn (fun j : ℕ ↦ nearlyIndepRatio (finStarGraph j)) (Set.Ici 3) := by
  intro a ha b _ hab
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  exact nearlyIndepRatio_finStarGraph_add_lt ha d

/-- Every non-edgeless finite graph `G` of order $n \ge 4$ satisfies $Q(S_n) \le Q(G)$. -/
theorem nearlyIndepRatio_finStarGraph_le_of_ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 4 ≤ Fintype.card V) (hG : G ≠ ⊥) :
    nearlyIndepRatio (finStarGraph (Fintype.card V)) ≤ nearlyIndepRatio G := by
  classical
  have hn3 : (3 : ℕ) ≤ Fintype.card V := le_trans (by decide) hn
  by_cases hcomp : ∃ C ∈ connectedComponentsFinset G, 3 ≤ Fintype.card (compFinset C)
  · obtain ⟨C, hC_mem, hC_card⟩ := hcomp
    have hsum_ge : nearlyIndepRatio (compGraph C) ≤ nearlyIndepRatio G := by
      rw [nearlyIndepRatio_eq_sum_connectedComponentsFinset G]
      exact Finset.single_le_sum (fun D _ ↦ nearlyIndepRatio_nonneg (compGraph D)) hC_mem
    have hC_le_V : Fintype.card (compFinset C) ≤ Fintype.card V := by
      rw [Fintype.card_coe]; exact Finset.card_le_univ (compFinset C)
    have hstar_anti := nearlyIndepRatio_finStarGraph_strictAntiOn.antitoneOn hC_card hn3 hC_le_V
    exact hstar_anti.trans
      ((nearlyIndepRatio_finStarGraph_le_of_connected (connected_compGraph C)).trans hsum_ge)
  · push Not at hcomp
    have hΔ_le : G.maxDegree ≤ 1 := by
      refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
      let C := G.connectedComponentMk v
      have hvC : v ∈ compFinset C := mem_compFinset.mpr rfl
      rw [← degree_compGraph_eq C ⟨v, hvC⟩]
      have hcard_lt := hcomp C (mem_connectedComponentsFinset G C)
      have hdeg_lt := (compGraph C).degree_lt_card_verts ⟨v, hvC⟩
      omega
    have hΔ_ne_zero : G.maxDegree ≠ 0 := mt SimpleGraph.maxDegree_eq_zero_iff.mp hG
    have hQ_ge := one_third_le_nearlyIndepRatio_of_maxDegree_eq_one (G := G) (by omega)
    have hS4 : nearlyIndepRatio (finStarGraph 4) = (1 : ℝ) / 3 := by
      rw [nearlyIndepRatio_finStarGraph (by decide)]; norm_num
    linarith [nearlyIndepRatio_finStarGraph_strictAntiOn.antitoneOn (by decide : (3 : ℕ) ≤ 4)
      hn3 hn]

end DisconnectedMin

/-! ### 5. Maximum-Degree Lower Bounds, $\Delta = 2$ Analysis, and Universal Star Bound -/

section MaxDegreeGeneral

private theorem maxDegree_sum_bot {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (H : SimpleGraph α) [DecidableRel H.Adj] :
    (H ⊕g (⊥ : SimpleGraph β)).maxDegree = H.maxDegree := by
  let emb : H ↪g H ⊕g (⊥ : SimpleGraph β) :=
    { toEmbedding := Function.Embedding.inl, map_rel_iff' := SimpleGraph.sum_adj_inl }
  have hdeg_inl : ∀ a : α, (H ⊕g (⊥ : SimpleGraph β)).degree (Sum.inl a) = H.degree a := fun a ↦
    SimpleGraph.Embedding.degree_eq_of_neighborSet_subset_range (f := emb) fun x hx ↦ by
      rcases x with a' | b
      · exact ⟨a', rfl⟩
      · exact False.elim (SimpleGraph.not_adj_sum_inl_inr (G := H) (H := ⊥) a b hx)
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_) ?_
  · rcases x with a | b
    · rw [hdeg_inl a]; exact H.degree_le_maxDegree a
    · have hiso : (H ⊕g (⊥ : SimpleGraph β)).IsIsolated (Sum.inr b) := fun y hy ↦ by
        rcases y with _ | _ <;> simp at hy
      rw [hiso.degree_eq_zero]; exact Nat.zero_le _
  · obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
    rw [hv, ← hdeg_inl v]
    exact (H ⊕g (⊥ : SimpleGraph β)).degree_le_maxDegree (Sum.inl v)

private noncomputable def minStarBound (d : ℕ) : ℝ :=
  min ((1 : ℝ) / 3) (nearlyIndepRatio (finStarGraph (d + 1)))

private theorem nearlyIndepRatio_finStarGraph_one : nearlyIndepRatio (finStarGraph 1) = 0 := by
  rw [nearlyIndepRatio_finStarGraph (by decide)]; norm_num

private theorem nearlyIndepRatio_finStarGraph_two : nearlyIndepRatio (finStarGraph 2) = 1 / 3 := by
  rw [nearlyIndepRatio_finStarGraph (by decide)]; norm_num

private theorem nearlyIndepRatio_finStarGraph_three :
    nearlyIndepRatio (finStarGraph 3) = 2 / 5 := by
  rw [nearlyIndepRatio_finStarGraph (by decide)]; norm_num

private theorem nearlyIndepRatio_finStarGraph_four :
    nearlyIndepRatio (finStarGraph 4) = 1 / 3 := by
  rw [nearlyIndepRatio_finStarGraph (by decide)]; norm_num

private theorem nearlyIndepRatio_finStarGraph_succ_le_one_third_of_ne_two {d : ℕ} (hd : d ≠ 2) :
    nearlyIndepRatio (finStarGraph (d + 1)) ≤ 1 / 3 := by
  rcases d with _ | _ | _ | k
  · rw [nearlyIndepRatio_finStarGraph_one]; norm_num
  · rw [nearlyIndepRatio_finStarGraph_two]
  · exact False.elim (hd rfl)
  · rw [← nearlyIndepRatio_finStarGraph_four]
    exact nearlyIndepRatio_finStarGraph_strictAntiOn.antitoneOn (by decide : (3 : ℕ) ≤ 4)
      (by omega : (3 : ℕ) ≤ k + 4) (by omega)

private theorem minStarBound_eq_of_ne_two {d : ℕ} (hd : d ≠ 2) :
    minStarBound d = nearlyIndepRatio (finStarGraph (d + 1)) :=
  min_eq_right (nearlyIndepRatio_finStarGraph_succ_le_one_third_of_ne_two hd)

private theorem minStarBound_two : minStarBound 2 = 1 / 3 := by
  change min ((1 : ℝ) / 3) (nearlyIndepRatio (finStarGraph 3)) = 1 / 3
  rw [nearlyIndepRatio_finStarGraph_three]; norm_num

private theorem minStarBound_anti_of_one_le {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    minStarBound d₂ ≤ minStarBound d₁ := by
  rcases d₁ with _ | _ | _ | _ | k
  · omega
  · change minStarBound d₂ ≤ minStarBound 1
    rw [minStarBound_eq_of_ne_two (d := 1) (by decide), nearlyIndepRatio_finStarGraph_two]
    exact min_le_left _ _
  · change minStarBound d₂ ≤ minStarBound 2
    rw [minStarBound_two]; exact min_le_left _ _
  · change minStarBound d₂ ≤ minStarBound 3
    rw [minStarBound_eq_of_ne_two (d := 3) (by decide), nearlyIndepRatio_finStarGraph_four]
    exact min_le_left _ _
  · have h1_ne : k + 4 ≠ 2 := by omega
    have h2_ne : d₂ ≠ 2 := by omega
    change minStarBound d₂ ≤ minStarBound (k + 4)
    rw [minStarBound_eq_of_ne_two h1_ne, minStarBound_eq_of_ne_two h2_ne]
    exact nearlyIndepRatio_finStarGraph_strictAntiOn.antitoneOn
      (by omega : (3 : ℕ) ≤ (k + 4) + 1) (by omega : (3 : ℕ) ≤ d₂ + 1) (by omega)

private theorem ncard_closedNeighborSet_eq_degree_succ {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
    (H.closedNeighborSet v).ncard = H.degree v + 1 := by
  have heq : H.closedNeighborSet v = insert v (H.neighborSet v) := by
    ext w; simp [SimpleGraph.mem_closedNeighborSet]
  rw [heq, Set.ncard_insert_of_notMem (H.loopless.irrefl v) (Set.toFinite _), H.ncard_neighborSet v]

private theorem deleteVerts_singleton_ne_bot_of_connected {W : Type*} [Fintype W]
    {C : SimpleGraph W} [DecidableRel C.Adj] (hC : C.Connected) (v : W)
    (hcard : C.degree v + 1 < Fintype.card W) :
    deleteVerts C {v} ≠ ⊥ := by
  have hcompl_pos : 1 ≤ Fintype.card (complFinset (C.closedNeighborSet v)) := by
    rw [card_complFinset, ncard_closedNeighborSet_eq_degree_succ]; omega
  obtain ⟨⟨z, hz⟩⟩ := Fintype.card_pos_iff.mp hcompl_pos
  have hz_not : z ≠ v ∧ ¬ C.Adj v z := by
    have h := mem_complFinset.mp hz; rw [SimpleGraph.mem_closedNeighborSet, not_or] at h; exact h
  obtain ⟨p⟩ := hC z v
  cases p with
  | nil => exact False.elim (hz_not.1 rfl)
  | @cons _ y _ hzy _ =>
    have hyv : y ≠ v := fun h ↦ hz_not.2 (h ▸ hzy).symm
    intro hbot
    have hadj : (deleteVerts C {v}).Adj ⟨z, mem_complFinset.mpr (by simpa using hz_not.1)⟩
        ⟨y, mem_complFinset.mpr (by simpa using hyv)⟩ := hzy
    rw [hbot] at hadj; exact hadj

private theorem ratio_gt_of_rec_bounds {b : ℝ} {m m₁ m₂ c c₁ c₂ s : ℕ}
    (hm_pos : 0 < m) (hm : m = m₁ + m₂) (hc : c = c₁ + c₂ + s)
    (h₁ : b * (m₁ : ℝ) ≤ (c₁ : ℝ)) (h₂ : b * (m₂ : ℝ) < (c₂ : ℝ) + (s : ℝ)) :
    b < (c : ℝ) / (m : ℝ) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  rw [lt_div_iff₀ hm_real, hm, hc]; push_cast; linarith

private theorem connected_strict_step_minStarBound.{u} {W : Type u} [Fintype W]
    {C : SimpleGraph W} [DecidableRel C.Adj] (hC : C.Connected) (hΔ_pos : 1 ≤ C.maxDegree)
    (hgt : C.maxDegree + 1 < Fintype.card W)
    (ih : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < Fintype.card W → minStarBound H.maxDegree ≤ nearlyIndepRatio H) :
    minStarBound C.maxDegree < nearlyIndepRatio C := by
  classical
  have : Nonempty W := hC.nonempty
  obtain ⟨v, hv_deg_symm⟩ := C.exists_maximal_degree_vertex
  have hv_deg : C.degree v = C.maxDegree := hv_deg_symm.symm
  obtain ⟨Δ, hΔ_eq⟩ : ∃ Δ, C.maxDegree = Δ := ⟨C.maxDegree, rfl⟩
  rw [hΔ_eq] at hv_deg hΔ_pos hgt ⊢
  have hcard₁ : Fintype.card (complFinset ({v} : Set W)) < Fintype.card W := by
    rw [card_complFinset_singleton]; have : 1 ≤ Fintype.card W := Fintype.card_pos; omega
  have hcard₂_eq : Fintype.card (complFinset (C.closedNeighborSet v)) =
      Fintype.card W - (Δ + 1) := by
    rw [card_complFinset, ncard_closedNeighborSet_eq_degree_succ, hv_deg]
  have hcard₂ : Fintype.card (complFinset (C.closedNeighborSet v)) < Fintype.card W := by
    rw [hcard₂_eq]; omega
  have hC₁_ne_bot : deleteVerts C {v} ≠ ⊥ :=
    deleteVerts_singleton_ne_bot_of_connected hC v (hv_deg ▸ hgt)
  have hΔ₁_pos : 1 ≤ (deleteVerts C {v}).maxDegree := by
    have hne0 := mt SimpleGraph.maxDegree_eq_zero_iff.mp hC₁_ne_bot; omega
  have hΔ₁_le : (deleteVerts C {v}).maxDegree ≤ Δ := by
    rw [← hΔ_eq]
    exact maxDegree_le_of_embedding
      (SimpleGraph.Embedding.comap (Function.Embedding.subtype (· ∈ complFinset {v})) C)
  have hC₁_bound : minStarBound Δ ≤ nearlyIndepRatio (deleteVerts C {v}) :=
    (minStarBound_anti_of_one_le hΔ₁_pos hΔ₁_le).trans (ih (deleteVerts C {v}) hcard₁)
  have hposC₁ : (0 : ℝ) < ((deleteVerts C {v}).merrifieldSimmonsIndex : ℝ) :=
    Nat.cast_pos.mpr (deleteVerts C {v}).one_le_merrifieldSimmonsIndex
  have hC₁_mul : minStarBound Δ * ((deleteVerts C {v}).merrifieldSimmonsIndex : ℝ) ≤
      (nearlyIndepCount (deleteVerts C {v}) 1 : ℝ) := by
    rwa [nearlyIndepRatio_def, le_div_iff₀ hposC₁] at hC₁_bound
  have hrec0 := merrifieldSimmonsIndex_eq_deleteVerts_add C v
  have hrec1 := nearlyIndepCount_one_eq_deleteVerts_add C v
  obtain ⟨S, hS_eq⟩ : ∃ S,
      (∑ x ∈ openNeighborFinset C v,
        (deleteVerts C
          (C.closedNeighborSet v ∪ C.closedNeighborSet x)).merrifieldSimmonsIndex) = S := ⟨_, rfl⟩
  rw [hS_eq] at hrec1
  have hN_card : (openNeighborFinset C v).card = Δ := by
    rw [card_openNeighborFinset_eq_degree, hv_deg]
  rw [nearlyIndepRatio_def]
  by_cases hC₂_bot : deleteVerts C (C.closedNeighborSet v) = ⊥
  · have hC₂_ms : (deleteVerts C (C.closedNeighborSet v)).merrifieldSimmonsIndex =
        2 ^ (Fintype.card W - (Δ + 1)) := by
      have hm := merrifieldSimmonsIndex_eq_two_pow_card_iff.mpr hC₂_bot; rwa [hcard₂_eq] at hm
    have hterm_gt : ∀ x ∈ openNeighborFinset C v,
        2 ^ (Fintype.card W - (Δ + 1)) <
          (2 ^ Δ + 1) * (deleteVerts C
            (C.closedNeighborSet v ∪ C.closedNeighborSet x)).merrifieldSimmonsIndex := by
      intro x hx
      have hadj_vx : C.Adj v x := mem_openNeighborFinset.mp hx
      have hKx_bot : deleteVerts C (C.closedNeighborSet v ∪ C.closedNeighborSet x) = ⊥ := by
        ext a b; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj_ab
        have ha : a.1 ∈ complFinset (C.closedNeighborSet v) :=
          mem_complFinset.mpr fun h ↦ mem_complFinset.mp a.2 (Or.inl h)
        have hb : b.1 ∈ complFinset (C.closedNeighborSet v) :=
          mem_complFinset.mpr fun h ↦ mem_complFinset.mp b.2 (Or.inl h)
        have hadj₂ : (deleteVerts C (C.closedNeighborSet v)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := hadj_ab
        rw [hC₂_bot] at hadj₂; exact hadj₂
      obtain ⟨u_card, hu_eq⟩ : ∃ u_card,
          (C.closedNeighborSet v ∪ C.closedNeighborSet x).ncard = u_card := ⟨_, rfl⟩
      have hKx_ms : (deleteVerts C
          (C.closedNeighborSet v ∪ C.closedNeighborSet x)).merrifieldSimmonsIndex =
          2 ^ (Fintype.card W - u_card) := by
        rw [merrifieldSimmonsIndex_eq_two_pow_card_iff.mpr hKx_bot, card_complFinset, hu_eq]
      have hu_le : u_card ≤ 2 * Δ := by
        have hinter_sub : ({v, x} : Set W) ⊆ C.closedNeighborSet v ∩ C.closedNeighborSet x := by
          rintro w (rfl | rfl)
          · exact ⟨Or.inl rfl, Or.inr hadj_vx.symm⟩
          · exact ⟨Or.inr hadj_vx, Or.inl rfl⟩
        have hinter_ge : 2 ≤ (C.closedNeighborSet v ∩ C.closedNeighborSet x).ncard := by
          have hpair : ({v, x} : Set W).ncard = 2 := Set.ncard_pair (C.ne_of_adj hadj_vx)
          exact hpair ▸ Set.ncard_le_ncard hinter_sub (Set.toFinite _)
        have hunion := Set.ncard_union_add_ncard_inter (C.closedNeighborSet v)
          (C.closedNeighborSet x) (Set.toFinite _) (Set.toFinite _)
        have hnv : (C.closedNeighborSet v).ncard = Δ + 1 := by
          rw [ncard_closedNeighborSet_eq_degree_succ, hv_deg]
        have hnx : (C.closedNeighborSet x).ncard ≤ Δ + 1 := by
          rw [ncard_closedNeighborSet_eq_degree_succ, ← hΔ_eq]
          exact Nat.add_le_add_right (C.degree_le_maxDegree x) 1
        omega
      have hexp : Fintype.card W - (Δ + 1) ≤ (Δ - 1) + (Fintype.card W - u_card) := by omega
      have hpow_le : 2 ^ (Fintype.card W - (Δ + 1)) ≤
          2 ^ (Δ - 1) * 2 ^ (Fintype.card W - u_card) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp
      have hpow_lt : 2 ^ (Δ - 1) < 2 ^ Δ + 1 := by
        have hle_pow : 2 ^ (Δ - 1) ≤ 2 ^ Δ := Nat.pow_le_pow_right (by decide) (by omega); omega
      rw [hKx_ms]
      exact lt_of_le_of_lt hpow_le (Nat.mul_lt_mul_of_pos_right hpow_lt (pow_pos (by decide) _))
    have hsum_gt_nat : Δ * 2 ^ (Fintype.card W - (Δ + 1)) < (2 ^ Δ + 1) * S := by
      have h1 : ∑ _x ∈ openNeighborFinset C v, 2 ^ (Fintype.card W - (Δ + 1)) <
          ∑ x ∈ openNeighborFinset C v, (2 ^ Δ + 1) * (deleteVerts C
            (C.closedNeighborSet v ∪ C.closedNeighborSet x)).merrifieldSimmonsIndex :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hN_card ▸ hΔ_pos)) hterm_gt
      rwa [Finset.sum_const, hN_card, smul_eq_mul, ← Finset.mul_sum, hS_eq] at h1
    obtain ⟨m₂, hm₂_eq⟩ : ∃ m₂,
        (deleteVerts C (C.closedNeighborSet v)).merrifieldSimmonsIndex = m₂ := ⟨_, rfl⟩
    have hm₂_val : m₂ = 2 ^ (Fintype.card W - (Δ + 1)) := hm₂_eq.symm.trans hC₂_ms
    have hS_gt_star : nearlyIndepRatio (finStarGraph (Δ + 1)) * (m₂ : ℝ) < (S : ℝ) := by
      rw [nearlyIndepRatio_finStarGraph (by omega), Nat.add_sub_cancel, hm₂_val]
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ Δ + 1 := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      have hcast : ((Δ * 2 ^ (Fintype.card W - (Δ + 1)) : ℕ) : ℝ) <
          (((2 ^ Δ + 1) * S : ℕ) : ℝ) := Nat.cast_lt.mpr hsum_gt_nat
      push_cast at hcast ⊢; linarith
    have hC₂_mul_lt : minStarBound Δ * (m₂ : ℝ) < (S : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) hS_gt_star
    obtain ⟨b, hb⟩ : ∃ b, minStarBound Δ = b := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, C.merrifieldSimmonsIndex = m := ⟨_, rfl⟩
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, (deleteVerts C {v}).merrifieldSimmonsIndex = m₁ := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, nearlyIndepCount C 1 = c := ⟨_, rfl⟩
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, nearlyIndepCount (deleteVerts C {v}) 1 = c₁ := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂,
        nearlyIndepCount (deleteVerts C (C.closedNeighborSet v)) 1 = c₂ := ⟨_, rfl⟩
    rw [hb, hm, hc]; rw [hb, hm₁, hc₁] at hC₁_mul; rw [hb] at hC₂_mul_lt
    rw [hm, hm₁, hm₂_eq] at hrec0; rw [hc, hc₁, hc₂] at hrec1
    have hc₂_nonneg : (0 : ℝ) ≤ (c₂ : ℝ) := Nat.cast_nonneg _
    exact ratio_gt_of_rec_bounds (hm ▸ C.one_le_merrifieldSimmonsIndex) hrec0 hrec1 hC₁_mul
      (by linarith)
  · have hΔ₂_pos : 1 ≤ (deleteVerts C (C.closedNeighborSet v)).maxDegree := by
      have hne0 := mt SimpleGraph.maxDegree_eq_zero_iff.mp hC₂_bot; omega
    have hΔ₂_le : (deleteVerts C (C.closedNeighborSet v)).maxDegree ≤ Δ := by
      rw [← hΔ_eq]
      exact maxDegree_le_of_embedding (SimpleGraph.Embedding.comap
        (Function.Embedding.subtype (· ∈ complFinset (C.closedNeighborSet v))) C)
    have hC₂_bound : minStarBound Δ ≤
        nearlyIndepRatio (deleteVerts C (C.closedNeighborSet v)) :=
      (minStarBound_anti_of_one_le hΔ₂_pos hΔ₂_le).trans
        (ih (deleteVerts C (C.closedNeighborSet v)) hcard₂)
    have hposC₂ : (0 : ℝ) <
        ((deleteVerts C (C.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ) :=
      Nat.cast_pos.mpr (deleteVerts C (C.closedNeighborSet v)).one_le_merrifieldSimmonsIndex
    have hC₂_mul : minStarBound Δ *
        ((deleteVerts C (C.closedNeighborSet v)).merrifieldSimmonsIndex : ℝ) ≤
        (nearlyIndepCount (deleteVerts C (C.closedNeighborSet v)) 1 : ℝ) := by
      rwa [nearlyIndepRatio_def, le_div_iff₀ hposC₂] at hC₂_bound
    have hS_pos_nat : Δ ≤ S := by
      have h1 : ∑ _x ∈ openNeighborFinset C v, 1 ≤ S := by
        rw [← hS_eq]
        exact Finset.sum_le_sum fun x _ ↦ (deleteVerts C _).one_le_merrifieldSimmonsIndex
      rwa [Finset.sum_const, hN_card, smul_eq_mul, mul_one] at h1
    obtain ⟨b, hb⟩ : ∃ b, minStarBound Δ = b := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, C.merrifieldSimmonsIndex = m := ⟨_, rfl⟩
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, (deleteVerts C {v}).merrifieldSimmonsIndex = m₁ := ⟨_, rfl⟩
    obtain ⟨m₂, hm₂⟩ : ∃ m₂,
        (deleteVerts C (C.closedNeighborSet v)).merrifieldSimmonsIndex = m₂ := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, nearlyIndepCount C 1 = c := ⟨_, rfl⟩
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, nearlyIndepCount (deleteVerts C {v}) 1 = c₁ := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂,
        nearlyIndepCount (deleteVerts C (C.closedNeighborSet v)) 1 = c₂ := ⟨_, rfl⟩
    rw [hb, hm, hc]; rw [hb, hm₁, hc₁] at hC₁_mul; rw [hb, hm₂, hc₂] at hC₂_mul
    rw [hm, hm₁, hm₂] at hrec0; rw [hc, hc₁, hc₂] at hrec1
    have hS_pos : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr (le_trans hΔ_pos hS_pos_nat)
    exact ratio_gt_of_rec_bounds (hm ▸ C.one_le_merrifieldSimmonsIndex) hrec0 hrec1 hC₁_mul
      (by linarith)

private theorem minStarBound_le_aux.{u} :
    ∀ (n : ℕ) {W : Type u} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → minStarBound G.maxDegree ≤ nearlyIndepRatio G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G _ hcard
    classical
    by_cases hbot : G = ⊥
    · have h0 : G.maxDegree = 0 := SimpleGraph.maxDegree_eq_zero_iff.mpr hbot
      rw [h0, minStarBound_eq_of_ne_two (by decide), nearlyIndepRatio_finStarGraph_one]
      exact nearlyIndepRatio_nonneg G
    · have : Nonempty W := by
        by_contra hempty; rw [not_nonempty_iff] at hempty
        exact hbot (Subsingleton.elim G ⊥)
      have hΔ_pos : 1 ≤ G.maxDegree := by
        have hne0 := mt SimpleGraph.maxDegree_eq_zero_iff.mp hbot; omega
      obtain ⟨C, hC_mem, hC_deg⟩ := exists_compGraph_maxDegree_eq G
      have hsum_ge : nearlyIndepRatio (compGraph C) ≤ nearlyIndepRatio G := by
        rw [nearlyIndepRatio_eq_sum_connectedComponentsFinset G]
        exact Finset.single_le_sum (fun D _ ↦ nearlyIndepRatio_nonneg (compGraph D)) hC_mem
      have hconn := connected_compGraph C
      have : Nonempty (compFinset C) := hconn.nonempty
      have hlt_card : (compGraph C).maxDegree < Fintype.card (compFinset C) :=
        (compGraph C).maxDegree_lt_card_verts
      have hC_le_W : Fintype.card (compFinset C) ≤ Fintype.card W := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ (compFinset C)
      rw [← hC_deg]
      by_cases heq_card : Fintype.card (compFinset C) = (compGraph C).maxDegree + 1
      · have hbase : minStarBound (compGraph C).maxDegree ≤
            nearlyIndepRatio (finStarGraph (Fintype.card (compFinset C))) := by
          rw [heq_card]; exact min_le_right _ _
        exact hbase.trans ((nearlyIndepRatio_finStarGraph_le_of_connected hconn).trans hsum_ge)
      · have hgt : (compGraph C).maxDegree + 1 < Fintype.card (compFinset C) := by omega
        have hstrict := connected_strict_step_minStarBound hconn (hC_deg ▸ hΔ_pos) hgt
          fun {U} _ H _ hU ↦ ih (Fintype.card U) (by omega) H rfl
        exact hstrict.le.trans hsum_ge

/-- Every finite graph `G` with maximum degree $\Delta = G.\mathrm{maxDegree}$ satisfies
$\min\{1/3, Q(S_{\Delta + 1})\} \le Q(G)$. -/
theorem min_one_third_nearlyIndepRatio_finStarGraph_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    min ((1 : ℝ) / 3) (nearlyIndepRatio (finStarGraph (G.maxDegree + 1))) ≤
      nearlyIndepRatio G :=
  minStarBound_le_aux (Fintype.card V) G rfl

private def sumBotFinZeroIso {W : Type*} (H : SimpleGraph W) :
    H ≃g (H ⊕g (⊥ : SimpleGraph (Fin 0))) where
  toEquiv :=
    { toFun := Sum.inl
      invFun := fun p ↦ match p with | Sum.inl w => w | Sum.inr k => Fin.elim0 k
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by cases p with | inl _ => rfl | inr k => exact Fin.elim0 k }
  map_rel_iff' := Iff.rfl

/-- Explicit counterexample at $\Delta = 2$ showing that $G = S_3$ satisfies
$G \cong S_{\Delta + 1} \cup \overline{K_{|V| - (\Delta + 1)}}$ with $\Delta(G) = 2$, yet
$Q(G) = 2 / 5 \ne 1 / 3 = \min\{1/3, Q(S_{\Delta + 1})\}$. -/
theorem counterexample_maxDegree_two_equality :
    let G := finStarGraph 3
    G.Connected ∧ G.maxDegree = 2 ∧
      Nonempty (G ≃g finStarGraph (G.maxDegree + 1) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card (Fin 3) - (G.maxDegree + 1))))) ∧
      nearlyIndepRatio G = 2 / 5 ∧
      min ((1 : ℝ) / 3) (nearlyIndepRatio (finStarGraph (G.maxDegree + 1))) = 1 / 3 ∧
      nearlyIndepRatio G ≠
        min ((1 : ℝ) / 3) (nearlyIndepRatio (finStarGraph (G.maxDegree + 1))) := by
  dsimp only
  have hdeg : (finStarGraph 3).maxDegree = 2 := maxDegree_finStarGraph_three
  have hmin : min ((1 : ℝ) / 3)
      (nearlyIndepRatio (finStarGraph ((finStarGraph 3).maxDegree + 1))) = 1 / 3 := by
    rw [hdeg]; exact minStarBound_two
  refine ⟨connected_finStarGraph (by decide), hdeg, ?_, nearlyIndepRatio_finStarGraph_three,
    hmin, ?_⟩
  · rw [hdeg, Fintype.card_fin]; exact ⟨sumBotFinZeroIso (finStarGraph 3)⟩
  · rw [nearlyIndepRatio_finStarGraph_three, hmin]; norm_num

private theorem merrifieldSimmonsIndex_le_two_mul_deleteVerts_singleton {α : Type*} [Fintype α]
    (K : SimpleGraph α) (z : α) :
    K.merrifieldSimmonsIndex ≤ 2 * (deleteVerts K {z}).merrifieldSimmonsIndex := by
  have hrec := merrifieldSimmonsIndex_eq_deleteVerts_add K z
  have hsub : ({z} : Set α) ⊆ K.closedNeighborSet z := fun _ hw ↦
    (K.mem_closedNeighborSet z _).mpr (Or.inl (Set.mem_singleton_iff.mp hw))
  have hanti := merrifieldSimmonsIndex_deleteVerts_anti K hsub
  omega

private theorem merrifieldSimmonsIndex_deleteVerts_le_two_mul_union_singleton {α : Type*}
    [Fintype α] (K : SimpleGraph α) (s : Set α) (z : α) :
    (deleteVerts K s).merrifieldSimmonsIndex ≤
      2 * (deleteVerts K (s ∪ {z})).merrifieldSimmonsIndex := by
  by_cases hz : z ∈ s
  · have hunion : s ∪ {z} = s := Set.union_eq_self_of_subset_right
      (Set.singleton_subset_iff.mpr hz)
    rw [(deleteVertsCongr K hunion).merrifieldSimmonsIndex_eq]; omega
  · let z' : complFinset s := ⟨z, mem_complFinset.mpr hz⟩
    have hstep := merrifieldSimmonsIndex_le_two_mul_deleteVerts_singleton (deleteVerts K s) z'
    have hset : ({z'} : Set (complFinset s)) = {x : complFinset s | x.1 ∈ ({z} : Set α)} := by
      ext x; simp [z', Subtype.ext_iff]
    have hiso : deleteVerts (deleteVerts K s) {z'} ≃g deleteVerts K (s ∪ {z}) :=
      (deleteVertsCongr (deleteVerts K s) hset).trans (deleteVertsIterIso K s {z})
    rwa [hiso.merrifieldSimmonsIndex_eq] at hstep

private theorem connected_strict_step_maxDegree_two {W : Type*} [Fintype W]
    {C : SimpleGraph W} [DecidableRel C.Adj] (hC : C.Connected) (hΔ : C.maxDegree = 2)
    (hcard : 4 ≤ Fintype.card W) :
    (2 : ℝ) / 5 < nearlyIndepRatio C := by
  classical
  have : Nonempty W := hC.nonempty
  obtain ⟨v, hv_symm⟩ := C.exists_maximal_degree_vertex
  have hv_deg : C.degree v = 2 := hv_symm.symm.trans hΔ
  have hC₁_ne_bot : deleteVerts C {v} ≠ ⊥ :=
    deleteVerts_singleton_ne_bot_of_connected hC v (by omega)
  have hΔ₁_pos : 1 ≤ (deleteVerts C {v}).maxDegree := by
    have hne0 := mt SimpleGraph.maxDegree_eq_zero_iff.mp hC₁_ne_bot; omega
  have hΔ₁_le : (deleteVerts C {v}).maxDegree ≤ 2 :=
    (maxDegree_le_of_embedding
      (SimpleGraph.Embedding.comap (Function.Embedding.subtype (· ∈ complFinset {v})) C)).trans
      hΔ.le
  have hmin₁ : min ((1 : ℝ) / 3)
      (nearlyIndepRatio (finStarGraph ((deleteVerts C {v}).maxDegree + 1))) = 1 / 3 := by
    have h12 : (deleteVerts C {v}).maxDegree = 1 ∨ (deleteVerts C {v}).maxDegree = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1, nearlyIndepRatio_finStarGraph_two, min_self]
    · rw [h2]; exact minStarBound_two
  have hQ₁_ge : (1 : ℝ) / 3 ≤ nearlyIndepRatio (deleteVerts C {v}) := by
    have h := min_one_third_nearlyIndepRatio_finStarGraph_le (deleteVerts C {v})
    rwa [hmin₁] at h
  obtain ⟨A, hA_eq⟩ : ∃ A, (deleteVerts C {v}).merrifieldSimmonsIndex = A := ⟨_, rfl⟩
  obtain ⟨B, hB_eq⟩ : ∃ B,
      (deleteVerts C (C.closedNeighborSet v)).merrifieldSimmonsIndex = B := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁_eq⟩ : ∃ c₁, nearlyIndepCount (deleteVerts C {v}) 1 = c₁ := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂_eq⟩ : ∃ c₂,
      nearlyIndepCount (deleteVerts C (C.closedNeighborSet v)) 1 = c₂ := ⟨_, rfl⟩
  obtain ⟨S, hS_eq⟩ : ∃ S,
      (∑ u ∈ openNeighborFinset C v,
        (deleteVerts C
          (C.closedNeighborSet v ∪ C.closedNeighborSet u)).merrifieldSimmonsIndex) = S := ⟨_, rfl⟩
  have hA_pos : 1 ≤ A := hA_eq ▸ (deleteVerts C {v}).one_le_merrifieldSimmonsIndex
  have hB_pos : 1 ≤ B := hB_eq ▸
    (deleteVerts C (C.closedNeighborSet v)).one_le_merrifieldSimmonsIndex
  have hA_le_3c₁ : A ≤ 3 * c₁ := by
    rw [nearlyIndepRatio_def, hA_eq, hc₁_eq] at hQ₁_ge
    have hAp : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
    rw [le_div_iff₀ hAp] at hQ₁_ge
    have hreal : (A : ℝ) ≤ (3 * c₁ : ℕ) := by push_cast; linarith
    exact Nat.cast_le.mp hreal
  have hN_card : (openNeighborFinset C v).card = 2 := by
    rw [card_openNeighborFinset_eq_degree, hv_deg]
  obtain ⟨u₁, u₂, _, hN_pair⟩ := Finset.card_eq_two.mp hN_card
  have hclosed_eq : C.closedNeighborSet v = (({v} : Set W) ∪ {u₁}) ∪ {u₂} := by
    ext w; rw [SimpleGraph.mem_closedNeighborSet, ← mem_openNeighborFinset, hN_pair]
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hA_le_4B : A ≤ 4 * B := by
    have hstep1 := merrifieldSimmonsIndex_deleteVerts_le_two_mul_union_singleton C {v} u₁
    have hstep2 := merrifieldSimmonsIndex_deleteVerts_le_two_mul_union_singleton C
      (({v} : Set W) ∪ {u₁}) u₂
    rw [hA_eq] at hstep1; rw [← hclosed_eq, hB_eq] at hstep2; omega
  have hterm_ge : ∀ u ∈ openNeighborFinset C v,
      B ≤ 2 * (deleteVerts C
        (C.closedNeighborSet v ∪ C.closedNeighborSet u)).merrifieldSimmonsIndex := by
    intro u hu
    have hadj_vu : C.Adj v u := mem_openNeighborFinset.mp hu
    have hv_in_Nu : v ∈ openNeighborFinset C u := mem_openNeighborFinset.mpr hadj_vu.symm
    have hcard_erase : ((openNeighborFinset C u).erase v).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hv_in_Nu, card_openNeighborFinset_eq_degree]
      have hdu : C.degree u ≤ 2 := hΔ ▸ C.degree_le_maxDegree u; omega
    have hex_w : ∃ w : W,
        C.closedNeighborSet v ∪ C.closedNeighborSet u ⊆ C.closedNeighborSet v ∪ {w} := by
      rcases Finset.eq_empty_or_nonempty ((openNeighborFinset C u).erase v) with hemp | ⟨w, hw⟩
      · refine ⟨v, ?_⟩; rintro z (hzv | hzu)
        · exact Or.inl hzv
        · rw [SimpleGraph.mem_closedNeighborSet] at hzu
          rcases hzu with rfl | hadj_uz
          · exact Or.inl (Or.inr hadj_vu)
          · by_cases hzv : z = v
            · exact Or.inr (Set.mem_singleton_iff.mpr hzv)
            · have hz_er : z ∈ (openNeighborFinset C u).erase v :=
                Finset.mem_erase.mpr ⟨hzv, mem_openNeighborFinset.mpr hadj_uz⟩
              rw [hemp] at hz_er; exact False.elim (Finset.notMem_empty z hz_er)
      · refine ⟨w, ?_⟩; rintro z (hzv | hzu)
        · exact Or.inl hzv
        · rw [SimpleGraph.mem_closedNeighborSet] at hzu
          rcases hzu with rfl | hadj_uz
          · exact Or.inl (Or.inr hadj_vu)
          · by_cases hzv : z = v
            · exact Or.inl (Or.inl hzv)
            · have hz_er : z ∈ (openNeighborFinset C u).erase v :=
                Finset.mem_erase.mpr ⟨hzv, mem_openNeighborFinset.mpr hadj_uz⟩
              exact Or.inr (Set.mem_singleton_iff.mpr
                (Finset.card_le_one.mp hcard_erase z hz_er w hw))
    obtain ⟨w, hw_sub⟩ := hex_w
    have h1 := merrifieldSimmonsIndex_deleteVerts_le_two_mul_union_singleton C
      (C.closedNeighborSet v) w
    have h2 := merrifieldSimmonsIndex_deleteVerts_anti C hw_sub
    rw [hB_eq] at h1; omega
  have hB_le_S : B ≤ S := by
    have hsum_le := Finset.sum_le_sum hterm_ge
    rw [Finset.sum_const, hN_card, smul_eq_mul, ← Finset.mul_sum, hS_eq] at hsum_le; omega
  have hrec0 := merrifieldSimmonsIndex_eq_deleteVerts_add C v
  have hrec1 := nearlyIndepCount_one_eq_deleteVerts_add C v
  obtain ⟨m, hm_eq⟩ : ∃ m, C.merrifieldSimmonsIndex = m := ⟨_, rfl⟩
  obtain ⟨c, hc_eq⟩ : ∃ c, nearlyIndepCount C 1 = c := ⟨_, rfl⟩
  rw [hm_eq, hA_eq, hB_eq] at hrec0; rw [hc_eq, hc₁_eq, hc₂_eq, hS_eq] at hrec1
  have hnat_strict : 2 * m < 5 * c := by omega
  rw [nearlyIndepRatio_def, hm_eq, hc_eq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_div_iff₀ (by norm_num) hm_pos]
  have hcast : ((2 * m : ℕ) : ℝ) < ((5 * c : ℕ) : ℝ) := Nat.cast_lt.mpr hnat_strict
  push_cast at hcast; linarith

/-- Every finite graph `G` with maximum degree $\Delta(G) = 2$ satisfies $2 / 5 \le Q(G)$. -/
theorem two_fifths_le_nearlyIndepRatio_of_maxDegree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree = 2) :
    (2 : ℝ) / 5 ≤ nearlyIndepRatio G := by
  have : Nonempty V := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton; omega
  obtain ⟨C, hC_mem, hC_deg⟩ := exists_compGraph_maxDegree_eq G
  rw [hΔ] at hC_deg
  have hsum_ge : nearlyIndepRatio (compGraph C) ≤ nearlyIndepRatio G := by
    rw [nearlyIndepRatio_eq_sum_connectedComponentsFinset G]
    exact Finset.single_le_sum (fun D _ ↦ nearlyIndepRatio_nonneg (compGraph D)) hC_mem
  have hconn := connected_compGraph C
  have : Nonempty (compFinset C) := hconn.nonempty
  have hlt : 2 < Fintype.card (compFinset C) := hC_deg ▸ (compGraph C).maxDegree_lt_card_verts
  by_cases h3 : Fintype.card (compFinset C) = 3
  · have hstar := nearlyIndepRatio_finStarGraph_le_of_connected hconn
    rw [h3, nearlyIndepRatio_finStarGraph_three] at hstar; exact hstar.trans hsum_ge
  · exact (connected_strict_step_maxDegree_two hconn hC_deg (by omega)).le.trans hsum_ge

/-- Every finite graph `G` with maximum degree $\Delta(G) = 2$ strictly exceeds
$\min\{1/3, Q(S_3)\} = 1/3$. -/
theorem one_third_lt_nearlyIndepRatio_of_maxDegree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree = 2) :
    (1 : ℝ) / 3 < nearlyIndepRatio G := by
  linarith [two_fifths_le_nearlyIndepRatio_of_maxDegree_eq_two hΔ]

/-- Universal sharp maximum-degree lower bound: every finite graph `G` with maximum degree
$\Delta = G.\mathrm{maxDegree}$ satisfies $Q(S_{\Delta + 1}) \le Q(G)$ across all $\Delta \ge 0$
(including $\Delta = 2$). -/
theorem nearlyIndepRatio_finStarGraph_maxDegree_succ_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    nearlyIndepRatio (finStarGraph (G.maxDegree + 1)) ≤ nearlyIndepRatio G := by
  by_cases hΔ2 : G.maxDegree = 2
  · rw [hΔ2, nearlyIndepRatio_finStarGraph_three]
    exact two_fifths_le_nearlyIndepRatio_of_maxDegree_eq_two hΔ2
  · have hmin := min_one_third_nearlyIndepRatio_finStarGraph_le G
    change minStarBound G.maxDegree ≤ nearlyIndepRatio G at hmin
    rwa [minStarBound_eq_of_ne_two hΔ2] at hmin

private noncomputable def compIsoSumDeleteVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C₀ : G.ConnectedComponent) :
    G ≃g compGraph C₀ ⊕g deleteVerts G (compFinset C₀ : Set V) := by
  classical
  exact
    ({ toEquiv :=
         { toFun := fun p : compFinset C₀ ⊕ complFinset (compFinset C₀ : Set V) ↦
             match p with | Sum.inl x => x.1 | Sum.inr y => y.1
           invFun := fun v ↦
             if hv : v ∈ compFinset C₀ then Sum.inl ⟨v, hv⟩
             else Sum.inr ⟨v, mem_complFinset.mpr hv⟩
           left_inv := fun p ↦ by
             rcases p with ⟨x, hx⟩ | ⟨y, hy⟩
             · simp [hx]
             · have hy' : y ∉ compFinset C₀ := by simpa [mem_complFinset] using hy
               simp [hy']
           right_inv := fun v ↦ by by_cases hv : v ∈ compFinset C₀ <;> simp [hv] }
       map_rel_iff' := fun {p q} ↦ by
         rcases p with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rcases q with ⟨x', hx'⟩ | ⟨y', hy'⟩
         · simp
         · simp only [Equiv.coe_fn_mk, SimpleGraph.not_adj_sum_inl_inr, iff_false]; intro hadj
           have hxC : G.connectedComponentMk x = C₀ := mem_compFinset.mp hx
           have hyC : y' ∈ compFinset C₀ := mem_compFinset.mpr
             ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm).trans hxC)
           exact (mem_complFinset.mp hy') hyC
         · simp only [Equiv.coe_fn_mk, SimpleGraph.sum_adj, iff_false]; intro hadj
           have hxC : G.connectedComponentMk x' = C₀ := mem_compFinset.mp hx'
           have hyC : y ∈ compFinset C₀ := mem_compFinset.mpr
             ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hxC)
           exact (mem_complFinset.mp hy) hyC
         · simp } :
      (compGraph C₀ ⊕g deleteVerts G (compFinset C₀ : Set V)) ≃g G).symm

/-- Universal equality characterization: for a nonempty finite graph `G` with maximum degree
$\Delta = G.\mathrm{maxDegree}$, $Q(G) = Q(S_{\Delta + 1})$ holds if and only if
$G \cong S_{\Delta + 1} \cup \overline{K_{|V| - (\Delta + 1)}}$. -/
theorem nearlyIndepRatio_eq_finStarGraph_maxDegree_succ_iff {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    nearlyIndepRatio G = nearlyIndepRatio (finStarGraph (G.maxDegree + 1)) ↔
      Nonempty (G ≃g finStarGraph (G.maxDegree + 1) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - (G.maxDegree + 1))))) := by
  refine ⟨fun heq ↦ ?_, fun ⟨iso⟩ ↦ ?_⟩
  · by_cases hΔ0 : G.maxDegree = 0
    · have hbot : G = ⊥ := SimpleGraph.maxDegree_eq_zero_iff.mp hΔ0
      rw [hΔ0]
      have hcard_sum : Fintype.card (Fin 1 ⊕ Fin (Fintype.card V - 1)) = Fintype.card V := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        have : 1 ≤ Fintype.card V := Fintype.card_pos; omega
      let eqV : V ≃ Fin 1 ⊕ Fin (Fintype.card V - 1) :=
        (Fintype.equivFin V).trans (Fintype.equivFinOfCardEq hcard_sum).symm
      refine ⟨{ toEquiv := eqV, map_rel_iff' := fun {x y} ↦ ?_ }⟩
      rw [hbot]
      rcases eqV x with i | _ <;> rcases eqV y with j | _
      · fin_cases i; fin_cases j; simp
      · simp
      · simp
      · simp
    · have hΔ_pos : 1 ≤ G.maxDegree := by omega
      obtain ⟨C₀, hC₀_mem, hC₀_deg⟩ := exists_compGraph_maxDegree_eq G
      have hconn₀ := connected_compGraph C₀
      have : Nonempty (compFinset C₀) := hconn₀.nonempty
      have hsum_eq := nearlyIndepRatio_eq_sum_connectedComponentsFinset G
      have hsum_ge : nearlyIndepRatio (compGraph C₀) ≤ nearlyIndepRatio G := by
        rw [hsum_eq]
        exact Finset.single_le_sum (fun D _ ↦ nearlyIndepRatio_nonneg (compGraph D)) hC₀_mem
      have hlt_card : G.maxDegree < Fintype.card (compFinset C₀) :=
        hC₀_deg ▸ (compGraph C₀).maxDegree_lt_card_verts
      have hcard_eq : Fintype.card (compFinset C₀) = G.maxDegree + 1 := by
        by_contra hne_card
        have hgt : (compGraph C₀).maxDegree + 1 < Fintype.card (compFinset C₀) := by omega
        by_cases hΔ2 : G.maxDegree = 2
        · have hstrict := connected_strict_step_maxDegree_two hconn₀ (hC₀_deg.trans hΔ2) (by omega)
          rw [hΔ2, nearlyIndepRatio_finStarGraph_three] at heq; linarith
        · have hstrict := connected_strict_step_minStarBound hconn₀ (hC₀_deg ▸ hΔ_pos) hgt
            fun {U} _ H _ _ ↦ min_one_third_nearlyIndepRatio_finStarGraph_le H
          rw [hC₀_deg, minStarBound_eq_of_ne_two hΔ2] at hstrict; linarith
      have hC₀_ge : nearlyIndepRatio (finStarGraph (G.maxDegree + 1)) ≤
          nearlyIndepRatio (compGraph C₀) := by
        rw [← hcard_eq]; exact nearlyIndepRatio_finStarGraph_le_of_connected hconn₀
      have hC₀_ratio : nearlyIndepRatio (compGraph C₀) =
          nearlyIndepRatio (finStarGraph (Fintype.card (compFinset C₀))) := by
        rw [hcard_eq]; linarith
      obtain ⟨isoStar⟩ :=
        (nearlyIndepRatio_eq_finStarGraph_iff_of_connected hconn₀).mp hC₀_ratio
      rw [hcard_eq] at isoStar
      have hother_zero : ∀ D ∈ connectedComponentsFinset G, D ≠ C₀ →
          nearlyIndepRatio (compGraph D) = 0 := by
        classical
        intro D hD_mem hD_ne
        have herase_mem : D ∈ (connectedComponentsFinset G).erase C₀ :=
          Finset.mem_erase.mpr ⟨hD_ne, hD_mem⟩
        have hsplit := (Finset.add_sum_erase (connectedComponentsFinset G)
          (fun E ↦ nearlyIndepRatio (compGraph E)) hC₀_mem).symm
        rw [← hsum_eq, heq, hC₀_ratio, hcard_eq] at hsplit
        have herase_sum : ∑ E ∈ (connectedComponentsFinset G).erase C₀,
            nearlyIndepRatio (compGraph E) = 0 := by linarith
        have hle0 : nearlyIndepRatio (compGraph D) ≤ 0 :=
          herase_sum ▸ Finset.single_le_sum
            (fun E _ ↦ nearlyIndepRatio_nonneg (compGraph E)) herase_mem
        exact le_antisymm hle0 (nearlyIndepRatio_nonneg _)
      let Rest := deleteVerts G (compFinset C₀ : Set V)
      have hRest_bot : Rest = ⊥ := by
        ext a b; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
        let D := G.connectedComponentMk a.1
        have hD_ne : D ≠ C₀ := fun hDC ↦
          (mem_complFinset.mp a.2) (Finset.mem_coe.mpr (mem_compFinset.mpr hDC))
        have hD_bot : compGraph D = ⊥ := nearlyIndepRatio_eq_zero_iff.mp
          (hother_zero D (mem_connectedComponentsFinset G D) hD_ne)
        have haD : a.1 ∈ compFinset D := mem_compFinset.mpr rfl
        have hbD : b.1 ∈ compFinset D := mem_compFinset.mpr
          (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm)
        have hadjD : (compGraph D).Adj ⟨a.1, haD⟩ ⟨b.1, hbD⟩ := hadj
        rw [hD_bot] at hadjD; exact hadjD
      have hRest_card : Fintype.card (complFinset (compFinset C₀ : Set V)) =
          Fintype.card V - (G.maxDegree + 1) := by
        rw [card_complFinset, Set.ncard_coe_finset, ← Fintype.card_coe, hcard_eq]
      let isoRest : Rest ≃g (⊥ : SimpleGraph (Fin (Fintype.card V - (G.maxDegree + 1)))) :=
        { toEquiv := Fintype.equivFinOfCardEq hRest_card
          map_rel_iff' := fun {x y} ↦ by simp [hRest_bot] }
      exact ⟨(compIsoSumDeleteVerts C₀).trans (SimpleGraph.Iso.sumCongr isoStar isoRest)⟩
  · rw [nearlyIndepRatio_congr iso, nearlyIndepRatio_sum_bot]

/-- For a finite graph `G` with maximum degree $\Delta(G) = 2$, $Q(G) = 2 / 5$ holds if and only if
$G \cong S_3 \cup \overline{K_{|V| - 3}}$. -/
theorem nearlyIndepRatio_eq_two_fifths_iff_of_maxDegree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree = 2) :
    nearlyIndepRatio G = (2 : ℝ) / 5 ↔
      Nonempty (G ≃g finStarGraph 3 ⊕g (⊥ : SimpleGraph (Fin (Fintype.card V - 3)))) := by
  have : Nonempty V := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton; omega
  have hiff := nearlyIndepRatio_eq_finStarGraph_maxDegree_succ_iff (G := G)
  rwa [hΔ, nearlyIndepRatio_finStarGraph_three] at hiff

/-- Exact characterization of equality in $\min\{1/3, Q(S_{\Delta + 1})\} \le Q(G)$ on nonempty
finite graphs: equality holds if and only if $\Delta(G) \ne 2$ and
$G \cong S_{\Delta + 1} \cup \overline{K_{|V| - (\Delta + 1)}}$. -/
theorem nearlyIndepRatio_eq_min_iff {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    nearlyIndepRatio G =
      min ((1 : ℝ) / 3) (nearlyIndepRatio (finStarGraph (G.maxDegree + 1))) ↔
      G.maxDegree ≠ 2 ∧
        Nonempty (G ≃g finStarGraph (G.maxDegree + 1) ⊕g
          (⊥ : SimpleGraph (Fin (Fintype.card V - (G.maxDegree + 1))))) := by
  by_cases hΔ2 : G.maxDegree = 2
  · refine iff_of_false ?_ (fun ⟨hne, _⟩ ↦ hne hΔ2)
    have hgt := one_third_lt_nearlyIndepRatio_of_maxDegree_eq_two hΔ2
    have hmin : min ((1 : ℝ) / 3) (nearlyIndepRatio (finStarGraph (G.maxDegree + 1))) = 1 / 3 := by
      rw [hΔ2]; exact minStarBound_two
    rw [hmin]; exact hgt.ne'
  · change nearlyIndepRatio G = minStarBound G.maxDegree ↔ _
    rw [minStarBound_eq_of_ne_two hΔ2, nearlyIndepRatio_eq_finStarGraph_maxDegree_succ_iff]
    exact ⟨fun h ↦ ⟨hΔ2, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Specialization of `nearlyIndepRatio_eq_min_iff` when $\Delta(G) \ne 2$. -/
theorem nearlyIndepRatio_eq_min_iff_of_maxDegree_ne_two {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≠ 2) :
    nearlyIndepRatio G =
      min ((1 : ℝ) / 3) (nearlyIndepRatio (finStarGraph (G.maxDegree + 1))) ↔
      Nonempty (G ≃g finStarGraph (G.maxDegree + 1) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - (G.maxDegree + 1))))) := by
  rw [nearlyIndepRatio_eq_min_iff]
  exact ⟨And.right, fun h ↦ ⟨hΔ, h⟩⟩

/-- Concrete non-degenerate benchmark on $G = S_5 \cup \overline{K_2}$ (order $7$, maximum degree
$\Delta = 4$): verifies joint satisfiability and exact attainment of the extremal bound
$Q(G) = \min\{1/3, Q(S_5)\} = 4 / 17$. -/
theorem benchmark_finStarGraph_five_sum_bot_two :
    Fintype.card (Fin 5 ⊕ Fin 2) = 7 ∧
      (finStarGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2))).maxDegree = 4 ∧
      nearlyIndepRatio (finStarGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2))) = 4 / 17 ∧
      nearlyIndepRatio (finStarGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2))) =
        min ((1 : ℝ) / 3) (nearlyIndepRatio (finStarGraph
          ((finStarGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2))).maxDegree + 1))) := by
  have hcard : Fintype.card (Fin 5 ⊕ Fin 2) = 7 := by decide
  have hdeg : (finStarGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2))).maxDegree = 4 := by
    rw [maxDegree_sum_bot, maxDegree_finStarGraph]
  have hQ : nearlyIndepRatio (finStarGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2))) = 4 / 17 := by
    rw [nearlyIndepRatio_sum_bot, nearlyIndepRatio_finStarGraph (by decide)]; norm_num
  refine ⟨hcard, hdeg, hQ, ?_⟩
  rw [hQ, hdeg, nearlyIndepRatio_finStarGraph (by decide)]; norm_num

end MaxDegreeGeneral

end Papers.arxiv_2604_11813
