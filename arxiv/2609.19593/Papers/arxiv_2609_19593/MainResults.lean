module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daichi Kawashima, Noriyoshi Sukegawa,
   "Condorcet-type properties of the linear ordering problem with ties", arXiv:2609.19593 (v1),
   https://arxiv.org/abs/2609.19593. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19593.CondorcetLOP
public import Papers.arxiv_2609_19593.GraphFormulation

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Results and Proofs for the Linear Ordering Problem with Ties

This module formalizes Section 3 (*"Main results"*, ) and Section 5 (*"Proofs
of the main results"*, ) of Daichi Kawashima and Noriyoshi Sukegawa,
*"Condorcet-type properties of the linear ordering problem with ties"* (`arXiv:2609.19593v1`), in
standard Lean axioms:

1. **Inter-component arc replacement, Claim 1, and Theorem 1 (Non-strict Strong Condorcet Criterion,
   Section 3 & Section 5.1)**:
   - `replaceIntercomponentArcs W F` ($F' = (F \setminus \mathcal{D}) \cup \mathcal{C}$), preserving
     intra-component arcs of $F$ and replacing inter-component arcs by those of $B_W$.
   - Feasibility `isFeasibleArcSet_replaceIntercomponentArcs` and pairwise / global objective
     monotonicity `wucfPairContrib_le_replaceIntercomponentArcs`,
     `wucfPairContrib_lt_replaceIntercomponentArcs_of_not_arcPrefers`, and
     `wucfObjective_le_replaceIntercomponentArcs`.
   - Claim 1 (`intercomponent_arcs_of_isOptimalWUCF`, ) and the
     exact inter-component arc equivalence `intercomponent_adj_iff_of_isOptimalWUCF`.
   - Theorem 1 (`nscc_strict_of_isOptimalLOPT`, ): the Non-strict Strong
     Condorcet Criterion (`NSCC`) for $\texttt{LOPT}(W)$.
2. **Tie-dominant component augmentation, Claim 2, and Theorem 2 (Tie Property, Section 3 &
   Section 5.2)**:
   - Single-component augmentation `addTieDominantArcs W Y F` ($F' = F \cup \mathcal{T}$) and
     simultaneous all-tie-dominant augmentation `addAllTieDominantArcs W F`.
   - Feasibility and optimality preservation (`isFeasibleArcSet_addTieDominantArcs`,
     `isOptimalWUCF_addTieDominantArcs`, `isFeasibleArcSet_addAllTieDominantArcs`,
     `isOptimalWUCF_addAllTieDominantArcs`) and tie-forcing on linear / parsimonious extensions
     (`eq_of_isLinearExtension_addTieDominantArcs`,
     `eq_of_isParsimoniousExtension_addAllTieDominantArcs`).
   - Claim 2 (`exists_isOptimalWUCF_ties_tieDominant`,
     `adj_and_adj_of_isOptimalWUCF_of_tie_strict`, ).
   - Theorem 2 (`exists_isOptimalLOPT_ties_tieDominant`,
     `tied_of_isOptimalLOPT_of_tie_strict`, ).
3. **Corollary 1 (Simultaneous intra-component ties and inter-component path ordering,
   Section 3)**:
   - `exists_isOptimalLOPT_component_structure` and
     `exists_isOptimalLOPT_component_structure_directedPath`.
4. **Example 1, Table 1, and Figure 3 (Four-candidate two-component benchmark, Section 3)**:
   - `ex1Weights` on `Fin 4` ($a = 0, b = 1, c = 2, d = 3$) with the weights of Table 1.
   - Exact arc characterization `ex1Weights_extendedMajorityGraph_adj` matching Figure 3,
     component decomposition
     $\mathcal{Q}_W = \{\{a, b\}, \{c, d\}\}$, and tie-dominance of both components
     (`isTieDominant_ex1Weights_zero`, `isTieDominant_ex1Weights_two`).
   - Application of Theorem 1 (`ex1Weights_optimal_ab_lt_cd`), application of Theorem 2
     (`ex1Weights_optimal_a_eq_b`), and verification that both $a \sim b \succ c \sim d$
     (`ex1RankingTied`) and $a \sim b \succ c \succ d$ (`ex1RankingStrictCD`) are optimal for
     $\texttt{LOPT}(W)$ with objective value $17$.

## Main declarations

- `Papers.arxiv_2609_19593.replaceIntercomponentArcs`,
  `isFeasibleArcSet_replaceIntercomponentArcs`,
  `wucfPairContrib_le_replaceIntercomponentArcs`,
  `wucfPairContrib_lt_replaceIntercomponentArcs_of_not_arcPrefers`,
  `wucfObjective_le_replaceIntercomponentArcs`,
  `intercomponent_arcs_of_isOptimalWUCF`,
  `intercomponent_adj_iff_of_isOptimalWUCF`,
  `nscc_strict_of_isOptimalLOPT`
- `Papers.arxiv_2609_19593.addTieDominantArcs`, `addAllTieDominantArcs`,
  `isFeasibleArcSet_addTieDominantArcs`, `isOptimalWUCF_addTieDominantArcs`,
  `isFeasibleArcSet_addAllTieDominantArcs`, `isOptimalWUCF_addAllTieDominantArcs`,
  `exists_isOptimalWUCF_ties_tieDominant`,
  `adj_and_adj_of_isOptimalWUCF_of_tie_strict`,
  `exists_isOptimalLOPT_ties_tieDominant`,
  `tied_of_isOptimalLOPT_of_tie_strict`
- `Papers.arxiv_2609_19593.exists_isOptimalLOPT_component_structure`,
  `exists_isOptimalLOPT_component_structure_directedPath`
- `Papers.arxiv_2609_19593.ex1Weights`, `ex1Weights_extendedMajorityGraph_adj`,
  `ex1Weights_toSCC_zero_eq_one`, `ex1Weights_toSCC_two_eq_three`,
  `ex1Weights_toSCC_zero_ne_two`, `ex1Weights_finset_toSCC_zero`,
  `ex1Weights_finset_toSCC_two`, `isTieDominant_ex1Weights_zero`,
  `isTieDominant_ex1Weights_two`, `ex1Weights_optimal_ab_lt_cd`,
  `ex1Weights_optimal_a_eq_b`, `ex1RankingTied`, `ex1RankingStrictCD`,
  `loptObjective_ex1Weights_ex1RankingTied`, `loptObjective_ex1Weights_ex1RankingStrictCD`,
  `isOptimalLOPT_ex1Weights_ex1RankingTied`, `isOptimalLOPT_ex1Weights_ex1RankingStrictCD`

## Source correspondence

- `final_KS_v2.tex`, Section 3 & Section 5:
  - Theorem 1 (`NSCC`, , lines 519–522, 976–982):
    `nscc_strict_of_isOptimalLOPT`.
  - Section 5.1, Claim 1 (, lines 960–1062):
    `replaceIntercomponentArcs`, `isFeasibleArcSet_replaceIntercomponentArcs`,
    `wucfPairContrib_le_replaceIntercomponentArcs`,
    `wucfPairContrib_lt_replaceIntercomponentArcs_of_not_arcPrefers`,
    `intercomponent_arcs_of_isOptimalWUCF`, `intercomponent_adj_iff_of_isOptimalWUCF`.
  - Theorem 2 (Tie property, , lines 537–547, 1080–1093):
    `exists_isOptimalLOPT_ties_tieDominant`, `tied_of_isOptimalLOPT_of_tie_strict`.
  - Section 5.2, Claim 2 (, lines 1064–1206):
    `addTieDominantArcs`, `addAllTieDominantArcs`, `isFeasibleArcSet_addTieDominantArcs`,
    `isOptimalWUCF_addTieDominantArcs`, `isFeasibleArcSet_addAllTieDominantArcs`,
    `isOptimalWUCF_addAllTieDominantArcs`, `exists_isOptimalWUCF_ties_tieDominant`,
    `adj_and_adj_of_isOptimalWUCF_of_tie_strict`.
  - Corollary 1 (, lines 552–585):
    `exists_isOptimalLOPT_component_structure`,
    `exists_isOptimalLOPT_component_structure_directedPath`.
  - Table 1, Figure 3, and Example 1
    (, lines 587–684):
    `ex1Weights`, `ex1Weights_extendedMajorityGraph_adj`, `ex1Weights_toSCC_zero_eq_one`,
    `ex1Weights_toSCC_two_eq_three`, `ex1Weights_toSCC_zero_ne_two`,
    `isTieDominant_ex1Weights_zero`, `isTieDominant_ex1Weights_two`,
    `ex1Weights_optimal_ab_lt_cd`, `ex1Weights_optimal_a_eq_b`, `ex1RankingTied`,
    `ex1RankingStrictCD`, `loptObjective_ex1Weights_ex1RankingTied`,
    `loptObjective_ex1Weights_ex1RankingStrictCD`,
    `isOptimalLOPT_ex1Weights_ex1RankingTied`,
    `isOptimalLOPT_ex1Weights_ex1RankingStrictCD`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2609_19593

/-! ### 1. Section 5.1 & Theorem 1: Inter-component arcs and Non-strict Strong Condorcet Criterion
-/

/-- If $(x, y) \in B_W$ and $x, y$ belong to distinct strongly connected components of $H_W$, then
$(y, x) \notin B_W$. -/
theorem not_adj_extendedMajorityGraph_symm_of_toSCC_ne {V : Type*} (W : LOPTWeights V)
    {x y : V} (hcomp : (extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y)
    (hadj : (extendedMajorityGraph W).Adj x y) :
    ¬ (extendedMajorityGraph W).Adj y x := fun hyx ↦
  hcomp (Digraph.toSCC_eq_iff.mpr ⟨.single hadj, .single hyx⟩)

/-- If $(x, y) \in B_W$ and $x, y$ belong to distinct strongly connected components of $H_W$, then
$w^\succ_{xy} > \max\{w^\succ_{yx}, w^\sim_{xy}\}$. -/
theorem max_lt_wStrict_of_adj_of_toSCC_ne {V : Type*} (W : LOPTWeights V)
    {x y : V} (hcomp : (extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y)
    (hadj : (extendedMajorityGraph W).Adj x y) :
    max (W.wStrict y x) (W.wTie x y) < W.wStrict x y :=
  (adj_and_not_adj_iff W hadj.1).mp
    ⟨hadj, not_adj_extendedMajorityGraph_symm_of_toSCC_ne W hcomp hadj⟩

/-- The modified arc set $F' = (F \setminus \mathcal{D}) \cup \mathcal{C}$ that retains all
intra-component arcs of $F$ (within each strongly connected component of $H_W$) and replaces all
inter-component arcs by the inter-component arcs of $H_W$. -/
def replaceIntercomponentArcs {V : Type*} (W : LOPTWeights V) (F : Digraph V) : Digraph V where
  Adj x y :=
    ((extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y ∧ F.Adj x y) ∨
      ((extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y ∧
        (extendedMajorityGraph W).Adj x y)

/-- Definitional unfolding of `replaceIntercomponentArcs`. -/
lemma replaceIntercomponentArcs_def {V : Type*} (W : LOPTWeights V) (F : Digraph V) :
    replaceIntercomponentArcs W F =
      ⟨fun x y ↦
        ((extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y ∧ F.Adj x y) ∨
          ((extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y ∧
            (extendedMajorityGraph W).Adj x y)⟩ := rfl

/-- Adjacency characterization for `replaceIntercomponentArcs W F`. -/
@[simp, grind =]
theorem replaceIntercomponentArcs_adj {V : Type*} (W : LOPTWeights V) (F : Digraph V) (x y : V) :
    (replaceIntercomponentArcs W F).Adj x y ↔
      ((extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y ∧ F.Adj x y) ∨
        ((extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y ∧
          (extendedMajorityGraph W).Adj x y) := .rfl

/-- Within the same strongly connected component of $H_W$, `replaceIntercomponentArcs W F` has the
same arcs as $F$. -/
theorem replaceIntercomponentArcs_adj_of_toSCC_eq {V : Type*} (W : LOPTWeights V) (F : Digraph V)
    {x y : V} (h : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y) :
    (replaceIntercomponentArcs W F).Adj x y ↔ F.Adj x y := by
  simp [replaceIntercomponentArcs_adj, h]

/-- Between distinct strongly connected components of $H_W$, `replaceIntercomponentArcs W F` has the
same arcs as $H_W$. -/
theorem replaceIntercomponentArcs_adj_of_toSCC_ne {V : Type*} (W : LOPTWeights V) (F : Digraph V)
    {x y : V} (h : (extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y) :
    (replaceIntercomponentArcs W F).Adj x y ↔ (extendedMajorityGraph W).Adj x y := by
  simp [replaceIntercomponentArcs_adj, h]

private lemma toSCC_le_of_replaceIntercomponentArcs_adj {V : Type*} (W : LOPTWeights V)
    (F : Digraph V) {x y : V} (h : (replaceIntercomponentArcs W F).Adj x y) :
    (extendedMajorityGraph W).toSCC x ≤ (extendedMajorityGraph W).toSCC y := by
  rcases h with ⟨heq, _⟩ | ⟨_, hadj⟩
  · exact heq.le
  · exact Digraph.toSCC_le_of_adj hadj

private lemma toSCC_le_of_reflTransGen_replaceIntercomponentArcs {V : Type*} (W : LOPTWeights V)
    (F : Digraph V) {x y : V} (h : ReflTransGen (replaceIntercomponentArcs W F).Adj x y) :
    (extendedMajorityGraph W).toSCC x ≤ (extendedMajorityGraph W).toSCC y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih => exact ih.trans (toSCC_le_of_replaceIntercomponentArcs_adj W F hadj)

private lemma reflTransGen_of_reflTransGen_replaceIntercomponentArcs {V : Type*}
    (W : LOPTWeights V) (F : Digraph V) {x y : V}
    (h : ReflTransGen (replaceIntercomponentArcs W F).Adj x y)
    (hC : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y) :
    ReflTransGen F.Adj x y := by
  induction h with
  | refl => exact .refl
  | @tail z w hxz hzw ih =>
    have hxz_le : (extendedMajorityGraph W).toSCC x ≤ (extendedMajorityGraph W).toSCC z :=
      toSCC_le_of_reflTransGen_replaceIntercomponentArcs W F hxz
    have hzw_le : (extendedMajorityGraph W).toSCC z ≤ (extendedMajorityGraph W).toSCC w :=
      toSCC_le_of_replaceIntercomponentArcs_adj W F hzw
    have hxz_eq : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC z :=
      le_antisymm hxz_le (hC ▸ hzw_le)
    have hzw_eq : (extendedMajorityGraph W).toSCC z = (extendedMajorityGraph W).toSCC w :=
      hxz_eq.symm.trans hC
    exact (ih hxz_eq).tail ((replaceIntercomponentArcs_adj_of_toSCC_eq W F hzw_eq).mp hzw)

/-- Any two vertices in the same strongly connected component of `replaceIntercomponentArcs W F`
belong to the same strongly connected component of $H_W$. -/
theorem toSCC_extendedMajorityGraph_eq_of_toSCC_replaceIntercomponentArcs_eq {V : Type*}
    (W : LOPTWeights V) (F : Digraph V) {x y : V}
    (h : (replaceIntercomponentArcs W F).toSCC x = (replaceIntercomponentArcs W F).toSCC y) :
    (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y := by
  obtain ⟨hxy, hyx⟩ := Digraph.toSCC_eq_iff.mp h
  exact le_antisymm
    (toSCC_le_of_reflTransGen_replaceIntercomponentArcs W F hxy)
    (toSCC_le_of_reflTransGen_replaceIntercomponentArcs W F hyx)

/-- Every directed cycle of `replaceIntercomponentArcs W F` is contained in a single strongly
connected component of $H_W$. -/
theorem toSCC_extendedMajorityGraph_eq_of_isDirectedCycle_replaceIntercomponentArcs {V : Type*}
    (W : LOPTWeights V) (F : Digraph V) {C : List V}
    (hC : (replaceIntercomponentArcs W F).IsDirectedCycle C) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y :=
  toSCC_extendedMajorityGraph_eq_of_toSCC_replaceIntercomponentArcs_eq W F
    (IsDirectedCycle.toSCC_eq hC hx hy)

/-- If $F$ is unicycle-free, then `replaceIntercomponentArcs W F` is unicycle-free. -/
theorem isUnicycleFree_replaceIntercomponentArcs {V : Type*} (W : LOPTWeights V) {F : Digraph V}
    (hF : IsUnicycleFree F) : IsUnicycleFree (replaceIntercomponentArcs W F) := by
  rw [isUnicycleFree_iff_forall_toSCC_eq_adj_symm] at hF ⊢
  intro x y hscc hxy
  have hC : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y :=
    toSCC_extendedMajorityGraph_eq_of_toSCC_replaceIntercomponentArcs_eq W F hscc
  obtain ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp hscc
  have hFscc : F.toSCC x = F.toSCC y :=
    Digraph.toSCC_eq_iff.mpr
      ⟨reflTransGen_of_reflTransGen_replaceIntercomponentArcs W F h1 hC,
        reflTransGen_of_reflTransGen_replaceIntercomponentArcs W F h2 hC.symm⟩
  rw [replaceIntercomponentArcs_adj_of_toSCC_eq W F hC] at hxy
  rw [replaceIntercomponentArcs_adj_of_toSCC_eq W F hC.symm]
  exact hF x y hFscc hxy

/-- Every added arc of `replaceIntercomponentArcs W F` is an added arc of $F$:
$F' \setminus B_W \subseteq F \setminus B_W$. -/
theorem addedArcs_replaceIntercomponentArcs_le {V : Type*} (W : LOPTWeights V) (F : Digraph V) :
    addedArcs (extendedMajorityGraph W) (replaceIntercomponentArcs W F) ≤
      addedArcs (extendedMajorityGraph W) F := by
  rintro x y ⟨⟨_, hF⟩ | ⟨_, hB⟩, hnotB⟩
  · exact ⟨hF, hnotB⟩
  · exact (hnotB hB).elim

/-- If $F$ is a feasible arc set for $H_W$, then $F' = (F \setminus \mathcal{D}) \cup \mathcal{C}$
(`replaceIntercomponentArcs W F`) is also a feasible arc set for $H_W$. -/
theorem isFeasibleArcSet_replaceIntercomponentArcs {V : Type*} {W : LOPTWeights V} {F : Digraph V}
    (hF : IsFeasibleArcSet (extendedMajorityGraph W) F) :
    IsFeasibleArcSet (extendedMajorityGraph W) (replaceIntercomponentArcs W F) where
  unicycleFree := isUnicycleFree_replaceIntercomponentArcs W hF.unicycleFree
  add_reverse_mem _ _ h :=
    hF.add_reverse_mem (addedArcs_replaceIntercomponentArcs_le W F h)
  total_on_support x y hxy hB := by
    by_cases hC : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y
    · rw [replaceIntercomponentArcs_adj_of_toSCC_eq W F hC,
        replaceIntercomponentArcs_adj_of_toSCC_eq W F hC.symm]
      exact hF.total_on_support hxy hB
    · rw [replaceIntercomponentArcs_adj_of_toSCC_ne W F hC,
        replaceIntercomponentArcs_adj_of_toSCC_ne W F (Ne.symm hC)]
      exact hB

/-- If $(x, y) \in B_W$ and $x, y$ belong to distinct strongly connected components of $H_W$, then
$x \succ_{F'} y$ in $F' = \mathrm{replaceIntercomponentArcs}(W, F)$. -/
theorem arcPrefers_replaceIntercomponentArcs_of_adj_of_toSCC_ne {V : Type*}
    (W : LOPTWeights V) (F : Digraph V) {x y : V}
    (hcomp : (extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y)
    (hadj : (extendedMajorityGraph W).Adj x y) :
    ArcPrefers (replaceIntercomponentArcs W F) x y := by
  refine ⟨(replaceIntercomponentArcs_adj_of_toSCC_ne W F hcomp).mpr hadj, ?_⟩
  rw [replaceIntercomponentArcs_adj_of_toSCC_ne W F hcomp.symm]
  exact not_adj_extendedMajorityGraph_symm_of_toSCC_ne W hcomp hadj

/-- If $F$ is feasible for $H_W$, $(x, y) \in B_W$, $x$ and $y$ belong to distinct strongly
connected components of $H_W$, and $\neg (x \succ_F y)$, then the pairwise contribution of
$\{x, y\}$ strictly increases from $F$ to `replaceIntercomponentArcs W F`. -/
theorem wucfPairContrib_lt_replaceIntercomponentArcs_of_not_arcPrefers {V : Type*}
    (W : LOPTWeights V) {F : Digraph V} (hF : IsFeasibleArcSet (extendedMajorityGraph W) F)
    {x y : V} (hcomp : (extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y)
    (hadj : (extendedMajorityGraph W).Adj x y) (hnot : ¬ ArcPrefers F x y) :
    wucfPairContrib W F x y < wucfPairContrib W (replaceIntercomponentArcs W F) x y := by
  rw [wucfPairContrib_of_arcPrefers W
    (arcPrefers_replaceIntercomponentArcs_of_adj_of_toSCC_ne W F hcomp hadj)]
  have hmax : max (W.wStrict y x) (W.wTie x y) < W.wStrict x y :=
    max_lt_wStrict_of_adj_of_toSCC_ne W hcomp hadj
  rw [max_lt_iff] at hmax
  have htot : F.Adj x y ∨ F.Adj y x := hF.total_on_support hadj.1 (.inl hadj)
  by_cases hFxy : F.Adj x y
  · have hFyx : F.Adj y x := by_contra fun hFyx ↦ hnot ⟨hFxy, hFyx⟩
    rw [wucfPairContrib_of_arcTied W ⟨hFxy, hFyx⟩]
    exact hmax.2
  · have hFyx : F.Adj y x := htot.resolve_left hFxy
    rw [wucfPairContrib_of_arcPrefers_rev W ⟨hFyx, hFxy⟩]
    exact hmax.1

private lemma wucfPairContrib_congr {V : Type*} (W : LOPTWeights V) {F₁ F₂ : Digraph V} {x y : V}
    (hxy : F₁.Adj x y ↔ F₂.Adj x y) (hyx : F₁.Adj y x ↔ F₂.Adj y x) :
    wucfPairContrib W F₁ x y = wucfPairContrib W F₂ x y := by
  by_cases h1x : F₁.Adj x y <;> by_cases h1y : F₁.Adj y x
  · rw [wucfPairContrib_of_arcTied W ⟨h1x, h1y⟩,
      wucfPairContrib_of_arcTied W ⟨hxy.mp h1x, hyx.mp h1y⟩]
  · rw [wucfPairContrib_of_arcPrefers W ⟨h1x, h1y⟩,
      wucfPairContrib_of_arcPrefers W ⟨hxy.mp h1x, fun h ↦ h1y (hyx.mpr h)⟩]
  · rw [wucfPairContrib_of_arcPrefers_rev W ⟨h1y, h1x⟩,
      wucfPairContrib_of_arcPrefers_rev W ⟨hyx.mp h1y, fun h ↦ h1x (hxy.mpr h)⟩]
  · rw [wucfPairContrib_of_not_adj W h1x h1y,
      wucfPairContrib_of_not_adj W (fun h ↦ h1x (hxy.mpr h)) (fun h ↦ h1y (hyx.mpr h))]

/-- For every feasible arc set $F$ for $H_W$ and every pair of vertices $x, y \in V$, the
pairwise contribution under `replaceIntercomponentArcs W F` is at least that under $F$. -/
theorem wucfPairContrib_le_replaceIntercomponentArcs {V : Type*}
    (W : LOPTWeights V) {F : Digraph V} (hF : IsFeasibleArcSet (extendedMajorityGraph W) F)
    (x y : V) :
    wucfPairContrib W F x y ≤ wucfPairContrib W (replaceIntercomponentArcs W F) x y := by
  classical
  by_cases hC : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y
  · exact (wucfPairContrib_congr W
      (replaceIntercomponentArcs_adj_of_toSCC_eq W F hC).symm
      (replaceIntercomponentArcs_adj_of_toSCC_eq W F hC.symm).symm).le
  · by_cases hB : (extendedMajorityGraph W).Adj x y ∨ (extendedMajorityGraph W).Adj y x
    · rcases hB with hadj | hadj
      · by_cases hpref : ArcPrefers F x y
        · rw [wucfPairContrib_of_arcPrefers W hpref,
            wucfPairContrib_of_arcPrefers W
              (arcPrefers_replaceIntercomponentArcs_of_adj_of_toSCC_ne W F hC hadj)]
        · exact (wucfPairContrib_lt_replaceIntercomponentArcs_of_not_arcPrefers
            W hF hC hadj hpref).le
      · rw [wucfPairContrib_symm W F x y,
          wucfPairContrib_symm W (replaceIntercomponentArcs W F) x y]
        by_cases hpref : ArcPrefers F y x
        · rw [wucfPairContrib_of_arcPrefers W hpref,
            wucfPairContrib_of_arcPrefers W
              (arcPrefers_replaceIntercomponentArcs_of_adj_of_toSCC_ne W F (Ne.symm hC) hadj)]
        · exact (wucfPairContrib_lt_replaceIntercomponentArcs_of_not_arcPrefers
            W hF (Ne.symm hC) hadj hpref).le
    · have hnot : ¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x :=
        not_or.mp hB
      have hnoF := hF.not_adj_of_not_adj hnot.1 hnot.2
      have hnoF' :=
        (isFeasibleArcSet_replaceIntercomponentArcs hF).not_adj_of_not_adj hnot.1 hnot.2
      rw [wucfPairContrib_of_not_adj W hnoF.1 hnoF.2,
        wucfPairContrib_of_not_adj W hnoF'.1 hnoF'.2]

/-- Replacing inter-component arcs of a feasible arc set $F$ by those of $H_W$ does not decrease the
$\texttt{WUCF}$ objective $g_W$: $g_W(F) \le g_W(F')$. -/
theorem wucfObjective_le_replaceIntercomponentArcs {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) {F : Digraph V} (hF : IsFeasibleArcSet (extendedMajorityGraph W) F) :
    wucfObjective W F ≤ wucfObjective W (replaceIntercomponentArcs W F) := by
  apply Finset.sum_le_sum
  intro e _
  induction e using Sym2.ind with
  | _ x y => exact wucfPairContrib_le_replaceIntercomponentArcs W hF x y

/-- If $F$ is an optimal solution to $\texttt{WUCF}(H_W, W)$, $(x, y) \in B_W$, and $x$ and $y$
belong to distinct strongly connected components of $\mathcal{Q}_W$, then $(x, y) \in F$ and
$(y, x) \notin F$. -/
theorem intercomponent_arcs_of_isOptimalWUCF {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} {F : Digraph V} (hF : IsOptimalWUCF (extendedMajorityGraph W) W F)
    {x y : V} (hadj : (extendedMajorityGraph W).Adj x y)
    (hcomp : (extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y) :
    F.Adj x y ∧ ¬ F.Adj y x := by
  change ArcPrefers F x y
  by_contra hnot
  have hlt_pair :
      Sym2.lift ⟨wucfPairContrib W F, wucfPairContrib_symm W F⟩ s(x, y) <
        Sym2.lift ⟨wucfPairContrib W (replaceIntercomponentArcs W F),
          wucfPairContrib_symm W (replaceIntercomponentArcs W F)⟩ s(x, y) :=
    wucfPairContrib_lt_replaceIntercomponentArcs_of_not_arcPrefers W hF.1 hcomp hadj hnot
  have hle_all : ∀ e ∈ unorderedPairs V,
      Sym2.lift ⟨wucfPairContrib W F, wucfPairContrib_symm W F⟩ e ≤
        Sym2.lift ⟨wucfPairContrib W (replaceIntercomponentArcs W F),
          wucfPairContrib_symm W (replaceIntercomponentArcs W F)⟩ e := by
    intro e _
    induction e using Sym2.ind with
    | _ u v => exact wucfPairContrib_le_replaceIntercomponentArcs W hF.1 u v
  have hlt_obj : wucfObjective W F < wucfObjective W (replaceIntercomponentArcs W F) :=
    Finset.sum_lt_sum hle_all ⟨s(x, y), mk_mem_unorderedPairs.mpr hadj.1, hlt_pair⟩
  exact not_le_of_gt hlt_obj
    (hF.2 (replaceIntercomponentArcs W F) (isFeasibleArcSet_replaceIntercomponentArcs hF.1))

/-- For any optimal solution $F$ to $\texttt{WUCF}(H_W, W)$ and any vertices $x, y$ in distinct
strongly connected components of $H_W$, $(x, y) \in F$ if and only if $(x, y) \in B_W$. -/
theorem intercomponent_adj_iff_of_isOptimalWUCF {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} {F : Digraph V} (hF : IsOptimalWUCF (extendedMajorityGraph W) W F)
    {x y : V} (hcomp : (extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y) :
    F.Adj x y ↔ (extendedMajorityGraph W).Adj x y := by
  refine ⟨fun hFxy ↦ ?_, fun hadj ↦ (intercomponent_arcs_of_isOptimalWUCF hF hadj hcomp).1⟩
  rcases hF.1.adj_or_adj_of_adj hFxy with hadj | hyx
  · exact hadj
  · exact ((intercomponent_arcs_of_isOptimalWUCF hF hyx hcomp.symm).2 hFxy).elim

/-- **Non-strict Strong Condorcet Criterion (`NSCC`)**:
for any instance $\texttt{LOPT}(W)$, if $u, v \in V$ belong to distinct strongly connected
components in $\mathcal{Q}_W$ and $(u, v) \in B_W$, then $\pi(u) < \pi(v)$ for every optimal
solution $\pi$ to $\texttt{LOPT}(W)$. -/
theorem nscc_strict_of_isOptimalLOPT {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) {u v : V}
    (hcomp : (extendedMajorityGraph W).toSCC u ≠ (extendedMajorityGraph W).toSCC v)
    (hadj : (extendedMajorityGraph W).Adj u v)
    {π : RankingWithTies V} (hπ : IsOptimalLOPT W π) : π u < π v := by
  have hFπ : IsOptimalWUCF (extendedMajorityGraph W) W (arcSetOfRanking W π) :=
    (isOptimalLOPT_iff_isOptimalWUCF W π).mp hπ
  obtain ⟨huv, hvu⟩ := intercomponent_arcs_of_isOptimalWUCF hFπ hadj hcomp
  exact (isParsimoniousExtension_arcSetOfRanking W π).lt_of_adj_of_not_adj huv hvu

/-! ### 2. Section 5.2 & Theorem 2: Tie-dominant components and Tie Property -/

/-- Augmentation $F' = F \cup \mathcal{T}$ of an arc set $F$ by all arcs of $H_W$ within a single
component $Y \in \mathcal{Q}_W$, where $\mathcal{T} = \{(x, y) \in B_W : x, y \in Y\}$. -/
def addTieDominantArcs {V : Type*} (W : LOPTWeights V)
    (Y : (extendedMajorityGraph W).SCC) (F : Digraph V) : Digraph V where
  Adj x y := F.Adj x y ∨ ((extendedMajorityGraph W).Adj x y ∧ x ∈ Y.carrier ∧ y ∈ Y.carrier)

/-- Definitional unfolding of `addTieDominantArcs`. -/
lemma addTieDominantArcs_def {V : Type*} (W : LOPTWeights V)
    (Y : (extendedMajorityGraph W).SCC) (F : Digraph V) :
    addTieDominantArcs W Y F =
      ⟨fun x y ↦
        F.Adj x y ∨ ((extendedMajorityGraph W).Adj x y ∧ x ∈ Y.carrier ∧ y ∈ Y.carrier)⟩ := rfl

/-- Adjacency characterization for `addTieDominantArcs W Y F`. -/
@[simp, grind =]
theorem addTieDominantArcs_adj {V : Type*} (W : LOPTWeights V)
    (Y : (extendedMajorityGraph W).SCC) (F : Digraph V) (x y : V) :
    (addTieDominantArcs W Y F).Adj x y ↔
      F.Adj x y ∨ ((extendedMajorityGraph W).Adj x y ∧ x ∈ Y.carrier ∧ y ∈ Y.carrier) := .rfl

/-- Simultaneous augmentation of an arc set $F$ by the $H_W$-arcs within all tie-dominant components
$Y \in \mathcal{Q}_W$. -/
def addAllTieDominantArcs {V : Type*} (W : LOPTWeights V) (F : Digraph V) : Digraph V where
  Adj x y :=
    F.Adj x y ∨
      ((extendedMajorityGraph W).Adj x y ∧
        (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y ∧
        IsTieDominant W ((extendedMajorityGraph W).toSCC x))

/-- Definitional unfolding of `addAllTieDominantArcs`. -/
lemma addAllTieDominantArcs_def {V : Type*} (W : LOPTWeights V) (F : Digraph V) :
    addAllTieDominantArcs W F =
      ⟨fun x y ↦
        F.Adj x y ∨
          ((extendedMajorityGraph W).Adj x y ∧
            (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y ∧
            IsTieDominant W ((extendedMajorityGraph W).toSCC x))⟩ := rfl

/-- Adjacency characterization for `addAllTieDominantArcs W F`. -/
@[simp, grind =]
theorem addAllTieDominantArcs_adj {V : Type*} (W : LOPTWeights V) (F : Digraph V) (x y : V) :
    (addAllTieDominantArcs W F).Adj x y ↔
      F.Adj x y ∨
        ((extendedMajorityGraph W).Adj x y ∧
          (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y ∧
          IsTieDominant W ((extendedMajorityGraph W).toSCC x)) := .rfl

private def addTieDominantArcsOn {V : Type*} (W : LOPTWeights V)
    (P : (extendedMajorityGraph W).SCC → Prop) (F : Digraph V) : Digraph V where
  Adj x y :=
    F.Adj x y ∨
      ((extendedMajorityGraph W).Adj x y ∧
        (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y ∧
        P ((extendedMajorityGraph W).toSCC x))

private lemma addTieDominantArcs_eq_on {V : Type*} (W : LOPTWeights V)
    (Y : (extendedMajorityGraph W).SCC) (F : Digraph V) :
    addTieDominantArcs W Y F = addTieDominantArcsOn W (· = Y) F := by
  ext x y
  simp only [addTieDominantArcs_adj, addTieDominantArcsOn, Digraph.SCC.mem_carrier]
  constructor
  · rintro (hF | ⟨hB, rfl, hy⟩)
    · exact .inl hF
    · exact .inr ⟨hB, hy.symm, rfl⟩
  · rintro (hF | ⟨hB, hxy, rfl⟩)
    · exact .inl hF
    · exact .inr ⟨hB, rfl, hxy.symm⟩

private lemma addAllTieDominantArcs_eq_on {V : Type*} (W : LOPTWeights V) (F : Digraph V) :
    addAllTieDominantArcs W F = addTieDominantArcsOn W (IsTieDominant W) F := rfl

private lemma intercomponent_adj_iff_addTieDominantArcsOn {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} (P : (extendedMajorityGraph W).SCC → Prop) {F : Digraph V}
    (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) {x y : V}
    (hcomp : (extendedMajorityGraph W).toSCC x ≠ (extendedMajorityGraph W).toSCC y) :
    (addTieDominantArcsOn W P F).Adj x y ↔ (extendedMajorityGraph W).Adj x y := by
  change F.Adj x y ∨ _ ↔ _
  simp [hcomp, intercomponent_adj_iff_of_isOptimalWUCF hF hcomp]

private lemma toSCC_le_of_addTieDominantArcsOn_adj {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} (P : (extendedMajorityGraph W).SCC → Prop) {F : Digraph V}
    (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) {x y : V}
    (hadj : (addTieDominantArcsOn W P F).Adj x y) :
    (extendedMajorityGraph W).toSCC x ≤ (extendedMajorityGraph W).toSCC y := by
  by_cases hcomp : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y
  · exact hcomp.le
  · exact Digraph.toSCC_le_of_adj
      ((intercomponent_adj_iff_addTieDominantArcsOn P hF hcomp).mp hadj)

private lemma toSCC_le_of_reflTransGen_addTieDominantArcsOn {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} (P : (extendedMajorityGraph W).SCC → Prop) {F : Digraph V}
    (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) {x y : V}
    (h : ReflTransGen (addTieDominantArcsOn W P F).Adj x y) :
    (extendedMajorityGraph W).toSCC x ≤ (extendedMajorityGraph W).toSCC y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih => exact ih.trans (toSCC_le_of_addTieDominantArcsOn_adj P hF hadj)

private lemma reflTransGen_of_reflTransGen_addTieDominantArcsOn_of_not {V : Type*}
    [Fintype V] [DecidableEq V] {W : LOPTWeights V} (P : (extendedMajorityGraph W).SCC → Prop)
    {F : Digraph V} (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) {x y : V}
    (h : ReflTransGen (addTieDominantArcsOn W P F).Adj x y)
    (hC : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y)
    (hnotP : ¬ P ((extendedMajorityGraph W).toSCC x)) :
    ReflTransGen F.Adj x y := by
  induction h with
  | refl => exact .refl
  | @tail z w hxz hzw ih =>
    have hxz_le : (extendedMajorityGraph W).toSCC x ≤ (extendedMajorityGraph W).toSCC z :=
      toSCC_le_of_reflTransGen_addTieDominantArcsOn P hF hxz
    have hzw_le : (extendedMajorityGraph W).toSCC z ≤ (extendedMajorityGraph W).toSCC w :=
      toSCC_le_of_addTieDominantArcsOn_adj P hF hzw
    have hxz_eq : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC z :=
      le_antisymm hxz_le (hC ▸ hzw_le)
    have hFzw : F.Adj z w := by
      rcases hzw with hFzw | ⟨_, _, hPz⟩
      · exact hFzw
      · exact (hnotP (hxz_eq.symm ▸ hPz)).elim
    exact (ih hxz_eq).tail hFzw

private lemma isFeasibleArcSet_addTieDominantArcsOn {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} {P : (extendedMajorityGraph W).SCC → Prop}
    (hP : ∀ Y, P Y → IsTieDominant W Y) {F : Digraph V}
    (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) :
    IsFeasibleArcSet (extendedMajorityGraph W) (addTieDominantArcsOn W P F) where
  unicycleFree := by
    rw [isUnicycleFree_iff_forall_toSCC_eq_adj_symm]
    intro x y hscc hxy
    obtain ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp hscc
    have hC : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y :=
      le_antisymm
        (toSCC_le_of_reflTransGen_addTieDominantArcsOn P hF h1)
        (toSCC_le_of_reflTransGen_addTieDominantArcsOn P hF h2)
    by_cases hPx : P ((extendedMajorityGraph W).toSCC x)
    · have hY : IsTieDominant W ((extendedMajorityGraph W).toSCC x) := hP _ hPx
      have hx : x ∈ ((extendedMajorityGraph W).toSCC x).carrier := rfl
      have hy : y ∈ ((extendedMajorityGraph W).toSCC x).carrier := hC.symm
      rcases hxy with hFxy | ⟨hBxy, _, _⟩
      · by_cases hBxy : (extendedMajorityGraph W).Adj x y
        · have hByx : (extendedMajorityGraph W).Adj y x :=
            (adj_symm_of_isTieDominant hY hx hy).mp hBxy
          exact .inr ⟨hByx, hC.symm, hC ▸ hPx⟩
        · have hByx : (extendedMajorityGraph W).Adj y x :=
            hF.1.add_reverse_mem ⟨hFxy, hBxy⟩
          exact .inr ⟨hByx, hC.symm, hC ▸ hPx⟩
      · have hByx : (extendedMajorityGraph W).Adj y x :=
          (adj_symm_of_isTieDominant hY hx hy).mp hBxy
        exact .inr ⟨hByx, hC.symm, hC ▸ hPx⟩
    · have hFxy : F.Adj x y := by
        rcases hxy with hFxy | ⟨_, _, hPx'⟩
        · exact hFxy
        · exact (hPx hPx').elim
      have hFscc : F.toSCC x = F.toSCC y :=
        Digraph.toSCC_eq_iff.mpr
          ⟨reflTransGen_of_reflTransGen_addTieDominantArcsOn_of_not P hF h1 hC hPx,
            reflTransGen_of_reflTransGen_addTieDominantArcsOn_of_not P hF h2 hC.symm (hC ▸ hPx)⟩
      exact .inl
        ((isUnicycleFree_iff_forall_toSCC_eq_adj_symm F).mp hF.1.unicycleFree x y hFscc hFxy)
  add_reverse_mem x y h := by
    rcases h with ⟨hFxy | ⟨hBxy, _, _⟩, hnotB⟩
    · exact hF.1.add_reverse_mem ⟨hFxy, hnotB⟩
    · exact (hnotB hBxy).elim
  total_on_support x y hxy hB :=
    (hF.1.total_on_support hxy hB).imp Or.inl Or.inl

private lemma wucfPairContrib_le_addTieDominantArcsOn {V : Type*}
    {W : LOPTWeights V} {P : (extendedMajorityGraph W).SCC → Prop}
    (hP : ∀ Y, P Y → IsTieDominant W Y) {F : Digraph V}
    (hF : IsFeasibleArcSet (extendedMajorityGraph W) F) {x y : V} (hxy : x ≠ y) :
    wucfPairContrib W F x y ≤ wucfPairContrib W (addTieDominantArcsOn W P F) x y := by
  classical
  by_cases hC :
      (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y ∧
        P ((extendedMajorityGraph W).toSCC x)
  · rcases hC with ⟨hCeq, hPx⟩
    have hY : IsTieDominant W ((extendedMajorityGraph W).toSCC x) := hP _ hPx
    have hx : x ∈ ((extendedMajorityGraph W).toSCC x).carrier := rfl
    have hy : y ∈ ((extendedMajorityGraph W).toSCC x).carrier := hCeq.symm
    by_cases hB : (extendedMajorityGraph W).Adj x y ∨ (extendedMajorityGraph W).Adj y x
    · have hBxy : (extendedMajorityGraph W).Adj x y :=
        hB.elim id ((adj_symm_of_isTieDominant hY hx hy).mpr)
      have hByx : (extendedMajorityGraph W).Adj y x :=
        (adj_symm_of_isTieDominant hY hx hy).mp hBxy
      have htied : ArcTied (addTieDominantArcsOn W P F) x y :=
        ⟨.inr ⟨hBxy, hCeq, hPx⟩, .inr ⟨hByx, hCeq.symm, hCeq ▸ hPx⟩⟩
      rw [wucfPairContrib_of_arcTied W htied]
      have hmax : max (W.wStrict x y) (W.wStrict y x) ≤ W.wTie x y := hY x hx y hy hxy
      rw [max_le_iff] at hmax
      have htot : F.Adj x y ∨ F.Adj y x := hF.total_on_support hxy hB
      by_cases hFxy : F.Adj x y
      · by_cases hFyx : F.Adj y x
        · rw [wucfPairContrib_of_arcTied W ⟨hFxy, hFyx⟩]
        · rw [wucfPairContrib_of_arcPrefers W ⟨hFxy, hFyx⟩]; exact hmax.1
      · have hFyx : F.Adj y x := htot.resolve_left hFxy
        rw [wucfPairContrib_of_arcPrefers_rev W ⟨hFyx, hFxy⟩]; exact hmax.2
    · have hnot : ¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x :=
        not_or.mp hB
      have hnoF := hF.not_adj_of_not_adj hnot.1 hnot.2
      have hnoF' :
          ¬ (addTieDominantArcsOn W P F).Adj x y ∧ ¬ (addTieDominantArcsOn W P F).Adj y x := by
        refine ⟨?_, ?_⟩ <;> rintro (h1 | ⟨h2, _, _⟩)
        · exact hnoF.1 h1
        · exact hnot.1 h2
        · exact hnoF.2 h1
        · exact hnot.2 h2
      rw [wucfPairContrib_of_not_adj W hnoF.1 hnoF.2,
        wucfPairContrib_of_not_adj W hnoF'.1 hnoF'.2]
  · have h1 : (addTieDominantArcsOn W P F).Adj x y ↔ F.Adj x y := by
      change F.Adj x y ∨ _ ↔ F.Adj x y
      exact or_iff_left fun ⟨_, h1, h2⟩ ↦ hC ⟨h1, h2⟩
    have h2 : (addTieDominantArcsOn W P F).Adj y x ↔ F.Adj y x := by
      change F.Adj y x ∨ _ ↔ F.Adj y x
      exact or_iff_left fun ⟨_, h1, h2⟩ ↦ hC ⟨h1.symm, h1 ▸ h2⟩
    exact (wucfPairContrib_congr W h1.symm h2.symm).le

private lemma isOptimalWUCF_addTieDominantArcsOn {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} {P : (extendedMajorityGraph W).SCC → Prop}
    (hP : ∀ Y, P Y → IsTieDominant W Y) {F : Digraph V}
    (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) :
    IsOptimalWUCF (extendedMajorityGraph W) W (addTieDominantArcsOn W P F) := by
  refine ⟨isFeasibleArcSet_addTieDominantArcsOn hP hF, fun F' hF' ↦ (hF.2 F' hF').trans ?_⟩
  apply Finset.sum_le_sum
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    exact wucfPairContrib_le_addTieDominantArcsOn hP hF.1 (mk_mem_unorderedPairs.mp he)

private lemma reflTransGen_addTieDominantArcsOn_of_induce {V : Type*}
    {W : LOPTWeights V} {P : (extendedMajorityGraph W).SCC → Prop} (F : Digraph V)
    {Y : (extendedMajorityGraph W).SCC} (hPY : P Y) {u v : Y.carrier}
    (h : ReflTransGen ((extendedMajorityGraph W).induce Y.carrier).Adj u v) :
    ReflTransGen (addTieDominantArcsOn W P F).Adj u.1 v.1 := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    have hC : (extendedMajorityGraph W).toSCC a.1 = (extendedMajorityGraph W).toSCC b.1 :=
      a.2.trans b.2.symm
    have hPa : P ((extendedMajorityGraph W).toSCC a.1) := a.2.symm ▸ hPY
    exact ih.tail (.inr ⟨Digraph.induce_adj.mp hab, hC, hPa⟩)

private lemma eq_of_isLinearExtension_addTieDominantArcsOn {V : Type*} [Fintype V]
    {W : LOPTWeights V} {P : (extendedMajorityGraph W).SCC → Prop} {F : Digraph V}
    {π : RankingWithTies V} (hπ : IsLinearExtension (addTieDominantArcsOn W P F) π)
    {Y : (extendedMajorityGraph W).SCC} (hPY : P Y)
    {u v : V} (hu : u ∈ Y.carrier) (hv : v ∈ Y.carrier) : π u = π v := by
  have hsc := (extendedMajorityGraph W).isStronglyConnected_induce_scc Y
  have huv :=
    reflTransGen_addTieDominantArcsOn_of_induce F hPY (hsc ⟨u, hu⟩ ⟨v, hv⟩)
  have hvu :=
    reflTransGen_addTieDominantArcsOn_of_induce F hPY (hsc ⟨v, hv⟩ ⟨u, hu⟩)
  exact hπ.eq_of_toSCC_eq (Digraph.toSCC_eq_iff.mpr ⟨huv, hvu⟩)

/-- If $F$ is optimal for $\texttt{WUCF}(H_W, W)$ and $Y \in \mathcal{Q}_W$ is tie-dominant, then
$F' = F \cup \mathcal{T}$ (`addTieDominantArcs W Y F`) is feasible for $H_W$. -/
theorem isFeasibleArcSet_addTieDominantArcs {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} {Y : (extendedMajorityGraph W).SCC} (hY : IsTieDominant W Y)
    {F : Digraph V} (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) :
    IsFeasibleArcSet (extendedMajorityGraph W) (addTieDominantArcs W Y F) := by
  rw [addTieDominantArcs_eq_on]
  exact isFeasibleArcSet_addTieDominantArcsOn (fun _ h ↦ h ▸ hY) hF

/-- For every feasible arc set $F$ for $H_W$, tie-dominant component $Y \in \mathcal{Q}_W$, and
distinct candidates $x \neq y$, the pairwise contribution under `addTieDominantArcs W Y F` is at
least that under $F$. -/
theorem wucfPairContrib_le_addTieDominantArcs {V : Type*}
    {W : LOPTWeights V} {Y : (extendedMajorityGraph W).SCC} (hY : IsTieDominant W Y)
    {F : Digraph V} (hF : IsFeasibleArcSet (extendedMajorityGraph W) F)
    {x y : V} (hxy : x ≠ y) :
    wucfPairContrib W F x y ≤ wucfPairContrib W (addTieDominantArcs W Y F) x y := by
  rw [addTieDominantArcs_eq_on]
  exact wucfPairContrib_le_addTieDominantArcsOn (fun _ h ↦ h ▸ hY) hF hxy

/-- If $F$ is optimal for $\texttt{WUCF}(H_W, W)$ and $Y \in \mathcal{Q}_W$ is tie-dominant, then
$F' = F \cup \mathcal{T}$ (`addTieDominantArcs W Y F`) is also optimal for
$\texttt{WUCF}(H_W, W)$. -/
theorem isOptimalWUCF_addTieDominantArcs {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} {Y : (extendedMajorityGraph W).SCC} (hY : IsTieDominant W Y)
    {F : Digraph V} (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) :
    IsOptimalWUCF (extendedMajorityGraph W) W (addTieDominantArcs W Y F) := by
  rw [addTieDominantArcs_eq_on]
  exact isOptimalWUCF_addTieDominantArcsOn (fun _ h ↦ h ▸ hY) hF

/-- Every linear extension of `addTieDominantArcs W Y F` ties all candidates in $Y$. -/
theorem eq_of_isLinearExtension_addTieDominantArcs {V : Type*} [Fintype V]
    {W : LOPTWeights V} {Y : (extendedMajorityGraph W).SCC} {F : Digraph V}
    {π : RankingWithTies V} (hπ : IsLinearExtension (addTieDominantArcs W Y F) π)
    {u v : V} (hu : u ∈ Y.carrier) (hv : v ∈ Y.carrier) : π u = π v := by
  rw [addTieDominantArcs_eq_on] at hπ
  exact eq_of_isLinearExtension_addTieDominantArcsOn hπ rfl hu hv

/-- If $F$ is optimal for $\texttt{WUCF}(H_W, W)$, then `addAllTieDominantArcs W F` is feasible for
$H_W$. -/
theorem isFeasibleArcSet_addAllTieDominantArcs {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} {F : Digraph V} (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) :
    IsFeasibleArcSet (extendedMajorityGraph W) (addAllTieDominantArcs W F) :=
  isFeasibleArcSet_addTieDominantArcsOn (fun _ h ↦ h) hF

/-- If $F$ is optimal for $\texttt{WUCF}(H_W, W)$, then `addAllTieDominantArcs W F` is also optimal
for $\texttt{WUCF}(H_W, W)$. -/
theorem isOptimalWUCF_addAllTieDominantArcs {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} {F : Digraph V} (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) :
    IsOptimalWUCF (extendedMajorityGraph W) W (addAllTieDominantArcs W F) :=
  isOptimalWUCF_addTieDominantArcsOn (fun _ h ↦ h) hF

/-- Every linear extension of `addAllTieDominantArcs W F` ties all candidates within every
tie-dominant component $Y \in \mathcal{Q}_W$. -/
theorem eq_of_isLinearExtension_addAllTieDominantArcs {V : Type*} [Fintype V]
    {W : LOPTWeights V} {F : Digraph V} {π : RankingWithTies V}
    (hπ : IsLinearExtension (addAllTieDominantArcs W F) π)
    {Y : (extendedMajorityGraph W).SCC} (hY : IsTieDominant W Y)
    {u v : V} (hu : u ∈ Y.carrier) (hv : v ∈ Y.carrier) : π u = π v :=
  eq_of_isLinearExtension_addTieDominantArcsOn hπ hY hu hv

/-- Every parsimonious extension of `addAllTieDominantArcs W F` ties all candidates within every
tie-dominant component $Y \in \mathcal{Q}_W$. -/
theorem eq_of_isParsimoniousExtension_addAllTieDominantArcs {V : Type*} [Fintype V]
    {W : LOPTWeights V} {F : Digraph V} {π : RankingWithTies V}
    (hπ : IsParsimoniousExtension (addAllTieDominantArcs W F) π)
    {Y : (extendedMajorityGraph W).SCC} (hY : IsTieDominant W Y)
    {u v : V} (hu : u ∈ Y.carrier) (hv : v ∈ Y.carrier) : π u = π v :=
  eq_of_isLinearExtension_addAllTieDominantArcs hπ.1 hY hu hv

/-- There exists an optimal solution $F$ to $\texttt{WUCF}(H_W, W)$ such that every parsimonious
extension $\pi_F$ of $(V, F)$ ties all candidates within every tie-dominant component
$Y \in \mathcal{Q}_W$. -/
theorem exists_isOptimalWUCF_ties_tieDominant {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) :
    ∃ F : Digraph V,
      IsOptimalWUCF (extendedMajorityGraph W) W F ∧
        ∀ (π_F : RankingWithTies V), IsParsimoniousExtension F π_F →
          ∀ (Y : (extendedMajorityGraph W).SCC), IsTieDominant W Y →
            ∀ u ∈ Y.carrier, ∀ v ∈ Y.carrier, π_F u = π_F v := by
  obtain ⟨F₀, hF₀⟩ := exists_isOptimalWUCF W
  refine ⟨addAllTieDominantArcs W F₀, isOptimalWUCF_addAllTieDominantArcs hF₀, ?_⟩
  intro π_F hπ_F Y hY u hu v hv
  exact eq_of_isParsimoniousExtension_addAllTieDominantArcs hπ_F hY hu hv

/-- For any distinct candidates $u, v \in V$ belonging to the same tie-dominant component
$Y \in \mathcal{Q}_W$, if $w^\sim_{uv} > \max\{w^\succ_{uv}, w^\succ_{vu}\}$, then every optimal
solution $F$ to $\texttt{WUCF}(H_W, W)$ contains both $(u, v)$ and $(v, u)$. -/
theorem adj_and_adj_of_isOptimalWUCF_of_tie_strict {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} {Y : (extendedMajorityGraph W).SCC} (hY : IsTieDominant W Y)
    {u v : V} (hu : u ∈ Y.carrier) (hv : v ∈ Y.carrier) (huv : u ≠ v)
    (hstrict : max (W.wStrict u v) (W.wStrict v u) < W.wTie u v)
    {F : Digraph V} (hF : IsOptimalWUCF (extendedMajorityGraph W) W F) :
    F.Adj u v ∧ F.Adj v u := by
  by_contra hnot
  have hBuv : (extendedMajorityGraph W).Adj u v := ⟨huv, .inr (.inl hstrict)⟩
  have hBvu : (extendedMajorityGraph W).Adj v u :=
    (adj_symm_of_isTieDominant hY hu hv).mp hBuv
  have htied' : ArcTied (addTieDominantArcs W Y F) u v :=
    ⟨.inr ⟨hBuv, hu, hv⟩, .inr ⟨hBvu, hv, hu⟩⟩
  have hlt_pair :
      wucfPairContrib W F u v < wucfPairContrib W (addTieDominantArcs W Y F) u v := by
    rw [wucfPairContrib_of_arcTied W htied']
    rw [max_lt_iff] at hstrict
    have htot : F.Adj u v ∨ F.Adj v u := hF.1.total_on_support huv (.inl hBuv)
    by_cases hFuv : F.Adj u v
    · have hFvu : ¬ F.Adj v u := fun hFvu ↦ hnot ⟨hFuv, hFvu⟩
      rw [wucfPairContrib_of_arcPrefers W ⟨hFuv, hFvu⟩]
      exact hstrict.1
    · have hFvu : F.Adj v u := htot.resolve_left hFuv
      rw [wucfPairContrib_of_arcPrefers_rev W ⟨hFvu, hFuv⟩]
      exact hstrict.2
  have hle_all : ∀ e ∈ unorderedPairs V,
      Sym2.lift ⟨wucfPairContrib W F, wucfPairContrib_symm W F⟩ e ≤
        Sym2.lift ⟨wucfPairContrib W (addTieDominantArcs W Y F),
          wucfPairContrib_symm W (addTieDominantArcs W Y F)⟩ e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      exact wucfPairContrib_le_addTieDominantArcs hY hF.1 (mk_mem_unorderedPairs.mp he)
  have hlt_obj : wucfObjective W F < wucfObjective W (addTieDominantArcs W Y F) :=
    Finset.sum_lt_sum hle_all ⟨s(u, v), mk_mem_unorderedPairs.mpr huv, hlt_pair⟩
  exact not_le_of_gt hlt_obj
    (hF.2 (addTieDominantArcs W Y F) (isFeasibleArcSet_addTieDominantArcs hY hF))

/-- **Tie property (existential tie-dominant component tying)**: for every instance
$\texttt{LOPT}(W)$, there exists an optimal solution $\pi$ to $\texttt{LOPT}(W)$ that ties all
candidates within every tie-dominant component in $\mathcal{Q}_W$. -/
theorem exists_isOptimalLOPT_ties_tieDominant {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) :
    ∃ π : RankingWithTies V,
      IsOptimalLOPT W π ∧
        ∀ (Y : (extendedMajorityGraph W).SCC), IsTieDominant W Y →
          ∀ u ∈ Y.carrier, ∀ v ∈ Y.carrier, π u = π v := by
  obtain ⟨F, hF, hties⟩ := exists_isOptimalWUCF_ties_tieDominant W
  obtain ⟨π_F, hπ_F⟩ := hF.1.exists_isParsimoniousExtension
  exact ⟨π_F, isOptimalLOPT_of_isOptimalWUCF hF hπ_F, hties π_F hπ_F⟩

/-- **Tie property (universal strict tie dominance)**: for any distinct candidates
$u, v \in V$ that belong to the same tie-dominant component $Y \in \mathcal{Q}_W$, if
$w^\sim_{uv} > \max\{w^\succ_{uv}, w^\succ_{vu}\}$, then $\pi(u) = \pi(v)$ for every optimal
solution $\pi$ to $\texttt{LOPT}(W)$. -/
theorem tied_of_isOptimalLOPT_of_tie_strict {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) {Y : (extendedMajorityGraph W).SCC} (hY : IsTieDominant W Y)
    {u v : V} (hu : u ∈ Y.carrier) (hv : v ∈ Y.carrier) (huv : u ≠ v)
    (hstrict : max (W.wStrict u v) (W.wStrict v u) < W.wTie u v)
    {π : RankingWithTies V} (hπ : IsOptimalLOPT W π) : π u = π v := by
  have hFπ : IsOptimalWUCF (extendedMajorityGraph W) W (arcSetOfRanking W π) :=
    (isOptimalLOPT_iff_isOptimalWUCF W π).mp hπ
  obtain ⟨h1, h2⟩ := adj_and_adj_of_isOptimalWUCF_of_tie_strict hY hu hv huv hstrict hFπ
  exact (isParsimoniousExtension_arcSetOfRanking W π).eq_of_adj_of_adj h1 h2

/-! ### 3. Corollary 1: Simultaneous tie-dominant ties and inter-component path ordering -/

private lemma mul_add_rankWithTies_lt_iff {V : Type*} [Fintype V] (π : RankingWithTies V)
    {a b : ℕ} {x y : V} :
    a * (Fintype.card V + 1) + π x < b * (Fintype.card V + 1) + π y ↔
      a < b ∨ (a = b ∧ π x < π y) := by
  have hx : π x ≤ Fintype.card V := π.rank_le_card x
  have hy : π y ≤ Fintype.card V := π.rank_le_card y
  rcases lt_trichotomy a b with hab | rfl | hba
  · refine iff_of_true ?_ (.inl hab)
    have hle : (a + 1) * (Fintype.card V + 1) ≤ b * (Fintype.card V + 1) :=
      Nat.mul_le_mul_right (Fintype.card V + 1) hab
    linarith
  · simp
  · refine iff_of_false ?_ (by omega)
    have hle : (b + 1) * (Fintype.card V + 1) ≤ a * (Fintype.card V + 1) :=
      Nat.mul_le_mul_right (Fintype.card V + 1) hba
    linarith

private lemma mul_add_rankWithTies_eq_iff {V : Type*} [Fintype V] (π : RankingWithTies V)
    {a b : ℕ} {x y : V} :
    a * (Fintype.card V + 1) + π x = b * (Fintype.card V + 1) + π y ↔
      a = b ∧ π x = π y := by
  rw [Nat.eq_iff_le_and_ge, ← not_lt, ← not_lt,
    mul_add_rankWithTies_lt_iff π, mul_add_rankWithTies_lt_iff π]
  omega

/-- For every instance $\texttt{LOPT}(W)$, there exists an optimal solution $\pi$ to
$\texttt{LOPT}(W)$ such that:
1. for every $s, t \in V$ belonging to the same tie-dominant component of $\mathcal{Q}_W$,
   $\pi(s) = \pi(t)$; and
2. for every $s, t \in V$ belonging to distinct components of $\mathcal{Q}_W$, if $H_W$ contains a
   directed walk (`Relation.ReflTransGen`) from $s$ to $t$, then $\pi(s) < \pi(t)$. -/
theorem exists_isOptimalLOPT_component_structure {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) :
    ∃ π : RankingWithTies V,
      IsOptimalLOPT W π ∧
        (∀ (Y : (extendedMajorityGraph W).SCC), IsTieDominant W Y →
          ∀ s ∈ Y.carrier, ∀ t ∈ Y.carrier, π s = π t) ∧
        (∀ s t : V, (extendedMajorityGraph W).toSCC s ≠ (extendedMajorityGraph W).toSCC t →
          ReflTransGen (extendedMajorityGraph W).Adj s t → π s < π t) := by
  classical
  obtain ⟨π_star, hπ_star, hties_star⟩ := exists_isOptimalLOPT_ties_tieDominant W
  let : Fintype (extendedMajorityGraph W).SCC := Fintype.ofFinite (extendedMajorityGraph W).SCC
  obtain ⟨e, he⟩ :=
    (Digraph.isAcyclic_iff_exists_equiv_fin (D := (extendedMajorityGraph W).condensation)).mp
      (extendedMajorityGraph W).isAcyclic_condensation
  have he_lt : ∀ ⦃C₁ C₂ : (extendedMajorityGraph W).SCC⦄, C₁ < C₂ → e C₁ < e C₂ := by
    intro C₁ C₂ hlt
    have htr := (Digraph.transGen_condensation_iff_lt (D := extendedMajorityGraph W)).mpr hlt
    clear hlt
    induction htr with
    | single hadj => exact he hadj
    | tail _ hadj ih => exact ih.trans (he hadj)
  let f : V → ℕ := fun x ↦
    (e ((extendedMajorityGraph W).toSCC x)).1 * (Fintype.card V + 1) + π_star x
  have hf_lt : ∀ {x y : V}, f x < f y ↔
      e ((extendedMajorityGraph W).toSCC x) < e ((extendedMajorityGraph W).toSCC y) ∨
        ((extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y ∧
          π_star x < π_star y) := by
    intro x y
    dsimp only [f]
    rw [mul_add_rankWithTies_lt_iff π_star, Fin.lt_def, ← Fin.ext_iff, e.injective.eq_iff]
  have hf_eq : ∀ {x y : V}, f x = f y ↔
      (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y ∧
        π_star x = π_star y := by
    intro x y
    dsimp only [f]
    rw [mul_add_rankWithTies_eq_iff π_star, ← Fin.ext_iff, e.injective.eq_iff]
  let π : RankingWithTies V := RankingWithTies.ofScore f
  have hcond1 : ∀ (Y : (extendedMajorityGraph W).SCC), IsTieDominant W Y →
      ∀ s ∈ Y.carrier, ∀ t ∈ Y.carrier, π s = π t := by
    intro Y hY s hs t ht
    rw [RankingWithTies.ofScore_eq_iff, hf_eq]
    exact ⟨hs.trans ht.symm, hties_star Y hY s hs t ht⟩
  have hcond2 : ∀ s t : V, (extendedMajorityGraph W).toSCC s ≠ (extendedMajorityGraph W).toSCC t →
      ReflTransGen (extendedMajorityGraph W).Adj s t → π s < π t := by
    intro s t hne hpath
    rw [RankingWithTies.ofScore_lt_iff, hf_lt]
    exact .inl (he_lt (lt_of_le_of_ne (Digraph.toSCC_le_iff.mpr hpath) hne))
  have hobj_eq : loptObjective W π = loptObjective W π_star := by
    apply Finset.sum_congr rfl
    intro s hs
    induction s using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := mk_mem_unorderedPairs.mp hs
      change loptPairContrib W π x y = loptPairContrib W π_star x y
      by_cases hC : (extendedMajorityGraph W).toSCC x = (extendedMajorityGraph W).toSCC y
      · have hp1 : π.Prefers x y ↔ π_star.Prefers x y := by
          rw [RankingWithTies.ofScore_prefers_iff, hf_lt, RankingWithTies.prefers_iff]
          simp [hC]
        have hp2 : π.Prefers y x ↔ π_star.Prefers y x := by
          rw [RankingWithTies.ofScore_prefers_iff, hf_lt, RankingWithTies.prefers_iff]
          simp [hC.symm]
        have ht : π.Tied x y ↔ π_star.Tied x y := by
          rw [RankingWithTies.ofScore_tied_iff, hf_eq, RankingWithTies.tied_iff]
          simp [hC]
        rcases π.prefers_or_tied_or_prefers x y with h | h | h
        · rw [loptPairContrib_of_prefers W h, loptPairContrib_of_prefers W (hp1.mp h)]
        · rw [loptPairContrib_of_tied W h, loptPairContrib_of_tied W (ht.mp h)]
        · rw [loptPairContrib_of_prefers_rev W h, loptPairContrib_of_prefers_rev W (hp2.mp h)]
      · by_cases hB : (extendedMajorityGraph W).Adj x y ∨ (extendedMajorityGraph W).Adj y x
        · rcases hB with hadj | hadj
          · have hπ_lt : π.Prefers x y := hcond2 x y hC (.single hadj)
            have hπs_lt : π_star.Prefers x y := nscc_strict_of_isOptimalLOPT W hC hadj hπ_star
            rw [loptPairContrib_of_prefers W hπ_lt, loptPairContrib_of_prefers W hπs_lt]
          · have hπ_lt : π.Prefers y x := hcond2 y x (Ne.symm hC) (.single hadj)
            have hπs_lt : π_star.Prefers y x :=
              nscc_strict_of_isOptimalLOPT W (Ne.symm hC) hadj hπ_star
            rw [loptPairContrib_of_prefers_rev W hπ_lt,
              loptPairContrib_of_prefers_rev W hπs_lt]
        · obtain ⟨h1, h2⟩ := (not_adj_and_not_adj_iff W hxy).mp (not_or.mp hB)
          have hval : ∀ σ : RankingWithTies V, loptPairContrib W σ x y = W.wTie x y := by
            intro σ
            rcases σ.prefers_or_tied_or_prefers x y with h | h | h
            · rw [loptPairContrib_of_prefers W h, h1, h2]
            · rw [loptPairContrib_of_tied W h]
            · rw [loptPairContrib_of_prefers_rev W h, h2]
          rw [hval π, hval π_star]
  refine ⟨π, fun σ ↦ ?_, hcond1, hcond2⟩
  rw [hobj_eq]
  exact hπ_star σ

private lemma reflTransGen_of_isDirectedPathFromTo {V : Type*} {D : Digraph V}
    {P : List V} {s t : V} (hP : D.IsDirectedPathFromTo P s t) :
    ReflTransGen D.Adj s t := by
  have hne : P ≠ [] := hP.1.ne_nil
  have hhead : P.head hne = s := by simpa [List.head?_eq_some_head hne] using hP.2.1
  have hlast : P.getLast hne = t := by simpa [List.getLast?_eq_some_getLast hne] using hP.2.2
  have hchain : P.IsChain D.Adj := hP.1.isChain
  clear hP
  induction P generalizing s with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    simp only [List.head_cons] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      subst hlast
      exact .refl
    | cons b rest' =>
      rw [List.isChain_cons_cons] at hchain
      have hne' : b :: rest' ≠ [] := List.cons_ne_nil b rest'
      rw [List.getLast_cons hne'] at hlast
      exact .head hchain.1 (ih hne' rfl hlast hchain.2)

/-- Directed-path formulation of `exists_isOptimalLOPT_component_structure`:
for every instance $\texttt{LOPT}(W)$, there exists an optimal solution $\pi$ to $\texttt{LOPT}(W)$
tying all candidates within every tie-dominant component of $\mathcal{Q}_W$ and satisfying
$\pi(s) < \pi(t)$ whenever $s$ and $t$ belong to distinct components of $\mathcal{Q}_W$ and $H_W$
contains a directed path from $s$ to $t$. -/
theorem exists_isOptimalLOPT_component_structure_directedPath
    {V : Type*} [Fintype V] [DecidableEq V] (W : LOPTWeights V) :
    ∃ π : RankingWithTies V,
      IsOptimalLOPT W π ∧
        (∀ (Y : (extendedMajorityGraph W).SCC), IsTieDominant W Y →
          ∀ s ∈ Y.carrier, ∀ t ∈ Y.carrier, π s = π t) ∧
        (∀ s t : V, (extendedMajorityGraph W).toSCC s ≠ (extendedMajorityGraph W).toSCC t →
          (∃ P : List V, (extendedMajorityGraph W).IsDirectedPathFromTo P s t) → π s < π t) := by
  obtain ⟨π, hopt, h1, h2⟩ := exists_isOptimalLOPT_component_structure W
  exact ⟨π, hopt, h1, fun s t hne ⟨P, hP⟩ ↦ h2 s t hne (reflTransGen_of_isDirectedPathFromTo hP)⟩

/-! ### 4. Example 1, Table 1, and Figure 3 -/

/-- Strict preference weights $w^\succ_{xy}$ on `Fin 4` ($a = 0, b = 1, c = 2, d = 3$) for the
4-candidate two-component benchmark:
- $w^\succ_{01} = 1, w^\succ_{10} = 1$;
- $w^\succ_{02} = 3, w^\succ_{20} = 1$;
- $w^\succ_{03} = 3, w^\succ_{30} = 1$;
- $w^\succ_{12} = 3, w^\succ_{21} = 1$;
- $w^\succ_{13} = 3, w^\succ_{31} = 1$;
- $w^\succ_{23} = 2, w^\succ_{32} = 1$. -/
def ex1WStrict (x y : Fin 4) : ℝ :=
  if x = y then 0
  else if (x = 0 ∨ x = 1) ∧ (y = 2 ∨ y = 3) then 3
  else if x = 2 ∧ y = 3 then 2
  else 1

/-- Tie weights $w^\sim_{xy}$ on `Fin 4` ($a = 0, b = 1, c = 2, d = 3$) for the 4-candidate
two-component benchmark:
- $w^\sim_{01} = w^\sim_{10} = 3$;
- $w^\sim_{23} = w^\sim_{32} = 2$;
- $w^\sim_{xy} = 1$ for all inter-component pairs between $\{0, 1\}$ and $\{2, 3\}$. -/
def ex1WTie (x y : Fin 4) : ℝ :=
  if x = y then 0
  else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 3
  else if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 2
  else 1

theorem ex1WTie_symm (x y : Fin 4) : ex1WTie x y = ex1WTie y x := by
  fin_cases x <;> fin_cases y <;> rfl

/-- The 4-candidate `LOPTWeights (Fin 4)` benchmark instance with two tie-dominant components
$\{a, b\} = \{0, 1\}$ and $\{c, d\} = \{2, 3\}$. -/
def ex1Weights : LOPTWeights (Fin 4) where
  wStrict := ex1WStrict
  wTie := ex1WTie
  wTie_symm := ex1WTie_symm

/-- Exact arc characterization of the extended majority graph $H_W$ for `ex1Weights`:
$$B_W = \{(a, b), (b, a), (a, c), (a, d), (b, c), (b, d), (c, d), (d, c)\}.$$ -/
theorem ex1Weights_extendedMajorityGraph_adj (x y : Fin 4) :
    (extendedMajorityGraph ex1Weights).Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
        (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨
        (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨
        (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by
  rw [extendedMajorityGraph_adj, exactlyTwoAttainMax_def]
  fin_cases x <;> fin_cases y <;>
    simp [ex1Weights, ex1WStrict, ex1WTie]

/-- In $H_W$ for `ex1Weights`, no arc goes from $\{2, 3\}$ (`{c, d}`) to $\{0, 1\}$ (`{a, b}`). -/
theorem ex1Weights_not_adj_of_two_three_to_zero_one {x y : Fin 4}
    (hx : x = 2 ∨ x = 3) (hy : y = 0 ∨ y = 1) :
    ¬ (extendedMajorityGraph ex1Weights).Adj x y := by
  rw [ex1Weights_extendedMajorityGraph_adj]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private lemma ex1Weights_mem_two_three_of_reflTransGen {x y : Fin 4}
    (hx : x = 2 ∨ x = 3) (hxy : ReflTransGen (extendedMajorityGraph ex1Weights).Adj x y) :
    y = 2 ∨ y = 3 := by
  induction hxy with
  | refl => exact hx
  | @tail z w _ hzw ih =>
    rw [ex1Weights_extendedMajorityGraph_adj] at hzw
    rcases ih with rfl | rfl <;> omega

/-- Candidates `0` ($a$) and `1` ($b$) belong to the same strongly connected component of $H_W$. -/
theorem ex1Weights_toSCC_zero_eq_one :
    (extendedMajorityGraph ex1Weights).toSCC 0 =
      (extendedMajorityGraph ex1Weights).toSCC 1 := by
  have h01 : (extendedMajorityGraph ex1Weights).Adj 0 1 := by
    rw [ex1Weights_extendedMajorityGraph_adj]; decide
  have h10 : (extendedMajorityGraph ex1Weights).Adj 1 0 := by
    rw [ex1Weights_extendedMajorityGraph_adj]; decide
  exact Digraph.toSCC_eq_iff.mpr ⟨.single h01, .single h10⟩

/-- Candidates `2` ($c$) and `3` ($d$) belong to the same strongly connected component of $H_W$. -/
theorem ex1Weights_toSCC_two_eq_three :
    (extendedMajorityGraph ex1Weights).toSCC 2 =
      (extendedMajorityGraph ex1Weights).toSCC 3 := by
  have h23 : (extendedMajorityGraph ex1Weights).Adj 2 3 := by
    rw [ex1Weights_extendedMajorityGraph_adj]; decide
  have h32 : (extendedMajorityGraph ex1Weights).Adj 3 2 := by
    rw [ex1Weights_extendedMajorityGraph_adj]; decide
  exact Digraph.toSCC_eq_iff.mpr ⟨.single h23, .single h32⟩

/-- The strongly connected components of `0` ($a$) and `2` ($c$) in $H_W$ are distinct. -/
theorem ex1Weights_toSCC_zero_ne_two :
    (extendedMajorityGraph ex1Weights).toSCC 0 ≠
      (extendedMajorityGraph ex1Weights).toSCC 2 := by
  intro heq
  have h20 : ReflTransGen (extendedMajorityGraph ex1Weights).Adj 2 0 :=
    (Digraph.toSCC_eq_iff.mp heq).2
  have h0 : (0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3 :=
    ex1Weights_mem_two_three_of_reflTransGen (.inl rfl) h20
  revert h0; decide

/-- The carrier of the strongly connected component $V_1 = \mathrm{toSCC}(0)$ is
$\{a, b\} = \{0, 1\}$. -/
theorem ex1Weights_finset_toSCC_zero :
    ((extendedMajorityGraph ex1Weights).toSCC 0).finset = {0, 1} := by
  ext x
  simp only [Digraph.SCC.mem_finset, Finset.mem_insert, Finset.mem_singleton]
  fin_cases x
  · simp
  · simp [ex1Weights_toSCC_zero_eq_one.symm]
  · simp [ex1Weights_toSCC_zero_ne_two.symm]
  · have h30 : (extendedMajorityGraph ex1Weights).toSCC 3 ≠
        (extendedMajorityGraph ex1Weights).toSCC 0 := by
      rw [← ex1Weights_toSCC_two_eq_three]
      exact ex1Weights_toSCC_zero_ne_two.symm
    simp [h30]

/-- The carrier of the strongly connected component $V_2 = \mathrm{toSCC}(2)$ is
$\{c, d\} = \{2, 3\}$. -/
theorem ex1Weights_finset_toSCC_two :
    ((extendedMajorityGraph ex1Weights).toSCC 2).finset = {2, 3} := by
  ext x
  simp only [Digraph.SCC.mem_finset, Finset.mem_insert, Finset.mem_singleton]
  fin_cases x
  · simp [ex1Weights_toSCC_zero_ne_two]
  · have h12 : (extendedMajorityGraph ex1Weights).toSCC 1 ≠
        (extendedMajorityGraph ex1Weights).toSCC 2 := by
      rw [← ex1Weights_toSCC_zero_eq_one]
      exact ex1Weights_toSCC_zero_ne_two
    simp [h12]
  · simp
  · simp [ex1Weights_toSCC_two_eq_three.symm]

/-- The strongly connected component $V_1 = \{a, b\}$ of `ex1Weights` is tie-dominant. -/
theorem isTieDominant_ex1Weights_zero :
    IsTieDominant ex1Weights ((extendedMajorityGraph ex1Weights).toSCC 0) := by
  intro x hx y hy hxy
  have hx' : x = 0 ∨ x = 1 := by
    have hmem : x ∈ ({0, 1} : Finset (Fin 4)) :=
      ex1Weights_finset_toSCC_zero ▸ Digraph.SCC.mem_finset.mpr hx
    simpa using hmem
  have hy' : y = 0 ∨ y = 1 := by
    have hmem : y ∈ ({0, 1} : Finset (Fin 4)) :=
      ex1Weights_finset_toSCC_zero ▸ Digraph.SCC.mem_finset.mpr hy
    simpa using hmem
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
    first | contradiction | norm_num [ex1Weights, ex1WStrict, ex1WTie]

/-- The strongly connected component $V_2 = \{c, d\}$ of `ex1Weights` is tie-dominant. -/
theorem isTieDominant_ex1Weights_two :
    IsTieDominant ex1Weights ((extendedMajorityGraph ex1Weights).toSCC 2) := by
  intro x hx y hy hxy
  have hx' : x = 2 ∨ x = 3 := by
    have hmem : x ∈ ({2, 3} : Finset (Fin 4)) :=
      ex1Weights_finset_toSCC_two ▸ Digraph.SCC.mem_finset.mpr hx
    simpa using hmem
  have hy' : y = 2 ∨ y = 3 := by
    have hmem : y ∈ ({2, 3} : Finset (Fin 4)) :=
      ex1Weights_finset_toSCC_two ▸ Digraph.SCC.mem_finset.mpr hy
    simpa using hmem
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
    first | contradiction | norm_num [ex1Weights, ex1WStrict, ex1WTie]

/-- By the Non-strict Strong Condorcet Criterion (`nscc_strict_of_isOptimalLOPT`), every optimal
solution $\pi$ to $\texttt{LOPT}(\mathrm{ex1Weights})$ ranks every $x \in \{a, b\} = \{0, 1\}$
strictly above every $y \in \{c, d\} = \{2, 3\}$ ($\pi(x) < \pi(y)$). -/
theorem ex1Weights_optimal_ab_lt_cd {π : RankingWithTies (Fin 4)}
    (hπ : IsOptimalLOPT ex1Weights π) {x y : Fin 4}
    (hx : x = 0 ∨ x = 1) (hy : y = 2 ∨ y = 3) : π x < π y := by
  have hx_scc :
      (extendedMajorityGraph ex1Weights).toSCC x =
        (extendedMajorityGraph ex1Weights).toSCC 0 := by
    rcases hx with rfl | rfl
    · rfl
    · exact ex1Weights_toSCC_zero_eq_one.symm
  have hy_scc :
      (extendedMajorityGraph ex1Weights).toSCC y =
        (extendedMajorityGraph ex1Weights).toSCC 2 := by
    rcases hy with rfl | rfl
    · rfl
    · exact ex1Weights_toSCC_two_eq_three.symm
  have hcomp :
      (extendedMajorityGraph ex1Weights).toSCC x ≠
        (extendedMajorityGraph ex1Weights).toSCC y := by
    rw [hx_scc, hy_scc]
    exact ex1Weights_toSCC_zero_ne_two
  have hadj : (extendedMajorityGraph ex1Weights).Adj x y := by
    rw [ex1Weights_extendedMajorityGraph_adj]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  exact nscc_strict_of_isOptimalLOPT ex1Weights hcomp hadj hπ

/-- By the universal tie property (`tied_of_isOptimalLOPT_of_tie_strict`), every optimal solution
$\pi$ to $\texttt{LOPT}(\mathrm{ex1Weights})$ ties $a = 0$ and $b = 1$ ($\pi(0) = \pi(1)$). -/
theorem ex1Weights_optimal_a_eq_b {π : RankingWithTies (Fin 4)}
    (hπ : IsOptimalLOPT ex1Weights π) : π 0 = π 1 := by
  refine tied_of_isOptimalLOPT_of_tie_strict ex1Weights isTieDominant_ex1Weights_zero
    rfl ex1Weights_toSCC_zero_eq_one.symm (by decide) ?_ hπ
  norm_num [ex1Weights, ex1WStrict, ex1WTie]

/-- The ranking with ties $a \sim b \succ c \sim d$ (`![1, 1, 2, 2]`) on `Fin 4`. -/
def ex1RankingTied : RankingWithTies (Fin 4) :=
  RankingWithTies.ofScore ![1, 1, 2, 2]

/-- The ranking with ties $a \sim b \succ c \succ d$ (`![1, 1, 2, 3]`) on `Fin 4`. -/
def ex1RankingStrictCD : RankingWithTies (Fin 4) :=
  RankingWithTies.ofScore ![1, 1, 2, 3]

private lemma unorderedPairs_fin4 :
    unorderedPairs (Fin 4) =
      {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} := by
  decide

private lemma loptPairContrib_ofScore {V : Type*} [Fintype V]
    (W : LOPTWeights V) (f : V → ℕ) (x y : V) :
    loptPairContrib W (RankingWithTies.ofScore f) x y =
      if f x < f y then W.wStrict x y
      else if f y < f x then W.wStrict y x
      else W.wTie x y := by
  rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
  · have hp : (RankingWithTies.ofScore f).Prefers x y :=
      (RankingWithTies.ofScore_prefers_iff f).mpr hlt
    rw [loptPairContrib_of_prefers W hp, ite_eq_left hlt]
  · have ht : (RankingWithTies.ofScore f).Tied x y :=
      (RankingWithTies.ofScore_tied_iff f).mpr heq
    have h1 : ¬ f x < f y := by omega
    have h2 : ¬ f y < f x := by omega
    rw [loptPairContrib_of_tied W ht, ite_eq_right h1, ite_eq_right h2]
  · have hp : (RankingWithTies.ofScore f).Prefers y x :=
      (RankingWithTies.ofScore_prefers_iff f).mpr hgt
    have h1 : ¬ f x < f y := by omega
    rw [loptPairContrib_of_prefers_rev W hp, ite_eq_right h1, ite_eq_left hgt]

private lemma ex1Weights_loptPairContrib_le (σ : RankingWithTies (Fin 4)) {x y : Fin 4}
    (hxy : x ≠ y) :
    loptPairContrib ex1Weights σ x y ≤ loptPairContrib ex1Weights ex1RankingTied x y := by
  rw [ex1RankingTied, loptPairContrib_ofScore]
  rcases σ.prefers_or_tied_or_prefers x y with h | h | h
  · rw [loptPairContrib_of_prefers ex1Weights h]
    fin_cases x <;> fin_cases y <;>
      first | contradiction | (simp only [ex1Weights, ex1WStrict, ex1WTie]; norm_num)
  · rw [loptPairContrib_of_tied ex1Weights h]
    fin_cases x <;> fin_cases y <;>
      first | contradiction | (simp only [ex1Weights, ex1WStrict, ex1WTie]; norm_num)
  · rw [loptPairContrib_of_prefers_rev ex1Weights h]
    fin_cases x <;> fin_cases y <;>
      first | contradiction | (simp only [ex1Weights, ex1WStrict, ex1WTie]; norm_num)

private lemma ex1Weights_loptPairContrib_strictCD_eq (x y : Fin 4) :
    loptPairContrib ex1Weights ex1RankingStrictCD x y =
      loptPairContrib ex1Weights ex1RankingTied x y := by
  rw [ex1RankingStrictCD, ex1RankingTied, loptPairContrib_ofScore, loptPairContrib_ofScore]
  fin_cases x <;> fin_cases y <;>
    (simp only [ex1Weights, ex1WStrict, ex1WTie]; norm_num)

/-- The ranking $a \sim b \succ c \sim d$ (`ex1RankingTied`) attains objective value $17$ for
`ex1Weights`. -/
theorem loptObjective_ex1Weights_ex1RankingTied :
    loptObjective ex1Weights ex1RankingTied = 17 := by
  rw [loptObjective_def, unorderedPairs_fin4]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  change loptPairContrib ex1Weights ex1RankingTied 0 1 +
    (loptPairContrib ex1Weights ex1RankingTied 0 2 +
      (loptPairContrib ex1Weights ex1RankingTied 0 3 +
        (loptPairContrib ex1Weights ex1RankingTied 1 2 +
          (loptPairContrib ex1Weights ex1RankingTied 1 3 +
            loptPairContrib ex1Weights ex1RankingTied 2 3)))) = 17
  simp only [ex1RankingTied, loptPairContrib_ofScore, ex1Weights, ex1WStrict, ex1WTie]
  norm_num

/-- The ranking $a \sim b \succ c \succ d$ (`ex1RankingStrictCD`) attains objective value $17$ for
`ex1Weights`. -/
theorem loptObjective_ex1Weights_ex1RankingStrictCD :
    loptObjective ex1Weights ex1RankingStrictCD = 17 := by
  have heq : loptObjective ex1Weights ex1RankingStrictCD =
      loptObjective ex1Weights ex1RankingTied := by
    apply Finset.sum_congr rfl
    intro e _
    induction e using Sym2.ind with
    | _ x y => exact ex1Weights_loptPairContrib_strictCD_eq x y
  rw [heq, loptObjective_ex1Weights_ex1RankingTied]

/-- The ranking $a \sim b \succ c \sim d$ (`ex1RankingTied`) is optimal for
$\texttt{LOPT}(\mathrm{ex1Weights})$. -/
theorem isOptimalLOPT_ex1Weights_ex1RankingTied :
    IsOptimalLOPT ex1Weights ex1RankingTied := by
  intro σ
  apply Finset.sum_le_sum
  intro e he
  induction e using Sym2.ind with
  | _ x y => exact ex1Weights_loptPairContrib_le σ (mk_mem_unorderedPairs.mp he)

/-- The ranking $a \sim b \succ c \succ d$ (`ex1RankingStrictCD`) is optimal for
$\texttt{LOPT}(\mathrm{ex1Weights})$. -/
theorem isOptimalLOPT_ex1Weights_ex1RankingStrictCD :
    IsOptimalLOPT ex1Weights ex1RankingStrictCD := by
  intro σ
  rw [loptObjective_ex1Weights_ex1RankingStrictCD, ← loptObjective_ex1Weights_ex1RankingTied]
  exact isOptimalLOPT_ex1Weights_ex1RankingTied σ

end Papers.arxiv_2609_19593
