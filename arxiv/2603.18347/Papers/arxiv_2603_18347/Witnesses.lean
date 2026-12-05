module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanne Clelland, Kristopher Tapp, "Bonsai:
   A class of effective methods for independent sampling of graph partitions", arXiv:2603.18347,
   https://arxiv.org/abs/2603.18347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18347.AppendixAExample
public import Papers.arxiv_2603_18347.PathExample

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, non-degenerate finite graphs, population functions, selectors,
and district plans jointly inhabiting all hypotheses of every main theorem in
`Papers.arxiv_2603_18347`, confirming non-vacuity on intended-domain objects:

1. **Exact-balance witness on `K₄` (`k = 2`, unit populations, `P = {{0, 1}, {2, 3}}`)**:
   jointly instantiates `spanningTreeDistPMF_apply` (Section 2),
   `isCompletelyCuttable_iff_card_validExactCutEdges` (Section 3, line 88),
   `completeCutPMF_apply_eq` & `completeCutPMF_proportional` (Proposition 1),
   `bonsaiSingleCutTopProb_eq_bonsaiAllCutsProb` (Algorithm 1 = Algorithm 2, Section 4.1) with
   `uniformExactCutSelector`, and `bonsaiAllCutsProb_eq_splittingOrder_sum` (Proposition `P:P2`).
2. **Appendix A 4-district witness on `K₄` (`k = 4`, unit populations, `{{0}, {1}, {2}, {3}}`)**:
   jointly instantiates `appendixA_fourDistrict_stepProbs` and
   `appendixA_fourDistrict_edgeFactorization`, showing the quotient product evaluates to `6`.
3. **Imperfect-balance witness on `path20` (`k = 20`, non-uniform populations `9`/`11`,
   `ε = 1/10` and strict `ε = 1/5`)**: jointly instantiates
   `bonsaiImperfectTopProb_pos_of_isBalancedPlan` (Proposition `P:snow`),
   `bonsaiImperfectTopProb_pos_of_isStrictBalancedPlan`,
   `bonsaiImperfectTopProb_pos_isBalancedPlan`,
   and `unique_imperfectCutTriple_of_phi_one` (Section 4.2, line 400).

## Main definitions

* `Papers.arxiv_2603_18347.uniformExactCutSelector`

## Main results

* `Papers.arxiv_2603_18347.completelyCuttableTrees_nonempty_of_isExactPlan`
* `Papers.arxiv_2603_18347.witness_K4_exact`
* `Papers.arxiv_2603_18347.witness_K4_appendixA`
* `Papers.arxiv_2603_18347.witness_path20_imperfect`
-/

public section

namespace Papers.arxiv_2603_18347

open scoped ENNReal

section Witnesses

/-- Canonical uniform valid-cut-edge selector for Algorithm 2 (`alg:perfect-balance-2`). -/
noncomputable def uniformExactCutSelector {V : Type*} [DecidableEq V] (pop : V → ℝ) (I : ℝ) :
    ExactCutSelector V pop I where
  choose U T hne := Cslib.Probability.PMF.uniformOfFinset (validExactCutEdges pop I T) hne
  support_subset U T hne e he := by
    rwa [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at he

/-- Any connected graph admitting an exact-balance `k`-district plan (`k ≥ 1`, positive node
populations) has at least one completely cuttable spanning tree. -/
theorem completelyCuttableTrees_nonempty_of_isExactPlan {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {pop : V → ℝ} (hpop : ∀ v, 0 < pop v)
    {k : ℕ} (hk : 1 ≤ k) {P : Finset (Finset V)} (hP : IsExactPlan G pop k P) :
    (completelyCuttableTrees G pop k).Nonempty := by
  classical
  have hUconn : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
    rw [← liftToUniv_eq_induce]
    exact (liftToUnivIso G).connected_iff.mp hG
  have hqPos : 0 < quotientSpanningTreeCount G P hP.pairwiseDisjoint :=
    quotientSpanningTreeCount_pos hUconn hP.toIsConnectedPartition
  have hwPos : 0 < spanningTreeWeight G P := spanningTreeWeight_pos hP.toIsConnectedPartition
  have hcardPos :
      0 < ((completelyCuttableTrees G pop k).filter fun T ↦
        completeCutPartition pop k T = P).card := by
    rw [card_completelyCuttableTrees_inducing_plan hpop hk hP]
    exact Nat.mul_pos hqPos hwPos
  obtain ⟨T, hT⟩ := Finset.card_pos.mp hcardPos
  exact ⟨T, (Finset.mem_filter.mp hT).1⟩

private lemma k4_connected : (⊤ : SimpleGraph (Fin 4)).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable h

private lemma k4_induce_connected {S : Finset (Fin 4)} (hS : S.Nonempty) :
    ((⊤ : SimpleGraph (Fin 4)).induce (S : Set (Fin 4))).Connected := by
  have : Nonempty (S : Set (Fin 4)) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable (Subtype.coe_ne_coe.mpr h)

private lemma k4_unit_idealPop_2 : idealPop (fun _ : Fin 4 ↦ (1 : ℝ)) 2 = 2 := by
  have htot : regionPop (fun _ : Fin 4 ↦ (1 : ℝ)) (Finset.univ : Finset (Fin 4)) = 4 := by
    have hbi : (Finset.univ : Finset (Fin 4)).biUnion (fun v ↦ ({v} : Finset (Fin 4))) =
        Finset.univ := by ext v; simp
    have hdisj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
        (fun v ↦ ({v} : Finset (Fin 4))) :=
      fun _ _ _ _ h ↦ Finset.disjoint_singleton.mpr h
    calc
      regionPop (fun _ : Fin 4 ↦ (1 : ℝ)) Finset.univ
        = regionPop (fun _ : Fin 4 ↦ (1 : ℝ))
            ((Finset.univ : Finset (Fin 4)).biUnion fun v ↦ {v}) := by rw [hbi]
      _ = ∑ v ∈ (Finset.univ : Finset (Fin 4)),
            regionPop (fun _ : Fin 4 ↦ (1 : ℝ)) {v} := regionPop_biUnion _ _ _ hdisj
      _ = ∑ _v ∈ (Finset.univ : Finset (Fin 4)), (1 : ℝ) :=
            Finset.sum_congr rfl fun v _ ↦ regionPop_singleton _ v
      _ = 4 := by simp
  have hmul := mul_idealPop_eq_total (fun _ : Fin 4 ↦ (1 : ℝ)) (k := 2) (by omega)
  rw [htot] at hmul
  norm_num at hmul
  linarith

private lemma k4_unit_idealPop_4 : idealPop (fun _ : Fin 4 ↦ (1 : ℝ)) 4 = 1 := by
  have htot : regionPop (fun _ : Fin 4 ↦ (1 : ℝ)) (Finset.univ : Finset (Fin 4)) = 4 := by
    have hbi : (Finset.univ : Finset (Fin 4)).biUnion (fun v ↦ ({v} : Finset (Fin 4))) =
        Finset.univ := by ext v; simp
    have hdisj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
        (fun v ↦ ({v} : Finset (Fin 4))) :=
      fun _ _ _ _ h ↦ Finset.disjoint_singleton.mpr h
    calc
      regionPop (fun _ : Fin 4 ↦ (1 : ℝ)) Finset.univ
        = regionPop (fun _ : Fin 4 ↦ (1 : ℝ))
            ((Finset.univ : Finset (Fin 4)).biUnion fun v ↦ {v}) := by rw [hbi]
      _ = ∑ v ∈ (Finset.univ : Finset (Fin 4)),
            regionPop (fun _ : Fin 4 ↦ (1 : ℝ)) {v} := regionPop_biUnion _ _ _ hdisj
      _ = ∑ _v ∈ (Finset.univ : Finset (Fin 4)), (1 : ℝ) :=
            Finset.sum_congr rfl fun v _ ↦ regionPop_singleton _ v
      _ = 4 := by simp
  have hmul := mul_idealPop_eq_total (fun _ : Fin 4 ↦ (1 : ℝ)) (k := 4) (by omega)
  rw [htot] at hmul
  norm_num at hmul
  linarith

/-- **Witness 1 (Exact Balance on `K₄`, `k = 2`)**: the complete graph `K₄` with unit populations
and exact 2-district plan `P = {{0, 1}, {2, 3}}` jointly satisfies all hypotheses of:
- `spanningTreeDistPMF_apply` (Section 2),
- `isCompletelyCuttable_iff_card_validExactCutEdges` (Section 3, line 88),
- `completeCutPMF_apply_eq` and `completeCutPMF_proportional` (Proposition 1),
- `bonsaiSingleCutTopProb_eq_bonsaiAllCutsProb` (Algorithm 1 = Algorithm 2, Section 4.1), and
- `bonsaiAllCutsProb_eq_splittingOrder_sum` (Proposition `P:P2`, Appendix A). -/
theorem witness_K4_exact :
    let G : SimpleGraph (Fin 4) := ⊤
    let pop : Fin 4 → ℝ := fun _ ↦ 1
    let D₁ : Finset (Fin 4) := {0, 1}
    let D₂ : Finset (Fin 4) := {2, 3}
    let P : Finset (Finset (Fin 4)) := {D₁, D₂}
    ∃ (hP : IsExactPlan G pop 2 P)
      (hnePlans : (exactPlans G pop 2).Nonempty)
      (hneTrees : (completelyCuttableTrees G pop 2).Nonempty)
      (T : SimpleGraph (Fin 4)),
      SimpleGraph.IsSpanningTree G T ∧
      (validExactCutEdgesTop pop 2 T).card = 1 ∧
      completeCutPMF G pop 2 hneTrees P =
        ((quotientSpanningTreeCount G P hP.pairwiseDisjoint *
            ∏ D ∈ P, inducedSpanningTreeCount G D : ℕ) : ℝ≥0∞) /
          ((completelyCuttableTrees G pop 2).card : ℝ≥0∞) ∧
      spanningTreeDistPMF G pop 2 hnePlans P =
        (spanningTreeWeight G P : ℝ≥0∞) /
          ((∑ Q ∈ exactPlans G pop 2, spanningTreeWeight G Q : ℕ) : ℝ≥0∞) ∧
      bonsaiSingleCutTopProb (uniformExactCutSelector pop (idealPop pop 2)) G P =
        bonsaiAllCutsProb G pop (idealPop pop 2) Finset.univ P ∧
      bonsaiAllCutsProb G pop (idealPop pop 2) Finset.univ P =
        ((∏ D ∈ P, (inducedSpanningTreeCount G D : ℝ)) /
          (splittableSpanningTreeCount G pop (idealPop pop 2) Finset.univ : ℝ)) *
          ∑ F ∈ splittingOrders G P,
            (∏ A ∈ splitsOf F, (splitQuotientCount G A : ℝ)) *
              (∏ S ∈ nontrivialCollectionsOf F P,
                unsplittableOdds G pop (idealPop pop 2) (S.biUnion id)) := by
  intro G pop D₁ D₂ P
  have hpop : ∀ v : Fin 4, 0 < pop v := fun _ ↦ by norm_num [pop]
  have hP : IsExactPlan G pop 2 P := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by decide, ?_⟩
    · intro D hD
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl <;> simp [D₁, D₂]
    · intro A hA B hB hne
      simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact False.elim (hne rfl)
      · decide
      · decide
      · exact False.elim (hne rfl)
    · ext v; fin_cases v <;> simp [P, D₁, D₂]
    · intro D hD
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl
      · exact k4_induce_connected (by simp [D₁])
      · exact k4_induce_connected (by simp [D₂])
    · intro D hD
      rw [k4_unit_idealPop_2]
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl
      · have hdisj : Disjoint ({0} : Finset (Fin 4)) {1} := by decide
        have hEq : D₁ = {0} ∪ {1} := rfl
        rw [hEq, regionPop_union_of_disjoint pop hdisj, regionPop_singleton, regionPop_singleton]
        norm_num [pop]
      · have hdisj : Disjoint ({2} : Finset (Fin 4)) {3} := by decide
        have hEq : D₂ = {2} ∪ {3} := rfl
        rw [hEq, regionPop_union_of_disjoint pop hdisj, regionPop_singleton, regionPop_singleton]
        norm_num [pop]
  have hnePlans : (exactPlans G pop 2).Nonempty := ⟨P, mem_exactPlans.mpr hP⟩
  have hneTrees : (completelyCuttableTrees G pop 2).Nonempty :=
    completelyCuttableTrees_nonempty_of_isExactPlan k4_connected hpop (by omega) hP
  have ⟨T, hTmem⟩ := hneTrees
  have hTcc : IsCompletelyCuttable G pop 2 T := mem_completelyCuttableTrees.mp hTmem
  have hTspan : SimpleGraph.IsSpanningTree G T := hTcc.isSpanningTree
  have hTcard : (validExactCutEdgesTop pop 2 T).card = 1 :=
    (isCompletelyCuttable_iff_card_validExactCutEdges hpop (by omega) hTspan).mp hTcc
  refine ⟨hP, hnePlans, hneTrees, T, hTspan, hTcard,
    completeCutPMF_apply_eq hpop (by omega) hneTrees hP,
    spanningTreeDistPMF_apply hnePlans hP,
    bonsaiSingleCutTopProb_eq_bonsaiAllCutsProb k4_connected hpop (by omega) _ P,
    bonsaiAllCutsProb_eq_splittingOrder_sum k4_connected hpop (by omega) hP⟩

/-- **Witness 2 (Appendix A Four-District Worked Example on `K₄`, `k = 4`)**: `K₄` with four
singleton districts `{0}, {1}, {2}, {3}` jointly satisfies all hypotheses of
`appendixA_fourDistrict_stepProbs` and `appendixA_fourDistrict_edgeFactorization`, and the
inter-district quotient product equals `(1 + 1 + 1) * (1 + 1) * 1 = 6`. -/
theorem witness_K4_appendixA :
    let G : SimpleGraph (Fin 4) := ⊤
    let pop : Fin 4 → ℝ := fun _ ↦ 1
    let D₁ : Finset (Fin 4) := {0}
    let D₂ : Finset (Fin 4) := {1}
    let D₃ : Finset (Fin 4) := {2}
    let D₄ : Finset (Fin 4) := {3}
    let U123 : Finset (Fin 4) := ({D₁, D₂, D₃} : Finset (Finset (Fin 4))).biUnion id
    let U12 : Finset (Fin 4) := ({D₁, D₂} : Finset (Finset (Fin 4))).biUnion id
    let I := idealPop pop 4
    fourDistrictChain D₁ D₂ D₃ D₄ ∈ splittingOrders G {D₁, D₂, D₃, D₄} ∧
      bonsaiStepProb G pop I Finset.univ {U123, D₄} *
        bonsaiStepProb G pop I U123 {U12, D₃} *
        bonsaiStepProb G pop I U12 {D₁, D₂} =
        (((inducedSpanningTreeCount G D₁ : ℝ) * (inducedSpanningTreeCount G D₂ : ℝ) *
            (inducedSpanningTreeCount G D₃ : ℝ) * (inducedSpanningTreeCount G D₄ : ℝ)) /
          (splittableSpanningTreeCount G pop I Finset.univ : ℝ)) *
          ((splitQuotientCount G {{D₁, D₂, D₃}, {D₄}} : ℝ) *
            (splitQuotientCount G {{D₁, D₂}, {D₃}} : ℝ) *
            (splitQuotientCount G {{D₁}, {D₂}} : ℝ)) *
          (unsplittableOdds G pop I U123 * unsplittableOdds G pop I U12) ∧
      splitQuotientCount G {{D₁, D₂, D₃}, {D₄}} *
        splitQuotientCount G {{D₁, D₂}, {D₃}} *
        splitQuotientCount G {{D₁}, {D₂}} = 6 := by
  intro G pop D₁ D₂ D₃ D₄ U123 U12 I
  have hpop : ∀ v : Fin 4, 0 < pop v := fun _ ↦ by norm_num [pop]
  have hP : IsExactPlan G pop 4 {D₁, D₂, D₃, D₄} := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by decide, ?_⟩
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [D₁, D₂, D₃, D₄]
    · intro A hA B hB hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl
      all_goals first | exact False.elim (hne rfl) | decide
    · ext v; fin_cases v <;> simp [D₁, D₂, D₃, D₄]
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> exact k4_induce_connected (by simp [D₁, D₂, D₃, D₄])
    · intro D hD
      rw [k4_unit_idealPop_4]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [D₁, D₂, D₃, D₄, pop]
  have h123 : (G.induce
      ((({D₁, D₂, D₃} : Finset (Finset (Fin 4))).biUnion id : Finset (Fin 4)) :
        Set (Fin 4))).Connected :=
    k4_induce_connected ⟨0, by simp [D₁]⟩
  have h12 : (G.induce
      ((({D₁, D₂} : Finset (Finset (Fin 4))).biUnion id : Finset (Fin 4)) :
        Set (Fin 4))).Connected :=
    k4_induce_connected ⟨0, by simp [D₁]⟩
  have hsteps := appendixA_fourDistrict_stepProbs k4_connected hpop hP h123 h12
  have hfact := appendixA_fourDistrict_edgeFactorization (G := G)
    (D₁ := D₁) (D₂ := D₂) (D₃ := D₃) (D₄ := D₄)
    (by simp [D₁]) (by simp [D₂]) (by simp [D₃]) (by simp [D₄])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hinter : ∀ i j : Fin 4, i ≠ j → interEdgeCount G {i} {j} = 1 := by
    intro i j hij
    have hcard : (interEdges G {i} {j}).card = 1 := by
      have hEq : interEdges G {i} {j} = {s(i, j)} := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_interEdges, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨_, u, hu, v, hv, hEq⟩
            rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hEq
            exact Sym2.eq_iff.mp hEq
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hij, a, Finset.mem_singleton_self _, b, Finset.mem_singleton_self _, rfl⟩
            · exact ⟨hij.symm, b, Finset.mem_singleton_self _, a, Finset.mem_singleton_self _,
                Sym2.eq_swap⟩
      rw [hEq, Finset.card_singleton]
    rwa [interEdgeCount_eq_card]
  refine ⟨hsteps.1, hsteps.2, ?_⟩
  rw [hfact, hinter 0 3 (by decide), hinter 1 3 (by decide), hinter 2 3 (by decide),
    hinter 0 2 (by decide), hinter 1 2 (by decide), hinter 0 1 (by decide)]

/-- **Witness 3 (Imperfect Balance on `path20`, `k = 20`, Non-Uniform Populations `9`/`11`)**:
the 20-vertex path graph of Section 4.2 jointly satisfies all hypotheses of:
- `bonsaiImperfectTopProb_pos_of_isBalancedPlan` (**Proposition `P:snow`** at `ε = 1/10`),
- `bonsaiImperfectTopProb_pos_isBalancedPlan` (soundness of Algorithm 3),
- `bonsaiImperfectTopProb_pos_of_isStrictBalancedPlan` (strict Equation `E:popdev` form at
  `ε = 1/5`), and
- `unique_imperfectCutTriple_of_phi_one` (Section 4.2, line 400 uniqueness at `ε = 1/10 < 1/4`). -/
theorem witness_path20_imperfect :
    let sel := uniformImperfectCutSelector path20Pop (idealPop path20Pop 20) (1 / 10 : ℝ)
      (fun n ↦ (n : ℝ))
    let selStrict := uniformImperfectCutSelector path20Pop (idealPop path20Pop 20) (1 / 5 : ℝ)
      (fun n ↦ (n : ℝ))
    0 < bonsaiImperfectTopProb sel path20 path20SingletonPlan ∧
    IsBalancedPlan path20 path20Pop 20 (1 / 10 : ℝ) path20SingletonPlan ∧
    0 < bonsaiImperfectTopProb selStrict path20 path20SingletonPlan ∧
    (∀ t₁ t₂,
      IsValidImperfectCutTriple path20Pop 10 (1 / 10 : ℝ) (fun _ ↦ 1) path20Tree 20 t₁ →
      IsValidImperfectCutTriple path20Pop 10 (1 / 10 : ℝ) (fun _ ↦ 1) path20Tree 20 t₂ →
      t₁.edge = t₂.edge → t₁ = t₂) := by
  intro sel selStrict
  have hconn : path20.Connected := (SimpleGraph.isTree_pathGraph.mpr (by decide)).connected
  have hbal : IsBalancedPlan path20 path20Pop 20 (1 / 10 : ℝ) path20SingletonPlan :=
    (path20_unique_balancedPlan path20SingletonPlan).mpr rfl
  have hstrict : IsStrictBalancedPlan path20 path20Pop 20 (1 / 5 : ℝ) path20SingletonPlan := by
    refine ⟨hbal.toIsConnectedPartition, hbal.card_eq, fun D hD ↦ ?_⟩
    have hle := hbal.balanced D hD
    rw [path20_idealPop, abs_le] at hle
    rw [path20_idealPop]
    constructor <;> linarith
  have hpos : 0 < bonsaiImperfectTopProb sel path20 path20SingletonPlan :=
    bonsaiImperfectTopProb_pos_of_isBalancedPlan hconn path20Pop_pos (by omega) sel
      (uniformImperfectCutSelector_hasFullSupport _ _ _ _) hbal
  have hposStrict : 0 < bonsaiImperfectTopProb selStrict path20 path20SingletonPlan :=
    bonsaiImperfectTopProb_pos_of_isStrictBalancedPlan hconn path20Pop_pos (by omega) selStrict
      (uniformImperfectCutSelector_hasFullSupport _ _ _ _) hstrict
  have hsound := bonsaiImperfectTopProb_pos_isBalancedPlan path20Pop_pos (by omega)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) isToleranceMultiplier_id sel hpos
  have huniq := (unique_imperfectCutTriple_of_phi_one (pop := path20Pop) (I := 10)
    (ε := (1 / 10 : ℝ)) (T := path20Tree) (k := 20) (by norm_num) (by norm_num)).1
  exact ⟨hpos, hsound, hposStrict, huniq⟩

end Witnesses

end Papers.arxiv_2603_18347
