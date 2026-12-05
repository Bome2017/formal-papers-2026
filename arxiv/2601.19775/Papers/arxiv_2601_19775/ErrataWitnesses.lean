module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Basic
public import Papers.arxiv_2601_19775.MinimumFort
public import Papers.arxiv_2601_19775.GammaThreshold
public import PaperLib.Combinatorics.Grid.CylindricalStarClosure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formalized Errata Witnesses for `arXiv:2601.19775v1`

Collects the standard-Lean-axiom counterexample witnesses documenting minor discrepancies in the
source preprint (Section 2.2 cylindrical star-closure column bound, Section 3.1 marginal
observance monotonicity remark and cost telescoping formula, and Proposition 3.9 / Theorem 3.10
boundary case `γ_P(G) = 1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

section ErrataWitnesses

/-! #### Errata Witnesses -/

/-- **Erratum witness (Prop. 3.9 and Thm. 3.10 Case 3 at `n = 6`)**: on `case3Graph 1`
(`6` vertices), `minFortNumber = 3` and `γ_P = 1`, so the denominator `f + 3γ_P - 6` vanishes;
moreover, at `β = 1 / 4 < 1 / 3`, `{((0 : Fin 1), (0 : Fin 6))}` has cost `1 = γ_P` (not `< γ_P`),
and every minimum power dominating set is `(1 / 4)`-best. -/
theorem erratum_prop_3_9_case3Graph_one :
    Fintype.card (Fin 1 × Fin 6) = 6 ∧
    (case3Graph 1).minFortNumber = 3 ∧
    (case3Graph 1).powerDomNumber = 1 ∧
    ((case3Graph 1).minFortNumber : ℤ) +
      3 * ((case3Graph 1).powerDomNumber : ℤ) - 6 = 0 ∧
    pmuCost (case3Graph 1) {((0 : Fin 1), (0 : Fin 6))} (1 / 4) = 1 ∧
    ¬ pmuCost (case3Graph 1) {((0 : Fin 1), (0 : Fin 6))} (1 / 4) <
      ((case3Graph 1).powerDomNumber : ℝ) ∧
    ∀ S : Finset (Fin 1 × Fin 6), (case3Graph 1).IsPowerDominatingSet (S : Set _) →
      S.card = (case3Graph 1).powerDomNumber → IsBetaBest (case3Graph 1) (1 / 4) S := by
  have hcard6 : Fintype.card (Fin 1 × Fin 6) = 6 := by decide
  have hfort : (case3Graph 1).minFortNumber = 3 := case3Graph_minFortNumber le_rfl
  have hγ : (case3Graph 1).powerDomNumber = 1 := case3Graph_powerDomNumber 1
  have hden : ((case3Graph 1).minFortNumber : ℤ) +
      3 * ((case3Graph 1).powerDomNumber : ℤ) - 6 = 0 := by
    rw [hfort, hγ]; norm_num
  have hobs : ((case3Graph 1).powerDomClosure ({((0 : Fin 1), (0 : Fin 6))} :
      Set (Fin 1 × Fin 6))).ncard = 6 := by
    simpa using case3Graph_ncard_observed_singleton (k := 1) le_rfl
  have hcost : pmuCost (case3Graph 1) {((0 : Fin 1), (0 : Fin 6))} (1 / 4) = 1 := by
    rw [pmuCost_apply, Finset.card_singleton, Finset.coe_singleton, hobs, hcard6]
    norm_num
  refine ⟨hcard6, hfort, hγ, hden, hcost, ?_, fun S hS hcard ↦ ?_⟩
  · rw [hcost, hγ]; norm_num
  · refine isBetaBest_of_powerDomNumber_eq_one (case3Graph 1) hγ ?_ hS hcard
    rw [hcard6]; norm_num

/-- **Erratum witness (Prop. 3.9 on `cycleGraph 5`)**: `cycleGraph 5` has `minFortNumber = 3` and
`γ_P = 1`, so `f + 3γ_P - 6 = 0`; nevertheless `{0}` is `(1 / 5)`-best (with `1 / 5 < 1 / 3`). -/
theorem erratum_prop_3_9_cycleGraph_five :
    (cycleGraph 5).minFortNumber = 3 ∧
    (cycleGraph 5).powerDomNumber = 1 ∧
    ((cycleGraph 5).minFortNumber : ℤ) +
      3 * ((cycleGraph 5).powerDomNumber : ℤ) - 6 = 0 ∧
    IsBetaBest (cycleGraph 5) (1 / 5) {0} := by
  have hfort : (cycleGraph 5).minFortNumber = 3 := minFortNumber_cycleGraph_five
  have hγ : (cycleGraph 5).powerDomNumber = 1 := powerDomNumber_cycleGraph_five
  have hden : ((cycleGraph 5).minFortNumber : ℤ) +
      3 * ((cycleGraph 5).powerDomNumber : ℤ) - 6 = 0 := by
    rw [hfort, hγ]; norm_num
  refine ⟨hfort, hγ, hden, ?_⟩
  refine isBetaBest_of_powerDomNumber_eq_one (cycleGraph 5) hγ ?_ ?_ ?_
  · rw [Fintype.card_fin]; norm_num
  · simpa using isPowerDominatingSet_cycleGraph_five
  · rw [Finset.card_singleton, hγ]

/-- **Erratum witness (cylindrical star-closure column bound on `P_3 □ C_6`)**: re-exports
`SimpleGraph.not_cols_card_le_of_starClosure_pathGraph_three_cycleGraph_six`, showing that
`T = {(0, 0), (0, 2)} ⊆ cylinderEvenPart 3 3` has `T.ncard = 2 < 3` while its star closure in
`pathGraph 3 □ cycleGraph 6` occupies `3` columns. -/
theorem erratum_cylindrical_starClosure_cols_counterexample :
    let T : Set (Fin 3 × Fin 6) := {((0 : Fin 3), (0 : Fin 6)), (0, 2)}
    T ⊆ cylinderEvenPart 3 3 ∧ T.ncard = 2 ∧
      (Prod.snd '' (pathGraph 3 □ cycleGraph 6).starClosure T).ncard = 3 ∧
      ¬ (Prod.snd '' (pathGraph 3 □ cycleGraph 6).starClosure T).ncard ≤ T.ncard :=
  SimpleGraph.not_cols_card_le_of_starClosure_pathGraph_three_cycleGraph_six

/-- **Erratum witness (Section 3.1 `L1069` marginal observance monotonicity remark)**: contrary to
the remark that `MObs(G; k)` is strictly increasing in `k`, on `disjointK2 2` (`γ_P = 2`),
`marginalObs (disjointK2 2) 1 = 2` and `marginalObs (disjointK2 2) 2 = 2`, so
`¬ marginalObs (disjointK2 2) 1 < marginalObs (disjointK2 2) 2`. -/
theorem erratum_marginalObs_not_strictMono :
    (disjointK2 2).powerDomNumber = 2 ∧
    marginalObs (disjointK2 2) 1 = 2 ∧
    marginalObs (disjointK2 2) 2 = 2 ∧
    ¬ marginalObs (disjointK2 2) 1 < marginalObs (disjointK2 2) 2 := by
  have hγ : (disjointK2 2).powerDomNumber = 2 := disjointK2_powerDomNumber 2
  have hm1 : marginalObs (disjointK2 2) 1 = 2 := by
    rw [marginalObs_apply, disjointK2_powerDomMaxObs (by decide : 1 ≤ 2),
      disjointK2_powerDomMaxObs (by decide : 1 - 1 ≤ 2)]
  have hm2 : marginalObs (disjointK2 2) 2 = 2 := by
    rw [marginalObs_apply, disjointK2_powerDomMaxObs (by decide : 2 ≤ 2),
      disjointK2_powerDomMaxObs (by decide : 2 - 1 ≤ 2)]
  exact ⟨hγ, hm1, hm2, by omega⟩

/-- **Erratum witness (Section 3.1 `L1076–1077` cost telescoping formula)**: the paper displays
`C(G; k, β) = ∑ i ∈ Icc 1 k, MC(G; i, β)`, omitting `C(G; 0, β) = β * |V(G)|`. On
`pathGraph 2` at `k = 1` and `β = 1`, `C(P_2; 1, 1) = 1 ≠ -1 = MC(P_2; 1, 1)`. -/
theorem erratum_cost_telescoping_missing_zero_term :
    (0 : ℝ) ≤ 1 ∧ 1 ≤ (pathGraph 2).powerDomNumber ∧
      pmuCostSize (pathGraph 2) 1 1 = 1 ∧
      ∑ i ∈ Finset.Icc 1 1, marginalCost (pathGraph 2) i 1 = -1 ∧
      pmuCostSize (pathGraph 2) 1 1 ≠
        ∑ i ∈ Finset.Icc 1 1, marginalCost (pathGraph 2) i 1 := by
  have hγ : (pathGraph 2).powerDomNumber = 1 := powerDomNumber_pathGraph_two
  have hmax : (pathGraph 2).powerDomMaxObs 1 = 2 := by
    rw [powerDomMaxObs_eq_natCard_of_powerDomNumber_le _ hγ.le (by simp),
      Nat.card_fin]
  have hcost : pmuCostSize (pathGraph 2) 1 1 = 1 := by
    rw [pmuCostSize_apply, hmax, Nat.card_fin]; norm_num
  have hmobs : marginalObs (pathGraph 2) 1 = 2 := by
    rw [marginalObs_apply, Nat.sub_self, powerDomMaxObs_zero, Nat.sub_zero, hmax]
  have hsum : ∑ i ∈ Finset.Icc 1 1, marginalCost (pathGraph 2) i 1 = -1 := by
    rw [Finset.Icc_self, Finset.sum_singleton, marginalCost_apply, hmobs]
    norm_num
  refine ⟨by norm_num, hγ.ge, hcost, hsum, ?_⟩
  rw [hcost, hsum]
  norm_num

end ErrataWitnesses

end Papers.arxiv_2601_19775
