module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel J. K. Chin, Maximilian Schiffer,
   "Annealed Sinkhorn with Momentum: Certified Unregularized Optimal Transport in Linear
   Memory", arXiv:2609.33814 (v1), https://arxiv.org/abs/2609.33814. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33814.DualBdrs
public import Papers.arxiv_2609_33814.OverrelaxedBdrs
public import Papers.arxiv_2609_33814.PrimalDualCertificate

/-!
# Running-Best Primal--Dual Bounds, Certification Delay, and Barycentric Projection

This module formalizes the running-best primal upper and dual lower bound sequences, anytime
certified termination guarantees, oracle and certified stopping iterations, certification delay
(both real-valued and terminal-budget-capped in `ℝ≥0∞`), concrete trajectory instantiations for
Dual BDRS and Dual O-BDRS, and the barycentric projection formula with convex-set and convex-hull
invariance under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_33814.bestUpperBound`, `Papers.arxiv_2609_33814.bestLowerBound`,
  `Papers.arxiv_2609_33814.oracleGap`, `Papers.arxiv_2609_33814.certifiedGap`: running-best
  primal upper and dual lower bounds, monotonicity/antitonicity, weak-duality bracketing
  (`bestLowerBound_le_and_le_bestUpperBound`), gap decomposition (`certifiedGap_eq_oracleGap_add`),
  and anytime stopping soundness (`exists_plan_suboptimality_le_of_certifiedGap_le`).
- `Papers.arxiv_2609_33814.oracleStopIter`, `Papers.arxiv_2609_33814.certStopIter`,
  `Papers.arxiv_2609_33814.certDelay`, `Papers.arxiv_2609_33814.budgetCertDelay`: oracle and
  certified stopping iterations, ordering (`oracleStopIter_le_certStopIter`), certification delay
  lower bound (`one_le_certDelay`), and terminal-budget-capped extended-nonnegative-real delay
  (`budgetCertDelay_eq_top_of_not_cert`, `budgetCertDelay_eq_ofReal`, `one_le_budgetCertDelay`).
- `Papers.arxiv_2609_33814.dualBdrsLowerSeq`, `Papers.arxiv_2609_33814.dualBdrsUpperSeq`,
  `Papers.arxiv_2609_33814.dualObdrsLowerSeq`, `Papers.arxiv_2609_33814.dualObdrsUpperSeq`,
  `Papers.arxiv_2609_33814.dualBdrs_certifiedGap_stopping`,
  `Papers.arxiv_2609_33814.dualObdrs_certifiedGap_stopping`: concrete primal--dual bound
  trajectories and end-to-end anytime stopping and certification-delay guarantees for Dual BDRS
  and Dual O-BDRS.
- `Papers.arxiv_2609_33814.barycentricProjection`,
  `Papers.arxiv_2609_33814.barycentricProjection_eq_sum_div`,
  `Papers.arxiv_2609_33814.barycentricProjection_weights_nonneg_and_sum_eq_one`,
  `Papers.arxiv_2609_33814.barycentricProjection_mem_of_convex`,
  `Papers.arxiv_2609_33814.barycentricProjection_mem_convexHull`: barycentric projection of an
  implicit transport matrix onto target vectors and convex-set invariance.

## Source correspondence

- Paper: `arXiv:2609.33814v1`.
- `main_content.tex` (§4, ):
  anytime certified duality gap trajectories and certification-delay comparison between Dual BDRS
  and Dual O-BDRS.
- `appendices/app_experiments.tex`
  (, lines 215--312): `bestUpperBound`,
  `bestLowerBound`, `oracleGap`, `certifiedGap`, `oracleStopIter`, `certStopIter`, `certDelay`,
  `budgetCertDelay`, `one_le_certDelay`, `one_le_budgetCertDelay`,
  `dualBdrs_certifiedGap_stopping`, `dualObdrs_certifiedGap_stopping`.
- `appendices/app_experiments.tex`
  (, lines 345--350): `barycentricProjection`,
  `barycentricProjection_eq_sum_div`, `barycentricProjection_mem_of_convex`,
  `barycentricProjection_mem_convexHull`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_33814

open Matrix Set
open scoped BigOperators Matrix ENNReal

/-! ### 1. Running-best primal--dual bounds, stopping iterations, and certification delay -/

section RunningBoundsAndDelay

/-- Running best primal upper bound `U^{\mathrm{best}}_k = \min_{t ≤ k} U_t` up to step `k`. -/
def bestUpperBound (U : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one U
theorem bestUpperBound_def (U : ℕ → ℝ) (k : ℕ) :
    bestUpperBound U k = (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one U := by rfl
@[simp, grind =] theorem bestUpperBound_zero (U : ℕ → ℝ) :
    bestUpperBound U 0 = U 0 := by simp [bestUpperBound_def]

/-- Pointwise bound `bestUpperBound U k ≤ U t` for every `t ≤ k`. -/
theorem bestUpperBound_le_of_le (U : ℕ → ℝ) {t k : ℕ} (ht : t ≤ k) :
    bestUpperBound U k ≤ U t :=
  Finset.inf'_le U (Finset.mem_range_succ_iff.2 ht)

/-- Recursive update `U^{\mathrm{best}}_{k+1} = \min(U^{\mathrm{best}}_k, U_{k+1})`. -/
theorem bestUpperBound_succ (U : ℕ → ℝ) (k : ℕ) :
    bestUpperBound U (k + 1) = min (bestUpperBound U k) (U (k + 1)) := by
  refine le_antisymm ?_ ?_
  · exact le_min
      (Finset.le_inf' _ _ fun t ht ↦
        bestUpperBound_le_of_le U (Nat.le_succ_of_le (Finset.mem_range_succ_iff.1 ht)))
      (bestUpperBound_le_of_le U le_rfl)
  · refine Finset.le_inf' _ _ fun t ht ↦ ?_
    rcases Nat.of_le_succ (Finset.mem_range_succ_iff.1 ht) with htk | rfl
    · exact (min_le_left _ _).trans (bestUpperBound_le_of_le U htk)
    · exact min_le_right _ _

/-- Running best dual lower bound `L^{\mathrm{best}}_k = \max_{t ≤ k} L_t` up to step `k`. -/
def bestLowerBound (L : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one L
theorem bestLowerBound_def (L : ℕ → ℝ) (k : ℕ) :
    bestLowerBound L k = (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one L := by rfl
@[simp, grind =] theorem bestLowerBound_zero (L : ℕ → ℝ) :
    bestLowerBound L 0 = L 0 := by simp [bestLowerBound_def]

/-- Pointwise bound `L t ≤ bestLowerBound L k` for every `t ≤ k`. -/
theorem le_bestLowerBound_of_le (L : ℕ → ℝ) {t k : ℕ} (ht : t ≤ k) :
    L t ≤ bestLowerBound L k :=
  Finset.le_sup' L (Finset.mem_range_succ_iff.2 ht)

/-- Recursive update `L^{\mathrm{best}}_{k+1} = \max(L^{\mathrm{best}}_k, L_{k+1})`. -/
theorem bestLowerBound_succ (L : ℕ → ℝ) (k : ℕ) :
    bestLowerBound L (k + 1) = max (bestLowerBound L k) (L (k + 1)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun t ht ↦ ?_
    rcases Nat.of_le_succ (Finset.mem_range_succ_iff.1 ht) with htk | rfl
    · exact (le_bestLowerBound_of_le L htk).trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le
      (Finset.sup'_le _ _ fun t ht ↦
        le_bestLowerBound_of_le L (Nat.le_succ_of_le (Finset.mem_range_succ_iff.1 ht)))
      (le_bestLowerBound_of_le L le_rfl)

/-- Oracle optimality gap `E^{\mathrm{oracle}}_k = U^{\mathrm{best}}_k - p★` relative to `pStar`. -/
def oracleGap (U : ℕ → ℝ) (pStar : ℝ) (k : ℕ) : ℝ := bestUpperBound U k - pStar
theorem oracleGap_def (U : ℕ → ℝ) (pStar : ℝ) (k : ℕ) :
    oracleGap U pStar k = bestUpperBound U k - pStar := by rfl

/-- Observable certified duality gap `G^{\mathrm{cert}}_k = U^{\mathrm{best}}_k -
L^{\mathrm{best}}_k`. -/
def certifiedGap (U L : ℕ → ℝ) (k : ℕ) : ℝ := bestUpperBound U k - bestLowerBound L k
theorem certifiedGap_def (U L : ℕ → ℝ) (k : ℕ) :
    certifiedGap U L k = bestUpperBound U k - bestLowerBound L k := by rfl

/-- `bestUpperBound U` is antitone in the iteration index `k`. -/
theorem bestUpperBound_antitone (U : ℕ → ℝ) : Antitone (bestUpperBound U) := fun _ _ hk ↦
  Finset.le_inf' _ _ fun _ ht ↦
    bestUpperBound_le_of_le U ((Finset.mem_range_succ_iff.1 ht).trans hk)

/-- `bestLowerBound L` is monotone in the iteration index `k`. -/
theorem bestLowerBound_monotone (L : ℕ → ℝ) : Monotone (bestLowerBound L) := fun _ _ hk ↦
  Finset.sup'_le _ _ fun _ ht ↦
    le_bestLowerBound_of_le L ((Finset.mem_range_succ_iff.1 ht).trans hk)

/-- `oracleGap U pStar` is antitone in the iteration index `k`. -/
theorem oracleGap_antitone (U : ℕ → ℝ) (pStar : ℝ) : Antitone (oracleGap U pStar) := fun _ _ hk ↦
  sub_le_sub_right (bestUpperBound_antitone U hk) pStar

/-- `certifiedGap U L` is antitone in the iteration index `k`. -/
theorem certifiedGap_antitone (U L : ℕ → ℝ) : Antitone (certifiedGap U L) := fun _ _ hk ↦
  sub_le_sub (bestUpperBound_antitone U hk) (bestLowerBound_monotone L hk)

/-- Running weak-duality bracketing `L^{\mathrm{best}}_k ≤ p★ ≤ U^{\mathrm{best}}_k` whenever all
bounds up to step `k` satisfy `L_t ≤ p★ ≤ U_t`. -/
theorem bestLowerBound_le_and_le_bestUpperBound {U L : ℕ → ℝ} {pStar : ℝ} {k : ℕ}
    (hL : ∀ t ≤ k, L t ≤ pStar) (hU : ∀ t ≤ k, pStar ≤ U t) :
    bestLowerBound L k ≤ pStar ∧ pStar ≤ bestUpperBound U k :=
  ⟨Finset.sup'_le _ _ fun t ht ↦ hL t (Finset.mem_range_succ_iff.1 ht),
    Finset.le_inf' _ _ fun t ht ↦ hU t (Finset.mem_range_succ_iff.1 ht)⟩

/-- Decomposition `G^{\mathrm{cert}}_k = E^{\mathrm{oracle}}_k + (p★ - L^{\mathrm{best}}_k)` of
the certified duality gap into the oracle gap plus dual suboptimality. -/
theorem certifiedGap_eq_oracleGap_add (U L : ℕ → ℝ) (pStar : ℝ) (k : ℕ) :
    certifiedGap U L k = oracleGap U pStar k + (pStar - bestLowerBound L k) := by
  rw [certifiedGap_def, oracleGap_def]; ring

private theorem oracleGap_le_certifiedGap_of_lower (U : ℕ → ℝ) {L : ℕ → ℝ} {pStar : ℝ} {k : ℕ}
    (hL : ∀ t ≤ k, L t ≤ pStar) :
    oracleGap U pStar k ≤ certifiedGap U L k := by
  have hLb : bestLowerBound L k ≤ pStar :=
    Finset.sup'_le _ _ fun t ht ↦ hL t (Finset.mem_range_succ_iff.1 ht)
  linarith [certifiedGap_eq_oracleGap_add U L pStar k]

/-- For valid primal and dual bounds `L_t ≤ p★ ≤ U_t` (`t ≤ k`), the oracle gap is nonnegative
and bounded above by the certified duality gap: `0 ≤ E^{\mathrm{oracle}}_k ≤ G^{\mathrm{cert}}_k`.
-/
theorem oracleGap_le_certifiedGap {U L : ℕ → ℝ} {pStar : ℝ} {k : ℕ}
    (hL : ∀ t ≤ k, L t ≤ pStar) (hU : ∀ t ≤ k, pStar ≤ U t) :
    0 ≤ oracleGap U pStar k ∧ oracleGap U pStar k ≤ certifiedGap U L k := by
  obtain ⟨_, hUb⟩ := bestLowerBound_le_and_le_bestUpperBound hL hU
  rw [oracleGap_def]
  exact ⟨sub_nonneg.2 hUb, by rw [← oracleGap_def]; exact oracleGap_le_certifiedGap_of_lower U hL⟩

/-- Anytime stopping soundness: if all lower bounds up to `k` satisfy `L_t ≤ p★` and
`certifiedGap U L k ≤ τ`, then `oracleGap U pStar k ≤ τ`. -/
theorem oracleGap_le_of_certifiedGap_le {U L : ℕ → ℝ} {pStar τ : ℝ} {k : ℕ}
    (hL : ∀ t ≤ k, L t ≤ pStar) (hgap : certifiedGap U L k ≤ τ) :
    oracleGap U pStar k ≤ τ :=
  (oracleGap_le_certifiedGap_of_lower U hL).trans hgap

/-- Attainment of the running best upper bound on a sequence of feasible plans: if `Zseq t` lies
in `transportPolytope r c` with cost at most `U t` for every `t ≤ k`, then some `tStar ≤ k`
satisfies `Zseq tStar ∈ transportPolytope r c` and `⟨C, Zseq tStar⟩ ≤ bestUpperBound U k`. -/
theorem exists_plan_cost_le_bestUpperBound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {Zseq : ℕ → Matrix ι κ ℝ} {U : ℕ → ℝ} {k : ℕ}
    (hmem : ∀ t ≤ k, Zseq t ∈ transportPolytope r c)
    (hcost : ∀ t ≤ k, C.unregularizedTransportCost (Zseq t) ≤ U t) :
    ∃ tStar ≤ k, Zseq tStar ∈ transportPolytope r c ∧
      C.unregularizedTransportCost (Zseq tStar) ≤ bestUpperBound U k := by
  obtain ⟨tStar, ht_mem, ht_eq⟩ :=
    Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one U
  have ht_le : tStar ≤ k := Finset.mem_range_succ_iff.1 ht_mem
  refine ⟨tStar, ht_le, hmem tStar ht_le, ?_⟩
  rw [bestUpperBound_def, ht_eq]
  exact hcost tStar ht_le

/-- Certified termination guarantee for feasible plan sequences: whenever `Zseq t` lies in
`transportPolytope r c` with `⟨C, Zseq t⟩ ≤ U t` and `L t ≤ p★` for `t ≤ k`, the stopping
condition `certifiedGap U L k ≤ τ` guarantees a feasible iterate `Zseq tStar` (`tStar ≤ k`) within
additive tolerance `τ` of `C.unregularizedTransportValue r c`. -/
theorem exists_plan_suboptimality_le_of_certifiedGap_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {Zseq : ℕ → Matrix ι κ ℝ} {U L : ℕ → ℝ}
    {τ : ℝ} {k : ℕ}
    (hmem : ∀ t ≤ k, Zseq t ∈ transportPolytope r c)
    (hcost : ∀ t ≤ k, C.unregularizedTransportCost (Zseq t) ≤ U t)
    (hL : ∀ t ≤ k, L t ≤ C.unregularizedTransportValue r c)
    (hgap : certifiedGap U L k ≤ τ) :
    ∃ tStar ≤ k, Zseq tStar ∈ transportPolytope r c ∧
      0 ≤ C.unregularizedTransportCost (Zseq tStar) - C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost (Zseq tStar) - C.unregularizedTransportValue r c ≤ τ := by
  obtain ⟨tStar, ht_le, ht_mem, ht_cost⟩ := exists_plan_cost_le_bestUpperBound C hmem hcost
  have hp_le : C.unregularizedTransportValue r c ≤ C.unregularizedTransportCost (Zseq tStar) :=
    C.unregularizedTransportValue_le_unregularizedTransportCost ht_mem
  have horacle : oracleGap U (C.unregularizedTransportValue r c) k ≤ τ :=
    oracleGap_le_of_certifiedGap_le hL hgap
  rw [oracleGap_def] at horacle
  exact ⟨tStar, ht_le, ht_mem, sub_nonneg.2 hp_le, by linarith⟩

/-- Oracle stopping iteration `k^{\mathrm{oracle}}(τ) = \min \{k : E^{\mathrm{oracle}}_k ≤ τ\}`. -/
def oracleStopIter (U : ℕ → ℝ) (pStar τ : ℝ) : ℕ := sInf {k : ℕ | oracleGap U pStar k ≤ τ}
theorem oracleStopIter_def (U : ℕ → ℝ) (pStar τ : ℝ) :
    oracleStopIter U pStar τ = sInf {k : ℕ | oracleGap U pStar k ≤ τ} := by rfl

/-- Certified stopping iteration `k^{\mathrm{cert}}(τ) = \min \{k : G^{\mathrm{cert}}_k ≤ τ\}`. -/
def certStopIter (U L : ℕ → ℝ) (τ : ℝ) : ℕ := sInf {k : ℕ | certifiedGap U L k ≤ τ}
theorem certStopIter_def (U L : ℕ → ℝ) (τ : ℝ) :
    certStopIter U L τ = sInf {k : ℕ | certifiedGap U L k ≤ τ} := by rfl

/-- Certification delay ratio `D(τ) = k^{\mathrm{cert}}(τ) / k^{\mathrm{oracle}}(τ)`. -/
def certDelay (U L : ℕ → ℝ) (pStar τ : ℝ) : ℝ :=
  (certStopIter U L τ : ℝ) / (oracleStopIter U pStar τ : ℝ)
theorem certDelay_def (U L : ℕ → ℝ) (pStar τ : ℝ) :
    certDelay U L pStar τ = (certStopIter U L τ : ℝ) / (oracleStopIter U pStar τ : ℝ) := by rfl

/-- Whenever all lower bounds satisfy `L_t ≤ p★` and the certified gap reaches tolerance `τ` at
some iteration, the oracle gap also reaches tolerance `τ`. -/
theorem exists_oracleGap_le_of_certifiedGap_le {U L : ℕ → ℝ} {pStar τ : ℝ}
    (hL : ∀ t, L t ≤ pStar) (hcert : ∃ k, certifiedGap U L k ≤ τ) :
    ∃ k, oracleGap U pStar k ≤ τ := by
  obtain ⟨k, hk⟩ := hcert
  exact ⟨k, oracleGap_le_of_certifiedGap_le (fun t _ ↦ hL t) hk⟩

/-- When the oracle stopping set is nonempty, `oracleStopIter` attains `oracleGap ≤ τ`. -/
theorem oracleGap_oracleStopIter_le {U : ℕ → ℝ} {pStar τ : ℝ}
    (horacle : ∃ k, oracleGap U pStar k ≤ τ) :
    oracleGap U pStar (oracleStopIter U pStar τ) ≤ τ := by
  rw [oracleStopIter_def]
  exact Nat.sInf_mem (s := {k : ℕ | oracleGap U pStar k ≤ τ}) horacle

/-- Minimality of `oracleStopIter`: any `k` with `oracleGap U pStar k ≤ τ` satisfies
`oracleStopIter U pStar τ ≤ k`. -/
theorem oracleStopIter_le_of_oracleGap_le {U : ℕ → ℝ} {pStar τ : ℝ} {k : ℕ}
    (hk : oracleGap U pStar k ≤ τ) :
    oracleStopIter U pStar τ ≤ k := by
  rw [oracleStopIter_def]
  exact Nat.sInf_le (s := {k' : ℕ | oracleGap U pStar k' ≤ τ}) hk

/-- When the certified stopping set is nonempty, `certStopIter` attains `certifiedGap ≤ τ`. -/
theorem certifiedGap_certStopIter_le {U L : ℕ → ℝ} {τ : ℝ}
    (hcert : ∃ k, certifiedGap U L k ≤ τ) :
    certifiedGap U L (certStopIter U L τ) ≤ τ := by
  rw [certStopIter_def]
  exact Nat.sInf_mem (s := {k : ℕ | certifiedGap U L k ≤ τ}) hcert

/-- Minimality of `certStopIter`: any `k` with `certifiedGap U L k ≤ τ` satisfies
`certStopIter U L τ ≤ k`. -/
theorem certStopIter_le_of_certifiedGap_le {U L : ℕ → ℝ} {τ : ℝ} {k : ℕ}
    (hk : certifiedGap U L k ≤ τ) :
    certStopIter U L τ ≤ k := by
  rw [certStopIter_def]
  exact Nat.sInf_le (s := {k' : ℕ | certifiedGap U L k' ≤ τ}) hk

/-- Conservatism of certified termination: when `L_t ≤ p★` for all `t` and the certified stopping
condition `certifiedGap U L k ≤ τ` is eventually met, we have
`oracleStopIter U pStar τ ≤ certStopIter U L τ`. -/
theorem oracleStopIter_le_certStopIter {U L : ℕ → ℝ} {pStar τ : ℝ}
    (hL : ∀ t, L t ≤ pStar) (hcert : ∃ k, certifiedGap U L k ≤ τ) :
    oracleStopIter U pStar τ ≤ certStopIter U L τ :=
  oracleStopIter_le_of_oracleGap_le
    (oracleGap_le_of_certifiedGap_le (fun t _ ↦ hL t) (certifiedGap_certStopIter_le hcert))

/-- Lower bound `1 ≤ D(τ)` on the certification delay `certDelay` when `L_t ≤ p★` for all `t`,
certification occurs (`∃ k, certifiedGap U L k ≤ τ`), and `0 < oracleStopIter U pStar τ`. -/
theorem one_le_certDelay {U L : ℕ → ℝ} {pStar τ : ℝ}
    (hL : ∀ t, L t ≤ pStar) (hcert : ∃ k, certifiedGap U L k ≤ τ)
    (hpos : 0 < oracleStopIter U pStar τ) :
    1 ≤ certDelay U L pStar τ := by
  rw [certDelay_def, one_le_div (Nat.cast_pos.2 hpos)]
  exact Nat.cast_le.2 (oracleStopIter_le_certStopIter hL hcert)

/-- Terminal-budget-capped extended-real certification delay `D(τ) ∈ [0, ∞]`, taking the value `∞`
whenever the certified duality gap does not reach tolerance `τ` within `budget` iterations. -/
def budgetCertDelay (U L : ℕ → ℝ) (pStar τ : ℝ) (budget : ℕ) : ℝ≥0∞ := by
  classical
  exact if ∃ k ≤ budget, certifiedGap U L k ≤ τ then ENNReal.ofReal (certDelay U L pStar τ) else ∞
theorem budgetCertDelay_def (U L : ℕ → ℝ) (pStar τ : ℝ) (budget : ℕ) :
    budgetCertDelay U L pStar τ budget =
      (by
        classical
        exact if ∃ k ≤ budget, certifiedGap U L k ≤ τ then
          ENNReal.ofReal (certDelay U L pStar τ)
        else ∞) := by rfl

/-- When the certified gap fails to reach tolerance `τ` within `budget` iterations, the
budget-capped certification delay equals `∞`. -/
theorem budgetCertDelay_eq_top_of_not_cert {U L : ℕ → ℝ} {pStar τ : ℝ} {budget : ℕ}
    (hnot : ¬ ∃ k ≤ budget, certifiedGap U L k ≤ τ) :
    budgetCertDelay U L pStar τ budget = ∞ := by
  classical
  rw [budgetCertDelay_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)

/-- When the certified gap reaches tolerance `τ` at some iteration `k ≤ budget`, the budget-capped
certification delay equals `ENNReal.ofReal (certDelay U L pStar τ)`. -/
theorem budgetCertDelay_eq_ofReal {U L : ℕ → ℝ} {pStar τ : ℝ} {budget : ℕ}
    (hcert : ∃ k ≤ budget, certifiedGap U L k ≤ τ) :
    budgetCertDelay U L pStar τ budget = ENNReal.ofReal (certDelay U L pStar τ) := by
  classical
  rw [budgetCertDelay_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hcert)

/-- Unconditional lower bound `1 ≤ budgetCertDelay U L pStar τ budget` in `ℝ≥0∞` whenever all dual
lower bounds satisfy `L_t ≤ p★` and `0 < oracleStopIter U pStar τ`, covering both certified runs
within `budget` and uncertified runs capped at `∞`. -/
theorem one_le_budgetCertDelay {U L : ℕ → ℝ} {pStar τ : ℝ} {budget : ℕ}
    (hL : ∀ t, L t ≤ pStar) (hpos : 0 < oracleStopIter U pStar τ) :
    (1 : ℝ≥0∞) ≤ budgetCertDelay U L pStar τ budget := by
  by_cases hcert : ∃ k ≤ budget, certifiedGap U L k ≤ τ
  · rw [budgetCertDelay_eq_ofReal hcert, ENNReal.one_le_ofReal]
    rcases hcert with ⟨k, _, hk⟩
    exact one_le_certDelay hL ⟨k, hk⟩ hpos
  · rw [budgetCertDelay_eq_top_of_not_cert hcert]
    exact le_top

end RunningBoundsAndDelay

/-! ### 2. Concrete trajectory instantiation on Dual BDRS and Dual O-BDRS -/

section ConcreteTrajectories
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Dual BDRS certificate lower-bound trajectory at step `t` and temperature `invLinearTemp η t`. -/
def dualBdrsLowerSeq (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (t : ℕ) : ℝ :=
  certLowerBound r c (dualBdrsA C r c η t) (dualBdrsB C r c η t) (invLinearTemp η t)
theorem dualBdrsLowerSeq_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) :
    dualBdrsLowerSeq C r c η =
      fun t ↦ certLowerBound r c (dualBdrsA C r c η t) (dualBdrsB C r c η t)
        (invLinearTemp η t) := by rfl
@[simp, grind =] theorem dualBdrsLowerSeq_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η : ℝ) (t : ℕ) :
    dualBdrsLowerSeq C r c η t =
      certLowerBound r c (dualBdrsA C r c η t) (dualBdrsB C r c η t) (invLinearTemp η t) := by rfl

/-- Dual BDRS certificate upper-bound trajectory at step `t` with cost oscillation bound `Ω`. -/
def dualBdrsUpperSeq (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η Ω : ℝ) (t : ℕ) : ℝ :=
  certUpperBound C c (dualBdrsA C r c η t) (dualBdrsB C r c η t) (dualBdrsT C r c η t)
    (invLinearTemp η t) Ω
theorem dualBdrsUpperSeq_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η Ω : ℝ) :
    dualBdrsUpperSeq C r c η Ω =
      fun t ↦ certUpperBound C c (dualBdrsA C r c η t) (dualBdrsB C r c η t)
        (dualBdrsT C r c η t) (invLinearTemp η t) Ω := by rfl
@[simp, grind =] theorem dualBdrsUpperSeq_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η Ω : ℝ) (t : ℕ) :
    dualBdrsUpperSeq C r c η Ω t =
      certUpperBound C c (dualBdrsA C r c η t) (dualBdrsB C r c η t) (dualBdrsT C r c η t)
        (invLinearTemp η t) Ω := by rfl

/-- Dual O-BDRS certificate lower-bound trajectory at step `t` and `overrelaxedTemp η lam t`. -/
def dualObdrsLowerSeq (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η lam : ℝ) (t : ℕ) : ℝ :=
  certLowerBound r c (dualObdrsAlphaHat C r c η lam t) (dualObdrsBetaHat C r c η lam t)
    (overrelaxedTemp η lam t)
theorem dualObdrsLowerSeq_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η lam : ℝ) :
    dualObdrsLowerSeq C r c η lam =
      fun t ↦ certLowerBound r c (dualObdrsAlphaHat C r c η lam t)
        (dualObdrsBetaHat C r c η lam t) (overrelaxedTemp η lam t) := by rfl
@[simp, grind =] theorem dualObdrsLowerSeq_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η lam : ℝ) (t : ℕ) :
    dualObdrsLowerSeq C r c η lam t =
      certLowerBound r c (dualObdrsAlphaHat C r c η lam t) (dualObdrsBetaHat C r c η lam t)
        (overrelaxedTemp η lam t) := by rfl

/-- Dual O-BDRS certificate upper-bound trajectory at step `t` with cost oscillation bound `Ω`. -/
def dualObdrsUpperSeq (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η lam Ω : ℝ) (t : ℕ) : ℝ :=
  certUpperBound C c (dualObdrsAlphaHat C r c η lam t) (dualObdrsBetaHat C r c η lam t)
    (dualObdrsBetaTilde C r c η lam t) (overrelaxedTemp η lam t) Ω
theorem dualObdrsUpperSeq_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (η lam Ω : ℝ) :
    dualObdrsUpperSeq C r c η lam Ω =
      fun t ↦ certUpperBound C c (dualObdrsAlphaHat C r c η lam t)
        (dualObdrsBetaHat C r c η lam t) (dualObdrsBetaTilde C r c η lam t)
        (overrelaxedTemp η lam t) Ω := by rfl
@[simp, grind =] theorem dualObdrsUpperSeq_apply (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (η lam Ω : ℝ) (t : ℕ) :
    dualObdrsUpperSeq C r c η lam Ω t =
      certUpperBound C c (dualObdrsAlphaHat C r c η lam t) (dualObdrsBetaHat C r c η lam t)
        (dualObdrsBetaTilde C r c η lam t) (overrelaxedTemp η lam t) Ω := by rfl

variable [Nonempty ι] [Nonempty κ]

private theorem dualBdrs_step_cert (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {η Ω : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1) (hc_mass : ∑ j, c j = 1)
    (hη : 0 < η) (hΩ : C.osc ≤ Ω) (t : ℕ) :
    certRepairedPlan C c (dualBdrsA C r c η t) (dualBdrsT C r c η t) (invLinearTemp η t) ∈
        transportPolytope r c ∧
      dualBdrsLowerSeq C r c η t ≤ C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost
          (certRepairedPlan C c (dualBdrsA C r c η t) (dualBdrsT C r c η t)
            (invLinearTemp η t)) ≤
        dualBdrsUpperSeq C r c η Ω t := by
  have hker := gibbsKernel_hadamardPow_succ_eq_invLinearTemp C hη t
  have hA : ∀ i, dualBdrsA C r c η t i =
      r i / ∑ j, gibbsKernel C (invLinearTemp η t) i j * dualBdrsT C r c η t j := fun i ↦ by
    rw [dualBdrsA_apply, hker]
  have hB : ∀ j, dualBdrsB C r c η t j =
      c j / ∑ i, gibbsKernel C (invLinearTemp η t) i j * dualBdrsA C r c η t i := fun j ↦ by
    rw [dualBdrsB_apply, hker]
  obtain ⟨_, hmem, hL, _, hU, _, _⟩ := primalDualCertificate C hr hc hr_mass hc_mass
    (dualBdrsT_pos C hr hc η t) (invLinearTemp_pos hη t) hA hB hΩ
  exact ⟨hmem, hL, hU⟩

private theorem dualObdrsState_pos (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (η lam : ℝ) :
    ∀ t, (∀ i, 0 < dualObdrsAlphaPrev C r c η lam t i) ∧
      (∀ j, 0 < dualObdrsBetaPrev C r c η lam t j) ∧
      (∀ j, 0 < dualObdrsBetaPrev2 C r c η lam t j)
  | 0 => by simp
  | t + 1 => by
    obtain ⟨haP, hbP, hbP2⟩ := dualObdrsState_pos C hr hc η lam t
    have hbT : ∀ j, 0 < dualObdrsBetaTilde C r c η lam t j := fun j ↦ by
      rw [dualObdrsBetaTilde_apply]; exact obdrsExtrap_pos lam hbP hbP2 j
    have haHat : ∀ i, 0 < dualObdrsAlphaHat C r c η lam t i := fun i ↦ by
      rw [dualObdrsAlphaHat_eq_sinkhornUpdate]
      exact sinkhornUpdate_pos (obdrsKernel_pos C η lam t) hr hbT i
    have hbHat : ∀ j, 0 < dualObdrsBetaHat C r c η lam t j := fun j ↦ by
      rw [dualObdrsBetaHat_eq_sinkhornUpdate]
      exact sinkhornUpdate_pos (fun j' i' ↦ obdrsKernel_pos C η lam t i' j') hc haHat j
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [dualObdrsAlphaPrev_succ, dualObdrsAlpha_def]; exact geomOverrelax_pos lam haP haHat i
    · rw [dualObdrsBetaPrev_succ, dualObdrsBeta_def]; exact geomOverrelax_pos lam hbP hbHat j
    · rw [dualObdrsBetaPrev2_succ]; exact hbP j

private theorem dualObdrs_step_cert (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {η lam Ω : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1) (hc_mass : ∑ j, c j = 1)
    (hη : 0 < η) (hlam : 0 < lam) (hΩ : C.osc ≤ Ω) (t : ℕ) :
    certRepairedPlan C c (dualObdrsAlphaHat C r c η lam t) (dualObdrsBetaTilde C r c η lam t)
        (overrelaxedTemp η lam t) ∈ transportPolytope r c ∧
      dualObdrsLowerSeq C r c η lam t ≤ C.unregularizedTransportValue r c ∧
      C.unregularizedTransportCost
          (certRepairedPlan C c (dualObdrsAlphaHat C r c η lam t)
            (dualObdrsBetaTilde C r c η lam t) (overrelaxedTemp η lam t)) ≤
        dualObdrsUpperSeq C r c η lam Ω t := by
  obtain ⟨_, hbP, hbP2⟩ := dualObdrsState_pos C hr hc η lam t
  have hbT : ∀ j, 0 < dualObdrsBetaTilde C r c η lam t j := fun j ↦ by
    rw [dualObdrsBetaTilde_apply]; exact obdrsExtrap_pos lam hbP hbP2 j
  have hker : obdrsKernel C η lam t = gibbsKernel C (overrelaxedTemp η lam t) := by
    rw [obdrsKernel_def, gibbsKernel_hadamardRpow_overrelaxedTemp C hη hlam.le t]
  have hA : ∀ i, dualObdrsAlphaHat C r c η lam t i =
      r i / ∑ j, gibbsKernel C (overrelaxedTemp η lam t) i j *
        dualObdrsBetaTilde C r c η lam t j := fun i ↦ by rw [dualObdrsAlphaHat_apply, hker]
  have hB : ∀ j, dualObdrsBetaHat C r c η lam t j =
      c j / ∑ i, gibbsKernel C (overrelaxedTemp η lam t) i j *
        dualObdrsAlphaHat C r c η lam t i := fun j ↦ by rw [dualObdrsBetaHat_apply, hker]
  obtain ⟨_, hmem, hL, _, hU, _, _⟩ := primalDualCertificate C hr hc hr_mass hc_mass hbT
    (overrelaxedTemp_pos hη hlam.le t) hA hB hΩ
  exact ⟨hmem, hL, hU⟩

/-- **Anytime certified stopping and certification-delay guarantee for Dual BDRS.** For positive
unit-mass marginals `r, c`, initial temperature `0 < η`, and cost oscillation bound `C.osc ≤ Ω`,
whenever the Dual BDRS running certified gap at iteration `k` is at most `τ`, some step
`tStar ≤ k` yields a feasible repaired plan in `transportPolytope r c` with primal suboptimality in
`[0, τ]`; moreover, whenever certification occurs and `0 < oracleStopIter`, `1 ≤ certDelay`. -/
theorem dualBdrs_certifiedGap_stopping (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {η Ω : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1) (hc_mass : ∑ j, c j = 1)
    (hη : 0 < η) (hΩ : C.osc ≤ Ω) (τ : ℝ) :
    (∀ k, certifiedGap (dualBdrsUpperSeq C r c η Ω) (dualBdrsLowerSeq C r c η) k ≤ τ →
      ∃ tStar ≤ k,
        let Zhat := certRepairedPlan C c (dualBdrsA C r c η tStar) (dualBdrsT C r c η tStar)
          (invLinearTemp η tStar)
        Zhat ∈ transportPolytope r c ∧
          0 ≤ C.unregularizedTransportCost Zhat - C.unregularizedTransportValue r c ∧
          C.unregularizedTransportCost Zhat - C.unregularizedTransportValue r c ≤ τ) ∧
    ((∃ k, certifiedGap (dualBdrsUpperSeq C r c η Ω) (dualBdrsLowerSeq C r c η) k ≤ τ) →
      0 < oracleStopIter (dualBdrsUpperSeq C r c η Ω) (C.unregularizedTransportValue r c) τ →
      1 ≤ certDelay (dualBdrsUpperSeq C r c η Ω) (dualBdrsLowerSeq C r c η)
        (C.unregularizedTransportValue r c) τ) := by
  have hstep := dualBdrs_step_cert C hr hc hr_mass hc_mass hη hΩ
  refine ⟨fun k hgap ↦ ?_, fun hcert hpos ↦ one_le_certDelay (fun t ↦ (hstep t).2.1) hcert hpos⟩
  exact exists_plan_suboptimality_le_of_certifiedGap_le C
    (Zseq := fun t ↦ certRepairedPlan C c (dualBdrsA C r c η t) (dualBdrsT C r c η t)
      (invLinearTemp η t))
    (fun t _ ↦ (hstep t).1) (fun t _ ↦ (hstep t).2.2) (fun t _ ↦ (hstep t).2.1) hgap

/-- **Anytime certified stopping and certification-delay guarantee for Dual O-BDRS.** For positive
unit-mass marginals `r, c`, initial temperature `0 < η`, overrelaxation parameter `0 < lam`, and
cost oscillation bound `C.osc ≤ Ω`, whenever the Dual O-BDRS running certified gap at iteration `k`
is at most `τ`, some step `tStar ≤ k` yields a feasible repaired plan in `transportPolytope r c`
with primal suboptimality in `[0, τ]`; moreover, whenever certification occurs and
`0 < oracleStopIter`, `1 ≤ certDelay`. -/
theorem dualObdrs_certifiedGap_stopping (C : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {η lam Ω : ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hr_mass : ∑ i, r i = 1) (hc_mass : ∑ j, c j = 1)
    (hη : 0 < η) (hlam : 0 < lam) (hΩ : C.osc ≤ Ω) (τ : ℝ) :
    (∀ k, certifiedGap (dualObdrsUpperSeq C r c η lam Ω) (dualObdrsLowerSeq C r c η lam) k ≤ τ →
      ∃ tStar ≤ k,
        let Zhat := certRepairedPlan C c (dualObdrsAlphaHat C r c η lam tStar)
          (dualObdrsBetaTilde C r c η lam tStar) (overrelaxedTemp η lam tStar)
        Zhat ∈ transportPolytope r c ∧
          0 ≤ C.unregularizedTransportCost Zhat - C.unregularizedTransportValue r c ∧
          C.unregularizedTransportCost Zhat - C.unregularizedTransportValue r c ≤ τ) ∧
    ((∃ k, certifiedGap (dualObdrsUpperSeq C r c η lam Ω) (dualObdrsLowerSeq C r c η lam) k ≤ τ) →
      0 < oracleStopIter (dualObdrsUpperSeq C r c η lam Ω) (C.unregularizedTransportValue r c) τ →
      1 ≤ certDelay (dualObdrsUpperSeq C r c η lam Ω) (dualObdrsLowerSeq C r c η lam)
        (C.unregularizedTransportValue r c) τ) := by
  have hstep := dualObdrs_step_cert C hr hc hr_mass hc_mass hη hlam hΩ
  refine ⟨fun k hgap ↦ ?_, fun hcert hpos ↦ one_le_certDelay (fun t ↦ (hstep t).2.1) hcert hpos⟩
  exact exists_plan_suboptimality_le_of_certifiedGap_le C
    (Zseq := fun t ↦ certRepairedPlan C c (dualObdrsAlphaHat C r c η lam t)
      (dualObdrsBetaTilde C r c η lam t) (overrelaxedTemp η lam t))
    (fun t _ ↦ (hstep t).1) (fun t _ ↦ (hstep t).2.2) (fun t _ ↦ (hstep t).2.1) hgap

end ConcreteTrajectories

/-! ### 3. Barycentric projection formula and convex-set invariance -/

section BarycentricProjection

/-- Row-normalized barycentric projection `\widehat y_i = (\sum_j X_{ij})^{-1} • \sum_j X_{ij} y_j`
of an implicit transport matrix `X` onto palette vectors `y : κ → E`. -/
def barycentricProjection {ι κ : Type*} [Fintype κ] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : Matrix ι κ ℝ) (y : κ → E) (i : ι) : E :=
  (∑ j, X i j)⁻¹ • ∑ j, X i j • y j
theorem barycentricProjection_def {ι κ : Type*} [Fintype κ] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (X : Matrix ι κ ℝ) (y : κ → E) :
    barycentricProjection X y = fun i ↦ (∑ j, X i j)⁻¹ • ∑ j, X i j • y j := by rfl
@[simp, grind =] theorem barycentricProjection_apply {ι κ : Type*} [Fintype κ] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (X : Matrix ι κ ℝ) (y : κ → E) (i : ι) :
    barycentricProjection X y i = (∑ j, X i j)⁻¹ • ∑ j, X i j • y j := by rfl

/-- When row `i` of `X` has sum `r_i`, `barycentricProjection X y i` expands as the weighted sum
`∑ j, (X i j / r i) • y j`. -/
theorem barycentricProjection_eq_sum_div {ι κ : Type*} [Fintype κ] {E : Type*} [AddCommGroup E]
    [Module ℝ E] {X : Matrix ι κ ℝ} (y : κ → E) {r : ι → ℝ} {i : ι} (hrow : ∑ j, X i j = r i) :
    barycentricProjection X y i = ∑ j, (X i j / r i) • y j := by
  rw [barycentricProjection_apply, hrow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, inv_mul_eq_div]

/-- For a nonnegative row `i` of `X` with strictly positive row sum `∑ j, X i j = r i`, the
normalized weights `fun j ↦ X i j / r i` are nonnegative, sum to `1`, and represent
`barycentricProjection X y i`. -/
theorem barycentricProjection_weights_nonneg_and_sum_eq_one {ι κ : Type*} [Fintype κ] {E : Type*}
    [AddCommGroup E] [Module ℝ E] {X : Matrix ι κ ℝ} (y : κ → E) {r : ι → ℝ} {i : ι}
    (hX : ∀ j, 0 ≤ X i j) (hrow : ∑ j, X i j = r i) (hr : 0 < r i) :
    (∀ j, 0 ≤ X i j / r i) ∧ (∑ j, X i j / r i = 1) ∧
      barycentricProjection X y i = ∑ j, (X i j / r i) • y j := by
  refine ⟨fun j ↦ div_nonneg (hX j) hr.le, ?_, barycentricProjection_eq_sum_div y hrow⟩
  rw [← Finset.sum_div, hrow, div_self hr.ne']

/-- Convex-set invariance of `barycentricProjection`: when row `i` of `X` has nonnegative entries
and strictly positive row sum `0 < ∑ j, X i j`, if every palette vector `y j` belongs to a convex
set `S : Set E` (for instance `[0, 255]^3` in RGB color transfer), then
`barycentricProjection X y i ∈ S`. -/
theorem barycentricProjection_mem_of_convex {ι κ : Type*} [Fintype κ] {E : Type*} [AddCommGroup E]
    [Module ℝ E] {X : Matrix ι κ ℝ} {y : κ → E} {S : Set E} {i : ι}
    (hS : Convex ℝ S) (hX : ∀ j, 0 ≤ X i j) (hrow : 0 < ∑ j, X i j) (hy : ∀ j, y j ∈ S) :
    barycentricProjection X y i ∈ S := by
  obtain ⟨hw0, hw1, hproj⟩ :=
    barycentricProjection_weights_nonneg_and_sum_eq_one y (r := fun i' ↦ ∑ j, X i' j) hX rfl hrow
  rw [hproj]
  exact hS.sum_mem (fun j _ ↦ hw0 j) hw1 (fun j _ ↦ hy j)

/-- Convex-hull membership of `barycentricProjection`: when row `i` of `X` is entrywise
nonnegative with strictly positive sum `0 < ∑ j, X i j`, `barycentricProjection X y i` lies in
`convexHull ℝ (Set.range y)`. -/
theorem barycentricProjection_mem_convexHull {ι κ : Type*} [Fintype κ] {E : Type*} [AddCommGroup E]
    [Module ℝ E] {X : Matrix ι κ ℝ} (y : κ → E) {i : ι}
    (hX : ∀ j, 0 ≤ X i j) (hrow : 0 < ∑ j, X i j) :
    barycentricProjection X y i ∈ convexHull ℝ (Set.range y) :=
  barycentricProjection_mem_of_convex (convex_convexHull ℝ (Set.range y)) hX hrow
    fun j ↦ subset_convexHull ℝ (Set.range y) ⟨j, rfl⟩

end BarycentricProjection

end Papers.arxiv_2609_33814
