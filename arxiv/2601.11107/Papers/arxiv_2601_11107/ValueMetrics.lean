module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Walid Klibi, Benoit Montreuil,
"Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks",
arXiv:2601.11107 (v1), https://arxiv.org/abs/2601.11107. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_11107.SDDiPForwardPass
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Economic Value Metrics for Partial Adaptivity and Stochastic Modeling

This module formalizes the partially adaptive (`VPAMSP`) and multi-stage Value of the Stochastic
Solution (`EV`, `EEV_t`, `RP`, `VSS_T`) performance metrics together with the deterministic
counterpart model of Dynamic Stochastic Modular and Mobile Capacity Planning (DSMMCP) under
standard Lean axioms for *Modular and Mobile Capacity Planning for Hyperconnected Supply Chain
Networks* (`arXiv:2601.11107v1`).

## Main declarations

- **Value of partially adaptive modeling (`VPAMSP`), strict separation, and stage-wise
  independence**:
  `Papers.arxiv_2601_11107.DSMMCPParams.vpamsp`, `vpamsp_one`, `vpamsp_top`, `vpamsp_mono`,
  `vpamsp_mem_Icc`, `strictAdaptivityInstance`, `exact_values_strictAdaptivityInstance`,
  `zMSSP_lt_zPAMSSP_lt_zTSSP_strictAdaptivity`, `vpamsp_two_strictAdaptivity_mem_Ioo`,
  `strictAdaptivityInstance_isStagewiseIndependent`, and `strictAdaptivity_stagewise_nonvacuous`.
- **Deterministic counterpart model and chain equivalence**:
  `Papers.arxiv_2601_11107.DeterministicDSMMCPParams`, `DeterministicDecision`,
  `deterministicNetRelocInflow`, `deterministicStageCost`, `deterministicTotalCost`,
  `IsDeterministicFeasible`, `deterministicFeasibleSet`, `zDeterministic`,
  `toStochasticChainParams`, `equivStochasticDecision`, `isDeterministicFeasible_iff`,
  `expectedTotalCost_toStochasticDecision`, and `zDeterministic_eq_zFixedSchedule`.
- **Multi-stage Value of the Stochastic Solution (`EV`, `EEV_t`, `RP`, `VSS_T`)**:
  `Papers.arxiv_2601_11107.DSMMCPParams.expectedStageDemand`, `evParams`, `evVal`,
  `eevFeasibleSet`, `eevAtStage`, `eevVal`, `rpVal`, `vssAtStage`, `vssVal`,
  `eevVal_mono`, `vssAtStage_mono`, `rpVal_le_eevVal`, `vssVal_nonneg`, and
  `vssVal_pos_strictAdaptivityInstance`.

## Source correspondence

- **Section 5.3 & Section 4.2.1**: `DSMMCPParams.vpamsp`, `vpamsp_one`,
  `vpamsp_top`, `vpamsp_mono`, `vpamsp_mem_Icc`, `strictAdaptivityInstance`,
  `zMSSP_lt_zPAMSSP_lt_zTSSP_strictAdaptivity`,
  `strictAdaptivityInstance_isStagewiseIndependent`, and `strictAdaptivity_stagewise_nonvacuous`.
- **Section 5.4 & Appendix F.3**:
  `DSMMCPParams.expectedStageDemand`, `eevFeasibleSet`, `eevAtStage`, `eevVal`, `rpVal`,
  `vssAtStage`, `vssVal`, `vssVal_nonneg`, and `vssVal_pos_strictAdaptivityInstance`.
- **Appendix G (, –)**:
  `DeterministicDSMMCPParams`, `DeterministicDecision`, `IsDeterministicFeasible`, and
  `zDeterministic_eq_zFixedSchedule`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2601_11107

open Optimization

@[expose] public section

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> decide
private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> decide
private lemma msspSchedule_apply {T : ℕ} (t : Fin T) : msspSchedule T t = 1 := rfl
private lemma tsspSchedule_apply {T : ℕ} [NeZero T] (t : Fin T) :
    tsspSchedule T t = if t = 0 then 1 else 0 := rfl
private lemma mem_pamsspFeasibleSet_iff_local {T : ℕ} {Node DemandLoc Facility Level : Type*}
    [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]
    (P : DSMMCPParams T Node DemandLoc Facility Level) (a : ℕ)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) :
    dec ∈ P.pamsspFeasibleSet a ↔ ∃ w ∈ revisionSchedules T a, dec ∈ P.scheduleFeasibleSet w := by
  change dec ∈ (⋃ w ∈ revisionSchedules T a, P.scheduleFeasibleSet w) ↔ _
  simp only [Set.mem_iUnion, exists_prop]
private lemma zFixedSchedule_def_local {T : ℕ} {Node DemandLoc Facility Level : Type*}
    [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) :
    P.zFixedSchedule w = sInf (P.expectedTotalCost '' P.scheduleFeasibleSet w) := rfl

/-! ### 1. Value of Partially Adaptive Multi-Stage Stochastic Programming (`VPAMSP`, Section 5.3) -/

section PartialAdaptivityValue

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- Value of the partially adaptive multi-stage stochastic program (`VPAMSP`), measuring the
percentage of the adaptivity cost savings `zTSSP - zMSSP` captured with at most `a` revisions. -/
noncomputable def DSMMCPParams.vpamsp (P : DSMMCPParams T Node DemandLoc Facility Level)
    (a : ℕ) : ℝ := ((P.zTSSP - P.zPAMSSP a) / (P.zTSSP - P.zMSSP)) * 100

theorem DSMMCPParams.vpamsp_def (P : DSMMCPParams T Node DemandLoc Facility Level) (a : ℕ) :
    P.vpamsp a = ((P.zTSSP - P.zPAMSSP a) / (P.zTSSP - P.zMSSP)) * 100 := rfl

/-- With a single revision point (`a = 1`, equivalent to TSSP), `VPAMSP` vanishes. -/
@[simp, grind =]
theorem DSMMCPParams.vpamsp_one (P : DSMMCPParams T Node DemandLoc Facility Level) :
    P.vpamsp 1 = 0 := by simp [DSMMCPParams.vpamsp]

/-- With full revision budget (`a = T`, equivalent to MSSP) and `zMSSP < zTSSP`, `VPAMSP = 100`. -/
theorem DSMMCPParams.vpamsp_top (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hGap : P.zMSSP < P.zTSSP) : P.vpamsp T = 100 := by
  simp [DSMMCPParams.vpamsp, div_self (sub_ne_zero.mpr hGap.ne')]

/-- Increasing `1 ≤ a₁ ≤ a₂ ≤ T` monotonically increases `VPAMSP` whenever `zMSSP < zTSSP`. -/
theorem DSMMCPParams.vpamsp_mono (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    (hGap : P.zMSSP < P.zTSSP) {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂T : a₂ ≤ T) :
    P.vpamsp a₁ ≤ P.vpamsp a₂ := by
  have hChain := P.zMSSP_le_zPAMSSP_le_zTSSP hCov hCost ha₁ ha₁₂ ha₂T
  rw [DSMMCPParams.vpamsp_def, DSMMCPParams.vpamsp_def]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith [hChain.2.1]) (sub_pos.mpr hGap).le) (by norm_num)

/-- For `1 ≤ a ≤ T`, `VPAMSP` lies in `[0, 100]` whenever `zMSSP < zTSSP`. -/
theorem DSMMCPParams.vpamsp_mem_Icc (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    (hGap : P.zMSSP < P.zTSSP) {a : ℕ} (ha₁ : 1 ≤ a) (haT : a ≤ T) :
    0 ≤ P.vpamsp a ∧ P.vpamsp a ≤ 100 :=
  ⟨P.vpamsp_one ▸ P.vpamsp_mono hCov hCost hGap le_rfl ha₁ haT,
    P.vpamsp_top hGap ▸ P.vpamsp_mono hCov hCost hGap ha₁ haT le_rfl⟩

end PartialAdaptivityValue

section StrictAdaptivityWitness

/-- Explicit 3-stage DSMMCP instance on `uniformBranchingTree 3 2` witnessing strict separation
`zMSSP < zPAMSSP 2 < zTSSP` across all three adaptivity regimes. -/
noncomputable def strictAdaptivityInstance :
    DSMMCPParams 3 (Σ t : Fin 3, Fin t.val → Fin 2) Unit Unit (Fin 2) where
  tree := uniformBranchingTree 3 2
  servicePairs _ _ := True
  relocPairs _ _ := True
  modulesAtLevel _ l := l.val
  initLevel _ := 0
  demand _ x :=
    if h1 : x.1.val = 1 then if x.2 ⟨0, by omega⟩ = 1 then 1 else 0
    else if h2 : x.1.val = 2 then if x.2 ⟨1, by omega⟩ = 1 then 1 else 0 else 0
  throughput _ _ := 1
  capCost _ _ l₂ _ := if l₂ = 1 then 4 else 0
  relocCost _ _ _ := 0
  transCost _ _ _ := 0
  outsourceCost _ := 10

theorem strictAdaptivityInstance_hasCompleteServiceCoverage :
    strictAdaptivityInstance.HasCompleteServiceCoverage := fun _ ↦ ⟨(), trivial⟩

theorem strictAdaptivityInstance_hasNonnegVariableCosts :
    strictAdaptivityInstance.HasNonnegVariableCosts :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ ↦ by norm_num [strictAdaptivityInstance]⟩

private abbrev AdaptNode : Type := Σ t : Fin 3, Fin t.val → Fin 2
private def n0 : AdaptNode := ⟨0, Fin.elim0⟩
private def n10 : AdaptNode := ⟨1, fun _ ↦ 0⟩
private def n11 : AdaptNode := ⟨1, fun _ ↦ 1⟩
private def n200 : AdaptNode := ⟨2, fun i ↦ if i.val = 0 then 0 else 0⟩
private def n201 : AdaptNode := ⟨2, fun i ↦ if i.val = 0 then 0 else 1⟩
private def n210 : AdaptNode := ⟨2, fun i ↦ if i.val = 0 then 1 else 0⟩
private def n211 : AdaptNode := ⟨2, fun i ↦ if i.val = 0 then 1 else 1⟩
private lemma stage_strictAdapt (x : AdaptNode) : strictAdaptivityInstance.tree.stage x = x.1 := rfl
private lemma prob_strictAdapt (x : AdaptNode) :
    strictAdaptivityInstance.tree.prob x = (1 / 2 : ℝ) ^ x.1.val := rfl
private lemma root_eq_n0 : strictAdaptivityInstance.tree.root = n0 :=
  congrArg (Sigma.mk (0 : Fin 3)) (funext fun i ↦ i.elim0)
private lemma parent_stage1_strictAdapt (f : Fin 1 → Fin 2) :
    strictAdaptivityInstance.tree.parent ⟨1, f⟩ = n0 :=
  congrArg (Sigma.mk (0 : Fin 3)) (funext fun i ↦ i.elim0)
private lemma parent_stage2_strictAdapt (f : Fin 2 → Fin 2) :
    strictAdaptivityInstance.tree.parent ⟨2, f⟩ = ⟨1, fun i ↦ f ⟨i.val, by omega⟩⟩ := rfl

private lemma sum_adaptNode (g : AdaptNode → ℝ) :
    (∑ x : AdaptNode, g x) = g n0 + g n10 + g n11 + g n200 + g n201 + g n210 + g n211 := by
  let e1 : Fin 2 ≃ (Fin 1 → Fin 2) :=
    ⟨fun b _ ↦ b, fun f ↦ f 0, fun _ ↦ rfl, fun f ↦ by ext i; rw [Subsingleton.elim i 0]⟩
  let e2 : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    ⟨fun p i ↦ if i.val = 0 then p.1 else p.2, fun f ↦ (f 0, f 1),
      fun p ↦ by ext <;> rfl, fun f ↦ by ext i; rcases fin2_cases i with rfl | rfl <;> rfl⟩
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  have h0 : (∑ f : Fin 0 → Fin 2, g ⟨0, f⟩) = g n0 := by
    rw [show (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0,
      Finset.sum_singleton]; rfl
  have h1 : (∑ f : Fin 1 → Fin 2, g ⟨1, f⟩) = g n10 + g n11 := by
    rw [← e1.sum_comp (fun f ↦ g ⟨1, f⟩), Fin.sum_univ_two]; rfl
  have h2 : (∑ f : Fin 2 → Fin 2, g ⟨2, f⟩) = g n200 + g n201 + g n210 + g n211 := by
    rw [← e2.sum_comp (fun f ↦ g ⟨2, f⟩), Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [e2, n200, n201, n210, n211]; ring
  change (∑ f : Fin 0 → Fin 2, g ⟨0, f⟩) + (∑ f : Fin 1 → Fin 2, g ⟨1, f⟩) +
    (∑ f : Fin 2 → Fin 2, g ⟨2, f⟩) = _
  rw [h0, h1, h2]; ring

private lemma nodeCost_strictAdapt_eq {w : Fin 3 → ℝ}
    {dec : DSMMCPDecision AdaptNode Unit Unit (Fin 2)}
    (hFeas : strictAdaptivityInstance.IsScheduleFeasible w dec) (n : AdaptNode) :
    nodeCost strictAdaptivityInstance dec n = 4 * (dec.S () n : ℝ) + 10 * dec.R () n := by
  have hLink := hFeas.modules_link () n
  rw [nodeCost_def]; simp only [Fintype.sum_unique, strictAdaptivityInstance]
  have hY : (∑ l₁ : Fin 2, ∑ l₂ : Fin 2, (if l₂ = 1 then (4 : ℝ) else 0) * dec.Y () l₁ l₂ n) =
      4 * (dec.S () n : ℝ) := by
    rw [hLink, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rcases fin2_cases l₂ with rfl | rfl <;> norm_num [strictAdaptivityInstance]
  rw [hY]; simp

private lemma expectedTotalCost_strictAdapt_eq
    (dec : DSMMCPDecision AdaptNode Unit Unit (Fin 2)) :
    strictAdaptivityInstance.expectedTotalCost dec =
      nodeCost strictAdaptivityInstance dec n0 +
        (1 / 2) * (nodeCost strictAdaptivityInstance dec n10 +
          nodeCost strictAdaptivityInstance dec n11) +
        (1 / 4) * (nodeCost strictAdaptivityInstance dec n200 +
          nodeCost strictAdaptivityInstance dec n201 +
          nodeCost strictAdaptivityInstance dec n210 +
          nodeCost strictAdaptivityInstance dec n211) := by
  have hp : strictAdaptivityInstance.tree.prob n0 = 1 ∧
      strictAdaptivityInstance.tree.prob n10 = 1 / 2 ∧
      strictAdaptivityInstance.tree.prob n11 = 1 / 2 ∧
      strictAdaptivityInstance.tree.prob n200 = 1 / 4 ∧
      strictAdaptivityInstance.tree.prob n201 = 1 / 4 ∧
      strictAdaptivityInstance.tree.prob n210 = 1 / 4 ∧
      strictAdaptivityInstance.tree.prob n211 = 1 / 4 := by
    norm_num [prob_strictAdapt, n0, n10, n11, n200, n201, n210, n211]
  rcases hp with ⟨h0, h10, h11, h200, h201, h210, h211⟩
  rw [DSMMCPParams.expectedTotalCost_def, sum_adaptNode, h0, h10, h11, h200, h201, h210, h211]; ring

private lemma nodeCost_strictAdapt_bounds {w : Fin 3 → ℝ}
    {dec : DSMMCPDecision AdaptNode Unit Unit (Fin 2)}
    (hFeas : strictAdaptivityInstance.IsScheduleFeasible w dec) (n : AdaptNode) :
    0 ≤ nodeCost strictAdaptivityInstance dec n ∧
      (1 ≤ dec.S () n → 4 ≤ nodeCost strictAdaptivityInstance dec n) ∧
      (strictAdaptivityInstance.demand () n = 1 → dec.S () n = 0 →
        10 ≤ nodeCost strictAdaptivityInstance dec n) ∧
      (strictAdaptivityInstance.demand () n = 1 →
        4 ≤ nodeCost strictAdaptivityInstance dec n) := by
  have hEq := nodeCost_strictAdapt_eq hFeas n
  have hRn := hFeas.r_nonneg () n
  have hSn : (0 : ℝ) ≤ (dec.S () n : ℝ) := Nat.cast_nonneg _
  have h10 : strictAdaptivityInstance.demand () n = 1 → dec.S () n = 0 →
      10 ≤ nodeCost strictAdaptivityInstance dec n := fun hd hS0 ↦ by
    have hSat := hFeas.demand_sat () n; have hCap := hFeas.cap_outsource () n
    have hSp : strictAdaptivityInstance.servicePairs () () := trivial
    simp only [Fintype.sum_unique, hSp, ↓reduceIte] at hSat hCap
    change _ ≤ 1 * (dec.S () n : ℝ) + dec.R () n at hCap
    rw [hd] at hSat; rw [hS0, Nat.cast_zero] at hCap hEq; linarith
  have hPos : 1 ≤ dec.S () n → 4 ≤ nodeCost strictAdaptivityInstance dec n := fun hS ↦ by
    have hSc : (1 : ℝ) ≤ (dec.S () n : ℝ) := by exact_mod_cast hS
    linarith
  exact ⟨by linarith, hPos, h10, fun hd ↦ (Nat.eq_zero_or_pos (dec.S () n)).elim
    (fun h0 ↦ by linarith [h10 hd h0]) hPos⟩

private noncomputable def prevAdaptLevel (lvl : AdaptNode → Fin 2) (n : AdaptNode) : Fin 2 :=
  if n = strictAdaptivityInstance.tree.root then 0 else lvl (strictAdaptivityInstance.tree.parent n)

private noncomputable def mkAdaptivityDecision (lvl : AdaptNode → Fin 2) :
    DSMMCPDecision AdaptNode Unit Unit (Fin 2) where
  Y _ l₁ l₂ n := if l₁ = prevAdaptLevel lvl n ∧ l₂ = lvl n then 1 else 0
  F a b n :=
    if a = none ∧ b = some () ∧ prevAdaptLevel lvl n = 0 ∧ lvl n = 1 then 1
    else if a = some () ∧ b = none ∧ prevAdaptLevel lvl n = 1 ∧ lvl n = 0 then 1 else 0
  S _ n := (lvl n).val
  X _ _ n := strictAdaptivityInstance.demand () n
  R _ n := if lvl n = 0 then strictAdaptivityInstance.demand () n else 0

private lemma demand_strictAdapt_zero_or_one (n : AdaptNode) :
    strictAdaptivityInstance.demand () n = 0 ∨ strictAdaptivityInstance.demand () n = 1 := by
  dsimp [strictAdaptivityInstance]; split_ifs <;> simp

private lemma isScheduleFeasible_mkAdaptivityDecision (lvl : AdaptNode → Fin 2) {w : Fin 3 → ℝ}
    (hwNonneg : ∀ t : Fin 3, 0 ≤ w t)
    (hwRev : ∀ n : AdaptNode, prevAdaptLevel lvl n ≠ lvl n →
      1 ≤ w (strictAdaptivityInstance.tree.stage n)) :
    strictAdaptivityInstance.IsScheduleFeasible w (mkAdaptivityDecision lvl) := by
  set r := strictAdaptivityInstance.tree.root
  have hRoot : prevAdaptLevel lvl r = 0 := by simp [prevAdaptLevel, r]
  have hRp : ∀ a b, strictAdaptivityInstance.relocPairs a b := fun _ _ ↦ trivial
  have hSp : strictAdaptivityInstance.servicePairs () () := trivial
  refine
    { demand_sat := fun _ n ↦ by simp [mkAdaptivityDecision, hSp]
      cap_outsource := fun _ n ↦ by
        simp only [Fintype.sum_unique, hSp, ↓reduceIte, mkAdaptivityDecision]
        change strictAdaptivityInstance.demand () n ≤ 1 * ((lvl n).val : ℝ) + _
        rcases demand_strictAdapt_zero_or_one n with hd | hd <;>
          rcases fin2_cases (lvl n) with hln | hln <;> rw [hd, hln] <;> norm_num
      flow_root := fun ⟨⟩ ↦ by
        have hInit0 : (strictAdaptivityInstance.modulesAtLevel ()
            (strictAdaptivityInstance.initLevel ()) : ℝ) = 0 := by
          norm_num [strictAdaptivityInstance]
        rw [hInit0, netRelocInflow_def]
        simp only [Fintype.sum_option, Fintype.sum_unique, hRp, ↓reduceIte]
        change ((lvl r).val : ℝ) = 0 + _
        dsimp only [mkAdaptivityDecision]; rw [hRoot]
        rcases fin2_cases (lvl r) with hlr | hlr <;> rw [hlr] <;> norm_num
      flow_step := fun _ n hn ↦ by
        have hPrev : prevAdaptLevel lvl n = lvl (strictAdaptivityInstance.tree.parent n) := by
          simp [prevAdaptLevel, hn]
        rw [netRelocInflow_def]; simp only [Fintype.sum_option, Fintype.sum_unique, hRp, ↓reduceIte]
        change ((lvl n).val : ℝ) = ((lvl (strictAdaptivityInstance.tree.parent n)).val : ℝ) + _
        dsimp only [mkAdaptivityDecision]; rw [hPrev]
        rcases fin2_cases (lvl (strictAdaptivityInstance.tree.parent n)) with hp | hp <;>
          rcases fin2_cases (lvl n) with hn' | hn' <;> rw [hp, hn'] <;> norm_num
      modules_link := fun _ n ↦ by
        simp only [Fin.sum_univ_two, mkAdaptivityDecision]
        rcases fin2_cases (prevAdaptLevel lvl n) with hp | hp <;>
          rcases fin2_cases (lvl n) with hn' | hn' <;>
          rw [hp, hn'] <;> norm_num [strictAdaptivityInstance]
      init_transition := fun _ ↦ by
        change ∑ l : Fin 2, (mkAdaptivityDecision lvl).Y () 0 l r = 1
        simp only [Fin.sum_univ_two, mkAdaptivityDecision]; rw [hRoot]
        rcases fin2_cases (lvl r) with hlr | hlr <;> rw [hlr] <;> norm_num
      level_conservation := fun _ l n hn ↦ by
        have hPrev : prevAdaptLevel lvl n = lvl (strictAdaptivityInstance.tree.parent n) := by
          simp [prevAdaptLevel, hn]
        simp only [Fin.sum_univ_two, mkAdaptivityDecision]; rw [hPrev]
        rcases fin2_cases (prevAdaptLevel lvl (strictAdaptivityInstance.tree.parent n)) with a | a
          <;> rcases fin2_cases (lvl (strictAdaptivityInstance.tree.parent n)) with b | b <;>
          rcases fin2_cases (lvl n) with c | c <;> rcases fin2_cases l with rfl | rfl <;>
          rw [a, b, c] <;> norm_num
      unique_transition := fun _ n ↦ by
        simp only [Fin.sum_univ_two, mkAdaptivityDecision]
        rcases fin2_cases (prevAdaptLevel lvl n) with hp | hp <;>
          rcases fin2_cases (lvl n) with hn' | hn' <;> rw [hp, hn'] <;> norm_num
      revision_bound := fun _ _ _ n hne ↦ by
        dsimp [mkAdaptivityDecision]; split_ifs with h
        · exact hwRev n (by rw [← h.1, ← h.2]; exact hne)
        · exact hwNonneg _
      y_binary := fun _ _ _ _ ↦ by
        dsimp [mkAdaptivityDecision]; split_ifs
        · exact isBinary_one
        · exact isBinary_zero
      f_support := fun _ _ _ hnot ↦ (hnot trivial).elim
      x_support := fun _ _ _ hnot ↦ (hnot trivial).elim
      x_nonneg := fun _ _ n ↦ by
        dsimp [mkAdaptivityDecision]
        rcases demand_strictAdapt_zero_or_one n with h | h <;> linarith
      r_nonneg := fun _ n ↦ by
        dsimp [mkAdaptivityDecision]; split_ifs
        · rcases demand_strictAdapt_zero_or_one n with hd | hd <;> linarith
        · exact le_rfl }

/-- Exact optimal values `zMSSP = 4`, `zPAMSSP 2 = 13 / 2`, and `zTSSP = 10` on
`strictAdaptivityInstance`. -/
theorem exact_values_strictAdaptivityInstance :
    strictAdaptivityInstance.zMSSP = 4 ∧
      strictAdaptivityInstance.zPAMSSP 2 = 13 / 2 ∧
      strictAdaptivityInstance.zTSSP = 10 := by
  have hCov := strictAdaptivityInstance_hasCompleteServiceCoverage
  have hCost := strictAdaptivityInstance_hasNonnegVariableCosts
  have hBddM := strictAdaptivityInstance.bddBelow_expectedTotalCost_msspFeasibleSet hCost
  have hw0 : ∀ t : Fin 3, 0 ≤ tsspSchedule 3 t := fun t ↦ by
    rw [tsspSchedule_apply]; split_ifs <;> norm_num
  have hSub := strictAdaptivityInstance.tssp_subset_pamssp_subset_mssp
    (by decide : 1 ≤ 2) le_rfl (by decide : 2 ≤ 3)
  have hd11 : strictAdaptivityInstance.demand () n11 = 1 := by simp [strictAdaptivityInstance, n11]
  have hd201 : strictAdaptivityInstance.demand () n201 = 1 := by
    simp [strictAdaptivityInstance, n201]
  have hd211 : strictAdaptivityInstance.demand () n211 = 1 := by
    simp [strictAdaptivityInstance, n211]
  have hzM : strictAdaptivityInstance.zMSSP = 4 := by
    apply le_antisymm
    · let lvl : AdaptNode → Fin 2 := fun n ↦
        if strictAdaptivityInstance.demand () n = 1 then 1 else 0
      have hFeas : mkAdaptivityDecision lvl ∈ strictAdaptivityInstance.msspFeasibleSet :=
        isScheduleFeasible_mkAdaptivityDecision lvl (fun _ ↦ by norm_num [msspSchedule_apply])
          (fun _ _ ↦ by norm_num [msspSchedule_apply])
      have hVal : strictAdaptivityInstance.expectedTotalCost (mkAdaptivityDecision lvl) = 4 := by
        rw [expectedTotalCost_strictAdapt_eq]
        simp only [nodeCost_strictAdapt_eq hFeas]
        norm_num [mkAdaptivityDecision, lvl, strictAdaptivityInstance,
          n0, n10, n11, n200, n201, n210, n211]
      exact hVal ▸ csInf_le hBddM ⟨_, hFeas, rfl⟩
    · refine le_csInf ((strictAdaptivityInstance.scheduleFeasibleSet_nonempty hCov
        (fun _ ↦ by norm_num [msspSchedule_apply])).image _) fun _ ⟨dec, hFeas, hEq⟩ ↦ hEq ▸ ?_
      let b := nodeCost_strictAdapt_bounds hFeas
      rw [expectedTotalCost_strictAdapt_eq]
      linarith [(b n0).1, (b n10).1, (b n11).2.2.2 hd11, (b n200).1, (b n201).2.2.2 hd201,
        (b n210).1, (b n211).2.2.2 hd211]
  have hzP : strictAdaptivityInstance.zPAMSSP 2 = 13 / 2 := by
    apply le_antisymm
    · let w12 : Fin 3 → ℝ := fun t ↦ if t = 2 then 0 else 1
      have hwMem : w12 ∈ revisionSchedules 3 2 :=
        ⟨fun _ ↦ by
          dsimp [w12]; split_ifs
          · exact isBinary_zero
          · exact isBinary_one,
          by norm_num [w12], by rw [Fin.sum_univ_three]; norm_num [w12]⟩
      let lvl : AdaptNode → Fin 2 := fun x ↦ if hx : 0 < x.1.val then x.2 ⟨0, hx⟩ else 0
      have hFeasW : strictAdaptivityInstance.IsScheduleFeasible w12 (mkAdaptivityDecision lvl) :=
        isScheduleFeasible_mkAdaptivityDecision lvl
          (fun t ↦ by rcases fin3_cases t with rfl | rfl | rfl <;> norm_num [w12])
          (fun ⟨t, f⟩ hne ↦ by
            rcases fin3_cases t with rfl | rfl | rfl
            · norm_num [w12, stage_strictAdapt]
            · norm_num [w12, stage_strictAdapt]
            · have hNe2 : (⟨2, f⟩ : AdaptNode) ≠ strictAdaptivityInstance.tree.root := by
                rw [root_eq_n0]; intro h; cases h
              exact (hne (by simp [prevAdaptLevel, hNe2, parent_stage2_strictAdapt, lvl])).elim)
      have hFeas : mkAdaptivityDecision lvl ∈ strictAdaptivityInstance.pamsspFeasibleSet 2 :=
        Set.mem_iUnion.mpr ⟨w12, Set.mem_iUnion.mpr ⟨hwMem, hFeasW⟩⟩
      have hVal :
          strictAdaptivityInstance.expectedTotalCost (mkAdaptivityDecision lvl) = 13 / 2 := by
        rw [expectedTotalCost_strictAdapt_eq]; simp only [nodeCost_strictAdapt_eq hFeasW]
        norm_num [mkAdaptivityDecision, lvl, strictAdaptivityInstance,
          n0, n10, n11, n200, n201, n210, n211]
      exact hVal ▸ csInf_le (hBddM.mono (Set.image_mono hSub.2.2)) ⟨_, hFeas, rfl⟩
    · refine le_csInf (((strictAdaptivityInstance.scheduleFeasibleSet_nonempty hCov hw0).mono
        hSub.1).image _) fun _ ⟨dec, hMem, hEq⟩ ↦ hEq ▸ ?_
      rw [mem_pamsspFeasibleSet_iff_local] at hMem
      rcases hMem with ⟨w, ⟨hBin, hw0Eq, hSum⟩, hFeas⟩
      rw [Fin.sum_univ_three] at hSum
      have hw1Or2 : w 1 = 0 ∨ w 2 = 0 := by
        rcases (isBinary_iff _).mp (hBin 1) with h1 | h1
        · exact Or.inl h1
        · exact ((isBinary_iff _).mp (hBin 2)).elim Or.inr
            fun h2 ↦ (by norm_num [hw0Eq, h1, h2] at hSum)
      let b := nodeCost_strictAdapt_bounds hFeas
      rw [expectedTotalCost_strictAdapt_eq]
      rcases hw1Or2 with hw1 | hw2
      · have hp1 (c : Fin 2) : strictAdaptivityInstance.tree.parent ⟨1, fun _ ↦ c⟩ = n0 := by
          change (⟨0, fun _ : Fin 0 ↦ c⟩ : AdaptNode) = ⟨0, Fin.elim0⟩
          exact congrArg (Sigma.mk (0 : Fin 3)) (funext fun i ↦ i.elim0)
        have hS10 := hFeas.modules_eq_parent_of_no_revision (n := n10) (by intro h; cases h) hw1 ()
        have hS11 := hFeas.modules_eq_parent_of_no_revision (n := n11) (by intro h; cases h) hw1 ()
        rw [show strictAdaptivityInstance.tree.parent n10 = n0 from hp1 0] at hS10
        rw [show strictAdaptivityInstance.tree.parent n11 = n0 from hp1 1] at hS11
        rcases Nat.eq_zero_or_pos (dec.S () n0) with hS0 | hSPos
        · linarith [(b n0).1, (b n10).1, (b n11).2.2.1 hd11 (hS11.trans hS0), (b n200).1,
            (b n201).2.2.2 hd201, (b n210).1, (b n211).2.2.2 hd211]
        · linarith [(b n0).2.1 hSPos, (b n10).2.1 (by rwa [hS10]), (b n11).2.1 (by rwa [hS11]),
            (b n200).1, (b n201).2.2.2 hd201, (b n210).1, (b n211).2.2.2 hd211]
      · have hp2 (c d : Fin 2) :
            strictAdaptivityInstance.tree.parent ⟨2, fun i ↦ if i.val = 0 then c else d⟩ =
              ⟨1, fun _ ↦ c⟩ := by
          change (⟨1, fun i : Fin 1 ↦ if i.val = 0 then c else d⟩ : AdaptNode) = ⟨1, fun _ ↦ c⟩
          exact congrArg (Sigma.mk (1 : Fin 3)) (funext fun i ↦ by fin_cases i; rfl)
        have hS200 := hFeas.modules_eq_parent_of_no_revision (n := n200)
          (by intro h; cases h) hw2 ()
        have hS201 := hFeas.modules_eq_parent_of_no_revision (n := n201)
          (by intro h; cases h) hw2 ()
        have hS210 := hFeas.modules_eq_parent_of_no_revision (n := n210)
          (by intro h; cases h) hw2 ()
        have hS211 := hFeas.modules_eq_parent_of_no_revision (n := n211)
          (by intro h; cases h) hw2 ()
        rw [show strictAdaptivityInstance.tree.parent n200 = n10 from hp2 0 0] at hS200
        rw [show strictAdaptivityInstance.tree.parent n201 = n10 from hp2 0 1] at hS201
        rw [show strictAdaptivityInstance.tree.parent n210 = n11 from hp2 1 0] at hS210
        rw [show strictAdaptivityInstance.tree.parent n211 = n11 from hp2 1 1] at hS211
        have hSub10 : (5 : ℝ) / 2 ≤ (1 / 2) * nodeCost strictAdaptivityInstance dec n10 +
            (1 / 4) * (nodeCost strictAdaptivityInstance dec n200 +
              nodeCost strictAdaptivityInstance dec n201) :=
          (Nat.eq_zero_or_pos (dec.S () n10)).elim
            (fun h0 ↦ by linarith [(b n10).1, (b n200).1, (b n201).2.2.1 hd201 (hS201.trans h0)])
            (fun hp ↦ by linarith [(b n10).2.1 hp, (b n200).2.1 (by rwa [hS200]),
              (b n201).2.2.2 hd201])
        have hSub11 : (4 : ℝ) ≤ (1 / 2) * nodeCost strictAdaptivityInstance dec n11 +
            (1 / 4) * (nodeCost strictAdaptivityInstance dec n210 +
              nodeCost strictAdaptivityInstance dec n211) :=
          (Nat.eq_zero_or_pos (dec.S () n11)).elim
            (fun h0 ↦ by linarith [(b n11).2.2.1 hd11 h0, (b n210).1,
              (b n211).2.2.1 hd211 (hS211.trans h0)])
            (fun hp ↦ by linarith [(b n11).2.1 hp, (b n210).2.1 (by rwa [hS210]),
              (b n211).2.2.2 hd211])
        linarith [(b n0).1, hSub10, hSub11]
  have hzT : strictAdaptivityInstance.zTSSP = 10 := by
    apply le_antisymm
    · let lvl : AdaptNode → Fin 2 := fun _ ↦ 0
      have hFeas : mkAdaptivityDecision lvl ∈ strictAdaptivityInstance.tsspFeasibleSet :=
        isScheduleFeasible_mkAdaptivityDecision lvl hw0 fun n hne ↦
          (hne (by unfold prevAdaptLevel; split_ifs <;> rfl)).elim
      have hVal : strictAdaptivityInstance.expectedTotalCost (mkAdaptivityDecision lvl) = 10 := by
        rw [expectedTotalCost_strictAdapt_eq]; simp only [nodeCost_strictAdapt_eq hFeas]
        norm_num [mkAdaptivityDecision, lvl, strictAdaptivityInstance,
          n0, n10, n11, n200, n201, n210, n211]
      exact hVal ▸ csInf_le (hBddM.mono (Set.image_mono (hSub.1.trans hSub.2.2))) ⟨_, hFeas, rfl⟩
    · refine le_csInf ((strictAdaptivityInstance.scheduleFeasibleSet_nonempty hCov hw0).image _)
        fun _ ⟨dec, hFeas, hEq⟩ ↦ hEq ▸ ?_
      have hEqS (n : AdaptNode) : dec.S () n = dec.S () n0 :=
        (strictAdaptivityInstance.tssp_activeLevel_eq_root hFeas () n).2
      let b := nodeCost_strictAdapt_bounds hFeas
      rw [expectedTotalCost_strictAdapt_eq]
      rcases Nat.eq_zero_or_pos (dec.S () n0) with hS0 | hSPos
      · linarith [(b n0).1, (b n10).1, (b n11).2.2.1 hd11 ((hEqS n11).trans hS0), (b n200).1,
          (b n201).2.2.1 hd201 ((hEqS n201).trans hS0), (b n210).1,
          (b n211).2.2.1 hd211 ((hEqS n211).trans hS0)]
      · linarith [(b n0).2.1 hSPos, (b n10).2.1 (by rwa [hEqS n10]),
          (b n11).2.1 (by rwa [hEqS n11]), (b n200).2.1 (by rwa [hEqS n200]),
          (b n201).2.1 (by rwa [hEqS n201]), (b n210).2.1 (by rwa [hEqS n210]),
          (b n211).2.1 (by rwa [hEqS n211])]
  exact ⟨hzM, hzP, hzT⟩

/-- Strict separation `zMSSP < zPAMSSP 2 < zTSSP` on `strictAdaptivityInstance`. -/
theorem zMSSP_lt_zPAMSSP_lt_zTSSP_strictAdaptivity :
    strictAdaptivityInstance.zMSSP < strictAdaptivityInstance.zPAMSSP 2 ∧
      strictAdaptivityInstance.zPAMSSP 2 < strictAdaptivityInstance.zTSSP := by
  obtain ⟨hzM, hzP, hzT⟩ := exact_values_strictAdaptivityInstance
  rw [hzM, hzP, hzT]; norm_num

/-- On `strictAdaptivityInstance`, `vpamsp 2 = 175 / 3`, strictly between `0` and `100`. -/
theorem vpamsp_two_strictAdaptivity_mem_Ioo :
    strictAdaptivityInstance.vpamsp 2 = 175 / 3 ∧
      0 < strictAdaptivityInstance.vpamsp 2 ∧ strictAdaptivityInstance.vpamsp 2 < 100 := by
  obtain ⟨hzM, hzP, hzT⟩ := exact_values_strictAdaptivityInstance
  rw [DSMMCPParams.vpamsp_def, hzM, hzP, hzT]; norm_num

/-- `strictAdaptivityInstance` satisfies stage-wise independence on `uniformBranchingTree 3 2`. -/
theorem strictAdaptivityInstance_isStagewiseIndependent :
    strictAdaptivityInstance.IsStagewiseIndependentUniform where
  tree_eq := rfl
  demand_indep m₁ m₂ h₁ h₂ hst hsh _ := by
    have hst_val : m₁.1.val = m₂.1.val := congrArg Fin.val hst
    have hlt := m₁.1.isLt
    by_cases h1 : m₁.1.val = 1
    · have h1' : m₂.1.val = 1 := by omega
      have hsh' : m₁.2 ⟨0, by omega⟩ = m₂.2 ⟨0, by omega⟩ := by
        simpa [h1, h1'] using hsh
      simp [strictAdaptivityInstance, h1, h1', hsh']
    · have h2 : m₁.1.val = 2 := by omega
      have h2' : m₂.1.val = 2 := by omega
      have hsh' : m₁.2 ⟨1, by omega⟩ = m₂.2 ⟨1, by omega⟩ := by
        simpa [h2, h2'] using hsh
      simp [strictAdaptivityInstance, h2, h2', hsh']
  throughput_indep _ _ _ _ _ _ _ := rfl
  capCost_indep _ _ _ _ _ _ _ _ _ := rfl
  relocCost_indep _ _ _ _ _ _ _ _ := rfl
  transCost_indep _ _ _ _ _ _ _ _ := rfl
  outsourceCost_indep _ _ _ _ _ _ := rfl

private lemma adaptNode_apply_zero_eq {x y : AdaptNode}
    (hxy : x = y) (hx : 0 < x.1.val) (hy : 0 < y.1.val) :
    x.2 ⟨0, hx⟩ = y.2 ⟨0, hy⟩ := by
  subst hxy
  rfl

/-- Concrete stage-wise independence instantiation on `strictAdaptivityInstance`:
(1) distinct stage-2 nodes `s200 ≠ s210` and `s201 ≠ s211` (with distinct parent histories)
inhabit `SubtreeIsomorphism` and have equal Bellman value functions `dpNodeVal`, and
(2) distinct stage-1 realizations `s10 ≠ s11` carrying different immediate demands (`0` vs `1`)
share the exact same expected cost-to-go function `expectedCostToGo`. -/
theorem strictAdaptivity_stagewise_nonvacuous :
    let s10 : Σ t : Fin 3, Fin t.val → Fin 2 := ⟨1, fun _ ↦ 0⟩
    let s11 : Σ t : Fin 3, Fin t.val → Fin 2 := ⟨1, fun _ ↦ 1⟩
    let s200 : Σ t : Fin 3, Fin t.val → Fin 2 := ⟨2, fun _ ↦ 0⟩
    let s210 : Σ t : Fin 3, Fin t.val → Fin 2 := ⟨2, fun i ↦ if i.val = 0 then 1 else 0⟩
    let s201 : Σ t : Fin 3, Fin t.val → Fin 2 := ⟨2, fun i ↦ if i.val = 0 then 0 else 1⟩
    let s211 : Σ t : Fin 3, Fin t.val → Fin 2 := ⟨2, fun _ ↦ 1⟩
    s10 ≠ s11 ∧ strictAdaptivityInstance.demand () s10 = 0 ∧
      strictAdaptivityInstance.demand () s11 = 1 ∧
      s200 ≠ s210 ∧ s201 ≠ s211 ∧
      Nonempty (strictAdaptivityInstance.SubtreeIsomorphism s200 s210) ∧
      Nonempty (strictAdaptivityInstance.SubtreeIsomorphism s201 s211) ∧
      (∀ w, strictAdaptivityInstance.dpNodeVal w s200 =
        strictAdaptivityInstance.dpNodeVal w s210) ∧
      (∀ w, strictAdaptivityInstance.dpNodeVal w s201 =
        strictAdaptivityInstance.dpNodeVal w s211) ∧
      (∀ w, strictAdaptivityInstance.expectedCostToGo w s10 =
        strictAdaptivityInstance.expectedCostToGo w s11) := by
  intro s10 s11 s200 s210 s201 s211
  have h10_11 : s10 ≠ s11 := fun h ↦ by
    have := adaptNode_apply_zero_eq h (by decide) (by decide); simp [s10, s11] at this
  have h200_210 : s200 ≠ s210 := fun h ↦ by
    have := adaptNode_apply_zero_eq h (by decide) (by decide); simp [s200, s210] at this
  have h201_211 : s201 ≠ s211 := fun h ↦ by
    have := adaptNode_apply_zero_eq h (by decide) (by decide); simp [s201, s211] at this
  let iso0 := strictAdaptivityInstance.subtreeIsomorphism_of_sameStageShock
    strictAdaptivityInstance_isStagewiseIndependent (x₁ := s200) (x₂ := s210)
    rfl (by decide) (by decide)
  let iso1 := strictAdaptivityInstance.subtreeIsomorphism_of_sameStageShock
    strictAdaptivityInstance_isStagewiseIndependent (x₁ := s201) (x₂ := s211)
    rfl (by decide) (by decide)
  refine ⟨h10_11, by simp [strictAdaptivityInstance, s10],
    by simp [strictAdaptivityInstance, s11], h200_210, h201_211, ⟨iso0⟩, ⟨iso1⟩,
    fun w ↦ strictAdaptivityInstance.dpNodeVal_eq_of_stagewiseIndependent w iso0,
    fun w ↦ strictAdaptivityInstance.dpNodeVal_eq_of_stagewiseIndependent w iso1,
    fun w ↦ strictAdaptivityInstance.expectedCostToGo_eq_of_sameStage
      strictAdaptivityInstance_isStagewiseIndependent w rfl⟩

end StrictAdaptivityWitness

/-! ### 2. Deterministic Counterpart Model and Chain Equivalence (Appendix G, eqs. 51–517) -/

/-- Deterministic counterpart parameters of DSMMCP over a `T`-period horizon with undisturbed
module throughput and deterministic period demands. -/
@[ext]
structure DeterministicDSMMCPParams (T : ℕ) (DemandLoc Facility Level : Type*)
    [NeZero T] [Fintype DemandLoc] [Fintype Facility] [Fintype Level] where
  /-- Feasible customer-facility service relation $\boldsymbol{IJ}$. -/
  servicePairs : DemandLoc → Facility → Prop
  /-- Feasible module deployment/relocation relation $\boldsymbol{JJ}$ on $\boldsymbol{J} \cup
  \{0\}$. -/
  relocPairs : Option Facility → Option Facility → Prop
  /-- Number of capacity modules $u_{j, l} \in \mathbb{N}$ at facility $j$ under level $l$. -/
  modulesAtLevel : Facility → Level → ℕ
  /-- Initial capacity level $v_j \in \boldsymbol{L}$ of facility $j$ prior to period $1$. -/
  initLevel : Facility → Level
  /-- Deterministic customer demand $d_{i, t}$ at location $i$ and period $t$. -/
  demand : DemandLoc → Fin T → ℝ
  /-- Nominal undisturbed throughput rate $k_{j, t}$ per module at facility $j$ and period $t$. -/
  throughput : Facility → Fin T → ℝ
  /-- Facility capacity-level transition cost $c^F_{j, l_1, l_2, t}$. -/
  capCost : Facility → Level → Level → Fin T → ℝ
  /-- Module deployment and relocation unit cost $c^A_{a, b, t}$ on $\boldsymbol{J} \cup \{0\}$. -/
  relocCost : Option Facility → Option Facility → Fin T → ℝ
  /-- Unit demand transportation cost $c^T_{i, j, t}$ from facility $j$ to location $i$. -/
  transCost : DemandLoc → Facility → Fin T → ℝ
  /-- Unit demand outsourcing penalty cost $c^O_t$ at period $t$. -/
  outsourceCost : Fin T → ℝ

/-- Multi-period deterministic decision tuple $(Y, F, S, X, R)$ indexed by `t : Fin T`. -/
@[ext]
structure DeterministicDecision (T : ℕ) (DemandLoc Facility Level : Type*) where
  /-- Binary capacity-level transition variable $Y_{j, l_1, l_2, t}$. -/
  Y : Facility → Level → Level → Fin T → ℝ
  /-- Nonnegative integer module relocation/rental/return flow $F_{a, b, t} \in \mathbb{N}$. -/
  F : Option Facility → Option Facility → Fin T → ℕ
  /-- Nonnegative integer number of deployed modules $S_{j, t} \in \mathbb{N}$. -/
  S : Facility → Fin T → ℕ
  /-- Continuous customer-demand assignment volume $X_{i, j, t} \in \mathbb{R}$. -/
  X : DemandLoc → Facility → Fin T → ℝ
  /-- Continuous outsourced demand volume $R_{j, t} \in \mathbb{R}$. -/
  R : Facility → Fin T → ℝ

section DeterministicModel

variable {T : ℕ} {DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- Net module inflow into facility `j` at period `t` along admissible arcs in `D.relocPairs`. -/
noncomputable def deterministicNetRelocInflow
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level)
    (dec : DeterministicDecision T DemandLoc Facility Level) (j : Facility) (t : Fin T) : ℝ :=
  (∑ a : Option Facility,
      @ite ℝ (D.relocPairs a (some j)) (Classical.propDecidable _) (dec.F a (some j) t : ℝ) 0) -
    (∑ b : Option Facility,
      @ite ℝ (D.relocPairs (some j) b) (Classical.propDecidable _) (dec.F (some j) b t : ℝ) 0)

/-- Single-period immediate cost of a deterministic decision at period `t`. -/
noncomputable def deterministicStageCost
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level)
    (dec : DeterministicDecision T DemandLoc Facility Level) (t : Fin T) : ℝ :=
  (∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, D.capCost j l₁ l₂ t * dec.Y j l₁ l₂ t) +
    (∑ a : Option Facility, ∑ b : Option Facility,
      @ite ℝ (D.relocPairs a b) (Classical.propDecidable _)
        (D.relocCost a b t * (dec.F a b t : ℝ)) 0) +
    (∑ i : DemandLoc, ∑ j : Facility,
      @ite ℝ (D.servicePairs i j) (Classical.propDecidable _)
        (D.transCost i j t * dec.X i j t) 0) +
    (∑ j : Facility, D.outsourceCost t * dec.R j t)

/-- Total multi-period deterministic cost objective (equation (51)). -/
noncomputable def DeterministicDSMMCPParams.deterministicTotalCost
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level)
    (dec : DeterministicDecision T DemandLoc Facility Level) : ℝ :=
  ∑ t : Fin T, deterministicStageCost D dec t

/-- Full constraint system of the deterministic DSMMCP counterpart under revision schedule `w`. -/
structure DeterministicDSMMCPParams.IsDeterministicFeasible
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level)
    (w : Fin T → ℝ) (dec : DeterministicDecision T DemandLoc Facility Level) : Prop where
  /-- Customer demand satisfaction at every location `i` and period `t`. -/
  demand_sat : ∀ i t, D.demand i t ≤
    ∑ j : Facility, @ite ℝ (D.servicePairs i j) (Classical.propDecidable _) (dec.X i j t) 0
  /-- Facility production plus outsourcing covers assigned customer demand. -/
  cap_outsource : ∀ j t,
    (∑ i : DemandLoc, @ite ℝ (D.servicePairs i j) (Classical.propDecidable _) (dec.X i j t) 0) ≤
      D.throughput j t * (dec.S j t : ℝ) + dec.R j t
  /-- Initial-period module flow conservation from `initLevel j`. -/
  flow_init : ∀ j, (dec.S j 0 : ℝ) =
    (D.modulesAtLevel j (D.initLevel j) : ℝ) + deterministicNetRelocInflow D dec j 0
  /-- Inter-period module flow conservation from period `t - 1` to `t ≠ 0`. -/
  flow_step : ∀ j (t : Fin T), t ≠ 0 →
    (dec.S j t : ℝ) = (dec.S j ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : ℝ) +
      deterministicNetRelocInflow D dec j t
  /-- Module count coupling $S_{j, t} = \sum_{l_1, l_2} u_{j, l_2} Y_{j, l_1, l_2, t}$. -/
  modules_link : ∀ j t, (dec.S j t : ℝ) =
    ∑ l₁ : Level, ∑ l₂ : Level, (D.modulesAtLevel j l₂ : ℝ) * dec.Y j l₁ l₂ t
  /-- Initial capacity-level transition from `initLevel j` at period `0`. -/
  init_transition : ∀ j, ∑ l : Level, dec.Y j (D.initLevel j) l 0 = 1
  /-- Consecutive capacity-level conservation between periods `t - 1` and `t ≠ 0`. -/
  level_conservation : ∀ j l (t : Fin T), t ≠ 0 →
    ∑ l₁ : Level, dec.Y j l₁ l ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ =
      ∑ l₂ : Level, dec.Y j l l₂ t
  /-- Exactly one transition pair `(l₁, l₂)` is selected per facility and period. -/
  unique_transition : ∀ j t, ∑ l₁ : Level, ∑ l₂ : Level, dec.Y j l₁ l₂ t = 1
  /-- Off-diagonal capacity-level transitions ($l_1 \neq l_2$) are bounded by $w_t$. -/
  revision_bound : ∀ j l₁ l₂ t, l₁ ≠ l₂ → dec.Y j l₁ l₂ t ≤ w t
  /-- Binary integrality $Y_{j, l_1, l_2, t} \in \{0, 1\}$. -/
  y_binary : ∀ j l₁ l₂ t, IsBinary (dec.Y j l₁ l₂ t)
  /-- Relocation flows vanish outside admissible pairs `relocPairs`. -/
  f_support : ∀ a b t, ¬ D.relocPairs a b → dec.F a b t = 0
  /-- Demand assignments vanish outside admissible service pairs `servicePairs`. -/
  x_support : ∀ i j t, ¬ D.servicePairs i j → dec.X i j t = 0
  /-- Nonnegativity of demand assignments $X_{i, j, t} \ge 0$. -/
  x_nonneg : ∀ i j t, 0 ≤ dec.X i j t
  /-- Nonnegativity of outsourced demand volumes $R_{j, t} \ge 0$. -/
  r_nonneg : ∀ j t, 0 ≤ dec.R j t

/-- Feasible set of the deterministic DSMMCP counterpart under revision schedule `w`. -/
def DeterministicDSMMCPParams.deterministicFeasibleSet
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level) (w : Fin T → ℝ) :
    Set (DeterministicDecision T DemandLoc Facility Level) :=
  {dec | D.IsDeterministicFeasible w dec}

@[simp, grind =]
theorem DeterministicDSMMCPParams.mem_deterministicFeasibleSet_iff
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level) (w : Fin T → ℝ)
    (dec : DeterministicDecision T DemandLoc Facility Level) :
    dec ∈ D.deterministicFeasibleSet w ↔ D.IsDeterministicFeasible w dec := Iff.rfl

/-- Optimal value of the deterministic DSMMCP counterpart under revision schedule `w`. -/
noncomputable def DeterministicDSMMCPParams.zDeterministic
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level) (w : Fin T → ℝ) : ℝ :=
  sInf (D.deterministicTotalCost '' D.deterministicFeasibleSet w)

/-- Canonical embedding of deterministic DSMMCP parameters over `deterministicChain T`. -/
def DeterministicDSMMCPParams.toStochasticChainParams
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level) :
    DSMMCPParams T (Fin T) DemandLoc Facility Level :=
  ⟨deterministicChain T, D.servicePairs, D.relocPairs, D.modulesAtLevel, D.initLevel,
    D.demand, D.throughput, D.capCost, D.relocCost, D.transCost, D.outsourceCost⟩

/-- Canonical conversion of a `DeterministicDecision` into a `DSMMCPDecision` on `Fin T`. -/
def DeterministicDecision.toStochasticDecision
    (dec : DeterministicDecision T DemandLoc Facility Level) :
    DSMMCPDecision (Fin T) DemandLoc Facility Level := ⟨dec.Y, dec.F, dec.S, dec.X, dec.R⟩

/-- Inverse conversion from a `DSMMCPDecision` on `Fin T` to a `DeterministicDecision`. -/
def DeterministicDecision.ofStochasticDecision
    (dec : DSMMCPDecision (Fin T) DemandLoc Facility Level) :
    DeterministicDecision T DemandLoc Facility Level := ⟨dec.Y, dec.F, dec.S, dec.X, dec.R⟩

/-- Bijection between deterministic multi-period decisions and stochastic decisions on `Fin T`. -/
def DeterministicDecision.equivStochasticDecision :
    DeterministicDecision T DemandLoc Facility Level ≃
      DSMMCPDecision (Fin T) DemandLoc Facility Level :=
  ⟨DeterministicDecision.toStochasticDecision, DeterministicDecision.ofStochasticDecision,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Expected total cost on `deterministicChain T` coincides with `deterministicTotalCost`. -/
@[simp, grind =]
theorem expectedTotalCost_toStochasticDecision
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level)
    (dec : DeterministicDecision T DemandLoc Facility Level) :
    D.toStochasticChainParams.expectedTotalCost dec.toStochasticDecision =
      D.deterministicTotalCost dec := by
  simp [DSMMCPParams.expectedTotalCost_def, DeterministicDSMMCPParams.deterministicTotalCost,
    DeterministicDSMMCPParams.toStochasticChainParams, DeterministicDecision.toStochasticDecision,
    nodeCost_def, deterministicStageCost]

/-- Exact equivalence between deterministic feasibility and schedule feasibility over
`deterministicChain T`. -/
theorem isDeterministicFeasible_iff
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level) (w : Fin T → ℝ)
    (dec : DeterministicDecision T DemandLoc Facility Level) :
    D.IsDeterministicFeasible w dec ↔
      D.toStochasticChainParams.IsScheduleFeasible w dec.toStochasticDecision := by
  constructor <;> intro h
  · refine ⟨h.demand_sat, h.cap_outsource, h.flow_init, fun j t ht ↦ ?_, h.modules_link,
      h.init_transition, fun j l t ht ↦ ?_, h.unique_transition, h.revision_bound, h.y_binary,
      h.f_support, h.x_support, h.x_nonneg, h.r_nonneg⟩
    · change _ = ((dec.S j ((deterministicChain T).parent t)) : ℝ) + _
      rw [parent_deterministicChain_of_ne_zero ht]; exact h.flow_step j t ht
    · change ∑ l₁ : Level, dec.Y j l₁ l ((deterministicChain T).parent t) = _
      rw [parent_deterministicChain_of_ne_zero ht]; exact h.level_conservation j l t ht
  · refine ⟨h.demand_sat, h.cap_outsource, h.flow_root, fun j t ht ↦ ?_, h.modules_link,
      h.init_transition, fun j l t ht ↦ ?_, h.unique_transition, h.revision_bound, h.y_binary,
      h.f_support, h.x_support, h.x_nonneg, h.r_nonneg⟩
    · have hStep := h.flow_step j t ht
      change _ = ((dec.S j ((deterministicChain T).parent t)) : ℝ) + _ at hStep
      rwa [parent_deterministicChain_of_ne_zero ht] at hStep
    · have hCons := h.level_conservation j l t ht
      change ∑ l₁ : Level, dec.Y j l₁ l ((deterministicChain T).parent t) = _ at hCons
      rwa [parent_deterministicChain_of_ne_zero ht] at hCons

/-- Optimal-value identity `D.zDeterministic w = D.toStochasticChainParams.zFixedSchedule w`. -/
theorem DeterministicDSMMCPParams.zDeterministic_eq_zFixedSchedule
    (D : DeterministicDSMMCPParams T DemandLoc Facility Level) (w : Fin T → ℝ) :
    D.zDeterministic w = D.toStochasticChainParams.zFixedSchedule w := by
  rw [DeterministicDSMMCPParams.zDeterministic, zFixedSchedule_def_local]
  congr 1; ext v
  simp only [Set.mem_image, DeterministicDSMMCPParams.mem_deterministicFeasibleSet_iff,
    DSMMCPParams.mem_scheduleFeasibleSet_iff]
  exact ⟨fun ⟨dec, hF, hE⟩ ↦ ⟨dec.toStochasticDecision, (isDeterministicFeasible_iff D w dec).mp hF,
      (expectedTotalCost_toStochasticDecision D dec).trans hE⟩,
    fun ⟨sdec, hF, hE⟩ ↦ ⟨DeterministicDecision.ofStochasticDecision sdec,
      (isDeterministicFeasible_iff D w _).mpr hF,
      (expectedTotalCost_toStochasticDecision D _).symm.trans hE⟩⟩

end DeterministicModel

/-! ### 3. Multi-Stage Value of the Stochastic Solution (`EV`, `EEV_t`, `RP`, `VSS_T`) -/

section ValueOfStochasticSolution

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- Expected customer demand $\sum_{n \in \mathcal{T}_t} p_n d_{i, n}$ at location `i` and stage
`t`, parameterizing the Expected Value (`EV`) deterministic counterpart. -/
noncomputable def DSMMCPParams.expectedStageDemand
    (P : DSMMCPParams T Node DemandLoc Facility Level) (i : DemandLoc) (t : Fin T) : ℝ :=
  ∑ n ∈ P.tree.stageNodes t, P.tree.prob n * P.demand i n

@[simp, grind =]
theorem DSMMCPParams.expectedStageDemand_zero
    (P : DSMMCPParams T Node DemandLoc Facility Level) (i : DemandLoc) :
    P.expectedStageDemand i 0 = P.demand i P.tree.root := by
  simp [DSMMCPParams.expectedStageDemand]

/-- Canonical Expected Value (`EV`) deterministic counterpart of `P` (Appendix F.3, line 1919 &
Appendix G, eqs. 51–517), replacing uncertain node demands by `P.expectedStageDemand`, taking
stage-expected cost coefficients, and using nominal undisturbed throughput `kNom`. -/
noncomputable def DSMMCPParams.evParams
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (kNom : Facility → Fin T → ℝ) :
    DeterministicDSMMCPParams T DemandLoc Facility Level where
  servicePairs := P.servicePairs
  relocPairs := P.relocPairs
  modulesAtLevel := P.modulesAtLevel
  initLevel := P.initLevel
  demand := P.expectedStageDemand
  throughput := kNom
  capCost j l₁ l₂ t := ∑ n ∈ P.tree.stageNodes t, P.tree.prob n * P.capCost j l₁ l₂ n
  relocCost a b t := ∑ n ∈ P.tree.stageNodes t, P.tree.prob n * P.relocCost a b n
  transCost i j t := ∑ n ∈ P.tree.stageNodes t, P.tree.prob n * P.transCost i j n
  outsourceCost t := ∑ n ∈ P.tree.stageNodes t, P.tree.prob n * P.outsourceCost n

/-- Expected Value (`EV`) optimal objective value of the deterministic counterpart `P.evParams kNom`
under revision schedule `w` (Section 5.4 & Appendix F.3, line 1919). -/
noncomputable def DSMMCPParams.evVal
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (kNom : Facility → Fin T → ℝ) (w : Fin T → ℝ) : ℝ :=
  (P.evParams kNom).zDeterministic w

theorem DSMMCPParams.evVal_def
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (kNom : Facility → Fin T → ℝ) (w : Fin T → ℝ) :
    P.evVal kNom w = (P.evParams kNom).zDeterministic w := rfl

/-- Feasible set for $EEV_t$ (`1`-indexed horizon parameter `t : ℕ`), fixing capacity-level state
decisions $Y_{j, l_1, l_2, n}$ across all nodes with `(stage n).val + 1 < t` (periods `1 .. t - 1`
in equation (40)). -/
def DSMMCPParams.eevFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (t : ℕ) (yBar : Facility → Level → Level → Fin T → ℝ) :
    Set (DSMMCPDecision Node DemandLoc Facility Level) :=
  {dec ∈ P.scheduleFeasibleSet w |
    ∀ j l₁ l₂ n, (P.tree.stage n).val + 1 < t → dec.Y j l₁ l₂ n = yBar j l₁ l₂ (P.tree.stage n)}

@[simp, grind =]
theorem DSMMCPParams.mem_eevFeasibleSet_iff
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (t : ℕ) (yBar : Facility → Level → Level → Fin T → ℝ)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) :
    dec ∈ P.eevFeasibleSet w t yBar ↔
      P.IsScheduleFeasible w dec ∧ ∀ j l₁ l₂ n, (P.tree.stage n).val + 1 < t →
        dec.Y j l₁ l₂ n = yBar j l₁ l₂ (P.tree.stage n) := Iff.rfl

theorem DSMMCPParams.eevFeasibleSet_subset_scheduleFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (t : ℕ) (yBar : Facility → Level → Level → Fin T → ℝ) :
    P.eevFeasibleSet w t yBar ⊆ P.scheduleFeasibleSet w := fun _ h ↦ h.1

/-- At `t = 1`, zero stages are fixed, so `eevFeasibleSet` equals `scheduleFeasibleSet`. -/
@[simp, grind =]
theorem DSMMCPParams.eevFeasibleSet_one
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (yBar : Facility → Level → Level → Fin T → ℝ) :
    P.eevFeasibleSet w 1 yBar = P.scheduleFeasibleSet w := by
  ext dec; simp only [DSMMCPParams.mem_eevFeasibleSet_iff,
    DSMMCPParams.mem_scheduleFeasibleSet_iff, and_iff_left_iff_imp]
  intro _ _ _ _ _ hlt; omega

/-- Fixing more initial periods `t₁ ≤ t₂` shrinks `eevFeasibleSet`. -/
theorem DSMMCPParams.eevFeasibleSet_antitone
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (yBar : Facility → Level → Level → Fin T → ℝ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    P.eevFeasibleSet w t₂ yBar ⊆ P.eevFeasibleSet w t₁ yBar :=
  fun _ ⟨hFeas, hFix⟩ ↦ ⟨hFeas, fun j l₁ l₂ n hlt ↦ hFix j l₁ l₂ n (lt_of_lt_of_le hlt ht)⟩

/-- Stage-`t` expectation of the expected-value solution (`EEV_t`). -/
noncomputable def DSMMCPParams.eevAtStage (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (t : ℕ) (yBar : Facility → Level → Level → Fin T → ℝ) : ℝ :=
  sInf (P.expectedTotalCost '' P.eevFeasibleSet w t yBar)

/-- Terminal expectation of the expected-value solution (`EEV_T`), fixing stages `1 .. T - 1`. -/
noncomputable def DSMMCPParams.eevVal (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (yBar : Facility → Level → Level → Fin T → ℝ) : ℝ := P.eevAtStage w T yBar

/-- Recourse problem optimal value (`RP`) of the stochastic model under revision schedule `w`. -/
noncomputable def DSMMCPParams.rpVal (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : ℝ := P.zFixedSchedule w

/-- Stage-`t` multi-stage Value of the Stochastic Solution `VSS_t = EEV_t - RP`. -/
noncomputable def DSMMCPParams.vssAtStage (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (t : ℕ) (yBar : Facility → Level → Level → Fin T → ℝ) : ℝ :=
  P.eevAtStage w t yBar - P.rpVal w

/-- Terminal multi-stage Value of the Stochastic Solution `VSS_T = EEV_T - RP`. -/
noncomputable def DSMMCPParams.vssVal (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (yBar : Facility → Level → Level → Fin T → ℝ) : ℝ :=
  P.eevVal w yBar - P.rpVal w

@[simp, grind =]
theorem DSMMCPParams.eevAtStage_one (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (yBar : Facility → Level → Level → Fin T → ℝ) :
    P.eevAtStage w 1 yBar = P.rpVal w := by
  simp [DSMMCPParams.eevAtStage, DSMMCPParams.rpVal, zFixedSchedule_def_local]

@[simp, grind =]
theorem DSMMCPParams.vssAtStage_one (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (yBar : Facility → Level → Level → Fin T → ℝ) :
    P.vssAtStage w 1 yBar = 0 := by simp [DSMMCPParams.vssAtStage]

/-- Stage monotonicity of `EEV_t`: fixing more stages `t₁ ≤ t₂` cannot decrease `eevAtStage`. -/
theorem DSMMCPParams.eevVal_mono
    (P : DSMMCPParams T Node DemandLoc Facility Level) (hCost : P.HasNonnegVariableCosts)
    (w : Fin T → ℝ) (yBar : Facility → Level → Level → Fin T → ℝ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (hNe : (P.eevFeasibleSet w t₂ yBar).Nonempty) :
    P.eevAtStage w t₁ yBar ≤ P.eevAtStage w t₂ yBar := by
  have hBddAll : BddBelow (P.expectedTotalCost '' P.scheduleFeasibleSet w) :=
    P.bddBelow_expectedTotalCost_of_nonnegVariableCosts hCost (P.scheduleFeasibleSet w)
      fun _ hdec ↦ ⟨hdec.y_binary, hdec.x_nonneg, hdec.r_nonneg⟩
  exact csInf_le_csInf
    (hBddAll.mono (Set.image_mono (P.eevFeasibleSet_subset_scheduleFeasibleSet w t₁ yBar)))
    (hNe.image _) (Set.image_mono (P.eevFeasibleSet_antitone w yBar ht))

/-- Stage monotonicity of `VSS_t`: `vssAtStage` is nondecreasing in `t₁ ≤ t₂`. -/
theorem DSMMCPParams.vssAtStage_mono
    (P : DSMMCPParams T Node DemandLoc Facility Level) (hCost : P.HasNonnegVariableCosts)
    (w : Fin T → ℝ) (yBar : Facility → Level → Level → Fin T → ℝ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (hNe : (P.eevFeasibleSet w t₂ yBar).Nonempty) :
    P.vssAtStage w t₁ yBar ≤ P.vssAtStage w t₂ yBar :=
  sub_le_sub_right (P.eevVal_mono hCost w yBar ht hNe) _

/-- The stochastic recourse problem value `RP` never exceeds `EEV_T`. -/
theorem DSMMCPParams.rpVal_le_eevVal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (hCost : P.HasNonnegVariableCosts)
    (w : Fin T → ℝ) (yBar : Facility → Level → Level → Fin T → ℝ)
    (hNe : (P.eevFeasibleSet w T yBar).Nonempty) :
    P.rpVal w ≤ P.eevVal w yBar :=
  P.eevAtStage_one w yBar ▸ P.eevVal_mono hCost w yBar NeZero.one_le hNe

/-- Nonnegativity of the Value of the Stochastic Solution (`0 ≤ VSS_T`). -/
theorem DSMMCPParams.vssVal_nonneg
    (P : DSMMCPParams T Node DemandLoc Facility Level) (hCost : P.HasNonnegVariableCosts)
    (w : Fin T → ℝ) (yBar : Facility → Level → Level → Fin T → ℝ)
    (hNe : (P.eevFeasibleSet w T yBar).Nonempty) :
    0 ≤ P.vssVal w yBar :=
  sub_nonneg.mpr (P.rpVal_le_eevVal hCost w yBar hNe)

end ValueOfStochasticSolution

section StrictVSSWitness

/-- Expected-value (`EV`) deterministic counterpart of `strictAdaptivityInstance`, replacing
uncertain node demands by `strictAdaptivityInstance.expectedStageDemand` (`0`, `1/2`, `1/2`). -/
noncomputable def strictAdaptivityEVParams : DeterministicDSMMCPParams 3 Unit Unit (Fin 2) :=
  ⟨fun _ _ ↦ True, fun _ _ ↦ True, fun _ l ↦ l.val, fun _ ↦ 0,
    strictAdaptivityInstance.expectedStageDemand, fun _ _ ↦ 1,
    fun _ _ l₂ _ ↦ if l₂ = 1 then 4 else 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ ↦ 10⟩

/-- `strictAdaptivityEVParams` coincides with `strictAdaptivityInstance.evParams (fun _ _ ↦ 1)`. -/
theorem strictAdaptivityEVParams_eq_evParams :
    strictAdaptivityEVParams = strictAdaptivityInstance.evParams (fun _ _ ↦ 1) := by
  have hSum (t : Fin 3) :
      ∑ n ∈ strictAdaptivityInstance.tree.stageNodes t, strictAdaptivityInstance.tree.prob n = 1 :=
    strictAdaptivityInstance.tree.sum_prob_stageNodes t
  ext
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change (if _ = 1 then (4 : ℝ) else 0) =
      ∑ n ∈ strictAdaptivityInstance.tree.stageNodes _,
        strictAdaptivityInstance.tree.prob n * (if _ = 1 then (4 : ℝ) else 0)
    rw [← Finset.sum_mul, hSum, one_mul]
  · change (0 : ℝ) = ∑ n ∈ strictAdaptivityInstance.tree.stageNodes _,
      strictAdaptivityInstance.tree.prob n * 0
    simp
  · change (0 : ℝ) = ∑ n ∈ strictAdaptivityInstance.tree.stageNodes _,
      strictAdaptivityInstance.tree.prob n * 0
    simp
  · change (10 : ℝ) = ∑ n ∈ strictAdaptivityInstance.tree.stageNodes _,
      strictAdaptivityInstance.tree.prob n * 10
    rw [← Finset.sum_mul, hSum, one_mul]

/-- Optimal deterministic `EV` decision for `strictAdaptivityEVParams`: remain closed at stage `0`
and operate at active capacity level `1` in stages `1` and `2` (`cost = 8`). -/
noncomputable def strictAdaptivityEVDecision : DeterministicDecision 3 Unit Unit (Fin 2) where
  Y _ l₁ l₂ t :=
    if t = 0 then (if l₁ = 0 ∧ l₂ = 0 then 1 else 0)
    else if t = 1 then (if l₁ = 0 ∧ l₂ = 1 then 1 else 0)
    else (if l₁ = 1 ∧ l₂ = 1 then 1 else 0)
  F a b t := if a = none ∧ b = some () ∧ t = 1 then 1 else 0
  S _ t := if t = 0 then 0 else 1
  X _ _ t := strictAdaptivityEVParams.demand () t
  R _ _ := 0

private lemma expectedStageDemand_strictAdaptivity :
    strictAdaptivityInstance.expectedStageDemand () 0 = 0 ∧
      strictAdaptivityInstance.expectedStageDemand () 1 = 1 / 2 ∧
      strictAdaptivityInstance.expectedStageDemand () 2 = 1 / 2 := by
  have hStageSum (t : Fin 3) : strictAdaptivityInstance.expectedStageDemand () t =
      ∑ n : AdaptNode, @ite ℝ (strictAdaptivityInstance.tree.stage n = t)
        (Classical.propDecidable _)
        (strictAdaptivityInstance.tree.prob n * strictAdaptivityInstance.demand () n) 0 := by
    rw [DSMMCPParams.expectedStageDemand, ScenarioTree.stageNodes_def, Finset.sum_filter]
  refine ⟨by rw [DSMMCPParams.expectedStageDemand_zero, root_eq_n0]; simp [strictAdaptivityInstance,
      n0], ?_, ?_⟩
  · rw [hStageSum 1, sum_adaptNode]
    norm_num [stage_strictAdapt, prob_strictAdapt, strictAdaptivityInstance,
      n0, n10, n11, n200, n201, n210, n211]
  · rw [hStageSum 2, sum_adaptNode]
    norm_num [stage_strictAdapt, prob_strictAdapt, strictAdaptivityInstance,
      n0, n10, n11, n200, n201, n210, n211]

/-- `strictAdaptivityEVDecision` is feasible and minimizes `strictAdaptivityEVParams` (`EV = 8`),
while fixing its state decisions in `strictAdaptivityInstance` yields `EEV_3 = 6 > RP = 4` and
strictly positive `VSS_3 = 2 > 0`. -/
theorem vssVal_pos_strictAdaptivityInstance :
    strictAdaptivityEVParams.IsDeterministicFeasible (msspSchedule 3) strictAdaptivityEVDecision ∧
      strictAdaptivityEVParams.zDeterministic (msspSchedule 3) = 8 ∧
      strictAdaptivityInstance.eevVal (msspSchedule 3) strictAdaptivityEVDecision.Y = 6 ∧
      strictAdaptivityInstance.vssVal (msspSchedule 3) strictAdaptivityEVDecision.Y = 2 ∧
      0 < strictAdaptivityInstance.vssVal (msspSchedule 3) strictAdaptivityEVDecision.Y := by
  obtain ⟨hd0, hd1, hd2⟩ := expectedStageDemand_strictAdaptivity
  have hDetFeas : strictAdaptivityEVParams.IsDeterministicFeasible (msspSchedule 3)
      strictAdaptivityEVDecision :=
    { demand_sat := fun _ t ↦ by simp [strictAdaptivityEVDecision, strictAdaptivityEVParams]
      cap_outsource := fun _ t ↦ by
        simp only [Fintype.sum_unique, strictAdaptivityEVDecision, strictAdaptivityEVParams,
          ↓reduceIte, one_mul, add_zero]
        rcases fin3_cases t with rfl | rfl | rfl <;> norm_num [hd0, hd1, hd2]
      flow_init := fun _ ↦ by
        simp [deterministicNetRelocInflow, strictAdaptivityEVDecision, strictAdaptivityEVParams]
      flow_step := fun _ t ht ↦ by
        rcases fin3_cases t with rfl | rfl | rfl
        · exact (ht rfl).elim
        · simp [deterministicNetRelocInflow, strictAdaptivityEVDecision, strictAdaptivityEVParams]
        · simp [deterministicNetRelocInflow, strictAdaptivityEVDecision, strictAdaptivityEVParams]
      modules_link := fun _ t ↦ by
        rcases fin3_cases t with rfl | rfl | rfl <;>
          (rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
           norm_num [strictAdaptivityEVDecision, strictAdaptivityEVParams])
      init_transition := fun _ ↦ by
        rw [Fin.sum_univ_two]; norm_num [strictAdaptivityEVDecision, strictAdaptivityEVParams]
      level_conservation := fun _ l t ht ↦ by
        rcases fin3_cases t with rfl | rfl | rfl
        · exact (ht rfl).elim
        · rcases fin2_cases l with rfl | rfl <;>
            (rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [strictAdaptivityEVDecision])
        · rcases fin2_cases l with rfl | rfl <;>
            (rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [strictAdaptivityEVDecision])
      unique_transition := fun _ t ↦ by
        rcases fin3_cases t with rfl | rfl | rfl <;>
          (rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
           norm_num [strictAdaptivityEVDecision])
      revision_bound := fun _ l₁ l₂ t _ ↦ by
        rcases fin3_cases t with rfl | rfl | rfl <;>
          rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl <;>
          norm_num [strictAdaptivityEVDecision, msspSchedule_apply]
      y_binary := fun _ l₁ l₂ t ↦ by
        rcases fin3_cases t with rfl | rfl | rfl <;>
          rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl <;>
          norm_num [strictAdaptivityEVDecision, isBinary_iff]
      f_support := fun _ _ _ hnot ↦ (hnot trivial).elim
      x_support := fun _ _ _ hnot ↦ (hnot trivial).elim
      x_nonneg := fun _ _ t ↦ by
        rcases fin3_cases t with rfl | rfl | rfl <;>
          norm_num [strictAdaptivityEVDecision, strictAdaptivityEVParams, hd0, hd1, hd2]
      r_nonneg := fun _ _ ↦ le_rfl }
  have hzEV : strictAdaptivityEVParams.zDeterministic (msspSchedule 3) = 8 := by
    rw [strictAdaptivityEVParams.zDeterministic_eq_zFixedSchedule]
    let Pch := strictAdaptivityEVParams.toStochasticChainParams
    have hBddCh := Pch.bddBelow_expectedTotalCost_msspFeasibleSet
      ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl,
        fun _ ↦ by norm_num [Pch, DeterministicDSMMCPParams.toStochasticChainParams,
          strictAdaptivityEVParams]⟩
    have hFeasCh := (isDeterministicFeasible_iff _ _ _).mp hDetFeas
    apply le_antisymm
    · have hObj : Pch.expectedTotalCost strictAdaptivityEVDecision.toStochasticDecision = 8 := by
        rw [expectedTotalCost_toStochasticDecision,
          DeterministicDSMMCPParams.deterministicTotalCost, Fin.sum_univ_three]
        simp [deterministicStageCost, Fin.sum_univ_two,
          strictAdaptivityEVDecision, strictAdaptivityEVParams]; norm_num
      exact hObj ▸ csInf_le hBddCh ⟨_, hFeasCh, rfl⟩
    · refine le_csInf ⟨_, _, hFeasCh, rfl⟩ fun _ ⟨sdec, hF, hEq⟩ ↦ hEq ▸ ?_
      let dec := DeterministicDecision.ofStochasticDecision sdec
      have hD : strictAdaptivityEVParams.IsDeterministicFeasible (msspSchedule 3) dec :=
        (isDeterministicFeasible_iff _ _ _).mpr hF
      change 8 ≤ Pch.expectedTotalCost dec.toStochasticDecision
      rw [expectedTotalCost_toStochasticDecision,
        DeterministicDSMMCPParams.deterministicTotalCost, Fin.sum_univ_three]
      have hSt (t : Fin 3) : deterministicStageCost strictAdaptivityEVParams dec t =
          4 * (dec.S () t : ℝ) + 10 * dec.R () t := by
        have hLink := hD.modules_link () t
        rw [deterministicStageCost]
        simp only [Fintype.sum_unique, strictAdaptivityEVParams] at hLink ⊢
        have hY : (∑ l₁ : Fin 2, ∑ l₂ : Fin 2, (if l₂ = 1 then (4 : ℝ) else 0) *
            dec.Y () l₁ l₂ t) = 4 * (dec.S () t : ℝ) := by
          rw [hLink, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
          rcases fin2_cases l₂ with rfl | rfl <;> norm_num
        rw [hY]; simp
      have hHalf (t : Fin 3) (hdt : strictAdaptivityInstance.expectedStageDemand () t = 1 / 2) :
          4 ≤ 4 * (dec.S () t : ℝ) + 10 * dec.R () t :=
        (Nat.eq_zero_or_pos (dec.S () t)).elim
          (fun hS0 ↦ by
            have hSat := hD.demand_sat () t; have hCap := hD.cap_outsource () t
            simp only [Fintype.sum_unique, strictAdaptivityEVParams, ↓reduceIte] at hSat hCap
            rw [hdt] at hSat; rw [hS0, Nat.cast_zero] at hCap ⊢; linarith)
          (fun hSPos ↦ by
            have hSc : (1 : ℝ) ≤ (dec.S () t : ℝ) := by exact_mod_cast hSPos
            linarith [hD.r_nonneg () t])
      rw [hSt 0, hSt 1, hSt 2]
      have hS0n : (0 : ℝ) ≤ (dec.S () 0 : ℝ) := Nat.cast_nonneg _
      linarith [hD.r_nonneg () 0, hHalf 1 hd1, hHalf 2 hd2]
  let lvl : AdaptNode → Fin 2 := fun x ↦
    if x.1.val = 1 then 1 else if hx2 : x.1.val = 2 then x.2 ⟨1, by omega⟩ else 0
  have hFeasM : strictAdaptivityInstance.IsScheduleFeasible (msspSchedule 3)
      (mkAdaptivityDecision lvl) :=
    isScheduleFeasible_mkAdaptivityDecision lvl
      (fun _ ↦ by norm_num [msspSchedule_apply]) (fun _ _ ↦ by norm_num [msspSchedule_apply])
  have hMemEEV : mkAdaptivityDecision lvl ∈
      strictAdaptivityInstance.eevFeasibleSet (msspSchedule 3) 3 strictAdaptivityEVDecision.Y := by
    refine ⟨hFeasM, fun _ l₁ l₂ ⟨t, f⟩ hlt ↦ ?_⟩
    rcases fin3_cases t with rfl | rfl | rfl
    · have hRoot : (⟨0, f⟩ : AdaptNode) = strictAdaptivityInstance.tree.root :=
        congrArg (Sigma.mk (0 : Fin 3)) (funext fun i ↦ i.elim0)
      rw [hRoot]; rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl <;>
        simp [mkAdaptivityDecision, prevAdaptLevel, root_eq_n0, lvl,
          strictAdaptivityEVDecision, n0]
    · have hNe1 : (⟨1, f⟩ : AdaptNode) ≠ strictAdaptivityInstance.tree.root := by
        rw [root_eq_n0]; intro h; cases h
      rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl <;>
        simp [mkAdaptivityDecision, prevAdaptLevel, hNe1, parent_stage1_strictAdapt,
          stage_strictAdapt, lvl, strictAdaptivityEVDecision, n0]
    · simp [stage_strictAdapt] at hlt
  have hEEV :
      strictAdaptivityInstance.eevVal (msspSchedule 3) strictAdaptivityEVDecision.Y = 6 := by
    apply le_antisymm
    · have hVal :
          strictAdaptivityInstance.expectedTotalCost (mkAdaptivityDecision lvl) = 6 := by
        rw [expectedTotalCost_strictAdapt_eq]; simp only [nodeCost_strictAdapt_eq hFeasM]
        norm_num [mkAdaptivityDecision, lvl, strictAdaptivityInstance,
          n0, n10, n11, n200, n201, n210, n211]
      have hSubEEV := strictAdaptivityInstance.eevFeasibleSet_subset_scheduleFeasibleSet
        (msspSchedule 3) 3 strictAdaptivityEVDecision.Y
      exact hVal ▸ csInf_le
        ((strictAdaptivityInstance.bddBelow_expectedTotalCost_msspFeasibleSet
          strictAdaptivityInstance_hasNonnegVariableCosts).mono (Set.image_mono hSubEEV))
        ⟨_, hMemEEV, rfl⟩
    · refine le_csInf ⟨_, _, hMemEEV, rfl⟩ fun _ ⟨dec, ⟨hFeas, hFix⟩, hEq⟩ ↦ hEq ▸ ?_
      have hS1 (n : AdaptNode) (hst : strictAdaptivityInstance.tree.stage n = 1) :
          dec.S () n = 1 := by
        have hlt : (strictAdaptivityInstance.tree.stage n).val + 1 < 3 := by rw [hst]; decide
        have hLink := hFeas.modules_link () n
        simp only [Fin.sum_univ_two, strictAdaptivityInstance] at hLink
        rw [hFix () 0 0 n hlt, hFix () 0 1 n hlt, hFix () 1 0 n hlt, hFix () 1 1 n hlt, hst]
          at hLink
        norm_num [strictAdaptivityEVDecision] at hLink; exact_mod_cast hLink
      let b := nodeCost_strictAdapt_bounds hFeas
      rw [expectedTotalCost_strictAdapt_eq]
      linarith [(b n0).1, (b n10).2.1 (by rw [hS1 n10 rfl]), (b n11).2.1 (by rw [hS1 n11 rfl]),
        (b n200).1, (b n201).2.2.2 (by simp [strictAdaptivityInstance, n201]), (b n210).1,
        (b n211).2.2.2 (by simp [strictAdaptivityInstance, n211])]
  have hVSS :
      strictAdaptivityInstance.vssVal (msspSchedule 3) strictAdaptivityEVDecision.Y = 2 := by
    rw [DSMMCPParams.vssVal, hEEV, DSMMCPParams.rpVal]
    change (6 : ℝ) - strictAdaptivityInstance.zMSSP = 2
    rw [exact_values_strictAdaptivityInstance.1]; norm_num
  exact ⟨hDetFeas, hzEV, hEEV, hVSS, by linarith⟩

end StrictVSSWitness

end

end Papers.arxiv_2601_11107
