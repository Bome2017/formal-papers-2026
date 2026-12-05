module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Walid Klibi, Benoit Montreuil,
"Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks",
arXiv:2601.11107 (v1), https://arxiv.org/abs/2601.11107. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_11107.PAMSSPModel
public import Papers.arxiv_2601_11107.ScenarioGeneration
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
# Economic Value of Modular and Mobile Capacity Planning (`VMM`, `VMoD`, `VMoB`)

This module formalizes the modularity and mobility feasible-set hierarchy, optimal-cost ordering,
additive economic value decomposition (`VMM = VMoD + VMoB`), and strict intended-domain separation
witnesses under standard Lean axioms for *Modular and Mobile Capacity Planning for Hyperconnected
Supply Chain Networks* (`arXiv:2601.11107v1`).

## Main declarations

- **Feasible sets and optimal values**:
  `Papers.arxiv_2601_11107.DSMMCPParams.modMobFeasibleSet`, `modNonMobFeasibleSet`,
  `nonModNonMobFeasibleSet`, `nonModNonMob_subset_modNonMob_subset_modMob`,
  `nonModNonMobFeasibleSet_nonempty`, `zModMob`, `zModNonMob`, `zNonModNonMob`, and
  `zModMob_le_zModNonMob_le_zNonModNonMob`.
- **Economic value metrics and strict separation**:
  `Papers.arxiv_2601_11107.DSMMCPParams.vmm`, `vmod`, `vmob`, `vmod_nonneg`, `vmob_nonneg`,
  `vmm_nonneg`, `vmm_eq_vmod_add_vmob`, `modMobSeparationInstance`,
  `vmod_and_vmob_modMobSeparationInstance`, and `exists_dsmmcp_pos_vmod_and_pos_vmob`.

## Source correspondence

- **Section 5.5 (, equations (32)–(34)) & Appendix F.4**:
  `DSMMCPParams.modMobFeasibleSet`, `modNonMobFeasibleSet`, `nonModNonMobFeasibleSet`, `zModMob`,
  `zModNonMob`, `zNonModNonMob`, `vmm`, `vmod`, `vmob`, `zModMob_le_zModNonMob_le_zNonModNonMob`,
  `vmm_eq_vmod_add_vmob`, `modMobSeparationInstance`, `vmod_and_vmob_modMobSeparationInstance`, and
  `exists_dsmmcp_pos_vmod_and_pos_vmob`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2601_11107

open Optimization

@[expose] public section

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> decide
private lemma msspSchedule_apply {T : ℕ} (t : Fin T) : msspSchedule T t = 1 := rfl

/-! ### 1. Modularity and mobility feasible-set hierarchy and value decomposition -/

section ModularityAndMobility

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- Modular and mobile feasible set (`Mod & Mob`). -/
def DSMMCPParams.modMobFeasibleSet (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : Set (DSMMCPDecision Node DemandLoc Facility Level) := P.scheduleFeasibleSet w

/-- Modular and non-mobile feasible set (`Mod & Non-mob`), forbidding inter-facility module
relocation `some j → some j'` while allowing depot rental and return. -/
def DSMMCPParams.modNonMobFeasibleSet (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : Set (DSMMCPDecision Node DemandLoc Facility Level) :=
  {dec ∈ P.scheduleFeasibleSet w | ∀ j j' : Facility, ∀ n : Node, dec.F (some j) (some j') n = 0}

/-- Non-modular and non-mobile feasible set (`Non-mod & Non-mob`), forbidding inter-facility module
relocation and holding facility capacity levels static after initial stage-`1` setup. -/
def DSMMCPParams.nonModNonMobFeasibleSet (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : Set (DSMMCPDecision Node DemandLoc Facility Level) :=
  {dec ∈ P.modNonMobFeasibleSet w |
    ∀ j : Facility, ∀ l₁ l₂ : Level, ∀ n : Node, n ≠ P.tree.root → l₁ ≠ l₂ → dec.Y j l₁ l₂ n = 0}

/-- Feasible-set nesting `Non-mod & Non-mob ⊆ Mod & Non-mob ⊆ Mod & Mob`. -/
theorem DSMMCPParams.nonModNonMob_subset_modNonMob_subset_modMob
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) :
    P.nonModNonMobFeasibleSet w ⊆ P.modNonMobFeasibleSet w ∧
      P.modNonMobFeasibleSet w ⊆ P.modMobFeasibleSet w :=
  ⟨fun _ h ↦ h.1, fun _ h ↦ h.1⟩

/-- `stationaryOutsourcingDecision` belongs to `nonModNonMobFeasibleSet` under `w ≥ 0`. -/
theorem DSMMCPParams.stationaryOutsourcingDecision_mem_nonModNonMobFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) (hCov : P.HasCompleteServiceCoverage)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) :
    P.stationaryOutsourcingDecision hCov ∈ P.nonModNonMobFeasibleSet w := by
  classical
  refine ⟨⟨P.isScheduleFeasible_stationaryOutsourcingDecision hCov hw, fun _ _ _ ↦ rfl⟩,
    fun j l₁ l₂ n _ hne ↦ ?_⟩
  change (if l₁ = P.initLevel j ∧ l₂ = P.initLevel j then (1 : ℝ) else 0) = 0
  rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hne rfl).elim

/-- Under `HasCompleteServiceCoverage`, `nonModNonMobFeasibleSet P w` is nonempty for `w ≥ 0`. -/
theorem DSMMCPParams.nonModNonMobFeasibleSet_nonempty
    (P : DSMMCPParams T Node DemandLoc Facility Level) (hCov : P.HasCompleteServiceCoverage)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) : (P.nonModNonMobFeasibleSet w).Nonempty :=
  ⟨P.stationaryOutsourcingDecision hCov,
    P.stationaryOutsourcingDecision_mem_nonModNonMobFeasibleSet hCov hw⟩

/-- Optimal value $z^*_{\text{Mod\&Mob}}$ of the modular and mobile design. -/
noncomputable def DSMMCPParams.zModMob (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : ℝ := sInf (P.expectedTotalCost '' P.modMobFeasibleSet w)

/-- Optimal value $z^*_{\text{Mod\&Non-mob}}$ of the modular and non-mobile design. -/
noncomputable def DSMMCPParams.zModNonMob (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : ℝ := sInf (P.expectedTotalCost '' P.modNonMobFeasibleSet w)

/-- Optimal value $z^*_{\text{Non-mod\&Non-mob}}$ of the static non-modular, non-mobile baseline. -/
noncomputable def DSMMCPParams.zNonModNonMob (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : ℝ := sInf (P.expectedTotalCost '' P.nonModNonMobFeasibleSet w)

/-- Value of Modular Mobility (`VMM`, equation (32)). -/
noncomputable def DSMMCPParams.vmm (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : ℝ := P.zNonModNonMob w - P.zModMob w

/-- Value of Modularity (`VMoD`, equation (33)). -/
noncomputable def DSMMCPParams.vmod (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : ℝ := P.zNonModNonMob w - P.zModNonMob w

/-- Value of Mobility (`VMoB`, equation (34)). -/
noncomputable def DSMMCPParams.vmob (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : ℝ := P.zModNonMob w - P.zModMob w

/-- Optimal-cost ordering `zModMob ≤ zModNonMob ≤ zNonModNonMob`. -/
theorem DSMMCPParams.zModMob_le_zModNonMob_le_zNonModNonMob
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) :
    P.zModMob w ≤ P.zModNonMob w ∧ P.zModNonMob w ≤ P.zNonModNonMob w := by
  obtain ⟨hSub₁, hSub₂⟩ := P.nonModNonMob_subset_modNonMob_subset_modMob w
  have hNe₀ := P.nonModNonMobFeasibleSet_nonempty hCov hw
  have hBdd₂ : BddBelow (P.expectedTotalCost '' P.modMobFeasibleSet w) :=
    P.bddBelow_expectedTotalCost_of_nonnegVariableCosts hCost (P.modMobFeasibleSet w)
      fun _ hdec ↦ ⟨hdec.y_binary, hdec.x_nonneg, hdec.r_nonneg⟩
  exact ⟨csInf_le_csInf hBdd₂ ((hNe₀.mono hSub₁).image _) (Set.image_mono hSub₂),
    csInf_le_csInf (hBdd₂.mono (Set.image_mono hSub₂)) (hNe₀.image _) (Set.image_mono hSub₁)⟩

/-- Nonnegativity of `VMoD` under complete service coverage and nonnegative variable costs. -/
theorem DSMMCPParams.vmod_nonneg (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) : 0 ≤ P.vmod w :=
  sub_nonneg.mpr (P.zModMob_le_zModNonMob_le_zNonModNonMob hCov hCost hw).2

/-- Nonnegativity of `VMoB` under complete service coverage and nonnegative variable costs. -/
theorem DSMMCPParams.vmob_nonneg (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) : 0 ≤ P.vmob w :=
  sub_nonneg.mpr (P.zModMob_le_zModNonMob_le_zNonModNonMob hCov hCost hw).1

/-- Nonnegativity of `VMM` under complete service coverage and nonnegative variable costs. -/
theorem DSMMCPParams.vmm_nonneg (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) : 0 ≤ P.vmm w := by
  have h := P.zModMob_le_zModNonMob_le_zNonModNonMob hCov hCost hw
  rw [DSMMCPParams.vmm]; linarith [h.1, h.2]

/-- Exact additive decomposition `VMM = VMoD + VMoB`. -/
theorem DSMMCPParams.vmm_eq_vmod_add_vmob (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) : P.vmm w = P.vmod w + P.vmob w := by
  unfold DSMMCPParams.vmm DSMMCPParams.vmod DSMMCPParams.vmob; ring

end ModularityAndMobility

/-! ### 2. Strictly positive modularity and mobility separation witness -/

section StrictModMobWitness

/-- Concrete 2-stage, 2-facility, 2-level DSMMCP instance with spatially shifting demand `(1, 0)`
at stage `0` and `(0, 1)` at stage `1`, depot rent/return `3`, inter-facility relocation `1`,
active operating cost `3`, and outsourcing penalty `20`. -/
def modMobSeparationInstance : DSMMCPParams 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  tree := deterministicChain 2
  servicePairs i j := i = j
  relocPairs _ _ := True
  modulesAtLevel _ l := l.val
  initLevel _ := 0
  demand i t := if i = t then 1 else 0
  throughput _ _ := 1
  capCost _ _ l₂ _ := if l₂ = 1 then 3 else 0
  relocCost a b _ := moduleRelocationCost 3 3 (fun _ _ ↦ 1) a b
  transCost _ _ _ := 0
  outsourceCost _ := 20

/-- `modMobSeparationInstance` satisfies `HasCompleteServiceCoverage`. -/
theorem modMobSeparationInstance_hasCompleteServiceCoverage :
    modMobSeparationInstance.HasCompleteServiceCoverage := fun i ↦ ⟨i, rfl⟩

/-- `modMobSeparationInstance` satisfies `HasNonnegVariableCosts`. -/
theorem modMobSeparationInstance_hasNonnegVariableCosts :
    modMobSeparationInstance.HasNonnegVariableCosts := by
  refine ⟨fun a b _ ↦ ?_, fun _ _ _ ↦ le_rfl, fun _ ↦ by norm_num [modMobSeparationInstance]⟩
  cases a <;> cases b <;> simp [modMobSeparationInstance]

private lemma parent_modMobSep_one : modMobSeparationInstance.tree.parent 1 = 0 := rfl

private def mkTwoFacDec (lvl : Fin 2 → Fin 2 → Fin 2)
    (F : Option (Fin 2) → Option (Fin 2) → Fin 2 → ℕ) :
    DSMMCPDecision (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  Y j l₁ l₂ t := if l₁ = (if t = 0 then 0 else lvl j 0) ∧ l₂ = lvl j t then 1 else 0
  F := F
  S j t := (lvl j t).val
  X i j t := if i = j ∧ i = t then 1 else 0
  R _ _ := 0

private lemma isFeas_mkTwoFacDec (lvl : Fin 2 → Fin 2 → Fin 2)
    (F : Option (Fin 2) → Option (Fin 2) → Fin 2 → ℕ)
    (hDiag : ∀ j : Fin 2, lvl j j = 1)
    (hFl0 : ∀ j : Fin 2, ((lvl j 0).val : ℝ) =
      netRelocInflow modMobSeparationInstance (mkTwoFacDec lvl F) j 0)
    (hFl1 : ∀ j : Fin 2, ((lvl j 1).val : ℝ) = ((lvl j 0).val : ℝ) +
      netRelocInflow modMobSeparationInstance (mkTwoFacDec lvl F) j 1) :
    modMobSeparationInstance.IsScheduleFeasible (msspSchedule 2) (mkTwoFacDec lvl F) :=
  { demand_sat := fun i t ↦ by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases t with rfl | rfl <;>
        norm_num [Fin.sum_univ_two, mkTwoFacDec, modMobSeparationInstance]
    cap_outsource := fun j t ↦ by
      rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases t with rfl | rfl <;>
        norm_num [Fin.sum_univ_two, mkTwoFacDec, modMobSeparationInstance, hDiag 0, hDiag 1]
    flow_root := fun j ↦ by simpa [mkTwoFacDec, modMobSeparationInstance] using hFl0 j
    flow_step := fun j t ht ↦ by
      rcases fin2_cases t with rfl | rfl
      · exact (ht rfl).elim
      · rw [parent_modMobSep_one]; simpa [mkTwoFacDec] using hFl1 j
    modules_link := fun j t ↦ by
      rcases fin2_cases t with rfl | rfl <;> rcases fin2_cases (lvl j 0) with h0 | h0 <;>
        rcases fin2_cases (lvl j 1) with h1 | h1 <;>
        (rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
         norm_num [mkTwoFacDec, modMobSeparationInstance, h0, h1])
    init_transition := fun j ↦ by
      rcases fin2_cases (lvl j 0) with h0 | h0 <;>
        (rw [Fin.sum_univ_two]; norm_num [mkTwoFacDec, modMobSeparationInstance, h0])
    level_conservation := fun j l t ht ↦ by
      rcases fin2_cases t with rfl | rfl
      · exact (ht rfl).elim
      · rcases fin2_cases l with rfl | rfl <;> rcases fin2_cases (lvl j 0) with h0 | h0 <;>
          rcases fin2_cases (lvl j 1) with h1 | h1 <;>
          (rw [parent_modMobSep_one, Fin.sum_univ_two, Fin.sum_univ_two]
           norm_num [mkTwoFacDec, h0, h1])
    unique_transition := fun j t ↦ by
      rcases fin2_cases t with rfl | rfl <;> rcases fin2_cases (lvl j 0) with h0 | h0 <;>
        rcases fin2_cases (lvl j 1) with h1 | h1 <;>
        (rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
         norm_num [mkTwoFacDec, h0, h1])
    revision_bound := fun _ _ _ _ _ ↦ by
      dsimp [mkTwoFacDec]; split_ifs <;> norm_num [msspSchedule_apply]
    y_binary := fun j l₁ l₂ t ↦ by
      rcases fin2_cases t with rfl | rfl <;> rcases fin2_cases l₁ with rfl | rfl <;>
        rcases fin2_cases l₂ with rfl | rfl <;> rcases fin2_cases (lvl j 0) with h0 | h0 <;>
        rcases fin2_cases (lvl j 1) with h1 | h1 <;>
        norm_num [mkTwoFacDec, isBinary_iff, h0, h1]
    f_support := fun _ _ _ hnot ↦ (hnot trivial).elim
    x_support := fun i j t hnot ↦ by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        first | exact (hnot rfl).elim | simp [mkTwoFacDec]
    x_nonneg := fun _ _ _ ↦ by dsimp [mkTwoFacDec]; split_ifs <;> norm_num
    r_nonneg := fun _ _ ↦ le_rfl }

private lemma nodeCost_modMobSep_eq {w : Fin 2 → ℝ}
    {dec : DSMMCPDecision (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hFeas : modMobSeparationInstance.IsScheduleFeasible w dec) (t : Fin 2) :
    nodeCost modMobSeparationInstance dec t =
      3 * ((dec.S 0 t : ℝ) + (dec.S 1 t : ℝ)) +
        3 * ((dec.F none (some 0) t : ℝ) + (dec.F none (some 1) t : ℝ) +
          (dec.F (some 0) none t : ℝ) + (dec.F (some 1) none t : ℝ)) +
        ((dec.F (some 0) (some 0) t : ℝ) + (dec.F (some 0) (some 1) t : ℝ) +
          (dec.F (some 1) (some 0) t : ℝ) + (dec.F (some 1) (some 1) t : ℝ)) +
        20 * (dec.R 0 t + dec.R 1 t) := by
  have hY (j : Fin 2) : (∑ l₁ : Fin 2, ∑ l₂ : Fin 2,
      modMobSeparationInstance.capCost j l₁ l₂ t * dec.Y j l₁ l₂ t) = 3 * (dec.S j t : ℝ) := by
    rw [hFeas.modules_link j t, Finset.mul_sum]; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rcases fin2_cases l₂ with rfl | rfl <;> norm_num [modMobSeparationInstance]
  rw [nodeCost_def, Fin.sum_univ_two, hY 0, hY 1]
  simp [Fintype.sum_option, Fin.sum_univ_two, modMobSeparationInstance]; ring

private lemma lower_helper_modMobSep {w : Fin 2 → ℝ}
    {dec : DSMMCPDecision (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hFeas : modMobSeparationInstance.IsScheduleFeasible w dec) :
    20 ≤ modMobSeparationInstance.expectedTotalCost dec ∨
      ((1 : ℝ) ≤ (dec.S 0 0 : ℝ) ∧ (1 : ℝ) ≤ (dec.S 1 1 : ℝ) ∧
        (dec.S 0 0 : ℝ) = (dec.F none (some 0) 0 : ℝ) + (dec.F (some 1) (some 0) 0 : ℝ) -
          (dec.F (some 0) none 0 : ℝ) - (dec.F (some 0) (some 1) 0 : ℝ) ∧
        (dec.S 1 0 : ℝ) = (dec.F none (some 1) 0 : ℝ) + (dec.F (some 0) (some 1) 0 : ℝ) -
          (dec.F (some 1) none 0 : ℝ) - (dec.F (some 1) (some 0) 0 : ℝ) ∧
        (dec.S 0 1 : ℝ) = (dec.S 0 0 : ℝ) + (dec.F none (some 0) 1 : ℝ) +
          (dec.F (some 1) (some 0) 1 : ℝ) - (dec.F (some 0) none 1 : ℝ) -
          (dec.F (some 0) (some 1) 1 : ℝ) ∧
        (dec.S 1 1 : ℝ) = (dec.S 1 0 : ℝ) + (dec.F none (some 1) 1 : ℝ) +
          (dec.F (some 0) (some 1) 1 : ℝ) - (dec.F (some 1) none 1 : ℝ) -
          (dec.F (some 1) (some 0) 1 : ℝ) ∧
        3 * ((dec.S 0 0 : ℝ) + (dec.S 1 0 : ℝ) + (dec.S 0 1 : ℝ) + (dec.S 1 1 : ℝ)) +
          3 * ((dec.F none (some 0) 0 : ℝ) + (dec.F none (some 1) 0 : ℝ) +
            (dec.F (some 0) none 0 : ℝ) + (dec.F none (some 0) 1 : ℝ) +
            (dec.F none (some 1) 1 : ℝ) + (dec.F (some 0) none 1 : ℝ)) +
          ((dec.F (some 0) (some 1) 0 : ℝ) + (dec.F (some 0) (some 1) 1 : ℝ)) ≤
            modMobSeparationInstance.expectedTotalCost dec) := by
  have hProb (t : Fin 2) : modMobSeparationInstance.tree.prob t = 1 := rfl
  have hTot : modMobSeparationInstance.expectedTotalCost dec =
      nodeCost modMobSeparationInstance dec 0 + nodeCost modMobSeparationInstance dec 1 := by
    rw [DSMMCPParams.expectedTotalCost_def, Fin.sum_univ_two, hProb 0, hProb 1]; ring
  have hFn : ∀ a b t, (0 : ℝ) ≤ (dec.F a b t : ℝ) := fun _ _ _ ↦ Nat.cast_nonneg _
  have hSn : ∀ j t, (0 : ℝ) ≤ (dec.S j t : ℝ) := fun _ _ ↦ Nat.cast_nonneg _
  have hOutZero (j : Fin 2) (hS0 : dec.S j j = 0) :
      20 ≤ modMobSeparationInstance.expectedTotalCost dec := by
    have hSat := hFeas.demand_sat j j; have hCap := hFeas.cap_outsource j j
    have h1R : 1 ≤ dec.R j j := by
      rcases fin2_cases j with rfl | rfl <;>
        (rw [Fin.sum_univ_two] at hSat hCap; simp only [modMobSeparationInstance] at hSat hCap
         rw [hS0] at hCap; norm_num at hSat hCap; linarith)
    have hGeR (t : Fin 2) : 20 * (dec.R 0 t + dec.R 1 t) ≤
        nodeCost modMobSeparationInstance dec t := by
      rw [nodeCost_modMobSep_eq hFeas t]
      linarith [hSn 0 t, hSn 1 t, hFn none (some 0) t, hFn none (some 1) t, hFn (some 0) none t,
        hFn (some 1) none t, hFn (some 0) (some 0) t, hFn (some 0) (some 1) t,
        hFn (some 1) (some 0) t, hFn (some 1) (some 1) t]
    rw [hTot]
    have hG0 := hGeR 0; have hG1 := hGeR 1
    have hR00 := hFeas.r_nonneg 0 0; have hR10 := hFeas.r_nonneg 1 0
    have hR01 := hFeas.r_nonneg 0 1; have hR11 := hFeas.r_nonneg 1 1
    rcases fin2_cases j with rfl | rfl <;> linarith
  rcases Nat.eq_zero_or_pos (dec.S 0 0) with h00 | h00P
  · exact Or.inl (hOutZero 0 h00)
  · rcases Nat.eq_zero_or_pos (dec.S 1 1) with h11 | h11P
    · exact Or.inl (hOutZero 1 h11)
    · right
      have hRp : ∀ a b, modMobSeparationInstance.relocPairs a b := fun _ _ ↦ trivial
      have hRootEq : modMobSeparationInstance.tree.root = 0 := rfl
      have hInit0 (j : Fin 2) :
          (modMobSeparationInstance.modulesAtLevel j
            (modMobSeparationInstance.initLevel j) : ℝ) = 0 := by
        norm_num [modMobSeparationInstance]
      have hFl00 := hFeas.flow_root 0; have hFl10 := hFeas.flow_root 1
      have hFl01 := hFeas.flow_step 0 1 (by decide); have hFl11 := hFeas.flow_step 1 1 (by decide)
      rw [hRootEq, hInit0] at hFl00 hFl10
      rw [parent_modMobSep_one] at hFl01 hFl11
      simp only [netRelocInflow_def, Fintype.sum_option, Fin.sum_univ_two, hRp, ↓reduceIte]
        at hFl00 hFl10 hFl01 hFl11
      refine ⟨by exact_mod_cast h00P, by exact_mod_cast h11P, by linarith, by linarith,
        by linarith, by linarith, ?_⟩
      rw [hTot, nodeCost_modMobSep_eq hFeas 0, nodeCost_modMobSep_eq hFeas 1]
      linarith [hFeas.r_nonneg 0 0, hFeas.r_nonneg 1 0, hFeas.r_nonneg 0 1, hFeas.r_nonneg 1 1,
        hFn (some 1) none 0, hFn (some 0) (some 0) 0, hFn (some 1) (some 0) 0,
        hFn (some 1) (some 1) 0, hFn (some 1) none 1, hFn (some 0) (some 0) 1,
        hFn (some 1) (some 0) 1, hFn (some 1) (some 1) 1]

/-- Exact optimal costs `zModMob = 10`, `zModNonMob = 15`, and `zNonModNonMob = 18` on
`modMobSeparationInstance`, yielding `vmod = 3`, `vmob = 5`, and `vmm = 8`. -/
theorem vmod_and_vmob_modMobSeparationInstance :
    modMobSeparationInstance.zModMob (msspSchedule 2) = 10 ∧
      modMobSeparationInstance.zModNonMob (msspSchedule 2) = 15 ∧
      modMobSeparationInstance.zNonModNonMob (msspSchedule 2) = 18 ∧
      modMobSeparationInstance.vmod (msspSchedule 2) = 3 ∧
      modMobSeparationInstance.vmob (msspSchedule 2) = 5 ∧
      modMobSeparationInstance.vmm (msspSchedule 2) = 8 := by
  have hw0 : ∀ t : Fin 2, 0 ≤ msspSchedule 2 t := fun _ ↦ by norm_num [msspSchedule_apply]
  obtain ⟨hSub₁, hSub₂⟩ :=
    modMobSeparationInstance.nonModNonMob_subset_modNonMob_subset_modMob (msspSchedule 2)
  have hBdd₂ : BddBelow (modMobSeparationInstance.expectedTotalCost ''
      modMobSeparationInstance.modMobFeasibleSet (msspSchedule 2)) :=
    modMobSeparationInstance.bddBelow_expectedTotalCost_of_nonnegVariableCosts
      modMobSeparationInstance_hasNonnegVariableCosts _
      fun _ hdec ↦ ⟨hdec.y_binary, hdec.x_nonneg, hdec.r_nonneg⟩
  have hNe₀ := modMobSeparationInstance.nonModNonMobFeasibleSet_nonempty
    modMobSeparationInstance_hasCompleteServiceCoverage hw0
  have hInflow (lvl : Fin 2 → Fin 2 → Fin 2)
      (F : Option (Fin 2) → Option (Fin 2) → Fin 2 → ℕ) (j t : Fin 2) :
      netRelocInflow modMobSeparationInstance (mkTwoFacDec lvl F) j t =
        ((F none (some j) t : ℝ) +
          ((F (some 0) (some j) t : ℝ) + (F (some 1) (some j) t : ℝ))) -
        ((F (some j) none t : ℝ) +
          ((F (some j) (some 0) t : ℝ) + (F (some j) (some 1) t : ℝ))) := by
    have hRp : ∀ a b, modMobSeparationInstance.relocPairs a b := fun _ _ ↦ trivial
    simp only [netRelocInflow_def, Fintype.sum_option, Fin.sum_univ_two, hRp, ↓reduceIte,
      mkTwoFacDec]
  have hzMM : modMobSeparationInstance.zModMob (msspSchedule 2) = 10 := by
    apply le_antisymm
    · let decMM := mkTwoFacDec (fun j t ↦ if j = t then 1 else 0)
        (fun a b t ↦ if t = 0 ∧ a = none ∧ b = some 0 then 1
          else if t = 1 ∧ a = some 0 ∧ b = some 1 then 1 else 0)
      have hFeas : decMM ∈ modMobSeparationInstance.modMobFeasibleSet (msspSchedule 2) :=
        isFeas_mkTwoFacDec _ _ (fun j ↦ by simp)
          (fun j ↦ by rcases fin2_cases j with rfl | rfl <;> (rw [hInflow]; norm_num))
          (fun j ↦ by rcases fin2_cases j with rfl | rfl <;> (rw [hInflow]; norm_num))
      have hVal : modMobSeparationInstance.expectedTotalCost decMM = 10 := by
        rw [DSMMCPParams.expectedTotalCost_def, Fin.sum_univ_two, nodeCost_modMobSep_eq hFeas 0,
          nodeCost_modMobSep_eq hFeas 1]
        norm_num [decMM, mkTwoFacDec, modMobSeparationInstance]
      exact hVal ▸ csInf_le hBdd₂ ⟨decMM, hFeas, rfl⟩
    · refine le_csInf ((hNe₀.mono (hSub₁.trans hSub₂)).image _) fun _ ⟨dec, hFeas, hEq⟩ ↦ hEq ▸ ?_
      rcases lower_helper_modMobSep hFeas with h20 | ⟨h1, h2, hF00, hF10, _, hF11, hBnd⟩
      · linarith
      · have hFn : ∀ a b t, (0 : ℝ) ≤ (dec.F a b t : ℝ) := fun _ _ _ ↦ Nat.cast_nonneg _
        have hSn : ∀ j t, (0 : ℝ) ≤ (dec.S j t : ℝ) := fun _ _ ↦ Nat.cast_nonneg _
        rcases Nat.eq_zero_or_pos (dec.S 1 0) with hS10 | hS10P
        · rw [hS10, Nat.cast_zero] at hF10 hF11 hBnd
          linarith [hSn 0 1, hFn none (some 0) 0, hFn none (some 1) 0, hFn (some 0) none 0,
            hFn (some 1) none 0, hFn (some 0) (some 1) 0, hFn (some 1) (some 0) 0,
            hFn none (some 0) 1, hFn none (some 1) 1, hFn (some 0) none 1, hFn (some 1) none 1,
            hFn (some 0) (some 1) 1, hFn (some 1) (some 0) 1]
        · have h3 : (1 : ℝ) ≤ (dec.S 1 0 : ℝ) := by exact_mod_cast hS10P
          linarith [hSn 0 1, hFn none (some 0) 0, hFn none (some 1) 0, hFn (some 0) none 0,
            hFn (some 1) none 0, hFn (some 0) (some 1) 0, hFn (some 1) (some 0) 0,
            hFn none (some 0) 1, hFn none (some 1) 1, hFn (some 0) none 1, hFn (some 0) (some 1) 1]
  have hzMN : modMobSeparationInstance.zModNonMob (msspSchedule 2) = 15 := by
    apply le_antisymm
    · let decMN := mkTwoFacDec (fun j t ↦ if j = t then 1 else 0)
        (fun a b t ↦ if t = 0 ∧ a = none ∧ b = some 0 then 1
          else if t = 1 ∧ a = some 0 ∧ b = none then 1
          else if t = 1 ∧ a = none ∧ b = some 1 then 1 else 0)
      have hFeas : decMN ∈ modMobSeparationInstance.modNonMobFeasibleSet (msspSchedule 2) :=
        ⟨isFeas_mkTwoFacDec _ _ (fun j ↦ by simp)
          (fun j ↦ by rcases fin2_cases j with rfl | rfl <;> (rw [hInflow]; norm_num))
          (fun j ↦ by rcases fin2_cases j with rfl | rfl <;> (rw [hInflow]; norm_num)),
          fun j j' t ↦ by rcases fin2_cases j with rfl | rfl <;>
            rcases fin2_cases j' with rfl | rfl <;> rcases fin2_cases t with rfl | rfl <;> rfl⟩
      have hVal : modMobSeparationInstance.expectedTotalCost decMN = 15 := by
        rw [DSMMCPParams.expectedTotalCost_def, Fin.sum_univ_two, nodeCost_modMobSep_eq hFeas.1 0,
          nodeCost_modMobSep_eq hFeas.1 1]
        norm_num [decMN, mkTwoFacDec, modMobSeparationInstance]
      exact hVal ▸ csInf_le (hBdd₂.mono (Set.image_mono hSub₂)) ⟨decMN, hFeas, rfl⟩
    · refine le_csInf ((hNe₀.mono hSub₁).image _)
        fun _ ⟨dec, ⟨hFeas, hNoRel⟩, hEq⟩ ↦ hEq ▸ ?_
      rcases lower_helper_modMobSep hFeas with h20 | ⟨h1, h2, hF00, hF10, hF01, hF11, hBnd⟩
      · linarith
      · simp only [hNoRel, Nat.cast_zero] at hF00 hF10 hF01 hF11 hBnd
        have hFn : ∀ a b t, (0 : ℝ) ≤ (dec.F a b t : ℝ) := fun _ _ _ ↦ Nat.cast_nonneg _
        have hSn : ∀ j t, (0 : ℝ) ≤ (dec.S j t : ℝ) := fun _ _ ↦ Nat.cast_nonneg _
        linarith [hSn 1 0, hSn 0 1, hFn none (some 0) 0, hFn none (some 1) 0,
          hFn (some 0) none 0, hFn (some 1) none 0, hFn none (some 0) 1, hFn none (some 1) 1,
          hFn (some 0) none 1, hFn (some 1) none 1]
  have hzNN : modMobSeparationInstance.zNonModNonMob (msspSchedule 2) = 18 := by
    apply le_antisymm
    · let decNN := mkTwoFacDec (fun _ _ ↦ 1)
        (fun a b t ↦ if t = 0 ∧ a = none ∧ (b = some 0 ∨ b = some 1) then 1 else 0)
      have hFeas : decNN ∈ modMobSeparationInstance.nonModNonMobFeasibleSet (msspSchedule 2) :=
        ⟨⟨isFeas_mkTwoFacDec _ _ (fun _ ↦ rfl)
            (fun j ↦ by rcases fin2_cases j with rfl | rfl <;> (rw [hInflow]; norm_num))
            (fun j ↦ by rcases fin2_cases j with rfl | rfl <;> (rw [hInflow]; norm_num)),
            fun j j' t ↦ by rcases fin2_cases j with rfl | rfl <;>
              rcases fin2_cases j' with rfl | rfl <;> rcases fin2_cases t with rfl | rfl <;> rfl⟩,
          fun _ l₁ l₂ t ht hne ↦ by
            rcases fin2_cases t with rfl | rfl
            · exact (ht rfl).elim
            · rcases fin2_cases l₁ with rfl | rfl <;> rcases fin2_cases l₂ with rfl | rfl <;>
                first | exact (hne rfl).elim | rfl⟩
      have hVal : modMobSeparationInstance.expectedTotalCost decNN = 18 := by
        rw [DSMMCPParams.expectedTotalCost_def, Fin.sum_univ_two,
          nodeCost_modMobSep_eq hFeas.1.1 0, nodeCost_modMobSep_eq hFeas.1.1 1]
        norm_num [decNN, mkTwoFacDec, modMobSeparationInstance]
      exact hVal ▸ csInf_le (hBdd₂.mono (Set.image_mono (hSub₁.trans hSub₂))) ⟨decNN, hFeas, rfl⟩
    · refine le_csInf (hNe₀.image _) fun _ ⟨dec, ⟨⟨hFeas, hNoRel⟩, hNoMod⟩, hEq⟩ ↦ hEq ▸ ?_
      have hSConst (j : Fin 2) : (dec.S j 1 : ℝ) = (dec.S j 0 : ℝ) := by
        have hCons1 := hFeas.level_conservation j 1 1 (by decide)
        change ∑ l₁ : Fin 2, dec.Y j l₁ 1 0 = ∑ l₂ : Fin 2, dec.Y j 1 l₂ 1 at hCons1
        have hOff10 : dec.Y j 1 0 1 = 0 := hNoMod j 1 0 1 (by decide) (by decide)
        have hOff01 : dec.Y j 0 1 1 = 0 := hNoMod j 0 1 1 (by decide) (by decide)
        rw [hFeas.modules_link j 1, hFeas.modules_link j 0]
        simp only [Fin.sum_univ_two, modMobSeparationInstance, Fin.val_zero, Fin.val_one,
          Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add, hOff10, hOff01] at hCons1 ⊢
        linarith
      rcases lower_helper_modMobSep hFeas with h20 | ⟨h1, h2, hF00, hF10, _, _, hBnd⟩
      · linarith
      · simp only [hNoRel, Nat.cast_zero] at hF00 hF10 hBnd
        have hFn : ∀ a b t, (0 : ℝ) ≤ (dec.F a b t : ℝ) := fun _ _ _ ↦ Nat.cast_nonneg _
        linarith [hSConst 0, hSConst 1, hFn none (some 0) 0, hFn none (some 1) 0,
          hFn (some 0) none 0, hFn (some 1) none 0, hFn none (some 0) 1, hFn none (some 1) 1,
          hFn (some 0) none 1]
  refine ⟨hzMM, hzMN, hzNN, ?_, ?_, ?_⟩
  · rw [DSMMCPParams.vmod, hzNN, hzMN]; norm_num
  · rw [DSMMCPParams.vmob, hzMN, hzMM]; norm_num
  · rw [DSMMCPParams.vmm, hzNN, hzMM]; norm_num

/-- Existence of a well-posed DSMMCP instance satisfying complete service coverage and nonnegative
variable costs on which both `VMoD` and `VMoB` are strictly positive. -/
theorem exists_dsmmcp_pos_vmod_and_pos_vmob :
    ∃ P : DSMMCPParams 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2),
      P.HasCompleteServiceCoverage ∧ P.HasNonnegVariableCosts ∧
        0 < P.vmod (msspSchedule 2) ∧ 0 < P.vmob (msspSchedule 2) ∧
        0 < P.vmm (msspSchedule 2) := by
  obtain ⟨_, _, _, hMod, hMob, hMM⟩ := vmod_and_vmob_modMobSeparationInstance
  exact ⟨modMobSeparationInstance, modMobSeparationInstance_hasCompleteServiceCoverage,
    modMobSeparationInstance_hasNonnegVariableCosts, by linarith, by linarith, by linarith⟩

end StrictModMobWitness

end

end Papers.arxiv_2601_11107
