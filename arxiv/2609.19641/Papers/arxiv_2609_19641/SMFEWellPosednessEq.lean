module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.SMFEWellPosedness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Full SMFE FBODE Well-Posedness (`thm:well_posedness`) and Unconstrained Boundary Analysis

Complete formalization of Banach fixed-point existence and uniqueness (`thm:well_posedness`) on
`contPolicyBox prm`, interior margin recovery of the unconstrained `eq:smfe_control` system under
`IsRecommendedInterior prm` and `IsBudgetSurplusHorizon prm`, and source discrepancy witnesses for
*Epidemic Control using Stackelberg Mean Field Game with Budget Constraint* (`arXiv:2609.19641`) in
standard Lean axioms.

## Main declarations

- `smfePolicyStar`, `IsSMFEFBODESol`, `thm_well_posedness`: existence and uniqueness of continuous
  bounded solutions to the constrained SMFE FBODE system (`thm:well_posedness`).
- `IsShortInteriorMargin`, `IsSMFEFBODEUnconstrainedSol`, `thm_well_posedness_unconstrained`,
  `exists_isShortWellPosedAndInteriorHorizon`: existence and uniqueness of continuous bounded
  solutions to the unconstrained `eq:smfe_control` FBODE system under `IsRecommendedInterior prm`
  and `IsShortInteriorMargin prm`.
- `counterexample_unconstrained_map_exits_box`, `backward_gronwall_exponent_note`: explicit
  unclamped box-exit witness when `K^R` and `K^v` are held fixed (not bounded away from `T`), and
  verification of the backward Grönwall exponential sign in Appendix A.

## Source correspondence

- `main.tex`:
  - Section `Main Theoretical Results`, Theorem `thm:well_posedness`: `smfePolicyStar`,
    `IsSMFEFBODESol`, `thm_well_posedness`, `IsShortInteriorMargin`,
    `IsSMFEFBODEUnconstrainedSol`, `thm_well_posedness_unconstrained`,
    `exists_isShortWellPosedAndInteriorHorizon`.
  - Appendix A (`Proof of Theorem thm:well_posedness`): `backward_gronwall_exponent_note`.

## Formalization Notes

- Theorem `thm:well_posedness` asserts `f(M) ⊂ M` under "large `V`" without requiring
  `bar_λ^S, bar_λ^I, bar_λ^R < 1` and `bar_v < V` (`IsRecommendedInterior prm`) or small-horizon
  interior margin conditions (`IsShortInteriorMargin prm`). Theorem
  `counterexample_unconstrained_map_exits_box` shows that for every `V_0` there is an admissible
  model satisfying `IsRecommendedInterior prm`, `IsShortMinorHorizon prm`,
  `IsShortConvexHorizon prm`, and `V_0 ≤ V` where `h_4` exits `[0, 1]^3 × [0, V]` at `t = T`
  (`λ^{R*}_T > 1` and `v^*_T < 0`).
- Appendix A writes `e^{A_1(t-s)}` and `e^{D_1(t-s)}` for `t < s` inside backward Grönwall
  integrals; Lemma `backward_gronwall_exponent_note` records
  `exp (A * (t - s)) < 1 < exp (A * (s - t))`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_19641

/-! ### 1. Main Theorem `thm:well_posedness` (Constrained FBODE System) -/

section WellPosednessTheorem

/-- Existence and uniqueness of the fixed point of `smfeFixedPointMap prm` inside the closed
nonempty subset `contPolicyBox prm` of `ContPolicy prm.T`. -/
theorem existsUnique_fixedPt_smfeFixedPointMap {prm : ModelParams}
    (hshort : IsShortWellPosedHorizon prm) :
    ∃! θStar ∈ contPolicyBox prm, smfeFixedPointMap prm θStar = θStar :=
  Dynamics.existsUnique_fixedPoint_fbsm (isClosed_contPolicyBox prm) (nonempty_contPolicyBox prm)
    (smfeFixedPointMap_mem_contPolicyBox prm)
    (fun _ h₁ _ h₂ => dist_smfeFixedPointMap_le hshort.1 hshort.2.1 h₁ h₂)
    (smfeContractFactor_nonneg hshort.1) hshort.2.2

/-- The unique SMFE fixed-point policy `θ^* ∈ contPolicyBox prm` under `IsShortWellPosedHorizon`
(`0` outside `IsShortWellPosedHorizon prm`). -/
noncomputable def smfePolicyStar (prm : ModelParams) : ContPolicy prm.T := by
  classical
  exact if h : IsShortWellPosedHorizon prm then
    (existsUnique_fixedPt_smfeFixedPointMap h).choose
  else 0

/-- Definitional expansion of `smfePolicyStar`. -/
theorem smfePolicyStar_def (prm : ModelParams) : smfePolicyStar prm = by
    classical
    exact if h : IsShortWellPosedHorizon prm then
      (existsUnique_fixedPt_smfeFixedPointMap h).choose
    else 0 := rfl

/-- `smfePolicyStar prm` belongs to `contPolicyBox prm`. -/
theorem smfePolicyStar_mem_contPolicyBox (prm : ModelParams) :
    smfePolicyStar prm ∈ contPolicyBox prm := by
  classical
  rw [smfePolicyStar_def]; split_ifs with h
  · exact (existsUnique_fixedPt_smfeFixedPointMap h).choose_spec.1.1
  · exact zero_mem_contPolicyBox prm

/-- Fixed-point property `smfeFixedPointMap prm (smfePolicyStar prm) = smfePolicyStar prm` under
`IsShortWellPosedHorizon prm`. -/
theorem smfeFixedPointMap_smfePolicyStar {prm : ModelParams}
    (hshort : IsShortWellPosedHorizon prm) :
    smfeFixedPointMap prm (smfePolicyStar prm) = smfePolicyStar prm := by
  classical
  rw [smfePolicyStar_def, dite_eq_left hshort]
  exact (existsUnique_fixedPt_smfeFixedPointMap hshort).choose_spec.1.2

/-- Uniqueness of any fixed point `θ ∈ contPolicyBox prm` of `smfeFixedPointMap prm`. -/
theorem eq_smfePolicyStar_of_fixedPt {prm : ModelParams} (hshort : IsShortWellPosedHorizon prm)
    {θ : ContPolicy prm.T} (hθ : θ ∈ contPolicyBox prm)
    (hfix : smfeFixedPointMap prm θ = θ) : θ = smfePolicyStar prm := by
  classical
  rw [smfePolicyStar_def, dite_eq_left hshort]
  exact (existsUnique_fixedPt_smfeFixedPointMap hshort).choose_spec.2 θ ⟨hθ, hfix⟩

/-- Complete continuous bounded solution predicate for the constrained SMFE FBODE system
`(eq:smfe_fbode)` + box-constrained Hamiltonian optimality (`IsMinOn (principalHamiltonian ...)`)
on `[0, T]`, matching Theorem `thm:well_posedness`. -/
def IsSMFEFBODESol (prm : ModelParams) (θ : ContPolicy prm.T) (p u phi psi : ℝ → StateDist)
    (B : ℝ → ℝ) (chi : ℝ) : Prop :=
  let pPol := θ.toPrincipalPolicy prm.hT.le
  θ ∈ contPolicyBox prm ∧
    ContinuousOn p (Icc 0 prm.T) ∧ ContinuousOn u (Icc 0 prm.T) ∧
    ContinuousOn B (Icc 0 prm.T) ∧ ContinuousOn phi (Icc 0 prm.T) ∧
    ContinuousOn psi (Icc 0 prm.T) ∧
    (∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet) ∧
    p 0 = prm.pi0 ∧ u prm.T = 0 ∧ B 0 = prm.b0 ∧
    phi prm.T = 0 ∧ psi 0 = 0 ∧ chi = 2 * prm.Kb * min 0 (B prm.T) ∧
    (∀ t ∈ Icc 0 prm.T, p t = prm.pi0 + ∫ s in (0 : ℝ)..t,
      minorKfpRhs prm.beta prm.gamma prm.eta (pPol.v s) (pPol.lI s * p s .I)
        (minorBestRespS prm pPol (fun r => pPol.lI r * p r .I) (u s) s) (p s)) ∧
    (∀ t ∈ Icc 0 prm.T, u t = 0 - ∫ s in t..prm.T,
      minorHjbRhs prm pPol (fun r => pPol.lI r * p r .I) s (u s)) ∧
    (∀ t ∈ Icc 0 prm.T, B t = prm.b0 + ∫ s in (0 : ℝ)..t, budgetDrift prm pPol (p s) s) ∧
    (∀ t ∈ Icc 0 prm.T, phi t = 0 - ∫ s in t..prm.T,
      phiAdjointDrift prm (p s) (u s) (phi s) (psi s) chi
        (pPol.lS s) (pPol.lI s) (pPol.lR s) (pPol.v s)) ∧
    (∀ t ∈ Icc 0 prm.T, psi t = 0 + ∫ s in (0 : ℝ)..t,
      psiAdjointDrift prm (p s) (u s) (phi s) (psi s) (pPol.lS s) (pPol.lI s) (pPol.v s)) ∧
    (∀ t : Icc (0 : ℝ) prm.T, IsMinOn
      (fun x : PolicyVec => principalHamiltonian prm (p t.1) (u t.1) (phi t.1) (psi t.1) chi
        (x 0) (x 1) (x 2) (x 3))
      {x : PolicyVec | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 ∧ x 2 ∈ Icc 0 1 ∧ x 3 ∈ Icc 0 prm.V}
      (θ t))

/-- Definitional expansion of `IsSMFEFBODESol`. -/
theorem isSMFEFBODESol_def (prm : ModelParams) (θ : ContPolicy prm.T) (p u phi psi : ℝ → StateDist)
    (B : ℝ → ℝ) (chi : ℝ) :
    IsSMFEFBODESol prm θ p u phi psi B chi = (let pPol := θ.toPrincipalPolicy prm.hT.le
      θ ∈ contPolicyBox prm ∧
      ContinuousOn p (Icc 0 prm.T) ∧ ContinuousOn u (Icc 0 prm.T) ∧
      ContinuousOn B (Icc 0 prm.T) ∧ ContinuousOn phi (Icc 0 prm.T) ∧
      ContinuousOn psi (Icc 0 prm.T) ∧
      (∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet) ∧
      p 0 = prm.pi0 ∧ u prm.T = 0 ∧ B 0 = prm.b0 ∧
      phi prm.T = 0 ∧ psi 0 = 0 ∧ chi = 2 * prm.Kb * min 0 (B prm.T) ∧
      (∀ t ∈ Icc 0 prm.T, p t = prm.pi0 + ∫ s in (0 : ℝ)..t,
        minorKfpRhs prm.beta prm.gamma prm.eta (pPol.v s) (pPol.lI s * p s .I)
          (minorBestRespS prm pPol (fun r => pPol.lI r * p r .I) (u s) s) (p s)) ∧
      (∀ t ∈ Icc 0 prm.T, u t = 0 - ∫ s in t..prm.T,
        minorHjbRhs prm pPol (fun r => pPol.lI r * p r .I) s (u s)) ∧
      (∀ t ∈ Icc 0 prm.T, B t = prm.b0 + ∫ s in (0 : ℝ)..t, budgetDrift prm pPol (p s) s) ∧
      (∀ t ∈ Icc 0 prm.T, phi t = 0 - ∫ s in t..prm.T,
        phiAdjointDrift prm (p s) (u s) (phi s) (psi s) chi
          (pPol.lS s) (pPol.lI s) (pPol.lR s) (pPol.v s)) ∧
      (∀ t ∈ Icc 0 prm.T, psi t = 0 + ∫ s in (0 : ℝ)..t,
        psiAdjointDrift prm (p s) (u s) (phi s) (psi s) (pPol.lS s) (pPol.lI s) (pPol.v s)) ∧
      (∀ t : Icc (0 : ℝ) prm.T, IsMinOn
        (fun x : PolicyVec => principalHamiltonian prm (p t.1) (u t.1) (phi t.1) (psi t.1) chi
          (x 0) (x 1) (x 2) (x 3))
        {x : PolicyVec | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 ∧ x 2 ∈ Icc 0 1 ∧ x 3 ∈ Icc 0 prm.V}
        (θ t))) := rfl

private lemma continuousOn_budgetTraj {prm : ModelParams} {θ : PrincipalPolicy}
    {p : ℝ → StateDist} (hθ : IsAdmissiblePolicy prm θ)
    (hp_cont : ContinuousOn p (Icc 0 prm.T)) (hp : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet) :
    ContinuousOn (budgetTraj prm θ p) (Icc 0 prm.T) := by
  have hint := intervalIntegrable_budgetDrift hθ
    (hp_cont.aestronglyMeasurable measurableSet_Icc) hp
  have hprim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, budgetDrift prm θ (p s) s)
      (Icc 0 prm.T) :=
    uIcc_of_le prm.hT.le ▸
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  exact continuousOn_const.add hprim

private lemma isSMFEFBODESol_induced_of_fixedPt {prm : ModelParams}
    (hshort : IsShortWellPosedHorizon prm) {θ : ContPolicy prm.T} (hθ : θ ∈ contPolicyBox prm)
    (hfix : smfeFixedPointMap prm θ = θ) :
    let pPol := θ.toPrincipalPolicy prm.hT.le
    let p := minorEquilP prm pPol; let u := minorEquilU prm pPol
    let chi := budgetAdjoint prm pPol p
    let phi := smfePhi prm pPol p u chi; let psi := smfePsi prm pPol p u chi
    let B := budgetTraj prm pPol p
    IsSMFEFBODESol prm θ p u phi psi B chi ∧
      (∀ t ∈ Icc 0 prm.T, ∀ e, 0 ≤ u t e ∧ u t e ≤ barU prm) ∧
      (∀ t ∈ Icc 0 prm.T, |B t| ≤ barB prm) ∧
      (∀ t ∈ Icc 0 prm.T, ‖phi t‖ ≤ barPhi prm) ∧
      (∀ t ∈ Icc 0 prm.T, ‖psi t‖ ≤ barPsi prm) ∧
      |chi| ≤ barChi prm := by
  intro pPol p u chi phi psi B
  have hMinor := hshort.1; have hConv := hshort.2.1; have hAdj := hConv.to_isShortAdjointHorizon
  have ha := ContPolicy.isAdmissiblePolicy hθ
  have hIn := isAdjointInput_minorEquil ha
  have hZ_eq : (fun r => pPol.lI r * p r .I) = minorEquilZ prm pPol := rfl
  have hZ_int : ∀ s ∈ Icc 0 prm.T, minorEquilZ prm pPol s ∈ Icc 0 1 :=
    fun s hs => minorEquilZ_mem_Icc ha hs
  have hp_sol : ∀ t ∈ Icc 0 prm.T, p t = prm.pi0 + ∫ s in (0 : ℝ)..t,
      minorKfpRhs prm.beta prm.gamma prm.eta (pPol.v s) (minorEquilZ prm pPol s)
        (minorBestRespS prm pPol (minorEquilZ prm pPol) (u s) s) (p s) := fun t ht => by
    have hmf := isMFNE_minorEquil hMinor ha
    have hflow := minorStateFlow_eq_add_intervalIntegral ha
      (measurable_indicator_minorEquilZ ha) hZ_int hmf.1.1 ht
    have hpt : p t = minorStateFlow prm pPol (minorEquilZ prm pPol) (minorEquilAlpha prm pPol) t :=
      (hmf.2.1 ht).symm
    rw [hpt]; refine hflow.trans ?_; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : s ∈ Icc 0 prm.T :=
      ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    have hα_s : minorEquilAlpha prm pPol s .S =
        minorBestRespS prm pPol (minorEquilZ prm pPol) (u s) s := by
      change (Icc 0 prm.T).indicator
        (minorBestRespControl prm pPol (minorEquilZ prm pPol) u) s .S = _
      rw [Set.indicator_of_mem hs0, minorBestRespControl_apply_S]
    rw [hα_s]; exact congrArg _ (hmf.2.1 hs0)
  have hu_sol : ∀ t ∈ Icc 0 prm.T, u t = 0 - ∫ s in t..prm.T,
      minorHjbRhs prm pPol (minorEquilZ prm pPol) s (u s) := fun t ht =>
    minorHjbSol_eq_sub_intervalIntegral (ha.1.indicator measurableSet_Icc)
      (ha.2.2.2.1.indicator measurableSet_Icc) (measurable_indicator_minorEquilZ ha) t ht
  have hint_B := intervalIntegrable_budgetDrift ha
    ((continuousOn_minorEquilP prm pPol).aestronglyMeasurable measurableSet_Icc)
    (fun _ hs => minorEquilP_mem_simplex prm pPol hs)
  have hB_cont : ContinuousOn B (Icc 0 prm.T) := continuousOn_budgetTraj ha
    (continuousOn_minorEquilP prm pPol) (fun _ hs => minorEquilP_mem_simplex prm pPol hs)
  have hB_eq : ∀ t ∈ Icc 0 prm.T, B t = prm.b0 + ∫ s in (0 : ℝ)..t,
      budgetDrift prm pPol (p s) s := fun t _ => rfl
  have hmin : ∀ t : Icc (0 : ℝ) prm.T, IsMinOn
      (fun x : PolicyVec => principalHamiltonian prm (p t.1) (u t.1) (phi t.1) (psi t.1) chi
        (x 0) (x 1) (x 2) (x 3))
      {x : PolicyVec | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 ∧ x 2 ∈ Icc 0 1 ∧ x 3 ∈ Icc 0 prm.V}
      (θ t) := fun t y hy => by
    have hθ_eq : θ t = smfeFixedPointMap prm θ t := congrFun (congrArg DFunLike.coe hfix.symm) t
    have hm := isMinOn_hamiltonianBoxOpt hConv (minorEquilP_mem_simplex prm pPol t.2)
      (minorEquilU_mem_barU ha t.2) (norm_smfePhi_minorEquil_le ha hAdj t.2)
      (norm_smfePsi_minorEquil_le ha hAdj t.2) chi
      (show (y 0, y 1, y 2, y 3) ∈ {z : ℝ × ℝ × ℝ × ℝ |
        z.1 ∈ Icc 0 1 ∧ z.2.1 ∈ Icc 0 1 ∧ z.2.2.1 ∈ Icc 0 1 ∧ z.2.2.2 ∈ Icc 0 prm.V} from hy)
    dsimp only [Set.mem_ofPred_eq] at hm ⊢
    rw [hθ_eq, smfeFixedPointMap_apply hMinor hConv hθ t]
    simpa only [hamiltonianBoxOpt_def, hamiltonianBoxPolicyVec_apply_zero,
      hamiltonianBoxPolicyVec_apply_one, hamiltonianBoxPolicyVec_apply_two,
      hamiltonianBoxPolicyVec_apply_three] using hm
  refine ⟨⟨hθ, continuousOn_minorEquilP prm pPol, continuousOn_minorEquilU prm pPol, hB_cont,
      continuousOn_smfePhi prm pPol p u chi, continuousOn_smfePsi prm pPol p u chi,
      fun _ hs => minorEquilP_mem_simplex prm pPol hs, minorEquilP_zero prm pPol,
      minorEquilU_terminal prm pPol, budgetTraj_zero prm pPol p, smfePhi_terminal hIn chi,
      smfePsi_initial hIn hAdj chi, budgetAdjoint_def prm pPol p, ?_, ?_, hB_eq,
      fun _ ht => smfePhi_eq_sub_intervalIntegral_of_admissible hIn ha
        (fun _ hs => minorEquilP_mem_simplex prm pPol hs) (fun _ hs => minorEquilU_mem_barU ha hs)
        chi ht,
      fun _ ht => smfePsi_eq_add_intervalIntegral_of_admissible hIn hAdj ha
        (fun _ hs => minorEquilP_mem_simplex prm pPol hs) (fun _ hs => minorEquilU_mem_barU ha hs)
        chi ht,
      hmin⟩,
    fun _ hs e => minorEquilU_mem_barU ha hs e,
    fun _ hs => abs_budgetTraj_le ha (fun _ h => minorEquilP_mem_simplex prm pPol h) hint_B hs,
    fun _ hs => norm_smfePhi_minorEquil_le ha hAdj hs,
    fun _ hs => norm_smfePsi_minorEquil_le ha hAdj hs, abs_budgetAdjoint_minorEquil_le ha⟩
  · dsimp only [pPol] at hp_sol
    simpa only [show minorEquilZ prm (θ.toPrincipalPolicy prm.hT.le) =
      fun r => (θ.toPrincipalPolicy prm.hT.le).lI r * p r .I from rfl] using hp_sol
  · dsimp only [pPol] at hu_sol hZ_eq; simpa only [hZ_eq] using hu_sol

private lemma minor_budget_adjoint_eqOn_of_fbode {prm : ModelParams}
    (hshort : IsShortWellPosedHorizon prm) {θ : ContPolicy prm.T} {p u phi psi : ℝ → StateDist}
    {B : ℝ → ℝ} {chi : ℝ} (hθ : θ ∈ contPolicyBox prm)
    (hp_c : ContinuousOn p (Icc 0 prm.T)) (hu_c : ContinuousOn u (Icc 0 prm.T))
    (hphi_c : ContinuousOn phi (Icc 0 prm.T)) (hpsi_c : ContinuousOn psi (Icc 0 prm.T))
    (hp0 : p 0 = prm.pi0) (huT : u prm.T = 0) (hchi_eq : chi = 2 * prm.Kb * min 0 (B prm.T))
    (hp_sol : ∀ t ∈ Icc 0 prm.T, p t = prm.pi0 + ∫ s in (0 : ℝ)..t,
      minorKfpRhs prm.beta prm.gamma prm.eta ((θ.toPrincipalPolicy prm.hT.le).v s)
        ((θ.toPrincipalPolicy prm.hT.le).lI s * p s .I)
        (minorBestRespS prm (θ.toPrincipalPolicy prm.hT.le)
          (fun r => (θ.toPrincipalPolicy prm.hT.le).lI r * p r .I) (u s) s) (p s))
    (hu_sol : ∀ t ∈ Icc 0 prm.T, u t = 0 - ∫ s in t..prm.T,
      minorHjbRhs prm (θ.toPrincipalPolicy prm.hT.le)
        (fun r => (θ.toPrincipalPolicy prm.hT.le).lI r * p r .I) s (u s))
    (hB_sol : ∀ t ∈ Icc 0 prm.T, B t = prm.b0 + ∫ s in (0 : ℝ)..t,
      budgetDrift prm (θ.toPrincipalPolicy prm.hT.le) (p s) s)
    (hphi_sol : ∀ t ∈ Icc 0 prm.T, phi t = 0 - ∫ s in t..prm.T,
      phiAdjointDrift prm (p s) (u s) (phi s) (psi s) chi
        ((θ.toPrincipalPolicy prm.hT.le).lS s) ((θ.toPrincipalPolicy prm.hT.le).lI s)
        ((θ.toPrincipalPolicy prm.hT.le).lR s) ((θ.toPrincipalPolicy prm.hT.le).v s))
    (hpsi_sol : ∀ t ∈ Icc 0 prm.T, psi t = 0 + ∫ s in (0 : ℝ)..t,
      psiAdjointDrift prm (p s) (u s) (phi s) (psi s)
        ((θ.toPrincipalPolicy prm.hT.le).lS s) ((θ.toPrincipalPolicy prm.hT.le).lI s)
        ((θ.toPrincipalPolicy prm.hT.le).v s)) :
    let pPol := θ.toPrincipalPolicy prm.hT.le
    EqOn p (minorEquilP prm pPol) (Icc 0 prm.T) ∧
      EqOn u (minorEquilU prm pPol) (Icc 0 prm.T) ∧
      EqOn B (budgetTraj prm pPol (minorEquilP prm pPol)) (Icc 0 prm.T) ∧
      chi = budgetAdjoint prm pPol (minorEquilP prm pPol) ∧
      EqOn phi (smfePhi prm pPol (minorEquilP prm pPol) (minorEquilU prm pPol)
        (budgetAdjoint prm pPol (minorEquilP prm pPol))) (Icc 0 prm.T) ∧
      EqOn psi (smfePsi prm pPol (minorEquilP prm pPol) (minorEquilU prm pPol)
        (budgetAdjoint prm pPol (minorEquilP prm pPol))) (Icc 0 prm.T) := by
  set pPol := θ.toPrincipalPolicy prm.hT.le
  have hMinor := hshort.1; have hConv := hshort.2.1; have hAdj := hConv.to_isShortAdjointHorizon
  have ha := ContPolicy.isAdmissiblePolicy hθ
  have hchar := prop_minor_charac_verification ha hu_c hp_c huT hp0
    (fun t ht => by simpa only [huT] using hu_sol t ht)
    (fun t ht => by simpa only [hp0] using hp_sol t ht)
  obtain ⟨hp_eq_aux, -, hval_eq_aux, -, -⟩ := eqOn_minorEquil_of_isMFNE hMinor ha hchar.2.1
  have hp_eq : EqOn p (minorEquilP prm pPol) (Icc 0 prm.T) := fun t ht =>
    (hchar.2.2.1 ht).symm.trans (hp_eq_aux ht)
  have hu_eq : EqOn u (minorEquilU prm pPol) (Icc 0 prm.T) := fun t ht => by
    ext e; exact (hchar.2.2.2 t ht e).symm.trans (hval_eq_aux t ht e)
  have hB_eq : EqOn B (budgetTraj prm pPol (minorEquilP prm pPol)) (Icc 0 prm.T) := fun t ht => by
    rw [hB_sol t ht, budgetTraj_def]; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : s ∈ Icc 0 prm.T := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rw [hp_eq hs0]
  have hchi_eq' : chi = budgetAdjoint prm pPol (minorEquilP prm pPol) := by
    rw [hchi_eq, budgetAdjoint_def, hB_eq ⟨prm.hT.le, le_rfl⟩]
  have hIn := isAdjointInput_minorEquil ha
  have hphi_eq_int : ∀ t ∈ Icc 0 prm.T, phi t = 0 - ∫ s in t..prm.T,
      clampedPhiDrift prm pPol (minorEquilP prm pPol) (minorEquilU prm pPol) psi
        (budgetAdjoint prm pPol (minorEquilP prm pPol)) s (phi s) := fun t ht => by
    rw [hphi_sol t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : s ∈ Icc 0 prm.T := ⟨ht.1.trans (uIcc_of_le ht.2 ▸ hs).1, (uIcc_of_le ht.2 ▸ hs).2⟩
    rw [hp_eq hs0, hu_eq hs0, hchi_eq', clampedPhiDrift_eq_phiAdjointDrift hs0 ha
      (minorEquilP_mem_simplex prm pPol hs0) (minorEquilU_mem_barU ha hs0)]
  have hpsi_eq_int : ∀ t ∈ Icc 0 prm.T, psi t = 0 + ∫ s in (0 : ℝ)..t,
      clampedPsiDrift prm pPol (minorEquilP prm pPol) (minorEquilU prm pPol) phi s (psi s) :=
    fun t ht => by
    rw [hpsi_sol t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : s ∈ Icc 0 prm.T := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rw [hp_eq hs0, hu_eq hs0, clampedPsiDrift_eq_psiAdjointDrift hs0 ha
      (minorEquilP_mem_simplex prm pPol hs0) (minorEquilU_mem_barU ha hs0)]
  obtain ⟨hphi_eq, hpsi_eq⟩ := eqOn_smfePhi_smfePsi_of_integral hIn hAdj
    (budgetAdjoint prm pPol (minorEquilP prm pPol)) hphi_c hpsi_c hphi_eq_int hpsi_eq_int
  exact ⟨hp_eq, hu_eq, hB_eq, hchi_eq', hphi_eq, hpsi_eq⟩

private lemma eq_fixedPt_of_isSMFEFBODESol {prm : ModelParams}
    (hshort : IsShortWellPosedHorizon prm) {θ : ContPolicy prm.T} {p u phi psi : ℝ → StateDist}
    {B : ℝ → ℝ} {chi : ℝ} (hsol : IsSMFEFBODESol prm θ p u phi psi B chi) :
    θ = smfePolicyStar prm ∧
      EqOn p (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le)) (Icc 0 prm.T) ∧
      EqOn u (minorEquilU prm (θ.toPrincipalPolicy prm.hT.le)) (Icc 0 prm.T) ∧
      EqOn B (budgetTraj prm (θ.toPrincipalPolicy prm.hT.le)
        (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le))) (Icc 0 prm.T) ∧
      chi = budgetAdjoint prm (θ.toPrincipalPolicy prm.hT.le)
        (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le)) ∧
      EqOn phi (smfePhi prm (θ.toPrincipalPolicy prm.hT.le)
        (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le))
        (minorEquilU prm (θ.toPrincipalPolicy prm.hT.le))
        (budgetAdjoint prm (θ.toPrincipalPolicy prm.hT.le)
          (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le)))) (Icc 0 prm.T) ∧
      EqOn psi (smfePsi prm (θ.toPrincipalPolicy prm.hT.le)
        (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le))
        (minorEquilU prm (θ.toPrincipalPolicy prm.hT.le))
        (budgetAdjoint prm (θ.toPrincipalPolicy prm.hT.le)
          (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le)))) (Icc 0 prm.T) := by
  rcases hsol with ⟨hθ, hp_c, hu_c, _hB_c, hphi_c, hpsi_c, _hp_simp, hp0, huT, _hB0, _hphiT,
    _hpsi0, hchi_eq, hp_sol, hu_sol, hB_sol, hphi_sol, hpsi_sol, hmin⟩
  set pPol := θ.toPrincipalPolicy prm.hT.le
  have hMinor := hshort.1; have hConv := hshort.2.1; have hAdj := hConv.to_isShortAdjointHorizon
  have ha := ContPolicy.isAdmissiblePolicy hθ
  obtain ⟨hp_eq, hu_eq, hB_eq, hchi_eq', hphi_eq, hpsi_eq⟩ :=
    minor_budget_adjoint_eqOn_of_fbode hshort hθ hp_c hu_c hphi_c hpsi_c hp0 huT hchi_eq
      hp_sol hu_sol hB_sol hphi_sol hpsi_sol
  have hfix : smfeFixedPointMap prm θ = θ := by
    ext t i
    have hm : IsMinOn (fun x : ℝ × ℝ × ℝ × ℝ =>
        principalHamiltonian prm (minorEquilP prm pPol t.1) (minorEquilU prm pPol t.1)
          (smfePhi prm pPol (minorEquilP prm pPol) (minorEquilU prm pPol)
            (budgetAdjoint prm pPol (minorEquilP prm pPol)) t.1)
          (smfePsi prm pPol (minorEquilP prm pPol) (minorEquilU prm pPol)
            (budgetAdjoint prm pPol (minorEquilP prm pPol)) t.1)
          (budgetAdjoint prm pPol (minorEquilP prm pPol)) x.1 x.2.1 x.2.2.1 x.2.2.2)
        {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc 0 1 ∧ x.2.1 ∈ Icc 0 1 ∧ x.2.2.1 ∈ Icc 0 1 ∧
          x.2.2.2 ∈ Icc 0 prm.V} (θ t 0, θ t 1, θ t 2, θ t 3) := by
      rintro ⟨x0, x1, x2, x3⟩ hx
      have hx' : WithLp.toLp 2 ![x0, x1, x2, x3] ∈ {x : PolicyVec |
          x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 ∧ x 2 ∈ Icc 0 1 ∧ x 3 ∈ Icc 0 prm.V} :=
        ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩
      have hmy := hmin t hx'
      change principalHamiltonian prm (p t.1) (u t.1) (phi t.1) (psi t.1) chi
          (θ t 0) (θ t 1) (θ t 2) (θ t 3) ≤
        principalHamiltonian prm (p t.1) (u t.1) (phi t.1) (psi t.1) chi x0 x1 x2 x3 at hmy
      rw [hp_eq t.2, hu_eq t.2, hphi_eq t.2, hpsi_eq t.2, hchi_eq'] at hmy
      exact hmy
    have hbox := eq_hamiltonianBoxOpt_of_isMinOn hConv (minorEquilP_mem_simplex prm pPol t.2)
      (minorEquilU_mem_barU ha t.2) (norm_smfePhi_minorEquil_le ha hAdj t.2)
      (norm_smfePsi_minorEquil_le ha hAdj t.2) (budgetAdjoint prm pPol (minorEquilP prm pPol))
      (hθ t) hm
    dsimp only [pPol] at hbox
    rw [smfeFixedPointMap_apply hMinor hConv hθ t]
    fin_cases i
    · change hamiltonianBoxPolicyVec prm _ _ _ _ _ 0 = θ t 0
      rw [hamiltonianBoxPolicyVec_apply_zero]; exact (congrArg Prod.fst hbox).symm
    · change hamiltonianBoxPolicyVec prm _ _ _ _ _ 1 = θ t 1
      rw [hamiltonianBoxPolicyVec_apply_one]; exact (congrArg (fun z => z.2.1) hbox).symm
    · change hamiltonianBoxPolicyVec prm _ _ _ _ _ 2 = θ t 2
      rw [hamiltonianBoxPolicyVec_apply_two]; exact (congrArg (fun z => z.2.2.1) hbox).symm
    · change hamiltonianBoxPolicyVec prm _ _ _ _ _ 3 = θ t 3
      rw [hamiltonianBoxPolicyVec_apply_three]; exact (congrArg (fun z => z.2.2.2) hbox).symm
  exact ⟨eq_smfePolicyStar_of_fixedPt hshort hθ hfix, hp_eq, hu_eq, hB_eq, hchi_eq', hphi_eq,
    hpsi_eq⟩

/-- **Theorem `thm:well_posedness` (Constrained SMFE FBODE System).**
Under `IsShortWellPosedHorizon prm`, the SMFE FBODE system (`IsSMFEFBODESol`) admits a bounded
continuous solution `(θ^*, p^*, u^*, φ^*, ψ^*, B^*, χ^*)`, and any two solutions agree on
`[0, T]` (`θ` on `Icc 0 prm.T` via `ContPolicy prm.T`, and `(p, u, φ, ψ, B, χ)` via `EqOn` on
`Icc 0 prm.T`). -/
theorem thm_well_posedness {prm : ModelParams} (hshort : IsShortWellPosedHorizon prm) :
    let θStar := smfePolicyStar prm
    let pPol := θStar.toPrincipalPolicy prm.hT.le
    let p := minorEquilP prm pPol; let u := minorEquilU prm pPol
    let chi := budgetAdjoint prm pPol p
    let phi := smfePhi prm pPol p u chi; let psi := smfePsi prm pPol p u chi
    let B := budgetTraj prm pPol p
    IsSMFEFBODESol prm θStar p u phi psi B chi ∧
      (∀ t ∈ Icc 0 prm.T, ∀ e, 0 ≤ u t e ∧ u t e ≤ barU prm) ∧
      (∀ t ∈ Icc 0 prm.T, |B t| ≤ barB prm) ∧
      (∀ t ∈ Icc 0 prm.T, ‖phi t‖ ≤ barPhi prm) ∧
      (∀ t ∈ Icc 0 prm.T, ‖psi t‖ ≤ barPsi prm) ∧
      |chi| ≤ barChi prm ∧
      (∀ {θ' : ContPolicy prm.T} {p' u' phi' psi' : ℝ → StateDist} {B' : ℝ → ℝ} {chi' : ℝ},
        IsSMFEFBODESol prm θ' p' u' phi' psi' B' chi' →
          θ' = θStar ∧ EqOn p' p (Icc 0 prm.T) ∧ EqOn u' u (Icc 0 prm.T) ∧
            EqOn B' B (Icc 0 prm.T) ∧ chi' = chi ∧
            EqOn phi' phi (Icc 0 prm.T) ∧ EqOn psi' psi (Icc 0 prm.T)) := by
  have hind := isSMFEFBODESol_induced_of_fixedPt hshort (smfePolicyStar_mem_contPolicyBox prm)
    (smfeFixedPointMap_smfePolicyStar hshort)
  refine ⟨hind.1, hind.2.1, hind.2.2.1, hind.2.2.2.1, hind.2.2.2.2.1, hind.2.2.2.2.2, ?_⟩
  intro θ' p' u' phi' psi' B' chi' hsol'
  obtain ⟨hθ', hp', hu', hB', hchi', hphi', hpsi'⟩ := eq_fixedPt_of_isSMFEFBODESol hshort hsol'
  subst hθ'
  exact ⟨rfl, hp', hu', hB', hchi', hphi', hpsi'⟩

end WellPosednessTheorem

/-! ### 2. Interior Margin Recovery and Unconstrained `eq:smfe_control` Well-Posedness -/

/-- Effective budget-adjoint bound `chiBound prm`: `0` when `IsBudgetSurplusHorizon prm` holds
(since `B_T > 0` for all admissible policies so `χ = 2 K^b min(0, B_T) = 0`), and `barChi prm`
otherwise. -/
noncomputable def chiBound (prm : ModelParams) : ℝ := by
  classical exact if IsBudgetSurplusHorizon prm then 0 else barChi prm

/-- Definitional expansion of `chiBound`. -/
theorem chiBound_def (prm : ModelParams) :
    chiBound prm = by classical exact if IsBudgetSurplusHorizon prm then 0 else barChi prm := rfl

/-- Nonnegativity of `chiBound prm`. -/
theorem chiBound_nonneg (prm : ModelParams) : 0 ≤ chiBound prm := by
  classical
  rw [chiBound_def]; split_ifs with h
  · exact le_rfl
  · exact (barChi_pos prm).le

/-- Under any admissible policy `θ` and simplex flow `p` (in particular `(θ, minorEquilP prm θ)`),
`|budgetAdjoint prm θ p| ≤ chiBound prm`. -/
theorem abs_budgetAdjoint_le_chiBound {prm : ModelParams} {θ : PrincipalPolicy} {p : ℝ → StateDist}
    (hθ : IsAdmissiblePolicy prm θ) (hp_cont : ContinuousOn p (Icc 0 prm.T))
    (hp : ∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet) :
    |budgetAdjoint prm θ p| ≤ chiBound prm := by
  classical
  have hint := intervalIntegrable_budgetDrift hθ
    (hp_cont.aestronglyMeasurable measurableSet_Icc) hp
  rw [chiBound_def]; split_ifs with hSur
  · rw [budgetAdjoint_eq_zero_of_isBudgetSurplusHorizon hSur hθ hp hint, abs_zero]
  · exact abs_budgetAdjoint_le hθ hp hint

/-- Uniform interior-margin condition guaranteeing that the unconstrained `eq:smfe_control`
feedback `h_4` stays strictly inside `(0, 1)^3 × (0, V)` on `[0, T]` along `(p, u, φ, ψ, χ)`
whenever `|χ| ≤ chiBound prm`. When `IsRecommendedInterior prm` holds (`bar_λ^e < 1, bar_v < V`),
`IsBudgetSurplusHorizon prm` gives `chiBound prm = 0` and all remaining terms are `O(T)`, so
`IsShortInteriorMargin prm` holds unconditionally for all sufficiently short `T > 0`. -/
def IsShortInteriorMargin (prm : ModelParams) : Prop :=
  let M_SI : ℝ := 2 * (2 * prm.beta * barPhi prm + prm.beta * barU prm * barPsi prm) +
    prm.beta * barU prm * prm.beta * (2 * barPhi prm + barU prm * barPsi prm) +
    (prm.mS + prm.mI) * chiBound prm
  let M_R : ℝ := prm.mR * chiBound prm / prm.KR
  let M_v : ℝ := (2 * barPhi prm + 2 * barU prm * barPsi prm + prm.mv * chiBound prm) / prm.Kv
  M_SI < hessianStrongConvexConst prm *
      min (min prm.barLS (1 - prm.barLS)) (min prm.barLI (1 - prm.barLI)) ∧
    M_R < min prm.barLR (1 - prm.barLR) ∧
    M_v < min prm.barV (prm.V - prm.barV)

/-- Definitional expansion of `IsShortInteriorMargin`. -/
theorem isShortInteriorMargin_def (prm : ModelParams) : IsShortInteriorMargin prm =
    (let M_SI : ℝ := 2 * (2 * prm.beta * barPhi prm + prm.beta * barU prm * barPsi prm) +
        prm.beta * barU prm * prm.beta * (2 * barPhi prm + barU prm * barPsi prm) +
        (prm.mS + prm.mI) * chiBound prm
      let M_R : ℝ := prm.mR * chiBound prm / prm.KR
      let M_v : ℝ := (2 * barPhi prm + 2 * barU prm * barPsi prm + prm.mv * chiBound prm) / prm.Kv
      M_SI < hessianStrongConvexConst prm *
          min (min prm.barLS (1 - prm.barLS)) (min prm.barLI (1 - prm.barLI)) ∧
        M_R < min prm.barLR (1 - prm.barLR) ∧
        M_v < min prm.barV (prm.V - prm.barV)) := rfl

private lemma abs_coord_le_norm'' (x : StateDist) (e : HealthState) : |x e| ≤ ‖x‖ :=
  abs_coord_le_norm x e

private lemma abs_simplex_coord'' {p : StateDist} (hp : p ∈ simplexSet) (e : HealthState) :
    |p e| ≤ 1 := by
  have hmem := ODE.mem_massSimplex_iff.mp (simplexSet_def ▸ hp)
  rw [abs_of_nonneg (hmem.1 e)]; exact ODE.coord_le_of_mem_massSimplex (simplexSet_def ▸ hp) e

/-- Under `IsShortConvexHorizon prm` and `IsShortInteriorMargin prm`, the unconstrained SMFE
control `hamiltonianUnconstrainedOpt prm p u phi psi chi` stays strictly inside `(0, 1)^3 × (0, V)`
and therefore agrees with `hamiltonianBoxOpt prm p u phi psi chi`. -/
theorem hamiltonianUnconstrainedOpt_mem_of_isShortInteriorMargin {prm : ModelParams}
    (hConv : IsShortConvexHorizon prm) (hInt : IsShortInteriorMargin prm)
    {p u phi psi : StateDist} {chi : ℝ}
    (hp : p ∈ simplexSet) (hu : ∀ e, u e ∈ Icc 0 (barU prm)) (hφ : ‖phi‖ ≤ barPhi prm)
    (hψ : ‖psi‖ ≤ barPsi prm) (hχ : |chi| ≤ chiBound prm) :
    let uOpt := hamiltonianUnconstrainedOpt prm p u phi psi chi
    uOpt.1 ∈ Ioo 0 1 ∧ uOpt.2.1 ∈ Ioo 0 1 ∧ uOpt.2.2.1 ∈ Ioo 0 1 ∧ uOpt.2.2.2 ∈ Ioo 0 prm.V := by
  intro uOpt
  set lS := uOpt.1; set lI := uOpt.2.1; set lR := uOpt.2.2.1; set v := uOpt.2.2.2
  have heq := hamiltonianUnconstrainedOpt_eq_smfe_control (prm := prm) p u phi psi chi
    (by
      have hd := det_hessian_ge_of_isShortConvexHorizon hConv hp hu hφ hψ
      have hpos : 0 < 1 / 2 * prm.KS * prm.KI := by have := prm.hKS; have := prm.hKI; positivity
      exact (lt_of_lt_of_le hpos hd).ne')
  set q := hamiltonianQ prm.beta p u phi psi
  set n := hamiltonianN prm p u phi psi
  set M_SI : ℝ := 2 * (2 * prm.beta * barPhi prm + prm.beta * barU prm * barPsi prm) +
    prm.beta * barU prm * prm.beta * (2 * barPhi prm + barU prm * barPsi prm) +
    (prm.mS + prm.mI) * chiBound prm
  set M_R : ℝ := prm.mR * chiBound prm / prm.KR
  set M_v : ℝ := (2 * barPhi prm + 2 * barU prm * barPsi prm + prm.mv * chiBound prm) / prm.Kv
  have hSI_nn : 0 ≤ M_SI := by
    have := prm.hbeta.le; have := barPhi_nonneg prm; have := (barU_pos prm).le
    have := barPsi_nonneg prm; have := prm.hmS.le; have := prm.hmI.le; have := chiBound_nonneg prm
    dsimp only [M_SI]; positivity
  have hR_nn : 0 ≤ M_R := by
    have := prm.hmR.le; have := chiBound_nonneg prm; have := prm.hKR.le
    dsimp only [M_R]; positivity
  have hv_nn : 0 ≤ M_v := by
    have := barPhi_nonneg prm; have := (barU_pos prm).le; have := barPsi_nonneg prm
    have := prm.hmv.le; have := chiBound_nonneg prm; have := prm.hKv.le
    dsimp only [M_v]; positivity
  have hInt' := hInt
  rw [isShortInteriorMargin_def] at hInt'
  have hmSI_pos : 0 < hessianStrongConvexConst prm *
      min (min prm.barLS (1 - prm.barLS)) (min prm.barLI (1 - prm.barLI)) :=
    lt_of_le_of_lt hSI_nn hInt'.1
  have hmSI_min_pos : 0 < min (min prm.barLS (1 - prm.barLS)) (min prm.barLI (1 - prm.barLI)) :=
    (mul_pos_iff_of_pos_left (hessianStrongConvexConst_pos prm)).mp hmSI_pos
  have hbarLS_Ioo : prm.barLS ∈ Ioo 0 1 :=
    ⟨(lt_min_iff.mp (lt_min_iff.mp hmSI_min_pos).1).1,
      sub_pos.mp (lt_min_iff.mp (lt_min_iff.mp hmSI_min_pos).1).2⟩
  have hbarLI_Ioo : prm.barLI ∈ Ioo 0 1 :=
    ⟨(lt_min_iff.mp (lt_min_iff.mp hmSI_min_pos).2).1,
      sub_pos.mp (lt_min_iff.mp (lt_min_iff.mp hmSI_min_pos).2).2⟩
  have hpS := abs_simplex_coord'' hp .S; have hpI := abs_simplex_coord'' hp .I
  have hpR := abs_simplex_coord'' hp .R
  have huSI : |u .S - u .I| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu .S).1, (hu .I).2], by linarith [(hu .S).2, (hu .I).1]⟩
  have huSR : |u .S - u .R| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu .S).1, (hu .R).2], by linarith [(hu .S).2, (hu .R).1]⟩
  have hφSI : |phi .S - phi .I| ≤ 2 * barPhi prm := by
    have h1 := (abs_coord_le_norm'' phi .S).trans hφ
    have h2 := (abs_coord_le_norm'' phi .I).trans hφ
    exact (abs_sub _ _).trans (by linarith)
  have hφSR : |phi .S - phi .R| ≤ 2 * barPhi prm := by
    have h1 := (abs_coord_le_norm'' phi .S).trans hφ
    have h2 := (abs_coord_le_norm'' phi .R).trans hφ
    exact (abs_sub _ _).trans (by linarith)
  have hφIS : |phi .I - phi .S| ≤ 2 * barPhi prm := by rw [abs_sub_comm]; exact hφSI
  have hψS : |psi .S| ≤ barPsi prm := (abs_coord_le_norm'' psi .S).trans hψ
  have hb0 := prm.hbeta.le; have hbu0 := (barU_pos prm).le
  have hq_le : |q| ≤ 2 * prm.beta * barPhi prm + prm.beta * barU prm * barPsi prm := by
    rw [show q = prm.beta * p .I * p .S * (phi .I - phi .S) +
        prm.beta * p .I * (u .S - u .I) * psi .S from hamiltonianQ_def _ _ _ _ _]
    refine (abs_add_le _ _).trans ?_
    have h1 : |prm.beta * p .I * p .S * (phi .I - phi .S)| ≤ 2 * prm.beta * barPhi prm := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos prm.hbeta]
      have ha := (mul_le_mul hpI hpS (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hb := (mul_le_mul_of_nonneg_left ha hb0).trans_eq (mul_one _)
      rw [mul_assoc prm.beta]
      exact (mul_le_mul hb hφIS (abs_nonneg _) hb0).trans_eq
        (show prm.beta * (2 * barPhi prm) = 2 * prm.beta * barPhi prm by ring)
    have h2 : |prm.beta * p .I * (u .S - u .I) * psi .S| ≤ prm.beta * barU prm * barPsi prm := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos prm.hbeta]
      have ha := (mul_le_mul_of_nonneg_left hpI hb0).trans_eq (mul_one _)
      exact mul_le_mul (mul_le_mul ha huSI (abs_nonneg _) hb0) hψS (abs_nonneg _)
        (mul_nonneg hb0 hbu0)
    linarith
  have hn_dev : |n - prm.KI| ≤ prm.beta * barU prm * prm.beta *
      (2 * barPhi prm + barU prm * barPsi prm) := by
    refine (abs_hamiltonianN_sub_le hp hu hφ hψ).trans ?_
    rw [hamiltonianNDevBound_def]
    have hnn := mul_nonneg (mul_nonneg (sq_nonneg prm.beta) (sq_nonneg (barU prm)))
      (barPsi_nonneg prm)
    have hid : prm.beta * barU prm * prm.beta * (2 * barPhi prm + barU prm * barPsi prm) =
        2 * prm.beta ^ 2 * barU prm * barPhi prm +
          prm.beta ^ 2 * barU prm ^ 2 * barPsi prm := by ring
    linarith
  have hM_S : |prm.mS * p .S * chi| ≤ prm.mS * chiBound prm := by
    rw [abs_mul, abs_mul, abs_of_pos prm.hmS]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hpS prm.hmS.le).trans_eq (mul_one _)) hχ
      (abs_nonneg _) prm.hmS.le
  have hM_I : |prm.mI * p .I * chi| ≤ prm.mI * chiBound prm := by
    rw [abs_mul, abs_mul, abs_of_pos prm.hmI]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hpI prm.hmI.le).trans_eq (mul_one _)) hχ
      (abs_nonneg _) prm.hmI.le
  have hquad_pos : hessianStrongConvexConst prm * ((lS - prm.barLS) ^ 2 + (lI - prm.barLI) ^ 2) ≤
      prm.KS * (lS - prm.barLS) ^ 2 + 2 * q * (lS - prm.barLS) * (lI - prm.barLI) +
        n * (lI - prm.barLI) ^ 2 :=
    quad2D_form_ge_strongConvex hConv hp hu hφ hψ (lS - prm.barLS) (lI - prm.barLI)
  have hquad_eq : prm.KS * (lS - prm.barLS) ^ 2 + 2 * q * (lS - prm.barLS) * (lI - prm.barLI) +
        n * (lI - prm.barLI) ^ 2 =
      (lS - prm.barLS) * ((prm.KS * lS + q * lI) - prm.KS * prm.barLS - q * prm.barLI) +
      (lI - prm.barLI) * ((q * lS + n * lI) - q * prm.barLS - n * prm.barLI) := by ring
  have h1 := heq.1; have h2 := heq.2.1
  change prm.KS * prm.barLS - prm.mS * p .S * chi = prm.KS * lS + q * lI at h1
  change prm.KI * prm.barLI - prm.mI * p .I * chi = q * lS + n * lI at h2
  have hr1 : |((prm.KS * lS + q * lI) - prm.KS * prm.barLS - q * prm.barLI)| ≤
      |q| + prm.mS * chiBound prm := by
    rw [← h1, show prm.KS * prm.barLS - prm.mS * p .S * chi - prm.KS * prm.barLS - q * prm.barLI =
      -(q * prm.barLI + prm.mS * p .S * chi) by ring, abs_neg]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hbarLI_Ioo.1]
    exact add_le_add ((mul_le_mul_of_nonneg_left hbarLI_Ioo.2.le (abs_nonneg q)).trans_eq
      (mul_one _)) hM_S
  have hr2 : |((q * lS + n * lI) - q * prm.barLS - n * prm.barLI)| ≤
      |q| + |n - prm.KI| + prm.mI * chiBound prm := by
    rw [← h2, show prm.KI * prm.barLI - prm.mI * p .I * chi - q * prm.barLS - n * prm.barLI =
      -(q * prm.barLS + (n - prm.KI) * prm.barLI + prm.mI * p .I * chi) by ring, abs_neg]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hM_I)
    rw [abs_mul, abs_mul, abs_of_pos hbarLS_Ioo.1, abs_of_pos hbarLI_Ioo.1]
    exact add_le_add ((mul_le_mul_of_nonneg_left hbarLS_Ioo.2.le (abs_nonneg _)).trans_eq
      (mul_one _)) ((mul_le_mul_of_nonneg_left hbarLI_Ioo.2.le (abs_nonneg _)).trans_eq
      (mul_one _))
  set r := Real.sqrt ((lS - prm.barLS) ^ 2 + (lI - prm.barLI) ^ 2)
  have hr_cs : (lS - prm.barLS) * ((prm.KS * lS + q * lI) - prm.KS * prm.barLS - q * prm.barLI) +
        (lI - prm.barLI) * ((q * lS + n * lI) - q * prm.barLS - n * prm.barLI) ≤
      r * M_SI := by
    have hcs1 : |lS - prm.barLS| ≤ r := Real.abs_le_sqrt (by linarith [sq_nonneg (lI - prm.barLI)])
    have hcs2 : |lI - prm.barLI| ≤ r := Real.abs_le_sqrt (by linarith [sq_nonneg (lS - prm.barLS)])
    have hab1 : (lS - prm.barLS) * ((prm.KS * lS + q * lI) - prm.KS * prm.barLS - q * prm.barLI) ≤
        r * (|q| + prm.mS * chiBound prm) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul hcs1 hr1 (abs_nonneg _) (Real.sqrt_nonneg _))
    have hab2 : (lI - prm.barLI) * ((q * lS + n * lI) - q * prm.barLS - n * prm.barLI) ≤
        r * (|q| + |n - prm.KI| + prm.mI * chiBound prm) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul hcs2 hr2 (abs_nonneg _) (Real.sqrt_nonneg _))
    have h_msi : M_SI = 2 * (2 * prm.beta * barPhi prm + prm.beta * barU prm * barPsi prm) +
        prm.beta * barU prm * prm.beta * (2 * barPhi prm + barU prm * barPsi prm) +
        prm.mS * chiBound prm + prm.mI * chiBound prm := by dsimp only [M_SI]; ring
    have hsum : (|q| + prm.mS * chiBound prm) + (|q| + |n - prm.KI| + prm.mI * chiBound prm) ≤
        M_SI := by linarith
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    exact (add_le_add hab1 hab2).trans (by
      calc r * (|q| + prm.mS * chiBound prm) + r * (|q| + |n - prm.KI| + prm.mI * chiBound prm)
        _ = r * ((|q| + prm.mS * chiBound prm) + (|q| + |n - prm.KI| + prm.mI * chiBound prm)) := by
            ring
        _ ≤ r * M_SI := mul_le_mul_of_nonneg_left hsum hr_nn)
  have hr_le : hessianStrongConvexConst prm * r ≤ M_SI := by
    by_cases hr0 : r = 0
    · rw [hr0, mul_zero]; exact hSI_nn
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      have hsq : r ^ 2 = (lS - prm.barLS) ^ 2 + (lI - prm.barLI) ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hineq : hessianStrongConvexConst prm * r ^ 2 ≤ r * M_SI := by
        rw [hsq]; exact hquad_pos.trans (hquad_eq ▸ hr_cs)
      exact (mul_le_mul_iff_right₀ hr_pos).mp (by
        linarith [show hessianStrongConvexConst prm * r * r =
            hessianStrongConvexConst prm * r ^ 2 by ring,
          show M_SI * r = r * M_SI by ring])
  have hm_pos := hessianStrongConvexConst_pos prm
  have hlS_diff : |lS - prm.barLS| < min prm.barLS (1 - prm.barLS) := by
    have h1 : hessianStrongConvexConst prm * |lS - prm.barLS| ≤ M_SI :=
      (mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (by linarith [sq_nonneg (lI - prm.barLI)]))
        hm_pos.le).trans hr_le
    exact lt_of_mul_lt_mul_left (h1.trans_lt (hInt'.1.trans_le (mul_le_mul_of_nonneg_left
      (min_le_left _ _) hm_pos.le))) hm_pos.le
  have hlI_diff : |lI - prm.barLI| < min prm.barLI (1 - prm.barLI) := by
    have h1 : hessianStrongConvexConst prm * |lI - prm.barLI| ≤ M_SI :=
      (mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (by linarith [sq_nonneg (lS - prm.barLS)]))
        hm_pos.le).trans hr_le
    exact lt_of_mul_lt_mul_left (h1.trans_lt (hInt'.1.trans_le (mul_le_mul_of_nonneg_left
      (min_le_right _ _) hm_pos.le))) hm_pos.le
  have hlR_diff : |lR - prm.barLR| < min prm.barLR (1 - prm.barLR) := by
    have h3 : lR - prm.barLR = -(prm.mR * p .R * chi / prm.KR) := by linarith [heq.2.2.1]
    have hM_R : |lR - prm.barLR| ≤ M_R := by
      rw [h3, abs_neg, abs_div, abs_of_pos prm.hKR, abs_mul, abs_mul, abs_of_pos prm.hmR]
      refine div_le_div_of_nonneg_right ?_ prm.hKR.le
      exact mul_le_mul ((mul_le_mul_of_nonneg_left hpR prm.hmR.le).trans_eq (mul_one _)) hχ
        (abs_nonneg _) prm.hmR.le
    exact hM_R.trans_lt hInt'.2.1
  have hv_diff : |v - prm.barV| < min prm.barV (prm.V - prm.barV) := by
    have h4 : v - prm.barV = (p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
        prm.mv * p .S * chi) / prm.Kv := by
      have hv_eq : v = prm.barV + p .S / prm.Kv * (phi .S - phi .R) -
          (u .S - u .R) / prm.Kv * psi .S + prm.mv / prm.Kv * p .S * chi := heq.2.2.2
      rw [hv_eq]; field_simp [prm.hKv.ne']; ring
    have hM_v : |v - prm.barV| ≤ M_v := by
      rw [h4, abs_div, abs_of_pos prm.hKv]
      refine div_le_div_of_nonneg_right ?_ prm.hKv.le
      have ht1 : |p .S * (phi .S - phi .R)| ≤ 2 * barPhi prm := by
        rw [abs_mul]; exact (mul_le_mul hpS hφSR (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have ht2 : |(u .S - u .R) * psi .S| ≤ barU prm * barPsi prm := by
        rw [abs_mul]; exact mul_le_mul huSR hψS (abs_nonneg _) hbu0
      have ht3 : |prm.mv * p .S * chi| ≤ prm.mv * chiBound prm := by
        rw [abs_mul, abs_mul, abs_of_pos prm.hmv]
        exact mul_le_mul ((mul_le_mul_of_nonneg_left hpS prm.hmv.le).trans_eq (mul_one _)) hχ
          (abs_nonneg _) prm.hmv.le
      have hnn := mul_nonneg hbu0 (barPsi_nonneg prm)
      exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2))
        ht3)).trans (by linarith)
    exact hM_v.trans_lt hInt'.2.2
  obtain ⟨hlS_lo, hlS_hi⟩ := abs_lt.mp hlS_diff
  obtain ⟨hlI_lo, hlI_hi⟩ := abs_lt.mp hlI_diff
  obtain ⟨hlR_lo, hlR_hi⟩ := abs_lt.mp hlR_diff
  obtain ⟨hv_lo, hv_hi⟩ := abs_lt.mp hv_diff
  exact ⟨⟨by linarith [min_le_left prm.barLS (1 - prm.barLS)],
      by linarith [min_le_right prm.barLS (1 - prm.barLS)]⟩,
    ⟨by linarith [min_le_left prm.barLI (1 - prm.barLI)],
      by linarith [min_le_right prm.barLI (1 - prm.barLI)]⟩,
    ⟨by linarith [min_le_left prm.barLR (1 - prm.barLR)],
      by linarith [min_le_right prm.barLR (1 - prm.barLR)]⟩,
    ⟨by linarith [min_le_left prm.barV (prm.V - prm.barV)],
      by linarith [min_le_right prm.barV (prm.V - prm.barV)]⟩⟩

/-- Solution predicate for the unconstrained SMFE FBODE system `(eq:smfe_fbode)` +
`(eq:smfe_control)` with pointwise admissibility `(0, 1)^3 × (0, V)` inside `contPolicyBox prm`. -/
def IsSMFEFBODEUnconstrainedSol (prm : ModelParams) (θ : ContPolicy prm.T)
    (p u phi psi : ℝ → StateDist) (B : ℝ → ℝ) (chi : ℝ) : Prop :=
  let pPol := θ.toPrincipalPolicy prm.hT.le
  (∀ t : Icc (0 : ℝ) prm.T,
    θ t 0 ∈ Ioo 0 1 ∧ θ t 1 ∈ Ioo 0 1 ∧ θ t 2 ∈ Ioo 0 1 ∧ θ t 3 ∈ Ioo 0 prm.V) ∧
    ContinuousOn p (Icc 0 prm.T) ∧ ContinuousOn u (Icc 0 prm.T) ∧
    ContinuousOn B (Icc 0 prm.T) ∧ ContinuousOn phi (Icc 0 prm.T) ∧
    ContinuousOn psi (Icc 0 prm.T) ∧
    (∀ t ∈ Icc 0 prm.T, p t ∈ simplexSet) ∧
    p 0 = prm.pi0 ∧ u prm.T = 0 ∧ B 0 = prm.b0 ∧
    phi prm.T = 0 ∧ psi 0 = 0 ∧ chi = 2 * prm.Kb * min 0 (B prm.T) ∧
    (∀ t ∈ Icc 0 prm.T, p t = prm.pi0 + ∫ s in (0 : ℝ)..t,
      minorKfpRhs prm.beta prm.gamma prm.eta (pPol.v s) (pPol.lI s * p s .I)
        (minorBestRespS prm pPol (fun r => pPol.lI r * p r .I) (u s) s) (p s)) ∧
    (∀ t ∈ Icc 0 prm.T, u t = 0 - ∫ s in t..prm.T,
      minorHjbRhs prm pPol (fun r => pPol.lI r * p r .I) s (u s)) ∧
    (∀ t ∈ Icc 0 prm.T, B t = prm.b0 + ∫ s in (0 : ℝ)..t, budgetDrift prm pPol (p s) s) ∧
    (∀ t ∈ Icc 0 prm.T, phi t = 0 - ∫ s in t..prm.T,
      phiAdjointDrift prm (p s) (u s) (phi s) (psi s) chi
        (pPol.lS s) (pPol.lI s) (pPol.lR s) (pPol.v s)) ∧
    (∀ t ∈ Icc 0 prm.T, psi t = 0 + ∫ s in (0 : ℝ)..t,
      psiAdjointDrift prm (p s) (u s) (phi s) (psi s) (pPol.lS s) (pPol.lI s) (pPol.v s)) ∧
    (∀ t : Icc (0 : ℝ) prm.T,
      (θ t 0, θ t 1, θ t 2, θ t 3) =
        hamiltonianUnconstrainedOpt prm (p t.1) (u t.1) (phi t.1) (psi t.1) chi)

/-- Every `IsSMFEFBODEUnconstrainedSol` under `IsShortWellPosedHorizon prm` is an
`IsSMFEFBODESol` (unconstrained optimality on interior controls implies box optimality). -/
theorem IsSMFEFBODEUnconstrainedSol.to_isSMFEFBODESol {prm : ModelParams}
    (hshort : IsShortWellPosedHorizon prm) {θ : ContPolicy prm.T} {p u phi psi : ℝ → StateDist}
    {B : ℝ → ℝ} {chi : ℝ} (h : IsSMFEFBODEUnconstrainedSol prm θ p u phi psi B chi) :
    IsSMFEFBODESol prm θ p u phi psi B chi := by
  rcases h with ⟨hIoo, hpc, huc, hBc, hphic, hpsic, hpsimp, hp0, huT, hB0, hphiT, hpsi0, hchi,
    hpsol, husol, hBsol, hphisol, hpsisol, hopt⟩
  have hθ : θ ∈ contPolicyBox prm := fun t => ⟨Ioo_subset_Icc_self (hIoo t).1,
    Ioo_subset_Icc_self (hIoo t).2.1, Ioo_subset_Icc_self (hIoo t).2.2.1,
    Ioo_subset_Icc_self (hIoo t).2.2.2⟩
  have ha := ContPolicy.isAdmissiblePolicy hθ
  have hAdj := hshort.2.1.to_isShortAdjointHorizon
  obtain ⟨hp_eq, hu_eq, -, -, hphi_eq, hpsi_eq⟩ :=
    minor_budget_adjoint_eqOn_of_fbode hshort hθ hpc huc hphic hpsic hp0 huT hchi
      hpsol husol hBsol hphisol hpsisol
  refine ⟨hθ, hpc, huc, hBc, hphic, hpsic, hpsimp, hp0, huT, hB0, hphiT, hpsi0, hchi, hpsol,
    husol, hBsol, hphisol, hpsisol, fun t y _ => ?_⟩
  have hdet : 0 < prm.KS * hamiltonianN prm (p t.1) (u t.1) (phi t.1) (psi t.1) -
      hamiltonianQ prm.beta (p t.1) (u t.1) (phi t.1) (psi t.1) ^ 2 := by
    have hd := det_hessian_ge_of_isShortConvexHorizon hshort.2.1 (p := p t.1) (u := u t.1)
      (phi := phi t.1) (psi := psi t.1) (hpsimp t.1 t.2)
      (fun e => by rw [hu_eq t.2]; exact minorEquilU_mem_barU ha t.2 e)
      (by rw [hphi_eq t.2]; exact norm_smfePhi_minorEquil_le ha hAdj t.2)
      (by rw [hpsi_eq t.2]; exact norm_smfePsi_minorEquil_le ha hAdj t.2)
    have hpos : 0 < 1 / 2 * prm.KS * prm.KI := by have := prm.hKS; have := prm.hKI; positivity
    exact lt_of_lt_of_le hpos hd
  have hmin := isMinOn_univ_hamiltonianUnconstrainedOpt prm (p t.1) (u t.1) (phi t.1) (psi t.1)
    chi hdet (mem_univ (y 0, y 1, y 2, y 3))
  dsimp only [Set.mem_ofPred_eq] at hmin ⊢
  simpa only [← hopt t] using hmin

/-- **Theorem `thm:well_posedness` (Unconstrained `eq:smfe_control` SMFE FBODE System).**
Under `IsShortWellPosedHorizon prm` and `IsShortInteriorMargin prm`, the unique solution from
`thm_well_posedness` lies strictly in `(0, 1)^3 × (0, V)` pointwise on `[0, T]`, satisfies the exact
unconstrained matrix equation `eq:smfe_control` (`IsSMFEFBODEUnconstrainedSol`), and is unique among
all continuous solutions in `[0, 1]^3 × [0, V]`. -/
theorem thm_well_posedness_unconstrained {prm : ModelParams}
    (hshort : IsShortWellPosedHorizon prm) (hInt : IsShortInteriorMargin prm) :
    let θStar := smfePolicyStar prm
    let pPol := θStar.toPrincipalPolicy prm.hT.le
    let p := minorEquilP prm pPol; let u := minorEquilU prm pPol
    let chi := budgetAdjoint prm pPol p
    let phi := smfePhi prm pPol p u chi; let psi := smfePsi prm pPol p u chi
    let B := budgetTraj prm pPol p
    IsSMFEFBODEUnconstrainedSol prm θStar p u phi psi B chi ∧
      (∀ {θ' : ContPolicy prm.T} {p' u' phi' psi' : ℝ → StateDist} {B' : ℝ → ℝ} {chi' : ℝ},
        IsSMFEFBODEUnconstrainedSol prm θ' p' u' phi' psi' B' chi' →
          θ' = θStar ∧ EqOn p' p (Icc 0 prm.T) ∧ EqOn u' u (Icc 0 prm.T) ∧
            EqOn B' B (Icc 0 prm.T) ∧ chi' = chi ∧
            EqOn phi' phi (Icc 0 prm.T) ∧ EqOn psi' psi (Icc 0 prm.T)) := by
  intro θStar pPol p u chi phi psi B
  obtain ⟨hsol, hu_b, _, hphi_b, hpsi_b, _, huniq⟩ := thm_well_posedness hshort
  have ha := ContPolicy.isAdmissiblePolicy (smfePolicyStar_mem_contPolicyBox prm)
  have hAdj := hshort.2.1.to_isShortAdjointHorizon
  have hχ : |chi| ≤ chiBound prm := abs_budgetAdjoint_le_chiBound ha
    (continuousOn_minorEquilP prm pPol) (fun _ hs => minorEquilP_mem_simplex prm pPol hs)
  have hmem_unc (t : Icc (0 : ℝ) prm.T) :
      let uOpt := hamiltonianUnconstrainedOpt prm (p t.1) (u t.1) (phi t.1) (psi t.1) chi
      uOpt.1 ∈ Ioo 0 1 ∧ uOpt.2.1 ∈ Ioo 0 1 ∧ uOpt.2.2.1 ∈ Ioo 0 1 ∧ uOpt.2.2.2 ∈ Ioo 0 prm.V :=
    hamiltonianUnconstrainedOpt_mem_of_isShortInteriorMargin hshort.2.1 hInt
      (minorEquilP_mem_simplex prm pPol t.2) (fun e => hu_b t.1 t.2 e) (hphi_b t.1 t.2)
      (hpsi_b t.1 t.2) hχ
  have hopt_eq (t : Icc (0 : ℝ) prm.T) :
      (θStar t 0, θStar t 1, θStar t 2, θStar t 3) =
        hamiltonianUnconstrainedOpt prm (p t.1) (u t.1) (phi t.1) (psi t.1) chi := by
    have hfix := smfeFixedPointMap_smfePolicyStar hshort
    have ht_eq := congrFun (congrArg DFunLike.coe hfix.symm) t
    rw [ht_eq, smfeFixedPointMap_apply hshort.1 hshort.2.1 (smfePolicyStar_mem_contPolicyBox prm) t]
    have hm := hmem_unc t
    have hbox := hamiltonianBoxOpt_eq_unconstrained_of_mem hshort.2.1
      (minorEquilP_mem_simplex prm pPol t.2) (minorEquilU_mem_barU ha t.2)
      (norm_smfePhi_minorEquil_le ha hAdj t.2) (norm_smfePsi_minorEquil_le ha hAdj t.2) chi
      ⟨Ioo_subset_Icc_self hm.1, Ioo_subset_Icc_self hm.2.1, Ioo_subset_Icc_self hm.2.2.1,
        Ioo_subset_Icc_self hm.2.2.2⟩
    dsimp only [pPol] at hbox
    simp only [hamiltonianBoxPolicyVec_apply_zero, hamiltonianBoxPolicyVec_apply_one,
      hamiltonianBoxPolicyVec_apply_two, hamiltonianBoxPolicyVec_apply_three,
      ← hamiltonianBoxOpt_def]
    exact hbox
  refine ⟨?_, fun hsol' => huniq (hsol'.to_isSMFEFBODESol hshort)⟩
  rcases hsol with ⟨_, hpc, huc, hBc, hphic, hpsic, hpsimp, hp0, huT, hB0, hphiT, hpsi0, hchi,
    hpsol, husol, hBsol, hphisol, hpsisol, _⟩
  refine ⟨fun t => ?_, hpc, huc, hBc, hphic, hpsic, hpsimp, hp0, huT, hB0, hphiT, hpsi0, hchi,
    hpsol, husol, hBsol, hphisol, hpsisol, hopt_eq⟩
  have hm := hmem_unc t
  rw [← hopt_eq t] at hm
  exact hm

/-- Helper lemma: `barU`, `barPhi`, `barPsi` are all bounded by `T` times fixed `T = 1` caps when
`0 < T ≤ 1`. -/
private lemma bounds_le_T_caps_of_le_one {prm : ModelParams} (hT1 : prm.T ≤ 1) :
    let p1 : ModelParams := { prm with T := 1, hT := zero_lt_one }
    barU prm ≤ prm.T * barU p1 ∧
      barPhi prm ≤ prm.T * barPhi p1 ∧
      barPsi prm ≤ prm.T * barPsi p1 := by
  intro p1
  have hT := prm.hT
  have hm0 : 0 ≤ prm.mS + prm.mI + prm.mR + prm.mv * prm.V := by
    have := prm.hmS.le; have := prm.hmI.le; have := prm.hmR.le
    have := prm.hmv.le; have := prm.hV.le; positivity
  have hU : barU prm ≤ prm.T * barU p1 := by
    rw [barU_def, barU_def]; dsimp only [p1]; linarith [mul_comm prm.cI prm.T]
  have hU1 : barU prm ≤ barU p1 :=
    hU.trans ((mul_le_mul_of_nonneg_right hT1 (barU_pos p1).le).trans_eq (one_mul _))
  have hB : barB prm ≤ barB p1 := by
    rw [barB_def, barB_def]; dsimp only [p1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hT1 hm0)
  have hChi : barChi prm ≤ barChi p1 := by
    rw [barChi_def, barChi_def]
    exact mul_le_mul_of_nonneg_left hB (mul_nonneg zero_le_two prm.hKb.le)
  have hForce : phiForceBound prm ≤ phiForceBound p1 := by
    rw [phiForceBound_def, phiForceBound_def]; dsimp only [p1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hChi hm0)
  have hK : phiPsiCouplingBound prm ≤ phiPsiCouplingBound p1 := by
    rw [phiPsiCouplingBound_def, phiPsiCouplingBound_def]; dsimp only [p1]
    have := prm.hbeta.le; have := (barU_pos prm).le; gcongr
  have hL1 : phiLipBound prm ≤ phiLipBound p1 := by
    rw [phiLipBound_def, phiLipBound_def]; dsimp only [p1]; gcongr
  have hL2 : psiLipBound prm ≤ psiLipBound p1 := by
    rw [psiLipBound_def, psiLipBound_def]; dsimp only [p1]; gcongr
  have hexp1 : Real.exp (prm.T * phiLipBound prm) ≤ Real.exp (phiLipBound p1) := by
    rw [Real.exp_le_exp]
    exact (mul_le_mul hT1 hL1 (phiLipBound_nonneg prm) zero_le_one).trans_eq (one_mul _)
  have hexp12 : Real.exp (prm.T * (phiLipBound prm + psiLipBound prm)) ≤
      Real.exp (phiLipBound p1 + psiLipBound p1) := by
    rw [Real.exp_le_exp]
    exact (mul_le_mul hT1 (add_le_add hL1 hL2)
      (add_nonneg (phiLipBound_nonneg prm) (psiLipBound_nonneg prm)) zero_le_one).trans_eq
      (one_mul _)
  have hPsi_T : barPsi prm ≤ prm.T * barPsi p1 := by
    rw [barPsi_def, barPsi_def]
    simp only [show p1.T = 1 from rfl, one_pow, one_mul]
    have hPeq : psiPhiCouplingBound prm = psiPhiCouplingBound p1 := rfl
    have h1 := (phiForceBound_pos prm).le; have h2 := (phiForceBound_pos p1).le
    have h3 := psiPhiCouplingBound_nonneg prm; have h4 := psiPhiCouplingBound_nonneg p1
    have hT0 := hT.le; rw [hPeq]
    have hT2 : prm.T ^ 2 ≤ prm.T := by nlinarith
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hT2 hForce h1 hT0)
      zero_le_two) le_rfl h4 (mul_nonneg zero_le_two (mul_nonneg hT0 h2))
    have hmul2 := mul_le_mul hmul hexp12 (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hT0 h2)) h4)
    exact (le_trans (le_of_eq (by ring)) hmul2).trans_eq (by ring)
  have hPsi1 : barPsi prm ≤ barPsi p1 :=
    hPsi_T.trans ((mul_le_mul_of_nonneg_right hT1 (barPsi_nonneg p1)).trans_eq (one_mul _))
  have hPhi_T : barPhi prm ≤ prm.T * barPhi p1 := by
    rw [barPhi_def, barPhi_def]
    simp only [show p1.T = 1 from rfl, one_mul]
    have h1 := (phiForceBound_pos prm).le; have h2 := (phiForceBound_pos p1).le
    have h3 := phiPsiCouplingBound_nonneg prm; have h4 := phiPsiCouplingBound_nonneg p1
    have h5 := barPsi_nonneg prm; have h6 := barPsi_nonneg p1; have hT0 := hT.le
    have hsum : phiForceBound prm + phiPsiCouplingBound prm * barPsi prm ≤
        phiForceBound p1 + phiPsiCouplingBound p1 * barPsi p1 :=
      add_le_add hForce (mul_le_mul hK hPsi1 h5 h4)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsum hT0) hexp1 (Real.exp_pos _).le
      (mul_nonneg hT0 (add_nonneg h2 (mul_nonneg h4 h6)))
    refine hmul.trans_eq ?_; ring
  exact ⟨hU, hPhi_T, hPsi_T⟩

/-- Unconditional existence of a strictly positive horizon threshold `T₀ > 0` satisfying both
`IsShortWellPosedHorizon` and `IsShortInteriorMargin` (so `thm_well_posedness_unconstrained`
applies) whenever `IsRecommendedInterior prm` holds. -/
theorem exists_isShortWellPosedAndInteriorHorizon {prm : ModelParams}
    (hRec : IsRecommendedInterior prm) :
    ∃ T₀ > 0, ∀ {T : ℝ} (hT : 0 < T), T < T₀ →
      IsShortWellPosedHorizon { prm with T := T, hT := hT } ∧
        IsShortInteriorMargin { prm with T := T, hT := hT } := by
  obtain ⟨T₁, hT₁, hWP⟩ := exists_isShortWellPosedHorizon prm
  have hm0 : 0 < prm.mS + prm.mI + prm.mR + prm.mv * prm.V := by
    have := prm.hmS; have := prm.hmI; have := prm.hmR; have := prm.hmv; have := prm.hV; positivity
  have hmSI_pos : 0 < hessianStrongConvexConst prm *
      min (min prm.barLS (1 - prm.barLS)) (min prm.barLI (1 - prm.barLI)) := by
    have h1 := prm.hbarLS; have h2 := hRec.1; have h3 := prm.hbarLI; have h4 := hRec.2.1
    have h5 := hessianStrongConvexConst_pos prm; positivity
  have hmR_pos : 0 < min prm.barLR (1 - prm.barLR) :=
    lt_min prm.hbarLR (sub_pos.mpr hRec.2.2.1)
  have hmv_pos : 0 < min prm.barV (prm.V - prm.barV) :=
    lt_min prm.hbarV (sub_pos.mpr hRec.2.2.2)
  let p1 : ModelParams := { prm with T := 1, hT := zero_lt_one }
  let K_S : ℝ := 2 * (2 * prm.beta * barPhi p1 + prm.beta * barU p1 * barPsi p1) +
    prm.beta * barU p1 * prm.beta * (2 * barPhi p1 + barU p1 * barPsi p1) + 1
  let K_v : ℝ := (2 * barPhi p1 + 2 * barU p1 * barPsi p1) / prm.Kv + 1
  have hKS_pos : 0 < K_S := by
    have := prm.hbeta.le; have := barPhi_nonneg p1; have := (barU_pos p1).le
    have := barPsi_nonneg p1; dsimp only [K_S]; positivity
  have hKv_pos : 0 < K_v := by
    have := barPhi_nonneg p1; have := (barU_pos p1).le; have := barPsi_nonneg p1
    have := prm.hKv.le; dsimp only [K_v]; positivity
  let T_sur := prm.b0 / (prm.mS + prm.mI + prm.mR + prm.mv * prm.V)
  have hT_sur : 0 < T_sur := div_pos prm.hb0 hm0
  let T_S := (hessianStrongConvexConst prm *
      min (min prm.barLS (1 - prm.barLS)) (min prm.barLI (1 - prm.barLI))) / K_S
  let T_v := min prm.barV (prm.V - prm.barV) / K_v
  refine ⟨min T₁ (min 1 (min T_sur (min T_S T_v))),
    lt_min hT₁ (lt_min zero_lt_one (lt_min hT_sur (lt_min (div_pos hmSI_pos hKS_pos)
      (div_pos hmv_pos hKv_pos)))), ?_⟩
  intro T hT hT_lt
  have hT_1 : T < T₁ := (lt_min_iff.mp hT_lt).1
  have hT1 : T ≤ 1 := (lt_min_iff.mp (lt_min_iff.mp hT_lt).2).1.le
  have hT_sur' : T < T_sur := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hT_lt).2).2).1
  have hT_S : T < T_S := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp
    (lt_min_iff.mp hT_lt).2).2).2).1
  have hT_v : T < T_v := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp
    (lt_min_iff.mp hT_lt).2).2).2).2
  let p' : ModelParams := { prm with T := T, hT := hT }
  have hSur : IsBudgetSurplusHorizon p' := by
    rw [isBudgetSurplusHorizon_def]; dsimp only [p']
    exact (lt_div_iff₀' hm0).mp hT_sur'
  have hχ0 : chiBound p' = 0 := by
    classical
    rw [chiBound_def]; split_ifs; rfl
  obtain ⟨hU, hPhi, hPsi⟩ := bounds_le_T_caps_of_le_one (prm := p') hT1
  change barU p' ≤ T * barU p1 at hU
  change barPhi p' ≤ T * barPhi p1 at hPhi
  change barPsi p' ≤ T * barPsi p1 at hPsi
  have hU1 : barU p' ≤ barU p1 :=
    hU.trans ((mul_le_mul_of_nonneg_right hT1 (barU_pos p1).le).trans_eq (one_mul _))
  have hPsi1 : barPsi p' ≤ barPsi p1 :=
    hPsi.trans ((mul_le_mul_of_nonneg_right hT1 (barPsi_nonneg p1)).trans_eq (one_mul _))
  have hPhi1 : barPhi p' ≤ barPhi p1 :=
    hPhi.trans ((mul_le_mul_of_nonneg_right hT1 (barPhi_nonneg p1)).trans_eq (one_mul _))
  refine ⟨hWP hT hT_1, ?_⟩
  rw [isShortInteriorMargin_def, hχ0]
  have hb_eq : p'.beta = prm.beta := rfl
  have hSI_le : 2 * (2 * p'.beta * barPhi p' + p'.beta * barU p' * barPsi p') +
      p'.beta * barU p' * p'.beta * (2 * barPhi p' + barU p' * barPsi p') +
      (p'.mS + p'.mI) * 0 ≤ T * K_S := by
    have := prm.hbeta.le; have := hT.le; have := (barU_pos p').le; have := barPsi_nonneg p'
    have := barPhi_nonneg p'; have := (barU_pos p1).le; have := barPsi_nonneg p1
    have := barPhi_nonneg p1
    have ht1 : prm.beta * barPhi p' ≤ T * (prm.beta * barPhi p1) :=
      (mul_le_mul_of_nonneg_left hPhi prm.hbeta.le).trans_eq (by ring)
    have ht2 : prm.beta * barU p' * barPsi p' ≤ T * (prm.beta * barU p1 * barPsi p1) := by
      have ha : prm.beta * barU p' ≤ prm.beta * barU p1 :=
        mul_le_mul_of_nonneg_left hU1 prm.hbeta.le
      exact (mul_le_mul ha hPsi (barPsi_nonneg p') (by positivity)).trans_eq (by ring)
    have ht3 : prm.beta * barU p' * prm.beta * (2 * barPhi p' + barU p' * barPsi p') ≤
        T * (prm.beta * barU p1 * prm.beta * (2 * barPhi p1 + barU p1 * barPsi p1)) := by
      have ha : prm.beta * barU p' * prm.beta ≤ prm.beta * barU p1 * prm.beta :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU1 prm.hbeta.le) prm.hbeta.le
      have hb : 2 * barPhi p' + barU p' * barPsi p' ≤ T * (2 * barPhi p1 + barU p1 * barPsi p1) :=
        calc 2 * barPhi p' + barU p' * barPsi p'
          _ ≤ 2 * (T * barPhi p1) + barU p1 * (T * barPsi p1) :=
              add_le_add (mul_le_mul_of_nonneg_left hPhi zero_le_two)
                (mul_le_mul hU1 hPsi (barPsi_nonneg p') (barU_pos p1).le)
          _ = T * (2 * barPhi p1 + barU p1 * barPsi p1) := by ring
      exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (by ring)
    rw [hb_eq]; dsimp only [K_S]; linarith
  have hv_le : (2 * barPhi p' + 2 * barU p' * barPsi p' + p'.mv * 0) / p'.Kv ≤ T * K_v := by
    have := hT.le; have := (barU_pos p1).le; have := barPsi_nonneg p'; have := prm.hKv
    have hnum : 2 * barPhi p' + 2 * barU p' * barPsi p' + p'.mv * 0 ≤
        T * (2 * barPhi p1 + 2 * barU p1 * barPsi p1) := by
      calc 2 * barPhi p' + 2 * barU p' * barPsi p' + p'.mv * 0
        _ ≤ 2 * (T * barPhi p1) + 2 * barU p1 * (T * barPsi p1) + 0 := by
            have ha := mul_le_mul_of_nonneg_left hPhi zero_le_two
            have hb := mul_le_mul (mul_le_mul_of_nonneg_left hU1 zero_le_two) hPsi
              (barPsi_nonneg p') (by positivity)
            linarith
        _ = T * (2 * barPhi p1 + 2 * barU p1 * barPsi p1) := by ring
    have hdiv : (2 * barPhi p' + 2 * barU p' * barPsi p' + p'.mv * 0) / p'.Kv ≤
        T * ((2 * barPhi p1 + 2 * barU p1 * barPsi p1) / prm.Kv) :=
      (div_le_div_of_nonneg_right hnum prm.hKv.le).trans_eq
        (by rw [show p'.Kv = prm.Kv from rfl]; ring)
    dsimp only [K_v]; nlinarith [hT.le]
  have hTKS : T * K_S < hessianStrongConvexConst p' *
      min (min p'.barLS (1 - p'.barLS)) (min p'.barLI (1 - p'.barLI)) :=
    (lt_div_iff₀ hKS_pos).mp hT_S
  have hTKv : T * K_v < min p'.barV (p'.V - p'.barV) := (lt_div_iff₀ hKv_pos).mp hT_v
  refine ⟨hSI_le.trans_lt hTKS, ?_, hv_le.trans_lt hTKv⟩
  simpa only [mul_zero, zero_div] using hmR_pos

/-! ### 3. Source Discrepancy Witnesses for `thm:well_posedness` and Appendix A -/

section SourceErrataWitnesses

/-- **Erratum witness (Theorem `thm:well_posedness` / Lemma `lemma:h_convexity`)**:
In `main.tex`, Theorem `thm:well_posedness` asserts `f(M) ⊂ M` merely under "large `V`", without
requiring `bar_λ^e < 1` or small-budget / margin conditions (`IsShortInteriorMargin prm`).
For every threshold `V₀ : ℝ`, there is an admissible model satisfying `IsRecommendedInterior prm`,
`IsShortMinorHorizon prm`, `IsShortConvexHorizon prm`, `V₀ ≤ prm.V`, and `B_T < 0` (`χ < 0`),
for which the unconstrained `eq:smfe_control` feedback exits `[0, 1]^3 × [0, V]` at `t = T`
(`λ^{R*}_T > 1` and `v^*_T < 0`). -/
theorem counterexample_unconstrained_map_exits_box (V₀ : ℝ) :
    ∃ prm : ModelParams,
      IsRecommendedInterior prm ∧ IsShortMinorHorizon prm ∧ IsShortConvexHorizon prm ∧
      V₀ ≤ prm.V ∧
      ∃ θ : ContPolicy prm.T, θ ∈ contPolicyBox prm ∧
        let pPol := θ.toPrincipalPolicy prm.hT.le
        let p := minorEquilP prm pPol; let u := minorEquilU prm pPol
        let chi := budgetAdjoint prm pPol p
        let phi := smfePhi prm pPol p u chi; let psi := smfePsi prm pPol p u chi
        let uOpt := hamiltonianUnconstrainedOpt prm (p prm.T) (u prm.T) (phi prm.T) (psi prm.T)
          chi
        1 < uOpt.2.2.1 ∧ uOpt.2.2.2 < 0 := by
  let V : ℝ := max 1 (V₀ + 1)
  have hV_ge1 : 1 ≤ V := le_max_left _ _
  have hV_gt : 0 < V := lt_of_lt_of_le zero_lt_one hV_ge1
  have hV0_le : V₀ ≤ V := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  let pi0 : StateDist := stateDistMk (1 / 2) 0 (1 / 2)
  have hpi0 : pi0 ∈ ODE.massSimplex HealthState 1 := by
    rw [← simplexSet_def, stateDistMk_mem_simplexSet_iff]; norm_num
  let prm : ModelParams :=
    { T := 1 / (100 * V), hT := by positivity
      beta := 1 / 10, hbeta := by norm_num
      gamma := 1 / 10, hgamma := by norm_num
      eta := 0, heta := le_rfl
      cI := 1 / 10, hcI := by norm_num
      Kp := 1 / 10, hKp := by norm_num
      KS := 10 ^ 12, hKS := by norm_num
      KI := 10 ^ 12, hKI := by norm_num
      KR := 1 / 1000, hKR := by norm_num
      Kv := 1 / V, hKv := by positivity
      Kb := 1000, hKb := by norm_num
      mS := 1 / 10, hmS := by norm_num
      mI := 1 / 10, hmI := by norm_num
      mR := 1000 * V, hmR := by positivity
      mv := 1 / 10, hmv := by norm_num
      barLS := 1 / 2, hbarLS := by norm_num
      barLI := 1 / 2, hbarLI := by norm_num
      barLR := 9 / 10, hbarLR := by norm_num
      barV := 1 / 2, hbarV := by norm_num
      pi0, hpi0, b0 := 1, hb0 := by norm_num, V, hV := hV_gt }
  have hRec : IsRecommendedInterior prm := by
    rw [isRecommendedInterior_def]; refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    dsimp only [prm]; linarith
  have hT_le : prm.T ≤ 1 / 100 := by
    dsimp only [prm]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith [(abs_le.mp this).2]
  have hexp_m : Real.exp (minorOdeLip prm * prm.T) < 2 := by
    refine (Real.exp_le_exp.mpr ?_).trans_lt hexp_half
    have hL_le : minorOdeLip prm ≤ 1 + 2 * V := by
      rw [minorOdeLip_def]; dsimp only [prm]; linarith
    refine (mul_le_mul_of_nonneg_right hL_le prm.hT.le).trans ?_
    rw [show prm.T = 1 / (100 * V) from rfl, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [hV_ge1]
  have hMin : IsShortMinorHorizon prm := by
    rw [isShortMinorHorizon_def, minorContractFactor_def]
    have hexp_pos : 0 < Real.exp (minorOdeLip prm * prm.T) := Real.exp_pos _
    have hT0 := prm.hT.le
    have hT2 : prm.T ^ 2 ≤ 1 := by nlinarith
    have hb' : prm.beta = 1 / 10 := rfl
    have hc' : prm.cI = 1 / 10 := rfl
    rw [hb', hc']
    have h1 : 1 + (1 / 10) * (1 / 10) * prm.T / 2 +
        (1 / 10) ^ 2 * (1 / 10) * prm.T ^ 2 * Real.exp (minorOdeLip prm * prm.T) ≤ 2 := by
      calc 1 + (1 / 10) * (1 / 10) * prm.T / 2 +
            (1 / 10) ^ 2 * (1 / 10) * prm.T ^ 2 * Real.exp (minorOdeLip prm * prm.T)
        _ ≤ 1 + (1 / 10) * (1 / 10) * (1 / 100) / 2 + (1 / 10) ^ 2 * (1 / 10) * 1 * 2 := by
            gcongr
        _ ≤ 2 := by norm_num
    have h2 : 2 * (1 / 10) * prm.T * Real.exp (minorOdeLip prm * prm.T) ≤ 1 / 200 := by
      calc 2 * (1 / 10) * prm.T * Real.exp (minorOdeLip prm * prm.T)
        _ ≤ 2 * (1 / 10) * (1 / 100) * 2 := by gcongr
        _ = 1 / 250 := by norm_num
        _ ≤ 1 / 200 := by norm_num
    have h3 : 2 * (1 / 10) * prm.T * Real.exp (minorOdeLip prm * prm.T) *
        (1 + (1 / 10) * (1 / 10) * prm.T / 2 +
          (1 / 10) ^ 2 * (1 / 10) * prm.T ^ 2 * Real.exp (minorOdeLip prm * prm.T)) ≤
        (1 / 200) * 2 := mul_le_mul h2 h1 (by positivity) (by positivity)
    linarith
  have hb_eq : prm.beta = 1 / 10 := rfl
  have hg_eq : prm.gamma = 1 / 10 := rfl
  have he_eq : prm.eta = 0 := rfl
  have hV_eq : prm.V = V := rfl
  have hU_le : barU prm ≤ 1 / 1000 := by
    rw [barU_def, show prm.cI = 1 / 10 from rfl]; linarith [hT_le]
  have hU_nn : 0 ≤ barU prm := (barU_pos prm).le
  have hB_le : barB prm ≤ 12 := by
    rw [barB_def]; dsimp only [prm]
    rw [show (1 / 10 + 1 / 10 + 1000 * V + 1 / 10 * V) * (1 / (100 * V)) =
        (1 / 5 + 10001 / 10 * V) / (100 * V) by ring]
    have h1 : (1 / 5 + 10001 / 10 * V) / (100 * V) ≤ 11 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hChi_le : barChi prm ≤ 24000 := by
    rw [barChi_def, show prm.Kb = 1000 from rfl]; linarith [hB_le]
  have hChi_nn : 0 ≤ barChi prm := (barChi_pos prm).le
  have hForce_le : phiForceBound prm ≤ 24010000 * V := by
    rw [phiForceBound_def]
    have hm_eq : prm.Kp = 1 / 10 ∧ prm.mS = 1 / 10 ∧ prm.mI = 1 / 10 ∧
        prm.mR = 1000 * V ∧ prm.mv = 1 / 10 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hm_eq.1, hm_eq.2.1, hm_eq.2.2.1, hm_eq.2.2.2.1, hm_eq.2.2.2.2]
    nlinarith [hChi_le, hChi_nn, hV_ge1]
  have hexp_1 : Real.exp (prm.T * phiLipBound prm) < 2 := by
    refine (Real.exp_le_exp.mpr ?_).trans_lt hexp_half
    rw [phiLipBound_def, hb_eq, hg_eq, he_eq, hV_eq]
    have h1 : 4 * (1 / 10) + 3 * (1 / 10) ^ 2 * barU prm + 2 * V + 2 * (1 / 10) + 2 * 0 ≤
        1 + 2 * V := by linarith [hU_le]
    have h2 := mul_le_mul_of_nonneg_left h1 prm.hT.le
    refine h2.trans ?_
    rw [show prm.T = 1 / (100 * V) from rfl, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith [hV_ge1]
  have hexp_12 : Real.exp (prm.T * (phiLipBound prm + psiLipBound prm)) < 2 := by
    refine (Real.exp_le_exp.mpr ?_).trans_lt hexp_half
    rw [phiLipBound_def, psiLipBound_def, hb_eq, hg_eq, he_eq, hV_eq]
    have h1 : 4 * (1 / 10) + 3 * (1 / 10) ^ 2 * barU prm + 2 * V + 2 * (1 / 10) + 2 * 0 +
        (2 * (1 / 10) + (1 / 10) ^ 2 * barU prm + 2 * V + 2 * (1 / 10) + 2 * 0) ≤
        2 + 4 * V := by linarith [hU_le]
    have h2 := mul_le_mul_of_nonneg_left h1 prm.hT.le
    refine h2.trans ?_
    rw [show prm.T = 1 / (100 * V) from rfl, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith [hV_ge1]
  have hK1_le : phiPsiCouplingBound prm ≤ 1 := by
    rw [phiPsiCouplingBound_def, hb_eq]
    have hUsq : barU prm ^ 2 ≤ (1 / 1000) ^ 2 := by nlinarith [hU_nn, hU_le]
    linarith [hU_le]
  have hK2_le : psiPhiCouplingBound prm ≤ 1 := by
    rw [psiPhiCouplingBound_def, hb_eq]; norm_num
  have hAdj : IsShortAdjointHorizon prm := by
    rw [isShortAdjointHorizon_def, adjointContractionFactor_def]
    have hk1 := phiPsiCouplingBound_nonneg prm; have hk2 := psiPhiCouplingBound_nonneg prm
    have ht2 : prm.T ^ 2 ≤ (1 / 100) ^ 2 := by nlinarith [prm.hT.le, hT_le]
    have h1 : prm.T ^ 2 * phiPsiCouplingBound prm * psiPhiCouplingBound prm ≤ 1 / 10000 :=
      (by gcongr : prm.T ^ 2 * phiPsiCouplingBound prm * psiPhiCouplingBound prm ≤
        (1 / 100) ^ 2 * 1 * 1).trans (by norm_num)
    have he12 := (Real.exp_pos (prm.T * (phiLipBound prm + psiLipBound prm))).le
    have h2 := mul_le_mul h1 hexp_12.le he12 (by positivity)
    linarith
  have hPsi_le : barPsi prm ≤ 9604 := by
    rw [barPsi_def]
    have hp1 := (phiForceBound_pos prm).le; have hk2 := psiPhiCouplingBound_nonneg prm
    have hT2_V : prm.T ^ 2 * phiForceBound prm ≤ 2401 := by
      have h1 : prm.T ^ 2 * (24010000 * V) ≤ 2401 := by
        rw [show prm.T = 1 / (100 * V) from rfl,
          show (1 / (100 * V)) ^ 2 * (24010000 * V) = 2401 / V by field_simp; ring,
          div_le_iff₀ hV_gt]
        linarith [hV_ge1]
      exact (mul_le_mul_of_nonneg_left hForce_le (sq_nonneg _)).trans h1
    have hA : 2 * prm.T ^ 2 * phiForceBound prm * psiPhiCouplingBound prm ≤ 4802 := by
      calc 2 * prm.T ^ 2 * phiForceBound prm * psiPhiCouplingBound prm
        _ = 2 * (prm.T ^ 2 * phiForceBound prm) * psiPhiCouplingBound prm := by ring
        _ ≤ 2 * 2401 * 1 := by
            have := mul_nonneg (sq_nonneg prm.T) hp1
            gcongr
        _ = 4802 := by norm_num
    have he0 := (Real.exp_pos (prm.T * (phiLipBound prm + psiLipBound prm))).le
    exact (mul_le_mul hA hexp_12.le he0 (by norm_num)).trans (by norm_num)
  have hPhi_le : barPhi prm ≤ 480400 := by
    rw [barPhi_def]
    have hk1 := phiPsiCouplingBound_nonneg prm; have hbs := barPsi_nonneg prm
    have hT0 := prm.hT.le
    have hT_F : prm.T * phiForceBound prm ≤ 240100 := by
      have h1 : prm.T * (24010000 * V) = 240100 := by
        rw [show prm.T = 1 / (100 * V) from rfl]; field_simp; ring
      exact (mul_le_mul_of_nonneg_left hForce_le hT0).trans_eq h1
    have hsum : prm.T * (phiForceBound prm + phiPsiCouplingBound prm * barPsi prm) ≤ 240200 := by
      calc prm.T * (phiForceBound prm + phiPsiCouplingBound prm * barPsi prm)
        _ = prm.T * phiForceBound prm + prm.T * (phiPsiCouplingBound prm * barPsi prm) := by ring
        _ ≤ 240100 + (1 / 100) * (1 * 9604) := by gcongr
        _ ≤ 240200 := by norm_num
    exact (mul_le_mul hsum hexp_1.le (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hConv : IsShortConvexHorizon prm := by
    rw [isShortConvexHorizon_def]; refine ⟨hAdj, ?_⟩
    have hPhi_nn := barPhi_nonneg prm; have hPsi_nn := barPsi_nonneg prm
    have hq_le : hamiltonianQBound prm ≤ 97000 := by
      rw [hamiltonianQBound_def, hb_eq]
      calc 2 * (1 / 10) * barPhi prm + (1 / 10) * barU prm * barPsi prm
        _ ≤ 2 * (1 / 10) * 480400 + (1 / 10) * (1 / 1000) * 9604 := by gcongr
        _ ≤ 97000 := by norm_num
    have hn_le : hamiltonianNDevBound prm ≤ 10 := by
      rw [hamiltonianNDevBound_def, hb_eq]
      have hUsq : barU prm ^ 2 ≤ (1 / 1000) ^ 2 := by nlinarith [hU_nn, hU_le]
      calc 2 * (1 / 10) ^ 2 * barU prm * barPhi prm +
            1 / 2 * (1 / 10) ^ 2 * barU prm ^ 2 * barPsi prm
        _ ≤ 2 * (1 / 10) ^ 2 * (1 / 1000) * 480400 +
            1 / 2 * (1 / 10) ^ 2 * (1 / 1000) ^ 2 * 9604 := by gcongr
        _ ≤ 10 := by norm_num
    have hq_sq : hamiltonianQBound prm ^ 2 ≤ 97000 ^ 2 :=
      sq_le_sq' (by linarith [hamiltonianQBound_nonneg prm]) hq_le
    rw [show prm.KS = 10 ^ 12 from rfl, show prm.KI = 10 ^ 12 from rfl]
    nlinarith [hq_sq, hn_le]
  refine ⟨prm, hRec, hMin, hConv, hV0_le, 0, zero_mem_contPolicyBox prm, ?_⟩
  set pPol := (0 : ContPolicy prm.T).toPrincipalPolicy prm.hT.le
  set p := minorEquilP prm pPol; set u := minorEquilU prm pPol
  set chi := budgetAdjoint prm pPol p
  set phi := smfePhi prm pPol p u chi; set psi := smfePsi prm pPol p u chi
  have ha := ContPolicy.isAdmissiblePolicy (zero_mem_contPolicyBox prm)
  have hzero_Icc : ∀ (f : Icc (0 : ℝ) prm.T → ℝ) (s : ℝ), (∀ x, f x = 0) →
      IccExtend prm.hT.le f s = 0 := fun f s hf => by
    dsimp only [IccExtend]
    have hfx : f (projIcc 0 prm.T prm.hT.le s) = 0 := hf _
    exact hfx
  have hpPol0 : ∀ s, pPol.lS s = 0 ∧ pPol.lI s = 0 ∧ pPol.lR s = 0 ∧ pPol.v s = 0 := fun s => by
    simp only [pPol, ContPolicy.toPrincipalPolicy_lS, ContPolicy.toPrincipalPolicy_lI,
      ContPolicy.toPrincipalPolicy_lR, ContPolicy.toPrincipalPolicy_v]
    exact ⟨hzero_Icc _ s fun _ => rfl, hzero_Icc _ s fun _ => rfl,
      hzero_Icc _ s fun _ => rfl, hzero_Icc _ s fun _ => rfl⟩
  have hp_const : ∀ t ∈ Icc 0 prm.T, p t = pi0 := by
    have hZ0 : minorEquilZ prm pPol = 0 := by
      ext s; change pPol.lI s * minorEquilP prm pPol s .I = 0
      rw [(hpPol0 s).2.1, zero_mul]
    have hp_int : ∀ t ∈ Icc 0 prm.T, pi0 = prm.pi0 + ∫ s in (0 : ℝ)..t,
        minorKfpRhs prm.beta prm.gamma prm.eta (pPol.v s) (minorEquilZ prm pPol s)
          (minorBestRespS prm pPol (minorEquilZ prm pPol) (u s) s) pi0 := fun t ht => by
      have h0 : ∀ s ∈ uIcc (0 : ℝ) t, minorKfpRhs prm.beta prm.gamma prm.eta (pPol.v s)
          (minorEquilZ prm pPol s) (minorBestRespS prm pPol (minorEquilZ prm pPol) (u s) s) pi0 =
          0 := fun s _ => by
        have hv0 := (hpPol0 s).2.2.2
        have hZ0s : minorEquilZ prm pPol s = 0 := congrFun hZ0 s
        ext e; cases e <;> simp only [minorKfpRhs_apply_S, minorKfpRhs_apply_I,
          minorKfpRhs_apply_R, PiLp.zero_apply, pi0, stateDistMk_apply_S, stateDistMk_apply_I,
          stateDistMk_apply_R, hv0, hZ0s, show prm.eta = 0 from rfl] <;> ring
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, add_zero]
    have hmf := isMFNE_minorEquil hMin ha
    have ha_m : IsAdmissibleMinorControl prm.T (minorEquilAlpha prm pPol) := hmf.1.1
    have hflow_lip := isCaratheodoryLipschitzOn_minorKfpRhs ha (measurable_indicator_minorEquilZ ha)
      (fun _ h => minorEquilZ_mem_Icc ha h)
      (((measurable_minorControl_iff (minorEquilAlpha prm pPol)).mp ha_m.1 .S).indicator
        measurableSet_Icc)
      (fun s hs => ha_m.2 s hs .S)
    have hp_sol_eq : ∀ t ∈ Icc 0 prm.T, minorEquilP prm pPol t = minorEquilP prm pPol 0 +
        ∫ s in (0 : ℝ)..t,
          minorKfpRhs prm.beta prm.gamma prm.eta (pPol.v s) (minorEquilZ prm pPol s)
            (minorEquilAlpha prm pPol s .S) (minorEquilP prm pPol s) := fun t ht => by
      have hfl := minorStateFlow_eq_add_intervalIntegral ha (measurable_indicator_minorEquilZ ha)
        (fun _ h => minorEquilZ_mem_Icc ha h) ha_m ht
      have hpt : minorEquilP prm pPol t =
          minorStateFlow prm pPol (minorEquilZ prm pPol) (minorEquilAlpha prm pPol) t :=
        (hmf.2.1 ht).symm
      rw [hpt, hfl, minorEquilP_zero]; congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : s ∈ Icc 0 prm.T :=
        ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      rw [hmf.2.1 hs0]
    have heq_p := ODE.norm_sub_le_of_eq_add_intervalIntegral hflow_lip
      (continuousOn_minorEquilP prm pPol) (continuousOn_const : ContinuousOn (fun _ => pi0) _)
      (minorKfpRhs_integrableOn_of_continuousOn ha (measurable_indicator_minorEquilZ ha)
        (((measurable_minorControl_iff (minorEquilAlpha prm pPol)).mp ha_m.1 .S).indicator
          measurableSet_Icc)
        (fun _ hs => abs_le.mpr ⟨by linarith [(minorEquilZ_mem_Icc ha hs).1],
          (minorEquilZ_mem_Icc ha hs).2⟩)
        (fun s hs => abs_le.mpr ⟨by linarith [(ha_m.2 s hs .S).1], (ha_m.2 s hs .S).2⟩)
        continuousOn_const)
      hp_sol_eq (fun r hr => by
        refine (hp_int r hr).trans ?_; congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs0 : s ∈ Icc 0 prm.T :=
          ⟨(uIcc_of_le hr.1 ▸ hs).1, (uIcc_of_le hr.1 ▸ hs).2.trans hr.2⟩
        have hα_s : minorEquilAlpha prm pPol s .S =
            minorBestRespS prm pPol (minorEquilZ prm pPol) (u s) s := by
          change (Icc 0 prm.T).indicator
            (minorBestRespControl prm pPol (minorEquilZ prm pPol) u) s .S = _
          rw [Set.indicator_of_mem hs0, minorBestRespControl_apply_S]
        rw [hα_s])
    intro t ht
    have ht_b := heq_p t ht
    have hp0 : minorEquilP prm pPol 0 = prm.pi0 := minorEquilP_zero prm pPol
    rw [hp0, show pi0 = prm.pi0 from rfl] at ht_b
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero, zero_mul] at ht_b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ht_b)
  have hB_T : budgetTraj prm pPol p prm.T ≤ -4 := by
    rw [budgetTraj_def]
    have hdr : ∀ s ∈ uIcc (0 : ℝ) prm.T, budgetDrift prm pPol (p s) s = - (1 / 20 + 500 * V) :=
      fun s hs => by
        have hs0 : s ∈ Icc 0 prm.T := uIcc_of_le prm.hT.le ▸ hs
        have hps := hp_const s hs0
        rw [budgetDrift_def, hps, (hpPol0 s).1, (hpPol0 s).2.1, (hpPol0 s).2.2.1,
          (hpPol0 s).2.2.2]
        simp only [pi0, stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]
        dsimp only [prm]; ring
    rw [intervalIntegral.integral_congr hdr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [prm]
    rw [show 1 + (1 / (100 * V) - 0) * -(1 / 20 + 500 * V) = -4 - 1 / (2000 * V) by
      field_simp; ring]
    linarith [show (0 : ℝ) ≤ 1 / (2000 * V) by positivity]
  have hchi_le : chi ≤ -8000 := by
    rw [show chi = budgetAdjoint prm pPol p from rfl, budgetAdjoint_def]
    have hm : min 0 (budgetTraj prm pPol p prm.T) = budgetTraj prm pPol p prm.T :=
      min_eq_right (by linarith)
    rw [hm]; dsimp only [prm] at hB_T ⊢; linarith
  have hIn := isAdjointInput_minorEquil ha
  have hpT : p prm.T = pi0 := hp_const prm.T ⟨prm.hT.le, le_rfl⟩
  have huT : u prm.T = 0 := minorEquilU_terminal prm pPol
  have hφT : phi prm.T = 0 := smfePhi_terminal hIn chi
  have hdet_ne : prm.KS * hamiltonianN prm (p prm.T) (u prm.T) (phi prm.T) (psi prm.T) -
      hamiltonianQ prm.beta (p prm.T) (u prm.T) (phi prm.T) (psi prm.T) ^ 2 ≠ 0 := by
    have hd := det_hessian_ge_of_isShortConvexHorizon hConv
      (minorEquilP_mem_simplex prm pPol ⟨prm.hT.le, le_rfl⟩)
      (minorEquilU_mem_barU ha ⟨prm.hT.le, le_rfl⟩)
      (norm_smfePhi_minorEquil_le ha hAdj ⟨prm.hT.le, le_rfl⟩)
      (norm_smfePsi_minorEquil_le ha hAdj ⟨prm.hT.le, le_rfl⟩)
    have hpos : 0 < 1 / 2 * prm.KS * prm.KI := by have := prm.hKS; have := prm.hKI; positivity
    exact (lt_of_lt_of_le hpos hd).ne'
  have heq := hamiltonianUnconstrainedOpt_eq_smfe_control (prm := prm) (p prm.T) (u prm.T)
    (phi prm.T) (psi prm.T) chi hdet_ne
  refine ⟨?_, ?_⟩
  · change 1 < (hamiltonianUnconstrainedOpt prm (p prm.T) (u prm.T) (phi prm.T) (psi prm.T)
        chi).2.2.1
    have h3 := heq.2.2.1
    rw [hpT] at h3
    simp only [pi0, stateDistMk_apply_R] at h3
    have heq' : prm.barLR - prm.mR * (1 / 2) * chi / prm.KR =
        9 / 10 + 500000 * V * (-chi) := by
      dsimp only [prm]; field_simp; ring
    rw [hpT, h3, heq']
    nlinarith
  · change (hamiltonianUnconstrainedOpt prm (p prm.T) (u prm.T) (phi prm.T) (psi prm.T)
        chi).2.2.2 < 0
    have h4 := heq.2.2.2
    rw [hpT, huT, hφT] at h4
    simp only [pi0, stateDistMk_apply_S, PiLp.zero_apply, sub_zero] at h4
    have heq' : prm.barV + 1 / 2 / prm.Kv * 0 - 0 / prm.Kv * (psi prm.T) .S +
        prm.mv / prm.Kv * (1 / 2) * chi = 1 / 2 + (V / 20) * chi := by
      dsimp only [prm]; field_simp [hV_gt.ne']; ring
    rw [hpT, huT, hφT, h4, heq']
    nlinarith

/-- **Appendix A backward Grönwall exponent sign verification**:
For `A > 0` and `t < s` (the backward Grönwall integration domain `∫_t^T ... ds` in Appendix A),
`exp (A * (t - s)) < 1 < exp (A * (s - t))`. Thus the backward Grönwall factor on `[t, T]`
is `exp (A * (s - t)) > 1` (appearing with `e^{A_1 T}` after taking `sup`), whereas the literal
print formula `e^{A_1(t-s)}` is strictly less than `1`. -/
theorem backward_gronwall_exponent_note {A t s : ℝ} (hA : 0 < A) (hts : t < s) :
    Real.exp (A * (t - s)) < 1 ∧ 1 < Real.exp (A * (s - t)) :=
  ⟨Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hA (sub_neg.mpr hts)),
   Real.one_lt_exp_iff.mpr (mul_pos hA (sub_pos.mpr hts))⟩

end SourceErrataWitnesses

end Papers.arxiv_2609_19641
