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

public import Papers.arxiv_2609_19641.MinorMFG
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Minor-Agent MFNE Contraction Well-Posedness, Sensitivity, and Unclamped Counterexample

Small-horizon Banach contraction well-posedness (`prop:minor_well_posedness`), $O(T)$
policy-sensitivity estimates (Appendix A, Step 1), and an explicit MFNE counterexample to the
unclamped feedback formula (`eq:minor_control`) for *Epidemic Control using Stackelberg Mean
Field Game with Budget Constraint* (`arXiv:2609.19641`).

## Main declarations

- `simplexFlowSet`, `minorStepFlow`, `minorContractFactor`, `IsShortMinorHorizon`,
  `exists_isShortMinorHorizon`, `dist_minorStepFlow_le`: closed simplex path space, one-step
  HJB-KFP contraction operator, explicit contraction constant, and short-horizon inhabitation.
- `minorEquilPMap`, `minorEquilUMap`, `minorEquilP`, `minorEquilU`, `minorEquilZ`,
  `minorEquilAlpha`, `isMFNE_minorEquil`, `eqOn_minorEquil_of_isMFNE`,
  `prop_minor_well_posedness`: unique fixed-point equilibrium density flow, value function, and
  MFNE well-posedness under `IsShortMinorHorizon`.
- `minorLipPConst`, `minorLipUConst`, `dist_minorEquilPMap_le`, `dist_minorEquilUMap_le`:
  explicit $O(T)$ policy-sensitivity constants and Lipschitz estimates in `ContPolicy prm.T`.
- `counterexample_minor_charac_unclamped`: explicit MFNE witness on a short-horizon Table 1
  model showing that the unclamped formula `eq:minor_control` can be strictly negative at `t = 0`.

## Source correspondence

- `main.tex`:
  - Section `Model Formulation` (`Minor Agent's Game`), Proposition `prop:minor_well_posedness`:
    `simplexFlowSet`, `minorStepFlow`, `minorContractFactor`, `IsShortMinorHorizon`,
    `prop_minor_well_posedness`, `minorEquilPMap`, `minorEquilUMap`, `minorEquilP`, `minorEquilU`.
  - Appendix A, Step 1 (`Estimation on h_1`): `minorLipPConst`, `minorLipUConst`,
    `dist_minorEquilPMap_le`, `dist_minorEquilUMap_le`.

## Formalization Notes

- `eq:minor_control` in Proposition `prop:minor_charac` states
  `\hat\alpha_t(\sS) = \lambda_t^{\sS} + \frac{\beta Z_t(u_t(\sS)-u_t(\sI))}{2}` without
  clamping to `[0, 1]`. Theorem `counterexample_minor_charac_unclamped` constructs an explicit
  admissible policy and MFNE under `IsShortMinorHorizon` where this unclamped expression is
  strictly negative at `t = 0`. All results here use the `[0, 1]`-clamped feedback
  `minorBestRespS` under standard Lean axioms.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2609_19641

section MinorWellPosedness

/-! ### 1. Simplex Flow Space and One-Step HJB-KFP Operator -/

/-- Closed nonempty set of continuous simplex-valued trajectories `p ∈ C([0, T], Δ³)` with
`p(0) = π_0`. -/
def simplexFlowSet (prm : ModelParams) : Set C(Icc (0 : ℝ) prm.T, StateDist) :=
  {p | p ⟨0, left_mem_Icc.mpr prm.hT.le⟩ = prm.pi0 ∧ ∀ t : Icc (0 : ℝ) prm.T, p t ∈ simplexSet}

theorem simplexFlowSet_def (prm : ModelParams) :
    simplexFlowSet prm = {p : C(Icc (0 : ℝ) prm.T, StateDist) |
      p ⟨0, left_mem_Icc.mpr prm.hT.le⟩ = prm.pi0 ∧
        ∀ t : Icc (0 : ℝ) prm.T, p t ∈ simplexSet} := rfl

theorem isClosed_simplexSet : IsClosed simplexSet := by
  have h1 : IsClosed {p : StateDist | ∀ e : HealthState, 0 ≤ p e} := by
    rw [show {p : StateDist | ∀ e : HealthState, 0 ≤ p e} =
        ⋂ e : HealthState, (EuclideanSpace.proj (𝕜 := ℝ) e) ⁻¹' Ici 0 by ext p; simp]
    exact isClosed_iInter fun e => isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) e).continuous
  have h2 : IsClosed {p : StateDist | ∑ e : HealthState, p e = 1} := by
    have hcont : Continuous (fun p : StateDist => ∑ e : HealthState, p e) := by
      simp_rw [sum_healthState]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) HealthState.S).continuous.add
        (EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).continuous).add
        (EuclideanSpace.proj (𝕜 := ℝ) HealthState.R).continuous)
    exact isClosed_eq hcont continuous_const
  rw [simplexSet_def, ODE.massSimplex_def]
  exact h1.inter h2

theorem isClosed_simplexFlowSet (prm : ModelParams) : IsClosed (simplexFlowSet prm) := by
  have h0 : IsClosed {p : C(Icc (0 : ℝ) prm.T, StateDist) |
      p ⟨0, left_mem_Icc.mpr prm.hT.le⟩ = prm.pi0} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  have h1 : IsClosed {p : C(Icc (0 : ℝ) prm.T, StateDist) |
      ∀ t : Icc (0 : ℝ) prm.T, p t ∈ simplexSet} := by
    rw [show {p : C(Icc (0 : ℝ) prm.T, StateDist) |
          ∀ t : Icc (0 : ℝ) prm.T, p t ∈ simplexSet} =
        ⋂ t : Icc (0 : ℝ) prm.T, (fun p : C(Icc (0 : ℝ) prm.T, StateDist) => p t) ⁻¹'
          simplexSet by ext p; simp]
    exact isClosed_iInter fun t => isClosed_simplexSet.preimage (continuous_eval_const t)
  rw [simplexFlowSet_def]
  exact h0.inter h1

theorem nonempty_simplexFlowSet (prm : ModelParams) : (simplexFlowSet prm).Nonempty :=
  ⟨ContinuousMap.const _ prm.pi0, rfl, fun _ => by rw [simplexSet_def]; exact prm.hpi0⟩

noncomputable instance instCompleteSpaceSimplexFlowSet (prm : ModelParams) :
    CompleteSpace (simplexFlowSet prm) :=
  (isClosed_simplexFlowSet prm).completeSpace_coe

/-- Clamped aggregate infectious contact rate `z(t) = clamp_[0,1](l_I(t) p_I(t))` induced by a
continuous population trajectory `p ∈ C([0, T], StateDist)`. -/
noncomputable def stepZ (prm : ModelParams) (θ : PrincipalPolicy)
    (p : C(Icc (0 : ℝ) prm.T, StateDist)) (t : ℝ) : ℝ :=
  clamp01 (θ.lI t * IccExtend prm.hT.le p t .I)

theorem stepZ_mem_Icc (prm : ModelParams) (θ : PrincipalPolicy)
    (p : C(Icc (0 : ℝ) prm.T, StateDist)) (t : ℝ) : stepZ prm θ p t ∈ Icc 0 1 :=
  clamp01_mem_Icc _

theorem stepZ_eq_of_mem {prm : ModelParams} {θ : PrincipalPolicy}
    {p : C(Icc (0 : ℝ) prm.T, StateDist)} (hp : p ∈ simplexFlowSet prm)
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) (hlI : θ.lI t ∈ Icc 0 1) :
    stepZ prm θ p t = θ.lI t * p ⟨t, ht⟩ .I := by
  have hpI := simplexSet_mem_Icc (hp.2 ⟨t, ht⟩) HealthState.I
  rw [stepZ, IccExtend_of_mem prm.hT.le p ht]
  exact clamp01_eq_self ⟨mul_nonneg hlI.1 hpI.1,
    (mul_le_mul hlI.2 hpI.2 hpI.1 zero_le_one).trans_eq (one_mul _)⟩

theorem measurable_indicator_stepZ {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) (p : C(Icc (0 : ℝ) prm.T, StateDist)) :
    Measurable ((Icc 0 prm.T).indicator (stepZ prm θ p)) := by
  have hpI : Measurable ((Icc 0 prm.T).indicator
      (fun t => IccExtend prm.hT.le p t .I)) :=
    indicator_measurable_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).continuous.comp_continuousOn
        (Continuous.Icc_extend' p.continuous).continuousOn)
  rw [show (Icc 0 prm.T).indicator (stepZ prm θ p) =
      (Icc 0 prm.T).indicator (fun t => clamp01 (θ.lI t *
        (Icc 0 prm.T).indicator (fun s => IccExtend prm.hT.le p s .I) t)) by
    ext t; by_cases ht : t ∈ Icc 0 prm.T <;>
      simp [stepZ, Set.indicator_of_mem, Set.indicator_of_notMem, ht]]
  exact (measurable_clamp01.comp (hθ.2.1.mul hpI)).indicator measurableSet_Icc

/-- Minor-agent best-response contact profile `(α_S, α_I, α_R)` supported on `[0, T]` against the
continuous population trajectory `p ∈ C([0, T], StateDist)`. -/
noncomputable def stepAlpha (prm : ModelParams) (θ : PrincipalPolicy)
    (p : C(Icc (0 : ℝ) prm.T, StateDist)) : ℝ → HealthState → ℝ :=
  (Icc 0 prm.T).indicator
    (minorBestRespControl prm θ (stepZ prm θ p) (minorHjbSol prm θ (stepZ prm θ p)))

theorem isAdmissible_stepAlpha {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) (p : C(Icc (0 : ℝ) prm.T, StateDist)) :
    IsAdmissibleMinorControl prm.T (stepAlpha prm θ p) :=
  isAdmissibleMinorControl_indicator_minorBestRespControl hθ
    (measurable_indicator_stepZ hθ p) (continuousOn_minorHjbSol prm θ (stepZ prm θ p))

theorem isLocallyIntegrable_stepGen {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) (p : C(Icc (0 : ℝ) prm.T, StateDist)) :
    Matrix.IsLocallyIntegrableGenerator
      (clampedMinorGenerator prm θ (stepZ prm θ p) (stepAlpha prm θ p)) :=
  isLocallyIntegrableGenerator_clampedMinorGenerator prm θ (stepZ prm θ p) (stepAlpha prm θ p)
    (hθ.2.2.2.1.indicator measurableSet_Icc) (measurable_indicator_stepZ hθ p)
    (((measurable_minorControl_iff _).mp (isAdmissible_stepAlpha hθ p).1
      HealthState.S).indicator measurableSet_Icc)

/-- One-step HJB-KFP operator `p ↦ minorStateFlow prm θ (stepZ p) (stepAlpha p)` on
`C([0, T], StateDist)`. -/
noncomputable def minorStepFlow (prm : ModelParams) (θ : PrincipalPolicy)
    (p : C(Icc (0 : ℝ) prm.T, StateDist)) : C(Icc (0 : ℝ) prm.T, StateDist) := by
  classical
  exact if hθ : IsAdmissiblePolicy prm θ then
    ⟨fun t => minorStateFlow prm θ (stepZ prm θ p) (stepAlpha prm θ p) t,
      (continuousOn_minorStateFlow (isLocallyIntegrable_stepGen hθ p)).domRestrict⟩
  else ContinuousMap.const _ prm.pi0

theorem minorStepFlow_apply {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) (p : C(Icc (0 : ℝ) prm.T, StateDist))
    (t : Icc (0 : ℝ) prm.T) :
    minorStepFlow prm θ p t =
      minorStateFlow prm θ (stepZ prm θ p) (stepAlpha prm θ p) t := by
  classical
  simp only [minorStepFlow, dite_eq_left hθ]
  rfl

theorem minorStepFlow_mem_simplexFlowSet {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) (p : C(Icc (0 : ℝ) prm.T, StateDist)) :
    minorStepFlow prm θ p ∈ simplexFlowSet prm := by
  refine ⟨?_, fun t => ?_⟩
  · rw [minorStepFlow_apply hθ p ⟨0, left_mem_Icc.mpr prm.hT.le⟩, minorStateFlow_zero]
  · rw [minorStepFlow_apply hθ p t]
    exact minorStateFlow_mem_simplex (isLocallyIntegrable_stepGen hθ p) t.2.1

/-! ### 2. Quantitative HJB-KFP Perturbation Bounds and Contraction Factor -/

/-- Explicit contraction factor for the coupled backward-HJB / forward-KFP map on `[0, T]`. -/
noncomputable def minorContractFactor (prm : ModelParams) : ℝ :=
  2 * prm.beta * prm.T * Real.exp (minorOdeLip prm * prm.T) *
    (1 + prm.beta * prm.cI * prm.T / 2 +
      prm.beta ^ 2 * prm.cI * prm.T ^ 2 * Real.exp (minorOdeLip prm * prm.T))

theorem minorContractFactor_def (prm : ModelParams) :
    minorContractFactor prm = 2 * prm.beta * prm.T * Real.exp (minorOdeLip prm * prm.T) *
      (1 + prm.beta * prm.cI * prm.T / 2 +
        prm.beta ^ 2 * prm.cI * prm.T ^ 2 * Real.exp (minorOdeLip prm * prm.T)) := rfl

theorem minorContractFactor_nonneg (prm : ModelParams) : 0 ≤ minorContractFactor prm := by
  rw [minorContractFactor_def]
  have h1 : 0 ≤ prm.beta := prm.hbeta.le
  have h2 : 0 ≤ prm.T := prm.hT.le
  have h3 : 0 ≤ prm.cI := prm.hcI.le
  have h4 : 0 ≤ Real.exp (minorOdeLip prm * prm.T) := (Real.exp_pos _).le
  positivity

/-- Short-horizon condition guaranteeing that `minorStepFlow prm θ` is a strict contraction. -/
def IsShortMinorHorizon (prm : ModelParams) : Prop := minorContractFactor prm < 1

theorem isShortMinorHorizon_def (prm : ModelParams) :
    IsShortMinorHorizon prm = (minorContractFactor prm < 1) := rfl

theorem exists_isShortMinorHorizon (prm₀ : ModelParams) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ prm₀.T ∧
      IsShortMinorHorizon { prm₀ with T := T, hT := hT } := by
  let L := minorOdeLip prm₀
  let C := 1 + prm₀.beta * prm₀.cI / 2 + 3 * prm₀.beta ^ 2 * prm₀.cI
  let M := 12 * prm₀.beta * C + 1
  let T := min prm₀.T (min (1 / (L + 1)) (1 / M))
  have hL : 0 ≤ L := minorOdeLip_nonneg prm₀
  have hC : 1 ≤ C := by
    have hb : 0 ≤ prm₀.beta := prm₀.hbeta.le
    have hc : 0 ≤ prm₀.cI := prm₀.hcI.le
    dsimp only [C]; linarith [mul_nonneg hb hc, mul_nonneg (sq_nonneg prm₀.beta) hc]
  have hM : 1 < M := by dsimp only [M]; nlinarith [prm₀.hbeta]
  have hT_pos : 0 < T := lt_min prm₀.hT (lt_min (div_pos one_pos (by linarith))
    (div_pos one_pos (by linarith)))
  refine ⟨T, hT_pos, min_le_left _ _, ?_⟩
  let prm : ModelParams := { prm₀ with T := T, hT := hT_pos }
  have hT_le_L : T ≤ 1 / (L + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hT_le_M : T ≤ 1 / M := (min_le_right _ _).trans (min_le_right _ _)
  have hT_le1 : T ≤ 1 := hT_le_M.trans (div_le_self zero_le_one hM.le)
  have hLT : minorOdeLip prm * prm.T ≤ 1 := by
    change L * T ≤ 1
    calc L * T ≤ (L + 1) * T := mul_le_mul_of_nonneg_right (by linarith) hT_pos.le
      _ ≤ (L + 1) * (1 / (L + 1)) := mul_le_mul_of_nonneg_left hT_le_L (by linarith)
      _ = 1 := mul_one_div_cancel (by linarith)
  have hE : Real.exp (minorOdeLip prm * prm.T) < 3 :=
    (Real.exp_le_exp.mpr hLT).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have hE0 : 0 ≤ Real.exp (minorOdeLip prm * prm.T) := (Real.exp_pos _).le
  have hinner : 1 + prm.beta * prm.cI * prm.T / 2 +
      prm.beta ^ 2 * prm.cI * prm.T ^ 2 * Real.exp (minorOdeLip prm * prm.T) ≤ C := by
    change 1 + prm₀.beta * prm₀.cI * T / 2 +
      prm₀.beta ^ 2 * prm₀.cI * T ^ 2 * Real.exp (minorOdeLip prm * prm.T) ≤ C
    have hT2 : T ^ 2 ≤ 1 := by nlinarith [hT_pos.le, hT_le1]
    have h1 : prm₀.beta * prm₀.cI * T / 2 ≤ prm₀.beta * prm₀.cI / 2 := by
      nlinarith [mul_nonneg prm₀.hbeta.le prm₀.hcI.le]
    have h2 : prm₀.beta ^ 2 * prm₀.cI * T ^ 2 * Real.exp (minorOdeLip prm * prm.T) ≤
        3 * prm₀.beta ^ 2 * prm₀.cI := by
      have hbc : 0 ≤ prm₀.beta ^ 2 * prm₀.cI := mul_nonneg (sq_nonneg _) prm₀.hcI.le
      calc prm₀.beta ^ 2 * prm₀.cI * T ^ 2 * Real.exp (minorOdeLip prm * prm.T)
        _ ≤ prm₀.beta ^ 2 * prm₀.cI * 1 * 3 := by gcongr
        _ = 3 * prm₀.beta ^ 2 * prm₀.cI := by ring
    dsimp only [C]; linarith
  have hMT : 12 * prm₀.beta * T * C ≤ 1 := by
    have h12 : 0 ≤ 12 * prm₀.beta * C := by
      have hb := prm₀.hbeta.le; positivity
    have hM0 : 0 < M := by
      have hb := prm₀.hbeta.le; dsimp only [M]; positivity
    calc 12 * prm₀.beta * T * C ≤ (12 * prm₀.beta * C) * (1 / M) := by
          rw [mul_assoc (12 * prm₀.beta) T C, mul_comm T C, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hT_le_M h12
      _ ≤ M * (1 / M) := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith)
          (one_div_nonneg.mpr hM0.le)
      _ = 1 := mul_one_div_cancel hM0.ne'
  rw [isShortMinorHorizon_def, minorContractFactor_def]
  have h1m : 0 ≤ 2 * prm.beta * prm.T := mul_nonneg (mul_nonneg zero_le_two prm.hbeta.le) prm.hT.le
  have h2m : 0 ≤ 2 * prm₀.beta * T * 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two prm₀.hbeta.le) hT_pos.le) (by norm_num)
  have hin0 : 0 ≤ 1 + prm.beta * prm.cI * prm.T / 2 +
      prm.beta ^ 2 * prm.cI * prm.T ^ 2 * Real.exp (minorOdeLip prm * prm.T) := by
    have hb : 0 ≤ prm.beta := prm.hbeta.le
    have hc : 0 ≤ prm.cI := prm.hcI.le
    have hT : 0 ≤ prm.T := prm.hT.le
    positivity
  calc 2 * prm.beta * prm.T * Real.exp (minorOdeLip prm * prm.T) *
        (1 + prm.beta * prm.cI * prm.T / 2 +
          prm.beta ^ 2 * prm.cI * prm.T ^ 2 * Real.exp (minorOdeLip prm * prm.T))
    _ ≤ 2 * prm₀.beta * T * 3 * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE.le h1m) hinner hin0 h2m
    _ = (12 * prm₀.beta * T * C) / 2 := by ring
    _ ≤ 1 / 2 := by linarith
    _ < 1 := by norm_num

theorem isShortMinorHorizon_shortHorizonTableOneParams :
    IsShortMinorHorizon (shortHorizonTableOneParams (1 / 10) (by norm_num)) := by
  let prm := shortHorizonTableOneParams (1 / 10) (by norm_num)
  have hL : minorOdeLip prm = 79 / 25 := by
    rw [minorOdeLip_def]
    change 2 * ((1 / 2 : ℝ) + 1 + (2 / 25) + 0) = 79 / 25
    norm_num
  have hLT : minorOdeLip prm * prm.T ≤ 1 := by
    rw [hL]; change (79 / 25 : ℝ) * (1 / 10) ≤ 1; norm_num
  have hE : Real.exp (minorOdeLip prm * prm.T) < 3 :=
    (Real.exp_le_exp.mpr hLT).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have hE0 : 0 ≤ Real.exp (minorOdeLip prm * prm.T) := (Real.exp_pos _).le
  rw [isShortMinorHorizon_def, minorContractFactor_def]
  change 2 * (1 / 2 : ℝ) * (1 / 10) * Real.exp (minorOdeLip prm * prm.T) *
      (1 + (1 / 2) * 1 * (1 / 10) / 2 +
        (1 / 2) ^ 2 * 1 * (1 / 10) ^ 2 * Real.exp (minorOdeLip prm * prm.T)) < 1
  nlinarith

private lemma abs_minorHjb_policy_envelope_sub_le (beta l₁ l₂ Z₁ Z₂ : ℝ) (hbeta : 0 ≤ beta)
    (hl₁ : l₁ ∈ Icc 0 1) (hl₂ : l₂ ∈ Icc 0 1) (_hZ₁ : Z₁ ∈ Icc 0 1) (_hZ₂ : Z₂ ∈ Icc 0 1)
    (w : StateDist) :
    let a (l Z : ℝ) := clamp01 (minorAlphaHatS beta l 1 Z (w .S) (w .I))
    let F (l Z a' : ℝ) := (l - a') ^ 2 + beta * a' * Z * (w .I - w .S)
    |F l₁ Z₁ (a l₁ Z₁) - F l₂ Z₂ (a l₂ Z₂)| ≤
      2 * |l₁ - l₂| + beta * |w .I - w .S| * |Z₁ - Z₂| := by
  intro a F
  have ha_eq (l Z : ℝ) : a l Z = clamp01 (l + beta * Z * (w .S - w .I) / 2) := by
    simp only [a, minorAlphaHatS_def, one_mul]
  have h1 : F l₁ Z₁ (a l₁ Z₁) ≤ F l₁ Z₁ (a l₂ Z₂) := by
    have hgap := minorHjb_quad_opt_gap beta l₁ Z₁ w (a := a l₂ Z₂) (clamp01_mem_Icc _)
    rw [← ha_eq l₁ Z₁] at hgap; linarith [sq_nonneg (a l₂ Z₂ - a l₁ Z₁)]
  have h2 : F l₂ Z₂ (a l₂ Z₂) ≤ F l₂ Z₂ (a l₁ Z₁) := by
    have hgap := minorHjb_quad_opt_gap beta l₂ Z₂ w (a := a l₁ Z₁) (clamp01_mem_Icc _)
    rw [← ha_eq l₂ Z₂] at hgap; linarith [sq_nonneg (a l₁ Z₁ - a l₂ Z₂)]
  have hF_diff (a' : ℝ) (ha' : a' ∈ Icc 0 1) :
      |F l₁ Z₁ a' - F l₂ Z₂ a'| ≤ 2 * |l₁ - l₂| + beta * |w .I - w .S| * |Z₁ - Z₂| := by
    have hsq : |(l₁ - a') ^ 2 - (l₂ - a') ^ 2| ≤ 2 * |l₁ - l₂| := by
      rw [show (l₁ - a') ^ 2 - (l₂ - a') ^ 2 = (l₁ + l₂ - 2 * a') * (l₁ - l₂) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hl₁.1, hl₂.1, ha'.2], by linarith [hl₁.2, hl₂.2, ha'.1]⟩)
        (abs_nonneg _)
    have hmul : |beta * a' * Z₁ * (w .I - w .S) - beta * a' * Z₂ * (w .I - w .S)| ≤
        beta * |w .I - w .S| * |Z₁ - Z₂| := by
      rw [show beta * a' * Z₁ * (w .I - w .S) - beta * a' * Z₂ * (w .I - w .S) =
          (beta * a' * (w .I - w .S)) * (Z₁ - Z₂) by ring, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hbeta, abs_of_nonneg ha'.1]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha'.2 hbeta)
          (abs_nonneg _)).trans_eq (by ring)) (abs_nonneg _)
    calc |F l₁ Z₁ a' - F l₂ Z₂ a'|
      _ = |((l₁ - a') ^ 2 - (l₂ - a') ^ 2) +
            (beta * a' * Z₁ * (w .I - w .S) - beta * a' * Z₂ * (w .I - w .S))| := by
          dsimp only [F]; congr 1; ring
      _ ≤ |(l₁ - a') ^ 2 - (l₂ - a') ^ 2| +
            |beta * a' * Z₁ * (w .I - w .S) - beta * a' * Z₂ * (w .I - w .S)| := abs_add_le _ _
      _ ≤ 2 * |l₁ - l₂| + beta * |w .I - w .S| * |Z₁ - Z₂| := add_le_add hsq hmul
  rw [abs_le]; constructor
  · have h := (abs_le.mp (hF_diff (a l₁ Z₁) (clamp01_mem_Icc _))).1
    linarith
  · have h := (abs_le.mp (hF_diff (a l₂ Z₂) (clamp01_mem_Icc _))).2
    linarith

private lemma norm_minorHjbSol_sub_le {prm : ModelParams} {θ₁ θ₂ : PrincipalPolicy}
    {Z₁ Z₂ : ℝ → ℝ} {dθ dZ : ℝ} (hθ₁ : IsAdmissiblePolicy prm θ₁)
    (hθ₂ : IsAdmissiblePolicy prm θ₂) (hZm₁ : Measurable ((Icc 0 prm.T).indicator Z₁))
    (hZm₂ : Measurable ((Icc 0 prm.T).indicator Z₂))
    (hZb₁ : ∀ s ∈ Icc 0 prm.T, Z₁ s ∈ Icc 0 1) (hZb₂ : ∀ s ∈ Icc 0 prm.T, Z₂ s ∈ Icc 0 1)
    (hdθ : ∀ s ∈ Icc 0 prm.T, |θ₁.lS s - θ₂.lS s| ≤ dθ ∧ |θ₁.v s - θ₂.v s| ≤ dθ)
    (hdZ : ∀ s ∈ Icc 0 prm.T, |Z₁ s - Z₂ s| ≤ dZ) :
    ∀ t ∈ Icc 0 prm.T, ‖minorHjbSol prm θ₁ Z₁ t - minorHjbSol prm θ₂ Z₂ t‖ ≤
      prm.T * Real.exp (minorOdeLip prm * prm.T) *
        ((2 + prm.cI * prm.T) * dθ + prm.beta * prm.cI * prm.T * dZ) := by
  let u₁ := minorHjbSol prm θ₁ Z₁
  let u₂ := minorHjbSol prm θ₂ Z₂
  have hf₁ := isCaratheodoryLipschitzOn_minorHjbRhs prm θ₁ Z₁
    (hθ₁.1.indicator measurableSet_Icc) (hθ₁.2.2.2.1.indicator measurableSet_Icc) hZm₁
  have hf₂ := isCaratheodoryLipschitzOn_minorHjbRhs prm θ₂ Z₂
    (hθ₂.1.indicator measurableSet_Icc) (hθ₂.2.2.2.1.indicator measurableSet_Icc) hZm₂
  have hu₂_int := hf₂.integrableOn_comp (continuousOn_minorHjbSol prm θ₂ Z₂)
  have hbound := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf₁
    (continuousOn_minorHjbSol prm θ₁ Z₁) (continuousOn_minorHjbSol prm θ₂ Z₂) hu₂_int
    (fun r hr => by
      rw [minorHjbSol_terminal]
      exact minorHjbSol_eq_sub_intervalIntegral (hθ₁.1.indicator measurableSet_Icc)
        (hθ₁.2.2.2.1.indicator measurableSet_Icc) hZm₁ r hr)
    (fun r hr => by
      rw [minorHjbSol_terminal]
      exact minorHjbSol_eq_sub_intervalIntegral (hθ₂.1.indicator measurableSet_Icc)
        (hθ₂.2.2.2.1.indicator measurableSet_Icc) hZm₂ r hr)
  let K : ℝ := (2 + prm.cI * prm.T) * dθ + prm.beta * prm.cI * prm.T * dZ
  have hdθ0 : 0 ≤ dθ := (abs_nonneg _).trans (hdθ 0 (left_mem_Icc.mpr prm.hT.le)).1
  have hdZ0 : 0 ≤ dZ := (abs_nonneg _).trans (hdZ 0 (left_mem_Icc.mpr prm.hT.le))
  have hK0 : 0 ≤ K := by
    have hb0 : 0 ≤ prm.beta := prm.hbeta.le
    have hc0 : 0 ≤ prm.cI := prm.hcI.le
    have hT0 : 0 ≤ prm.T := prm.hT.le
    dsimp only [K]; positivity
  intro t ht
  have hd_le : ∀ s ∈ Icc t prm.T, ‖minorHjbRhs prm θ₁ Z₁ s (u₂ s) -
      minorHjbRhs prm θ₂ Z₂ s (u₂ s)‖ ≤ K := fun s hs => by
    have hs0 : s ∈ Icc 0 prm.T := ⟨ht.1.trans hs.1, hs.2⟩
    have hθ₁s := hθ₁.2.2.2.2 s hs0
    have hθ₂s := hθ₂.2.2.2.2 s hs0
    have huS := minorHjbSol_mem_Icc hθ₂ hZm₂ hZb₂ hs0 .S
    have huI := minorHjbSol_mem_Icc hθ₂ hZm₂ hZb₂ hs0 .I
    have huR := minorHjbSol_mem_Icc hθ₂ hZm₂ hZb₂ hs0 .R
    have hIS : |u₂ s .I - u₂ s .S| ≤ prm.cI * prm.T :=
      abs_le.mpr ⟨by linarith [huI.1, huS.2], by linarith [huI.2, huS.1]⟩
    have hSR : |u₂ s .S - u₂ s .R| ≤ prm.cI * prm.T :=
      abs_le.mpr ⟨by linarith [huS.1, huR.2], by linarith [huS.2, huR.1]⟩
    have hF := abs_minorHjb_policy_envelope_sub_le prm.beta (θ₁.lS s) (θ₂.lS s) (Z₁ s) (Z₂ s)
      prm.hbeta.le hθ₁s.1 hθ₂s.1 (hZb₁ s hs0) (hZb₂ s hs0) (u₂ s)
    have hv_term : |(θ₁.v s - θ₂.v s) * (u₂ s .S - u₂ s .R)| ≤ prm.cI * prm.T * dθ := by
      rw [abs_mul]
      exact (mul_le_mul (hdθ s hs0).2 hSR (abs_nonneg _)
        ((abs_nonneg _).trans (hdθ s hs0).2)).trans_eq (mul_comm _ _)
    have hS : |(minorHjbRhs prm θ₁ Z₁ s (u₂ s) - minorHjbRhs prm θ₂ Z₂ s (u₂ s)) .S| ≤ K := by
      simp only [PiLp.sub_apply, minorHjbRhs_apply_S, minorBestRespS_apply,
        clamp01_eq_self hθ₁s.1, clamp01_eq_self hθ₂s.1, clamp01_eq_self (hZb₁ s hs0),
        clamp01_eq_self (hZb₂ s hs0), clampBox_eq_self prm.hV.le hθ₁s.2.2.2,
        clampBox_eq_self prm.hV.le hθ₂s.2.2.2]
      rw [show prm.beta * clamp01 (minorAlphaHatS prm.beta (θ₁.lS s) 1 (Z₁ s) (u₂ s .S) (u₂ s .I)) *
            Z₁ s * (u₂ s .S - u₂ s .I) + θ₁.v s * (u₂ s .S - u₂ s .R) -
            (θ₁.lS s - clamp01 (minorAlphaHatS prm.beta (θ₁.lS s) 1 (Z₁ s)
              (u₂ s .S) (u₂ s .I))) ^ 2 -
          (prm.beta * clamp01 (minorAlphaHatS prm.beta (θ₂.lS s) 1 (Z₂ s) (u₂ s .S) (u₂ s .I)) *
            Z₂ s * (u₂ s .S - u₂ s .I) + θ₂.v s * (u₂ s .S - u₂ s .R) -
            (θ₂.lS s - clamp01 (minorAlphaHatS prm.beta (θ₂.lS s) 1 (Z₂ s)
              (u₂ s .S) (u₂ s .I))) ^ 2) =
          (θ₁.v s - θ₂.v s) * (u₂ s .S - u₂ s .R) -
            (((θ₁.lS s - clamp01 (minorAlphaHatS prm.beta (θ₁.lS s) 1 (Z₁ s)
                (u₂ s .S) (u₂ s .I))) ^ 2 +
              prm.beta * clamp01 (minorAlphaHatS prm.beta (θ₁.lS s) 1 (Z₁ s)
                (u₂ s .S) (u₂ s .I)) * Z₁ s * (u₂ s .I - u₂ s .S)) -
             ((θ₂.lS s - clamp01 (minorAlphaHatS prm.beta (θ₂.lS s) 1 (Z₂ s)
                (u₂ s .S) (u₂ s .I))) ^ 2 +
              prm.beta * clamp01 (minorAlphaHatS prm.beta (θ₂.lS s) 1 (Z₂ s)
                (u₂ s .S) (u₂ s .I)) * Z₂ s * (u₂ s .I - u₂ s .S))) by ring]
      have hF' : |_ - _| ≤ 2 * dθ + prm.beta * (prm.cI * prm.T) * dZ :=
        hF.trans (add_le_add (mul_le_mul_of_nonneg_left (hdθ s hs0).1 zero_le_two)
          (mul_le_mul (mul_le_mul_of_nonneg_left hIS prm.hbeta.le) (hdZ s hs0)
            (abs_nonneg _) (mul_nonneg prm.hbeta.le (mul_nonneg prm.hcI.le prm.hT.le))))
      exact (abs_sub _ _).trans (by dsimp only [K]; linarith [hv_term, hF'])
    have hI : |(minorHjbRhs prm θ₁ Z₁ s (u₂ s) - minorHjbRhs prm θ₂ Z₂ s (u₂ s)) .I| = 0 := by
      simp [PiLp.sub_apply]
    have hR : |(minorHjbRhs prm θ₁ Z₁ s (u₂ s) - minorHjbRhs prm θ₂ Z₂ s (u₂ s)) .R| = 0 := by
      simp [PiLp.sub_apply]
    exact (norm_stateDist_le_sum_abs _).trans (by rw [hI, hR]; linarith [hS])
  have hdiff_i : IntervalIntegrable (fun s => ‖minorHjbRhs prm θ₁ Z₁ s (u₂ s) -
      minorHjbRhs prm θ₂ Z₂ s (u₂ s)‖) volume t prm.T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.2]
    exact MeasureTheory.IntegrableOn.mono_set
      (((hf₁.integrableOn_comp (continuousOn_minorHjbSol prm θ₂ Z₂)).sub hu₂_int).norm)
      (Icc_subset_Icc_left ht.1)
  have hint_le : ∫ s in t..prm.T, ‖minorHjbRhs prm θ₁ Z₁ s (u₂ s) -
      minorHjbRhs prm θ₂ Z₂ s (u₂ s)‖ ≤ prm.T * K := by
    have h1 := intervalIntegral.integral_mono_on ht.2 hdiff_i intervalIntegrable_const hd_le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (sub_le_self prm.T ht.1) hK0)
  have hexp_le : Real.exp (∫ s in t..prm.T, minorOdeLip prm) ≤
      Real.exp (minorOdeLip prm * prm.T) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (sub_le_self prm.T ht.1)
      (minorOdeLip_nonneg prm)).trans_eq (mul_comm _ _))
  have hb := hbound t ht
  rw [minorHjbSol_terminal, minorHjbSol_terminal, sub_self, norm_zero, zero_add] at hb
  calc ‖u₁ t - u₂ t‖
    _ ≤ (∫ s in t..prm.T, ‖minorHjbRhs prm θ₁ Z₁ s (u₂ s) -
          minorHjbRhs prm θ₂ Z₂ s (u₂ s)‖) * Real.exp (∫ s in t..prm.T, minorOdeLip prm) := hb
    _ ≤ (prm.T * K) * Real.exp (minorOdeLip prm * prm.T) :=
        mul_le_mul hint_le hexp_le (Real.exp_pos _).le (mul_nonneg prm.hT.le hK0)
    _ = prm.T * Real.exp (minorOdeLip prm * prm.T) *
          ((2 + prm.cI * prm.T) * dθ + prm.beta * prm.cI * prm.T * dZ) := by
        dsimp only [K]; ring

private lemma norm_minorStateFlow_bestResp_sub_le {prm : ModelParams} {θ₁ θ₂ : PrincipalPolicy}
    {Z₁ Z₂ : ℝ → ℝ} {dθ dZ dU : ℝ} (hθ₁ : IsAdmissiblePolicy prm θ₁)
    (hθ₂ : IsAdmissiblePolicy prm θ₂) (hZm₁ : Measurable ((Icc 0 prm.T).indicator Z₁))
    (hZm₂ : Measurable ((Icc 0 prm.T).indicator Z₂))
    (hZb₁ : ∀ s ∈ Icc 0 prm.T, Z₁ s ∈ Icc 0 1) (hZb₂ : ∀ s ∈ Icc 0 prm.T, Z₂ s ∈ Icc 0 1)
    (hdθ : ∀ s ∈ Icc 0 prm.T, |θ₁.lS s - θ₂.lS s| ≤ dθ ∧ |θ₁.v s - θ₂.v s| ≤ dθ)
    (hdZ : ∀ s ∈ Icc 0 prm.T, |Z₁ s - Z₂ s| ≤ dZ)
    (hdU : ∀ s ∈ Icc 0 prm.T, ‖minorHjbSol prm θ₁ Z₁ s - minorHjbSol prm θ₂ Z₂ s‖ ≤ dU) :
    let u₁ := minorHjbSol prm θ₁ Z₁
    let u₂ := minorHjbSol prm θ₂ Z₂
    let α₁ := (Icc 0 prm.T).indicator (minorBestRespControl prm θ₁ Z₁ u₁)
    let α₂ := (Icc 0 prm.T).indicator (minorBestRespControl prm θ₂ Z₂ u₂)
    ∀ t ∈ Icc 0 prm.T, ‖minorStateFlow prm θ₁ Z₁ α₁ t - minorStateFlow prm θ₂ Z₂ α₂ t‖ ≤
      prm.T * Real.exp (minorOdeLip prm * prm.T) *
        ((2 + 2 * prm.beta) * dθ +
          2 * prm.beta * (1 + prm.beta * prm.cI * prm.T / 2) * dZ + 2 * prm.beta ^ 2 * dU) := by
  intro u₁ u₂ α₁ α₂
  have hα₁ := isAdmissibleMinorControl_indicator_minorBestRespControl hθ₁ hZm₁
    (continuousOn_minorHjbSol prm θ₁ Z₁)
  have hα₂ := isAdmissibleMinorControl_indicator_minorBestRespControl hθ₂ hZm₂
    (continuousOn_minorHjbSol prm θ₂ Z₂)
  have ha₁ := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ₁ Z₁ α₁
    (hθ₁.2.2.2.1.indicator measurableSet_Icc) hZm₁
    (((measurable_minorControl_iff α₁).mp hα₁.1 HealthState.S).indicator measurableSet_Icc)
  have ha₂ := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ₂ Z₂ α₂
    (hθ₂.2.2.2.1.indicator measurableSet_Icc) hZm₂
    (((measurable_minorControl_iff α₂).mp hα₂.1 HealthState.S).indicator measurableSet_Icc)
  let p₁ := minorStateFlow prm θ₁ Z₁ α₁
  let p₂ := minorStateFlow prm θ₂ Z₂ α₂
  have haSm₁ : Measurable ((Icc 0 prm.T).indicator fun s => α₁ s .S) :=
    ((measurable_minorControl_iff α₁).mp hα₁.1 HealthState.S).indicator measurableSet_Icc
  have haSm₂ : Measurable ((Icc 0 prm.T).indicator fun s => α₂ s .S) :=
    ((measurable_minorControl_iff α₂).mp hα₂.1 HealthState.S).indicator measurableSet_Icc
  have hf₁ := isCaratheodoryLipschitzOn_minorKfpRhs hθ₁ hZm₁ hZb₁ haSm₁
    (fun s hs => hα₁.2 s hs .S)
  have hp₂_int := minorKfpRhs_integrableOn_of_continuousOn hθ₂ hZm₂ haSm₂
    (fun s hs => abs_le.mpr ⟨by linarith [(hZb₂ s hs).1], (hZb₂ s hs).2⟩)
    (fun s hs => abs_le.mpr ⟨by linarith [(hα₂.2 s hs .S).1], (hα₂.2 s hs .S).2⟩)
    (continuousOn_minorStateFlow ha₂)
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁
    (continuousOn_minorStateFlow ha₁) (continuousOn_minorStateFlow ha₂) hp₂_int
    (fun r hr => by
      rw [minorStateFlow_zero]; exact minorStateFlow_eq_add_intervalIntegral hθ₁ hZm₁ hZb₁ hα₁ hr)
    (fun r hr => by
      rw [minorStateFlow_zero]; exact minorStateFlow_eq_add_intervalIntegral hθ₂ hZm₂ hZb₂ hα₂ hr)
  let K : ℝ := (2 + 2 * prm.beta) * dθ +
    2 * prm.beta * (1 + prm.beta * prm.cI * prm.T / 2) * dZ + 2 * prm.beta ^ 2 * dU
  have hdθ0 : 0 ≤ dθ := (abs_nonneg _).trans (hdθ 0 (left_mem_Icc.mpr prm.hT.le)).1
  have hdZ0 : 0 ≤ dZ := (abs_nonneg _).trans (hdZ 0 (left_mem_Icc.mpr prm.hT.le))
  have hdU0 : 0 ≤ dU := (norm_nonneg _).trans (hdU 0 (left_mem_Icc.mpr prm.hT.le))
  have hK0 : 0 ≤ K := by
    have hb0 : 0 ≤ prm.beta := prm.hbeta.le
    have hc0 : 0 ≤ prm.cI := prm.hcI.le
    have hT0 : 0 ≤ prm.T := prm.hT.le
    dsimp only [K]; positivity
  intro t ht
  have hd_le : ∀ s ∈ Icc 0 t, ‖minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s)
      (α₁ s .S) (p₂ s) - minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s) (α₂ s .S)
      (p₂ s)‖ ≤ K := fun s hs => by
    have hs0 : s ∈ Icc 0 prm.T := ⟨hs.1, hs.2.trans ht.2⟩
    have hθ₁s := hθ₁.2.2.2.2 s hs0
    have hθ₂s := hθ₂.2.2.2.2 s hs0
    have hp₂s := simplexSet_mem_Icc (minorStateFlow_mem_simplex ha₂ hs0.1) HealthState.S
    have hp₂_abs : |p₂ s .S| ≤ 1 := abs_le.mpr ⟨by linarith [hp₂s.1], hp₂s.2⟩
    have hu₁S := minorHjbSol_mem_Icc hθ₁ hZm₁ hZb₁ hs0 .S
    have hu₁I := minorHjbSol_mem_Icc hθ₁ hZm₁ hZb₁ hs0 .I
    have hu₁_diff : |u₁ s .S - u₁ s .I| ≤ prm.cI * prm.T :=
      abs_le.mpr ⟨by linarith [hu₁S.1, hu₁I.2], by linarith [hu₁S.2, hu₁I.1]⟩
    have ha_diff : |α₁ s .S - α₂ s .S| ≤
        dθ + prm.beta * prm.cI * prm.T / 2 * dZ + prm.beta * dU := by
      simp only [α₁, α₂, Set.indicator_of_mem hs0, minorBestRespControl_apply_S,
        minorBestRespS_apply, clamp01_eq_self hθ₁s.1, clamp01_eq_self hθ₂s.1,
        clamp01_eq_self (hZb₁ s hs0), clamp01_eq_self (hZb₂ s hs0), minorAlphaHatS_def, one_mul]
      refine (abs_clamp01_sub_le _ _).trans ?_
      rw [show (θ₁.lS s + prm.beta * Z₁ s * (u₁ s .S - u₁ s .I) / 2) -
            (θ₂.lS s + prm.beta * Z₂ s * (u₂ s .S - u₂ s .I) / 2) =
          (θ₁.lS s - θ₂.lS s) + (prm.beta / 2) *
            ((Z₁ s - Z₂ s) * (u₁ s .S - u₁ s .I) +
              Z₂ s * ((u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I)) by
        simp only [PiLp.sub_apply]; ring]
      have hZu : |(Z₁ s - Z₂ s) * (u₁ s .S - u₁ s .I) +
          Z₂ s * ((u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I)| ≤ prm.cI * prm.T * dZ + 2 * dU := by
        have h1 : |(Z₁ s - Z₂ s) * (u₁ s .S - u₁ s .I)| ≤ prm.cI * prm.T * dZ := by
          rw [abs_mul]
          exact (mul_le_mul (hdZ s hs0) hu₁_diff (abs_nonneg _)
            ((abs_nonneg _).trans (hdZ s hs0))).trans_eq (mul_comm _ _)
        have h2 : |Z₂ s * ((u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I)| ≤ 2 * dU := by
          rw [abs_mul, abs_of_nonneg (hZb₂ s hs0).1]
          have hsub : |(u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I| ≤ 2 * dU :=
            (abs_sub _ _).trans (by
              linarith [abs_coord_le_norm (u₁ s - u₂ s) .S, abs_coord_le_norm (u₁ s - u₂ s) .I,
                hdU s hs0])
          exact (mul_le_mul (hZb₂ s hs0).2 hsub (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hZu' : |prm.beta / 2 * ((Z₁ s - Z₂ s) * (u₁ s .S - u₁ s .I) +
          Z₂ s * ((u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I))| ≤
          prm.beta * prm.cI * prm.T / 2 * dZ + prm.beta * dU := by
        rw [abs_mul, abs_of_nonneg (by linarith [prm.hbeta])]
        calc (prm.beta / 2) * |(Z₁ s - Z₂ s) * (u₁ s .S - u₁ s .I) +
              Z₂ s * ((u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I)|
          _ ≤ (prm.beta / 2) * (prm.cI * prm.T * dZ + 2 * dU) :=
              mul_le_mul_of_nonneg_left hZu (by linarith [prm.hbeta])
          _ = prm.beta * prm.cI * prm.T / 2 * dZ + prm.beta * dU := by ring
      exact (abs_add_le _ _).trans (by linarith [(hdθ s hs0).1, hZu'])
    have haZ_diff : |α₁ s .S * Z₁ s - α₂ s .S * Z₂ s| ≤ |α₁ s .S - α₂ s .S| + |Z₁ s - Z₂ s| := by
      rw [show α₁ s .S * Z₁ s - α₂ s .S * Z₂ s =
          (α₁ s .S - α₂ s .S) * Z₁ s + α₂ s .S * (Z₁ s - Z₂ s) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hZb₁ s hs0).1, abs_of_nonneg (hα₂.2 s hs0 .S).1]
      exact add_le_add
        ((mul_le_mul_of_nonneg_left (hZb₁ s hs0).2 (abs_nonneg _)).trans_eq (mul_one _))
        ((mul_le_mul_of_nonneg_right (hα₂.2 s hs0 .S).2 (abs_nonneg _)).trans_eq (one_mul _))
    have hmain : prm.beta * |α₁ s .S * Z₁ s - α₂ s .S * Z₂ s| * |p₂ s .S| +
        |θ₁.v s - θ₂.v s| * |p₂ s .S| ≤ K / 2 := by
      have h1 : prm.beta * |α₁ s .S * Z₁ s - α₂ s .S * Z₂ s| * |p₂ s .S| ≤
          prm.beta * (dθ + prm.beta * prm.cI * prm.T / 2 * dZ + prm.beta * dU + dZ) :=
        (mul_le_mul_of_nonneg_left hp₂_abs (mul_nonneg prm.hbeta.le (abs_nonneg _))).trans
          ((mul_one (prm.beta * |α₁ s .S * Z₁ s - α₂ s .S * Z₂ s|)).trans_le
            (mul_le_mul_of_nonneg_left (haZ_diff.trans (add_le_add ha_diff (hdZ s hs0)))
              prm.hbeta.le))
      have h2 : |θ₁.v s - θ₂.v s| * |p₂ s .S| ≤ dθ :=
        (mul_le_mul (hdθ s hs0).2 hp₂_abs (abs_nonneg _) hdθ0).trans_eq (mul_one _)
      dsimp only [K]; linarith
    have hS : |(minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s) (α₁ s .S) (p₂ s) -
        minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s) (α₂ s .S) (p₂ s)) .S| ≤ K / 2 := by
      simp only [PiLp.sub_apply, minorKfpRhs_apply_S]
      rw [show -prm.beta * α₁ s .S * Z₁ s * p₂ s .S - θ₁.v s * p₂ s .S + prm.eta * p₂ s .R -
            (-prm.beta * α₂ s .S * Z₂ s * p₂ s .S - θ₂.v s * p₂ s .S + prm.eta * p₂ s .R) =
          -(prm.beta * (α₁ s .S * Z₁ s - α₂ s .S * Z₂ s) * p₂ s .S) -
            (θ₁.v s - θ₂.v s) * p₂ s .S by ring]
      refine ((abs_sub _ _).trans (add_le_add (by rw [abs_neg, abs_mul, abs_mul,
        abs_of_nonneg prm.hbeta.le]) (by rw [abs_mul]))).trans hmain
    have hI : |(minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s) (α₁ s .S) (p₂ s) -
        minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s) (α₂ s .S) (p₂ s)) .I| +
        |(minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s) (α₁ s .S) (p₂ s) -
          minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s) (α₂ s .S) (p₂ s)) .R| ≤
        K / 2 := by
      simp only [PiLp.sub_apply, minorKfpRhs_apply_I, minorKfpRhs_apply_R]
      rw [show prm.beta * α₁ s .S * Z₁ s * p₂ s .S - prm.gamma * p₂ s .I -
            (prm.beta * α₂ s .S * Z₂ s * p₂ s .S - prm.gamma * p₂ s .I) =
          prm.beta * (α₁ s .S * Z₁ s - α₂ s .S * Z₂ s) * p₂ s .S by ring,
        show prm.gamma * p₂ s .I + θ₁.v s * p₂ s .S - prm.eta * p₂ s .R -
            (prm.gamma * p₂ s .I + θ₂.v s * p₂ s .S - prm.eta * p₂ s .R) =
          (θ₁.v s - θ₂.v s) * p₂ s .S by ring,
        abs_mul, abs_mul, abs_of_nonneg prm.hbeta.le, abs_mul]
      exact hmain
    exact (norm_stateDist_le_sum_abs _).trans (by linarith [hS, hI])
  have hdiff_i : IntervalIntegrable (fun s => ‖minorKfpRhs prm.beta prm.gamma prm.eta
      (θ₁.v s) (Z₁ s) (α₁ s .S) (p₂ s) - minorKfpRhs prm.beta prm.gamma prm.eta
      (θ₂.v s) (Z₂ s) (α₂ s .S) (p₂ s)‖) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact MeasureTheory.IntegrableOn.mono_set
      (((hf₁.integrableOn_comp (continuousOn_minorStateFlow ha₂)).sub hp₂_int).norm)
      (Icc_subset_Icc_right ht.2)
  have hint_le : ∫ s in (0 : ℝ)..t, ‖minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s)
      (α₁ s .S) (p₂ s) - minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s) (α₂ s .S)
      (p₂ s)‖ ≤ prm.T * K := by
    have h1 := intervalIntegral.integral_mono_on ht.1 hdiff_i intervalIntegrable_const hd_le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ht.2 hK0)
  have hexp_le : Real.exp (∫ s in (0 : ℝ)..t, minorOdeLip prm) ≤
      Real.exp (minorOdeLip prm * prm.T) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right ht.2
      (minorOdeLip_nonneg prm)).trans_eq (mul_comm _ _))
  have hb := hbound t ht
  rw [minorStateFlow_zero, minorStateFlow_zero, sub_self, norm_zero, zero_add] at hb
  calc ‖p₁ t - p₂ t‖
    _ ≤ (∫ s in (0 : ℝ)..t, ‖minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s)
          (α₁ s .S) (p₂ s) - minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s)
          (α₂ s .S) (p₂ s)‖) * Real.exp (∫ s in (0 : ℝ)..t, minorOdeLip prm) := hb
    _ ≤ (prm.T * K) * Real.exp (minorOdeLip prm * prm.T) :=
        mul_le_mul hint_le hexp_le (Real.exp_pos _).le (mul_nonneg prm.hT.le hK0)
    _ = prm.T * Real.exp (minorOdeLip prm * prm.T) *
          ((2 + 2 * prm.beta) * dθ +
            2 * prm.beta * (1 + prm.beta * prm.cI * prm.T / 2) * dZ +
            2 * prm.beta ^ 2 * dU) := by
        dsimp only [K]; ring

/-- Contraction estimate for `minorStepFlow prm θ` on `C([0, T], StateDist)`. -/
theorem dist_minorStepFlow_le {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) (p₁ p₂ : C(Icc (0 : ℝ) prm.T, StateDist)) :
    dist (minorStepFlow prm θ p₁) (minorStepFlow prm θ p₂) ≤
      minorContractFactor prm * dist p₁ p₂ := by
  have hdZ : ∀ s ∈ Icc 0 prm.T, |stepZ prm θ p₁ s - stepZ prm θ p₂ s| ≤ dist p₁ p₂ :=
    fun s hs => by
      rw [stepZ, stepZ, IccExtend_of_mem prm.hT.le p₁ hs, IccExtend_of_mem prm.hT.le p₂ hs]
      refine (abs_clamp01_sub_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hθ.2.2.2.2 s hs).2.1.1]
      exact (mul_le_mul (hθ.2.2.2.2 s hs).2.1.2
        ((abs_coord_le_norm (p₁ ⟨s, hs⟩ - p₂ ⟨s, hs⟩) .I).trans
          (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdθ0 : ∀ s ∈ Icc 0 prm.T, |θ.lS s - θ.lS s| ≤ (0 : ℝ) ∧ |θ.v s - θ.v s| ≤ (0 : ℝ) :=
    fun _ _ => ⟨by rw [sub_self, abs_zero], by rw [sub_self, abs_zero]⟩
  have hdU := norm_minorHjbSol_sub_le hθ hθ (measurable_indicator_stepZ hθ p₁)
    (measurable_indicator_stepZ hθ p₂) (fun s _ => stepZ_mem_Icc prm θ p₁ s)
    (fun s _ => stepZ_mem_Icc prm θ p₂ s) hdθ0 hdZ
  simp only [mul_zero, zero_add] at hdU
  have hflow := norm_minorStateFlow_bestResp_sub_le hθ hθ (measurable_indicator_stepZ hθ p₁)
    (measurable_indicator_stepZ hθ p₂) (fun s _ => stepZ_mem_Icc prm θ p₁ s)
    (fun s _ => stepZ_mem_Icc prm θ p₂ s) hdθ0 hdZ hdU
  refine (ContinuousMap.dist_le (mul_nonneg (minorContractFactor_nonneg prm) dist_nonneg)).mpr
    fun t => ?_
  rw [minorStepFlow_apply hθ p₁ t, minorStepFlow_apply hθ p₂ t, dist_eq_norm]
  exact (hflow t.1 t.2).trans_eq (by rw [minorContractFactor_def]; ring)

/-! ### 3. Fixed-Point Equilibrium and Well-Posedness (`prop:minor_well_posedness`) -/

/-- Restriction of the minor-agent forward-backward flow map `minorStepFlow` to the closed
simplex-valued trajectory subset `simplexFlowSet prm`. -/
noncomputable def minorStepSubtypeMap (prm : ModelParams) (θ : PrincipalPolicy)
    (hθ : IsAdmissiblePolicy prm θ) (p : simplexFlowSet prm) : simplexFlowSet prm :=
  ⟨minorStepFlow prm θ p.1, minorStepFlow_mem_simplexFlowSet hθ p.1⟩

theorem contractingWith_minorStepSubtypeMap {prm : ModelParams}
    (hshort : IsShortMinorHorizon prm) {θ : PrincipalPolicy} (hθ : IsAdmissiblePolicy prm θ) :
    ContractingWith ⟨minorContractFactor prm, minorContractFactor_nonneg prm⟩
      (minorStepSubtypeMap prm θ hθ) :=
  ⟨hshort, LipschitzWith.of_dist_le_mul fun p₁ p₂ => dist_minorStepFlow_le hθ p₁.1 p₂.1⟩

/-- Unique minor-agent equilibrium density trajectory in `C([0, T], StateDist)` under
`IsShortMinorHorizon`. -/
noncomputable def minorEquilPMap (prm : ModelParams) (θ : PrincipalPolicy) :
    C(Icc (0 : ℝ) prm.T, StateDist) := by
  classical
  exact if h : IsShortMinorHorizon prm ∧ IsAdmissiblePolicy prm θ then
    let _ : Nonempty (simplexFlowSet prm) := (nonempty_simplexFlowSet prm).to_subtype
    ((contractingWith_minorStepSubtypeMap h.1 h.2).fixedPoint
      (minorStepSubtypeMap prm θ h.2)).1
  else ContinuousMap.const _ prm.pi0

/-- Unique minor-agent equilibrium density trajectory extended to `ℝ → StateDist`. -/
noncomputable def minorEquilP (prm : ModelParams) (θ : PrincipalPolicy) : ℝ → StateDist :=
  IccExtend prm.hT.le (minorEquilPMap prm θ)

/-- Minor-agent equilibrium mean-field infection exposure `Z_t = λ^I_t p^I_t`. -/
noncomputable def minorEquilZ (prm : ModelParams) (θ : PrincipalPolicy) (t : ℝ) : ℝ :=
  θ.lI t * minorEquilP prm θ t .I

/-- Minor-agent equilibrium value function `u = minorHjbSol prm θ Z`. -/
noncomputable def minorEquilU (prm : ModelParams) (θ : PrincipalPolicy) : ℝ → StateDist :=
  minorHjbSol prm θ (minorEquilZ prm θ)

/-- Restriction of `minorEquilU` to `C([0, T], StateDist)`. -/
noncomputable def minorEquilUMap (prm : ModelParams) (θ : PrincipalPolicy) :
    C(Icc (0 : ℝ) prm.T, StateDist) :=
  ⟨fun t => minorEquilU prm θ t, (continuousOn_minorHjbSol prm θ (minorEquilZ prm θ)).domRestrict⟩

/-- Minor-agent equilibrium feedback control profile. -/
noncomputable def minorEquilAlpha (prm : ModelParams) (θ : PrincipalPolicy) :
    ℝ → HealthState → ℝ :=
  (Icc 0 prm.T).indicator (minorBestRespControl prm θ (minorEquilZ prm θ) (minorEquilU prm θ))

theorem minorEquilPMap_mem_simplexFlowSet (prm : ModelParams) (θ : PrincipalPolicy) :
    minorEquilPMap prm θ ∈ simplexFlowSet prm := by
  classical
  rw [minorEquilPMap]; split_ifs with h
  · exact Subtype.coe_prop _
  · exact ⟨rfl, fun _ => by rw [simplexSet_def]; exact prm.hpi0⟩

theorem minorEquilPMap_isFixedPt {prm : ModelParams} (hshort : IsShortMinorHorizon prm)
    {θ : PrincipalPolicy} (hθ : IsAdmissiblePolicy prm θ) :
    minorStepFlow prm θ (minorEquilPMap prm θ) = minorEquilPMap prm θ := by
  classical
  let _ : Nonempty (simplexFlowSet prm) := (nonempty_simplexFlowSet prm).to_subtype
  have hfix := (contractingWith_minorStepSubtypeMap hshort hθ).fixedPoint_isFixedPt
  have hcoe :
      minorStepFlow prm θ
          ((contractingWith_minorStepSubtypeMap hshort hθ).fixedPoint
            (minorStepSubtypeMap prm θ hθ)).1 =
        ((contractingWith_minorStepSubtypeMap hshort hθ).fixedPoint
          (minorStepSubtypeMap prm θ hθ)).1 :=
    congrArg Subtype.val hfix
  rw [minorEquilPMap, dite_eq_left ⟨hshort, hθ⟩]
  exact hcoe

theorem minorEquilP_eqOn_minorEquilPMap (prm : ModelParams) (θ : PrincipalPolicy)
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    minorEquilP prm θ t = minorEquilPMap prm θ ⟨t, ht⟩ :=
  IccExtend_of_mem prm.hT.le (minorEquilPMap prm θ) ht

theorem minorEquilP_mem_simplex (prm : ModelParams) (θ : PrincipalPolicy)
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) : minorEquilP prm θ t ∈ simplexSet := by
  rw [minorEquilP_eqOn_minorEquilPMap prm θ ht]
  exact (minorEquilPMap_mem_simplexFlowSet prm θ).2 ⟨t, ht⟩

theorem minorEquilP_zero (prm : ModelParams) (θ : PrincipalPolicy) :
    minorEquilP prm θ 0 = prm.pi0 := by
  rw [minorEquilP_eqOn_minorEquilPMap prm θ (left_mem_Icc.mpr prm.hT.le)]
  exact (minorEquilPMap_mem_simplexFlowSet prm θ).1

theorem minorEquilUMap_apply (prm : ModelParams) (θ : PrincipalPolicy)
    (t : Icc (0 : ℝ) prm.T) : minorEquilUMap prm θ t = minorEquilU prm θ t := rfl

theorem minorEquilU_terminal (prm : ModelParams) (θ : PrincipalPolicy) :
    minorEquilU prm θ prm.T = 0 :=
  minorHjbSol_terminal prm θ (minorEquilZ prm θ)

private lemma stepZ_minorEquilPMap_eqOn {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) :
    EqOn (stepZ prm θ (minorEquilPMap prm θ)) (minorEquilZ prm θ) (Icc 0 prm.T) :=
  fun s hs => by
    rw [stepZ_eq_of_mem (minorEquilPMap_mem_simplexFlowSet prm θ) hs (hθ.2.2.2.2 s hs).2.1,
      minorEquilZ, minorEquilP_eqOn_minorEquilPMap prm θ hs]

theorem measurable_indicator_minorEquilZ {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) :
    Measurable ((Icc 0 prm.T).indicator (minorEquilZ prm θ)) := by
  have heq : (Icc 0 prm.T).indicator (minorEquilZ prm θ) =
      (Icc 0 prm.T).indicator (stepZ prm θ (minorEquilPMap prm θ)) := by
    ext s; by_cases hs : s ∈ Icc 0 prm.T
    · simp only [Set.indicator_of_mem hs, (stepZ_minorEquilPMap_eqOn hθ hs).symm]
    · simp only [Set.indicator_of_notMem hs]
  rw [heq]; exact measurable_indicator_stepZ hθ (minorEquilPMap prm θ)

theorem minorEquilZ_mem_Icc {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) {s : ℝ} (hs : s ∈ Icc 0 prm.T) :
    minorEquilZ prm θ s ∈ Icc 0 1 := by
  rw [← stepZ_minorEquilPMap_eqOn hθ hs]
  exact stepZ_mem_Icc prm θ (minorEquilPMap prm θ) s

theorem minorEquilU_mem_Icc {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) {t : ℝ} (ht : t ∈ Icc 0 prm.T) (e : HealthState) :
    minorEquilU prm θ t e ∈ Icc 0 (prm.cI * prm.T) :=
  minorHjbSol_mem_Icc hθ (measurable_indicator_minorEquilZ hθ)
    (fun _ hs => minorEquilZ_mem_Icc hθ hs) ht e

private lemma minorHjbSol_stepZ_eqOn_minorEquilU {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) :
    EqOn (minorHjbSol prm θ (stepZ prm θ (minorEquilPMap prm θ))) (minorEquilU prm θ)
      (Icc 0 prm.T) := by
  have hdθ0 : ∀ s ∈ Icc 0 prm.T, |θ.lS s - θ.lS s| ≤ (0 : ℝ) ∧ |θ.v s - θ.v s| ≤ (0 : ℝ) :=
    fun _ _ => ⟨by rw [sub_self, abs_zero], by rw [sub_self, abs_zero]⟩
  have h1 := norm_minorHjbSol_sub_le hθ hθ (measurable_indicator_stepZ hθ (minorEquilPMap prm θ))
    (measurable_indicator_minorEquilZ hθ) (fun _ _ => stepZ_mem_Icc prm θ _ _)
    (fun s hs => minorEquilZ_mem_Icc hθ hs) hdθ0
    (fun s hs => by rw [stepZ_minorEquilPMap_eqOn hθ hs, sub_self, abs_zero])
  intro t ht
  have hb := h1 t ht
  simp only [mul_zero, add_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

theorem isMFNE_minorEquil {prm : ModelParams} (hshort : IsShortMinorHorizon prm)
    {θ : PrincipalPolicy} (hθ : IsAdmissiblePolicy prm θ) :
    IsMFNE prm θ (minorEquilAlpha prm θ) (minorEquilZ prm θ) ∧
      EqOn (minorStateFlow prm θ (minorEquilZ prm θ) (minorEquilAlpha prm θ))
        (minorEquilP prm θ) (Icc 0 prm.T) ∧
      (∀ t ∈ Icc 0 prm.T, ∀ e, minorValue prm θ (minorEquilZ prm θ) t e =
        minorEquilU prm θ t e) := by
  have hZm := measurable_indicator_minorEquilZ hθ
  have hZb : ∀ s ∈ Icc 0 prm.T, minorEquilZ prm θ s ∈ Icc 0 1 :=
    fun s hs => minorEquilZ_mem_Icc hθ hs
  have hα : IsAdmissibleMinorControl prm.T (minorEquilAlpha prm θ) :=
    isAdmissibleMinorControl_indicator_minorBestRespControl hθ hZm
      (continuousOn_minorHjbSol prm θ (minorEquilZ prm θ))
  have hfix : ∀ t ∈ Icc 0 prm.T, minorEquilP prm θ t =
      minorStateFlow prm θ (stepZ prm θ (minorEquilPMap prm θ))
        (stepAlpha prm θ (minorEquilPMap prm θ)) t := fun t ht => by
    rw [minorEquilP_eqOn_minorEquilPMap prm θ ht]
    conv_lhs => rw [← minorEquilPMap_isFixedPt hshort hθ, minorStepFlow_apply hθ]
  have hstep_eq := minorHjbSol_stepZ_eqOn_minorEquilU hθ
  have hflow_eq : EqOn (minorStateFlow prm θ (minorEquilZ prm θ) (minorEquilAlpha prm θ))
      (minorEquilP prm θ) (Icc 0 prm.T) := by
    have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ
      (minorEquilZ prm θ) (minorEquilAlpha prm θ) (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
      (((measurable_minorControl_iff _).mp hα.1 HealthState.S).indicator measurableSet_Icc)
    have hf := isCaratheodoryLipschitzOn_minorKfpRhs hθ hZm hZb
      (((measurable_minorControl_iff _).mp hα.1 HealthState.S).indicator measurableSet_Icc)
      (fun s hs => hα.2 s hs .S)
    have hp_cont : Continuous (minorEquilP prm θ) :=
      Continuous.Icc_extend' (minorEquilPMap prm θ).continuous
    have hstepA := isAdmissible_stepAlpha hθ (minorEquilPMap prm θ)
    have hp_int := minorKfpRhs_integrableOn_of_continuousOn hθ hZm
      (((measurable_minorControl_iff _).mp hstepA.1 HealthState.S).indicator measurableSet_Icc)
      (fun s hs => abs_le.mpr ⟨by linarith [(hZb s hs).1], (hZb s hs).2⟩)
      (fun s hs => abs_le.mpr ⟨by linarith [(hstepA.2 s hs .S).1], (hstepA.2 s hs .S).2⟩)
      hp_cont.continuousOn
    have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf (continuousOn_minorStateFlow ha)
      hp_cont.continuousOn hp_int
      (fun r hr => by
        rw [minorStateFlow_zero]
        exact minorStateFlow_eq_add_intervalIntegral hθ hZm hZb hα hr)
      (fun r hr => by
        rw [minorEquilP_zero]
        have hstep := minorStateFlow_eq_add_intervalIntegral hθ
          (measurable_indicator_stepZ hθ (minorEquilPMap prm θ))
          (fun s _ => stepZ_mem_Icc prm θ _ s) hstepA hr
        rw [← hfix r hr] at hstep
        rw [hstep]; congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs0 : s ∈ Icc 0 prm.T :=
          ⟨(uIcc_of_le hr.1 ▸ hs).1, (uIcc_of_le hr.1 ▸ hs).2.trans hr.2⟩
        rw [← hfix s hs0, stepZ_minorEquilPMap_eqOn hθ hs0])
    intro t ht
    have hb := hbound t ht
    have hdiff0 : ∫ s in (0 : ℝ)..t, ‖minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s)
        (minorEquilZ prm θ s) (minorEquilAlpha prm θ s .S) (minorEquilP prm θ s) -
        minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (minorEquilZ prm θ s)
        (stepAlpha prm θ (minorEquilPMap prm θ) s .S) (minorEquilP prm θ s)‖ = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_,
        intervalIntegral.integral_zero]
      have hs0 : s ∈ Icc 0 prm.T :=
        ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      have hαs : minorEquilAlpha prm θ s .S =
          stepAlpha prm θ (minorEquilPMap prm θ) s .S := by
        simp only [minorEquilAlpha, stepAlpha, Set.indicator_of_mem hs0,
          minorBestRespControl_apply_S, minorBestRespS_apply,
          stepZ_minorEquilPMap_eqOn hθ hs0, hstep_eq hs0]
      rw [hαs, sub_self, norm_zero]
    rw [minorStateFlow_zero, minorEquilP_zero, sub_self, norm_zero, hdiff0, add_zero,
      zero_mul] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  have hMFNE : IsMFNE prm θ (minorEquilAlpha prm θ) (minorEquilZ prm θ) := by
    refine ⟨hα, hZm, fun t ht => ?_, fun α' hα' => ?_⟩
    · rw [hflow_eq ht, infectedMeanSoc_actionStateLaw (minorEquilP_mem_simplex prm θ ht).1
        (minorEquilAlpha prm θ t)]
      simp only [minorEquilAlpha, Set.indicator_of_mem ht,
        minorBestRespControl_apply_I_eq hθ (minorEquilZ prm θ) (minorEquilU prm θ) ht, minorEquilZ]
    · have hEq : EqOn (minorEquilAlpha prm θ)
          (minorBestRespControl prm θ (minorEquilZ prm θ) (minorEquilU prm θ)) (Icc 0 prm.T) :=
        fun s hs => Set.indicator_of_mem hs _
      simp only [minorCost_def]
      refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (prm.hpi0.1 e)
      rw [minorCostFrom_bestResp_eq_minorHjbSol hθ hZm hZb hα ⟨le_rfl, prm.hT.le⟩ hEq e,
        minorHjbSol_eq_minorValue hθ hZm hZb ⟨le_rfl, prm.hT.le⟩ e, minorValue_def]
      exact csInf_le (bddBelow_minorCostFrom (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
        ⟨le_rfl, prm.hT.le⟩ e) ⟨⟨α', hα'⟩, mem_univ _, rfl⟩
  exact ⟨hMFNE, hflow_eq, fun t ht e =>
    (minorHjbSol_eq_minorValue hθ hZm hZb ht e).symm⟩

theorem eqOn_minorEquil_of_isMFNE {prm : ModelParams} (hshort : IsShortMinorHorizon prm)
    {θ : PrincipalPolicy} (hθ : IsAdmissiblePolicy prm θ)
    {αHat : ℝ → HealthState → ℝ} {ZHat : ℝ → ℝ} (hMFNE : IsMFNE prm θ αHat ZHat) :
    EqOn (minorStateFlow prm θ ZHat αHat) (minorEquilP prm θ) (Icc 0 prm.T) ∧
      EqOn (minorHjbSol prm θ ZHat) (minorEquilU prm θ) (Icc 0 prm.T) ∧
      (∀ t ∈ Icc 0 prm.T, ∀ e, minorValue prm θ ZHat t e = minorEquilU prm θ t e) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 prm.T), ZHat t = minorEquilZ prm θ t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
        ∀ e : HealthState, 0 < minorEquilP prm θ t e → αHat t e = minorEquilAlpha prm θ t e) := by
  obtain ⟨hp_simp, hval, _, _, hp_sol, _, hZae, hαae⟩ :=
    prop_minor_charac_necessity hθ hMFNE
  rcases hMFNE with ⟨hαHat, hZm, hZeq, _⟩
  let p := minorStateFlow prm θ ZHat αHat
  let u := minorHjbSol prm θ ZHat
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ ZHat αHat
    (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    (((measurable_minorControl_iff αHat).mp hαHat.1 HealthState.S).indicator measurableSet_Icc)
  let pMap : C(Icc (0 : ℝ) prm.T, StateDist) :=
    ⟨fun t => p t, (continuousOn_minorStateFlow ha).domRestrict⟩
  have hpMap_mem : pMap ∈ simplexFlowSet prm :=
    ⟨by change minorStateFlow prm θ ZHat αHat 0 = prm.pi0
        exact minorStateFlow_zero prm θ ZHat αHat, fun t => hp_simp t.1 t.2⟩
  have hZb : ∀ t ∈ Icc 0 prm.T, ZHat t ∈ Icc 0 1 := fun t ht => by
    rw [hZeq t ht, infectedMeanSoc_actionStateLaw (hp_simp t ht).1 (αHat t)]
    have hαI := hαHat.2 t ht .I
    have hpI := simplexSet_mem_Icc (hp_simp t ht) HealthState.I
    exact ⟨mul_nonneg hαI.1 hpI.1,
      (mul_le_mul hαI.2 hpI.2 hpI.1 zero_le_one).trans_eq (one_mul _)⟩
  have hstepZ_ae : ∀ᵐ s ∂volume.restrict (Icc 0 prm.T), stepZ prm θ pMap s = ZHat s := by
    filter_upwards [hZae, ae_restrict_mem measurableSet_Icc] with s hZs hs
    rw [stepZ_eq_of_mem hpMap_mem hs (hθ.2.2.2.2 s hs).2.1]
    exact hZs.symm
  have hu_eq_step : EqOn u (minorHjbSol prm θ (stepZ prm θ pMap)) (Icc 0 prm.T) := by
    have hf₁ := isCaratheodoryLipschitzOn_minorHjbRhs prm θ ZHat
      (hθ.1.indicator measurableSet_Icc) (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    have hf₂ := isCaratheodoryLipschitzOn_minorHjbRhs prm θ (stepZ prm θ pMap)
      (hθ.1.indicator measurableSet_Icc) (hθ.2.2.2.1.indicator measurableSet_Icc)
      (measurable_indicator_stepZ hθ pMap)
    have hbound := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf₁
      (continuousOn_minorHjbSol prm θ ZHat)
      (continuousOn_minorHjbSol prm θ (stepZ prm θ pMap))
      (hf₂.integrableOn_comp (continuousOn_minorHjbSol prm θ (stepZ prm θ pMap)))
      (fun r hr => by
        rw [minorHjbSol_terminal]
        exact minorHjbSol_eq_sub_intervalIntegral (hθ.1.indicator measurableSet_Icc)
          (hθ.2.2.2.1.indicator measurableSet_Icc) hZm r hr)
      (fun r hr => by
        rw [minorHjbSol_terminal]
        exact minorHjbSol_eq_sub_intervalIntegral (hθ.1.indicator measurableSet_Icc)
          (hθ.2.2.2.1.indicator measurableSet_Icc) (measurable_indicator_stepZ hθ pMap) r hr)
    intro t ht
    have hb := hbound t ht
    have hzero : ∫ s in t..prm.T, ‖minorHjbRhs prm θ ZHat s
          (minorHjbSol prm θ (stepZ prm θ pMap) s) -
        minorHjbRhs prm θ (stepZ prm θ pMap) s
          (minorHjbSol prm θ (stepZ prm θ pMap) s)‖ = 0 := by
      rw [intervalIntegral.integral_of_le ht.2]
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      have hae : ∀ᵐ s ∂volume.restrict (Ioc t prm.T),
          (s ∈ Icc 0 prm.T → stepZ prm θ pMap s = ZHat s) ∧ s ∈ Ioc t prm.T :=
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (((ae_restrict_iff' measurableSet_Icc).mp hstepZ_ae).mono fun s hs hs_ioc =>
            ⟨hs, hs_ioc⟩))
      filter_upwards [hae] with s hpair
      have hss : s ∈ Icc t prm.T := Ioc_subset_Icc_self hpair.2
      have hs0 : s ∈ Icc 0 prm.T := ⟨ht.1.trans hss.1, hss.2⟩
      have hZeq_s : ZHat s = stepZ prm θ pMap s := (hpair.1 hs0).symm
      change ‖minorHjbRhs prm θ ZHat s (minorHjbSol prm θ (stepZ prm θ pMap) s) -
          minorHjbRhs prm θ (stepZ prm θ pMap) s (minorHjbSol prm θ (stepZ prm θ pMap) s)‖ = 0
      rw [show minorHjbRhs prm θ ZHat s (minorHjbSol prm θ (stepZ prm θ pMap) s) =
          minorHjbRhs prm θ (stepZ prm θ pMap) s (minorHjbSol prm θ (stepZ prm θ pMap) s) by
        ext e; cases e <;> simp [minorHjbRhs_apply, minorBestRespS_apply, hZeq_s]]
      rw [sub_self, norm_zero]
    rw [minorHjbSol_terminal, minorHjbSol_terminal, sub_self, norm_zero, hzero,
      add_zero, zero_mul] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  have hstep_fix : minorStepFlow prm θ pMap = pMap := by
    have hf₁ := isCaratheodoryLipschitzOn_minorKfpRhs hθ (measurable_indicator_stepZ hθ pMap)
      (fun s _ => stepZ_mem_Icc prm θ pMap s)
      (((measurable_minorControl_iff _).mp (isAdmissible_stepAlpha hθ pMap).1
        HealthState.S).indicator measurableSet_Icc)
      (fun s hs => (isAdmissible_stepAlpha hθ pMap).2 s hs .S)
    have hp_int := minorKfpRhs_integrableOn_of_continuousOn hθ hZm
      (((measurable_minorControl_iff αHat).mp hαHat.1 HealthState.S).indicator measurableSet_Icc)
      (fun s hs => abs_le.mpr ⟨by linarith [(hZb s hs).1], (hZb s hs).2⟩)
      (fun s hs => abs_le.mpr ⟨by linarith [(hαHat.2 s hs .S).1], (hαHat.2 s hs .S).2⟩)
      (continuousOn_minorStateFlow ha)
    have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁
      (continuousOn_minorStateFlow (isLocallyIntegrable_stepGen hθ pMap))
      (continuousOn_minorStateFlow ha) hp_int
      (fun r hr => by
        rw [minorStateFlow_zero]
        exact minorStateFlow_eq_add_intervalIntegral hθ (measurable_indicator_stepZ hθ pMap)
          (fun s _ => stepZ_mem_Icc prm θ pMap s) (isAdmissible_stepAlpha hθ pMap) hr)
      (fun r hr => by rw [minorStateFlow_zero]; exact hp_sol r hr)
    ext t : 1
    have hb := hbound t.1 t.2
    have hzero : ∫ s in (0 : ℝ)..t.1, ‖minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s)
          (stepZ prm θ pMap s) (stepAlpha prm θ pMap s .S) (p s) -
        minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (ZHat s) (αHat s .S) (p s)‖ = 0 := by
      rw [intervalIntegral.integral_of_le t.2.1]
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 t.1),
          (s ∈ Icc 0 prm.T → stepZ prm θ pMap s = ZHat s) ∧
            (s ∈ Icc 0 prm.T → ∀ e : HealthState, 0 < p s e →
              αHat s e = minorBestRespControl prm θ ZHat (minorHjbSol prm θ ZHat) s e) ∧
            s ∈ Ioc 0 t.1 :=
        (ae_restrict_iff' measurableSet_Ioc).mpr
          ((((ae_restrict_iff' measurableSet_Icc).mp hstepZ_ae).and
            ((ae_restrict_iff' measurableSet_Icc).mp hαae)).mono fun s ⟨hZs, hαs⟩ hs_ioc =>
            ⟨hZs, hαs, hs_ioc⟩)
      filter_upwards [hae] with s htrip
      have hst : s ∈ Icc 0 t.1 := Ioc_subset_Icc_self htrip.2.2
      have hs0 : s ∈ Icc 0 prm.T := ⟨hst.1, hst.2.trans t.2.2⟩
      have hZ_eq : stepZ prm θ pMap s = ZHat s := htrip.1 hs0
      change ‖minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s)
            (stepZ prm θ pMap s) (stepAlpha prm θ pMap s .S) (p s) -
          minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (ZHat s) (αHat s .S) (p s)‖ = 0
      by_cases hpS : 0 < p s .S
      · have ha_eq : stepAlpha prm θ pMap s .S = αHat s .S := by
          rw [htrip.2.1 hs0 HealthState.S hpS]
          have hus : minorHjbSol prm θ (stepZ prm θ pMap) s = minorHjbSol prm θ ZHat s :=
            (hu_eq_step hs0).symm
          simp only [stepAlpha, Set.indicator_of_mem hs0, minorBestRespControl_apply_S,
            minorBestRespS_apply, hZ_eq, hus]
        rw [hZ_eq, ha_eq, sub_self, norm_zero]
      · have hpS0 : p s .S = 0 := le_antisymm (not_lt.mp hpS) ((hp_simp s hs0).1 .S)
        rw [show minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (stepZ prm θ pMap s)
              (stepAlpha prm θ pMap s .S) (p s) =
            minorKfpRhs prm.beta prm.gamma prm.eta (θ.v s) (ZHat s) (αHat s .S) (p s) by
          ext e; cases e <;> simp [minorKfpRhs_apply_S, minorKfpRhs_apply_I,
            minorKfpRhs_apply_R, hpS0], sub_self, norm_zero]
    rw [minorStateFlow_zero, minorStateFlow_zero, sub_self, norm_zero, hzero, add_zero,
      zero_mul] at hb
    rw [minorStepFlow_apply hθ pMap t]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  have hpMap_eq : pMap = minorEquilPMap prm θ := by
    classical
    let _ : Nonempty (simplexFlowSet prm) := (nonempty_simplexFlowSet prm).to_subtype
    have hsub : minorStepSubtypeMap prm θ hθ ⟨pMap, hpMap_mem⟩ = ⟨pMap, hpMap_mem⟩ :=
      Subtype.ext hstep_fix
    have huniq := (contractingWith_minorStepSubtypeMap hshort hθ).fixedPoint_unique hsub
    have hval_eq : pMap =
        ((contractingWith_minorStepSubtypeMap hshort hθ).fixedPoint
          (minorStepSubtypeMap prm θ hθ)).1 := congrArg Subtype.val huniq
    rw [minorEquilPMap, dite_eq_left ⟨hshort, hθ⟩]
    exact hval_eq
  have hp_eq : EqOn p (minorEquilP prm θ) (Icc 0 prm.T) := fun t ht => by
    rw [minorEquilP_eqOn_minorEquilPMap prm θ ht, ← hpMap_eq]; rfl
  have hu_eq : EqOn u (minorEquilU prm θ) (Icc 0 prm.T) := fun t ht => by
    rw [hu_eq_step ht, hpMap_eq]; exact minorHjbSol_stepZ_eqOn_minorEquilU hθ ht
  refine ⟨hp_eq, hu_eq, fun t ht e => ?_, ?_, ?_⟩
  · rw [← hval t ht e]; exact congrArg (fun w : StateDist => w e) (hu_eq ht)
  · filter_upwards [hZae, ae_restrict_mem measurableSet_Icc] with t hZt ht
    have hpt : minorStateFlow prm θ ZHat αHat t = minorEquilP prm θ t := hp_eq ht
    rw [hZt, hpt]; rfl
  · filter_upwards [hZae, hαae, ae_restrict_mem measurableSet_Icc] with t hZt hαt ht e hpe
    have hpt : minorStateFlow prm θ ZHat αHat t = minorEquilP prm θ t := hp_eq ht
    rw [hαt e (hpt ▸ hpe)]
    simp only [minorEquilAlpha, Set.indicator_of_mem ht]
    cases e
    · have hZeq_t : ZHat t = minorEquilZ prm θ t := by rw [hZt, hpt]; rfl
      have hut : minorHjbSol prm θ ZHat t = minorEquilU prm θ t := hu_eq ht
      simp only [minorBestRespControl_apply_S, minorBestRespS_apply, hZeq_t, hut]
    · rw [minorBestRespControl_apply_I_eq hθ ZHat u ht,
        minorBestRespControl_apply_I_eq hθ (minorEquilZ prm θ) (minorEquilU prm θ) ht]
    · rw [minorBestRespControl_apply_R_eq hθ ZHat u ht,
        minorBestRespControl_apply_R_eq hθ (minorEquilZ prm θ) (minorEquilU prm θ) ht]

/-- **Proposition (`prop:minor_well_posedness`).**
Under `IsShortMinorHorizon prm`, every admissible principal policy `θ` admits a minor-agent MFNE
`(αHat, ZHat)` whose induced state flow `p` and value function `u` solve the coupled clamped
HJB-KFP system and are uniquely determined across all MFNEs (`p₁ = p₂` on `[0, T]`, `u₁ = u₂`
on `[0, T]`, `Z₁ = Z₂` a.e., and `α₁ = α₂` a.e. wherever `p₁(e) > 0`). -/
theorem prop_minor_well_posedness {prm : ModelParams} (hshort : IsShortMinorHorizon prm)
    {θ : PrincipalPolicy} (hθ : IsAdmissiblePolicy prm θ) :
    (IsMFNE prm θ (minorEquilAlpha prm θ) (minorEquilZ prm θ) ∧
      EqOn (minorStateFlow prm θ (minorEquilZ prm θ) (minorEquilAlpha prm θ))
        (minorEquilP prm θ) (Icc 0 prm.T) ∧
      (∀ t ∈ Icc 0 prm.T, ∀ e, minorValue prm θ (minorEquilZ prm θ) t e =
        minorEquilU prm θ t e)) ∧
    (∀ α₁ Z₁ α₂ Z₂, IsMFNE prm θ α₁ Z₁ → IsMFNE prm θ α₂ Z₂ →
      EqOn (minorStateFlow prm θ Z₁ α₁) (minorStateFlow prm θ Z₂ α₂) (Icc 0 prm.T) ∧
      EqOn (minorHjbSol prm θ Z₁) (minorHjbSol prm θ Z₂) (Icc 0 prm.T) ∧
      (∀ t ∈ Icc 0 prm.T, ∀ e, minorValue prm θ Z₁ t e = minorValue prm θ Z₂ t e) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 prm.T), Z₁ t = Z₂ t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
        ∀ e : HealthState, 0 < minorStateFlow prm θ Z₁ α₁ t e → α₁ t e = α₂ t e)) := by
  refine ⟨isMFNE_minorEquil hshort hθ, fun α₁ Z₁ α₂ Z₂ h1 h2 => ?_⟩
  obtain ⟨hp1, hu1, hv1, hZ1, hα1⟩ := eqOn_minorEquil_of_isMFNE hshort hθ h1
  obtain ⟨hp2, hu2, hv2, hZ2, hα2⟩ := eqOn_minorEquil_of_isMFNE hshort hθ h2
  refine ⟨fun t ht => (hp1 ht).trans (hp2 ht).symm,
    fun t ht => (hu1 ht).trans (hu2 ht).symm,
    fun t ht e => (hv1 t ht e).trans (hv2 t ht e).symm, ?_, ?_⟩
  · filter_upwards [hZ1, hZ2] with t ht1 ht2; exact ht1.trans ht2.symm
  · filter_upwards [hα1, hα2, ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht e hpe
    have hpe' : 0 < minorEquilP prm θ t e := hp1 ht ▸ hpe
    exact (ht1 e hpe').trans (ht2 e hpe').symm

/-! ### 4. $O(T)$ Policy-Sensitivity Bounds (Appendix A, Step 1) -/

/-- Explicit $O(T)$ Lipschitz constant for the equilibrium state flow `θ ↦ minorEquilPMap prm θ`
with respect to the uniform `ContPolicy prm.T` metric. -/
noncomputable def minorLipPConst (prm : ModelParams) : ℝ :=
  let E := Real.exp (minorOdeLip prm * prm.T)
  prm.T * E * (2 + 4 * prm.beta + prm.beta ^ 2 * prm.cI * prm.T +
      2 * prm.beta ^ 2 * prm.T * E * (2 + (1 + prm.beta) * prm.cI * prm.T)) /
    (1 - minorContractFactor prm)

theorem minorLipPConst_def (prm : ModelParams) :
    minorLipPConst prm =
      prm.T * Real.exp (minorOdeLip prm * prm.T) *
          (2 + 4 * prm.beta + prm.beta ^ 2 * prm.cI * prm.T +
            2 * prm.beta ^ 2 * prm.T * Real.exp (minorOdeLip prm * prm.T) *
              (2 + (1 + prm.beta) * prm.cI * prm.T)) /
        (1 - minorContractFactor prm) := rfl

theorem minorLipPConst_nonneg {prm : ModelParams} (hshort : IsShortMinorHorizon prm) :
    0 ≤ minorLipPConst prm := by
  rw [minorLipPConst_def]
  have hb : 0 ≤ prm.beta := prm.hbeta.le
  have hc : 0 ≤ prm.cI := prm.hcI.le
  have hT : 0 ≤ prm.T := prm.hT.le
  have hE : 0 ≤ Real.exp (minorOdeLip prm * prm.T) := (Real.exp_pos _).le
  have h1 : 0 < 1 - minorContractFactor prm := sub_pos.mpr hshort
  positivity

/-- Explicit $O(T)$ Lipschitz constant for the equilibrium value function
`θ ↦ minorEquilUMap prm θ` with respect to the uniform `ContPolicy prm.T` metric. -/
noncomputable def minorLipUConst (prm : ModelParams) : ℝ :=
  prm.T * Real.exp (minorOdeLip prm * prm.T) *
    (2 + (1 + prm.beta) * prm.cI * prm.T + prm.beta * prm.cI * prm.T * minorLipPConst prm)

theorem minorLipUConst_def (prm : ModelParams) :
    minorLipUConst prm =
      prm.T * Real.exp (minorOdeLip prm * prm.T) *
        (2 + (1 + prm.beta) * prm.cI * prm.T + prm.beta * prm.cI * prm.T * minorLipPConst prm) :=
  rfl

theorem minorLipUConst_nonneg {prm : ModelParams} (hshort : IsShortMinorHorizon prm) :
    0 ≤ minorLipUConst prm := by
  rw [minorLipUConst_def]
  have hb : 0 ≤ prm.beta := prm.hbeta.le
  have hc : 0 ≤ prm.cI := prm.hcI.le
  have hT : 0 ≤ prm.T := prm.hT.le
  have hE : 0 ≤ Real.exp (minorOdeLip prm * prm.T) := (Real.exp_pos _).le
  have hP : 0 ≤ minorLipPConst prm := minorLipPConst_nonneg hshort
  positivity

private lemma policyVec_coord_abs_sub_le (x y : PolicyVec) (i : Fin 4) : |x i - y i| ≤ ‖x - y‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg (x - y)) ?_
  rw [← sq, ← sq, sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ((x - y) j)) (Finset.mem_univ i)

private lemma contPolicy_coord_sub_le {T : ℝ} (hT : 0 ≤ T) (θ₁ θ₂ : ContPolicy T)
    {s : ℝ} (hs : s ∈ Icc 0 T) (i : Fin 4) :
    |IccExtend hT (fun r => θ₁ r i) s - IccExtend hT (fun r => θ₂ r i) s| ≤ dist θ₁ θ₂ := by
  rw [IccExtend_of_mem hT _ hs, IccExtend_of_mem hT _ hs]
  exact (policyVec_coord_abs_sub_le (θ₁ ⟨s, hs⟩) (θ₂ ⟨s, hs⟩) i).trans
    (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)

private lemma sensitivity_minorEquil_bounds {prm : ModelParams} (hshort : IsShortMinorHorizon prm)
    {θ₁ θ₂ : ContPolicy prm.T} (hθ₁ : θ₁ ∈ contPolicyBox prm) (hθ₂ : θ₂ ∈ contPolicyBox prm) :
    let π₁ := θ₁.toPrincipalPolicy prm.hT.le
    let π₂ := θ₂.toPrincipalPolicy prm.hT.le
    dist (minorEquilPMap prm π₁) (minorEquilPMap prm π₂) ≤ minorLipPConst prm * dist θ₁ θ₂ ∧
      dist (minorEquilUMap prm π₁) (minorEquilUMap prm π₂) ≤ minorLipUConst prm * dist θ₁ θ₂ := by
  intro π₁ π₂
  have ha₁ : IsAdmissiblePolicy prm π₁ := ContPolicy.isAdmissiblePolicy hθ₁
  have ha₂ : IsAdmissiblePolicy prm π₂ := ContPolicy.isAdmissiblePolicy hθ₂
  let p₁ := minorEquilPMap prm π₁
  let p₂ := minorEquilPMap prm π₂
  let Z₁ := minorEquilZ prm π₁
  let Z₂ := minorEquilZ prm π₂
  let d := dist θ₁ θ₂
  let Δp := dist p₁ p₂
  have hdθ : ∀ s ∈ Icc 0 prm.T, |π₁.lS s - π₂.lS s| ≤ d ∧ |π₁.v s - π₂.v s| ≤ d :=
    fun s hs => ⟨contPolicy_coord_sub_le prm.hT.le θ₁ θ₂ hs 0,
      contPolicy_coord_sub_le prm.hT.le θ₁ θ₂ hs 3⟩
  have hdZ : ∀ s ∈ Icc 0 prm.T, |Z₁ s - Z₂ s| ≤ d + Δp := fun s hs => by
    have hp₁I := simplexSet_mem_Icc (minorEquilP_mem_simplex prm π₁ hs) HealthState.I
    have hl₂I := (ha₂.2.2.2.2 s hs).2.1
    have h1 : |π₁.lI s - π₂.lI s| * |minorEquilP prm π₁ s .I| ≤ d :=
      (mul_le_mul (contPolicy_coord_sub_le prm.hT.le θ₁ θ₂ hs 1)
        (abs_le.mpr ⟨by linarith [hp₁I.1], hp₁I.2⟩) (abs_nonneg _) dist_nonneg).trans_eq
        (mul_one _)
    have h2 : |π₂.lI s| * |minorEquilP prm π₁ s .I - minorEquilP prm π₂ s .I| ≤ Δp := by
      have hp_sub : |minorEquilP prm π₁ s .I - minorEquilP prm π₂ s .I| ≤ Δp := by
        rw [minorEquilP_eqOn_minorEquilPMap prm π₁ hs, minorEquilP_eqOn_minorEquilPMap prm π₂ hs]
        exact (abs_coord_le_norm (p₁ ⟨s, hs⟩ - p₂ ⟨s, hs⟩) .I).trans
          (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)
      exact (mul_le_mul (abs_le.mpr ⟨by linarith [hl₂I.1], hl₂I.2⟩) hp_sub (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    rw [show Z₁ s - Z₂ s = (π₁.lI s - π₂.lI s) * minorEquilP prm π₁ s .I +
        π₂.lI s * (minorEquilP prm π₁ s .I - minorEquilP prm π₂ s .I) by
      simp only [Z₁, Z₂, minorEquilZ]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; exact add_le_add h1 h2)
  have hu_bound := norm_minorHjbSol_sub_le ha₁ ha₂ (measurable_indicator_minorEquilZ ha₁)
    (measurable_indicator_minorEquilZ ha₂) (fun s hs => minorEquilZ_mem_Icc ha₁ hs)
    (fun s hs => minorEquilZ_mem_Icc ha₂ hs) hdθ hdZ
  have hu_bound' : ∀ s ∈ Icc 0 prm.T,
      ‖minorHjbSol prm π₁ Z₁ s - minorHjbSol prm π₂ Z₂ s‖ ≤
        prm.T * Real.exp (minorOdeLip prm * prm.T) *
          ((2 + (1 + prm.beta) * prm.cI * prm.T) * d + prm.beta * prm.cI * prm.T * Δp) :=
    fun s hs => (hu_bound s hs).trans_eq (by ring)
  have hp_bound := norm_minorStateFlow_bestResp_sub_le ha₁ ha₂
    (measurable_indicator_minorEquilZ ha₁) (measurable_indicator_minorEquilZ ha₂)
    (fun s hs => minorEquilZ_mem_Icc ha₁ hs) (fun s hs => minorEquilZ_mem_Icc ha₂ hs)
    hdθ hdZ hu_bound'
  have hflow₁ := (isMFNE_minorEquil hshort ha₁).2.1
  have hflow₂ := (isMFNE_minorEquil hshort ha₂).2.1
  have hΔp_le : Δp ≤ minorContractFactor prm * Δp +
      prm.T * Real.exp (minorOdeLip prm * prm.T) *
        (2 + 4 * prm.beta + prm.beta ^ 2 * prm.cI * prm.T +
          2 * prm.beta ^ 2 * prm.T * Real.exp (minorOdeLip prm * prm.T) *
            (2 + (1 + prm.beta) * prm.cI * prm.T)) * d := by
    have hnonneg : 0 ≤ minorContractFactor prm * Δp +
        prm.T * Real.exp (minorOdeLip prm * prm.T) *
          (2 + 4 * prm.beta + prm.beta ^ 2 * prm.cI * prm.T +
            2 * prm.beta ^ 2 * prm.T * Real.exp (minorOdeLip prm * prm.T) *
              (2 + (1 + prm.beta) * prm.cI * prm.T)) * d := by
      have h1 := minorContractFactor_nonneg prm
      have hb := prm.hbeta.le
      have hc := prm.hcI.le
      have hT := prm.hT.le
      have hE : 0 ≤ Real.exp (minorOdeLip prm * prm.T) := (Real.exp_pos _).le
      have hΔ : 0 ≤ Δp := dist_nonneg
      have hd0 : 0 ≤ d := dist_nonneg
      positivity
    refine (ContinuousMap.dist_le hnonneg).mpr fun t => ?_
    rw [dist_eq_norm, ← minorEquilP_eqOn_minorEquilPMap prm π₁ t.2,
      ← minorEquilP_eqOn_minorEquilPMap prm π₂ t.2, ← hflow₁ t.2, ← hflow₂ t.2]
    exact (hp_bound t.1 t.2).trans_eq (by rw [minorContractFactor_def]; ring)
  have hp_lip : Δp ≤ minorLipPConst prm * d := by
    have h1m : 0 < 1 - minorContractFactor prm := sub_pos.mpr hshort
    rw [minorLipPConst_def, div_mul_eq_mul_div, le_div_iff₀ h1m]
    linarith
  have hu_lip : dist (minorEquilUMap prm π₁) (minorEquilUMap prm π₂) ≤ minorLipUConst prm * d := by
    refine (ContinuousMap.dist_le (mul_nonneg (minorLipUConst_nonneg hshort) dist_nonneg)).mpr
      fun t => ?_
    rw [dist_eq_norm, minorEquilUMap_apply, minorEquilUMap_apply]
    have hT0 : 0 ≤ prm.T * Real.exp (minorOdeLip prm * prm.T) :=
      mul_nonneg prm.hT.le (Real.exp_pos _).le
    have hbc0 : 0 ≤ prm.beta * prm.cI * prm.T :=
      mul_nonneg (mul_nonneg prm.hbeta.le prm.hcI.le) prm.hT.le
    have hle := (hu_bound' t.1 t.2).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp_lip hbc0)) hT0)
    exact hle.trans_eq (by rw [minorLipUConst_def]; ring)
  exact ⟨hp_lip, hu_lip⟩

/-- Appendix A, Step 1 ($O(T)$ policy sensitivity of `minorEquilPMap`). -/
theorem dist_minorEquilPMap_le {prm : ModelParams} (hshort : IsShortMinorHorizon prm)
    {θ₁ θ₂ : ContPolicy prm.T} (hθ₁ : θ₁ ∈ contPolicyBox prm) (hθ₂ : θ₂ ∈ contPolicyBox prm) :
    dist (minorEquilPMap prm (θ₁.toPrincipalPolicy prm.hT.le))
        (minorEquilPMap prm (θ₂.toPrincipalPolicy prm.hT.le)) ≤
      minorLipPConst prm * dist θ₁ θ₂ :=
  (sensitivity_minorEquil_bounds hshort hθ₁ hθ₂).1

/-- Appendix A, Step 1 ($O(T)$ policy sensitivity of `minorEquilUMap`). -/
theorem dist_minorEquilUMap_le {prm : ModelParams} (hshort : IsShortMinorHorizon prm)
    {θ₁ θ₂ : ContPolicy prm.T} (hθ₁ : θ₁ ∈ contPolicyBox prm) (hθ₂ : θ₂ ∈ contPolicyBox prm) :
    dist (minorEquilUMap prm (θ₁.toPrincipalPolicy prm.hT.le))
        (minorEquilUMap prm (θ₂.toPrincipalPolicy prm.hT.le)) ≤
      minorLipUConst prm * dist θ₁ θ₂ :=
  (sensitivity_minorEquil_bounds hshort hθ₁ hθ₂).2

end MinorWellPosedness

/-! ### 5. Source Erratum Witness for Unclamped `eq:minor_control` -/

section ErrataCounterexample

/-- **Source erratum counterexample (`eq:minor_control`).**
On the short-horizon Table 1 model `shortHorizonTableOneParams (1 / 10)` (which satisfies
`IsShortMinorHorizon`), under the admissible policy `(λ^S, λ^I, λ^R, v) ≡ (0, 1, 0, 0)`, there
exists a unique MFNE `(α̂, Ẑ)` with state flow `p` and value function `u`, yet the unclamped
expression `minorAlphaHatS β (λ^S_0) (λ^I_0) (p_0(I)) (u_0(S)) (u_0(I))` from
`eq:minor_control` is strictly negative at `t = 0`, violating `0 ≤ α̂_0(S)`. -/
theorem counterexample_minor_charac_unclamped :
    ∃ (prm : ModelParams) (θ : PrincipalPolicy) (αHat : ℝ → HealthState → ℝ) (ZHat : ℝ → ℝ),
      IsShortMinorHorizon prm ∧ IsAdmissiblePolicy prm θ ∧ IsMFNE prm θ αHat ZHat ∧
        let p := minorStateFlow prm θ ZHat αHat
        let u := minorValue prm θ ZHat
        minorAlphaHatS prm.beta (θ.lS 0) (θ.lI 0) (p 0 .I) (u 0 .S) (u 0 .I) < 0 := by
  let prm : ModelParams := shortHorizonTableOneParams (1 / 10) (by norm_num)
  let θ : PrincipalPolicy := ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0⟩
  have hshort : IsShortMinorHorizon prm := isShortMinorHorizon_shortHorizonTableOneParams
  have hθ : IsAdmissiblePolicy prm θ :=
    ⟨measurable_const, measurable_const, measurable_const, measurable_const, fun _ _ =>
      ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩,
        ⟨le_rfl, prm.hV.le⟩⟩⟩
  refine ⟨prm, θ, minorEquilAlpha prm θ, minorEquilZ prm θ, hshort, hθ, ?_⟩
  obtain ⟨hMFNE, _, _⟩ := isMFNE_minorEquil hshort hθ
  refine ⟨hMFNE, ?_⟩
  let Z := minorEquilZ prm θ
  have hZm := measurable_indicator_minorEquilZ hθ
  have hZb : ∀ s ∈ Icc 0 prm.T, Z s ∈ Icc 0 1 := fun s hs => minorEquilZ_mem_Icc hθ hs
  let α0 : ℝ → HealthState → ℝ := fun _ e => match e with | .S => 0 | .I => 1 | .R => 0
  have hα0 : IsAdmissibleMinorControl prm.T α0 := by
    refine ⟨(measurable_minorControl_iff α0).mpr fun _ => measurable_const, fun _ _ e => ?_⟩
    cases e <;> norm_num [α0]
  have ha0 := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ Z α0
    (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    (((measurable_minorControl_iff α0).mp hα0.1 HealthState.S).indicator measurableSet_Icc)
  have hu0S_le : minorValue prm θ Z 0 .S ≤ 0 := by
    have hval_le : minorValue prm θ Z 0 .S ≤ minorCostFrom prm θ Z α0 0 .S := by
      rw [minorValue_def]
      exact csInf_le (bddBelow_minorCostFrom (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
        ⟨le_rfl, prm.hT.le⟩ .S) ⟨⟨α0, hα0⟩, mem_univ _, rfl⟩
    have hevol_S (τ : ℝ) (hτ : τ ∈ Icc 0 prm.T) :
        Matrix.markovEvolution (clampedMinorGenerator prm θ Z α0) 0 τ .S .I = 0 ∧
        Matrix.markovEvolution (clampedMinorGenerator prm θ Z α0) 0 τ .S .R = 0 := by
      have hst := Matrix.isStochasticMatrix_markovEvolution ha0 le_rfl hτ.1
      have hge := Matrix.markovEvolution_diag_ge_exp ha0 le_rfl hτ.1 .S
      have hdiag0 : ∀ s ∈ Icc 0 τ,
          (∑ j ∈ Finset.univ.erase HealthState.S,
            clampedMinorGenerator prm θ Z α0 s HealthState.S j) = 0 := fun s hs => by
        have hs0 : s ∈ Icc 0 prm.T := ⟨hs.1, hs.2.trans hτ.2⟩
        rw [clampedMinorGenerator_eq_minorRateMatrix hs0 (hθ.2.2.2.2 s hs0).2.2.2
          (hZb s hs0) (hα0.2 s hs0 .S)]
        simp [minorRateMatrix_apply, α0, θ, Finset.sum_erase_eq_sub, sum_healthState]
      have hint0 : ∫ s in (0 : ℝ)..τ,
          (∑ j ∈ Finset.univ.erase HealthState.S,
            clampedMinorGenerator prm θ Z α0 s HealthState.S j) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs =>
          hdiag0 s (uIcc_of_le hτ.1 ▸ hs), intervalIntegral.integral_zero]
      rw [hint0, neg_zero, Real.exp_zero] at hge
      have hsum := hst.row_sum .S
      rw [sum_healthState] at hsum
      have hSI := hst.nonneg .S .I
      have hSR := hst.nonneg .S .R
      exact ⟨by linarith, by linarith⟩
    have hcost0 : minorCostFrom prm θ Z α0 0 .S = 0 := by
      rw [minorCostFrom_def]
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun τ hτ => ?_,
        intervalIntegral.integral_zero]
      have hτ0 : τ ∈ Icc 0 prm.T := uIcc_of_le prm.hT.le ▸ hτ
      obtain ⟨hI, hR⟩ := hevol_S τ hτ0
      simp only [sum_healthState, hI, hR, zero_mul, add_zero, minorRunningCost_apply, α0, θ,
        sub_self, zero_pow two_ne_zero, mul_zero]
    linarith
  have hu0S : minorValue prm θ Z 0 .S = 0 :=
    le_antisymm hu0S_le (minorValue_nonneg (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
      ⟨le_rfl, prm.hT.le⟩ .S)
  have hu0I_pos : 0 < minorValue prm θ Z 0 .I := by
    rw [← minorHjbSol_eq_minorValue hθ hZm hZb ⟨le_rfl, prm.hT.le⟩ .I]
    have hsol := minorHjbSol_eq_sub_intervalIntegral (hθ.1.indicator measurableSet_Icc)
      (hθ.2.2.2.1.indicator measurableSet_Icc) hZm 0 ⟨le_rfl, prm.hT.le⟩
    have hI_eq : minorHjbSol prm θ Z 0 .I =
        -∫ s in (0 : ℝ)..prm.T, (prm.gamma * (minorHjbSol prm θ Z s .I -
          minorHjbSol prm θ Z s .R) - prm.cI) := by
      have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) HealthState.I) hsol
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Icc_of_le prm.hT.le).mpr
          ((isCaratheodoryLipschitzOn_minorHjbRhs prm θ Z (hθ.1.indicator measurableSet_Icc)
            (hθ.2.2.2.1.indicator measurableSet_Icc) hZm).integrableOn_comp
            (continuousOn_minorHjbSol prm θ Z)))
      rw [map_sub, map_zero, zero_sub] at hproj
      change (minorHjbSol prm θ Z 0).ofLp HealthState.I = -((EuclideanSpace.proj (𝕜 := ℝ)
        HealthState.I) (∫ s in (0 : ℝ)..prm.T,
          minorHjbRhs prm θ Z s (minorHjbSol prm θ Z s))) at hproj
      rw [hproj, ← hcomm]
      exact congrArg Neg.neg (intervalIntegral.integral_congr fun s _ =>
        minorHjbRhs_apply_I prm θ Z s (minorHjbSol prm θ Z s))
    have hu_int : IntervalIntegrable (fun s => prm.gamma * (minorHjbSol prm θ Z s .I -
        minorHjbSol prm θ Z s .R) - prm.cI) volume 0 prm.T :=
      (((continuousOn_minorHjbSol_coord prm θ Z .I).sub
        (continuousOn_minorHjbSol_coord prm θ Z .R)).const_mul prm.gamma |>.sub
        continuousOn_const).intervalIntegrable_of_Icc prm.hT.le
    have hle_int : ∫ s in (0 : ℝ)..prm.T, (prm.gamma * (minorHjbSol prm θ Z s .I -
        minorHjbSol prm θ Z s .R) - prm.cI) ≤
        ∫ s in (0 : ℝ)..prm.T, (prm.gamma * (prm.cI * prm.T) - prm.cI) := by
      refine intervalIntegral.integral_mono_on prm.hT.le hu_int intervalIntegrable_const
        fun s hs => ?_
      have hsI := minorHjbSol_mem_Icc hθ hZm hZb hs .I
      have hsR := minorHjbSol_mem_Icc hθ hZm hZb hs .R
      have hsub : minorHjbSol prm θ Z s .I - minorHjbSol prm θ Z s .R ≤ prm.cI * prm.T := by
        linarith [hsI.2, hsR.1]
      linarith [mul_le_mul_of_nonneg_left hsub prm.hgamma.le]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle_int
    have hval_num : prm.T * (prm.gamma * (prm.cI * prm.T) - prm.cI) < 0 := by
      change (1 / 10 : ℝ) * ((2 / 25) * (1 * (1 / 10)) - 1) < 0; norm_num
    linarith
  have hp0I : minorStateFlow prm θ Z (minorEquilAlpha prm θ) 0 .I = 1 / 20 := by
    rw [minorStateFlow_zero]
    rfl
  dsimp only
  rw [minorAlphaHatS_def, hp0I, hu0S]
  change (0 : ℝ) + (1 / 2) * (1 * (1 / 20)) * (0 - minorValue prm θ Z 0 .I) / 2 < 0
  linarith

end ErrataCounterexample

end Papers.arxiv_2609_19641
