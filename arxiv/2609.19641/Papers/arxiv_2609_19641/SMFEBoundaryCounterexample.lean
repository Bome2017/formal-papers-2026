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

public import Papers.arxiv_2609_19641.SMFENecessaryEq

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Boundary-Control Counterexample to Unconstrained Stationarity (`Theorem 3.1`)

Compiling concrete counterexample showing that the unconstrained stationarity equations
`eq:smfe_control` in Theorem 3.1 of *Epidemic Control using Stackelberg Mean Field Game with
Budget Constraint* (`arXiv:2609.19641`) can fail on an admissible Stackelberg mean-field
equilibrium (SMFE) whose optimal vaccination control saturates the lower box boundary `v* = 0`,
even under strictly positive parameters satisfying `IsRecommendedInterior`, `IsShortMinorHorizon`,
`IsShortAdjointHorizon`, `IsShortConvexHorizon`, and `IsInteriorMinorResp`.

## Main declarations

- `ceParams`, `cePolicyStar`: positive model instance and constant admissible policy with
  `cePolicyStar.v t = 0`.
- `counterexample_smfe_unconstrained_vac_neg`: proves
  `IsSMFE ceParams cePolicyStar (minorEquilP ceParams)`,
  `IsInteriorMinorResp ceParams cePolicyStar`, all three short-horizon hypotheses, and strict
  negativity of the unconstrained `eq:smfe_control` right-hand side for `v*` on `[0, ceParams.T]`.

## Source correspondence

- `main.tex`:
  - Section `Main Theoretical Results` (Theorem 3.1, `eq:smfe_control`):
    `counterexample_smfe_unconstrained_vac_neg`.

## Formalization Notes

See `README.md#formalization-notes` and `SMFENecessaryEq` (`theorem_smfe_necessary_kkt`,
`theorem_smfe_necessary_interior`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_19641

/-- Concrete positive model parameters witnessing boundary saturation `v* = 0` in Theorem 3.1. -/
noncomputable def ceParams : ModelParams where
  T := 1 / 10000
  hT := by norm_num
  beta := 1 / 10
  hbeta := by norm_num
  gamma := 1 / 10
  hgamma := by norm_num
  eta := 0
  heta := le_rfl
  cI := 1
  hcI := by norm_num
  Kp := 1
  hKp := by norm_num
  KS := 1
  hKS := by norm_num
  KI := 1
  hKI := by norm_num
  KR := 1
  hKR := by norm_num
  Kv := 1
  hKv := by norm_num
  Kb := 10000
  hKb := by norm_num
  mS := 1
  hmS := by norm_num
  mI := 1
  hmI := by norm_num
  mR := 1
  hmR := by norm_num
  mv := 10
  hmv := by norm_num
  barLS := 1 / 2
  hbarLS := by norm_num
  barLI := 1 / 2
  hbarLI := by norm_num
  barLR := 1 / 2
  hbarLR := by norm_num
  barV := 1 / 1000
  hbarV := by norm_num
  pi0 := stateDistMk 1 0 0
  hpi0 := by
    rw [← simplexSet_def, stateDistMk_mem_simplexSet_iff]
    norm_num
  b0 := 1 / 1000000
  hb0 := by norm_num
  V := 1
  hV := by norm_num

/-- Global Stackelberg equilibrium policy for `ceParams` with boundary vaccination `v* = 0`. -/
noncomputable def cePolicyStar : PrincipalPolicy where
  lS _ := 62 / 75
  lI _ := 1 / 2
  lR _ := 1 / 2
  v _ := 0

private lemma ceParams_T : ceParams.T = 1 / 10000 := rfl
private lemma ceParams_beta : ceParams.beta = 1 / 10 := rfl
private lemma ceParams_gamma : ceParams.gamma = 1 / 10 := rfl
private lemma ceParams_eta : ceParams.eta = 0 := rfl
private lemma ceParams_cI : ceParams.cI = 1 := rfl
private lemma ceParams_Kp : ceParams.Kp = 1 := rfl
private lemma ceParams_KS : ceParams.KS = 1 := rfl
private lemma ceParams_KI : ceParams.KI = 1 := rfl
private lemma ceParams_KR : ceParams.KR = 1 := rfl
private lemma ceParams_Kv : ceParams.Kv = 1 := rfl
private lemma ceParams_Kb : ceParams.Kb = 10000 := rfl
private lemma ceParams_mS : ceParams.mS = 1 := rfl
private lemma ceParams_mI : ceParams.mI = 1 := rfl
private lemma ceParams_mR : ceParams.mR = 1 := rfl
private lemma ceParams_mv : ceParams.mv = 10 := rfl
private lemma ceParams_barLS : ceParams.barLS = 1 / 2 := rfl
private lemma ceParams_barLI : ceParams.barLI = 1 / 2 := rfl
private lemma ceParams_barLR : ceParams.barLR = 1 / 2 := rfl
private lemma ceParams_barV : ceParams.barV = 1 / 1000 := rfl
private lemma ceParams_pi0 : ceParams.pi0 = stateDistMk 1 0 0 := rfl
private lemma ceParams_b0 : ceParams.b0 = 1 / 1000000 := rfl
private lemma ceParams_V : ceParams.V = 1 := rfl

private lemma cePolicyStar_lS (t : ℝ) : cePolicyStar.lS t = 62 / 75 := rfl
private lemma cePolicyStar_lI (t : ℝ) : cePolicyStar.lI t = 1 / 2 := rfl
private lemma cePolicyStar_lR (t : ℝ) : cePolicyStar.lR t = 1 / 2 := rfl
private lemma cePolicyStar_v (t : ℝ) : cePolicyStar.v t = 0 := rfl

private lemma ac_stateDist_coord {f : ℝ → StateDist} {a b : ℝ} (e : HealthState)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => f t e) a b :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).lipschitzWith.comp_absolutelyContinuousOnInterval hf

private lemma isAdmissiblePolicy_cePolicyStar : IsAdmissiblePolicy ceParams cePolicyStar := by
  refine ⟨measurable_const, measurable_const, measurable_const, measurable_const, fun _ _ => ?_⟩
  simp only [cePolicyStar_lS, cePolicyStar_lI, cePolicyStar_lR, cePolicyStar_v, ceParams_V]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩

private lemma ceParams_shortMinor : IsShortMinorHorizon ceParams := by
  rw [isShortMinorHorizon_def, minorContractFactor_def]
  have hLip : minorOdeLip ceParams * ceParams.T ≤ 1 := by
    simp only [minorOdeLip_def, ceParams_beta, ceParams_V, ceParams_gamma, ceParams_eta,
      ceParams_T]
    norm_num
  have hexp : Real.exp (minorOdeLip ceParams * ceParams.T) ≤ 3 :=
    (Real.exp_le_exp.mpr hLip).trans (by linarith [Real.exp_one_lt_d9])
  have hpos := (Real.exp_pos (minorOdeLip ceParams * ceParams.T)).le
  have hnum : (2 : ℝ) * ceParams.beta * ceParams.T ≤ 1 / 40000 := by
    simp only [ceParams_beta, ceParams_T]; norm_num
  have hpar : 1 + ceParams.beta * ceParams.cI * ceParams.T / 2 +
      ceParams.beta ^ 2 * ceParams.cI * ceParams.T ^ 2 *
        Real.exp (minorOdeLip ceParams * ceParams.T) ≤ 2 := by
    have h1 : ceParams.beta * ceParams.cI * ceParams.T / 2 ≤ 1 / 2 := by
      simp only [ceParams_beta, ceParams_cI, ceParams_T]; norm_num
    have h2 : ceParams.beta ^ 2 * ceParams.cI * ceParams.T ^ 2 *
        Real.exp (minorOdeLip ceParams * ceParams.T) ≤ 1 / 2 := by
      have hsub : ceParams.beta ^ 2 * ceParams.cI * ceParams.T ^ 2 ≤ 1 / 6 := by
        simp only [ceParams_beta, ceParams_cI, ceParams_T]; norm_num
      nlinarith
    linarith
  have hm1 : 2 * ceParams.beta * ceParams.T * Real.exp (minorOdeLip ceParams * ceParams.T) ≤
      3 / 40000 := by nlinarith
  have hm1_nn : 0 ≤ 2 * ceParams.beta * ceParams.T *
      Real.exp (minorOdeLip ceParams * ceParams.T) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ceParams.hbeta.le) ceParams.hT.le) hpos
  nlinarith

private lemma ceParams_shortAdjoint : IsShortAdjointHorizon ceParams := by
  rw [isShortAdjointHorizon_def, adjointContractionFactor_def]
  have hLip : ceParams.T * (phiLipBound ceParams + psiLipBound ceParams) ≤ 1 := by
    simp only [phiLipBound_def, psiLipBound_def, barU_def, ceParams_T, ceParams_beta,
      ceParams_cI, ceParams_V, ceParams_gamma, ceParams_eta]
    norm_num
  have hexp : Real.exp (ceParams.T * (phiLipBound ceParams + psiLipBound ceParams)) ≤ 3 :=
    (Real.exp_le_exp.mpr hLip).trans (by linarith [Real.exp_one_lt_d9])
  have hC1 : phiPsiCouplingBound ceParams ≤ 1 := by
    simp only [phiPsiCouplingBound_def, barU_def, ceParams_beta, ceParams_cI, ceParams_T]
    norm_num
  have hC2 : psiPhiCouplingBound ceParams ≤ 1 := by
    simp only [psiPhiCouplingBound_def, ceParams_beta]; norm_num
  have h1 := phiPsiCouplingBound_nonneg ceParams
  have h2 := psiPhiCouplingBound_nonneg ceParams
  have h3 := (Real.exp_pos (ceParams.T * (phiLipBound ceParams + psiLipBound ceParams))).le
  have hm1 : ceParams.T ^ 2 * phiPsiCouplingBound ceParams ≤ 1 / 100000000 := by
    rw [ceParams_T]; nlinarith
  have hm2 : ceParams.T ^ 2 * phiPsiCouplingBound ceParams * psiPhiCouplingBound ceParams ≤
      1 / 100000000 := by nlinarith
  nlinarith

private lemma ceParams_barChi_le : barChi ceParams ≤ 27 := by
  simp only [barChi_def, barB_def, ceParams_Kb, ceParams_b0, ceParams_T, ceParams_mS, ceParams_mI,
    ceParams_mR, ceParams_mv, ceParams_V]
  norm_num

private lemma ceParams_barPsi_le : barPsi ceParams ≤ 1 := by
  have hχ := ceParams_barChi_le
  have hPF : phiForceBound ceParams ≤ 360 := by
    rw [phiForceBound_def, ceParams_Kp, ceParams_mS, ceParams_mI, ceParams_mR, ceParams_mv,
      ceParams_V]
    linarith
  have hLip12 : ceParams.T * (phiLipBound ceParams + psiLipBound ceParams) ≤ 1 := by
    simp only [phiLipBound_def, psiLipBound_def, barU_def, ceParams_T, ceParams_beta,
      ceParams_cI, ceParams_V, ceParams_gamma, ceParams_eta]
    norm_num
  have hexp12 : Real.exp (ceParams.T * (phiLipBound ceParams + psiLipBound ceParams)) ≤ 3 :=
    (Real.exp_le_exp.mpr hLip12).trans (by linarith [Real.exp_one_lt_d9])
  have hP2 : psiPhiCouplingBound ceParams ≤ 1 := by
    simp only [psiPhiCouplingBound_def, ceParams_beta]; norm_num
  have hT2 : 2 * ceParams.T ^ 2 * phiForceBound ceParams ≤ 1 / 10000 := by
    rw [ceParams_T]; linarith
  have : 2 * ceParams.T ^ 2 * phiForceBound ceParams * psiPhiCouplingBound ceParams ≤
      1 / 10000 := by
    nlinarith [psiPhiCouplingBound_nonneg ceParams, (phiForceBound_pos ceParams).le]
  rw [barPsi_def]
  nlinarith [(Real.exp_pos (ceParams.T * (phiLipBound ceParams + psiLipBound ceParams))).le]

private lemma ceParams_barPhi_le : barPhi ceParams ≤ 1 / 8 := by
  have hχ := ceParams_barChi_le
  have hPF : phiForceBound ceParams ≤ 360 := by
    rw [phiForceBound_def, ceParams_Kp, ceParams_mS, ceParams_mI, ceParams_mR, ceParams_mv,
      ceParams_V]
    linarith
  have hLip1 : ceParams.T * phiLipBound ceParams ≤ 1 := by
    simp only [phiLipBound_def, barU_def, ceParams_T, ceParams_beta, ceParams_cI, ceParams_V,
      ceParams_gamma, ceParams_eta]
    norm_num
  have hexp1 : Real.exp (ceParams.T * phiLipBound ceParams) ≤ 3 :=
    (Real.exp_le_exp.mpr hLip1).trans (by linarith [Real.exp_one_lt_d9])
  have hPsi := ceParams_barPsi_le
  have hK : phiPsiCouplingBound ceParams ≤ 1 := by
    simp only [phiPsiCouplingBound_def, barU_def, ceParams_beta, ceParams_cI, ceParams_T]
    norm_num
  have hSum : phiForceBound ceParams + phiPsiCouplingBound ceParams * barPsi ceParams ≤ 361 := by
    nlinarith [phiPsiCouplingBound_nonneg ceParams, barPsi_nonneg ceParams]
  rw [barPhi_def]
  have hT : ceParams.T * (phiForceBound ceParams + phiPsiCouplingBound ceParams *
      barPsi ceParams) ≤ 361 / 10000 := by
    rw [ceParams_T]; linarith
  nlinarith [(Real.exp_pos (ceParams.T * phiLipBound ceParams)).le]

private lemma ceParams_shortConvex : IsShortConvexHorizon ceParams := by
  refine ⟨ceParams_shortAdjoint, ?_⟩
  have hΦ := ceParams_barPhi_le
  have hPsi := ceParams_barPsi_le
  have hU : barU ceParams = 1 / 10000 := by
    simp only [barU_def, ceParams_cI, ceParams_T]; norm_num
  have hQ : hamiltonianQBound ceParams ≤ 1 / 4 := by
    rw [hamiltonianQBound_def, hU, ceParams_beta]
    nlinarith [barPhi_nonneg ceParams, barPsi_nonneg ceParams]
  have hN : hamiltonianNDevBound ceParams ≤ 1 / 4 := by
    rw [hamiltonianNDevBound_def, hU, ceParams_beta]
    nlinarith [barPhi_nonneg ceParams, barPsi_nonneg ceParams, sq_nonneg (barPhi ceParams)]
  have hQ0 := hamiltonianQBound_nonneg ceParams
  rw [ceParams_KS, ceParams_KI]; nlinarith

private lemma ceParams_minorEquilP_I_eq_zero {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy ceParams θ) :
    ∀ t ∈ Icc 0 ceParams.T, minorEquilP ceParams θ t .I = 0 := by
  have hmf := isMFNE_minorEquil ceParams_shortMinor hθ
  have hZm := measurable_indicator_minorEquilZ hθ
  have hZb : ∀ s ∈ Icc 0 ceParams.T, minorEquilZ ceParams θ s ∈ Icc 0 1 :=
    fun _ hs => minorEquilZ_mem_Icc hθ hs
  let p := minorEquilP ceParams θ
  let pFlow := minorStateFlow ceParams θ (minorEquilZ ceParams θ) (minorEquilAlpha ceParams θ)
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator ceParams θ
    (minorEquilZ ceParams θ) (minorEquilAlpha ceParams θ)
    (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    (((measurable_minorControl_iff (minorEquilAlpha ceParams θ)).mp hmf.1.1.1 .S).indicator
      measurableSet_Icc)
  have hpFlow_ac := Matrix.absolutelyContinuousOnInterval_markovFlow ha ceParams.pi0 ceParams.hT.le
  have hpFlow_deriv := ae_hasDerivAt_minorStateFlow hθ hZm hZb hmf.1.1
  have hpFlowI_ac : AbsolutelyContinuousOnInterval (fun s => pFlow s .I) 0 ceParams.T :=
    ac_stateDist_coord .I hpFlow_ac
  let f : C(Icc (0 : ℝ) ceParams.T, ℝ) :=
    ⟨fun s => p s.1 .I, continuousOn_iff_continuous_domRestrict.mp
      ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).continuous.comp_continuousOn
        (continuousOn_minorEquilP ceParams θ))⟩
  have hf_le : ‖f‖ ≤ (1 / 50000 : ℝ) * ‖f‖ := by
    refine (ContinuousMap.norm_le f (by positivity)).mpr fun ⟨t, ht⟩ => ?_
    have hsub : AbsolutelyContinuousOnInterval (fun s => pFlow s .I) 0 t :=
      hpFlowI_ac.mono (by rw [uIcc_of_le ceParams.hT.le, uIcc_of_le ht.1]
                          exact Icc_subset_Icc_right ht.2)
    have hftc := hsub.integral_deriv_eq_sub
    have hp0 : pFlow 0 .I = 0 := by
      simp only [pFlow, minorStateFlow_zero, ceParams_pi0, stateDistMk_apply_I]
    have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
        deriv (fun r => pFlow r .I) s = minorKfpRhs ceParams.beta ceParams.gamma ceParams.eta
          (θ.v s) (minorEquilZ ceParams θ s) (minorEquilAlpha ceParams θ s .S) (pFlow s) .I := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hpFlow_deriv]
        with s hds
      exact ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).hasFDerivAt.comp_hasDerivAt s hds).deriv
    have hcongr : ∫ s in (0 : ℝ)..t, deriv (fun r => pFlow r .I) s =
        ∫ s in (0 : ℝ)..t, minorKfpRhs ceParams.beta ceParams.gamma ceParams.eta (θ.v s)
          (minorEquilZ ceParams θ s) (minorEquilAlpha ceParams θ s .S) (pFlow s) .I := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae))
    rw [hcongr, hp0, sub_zero] at hftc
    have hnorm : ∀ s ∈ Icc 0 t, ‖minorKfpRhs ceParams.beta ceParams.gamma ceParams.eta (θ.v s)
        (minorEquilZ ceParams θ s) (minorEquilAlpha ceParams θ s .S) (pFlow s) .I‖ ≤
        (1 / 5 : ℝ) * ‖f‖ := fun s hs => by
      have hsT : s ∈ Icc 0 ceParams.T := ⟨hs.1, hs.2.trans ht.2⟩
      dsimp only [pFlow]
      rw [Real.norm_eq_abs, hmf.2.1 hsT, minorKfpRhs_apply_I, minorEquilZ_def]
      have hα := hmf.1.1.2 s hsT .S
      have hpS := simplexSet_mem_Icc (minorEquilP_mem_simplex ceParams θ hsT) .S
      have hlI := (hθ.2.2.2.2 s hsT).2.1
      have hprod : |ceParams.beta * minorEquilAlpha ceParams θ s .S * (θ.lI s * p s .I) *
          p s .S| ≤ (1 / 10 : ℝ) * |p s .I| := by
        dsimp only [p]
        rw [show ceParams.beta * minorEquilAlpha ceParams θ s .S *
              (θ.lI s * minorEquilP ceParams θ s .I) * minorEquilP ceParams θ s .S =
            (ceParams.beta * (minorEquilAlpha ceParams θ s .S *
              (θ.lI s * minorEquilP ceParams θ s .S))) * minorEquilP ceParams θ s .I by
              ring, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ceParams.hbeta,
          abs_of_nonneg hα.1, abs_of_nonneg hlI.1, abs_of_nonneg hpS.1]
        have h1 : θ.lI s * p s .S ≤ 1 := (mul_le_mul hlI.2 hpS.2 hpS.1 zero_le_one).trans_eq
          (one_mul _)
        have h2 : minorEquilAlpha ceParams θ s .S * (θ.lI s * p s .S) ≤ 1 :=
          (mul_le_mul hα.2 h1 (mul_nonneg hlI.1 hpS.1) zero_le_one).trans_eq (one_mul _)
        have h3 : ceParams.beta * (minorEquilAlpha ceParams θ s .S * (θ.lI s * p s .S)) ≤
            1 / 10 := by
          rw [ceParams_beta]
          exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (mul_one _)
        exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      have hgam : |ceParams.gamma * p s .I| ≤ (1 / 10 : ℝ) * |p s .I| := by
        rw [abs_mul, abs_of_pos ceParams.hgamma, ceParams_gamma]
      have hpf : |p s .I| ≤ ‖f‖ :=
        (Real.norm_eq_abs (p s .I)).symm.trans_le (ContinuousMap.norm_coe_le_norm f ⟨s, hsT⟩)
      have hsub := (abs_sub _ _).trans (add_le_add hprod hgam)
      nlinarith
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s hs => hnorm s (by rw [uIoc_of_le ht.1] at hs; exact ⟨hs.1.le, hs.2⟩))
    dsimp only [pFlow] at hftc
    rw [Real.norm_eq_abs, hftc, hmf.2.1 ht, sub_zero, abs_of_nonneg ht.1] at hbd
    change |p t .I| ≤ (1 / 50000 : ℝ) * ‖f‖
    have : t * ((1 / 5 : ℝ) * ‖f‖) ≤ (1 / 10000 : ℝ) * ((1 / 5 : ℝ) * ‖f‖) :=
      mul_le_mul_of_nonneg_right (ceParams_T ▸ ht.2) (by positivity)
    linarith
  have hf0 : ‖f‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  intro t ht
  have := (ContinuousMap.norm_coe_le_norm f ⟨t, ht⟩).trans_eq hf0
  exact abs_nonpos_iff.mp this

private lemma ceParams_minorEquilP_S_ge {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy ceParams θ) :
    ∀ t ∈ Icc 0 ceParams.T,
      minorEquilP ceParams θ t .S = 1 - ∫ s in (0 : ℝ)..t, θ.v s * minorEquilP ceParams θ s .S ∧
      (9999 / 10000 : ℝ) ≤ minorEquilP ceParams θ t .S := by
  have hmf := isMFNE_minorEquil ceParams_shortMinor hθ
  have hZm := measurable_indicator_minorEquilZ hθ
  have hZb : ∀ s ∈ Icc 0 ceParams.T, minorEquilZ ceParams θ s ∈ Icc 0 1 :=
    fun _ hs => minorEquilZ_mem_Icc hθ hs
  let p := minorEquilP ceParams θ
  let pFlow := minorStateFlow ceParams θ (minorEquilZ ceParams θ) (minorEquilAlpha ceParams θ)
  have ha := isLocallyIntegrableGenerator_clampedMinorGenerator ceParams θ
    (minorEquilZ ceParams θ) (minorEquilAlpha ceParams θ)
    (hθ.2.2.2.1.indicator measurableSet_Icc) hZm
    (((measurable_minorControl_iff (minorEquilAlpha ceParams θ)).mp hmf.1.1.1 .S).indicator
      measurableSet_Icc)
  have hpFlow_ac := Matrix.absolutelyContinuousOnInterval_markovFlow ha ceParams.pi0 ceParams.hT.le
  have hpFlow_deriv := ae_hasDerivAt_minorStateFlow hθ hZm hZb hmf.1.1
  have hpFlowS_ac : AbsolutelyContinuousOnInterval (fun s => pFlow s .S) 0 ceParams.T :=
    ac_stateDist_coord .S hpFlow_ac
  have hpI0 := ceParams_minorEquilP_I_eq_zero hθ
  intro t ht
  have hsub : AbsolutelyContinuousOnInterval (fun s => pFlow s .S) 0 t :=
    hpFlowS_ac.mono (by rw [uIcc_of_le ceParams.hT.le, uIcc_of_le ht.1]
                        exact Icc_subset_Icc_right ht.2)
  have hftc := hsub.integral_deriv_eq_sub
  have hp0 : pFlow 0 .S = 1 := by
    simp only [pFlow, minorStateFlow_zero, ceParams_pi0, stateDistMk_apply_S]
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      deriv (fun r => pFlow r .S) s = -(θ.v s * p s .S) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hpFlow_deriv]
      with s hs hds
    have hsT : s ∈ Icc 0 ceParams.T := ⟨hs.1, hs.2.trans ht.2⟩
    have hd :=
      ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.S).hasFDerivAt.comp_hasDerivAt s hds).deriv
    change deriv ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.S) ∘
      minorStateFlow ceParams θ (minorEquilZ ceParams θ) (minorEquilAlpha ceParams θ)) s = _
    rw [hd]
    change (minorKfpRhs ceParams.beta ceParams.gamma ceParams.eta (θ.v s)
      (minorEquilZ ceParams θ s) (minorEquilAlpha ceParams θ s HealthState.S)
      (minorStateFlow ceParams θ (minorEquilZ ceParams θ) (minorEquilAlpha ceParams θ) s)).ofLp
      HealthState.S = _
    rw [hmf.2.1 hsT, minorKfpRhs_apply_S, minorEquilZ_def, hpI0 s hsT, mul_zero, ceParams_eta]
    ring
  have hcongr : ∫ s in (0 : ℝ)..t, deriv (fun r => pFlow r .S) s =
      ∫ s in (0 : ℝ)..t, -(θ.v s * p s .S) := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae))
  dsimp only [pFlow] at hftc
  rw [hcongr, intervalIntegral.integral_neg, hmf.2.1 ht, hp0] at hftc
  have heq : p t .S = 1 - ∫ s in (0 : ℝ)..t, θ.v s * p s .S := by linarith
  refine ⟨heq, ?_⟩
  have hint_vp : IntervalIntegrable (fun s => θ.v s * p s .S) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    have hm : AEStronglyMeasurable (fun s => θ.v s * p s .S) (volume.restrict (Icc 0 t)) :=
      (hθ.2.2.2.1.aestronglyMeasurable.restrict).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.S).continuous.comp_aestronglyMeasurable
          (((continuousOn_minorEquilP ceParams θ).mono (Icc_subset_Icc_right
            ht.2)).aestronglyMeasurable measurableSet_Icc))
    refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hm 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsT : s ∈ Icc 0 ceParams.T := ⟨hs.1, hs.2.trans ht.2⟩
    have hv := (hθ.2.2.2.2 s hsT).2.2.2
    have hps := simplexSet_mem_Icc (minorEquilP_mem_simplex ceParams θ hsT) .S
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv.1 hps.1)]
    exact (mul_le_mul hv.2 hps.2 hps.1 ceParams.hV.le).trans_eq (by rw [ceParams_V, mul_one])
  have hmono := intervalIntegral.integral_mono_on ht.1 hint_vp intervalIntegrable_const
    fun s hs => by
      have hsT : s ∈ Icc 0 ceParams.T := ⟨hs.1, hs.2.trans ht.2⟩
      have hv := (hθ.2.2.2.2 s hsT).2.2.2
      have hps := simplexSet_mem_Icc (minorEquilP_mem_simplex ceParams θ hsT) .S
      exact (mul_le_mul hv.2 hps.2 hps.1 ceParams.hV.le).trans_eq (by rw [ceParams_V, mul_one])
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hmono
  linarith [ceParams_T ▸ ht.2]

private lemma ceParams_minorEquilP_cePolicyStar :
    ∀ t ∈ Icc 0 ceParams.T, minorEquilP ceParams cePolicyStar t = stateDistMk 1 0 0 := by
  intro t ht
  have hS := (ceParams_minorEquilP_S_ge isAdmissiblePolicy_cePolicyStar t ht).1
  have hI := ceParams_minorEquilP_I_eq_zero isAdmissiblePolicy_cePolicyStar t ht
  have hv0 : ∫ s in (0 : ℝ)..t, cePolicyStar.v s * minorEquilP ceParams cePolicyStar s .S = 0 := by
    simp [cePolicyStar_v]
  rw [hv0, sub_zero] at hS
  have hsum := (minorEquilP_mem_simplex ceParams cePolicyStar ht).2
  rw [sum_healthState, hS, hI] at hsum
  have hR : minorEquilP ceParams cePolicyStar t .R = 0 := by linarith
  ext e; cases e <;>
    simp only [stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R, hS, hI, hR]

private lemma isSMFE_cePolicyStar : IsSMFE ceParams cePolicyStar (minorEquilP ceParams) := by
  refine ⟨isAdmissiblePolicy_cePolicyStar, fun θ hθ => ?_⟩
  let p := minorEquilP ceParams θ
  let pStar := minorEquilP ceParams cePolicyStar
  have hp_mem : ∀ t ∈ Icc 0 ceParams.T, p t ∈ simplexSet :=
    fun _ ht => minorEquilP_mem_simplex ceParams θ ht
  have hpStar_eq := ceParams_minorEquilP_cePolicyStar
  have hpI0 := ceParams_minorEquilP_I_eq_zero hθ
  have hpS_ge := ceParams_minorEquilP_S_ge hθ
  have hCostStar : principalCost ceParams cePolicyStar pStar =
      (1 / 20000 : ℝ) * (62 / 75 - 1 / 2) ^ 2 +
        (1 / 20000000000 : ℝ) + (1 / 10000 : ℝ) * (62 / 75 - 99 / 100) ^ 2 := by
    have hrun : ∫ t in (0 : ℝ)..ceParams.T, principalRunningCost ceParams (pStar t)
        (cePolicyStar.lS t) (cePolicyStar.lI t) (cePolicyStar.lR t) (cePolicyStar.v t) =
        (1 / 20000 : ℝ) * (62 / 75 - 1 / 2) ^ 2 + (1 / 20000000000 : ℝ) := by
      have heq : EqOn (fun t => principalRunningCost ceParams (pStar t)
          (cePolicyStar.lS t) (cePolicyStar.lI t) (cePolicyStar.lR t) (cePolicyStar.v t))
          (fun _ => (1 / 2 : ℝ) * (62 / 75 - 1 / 2) ^ 2 + (1 / 2 : ℝ) * (1 / 1000) ^ 2)
          (Icc 0 ceParams.T) := fun t ht => by
        dsimp only [pStar]
        rw [principalRunningCost_def, hpStar_eq t ht, cePolicyStar_lS, cePolicyStar_lI,
          cePolicyStar_lR, cePolicyStar_v, ceParams_Kp, ceParams_KS, ceParams_KI, ceParams_KR,
          ceParams_Kv, ceParams_barLS, ceParams_barLI, ceParams_barLR, ceParams_barV,
          stateDistMk_apply_I]
        ring
      rw [intervalIntegral.integral_congr
          (fun t ht => heq (by rwa [uIcc_of_le ceParams.hT.le] at ht)),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, ceParams_T]
      ring
    have hbud : budgetTraj ceParams cePolicyStar pStar ceParams.T =
        1 / 1000000 - (1 / 10000 : ℝ) * (1 - 62 / 75) := by
      have heq : EqOn (fun t => budgetDrift ceParams cePolicyStar (pStar t) t)
          (fun _ => -(1 - 62 / 75 : ℝ)) (Icc 0 ceParams.T) := fun t ht => by
        dsimp only [pStar]
        rw [budgetDrift_def, hpStar_eq t ht, cePolicyStar_lS, cePolicyStar_lI, cePolicyStar_lR,
          cePolicyStar_v, ceParams_mS, ceParams_mI, ceParams_mR, ceParams_mv,
          stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]
        ring
      rw [budgetTraj_def, intervalIntegral.integral_congr (fun t ht =>
        heq (by rw [uIcc_of_le ceParams.hT.le] at ht; exact ht)),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, ceParams_T, ceParams_b0]
      ring
    have hterm :
        principalTerminalCost ceParams (budgetTraj ceParams cePolicyStar pStar ceParams.T) =
          (1 / 10000 : ℝ) * (62 / 75 - 99 / 100) ^ 2 := by
      rw [principalTerminalCost_def, hbud, min_eq_right (by norm_num), ceParams_Kb]
      ring
    rw [principalCost_def, hrun, hterm]
  have hp_int : AEStronglyMeasurable p (volume.restrict (Icc 0 ceParams.T)) :=
    (continuousOn_minorEquilP ceParams θ).aestronglyMeasurable measurableSet_Icc
  have hRun_int := intervalIntegrable_principalRunningCost hθ hp_int hp_mem
  have hm_pS : AEStronglyMeasurable (fun t => p t .S) (volume.restrict (Icc 0 ceParams.T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) HealthState.S).continuous.comp_aestronglyMeasurable hp_int
  have hm_pR : AEStronglyMeasurable (fun t => p t .R) (volume.restrict (Icc 0 ceParams.T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) HealthState.R).continuous.comp_aestronglyMeasurable hp_int
  have hInt_SR : IntervalIntegrable (fun t => p t .S * θ.lS t + p t .R * θ.lR t)
      volume 0 ceParams.T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ceParams.hT.le]
    refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top
      ((hm_pS.mul hθ.1.aestronglyMeasurable.restrict).add
        (hm_pR.mul hθ.2.2.1.aestronglyMeasurable.restrict)) 2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hb := hθ.2.2.2.2 t ht
    have hS := simplexSet_mem_Icc (hp_mem t ht) .S
    have hR := simplexSet_mem_Icc (hp_mem t ht) .R
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg hS.1 hb.1.1)
      (mul_nonneg hR.1 hb.2.2.1.1))]
    have h1 : p t .S * θ.lS t ≤ 1 :=
      (mul_le_mul hS.2 hb.1.2 hb.1.1 zero_le_one).trans_eq (one_mul 1)
    have h2 : p t .R * θ.lR t ≤ 1 :=
      (mul_le_mul hR.2 hb.2.2.1.2 hb.2.2.1.1 zero_le_one).trans_eq (one_mul 1)
    linarith
  have hInt_vpS : IntervalIntegrable (fun t => θ.v t * p t .S) volume 0 ceParams.T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ceParams.hT.le]
    refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top
      (hθ.2.2.2.1.aestronglyMeasurable.restrict.mul hm_pS) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hv := (hθ.2.2.2.2 t ht).2.2.2
    have hS := simplexSet_mem_Icc (hp_mem t ht) .S
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv.1 hS.1)]
    exact (mul_le_mul hv.2 hS.2 hS.1 ceParams.hV.le).trans_eq (by rw [ceParams_V, mul_one])
  have hInt_v : IntervalIntegrable (fun t => θ.v t) volume 0 ceParams.T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ceParams.hT.le]
    refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top
      hθ.2.2.2.1.aestronglyMeasurable.restrict 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hv := (hθ.2.2.2.2 t ht).2.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2.trans_eq ceParams_V
  let W : ℝ := ∫ t in (0 : ℝ)..ceParams.T, (p t .S * θ.lS t + p t .R * θ.lR t)
  let μ : ℝ := 10000 * W
  let w : ℝ := ∫ t in (0 : ℝ)..ceParams.T, θ.v t * p t .S
  let Vint : ℝ := ∫ t in (0 : ℝ)..ceParams.T, θ.v t
  have hW_b : 0 ≤ W ∧ W ≤ ceParams.T := by
    have h0 := intervalIntegral.integral_nonneg (μ := volume) ceParams.hT.le fun t ht => by
      have hb := hθ.2.2.2.2 t ht
      have hS := simplexSet_mem_Icc (hp_mem t ht) .S
      have hR := simplexSet_mem_Icc (hp_mem t ht) .R
      exact add_nonneg (mul_nonneg hS.1 hb.1.1) (mul_nonneg hR.1 hb.2.2.1.1)
    have h1 := intervalIntegral.integral_mono_on ceParams.hT.le hInt_SR
      (intervalIntegrable_const (c := (1 : ℝ))) fun t ht => by
        have hb := hθ.2.2.2.2 t ht
        have hS := simplexSet_mem_Icc (hp_mem t ht) .S
        have hR := simplexSet_mem_Icc (hp_mem t ht) .R
        have hsum := (hp_mem t ht).2
        rw [sum_healthState, hpI0 t ht] at hsum
        nlinarith [mul_le_mul_of_nonneg_left hb.1.2 hS.1,
          mul_le_mul_of_nonneg_left hb.2.2.1.2 hR.1]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
    exact ⟨h0, h1⟩
  have hμ_b : 0 ≤ μ ∧ μ ≤ 1 := by
    dsimp only [μ]; rw [ceParams_T] at hW_b; exact ⟨by linarith, by linarith⟩
  have hV_b : 0 ≤ Vint ∧ Vint ≤ ceParams.T := by
    have h0 := intervalIntegral.integral_nonneg (μ := volume) ceParams.hT.le fun t ht =>
      (hθ.2.2.2.2 t ht).2.2.2.1
    have h1 := intervalIntegral.integral_mono_on ceParams.hT.le hInt_v
      (intervalIntegrable_const (c := (1 : ℝ))) fun t ht =>
        (ceParams_V ▸ (hθ.2.2.2.2 t ht).2.2.2.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
    exact ⟨h0, h1⟩
  have hw_ge_V : (9999 / 10000 : ℝ) * Vint ≤ w := by
    have hmono := intervalIntegral.integral_mono_on ceParams.hT.le (hInt_v.const_mul (9999 / 10000))
      hInt_vpS fun t ht => by
        have hv := (hθ.2.2.2.2 t ht).2.2.2.1
        have hS := (hpS_ge t ht).2
        nlinarith
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hsq_int : IntervalIntegrable (fun t => (p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2) ^ 2)
      volume 0 ceParams.T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ceParams.hT.le]
    have hm : AEStronglyMeasurable (fun t => p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2)
        (volume.restrict (Icc 0 ceParams.T)) :=
      ((hm_pS.mul hθ.1.aestronglyMeasurable.restrict).add
        (hm_pR.mul hθ.2.2.1.aestronglyMeasurable.restrict)).sub aestronglyMeasurable_const
    refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top (hm.pow 2) 4 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hb := hθ.2.2.2.2 t ht
    have hS := simplexSet_mem_Icc (hp_mem t ht) .S
    have hR := simplexSet_mem_Icc (hp_mem t ht) .R
    have hsum := (hp_mem t ht).2
    rw [sum_healthState, hpI0 t ht] at hsum
    rw [Real.norm_eq_abs, abs_pow]
    have h_nn : 0 ≤ p t .S * θ.lS t + p t .R * θ.lR t :=
      add_nonneg (mul_nonneg hS.1 hb.1.1) (mul_nonneg hR.1 hb.2.2.1.1)
    have h_le1 : p t .S * θ.lS t + p t .R * θ.lR t ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hb.1.2 hS.1,
        mul_le_mul_of_nonneg_left hb.2.2.1.2 hR.1]
    have habs : |p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2| ≤ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [habs, abs_nonneg (p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2)]
  have hRun_ge : (1 / 20000 : ℝ) * (μ - 1 / 2) ^ 2 + (1 / 20000000000 : ℝ) -
      (1 / 1000 : ℝ) * Vint ≤
      ∫ t in (0 : ℝ)..ceParams.T, principalRunningCost ceParams (p t) (θ.lS t) (θ.lI t) (θ.lR t)
        (θ.v t) := by
    have hpt_le : ∀ t ∈ Icc 0 ceParams.T,
        (1 / 2 : ℝ) * ((p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2) ^ 2) +
          (1 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 2 - (1 / 1000 : ℝ) * θ.v t ≤
        principalRunningCost ceParams (p t) (θ.lS t) (θ.lI t) (θ.lR t) (θ.v t) := fun t ht => by
      have hS := simplexSet_mem_Icc (hp_mem t ht) .S
      have hR := simplexSet_mem_Icc (hp_mem t ht) .R
      have hsum := (hp_mem t ht).2
      rw [sum_healthState, hpI0 t ht] at hsum
      have hSR_id : p t .S * (θ.lS t - 1 / 2) ^ 2 + p t .R * (θ.lR t - 1 / 2) ^ 2 -
          (p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2) ^ 2 =
          p t .S * p t .R * (θ.lS t - θ.lR t) ^ 2 := by
        have hR_eq : p t .R = 1 - p t .S := by linarith
        rw [hR_eq]; ring
      have hconv : (p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2) ^ 2 ≤
          (θ.lS t - 1 / 2) ^ 2 + (θ.lR t - 1 / 2) ^ 2 := by
        have h1 : 0 ≤ p t .S * p t .R * (θ.lS t - θ.lR t) ^ 2 :=
          mul_nonneg (mul_nonneg hS.1 hR.1) (sq_nonneg _)
        have h2 : 0 ≤ (1 - p t .S) * (θ.lS t - 1 / 2) ^ 2 +
            (1 - p t .R) * (θ.lR t - 1 / 2) ^ 2 :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr hS.2) (sq_nonneg _))
            (mul_nonneg (sub_nonneg.mpr hR.2) (sq_nonneg _))
        linarith [hSR_id]
      rw [principalRunningCost_def, hpI0 t ht, ceParams_Kp, ceParams_KS, ceParams_KI, ceParams_KR,
        ceParams_Kv, ceParams_barLS, ceParams_barLI, ceParams_barLR, ceParams_barV]
      nlinarith [sq_nonneg (θ.lI t - 1 / 2), sq_nonneg (θ.v t)]
    have hlow_int : IntervalIntegrable (fun t =>
        (1 / 2 : ℝ) * ((p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2) ^ 2) +
          (1 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 2 - (1 / 1000 : ℝ) * θ.v t) volume 0 ceParams.T :=
      ((hsq_int.const_mul (1 / 2)).add intervalIntegrable_const).sub (hInt_v.const_mul (1 / 1000))
    have hmono := intervalIntegral.integral_mono_on ceParams.hT.le hlow_int hRun_int hpt_le
    have hjensen : ceParams.T * (μ - 1 / 2) ^ 2 ≤
        ∫ t in (0 : ℝ)..ceParams.T, (p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2) ^ 2 := by
      have hlin : IntervalIntegrable (fun t => (μ - 1 / 2) ^ 2 +
          2 * (μ - 1 / 2) * ((p t .S * θ.lS t + p t .R * θ.lR t) - μ)) volume 0 ceParams.T :=
        intervalIntegrable_const.add ((hInt_SR.sub intervalIntegrable_const).const_mul _)
      have hjm := intervalIntegral.integral_mono_on ceParams.hT.le hlin hsq_int fun t _ => by
        nlinarith [sq_nonneg (p t .S * θ.lS t + p t .R * θ.lR t - μ)]
      rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hInt_SR.sub intervalIntegrable_const).const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hInt_SR intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hjm
      have hzero : W - ceParams.T * μ = 0 := by dsimp only [μ]; rw [ceParams_T]; ring
      rw [hzero, mul_zero, add_zero] at hjm
      exact hjm
    have hsplit : ∫ t in (0 : ℝ)..ceParams.T,
        ((1 / 2 : ℝ) * ((p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2) ^ 2) +
          (1 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 2 - (1 / 1000 : ℝ) * θ.v t) =
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..ceParams.T,
          (p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2) ^ 2) +
          ceParams.T * ((1 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 2) - (1 / 1000 : ℝ) * Vint := by
      rw [intervalIntegral.integral_sub ((hsq_int.const_mul (1 / 2)).add intervalIntegrable_const)
          (hInt_v.const_mul (1 / 1000)),
        intervalIntegral.integral_add (hsq_int.const_mul (1 / 2)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, intervalIntegral.integral_const_mul]
    rw [hsplit] at hmono
    rw [ceParams_T] at hjensen hmono ⊢
    have hj2 : (1 / 20000 : ℝ) * (μ - 1 / 2) ^ 2 ≤
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 / 10000 : ℝ),
          (p t .S * θ.lS t + p t .R * θ.lR t - 1 / 2) ^ 2 := by linarith
    linarith
  have hBud_eq : budgetTraj ceParams θ p ceParams.T =
      1 / 1000000 - (1 / 10000 : ℝ) * (1 - μ) - 10 * w := by
    have hcongr : ∫ t in (0 : ℝ)..ceParams.T, budgetDrift ceParams θ (p t) t =
        ∫ t in (0 : ℝ)..ceParams.T,
          (-(1 : ℝ) + (p t .S * θ.lS t + p t .R * θ.lR t) - 10 * (θ.v t * p t .S)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ceParams.hT.le] at ht
      have hsum := (hp_mem t ht).2
      rw [sum_healthState, hpI0 t ht] at hsum
      rw [budgetDrift_def, hpI0 t ht, ceParams_mS, ceParams_mI, ceParams_mR, ceParams_mv]
      linarith
    rw [budgetTraj_def, hcongr, intervalIntegral.integral_sub
        (intervalIntegrable_const.add hInt_SR) (hInt_vpS.const_mul 10),
      intervalIntegral.integral_add intervalIntegrable_const hInt_SR,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, ceParams_b0, ceParams_T]
    dsimp only [μ, W, w]; rw [ceParams_T]; ring
  rw [show principalCost ceParams cePolicyStar (minorEquilP ceParams cePolicyStar) =
      principalCost ceParams cePolicyStar pStar from rfl, hCostStar,
    show principalCost ceParams θ (minorEquilP ceParams θ) = principalCost ceParams θ p from rfl,
    principalCost_def]
  have hterm_nn : 0 ≤ principalTerminalCost ceParams (budgetTraj ceParams θ p ceParams.T) := by
    rw [principalTerminalCost_def]; exact mul_nonneg ceParams.hKb.le (sq_nonneg _)
  rcases le_total (19 / 20 : ℝ) μ with hμ | hμ
  · have hquad : (1 / 20000 : ℝ) * (19 / 20 - 1 / 2) ^ 2 ≤ (1 / 20000 : ℝ) * (μ - 1 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)
    have hV_le : (1 / 1000 : ℝ) * Vint ≤ 1 / 10000000 := by
      have : Vint ≤ 1 / 10000 := ceParams_T ▸ hV_b.2; linarith
    linarith
  · set B_alt : ℝ := 1 / 1000000 - (1 / 10000 : ℝ) * (1 - μ)
    have hBalt_le : B_alt ≤ -(4 / 1000000 : ℝ) := by
      have h12 : (1 / 200000 : ℝ) ≤ (1 / 10000 : ℝ) * (1 - μ) :=
        (by norm_num : (1 / 200000 : ℝ) = (1 / 10000 : ℝ) * (1 / 20 : ℝ)).trans_le
          (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
      exact (sub_le_sub_left h12 (1 / 1000000 : ℝ)).trans_eq (by norm_num)
    have hterm_ge : (1 / 10000 : ℝ) * (μ - 99 / 100) ^ 2 + (4 / 5 : ℝ) * w ≤
        principalTerminalCost ceParams (budgetTraj ceParams θ p ceParams.T) := by
      rw [principalTerminalCost_def, hBud_eq, min_eq_right (by linarith), ceParams_Kb]
      have hid : (10000 : ℝ) * (B_alt - 10 * w) ^ 2 =
          (1 / 10000 : ℝ) * (μ - 99 / 100) ^ 2 + 200000 * (-B_alt) * w + 1000000 * w ^ 2 := by
        dsimp only [B_alt]; ring
      have hw_term : (4 / 5 : ℝ) * w ≤ 200000 * (-B_alt) * w := by nlinarith
      nlinarith [sq_nonneg w]
    have hw_beat : (1 / 1000 : ℝ) * Vint ≤ (4 / 5 : ℝ) * w := by nlinarith
    have hcomplete : (1 / 20000 : ℝ) * (62 / 75 - 1 / 2) ^ 2 +
        (1 / 10000 : ℝ) * (62 / 75 - 99 / 100) ^ 2 ≤
        (1 / 20000 : ℝ) * (μ - 1 / 2) ^ 2 + (1 / 10000 : ℝ) * (μ - 99 / 100) ^ 2 := by
      have hid : (1 / 20000 : ℝ) * (μ - 1 / 2) ^ 2 + (1 / 10000 : ℝ) * (μ - 99 / 100) ^ 2 -
          ((1 / 20000 : ℝ) * (62 / 75 - 1 / 2) ^ 2 +
            (1 / 10000 : ℝ) * (62 / 75 - 99 / 100) ^ 2) = (3 / 20000 : ℝ) * (μ - 62 / 75) ^ 2 := by
        ring
      nlinarith [sq_nonneg (μ - 62 / 75)]
    linarith

/-- **Compiling Source Erratum Counterexample for Theorem 3.1 (`eq:smfe_control`)**:
for the positive admissible model `ceParams` (`IsShortMinorHorizon`, `IsShortAdjointHorizon`,
`IsShortConvexHorizon`, `IsRecommendedInterior`), the policy `cePolicyStar` is a global SMFE
(`IsSMFE ceParams cePolicyStar (minorEquilP ceParams)`) with interior minor response
`IsInteriorMinorResp ceParams cePolicyStar`, yet `cePolicyStar.v t = 0` everywhere while the
unconstrained `eq:smfe_control` formula for `v*` is strictly negative everywhere on
`[0, ceParams.T]`. -/
theorem counterexample_smfe_unconstrained_vac_neg :
    IsRecommendedInterior ceParams ∧
    IsShortMinorHorizon ceParams ∧
    IsShortAdjointHorizon ceParams ∧
    IsShortConvexHorizon ceParams ∧
    IsSMFE ceParams cePolicyStar (minorEquilP ceParams) ∧
    IsInteriorMinorResp ceParams cePolicyStar ∧
    ∀ t ∈ Icc 0 ceParams.T,
      cePolicyStar.v t = 0 ∧
      ceParams.barV + minorEquilP ceParams cePolicyStar t .S *
          (smfePhi ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)
              (minorEquilU ceParams cePolicyStar)
              (budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)) t .S -
            smfePhi ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)
              (minorEquilU ceParams cePolicyStar)
              (budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)) t .R) /
            ceParams.Kv -
          (minorEquilU ceParams cePolicyStar t .S - minorEquilU ceParams cePolicyStar t .R) *
            smfePsi ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)
              (minorEquilU ceParams cePolicyStar)
              (budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)) t .S /
            ceParams.Kv +
          ceParams.mv * minorEquilP ceParams cePolicyStar t .S *
            budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar) / ceParams.Kv <
        0 := by
  refine ⟨by rw [isRecommendedInterior_def, ceParams_barLS, ceParams_barLI, ceParams_barLR,
      ceParams_barV, ceParams_V]; norm_num,
    ceParams_shortMinor, ceParams_shortAdjoint, ceParams_shortConvex, isSMFE_cePolicyStar,
    ?_, ?_⟩
  · refine ⟨13 / 75, by norm_num, fun t ht => ?_⟩
    rw [ceParams_minorEquilP_cePolicyStar t ht]
    simp only [minorAlphaHatS_def, cePolicyStar_lS, stateDistMk_apply_I, mul_zero, zero_mul]
    norm_num
  · intro t ht
    refine ⟨rfl, ?_⟩
    have hpS : minorEquilP ceParams cePolicyStar t .S = 1 := by
      rw [ceParams_minorEquilP_cePolicyStar t ht]; rfl
    have hbud : budgetTraj ceParams cePolicyStar (minorEquilP ceParams cePolicyStar) ceParams.T =
        -(49 / 3000000 : ℝ) := by
      have heq : EqOn (fun s => budgetDrift ceParams cePolicyStar
          (minorEquilP ceParams cePolicyStar s) s) (fun _ => -(13 / 75 : ℝ))
          (Icc 0 ceParams.T) := fun s hs => by
        dsimp only
        rw [budgetDrift_def, ceParams_minorEquilP_cePolicyStar s hs, cePolicyStar_lS,
          cePolicyStar_lI, cePolicyStar_lR, cePolicyStar_v, ceParams_mS, ceParams_mI, ceParams_mR,
          ceParams_mv, stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R]
        ring
      rw [budgetTraj_def, intervalIntegral.integral_congr (fun s hs =>
        heq (by rwa [uIcc_of_le ceParams.hT.le] at hs)),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, ceParams_b0, ceParams_T]
      norm_num
    have hχ : budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar) =
        -(49 / 150 : ℝ) := by
      rw [budgetAdjoint_def, hbud, min_eq_right (by norm_num), ceParams_Kb]
      norm_num
    have hφ := norm_smfePhi_minorEquil_le isAdmissiblePolicy_cePolicyStar ceParams_shortAdjoint ht
    have hψ := norm_smfePsi_minorEquil_le isAdmissiblePolicy_cePolicyStar ceParams_shortAdjoint ht
    have hφSR : |smfePhi ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)
        (minorEquilU ceParams cePolicyStar)
        (budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)) t .S -
        smfePhi ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)
        (minorEquilU ceParams cePolicyStar)
        (budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)) t .R| ≤
        1 / 4 := by
      have h1 := (abs_coord_le_norm (smfePhi ceParams cePolicyStar
        (minorEquilP ceParams cePolicyStar) (minorEquilU ceParams cePolicyStar)
        (budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)) t) .S).trans hφ
      have h2 := (abs_coord_le_norm (smfePhi ceParams cePolicyStar
        (minorEquilP ceParams cePolicyStar) (minorEquilU ceParams cePolicyStar)
        (budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)) t) .R).trans hφ
      exact (abs_sub _ _).trans (by linarith [ceParams_barPhi_le])
    have huS := minorEquilU_mem_barU isAdmissiblePolicy_cePolicyStar ht .S
    have huR := minorEquilU_mem_barU isAdmissiblePolicy_cePolicyStar ht .R
    have hu_sub : |minorEquilU ceParams cePolicyStar t .S -
        minorEquilU ceParams cePolicyStar t .R| ≤ barU ceParams :=
      abs_le.mpr ⟨by linarith [huS.1, huR.2], by linarith [huS.2, huR.1]⟩
    have hψS : |smfePsi ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)
        (minorEquilU ceParams cePolicyStar)
        (budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)) t .S| ≤ 1 := by
      have h1 := (abs_coord_le_norm (smfePsi ceParams cePolicyStar
        (minorEquilP ceParams cePolicyStar) (minorEquilU ceParams cePolicyStar)
        (budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)) t) .S).trans hψ
      linarith [ceParams_barPsi_le]
    have hprod : |(minorEquilU ceParams cePolicyStar t .S -
        minorEquilU ceParams cePolicyStar t .R) *
        smfePsi ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)
        (minorEquilU ceParams cePolicyStar)
        (budgetAdjoint ceParams cePolicyStar (minorEquilP ceParams cePolicyStar)) t .S| ≤
        1 / 10000 := by
      rw [abs_mul]
      have hU : barU ceParams = 1 / 10000 := by
        simp only [barU_def, ceParams_cI, ceParams_T]; norm_num
      rw [hU] at hu_sub
      exact (mul_le_mul hu_sub hψS (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    rw [hpS, hχ, ceParams_Kv, ceParams_barV, ceParams_mv]
    rw [hχ] at hφSR hprod
    norm_num
    linarith [(abs_le.mp hφSR).2, (abs_le.mp hprod).1]

end Papers.arxiv_2609_19641
