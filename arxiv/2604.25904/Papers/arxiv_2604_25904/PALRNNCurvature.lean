module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Herz, Daniel Durstewitz, Georgia
   Koppe, "Teacher Forcing as Generalized Bayes: Optimization Geometry Mismatch in Switching
   Surrogates for Chaotic Dynamics", arXiv:2604.25904 (v1), https://arxiv.org/abs/2604.25904v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25904.ITFCurvature
public import Papers.arxiv_2604_25904.LouisSwitching
public import Papers.arxiv_2604_25904.MatrixMismatch

/-!
# PAL-RNN Graphical-Model Factorization, RBPF Louis Estimator, and Curvature Mismatch Synthesis

End-to-end synthesis on `DriftParamVec M` (`p = M + M^2 + M`) connecting the probabilistic AL-RNN
(PAL-RNN) directed graphical model (`fig:s:palrnn_graphical_model`), per-step complete-data drift
scores and informations, the Monte Carlo Rao–Blackwellized particle smoother Louis estimator
(`alg:rbpf-louis`), and the curvature-mismatch diagnostics comparing `itfFisherMatrix` against
observed information for `arXiv:2604.25904v1` under standard Lean axioms.

## Main declarations

* `palrnnStepTransitionDensity`, `palrnnStepGateProb`, `palrnnStepObsDensity`,
  `palrnnTrajectoryJointDensity`: PAL-RNN conditional Bayesian network densities on `DriftParamVec`.
* `palrnnStepDriftScore`, `palrnnStepDriftInfo`, `palrnnTrajectory_drift_score_eq_sum`,
  `palrnnTrajectory_drift_info_eq_sum`: complete-data drift score and information factorization
  independent of fixed initial-state, observation-noise, and probit-gate factors.
* `rbpfCompleteInfoEst`, `rbpfScoreCovEst`, `rbpfLouisObsInfoEst`, `posSemidef_rbpfScoreCovEst`,
  `missingInfoRatio_rbpfLouisObsInfoEst_mem_Icc`: Monte Carlo Louis estimator over `S` smoothed
  trajectories and `[0, 1]` missing-information ratio bound.
* `posDef_ridgeSymm_itfFisherMatrix`, `alrnn_itf_vs_palrnn_curvatureGap_pos`: end-to-end
  ridge-stabilized positive definiteness and switching-ambiguity curvature-gap positivity on
  `DriftParamVec M`.

## Source correspondence

* `eq:ssmtransition`, `eq:probit`, `eq:louis`, `eq:gap` (`paper_main.tex`):
  `palrnnStepTransitionDensity`, `palrnnStepGateProb`, `alrnn_itf_vs_palrnn_curvatureGap_pos`.
* `sec:s:rbpf_louis_details`, `fig:s:palrnn_graphical_model`, `alg:rbpf-louis`,
  `sec:s:matrix_mismatch` (`paper_appendix.tex`): `palrnnTrajectoryJointDensity`,
  `palrnnTrajectory_drift_score_eq_sum`, `palrnnTrajectory_drift_info_eq_sum`,
  `rbpfLouisObsInfoEst`, `posDef_ridgeSymm_itfFisherMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_25904

open InformationTheory PaperLib.InformationTheory Matrix ProbabilityTheory
open scoped NNReal Topology

/-! ### 1. PAL-RNN directed graphical model and drift-block complete-data factorization -/

section PALRNNGraphicalModel

variable {N M P : ℕ}

/-- Conditional isotropic Gaussian state-transition density
$p_{\bm\theta}(\bm z_{t+1} \mid \bm z_t, \bm c_t)$ on `DriftParamVec M`. -/
noncomputable def palrnnStepTransitionDensity (hPM : P ≤ M) (σProc : ℝ) (θVec : DriftParamVec M)
    (zt : Fin M → ℝ) (ct : SwitchingCode P) (zNext : Fin M → ℝ) : ℝ :=
  ∏ i : Fin M, gaussianPDFReal (regimeStep (paramsOfVec M P θVec) hPM ct zt i)
    (NNReal.mk (σProc ^ 2) (sq_nonneg σProc)) (zNext i)

theorem palrnnStepTransitionDensity_def (hPM : P ≤ M) (σProc : ℝ) (θVec : DriftParamVec M)
    (zt : Fin M → ℝ) (ct : SwitchingCode P) (zNext : Fin M → ℝ) :
    palrnnStepTransitionDensity hPM σProc θVec zt ct zNext =
      ∏ i : Fin M, gaussianPDFReal (regimeStep (paramsOfVec M P θVec) hPM ct zt i)
        (NNReal.mk (σProc ^ 2) (sq_nonneg σProc)) (zNext i) := by rfl

/-- Strict positivity of `palrnnStepTransitionDensity` when `σProc ≠ 0`. -/
theorem palrnnStepTransitionDensity_pos (hPM : P ≤ M) {σProc : ℝ} (hσ : σProc ≠ 0)
    (θVec : DriftParamVec M) (zt : Fin M → ℝ) (ct : SwitchingCode P) (zNext : Fin M → ℝ) :
    0 < palrnnStepTransitionDensity hPM σProc θVec zt ct zNext := by
  rw [palrnnStepTransitionDensity_def]
  refine Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos _ _ _ ?_
  exact fun h ↦ pow_ne_zero 2 hσ (congrArg Subtype.val h)

/-- Factorized state-dependent probit gate probability $p(\bm c_t \mid \bm z_t)$. -/
noncomputable def palrnnStepGateProb (hPM : P ≤ M) (σg : ℝ) (zt : Fin M → ℝ)
    (ct : SwitchingCode P) : ℝ :=
  ∏ j : Fin P, if ct j then probitGateProb σg (zt ⟨M - P + j.val, by omega⟩)
    else 1 - probitGateProb σg (zt ⟨M - P + j.val, by omega⟩)

theorem palrnnStepGateProb_def (hPM : P ≤ M) (σg : ℝ) (zt : Fin M → ℝ) (ct : SwitchingCode P) :
    palrnnStepGateProb hPM σg zt ct =
      ∏ j : Fin P, if ct j then probitGateProb σg (zt ⟨M - P + j.val, by omega⟩)
        else 1 - probitGateProb σg (zt ⟨M - P + j.val, by omega⟩) := by rfl

/-- Strict positivity of `palrnnStepGateProb` for every gate code and state. -/
theorem palrnnStepGateProb_pos (hPM : P ≤ M) (σg : ℝ) (zt : Fin M → ℝ) (ct : SwitchingCode P) :
    0 < palrnnStepGateProb hPM σg zt ct := by
  rw [palrnnStepGateProb_def]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hmem := probitGateProb_mem_Ioo σg (zt ⟨M - P + j.val, by omega⟩)
  split_ifs
  · exact hmem.1
  · linarith [hmem.2]

/-- Conditional isotropic Gaussian observation density $p(\bm x_t \mid \bm z_t)$. -/
noncomputable def palrnnStepObsDensity (hNM : N ≤ M) (σObs : ℝ) (zt : Fin M → ℝ)
    (xt : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, gaussianPDFReal ((obsProj hNM *ᵥ zt) i)
    (NNReal.mk (σObs ^ 2) (sq_nonneg σObs)) (xt i)

theorem palrnnStepObsDensity_def (hNM : N ≤ M) (σObs : ℝ) (zt : Fin M → ℝ) (xt : Fin N → ℝ) :
    palrnnStepObsDensity hNM σObs zt xt =
      ∏ i : Fin N, gaussianPDFReal ((obsProj hNM *ᵥ zt) i)
        (NNReal.mk (σObs ^ 2) (sq_nonneg σObs)) (xt i) := by
  rfl

/-- Strict positivity of `palrnnStepObsDensity` when `σObs ≠ 0`. -/
theorem palrnnStepObsDensity_pos (hNM : N ≤ M) {σObs : ℝ} (hσ : σObs ≠ 0) (zt : Fin M → ℝ)
    (xt : Fin N → ℝ) : 0 < palrnnStepObsDensity hNM σObs zt xt := by
  rw [palrnnStepObsDensity_def]
  refine Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos _ _ _ ?_
  exact fun h ↦ pow_ne_zero 2 hσ (congrArg Subtype.val h)

/-- Parameter-independent prior, emission, and probit-gate factor in the PAL-RNN directed graphical
model over a length-`T` trajectory. -/
noncomputable def palrnnTrajectoryFixedFactor (hNM : N ≤ M) (hPM : P ≤ M) (pInit : ℝ)
    (σObs σg : ℝ) (x : ℕ → Fin N → ℝ) (z : ℕ → Fin M → ℝ) (c : ℕ → SwitchingCode P) (T : ℕ) : ℝ :=
  pInit * (∏ t ∈ Finset.Icc 1 T, palrnnStepObsDensity hNM σObs (z t) (x t)) *
    (∏ t ∈ Finset.Icc 1 (T - 1), palrnnStepGateProb hPM σg (z t) (c t))

theorem palrnnTrajectoryFixedFactor_def (hNM : N ≤ M) (hPM : P ≤ M) (pInit : ℝ) (σObs σg : ℝ)
    (x : ℕ → Fin N → ℝ) (z : ℕ → Fin M → ℝ) (c : ℕ → SwitchingCode P) (T : ℕ) :
    palrnnTrajectoryFixedFactor hNM hPM pInit σObs σg x z c T =
      pInit * (∏ t ∈ Finset.Icc 1 T, palrnnStepObsDensity hNM σObs (z t) (x t)) *
        (∏ t ∈ Finset.Icc 1 (T - 1), palrnnStepGateProb hPM σg (z t) (c t)) := by rfl

/-- Full PAL-RNN directed graphical model joint density $p_{\bm\theta}(\bm x_{1:T}, \bm z_{1:T},
\bm c_{1:T-1})$ with shared drift parameters `θVec : DriftParamVec M`. -/
noncomputable def palrnnTrajectoryJointDensity (hNM : N ≤ M) (hPM : P ≤ M) (pInit : ℝ)
    (σProc σObs σg : ℝ) (θVec : DriftParamVec M) (x : ℕ → Fin N → ℝ) (z : ℕ → Fin M → ℝ)
    (c : ℕ → SwitchingCode P) (T : ℕ) : ℝ :=
  palrnnTrajectoryFixedFactor hNM hPM pInit σObs σg x z c T *
    ∏ t ∈ Finset.Icc 1 (T - 1), palrnnStepTransitionDensity hPM σProc θVec (z t) (c t) (z (t + 1))

theorem palrnnTrajectoryJointDensity_def (hNM : N ≤ M) (hPM : P ≤ M) (pInit : ℝ)
    (σProc σObs σg : ℝ) (θVec : DriftParamVec M) (x : ℕ → Fin N → ℝ) (z : ℕ → Fin M → ℝ)
    (c : ℕ → SwitchingCode P) (T : ℕ) :
    palrnnTrajectoryJointDensity hNM hPM pInit σProc σObs σg θVec x z c T =
      palrnnTrajectoryFixedFactor hNM hPM pInit σObs σg x z c T *
        ∏ t ∈ Finset.Icc 1 (T - 1),
          palrnnStepTransitionDensity hPM σProc θVec (z t) (c t) (z (t + 1)) := by rfl

/-- Per-step complete-data drift score contribution $\bm s_t(\bm\theta)$. -/
noncomputable def palrnnStepDriftScore (hPM : P ≤ M) (σProc : ℝ) (θVec : DriftParamVec M)
    (zt : Fin M → ℝ) (ct : SwitchingCode P) (zNext : Fin M → ℝ) : DriftParamVec M :=
  logDensityScoreVec (fun v ↦ palrnnStepTransitionDensity hPM σProc v zt ct zNext) θVec

theorem palrnnStepDriftScore_def (hPM : P ≤ M) (σProc : ℝ) (θVec : DriftParamVec M)
    (zt : Fin M → ℝ) (ct : SwitchingCode P) (zNext : Fin M → ℝ) :
    palrnnStepDriftScore hPM σProc θVec zt ct zNext =
      logDensityScoreVec (fun v ↦ palrnnStepTransitionDensity hPM σProc v zt ct zNext) θVec := by
  rfl

/-- Per-step complete-data drift observed-information contribution
$\bm{\mathcal I}_{\mathrm{comp},t}(\bm\theta)$. -/
noncomputable def palrnnStepDriftInfo (hPM : P ≤ M) (σProc : ℝ) (θVec : DriftParamVec M)
    (zt : Fin M → ℝ) (ct : SwitchingCode P) (zNext : Fin M → ℝ) :
    Matrix (Fin (driftParamDim M)) (Fin (driftParamDim M)) ℝ :=
  observedInfoMatrix (fun v ↦ palrnnStepTransitionDensity hPM σProc v zt ct zNext) θVec

theorem palrnnStepDriftInfo_def (hPM : P ≤ M) (σProc : ℝ) (θVec : DriftParamVec M)
    (zt : Fin M → ℝ) (ct : SwitchingCode P) (zNext : Fin M → ℝ) :
    palrnnStepDriftInfo hPM σProc θVec zt ct zNext =
      observedInfoMatrix (fun v ↦ palrnnStepTransitionDensity hPM σProc v zt ct zNext) θVec := by
  rfl

private lemma contDiff_finset_prod {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → E → ℝ} {n : WithTop ℕ∞} (hf : ∀ a ∈ s, ContDiff ℝ n (f a)) :
    ContDiff ℝ n (fun x ↦ ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ n fun _ : E ↦ (1 : ℝ))
  | @insert a s ha ih =>
    have hmul : (fun x ↦ ∏ b ∈ insert a s, f b x) = fun x ↦ f a x * ∏ b ∈ s, f b x :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma differentiableAt_finset_prod {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → E → ℝ} {x : E} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hmul : (fun y ↦ ∏ b ∈ insert a s, f b y) = fun y ↦ f a y * ∏ b ∈ s, f b y :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma contDiffAt_finset_prod {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → E → ℝ} {x : E} {n : WithTop ℕ∞}
    (hf : ∀ a ∈ s, ContDiffAt ℝ n (f a) x) :
    ContDiffAt ℝ n (fun y ↦ ∏ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
  | @insert a s ha ih =>
    have hmul : (fun y ↦ ∏ b ∈ insert a s, f b y) = fun y ↦ f a y * ∏ b ∈ s, f b y :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma contDiff_palrnnStepTransitionDensity (hPM : P ≤ M) (σProc : ℝ) (zt : Fin M → ℝ)
    (ct : SwitchingCode P) (zNext : Fin M → ℝ) :
    ContDiff ℝ 2
      (fun v : DriftParamVec M ↦ palrnnStepTransitionDensity hPM σProc v zt ct zNext) := by
  rw [funext fun v ↦ palrnnStepTransitionDensity_def hPM σProc v zt ct zNext]
  refine contDiff_finset_prod Finset.univ fun i _ ↦ ?_
  have hdef : (fun v : DriftParamVec M ↦ gaussianPDFReal
      (regimeStep (paramsOfVec M P v) hPM ct zt i)
      (NNReal.mk (σProc ^ 2) (sq_nonneg σProc)) (zNext i)) =
      fun v ↦ (Real.sqrt (2 * Real.pi * σProc ^ 2))⁻¹ *
        Real.exp (-(zNext i - regimeStep (paramsOfVec M P v) hPM ct zt i) ^ 2 /
          (2 * σProc ^ 2)) :=
    funext fun v ↦ by rw [gaussianPDFReal_def]; rfl
  rw [hdef]
  have hlin : ContDiff ℝ 2 (fun v : DriftParamVec M ↦
      regimeStep (paramsOfVec M P v) hPM ct zt i) := by
    simp only [regimeStep_apply, mulVec, dotProduct, regimeMatrix_apply, paramsOfVec_a,
      paramsOfVec_W, paramsOfVec_h]
    refine ContDiff.add (ContDiff.sum fun x _ ↦ ?_) (by fun_prop)
    split_ifs <;> fun_prop
  fun_prop

private lemma logDensityScoreVec_finset_prod {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) {f : α → (ι → ℝ) → ℝ} {θ : ι → ℝ}
    (hd : ∀ a ∈ s, DifferentiableAt ℝ (f a) θ) (h0 : ∀ a ∈ s, f a θ ≠ 0) :
    logDensityScoreVec (fun θ' ↦ ∏ a ∈ s, f a θ') θ =
      ∑ a ∈ s, logDensityScoreVec (f a) θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i
    simp [logDensityScoreVec_apply, logDensityScore_apply]
  | @insert a s ha ih =>
    have hda : DifferentiableAt ℝ (f a) θ := hd a (Finset.mem_insert_self a s)
    have hds : DifferentiableAt ℝ (fun θ' ↦ ∏ b ∈ s, f b θ') θ :=
      differentiableAt_finset_prod s fun b hb ↦ hd b (Finset.mem_insert_of_mem hb)
    have h0a : f a θ ≠ 0 := h0 a (Finset.mem_insert_self a s)
    have h0s : (∏ b ∈ s, f b θ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb)
    have hmul : (fun θ' ↦ ∏ b ∈ insert a s, f b θ') = fun θ' ↦ f a θ' * ∏ b ∈ s, f b θ' :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [hmul, logDensityScoreVec_mul hda hds h0a h0s, Finset.sum_insert ha,
      ih (fun b hb ↦ hd b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))]

private lemma observedInfoMatrix_finset_prod {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) {f : α → (ι → ℝ) → ℝ} {θ : ι → ℝ}
    (hc : ∀ a ∈ s, ContDiffAt ℝ 2 (f a) θ) (h0 : ∀ a ∈ s, f a θ ≠ 0) :
    observedInfoMatrix (fun θ' ↦ ∏ a ∈ s, f a θ') θ =
      ∑ a ∈ s, observedInfoMatrix (f a) θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    simp [observedInfoMatrix_apply, observedInfoBilin_apply]
  | @insert a s ha ih =>
    have hca : ContDiffAt ℝ 2 (f a) θ := hc a (Finset.mem_insert_self a s)
    have hcs : ContDiffAt ℝ 2 (fun θ' ↦ ∏ b ∈ s, f b θ') θ :=
      contDiffAt_finset_prod s fun b hb ↦ hc b (Finset.mem_insert_of_mem hb)
    have h0a : f a θ ≠ 0 := h0 a (Finset.mem_insert_self a s)
    have h0s : (∏ b ∈ s, f b θ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb)
    have hmul : (fun θ' ↦ ∏ b ∈ insert a s, f b θ') = fun θ' ↦ f a θ' * ∏ b ∈ s, f b θ' :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [hmul, observedInfoMatrix_mul hca hcs h0a h0s, Finset.sum_insert ha,
      ih (fun b hb ↦ hc b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))]

/-- Complete-data drift score of the PAL-RNN graphical model equals $\sum_{t=1}^{T-1} \bm s_t$,
independent of the fixed initialization, observation-noise, and probit-gate factors. -/
theorem palrnnTrajectory_drift_score_eq_sum (hNM : N ≤ M) (hPM : P ≤ M) {pInit σProc σObs : ℝ}
    (hpInit : pInit ≠ 0) (hσProc : σProc ≠ 0) (hσObs : σObs ≠ 0) (σg : ℝ) (θVec : DriftParamVec M)
    (x : ℕ → Fin N → ℝ) (z : ℕ → Fin M → ℝ) (c : ℕ → SwitchingCode P) (T : ℕ) :
    logDensityScoreVec (fun v ↦
        palrnnTrajectoryJointDensity hNM hPM pInit σProc σObs σg v x z c T) θVec =
      ∑ t ∈ Finset.Icc 1 (T - 1), palrnnStepDriftScore hPM σProc θVec (z t) (c t) (z (t + 1)) := by
  have hfix : palrnnTrajectoryFixedFactor hNM hPM pInit σObs σg x z c T ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpInit (Finset.prod_ne_zero_iff.mpr fun t _ ↦
      (palrnnStepObsDensity_pos hNM hσObs (z t) (x t)).ne'))
      (Finset.prod_ne_zero_iff.mpr fun t _ ↦ (palrnnStepGateProb_pos hPM σg (z t) (c t)).ne')
  have hev : ∀ᶠ v in 𝓝 θVec,
      (∏ t ∈ Finset.Icc 1 (T - 1),
        palrnnStepTransitionDensity hPM σProc v (z t) (c t) (z (t + 1))) ≠ 0 :=
    Filter.Eventually.of_forall fun v ↦ Finset.prod_ne_zero_iff.mpr fun t _ ↦
      (palrnnStepTransitionDensity_pos hPM hσProc v (z t) (c t) (z (t + 1))).ne'
  rw [funext fun v ↦ palrnnTrajectoryJointDensity_def hNM hPM pInit σProc σObs σg v x z c T,
    logDensityScoreVec_const_mul hfix hev,
    logDensityScoreVec_finset_prod (Finset.Icc 1 (T - 1))
      (fun t _ ↦ ((contDiff_palrnnStepTransitionDensity hPM σProc (z t) (c t)
        (z (t + 1))).contDiffAt.differentiableAt (by decide)))
      (fun t _ ↦ (palrnnStepTransitionDensity_pos hPM hσProc θVec (z t) (c t) (z (t + 1))).ne')]
  rfl

/-- Complete-data drift observed information of the PAL-RNN graphical model equals
$\sum_{t=1}^{T-1} \bm{\mathcal I}_{\mathrm{comp},t}$, independent of fixed noise/gate factors. -/
theorem palrnnTrajectory_drift_info_eq_sum (hNM : N ≤ M) (hPM : P ≤ M) {pInit σProc σObs : ℝ}
    (hpInit : pInit ≠ 0) (hσProc : σProc ≠ 0) (hσObs : σObs ≠ 0) (σg : ℝ) (θVec : DriftParamVec M)
    (x : ℕ → Fin N → ℝ) (z : ℕ → Fin M → ℝ) (c : ℕ → SwitchingCode P) (T : ℕ) :
    observedInfoMatrix (fun v ↦
        palrnnTrajectoryJointDensity hNM hPM pInit σProc σObs σg v x z c T) θVec =
      ∑ t ∈ Finset.Icc 1 (T - 1), palrnnStepDriftInfo hPM σProc θVec (z t) (c t) (z (t + 1)) := by
  have hfix : palrnnTrajectoryFixedFactor hNM hPM pInit σObs σg x z c T ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpInit (Finset.prod_ne_zero_iff.mpr fun t _ ↦
      (palrnnStepObsDensity_pos hNM hσObs (z t) (x t)).ne'))
      (Finset.prod_ne_zero_iff.mpr fun t _ ↦ (palrnnStepGateProb_pos hPM σg (z t) (c t)).ne')
  have hev : ∀ᶠ v in 𝓝 θVec,
      (∏ t ∈ Finset.Icc 1 (T - 1),
        palrnnStepTransitionDensity hPM σProc v (z t) (c t) (z (t + 1))) ≠ 0 :=
    Filter.Eventually.of_forall fun v ↦ Finset.prod_ne_zero_iff.mpr fun t _ ↦
      (palrnnStepTransitionDensity_pos hPM hσProc v (z t) (c t) (z (t + 1))).ne'
  rw [funext fun v ↦ palrnnTrajectoryJointDensity_def hNM hPM pInit σProc σObs σg v x z c T,
    observedInfoMatrix_const_mul hfix hev,
    observedInfoMatrix_finset_prod (Finset.Icc 1 (T - 1))
      (fun t _ ↦ (contDiff_palrnnStepTransitionDensity hPM σProc (z t) (c t)
        (z (t + 1))).contDiffAt)
      (fun t _ ↦ (palrnnStepTransitionDensity_pos hPM hσProc θVec (z t) (c t) (z (t + 1))).ne')]
  rfl

end PALRNNGraphicalModel

/-! ### 2. RBPF Louis Monte Carlo estimator and end-to-end curvature-mismatch synthesis -/

section RBPFLouisAndSynthesis

/-- Empirical complete-data information estimate
$\widehat{\mathbb E}[\bm{\mathcal I}_{\mathrm{comp}}]$ averaged over `S` smoothed trajectories. -/
noncomputable def rbpfCompleteInfoEst {S : ℕ} {ι : Type*}
    (IcompStep : Fin S → ℕ → Matrix ι ι ℝ) (T : ℕ) : Matrix ι ι ℝ :=
  (S : ℝ)⁻¹ • ∑ s : Fin S, ∑ t ∈ Finset.Icc 1 (T - 1), IcompStep s t

theorem rbpfCompleteInfoEst_def {S : ℕ} {ι : Type*} (IcompStep : Fin S → ℕ → Matrix ι ι ℝ)
    (T : ℕ) : rbpfCompleteInfoEst IcompStep T =
      (S : ℝ)⁻¹ • ∑ s : Fin S, ∑ t ∈ Finset.Icc 1 (T - 1), IcompStep s t := by rfl

/-- Empirical score covariance estimate $\widehat{\mathrm{Cov}}(\sum_{t=1}^{T-1} \bm s_t)$ across
`S` smoothed RBPF trajectories. -/
noncomputable def rbpfScoreCovEst {S : ℕ} {ι : Type*}
    (scoreStep : Fin S → ℕ → ι → ℝ) (T : ℕ) : Matrix ι ι ℝ :=
  let totalScore (s : Fin S) : ι → ℝ := ∑ t ∈ Finset.Icc 1 (T - 1), scoreStep s t
  let meanScore : ι → ℝ := (S : ℝ)⁻¹ • ∑ s : Fin S, totalScore s
  (S : ℝ)⁻¹ • ∑ s : Fin S, Matrix.vecMulVec (totalScore s - meanScore) (totalScore s - meanScore)

theorem rbpfScoreCovEst_def {S : ℕ} {ι : Type*} (scoreStep : Fin S → ℕ → ι → ℝ) (T : ℕ) :
    rbpfScoreCovEst scoreStep T =
      let totalScore (s : Fin S) : ι → ℝ := ∑ t ∈ Finset.Icc 1 (T - 1), scoreStep s t
      let meanScore : ι → ℝ := (S : ℝ)⁻¹ • ∑ s : Fin S, totalScore s
      (S : ℝ)⁻¹ • ∑ s : Fin S,
        Matrix.vecMulVec (totalScore s - meanScore) (totalScore s - meanScore) := by rfl

/-- RBPF/Louis observed-information estimator $\bm{\widehat{\mathcal I}}_{\mathrm{obs}} =
\widehat{\mathbb E}[\bm{\mathcal I}_{\mathrm{comp}}] - \widehat{\mathrm{Cov}}(\sum_t \bm s_t)$. -/
noncomputable def rbpfLouisObsInfoEst {S : ℕ} {ι : Type*}
    (IcompStep : Fin S → ℕ → Matrix ι ι ℝ) (scoreStep : Fin S → ℕ → ι → ℝ) (T : ℕ) :
    Matrix ι ι ℝ :=
  rbpfCompleteInfoEst IcompStep T - rbpfScoreCovEst scoreStep T

theorem rbpfLouisObsInfoEst_def {S : ℕ} {ι : Type*} (IcompStep : Fin S → ℕ → Matrix ι ι ℝ)
    (scoreStep : Fin S → ℕ → ι → ℝ) (T : ℕ) :
    rbpfLouisObsInfoEst IcompStep scoreStep T =
      rbpfCompleteInfoEst IcompStep T - rbpfScoreCovEst scoreStep T := by rfl

/-- Positive semidefiniteness of the RBPF empirical missing-information covariance matrix. -/
theorem posSemidef_rbpfScoreCovEst {S : ℕ} {ι : Type*} [Finite ι]
    (scoreStep : Fin S → ℕ → ι → ℝ) (T : ℕ) :
    (rbpfScoreCovEst scoreStep T).PosSemidef := by
  rw [rbpfScoreCovEst_def]
  refine (Matrix.posSemidef_sum Finset.univ fun s _ ↦ ?_).smul
    (inv_nonneg.mpr (Nat.cast_nonneg S))
  have h := Matrix.posSemidef_vecMulVec_self_star
    ((∑ t ∈ Finset.Icc 1 (T - 1), scoreStep s t) -
      (S : ℝ)⁻¹ • ∑ s' : Fin S, ∑ t ∈ Finset.Icc 1 (T - 1), scoreStep s' t)
  rwa [star_trivial] at h

/-- The missing-information ratio of the RBPF Louis estimator lies in `[0, 1]` whenever the
observed-information estimate is positive semidefinite and the complete-data trace is positive. -/
theorem missingInfoRatio_rbpfLouisObsInfoEst_mem_Icc {S : ℕ} {ι : Type*} [Fintype ι]
    {IcompStep : Fin S → ℕ → Matrix ι ι ℝ} {scoreStep : Fin S → ℕ → ι → ℝ}
    {T : ℕ} (hObs : (rbpfLouisObsInfoEst IcompStep scoreStep T).PosSemidef)
    (hTr : 0 < (rbpfCompleteInfoEst IcompStep T).trace) :
    missingInfoRatio (rbpfLouisObsInfoEst IcompStep scoreStep T)
      (rbpfCompleteInfoEst IcompStep T) ∈ Set.Icc 0 1 := by
  refine missingInfoRatio_mem_Icc hObs ?_ hTr
  rw [rbpfLouisObsInfoEst_def, sub_sub_cancel]
  exact posSemidef_rbpfScoreCovEst scoreStep T

/-- Ridge-stabilized `itfFisherMatrix` on `DriftParamVec M` is strictly positive definite for
every `μ > 0`, enabling well-posed generalized eigenvalue and `logDetGap` comparison. -/
theorem posDef_ridgeSymm_itfFisherMatrix {N M P : ℕ} (hNM : N ≤ M) (hPM : P ≤ M)
    (θ : ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) (σ : ℝ) (T : ℕ)
    {μ : ℝ} (hμ : 0 < μ) :
    (ridgeSymm (itfFisherMatrix hNM hPM θ τ z₁ x σ T) μ).PosDef :=
  posDef_ridgeSymm_of_posSemidef (posSemidef_itfFisherMatrix hNM hPM θ τ z₁ x σ T) hμ

/-- End-to-end switching-ambiguity curvature-gap theorem on `DriftParamVec M`: when two plausible
switching code paths `c₁, c₂ : SwitchingCode P` disagree in complete-data drift score and
complete-data trace does not exceed `T * tr(itfFisherMatrix)`, `curvatureGap` is strictly positive.
-/
theorem alrnn_itf_vs_palrnn_curvatureGap_pos {N M P T : ℕ} (hNM : N ≤ M) (hPM : P ≤ M)
    (θ : ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) (σ : ℝ)
    {q : DriftParamVec M → SwitchingCode P → ℝ} (hT : 0 < T)
    (hq : ∀ c, ContDiffAt ℝ 2 (fun v ↦ q v c) (vecOfParams θ))
    (hq0 : ∀ c, 0 < q (vecOfParams θ) c)
    (hm : 0 < marginalDensity q (vecOfParams θ)) {c₁ c₂ : SwitchingCode P}
    (hc₁ : 0 < latentPosteriorWeight q (vecOfParams θ) c₁)
    (hc₂ : 0 < latentPosteriorWeight q (vecOfParams θ) c₂)
    (hne : logDensityScoreVec (fun v ↦ q v c₁) (vecOfParams θ) ≠
      logDensityScoreVec (fun v ↦ q v c₂) (vecOfParams θ))
    (hObsPos : 0 < (observedInfoMatrix (marginalDensity q) (vecOfParams θ)).trace)
    (hItfDom : (expectedCompleteInfoMatrix q (vecOfParams θ)).trace ≤
      (T : ℝ) * (itfFisherMatrix hNM hPM θ τ z₁ x σ T).trace) :
    0 < curvatureGap (itfFisherMatrix hNM hPM θ τ z₁ x σ T)
      (observedInfoMatrix (marginalDensity q) (vecOfParams θ)) T :=
  curvatureGap_switchingCode_pos_of_score_ne hT hq hq0 hm hc₁ hc₂ hne hObsPos hItfDom

end RBPFLouisAndSynthesis

end Papers.arxiv_2604_25904
