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

public import Papers.arxiv_2604_25904.Defs
public import PaperLib.InformationTheory.FisherInformation.LouisIdentity
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Filtering.InnovationLikelihood
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Two-State Louis Mechanism, Probit PAL-RNN Filtering, Diagnostics, and SAEM Invariance

Probabilistic switching surrogate (PAL-RNN) machinery, state- and parameter-dependent two-state
Louis decompositions, probit gating and integrated-probit expectation, the switching AR(1) model,
RBPF diagnostics (ESS, code entropy, MIR), windowed evidence, QoIs ($D_{\mathrm{stsp}}$ and
Benettin QR Lyapunov spectrum), and `calib` SAEM invariance for `arXiv:2604.25904v1` under
standard Lean axioms.

## Main declarations

* `twoStateJointDensity`, `twoStateMarginalDensity`, `twoStateGatePostProb`,
  `twoStateMissingInfo`, `louis_missing_state_dependent_gate`,
  `louis_twoState_thetaDependent_gate`, `exists_thetaDependent_gate_ne_driftOnly`.
* `probitGateProb`, `integral_probitGateProb_gaussianReal`, `switchingAR1PostProb`,
  `bernoulliEntropyBits`, `switchingAR1MeanEntropyBits`, `switchingAR1_step_observedInfo`.
* `palrnnCondKalmanCovStep`, `palrnnStepLogPredictive`, `rbpfESS`, `empiricalCodePMF`,
  `codeEntropyBits`, `meanCodeEntropyBits`, `missingInfoRatio`, `rbpfWindowZ`, `windowedEvidence`,
  `laplaceSmoothedDist`, `stateSpaceDiv`, `benettinLyapunovDisc`, `PALRNNParams`, `SAEMConfig`,
  `saemUpdateStep`, `saemUpdateIter`, `saemUpdateIter_calib_drift_eq`.

## Source correspondence

* `prop:s:louis_missing_state_dependent_gate`, `eq:s:2switch_state_dependent`, `sec:s:louis_toy`,
  `eq:ssmtransition`, `eq:probit`, `eq:louis`, `eq:rbpf_ess`, `eq:a2:evidence`,
  `sec:s:rbpf_louis_details`, `sec:s:saem_details`, `sec:s:repro_and_metrics`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2604_25904
open Filter MeasureTheory ProbabilityTheory Matrix InformationTheory PaperLib.InformationTheory
open scoped Topology ENNReal NNReal

/-! ### 1. State-dependent two-state Louis missing-information mechanism -/

section BasicTwoState
variable {X ι : Type*} (π : X → Fin 2 → ℝ) (pCond : (ι → ℝ) → X → Fin 2 → ℝ) (θ : ι → ℝ) (x : X)
/-- Factored joint density `π(c | x) p_θ(x | c)` for a `θ`-independent binary gate `c : Fin 2`. -/
def twoStateJointDensity (c : Fin 2) : ℝ := π x c * pCond θ x c
theorem twoStateJointDensity_def :
    twoStateJointDensity π pCond θ x = fun c ↦ π x c * pCond θ x c := by rfl
@[simp, grind =] theorem twoStateJointDensity_apply (c : Fin 2) :
    twoStateJointDensity π pCond θ x c = π x c * pCond θ x c := by rfl
/-- Marginal density `π(0 | x) p_θ(x | 0) + π(1 | x) p_θ(x | 1)` summing over `c ∈ {0, 1}`. -/
def twoStateMarginalDensity : ℝ := π x 0 * pCond θ x 0 + π x 1 * pCond θ x 1
theorem twoStateMarginalDensity_def : twoStateMarginalDensity π pCond θ =
    fun x ↦ π x 0 * pCond θ x 0 + π x 1 * pCond θ x 1 := by rfl
@[simp, grind =] theorem twoStateMarginalDensity_apply :
    twoStateMarginalDensity π pCond θ x = π x 0 * pCond θ x 0 + π x 1 * pCond θ x 1 := by rfl
/-- Agreement of `twoStateMarginalDensity` with `InformationTheory.marginalDensity` on `Fin 2`. -/
theorem twoStateMarginalDensity_eq_marginalDensity : twoStateMarginalDensity π pCond θ x =
    marginalDensity (fun θ' c ↦ twoStateJointDensity π pCond θ' x c) θ := by
  rw [marginalDensity_apply, Fin.sum_univ_two]; simp
/-- Posterior probability `p = p_θ(1 | x)` of active gate `c = 1` given `x`. -/
noncomputable def twoStateGatePostProb : ℝ :=
  (π x 1 * pCond θ x 1) / twoStateMarginalDensity π pCond θ x
theorem twoStateGatePostProb_def : twoStateGatePostProb π pCond θ x =
    (π x 1 * pCond θ x 1) / twoStateMarginalDensity π pCond θ x := by rfl
/-- Agreement of `twoStateGatePostProb` with `InformationTheory.latentPosteriorWeight` at `1`. -/
theorem twoStateGatePostProb_eq_latentPosteriorWeight : twoStateGatePostProb π pCond θ x =
    latentPosteriorWeight (fun θ' c ↦ twoStateJointDensity π pCond θ' x c) θ 1 := by
  rw [twoStateGatePostProb_def, latentPosteriorWeight_apply,
    twoStateMarginalDensity_eq_marginalDensity, twoStateJointDensity_apply]
end BasicTwoState

section CompScoreInfo
variable {X ι : Type*} [Fintype ι] [DecidableEq ι] (pCond : (ι → ℝ) → X → Fin 2 → ℝ)
variable (θ : ι → ℝ) (x : X) (c : Fin 2)
/-- Conditional log-density score vector `s_c(θ) = ∇_θ log p_θ(x | c)`. -/
noncomputable def twoStateCompScore : ι → ℝ := logDensityScoreVec (fun θ' ↦ pCond θ' x c) θ
theorem twoStateCompScore_def :
    twoStateCompScore pCond θ x c = logDensityScoreVec (fun θ' ↦ pCond θ' x c) θ := by rfl
@[simp, grind =] theorem twoStateCompScore_apply (i : ι) :
    twoStateCompScore pCond θ x c i = logDensityScoreVec (fun θ' ↦ pCond θ' x c) θ i := by rfl
/-- Conditional observed information matrix `I_c(θ) = -∇²_θ log p_θ(x | c)`. -/
noncomputable def twoStateCompInfo : Matrix ι ι ℝ := observedInfoMatrix (fun θ' ↦ pCond θ' x c) θ
theorem twoStateCompInfo_def :
    twoStateCompInfo pCond θ x c = observedInfoMatrix (fun θ' ↦ pCond θ' x c) θ := by rfl
@[simp, grind =] theorem twoStateCompInfo_apply (i j : ι) :
    twoStateCompInfo pCond θ x c i j = observedInfoMatrix (fun θ' ↦ pCond θ' x c) θ i j := by rfl
end CompScoreInfo

section TwoStateProps
variable {X ι : Type*} {π : X → Fin 2 → ℝ} {pCond : (ι → ℝ) → X → Fin 2 → ℝ} {θ : ι → ℝ} {x : X}
/-- Complementary gate posterior probability `1 - p = p_θ(0 | x)` when the marginal is nonzero. -/
theorem one_sub_twoStateGatePostProb (hm : twoStateMarginalDensity π pCond θ x ≠ 0) :
    1 - twoStateGatePostProb π pCond θ x =
      latentPosteriorWeight (fun θ' c ↦ twoStateJointDensity π pCond θ' x c) θ 0 := by
  rw [twoStateGatePostProb_def, latentPosteriorWeight_apply,
    ← twoStateMarginalDensity_eq_marginalDensity, twoStateJointDensity_apply,
    ← div_self hm, ← sub_div, twoStateMarginalDensity_apply]; ring_nf
/-- Under nonnegative gate and conditional weights, `twoStateGatePostProb` lies in `[0, 1]`. -/
theorem twoStateGatePostProb_mem_Icc (hGate : ∀ c : Fin 2, 0 ≤ π x c)
    (hCond : ∀ c : Fin 2, 0 ≤ pCond θ x c) : twoStateGatePostProb π pCond θ x ∈ Set.Icc 0 1 := by
  have h0 := mul_nonneg (hGate 0) (hCond 0); have h1 := mul_nonneg (hGate 1) (hCond 1)
  rw [twoStateGatePostProb_def, twoStateMarginalDensity_apply]
  refine ⟨div_nonneg h1 (add_nonneg h0 h1), ?_⟩
  by_cases hm : π x 0 * pCond θ x 0 + π x 1 * pCond θ x 1 = 0
  · simp [hm]
  · exact (div_le_one (lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm hm))).mpr (by linarith)
/-- Rank-one missing-information matrix `p (1 - p) (s₁ - s₀) (s₁ - s₀)ᵀ`. -/
def twoStateMissingInfo (p : ℝ) (s₀ s₁ : ι → ℝ) : Matrix ι ι ℝ :=
  (p * (1 - p)) • vecMulVec (s₁ - s₀) (s₁ - s₀)
theorem twoStateMissingInfo_def (p : ℝ) (s₀ s₁ : ι → ℝ) :
    twoStateMissingInfo p s₀ s₁ = (p * (1 - p)) • vecMulVec (s₁ - s₀) (s₁ - s₀) := by rfl
@[simp, grind =] theorem twoStateMissingInfo_apply (p : ℝ) (s₀ s₁ : ι → ℝ) (i j : ι) :
    twoStateMissingInfo p s₀ s₁ i j = p * (1 - p) * ((s₁ i - s₀ i) * (s₁ j - s₀ j)) := by
  simp [twoStateMissingInfo_def, Matrix.vecMulVec_apply]
private lemma twoPoint_cov_eq_twoStateMissingInfo (p : ℝ) (s₀ s₁ : ι → ℝ) :
    (let m := (1 - p) • s₀ + p • s₁
     (1 - p) • vecMulVec (s₀ - m) (s₀ - m) + p • vecMulVec (s₁ - m) (s₁ - m)) =
      twoStateMissingInfo p s₀ s₁ := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoStateMissingInfo_apply]; ring
/-- Positive semidefiniteness of `twoStateMissingInfo p s₀ s₁` for `p ∈ [0, 1]`. -/
theorem posSemidef_twoStateMissingInfo [Finite ι] {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (s₀ s₁ : ι → ℝ) : (twoStateMissingInfo p s₀ s₁).PosSemidef := by
  rw [twoStateMissingInfo_def]
  exact (by simpa using posSemidef_vecMulVec_self_star (s₁ - s₀) :
    (vecMulVec (s₁ - s₀) (s₁ - s₀)).PosSemidef).smul (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
/-- Trace of `twoStateMissingInfo` equals `p (1 - p) ‖s₁ - s₀‖₂²`. -/
theorem trace_twoStateMissingInfo [Fintype ι] (p : ℝ) (s₀ s₁ : ι → ℝ) :
    (twoStateMissingInfo p s₀ s₁).trace = p * (1 - p) * ‖WithLp.toLp 2 (s₁ - s₀)‖ ^ 2 := by
  rw [trace, EuclideanSpace.norm_sq_eq]; simp only [diag_apply, twoStateMissingInfo_apply,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
/-- When `π(c | x)` is `θ`-independent and nonzero, the complete-data score equals `s_c(θ)`. -/
theorem twoStateJoint_score_eq_compScore [Fintype ι] [DecidableEq ι] {c : Fin 2}
    (hπ : π x c ≠ 0) (hp : ∀ᶠ θ' in 𝓝 θ, pCond θ' x c ≠ 0) :
    logDensityScoreVec (fun θ' ↦ twoStateJointDensity π pCond θ' x c) θ =
      twoStateCompScore pCond θ x c := by
  simp only [twoStateJointDensity_apply, twoStateCompScore_def]
  exact logDensityScoreVec_const_mul hπ hp
/-- When `π(c | x)` is `θ`-independent and nonzero, complete-data curvature equals `I_c(θ)`. -/
theorem twoStateJoint_info_eq_compInfo [Fintype ι] [DecidableEq ι] {c : Fin 2}
    (hπ : π x c ≠ 0) (hp : ∀ᶠ θ' in 𝓝 θ, pCond θ' x c ≠ 0) :
    observedInfoMatrix (fun θ' ↦ twoStateJointDensity π pCond θ' x c) θ =
      twoStateCompInfo pCond θ x c := by
  simp only [twoStateJointDensity_apply, twoStateCompInfo_def]
  exact observedInfoMatrix_const_mul hπ hp
/-- **Louis missing-information decomposition under state-dependent binary gating**:
`I_obs(θ) = p I₁(θ) + (1 - p) I₀(θ) - I_miss(θ)` with PSD rank-one `I_miss`. -/
theorem louis_missing_state_dependent_gate [Fintype ι] [DecidableEq ι]
    (hSmooth : ∀ c : Fin 2, ContDiffAt ℝ 2 (fun θ' ↦ pCond θ' x c) θ)
    (hCondPos : ∀ c : Fin 2, 0 < pCond θ x c) (hGateNonneg : ∀ c : Fin 2, 0 ≤ π x c)
    (hMargPos : 0 < twoStateMarginalDensity π pCond θ x) :
    let p := twoStateGatePostProb π pCond θ x
    let s₀ := twoStateCompScore pCond θ x 0; let s₁ := twoStateCompScore pCond θ x 1
    let I₀ := twoStateCompInfo pCond θ x 0; let I₁ := twoStateCompInfo pCond θ x 1
    observedInfoMatrix (fun θ' ↦ twoStateMarginalDensity π pCond θ' x) θ =
        p • I₁ + (1 - p) • I₀ - twoStateMissingInfo p s₀ s₁ ∧
      (twoStateMissingInfo p s₀ s₁).PosSemidef ∧
      (p ∈ Set.Icc 0 1 ∧ 0 ≤ p * (1 - p) ∧ p * (1 - p) ≤ 1 / 4 ∧
        (p * (1 - p) = 1 / 4 ↔ p = 1 / 2)) ∧
      (twoStateMissingInfo p s₀ s₁).trace = p * (1 - p) * ‖WithLp.toLp 2 (s₁ - s₀)‖ ^ 2 := by
  intro p s₀ s₁ I₀ I₁
  have hpIcc := twoStateGatePostProb_mem_Icc hGateNonneg fun c ↦ (hCondPos c).le
  have hfn : (fun θ' ↦ twoStateMarginalDensity π pCond θ' x) =
      fun θ' ↦ ∑ c : Fin 2, π x c * pCond θ' x c := funext fun _ ↦ by simp [Fin.sum_univ_two]
  have hm : (∑ c : Fin 2, π x c * pCond θ x c) ≠ 0 := by
    rw [Fin.sum_univ_two, ← twoStateMarginalDensity_apply]; exact hMargPos.ne'
  have hw1 := (twoStateGatePostProb_eq_latentPosteriorWeight π pCond θ x).symm
  have hw0 := (one_sub_twoStateGatePostProb hMargPos.ne').symm
  dsimp only [twoStateJointDensity] at hw0 hw1
  refine ⟨?_, posSemidef_twoStateMissingInfo hpIcc s₀ s₁,
    ⟨hpIcc, mul_nonneg hpIcc.1 (sub_nonneg.mpr hpIcc.2), by nlinarith [sq_nonneg (p - 1 / 2)],
      ⟨fun _ ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)), fun h ↦ by rw [h]; norm_num⟩⟩,
    trace_twoStateMissingInfo p s₀ s₁⟩
  rw [hfn, observedInfoMatrix_marginal_const_mul hSmooth (fun c ↦ (hCondPos c).ne') hm]
  simp only [Fin.sum_univ_two, hw0, hw1]
  rw [add_comm ((1 - p) • _), twoPoint_cov_eq_twoStateMissingInfo]; rfl
end TwoStateProps

/-! ### 2. Parameter-dependent gating and failure of the drift-only rank-one form -/

/-- When gating `π_θ(c | x)` depends smoothly on `θ`, both Louis terms acquire gate terms. -/
theorem louis_twoState_thetaDependent_gate {X ι : Type*} [Fintype ι] [DecidableEq ι]
    {πΘ : (ι → ℝ) → X → Fin 2 → ℝ} {pCond : (ι → ℝ) → X → Fin 2 → ℝ} {θ : ι → ℝ} {x : X}
    (hSmoothGate : ∀ c : Fin 2, ContDiffAt ℝ 2 (fun θ' ↦ πΘ θ' x c) θ)
    (hSmoothCond : ∀ c : Fin 2, ContDiffAt ℝ 2 (fun θ' ↦ pCond θ' x c) θ)
    (hGatePos : ∀ c : Fin 2, 0 < πΘ θ x c) (hCondPos : ∀ c : Fin 2, 0 < pCond θ x c) :
    let p := twoStateGatePostProb (πΘ θ) pCond θ x
    let g := fun c : Fin 2 ↦ logDensityScoreVec (fun θ' ↦ πΘ θ' x c) θ
    let G := fun c : Fin 2 ↦ observedInfoMatrix (fun θ' ↦ πΘ θ' x c) θ
    let s := fun c : Fin 2 ↦ twoStateCompScore pCond θ x c
    let I := fun c : Fin 2 ↦ twoStateCompInfo pCond θ x c
    (∀ c : Fin 2, logDensityScoreVec (fun θ' ↦ πΘ θ' x c * pCond θ' x c) θ = g c + s c) ∧
    (∀ c : Fin 2, observedInfoMatrix (fun θ' ↦ πΘ θ' x c * pCond θ' x c) θ = G c + I c) ∧
    observedInfoMatrix (fun θ' ↦ πΘ θ' x 0 * pCond θ' x 0 + πΘ θ' x 1 * pCond θ' x 1) θ =
      p • (G 1 + I 1) + (1 - p) • (G 0 + I 0) -
        twoStateMissingInfo p (g 0 + s 0) (g 1 + s 1) := by
  intro p g G s I
  have hSc : ∀ c, logDensityScoreVec (fun θ' ↦ πΘ θ' x c * pCond θ' x c) θ = g c + s c := fun c ↦
    logDensityScoreVec_mul ((hSmoothGate c).differentiableAt (by norm_num))
      ((hSmoothCond c).differentiableAt (by norm_num)) (hGatePos c).ne' (hCondPos c).ne'
  have hIn : ∀ c, observedInfoMatrix (fun θ' ↦ πΘ θ' x c * pCond θ' x c) θ = G c + I c := fun c ↦
    observedInfoMatrix_mul (hSmoothGate c) (hSmoothCond c) (hGatePos c).ne' (hCondPos c).ne'
  let q : (ι → ℝ) → Fin 2 → ℝ := fun θ' c ↦ πΘ θ' x c * pCond θ' x c
  have hqPos : ∀ c, 0 < q θ c := fun c ↦ mul_pos (hGatePos c) (hCondPos c)
  have hmPos : 0 < marginalDensity q θ := by
    rw [marginalDensity_apply, Fin.sum_univ_two]; exact add_pos (hqPos 0) (hqPos 1)
  have hfn : (fun θ' ↦ πΘ θ' x 0 * pCond θ' x 0 + πΘ θ' x 1 * pCond θ' x 1) =
      marginalDensity q := funext fun _ ↦ by rw [marginalDensity_apply, Fin.sum_univ_two]
  have hw1 : latentPosteriorWeight q θ 1 = p := by
    rw [latentPosteriorWeight_apply, marginalDensity_apply, Fin.sum_univ_two]; rfl
  have hw0 : latentPosteriorWeight q θ 0 = 1 - p := by
    have hsum := sum_latentPosteriorWeight_eq_one (q := q) (θ := θ) hmPos.ne'
    rw [Fin.sum_univ_two, hw1] at hsum; linarith
  refine ⟨hSc, hIn, ?_⟩
  rw [hfn, observedInfoMatrix_marginalDensity_of_contDiffAt
    (fun c ↦ (hSmoothGate c).mul (hSmoothCond c)) (fun c ↦ (hqPos c).ne') hmPos.ne',
    expectedCompleteInfoMatrix_def, missingInfoMatrix_def]
  dsimp only [q] at hw0 hw1 ⊢
  simp only [Fin.sum_univ_two, hw0, hw1, hIn 0, hIn 1, hSc 0, hSc 1]
  rw [add_comm ((1 - p) • _), twoPoint_cov_eq_twoStateMissingInfo]
/-- Smooth normalized positive counterexample showing that when `π_θ(c | x)` depends on `θ`,
marginal observed information need not equal `p I₁ + (1 - p) I₀ - I_miss`. -/
theorem exists_thetaDependent_gate_ne_driftOnly :
    ∃ (πΘ : (Fin 1 → ℝ) → Unit → Fin 2 → ℝ) (pCond : (Fin 1 → ℝ) → Unit → Fin 2 → ℝ)
      (θ : Fin 1 → ℝ), (∀ θ', πΘ θ' () 0 + πΘ θ' () 1 = 1) ∧
      (∀ c : Fin 2, ContDiffAt ℝ 2 (fun θ' ↦ πΘ θ' () c) θ) ∧
      (∀ c : Fin 2, ContDiffAt ℝ 2 (fun θ' ↦ pCond θ' () c) θ) ∧
      (∀ c : Fin 2, 0 < πΘ θ () c) ∧ (∀ c : Fin 2, 0 < pCond θ () c) ∧
      (let p := twoStateGatePostProb (πΘ θ) pCond θ ()
       let s₀ := twoStateCompScore pCond θ () 0; let s₁ := twoStateCompScore pCond θ () 1
       let I₀ := twoStateCompInfo pCond θ () 0; let I₁ := twoStateCompInfo pCond θ () 1
       observedInfoMatrix (fun θ' ↦ πΘ θ' () 0 * pCond θ' () 0 + πΘ θ' () 1 * pCond θ' () 1) θ ≠
        p • I₁ + (1 - p) • I₀ - twoStateMissingInfo p s₀ s₁) := by
  let πΘ : (Fin 1 → ℝ) → Unit → Fin 2 → ℝ :=
    fun θ' _ c ↦ if c = 0 then (2 + Real.cos (θ' 0)) / 4 else (2 - Real.cos (θ' 0)) / 4
  let pCond : (Fin 1 → ℝ) → Unit → Fin 2 → ℝ := fun _ _ c ↦ if c = 0 then 1 else 3
  refine ⟨πΘ, pCond, 0, fun θ' ↦ by dsimp [πΘ]; ring,
    fun c ↦ by fin_cases c <;> dsimp [πΘ] <;> fun_prop,
    fun c ↦ by fin_cases c <;> dsimp [pCond] <;> fun_prop,
    fun c ↦ by fin_cases c <;> [(simp [πΘ]; norm_num); simp [πΘ]],
    fun c ↦ by fin_cases c <;> simp [pCond], ?_⟩
  dsimp only; intro hEq; have h00 := congrArg (fun M ↦ M 0 0) hEq
  have hCS : ∀ c, twoStateCompScore pCond 0 () c = 0 := fun c ↦ by
    ext i; simp [twoStateCompScore_apply, logDensityScoreVec_apply, logDensityScore_apply, pCond]
  have hCI : ∀ c, twoStateCompInfo pCond 0 () c = 0 := fun c ↦ by
    ext i j
    simp [twoStateCompInfo_apply, observedInfoMatrix_apply, observedInfoBilin_apply, pCond]
  rw [hCS 0, hCS 1, hCI 0, hCI 1] at h00
  simp only [smul_zero, add_zero, twoStateMissingInfo_def, sub_self, Matrix.vecMulVec_zero,
    Matrix.zero_apply] at h00
  have hm : (fun θ' : Fin 1 → ℝ ↦ πΘ θ' () 0 * pCond θ' () 0 + πΘ θ' () 1 * pCond θ' () 1) =
      fun θ' : Fin 1 → ℝ ↦ 2 - Real.cos (θ' 0) / 2 := funext fun _ ↦ by simp [πΘ, pCond]; ring
  let proj0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hdp : ∀ θ' : Fin 1 → ℝ, HasFDerivAt (fun v : Fin 1 → ℝ ↦ 2 - Real.cos (v 0) / 2)
      ((Real.sin (θ' 0) / 2) • proj0) θ' := fun θ' ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 - Real.cos t / 2) (Real.sin (θ' 0) / 2) (θ' 0) := by
      convert ((Real.hasDerivAt_cos (θ' 0)).div_const 2).const_sub 2 using 1; ring
    convert HasDerivAt.comp_hasFDerivAt θ' h1 proj0.hasFDerivAt using 1; ext u; simp [proj0]
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t / 2) (1 / 2) (proj0 0) := by
    simpa [proj0] using (Real.hasDerivAt_sin 0).div_const 2
  have hd2p := (HasDerivAt.comp_hasFDerivAt (0 : Fin 1 → ℝ) h2 proj0.hasFDerivAt).smul_const proj0
  have hval := observedInfoBilin_eq_neg_inv_smul_add
    (Filter.Eventually.of_forall hdp) hd2p (by simp; norm_num) (Pi.single 0 1) (Pi.single 0 1)
  have hsc : logDensityScore (fun v : Fin 1 → ℝ ↦ 2 - Real.cos (v 0) / 2) 0 (Pi.single 0 1) = 0 :=
    by
      rw [logDensityScore_apply, (hasFDerivAt_log_density (hdp 0) (by simp; norm_num)).fderiv]
      simp
  rw [hm, observedInfoMatrix_apply, hval, hsc] at h00; simp [proj0] at h00; norm_num at h00

/-! ### 3. Probit gate model and exact integrated-probit identity -/

/-- Probit gate activation probability `Φ(z / σ_g)` using the standard normal CDF `Φ`. -/
noncomputable def probitGateProb (σg z : ℝ) : ℝ := cdf (gaussianReal 0 1) (z / σg)
theorem probitGateProb_def (σg : ℝ) :
    probitGateProb σg = fun z ↦ cdf (gaussianReal 0 1) (z / σg) := by rfl
@[simp, grind =] theorem probitGateProb_apply (σg z : ℝ) :
    probitGateProb σg z = cdf (gaussianReal 0 1) (z / σg) := by rfl
/-- Strict `(0, 1)` interiority of `probitGateProb σg z` for every real state `z`. -/
theorem probitGateProb_mem_Ioo (σg z : ℝ) : probitGateProb σg z ∈ Set.Ioo 0 1 :=
  ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (z / σg),
   TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (z / σg)⟩
/-- **Integrated probit identity**: averaging `Φ(z / σ_g)` (`σ_g > 0`) under `z ~ N(μ, ν)`
yields `Φ(μ / √(ν + σ_g²))`. -/
theorem integral_probitGateProb_gaussianReal (μ : ℝ) (ν : ℝ≥0) {σg : ℝ} (hσg : 0 < σg) :
    ∫ z, probitGateProb σg z ∂(gaussianReal μ ν) =
      cdf (gaussianReal 0 1) (μ / Real.sqrt ((ν : ℝ) + σg ^ 2)) := by
  let νg : ℝ≥0 := ⟨σg ^ 2, sq_nonneg σg⟩
  have hνg : νg ≠ 0 := fun h ↦ (sq_pos_of_pos hσg).ne' (congrArg NNReal.toReal h)
  have hsum_ne : ν + νg ≠ 0 := fun h ↦ hνg (add_eq_zero.mp h).2
  let μ₁ := gaussianReal (-μ) ν; let μ₂ := gaussianReal 0 νg
  let ind0 : ℝ → ℝ≥0∞ := (Set.Iic (0 : ℝ)).indicator 1
  have hind0_meas : Measurable ind0 := measurable_one.indicator measurableSet_Iic
  have hconv : ∫⁻ w, ind0 w ∂(μ₁ ∗ μ₂) =
      ENNReal.ofReal (cdf (gaussianReal 0 1) (μ / Real.sqrt ((ν : ℝ) + σg ^ 2))) := by
    rw [lintegral_indicator_one measurableSet_Iic, gaussianReal_conv_gaussianReal, add_zero,
      ← ofReal_cdf, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (-μ) hsum_ne 0]
    congr 2; change (0 - -μ) / Real.sqrt ((ν : ℝ) + σg ^ 2) = _; ring
  have hinner : ∀ x : ℝ, ∫⁻ y, ind0 (x + y) ∂μ₂ = ENNReal.ofReal (probitGateProb σg (-x)) :=
    fun x ↦ by
      have hshift : (fun y : ℝ ↦ ind0 (x + y)) = (Set.Iic (-x)).indicator 1 := funext fun y ↦ by
        simp only [ind0, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
        exact if_congr ⟨by intro h; linarith, by intro h; linarith⟩ rfl rfl
      rw [hshift, lintegral_indicator_one measurableSet_Iic, ← ofReal_cdf,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hνg (-x)]
      congr 2; rw [sub_zero]; change -x / Real.sqrt (σg ^ 2) = -x / σg; rw [Real.sqrt_sq hσg.le]
  have hprob_meas : Measurable (probitGateProb σg) :=
    (monotone_cdf _).measurable.comp (measurable_id.div_const σg)
  have hprob_nn : ∀ z, 0 ≤ probitGateProb σg z := fun z ↦ (probitGateProb_mem_Ioo σg z).1.le
  have hprob_int : Integrable (probitGateProb σg) (gaussianReal μ ν) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hprob_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hprob_nn z)]; exact (probitGateProb_mem_Ioo σg z).2.le)
  have hlhs : ∫⁻ w, ind0 w ∂(μ₁ ∗ μ₂) =
      ENNReal.ofReal (∫ z, probitGateProb σg z ∂(gaussianReal μ ν)) := by
    rw [Measure.lintegral_conv hind0_meas]; simp_rw [hinner]
    rw [show μ₁ = (gaussianReal μ ν).map (fun z : ℝ ↦ -z) from gaussianReal_map_neg.symm,
      lintegral_map (f := fun x ↦ ENNReal.ofReal (probitGateProb σg (-x)))
        (g := fun z : ℝ ↦ -z) (hprob_meas.comp measurable_neg).ennreal_ofReal measurable_neg]
    simp_rw [neg_neg]
    exact (ofReal_integral_eq_lintegral_ofReal hprob_int
      (Filter.Eventually.of_forall hprob_nn)).symm
  rw [hlhs] at hconv
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hprob_nn)
    (cdf_nonneg (μ := gaussianReal 0 1) _)).mp hconv

/-! ### 4. Scalar probit-gated switching AR(1) toy model -/

section AR1Defs
variable (σg σ : ℝ) (θ : Fin 2 → ℝ) (xPair : ℝ × ℝ)
/-- Binary state-dependent probit gate prior for a scalar transition pair `(x_t, x_{t+1})`. -/
noncomputable def switchingAR1GatePrior (c : Fin 2) : ℝ :=
  if c = 0 then 1 - probitGateProb σg xPair.1 else probitGateProb σg xPair.1
theorem switchingAR1GatePrior_def : switchingAR1GatePrior σg xPair =
    fun c ↦ if c = 0 then 1 - probitGateProb σg xPair.1 else probitGateProb σg xPair.1 := by rfl
@[simp, grind =] theorem switchingAR1GatePrior_apply (c : Fin 2) :
    switchingAR1GatePrior σg xPair c =
      if c = 0 then 1 - probitGateProb σg xPair.1 else probitGateProb σg xPair.1 := by rfl
/-- Conditional Gaussian transition density `N(x_{t+1}; θ_c x_t, σ²)` of switching AR(1). -/
noncomputable def switchingAR1CondDensity (c : Fin 2) : ℝ :=
  gaussianPDFReal (θ c * xPair.1) ⟨σ ^ 2, sq_nonneg σ⟩ xPair.2
theorem switchingAR1CondDensity_def : switchingAR1CondDensity σ θ xPair =
    fun c ↦ gaussianPDFReal (θ c * xPair.1) ⟨σ ^ 2, sq_nonneg σ⟩ xPair.2 := by rfl
@[simp, grind =] theorem switchingAR1CondDensity_apply (c : Fin 2) :
    switchingAR1CondDensity σ θ xPair c =
      gaussianPDFReal (θ c * xPair.1) ⟨σ ^ 2, sq_nonneg σ⟩ xPair.2 := by rfl
end AR1Defs
/-- Closed-form single-step gate posterior `P(c_t = 1 | x_t, x_{t+1})` in switching AR(1). -/
noncomputable def switchingAR1PostProb (σg a₀ a₁ σ xt xNext : ℝ) : ℝ :=
  let πt := probitGateProb σg xt; let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  (πt * gaussianPDFReal (a₁ * xt) v xNext) /
    ((1 - πt) * gaussianPDFReal (a₀ * xt) v xNext + πt * gaussianPDFReal (a₁ * xt) v xNext)
theorem switchingAR1PostProb_def (σg a₀ a₁ σ xt xNext : ℝ) :
    switchingAR1PostProb σg a₀ a₁ σ xt xNext =
      (probitGateProb σg xt * gaussianPDFReal (a₁ * xt) ⟨σ ^ 2, sq_nonneg σ⟩ xNext) /
      ((1 - probitGateProb σg xt) * gaussianPDFReal (a₀ * xt) ⟨σ ^ 2, sq_nonneg σ⟩ xNext +
       probitGateProb σg xt * gaussianPDFReal (a₁ * xt) ⟨σ ^ 2, sq_nonneg σ⟩ xNext) := by rfl
/-- Agreement of `switchingAR1PostProb` with `twoStateGatePostProb` at `θ = ![a₀, a₁]`. -/
theorem switchingAR1PostProb_eq_twoStateGatePostProb (σg a₀ a₁ σ xt xNext : ℝ) :
    switchingAR1PostProb σg a₀ a₁ σ xt xNext =
      twoStateGatePostProb (switchingAR1GatePrior σg) (switchingAR1CondDensity σ)
        ![a₀, a₁] (xt, xNext) := by simp [switchingAR1PostProb_def, twoStateGatePostProb_def]
/-- When `σ ≠ 0`, `switchingAR1PostProb` lies strictly inside `(0, 1)`. -/
theorem switchingAR1PostProb_mem_Ioo (σg a₀ a₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (xt xNext : ℝ) :
    switchingAR1PostProb σg a₀ a₁ σ xt xNext ∈ Set.Ioo 0 1 := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
    fun h ↦ (sq_pos_of_ne_zero hσ).ne' (congrArg NNReal.toReal h)
  have hπ := probitGateProb_mem_Ioo σg xt
  have h0 := mul_pos (sub_pos.mpr hπ.2) (gaussianPDFReal_pos (a₀ * xt) _ xNext hv)
  have h1 := mul_pos hπ.1 (gaussianPDFReal_pos (a₁ * xt) _ xNext hv)
  rw [switchingAR1PostProb_def]
  exact ⟨div_pos h1 (add_pos h0 h1), (div_lt_one (add_pos h0 h1)).mpr (by linarith)⟩
/-- Bernoulli Shannon entropy in bits `(-p log p - (1 - p) log (1 - p)) / log 2`. -/
noncomputable def bernoulliEntropyBits (p : ℝ) : ℝ :=
  (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2
theorem bernoulliEntropyBits_def (p : ℝ) : bernoulliEntropyBits p =
    (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2 := by rfl
/-- Identification of `bernoulliEntropyBits p` with `Real.binEntropy p / Real.log 2`. -/
theorem bernoulliEntropyBits_eq_binEntropy_div (p : ℝ) :
    bernoulliEntropyBits p = Real.binEntropy p / Real.log 2 := by
  rw [bernoulliEntropyBits_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]; ring
/-- For `p ∈ [0, 1]`, `bernoulliEntropyBits p` lies in `[0, 1]`. -/
theorem bernoulliEntropyBits_bounds {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ bernoulliEntropyBits p ∧ bernoulliEntropyBits p ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [bernoulliEntropyBits_eq_binEntropy_div]
  exact ⟨div_nonneg (Real.binEntropy_nonneg hp.1 hp.2) hlog2.le,
    (div_le_one hlog2).mpr Real.binEntropy_le_log_two⟩
/-- Maximum binary entropy of `1` bit is attained at `p = 2⁻¹`. -/
@[simp, grind =] theorem bernoulliEntropyBits_two_inv : bernoulliEntropyBits 2⁻¹ = 1 := by
  rw [bernoulliEntropyBits_eq_binEntropy_div, Real.binEntropy_two_inv,
    div_self (Real.log_pos one_lt_two).ne']
/-- Maximum binary entropy of `1` bit is attained at `p = 1 / 2`. -/
theorem bernoulliEntropyBits_half : bernoulliEntropyBits (1 / 2) = 1 := by simp
/-- Time-averaged posterior Bernoulli gate entropy in bits along a scalar trajectory `x_{1:T}`. -/
noncomputable def switchingAR1MeanEntropyBits (σg a₀ a₁ σ : ℝ) (x : ℕ → ℝ) (T : ℕ) : ℝ :=
  ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1),
    bernoulliEntropyBits (switchingAR1PostProb σg a₀ a₁ σ (x t) (x (t + 1)))
theorem switchingAR1MeanEntropyBits_def (σg a₀ a₁ σ : ℝ) (x : ℕ → ℝ) (T : ℕ) :
    switchingAR1MeanEntropyBits σg a₀ a₁ σ x T = ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1),
      bernoulliEntropyBits (switchingAR1PostProb σg a₀ a₁ σ (x t) (x (t + 1))) := by rfl
/-- Specialization of the two-state Louis decomposition to a transition `(x_t, x_{t+1})` of
switching AR(1) at `θ = ![a₀, a₁]` when `σ ≠ 0`. -/
theorem switchingAR1_step_observedInfo (σg a₀ a₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (xt xNext : ℝ) :
    let θ : Fin 2 → ℝ := ![a₀, a₁]; let p := switchingAR1PostProb σg a₀ a₁ σ xt xNext
    let s₀ := twoStateCompScore (switchingAR1CondDensity σ) θ (xt, xNext) 0
    let s₁ := twoStateCompScore (switchingAR1CondDensity σ) θ (xt, xNext) 1
    let I₀ := twoStateCompInfo (switchingAR1CondDensity σ) θ (xt, xNext) 0
    let I₁ := twoStateCompInfo (switchingAR1CondDensity σ) θ (xt, xNext) 1
    observedInfoMatrix (fun θ' ↦ twoStateMarginalDensity (switchingAR1GatePrior σg)
        (switchingAR1CondDensity σ) θ' (xt, xNext)) θ =
      p • I₁ + (1 - p) • I₀ - twoStateMissingInfo p s₀ s₁ ∧
    (twoStateMissingInfo p s₀ s₁).PosSemidef := by
  intro θ p s₀ s₁ I₀ I₁
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
    fun h ↦ (sq_pos_of_ne_zero hσ).ne' (congrArg NNReal.toReal h)
  have hSmooth : ∀ c, ContDiffAt ℝ 2 (fun θ' ↦ switchingAR1CondDensity σ θ' (xt, xNext) c) θ :=
    fun c ↦ by
      rw [funext fun θ' ↦ (switchingAR1CondDensity_apply σ θ' (xt, xNext) c).trans
        (congrFun (gaussianPDFReal_def _ _) xNext)]
      exact ContDiff.contDiffAt (by fun_prop)
  have hCondPos : ∀ c, 0 < switchingAR1CondDensity σ θ (xt, xNext) c :=
    fun _ ↦ gaussianPDFReal_pos _ _ _ hv
  have hπ := probitGateProb_mem_Ioo σg xt
  have hGatePos : ∀ c, 0 < switchingAR1GatePrior σg (xt, xNext) c := fun c ↦ by
    rw [switchingAR1GatePrior_apply]; fin_cases c <;> [exact sub_pos.mpr hπ.2; exact hπ.1]
  have hMargPos : 0 < twoStateMarginalDensity (switchingAR1GatePrior σg)
      (switchingAR1CondDensity σ) θ (xt, xNext) := by
    rw [twoStateMarginalDensity_apply]
    exact add_pos (mul_pos (hGatePos 0) (hCondPos 0)) (mul_pos (hGatePos 1) (hCondPos 1))
  have hMain := louis_missing_state_dependent_gate hSmooth hCondPos
    (fun c ↦ (hGatePos c).le) hMargPos
  dsimp only [p, θ]; rw [switchingAR1PostProb_eq_twoStateGatePostProb]; exact ⟨hMain.1, hMain.2.1⟩

/-! ### 5. PAL-RNN conditional Kalman step, RBPF diagnostics, QoIs, and SAEM invariance -/

section KalmanStep
variable {N M P : ℕ} (hNM : N ≤ M) (hPM : P ≤ M) (θ : ALRNNParams M P) (c : SwitchingCode P)
variable (Q Pcov : Matrix (Fin M) (Fin M) ℝ) (R : Matrix (Fin N) (Fin N) ℝ)
/-- Conditional one-step PAL-RNN Kalman predicted-covariance update given fixed `c ∈ {0, 1}^P`. -/
noncomputable def palrnnCondKalmanCovStep : Matrix (Fin M) (Fin M) ℝ :=
  kalmanCovarianceStep (regimeMatrix θ hPM c) (obsProj hNM) Q R Pcov
theorem palrnnCondKalmanCovStep_def : palrnnCondKalmanCovStep hNM hPM θ c Q Pcov R =
    kalmanCovarianceStep (regimeMatrix θ hPM c) (obsProj hNM) Q R Pcov := by rfl
@[simp, grind =] theorem palrnnCondKalmanCovStep_apply (i j : Fin M) :
    palrnnCondKalmanCovStep hNM hPM θ c Q Pcov R i j =
      kalmanCovarianceStep (regimeMatrix θ hPM c) (obsProj hNM) Q R Pcov i j := by rfl
end KalmanStep
/-- Preservation of positive semidefiniteness under `palrnnCondKalmanCovStep`. -/
theorem posSemidef_palrnnCondKalmanCovStep {N M P : ℕ} (hNM : N ≤ M) (hPM : P ≤ M)
    (θ : ALRNNParams M P) (c : SwitchingCode P) {Q Pcov : Matrix (Fin M) (Fin M) ℝ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hP : Pcov.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (palrnnCondKalmanCovStep hNM hPM θ c Q Pcov R).PosSemidef :=
  posSemidef_kalmanCovarianceStep (regimeMatrix θ hPM c) (obsProj hNM) hP hQ hR
/-- Conditional Gaussian one-step predictive log-likelihood increment used in RBPF weights. -/
noncomputable def palrnnStepLogPredictive {N M : ℕ} (hNM : N ≤ M) (R : Matrix (Fin N) (Fin N) ℝ)
    (Ppred : Matrix (Fin M) (Fin M) ℝ) (mPred : Fin M → ℝ) (xNext : Fin N → ℝ) : ℝ :=
  gaussianInnovLogLikelihoodStep (kalmanInnovCov (obsProj hNM) R Ppred)
    (xNext - obsProj hNM *ᵥ mPred)
theorem palrnnStepLogPredictive_def {N M : ℕ} (hNM : N ≤ M) (R : Matrix (Fin N) (Fin N) ℝ)
    (Ppred : Matrix (Fin M) (Fin M) ℝ) (mPred : Fin M → ℝ) (xNext : Fin N → ℝ) :
    palrnnStepLogPredictive hNM R Ppred mPred xNext = gaussianInnovLogLikelihoodStep
      (kalmanInnovCov (obsProj hNM) R Ppred) (xNext - obsProj hNM *ᵥ mPred) := by rfl
/-- Rao–Blackwellized particle filter effective sample size `ESS = (∑_{i=1}^{N_p} w_i²)⁻¹`. -/
noncomputable def rbpfESS {Np : ℕ} (w : Fin Np → ℝ) : ℝ := (∑ i : Fin Np, w i ^ 2)⁻¹
theorem rbpfESS_def {Np : ℕ} (w : Fin Np → ℝ) : rbpfESS w = (∑ i : Fin Np, w i ^ 2)⁻¹ := by rfl
/-- For normalized nonnegative particle weights (`N_p > 0`), `ESS` lies in `[1, N_p]`. -/
theorem rbpfESS_bounds {Np : ℕ} (hNp : 0 < Np) {w : Fin Np → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) : 1 ≤ rbpfESS w ∧ rbpfESS w ≤ Np := by
  have hNpR : (0 : ℝ) < Np := Nat.cast_pos.mpr hNp
  have hUpper : ∑ i : Fin Np, w i ^ 2 ≤ 1 := by
    rw [← hw1]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi1 : w i ≤ 1 := by rw [← hw1]; exact Finset.single_le_sum (fun j _ ↦ hw0 j) (by simp)
    nlinarith [hw0 i]
  have hLower : (Np : ℝ)⁻¹ ≤ ∑ i : Fin Np, w i ^ 2 := by
    have hsq : 0 ≤ ∑ i : Fin Np, (w i - (Np : ℝ)⁻¹) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ht : ∀ i, (w i - (Np : ℝ)⁻¹) ^ 2 = w i ^ 2 - 2 * (Np : ℝ)⁻¹ * w i + ((Np : ℝ)⁻¹) ^ 2 :=
      fun _ ↦ by ring
    have hexp : (∑ i, (w i - (Np : ℝ)⁻¹) ^ 2) = (∑ i, w i ^ 2) - (Np : ℝ)⁻¹ := by
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpR.ne']; ring
    linarith
  rw [rbpfESS_def]
  exact ⟨by simpa using inv_anti₀ (lt_of_lt_of_le (inv_pos.mpr hNpR) hLower) hUpper,
    by simpa using inv_anti₀ (inv_pos.mpr hNpR) hLower⟩
/-- Uniform particle weights `w_i = 1 / N_p` achieve maximal effective sample size `N_p`. -/
theorem rbpfESS_uniform {Np : ℕ} (hNp : 0 < Np) : rbpfESS (fun _ : Fin Np ↦ (Np : ℝ)⁻¹) = Np := by
  have hNpR : (Np : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNp).ne'
  rw [rbpfESS_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNpR]
/-- Degenerate single-particle weight `w = e_{i₀}` has minimal effective sample size `1`. -/
@[simp, grind =] theorem rbpfESS_single {Np : ℕ} (i₀ : Fin Np) :
    rbpfESS (Pi.single i₀ (1 : ℝ)) = 1 := by
  rw [rbpfESS_def, Fintype.sum_eq_single i₀] <;> [simp; exact fun i hi ↦ by simp [hi]]
/-- Normalization of empirical particle weights aggregated over `SwitchingCode P`. -/
theorem sum_ofReal_empiricalCode_eq_one {Np P : ℕ} {w : Fin Np → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (cPart : Fin Np → SwitchingCode P) :
    ∑ c : SwitchingCode P, ENNReal.ofReal (∑ i : Fin Np, if cPart i = c then w i else 0) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hw0 i; exact le_rfl], Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) ↦ by simp :
    ∀ x ∈ Finset.univ, (∑ y : SwitchingCode P, if cPart x = y then w x else 0) = w x),
    hw1, ENNReal.ofReal_one]

section CodeEntropy
variable {Np P : ℕ} (w : Fin Np → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
variable (cPart : Fin Np → SwitchingCode P)
/-- Empirical full-code filtering PMF `p̂(c) = ∑_{i=1}^{N_p} w_i 1{c^{(i)} = c}`. -/
noncomputable def empiricalCodePMF : PMF (SwitchingCode P) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (∑ i : Fin Np, if cPart i = c then w i else 0))
    (sum_ofReal_empiricalCode_eq_one hw0 hw1 cPart)
theorem empiricalCodePMF_def : empiricalCodePMF w hw0 hw1 cPart =
    PMF.ofFintype (fun c ↦ ENNReal.ofReal (∑ i : Fin Np, if cPart i = c then w i else 0))
      (sum_ofReal_empiricalCode_eq_one hw0 hw1 cPart) := by rfl
@[simp, grind =] theorem empiricalCodePMF_apply (c : SwitchingCode P) :
    empiricalCodePMF w hw0 hw1 cPart c =
      ENNReal.ofReal (∑ i : Fin Np, if cPart i = c then w i else 0) := PMF.ofFintype_apply _ c
/-- Full-code RBPF filtering entropy in bits `H_{t,code} / log 2`. -/
noncomputable def codeEntropyBits : ℝ :=
  pmfShannonEntropyReal (empiricalCodePMF w hw0 hw1 cPart) / Real.log 2
theorem codeEntropyBits_def : codeEntropyBits w hw0 hw1 cPart =
    pmfShannonEntropyReal (empiricalCodePMF w hw0 hw1 cPart) / Real.log 2 := by rfl
/-- Full-code filtering entropy in bits takes values in `[0, P]`. -/
theorem codeEntropyBits_bounds :
    0 ≤ codeEntropyBits w hw0 hw1 cPart ∧ codeEntropyBits w hw0 hw1 cPart ≤ P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; rw [codeEntropyBits_def]
  refine ⟨div_nonneg (pmfShannonEntropyReal_nonneg _) hlog2.le, (div_le_iff₀ hlog2).mpr ?_⟩
  have hle := pmfShannonEntropyReal_le_log_card (empiricalCodePMF w hw0 hw1 cPart)
  rwa [card_switchingCode, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hle
end CodeEntropy

section MeanCodeEntropy
variable {Np P : ℕ} (w : ℕ → Fin Np → ℝ) (hw0 : ∀ t i, 0 ≤ w t i) (hw1 : ∀ t, ∑ i, w t i = 1)
variable (cPart : ℕ → Fin Np → SwitchingCode P)
/-- Time-averaged full-code RBPF filtering entropy `H_c` (in bits) over `t = 1, ..., T - 1`. -/
noncomputable def meanCodeEntropyBits (T : ℕ) : ℝ :=
  ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1),
    codeEntropyBits (w t) (hw0 t) (hw1 t) (cPart t)
theorem meanCodeEntropyBits_def (T : ℕ) : meanCodeEntropyBits w hw0 hw1 cPart T =
    ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1),
      codeEntropyBits (w t) (hw0 t) (hw1 t) (cPart t) := by rfl
/-- For `2 ≤ T`, the time-averaged filtering switching-code entropy `H_c` lies in `[0, P]`. -/
theorem meanCodeEntropyBits_bounds {T : ℕ} (hT : 2 ≤ T) :
    0 ≤ meanCodeEntropyBits w hw0 hw1 cPart T ∧ meanCodeEntropyBits w hw0 hw1 cPart T ≤ P := by
  rw [meanCodeEntropyBits_def]; have hTpos : (0 : ℝ) < (T - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  refine ⟨mul_nonneg (inv_nonneg.mpr hTpos.le)
    (Finset.sum_nonneg fun t _ ↦ (codeEntropyBits_bounds (w t) (hw0 t) (hw1 t) (cPart t)).1), ?_⟩
  have hsum : (∑ t ∈ Finset.Icc 1 (T - 1), codeEntropyBits (w t) (hw0 t) (hw1 t) (cPart t)) ≤
      ((T - 1 : ℕ) : ℝ) * (P : ℝ) :=
    (Finset.sum_le_sum fun t _ ↦ (codeEntropyBits_bounds (w t) (hw0 t) (hw1 t) (cPart t)).2
      ).trans_eq (by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show T - 1 + 1 - 1 = T - 1 by omega])
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)).trans_eq
    (inv_mul_cancel_left₀ hTpos.ne' (P : ℝ))
end MeanCodeEntropy

section MIR
variable {ι : Type*} [Fintype ι]
/-- Missing-information ratio `MIR = 1 - tr(I_obs) / tr(I_comp)`. -/
noncomputable def missingInfoRatio (Iobs Icomp : Matrix ι ι ℝ) : ℝ := 1 - Iobs.trace / Icomp.trace
theorem missingInfoRatio_def (Iobs Icomp : Matrix ι ι ℝ) :
    missingInfoRatio Iobs Icomp = 1 - Iobs.trace / Icomp.trace := by rfl
/-- Trace-difference form `MIR = tr(I_comp - I_obs) / tr(I_comp)` when `tr(I_comp) ≠ 0`. -/
theorem missingInfoRatio_eq_sub_trace_div {Iobs Icomp : Matrix ι ι ℝ} (hTr : Icomp.trace ≠ 0) :
    missingInfoRatio Iobs Icomp = (Icomp - Iobs).trace / Icomp.trace := by
  rw [missingInfoRatio_def, trace_sub, sub_div, div_self hTr]
/-- Whenever `I_obs ⪰ 0`, `I_comp - I_obs ⪰ 0`, and `tr(I_comp) > 0`, `MIR` lies in `[0, 1]`. -/
theorem missingInfoRatio_mem_Icc {Iobs Icomp : Matrix ι ι ℝ}
    (hObs : Iobs.PosSemidef) (hDiff : (Icomp - Iobs).PosSemidef) (hTr : 0 < Icomp.trace) :
    missingInfoRatio Iobs Icomp ∈ Set.Icc 0 1 := by
  have h0 := hDiff.trace_nonneg; rw [trace_sub] at h0; rw [missingInfoRatio_def]
  exact ⟨sub_nonneg.mpr ((div_le_one hTr).mpr (by linarith)),
    sub_le_self 1 (div_nonneg hObs.trace_nonneg hTr.le)⟩
/-- In a smooth positive finite latent model, `MIR = tr(I_miss) / tr(E[I_comp | x]) ∈ [0, 1]`. -/
theorem missingInfoRatio_marginal_mem_Icc {Z : Type*} [DecidableEq ι] [Fintype Z]
    {q : (ι → ℝ) → Z → ℝ} {θ : ι → ℝ} (hq : ∀ z, ContDiffAt ℝ 2 (fun θ' ↦ q θ' z) θ)
    (hq0 : ∀ z, 0 < q θ z) (hm : 0 < marginalDensity q θ)
    (hObs : (observedInfoMatrix (marginalDensity q) θ).PosSemidef)
    (hTr : 0 < (expectedCompleteInfoMatrix q θ).trace) :
    missingInfoRatio (observedInfoMatrix (marginalDensity q) θ) (expectedCompleteInfoMatrix q θ) =
        (missingInfoMatrix q θ).trace / (expectedCompleteInfoMatrix q θ).trace ∧
      missingInfoRatio (observedInfoMatrix (marginalDensity q) θ)
        (expectedCompleteInfoMatrix q θ) ∈ Set.Icc 0 1 := by
  refine ⟨?_, missingInfoRatio_mem_Icc hObs
    (posSemidef_expectedCompleteInfoMatrix_sub_observedInfoMatrix hq hq0 hm) hTr⟩
  rw [missingInfoRatio_eq_sub_trace_div hTr.ne', observedInfoMatrix_marginalDensity_of_contDiffAt
    hq (fun z ↦ (hq0 z).ne') hm.ne', sub_sub_cancel]
end MIR

/-- Sequential Monte Carlo normalizing-constant estimator `Ẑ_θ(t, L)` on a length-`L` window. -/
def rbpfWindowZ {Np : ℕ} (w ℓ : ℕ → Fin Np → ℝ) (t L : ℕ) : ℝ :=
  ∏ s ∈ Finset.Icc 1 L, ∑ i : Fin Np, w (t + s - 1) i * ℓ (t + s) i
theorem rbpfWindowZ_def {Np : ℕ} (w ℓ : ℕ → Fin Np → ℝ) (t L : ℕ) : rbpfWindowZ w ℓ t L =
    ∏ s ∈ Finset.Icc 1 L, ∑ i : Fin Np, w (t + s - 1) i * ℓ (t + s) i := by rfl
/-- Additive decomposition of `log Ẑ_θ(t, L)` into per-step predictive log-increments. -/
theorem log_rbpfWindowZ_eq_sum {Np : ℕ} {w ℓ : ℕ → Fin Np → ℝ} {t L : ℕ}
    (hpos : ∀ s ∈ Finset.Icc 1 L, 0 < ∑ i : Fin Np, w (t + s - 1) i * ℓ (t + s) i) :
    Real.log (rbpfWindowZ w ℓ t L) =
      ∑ s ∈ Finset.Icc 1 L, Real.log (∑ i : Fin Np, w (t + s - 1) i * ℓ (t + s) i) := by
  rw [rbpfWindowZ_def, Real.log_prod fun s hs ↦ (hpos s hs).ne']
/-- Held-out windowed conditional log-evidence normalized per window, step `L`, and dim `N`. -/
noncomputable def windowedEvidence {nWin : ℕ} (L N : ℕ) (tStart : Fin nWin → ℕ)
    (Zhat : ℕ → ℕ → ℝ) : ℝ :=
  ((nWin : ℝ) * (L : ℝ) * (N : ℝ))⁻¹ * ∑ k : Fin nWin, Real.log (Zhat (tStart k) L)
theorem windowedEvidence_def {nWin : ℕ} (L N : ℕ) (tStart : Fin nWin → ℕ) (Zhat : ℕ → ℕ → ℝ) :
    windowedEvidence L N tStart Zhat =
      ((nWin : ℝ) * (L : ℝ) * (N : ℝ))⁻¹ * ∑ k : Fin nWin, Real.log (Zhat (tStart k) L) := by rfl

section QoIs
variable {B : Type*} [Fintype B]
/-- Laplace-smoothed empirical histogram distribution over state-space bins `B`. -/
noncomputable def laplaceSmoothedDist (counts : B → ℕ) (αSmooth : ℝ) : B → ℝ :=
  fun b ↦ ((counts b : ℝ) + αSmooth) / ((∑ b' : B, (counts b' : ℝ)) + Fintype.card B * αSmooth)
theorem laplaceSmoothedDist_def (counts : B → ℕ) (αSmooth : ℝ) :
    laplaceSmoothedDist counts αSmooth = fun b ↦
      ((counts b : ℝ) + αSmooth) / ((∑ b' : B, (counts b' : ℝ)) + Fintype.card B * αSmooth) := by
  rfl
@[simp, grind =] theorem laplaceSmoothedDist_apply (counts : B → ℕ) (αSmooth : ℝ) (b : B) :
    laplaceSmoothedDist counts αSmooth b = ((counts b : ℝ) + αSmooth) /
      ((∑ b' : B, (counts b' : ℝ)) + Fintype.card B * αSmooth) := by rfl
/-- Strict positivity of `laplaceSmoothedDist` for `α_smooth > 0`. -/
theorem laplaceSmoothedDist_pos [Nonempty B] (counts : B → ℕ) {αSmooth : ℝ} (hα : 0 < αSmooth)
    (b : B) : 0 < laplaceSmoothedDist counts αSmooth b := by
  rw [laplaceSmoothedDist_apply]
  exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα)
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hα))
/-- Normalization `∑_b p̂(b) = 1` of `laplaceSmoothedDist` for `α_smooth > 0`. -/
theorem sum_laplaceSmoothedDist_eq_one [Nonempty B] (counts : B → ℕ) {αSmooth : ℝ}
    (hα : 0 < αSmooth) : ∑ b : B, laplaceSmoothedDist counts αSmooth b = 1 := by
  simp only [laplaceSmoothedDist_apply, ← Finset.sum_div]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact div_self (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hα)).ne'
/-- State-space divergence `D_stsp = KL(p̂_gen ‖ p̂_true)` between Laplace-smoothed histograms. -/
noncomputable def stateSpaceDiv (countsGen countsTrue : B → ℕ) (αSmooth : ℝ) : ℝ :=
  discreteKLDiv (laplaceSmoothedDist countsGen αSmooth) (laplaceSmoothedDist countsTrue αSmooth)
theorem stateSpaceDiv_def (countsGen countsTrue : B → ℕ) (αSmooth : ℝ) :
    stateSpaceDiv countsGen countsTrue αSmooth = discreteKLDiv
      (laplaceSmoothedDist countsGen αSmooth) (laplaceSmoothedDist countsTrue αSmooth) := by rfl
/-- Gibbs nonnegativity `0 ≤ D_stsp` of state-space divergence for `α_smooth > 0`. -/
theorem stateSpaceDiv_nonneg [Nonempty B] (countsGen countsTrue : B → ℕ) {αSmooth : ℝ}
    (hα : 0 < αSmooth) : 0 ≤ stateSpaceDiv countsGen countsTrue αSmooth :=
  discreteKLDiv_nonneg (fun b ↦ (laplaceSmoothedDist_pos countsGen hα b).le)
    (fun b ↦ (laplaceSmoothedDist_pos countsTrue hα b).le)
    (sum_laplaceSmoothedDist_eq_one countsGen hα) (sum_laplaceSmoothedDist_eq_one countsTrue hα)
    (fun b hq ↦ absurd hq (laplaceSmoothedDist_pos countsTrue hα b).ne')
/-- Identical histogram counts yield zero state-space divergence `D_stsp = 0`. -/
@[simp, grind =] theorem stateSpaceDiv_self (counts : B → ℕ) (αSmooth : ℝ) :
    stateSpaceDiv counts counts αSmooth = 0 := discreteKLDiv_self _
end QoIs

section Benettin
variable {M : ℕ} (R : ℕ → Matrix (Fin M) (Fin M) ℝ) (T : ℕ)
/-- Discrete-time Benettin QR Lyapunov exponent `λ̂_k = T⁻¹ ∑_{t=1}^T log |R_{t, kk}|`. -/
noncomputable def benettinLyapunovDisc (k : Fin M) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Real.log |R t k k|
theorem benettinLyapunovDisc_def :
    benettinLyapunovDisc R T = fun k ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Real.log |R t k k| := by
  rfl
@[simp, grind =] theorem benettinLyapunovDisc_apply (k : Fin M) :
    benettinLyapunovDisc R T k = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Real.log |R t k k| := by rfl
end Benettin
/-- Sum of discrete-time Benettin QR Lyapunov exponents equals mean `log |det J_t|` along QR. -/
theorem sum_benettinLyapunovDisc_eq_log_abs_det {M : ℕ} {J Q R : ℕ → Matrix (Fin M) (Fin M) ℝ}
    {T : ℕ} (hQR : ∀ t ∈ Finset.Icc 1 T, J t * Q (t - 1) = Q t * R t)
    (hQ : ∀ t ≤ T, (Q t).det = 1 ∨ (Q t).det = -1)
    (hTri : ∀ t ∈ Finset.Icc 1 T, (R t).BlockTriangular id)
    (hDiag : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin M, R t k k ≠ 0) :
    ∑ k : Fin M, benettinLyapunovDisc R T k =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Real.log |(J t).det| := by
  simp only [benettinLyapunovDisc_apply, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← Real.log_prod fun k _ ↦ abs_ne_zero.mpr (hDiag t ht k), ← Finset.abs_prod,
    ← det_of_isUpperTriangular (hTri t ht)]
  have hAbsQ : ∀ s ≤ T, |(Q s).det| = 1 := fun s hs ↦ by rcases hQ s hs with h | h <;> simp [h]
  have hdet := congrArg (fun A ↦ |A.det|) (hQR t ht)
  rw [det_mul, det_mul, abs_mul, abs_mul, hAbsQ t (Finset.mem_Icc.mp ht).2,
    hAbsQ (t - 1) (by have := (Finset.mem_Icc.mp ht).2; omega), mul_one, one_mul] at hdet
  rw [hdet]

/-- Full PAL-RNN parameter tuple `(θ_drift, σ_proc, σ_obs)` across SAEM configurations. -/
@[ext] structure PALRNNParams (M P : ℕ) where
  /-- Deterministic AL-RNN drift parameters `(a, W, h)`. -/
  drift : ALRNNParams M P
  /-- Process-noise standard deviation `σ_proc`. -/
  σProc : ℝ
  /-- Observation-noise standard deviation `σ_obs`. -/
  σObs : ℝ
/-- Particle-SAEM fine-tuning configuration (`baseline`, noise-only `calib`, or `fullSAEM`). -/
inductive SAEMConfig where
  /-- Evaluate at initialization without parameter updates. -/
  | baseline
  /-- Calibrate `(σ_proc, σ_obs)` only while holding `θ_drift` fixed. -/
  | calib
  /-- Jointly update both `θ_drift` and `(σ_proc, σ_obs)`. -/
  | fullSAEM
  deriving DecidableEq, Repr

section SAEM
variable {M P : ℕ}
/-- Single damped SAEM update `θ^{(r+1)} = (1 - α_M) θ^{(r)} + α_M θ̃^{(r)}` on active blocks. -/
def saemUpdateStep (cfg : SAEMConfig) (αM : ℝ) (θ θTilde : PALRNNParams M P) : PALRNNParams M P :=
  match cfg with
  | .baseline => θ
  | .calib => ⟨θ.drift, (1 - αM) * θ.σProc + αM * θTilde.σProc,
               (1 - αM) * θ.σObs + αM * θTilde.σObs⟩
  | .fullSAEM =>
      ⟨⟨(1 - αM) • θ.drift.a + αM • θTilde.drift.a, (1 - αM) • θ.drift.W + αM • θTilde.drift.W,
        (1 - αM) • θ.drift.h + αM • θTilde.drift.h⟩,
       (1 - αM) * θ.σProc + αM * θTilde.σProc, (1 - αM) * θ.σObs + αM * θTilde.σObs⟩
theorem saemUpdateStep_def (cfg : SAEMConfig) (αM : ℝ) (θ θTilde : PALRNNParams M P) :
    saemUpdateStep cfg αM θ θTilde = match cfg with
      | .baseline => θ
      | .calib => ⟨θ.drift, (1 - αM) * θ.σProc + αM * θTilde.σProc,
                   (1 - αM) * θ.σObs + αM * θTilde.σObs⟩
      | .fullSAEM =>
          ⟨⟨(1 - αM) • θ.drift.a + αM • θTilde.drift.a,
            (1 - αM) • θ.drift.W + αM • θTilde.drift.W,
            (1 - αM) • θ.drift.h + αM • θTilde.drift.h⟩,
           (1 - αM) * θ.σProc + αM * θTilde.σProc, (1 - αM) * θ.σObs + αM * θTilde.σObs⟩ := by rfl
@[simp, grind =] theorem saemUpdateStep_baseline (αM : ℝ) (θ θTilde : PALRNNParams M P) :
    saemUpdateStep .baseline αM θ θTilde = θ := by rfl
@[simp, grind =] theorem saemUpdateStep_calib (αM : ℝ) (θ θTilde : PALRNNParams M P) :
    saemUpdateStep .calib αM θ θTilde = ⟨θ.drift, (1 - αM) * θ.σProc + αM * θTilde.σProc,
      (1 - αM) * θ.σObs + αM * θTilde.σObs⟩ := by rfl
@[simp, grind =] theorem saemUpdateStep_fullSAEM (αM : ℝ) (θ θTilde : PALRNNParams M P) :
    saemUpdateStep .fullSAEM αM θ θTilde =
      ⟨⟨(1 - αM) • θ.drift.a + αM • θTilde.drift.a, (1 - αM) • θ.drift.W + αM • θTilde.drift.W,
        (1 - αM) • θ.drift.h + αM • θTilde.drift.h⟩,
       (1 - αM) * θ.σProc + αM * θTilde.σProc, (1 - αM) * θ.σObs + αM * θTilde.σObs⟩ := by rfl
/-- `R`-iteration damped SAEM parameter trajectory starting from `θ₀`. -/
def saemUpdateIter (cfg : SAEMConfig) (αM : ℝ) (θ₀ : PALRNNParams M P)
    (mStepSeq : ℕ → PALRNNParams M P) : ℕ → PALRNNParams M P
  | 0 => θ₀
  | r + 1 => saemUpdateStep cfg αM (saemUpdateIter cfg αM θ₀ mStepSeq r) (mStepSeq r)
section IterProps
variable (αM : ℝ) (θ₀ : PALRNNParams M P) (mStepSeq : ℕ → PALRNNParams M P)
@[simp, grind =] theorem saemUpdateIter_zero (cfg : SAEMConfig) :
    saemUpdateIter cfg αM θ₀ mStepSeq 0 = θ₀ := by rfl
@[simp, grind =] theorem saemUpdateIter_succ (cfg : SAEMConfig) (r : ℕ) :
    saemUpdateIter cfg αM θ₀ mStepSeq (r + 1) =
      saemUpdateStep cfg αM (saemUpdateIter cfg αM θ₀ mStepSeq r) (mStepSeq r) := by rfl
/-- Under `baseline`, all SAEM iterations equal `θ₀`. -/
@[simp, grind =] theorem saemUpdateIter_baseline (R : ℕ) :
    saemUpdateIter .baseline αM θ₀ mStepSeq R = θ₀ := by
  induction R with | zero => rfl | succ _ ih => simp [ih]
/-- **Noise-only (`calib`) SAEM drift invariance**: any sequence of `R` `calib` SAEM updates
leaves `.drift` strictly equal to `θ₀.drift`. -/
@[simp, grind =] theorem saemUpdateIter_calib_drift_eq (R : ℕ) :
    (saemUpdateIter .calib αM θ₀ mStepSeq R).drift = θ₀.drift := by
  induction R with | zero => rfl | succ _ ih => simp [ih]
/-- Deterministic hard-gated free-running AL-RNN rollouts are invariant under `calib` SAEM. -/
theorem autonomousRollout_saemUpdateIter_calib_eq (R : ℕ) (z₁ : Fin M → ℝ) :
    autonomousRollout (alrnnStep (saemUpdateIter .calib αM θ₀ mStepSeq R).drift) z₁ =
      autonomousRollout (alrnnStep θ₀.drift) z₁ := by rw [saemUpdateIter_calib_drift_eq]
/-- Forced ITF rollouts are also invariant under `calib` SAEM updates. -/
theorem itfRollout_saemUpdateIter_calib_eq {N : ℕ} (hNM : N ≤ M) (R τ : ℕ)
    (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) :
    itfRollout hNM (saemUpdateIter .calib αM θ₀ mStepSeq R).drift τ z₁ x =
      itfRollout hNM θ₀.drift τ z₁ x := by rw [saemUpdateIter_calib_drift_eq]
end IterProps
end SAEM
end Papers.arxiv_2604_25904
