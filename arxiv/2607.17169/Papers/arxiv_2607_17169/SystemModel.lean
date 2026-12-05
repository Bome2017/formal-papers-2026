module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Li, Shuangzhi Li, Uchechukwu Awada,
   Jiankang Zhang, "Joint Channel Estimation and Dynamics-Aware Grouping for Time-Varying
   RIS-Assisted OTA Federated Learning", arXiv:2607.17169 (v1),
   https://arxiv.org/abs/2607.17169v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# RIS-Assisted OTA Federated Learning System Model

Formalization of the system model and per-round signal processing equations from Sections II and
III.A--C of `arXiv:2607.17169v1` ("Joint Channel Estimation and Dynamics-Aware Grouping for
Time-Varying RIS-Assisted OTA Federated Learning").

## Main declarations

- Federated learning objective and updates: `localEmpiricalLoss`, `globalEmpiricalLoss`,
  `flUserWeight`, `idealWeightedUpdate`, `globalModelUpdate`, `reptileMetaUpdate`, together with
  `globalEmpiricalLoss_eq_total_avg`, `sum_flUserWeight_eq_card`, and
  `globalModelUpdate_ideal_eq_fedavg`.
- RIS-assisted propagation and Jakes AR(1) mobility model: `pathLossRU`, `pathLossBU`,
  `completeChannel`, `dopplerShift`, `jakesCorr`, `ar1FadingStep`, `cascadedEffectiveVec`,
  `directLinkProj`, `effectiveScalarChannel`, `pilotSlotChannel`, `pilotSignalSlot`,
  `pilotSignalVec`, and theorems `abs_jakesCorr_le_one`, `one_sub_jakesCorr_sq_nonneg`,
  `ar1FadingStep_second_moment`, `ar1FadingStep_cross_inner`, and `pilotSignalVec_apply_eq_slot`.
- Over-the-air aggregation (AirComp), transmit power control, and error decomposition:
  `updateMean`, `updateVariance`, `updateStd`, `normalizedSymbol`, `userRecoveryScale`,
  `aircompRecoveryScale`, `transmitEqualizer`, `aircompReceivedSignal`, `aircompReconstruct`,
  `aggNmse`, `proxyNmse`, `complexVecToRealPair`, `gruCalibrationLoss`, and theorems
  `sum_normalizedSymbol_eq_zero`, `norm_sq_normalizedSymbol_eq_dim`,
  `norm_sq_transmitEqualizer_le_powerBudget`, `otaError_eq_sum_misalign_add_noise`, and
  `otaError_perfect_csi_eq_noise`.

## Source correspondence

- Section II.A (`sec:FL`): `localEmpiricalLoss`, `globalEmpiricalLoss`, `flUserWeight`,
  `idealWeightedUpdate`, `globalModelUpdate`.
- Section II.B (`sec:Pilot`): `pathLossRU`, `pathLossBU`, `completeChannel`, `dopplerShift`,
  `jakesCorr`, `ar1FadingStep`, `cascadedEffectiveVec`, `directLinkProj`,
  `effectiveScalarChannel`, `pilotSignalVec`.
- Section II.C & Section III.C (`sec:OTA`, `sec:Round`): `updateMean`, `updateVariance`,
  `normalizedSymbol`, `userRecoveryScale`, `aircompRecoveryScale`, `transmitEqualizer`,
  `aircompReceivedSignal`, `aircompReconstruct`, `aggNmse`, `proxyNmse`.
- Section III.A--B (`sec:GRU`, `sec:Personalization`): `complexVecToRealPair`,
  `gruCalibrationLoss`, `reptileMetaUpdate`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2607_17169

open MeasureTheory

@[expose] public section

private lemma euclideanSpace_sum_apply {𝕜 ι α : Type*} [RCLike 𝕜]
    (s : Finset α) (f : α → EuclideanSpace 𝕜 ι) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i :=
  map_sum (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜) f s

private noncomputable def complexRealInnerBilin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ RCLike.re (inner ℂ x y)
          map_add' := fun y₁ y₂ ↦ by simp [inner_add_right]
          map_smul' := fun r y ↦ by
            have hsmul : inner ℂ x (r • y) = (r : ℂ) * inner ℂ x y := by
              rw [← Complex.coe_smul]
              exact inner_smul_right x y (r : ℂ)
            simp [hsmul] }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp [inner_add_left]
      map_smul' := fun r x ↦ by
        ext y
        have hsmul : inner ℂ (r • x) y = (r : ℂ) * inner ℂ x y := by
          rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
        simp [hsmul] }
    1
    (fun x y ↦ by
      have hre : |RCLike.re (inner ℂ x y)| ≤ ‖inner ℂ x y‖ := by
        rw [RCLike.re_eq_complex_re, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_nonneg (inner ℂ x y).im]
      simpa [one_mul] using hre.trans (norm_inner_le_norm x y))

private lemma complexRealInnerBilin_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) :
    complexRealInnerBilin x y = RCLike.re (inner ℂ x y) := rfl

/-! ### Section II.A: Federated Learning System -/

/-- Local empirical risk `F_k(w; D_k)` of user `k` averaged over its `Q_k` local samples. -/
noncomputable def localEmpiricalLoss {D Qk : ℕ} {Sample : Type*}
    (loss : EuclideanSpace ℝ (Fin D) → Sample → ℝ)
    (samples : Fin Qk → Sample) (w : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ i : Fin Qk, loss w (samples i)) / (Qk : ℝ)

theorem localEmpiricalLoss_def {D Qk : ℕ} {Sample : Type*}
    (loss : EuclideanSpace ℝ (Fin D) → Sample → ℝ)
    (samples : Fin Qk → Sample) (w : EuclideanSpace ℝ (Fin D)) :
    localEmpiricalLoss loss samples w = (∑ i : Fin Qk, loss w (samples i)) / (Qk : ℝ) := rfl

/-- Global empirical risk minimization objective `F(w) = (1 / Q) ∑_k Q_k F_k(w; D_k)`. -/
noncomputable def globalEmpiricalLoss {D K : ℕ} {Sample : Type*}
    (loss : EuclideanSpace ℝ (Fin D) → Sample → ℝ)
    (Q : Fin K → ℕ) (samples : ∀ k : Fin K, Fin (Q k) → Sample)
    (w : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ k : Fin K, (Q k : ℝ) * localEmpiricalLoss loss (samples k) w) /
    (∑ k : Fin K, (Q k : ℝ))

theorem globalEmpiricalLoss_def {D K : ℕ} {Sample : Type*}
    (loss : EuclideanSpace ℝ (Fin D) → Sample → ℝ)
    (Q : Fin K → ℕ) (samples : ∀ k : Fin K, Fin (Q k) → Sample)
    (w : EuclideanSpace ℝ (Fin D)) :
    globalEmpiricalLoss loss Q samples w =
      (∑ k : Fin K, (Q k : ℝ) * localEmpiricalLoss loss (samples k) w) /
        (∑ k : Fin K, (Q k : ℝ)) := rfl

/-- Equivalent total-sample average representation of `globalEmpiricalLoss` when each `Q k > 0`. -/
theorem globalEmpiricalLoss_eq_total_avg {D K : ℕ} {Sample : Type*}
    (loss : EuclideanSpace ℝ (Fin D) → Sample → ℝ)
    (Q : Fin K → ℕ) (hQ : ∀ k : Fin K, 0 < Q k)
    (samples : ∀ k : Fin K, Fin (Q k) → Sample)
    (w : EuclideanSpace ℝ (Fin D)) :
    globalEmpiricalLoss loss Q samples w =
      (∑ k : Fin K, ∑ i : Fin (Q k), loss w (samples k i)) / (∑ k : Fin K, (Q k : ℝ)) := by
  rw [globalEmpiricalLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (Q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ k).ne'
  rw [localEmpiricalLoss_def, mul_div_cancel₀ _ hk]

/-- Aggregation weight `ω_k^r = Q_k^r / ((1 / K) ∑_i Q_i^r)` of user `k` in a round. -/
noncomputable def flUserWeight {K : ℕ} (Q : Fin K → ℝ) (k : Fin K) : ℝ :=
  Q k / ((1 / (K : ℝ)) * ∑ i : Fin K, Q i)

theorem flUserWeight_def {K : ℕ} (Q : Fin K → ℝ) (k : Fin K) :
    flUserWeight Q k = Q k / ((1 / (K : ℝ)) * ∑ i : Fin K, Q i) := rfl

theorem flUserWeight_nonneg {K : ℕ} {Q : Fin K → ℝ}
    (hQ : ∀ k : Fin K, 0 ≤ Q k) (k : Fin K) :
    0 ≤ flUserWeight Q k := by
  rw [flUserWeight_def]
  refine div_nonneg (hQ k) (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hQ i))

theorem sum_flUserWeight_eq_card {K : ℕ} (hK : 0 < K) {Q : Fin K → ℝ}
    (hsum : 0 < ∑ i : Fin K, Q i) :
    ∑ k : Fin K, flUserWeight Q k = (K : ℝ) := by
  simp only [flUserWeight_def, ← Finset.sum_div]
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsumNe : ∑ i : Fin K, Q i ≠ 0 := hsum.ne'
  field_simp [hKr, hsumNe]

/-- Ideal weighted global model update `r^r = ∑_k ω_k^r Δw_k^r`. -/
noncomputable def idealWeightedUpdate {D K : ℕ}
    (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  ∑ k : Fin K, ω k • dw k

theorem idealWeightedUpdate_def {D K : ℕ}
    (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D)) :
    idealWeightedUpdate ω dw = ∑ k : Fin K, ω k • dw k := rfl

@[simp]
theorem idealWeightedUpdate_apply {D K : ℕ}
    (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    idealWeightedUpdate ω dw d = ∑ k : Fin K, ω k * dw k d := by
  simp [idealWeightedUpdate_def, euclideanSpace_sum_apply]

/-- Global model update `w^{r+1} = w^r + (1 / ∑_k ω_k^r) • rHat^r`. -/
noncomputable def globalModelUpdate {D K : ℕ}
    (w : EuclideanSpace ℝ (Fin D)) (ω : Fin K → ℝ)
    (rHat : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  w + (∑ k : Fin K, ω k)⁻¹ • rHat

theorem globalModelUpdate_def {D K : ℕ}
    (w : EuclideanSpace ℝ (Fin D)) (ω : Fin K → ℝ)
    (rHat : EuclideanSpace ℝ (Fin D)) :
    globalModelUpdate w ω rHat = w + (∑ k : Fin K, ω k)⁻¹ • rHat := rfl

@[simp]
theorem globalModelUpdate_apply {D K : ℕ}
    (w : EuclideanSpace ℝ (Fin D)) (ω : Fin K → ℝ)
    (rHat : EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    globalModelUpdate w ω rHat d = w d + (∑ k : Fin K, ω k)⁻¹ * rHat d := by
  simp [globalModelUpdate_def]

/-- Under exact recovery `rHat = idealWeightedUpdate`, `globalModelUpdate` matches FedAvg
sample-weighted averaging. -/
theorem globalModelUpdate_ideal_eq_fedavg {D K : ℕ} (hK : 0 < K)
    {Q : Fin K → ℝ} (hsum : 0 < ∑ i : Fin K, Q i)
    (w : EuclideanSpace ℝ (Fin D)) (dw : Fin K → EuclideanSpace ℝ (Fin D)) :
    globalModelUpdate w (flUserWeight Q) (idealWeightedUpdate (flUserWeight Q) dw) =
      w + (∑ i : Fin K, Q i)⁻¹ • ∑ k : Fin K, Q k • dw k := by
  ext d
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsumNe : ∑ i : Fin K, Q i ≠ 0 := hsum.ne'
  rw [globalModelUpdate_apply, sum_flUserWeight_eq_card hK hsum, idealWeightedUpdate_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanSpace_sum_apply]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [flUserWeight_def]
  field_simp [hKr, hsumNe]

/-- Reptile-style outer meta-update `φ^{r+1} = φ^r + β_R • rHat_φ^r` (Section III.B). -/
noncomputable def reptileMetaUpdate {D : ℕ}
    (φ : EuclideanSpace ℝ (Fin D)) (βR : ℝ)
    (rHat : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  φ + βR • rHat

theorem reptileMetaUpdate_def {D : ℕ}
    (φ : EuclideanSpace ℝ (Fin D)) (βR : ℝ)
    (rHat : EuclideanSpace ℝ (Fin D)) :
    reptileMetaUpdate φ βR rHat = φ + βR • rHat := rfl

@[simp]
theorem reptileMetaUpdate_apply {D : ℕ}
    (φ : EuclideanSpace ℝ (Fin D)) (βR : ℝ)
    (rHat : EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    reptileMetaUpdate φ βR rHat d = φ d + βR * rHat d := by
  simp [reptileMetaUpdate_def]

/-! ### Section II.B: RIS-Assisted Pilot Observation Model -/

/-- Large-scale RIS-to-user path-loss coefficient `β_{RU,k}^r = max(‖P_k - P_R‖_2, d_min)^(-2)`. -/
noncomputable def pathLossRU (posUser posRIS : EuclideanSpace ℝ (Fin 2)) (dMin : ℝ) : ℝ :=
  (max ‖posUser - posRIS‖ dMin) ^ (-2 : ℝ)

theorem pathLossRU_def (posUser posRIS : EuclideanSpace ℝ (Fin 2)) (dMin : ℝ) :
    pathLossRU posUser posRIS dMin = (max ‖posUser - posRIS‖ dMin) ^ (-2 : ℝ) := rfl

theorem pathLossRU_pos (posUser posRIS : EuclideanSpace ℝ (Fin 2)) {dMin : ℝ}
    (hd : 0 < dMin) : 0 < pathLossRU posUser posRIS dMin := by
  rw [pathLossRU_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le hd (le_max_right _ _)) _

theorem pathLossRU_antitone {pos₁ pos₂ posRIS : EuclideanSpace ℝ (Fin 2)} {dMin : ℝ}
    (hd : 0 < dMin) (hle : ‖pos₁ - posRIS‖ ≤ ‖pos₂ - posRIS‖) :
    pathLossRU pos₂ posRIS dMin ≤ pathLossRU pos₁ posRIS dMin := by
  simp only [pathLossRU_def]
  have h1 : 0 < max ‖pos₁ - posRIS‖ dMin := lt_of_lt_of_le hd (le_max_right _ _)
  have h2 : max ‖pos₁ - posRIS‖ dMin ≤ max ‖pos₂ - posRIS‖ dMin :=
    max_le_max hle le_rfl
  exact Real.rpow_le_rpow_of_nonpos h1 h2 (by norm_num)

/-- Large-scale direct BS-to-user path-loss `β_{BU,k}^r = max(‖P_k - P_B‖_2, d_min)^(-α_d)`. -/
noncomputable def pathLossBU (posUser posBS : EuclideanSpace ℝ (Fin 2))
    (dMin αd : ℝ) : ℝ :=
  (max ‖posUser - posBS‖ dMin) ^ (-αd)

theorem pathLossBU_def (posUser posBS : EuclideanSpace ℝ (Fin 2)) (dMin αd : ℝ) :
    pathLossBU posUser posBS dMin αd = (max ‖posUser - posBS‖ dMin) ^ (-αd) := rfl

theorem pathLossBU_pos (posUser posBS : EuclideanSpace ℝ (Fin 2)) {dMin : ℝ}
    (hd : 0 < dMin) (αd : ℝ) : 0 < pathLossBU posUser posBS dMin αd := by
  rw [pathLossBU_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le hd (le_max_right _ _)) _

/-- Complete wireless channel vector `h_{x,k}^r = (√β / s₀) • g_{x,k}^r`. -/
noncomputable def completeChannel {N : ℕ} (β s₀ : ℝ)
    (g : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  ((Real.sqrt β / s₀ : ℝ) : ℂ) • g

theorem completeChannel_def {N : ℕ} (β s₀ : ℝ) (g : EuclideanSpace ℂ (Fin N)) :
    completeChannel β s₀ g = ((Real.sqrt β / s₀ : ℝ) : ℂ) • g := rfl

@[simp]
theorem completeChannel_apply {N : ℕ} (β s₀ : ℝ)
    (g : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    completeChannel β s₀ g n = ((Real.sqrt β / s₀ : ℝ) : ℂ) * g n := by
  simp [completeChannel_def]

/-- Doppler shift `f_{D,k} = v_k f_c / c`. -/
noncomputable def dopplerShift (v fc c : ℝ) : ℝ := v * fc / c

theorem dopplerShift_def (v fc c : ℝ) :
    dopplerShift v fc c = v * fc / c := rfl

/-- Jakes temporal correlation coefficient `α_k(Δ) = J_0(2π f_{D,k} Δ)`. -/
noncomputable def jakesCorr (v fc c delta : ℝ) : ℝ :=
  Real.besselJ 0 (2 * Real.pi * dopplerShift v fc c * delta)

theorem jakesCorr_def (v fc c delta : ℝ) :
    jakesCorr v fc c delta = Real.besselJ 0 (2 * Real.pi * dopplerShift v fc c * delta) := rfl

theorem abs_jakesCorr_le_one (v fc c delta : ℝ) : |jakesCorr v fc c delta| ≤ 1 := by
  rw [jakesCorr_def]
  simpa using Real.abs_besselJ_natCast_le_one 0 (2 * Real.pi * dopplerShift v fc c * delta)

theorem one_sub_jakesCorr_sq_nonneg (v fc c delta : ℝ) :
    0 ≤ 1 - (jakesCorr v fc c delta) ^ 2 := by
  have habs : |jakesCorr v fc c delta| ≤ 1 := abs_jakesCorr_le_one v fc c delta
  have hsq : (jakesCorr v fc c delta) ^ 2 ≤ 1 := by
    nlinarith [abs_le.mp habs]
  linarith

theorem jakesCorr_static (fc c delta : ℝ) : jakesCorr 0 fc c delta = 1 := by
  simp [jakesCorr_def, dopplerShift_def]

/-- AR(1) small-scale fading evolution step
`g_{new} = α g_{old} + √(1 - α^2) ξ`. -/
noncomputable def ar1FadingStep {N : ℕ} (α : ℝ)
    (g xi : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  (α : ℂ) • g + (Real.sqrt (1 - α ^ 2) : ℂ) • xi

theorem ar1FadingStep_def {N : ℕ} (α : ℝ)
    (g xi : EuclideanSpace ℂ (Fin N)) :
    ar1FadingStep α g xi = (α : ℂ) • g + (Real.sqrt (1 - α ^ 2) : ℂ) • xi := rfl

@[simp]
theorem ar1FadingStep_apply {N : ℕ} (α : ℝ)
    (g xi : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    ar1FadingStep α g xi n = (α : ℂ) * g n + (Real.sqrt (1 - α ^ 2) : ℂ) * xi n := by
  simp [ar1FadingStep_def]

/-- Stationarity of the second moment under the AR(1) Jakes recursion when `|α| ≤ 1`,
`g` is `m`-measurable, and `ξ` is conditionally zero-mean with equal second moment. -/
theorem ar1FadingStep_second_moment {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {N : ℕ} {α : ℝ} (hα : |α| ≤ 1)
    {g xi : Ω → EuclideanSpace ℂ (Fin N)}
    (hg_meas : AEStronglyMeasurable[m] g μ)
    (hg_int2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ)
    (hxi_int : Integrable xi μ)
    (hxi_int2 : Integrable (fun ω ↦ ‖xi ω‖ ^ 2) μ)
    (hxi_mean : μ[xi | m] =ᵐ[μ] 0)
    (hcross_int : Integrable (fun ω ↦ RCLike.re (inner ℂ (g ω) (xi ω))) μ)
    (hmom : ∫ ω, ‖xi ω‖ ^ 2 ∂μ = ∫ ω, ‖g ω‖ ^ 2 ∂μ) :
    ∫ ω, ‖ar1FadingStep α (g ω) (xi ω)‖ ^ 2 ∂μ = ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have hα_sq : 0 ≤ 1 - α ^ 2 := by
    have := abs_le.mp hα
    nlinarith
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt hα_sq
  have hcond_cross :
      μ[fun ω ↦ complexRealInnerBilin (g ω) (xi ω) | m] =ᵐ[μ]
        fun ω ↦ complexRealInnerBilin (g ω) (μ[xi | m] ω) :=
    condExp_bilin_of_aestronglyMeasurable_left
      (B := complexRealInnerBilin) hg_meas hcross_int hxi_int
  have hcross_zero : ∫ ω, RCLike.re (inner ℂ (g ω) (xi ω)) ∂μ = 0 := by
    have h1 : ∫ ω, complexRealInnerBilin (g ω) (xi ω) ∂μ =
        ∫ ω, μ[fun ω' ↦ complexRealInnerBilin (g ω') (xi ω') | m] ω ∂μ :=
      (integral_condExp hm).symm
    have h2 : ∫ ω, μ[fun ω' ↦ complexRealInnerBilin (g ω') (xi ω') | m] ω ∂μ =
        ∫ ω, complexRealInnerBilin (g ω) (μ[xi | m] ω) ∂μ :=
      integral_congr_ae hcond_cross
    have h3 : (fun ω ↦ complexRealInnerBilin (g ω) (μ[xi | m] ω)) =ᵐ[μ] 0 := by
      filter_upwards [hxi_mean] with ω hω
      simp [complexRealInnerBilin_apply, hω]
    calc
      ∫ ω, RCLike.re (inner ℂ (g ω) (xi ω)) ∂μ
          = ∫ ω, complexRealInnerBilin (g ω) (xi ω) ∂μ := rfl
      _ = ∫ ω, complexRealInnerBilin (g ω) (μ[xi | m] ω) ∂μ := by rw [h1, h2]
      _ = ∫ ω, (0 : ℝ) ∂μ := integral_congr_ae h3
      _ = 0 := by simp
  have hexpand : ∀ ω, ‖ar1FadingStep α (g ω) (xi ω)‖ ^ 2 =
      α ^ 2 * ‖g ω‖ ^ 2 + 2 * (α * β) * RCLike.re (inner ℂ (g ω) (xi ω)) +
        β ^ 2 * ‖xi ω‖ ^ 2 := by
    intro ω
    rw [ar1FadingStep_def]
    have hnorm := @norm_add_sq ℂ (EuclideanSpace ℂ (Fin N)) _ _ _
      ((α : ℂ) • g ω) ((β : ℂ) • xi ω)
    have h1 : ‖(α : ℂ) • g ω‖ ^ 2 = α ^ 2 * ‖g ω‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h2 : ‖(β : ℂ) • xi ω‖ ^ 2 = β ^ 2 * ‖xi ω‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h3 : RCLike.re (inner ℂ ((α : ℂ) • g ω) ((β : ℂ) • xi ω)) =
        (α * β) * RCLike.re (inner ℂ (g ω) (xi ω)) := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hmul : (α : ℂ) * ((β : ℂ) * inner ℂ (g ω) (xi ω)) =
          ((α * β : ℝ) : ℂ) * inner ℂ (g ω) (xi ω) := by
        push_cast; ring
      rw [hmul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    rw [h1, h2, h3] at hnorm
    linarith
  simp_rw [hexpand]
  have hi1 : Integrable (fun ω ↦ α ^ 2 * ‖g ω‖ ^ 2) μ := hg_int2.const_mul _
  have hi2 : Integrable (fun ω ↦ 2 * (α * β) * RCLike.re (inner ℂ (g ω) (xi ω))) μ :=
    hcross_int.const_mul _
  have hi3 : Integrable (fun ω ↦ β ^ 2 * ‖xi ω‖ ^ 2) μ := hxi_int2.const_mul _
  have h123 : ∫ ω, (α ^ 2 * ‖g ω‖ ^ 2 + 2 * (α * β) * RCLike.re (inner ℂ (g ω) (xi ω))) +
      β ^ 2 * ‖xi ω‖ ^ 2 ∂μ =
      (∫ ω, α ^ 2 * ‖g ω‖ ^ 2 + 2 * (α * β) * RCLike.re (inner ℂ (g ω) (xi ω)) ∂μ) +
        ∫ ω, β ^ 2 * ‖xi ω‖ ^ 2 ∂μ := integral_add (hi1.add hi2) hi3
  have h12 : ∫ ω, α ^ 2 * ‖g ω‖ ^ 2 + 2 * (α * β) * RCLike.re (inner ℂ (g ω) (xi ω)) ∂μ =
      (∫ ω, α ^ 2 * ‖g ω‖ ^ 2 ∂μ) +
        ∫ ω, 2 * (α * β) * RCLike.re (inner ℂ (g ω) (xi ω)) ∂μ := integral_add hi1 hi2
  rw [h123, h12]
  simp only [integral_const_mul]
  rw [hcross_zero, hmom, hβ_sq]
  ring

/-- Temporal cross-correlation preservation `E[Re ⟪g, g_next⟫] = α E[‖g‖^2]` under AR(1). -/
theorem ar1FadingStep_cross_inner {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {N : ℕ} (α : ℝ)
    {g xi : Ω → EuclideanSpace ℂ (Fin N)}
    (hg_meas : AEStronglyMeasurable[m] g μ)
    (hg_int2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ)
    (hxi_int : Integrable xi μ)
    (hxi_mean : μ[xi | m] =ᵐ[μ] 0)
    (hcross_int : Integrable (fun ω ↦ RCLike.re (inner ℂ (g ω) (xi ω))) μ) :
    ∫ ω, RCLike.re (inner ℂ (g ω) (ar1FadingStep α (g ω) (xi ω))) ∂μ =
      α * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have hcond_cross :
      μ[fun ω ↦ complexRealInnerBilin (g ω) (xi ω) | m] =ᵐ[μ]
        fun ω ↦ complexRealInnerBilin (g ω) (μ[xi | m] ω) :=
    condExp_bilin_of_aestronglyMeasurable_left
      (B := complexRealInnerBilin) hg_meas hcross_int hxi_int
  have hcross_zero : ∫ ω, RCLike.re (inner ℂ (g ω) (xi ω)) ∂μ = 0 := by
    have h1 : ∫ ω, complexRealInnerBilin (g ω) (xi ω) ∂μ =
        ∫ ω, μ[fun ω' ↦ complexRealInnerBilin (g ω') (xi ω') | m] ω ∂μ :=
      (integral_condExp hm).symm
    have h2 : ∫ ω, μ[fun ω' ↦ complexRealInnerBilin (g ω') (xi ω') | m] ω ∂μ =
        ∫ ω, complexRealInnerBilin (g ω) (μ[xi | m] ω) ∂μ :=
      integral_congr_ae hcond_cross
    have h3 : (fun ω ↦ complexRealInnerBilin (g ω) (μ[xi | m] ω)) =ᵐ[μ] 0 := by
      filter_upwards [hxi_mean] with ω hω
      simp [complexRealInnerBilin_apply, hω]
    calc
      ∫ ω, RCLike.re (inner ℂ (g ω) (xi ω)) ∂μ
          = ∫ ω, complexRealInnerBilin (g ω) (xi ω) ∂μ := rfl
      _ = ∫ ω, complexRealInnerBilin (g ω) (μ[xi | m] ω) ∂μ := by rw [h1, h2]
      _ = ∫ ω, (0 : ℝ) ∂μ := integral_congr_ae h3
      _ = 0 := by simp
  have hexpand : ∀ ω, RCLike.re (inner ℂ (g ω) (ar1FadingStep α (g ω) (xi ω))) =
      α * ‖g ω‖ ^ 2 + Real.sqrt (1 - α ^ 2) * RCLike.re (inner ℂ (g ω) (xi ω)) := by
    intro ω
    rw [ar1FadingStep_def, inner_add_right, inner_smul_right, inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  simp_rw [hexpand]
  have hadd := integral_add (hg_int2.const_mul α) (hcross_int.const_mul (Real.sqrt (1 - α ^ 2)))
  rw [hadd]
  simp only [integral_const_mul, hcross_zero, mul_zero, add_zero]

/-- Effective cascaded RIS-assisted channel vector
`u_k^r = (H_{BR} f^r)^* ⊙ h_{RU,k}^{r,τ}`. -/
noncomputable def cascadedEffectiveVec {N M : ℕ} (HBR : Matrix (Fin N) (Fin M) ℂ)
    (f : EuclideanSpace ℂ (Fin M)) (hRU : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n : Fin N ↦ star (HBR.mulVec f n) * hRU n)

theorem cascadedEffectiveVec_def {N M : ℕ} (HBR : Matrix (Fin N) (Fin M) ℂ)
    (f : EuclideanSpace ℂ (Fin M)) (hRU : EuclideanSpace ℂ (Fin N)) :
    cascadedEffectiveVec HBR f hRU =
      WithLp.toLp 2 (fun n : Fin N ↦ star (HBR.mulVec f n) * hRU n) := rfl

@[simp]
theorem cascadedEffectiveVec_apply {N M : ℕ} (HBR : Matrix (Fin N) (Fin M) ℂ)
    (f : EuclideanSpace ℂ (Fin M)) (hRU : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    cascadedEffectiveVec HBR f hRU n = star (HBR.mulVec f n) * hRU n := rfl

/-- Beamformed direct-link scalar projection `d_k^r = (f^r)^H h_{BU,k}^{r,τ}`. -/
noncomputable def directLinkProj {M : ℕ} (f hBU : EuclideanSpace ℂ (Fin M)) : ℂ :=
  inner ℂ f hBU

theorem directLinkProj_def {M : ℕ} (f hBU : EuclideanSpace ℂ (Fin M)) :
    directLinkProj f hBU = inner ℂ f hBU := rfl

/-- Effective scalar channel `c_k^r = (θ^r)^T u_k^r + χ_d d_k^r`. -/
noncomputable def effectiveScalarChannel {N : ℕ} (θ u : EuclideanSpace ℂ (Fin N))
    (directEnabled : Bool) (d : ℂ) : ℂ :=
  (∑ n : Fin N, θ n * u n) + if directEnabled then d else 0

theorem effectiveScalarChannel_def {N : ℕ} (θ u : EuclideanSpace ℂ (Fin N))
    (directEnabled : Bool) (d : ℂ) :
    effectiveScalarChannel θ u directEnabled d =
      (∑ n : Fin N, θ n * u n) + if directEnabled then d else 0 := rfl

theorem effectiveScalarChannel_false {N : ℕ} (θ u : EuclideanSpace ℂ (Fin N)) (d : ℂ) :
    effectiveScalarChannel θ u false d = ∑ n : Fin N, θ n * u n := by
  simp [effectiveScalarChannel_def]

/-- Pilot-slot effective scalar channel `c_{k,p}^r = (θ_p^r)^T u_k^r + χ_d d_k^r`. -/
noncomputable def pilotSlotChannel {N : ℕ} (θp u : EuclideanSpace ℂ (Fin N))
    (directEnabled : Bool) (d : ℂ) : ℂ :=
  effectiveScalarChannel θp u directEnabled d

theorem pilotSlotChannel_def {N : ℕ} (θp u : EuclideanSpace ℂ (Fin N))
    (directEnabled : Bool) (d : ℂ) :
    pilotSlotChannel θp u directEnabled d = effectiveScalarChannel θp u directEnabled d := rfl

/-- Scalar pilot observation `y_{k,p}^r = p_{k,p}^r c_{k,p}^r + n_{k,p}^r`. -/
noncomputable def pilotSignalSlot {N : ℕ} (pSym : ℂ) (θp u : EuclideanSpace ℂ (Fin N))
    (directEnabled : Bool) (d noise : ℂ) : ℂ :=
  pSym * pilotSlotChannel θp u directEnabled d + noise

theorem pilotSignalSlot_def {N : ℕ} (pSym : ℂ) (θp u : EuclideanSpace ℂ (Fin N))
    (directEnabled : Bool) (d noise : ℂ) :
    pilotSignalSlot pSym θp u directEnabled d noise =
      pSym * pilotSlotChannel θp u directEnabled d + noise := rfl

/-- Stacked received pilot vector `y_k^r = diag(p_k^r)(Θ^r u_k^r + χ_d d_k^r 1_P) + n_k^r`. -/
noncomputable def pilotSignalVec {P N : ℕ} (pVec : EuclideanSpace ℂ (Fin P))
    (Θ : Matrix (Fin P) (Fin N) ℂ) (u : EuclideanSpace ℂ (Fin N))
    (directEnabled : Bool) (d : ℂ) (noise : EuclideanSpace ℂ (Fin P)) :
    EuclideanSpace ℂ (Fin P) :=
  WithLp.toLp 2 (fun p : Fin P ↦
    pVec p * (Θ.mulVec u p + if directEnabled then d else 0) + noise p)

theorem pilotSignalVec_def {P N : ℕ} (pVec : EuclideanSpace ℂ (Fin P))
    (Θ : Matrix (Fin P) (Fin N) ℂ) (u : EuclideanSpace ℂ (Fin N))
    (directEnabled : Bool) (d : ℂ) (noise : EuclideanSpace ℂ (Fin P)) :
    pilotSignalVec pVec Θ u directEnabled d noise =
      WithLp.toLp 2 (fun p : Fin P ↦
        pVec p * (Θ.mulVec u p + if directEnabled then d else 0) + noise p) := rfl

@[simp]
theorem pilotSignalVec_apply {P N : ℕ} (pVec : EuclideanSpace ℂ (Fin P))
    (Θ : Matrix (Fin P) (Fin N) ℂ) (u : EuclideanSpace ℂ (Fin N))
    (directEnabled : Bool) (d : ℂ) (noise : EuclideanSpace ℂ (Fin P)) (p : Fin P) :
    pilotSignalVec pVec Θ u directEnabled d noise p =
      pVec p * (Θ.mulVec u p + if directEnabled then d else 0) + noise p := rfl

theorem pilotSignalVec_apply_eq_slot {P N : ℕ} (pVec : EuclideanSpace ℂ (Fin P))
    (Θ : Matrix (Fin P) (Fin N) ℂ) (u : EuclideanSpace ℂ (Fin N))
    (directEnabled : Bool) (d : ℂ) (noise : EuclideanSpace ℂ (Fin P)) (p : Fin P) :
    pilotSignalVec pVec Θ u directEnabled d noise p =
      pilotSignalSlot (pVec p) (WithLp.toLp 2 (Θ p)) u directEnabled d (noise p) := by
  simp [pilotSignalSlot_def, pilotSlotChannel_def, effectiveScalarChannel_def, Matrix.mulVec,
    dotProduct]

/-! ### Section II.C & Section III.C: Over-the-Air Aggregation & Power Control -/

/-- Empirical coordinate mean `μ_k^r = (1 / D) ∑_d Δw_k^r[d]`. -/
noncomputable def updateMean {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ d : Fin D, dw d) / (D : ℝ)

theorem updateMean_def {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) :
    updateMean dw = (∑ d : Fin D, dw d) / (D : ℝ) := rfl

/-- Empirical coordinate variance `(ν_k^r)^2 = (1 / D) ∑_d (Δw_k^r[d] - μ_k^r)^2`. -/
noncomputable def updateVariance {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ d : Fin D, (dw d - updateMean dw) ^ 2) / (D : ℝ)

theorem updateVariance_def {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) :
    updateVariance dw = (∑ d : Fin D, (dw d - updateMean dw) ^ 2) / (D : ℝ) := rfl

theorem updateVariance_nonneg {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) :
    0 ≤ updateVariance dw := by
  rw [updateVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun d _ ↦ sq_nonneg _) (Nat.cast_nonneg D)

/-- Empirical coordinate standard deviation `ν_k^r = √((ν_k^r)^2)`. -/
noncomputable def updateStd {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.sqrt (updateVariance dw)

theorem updateStd_def {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) :
    updateStd dw = Real.sqrt (updateVariance dw) := rfl

theorem updateStd_nonneg {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) : 0 ≤ updateStd dw :=
  Real.sqrt_nonneg _

theorem updateStd_sq {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) :
    (updateStd dw) ^ 2 = updateVariance dw :=
  Real.sq_sqrt (updateVariance_nonneg dw)

/-- Normalized zero-mean unit-variance symbol `s_k^r[d] = (Δw_k^r[d] - μ_k^r) / ν_k^r`. -/
noncomputable def normalizedSymbol {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun d : Fin D ↦ (dw d - updateMean dw) / updateStd dw)

theorem normalizedSymbol_def {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) :
    normalizedSymbol dw =
      WithLp.toLp 2 (fun d : Fin D ↦ (dw d - updateMean dw) / updateStd dw) := rfl

@[simp]
theorem normalizedSymbol_apply {D : ℕ} (dw : EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    normalizedSymbol dw d = (dw d - updateMean dw) / updateStd dw := rfl

theorem sum_normalizedSymbol_eq_zero {D : ℕ} (hD : 0 < D)
    (dw : EuclideanSpace ℝ (Fin D)) :
    ∑ d : Fin D, normalizedSymbol dw d = 0 := by
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  simp only [normalizedSymbol_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, updateMean_def]
  rw [mul_div_cancel_left₀ _ hDr, sub_self, zero_div]

theorem norm_sq_normalizedSymbol_eq_dim {D : ℕ} (hD : 0 < D)
    {dw : EuclideanSpace ℝ (Fin D)} (hν : 0 < updateStd dw) :
    ‖normalizedSymbol dw‖ ^ 2 = (D : ℝ) := by
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hν_sq : (updateStd dw) ^ 2 ≠ 0 := (sq_pos_of_pos hν).ne'
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [normalizedSymbol_apply, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
  have hsum : ∑ d : Fin D, (dw d - updateMean dw) ^ 2 = (D : ℝ) * (updateStd dw) ^ 2 := by
    rw [updateStd_sq, updateVariance_def, mul_div_cancel₀ _ hDr]
  rw [hsum, mul_div_cancel_right₀ _ hν_sq]

theorem update_decomp_normalizedSymbol {D : ℕ} {dw : EuclideanSpace ℝ (Fin D)}
    (hν : 0 < updateStd dw) (d : Fin D) :
    dw d = updateMean dw + updateStd dw * normalizedSymbol dw d := by
  rw [normalizedSymbol_apply, mul_div_cancel₀ _ hν.ne']
  ring

/-- Per-user power-constrained recovery scaling factor
`η_k^r = P_t |cHat_k^r|^2 / ((ω_k^r)^2 (ν_k^r)^2)`. -/
noncomputable def userRecoveryScale (Pt : ℝ) (cHat : ℂ) (ω ν : ℝ) : ℝ :=
  Pt * ‖cHat‖ ^ 2 / (ω ^ 2 * ν ^ 2)

theorem userRecoveryScale_def (Pt : ℝ) (cHat : ℂ) (ω ν : ℝ) :
    userRecoveryScale Pt cHat ω ν = Pt * ‖cHat‖ ^ 2 / (ω ^ 2 * ν ^ 2) := rfl

theorem userRecoveryScale_pos {Pt : ℝ} (hPt : 0 < Pt) {cHat : ℂ} (hc : cHat ≠ 0)
    {ω : ℝ} (hω : ω ≠ 0) {ν : ℝ} (hν : ν ≠ 0) :
    0 < userRecoveryScale Pt cHat ω ν := by
  rw [userRecoveryScale_def]
  exact div_pos (mul_pos hPt (sq_pos_of_pos (norm_pos_iff.mpr hc)))
    (mul_pos (sq_pos_iff.mpr hω) (sq_pos_iff.mpr hν))

/-- Receiver-side AirComp recovery scaling factor `η^r = min_k η_k^r`. -/
noncomputable def aircompRecoveryScale {K : ℕ} [NeZero K] (Pt : ℝ)
    (cHat : Fin K → ℂ) (ω ν : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ userRecoveryScale Pt (cHat k) (ω k) (ν k))

theorem aircompRecoveryScale_def {K : ℕ} [NeZero K] (Pt : ℝ)
    (cHat : Fin K → ℂ) (ω ν : Fin K → ℝ) :
    aircompRecoveryScale Pt cHat ω ν =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin K ↦ userRecoveryScale Pt (cHat k) (ω k) (ν k)) := rfl

theorem aircompRecoveryScale_le {K : ℕ} [NeZero K] (Pt : ℝ)
    (cHat : Fin K → ℂ) (ω ν : Fin K → ℝ) (k : Fin K) :
    aircompRecoveryScale Pt cHat ω ν ≤ userRecoveryScale Pt (cHat k) (ω k) (ν k) := by
  rw [aircompRecoveryScale_def]
  exact Finset.inf'_le _ (Finset.mem_univ k)

theorem aircompRecoveryScale_pos {K : ℕ} [NeZero K] {Pt : ℝ} (hPt : 0 < Pt)
    {cHat : Fin K → ℂ} (hc : ∀ k, cHat k ≠ 0)
    {ω : Fin K → ℝ} (hω : ∀ k, ω k ≠ 0)
    {ν : Fin K → ℝ} (hν : ∀ k, ν k ≠ 0) :
    0 < aircompRecoveryScale Pt cHat ω ν := by
  rw [aircompRecoveryScale_def, Finset.lt_inf'_iff]
  intro k _
  exact userRecoveryScale_pos hPt (hc k) (hω k) (hν k)

/-- Transmit pre-equalization factor `p_k^r = ω_k^r √η^r ν_k^r (cHat_k^r)^* / |cHat_k^r|^2`. -/
noncomputable def transmitEqualizer (ω η ν : ℝ) (cHat : ℂ) : ℂ :=
  ((ω * Real.sqrt η * ν : ℝ) : ℂ) * (star cHat / ((‖cHat‖ ^ 2 : ℝ) : ℂ))

theorem transmitEqualizer_def (ω η ν : ℝ) (cHat : ℂ) :
    transmitEqualizer ω η ν cHat =
      ((ω * Real.sqrt η * ν : ℝ) : ℂ) * (star cHat / ((‖cHat‖ ^ 2 : ℝ) : ℂ)) := rfl

theorem norm_sq_transmitEqualizer_eq {ω η ν : ℝ} (hη : 0 ≤ η)
    {cHat : ℂ} (hc : cHat ≠ 0) :
    ‖transmitEqualizer ω η ν cHat‖ ^ 2 = ω ^ 2 * η * ν ^ 2 / ‖cHat‖ ^ 2 := by
  rw [transmitEqualizer_def, norm_mul, norm_div, Complex.norm_real, norm_star,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_sq, mul_pow, div_pow]
  have hc_pos : 0 < ‖cHat‖ := norm_pos_iff.mpr hc
  have hc_ne : ‖cHat‖ ≠ 0 := hc_pos.ne'
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hη]
  field_simp [hc_ne]

/-- Power constraint satisfaction `|p_k^r|^2 ≤ P_t` for `η^r = min_j η_j^r`. -/
theorem norm_sq_transmitEqualizer_le_powerBudget {K : ℕ} [NeZero K] {Pt : ℝ} (hPt : 0 ≤ Pt)
    {cHat : Fin K → ℂ} (hc : ∀ k, cHat k ≠ 0)
    (ω ν : Fin K → ℝ) (hω : ∀ k, ω k ≠ 0) (hν : ∀ k, ν k ≠ 0) (k : Fin K) :
    ‖transmitEqualizer (ω k) (aircompRecoveryScale Pt cHat ω ν) (ν k) (cHat k)‖ ^ 2 ≤ Pt := by
  by_cases hη0 : 0 ≤ aircompRecoveryScale Pt cHat ω ν
  · rw [norm_sq_transmitEqualizer_eq hη0 (hc k)]
    have hle := aircompRecoveryScale_le Pt cHat ω ν k
    rw [userRecoveryScale_def] at hle
    have hden : 0 < (ω k) ^ 2 * (ν k) ^ 2 :=
      mul_pos (sq_pos_iff.mpr (hω k)) (sq_pos_iff.mpr (hν k))
    have hc_sq : 0 < ‖cHat k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hc k))
    have hmul : aircompRecoveryScale Pt cHat ω ν * ((ω k) ^ 2 * (ν k) ^ 2) ≤
        Pt * ‖cHat k‖ ^ 2 := (le_div_iff₀ hden).mp hle
    rw [div_le_iff₀ hc_sq]
    nlinarith
  · rw [transmitEqualizer_def, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hη0)]
    simpa using hPt

/-- Empirical slot-averaged transmit power satisfies
`(1/D) ∑_d |p_k^r s_k^r[d]|^2 = |p_k^r|^2 ≤ P_t`. -/
theorem empirical_tx_power_le_powerBudget {D K : ℕ} [NeZero K] (hD : 0 < D)
    {Pt : ℝ} (hPt : 0 ≤ Pt) {cHat : Fin K → ℂ} (hc : ∀ k, cHat k ≠ 0)
    (dw : Fin K → EuclideanSpace ℝ (Fin D)) (ω : Fin K → ℝ)
    (hω : ∀ k, ω k ≠ 0) (hν : ∀ k, 0 < updateStd (dw k)) (k : Fin K) :
    (∑ d : Fin D, ‖transmitEqualizer (ω k)
      (aircompRecoveryScale Pt cHat ω (fun j ↦ updateStd (dw j)))
      (updateStd (dw k)) (cHat k) * (normalizedSymbol (dw k) d : ℂ)‖ ^ 2) / (D : ℝ) ≤ Pt := by
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  set p := transmitEqualizer (ω k)
    (aircompRecoveryScale Pt cHat ω (fun j ↦ updateStd (dw j)))
    (updateStd (dw k)) (cHat k)
  have hsum : ∑ d : Fin D, ‖p * (normalizedSymbol (dw k) d : ℂ)‖ ^ 2 =
      ‖p‖ ^ 2 * (D : ℝ) := by
    simp_rw [norm_mul, Complex.norm_real, mul_pow, ← Finset.mul_sum]
    have hnorm := norm_sq_normalizedSymbol_eq_dim hD (hν k)
    rw [PiLp.norm_sq_eq_of_L2] at hnorm
    rw [← hnorm]
  rw [hsum, mul_div_cancel_right₀ _ hDr]
  exact norm_sq_transmitEqualizer_le_powerBudget hPt hc ω (fun j ↦ updateStd (dw j))
    hω (fun j ↦ (hν j).ne') k

/-- AirComp received vector at the BS `y^r[d] = ∑_k c_k^r p_k^r s_k^r[d] + n^r[d]`. -/
noncomputable def aircompReceivedSignal {D K : ℕ}
    (c p : Fin K → ℂ) (s : Fin K → EuclideanSpace ℝ (Fin D))
    (noise : EuclideanSpace ℂ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  WithLp.toLp 2 (fun d : Fin D ↦ (∑ k : Fin K, c k * p k * (s k d : ℂ)) + noise d)

theorem aircompReceivedSignal_def {D K : ℕ}
    (c p : Fin K → ℂ) (s : Fin K → EuclideanSpace ℝ (Fin D))
    (noise : EuclideanSpace ℂ (Fin D)) :
    aircompReceivedSignal c p s noise =
      WithLp.toLp 2 (fun d : Fin D ↦ (∑ k : Fin K, c k * p k * (s k d : ℂ)) + noise d) := rfl

@[simp]
theorem aircompReceivedSignal_apply {D K : ℕ}
    (c p : Fin K → ℂ) (s : Fin K → EuclideanSpace ℝ (Fin D))
    (noise : EuclideanSpace ℂ (Fin D)) (d : Fin D) :
    aircompReceivedSignal c p s noise d =
      (∑ k : Fin K, c k * p k * (s k d : ℂ)) + noise d := rfl

/-- BS linear reconstruction `rHat^r = (1 / √η^r) y^r + μBar^r 1`
(stored in `EuclideanSpace ℂ (Fin D)`). -/
noncomputable def aircompReconstruct {D K : ℕ} (η : ℝ) (ω μ : Fin K → ℝ)
    (y : EuclideanSpace ℂ (Fin D)) : EuclideanSpace ℂ (Fin D) :=
  ((Real.sqrt η)⁻¹ : ℂ) • y +
    WithLp.toLp 2 (fun _ : Fin D ↦ ((∑ k : Fin K, ω k * μ k : ℝ) : ℂ))

theorem aircompReconstruct_def {D K : ℕ} (η : ℝ) (ω μ : Fin K → ℝ)
    (y : EuclideanSpace ℂ (Fin D)) :
    aircompReconstruct η ω μ y =
      ((Real.sqrt η)⁻¹ : ℂ) • y +
        WithLp.toLp 2 (fun _ : Fin D ↦ ((∑ k : Fin K, ω k * μ k : ℝ) : ℂ)) := rfl

@[simp]
theorem aircompReconstruct_apply {D K : ℕ} (η : ℝ) (ω μ : Fin K → ℝ)
    (y : EuclideanSpace ℂ (Fin D)) (d : Fin D) :
    aircompReconstruct η ω μ y d =
      ((Real.sqrt η)⁻¹ : ℂ) * y d + ((∑ k : Fin K, ω k * μ k : ℝ) : ℂ) := by
  simp [aircompReconstruct_def]

/-- Exact algebraic AirComp error decomposition (Appendix A):
`rHat^r - r^r = ∑_k ω_k^r ν_k^r ϑ_k^r s_k^r + n^r / √η^r`, where
`ϑ_k^r = c_k^r (cHat_k^r)^* / |cHat_k^r|^2 - 1`. -/
theorem otaError_eq_sum_misalign_add_noise {D K : ℕ}
    {η : ℝ} (hη : 0 < η) (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D))
    (c : Fin K → ℂ) (cHat : Fin K → ℂ)
    (hν : ∀ k, 0 < updateStd (dw k))
    (noise : EuclideanSpace ℂ (Fin D)) :
    let μ := fun k ↦ updateMean (dw k)
    let ν := fun k ↦ updateStd (dw k)
    let s := fun k ↦ normalizedSymbol (dw k)
    let p := fun k ↦ transmitEqualizer (ω k) η (ν k) (cHat k)
    let y := aircompReceivedSignal c p s noise
    let ϑ := fun k ↦ c k * star (cHat k) / ((‖cHat k‖ ^ 2 : ℝ) : ℂ) - 1
    let rIdealC : EuclideanSpace ℂ (Fin D) :=
      WithLp.toLp 2 (fun d : Fin D ↦ (idealWeightedUpdate ω dw d : ℂ))
    aircompReconstruct η ω μ y - rIdealC =
      (∑ k : Fin K, ((ω k * ν k : ℝ) : ℂ) • (ϑ k • WithLp.toLp 2 (fun d ↦ (s k d : ℂ)))) +
        ((Real.sqrt η)⁻¹ : ℂ) • noise := by
  intro μ ν s p y ϑ rIdealC
  ext d
  have hsqrt_ne : (Real.sqrt η : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hη).ne'
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    aircompReconstruct_apply, aircompReceivedSignal_apply, y, rIdealC, idealWeightedUpdate_apply,
    euclideanSpace_sum_apply]
  have hideal : (∑ k : Fin K, ω k * dw k d : ℝ) =
      ∑ k : Fin K, ω k * μ k + ∑ k : Fin K, ω k * ν k * s k d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [update_decomp_normalizedSymbol (hν k) d]
    ring
  rw [hideal]
  push_cast
  have hterm : ((Real.sqrt η)⁻¹ : ℂ) * ∑ k : Fin K, c k * p k * (s k d : ℂ) -
      ∑ k : Fin K, (ω k : ℂ) * (ν k : ℂ) * (s k d : ℂ) =
      ∑ k : Fin K, (ω k : ℂ) * (ν k : ℂ) * (ϑ k * (s k d : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [p, ϑ, transmitEqualizer_def]
    have hmul_sqrt : ((Real.sqrt η)⁻¹ : ℂ) * ((Real.sqrt η : ℝ) : ℂ) = 1 :=
      inv_mul_cancel₀ hsqrt_ne
    calc
      ((Real.sqrt η)⁻¹ : ℂ) *
            (c k * (((ω k * Real.sqrt η * ν k : ℝ) : ℂ) *
              (star (cHat k) / ((‖cHat k‖ ^ 2 : ℝ) : ℂ))) * (s k d : ℂ)) -
          (ω k : ℂ) * (ν k : ℂ) * (s k d : ℂ)
          = (ω k : ℂ) * (ν k : ℂ) *
              ((c k * star (cHat k) / ((‖cHat k‖ ^ 2 : ℝ) : ℂ)) *
                (((Real.sqrt η)⁻¹ : ℂ) * (Real.sqrt η : ℂ))) * (s k d : ℂ) -
            (ω k : ℂ) * (ν k : ℂ) * (s k d : ℂ) := by
              push_cast; ring
      _ = (ω k : ℂ) * (ν k : ℂ) *
            ((c k * star (cHat k) / ((‖cHat k‖ ^ 2 : ℝ) : ℂ) - 1) * (s k d : ℂ)) := by
            rw [hmul_sqrt]; ring
  have hleft :
      ((Real.sqrt η)⁻¹ : ℂ) * (∑ k : Fin K, c k * p k * (s k d : ℂ) + noise d) +
          ∑ k : Fin K, (ω k : ℂ) * (μ k : ℂ) -
        (∑ k : Fin K, (ω k : ℂ) * (μ k : ℂ) + ∑ k : Fin K, (ω k : ℂ) * (ν k : ℂ) * (s k d : ℂ)) =
      (((Real.sqrt η)⁻¹ : ℂ) * ∑ k : Fin K, c k * p k * (s k d : ℂ) -
        ∑ k : Fin K, (ω k : ℂ) * (ν k : ℂ) * (s k d : ℂ)) +
          ((Real.sqrt η)⁻¹ : ℂ) * noise d := by ring
  rw [hleft, hterm]

/-- Under perfect CSI `cHat = c`, the OTA error reduces solely to rescaled receiver noise. -/
theorem otaError_perfect_csi_eq_noise {D K : ℕ}
    {η : ℝ} (hη : 0 < η) (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D))
    {c : Fin K → ℂ} (hc : ∀ k, c k ≠ 0)
    (hν : ∀ k, 0 < updateStd (dw k))
    (noise : EuclideanSpace ℂ (Fin D)) :
    let μ := fun k ↦ updateMean (dw k)
    let ν := fun k ↦ updateStd (dw k)
    let s := fun k ↦ normalizedSymbol (dw k)
    let p := fun k ↦ transmitEqualizer (ω k) η (ν k) (c k)
    let y := aircompReceivedSignal c p s noise
    let rIdealC : EuclideanSpace ℂ (Fin D) :=
      WithLp.toLp 2 (fun d : Fin D ↦ (idealWeightedUpdate ω dw d : ℂ))
    aircompReconstruct η ω μ y - rIdealC = ((Real.sqrt η)⁻¹ : ℂ) • noise := by
  have h := otaError_eq_sum_misalign_add_noise hη ω dw c c hν noise
  dsimp only at h ⊢
  rw [h]
  have hzero : ∀ k : Fin K,
      c k * star (c k) / ((‖c k‖ ^ 2 : ℝ) : ℂ) - 1 = 0 := fun k ↦ by
    have hc_sq : ((‖c k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hc k))).ne'
    have hmul : c k * star (c k) = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hmul, div_self hc_sq, sub_self]
  have hsum_zero :
      (∑ k : Fin K, ((ω k * updateStd (dw k) : ℝ) : ℂ) •
        ((c k * star (c k) / ((‖c k‖ ^ 2 : ℝ) : ℂ) - 1) •
          WithLp.toLp 2 (fun d : Fin D ↦ (normalizedSymbol (dw k) d : ℂ)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hzero k]; simp
  rw [hsum_zero, zero_add]

/-- AirComp aggregation NMSE `NMSE_agg^r = ‖rHat^r - r^r‖_2^2 / ‖r^r‖_2^2`. -/
noncomputable def aggNmse {D : ℕ} (rHat rIdeal : EuclideanSpace ℂ (Fin D)) : ℝ :=
  ‖rHat - rIdeal‖ ^ 2 / ‖rIdeal‖ ^ 2

theorem aggNmse_def {D : ℕ} (rHat rIdeal : EuclideanSpace ℂ (Fin D)) :
    aggNmse rHat rIdeal = ‖rHat - rIdeal‖ ^ 2 / ‖rIdeal‖ ^ 2 := rfl

/-- Proxy AirComp distortion `NMSE_proxy^r = σ_n^2 P_t / (η^r (∑_k ω_k^r)^2)`. -/
noncomputable def proxyNmse (σnSq Pt η sumWeights : ℝ) : ℝ :=
  σnSq * Pt / (η * sumWeights ^ 2)

theorem proxyNmse_def (σnSq Pt η sumWeights : ℝ) :
    proxyNmse σnSq Pt η sumWeights = σnSq * Pt / (η * sumWeights ^ 2) := rfl

theorem proxyNmse_pos {σnSq Pt η sumWeights : ℝ} (hσ : 0 < σnSq) (hPt : 0 < Pt)
    (hη : 0 < η) (hS : sumWeights ≠ 0) :
    0 < proxyNmse σnSq Pt η sumWeights := by
  rw [proxyNmse_def]
  exact div_pos (mul_pos hσ hPt) (mul_pos hη (sq_pos_iff.mpr hS))

theorem proxyNmse_antitone_in_eta {σnSq Pt η₁ η₂ sumWeights : ℝ}
    (hσ : 0 ≤ σnSq) (hPt : 0 ≤ Pt) (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) (hS : sumWeights ≠ 0) :
    proxyNmse σnSq Pt η₂ sumWeights ≤ proxyNmse σnSq Pt η₁ sumWeights := by
  simp only [proxyNmse_def]
  have hS2 : 0 < sumWeights ^ 2 := sq_pos_iff.mpr hS
  exact div_le_div_of_nonneg_left (mul_nonneg hσ hPt) (mul_pos hη₁ hS2)
    (mul_le_mul_of_nonneg_right hη hS2.le)

/-! ### Section III.A: GRU Complex-to-Real Observation Stacking and Calibration Loss -/

/-- Real-imaginary stacking `x_k^r = [Re y_k^r; Im y_k^r] ∈ ℝ^(2P)`. -/
noncomputable def complexVecToRealPair {P : ℕ} (y : EuclideanSpace ℂ (Fin P)) :
    EuclideanSpace ℝ (Fin (P + P)) :=
  WithLp.toLp 2 (Fin.append (fun p : Fin P ↦ (y p).re) (fun p : Fin P ↦ (y p).im))

theorem complexVecToRealPair_def {P : ℕ} (y : EuclideanSpace ℂ (Fin P)) :
    complexVecToRealPair y =
      WithLp.toLp 2 (Fin.append (fun p : Fin P ↦ (y p).re) (fun p : Fin P ↦ (y p).im)) := rfl

theorem norm_sq_complexVecToRealPair {P : ℕ} (y : EuclideanSpace ℂ (Fin P)) :
    ‖complexVecToRealPair y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [complexVecToRealPair_def, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_add]
  have h1 : ∑ i : Fin P, (Fin.append (fun p : Fin P ↦ (y p).re)
      (fun p : Fin P ↦ (y p).im) (Fin.castAdd P i)) ^ 2 = ∑ p : Fin P, (y p).re ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Fin.append_left]
  have h2 : ∑ i : Fin P, (Fin.append (fun p : Fin P ↦ (y p).re)
      (fun p : Fin P ↦ (y p).im) (Fin.natAdd P i)) ^ 2 = ∑ p : Fin P, (y p).im ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fin.append_right]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Local GRU calibration loss
`L_k^r = (1/2)‖hHat_t - hTilde_t‖^2 + (λ_α / 2)‖ΔhHat_τ - (hTilde_τ - hTilde_t)‖^2 + λ_β L_β`. -/
noncomputable def gruCalibrationLoss {N : ℕ}
    (hHatT ΔhHatτ hTildeT hTildeτ : EuclideanSpace ℂ (Fin N))
    (lamα lamβ lossβ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖hHatT - hTildeT‖ ^ 2 +
    (lamα / 2) * ‖ΔhHatτ - (hTildeτ - hTildeT)‖ ^ 2 + lamβ * lossβ

theorem gruCalibrationLoss_def {N : ℕ}
    (hHatT ΔhHatτ hTildeT hTildeτ : EuclideanSpace ℂ (Fin N)) (lamα lamβ lossβ : ℝ) :
    gruCalibrationLoss hHatT ΔhHatτ hTildeT hTildeτ lamα lamβ lossβ =
      (1 / 2 : ℝ) * ‖hHatT - hTildeT‖ ^ 2 +
        (lamα / 2) * ‖ΔhHatτ - (hTildeτ - hTildeT)‖ ^ 2 + lamβ * lossβ := rfl

theorem gruCalibrationLoss_nonneg {N : ℕ}
    (hHatT ΔhHatτ hTildeT hTildeτ : EuclideanSpace ℂ (Fin N))
    {lamα lamβ lossβ : ℝ} (hlamα : 0 ≤ lamα) (hlamβ : 0 ≤ lamβ) (hlβ : 0 ≤ lossβ) :
    0 ≤ gruCalibrationLoss hHatT ΔhHatτ hTildeT hTildeτ lamα lamβ lossβ := by
  rw [gruCalibrationLoss_def]
  positivity

end

end Papers.arxiv_2607_17169
