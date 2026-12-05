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

public import Papers.arxiv_2607_17169.SystemModel
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Over-the-Air Aggregation Error Bound (Lemma 1)

Formalization of Section IV.A Lemma 1, its uniform-boundedness remark, the perfect-CSI remark,
and the Appendix A proof from `arXiv:2607.17169v1` ("Joint Channel Estimation and Dynamics-Aware
Grouping for Time-Varying RIS-Assisted OTA Federated Learning"), under standard Lean axioms.

## Main declarations

- Core quantities: `misalignmentCoeff`, `csiMismatchFactor`, `lemma1BoundCoeff`,
  `lemma1UniformCoeff`, `otaError`, and `otaErrorReal`.
- Conditional second-moment helpers: `condExp_norm_sq_add_of_condExp_zero` and
  `condExp_norm_sq_real_smul`.
- Main bounds: `lemma1_condExp_otaError_le`, `lemma1_uniform_condExp_otaError_le`,
  `lemma1_perfect_csi_mismatch_zero`, and `lemma1_realPart_uniform_condExp_le`.
- Non-vacuous witness: `exists_lemma1_complexGaussian_witness`.

## Source correspondence

- Lemma 1 (`eq:lemma1_main`, `eq:lemma1_Cr`, `eq:Xi_CSI`, Appendix A `app:lemma1`):
  `misalignmentCoeff`, `csiMismatchFactor`, `lemma1BoundCoeff`, `lemma1_condExp_otaError_le`.
- Remark and uniform bound (`eq:lemma1_uni`, Appendix A):
  `lemma1UniformCoeff`, `lemma1_perfect_csi_mismatch_zero`,
  `lemma1_uniform_condExp_otaError_le`, `lemma1_realPart_uniform_condExp_le`.
-/

namespace Papers.arxiv_2607_17169

open MeasureTheory

public section

/-! ### Core Definitions and Basic Bounds -/

/-- CSI misalignment coefficient `ϑ_k^r = c_k^r (cHat_k^r)^* / |cHat_k^r|^2 - 1`. -/
noncomputable def misalignmentCoeff (c cHat : ℂ) : ℂ :=
  c * star cHat / ((‖cHat‖ ^ 2 : ℝ) : ℂ) - 1

/-- Definitional unfolding of `misalignmentCoeff`. -/
theorem misalignmentCoeff_def (c cHat : ℂ) :
    misalignmentCoeff c cHat = c * star cHat / ((‖cHat‖ ^ 2 : ℝ) : ℂ) - 1 := by rfl

/-- Multiplicative CSI mismatch factor
`Ξ_CSI^r = (P_t / σ_n^2) (∑_k |cHat_k^r|^2) (∑_k |ϑ_k^r|^2)`. -/
noncomputable def csiMismatchFactor {K : ℕ} (Pt σnSq : ℝ) (c cHat : Fin K → ℂ) : ℝ :=
  (Pt / σnSq) * (∑ k : Fin K, ‖cHat k‖ ^ 2) *
    (∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2)

/-- Definitional unfolding of `csiMismatchFactor`. -/
theorem csiMismatchFactor_def {K : ℕ} (Pt σnSq : ℝ) (c cHat : Fin K → ℂ) :
    csiMismatchFactor Pt σnSq c cHat =
      (Pt / σnSq) * (∑ k : Fin K, ‖cHat k‖ ^ 2) *
        (∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2) := by rfl

/-- Nonnegativity of `csiMismatchFactor` when `P_t ≥ 0` and `σ_n^2 ≥ 0`. -/
theorem csiMismatchFactor_nonneg {K : ℕ} {Pt σnSq : ℝ} (hPt : 0 ≤ Pt) (hσ : 0 ≤ σnSq)
    (c cHat : Fin K → ℂ) : 0 ≤ csiMismatchFactor Pt σnSq c cHat := by
  rw [csiMismatchFactor_def]
  refine mul_nonneg (mul_nonneg (div_nonneg hPt hσ) ?_) ?_ <;>
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Round-dependent Lemma 1 coefficient `C_r = D_φ ((∑_k ω_k^r)^2 / P_t) (1 + Ξ_CSI^r)`. -/
noncomputable def lemma1BoundCoeff (D : ℕ) (S Pt Ξ : ℝ) : ℝ :=
  (D : ℝ) * (S ^ 2 / Pt) * (1 + Ξ)

/-- Definitional unfolding of `lemma1BoundCoeff`. -/
theorem lemma1BoundCoeff_def (D : ℕ) (S Pt Ξ : ℝ) :
    lemma1BoundCoeff D S Pt Ξ = (D : ℝ) * (S ^ 2 / Pt) * (1 + Ξ) := by rfl

/-- Nonnegativity of `lemma1BoundCoeff` when `P_t ≥ 0` and `Ξ ≥ 0`. -/
theorem lemma1BoundCoeff_nonneg (D : ℕ) (S : ℝ) {Pt Ξ : ℝ} (hPt : 0 ≤ Pt) (hΞ : 0 ≤ Ξ) :
    0 ≤ lemma1BoundCoeff D S Pt Ξ := by
  rw [lemma1BoundCoeff_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg D) (div_nonneg (sq_nonneg S) hPt)) (by linarith)

/-- Uniform Lemma 1 bound constant
`CBar = D_φ ((K ωBar)^2 / P_t) (1 + (P_t / σ_n^2) C_{cHat} C_γ)`. -/
noncomputable def lemma1UniformCoeff (D K : ℕ) (ωBar Pt σnSq Cchat Cgamma : ℝ) : ℝ :=
  (D : ℝ) * (((K : ℝ) * ωBar) ^ 2 / Pt) * (1 + (Pt / σnSq) * Cchat * Cgamma)

/-- Definitional unfolding of `lemma1UniformCoeff`. -/
theorem lemma1UniformCoeff_def (D K : ℕ) (ωBar Pt σnSq Cchat Cgamma : ℝ) :
    lemma1UniformCoeff D K ωBar Pt σnSq Cchat Cgamma =
      (D : ℝ) * (((K : ℝ) * ωBar) ^ 2 / Pt) * (1 + (Pt / σnSq) * Cchat * Cgamma) := by rfl

/-- Nonnegativity of `lemma1UniformCoeff` under nonnegative parameters. -/
theorem lemma1UniformCoeff_nonneg (D K : ℕ) (ωBar : ℝ) {Pt σnSq Cchat Cgamma : ℝ}
    (hPt : 0 ≤ Pt) (hσ : 0 ≤ σnSq) (hCc : 0 ≤ Cchat) (hCg : 0 ≤ Cgamma) :
    0 ≤ lemma1UniformCoeff D K ωBar Pt σnSq Cchat Cgamma := by
  rw [lemma1UniformCoeff_def]
  have h1 : 0 ≤ (D : ℝ) * (((K : ℝ) * ωBar) ^ 2 / Pt) :=
    mul_nonneg (Nat.cast_nonneg D) (div_nonneg (sq_nonneg _) hPt)
  have h2 : 0 ≤ 1 + (Pt / σnSq) * Cchat * Cgamma := by
    have hmul : 0 ≤ (Pt / σnSq) * Cchat * Cgamma :=
      mul_nonneg (mul_nonneg (div_nonneg hPt hσ) hCc) hCg
    linarith
  exact mul_nonneg h1 h2

/-- Strict positivity of `lemma1UniformCoeff` under positive dimension, user count, weight cap,
transmit power, noise variance, and nonnegative mismatch bounds. -/
theorem lemma1UniformCoeff_pos {D K : ℕ} (hD : 0 < D) (hK : 0 < K) {ωBar Pt σnSq Cchat Cgamma : ℝ}
    (hω : 0 < ωBar) (hPt : 0 < Pt) (hσ : 0 < σnSq) (hCc : 0 ≤ Cchat) (hCg : 0 ≤ Cgamma) :
    0 < lemma1UniformCoeff D K ωBar Pt σnSq Cchat Cgamma := by
  rw [lemma1UniformCoeff_def]
  have h1 : 0 < (D : ℝ) * (((K : ℝ) * ωBar) ^ 2 / Pt) :=
    mul_pos (Nat.cast_pos.mpr hD)
      (div_pos (sq_pos_of_pos (mul_pos (Nat.cast_pos.mpr hK) hω)) hPt)
  have h2 : 0 < 1 + (Pt / σnSq) * Cchat * Cgamma := by
    have hmul : 0 ≤ (Pt / σnSq) * Cchat * Cgamma :=
      mul_nonneg (mul_nonneg (div_nonneg hPt.le hσ.le) hCc) hCg
    linarith
  exact mul_pos h1 h2

/-- Pointwise dominance of `lemma1BoundCoeff` by `lemma1UniformCoeff` under bounded weights and
bounded CSI terms. -/
theorem lemma1BoundCoeff_le_uniform {D K : ℕ} {S ωBar Pt σnSq Cchat Cgamma : ℝ}
    {c cHat : Fin K → ℂ} (hPt : 0 ≤ Pt) (hσ : 0 ≤ σnSq)
    (hS0 : 0 ≤ S) (hSK : S ≤ (K : ℝ) * ωBar)
    (hChat : ∑ k : Fin K, ‖cHat k‖ ^ 2 ≤ Cchat)
    (hGamma : ∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2 ≤ Cgamma) :
    lemma1BoundCoeff D S Pt (csiMismatchFactor Pt σnSq c cHat) ≤
      lemma1UniformCoeff D K ωBar Pt σnSq Cchat Cgamma := by
  rw [lemma1BoundCoeff_def, lemma1UniformCoeff_def, csiMismatchFactor_def]
  have hS_sq : S ^ 2 / Pt ≤ ((K : ℝ) * ωBar) ^ 2 / Pt :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hS0 hSK 2) hPt
  have hleft : (D : ℝ) * (S ^ 2 / Pt) ≤ (D : ℝ) * (((K : ℝ) * ωBar) ^ 2 / Pt) :=
    mul_le_mul_of_nonneg_left hS_sq (Nat.cast_nonneg D)
  have hleft_nn : 0 ≤ (D : ℝ) * (S ^ 2 / Pt) :=
    mul_nonneg (Nat.cast_nonneg D) (div_nonneg (sq_nonneg S) hPt)
  have hsumChat_nn : 0 ≤ ∑ k : Fin K, ‖cHat k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsumGamma_nn : 0 ≤ ∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : (∑ k : Fin K, ‖cHat k‖ ^ 2) *
      (∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2) ≤ Cchat * Cgamma :=
    mul_le_mul hChat hGamma hsumGamma_nn (hsumChat_nn.trans hChat)
  have hXi : (Pt / σnSq) * (∑ k : Fin K, ‖cHat k‖ ^ 2) *
      (∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2) ≤ (Pt / σnSq) * Cchat * Cgamma := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod (div_nonneg hPt hσ)
  have hright_nn : 0 ≤ 1 + (Pt / σnSq) * (∑ k : Fin K, ‖cHat k‖ ^ 2) *
      (∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2) := by
    have := csiMismatchFactor_nonneg hPt hσ c cHat
    rw [csiMismatchFactor_def] at this
    linarith
  exact mul_le_mul hleft (add_le_add_right hXi 1) hright_nn (hleft_nn.trans hleft)

/-- Over-the-air aggregation error vector `e_OTA^r = rHat^r - r^r` in `ℂ^D`. -/
noncomputable def otaError {D K : ℕ} [NeZero K] (Pt : ℝ)
    (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D))
    (c cHat : Fin K → ℂ) (noise : EuclideanSpace ℂ (Fin D)) :
    EuclideanSpace ℂ (Fin D) :=
  let ν := fun k ↦ updateStd (dw k)
  let η := aircompRecoveryScale Pt cHat ω ν
  let μ := fun k ↦ updateMean (dw k)
  let s := fun k ↦ normalizedSymbol (dw k)
  let p := fun k ↦ transmitEqualizer (ω k) η (ν k) (cHat k)
  let y := aircompReceivedSignal c p s noise
  let rIdealC : EuclideanSpace ℂ (Fin D) :=
    WithLp.toLp 2 (fun d : Fin D ↦ (idealWeightedUpdate ω dw d : ℂ))
  aircompReconstruct η ω μ y - rIdealC

/-- Definitional unfolding of `otaError`. -/
theorem otaError_def {D K : ℕ} [NeZero K] (Pt : ℝ)
    (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D))
    (c cHat : Fin K → ℂ) (noise : EuclideanSpace ℂ (Fin D)) :
    otaError Pt ω dw c cHat noise =
      let ν := fun k ↦ updateStd (dw k)
      let η := aircompRecoveryScale Pt cHat ω ν
      let μ := fun k ↦ updateMean (dw k)
      let s := fun k ↦ normalizedSymbol (dw k)
      let p := fun k ↦ transmitEqualizer (ω k) η (ν k) (cHat k)
      let y := aircompReceivedSignal c p s noise
      let rIdealC : EuclideanSpace ℂ (Fin D) :=
        WithLp.toLp 2 (fun d : Fin D ↦ (idealWeightedUpdate ω dw d : ℂ))
      aircompReconstruct η ω μ y - rIdealC := by rfl

/-- Real coordinate projection of `otaError` into `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def otaErrorReal {D K : ℕ} [NeZero K] (Pt : ℝ)
    (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D))
    (c cHat : Fin K → ℂ) (noise : EuclideanSpace ℂ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun d : Fin D ↦ (otaError Pt ω dw c cHat noise d).re)

/-- Definitional unfolding of `otaErrorReal`. -/
theorem otaErrorReal_def {D K : ℕ} [NeZero K] (Pt : ℝ)
    (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D))
    (c cHat : Fin K → ℂ) (noise : EuclideanSpace ℂ (Fin D)) :
    otaErrorReal Pt ω dw c cHat noise =
      WithLp.toLp 2 (fun d : Fin D ↦ (otaError Pt ω dw c cHat noise d).re) := by rfl

/-- Coordinate evaluation of `otaErrorReal`. -/
@[simp]
theorem otaErrorReal_apply {D K : ℕ} [NeZero K] (Pt : ℝ)
    (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D))
    (c cHat : Fin K → ℂ) (noise : EuclideanSpace ℂ (Fin D)) (d : Fin D) :
    otaErrorReal Pt ω dw c cHat noise d = (otaError Pt ω dw c cHat noise d).re := by rfl

/-- The squared Euclidean norm of the real projection of a complex vector is bounded by the
squared norm of the complex vector. -/
theorem norm_sq_realPart_euclideanSpace_le {D : ℕ} (z : EuclideanSpace ℂ (Fin D)) :
    ‖(WithLp.toLp 2 (fun d : Fin D ↦ (z d).re) : EuclideanSpace ℝ (Fin D))‖ ^ 2 ≤
      ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith [sq_nonneg (z d).im]

/-- Squared Euclidean norm of `otaErrorReal` is at most the squared norm of `otaError`. -/
theorem norm_sq_otaErrorReal_le {D K : ℕ} [NeZero K] (Pt : ℝ)
    (ω : Fin K → ℝ) (dw : Fin K → EuclideanSpace ℝ (Fin D))
    (c cHat : Fin K → ℂ) (noise : EuclideanSpace ℂ (Fin D)) :
    ‖otaErrorReal Pt ω dw c cHat noise‖ ^ 2 ≤ ‖otaError Pt ω dw c cHat noise‖ ^ 2 := by
  rw [otaErrorReal_def]
  exact norm_sq_realPart_euclideanSpace_le _

/-! ### Conditional Second-Moment Orthogonality and Scaling -/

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

/-- Conditional second-moment orthogonality: if `a` is `m`-measurable and `μ[b | m] = 0` a.e.,
then `μ[‖a + b‖^2 | m] = ‖a‖^2 + μ[‖b‖^2 | m]` a.e. -/
theorem condExp_norm_sq_add_of_condExp_zero {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {a b : Ω → E}
    (ha_meas : AEStronglyMeasurable[m] a μ)
    (ha_int2 : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hb_int : Integrable b μ)
    (hb_int2 : Integrable (fun ω ↦ ‖b ω‖ ^ 2) μ)
    (hb_mean : μ[b | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖a ω + b ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ‖a ω‖ ^ 2 + μ[fun ω ↦ ‖b ω‖ ^ 2 | m] ω := by
  have hcross_aesm : AEStronglyMeasurable (fun ω ↦ complexRealInnerBilin (a ω) (b ω)) μ :=
    complexRealInnerBilin.continuous₂.comp_aestronglyMeasurable
      ((ha_meas.mono hm).prodMk hb_int.aestronglyMeasurable)
  have hcross_int : Integrable (fun ω ↦ complexRealInnerBilin (a ω) (b ω)) μ := by
    refine ((ha_int2.add hb_int2).div_const 2).mono' hcross_aesm ?_
    filter_upwards with ω
    have hre : |RCLike.re (inner ℂ (a ω) (b ω))| ≤ ‖inner ℂ (a ω) (b ω)‖ := by
      rw [RCLike.re_eq_complex_re, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (inner ℂ (a ω) (b ω)).im]
    have hcs := hre.trans (norm_inner_le_norm (a ω) (b ω))
    have hsq : ‖a ω‖ * ‖b ω‖ ≤ (‖a ω‖ ^ 2 + ‖b ω‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖a ω‖ - ‖b ω‖)]
    simpa [complexRealInnerBilin_apply, Real.norm_eq_abs] using hcs.trans hsq
  have hcond_cross :
      μ[fun ω ↦ complexRealInnerBilin (a ω) (b ω) | m] =ᵐ[μ]
        fun ω ↦ complexRealInnerBilin (a ω) (μ[b | m] ω) :=
    condExp_bilin_of_aestronglyMeasurable_left complexRealInnerBilin ha_meas hcross_int hb_int
  have hcond_cross_zero : μ[fun ω ↦ 2 * complexRealInnerBilin (a ω) (b ω) | m] =ᵐ[μ] 0 := by
    have h2 : μ[fun ω ↦ 2 * complexRealInnerBilin (a ω) (b ω) | m] =ᵐ[μ]
        (2 : ℝ) • μ[fun ω ↦ complexRealInnerBilin (a ω) (b ω) | m] :=
      condExp_smul (2 : ℝ) (fun ω ↦ complexRealInnerBilin (a ω) (b ω)) m
    refine h2.trans ?_
    filter_upwards [hcond_cross, hb_mean] with ω hω1 hω2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hω1 hω2 ⊢
    rw [hω1, hω2, map_zero, mul_zero]
  have ha_sq_meas : AEStronglyMeasurable[m] (fun ω ↦ ‖a ω‖ ^ 2) μ :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable ha_meas
  have hcond_a : μ[fun ω ↦ ‖a ω‖ ^ 2 | m] =ᵐ[μ] fun ω ↦ ‖a ω‖ ^ 2 :=
    condExp_of_aestronglyMeasurable' hm ha_sq_meas ha_int2
  have hexpand :
      (fun ω ↦ ‖a ω + b ω‖ ^ 2) =
        (fun ω ↦ ‖a ω‖ ^ 2 + 2 * complexRealInnerBilin (a ω) (b ω)) +
          (fun ω ↦ ‖b ω‖ ^ 2) := by
    ext ω
    simp only [Pi.add_apply, complexRealInnerBilin_apply]
    exact @norm_add_sq ℂ E _ _ _ (a ω) (b ω)
  rw [hexpand]
  have hi12 : Integrable (fun ω ↦ ‖a ω‖ ^ 2 + 2 * complexRealInnerBilin (a ω) (b ω)) μ :=
    ha_int2.add (hcross_int.const_mul 2)
  refine (condExp_add hi12 hb_int2 m).trans ?_
  have hadd12 :
      μ[fun ω ↦ ‖a ω‖ ^ 2 + 2 * complexRealInnerBilin (a ω) (b ω) | m] =ᵐ[μ]
        μ[fun ω ↦ ‖a ω‖ ^ 2 | m] + μ[fun ω ↦ 2 * complexRealInnerBilin (a ω) (b ω) | m] :=
    condExp_add ha_int2 (hcross_int.const_mul 2) m
  filter_upwards [hadd12, hcond_a, hcond_cross_zero] with ω h12 ha0 hcz
  simp only [Pi.add_apply, Pi.zero_apply] at h12 ha0 hcz ⊢
  rw [h12, ha0, hcz, add_zero]

/-- Conditional expectation pull-out for squared norms scaled by an `m`-measurable real
scalar function. -/
theorem condExp_norm_sq_real_smul {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : Ω → ℝ} {b : Ω → E}
    (hc_meas : AEStronglyMeasurable[m] c μ)
    (hcb_int2 : Integrable (fun ω ↦ ‖(c ω : ℂ) • b ω‖ ^ 2) μ)
    (hb_int2 : Integrable (fun ω ↦ ‖b ω‖ ^ 2) μ) :
    μ[fun ω ↦ ‖(c ω : ℂ) • b ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ‖c ω‖ ^ 2 * μ[fun ω ↦ ‖b ω‖ ^ 2 | m] ω := by
  have heq : (fun ω ↦ ‖(c ω : ℂ) • b ω‖ ^ 2) =
      (fun ω ↦ ‖c ω‖ ^ 2) * (fun ω ↦ ‖b ω‖ ^ 2) := by
    ext ω
    simp only [Pi.mul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hc_sq_meas : AEStronglyMeasurable[m] (fun ω ↦ ‖c ω‖ ^ 2) μ :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hc_meas
  rw [heq]
  exact condExp_mul_of_aestronglyMeasurable_left hc_sq_meas (heq ▸ hcb_int2) hb_int2

/-! ### Private Measurability and Appendix A Helpers -/

private noncomputable def otaMisalignVec {D K : ℕ} (ω : Fin K → ℝ)
    (dw : Fin K → EuclideanSpace ℝ (Fin D)) (c cHat : Fin K → ℂ) :
    EuclideanSpace ℂ (Fin D) :=
  ∑ k : Fin K, ((ω k * updateStd (dw k) : ℝ) : ℂ) •
    (misalignmentCoeff (c k) (cHat k) •
      WithLp.toLp 2 (fun d : Fin D ↦ (normalizedSymbol (dw k) d : ℂ)))

private lemma aestronglyMeasurable_finset_sum {Ω E β : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [NormedAddCommGroup E]
    (s : Finset β) (f : β → Ω → E) (hf : ∀ b ∈ s, AEStronglyMeasurable[m] (f b) μ) :
    AEStronglyMeasurable[m] (fun u ↦ ∑ b ∈ s, f b u) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | @insert b t hbt ih =>
    have heq : (fun u ↦ ∑ x ∈ insert b t, f x u) = fun u ↦ f b u + ∑ x ∈ t, f x u := by
      ext u
      exact Finset.sum_insert hbt
    rw [heq]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma aestronglyMeasurable_div_real {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable[m] f μ) (hg : AEStronglyMeasurable[m] g μ) :
    AEStronglyMeasurable[m] (fun u ↦ f u / g u) μ := by
  have hmk : Measurable[m] (fun u ↦ hf.mk f u / hg.mk g u) :=
    hf.stronglyMeasurable_mk.measurable.div hg.stronglyMeasurable_mk.measurable
  exact hmk.stronglyMeasurable.aestronglyMeasurable.congr
    (by filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with u hu1 hu2; rw [hu1, hu2])

private lemma aestronglyMeasurable_inv_real {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable[m] f μ) :
    AEStronglyMeasurable[m] (fun u ↦ (f u)⁻¹) μ := by
  have hmk : Measurable[m] (fun u ↦ (hf.mk f u)⁻¹) :=
    hf.stronglyMeasurable_mk.measurable.inv
  exact hmk.stronglyMeasurable.aestronglyMeasurable.congr
    (hf.ae_eq_mk.mono fun u hu ↦ by dsimp only; rw [hu])

private lemma aestronglyMeasurable_div_complex {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {f g : Ω → ℂ}
    (hf : AEStronglyMeasurable[m] f μ) (hg : AEStronglyMeasurable[m] g μ) :
    AEStronglyMeasurable[m] (fun u ↦ f u / g u) μ := by
  have hmk : Measurable[m] (fun u ↦ hf.mk f u / hg.mk g u) :=
    hf.stronglyMeasurable_mk.measurable.div hg.stronglyMeasurable_mk.measurable
  exact hmk.stronglyMeasurable.aestronglyMeasurable.congr
    (by filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with u hu1 hu2; rw [hu1, hu2])

private lemma aestronglyMeasurable_finset_inf' {Ω β : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    (s : Finset β) (hs : s.Nonempty) (f : β → Ω → ℝ)
    (hf : ∀ b ∈ s, AEStronglyMeasurable[m] (f b) μ) :
    AEStronglyMeasurable[m] (fun u ↦ s.inf' hs (fun b ↦ f b u)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => cases Finset.not_nonempty_empty hs
  | @insert b t hbt ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun u ↦ (insert b t).inf' hs (fun x ↦ f x u)) =
          fun u ↦ min (f b u) (t.inf' ht (fun x ↦ f x u)) := by
        ext u
        exact Finset.inf'_insert ht _
      rw [heq]
      have ha := hf b (Finset.mem_insert_self b t)
      have hb := ih ht fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
      have hmk : Measurable[m] (fun u ↦ min (ha.mk (f b) u) (hb.mk _ u)) :=
        ha.stronglyMeasurable_mk.measurable.min hb.stronglyMeasurable_mk.measurable
      exact hmk.stronglyMeasurable.aestronglyMeasurable.congr
        (by filter_upwards [ha.ae_eq_mk, hb.ae_eq_mk] with u hu1 hu2; rw [hu1, hu2])
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst hte
      simpa using hf b (Finset.mem_insert_self b ∅)

private lemma aestronglyMeasurable_euclideanSpace_complex {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {D : ℕ}
    (f : Fin D → Ω → ℂ) (hf : ∀ d : Fin D, AEStronglyMeasurable[m] (f d) μ) :
    AEStronglyMeasurable[m]
      (fun u ↦ (WithLp.toLp 2 (fun d : Fin D ↦ f d u) : EuclideanSpace ℂ (Fin D))) μ := by
  classical
  have heq : (fun u ↦ (WithLp.toLp 2 (fun d : Fin D ↦ f d u) : EuclideanSpace ℂ (Fin D))) =
      fun u ↦ ∑ d : Fin D,
        (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single d (1 : ℂ))) (f d u) := by
    ext u d'
    have hproj : (∑ d : Fin D,
        (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single d (1 : ℂ))) (f d u)) d' =
        ∑ d : Fin D, ((ContinuousLinearMap.toSpanSingleton ℂ
          (EuclideanSpace.single d (1 : ℂ))) (f d u)) d' :=
      map_sum (EuclideanSpace.proj d' : EuclideanSpace ℂ (Fin D) →L[ℂ] ℂ) _ Finset.univ
    rw [hproj]
    simp [ContinuousLinearMap.toSpanSingleton_apply, PiLp.single_apply]
  rw [heq]
  exact aestronglyMeasurable_finset_sum Finset.univ _ fun d _ ↦
    (ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single d (1 : ℂ))).continuous.comp_aestronglyMeasurable (hf d)

private lemma aestronglyMeasurable_euclideanSpace_real {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {D : ℕ}
    (f : Fin D → Ω → ℝ) (hf : ∀ d : Fin D, AEStronglyMeasurable[m] (f d) μ) :
    AEStronglyMeasurable[m]
      (fun u ↦ (WithLp.toLp 2 (fun d : Fin D ↦ f d u) : EuclideanSpace ℝ (Fin D))) μ := by
  classical
  have heq : (fun u ↦ (WithLp.toLp 2 (fun d : Fin D ↦ f d u) : EuclideanSpace ℝ (Fin D))) =
      fun u ↦ ∑ d : Fin D,
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single d (1 : ℝ))) (f d u) := by
    ext u d'
    have hproj : (∑ d : Fin D,
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single d (1 : ℝ))) (f d u)) d' =
        ∑ d : Fin D, ((ContinuousLinearMap.toSpanSingleton ℝ
          (EuclideanSpace.single d (1 : ℝ))) (f d u)) d' :=
      map_sum (EuclideanSpace.proj d' : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) _ Finset.univ
    rw [hproj]
    simp [ContinuousLinearMap.toSpanSingleton_apply, PiLp.single_apply]
  rw [heq]
  exact aestronglyMeasurable_finset_sum Finset.univ _ fun d _ ↦
    (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single d (1 : ℝ))).continuous.comp_aestronglyMeasurable (hf d)

private lemma aestronglyMeasurable_dw_coord {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {D K : ℕ}
    {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    (hdw : AEStronglyMeasurable[m] dw μ) (k : Fin K) (d : Fin D) :
    AEStronglyMeasurable[m] (fun u ↦ dw u k d) μ := by
  have hdwk : AEStronglyMeasurable[m] (fun u ↦ dw u k) μ :=
    (continuous_apply k).comp_aestronglyMeasurable hdw
  exact (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) d).comp_aestronglyMeasurable hdwk

private lemma aestronglyMeasurable_updateMean {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {D K : ℕ}
    {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    (hdw : AEStronglyMeasurable[m] dw μ) (k : Fin K) :
    AEStronglyMeasurable[m] (fun u ↦ updateMean (dw u k)) μ := by
  simp_rw [updateMean_def, div_eq_mul_inv]
  exact (aestronglyMeasurable_finset_sum Finset.univ (fun d u ↦ dw u k d)
    fun d _ ↦ aestronglyMeasurable_dw_coord hdw k d).mul_const _

private lemma aestronglyMeasurable_updateStd {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {D K : ℕ}
    {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    (hdw : AEStronglyMeasurable[m] dw μ) (k : Fin K) :
    AEStronglyMeasurable[m] (fun u ↦ updateStd (dw u k)) μ := by
  simp_rw [updateStd_def, updateVariance_def, div_eq_mul_inv]
  have hmean := aestronglyMeasurable_updateMean hdw k
  have hvar : AEStronglyMeasurable[m] (fun u ↦ (∑ d : Fin D, (dw u k d - updateMean (dw u k)) ^ 2) *
      (D : ℝ)⁻¹) μ :=
    (aestronglyMeasurable_finset_sum Finset.univ
      (fun d u ↦ (dw u k d - updateMean (dw u k)) ^ 2) fun d _ ↦
        ((aestronglyMeasurable_dw_coord hdw k d).sub hmean).pow 2).mul_const _
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hvar

private lemma aestronglyMeasurable_aircompRecoveryScale {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {D K : ℕ} [NeZero K] (Pt : ℝ)
    {cHat : Ω → Fin K → ℂ} {ω : Ω → Fin K → ℝ} {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    (hcHat : AEStronglyMeasurable[m] cHat μ)
    (hω : AEStronglyMeasurable[m] ω μ)
    (hdw : AEStronglyMeasurable[m] dw μ) :
    AEStronglyMeasurable[m]
      (fun u ↦ aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k))) μ := by
  simp_rw [aircompRecoveryScale_def, userRecoveryScale_def]
  refine aestronglyMeasurable_finset_inf' Finset.univ Finset.univ_nonempty
    (fun k u ↦ Pt * ‖cHat u k‖ ^ 2 / ((ω u k) ^ 2 * (updateStd (dw u k)) ^ 2)) fun k _ ↦ ?_
  have hcHatk : AEStronglyMeasurable[m] (fun u ↦ cHat u k) μ :=
    (continuous_apply k).comp_aestronglyMeasurable hcHat
  have hωk : AEStronglyMeasurable[m] (fun u ↦ ω u k) μ :=
    (continuous_apply k).comp_aestronglyMeasurable hω
  have hstdk : AEStronglyMeasurable[m] (fun u ↦ updateStd (dw u k)) μ :=
    aestronglyMeasurable_updateStd hdw k
  have hnum : AEStronglyMeasurable[m] (fun u ↦ Pt * ‖cHat u k‖ ^ 2) μ :=
    aestronglyMeasurable_const.mul ((continuous_norm.pow 2).comp_aestronglyMeasurable hcHatk)
  have hden : AEStronglyMeasurable[m] (fun u ↦ (ω u k) ^ 2 * (updateStd (dw u k)) ^ 2) μ :=
    (hωk.pow 2).mul (hstdk.pow 2)
  exact aestronglyMeasurable_div_real hnum hden

private lemma aestronglyMeasurable_otaMisalignVec {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {D K : ℕ}
    {ω : Ω → Fin K → ℝ} {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    {c cHat : Ω → Fin K → ℂ}
    (hω : AEStronglyMeasurable[m] ω μ)
    (hdw : AEStronglyMeasurable[m] dw μ)
    (hc : AEStronglyMeasurable[m] c μ)
    (hcHat : AEStronglyMeasurable[m] cHat μ) :
    AEStronglyMeasurable[m] (fun u ↦ otaMisalignVec (ω u) (dw u) (c u) (cHat u)) μ := by
  simp only [otaMisalignVec]
  refine aestronglyMeasurable_finset_sum Finset.univ
    (fun k u ↦ ((ω u k * updateStd (dw u k) : ℝ) : ℂ) •
      (misalignmentCoeff (c u k) (cHat u k) •
        WithLp.toLp 2 (fun d : Fin D ↦ (normalizedSymbol (dw u k) d : ℂ)))) fun k _ ↦ ?_
  have hωk : AEStronglyMeasurable[m] (fun u ↦ ω u k) μ :=
    (continuous_apply k).comp_aestronglyMeasurable hω
  have hck : AEStronglyMeasurable[m] (fun u ↦ c u k) μ :=
    (continuous_apply k).comp_aestronglyMeasurable hc
  have hcHatk : AEStronglyMeasurable[m] (fun u ↦ cHat u k) μ :=
    (continuous_apply k).comp_aestronglyMeasurable hcHat
  have hmean := aestronglyMeasurable_updateMean hdw k
  have hstd := aestronglyMeasurable_updateStd hdw k
  have hϑ : AEStronglyMeasurable[m] (fun u ↦ misalignmentCoeff (c u k) (cHat u k)) μ := by
    simp_rw [misalignmentCoeff_def]
    have hnum := hck.mul (continuous_star.comp_aestronglyMeasurable hcHatk)
    have hden := Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((continuous_norm.pow 2).comp_aestronglyMeasurable hcHatk)
    exact (aestronglyMeasurable_div_complex hnum hden).sub aestronglyMeasurable_const
  have hscaleC : AEStronglyMeasurable[m]
      (fun u ↦ ((ω u k * updateStd (dw u k) : ℝ) : ℂ) *
        misalignmentCoeff (c u k) (cHat u k)) μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (hωk.mul hstd)).mul hϑ
  have hvec := aestronglyMeasurable_euclideanSpace_complex
    (fun d u ↦ (((ω u k * updateStd (dw u k) : ℝ) : ℂ) *
      misalignmentCoeff (c u k) (cHat u k)) * (normalizedSymbol (dw u k) d : ℂ)) fun d ↦ by
      have hsym : AEStronglyMeasurable[m] (fun u ↦ normalizedSymbol (dw u k) d) μ := by
        simp_rw [normalizedSymbol_apply]
        exact aestronglyMeasurable_div_real ((aestronglyMeasurable_dw_coord hdw k d).sub hmean) hstd
      exact hscaleC.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hsym)
  have heq : (fun u ↦ (WithLp.toLp 2 (fun d : Fin D ↦
      (((ω u k * updateStd (dw u k) : ℝ) : ℂ) *
        misalignmentCoeff (c u k) (cHat u k)) * (normalizedSymbol (dw u k) d : ℂ)) :
      EuclideanSpace ℂ (Fin D))) =
      fun u ↦ ((ω u k * updateStd (dw u k) : ℝ) : ℂ) •
        (misalignmentCoeff (c u k) (cHat u k) •
          WithLp.toLp 2 (fun d : Fin D ↦ (normalizedSymbol (dw u k) d : ℂ))) := by
    ext u d
    simp [mul_assoc]
  exact heq ▸ hvec

private lemma otaError_ae_decomp {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {D K : ℕ} [NeZero K] {Pt : ℝ} (hPt : 0 < Pt)
    {ω : Ω → Fin K → ℝ} {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    {c cHat : Ω → Fin K → ℂ} {noise : Ω → EuclideanSpace ℂ (Fin D)}
    (hpos : ∀ᵐ u ∂μ, ∀ k : Fin K, 0 < ω u k ∧ 0 < updateStd (dw u k) ∧ cHat u k ≠ 0) :
    (fun u ↦ otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)) =ᵐ[μ]
      fun u ↦ otaMisalignVec (ω u) (dw u) (c u) (cHat u) +
        ((Real.sqrt (aircompRecoveryScale Pt (cHat u) (ω u)
          (fun k ↦ updateStd (dw u k))))⁻¹ : ℂ) • noise u := by
  filter_upwards [hpos] with u hu
  have hω : ∀ k, ω u k ≠ 0 := fun k ↦ (hu k).1.ne'
  have hν : ∀ k, 0 < updateStd (dw u k) := fun k ↦ (hu k).2.1
  have hcHat : ∀ k, cHat u k ≠ 0 := fun k ↦ (hu k).2.2
  have hη : 0 < aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)) :=
    aircompRecoveryScale_pos hPt hcHat hω (fun k ↦ (hν k).ne')
  rw [otaError_def]
  have heq := otaError_eq_sum_misalign_add_noise hη (ω u) (dw u) (c u) (cHat u) hν (noise u)
  dsimp only at heq ⊢
  rw [heq]
  simp only [otaMisalignVec, misalignmentCoeff_def]

private lemma otaMisalignVec_norm_sq_add_noise_le {D K : ℕ} [NeZero K] (hD : 0 < D)
    {Pt σnSq : ℝ} (hPt : 0 < Pt) (hσ : 0 < σnSq)
    {ω : Fin K → ℝ} (hω : ∀ k, 0 < ω k)
    {dw : Fin K → EuclideanSpace ℝ (Fin D)} (hν : ∀ k, 0 < updateStd (dw k))
    (c : Fin K → ℂ) {cHat : Fin K → ℂ} (hcHat : ∀ k, cHat k ≠ 0) :
    let η := aircompRecoveryScale Pt cHat ω (fun k ↦ updateStd (dw k))
    ‖otaMisalignVec ω dw c cHat‖ ^ 2 + (D : ℝ) * σnSq / η ≤
      lemma1BoundCoeff D (∑ k : Fin K, ω k) Pt (csiMismatchFactor Pt σnSq c cHat) *
        proxyNmse σnSq Pt η (∑ k : Fin K, ω k) := by
  intro η
  have hη : 0 < η :=
    aircompRecoveryScale_pos hPt hcHat (fun k ↦ (hω k).ne') (fun k ↦ (hν k).ne')
  let sC : Fin K → EuclideanSpace ℂ (Fin D) := fun k ↦
    WithLp.toLp 2 (fun d : Fin D ↦ (normalizedSymbol (dw k) d : ℂ))
  have hsC_sq : ∀ k : Fin K, ‖sC k‖ ^ 2 = (D : ℝ) := fun k ↦ by
    have hnorm := norm_sq_normalizedSymbol_eq_dim hD (hν k)
    rw [PiLp.norm_sq_eq_of_L2] at hnorm ⊢
    simpa only [sC, Complex.norm_real] using hnorm
  have hsC_norm : ∀ k : Fin K, ‖sC k‖ = Real.sqrt (D : ℝ) := fun k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (sC k)), hsC_sq k]
  have htri : ‖otaMisalignVec ω dw c cHat‖ ≤
      (∑ k : Fin K, (ω k * updateStd (dw k)) * ‖misalignmentCoeff (c k) (cHat k)‖) *
        Real.sqrt (D : ℝ) := by
    calc
      ‖otaMisalignVec ω dw c cHat‖
          ≤ ∑ k : Fin K, ‖((ω k * updateStd (dw k) : ℝ) : ℂ) •
              (misalignmentCoeff (c k) (cHat k) • sC k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin K, (ω k * updateStd (dw k)) *
            ‖misalignmentCoeff (c k) (cHat k)‖ * Real.sqrt (D : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hpos_scale : 0 ≤ ω k * updateStd (dw k) := mul_nonneg (hω k).le (hν k).le
          rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hpos_scale, hsC_norm k]
          ring
      _ = (∑ k : Fin K, (ω k * updateStd (dw k)) * ‖misalignmentCoeff (c k) (cHat k)‖) *
            Real.sqrt (D : ℝ) := by
          rw [← Finset.sum_mul]
  have hmis_sq : ‖otaMisalignVec ω dw c cHat‖ ^ 2 ≤
      (D : ℝ) *
        (∑ k : Fin K, (ω k * updateStd (dw k)) * ‖misalignmentCoeff (c k) (cHat k)‖) ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D), mul_comm _ (D : ℝ)] at hsq
    exact hsq
  have hcs :
      (∑ k : Fin K, (ω k * updateStd (dw k)) * ‖misalignmentCoeff (c k) (cHat k)‖) ^ 2 ≤
        (∑ k : Fin K, (ω k * updateStd (dw k)) ^ 2) *
          (∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k ↦ ω k * updateStd (dw k)) (fun k ↦ ‖misalignmentCoeff (c k) (cHat k)‖)
  have hscale_le : ∀ k : Fin K, (ω k * updateStd (dw k)) ^ 2 ≤ (Pt / η) * ‖cHat k‖ ^ 2 := by
    intro k
    have hle := aircompRecoveryScale_le Pt cHat ω (fun j ↦ updateStd (dw j)) k
    change η ≤ userRecoveryScale Pt (cHat k) (ω k) (updateStd (dw k)) at hle
    rw [userRecoveryScale_def] at hle
    have hden : 0 < (ω k) ^ 2 * (updateStd (dw k)) ^ 2 :=
      mul_pos (sq_pos_of_pos (hω k)) (sq_pos_of_pos (hν k))
    have hmul : η * ((ω k) ^ 2 * (updateStd (dw k)) ^ 2) ≤ Pt * ‖cHat k‖ ^ 2 :=
      (le_div_iff₀ hden).mp hle
    have hpow : (ω k * updateStd (dw k)) ^ 2 = (ω k) ^ 2 * (updateStd (dw k)) ^ 2 := by ring
    rw [hpow, div_mul_eq_mul_div, le_div_iff₀ hη, mul_comm _ η]
    exact hmul
  have hsum_scale : ∑ k : Fin K, (ω k * updateStd (dw k)) ^ 2 ≤
      (Pt / η) * ∑ k : Fin K, ‖cHat k‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hscale_le k
  have hgamma_nn : 0 ≤ ∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcomb : ‖otaMisalignVec ω dw c cHat‖ ^ 2 ≤
      ((D : ℝ) * σnSq / η) * csiMismatchFactor Pt σnSq c cHat := by
    calc
      ‖otaMisalignVec ω dw c cHat‖ ^ 2
          ≤ (D : ℝ) * ((∑ k : Fin K, (ω k * updateStd (dw k)) ^ 2) *
              (∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2)) :=
            hmis_sq.trans (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg D))
      _ ≤ (D : ℝ) * (((Pt / η) * ∑ k : Fin K, ‖cHat k‖ ^ 2) *
              (∑ k : Fin K, ‖misalignmentCoeff (c k) (cHat k)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_scale hgamma_nn)
              (Nat.cast_nonneg D)
      _ = ((D : ℝ) * σnSq / η) * csiMismatchFactor Pt σnSq c cHat := by
            rw [csiMismatchFactor_def]
            field_simp [hη.ne', hσ.ne']
  have hsum_add : ‖otaMisalignVec ω dw c cHat‖ ^ 2 + (D : ℝ) * σnSq / η ≤
      ((D : ℝ) * σnSq / η) * (1 + csiMismatchFactor Pt σnSq c cHat) := by
    linarith
  have hS_pos : 0 < ∑ k : Fin K, ω k :=
    Finset.sum_pos (fun k _ ↦ hω k) Finset.univ_nonempty
  have hident :
      ((D : ℝ) * σnSq / η) * (1 + csiMismatchFactor Pt σnSq c cHat) =
        lemma1BoundCoeff D (∑ k : Fin K, ω k) Pt (csiMismatchFactor Pt σnSq c cHat) *
          proxyNmse σnSq Pt η (∑ k : Fin K, ω k) := by
    rw [lemma1BoundCoeff_def, proxyNmse_def]
    field_simp [hPt.ne', hη.ne', hS_pos.ne']
  exact hident ▸ hsum_add

/-! ### Main Theorems: Lemma 1, Uniform Bound, Perfect-CSI Remark, and Real Projection -/

/-- **Lemma 1** (`eq:lemma1_main`, `eq:lemma1_Cr`, Appendix A):
Under the AirComp model with `ℋ`-measurable round quantities `ω, Δw, c, cHat`, positive
weights/variances/estimated channels, conditionally zero-mean additive noise of second moment
`D * σ_n^2`, and standard second-moment integrability,
`E[‖e_OTA^r‖_2^2 | ℋ_r] ≤ C_r * NMSE_proxy^r` a.e. -/
theorem lemma1_condExp_otaError_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ m₀)
    {D K : ℕ} (hD : 0 < D) [NeZero K] {Pt σnSq : ℝ} (hPt : 0 < Pt) (hσ : 0 < σnSq)
    {ω : Ω → Fin K → ℝ} {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    {c cHat : Ω → Fin K → ℂ} {noise : Ω → EuclideanSpace ℂ (Fin D)}
    (hω_meas : AEStronglyMeasurable[ℋ] ω μ)
    (hdw_meas : AEStronglyMeasurable[ℋ] dw μ)
    (hc_meas : AEStronglyMeasurable[ℋ] c μ)
    (hcHat_meas : AEStronglyMeasurable[ℋ] cHat μ)
    (hpos : ∀ᵐ u ∂μ, ∀ k : Fin K, 0 < ω u k ∧ 0 < updateStd (dw u k) ∧ cHat u k ≠ 0)
    (hnoise_mean : μ[noise | ℋ] =ᵐ[μ] 0)
    (hnoise_sq : μ[fun u ↦ ‖noise u‖ ^ 2 | ℋ] =ᵐ[μ] fun _ ↦ (D : ℝ) * σnSq)
    (hnoise_int : Integrable noise μ)
    (hnoise_int2 : Integrable (fun u ↦ ‖noise u‖ ^ 2) μ)
    (hscaled_int2 : Integrable (fun u ↦
      ‖(Real.sqrt (aircompRecoveryScale Pt (cHat u) (ω u)
        (fun k ↦ updateStd (dw u k))))⁻¹ • noise u‖ ^ 2) μ)
    (heOTA_int2 : Integrable (fun u ↦ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2) μ) :
    μ[fun u ↦ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2 | ℋ] ≤ᵐ[μ]
      fun u ↦ lemma1BoundCoeff D (∑ k : Fin K, ω u k) Pt
        (csiMismatchFactor Pt σnSq (c u) (cHat u)) *
        proxyNmse σnSq Pt
          (aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)))
          (∑ k : Fin K, ω u k) := by
  let η : Ω → ℝ := fun u ↦
    aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k))
  let a : Ω → EuclideanSpace ℂ (Fin D) := fun u ↦ otaMisalignVec (ω u) (dw u) (c u) (cHat u)
  let r : Ω → ℝ := fun u ↦ (Real.sqrt (η u))⁻¹
  let b : Ω → EuclideanSpace ℂ (Fin D) := fun u ↦ (r u : ℂ) • noise u
  have hη_meas : AEStronglyMeasurable[ℋ] η μ :=
    aestronglyMeasurable_aircompRecoveryScale Pt hcHat_meas hω_meas hdw_meas
  have hr_meas : AEStronglyMeasurable[ℋ] r μ :=
    aestronglyMeasurable_inv_real (Real.continuous_sqrt.comp_aestronglyMeasurable hη_meas)
  have ha_meas : AEStronglyMeasurable[ℋ] a μ :=
    aestronglyMeasurable_otaMisalignVec hω_meas hdw_meas hc_meas hcHat_meas
  have hb_aesm : AEStronglyMeasurable[m₀] b μ := by
    have hnoise_coord : ∀ d : Fin D, AEStronglyMeasurable[m₀] (fun u ↦ noise u d) μ :=
      fun d ↦
        (EuclideanSpace.proj d :
          EuclideanSpace ℂ (Fin D) →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
          hnoise_int.aestronglyMeasurable
    have hvec := aestronglyMeasurable_euclideanSpace_complex
      (fun d u ↦ ((r u : ℝ) : ℂ) * noise u d) fun d ↦
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hr_meas.mono hℋ)).mul
          (hnoise_coord d)
    have heq : (fun u ↦ (WithLp.toLp 2 (fun d : Fin D ↦ ((r u : ℝ) : ℂ) * noise u d) :
        EuclideanSpace ℂ (Fin D))) = b := by
      ext u d
      simp [b]
    exact heq ▸ hvec
  have hb_int2 : Integrable (fun u ↦ ‖b u‖ ^ 2) μ := by
    have heq : (fun u ↦ ‖b u‖ ^ 2) = fun u ↦ ‖r u • noise u‖ ^ 2 := by
      ext u
      simp only [b, r, Complex.coe_smul]
    rw [heq]
    exact hscaled_int2
  have hb_int : Integrable b μ :=
    ((memLp_two_iff_integrable_sq_norm hb_aesm).mpr hb_int2).integrable one_le_two
  have hdecomp : (fun u ↦ otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)) =ᵐ[μ]
      fun u ↦ a u + b u := by
    simpa [a, b, r, η] using otaError_ae_decomp (c := c) (noise := noise) hPt hpos
  have ha_int2 : Integrable (fun u ↦ ‖a u‖ ^ 2) μ := by
    refine ((heOTA_int2.const_mul 2).add (hb_int2.const_mul 2)).mono'
      ((continuous_norm.pow 2).comp_aestronglyMeasurable (ha_meas.mono hℋ)) ?_
    filter_upwards [hdecomp] with u hu
    have hnorm : ‖a u‖ ≤ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ + ‖b u‖ := by
      rw [hu]
      calc
        ‖a u‖ = ‖(a u + b u) - b u‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖a u + b u‖ + ‖b u‖ := norm_sub_le _ _
    have hsq : ‖a u‖ ^ 2 ≤
        2 * ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2 + 2 * ‖b u‖ ^ 2 := by
      nlinarith [norm_nonneg (a u),
        norm_nonneg (otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)),
        norm_nonneg (b u), sq_nonneg (‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ - ‖b u‖)]
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖a u‖)] using hsq
  have hb_mean : μ[b | ℋ] =ᵐ[μ] 0 := by
    have hb_real : b = r • noise := by
      ext u d
      simp [b, r]
    rw [hb_real]
    have hsmul := condExp_smul_of_aestronglyMeasurable_left hr_meas (hb_real ▸ hb_int) hnoise_int
    refine hsmul.trans ?_
    filter_upwards [hnoise_mean] with u hu
    change r u • μ[noise | ℋ] u = 0
    rw [hu, Pi.zero_apply, smul_zero]
  have hcond_congr :
      μ[fun u ↦ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2 | ℋ] =ᵐ[μ]
        μ[fun u ↦ ‖a u + b u‖ ^ 2 | ℋ] := by
    refine condExp_congr_ae ?_
    filter_upwards [hdecomp] with u hu
    rw [hu]
  have horth := condExp_norm_sq_add_of_condExp_zero hℋ ha_meas ha_int2 hb_int hb_int2 hb_mean
  have hscale := condExp_norm_sq_real_smul hr_meas hb_int2 hnoise_int2
  have hη_pos : ∀ᵐ u ∂μ, 0 < η u := by
    filter_upwards [hpos] with u hu
    exact aircompRecoveryScale_pos hPt (fun k ↦ (hu k).2.2) (fun k ↦ (hu k).1.ne')
      (fun k ↦ (hu k).2.1.ne')
  filter_upwards [hcond_congr, horth, hscale, hnoise_sq, hpos, hη_pos] with
    u hc1 hc2 hc3 hc4 hupos huη
  rw [hc1, hc2, hc3, hc4]
  have hr_sq : ‖r u‖ ^ 2 = (η u)⁻¹ := by
    simp only [r, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt huη.le]
  rw [hr_sq, inv_mul_eq_div]
  exact otaMisalignVec_norm_sq_add_noise_le hD hPt hσ (fun k ↦ (hupos k).1)
    (fun k ↦ (hupos k).2.1) (c u) (fun k ↦ (hupos k).2.2)

/-- **Lemma 1 Uniform Bound** (`eq:lemma1_uni`, Appendix A):
Under uniform upper bounds `∑_k |cHat_k^r|^2 ≤ C_{cHat}`, `∑_k |ϑ_k^r|^2 ≤ C_γ`, and
`0 < S_lb ≤ ∑_k ω_k^r ≤ K ωBar`,
`E[‖e_OTA^r‖_2^2 | ℋ_r] ≤ CBar * NMSE_proxy^r` a.e. -/
theorem lemma1_uniform_condExp_otaError_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ m₀)
    {D K : ℕ} (hD : 0 < D) [NeZero K] {Pt σnSq ωBar Cchat Cgamma S_lb : ℝ}
    (hPt : 0 < Pt) (hσ : 0 < σnSq) (hSlb : 0 < S_lb)
    {ω : Ω → Fin K → ℝ} {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    {c cHat : Ω → Fin K → ℂ} {noise : Ω → EuclideanSpace ℂ (Fin D)}
    (hω_meas : AEStronglyMeasurable[ℋ] ω μ)
    (hdw_meas : AEStronglyMeasurable[ℋ] dw μ)
    (hc_meas : AEStronglyMeasurable[ℋ] c μ)
    (hcHat_meas : AEStronglyMeasurable[ℋ] cHat μ)
    (hpos : ∀ᵐ u ∂μ, ∀ k : Fin K, 0 < ω u k ∧ 0 < updateStd (dw u k) ∧ cHat u k ≠ 0)
    (hnoise_mean : μ[noise | ℋ] =ᵐ[μ] 0)
    (hnoise_sq : μ[fun u ↦ ‖noise u‖ ^ 2 | ℋ] =ᵐ[μ] fun _ ↦ (D : ℝ) * σnSq)
    (hnoise_int : Integrable noise μ)
    (hnoise_int2 : Integrable (fun u ↦ ‖noise u‖ ^ 2) μ)
    (hscaled_int2 : Integrable (fun u ↦
      ‖(Real.sqrt (aircompRecoveryScale Pt (cHat u) (ω u)
        (fun k ↦ updateStd (dw u k))))⁻¹ • noise u‖ ^ 2) μ)
    (heOTA_int2 : Integrable (fun u ↦ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2) μ)
    (hbd : ∀ᵐ u ∂μ,
      (∑ k : Fin K, ‖cHat u k‖ ^ 2 ≤ Cchat) ∧
      (∑ k : Fin K, ‖misalignmentCoeff (c u k) (cHat u k)‖ ^ 2 ≤ Cgamma) ∧
      S_lb ≤ ∑ k : Fin K, ω u k ∧
      ∑ k : Fin K, ω u k ≤ (K : ℝ) * ωBar) :
    μ[fun u ↦ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2 | ℋ] ≤ᵐ[μ]
      fun u ↦ lemma1UniformCoeff D K ωBar Pt σnSq Cchat Cgamma *
        proxyNmse σnSq Pt
          (aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)))
          (∑ k : Fin K, ω u k) := by
  have hmain := lemma1_condExp_otaError_le hℋ hD hPt hσ hω_meas hdw_meas hc_meas hcHat_meas
    hpos hnoise_mean hnoise_sq hnoise_int hnoise_int2 hscaled_int2 heOTA_int2
  filter_upwards [hmain, hpos, hbd] with u hu hupos hubd
  have hS_pos : 0 < ∑ k : Fin K, ω u k := lt_of_lt_of_le hSlb hubd.2.2.1
  have hη_pos : 0 < aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)) :=
    aircompRecoveryScale_pos hPt (fun k ↦ (hupos k).2.2) (fun k ↦ (hupos k).1.ne')
      (fun k ↦ (hupos k).2.1.ne')
  have hnmse_nn : 0 ≤ proxyNmse σnSq Pt
      (aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)))
      (∑ k : Fin K, ω u k) :=
    (proxyNmse_pos hσ hPt hη_pos hS_pos.ne').le
  have hcoeff := lemma1BoundCoeff_le_uniform (D := D) hPt.le hσ.le hS_pos.le hubd.2.2.2
    hubd.1 hubd.2.1
  exact hu.trans (mul_le_mul_of_nonneg_right hcoeff hnmse_nn)

/-- Under perfect CSI (`cHat = c ≠ 0`), the misalignment coefficient vanishes. -/
theorem misalignmentCoeff_self {c : ℂ} (hc : c ≠ 0) :
    misalignmentCoeff c c = 0 := by
  rw [misalignmentCoeff_def]
  have hc_sq : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hc)).ne'
  have hmul : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hmul, div_self hc_sq, sub_self]

/-- **Perfect-CSI Remark** (`arxiv.tex`, Section IV.A):
When `cHat = c` and `c k ≠ 0` for all `k`, the CSI mismatch factor `Ξ_CSI^r` vanishes. -/
theorem lemma1_perfect_csi_mismatch_zero {K : ℕ} (Pt σnSq : ℝ) {c : Fin K → ℂ}
    (hc : ∀ k : Fin K, c k ≠ 0) :
    csiMismatchFactor Pt σnSq c c = 0 := by
  rw [csiMismatchFactor_def]
  have hsum : ∑ k : Fin K, ‖misalignmentCoeff (c k) (c k)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [misalignmentCoeff_self (hc k), norm_zero, sq, mul_zero]
  rw [hsum, mul_zero]

/-- **Real-Projection Uniform Corollary**:
The squared Euclidean norm of the real projection `otaErrorReal` satisfies the same uniform
conditional expectation bound `CBar * NMSE_proxy^r` as `otaError`. -/
theorem lemma1_realPart_uniform_condExp_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ m₀)
    {D K : ℕ} (hD : 0 < D) [NeZero K] {Pt σnSq ωBar Cchat Cgamma S_lb : ℝ}
    (hPt : 0 < Pt) (hσ : 0 < σnSq) (hSlb : 0 < S_lb)
    {ω : Ω → Fin K → ℝ} {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    {c cHat : Ω → Fin K → ℂ} {noise : Ω → EuclideanSpace ℂ (Fin D)}
    (hω_meas : AEStronglyMeasurable[ℋ] ω μ)
    (hdw_meas : AEStronglyMeasurable[ℋ] dw μ)
    (hc_meas : AEStronglyMeasurable[ℋ] c μ)
    (hcHat_meas : AEStronglyMeasurable[ℋ] cHat μ)
    (hpos : ∀ᵐ u ∂μ, ∀ k : Fin K, 0 < ω u k ∧ 0 < updateStd (dw u k) ∧ cHat u k ≠ 0)
    (hnoise_mean : μ[noise | ℋ] =ᵐ[μ] 0)
    (hnoise_sq : μ[fun u ↦ ‖noise u‖ ^ 2 | ℋ] =ᵐ[μ] fun _ ↦ (D : ℝ) * σnSq)
    (hnoise_int : Integrable noise μ)
    (hnoise_int2 : Integrable (fun u ↦ ‖noise u‖ ^ 2) μ)
    (hscaled_int2 : Integrable (fun u ↦
      ‖(Real.sqrt (aircompRecoveryScale Pt (cHat u) (ω u)
        (fun k ↦ updateStd (dw u k))))⁻¹ • noise u‖ ^ 2) μ)
    (heOTA_int2 : Integrable (fun u ↦ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2) μ)
    (hbd : ∀ᵐ u ∂μ,
      (∑ k : Fin K, ‖cHat u k‖ ^ 2 ≤ Cchat) ∧
      (∑ k : Fin K, ‖misalignmentCoeff (c u k) (cHat u k)‖ ^ 2 ≤ Cgamma) ∧
      S_lb ≤ ∑ k : Fin K, ω u k ∧
      ∑ k : Fin K, ω u k ≤ (K : ℝ) * ωBar) :
    μ[fun u ↦ ‖otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2 | ℋ] ≤ᵐ[μ]
      fun u ↦ lemma1UniformCoeff D K ωBar Pt σnSq Cchat Cgamma *
        proxyNmse σnSq Pt
          (aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)))
          (∑ k : Fin K, ω u k) := by
  let η : Ω → ℝ := fun u ↦
    aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k))
  have hη_meas : AEStronglyMeasurable[ℋ] η μ :=
    aestronglyMeasurable_aircompRecoveryScale Pt hcHat_meas hω_meas hdw_meas
  have ha_meas : AEStronglyMeasurable[ℋ]
      (fun u ↦ otaMisalignVec (ω u) (dw u) (c u) (cHat u)) μ :=
    aestronglyMeasurable_otaMisalignVec hω_meas hdw_meas hc_meas hcHat_meas
  have hdecomp := otaError_ae_decomp (c := c) (noise := noise) hPt hpos
  have heOTA_aesm :
      AEStronglyMeasurable[m₀] (fun u ↦ otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)) μ := by
    have hr_meas : AEStronglyMeasurable[ℋ] (fun u ↦ (Real.sqrt (η u))⁻¹) μ :=
      aestronglyMeasurable_inv_real (Real.continuous_sqrt.comp_aestronglyMeasurable hη_meas)
    have hnoise_coord : ∀ d : Fin D, AEStronglyMeasurable[m₀] (fun u ↦ noise u d) μ := fun d ↦
      (EuclideanSpace.proj d :
        EuclideanSpace ℂ (Fin D) →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
        hnoise_int.aestronglyMeasurable
    have hb_aesm : AEStronglyMeasurable[m₀]
        (fun u ↦ ((Real.sqrt (η u))⁻¹ : ℂ) • noise u) μ := by
      have hvec := aestronglyMeasurable_euclideanSpace_complex
        (fun d u ↦ (((Real.sqrt (η u))⁻¹ : ℝ) : ℂ) * noise u d) fun d ↦
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (hr_meas.mono hℋ)).mul
            (hnoise_coord d)
      have heq : (fun u ↦ (WithLp.toLp 2 (fun d : Fin D ↦
          (((Real.sqrt (η u))⁻¹ : ℝ) : ℂ) * noise u d) : EuclideanSpace ℂ (Fin D))) =
          fun u ↦ ((Real.sqrt (η u))⁻¹ : ℂ) • noise u := by
        ext u d
        simp
      exact heq ▸ hvec
    exact ((ha_meas.mono hℋ).add hb_aesm).congr hdecomp.symm
  have heOTA_coord : ∀ d : Fin D, AEStronglyMeasurable[m₀]
      (fun u ↦ otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u) d) μ := fun d ↦
    (EuclideanSpace.proj d : EuclideanSpace ℂ (Fin D) →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
      heOTA_aesm
  have hre_aesm : AEStronglyMeasurable[m₀]
      (fun u ↦ otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u)) μ := by
    simp_rw [otaErrorReal_def]
    exact aestronglyMeasurable_euclideanSpace_real
      (fun d u ↦ (otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u) d).re) fun d ↦
        Complex.continuous_re.comp_aestronglyMeasurable (heOTA_coord d)
  have hre_int2 :
      Integrable (fun u ↦ ‖otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2) μ := by
    refine heOTA_int2.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable hre_aesm) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sq_otaErrorReal_le Pt (ω u) (dw u) (c u) (cHat u) (noise u)
  have hmono := condExp_mono (m := ℋ) hre_int2 heOTA_int2
    (Filter.Eventually.of_forall fun u ↦ norm_sq_otaErrorReal_le Pt (ω u) (dw u) (c u) (cHat u)
      (noise u))
  have huni := lemma1_uniform_condExp_otaError_le hℋ hD hPt hσ hSlb hω_meas hdw_meas
    hc_meas hcHat_meas hpos hnoise_mean hnoise_sq hnoise_int hnoise_int2 hscaled_int2
    heOTA_int2 hbd
  exact hmono.trans huni

/-! ### Concrete Non-Vacuous Complex-Gaussian Witness -/

/-- Concrete non-vacuous complex-Gaussian witness (with `D = 2`, `K = 2`, `P_t = 1`, `σ_n^2 = 2`,
and nonzero CSI mismatch `cHat ≠ c`) satisfying all hypotheses and conclusions of
`lemma1_condExp_otaError_le`, `lemma1_uniform_condExp_otaError_le`, and
`lemma1_realPart_uniform_condExp_le` simultaneously. -/
theorem exists_lemma1_complexGaussian_witness :
    ∃ (μ : Measure ((Fin 2 × Bool) → ℝ)) (_ : IsProbabilityMeasure μ)
      (ℋ : MeasurableSpace ((Fin 2 × Bool) → ℝ))
      (_ : ℋ ≤ MeasurableSpace.pi)
      (Pt σnSq ωBar Cchat Cgamma S_lb : ℝ)
      (ω : ((Fin 2 × Bool) → ℝ) → Fin 2 → ℝ)
      (dw : ((Fin 2 × Bool) → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (c cHat : ((Fin 2 × Bool) → ℝ) → Fin 2 → ℂ)
      (noise : ((Fin 2 × Bool) → ℝ) → EuclideanSpace ℂ (Fin 2)),
      0 < Pt ∧ 0 < σnSq ∧ 0 < S_lb ∧ 0 ≤ Cchat ∧ 0 ≤ Cgamma ∧
      AEStronglyMeasurable[ℋ] ω μ ∧
      AEStronglyMeasurable[ℋ] dw μ ∧
      AEStronglyMeasurable[ℋ] c μ ∧
      AEStronglyMeasurable[ℋ] cHat μ ∧
      (∀ᵐ u ∂μ, ∀ k : Fin 2, 0 < ω u k ∧ 0 < updateStd (dw u k) ∧ cHat u k ≠ 0) ∧
      (∀ᵐ u ∂μ, cHat u ≠ c u ∧ 0 < csiMismatchFactor Pt σnSq (c u) (cHat u)) ∧
      μ[noise | ℋ] =ᵐ[μ] 0 ∧
      μ[fun u ↦ ‖noise u‖ ^ 2 | ℋ] =ᵐ[μ] (fun _ ↦ (2 : ℝ) * σnSq) ∧
      Integrable noise μ ∧
      Integrable (fun u ↦ ‖noise u‖ ^ 2) μ ∧
      Integrable (fun u ↦ ‖(Real.sqrt (aircompRecoveryScale Pt (cHat u) (ω u)
        (fun k ↦ updateStd (dw u k))))⁻¹ • noise u‖ ^ 2) μ ∧
      Integrable (fun u ↦ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2) μ ∧
      (∀ᵐ u ∂μ,
        (∑ k : Fin 2, ‖cHat u k‖ ^ 2 ≤ Cchat) ∧
        (∑ k : Fin 2, ‖misalignmentCoeff (c u k) (cHat u k)‖ ^ 2 ≤ Cgamma) ∧
        S_lb ≤ ∑ k : Fin 2, ω u k ∧
        ∑ k : Fin 2, ω u k ≤ (2 : ℝ) * ωBar) ∧
      (μ[fun u ↦ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2 | ℋ] ≤ᵐ[μ]
        fun u ↦ lemma1BoundCoeff 2 (∑ k : Fin 2, ω u k) Pt
          (csiMismatchFactor Pt σnSq (c u) (cHat u)) *
          proxyNmse σnSq Pt
            (aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)))
            (∑ k : Fin 2, ω u k)) ∧
      (μ[fun u ↦ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2 | ℋ] ≤ᵐ[μ]
        fun u ↦ lemma1UniformCoeff 2 2 ωBar Pt σnSq Cchat Cgamma *
          proxyNmse σnSq Pt
            (aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)))
            (∑ k : Fin 2, ω u k)) ∧
      (μ[fun u ↦ ‖otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2 | ℋ] ≤ᵐ[μ]
        fun u ↦ lemma1UniformCoeff 2 2 ωBar Pt σnSq Cchat Cgamma *
          proxyNmse σnSq Pt
            (aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)))
            (∑ k : Fin 2, ω u k)) := by
  let Ω := (Fin 2 × Bool) → ℝ
  let μ : Measure Ω := Measure.pi (fun _ : Fin 2 × Bool ↦ ProbabilityTheory.gaussianReal 0 1)
  have hprob : IsProbabilityMeasure μ := inferInstance
  let ω₀ : Fin 2 → ℝ := fun _ ↦ 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 1]
  let dw₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v₀
  let c₀ : Fin 2 → ℂ := fun _ ↦ 2
  let cHat₀ : Fin 2 → ℂ := fun _ ↦ 1
  let ω : Ω → Fin 2 → ℝ := fun _ ↦ ω₀
  let dw : Ω → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ dw₀
  let c : Ω → Fin 2 → ℂ := fun _ ↦ c₀
  let cHat : Ω → Fin 2 → ℂ := fun _ ↦ cHat₀
  let noise : Ω → EuclideanSpace ℂ (Fin 2) := fun u ↦
    WithLp.toLp 2 (fun d : Fin 2 ↦ (u (d, true) : ℂ) + (u (d, false) : ℂ) * Complex.I)
  have hmean_v₀ : updateMean v₀ = 0 := by
    rw [updateMean_def, Fin.sum_univ_two]
    norm_num [v₀]
  have hvar_v₀ : updateVariance v₀ = 1 := by
    rw [updateVariance_def, hmean_v₀, Fin.sum_univ_two]
    norm_num [v₀]
  have hstd_v₀ : updateStd v₀ = 1 := by
    rw [updateStd_def, hvar_v₀, Real.sqrt_one]
  have hcHat_ne : ∀ k : Fin 2, cHat₀ k ≠ 0 := fun _ ↦ one_ne_zero
  have hmis_val : ∀ k : Fin 2, misalignmentCoeff (c₀ k) (cHat₀ k) = 1 := fun k ↦ by
    rw [misalignmentCoeff_def]
    norm_num [c₀, cHat₀]
  have hxi_val : csiMismatchFactor 1 2 c₀ cHat₀ = 2 := by
    rw [csiMismatchFactor_def]
    simp [cHat₀, hmis_val]
  have hc_ne : cHat₀ ≠ c₀ := by
    intro h
    have h0 := congr_fun h 0
    norm_num [c₀, cHat₀] at h0
  have hnoise_cont : Continuous noise := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp ?_
    refine continuous_pi fun d ↦ ?_
    exact (Complex.continuous_ofReal.comp (continuous_apply (d, true))).add
      ((Complex.continuous_ofReal.comp (continuous_apply (d, false))).mul continuous_const)
  have hcoord_int : ∀ i : Fin 2 × Bool, Integrable (fun u : Ω ↦ u i) μ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 × Bool ↦ ProbabilityTheory.gaussianReal 0 1) i
    have hid : Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 1) :=
      (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    exact (hmp.integrable_comp hid.aestronglyMeasurable).2 hid
  have hcoord_sq_int : ∀ i : Fin 2 × Bool, Integrable (fun u : Ω ↦ (u i) ^ 2) μ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 × Bool ↦ ProbabilityTheory.gaussianReal 0 1) i
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
        (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    exact (hmp.integrable_comp hsq.aestronglyMeasurable).2 hsq
  have hcoord_mean : ∀ i : Fin 2 × Bool, ∫ u : Ω, u i ∂μ = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 × Bool ↦ ProbabilityTheory.gaussianReal 0 1) i
    have hint_map : ∫ x : ℝ, x ∂(μ.map (Function.eval i)) = ∫ u : Ω, u i ∂μ :=
      integral_map (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
    rw [← hint_map, hmp.map_eq]
    exact ProbabilityTheory.integral_id_gaussianReal
  have hcoord_sq_mean : ∀ i : Fin 2 × Bool, ∫ u : Ω, (u i) ^ 2 ∂μ = 1 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 × Bool ↦ ProbabilityTheory.gaussianReal 0 1) i
    have hint_map : ∫ x : ℝ, x ^ 2 ∂(μ.map (Function.eval i)) = ∫ u : Ω, (u i) ^ 2 ∂μ :=
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [← hint_map, hmp.map_eq]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hnoise_sq_eq : ∀ u : Ω, ‖noise u‖ ^ 2 =
      ∑ d : Fin 2, ((u (d, true)) ^ 2 + (u (d, false)) ^ 2) := fun u ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [noise]
    ring
  have hnoise_int : Integrable noise μ := by
    have hdom : Integrable (fun u : Ω ↦ ∑ d : Fin 2, (‖u (d, true)‖ + ‖u (d, false)‖)) μ :=
      integrable_finsetSum _ fun d _ ↦ (hcoord_int (d, true)).norm.add (hcoord_int (d, false)).norm
    refine hdom.mono' hnoise_cont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have hnorm_sq : ‖noise u‖ ^ 2 ≤ (∑ d : Fin 2, (‖u (d, true)‖ + ‖u (d, false)‖)) ^ 2 := by
      have h1 : ‖noise u‖ ^ 2 ≤ ∑ d : Fin 2, (‖u (d, true)‖ + ‖u (d, false)‖) ^ 2 := by
        rw [hnoise_sq_eq]
        refine Finset.sum_le_sum fun d _ ↦ ?_
        simp only [Real.norm_eq_abs]
        rw [← sq_abs (u (d, true)), ← sq_abs (u (d, false))]
        nlinarith [abs_nonneg (u (d, true)), abs_nonneg (u (d, false))]
      have h2 : ∑ d : Fin 2, (‖u (d, true)‖ + ‖u (d, false)‖) ^ 2 ≤
          (∑ d : Fin 2, (‖u (d, true)‖ + ‖u (d, false)‖)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun d _ ↦ by positivity
      exact h1.trans h2
    have hnonneg : 0 ≤ ∑ d : Fin 2, (‖u (d, true)‖ + ‖u (d, false)‖) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact le_of_sq_le_sq hnorm_sq hnonneg
  have hnoise_int2 : Integrable (fun u ↦ ‖noise u‖ ^ 2) μ := by
    simp_rw [hnoise_sq_eq]
    exact integrable_finsetSum _ fun d _ ↦ (hcoord_sq_int (d, true)).add (hcoord_sq_int (d, false))
  have hnoise_integral : ∫ u, noise u ∂μ = 0 := by
    refine PiLp.ext fun d ↦ Complex.ext ?_ ?_
    · have hre := (Complex.reCLM.comp
          ((EuclideanSpace.proj d : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
            ℝ)).integral_comp_comm hnoise_int
      change ∫ u : Ω, (noise u d).re ∂μ = ((∫ u : Ω, noise u ∂μ) d).re at hre
      have hcoord : (fun u : Ω ↦ (noise u d).re) = fun u ↦ u (d, true) := by
        ext u
        simp [noise]
      change ((∫ u, noise u ∂μ) d).re = 0
      rw [← hre, hcoord, hcoord_mean (d, true)]
    · have him := (Complex.imCLM.comp
          ((EuclideanSpace.proj d : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
            ℝ)).integral_comp_comm hnoise_int
      change ∫ u : Ω, (noise u d).im ∂μ = ((∫ u : Ω, noise u ∂μ) d).im at him
      have hcoord : (fun u : Ω ↦ (noise u d).im) = fun u ↦ u (d, false) := by
        ext u
        simp [noise]
      change ((∫ u, noise u ∂μ) d).im = 0
      rw [← him, hcoord, hcoord_mean (d, false)]
  have hnoise_mean : μ[noise | (⊥ : MeasurableSpace Ω)] =ᵐ[μ] 0 := by
    rw [condExp_bot]
    exact Filter.Eventually.of_forall fun _ ↦ hnoise_integral
  have hnoise_sq_mean :
      μ[fun u ↦ ‖noise u‖ ^ 2 | (⊥ : MeasurableSpace Ω)] =ᵐ[μ] fun _ ↦ (2 : ℝ) * 2 := by
    rw [condExp_bot]
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    simp_rw [hnoise_sq_eq]
    have hi : ∀ d : Fin 2, Integrable (fun u : Ω ↦ (u (d, true)) ^ 2 + (u (d, false)) ^ 2) μ :=
      fun d ↦ (hcoord_sq_int (d, true)).add (hcoord_sq_int (d, false))
    rw [integral_finsetSum Finset.univ (fun d _ ↦ hi d)]
    have hsum : ∑ d : Fin 2, ∫ u : Ω, ((u (d, true)) ^ 2 + (u (d, false)) ^ 2) ∂μ =
        ∑ d : Fin 2, ((1 : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_add (hcoord_sq_int (d, true)) (hcoord_sq_int (d, false)),
        hcoord_sq_mean (d, true), hcoord_sq_mean (d, false)]
    rw [hsum]
    norm_num
  have hpos : ∀ᵐ u ∂μ, ∀ k : Fin 2, 0 < ω u k ∧ 0 < updateStd (dw u k) ∧ cHat u k ≠ 0 :=
    Filter.Eventually.of_forall fun _ _ ↦ ⟨one_pos, by rw [hstd_v₀]; exact one_pos, one_ne_zero⟩
  have hη_eq : ∀ u : Ω,
      aircompRecoveryScale 1 (cHat u) (ω u) (fun k ↦ updateStd (dw u k)) = 1 := fun u ↦ by
    rw [aircompRecoveryScale_def]
    have hconst : ∀ k : Fin 2, userRecoveryScale 1 (cHat₀ k) (ω₀ k) (updateStd (dw₀ k)) = 1 :=
      fun k ↦ by
        rw [userRecoveryScale_def]
        norm_num [ω₀, dw₀, cHat₀, hstd_v₀]
    simp only [ω, dw, cHat, hconst]
    exact Finset.inf'_const Finset.univ_nonempty 1
  have hscaled_int2 : Integrable (fun u ↦
      ‖(Real.sqrt (aircompRecoveryScale 1 (cHat u) (ω u)
        (fun k ↦ updateStd (dw u k))))⁻¹ • noise u‖ ^ 2) μ := by
    simpa [hη_eq] using hnoise_int2
  have hω_meas : AEStronglyMeasurable[(⊥ : MeasurableSpace Ω)] ω μ :=
    stronglyMeasurable_const.aestronglyMeasurable
  have hdw_meas : AEStronglyMeasurable[(⊥ : MeasurableSpace Ω)] dw μ :=
    stronglyMeasurable_const.aestronglyMeasurable
  have hc_meas : AEStronglyMeasurable[(⊥ : MeasurableSpace Ω)] c μ :=
    stronglyMeasurable_const.aestronglyMeasurable
  have hcHat_meas : AEStronglyMeasurable[(⊥ : MeasurableSpace Ω)] cHat μ :=
    stronglyMeasurable_const.aestronglyMeasurable
  have hdecomp := otaError_ae_decomp (Pt := 1) (c := c) (noise := noise) one_pos hpos
  have heOTA_int2 :
      Integrable (fun u ↦ ‖otaError 1 (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2) μ := by
    let a₀ := otaMisalignVec ω₀ dw₀ c₀ cHat₀
    have ha_int2 : Integrable (fun _ : Ω ↦ ‖a₀‖ ^ 2) μ := integrable_const _
    have hbound : Integrable (fun u ↦ 2 * ‖a₀‖ ^ 2 + 2 * ‖noise u‖ ^ 2) μ :=
      (ha_int2.const_mul 2).add (hnoise_int2.const_mul 2)
    have he_aesm : AEStronglyMeasurable
        (fun u ↦ otaError 1 (ω u) (dw u) (c u) (cHat u) (noise u)) μ := by
      have hb_aesm : AEStronglyMeasurable (fun u ↦ (1 : ℂ) • noise u) μ := by
        simpa using hnoise_cont.aestronglyMeasurable
      have hdecomp' : (fun u ↦ otaError 1 (ω u) (dw u) (c u) (cHat u) (noise u)) =ᵐ[μ]
          fun u ↦ a₀ + (1 : ℂ) • noise u := by
        filter_upwards [hdecomp] with u hu
        simpa [a₀, ω, dw, c, cHat, hη_eq u] using hu
      exact (aestronglyMeasurable_const.add hb_aesm).congr hdecomp'.symm
    refine hbound.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable he_aesm) ?_
    filter_upwards [hdecomp] with u hu
    simp only [hη_eq u, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul] at hu
    rw [hu]
    have hsq : ‖a₀ + noise u‖ ^ 2 ≤ 2 * ‖a₀‖ ^ 2 + 2 * ‖noise u‖ ^ 2 := by
      have htri : ‖a₀ + noise u‖ ≤ ‖a₀‖ + ‖noise u‖ := norm_add_le _ _
      have h1 : ‖a₀ + noise u‖ ^ 2 ≤ (‖a₀‖ + ‖noise u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖a₀‖ - ‖noise u‖)]
    simpa [a₀, ω, dw, c, cHat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖a₀ + noise u‖)]
      using hsq
  have hbd : ∀ᵐ u ∂μ,
      (∑ k : Fin 2, ‖cHat u k‖ ^ 2 ≤ (2 : ℝ)) ∧
      (∑ k : Fin 2, ‖misalignmentCoeff (c u k) (cHat u k)‖ ^ 2 ≤ (2 : ℝ)) ∧
      (1 : ℝ) ≤ ∑ k : Fin 2, ω u k ∧
      ∑ k : Fin 2, ω u k ≤ (2 : ℝ) * 1 := by
    refine Filter.Eventually.of_forall fun _ ↦ ⟨?_, ?_, ?_, ?_⟩
    · simp [cHat, cHat₀]
    · simp [c, cHat, hmis_val]
    · simp [ω, ω₀]
    · simp [ω, ω₀]
  have hL1 := lemma1_condExp_otaError_le (m₀ := MeasurableSpace.pi) (ℋ := ⊥) bot_le (by norm_num)
    one_pos (by norm_num) hω_meas hdw_meas hc_meas hcHat_meas hpos hnoise_mean hnoise_sq_mean
    hnoise_int hnoise_int2 hscaled_int2 heOTA_int2
  have hUni := lemma1_uniform_condExp_otaError_le (m₀ := MeasurableSpace.pi) (ℋ := ⊥) bot_le
    (by norm_num) one_pos (by norm_num) one_pos hω_meas hdw_meas hc_meas hcHat_meas hpos
    hnoise_mean hnoise_sq_mean hnoise_int hnoise_int2 hscaled_int2 heOTA_int2 hbd
  have hReal := lemma1_realPart_uniform_condExp_le (m₀ := MeasurableSpace.pi) (ℋ := ⊥) bot_le
    (by norm_num) one_pos (by norm_num) one_pos hω_meas hdw_meas hc_meas hcHat_meas hpos
    hnoise_mean hnoise_sq_mean hnoise_int hnoise_int2 hscaled_int2 heOTA_int2 hbd
  refine ⟨μ, hprob, ⊥, bot_le, 1, 2, 1, 2, 2, 1, ω, dw, c, cHat, noise,
    one_pos, by norm_num, one_pos, by norm_num, by norm_num,
    hω_meas, hdw_meas, hc_meas, hcHat_meas, hpos, ?_, hnoise_mean, hnoise_sq_mean,
    hnoise_int, hnoise_int2, hscaled_int2, heOTA_int2, hbd, hL1, hUni, hReal⟩
  refine Filter.Eventually.of_forall fun _ ↦ ⟨hc_ne, ?_⟩
  simp only [c, cHat, hxi_val]
  norm_num

end

end Papers.arxiv_2607_17169
