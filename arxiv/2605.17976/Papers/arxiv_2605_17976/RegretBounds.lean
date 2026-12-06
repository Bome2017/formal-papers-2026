module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinzhe Yuan, Zhuo Chen, Jianshu Zhang, Huan
   Xiong, Nanyang Ye, Yuqiang Li, Qinying Gu, "Unleashing LLMs in Bayesian Optimization:
   Preference-Guided Framework for Scientific Discovery", arXiv:2605.17976 (v1),
   https://arxiv.org/abs/2605.17976. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.Concentration
public import Papers.arxiv_2605_17976.Defs

/-!
# RKHS Confidence Bounds, Information-Gain Width Sums, and Lifted-GP-UCB Regret

This module establishes uniform reproducing-kernel Hilbert space (RKHS) posterior confidence
bounds, Gaussian-process mutual-information and predictive-width inequalities, deterministic
cumulative regret reductions, high-probability Lifted-GP-UCB regret bounds under both misaligned
and aligned preference lifts, and analytical comparisons against unlifted GP-UCB from
`arXiv:2605.17976v1`, proved under standard Lean axioms.

Round indices `n, t : ℕ` are `0`-indexed: round `n` conditions on prior sites `0, ..., n - 1`
(corresponding to `1`-indexed round `t = n + 1` with `t - 1 = n` prior observations), so
`gpMaxInfoGain k σ n` represents $\gamma_{t - 1}$ and cumulative regret sums over
`Finset.range T`.

## Main declarations

* **RKHS confidence bounds**: `rkhs_ucb_confidence_bound`, `rkhs_ucb_confidence_bound_tight`,
  `rkhs_ucb_confidence_bound_of_one_le_sigma`, `rkhs_ucb_confidence_bound_of_iIndepFun`,
  `rkhs_ucb_confidence_bound_tight_of_iIndepFun`,
  `rkhs_ucb_confidence_bound_of_one_le_sigma_of_iIndepFun`.
* **Information gain & width sums**: `gpSampleInfoGain_eq_sum_sq_gpPostStd`,
  `toReal_mutualInfoRV_toLp_add_eq_sum_sq_gpPostStd`,
  `toReal_mutualInfoRV_multivariateGaussian_eq_sum_sq_gpPostStd`,
  `sum_min_one_sq_gpPostStd_le_two_div_log_two_mul_gpMaxInfoGain`,
  `sum_min_one_sq_gpPostStd_le_four_mul_gpMaxInfoGain`, `width_sum_le_sqrt_div_log`,
  `one_le_log_one_add_inv_sq_iff`, `width_sum_le_sqrt_of_one_le_log`,
  `width_sum_le_sqrt_of_sigma_le`.
* **Deterministic regret**: `cumRegret_le_two_mul_sum_gpPostStd_sub_one`,
  `cumRegret_le_two_mul_sum_gpPostStd_of_mono`, `cumRegret_le_sqrt_eight_div_log_of_mono`,
  `cumRegret_lifted_le_ucbBetaParam`.
* **High-probability Lifted-GP-UCB regret**: `lifted_gp_ucb_regret_of_residual_norm_le`,
  `lifted_gp_ucb_regret_inRegion`, `lifted_gp_ucb_regret_conservative`,
  `lifted_gp_ucb_regret_of_iIndepFun`, `lifted_gp_ucb_regret_misaligned`,
  `lifted_gp_ucb_regret_misaligned_of_nonneg`, `inRegionRadius_rkhsLift_le_alignedRadiusBound_*`,
  `lifted_gp_ucb_regret_aligned_radiusStep`, `lifted_gp_ucb_regret_aligned_orthProj`,
  `lifted_gp_ucb_regret_aligned_cosineStep`, `unscaledBetaParam`,
  `lifted_gp_ucb_regret_of_one_le_sigma`, `lifted_gp_ucb_regret_of_sigma_le`.
* **Comparison with standard GP-UCB**: `liftedRegretBound`,
  `liftedRegretBound_conservativeRadius_zero_lam`, `liftedRegretBound_alignedRadiusBound_zero`,
  `liftedRegretBound_alignedRadiusBound_lt`, `liftedRegretBound_conservativeRadius_eq`,
  `liftedRegretBound_conservativeRadius_sub_le`.

## Source correspondence

* `iclr2026_conference.tex` (`arXiv:2605.17976v1`):
  - Section 3.4, Theorem 1 (`iclr2026_conference.tex:294--380`): high-probability
    misaligned ($B_{\mathrm{out}}$) and aligned ($B_{\mathrm{in}} \le B_0\sqrt{1 - c^2}$) bounds.
  - Section 3.4, Remark 1 (`iclr2026_conference.tex:382--387`): zero-lift recovery, strict
    contraction, and bounded overhead.
  - Appendix A, Lemma 1 (`iclr2026_conference.tex:652--685`): RKHS UCB bounds.
  - Appendix A, Lemma 2 (`iclr2026_conference.tex:686--706`): width bounds.
  - Appendix A, Theorem 3 (`iclr2026_conference.tex:707--777`): centered Lifted-GP-UCB regret.

## Formalization Notes

Four discrepancies in `arXiv:2605.17976v1` are repaired (witnessed in `Counterexamples.lean`):

1. **Noise scaling & cross-term**: omitted $|\sigma|^{-1}$ (for $0 < \sigma < 1$) and cross-term
   repaired via `ucbBetaParam` (unscaled factor recovered for $1 \le \sigma$).
2. **Log factors**: capped variance sum repairs
   missing $1 / \ln 2$; width bound repairs missing $1 / \sqrt{\ln(1 + \sigma^{-2})}$ (unscaled
   for $0 < \sigma \le 1 / \sqrt{e - 1}$).
3. **Mean-shift restoration**: `IsLiftedGPSelection` restores
   $\mu(x) + \tau(x)$ in `liftedUCBScore`.
4. **Pre-lift alignment (Theorem 1 at `iclr2026_conference.tex:340--380`, Theorem 3 at
   `iclr2026_conference.tex:772--776`)**: pre-lift `radiusAlignment` and
   `rkhsCosineAlignment` yield $B_{\mathrm{in}} \le B_0\sqrt{1 - c^2}$ non-circularly.
-/

public section

namespace Papers.arxiv_2605_17976

open Finset Function MeasureTheory Matrix ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Internal helpers -/

private lemma posSemidef_of_rkhs_kernel {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) : Matrix.PosSemidef k := by
  have hinner : ∀ a b : X, ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k b a :=
    fun a b ↦ by simp [hker]
  have hsymm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    rw [← hinner b a, real_inner_comm, hinner a b]
  rw [posSemidef_iff_isPsdKernel, RKHS.isPsdKernel_iff]
  refine ⟨hsymm, fun T z ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun c ↦ ?_⟩⟩
  · ext i j; simp [hsymm (z j) (z i)]
  · have hsum : ⟪∑ i, c i • RKHS.kerFun H (z i) 1, ∑ j, c j • RKHS.kerFun H (z j) 1⟫_ℝ =
        c ⬝ᵥ (RKHS.gramMatrix k z *ᵥ c) := by
      rw [sum_inner, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, hinner, hsymm (z j) (z i),
        RKHS.gramMatrix_apply]
      ring
    simp only [star_trivial, ← hsum, real_inner_self_eq_norm_sq]; exact sq_nonneg _

private lemma measureReal_mono_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S T : Set Ω} (h : S ⊆ T) : P.real S ≤ P.real T :=
  ENNReal.toReal_mono (measure_ne_top P _) (measure_mono h)

private lemma two_mul_sqrt_mul_sqrt_eq {βSq A : ℝ} (hβ : 0 ≤ βSq) :
    2 * Real.sqrt βSq * Real.sqrt A = Real.sqrt (4 * βSq * A) := by
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← Real.sqrt_mul (mul_nonneg (by norm_num) hβ)]

/-! ### 1. Uniform anytime RKHS GP posterior confidence bounds -/

section CompactAdaptedConfidence

variable {X H Ω : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {k : X → X → ℝ}
  (hker : ∀ u v : X, RKHS.kernel H u v 1 = k u v)
  (hk_cont : Continuous (Function.uncurry k)) (hk₁ : ∀ z, k z z ≤ 1) {f : H} {B : ℝ}
  (hf : ‖f‖ ≤ B) {R : ℝ} (hR : 0 ≤ R) {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ}
  (hx_meas : ∀ n, Measurable[ℱ n] (x n)) (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω)
  (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
  (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
  {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
include hker hk_cont hk₁ hf hR hx_meas hy hε_meas hsubG hδ

/-- Uniform anytime RKHS posterior confidence bound on a compact domain for adapted query designs
and conditionally $R$-sub-Gaussian noise, expressed via `ucbBetaParam`. -/
theorem rkhs_ucb_confidence_bound {σ : ℝ} (hσ : 0 < σ) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ y i ω) z| ≤
        Real.sqrt (ucbBetaParam k σ R δ n B) * gpPostStd k σ (fun i : Fin n ↦ x i ω) z} := by
  have hB : 0 ≤ B := (norm_nonneg f).trans hf
  refine (measureReal_forall_abs_sub_gpPostMean_le_max_add_one hker hk₁ hf hσ hR hy
    (measurable_kernel_of_compactSpace hk_cont hx_meas) hε_meas hsubG hδ).trans
    (measureReal_mono_subset fun ω hω n z ↦ ?_)
  rw [sqrt_ucbBetaParam k σ hR δ n hB, abs_of_pos hσ]; exact hω n z

/-- Tighter uniform anytime RKHS posterior confidence bound on a compact domain omitting `+ 1`. -/
theorem rkhs_ucb_confidence_bound_tight {σ : ℝ} (hσ : 0 < σ) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ y i ω) z| ≤
        (B + σ⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ n + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i ω) z} :=
  measureReal_forall_abs_sub_gpPostMean_le_max hker hk₁ hf hσ hR hy
    (measurable_kernel_of_compactSpace hk_cont hx_meas) hε_meas hsubG hδ

/-- Unscaled uniform anytime RKHS posterior confidence bound on a compact domain when `1 ≤ σ`. -/
theorem rkhs_ucb_confidence_bound_of_one_le_sigma {σ : ℝ} (hσ : 1 ≤ σ) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i ω) (fun i : Fin n ↦ y i ω) z| ≤
        (B + R * Real.sqrt (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i ω) z} :=
  measureReal_forall_abs_sub_gpPostMean_le_of_one_le_sigma hker hk₁ hf hσ hR hy
    (measurable_kernel_of_compactSpace hk_cont hx_meas) hε_meas hsubG hδ

end CompactAdaptedConfidence

section DetDesignConfidence

variable {X H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : X → X → ℝ}
  (hker : ∀ u v : X, RKHS.kernel H u v 1 = k u v) (hk₁ : ∀ z, k z z ≤ 1) {f : H} {B : ℝ}
  (hf : ‖f‖ ≤ B) {R : ℝ} (hR : 0 ≤ R) (x : ℕ → X) {ε y : ℕ → Ω → ℝ}
  (hy : ∀ n ω, y n ω = f (x n) + ε n ω) (hindep : iIndepFun ε P)
  (hsubG : ∀ n, HasSubgaussianMGF (ε n) (R ^ 2).toNNReal P) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
include hker hk₁ hf hR x hy hindep hsubG hδ

/-- Deterministic-design uniform anytime RKHS posterior confidence bound under independent
$R$-sub-Gaussian noise, expressed via `ucbBetaParam`. -/
theorem rkhs_ucb_confidence_bound_of_iIndepFun {σ : ℝ} (hσ : 0 < σ) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ y i ω) z| ≤
        Real.sqrt (ucbBetaParam k σ R δ n B) * gpPostStd k σ (fun i : Fin n ↦ x i) z} := by
  have hB : 0 ≤ B := (norm_nonneg f).trans hf
  refine (measureReal_forall_abs_sub_gpPostMean_le_max_of_iIndepFun hker hk₁ hf hσ hR x hy hindep
    hsubG hδ).trans (measureReal_mono_subset fun ω hω n z ↦ (hω n z).trans ?_)
  rw [sqrt_ucbBetaParam k σ hR δ n hB, abs_of_pos hσ]
  refine mul_le_mul_of_nonneg_right ?_ (gpPostStd_nonneg k σ _ z)
  have hsq : Real.sqrt (2 * (gpMaxInfoGain k σ n + Real.log (1 / δ))) ≤
      Real.sqrt (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / δ))) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg (inv_nonneg.mpr hσ.le) hR)]

/-- Tighter deterministic-design uniform anytime RKHS confidence bound omitting `+ 1`. -/
theorem rkhs_ucb_confidence_bound_tight_of_iIndepFun {σ : ℝ} (hσ : 0 < σ) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ y i ω) z| ≤
        (B + σ⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ n + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i) z} :=
  measureReal_forall_abs_sub_gpPostMean_le_max_of_iIndepFun hker hk₁ hf hσ hR x hy hindep hsubG hδ

/-- Unscaled deterministic-design uniform anytime RKHS posterior confidence bound when `1 ≤ σ`. -/
theorem rkhs_ucb_confidence_bound_of_one_le_sigma_of_iIndepFun {σ : ℝ} (hσ : 1 ≤ σ) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (z : X),
      |f z - gpPostMean k σ (fun i : Fin n ↦ x i) (fun i : Fin n ↦ y i ω) z| ≤
        (B + R * Real.sqrt (2 * (gpMaxInfoGain k σ n + 1 + Real.log (1 / δ)))) *
          gpPostStd k σ (fun i : Fin n ↦ x i) z} :=
  measureReal_forall_abs_sub_gpPostMean_le_of_one_le_sigma_of_iIndepFun hker hk₁ hf hσ hR x hy
    hindep hsubG hδ

end DetDesignConfidence

/-! ### 2. Information-gain decomposition, capped variance sums, and width-sum bounds -/

/-- Telescopic finite-sample information-gain decomposition written in terms of squared predictive
standard deviations `gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ^ 2`. -/
theorem gpSampleInfoGain_eq_sum_sq_gpPostStd {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0) (x : ℕ → X) (T : ℕ) :
    gpSampleInfoGain k σ (fun i : Fin T ↦ x i) =
      2⁻¹ * ∑ t ∈ Finset.range T,
        Real.log (1 + σ⁻¹ ^ 2 * gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ^ 2) := by
  rw [gpSampleInfoGain_eq_sum hk hσ x T]
  exact congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ by
    rw [sq_gpPostStd hk hσ (fun i : Fin t ↦ x i) (x t)])

/-- Path-space Gaussian-process mutual-information decomposition: the Shannon mutual information
between noisy observations $Y_i = F(x_i) + E_i$ on `Fin T` and the full GP sample path $F$ equals
$\frac{1}{2} \sum_{t = 0}^{T - 1} \log(1 + \sigma^{-2} s_t^2(x_t))$. -/
theorem toReal_mutualInfoRV_toLp_add_eq_sum_sq_gpPostStd {X Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : X → Ω → ℝ} {m : X → ℝ} {k : X → X → ℝ}
    (hF : IsMeanCovGaussianProcess F m k P) (hF_meas : ∀ z, Measurable (F z))
    {σ : ℝ} (hσ : σ ≠ 0) (x : ℕ → X) {T : ℕ} {E : Ω → EuclideanSpace ℝ (Fin T)}
    (hE : HasLaw E (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin T) (Fin T) ℝ))) P)
    (hindep : IndepFun (fun ω z ↦ F z ω) E P) :
    (InformationTheory.mutualInfoRV
      (fun ω ↦ WithLp.toLp 2 (fun i : Fin T ↦ F (x i) ω) + E ω) (fun ω z ↦ F z ω) P).toReal =
      2⁻¹ * ∑ t ∈ Finset.range T,
        Real.log (1 + σ⁻¹ ^ 2 * gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ^ 2) := by
  have hk : Matrix.PosSemidef k := by
    classical
    rw [posSemidef_iff_isPsdKernel, RKHS.isPsdKernel_iff]
    refine ⟨fun a b ↦ by rw [← hF.covariance_eq a b, covariance_comm, hF.covariance_eq b a],
      fun N z ↦ ?_⟩
    let I : Finset X := Finset.univ.image z
    let φ : Fin N → I := fun i ↦ ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩
    rw [show RKHS.gramMatrix k z = (Matrix.of fun (i j : I) ↦ k ↑i ↑j).submatrix φ φ by
      rw [RKHS.gramMatrix_def]; ext i j; rfl]
    exact (hF.isCovarianceKernel I).submatrix φ
  rw [hF.mutualInfoRV_toLp_add hF_meas hσ (fun i : Fin T ↦ x i) hE hindep,
    ENNReal.toReal_ofReal (gpSampleInfoGain_nonneg hk hσ (fun i : Fin T ↦ x i)),
    gpSampleInfoGain_eq_sum_sq_gpPostStd hk hσ x T]

/-- Finite-dimensional Gaussian mutual-information decomposition on `Fin T` in terms of squared
predictive standard deviations. -/
theorem toReal_mutualInfoRV_multivariateGaussian_eq_sum_sq_gpPostStd {X Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) (x : ℕ → X) {T : ℕ} {m : EuclideanSpace ℝ (Fin T)}
    {F_T E : Ω → EuclideanSpace ℝ (Fin T)}
    (hF : HasLaw F_T (multivariateGaussian m (RKHS.gramMatrix k (fun i : Fin T ↦ x i))) P)
    (hE : HasLaw E (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin T) (Fin T) ℝ))) P)
    (hindep : IndepFun F_T E P) :
    (InformationTheory.mutualInfoRV (fun ω ↦ F_T ω + E ω) F_T P).toReal =
      2⁻¹ * ∑ t ∈ Finset.range T,
        Real.log (1 + σ⁻¹ ^ 2 * gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ^ 2) := by
  rw [toReal_mutualInfoRV_add_multivariateGaussian_eq_sum hk hσ x hF hE hindep]
  exact congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ by
    rw [sq_gpPostStd hk hσ (fun i : Fin t ↦ x i) (x t)])

/-- Sharp capped posterior-variance sum bound `(2 / Real.log 2) * gpMaxInfoGain k σ T` written in
terms of `gpPostStd ... ^ 2`. -/
theorem sum_min_one_sq_gpPostStd_le_two_div_log_two_mul_gpMaxInfoGain {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0) {C : ℝ} (hC : ∀ z, k z z ≤ C)
    (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, min 1 (σ⁻¹ ^ 2 * gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ^ 2) ≤
      (2 / Real.log 2) * gpMaxInfoGain k σ T := by
  simp_rw [sq_gpPostStd hk hσ]
  exact sum_min_one_gpPostVar_le_max hk hσ hC x T

/-- Rational-constant capped posterior-variance sum bound `4 * gpMaxInfoGain k σ T`. -/
theorem sum_min_one_sq_gpPostStd_le_four_mul_gpMaxInfoGain {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0) {C : ℝ} (hC : ∀ z, k z z ≤ C)
    (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, min 1 (σ⁻¹ ^ 2 * gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ^ 2) ≤
      4 * gpMaxInfoGain k σ T := by
  simp_rw [sq_gpPostStd hk hσ]
  exact sum_min_one_gpPostVar_le_four_mul_max hk hσ hC x T

/-- Cumulative GP predictive standard-deviation bound for `σ ≠ 0` under `∀ z, k z z ≤ 1`. -/
theorem width_sum_le_sqrt_div_log {X : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) (hk₁ : ∀ z, k z z ≤ 1) (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ≤
      Real.sqrt (2 * (T : ℝ) * gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) :=
  sum_gpPostStd_le_max hk hσ hk₁ x T

/-- For `0 < σ`, `1 ≤ Real.log (1 + σ⁻¹ ^ 2)` holds if and only if
`σ ≤ 1 / Real.sqrt (Real.exp 1 - 1)`. -/
theorem one_le_log_one_add_inv_sq_iff {σ : ℝ} (hσ : 0 < σ) :
    1 ≤ Real.log (1 + σ⁻¹ ^ 2) ↔ σ ≤ 1 / Real.sqrt (Real.exp 1 - 1) := by
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hsub_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr hexp1
  have hsqrt_pos : 0 < Real.sqrt (Real.exp 1 - 1) := Real.sqrt_pos.mpr hsub_pos
  rw [Real.le_log_iff_exp_le (by positivity : 0 < 1 + σ⁻¹ ^ 2), ← sub_le_iff_le_add', one_div]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hsq := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (inv_nonneg.mpr hσ.le))
    simpa using inv_anti₀ hsqrt_pos hsq
  · have hinv : Real.sqrt (Real.exp 1 - 1) ≤ σ⁻¹ := by simpa using inv_anti₀ hσ hle
    exact (Real.sq_sqrt hsub_pos.le).symm.trans_le (pow_le_pow_left₀ hsqrt_pos.le hinv 2)

/-- Unscaled cumulative GP predictive width bound when `1 ≤ Real.log (1 + σ⁻¹ ^ 2)`. -/
theorem width_sum_le_sqrt_of_one_le_log {X : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) (hk₁ : ∀ z, k z z ≤ 1) (hlog : 1 ≤ Real.log (1 + σ⁻¹ ^ 2))
    (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ≤
      Real.sqrt (2 * (T : ℝ) * gpMaxInfoGain k σ T) := by
  refine (width_sum_le_sqrt_div_log hk hσ hk₁ x T).trans (Real.sqrt_le_sqrt ?_)
  exact div_le_self (mul_nonneg (by positivity) (gpMaxInfoGain_nonneg hk hσ hk₁ T)) hlog

/-- Unscaled cumulative GP predictive width bound in the small-noise regime
`0 < σ` and `σ ≤ 1 / Real.sqrt (Real.exp 1 - 1)`. -/
theorem width_sum_le_sqrt_of_sigma_le {X : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ 1 / Real.sqrt (Real.exp 1 - 1)) (hk₁ : ∀ z, k z z ≤ 1)
    (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ≤
      Real.sqrt (2 * (T : ℝ) * gpMaxInfoGain k σ T) :=
  width_sum_le_sqrt_of_one_le_log hk hσ.ne' hk₁
    ((one_le_log_one_add_inv_sq_iff hσ).mpr hσ_le) x T

/-! ### 3. Deterministic conditional cumulative regret chain -/

/-- Deterministic cumulative regret reduction to the predictive width sum with horizon multiplier
`βSqrt (T - 1)` when `βSqrt` is monotone. -/
theorem cumRegret_le_two_mul_sum_gpPostStd_sub_one {X : Type*} {k : X → X → ℝ} {σ : ℝ}
    {f μ τ fRes : X → ℝ} {βSqrt : ℕ → ℝ} {x : ℕ → X} {y : ℕ → ℝ}
    (hf : ∀ z, f z = μ z + τ z + fRes z) (hβ_mono : Monotone βSqrt)
    (hsel : IsLiftedGPSelection k σ μ τ βSqrt x y)
    (hconf : ∀ (t : ℕ) (z : X),
      |fRes z - gpPostMean k σ (fun i : Fin t ↦ x i) (residualLabels y μ τ x t) z| ≤
        βSqrt t * gpPostStd k σ (fun i : Fin t ↦ x i) z)
    (xStar : X) (T : ℕ) :
    cumRegret f xStar x T ≤
      2 * βSqrt (T - 1) * ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) := by
  rw [cumRegret_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have hstep := instRegret_le_two_mul_gpPostStd hf (hconf t xStar) (hconf t (x t))
    ((isLiftedGPSelection_iff k σ μ τ βSqrt x y).mp hsel t xStar)
  have hβ_le : βSqrt t ≤ βSqrt (T - 1) := hβ_mono (Nat.le_sub_one_of_lt (Finset.mem_range.mp ht))
  exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) (gpPostStd_nonneg k σ _ (x t)))

/-- Deterministic cumulative regret reduction to the predictive width sum with horizon multiplier
`βSqrt T` when `βSqrt` is monotone. -/
theorem cumRegret_le_two_mul_sum_gpPostStd_of_mono {X : Type*} {k : X → X → ℝ} {σ : ℝ}
    {f μ τ fRes : X → ℝ} {βSqrt : ℕ → ℝ} {x : ℕ → X} {y : ℕ → ℝ}
    (hf : ∀ z, f z = μ z + τ z + fRes z) (hβ_mono : Monotone βSqrt)
    (hsel : IsLiftedGPSelection k σ μ τ βSqrt x y)
    (hconf : ∀ (t : ℕ) (z : X),
      |fRes z - gpPostMean k σ (fun i : Fin t ↦ x i) (residualLabels y μ τ x t) z| ≤
        βSqrt t * gpPostStd k σ (fun i : Fin t ↦ x i) z)
    (xStar : X) (T : ℕ) :
    cumRegret f xStar x T ≤
      2 * βSqrt T * ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) := by
  refine (cumRegret_le_two_mul_sum_gpPostStd_sub_one hf hβ_mono hsel hconf xStar T).trans ?_
  have hle : βSqrt (T - 1) ≤ βSqrt T := hβ_mono (Nat.sub_le T 1)
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) :=
    Finset.sum_nonneg fun t _ ↦ gpPostStd_nonneg k σ _ (x t)
  exact mul_le_mul_of_nonneg_right (by linarith) hsum_nn

/-- Deterministic cumulative regret bound combining the UCB one-step reduction with the predictive
width-sum inequality for a monotone squared confidence sequence `β`. -/
theorem cumRegret_le_sqrt_eight_div_log_of_mono {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0) (hk₁ : ∀ z, k z z ≤ 1)
    {f μ τ fRes : X → ℝ} {β : ℕ → ℝ} {x : ℕ → X} {y : ℕ → ℝ}
    (hf : ∀ z, f z = μ z + τ z + fRes z) (hβ_nn : ∀ t, 0 ≤ β t) (hβ_mono : Monotone β)
    (hsel : IsLiftedGPSelection k σ μ τ (fun t ↦ Real.sqrt (β t)) x y)
    (hconf : ∀ (t : ℕ) (z : X),
      |fRes z - gpPostMean k σ (fun i : Fin t ↦ x i) (residualLabels y μ τ x t) z| ≤
        Real.sqrt (β t) * gpPostStd k σ (fun i : Fin t ↦ x i) z)
    (xStar : X) (T : ℕ) :
    cumRegret f xStar x T ≤
      Real.sqrt (8 * (T : ℝ) * β T * gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) := by
  have hsqrt_mono : Monotone fun t ↦ Real.sqrt (β t) := fun _ _ h ↦ Real.sqrt_le_sqrt (hβ_mono h)
  have h1 := cumRegret_le_two_mul_sum_gpPostStd_of_mono hf hsqrt_mono hsel hconf xStar T
  have hmul : 2 * Real.sqrt (β T) *
        ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ≤
      2 * Real.sqrt (β T) *
        Real.sqrt (2 * (T : ℝ) * gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) :=
    mul_le_mul_of_nonneg_left (width_sum_le_sqrt_div_log hk hσ hk₁ x T) (by positivity)
  refine (h1.trans hmul).trans_eq ?_
  rw [two_mul_sqrt_mul_sqrt_eq (hβ_nn T)]; congr 1; ring

/-- Deterministic Lifted-GP-UCB cumulative regret chain for `f z = μ z + f₀ z` under residual lift
`rkhsLift H xGrid a lam` and `ucbBetaParam`, yielding both `(T - 1)`- and `T`-indexed bounds. -/
theorem cumRegret_lifted_le_ucbBetaParam {H X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    {k : X → X → ℝ} (hker : ∀ u v : X, RKHS.kernel H u v 1 = k u v) {σ R δ B : ℝ}
    (hσ : σ ≠ 0) (hk₁ : ∀ z, k z z ≤ 1) (hR : 0 ≤ R) (hB : 0 ≤ B)
    {f μ : X → ℝ} {f₀ : H} (hf : ∀ z, f z = μ z + f₀ z) (xGrid : G → X) (a : G → ℝ) (lam : ℝ)
    {x : ℕ → X} {y : ℕ → ℝ}
    (hsel : IsLiftedGPSelection k σ μ (rkhsLift H xGrid a lam)
      (fun t ↦ Real.sqrt (ucbBetaParam k σ R δ t B)) x y)
    (hconf : ∀ (t : ℕ) (z : X),
      |residualElement f₀ (rkhsLift H xGrid a lam) z -
          gpPostMean k σ (fun i : Fin t ↦ x i)
            (residualLabels y μ (rkhsLift H xGrid a lam) x t) z| ≤
        Real.sqrt (ucbBetaParam k σ R δ t B) * gpPostStd k σ (fun i : Fin t ↦ x i) z)
    (xStar : X) (T : ℕ) :
    cumRegret f xStar x T ≤
        2 * Real.sqrt (ucbBetaParam k σ R δ (T - 1) B) *
          ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ∧
      cumRegret f xStar x T ≤
        2 * Real.sqrt (ucbBetaParam k σ R δ T B) *
          ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ∧
      cumRegret f xStar x T ≤
        Real.sqrt (8 * (T : ℝ) * ucbBetaParam k σ R δ (T - 1) B *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) ∧
      cumRegret f xStar x T ≤
        Real.sqrt (8 * (T : ℝ) * ucbBetaParam k σ R δ T B *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) := by
  let _ : Nonempty X := ⟨xStar⟩
  have hk := posSemidef_of_rkhs_kernel hker
  have hf_decomp : ∀ z, f z = μ z + rkhsLift H xGrid a lam z +
      residualElement f₀ (rkhsLift H xGrid a lam) z := fun z ↦ by
    rw [hf z, residualElement_apply]; ring
  have hβ_mono := ucbBetaParam_mono_time hk hσ hk₁ hR δ hB
  have hsqrt_mono : Monotone fun t ↦ Real.sqrt (ucbBetaParam k σ R δ t B) :=
    fun _ _ h ↦ Real.sqrt_le_sqrt (hβ_mono h)
  have hw_sub :=
    cumRegret_le_two_mul_sum_gpPostStd_sub_one hf_decomp hsqrt_mono hsel hconf xStar T
  have hw_T := cumRegret_le_two_mul_sum_gpPostStd_of_mono hf_decomp hsqrt_mono hsel hconf xStar T
  have hreg_sub : cumRegret f xStar x T ≤
      Real.sqrt (8 * (T : ℝ) * ucbBetaParam k σ R δ (T - 1) B *
        gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) := by
    refine (hw_sub.trans (mul_le_mul_of_nonneg_left
      (width_sum_le_sqrt_div_log hk hσ hk₁ x T) (by positivity))).trans_eq ?_
    rw [two_mul_sqrt_mul_sqrt_eq (ucbBetaParam_nonneg k σ R δ (T - 1) B)]; congr 1; ring
  have hreg_T := cumRegret_le_sqrt_eight_div_log_of_mono hk hσ hk₁ hf_decomp
    (fun t ↦ ucbBetaParam_nonneg k σ R δ t B) hβ_mono hsel hconf xStar T
  exact ⟨hw_sub, hw_T, hreg_sub, hreg_T⟩

/-! ### 4. High-probability Lifted-GP-UCB regret bounds -/

/-- Under the radius-aligned step `lam = radiusAlignment f₀ g B₀ * B₀ / ‖g‖`, the effective
in-region RKHS radius is at most `alignedRadiusBound B₀ (radiusAlignment f₀ g B₀)`. -/
theorem inRegionRadius_rkhsLift_le_alignedRadiusBound_of_radiusStep {H X G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    {f₀ : H} {B₀ lam : ℝ} (hf₀ : ‖f₀‖ ≤ B₀) (xGrid : G → X) (a : G → ℝ)
    (hlam : lam = radiusAlignment f₀ (rkhsPrefDir H xGrid a) B₀ * B₀ / ‖rkhsPrefDir H xGrid a‖) :
    inRegionRadius f₀ (rkhsLift H xGrid a lam) ≤
      alignedRadiusBound B₀ (radiusAlignment f₀ (rkhsPrefDir H xGrid a) B₀) := by
  rw [inRegionRadius_def, rkhsLift_def, alignedRadiusBound_def]
  exact norm_sub_smul_le_aligned_of_step hf₀ hlam

/-- Under the orthogonal-projection step `lam = ⟪f₀, g⟫_ℝ / ‖g‖ ^ 2`, the effective in-region RKHS
radius is at most `alignedRadiusBound B₀ (rkhsCosineAlignment f₀ g)`. -/
theorem inRegionRadius_rkhsLift_le_alignedRadiusBound_of_orthProj {H X G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    {f₀ : H} {B₀ lam : ℝ} (hf₀ : ‖f₀‖ ≤ B₀) (xGrid : G → X) (a : G → ℝ)
    (hlam : lam = ⟪f₀, rkhsPrefDir H xGrid a⟫_ℝ / ‖rkhsPrefDir H xGrid a‖ ^ 2) :
    inRegionRadius f₀ (rkhsLift H xGrid a lam) ≤
      alignedRadiusBound B₀ (rkhsCosineAlignment f₀ (rkhsPrefDir H xGrid a)) := by
  rw [inRegionRadius_def, rkhsLift_def, alignedRadiusBound_def, hlam]
  exact norm_sub_orthProj_le (rkhsPrefDir H xGrid a) hf₀

/-- Unscaled squared confidence multiplier
$\big(B + R\sqrt{2(\gamma_t + 1 + \ln(1 / \delta))}\big)^2$ valid in the regime `1 ≤ σ`. -/
noncomputable def unscaledBetaParam {X : Type*} (k : X → X → ℝ) (σ R δ : ℝ) (t : ℕ) (B : ℝ) : ℝ :=
  (B + R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ)))) ^ 2

/-- Definitional expansion of `unscaledBetaParam`. -/
theorem unscaledBetaParam_def {X : Type*} (k : X → X → ℝ) (σ R δ : ℝ) (t : ℕ) (B : ℝ) :
    unscaledBetaParam k σ R δ t B =
      (B + R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ)))) ^ 2 := by rfl

/-- Square root of `unscaledBetaParam` when `0 ≤ B` and `0 ≤ R`. -/
theorem sqrt_unscaledBetaParam {X : Type*} (k : X → X → ℝ) (σ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (δ : ℝ) (t : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Real.sqrt (unscaledBetaParam k σ R δ t B) =
      B + R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ))) := by
  rw [unscaledBetaParam_def]; exact Real.sqrt_sq (by positivity)

section LiftedRegret

variable {X H G Ω : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [Fintype G] [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {k : X → X → ℝ}

section FiltratedRegret

variable {ℱ : Filtration ℕ mΩ} (hker : ∀ u v : X, RKHS.kernel H u v 1 = k u v)
  (hk_cont : Continuous (Function.uncurry k)) (hk₁ : ∀ z, k z z ≤ 1)
include hker hk_cont hk₁

/-- Master high-probability Lifted-GP-UCB regret bound for any radius `B` dominating the residual
RKHS norm, holding simultaneously over all horizons `T : ℕ` and comparators `xStar : X`. -/
theorem lifted_gp_ucb_regret_of_residual_norm_le {f μ : X → ℝ} {f₀ : H}
    (hf : ∀ z, f z = μ z + f₀ z) (xGrid : G → X) (a : G → ℝ) (lam : ℝ) {B σ R : ℝ}
    (hB : ‖residualElement f₀ (rkhsLift H xGrid a lam)‖ ≤ B) (hσ : 0 < σ) (hR : 0 ≤ R)
    {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ} (hx_meas : ∀ n, Measurable[ℱ n] (x n))
    (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω) (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hsel : ∀ ω, IsLiftedGPSelection k σ μ (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (ucbBetaParam k σ R δ n B)) (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        2 * Real.sqrt (ucbBetaParam k σ R δ T B) *
          ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i ω) (x t ω) ∧
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) * ucbBetaParam k σ R δ T B *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))} := by
  let τ : H := rkhsLift H xGrid a lam
  let fRes : H := residualElement f₀ τ
  let yRes : ℕ → Ω → ℝ := fun n ω ↦ y n ω - μ (x n ω) - τ (x n ω)
  have hyRes : ∀ n ω, yRes n ω = fRes (x n ω) + ε n ω := fun n ω ↦ by
    simp only [yRes, fRes, hy n ω, hf (x n ω), residualElement_apply]; ring
  have hB_nn : 0 ≤ B := (norm_nonneg fRes).trans hB
  refine (rkhs_ucb_confidence_bound hker hk_cont hk₁ hB hR hx_meas hyRes hε_meas hsubG
    hδ hσ).trans (measureReal_mono_subset fun ω hω T xStar ↦ ?_)
  have hconf_ω : ∀ (t : ℕ) (z : X),
      |fRes z - gpPostMean k σ (fun i : Fin t ↦ x i ω)
          (residualLabels (y · ω) μ τ (x · ω) t) z| ≤
        Real.sqrt (ucbBetaParam k σ R δ t B) * gpPostStd k σ (fun i : Fin t ↦ x i ω) z := by
    intro t z
    have hlbl : (fun i : Fin t ↦ yRes i ω) = residualLabels (y · ω) μ τ (x · ω) t := by
      ext i; simp [yRes, residualLabels_apply]
    have ht := hω t z; rw [hlbl] at ht; exact ht
  have hchain := cumRegret_lifted_le_ucbBetaParam hker hσ.ne' hk₁ hR hB_nn hf xGrid a lam
    (hsel ω) hconf_ω xStar T
  exact ⟨hchain.2.1, hchain.2.2.2⟩

/-- High-probability Lifted-GP-UCB regret bound for a centered RKHS objective `f : H` (`μ = 0`)
calibrated with the exact in-region radius `inRegionRadius f (rkhsLift H xGrid a lam)`. -/
theorem lifted_gp_ucb_regret_inRegion (f : H) (xGrid : G → X) (a : G → ℝ) (lam : ℝ) {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 ≤ R) {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ}
    (hx_meas : ∀ n, Measurable[ℱ n] (x n)) (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω)
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hsel : ∀ ω, IsLiftedGPSelection k σ 0 (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (ucbBetaParam k σ R δ n (inRegionRadius f (rkhsLift H xGrid a lam))))
      (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        2 * Real.sqrt (ucbBetaParam k σ R δ T (inRegionRadius f (rkhsLift H xGrid a lam))) *
          ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i ω) (x t ω) ∧
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) *
          ucbBetaParam k σ R δ T (inRegionRadius f (rkhsLift H xGrid a lam)) *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))} :=
  lifted_gp_ucb_regret_of_residual_norm_le hker hk_cont hk₁
    (fun z ↦ (zero_add (f z)).symm) xGrid a lam
    (by rw [residualElement_def, inRegionRadius_def]) hσ hR hx_meas hy hε_meas hsubG hδ hsel

/-- High-probability Lifted-GP-UCB regret bound for a centered RKHS objective `f : H` (`‖f‖ ≤ B₀`)
calibrated with `conservativeRadius B₀ lam (rkhsPrefDir H xGrid a)` without assuming alignment. -/
theorem lifted_gp_ucb_regret_conservative {f : H} {B₀ : ℝ} (hf : ‖f‖ ≤ B₀) (xGrid : G → X)
    (a : G → ℝ) (lam : ℝ) {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ}
    (hx_meas : ∀ n, Measurable[ℱ n] (x n)) (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω)
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hsel : ∀ ω, IsLiftedGPSelection k σ 0 (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (ucbBetaParam k σ R δ n
        (conservativeRadius B₀ lam (rkhsPrefDir H xGrid a))))
      (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        2 * Real.sqrt (ucbBetaParam k σ R δ T
            (conservativeRadius B₀ lam (rkhsPrefDir H xGrid a))) *
          ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i ω) (x t ω) ∧
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) *
          ucbBetaParam k σ R δ T (conservativeRadius B₀ lam (rkhsPrefDir H xGrid a)) *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))} :=
  lifted_gp_ucb_regret_of_residual_norm_le hker hk_cont hk₁
    (fun z ↦ (zero_add (f z)).symm) xGrid a lam
    (by rw [residualElement_def, rkhsLift_def, ← inRegionRadius_def]
        exact inRegionRadius_le_conservativeRadius hf lam (rkhsPrefDir H xGrid a))
    hσ hR hx_meas hy hε_meas hsubG hδ hsel

section GeneralMean

variable {f μ : X → ℝ} {f₀ : H} {B₀ : ℝ} (hf : ∀ z, f z = μ z + f₀ z)
  {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ} (hx_meas : ∀ n, Measurable[ℱ n] (x n))
  (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω) (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
  {R : ℝ} (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
  {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
include hf hx_meas hy hε_meas hsubG hδ

/-- Worst-case (misaligned) high-probability Lifted-GP-UCB regret bound for an objective
`f z = μ z + f₀ z` with general prior mean `μ` and `‖f₀‖ ≤ B₀`. -/
theorem lifted_gp_ucb_regret_misaligned (hf₀ : ‖f₀‖ ≤ B₀) (xGrid : G → X) (a : G → ℝ) (lam : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    (hsel : ∀ ω, IsLiftedGPSelection k σ μ (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (ucbBetaParam k σ R δ n
        (conservativeRadius B₀ lam (rkhsPrefDir H xGrid a))))
      (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) *
          ucbBetaParam k σ R δ T (conservativeRadius B₀ lam (rkhsPrefDir H xGrid a)) *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))} :=
  (lifted_gp_ucb_regret_of_residual_norm_le hker hk_cont hk₁ hf xGrid a lam
    (by rw [residualElement_def, rkhsLift_def, ← inRegionRadius_def]
        exact inRegionRadius_le_conservativeRadius hf₀ lam (rkhsPrefDir H xGrid a))
    hσ hR hx_meas hy hε_meas hsubG hδ hsel).trans
    (measureReal_mono_subset fun _ hω T xStar ↦ (hω T xStar).2)

/-- Nonnegative-guidance (`0 ≤ lam`) worst-case Lifted-GP-UCB regret bound with explicit radius
`B₀ + lam * ‖rkhsPrefDir H xGrid a‖`. -/
theorem lifted_gp_ucb_regret_misaligned_of_nonneg (hf₀ : ‖f₀‖ ≤ B₀) (xGrid : G → X) (a : G → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {σ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    (hsel : ∀ ω, IsLiftedGPSelection k σ μ (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (ucbBetaParam k σ R δ n (B₀ + lam * ‖rkhsPrefDir H xGrid a‖)))
      (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) *
          ucbBetaParam k σ R δ T (B₀ + lam * ‖rkhsPrefDir H xGrid a‖) *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))} := by
  rw [← conservativeRadius_of_nonneg B₀ hlam (rkhsPrefDir H xGrid a)] at hsel ⊢
  exact lifted_gp_ucb_regret_misaligned hker hk_cont hk₁ hf hx_meas hy hε_meas hsubG hδ hf₀ xGrid
    a lam hσ hR hsel

/-- Aligned high-probability Lifted-GP-UCB regret bound under the radius-aligned step
`lam = radiusAlignment f₀ g B₀ * B₀ / ‖g‖`, contracting the effective radius to
`alignedRadiusBound B₀ (radiusAlignment f₀ g B₀)`. -/
theorem lifted_gp_ucb_regret_aligned_radiusStep (hf₀ : ‖f₀‖ ≤ B₀) (xGrid : G → X) (a : G → ℝ)
    {lam : ℝ}
    (hlam : lam = radiusAlignment f₀ (rkhsPrefDir H xGrid a) B₀ * B₀ / ‖rkhsPrefDir H xGrid a‖)
    {σ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    (hsel : ∀ ω, IsLiftedGPSelection k σ μ (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (ucbBetaParam k σ R δ n
        (alignedRadiusBound B₀ (radiusAlignment f₀ (rkhsPrefDir H xGrid a) B₀))))
      (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) *
          ucbBetaParam k σ R δ T
            (alignedRadiusBound B₀ (radiusAlignment f₀ (rkhsPrefDir H xGrid a) B₀)) *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))} :=
  (lifted_gp_ucb_regret_of_residual_norm_le hker hk_cont hk₁ hf xGrid a lam
    (by rw [residualElement_def, ← inRegionRadius_def]
        exact inRegionRadius_rkhsLift_le_alignedRadiusBound_of_radiusStep hf₀ xGrid a hlam)
    hσ hR hx_meas hy hε_meas hsubG hδ hsel).trans
    (measureReal_mono_subset fun _ hω T xStar ↦ (hω T xStar).2)

/-- Aligned high-probability Lifted-GP-UCB regret bound under the orthogonal-projection step
`lam = ⟪f₀, g⟫_ℝ / ‖g‖ ^ 2`, contracting the effective radius to
`alignedRadiusBound B₀ (rkhsCosineAlignment f₀ g)`. -/
theorem lifted_gp_ucb_regret_aligned_orthProj (hf₀ : ‖f₀‖ ≤ B₀) (xGrid : G → X) (a : G → ℝ)
    {lam : ℝ} (hlam : lam = ⟪f₀, rkhsPrefDir H xGrid a⟫_ℝ / ‖rkhsPrefDir H xGrid a‖ ^ 2)
    {σ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    (hsel : ∀ ω, IsLiftedGPSelection k σ μ (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (ucbBetaParam k σ R δ n
        (alignedRadiusBound B₀ (rkhsCosineAlignment f₀ (rkhsPrefDir H xGrid a)))))
      (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) *
          ucbBetaParam k σ R δ T
            (alignedRadiusBound B₀ (rkhsCosineAlignment f₀ (rkhsPrefDir H xGrid a))) *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))} :=
  (lifted_gp_ucb_regret_of_residual_norm_le hker hk_cont hk₁ hf xGrid a lam
    (by rw [residualElement_def, ← inRegionRadius_def]
        exact inRegionRadius_rkhsLift_le_alignedRadiusBound_of_orthProj hf₀ xGrid a hlam)
    hσ hR hx_meas hy hε_meas hsubG hδ hsel).trans
    (measureReal_mono_subset fun _ hω T xStar ↦ (hω T xStar).2)

/-- Aligned high-probability Lifted-GP-UCB regret bound written with the cosine step-size formula
`lam = rkhsCosineAlignment f₀ g * ‖f₀‖ / ‖g‖`. -/
theorem lifted_gp_ucb_regret_aligned_cosineStep (hf₀ : ‖f₀‖ ≤ B₀) (xGrid : G → X) (a : G → ℝ)
    {lam : ℝ}
    (hlam : lam = rkhsCosineAlignment f₀ (rkhsPrefDir H xGrid a) * ‖f₀‖ /
      ‖rkhsPrefDir H xGrid a‖)
    {σ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    (hsel : ∀ ω, IsLiftedGPSelection k σ μ (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (ucbBetaParam k σ R δ n
        (alignedRadiusBound B₀ (rkhsCosineAlignment f₀ (rkhsPrefDir H xGrid a)))))
      (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) *
          ucbBetaParam k σ R δ T
            (alignedRadiusBound B₀ (rkhsCosineAlignment f₀ (rkhsPrefDir H xGrid a))) *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))} := by
  rw [← inner_div_norm_sq_eq_rkhsCosineAlignment] at hlam
  exact lifted_gp_ucb_regret_aligned_orthProj hker hk_cont hk₁ hf hx_meas hy hε_meas hsubG hδ hf₀
    xGrid a hlam hσ hR hsel

omit hf hx_meas hy hε_meas hsubG hδ in
/-- High-probability Lifted-GP-UCB regret bound in the `1 ≤ σ` regime, dropping `|σ|⁻¹` via
`unscaledBetaParam`. -/
theorem lifted_gp_ucb_regret_of_one_le_sigma (hf : ∀ z, f z = μ z + f₀ z) (xGrid : G → X)
    (a : G → ℝ) (lam : ℝ) {B σ : ℝ} (hB : ‖residualElement f₀ (rkhsLift H xGrid a lam)‖ ≤ B)
    (hσ : 1 ≤ σ) (hR : 0 ≤ R) {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ}
    (hx_meas : ∀ n, Measurable[ℱ n] (x n)) (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω)
    (hε_meas : ∀ n, Measurable[ℱ (n + 1)] (ε n))
    (hsubG : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hsel : ∀ ω, IsLiftedGPSelection k σ μ (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (unscaledBetaParam k σ R δ n B)) (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) * unscaledBetaParam k σ R δ T B *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))} := by
  let τ : H := rkhsLift H xGrid a lam
  let fRes : H := residualElement f₀ τ
  let yRes : ℕ → Ω → ℝ := fun n ω ↦ y n ω - μ (x n ω) - τ (x n ω)
  have hyRes : ∀ n ω, yRes n ω = fRes (x n ω) + ε n ω := fun n ω ↦ by
    simp only [yRes, fRes, hy n ω, hf (x n ω), residualElement_apply]; ring
  have hB_nn : 0 ≤ B := (norm_nonneg fRes).trans hB
  have hσ_ne : σ ≠ 0 := (zero_lt_one.trans_le hσ).ne'
  have hk := posSemidef_of_rkhs_kernel hker
  refine (rkhs_ucb_confidence_bound_of_one_le_sigma hker hk_cont hk₁ hB hR hx_meas hyRes
    hε_meas hsubG hδ hσ).trans (measureReal_mono_subset fun ω hω T xStar ↦ ?_)
  let _ : Nonempty X := ⟨xStar⟩
  have hβ_mono : Monotone fun t ↦ unscaledBetaParam k σ R δ t B := fun t₁ t₂ ht ↦ by
    change unscaledBetaParam k σ R δ t₁ B ≤ unscaledBetaParam k σ R δ t₂ B
    rw [unscaledBetaParam_def, unscaledBetaParam_def]
    have hγ := gpMaxInfoGain_mono hk hσ_ne hk₁ ht
    have hsq := Real.sqrt_le_sqrt (by linarith :
      2 * (gpMaxInfoGain k σ t₁ + 1 + Real.log (1 / δ)) ≤
        2 * (gpMaxInfoGain k σ t₂ + 1 + Real.log (1 / δ)))
    have hbase : B + R * Real.sqrt (2 * (gpMaxInfoGain k σ t₁ + 1 + Real.log (1 / δ))) ≤
        B + R * Real.sqrt (2 * (gpMaxInfoGain k σ t₂ + 1 + Real.log (1 / δ))) := by
      linarith [mul_le_mul_of_nonneg_left hsq hR]
    exact pow_le_pow_left₀ (by positivity) hbase 2
  have hconf_ω : ∀ (t : ℕ) (z : X),
      |fRes z - gpPostMean k σ (fun i : Fin t ↦ x i ω)
          (residualLabels (y · ω) μ τ (x · ω) t) z| ≤
        Real.sqrt (unscaledBetaParam k σ R δ t B) * gpPostStd k σ (fun i : Fin t ↦ x i ω) z := by
    intro t z
    have hlbl : (fun i : Fin t ↦ yRes i ω) = residualLabels (y · ω) μ τ (x · ω) t := by
      ext i; simp [yRes, residualLabels_apply]
    have ht := hω t z; rw [hlbl] at ht; rw [sqrt_unscaledBetaParam k σ hR δ t hB_nn]; exact ht
  exact cumRegret_le_sqrt_eight_div_log_of_mono hk hσ_ne hk₁
    (fun z ↦ by rw [hf z, residualElement_apply]; ring)
    (fun t ↦ by rw [unscaledBetaParam_def]; exact sq_nonneg _) hβ_mono (hsel ω) hconf_ω xStar T

omit B₀ in
/-- Small-noise specialization (`0 < σ` and `σ ≤ 1 / Real.sqrt (Real.exp 1 - 1)`, where
`1 ≤ Real.log (1 + σ⁻¹ ^ 2)`) dropping the `Real.log (1 + σ⁻¹ ^ 2)` denominator. -/
theorem lifted_gp_ucb_regret_of_sigma_le (xGrid : G → X) (a : G → ℝ) (lam : ℝ) {B σ : ℝ}
    (hB : ‖residualElement f₀ (rkhsLift H xGrid a lam)‖ ≤ B) (hσ : 0 < σ)
    (hσ_le : σ ≤ 1 / Real.sqrt (Real.exp 1 - 1)) (hR : 0 ≤ R)
    (hsel : ∀ ω, IsLiftedGPSelection k σ μ (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (ucbBetaParam k σ R δ n B)) (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) * ucbBetaParam k σ R δ T B * gpMaxInfoGain k σ T)} := by
  have hk := posSemidef_of_rkhs_kernel hker
  have hlog : 1 ≤ Real.log (1 + σ⁻¹ ^ 2) := (one_le_log_one_add_inv_sq_iff hσ).mpr hσ_le
  refine (lifted_gp_ucb_regret_of_residual_norm_le hker hk_cont hk₁ hf xGrid a lam hB hσ hR
    hx_meas hy hε_meas hsubG hδ hsel).trans (measureReal_mono_subset fun _ hω T xStar ↦ ?_)
  refine (hω T xStar).2.trans (Real.sqrt_le_sqrt (div_le_self ?_ hlog))
  exact mul_nonneg (mul_nonneg (by positivity) (ucbBetaParam_nonneg k σ R δ T B))
    (gpMaxInfoGain_nonneg hk hσ.ne' hk₁ T)

end GeneralMean

end FiltratedRegret

/-- Independent-noise (`iIndepFun`) specialization of `lifted_gp_ucb_regret_of_residual_norm_le`
with respect to `noiseFiltration`. -/
theorem lifted_gp_ucb_regret_of_iIndepFun (hker : ∀ u v : X, RKHS.kernel H u v 1 = k u v)
    (hk_cont : Continuous (Function.uncurry k)) (hk₁ : ∀ z, k z z ≤ 1) {f μ : X → ℝ} {f₀ : H}
    (hf : ∀ z, f z = μ z + f₀ z) (xGrid : G → X) (a : G → ℝ) (lam : ℝ) {B σ R : ℝ}
    (hB : ‖residualElement f₀ (rkhsLift H xGrid a lam)‖ ≤ B) (hσ : 0 < σ) (hR : 0 ≤ R)
    {x : ℕ → Ω → X} {ε y : ℕ → Ω → ℝ} (hε : ∀ n, Measurable (ε n))
    (hx_meas : ∀ n, Measurable[noiseFiltration ε hε n] (x n))
    (hy : ∀ n ω, y n ω = f (x n ω) + ε n ω) (hindep : iIndepFun ε P)
    (hsubG : ∀ n, HasSubgaussianMGF (ε n) (R ^ 2).toNNReal P)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hsel : ∀ ω, IsLiftedGPSelection k σ μ (rkhsLift H xGrid a lam)
      (fun n ↦ Real.sqrt (ucbBetaParam k σ R δ n B)) (x · ω) (y · ω)) :
    1 - δ ≤ P.real {ω | ∀ (T : ℕ) (xStar : X),
      cumRegret f xStar (x · ω) T ≤
        2 * Real.sqrt (ucbBetaParam k σ R δ T B) *
          ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i ω) (x t ω) ∧
      cumRegret f xStar (x · ω) T ≤
        Real.sqrt (8 * (T : ℝ) * ucbBetaParam k σ R δ T B *
          gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))} :=
  lifted_gp_ucb_regret_of_residual_norm_le hker hk_cont hk₁ hf xGrid a lam hB hσ hR hx_meas hy
    (measurable_noiseFiltration_succ ε hε) (hasCondSubgaussianMGF_noiseFiltration hε hindep hsubG)
    hδ hsel

end LiftedRegret

/-! ### 5. Analytical comparison of Lifted-GP-UCB against standard GP-UCB -/

section Comparison

variable {X : Type*} (k : X → X → ℝ) (σ R δ : ℝ) (T : ℕ)

/-- Radius-parameterized Lifted-GP-UCB regret upper-bound functional
$\sqrt{8 T \beta_T(B) \gamma_T / \log(1 + \sigma^{-2})}$. -/
noncomputable def liftedRegretBound (B : ℝ) : ℝ :=
  Real.sqrt (8 * (T : ℝ) * ucbBetaParam k σ R δ T B *
    gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))

/-- Definitional expansion of `liftedRegretBound`. -/
theorem liftedRegretBound_def (B : ℝ) :
    liftedRegretBound k σ R δ T B =
      Real.sqrt (8 * (T : ℝ) * ucbBetaParam k σ R δ T B *
        gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) := by rfl

/-- At horizon `T = 0`, `liftedRegretBound` vanishes. -/
@[simp, grind =]
theorem liftedRegretBound_zero_horizon (B : ℝ) :
    liftedRegretBound k σ R δ 0 B = 0 := by simp [liftedRegretBound]

/-- Product factorization of `liftedRegretBound` into confidence multiplier times width bound. -/
theorem liftedRegretBound_eq_two_mul_sqrt (B : ℝ) :
    liftedRegretBound k σ R δ T B =
      2 * Real.sqrt (ucbBetaParam k σ R δ T B) *
        Real.sqrt (2 * (T : ℝ) * gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) := by
  rw [liftedRegretBound_def, two_mul_sqrt_mul_sqrt_eq (ucbBetaParam_nonneg k σ R δ T B)]
  congr 1; ring

/-- Zero-lift reduction (`lam = 0`) of the conservative regret bound recovers standard GP-UCB at
radius `B₀`. -/
theorem liftedRegretBound_conservativeRadius_zero_lam {H : Type*} [NormedAddCommGroup H]
    (B₀ : ℝ) (g : H) :
    liftedRegretBound k σ R δ T (conservativeRadius B₀ 0 g) = liftedRegretBound k σ R δ T B₀ := by
  simp

/-- Zero-alignment reduction (`c = 0`) of the aligned regret bound recovers standard GP-UCB at
radius `B₀`. -/
theorem liftedRegretBound_alignedRadiusBound_zero (B₀ : ℝ) :
    liftedRegretBound k σ R δ T (alignedRadiusBound B₀ 0) = liftedRegretBound k σ R δ T B₀ := by
  simp

/-- Zero-lift reduction (`lam = 0`) of the in-region regret bound when `‖f₀‖ = B₀`. -/
theorem liftedRegretBound_inRegionRadius_zero_lam {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    {f₀ : H} {B₀ : ℝ} (hf₀ : ‖f₀‖ = B₀) (xGrid : G → X) (a : G → ℝ) :
    liftedRegretBound k σ R δ T (inRegionRadius f₀ (rkhsLift H xGrid a 0)) =
      liftedRegretBound k σ R δ T B₀ := by
  simp [hf₀]

/-- Strict contraction of the aligned regret upper bound below standard GP-UCB whenever `0 < B₀`,
`0 < |c|`, `|c| ≤ 1`, `0 ≤ R`, `δ ∈ Set.Ioo 0 1`, `0 < T`, `σ ≠ 0`, and
`0 < gpMaxInfoGain k σ T`. -/
theorem liftedRegretBound_alignedRadiusBound_lt {σ R δ : ℝ} (hσ : σ ≠ 0) (hR : 0 ≤ R)
    (hδ : δ ∈ Set.Ioo 0 1) {T : ℕ} (hT : 0 < T) {B₀ c : ℝ} (hB₀ : 0 < B₀) (hc_pos : 0 < |c|)
    (hc_le : |c| ≤ 1) (hγ : 0 < gpMaxInfoGain k σ T) :
    liftedRegretBound k σ R δ T (alignedRadiusBound B₀ c) < liftedRegretBound k σ R δ T B₀ := by
  rw [liftedRegretBound_def, liftedRegretBound_def]
  have hlog_δ : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hG_pos : 0 < 2 * (gpMaxInfoGain k σ T + 1 + Real.log (1 / δ)) := by linarith
  have hlt_rad : alignedRadiusBound B₀ c < B₀ := alignedRadiusBound_lt hB₀ hc_pos hc_le
  have hnn_rad : 0 ≤ alignedRadiusBound B₀ c := alignedRadiusBound_nonneg hB₀.le c
  have hβ_lt : ucbBetaParam k σ R δ T (alignedRadiusBound B₀ c) < ucbBetaParam k σ R δ T B₀ := by
    rw [ucbBetaParam_def, ucbBetaParam_def]
    have hterm_nn :
        0 ≤ |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ T + 1 + Real.log (1 / δ))) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg σ)) hR) (Real.sqrt_pos.mpr hG_pos).le
    exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  have hlog_pos : 0 < Real.log (1 + σ⁻¹ ^ 2) :=
    Real.log_pos (by linarith [sq_pos_of_ne_zero (inv_ne_zero hσ)])
  have h8T_pos : 0 < 8 * (T : ℝ) := by positivity
  have hnum_lt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hβ_lt h8T_pos) hγ
  have hlhs_nn := div_nonneg (mul_nonneg (mul_nonneg h8T_pos.le
    (ucbBetaParam_nonneg k σ R δ T (alignedRadiusBound B₀ c))) hγ.le) hlog_pos.le
  exact Real.sqrt_lt_sqrt hlhs_nn (div_lt_div_of_pos_right hnum_lt hlog_pos)

/-- Strict contraction of the aligned regret upper bound below standard GP-UCB under `0 < c`,
`c ≤ 1`, and `δ ∈ Set.Ioo 0 1`. -/
theorem liftedRegretBound_alignedRadiusBound_lt_of_pos {σ R δ : ℝ} (hσ : σ ≠ 0) (hR : 0 ≤ R)
    (hδ : δ ∈ Set.Ioo 0 1) {T : ℕ} (hT : 0 < T) {B₀ c : ℝ} (hB₀ : 0 < B₀) (hc_pos : 0 < c)
    (hc_le : c ≤ 1) (hγ : 0 < gpMaxInfoGain k σ T) :
    liftedRegretBound k σ R δ T (alignedRadiusBound B₀ c) < liftedRegretBound k σ R δ T B₀ :=
  liftedRegretBound_alignedRadiusBound_lt k hσ hR hδ hT hB₀
    (hc_pos.trans_le (le_abs_self c)) (by rwa [abs_of_pos hc_pos]) hγ

section ConservativeOverhead

variable {H : Type*} [NormedAddCommGroup H] {R : ℝ} (hR : 0 ≤ R) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
  (lam : ℝ) (g : H)
include hR hB₀

/-- Exact linear additive shift of `Real.sqrt (ucbBetaParam ...)` under `conservativeRadius`. -/
theorem sqrt_ucbBetaParam_conservativeRadius :
    Real.sqrt (ucbBetaParam k σ R δ T (conservativeRadius B₀ lam g)) =
      Real.sqrt (ucbBetaParam k σ R δ T B₀) + |lam| * ‖g‖ := by
  have hB_out : 0 ≤ conservativeRadius B₀ lam g := hB₀.trans (le_conservativeRadius B₀ lam g)
  rw [sqrt_ucbBetaParam k σ hR δ T hB_out, sqrt_ucbBetaParam k σ hR δ T hB₀,
    conservativeRadius_def]; ring

/-- Exact additive decomposition of the misaligned conservative regret upper bound into the
standard GP-UCB bound plus lift overhead. -/
theorem liftedRegretBound_conservativeRadius_eq :
    liftedRegretBound k σ R δ T (conservativeRadius B₀ lam g) =
      liftedRegretBound k σ R δ T B₀ +
        2 * |lam| * ‖g‖ *
          Real.sqrt (2 * (T : ℝ) * gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) := by
  rw [liftedRegretBound_eq_two_mul_sqrt, liftedRegretBound_eq_two_mul_sqrt,
    sqrt_ucbBetaParam_conservativeRadius k σ δ T hR hB₀ lam g]; ring

/-- The worst-case misaligned regret bound exceeds standard GP-UCB by at most
`2 * |lam| * ‖g‖ * Real.sqrt (2 * T * gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2))`. -/
theorem liftedRegretBound_conservativeRadius_sub_le :
    liftedRegretBound k σ R δ T (conservativeRadius B₀ lam g) - liftedRegretBound k σ R δ T B₀ ≤
      2 * |lam| * ‖g‖ *
        Real.sqrt (2 * (T : ℝ) * gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) := by
  rw [liftedRegretBound_conservativeRadius_eq k σ δ T hR hB₀ lam g]; linarith

end ConservativeOverhead

end Comparison

end Papers.arxiv_2605_17976
