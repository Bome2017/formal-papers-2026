module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.TargetEntropyAndObjective
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Reparameterization and Uniform Actor Gradient Bound (Lemma 10)

Formalization of the diagonal-Gaussian reparameterization (`CFC.sqrt (diagCov σ) = diagonal σ`),
differentiability of the reverse-KL actor objective `actorObjective`, and Lemma 10 for
*An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* `cfc_sqrt_diagCov` and `integral_multivariateGaussian_diagCov`: reparameterization of
  $\mathcal{N}(m, \Sigma)$ via $m + \Sigma^{1/2} Z$ with $Z \sim \mathcal{N}(0, I_M)$.
* `differentiable_actorObjective_gibbsKernel` and `norm_gradient_actorObjective_gibbsKernel_le`:
  differentiability and uniform gradient bound
  $\|\nabla_w J(\mu, w, \mathrm{gibbsKernel}(g))\|_2 \le
  (2\sqrt{M} + \sqrt{2/\pi} \|g\|_{B_b} \sum_{i=1}^M \sigma_i^{-1}) \mu(S)$.
* `actorGradBound`, `norm_gradient_actorObjective_mirrorTarget_le`, and
  `norm_gradient_actorObjective_gibbsTarget_le`:
  explicit uniform gradient bound for both `mirrorTarget` and `gibbsTarget` across all $n \in
  \mathbb{N}$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Appendix E (`\label{lem:uniform_actor_gradient_bound}`,
    Eq. (2512)–(2655)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Topology

/-! ### Diagonal covariance square root and Gaussian reparameterization -/

/-- For nonnegative $\sigma_i \ge 0$, the functional-calculus matrix square root of `diagCov σ`
is `Matrix.diagonal σ`. -/
theorem cfc_sqrt_diagCov {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    CFC.sqrt (diagCov σ) = Matrix.diagonal σ := by
  have h1 : (0 : Matrix (Fin M) (Fin M) ℝ) ≤ diagCov σ :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_diagCov σ)
  have h2 : (0 : Matrix (Fin M) (Fin M) ℝ) ≤ Matrix.diagonal σ :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_diagonal_iff.mpr hσ)
  rw [CFC.sqrt_eq_iff (diagCov σ) (Matrix.diagonal σ) h1 h2, Matrix.diagonal_mul_diagonal,
    diagCov_def]
  congr 1; ext i; ring

/-- Reparameterization of $\mathcal{N}(m, \mathrm{diag}(\sigma^2))$ by standard normal
$Z \sim \mathcal{N}(0, I_M)$. -/
theorem integral_multivariateGaussian_diagCov {M : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : EuclideanSpace ℝ (Fin M)) {σ : Fin M → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    {f : EuclideanSpace ℝ (Fin M) → F}
    (hf : AEStronglyMeasurable f (multivariateGaussian m (diagCov σ))) :
    ∫ u, f u ∂multivariateGaussian m (diagCov σ) =
      ∫ z, f (m + Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal σ) z)
        ∂stdGaussian (EuclideanSpace ℝ (Fin M)) := by
  let φ : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
    fun z ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal σ) z
  have hmap : multivariateGaussian m (diagCov σ) =
      (stdGaussian (EuclideanSpace ℝ (Fin M))).map φ := by
    rw [multivariateGaussian, cfc_sqrt_diagCov hσ]
  have hφ_meas : Measurable φ :=
    (continuous_const.add
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal σ)).continuous).measurable
  rw [hmap]
  rw [hmap] at hf
  exact integral_map hφ_meas.aemeasurable hf

/-! ### Gaussian density and first-moment helpers -/

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      rw [integral_add (hf j (Finset.mem_insert_self j s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
      rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma inv_diagCov {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) :
    (diagCov σ)⁻¹ = Matrix.diagonal fun i : Fin M ↦ ((σ i) ^ 2)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagCov_def, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i : Fin M ↦ (σ i) ^ 2 * ((σ i) ^ 2)⁻¹) = fun _ ↦ (1 : ℝ) := by
    ext i; exact mul_inv_cancel₀ (pow_ne_zero 2 (hσ i).ne')
  rw [hdiag, Matrix.diagonal_one]

private lemma inner_inv_diagCov {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    (v : EuclideanSpace ℝ (Fin M)) :
    ⟪v, (diagCov σ)⁻¹.toEuclideanLin v⟫ = ∑ i : Fin M, (v.ofLp i) ^ 2 / (σ i) ^ 2 := by
  rw [inv_diagCov hσ, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma multivariateGaussianPDFReal_diagCov {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    (m u : EuclideanSpace ℝ (Fin M)) :
    multivariateGaussianPDFReal m (diagCov σ) u =
      ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin M, (u.ofLp i - m.ofLp i) ^ 2 / (σ i) ^ 2) := by
  have hdet_pos : 0 < (diagCov σ).det := (posDef_diagCov hσ).det_pos
  rw [multivariateGaussianPDFReal_def, Fintype.card_fin]
  dsimp only
  have hpow1 : (2 * Real.pi) ^ (-(M : ℝ) / 2) = ((2 * Real.pi) ^ ((M : ℝ) / 2))⁻¹ := by
    rw [show -(M : ℝ) / 2 = -((M : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
  have hpow2 : (diagCov σ).det ^ (-(1 : ℝ) / 2) = (√(diagCov σ).det)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hdet_pos.le,
      ← Real.sqrt_eq_rpow]
  rw [hpow1, hpow2, ← mul_inv, inner_inv_diagCov hσ]
  congr 2
  have hsum : ∑ i : Fin M, ((u - m).ofLp i) ^ 2 / (σ i) ^ 2 =
      ∑ i : Fin M, (u.ofLp i - m.ofLp i) ^ 2 / (σ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum]
  ring

private lemma integrable_abs_sub_multivariateGaussian {M : ℕ} (m : EuclideanSpace ℝ (Fin M))
    (σ : Fin M → ℝ) (i : Fin M) :
    Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ |u.ofLp i - m.ofLp i|)
      (multivariateGaussian m (diagCov σ)) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin M)) := PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i
  exact ((IsGaussian.integrable_dual (multivariateGaussian m (diagCov σ)) L).sub
    (integrable_const (m.ofLp i))).norm

private lemma integral_abs_sub_multivariateGaussian {M : ℕ} (m : EuclideanSpace ℝ (Fin M))
    {σ : Fin M → ℝ} (hσ : ∀ j, 0 < σ j) (i : Fin M) :
    ∫ u, |u.ofLp i - m.ofLp i| ∂multivariateGaussian m (diagCov σ) =
      √(2 / Real.pi) * σ i := by
  have hcont : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin M) ↦ |u.ofLp i - m.ofLp i|)
      (multivariateGaussian m (diagCov σ)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).sub continuous_const).abs
      |>.aestronglyMeasurable
  rw [integral_multivariateGaussian_diagCov m (fun j ↦ (hσ j).le) hcont]
  have hsimp : (fun z : EuclideanSpace ℝ (Fin M) ↦
      |(m + Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal σ) z).ofLp i - m.ofLp i|) =
      fun z ↦ σ i * |z.ofLp i| := by
    ext z
    rw [PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, add_sub_cancel_left, abs_mul, abs_of_pos (hσ i)]
  rw [hsimp, integral_const_mul]
  have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin M) ↦ z.ofLp i)
      (stdGaussian (EuclideanSpace ℝ (Fin M))) (gaussianReal 0 1) := by
    rw [← multivariateGaussian_zero_one]
    simpa using measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin M)))
      (Matrix.PosSemidef.one) (i := i)
  have h1d : ∫ z : EuclideanSpace ℝ (Fin M), |z.ofLp i|
        ∂stdGaussian (EuclideanSpace ℝ (Fin M)) =
      ∫ y : ℝ, |y| ∂gaussianReal 0 1 := by
    have him := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin M)))
      hmp.measurable.aemeasurable continuous_abs.aestronglyMeasurable
    rw [hmp.map_eq] at him
    exact him.symm
  rw [h1d, TauCeti.Probability.integral_abs_gaussianReal]
  norm_num; ring

private lemma continuous_finset_sum_fun {α ι F : Type*} [TopologicalSpace α]
    [TopologicalSpace F] [AddCommMonoid F] [ContinuousAdd F]
    (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 1: Differentiation and gradient bound for the log-cosh term -/

private def actorFeatureCLM {S : Type*} {M d : ℕ} (x : S → Matrix (Fin d) (Fin M) ℝ) (s : S) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  (Matrix.toEuclideanLin (x s)ᵀ).toContinuousLinearMap

private def actorLogCoshTerm {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (μ : Measure S) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s, ∫ u, 2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
    ∂(actorGaussianKernel x hx σ w s) ∂μ

private def logCoshFDerivIntegrand {S : Type*} {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (σ : Fin M → ℝ) (s : S)
    (w' : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (2 : ℝ) • ∑ i : Fin M,
    Real.tanh ((actorMean x w' s).ofLp i + σ i * z.ofLp i) •
      ((PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
        EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).comp (actorFeatureCLM x s))

private lemma continuous_logCoshFDerivIntegrand {S : Type*} {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (σ : Fin M → ℝ) (s : S) (w' : EuclideanSpace ℝ (Fin d)) :
    Continuous (logCoshFDerivIntegrand x σ s w') := by
  unfold logCoshFDerivIntegrand
  exact Continuous.const_smul
    (continuous_finset_sum_fun (α := EuclideanSpace ℝ (Fin M))
      (F := EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (Finset.univ : Finset (Fin M)) fun i _ ↦
      (Real.continuous_tanh.comp (continuous_const.add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i)))).smul
        continuous_const) (2 : ℝ)

private lemma norm_logCoshFDerivIntegrand_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    (σ : Fin M → ℝ) (s : S) (w' : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin M)) :
    ‖logCoshFDerivIntegrand x σ s w' z‖ ≤ 2 * √(M : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let tVec : EuclideanSpace ℝ (Fin M) :=
    WithLp.toLp 2 fun i : Fin M ↦ Real.tanh ((actorMean x w' s).ofLp i + σ i * z.ofLp i)
  have ht_norm : ‖tVec‖ ≤ √(M : ℝ) := by
    have hsq : ‖tVec‖ ^ 2 ≤ (M : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin M, (tVec.ofLp i) ^ 2
          ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h1 := (Real.abs_tanh_lt_one ((actorMean x w' s).ofLp i + σ i * z.ofLp i)).le
            simpa [tVec, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (M : ℝ) := by simp
    calc ‖tVec‖ = √(‖tVec‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(M : ℝ) := Real.sqrt_le_sqrt hsq
  have heval : logCoshFDerivIntegrand x σ s w' z v = 2 * ⟪tVec, actorFeatureCLM x s v⟫ := by
    simp only [logCoshFDerivIntegrand, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, tVec]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  rw [heval, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  have hAs : ‖actorFeatureCLM x s v‖ ≤ ‖v‖ := by
    calc ‖actorFeatureCLM x s v‖
        ≤ ‖actorFeatureCLM x s‖ * ‖v‖ := (actorFeatureCLM x s).le_opNorm v
      _ ≤ 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((isBoundedFeatureMap_iff.mp hx).2 s) (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  calc 2 * |⟪tVec, actorFeatureCLM x s v⟫|
      ≤ 2 * (‖tVec‖ * ‖actorFeatureCLM x s v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
    _ ≤ 2 * (√(M : ℝ) * ‖v‖) := by gcongr
    _ = 2 * √(M : ℝ) * ‖v‖ := by ring

private lemma hasFDerivAt_actorLogCoshTerm_state {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (s : S) (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun w' ↦ ∫ u, 2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
        ∂(actorGaussianKernel x (isBoundedFeatureMap_iff.mp hx).1 σ w' s))
      (∫ z, logCoshFDerivIntegrand x σ s w z ∂stdGaussian (EuclideanSpace ℝ (Fin M))) w ∧
      ‖∫ z, logCoshFDerivIntegrand x σ s w z ∂stdGaussian (EuclideanSpace ℝ (Fin M))‖ ≤
        2 * √(M : ℝ) := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M) → ℝ := fun w' z ↦
    2 * ∑ i : Fin M, Real.log (Real.cosh ((actorMean x w' s).ofLp i + σ i * z.ofLp i))
  have hrep : ∀ w',
      (∫ u, 2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
          ∂(actorGaussianKernel x hx_meas σ w' s)) =
        ∫ z, F w' z ∂stdGaussian (EuclideanSpace ℝ (Fin M)) := by
    intro w'
    rw [actorGaussianKernel_apply]
    have hae : AEStronglyMeasurable
        (fun u : EuclideanSpace ℝ (Fin M) ↦ 2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)))
        (multivariateGaussian (actorMean x w' s) (diagCov σ)) :=
      (Continuous.const_mul (continuous_finset_sum_fun Finset.univ fun i _ ↦
        (Real.continuous_cosh.comp (PiLp.continuous_apply 2 _ i)).log fun u ↦
          (Real.cosh_pos _).ne') 2).aestronglyMeasurable
    rw [integral_multivariateGaussian_diagCov (actorMean x w' s) (fun i ↦ (hσ i).le) hae]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [F]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  have hF_meas : ∀ w', AEStronglyMeasurable (F w') (stdGaussian (EuclideanSpace ℝ (Fin M))) := by
    intro w'
    have hcont : Continuous (F w') := Continuous.const_mul
      (continuous_finset_sum_fun Finset.univ fun i _ ↦
        (Real.continuous_cosh.comp (continuous_const.add
          (continuous_const.mul (PiLp.continuous_apply 2 _ i)))).log fun z ↦
          (Real.cosh_pos _).ne') 2
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F w) (stdGaussian (EuclideanSpace ℝ (Fin M))) := by
    have hL1 : ∀ i : Fin M,
        Integrable (fun z : EuclideanSpace ℝ (Fin M) ↦ |z.ofLp i|)
          (stdGaussian (EuclideanSpace ℝ (Fin M))) := fun i ↦
      (IsGaussian.integrable_dual (stdGaussian (EuclideanSpace ℝ (Fin M)))
        (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i)).norm
    have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, (|(actorMean x w s).ofLp i| + σ i * |z.ofLp i|))
        (stdGaussian (EuclideanSpace ℝ (Fin M))) :=
      (integrable_finset_sum_fun Finset.univ fun i _ ↦
        (integrable_const _).add ((hL1 i).const_mul (σ i))).const_mul 2
    refine hdom.mono' (hF_meas w) (Eventually.of_forall fun z ↦ ?_)
    have hnn : 0 ≤ F w z := mul_nonneg zero_le_two
      (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (Real.one_le_cosh _))
    rw [Real.norm_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
    have hcosh : Real.cosh ((actorMean x w s).ofLp i + σ i * z.ofLp i) ≤
        Real.exp (|(actorMean x w s).ofLp i| + σ i * |z.ofLp i|) := by
      have habs : |(actorMean x w s).ofLp i + σ i * z.ofLp i| ≤
          |(actorMean x w s).ofLp i| + σ i * |z.ofLp i| := by
        simpa [abs_mul, abs_of_pos (hσ i)] using
          abs_add_le ((actorMean x w s).ofLp i) (σ i * z.ofLp i)
      rw [Real.cosh_eq]
      have h1 := Real.exp_le_exp.mpr ((le_abs_self _).trans habs)
      have h2 := Real.exp_le_exp.mpr ((neg_le_abs _).trans habs)
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.cosh_pos _) hcosh
  have hdiff : ∀ z w', HasFDerivAt (fun u ↦ F u z) (logCoshFDerivIntegrand x σ s w' z) w' := by
    intro z w'
    have hterm : ∀ i : Fin M,
        HasFDerivAt
          (fun u ↦ Real.log (Real.cosh ((actorMean x u s).ofLp i + σ i * z.ofLp i)))
          (Real.tanh ((actorMean x w' s).ofLp i + σ i * z.ofLp i) •
            ((PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
              EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).comp (actorFeatureCLM x s))) w' := by
      intro i
      let Li : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
          EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).comp (actorFeatureCLM x s)
      have hlin : HasFDerivAt (fun u ↦ (actorMean x u s).ofLp i + σ i * z.ofLp i) Li w' := by
        have hcomp : (fun u ↦ (actorMean x u s).ofLp i + σ i * z.ofLp i) =
            fun u ↦ Li u + σ i * z.ofLp i := by
          ext u; simp [Li, actorFeatureCLM, actorMean_def]
        rw [hcomp]
        exact Li.hasFDerivAt.add_const _
      exact (Real.hasDerivAt_log_cosh _).comp_hasFDerivAt w' hlin
    exact (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul 2
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := univ) (μ := stdGaussian (EuclideanSpace ℝ (Fin M))) univ_mem
    (Eventually.of_forall hF_meas) hF_int
    (continuous_logCoshFDerivIntegrand x σ s w).aestronglyMeasurable
    (Eventually.of_forall fun z w' _ ↦ norm_logCoshFDerivIntegrand_le hx σ s w' z)
    (integrable_const (2 * √(M : ℝ)))
    (Eventually.of_forall fun z w' _ ↦ hdiff z w')
  have heq_fun : (fun w' ↦ ∫ u, 2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
      ∂(actorGaussianKernel x hx_meas σ w' s)) =
      fun w' ↦ ∫ z, F w' z ∂stdGaussian (EuclideanSpace ℝ (Fin M)) := funext hrep
  rw [heq_fun]
  refine ⟨hfderiv, ?_⟩
  have hle := norm_integral_le_of_norm_le_const (μ := stdGaussian (EuclideanSpace ℝ (Fin M)))
    (C := 2 * √(M : ℝ)) (Eventually.of_forall fun z ↦ norm_logCoshFDerivIntegrand_le hx σ s w z)
  simpa [probReal_univ, mul_one] using hle

private lemma measurable_actorLogCoshTerm_state {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : Measurable x)
    {σ : Fin M → ℝ} (w : EuclideanSpace ℝ (Fin d)) :
    Measurable fun s ↦ ∫ u, 2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
      ∂(actorGaussianKernel x hx σ w s) := by
  have hsm : StronglyMeasurable fun su : S × EuclideanSpace ℝ (Fin M) ↦
      2 * ∑ i : Fin M, Real.log (Real.cosh (su.2.ofLp i)) :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      Real.measurable_log.comp (Real.continuous_cosh.measurable.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp
          measurable_snd))).const_mul 2).stronglyMeasurable
  exact hsm.integral_kernel_prod_right'.measurable

private lemma integrable_actorLogCoshTerm_state {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ]
    (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun s ↦ ∫ u, 2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
      ∂(actorGaussianKernel x (isBoundedFeatureMap_iff.mp hx).1 σ w s)) μ := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  set c₀ :=
    |Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) + (M : ℝ) / 2|
  set B : ℝ := 2 * (√(M : ℝ) * ‖w‖ + √(2 / Real.pi) * ∑ i : Fin M, σ i) + 2 * c₀
  refine Integrable.of_bound (measurable_actorLogCoshTerm_state hx_meas w).aestronglyMeasurable B
    (Eventually.of_forall fun s ↦ ?_)
  have h1 : 0 ≤ ∫ u, 2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
      ∂(actorGaussianKernel x hx_meas σ w s) :=
    integral_nonneg fun u ↦ mul_nonneg zero_le_two
      (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (Real.one_le_cosh _))
  have hw_ball : w ∈ paramBall d ‖w‖ := Metric.mem_closedBall.mpr (by rw [dist_zero_right])
  have hlow := entropyLowerBound_le_actionEntropy_actorPolicy hx hσ hw_ball s
  rw [actionEntropy_actorPolicy_eq x hx_meas hσ w s, entropyLowerBound_def] at hlow
  have habs_c : Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) +
      (M : ℝ) / 2 ≤ c₀ := le_abs_self _
  rw [Real.norm_of_nonneg h1, integral_const_mul]
  linarith

private lemma hasFDerivAt_actorLogCoshTerm {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ]
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃ D₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      HasFDerivAt (actorLogCoshTerm x (isBoundedFeatureMap_iff.mp hx).1 σ μ) D₁ w ∧
        ‖D₁‖ ≤ 2 * √(M : ℝ) * μ.real univ := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  let uCoord : S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M) → Fin M → ℝ :=
    fun s w' z i ↦ (actorMean x w' s).ofLp i + σ i * z.ofLp i
  let grad₁ : S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun s w' ↦
    WithLp.toLp 2 fun j : Fin d ↦
      ∫ z, 2 * ∑ i : Fin M, Real.tanh (uCoord s w' z i) * x s j i
        ∂stdGaussian (EuclideanSpace ℝ (Fin M))
  let D₁s : EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun w' s ↦ innerSL ℝ (grad₁ s w')
  have hD₁s_eq : ∀ w' s, D₁s w' s =
      ∫ z, logCoshFDerivIntegrand x σ s w' z ∂stdGaussian (EuclideanSpace ℝ (Fin M)) := by
    intro w' s
    have hF'z_int : Integrable (logCoshFDerivIntegrand x σ s w')
        (stdGaussian (EuclideanSpace ℝ (Fin M))) :=
      Integrable.of_bound (continuous_logCoshFDerivIntegrand x σ s w').aestronglyMeasurable
        (2 * √(M : ℝ)) (Eventually.of_forall fun z ↦ norm_logCoshFDerivIntegrand_le hx σ s w' z)
    ext v
    have happ := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.apply ℝ ℝ v : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ) hF'z_int
    have happ_eval : (∫ z, logCoshFDerivIntegrand x σ s w' z
          ∂stdGaussian (EuclideanSpace ℝ (Fin M))) v =
        ∫ z, (ContinuousLinearMap.apply ℝ ℝ v) (logCoshFDerivIntegrand x σ s w' z)
          ∂stdGaussian (EuclideanSpace ℝ (Fin M)) := by
      rw [happ]; rfl
    change inner ℝ (grad₁ s w') v = (∫ z, logCoshFDerivIntegrand x σ s w' z
      ∂stdGaussian (EuclideanSpace ℝ (Fin M))) v
    rw [happ_eval]
    have hcoord_int : ∀ j : Fin d,
        Integrable (fun z ↦ 2 * ∑ i : Fin M, Real.tanh (uCoord s w' z i) * x s j i)
          (stdGaussian (EuclideanSpace ℝ (Fin M))) := by
      intro j
      refine Integrable.of_bound ?_ (2 * (M : ℝ) * ‖x s j‖) ?_
      · exact (Continuous.const_mul (continuous_finset_sum_fun Finset.univ fun i _ ↦
          (Real.continuous_tanh.comp (continuous_const.add
            (continuous_const.mul (PiLp.continuous_apply 2 _ i)))).mul continuous_const)
          2).aestronglyMeasurable
      · refine Eventually.of_forall fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        calc |∑ i : Fin M, Real.tanh (uCoord s w' z i) * x s j i|
            ≤ ∑ i : Fin M, |Real.tanh (uCoord s w' z i) * x s j i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin M, 1 * ‖x s j‖ := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (Real.abs_tanh_lt_one _).le
                (norm_le_pi_norm (x s j) i) (abs_nonneg _) zero_le_one
          _ = (M : ℝ) * ‖x s j‖ := by simp
    have hinner : inner ℝ (grad₁ s w') v =
        ∑ j : Fin d, (∫ z, 2 * ∑ i : Fin M, Real.tanh (uCoord s w' z i) * x s j i
          ∂stdGaussian (EuclideanSpace ℝ (Fin M))) * v.ofLp j := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [grad₁, mul_comm]
    rw [hinner]
    simp_rw [← integral_mul_const]
    rw [← integral_finset_sum_fun Finset.univ fun j _ ↦ (hcoord_int j).mul_const (v.ofLp j)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [logCoshFDerivIntegrand, actorFeatureCLM, ContinuousLinearMap.apply_apply,
      LinearMap.coe_toContinuousLinearMap', smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, Matrix.transpose_apply, dotProduct, uCoord, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hD₁s_meas : AEStronglyMeasurable (D₁s w) μ := by
    have hgrad_meas : Measurable fun s ↦ grad₁ s w := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
      have hcoord_meas : ∀ i : Fin M, Measurable fun sz : S × EuclideanSpace ℝ (Fin M) ↦
          uCoord sz.1 w sz.2 i := fun i ↦
        (((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp
          (measurable_actorMean hx_meas w)).comp measurable_fst).add
          (((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.const_mul (σ i)).comp
            measurable_snd)
      have hx_entry : ∀ i : Fin M, Measurable fun sz : S × EuclideanSpace ℝ (Fin M) ↦
          x sz.1 j i := fun i ↦
        ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hx_meas)).comp measurable_fst
      have hsm : StronglyMeasurable fun sz : S × EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.tanh (uCoord sz.1 w sz.2 i) * x sz.1 j i :=
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          (Real.continuous_tanh.measurable.comp (hcoord_meas i)).mul
            (hx_entry i)).const_mul 2).stronglyMeasurable
      exact hsm.integral_prod_right'.measurable
    exact ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable.comp hgrad_meas).aestronglyMeasurable
  have hstate_diff : ∀ s w',
      HasFDerivAt
        (fun u ↦ ∫ a, 2 * ∑ i : Fin M, Real.log (Real.cosh (a.ofLp i))
          ∂(actorGaussianKernel x hx_meas σ u s))
        (D₁s w' s) w' ∧ ‖D₁s w' s‖ ≤ 2 * √(M : ℝ) := by
    intro s w'
    rw [hD₁s_eq w' s]
    exact hasFDerivAt_actorLogCoshTerm_state hx hσ s w'
  refine ⟨∫ s, D₁s w s ∂μ, ?_, ?_⟩
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (μ := μ) univ_mem
      (Eventually.of_forall fun w' ↦
        (measurable_actorLogCoshTerm_state hx_meas w').aestronglyMeasurable)
      (integrable_actorLogCoshTerm_state hx hσ μ w)
      hD₁s_meas
      (Eventually.of_forall fun s w' _ ↦ (hstate_diff s w').2)
      (integrable_const (2 * √(M : ℝ)))
      (Eventually.of_forall fun s w' _ ↦ (hstate_diff s w').1)
  · exact norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun s ↦ (hstate_diff s w).2)

/-! ### Part 2: Differentiation and gradient bound for the bounded target potential term -/

private def actorPotentialTerm {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (μ : Measure S) (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s, ∫ u, g (s, vecTanh u) ∂(actorGaussianKernel x hx σ w s) ∂μ

private def potentialScoreIntegrand {S : Type*} {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (σ : Fin M → ℝ) (s : S)
    (w' : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i : Fin M, ((u.ofLp i - (actorMean x w' s).ofLp i) / (σ i) ^ 2) •
    ((PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
      EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).comp (actorFeatureCLM x s))

private def potentialFDerivIntegrand {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (σ : Fin M → ℝ)
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) (s : S)
    (w' : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (g (s, vecTanh u) * multivariateGaussianPDFReal (actorMean x w' s) (diagCov σ) u) •
    potentialScoreIntegrand x σ s w' u

private lemma integrable_coord_add_const_mul_gaussianPDFReal {M : ℕ} {σ : Fin M → ℝ}
    (hσ : ∀ j, 0 < σ j) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (i : Fin M) :
    Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
      (|u.ofLp i| + R₀) *
        multivariateGaussianPDFReal 0 (diagCov fun j ↦ √2 * σ j) u) volume := by
  let σ₂ : Fin M → ℝ := fun j ↦ √2 * σ j
  have hσ₂ : ∀ j, 0 < σ₂ j := fun j ↦ mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hσ j)
  let G : Measure (EuclideanSpace ℝ (Fin M)) := multivariateGaussian 0 (diagCov σ₂)
  let h : EuclideanSpace ℝ (Fin M) → ℝ := fun u ↦ |u.ofLp i| + R₀
  have hh_meas : Measurable h :=
    ((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).abs.add continuous_const).measurable
  have hhG : Integrable h G :=
    ((IsGaussian.integrable_dual G (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i)).norm).add
      (integrable_const R₀)
  have hG_eq : G = volume.withDensity (multivariateGaussianPDF 0 (diagCov σ₂)) :=
    multivariateGaussian_eq_withDensity (posDef_diagCov hσ₂) 0
  have hfin_G : (∫⁻ u, ENNReal.ofReal (h u) ∂G) < ⊤ := by
    have hlt := hhG.hasFiniteIntegral
    have heq : (fun u : EuclideanSpace ℝ (Fin M) ↦ ‖h u‖ₑ) = fun u ↦ ENNReal.ofReal (h u) := by
      ext u
      have hnn : 0 ≤ h u := add_nonneg (abs_nonneg _) hR₀
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    simpa [HasFiniteIntegral, heq] using hlt
  have hfin_vol : HasFiniteIntegral (fun u : EuclideanSpace ℝ (Fin M) ↦
      h u * multivariateGaussianPDFReal 0 (diagCov σ₂) u) volume := by
    change (∫⁻ u, ‖h u * multivariateGaussianPDFReal 0 (diagCov σ₂) u‖ₑ ∂volume) < ⊤
    have heq : (fun u : EuclideanSpace ℝ (Fin M) ↦
        ‖h u * multivariateGaussianPDFReal 0 (diagCov σ₂) u‖ₑ) =
        fun u ↦ (multivariateGaussianPDF 0 (diagCov σ₂) u) * ENNReal.ofReal (h u) := by
      ext u
      have hnn1 : 0 ≤ h u := add_nonneg (abs_nonneg _) hR₀
      have hnn2 : 0 ≤ multivariateGaussianPDFReal 0 (diagCov σ₂) u :=
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2), mul_comm,
        ENNReal.ofReal_mul hnn2, multivariateGaussianPDF_def]
    rw [heq]
    change (∫⁻ u, (multivariateGaussianPDF 0 (diagCov σ₂) * (ENNReal.ofReal ∘ h)) u ∂volume) < ⊤
    rw [← lintegral_withDensity_eq_lintegral_mul volume
      (measurable_multivariateGaussianPDF _ _) (ENNReal.measurable_ofReal.comp hh_meas), ← hG_eq]
    exact hfin_G
  exact ⟨(hh_meas.mul (measurable_multivariateGaussianPDFReal _ _)).aestronglyMeasurable,
    hfin_vol⟩

private lemma actorPotentialTerm_state_eq_integral_volume {S : Type*} [MeasurableSpace S]
    {M d : ℕ} (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    (∫ u, g (s, vecTanh u) ∂(actorGaussianKernel x hx σ w s)) =
      ∫ u, g (s, vecTanh u) * multivariateGaussianPDFReal (actorMean x w s) (diagCov σ) u
        ∂volume := by
  rw [actorGaussianKernel_apply, multivariateGaussian_eq_withDensity (posDef_diagCov hσ) _,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF _ _)
      (Eventually.of_forall fun u ↦ multivariateGaussianPDF_lt_top _ _ u)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]

private lemma hasFDerivAt_actorPotentialTerm_state {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (s : S) (w₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun w' ↦ ∫ u, g (s, vecTanh u)
        ∂(actorGaussianKernel x (isBoundedFeatureMap_iff.mp hx).1 σ w' s))
      (∫ u, potentialFDerivIntegrand x σ g s w₀ u ∂volume) w₀ ∧
      Integrable (potentialFDerivIntegrand x σ g s w₀) volume ∧
      ‖∫ u, potentialFDerivIntegrand x σ g s w₀ u ∂volume‖ ≤
        √(2 / Real.pi) * ‖g‖ * ∑ i : Fin M, (σ i)⁻¹ := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M) → ℝ := fun w' u ↦
    g (s, vecTanh u) * multivariateGaussianPDFReal (actorMean x w' s) (diagCov σ) u
  have hrep : ∀ w',
      (∫ u, g (s, vecTanh u) ∂(actorGaussianKernel x hx_meas σ w' s)) =
        ∫ u, F w' u ∂volume :=
    fun w' ↦ actorPotentialTerm_state_eq_integral_volume x hx_meas hσ g w' s
  let σ₂ : Fin M → ℝ := fun j ↦ √2 * σ j
  have hσ₂ : ∀ j, 0 < σ₂ j := fun j ↦ mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hσ j)
  set R₀ : ℝ := ‖w₀‖ + 1
  have hR₀ : 0 ≤ R₀ := by positivity
  set C_exp : ℝ := (√2) ^ M *
    Real.exp ((1 / 2 : ℝ) * R₀ ^ 2 * ∑ j : Fin M, ((σ j) ^ 2)⁻¹)
  have hC_exp_nn : 0 ≤ C_exp := by positivity
  let bound : EuclideanSpace ℝ (Fin M) → ℝ := fun u ↦
    ‖g‖ * C_exp * (∑ i : Fin M, ((|u.ofLp i| + R₀) / (σ i) ^ 2) *
      multivariateGaussianPDFReal 0 (diagCov σ₂) u)
  have hbound_int : Integrable bound volume := by
    refine (integrable_finset_sum_fun Finset.univ fun i _ ↦ ?_).const_mul (‖g‖ * C_exp)
    have hi := (integrable_coord_add_const_mul_gaussianPDFReal hσ hR₀ i).div_const ((σ i) ^ 2)
    refine hi.congr (Eventually.of_forall fun u ↦ ?_)
    ring
  have hF_meas : ∀ w', AEStronglyMeasurable (F w') volume := by
    intro w'
    have hg_meas : Measurable fun u : EuclideanSpace ℝ (Fin M) ↦ g (s, vecTanh u) :=
      g.measurable.comp (measurable_const.prodMk (measurable_vecTanh M))
    exact (hg_meas.mul (measurable_multivariateGaussianPDFReal _ _)).aestronglyMeasurable
  have hF_int : Integrable (F w₀) volume := by
    have hg_u : Integrable (fun u ↦ g (s, vecTanh u))
        (multivariateGaussian (actorMean x w₀ s) (diagCov σ)) :=
      ((g.compL (fun u ↦ (s, vecTanh u))
        (measurable_const.prodMk (measurable_vecTanh M))).integrable _).congr
        (Eventually.of_forall fun u ↦ BoundedBorelMap.compL_apply _ _ g u)
    have hwith : Integrable (fun u ↦ g (s, vecTanh u))
        (volume.withDensity (multivariateGaussianPDF (actorMean x w₀ s) (diagCov σ))) := by
      rwa [← multivariateGaussian_eq_withDensity (posDef_diagCov hσ) _]
    have hsm : Integrable (fun u ↦
        (multivariateGaussianPDF (actorMean x w₀ s) (diagCov σ) u).toReal • g (s, vecTanh u))
        volume :=
      (integrable_withDensity_iff_integrable_smul₀'
        (measurable_multivariateGaussianPDF _ _).aemeasurable
        (Eventually.of_forall fun u ↦ multivariateGaussianPDF_lt_top _ _ u)).mp hwith
    refine hsm.congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
  have hF'_meas : ∀ w', AEStronglyMeasurable (potentialFDerivIntegrand x σ g s w') volume := by
    intro w'
    have hg_meas : Measurable fun u : EuclideanSpace ℝ (Fin M) ↦ g (s, vecTanh u) :=
      g.measurable.comp (measurable_const.prodMk (measurable_vecTanh M))
    have hq_cont : Continuous (potentialScoreIntegrand x σ s w') :=
      continuous_finset_sum_fun Finset.univ fun i _ ↦
        (((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).sub continuous_const).div_const _).smul
          continuous_const
    exact ((hg_meas.mul (measurable_multivariateGaussianPDFReal _ _)).smul
      hq_cont.measurable).aestronglyMeasurable
  have hpdf_bound : ∀ w' ∈ Metric.ball w₀ 1, ∀ u : EuclideanSpace ℝ (Fin M),
      multivariateGaussianPDFReal (actorMean x w' s) (diagCov σ) u ≤
        C_exp * multivariateGaussianPDFReal 0 (diagCov σ₂) u := by
    intro w' hw' u
    have hw'_norm : ‖w'‖ ≤ R₀ := by
      have hdist : ‖w' - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw'
      calc ‖w'‖ = ‖w₀ + (w' - w₀)‖ := by congr 1; abel
        _ ≤ ‖w₀‖ + ‖w' - w₀‖ := norm_add_le _ _
        _ ≤ ‖w₀‖ + 1 := by linarith
    have hm_coord : ∀ j : Fin M, |(actorMean x w' s).ofLp j| ≤ R₀ := fun j ↦
      (PiLp.norm_apply_le _ j).trans ((norm_actorMean_le hx w' s).trans hw'_norm)
    rw [multivariateGaussianPDFReal_diagCov hσ, multivariateGaussianPDFReal_diagCov hσ₂]
    have hdet₂ : √(diagCov σ₂).det = (√2) ^ M * √(diagCov σ).det := by
      rw [sqrt_det_diagCov hσ₂, sqrt_det_diagCov hσ, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
    have hdet_pos : 0 < √(diagCov σ).det := Real.sqrt_pos.mpr (posDef_diagCov hσ).det_pos
    have hpref : ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)⁻¹ =
        (√2) ^ M * ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ₂).det)⁻¹ := by
      rw [hdet₂]
      have hpi : (2 * Real.pi) ^ ((M : ℝ) / 2) ≠ 0 := by positivity
      have hrt : (√2) ^ M ≠ 0 := by positivity
      field_simp [hpi, hrt, hdet_pos.ne']
    have hexp_le : -(1 / 2 : ℝ) * ∑ j : Fin M,
        (u.ofLp j - (actorMean x w' s).ofLp j) ^ 2 / (σ j) ^ 2 ≤
        (1 / 2 : ℝ) * R₀ ^ 2 * ∑ j : Fin M, ((σ j) ^ 2)⁻¹ +
          -(1 / 2 : ℝ) * ∑ j : Fin M, (u.ofLp j - (0 : EuclideanSpace ℝ (Fin M)).ofLp j) ^ 2 /
            (σ₂ j) ^ 2 := by
      have hterm : ∀ j : Fin M,
          -(1 / 2 : ℝ) * ((u.ofLp j - (actorMean x w' s).ofLp j) ^ 2 / (σ j) ^ 2) ≤
            (1 / 2 : ℝ) * R₀ ^ 2 * ((σ j) ^ 2)⁻¹ +
              -(1 / 2 : ℝ) * ((u.ofLp j) ^ 2 / (σ₂ j) ^ 2) := by
        intro j
        set mj := (actorMean x w' s).ofLp j
        have hsq_mj : mj ^ 2 ≤ R₀ ^ 2 := by
          rw [← sq_abs mj]
          exact pow_le_pow_left₀ (abs_nonneg _) (hm_coord j) 2
        have hσj_sq : (σ₂ j) ^ 2 = 2 * (σ j) ^ 2 := by
          dsimp only [σ₂]; rw [mul_pow, Real.sq_sqrt zero_le_two]
        have hnum : -(1 / 2 : ℝ) * (u.ofLp j - mj) ^ 2 ≤
            (1 / 2 : ℝ) * R₀ ^ 2 - (1 / 2 : ℝ) * ((u.ofLp j) ^ 2 / 2) := by
          nlinarith [sq_nonneg (u.ofLp j - 2 * mj), hsq_mj]
        rw [hσj_sq]
        have hden : 0 < (σ j) ^ 2 := sq_pos_of_pos (hσ j)
        have hdiv := div_le_div_of_nonneg_right hnum hden.le
        ring_nf at hdiv ⊢
        linarith
      calc -(1 / 2 : ℝ) * ∑ j : Fin M,
              (u.ofLp j - (actorMean x w' s).ofLp j) ^ 2 / (σ j) ^ 2
          = ∑ j : Fin M, -(1 / 2 : ℝ) * ((u.ofLp j - (actorMean x w' s).ofLp j) ^ 2 /
              (σ j) ^ 2) := by rw [Finset.mul_sum]
        _ ≤ ∑ j : Fin M, ((1 / 2 : ℝ) * R₀ ^ 2 * ((σ j) ^ 2)⁻¹ +
              -(1 / 2 : ℝ) * ((u.ofLp j) ^ 2 / (σ₂ j) ^ 2)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (1 / 2 : ℝ) * R₀ ^ 2 * ∑ j : Fin M, ((σ j) ^ 2)⁻¹ +
              -(1 / 2 : ℝ) * ∑ j : Fin M,
                (u.ofLp j - (0 : EuclideanSpace ℝ (Fin M)).ofLp j) ^ 2 / (σ₂ j) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp
    rw [hpref]
    calc (√2) ^ M * ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ₂).det)⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin M,
            (u.ofLp j - (actorMean x w' s).ofLp j) ^ 2 / (σ j) ^ 2)
        ≤ (√2) ^ M * ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ₂).det)⁻¹ *
            (Real.exp ((1 / 2 : ℝ) * R₀ ^ 2 * ∑ j : Fin M, ((σ j) ^ 2)⁻¹) *
              Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin M,
                (u.ofLp j - (0 : EuclideanSpace ℝ (Fin M)).ofLp j) ^ 2 / (σ₂ j) ^ 2)) := by
          gcongr
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr hexp_le
      _ = C_exp * (((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ₂).det)⁻¹ *
            Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin M,
              (u.ofLp j - (0 : EuclideanSpace ℝ (Fin M)).ofLp j) ^ 2 / (σ₂ j) ^ 2)) := by
          dsimp only [C_exp]; ring
  have hAs_le : ∀ v : EuclideanSpace ℝ (Fin d), ‖actorFeatureCLM x s v‖ ≤ ‖v‖ := fun v ↦ by
    calc ‖actorFeatureCLM x s v‖ ≤ ‖actorFeatureCLM x s‖ * ‖v‖ := (actorFeatureCLM x s).le_opNorm v
      _ ≤ 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((isBoundedFeatureMap_iff.mp hx).2 s) (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hF'_bound : ∀ u, ∀ w' ∈ Metric.ball w₀ 1,
      ‖potentialFDerivIntegrand x σ g s w' u‖ ≤ bound u := by
    intro u w' hw'
    have hw'_norm : ‖w'‖ ≤ R₀ := by
      have hdist : ‖w' - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw'
      calc ‖w'‖ = ‖w₀ + (w' - w₀)‖ := by congr 1; abel
        _ ≤ ‖w₀‖ + ‖w' - w₀‖ := norm_add_le _ _
        _ ≤ ‖w₀‖ + 1 := by linarith
    have hm_coord : ∀ i : Fin M, |(actorMean x w' s).ofLp i| ≤ R₀ := fun i ↦
      (PiLp.norm_apply_le _ i).trans ((norm_actorMean_le hx w' s).trans hw'_norm)
    have hq_norm : ‖potentialScoreIntegrand x σ s w' u‖ ≤
        ∑ i : Fin M, (|u.ofLp i| + R₀) / (σ i) ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ ↦ by positivity)
        fun v ↦ ?_
      have heval : potentialScoreIntegrand x σ s w' u v =
          ∑ i : Fin M, ((u.ofLp i - (actorMean x w' s).ofLp i) / (σ i) ^ 2) *
            (actorFeatureCLM x s v).ofLp i := by
        simp [potentialScoreIntegrand, smul_eq_mul]
      rw [heval, Real.norm_eq_abs]
      calc |∑ i : Fin M, ((u.ofLp i - (actorMean x w' s).ofLp i) / (σ i) ^ 2) *
              (actorFeatureCLM x s v).ofLp i|
          ≤ ∑ i : Fin M, |((u.ofLp i - (actorMean x w' s).ofLp i) / (σ i) ^ 2) *
              (actorFeatureCLM x s v).ofLp i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin M, ((|u.ofLp i| + R₀) / (σ i) ^ 2) * ‖v‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos (hσ i))]
            have h1 : |u.ofLp i - (actorMean x w' s).ofLp i| ≤ |u.ofLp i| + R₀ :=
              (abs_sub _ _).trans (add_le_add le_rfl (hm_coord i))
            have h2 : |(actorFeatureCLM x s v).ofLp i| ≤ ‖v‖ :=
              (PiLp.norm_apply_le (actorFeatureCLM x s v) i).trans (hAs_le v)
            exact mul_le_mul (div_le_div_of_nonneg_right h1 (sq_nonneg _)) h2 (abs_nonneg _)
              (by positivity)
        _ = (∑ i : Fin M, (|u.ofLp i| + R₀) / (σ i) ^ 2) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    have hp_nn : 0 ≤ multivariateGaussianPDFReal (actorMean x w' s) (diagCov σ) u :=
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
    have hp_le := hpdf_bound w' hw' u
    have hg_le : |g (s, vecTanh u)| ≤ ‖g‖ := g.norm_coe_le_norm (s, vecTanh u)
    dsimp only [potentialFDerivIntegrand, bound]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
    calc |g (s, vecTanh u)| * multivariateGaussianPDFReal (actorMean x w' s) (diagCov σ) u *
          ‖potentialScoreIntegrand x σ s w' u‖
        ≤ ‖g‖ * (C_exp * multivariateGaussianPDFReal 0 (diagCov σ₂) u) *
            (∑ i : Fin M, (|u.ofLp i| + R₀) / (σ i) ^ 2) := by
          gcongr
          exact mul_nonneg (norm_nonneg g)
            (mul_nonneg hC_exp_nn (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _))
      _ = ‖g‖ * C_exp * ∑ i : Fin M, ((|u.ofLp i| + R₀) / (σ i) ^ 2) *
            multivariateGaussianPDFReal 0 (diagCov σ₂) u := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have hdiff : ∀ u w',
      HasFDerivAt (fun w'' ↦ F w'' u) (potentialFDerivIntegrand x σ g s w' u) w' := by
    intro u w'
    set cσ : ℝ := ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)⁻¹
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun w'' ↦
      -(1 / 2 : ℝ) * ∑ i : Fin M, (u.ofLp i - (actorMean x w'' s).ofLp i) ^ 2 / (σ i) ^ 2
    have hq_diff : HasFDerivAt q (potentialScoreIntegrand x σ s w' u) w' := by
      have hterm : ∀ i : Fin M,
          HasFDerivAt (fun w'' ↦ (u.ofLp i - (actorMean x w'' s).ofLp i) ^ 2 / (σ i) ^ 2)
            ((-2 * (u.ofLp i - (actorMean x w' s).ofLp i) / (σ i) ^ 2) •
              ((PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
                EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).comp (actorFeatureCLM x s))) w' := by
        intro i
        let Li : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
          (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
            EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).comp (actorFeatureCLM x s)
        have hlin : HasFDerivAt (fun w'' ↦ u.ofLp i - (actorMean x w'' s).ofLp i) (-Li) w' := by
          have heq : (fun w'' ↦ u.ofLp i - (actorMean x w'' s).ofLp i) =
              fun w'' ↦ u.ofLp i - Li w'' := by
            ext w''; simp [Li, actorFeatureCLM, actorMean_def]
          rw [heq]
          exact Li.hasFDerivAt.const_sub (u.ofLp i)
        have hsq := hlin.pow 2
        have hdiv := hsq.mul_const (((σ i) ^ 2)⁻¹)
        have hdiv' : HasFDerivAt
            (fun w'' ↦ (u.ofLp i - (actorMean x w'' s).ofLp i) ^ 2 / (σ i) ^ 2)
            (((σ i) ^ 2)⁻¹ • ((2 • (u.ofLp i - (actorMean x w' s).ofLp i) ^ (2 - 1)) • -Li))
            w' := by
          simpa only [div_eq_mul_inv] using hdiv
        refine hdiv'.congr_fderiv ?_
        ext v; simp [Li, smul_eq_mul]; ring
      have hsum : HasFDerivAt q
          (-(1 / 2 : ℝ) • ∑ i : Fin M,
            (-2 * (u.ofLp i - (actorMean x w' s).ofLp i) / (σ i) ^ 2) •
              ((PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i :
                EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).comp (actorFeatureCLM x s))) w' :=
        (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin M))) fun i _ ↦ hterm i).const_mul
          (-(1 / 2 : ℝ))
      refine hsum.congr_fderiv ?_
      ext v
      simp only [potentialScoreIntegrand, smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hexp := hq_diff.exp
    have hF_eq : (fun w'' ↦ F w'' u) = fun w'' ↦ (g (s, vecTanh u) * cσ) * Real.exp (q w'') := by
      ext w''
      dsimp only [F, q, cσ]
      rw [multivariateGaussianPDFReal_diagCov hσ]
      ring
    rw [hF_eq]
    have hmul := hexp.const_mul (g (s, vecTanh u) * cσ)
    refine hmul.congr_fderiv ?_
    ext v
    have hpdf : multivariateGaussianPDFReal (actorMean x w' s) (diagCov σ) u =
        cσ * Real.exp (q w') :=
      multivariateGaussianPDFReal_diagCov hσ (actorMean x w' s) u
    simp only [potentialFDerivIntegrand, smul_apply, smul_eq_mul, hpdf]
    ring
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball w₀ 1) (μ := volume) (Metric.ball_mem_nhds w₀ zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int (hF'_meas w₀)
    (Eventually.of_forall fun u w' hw' ↦ hF'_bound u w' hw')
    hbound_int
    (Eventually.of_forall fun u w' _ ↦ hdiff u w')
  have hF'_int : Integrable (potentialFDerivIntegrand x σ g s w₀) volume :=
    hbound_int.mono' (hF'_meas w₀) (Eventually.of_forall fun u ↦
      hF'_bound u w₀ (Metric.mem_ball_self zero_lt_one))
  have hnorm_le : ‖∫ u, potentialFDerivIntegrand x σ g s w₀ u ∂volume‖ ≤
      √(2 / Real.pi) * ‖g‖ * ∑ i : Fin M, (σ i)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hσ i).le)) fun v ↦ ?_
    have happ := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.apply ℝ ℝ v : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ) hF'_int
    have happ_eval : (∫ u, potentialFDerivIntegrand x σ g s w₀ u ∂volume) v =
        ∫ u, (ContinuousLinearMap.apply ℝ ℝ v) (potentialFDerivIntegrand x σ g s w₀ u)
          ∂volume := by
      rw [happ]; rfl
    rw [happ_eval]
    have heval : (fun u ↦ (ContinuousLinearMap.apply ℝ ℝ v)
          (potentialFDerivIntegrand x σ g s w₀ u)) =
        fun u ↦ multivariateGaussianPDFReal (actorMean x w₀ s) (diagCov σ) u *
          (g (s, vecTanh u) * potentialScoreIntegrand x σ s w₀ u v) := by
      ext u
      simp only [potentialFDerivIntegrand, ContinuousLinearMap.apply_apply, smul_apply,
        smul_eq_mul]
      ring
    rw [heval]
    have hwith : (∫ u, multivariateGaussianPDFReal (actorMean x w₀ s) (diagCov σ) u *
        (g (s, vecTanh u) * potentialScoreIntegrand x σ s w₀ u v) ∂volume) =
        ∫ u, g (s, vecTanh u) * potentialScoreIntegrand x σ s w₀ u v
          ∂multivariateGaussian (actorMean x w₀ s) (diagCov σ) := by
      rw [multivariateGaussian_eq_withDensity (posDef_diagCov hσ) _,
        integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF _ _)
          (Eventually.of_forall fun u ↦ multivariateGaussianPDF_lt_top _ _ u)]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [toReal_multivariateGaussianPDF, smul_eq_mul]
    rw [hwith]
    have hAs := hAs_le v
    have hint_dom : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
        ‖g‖ * ‖v‖ * ∑ i : Fin M, |u.ofLp i - (actorMean x w₀ s).ofLp i| / (σ i) ^ 2)
        (multivariateGaussian (actorMean x w₀ s) (diagCov σ)) :=
      (integrable_finset_sum_fun Finset.univ fun i _ ↦
        (integrable_abs_sub_multivariateGaussian (actorMean x w₀ s) σ i).div_const
          ((σ i) ^ 2)).const_mul _
    have hpt_le : ∀ u : EuclideanSpace ℝ (Fin M),
        ‖g (s, vecTanh u) * potentialScoreIntegrand x σ s w₀ u v‖ ≤
          ‖g‖ * ‖v‖ * ∑ i : Fin M, |u.ofLp i - (actorMean x w₀ s).ofLp i| / (σ i) ^ 2 := by
      intro u
      rw [Real.norm_eq_abs, abs_mul]
      have hqv : |potentialScoreIntegrand x σ s w₀ u v| ≤
          ‖v‖ * ∑ i : Fin M, |u.ofLp i - (actorMean x w₀ s).ofLp i| / (σ i) ^ 2 := by
        simp only [potentialScoreIntegrand, sum_apply, smul_apply,
          ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul]
        calc |∑ i : Fin M, (u.ofLp i - (actorMean x w₀ s).ofLp i) / (σ i) ^ 2 *
                (actorFeatureCLM x s v).ofLp i|
            ≤ ∑ i : Fin M,
                |(u.ofLp i - (actorMean x w₀ s).ofLp i) / (σ i) ^ 2 *
                  (actorFeatureCLM x s v).ofLp i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin M, (|u.ofLp i - (actorMean x w₀ s).ofLp i| / (σ i) ^ 2) * ‖v‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos (hσ i))]
              exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (actorFeatureCLM x s v) i).trans
                hAs) (by positivity)
          _ = ‖v‖ * ∑ i : Fin M, |u.ofLp i - (actorMean x w₀ s).ofLp i| / (σ i) ^ 2 := by
              rw [← Finset.sum_mul, mul_comm]
      calc |g (s, vecTanh u)| * |potentialScoreIntegrand x σ s w₀ u v|
          ≤ ‖g‖ * (‖v‖ * ∑ i : Fin M, |u.ofLp i - (actorMean x w₀ s).ofLp i| / (σ i) ^ 2) :=
            mul_le_mul (g.norm_coe_le_norm (s, vecTanh u)) hqv (abs_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    calc |∫ u, g (s, vecTanh u) * potentialScoreIntegrand x σ s w₀ u v
            ∂multivariateGaussian (actorMean x w₀ s) (diagCov σ)|
        = ‖∫ u, g (s, vecTanh u) * potentialScoreIntegrand x σ s w₀ u v
            ∂multivariateGaussian (actorMean x w₀ s) (diagCov σ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u, ‖g (s, vecTanh u) * potentialScoreIntegrand x σ s w₀ u v‖
            ∂multivariateGaussian (actorMean x w₀ s) (diagCov σ) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u, ‖g‖ * ‖v‖ * ∑ i : Fin M, |u.ofLp i - (actorMean x w₀ s).ofLp i| / (σ i) ^ 2
            ∂multivariateGaussian (actorMean x w₀ s) (diagCov σ) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
            (Eventually.of_forall hpt_le)
      _ = ‖g‖ * ‖v‖ * ∑ i : Fin M, (√(2 / Real.pi) * σ i) / (σ i) ^ 2 := by
          rw [integral_const_mul,
            integral_finset_sum_fun Finset.univ fun i _ ↦
              (integrable_abs_sub_multivariateGaussian (actorMean x w₀ s) σ i).div_const
                ((σ i) ^ 2)]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_div, integral_abs_sub_multivariateGaussian _ hσ i]
      _ = (√(2 / Real.pi) * ‖g‖ * ∑ i : Fin M, (σ i)⁻¹) * ‖v‖ := by
          have hsum_inv : ∑ i : Fin M, √(2 / Real.pi) * σ i / (σ i) ^ 2 =
              √(2 / Real.pi) * ∑ i : Fin M, (σ i)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hσi := (hσ i).ne'
            field_simp [hσi]
          rw [hsum_inv]; ring
  have heq_fun : (fun w' ↦ ∫ u, g (s, vecTanh u) ∂(actorGaussianKernel x hx_meas σ w' s)) =
      fun w' ↦ ∫ u, F w' u ∂volume := funext hrep
  rw [heq_fun]
  exact ⟨hfderiv, hF'_int, hnorm_le⟩

private lemma measurable_actorPotentialTerm_state {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : Measurable x)
    (σ : Fin M → ℝ) (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Measurable fun s ↦ ∫ u, g (s, vecTanh u) ∂(actorGaussianKernel x hx σ w s) := by
  have hm : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦ g (su.1, vecTanh su.2) :=
    g.measurable.comp (measurable_fst.prodMk ((measurable_vecTanh M).comp measurable_snd))
  exact hm.stronglyMeasurable.integral_kernel_prod_right'.measurable

private lemma integrable_actorPotentialTerm_state {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : Measurable x)
    (σ : Fin M → ℝ) (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (μ : Measure S) [IsFiniteMeasure μ] (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun s ↦ ∫ u, g (s, vecTanh u) ∂(actorGaussianKernel x hx σ w s)) μ := by
  refine Integrable.of_bound (measurable_actorPotentialTerm_state hx σ g w).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun s ↦ ?_)
  have hle := norm_integral_le_of_norm_le_const (μ := actorGaussianKernel x hx σ w s) (C := ‖g‖)
    (Eventually.of_forall fun u ↦ g.norm_coe_le_norm (s, vecTanh u))
  simpa [probReal_univ, mul_one] using hle

private lemma actorFeatureCLM_apply_ofLp {S : Type*} {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (s : S)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    (actorFeatureCLM x s v).ofLp i = ∑ j : Fin d, x s j i * v.ofLp j := by
  simp [actorFeatureCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma actorFeatureCLM_single_ofLp {S : Type*} {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (s : S) (j : Fin d) (i : Fin M) :
    (actorFeatureCLM x s (EuclideanSpace.single j (1 : ℝ))).ofLp i = x s j i := by
  rw [actorFeatureCLM_apply_ofLp]
  simp [EuclideanSpace.single]

private def potentialGrad {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (σ : Fin M → ℝ)
    (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (s : S) (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    ∫ u, g (s, vecTanh u) * multivariateGaussianPDFReal (actorMean x w s) (diagCov σ) u *
      ∑ i : Fin M, x s j i * (u.ofLp i - (actorMean x w s).ofLp i) / (σ i) ^ 2 ∂volume

private lemma measurable_potentialGrad {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx_meas : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Measurable fun s ↦ potentialGrad x σ g s w := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
  have hg_su : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦ g (su.1, vecTanh su.2) :=
    g.measurable.comp (measurable_fst.prodMk ((measurable_vecTanh M).comp measurable_snd))
  have hm_su : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦ actorMean x w su.1 :=
    (measurable_actorMean hx_meas w).comp measurable_fst
  have hpdf_su : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦
      multivariateGaussianPDFReal (actorMean x w su.1) (diagCov σ) su.2 := by
    have heq : (fun su : S × EuclideanSpace ℝ (Fin M) ↦
        multivariateGaussianPDFReal (actorMean x w su.1) (diagCov σ) su.2) =
        fun su ↦ ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin M,
            (su.2.ofLp i - (actorMean x w su.1).ofLp i) ^ 2 / (σ i) ^ 2) := by
      ext su; exact multivariateGaussianPDFReal_diagCov hσ _ _
    rw [heq]
    refine measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)))
    have hc1 : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦ su.2.ofLp i :=
      (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp measurable_snd
    have hc2 : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦ (actorMean x w su.1).ofLp i :=
      (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp hm_su
    exact ((hc1.sub hc2).pow_const 2).div_const _
  have hsum_su : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦
      ∑ i : Fin M, x su.1 j i * (su.2.ofLp i - (actorMean x w su.1).ofLp i) / (σ i) ^ 2 := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hxi : Measurable fun s : S ↦ x s j i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hx_meas)
    have hc1 : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦ su.2.ofLp i :=
      (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp measurable_snd
    have hc2 : Measurable fun su : S × EuclideanSpace ℝ (Fin M) ↦ (actorMean x w su.1).ofLp i :=
      (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp hm_su
    exact ((hxi.comp measurable_fst).mul (hc1.sub hc2)).div_const _
  have hsm : StronglyMeasurable fun su : S × EuclideanSpace ℝ (Fin M) ↦
      g (su.1, vecTanh su.2) * multivariateGaussianPDFReal (actorMean x w su.1) (diagCov σ) su.2 *
        ∑ i : Fin M, x su.1 j i * (su.2.ofLp i - (actorMean x w su.1).ofLp i) / (σ i) ^ 2 :=
    ((hg_su.mul hpdf_su).mul hsum_su).stronglyMeasurable
  exact hsm.integral_prod_right'.measurable

private lemma innerSL_potentialGrad_eq {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (s : S) (w : EuclideanSpace ℝ (Fin d)) :
    innerSL ℝ (potentialGrad x σ g s w) =
      ∫ u, potentialFDerivIntegrand x σ g s w u ∂volume := by
  obtain ⟨_, hF'int, _⟩ := hasFDerivAt_actorPotentialTerm_state hx hσ g s w
  ext v
  have happ := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.apply ℝ ℝ v : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ) hF'int
  have happ_eval : (∫ u, potentialFDerivIntegrand x σ g s w u ∂volume) v =
      ∫ u, (ContinuousLinearMap.apply ℝ ℝ v) (potentialFDerivIntegrand x σ g s w u) ∂volume := by
    rw [happ]; rfl
  change inner ℝ (potentialGrad x σ g s w) v = (∫ u, potentialFDerivIntegrand x σ g s w u ∂volume) v
  rw [happ_eval]
  have hcoord_int : ∀ j : Fin d,
      Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
        g (s, vecTanh u) * multivariateGaussianPDFReal (actorMean x w s) (diagCov σ) u *
          ∑ i : Fin M, x s j i * (u.ofLp i - (actorMean x w s).ofLp i) / (σ i) ^ 2) volume := by
    intro j
    have happly : ∀ u : EuclideanSpace ℝ (Fin M),
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ)))
            (potentialFDerivIntegrand x σ g s w u) =
          g (s, vecTanh u) * multivariateGaussianPDFReal (actorMean x w s) (diagCov σ) u *
            ∑ i : Fin M, x s j i * (u.ofLp i - (actorMean x w s).ofLp i) / (σ i) ^ 2 := by
      intro u
      simp only [potentialFDerivIntegrand, potentialScoreIntegrand, ContinuousLinearMap.apply_apply,
        smul_apply, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul,
        actorFeatureCLM_single_ofLp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have he_int := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ)) :
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ).integrable_comp hF'int
    exact he_int.congr (Eventually.of_forall happly)
  have hinner : inner ℝ (potentialGrad x σ g s w) v =
      ∑ j : Fin d, (∫ u, g (s, vecTanh u) *
          multivariateGaussianPDFReal (actorMean x w s) (diagCov σ) u *
            ∑ i : Fin M, x s j i * (u.ofLp i - (actorMean x w s).ofLp i) / (σ i) ^ 2 ∂volume) *
        v.ofLp j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [potentialGrad, mul_comm]
  rw [hinner]
  simp_rw [← integral_mul_const]
  rw [← integral_finset_sum_fun Finset.univ fun j _ ↦ (hcoord_int j).mul_const (v.ofLp j)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [potentialFDerivIntegrand, potentialScoreIntegrand, ContinuousLinearMap.apply_apply,
    smul_apply, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul,
    actorFeatureCLM_apply_ofLp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma hasFDerivAt_actorPotentialTerm {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ]
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ∃ D₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      HasFDerivAt (actorPotentialTerm x (isBoundedFeatureMap_iff.mp hx).1 σ μ g) D₂ w ∧
        ‖D₂‖ ≤ (√(2 / Real.pi) * ‖g‖ * ∑ i : Fin M, (σ i)⁻¹) * μ.real univ := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  let D₂s : EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun w' s ↦ innerSL ℝ (potentialGrad x σ g s w')
  have hD₂s_meas : AEStronglyMeasurable (D₂s w) μ :=
    ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_potentialGrad hx_meas hσ g w)).aestronglyMeasurable
  set C₂ : ℝ := √(2 / Real.pi) * ‖g‖ * ∑ i : Fin M, (σ i)⁻¹
  have hstate_diff : ∀ s w',
      HasFDerivAt
        (fun u ↦ ∫ a, g (s, vecTanh a) ∂(actorGaussianKernel x hx_meas σ u s))
        (D₂s w' s) w' ∧ ‖D₂s w' s‖ ≤ C₂ := by
    intro s w'
    dsimp only [D₂s]
    rw [innerSL_potentialGrad_eq hx hσ g s w']
    have h := hasFDerivAt_actorPotentialTerm_state hx hσ g s w'
    exact ⟨h.1, h.2.2⟩
  refine ⟨∫ s, D₂s w s ∂μ, ?_, ?_⟩
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (μ := μ) univ_mem
      (Eventually.of_forall fun w' ↦
        (measurable_actorPotentialTerm_state hx_meas σ g w').aestronglyMeasurable)
      (integrable_actorPotentialTerm_state hx_meas σ g μ w)
      hD₂s_meas
      (Eventually.of_forall fun s w' _ ↦ (hstate_diff s w').2)
      (integrable_const C₂)
      (Eventually.of_forall fun s w' _ ↦ (hstate_diff s w').1)
  · exact norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun s ↦ (hstate_diff s w).2)

/-! ### Part 3: Lemma 10 (`lem:uniform_actor_gradient_bound`) -/

private lemma actorObjective_gibbsKernel_split {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ]
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) (w' : EuclideanSpace ℝ (Fin d)) :
    actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' (gibbsKernel g) =
      actorLogCoshTerm x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' +
        actorPotentialTerm x (isBoundedFeatureMap_iff.mp hx).1 σ μ g w' +
        ∫ s, gibbsConstTerm σ g s ∂μ := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  rw [actorObjective_gibbsKernel_eq hx hσ μ w' g]
  congr 1
  have hint_s : ∀ s : S,
      (∫ u, (2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) + g (s, vecTanh u))
        ∂(actorGaussianKernel x hx_meas σ w' s)) =
      (∫ u, 2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
        ∂(actorGaussianKernel x hx_meas σ w' s)) +
      (∫ u, g (s, vecTanh u) ∂(actorGaussianKernel x hx_meas σ w' s)) := by
    intro s
    have hi1 : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)))
        (actorGaussianKernel x hx_meas σ w' s) := by
      have hlog : ∀ i : Fin M,
          Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ Real.log (Real.cosh (u.ofLp i)))
            (multivariateGaussian (actorMean x w' s) (diagCov σ)) := fun i ↦ by
        refine ((IsGaussian.integrable_dual (multivariateGaussian (actorMean x w' s) (diagCov σ))
          (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i)).norm).mono' ?_
          (Eventually.of_forall fun u ↦ ?_)
        · exact (Real.measurable_log.comp (Real.continuous_cosh.comp
            (PiLp.continuous_apply 2 _ i)).measurable).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (Real.log_nonneg (Real.one_le_cosh _))]
          have hcosh : Real.cosh (u.ofLp i) ≤ Real.exp |u.ofLp i| := by
            rw [Real.cosh_eq]
            linarith [Real.exp_le_exp.mpr (le_abs_self (u.ofLp i)),
              Real.exp_le_exp.mpr (neg_le_abs (u.ofLp i))]
          simpa [Real.log_exp] using Real.log_le_log (Real.cosh_pos _) hcosh
      rw [actorGaussianKernel_apply]
      exact (integrable_finset_sum_fun Finset.univ fun i _ ↦ hlog i).const_mul 2
    have hi2 : Integrable (fun u ↦ g (s, vecTanh u)) (actorGaussianKernel x hx_meas σ w' s) :=
      ((g.compL (fun u ↦ (s, vecTanh u))
        (measurable_const.prodMk (measurable_vecTanh M))).integrable _).congr
        (Eventually.of_forall fun u ↦ BoundedBorelMap.compL_apply _ _ g u)
    exact integral_add hi1 hi2
  simp_rw [hint_s]
  exact integral_add (integrable_actorLogCoshTerm_state hx hσ μ w')
    (integrable_actorPotentialTerm_state hx_meas σ g μ w')

private lemma hasFDerivAt_actorObjective_gibbsKernel {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ]
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ∃ D : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      HasFDerivAt (fun w' ↦
        actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' (gibbsKernel g)) D w ∧
        ‖D‖ ≤ (2 * √(M : ℝ) + √(2 / Real.pi) * ‖g‖ * ∑ i : Fin M, (σ i)⁻¹) * μ.real univ := by
  obtain ⟨D₁, hD₁, hD₁_le⟩ := hasFDerivAt_actorLogCoshTerm hx hσ μ w
  obtain ⟨D₂, hD₂, hD₂_le⟩ := hasFDerivAt_actorPotentialTerm hx hσ μ g w
  refine ⟨D₁ + D₂, ?_, ?_⟩
  · have heq : (fun w' ↦
        actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' (gibbsKernel g)) =
        fun w' ↦ actorLogCoshTerm x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' +
          actorPotentialTerm x (isBoundedFeatureMap_iff.mp hx).1 σ μ g w' +
          ∫ s, gibbsConstTerm σ g s ∂μ :=
      funext (actorObjective_gibbsKernel_split hx hσ μ g)
    rw [heq]
    exact (hD₁.add hD₂).add_const _
  · calc ‖D₁ + D₂‖ ≤ ‖D₁‖ + ‖D₂‖ := norm_add_le D₁ D₂
      _ ≤ 2 * √(M : ℝ) * μ.real univ +
          (√(2 / Real.pi) * ‖g‖ * ∑ i : Fin M, (σ i)⁻¹) * μ.real univ := add_le_add hD₁_le hD₂_le
      _ = (2 * √(M : ℝ) + √(2 / Real.pi) * ‖g‖ * ∑ i : Fin M, (σ i)⁻¹) * μ.real univ := by ring

/-- Differentiability of $w \mapsto J(\mu, w, \mathrm{gibbsKernel}(g))$ on $\mathbb{R}^d$
for any bounded feature map `x`, positive $\sigma$, finite state measure $\mu$, and bounded
target potential $g \in B_b(S \times A)$. -/
theorem differentiable_actorObjective_gibbsKernel {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ]
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) :
    Differentiable ℝ (fun w ↦
      actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w (gibbsKernel g)) := fun w ↦
  let ⟨_, hD, _⟩ := hasFDerivAt_actorObjective_gibbsKernel hx hσ μ g w
  hD.differentiableAt

/-- **Uniform gradient bound for arbitrary `gibbsKernel` actor objectives**:
$\|\nabla_w J(\mu, w, \mathrm{gibbsKernel}(g))\|_2 \le
(2\sqrt{M} + \sqrt{\frac{2}{\pi}} \|g\|_{B_b} \sum_{i=1}^M \sigma_i^{-1}) \mu(S)$. -/
theorem norm_gradient_actorObjective_gibbsKernel_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ]
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun w' ↦
        actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' (gibbsKernel g)) w‖ ≤
      (2 * √(M : ℝ) + √(2 / Real.pi) * ‖g‖ * ∑ i : Fin M, (σ i)⁻¹) * μ.real univ := by
  obtain ⟨D, hD, hD_le⟩ := hasFDerivAt_actorObjective_gibbsKernel hx hσ μ g w
  rwa [gradient, LinearIsometryEquiv.norm_map, hD.fderiv]

/-- Uniform actor gradient bound constant:
$G_{\mathrm{act}} = 2\sqrt{M} + \sqrt{\frac{2}{\pi}} \frac{\widehat{Q}_{\max}}{\tau}
\sum_{i=1}^M \frac{1}{\sigma_i}$. -/
def actorGradBound {S : Type*} [MeasurableSpace S] {M : ℕ}
    (σ : Fin M → ℝ) (mdp : EntropyRegMDP S M) (QMax : ℝ) : ℝ :=
  2 * √(M : ℝ) + √(2 / Real.pi) * (QMax / mdp.tau) * ∑ i : Fin M, (σ i)⁻¹

theorem actorGradBound_def {S : Type*} [MeasurableSpace S] {M : ℕ}
    (σ : Fin M → ℝ) (mdp : EntropyRegMDP S M) (QMax : ℝ) :
    actorGradBound σ mdp QMax =
      2 * √(M : ℝ) + √(2 / Real.pi) * (QMax / mdp.tau) * ∑ i : Fin M, (σ i)⁻¹ := by rfl

theorem actorGradBound_nonneg {S : Type*} [MeasurableSpace S] {M : ℕ}
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (mdp : EntropyRegMDP S M)
    {QMax : ℝ} (hQMax : 0 ≤ QMax) :
    0 ≤ actorGradBound σ mdp QMax := by
  have h1 : 0 ≤ 2 * √(M : ℝ) := by positivity
  have h2 : 0 ≤ √(2 / Real.pi) * (QMax / mdp.tau) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hQMax mdp.tau_pos.le)
  have h3 : 0 ≤ ∑ i : Fin M, (σ i)⁻¹ :=
    Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hσ i).le
  rw [actorGradBound_def]
  exact add_nonneg h1 (mul_nonneg h2 h3)

private lemma norm_mirrorCumPot_le {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {lam QMax : ℝ} (hlam : 0 < lam)
    (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax) (n : ℕ) :
    ‖mirrorCumPot mdp lam QHat n‖ ≤ QMax / mdp.tau := by
  refine (BoundedBorelMap.norm_le (div_nonneg hQMax mdp.tau_pos.le)).mpr fun sa ↦ ?_
  rw [mirrorCumPot_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
  have hβ₀ : 0 ≤ 1 - mdp.tau * lam := sub_nonneg.mpr hτlam
  have hsum_le : |∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k sa| ≤
      (∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * QMax := by
    calc |∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k sa|
        ≤ ∑ k ∈ Finset.range (n + 1), |(1 - mdp.tau * lam) ^ (n - k) * QHat k sa| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QMax := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hβ₀ _)]
          exact mul_le_mul_of_nonneg_left ((QHat k).norm_coe_le_norm sa |>.trans (hQ k))
            (pow_nonneg hβ₀ _)
      _ = (∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * QMax :=
          (Finset.sum_mul _ _ _).symm
  have hgeom : (∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * (mdp.tau * lam) =
      1 - (1 - mdp.tau * lam) ^ (n + 1) := by
    have hrefl : ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) =
        ∑ j ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ j := by
      simpa using Finset.sum_range_reflect (fun k ↦ (1 - mdp.tau * lam) ^ k) (n + 1)
    have hx := geom_sum_mul_neg (1 - mdp.tau * lam) (n + 1)
    rw [hrefl]
    rwa [show 1 - (1 - mdp.tau * lam) = mdp.tau * lam by ring] at hx
  have hτlam_pos : 0 < mdp.tau * lam := mul_pos mdp.tau_pos hlam
  have hsum_inv : ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) ≤
      (mdp.tau * lam)⁻¹ := by
    rw [← one_div, le_div_iff₀ hτlam_pos]
    exact hgeom.le.trans (by linarith [pow_nonneg hβ₀ (n + 1)])
  calc lam * |∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k sa|
      ≤ lam * ((∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k)) * QMax) :=
        mul_le_mul_of_nonneg_left hsum_le hlam.le
    _ ≤ lam * ((mdp.tau * lam)⁻¹ * QMax) := by gcongr
    _ = QMax / mdp.tau := by
        have hlam_ne := hlam.ne'; have htau_ne := mdp.tau_pos.ne'; field_simp

theorem differentiable_actorObjective_mirrorTarget {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ] (lam : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    Differentiable ℝ (fun w ↦
      actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
        (mirrorTarget mdp lam QHat n)) := by
  rw [mirrorTarget_eq_gibbsKernel]
  exact differentiable_actorObjective_gibbsKernel hx hσ μ _

theorem differentiable_actorObjective_gibbsTarget {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsFiniteMeasure μ]
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    Differentiable ℝ (fun w ↦
      actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
        (gibbsTarget mdp QHat n)) := by
  rw [gibbsTarget_eq_gibbsKernel]
  exact differentiable_actorObjective_gibbsKernel hx hσ μ _

/-- **Lemma 10, mirror-descent targets**:
for every $n \in \mathbb{N}$ (covering both $n = 0$ and $n + 1$), probability measure $\mu$ on $S$,
and $w \in \mathbb{R}^d$,
$\|\nabla_w J(\mu, w, \pi^n)\|_2 \le
2\sqrt{M} + \sqrt{\frac{2}{\pi}} \frac{\widehat{Q}_{\max}}{\tau} \sum_{i=1}^M \frac{1}{\sigma_i}$.
-/
theorem norm_gradient_actorObjective_mirrorTarget_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsProbabilityMeasure μ]
    {lam QMax : ℝ} (hlam : 0 < lam) (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    (n : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun w' ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w'
        (mirrorTarget mdp lam QHat n)) w‖ ≤ actorGradBound σ mdp QMax := by
  let g : BoundedBorelMap (S × ActionSpace M) ℝ := match n with
    | 0 => 0
    | k + 1 => mirrorCumPot mdp lam QHat k
  rw [mirrorTarget_eq_gibbsKernel, actorGradBound_def]
  have hle := norm_gradient_actorObjective_gibbsKernel_le hx hσ μ g w
  rw [probReal_univ, mul_one] at hle
  refine hle.trans (add_le_add le_rfl ?_)
  have hsum_nn : 0 ≤ ∑ i : Fin M, (σ i)⁻¹ :=
    Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hσ i).le
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hsum_nn
  cases n with
  | zero =>
      dsimp only [g]
      simp only [norm_zero]
      exact div_nonneg hQMax mdp.tau_pos.le
  | succ k =>
      exact norm_mirrorCumPot_le mdp hlam hτlam hQMax QHat hQ k

/-- **Lemma 10, classical Gibbs targets**:
for every $n \in \mathbb{N}$ (covering both $n = 0$ and $n + 1$), probability measure $\mu$ on $S$,
and $w \in \mathbb{R}^d$,
$\|\nabla_w J(\mu, w, \pi_{\mathrm{G}}^n)\|_2 \le
2\sqrt{M} + \sqrt{\frac{2}{\pi}} \frac{\widehat{Q}_{\max}}{\tau} \sum_{i=1}^M \frac{1}{\sigma_i}$.
-/
theorem norm_gradient_actorObjective_gibbsTarget_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (μ : Measure S) [IsProbabilityMeasure μ]
    {QMax : ℝ} (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    (n : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun w' ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w'
        (gibbsTarget mdp QHat n)) w‖ ≤ actorGradBound σ mdp QMax := by
  let g : BoundedBorelMap (S × ActionSpace M) ℝ := match n with
    | 0 => 0
    | k + 1 => mdp.tau⁻¹ • QHat k
  rw [gibbsTarget_eq_gibbsKernel, actorGradBound_def]
  have hle := norm_gradient_actorObjective_gibbsKernel_le hx hσ μ g w
  rw [probReal_univ, mul_one] at hle
  refine hle.trans (add_le_add le_rfl ?_)
  have hsum_nn : 0 ≤ ∑ i : Fin M, (σ i)⁻¹ :=
    Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hσ i).le
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hsum_nn
  cases n with
  | zero =>
      dsimp only [g]
      simp only [norm_zero]
      exact div_nonneg hQMax mdp.tau_pos.le
  | succ k =>
      dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr mdp.tau_pos), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hQ k) mdp.tau_pos.le

end Papers.arxiv_2609_35466
