module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Guo Lu, Li Song,
   Feng Yang, Meixia Tao, Wenjun Zhang, "Joint Source-Channel-Generation Coding: From
   Distortion-oriented Reconstruction to Semantic-consistent Generation", arXiv:2601.12808 (v1),
   https://arxiv.org/abs/2601.12808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2601_12808.TrajectoryELBO
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Flow-Matching Velocity Reparameterization and Proposition 1 Training Loss

This module formalizes Section III.A (Proposition 1, Eqs. 3 and 5–10) of Wu et al., *Joint
Source-Channel-Generation Coding: From Distortion-oriented Reconstruction to Semantic-consistent
Generation* (`arXiv:2601.12808v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Linear flow-matching trajectory and posterior mean reparameterization** (`\label{post_mean}`,
   Eqs. 5, 8, 9): the linear path $\mathbf{x}_t = (1 - t/T)\mathbf{x}_0 + (t/T)\mathbf{x}_T$,
   deterministic backward step $\mathbf{x}_{t-1} = \frac{t-1}{t}\mathbf{x}_t +
   \frac{1}{t}\mathbf{x}_0$, velocity $\mathbf{v} = \mathbf{x}_T - \mathbf{x}_0$, repaired
   velocity identity $\frac{T}{t}(\mathbf{x}_t - \mathbf{x}_0) = \mathbf{v}$ with a concrete
   counterexample refuting the missing-factor-$T$ typo on line 139, and velocity
   reparameterizations of $\boldsymbol{\mu}$ and $\boldsymbol{\mu}_\theta$.
2. **Isotropic Gaussian KL divergence, reconstruction term, and Proposition 1**
   (`\label{prop:variational_info}`, `\label{KL_divergence}`, `\label{training_loss}`, Eqs. 3, 6,
   7, 10): isotropic Gaussian measure and Lebesgue density, exact KL formula
   $\frac{1}{2\sigma^2}\|\boldsymbol{\mu}_1 - \boldsymbol{\mu}_2\|^2$, $t = 1$ reconstruction
   negative log-density identity, and end-to-end Proposition 1 equating minimization of the
   $t = 1, \dots, T$ Gaussian reconstruction + posterior KL sum with minimization of
   $\mathcal{L}(\theta, \phi)$.

## Main declarations

- `Papers.arxiv_2601_12808.flowTrajectory`, `Papers.arxiv_2601_12808.truePosteriorMean`,
  `Papers.arxiv_2601_12808.flowVelocity`, `Papers.arxiv_2601_12808.modelPosteriorMean`,
  `Papers.arxiv_2601_12808.flowTrajectory_sub_one_eq_truePosteriorMean`,
  `Papers.arxiv_2601_12808.flowVelocity_eq_div_smul_sub`,
  `Papers.arxiv_2601_12808.not_inv_t_smul_flowTrajectory_sub_eq_flowVelocity`,
  `Papers.arxiv_2601_12808.truePosteriorMean_eq_sub_flowVelocity`,
  `Papers.arxiv_2601_12808.truePosteriorMean_sub_modelPosteriorMean`.
- `Papers.arxiv_2601_12808.isotropicCov`, `Papers.arxiv_2601_12808.isotropicGaussian`,
  `Papers.arxiv_2601_12808.isotropicGaussianPDFReal`,
  `Papers.arxiv_2601_12808.toReal_klDiv_isotropicGaussian`,
  `Papers.arxiv_2601_12808.toReal_klDiv_posterior_isotropicGaussian`,
  `Papers.arxiv_2601_12808.neg_log_isotropicGaussianPDFReal`,
  `Papers.arxiv_2601_12808.neg_log_isotropicGaussianPDFReal_recon`,
  `Papers.arxiv_2601_12808.pointwiseVelocityLoss`,
  `Papers.arxiv_2601_12808.expectedVelocityLoss`,
  `Papers.arxiv_2601_12808.expected_posterior_klDiv_eq_expectedVelocityLoss`,
  `Papers.arxiv_2601_12808.expected_posterior_klDiv_le_iff_expectedVelocityLoss_le`,
  `Papers.arxiv_2601_12808.uniformTimeExpectedVelocityLoss`,
  `Papers.arxiv_2601_12808.uniformTimeExpectedVelocityLoss_eq_expectedVelocityLoss`,
  `Papers.arxiv_2601_12808.recon_add_sum_posterior_klDiv_eq_uniformTimeExpectedVelocityLoss`,
  and the corresponding minimization equivalence
  `recon_add_sum_posterior_klDiv_le_iff_uniformTimeExpectedVelocityLoss_le`.

## Source correspondence

- `JSCGC-arxiv.tex`, Section III.A, lines 96–152
  (`\label{prop:variational_info}`, `\label{post_mean}`, `\label{KL_divergence}`,
  `\label{training_loss}`, Eqs. 3 and 5–10).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

namespace Papers.arxiv_2601_12808

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (fun x ↦ f a x + ∑ i ∈ s, f i x) μ :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

/-! ### 2. Flow-matching trajectory and posterior mean reparameterization (Eqs. 5, 8, 9) -/

section FlowTrajectory

variable {m : ℕ}

/-- The **linear flow-matching interpolation trajectory**
$\mathbf{x}_t = \left(1 - \frac{t}{T}\right)\mathbf{x}_0 + \frac{t}{T}\mathbf{x}_T$. -/
def flowTrajectory (T : ℝ) (x₀ x_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  (1 - t / T) • x₀ + (t / T) • x_T

/-- Definitional unfolding of `flowTrajectory`. -/
lemma flowTrajectory_def (T : ℝ) (x₀ x_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    flowTrajectory T x₀ x_T t = (1 - t / T) • x₀ + (t / T) • x_T := by
  rfl

/-- At $t = 0$, the flow-matching trajectory starts at the clean source data $\mathbf{x}_0$. -/
@[simp, grind =]
theorem flowTrajectory_zero (T : ℝ) (x₀ x_T : EuclideanSpace ℝ (Fin m)) :
    flowTrajectory T x₀ x_T 0 = x₀ := by
  simp [flowTrajectory_def]

/-- At $t = T$ (for $T \neq 0$), the trajectory reaches the Gaussian noise state $\mathbf{x}_T$. -/
@[simp, grind =]
theorem flowTrajectory_self {T : ℝ} (hT : T ≠ 0) (x₀ x_T : EuclideanSpace ℝ (Fin m)) :
    flowTrajectory T x₀ x_T T = x_T := by
  simp [flowTrajectory_def, div_self hT]

/-- The **true posterior mean**
$\boldsymbol{\mu}(\mathbf{x}_t, \mathbf{x}_0, t) = \frac{t-1}{t}\mathbf{x}_t +
\frac{1}{t}\mathbf{x}_0$ (`\label{post_mean}`, Eqs. 5 and 6). -/
def truePosteriorMean (x_t x₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  ((t - 1) / t) • x_t + (1 / t) • x₀

/-- Definitional unfolding of `truePosteriorMean`. -/
lemma truePosteriorMean_def (x_t x₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    truePosteriorMean x_t x₀ t = ((t - 1) / t) • x_t + (1 / t) • x₀ := by
  rfl

/-- **Deterministic backward trajectory step** (`\label{post_mean}`, Eq. 5): for $t \neq 0$ and
$T \neq 0$, $\mathbf{x}_{t-1} = \frac{t-1}{t}\mathbf{x}_t + \frac{1}{t}\mathbf{x}_0$. -/
theorem flowTrajectory_sub_one_eq_truePosteriorMean {T t : ℝ} (hT : T ≠ 0) (ht : t ≠ 0)
    (x₀ x_T : EuclideanSpace ℝ (Fin m)) :
    flowTrajectory T x₀ x_T (t - 1) =
      truePosteriorMean (flowTrajectory T x₀ x_T t) x₀ t := by
  rw [truePosteriorMean_def, flowTrajectory_def, flowTrajectory_def, smul_add, smul_smul,
    smul_smul, add_assoc, add_comm (((t - 1) / t * (t / T)) • x_T), ← add_assoc, ← add_smul]
  have hc₀ : (t - 1) / t * (1 - t / T) + 1 / t = 1 - (t - 1) / T := by field_simp [hT, ht]; ring
  have hc_T : (t - 1) / t * (t / T) = (t - 1) / T := by field_simp [hT, ht]
  rw [hc₀, hc_T]

/-- The **constant flow-matching velocity vector** $\mathbf{v} = \mathbf{x}_T - \mathbf{x}_0$. -/
def flowVelocity (x₀ x_T : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  x_T - x₀

/-- Definitional unfolding of `flowVelocity`. -/
lemma flowVelocity_def (x₀ x_T : EuclideanSpace ℝ (Fin m)) :
    flowVelocity x₀ x_T = x_T - x₀ := by
  rfl

/-- Velocity representation of the linear flow trajectory:
$\mathbf{x}_t = \mathbf{x}_0 + \frac{t}{T}\mathbf{v}$. -/
theorem flowTrajectory_eq_add_smul_flowVelocity (T : ℝ) (x₀ x_T : EuclideanSpace ℝ (Fin m))
    (t : ℝ) :
    flowTrajectory T x₀ x_T t = x₀ + (t / T) • flowVelocity x₀ x_T := by
  rw [flowTrajectory_def, flowVelocity_def, sub_smul, smul_sub, one_smul]; abel

/-- Recovering the source $\mathbf{x}_0$ from $\mathbf{x}_t$ and $\mathbf{v}$:
$\mathbf{x}_0 = \mathbf{x}_t - \frac{t}{T}\mathbf{v}$. -/
theorem source_eq_flowTrajectory_sub_smul_flowVelocity (T : ℝ)
    (x₀ x_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    x₀ = flowTrajectory T x₀ x_T t - (t / T) • flowVelocity x₀ x_T := by
  rw [flowTrajectory_eq_add_smul_flowVelocity, add_sub_cancel_right]

/-- **Repaired velocity-field identity** (repairing the missing factor $T$ on line 139 of
`JSCGC-arxiv.tex`): for $T \neq 0$ and $t \neq 0$,
$\frac{T}{t}(\mathbf{x}_t - \mathbf{x}_0) = \mathbf{x}_T - \mathbf{x}_0 = \mathbf{v}$. -/
theorem flowVelocity_eq_div_smul_sub {T t : ℝ} (hT : T ≠ 0) (ht : t ≠ 0)
    (x₀ x_T : EuclideanSpace ℝ (Fin m)) :
    (T / t) • (flowTrajectory T x₀ x_T t - x₀) = flowVelocity x₀ x_T := by
  rw [flowTrajectory_eq_add_smul_flowVelocity, add_sub_cancel_left, smul_smul,
    show (T / t) * (t / T) = 1 by field_simp [hT, ht], one_smul]

/-- **Counterexample to the literal velocity formula on line 139 of `JSCGC-arxiv.tex`**: for
$m = 1$, $T = 2$, $t = 1$, $\mathbf{x}_0 = 0$, and $\mathbf{x}_T = e_0$,
$\frac{1}{t}(\mathbf{x}_t - \mathbf{x}_0) = \frac{1}{2} e_0 \neq e_0 =
\mathbf{x}_T - \mathbf{x}_0$. -/
theorem not_inv_t_smul_flowTrajectory_sub_eq_flowVelocity :
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x_T : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    (1 / (1 : ℝ)) • (flowTrajectory (2 : ℝ) x₀ x_T 1 - x₀) ≠ flowVelocity x₀ x_T := by
  intro x₀ x_T heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  simp [x₀, x_T, flowTrajectory_def, flowVelocity_def] at h0

/-- **Velocity reparameterization of the true posterior mean** (Eq. 8): for $t \neq 0$ and
$T \neq 0$, $\boldsymbol{\mu}(\mathbf{x}_t, \mathbf{x}_0, t) =
\mathbf{x}_t - \frac{1}{T}\mathbf{v}$. -/
theorem truePosteriorMean_eq_sub_flowVelocity {T t : ℝ} (hT : T ≠ 0) (ht : t ≠ 0)
    (x₀ x_T : EuclideanSpace ℝ (Fin m)) :
    truePosteriorMean (flowTrajectory T x₀ x_T t) x₀ t =
      flowTrajectory T x₀ x_T t - (1 / T) • flowVelocity x₀ x_T := by
  set x_t := flowTrajectory T x₀ x_T t
  have hx₀ := source_eq_flowTrajectory_sub_smul_flowVelocity T x₀ x_T t
  calc truePosteriorMean x_t x₀ t
      = ((t - 1) / t) • x_t + (1 / t) • (x_t - (t / T) • flowVelocity x₀ x_T) := by
          rw [truePosteriorMean_def, ← hx₀]
    _ = (((t - 1) / t + 1 / t) • x_t) - ((1 / t) * (t / T)) • flowVelocity x₀ x_T := by
          rw [smul_sub, smul_smul, ← add_sub_assoc, ← add_smul]
    _ = x_t - (1 / T) • flowVelocity x₀ x_T := by
          rw [show (t - 1) / t + 1 / t = 1 by field_simp [ht]; ring, one_smul,
            show (1 / t) * (t / T) = 1 / T by field_simp [ht, hT]]

/-- The **parameterized generator posterior mean** (Eq. 9):
$\boldsymbol{\mu}_\theta(\mathbf{x}_t, t, \hat{\mathbf{y}}) =
\mathbf{x}_t - \frac{1}{T}\boldsymbol{\nu}_\theta(\mathbf{x}_t, t, \hat{\mathbf{y}})$. -/
def modelPosteriorMean (T : ℝ) (x_t v_θ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  x_t - (1 / T) • v_θ

/-- Definitional unfolding of `modelPosteriorMean`. -/
lemma modelPosteriorMean_def (T : ℝ) (x_t v_θ : EuclideanSpace ℝ (Fin m)) :
    modelPosteriorMean T x_t v_θ = x_t - (1 / T) • v_θ := by
  rfl

/-- Difference between true and parameterized posterior means:
$\boldsymbol{\mu} - \boldsymbol{\mu}_\theta =
-\frac{1}{T}((\mathbf{x}_T - \mathbf{x}_0) - \boldsymbol{\nu}_\theta)$. -/
theorem truePosteriorMean_sub_modelPosteriorMean {T t : ℝ} (hT : T ≠ 0) (ht : t ≠ 0)
    (x₀ x_T v_θ : EuclideanSpace ℝ (Fin m)) :
    truePosteriorMean (flowTrajectory T x₀ x_T t) x₀ t -
        modelPosteriorMean T (flowTrajectory T x₀ x_T t) v_θ =
      -((1 / T) • ((x_T - x₀) - v_θ)) := by
  rw [truePosteriorMean_eq_sub_flowVelocity hT ht, modelPosteriorMean_def, flowVelocity_def,
    smul_sub ((1 / T) : ℝ) (x_T - x₀) v_θ]
  abel

/-- Squared Euclidean distance between true and parameterized posterior means:
$\|\boldsymbol{\mu} - \boldsymbol{\mu}_\theta\|^2 =
\frac{1}{T^2}\|(\mathbf{x}_T - \mathbf{x}_0) - \boldsymbol{\nu}_\theta\|^2$. -/
theorem norm_sq_truePosteriorMean_sub_modelPosteriorMean {T t : ℝ} (hT : T ≠ 0) (ht : t ≠ 0)
    (x₀ x_T v_θ : EuclideanSpace ℝ (Fin m)) :
    ‖truePosteriorMean (flowTrajectory T x₀ x_T t) x₀ t -
        modelPosteriorMean T (flowTrajectory T x₀ x_T t) v_θ‖ ^ 2 =
      (1 / T ^ 2) * ‖(x_T - x₀) - v_θ‖ ^ 2 := by
  rw [truePosteriorMean_sub_modelPosteriorMean hT ht, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, one_div_pow]

end FlowTrajectory

/-! ### 3. Isotropic Gaussian KL divergence, reconstruction term, and Proposition 1 -/

section IsotropicGaussianKL

variable {m : ℕ}

/-- The isotropic covariance matrix $\sigma^2 \mathbf{I}_m$ on `Fin m`. -/
def isotropicCov (m : ℕ) (σ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Definitional unfolding of `isotropicCov`. -/
lemma isotropicCov_def (m : ℕ) (σ : ℝ) :
    isotropicCov m σ = (σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rfl

/-- For $\sigma \neq 0$, the isotropic covariance matrix $\sigma^2 \mathbf{I}_m$ is positive
definite. -/
theorem posDef_isotropicCov {σ : ℝ} (hσ : σ ≠ 0) : (isotropicCov m σ).PosDef := by
  have hdiag : isotropicCov m σ =
      Matrix.diagonal (fun _ : Fin m ↦ σ) * (1 : Matrix (Fin m) (Fin m) ℝ) *
        Matrix.diagonal (fun _ : Fin m ↦ σ) := by
    rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [isotropicCov_def, hij, sq]
  rw [hdiag]
  exact (Matrix.posDef_diagonal_mul_mul_diagonal_iff fun _ ↦ hσ).mpr Matrix.PosDef.one

/-- The **isotropic multivariate Gaussian measure** $\mathcal{N}(\boldsymbol{\mu}, \sigma^2
\mathbf{I}_m)$ on `EuclideanSpace ℝ (Fin m)`. -/
def isotropicGaussian (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  multivariateGaussian μ (isotropicCov m σ)

/-- Definitional unfolding of `isotropicGaussian`. -/
lemma isotropicGaussian_def (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    isotropicGaussian μ σ = multivariateGaussian μ (isotropicCov m σ) := by
  rfl

/-- The **Lebesgue density of the isotropic multivariate Gaussian law**
$\mathcal{N}(\boldsymbol{\mu}, \sigma^2 \mathbf{I}_m)$. -/
def isotropicGaussianPDFReal (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  multivariateGaussianPDFReal μ (isotropicCov m σ) x

/-- Definitional unfolding of `isotropicGaussianPDFReal`. -/
lemma isotropicGaussianPDFReal_def (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    isotropicGaussianPDFReal μ σ x = multivariateGaussianPDFReal μ (isotropicCov m σ) x := by
  rfl

private lemma det_isotropicCov (m : ℕ) (σ : ℝ) : (isotropicCov m σ).det = (σ ^ 2) ^ m := by
  rw [isotropicCov_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

private lemma inv_isotropicCov {σ : ℝ} (hσ : σ ≠ 0) :
    (isotropicCov m σ)⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [isotropicCov_def, smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_mul, one_smul]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin m)) :
    (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin v = v := by
  ext i
  have h := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (1 : Matrix (Fin m) (Fin m) ℝ) v) i
  simpa only [Matrix.toLin'_apply, Matrix.one_mulVec] using h

private lemma inner_inv_isotropicCov_toEuclideanLin {σ : ℝ} (hσ : σ ≠ 0)
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪v, (isotropicCov m σ)⁻¹.toEuclideanLin v⟫ = (σ ^ 2)⁻¹ * ‖v‖ ^ 2 := by
  rw [inv_isotropicCov hσ, Matrix.toEuclideanLin.map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- **Isotropic Gaussian KL divergence identity** (`\label{KL_divergence}`, Eq. 7):
$D_{\mathrm{KL}}\big(\mathcal{N}(\boldsymbol{\mu}_1, \sigma^2 \mathbf{I}_m) \Vert
\mathcal{N}(\boldsymbol{\mu}_2, \sigma^2 \mathbf{I}_m)\big) =
\frac{1}{2\sigma^2}\|\boldsymbol{\mu}_1 - \boldsymbol{\mu}_2\|^2$. -/
theorem toReal_klDiv_isotropicGaussian {σ : ℝ} (hσ : σ ≠ 0)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin m)) :
    (klDiv (isotropicGaussian μ₁ σ) (isotropicGaussian μ₂ σ)).toReal =
      (1 / (2 * σ ^ 2)) * ‖μ₁ - μ₂‖ ^ 2 := by
  rw [isotropicGaussian_def, isotropicGaussian_def,
    toReal_klDiv_multivariateGaussian_same_cov μ₁ μ₂ (posDef_isotropicCov hσ),
    inner_inv_isotropicCov_toEuclideanLin hσ (μ₂ - μ₁), norm_sub_rev μ₂ μ₁]
  ring

/-- **Posterior isotropic Gaussian KL divergence in velocity coordinates** (Eqs. 7–10):
$D_{\mathrm{KL}}(\mathcal{N}(\boldsymbol{\mu}, \sigma^2 \mathbf{I}_m) \Vert
\mathcal{N}(\boldsymbol{\mu}_\theta, \sigma^2 \mathbf{I}_m)) =
\frac{1}{2\sigma^2 T^2}\|(\mathbf{x}_T - \mathbf{x}_0) - \boldsymbol{\nu}_\theta\|^2$. -/
theorem toReal_klDiv_posterior_isotropicGaussian {T t σ : ℝ} (hT : T ≠ 0) (ht : t ≠ 0)
    (hσ : σ ≠ 0) (x₀ x_T v_θ : EuclideanSpace ℝ (Fin m)) :
    (klDiv (isotropicGaussian (truePosteriorMean (flowTrajectory T x₀ x_T t) x₀ t) σ)
      (isotropicGaussian (modelPosteriorMean T (flowTrajectory T x₀ x_T t) v_θ) σ)).toReal =
      (1 / (2 * σ ^ 2 * T ^ 2)) * ‖(x_T - x₀) - v_θ‖ ^ 2 := by
  rw [toReal_klDiv_isotropicGaussian hσ, norm_sq_truePosteriorMean_sub_modelPosteriorMean hT ht]
  ring

/-- **Negative log-density of an isotropic multivariate Gaussian**:
$-\log \mathcal{N}(\mathbf{x}; \boldsymbol{\mu}, \sigma^2 \mathbf{I}_m) =
\frac{m}{2}\log(2\pi\sigma^2) + \frac{1}{2\sigma^2}\|\mathbf{x} - \boldsymbol{\mu}\|^2$. -/
theorem neg_log_isotropicGaussianPDFReal {σ : ℝ} (hσ : σ ≠ 0)
    (μ x : EuclideanSpace ℝ (Fin m)) :
    -Real.log (isotropicGaussianPDFReal μ σ x) =
      ((m : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) + (1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2 := by
  have h2π : 0 < 2 * Real.pi := by positivity
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hdet : 0 < (isotropicCov m σ).det := by rw [det_isotropicCov]; positivity
  rw [isotropicGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
    Real.log_rpow h2π, Real.log_rpow hdet, Real.log_exp, det_isotropicCov, Real.log_pow,
    inner_inv_isotropicCov_toEuclideanLin hσ (x - μ), Real.log_mul h2π.ne' hσ2.ne']
  ring

/-- At $t = 1$, $\mathbf{x}_0 - \boldsymbol{\mu}_\theta(\mathbf{x}_1, 1, \hat{\mathbf{y}}) =
-\frac{1}{T}((\mathbf{x}_T - \mathbf{x}_0) - \boldsymbol{\nu}_\theta)$. -/
theorem source_sub_modelPosteriorMean_one {T : ℝ} (hT : T ≠ 0)
    (x₀ x_T v_θ : EuclideanSpace ℝ (Fin m)) :
    x₀ - modelPosteriorMean T (flowTrajectory T x₀ x_T 1) v_θ =
      -((1 / T) • ((x_T - x₀) - v_θ)) := by
  have hx₀ : x₀ = truePosteriorMean (flowTrajectory T x₀ x_T 1) x₀ 1 := by
    simpa [flowTrajectory_zero] using
      flowTrajectory_sub_one_eq_truePosteriorMean hT one_ne_zero x₀ x_T
  conv_lhs => arg 1; rw [hx₀]
  exact truePosteriorMean_sub_modelPosteriorMean hT one_ne_zero x₀ x_T v_θ

/-- At $t = 1$, $\|\mathbf{x}_0 - \boldsymbol{\mu}_\theta(\mathbf{x}_1, 1, \hat{\mathbf{y}})\|^2 =
\frac{1}{T^2}\|(\mathbf{x}_T - \mathbf{x}_0) - \boldsymbol{\nu}_\theta\|^2$. -/
theorem norm_sq_source_sub_modelPosteriorMean_one {T : ℝ} (hT : T ≠ 0)
    (x₀ x_T v_θ : EuclideanSpace ℝ (Fin m)) :
    ‖x₀ - modelPosteriorMean T (flowTrajectory T x₀ x_T 1) v_θ‖ ^ 2 =
      (1 / T ^ 2) * ‖(x_T - x₀) - v_θ‖ ^ 2 := by
  rw [source_sub_modelPosteriorMean_one hT, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, one_div_pow]

/-- **Gaussian reconstruction term identity at $t = 1$** (Eq. 4 Reconstruction Term):
$-\log \mathcal{N}(\mathbf{x}_0; \boldsymbol{\mu}_\theta(\mathbf{x}_1, 1, \hat{\mathbf{y}}),
\sigma^2 \mathbf{I}_m) = \frac{m}{2}\log(2\pi\sigma^2) +
\frac{1}{2\sigma^2 T^2}\|(\mathbf{x}_T - \mathbf{x}_0) - \boldsymbol{\nu}_\theta\|^2$. -/
theorem neg_log_isotropicGaussianPDFReal_recon {T σ : ℝ} (hT : T ≠ 0) (hσ : σ ≠ 0)
    (x₀ x_T v_θ : EuclideanSpace ℝ (Fin m)) :
    -Real.log (isotropicGaussianPDFReal
        (modelPosteriorMean T (flowTrajectory T x₀ x_T 1) v_θ) σ x₀) =
      ((m : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) +
        (1 / (2 * σ ^ 2 * T ^ 2)) * ‖(x_T - x₀) - v_θ‖ ^ 2 := by
  rw [neg_log_isotropicGaussianPDFReal hσ, norm_sq_source_sub_modelPosteriorMean_one hT]; ring

/-- The **pointwise velocity-matching loss**
$\|(\mathbf{x}_T - \mathbf{x}_0) - \boldsymbol{\nu}_\theta(\mathbf{x}_t, t, \hat{\mathbf{y}})\|^2$
(`\label{prop:variational_info}`, `\label{training_loss}`, Eqs. 3 and 10). -/
def pointwiseVelocityLoss {YHat : Type*} (T : ℝ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (x₀ x_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) (yHat : YHat) : ℝ :=
  ‖(x_T - x₀) - ν_θ (flowTrajectory T x₀ x_T t) t yHat‖ ^ 2

/-- Definitional unfolding of `pointwiseVelocityLoss`. -/
lemma pointwiseVelocityLoss_def {YHat : Type*} (T : ℝ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (x₀ x_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) (yHat : YHat) :
    pointwiseVelocityLoss T ν_θ x₀ x_T t yHat =
      ‖(x_T - x₀) - ν_θ (flowTrajectory T x₀ x_T t) t yHat‖ ^ 2 := by
  rfl

/-- Pointwise velocity-matching loss is always nonnegative. -/
theorem pointwiseVelocityLoss_nonneg {YHat : Type*} (T : ℝ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (x₀ x_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) (yHat : YHat) :
    0 ≤ pointwiseVelocityLoss T ν_θ x₀ x_T t yHat :=
  sq_nonneg _

/-- Pointwise velocity-matching loss vanishes iff $\boldsymbol{\nu}_\theta = \mathbf{x}_T -
\mathbf{x}_0$. -/
@[simp, grind =]
theorem pointwiseVelocityLoss_eq_zero_iff {YHat : Type*} (T : ℝ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (x₀ x_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) (yHat : YHat) :
    pointwiseVelocityLoss T ν_θ x₀ x_T t yHat = 0 ↔
      ν_θ (flowTrajectory T x₀ x_T t) t yHat = x_T - x₀ := by
  rw [pointwiseVelocityLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- The **expected JSCGC velocity-matching loss**
$\mathcal{L}(\theta, \phi) = \mathbb{E}_{t, \mathbf{x}_0, \mathbf{x}_T}
\left[\|(\mathbf{x}_T - \mathbf{x}_0) -
\boldsymbol{\nu}_\theta(\mathbf{x}_t, t, \hat{\mathbf{y}})\|^2\right]$ (Eqs. 3 and 10). -/
def expectedVelocityLoss {Ω YHat : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)) (tStep : Ω → ℝ) (yHat : Ω → YHat) : ℝ :=
  ∫ ω, pointwiseVelocityLoss T ν_θ (X₀ ω) (X_T ω) (tStep ω) (yHat ω) ∂P

/-- Definitional unfolding of `expectedVelocityLoss`. -/
lemma expectedVelocityLoss_def {Ω YHat : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)) (tStep : Ω → ℝ) (yHat : Ω → YHat) :
    expectedVelocityLoss P T ν_θ X₀ X_T tStep yHat =
      ∫ ω, pointwiseVelocityLoss T ν_θ (X₀ ω) (X_T ω) (tStep ω) (yHat ω) ∂P := by
  rfl

/-- **Variational flow-matching loss identity** (Proposition 1, Eqs. 3 and 10): for $T \neq 0$,
$\sigma \neq 0$, and almost everywhere nonzero $t(\omega) \neq 0$, expected posterior isotropic
Gaussian KL divergence equals $\frac{1}{2\sigma^2 T^2}\mathcal{L}(\theta, \phi)$. -/
theorem expected_posterior_klDiv_eq_expectedVelocityLoss {Ω YHat : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {T σ : ℝ} (hT : T ≠ 0) (hσ : σ ≠ 0)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)) (tStep : Ω → ℝ) (yHat : Ω → YHat)
    (ht : ∀ᵐ ω ∂P, tStep ω ≠ 0) :
    (∫ ω, (klDiv
      (isotropicGaussian
        (truePosteriorMean (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (X₀ ω) (tStep ω)) σ)
      (isotropicGaussian
        (modelPosteriorMean T (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω))
          (ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (yHat ω)))
        σ)).toReal ∂P) =
      (1 / (2 * σ ^ 2 * T ^ 2)) * expectedVelocityLoss P T ν_θ X₀ X_T tStep yHat := by
  rw [expectedVelocityLoss_def, ← integral_const_mul]
  refine integral_congr_ae (ht.mono fun ω hω ↦ ?_)
  exact toReal_klDiv_posterior_isotropicGaussian hT hω hσ (X₀ ω) (X_T ω) _

/-- **Equivalence of expected posterior KL minimization and velocity-matching loss minimization**
(Proposition 1). -/
theorem expected_posterior_klDiv_le_iff_expectedVelocityLoss_le {Ω YHat : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {T σ : ℝ} (hT : T ≠ 0) (hσ : σ ≠ 0)
    (ν₁ ν₂ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)) (tStep : Ω → ℝ) (yHat₁ yHat₂ : Ω → YHat)
    (ht : ∀ᵐ ω ∂P, tStep ω ≠ 0) :
    (∫ ω, (klDiv
        (isotropicGaussian
          (truePosteriorMean (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (X₀ ω) (tStep ω)) σ)
        (isotropicGaussian
          (modelPosteriorMean T (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω))
            (ν₁ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (yHat₁ ω)))
          σ)).toReal ∂P) ≤
      (∫ ω, (klDiv
        (isotropicGaussian
          (truePosteriorMean (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (X₀ ω) (tStep ω)) σ)
        (isotropicGaussian
          (modelPosteriorMean T (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω))
            (ν₂ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (yHat₂ ω)))
          σ)).toReal ∂P) ↔
      expectedVelocityLoss P T ν₁ X₀ X_T tStep yHat₁ ≤
        expectedVelocityLoss P T ν₂ X₀ X_T tStep yHat₂ := by
  rw [expected_posterior_klDiv_eq_expectedVelocityLoss P hT hσ ν₁ X₀ X_T tStep yHat₁ ht,
    expected_posterior_klDiv_eq_expectedVelocityLoss P hT hσ ν₂ X₀ X_T tStep yHat₂ ht]
  exact mul_le_mul_iff_right₀
    (div_pos one_pos (mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hσ)) (sq_pos_of_ne_zero hT)))

/-- The **uniform-time expected JSCGC velocity-matching loss** over $t \in \{1, \dots, T\}$:
$\mathcal{L}(\theta, \phi) = \frac{1}{T} \sum_{t=1}^T \mathbb{E}_{\mathbf{x}_0, \mathbf{x}_T}
\left[\|(\mathbf{x}_T - \mathbf{x}_0) -
\boldsymbol{\nu}_\theta(\mathbf{x}_t, t, \hat{\mathbf{y}})\|^2\right]$. -/
def uniformTimeExpectedVelocityLoss {Ω YHat : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)) (yHat : Ω → YHat) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
    ∫ ω, pointwiseVelocityLoss (T : ℝ) ν_θ (X₀ ω) (X_T ω) (t : ℝ) (yHat ω) ∂P

/-- Definitional unfolding of `uniformTimeExpectedVelocityLoss`. -/
lemma uniformTimeExpectedVelocityLoss_def {Ω YHat : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ) (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)) (yHat : Ω → YHat) :
    uniformTimeExpectedVelocityLoss P T ν_θ X₀ X_T yHat =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, pointwiseVelocityLoss (T : ℝ) ν_θ (X₀ ω) (X_T ω) (t : ℝ) (yHat ω) ∂P := by
  rfl

/-- **Product-measure identification of `uniformTimeExpectedVelocityLoss`**: drawing $t$ uniformly
from $\{1, \dots, T\}$ independently of `(X₀, X_T, yHat) ~ P` recovers `expectedVelocityLoss` on
`(PMF.uniformFintype (Fin T)).toMeasure.prod P`. -/
theorem uniformTimeExpectedVelocityLoss_eq_expectedVelocityLoss {Ω YHat : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {T : ℕ} [NeZero T]
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)) (yHat : Ω → YHat)
    (hint : ∀ k : Fin T, Integrable (fun ω ↦
      pointwiseVelocityLoss (T : ℝ) ν_θ (X₀ ω) (X_T ω) ((k : ℕ) + 1 : ℝ) (yHat ω)) P) :
    uniformTimeExpectedVelocityLoss P T ν_θ X₀ X_T yHat =
      expectedVelocityLoss ((PMF.uniformFintype (Fin T)).toMeasure.prod P) (T : ℝ) ν_θ
        (fun p ↦ X₀ p.2) (fun p ↦ X_T p.2) (fun p ↦ ((p.1 : ℕ) + 1 : ℝ)) (fun p ↦ yHat p.2) := by
  let μT : Measure (Fin T) := (PMF.uniformFintype (Fin T)).toMeasure
  let f : Fin T → Ω → ℝ := fun k ω ↦
    pointwiseVelocityLoss (T : ℝ) ν_θ (X₀ ω) (X_T ω) ((k : ℕ) + 1 : ℝ) (yHat ω)
  have hind : ∀ k : Fin T, Integrable (({k} ×ˢ Set.univ).indicator (fun p : Fin T × Ω ↦ f k p.2))
      (μT.prod P) := fun k ↦ by
    have hcomp : Integrable (fun p : Fin T × Ω ↦ f k p.2) (μT.prod P) := by
      rw [integrable_prod_iff (hint k).aestronglyMeasurable.comp_snd]
      exact ⟨Filter.Eventually.of_forall fun _ ↦ hint k,
        by simpa only using integrable_const (∫ y, ‖f k y‖ ∂P)⟩
    exact hcomp.indicator ((measurableSet_singleton k).prod MeasurableSet.univ)
  have hprod_int : Integrable (fun p : Fin T × Ω ↦ f p.1 p.2) (μT.prod P) :=
    (integrable_finset_sum' Finset.univ fun k _ ↦ hind k).congr
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only
        rw [Finset.sum_eq_single p.1]
        · simp [Set.indicator]
        · intro k _ hk; simp [Set.indicator, hk.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim)
  rw [expectedVelocityLoss_def, integral_prod _ hprod_int, integral_fintype Integrable.of_finite]
  have hsum_fin : (∑ k : Fin T, (μT.real {k}) • ∫ ω, f k ω ∂P) =
      (1 / (T : ℝ)) * ∑ k : Fin T, ∫ ω, f k ω ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hreal : μT.real {k} = 1 / (T : ℝ) := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
        PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        one_div]
    rw [smul_eq_mul, hreal]
  rw [hsum_fin, uniformTimeExpectedVelocityLoss_def]
  congr 1
  refine Finset.sum_bij (fun (t : ℕ) ht ↦ (⟨t - 1, by have := Finset.mem_Icc.mp ht; omega⟩ : Fin T))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      have := Finset.mem_Icc.mp ht₁; have := Finset.mem_Icc.mp ht₂
      have hv := congrArg Fin.val h; dsimp only at hv; omega)
    (fun k _ ↦ ⟨k.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
    (fun t ht ↦ by
      have h1 := Finset.mem_Icc.mp ht
      have hcast : ((t - 1 : ℕ) + 1 : ℝ) = (t : ℝ) := by exact_mod_cast Nat.sub_add_cancel h1.1
      dsimp only [f]; rw [hcast])

/-- **End-to-end Proposition 1 identity** (`\label{prop:variational_info}`, `\label{KL_divergence}`,
`\label{training_loss}`, Eqs. 3, 4, 7, 10): for $T \ge 1$ and $\sigma \neq 0$, the sum of the
$t = 1$ expected isotropic Gaussian reconstruction negative log-density and the $t = 2, \dots, T$
expected isotropic Gaussian posterior KL divergences equals
$\frac{m}{2}\log(2\pi\sigma^2) + \frac{1}{2\sigma^2 T}\mathcal{L}(\theta, \phi)$. -/
theorem recon_add_sum_posterior_klDiv_eq_uniformTimeExpectedVelocityLoss {Ω YHat : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {T : ℕ} (hT : 1 ≤ T)
    {σ : ℝ} (hσ : σ ≠ 0)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)) (yHat : Ω → YHat)
    (hint₁ : Integrable (fun ω ↦
      pointwiseVelocityLoss (T : ℝ) ν_θ (X₀ ω) (X_T ω) 1 (yHat ω)) P) :
    (∫ ω, -Real.log (isotropicGaussianPDFReal
        (modelPosteriorMean (T : ℝ) (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) 1)
          (ν_θ (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) 1) 1 (yHat ω))) σ (X₀ ω)) ∂P) +
      ∑ t ∈ Finset.Icc 2 T,
        ∫ ω, (klDiv
          (isotropicGaussian
            (truePosteriorMean (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t) (X₀ ω) t) σ)
          (isotropicGaussian
            (modelPosteriorMean (T : ℝ) (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t)
              (ν_θ (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t) t (yHat ω))) σ)).toReal ∂P =
      ((m : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) +
        (1 / (2 * σ ^ 2 * (T : ℝ))) * uniformTimeExpectedVelocityLoss P T ν_θ X₀ X_T yHat := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrecon :
      (∫ ω, -Real.log (isotropicGaussianPDFReal
        (modelPosteriorMean (T : ℝ) (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) 1)
          (ν_θ (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) 1) 1 (yHat ω))) σ (X₀ ω)) ∂P) =
      ((m : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) +
        (1 / (2 * σ ^ 2 * (T : ℝ) ^ 2)) *
          ∫ ω, pointwiseVelocityLoss (T : ℝ) ν_θ (X₀ ω) (X_T ω) 1 (yHat ω) ∂P := by
    have hpt : (fun ω ↦ -Real.log (isotropicGaussianPDFReal
        (modelPosteriorMean (T : ℝ) (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) 1)
          (ν_θ (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) 1) 1 (yHat ω))) σ (X₀ ω))) =
        fun ω ↦ ((m : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) +
          (1 / (2 * σ ^ 2 * (T : ℝ) ^ 2)) *
            pointwiseVelocityLoss (T : ℝ) ν_θ (X₀ ω) (X_T ω) 1 (yHat ω) :=
      funext fun ω ↦ by
        rw [pointwiseVelocityLoss_def]
        exact neg_log_isotropicGaussianPDFReal_recon hT_ne hσ (X₀ ω) (X_T ω) _
    rw [hpt, integral_add (integrable_const _) (hint₁.const_mul _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  have hpost :
      (∑ t ∈ Finset.Icc 2 T,
        ∫ ω, (klDiv
          (isotropicGaussian
            (truePosteriorMean (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t) (X₀ ω) t) σ)
          (isotropicGaussian
            (modelPosteriorMean (T : ℝ) (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t)
              (ν_θ (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t) t (yHat ω))) σ)).toReal ∂P) =
      (1 / (2 * σ ^ 2 * (T : ℝ) ^ 2)) * ∑ t ∈ Finset.Icc 2 T,
        ∫ ω, pointwiseVelocityLoss (T : ℝ) ν_θ (X₀ ω) (X_T ω) (t : ℝ) (yHat ω) ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ht).1; omega)
    exact expected_posterior_klDiv_eq_expectedVelocityLoss P hT_ne hσ ν_θ X₀ X_T
      (fun _ ↦ (t : ℝ)) yHat (Filter.Eventually.of_forall fun _ ↦ ht_ne)
  have hIcc : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hrecon, hpost, add_assoc, ← mul_add, uniformTimeExpectedVelocityLoss_def, hIcc,
    Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 T), Nat.cast_one]
  ring

/-- **End-to-end Proposition 1 minimization equivalence** (`\label{prop:variational_info}`,
Eqs. 3, 4, 7, 10): minimizing the sum of the $t = 1$ Gaussian reconstruction term and the
$t = 2, \dots, T$ Gaussian posterior KL terms in Eq. (4) is strictly equivalent to minimizing
`uniformTimeExpectedVelocityLoss` $\mathcal{L}(\theta, \phi)$. -/
theorem recon_add_sum_posterior_klDiv_le_iff_uniformTimeExpectedVelocityLoss_le {Ω YHat : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {T : ℕ} (hT : 1 ≤ T)
    {σ : ℝ} (hσ : σ ≠ 0)
    (ν₁ ν₂ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)) (yHat₁ yHat₂ : Ω → YHat)
    (hint₁ : Integrable (fun ω ↦
      pointwiseVelocityLoss (T : ℝ) ν₁ (X₀ ω) (X_T ω) 1 (yHat₁ ω)) P)
    (hint₂ : Integrable (fun ω ↦
      pointwiseVelocityLoss (T : ℝ) ν₂ (X₀ ω) (X_T ω) 1 (yHat₂ ω)) P) :
    ((∫ ω, -Real.log (isotropicGaussianPDFReal
        (modelPosteriorMean (T : ℝ) (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) 1)
          (ν₁ (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) 1) 1 (yHat₁ ω))) σ (X₀ ω)) ∂P) +
      ∑ t ∈ Finset.Icc 2 T,
        ∫ ω, (klDiv
          (isotropicGaussian
            (truePosteriorMean (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t) (X₀ ω) t) σ)
          (isotropicGaussian
            (modelPosteriorMean (T : ℝ) (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t)
              (ν₁ (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t) t (yHat₁ ω))) σ)).toReal ∂P) ≤
    ((∫ ω, -Real.log (isotropicGaussianPDFReal
        (modelPosteriorMean (T : ℝ) (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) 1)
          (ν₂ (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) 1) 1 (yHat₂ ω))) σ (X₀ ω)) ∂P) +
      ∑ t ∈ Finset.Icc 2 T,
        ∫ ω, (klDiv
          (isotropicGaussian
            (truePosteriorMean (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t) (X₀ ω) t) σ)
          (isotropicGaussian
            (modelPosteriorMean (T : ℝ) (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t)
              (ν₂ (flowTrajectory (T : ℝ) (X₀ ω) (X_T ω) t) t (yHat₂ ω))) σ)).toReal ∂P) ↔
      uniformTimeExpectedVelocityLoss P T ν₁ X₀ X_T yHat₁ ≤
        uniformTimeExpectedVelocityLoss P T ν₂ X₀ X_T yHat₂ := by
  rw [recon_add_sum_posterior_klDiv_eq_uniformTimeExpectedVelocityLoss P hT hσ ν₁ X₀ X_T yHat₁
      hint₁,
    recon_add_sum_posterior_klDiv_eq_uniformTimeExpectedVelocityLoss P hT hσ ν₂ X₀ X_T yHat₂
      hint₂,
    add_le_add_iff_left]
  exact mul_le_mul_iff_right₀
    (div_pos one_pos
      (mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hσ)) (Nat.cast_pos.mpr (by omega))))

end IsotropicGaussianKL

end Papers.arxiv_2601_12808
end
