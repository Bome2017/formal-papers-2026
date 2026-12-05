module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Xun Yu Zhou, "Image AID via
   continuous-time reinforcement learning", arXiv:2605.13010 (v2),
   https://arxiv.org/abs/2605.13010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13010.GaussianBridge
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Amortized Actor–Critic Algorithm and Concrete Verification for AID

This module formalizes the continuous-time actor–critic parameterization, Gaussian log-policy
score identity, time-discretized temporal-difference residual, and stochastic-approximation
updates from Section 4 (`sec:algorithm`, `eq:critic_update`, `eq:actor_update`, `alg:aid`) of
Huang and Zhou (`arXiv:2605.13010v2`), together with an explicit closed-form quadratic diffusion
guidance realization verifying joint satisfiability of the HJB and bridge hypotheses.

## Main declarations

* `Papers.arxiv_2605_13010.criticParam`, `Papers.arxiv_2605_13010.actorMean`, and
  `Papers.arxiv_2605_13010.actorGaussianPolicy`: centered neural critic
  $\hat V^\theta(t, x; \xi) = NN^\theta(t, x, \xi) - \lambda t$, deterministic actor mean
  $\hat\mu^\phi(t, x; \xi) = NN^\phi(t, x, \xi)$, and Gaussian exploration policy
  $\hat\pi^{(\lambda), \phi}(\cdot \mid t, x; \xi)$.
* `Papers.arxiv_2605_13010.gradient_log_gaussianPDF_mean` and
  `Papers.arxiv_2605_13010.gradient_log_actorPolicy_param`: exact Gaussian log-likelihood
  score identity
  $\partial_\phi \log \hat\pi^{(\lambda), \phi}(A \mid t, x; \xi) =
  \frac{\beta d}{2\lambda}(\partial_\phi \hat\mu^\phi(t, x; \xi))^\top(A - \hat\mu^\phi(t, x; \xi))$
  and zero-mean exploration property.
* `Papers.arxiv_2605_13010.TimeGrid`, `Papers.arxiv_2605_13010.tdResidual`,
  `Papers.arxiv_2605_13010.criticUpdate`, and `Papers.arxiv_2605_13010.actorUpdate`:
  time grid $0 = t_0 < \cdots < t_K = T$, one-step residual $\delta_{n, k}$, telescoping identity,
  and coupled actor–critic parameter updates.
* `Papers.arxiv_2605_13010.quadValue`, `Papers.arxiv_2605_13010.quadValue_isClassicalDetHJB`,
  and `Papers.arxiv_2605_13010.quadOptimalFeedback_isAdmissible`: explicit non-degenerate
  closed-form quadratic AID control instance inhabiting `IsClassicalDetHJB`,
  `IsClassicalAuxHJB`, `IsAdmissibleControl`, `value_shift`, and `policy_sufficiency`.

## Source correspondence

* Section 4 (`sec:algorithm`, `eq:critic_update`, `eq:actor_update`, `alg:aid`) of
  `main.tex` (`arXiv:2605.13010v2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Gradient Matrix

namespace Papers.arxiv_2605_13010

section GaussianLogScore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Centered neural critic parameterization `V̂^θ(t, x; ξ) := NN^θ(t, x, ξ) - λ t`. -/
def criticParam {θ : Type*}
    (nnV : θ → ℝ → EuclideanSpace ℝ ι → ObservableInput ι → ℝ)
    (lam : ℝ) (theta : θ) (t : ℝ) (x : EuclideanSpace ℝ ι)
    (ξ : ObservableInput ι) : ℝ :=
  nnV theta t x ξ - lam * t

/-- Deterministic actor mean parameterization `μ̂^φ(t, x; ξ) := NN^φ(t, x, ξ)`. -/
def actorMean {φ : Type*}
    (nnMu : φ → ℝ → EuclideanSpace ℝ ι → ObservableInput ι → EuclideanSpace ℝ ι)
    (phi : φ) (t : ℝ) (x : EuclideanSpace ℝ ι)
    (ξ : ObservableInput ι) : EuclideanSpace ℝ ι :=
  nnMu phi t x ξ

/-- Parameterized Gaussian exploration policy
`π̂^{(λ), φ}(· | t, x; ξ) := 𝒩(μ̂^φ(t, x; ξ), (2λ / (β d)) I)`. -/
def actorGaussianPolicy {φ : Type*}
    (nnMu : φ → ℝ → EuclideanSpace ℝ ι → ObservableInput ι → EuclideanSpace ℝ ι)
    (β lam : ℝ) (phi : φ) (t : ℝ) (x : EuclideanSpace ℝ ι)
    (ξ : ObservableInput ι) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (actorMean nnMu phi t x ξ) (auxCovMatrix β lam)

/-- Inverse of the isotropic exploration covariance matrix:
`((2λ / (β d)) I)⁻¹ = ((β d) / (2λ)) I`. -/
theorem auxCovMatrix_inv [Nonempty ι] {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    (auxCovMatrix (ι := ι) β lam)⁻¹ =
      ((β * Fintype.card ι) / (2 * lam)) • (1 : Matrix ι ι ℝ) := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : (2 * lam) / (β * Fintype.card ι) ≠ 0 := by positivity
  rw [auxCovMatrix_def]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
  have hprod : ((2 * lam) / (β * Fintype.card ι)) * ((β * Fintype.card ι) / (2 * lam)) = 1 := by
    field_simp [hβ.ne', hlam.ne', hd]
  rw [hprod, one_smul]

/-- Closed-form log-density of the Gaussian exploration policy
`𝒩(m, (2λ / (β d)) I)` evaluated at `A`:
`log p(A | m) = log((2π)^(-d/2) det(Σ)^(-1/2)) - (β d / (4λ)) ‖A - m‖^2`. -/
theorem log_multivariateGaussianPDFReal_auxCov [Nonempty ι]
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (m A : EuclideanSpace ℝ ι) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal m (auxCovMatrix β lam) A) =
      Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2)) -
      ((β * Fintype.card ι) / (4 * lam)) * ‖A - m‖ ^ 2 := by
  have hdet : 0 < (auxCovMatrix (ι := ι) β lam).det := (auxCovMatrix_posDef hβ hlam).det_pos
  have hpref_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2) := by positivity
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hlin : Matrix.toEuclideanLin ((auxCovMatrix (ι := ι) β lam)⁻¹) (A - m) =
      ((β * Fintype.card ι) / (2 * lam)) • (A - m) := by
    ext i
    simp [auxCovMatrix_inv hβ hlam]
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq,
    Real.log_mul hpref_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hβ.ne', hlam.ne', hd]
  ring

omit [DecidableEq ι] in
private lemma hasFDerivAt_norm_sq_euc (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z :=
  ((hasFDerivAt_id z).norm_sq).congr_fderiv (by ext v; simp)

/-- Gradient of the Gaussian log-likelihood with respect to the mean `m`:
`∇_m log p(A | m) = (β d / (2λ)) (A - m)`. -/
theorem gradient_log_gaussianPDF_mean [Nonempty ι]
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (m A : EuclideanSpace ℝ ι) :
    gradient (fun m' ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m' (auxCovMatrix β lam) A)) m =
      ((β * Fintype.card ι) / (2 * lam)) • (A - m) := by
  have heq : (fun m' ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m' (auxCovMatrix β lam) A)) =
      fun m' ↦ Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2)) -
        ((β * Fintype.card ι) / (4 * lam)) * ‖A - m'‖ ^ 2 := by
    ext m'
    exact log_multivariateGaussianPDFReal_auxCov hβ hlam m' A
  rw [heq]
  have hnorm_fd : HasFDerivAt (fun m' : EuclideanSpace ℝ ι ↦ ‖A - m'‖ ^ 2)
      ((-2 : ℝ) • (innerSL ℝ (A - m))) m := by
    have hsub : HasFDerivAt (fun m' : EuclideanSpace ℝ ι ↦ A - m')
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) m :=
      ((hasFDerivAt_const A m).sub (hasFDerivAt_id m)).congr_fderiv (by ext v; simp)
    have hcomp := (hasFDerivAt_norm_sq_euc (A - m)).comp m hsub
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, inner_neg_right]
    ring
  have hfd : HasFDerivAt (fun m' : EuclideanSpace ℝ ι ↦
      Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2)) -
        ((β * Fintype.card ι) / (4 * lam)) * ‖A - m'‖ ^ 2)
      (-(((β * Fintype.card ι) / (4 * lam)) • ((-2 : ℝ) • (innerSL ℝ (A - m))))) m := by
    refine ((hasFDerivAt_const
      (Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2))) m).sub
      (hnorm_fd.const_mul ((β * Fintype.card ι) / (4 * lam)))).congr_fderiv ?_
    ext v
    simp
  unfold gradient
  rw [hfd.fderiv]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
  simp only [LinearIsometryEquiv.apply_symm_apply]
  ext v
  rw [InnerProductSpace.toDual_apply_apply]
  simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    RCLike.conj_to_real]
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hβ.ne', hlam.ne', hd]
  ring

/-- **Score identity (Section 4)**: for a differentiable actor parameterization `φ ↦ μ(φ)` with
derivative `Dμ` at `φ`, the policy-gradient score of `log π̂^{(λ), φ}(A | t, x; ξ)` satisfies
`∂_φ log π̂^{(λ), φ}(A | t, x; ξ) = (β d / (2λ)) (∂_φ μ̂^φ(t, x; ξ))ᵀ (A - μ̂^φ(t, x; ξ))`. -/
theorem gradient_log_actorPolicy_param [Nonempty ι]
    {κ : Type*} [Fintype κ]
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {μ : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {Dμ : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    {phi : EuclideanSpace ℝ κ} (hμ : HasFDerivAt μ Dμ phi)
    (A : EuclideanSpace ℝ ι) :
    gradient (fun phi' ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ phi') (auxCovMatrix β lam) A))
      phi =
      ((β * Fintype.card ι) / (2 * lam)) • Dμ.adjoint (A - μ phi) := by
  have heq : (fun phi' ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ phi') (auxCovMatrix β lam) A)) =
      (fun m' ↦ Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2)) -
        ((β * Fintype.card ι) / (4 * lam)) * ‖A - m'‖ ^ 2) ∘ μ := by
    ext phi'
    exact log_multivariateGaussianPDFReal_auxCov hβ hlam (μ phi') A
  have houter_grad := gradient_log_gaussianPDF_mean hβ hlam (μ phi) A
  have heq_outer : (fun m' ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m' (auxCovMatrix β lam) A)) =
      fun m' ↦ Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2)) -
        ((β * Fintype.card ι) / (4 * lam)) * ‖A - m'‖ ^ 2 := by
    ext m'
    exact log_multivariateGaussianPDFReal_auxCov hβ hlam m' A
  have houter_diff : DifferentiableAt ℝ (fun m' ↦
      Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2)) -
        ((β * Fintype.card ι) / (4 * lam)) * ‖A - m'‖ ^ 2) (μ phi) := by
    refine (differentiableAt_const _).sub ((differentiableAt_const _).mul ?_)
    exact ((hasFDerivAt_norm_sq_euc (A - μ phi)).comp (μ phi)
      ((hasFDerivAt_const A (μ phi)).sub (hasFDerivAt_id (μ phi)))).differentiableAt
  have hchain : HasFDerivAt
      ((fun m' ↦ Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2)) -
        ((β * Fintype.card ι) / (4 * lam)) * ‖A - m'‖ ^ 2) ∘ μ)
      ((fderiv ℝ (fun m' ↦ Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2)) -
        ((β * Fintype.card ι) / (4 * lam)) * ‖A - m'‖ ^ 2) (μ phi)).comp Dμ) phi :=
    houter_diff.hasFDerivAt.comp phi hμ
  rw [heq]
  unfold gradient
  rw [hchain.fderiv]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).injective
  simp only [LinearIsometryEquiv.apply_symm_apply]
  ext v
  have hinner : fderiv ℝ (fun m' ↦ Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (auxCovMatrix (ι := ι) β lam).det ^ (-(1 : ℝ) / 2)) -
      ((β * Fintype.card ι) / (4 * lam)) * ‖A - m'‖ ^ 2) (μ phi) (Dμ v) =
      ⟪((β * Fintype.card ι) / (2 * lam)) • (A - μ phi), Dμ v⟫ := by
    rw [← houter_grad, heq_outer]
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply]
  rw [ContinuousLinearMap.comp_apply, hinner, inner_smul_left (𝕜 := ℝ), RCLike.conj_to_real,
    ← ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.toDual_apply_apply,
    inner_smul_left (𝕜 := ℝ), RCLike.conj_to_real]

/-- Unbiasedness (zero expectation) of the Gaussian policy score under
`A ~ 𝒩(m, (2λ / (β d)) I)` (Section 4). -/
theorem integral_gaussian_score_eq_zero (β lam : ℝ) (m : EuclideanSpace ℝ ι) :
    ∫ a, ((β * Fintype.card ι) / (2 * lam)) • (a - m)
      ∂(ProbabilityTheory.multivariateGaussian m (auxCovMatrix β lam)) = 0 := by
  let P := ProbabilityTheory.multivariateGaussian m (auxCovMatrix β lam)
  have hid : Integrable (fun a : EuclideanSpace ℝ ι ↦ a) P := IsGaussian.integrable_id (μ := P)
  change ∫ a, ((β * Fintype.card ι) / (2 * lam)) • (a - m) ∂P = 0
  rw [integral_smul, integral_sub hid (integrable_const m)]
  dsimp only [P]
  rw [ProbabilityTheory.integral_id_multivariateGaussian, integral_const]
  simp

end GaussianLogScore

section ActorCriticUpdates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Discretized time grid `0 = t_0 < t_1 < ... < t_K = T` for Algorithm `alg:aid`. -/
structure TimeGrid (K : ℕ) (T : ℝ) where
  /-- Grid points `t_0, ..., t_K`. -/
  point : Fin (K + 1) → ℝ
  /-- Initial grid time `t_0 = 0`. -/
  zero_eq : point 0 = 0
  /-- Terminal grid time `t_K = T`. -/
  last_eq : point (Fin.last K) = T
  /-- Strict monotonicity `t_k < t_{k+1}`. -/
  strictMono : StrictMono point

/-- Step size `Δt_k := t_{k+1} - t_k` on a `TimeGrid K T`. -/
def TimeGrid.step {K : ℕ} {T : ℝ} (grid : TimeGrid K T) (k : Fin K) : ℝ :=
  grid.point k.succ - grid.point k.castSucc

/-- Terminal-anchored critic sequence `V̂_{n, k}` along a discrete rollout `X_{n, 0..K}`:
`V̂_{n, k} = V̂^{θ_n}(t_k, X_{n, k}; ξ_n)` for `k < K` and `V̂_{n, K} = Ψ(X_{n, K}; ζ_n) - λ T`
at `k = K` (Section 4). -/
def gridCriticVal {K : ℕ} {T : ℝ} (grid : TimeGrid K T)
    (vHat : ℝ → EuclideanSpace ℝ ι → ObservableInput ι → ℝ)
    (αVis αHole lam : ℝ) (ζ : SupervisedTuple ι)
    (states : Fin (K + 1) → EuclideanSpace ℝ ι) (j : Fin (K + 1)) : ℝ :=
  if j = Fin.last K then
    terminalLoss αVis αHole ζ (states (Fin.last K)) - lam * T
  else
    vHat (grid.point j) (states j) ζ.input

/-- One-step temporal-difference residual
`δ_{n, k} := V̂_{n, k+1} - V̂_{n, k} + (β / 2) ‖A_{n, k}‖^2 Δt_k` (Section 4). -/
def tdResidual {K : ℕ} {T : ℝ} (grid : TimeGrid K T)
    (vHat : ℝ → EuclideanSpace ℝ ι → ObservableInput ι → ℝ)
    (αVis αHole β lam : ℝ) (ζ : SupervisedTuple ι)
    (states : Fin (K + 1) → EuclideanSpace ℝ ι)
    (actions : Fin K → EuclideanSpace ℝ ι) (k : Fin K) : ℝ :=
  gridCriticVal grid vHat αVis αHole lam ζ states k.succ -
    gridCriticVal grid vHat αVis αHole lam ζ states k.castSucc +
    (β / 2) * ‖actions k‖ ^ 2 * grid.step k

private lemma fin_sum_sub_succ : ∀ {K : ℕ} (f : Fin (K + 1) → ℝ),
    ∑ k : Fin K, (f k.succ - f k.castSucc) = f (Fin.last K) - f 0
  | 0, f => by simp
  | K + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ]
    rw [fin_sum_sub_succ (fun j : Fin (K + 1) ↦ f j.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Telescoping sum of one-step TD residuals over `k = 0, ..., K - 1` when `0 < K`. -/
theorem sum_tdResidual_eq {K : ℕ} (hK : 0 < K) {T : ℝ} (grid : TimeGrid K T)
    (vHat : ℝ → EuclideanSpace ℝ ι → ObservableInput ι → ℝ)
    (αVis αHole β lam : ℝ) (ζ : SupervisedTuple ι)
    (states : Fin (K + 1) → EuclideanSpace ℝ ι)
    (actions : Fin K → EuclideanSpace ℝ ι) :
    ∑ k : Fin K, tdResidual grid vHat αVis αHole β lam ζ states actions k =
      (terminalLoss αVis αHole ζ (states (Fin.last K)) - lam * T) -
        vHat 0 (states 0) ζ.input +
        ∑ k : Fin K, (β / 2) * ‖actions k‖ ^ 2 * grid.step k := by
  unfold tdResidual
  rw [Finset.sum_add_distrib, fin_sum_sub_succ]
  unfold gridCriticVal
  have hzero_ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  simp [hzero_ne, grid.zero_eq]

/-- Critic stochastic-approximation update (`eq:critic_update`):
`θ_{n+1} = θ_n + a_n^c ∑_{k=0}^{K-1} δ_{n, k} ∂_θ V̂^{θ_n}(t_k, X_{n, k}; ξ_n)`. -/
def criticUpdate {K : ℕ} {T : ℝ} {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (grid : TimeGrid K T)
    (vHat : ℝ → EuclideanSpace ℝ ι → ObservableInput ι → ℝ)
    (gradTheta : ℝ → EuclideanSpace ℝ ι → ObservableInput ι → Θ)
    (αVis αHole β lam stepC : ℝ) (ζ : SupervisedTuple ι)
    (states : Fin (K + 1) → EuclideanSpace ℝ ι)
    (actions : Fin K → EuclideanSpace ℝ ι) (theta : Θ) : Θ :=
  theta + stepC • ∑ k : Fin K,
    tdResidual grid vHat αVis αHole β lam ζ states actions k •
      gradTheta (grid.point k.castSucc) (states k.castSucc) ζ.input

/-- Actor stochastic-approximation update (`eq:actor_update`):
`φ_{n+1} = φ_n - a_n^a ∑_{k=0}^{K-1} δ_{n, k} ∂_φ log π̂^{(λ), φ_n}(A_{n, k} | t_k, X_{n, k}; ξ_n)`.
-/
def actorUpdate {K : ℕ} {T : ℝ} {Φ : Type*} [AddCommGroup Φ] [Module ℝ Φ]
    (grid : TimeGrid K T)
    (vHat : ℝ → EuclideanSpace ℝ ι → ObservableInput ι → ℝ)
    (scorePhi : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ObservableInput ι → Φ)
    (αVis αHole β lam stepA : ℝ) (ζ : SupervisedTuple ι)
    (states : Fin (K + 1) → EuclideanSpace ℝ ι)
    (actions : Fin K → EuclideanSpace ℝ ι) (phi : Φ) : Φ :=
  phi - stepA • ∑ k : Fin K,
    tdResidual grid vHat αVis αHole β lam ζ states actions k •
      scorePhi (grid.point k.castSucc) (states k.castSucc) (actions k) ζ.input

end ActorCriticUpdates

section ConcreteRealization

/-- Closed-form quadratic deterministic value function
`V(t, x) = (1 / (2 (1 + T - t))) ‖x‖^2` on `t ≤ T` for zero-drift diffusion (`b = 0`),
`β = 1`, and terminal objective `Ψ̄(x) = (1 / 2) ‖x‖^2`. -/
def quadValue {ι : Type*} [Fintype ι] (T t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / (2 * (1 + T - t))) * ‖x‖ ^ 2

/-- Verification that `quadValue T` is a genuine non-trivial classical solution of the
deterministic HJB equation `IsClassicalDetHJB` for zero drift `b = 0`, `β = 1`, and
`Ψ̄(x) = (1 / 2) ‖x‖^2` whenever `0 ≤ T`. -/
theorem quadValue_isClassicalDetHJB {ι : Type*} [Fintype ι] {T : ℝ} (_hT : 0 ≤ T) :
    IsClassicalDetHJB (fun (_ : ℝ) (_ : EuclideanSpace ℝ ι) ↦ (0 : EuclideanSpace ℝ ι))
      (fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) T 1 (quadValue T) := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < 1 + T - t := fun t ht ↦ by linarith [ht.1, ht.2]
  have hne : ∀ t ∈ Icc (0 : ℝ) T, 1 + T - t ≠ 0 := fun t ht ↦ (hpos t ht).ne'
  have hcoeff_deriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun s ↦ 1 / (2 * (1 + T - s))) (1 / (2 * (1 + T - t) ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ 2 * (1 + T - s)) (-2) t := by
      have hsub : HasDerivAt (fun s ↦ 1 + T - s) (-1) t :=
        (hasDerivAt_id t).const_sub (1 + T)
      simpa using hsub.const_mul 2
    have h2 := (hasDerivAt_const t (1 : ℝ)).div h1 (mul_ne_zero two_ne_zero (hne t ht))
    refine h2.congr_deriv ?_
    field_simp [hne t ht]
    ring
  have htime : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ ι,
      timeDeriv (quadValue T) t x = (1 / (2 * (1 + T - t) ^ 2)) * ‖x‖ ^ 2 := by
    intro t ht x
    rw [timeDeriv_def]
    have hd : HasDerivAt (fun s ↦ quadValue T s x)
        ((1 / (2 * (1 + T - t) ^ 2)) * ‖x‖ ^ 2) t := by
      unfold quadValue
      exact (hcoeff_deriv t ht).mul_const (‖x‖ ^ 2)
    exact hd.deriv
  have hgrad : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ ι,
      spaceGrad (quadValue T) t x = (1 / (1 + T - t)) • x := by
    intro t x
    rw [spaceGrad_def]
    unfold quadValue gradient
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (1 / (2 * (1 + T - t))) * ‖y‖ ^ 2)
        ((1 / (2 * (1 + T - t))) • ((2 : ℝ) • innerSL ℝ x)) x :=
      ((hasFDerivAt_norm_sq_euc x).const_mul (1 / (2 * (1 + T - t))))
    rw [hfd.fderiv]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
    simp only [LinearIsometryEquiv.apply_symm_apply]
    ext v
    rw [InnerProductSpace.toDual_apply_apply]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    rw [one_div, mul_inv, mul_right_comm (2 : ℝ)⁻¹, inv_mul_cancel_left₀ two_ne_zero,
      mul_comm, one_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [isClassicalValueReg_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht x
      have hc : DifferentiableAt ℝ ((fun s ↦ 1 / (2 * (1 + T - s))) ∘ Prod.fst) (t, x) :=
        (hcoeff_deriv t ht).differentiableAt.comp (t, x) differentiableAt_fst
      have hn : DifferentiableAt ℝ ((fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ∘ Prod.snd) (t, x) :=
        ((hasFDerivAt_norm_sq_euc x).comp (t, x)
          (differentiableAt_snd (𝕜 := ℝ)).hasFDerivAt).differentiableAt
      exact hc.mul hn
    · have hfst : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1)
          (Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ ι))) :=
        continuousOn_fst
      have hsnd : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.2)
          (Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ ι))) :=
        continuousOn_snd
      have hdenom : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ 1 + T - p.1)
          (Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ ι))) :=
        continuousOn_const.sub hfst
      refine (((continuousOn_const (c := (1 : ℝ))).div
          ((hdenom.pow 2).mul (continuousOn_const (c := (2 : ℝ))))
          (fun p hp ↦ mul_ne_zero (pow_ne_zero 2 (hne p.1 hp.1)) two_ne_zero)).mul
        (hsnd.norm.pow 2)).congr fun p hp ↦ ?_
      rw [htime p.1 hp.1 p.2]
      simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · have hfst : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1)
          (Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ ι))) :=
        continuousOn_fst
      have hsnd : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.2)
          (Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ ι))) :=
        continuousOn_snd
      have hdenom : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ 1 + T - p.1)
          (Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ ι))) :=
        continuousOn_const.sub hfst
      refine (((continuousOn_const (c := (1 : ℝ))).div hdenom
          (fun p hp ↦ hne p.1 hp.1)).smul hsnd).congr fun p _ ↦ ?_
      rw [hgrad p.1 p.2]
      rfl
  · intro t ht x
    rw [sInf_range_detHamiltonian zero_lt_one, htime t ht x, hgrad t x, inner_zero_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have ht_ne : 1 + T - t ≠ 0 := hne t ht
    field_simp [ht_ne]
    ring
  · intro x
    unfold quadValue
    ring

/-- Admissibility of the optimal quadratic feedback guidance
`u*(t, x) = -(1 / (1 + T - t)) • x` under zero drift `b = 0` and `0 ≤ T`, with unique
closed-loop trajectory `r ↦ ((1 + T - r) / (1 + T - t)) • x`. -/
theorem quadOptimalFeedback_isAdmissible {ι : Type*} [Fintype ι] {T : ℝ} (_hT : 0 ≤ T) :
    IsAdmissibleControl (fun (_ : ℝ) (_ : EuclideanSpace ℝ ι) ↦ (0 : EuclideanSpace ℝ ι)) T
      (detOptimalFeedback 1 (quadValue T)) := by
  have hpos : ∀ r ∈ Icc (0 : ℝ) T, 0 < 1 + T - r := fun r hr ↦ by linarith [hr.1, hr.2]
  have hne : ∀ r ∈ Icc (0 : ℝ) T, 1 + T - r ≠ 0 := fun r hr ↦ (hpos r hr).ne'
  have hu_eq : ∀ r : ℝ, ∀ y : EuclideanSpace ℝ ι,
      detOptimalFeedback 1 (quadValue T) r y = (-(1 / (1 + T - r))) • y := by
    intro r y
    rw [detOptimalFeedback_def, detOptimalControlAt_def, spaceGrad_def]
    unfold quadValue gradient
    have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (1 / (2 * (1 + T - r))) * ‖z‖ ^ 2)
        ((1 / (2 * (1 + T - r))) • ((2 : ℝ) • innerSL ℝ y)) y :=
      (hasFDerivAt_norm_sq_euc y).const_mul (1 / (2 * (1 + T - r)))
    rw [hfd.fderiv]
    have hg : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
        ((1 / (2 * (1 + T - r))) • ((2 : ℝ) • innerSL ℝ y)) = (1 / (1 + T - r)) • y := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
      simp only [LinearIsometryEquiv.apply_symm_apply]
      ext v
      rw [InnerProductSpace.toDual_apply_apply]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
        RCLike.conj_to_real]
      rw [one_div, mul_inv, mul_right_comm (2 : ℝ)⁻¹, inv_mul_cancel_left₀ two_ne_zero,
        mul_comm, one_div]
    rw [hg, smul_smul]
    congr 1
    ring
  rw [isAdmissibleControl_iff]
  intro t ht x
  have hsub : ∀ {r : ℝ}, r ∈ Icc t T → r ∈ Icc (0 : ℝ) T := fun hr ↦ ⟨le_trans ht.1 hr.1, hr.2⟩
  refine ⟨?_, ?_⟩
  · refine ⟨fun r ↦ ((1 + T - r) / (1 + T - t)) • x, ?_, ?_⟩
    · rw [isControlledTrajectory_iff]
      refine ⟨?_, ?_⟩
      · simp [hne t ht]
      · intro r hr
        rw [zero_add, hu_eq]
        have hlin : HasDerivAt (fun s ↦ (1 + T - s) / (1 + T - t))
            (-1 / (1 + T - t)) r :=
          ((hasDerivAt_id r).const_sub (1 + T)).div_const (1 + T - t)
        refine (hlin.smul_const x).congr_deriv ?_
        rw [smul_smul]
        congr 1
        field_simp [hne t ht, hne r (hsub hr)]
    · simp_rw [hu_eq]
      exact ((continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun r hr ↦ hne r (hsub hr))).neg).smul
        (((continuousOn_const.sub continuousOn_id).div_const (1 + T - t)).smul continuousOn_const)
  · intro traj₁ traj₂ h1 h2 r hr
    have hinv_const : ∀ traj : ℝ → EuclideanSpace ℝ ι,
        IsControlledTrajectory (fun _ _ ↦ 0) (detOptimalFeedback 1 (quadValue T)) t T x traj →
        (1 + T - r)⁻¹ • traj r = (1 + T - t)⁻¹ • x := by
      intro traj htr
      have hderiv_zero : ∀ s ∈ uIcc t r,
          HasDerivAt (fun u ↦ (1 + T - u)⁻¹ • traj u) 0 s := by
        rw [uIcc_of_le hr.1]
        intro s hs
        have hsT : s ∈ Icc t T := ⟨hs.1, le_trans hs.2 hr.2⟩
        have h1s : HasDerivAt (fun u ↦ 1 + T - u) (-1) s :=
          (hasDerivAt_id s).const_sub (1 + T)
        have hinv_d : HasDerivAt (fun u ↦ (1 + T - u)⁻¹) (-(-1) / (1 + T - s) ^ 2) s :=
          h1s.inv (hne s (hsub hsT))
        have htr_d := htr.hasDerivAt hsT
        rw [zero_add, hu_eq] at htr_d
        refine (hinv_d.smul htr_d).congr_deriv ?_
        rw [smul_smul]
        have hcoef : -(-1) / (1 + T - s) ^ 2 + (1 + T - s)⁻¹ * -(1 / (1 + T - s)) = 0 := by
          field_simp [hne s (hsub hsT)]
          ring
        rw [add_comm, ← add_smul, hcoef, zero_smul]
      have hint : IntervalIntegrable (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ ι)) volume t r :=
        intervalIntegrable_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_zero hint
      rw [intervalIntegral.integral_zero, htr.init] at hftc
      exact sub_eq_zero.mp hftc.symm
    have heq1 := hinv_const traj₁ h1
    have heq2 := hinv_const traj₂ h2
    have hsc : (1 + T - r) • ((1 + T - r)⁻¹ • traj₁ r) =
        (1 + T - r) • ((1 + T - r)⁻¹ • traj₂ r) := by
      rw [heq1, heq2]
    simpa [smul_smul, hne r (hsub hr)] using hsc

/-- Joint non-vacuity witness showing that the shifted quadratic value function
`V̂(t, x) = quadValue 1 t x - t` on `EuclideanSpace ℝ (Fin 1)` satisfies `IsClassicalAuxHJB`
with `T = 1`, `β = 1`, `λ = 1`, is achieved by the mean policy
`detOptimalFeedback 1 (quadValue 1)`, and lower-bounds `auxCost` over all admissible
policies. -/
theorem quadValue_bridge_witness :
    IsClassicalAuxHJB
      (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 1 1 1
      (fun t x ↦ quadValue (ι := Fin 1) 1 t x - 1 * t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      auxCost (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 1 1 1
        (detOptimalFeedback 1 (quadValue (ι := Fin 1) 1)) t x =
      quadValue (ι := Fin 1) 1 t x - 1 * t ∧
      ∀ μ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        IsAdmissibleControl
          (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1))) 1 μ →
        quadValue (ι := Fin 1) 1 t x - 1 * t ≤
          auxCost (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
            (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 1 1 1 μ t x) := by
  let b0 : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let psi0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hb0 : ContinuousOn (Function.uncurry b0)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1)))) :=
    continuousOn_const
  have hdet : IsClassicalDetHJB b0 psi0 1 1 (quadValue (ι := Fin 1) 1) :=
    quadValue_isClassicalDetHJB (ι := Fin 1) zero_le_one
  have haux : IsClassicalAuxHJB b0 psi0 1 1 1
      (fun t x ↦ quadValue (ι := Fin 1) 1 t x - 1 * t) :=
    hdet.shift_isClassicalAuxHJB zero_lt_one 1
  have hadm : IsAdmissibleControl b0 1 (detOptimalFeedback 1 (quadValue (ι := Fin 1) 1)) :=
    quadOptimalFeedback_isAdmissible (ι := Fin 1) zero_le_one
  refine ⟨haux, fun t ht x ↦ ⟨?_, fun μ hμ ↦ ?_⟩⟩
  · rw [auxCost_eq_detCost_sub zero_lt_one zero_le_one hadm ht x,
      hdet.detCost_optimalFeedback_eq zero_lt_one hb0 hadm ht x]
  · exact haux.verification_le zero_lt_one zero_le_one hb0 hμ ht x

end ConcreteRealization

end Papers.arxiv_2605_13010
