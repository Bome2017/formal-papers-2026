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

public import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.CDF
public import Papers.arxiv_2609_35466.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Squashed Gaussian Policy Class, Projected SAC Algorithm, and Standing Assumptions

Squashed Gaussian policy class $\Pi_\Sigma$, exponentially weighted replay distributions,
classical Gibbs and policy mirror-descent target sequences, Algorithm 1 (`Projected actor update`),
Assumptions 1–3, and Gaussian actor/critic approximation error definitions for
*An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`).

## Main declarations

* `Papers.arxiv_2609_35466.diagCov`, `Papers.arxiv_2609_35466.actorMean`,
  `Papers.arxiv_2609_35466.IsBoundedFeatureMap`, `Papers.arxiv_2609_35466.actorGaussianKernel`,
  `Papers.arxiv_2609_35466.gaussianKernelClass`, `Papers.arxiv_2609_35466.actorPolicy`,
  `Papers.arxiv_2609_35466.admissiblePolicyClass`: diagonal-covariance Gaussian kernels
  $\mathcal{Q}_\Sigma$ and squashed Gaussian policy class $\Pi_\Sigma$ (Definition 2).
* `Papers.arxiv_2609_35466.actorObjective`, `Papers.arxiv_2609_35466.emaReplaySeq`,
  `Papers.arxiv_2609_35466.gibbsKernel`, `Papers.arxiv_2609_35466.gibbsTarget`,
  `Papers.arxiv_2609_35466.mirrorCumPot`, `Papers.arxiv_2609_35466.mirrorTarget`:
  reverse-KL actor objective, EMA replay sequence, classical Gibbs
  targets, and policy mirror-descent targets.
* `Papers.arxiv_2609_35466.projectedSACState`, `Papers.arxiv_2609_35466.actorIter`,
  `Papers.arxiv_2609_35466.replayIter`, `Papers.arxiv_2609_35466.gibbsActorIter`,
  `Papers.arxiv_2609_35466.gibbsReplayIter`: coupled replay-buffer and projected actor-parameter
  updates of Algorithm 1.
* `Papers.arxiv_2609_35466.IsCriticOracle`,
  `Papers.arxiv_2609_35466.HasOccupancyConcentrability`,
  `Papers.arxiv_2609_35466.featureCovMatrix`, `Papers.arxiv_2609_35466.symmMinEigenvalue`,
  `Papers.arxiv_2609_35466.featureMinEigenvalue`,
  `Papers.arxiv_2609_35466.HasPosFeatureEigenvalue`,
  `Papers.arxiv_2609_35466.actorApproxError`, `Papers.arxiv_2609_35466.approxError`:
  Assumptions 1–3 and Gaussian approximation error.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 6 (Squashed Gaussian Policies).
  * Section 7.
  * Section 8.
  * Appendix B.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Squashed Gaussian Policy Class (`Section 6`) -/

/-- Diagonal covariance matrix $\Sigma = \mathrm{diag}(\sigma_1^2, \ldots, \sigma_M^2)$. -/
def diagCov {M : ℕ} (σ : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i ↦ (σ i) ^ 2

theorem diagCov_def {M : ℕ} (σ : Fin M → ℝ) :
    diagCov σ = Matrix.diagonal fun i ↦ (σ i) ^ 2 := by rfl

@[simp]
theorem diagCov_apply_same {M : ℕ} (σ : Fin M → ℝ) (i : Fin M) :
    diagCov σ i i = (σ i) ^ 2 := by
  simp [diagCov]

theorem diagCov_apply_of_ne {M : ℕ} (σ : Fin M → ℝ) {i j : Fin M} (hij : i ≠ j) :
    diagCov σ i j = 0 := by
  simp [diagCov, hij]

theorem posDef_diagCov {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) :
    (diagCov σ).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ sq_pos_of_pos (hσ i)

theorem posSemidef_diagCov {M : ℕ} (σ : Fin M → ℝ) :
    (diagCov σ).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sq_nonneg (σ i)

/-- Linear Gaussian mean $m_w(s) = x(s)^\top w \in \mathbb{R}^M$ for $w \in \mathbb{R}^d$. -/
def actorMean {S : Type*} {M d : ℕ} (x : S → Matrix (Fin d) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (s : S) : EuclideanSpace ℝ (Fin M) :=
  Matrix.toEuclideanLin (x s)ᵀ w

@[simp]
theorem actorMean_def {S : Type*} {M d : ℕ} (x : S → Matrix (Fin d) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    actorMean x w s = Matrix.toEuclideanLin (x s)ᵀ w := by rfl

/-- Coordinate evaluation $(m_w(s))_i = \sum_{j=1}^d x(s)_{j,i} w_j$. -/
theorem actorMean_ofLp {S : Type*} {M d : ℕ} (x : S → Matrix (Fin d) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (s : S) (i : Fin M) :
    (actorMean x w s).ofLp i = ∑ j : Fin d, x s j i * w.ofLp j := by
  simp [actorMean, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Measurability of `actorMean x w` when `x` is measurable. -/
@[fun_prop]
theorem measurable_actorMean {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : Measurable x) (w : EuclideanSpace ℝ (Fin d)) :
    Measurable (actorMean x w) := by
  have heq : (fun A : Matrix (Fin d) (Fin M) ℝ ↦ Matrix.toEuclideanLin Aᵀ w) =
      fun A : Matrix (Fin d) (Fin M) ℝ ↦
        WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, A j i * w.ofLp j) := by
    ext A i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcont : Continuous fun A : Matrix (Fin d) (Fin M) ℝ ↦
      (Matrix.toEuclideanLin Aᵀ w : EuclideanSpace ℝ (Fin M)) := by
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fun_prop)
  exact hcont.measurable.comp hx

/-- Bounded measurable feature map condition $|x(s)|_{\mathrm{op}} \le 1$ (`Section 6`), noting
$|x(s)|_{\mathrm{op}} = |x(s)^\top|_{\mathrm{op}}$ in Euclidean operator norm. -/
def IsBoundedFeatureMap {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) : Prop :=
  Measurable x ∧ ∀ s : S, ‖(Matrix.toEuclideanLin (x s)ᵀ).toContinuousLinearMap‖ ≤ 1

theorem isBoundedFeatureMap_iff {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} :
    IsBoundedFeatureMap x ↔
      Measurable x ∧
        ∀ s : S, ‖(Matrix.toEuclideanLin (x s)ᵀ).toContinuousLinearMap‖ ≤ 1 := by rfl

/-- Euclidean norm bound $|m_w(s)|_2 \le |w|_2$ under `IsBoundedFeatureMap x`. -/
theorem norm_actorMean_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    ‖actorMean x w s‖ ≤ ‖w‖ := by
  have h := (Matrix.toEuclideanLin (x s)ᵀ).toContinuousLinearMap.le_opNorm w
  have hop := hx.2 s
  calc ‖actorMean x w s‖
      = ‖(Matrix.toEuclideanLin (x s)ᵀ).toContinuousLinearMap w‖ := rfl
    _ ≤ ‖(Matrix.toEuclideanLin (x s)ᵀ).toContinuousLinearMap‖ * ‖w‖ := h
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg w)
    _ = ‖w‖ := one_mul _

/-- Pre-squash Gaussian Markov kernel $q_w(\cdot \mid s) = \mathcal{N}(m_w(s), \Sigma)$ on
$\mathbb{R}^M$. -/
def actorGaussianKernel {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Kernel S (EuclideanSpace ℝ (Fin M)) where
  toFun s := multivariateGaussian (actorMean x w s) (diagCov σ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hprod : Measurable fun y ↦
        (multivariateGaussian (actorMean x w y) (diagCov σ)) (Prod.mk () ⁻¹' ({()} ×ˢ B)) :=
      TauCeti.Probability.measurable_multivariateGaussian_prodMk_left_apply
        (m := actorMean x w) (S := fun _ : S ↦ diagCov σ) (g := fun _ : S ↦ ())
        (measurable_actorMean hx w) measurable_const measurable_const
        (A := ({()} : Set Unit) ×ˢ B) ((MeasurableSet.singleton ()).prod hB)
    convert hprod using 1
    ext s
    rw [Set.mk_preimage_prod_right (Set.mem_singleton ())]

@[simp]
theorem actorGaussianKernel_apply {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    actorGaussianKernel x hx σ w s = multivariateGaussian (actorMean x w s) (diagCov σ) := by rfl

instance instIsMarkovKernelActorGaussianKernel {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : IsMarkovKernel (actorGaussianKernel x hx σ w) where
  isProbabilityMeasure s := by rw [actorGaussianKernel_apply]; infer_instance

/-- Parameter ball $\mathfrak{B}(R) = \{w \in \mathbb{R}^d : |w|_2 \le R\}$. -/
abbrev paramBall (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 R

/-- Gaussian kernel class $\mathcal{Q}_\Sigma = \{q_w : w \in \mathfrak{B}(R)\}$. -/
def gaussianKernelClass {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ) (R : ℝ) :
    Set (Kernel S (EuclideanSpace ℝ (Fin M))) :=
  actorGaussianKernel x hx σ '' paramBall d R

/-- Squashed Gaussian policy $\pi_w = (\tanh)_\# q_w \in \mathcal{P}(A \mid S)$. -/
def actorPolicy {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Kernel S (ActionSpace M) :=
  (actorGaussianKernel x hx σ w).map vecTanh

theorem actorPolicy_apply {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    actorPolicy x hx σ w s = (multivariateGaussian (actorMean x w s) (diagCov σ)).map vecTanh := by
  rw [actorPolicy, Kernel.map_apply _ (measurable_vecTanh M), actorGaussianKernel_apply]

instance instIsMarkovKernelActorPolicy {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : IsMarkovKernel (actorPolicy x hx σ w) := by
  rw [actorPolicy]; exact Kernel.IsMarkovKernel.map _ (measurable_vecTanh M)

/-- Admissible squashed Gaussian policy class
$\Pi_\Sigma = \{\pi_w = (\tanh)_\# q_w : q_w \in \mathcal{Q}_\Sigma\}$ (Definition 2). -/
def admissiblePolicyClass {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ) (R : ℝ) :
    Set (Kernel S (ActionSpace M)) :=
  actorPolicy x hx σ '' paramBall d R

theorem mem_admissiblePolicyClass_iff {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} {hx : Measurable x} {σ : Fin M → ℝ} {R : ℝ}
    {π : Kernel S (ActionSpace M)} :
    π ∈ admissiblePolicyClass x hx σ R ↔
      ∃ w ∈ paramBall d R, actorPolicy x hx σ w = π := by rfl

/-! ### Replay Law, Target Policies, Projected SAC Update, and Assumptions 1–3 (`Section 7 & 8`) -/

/-- Reverse-KL actor objective
$\int_S \mathrm{KL}(\pi_w(\cdot \mid s) \mid \pi_{\mathrm{target}}(\cdot \mid s)) \mu(ds)$
with respect to a state distribution $\mu \in \mathcal{P}(S)$. -/
def actorObjective {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (μ : Measure S) (w : EuclideanSpace ℝ (Fin d)) (πTarget : Kernel S (ActionSpace M)) : ℝ :=
  ∫ s, (klDiv (actorPolicy x hx σ w s) (πTarget s)).toReal ∂μ

theorem actorObjective_def {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ)
    (μ : Measure S) (w : EuclideanSpace ℝ (Fin d)) (πTarget : Kernel S (ActionSpace M)) :
    actorObjective x hx σ μ w πTarget =
      ∫ s, (klDiv (actorPolicy x hx σ w s) (πTarget s)).toReal ∂μ := by rfl

/-- Exponentially weighted replay distribution sequence $\rho_n \in \mathcal{P}(S)$ generated by
an arbitrary policy sequence $\{\pi^{(n)}\}_{n \ge 0}$. -/
def emaReplaySeq {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (ρ : Measure S) (χ lam : ℝ) (πSeq : ℕ → Kernel S (ActionSpace M)) : ℕ → Measure S
  | 0 => ρ
  | n + 1 =>
      ENNReal.ofReal (1 - χ * lam) • emaReplaySeq mdp ρ χ lam πSeq n +
        ENNReal.ofReal (χ * lam) • occMeasure mdp (πSeq n) ρ

@[simp]
theorem emaReplaySeq_zero {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (ρ : Measure S) (χ lam : ℝ) (πSeq : ℕ → Kernel S (ActionSpace M)) :
    emaReplaySeq mdp ρ χ lam πSeq 0 = ρ := by rfl

@[simp]
theorem emaReplaySeq_succ {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (ρ : Measure S) (χ lam : ℝ) (πSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) :
    emaReplaySeq mdp ρ χ lam πSeq (n + 1) =
      ENNReal.ofReal (1 - χ * lam) • emaReplaySeq mdp ρ χ lam πSeq n +
        ENNReal.ofReal (χ * lam) • occMeasure mdp (πSeq n) ρ := by rfl

/-- Markov kernel $s \mapsto \mathrm{gibbsPosterior}(\Lambda, g(s, \cdot))$ induced by any bounded
measurable potential $g \in B_b(S \times A)$. -/
def gibbsKernel {S : Type*} [MeasurableSpace S] {M : ℕ}
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) : Kernel S (ActionSpace M) where
  toFun s := gibbsPosterior (actionLebesgue M) (fun a ↦ g (s, a))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hpart_meas : Measurable fun s : S ↦
        gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a)) := by
      have heq : (fun s : S ↦ gibbsPartition (actionLebesgue M) (fun a ↦ g (s, a))) =
          fun s : S ↦ ∫ a, Real.exp (-g (s, a)) ∂actionLebesgue M := by
        ext s; exact gibbsPartition_eq_integral _ _
      rw [heq]
      have hsm : StronglyMeasurable fun sa : S × ActionSpace M ↦ Real.exp (-g sa) :=
        (Real.continuous_exp.comp continuous_neg).measurable.comp g.measurable
          |>.stronglyMeasurable
      exact hsm.integral_prod_right'.measurable
    have hd_meas : Measurable fun sa : S × ActionSpace M ↦
        ENNReal.ofReal (gibbsDensity (actionLebesgue M) (fun a ↦ g (sa.1, a)) sa.2) := by
      have heq : (fun sa : S × ActionSpace M ↦
          ENNReal.ofReal (gibbsDensity (actionLebesgue M) (fun a ↦ g (sa.1, a)) sa.2)) =
          fun sa : S × ActionSpace M ↦
            ENNReal.ofReal ((gibbsPartition (actionLebesgue M) (fun a ↦ g (sa.1, a)))⁻¹ *
              Real.exp (-g sa)) := by
        ext sa; rw [gibbsDensity_apply]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp
        (((hpart_meas.comp measurable_fst).inv).mul
          ((Real.continuous_exp.comp continuous_neg).measurable.comp g.measurable))
    have hB_eq : (fun s : S ↦ gibbsPosterior (actionLebesgue M) (fun a ↦ g (s, a)) B) =
        fun s : S ↦ ∫⁻ a, ENNReal.ofReal
          (gibbsDensity (actionLebesgue M) (fun a' ↦ g (s, a')) a)
          ∂(actionLebesgue M).restrict B := by
      ext s; exact gibbsPosterior_apply _ _ hB
    rw [hB_eq]
    exact hd_meas.lintegral_prod_right'

@[simp]
theorem gibbsKernel_apply {S : Type*} [MeasurableSpace S] {M : ℕ}
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) (s : S) :
    gibbsKernel g s = gibbsPosterior (actionLebesgue M) (fun a ↦ g (s, a)) := by rfl

instance instIsMarkovKernelGibbsKernel {S : Type*} [MeasurableSpace S] {M : ℕ}
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) : IsMarkovKernel (gibbsKernel g) where
  isProbabilityMeasure s := by
    rw [gibbsKernel_apply]
    have hm : Measurable fun a : ActionSpace M ↦ g (s, a) :=
      g.measurable.comp (measurable_const.prodMk measurable_id)
    refine isProbabilityMeasure_gibbsPosterior_of_bddBelow hm.aemeasurable ⟨-‖g‖, ?_⟩
    exact Filter.Eventually.of_forall fun a ↦ neg_le_of_abs_le (g.norm_coe_le_norm (s, a))

/-- Classical Gibbs target sequence $\pi_{\mathrm{G}}^n \in \mathcal{P}(A \mid S)$, with
$\pi_{\mathrm{G}}^0(\cdot \mid s) = \Lambda$ and
$\frac{d\pi_{\mathrm{G}}^{n+1}}{d\Lambda}(s, a) =
Z_n(s)^{-1} \exp(-\frac{1}{\tau}\widehat{Q}^n(s, a))$. -/
def gibbsTarget {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) : ℕ → Kernel S (ActionSpace M)
  | 0 => Kernel.const S (actionLebesgue M)
  | n + 1 => gibbsKernel (mdp.tau⁻¹ • QHat n)

@[simp]
theorem gibbsTarget_zero {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) :
    gibbsTarget mdp QHat 0 = Kernel.const S (actionLebesgue M) := by rfl

@[simp]
theorem gibbsTarget_succ {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    gibbsTarget mdp QHat (n + 1) = gibbsKernel (mdp.tau⁻¹ • QHat n) := by rfl

instance instIsMarkovKernelGibbsTarget {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    IsMarkovKernel (gibbsTarget mdp QHat n) := by
  cases n with
  | zero => rw [gibbsTarget_zero]; infer_instance
  | succ n => rw [gibbsTarget_succ]; infer_instance

/-- Cumulative discounted critic potential
$F_n(s, a) = \lambda \sum_{k=0}^n (1 - \tau\lambda)^{n-k} \widehat{Q}^k(s, a)$ defining the
closed-form mirror-descent target $\pi^{n+1}$. -/
def mirrorCumPot {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M) (lam : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    BoundedBorelMap (S × ActionSpace M) ℝ :=
  lam • ∑ k ∈ Finset.range (n + 1), ((1 - mdp.tau * lam) ^ (n - k)) • QHat k

theorem mirrorCumPot_apply {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (lam : ℝ) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ)
    (sa : S × ActionSpace M) :
    mirrorCumPot mdp lam QHat n sa =
      lam * ∑ k ∈ Finset.range (n + 1), (1 - mdp.tau * lam) ^ (n - k) * QHat k sa := by
  simp only [mirrorCumPot, BoundedBorelMap.smul_apply, smul_eq_mul]
  congr 1
  induction n + 1 with
  | zero => simp
  | succ m ih =>
      simp only [Finset.sum_range_succ, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
        smul_eq_mul, ih]

/-- Policy mirror-descent target sequence $\pi^n \in \mathcal{P}(A \mid S)$
(`\label{eq:mirror_descent}`; variational optimality proved
in `SquashedGaussian.lean`), initialized at $\pi^0(\cdot \mid s) = \Lambda$. -/
def mirrorTarget {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M) (lam : ℝ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) : ℕ → Kernel S (ActionSpace M)
  | 0 => Kernel.const S (actionLebesgue M)
  | n + 1 => gibbsKernel (mirrorCumPot mdp lam QHat n)

@[simp]
theorem mirrorTarget_zero {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (lam : ℝ) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) :
    mirrorTarget mdp lam QHat 0 = Kernel.const S (actionLebesgue M) := by rfl

@[simp]
theorem mirrorTarget_succ {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (lam : ℝ) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    mirrorTarget mdp lam QHat (n + 1) = gibbsKernel (mirrorCumPot mdp lam QHat n) := by rfl

instance instIsMarkovKernelMirrorTarget {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (lam : ℝ) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ)
    (n : ℕ) : IsMarkovKernel (mirrorTarget mdp lam QHat n) := by
  cases n with
  | zero => rw [mirrorTarget_zero]; infer_instance
  | succ n => rw [mirrorTarget_succ]; infer_instance

/-- Coupled replay-buffer and projected actor-parameter trajectory $(w^n, \rho_n)$ of
Algorithm 1 for an arbitrary target policy sequence
$\{\pi_{\mathrm{target}}^n\}_{n \ge 0}$. -/
def projectedSACState {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (targetSeq : ℕ → Kernel S (ActionSpace M)) :
    ℕ → EuclideanSpace ℝ (Fin d) × Measure S
  | 0 => (w₀, ρ)
  | n + 1 =>
      let prev := projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq n
      let ρNext :=
        ENNReal.ofReal (1 - χ * lam) • prev.2 +
          ENNReal.ofReal (χ * lam) • occMeasure mdp (actorPolicy x hx σ prev.1) ρ
      let wNext :=
        TauCeti.projClosedBall 0 R
          (prev.1 -
            h • gradient (fun w ↦ actorObjective x hx σ ρNext w (targetSeq (n + 1))) prev.1)
      (wNext, ρNext)

@[simp]
theorem projectedSACState_zero {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (targetSeq : ℕ → Kernel S (ActionSpace M)) :
    projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq 0 = (w₀, ρ) := by rfl

theorem projectedSACState_succ_fst {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (targetSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) :
    (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq (n + 1)).1 =
      TauCeti.projClosedBall 0 R
        ((projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq n).1 -
          h • gradient
            (fun w ↦ actorObjective x hx σ
              (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq (n + 1)).2
              w (targetSeq (n + 1)))
            (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq n).1) := by rfl

theorem projectedSACState_succ_snd {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (targetSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) :
    (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq (n + 1)).2 =
      ENNReal.ofReal (1 - χ * lam) • (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq n).2 +
        ENNReal.ofReal (χ * lam) •
          occMeasure mdp
            (actorPolicy x hx σ (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq n).1) ρ := by
  rfl

/-- Replay sequence of `projectedSACState` coincides with `emaReplaySeq` along the actor
iterates. -/
theorem projectedSACState_snd_eq_emaReplaySeq {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (targetSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) :
    (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq n).2 =
      emaReplaySeq mdp ρ χ lam
        (fun k ↦ actorPolicy x hx σ (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq k).1)
        n := by
  let πSeq : ℕ → Kernel S (ActionSpace M) :=
    fun k ↦ actorPolicy x hx σ (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq k).1
  change (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq n).2 =
    emaReplaySeq mdp ρ χ lam πSeq n
  induction n with
  | zero => simp
  | succ n ih => rw [projectedSACState_succ_snd, emaReplaySeq_succ, ih]

/-- Every actor iterate after step $0$ (and step $0$ when $w_0 \in \mathfrak{B}(R)$) lies in
$\mathfrak{B}(R)$. -/
theorem projectedSACState_fst_mem_paramBall {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) {R : ℝ} (hR : 0 ≤ R) (χ lam h : ℝ) (ρ : Measure S)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ paramBall d R)
    (targetSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) :
    (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq n).1 ∈ paramBall d R := by
  cases n with
  | zero => simpa using hw₀
  | succ n =>
      rw [projectedSACState_succ_fst]
      exact TauCeti.mem_closedBall_projClosedBall hR _

/-- Actor parameter iterates $w^n \in \mathfrak{B}(R)$ of Algorithm 1 with mirror-descent targets
$\pi^{n+1}$. -/
def actorIter {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (projectedSACState mdp x hx σ R χ lam h ρ w₀ (mirrorTarget mdp lam QHat) n).1

theorem actorIter_def {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    actorIter mdp x hx σ R χ lam h ρ w₀ QHat n =
      (projectedSACState mdp x hx σ R χ lam h ρ w₀ (mirrorTarget mdp lam QHat) n).1 := by rfl

/-- Replay state distributions $\rho_n \in \mathcal{P}(S)$ of Algorithm 1 with mirror-descent
targets $\pi^{n+1}$. -/
def replayIter {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) : Measure S :=
  (projectedSACState mdp x hx σ R χ lam h ρ w₀ (mirrorTarget mdp lam QHat) n).2

theorem replayIter_def {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    replayIter mdp x hx σ R χ lam h ρ w₀ QHat n =
      (projectedSACState mdp x hx σ R χ lam h ρ w₀ (mirrorTarget mdp lam QHat) n).2 := by rfl

/-- Actor parameter iterates $w_{\mathrm{G}}^n \in \mathfrak{B}(R)$ of Algorithm 1 with classical
Gibbs targets $\pi_{\mathrm{G}}^{n+1}$. -/
def gibbsActorIter {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (projectedSACState mdp x hx σ R χ lam h ρ w₀ (gibbsTarget mdp QHat) n).1

theorem gibbsActorIter_def {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    gibbsActorIter mdp x hx σ R χ lam h ρ w₀ QHat n =
      (projectedSACState mdp x hx σ R χ lam h ρ w₀ (gibbsTarget mdp QHat) n).1 := by rfl

/-- Replay state distributions $\rho_{\mathrm{G},n} \in \mathcal{P}(S)$ of Algorithm 1 with
classical Gibbs targets $\pi_{\mathrm{G}}^{n+1}$. -/
def gibbsReplayIter {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) : Measure S :=
  (projectedSACState mdp x hx σ R χ lam h ρ w₀ (gibbsTarget mdp QHat) n).2

theorem gibbsReplayIter_def {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R χ lam h : ℝ) (ρ : Measure S) (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    gibbsReplayIter mdp x hx σ R χ lam h ρ w₀ QHat n =
      (projectedSACState mdp x hx σ R χ lam h ρ w₀ (gibbsTarget mdp QHat) n).2 := by rfl

/-- Canonical extension of $g : A \to \mathbb{R}$ to $\mathbb{R}^M$ by zero outside
$A = (-1, 1)^M$. Since `ActionBox M` is open in $\mathbb{R}^M$, germs and `ContDiffOn` on
`ActionBox M` depend only on values inside $A$. -/
def extendActionFn {M : ℕ} (g : ActionSpace M → ℝ) : EuclideanSpace ℝ (Fin M) → ℝ :=
  Function.extend Subtype.val g 0

@[simp]
theorem extendActionFn_coe {M : ℕ} (g : ActionSpace M → ℝ) (a : ActionSpace M) :
    extendActionFn g (a : EuclideanSpace ℝ (Fin M)) = g a :=
  Subtype.coe_injective.extend_apply g 0 a

@[simp]
theorem extendActionFn_vecTanhVal {M : ℕ} (g : ActionSpace M → ℝ) (u : EuclideanSpace ℝ (Fin M)) :
    extendActionFn g (vecTanhVal u) = g (vecTanh u) := by
  rw [← coe_vecTanh, extendActionFn_coe]

/-- Smoothness predicate $g \in C^2(A)$ on the open cube $A = (-1, 1)^M$. -/
def IsC2OnAction {M : ℕ} (g : ActionSpace M → ℝ) : Prop :=
  ContDiffOn ℝ 2 (extendActionFn g) (ActionBox M)

theorem isC2OnAction_iff {M : ℕ} {g : ActionSpace M → ℝ} :
    IsC2OnAction g ↔ ContDiffOn ℝ 2 (extendActionFn g) (ActionBox M) := by rfl

/-- If an ambient function $G : \mathbb{R}^M \to \mathbb{R}$ is `C^2` on `ActionBox M`, its
restriction to `ActionSpace M` satisfies `IsC2OnAction`. -/
theorem isC2OnAction_of_contDiffOn {M : ℕ} {G : EuclideanSpace ℝ (Fin M) → ℝ}
    (hG : ContDiffOn ℝ 2 G (ActionBox M)) :
    IsC2OnAction (fun a : ActionSpace M ↦ G a.1) := by
  rw [isC2OnAction_iff]
  refine hG.congr fun x hx ↦ ?_
  exact extendActionFn_coe (fun a : ActionSpace M ↦ G a.1) ⟨x, hx⟩

/-- **Assumption 1 ($Q$-function oracle)**: for every $n \ge 0$,
$\widehat{Q}^n(s, \cdot) \in C^2(A)$ for each $s \in S$,
$\|\widehat{Q}^n\|_{B_b} \le \widehat{Q}_{\max}$, and
$\sup_{s, a} |\widehat{Q}^n(s, a) - Q_\tau^{\pi_{w^n}}(s, a)| \le \varepsilon_{\mathrm{crit}}$. -/
def IsCriticOracle {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (πIter : ℕ → Kernel S (ActionSpace M))
    [∀ n, IsMarkovKernel (πIter n)]
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ)
    (QMax epsCrit : ℝ) : Prop :=
  0 ≤ epsCrit ∧ 0 ≤ QMax ∧
    (∀ n : ℕ, ∀ s : S, IsC2OnAction (fun a ↦ QHat n (s, a))) ∧
    (∀ n : ℕ, ‖QHat n‖ ≤ QMax) ∧
    (∀ n : ℕ, ∀ sa : S × ActionSpace M, |QHat n sa - qValueFn mdp (πIter n) sa| ≤ epsCrit)

theorem isCriticOracle_iff {S : Type*} [MeasurableSpace S] {M : ℕ}
    {mdp : EntropyRegMDP S M} {πIter : ℕ → Kernel S (ActionSpace M)}
    [∀ n, IsMarkovKernel (πIter n)]
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ} {QMax epsCrit : ℝ} :
    IsCriticOracle mdp πIter QHat QMax epsCrit ↔
      0 ≤ epsCrit ∧ 0 ≤ QMax ∧
        (∀ n : ℕ, ∀ s : S, IsC2OnAction (fun a ↦ QHat n (s, a))) ∧
        (∀ n : ℕ, ‖QHat n‖ ≤ QMax) ∧
        (∀ n : ℕ, ∀ sa : S × ActionSpace M,
          |QHat n sa - qValueFn mdp (πIter n) sa| ≤ epsCrit) := by rfl

/-- **Assumption 2 (Optimal-occupancy concentrability)**:
$d_\rho^{\pi^*} \ll \rho$ and
$\left\|\frac{d d_\rho^{\pi^*}}{d\rho}\right\|_{L^2(\rho)} \le A_2$. -/
def HasOccupancyConcentrability {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (πStar : Kernel S (ActionSpace M))
    (ρ : Measure S) (A₂ : ℝ) : Prop :=
  0 ≤ A₂ ∧ occMeasure mdp πStar ρ ≪ ρ ∧
    MemLp (fun s ↦ ((occMeasure mdp πStar ρ).rnDeriv ρ s).toReal) 2 ρ ∧
    √(∫ s, (((occMeasure mdp πStar ρ).rnDeriv ρ s).toReal) ^ 2 ∂ρ) ≤ A₂

theorem hasOccupancyConcentrability_iff {S : Type*} [MeasurableSpace S] {M : ℕ}
    {mdp : EntropyRegMDP S M} {πStar : Kernel S (ActionSpace M)}
    {ρ : Measure S} {A₂ : ℝ} :
    HasOccupancyConcentrability mdp πStar ρ A₂ ↔
      0 ≤ A₂ ∧ occMeasure mdp πStar ρ ≪ ρ ∧
        MemLp (fun s ↦ ((occMeasure mdp πStar ρ).rnDeriv ρ s).toReal) 2 ρ ∧
        √(∫ s, (((occMeasure mdp πStar ρ).rnDeriv ρ s).toReal) ^ 2 ∂ρ) ≤ A₂ := by rfl

/-- Feature covariance matrix $\int_S x(s) x(s)^\top \mu(ds) \in \mathbb{S}^d$. -/
def featureCovMatrix {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (μ : Measure S) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ s, (x s * (x s)ᵀ) i j ∂μ

theorem featureCovMatrix_apply {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (μ : Measure S) (i j : Fin d) :
    featureCovMatrix x μ i j = ∫ s, (x s * (x s)ᵀ) i j ∂μ := by rfl

theorem isHermitian_featureCovMatrix {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (μ : Measure S) :
    (featureCovMatrix x μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, featureCovMatrix, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  congr 1; ext s; congr 1; ext k; ring

/-- Minimum eigenvalue $\lambda_{\min}(H)$ of a real symmetric $d \times d$ matrix $H$ (`d ≥ 1`). -/
def symmMinEigenvalue {d : ℕ} [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) : ℝ :=
  hH.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩

theorem symmMinEigenvalue_def {d : ℕ} [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) :
    symmMinEigenvalue H hH =
      hH.eigenvalues₀
        ⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ := by rfl

/-- Minimum feature covariance eigenvalue
$\lambda_P := \lambda_{\min}\left(\int_S x(s) x(s)^\top \rho(ds)\right)$. -/
def featureMinEigenvalue {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S) : ℝ :=
  symmMinEigenvalue (featureCovMatrix x ρ) (isHermitian_featureCovMatrix x ρ)

theorem featureMinEigenvalue_def {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S) :
    featureMinEigenvalue x ρ =
      symmMinEigenvalue (featureCovMatrix x ρ) (isHermitian_featureCovMatrix x ρ) := by rfl

/-- **Assumption 3 (Eigenvalues for actor parametrization)**:
$\lambda_P > 0$. -/
def HasPosFeatureEigenvalue {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (x : S → Matrix (Fin d) (Fin M) ℝ) (ρ : Measure S) : Prop :=
  0 < featureMinEigenvalue x ρ

theorem hasPosFeatureEigenvalue_iff {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    {x : S → Matrix (Fin d) (Fin M) ℝ} {ρ : Measure S} :
    HasPosFeatureEigenvalue x ρ ↔ 0 < featureMinEigenvalue x ρ := by rfl

/-- Gaussian actor approximation error
$\varepsilon_{\mathrm{act}}^n = \inf_{w \in \mathfrak{B}(R)} J_n(w, \pi^n)$ at iteration $n$. -/
def actorApproxError {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ) (R : ℝ)
    (ρ_n : Measure S) (π_n : Kernel S (ActionSpace M)) : ℝ :=
  ⨅ w : paramBall d R, actorObjective x hx σ ρ_n w.1 π_n

theorem actorApproxError_def {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ) (R : ℝ)
    (ρ_n : Measure S) (π_n : Kernel S (ActionSpace M)) :
    actorApproxError x hx σ R ρ_n π_n =
      ⨅ w : paramBall d R, actorObjective x hx σ ρ_n w.1 π_n := by rfl

/-- Combined critic and average actor approximation error
$\varepsilon_{\mathrm{approx}}(n) =
\varepsilon_{\mathrm{crit}} + \frac{1}{n} \sum_{k=0}^{n-1} (\varepsilon_{\mathrm{act}}^k)^{1/2}$. -/
def approxError {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ) (R : ℝ)
    (epsCrit : ℝ) (ρSeq : ℕ → Measure S) (πSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) : ℝ :=
  epsCrit + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, √(actorApproxError x hx σ R (ρSeq k) (πSeq k))

theorem approxError_def {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x) (σ : Fin M → ℝ) (R : ℝ)
    (epsCrit : ℝ) (ρSeq : ℕ → Measure S) (πSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) :
    approxError x hx σ R epsCrit ρSeq πSeq n =
      epsCrit +
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, √(actorApproxError x hx σ R (ρSeq k) (πSeq k)) := by rfl

end Papers.arxiv_2609_35466
