module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.BetaPrime.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.LogisticNormal.Basic
public import TauCeti.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Additive Regression Model, $R^2$ Decomposition, and Softmax Allocation

Formalizes Sections 2.1--2.3 of
*Proximal R2 Priors for Structured Variance Allocation* (`arXiv:2610.38879v1`):

- Scale-mixture normal regression prior and law-of-total-variance $R^2$ decomposition
  (`eq:resp`--`eq:r2-omega`) together with the Beta--BetaPrime change of variables;
- Softmax operator on `EuclideanSpace ℝ ι`, log-ratio identities, and pushforward equivalence
  with `TauCeti.Probability.logisticNormalMeasure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_38879

section ScaleMixtureAndR2

/-- Diagonal covariance matrix `σ² diag(ψ₁, ..., ψ_d)` for the normal prior kernel
`\beta_j \mid \sigma^2, \psi_j^2 \sim \mathsf{Normal}(0, \sigma^2 \psi_j^2)`
(`eq:normal-kernel`). -/
def normalScaleMixtureCov {ι : Type*} [DecidableEq ι] (σSq : ℝ) (ψ : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.diagonal (fun j ↦ σSq * ψ j)

/-- Definitional unfolding of `normalScaleMixtureCov`. -/
theorem normalScaleMixtureCov_def {ι : Type*} [DecidableEq ι] (σSq : ℝ) (ψ : ι → ℝ) :
    normalScaleMixtureCov σSq ψ = Matrix.diagonal (fun j ↦ σSq * ψ j) := (rfl)

/-- Nonnegative residual variance and local scales give a positive semidefinite covariance. -/
theorem normalScaleMixtureCov_posSemidef {ι : Type*} [DecidableEq ι]
    {σSq : ℝ} {ψ : ι → ℝ} (hσ : 0 ≤ σSq) (hψ : ∀ j, 0 ≤ ψ j) :
    (normalScaleMixtureCov σSq ψ).PosSemidef :=
  Matrix.PosSemidef.diagonal fun j ↦ mul_nonneg hσ (hψ j)

/-- Strictly positive residual variance and local scales give a positive definite covariance. -/
theorem normalScaleMixtureCov_posDef {ι : Type*} [DecidableEq ι]
    {σSq : ℝ} {ψ : ι → ℝ} (hσ : 0 < σSq) (hψ : ∀ j, 0 < ψ j) :
    (normalScaleMixtureCov σSq ψ).PosDef :=
  Matrix.PosDef.diagonal fun j ↦ mul_pos hσ (hψ j)

/-- Joint conditional Gaussian prior on `\beta \mid \sigma^2, \psi^2` (`eq:normal-kernel`). -/
def normalScaleMixtureMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σSq : ℝ) (ψ : ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian 0 (normalScaleMixtureCov σSq ψ)

/-- Definitional unfolding of `normalScaleMixtureMeasure`. -/
theorem normalScaleMixtureMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σSq : ℝ) (ψ : ι → ℝ) :
    normalScaleMixtureMeasure σSq ψ = multivariateGaussian 0 (normalScaleMixtureCov σSq ψ) :=
  (rfl)

instance isProbabilityMeasure_normalScaleMixtureMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σSq : ℝ) (ψ : ι → ℝ) :
    IsProbabilityMeasure (normalScaleMixtureMeasure σSq ψ) := by
  rw [normalScaleMixtureMeasure_def]
  infer_instance

instance isGaussian_normalScaleMixtureMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σSq : ℝ) (ψ : ι → ℝ) :
    IsGaussian (normalScaleMixtureMeasure σSq ψ) := by
  rw [normalScaleMixtureMeasure_def]
  infer_instance

/-- Each coefficient under `normalScaleMixtureMeasure` has mean zero. -/
theorem integral_eval_normalScaleMixtureMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σSq : ℝ) (ψ : ι → ℝ) (j : ι) :
    ∫ b, b j ∂normalScaleMixtureMeasure σSq ψ = 0 := by
  rw [normalScaleMixtureMeasure_def, TauCeti.Probability.integral_eval_multivariateGaussian]
  simp

/-- Cross-covariance of coefficients under `normalScaleMixtureMeasure`. -/
theorem covariance_eval_normalScaleMixtureMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σSq : ℝ} {ψ : ι → ℝ} (hσ : 0 ≤ σSq) (hψ : ∀ j, 0 ≤ ψ j) (j k : ι) :
    cov[fun b ↦ b j, fun b ↦ b k; normalScaleMixtureMeasure σSq ψ] =
      if j = k then σSq * ψ j else 0 := by
  rw [normalScaleMixtureMeasure_def,
    covariance_eval_multivariateGaussian (normalScaleMixtureCov_posSemidef hσ hψ)]
  simp [normalScaleMixtureCov_def, Matrix.diagonal_apply]

/-- Linear predictor `z' β` (`eq:resp`). -/
def linearPredictor {ι : Type*} [Fintype ι] (z β : EuclideanSpace ℝ ι) : ℝ := ⟪z, β⟫

/-- Definitional unfolding of `linearPredictor`. -/
theorem linearPredictor_def {ι : Type*} [Fintype ι] (z β : EuclideanSpace ℝ ι) :
    linearPredictor z β = ⟪z, β⟫ := (rfl)

/-- Bayesian $R^2$ mapping `\omega^2 \mapsto \omega^2 / (\omega^2 + 1)` (`eq:r2-omega`). -/
def bayesR2Ratio (u : ℝ) : ℝ := u / (u + 1)

/-- Definitional unfolding of `bayesR2Ratio`. -/
theorem bayesR2Ratio_def (u : ℝ) : bayesR2Ratio u = u / (u + 1) := (rfl)

/-- Measurability of `bayesR2Ratio`. -/
@[fun_prop]
theorem measurable_bayesR2Ratio : Measurable bayesR2Ratio := by
  unfold bayesR2Ratio
  fun_prop

/-- Inverse mapping `R^2 \mapsto R^2 / (1 - R^2)` recovering `\omega^2` from `R^2`. -/
def omegaSqOfR2 (r : ℝ) : ℝ := r / (1 - r)

/-- Definitional unfolding of `omegaSqOfR2`. -/
theorem omegaSqOfR2_def (r : ℝ) : omegaSqOfR2 r = r / (1 - r) := (rfl)

/-- Measurability of `omegaSqOfR2`. -/
@[fun_prop]
theorem measurable_omegaSqOfR2 : Measurable omegaSqOfR2 := by
  unfold omegaSqOfR2
  fun_prop

private lemma integrable_eval_gaussian {ι : Type*} [Finite ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (j : ι) :
    Integrable (fun b : EuclideanSpace ℝ ι ↦ b j) μ := by
  cases nonempty_fintype ι
  change Integrable ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ id) μ
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp IsGaussian.integrable_id

private lemma memLp_two_eval_gaussian {ι : Type*} [Finite ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (j : ι) :
    MemLp (fun b : EuclideanSpace ℝ ι ↦ b j) 2 μ := by
  cases nonempty_fintype ι
  change MemLp ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ id) 2 μ
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' IsGaussian.memLp_two_id

private lemma memLp_eval_euclidean {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι} (hZ : MemLp Z 2 P) (j : ι) :
    MemLp (fun ω ↦ Z ω j) 2 P := by
  change MemLp ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ Z) 2 P
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hZ

/-- Conditional expectation of the linear predictor given fixed covariate `z` is zero. -/
theorem integral_linearPredictor_given_z {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σSq : ℝ) (ψ : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    ∫ b, linearPredictor z b ∂normalScaleMixtureMeasure σSq ψ = 0 := by
  have hmem : ∀ j, Integrable (fun b : EuclideanSpace ℝ ι ↦ z j * b j)
      (normalScaleMixtureMeasure σSq ψ) := fun j ↦
    (integrable_eval_gaussian (normalScaleMixtureMeasure σSq ψ) j).const_mul (z j)
  have heq : (fun b : EuclideanSpace ℝ ι ↦ linearPredictor z b) =
      fun b ↦ ∑ j, z j * b j := by
    ext b
    simp [linearPredictor_def, PiLp.inner_apply, mul_comm]
  rw [heq, integral_finsetSum _ (fun j _ ↦ hmem j)]
  simp [integral_const_mul, integral_eval_normalScaleMixtureMeasure]

/-- Conditional variance formula `\mathsf{Var}(z'\beta \mid z) = \sigma^2 \sum_j z_j^2 \psi_j^2`
(`eq:linear-predictor-var-total`). -/
theorem variance_linearPredictor_given_z {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σSq : ℝ} {ψ : ι → ℝ} (hσ : 0 ≤ σSq) (hψ : ∀ j, 0 ≤ ψ j) (z : EuclideanSpace ℝ ι) :
    Var[fun b ↦ linearPredictor z b; normalScaleMixtureMeasure σSq ψ] =
      σSq * ∑ j, z j ^ 2 * ψ j := by
  have heq : (fun b : EuclideanSpace ℝ ι ↦ linearPredictor z b) =
      fun b ↦ ∑ j, z j * b j := by
    ext b
    simp [linearPredictor_def, PiLp.inner_apply, mul_comm]
  have hmem : ∀ j : ι, MemLp (fun b : EuclideanSpace ℝ ι ↦ z j * b j) 2
      (normalScaleMixtureMeasure σSq ψ) := fun j ↦
    (memLp_two_eval_gaussian (normalScaleMixtureMeasure σSq ψ) j).const_mul (z j)
  rw [heq, variance_fun_sum hmem]
  have hterm : ∀ j k : ι,
      cov[fun b ↦ z j * b j, fun b ↦ z k * b k; normalScaleMixtureMeasure σSq ψ] =
        if j = k then σSq * (z j ^ 2 * ψ j) else 0 := by
    intro j k
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_eval_normalScaleMixtureMeasure hσ hψ]
    split_ifs with hjk
    · subst hjk
      ring
    · simp
  simp [hterm, Finset.mul_sum]

/-- Under independent `Z \in L^2(P)` and `B \sim \mathsf{Normal}(0, \sigma^2 \mathrm{diag}(\psi))`,
the linear predictor `⟪Z, B⟫` is in `L^2(P)` and satisfies the law of total variance decomposition
(`eq:linear-predictor-var-total` and `eq:expected-var-linear-predictor`). -/
theorem variance_linearPredictor_total {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z B : Ω → EuclideanSpace ℝ ι} {σSq : ℝ} {ψ : ι → ℝ} (hZ : MemLp Z 2 P)
    (hB : HasLaw B (normalScaleMixtureMeasure σSq ψ) P) (hindep : IndepFun Z B P)
    (hσ : 0 ≤ σSq) (hψ : ∀ j, 0 ≤ ψ j) :
    MemLp (fun ω ↦ linearPredictor (Z ω) (B ω)) 2 P ∧
      Var[fun ω ↦ linearPredictor (Z ω) (B ω); P] =
        (∫ z, Var[fun b ↦ linearPredictor z b; normalScaleMixtureMeasure σSq ψ]
          ∂(P.map Z)) +
          Var[fun z ↦ ∫ b, linearPredictor z b ∂normalScaleMixtureMeasure σSq ψ; P.map Z] ∧
      Var[fun ω ↦ linearPredictor (Z ω) (B ω); P] =
        σSq * ∑ j, ψ j * ∫ ω, Z ω j ^ 2 ∂P := by
  have hBmem : MemLp B 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hB.aemeasurable).mp
      (by simpa [hB.map_eq] using IsGaussian.memLp_two_id)
  have hZcoord : ∀ j, MemLp (fun ω ↦ Z ω j) 2 P := memLp_eval_euclidean hZ
  have hBcoord : ∀ j, MemLp (fun ω ↦ B ω j) 2 P := memLp_eval_euclidean hBmem
  have hprojMeas : ∀ j : ι, Measurable (fun v : EuclideanSpace ℝ ι ↦ v j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hindCoord : ∀ j k, (fun ω ↦ Z ω j) ⟂ᵢ[P] (fun ω ↦ B ω k) := fun j k ↦
    hindep.comp (hprojMeas j) (hprojMeas k)
  have hprodMem : ∀ j, MemLp (fun ω ↦ Z ω j * B ω j) 2 P := by
    intro j
    have hae : AEStronglyMeasurable (fun ω ↦ Z ω j * B ω j) P :=
      (hZcoord j).aestronglyMeasurable.mul (hBcoord j).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hae]
    have heq : (fun ω ↦ (Z ω j * B ω j) ^ 2) = (fun ω ↦ Z ω j ^ 2) * (fun ω ↦ B ω j ^ 2) := by
      ext ω
      simp [Pi.mul_apply, mul_pow]
    have hindSq : (fun ω ↦ Z ω j ^ 2) ⟂ᵢ[P] (fun ω ↦ B ω j ^ 2) :=
      (hindCoord j j).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [heq]
    exact IndepFun.integrable_mul hindSq (hZcoord j).integrable_sq (hBcoord j).integrable_sq
  have hlinMem : MemLp (fun ω ↦ linearPredictor (Z ω) (B ω)) 2 P := by
    have heq : (fun ω ↦ linearPredictor (Z ω) (B ω)) = ∑ j, (fun ω ↦ Z ω j * B ω j) := by
      ext ω
      simp [linearPredictor_def, PiLp.inner_apply, mul_comm]
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun j _ ↦ hprodMem j
  have hmeanB : ∀ j, ∫ ω, B ω j ∂P = 0 := fun j ↦ by
    rw [← Function.comp_def (f := fun b : EuclideanSpace ℝ ι ↦ b j),
      hB.integral_comp (hprojMeas j).aestronglyMeasurable, integral_eval_normalScaleMixtureMeasure]
  have hmeanLin : ∫ ω, linearPredictor (Z ω) (B ω) ∂P = 0 := by
    have heq : (fun ω ↦ linearPredictor (Z ω) (B ω)) = fun ω ↦ ∑ j, Z ω j * B ω j := by
      ext ω
      simp [linearPredictor_def, PiLp.inner_apply, mul_comm]
    rw [heq, integral_finsetSum _ fun j _ ↦ (hprodMem j).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change P[(fun ω ↦ Z ω j) * (fun ω ↦ B ω j)] = 0
    rw [(hindCoord j j).integral_mul_eq_mul_integral
      (hZcoord j).aestronglyMeasurable (hBcoord j).aestronglyMeasurable]
    change (∫ ω, Z ω j ∂P) * (∫ ω, B ω j ∂P) = 0
    simp [hmeanB j]
  have hvarLin : Var[fun ω ↦ linearPredictor (Z ω) (B ω); P] =
      σSq * ∑ j, ψ j * ∫ ω, Z ω j ^ 2 ∂P := by
    rw [variance_of_integral_eq_zero hlinMem.aemeasurable hmeanLin]
    have hsq : (fun ω ↦ linearPredictor (Z ω) (B ω) ^ 2) =
        fun ω ↦ ∑ j, ∑ k, (Z ω j * Z ω k) * (B ω j * B ω k) := by
      ext ω
      simp only [linearPredictor_def, PiLp.inner_apply, mul_comm, sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      change ((B ω j * Z ω j) * (B ω k * Z ω k)) = _
      ring
    have hindPair : ∀ j k : ι,
        (fun ω ↦ Z ω j * Z ω k) ⟂ᵢ[P] (fun ω ↦ B ω j * B ω k) := fun j k ↦
      hindep.comp ((hprojMeas j).mul (hprojMeas k)) ((hprojMeas j).mul (hprojMeas k))
    have hintTerm : ∀ j k : ι,
        Integrable (fun ω ↦ (Z ω j * Z ω k) * (B ω j * B ω k)) P := fun j k ↦
      IndepFun.integrable_mul (hindPair j k) ((hZcoord j).integrable_mul (hZcoord k))
        ((hBcoord j).integrable_mul (hBcoord k))
    rw [hsq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hintTerm j k]
    have hsumTerm : ∀ j k : ι,
        ∫ ω, (Z ω j * Z ω k) * (B ω j * B ω k) ∂P =
          if j = k then σSq * ψ j * ∫ ω, Z ω j ^ 2 ∂P else 0 := by
      intro j k
      change P[(fun ω ↦ Z ω j * Z ω k) * (fun ω ↦ B ω j * B ω k)] = _
      rw [(hindPair j k).integral_mul_eq_mul_integral
        ((hZcoord j).integrable_mul (hZcoord k)).aestronglyMeasurable
        ((hBcoord j).integrable_mul (hBcoord k)).aestronglyMeasurable]
      change (∫ ω, Z ω j * Z ω k ∂P) * (∫ ω, B ω j * B ω k ∂P) = _
      have hBjk : ∫ ω, B ω j * B ω k ∂P = if j = k then σSq * ψ j else 0 := by
        have hcomp : ∫ ω, B ω j * B ω k ∂P =
            cov[fun b ↦ b j, fun b ↦ b k; normalScaleMixtureMeasure σSq ψ] := by
          have hmulMeas : Measurable (fun b : EuclideanSpace ℝ ι ↦ b j * b k) :=
            (hprojMeas j).mul (hprojMeas k)
          change ∫ ω, ((fun b : EuclideanSpace ℝ ι ↦ b j * b k) ∘ B) ω ∂P = _
          rw [hB.integral_comp hmulMeas.aestronglyMeasurable,
            covariance_eq_sub (memLp_two_eval_gaussian _ j) (memLp_two_eval_gaussian _ k),
            integral_eval_normalScaleMixtureMeasure, integral_eval_normalScaleMixtureMeasure]
          simp
        rw [hcomp, covariance_eval_normalScaleMixtureMeasure hσ hψ j k]
      rw [hBjk]
      split_ifs with hjk
      · subst hjk
        simp_rw [sq]
        ring
      · simp
    calc
      ∑ j, ∫ ω, ∑ k, (Z ω j * Z ω k) * (B ω j * B ω k) ∂P
          = ∑ j, ∑ k, ∫ ω, (Z ω j * Z ω k) * (B ω j * B ω k) ∂P :=
            Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hintTerm j k
      _ = ∑ j, ∑ k, (if j = k then σSq * ψ j * ∫ ω, Z ω j ^ 2 ∂P else 0) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hsumTerm j k
      _ = ∑ j, σSq * ψ j * ∫ ω, Z ω j ^ 2 ∂P :=
            Finset.sum_congr rfl fun j _ ↦ by simp
      _ = σSq * ∑ j, ψ j * ∫ ω, Z ω j ^ 2 ∂P := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hlinMem, ?_, hvarLin⟩
  have hzero : Var[fun z ↦ ∫ b, linearPredictor z b ∂normalScaleMixtureMeasure σSq ψ; P.map Z] =
      0 := by
    have hzfun : (fun z ↦ ∫ b, linearPredictor z b ∂normalScaleMixtureMeasure σSq ψ) = 0 := by
      ext z
      exact integral_linearPredictor_given_z σSq ψ z
    rw [hzfun, variance_zero]
  rw [hzero, add_zero, hvarLin]
  symm
  simp_rw [variance_linearPredictor_given_z hσ hψ]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const]
    have hj : ∫ z : EuclideanSpace ℝ ι, z j ^ 2 ∂(P.map Z) = ∫ ω, Z ω j ^ 2 ∂P :=
      integral_map (f := fun z : EuclideanSpace ℝ ι ↦ z j ^ 2)
        hZ.aemeasurable ((hprojMeas j).pow_const 2).aestronglyMeasurable
    rw [hj, mul_comm]
  · intro j _
    refine Integrable.mul_const ?_ (ψ j)
    rw [integrable_map_measure ((hprojMeas j).pow_const 2).aestronglyMeasurable hZ.aemeasurable]
    simpa [Function.comp_def] using (hZcoord j).integrable_sq

/-- Squared correlation equals `\mathsf{Var}(z'\beta) / (\mathsf{Var}(z'\beta) + \sigma^2)`
when additive noise `E` is independent of the linear predictor (`eq:bayes-r2-def`). -/
theorem r2_eq_variance_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L E : Ω → ℝ} {σSq : ℝ} (hL : MemLp L 2 P) (hE : MemLp E 2 P)
    (hind : IndepFun L E P) (hvarE : Var[E; P] = σSq) (hvarL : 0 < Var[L; P])
    (hσ : 0 < σSq) :
    cov[fun ω ↦ L ω + E ω, L; P] ^ 2 / (Var[fun ω ↦ L ω + E ω; P] * Var[L; P]) =
      Var[L; P] / (Var[L; P] + σSq) := by
  have hcov_LE : cov[E, L; P] = 0 := hind.symm.covariance_eq_zero hE hL
  have hcov : cov[fun ω ↦ L ω + E ω, L; P] = Var[L; P] := by
    change cov[L + E, L; P] = Var[L; P]
    rw [covariance_add_left hL hE hL, covariance_self hL.aemeasurable, hcov_LE, add_zero]
  have hvarY : Var[fun ω ↦ L ω + E ω; P] = Var[L; P] + σSq := by
    rw [hind.variance_fun_add hL hE, hvarE]
  rw [hcov, hvarY]
  have hden : Var[L; P] + σSq ≠ 0 := (add_pos hvarL hσ).ne'
  field_simp [hvarL.ne', hden]

/-- With `\psi_j^2 = \phi_j \omega^2 / \rho_j` (`eq:lambda-rho-scaling`), total prior variance of
`z'\beta` is `\sigma^2 \omega^2` and `R^2 = \omega^2 / (\omega^2 + 1)` (`eq:r2-omega`). -/
theorem r2_eq_omegaSq_div {ι : Type*} [Fintype ι] {σSq ωSq : ℝ} {φ ρ : ι → ℝ}
    (hσ : 0 < σSq) (hsum : ∑ j, φ j = 1) (hρ : ∀ j, ρ j ≠ 0) :
    let v := σSq * ∑ j, (φ j * ωSq / ρ j) * ρ j
    v = σSq * ωSq ∧ v / (v + σSq) = bayesR2Ratio ωSq := by
  intro v
  have hv : v = σSq * ωSq := by
    dsimp [v]
    have hterm : ∀ j, (φ j * ωSq / ρ j) * ρ j = φ j * ωSq := fun j ↦ div_mul_cancel₀ _ (hρ j)
    simp_rw [hterm, ← Finset.sum_mul, hsum, one_mul]
  refine ⟨hv, ?_⟩
  rw [hv, bayesR2Ratio_def]
  by_cases hω : ωSq + 1 = 0
  · have hω' : ωSq = -1 := by linarith
    simp [hω']
  · have hsum_ne : σSq * ωSq + σSq = σSq * (ωSq + 1) := by ring
    rw [hsum_ne]
    field_simp [hσ.ne', hω]

/-- `R^2 \sim \mathsf{Beta}(a, b)` induces
`\omega^2 = R^2 / (1 - R^2) \sim \mathsf{BetaPrime}(a, b)`
and conversely `\omega^2 / (\omega^2 + 1) \sim \mathsf{Beta}(a, b)` (`sec:method`). -/
theorem beta_map_omegaSqOfR2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure a b).map omegaSqOfR2 = TauCeti.Probability.betaPrimeMeasure a b ∧
      (TauCeti.Probability.betaPrimeMeasure a b).map bayesR2Ratio = betaMeasure a b := by
  have hfst : (betaMeasure a b).map omegaSqOfR2 = TauCeti.Probability.betaPrimeMeasure a b := by
    rw [TauCeti.Probability.betaPrimeMeasure_eq_map ha hb]
    congr 1
    funext u
    simp [omegaSqOfR2_def, TauCeti.Probability.fisherSnedecorMap_def]
  refine ⟨hfst, ?_⟩
  rw [← hfst, Measure.map_map (by fun_prop : Measurable bayesR2Ratio)
    (by fun_prop : Measurable omegaSqOfR2)]
  have hae : bayesR2Ratio ∘ omegaSqOfR2 =ᵐ[betaMeasure a b] id := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with u hu
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    simp only [Function.comp_apply, bayesR2Ratio_def, omegaSqOfR2_def, id_eq]
    field_simp [h1u]
    ring
  rw [Measure.map_congr hae, Measure.map_id]

end ScaleMixtureAndR2

section SoftmaxAndLogisticNormal

/-- Softmax operator mapping unconstrained latent weights `\eta \in \mathbb{R}^d` onto the
strictly positive simplex: `\phi_j = \exp(\eta_j) / \sum_r \exp(\eta_r)`. -/
def softmax {ι : Type*} [Fintype ι] (η : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  TauCeti.Probability.dirichletNormalize (fun i ↦ Real.exp (η i))

/-- Coordinate formula for `softmax`. -/
theorem softmax_apply {ι : Type*} [Fintype ι] (η : EuclideanSpace ℝ ι) (i : ι) :
    softmax η i = Real.exp (η i) / ∑ j, Real.exp (η j) := by
  simp [softmax]

/-- Every coordinate of `softmax η` is strictly positive. -/
theorem softmax_pos {ι : Type*} [Fintype ι] (η : EuclideanSpace ℝ ι) (i : ι) :
    0 < softmax η i := by
  rw [softmax_apply]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)

/-- Coordinates of `softmax η` sum to one when the index type is nonempty. -/
@[simp]
theorem sum_softmax {ι : Type*} [Fintype ι] [Nonempty ι] (η : EuclideanSpace ℝ ι) :
    ∑ i, softmax η i = 1 := by
  rw [softmax, TauCeti.Probability.sum_dirichletNormalize]
  exact (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- `softmax` is continuous on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem continuous_softmax {ι : Type*} [Fintype ι] : Continuous (softmax (ι := ι)) := by
  have hcoords : Continuous (fun η : EuclideanSpace ℝ ι ↦ fun i ↦ softmax η i) := by
    apply continuous_pi
    intro i
    simp_rw [softmax_apply]
    refine (by fun_prop : Continuous (fun η : EuclideanSpace ℝ ι ↦ Real.exp (η i))).div
      (by fun_prop) fun η ↦ ?_
    exact (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩).ne'
  exact (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).comp_continuous_iff.mp hcoords

/-- `softmax` is measurable on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem measurable_softmax {ι : Type*} [Fintype ι] : Measurable (softmax (ι := ι)) :=
  continuous_softmax.measurable

/-- Log-ratio identity `\log(\phi_j / \phi_k) = \eta_j - \eta_k` (`sec:method`). -/
theorem log_softmax_div {ι : Type*} [Fintype ι] (η : EuclideanSpace ℝ ι) (j k : ι) :
    Real.log (softmax η j / softmax η k) = η j - η k := by
  have hden : ∑ r, Real.exp (η r) ≠ 0 :=
    (Finset.sum_pos (fun r _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩).ne'
  rw [softmax_apply, softmax_apply, div_div_div_cancel_right₀ hden, ← Real.exp_sub, Real.log_exp]

/-- Log-ratio contrast matrix mapping `\eta \in \mathbb{R}^\iota` to `(\eta_j - \eta_r)_{j \ne r}`.
-/
def contrastMatrix {ι : Type*} [DecidableEq ι] (r : ι) : Matrix {i // i ≠ r} ι ℝ :=
  Matrix.of fun j i ↦ (if i = j.1 then (1 : ℝ) else 0) - (if i = r then 1 else 0)

/-- Coordinate evaluation of `contrastMatrix r` as a Euclidean linear map. -/
@[simp]
theorem contrastMatrix_toEuclideanLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι) (η : EuclideanSpace ℝ ι) (j : {i // i ≠ r}) :
    (contrastMatrix r).toEuclideanLin η j = η j.1 - η r := by
  simp [contrastMatrix, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Softmax factors through `TauCeti.Probability.logisticNormalChart r` via
`(contrastMatrix r).toEuclideanLin`. -/
theorem softmax_eq_logisticNormalChart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι) (η : EuclideanSpace ℝ ι) :
    softmax η =
      TauCeti.Probability.logisticNormalChart r ((contrastMatrix r).toEuclideanLin η) := by
  ext i
  rw [softmax_apply, TauCeti.Probability.logisticNormalChart_apply]
  have hden : ∑ j : ι, Real.exp (η j) =
      Real.exp (η r) * (1 + ∑ j : {i // i ≠ r},
        Real.exp ((contrastMatrix r).toEuclideanLin η j)) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ Real.exp (η j)) r, mul_add, mul_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [contrastMatrix_toEuclideanLin_apply, ← Real.exp_add, add_sub_cancel]
  rw [hden]
  simp only [Equiv.funSplitAt_symm_apply, contrastMatrix_toEuclideanLin_apply]
  split_ifs with hi
  · subst i
    rw [← div_div, div_self (Real.exp_ne_zero _)]
  · rw [← div_div, ← Real.exp_sub]

/-- Pushforward of `multivariateGaussian μ S` under `softmax` equals
`TauCeti.Probability.logisticNormalMeasure r (L μ) (L S Lᵀ)`. -/
theorem map_softmax_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map softmax =
      TauCeti.Probability.logisticNormalMeasure r ((contrastMatrix r).toEuclideanLin μ)
        (contrastMatrix r * S * (contrastMatrix r).transpose) := by
  have hcomp : softmax =
      (TauCeti.Probability.logisticNormalChart r) ∘
        (fun η ↦ (contrastMatrix r).toEuclideanLin η + 0) := by
    ext η i
    simp [softmax_eq_logisticNormalChart r η]
  rw [hcomp, ← Measure.map_map (TauCeti.Probability.measurable_logisticNormalChart r)
    (by fun_prop), TauCeti.Probability.map_affine_multivariateGaussian μ hS (contrastMatrix r) 0,
    add_zero, TauCeti.Probability.logisticNormalMeasure_def]

end SoftmaxAndLogisticNormal

end Papers.arxiv_2610_38879
