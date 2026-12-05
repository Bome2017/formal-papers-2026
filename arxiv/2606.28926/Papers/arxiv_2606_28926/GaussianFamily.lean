module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Liu, Huaze Tang, Shao-Lun Huang, "A
   Theoretical Interpretation of In-Context Learning via Probabilistic Modeling",
   arXiv:2606.28926 (v1), https://arxiv.org/abs/2606.28926. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28926.Defs
public import Papers.arxiv_2606_28926.ExpFamilyCalc
public import Papers.arxiv_2606_28926.MatrixProperties
public import Papers.arxiv_2606_28926.ScoreMoments

import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Gaussian Conditional Exponential Family, Regularity Verification, and Exact MLE

Formalizes the concrete Gaussian conditional distribution family from Section III of *A Theoretical
Interpretation of In-Context Learning via Probabilistic Modeling* (Zhenyu Liu, Huaze Tang, Shao-Lun
Huang, `arXiv:2606.28926v1`) as a genuinely coupled `ConditionalExponentialFamily` over the
positive scale vector space `PosScaleVec K` ($\mathcal{X} = (0, \infty)^K$), proves that its
canonical log-partition function, conditional density, and conditional probability measure match
`gaussianLogPartition`, `gaussianCondDensity`, and `gaussianCondMeasure`, derives its score,
Hessian, Fisher information matrix, third-derivative, and conditional KL-divergence identities via
`ExpFamilyCalc`, verifies all five standing regularity assumptions together with Bartlett's second
identity under $c_1^{-1/2} \le [x]_k \le c_2^{-1/2}$ ($0 < c_2 < c_1$), and establishes global
optimality of the closed-form Gaussian maximum likelihood estimator (MLE).

## Main declarations

* `PosScaleVec`: positive scale vector space $\mathcal{X} = (0, \infty)^K$ matching
  Eq. `\label{eq:pdf_gauss}` and the scale bounds $c_1^{-1/2} \le [x]_k \le c_2^{-1/2}$.
* `contDiff_gaussianLogPartition`, `differentiable_gaussianLogPartition`,
  `partialDeriv_gaussianLogPartition`, `grad_gaussianLogPartition`,
  `hessian_gaussianLogPartition`, `partialDeriv3_gaussianLogPartition`: coordinate smoothness and
  exact first-, second-, and third-order derivatives of `gaussianLogPartition`.
* `gaussianExpFamily`: genuinely coupled `ConditionalExponentialFamily K (PosScaleVec K)
  (Fin K → ℝ)` absorbing the $\alpha$-independent quadratic factor
  $\exp(-\frac{1}{2} y^{\mathrm{T}} \mathrm{diag}(x)^{-2} y)$ into the base density $h(x, y)$,
  together with `gaussianExpFamily_logPartition_eq`, `gaussianExpFamily_condDensity_eq`, and
  `gaussianExpFamily_condMeasure_eq`.
* `gaussianExpFamily_score_eq`, `gaussianExpFamily_logDensityHessian_eq`,
  `gaussianExpFamily_fim_eq`, `gaussianExpFamily_avgHessian_eq`,
  `gaussianExpFamily_avgDemFIM_eq`, `gaussianExpFamily_partialDeriv3_logDensity_eq`,
  `gaussianExpFamily_condKLDiv_eq`: exact differential and conditional KL-divergence identities.
* `gaussianExpFamily_hasZeroMeanScore`, `gaussianExpFamily_hasScoreCovarianceFIM`,
  `gaussianExpFamily_hasBoundedFIM`, `gaussianExpFamily_hasHessianSingularValueLowerBound`,
  `gaussianExpFamily_hasBoundedThirdPartialDeriv`, `gaussianExpFamily_hasBoundedScoreFourthMoment`,
  `gaussianExpFamily_joint_assumptions`, `gaussianExpFamily_joint_assumptions_witness`:
  simultaneous verification of all five standing regularity assumptions and Bartlett's second
  identity on `gaussianExpFamily`.
* `gaussianMLE`, `avgScore_gaussianMLE`, `isMLE_gaussianMLE`, `gaussianMLE_sub_apply`,
  `gaussianMLE_sub_eq_inv_avgDemFIM_mulVec_avgScore`, `gaussianExpFamily_condKLDiv_gaussianMLE`:
  closed-form inverse-variance-weighted MLE, global optimality, estimation error, and conditional
  KL divergence at the MLE.

## Source correspondence

* Section III, lines 329–339, Eq. `\label{eq:pdf_gauss}` and connection to Section II
  (`\label{eq:exp_family}`, `\label{eq:property_exp_family}`, `\label{asm:regular}`,
  `\label{eq:regular}`–`\label{eq:finite_fourth_moment}`).

## Formalization notes

None in this module (see `MatrixProperties` for the harmonic vs. arithmetic mean expected
excessive risk coefficient analysis on line 338). All declarations in this module are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_28926

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ContDiff ENNReal InnerProductSpace MatrixOrder NNReal

/-! ### Part 1: Positive Scale Vectors and Coordinate Calculus of `gaussianLogPartition` -/

/-- Positive scale vector space $\mathcal{X} = (0, \infty)^K$ for the diagonal-covariance Gaussian
conditional model $Y \mid X = x \sim \mathcal{N}(\alpha, \mathrm{diag}(x)^2)$, compatible with
scale bounds $c_1^{-1/2} \le [x]_k \le c_2^{-1/2}$. -/
abbrev PosScaleVec (K : ℕ) := {x : Fin K → ℝ // ∀ k : Fin K, 0 < x k}

/-- Every coordinate of a `PosScaleVec` is strictly positive. -/
theorem PosScaleVec.pos {K : ℕ} (x : PosScaleVec K) (k : Fin K) : 0 < x.val k :=
  x.property k

/-- Every coordinate of a `PosScaleVec` is nonzero. -/
theorem PosScaleVec.ne_zero {K : ℕ} (x : PosScaleVec K) (k : Fin K) : x.val k ≠ 0 :=
  (x.property k).ne'

/-- Expansion of `gaussianLogPartition α x` as a finite coordinate sum
$\frac{1}{2} \sum_{k=1}^K [x]_k^{-2} \alpha_k^2 + \sum_{k=1}^K \log [x]_k$. -/
theorem gaussianLogPartition_eq_sum {K : ℕ} (α x : Fin K → ℝ) :
    gaussianLogPartition α x =
      (1 / 2 : ℝ) * (∑ k : Fin K, (x k)⁻¹ ^ 2 * (α k) ^ 2) + ∑ k : Fin K, Real.log (x k) := by
  rw [gaussianLogPartition_def, dotProduct_gaussianDiagInvSq_mulVec]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- For any fixed scale vector $x \in \mathbb{R}^K$ and smoothness order $r$, the Gaussian
log-partition function $\alpha \mapsto b(\alpha, x)$ is $C^r$-smooth on $\mathbb{R}^K$. -/
theorem contDiff_gaussianLogPartition {K : ℕ} (r : WithTop ℕ∞) (x : Fin K → ℝ) :
    ContDiff ℝ r (fun α ↦ gaussianLogPartition α x) := by
  have hfun : (fun α : Fin K → ℝ ↦ gaussianLogPartition α x) =
      fun α : Fin K → ℝ ↦
        (1 / 2 : ℝ) * (∑ k : Fin K, (x k)⁻¹ ^ 2 * (α k) ^ 2) + ∑ k : Fin K, Real.log (x k) :=
    funext fun α ↦ gaussianLogPartition_eq_sum α x
  rw [hfun]
  refine ContDiff.add (contDiff_const.mul ?_) contDiff_const
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin K ↦ ℝ) k).pow 2)

/-- For any fixed scale vector $x \in \mathbb{R}^K$, the Gaussian log-partition function
$\alpha \mapsto b(\alpha, x)$ is differentiable on $\mathbb{R}^K$. -/
theorem differentiable_gaussianLogPartition {K : ℕ} (x : Fin K → ℝ) :
    Differentiable ℝ (fun α ↦ gaussianLogPartition α x) :=
  (contDiff_gaussianLogPartition 1 x).differentiable (by decide)

/-- The 1D coordinate slice $t \mapsto b(\mathrm{update}(\alpha, k, t), x)$ of the Gaussian
log-partition function has derivative $[x]_k^{-2} \alpha_k$ at $t = \alpha_k$. -/
theorem hasDerivAt_update_gaussianLogPartition {K : ℕ} (k : Fin K) (α x : Fin K → ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussianLogPartition (Function.update α k t) x)
      ((x k)⁻¹ ^ 2 * α k) (α k) := by
  have hterm : ∀ j : Fin K,
      HasDerivAt (fun t : ℝ ↦ (x j)⁻¹ ^ 2 * (Function.update α k t j) ^ 2)
        (if j = k then (x k)⁻¹ ^ 2 * (2 * α k) else 0) (α k) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, ↓reduceIte]
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * α j) (α j) := by
        convert hasDerivAt_pow 2 (α j) using 1
        ring
      exact hpow.const_mul ((x j)⁻¹ ^ 2)
    · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
      exact hasDerivAt_const (α k) ((x j)⁻¹ ^ 2 * (α j) ^ 2)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  have hMain := (hsum.const_mul (1 / 2 : ℝ)).add_const (∑ j : Fin K, Real.log (x j))
  have hfun :
      (fun t : ℝ ↦
        (1 / 2 : ℝ) * (∑ j : Fin K, (x j)⁻¹ ^ 2 * (Function.update α k t j) ^ 2) +
          ∑ j : Fin K, Real.log (x j)) =
      fun t : ℝ ↦ gaussianLogPartition (Function.update α k t) x :=
    funext fun t ↦ (gaussianLogPartition_eq_sum (Function.update α k t) x).symm
  rw [hfun] at hMain
  convert hMain using 1
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- First-order coordinate partial derivative of `gaussianLogPartition`:
$$\frac{\partial b}{\partial \alpha_k}(\alpha, x) = [x]_k^{-2} \alpha_k.$$ -/
theorem partialDeriv_gaussianLogPartition {K : ℕ} (k : Fin K) (α x : Fin K → ℝ) :
    partialDeriv k (fun α' ↦ gaussianLogPartition α' x) α = (x k)⁻¹ ^ 2 * α k :=
  (hasDerivAt_update_gaussianLogPartition k α x).deriv

/-- Coordinate gradient of `gaussianLogPartition`:
$$\nabla_{\alpha} b(\alpha, x) = \mathrm{diag}(x)^{-2} \alpha.$$ -/
theorem grad_gaussianLogPartition {K : ℕ} (α x : Fin K → ℝ) :
    grad (fun α' ↦ gaussianLogPartition α' x) α = gaussianDiagInvSq x *ᵥ α := by
  ext k
  rw [grad_apply, partialDeriv_gaussianLogPartition, gaussianDiagInvSq_mulVec]

/-- Second-order coordinate partial derivative of `gaussianLogPartition`:
$$\frac{\partial^2 b}{\partial \alpha_k \partial \alpha_j}(\alpha, x) =
  \bigl[\mathrm{diag}(x)^{-2}\bigr]_{j, k}.$$ -/
theorem partialDeriv_partialDeriv_gaussianLogPartition {K : ℕ} (j k : Fin K) (α x : Fin K → ℝ) :
    partialDeriv k (partialDeriv j (fun α' ↦ gaussianLogPartition α' x)) α =
      gaussianDiagInvSq x j k := by
  have h1 : partialDeriv j (fun α' ↦ gaussianLogPartition α' x) =
      fun α' : Fin K → ℝ ↦ (x j)⁻¹ ^ 2 * α' j :=
    funext fun α' ↦ partialDeriv_gaussianLogPartition j α' x
  rw [h1, partialDeriv_def]
  by_cases hjk : j = k
  · subst hjk
    simp only [Function.update_self, gaussianDiagInvSq_apply_same]
    have hd : HasDerivAt (fun t : ℝ ↦ (x j)⁻¹ ^ 2 * t) ((x j)⁻¹ ^ 2 * 1) (α j) :=
      (hasDerivAt_id (α j)).const_mul ((x j)⁻¹ ^ 2)
    rw [hd.deriv, mul_one]
  · simp only [Function.update_of_ne hjk, gaussianDiagInvSq_apply_of_ne x hjk, deriv_const]

/-- Coordinate Hessian matrix of `gaussianLogPartition`:
$$\nabla_{\alpha}^2 b(\alpha, x) = \mathrm{diag}(x)^{-2}.$$ -/
theorem hessian_gaussianLogPartition {K : ℕ} (α x : Fin K → ℝ) :
    hessian (fun α' ↦ gaussianLogPartition α' x) α = gaussianDiagInvSq x := by
  ext j k
  exact partialDeriv_partialDeriv_gaussianLogPartition j k α x

/-- Third-order coordinate partial derivatives of `gaussianLogPartition` vanish identically:
$$\frac{\partial^3 b}{\partial \alpha_l \partial \alpha_k \partial \alpha_j}(\alpha, x) = 0.$$ -/
theorem partialDeriv3_gaussianLogPartition {K : ℕ} (j k l : Fin K) (α x : Fin K → ℝ) :
    partialDeriv3 j k l (fun α' ↦ gaussianLogPartition α' x) α = 0 := by
  rw [partialDeriv3_def]
  have h2 : partialDeriv k (partialDeriv j (fun α' ↦ gaussianLogPartition α' x)) =
      fun _ : Fin K → ℝ ↦ gaussianDiagInvSq x j k :=
    funext fun α' ↦ partialDeriv_partialDeriv_gaussianLogPartition j k α' x
  rw [h2, partialDeriv_def, deriv_const]

/-! ### Part 2: Coupled `gaussianExpFamily` and Canonical Partition, Density, and Measure -/

private noncomputable def posScaleVar {K : ℕ} (x : PosScaleVec K) (k : Fin K) : ℝ≥0 :=
  Real.toNNReal ((x.val k) ^ 2)

private lemma coe_posScaleVar {K : ℕ} (x : PosScaleVec K) (k : Fin K) :
    ((posScaleVar x k : ℝ≥0) : ℝ) = (x.val k) ^ 2 :=
  Real.coe_toNNReal _ (sq_nonneg (x.val k))

private lemma posScaleVar_ne_zero {K : ℕ} (x : PosScaleVec K) (k : Fin K) :
    posScaleVar x k ≠ 0 := by
  intro h
  have h0 : (x.val k) ^ 2 = 0 := by
    rw [← coe_posScaleVar x k, h, NNReal.coe_zero]
  exact x.ne_zero k (sq_eq_zero_iff.mp h0)

/-- Factorization of `gaussianCondDensity α x.val y` as the product of 1D Mathlib Gaussian
densities `gaussianPDFReal (α k) (Real.toNNReal ((x.val k) ^ 2)) (y k)` over coordinates
$k \in \mathrm{Fin}\,K$. -/
theorem gaussianCondDensity_eq_prod_gaussianPDFReal {K : ℕ}
    (α : Fin K → ℝ) (x : PosScaleVec K) (y : Fin K → ℝ) :
    gaussianCondDensity α x.val y =
      ∏ k : Fin K,
        gaussianPDFReal (α k) (Real.toNNReal ((x.val k) ^ 2)) (y k) := by
  have hcoord : ∀ k : Fin K,
      gaussianPDFReal (α k) (Real.toNNReal ((x.val k) ^ 2)) (y k) =
        (Real.sqrt (2 * Real.pi) * x.val k)⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * ((y k - α k) * ((x.val k)⁻¹ ^ 2 * (y k - α k)))) := by
    intro k
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg (x.val k))]
    dsimp only
    have hsqrt : Real.sqrt (2 * Real.pi * (x.val k) ^ 2) = Real.sqrt (2 * Real.pi) * x.val k := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (x.pos k).le]
    rw [hsqrt]
    congr 2
    simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [gaussianCondDensity_def, dotProduct_gaussianDiagInvSq_mulVec]
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum,
    Pi.sub_apply]

private lemma expFamilyIntegrand_gaussian_eq {K : ℕ}
    (α : Fin K → ℝ) (x : PosScaleVec K) (y : Fin K → ℝ) :
    expFamilyIntegrand (gaussianBaseDensity x.val) (gaussianEmbedding x.val) α y =
      Real.exp (gaussianLogPartition α x.val) *
        ∏ k : Fin K, gaussianPDFReal (α k) (posScaleVar x k) (y k) := by
  rw [show (∏ k : Fin K, gaussianPDFReal (α k) (posScaleVar x k) (y k)) =
      ∏ k : Fin K, gaussianPDFReal (α k) (Real.toNNReal ((x.val k) ^ 2)) (y k) from rfl,
    ← gaussianCondDensity_eq_prod_gaussianPDFReal α x y,
    gaussianCondDensity_eq_expFamily α x.property y, expFamilyIntegrand_apply]
  have hmul :
      Real.exp (gaussianLogPartition α x.val) *
          (gaussianBaseDensity x.val y *
            Real.exp ((α ⬝ᵥ gaussianEmbedding x.val y) - gaussianLogPartition α x.val)) =
        gaussianBaseDensity x.val y *
          (Real.exp (gaussianLogPartition α x.val) *
            Real.exp ((α ⬝ᵥ gaussianEmbedding x.val y) - gaussianLogPartition α x.val)) := by
    ring
  rw [hmul, ← Real.exp_add, add_sub_cancel]
  rfl

private lemma integrable_expFamilyIntegrand_gaussian {K : ℕ}
    (α : Fin K → ℝ) (x : PosScaleVec K) :
    Integrable (expFamilyIntegrand (gaussianBaseDensity x.val) (gaussianEmbedding x.val) α)
      volume := by
  have hfun :
      expFamilyIntegrand (gaussianBaseDensity x.val) (gaussianEmbedding x.val) α =
        fun y : Fin K → ℝ ↦
          Real.exp (gaussianLogPartition α x.val) *
            ∏ k : Fin K, gaussianPDFReal (α k) (posScaleVar x k) (y k) :=
    funext fun y ↦ expFamilyIntegrand_gaussian_eq α x y
  rw [hfun, show (volume : Measure (Fin K → ℝ)) = Measure.pi (fun _ : Fin K ↦ (volume : Measure ℝ))
    from rfl]
  exact (MeasureTheory.Integrable.fintype_prod
    (μ := fun _ : Fin K ↦ (volume : Measure ℝ))
    (fun k ↦ integrable_gaussianPDFReal (α k) (posScaleVar x k))).const_mul _

private lemma partitionFn_gaussian_eq {K : ℕ} (α : Fin K → ℝ) (x : PosScaleVec K) :
    partitionFn volume (gaussianBaseDensity x.val) (gaussianEmbedding x.val) α =
      Real.exp (gaussianLogPartition α x.val) := by
  rw [partitionFn_apply]
  simp_rw [expFamilyIntegrand_gaussian_eq, integral_const_mul]
  rw [show (volume : Measure (Fin K → ℝ)) = Measure.pi (fun _ : Fin K ↦ (volume : Measure ℝ))
    from rfl, MeasureTheory.integral_fintype_prod_eq_prod]
  have hone : ∀ k : Fin K, ∫ t : ℝ, gaussianPDFReal (α k) (posScaleVar x k) t = 1 :=
    fun k ↦ integral_gaussianPDFReal_eq_one (α k) (posScaleVar_ne_zero x k)
  simp [hone]

private lemma measurable_gaussianBaseDensity {K : ℕ} (x : Fin K → ℝ) :
    Measurable (gaussianBaseDensity x) := by
  have hfun : gaussianBaseDensity x = fun y : Fin K → ℝ ↦
      (Real.sqrt (2 * Real.pi) ^ K)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin K, y k * ((x k)⁻¹ ^ 2 * y k)) := by
    ext y
    rw [gaussianBaseDensity_def, dotProduct_gaussianDiagInvSq_mulVec]
  rw [hfun]
  refine measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul ?_))
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_pi_apply k).mul (measurable_const.mul (measurable_pi_apply k))

private lemma measurable_gaussianEmbedding {K : ℕ} (x : Fin K → ℝ) :
    Measurable (gaussianEmbedding x) :=
  measurable_pi_iff.mpr fun k ↦ by
    have hfun : (fun y : Fin K → ℝ ↦ gaussianEmbedding x y k) = fun y ↦ (x k)⁻¹ ^ 2 * y k :=
      funext fun y ↦ gaussianEmbedding_apply x y k
    have hk : Measurable (fun y : Fin K → ℝ ↦ y k) := measurable_pi_apply k
    rw [hfun]
    exact hk.const_mul ((x k)⁻¹ ^ 2)

/-- The diagonal-covariance conditional Gaussian model packaged as a genuinely coupled
`ConditionalExponentialFamily` on positive scale vectors $\mathcal{X} = (0, \infty)^K$ and
$\mathcal{Y} = \mathbb{R}^K$, with Lebesgue reference measure `volume`, base density
$$h(x, y) = \frac{1}{\sqrt{2\pi}^K}
  \exp\Bigl(-\frac{1}{2} y^{\mathrm{T}} \mathrm{diag}(x)^{-2} y\Bigr),$$
and sufficient-statistic embedding $f(x, y) = \mathrm{diag}(x)^{-2} y$.

Absorbing the $\alpha$-independent quadratic factor
$\exp(-\frac{1}{2} y^{\mathrm{T}} \mathrm{diag}(x)^{-2} y)$ into $h(x, y)$ yields the exact
sufficient statistic $f(x, y) = \mathrm{diag}(x)^{-2} y$ and log-partition function
$b(\alpha, x) = \frac{1}{2} \alpha^{\mathrm{T}} \mathrm{diag}(x)^{-2} \alpha +
\sum_{k=1}^K \log [x]_k$, so that the canonical exponential-family log-partition function, density,
and measure coincide identically with `gaussianLogPartition α x.val`,
`gaussianCondDensity α x.val y`, and `gaussianCondMeasure α x.val`. -/
noncomputable def gaussianExpFamily {K : ℕ} :
    ConditionalExponentialFamily K (PosScaleVec K) (Fin K → ℝ) where
  paramDomain := Set.univ
  isOpen_paramDomain := isOpen_univ
  refMeasure := volume
  baseDensity x y := gaussianBaseDensity x.val y
  embedding x y := gaussianEmbedding x.val y
  baseDensity_pos x y := gaussianBaseDensity_pos x.val y
  measurable_baseDensity x := measurable_gaussianBaseDensity x.val
  measurable_embedding x := measurable_gaussianEmbedding x.val
  paramDomain_subset_naturalParamDomain x α _ := by
    rw [mem_naturalParamDomain_iff]
    refine ⟨integrable_expFamilyIntegrand_gaussian α x, ?_⟩
    rw [partitionFn_gaussian_eq]
    exact Real.exp_pos _

/-- Parameter domain of `gaussianExpFamily`. -/
@[simp, grind =]
theorem gaussianExpFamily_paramDomain {K : ℕ} :
    (gaussianExpFamily (K := K)).paramDomain = Set.univ := by rfl

/-- Reference measure of `gaussianExpFamily`. -/
@[simp, grind =]
theorem gaussianExpFamily_refMeasure {K : ℕ} :
    (gaussianExpFamily (K := K)).refMeasure = volume := by rfl

/-- Base density of `gaussianExpFamily`. -/
@[simp, grind =]
theorem gaussianExpFamily_baseDensity {K : ℕ} (x : PosScaleVec K) (y : Fin K → ℝ) :
    gaussianExpFamily.baseDensity x y = gaussianBaseDensity x.val y := by rfl

/-- Semantic embedding of `gaussianExpFamily`. -/
@[simp, grind =]
theorem gaussianExpFamily_embedding {K : ℕ} (x : PosScaleVec K) (y : Fin K → ℝ) :
    gaussianExpFamily.embedding x y = gaussianEmbedding x.val y := by rfl

/-- Canonical log-partition function of `gaussianExpFamily` equals `gaussianLogPartition`:
$$b(\alpha, x) = \frac{1}{2} \alpha^{\mathrm{T}} \mathrm{diag}(x)^{-2} \alpha +
  \sum_{k=1}^K \log [x]_k.$$ -/
theorem gaussianExpFamily_logPartition_eq {K : ℕ} (α : Fin K → ℝ) (x : PosScaleVec K) :
    gaussianExpFamily.logPartition α x = gaussianLogPartition α x.val := by
  rw [ConditionalExponentialFamily.logPartition_def, ProbabilityTheory.logPartition_apply,
    gaussianExpFamily_refMeasure]
  have hbd : gaussianExpFamily.baseDensity x = gaussianBaseDensity x.val :=
    funext fun y ↦ gaussianExpFamily_baseDensity x y
  have hemb : gaussianExpFamily.embedding x = gaussianEmbedding x.val :=
    funext fun y ↦ gaussianExpFamily_embedding x y
  rw [hbd, hemb, partitionFn_gaussian_eq, Real.log_exp]

/-- Canonical conditional density of `gaussianExpFamily` equals `gaussianCondDensity`:
$$P_{Y \mid X}^{(\alpha)}(y \mid x) = \frac{1}{\sqrt{2\pi}^K \prod_{k=1}^K [x]_k}
  \exp\Bigl(-\frac{1}{2} (y - \alpha)^{\mathrm{T}} \mathrm{diag}(x)^{-2} (y - \alpha)\Bigr).$$ -/
theorem gaussianExpFamily_condDensity_eq {K : ℕ}
    (α : Fin K → ℝ) (x : PosScaleVec K) (y : Fin K → ℝ) :
    gaussianExpFamily.toConditionalDensityFamily.condDensity α x y =
      gaussianCondDensity α x.val y := by
  rw [ConditionalExponentialFamily.toConditionalDensityFamily_condDensity,
    gaussianExpFamily_baseDensity, gaussianExpFamily_embedding,
    gaussianExpFamily_logPartition_eq, ← gaussianCondDensity_eq_expFamily α x.property y]

/-- Canonical conditional log-density of `gaussianExpFamily`. -/
theorem gaussianExpFamily_logDensity_eq {K : ℕ}
    (α : Fin K → ℝ) (x : PosScaleVec K) (y : Fin K → ℝ) :
    gaussianExpFamily.toConditionalDensityFamily.logDensity α x y =
      Real.log (gaussianCondDensity α x.val y) := by
  rw [ConditionalDensityFamily.logDensity_def, gaussianExpFamily_condDensity_eq]

/-- Canonical conditional probability measure of `gaussianExpFamily` equals the product Gaussian
measure `gaussianCondMeasure α x.val` ($\mathcal{N}(\alpha, \mathrm{diag}(x)^2)$). -/
theorem gaussianExpFamily_condMeasure_eq {K : ℕ} (α : Fin K → ℝ) (x : PosScaleVec K) :
    gaussianExpFamily.condMeasure α x = gaussianCondMeasure α x.val := by
  rw [← ConditionalExponentialFamily.toConditionalDensityFamily_condMeasure,
    ConditionalDensityFamily.condMeasure_def,
    ConditionalExponentialFamily.toConditionalDensityFamily_refMeasure,
    gaussianExpFamily_refMeasure]
  have hdens :
      (fun y : Fin K → ℝ ↦
        ENNReal.ofReal (gaussianExpFamily.toConditionalDensityFamily.condDensity α x y)) =
      fun y : Fin K → ℝ ↦ ∏ k : Fin K, gaussianPDF (α k) (posScaleVar x k) (y k) := by
    ext y
    rw [gaussianExpFamily_condDensity_eq, gaussianCondDensity_eq_prod_gaussianPDFReal,
      ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ gaussianPDFReal_nonneg _ _ _)]
    exact Finset.prod_congr rfl fun k _ ↦ (gaussianPDF_def (α k) (posScaleVar x k)).symm ▸ rfl
  rw [hdens, show (volume : Measure (Fin K → ℝ)) = Measure.pi (fun _ : Fin K ↦ (volume : Measure ℝ))
    from rfl]
  have hfactor : ∀ k : Fin K,
      (volume : Measure ℝ).withDensity (gaussianPDF (α k) (posScaleVar x k)) =
        gaussianReal (α k) (posScaleVar x k) :=
    fun k ↦ (gaussianReal_of_var_ne_zero (α k) (posScaleVar_ne_zero x k)).symm
  have : ∀ k : Fin K,
      SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF (α k) (posScaleVar x k))) := by
    intro k
    rw [hfactor k]
    infer_instance
  rw [← TauCeti.pi_withDensity (fun _ : Fin K ↦ (volume : Measure ℝ))
    (fun k ↦ measurable_gaussianPDF (α k) (posScaleVar x k))]
  simp_rw [hfactor]
  rw [gaussianCondMeasure_def]
  congr 1
  funext k
  congr 1
  exact Subtype.ext (coe_posScaleVar x k)

/-! ### Part 3: Score, Hessian, FIM, Third-Derivative, and Conditional KL Identities -/

/-- Score vector of `gaussianExpFamily`:
$$\nabla_{\alpha} \log P_{Y \mid X}^{(\alpha)}(y \mid x) = \mathrm{diag}(x)^{-2}(y - \alpha).$$ -/
theorem gaussianExpFamily_score_eq {K : ℕ} (α : Fin K → ℝ) (x : PosScaleVec K) (y : Fin K → ℝ) :
    gaussianExpFamily.toConditionalDensityFamily.score α x y = gaussianScore α x.val y := by
  rw [gaussianExpFamily.score_toConditionalDensityFamily (Set.mem_univ α) x y,
    gaussianExpFamily_embedding]
  have hlp : (fun α' : Fin K → ℝ ↦ gaussianExpFamily.logPartition α' x) =
      fun α' : Fin K → ℝ ↦ gaussianLogPartition α' x.val :=
    funext fun α' ↦ gaussianExpFamily_logPartition_eq α' x
  rw [hlp, grad_gaussianLogPartition, gaussianScore_eq_gaussianEmbedding_sub]

/-- Log-density Hessian of `gaussianExpFamily`:
$$\nabla_{\alpha}^2 \log P_{Y \mid X}^{(\alpha)}(y \mid x) = -\mathrm{diag}(x)^{-2}.$$ -/
theorem gaussianExpFamily_logDensityHessian_eq {K : ℕ}
    (α : Fin K → ℝ) (x : PosScaleVec K) (y : Fin K → ℝ) :
    gaussianExpFamily.toConditionalDensityFamily.logDensityHessian α x y =
      -gaussianDiagInvSq x.val := by
  rw [gaussianExpFamily.logDensityHessian_toConditionalDensityFamily (Set.mem_univ α) x y]
  have hlp : (fun α' : Fin K → ℝ ↦ gaussianExpFamily.logPartition α' x) =
      fun α' : Fin K → ℝ ↦ gaussianLogPartition α' x.val :=
    funext fun α' ↦ gaussianExpFamily_logPartition_eq α' x
  rw [hlp, hessian_gaussianLogPartition]

/-- Fisher information matrix of `gaussianExpFamily`:
$$J(\alpha; x) = \mathrm{diag}(x)^{-2}.$$ -/
theorem gaussianExpFamily_fim_eq {K : ℕ} (α : Fin K → ℝ) (x : PosScaleVec K) :
    gaussianExpFamily.toConditionalDensityFamily.fim α x = gaussianDiagInvSq x.val := by
  rw [gaussianExpFamily.fim_toConditionalDensityFamily (Set.mem_univ α) x]
  have hlp : (fun α' : Fin K → ℝ ↦ gaussianExpFamily.logPartition α' x) =
      fun α' : Fin K → ℝ ↦ gaussianLogPartition α' x.val :=
    funext fun α' ↦ gaussianExpFamily_logPartition_eq α' x
  rw [hlp, hessian_gaussianLogPartition]

/-- Empirical average Hessian of `gaussianExpFamily`:
$$\nabla^{\mathrm{T}} l(\alpha; y^n) = -\frac{1}{n} \sum_{i=1}^n \mathrm{diag}(x_i)^{-2}.$$ -/
theorem gaussianExpFamily_avgHessian_eq {K n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) :
    gaussianExpFamily.toConditionalDensityFamily.avgHessian α x y =
      -((n : ℝ)⁻¹ • ∑ i : Fin n, gaussianDiagInvSq (x i).val) := by
  rw [ConditionalDensityFamily.avgHessian_eq_inv_smul_sum_logDensityHessian]
  simp_rw [gaussianExpFamily_logDensityHessian_eq]
  rw [Finset.sum_neg_distrib, smul_neg]

/-- Average demonstration Fisher information matrix of `gaussianExpFamily`:
$$\bar{J}(\alpha; x^n) = \frac{1}{n} \sum_{i=1}^n \mathrm{diag}(x_i)^{-2}.$$ -/
theorem gaussianExpFamily_avgDemFIM_eq {K n : ℕ}
    (α : Fin K → ℝ) (x : Fin n → PosScaleVec K) :
    gaussianExpFamily.toConditionalDensityFamily.avgDemFIM α x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gaussianDiagInvSq (x i).val := by
  rw [ConditionalDensityFamily.avgDemFIM_def]
  simp_rw [gaussianExpFamily_fim_eq]

/-- Third-order coordinate partial derivatives of `gaussianExpFamily`'s log-density vanish
identically. -/
theorem gaussianExpFamily_partialDeriv3_logDensity_eq {K : ℕ}
    (j k l : Fin K) (α : Fin K → ℝ) (x : PosScaleVec K) (y : Fin K → ℝ) :
    partialDeriv3 j k l
        (fun α' ↦ gaussianExpFamily.toConditionalDensityFamily.logDensity α' x y) α = 0 := by
  rw [gaussianExpFamily.partialDeriv3_toConditionalDensityFamily (Set.mem_univ α) x y j k l]
  have hlp : (fun α' : Fin K → ℝ ↦ gaussianExpFamily.logPartition α' x) =
      fun α' : Fin K → ℝ ↦ gaussianLogPartition α' x.val :=
    funext fun α' ↦ gaussianExpFamily_logPartition_eq α' x
  rw [hlp, partialDeriv3_gaussianLogPartition, neg_zero]

/-- Closed-form conditional KL divergence for `gaussianExpFamily`:
$$D_{\mathrm{KL}}\bigl(\mathcal{N}(\alpha_{\mathrm{true}}, \mathrm{diag}(x_{\mathrm{Q}})^2)
  \parallel \mathcal{N}(\alpha_{\mathrm{est}}, \mathrm{diag}(x_{\mathrm{Q}})^2)\bigr) =
  \frac{1}{2} (\alpha_{\mathrm{est}} - \alpha_{\mathrm{true}})^{\mathrm{T}}
  \mathrm{diag}(x_{\mathrm{Q}})^{-2} (\alpha_{\mathrm{est}} - \alpha_{\mathrm{true}}).$$ -/
theorem gaussianExpFamily_condKLDiv_eq {K : ℕ}
    (αTrue αEst : Fin K → ℝ) (xQ : PosScaleVec K) :
    gaussianExpFamily.toConditionalDensityFamily.condKLDiv αTrue αEst xQ =
      (1 / 2 : ℝ) * ((αEst - αTrue) ⬝ᵥ (gaussianDiagInvSq xQ.val *ᵥ (αEst - αTrue))) := by
  rw [gaussianExpFamily.condKLDiv_toConditionalDensityFamily
    (Set.mem_univ αTrue) (Set.mem_univ αEst) xQ]
  have hlp : (fun α' : Fin K → ℝ ↦ gaussianExpFamily.logPartition α' xQ) =
      fun α' : Fin K → ℝ ↦ gaussianLogPartition α' xQ.val :=
    funext fun α' ↦ gaussianExpFamily_logPartition_eq α' xQ
  rw [hlp, grad_gaussianLogPartition, gaussianExpFamily_logPartition_eq,
    gaussianExpFamily_logPartition_eq]
  simp only [gaussianLogPartition_def, dotProduct, gaussianDiagInvSq_mulVec, Pi.sub_apply]
  have h1 :
      (1 / 2 : ℝ) * (∑ k : Fin K, αEst k * ((xQ.val k)⁻¹ ^ 2 * αEst k)) +
          (∑ k : Fin K, Real.log (xQ.val k)) -
        ((1 / 2 : ℝ) * (∑ k : Fin K, αTrue k * ((xQ.val k)⁻¹ ^ 2 * αTrue k)) +
          ∑ k : Fin K, Real.log (xQ.val k)) =
      (1 / 2 : ℝ) * ∑ k : Fin K,
        (αEst k * ((xQ.val k)⁻¹ ^ 2 * αEst k) - αTrue k * ((xQ.val k)⁻¹ ^ 2 * αTrue k)) := by
    rw [Finset.sum_sub_distrib]
    linarith
  rw [h1]
  have h2 :
      (∑ k : Fin K, (xQ.val k)⁻¹ ^ 2 * αTrue k * (αEst k - αTrue k)) =
      (1 / 2 : ℝ) * ∑ k : Fin K, (2 * ((xQ.val k)⁻¹ ^ 2 * αTrue k * (αEst k - αTrue k))) := by
    rw [← Finset.mul_sum]
    ring
  rw [h2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Part 4: Regularity Assumptions 1–5, Bartlett's Second Identity, and Joint Non-Vacuity -/

/-- Zero-mean score (`HasZeroMeanScore`) holds automatically for `gaussianExpFamily` via
`ExpFamilyCalc`. -/
theorem gaussianExpFamily_hasZeroMeanScore {K : ℕ} :
    (gaussianExpFamily (K := K)).toConditionalDensityFamily.HasZeroMeanScore :=
  gaussianExpFamily.hasZeroMeanScore_toConditionalDensityFamily

/-- Bartlett's second identity (`HasScoreCovarianceFIM`) holds automatically for
`gaussianExpFamily` via `ExpFamilyCalc`. -/
theorem gaussianExpFamily_hasScoreCovarianceFIM {K n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → PosScaleVec K) :
    gaussianExpFamily.toConditionalDensityFamily.HasScoreCovarianceFIM αTrue x := by
  rw [ConditionalDensityFamily.hasScoreCovarianceFIM_iff]
  have hReg := (ConditionalDensityFamily.hasZeroMeanScore_iff _).mp
    (gaussianExpFamily (K := K)).hasZeroMeanScore_toConditionalDensityFamily
  have hmem : αTrue ∈ (gaussianExpFamily (K := K)).toConditionalDensityFamily.paramDomain := by
    simp
  simp_rw [ConditionalExponentialFamily.toConditionalDensityFamily_condMeasure]
  refine ⟨fun i k ↦ by
      simpa only [ConditionalExponentialFamily.toConditionalDensityFamily_condMeasure] using
        (hReg (x i) αTrue hmem k).1,
    fun i j k ↦ gaussianExpFamily.integrable_score_mul_score_condMeasure
      (Set.mem_univ αTrue) (x i) j k,
    fun i j k ↦ gaussianExpFamily.integral_score_mul_score_eq_fim
      (Set.mem_univ αTrue) (x i) j k⟩

/-- Uniform Fisher information upper bound (`HasBoundedFIM`) for `gaussianExpFamily` under the
scale lower bounds $c_1^{-1/2} \le [x_{\mathrm{Q}}]_k$ and $c_1^{-1/2} \le [x_i]_k$
($c_1 > 0$). -/
theorem gaussianExpFamily_hasBoundedFIM {K n : ℕ}
    {xQ : PosScaleVec K} {x : Fin n → PosScaleVec K} {c₁ : ℝ}
    (hc₁ : 0 < c₁)
    (hxQ : ∀ k : Fin K, c₁ ^ (-(1 / 2 : ℝ)) ≤ xQ.val k)
    (hx : ∀ i : Fin n, ∀ k : Fin K, c₁ ^ (-(1 / 2 : ℝ)) ≤ (x i).val k) :
    gaussianExpFamily.toConditionalDensityFamily.HasBoundedFIM xQ x c₁ := by
  rw [ConditionalDensityFamily.hasBoundedFIM_iff]
  refine ⟨hc₁, fun α _ ↦ ?_, fun α _ i ↦ ?_⟩
  · rw [gaussianExpFamily_fim_eq]
    exact (gaussianDiagInvSq_posDef_and_ub_of_rpow_le hc₁ hxQ).2
  · rw [gaussianExpFamily_fim_eq]
    exact (gaussianDiagInvSq_posDef_and_ub_of_rpow_le hc₁ (hx i)).2

/-- When $0 < c_2$, $0 < c_1$, $n \ge 1$, and $c_1^{-1/2} \le [x_i]_k \le c_2^{-1/2}$ for all
$i, k$, the average demonstration Fisher information matrix
$\bar{J} = \frac{1}{n} \sum_{i=1}^n \mathrm{diag}(x_i)^{-2}$ satisfies $\bar{J} \succeq c_2 I$. -/
theorem posSemidef_avg_gaussianDiagInvSq_sub {K n : ℕ} [NeZero n]
    {x : Fin n → PosScaleVec K} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx_lo : ∀ i : Fin n, ∀ k : Fin K, c₁ ^ (-(1 / 2 : ℝ)) ≤ (x i).val k)
    (hx_hi : ∀ i : Fin n, ∀ k : Fin K, (x i).val k ≤ c₂ ^ (-(1 / 2 : ℝ))) :
    (((n : ℝ)⁻¹ • ∑ i : Fin n, gaussianDiagInvSq (x i).val) -
      c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdiag : ((n : ℝ)⁻¹ • ∑ i : Fin n, gaussianDiagInvSq (x i).val) -
      c₂ • (1 : Matrix (Fin K) (Fin K) ℝ) =
      Matrix.diagonal (fun k : Fin K ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) - c₂) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [gaussianDiagInvSq_apply_same, Matrix.sum_apply]
    · simp [gaussianDiagInvSq_apply_of_ne _ hjk, Matrix.sum_apply, hjk]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro k
  have hsum : (n : ℝ) * c₂ ≤ ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 := by
    calc (n : ℝ) * c₂
        = ∑ _i : Fin n, c₂ := by simp
      _ ≤ ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 := Finset.sum_le_sum fun i _ ↦
          le_inv_sq_of_le_rpow_neg_half hc₂
            (inv_sq_le_of_rpow_neg_half_le hc₁ (hx_lo i k)).1 (hx_hi i k)
  have havg : c₂ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 := by
    rw [le_inv_mul_iff₀ hn_pos]
    exact hsum
  linarith

/-- Empirical average Hessian minimum singular value lower bound
(`HasHessianSingularValueLowerBound`) for `gaussianExpFamily` under the scale bounds
$c_1^{-1/2} \le [x_i]_k \le c_2^{-1/2}$ ($0 < c_2$, $0 < c_1$, $K \ge 1$, $n \ge 1$). -/
theorem gaussianExpFamily_hasHessianSingularValueLowerBound {K n : ℕ} [NeZero K] [NeZero n]
    {x : Fin n → PosScaleVec K} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx_lo : ∀ i : Fin n, ∀ k : Fin K, c₁ ^ (-(1 / 2 : ℝ)) ≤ (x i).val k)
    (hx_hi : ∀ i : Fin n, ∀ k : Fin K, (x i).val k ≤ c₂ ^ (-(1 / 2 : ℝ))) :
    gaussianExpFamily.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂ := by
  rw [ConditionalDensityFamily.hasHessianSingularValueLowerBound_iff]
  refine ⟨hc₂, fun α _ y ↦ ?_⟩
  rw [gaussianExpFamily_avgHessian_eq]
  exact le_minSingularValue_neg_of_posSemidef_sub hc₂.le
    (posSemidef_avg_gaussianDiagInvSq_sub hc₁ hc₂ hx_lo hx_hi)

/-- Uniform bound on third-order partial derivatives (`HasBoundedThirdPartialDeriv`) for
`gaussianExpFamily` with any $c_3 \ge 0$ (including $c_3 = 0$, since all third-order log-density
derivatives vanish identically). -/
theorem gaussianExpFamily_hasBoundedThirdPartialDeriv {K n : ℕ}
    (xQ : PosScaleVec K) (x : Fin n → PosScaleVec K) {c₃ : ℝ} (hc₃ : 0 ≤ c₃) :
    gaussianExpFamily.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃ := by
  rw [ConditionalDensityFamily.hasBoundedThirdPartialDeriv_iff]
  refine ⟨hc₃, fun α _ y j k l ↦ ?_, fun α _ y i j k l ↦ ?_⟩
  · rw [gaussianExpFamily_partialDeriv3_logDensity_eq, abs_zero]
    exact hc₃
  · rw [gaussianExpFamily_partialDeriv3_logDensity_eq, abs_zero]
    exact hc₃

/-- For any vector $v \in \mathbb{R}^K$, $\|v\|^4 = \bigl(\sum_{k=1}^K v_k^2\bigr)^2$. -/
theorem vecNorm_pow_four_eq_sq_sum_sq {K : ℕ} (v : Fin K → ℝ) :
    vecNorm v ^ 4 = (∑ k : Fin K, (v k) ^ 2) ^ 2 := by
  have h4 : vecNorm v ^ 4 = (vecNorm v ^ 2) ^ 2 := by ring
  rw [h4, sq_vecNorm]

/-- Uniform fourth-moment score bound (`HasBoundedScoreFourthMoment`) for `gaussianExpFamily` with
constant $c_4 = (K^2 + 2K) c_1^2$ under the demonstration scale lower bound
$c_1^{-1/2} \le [x_i]_k$ ($c_1 > 0$). -/
theorem gaussianExpFamily_hasBoundedScoreFourthMoment {K n : ℕ}
    (αTrue : Fin K → ℝ) {x : Fin n → PosScaleVec K} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hx : ∀ i : Fin n, ∀ k : Fin K, c₁ ^ (-(1 / 2 : ℝ)) ≤ (x i).val k) :
    gaussianExpFamily.toConditionalDensityFamily.HasBoundedScoreFourthMoment
      αTrue x (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2) := by
  rw [ConditionalDensityFamily.hasBoundedScoreFourthMoment_iff]
  intro i
  simp_rw [ConditionalExponentialFamily.toConditionalDensityFamily_condMeasure]
  refine ⟨gaussianExpFamily.integrable_pow_four_vecNorm_score (Set.mem_univ αTrue) (x i), ?_⟩
  simp_rw [gaussianExpFamily_condMeasure_eq, gaussianExpFamily_score_eq,
    vecNorm_pow_four_eq_sq_sum_sq]
  exact integral_sum_sq_gaussianScore_sq_le αTrue hc₁ (hx i)

/-- **Joint verification of all five standing regularity assumptions and Bartlett's second identity
on `gaussianExpFamily`**: if $0 < c_2 < c_1$, $K \ge 1$, $n \ge 1$, and
$c_1^{-1/2} \le [x]_k \le c_2^{-1/2}$ for the query $x = x_{\mathrm{Q}}$ and every demonstration
$x = x_i$ ($i = 1, \dots, n$), then `gaussianExpFamily.toConditionalDensityFamily` simultaneously
satisfies `HasZeroMeanScore`, `HasBoundedFIM`, `HasHessianSingularValueLowerBound`,
`HasBoundedThirdPartialDeriv` (with $c_3 = 0$), `HasBoundedScoreFourthMoment` (with
$c_4 = (K^2 + 2K) c_1^2$), and `HasScoreCovarianceFIM`. -/
theorem gaussianExpFamily_joint_assumptions {K n : ℕ} [NeZero K] [NeZero n]
    (αTrue : Fin K → ℝ) {xQ : PosScaleVec K} {x : Fin n → PosScaleVec K} {c₁ c₂ : ℝ}
    (hc₂ : 0 < c₂) (hc₂₁ : c₂ < c₁)
    (hxQ : ∀ k : Fin K, c₁ ^ (-(1 / 2 : ℝ)) ≤ xQ.val k ∧ xQ.val k ≤ c₂ ^ (-(1 / 2 : ℝ)))
    (hx : ∀ i : Fin n, ∀ k : Fin K,
      c₁ ^ (-(1 / 2 : ℝ)) ≤ (x i).val k ∧ (x i).val k ≤ c₂ ^ (-(1 / 2 : ℝ))) :
    (gaussianExpFamily (K := K)).toConditionalDensityFamily.HasZeroMeanScore ∧
      gaussianExpFamily.toConditionalDensityFamily.HasBoundedFIM xQ x c₁ ∧
      gaussianExpFamily.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂ ∧
      gaussianExpFamily.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x 0 ∧
      gaussianExpFamily.toConditionalDensityFamily.HasBoundedScoreFourthMoment
        αTrue x (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2) ∧
      gaussianExpFamily.toConditionalDensityFamily.HasScoreCovarianceFIM αTrue x := by
  have hc₁ : 0 < c₁ := hc₂.trans hc₂₁
  exact ⟨gaussianExpFamily_hasZeroMeanScore,
    gaussianExpFamily_hasBoundedFIM hc₁ (fun k ↦ (hxQ k).1) (fun i k ↦ (hx i k).1),
    gaussianExpFamily_hasHessianSingularValueLowerBound hc₁ hc₂
      (fun i k ↦ (hx i k).1) (fun i k ↦ (hx i k).2),
    gaussianExpFamily_hasBoundedThirdPartialDeriv xQ x le_rfl,
    gaussianExpFamily_hasBoundedScoreFourthMoment αTrue hc₁ (fun i k ↦ (hx i k).1),
    gaussianExpFamily_hasScoreCovarianceFIM αTrue x⟩

/-- Concrete multi-dimensional heterogeneous witness ($K = 2$, $n = 2$, $c_1 = 4$, $c_2 = 1$,
$c_3 = 0$, $c_4 = 128$) inhabiting all five standing regularity assumptions and Bartlett's second
identity simultaneously on `gaussianExpFamily`. -/
theorem gaussianExpFamily_joint_assumptions_witness (αTrue : Fin 2 → ℝ) :
    let xQ : PosScaleVec 2 := ⟨![1, 1 / 2], fun k ↦ by fin_cases k <;> norm_num⟩
    let x : Fin 2 → PosScaleVec 2 :=
      ![⟨![1, 1], fun k ↦ by fin_cases k <;> norm_num⟩,
        ⟨![1 / 2, 1], fun k ↦ by fin_cases k <;> norm_num⟩]
    (gaussianExpFamily (K := 2)).toConditionalDensityFamily.HasZeroMeanScore ∧
      gaussianExpFamily.toConditionalDensityFamily.HasBoundedFIM xQ x 4 ∧
      gaussianExpFamily.toConditionalDensityFamily.HasHessianSingularValueLowerBound x 1 ∧
      gaussianExpFamily.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x 0 ∧
      gaussianExpFamily.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x 128 ∧
      gaussianExpFamily.toConditionalDensityFamily.HasScoreCovarianceFIM αTrue x := by
  dsimp only
  let xQ : PosScaleVec 2 := ⟨![1, 1 / 2], fun k ↦ by fin_cases k <;> norm_num⟩
  let x : Fin 2 → PosScaleVec 2 :=
    ![⟨![1, 1], fun k ↦ by fin_cases k <;> norm_num⟩,
      ⟨![1 / 2, 1], fun k ↦ by fin_cases k <;> norm_num⟩]
  have hrpow4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hrpow1 : (1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := Real.one_rpow _
  have hxQ : ∀ k : Fin 2,
      (4 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ xQ.val k ∧ xQ.val k ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro k
    rw [hrpow4, hrpow1]
    fin_cases k <;> norm_num [xQ]
  have hx : ∀ i : Fin 2, ∀ k : Fin 2,
      (4 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (x i).val k ∧ (x i).val k ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro i k
    rw [hrpow4, hrpow1]
    fin_cases i <;> fin_cases k <;> norm_num [x]
  have hjoint := gaussianExpFamily_joint_assumptions (K := 2) (n := 2)
    αTrue (xQ := xQ) (x := x) (c₁ := 4) (c₂ := 1) (by norm_num) (by norm_num) hxQ hx
  have hc4 : (((2 : ℕ) : ℝ) ^ 2 + 2 * ((2 : ℕ) : ℝ)) * (4 : ℝ) ^ 2 = 128 := by norm_num
  rwa [hc4] at hjoint

/-! ### Part 5: Explicit Closed-Form Gaussian Maximum Likelihood Estimator -/

/-- Closed-form inverse-variance-weighted maximum likelihood estimator
$$\alpha^*(y^n) = \Bigl(\sum_{i=1}^n \mathrm{diag}(x_i)^{-2}\Bigr)^{-1}
  \sum_{i=1}^n \mathrm{diag}(x_i)^{-2} y_i, \qquad
  [\alpha^*(y^n)]_k = \frac{\sum_{i=1}^n [x_i]_k^{-2} [y_i]_k}{\sum_{i=1}^n [x_i]_k^{-2}},$$
for $n$ demonstrations $(x^n, y^n)$ in `gaussianExpFamily`. -/
noncomputable def gaussianMLE {K n : ℕ}
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 * y i k

/-- Definitional expansion of `gaussianMLE`. -/
theorem gaussianMLE_def {K n : ℕ}
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) :
    gaussianMLE x y =
      fun k ↦ (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹ *
        ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 * y i k := by rfl

/-- Coordinatewise formula for `gaussianMLE`. -/
@[simp, grind =]
theorem gaussianMLE_apply {K n : ℕ}
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) (k : Fin K) :
    gaussianMLE x y k =
      (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 * y i k := by rfl

/-- When $n \ge 1$, the inverse-variance weight sum $\sum_{i=1}^n [x_i]_k^{-2}$ over positive scale
vectors is strictly positive. -/
theorem sum_inv_sq_pos {K n : ℕ} [NeZero n]
    (x : Fin n → PosScaleVec K) (k : Fin K) :
    0 < ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (NeZero.pos n))
  exact Finset.sum_pos (fun i _ ↦ sq_pos_of_ne_zero (inv_ne_zero ((x i).ne_zero k))) hne

/-- Weighted normal equation satisfied by `gaussianMLE`: for $n \ge 1$,
$$\Bigl(\sum_{i=1}^n [x_i]_k^{-2}\Bigr) [\alpha^*(y^n)]_k =
  \sum_{i=1}^n [x_i]_k^{-2} [y_i]_k.$$ -/
theorem sum_inv_sq_mul_gaussianMLE {K n : ℕ} [NeZero n]
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) (k : Fin K) :
    (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) * gaussianMLE x y k =
      ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 * y i k := by
  rw [gaussianMLE_apply, mul_inv_cancel_left₀ (sum_inv_sq_pos x k).ne']

/-- The sum of demonstration score vectors vanishes at `gaussianMLE x y` when $n \ge 1$. -/
theorem sum_gaussianScore_gaussianMLE {K n : ℕ} [NeZero n]
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) (k : Fin K) :
    ∑ i : Fin n, gaussianScore (gaussianMLE x y) (x i).val (y i) k = 0 := by
  have hsplit : (∑ i : Fin n, gaussianScore (gaussianMLE x y) (x i).val (y i) k) =
      (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 * y i k) -
        (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) * gaussianMLE x y k := by
    simp only [gaussianScore_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsplit, sum_inv_sq_mul_gaussianMLE x y k, sub_self]

/-- The empirical average score $l(\alpha^*(y^n); y^n)$ of `gaussianExpFamily` vanishes identically
at `gaussianMLE x y` for $n \ge 1$. -/
theorem avgScore_gaussianMLE {K n : ℕ} [NeZero n]
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) :
    gaussianExpFamily.toConditionalDensityFamily.avgScore (gaussianMLE x y) x y = 0 := by
  ext k
  rw [ConditionalDensityFamily.avgScore_apply, Pi.zero_apply]
  simp_rw [gaussianExpFamily_score_eq]
  rw [sum_gaussianScore_gaussianMLE x y k, mul_zero]

/-- Exact quadratic decomposition of the joint log-likelihood difference around `gaussianMLE x y`:
$$\sum_{i=1}^n \log P_{Y \mid X}^{(\alpha^*)}(y_i \mid x_i) -
  \sum_{i=1}^n \log P_{Y \mid X}^{(\alpha)}(y_i \mid x_i) =
  \frac{1}{2} \sum_{k=1}^K \Bigl(\sum_{i=1}^n [x_i]_k^{-2}\Bigr)
    ([\alpha^*]_k - \alpha_k)^2.$$ -/
theorem jointLogLikelihood_gaussianMLE_sub_eq {K n : ℕ} [NeZero n]
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) (α : Fin K → ℝ) :
    gaussianExpFamily.toConditionalDensityFamily.jointLogLikelihood (gaussianMLE x y) x y -
      gaussianExpFamily.toConditionalDensityFamily.jointLogLikelihood α x y =
      (1 / 2 : ℝ) * ∑ k : Fin K,
        (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) * (gaussianMLE x y k - α k) ^ 2 := by
  have hpoint : ∀ i : Fin n,
      gaussianExpFamily.toConditionalDensityFamily.logDensity (gaussianMLE x y) (x i) (y i) -
        gaussianExpFamily.toConditionalDensityFamily.logDensity α (x i) (y i) =
      ∑ k : Fin K,
        ((gaussianMLE x y k - α k) * (((x i).val k)⁻¹ ^ 2 * y i k) -
          (1 / 2 : ℝ) * ((x i).val k)⁻¹ ^ 2 * ((gaussianMLE x y k) ^ 2 - (α k) ^ 2)) := by
    intro i
    simp only [ConditionalExponentialFamily.toConditionalDensityFamily_logDensity,
      gaussianExpFamily_baseDensity, gaussianExpFamily_embedding,
      gaussianExpFamily_logPartition_eq, gaussianLogPartition_def,
      dotProduct, gaussianDiagInvSq_mulVec, gaussianEmbedding_apply]
    have h1 :
        (∑ k : Fin K, gaussianMLE x y k * (((x i).val k)⁻¹ ^ 2 * y i k)) -
          (∑ k : Fin K, α k * (((x i).val k)⁻¹ ^ 2 * y i k)) =
        ∑ k : Fin K, (gaussianMLE x y k - α k) * (((x i).val k)⁻¹ ^ 2 * y i k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 :
        (1 / 2 : ℝ) * (∑ k : Fin K,
            gaussianMLE x y k * (((x i).val k)⁻¹ ^ 2 * gaussianMLE x y k)) -
          (1 / 2 : ℝ) * (∑ k : Fin K, α k * (((x i).val k)⁻¹ ^ 2 * α k)) =
        ∑ k : Fin K, (1 / 2 : ℝ) * ((x i).val k)⁻¹ ^ 2 * ((gaussianMLE x y k) ^ 2 - (α k) ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_sub_distrib, ← h1, ← h2]
    ring
  rw [ConditionalDensityFamily.jointLogLikelihood_def,
    ConditionalDensityFamily.jointLogLikelihood_def, ← Finset.sum_sub_distrib]
  simp_rw [hpoint]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner :
      (∑ i : Fin n,
        ((gaussianMLE x y k - α k) * (((x i).val k)⁻¹ ^ 2 * y i k) -
          (1 / 2 : ℝ) * ((x i).val k)⁻¹ ^ 2 * ((gaussianMLE x y k) ^ 2 - (α k) ^ 2))) =
      (gaussianMLE x y k - α k) * (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 * y i k) -
        (1 / 2 : ℝ) * (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) *
          ((gaussianMLE x y k) ^ 2 - (α k) ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hinner, ← sum_inv_sq_mul_gaussianMLE x y k]
  ring

/-- Global optimality of `gaussianMLE x y` over $\mathbb{R}^K$ for `gaussianExpFamily` when
$n \ge 1$. -/
theorem isMLE_gaussianMLE {K n : ℕ} [NeZero n]
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) :
    gaussianExpFamily.toConditionalDensityFamily.IsMLE x y (gaussianMLE x y) := by
  rw [ConditionalDensityFamily.isMLE_iff,
    ConditionalExponentialFamily.toConditionalDensityFamily_paramDomain,
    gaussianExpFamily_paramDomain]
  refine ⟨Set.mem_univ _, fun α _ ↦ ?_⟩
  rw [← sub_nonneg, jointLogLikelihood_gaussianMLE_sub_eq x y α]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (sum_inv_sq_pos x k).le (sq_nonneg _)

/-- Coordinatewise estimation error of `gaussianMLE x y` relative to $\alpha_{\mathrm{true}}$:
$$[\alpha^*(y^n) - \alpha_{\mathrm{true}}]_k =
  \Bigl(\sum_{i=1}^n [x_i]_k^{-2}\Bigr)^{-1}
  \sum_{i=1}^n [x_i]_k^{-2} ([y_i]_k - [\alpha_{\mathrm{true}}]_k).$$ -/
theorem gaussianMLE_sub_apply {K n : ℕ} [NeZero n]
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) (αTrue : Fin K → ℝ) (k : Fin K) :
    (gaussianMLE x y - αTrue) k =
      (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹ *
        ∑ i : Fin n, gaussianScore αTrue (x i).val (y i) k := by
  have hw_ne : (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) ≠ 0 := (sum_inv_sq_pos x k).ne'
  simp only [Pi.sub_apply, gaussianMLE_apply, gaussianScore_apply]
  have hsum :
      (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 * (y i k - αTrue k)) =
        (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 * y i k) -
          (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) * αTrue k := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsum, mul_sub, inv_mul_cancel_left₀ hw_ne]

/-- Exact linear representation of the Gaussian MLE estimation error:
$$\alpha^*(y^n) - \alpha_{\mathrm{true}} =
  \bar{J}(\alpha_{\mathrm{true}}; x^n)^{-1} l(\alpha_{\mathrm{true}}; y^n).$$ -/
theorem gaussianMLE_sub_eq_inv_avgDemFIM_mulVec_avgScore {K n : ℕ} [NeZero n]
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ) (αTrue : Fin K → ℝ) :
    gaussianMLE x y - αTrue =
      (gaussianExpFamily.toConditionalDensityFamily.avgDemFIM αTrue x)⁻¹ *ᵥ
        gaussianExpFamily.toConditionalDensityFamily.avgScore αTrue x y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hdiag :
      gaussianExpFamily.toConditionalDensityFamily.avgDemFIM αTrue x =
        Matrix.diagonal (fun k : Fin K ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) := by
    rw [gaussianExpFamily_avgDemFIM_eq]
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [gaussianDiagInvSq_apply_same, Matrix.sum_apply]
    · simp [gaussianDiagInvSq_apply_of_ne _ hjk, Matrix.sum_apply, hjk]
  have hinv_diag :
      (Matrix.diagonal (fun k : Fin K ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2))⁻¹ =
        Matrix.diagonal (fun k : Fin K ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    have h1 :
        (fun k : Fin K ↦
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹) =
        fun _ : Fin K ↦ (1 : ℝ) := by
      ext k
      exact mul_inv_cancel₀ (mul_ne_zero (inv_ne_zero hn_ne) (sum_inv_sq_pos x k).ne')
    rw [h1, Matrix.diagonal_one]
  ext k
  rw [gaussianMLE_sub_apply x y αTrue k, hdiag, hinv_diag, Matrix.mulVec_diagonal,
    ConditionalDensityFamily.avgScore_apply]
  simp_rw [gaussianExpFamily_score_eq]
  rw [mul_inv, inv_inv]
  have hcancel :
      (n : ℝ) * (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹ *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, gaussianScore αTrue (x i).val (y i) k) =
        (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹ *
          ((n : ℝ) * (n : ℝ)⁻¹ * ∑ i : Fin n, gaussianScore αTrue (x i).val (y i) k) := by
    ring
  rw [hcancel, mul_inv_cancel₀ hn_ne, one_mul]

/-- Closed-form conditional KL divergence at the Gaussian MLE $\alpha^*(y^n)$:
$$D_{\mathrm{KL}}\bigl(P_{Y \mid X}^{(\alpha_{\mathrm{true}})} \parallel
  P_{Y \mid X}^{(\alpha^*(y^n))}\bigr) =
  \frac{1}{2} \sum_{k=1}^K [x_{\mathrm{Q}}]_k^{-2}
    \Bigl(\sum_{i=1}^n [x_i]_k^{-2}\Bigr)^{-2}
    \Bigl(\sum_{i=1}^n [x_i]_k^{-2} ([y_i]_k - [\alpha_{\mathrm{true}}]_k)\Bigr)^2.$$ -/
theorem gaussianExpFamily_condKLDiv_gaussianMLE {K n : ℕ} [NeZero n]
    (x : Fin n → PosScaleVec K) (y : Fin n → Fin K → ℝ)
    (αTrue : Fin K → ℝ) (xQ : PosScaleVec K) :
    gaussianExpFamily.toConditionalDensityFamily.condKLDiv αTrue (gaussianMLE x y) xQ =
      (1 / 2 : ℝ) * ∑ k : Fin K,
        (xQ.val k)⁻¹ ^ 2 * ((∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹) ^ 2 *
          (∑ i : Fin n, gaussianScore αTrue (x i).val (y i) k) ^ 2 := by
  rw [gaussianExpFamily_condKLDiv_eq, dotProduct_gaussianDiagInvSq_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gaussianMLE_sub_apply x y αTrue k]
  ring

end Papers.arxiv_2606_28926

end
