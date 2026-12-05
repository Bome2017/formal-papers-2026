module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Ye, Xue-Xin Wei, "A Flow Matching
   Framework for Neural Representational Dissimilarity", arXiv:2609.31544 (v1),
   https://arxiv.org/abs/2609.31544v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_31544.Defs
public import Papers.arxiv_2609_31544.GaussianFisher
public import Papers.arxiv_2609_31544.TranslationMetrics
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2609_31544.AffineDecomposition
import Papers.arxiv_2609_31544.LinearFisher

/-!
# Population Negative Log-Likelihood Metric Correspondences

This module formalizes the Gaussian negative log-likelihood (NLL) metric-correspondence proofs from
Appendix B of Zeyuan Ye and Xue-Xin Wei, *A Flow Matching Framework
for Neural Representational Dissimilarity* (`arXiv:2609.31544v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_31544.condGaussianNLL`, `popGaussianNLL`, `condGaussianNLL_eq`,
  `log_det_add_trace_inv_mul_ge`, `log_det_add_trace_inv_mul_eq_iff`, `condGaussianNLL_le_iff`:
  Gaussian NLL definitions, closed-form evaluation, and Gibbs covariance inequality.
- `Papers.arxiv_2609_31544.popGaussianNLL_translation_euclidean_le_iff`,
  `flowJeffreysReal_nll_euclidean`, `popGaussianNLL_translation_cosine_le_iff`,
  `flowJeffreysReal_nll_cosine`, `popGaussianNLL_translation_correlation_le_iff`,
  `flowJeffreysReal_nll_correlation`: Proposition B.1 (NLL-trained translations).
- `Papers.arxiv_2609_31544.posDef_pooledCov`, `popGaussianNLL_shared_eq`,
  `popGaussianNLL_shared_le_iff`, `flowJeffreysReal_nll_shared`, `popGaussianNLL_cond_le_iff`,
  `flowJeffreysReal_nll_cond`: Proposition B.2 (NLL-trained affine flows).
- `Papers.arxiv_2609_31544.flowJeffreysReal_nll_sub_gaussianFisherInfo_isBigO`,
  `tendsto_flowJeffreysReal_nll_div_sq_gaussianFisherInfo`,
  `twoPoint_sharedCov_condGaussianNLL_le_iff`,
  `flowJeffreysReal_nll_sharedCov_sub_linearFisherInfo_isBigO`,
  `tendsto_flowJeffreysReal_nll_sharedCov_div_sq_linearFisherInfo`,
  `twoPoint_joint_sharedCov_condGaussianNLL_le_iff`,
  `flowJeffreysReal_nll_jointSharedCov_sub_linearFisherInfo_isBigO`,
  `tendsto_flowJeffreysReal_nll_jointSharedCov_div_sq_linearFisherInfo`,
  `exists_nll_fisher_fin_two`: Proposition B.3 (NLL Fisher and 2D non-vacuity check).

## Source correspondence

- `representational_flow_matching_arxiv.tex` (Appendix B): `\label{eq:nll-condition-decomposition}`,
  `\label{prop:app-nll-fisher}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31544

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open InformationTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

/-! ### 1. Gaussian Negative Log-Likelihood, Closed Form, and Gibbs Inequality -/

section GaussianNLLDefsAndInequalities

/-- Condition-specific Gaussian negative log-likelihood
$\mathcal{L}_{\mathrm{NLL}, c}(m, S) = -\mathbb{E}_{X \sim p_c}[\log \mathcal{N}(X; m, S)]$. -/
def condGaussianNLL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p_c : Measure (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : ℝ :=
  - ∫ x, Real.log (multivariateGaussianPDFReal m S x) ∂p_c

lemma condGaussianNLL_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p_c : Measure (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    condGaussianNLL p_c m S = - ∫ x, Real.log (multivariateGaussianPDFReal m S x) ∂p_c := by
  rfl

@[simp, grind =]
theorem condGaussianNLL_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p_c : Measure (EuclideanSpace ℝ ι)) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    condGaussianNLL p_c m S = - ∫ x, Real.log (multivariateGaussianPDFReal m S x) ∂p_c := by
  rfl

/-- Population Gaussian negative log-likelihood objective
$\mathcal{L}_{\mathrm{NLL}}(\mathbf{m}, \mathbf{S}) =
\mathbb{E}_{C \sim \pi}[\mathcal{L}_{\mathrm{NLL}, C}(m_C, S_C)]$. -/
def popGaussianNLL {C ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace C]
    (π : Measure C) (p : C → Measure (EuclideanSpace ℝ ι))
    (m : C → EuclideanSpace ℝ ι) (S : C → Matrix ι ι ℝ) : ℝ :=
  ∫ c, condGaussianNLL (p c) (m c) (S c) ∂π

lemma popGaussianNLL_def {C ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace C]
    (π : Measure C) (p : C → Measure (EuclideanSpace ℝ ι))
    (m : C → EuclideanSpace ℝ ι) (S : C → Matrix ι ι ℝ) :
    popGaussianNLL π p m S = ∫ c, condGaussianNLL (p c) (m c) (S c) ∂π := by rfl

@[simp, grind =]
theorem popGaussianNLL_apply {C ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace C]
    (π : Measure C) (p : C → Measure (EuclideanSpace ℝ ι))
    (m : C → EuclideanSpace ℝ ι) (S : C → Matrix ι ι ℝ) :
    popGaussianNLL π p m S = ∫ c, condGaussianNLL (p c) (m c) (S c) ∂π := by rfl

/-- Categorical condition decomposition of the population Gaussian NLL objective. -/
theorem popGaussianNLL_eq_sum {C ι : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (p : C → Measure (EuclideanSpace ℝ ι))
    (m : C → EuclideanSpace ℝ ι) (S : C → Matrix ι ι ℝ) :
    popGaussianNLL π p m S = ∑ c : C, π.real {c} * condGaussianNLL (p c) (m c) (S c) := by
  rw [popGaussianNLL_def, integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

/-- Conditionwise separation of global Gaussian NLL minimization for decoupled condition-specific
parameter classes under positive condition weights $\pi(\{c\}) > 0$. -/
theorem popGaussianNLL_le_iff_forall_cond {C ι : Type*} [Fintype ι] [DecidableEq ι]
    [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {P : C → Type*} {T : ∀ c, Set (P c)}
    (param : ∀ c, P c → EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    {p : C → Measure (EuclideanSpace ℝ ι)} {θ₀ : ∀ c, P c} (hθ₀ : ∀ c, θ₀ c ∈ T c) :
    (∀ θ : ∀ c, P c, (∀ c, θ c ∈ T c) →
      popGaussianNLL π p (fun c ↦ (param c (θ₀ c)).1) (fun c ↦ (param c (θ₀ c)).2) ≤
        popGaussianNLL π p (fun c ↦ (param c (θ c)).1) (fun c ↦ (param c (θ c)).2)) ↔
    (∀ c : C, ∀ η ∈ T c,
      condGaussianNLL (p c) (param c (θ₀ c)).1 (param c (θ₀ c)).2 ≤
        condGaussianNLL (p c) (param c η).1 (param c η).2) := by
  classical
  cases nonempty_fintype C
  refine ⟨fun hmin c η hη ↦ ?_, fun hcond θ hθ ↦ ?_⟩
  · let θ : ∀ d, P d := Function.update θ₀ c η
    have hθ : ∀ d, θ d ∈ T d := fun d ↦ by rcases eq_or_ne d c with rfl | hdc <;> simp [θ, *]
    have hle := hmin θ hθ
    rw [popGaussianNLL_eq_sum, popGaussianNLL_eq_sum] at hle
    have hdiff : ∑ d : C, π.real {d} *
        (condGaussianNLL (p d) (param d (θ₀ d)).1 (param d (θ₀ d)).2 -
          condGaussianNLL (p d) (param d (θ d)).1 (param d (θ d)).2) ≤ 0 := by
      simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonneg, sub_nonpos] using hle
    rw [Finset.sum_eq_single c (fun d _ hdc ↦ by simp [θ, hdc])
      (fun hc ↦ absurd (Finset.mem_univ c) hc)] at hdiff
    simp only [θ, Function.update_self] at hdiff
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hdiff (hπ c))
  · rw [popGaussianNLL_eq_sum, popGaussianNLL_eq_sum]
    exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hcond c (θ c) (hθ c)) (hπ c).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_posDef_inv_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using
    hS.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp

/-- Exact closed-form evaluation of `condGaussianNLL p_c m S` for a square-integrable probability
measure $p_c$ and positive-definite covariance matrix $S$. -/
theorem condGaussianNLL_eq {p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure p_c]
    (hp : MemLp id 2 p_c) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    condGaussianNLL p_c m S =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det +
        (S⁻¹ * TauCeti.covMatrix p_c).trace +
        ⟪(∫ x, x ∂p_c) - m, S⁻¹.toEuclideanLin ((∫ x, x ∂p_c) - m)⟫) := by
  have hc_pos := Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) (-(Fintype.card ι : ℝ) / 2)
  have hrp : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS.det_pos _
  have hlog : ∀ x : EuclideanSpace ℝ ι,
      Real.log (multivariateGaussianPDFReal m S x) =
        -(2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det)) -
          2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := fun x ↦ by
    rw [congr_fun (multivariateGaussianPDFReal_def m S) x,
      Real.log_mul (mul_pos hc_pos hrp).ne' (Real.exp_pos _).ne', Real.log_mul hc_pos.ne' hrp.ne',
      Real.log_rpow (by positivity), Real.log_rpow hS.det_pos, Real.log_exp]; ring
  rw [condGaussianNLL_def]; simp_rw [hlog]
  rw [integral_sub (integrable_const _)
      ((integrable_inner_toEuclideanLin_sub_of_memLp_two hp S⁻¹ m).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_inner_toEuclideanLin_sub_eq_trace_add hp hS.inv.isHermitian m]; ring

private lemma condGaussianNLL_sub_mean_eq {p_c : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure p_c] (hp : MemLp id 2 p_c) (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    condGaussianNLL p_c m S - condGaussianNLL p_c (∫ x, x ∂p_c) S =
      2⁻¹ * ⟪(∫ x, x ∂p_c) - m, S⁻¹.toEuclideanLin ((∫ x, x ∂p_c) - m)⟫ := by
  rw [condGaussianNLL_eq hp m hS, condGaussianNLL_eq hp (∫ x, x ∂p_c) hS,
    sub_self, map_zero, inner_zero_right, add_zero]; ring

/-- Unit-covariance specialization of `condGaussianNLL_eq`:
$\mathcal{L}_{\mathrm{NLL}, c}(b, I) = \frac{1}{2}(d\log(2\pi) + \mathrm{tr}(\Sigma_c) +
\|b - \mu_c\|^2)$. -/
theorem condGaussianNLL_one {p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure p_c]
    (hp : MemLp id 2 p_c) (b : EuclideanSpace ℝ ι) :
    condGaussianNLL p_c b (1 : Matrix ι ι ℝ) =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + (TauCeti.covMatrix p_c).trace +
        ‖b - ∫ x, x ∂p_c‖ ^ 2) := by
  rw [condGaussianNLL_eq hp b (Matrix.PosDef.one (n := ι) (R := ℝ)), Matrix.det_one, Real.log_one,
    inv_one, Matrix.one_mul, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq, norm_sub_rev]; ring

/-- Quadratic excess NLL identity for unit-covariance Gaussians:
$\mathcal{L}_{\mathrm{NLL}, c}(b, I) - \mathcal{L}_{\mathrm{NLL}, c}(\mu_c, I) =
\frac{1}{2}\|b - \mu_c\|^2$. -/
theorem condGaussianNLL_one_sub {p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure p_c]
    (hp : MemLp id 2 p_c) (b : EuclideanSpace ℝ ι) :
    condGaussianNLL p_c b (1 : Matrix ι ι ℝ) -
        condGaussianNLL p_c (∫ x, x ∂p_c) (1 : Matrix ι ι ℝ) =
      2⁻¹ * ‖b - ∫ x, x ∂p_c‖ ^ 2 := by
  rw [condGaussianNLL_one hp b, condGaussianNLL_one hp (∫ x, x ∂p_c), sub_self, norm_zero]; ring

/-- **Gibbs / KL covariance inequality**: for positive-definite matrices $S_0, S \succ 0$,
$d + \log\det S_0 \le \log\det S + \mathrm{tr}(S^{-1} S_0)$. -/
theorem log_det_add_trace_inv_mul_ge {S₀ S : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS : S.PosDef) :
    (Fintype.card ι : ℝ) + Real.log S₀.det ≤ Real.log S.det + (S⁻¹ * S₀).trace := by
  have hnn : 0 ≤ (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ ι) S₀)
      (multivariateGaussian 0 S)).toReal := ENNReal.toReal_nonneg
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 hS₀ hS,
    Real.log_div hS.det_pos.ne' hS₀.det_pos.ne'] at hnn; linarith

/-- **Equality characterization in the Gibbs covariance inequality**: for $S_0, S \succ 0$,
$\log\det S + \mathrm{tr}(S^{-1} S_0) = d + \log\det S_0$ if and only if $S = S_0$. -/
theorem log_det_add_trace_inv_mul_eq_iff {S₀ S : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS : S.PosDef) :
    Real.log S.det + (S⁻¹ * S₀).trace = (Fintype.card ι : ℝ) + Real.log S₀.det ↔ S = S₀ := by
  constructor
  · intro heq
    have hkl0 : (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ ι) S₀)
        (multivariateGaussian 0 S)).toReal = 0 := by
      rw [toReal_klDiv_multivariateGaussian_same_mean 0 hS₀ hS,
        Real.log_div hS.det_pos.ne' hS₀.det_pos.ne']; linarith
    have hkl : klDiv (multivariateGaussian (0 : EuclideanSpace ℝ ι) S₀)
        (multivariateGaussian 0 S) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hkl0 |>.resolve_right
        (klDiv_multivariateGaussian_ne_top hS₀ hS)
    have hmeas := congr_arg TauCeti.covMatrix (klDiv_eq_zero_iff.mp hkl)
    rw [covMatrix_multivariateGaussian 0 hS₀.posSemidef,
      covMatrix_multivariateGaussian 0 hS.posSemidef] at hmeas
    exact hmeas.symm
  · rintro rfl
    rw [Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), Matrix.trace_one]; ring

/-- Single-condition excess Gaussian NLL identity relative to $(\mu_c, \Sigma_c)$. -/
theorem condGaussianNLL_sub_opt {p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure p_c]
    (hp : MemLp id 2 p_c) (hS₀ : (TauCeti.covMatrix p_c).PosDef)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    condGaussianNLL p_c m S - condGaussianNLL p_c (∫ x, x ∂p_c) (TauCeti.covMatrix p_c) =
      2⁻¹ * ((Real.log S.det + (S⁻¹ * TauCeti.covMatrix p_c).trace) -
        ((Fintype.card ι : ℝ) + Real.log (TauCeti.covMatrix p_c).det)) +
      2⁻¹ * ⟪(∫ x, x ∂p_c) - m, S⁻¹.toEuclideanLin ((∫ x, x ∂p_c) - m)⟫ := by
  have hinv : (TauCeti.covMatrix p_c)⁻¹ * TauCeti.covMatrix p_c = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS₀.det_pos.ne')
  rw [condGaussianNLL_eq hp m hS, condGaussianNLL_eq hp (∫ x, x ∂p_c) hS₀, hinv, Matrix.trace_one,
    sub_self, map_zero, inner_zero_right, add_zero]
  ring

/-- Single-condition Gaussian NLL optimality and uniqueness: among positive-definite covariances
$S \succ 0$ and arbitrary means $m$, $\mathcal{L}_{\mathrm{NLL}, c}(m, S)$ is uniquely minimized
at $(m, S) = (\mu_c, \Sigma_c)$. -/
theorem condGaussianNLL_le_iff {p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure p_c]
    (hp : MemLp id 2 p_c) (hS₀ : (TauCeti.covMatrix p_c).PosDef)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (∀ (m' : EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ), S'.PosDef →
      condGaussianNLL p_c m S ≤ condGaussianNLL p_c m' S') ↔
      m = ∫ x, x ∂p_c ∧ S = TauCeti.covMatrix p_c := by
  constructor
  · intro hmin
    have hle := hmin (∫ x, x ∂p_c) (TauCeti.covMatrix p_c) hS₀
    have h1 := sub_nonneg.mpr (log_det_add_trace_inv_mul_ge hS₀ hS)
    have h2 := inner_posDef_inv_nonneg hS ((∫ x, x ∂p_c) - m)
    have hsub := condGaussianNLL_sub_opt hp hS₀ m hS
    exact ⟨(sub_eq_zero.mp (eq_zero_of_inner_posDef_le_zero hS.inv (by linarith))).symm,
      (log_det_add_trace_inv_mul_eq_iff hS₀ hS).mp (by linarith)⟩
  · rintro ⟨rfl, rfl⟩ m' S' hS'
    have h1 := sub_nonneg.mpr (log_det_add_trace_inv_mul_ge hS₀ hS')
    have h2 := inner_posDef_inv_nonneg hS' ((∫ x, x ∂p_c) - m')
    linarith [condGaussianNLL_sub_opt hp hS₀ m' hS']

end GaussianNLLDefsAndInequalities

/-! ### 2. Proposition B.1: NLL-Trained Translations Recover Euclidean, Cosine, Correlation -/

section NLLTranslationCorrespondence

variable {C ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma condGaussianNLL_one_le_iff_of_excess {p_c : Measure (EuclideanSpace ℝ ι)}
    (P : EuclideanSpace ℝ ι → Prop) {b_c b_star : EuclideanSpace ℝ ι} (hb : P b_c)
    (hb_star : P b_star) (c : ℝ) (hc : 0 < c)
    (hexcess : ∀ v : EuclideanSpace ℝ ι, P v →
      condGaussianNLL p_c v (1 : Matrix ι ι ℝ) -
        condGaussianNLL p_c b_star (1 : Matrix ι ι ℝ) = c * ‖v - b_star‖ ^ 2) :
    (∀ b' : EuclideanSpace ℝ ι, P b' →
      condGaussianNLL p_c b_c (1 : Matrix ι ι ℝ) ≤ condGaussianNLL p_c b' (1 : Matrix ι ι ℝ)) ↔
      b_c = b_star := by
  refine ⟨fun hmin ↦ ?_, fun h b' hb' ↦ ?_⟩
  · have hsq : ‖b_c - b_star‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith [hmin b_star hb_star, hexcess b_c hb]) hc
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (b_c - b_star)]))
  · rw [h]; linarith [hexcess b' hb', mul_nonneg hc.le (sq_nonneg ‖b' - b_star‖)]

private lemma popGaussianNLL_one_le_iff_of_cond
    [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)}
    (P : EuclideanSpace ℝ ι → Prop) {b b_star : C → EuclideanSpace ℝ ι} (hb : ∀ c, P (b c))
    (hcond : ∀ c : C,
      (∀ η : EuclideanSpace ℝ ι, P η →
        condGaussianNLL (p c) (b c) (1 : Matrix ι ι ℝ) ≤
          condGaussianNLL (p c) η (1 : Matrix ι ι ℝ)) ↔
        b c = b_star c) :
    (∀ b' : C → EuclideanSpace ℝ ι, (∀ c, P (b' c)) →
      popGaussianNLL π p b (fun _ ↦ (1 : Matrix ι ι ℝ)) ≤
        popGaussianNLL π p b' (fun _ ↦ (1 : Matrix ι ι ℝ))) ↔
      b = b_star := by
  have hsep := popGaussianNLL_le_iff_forall_cond hπ (T := fun _ ↦ {v | P v})
    (fun _ v ↦ (v, (1 : Matrix ι ι ℝ))) (p := p) (θ₀ := b) hb
  have hcond' : (∀ c : C, ∀ η ∈ ({v : EuclideanSpace ℝ ι | P v}),
      condGaussianNLL (p c) (b c) 1 ≤ condGaussianNLL (p c) η 1) ↔ b = b_star := by
    simp_rw [Set.mem_ofPred_eq, hcond, funext_iff]
  exact hsep.trans hcond'

/-- Conditionwise NLL optimality and uniqueness for unconstrained translation flows. -/
theorem condGaussianNLL_one_le_iff {p_c : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure p_c] (hp : MemLp id 2 p_c) (b_c : EuclideanSpace ℝ ι) :
    (∀ b' : EuclideanSpace ℝ ι,
      condGaussianNLL p_c b_c (1 : Matrix ι ι ℝ) ≤
        condGaussianNLL p_c b' (1 : Matrix ι ι ℝ)) ↔
      b_c = ∫ x, x ∂p_c := by
  simpa only [true_implies] using
    condGaussianNLL_one_le_iff_of_excess (p_c := p_c) (fun _ ↦ True) trivial trivial
      2⁻¹ (by norm_num) fun v _ ↦ condGaussianNLL_one_sub hp v

/-- **Proposition B.1 (Euclidean optimality)**: global NLL optimality and uniqueness of
$b_c^\star = \mu_c$ for unconstrained translations. -/
theorem popGaussianNLL_translation_euclidean_le_iff
    [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) (b : C → EuclideanSpace ℝ ι) :
    (∀ b' : C → EuclideanSpace ℝ ι,
      popGaussianNLL π p b (fun _ ↦ (1 : Matrix ι ι ℝ)) ≤
        popGaussianNLL π p b' (fun _ ↦ (1 : Matrix ι ι ℝ))) ↔
      b = fun c ↦ ∫ x, x ∂p c :=
  Iff.trans ⟨fun h b' _ ↦ h b', fun h b' ↦ h b' fun _ ↦ trivial⟩
    (popGaussianNLL_one_le_iff_of_cond hπ (fun _ ↦ True) (fun _ ↦ trivial)
      fun c ↦ by simpa only [true_implies] using condGaussianNLL_one_le_iff (hp c) (b c))

/-- **Proposition B.1 (Euclidean metric)**: every NLL-optimal unconstrained translation flow
recovers $D_{\mathcal{V}_{\mathrm{Euc}}}(a, d) = \|\mu_a - \mu_d\|^2$. -/
theorem flowJeffreysReal_nll_euclidean [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {b : C → EuclideanSpace ℝ ι}
    (hopt : ∀ b' : C → EuclideanSpace ℝ ι,
      popGaussianNLL π p b (fun _ ↦ (1 : Matrix ι ι ℝ)) ≤
        popGaussianNLL π p b' (fun _ ↦ (1 : Matrix ι ι ℝ)))
    (a d : C) :
    flowJeffreysReal (fun c ↦ (stdGaussianSource ι).map (transFlowMap β (b c) 1)) a d =
      ‖∫ x, x ∂p a - ∫ x, x ∂p d‖ ^ 2 := by
  have hb := (popGaussianNLL_translation_euclidean_le_iff hπ hp b).mp hopt
  simp_rw [hb, map_transFlowMap_stdGaussianSource hsched]
  exact flowJeffreysReal_multivariateGaussian_one (fun c ↦ ∫ x, x ∂p c) a d

/-- Conditionwise NLL optimality and uniqueness for fixed-norm translations on the sphere
$\|b_c\| = r$. -/
theorem condGaussianNLL_one_sphere_le_iff {p_c : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure p_c] (hp : MemLp id 2 p_c) {r : ℝ} (hr : 0 < r)
    (hμ : ∫ x, x ∂p_c ≠ 0) {b_c : EuclideanSpace ℝ ι} (hb : ‖b_c‖ = r) :
    (∀ b' : EuclideanSpace ℝ ι, ‖b'‖ = r →
      condGaussianNLL p_c b_c (1 : Matrix ι ι ℝ) ≤
        condGaussianNLL p_c b' (1 : Matrix ι ι ℝ)) ↔
      b_c = (r / ‖∫ x, x ∂p_c‖) • ∫ x, x ∂p_c := by
  set μ := ∫ x, x ∂p_c
  set b_star := (r / ‖μ‖) • μ
  refine condGaussianNLL_one_le_iff_of_excess (fun v ↦ ‖v‖ = r) hb (norm_sphere_opt hr hμ)
    (2⁻¹ * (‖μ‖ / r)) (mul_pos (by norm_num) (div_pos (norm_pos_iff.mpr hμ) hr)) fun v hv ↦ ?_
  calc condGaussianNLL p_c v 1 - condGaussianNLL p_c b_star 1
      = 2⁻¹ * (‖v - μ‖ ^ 2 - ‖b_star - μ‖ ^ 2) := by
        linarith [condGaussianNLL_one_sub hp v, condGaussianNLL_one_sub hp b_star]
    _ = 2⁻¹ * (‖μ‖ / r) * ‖v - b_star‖ ^ 2 := by rw [norm_sub_sq_sphere_sub hr hμ hv]; ring

/-- **Proposition B.1 (cosine optimality)**: global NLL optimality and uniqueness of
$b_c^\star = r \mu_c / \|\mu_c\|$ under $\|b_c\| = r$. -/
theorem popGaussianNLL_translation_cosine_le_iff
    [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) {r : ℝ} (hr : 0 < r) (hμ : ∀ c, ∫ x, x ∂p c ≠ 0)
    {b : C → EuclideanSpace ℝ ι} (hb : ∀ c, ‖b c‖ = r) :
    (∀ b' : C → EuclideanSpace ℝ ι, (∀ c, ‖b' c‖ = r) →
      popGaussianNLL π p b (fun _ ↦ (1 : Matrix ι ι ℝ)) ≤
        popGaussianNLL π p b' (fun _ ↦ (1 : Matrix ι ι ℝ))) ↔
      b = fun c ↦ (r / ‖∫ x, x ∂p c‖) • ∫ x, x ∂p c :=
  popGaussianNLL_one_le_iff_of_cond hπ (fun v ↦ ‖v‖ = r) hb fun c ↦
    condGaussianNLL_one_sphere_le_iff (hp c) hr (hμ c) (hb c)

/-- **Proposition B.1 (cosine metric)**: every NLL-optimal fixed-norm translation flow recovers
$D_{\mathcal{V}_{\cos}}(a, d) = 2 r^2 \, \mathrm{cosineDist}(\mu_a, \mu_d)$. -/
theorem flowJeffreysReal_nll_cosine [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {r : ℝ} (hr : 0 < r) (hμ : ∀ c, ∫ x, x ∂p c ≠ 0)
    {b : C → EuclideanSpace ℝ ι} (hb : ∀ c, ‖b c‖ = r)
    (hopt : ∀ b' : C → EuclideanSpace ℝ ι, (∀ c, ‖b' c‖ = r) →
      popGaussianNLL π p b (fun _ ↦ (1 : Matrix ι ι ℝ)) ≤
        popGaussianNLL π p b' (fun _ ↦ (1 : Matrix ι ι ℝ)))
    (a d : C) :
    flowJeffreysReal (fun c ↦ (stdGaussianSource ι).map (transFlowMap β (b c) 1)) a d =
      2 * r ^ 2 * cosineDist (∫ x, x ∂p a) (∫ x, x ∂p d) := by
  have hb_eq := (popGaussianNLL_translation_cosine_le_iff hπ hp hr hμ hb).mp hopt
  simp_rw [hb_eq, map_transFlowMap_stdGaussianSource hsched]
  exact flowJeffreysReal_multivariateGaussian_one_cosine hr (hμ a) (hμ d)

/-- Conditionwise NLL optimality and uniqueness for centered fixed-norm translations. -/
theorem condGaussianNLL_one_centeredSphere_le_iff {p_c : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure p_c] (hp : MemLp id 2 p_c) {r : ℝ} (hr : 0 < r)
    (hμ : (centeringMatrix ι).toEuclideanLin (∫ x, x ∂p_c) ≠ 0)
    {b_c : EuclideanSpace ℝ ι} (hbc : IsCenteredVec b_c) (hb : ‖b_c‖ = r) :
    (∀ b' : EuclideanSpace ℝ ι, IsCenteredVec b' → ‖b'‖ = r →
      condGaussianNLL p_c b_c (1 : Matrix ι ι ℝ) ≤
        condGaussianNLL p_c b' (1 : Matrix ι ι ℝ)) ↔
      b_c = (r / ‖(centeringMatrix ι).toEuclideanLin (∫ x, x ∂p_c)‖) •
        (centeringMatrix ι).toEuclideanLin (∫ x, x ∂p_c) := by
  have : Nonempty ι := nonempty_of_centeringMatrix_toEuclideanLin_ne_zero hμ
  set μ := ∫ x, x ∂p_c
  set Hμ := (centeringMatrix ι).toEuclideanLin μ
  set b_star := (r / ‖Hμ‖) • Hμ
  have hiff := condGaussianNLL_one_le_iff_of_excess (p_c := p_c)
    (fun v ↦ IsCenteredVec v ∧ ‖v‖ = r) ⟨hbc, hb⟩
    ⟨isCenteredVec_centeredSphere_opt r μ, norm_centeredSphere_opt hr hμ⟩
    (2⁻¹ * (‖Hμ‖ / r)) (mul_pos (by norm_num) (div_pos (norm_pos_iff.mpr hμ) hr))
    fun v ⟨hvc, hv⟩ ↦ by
      calc condGaussianNLL p_c v 1 - condGaussianNLL p_c b_star 1
          = 2⁻¹ * (‖v - μ‖ ^ 2 - ‖b_star - μ‖ ^ 2) := by
            linarith [condGaussianNLL_one_sub hp v, condGaussianNLL_one_sub hp b_star]
        _ = 2⁻¹ * (‖Hμ‖ / r) * ‖v - b_star‖ ^ 2 := by
          rw [norm_sub_sq_centeredSphere_sub hr hμ hvc hv]; ring
  simpa only [and_imp] using hiff

/-- **Proposition B.1 (correlation optimality)**: global NLL optimality and uniqueness of
$b_c^\star = r H\mu_c / \|H\mu_c\|$ under $\mathbf{1}^\top b_c = 0$ and $\|b_c\| = r$. -/
theorem popGaussianNLL_translation_correlation_le_iff
    [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) {r : ℝ} (hr : 0 < r)
    (hμ : ∀ c, (centeringMatrix ι).toEuclideanLin (∫ x, x ∂p c) ≠ 0)
    {b : C → EuclideanSpace ℝ ι} (hbc : ∀ c, IsCenteredVec (b c)) (hb : ∀ c, ‖b c‖ = r) :
    (∀ b' : C → EuclideanSpace ℝ ι, (∀ c, IsCenteredVec (b' c) ∧ ‖b' c‖ = r) →
      popGaussianNLL π p b (fun _ ↦ (1 : Matrix ι ι ℝ)) ≤
        popGaussianNLL π p b' (fun _ ↦ (1 : Matrix ι ι ℝ))) ↔
      b = fun c ↦ (r / ‖(centeringMatrix ι).toEuclideanLin (∫ x, x ∂p c)‖) •
        (centeringMatrix ι).toEuclideanLin (∫ x, x ∂p c) :=
  popGaussianNLL_one_le_iff_of_cond hπ (fun v ↦ IsCenteredVec v ∧ ‖v‖ = r)
    (fun c ↦ ⟨hbc c, hb c⟩) fun c ↦ by
      simpa only [and_imp] using
        condGaussianNLL_one_centeredSphere_le_iff (hp c) hr (hμ c) (hbc c) (hb c)

/-- **Proposition B.1 (correlation metric)**: every NLL-optimal centered fixed-norm translation flow
recovers $D_{\mathcal{V}_{\mathrm{corr}}}(a, d) = 2 r^2 \, \mathrm{corrDist}(\mu_a, \mu_d)$. -/
theorem flowJeffreysReal_nll_correlation [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {r : ℝ} (hr : 0 < r)
    (hμ : ∀ c, (centeringMatrix ι).toEuclideanLin (∫ x, x ∂p c) ≠ 0)
    {b : C → EuclideanSpace ℝ ι} (hbc : ∀ c, IsCenteredVec (b c)) (hb : ∀ c, ‖b c‖ = r)
    (hopt : ∀ b' : C → EuclideanSpace ℝ ι, (∀ c, IsCenteredVec (b' c) ∧ ‖b' c‖ = r) →
      popGaussianNLL π p b (fun _ ↦ (1 : Matrix ι ι ℝ)) ≤
        popGaussianNLL π p b' (fun _ ↦ (1 : Matrix ι ι ℝ)))
    (a d : C) :
    flowJeffreysReal (fun c ↦ (stdGaussianSource ι).map (transFlowMap β (b c) 1)) a d =
      2 * r ^ 2 * corrDist (∫ x, x ∂p a) (∫ x, x ∂p d) := by
  have hb_eq := (popGaussianNLL_translation_correlation_le_iff hπ hp hr hμ hbc hb).mp hopt
  simp_rw [hb_eq, map_transFlowMap_stdGaussianSource hsched]
  exact flowJeffreysReal_multivariateGaussian_one_correlation hr (hμ a) (hμ d)

end NLLTranslationCorrespondence

/-! ### 3. Proposition B.2: NLL-Trained Affine Flows Recover Mahalanobis and Gaussian Jeffreys -/

section NLLAffineCorrespondence

variable {C ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_measureReal_singleton_eq_one [Fintype C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (π : Measure C) [IsProbabilityMeasure π] :
    ∑ c : C, π.real {c} = 1 := by
  have h : ∫ _ : C, (1 : ℝ) ∂π = ∑ c : C, π.real {c} := by
    rw [integral_fintype Integrable.of_finite]; simp
  rw [← h, integral_const, probReal_univ, one_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- Under a categorical probability prior $\pi$ on finite `C`, if every condition covariance
$\Sigma_c$ is positive definite, then $\Sigma_{\mathrm{pool}} = \mathbb{E}_{C \sim \pi}[\Sigma_C]$
is positive definite. -/
theorem posDef_pooledCov [Finite ι] [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (π : Measure C) [IsProbabilityMeasure π] (p : C → Measure (EuclideanSpace ℝ ι))
    (hcov : ∀ c, (TauCeti.covMatrix (p c)).PosDef) : (pooledCov π p).PosDef := by
  have := Fintype.ofFinite ι
  classical
  cases nonempty_fintype C
  have hpos_ex : ∃ c₀ : C, 0 < π.real {c₀} := by
    by_contra hnone; push Not at hnone
    have hz : ∑ c : C, π.real {c} = 0 :=
      Finset.sum_eq_zero fun c _ ↦ le_antisymm (hnone c) measureReal_nonneg
    linarith [sum_measureReal_singleton_eq_one π]
  obtain ⟨c₀, hc₀⟩ := hpos_ex
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_pooledCov π p, fun v hv ↦ ?_⟩
  have hdot : star v ⬝ᵥ (pooledCov π p).mulVec v =
      ∑ c : C, π.real {c} * (star v ⬝ᵥ (TauCeti.covMatrix (p c)).mulVec v) := by
    rw [pooledCov_eq_sum]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [hdot]
  refine Finset.sum_pos' (fun c _ ↦ mul_nonneg measureReal_nonneg
    ((hcov c).posSemidef.dotProduct_mulVec_nonneg v))
    ⟨c₀, Finset.mem_univ c₀, mul_pos hc₀ ((hcov c₀).dotProduct_mulVec_pos hv)⟩

/-- Closed-form population Gaussian NLL for a shared positive-definite covariance matrix $S$. -/
theorem popGaussianNLL_shared_eq [Fintype C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsProbabilityMeasure π] {p : C → Measure (EuclideanSpace ℝ ι)}
    [∀ c, IsProbabilityMeasure (p c)] (hp : ∀ c, MemLp id 2 (p c))
    (m : C → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    popGaussianNLL π p m (fun _ ↦ S) =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det +
        (S⁻¹ * pooledCov π p).trace +
        ∑ c : C, π.real {c} * ⟪(∫ x, x ∂p c) - m c, S⁻¹.toEuclideanLin ((∫ x, x ∂p c) - m c)⟫) := by
  have htr : (∑ c : C, π.real {c} * (S⁻¹ * TauCeti.covMatrix (p c)).trace) =
      (S⁻¹ * pooledCov π p).trace := by
    rw [pooledCov_eq_sum, Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [popGaussianNLL_eq_sum]
  simp_rw [condGaussianNLL_eq (hp _) _ hS, mul_left_comm _ (2⁻¹ : ℝ), ← Finset.mul_sum,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_measureReal_singleton_eq_one π,
    one_mul, htr]
  ring

/-- **Proposition B.2 (shared-covariance optimality)**: among condition-specific means $\mathbf{m}$
and a shared positive-definite covariance $S \succ 0$, $\mathcal{L}_{\mathrm{NLL}}(\mathbf{m}, S)$
is uniquely minimized at $(\mu_c, \Sigma_{\mathrm{pool}})$. -/
theorem popGaussianNLL_shared_le_iff [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsProbabilityMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) (hcov : ∀ c, (TauCeti.covMatrix (p c)).PosDef)
    (m : C → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (∀ (m' : C → EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ), S'.PosDef →
      popGaussianNLL π p m (fun _ ↦ S) ≤ popGaussianNLL π p m' (fun _ ↦ S')) ↔
      m = (fun c ↦ ∫ x, x ∂p c) ∧ S = pooledCov π p := by
  classical
  cases nonempty_fintype C
  set Sp := pooledCov π p
  have hSp : Sp.PosDef := posDef_pooledCov π p hcov
  have hsub : ∀ (m' : C → EuclideanSpace ℝ ι) {S' : Matrix ι ι ℝ} (hS' : S'.PosDef),
      popGaussianNLL π p m' (fun _ ↦ S') -
        popGaussianNLL π p (fun c ↦ ∫ x, x ∂p c) (fun _ ↦ Sp) =
        2⁻¹ * ((Real.log S'.det + (S'⁻¹ * Sp).trace) - ((Fintype.card ι : ℝ) + Real.log Sp.det)) +
        2⁻¹ * ∑ c : C, π.real {c} *
          ⟪(∫ x, x ∂p c) - m' c, S'⁻¹.toEuclideanLin ((∫ x, x ∂p c) - m' c)⟫ := fun m' S' hS' ↦ by
    have hinv : Sp⁻¹ * Sp = 1 := Matrix.nonsing_inv_mul Sp (isUnit_iff_ne_zero.mpr hSp.det_pos.ne')
    rw [popGaussianNLL_shared_eq hp m' hS', popGaussianNLL_shared_eq hp (fun c ↦ ∫ x, x ∂p c) hSp,
      hinv, Matrix.trace_one]
    simp only [sub_self, map_zero, inner_zero_right, mul_zero, Finset.sum_const_zero]
    ring
  have hq_nn : ∀ (m' : C → EuclideanSpace ℝ ι) {S' : Matrix ι ι ℝ} (hS' : S'.PosDef) (c : C),
      0 ≤ π.real {c} * ⟪(∫ x, x ∂p c) - m' c, S'⁻¹.toEuclideanLin ((∫ x, x ∂p c) - m' c)⟫ :=
    fun m' _ hS' c ↦ mul_nonneg (hπ c).le (inner_posDef_inv_nonneg hS' _)
  constructor
  · intro hmin
    have hle := hmin (fun c ↦ ∫ x, x ∂p c) Sp hSp
    have h1 := log_det_add_trace_inv_mul_ge hSp hS
    have hsum0 : ∑ c : C, π.real {c} *
        ⟪(∫ x, x ∂p c) - m c, S⁻¹.toEuclideanLin ((∫ x, x ∂p c) - m c)⟫ = 0 := by
      have h2 := Finset.sum_nonneg (s := Finset.univ) fun c _ ↦ hq_nn m hS c
      linarith [hsub m hS]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ hq_nn m hS c).mp hsum0
    refine ⟨funext fun c ↦ ?_,
      (log_det_add_trace_inv_mul_eq_iff hSp hS).mp (by linarith [hsub m hS])⟩
    have hterm := (mul_eq_zero.mp (hall c (Finset.mem_univ c))).resolve_left (hπ c).ne'
    exact (sub_eq_zero.mp (eq_zero_of_inner_posDef_le_zero hS.inv hterm.le)).symm
  · rintro ⟨rfl, rfl⟩ m' S' hS'
    have h1 := sub_nonneg.mpr (log_det_add_trace_inv_mul_ge hSp hS')
    have h2 := Finset.sum_nonneg (s := Finset.univ) fun c _ ↦ hq_nn m' hS' c
    linarith [hsub m' hS']

/-- **Proposition B.2 (Mahalanobis metric)**: every NLL-optimal shared-covariance Gaussian family
recovers $(\mu_a - \mu_d)^\top \Sigma_{\mathrm{pool}}^{-1} (\mu_a - \mu_d)$. -/
theorem flowJeffreysReal_nll_shared [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsProbabilityMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) (hcov : ∀ c, (TauCeti.covMatrix (p c)).PosDef)
    {m : C → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hopt : ∀ (m' : C → EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ), S'.PosDef →
      popGaussianNLL π p m (fun _ ↦ S) ≤ popGaussianNLL π p m' (fun _ ↦ S'))
    (a d : C) :
    flowJeffreysReal (fun c ↦ multivariateGaussian (m c) S) a d =
      ⟪∫ x, x ∂p a - ∫ x, x ∂p d,
        (pooledCov π p)⁻¹.toEuclideanLin (∫ x, x ∂p a - ∫ x, x ∂p d)⟫ := by
  rcases (popGaussianNLL_shared_le_iff hπ hp hcov m hS).mp hopt with ⟨rfl, rfl⟩
  exact flowJeffreysReal_same_cov (fun c ↦ ∫ x, x ∂p c) (posDef_pooledCov π p hcov) a d

/-- **Proposition B.2 (condition-specific optimality)**: when both means and positive-definite
covariances are condition specific, $\mathcal{L}_{\mathrm{NLL}}(\mathbf{m}, \mathbf{S})$ is
uniquely minimized at $m_c^\star = \mu_c$ and $S_c^\star = \Sigma_c$. -/
theorem popGaussianNLL_cond_le_iff [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) (hcov : ∀ c, (TauCeti.covMatrix (p c)).PosDef)
    {m : C → EuclideanSpace ℝ ι} {S : C → Matrix ι ι ℝ} (hS : ∀ c, (S c).PosDef) :
    (∀ (m' : C → EuclideanSpace ℝ ι) (S' : C → Matrix ι ι ℝ), (∀ c, (S' c).PosDef) →
      popGaussianNLL π p m S ≤ popGaussianNLL π p m' S') ↔
      m = (fun c ↦ ∫ x, x ∂p c) ∧ S = (fun c ↦ TauCeti.covMatrix (p c)) := by
  let T : C → Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) := fun _ ↦ {q | q.2.PosDef}
  have hsep := popGaussianNLL_le_iff_forall_cond hπ (T := T) (fun _ q ↦ q) (p := p)
    (θ₀ := fun c ↦ (m c, S c)) hS
  have hc : ∀ c : C, (∀ η ∈ T c,
      condGaussianNLL (p c) (m c) (S c) ≤ condGaussianNLL (p c) η.1 η.2) ↔
      m c = ∫ x, x ∂p c ∧ S c = TauCeti.covMatrix (p c) := fun c ↦
    ⟨fun h ↦ (condGaussianNLL_le_iff (hp c) (hcov c) (m c) (hS c)).mp
        (fun m' S' hS' ↦ h (m', S') hS'),
      fun h ⟨m', S'⟩ hS' ↦ (condGaussianNLL_le_iff (hp c) (hcov c) (m c) (hS c)).mpr h m' S' hS'⟩
  have hcond : (∀ c : C, ∀ η ∈ T c,
      condGaussianNLL (p c) (m c) (S c) ≤ condGaussianNLL (p c) η.1 η.2) ↔
      m = (fun c ↦ ∫ x, x ∂p c) ∧ S = (fun c ↦ TauCeti.covMatrix (p c)) := by
    simp_rw [hc, forall_and, funext_iff]
  refine ⟨fun h ↦ hcond.mp (hsep.mp fun θ hθ ↦ h (fun c ↦ (θ c).1) (fun c ↦ (θ c).2) hθ),
    fun h m' S' hS' ↦ hsep.mpr (hcond.mpr h) (fun c ↦ (m' c, S' c)) hS'⟩

/-- **Proposition B.2 (Gaussian Jeffreys metric)**: every NLL-optimal condition-specific Gaussian
family recovers the closed-form multivariate Gaussian Jeffreys divergence. -/
theorem flowJeffreysReal_nll_cond [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) (hcov : ∀ c, (TauCeti.covMatrix (p c)).PosDef)
    {m : C → EuclideanSpace ℝ ι} {S : C → Matrix ι ι ℝ} (hS : ∀ c, (S c).PosDef)
    (hopt : ∀ (m' : C → EuclideanSpace ℝ ι) (S' : C → Matrix ι ι ℝ), (∀ c, (S' c).PosDef) →
      popGaussianNLL π p m S ≤ popGaussianNLL π p m' S')
    (a d : C) :
    flowJeffreysReal (fun c ↦ multivariateGaussian (m c) (S c)) a d =
      2⁻¹ * (((TauCeti.covMatrix (p d))⁻¹ * TauCeti.covMatrix (p a)).trace +
        ((TauCeti.covMatrix (p a))⁻¹ * TauCeti.covMatrix (p d)).trace -
        2 * (Fintype.card ι : ℝ) +
        ⟪∫ x, x ∂p a - ∫ x, x ∂p d,
          ((TauCeti.covMatrix (p a))⁻¹ + (TauCeti.covMatrix (p d))⁻¹).toEuclideanLin
            (∫ x, x ∂p a - ∫ x, x ∂p d)⟫) := by
  rcases (popGaussianNLL_cond_le_iff hπ hp hcov hS).mp hopt with ⟨rfl, rfl⟩
  have hneg : ∫ x, x ∂p d - ∫ x, x ∂p a = -(∫ x, x ∂p a - ∫ x, x ∂p d) := by abel
  rw [flowJeffreysReal_def, toReal_jeffreysDiv_multivariateGaussian _ _ (hcov a) (hcov d),
    hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]

end NLLAffineCorrespondence

/-! ### 4. Proposition B.3: Gaussian Fisher and Linear Fisher Information -/

section NLLFisherCorrespondence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pointwise_nll_opt_eq {U : Set ℝ} {p : ℝ → Measure (EuclideanSpace ℝ ι)}
    (hp_prob : ∀ ξ ∈ U, IsProbabilityMeasure (p ξ)) (hp_Lp : ∀ ξ ∈ U, MemLp id 2 (p ξ))
    (hcov_pos : ∀ ξ ∈ U, (TauCeti.covMatrix (p ξ)).PosDef)
    {m : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ} (hS_pos : ∀ ξ ∈ U, (S ξ).PosDef)
    (hopt : ∀ ξ ∈ U, ∀ (m' : EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ), S'.PosDef →
      condGaussianNLL (p ξ) (m ξ) (S ξ) ≤ condGaussianNLL (p ξ) m' S')
    {ξ : ℝ} (hξ : ξ ∈ U) :
    m ξ = ∫ x, x ∂p ξ ∧ S ξ = TauCeti.covMatrix (p ξ) :=
  (@condGaussianNLL_le_iff ι _ _ (p ξ) (hp_prob ξ hξ) (hp_Lp ξ hξ) (hcov_pos ξ hξ)
    (m ξ) (S ξ) (hS_pos ξ hξ)).mp (hopt ξ hξ)

/-- **Proposition B.3 (Gaussian Fisher expansion)**: under pointwise NLL optimization on an open
neighborhood $U$ of $\theta$, $D_{\mathrm{J}}(q_\theta, q_{\theta+h}) =
J_{\mathrm{Gauss}}(\theta)\,h^2 + O(h^3)$ as $h \to 0$. -/
theorem flowJeffreysReal_nll_sub_gaussianFisherInfo_isBigO {U : Set ℝ} (hU : IsOpen U) {θ : ℝ}
    (hθ : θ ∈ U) {p : ℝ → Measure (EuclideanSpace ℝ ι)}
    (hp_prob : ∀ ξ ∈ U, IsProbabilityMeasure (p ξ)) (hp_Lp : ∀ ξ ∈ U, MemLp id 2 (p ξ))
    (hμ_smooth : ContDiffOn ℝ 2 (fun ξ ↦ ∫ x, x ∂p ξ) U)
    (hcov_smooth : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ TauCeti.covMatrix (p ξ) i j) U)
    (hcov_pos : ∀ ξ ∈ U, (TauCeti.covMatrix (p ξ)).PosDef)
    {m : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ} (hS_pos : ∀ ξ ∈ U, (S ξ).PosDef)
    (hopt : ∀ ξ ∈ U, ∀ (m' : EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ), S'.PosDef →
      condGaussianNLL (p ξ) (m ξ) (S ξ) ≤ condGaussianNLL (p ξ) m' S') :
    (fun h : ℝ ↦
      flowJeffreysReal (fun ξ ↦ multivariateGaussian (m ξ) (S ξ)) θ (θ + h) -
        gaussianFisherInfo (fun ξ ↦ ∫ x, x ∂p ξ) (fun ξ ↦ TauCeti.covMatrix (p ξ)) θ * h ^ 2)
      =O[𝓝 0] fun h ↦ h ^ 3 := by
  have hbase := flowJeffreysReal_sub_gaussianFisherInfo_isBigO hU hθ hμ_smooth hcov_smooth hcov_pos
  have hmem : ∀ᶠ h in 𝓝 (0 : ℝ), θ + h ∈ U :=
    (continuous_const_add θ).continuousAt.eventually_mem (by simpa using hU.mem_nhds hθ)
  obtain ⟨hmθ, hSθ⟩ := pointwise_nll_opt_eq hp_prob hp_Lp hcov_pos hS_pos hopt hθ
  refine hbase.congr' (hmem.mono fun h hh ↦ ?_) (.of_forall fun _ ↦ rfl)
  obtain ⟨hmh, hSh⟩ := pointwise_nll_opt_eq hp_prob hp_Lp hcov_pos hS_pos hopt hh
  dsimp only; rw [flowJeffreysReal_apply, flowJeffreysReal_apply, hmθ, hSθ, hmh, hSh]

/-- **Proposition B.3 (Gaussian Fisher limit)**:
$\lim_{h \to 0} D_{\mathrm{J}}(q_\theta, q_{\theta+h}) / h^2 = J_{\mathrm{Gauss}}(\theta)$. -/
theorem tendsto_flowJeffreysReal_nll_div_sq_gaussianFisherInfo {U : Set ℝ} (hU : IsOpen U) {θ : ℝ}
    (hθ : θ ∈ U) {p : ℝ → Measure (EuclideanSpace ℝ ι)}
    (hp_prob : ∀ ξ ∈ U, IsProbabilityMeasure (p ξ)) (hp_Lp : ∀ ξ ∈ U, MemLp id 2 (p ξ))
    (hμ_smooth : ContDiffOn ℝ 2 (fun ξ ↦ ∫ x, x ∂p ξ) U)
    (hcov_smooth : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ TauCeti.covMatrix (p ξ) i j) U)
    (hcov_pos : ∀ ξ ∈ U, (TauCeti.covMatrix (p ξ)).PosDef)
    {m : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ} (hS_pos : ∀ ξ ∈ U, (S ξ).PosDef)
    (hopt : ∀ ξ ∈ U, ∀ (m' : EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ), S'.PosDef →
      condGaussianNLL (p ξ) (m ξ) (S ξ) ≤ condGaussianNLL (p ξ) m' S') :
    Tendsto (fun h : ℝ ↦
      flowJeffreysReal (fun ξ ↦ multivariateGaussian (m ξ) (S ξ)) θ (θ + h) / h ^ 2)
      (𝓝[≠] 0)
      (𝓝 (gaussianFisherInfo (fun ξ ↦ ∫ x, x ∂p ξ) (fun ξ ↦ TauCeti.covMatrix (p ξ)) θ)) :=
  tendsto_div_sq_of_sub_mul_sq_isBigO
    (flowJeffreysReal_nll_sub_gaussianFisherInfo_isBigO hU hθ hp_prob hp_Lp hμ_smooth hcov_smooth
      hcov_pos hS_pos hopt)

/-- Two-point shared-covariance NLL optimality uniqueness for fixed $\bar S \succ 0$. -/
theorem twoPoint_sharedCov_condGaussianNLL_le_iff
    {p₁ p₂ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂]
    (hp₁ : MemLp id 2 p₁) (hp₂ : MemLp id 2 p₂) {barS : Matrix ι ι ℝ} (hbarS : barS.PosDef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    (∀ m₁' m₂' : EuclideanSpace ℝ ι,
      condGaussianNLL p₁ m₁ barS + condGaussianNLL p₂ m₂ barS ≤
        condGaussianNLL p₁ m₁' barS + condGaussianNLL p₂ m₂' barS) ↔
      m₁ = ∫ x, x ∂p₁ ∧ m₂ = ∫ x, x ∂p₂ := by
  constructor
  · intro hmin
    have hle := hmin (∫ x, x ∂p₁) (∫ x, x ∂p₂)
    have h1 := inner_posDef_inv_nonneg hbarS ((∫ x, x ∂p₁) - m₁)
    have h2 := inner_posDef_inv_nonneg hbarS ((∫ x, x ∂p₂) - m₂)
    have hsub1 := condGaussianNLL_sub_mean_eq hp₁ m₁ hbarS
    have hsub2 := condGaussianNLL_sub_mean_eq hp₂ m₂ hbarS
    exact ⟨(sub_eq_zero.mp (eq_zero_of_inner_posDef_le_zero hbarS.inv (by linarith))).symm,
      (sub_eq_zero.mp (eq_zero_of_inner_posDef_le_zero hbarS.inv (by linarith))).symm⟩
  · rintro ⟨rfl, rfl⟩ m₁' m₂'
    have h1 := inner_posDef_inv_nonneg hbarS ((∫ x, x ∂p₁) - m₁')
    have h2 := inner_posDef_inv_nonneg hbarS ((∫ x, x ∂p₂) - m₂')
    linarith [condGaussianNLL_sub_mean_eq hp₁ m₁' hbarS, condGaussianNLL_sub_mean_eq hp₂ m₂' hbarS]

/-- **Proposition B.3 (linear Fisher expansion)**: when nearby NLL-fitted Gaussians share
$\bar\Sigma_{\theta, h} = \Sigma_\theta + O(h)$,
$D_{\mathrm{J}} = J_{\mathrm{lin}}(\theta)\,h^2 + O(h^3)$. -/
theorem flowJeffreysReal_nll_sharedCov_sub_linearFisherInfo_isBigO {U : Set ℝ} (hU : IsOpen U)
    {θ : ℝ} (hθ : θ ∈ U) {p : ℝ → Measure (EuclideanSpace ℝ ι)}
    (hp_prob : ∀ ξ ∈ U, IsProbabilityMeasure (p ξ)) (hp_Lp : ∀ ξ ∈ U, MemLp id 2 (p ξ))
    (hμ_smooth : ContDiffOn ℝ 2 (fun ξ ↦ ∫ x, x ∂p ξ) U)
    (hcov_pos : (TauCeti.covMatrix (p θ)).PosDef)
    {barS : ℝ → Matrix ι ι ℝ} (hbarS_pos : ∀ᶠ h in 𝓝 (0 : ℝ), (barS h).PosDef)
    (hbarS_diff : ∀ i j, (fun h : ℝ ↦ barS h i j - TauCeti.covMatrix (p θ) i j) =O[𝓝 0] id)
    {m₁ m₂ : ℝ → EuclideanSpace ℝ ι}
    (hopt : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ m₁' m₂' : EuclideanSpace ℝ ι,
      condGaussianNLL (p θ) (m₁ h) (barS h) + condGaussianNLL (p (θ + h)) (m₂ h) (barS h) ≤
        condGaussianNLL (p θ) m₁' (barS h) + condGaussianNLL (p (θ + h)) m₂' (barS h)) :
    (fun h : ℝ ↦
      (jeffreysDiv (multivariateGaussian (m₁ h) (barS h))
        (multivariateGaussian (m₂ h) (barS h))).toReal -
        linearFisherInfo (fun ξ ↦ ∫ x, x ∂p ξ) (fun ξ ↦ TauCeti.covMatrix (p ξ)) θ * h ^ 2)
      =O[𝓝 0] fun h ↦ h ^ 3 := by
  have hshared := sharedCov_jeffreys_sub_linearFisherInfo_isBigO hU hθ hμ_smooth
    (S := fun ξ ↦ TauCeti.covMatrix (p ξ)) hcov_pos hbarS_pos hbarS_diff
  have hmem : ∀ᶠ h in 𝓝 (0 : ℝ), θ + h ∈ U :=
    (continuous_const_add θ).continuousAt.eventually_mem (by simpa using hU.mem_nhds hθ)
  refine hshared.congr' ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards [hmem, hbarS_pos, hopt] with h hh hbarSh hoh
  obtain ⟨hm₁, hm₂⟩ := (@twoPoint_sharedCov_condGaussianNLL_le_iff ι _ _ (p θ) (p (θ + h))
    (hp_prob θ hθ) (hp_prob (θ + h) hh) (hp_Lp θ hθ) (hp_Lp (θ + h) hh)
    (barS h) hbarSh (m₁ h) (m₂ h)).mp hoh
  rw [hm₁, hm₂]

/-- **Proposition B.3 (linear Fisher limit)**:
$\lim_{h \to 0} D_{\mathrm{J}}(\mathcal{N}(m_{1,h}, \bar\Sigma_{\theta,h}),
\mathcal{N}(m_{2,h}, \bar\Sigma_{\theta,h})) / h^2 = J_{\mathrm{lin}}(\theta)$. -/
theorem tendsto_flowJeffreysReal_nll_sharedCov_div_sq_linearFisherInfo {U : Set ℝ} (hU : IsOpen U)
    {θ : ℝ} (hθ : θ ∈ U) {p : ℝ → Measure (EuclideanSpace ℝ ι)}
    (hp_prob : ∀ ξ ∈ U, IsProbabilityMeasure (p ξ)) (hp_Lp : ∀ ξ ∈ U, MemLp id 2 (p ξ))
    (hμ_smooth : ContDiffOn ℝ 2 (fun ξ ↦ ∫ x, x ∂p ξ) U)
    (hcov_pos : (TauCeti.covMatrix (p θ)).PosDef)
    {barS : ℝ → Matrix ι ι ℝ} (hbarS_pos : ∀ᶠ h in 𝓝 (0 : ℝ), (barS h).PosDef)
    (hbarS_diff : ∀ i j, (fun h : ℝ ↦ barS h i j - TauCeti.covMatrix (p θ) i j) =O[𝓝 0] id)
    {m₁ m₂ : ℝ → EuclideanSpace ℝ ι}
    (hopt : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ m₁' m₂' : EuclideanSpace ℝ ι,
      condGaussianNLL (p θ) (m₁ h) (barS h) + condGaussianNLL (p (θ + h)) (m₂ h) (barS h) ≤
        condGaussianNLL (p θ) m₁' (barS h) + condGaussianNLL (p (θ + h)) m₂' (barS h)) :
    Tendsto (fun h : ℝ ↦
      (jeffreysDiv (multivariateGaussian (m₁ h) (barS h))
        (multivariateGaussian (m₂ h) (barS h))).toReal / h ^ 2)
      (𝓝[≠] 0)
      (𝓝 (linearFisherInfo (fun ξ ↦ ∫ x, x ∂p ξ) (fun ξ ↦ TauCeti.covMatrix (p ξ)) θ)) :=
  tendsto_div_sq_of_sub_mul_sq_isBigO
    (flowJeffreysReal_nll_sharedCov_sub_linearFisherInfo_isBigO hU hθ hp_prob hp_Lp hμ_smooth
      hcov_pos hbarS_pos hbarS_diff hopt)

/-- Two-point joint shared-covariance NLL optimality and uniqueness: among separate means
$(m_1, m_2)$ and a shared positive-definite covariance $S \succ 0$, the equal-weight two-point
Gaussian NLL objective $\mathcal{L}_{\mathrm{NLL}, p_1}(m_1, S) +
\mathcal{L}_{\mathrm{NLL}, p_2}(m_2, S)$ is uniquely minimized at $m_1 = \mu_1$, $m_2 = \mu_2$,
and $S = \frac{1}{2}(\Sigma_1 + \Sigma_2)$. -/
theorem twoPoint_joint_sharedCov_condGaussianNLL_le_iff
    {p₁ p₂ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂]
    (hp₁ : MemLp id 2 p₁) (hp₂ : MemLp id 2 p₂)
    (hS₁ : (TauCeti.covMatrix p₁).PosDef) (hS₂ : (TauCeti.covMatrix p₂).PosDef)
    (m₁ m₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (∀ (m₁' m₂' : EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ), S'.PosDef →
      condGaussianNLL p₁ m₁ S + condGaussianNLL p₂ m₂ S ≤
        condGaussianNLL p₁ m₁' S' + condGaussianNLL p₂ m₂' S') ↔
      m₁ = ∫ x, x ∂p₁ ∧ m₂ = ∫ x, x ∂p₂ ∧
        S = (2 : ℝ)⁻¹ • (TauCeti.covMatrix p₁ + TauCeti.covMatrix p₂) := by
  let π : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true
  let p : Bool → Measure (EuclideanSpace ℝ ι) := fun c ↦ if c then p₂ else p₁
  let m : Bool → EuclideanSpace ℝ ι := fun c ↦ if c then m₂ else m₁
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ← add_smul, hhalf,
      one_smul]⟩
  have hπ_pos : ∀ c : Bool, 0 < π.real {c} := fun c ↦ by cases c <;> simp [π, measureReal_def]
  have hπ_half : ∀ c : Bool, π.real {c} = 2⁻¹ := fun c ↦ by
    cases c <;> simp [π, measureReal_def]
  have hp_prob : ∀ c : Bool, IsProbabilityMeasure (p c) := fun c ↦ by cases c <;> assumption
  have hp_Lp : ∀ c : Bool, MemLp id 2 (p c) := fun c ↦ by cases c <;> assumption
  have hcov : ∀ c : Bool, (TauCeti.covMatrix (p c)).PosDef := fun c ↦ by cases c <;> assumption
  have hpop : ∀ (n₁ n₂ : EuclideanSpace ℝ ι) (T : Matrix ι ι ℝ),
      popGaussianNLL π p (fun c ↦ if c then n₂ else n₁) (fun _ ↦ T) =
        2⁻¹ * (condGaussianNLL p₁ n₁ T + condGaussianNLL p₂ n₂ T) := fun n₁ n₂ T ↦ by
    rw [popGaussianNLL_eq_sum, Fintype.sum_bool]
    simp only [hπ_half, ↓reduceIte, Bool.false_eq_true, p]
    ring
  have hpool : pooledCov π p = (2 : ℝ)⁻¹ • (TauCeti.covMatrix p₁ + TauCeti.covMatrix p₂) := by
    rw [pooledCov_eq_sum, Fintype.sum_bool]
    simp only [hπ_half, ↓reduceIte, Bool.false_eq_true, p, ← smul_add]
    rw [add_comm]
  have hiff := @popGaussianNLL_shared_le_iff Bool ι _ _ _ _ _ π hπ_prob hπ_pos p hp_prob hp_Lp hcov
    m S hS
  have hmin_iff : (∀ (m₁' m₂' : EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ), S'.PosDef →
      condGaussianNLL p₁ m₁ S + condGaussianNLL p₂ m₂ S ≤
        condGaussianNLL p₁ m₁' S' + condGaussianNLL p₂ m₂' S') ↔
      (∀ (m' : Bool → EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ), S'.PosDef →
        popGaussianNLL π p m (fun _ ↦ S) ≤ popGaussianNLL π p m' (fun _ ↦ S')) := by
    constructor
    · intro h m' S' hS'
      rw [show m' = fun c ↦ if c then m' true else m' false by funext c; cases c <;> rfl,
        show m = fun c ↦ if c then m₂ else m₁ from rfl, hpop, hpop]
      exact mul_le_mul_of_nonneg_left (h (m' false) (m' true) S' hS') (by norm_num)
    · intro h m₁' m₂' S' hS'
      have hle := h (fun c ↦ if c then m₂' else m₁') S' hS'
      rw [show m = fun c ↦ if c then m₂ else m₁ from rfl, hpop, hpop] at hle
      linarith
  have hsol_iff : (m = (fun c ↦ ∫ x, x ∂p c) ∧ S = pooledCov π p) ↔
      m₁ = ∫ x, x ∂p₁ ∧ m₂ = ∫ x, x ∂p₂ ∧
        S = (2 : ℝ)⁻¹ • (TauCeti.covMatrix p₁ + TauCeti.covMatrix p₂) := by
    rw [funext_iff, hpool]
    constructor
    · rintro ⟨hm, rfl⟩
      exact ⟨by simpa [m, p] using hm false, by simpa [m, p] using hm true, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨fun c ↦ by cases c <;> simp [m, p], rfl⟩
  exact hmin_iff.trans (hiff.trans hsol_iff)

/-- **Proposition B.3 (joint two-point shared-covariance linear Fisher expansion)**: when
$(m_{1, h}, m_{2, h}, \bar S_h)$ jointly minimizes the equal-weight two-point shared-covariance
Gaussian NLL for all small $h$, $\bar S_h = \frac{1}{2}(\Sigma_\theta + \Sigma_{\theta+h}) =
\Sigma_\theta + O(h)$ automatically, and
$D_{\mathrm{J}}(\mathcal{N}(m_{1, h}, \bar S_h), \mathcal{N}(m_{2, h}, \bar S_h)) =
J_{\mathrm{lin}}(\theta)\,h^2 + O(h^3)$ as $h \to 0$. -/
theorem flowJeffreysReal_nll_jointSharedCov_sub_linearFisherInfo_isBigO {U : Set ℝ} (hU : IsOpen U)
    {θ : ℝ} (hθ : θ ∈ U) {p : ℝ → Measure (EuclideanSpace ℝ ι)}
    (hp_prob : ∀ ξ ∈ U, IsProbabilityMeasure (p ξ)) (hp_Lp : ∀ ξ ∈ U, MemLp id 2 (p ξ))
    (hμ_smooth : ContDiffOn ℝ 2 (fun ξ ↦ ∫ x, x ∂p ξ) U)
    (hcov_smooth : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ TauCeti.covMatrix (p ξ) i j) U)
    (hcov_pos : ∀ ξ ∈ U, (TauCeti.covMatrix (p ξ)).PosDef)
    {barS : ℝ → Matrix ι ι ℝ} (hbarS_pos : ∀ᶠ h in 𝓝 (0 : ℝ), (barS h).PosDef)
    {m₁ m₂ : ℝ → EuclideanSpace ℝ ι}
    (hopt : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ (m₁' m₂' : EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ),
      S'.PosDef →
        condGaussianNLL (p θ) (m₁ h) (barS h) + condGaussianNLL (p (θ + h)) (m₂ h) (barS h) ≤
          condGaussianNLL (p θ) m₁' S' + condGaussianNLL (p (θ + h)) m₂' S') :
    (fun h : ℝ ↦
      (jeffreysDiv (multivariateGaussian (m₁ h) (barS h))
        (multivariateGaussian (m₂ h) (barS h))).toReal -
        linearFisherInfo (fun ξ ↦ ∫ x, x ∂p ξ) (fun ξ ↦ TauCeti.covMatrix (p ξ)) θ * h ^ 2)
      =O[𝓝 0] fun h ↦ h ^ 3 := by
  have hmem : ∀ᶠ h in 𝓝 (0 : ℝ), θ + h ∈ U :=
    (continuous_const_add θ).continuousAt.eventually_mem (by simpa using hU.mem_nhds hθ)
  have hbarS_eq : ∀ᶠ h in 𝓝 (0 : ℝ),
      barS h = (2 : ℝ)⁻¹ • (TauCeti.covMatrix (p θ) + TauCeti.covMatrix (p (θ + h))) := by
    filter_upwards [hmem, hbarS_pos, hopt] with h hh hbarSh hoh
    exact (@twoPoint_joint_sharedCov_condGaussianNLL_le_iff ι _ _ (p θ) (p (θ + h))
      (hp_prob θ hθ) (hp_prob (θ + h) hh) (hp_Lp θ hθ) (hp_Lp (θ + h) hh)
      (hcov_pos θ hθ) (hcov_pos (θ + h) hh) (m₁ h) (m₂ h) (barS h) hbarSh).mp hoh |>.2.2
  have hbarS_diff : ∀ i j,
      (fun h : ℝ ↦ barS h i j - TauCeti.covMatrix (p θ) i j) =O[𝓝 0] id := fun i j ↦ by
    have hc := (isBigO_sub_of_contDiffOn_two hU hθ (hcov_smooth i j)).const_mul_left (2⁻¹ : ℝ)
    refine hc.congr' (hbarS_eq.mono fun h hh ↦ ?_) (.of_forall fun _ ↦ rfl)
    dsimp only; rw [hh]; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hopt_m : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ m₁' m₂' : EuclideanSpace ℝ ι,
      condGaussianNLL (p θ) (m₁ h) (barS h) + condGaussianNLL (p (θ + h)) (m₂ h) (barS h) ≤
        condGaussianNLL (p θ) m₁' (barS h) + condGaussianNLL (p (θ + h)) m₂' (barS h) := by
    filter_upwards [hbarS_pos, hopt] with h hbarSh hoh m₁' m₂'
    exact hoh m₁' m₂' (barS h) hbarSh
  exact flowJeffreysReal_nll_sharedCov_sub_linearFisherInfo_isBigO hU hθ hp_prob hp_Lp hμ_smooth
    (hcov_pos θ hθ) hbarS_pos hbarS_diff hopt_m

/-- **Proposition B.3 (joint two-point shared-covariance linear Fisher limit)**:
$\lim_{h \to 0} D_{\mathrm{J}}(\mathcal{N}(m_{1, h}, \bar S_h),
\mathcal{N}(m_{2, h}, \bar S_h)) / h^2 = J_{\mathrm{lin}}(\theta)$. -/
theorem tendsto_flowJeffreysReal_nll_jointSharedCov_div_sq_linearFisherInfo
    {U : Set ℝ} (hU : IsOpen U) {θ : ℝ} (hθ : θ ∈ U) {p : ℝ → Measure (EuclideanSpace ℝ ι)}
    (hp_prob : ∀ ξ ∈ U, IsProbabilityMeasure (p ξ)) (hp_Lp : ∀ ξ ∈ U, MemLp id 2 (p ξ))
    (hμ_smooth : ContDiffOn ℝ 2 (fun ξ ↦ ∫ x, x ∂p ξ) U)
    (hcov_smooth : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ TauCeti.covMatrix (p ξ) i j) U)
    (hcov_pos : ∀ ξ ∈ U, (TauCeti.covMatrix (p ξ)).PosDef)
    {barS : ℝ → Matrix ι ι ℝ} (hbarS_pos : ∀ᶠ h in 𝓝 (0 : ℝ), (barS h).PosDef)
    {m₁ m₂ : ℝ → EuclideanSpace ℝ ι}
    (hopt : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ (m₁' m₂' : EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ),
      S'.PosDef →
        condGaussianNLL (p θ) (m₁ h) (barS h) + condGaussianNLL (p (θ + h)) (m₂ h) (barS h) ≤
          condGaussianNLL (p θ) m₁' S' + condGaussianNLL (p (θ + h)) m₂' S') :
    Tendsto (fun h : ℝ ↦
      (jeffreysDiv (multivariateGaussian (m₁ h) (barS h))
        (multivariateGaussian (m₂ h) (barS h))).toReal / h ^ 2)
      (𝓝[≠] 0)
      (𝓝 (linearFisherInfo (fun ξ ↦ ∫ x, x ∂p ξ) (fun ξ ↦ TauCeti.covMatrix (p ξ)) θ)) :=
  tendsto_div_sq_of_sub_mul_sq_isBigO
    (flowJeffreysReal_nll_jointSharedCov_sub_linearFisherInfo_isBigO hU hθ hp_prob hp_Lp hμ_smooth
      hcov_smooth hcov_pos hbarS_pos hopt)

/-- Joint 2D non-vacuity check for Proposition B.3: exhibits a smooth stimulus-dependent Gaussian
family on `EuclideanSpace ℝ (Fin 2)` simultaneously satisfying both the condition-specific Gaussian
Fisher and joint two-point shared-covariance linear Fisher NLL correspondences with
$J_{\mathrm{lin}}(0) = \frac{1}{2} < \frac{5}{8} = J_{\mathrm{Gauss}}(0)$. -/
theorem exists_nll_fisher_fin_two :
    ∃ (U : Set ℝ) (θ : ℝ) (p : ℝ → Measure (EuclideanSpace ℝ (Fin 2)))
      (m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (barS : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsOpen U ∧ θ ∈ U ∧
      (∀ ξ ∈ U, IsProbabilityMeasure (p ξ)) ∧
      (∀ ξ ∈ U, MemLp id 2 (p ξ)) ∧
      ContDiffOn ℝ 2 (fun ξ ↦ ∫ x, x ∂p ξ) U ∧
      (∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ TauCeti.covMatrix (p ξ) i j) U) ∧
      (∀ ξ ∈ U, (TauCeti.covMatrix (p ξ)).PosDef) ∧
      (∀ᶠ h in 𝓝 (0 : ℝ), (barS h).PosDef) ∧
      (∀ᶠ h in 𝓝 (0 : ℝ), ∀ (m₁' m₂' : EuclideanSpace ℝ (Fin 2))
        (S' : Matrix (Fin 2) (Fin 2) ℝ), S'.PosDef →
        condGaussianNLL (p θ) (m₁ h) (barS h) + condGaussianNLL (p (θ + h)) (m₂ h) (barS h) ≤
          condGaussianNLL (p θ) m₁' S' + condGaussianNLL (p (θ + h)) m₂' S') ∧
      linearFisherInfo (fun ξ ↦ ∫ x, x ∂p ξ) (fun ξ ↦ TauCeti.covMatrix (p ξ)) θ = 2⁻¹ ∧
      gaussianFisherInfo (fun ξ ↦ ∫ x, x ∂p ξ) (fun ξ ↦ TauCeti.covMatrix (p ξ)) θ = 5 / 8 := by
  let U : Set ℝ := Ioo (-1 : ℝ) 1
  let μ : ℝ → EuclideanSpace ℝ (Fin 2) := fun ξ ↦
    ξ • EuclideanSpace.single (0 : Fin 2) 1 + (ξ ^ 2) • EuclideanSpace.single (1 : Fin 2) 1
  let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ξ ↦ Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 + Real.sin ξ else 1 + ξ ^ 2
  let p : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) := fun ξ ↦ multivariateGaussian (μ ξ) (S ξ)
  let m₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ μ 0
  let m₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun h ↦ μ (0 + h)
  let barS : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun h ↦ (2 : ℝ)⁻¹ • (S 0 + S (0 + h))
  have hθ : (0 : ℝ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hμ_cd : ContDiff ℝ 2 μ :=
    (contDiff_id.smul contDiff_const).add ((contDiff_id.pow 2).smul contDiff_const)
  have hS_cd : ∀ i j : Fin 2, ContDiff ℝ 2 (fun ξ ↦ S ξ i j) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [S, Matrix.diagonal_apply] <;> norm_num <;>
      fun_prop
  have hS_pos_all : ∀ ξ : ℝ, (S ξ).PosDef := fun ξ ↦ Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i
    · dsimp; linarith [Real.neg_one_le_sin ξ]
    · dsimp; nlinarith [sq_nonneg ξ]
  have hp_prob : ∀ ξ ∈ U, IsProbabilityMeasure (p ξ) := fun _ _ ↦ inferInstance
  have hp_Lp : ∀ ξ ∈ U, MemLp id 2 (p ξ) := fun _ _ ↦ IsGaussian.memLp_two_id
  have hm_eq : ∀ ξ : ℝ, ∫ x, x ∂p ξ = μ ξ := fun ξ ↦ integral_id_multivariateGaussian
  have hcov_eq : ∀ ξ : ℝ, TauCeti.covMatrix (p ξ) = S ξ := fun ξ ↦ by
    ext i j
    rw [TauCeti.covMatrix_apply]
    exact covariance_eval_multivariateGaussian (hS_pos_all ξ).posSemidef i j
  have hbarS_pos : ∀ h : ℝ, (barS h).PosDef := fun h ↦
    ((hS_pos_all 0).add (hS_pos_all (0 + h))).smul (by norm_num)
  have hopt : ∀ h : ℝ, ∀ (m₁' m₂' : EuclideanSpace ℝ (Fin 2))
      (S' : Matrix (Fin 2) (Fin 2) ℝ), S'.PosDef →
      condGaussianNLL (p 0) (m₁ h) (barS h) + condGaussianNLL (p (0 + h)) (m₂ h) (barS h) ≤
        condGaussianNLL (p 0) m₁' S' + condGaussianNLL (p (0 + h)) m₂' S' := fun h ↦
    (@twoPoint_joint_sharedCov_condGaussianNLL_le_iff (Fin 2) _ _ (p 0) (p (0 + h))
      inferInstance inferInstance IsGaussian.memLp_two_id IsGaussian.memLp_two_id
      (by simpa only [hcov_eq] using hS_pos_all 0)
      (by simpa only [hcov_eq] using hS_pos_all (0 + h))
      (m₁ h) (m₂ h) (barS h) (hbarS_pos h)).mpr
      ⟨by simp [m₁, hm_eq], by simp [m₂, hm_eq], by simp [barS, hcov_eq]⟩
  have hdμ : deriv μ 0 = EuclideanSpace.single (0 : Fin 2) 1 := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ ξ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h2 : HasDerivAt (fun ξ : ℝ ↦ (ξ ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 2)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hadd : HasDerivAt μ (EuclideanSpace.single (0 : Fin 2) 1) 0 := by
      simpa only [add_zero] using h1.fun_add h2
    exact hadd.deriv
  have hS0 : S 0 = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS0_inv : (S 0)⁻¹ = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2⁻¹ : ℝ) else 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hS0, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hdS0 : matrixDeriv S 0 = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0 := by
    ext i j; fin_cases i <;> fin_cases j
    · have h : HasDerivAt (fun ξ : ℝ ↦ S ξ 0 0) 1 0 := by
        simpa [S] using (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_add (Real.hasDerivAt_sin 0)
      simpa [matrixDeriv_apply] using h.deriv
    · simp [matrixDeriv_apply, S]
    · simp [matrixDeriv_apply, S]
    · have h : HasDerivAt (fun ξ : ℝ ↦ S ξ 1 1) 0 0 := by
        simpa [S] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
      simpa [matrixDeriv_apply] using h.deriv
  have hlin : linearFisherInfo μ S 0 = 2⁻¹ := by
    rw [linearFisherInfo_def, hdμ, hS0_inv]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, PiLp.single_apply]
  have hgauss : gaussianFisherInfo μ S 0 = 5 / 8 := by
    rw [gaussianFisherInfo_def, ← linearFisherInfo_def, hlin, hS0_inv, hdS0]
    simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    norm_num
  refine ⟨U, 0, p, m₁, m₂, barS, isOpen_Ioo, hθ, hp_prob, hp_Lp,
    (by simpa only [hm_eq] using hμ_cd.contDiffOn),
    fun i j ↦ (by simpa only [hcov_eq] using (hS_cd i j).contDiffOn),
    fun ξ _ ↦ (by simpa only [hcov_eq] using hS_pos_all ξ),
    .of_forall hbarS_pos, .of_forall hopt, ?_, ?_⟩
  · simpa only [hm_eq, hcov_eq] using hlin
  · simpa only [hm_eq, hcov_eq] using hgauss

end NLLFisherCorrespondence

end Papers.arxiv_2609_31544
