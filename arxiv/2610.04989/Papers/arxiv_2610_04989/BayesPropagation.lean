module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Richardson, "When Is a Graph a
   Covariance? Bayesian Residual Propagation under Covariance Uncertainty", arXiv:2610.04989,
   https://arxiv.org/abs/2610.04989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2610_04989.PropagationIdentity

/-!
# Bayes-Optimal Linear Residual Propagation

Formalizes Section 4.1 (`\label{rem:linear}`, `\label{prop:cb}`, `\label{eq:cb}`), the Bayesian
model-averaging posterior mean covariance formula (`\label{eq:bma}`), and Supplement S1.3 of
Robert Richardson, *When Is a Graph a Covariance? Bayesian Residual Propagation under Covariance
Uncertainty* (`arXiv:2610.04989v1`), building on `Papers.«arxiv-2610.04989».PropagationIdentity`.

Under expected squared-error loss, expected propagation gain depends on the uncertain covariance
matrix only through its posterior mean $\bar\Sigma = \mathbb{E}_\nu[\Sigma^\star]$, so posterior
dispersion introduces no additional shrinkage penalty. For fixed coefficients chosen before
observing $z_S$, the Bayes-optimal single-reveal coefficient is
$$c^B_{ia} =
  \frac{\mathbb{E}_\nu[\Sigma^\star_{ia}]}{\mathbb{E}_\nu[\Sigma^\star_{aa}] + \sigma^2}$$
and the Bayes-optimal multiple-reveal matrix is $C^B = \bar\Sigma_{US} \bar V_S^{-1}$ with
$\bar V_S = \bar\Sigma_{SS} + \sigma^2 I \succ 0$.

## Main declarations

* `posteriorMeanMatrix` (`_def`, `_apply`), `isSymm_posteriorMeanMatrix`,
  `posSemidef_posteriorMeanMatrix`, `isProbabilityMeasure_finsetSum_smul`,
  `posteriorMeanMatrix_finsetSum_measure`, `posteriorMeanMatrix_finsetSum_dirac`: posterior mean
  covariance matrix and Bayesian model averaging over finite mixtures.
* `integrable_quadraticSingleRevealGain`, `integral_quadraticSingleRevealGain_eq`,
  `condExp_quadraticSingleRevealGain_ae_eq`, `bayesOptSingleRevealCoeff` (`_def`, `_eq_div`,
  `_eq_zero_iff`), `integral_quadraticSingleRevealGain_bayesOpt_sub_eq`,
  `integral_quadraticSingleRevealGain_le_bayesOpt`,
  `integral_quadraticSingleRevealGain_eq_bayesOpt_iff`: Remark 1 and Proposition 2 (single reveal).
* `integrable_quadraticPropGain`, `integral_quadraticPropGain_eq`,
  `condExp_quadraticPropGain_ae_eq`, `bayesOptLinearPropMatrix` (`_def`),
  `integral_quadraticPropGain_le_bayesOpt`, `integral_quadraticPropGain_eq_bayesOpt_iff`,
  `integral_quadraticPropGain_bayesOpt_sub_eq_frobenius_norm_sq`: Remark 1 and Proposition 2
  (multiple reveals).
* `integral_singleRevealPropGain_eq_quadraticSingleRevealGain`,
  `integral_singleRevealPropGain_le_bayesOpt`, `integral_singleRevealPropGain_eq_bayesOpt_iff`,
  `integral_singleRevealPropGain_opt_sub_eq`, `integral_linearPropGain_eq_quadraticPropGain`,
  `integral_linearPropGain_le_bayesOpt`, `integral_linearPropGain_eq_bayesOpt_iff`,
  `integral_linearPropGain_opt_sub_eq_frobenius_norm_sq`: end-to-end probabilistic Bayes
  propagation identities directly on `singleRevealPropGain` and `linearPropGain`.

## Source correspondence

* `\label{rem:linear}` (Section 4.1, lines 296–309): `integral_quadraticSingleRevealGain_eq`,
  `condExp_quadraticSingleRevealGain_ae_eq`, `integral_quadraticPropGain_eq`,
  `condExp_quadraticPropGain_ae_eq`, `integral_singleRevealPropGain_eq_quadraticSingleRevealGain`,
  `integral_linearPropGain_eq_quadraticPropGain`.
* `\label{prop:cb}`, `\label{eq:cb}` (Section 4.1, lines 313–347; Supplement S1.3, lines 1024–1044):
  `bayesOptSingleRevealCoeff`, `bayesOptLinearPropMatrix`, `integral_quadraticSingleRevealGain_*`,
  `integral_quadraticPropGain_*`, `integral_singleRevealPropGain_*`, `integral_linearPropGain_*`.
* `\label{eq:bma}` (Section 4.2, lines 444–457): `posteriorMeanMatrix`,
  `isProbabilityMeasure_finsetSum_smul`, `posteriorMeanMatrix_finsetSum_measure`,
  `posteriorMeanMatrix_finsetSum_dirac`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_04989

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix MatrixOrder ProbabilityTheory ENNReal

/-! ### 1. Posterior Mean Matrix and Model Averaging -/

section PosteriorMean

variable {Θ V : Type*} {mΘ : MeasurableSpace Θ}

private lemma integral_finsetSum_mul {ι : Type*} {ν : Measure Θ} (s : Finset ι) (c : ι → ℝ)
    (f : ι → Θ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ θ, ∑ i ∈ s, c i * f i θ ∂ν = ∑ i ∈ s, c i * ∫ θ, f i θ ∂ν := by
  rw [integral_finsetSum _ fun i hi ↦ (hf i hi).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- Posterior mean matrix $\mathbb{E}_\nu[M(\theta)]$ defined entrywise by Bochner integration. -/
def posteriorMeanMatrix (M : Θ → Matrix V V ℝ) (ν : Measure Θ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∫ θ, M θ u v ∂ν

/-- Definitional expansion of `posteriorMeanMatrix`. -/
theorem posteriorMeanMatrix_def (M : Θ → Matrix V V ℝ) (ν : Measure Θ) :
    posteriorMeanMatrix M ν = Matrix.of fun u v ↦ ∫ θ, M θ u v ∂ν := rfl

/-- Entrywise evaluation of `posteriorMeanMatrix`. -/
@[simp, grind =]
theorem posteriorMeanMatrix_apply (M : Θ → Matrix V V ℝ) (ν : Measure Θ) (u v : V) :
    posteriorMeanMatrix M ν u v = ∫ θ, M θ u v ∂ν := rfl

/-- If every $M(\theta)$ is symmetric, then `posteriorMeanMatrix M ν` is symmetric. -/
theorem isSymm_posteriorMeanMatrix {M : Θ → Matrix V V ℝ} (hM : ∀ θ, (M θ).IsSymm)
    (ν : Measure Θ) : (posteriorMeanMatrix M ν).IsSymm := by
  ext u v; simp only [transpose_apply, posteriorMeanMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ((hM θ).apply v u).symm)

/-- If every $M(\theta)$ is positive semidefinite and entrywise integrable,
`posteriorMeanMatrix M ν` is positive semidefinite. -/
theorem posSemidef_posteriorMeanMatrix {M : Θ → Matrix V V ℝ} {ν : Measure Θ}
    (hM : ∀ θ, (M θ).PosSemidef) (hM_int : ∀ u v, Integrable (fun θ ↦ M θ u v) ν) :
    (posteriorMeanMatrix M ν).PosSemidef := by
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_posteriorMeanMatrix (fun θ ↦ (hM θ).1) ν), fun x ↦ ?_⟩
  have ht : ∀ u v, Integrable (fun θ ↦ (x u * x v) * M θ u v) ν :=
    fun u v ↦ (hM_int u v).const_mul _
  have hsum : (x.sum fun u xu ↦ x.sum fun v xv ↦ star xu * posteriorMeanMatrix M ν u v * xv) =
      ∫ θ, (x.sum fun u xu ↦ x.sum fun v xv ↦ star xu * M θ u v * xv) ∂ν := by
    simp only [Finsupp.sum, star_trivial, posteriorMeanMatrix_apply]
    have hin : ∀ u ∈ x.support, (∑ v ∈ x.support, x u * (∫ θ, M θ u v ∂ν) * x v) =
        ∫ θ, ∑ v ∈ x.support, (x u * x v) * M θ u v ∂ν := fun u _ ↦ by
      rw [integral_finsetSum_mul x.support (fun v ↦ x u * x v) (fun v θ ↦ M θ u v)
        (fun v _ ↦ hM_int u v)]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [Finset.sum_congr rfl hin,
      ← integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ ht u v]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring)
  rw [hsum]; exact integral_nonneg fun θ ↦ (hM θ).2 x

/-- A convex combination of probability measures with nonnegative weights summing to `1` is a
probability measure. -/
theorem isProbabilityMeasure_finsetSum_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (μ : ι → Measure Θ) (hw : ∀ m ∈ s, 0 ≤ w m) (hsum : ∑ m ∈ s, w m = 1)
    (hprob : ∀ m ∈ s, IsProbabilityMeasure (μ m)) :
    IsProbabilityMeasure (∑ m ∈ s, ENNReal.ofReal (w m) • μ m) := by
  refine ⟨?_⟩; simp only [sum_apply, smul_apply, smul_eq_mul]
  have hterm : ∀ m ∈ s, ENNReal.ofReal (w m) * μ m Set.univ = ENNReal.ofReal (w m) := fun m hm ↦ by
    have := hprob m hm; rw [measure_univ, mul_one]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hw, hsum, ENNReal.ofReal_one]

/-- **Bayesian model averaging identity**: `posteriorMeanMatrix` of a finite mixture equals the
weighted sum of component posterior means. -/
theorem posteriorMeanMatrix_finsetSum_measure {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (μ : ι → Measure Θ) (M : Θ → Matrix V V ℝ) (hw : ∀ m ∈ s, 0 ≤ w m)
    (h_int : ∀ m ∈ s, ∀ u v, Integrable (fun θ ↦ M θ u v) (μ m)) :
    posteriorMeanMatrix M (∑ m ∈ s, ENNReal.ofReal (w m) • μ m) =
      ∑ m ∈ s, w m • posteriorMeanMatrix M (μ m) := by
  ext u v; simp only [posteriorMeanMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum_measure fun m hm ↦ (h_int m hm u v).smul_measure ENNReal.ofReal_lt_top.ne]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw m hm)]

/-- Finite-grid quadrature specialization of `posteriorMeanMatrix_finsetSum_measure`. -/
theorem posteriorMeanMatrix_finsetSum_dirac [MeasurableSingletonClass Θ] (s : Finset Θ)
    (w : Θ → ℝ) (M : Θ → Matrix V V ℝ) (hw : ∀ θ ∈ s, 0 ≤ w θ) :
    posteriorMeanMatrix M (∑ θ ∈ s, ENNReal.ofReal (w θ) • Measure.dirac θ) =
      ∑ θ ∈ s, w θ • M θ := by
  rw [posteriorMeanMatrix_finsetSum_measure s w Measure.dirac M hw
    fun _ _ _ _ ↦ integrable_dirac (by simp)]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  ext u v; simp [Matrix.smul_apply, smul_eq_mul, integral_dirac]

end PosteriorMean

/-! ### 2. Linearity of Expected Gain and Bayes-Optimal Linear Propagation -/

section BayesLinearProp

section SingleRevealBayes

variable {Θ V : Type*} {mΘ : MeasurableSpace Θ}

/-- Integrability of `θ ↦ quadraticSingleRevealGain (M θ) σ a i c` from entrywise integrability. -/
theorem integrable_quadraticSingleRevealGain {M : Θ → Matrix V V ℝ} {ν : Measure Θ}
    [IsFiniteMeasure ν] {σ : ℝ} {a i : V} (hM_ia : Integrable (fun θ ↦ M θ i a) ν)
    (hM_aa : Integrable (fun θ ↦ M θ a a) ν) (c : ℝ) :
    Integrable (fun θ ↦ quadraticSingleRevealGain (M θ) σ a i c) ν := by
  simp_rw [quadraticSingleRevealGain_def]
  exact (hM_ia.const_mul (2 * c)).sub ((hM_aa.fun_add (integrable_const (σ ^ 2))).mul_const _)

/-- **Linearity of single-reveal expected gain**: expected gain equals `quadraticSingleRevealGain`
evaluated at `posteriorMeanMatrix M ν`. -/
theorem integral_quadraticSingleRevealGain_eq {M : Θ → Matrix V V ℝ} {ν : Measure Θ}
    [IsProbabilityMeasure ν] {σ : ℝ} {a i : V} (hM_ia : Integrable (fun θ ↦ M θ i a) ν)
    (hM_aa : Integrable (fun θ ↦ M θ a a) ν) (c : ℝ) :
    ∫ θ, quadraticSingleRevealGain (M θ) σ a i c ∂ν =
      quadraticSingleRevealGain (posteriorMeanMatrix M ν) σ a i c := by
  simp only [quadraticSingleRevealGain_def, posteriorMeanMatrix_apply]
  rw [integral_sub (hM_ia.const_mul (2 * c))
      ((hM_aa.fun_add (integrable_const (σ ^ 2))).mul_const (c ^ 2)),
    integral_const_mul, integral_mul_const, integral_add hM_aa (integrable_const (σ ^ 2)),
    integral_const, probReal_univ, one_smul]

/-- **Conditional-expectation linearity for single-reveal gain** with respect to $m \le m_0$. -/
theorem condExp_quadraticSingleRevealGain_ae_eq {m m₀ : MeasurableSpace Θ}
    {M : Θ → Matrix V V ℝ} {ν : Measure[m₀] Θ} [IsFiniteMeasure ν] (hm : m ≤ m₀) {σ : ℝ}
    {a i : V} (hM_ia : Integrable (fun θ ↦ M θ i a) ν)
    (hM_aa : Integrable (fun θ ↦ M θ a a) ν) (c : ℝ) :
    ν[fun θ ↦ quadraticSingleRevealGain (M θ) σ a i c | m] =ᵐ[ν]
      fun θ ↦ 2 * c * ν[fun ω ↦ M ω i a | m] θ -
        c ^ 2 * (ν[fun ω ↦ M ω a a | m] θ + σ ^ 2) := by
  have hexp : (fun θ ↦ quadraticSingleRevealGain (M θ) σ a i c) =
      (fun θ ↦ 2 * c * M θ i a) - ((fun θ ↦ c ^ 2 * M θ a a) + fun _ ↦ c ^ 2 * σ ^ 2) := by
    ext θ; simp only [quadraticSingleRevealGain_def, Pi.sub_apply, Pi.add_apply]; ring
  have h1 := condExp_sub (hM_ia.const_mul (2 * c))
    ((hM_aa.const_mul (c ^ 2)).add (integrable_const (c ^ 2 * σ ^ 2))) m
  have h2 : ν[fun θ ↦ 2 * c * M θ i a | m] =ᵐ[ν] fun θ ↦ 2 * c * ν[fun θ ↦ M θ i a | m] θ := by
    simpa [Pi.smul_def, smul_eq_mul] using condExp_smul (2 * c) (fun θ ↦ M θ i a) m (μ := ν)
  have h3 := condExp_add (hM_aa.const_mul (c ^ 2)) (integrable_const (c ^ 2 * σ ^ 2)) m
  have h4 : ν[fun θ ↦ c ^ 2 * M θ a a | m] =ᵐ[ν] fun θ ↦ c ^ 2 * ν[fun θ ↦ M θ a a | m] θ := by
    simpa [Pi.smul_def, smul_eq_mul] using condExp_smul (c ^ 2) (fun θ ↦ M θ a a) m (μ := ν)
  have h5 := condExp_const hm (c ^ 2 * σ ^ 2) (μ := ν)
  rw [hexp]; filter_upwards [h1, h2, h3, h4] with θ h1θ h2θ h3θ h4θ
  simp only [Pi.sub_apply, Pi.add_apply] at h1θ h3θ; rw [h1θ, h2θ, h3θ, h4θ, h5]; ring

/-- Bayes-optimal single-reveal coefficient
$c^B_{ia} = \mathbb{E}_\nu[M_{ia}] / (\mathbb{E}_\nu[M_{aa}] + \sigma^2)$. -/
def bayesOptSingleRevealCoeff (M : Θ → Matrix V V ℝ) (ν : Measure Θ) (σ : ℝ) (a i : V) : ℝ :=
  optSingleRevealCoeff (posteriorMeanMatrix M ν) σ a i

/-- Definitional expansion of `bayesOptSingleRevealCoeff`. -/
theorem bayesOptSingleRevealCoeff_def (M : Θ → Matrix V V ℝ) (ν : Measure Θ) (σ : ℝ) (a i : V) :
    bayesOptSingleRevealCoeff M ν σ a i = optSingleRevealCoeff (posteriorMeanMatrix M ν) σ a i :=
  rfl

/-- Explicit integral quotient formula for `bayesOptSingleRevealCoeff`. -/
theorem bayesOptSingleRevealCoeff_eq_div (M : Θ → Matrix V V ℝ) (ν : Measure Θ) (σ : ℝ)
    (a i : V) :
    bayesOptSingleRevealCoeff M ν σ a i = (∫ θ, M θ i a ∂ν) / ((∫ θ, M θ a a ∂ν) + σ ^ 2) := by
  rw [bayesOptSingleRevealCoeff, optSingleRevealCoeff_def, posteriorMeanMatrix_apply,
    posteriorMeanMatrix_apply]

/-- When $\mathbb{E}_\nu[M_{aa}] + \sigma^2 > 0$, `bayesOptSingleRevealCoeff` vanishes if and only
if the posterior mean cross-covariance $\mathbb{E}_\nu[M_{ia}]$ vanishes. -/
theorem bayesOptSingleRevealCoeff_eq_zero_iff {M : Θ → Matrix V V ℝ} {ν : Measure Θ} {σ : ℝ}
    {a i : V} (hV : 0 < (∫ θ, M θ a a ∂ν) + σ ^ 2) :
    bayesOptSingleRevealCoeff M ν σ a i = 0 ↔ ∫ θ, M θ i a ∂ν = 0 :=
  optSingleRevealCoeff_eq_zero_iff hV

/-- **Bayes-optimal single-reveal regret**:
expected excess gain of $c$ over $c^B$ equals $\bar V (c - c^B)^2$. -/
theorem integral_quadraticSingleRevealGain_bayesOpt_sub_eq {M : Θ → Matrix V V ℝ} {ν : Measure Θ}
    [IsProbabilityMeasure ν] {σ : ℝ} {a i : V} (hM_ia : Integrable (fun θ ↦ M θ i a) ν)
    (hM_aa : Integrable (fun θ ↦ M θ a a) ν) (hV : (∫ θ, M θ a a ∂ν) + σ ^ 2 ≠ 0) (c : ℝ) :
    ∫ θ, (quadraticSingleRevealGain (M θ) σ a i (bayesOptSingleRevealCoeff M ν σ a i) -
        quadraticSingleRevealGain (M θ) σ a i c) ∂ν =
      ((∫ θ, M θ a a ∂ν) + σ ^ 2) * (c - bayesOptSingleRevealCoeff M ν σ a i) ^ 2 := by
  rw [integral_sub (integrable_quadraticSingleRevealGain hM_ia hM_aa _)
      (integrable_quadraticSingleRevealGain hM_ia hM_aa _),
    integral_quadraticSingleRevealGain_eq hM_ia hM_aa,
    integral_quadraticSingleRevealGain_eq hM_ia hM_aa, bayesOptSingleRevealCoeff_def]
  exact quadraticSingleRevealGain_opt_sub_eq hV i c

/-- Optimality of `bayesOptSingleRevealCoeff` under posterior expectation. -/
theorem integral_quadraticSingleRevealGain_le_bayesOpt {M : Θ → Matrix V V ℝ} {ν : Measure Θ}
    [IsProbabilityMeasure ν] {σ : ℝ} {a i : V} (hM_ia : Integrable (fun θ ↦ M θ i a) ν)
    (hM_aa : Integrable (fun θ ↦ M θ a a) ν) (hV : 0 < (∫ θ, M θ a a ∂ν) + σ ^ 2) (c : ℝ) :
    ∫ θ, quadraticSingleRevealGain (M θ) σ a i c ∂ν ≤
      ∫ θ, quadraticSingleRevealGain (M θ) σ a i (bayesOptSingleRevealCoeff M ν σ a i) ∂ν := by
  simp_rw [integral_quadraticSingleRevealGain_eq hM_ia hM_aa]
  exact quadraticSingleRevealGain_le_opt hV i c

/-- Uniqueness of `bayesOptSingleRevealCoeff` when $\bar V > 0$. -/
theorem integral_quadraticSingleRevealGain_eq_bayesOpt_iff {M : Θ → Matrix V V ℝ}
    {ν : Measure Θ} [IsProbabilityMeasure ν] {σ : ℝ} {a i : V}
    (hM_ia : Integrable (fun θ ↦ M θ i a) ν) (hM_aa : Integrable (fun θ ↦ M θ a a) ν)
    (hV : 0 < (∫ θ, M θ a a ∂ν) + σ ^ 2) {c : ℝ} :
    ∫ θ, quadraticSingleRevealGain (M θ) σ a i c ∂ν =
        ∫ θ, quadraticSingleRevealGain (M θ) σ a i (bayesOptSingleRevealCoeff M ν σ a i) ∂ν ↔
      c = bayesOptSingleRevealCoeff M ν σ a i := by
  simp_rw [integral_quadraticSingleRevealGain_eq hM_ia hM_aa]
  exact quadraticSingleRevealGain_eq_opt_iff hV

end SingleRevealBayes

section MultipleRevealBayes

variable {Θ V : Type*} {mΘ : MeasurableSpace Θ} [Fintype V] [DecidableEq V]

private lemma quadraticPropGain_split (M : Matrix V V ℝ) (S : Finset V) (σ : ℝ)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    quadraticPropGain M S σ C =
      2 * (∑ p : ↥(Sᶜ) × ↥S, C p.1 p.2 * M p.2.1 p.1.1) -
        ((∑ p : ↥(Sᶜ) × ↥S × ↥S, (C p.1 p.2.1 * C p.1 p.2.2) * M p.2.1.1 p.2.2.1) +
          (C * ((σ ^ 2) • (1 : Matrix ↥S ↥S ℝ)) * Cᵀ).trace) := by
  rw [quadraticPropGain_def, obsDispersionMatrix_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add]
  congr 1
  · simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  · congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Integrability of `θ ↦ quadraticPropGain (M θ) S σ C` from entrywise integrability. -/
theorem integrable_quadraticPropGain {M : Θ → Matrix V V ℝ} {ν : Measure Θ} [IsFiniteMeasure ν]
    {S : Finset V} {σ : ℝ} (hM_int : ∀ u v, Integrable (fun θ ↦ M θ u v) ν)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    Integrable (fun θ ↦ quadraticPropGain (M θ) S σ C) ν := by
  simp_rw [quadraticPropGain_split]
  have h1 : Integrable (fun θ ↦ ∑ p : ↥(Sᶜ) × ↥S, C p.1 p.2 * M θ p.2.1 p.1.1) ν :=
    integrable_finsetSum _ fun p _ ↦ (hM_int _ _).const_mul _
  have h2 : Integrable
      (fun θ ↦ ∑ p : ↥(Sᶜ) × ↥S × ↥S, (C p.1 p.2.1 * C p.1 p.2.2) * M θ p.2.1.1 p.2.2.1) ν :=
    integrable_finsetSum _ fun p _ ↦ (hM_int _ _).const_mul _
  exact (h1.const_mul 2).sub (h2.fun_add (integrable_const _))

/-- **Linearity of multiple-reveal expected gain**: expected `quadraticPropGain` equals
`quadraticPropGain` evaluated at `posteriorMeanMatrix M ν`. -/
theorem integral_quadraticPropGain_eq {M : Θ → Matrix V V ℝ} {ν : Measure Θ}
    [IsProbabilityMeasure ν] {S : Finset V} {σ : ℝ}
    (hM_int : ∀ u v, Integrable (fun θ ↦ M θ u v) ν) (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    ∫ θ, quadraticPropGain (M θ) S σ C ∂ν =
      quadraticPropGain (posteriorMeanMatrix M ν) S σ C := by
  let f1 : Θ → ℝ := fun θ ↦ ∑ p : ↥(Sᶜ) × ↥S, C p.1 p.2 * M θ p.2.1 p.1.1
  let f2 : Θ → ℝ := fun θ ↦
    ∑ p : ↥(Sᶜ) × ↥S × ↥S, (C p.1 p.2.1 * C p.1 p.2.2) * M θ p.2.1.1 p.2.2.1
  let c0 : ℝ := (C * ((σ ^ 2) • (1 : Matrix ↥S ↥S ℝ)) * Cᵀ).trace
  have h1 : Integrable f1 ν := integrable_finsetSum _ fun _ _ ↦ (hM_int _ _).const_mul _
  have h2 : Integrable f2 ν := integrable_finsetSum _ fun _ _ ↦ (hM_int _ _).const_mul _
  have hf1 : ∫ θ, f1 θ ∂ν = ∑ p : ↥(Sᶜ) × ↥S, C p.1 p.2 * posteriorMeanMatrix M ν p.2.1 p.1.1 :=
    integral_finsetSum_mul Finset.univ _ _ fun _ _ ↦ hM_int _ _
  have hf2 : ∫ θ, f2 θ ∂ν = ∑ p : ↥(Sᶜ) × ↥S × ↥S,
      (C p.1 p.2.1 * C p.1 p.2.2) * posteriorMeanMatrix M ν p.2.1.1 p.2.2.1 :=
    integral_finsetSum_mul Finset.univ _ _ fun _ _ ↦ hM_int _ _
  simp_rw [quadraticPropGain_split]; change (∫ θ, (2 * f1 θ - (f2 θ + c0)) ∂ν) = _
  rw [integral_sub (h1.const_mul 2) (h2.fun_add (integrable_const c0)), integral_const_mul,
    integral_add h2 (integrable_const c0), integral_const, probReal_univ, one_smul, hf1, hf2]

private lemma condExp_finsetSum_mul {ι : Type*} {m m₀ : MeasurableSpace Θ} {ν : Measure[m₀] Θ}
    (s : Finset ι) (c : ι → ℝ) (f : ι → Θ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ν[fun θ ↦ ∑ i ∈ s, c i * f i θ | m] =ᵐ[ν] fun θ ↦ ∑ i ∈ s, c i * ν[f i | m] θ := by
  have heq : (fun θ ↦ ∑ i ∈ s, c i * f i θ) = ∑ i ∈ s, fun θ ↦ c i * f i θ := by ext θ; simp
  rw [heq]
  have hsum := condExp_finsetSum (s := s) (f := fun i θ ↦ c i * f i θ)
    (fun i hi ↦ (hf i hi).const_mul _) m (μ := ν)
  have hterms : ∀ᵐ θ ∂ν, ∀ i ∈ s, ν[fun ω ↦ c i * f i ω | m] θ = c i * ν[f i | m] θ :=
    (Filter.eventually_all_finset s).mpr fun i _ ↦
      show ν[fun ω ↦ c i * f i ω | m] =ᵐ[ν] fun ω ↦ c i * ν[f i | m] ω by
        simpa [Pi.smul_def, smul_eq_mul] using condExp_smul (c i) (f i) m (μ := ν)
  filter_upwards [hsum, hterms] with θ h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl h2

/-- **Conditional-expectation linearity for multiple-reveal gain** with respect to $m \le m_0$. -/
theorem condExp_quadraticPropGain_ae_eq {m m₀ : MeasurableSpace Θ}
    {M : Θ → Matrix V V ℝ} {ν : Measure[m₀] Θ} [IsFiniteMeasure ν] (hm : m ≤ m₀)
    {S : Finset V} {σ : ℝ} (hM_int : ∀ u v, Integrable (fun θ ↦ M θ u v) ν)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    ν[fun θ ↦ quadraticPropGain (M θ) S σ C | m] =ᵐ[ν]
      fun θ ↦ quadraticPropGain (Matrix.of fun u v ↦ ν[fun ω ↦ M ω u v | m] θ) S σ C := by
  let f1 : Θ → ℝ := fun θ ↦ ∑ p : ↥(Sᶜ) × ↥S, C p.1 p.2 * M θ p.2.1 p.1.1
  let f2 : Θ → ℝ := fun θ ↦
    ∑ p : ↥(Sᶜ) × ↥S × ↥S, (C p.1 p.2.1 * C p.1 p.2.2) * M θ p.2.1.1 p.2.2.1
  let c0 : ℝ := (C * ((σ ^ 2) • (1 : Matrix ↥S ↥S ℝ)) * Cᵀ).trace
  have h1 : Integrable f1 ν := integrable_finsetSum _ fun _ _ ↦ (hM_int _ _).const_mul _
  have h2 : Integrable f2 ν := integrable_finsetSum _ fun _ _ ↦ (hM_int _ _).const_mul _
  have hc_sub := condExp_sub (h1.const_mul 2) (h2.add (integrable_const c0)) m
  have hc_2f1 : ν[fun θ ↦ 2 * f1 θ | m] =ᵐ[ν] fun θ ↦ 2 * ν[f1 | m] θ := by
    simpa [Pi.smul_def, smul_eq_mul] using condExp_smul (2 : ℝ) f1 m (μ := ν)
  have hc_add := condExp_add h2 (integrable_const c0) m
  have hc_c0 : ν[fun _ : Θ ↦ c0 | m] = fun _ ↦ c0 := condExp_const hm c0 (μ := ν)
  have hc_f1 := condExp_finsetSum_mul (m := m) (ν := ν) Finset.univ
    (fun p : ↥(Sᶜ) × ↥S ↦ C p.1 p.2) (fun p θ ↦ M θ p.2.1 p.1.1) fun _ _ ↦ hM_int _ _
  have hc_f2 := condExp_finsetSum_mul (m := m) (ν := ν) Finset.univ
    (fun p : ↥(Sᶜ) × ↥S × ↥S ↦ C p.1 p.2.1 * C p.1 p.2.2)
    (fun p θ ↦ M θ p.2.1.1 p.2.2.1) fun _ _ ↦ hM_int _ _
  simp_rw [quadraticPropGain_split]
  filter_upwards [hc_sub, hc_2f1, hc_add, hc_f1, hc_f2] with θ hsub h2f1 hadd hf1 hf2
  change ν[(fun ω ↦ 2 * f1 ω) - (f2 + fun _ ↦ c0) | m] θ = _
  rw [hsub, Pi.sub_apply, h2f1, hadd, Pi.add_apply, hc_c0, hf1, hf2]
  simp only [Matrix.of_apply]
  rfl

/-- Bayes-optimal linear propagation matrix $C^B = \bar\Sigma_{US} \bar V_S^{-1}$. -/
def bayesOptLinearPropMatrix (M : Θ → Matrix V V ℝ) (ν : Measure Θ) (S : Finset V) (σ : ℝ) :
    Matrix ↥(Sᶜ) ↥S ℝ :=
  optLinearPropMatrix (posteriorMeanMatrix M ν) S σ

/-- Definitional expansion of `bayesOptLinearPropMatrix`. -/
theorem bayesOptLinearPropMatrix_def (M : Θ → Matrix V V ℝ) (ν : Measure Θ) (S : Finset V)
    (σ : ℝ) :
    bayesOptLinearPropMatrix M ν S σ = optLinearPropMatrix (posteriorMeanMatrix M ν) S σ := rfl

/-- Optimality of `bayesOptLinearPropMatrix` under posterior expectation. -/
theorem integral_quadraticPropGain_le_bayesOpt {M : Θ → Matrix V V ℝ} {ν : Measure Θ}
    [IsProbabilityMeasure ν] {S : Finset V} {σ : ℝ} (hM_symm : ∀ θ, (M θ).IsSymm)
    (hM_int : ∀ u v, Integrable (fun θ ↦ M θ u v) ν)
    (hVS : (obsDispersionMatrix (posteriorMeanMatrix M ν) S σ).PosDef)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    ∫ θ, quadraticPropGain (M θ) S σ C ∂ν ≤
      ∫ θ, quadraticPropGain (M θ) S σ (bayesOptLinearPropMatrix M ν S σ) ∂ν := by
  simp_rw [integral_quadraticPropGain_eq hM_int]
  exact quadraticPropGain_le_opt (isSymm_posteriorMeanMatrix hM_symm ν) hVS C

/-- Uniqueness of `bayesOptLinearPropMatrix` when $\bar V_S \succ 0$. -/
theorem integral_quadraticPropGain_eq_bayesOpt_iff {M : Θ → Matrix V V ℝ} {ν : Measure Θ}
    [IsProbabilityMeasure ν] {S : Finset V} {σ : ℝ} (hM_symm : ∀ θ, (M θ).IsSymm)
    (hM_int : ∀ u v, Integrable (fun θ ↦ M θ u v) ν)
    (hVS : (obsDispersionMatrix (posteriorMeanMatrix M ν) S σ).PosDef)
    {C : Matrix ↥(Sᶜ) ↥S ℝ} :
    ∫ θ, quadraticPropGain (M θ) S σ C ∂ν =
        ∫ θ, quadraticPropGain (M θ) S σ (bayesOptLinearPropMatrix M ν S σ) ∂ν ↔
      C = bayesOptLinearPropMatrix M ν S σ := by
  simp_rw [integral_quadraticPropGain_eq hM_int]
  exact quadraticPropGain_eq_opt_iff (isSymm_posteriorMeanMatrix hM_symm ν) hVS

open scoped Matrix.Norms.Frobenius in
/-- **Bayes-optimal multiple-reveal excess-error identity**:
$\mathbb{E}_\nu[\Delta_{\mathrm{quad}}(C^B; S) - \Delta_{\mathrm{quad}}(C; S)]
  = \bigl\|(C - C^B)\bar V_S^{1/2}\bigr\|_F^2$. -/
theorem integral_quadraticPropGain_bayesOpt_sub_eq_frobenius_norm_sq {M : Θ → Matrix V V ℝ}
    {ν : Measure Θ} [IsProbabilityMeasure ν] {S : Finset V} {σ : ℝ}
    (hM_symm : ∀ θ, (M θ).IsSymm) (hM_int : ∀ u v, Integrable (fun θ ↦ M θ u v) ν)
    (hVS : (obsDispersionMatrix (posteriorMeanMatrix M ν) S σ).PosDef)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    ∫ θ, (quadraticPropGain (M θ) S σ (bayesOptLinearPropMatrix M ν S σ) -
        quadraticPropGain (M θ) S σ C) ∂ν =
      ‖(C - bayesOptLinearPropMatrix M ν S σ) *
        CFC.sqrt (obsDispersionMatrix (posteriorMeanMatrix M ν) S σ)‖ ^ 2 := by
  rw [integral_sub (integrable_quadraticPropGain hM_int _) (integrable_quadraticPropGain hM_int _),
    integral_quadraticPropGain_eq hM_int, integral_quadraticPropGain_eq hM_int,
    bayesOptLinearPropMatrix_def, ← linearPropRegret_def]
  exact linearPropRegret_eq_frobenius_norm_sq (isSymm_posteriorMeanMatrix hM_symm ν) hVS C

end MultipleRevealBayes

section ProbabilisticBridge

variable {Θ Ω V : Type*} {mΘ : MeasurableSpace Θ} {mΩ : MeasurableSpace Ω}

/-- **End-to-end single-reveal Bayes propagation identity** connecting `singleRevealPropGain` to
`posteriorMeanMatrix`. -/
theorem integral_singleRevealPropGain_eq_quadraticSingleRevealGain {r : Θ → Ω → V → ℝ}
    {εa : Θ → Ω → ℝ} {μ : Θ → Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure ν] {σ : ℝ}
    {a i : V} (hr_lp : ∀ θ v, MemLp (fun ω ↦ r θ ω v) 2 (μ θ))
    (hr_mean : ∀ θ v, ∫ ω, r θ ω v ∂(μ θ) = 0) (h_indep : ∀ θ, IndepFun (r θ) (εa θ) (μ θ))
    (hε_lp : ∀ θ, MemLp (εa θ) 2 (μ θ)) (hε_mean : ∀ θ, ∫ ω, εa θ ω ∂(μ θ) = 0)
    (hε_var : ∀ θ, ∫ ω, (εa θ ω) ^ 2 ∂(μ θ) = σ ^ 2)
    (hcov_ia : Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) i a) ν)
    (hcov_aa : Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) a a) ν) (c : ℝ) :
    ∫ θ, singleRevealPropGain (r θ) (εa θ) (μ θ) a i c ∂ν =
      quadraticSingleRevealGain
        (posteriorMeanMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν) σ a i c := by
  simp_rw [fun θ ↦ singleRevealPropGain_eq_quadraticSingleRevealGain (hr_lp θ) (hr_mean θ)
    (h_indep θ) (hε_lp θ) (hε_mean θ) (hε_var θ) a i c]
  exact integral_quadraticSingleRevealGain_eq hcov_ia hcov_aa c

/-- **End-to-end single-reveal Bayes optimality** for `singleRevealPropGain`. -/
theorem integral_singleRevealPropGain_le_bayesOpt {r : Θ → Ω → V → ℝ}
    {εa : Θ → Ω → ℝ} {μ : Θ → Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure ν] {σ : ℝ}
    {a i : V} (hr_lp : ∀ θ v, MemLp (fun ω ↦ r θ ω v) 2 (μ θ))
    (hr_mean : ∀ θ v, ∫ ω, r θ ω v ∂(μ θ) = 0) (h_indep : ∀ θ, IndepFun (r θ) (εa θ) (μ θ))
    (hε_lp : ∀ θ, MemLp (εa θ) 2 (μ θ)) (hε_mean : ∀ θ, ∫ ω, εa θ ω ∂(μ θ) = 0)
    (hε_var : ∀ θ, ∫ ω, (εa θ ω) ^ 2 ∂(μ θ) = σ ^ 2)
    (hcov_ia : Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) i a) ν)
    (hcov_aa : Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) a a) ν)
    (hV : 0 < (∫ θ, residualCovMatrix (r θ) (μ θ) a a ∂ν) + σ ^ 2) (c : ℝ) :
    ∫ θ, singleRevealPropGain (r θ) (εa θ) (μ θ) a i c ∂ν ≤
      ∫ θ, singleRevealPropGain (r θ) (εa θ) (μ θ) a i
        (bayesOptSingleRevealCoeff (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν σ a i) ∂ν := by
  simp_rw [fun c' θ ↦ singleRevealPropGain_eq_quadraticSingleRevealGain (hr_lp θ) (hr_mean θ)
    (h_indep θ) (hε_lp θ) (hε_mean θ) (hε_var θ) a i c']
  exact integral_quadraticSingleRevealGain_le_bayesOpt hcov_ia hcov_aa hV c

/-- **End-to-end single-reveal Bayes uniqueness** for `singleRevealPropGain`. -/
theorem integral_singleRevealPropGain_eq_bayesOpt_iff {r : Θ → Ω → V → ℝ}
    {εa : Θ → Ω → ℝ} {μ : Θ → Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure ν] {σ : ℝ}
    {a i : V} (hr_lp : ∀ θ v, MemLp (fun ω ↦ r θ ω v) 2 (μ θ))
    (hr_mean : ∀ θ v, ∫ ω, r θ ω v ∂(μ θ) = 0) (h_indep : ∀ θ, IndepFun (r θ) (εa θ) (μ θ))
    (hε_lp : ∀ θ, MemLp (εa θ) 2 (μ θ)) (hε_mean : ∀ θ, ∫ ω, εa θ ω ∂(μ θ) = 0)
    (hε_var : ∀ θ, ∫ ω, (εa θ ω) ^ 2 ∂(μ θ) = σ ^ 2)
    (hcov_ia : Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) i a) ν)
    (hcov_aa : Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) a a) ν)
    (hV : 0 < (∫ θ, residualCovMatrix (r θ) (μ θ) a a ∂ν) + σ ^ 2) {c : ℝ} :
    ∫ θ, singleRevealPropGain (r θ) (εa θ) (μ θ) a i c ∂ν =
        ∫ θ, singleRevealPropGain (r θ) (εa θ) (μ θ) a i
          (bayesOptSingleRevealCoeff (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν σ a i) ∂ν ↔
      c = bayesOptSingleRevealCoeff (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν σ a i := by
  simp_rw [fun c' θ ↦ singleRevealPropGain_eq_quadraticSingleRevealGain (hr_lp θ) (hr_mean θ)
    (h_indep θ) (hε_lp θ) (hε_mean θ) (hε_var θ) a i c']
  exact integral_quadraticSingleRevealGain_eq_bayesOpt_iff hcov_ia hcov_aa hV

/-- **End-to-end single-reveal Bayes excess-error identity** for `singleRevealPropGain`. -/
theorem integral_singleRevealPropGain_opt_sub_eq {r : Θ → Ω → V → ℝ}
    {εa : Θ → Ω → ℝ} {μ : Θ → Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure ν] {σ : ℝ}
    {a i : V} (hr_lp : ∀ θ v, MemLp (fun ω ↦ r θ ω v) 2 (μ θ))
    (hr_mean : ∀ θ v, ∫ ω, r θ ω v ∂(μ θ) = 0) (h_indep : ∀ θ, IndepFun (r θ) (εa θ) (μ θ))
    (hε_lp : ∀ θ, MemLp (εa θ) 2 (μ θ)) (hε_mean : ∀ θ, ∫ ω, εa θ ω ∂(μ θ) = 0)
    (hε_var : ∀ θ, ∫ ω, (εa θ ω) ^ 2 ∂(μ θ) = σ ^ 2)
    (hcov_ia : Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) i a) ν)
    (hcov_aa : Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) a a) ν)
    (hV : (∫ θ, residualCovMatrix (r θ) (μ θ) a a ∂ν) + σ ^ 2 ≠ 0) (c : ℝ) :
    ∫ θ, (singleRevealPropGain (r θ) (εa θ) (μ θ) a i
          (bayesOptSingleRevealCoeff (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν σ a i) -
        singleRevealPropGain (r θ) (εa θ) (μ θ) a i c) ∂ν =
      ((∫ θ, residualCovMatrix (r θ) (μ θ) a a ∂ν) + σ ^ 2) *
        (c - bayesOptSingleRevealCoeff (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν σ a i) ^ 2 := by
  simp_rw [fun c' θ ↦ singleRevealPropGain_eq_quadraticSingleRevealGain (hr_lp θ) (hr_mean θ)
    (h_indep θ) (hε_lp θ) (hε_mean θ) (hε_var θ) a i c']
  exact integral_quadraticSingleRevealGain_bayesOpt_sub_eq hcov_ia hcov_aa hV c

variable [Fintype V] [DecidableEq V]

/-- **End-to-end Bayes propagation identity** connecting `linearPropGain` to
`posteriorMeanMatrix`. -/
theorem integral_linearPropGain_eq_quadraticPropGain {S : Finset V} {r : Θ → Ω → V → ℝ}
    {ε : Θ → Ω → ↥S → ℝ} {μ : Θ → Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure ν] {σ : ℝ}
    (hr_lp : ∀ θ v, MemLp (fun ω ↦ r θ ω v) 2 (μ θ)) (hr_mean : ∀ θ v, ∫ ω, r θ ω v ∂(μ θ) = 0)
    (h_indep : ∀ θ, IndepFun (r θ) (ε θ) (μ θ)) (hε_lp : ∀ θ a, MemLp (fun ω ↦ ε θ ω a) 2 (μ θ))
    (hε_mean : ∀ θ a, ∫ ω, ε θ ω a ∂(μ θ) = 0)
    (hε_cov : ∀ θ (a b : ↥S), ∫ ω, ε θ ω a * ε θ ω b ∂(μ θ) = if a = b then σ ^ 2 else 0)
    (hcov_int : ∀ u v, Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) u v) ν)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    ∫ θ, linearPropGain S (r θ) (ε θ) (μ θ) C ∂ν =
      quadraticPropGain (posteriorMeanMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν)
        S σ C := by
  simp_rw [fun θ ↦ linearPropGain_eq_quadraticPropGain (hr_lp θ) (hr_mean θ) (h_indep θ)
    (hε_lp θ) (hε_mean θ) (hε_cov θ) C]
  exact integral_quadraticPropGain_eq hcov_int C

/-- **End-to-end Bayes optimality for `linearPropGain`**. -/
theorem integral_linearPropGain_le_bayesOpt {S : Finset V} {r : Θ → Ω → V → ℝ}
    {ε : Θ → Ω → ↥S → ℝ} {μ : Θ → Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure ν] {σ : ℝ}
    (hr_lp : ∀ θ v, MemLp (fun ω ↦ r θ ω v) 2 (μ θ)) (hr_mean : ∀ θ v, ∫ ω, r θ ω v ∂(μ θ) = 0)
    (h_indep : ∀ θ, IndepFun (r θ) (ε θ) (μ θ)) (hε_lp : ∀ θ a, MemLp (fun ω ↦ ε θ ω a) 2 (μ θ))
    (hε_mean : ∀ θ a, ∫ ω, ε θ ω a ∂(μ θ) = 0)
    (hε_cov : ∀ θ (a b : ↥S), ∫ ω, ε θ ω a * ε θ ω b ∂(μ θ) = if a = b then σ ^ 2 else 0)
    (hcov_int : ∀ u v, Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) u v) ν)
    (hVS : (obsDispersionMatrix
      (posteriorMeanMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν) S σ).PosDef)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    ∫ θ, linearPropGain S (r θ) (ε θ) (μ θ) C ∂ν ≤
      ∫ θ, linearPropGain S (r θ) (ε θ) (μ θ)
        (bayesOptLinearPropMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν S σ) ∂ν := by
  simp_rw [fun C' θ ↦ linearPropGain_eq_quadraticPropGain (hr_lp θ) (hr_mean θ) (h_indep θ)
    (hε_lp θ) (hε_mean θ) (hε_cov θ) C']
  exact integral_quadraticPropGain_le_bayesOpt
    (fun θ ↦ isSymm_residualCovMatrix (r θ) (μ θ)) hcov_int hVS C

/-- **End-to-end Bayes uniqueness for `linearPropGain`**. -/
theorem integral_linearPropGain_eq_bayesOpt_iff {S : Finset V} {r : Θ → Ω → V → ℝ}
    {ε : Θ → Ω → ↥S → ℝ} {μ : Θ → Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure ν] {σ : ℝ}
    (hr_lp : ∀ θ v, MemLp (fun ω ↦ r θ ω v) 2 (μ θ)) (hr_mean : ∀ θ v, ∫ ω, r θ ω v ∂(μ θ) = 0)
    (h_indep : ∀ θ, IndepFun (r θ) (ε θ) (μ θ)) (hε_lp : ∀ θ a, MemLp (fun ω ↦ ε θ ω a) 2 (μ θ))
    (hε_mean : ∀ θ a, ∫ ω, ε θ ω a ∂(μ θ) = 0)
    (hε_cov : ∀ θ (a b : ↥S), ∫ ω, ε θ ω a * ε θ ω b ∂(μ θ) = if a = b then σ ^ 2 else 0)
    (hcov_int : ∀ u v, Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) u v) ν)
    (hVS : (obsDispersionMatrix
      (posteriorMeanMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν) S σ).PosDef)
    {C : Matrix ↥(Sᶜ) ↥S ℝ} :
    ∫ θ, linearPropGain S (r θ) (ε θ) (μ θ) C ∂ν =
        ∫ θ, linearPropGain S (r θ) (ε θ) (μ θ)
          (bayesOptLinearPropMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν S σ) ∂ν ↔
      C = bayesOptLinearPropMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν S σ := by
  simp_rw [fun C' θ ↦ linearPropGain_eq_quadraticPropGain (hr_lp θ) (hr_mean θ) (h_indep θ)
    (hε_lp θ) (hε_mean θ) (hε_cov θ) C']
  exact integral_quadraticPropGain_eq_bayesOpt_iff
    (fun θ ↦ isSymm_residualCovMatrix (r θ) (μ θ)) hcov_int hVS

open scoped Matrix.Norms.Frobenius in
/-- **End-to-end Bayes excess-error identity for `linearPropGain`**. -/
theorem integral_linearPropGain_opt_sub_eq_frobenius_norm_sq {S : Finset V} {r : Θ → Ω → V → ℝ}
    {ε : Θ → Ω → ↥S → ℝ} {μ : Θ → Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure ν] {σ : ℝ}
    (hr_lp : ∀ θ v, MemLp (fun ω ↦ r θ ω v) 2 (μ θ)) (hr_mean : ∀ θ v, ∫ ω, r θ ω v ∂(μ θ) = 0)
    (h_indep : ∀ θ, IndepFun (r θ) (ε θ) (μ θ)) (hε_lp : ∀ θ a, MemLp (fun ω ↦ ε θ ω a) 2 (μ θ))
    (hε_mean : ∀ θ a, ∫ ω, ε θ ω a ∂(μ θ) = 0)
    (hε_cov : ∀ θ (a b : ↥S), ∫ ω, ε θ ω a * ε θ ω b ∂(μ θ) = if a = b then σ ^ 2 else 0)
    (hcov_int : ∀ u v, Integrable (fun θ ↦ residualCovMatrix (r θ) (μ θ) u v) ν)
    (hVS : (obsDispersionMatrix
      (posteriorMeanMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν) S σ).PosDef)
    (C : Matrix ↥(Sᶜ) ↥S ℝ) :
    ∫ θ, (linearPropGain S (r θ) (ε θ) (μ θ)
          (bayesOptLinearPropMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν S σ) -
        linearPropGain S (r θ) (ε θ) (μ θ) C) ∂ν =
      ‖(C - bayesOptLinearPropMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν S σ) *
        CFC.sqrt (obsDispersionMatrix
          (posteriorMeanMatrix (fun θ ↦ residualCovMatrix (r θ) (μ θ)) ν) S σ)‖ ^ 2 := by
  simp_rw [fun C' θ ↦ linearPropGain_eq_quadraticPropGain (hr_lp θ) (hr_mean θ) (h_indep θ)
    (hε_lp θ) (hε_mean θ) (hε_cov θ) C']
  exact integral_quadraticPropGain_bayesOpt_sub_eq_frobenius_norm_sq
    (fun θ ↦ isSymm_residualCovMatrix (r θ) (μ θ)) hcov_int hVS C

end ProbabilisticBridge

end BayesLinearProp

end Papers.arxiv_2610_04989
