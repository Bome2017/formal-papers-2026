module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhexiao Lin, Peter J. Bickel, Peng Ding,
   "Introducing the b-value: combining unbiased and biased estimators from a sensitivity
   analysis perspective", arXiv:2602.16310 (v1), https://arxiv.org/abs/2602.16310v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16310.Defs
public import Papers.arxiv_2602_16310.UnivariateCI
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import all Papers.arxiv_2602_16310.Defs
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Dependent Univariate Estimators and Bias-Dependent Estimator Comparison

This module formalizes two univariate extensions from `arXiv:2602.16310v1`:

1. **Dependent univariate estimators** (`sec:dependent`, `sec:dependence`): when $(\hat\tau_0,
   \hat\tau_1)$ are jointly normal with known correlation $\rho \in (-1, 1)$ and
   $\rho \sigma_1 \neq \sigma_0$, the reparametrized biased estimator
   $\hat\tau_1' = (\hat\tau_1 - (\rho\sigma_1/\sigma_0)\hat\tau_0)/(1 - \rho\sigma_1/\sigma_0)$
   is independent of $\hat\tau_0$ with transformed bias $\Delta' = \Delta / (1 - \rho\sigma_1 /
   \sigma_0)$ and standard deviation $\sigma_1' = \sqrt{1 - \rho^2}\,\sigma_1 / |1 - \rho\sigma_1
   / \sigma_0|$. Back-transforming valid confidence intervals and b-values rescales the bias bound
   and b-value by $|1 - \rho\sigma_1/\sigma_0|$.
2. **Comparison with bias-dependent point estimators** (`sec:bias_dependent`): subtracting the
   estimated bias $\hat\Delta = \hat\tau_1 - \hat\tau_0$ collapses $\hat\tau_{\rm PW}$ to
   $\hat\tau_0$; taking the union of bias-corrected confidence intervals over $|\Delta| \le b$ is
   always conservative relative to critical-value calibration, and for the precision-weighted
   estimator yields a strictly wider interval whenever $b > 0$ (with equality iff $b = 0$).

## Main declarations

- `bivariateCovMatrix`, `posSemidef_bivariateCovMatrix`, `correlatedBivariateLaw`,
  `depTransformedEst`: correlated bivariate normal model and orthogonalizing reparametrization.
- `hasLaw_depReparam`: exact reduction of `correlatedBivariateLaw` to independent `bivariateLaw`
  (`sec:dependent`, equation `eq:htau1_prime`).
- `isValidCI_depBackTransform`, `bValue_depBackTransform`: back-transformation of valid confidence
  intervals and b-values (`sec:dependent`, `sec:dependence`).
- `pwEstimator_sub_estimated_bias`, `union_ci_coverage_ge`, `union_ci_conservative_general`,
  `pwHalfLength_le_union`, `pwHalfLength_lt_union`, `pwHalfLength_eq_union_iff`: efficiency
  dominance over bias-dependent point estimators (`sec:bias_dependent`).

## Source correspondence

Corresponds to Section 3.5 (`sec:dependent`, `eq:htau1_prime`), Appendix A.4 (`sec:dependence`),
and Appendix A.3 (`sec:bias_dependent`, `eq:CI_union`, `eq:L_zeta_b`) of `arXiv:2602.16310v1`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_16310

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

/-! ### Section 3.5 & Appendix A.4: Dependent Univariate Estimators -/

/-- The $2 \times 2$ covariance matrix of $(\hat\tau_0, \hat\tau_1)$ with standard deviations
$\sigma_0, \sigma_1$ and correlation $\rho$. -/
def bivariateCovMatrix (σ₀ σ₁ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![σ₀ ^ 2, ρ * σ₀ * σ₁], ![ρ * σ₀ * σ₁, σ₁ ^ 2]]

theorem bivariateCovMatrix_def (σ₀ σ₁ ρ : ℝ) :
    bivariateCovMatrix σ₀ σ₁ ρ =
      Matrix.of ![![σ₀ ^ 2, ρ * σ₀ * σ₁], ![ρ * σ₀ * σ₁, σ₁ ^ 2]] := by rfl

/-- The $2 \times 2$ covariance matrix is positive semidefinite whenever $|\rho| \le 1$. -/
theorem posSemidef_bivariateCovMatrix (σ₀ σ₁ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivariateCovMatrix σ₀ σ₁ ρ).PosSemidef := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |ρ| ≤ |1| by simpa using hρ)
      simpa using this
    linarith
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![σ₀, 0], ![ρ * σ₁, √(1 - ρ ^ 2) * σ₁]]
  have hfac : bivariateCovMatrix σ₀ σ₁ ρ = B * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Bᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [bivariateCovMatrix, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_apply, star_trivial,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, mul_one, mul_zero, zero_mul, add_zero]
    · ring
    · ring
    · ring
    · have hsq : √(1 - ρ ^ 2) * √(1 - ρ ^ 2) = 1 - ρ ^ 2 := Real.mul_self_sqrt h1ρ
      nlinarith [hsq]
  rw [hfac]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same B

/-- Correlated bivariate normal law of $(\hat\tau_0, \hat\tau_1)$ with mean $(\tau, \tau + \Delta)$,
standard deviations $(\sigma_0, \sigma_1)$, and correlation $\rho$ (Section `sec:dependent`). -/
noncomputable def correlatedBivariateLaw (τ Δ σ₀ σ₁ ρ : ℝ) : Measure (ℝ × ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 ![τ, τ + Δ]) (bivariateCovMatrix σ₀ σ₁ ρ)).map
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1))

theorem correlatedBivariateLaw_def (τ Δ σ₀ σ₁ ρ : ℝ) :
    correlatedBivariateLaw τ Δ σ₀ σ₁ ρ =
      (multivariateGaussian (WithLp.toLp 2 ![τ, τ + Δ]) (bivariateCovMatrix σ₀ σ₁ ρ)).map
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) := by rfl

/-- `correlatedBivariateLaw` is a probability measure. -/
instance isProbabilityMeasure_correlatedBivariateLaw (τ Δ σ₀ σ₁ ρ : ℝ) :
    IsProbabilityMeasure (correlatedBivariateLaw τ Δ σ₀ σ₁ ρ) := by
  constructor
  rw [correlatedBivariateLaw_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- Reparametrized biased estimator
$\hat\tau_1' = \frac{\hat\tau_1 - (\rho\sigma_1/\sigma_0)\hat\tau_0}{1 - \rho\sigma_1/\sigma_0}$
independent of $\hat\tau_0$ (Section `sec:dependent`, equation `eq:htau1_prime`). -/
noncomputable def depTransformedEst (σ₀ σ₁ ρ t₀ t₁ : ℝ) : ℝ :=
  (t₁ - (ρ * σ₁ / σ₀) * t₀) / (1 - ρ * σ₁ / σ₀)

theorem depTransformedEst_def (σ₀ σ₁ ρ t₀ t₁ : ℝ) :
    depTransformedEst σ₀ σ₁ ρ t₀ t₁ = (t₁ - (ρ * σ₁ / σ₀) * t₀) / (1 - ρ * σ₁ / σ₀) := by rfl

/-- Reduction of the correlated bivariate normal model to the independent bivariate normal model:
under `correlatedBivariateLaw τ Δ σ₀ σ₁ ρ`, the pair $(\hat\tau_0, \hat\tau_1')$ has law
`bivariateLaw τ (Δ / (1 - ρ * σ₁ / σ₀)) σ₀ (√(1 - ρ ^ 2) * σ₁ / |1 - ρ * σ₁ / σ₀|)`
(Section `sec:dependent`, equation `eq:htau1_prime`). -/
theorem hasLaw_depReparam {τ Δ σ₀ σ₁ ρ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hρ : |ρ| < 1) (hne : ρ * σ₁ ≠ σ₀) :
    HasLaw (fun p : ℝ × ℝ ↦ (p.1, depTransformedEst σ₀ σ₁ ρ p.1 p.2))
      (bivariateLaw τ (Δ / (1 - ρ * σ₁ / σ₀)) σ₀
        (√(1 - ρ ^ 2) * σ₁ / |1 - ρ * σ₁ / σ₀|))
      (correlatedBivariateLaw τ Δ σ₀ σ₁ ρ) := by
  set c : ℝ := 1 - ρ * σ₁ / σ₀
  have hc : c ≠ 0 := by
    intro h0
    apply hne
    have h1 : ρ * σ₁ / σ₀ = 1 := by linarith
    exact (div_eq_one_iff_eq h₀.ne').mp h1
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by
      have := sq_lt_sq.mpr (show |ρ| < |1| by simpa using hρ)
      simpa using this
    linarith
  set σ₁' : ℝ := √(1 - ρ ^ 2) * σ₁ / |c|
  set Δ' : ℝ := Δ / c
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (p.1, depTransformedEst σ₀ σ₁ ρ p.1 p.2)) := by
    unfold depTransformedEst; fun_prop
  refine ⟨hmeas.aemeasurable, ?_⟩
  unfold correlatedBivariateLaw
  rw [Measure.map_map hmeas (by fun_prop)]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-(ρ * σ₁ / σ₀) / c, 1 / c]]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![τ, τ + Δ]
  let m' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![τ, τ + Δ']
  let S : Matrix (Fin 2) (Fin 2) ℝ := bivariateCovMatrix σ₀ σ₁ ρ
  have hS : S.PosSemidef := posSemidef_bivariateCovMatrix σ₀ σ₁ hρ.le
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![σ₀, 0], ![0, σ₁']]
  have hcomp : ((fun p : ℝ × ℝ ↦ (p.1, depTransformedEst σ₀ σ₁ ρ p.1 p.2)) ∘
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘ (fun x ↦ A.toEuclideanLin x + 0) := by
    funext x
    ext
    · simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    · simp only [Function.comp_apply, depTransformedEst, add_zero, A, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change (x 1 - ρ * σ₁ / σ₀ * x 0) / c =
        -(ρ * σ₁ / σ₀) / c * x 0 + 1 / c * x 1
      ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_affine_multivariateGaussian m hS A 0]
  have hAm : A.toEuclideanLin m + 0 = m' := by
    ext i
    fin_cases i
    · simp [A, m, m', Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    · simp only [add_zero, A, m, m', Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.mk_one, WithLp.ofLp_toLp]
      change -(ρ * σ₁ / σ₀) / c * τ + 1 / c * (τ + Δ) = τ + Δ / c
      have hsc : σ₀ * c = σ₀ - ρ * σ₁ := by dsimp only [c]; field_simp
      field_simp
      linear_combination -τ * hsc
  have hASA : A * S * Aᵀ = D * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Dᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, S, D, bivariateCovMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, one_div, mul_one, mul_zero, zero_mul, add_zero,
        zero_add]
    · ring
    · field_simp; ring
    · field_simp; ring
    · have hsq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
      have habs : |c| ^ 2 = c ^ 2 := sq_abs c
      have h1 : σ₀ ^ 2 * (ρ * σ₁ / σ₀) ^ 2 - 2 * (ρ * σ₀ * σ₁) * (ρ * σ₁ / σ₀) + σ₁ ^ 2 =
          (1 - ρ ^ 2) * σ₁ ^ 2 := by
        field_simp; ring
      have hLHS : (-(ρ * σ₁ / σ₀) / c * σ₀ ^ 2 + c⁻¹ * (ρ * σ₀ * σ₁)) * (-(ρ * σ₁ / σ₀) / c) +
            (-(ρ * σ₁ / σ₀) / c * (ρ * σ₀ * σ₁) + c⁻¹ * σ₁ ^ 2) * c⁻¹ =
          (σ₀ ^ 2 * (ρ * σ₁ / σ₀) ^ 2 - 2 * (ρ * σ₀ * σ₁) * (ρ * σ₁ / σ₀) + σ₁ ^ 2) / c ^ 2 := by
        field_simp; ring
      rw [hLHS, h1]
      dsimp only [σ₁']
      rw [← sq, div_pow, mul_pow, hsq, habs]
  rw [hAm, hASA]
  have hD := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)) D m'
  simp only [map_zero, zero_add] at hD
  rw [← hD, Measure.map_map (by fun_prop) (by fun_prop)]
  have hstd : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
    have h0 : (fun i : Fin 2 ↦ (gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) 1 : Measure ℝ)) =
        fun _ : Fin 2 ↦ gaussianReal 0 1 := by funext i; simp
    rw [h0]
    exact (MeasureTheory.measurePreserving_piFinTwo
      (fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ))).map_eq
  let Φ : ℝ × ℝ → ℝ × ℝ := Prod.map (fun z₀ ↦ τ + σ₀ * z₀) (fun z₁ ↦ τ + Δ' + σ₁' * z₁)
  have hcompD : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘
      fun x ↦ D.toEuclideanLin x + m') =
      Φ ∘ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) := by
    funext x
    ext
    · simp only [Function.comp_apply, Φ, Prod.map_apply, D, m', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply]
      ring
    · simp only [Function.comp_apply, Φ, Prod.map_apply, D, m', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply]
      ring
  rw [hcompD, ← Measure.map_map (by unfold Φ; fun_prop) (by fun_prop), hstd]
  dsimp only [Φ]
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), bivariateLaw_def]
  congr 1
  · rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]; rfl
  · rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]; rfl

/-- Back-transformation of a valid confidence interval from the independent transformed problem to
the original correlated bivariate normal problem (Section `sec:dependent`, Appendix
`sec:dependence`). -/
theorem isValidCI_depBackTransform {τ σ₀ σ₁ ρ b ζ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hρ : |ρ| < 1) (hne : ρ * σ₁ ≠ σ₀)
    {est' : ℝ → ℝ → ℝ} {I' : ℝ → ℝ → ℝ → ℝ → Set ℝ}
    (hvalid : IsValidCI τ σ₀ (√(1 - ρ ^ 2) * σ₁ / |1 - ρ * σ₁ / σ₀|)
      (b / |1 - ρ * σ₁ / σ₀|) ζ est' I') :
    1 - ζ ≤ sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
      p = (correlatedBivariateLaw τ Δ σ₀ σ₁ ρ).real
        {x : ℝ × ℝ | est' x.1 (depTransformedEst σ₀ σ₁ ρ x.1 x.2) - τ ∈
          I' (b / |1 - ρ * σ₁ / σ₀|) ζ x.1 (depTransformedEst σ₀ σ₁ ρ x.1 x.2)}} := by
  set c : ℝ := 1 - ρ * σ₁ / σ₀
  have hc : c ≠ 0 := by
    intro h0; apply hne
    have h1 : ρ * σ₁ / σ₀ = 1 := by linarith
    exact (div_eq_one_iff_eq h₀.ne').mp h1
  have habs_pos : 0 < |c| := abs_pos.mpr hc
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1, depTransformedEst σ₀ σ₁ ρ p.1 p.2)
      invFun := fun q ↦ (q.1, c * q.2 + (ρ * σ₁ / σ₀) * q.1)
      left_inv := fun ⟨t₀, t₁⟩ ↦ by
        ext
        · rfl
        · dsimp only [depTransformedEst, c]; field_simp; ring
      right_inv := fun ⟨t₀, t₁'⟩ ↦ by
        ext
        · rfl
        · dsimp only [depTransformedEst, c]; field_simp; ring
      measurable_toFun := by
        change Measurable (fun p : ℝ × ℝ ↦ (p.1, depTransformedEst σ₀ σ₁ ρ p.1 p.2))
        unfold depTransformedEst; fun_prop
      measurable_invFun := by
        change Measurable (fun q : ℝ × ℝ ↦ (q.1, c * q.2 + (ρ * σ₁ / σ₀) * q.1))
        fun_prop }
  have hset_eq :
      {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
        p = (correlatedBivariateLaw τ Δ σ₀ σ₁ ρ).real
          {x : ℝ × ℝ | est' x.1 (depTransformedEst σ₀ σ₁ ρ x.1 x.2) - τ ∈
            I' (b / |c|) ζ x.1 (depTransformedEst σ₀ σ₁ ρ x.1 x.2)}} =
      {p : ℝ | ∃ Δ' : ℝ, |Δ' / σ₀| ≤ b / |c| ∧
        p = (bivariateLaw τ Δ' σ₀ (√(1 - ρ ^ 2) * σ₁ / |c|)).real
          {y : ℝ × ℝ | est' y.1 y.2 - τ ∈ I' (b / |c|) ζ y.1 y.2}} := by
    set E : Set (ℝ × ℝ) := {y : ℝ × ℝ | est' y.1 y.2 - τ ∈ I' (b / |c|) ζ y.1 y.2}
    have hprob : ∀ Δ : ℝ,
        (correlatedBivariateLaw τ Δ σ₀ σ₁ ρ).real (e ⁻¹' E) =
          (bivariateLaw τ (Δ / c) σ₀ (√(1 - ρ ^ 2) * σ₁ / |c|)).real E := by
      intro Δ
      have hmap : (correlatedBivariateLaw τ Δ σ₀ σ₁ ρ).map e =
          bivariateLaw τ (Δ / c) σ₀ (√(1 - ρ ^ 2) * σ₁ / |c|) :=
        (hasLaw_depReparam (τ := τ) (Δ := Δ) h₀ h₁ hρ hne).map_eq
      rw [← hmap, measureReal_def, measureReal_def, e.map_apply E]
    ext p
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨Δ, hΔ, rfl⟩
      refine ⟨Δ / c, ?_, hprob Δ⟩
      rw [div_right_comm, abs_div]
      exact div_le_div_of_nonneg_right hΔ habs_pos.le
    · rintro ⟨Δ', hΔ', rfl⟩
      refine ⟨Δ' * c, ?_, ?_⟩
      · have : |Δ' * c / σ₀| = |Δ' / σ₀| * |c| := by
          rw [mul_div_right_comm, abs_mul]
        rw [this]
        exact (le_div_iff₀ habs_pos).mp hΔ'
      · have := hprob (Δ' * c)
        rw [mul_div_cancel_right₀ Δ' hc] at this
        exact this.symm
  rw [hset_eq]
  exact hvalid

/-- Back-transformation of the b-value under the dependent-case reparametrization:
$b^* = |1 - \rho \sigma_1 / \sigma_0| \cdot b^{*'}$ (Section `sec:dependent`, Appendix
`sec:dependence`). -/
theorem bValue_depBackTransform {σ₀ σ₁ ρ ζ t₀ t₁ : ℝ} (h₀ : 0 < σ₀) (hne : ρ * σ₁ ≠ σ₀)
    (est' : ℝ → ℝ → ℝ) (I' : ℝ → ℝ → ℝ → ℝ → Set ℝ) :
    bValue ζ (fun a b ↦ est' a (depTransformedEst σ₀ σ₁ ρ a b))
      (fun b z a c ↦ I' (b / |1 - ρ * σ₁ / σ₀|) z a (depTransformedEst σ₀ σ₁ ρ a c)) t₀ t₁ =
      ENNReal.ofReal |1 - ρ * σ₁ / σ₀| *
        bValue ζ est' I' t₀ (depTransformedEst σ₀ σ₁ ρ t₀ t₁) := by
  set c : ℝ := 1 - ρ * σ₁ / σ₀
  have hc : c ≠ 0 := by
    intro h0; apply hne
    have h1 : ρ * σ₁ / σ₀ = 1 := by linarith
    exact (div_eq_one_iff_eq h₀.ne').mp h1
  have habs_pos : 0 < |c| := abs_pos.mpr hc
  set t₁' := depTransformedEst σ₀ σ₁ ρ t₀ t₁
  set a : ℝ≥0∞ := ENNReal.ofReal |c|
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr habs_pos).ne'
  have haTop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  set S : Set ℝ≥0∞ :=
    {b : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ b = ENNReal.ofReal r ∧ est' t₀ t₁' ∈ I' (r / |c|) ζ t₀ t₁'}
  set S' : Set ℝ≥0∞ :=
    {b' : ℝ≥0∞ | ∃ r' : ℝ, 0 ≤ r' ∧ b' = ENNReal.ofReal r' ∧ est' t₀ t₁' ∈ I' r' ζ t₀ t₁'}
  have hS_eq : S = (fun b' ↦ a * b') '' S' := by
    ext x
    simp only [S, S', mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨r, hr, rfl, hmem⟩
      refine ⟨ENNReal.ofReal (r / |c|), ⟨r / |c|, div_nonneg hr habs_pos.le, rfl, hmem⟩, ?_⟩
      dsimp only [a]
      rw [← ENNReal.ofReal_mul habs_pos.le, mul_div_cancel₀ r habs_pos.ne']
    · rintro ⟨_, ⟨r', hr', rfl, hmem⟩, rfl⟩
      refine ⟨|c| * r', mul_nonneg habs_pos.le hr', ?_, ?_⟩
      · exact (ENNReal.ofReal_mul habs_pos.le).symm
      · rw [mul_div_cancel_left₀ r' habs_pos.ne']; exact hmem
  change sInf S = a * sInf S'
  rw [hS_eq, le_antisymm_iff]
  constructor
  · by_cases hne' : S'.Nonempty
    · rw [mul_comm, ← ENNReal.div_le_iff ha0 haTop]
      rw [le_sInf_iff]
      intro b' hb'
      rw [ENNReal.div_le_iff ha0 haTop, mul_comm]
      exact sInf_le ⟨b', hb', rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne', image_empty, _root_.sInf_empty,
        ENNReal.mul_top ha0]
  · rw [le_sInf_iff]
    rintro _ ⟨b', hb', rfl⟩
    dsimp only
    gcongr
    exact sInf_le hb'

/-! ### Appendix A.3: Comparison with Bias-Dependent Point Estimators (`sec:bias_dependent`) -/

/-- Subtracting the naive bias estimate $\hat\Delta = \hat\tau_1 - \hat\tau_0$ scaled by
$\frac{\gamma}{1 + \gamma}$ collapses the precision-weighted estimator back to $\hat\tau_0$
(Appendix `sec:bias_dependent`). -/
theorem pwEstimator_sub_estimated_bias (t₀ t₁ σ₀ σ₁ : ℝ) :
    pwEstimator t₀ t₁ σ₀ σ₁ - varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * (t₁ - t₀) = t₀ := by
  rw [pwEstimator_def]
  ring

/-- Union of symmetric bias-corrected intervals over $|\Delta| \le b$ is contained in the enlarged
symmetric interval of half-length $M + L_\zeta$ whenever $|g(\Delta)| \le M$ on $|\Delta| \le b$
(Appendix `sec:bias_dependent`, equation `eq:CI_union`). -/
theorem iUnion_biasCorrected_interval_subset {g : ℝ → ℝ} {t b M Lζ : ℝ}
    (hbound : ∀ Δ : ℝ, |Δ| ≤ b → |g Δ| ≤ M) :
    (⋃ Δ ∈ {Δ : ℝ | |Δ| ≤ b}, Icc ((t - g Δ) - Lζ) ((t - g Δ) + Lζ)) ⊆
      Icc (t - (M + Lζ)) (t + (M + Lζ)) := by
  intro x hx
  simp only [mem_iUnion, mem_ofPred_eq, mem_Icc] at hx ⊢
  rcases hx with ⟨Δ, hΔ, hx1, hx2⟩
  have hg := abs_le.mp (hbound Δ hΔ)
  constructor <;> linarith

/-- For linear bias $g(\Delta) = c \Delta$ with $c \ge 0$ and $b \ge 0$, the union of symmetric
bias-corrected intervals over $|\Delta| \le b$ equals $[t - (c b + L_\zeta), t + (c b + L_\zeta)]$
(Appendix `sec:bias_dependent`, equation `eq:CI_union`). -/
theorem iUnion_biasCorrected_interval_eq_linear {t b c Lζ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hLζ : 0 ≤ Lζ) :
    (⋃ Δ ∈ {Δ : ℝ | |Δ| ≤ b}, Icc ((t - c * Δ) - Lζ) ((t - c * Δ) + Lζ)) =
      Icc (t - (c * b + Lζ)) (t + (c * b + Lζ)) := by
  refine Subset.antisymm (iUnion_biasCorrected_interval_subset fun Δ hΔ ↦ ?_) ?_
  · rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hΔ hc
  · intro x ⟨hx1, hx2⟩
    simp only [mem_iUnion, mem_ofPred_eq, mem_Icc]
    by_cases hcb : c * b = 0
    · refine ⟨0, by simp [hb], by linarith, by linarith⟩
    · have hc_pos : 0 < c := by
        rcases hc.eq_or_lt with rfl | hpos
        · exfalso; exact hcb (zero_mul b)
        · exact hpos
      let Δ := max (-b) (min b ((t - x) / c))
      refine ⟨Δ, ?_, ?_, ?_⟩
      · rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      · rcases le_total ((t - x) / c) b with h1 | h1
        · rcases le_total (-b) ((t - x) / c) with h2 | h2
          · have hΔ : Δ = (t - x) / c := by
              dsimp only [Δ]; rw [min_eq_right h1, max_eq_right h2]
            rw [hΔ, mul_div_cancel₀ _ hc_pos.ne']; linarith
          · have hΔ : Δ = -b := by
              dsimp only [Δ]; rw [min_eq_right h1, max_eq_left h2]
            rw [hΔ]; have : t - x ≤ c * (-b) := (div_le_iff₀' hc_pos).mp h2; linarith
        · have hΔ : Δ = b := by
            dsimp only [Δ]; rw [min_eq_left h1, max_eq_right (by linarith)]
          rw [hΔ]; linarith
      · rcases le_total ((t - x) / c) b with h1 | h1
        · rcases le_total (-b) ((t - x) / c) with h2 | h2
          · have hΔ : Δ = (t - x) / c := by
              dsimp only [Δ]; rw [min_eq_right h1, max_eq_right h2]
            rw [hΔ, mul_div_cancel₀ _ hc_pos.ne']; linarith
          · have hΔ : Δ = -b := by
              dsimp only [Δ]; rw [min_eq_right h1, max_eq_left h2]
            rw [hΔ]; linarith
        · have hΔ : Δ = b := by
            dsimp only [Δ]; rw [min_eq_left h1, max_eq_right (by linarith)]
          rw [hΔ]; have : c * b ≤ t - x := (le_div_iff₀' hc_pos).mp h1; linarith

/-- Coverage monotonicity for the union-of-intervals construction: if $|\hat\tau - g(\Delta) - \tau|
\le L_\zeta$ has probability $\ge 1 - \zeta$ and $|g(\Delta)| \le M$ for all $|\Delta| \le b$,
then $|\hat\tau - \tau| \le M + L_\zeta$ has probability $\ge 1 - \zeta$
(Appendix `sec:bias_dependent`). -/
theorem union_ci_coverage_ge {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    [∀ Δ, IsProbabilityMeasure (P Δ)] {τhat : Ω → ℝ} {g : ℝ → ℝ} {τ b Lζ M ζ : ℝ}
    (hcov : ∀ Δ : ℝ, |Δ| ≤ b → 1 - ζ ≤ (P Δ).real {ω | |τhat ω - g Δ - τ| ≤ Lζ})
    (hbound : ∀ Δ : ℝ, |Δ| ≤ b → |g Δ| ≤ M)
    {Δ : ℝ} (hΔ : |Δ| ≤ b) :
    1 - ζ ≤ (P Δ).real {ω | |τhat ω - τ| ≤ M + Lζ} := by
  have hsub : {ω | |τhat ω - g Δ - τ| ≤ Lζ} ⊆ {ω | |τhat ω - τ| ≤ M + Lζ} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have htri : |τhat ω - τ| ≤ |τhat ω - g Δ - τ| + |g Δ| := by
      have : τhat ω - τ = (τhat ω - g Δ - τ) + g Δ := by ring
      rw [this]; exact abs_add_le _ _
    linarith [hbound Δ hΔ]
  exact (hcov Δ hΔ).trans (measureReal_mono hsub)

/-- Conservativeness of the union-of-intervals approach relative to critical-value calibration
(Appendix `sec:bias_dependent`, equation `eq:L_zeta_b`):
$\hat{L}_\zeta(b) \le M + \hat{L}_\zeta$. -/
theorem union_ci_conservative_general {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    [∀ Δ, IsProbabilityMeasure (P Δ)] {τhat : Ω → ℝ} {g : ℝ → ℝ} {τ b Lζ M ζ : ℝ}
    (hLζ : 0 ≤ Lζ) (hM : 0 ≤ M)
    (hcov : ∀ Δ : ℝ, |Δ| ≤ b → 1 - ζ ≤ (P Δ).real {ω | |τhat ω - g Δ - τ| ≤ Lζ})
    (hbound : ∀ Δ : ℝ, |Δ| ≤ b → |g Δ| ≤ M) :
    sInf {L : ℝ | 0 ≤ L ∧ ∀ Δ : ℝ, |Δ| ≤ b → 1 - ζ ≤ (P Δ).real {ω | |τhat ω - τ| ≤ L}} ≤
      M + Lζ :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩
    ⟨add_nonneg hM hLζ, fun _ hΔ ↦ union_ci_coverage_ge hcov hbound hΔ⟩

/-- For the precision-weighted estimator, critical-value calibration never exceeds the union-of-CI
half-length $\frac{\gamma}{\sqrt{1+\gamma}} b + c_{\zeta/2}$ (Appendix `sec:bias_dependent`). -/
theorem pwHalfLength_le_union {b ζ γ : ℝ} (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hγ : 0 < γ) :
    pwHalfLength b ζ γ ≤ γ / √(1 + γ) * b + stdNormalUpperQuantile (ζ / 2) := by
  set m : ℝ := γ / √(1 + γ) * b
  set c : ℝ := stdNormalUpperQuantile (ζ / 2)
  have hm : 0 ≤ m := by positivity
  have hcdf_c : stdNormalCdf c = 1 - ζ / 2 :=
    stdNormalCdf_upperQuantile (by linarith) (by linarith)
  have hcdf_neg_c : stdNormalCdf (-c) = ζ / 2 := by
    rw [stdNormalCdf_neg, hcdf_c]; ring
  have hle : stdNormalCdf (-(m + c) - m) ≤ stdNormalCdf (-c) :=
    strictMono_stdNormalCdf.monotone (by linarith)
  have hprob : 1 - ζ ≤ foldedNormalProb (m + c) m := by
    rw [foldedNormalProb_def]
    have h1 : m + c - m = c := by ring
    rw [h1, hcdf_c]
    linarith
  rw [← foldedNormalProb_pwHalfLength (b := b) (γ := γ) hζ0 hζ1] at hprob
  exact (strictMono_foldedNormalProb_left m).le_iff_le.mp hprob

/-- For any positive bias bound $b > 0$, the precision-weighted critical value is strictly smaller
than the union-of-CI half-length $\frac{\gamma}{\sqrt{1+\gamma}} b + c_{\zeta/2}$
(Appendix `sec:bias_dependent`). -/
theorem pwHalfLength_lt_union {b ζ γ : ℝ} (hb : 0 < b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hγ : 0 < γ) :
    pwHalfLength b ζ γ < γ / √(1 + γ) * b + stdNormalUpperQuantile (ζ / 2) := by
  set m : ℝ := γ / √(1 + γ) * b
  set c : ℝ := stdNormalUpperQuantile (ζ / 2)
  have hm : 0 < m := by positivity
  have hcdf_c : stdNormalCdf c = 1 - ζ / 2 :=
    stdNormalCdf_upperQuantile (by linarith) (by linarith)
  have hcdf_neg_c : stdNormalCdf (-c) = ζ / 2 := by
    rw [stdNormalCdf_neg, hcdf_c]; ring
  have hlt : stdNormalCdf (-(m + c) - m) < stdNormalCdf (-c) :=
    strictMono_stdNormalCdf (by linarith)
  have hprob : 1 - ζ < foldedNormalProb (m + c) m := by
    rw [foldedNormalProb_def]
    have h1 : m + c - m = c := by ring
    rw [h1, hcdf_c]
    linarith
  rw [← foldedNormalProb_pwHalfLength (b := b) (γ := γ) hζ0 hζ1] at hprob
  exact (strictMono_foldedNormalProb_left m).lt_iff_lt.mp hprob

/-- Equality between the precision-weighted critical value and the union-of-CI half-length holds if
and only if $b = 0$ (Appendix `sec:bias_dependent`). -/
theorem pwHalfLength_eq_union_iff {b ζ γ : ℝ} (hb : 0 ≤ b) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hγ : 0 < γ) :
    pwHalfLength b ζ γ = γ / √(1 + γ) * b + stdNormalUpperQuantile (ζ / 2) ↔ b = 0 := by
  constructor
  · intro heq
    rcases hb.eq_or_lt with rfl | hbpos
    · rfl
    · exact absurd heq (pwHalfLength_lt_union hbpos hζ0 hζ1 hγ).ne
  · rintro rfl
    rw [mul_zero, zero_add, pwHalfLength_zero hζ0 hζ1]

end Papers.arxiv_2602_16310
