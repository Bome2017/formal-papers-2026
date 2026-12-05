module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_08089.Defs
public import Papers.arxiv_2608_08089.GaussianShift

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Asymptotic Tools for Antithetic Cross-Validation Variance

Reusable variance, integrability, and Gaussian-shift weak-differentiability lemmas supporting the
small-`α` asymptotic variance analysis of randomized cross-validation estimators:

1. **Inflated-Gaussian `MemLp` monotonicity & common moment parameters**: variance-inflation
   monotonicity `memLp_of_memLp_inflated_le`, conversion between moment bounds and `MemLp`,
   common inflation radius `exists_common_alpha0_of_isPiecewiseSmoothComponents`, and uniform `L⁴`
   control for `piecewiseSmoothEstimator`.
2. **Weak differentiability along Gaussian shifts**: coordinatewise fundamental theorem of
   calculus `weakDiff_gaussian_shift_ae_eq`, quadratic-form inner-product representation
   `weakDiff_inner_gaussian_shift_ae_eq`, `IntervalIntegrable` guarantees for the quadratic form
   and squared Frobenius norm, and squared-norm shift bound
   `weakDiff_norm_sq_gaussian_shift_ae_le`.
3. **Conditional variance bounds and `T_α` calculations**: conditional variance domination,
   triangle and reverse triangle inequalities via conditional Cauchy–Schwarz, `L¹` stability of
   conditional variance, invariance under `Y`-measurable additive shifts, and the exact
   conditional variance of `(2 / √α) * ⟪omegaBar ω, F ∘ Y⟫`.

## Main declarations

- `memLp_of_memLp_inflated_le`, `exists_common_alpha0_of_isPiecewiseSmoothComponents`,
  `memLp_four_piecewiseSmoothEstimator`, `memLp_four_piecewiseSmoothEstimator_shift`.
- `weakDiff_gaussian_shift_ae_eq`, `intervalIntegrable_quadForm_of_weakDiff`,
  `weakDiff_inner_gaussian_shift_ae_eq`, `intervalIntegrable_frobeniusSq_of_weakDiff`,
  `weakDiff_norm_sq_gaussian_shift_ae_le`.
- `integral_condVarGiven_le_integral_sq`, `condVarGiven_add_ae_le`,
  `integral_condVarGiven_add_le`, `abs_integral_condCovGiven_le`,
  `le_integral_condVarGiven_add`, `condVarGiven_add_stronglyMeasurable_left`,
  `integral_abs_condVarGiven_sub_le`, `memLp_inner_omegaBar`,
  `condExp_inner_omegaBar_ae_eq_zero`, `integral_condVarGiven_inner_omegaBar`.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Appendix A.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2608_08089

/-! ### 1. Inflated-Gaussian `MemLp` Monotonicity and Common Moment Parameters -/

section InflatedMemLp

private lemma smul_one_inv {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma multivariateGaussianPDFReal_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c)
    (m x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal m (c • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      (2 * π * c) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / (2 * c)) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
  have hdet : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).det = c ^ n := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hdet_rpow :
      (c • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) = c ^ (-(n : ℝ) / 2) := by
    rw [hdet, ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le]
    congr 1
    ring
  have hinv_inner :
      ⟪x - m, ((c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin (x - m)⟫_ℝ =
        c⁻¹ * ‖x - m‖ ^ 2 := by
    rw [smul_one_inv hc.ne', map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
      LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
  dsimp only
  rw [hdet_rpow, hinv_inner, ← Real.mul_rpow (by positivity) hc.le]
  congr 2
  field_simp [hc.ne']

/-- Variance-inflation monotonicity for `MemLp` under isotropic multivariate Gaussians:
if `h ∈ L^p(N(μ, (1 + η₂) σ² Iₙ))` with `0 ≤ η₁ ≤ η₂` and `0 < σ`, then
`h ∈ L^p(N(μ, (1 + η₁) σ² Iₙ))`. -/
theorem memLp_of_memLp_inflated_le
    {n : ℕ} {σ η₁ η₂ : ℝ} (hσ : 0 < σ) (hη₁ : 0 ≤ η₁) (hη : η₁ ≤ η₂)
    {μ : EuclideanSpace ℝ (Fin n)} {F : Type*} [NormedAddCommGroup F]
    {h : EuclideanSpace ℝ (Fin n) → F} {p : ℝ≥0∞}
    (hh : MemLp h p (multivariateGaussian μ (((1 + η₂) * σ ^ 2) • 1))) :
    MemLp h p (multivariateGaussian μ (((1 + η₁) * σ ^ 2) • 1)) := by
  have h1η₁ : 0 < 1 + η₁ := by linarith
  have h1η₂ : 0 < 1 + η₂ := by linarith
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hc₁ : 0 < (1 + η₁) * σ ^ 2 := mul_pos h1η₁ hσ2
  have hc₂ : 0 < (1 + η₂) * σ ^ 2 := mul_pos h1η₂ hσ2
  let S₁ : Matrix (Fin n) (Fin n) ℝ := ((1 + η₁) * σ ^ 2) • 1
  let S₂ : Matrix (Fin n) (Fin n) ℝ := ((1 + η₂) * σ ^ 2) • 1
  have hS₁ : S₁.PosDef := posDef_smul_one hc₁
  have hS₂ : S₂.PosDef := posDef_smul_one hc₂
  let c : ℝ := ((1 + η₂) / (1 + η₁)) ^ ((n : ℝ) / 2)
  have hc_nn : 0 ≤ c := by positivity
  have hpref :
      (2 * π * ((1 + η₁) * σ ^ 2)) ^ (-(n : ℝ) / 2) =
        c * (2 * π * ((1 + η₂) * σ ^ 2)) ^ (-(n : ℝ) / 2) := by
    calc (2 * π * ((1 + η₁) * σ ^ 2)) ^ (-(n : ℝ) / 2)
        = c * ((1 + η₂) / (1 + η₁)) ^ (-(n : ℝ) / 2) *
            (2 * π * ((1 + η₁) * σ ^ 2)) ^ (-(n : ℝ) / 2) := by
          rw [← Real.rpow_add (by positivity),
            show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      _ = c * (((1 + η₂) / (1 + η₁)) ^ (-(n : ℝ) / 2) *
            (2 * π * ((1 + η₁) * σ ^ 2)) ^ (-(n : ℝ) / 2)) := mul_assoc _ _ _
      _ = c * (2 * π * ((1 + η₂) * σ ^ 2)) ^ (-(n : ℝ) / 2) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 2
          field_simp [h1η₁.ne']
  have hle : multivariateGaussian μ S₁ ≤ ENNReal.ofReal c • multivariateGaussian μ S₂ := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₁ μ,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS₂ μ, Measure.le_iff]
    intro s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
      ← lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF μ S₂)]
    refine setLIntegral_mono' hs fun x _ ↦ ?_
    simp only [TauCeti.Probability.multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul hc_nn]
    apply ENNReal.ofReal_le_ofReal
    rw [multivariateGaussianPDFReal_smul_one hc₁, multivariateGaussianPDFReal_smul_one hc₂]
    have hexp :
        Real.exp (-‖x - μ‖ ^ 2 / (2 * ((1 + η₁) * σ ^ 2))) ≤
          Real.exp (-‖x - μ‖ ^ 2 / (2 * ((1 + η₂) * σ ^ 2))) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by nlinarith [hσ2, hη])
    calc (2 * π * ((1 + η₁) * σ ^ 2)) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖x - μ‖ ^ 2 / (2 * ((1 + η₁) * σ ^ 2)))
        = c * (2 * π * ((1 + η₂) * σ ^ 2)) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖x - μ‖ ^ 2 / (2 * ((1 + η₁) * σ ^ 2))) := by rw [hpref]
      _ ≤ c * ((2 * π * ((1 + η₂) * σ ^ 2)) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖x - μ‖ ^ 2 / (2 * ((1 + η₂) * σ ^ 2)))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hc_nn
  exact (hh.smul_measure ENNReal.ofReal_ne_top).mono_measure hle

/-- An a.e. strongly measurable function with integrable `‖f‖⁴` lies in `L⁴(μ)`. -/
theorem memLp_four_of_integrable_norm_pow_four
    {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    {f : α → F} (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ ‖f x‖ ^ 4) μ) :
    MemLp f 4 μ := by
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ∂μ < ⊤ := by
    have heq : (fun x ↦ ‖f x‖ₑ ^ (4 : ℝ)) = fun x ↦ ENNReal.ofReal (‖f x‖ ^ 4) := by
      ext x
      rw [← ofReal_norm, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (norm_nonneg (f x))]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ pow_nonneg (norm_nonneg (f x)) 4)]
    exact ENNReal.ofReal_lt_top
  have hp : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp htop hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

/-- An weakly differentiable function `g` with inflated moments lies in `L⁴` under some inflated
Gaussian `N(μ, (1 + α₀) σ² Iₙ)` (`α₀ > 0`), with integrable `frobeniusSq (Dg ·)`. -/
theorem IsWeaklyDiffWithMoments.memLp_four_inflated
    {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      MemLp g 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) ∧
      Integrable (fun y ↦ frobeniusSq (Dg y))
        (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) := by
  obtain ⟨α₀, hα₀, hg4, hDg2⟩ := hg.exists_inflated_moments
  refine ⟨α₀, hα₀,
    memLp_four_of_integrable_norm_pow_four hg.measurable_val.aestronglyMeasurable hg4, ?_⟩
  simpa only [frobeniusSq_def] using hDg2

/-- Under `IsWeaklyDiffWithMoments` and `HasLaw Y (N(μ, σ² Iₙ)) P`, `g ∘ Y ∈ L⁴(P)`. -/
theorem IsWeaklyDiffWithMoments.memLp_four_comp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    MemLp (g ∘ Y) 4 P := by
  obtain ⟨α₀, hα₀, hg4, _⟩ := hg.memLp_four_inflated
  exact hY.memLp_comp (memLp_of_memLp_inflated hσ hα₀ hg4)

/-- Under `IsWeaklyDiffWithMoments` and `HasLaw Y (N(μ, σ² Iₙ)) P`, `g ∘ Y ∈ L²(P)`. -/
theorem IsWeaklyDiffWithMoments.memLp_two_comp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    MemLp (g ∘ Y) 2 P :=
  have := hY.isProbabilityMeasure
  (hg.memLp_four_comp hσ hY).mono_exponent (by norm_num)

/-- Common variance-inflation radius `α₀ > 0` under which `f₀`, `Df₀`, and every `a l`, `Da l`
have finite inflated moments under `N(μ, (1 + α₀) σ² Iₙ)`. -/
theorem exists_common_alpha0_of_isPiecewiseSmoothComponents {n m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      MemLp f₀ 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) ∧
      Integrable (fun y ↦ frobeniusSq (Df₀ y))
        (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) ∧
      (∀ l : Fin m,
        MemLp (a l) 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) ∧
        Integrable (fun y ↦ frobeniusSq (Da l y))
          (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1))) := by
  choose αf hαf hf4 hDf2 using hc.f₀_weakDiff.memLp_four_inflated
  choose αa hαa ha4 hDa2 using fun l : Fin m ↦ (hc.a_weakDiff l).memLp_four_inflated
  let S : Finset ℝ := insert αf (Finset.univ.image αa)
  have hSne : S.Nonempty := ⟨αf, Finset.mem_insert_self _ _⟩
  let α₀ : ℝ := S.min' hSne
  have hα₀_pos : 0 < α₀ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_im
    · exact hαf
    · rcases Finset.mem_image.mp hx_im with ⟨l, _, rfl⟩
      exact hαa l
  have hα₀_le_f : α₀ ≤ αf := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hα₀_le_a (l : Fin m) : α₀ ≤ αa l :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hDf_int : Integrable (fun y ↦ frobeniusSq (Df₀ y))
      (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) := by
    have hmem1 : MemLp (fun y ↦ frobeniusSq (Df₀ y)) 1
        (multivariateGaussian μ (((1 + αf) * σ ^ 2) • 1)) :=
      (memLp_one_iff_integrable).2 hDf2
    exact (memLp_one_iff_integrable).1
      (memLp_of_memLp_inflated_le hσ hα₀_pos.le hα₀_le_f hmem1)
  have hDa_int (l : Fin m) : Integrable (fun y ↦ frobeniusSq (Da l y))
      (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) := by
    have hmem1 : MemLp (fun y ↦ frobeniusSq (Da l y)) 1
        (multivariateGaussian μ (((1 + αa l) * σ ^ 2) • 1)) :=
      (memLp_one_iff_integrable).2 (hDa2 l)
    exact (memLp_one_iff_integrable).1
      (memLp_of_memLp_inflated_le hσ hα₀_pos.le (hα₀_le_a l) hmem1)
  refine ⟨α₀, hα₀_pos, memLp_of_memLp_inflated_le hσ hα₀_pos.le hα₀_le_f hf4, hDf_int, fun l ↦
    ⟨memLp_of_memLp_inflated_le hσ hα₀_pos.le (hα₀_le_a l) (ha4 l), hDa_int l⟩⟩

section MatrixFrobenius

open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, `frobeniusSq A = ‖A‖ ^ 2`. -/
theorem frobeniusSq_eq_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq A = ‖A‖ ^ 2 := by
  have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast ‖A‖ 2, Matrix.frobenius_norm_def, ← Real.rpow_mul hsum_nn,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, frobeniusSq_def]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma aestronglyMeasurable_matrix_of_measurable {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {m n : ℕ} {D : α → Matrix (Fin m) (Fin n) ℝ} (hD : Measurable D) :
    AEStronglyMeasurable D ν := by
  have hD' : Measurable (fun y i j ↦ D y i j) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hD)
  exact (continuous_id : Continuous (Matrix.of : (Fin m → Fin n → ℝ) →
    Matrix (Fin m) (Fin n) ℝ)).comp_aestronglyMeasurable hD'.aestronglyMeasurable

/-- An a.e. strongly measurable matrix-valued function with integrable `frobeniusSq` lies in
`L²(ν)` under `Matrix.Norms.Frobenius`. -/
theorem memLp_two_matrix_of_integrable_frobeniusSq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {m n : ℕ} {D : α → Matrix (Fin m) (Fin n) ℝ}
    (hD : AEStronglyMeasurable D ν) (hint : Integrable (fun y ↦ frobeniusSq (D y)) ν) :
    MemLp D 2 ν := by
  have hfin : ∫⁻ y, ‖D y‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
    have heq : (fun y ↦ ‖D y‖ₑ ^ (2 : ℝ)) = fun y ↦ ENNReal.ofReal (frobeniusSq (D y)) := by
      ext y
      rw [← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (norm_nonneg (D y)), frobeniusSq_eq_norm_sq]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y ↦ frobeniusSq_nonneg (D y))]
    exact ENNReal.ofReal_lt_top
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hD]
  simp only [ENNReal.toReal_ofNat, one_div]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

/-- Matrix-Frobenius `MemLp` form of `IsWeaklyDiffWithMoments.exists_inflated_moments`. -/
theorem IsWeaklyDiffWithMoments.exists_inflated_memLp
    {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      MemLp g 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) ∧
      MemLp Dg 2 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) := by
  obtain ⟨α₀, hα₀, hg4, hDg2⟩ := hg.memLp_four_inflated
  exact ⟨α₀, hα₀, hg4, memLp_two_matrix_of_integrable_frobeniusSq
    (aestronglyMeasurable_matrix_of_measurable hg.measurable_deriv) hDg2⟩

/-- Matrix-Frobenius `MemLp` form of `exists_common_alpha0_of_isPiecewiseSmoothComponents`. -/
theorem exists_common_alpha0_memLp_of_isPiecewiseSmoothComponents {n m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      MemLp f₀ 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) ∧
      MemLp Df₀ 2 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) ∧
      (∀ l : Fin m,
        MemLp (a l) 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) ∧
        MemLp (Da l) 2 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1))) := by
  obtain ⟨α₀, hα₀, hf4, hDf2, ha⟩ := exists_common_alpha0_of_isPiecewiseSmoothComponents hσ hc
  refine ⟨α₀, hα₀, hf4,
    memLp_two_matrix_of_integrable_frobeniusSq
      (aestronglyMeasurable_matrix_of_measurable hc.f₀_weakDiff.measurable_deriv) hDf2,
    fun l ↦ ⟨(ha l).1, memLp_two_matrix_of_integrable_frobeniusSq
      (aestronglyMeasurable_matrix_of_measurable (hc.a_weakDiff l).measurable_deriv) (ha l).2⟩⟩

end MatrixFrobenius

/-- `piecewiseSmoothEstimator` belongs to `L⁴(ν)` whenever `f₀` and every `a l` belong to
`L⁴(ν)` and `h l` are measurable. -/
theorem memLp_four_piecewiseSmoothEstimator_measure {n m : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_meas : ∀ l : Fin m, Measurable (a l))
    (hh_meas : ∀ l : Fin m, Measurable (h l))
    (hf₀ : MemLp f₀ 4 ν) (ha : ∀ l : Fin m, MemLp (a l) 4 ν) :
    MemLp (piecewiseSmoothEstimator f₀ a h) 4 ν := by
  have hterm (l : Fin m) : MemLp (fun y ↦ if 0 < h l y then a l y else 0) 4 ν := by
    have hm : Measurable (fun y ↦ if 0 < h l y then a l y else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (hh_meas l)) (ha_meas l) measurable_const
    refine (ha l).mono hm.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    by_cases hpos : 0 < h l y <;> simp [hpos]
  have hsum : MemLp (fun y ↦ ∑ l : Fin m, if 0 < h l y then a l y else 0) 4 ν :=
    memLp_finsetSum Finset.univ fun l _ ↦ hterm l
  rw [piecewiseSmoothEstimator_def]
  exact hf₀.add hsum

/-- Under `IsPiecewiseSmoothComponents`, `piecewiseSmoothEstimator f₀ a h ∘ Y ∈ L⁴(P)`. -/
theorem memLp_four_piecewiseSmoothEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h)
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P) :
    MemLp (piecewiseSmoothEstimator f₀ a h ∘ Y) 4 P := by
  obtain ⟨α₀, hα₀, hf4, _, ha4⟩ := exists_common_alpha0_of_isPiecewiseSmoothComponents hσ hc
  have hg_inf := memLp_four_piecewiseSmoothEstimator_measure
    (fun l ↦ (hc.a_weakDiff l).measurable_val) hc.h_measurable hf4 (fun l ↦ (ha4 l).1)
  exact hY.memLp_comp (memLp_of_memLp_inflated hσ hα₀ hg_inf)

/-- Uniform `L⁴` shift bound for `piecewiseSmoothEstimator` at a fixed inflation radius
`α₀ > 0`. -/
theorem memLp_four_piecewiseSmoothEstimator_shift_of_alpha0
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ α₀ : ℝ} (hσ : 0 < σ) (hα₀ : 0 < α₀)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h)
    (hf₀ : MemLp f₀ 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)))
    (ha : ∀ l : Fin m, MemLp (a l) 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)))
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 ≤ r → r ≤ √(α₀ / 2) →
      MemLp (fun x ↦ piecewiseSmoothEstimator f₀ a h (Y x + r • W x)) 4 P ∧
        ∫ x, ‖piecewiseSmoothEstimator f₀ a h (Y x + r • W x)‖ ^ 4 ∂P ≤ C := by
  let g := piecewiseSmoothEstimator f₀ a h
  have hg_meas : Measurable g := hc.measurable_estimator
  have hg_lp : MemLp g 4 (multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1)) :=
    memLp_four_piecewiseSmoothEstimator_measure
      (fun l ↦ (hc.a_weakDiff l).measurable_val) hc.h_measurable hf₀ ha
  obtain ⟨K₀, hK₀, hbound⟩ :=
    uniform_gaussian_shift_bound_npow (F := EuclideanSpace ℝ (Fin n)) (m := 0) hσ hα₀ hY hW hYW
  let I₀ : ℝ :=
    ∫ u, ‖g u‖ ^ 4 ∂(multivariateGaussian μ (((1 + α₀) * σ ^ 2) • 1))
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun u ↦ pow_nonneg (norm_nonneg _) 4
  refine ⟨K₀ * I₀, mul_nonneg hK₀ hI₀, fun {r} hr0 hrα ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hbound (p := 4) (by norm_num) hg_lp hr0 hrα
  simp only [pow_zero, one_mul] at hint hle
  have haesm : AEStronglyMeasurable (fun x ↦ g (Y x + r • W x)) P :=
    (hg_meas.comp_aemeasurable
      (hY.aemeasurable.add (hW.aemeasurable.const_smul r))).aestronglyMeasurable
  exact ⟨memLp_four_of_integrable_norm_pow_four haesm hint, hle⟩

/-- Under `IsPiecewiseSmoothComponents`, independent Gaussians `Y ~ N(μ, σ² Iₙ)` and
`W ~ N(0, σ² Iₙ)` admit `α₀ > 0` and `C ≥ 0` such that
`x ↦ piecewiseSmoothEstimator f₀ a h (Y x + r • W x)` is uniformly bounded in `L⁴(P)` for all
`0 ≤ r ≤ √(α₀ / 2)`. -/
theorem memLp_four_piecewiseSmoothEstimator_shift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h)
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 ≤ r → r ≤ √(α₀ / 2) →
      MemLp (fun x ↦ piecewiseSmoothEstimator f₀ a h (Y x + r • W x)) 4 P ∧
        ∫ x, ‖piecewiseSmoothEstimator f₀ a h (Y x + r • W x)‖ ^ 4 ∂P ≤ C := by
  obtain ⟨α₀, hα₀, hf4, _, ha4⟩ := exists_common_alpha0_of_isPiecewiseSmoothComponents hσ hc
  exact ⟨α₀, hα₀, memLp_four_piecewiseSmoothEstimator_shift_of_alpha0 hσ hα₀ hc hf4
    (fun l ↦ (ha4 l).1) hY hW hYW⟩

end InflatedMemLp

/-! ### 2. Weak Differentiability Along Gaussian Shifts -/

section WeakDiffGaussianShift

private lemma sq_intervalIntegral_le_intervalIntegral_sq
    {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1)
    (hu2 : IntervalIntegrable (fun t ↦ u t ^ 2) volume 0 1) :
    (∫ t in (0 : ℝ)..1, u t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, u t ^ 2 := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hint_u : Integrable u μ₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hu
  have hint_u2 : Integrable (fun t ↦ u t ^ 2) μ₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hu2
  let m : ℝ := ∫ t, u t ∂μ₀
  have hdiff : Integrable (fun t ↦ (u t - m) ^ 2) μ₀ := by
    have hrew : (fun t ↦ (u t - m) ^ 2) = fun t ↦ (u t ^ 2 - 2 * m * u t) + m ^ 2 := by
      ext t; ring
    rw [hrew]
    exact (hint_u2.sub (hint_u.const_mul (2 * m))).add (integrable_const _)
  have hnonneg : 0 ≤ ∫ t, (u t - m) ^ 2 ∂μ₀ := integral_nonneg fun t ↦ sq_nonneg _
  have hexp : ∫ t, (u t - m) ^ 2 ∂μ₀ = (∫ t, u t ^ 2 ∂μ₀) - m ^ 2 := by
    have hrew : (fun t ↦ (u t - m) ^ 2) = fun t ↦ (u t ^ 2 - 2 * m * u t) + m ^ 2 := by
      ext t; ring
    rw [hrew, integral_add (f := fun t ↦ u t ^ 2 - 2 * m * u t) (g := fun _ ↦ m ^ 2)
        (hint_u2.sub (hint_u.const_mul (2 * m))) (integrable_const _),
      integral_sub hint_u2 (hint_u.const_mul (2 * m)), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change (∫ t, u t ^ 2 ∂μ₀) - 2 * m * m + m ^ 2 = _
    ring
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  change m ^ 2 ≤ ∫ t, u t ^ 2 ∂μ₀
  linarith

/-- Along independent Gaussian shifts `(Y, r • W)` (`r > 0`), weak differentiability gives the
line-integral identity coordinatewise `P`-almost everywhere. -/
theorem weakDiff_gaussian_shift_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∀ᵐ x ∂P, ∀ i : Fin n,
      IntervalIntegrable (fun t : ℝ ↦ ∑ j : Fin n, W x j * Dg (Y x + t • (r • W x)) i j)
        volume 0 1 ∧
      g (Y x + r • W x) i - g (Y x) i =
        r * ∫ t in (0 : ℝ)..1, ∑ j : Fin n, W x j * Dg (Y x + t • (r • W x)) i j := by
  have hae := ae_prod_of_ae_volume_indep_gaussian hσ hr hY hW hYW
    (S := {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | ∀ i : Fin n,
      IntervalIntegrable (fun t : ℝ ↦ ∑ j : Fin n, p.2 j * Dg (p.1 + t • p.2) i j) volume 0 1 ∧
      g (p.1 + p.2) i - g p.1 i =
        ∫ t in (0 : ℝ)..1, ∑ j : Fin n, p.2 j * Dg (p.1 + t • p.2) i j})
    hg.line_integral_ae
  filter_upwards [hae] with x hx i
  obtain ⟨hint_i, heq_i⟩ := hx i
  have hfun :
      (fun t : ℝ ↦ ∑ j : Fin n, W x j * Dg (Y x + t • (r • W x)) i j) =
        fun t : ℝ ↦ r⁻¹ * ∑ j : Fin n, (r • W x) j * Dg (Y x + t • (r • W x)) i j := by
    ext t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  have hint_scaled : IntervalIntegrable
      (fun t : ℝ ↦ ∑ j : Fin n, W x j * Dg (Y x + t • (r • W x)) i j) volume 0 1 := by
    rw [hfun]
    exact hint_i.const_mul r⁻¹
  refine ⟨hint_scaled, ?_⟩
  have hsum_r :
      (fun t : ℝ ↦ ∑ j : Fin n, (r • W x) j * Dg (Y x + t • (r • W x)) i j) =
        fun t : ℝ ↦ r * ∑ j : Fin n, W x j * Dg (Y x + t • (r • W x)) i j := by
    ext t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  rw [heq_i, hsum_r, intervalIntegral.integral_const_mul]

/-- `P`-a.e. interval integrability of the directional quadratic form
`t ↦ (W x).ofLp ⬝ᵥ Dg (Y x + t • (r • W x)) *ᵥ (W x).ofLp` on `[0, 1]`. -/
theorem intervalIntegrable_quadForm_of_weakDiff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∀ᵐ x ∂P, IntervalIntegrable
      (fun t : ℝ ↦ (W x).ofLp ⬝ᵥ Dg (Y x + t • (r • W x)) *ᵥ (W x).ofLp) volume 0 1 := by
  filter_upwards [weakDiff_gaussian_shift_ae_eq hσ hr hg hY hW hYW] with x hx
  have hrew :
      (fun t : ℝ ↦ (W x).ofLp ⬝ᵥ Dg (Y x + t • (r • W x)) *ᵥ (W x).ofLp) =
        ∑ i : Fin n, fun t : ℝ ↦ W x i *
          (∑ j : Fin n, W x j * Dg (Y x + t • (r • W x)) i j) := by
    ext t
    simp only [Finset.sum_apply, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrew]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦ (hx i).1.const_mul (W x i)

/-- Inner-product line-integral identity `P`-a.e.:
`⟪W x, g (Y x + r • W x) - g (Y x)⟫_ℝ = r * ∫ t in 0..1, (W x).ofLp ⬝ᵥ Dg (...) *ᵥ (W x).ofLp`. -/
theorem weakDiff_inner_gaussian_shift_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∀ᵐ x ∂P, ⟪W x, g (Y x + r • W x) - g (Y x)⟫_ℝ =
      r * ∫ t in (0 : ℝ)..1,
        (W x).ofLp ⬝ᵥ Dg (Y x + t • (r • W x)) *ᵥ (W x).ofLp := by
  filter_upwards [weakDiff_gaussian_shift_ae_eq hσ hr hg hY hW hYW] with x hx
  have hinner : ⟪W x, g (Y x + r • W x) - g (Y x)⟫_ℝ =
      ∑ i : Fin n, W x i * (g (Y x + r • W x) i - g (Y x) i) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner]
  have hterm (i : Fin n) :
      W x i * (g (Y x + r • W x) i - g (Y x) i) =
        r * ∫ t in (0 : ℝ)..1, W x i * (∑ j : Fin n, W x j * Dg (Y x + t • (r • W x)) i j) := by
    rw [(hx i).2, mul_left_comm, ← intervalIntegral.integral_const_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ (hx i).1.const_mul (W x i)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma ae_intervalIntegrable_frobeniusSq_volume {n : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments μ σ g Dg) :
    ∀ᵐ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂(volume.prod volume),
      IntervalIntegrable (fun t : ℝ ↦ frobeniusSq (Dg (q.1 + t • q.2))) volume 0 1 := by
  obtain ⟨α₀, hα₀, _, hDg_int⟩ := hg.memLp_four_inflated
  let c : ℝ := (1 + α₀) * σ ^ 2
  have hc : 0 < c := mul_pos (by linarith) (sq_pos_of_pos hσ)
  let S : Matrix (Fin n) (Fin n) ℝ := c • 1
  have hS : S.PosDef := posDef_smul_one hc
  let γ := multivariateGaussian μ S
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (frobeniusSq (Dg u))
  have hF_meas : Measurable F :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg.measurable_deriv)).pow_const
        2).ennreal_ofReal
  have hF_fin : ∫⁻ u, F u ∂γ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hDg_int
      (ae_of_all _ fun u ↦ frobeniusSq_nonneg (Dg u))]
    exact ENNReal.ofReal_lt_top
  have hγ : γ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ S) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ
  have hball_fin (N : ℕ) :
      ∫⁻ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((N : ℝ) + 1)),
        F u ∂volume < ⊤ := by
    let R : ℝ := (N : ℝ) + 1
    let cN : ℝ := (2 * π * c) ^ (-(n : ℝ) / 2) *
      Real.exp (-(2 * R + ‖μ‖) ^ 2 / (2 * c))
    have hcN_pos : 0 < cN := by positivity
    have hpdf_ge (u : EuclideanSpace ℝ (Fin n))
        (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) :
        ENNReal.ofReal cN ≤ TauCeti.Probability.multivariateGaussianPDF μ S u := by
      rw [TauCeti.Probability.multivariateGaussianPDF_def]
      apply ENNReal.ofReal_le_ofReal
      rw [multivariateGaussianPDFReal_smul_one hc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnorm_u : ‖u - μ‖ ≤ 2 * R + ‖μ‖ := by
        calc ‖u - μ‖ ≤ ‖u‖ + ‖μ‖ := norm_sub_le u μ
          _ ≤ 2 * R + ‖μ‖ := by
            have := mem_closedBall_zero_iff.mp hu
            linarith
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2
    have hmul_le :
        ENNReal.ofReal cN *
            ∫⁻ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R), F u ∂volume ≤
          ∫⁻ u, F u ∂γ := by
      rw [← lintegral_const_mul _ hF_meas, hγ,
        lintegral_withDensity_eq_lintegral_mul volume
          (TauCeti.Probability.measurable_multivariateGaussianPDF μ S) hF_meas]
      rw [← lintegral_indicator (measurableSet_closedBall)]
      refine lintegral_mono fun u ↦ ?_
      by_cases hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R)
      · rw [Set.indicator_of_mem hu, Pi.mul_apply]
        exact mul_le_mul_of_nonneg_right (hpdf_ge u hu) zero_le
      · simp [hu]
    have hlt : ENNReal.ofReal cN *
        ∫⁻ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R), F u ∂volume < ⊤ :=
      lt_of_le_of_lt hmul_le hF_fin
    rcases ENNReal.mul_lt_top_iff.mp hlt with ⟨_, h2⟩ | h0 | h0
    · exact h2
    · exact absurd h0 (ENNReal.ofReal_ne_zero_iff.mpr hcN_pos)
    · rw [h0]
      exact ENNReal.zero_lt_top
  have hball_ae (N : ℕ) :
      ∀ᵐ q ∂((volume.restrict
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1))).prod
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1)))),
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, F (q.1 + t • q.2) ∂volume < ⊤ := by
    classical
    let R : ℝ := (N : ℝ) + 1
    let BR : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
    let μR : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict BR
    let μI : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    have hμR_fin : μR Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact measure_closedBall_lt_top
    have hμI_fin : μI Set.univ < ⊤ := by simp [μI]
    have _ : IsFiniteMeasure μR := ⟨hμR_fin⟩
    have _ : IsFiniteMeasure μI := ⟨hμI_fin⟩
    let M : ℝ≥0∞ := ∫⁻ u in Metric.closedBall 0 (2 * R), F u ∂volume
    have hM_fin : M < ⊤ := hball_fin N
    have hmeas_triple :
        Measurable fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
          F (q.1.1 + q.2 • q.1.2) :=
      hF_meas.comp ((measurable_fst.comp measurable_fst).add
        (measurable_snd.smul (measurable_snd.comp measurable_fst)))
    have hinner_bound (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
        (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ BR) :
        ∫⁻ y, F (y + t • z) ∂μR ≤ M := by
      rw [← lintegral_indicator measurableSet_closedBall]
      have hshift :
          (∫⁻ y, BR.indicator (fun y ↦ F (y + t • z)) y ∂volume) =
            ∫⁻ u, (fun u ↦ if u - t • z ∈ BR then F u else 0) u ∂volume := by
        rw [← lintegral_sub_right_eq_self _ (t • z)]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u - t • z ∈ BR <;> simp [hu]
      rw [hshift]
      have hM_ind :
          M = ∫⁻ u,
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R)).indicator F u ∂volume :=
        (lintegral_indicator measurableSet_closedBall _).symm
      rw [hM_ind]
      refine lintegral_mono fun u ↦ ?_
      split_ifs with hu
      · have hu2 : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
          rw [mem_closedBall_zero_iff] at hu hz ⊢
          calc ‖u‖ = ‖(u - t • z) + t • z‖ := by abel_nf
            _ ≤ ‖u - t • z‖ + ‖t • z‖ := norm_add_le _ _
            _ = ‖u - t • z‖ + |t| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ R + 1 * R := by
              have htabs : |t| ≤ 1 := by
                rw [abs_of_pos ht.1]
                exact ht.2
              gcongr
            _ = 2 * R := by ring
        simp [Set.indicator_of_mem hu2]
      · exact zero_le
    have hswap :
        ∫⁻ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            (∫⁻ t, F (q.1 + t • q.2) ∂μI) ∂(μR.prod μR) =
          ∫⁻ t, (∫⁻ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            F (q.1 + t • q.2) ∂(μR.prod μR)) ∂μI :=
      lintegral_lintegral_swap hmeas_triple.aemeasurable
    have hprod_fin :
        ∫⁻ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            (∫⁻ t, F (q.1 + t • q.2) ∂μI) ∂(μR.prod μR) < ⊤ := by
      rw [hswap]
      have hrhs_le :
          ∫⁻ t, (∫⁻ q, F (q.1 + t • q.2) ∂(μR.prod μR)) ∂μI ≤
            (μI (Set.Ioc 0 1)) * (M * (μR BR)) := by
        have hstep1 :
            ∫⁻ t, (∫⁻ q, F (q.1 + t • q.2) ∂(μR.prod μR)) ∂μI ≤
              ∫⁻ _ in Set.Ioc (0 : ℝ) 1, M * (μR BR) ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
          have hmeas_q :
              Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                F (q.1 + t • q.2) :=
            hF_meas.comp (measurable_fst.add (measurable_snd.const_smul t))
          rw [lintegral_prod _ hmeas_q.aemeasurable,
            lintegral_lintegral_swap hmeas_q.aemeasurable]
          have hstep2 :
              ∫⁻ z, (∫⁻ y, F (y + t • z) ∂μR) ∂μR ≤ ∫⁻ _ in BR, M ∂volume :=
            setLIntegral_mono' measurableSet_closedBall fun z hz ↦ hinner_bound t ht z hz
          simpa [μR] using hstep2
        simpa [μI, mul_comm] using hstep1
      refine lt_of_le_of_lt hrhs_le ?_
      refine ENNReal.mul_lt_top (by simp [μI]) (ENNReal.mul_lt_top hM_fin ?_)
      rw [Measure.restrict_apply measurableSet_closedBall, Set.inter_self]
      exact measure_closedBall_lt_top
    exact ae_lt_top (Measurable.lintegral_prod_right hmeas_triple) hprod_fin.ne
  have hcover :
      ∀ᵐ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂(volume.prod volume),
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, F (q.1 + t • q.2) ∂volume < ⊤ := by
    have hunion :
        (⋃ N : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1) ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1)) = Set.univ := by
      ext ⟨y, z⟩
      simp only [Set.mem_iUnion, Set.mem_prod, mem_closedBall_zero_iff, Set.mem_univ, iff_true]
      obtain ⟨N, hN⟩ := exists_nat_ge (max ‖y‖ ‖z‖)
      exact ⟨N, (le_max_left _ _).trans (hN.trans (by linarith)),
        (le_max_right _ _).trans (hN.trans (by linarith))⟩
    rw [← Measure.restrict_univ (μ := volume.prod volume), ← hunion, ae_restrict_iUnion_iff]
    intro N
    have hprod_eq :
        (volume.prod volume).restrict
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1) ×ˢ
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1)) =
          (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1))).prod
            (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((N : ℝ) + 1))) :=
      (Measure.prod_restrict _ _).symm
    rw [hprod_eq]
    exact hball_ae N
  filter_upwards [hcover] with q hq
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hmeas_t : Measurable fun t : ℝ ↦ frobeniusSq (Dg (q.1 + t • q.2)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (hg.measurable_deriv.comp
          (measurable_const.add (measurable_id.smul_const q.2))))).pow_const 2
  refine ⟨hmeas_t.aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, F, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (frobeniusSq_nonneg (Dg _))] using hq

/-- `P`-a.e. interval integrability of `t ↦ frobeniusSq (Dg (Y x + t • (r • W x)))` on `[0, 1]`
for any `r > 0`. -/
theorem intervalIntegrable_frobeniusSq_of_weakDiff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∀ᵐ x ∂P, IntervalIntegrable
      (fun t : ℝ ↦ frobeniusSq (Dg (Y x + t • (r • W x)))) volume 0 1 :=
  ae_prod_of_ae_volume_indep_gaussian hσ hr hY hW hYW
    (S := {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      IntervalIntegrable (fun t : ℝ ↦ frobeniusSq (Dg (q.1 + t • q.2))) volume 0 1})
    (ae_intervalIntegrable_frobeniusSq_volume hσ hg)

/-- Squared-norm Gaussian-shift bound from weak differentiability:
`‖g (Y x + r • W x) - g (Y x)‖² ≤ r² ∫_0^1 frobeniusSq (Dg (Y x + t r W x)) * ‖W x‖² dt`
`P`-a.e. -/
theorem weakDiff_norm_sq_gaussian_shift_ae_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    {μ : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsWeaklyDiffWithMoments μ σ g Dg)
    {Y W : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hW : HasLaw W (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hYW : IndepFun Y W P) :
    ∀ᵐ x ∂P, ‖g (Y x + r • W x) - g (Y x)‖ ^ 2 ≤
      r ^ 2 * ∫ t in (0 : ℝ)..1,
        frobeniusSq (Dg (Y x + t • (r • W x))) * ‖W x‖ ^ 2 := by
  filter_upwards [weakDiff_gaussian_shift_ae_eq hσ hr hg hY hW hYW,
    intervalIntegrable_frobeniusSq_of_weakDiff hσ hr hg hY hW hYW] with x hline hfrob
  have hnorm_sq : ‖g (Y x + r • W x) - g (Y x)‖ ^ 2 =
      ∑ i : Fin n, (g (Y x + r • W x) i - g (Y x) i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hW_sq : ‖W x‖ ^ 2 = ∑ j : Fin n, W x j ^ 2 := EuclideanSpace.real_norm_sq_eq (W x)
  have hfrob_mul : IntervalIntegrable
      (fun t : ℝ ↦ frobeniusSq (Dg (Y x + t • (r • W x))) * ‖W x‖ ^ 2) volume 0 1 :=
    hfrob.mul_const (‖W x‖ ^ 2)
  have hrow_int (i : Fin n) : IntervalIntegrable
      (fun t : ℝ ↦ (∑ j : Fin n, Dg (Y x + t • (r • W x)) i j ^ 2) * ‖W x‖ ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hfrob_mul ⊢
    have hmeas : Measurable
        (fun t : ℝ ↦ (∑ j : Fin n, Dg (Y x + t • (r • W x)) i j ^ 2) * ‖W x‖ ^ 2) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (hg.measurable_deriv.comp (measurable_const.add
            (measurable_id.smul_const (r • W x)))))).pow_const 2).mul measurable_const
    refine hfrob_mul.mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    have hle_frob : ∑ j : Fin n, Dg (Y x + t • (r • W x)) i j ^ 2 ≤
        frobeniusSq (Dg (Y x + t • (r • W x))) := by
      rw [frobeniusSq_def]
      exact Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have hnn : 0 ≤ (∑ j : Fin n, Dg (Y x + t • (r • W x)) i j ^ 2) * ‖W x‖ ^ 2 :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right hle_frob (sq_nonneg _)
  have hi_le (i : Fin n) : (g (Y x + r • W x) i - g (Y x) i) ^ 2 ≤
      r ^ 2 * ∫ t in (0 : ℝ)..1,
        (∑ j : Fin n, Dg (Y x + t • (r • W x)) i j ^ 2) * ‖W x‖ ^ 2 := by
    let u : ℝ → ℝ := fun t ↦ ∑ j : Fin n, W x j * Dg (Y x + t • (r • W x)) i j
    have hu : IntervalIntegrable u volume 0 1 := (hline i).1
    have hu2 : IntervalIntegrable (fun t ↦ u t ^ 2) volume 0 1 := by
      have hdom := hrow_int i
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hdom ⊢
      have hmeas_u : Measurable (fun t ↦ u t ^ 2) :=
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            (hg.measurable_deriv.comp (measurable_const.add
              (measurable_id.smul_const (r • W x))))))).pow_const 2
      refine hdom.mono' hmeas_u.aestronglyMeasurable (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ W x j) (fun j ↦ Dg (Y x + t • (r • W x)) i j)
      simpa [u, hW_sq, mul_comm] using hcs
    have hcs_int : (∫ t in (0 : ℝ)..1, u t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, u t ^ 2 :=
      sq_intervalIntegral_le_intervalIntegral_sq hu hu2
    have hmono : ∫ t in (0 : ℝ)..1, u t ^ 2 ≤
        ∫ t in (0 : ℝ)..1,
          (∑ j : Fin n, Dg (Y x + t • (r • W x)) i j ^ 2) * ‖W x‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one hu2 (hrow_int i) fun t _ ↦ ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ W x j) (fun j ↦ Dg (Y x + t • (r • W x)) i j)
      simpa [u, hW_sq, mul_comm] using hcs
    rw [(hline i).2, mul_pow]
    exact mul_le_mul_of_nonneg_left (hcs_int.trans hmono) (sq_nonneg r)
  calc ‖g (Y x + r • W x) - g (Y x)‖ ^ 2
      = ∑ i : Fin n, (g (Y x + r • W x) i - g (Y x) i) ^ 2 := hnorm_sq
    _ ≤ ∑ i : Fin n, r ^ 2 * ∫ t in (0 : ℝ)..1,
          (∑ j : Fin n, Dg (Y x + t • (r • W x)) i j ^ 2) * ‖W x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hi_le i
    _ = r ^ 2 * ∑ i : Fin n, ∫ t in (0 : ℝ)..1,
          (∑ j : Fin n, Dg (Y x + t • (r • W x)) i j ^ 2) * ‖W x‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ = r ^ 2 * ∫ t in (0 : ℝ)..1, frobeniusSq (Dg (Y x + t • (r • W x))) * ‖W x‖ ^ 2 := by
        congr 1
        rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hrow_int i]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [← Finset.sum_mul, frobeniusSq_def]

end WeakDiffGaussianShift

/-! ### 3. Conditional Variance Bounds and `T_α` Calculations -/

section CondVarTools

/-- Expected conditional variance is bounded by the second moment: `𝔼[Var[X | Y]] ≤ 𝔼[X²]`. -/
theorem integral_condVarGiven_le_integral_sq
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → γ} (hY : Measurable Y)
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∫ x, Var[X; P | MeasurableSpace.comap Y inferInstance] x ∂P ≤ ∫ x, X x ^ 2 ∂P := by
  have h1 := integral_condVar (μ := P) hY.comap_le X
  have h2 := integral_sub_condExp_sq_le (μ := P) hY.comap_le hX (memLp_const 0)
    stronglyMeasurable_const.aestronglyMeasurable
  simp only [sub_zero] at h2
  linarith

/-- Pointwise a.e. conditional variance parallelogram bound:
`Var[R + T | Y] ≤ᵐ 2 • Var[R | Y] + 2 • Var[T | Y]`. -/
theorem condVarGiven_add_ae_le
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] (Y : Ω → γ)
    {R T : Ω → ℝ} (hR : MemLp R 2 P) (hT : MemLp T 2 P) :
    Var[R + T; P | MeasurableSpace.comap Y inferInstance] ≤ᵐ[P]
      (2 : ℝ) • Var[R; P | MeasurableSpace.comap Y inferInstance] +
        (2 : ℝ) • Var[T; P | MeasurableSpace.comap Y inferInstance] := by
  filter_upwards [condVar_add_ae (m := MeasurableSpace.comap Y inferInstance) hR hT,
    condVar_sub_ae (m := MeasurableSpace.comap Y inferInstance) hR hT,
    condVar_nonneg (MeasurableSpace.comap Y inferInstance) (R - T) P] with x hadd hsub hnn
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    at hadd hsub hnn ⊢
  linarith

/-- Integrated conditional variance parallelogram bound:
`𝔼[Var[R + T | Y]] ≤ 2 𝔼[Var[R | Y]] + 2 𝔼[Var[T | Y]]`. -/
theorem integral_condVarGiven_add_le
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] (Y : Ω → γ)
    {R T : Ω → ℝ} (hR : MemLp R 2 P) (hT : MemLp T 2 P) :
    ∫ x, Var[R + T; P | MeasurableSpace.comap Y inferInstance] x ∂P ≤
      2 * ∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P +
        2 * ∫ x, Var[T; P | MeasurableSpace.comap Y inferInstance] x ∂P := by
  have hmono :
      ∫ x, Var[R + T; P | MeasurableSpace.comap Y inferInstance] x ∂P ≤
        ∫ x, ((2 : ℝ) • Var[R; P | MeasurableSpace.comap Y inferInstance] +
          (2 : ℝ) • Var[T; P | MeasurableSpace.comap Y inferInstance]) x ∂P :=
    integral_mono_ae integrable_condVar
      ((integrable_condVar.smul 2).add (integrable_condVar.smul 2))
      (condVarGiven_add_ae_le Y hR hT)
  refine hmono.trans_eq ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add (integrable_condVar.const_mul 2) (integrable_condVar.const_mul 2),
    integral_const_mul, integral_const_mul]

/-- Integrated conditional Cauchy–Schwarz inequality:
`|𝔼[cov[R, T | Y]]| ≤ √(𝔼[Var[R | Y]] * 𝔼[Var[T | Y]])`. -/
theorem abs_integral_condCovGiven_le
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → γ} (hY : Measurable Y)
    {R T : Ω → ℝ} (hR : MemLp R 2 P) (hT : MemLp T 2 P) :
    |∫ x, cov[R, T; P | MeasurableSpace.comap Y inferInstance] x ∂P| ≤
      √((∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P) *
          (∫ x, Var[T; P | MeasurableSpace.comap Y inferInstance] x ∂P)) := by
  have hVR_nn : 0 ≤ᵐ[P] Var[R; P | MeasurableSpace.comap Y inferInstance] :=
    condVar_nonneg (MeasurableSpace.comap Y inferInstance) R P
  have hVT_nn : 0 ≤ᵐ[P] Var[T; P | MeasurableSpace.comap Y inferInstance] :=
    condVar_nonneg (MeasurableSpace.comap Y inferInstance) T P
  have hVR_lp :
      MemLp (fun x ↦ √(Var[R; P | MeasurableSpace.comap Y inferInstance] x)) 2 P := by
    have hsm : AEStronglyMeasurable
        (fun x ↦ √(Var[R; P | MeasurableSpace.comap Y inferInstance] x)) P :=
      (continuous_sqrt.comp_stronglyMeasurable
        (stronglyMeasurable_condVar.mono hY.comap_le)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hsm]
    refine (integrable_condVar (m := MeasurableSpace.comap Y inferInstance)
      (X := R) (μ := P)).congr ?_
    filter_upwards [hVR_nn] with x hx
    simp only [Real.norm_eq_abs, sq_abs]
    exact (Real.sq_sqrt hx).symm
  have hVT_lp :
      MemLp (fun x ↦ √(Var[T; P | MeasurableSpace.comap Y inferInstance] x)) 2 P := by
    have hsm : AEStronglyMeasurable
        (fun x ↦ √(Var[T; P | MeasurableSpace.comap Y inferInstance] x)) P :=
      (continuous_sqrt.comp_stronglyMeasurable
        (stronglyMeasurable_condVar.mono hY.comap_le)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hsm]
    refine (integrable_condVar (m := MeasurableSpace.comap Y inferInstance)
      (X := T) (μ := P)).congr ?_
    filter_upwards [hVT_nn] with x hx
    simp only [Real.norm_eq_abs, sq_abs]
    exact (Real.sq_sqrt hx).symm
  have hsq_R :
      ∫ x, (√(Var[R; P | MeasurableSpace.comap Y inferInstance] x)) ^ 2 ∂P =
        ∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hVR_nn] with x hx
    exact Real.sq_sqrt hx
  have hsq_T :
      ∫ x, (√(Var[T; P | MeasurableSpace.comap Y inferInstance] x)) ^ 2 ∂P =
        ∫ x, Var[T; P | MeasurableSpace.comap Y inferInstance] x ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hVT_nn] with x hx
    exact Real.sq_sqrt hx
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hVR_lp hVT_lp
  rw [hsq_R, hsq_T] at hcs
  have hnorm_le :
      |∫ x, cov[R, T; P | MeasurableSpace.comap Y inferInstance] x ∂P| ≤
        ∫ x, √(Var[R; P | MeasurableSpace.comap Y inferInstance] x) *
          √(Var[T; P | MeasurableSpace.comap Y inferInstance] x) ∂P := by
    calc |∫ x, cov[R, T; P | MeasurableSpace.comap Y inferInstance] x ∂P|
        ≤ ∫ x, |cov[R, T; P | MeasurableSpace.comap Y inferInstance] x| ∂P := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun x ↦ cov[R, T; P | MeasurableSpace.comap Y inferInstance] x)
      _ ≤ ∫ x, √(Var[R; P | MeasurableSpace.comap Y inferInstance] x) *
            √(Var[T; P | MeasurableSpace.comap Y inferInstance] x) ∂P :=
          integral_mono_ae integrable_condCov.abs (hVR_lp.integrable_mul hVT_lp)
            (abs_condCov_ae_le_sqrt_condVar_mul hR hT)
  exact hnorm_le.trans (Real.le_sqrt_of_sq_le hcs)

/-- Lower bound for expected conditional variance of a sum:
`𝔼[Var[T | Y]] - 2 √(𝔼[Var[R | Y]] * 𝔼[Var[T | Y]]) ≤ 𝔼[Var[R + T | Y]]`. -/
theorem le_integral_condVarGiven_add
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → γ} (hY : Measurable Y)
    {R T : Ω → ℝ} (hR : MemLp R 2 P) (hT : MemLp T 2 P) :
    ∫ x, Var[T; P | MeasurableSpace.comap Y inferInstance] x ∂P -
        2 * √((∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P) *
          (∫ x, Var[T; P | MeasurableSpace.comap Y inferInstance] x ∂P)) ≤
      ∫ x, Var[R + T; P | MeasurableSpace.comap Y inferInstance] x ∂P := by
  have hexp :
      ∫ x, Var[R + T; P | MeasurableSpace.comap Y inferInstance] x ∂P =
        ∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P +
          2 * ∫ x, cov[R, T; P | MeasurableSpace.comap Y inferInstance] x ∂P +
          ∫ x, Var[T; P | MeasurableSpace.comap Y inferInstance] x ∂P := by
    rw [integral_congr_ae (condVar_add_ae (m := MeasurableSpace.comap Y inferInstance) hR hT)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add
        (f := fun x ↦ Var[R; P | MeasurableSpace.comap Y inferInstance] x +
          2 * cov[R, T; P | MeasurableSpace.comap Y inferInstance] x)
        (g := fun x ↦ Var[T; P | MeasurableSpace.comap Y inferInstance] x)
        (integrable_condVar.add (integrable_condCov.const_mul 2)) integrable_condVar,
      integral_add
        (f := fun x ↦ Var[R; P | MeasurableSpace.comap Y inferInstance] x)
        (g := fun x ↦ 2 * cov[R, T; P | MeasurableSpace.comap Y inferInstance] x)
        integrable_condVar (integrable_condCov.const_mul 2),
      integral_const_mul]
  have hVR_nn : 0 ≤ ∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
    integral_nonneg_of_ae (condVar_nonneg (MeasurableSpace.comap Y inferInstance) R P)
  have hcov_ge :
      -√((∫ x, Var[R; P | MeasurableSpace.comap Y inferInstance] x ∂P) *
          (∫ x, Var[T; P | MeasurableSpace.comap Y inferInstance] x ∂P)) ≤
        ∫ x, cov[R, T; P | MeasurableSpace.comap Y inferInstance] x ∂P :=
    neg_le_of_abs_le (abs_integral_condCovGiven_le hY hR hT)
  linarith

/-- Adding a `Y`-strongly measurable integrable term does not change conditional variance
given `Y`. -/
theorem condVarGiven_add_stronglyMeasurable_left
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → γ} (hY : Measurable Y)
    {D X : Ω → ℝ} (hD : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] D)
    (hD_int : Integrable D P) (hX_int : Integrable X P) :
    Var[D + X; P | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      Var[X; P | MeasurableSpace.comap Y inferInstance] := by
  have h1 :
      cov[X + D, X + D; P | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        cov[X, X + D; P | MeasurableSpace.comap Y inferInstance] :=
    condCov_add_stronglyMeasurable_left (hm := hY.comap_le) hX_int hD hD_int
  have h2 :
      cov[X, X + D; P | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        cov[X, X; P | MeasurableSpace.comap Y inferInstance] := by
    rw [condCov_comm (MeasurableSpace.comap Y inferInstance) X (X + D),
      condCov_comm (MeasurableSpace.comap Y inferInstance) X X]
    exact condCov_add_stronglyMeasurable_left (hm := hY.comap_le) hX_int hD hD_int
  rw [← condCov_self (MeasurableSpace.comap Y inferInstance) (D + X) P, add_comm D X,
    ← condCov_self (MeasurableSpace.comap Y inferInstance) X P]
  exact h1.trans h2

/-- `L¹` stability of conditional variance under `L²` perturbations:
`𝔼[|Var[X | Y] - Var[Z | Y]|] ≤ ‖X - Z‖_{L²} (‖X‖_{L²} + ‖Z‖_{L²})`. -/
theorem integral_abs_condVarGiven_sub_le
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → γ} (hY : Measurable Y)
    {X Z : Ω → ℝ} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P) :
    ∫ x, |Var[X; P | MeasurableSpace.comap Y inferInstance] x -
        Var[Z; P | MeasurableSpace.comap Y inferInstance] x| ∂P ≤
      √(∫ x, (X x - Z x) ^ 2 ∂P) *
        (√(∫ x, X x ^ 2 ∂P) + √(∫ x, Z x ^ 2 ∂P)) := by
  let qX : Ω → ℝ := X - P[X | MeasurableSpace.comap Y inferInstance]
  let qZ : Ω → ℝ := Z - P[Z | MeasurableSpace.comap Y inferInstance]
  have hqX_lp : MemLp qX 2 P :=
    hX.sub (hX.condExp (m := MeasurableSpace.comap Y inferInstance) one_le_two)
  have hqZ_lp : MemLp qZ 2 P :=
    hZ.sub (hZ.condExp (m := MeasurableSpace.comap Y inferInstance) one_le_two)
  have hqXZ_lp : MemLp (qX - qZ) 2 P := hqX_lp.sub hqZ_lp
  have hqXpZ_lp : MemLp (qX + qZ) 2 P := hqX_lp.add hqZ_lp
  have hce_sub :
      Var[X; P | MeasurableSpace.comap Y inferInstance] -
          Var[Z; P | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        P[fun x ↦ qX x ^ 2 - qZ x ^ 2 | MeasurableSpace.comap Y inferInstance] :=
    (condExp_sub hqX_lp.integrable_sq hqZ_lp.integrable_sq
      (MeasurableSpace.comap Y inferInstance)).symm
  have hstep1 :
      ∫ x, |Var[X; P | MeasurableSpace.comap Y inferInstance] x -
          Var[Z; P | MeasurableSpace.comap Y inferInstance] x| ∂P ≤
        ∫ x, |qX x ^ 2 - qZ x ^ 2| ∂P := by
    calc ∫ x, |Var[X; P | MeasurableSpace.comap Y inferInstance] x -
            Var[Z; P | MeasurableSpace.comap Y inferInstance] x| ∂P
        = ∫ x, |P[fun z ↦ qX z ^ 2 - qZ z ^ 2 |
            MeasurableSpace.comap Y inferInstance] x| ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hce_sub] with x hx
          simp only [Pi.sub_apply] at hx
          rw [hx]
      _ ≤ ∫ x, |qX x ^ 2 - qZ x ^ 2| ∂P :=
          integral_abs_condExp_le (fun z ↦ qX z ^ 2 - qZ z ^ 2)
  have hstep2 :
      ∫ x, |qX x ^ 2 - qZ x ^ 2| ∂P ≤
        √(∫ x, (qX x - qZ x) ^ 2 ∂P) * √(∫ x, (qX x + qZ x) ^ 2 ∂P) := by
    have heq : (fun x ↦ |qX x ^ 2 - qZ x ^ 2|) = fun x ↦ |qX x - qZ x| * |qX x + qZ x| := by
      ext x
      rw [← abs_mul]
      congr 1
      ring
    rw [heq]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hqXZ_lp.abs hqXpZ_lp.abs
    simp_rw [Pi.abs_apply, sq_abs] at hcs
    have hle := Real.le_sqrt_of_sq_le hcs
    rwa [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hle
  have hqXZ_sq : ∫ x, (qX x - qZ x) ^ 2 ∂P ≤ ∫ x, (X x - Z x) ^ 2 ∂P := by
    have hce_lin :
        P[X - Z | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
          P[X | MeasurableSpace.comap Y inferInstance] -
            P[Z | MeasurableSpace.comap Y inferInstance] :=
      condExp_sub (hX.integrable one_le_two) (hZ.integrable one_le_two)
        (MeasurableSpace.comap Y inferInstance)
    have heq :
        ∫ x, (qX x - qZ x) ^ 2 ∂P =
          ∫ x, ((X - Z) x - P[X - Z | MeasurableSpace.comap Y inferInstance] x) ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hce_lin] with x hx
      simp only [qX, qZ, Pi.sub_apply] at hx ⊢
      rw [hx]
      ring
    rw [heq, ← integral_condVar (μ := P) hY.comap_le (X - Z)]
    exact integral_condVarGiven_le_integral_sq hY (hX.sub hZ)
  have hqX_sq : ∫ x, qX x ^ 2 ∂P ≤ ∫ x, X x ^ 2 ∂P := by
    change ∫ x, (X x - P[X | MeasurableSpace.comap Y inferInstance] x) ^ 2 ∂P ≤
      ∫ x, X x ^ 2 ∂P
    rw [← integral_condVar (μ := P) hY.comap_le X]
    exact integral_condVarGiven_le_integral_sq hY hX
  have hqZ_sq : ∫ x, qZ x ^ 2 ∂P ≤ ∫ x, Z x ^ 2 ∂P := by
    change ∫ x, (Z x - P[Z | MeasurableSpace.comap Y inferInstance] x) ^ 2 ∂P ≤
      ∫ x, Z x ^ 2 ∂P
    rw [← integral_condVar (μ := P) hY.comap_le Z]
    exact integral_condVarGiven_le_integral_sq hY hZ
  have hmink :
      √(∫ x, (qX x + qZ x) ^ 2 ∂P) ≤ √(∫ x, qX x ^ 2 ∂P) + √(∫ x, qZ x ^ 2 ∂P) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hqX_lp hqZ_lp
    have hcross : ∫ x, qX x * qZ x ∂P ≤ √(∫ x, qX x ^ 2 ∂P) * √(∫ x, qZ x ^ 2 ∂P) := by
      have hle := Real.le_sqrt_of_sq_le hcs
      rwa [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hle
    have hexp :
        ∫ x, (qX x + qZ x) ^ 2 ∂P =
          ∫ x, qX x ^ 2 ∂P + 2 * ∫ x, qX x * qZ x ∂P + ∫ x, qZ x ^ 2 ∂P := by
      have hrew :
          (fun x ↦ (qX x + qZ x) ^ 2) =
            fun x ↦ (qX x ^ 2 + 2 * (qX x * qZ x)) + qZ x ^ 2 := by
        ext x; ring
      rw [hrew, integral_add
          (f := fun x ↦ qX x ^ 2 + 2 * (qX x * qZ x))
          (g := fun x ↦ qZ x ^ 2)
          (hqX_lp.integrable_sq.add ((hqX_lp.integrable_mul hqZ_lp).const_mul 2))
          hqZ_lp.integrable_sq,
        integral_add
          (f := fun x ↦ qX x ^ 2)
          (g := fun x ↦ 2 * (qX x * qZ x))
          hqX_lp.integrable_sq ((hqX_lp.integrable_mul hqZ_lp).const_mul 2),
        integral_const_mul]
    rw [hexp, add_sq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    linarith
  calc ∫ x, |Var[X; P | MeasurableSpace.comap Y inferInstance] x -
          Var[Z; P | MeasurableSpace.comap Y inferInstance] x| ∂P
      ≤ ∫ x, |qX x ^ 2 - qZ x ^ 2| ∂P := hstep1
    _ ≤ √(∫ x, (qX x - qZ x) ^ 2 ∂P) * √(∫ x, (qX x + qZ x) ^ 2 ∂P) := hstep2
    _ ≤ √(∫ x, (X x - Z x) ^ 2 ∂P) * (√(∫ x, X x ^ 2 ∂P) + √(∫ x, Z x ^ 2 ∂P)) := by
        refine mul_le_mul (Real.sqrt_le_sqrt hqXZ_sq) ?_ (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
        exact hmink.trans (add_le_add (Real.sqrt_le_sqrt hqX_sq) (Real.sqrt_le_sqrt hqZ_sq))

private lemma indepFun_omegaBar_data {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (hRand : IsExchangeableNormalRandomization P Y ω σ ρ) :
    IndepFun (omegaBar ω) Y P := by
  let avg : (Fin K → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun g ↦ ((K : ℝ))⁻¹ • ∑ k : Fin K, g k
  have havg : Measurable avg :=
    (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k).const_smul ((K : ℝ))⁻¹
  have hcomp : omegaBar ω = avg ∘ (fun x k ↦ ω k x) := by
    ext x i
    simp [omegaBar_apply, avg]
  rw [hcomp]
  exact hRand.indep_data.comp havg measurable_id

/-- Square-integrability of the singular cross-term `(2 / √α) * ⟪omegaBar ω x, F (Y x)⟫_ℝ`. -/
theorem memLp_inner_omegaBar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {σ ρ α : ℝ} (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (_hY : Measurable Y) {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : Measurable F) (hFY : MemLp (F ∘ Y) 2 P) :
    MemLp (fun x ↦ (2 / √α) * ⟪omegaBar ω x, F (Y x)⟫_ℝ) 2 P := by
  have := hRand.isProbabilityMeasure
  have hbar_lp : MemLp (omegaBar ω) 2 P := hRand.memLp_omegaBar
  have haesm : AEStronglyMeasurable (fun x ↦ (2 / √α) * ⟪omegaBar ω x, F (Y x)⟫_ℝ) P :=
    (hbar_lp.aestronglyMeasurable.inner hFY.aestronglyMeasurable).const_mul (2 / √α)
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hind : IndepFun (fun x ↦ ‖omegaBar ω x‖ ^ 2) (fun x ↦ ‖F (Y x)‖ ^ 2) P :=
    (indepFun_omegaBar_data hRand).comp (measurable_norm.pow_const 2)
      ((measurable_norm.comp hF).pow_const 2)
  have hint_bar : Integrable (fun x ↦ ‖omegaBar ω x‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hbar_lp.aestronglyMeasurable).1 hbar_lp
  have hint_FY : Integrable (fun x ↦ ‖F (Y x)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hFY.aestronglyMeasurable).1 hFY
  have hint_prod : Integrable (fun x ↦ (2 / √α) ^ 2 * (‖omegaBar ω x‖ ^ 2 * ‖F (Y x)‖ ^ 2)) P :=
    (hind.integrable_mul hint_bar hint_FY).const_mul ((2 / √α) ^ 2)
  refine hint_prod.mono' (haesm.norm.pow 2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hcs := abs_real_inner_le_norm (omegaBar ω x) (F (Y x))
  have hsq : |⟪omegaBar ω x, F (Y x)⟫_ℝ| ^ 2 ≤ (‖omegaBar ω x‖ * ‖F (Y x)‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  simpa [sq_abs, mul_pow] using hsq

/-- Conditional expectation of `(2 / √α) * ⟪omegaBar ω, F ∘ Y⟫` given `Y` is zero `P`-a.e. -/
theorem condExp_inner_omegaBar_ae_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {σ ρ α : ℝ} (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY : Measurable Y) {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : Measurable F) (hFY : MemLp (F ∘ Y) 2 P) :
    P[fun x ↦ (2 / √α) * ⟪omegaBar ω x, F (Y x)⟫_ℝ |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
  have := hRand.isProbabilityMeasure
  let cF : Ω → EuclideanSpace ℝ (Fin n) := fun x ↦ (2 / √α) • F (Y x)
  have hcF_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] cF :=
    ((hF.const_smul (2 / √α)).comp (comap_measurable Y)).stronglyMeasurable
  have hbar_int : Integrable (omegaBar ω) P := hRand.memLp_omegaBar.integrable one_le_two
  have hT_lp : MemLp (fun x ↦ (2 / √α) * ⟪omegaBar ω x, F (Y x)⟫_ℝ) 2 P :=
    memLp_inner_omegaBar hRand hY hF hFY
  have hT_rew :
      (fun x ↦ (2 / √α) * ⟪omegaBar ω x, F (Y x)⟫_ℝ) =
        fun x ↦ innerSL ℝ (omegaBar ω x) (cF x) := by
    ext x
    rw [innerSL_apply_apply ℝ]
    exact (real_inner_smul_right (omegaBar ω x) (F (Y x)) (2 / √α)).symm
  rw [hT_rew]
  have hpull := condExp_bilin_of_stronglyMeasurable_right
    (m := MeasurableSpace.comap Y inferInstance) (innerSL ℝ) hcF_sm
    (hT_rew ▸ hT_lp.integrable one_le_two) hbar_int
  have hce_bar : P[omegaBar ω | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
    let ωBar' := hRand.memLp_omegaBar.aestronglyMeasurable.mk (omegaBar ω)
    have hωBar'_ae : omegaBar ω =ᵐ[P] ωBar' :=
      hRand.memLp_omegaBar.aestronglyMeasurable.ae_eq_mk
    have hind' : IndepFun ωBar' Y P :=
      (indepFun_omegaBar_data hRand).congr hωBar'_ae EventuallyEq.rfl
    have hm₁ : MeasurableSpace.comap ωBar' inferInstance ≤ ‹MeasurableSpace Ω› :=
      hRand.memLp_omegaBar.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comap_le
    have hsm₁ : StronglyMeasurable[MeasurableSpace.comap ωBar' inferInstance] ωBar' :=
      (comap_measurable ωBar').stronglyMeasurable
    have hind_m :
        Indep (MeasurableSpace.comap ωBar' inferInstance)
          (MeasurableSpace.comap Y inferInstance) P :=
      (IndepFun_iff_Indep _ _ _).1 hind'
    have hce' :
        P[ωBar' | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun _ ↦ ∫ x, ωBar' x ∂P :=
      condExp_indep_eq hm₁ hY.comap_le hsm₁ hind_m
    have hint_eq : ∫ x, ωBar' x ∂P = 0 := by
      rw [← integral_congr_ae hωBar'_ae, integral_omegaBar hRand]
    filter_upwards [
      condExp_congr_ae (m := MeasurableSpace.comap Y inferInstance) hωBar'_ae,
      hce'] with x hx1 hx2
    simp only [Pi.zero_apply] at hx1 hx2 ⊢
    rw [hx1, hx2, hint_eq]
  filter_upwards [hpull, hce_bar] with x hx1 hx2
  simp only [Pi.zero_apply] at hx1 hx2 ⊢
  change P[fun z ↦ innerSL ℝ (omegaBar ω z) (cF z) |
      MeasurableSpace.comap Y inferInstance] x =
    innerSL ℝ (P[omegaBar ω | MeasurableSpace.comap Y inferInstance] x) (cF x) at hx1
  rw [hx1, hx2]
  simp

/-- Exact conditional variance formula for `(2 / √α) * ⟪omegaBar ω, F ∘ Y⟫`:
`𝔼[Var[(2 / √α) * ⟪omegaBar ω, F (Y ·)⟫ | Y]] = (4 σ² / (α K)) * (1 + (K - 1) ρ) * 𝔼[‖F(Y)‖²]`. -/
theorem integral_condVarGiven_inner_omegaBar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n K : ℕ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {σ ρ α : ℝ} (hRand : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hY : Measurable Y) {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : Measurable F) (hFY : MemLp (F ∘ Y) 2 P) (hα : 0 < α) :
    ∫ x, Var[fun z ↦ (2 / √α) * ⟪omegaBar ω z, F (Y z)⟫_ℝ; P |
        MeasurableSpace.comap Y inferInstance] x ∂P =
      (4 * σ ^ 2 / (α * (K : ℝ))) * (1 + ((K : ℝ) - 1) * ρ) * ∫ x, ‖F (Y x)‖ ^ 2 ∂P := by
  have := hRand.isProbabilityMeasure
  let T : Ω → ℝ := fun x ↦ (2 / √α) * ⟪omegaBar ω x, F (Y x)⟫_ℝ
  have hce0 : P[T | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 :=
    condExp_inner_omegaBar_ae_eq_zero hRand hY hF hFY
  have hvar_eq :
      ∫ x, Var[T; P | MeasurableSpace.comap Y inferInstance] x ∂P = ∫ x, T x ^ 2 ∂P := by
    rw [integral_condVar hY.comap_le T]
    refine integral_congr_ae ?_
    filter_upwards [hce0] with x hx
    simp only [Pi.zero_apply] at hx
    rw [hx, sub_zero]
  have hbar_coord (i : Fin n) : MemLp (fun x ↦ omegaBar ω x i) 2 P := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      hRand.memLp_omegaBar.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hFY_coord (i : Fin n) : MemLp (fun x ↦ F (Y x) i) 2 P := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      hFY.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hint_bar_ij (i j : Fin n) : Integrable (fun x ↦ omegaBar ω x i * omegaBar ω x j) P :=
    (hbar_coord i).integrable_mul (hbar_coord j)
  have hint_FY_ij (i j : Fin n) : Integrable (fun x ↦ F (Y x) i * F (Y x) j) P :=
    (hFY_coord i).integrable_mul (hFY_coord j)
  have hind_ij (i j : Fin n) :
      IndepFun (fun x ↦ omegaBar ω x i * omegaBar ω x j) (fun x ↦ F (Y x) i * F (Y x) j) P := by
    have h1 : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ v i * v j) :=
      (EuclideanSpace.proj i).continuous.measurable.mul
        (EuclideanSpace.proj j).continuous.measurable
    have h2 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ F y i * F y j) :=
      ((EuclideanSpace.proj i).continuous.measurable.comp hF).mul
        ((EuclideanSpace.proj j).continuous.measurable.comp hF)
    exact (indepFun_omegaBar_data hRand).comp h1 h2
  have hint_prod (i j : Fin n) :
      Integrable (fun x ↦ (omegaBar ω x i * omegaBar ω x j) * (F (Y x) i * F (Y x) j)) P :=
    (hind_ij i j).integrable_mul (hint_bar_ij i j) (hint_FY_ij i j)
  have hmean_bar (i : Fin n) : ∫ x, omegaBar ω x i ∂P = 0 := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (hRand.memLp_omegaBar.integrable one_le_two)
    change ∫ x, omegaBar ω x i ∂P = (∫ x, omegaBar ω x ∂P) i at hproj
    rw [hproj, integral_omegaBar hRand]
    simp
  have hcov_bar (i j : Fin n) :
      ∫ x, omegaBar ω x i * omegaBar ω x j ∂P =
        if i = j then (σ ^ 2 / K) * (1 + (K - 1) * ρ) else 0 := by
    have hcov := covariance_eq_sub (hbar_coord i) (hbar_coord j)
    rw [covariance_coord_omegaBar hRand i j, hmean_bar i, hmean_bar j, mul_zero, sub_zero] at hcov
    exact hcov.symm
  have hT_exp :
      (fun x ↦ T x ^ 2) =
        fun x ↦ (4 / α) * ∑ i : Fin n, ∑ j : Fin n,
          (omegaBar ω x i * omegaBar ω x j) * (F (Y x) i * F (Y x) j) := by
    ext x
    have h2 : (2 / √α) ^ 2 = 4 / α := by
      rw [div_pow, Real.sq_sqrt hα.le]
      norm_num
    have hinner : ⟪omegaBar ω x, F (Y x)⟫_ℝ = ∑ i : Fin n, omegaBar ω x i * F (Y x) i := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    change ((2 / √α) * ⟪omegaBar ω x, F (Y x)⟫_ℝ) ^ 2 = _
    rw [mul_pow, h2, hinner, sq (∑ i : Fin n, _), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hvar_eq, hT_exp, integral_const_mul]
  have hsum_int :
      ∫ x, (∑ i : Fin n, ∑ j : Fin n,
          (omegaBar ω x i * omegaBar ω x j) * (F (Y x) i * F (Y x) j)) ∂P =
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ x, (omegaBar ω x i * omegaBar ω x j) * (F (Y x) i * F (Y x) j) ∂P := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hint_prod i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j
  rw [hsum_int]
  have hterm_eq (i j : Fin n) :
      ∫ x, (omegaBar ω x i * omegaBar ω x j) * (F (Y x) i * F (Y x) j) ∂P =
        (if i = j then (σ ^ 2 / K) * (1 + (K - 1) * ρ) else 0) *
          ∫ x, F (Y x) i * F (Y x) j ∂P := by
    rw [(hind_ij i j).integral_fun_mul_eq_mul_integral
      (hint_bar_ij i j).aestronglyMeasurable (hint_FY_ij i j).aestronglyMeasurable]
    change (∫ x, omegaBar ω x i * omegaBar ω x j ∂P) * (∫ x, F (Y x) i * F (Y x) j ∂P) = _
    rw [hcov_bar i j]
  simp_rw [hterm_eq]
  have hdiag :
      ∑ i : Fin n, ∑ j : Fin n,
          (if i = j then (σ ^ 2 / K) * (1 + (K - 1) * ρ) else 0) *
            ∫ x, F (Y x) i * F (Y x) j ∂P =
        ((σ ^ 2 / K) * (1 + (K - 1) * ρ)) * ∫ x, ‖F (Y x)‖ ^ 2 ∂P := by
    have hinner (i : Fin n) :
        ∑ j : Fin n, (if i = j then (σ ^ 2 / K) * (1 + (K - 1) * ρ) else 0) *
            ∫ x, F (Y x) i * F (Y x) j ∂P =
          ((σ ^ 2 / K) * (1 + (K - 1) * ρ)) * ∫ x, F (Y x) i ^ 2 ∂P := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
      simp [sq]
    simp_rw [hinner, ← Finset.mul_sum,
      ← integral_finsetSum Finset.univ fun i _ ↦ (hFY_coord i).integrable_sq]
    congr 2
    ext x
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hdiag]
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hRand.k_pos.ne'
  field_simp [hα.ne', hK]

end CondVarTools

end Papers.arxiv_2608_08089
