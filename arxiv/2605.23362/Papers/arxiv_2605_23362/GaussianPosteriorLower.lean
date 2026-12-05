module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23362.GaussianKnownUpper
public import Papers.arxiv_2605_23362.GaussianLikelihood

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Gaussian Posterior Disintegration and Global In-Expectation Lower Bounds (Lemma G.1, Theorem F.6)

Formalizes Lemma G.1 (`\label{lem:gaussian-posterior}`, `907Proof-Gaussian.tex:87-93, 160-193`)
and Theorem F.6 (`\label{thm:gaussian-global-exp-lower}`, `906Gaussian.tex:113-124`) of
`arXiv:2605.23362v1` under standard Lean axioms:

1. **Exact Gaussian posterior**: under the isotropic prior
   `𝒩(0, λ² I_K)`, the posterior law of `s` given `h` is the diagonal product Gaussian
   `gaussPosteriorMeasure λ σ h` with precision `λ⁻² + ∑_j N_{k,j}(h) / σ_{k,j}^2`, proven via
   `gaussPosterior_bayes_eq` and `gaussPriorRunDisintegration`.
2. **Posterior mean optimality & Gaussian `ℓ_p` norm lower bounds**:
   `integral_lp_error_ge_centered` and `integral_lp_rpow_ge_centered` (via symmetric midpoint
   inequality without multivariate Jensen), paired with `le_integral_piLp_stdGaussian_mul` and
   `integral_piLp_rpow_stdGaussian_mul`.
3. **Theorem F.6**: both unconditional `∫⁻`
   (`gaussian_global_exp_lower_lintegral`, `gaussian_global_moment_lower_lintegral`) and Bochner
   `∫` (`gaussian_global_exp_lower_integral`, `gaussian_global_moment_lower_integral`) minimax
   lower bounds matching Theorem F.7 up to universal constants (`√(2 / π)` and `m_p`).

## Source correspondence

- `907Proof-Gaussian.tex`: `postPrec`, `postMean`, `postVar`,
  `gaussPosteriorMeasure`, `gaussPosteriorKernel`, `gaussPosterior_bayes_eq`.
- `906Gaussian.tex`:
  `gaussian_global_exp_lower_lintegral`, `gaussian_global_exp_lower_integral`,
  `gaussian_global_moment_lower_lintegral`, `gaussian_global_moment_lower_integral`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Isotropic Gaussian prior, posterior law, and Bayes
disintegration -/

/-- Isotropic Gaussian prior `𝒩(0, λ² I_K)` on `Fin K → ℝ`. -/
noncomputable def gaussPriorMeasure (K : ℕ) (lam : ℝ) : Measure (Fin K → ℝ) :=
  Measure.pi fun _ : Fin K ↦ gaussianReal 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam))

instance instIsProbabilityMeasureGaussPrior (K : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (gaussPriorMeasure K lam) := by
  rw [gaussPriorMeasure]; infer_instance

/-- Coordinate-`k` posterior Fisher precision `λ⁻² + ∑_j N_{k,j}(h) / σ_{k,j}^2`. -/
noncomputable def postPrec (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ)
    (h : Hist K J T) (k : Fin K) : ℝ :=
  (lam ^ 2)⁻¹ + gaussCoordPrec σ h k

lemma postPrec_nonneg (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ) (h : Hist K J T)
    (k : Fin K) : 0 ≤ postPrec lam σ h k :=
  add_nonneg (inv_nonneg.mpr (sq_nonneg lam)) (gaussCoordPrec_nonneg σ h k)

lemma postPrec_pos {lam : ℝ} (hlam : 0 < lam) {K J T : ℕ} (σ : Fin K → Fin J → ℝ)
    (h : Hist K J T) (k : Fin K) : 0 < postPrec lam σ h k :=
  add_pos_of_pos_of_nonneg (inv_pos.mpr (sq_pos_of_pos hlam)) (gaussCoordPrec_nonneg σ h k)

lemma measurable_postPrec (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ) (k : Fin K) :
    Measurable fun h : Hist K J T ↦ postPrec lam σ h k :=
  measurable_const.add (measurable_gaussCoordPrec σ k)

/-- Coordinate-`k` posterior mean `ℐ_k(h)⁻¹ * ∑_{i : k_i = k} x_i / σ_{k, j_i}^2`. -/
noncomputable def postMean (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ)
    (h : Hist K J T) (k : Fin K) : ℝ :=
  (postPrec lam σ h k)⁻¹ * gaussCoordWeightedSum σ h k

lemma measurable_postMean (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ) (k : Fin K) :
    Measurable fun h : Hist K J T ↦ postMean lam σ h k :=
  (measurable_postPrec lam σ k).inv.mul (measurable_gaussCoordWeightedSum σ k)

/-- Coordinate-`k` posterior variance `(ℐ_k(h))⁻¹` as `ℝ≥0`. -/
noncomputable def postVar (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ)
    (h : Hist K J T) (k : Fin K) : ℝ≥0 :=
  ⟨(postPrec lam σ h k)⁻¹, inv_nonneg.mpr (postPrec_nonneg lam σ h k)⟩

@[simp]
lemma coe_postVar (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ)
    (h : Hist K J T) (k : Fin K) :
    (postVar lam σ h k : ℝ) = (postPrec lam σ h k)⁻¹ := by
  rw [postVar]; rfl

lemma postVar_ne_zero {lam : ℝ} (hlam : 0 < lam) {K J T : ℕ} (σ : Fin K → Fin J → ℝ)
    (h : Hist K J T) (k : Fin K) : postVar lam σ h k ≠ 0 := by
  intro heq
  exact inv_ne_zero (postPrec_pos hlam σ h k).ne' (congrArg NNReal.toReal heq)

lemma measurable_postVar (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ) (k : Fin K) :
    Measurable fun h : Hist K J T ↦ postVar lam σ h k :=
  (measurable_postPrec lam σ k).inv.subtype_mk

/-- Closed-form diagonal Gaussian posterior `𝒩(μ(h), ℐ(h)⁻¹)` on `Fin K → ℝ`. -/
noncomputable def gaussPosteriorMeasure (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ)
    (h : Hist K J T) : Measure (Fin K → ℝ) :=
  Measure.pi fun k : Fin K ↦ gaussianReal (postMean lam σ h k) (postVar lam σ h k)

instance instIsProbabilityMeasureGaussPosterior (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ)
    (h : Hist K J T) : IsProbabilityMeasure (gaussPosteriorMeasure lam σ h) := by
  rw [gaussPosteriorMeasure]; infer_instance

/-- Marginal trajectory likelihood factor `∏_k √((postVar k) / λ²) * exp((1/2) ℐ_k μ_k²)`
relating `∫_s dP_s/dP_0(h) dπ_λ(s)` to the prior marginal over `Q₀`. -/
noncomputable def gaussTrajMarginalFactor (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ)
    (h : Hist K J T) : ℝ :=
  ∏ k : Fin K, √((postVar lam σ h k : ℝ) / lam ^ 2) *
    Real.exp ((1 / 2 : ℝ) * postPrec lam σ h k * (postMean lam σ h k) ^ 2)

lemma gaussTrajMarginalFactor_nonneg (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ)
    (h : Hist K J T) : 0 ≤ gaussTrajMarginalFactor lam σ h :=
  Finset.prod_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

lemma measurable_gaussTrajMarginalFactor (lam : ℝ) {K J T : ℕ} (σ : Fin K → Fin J → ℝ) :
    Measurable (gaussTrajMarginalFactor lam σ : Hist K J T → ℝ) := by
  unfold gaussTrajMarginalFactor
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
  have hv : Measurable fun h : Hist K J T ↦ (postVar lam σ h k : ℝ) :=
    measurable_subtype_coe.comp (measurable_postVar lam σ k)
  exact ((hv.div_const (lam ^ 2)).sqrt).mul
    (((measurable_const.mul (measurable_postPrec lam σ k)).mul
      ((measurable_postMean lam σ k).pow_const 2)).exp)

private lemma coord_complete_square_pdf {lam : ℝ} (hlam : 0 < lam) {K J T : ℕ}
    (σ : Fin K → Fin J → ℝ) (h : Hist K J T) (s : Fin K → ℝ) (k : Fin K) :
    gaussianPDFReal 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam)) (s k) *
        Real.exp (s k * gaussCoordWeightedSum σ h k -
          (1 / 2 : ℝ) * gaussCoordPrec σ h k * (s k) ^ 2) =
      (√((postVar lam σ h k : ℝ) / lam ^ 2) *
          Real.exp ((1 / 2 : ℝ) * postPrec lam σ h k * (postMean lam σ h k) ^ 2)) *
        gaussianPDFReal (postMean lam σ h k) (postVar lam σ h k) (s k) := by
  let I : ℝ := postPrec lam σ h k
  let μ : ℝ := postMean lam σ h k
  let v : ℝ := (postVar lam σ h k : ℝ)
  have hI_pos : 0 < I := postPrec_pos hlam σ h k
  have hv_eq : v = I⁻¹ := coe_postVar lam σ h k
  have hv_pos : 0 < v := by rw [hv_eq]; exact inv_pos.mpr hI_pos
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hIμ : I * μ = gaussCoordWeightedSum σ h k := by
    dsimp [I, μ, postMean]; exact mul_inv_cancel_left₀ hI_pos.ne' _
  have hsqrt_id : (√(2 * Real.pi * lam ^ 2))⁻¹ =
      √(v / lam ^ 2) * (√(2 * Real.pi * v))⁻¹ := by
    rw [Real.sqrt_div hv_pos.le,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      Real.sqrt_sq hlam.le]
    have hs2pi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hsv : 0 < √v := Real.sqrt_pos.mpr hv_pos
    field_simp [hs2pi.ne', hlam.ne', hsv.ne']
  have hexp_id : -(s k - 0) ^ 2 / (2 * lam ^ 2) +
      (s k * gaussCoordWeightedSum σ h k - (1 / 2 : ℝ) * gaussCoordPrec σ h k * (s k) ^ 2) =
      (1 / 2 : ℝ) * I * μ ^ 2 + (-(s k - μ) ^ 2 / (2 * v)) := by
    rw [← hIμ, hv_eq, show -(s k - μ) ^ 2 / (2 * I⁻¹) = -(1 / 2 : ℝ) * I * (s k - μ) ^ 2 by
      field_simp [hI_pos.ne']]
    have hP : gaussCoordPrec σ h k = I - (lam ^ 2)⁻¹ := by dsimp [I, postPrec]; ring
    rw [hP]
    field_simp [hlam2_pos.ne']
    ring
  simp only [gaussianPDFReal_def]
  change (√(2 * Real.pi * lam ^ 2))⁻¹ * Real.exp (-(s k - 0) ^ 2 / (2 * lam ^ 2)) *
      Real.exp (s k * gaussCoordWeightedSum σ h k -
        (1 / 2 : ℝ) * gaussCoordPrec σ h k * (s k) ^ 2) =
    √(v / lam ^ 2) * Real.exp ((1 / 2 : ℝ) * I * μ ^ 2) *
      ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(s k - μ) ^ 2 / (2 * v)))
  rw [mul_assoc, ← Real.exp_add, hexp_id, Real.exp_add, hsqrt_id]
  ring

private lemma prod_gaussPriorPDF_mul_exp {lam : ℝ} (hlam : 0 < lam) {K J T : ℕ}
    (σ : Fin K → Fin J → ℝ) (h : Hist K J T) (s : Fin K → ℝ) :
    (∏ k : Fin K, gaussianPDF 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam)) (s k)) *
        ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h)) =
      ENNReal.ofReal (gaussTrajMarginalFactor lam σ h) *
        ∏ k : Fin K, gaussianPDF (postMean lam σ h k) (postVar lam σ h k) (s k) := by
  have hpdf_eq : ∀ k, gaussianPDF 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam)) (s k) =
      ENNReal.ofReal (gaussianPDFReal 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam)) (s k)) :=
    fun _ ↦ rfl
  have hpost_eq : ∀ k, gaussianPDF (postMean lam σ h k) (postVar lam σ h k) (s k) =
      ENNReal.ofReal (gaussianPDFReal (postMean lam σ h k) (postVar lam σ h k) (s k)) :=
    fun _ ↦ rfl
  simp_rw [hpdf_eq, hpost_eq]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ ↦ gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussTrajMarginalFactor_nonneg lam σ h)]
  congr 1
  rw [gaussPrefixLogLik_zero_eq, Real.exp_sum, ← Finset.prod_mul_distrib, gaussTrajMarginalFactor,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ coord_complete_square_pdf hlam σ h s k

private lemma pi_gaussianReal_eq_withDensity_gaussianPDF {K : ℕ} (m : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (hv : ∀ k, v k ≠ 0) :
    Measure.pi (fun k ↦ gaussianReal (m k) (v k)) =
      (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)).withDensity
        (fun s ↦ ∏ k : Fin K, gaussianPDF (m k) (v k) (s k)) := by
  have hfac : (fun k : Fin K ↦ gaussianReal (m k) (v k)) =
      fun k ↦ (volume : Measure ℝ).withDensity (gaussianPDF (m k) (v k)) :=
    funext fun k ↦ gaussianReal_of_var_ne_zero (m k) (hv k)
  rw [hfac]
  exact @TauCeti.pi_withDensity (Fin K) _ (fun _ ↦ ℝ) _ (fun _ ↦ (volume : Measure ℝ)) _
    (fun k ↦ gaussianPDF (m k) (v k)) (fun k ↦ measurable_gaussianPDF (m k) (v k))
    (fun k ↦ by rw [← gaussianReal_of_var_ne_zero (m k) (hv k)]; infer_instance)

private lemma lintegral_gaussPosterior_factor {lam : ℝ} (hlam : 0 < lam) {K J T : ℕ}
    (σ : Fin K → Fin J → ℝ) (h : Hist K J T)
    {Φ : (Fin K → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ s, Φ s * ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h))
        ∂(gaussPriorMeasure K lam) =
      ENNReal.ofReal (gaussTrajMarginalFactor lam σ h) *
        ∫⁻ s, Φ s ∂(gaussPosteriorMeasure lam σ h) := by
  have hv₀ : NNReal.mk (lam ^ 2) (sq_nonneg lam) ≠ 0 := by
    intro heq; exact pow_ne_zero 2 hlam.ne' (congrArg NNReal.toReal heq)
  have hprior_dens : gaussPriorMeasure K lam =
      (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)).withDensity
        (fun s ↦ ∏ k : Fin K, gaussianPDF 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam)) (s k)) :=
    pi_gaussianReal_eq_withDensity_gaussianPDF (fun _ ↦ 0)
      (fun _ ↦ NNReal.mk (lam ^ 2) (sq_nonneg lam)) (fun _ ↦ hv₀)
  have hpost_dens : gaussPosteriorMeasure lam σ h =
      (Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)).withDensity
        (fun s ↦ ∏ k : Fin K, gaussianPDF (postMean lam σ h k) (postVar lam σ h k) (s k)) :=
    pi_gaussianReal_eq_withDensity_gaussianPDF (postMean lam σ h) (postVar lam σ h)
      (postVar_ne_zero hlam σ h)
  have hm_prior : Measurable (fun s : Fin K → ℝ ↦
      ∏ k : Fin K, gaussianPDF 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam)) (s k)) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_gaussianPDF _ _).comp (measurable_pi_apply k)
  have hm_post : Measurable (fun s : Fin K → ℝ ↦
      ∏ k : Fin K, gaussianPDF (postMean lam σ h k) (postVar lam σ h k) (s k)) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_gaussianPDF _ _).comp (measurable_pi_apply k)
  have hm_exp : Measurable (fun s : Fin K → ℝ ↦
      ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h))) :=
    ((measurable_gaussPrefixLogLik_uncurry σ 0).comp
      (measurable_id.prodMk measurable_const)).exp.ennreal_ofReal
  have hm_int1 : Measurable (fun s : Fin K → ℝ ↦
      Φ s * ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h))) := hΦ.mul hm_exp
  rw [hprior_dens, lintegral_withDensity_eq_lintegral_mul _ hm_prior hm_int1,
    hpost_dens, lintegral_withDensity_eq_lintegral_mul _ hm_post hΦ,
    ← lintegral_const_mul _ (hm_post.mul hΦ)]
  simp only [Pi.mul_apply]
  refine lintegral_congr fun s ↦ ?_
  have h1 : (∏ k : Fin K, gaussianPDF 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam)) (s k)) *
      (Φ s * ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h))) =
      Φ s * ((∏ k : Fin K, gaussianPDF 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam)) (s k)) *
        ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h))) := by ring
  rw [h1, prod_gaussPriorPDF_mul_exp hlam σ h s]
  ring

/-- Posterior Markov kernel `h ↦ gaussPosteriorMeasure lam σ h`. -/
noncomputable def gaussPosteriorKernel (T : ℕ) {lam : ℝ} (hlam : 0 < lam) {K J : ℕ}
    (σ : Fin K → Fin J → ℝ) : Kernel (Hist K J T) (Fin K → ℝ) where
  toFun h := gaussPosteriorMeasure lam σ h
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    classical
    let νvol : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ (volume : Measure ℝ)
    have hfun : (fun h : Hist K J T ↦ gaussPosteriorMeasure lam σ h A) =
        fun h ↦ ∫⁻ s : Fin K → ℝ,
          (if s ∈ A then ∏ k : Fin K, gaussianPDF (postMean lam σ h k) (postVar lam σ h k) (s k)
            else 0) ∂νvol := by
      funext h
      have hdens := pi_gaussianReal_eq_withDensity_gaussianPDF (postMean lam σ h) (postVar lam σ h)
        (postVar_ne_zero hlam σ h)
      rw [gaussPosteriorMeasure, hdens, withDensity_apply _ hA, ← lintegral_indicator hA]
      exact lintegral_congr fun s ↦ by by_cases hs : s ∈ A <;> simp [hs]
    rw [hfun]
    have hm : Measurable (fun p : (Fin K → ℝ) × Hist K J T ↦
        if p.1 ∈ A then
          ∏ k : Fin K, gaussianPDF (postMean lam σ p.2 k) (postVar lam σ p.2 k) (p.1 k)
        else 0) := by
      refine Measurable.ite (measurable_fst hA) (Finset.measurable_prod Finset.univ fun k _ ↦ ?_)
        measurable_const
      exact measurable_uncurry_gaussianPDF.comp
        (((measurable_postMean lam σ k).comp measurable_snd).prodMk
          (((measurable_postVar lam σ k).comp measurable_snd).prodMk
            ((measurable_pi_apply k).comp measurable_fst)))
    exact hm.lintegral_prod_left'

@[simp]
lemma gaussPosteriorKernel_apply (T : ℕ) {lam : ℝ} (hlam : 0 < lam) {K J : ℕ}
    (σ : Fin K → Fin J → ℝ) (h : Hist K J T) :
    gaussPosteriorKernel T hlam σ h = gaussPosteriorMeasure lam σ h := by
  rw [gaussPosteriorKernel]; rfl

instance instIsMarkovKernelGaussPosteriorKernel (T : ℕ) {lam : ℝ} (hlam : 0 < lam) {K J : ℕ}
    (σ : Fin K → Fin J → ℝ) : IsMarkovKernel (gaussPosteriorKernel T hlam σ) where
  isProbabilityMeasure h := by rw [gaussPosteriorKernel_apply]; infer_instance

private lemma measurable_lintegral_gaussPosterior {lam : ℝ} (hlam : 0 < lam) {K J T : ℕ}
    (σ : Fin K → Fin J → ℝ) {F : (Fin K → ℝ) → (Hist K J T × (Fin K → ℝ)) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun ω : Hist K J T × (Fin K → ℝ) ↦
      ∫⁻ s, F s ω ∂(gaussPosteriorMeasure lam σ ω.1) := by
  let κ : Kernel (Hist K J T × (Fin K → ℝ)) (Fin K → ℝ) :=
    (gaussPosteriorKernel T hlam σ).comap Prod.fst measurable_fst
  have hm_swap : Measurable (Function.uncurry fun (ω : Hist K J T × (Fin K → ℝ))
      (s : Fin K → ℝ) ↦ F s ω) := hF.comp measurable_swap
  have hm := hm_swap.lintegral_kernel_prod_right' (κ := κ)
  simpa [κ, Kernel.comap_apply, gaussPosteriorKernel_apply] using hm

/-- **Bayes disintegration for `runMeasure`**: for any
nonnegative measurable `Φ`, the `π_λ`-averaged `runMeasure` expectation equals the `R₀`-expectation
tilted by `gaussTrajMarginalFactor` of the conditional `gaussPosteriorMeasure` expectation. -/
theorem gaussPriorRunDisintegration {lam : ℝ} (hlam : 0 < lam) {K J T : ℕ}
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    {Φ : (Fin K → ℝ) → (Hist K J T × (Fin K → ℝ)) → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ s, (∫⁻ ω, Φ s ω ∂(runMeasure alg (gaussianScoreEnv s σ)))
        ∂(gaussPriorMeasure K lam) =
      ∫⁻ ω, ENNReal.ofReal (gaussTrajMarginalFactor lam σ ω.1) *
          (∫⁻ s, Φ s ω ∂(gaussPosteriorMeasure lam σ ω.1))
        ∂(runMeasure alg (gaussianScoreEnv 0 σ)) := by
  let R₀ := runMeasure alg (gaussianScoreEnv 0 σ)
  let π := gaussPriorMeasure K lam
  have hm_lik : Measurable (fun p : (Fin K → ℝ) × (Hist K J T × (Fin K → ℝ)) ↦
      ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 p.1 p.2.1))) :=
    ((measurable_gaussPrefixLogLik_uncurry σ 0).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).exp.ennreal_ofReal
  have hm_prod : Measurable (Function.uncurry fun s ω ↦
      Φ s ω * ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s ω.1))) :=
    hΦ.mul hm_lik
  have hrhs_step : ∀ s : Fin K → ℝ,
      ∫⁻ ω, Φ s ω ∂(runMeasure alg (gaussianScoreEnv s σ)) =
        ∫⁻ ω, Φ s ω * ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s ω.1)) ∂R₀ := fun s ↦ by
    have hmΦ : Measurable (fun ω : Hist K J T × (Fin K → ℝ) ↦ Φ s ω) :=
      hΦ.comp (measurable_const.prodMk measurable_id)
    have hm_lik_s : Measurable (fun ω : Hist K J T × (Fin K → ℝ) ↦
        ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s ω.1))) :=
      ((measurable_gaussPrefixLogLik σ 0 s).comp measurable_fst).exp.ennreal_ofReal
    rw [runMeasure_gaussianScoreEnv_eq_withDensity alg hσ 0 s,
      lintegral_withDensity_eq_lintegral_mul _ hm_lik_s hmΦ]
    simp only [Pi.mul_apply]
    exact lintegral_congr fun ω ↦ mul_comm _ _
  simp_rw [hrhs_step]
  rw [lintegral_lintegral_swap hm_prod.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  exact lintegral_gaussPosterior_factor hlam σ ω.1
    (hΦ.comp (measurable_id.prodMk measurable_const))

/-- **Lemma G.1 (`\label{lem:gaussian-posterior}`, `907Proof-Gaussian.tex:87-93`)**:
under the prior `s ∼ 𝒩(0, λ² I_K)`, the marginal trajectory measure
`marginalTraj = Q₀.withDensity (ENNReal.ofReal ∘ gaussTrajMarginalFactor)` is a probability
measure, and swapping `(s, h)` in the joint law `π_λ ⊗ₘ gaussTrajKernel` equals
`marginalTraj ⊗ₘ gaussPosteriorKernel`, i.e., `s ∣ h ∼ 𝒩(μ(h), ℐ(h)⁻¹)`. -/
theorem gaussPosterior_bayes_eq {lam : ℝ} (hlam : 0 < lam) {K J T : ℕ}
    (alg : SequentialAlgorithm K J T) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) :
    let Q₀ := trajMeasure alg (gaussianScoreEnv 0 σ)
    let marg := Q₀.withDensity fun h ↦ ENNReal.ofReal (gaussTrajMarginalFactor lam σ h)
    IsProbabilityMeasure marg ∧
      ((gaussPriorMeasure K lam) ⊗ₘ gaussTrajKernel alg hσ).map Prod.swap =
        marg ⊗ₘ gaussPosteriorKernel T hlam σ := by
  intro Q₀ marg
  have hm_fac : Measurable fun h : Hist K J T ↦ ENNReal.ofReal (gaussTrajMarginalFactor lam σ h) :=
    (measurable_gaussTrajMarginalFactor lam σ).ennreal_ofReal
  have hm_lik : Measurable (Function.uncurry fun (s : Fin K → ℝ) (h : Hist K J T) ↦
      ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h))) :=
    (measurable_gaussPrefixLogLik_uncurry σ 0).exp.ennreal_ofReal
  have hmarg_univ : marg Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 := lintegral_lintegral_swap (μ := gaussPriorMeasure K lam) (ν := Q₀) hm_lik.aemeasurable
    have hlhs : ∫⁻ s, (∫⁻ h, ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h)) ∂Q₀)
        ∂(gaussPriorMeasure K lam) = 1 := by
      have h_eq : ∀ s : Fin K → ℝ,
          ∫⁻ h, ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h)) ∂Q₀ = 1 := fun s ↦ by
        have hdens := trajMeasure_gaussianScoreEnv_eq_withDensity alg hσ 0 s
        calc ∫⁻ h, ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h)) ∂Q₀
            = (Q₀.withDensity fun h ↦ ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h)))
                Set.univ := by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          _ = (trajMeasure alg (gaussianScoreEnv s σ)) Set.univ := by rw [← hdens]
          _ = 1 := measure_univ
      simp_rw [h_eq, lintegral_one, measure_univ]
    have hrhs : ∀ h : Hist K J T,
        ∫⁻ s, ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h)) ∂(gaussPriorMeasure K lam) =
          ENNReal.ofReal (gaussTrajMarginalFactor lam σ h) := fun h ↦ by
      have hl := lintegral_gaussPosterior_factor hlam σ h (Φ := fun _ ↦ 1) measurable_const
      simpa [measure_univ] using hl
    rw [← hlhs, h1]
    exact lintegral_congr fun h ↦ (hrhs h).symm
  have hmarg_prob : IsProbabilityMeasure marg := ⟨hmarg_univ⟩
  refine ⟨hmarg_prob, ?_⟩
  ext S hS
  rw [Measure.map_apply measurable_swap hS,
    Measure.compProd_apply (measurable_swap hS),
    Measure.compProd_apply hS]
  have h_traj : ∀ s : Fin K → ℝ,
      gaussTrajKernel alg hσ s (Prod.mk s ⁻¹' (Prod.swap ⁻¹' S)) =
        ∫⁻ h, S.indicator 1 (h, s) * ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h)) ∂Q₀ :=
    fun s ↦ by
      rw [gaussTrajKernel_apply, trajMeasure_gaussianScoreEnv_eq_withDensity alg hσ 0 s,
        withDensity_apply _ (measurable_prodMk_left (measurable_swap hS)), ← lintegral_indicator
          (measurable_prodMk_left (measurable_swap hS))]
      refine lintegral_congr fun h ↦ ?_
      by_cases hs : (h, s) ∈ S <;> simp [hs]
  have h_post : ∀ h : Hist K J T,
      gaussPosteriorKernel T hlam σ h (Prod.mk h ⁻¹' S) =
        ∫⁻ s : Fin K → ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h, s)
          ∂gaussPosteriorMeasure lam σ h := fun h ↦ by
    rw [gaussPosteriorKernel_apply, ← setLIntegral_one (Prod.mk h ⁻¹' S),
      ← lintegral_indicator (measurable_prodMk_left hS)]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : (h, s) ∈ S <;> simp [hs]
  simp_rw [h_traj, h_post]
  have hm_ind : Measurable (Function.uncurry fun (s : Fin K → ℝ) (h : Hist K J T) ↦
      S.indicator 1 (h, s) * ENNReal.ofReal (Real.exp (gaussPrefixLogLik σ 0 s h))) :=
    ((measurable_indicator_const_iff 1).mpr hS).comp measurable_swap |>.mul hm_lik
  have hm_fib : Measurable fun h : Hist K J T ↦
      ∫⁻ s : Fin K → ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h, s) ∂gaussPosteriorMeasure lam σ h := by
    have hmeq : (fun h : Hist K J T ↦
          ∫⁻ s : Fin K → ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h, s)
            ∂gaussPosteriorMeasure lam σ h) =
        fun h ↦ ∫⁻ s : Fin K → ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h, s)
          ∂(gaussPosteriorKernel T hlam σ h) := by
      funext h; rw [gaussPosteriorKernel_apply]
    rw [hmeq]
    exact Measurable.lintegral_kernel_prod_right' (κ := gaussPosteriorKernel T hlam σ)
      ((measurable_indicator_const_iff 1).mpr hS)
  rw [lintegral_lintegral_swap hm_ind.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul Q₀ hm_fac hm_fib]
  simp only [Pi.mul_apply]
  refine lintegral_congr fun h ↦ ?_
  have hfac := lintegral_gaussPosterior_factor hlam σ h
    (Φ := fun s ↦ S.indicator 1 (h, s))
    (((measurable_indicator_const_iff 1).mpr hS).comp (measurable_const.prodMk measurable_id))
  rw [hfac]
  rfl

/-! ### 2. Posterior mean optimality & Gaussian `ℓ_p` norm lower bounds -/

private lemma pi_gaussianReal_map_add {K : ℕ} (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    (Measure.pi fun k ↦ gaussianReal 0 (v k)).map (fun z : Fin K → ℝ ↦ m + z) =
      Measure.pi fun k ↦ gaussianReal (m k) (v k) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm : Measurable (fun z : Fin K → ℝ ↦ m + z) := measurable_const.add measurable_id
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : Fin K → ℝ ↦ m + z) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k ↦ (fun x : ℝ ↦ m k + x) ⁻¹' s k := by
    ext z; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmk : Measurable (fun x : ℝ ↦ m k + x) := measurable_const.add measurable_id
  conv_rhs =>
    rw [← zero_add (m k), ← gaussianReal_map_const_add (m k), Measure.map_apply hmk (hs k)]

private lemma pi_gaussianReal_map_neg {K : ℕ} (v : Fin K → ℝ≥0) :
    (Measure.pi fun k ↦ gaussianReal 0 (v k)).map (fun z : Fin K → ℝ ↦ -z) =
      Measure.pi fun k ↦ gaussianReal 0 (v k) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : Fin K → ℝ ↦ -z) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k ↦ (fun x : ℝ ↦ -x) ⁻¹' s k := by
    ext z; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hneg := gaussianReal_map_neg (μ := 0) (v := v k)
  rw [neg_zero] at hneg
  have hm_neg : Measurable (fun x : ℝ ↦ -x) := measurable_neg
  conv_rhs => rw [← hneg, Measure.map_apply hm_neg (hs k)]

private lemma pi_gaussianReal_map_mul {K : ℕ} (u : Fin K → ℝ) :
    (Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)).map
        (fun g k ↦ u k * g k) =
      Measure.pi fun k ↦ gaussianReal 0 (NNReal.mk ((u k) ^ 2) (sq_nonneg (u k))) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm : Measurable (fun g : Fin K → ℝ ↦ fun k ↦ u k * g k) :=
    measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun g : Fin K → ℝ ↦ fun k ↦ u k * g k) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k ↦ (fun x : ℝ ↦ u k * x) ⁻¹' s k := by
    ext g; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmul := gaussianReal_map_const_mul (μ := 0) (v := 1) (u k)
  rw [mul_zero, mul_one] at hmul
  have hmk : Measurable (fun x : ℝ ↦ u k * x) := measurable_const.mul measurable_id
  conv_rhs => rw [← hmul, Measure.map_apply hmk (hs k)]

private lemma centered_lp_norm_le_avg {K : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (u z : Fin K → ℝ) :
    ‖WithLp.toLp p z‖ ≤ (‖WithLp.toLp p (u - z)‖ + ‖WithLp.toLp p (u + z)‖) / 2 := by
  have hdiff : WithLp.toLp p ((2 : ℝ) • z) = WithLp.toLp p (u + z) - WithLp.toLp p (u - z) := by
    ext k; simp; ring
  have htri := norm_sub_le (WithLp.toLp p (u + z)) (WithLp.toLp p (u - z))
  rw [← hdiff, show WithLp.toLp p ((2 : ℝ) • z) = (2 : ℝ) • WithLp.toLp p z from rfl,
    norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
  linarith

private lemma centered_lp_rpow_le_avg {K : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u z : Fin K → ℝ) :
    ‖WithLp.toLp p z‖ ^ p.toReal ≤
      (‖WithLp.toLp p (u - z)‖ ^ p.toReal + ‖WithLp.toLp p (u + z)‖ ^ p.toReal) / 2 := by
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr_nn : 0 ≤ p.toReal := by positivity
  have h1 := Real.rpow_le_rpow (norm_nonneg _) (centered_lp_norm_le_avg p u z) hr_nn
  have hconv := (convexOn_rpow hr1).2 (Set.mem_Ici.mpr (norm_nonneg (WithLp.toLp p (u - z))))
    (Set.mem_Ici.mpr (norm_nonneg (WithLp.toLp p (u + z))))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine h1.trans (le_trans (le_of_eq ?_) (hconv.trans_eq ?_))
  · simp only [smul_eq_mul]; ring_nf
  · simp only [smul_eq_mul]; ring

/-- Posterior mean optimality for `‖·‖_p` under a centered Gaussian error model (`0` vs `s_hat`).
-/
lemma integral_lp_error_ge_centered {K : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (m : Fin K → ℝ) (v : Fin K → ℝ≥0) (s_hat : Fin K → ℝ)
    (hint : Integrable (fun s ↦ ‖WithLp.toLp p (s_hat - s)‖)
      (Measure.pi fun k ↦ gaussianReal (m k) (v k))) :
    ∫ z, ‖WithLp.toLp p z‖ ∂(Measure.pi fun k ↦ gaussianReal 0 (v k)) ≤
      ∫ s, ‖WithLp.toLp p (s_hat - s)‖ ∂(Measure.pi fun k ↦ gaussianReal (m k) (v k)) := by
  let G : Measure (Fin K → ℝ) := Measure.pi fun k ↦ gaussianReal 0 (v k)
  let M : Measure (Fin K → ℝ) := Measure.pi fun k ↦ gaussianReal (m k) (v k)
  let u : Fin K → ℝ := s_hat - m
  have hm_norm : Measurable (fun w : Fin K → ℝ ↦ ‖WithLp.toLp p w‖) := measurable_piLp_norm p
  have hG_add : G.map (fun z ↦ m + z) = M := pi_gaussianReal_map_add m v
  have hG_neg : G.map (fun z ↦ -z) = G := pi_gaussianReal_map_neg v
  have hm_add_m : Measurable (fun z : Fin K → ℝ ↦ m + z) := measurable_const.add measurable_id
  have hm_sub_s : Measurable (fun s : Fin K → ℝ ↦ ‖WithLp.toLp p (s_hat - s)‖) :=
    hm_norm.comp (measurable_const.sub measurable_id)
  have hm_sub_u : Measurable (fun z : Fin K → ℝ ↦ ‖WithLp.toLp p (u - z)‖) :=
    hm_norm.comp (measurable_const.sub measurable_id)
  have hm_add_u : Measurable (fun z : Fin K → ℝ ↦ ‖WithLp.toLp p (u + z)‖) :=
    hm_norm.comp (measurable_const.add measurable_id)
  have hsub_int : Integrable (fun z ↦ ‖WithLp.toLp p (u - z)‖) G := by
    have hint_map : Integrable (fun s ↦ ‖WithLp.toLp p (s_hat - s)‖) (G.map (fun z ↦ m + z)) := by
      dsimp [M] at hint; rwa [hG_add]
    have hint1 : Integrable (fun z ↦ ‖WithLp.toLp p (s_hat - (m + z))‖) G :=
      (integrable_map_measure (g := fun s ↦ ‖WithLp.toLp p (s_hat - s)‖)
        (f := fun z ↦ m + z) hm_sub_s.aestronglyMeasurable hm_add_m.aemeasurable).mp hint_map
    simpa [u, sub_sub] using hint1
  have hadd_int : Integrable (fun z ↦ ‖WithLp.toLp p (u + z)‖) G := by
    have hint_map : Integrable (fun y ↦ ‖WithLp.toLp p (u - y)‖) (G.map (fun z ↦ -z)) := by
      rwa [hG_neg]
    have hint1 : Integrable (fun z ↦ ‖WithLp.toLp p (u - (-z))‖) G :=
      (integrable_map_measure (g := fun y ↦ ‖WithLp.toLp p (u - y)‖)
        (f := fun z ↦ -z) hm_sub_u.aestronglyMeasurable measurable_neg.aemeasurable).mp hint_map
    simpa [sub_neg_eq_add] using hint1
  have hz_int : Integrable (fun z ↦ ‖WithLp.toLp p z‖) G :=
    ((hsub_int.add hadd_int).div_const 2).mono' hm_norm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact centered_lp_norm_le_avg p u z)
  have havg_eq : ∫ z, ‖WithLp.toLp p (u + z)‖ ∂G = ∫ z, ‖WithLp.toLp p (u - z)‖ ∂G := by
    calc ∫ z, ‖WithLp.toLp p (u + z)‖ ∂G
        = ∫ z, ‖WithLp.toLp p (u + z)‖ ∂(G.map fun z ↦ -z) := by rw [hG_neg]
      _ = ∫ z, ‖WithLp.toLp p (u + (-z))‖ ∂G :=
          integral_map (f := fun z ↦ ‖WithLp.toLp p (u + z)‖) (φ := fun z ↦ -z)
            measurable_neg.aemeasurable hm_add_u.aestronglyMeasurable
      _ = ∫ z, ‖WithLp.toLp p (u - z)‖ ∂G :=
          integral_congr_ae (ae_of_all _ fun z ↦ by simp [sub_eq_add_neg])
  have hpost_eq : ∫ s, ‖WithLp.toLp p (s_hat - s)‖ ∂M = ∫ z, ‖WithLp.toLp p (u - z)‖ ∂G := by
    calc ∫ s, ‖WithLp.toLp p (s_hat - s)‖ ∂M
        = ∫ s, ‖WithLp.toLp p (s_hat - s)‖ ∂(G.map fun z ↦ m + z) := by rw [hG_add]
      _ = ∫ z, ‖WithLp.toLp p (s_hat - (m + z))‖ ∂G :=
          integral_map (f := fun s ↦ ‖WithLp.toLp p (s_hat - s)‖) (φ := fun z ↦ m + z)
            hm_add_m.aemeasurable hm_sub_s.aestronglyMeasurable
      _ = ∫ z, ‖WithLp.toLp p (u - z)‖ ∂G :=
          integral_congr_ae (ae_of_all _ fun z ↦ by simp [u, sub_sub])
  have hle : ∫ z, ‖WithLp.toLp p z‖ ∂G ≤
      ∫ z, (‖WithLp.toLp p (u - z)‖ + ‖WithLp.toLp p (u + z)‖) / 2 ∂G :=
    integral_mono hz_int ((hsub_int.add hadd_int).div_const 2) (centered_lp_norm_le_avg p u)
  rw [integral_div, integral_add hsub_int hadd_int, havg_eq] at hle
  linarith

/-- Posterior mean optimality for `‖·‖_p^p` (`1 ≤ p < ∞`) under a centered Gaussian error model.
-/
lemma integral_lp_rpow_ge_centered {K : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (m : Fin K → ℝ) (v : Fin K → ℝ≥0) (s_hat : Fin K → ℝ)
    (hint : Integrable (fun s ↦ ‖WithLp.toLp p (s_hat - s)‖ ^ p.toReal)
      (Measure.pi fun k ↦ gaussianReal (m k) (v k))) :
    ∫ z, ‖WithLp.toLp p z‖ ^ p.toReal ∂(Measure.pi fun k ↦ gaussianReal 0 (v k)) ≤
      ∫ s, ‖WithLp.toLp p (s_hat - s)‖ ^ p.toReal
        ∂(Measure.pi fun k ↦ gaussianReal (m k) (v k)) := by
  let G : Measure (Fin K → ℝ) := Measure.pi fun k ↦ gaussianReal 0 (v k)
  let M : Measure (Fin K → ℝ) := Measure.pi fun k ↦ gaussianReal (m k) (v k)
  let u : Fin K → ℝ := s_hat - m
  have hm_pow : Measurable (fun w : Fin K → ℝ ↦ ‖WithLp.toLp p w‖ ^ p.toReal) :=
    (measurable_piLp_norm p).pow_const p.toReal
  have hG_add : G.map (fun z ↦ m + z) = M := pi_gaussianReal_map_add m v
  have hG_neg : G.map (fun z ↦ -z) = G := pi_gaussianReal_map_neg v
  have hm_add_m : Measurable (fun z : Fin K → ℝ ↦ m + z) := measurable_const.add measurable_id
  have hm_sub_s : Measurable (fun s : Fin K → ℝ ↦ ‖WithLp.toLp p (s_hat - s)‖ ^ p.toReal) :=
    hm_pow.comp (measurable_const.sub measurable_id)
  have hm_sub_u : Measurable (fun z : Fin K → ℝ ↦ ‖WithLp.toLp p (u - z)‖ ^ p.toReal) :=
    hm_pow.comp (measurable_const.sub measurable_id)
  have hm_add_u : Measurable (fun z : Fin K → ℝ ↦ ‖WithLp.toLp p (u + z)‖ ^ p.toReal) :=
    hm_pow.comp (measurable_const.add measurable_id)
  have hsub_int : Integrable (fun z ↦ ‖WithLp.toLp p (u - z)‖ ^ p.toReal) G := by
    have hint_map : Integrable (fun s ↦ ‖WithLp.toLp p (s_hat - s)‖ ^ p.toReal)
        (G.map (fun z ↦ m + z)) := by
      dsimp [M] at hint; rwa [hG_add]
    have hint1 : Integrable (fun z ↦ ‖WithLp.toLp p (s_hat - (m + z))‖ ^ p.toReal) G :=
      (integrable_map_measure (g := fun s ↦ ‖WithLp.toLp p (s_hat - s)‖ ^ p.toReal)
        (f := fun z ↦ m + z) hm_sub_s.aestronglyMeasurable hm_add_m.aemeasurable).mp hint_map
    simpa [u, sub_sub] using hint1
  have hadd_int : Integrable (fun z ↦ ‖WithLp.toLp p (u + z)‖ ^ p.toReal) G := by
    have hint_map : Integrable (fun y ↦ ‖WithLp.toLp p (u - y)‖ ^ p.toReal)
        (G.map (fun z ↦ -z)) := by
      rwa [hG_neg]
    have hint1 : Integrable (fun z ↦ ‖WithLp.toLp p (u - (-z))‖ ^ p.toReal) G :=
      (integrable_map_measure (g := fun y ↦ ‖WithLp.toLp p (u - y)‖ ^ p.toReal)
        (f := fun z ↦ -z) hm_sub_u.aestronglyMeasurable measurable_neg.aemeasurable).mp hint_map
    simpa [sub_neg_eq_add] using hint1
  have hz_int : Integrable (fun z ↦ ‖WithLp.toLp p z‖ ^ p.toReal) G :=
    ((hsub_int.add hadd_int).div_const 2).mono' hm_pow.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact centered_lp_rpow_le_avg p hp u z)
  have havg_eq : ∫ z, ‖WithLp.toLp p (u + z)‖ ^ p.toReal ∂G =
      ∫ z, ‖WithLp.toLp p (u - z)‖ ^ p.toReal ∂G := by
    calc ∫ z, ‖WithLp.toLp p (u + z)‖ ^ p.toReal ∂G
        = ∫ z, ‖WithLp.toLp p (u + z)‖ ^ p.toReal ∂(G.map fun z ↦ -z) := by rw [hG_neg]
      _ = ∫ z, ‖WithLp.toLp p (u + (-z))‖ ^ p.toReal ∂G :=
          integral_map (f := fun z ↦ ‖WithLp.toLp p (u + z)‖ ^ p.toReal) (φ := fun z ↦ -z)
            measurable_neg.aemeasurable hm_add_u.aestronglyMeasurable
      _ = ∫ z, ‖WithLp.toLp p (u - z)‖ ^ p.toReal ∂G :=
          integral_congr_ae (ae_of_all _ fun z ↦ by simp [sub_eq_add_neg])
  have hpost_eq : ∫ s, ‖WithLp.toLp p (s_hat - s)‖ ^ p.toReal ∂M =
      ∫ z, ‖WithLp.toLp p (u - z)‖ ^ p.toReal ∂G := by
    calc ∫ s, ‖WithLp.toLp p (s_hat - s)‖ ^ p.toReal ∂M
        = ∫ s, ‖WithLp.toLp p (s_hat - s)‖ ^ p.toReal ∂(G.map fun z ↦ m + z) := by rw [hG_add]
      _ = ∫ z, ‖WithLp.toLp p (s_hat - (m + z))‖ ^ p.toReal ∂G :=
          integral_map (f := fun s ↦ ‖WithLp.toLp p (s_hat - s)‖ ^ p.toReal) (φ := fun z ↦ m + z)
            hm_add_m.aemeasurable hm_sub_s.aestronglyMeasurable
      _ = ∫ z, ‖WithLp.toLp p (u - z)‖ ^ p.toReal ∂G :=
          integral_congr_ae (ae_of_all _ fun z ↦ by simp [u, sub_sub])
  have hle : ∫ z, ‖WithLp.toLp p z‖ ^ p.toReal ∂G ≤
      ∫ z, (‖WithLp.toLp p (u - z)‖ ^ p.toReal + ‖WithLp.toLp p (u + z)‖ ^ p.toReal) / 2 ∂G :=
    integral_mono hz_int ((hsub_int.add hadd_int).div_const 2) (centered_lp_rpow_le_avg p hp u)
  rw [integral_div, integral_add hsub_int hadd_int, havg_eq] at hle
  linarith

private lemma integral_abs_rpow_eval_stdGaussian {K : ℕ} (k : Fin K) {r : ℝ} (_hr : 0 ≤ r) :
    ∫ g : Fin K → ℝ, |g k| ^ r ∂(Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)) =
      stdGaussianAbsMoment r := by
  let G : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)
  have hmp := measurePreserving_eval (fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)) k
  have hm : Measurable fun x : ℝ ↦ |x| ^ r := continuous_abs.measurable.pow_const r
  have h1 : ∫ x, |x| ^ r ∂(gaussianReal 0 1) = ∫ g : Fin K → ℝ, |g k| ^ r ∂G := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map (f := fun x : ℝ ↦ |x| ^ r) (φ := fun g : Fin K → ℝ ↦ g k)
      (measurable_pi_apply k).aemeasurable hm.aestronglyMeasurable
  rw [← h1, stdGaussianAbsMoment_def]

private lemma integrable_piLp_stdGaussian_mul {K : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Fin K → ℝ) :
    Integrable (fun g : Fin K → ℝ ↦ ‖WithLp.toLp p (fun k ↦ u k * g k)‖)
      (Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  let G : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)
  have hm : Measurable (fun g : Fin K → ℝ ↦ ‖WithLp.toLp p (fun k ↦ u k * g k)‖) :=
    (measurable_piLp_norm p).comp
      (measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k))
  have hm_abs : Measurable fun x : ℝ ↦ |x| := continuous_abs.measurable
  have hdom : Integrable (fun g : Fin K → ℝ ↦ ∑ k : Fin K, |u k| * |g k|) G := by
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)) k
    have hi : Integrable (fun x : ℝ ↦ |x|) (G.map (Function.eval k)) := by
      rw [hmp.map_eq]
      simpa using integrable_rpow_abs_gaussianReal 0 1 zero_le_one
    exact ((integrable_map_measure (μ := G) (g := fun x : ℝ ↦ |x|) (f := Function.eval k)
      hm_abs.aestronglyMeasurable (measurable_pi_apply k).aemeasurable).mp hi).const_mul |u k|
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hsum : WithLp.toLp p (fun k ↦ u k * g k) =
      ∑ k : Fin K, PiLp.single p k (u k * g k) := by
    ext k; simp
  rw [hsum]
  exact (norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_mul])

/-- `E_{g ∼ 𝒩(0, I_K)}[‖u ⊙ g‖_p] ≥ √(2 / π) ‖u‖_p` for all `p ∈ [1, ∞]` and `u ≥ 0`. -/
lemma le_integral_piLp_stdGaussian_mul {K : ℕ} [NeZero K] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {u : Fin K → ℝ} (hu : ∀ k, 0 < u k) :
    √(2 / Real.pi) * ‖WithLp.toLp p u‖ ≤
      ∫ g : Fin K → ℝ, ‖WithLp.toLp p (fun k ↦ u k * g k)‖
        ∂(Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  let G : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)
  have hm1 : stdGaussianAbsMoment 1 = √(2 / Real.pi) := by
    rw [stdGaussianAbsMoment_eq_gamma zero_le_one]
    norm_num [Real.Gamma_one]
    rw [← Real.sqrt_eq_rpow]
  have hm_abs : Measurable fun x : ℝ ↦ |x| := continuous_abs.measurable
  have hint_g : ∀ k : Fin K, Integrable (fun g : Fin K → ℝ ↦ |g k|) G := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)) k
    have hi : Integrable (fun x : ℝ ↦ |x|) (G.map (Function.eval k)) := by
      rw [hmp.map_eq]
      simpa using integrable_rpow_abs_gaussianReal 0 1 zero_le_one
    exact (integrable_map_measure (μ := G) (g := fun x : ℝ ↦ |x|) (f := Function.eval k)
      hm_abs.aestronglyMeasurable (measurable_pi_apply k).aemeasurable).mp hi
  have hg_one : ∀ k : Fin K, ∫ g : Fin K → ℝ, |g k| ∂G = √(2 / Real.pi) := fun k ↦ by
    simpa [hm1] using integral_abs_rpow_eval_stdGaussian k zero_le_one
  have hint_norm := integrable_piLp_stdGaussian_mul p u
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [PiLp.norm_eq_ciSup, ← Finset.sup'_univ_eq_ciSup]
    rw [Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ by
      rw [Real.norm_of_nonneg (hu k).le]]
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    rw [hk₀]
    have hle := integral_mono ((hint_g k₀).const_mul (u k₀)) hint_norm fun g ↦ by
      have hc := PiLp.norm_apply_le (WithLp.toLp ⊤ (fun k ↦ u k * g k)) k₀
      change ‖u k₀ * g k₀‖ ≤ ‖WithLp.toLp ⊤ (fun k ↦ u k * g k)‖ at hc
      rwa [Real.norm_eq_abs, abs_mul, abs_of_pos (hu k₀)] at hc
    rw [integral_const_mul, hg_one k₀, mul_comm] at hle
    exact hle
  · have hp1 : 1 ≤ p := Fact.out
    rcases eq_or_lt_of_le hp1 with rfl | hp_gt1
    · have heq : (fun g : Fin K → ℝ ↦ ‖WithLp.toLp 1 (fun k ↦ u k * g k)‖) =
          fun g ↦ ∑ k : Fin K, u k * |g k| := funext fun g ↦ by
        rw [PiLp.norm_eq_of_L1]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, abs_of_pos (hu k)]
      rw [heq, integral_finsetSum Finset.univ fun k _ ↦ (hint_g k).const_mul (u k)]
      simp_rw [integral_const_mul, hg_one, ← Finset.sum_mul, mul_comm _ (√(2 / Real.pi))]
      rw [PiLp.norm_eq_of_L1]
      refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
        simp [Real.norm_of_nonneg (hu k).le]))
    · let r : ℝ := p.toReal
      have hr1 : 1 < r := by simpa [r] using ENNReal.toReal_strict_mono hp_top hp_gt1
      let q : ℝ := r / (r - 1)
      have hconj : r.HolderConjugate q :=
        Real.holderConjugate_iff.mpr ⟨hr1, by dsimp [q]; field_simp; ring⟩
      have hnorm_pos : 0 < ‖WithLp.toLp p u‖ := by
        rw [norm_pos_iff]; intro h0
        have := congrArg (fun x : PiLp p (fun _ : Fin K ↦ ℝ) ↦ x 0) h0
        exact (hu 0).ne' this
      have hnorm_r : ‖WithLp.toLp p u‖ ^ r = ∑ k : Fin K, (u k) ^ r := by
        rw [PiLp.norm_eq_sum (by positivity : 0 < r), ← Real.rpow_mul
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel (by positivity : r ≠ 0), Real.rpow_one]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_of_nonneg (hu k).le]
      let v : Fin K → ℝ := fun k ↦ (u k) ^ (r - 1)
      have hv_q : (∑ k : Fin K, (v k) ^ q) ^ (1 / q) = ‖WithLp.toLp p u‖ ^ (r - 1) := by
        have hsum_q : ∑ k : Fin K, (v k) ^ q = ‖WithLp.toLp p u‖ ^ r := by
          rw [hnorm_r]
          exact Finset.sum_congr rfl fun k _ ↦ by
            dsimp [v]; rw [← Real.rpow_mul (hu k).le]; congr 1; dsimp [q]; field_simp
        rw [hsum_q, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; dsimp [q]; field_simp
      have hpt : ∀ g : Fin K → ℝ,
          ∑ k : Fin K, (u k) ^ r * |g k| ≤
            ‖WithLp.toLp p (fun k ↦ u k * g k)‖ * ‖WithLp.toLp p u‖ ^ (r - 1) := fun g ↦ by
        have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
          (f := fun k ↦ u k * |g k|) (g := v) hconj
          (fun k _ ↦ mul_nonneg (hu k).le (abs_nonneg _))
          (fun k _ ↦ Real.rpow_nonneg (hu k).le _)
        have hL : ∑ k : Fin K, u k * |g k| * v k = ∑ k : Fin K, (u k) ^ r * |g k| :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp [v]
            rw [mul_right_comm, show u k * (u k) ^ (r - 1) = (u k) ^ (1 : ℝ) * (u k) ^ (r - 1) by
              rw [Real.rpow_one], ← Real.rpow_add (hu k), show (1 : ℝ) + (r - 1) = r by ring]
        have hR1 : (∑ k : Fin K, (u k * |g k|) ^ r) ^ (1 / r) =
            ‖WithLp.toLp p (fun k ↦ u k * g k)‖ := by
          rw [PiLp.norm_eq_sum (by positivity : 0 < r)]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hu k)]
        rwa [hL, hR1, hv_q] at hh
      have hint_lhs : Integrable (fun g : Fin K → ℝ ↦ ∑ k : Fin K, (u k) ^ r * |g k|) G :=
        integrable_finsetSum Finset.univ fun k _ ↦ (hint_g k).const_mul ((u k) ^ r)
      have hint_rhs : Integrable (fun g : Fin K → ℝ ↦
          ‖WithLp.toLp p (fun k ↦ u k * g k)‖ * ‖WithLp.toLp p u‖ ^ (r - 1)) G :=
        hint_norm.mul_const _
      have hint_ineq := integral_mono hint_lhs hint_rhs hpt
      rw [integral_finsetSum Finset.univ fun k _ ↦ (hint_g k).const_mul ((u k) ^ r)] at hint_ineq
      simp_rw [integral_const_mul, hg_one, ← Finset.sum_mul, ← hnorm_r,
        integral_mul_const] at hint_ineq
      have hpow_split :
          ‖WithLp.toLp p u‖ ^ r = ‖WithLp.toLp p u‖ * ‖WithLp.toLp p u‖ ^ (r - 1) := by
        conv_lhs => rw [show r = 1 + (r - 1) by ring]
        rw [Real.rpow_add hnorm_pos, Real.rpow_one]
      rw [hpow_split, mul_assoc] at hint_ineq
      exact le_of_mul_le_mul_right (by linarith [hint_ineq])
        (Real.rpow_pos_of_pos hnorm_pos (r - 1))

/-- Exact `E_{g ∼ 𝒩(0, I_K)}[‖u ⊙ g‖_p^p] = (m_p ‖u‖_p)^p` for `1 ≤ p < ∞`. -/
lemma integral_piLp_rpow_stdGaussian_mul {K : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Fin K → ℝ) :
    ∫ g : Fin K → ℝ, ‖WithLp.toLp p (fun k ↦ u k * g k)‖ ^ p.toReal
        ∂(Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)) =
      (gaussianMomentConst p.toReal * ‖WithLp.toLp p u‖) ^ p.toReal := by
  let G : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr_pos : 0 < p.toReal := by linarith
  have heq : (fun g : Fin K → ℝ ↦ ‖WithLp.toLp p (fun k ↦ u k * g k)‖ ^ p.toReal) =
      fun g ↦ ∑ k : Fin K, |u k| ^ p.toReal * |g k| ^ p.toReal := funext fun g ↦ by
    rw [PiLp.norm_eq_sum hr_pos, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hm_pow : Measurable fun x : ℝ ↦ |x| ^ p.toReal := continuous_abs.measurable.pow_const _
  have hint_g : ∀ k : Fin K, Integrable (fun g : Fin K → ℝ ↦ |g k| ^ p.toReal) G := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)) k
    have hi : Integrable (fun x : ℝ ↦ |x| ^ p.toReal) (G.map (Function.eval k)) := by
      rw [hmp.map_eq]; exact integrable_rpow_abs_gaussianReal 0 1 hr_pos.le
    exact (integrable_map_measure (μ := G) (g := fun x : ℝ ↦ |x| ^ p.toReal) (f := Function.eval k)
      hm_pow.aestronglyMeasurable (measurable_pi_apply k).aemeasurable).mp hi
  have hmc_nn : 0 ≤ gaussianMomentConst p.toReal := by
    rw [gaussianMomentConst_def]
    exact Real.rpow_nonneg (stdGaussianAbsMoment_pos hr_pos.le).le _
  rw [heq, integral_finsetSum Finset.univ fun k _ ↦ (hint_g k).const_mul (|u k| ^ p.toReal)]
  simp_rw [integral_const_mul]
  have hsum_eq : (∑ k : Fin K, |u k| ^ p.toReal * ∫ g : Fin K → ℝ, |g k| ^ p.toReal ∂G) =
      (∑ k : Fin K, |u k| ^ p.toReal) * stdGaussianAbsMoment p.toReal := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_abs_rpow_eval_stdGaussian k hr_pos.le]
  rw [hsum_eq, Real.mul_rpow hmc_nn (norm_nonneg _), gaussianMomentConst_def,
    ← Real.rpow_mul (stdGaussianAbsMoment_pos hr_pos.le).le,
    one_div_mul_cancel hr_pos.ne', Real.rpow_one,
    PiLp.norm_eq_sum hr_pos, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hr_pos.ne', Real.rpow_one, mul_comm]
  simp [Real.norm_eq_abs]

/-! ### 3. Theorem F.6: Global In-Expectation Minimax Lower Bounds -/

private lemma postVar_piLp_ge_optimal {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {lam B : ℝ} (hlam : 0 < lam) (hB : 0 < B) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j)
    {c : Fin J → ℝ} (hc : ∀ j, 0 < c j) {h : Hist K J T} (hh : totalCost c h ≤ B) :
    let B_lam : ℝ := B + (lam ^ 2)⁻¹ * ∑ k : Fin K, minCostVar σ c k
    √(optimalAllocObj p σ c / B_lam) ≤
      ‖WithLp.toLp p (fun k : Fin K ↦ √(postVar lam σ h k : ℝ))‖ := by
  intro B_lam
  have hB_lam_pos : 0 < B_lam := by
    have : 0 ≤ (lam ^ 2)⁻¹ * ∑ k : Fin K, minCostVar σ c k :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg lam))
        (Finset.sum_nonneg fun k _ ↦ (minCostVar_pos hσ hc k).le)
    linarith
  let m : Fin K → ℝ := minCostVar σ c
  have hm_pos : ∀ k, 0 < m k := minCostVar_pos hσ hc
  let b : Fin K → ℝ := fun k ↦ ∑ j : Fin J, c j * (pullCount h k j : ℝ)
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j).le (Nat.cast_nonneg _)
  have hb_sum : ∑ k : Fin K, b k ≤ B := by rwa [← totalCost_eq_sum_pairs c h]
  let ω : Fin K → Fin J → ℝ := fun k j ↦
    if j = optimalJudge σ c k then (b k + (lam ^ 2)⁻¹ * m k) / B_lam else 0
  have hω_mem : ω ∈ knapsackSimplex K J := by
    rw [mem_knapsackSimplex_iff]
    refine ⟨fun k j ↦ ?_, ?_⟩
    · dsimp [ω]; split_ifs
      · exact div_nonneg (add_nonneg (hb_nn k) (mul_nonneg (inv_nonneg.mpr (sq_nonneg lam))
          (hm_pos k).le)) hB_lam_pos.le
      · exact le_rfl
    have hrow : ∀ k : Fin K, ∑ j : Fin J, ω k j = (b k + (lam ^ 2)⁻¹ * m k) / B_lam := fun k ↦ by
      rw [Finset.sum_eq_single (optimalJudge σ c k)]
      · simp [ω]
      · intro j _ hj; simp [ω, hj]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    simp_rw [hrow, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (div_le_one hB_lam_pos).mpr (by dsimp [B_lam]; linarith)
  have hω_pos : ∀ k : Fin K, ∃ j : Fin J, 0 < ω k j := fun k ↦
    ⟨optimalJudge σ c k, by
      simp only [ω, ↓reduceIte]
      exact div_pos (add_pos_of_nonneg_of_pos (hb_nn k)
        (mul_pos (inv_pos.mpr (sq_pos_of_pos hlam)) (hm_pos k))) hB_lam_pos⟩
  have hinfo_ge : ∀ k : Fin K,
      postPrec lam σ h k ≤ B_lam * queryInfo σ c ω k := fun k ↦ by
    have hqi : queryInfo σ c ω k = (b k + (lam ^ 2)⁻¹ * m k) / (B_lam * m k) := by
      rw [queryInfo_def, Finset.sum_eq_single (optimalJudge σ c k)]
      · simp only [ω, ↓reduceIte]; rw [← minCostVar_def]; dsimp [m]; rw [div_div]
      · intro j _ hj; simp [ω, hj]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    rw [hqi, show B_lam * ((b k + (lam ^ 2)⁻¹ * m k) / (B_lam * m k)) =
        (lam ^ 2)⁻¹ + b k / m k by field_simp [hB_lam_pos.ne', (hm_pos k).ne']; ring]
    rw [postPrec]; dsimp [b, m]
    linarith [gaussCoordPrec_le_div_min hσ hc h k]
  have hcoord : ∀ k : Fin K,
      (B_lam ^ (-(1 / 2 : ℝ))) * (queryInfo σ c ω k) ^ (-(1 / 2 : ℝ)) ≤
        √(postVar lam σ h k : ℝ) := fun k ↦ by
    have hqi_pos : 0 < queryInfo σ c ω k :=
      (queryInfo_pos_iff hσ hc ((mem_knapsackSimplex_iff.mp hω_mem).1 k)).mpr (hω_pos k)
    have hI_pos : 0 < postPrec lam σ h k := postPrec_pos hlam σ h k
    rw [coe_postVar, Real.sqrt_eq_rpow, Real.inv_rpow hI_pos.le,
      ← Real.rpow_neg hI_pos.le, ← Real.mul_rpow hB_lam_pos.le hqi_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hI_pos (hinfo_ge k) (by norm_num)
  have hopt_le := optimalAllocObj_le_allocObjective (p := p) hσ hc hω_mem hω_pos
  have hnorm_le : √(allocObjective p σ c ω / B_lam) ≤
      ‖WithLp.toLp p (fun k ↦ √(postVar lam σ h k : ℝ))‖ := by
    rw [Real.sqrt_div (by rw [allocObjective_def]; exact sq_nonneg _),
      allocObjective_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow, div_eq_mul_inv,
      ← Real.rpow_neg hB_lam_pos.le, mul_comm,
      ← piLp_norm_const_mul (Real.rpow_nonneg hB_lam_pos.le _)]
    exact piLp_norm_mono fun k ↦ by
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hB_lam_pos.le _)
        (Real.rpow_nonneg (queryInfo_nonneg (fun j ↦ (hc j).le)
          ((mem_knapsackSimplex_iff.mp hω_mem).1 k)) _))]
      exact hcoord k
  exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hopt_le hB_lam_pos.le)).trans hnorm_le

/-- **Theorem F.6 (a) — Unconditional `∫⁻` form (`\label{thm:gaussian-global-exp-lower}`,
`906Gaussian.tex:117`)**: for every `p ∈ [1, ∞]` and every budget-feasible algorithm `alg`,
`√(2 / π) * √(𝒜_p*(σ, c) / B) ≤ ⨆ s, ∫⁻ ω, ‖ω.2 - s‖_p ∂(runMeasure alg (gaussianScoreEnv s σ))`.
-/
theorem gaussian_global_exp_lower_lintegral {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (alg : SequentialAlgorithm K J T) {B : ℝ} {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} (hB : 0 < B) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hcost : ∀ s : Fin K → ℝ,
      ∀ᵐ ω ∂(runMeasure alg (gaussianScoreEnv s σ)), totalCost c ω.1 ≤ B) :
    ENNReal.ofReal (√(2 / Real.pi) * √(optimalAllocObj p σ c / B)) ≤
      ⨆ s : Fin K → ℝ,
        ∫⁻ ω, ENNReal.ofReal ‖WithLp.toLp p (ω.2 - s)‖
          ∂(runMeasure alg (gaussianScoreEnv s σ)) := by
  let M_enn : ℝ≥0∞ := ⨆ s : Fin K → ℝ,
    ∫⁻ ω, ENNReal.ofReal ‖WithLp.toLp p (ω.2 - s)‖ ∂(runMeasure alg (gaussianScoreEnv s σ))
  change ENNReal.ofReal (√(2 / Real.pi) * √(optimalAllocObj p σ c / B)) ≤ M_enn
  by_cases htop : M_enn = ⊤
  · rw [htop]; exact le_top
  have hM_fin : M_enn < ⊤ := lt_top_iff_ne_top.mpr htop
  let M : ℝ := M_enn.toReal
  have hM_eq : ENNReal.ofReal M = M_enn := ENNReal.ofReal_toReal htop
  have hm_norm : Measurable (fun (s : Fin K → ℝ) (ω : Hist K J T × (Fin K → ℝ)) ↦
      ENNReal.ofReal ‖WithLp.toLp p (ω.2 - s)‖).uncurry :=
    ((measurable_piLp_norm p).comp
      ((measurable_snd.comp measurable_snd).sub measurable_fst)).ennreal_ofReal
  have h_lam : ∀ lam : ℝ, 0 < lam →
      √(2 / Real.pi) * √(optimalAllocObj p σ c /
          (B + (lam ^ 2)⁻¹ * ∑ k : Fin K, minCostVar σ c k)) ≤
        M := fun lam hlam ↦ by
    let Q₀ := trajMeasure alg (gaussianScoreEnv 0 σ)
    let marg := Q₀.withDensity fun h ↦ ENNReal.ofReal (gaussTrajMarginalFactor lam σ h)
    obtain ⟨hmarg_prob, _⟩ := gaussPosterior_bayes_eq hlam alg hσ
    let margRun := marg ⊗ₘ alg.estimator
    have _ : IsProbabilityMeasure margRun := inferInstance
    let F : (Fin K → ℝ) → (Hist K J T × (Fin K → ℝ)) → ℝ≥0∞ :=
      fun s ω ↦ ENNReal.ofReal ‖WithLp.toLp p (ω.2 - s)‖
    let innerL : (Hist K J T × (Fin K → ℝ)) → ℝ≥0∞ :=
      fun ω ↦ ∫⁻ s, F s ω ∂(gaussPosteriorMeasure lam σ ω.1)
    have hinner_meas : Measurable innerL :=
      measurable_lintegral_gaussPosterior hlam σ hm_norm
    have hdis := gaussPriorRunDisintegration hlam alg hσ hm_norm
    have hbay_le : ∫⁻ ω, innerL ω ∂margRun ≤ M_enn := by
      calc ∫⁻ ω, innerL ω ∂margRun
          = ∫⁻ h, ∫⁻ s_hat, innerL (h, s_hat) ∂(alg.estimator h) ∂marg :=
            Measure.lintegral_compProd hinner_meas
        _ = ∫⁻ h, ENNReal.ofReal (gaussTrajMarginalFactor lam σ h) *
              ∫⁻ s_hat, innerL (h, s_hat) ∂(alg.estimator h) ∂Q₀ := by
            have hm_est : Measurable fun h : Hist K J T ↦
                ∫⁻ s_hat, innerL (h, s_hat) ∂(alg.estimator h) :=
              Measurable.lintegral_kernel_prod_right' hinner_meas
            rw [lintegral_withDensity_eq_lintegral_mul Q₀
              (measurable_gaussTrajMarginalFactor lam σ).ennreal_ofReal hm_est]
            simp only [Pi.mul_apply]
        _ = ∫⁻ ω, ENNReal.ofReal (gaussTrajMarginalFactor lam σ ω.1) * innerL ω
              ∂(runMeasure alg (gaussianScoreEnv 0 σ)) := by
            symm
            have hm_prod : Measurable (fun ω : Hist K J T × (Fin K → ℝ) ↦
                ENNReal.ofReal (gaussTrajMarginalFactor lam σ ω.1) * innerL ω) :=
              (((measurable_gaussTrajMarginalFactor lam σ).comp
                measurable_fst).ennreal_ofReal).mul hinner_meas
            rw [runMeasure_def, Measure.lintegral_compProd hm_prod]
            refine lintegral_congr fun h ↦ ?_
            dsimp only
            exact lintegral_const_mul (ENNReal.ofReal (gaussTrajMarginalFactor lam σ h))
              (show Measurable fun b : Fin K → ℝ ↦ innerL (h, b) from
                hinner_meas.comp (measurable_const.prodMk measurable_id))
        _ = ∫⁻ s, (∫⁻ ω, F s ω ∂(runMeasure alg (gaussianScoreEnv s σ)))
              ∂(gaussPriorMeasure K lam) := hdis.symm
        _ ≤ ∫⁻ (_ : Fin K → ℝ), M_enn ∂(gaussPriorMeasure K lam) :=
            lintegral_mono fun s ↦ le_iSup (fun s : Fin K → ℝ ↦
              ∫⁻ ω, F s ω ∂(runMeasure alg (gaussianScoreEnv s σ))) s
        _ = M_enn := by simp
    have hae_fin : ∀ᵐ ω ∂margRun, innerL ω < ⊤ := ae_lt_top hinner_meas (hbay_le.trans_lt hM_fin).ne
    have hae_cost : ∀ᵐ ω ∂margRun, totalCost c ω.1 ≤ B := by
      have hcost0 : ∀ᵐ h ∂Q₀, totalCost c h ≤ B := by
        have hmap := fst_runMeasure alg (gaussianScoreEnv 0 σ)
        rw [Measure.fst] at hmap
        have hm0 : MeasurableSet {h : Hist K J T | totalCost c h ≤ B} :=
          measurableSet_le (measurable_totalCost c) measurable_const
        have ha1 := (ae_map_iff measurable_fst.aemeasurable hm0).mpr (hcost 0)
        rwa [hmap] at ha1
      have ha_marg : ∀ᵐ h ∂marg, totalCost c h ≤ B :=
        withDensity_absolutelyContinuous _ _ hcost0
      exact Measure.ae_compProd_of_ae_fst alg.estimator
        (measurableSet_le (measurable_totalCost c) measurable_const) ha_marg
    let B_lam : ℝ := B + (lam ^ 2)⁻¹ * ∑ k : Fin K, minCostVar σ c k
    have hpt_ae : ∀ᵐ ω ∂margRun,
        ENNReal.ofReal (√(2 / Real.pi) * √(optimalAllocObj p σ c / B_lam)) ≤ innerL ω := by
      filter_upwards [hae_fin, hae_cost] with ω hfin hω_cost
      let post := gaussPosteriorMeasure lam σ ω.1
      let m_h : Fin K → ℝ := postMean lam σ ω.1
      let v_h : Fin K → ℝ≥0 := postVar lam σ ω.1
      have hm_s : Measurable fun s : Fin K → ℝ ↦ ‖WithLp.toLp p (ω.2 - s)‖ :=
        (measurable_piLp_norm p).comp (measurable_const.sub measurable_id)
      have hint_post : Integrable (fun s : Fin K → ℝ ↦ ‖WithLp.toLp p (ω.2 - s)‖) post := by
        refine ⟨hm_s.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
        exact hfin
      have hcent := integral_lp_error_ge_centered p m_h v_h ω.2 hint_post
      let u : Fin K → ℝ := fun k ↦ √(v_h k : ℝ)
      have hu_pos : ∀ k, 0 < u k := fun k ↦
        Real.sqrt_pos.mpr (inv_pos.mpr (postPrec_pos hlam σ ω.1 k))
      let G_std : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)
      have hG_map : G_std.map (fun g k ↦ u k * g k) =
          Measure.pi fun k ↦ gaussianReal 0 (v_h k) := by
        rw [pi_gaussianReal_map_mul u]
        congr 1; funext k; congr 1
        exact Subtype.ext (by dsimp [u]; rw [Real.sq_sqrt (NNReal.coe_nonneg _)])
      have hm_mul_id : Measurable (fun g : Fin K → ℝ ↦ fun k ↦ u k * g k) :=
        measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k)
      have hmap_int : ∫ z, ‖WithLp.toLp p z‖ ∂(Measure.pi fun k ↦ gaussianReal 0 (v_h k)) =
          ∫ g, ‖WithLp.toLp p (fun k ↦ u k * g k)‖ ∂G_std := by
        rw [← hG_map]
        exact integral_map hm_mul_id.aemeasurable (measurable_piLp_norm p).aestronglyMeasurable
      have hstd_lb := le_integral_piLp_stdGaussian_mul p hu_pos
      have hopt_lb := postVar_piLp_ge_optimal (p := p) hlam hB hσ hc hω_cost
      have hcomb : √(2 / Real.pi) * √(optimalAllocObj p σ c / B_lam) ≤
          ∫ s, ‖WithLp.toLp p (ω.2 - s)‖ ∂post :=
        (mul_le_mul_of_nonneg_left hopt_lb (Real.sqrt_nonneg _)).trans
          (hstd_lb.trans (hmap_int ▸ hcent))
      change ENNReal.ofReal (√(2 / Real.pi) * √(optimalAllocObj p σ c / B_lam)) ≤
        ∫⁻ s, ENNReal.ofReal ‖WithLp.toLp p (ω.2 - s)‖ ∂post
      rw [← ofReal_integral_eq_lintegral_ofReal hint_post (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hcomb
    have hfull : ENNReal.ofReal (√(2 / Real.pi) * √(optimalAllocObj p σ c / B_lam)) ≤ M_enn := by
      calc ENNReal.ofReal (√(2 / Real.pi) * √(optimalAllocObj p σ c / B_lam))
          = ∫⁻ (_ : Hist K J T × (Fin K → ℝ)),
              ENNReal.ofReal (√(2 / Real.pi) * √(optimalAllocObj p σ c / B_lam)) ∂margRun := by
            simp
        _ ≤ ∫⁻ ω, innerL ω ∂margRun := lintegral_mono_ae hpt_ae
        _ ≤ M_enn := hbay_le
    rw [← hM_eq] at hfull
    exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp hfull
  have htend : Tendsto
      (fun lam : ℝ ↦ √(2 / Real.pi) *
        √(optimalAllocObj p σ c / (B + (lam ^ 2)⁻¹ * ∑ k : Fin K, minCostVar σ c k)))
      atTop (nhds (√(2 / Real.pi) * √(optimalAllocObj p σ c / B))) := by
    have ht1 : Tendsto (fun lam : ℝ ↦ B + (lam ^ 2)⁻¹ * ∑ k : Fin K, minCostVar σ c k)
        atTop (nhds (B + 0 * ∑ k : Fin K, minCostVar σ c k)) :=
      tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).mul
          tendsto_const_nhds)
    rw [zero_mul, add_zero] at ht1
    exact ((tendsto_const_nhds.div ht1 hB.ne').sqrt).const_mul _
  have hM_ge : √(2 / Real.pi) * √(optimalAllocObj p σ c / B) ≤ M :=
    le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun lam hlam ↦ h_lam lam (by linarith)⟩)
  rw [← hM_eq]; exact ENNReal.ofReal_le_ofReal hM_ge

/-- **Theorem F.6 (a) — Bochner `∫` form (`\label{thm:gaussian-global-exp-lower}`,
`906Gaussian.tex:117`)**. -/
theorem gaussian_global_exp_lower_integral {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (alg : SequentialAlgorithm K J T) {B : ℝ} {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} (hB : 0 < B) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hcost : ∀ s : Fin K → ℝ,
      ∀ᵐ ω ∂(runMeasure alg (gaussianScoreEnv s σ)), totalCost c ω.1 ≤ B)
    (hint : ∀ s : Fin K → ℝ,
      Integrable (fun ω ↦ ‖WithLp.toLp p (ω.2 - s)‖) (runMeasure alg (gaussianScoreEnv s σ)))
    (hbdd : BddAbove (Set.range fun s : Fin K → ℝ ↦
      ∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ∂(runMeasure alg (gaussianScoreEnv s σ)))) :
    √(2 / Real.pi) * √(optimalAllocObj p σ c / B) ≤
      ⨆ s : Fin K → ℝ,
        ∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ∂(runMeasure alg (gaussianScoreEnv s σ)) := by
  have hlin := gaussian_global_exp_lower_lintegral (p := p) alg hB hσ hc hcost
  let M : ℝ := ⨆ s : Fin K → ℝ,
    ∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ∂(runMeasure alg (gaussianScoreEnv s σ))
  have hM_nn : 0 ≤ M := le_trans (integral_nonneg fun _ ↦ norm_nonneg _) (le_ciSup hbdd 0)
  have hsup_le : (⨆ s : Fin K → ℝ, ∫⁻ ω, ENNReal.ofReal ‖WithLp.toLp p (ω.2 - s)‖
        ∂(runMeasure alg (gaussianScoreEnv s σ))) ≤ ENNReal.ofReal M := by
    refine iSup_le fun s ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint s) (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd s)
  exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp (hlin.trans hsup_le)

/-- **Theorem F.6 (b) — Unconditional `∫⁻` form (`\label{thm:gaussian-global-exp-lower}`,
`906Gaussian.tex:121`)**: for every `1 ≤ p < ∞` and every budget-feasible algorithm `alg`,
`m_p * √(𝒜_p*(σ, c) / B) ≤
  (⨆ s, ∫⁻ ω, ‖ω.2 - s‖_p^p ∂(runMeasure alg (gaussianScoreEnv s σ)))^(1/p)`.
-/
theorem gaussian_global_moment_lower_lintegral {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (alg : SequentialAlgorithm K J T) {B : ℝ}
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hB : 0 < B) (hσ : ∀ k j, 0 < σ k j)
    (hc : ∀ j, 0 < c j)
    (hcost : ∀ s : Fin K → ℝ,
      ∀ᵐ ω ∂(runMeasure alg (gaussianScoreEnv s σ)), totalCost c ω.1 ≤ B) :
    ENNReal.ofReal (gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B)) ≤
      (⨆ s : Fin K → ℝ,
        ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
          ∂(runMeasure alg (gaussianScoreEnv s σ))) ^ (1 / p.toReal) := by
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr_pos : 0 < p.toReal := by linarith
  have hmp_nn : 0 ≤ gaussianMomentConst p.toReal := by
    rw [gaussianMomentConst_def]
    exact Real.rpow_nonneg (stdGaussianAbsMoment_pos hr_pos.le).le _
  let M_enn : ℝ≥0∞ := ⨆ s : Fin K → ℝ,
    ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
      ∂(runMeasure alg (gaussianScoreEnv s σ))
  change ENNReal.ofReal (gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B)) ≤
    M_enn ^ (1 / p.toReal)
  by_cases htop : M_enn = ⊤
  · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr_pos)]; exact le_top
  have hM_fin : M_enn < ⊤ := lt_top_iff_ne_top.mpr htop
  let M : ℝ := M_enn.toReal
  have hM_eq : ENNReal.ofReal M = M_enn := ENNReal.ofReal_toReal htop
  have hm_pow : Measurable (fun (s : Fin K → ℝ) (ω : Hist K J T × (Fin K → ℝ)) ↦
      ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)).uncurry :=
    (((measurable_piLp_norm p).comp
      ((measurable_snd.comp measurable_snd).sub measurable_fst)).pow_const p.toReal).ennreal_ofReal
  have h_lam : ∀ lam : ℝ, 0 < lam →
      (gaussianMomentConst p.toReal *
        √(optimalAllocObj p σ c / (B + (lam ^ 2)⁻¹ * ∑ k : Fin K, minCostVar σ c k))) ^
          p.toReal ≤ M := fun lam hlam ↦ by
    let Q₀ := trajMeasure alg (gaussianScoreEnv 0 σ)
    let marg := Q₀.withDensity fun h ↦ ENNReal.ofReal (gaussTrajMarginalFactor lam σ h)
    obtain ⟨hmarg_prob, _⟩ := gaussPosterior_bayes_eq hlam alg hσ
    let margRun := marg ⊗ₘ alg.estimator
    have _ : IsProbabilityMeasure margRun := inferInstance
    let F : (Fin K → ℝ) → (Hist K J T × (Fin K → ℝ)) → ℝ≥0∞ :=
      fun s ω ↦ ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
    let innerL : (Hist K J T × (Fin K → ℝ)) → ℝ≥0∞ :=
      fun ω ↦ ∫⁻ s, F s ω ∂(gaussPosteriorMeasure lam σ ω.1)
    have hinner_meas : Measurable innerL :=
      measurable_lintegral_gaussPosterior hlam σ hm_pow
    have hdis := gaussPriorRunDisintegration hlam alg hσ hm_pow
    have hbay_le : ∫⁻ ω, innerL ω ∂margRun ≤ M_enn := by
      calc ∫⁻ ω, innerL ω ∂margRun
          = ∫⁻ h, ∫⁻ s_hat, innerL (h, s_hat) ∂(alg.estimator h) ∂marg :=
            Measure.lintegral_compProd hinner_meas
        _ = ∫⁻ h, ENNReal.ofReal (gaussTrajMarginalFactor lam σ h) *
              ∫⁻ s_hat, innerL (h, s_hat) ∂(alg.estimator h) ∂Q₀ := by
            have hm_est : Measurable fun h : Hist K J T ↦
                ∫⁻ s_hat, innerL (h, s_hat) ∂(alg.estimator h) :=
              Measurable.lintegral_kernel_prod_right' hinner_meas
            rw [lintegral_withDensity_eq_lintegral_mul Q₀
              (measurable_gaussTrajMarginalFactor lam σ).ennreal_ofReal hm_est]
            simp only [Pi.mul_apply]
        _ = ∫⁻ ω, ENNReal.ofReal (gaussTrajMarginalFactor lam σ ω.1) * innerL ω
              ∂(runMeasure alg (gaussianScoreEnv 0 σ)) := by
            symm
            have hm_prod : Measurable (fun ω : Hist K J T × (Fin K → ℝ) ↦
                ENNReal.ofReal (gaussTrajMarginalFactor lam σ ω.1) * innerL ω) :=
              (((measurable_gaussTrajMarginalFactor lam σ).comp
                measurable_fst).ennreal_ofReal).mul hinner_meas
            rw [runMeasure_def, Measure.lintegral_compProd hm_prod]
            refine lintegral_congr fun h ↦ ?_
            dsimp only
            exact lintegral_const_mul (ENNReal.ofReal (gaussTrajMarginalFactor lam σ h))
              (show Measurable fun b : Fin K → ℝ ↦ innerL (h, b) from
                hinner_meas.comp (measurable_const.prodMk measurable_id))
        _ = ∫⁻ s, (∫⁻ ω, F s ω ∂(runMeasure alg (gaussianScoreEnv s σ)))
              ∂(gaussPriorMeasure K lam) := hdis.symm
        _ ≤ ∫⁻ (_ : Fin K → ℝ), M_enn ∂(gaussPriorMeasure K lam) :=
            lintegral_mono fun s ↦ le_iSup (fun s : Fin K → ℝ ↦
              ∫⁻ ω, F s ω ∂(runMeasure alg (gaussianScoreEnv s σ))) s
        _ = M_enn := by simp
    have hae_fin : ∀ᵐ ω ∂margRun, innerL ω < ⊤ := ae_lt_top hinner_meas (hbay_le.trans_lt hM_fin).ne
    have hae_cost : ∀ᵐ ω ∂margRun, totalCost c ω.1 ≤ B := by
      have hcost0 : ∀ᵐ h ∂Q₀, totalCost c h ≤ B := by
        have hmap := fst_runMeasure alg (gaussianScoreEnv 0 σ)
        rw [Measure.fst] at hmap
        have hm0 : MeasurableSet {h : Hist K J T | totalCost c h ≤ B} :=
          measurableSet_le (measurable_totalCost c) measurable_const
        have ha1 := (ae_map_iff measurable_fst.aemeasurable hm0).mpr (hcost 0)
        rwa [hmap] at ha1
      exact Measure.ae_compProd_of_ae_fst alg.estimator
        (measurableSet_le (measurable_totalCost c) measurable_const)
        (withDensity_absolutelyContinuous _ _ hcost0)
    let B_lam : ℝ := B + (lam ^ 2)⁻¹ * ∑ k : Fin K, minCostVar σ c k
    have hpt_ae : ∀ᵐ ω ∂margRun,
        ENNReal.ofReal ((gaussianMomentConst p.toReal *
          √(optimalAllocObj p σ c / B_lam)) ^ p.toReal) ≤ innerL ω := by
      filter_upwards [hae_fin, hae_cost] with ω hfin hω_cost
      let post := gaussPosteriorMeasure lam σ ω.1
      let m_h : Fin K → ℝ := postMean lam σ ω.1
      let v_h : Fin K → ℝ≥0 := postVar lam σ ω.1
      have hm_s : Measurable fun s : Fin K → ℝ ↦ ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal :=
        ((measurable_piLp_norm p).comp (measurable_const.sub measurable_id)).pow_const p.toReal
      have hint_post : Integrable
          (fun s : Fin K → ℝ ↦ ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal) post := by
        refine ⟨hm_s.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hfin
      have hcent := integral_lp_rpow_ge_centered p hp m_h v_h ω.2 hint_post
      let u : Fin K → ℝ := fun k ↦ √(v_h k : ℝ)
      let G_std : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ (gaussianReal 0 1 : Measure ℝ)
      have hG_map : G_std.map (fun g k ↦ u k * g k) =
          Measure.pi fun k ↦ gaussianReal 0 (v_h k) := by
        rw [pi_gaussianReal_map_mul u]
        congr 1; funext k; congr 1
        exact Subtype.ext (by dsimp [u]; rw [Real.sq_sqrt (NNReal.coe_nonneg _)])
      have hm_mul_id : Measurable (fun g : Fin K → ℝ ↦ fun k ↦ u k * g k) :=
        measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k)
      have hmap_int : ∫ z, ‖WithLp.toLp p z‖ ^ p.toReal
            ∂(Measure.pi fun k ↦ gaussianReal 0 (v_h k)) =
          ∫ g, ‖WithLp.toLp p (fun k ↦ u k * g k)‖ ^ p.toReal ∂G_std := by
        rw [← hG_map]
        exact integral_map hm_mul_id.aemeasurable
          ((measurable_piLp_norm p).pow_const p.toReal).aestronglyMeasurable
      have hstd_eq := integral_piLp_rpow_stdGaussian_mul p hp u
      have hopt_lb := postVar_piLp_ge_optimal (p := p) hlam hB hσ hc hω_cost
      have hpow_le : (gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B_lam)) ^ p.toReal ≤
          (gaussianMomentConst p.toReal * ‖WithLp.toLp p u‖) ^ p.toReal :=
        Real.rpow_le_rpow (mul_nonneg hmp_nn (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left hopt_lb hmp_nn) hr_pos.le
      have hcomb := hpow_le.trans (hstd_eq.symm.trans_le (hmap_int ▸ hcent))
      change ENNReal.ofReal ((gaussianMomentConst p.toReal *
          √(optimalAllocObj p σ c / B_lam)) ^ p.toReal) ≤
        ∫⁻ s, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal) ∂post
      rw [← ofReal_integral_eq_lintegral_ofReal hint_post
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal hcomb
    have hfull : ENNReal.ofReal ((gaussianMomentConst p.toReal *
          √(optimalAllocObj p σ c / B_lam)) ^ p.toReal) ≤ M_enn := by
      calc ENNReal.ofReal ((gaussianMomentConst p.toReal *
            √(optimalAllocObj p σ c / B_lam)) ^ p.toReal)
          = ∫⁻ (_ : Hist K J T × (Fin K → ℝ)),
              ENNReal.ofReal ((gaussianMomentConst p.toReal *
                √(optimalAllocObj p σ c / B_lam)) ^ p.toReal) ∂margRun := by simp
        _ ≤ ∫⁻ ω, innerL ω ∂margRun := lintegral_mono_ae hpt_ae
        _ ≤ M_enn := hbay_le
    rw [← hM_eq] at hfull
    exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp hfull
  have htend : Tendsto
      (fun lam : ℝ ↦ (gaussianMomentConst p.toReal *
        √(optimalAllocObj p σ c / (B + (lam ^ 2)⁻¹ * ∑ k : Fin K, minCostVar σ c k))) ^
          p.toReal)
      atTop (nhds ((gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B)) ^ p.toReal)) := by
    have ht1 : Tendsto (fun lam : ℝ ↦ B + (lam ^ 2)⁻¹ * ∑ k : Fin K, minCostVar σ c k)
        atTop (nhds (B + 0 * ∑ k : Fin K, minCostVar σ c k)) :=
      tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).mul
          tendsto_const_nhds)
    rw [zero_mul, add_zero] at ht1
    exact ((((tendsto_const_nhds.div ht1 hB.ne').sqrt).const_mul _).rpow_const
      (Or.inr hr_pos.le))
  have hM_ge : (gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B)) ^ p.toReal ≤ M :=
    le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun lam hlam ↦ h_lam lam (by linarith)⟩)
  have hrpow := ENNReal.rpow_le_rpow (hM_eq ▸ ENNReal.ofReal_le_ofReal hM_ge)
    (one_div_nonneg.mpr hr_pos.le)
  have hL_nn : 0 ≤ gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B) :=
    mul_nonneg hmp_nn (Real.sqrt_nonneg _)
  rwa [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hL_nn _) (one_div_nonneg.mpr hr_pos.le),
    ← Real.rpow_mul hL_nn, mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hrpow

/-- **Theorem F.6 (b) — Bochner `∫` form (`\label{thm:gaussian-global-exp-lower}`,
`906Gaussian.tex:121`)**. -/
theorem gaussian_global_moment_lower_integral {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (alg : SequentialAlgorithm K J T) {B : ℝ}
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hB : 0 < B) (hσ : ∀ k j, 0 < σ k j)
    (hc : ∀ j, 0 < c j)
    (hcost : ∀ s : Fin K → ℝ,
      ∀ᵐ ω ∂(runMeasure alg (gaussianScoreEnv s σ)), totalCost c ω.1 ≤ B)
    (hint : ∀ s : Fin K → ℝ,
      Integrable (fun ω ↦ ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
        (runMeasure alg (gaussianScoreEnv s σ)))
    (hbdd : BddAbove (Set.range fun s : Fin K → ℝ ↦
      ∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal ∂(runMeasure alg (gaussianScoreEnv s σ)))) :
    gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B) ≤
      (⨆ s : Fin K → ℝ,
        ∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal
          ∂(runMeasure alg (gaussianScoreEnv s σ))) ^ (1 / p.toReal) := by
  have hr_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
  have hlin := gaussian_global_moment_lower_lintegral hp alg hB hσ hc hcost
  let M : ℝ := ⨆ s : Fin K → ℝ,
    ∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal ∂(runMeasure alg (gaussianScoreEnv s σ))
  have hM_nn : 0 ≤ M :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (le_ciSup hbdd 0)
  have hsup_le : (⨆ s : Fin K → ℝ, ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal)
        ∂(runMeasure alg (gaussianScoreEnv s σ))) ≤ ENNReal.ofReal M := by
    refine iSup_le fun s ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint s)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd s)
  have hrpow := (ENNReal.rpow_le_rpow hsup_le (one_div_nonneg.mpr hr_pos.le)).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg hM_nn (one_div_nonneg.mpr hr_pos.le))
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM_nn _)).mp (hlin.trans hrpow)

end Papers.arxiv_2605_23362
