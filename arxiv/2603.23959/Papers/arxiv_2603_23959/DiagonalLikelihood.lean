module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natesh S. Pillai, "Microergodicity implies
   orthogonality of Matérn fields on bounded domains in $\mathbb{R}^4$", arXiv:2603.23959,
   https://arxiv.org/abs/2603.23959v1. Original paper copyright (c) 2026 Natesh S. Pillai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23959.DiagonalAsymptotics
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Distributions.ComplexWick
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Diagonal Gaussian Likelihood Expansion and Score Consistency

Formalization of Section 3.2 of Natesh S. Pillai, *"Microergodicity implies orthogonality of Matérn
fields on bounded domains in $\mathbb{R}^4$"* (`arXiv:2603.23959`).

## Main declarations

* `Papers.arxiv_2603_23959.circularComplexGaussian`,
  `Papers.arxiv_2603_23959.circularComplexGaussian_def`,
  `Papers.arxiv_2603_23959.instIsProbabilityMeasureCircularComplexGaussian`,
  `Papers.arxiv_2603_23959.circularComplexGaussian_eq_withDensity`,
  `Papers.arxiv_2603_23959.hasGaussianLaw_id_circularComplexGaussian`,
  `Papers.arxiv_2603_23959.integral_id_circularComplexGaussian`,
  `Papers.arxiv_2603_23959.integral_normSq_circularComplexGaussian`,
  `Papers.arxiv_2603_23959.integral_sq_circularComplexGaussian`,
  `Papers.arxiv_2603_23959.variance_normSq_circularComplexGaussian`: centered circular complex
  Gaussian distribution `ℂ𝒩(0, v)` on `ℂ` with Lebesgue density `(π v)⁻¹ exp(-‖z‖² / v)` and
  second/fourth moment formulas.
* `Papers.arxiv_2603_23959.diagApproxLaw`, `Papers.arxiv_2603_23959.diagApproxLaw_def`,
  `Papers.arxiv_2603_23959.instIsProbabilityMeasureDiagApproxLaw`: diagonal Gaussian product
  law `𝐏^{diag}` on `shellIndexSet K₀ N → ℂ`.
* `Papers.arxiv_2603_23959.diagScore`, `Papers.arxiv_2603_23959.diagScore_def`,
  `Papers.arxiv_2603_23959.diagNormalizedScore`,
  `Papers.arxiv_2603_23959.diagNormalizedScore_def`,
  `Papers.arxiv_2603_23959.diagError`, `Papers.arxiv_2603_23959.diagError_def`: diagonal
  score `S_N`, normalized score `T_N^{diag} = L_N⁻¹ S_N`, and log-likelihood remainder `R_N`.
* `Papers.arxiv_2603_23959.diagonal_likelihood_expansion`: Radon-Nikodym log-likelihood ratio
  expansion `log (d𝐏₂^{diag} / d𝐏₁^{diag}) = S_N - L_N / 2 + R_N`, score moments, remainder
  negligibility `R_N = o_{𝐏_j^{diag}}(L_N)`, and consistency `T_N^{diag} → 0` under `𝐏₁^{diag}`
  and `T_N^{diag} → 1` under `𝐏₂^{diag}`.

## Source correspondence

* `Maternd4.tex`: Section 3.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2603_23959

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### Circular complex Gaussian distribution -/

section CircularComplexGaussian

/-- Centered circularly symmetric complex Gaussian distribution `ℂ𝒩(0, v)` on `ℂ` with total
second moment `𝔼[‖Z‖²] = v`, defined as the pushforward of `𝒩(0, v / 2) × 𝒩(0, v / 2)` under
`(x, y) ↦ x + i y`. -/
def circularComplexGaussian (v : ℝ) : Measure ℂ :=
  ((gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal)).map
    (Complex.measurableEquivRealProd).symm

/-- Definitional formula for `circularComplexGaussian`. -/
theorem circularComplexGaussian_def (v : ℝ) :
    circularComplexGaussian v =
      ((gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal)).map
        (Complex.measurableEquivRealProd).symm := by rfl

/-- `circularComplexGaussian v` is a probability measure for every `v : ℝ`. -/
instance instIsProbabilityMeasureCircularComplexGaussian (v : ℝ) :
    IsProbabilityMeasure (circularComplexGaussian v) := by
  rw [circularComplexGaussian_def]
  have : AEMeasurable (Complex.measurableEquivRealProd).symm
      ((gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal)) :=
    (Complex.measurableEquivRealProd).symm.measurable.aemeasurable
  infer_instance

/-- For `0 < v`, `circularComplexGaussian v` has Lebesgue density
`z ↦ (π * v)⁻¹ * exp (-‖z‖² / v)` on `ℂ`. -/
theorem circularComplexGaussian_eq_withDensity {v : ℝ} (hv : 0 < v) :
    circularComplexGaussian v =
      volume.withDensity
        (fun z : ℂ ↦ ENNReal.ofReal ((π * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v))) := by
  let v' : ℝ≥0 := (v / 2).toNNReal
  have hv'_coe : (v' : ℝ) = v / 2 := Real.coe_toNNReal (v / 2) (by positivity)
  have hv'_ne : v' ≠ 0 := by
    intro h
    have : (v' : ℝ) = 0 := by simp [h]
    linarith
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ gaussianPDF 0 v' p.1 * gaussianPDF 0 v' p.2
  have hg_meas : Measurable g :=
    ((measurable_gaussianPDF 0 v').comp measurable_fst).mul
      ((measurable_gaussianPDF 0 v').comp measurable_snd)
  have hprod : (gaussianReal 0 v').prod (gaussianReal 0 v') =
      (volume.prod volume).withDensity g := by
    rw [gaussianReal_of_var_ne_zero 0 hv'_ne,
      prod_withDensity (measurable_gaussianPDF 0 v') (measurable_gaussianPDF 0 v')]
  have hdens : ∀ z : ℂ, g (Complex.measurableEquivRealProd z) =
      ENNReal.ofReal ((π * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v)) := fun z ↦ by
    dsimp [g, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2v : 2 * π * (v' : ℝ) = π * v := by rw [hv'_coe]; ring
    have h2v' : 2 * (v' : ℝ) = v := by rw [hv'_coe]; ring
    have hsq : √(π * v) * √(π * v) = π * v := Real.mul_self_sqrt (by positivity)
    have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h2v, h2v', sub_zero, sub_zero]
    calc (√(π * v))⁻¹ * Real.exp (-z.re ^ 2 / v) * ((√(π * v))⁻¹ * Real.exp (-z.im ^ 2 / v))
        = ((√(π * v))⁻¹ * (√(π * v))⁻¹) *
            (Real.exp (-z.re ^ 2 / v) * Real.exp (-z.im ^ 2 / v)) := by ring
      _ = (π * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v) := by
          rw [← mul_inv, hsq, ← Real.exp_add]; congr 2; rw [← hnorm]; ring
  rw [circularComplexGaussian_def]
  change ((gaussianReal 0 v').prod (gaussianReal 0 v')).map
    (Complex.measurableEquivRealProd).symm = _
  rw [hprod, ← Measure.volume_eq_prod]
  ext s hs
  rw [Measure.map_apply (Complex.measurableEquivRealProd).symm.measurable hs,
    withDensity_apply _ ((Complex.measurableEquivRealProd).symm.measurable hs),
    withDensity_apply _ hs,
    ← (Complex.volume_preserving_equiv_real_prod.symm).setLIntegral_comp_preimage
      hs (by fun_prop : Measurable fun z : ℂ ↦
        ENNReal.ofReal ((π * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v)))]
  exact setLIntegral_congr_fun ((Complex.measurableEquivRealProd).symm.measurable hs)
    (fun p _ ↦ by simpa using hdens (Complex.measurableEquivRealProd.symm p))

/-- The identity random variable on `ℂ` has a Gaussian law under `circularComplexGaussian v`. -/
theorem hasGaussianLaw_id_circularComplexGaussian (v : ℝ) :
    HasGaussianLaw id (circularComplexGaussian v) := by
  let μ := (gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal)
  have h1 : HasGaussianLaw (Complex.equivRealProdCLM.symm ∘ id) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_equiv Complex.equivRealProdCLM.symm
  have h2 : HasGaussianLaw (Complex.measurableEquivRealProd).symm μ :=
    h1.congr (ae_of_all _ fun _ ↦ rfl)
  rw [circularComplexGaussian_def]
  exact ⟨aemeasurable_id, by rw [Measure.map_id]; exact h2.isGaussian_map⟩

/-- The mean of `circularComplexGaussian v` is `0`. -/
theorem integral_id_circularComplexGaussian (v : ℝ) :
    ∫ z : ℂ, z ∂(circularComplexGaussian v) = 0 := by
  let μ := gaussianReal 0 (v / 2).toNNReal
  rw [circularComplexGaussian_def,
    integral_map (Complex.measurableEquivRealProd).symm.measurable.aemeasurable (by fun_prop)]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (μ.prod μ) :=
    (Complex.ofRealCLM.integrable_comp
      ((memLp_id_gaussianReal 1).integrable le_rfl)).comp_fst μ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 : ℂ) * Complex.I) (μ.prod μ) :=
    ((Complex.ofRealCLM.integrable_comp
      ((memLp_id_gaussianReal 1).integrable le_rfl)).comp_snd μ).mul_const Complex.I
  have hfn : (fun p : ℝ × ℝ ↦ (Complex.measurableEquivRealProd).symm p) =
      fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    ext p; apply Complex.ext <;> simp
  rw [hfn, integral_add h1 h2, integral_mul_const, integral_fun_fst, integral_fun_snd,
    integral_complex_ofReal, integral_id_gaussianReal]
  simp

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_gaussianReal] at hvar
  simpa using hvar

/-- For `0 < v`, the expected squared modulus under `circularComplexGaussian v` is `v`. -/
theorem integral_normSq_circularComplexGaussian {v : ℝ} (hv : 0 < v) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂(circularComplexGaussian v) = v := by
  let v' : ℝ≥0 := (v / 2).toNNReal
  let μ := gaussianReal 0 v'
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := (memLp_id_gaussianReal 2).integrable_sq
  rw [circularComplexGaussian_def,
    integral_map (Complex.measurableEquivRealProd).symm.measurable.aemeasurable (by fun_prop)]
  have hfn : (fun p : ℝ × ℝ ↦ ‖(Complex.measurableEquivRealProd).symm p‖ ^ 2) =
      fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
    ext p; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hint : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (μ.prod μ) :=
    ((hsq_int.comp_fst μ).add (hsq_int.comp_snd μ)).congr (ae_of_all _ fun _ ↦ rfl)
  rw [hfn, integral_prod _ hint]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, (x ^ 2 + y ^ 2) ∂μ = x ^ 2 + (v' : ℝ) := fun x ↦ by
    rw [integral_add (integrable_const (x ^ 2)) hsq_int,
      integral_const, probReal_univ, one_smul, integral_sq_gaussianReal_zero]
  simp_rw [hinner]
  rw [integral_add hsq_int (integrable_const (v' : ℝ)),
    integral_const, probReal_univ, one_smul, integral_sq_gaussianReal_zero]
  have hv'_coe : (v' : ℝ) = v / 2 := Real.coe_toNNReal (v / 2) (by positivity)
  rw [hv'_coe]; ring

/-- The pseudo-variance `𝔼[Z²]` under `circularComplexGaussian v` is `0`. -/
theorem integral_sq_circularComplexGaussian (v : ℝ) :
    ∫ z : ℂ, z ^ 2 ∂(circularComplexGaussian v) = 0 := by
  let μ := gaussianReal 0 (v / 2).toNNReal
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := (memLp_id_gaussianReal 2).integrable_sq
  rw [circularComplexGaussian_def,
    integral_map (Complex.measurableEquivRealProd).symm.measurable.aemeasurable (by fun_prop)]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ)) (μ.prod μ) :=
    (Complex.ofRealCLM.integrable_comp
      ((hsq_int.comp_fst μ).sub (hsq_int.comp_snd μ))).congr (ae_of_all _ fun _ ↦ rfl)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ ((2 * p.1 * p.2 : ℝ) : ℂ) * Complex.I) (μ.prod μ) :=
    ((Complex.ofRealCLM.integrable_comp
      ((((memLp_id_gaussianReal 1).integrable le_rfl).mul_prod
        ((memLp_id_gaussianReal 1).integrable le_rfl)).const_mul 2)).mul_const Complex.I).congr
      (ae_of_all _ fun p ↦ by simp [mul_assoc])
  have h12 : Integrable (fun p : ℝ × ℝ ↦ ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) +
      ((2 * p.1 * p.2 : ℝ) : ℂ) * Complex.I) (μ.prod μ) := h1.add h2
  have hfn : (fun p : ℝ × ℝ ↦ ((Complex.measurableEquivRealProd).symm p) ^ 2) =
      fun p : ℝ × ℝ ↦ ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) +
        ((2 * p.1 * p.2 : ℝ) : ℂ) * Complex.I := by
    ext p; apply Complex.ext <;> simp [sq]; ring
  rw [hfn]
  change ∫ p : ℝ × ℝ, (((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) +
    ((2 * p.1 * p.2 : ℝ) : ℂ) * Complex.I) ∂(μ.prod μ) = 0
  rw [integral_prod _ h12]
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, (((x ^ 2 - y ^ 2 : ℝ) : ℂ) + ((2 * x * y : ℝ) : ℂ) * Complex.I) ∂μ =
        ((x ^ 2 - (((v / 2).toNNReal : ℝ)) : ℝ) : ℂ) := fun x ↦ by
    have hi1 : Integrable (fun y : ℝ ↦ ((x ^ 2 - y ^ 2 : ℝ) : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp ((integrable_const _).sub hsq_int)
    have hi2 : Integrable (fun y : ℝ ↦ ((2 * x * y : ℝ) : ℂ) * Complex.I) μ :=
      (Complex.ofRealCLM.integrable_comp
        (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul (2 * x))).mul_const Complex.I
    rw [integral_add hi1 hi2, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal, integral_const_mul, integral_id_gaussianReal,
      integral_sub (integrable_const _) hsq_int,
      integral_const, probReal_univ, one_smul, integral_sq_gaussianReal_zero]
    simp
  simp_rw [hinner]
  rw [integral_complex_ofReal,
    integral_sub hsq_int (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_sq_gaussianReal_zero]
  simp

/-- For `0 < v`, the variance of `‖Z‖²` under `circularComplexGaussian v` is `v²`. -/
theorem variance_normSq_circularComplexGaussian {v : ℝ} (hv : 0 < v) :
    Var[fun z : ℂ ↦ ‖z‖ ^ 2; circularComplexGaussian v] = v ^ 2 := by
  have hwick := (hasGaussianLaw_id_circularComplexGaussian v).variance_normSq_complex
    (integral_id_circularComplexGaussian v)
  change Var[fun z : ℂ ↦ ‖z‖ ^ 2; circularComplexGaussian v] =
    (∫ z : ℂ, ‖z‖ ^ 2 ∂(circularComplexGaussian v)) ^ 2 +
      ‖∫ z : ℂ, z ^ 2 ∂(circularComplexGaussian v)‖ ^ 2 at hwick
  rw [hwick, integral_normSq_circularComplexGaussian hv, integral_sq_circularComplexGaussian]
  simp

private lemma memLp_normSq_div_sub_one (v u : ℝ) :
    MemLp (fun z : ℂ ↦ ‖z‖ ^ 2 / u - 1) 2 (circularComplexGaussian v) := by
  have heq : (fun z : ℂ ↦ ‖z‖ ^ 2 / u - 1) = fun z : ℂ ↦ u⁻¹ * ‖id z‖ ^ 2 - 1 := by
    ext z; simp [div_eq_inv_mul]
  rw [heq]
  exact ((hasGaussianLaw_id_circularComplexGaussian v).memLp_two_normSq_complex.const_mul u⁻¹).sub
    (memLp_const 1)

private lemma integral_normSq_div_sub_one {v u : ℝ} (hv : 0 < v) :
    ∫ z : ℂ, (‖z‖ ^ 2 / u - 1) ∂(circularComplexGaussian v) = v / u - 1 := by
  have hint : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 / u) (circularComplexGaussian v) :=
    ((hasGaussianLaw_id_circularComplexGaussian v).integrable_normSq_complex).div_const u
  rw [integral_sub hint (integrable_const 1), integral_div, integral_const,
    integral_normSq_circularComplexGaussian hv]
  simp

private lemma variance_normSq_div_sub_one {v u : ℝ} (hv : 0 < v) :
    Var[fun z : ℂ ↦ ‖z‖ ^ 2 / u - 1; circularComplexGaussian v] = (v / u) ^ 2 := by
  have h1 : (fun z : ℂ ↦ ‖z‖ ^ 2 / u) = fun z : ℂ ↦ ‖z‖ ^ 2 * u⁻¹ := by
    ext z; simp [div_eq_mul_inv]
  rw [variance_sub_const ((memLp_normSq_div_sub_one v u).aestronglyMeasurable.add_const 1 |>
      fun h ↦ by simpa using h) 1,
    h1, variance_mul_const, variance_normSq_circularComplexGaussian hv]
  ring

end CircularComplexGaussian

/-! ### Diagonal Gaussian approximation and score statistics -/

section DiagonalLawAndScore

/-- Diagonal Gaussian approximation `𝐏^{diag}` to the law of localized Fourier coefficients
`{X_k}_{k ∈ Λ_N}`, modeling `{X_k}_{k ∈ Λ_N}` as independent centered circular complex Gaussian
random variables with variances `v(k) = maternDiagVar χ σ α ν k`. -/
def diagApproxLaw (χ : E4 → ℝ) (σ α ν : ℝ) (K₀ N : ℕ) : Measure (shellIndexSet K₀ N → ℂ) :=
  Measure.pi fun k : shellIndexSet K₀ N ↦ circularComplexGaussian (maternDiagVar χ σ α ν k.1)

/-- Definitional formula for `diagApproxLaw`. -/
theorem diagApproxLaw_def (χ : E4 → ℝ) (σ α ν : ℝ) (K₀ N : ℕ) :
    diagApproxLaw χ σ α ν K₀ N =
      Measure.pi fun k : shellIndexSet K₀ N ↦
        circularComplexGaussian (maternDiagVar χ σ α ν k.1) := by rfl

/-- `diagApproxLaw χ σ α ν K₀ N` is a probability measure. -/
instance instIsProbabilityMeasureDiagApproxLaw (χ : E4 → ℝ) (σ α ν : ℝ) (K₀ N : ℕ) :
    IsProbabilityMeasure (diagApproxLaw χ σ α ν K₀ N) := by
  rw [diagApproxLaw_def]; infer_instance

/-- Diagonal score statistic `S_N(x) = ∑_{k ∈ Λ_N} δ_k (‖x k‖² / v₁(k) - 1)`. -/
def diagScore (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ)
    (x : shellIndexSet K₀ N → ℂ) : ℝ :=
  ∑ k : shellIndexSet K₀ N,
    deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 * (‖x k‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k.1 - 1)

/-- Definitional formula for `diagScore`. -/
theorem diagScore_def (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ)
    (x : shellIndexSet K₀ N → ℂ) :
    diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x =
      ∑ k : shellIndexSet K₀ N,
        deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 * (‖x k‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k.1 - 1) := by rfl

/-- Normalized diagonal score statistic `T_N^{diag}(x) = L_N⁻¹ S_N(x)`. -/
def diagNormalizedScore (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ)
    (x : shellIndexSet K₀ N → ℂ) : ℝ :=
  (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹ * diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x

/-- Definitional formula for `diagNormalizedScore`. -/
theorem diagNormalizedScore_def (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ)
    (x : shellIndexSet K₀ N → ℂ) :
    diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x =
      (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹ * diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x := by rfl

/-- Remainder `R_N(x) = -∑_{k ∈ Λ_N} δ_k² (‖x k‖² / v₁(k) - 1) + E_N(x)` in the diagonal
log-likelihood ratio expansion `log (d𝐏₂^{diag} / d𝐏₁^{diag})(x) = S_N(x) - L_N / 2 + R_N(x)`. -/
def diagError (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ)
    (x : shellIndexSet K₀ N → ℂ) : ℝ :=
  -(∑ k : shellIndexSet K₀ N,
      deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
        (‖x k‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k.1 - 1)) +
    ∑ k : shellIndexSet K₀ N,
      ((deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 -
          (1 / 2 : ℝ) * deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 -
          Real.log (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1)) +
        (‖x k‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k.1) *
          (deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 3 /
            (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1)))

/-- Definitional formula for `diagError`. -/
theorem diagError_def (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ)
    (x : shellIndexSet K₀ N → ℂ) :
    diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x =
      -(∑ k : shellIndexSet K₀ N,
        deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
          (‖x k‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k.1 - 1)) +
      ∑ k : shellIndexSet K₀ N,
        ((deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 -
            (1 / 2 : ℝ) * deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 -
            Real.log (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1)) +
          (‖x k‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k.1) *
            (deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 3 /
              (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1))) := by rfl

end DiagonalLawAndScore

/-! ### Radon-Nikodym density, Taylor remainder, and moments -/

section RadonNikodymAndBounds

private lemma integrable_finset_sum_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma pi_withDensity_ofReal {ι : Type*} [Fintype ι] {α : ι → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (r : ∀ i, α i → ℝ) (hr_nn : ∀ i a, 0 ≤ r i a) (hr_int : ∀ i, Integrable (r i) (μ i)) :
    Measure.pi (fun i ↦ (μ i).withDensity (fun a ↦ ENNReal.ofReal (r i a))) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, ENNReal.ofReal (r i (x i))) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hfac_int : ∀ i, Integrable ((s i).indicator (r i)) (μ i) := fun i ↦
    (hr_int i).indicator (hs i)
  have hprod_int : Integrable (fun x : ∀ i, α i ↦ ∏ i, (s i).indicator (r i) (x i))
      (Measure.pi μ) := Integrable.fintype_prod_dep hfac_int
  have hprod_nn : ∀ x : ∀ i, α i, 0 ≤ ∏ i, (s i).indicator (r i) (x i) := fun x ↦
    Finset.prod_nonneg fun i _ ↦ Set.indicator_nonneg (fun a _ ↦ hr_nn i a) (x i)
  have hLHS : ∫⁻ x in Set.univ.pi s, (∏ i, ENNReal.ofReal (r i (x i))) ∂(Measure.pi μ) =
      ENNReal.ofReal (∫ x : ∀ i, α i, ∏ i, (s i).indicator (r i) (x i) ∂(Measure.pi μ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int (ae_of_all _ hprod_nn),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.univ.pi s
    · simp only [Set.mem_univ_pi] at hx
      rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr hx),
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Set.indicator_nonneg (fun a _ ↦ hr_nn i a) (x i))]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Set.indicator_of_mem (hx i)]
    · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_eq_zero.mpr (le_of_eq _)]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  rw [hLHS, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg fun a ↦
      Set.indicator_nonneg (fun b _ ↦ hr_nn i b) a)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hfac_int i)
    (ae_of_all _ fun a ↦ Set.indicator_nonneg (fun b _ ↦ hr_nn i b) a),
    withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : a ∈ s i <;> simp [ha]

private noncomputable def complexGaussPDF (v : ℝ) (z : ℂ) : ℝ :=
  (π * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v)

private lemma complexGaussPDF_pos {v : ℝ} (hv : 0 < v) (z : ℂ) : 0 < complexGaussPDF v z := by
  dsimp [complexGaussPDF]; positivity

private lemma integrable_complexGaussPDF {v : ℝ} (hv : 0 < v) :
    Integrable (complexGaussPDF v) volume := by
  have hcont : Continuous (complexGaussPDF v) := by unfold complexGaussPDF; fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun z : ℂ ↦ ‖complexGaussPDF v z‖ₑ) =
      fun z : ℂ ↦ ENNReal.ofReal ((π * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v)) := funext fun z ↦ by
    rw [← eNorm_norm, Real.norm_of_nonneg (complexGaussPDF_pos hv z).le,
      Real.eNorm_of_nonneg (complexGaussPDF_pos hv z).le]; rfl
  rw [heq, ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
    ← circularComplexGaussian_eq_withDensity hv]
  exact measure_lt_top _ _

private lemma diagApproxLaw_eq_withDensity
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (K₀ N : ℕ) :
    diagApproxLaw χ σ α ν K₀ N =
      (Measure.pi fun _ : shellIndexSet K₀ N ↦ (volume : Measure ℂ)).withDensity
        (fun x ↦ ENNReal.ofReal
          (∏ k : shellIndexSet K₀ N, complexGaussPDF (maternDiagVar χ σ α ν k.1) (x k))) := by
  have hv_pos : ∀ k : shellIndexSet K₀ N, 0 < maternDiagVar χ σ α ν k.1 := fun k ↦
    maternDiagVar_pos hχ hσ hα hν k.1
  rw [diagApproxLaw_def,
    show (fun k : shellIndexSet K₀ N ↦ circularComplexGaussian (maternDiagVar χ σ α ν k.1)) =
      fun k ↦ (volume : Measure ℂ).withDensity
        (fun z ↦ ENNReal.ofReal (complexGaussPDF (maternDiagVar χ σ α ν k.1) z)) from
      funext fun k ↦ circularComplexGaussian_eq_withDensity (hv_pos k),
    pi_withDensity_ofReal _ _
      (fun k z ↦ (complexGaussPDF_pos (hv_pos k) z).le)
      (fun k ↦ integrable_complexGaussPDF (hv_pos k))]
  congr 1; ext x
  exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦
    (complexGaussPDF_pos (hv_pos k) (x k)).le).symm

private lemma log_rnDeriv_diagApproxLaw_ae
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν) (K₀ N : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : shellIndexSet K₀ N ↦ (volume : Measure ℂ)),
      Real.log (((diagApproxLaw χ σ₂ α₂ ν K₀ N).rnDeriv
        (diagApproxLaw χ σ₁ α₁ ν K₀ N) x).toReal) =
      diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x -
        (1 / 2 : ℝ) * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N +
        diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x := by
  let volPi : Measure (shellIndexSet K₀ N → ℂ) :=
    Measure.pi fun _ : shellIndexSet K₀ N ↦ (volume : Measure ℂ)
  let f₁ : (shellIndexSet K₀ N → ℂ) → ℝ := fun x ↦
    ∏ k : shellIndexSet K₀ N, complexGaussPDF (maternDiagVar χ σ₁ α₁ ν k.1) (x k)
  let f₂ : (shellIndexSet K₀ N → ℂ) → ℝ := fun x ↦
    ∏ k : shellIndexSet K₀ N, complexGaussPDF (maternDiagVar χ σ₂ α₂ ν k.1) (x k)
  have hv₁ : ∀ k : shellIndexSet K₀ N, 0 < maternDiagVar χ σ₁ α₁ ν k.1 := fun k ↦
    maternDiagVar_pos hχ hσ₁ hα₁ hν k.1
  have hv₂ : ∀ k : shellIndexSet K₀ N, 0 < maternDiagVar χ σ₂ α₂ ν k.1 := fun k ↦
    maternDiagVar_pos hχ hσ₂ hα₂ hν k.1
  have hf₁_pos : ∀ x, 0 < f₁ x := fun x ↦
    Finset.prod_pos fun k _ ↦ complexGaussPDF_pos (hv₁ k) (x k)
  have hf₂_pos : ∀ x, 0 < f₂ x := fun x ↦
    Finset.prod_pos fun k _ ↦ complexGaussPDF_pos (hv₂ k) (x k)
  have hf₁_meas : Measurable f₁ := Finset.measurable_prod Finset.univ fun k _ ↦
    (by unfold complexGaussPDF; fun_prop : Measurable (complexGaussPDF _)).comp
      (measurable_pi_apply k)
  have hf₂_meas : Measurable f₂ := Finset.measurable_prod Finset.univ fun k _ ↦
    (by unfold complexGaussPDF; fun_prop : Measurable (complexGaussPDF _)).comp
      (measurable_pi_apply k)
  have hrn₁ := Measure.rnDeriv_withDensity_left (μ := volPi)
    (ν := volPi.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    hf₂_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn₂ := Measure.rnDeriv_withDensity_right volPi volPi
    hf₁_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hf₁_pos x)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hself : volPi.rnDeriv volPi =ᵐ[volPi] 1 := Measure.rnDeriv_self volPi
  have hac : volPi ≪ volPi.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) :=
    withDensity_absolutelyContinuous' hf₁_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hf₁_pos x)).ne')
  rw [diagApproxLaw_eq_withDensity hχ hσ₁ hα₁ hν K₀ N,
    diagApproxLaw_eq_withDensity hχ hσ₂ hα₂ hν K₀ N]
  filter_upwards [hac.ae_eq hrn₁, hrn₂, hself] with x hx1 hx2 hx3
  dsimp only [volPi, Function.comp_apply, f₁, f₂] at hx1 hx2 hx3
  rw [hx1, hx2, hx3, Pi.one_apply, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hf₂_pos x).le, ENNReal.toReal_ofReal (hf₁_pos x).le, ← div_eq_mul_inv]
  have hdiv : f₂ x / f₁ x = ∏ k : shellIndexSet K₀ N,
      complexGaussPDF (maternDiagVar χ σ₂ α₂ ν k.1) (x k) /
        complexGaussPDF (maternDiagVar χ σ₁ α₁ ν k.1) (x k) := by
    dsimp [f₁, f₂]; rw [← Finset.prod_div_distrib]
  rw [hdiv, Real.log_prod fun k _ ↦
    (div_pos (complexGaussPDF_pos (hv₂ k) (x k)) (complexGaussPDF_pos (hv₁ k) (x k))).ne',
    diagScore_def, infoScale_def, diagError_def,
    ← Finset.sum_coe_sort (shellIndexSet K₀ N) (fun k ↦ deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2)]
  simp only [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (shellIndexSet K₀ N)) = Finset.univ)
    fun k _ ↦ ?_
  set v₁ := maternDiagVar χ σ₁ α₁ ν k.1
  set v₂ := maternDiagVar χ σ₂ α₂ ν k.1
  set δ := deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1
  have hv₁_pos : 0 < v₁ := hv₁ k
  have hv₂_pos : 0 < v₂ := hv₂ k
  have h1δ : 1 + δ = v₂ / v₁ := by dsimp [δ]; rw [deltaCoeff_def]; ring
  have h1δ_pos : 0 < 1 + δ := h1δ ▸ div_pos hv₂_pos hv₁_pos
  have hterm : complexGaussPDF v₂ (x k) / complexGaussPDF v₁ (x k) =
      (1 + δ)⁻¹ * Real.exp ((‖x k‖ ^ 2 / v₁) * (δ / (1 + δ))) := by
    dsimp [complexGaussPDF]
    have hpi : ((π * v₂)⁻¹) / ((π * v₁)⁻¹) = (1 + δ)⁻¹ := by
      rw [h1δ]; field_simp [Real.pi_ne_zero, hv₁_pos.ne', hv₂_pos.ne']
    rw [mul_div_mul_comm, hpi, ← Real.exp_sub]
    congr 2
    have hv₂_eq : v₂ = v₁ * (1 + δ) := by rw [h1δ]; field_simp [hv₁_pos.ne']
    rw [hv₂_eq]; field_simp [hv₁_pos.ne', h1δ_pos.ne']; ring
  rw [hterm, Real.log_mul (inv_ne_zero h1δ_pos.ne') (Real.exp_ne_zero _), Real.log_inv,
    Real.log_exp]
  field_simp [h1δ_pos.ne']; ring

private lemma abs_log_one_add_taylor_le {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |δ - (1 / 2 : ℝ) * δ ^ 2 - Real.log (1 + δ)| ≤ 2 * |δ| ^ 3 := by
  by_cases h0 : δ = 0
  · simp [h0]
  have habs := abs_le.mp hδ
  let g : ℝ → ℝ := fun t ↦ t - (1 / 2 : ℝ) * t ^ 2 - Real.log (1 + t)
  let g' : ℝ → ℝ := fun t ↦ -t ^ 2 / (1 + t)
  have hderiv : ∀ t, min 0 δ ≤ t → t ≤ max 0 δ → HasDerivAt g (g' t) t := fun t ht1 _ ↦ by
    have ht_lo : -(1 / 2 : ℝ) ≤ t := le_trans (le_min (by norm_num) habs.1) ht1
    have ht_pos : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - (1 / 2 : ℝ) * s ^ 2) (1 - t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
        convert (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (1 / 2 : ℝ)) using 1
        · ext s; simp [sq]
        · dsimp; ring
      exact (hasDerivAt_id t).sub hp
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht_pos.ne'
    convert hd1.sub hd2 using 1
    dsimp [g']; field_simp [ht_pos.ne']; ring
  have hbound : ∀ θ : ℝ, |θ| ≤ |δ| → 1 / 2 ≤ 1 + θ → |g' θ * δ| ≤ 2 * |δ| ^ 3 :=
    fun θ hθ_abs h1θ ↦ by
      rw [abs_mul]; dsimp [g']
      rw [abs_div, abs_neg, abs_pow, abs_of_pos (by linarith : 0 < 1 + θ)]
      have hsq : |θ| ^ 2 ≤ |δ| ^ 2 := pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 2
      have hquot : |θ| ^ 2 / (1 + θ) ≤ 2 * |δ| ^ 2 := by
        rw [div_le_iff₀ (by linarith : 0 < 1 + θ)]; nlinarith [sq_nonneg |δ|]
      calc |θ| ^ 2 / (1 + θ) * |δ| ≤ (2 * |δ| ^ 2) * |δ| :=
            mul_le_mul_of_nonneg_right hquot (abs_nonneg δ)
        _ = 2 * |δ| ^ 3 := by ring
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hneg
      (fun t ht ↦ (hderiv t (by rw [min_eq_right hneg.le]; exact ht.1)
        (by rw [max_eq_left hneg.le]; exact ht.2)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (by rw [min_eq_right hneg.le]; exact ht.1.le)
        (by rw [max_eq_left hneg.le]; exact ht.2.le))
    have hg0 : g 0 = 0 := by simp [g]
    have hgδ : g δ = g' θ * δ := by
      have := congrArg (· * (0 - δ)) hslope
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hneg.ne'), hg0] at this; linarith
    change |g δ| ≤ 2 * |δ| ^ 3; rw [hgδ]
    exact hbound θ
      (abs_le.mpr ⟨by linarith [hθ.1, neg_abs_le δ], by linarith [hθ.2, abs_nonneg δ]⟩)
      (by linarith [hθ.1, habs.1])
  · obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hpos
      (fun t ht ↦ (hderiv t (by rw [min_eq_left hpos.le]; exact ht.1)
        (by rw [max_eq_right hpos.le]; exact ht.2)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (by rw [min_eq_left hpos.le]; exact ht.1.le)
        (by rw [max_eq_right hpos.le]; exact ht.2.le))
    have hg0 : g 0 = 0 := by simp [g]
    have hgδ : g δ = g' θ * δ := by
      have := congrArg (· * (δ - 0)) hslope
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hpos.ne'), hg0, sub_zero, sub_zero] at this
      exact this.symm
    change |g δ| ≤ 2 * |δ| ^ 3; rw [hgδ]
    exact hbound θ
      (abs_le.mpr ⟨by linarith [hθ.1, abs_nonneg δ], by linarith [hθ.2, le_abs_self δ]⟩)
      (by linarith [hθ.1])

private lemma abs_taylor_term_le {δ z : ℝ} (hδ : |δ| ≤ 1 / 2) (hz : 0 ≤ z) :
    |(δ - (1 / 2 : ℝ) * δ ^ 2 - Real.log (1 + δ)) + z * (δ ^ 3 / (1 + δ))| ≤
      2 * (1 + z) * |δ| ^ 3 := by
  have habs := abs_le.mp hδ
  have h1δ : (1 / 2 : ℝ) ≤ 1 + δ := by linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hcub : |z * (δ ^ 3 / (1 + δ))| ≤ 2 * z * |δ| ^ 3 := by
    rw [abs_mul, abs_of_nonneg hz, abs_div, abs_pow, abs_of_pos h1δ_pos, ← mul_div_assoc,
      div_le_iff₀ h1δ_pos]
    have hnonneg : 0 ≤ z * |δ| ^ 3 := mul_nonneg hz (pow_nonneg (abs_nonneg δ) 3)
    nlinarith
  calc |(δ - (1 / 2 : ℝ) * δ ^ 2 - Real.log (1 + δ)) + z * (δ ^ 3 / (1 + δ))|
      ≤ |δ - (1 / 2 : ℝ) * δ ^ 2 - Real.log (1 + δ)| + |z * (δ ^ 3 / (1 + δ))| := abs_add_le _ _
    _ ≤ 2 * |δ| ^ 3 + 2 * z * |δ| ^ 3 := add_le_add (abs_log_one_add_taylor_le hδ) hcub
    _ = 2 * (1 + z) * |δ| ^ 3 := by ring

private lemma exists_cubic_sum_bound {χ : E4 → ℝ} {σ₁ α₁ σ₂ α₂ ν : ℝ} {K₀ : ℕ} (hK₀ : 2 ≤ K₀)
    {c₂ : ℝ} (hc₂ : 0 < c₂)
    (h_upper : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ c₂ * ‖kVec k‖ ^ (-2 : ℝ)) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ N : ℕ,
      ∑ k : shellIndexSet K₀ N, |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1| ^ 3 ≤ C₃ := by
  have hsum_p : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have htsum_nn : 0 ≤ ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹ := tsum_nonneg fun _ ↦ by positivity
  refine ⟨16 * c₂ ^ 3 * (∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹) + 1, by positivity, fun N ↦ ?_⟩
  rw [Finset.sum_coe_sort (shellIndexSet K₀ N) (fun k ↦ |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ^ 3)]
  have hmaps : ∀ k ∈ shellIndexSet K₀ N, Finset.univ.sup k ∈ Finset.Icc K₀ N := fun k hk ↦
    Finset.mem_Icc.mpr (mem_shellIndexSet.mp hk)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hlayer : ∀ n ∈ Finset.Icc K₀ N,
      (∑ k ∈ (shellIndexSet K₀ N).filter (fun k ↦ Finset.univ.sup k = n),
        |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ^ 3) ≤ 16 * c₂ ^ 3 * ((n : ℝ) ^ (2 : ℝ))⁻¹ := fun n hn ↦ by
    have hn_lo : K₀ ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard : (((shellIndexSet K₀ N).filter (fun k ↦ Finset.univ.sup k = n)).card : ℝ) ≤
        16 * (n : ℝ) ^ 4 := by
      have hsub : (shellIndexSet K₀ N).filter (fun k ↦ Finset.univ.sup k = n) ⊆
          Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1) := fun k hk ↦ by
        rw [Finset.mem_filter] at hk
        refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
        have := (Finset.le_sup (Finset.mem_univ i)).trans hk.2.le; omega
      have hle : (((shellIndexSet K₀ N).filter (fun k ↦ Finset.univ.sup k = n)).card : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) ^ 4 := by
        have hc := Finset.card_le_card hsub
        simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin] at hc
        exact_mod_cast hc
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h4 : ((n + 1 : ℕ) : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
        push_cast
        calc ((n : ℝ) + 1) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 4
          _ = 16 * (n : ℝ) ^ 4 := by ring
      exact hle.trans h4
    have hterm : ∀ k ∈ (shellIndexSet K₀ N).filter (fun k ↦ Finset.univ.sup k = n),
        |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ^ 3 ≤ c₂ ^ 3 * (n : ℝ) ^ (-6 : ℝ) := fun k hk ↦ by
      have hsup := (Finset.mem_filter.mp hk).2
      have hk_ge : (n : ℝ) ≤ ‖kVec k‖ := by simpa [hsup] using sup_le_norm_kVec k
      have hr := Real.rpow_le_rpow_of_nonpos hn_pos hk_ge (by norm_num : (-2 : ℝ) ≤ 0)
      calc |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ^ 3
          ≤ (c₂ * ‖kVec k‖ ^ (-2 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (h_upper k (hsup ▸ hn_lo)) 3
        _ ≤ c₂ ^ 3 * ((n : ℝ) ^ (-2 : ℝ)) ^ 3 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hr 3) (by positivity)
        _ = c₂ ^ 3 * (n : ℝ) ^ (-6 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (-2 : ℝ)) 3, ← Real.rpow_mul hn_pos.le]; norm_num
    calc (∑ k ∈ (shellIndexSet K₀ N).filter (fun k ↦ Finset.univ.sup k = n),
          |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ^ 3)
        ≤ (((shellIndexSet K₀ N).filter (fun k ↦ Finset.univ.sup k = n)).card : ℝ) *
            (c₂ ^ 3 * (n : ℝ) ^ (-6 : ℝ)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
      _ ≤ (16 * (n : ℝ) ^ 4) * (c₂ ^ 3 * (n : ℝ) ^ (-6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 16 * c₂ ^ 3 * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_neg hn_pos.le]
          calc 16 * (n : ℝ) ^ (4 : ℝ) * (c₂ ^ 3 * (n : ℝ) ^ (-6 : ℝ))
              = 16 * c₂ ^ 3 * ((n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-6 : ℝ)) := by ring
            _ = 16 * c₂ ^ 3 * (n : ℝ) ^ ((4 : ℝ) + -6) := by rw [← Real.rpow_add hn_pos]
            _ = 16 * c₂ ^ 3 * (n : ℝ) ^ (-(2 : ℝ)) := by norm_num
  calc ∑ n ∈ Finset.Icc K₀ N,
        ∑ k ∈ (shellIndexSet K₀ N).filter (fun k ↦ Finset.univ.sup k = n),
          |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ^ 3
      ≤ ∑ n ∈ Finset.Icc K₀ N, 16 * c₂ ^ 3 * ((n : ℝ) ^ (2 : ℝ))⁻¹ := Finset.sum_le_sum hlayer
    _ = 16 * c₂ ^ 3 * ∑ n ∈ Finset.Icc K₀ N, ((n : ℝ) ^ (2 : ℝ))⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ 16 * c₂ ^ 3 * ∑ n ∈ Finset.range (N + 1), ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega))
          (fun _ _ _ ↦ by positivity)) (by positivity)
    _ ≤ 16 * c₂ ^ 3 * (∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left (hsum_p.sum_le_tsum _ (fun _ _ ↦ by positivity)) (by positivity)
    _ ≤ 16 * c₂ ^ 3 * (∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹) + 1 := le_add_of_nonneg_right zero_le_one

private lemma integral_eval_diagApproxLaw {χ : E4 → ℝ} {σ α ν : ℝ} {K₀ N : ℕ}
    (k : shellIndexSet K₀ N) {f : ℂ → ℝ}
    (hf : AEStronglyMeasurable f (circularComplexGaussian (maternDiagVar χ σ α ν k.1))) :
    ∫ x : shellIndexSet K₀ N → ℂ, f (x k) ∂(diagApproxLaw χ σ α ν K₀ N) =
      ∫ z : ℂ, f z ∂(circularComplexGaussian (maternDiagVar χ σ α ν k.1)) := by
  rw [diagApproxLaw_def]; exact integral_comp_eval hf

private lemma integrable_eval_diagApproxLaw {χ : E4 → ℝ} {σ α ν : ℝ} {K₀ N : ℕ}
    (k : shellIndexSet K₀ N) {f : ℂ → ℝ}
    (hf : Integrable f (circularComplexGaussian (maternDiagVar χ σ α ν k.1))) :
    Integrable (fun x : shellIndexSet K₀ N → ℂ ↦ f (x k)) (diagApproxLaw χ σ α ν K₀ N) := by
  rw [diagApproxLaw_def]
  exact ((measurePreserving_eval (fun j : shellIndexSet K₀ N ↦
    circularComplexGaussian (maternDiagVar χ σ α ν j.1)) k).integrable_comp
    hf.aestronglyMeasurable).mpr hf

private lemma memLp_eval_diagApproxLaw {χ : E4 → ℝ} {σ α ν : ℝ} {K₀ N : ℕ}
    (k : shellIndexSet K₀ N) {f : ℂ → ℝ}
    (hf : MemLp f 2 (circularComplexGaussian (maternDiagVar χ σ α ν k.1))) :
    MemLp (fun x : shellIndexSet K₀ N → ℂ ↦ f (x k)) 2 (diagApproxLaw χ σ α ν K₀ N) := by
  rw [diagApproxLaw_def]
  exact hf.comp_measurePreserving (measurePreserving_eval (fun j : shellIndexSet K₀ N ↦
    circularComplexGaussian (maternDiagVar χ σ α ν j.1)) k)

private lemma integral_diagScore_eq
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν) (K₀ N : ℕ) :
    (∫ x, diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x ∂(diagApproxLaw χ σ₁ α₁ ν K₀ N) = 0) ∧
    (∫ x, diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N) =
      infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) := by
  have hv₁ : ∀ k : shellIndexSet K₀ N, 0 < maternDiagVar χ σ₁ α₁ ν k.1 := fun k ↦
    maternDiagVar_pos hχ hσ₁ hα₁ hν k.1
  have hv₂ : ∀ k : shellIndexSet K₀ N, 0 < maternDiagVar χ σ₂ α₂ ν k.1 := fun k ↦
    maternDiagVar_pos hχ hσ₂ hα₂ hν k.1
  have hint_fn : ∀ (σ α : ℝ) (k : shellIndexSet K₀ N),
      Integrable (fun x : shellIndexSet K₀ N → ℂ ↦
        deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 * (‖x k‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k.1 - 1))
        (diagApproxLaw χ σ α ν K₀ N) := fun σ α k ↦
    (integrable_eval_diagApproxLaw k
      ((memLp_normSq_div_sub_one _ _).integrable one_le_two)).const_mul _
  refine ⟨?_, ?_⟩
  · simp_rw [diagScore_def]
    rw [integral_finset_sum_aux Finset.univ fun k _ ↦ hint_fn σ₁ α₁ k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul,
      integral_eval_diagApproxLaw k (memLp_normSq_div_sub_one _ _).aestronglyMeasurable,
      integral_normSq_div_sub_one (hv₁ k), div_self (hv₁ k).ne', sub_self, mul_zero]
  · simp_rw [diagScore_def]
    rw [integral_finset_sum_aux Finset.univ fun k _ ↦ hint_fn σ₂ α₂ k,
      infoScale_def, ← Finset.sum_coe_sort (shellIndexSet K₀ N)
        (fun k ↦ deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul,
      integral_eval_diagApproxLaw k (memLp_normSq_div_sub_one _ _).aestronglyMeasurable,
      integral_normSq_div_sub_one (hv₂ k), ← deltaCoeff_def]
    ring

private lemma variance_diagScore_eq
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν) (K₀ N : ℕ) :
    (Var[diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N; diagApproxLaw χ σ₁ α₁ ν K₀ N] =
      infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) ∧
    (Var[diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N; diagApproxLaw χ σ₂ α₂ ν K₀ N] =
      ∑ k : shellIndexSet K₀ N,
        deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
          (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) ^ 2) := by
  have hv₁ : ∀ k : shellIndexSet K₀ N, 0 < maternDiagVar χ σ₁ α₁ ν k.1 := fun k ↦
    maternDiagVar_pos hχ hσ₁ hα₁ hν k.1
  have hv₂ : ∀ k : shellIndexSet K₀ N, 0 < maternDiagVar χ σ₂ α₂ ν k.1 := fun k ↦
    maternDiagVar_pos hχ hσ₂ hα₂ hν k.1
  let g : shellIndexSet K₀ N → ℂ → ℝ := fun k z ↦
    deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 * (‖z‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k.1 - 1)
  have hg_lp : ∀ (σ α : ℝ) (k : shellIndexSet K₀ N),
      MemLp (g k) 2 (circularComplexGaussian (maternDiagVar χ σ α ν k.1)) := fun σ α k ↦
    (memLp_normSq_div_sub_one _ _).const_mul _
  have hsum_eq : diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N = ∑ k : shellIndexSet K₀ N, fun x ↦ g k (x k) := by
    ext x; simp only [diagScore_def, g, Finset.sum_apply]
  refine ⟨?_, ?_⟩
  · rw [hsum_eq, diagApproxLaw_def, variance_sum_pi (hg_lp σ₁ α₁), infoScale_def,
      ← Finset.sum_coe_sort (shellIndexSet K₀ N) (fun k ↦ deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [g]; rw [variance_const_mul, variance_normSq_div_sub_one (hv₁ k), div_self (hv₁ k).ne',
      one_pow, mul_one]
  · rw [hsum_eq, diagApproxLaw_def, variance_sum_pi (hg_lp σ₂ α₂)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [g]; rw [variance_const_mul, variance_normSq_div_sub_one (hv₂ k)]
    have h1δ : maternDiagVar χ σ₂ α₂ ν k.1 / maternDiagVar χ σ₁ α₁ ν k.1 =
        1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 := by rw [deltaCoeff_def]; ring
    rw [h1δ]

private lemma diagError_tendsto_zero
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν) {K₀ : ℕ}
    (hδ_half : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ 1 / 2)
    {C₃ : ℝ}
    (hC₃ : ∀ N : ℕ, ∑ k : shellIndexSet K₀ N, |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1| ^ 3 ≤ C₃)
    (hL_pos : ∀ N : ℕ, K₀ ≤ N → 0 < infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)
    (hL_top : Tendsto (fun N : ℕ ↦ infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) atTop atTop) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ (diagApproxLaw χ σ₁ α₁ ν K₀ N).real
        {x | ε * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ≤
          |diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x|}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ (diagApproxLaw χ σ₂ α₂ ν K₀ N).real
        {x | ε * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ≤
          |diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x|}) atTop (𝓝 0)) := by
  let δ := deltaCoeff χ σ₁ α₁ σ₂ α₂ ν
  let v₁ := maternDiagVar χ σ₁ α₁ ν
  let v₂ := maternDiagVar χ σ₂ α₂ ν
  let L := infoScale χ σ₁ α₁ σ₂ α₂ ν K₀
  have hv₁ : ∀ k : Fin 4 → ℕ, 0 < v₁ k := fun k ↦ maternDiagVar_pos hχ hσ₁ hα₁ hν k
  have hv₂ : ∀ k : Fin 4 → ℕ, 0 < v₂ k := fun k ↦ maternDiagVar_pos hχ hσ₂ hα₂ hν k
  let Q : (N : ℕ) → (shellIndexSet K₀ N → ℂ) → ℝ := fun N x ↦
    ∑ k : shellIndexSet K₀ N, δ k.1 ^ 2 * (‖x k‖ ^ 2 / v₁ k.1 - 1)
  let E : (N : ℕ) → (shellIndexSet K₀ N → ℂ) → ℝ := fun N x ↦
    ∑ k : shellIndexSet K₀ N,
      ((δ k.1 - (1 / 2 : ℝ) * δ k.1 ^ 2 - Real.log (1 + δ k.1)) +
        (‖x k‖ ^ 2 / v₁ k.1) * (δ k.1 ^ 3 / (1 + δ k.1)))
  have hQ_lp : ∀ (σ α : ℝ) (N : ℕ),
      MemLp (Q N) 2 (diagApproxLaw χ σ α ν K₀ N) := fun σ α N ↦
    memLp_finsetSum Finset.univ fun k _ ↦
      (memLp_eval_diagApproxLaw k (memLp_normSq_div_sub_one _ _)).const_mul _
  have hratio_int : ∀ (σ α : ℝ) (N : ℕ) (k : shellIndexSet K₀ N),
      Integrable (fun x : shellIndexSet K₀ N → ℂ ↦ ‖x k‖ ^ 2 / v₁ k.1)
        (diagApproxLaw χ σ α ν K₀ N) := fun σ α N k ↦
    integrable_eval_diagApproxLaw k
      (((hasGaussianLaw_id_circularComplexGaussian _).integrable_normSq_complex).div_const _)
  have hE_bound : ∀ N x, |E N x| ≤ ∑ k : shellIndexSet K₀ N,
      2 * (1 + ‖x k‖ ^ 2 / v₁ k.1) * |δ k.1| ^ 3 := fun N x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
      abs_taylor_term_le (hδ_half k.1 (mem_shellIndexSet.mp k.2).1)
        (div_nonneg (sq_nonneg _) (hv₁ k.1).le))
  have hE_tail : ∀ (σ α : ℝ)
      (hratio_le : ∀ (N : ℕ) (k : shellIndexSet K₀ N),
        ∫ x, ‖x k‖ ^ 2 / v₁ k.1 ∂(diagApproxLaw χ σ α ν K₀ N) ≤ 2)
      {ε : ℝ} (hε : 0 < ε),
      Tendsto (fun N : ℕ ↦ (diagApproxLaw χ σ α ν K₀ N).real
        {x | (ε / 2) * L N ≤ |E N x|}) atTop (𝓝 0) := fun σ α hratio_le {ε} hε ↦ by
    have hE_int : ∀ N, Integrable (fun x ↦ |E N x|) (diagApproxLaw χ σ α ν K₀ N) ∧
        ∫ x, |E N x| ∂(diagApproxLaw χ σ α ν K₀ N) ≤ 6 * C₃ := fun N ↦ by
      let B : (shellIndexSet K₀ N → ℂ) → ℝ := fun x ↦
        ∑ k : shellIndexSet K₀ N, 2 * (1 + ‖x k‖ ^ 2 / v₁ k.1) * |δ k.1| ^ 3
      have hB_term : ∀ k : shellIndexSet K₀ N,
          Integrable (fun x : shellIndexSet K₀ N → ℂ ↦ 2 * (1 + ‖x k‖ ^ 2 / v₁ k.1) * |δ k.1| ^ 3)
            (diagApproxLaw χ σ α ν K₀ N) := fun k ↦
        (((integrable_const (1 : ℝ)).add (hratio_int σ α N k)).const_mul 2).mul_const (|δ k.1| ^ 3)
      have hB_int : Integrable B (diagApproxLaw χ σ α ν K₀ N) :=
        integrable_finset_sum_aux Finset.univ fun k _ ↦ hB_term k
      have hE_meas : AEStronglyMeasurable (fun x ↦ |E N x|) (diagApproxLaw χ σ α ν K₀ N) :=
        (by dsimp [E]; fun_prop : Continuous fun x ↦ |E N x|).aestronglyMeasurable
      have hEi : Integrable (fun x ↦ |E N x|) (diagApproxLaw χ σ α ν K₀ N) :=
        hB_int.mono' hE_meas (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hE_bound N x)
      refine ⟨hEi, (integral_mono_ae hEi hB_int (ae_of_all _ fun x ↦ hE_bound N x)).trans ?_⟩
      change ∫ x, ∑ k : shellIndexSet K₀ N, 2 * (1 + ‖x k‖ ^ 2 / v₁ k.1) * |δ k.1| ^ 3
        ∂(diagApproxLaw χ σ α ν K₀ N) ≤ 6 * C₃
      rw [integral_finset_sum_aux Finset.univ fun k _ ↦ hB_term k]
      calc ∑ k : shellIndexSet K₀ N,
            ∫ x, 2 * (1 + ‖x k‖ ^ 2 / v₁ k.1) * |δ k.1| ^ 3 ∂(diagApproxLaw χ σ α ν K₀ N)
          ≤ ∑ k : shellIndexSet K₀ N, 6 * |δ k.1| ^ 3 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [integral_mul_const, integral_const_mul,
              integral_add (integrable_const 1) (hratio_int σ α N k), integral_const]
            simp only [probReal_univ, one_smul]
            have := hratio_le N k
            nlinarith [pow_nonneg (abs_nonneg (δ k.1)) 3]
        _ = 6 * ∑ k : shellIndexSet K₀ N, |δ k.1| ^ 3 := by rw [← Finset.mul_sum]
        _ ≤ 6 * C₃ := mul_le_mul_of_nonneg_left (hC₃ N) (by norm_num)
    have hlim : Tendsto (fun N : ℕ ↦ (6 * C₃) / ((ε / 2) * L N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hL_top.const_mul_atTop (by positivity))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop K₀).mono fun N hKN ↦ ?_)
    have hpos : 0 < (ε / 2) * L N := mul_pos (half_pos hε) (hL_pos N hKN)
    rw [le_div_iff₀' hpos]
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x ↦ abs_nonneg (E N x)) (hE_int N).1 ((ε / 2) * L N)).trans (hE_int N).2
  have hcombine : ∀ (σ α : ℝ) {ε : ℝ},
      Tendsto (fun N : ℕ ↦ (diagApproxLaw χ σ α ν K₀ N).real {x | (ε / 2) * L N ≤ |Q N x|})
        atTop (𝓝 0) →
      Tendsto (fun N : ℕ ↦ (diagApproxLaw χ σ α ν K₀ N).real {x | (ε / 2) * L N ≤ |E N x|})
        atTop (𝓝 0) →
      Tendsto (fun N : ℕ ↦ (diagApproxLaw χ σ α ν K₀ N).real
        {x | ε * L N ≤ |diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x|}) atTop (𝓝 0) := fun σ α {ε} hQt hEt ↦ by
    have hsum_lim := hQt.add hEt; rw [add_zero] at hsum_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun N ↦ ?_)
    have hsub : {x | ε * L N ≤ |diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x|} ⊆
        {x | (ε / 2) * L N ≤ |Q N x|} ∪ {x | (ε / 2) * L N ≤ |E N x|} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
      have herr : diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x = -Q N x + E N x :=
        diagError_def χ σ₁ α₁ σ₂ α₂ ν K₀ N x
      have htri : |diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x| ≤ |Q N x| + |E N x| := by
        rw [herr]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      by_cases hq : (ε / 2) * L N ≤ |Q N x|
      · exact Or.inl hq
      · exact Or.inr (by linarith)
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  refine ⟨fun ε hε ↦ hcombine σ₁ α₁ ?_ (hE_tail σ₁ α₁ (fun N k ↦ by
      rw [integral_eval_diagApproxLaw k (f := fun z : ℂ ↦ ‖z‖ ^ 2 / v₁ k.1)
        (((hasGaussianLaw_id_circularComplexGaussian _).integrable_normSq_complex).div_const _
          ).aestronglyMeasurable,
        integral_div, integral_normSq_circularComplexGaussian (hv₁ k.1), div_self (hv₁ k.1).ne']
      norm_num) hε),
    fun ε hε ↦ hcombine σ₂ α₂ ?_ (hE_tail σ₂ α₂ (fun N k ↦ by
      rw [integral_eval_diagApproxLaw k (f := fun z : ℂ ↦ ‖z‖ ^ 2 / v₁ k.1)
        (((hasGaussianLaw_id_circularComplexGaussian _).integrable_normSq_complex).div_const _
          ).aestronglyMeasurable,
        integral_div, integral_normSq_circularComplexGaussian (hv₂ k.1)]
      have hδk := abs_le.mp (hδ_half k.1 (mem_shellIndexSet.mp k.2).1)
      have h1δ : v₂ k.1 / v₁ k.1 = 1 + δ k.1 := by dsimp [δ]; rw [deltaCoeff_def]; ring
      linarith) hε)⟩
  · -- Q tail under P₁
    have hQ_mean : ∀ N, ∫ x, Q N x ∂(diagApproxLaw χ σ₁ α₁ ν K₀ N) = 0 := fun N ↦ by
      rw [integral_finset_sum_aux Finset.univ fun k _ ↦
        (integrable_eval_diagApproxLaw k
          ((memLp_normSq_div_sub_one _ _).integrable one_le_two)).const_mul _]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_const_mul,
        integral_eval_diagApproxLaw k (memLp_normSq_div_sub_one _ _).aestronglyMeasurable,
        integral_normSq_div_sub_one (hv₁ k.1), div_self (hv₁ k.1).ne', sub_self, mul_zero]
    have hQ_var : ∀ N, Var[Q N; diagApproxLaw χ σ₁ α₁ ν K₀ N] ≤ C₃ / 2 := fun N ↦ by
      have hsum : Q N = ∑ k : shellIndexSet K₀ N,
          fun x : shellIndexSet K₀ N → ℂ ↦ δ k.1 ^ 2 * (‖x k‖ ^ 2 / v₁ k.1 - 1) := by
        ext x; simp [Q]
      rw [hsum, diagApproxLaw_def,
        variance_sum_pi fun k ↦ (memLp_normSq_div_sub_one _ _).const_mul _]
      calc ∑ k : shellIndexSet K₀ N,
            Var[fun z : ℂ ↦ δ k.1 ^ 2 * (‖z‖ ^ 2 / v₁ k.1 - 1);
              circularComplexGaussian (v₁ k.1)]
          ≤ ∑ k : shellIndexSet K₀ N, (1 / 2 : ℝ) * |δ k.1| ^ 3 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [variance_const_mul, variance_normSq_div_sub_one (hv₁ k.1),
              div_self (hv₁ k.1).ne', one_pow, mul_one]
            have hk := hδ_half k.1 (mem_shellIndexSet.mp k.2).1
            have h4 : (δ k.1 ^ 2) ^ 2 = |δ k.1| ^ 4 := by rw [← sq_abs (δ k.1)]; ring
            rw [h4]; nlinarith [pow_nonneg (abs_nonneg (δ k.1)) 3]
        _ = (1 / 2 : ℝ) * ∑ k : shellIndexSet K₀ N, |δ k.1| ^ 3 := by rw [← Finset.mul_sum]
        _ ≤ C₃ / 2 := by linarith [hC₃ N]
    have hlim : Tendsto (fun N : ℕ ↦ (C₃ / 2) / ((ε / 2) * L N) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (hL_top.const_mul_atTop (by positivity)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop K₀).mono fun N hKN ↦ ?_)
    have hcheb := meas_ge_le_variance_div_sq (hQ_lp σ₁ α₁ N) (mul_pos (half_pos hε) (hL_pos N hKN))
    rw [hQ_mean N] at hcheb; simp_rw [sub_zero] at hcheb
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hreal
    exact hreal.trans (div_le_div_of_nonneg_right (hQ_var N) (sq_nonneg _))
  · -- Q tail under P₂
    have hQ_mean : ∀ N, |∫ x, Q N x ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N)| ≤ C₃ := fun N ↦ by
      rw [integral_finset_sum_aux Finset.univ fun k _ ↦
        (integrable_eval_diagApproxLaw k
          ((memLp_normSq_div_sub_one _ _).integrable one_le_two)).const_mul _]
      calc |∑ k : shellIndexSet K₀ N,
              ∫ x, δ k.1 ^ 2 * (‖x k‖ ^ 2 / v₁ k.1 - 1) ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N)|
          ≤ ∑ k : shellIndexSet K₀ N,
              |∫ x, δ k.1 ^ 2 * (‖x k‖ ^ 2 / v₁ k.1 - 1) ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : shellIndexSet K₀ N, |δ k.1| ^ 3 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_const_mul,
              integral_eval_diagApproxLaw k (memLp_normSq_div_sub_one _ _).aestronglyMeasurable,
              integral_normSq_div_sub_one (hv₂ k.1)]
            have h1δ : v₂ k.1 / v₁ k.1 - 1 = δ k.1 := (deltaCoeff_def _ _ _ _ _ _ k.1).symm
            rw [h1δ, abs_mul, abs_pow]; ring
        _ ≤ C₃ := hC₃ N
    have hQ_var : ∀ N, Var[Q N; diagApproxLaw χ σ₂ α₂ ν K₀ N] ≤ 2 * C₃ := fun N ↦ by
      have hsum : Q N = ∑ k : shellIndexSet K₀ N,
          fun x : shellIndexSet K₀ N → ℂ ↦ δ k.1 ^ 2 * (‖x k‖ ^ 2 / v₁ k.1 - 1) := by
        ext x; simp [Q]
      rw [hsum, diagApproxLaw_def,
        variance_sum_pi fun k ↦ (memLp_normSq_div_sub_one _ _).const_mul _]
      calc ∑ k : shellIndexSet K₀ N,
            Var[fun z : ℂ ↦ δ k.1 ^ 2 * (‖z‖ ^ 2 / v₁ k.1 - 1);
              circularComplexGaussian (v₂ k.1)]
          ≤ ∑ k : shellIndexSet K₀ N, 2 * |δ k.1| ^ 3 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [variance_const_mul, variance_normSq_div_sub_one (hv₂ k.1)]
            have h1δ : v₂ k.1 / v₁ k.1 = 1 + δ k.1 := by dsimp [δ]; rw [deltaCoeff_def]; ring
            have hk := abs_le.mp (hδ_half k.1 (mem_shellIndexSet.mp k.2).1)
            have h4 : (δ k.1 ^ 2) ^ 2 = |δ k.1| ^ 4 := by rw [← sq_abs (δ k.1)]; ring
            have hsq1 : (1 + δ k.1) ^ 2 ≤ 4 := by nlinarith
            have h43 : |δ k.1| ^ 4 ≤ (1 / 2 : ℝ) * |δ k.1| ^ 3 := by
              rw [show |δ k.1| ^ 4 = |δ k.1| * |δ k.1| ^ 3 by ring]
              exact mul_le_mul_of_nonneg_right
                (hδ_half k.1 (mem_shellIndexSet.mp k.2).1) (pow_nonneg (abs_nonneg _) 3)
            rw [h1δ, h4]; nlinarith [pow_nonneg (abs_nonneg (δ k.1)) 3]
        _ = 2 * ∑ k : shellIndexSet K₀ N, |δ k.1| ^ 3 := by rw [← Finset.mul_sum]
        _ ≤ 2 * C₃ := mul_le_mul_of_nonneg_left (hC₃ N) (by norm_num)
    have hlim : Tendsto (fun N : ℕ ↦ (2 * C₃) / ((ε / 4) * L N) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (hL_top.const_mul_atTop (by positivity)))
    have hev_C₃ : ∀ᶠ N : ℕ in atTop, C₃ ≤ (ε / 4) * L N :=
      (hL_top.const_mul_atTop (by positivity)).eventually_ge_atTop C₃
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (((eventually_ge_atTop K₀).and hev_C₃).mono fun N ⟨hKN, hLC⟩ ↦ ?_)
    have hsub : {x | (ε / 2) * L N ≤ |Q N x|} ⊆
        {x | (ε / 4) * L N ≤ |Q N x - ∫ y, Q N y ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N)|} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have htri : |Q N x| ≤
          |Q N x - ∫ y, Q N y ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N)| +
          |∫ y, Q N y ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N)| := by
        simpa using abs_add_le (Q N x - ∫ y, Q N y ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N))
          (∫ y, Q N y ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N))
      linarith [hQ_mean N]
    have hcheb := meas_ge_le_variance_div_sq (hQ_lp σ₂ α₂ N) (c := (ε / 4) * L N)
      (mul_pos (div_pos hε (by norm_num)) (hL_pos N hKN))
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hreal
    exact (measureReal_mono hsub).trans
      (hreal.trans (div_le_div_of_nonneg_right (hQ_var N) (sq_nonneg _)))

end RadonNikodymAndBounds

/-! ### Main diagonal likelihood expansion theorem -/

section MainTheorem

/-- **Diagonal likelihood expansion**:
For two four-dimensional Matérn models `(σ₁, α₁, ν)` and `(σ₂, α₂, ν)` with `α₁ ≠ α₂`
satisfying the microergodic matching identity `σ₁² α₁^{2ν} = σ₂² α₂^{2ν}`, there exists a
frequency threshold `K₀ ≥ 2` such that for all `N ≥ K₀`, the diagonal Gaussian approximations
`𝐏_j^{diag}` satisfy:
1. Exact log-likelihood ratio decomposition
   `log (d𝐏₂^{diag} / d𝐏₁^{diag}) = S_N - L_N / 2 + R_N` almost surely under both `𝐏₁^{diag}`
   and `𝐏₂^{diag}`;
2. Score moments `𝔼₁^{diag}[S_N] = 0`, `Var₁^{diag}(S_N) = L_N`, `𝔼₂^{diag}[S_N] = L_N`,
   `Var₂^{diag}(S_N) = ∑_{k ∈ Λ_N} δ_k² (1 + δ_k)² ~ L_N`;
3. Remainder smallness `R_N = o_{𝐏_j^{diag}}(L_N)` for `j = 1, 2`;
4. Consistency of the normalized score `T_N^{diag} = S_N / L_N`: `T_N^{diag} → 0` in
   `𝐏₁^{diag}`-probability and `T_N^{diag} → 1` in `𝐏₂^{diag}`-probability. -/
theorem diagonal_likelihood_expansion
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧
      (∀ N : ℕ, K₀ ≤ N →
        ∀ᵐ x ∂(diagApproxLaw χ σ₁ α₁ ν K₀ N),
          Real.log (((diagApproxLaw χ σ₂ α₂ ν K₀ N).rnDeriv
            (diagApproxLaw χ σ₁ α₁ ν K₀ N) x).toReal) =
            diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x -
              (1 / 2 : ℝ) * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N +
              diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x) ∧
      (∀ N : ℕ, K₀ ≤ N →
        ∀ᵐ x ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N),
          Real.log (((diagApproxLaw χ σ₂ α₂ ν K₀ N).rnDeriv
            (diagApproxLaw χ σ₁ α₁ ν K₀ N) x).toReal) =
            diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x -
              (1 / 2 : ℝ) * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N +
              diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x) ∧
      (∀ N : ℕ,
        ∫ x, diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x ∂(diagApproxLaw χ σ₁ α₁ ν K₀ N) = 0) ∧
      (∀ N : ℕ,
        Var[diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N; diagApproxLaw χ σ₁ α₁ ν K₀ N] =
          infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) ∧
      (∀ N : ℕ,
        ∫ x, diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N) =
          infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) ∧
      (∀ N : ℕ,
        Var[diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N; diagApproxLaw χ σ₂ α₂ ν K₀ N] =
          ∑ k : shellIndexSet K₀ N,
            deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
              (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) ^ 2) ∧
      ((fun N : ℕ ↦
          ∑ k : shellIndexSet K₀ N,
            deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
              (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) ^ 2)
        ~[atTop] (fun N : ℕ ↦ infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun N : ℕ ↦ (diagApproxLaw χ σ₁ α₁ ν K₀ N).real
          {x | ε * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ≤
            |diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x|}) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun N : ℕ ↦ (diagApproxLaw χ σ₂ α₂ ν K₀ N).real
          {x | ε * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ≤
            |diagError χ σ₁ α₁ σ₂ α₂ ν K₀ N x|}) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun N : ℕ ↦ (diagApproxLaw χ σ₁ α₁ ν K₀ N).real
          {x | ε ≤ |diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x|}) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun N : ℕ ↦ (diagApproxLaw χ σ₂ α₂ ν K₀ N).real
          {x | ε ≤ |diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x - 1|}) atTop (𝓝 0)) := by
  obtain ⟨K₁, hK₁, c₁, c₂, hc₁, _, hbounds₁⟩ :=
    exists_threshold_deltaCoeff_bounds hχ hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne
  have hc₂ : 0 < c₂ := by
    have hsup0 : Finset.univ.sup (fun _ : Fin 4 ↦ K₁) = K₁ :=
      Finset.sup_const Finset.univ_nonempty K₁
    have hk_pos : 0 < ‖kVec (fun _ : Fin 4 ↦ K₁)‖ :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) (hsup0 ▸ sup_le_norm_kVec _)
    exact pos_of_mul_pos_left ((mul_pos hc₁ (Real.rpow_pos_of_pos hk_pos _)).trans_le
      ((hbounds₁ _ hsup0.ge).1.trans (hbounds₁ _ hsup0.ge).2.1)) (by positivity)
  let K₀ : ℕ := max K₁ (Nat.ceil (Real.sqrt (2 * c₂)))
  have hK₀ : 2 ≤ K₀ := le_trans hK₁ (le_max_left _ _)
  have hbounds : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      c₁ * ‖kVec k‖ ^ (-2 : ℝ) ≤ |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ∧
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ c₂ * ‖kVec k‖ ^ (-2 : ℝ) := fun k hk ↦
    ⟨(hbounds₁ k (le_trans (le_max_left _ _) hk)).1,
      (hbounds₁ k (le_trans (le_max_left _ _) hk)).2.1⟩
  obtain ⟨_, _, _, _, _, _, hL_pos, _, hL_top⟩ := log_growth_infoScale hK₀ hc₁
    (fun k hk ↦ (hbounds k hk).1) (fun k hk ↦ (hbounds k hk).2)
  have hδ_half : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ 1 / 2 := fun k hk ↦ by
    have hK_le : (K₀ : ℝ) ≤ ‖kVec k‖ := (Nat.cast_le.mpr hk).trans (sup_le_norm_kVec k)
    have hceil : (Nat.ceil (Real.sqrt (2 * c₂)) : ℝ) ≤ ‖kVec k‖ :=
      (Nat.cast_le.mpr (le_max_right _ _)).trans hK_le
    have hk_pos : 0 < ‖kVec k‖ := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) hK_le
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((Nat.le_ceil _).trans hceil) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    refine (hbounds k hk).2.trans ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le,
      Real.rpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hk_pos) zero_lt_two]
    linarith
  obtain ⟨C₃, _, hC₃⟩ := exists_cubic_sum_bound hK₀ hc₂ (fun k hk ↦ (hbounds k hk).2)
  have hmom := integral_diagScore_eq hχ hσ₁ hα₁ hσ₂ hα₂ hν K₀
  have hvar := variance_diagScore_eq hχ hσ₁ hα₁ hσ₂ hα₂ hν K₀
  have herr := diagError_tendsto_zero hχ hσ₁ hα₁ hσ₂ hα₂ hν hδ_half hC₃ hL_pos hL_top
  refine ⟨K₀, hK₀, fun N _ ↦ ?_, fun N _ ↦ ?_, fun N ↦ (hmom N).1, fun N ↦ (hvar N).1,
    fun N ↦ (hmom N).2, fun N ↦ (hvar N).2, ?_, herr.1, herr.2, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have hae := log_rnDeriv_diagApproxLaw_ae hχ hσ₁ hα₁ hσ₂ hα₂ hν K₀ N
    rw [ae_iff] at hae ⊢
    nth_rw 1 [diagApproxLaw_eq_withDensity hχ hσ₁ hα₁ hν K₀ N]
    exact withDensity_absolutelyContinuous _ _ hae
  · have hae := log_rnDeriv_diagApproxLaw_ae hχ hσ₁ hα₁ hσ₂ hα₂ hν K₀ N
    rw [ae_iff] at hae ⊢
    nth_rw 1 [diagApproxLaw_eq_withDensity hχ hσ₂ hα₂ hν K₀ N]
    exact withDensity_absolutelyContinuous _ _ hae
  · -- Variance asymptotic equivalence Var₂(S_N) ~ L_N
    refine Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_ge_atTop K₀).mono fun N hKN h0 ↦ absurd h0 (hL_pos N hKN).ne') |>.mpr ?_
    have hdiff : ∀ N : ℕ, K₀ ≤ N →
        |(∑ k : shellIndexSet K₀ N,
            deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
              (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) ^ 2) /
          infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N - 1| ≤
        ((5 / 2 : ℝ) * C₃) / infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := fun N hKN ↦ by
      have hLp := hL_pos N hKN
      rw [div_sub_one hLp.ne', abs_div, abs_of_pos hLp]
      refine div_le_div_of_nonneg_right ?_ hLp.le
      rw [infoScale_def, ← Finset.sum_coe_sort (shellIndexSet K₀ N)
        (fun k ↦ deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2), ← Finset.sum_sub_distrib]
      calc |∑ k : shellIndexSet K₀ N,
              (deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
                (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) ^ 2 -
                deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2)|
          ≤ ∑ k : shellIndexSet K₀ N,
              |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
                (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) ^ 2 -
                deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : shellIndexSet K₀ N, (5 / 2 : ℝ) * |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1| ^ 3 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk := hδ_half k.1 (mem_shellIndexSet.mp k.2).1
            have hid : deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
                  (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) ^ 2 -
                  deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 =
                deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 3 * (2 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) := by ring
            rw [hid, abs_mul, abs_pow]
            have h2δ : |2 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1| ≤ 5 / 2 := by
              rw [abs_le] at hk ⊢; constructor <;> linarith
            nlinarith [pow_nonneg (abs_nonneg (deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1)) 3]
        _ = (5 / 2 : ℝ) * ∑ k : shellIndexSet K₀ N, |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1| ^ 3 := by
            rw [← Finset.mul_sum]
        _ ≤ (5 / 2 : ℝ) * C₃ := mul_le_mul_of_nonneg_left (hC₃ N) (by norm_num)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun N : ℕ ↦ ((5 / 2 : ℝ) * C₃) / infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop K₀).mono fun N hKN ↦ ?_)
    simpa [Real.norm_eq_abs] using hdiff N hKN
  · -- Consistency of T_N^{diag} under P₁^{diag}
    have hS_lp : ∀ N, MemLp (diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N) 2 (diagApproxLaw χ σ₁ α₁ ν K₀ N) :=
      fun N ↦ memLp_finsetSum Finset.univ fun k _ ↦
        (memLp_eval_diagApproxLaw k (memLp_normSq_div_sub_one _ _)).const_mul _
    have hlim : Tendsto (fun N : ℕ ↦ (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹ / ε ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hL_top).div_const (ε ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop K₀).mono fun N hKN ↦ ?_)
    have hLp := hL_pos N hKN
    have hT_lp : MemLp (diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N) 2
        (diagApproxLaw χ σ₁ α₁ ν K₀ N) := (hS_lp N).const_mul _
    have hT_mean : ∫ x, diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x
        ∂(diagApproxLaw χ σ₁ α₁ ν K₀ N) = 0 := by
      simp only [diagNormalizedScore_def]; rw [integral_const_mul, (hmom N).1, mul_zero]
    have hT_var : Var[diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N; diagApproxLaw χ σ₁ α₁ ν K₀ N] =
        (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹ := by
      change Var[fun x ↦ diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x;
        diagApproxLaw χ σ₁ α₁ ν K₀ N] = (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹
      simp only [diagNormalizedScore_def]; rw [variance_const_mul, (hvar N).1]; field_simp [hLp.ne']
    have hcheb : (diagApproxLaw χ σ₁ α₁ ν K₀ N)
        {x | ε ≤ |diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x|} ≤
        ENNReal.ofReal ((infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹ / ε ^ 2) := by
      simpa [hT_mean, hT_var] using meas_ge_le_variance_div_sq hT_lp hε
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (inv_nonneg.mpr hLp.le) (sq_nonneg _))] at hreal
  · -- Consistency of T_N^{diag} under P₂^{diag}
    have hS_lp : ∀ N, MemLp (diagScore χ σ₁ α₁ σ₂ α₂ ν K₀ N) 2 (diagApproxLaw χ σ₂ α₂ ν K₀ N) :=
      fun N ↦ memLp_finsetSum Finset.univ fun k _ ↦
        (memLp_eval_diagApproxLaw k (memLp_normSq_div_sub_one _ _)).const_mul _
    have hlim : Tendsto (fun N : ℕ ↦ (4 * (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹) / ε ^ 2)
        atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hL_top).const_mul 4).div_const (ε ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop K₀).mono fun N hKN ↦ ?_)
    have hLp := hL_pos N hKN
    have hT_lp : MemLp (diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N) 2
        (diagApproxLaw χ σ₂ α₂ ν K₀ N) := (hS_lp N).const_mul _
    have hT_mean : ∫ x, diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x
        ∂(diagApproxLaw χ σ₂ α₂ ν K₀ N) = 1 := by
      simp only [diagNormalizedScore_def]
      rw [integral_const_mul, (hmom N).2, inv_mul_cancel₀ hLp.ne']
    have hT_var : Var[diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N; diagApproxLaw χ σ₂ α₂ ν K₀ N] ≤
        4 * (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹ := by
      change Var[fun x ↦ diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x;
        diagApproxLaw χ σ₂ α₂ ν K₀ N] ≤ 4 * (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹
      simp only [diagNormalizedScore_def]; rw [variance_const_mul, (hvar N).2]
      have hsum_le : ∑ k : shellIndexSet K₀ N,
            deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
              (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) ^ 2 ≤
          4 * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := by
        rw [infoScale_def, ← Finset.sum_coe_sort (shellIndexSet K₀ N)
          (fun k ↦ deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2), Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := abs_le.mp (hδ_half k.1 (mem_shellIndexSet.mp k.2).1)
        have hsq1 : (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) ^ 2 ≤ 4 := by nlinarith
        nlinarith [sq_nonneg (deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1)]
      calc ((infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹) ^ 2 *
            ∑ k : shellIndexSet K₀ N,
              deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1 ^ 2 *
                (1 + deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k.1) ^ 2
          ≤ ((infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹) ^ 2 *
              (4 * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
        _ = 4 * (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹ := by field_simp [hLp.ne']
    have hcheb : (diagApproxLaw χ σ₂ α₂ ν K₀ N)
        {x | ε ≤ |diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N x - 1|} ≤
        ENNReal.ofReal
          (Var[diagNormalizedScore χ σ₁ α₁ σ₂ α₂ ν K₀ N;
            diagApproxLaw χ σ₂ α₂ ν K₀ N] / ε ^ 2) := by
      simpa [hT_mean] using meas_ge_le_variance_div_sq hT_lp hε
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hreal
    exact hreal.trans (div_le_div_of_nonneg_right hT_var (sq_nonneg _))

end MainTheorem

end Papers.arxiv_2603_23959

end
