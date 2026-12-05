module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
public import Papers.arxiv_2608_10155.TestingBounds
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Mixture Chi-Squared Identity, Sphere Sub-Gaussianity, and Convex Ordering (`arXiv:2608.10155`)

This module formalizes the Ingster–Suslina Gaussian mixture chi-squared identity (Proposition C.1),
the uniform-sphere sub-Gaussian moment generating function bound used throughout Appendices C–E, and
the hypergeometric-binomial convex ordering and exponential moment bounds (Proposition D.1) from
`arXiv:2608.10155`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.gaussianSeqMeasure_eq_withDensity_nullSeqMeasure`,
  `Papers.arxiv_2608_10155.measurable_gaussianSeqMeasure`,
  `Papers.arxiv_2608_10155.one_add_chiSqDiv_bind_gaussianSeqMeasure`,
  `Papers.arxiv_2608_10155.one_add_toReal_chiSqDiv_bind_gaussianSeqMeasure`: Proposition C.1.
* `Papers.arxiv_2608_10155.integral_exp_inner_uniformSphereMeasure_le`: dimension-free
  sub-Gaussian MGF bound for the rescaled uniform sphere distribution.
* `Papers.arxiv_2608_10155.prop_convex_ordering`: Proposition D.1.

## Source correspondence

* `guess.tex` (`arXiv:2608.10155`):
  - `\label{prop:IngsterSuslina}`
  - `\label{prop:convex_ordering}`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Set Submodule InformationTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Proposition C.1: Ingster–Suslina Chi-Squared Mixture Identity -/

/-- Every Gaussian sequence measure $\mathcal{N}(\theta, I_d / n)$ is a probability measure. -/
instance isProbabilityMeasure_gaussianSeqMeasure (d n : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (gaussianSeqMeasure d n θ) := by
  rw [gaussianSeqMeasure_def]
  infer_instance

/-- Every null Gaussian sequence measure $\mathcal{N}(0, I_d / n)$ is a probability measure. -/
instance isProbabilityMeasure_nullSeqMeasure (d n : ℕ) :
    IsProbabilityMeasure (nullSeqMeasure d n) := by
  rw [nullSeqMeasure_def]
  infer_instance

private lemma posDef_inv_nat_smul_one (d : ℕ) {n : ℕ} (hn : 0 < n) :
    (((n : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))).PosDef := by
  have hc : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  exact Matrix.PosDef.smul Matrix.PosDef.one hc

/-- Radon–Nikodym likelihood ratio $L_{n,\theta}(x) = \exp(n \langle x, \theta \rangle -
\frac{n}{2} \|\theta\|_2^2)$ of $P_\theta$ with respect to $P_0$. -/
def gaussianSeqLikelihoodRatio {d : ℕ} (n : ℕ) (θ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp ((n : ℝ) * ⟪x, θ⟫ - (n : ℝ) * ‖θ‖ ^ 2 / 2)

lemma gaussianSeqLikelihoodRatio_def {d : ℕ} (n : ℕ) (θ x : EuclideanSpace ℝ (Fin d)) :
    gaussianSeqLikelihoodRatio n θ x =
      Real.exp ((n : ℝ) * ⟪x, θ⟫ - (n : ℝ) * ‖θ‖ ^ 2 / 2) := by rfl

/-- For $n > 0$, $P_\theta$ is `nullSeqMeasure d n` weighted by `gaussianSeqLikelihoodRatio`. -/
theorem gaussianSeqMeasure_eq_withDensity_nullSeqMeasure {d n : ℕ} (hn : 0 < n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianSeqMeasure d n θ =
      (nullSeqMeasure d n).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianSeqLikelihoodRatio n θ x)) := by
  set S : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • 1
  have hPosDef : S.PosDef := posDef_inv_nat_smul_one d hn
  have hf0 : Measurable (TauCeti.Probability.multivariateGaussianPDF 0 S) :=
    TauCeti.Probability.measurable_multivariateGaussianPDF 0 S
  have hg : Measurable (fun x ↦ ENNReal.ofReal (gaussianSeqLikelihoodRatio n θ x)) := by
    unfold gaussianSeqLikelihoodRatio
    fun_prop
  have hAssoc : ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (TauCeti.Probability.multivariateGaussianPDF 0 S)).withDensity
          (fun x ↦ ENNReal.ofReal (gaussianSeqLikelihoodRatio n θ x)) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun x ↦ TauCeti.Probability.multivariateGaussianPDF 0 S x *
          ENNReal.ofReal (gaussianSeqLikelihoodRatio n θ x)) := by
    ext A hA
    rw [withDensity_apply _ hA, setLIntegral_withDensity_eq_setLIntegral_mul _ hf0 hg hA,
      withDensity_apply _ hA]
    rfl
  rw [gaussianSeqMeasure_def, nullSeqMeasure_def, gaussianSeqMeasure_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hPosDef θ,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hPosDef 0, hAssoc]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only
  rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S x)]
  congr 1
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, gaussianSeqLikelihoodRatio]
  dsimp only
  have hSinv : S⁻¹ = (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine Matrix.inv_eq_left_inv ?_
    dsimp only [S]
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hn0, one_mul, one_smul]
  have hQuad : ∀ z : EuclideanSpace ℝ (Fin d),
      ⟪z, S⁻¹.toEuclideanLin z⟫ = (n : ℝ) * ‖z‖ ^ 2 := by
    intro z
    have hOne : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) z = z := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]
    rw [hSinv, map_smul, LinearMap.smul_apply, hOne, inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [sub_zero, hQuad x, hQuad (x - θ), mul_assoc ((2 * Real.pi) ^ _ * _), ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real]
  ring

/-- The map $\theta \mapsto \mathcal{N}(\theta, I_d / n)$ is measurable into the Giry monad. -/
theorem measurable_gaussianSeqMeasure (d : ℕ) {n : ℕ} (hn : 0 < n) :
    Measurable (gaussianSeqMeasure d n) := by
  have hEq : gaussianSeqMeasure d n = fun θ ↦
      (nullSeqMeasure d n).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianSeqLikelihoodRatio n θ x)) :=
    funext (gaussianSeqMeasure_eq_withDensity_nullSeqMeasure hn)
  rw [hEq]
  refine measurable_withDensity ?_
  exact ENNReal.measurable_ofReal.comp
    (by unfold gaussianSeqLikelihoodRatio; fun_prop : Continuous _).measurable

/-- **Proposition C.1 (`\label{prop:IngsterSuslina}`, extended-real identity)**: for $n > 0$ and any
probability distribution $\pi$ on `EuclideanSpace ℝ (Fin d)`,
$1 + \chi^2(\mathbb{E}_{\theta \sim \pi}[P_\theta], P_0) =
\iint \exp(n \langle \theta, \theta' \rangle) \, d\pi(\theta) \, d\pi(\theta')$ in
$\mathbb{R}_{\ge 0 \infty}$. -/
theorem one_add_chiSqDiv_bind_gaussianSeqMeasure {d n : ℕ} (hn : 0 < n)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π] :
    1 + chiSqDiv (π.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n) =
      ∫⁻ p, ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪p.1, p.2⟫)) ∂(π.prod π) := by
  set P₀ := nullSeqMeasure d n
  set L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun θ x ↦ ENNReal.ofReal (gaussianSeqLikelihoodRatio n θ x)
  have hL_meas : Measurable (Function.uncurry L) :=
    ENNReal.measurable_ofReal.comp
      (by unfold gaussianSeqLikelihoodRatio; fun_prop : Continuous _).measurable
  set M : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ∫⁻ θ, L θ x ∂π
  have hM_meas : Measurable M := hL_meas.lintegral_prod_left'
  have hL_int_one : ∀ θ, ∫⁻ x, L θ x ∂P₀ = 1 := by
    intro θ
    have h1 : (gaussianSeqMeasure d n θ) Set.univ = 1 := measure_univ
    rw [gaussianSeqMeasure_eq_withDensity_nullSeqMeasure hn θ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hBind_eq : π.bind (gaussianSeqMeasure d n) = P₀.withDensity M := by
    ext A hA
    rw [Measure.bind_apply hA (measurable_gaussianSeqMeasure d hn).aemeasurable,
      withDensity_apply _ hA]
    have hRewrite : (fun θ ↦ gaussianSeqMeasure d n θ A) =
        fun θ ↦ ∫⁻ x in A, L θ x ∂P₀ := by
      funext θ
      rw [gaussianSeqMeasure_eq_withDensity_nullSeqMeasure hn θ, withDensity_apply _ hA]
    rw [hRewrite, lintegral_lintegral_swap hL_meas.aemeasurable]
  have hM_int_one : ∫⁻ x, M x ∂P₀ = 1 := by
    calc
      ∫⁻ x, M x ∂P₀ = ∫⁻ θ, ∫⁻ x, L θ x ∂P₀ ∂π :=
        (lintegral_lintegral_swap hL_meas.aemeasurable).symm
      _ = ∫⁻ _, (1 : ℝ≥0∞) ∂π := by simp [hL_int_one]
      _ = 1 := by simp
  have hM_ae_lt_top : ∀ᵐ x ∂P₀, M x < ∞ :=
    ae_lt_top hM_meas (by rw [hM_int_one]; exact ENNReal.one_ne_top)
  have hAC : π.bind (gaussianSeqMeasure d n) ≪ P₀ := by
    rw [hBind_eq]
    exact withDensity_absolutelyContinuous P₀ M
  have hRN : (π.bind (gaussianSeqMeasure d n)).rnDeriv P₀ =ᵐ[P₀] M := by
    rw [hBind_eq]
    exact Measure.rnDeriv_withDensity P₀ hM_meas
  have hSqProd : ∫⁻ x, M x ^ 2 ∂P₀ =
      ∫⁻ p, ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪p.1, p.2⟫)) ∂(π.prod π) := by
    have hLx_meas : ∀ x, Measurable (fun θ ↦ L θ x) := fun x ↦
      ENNReal.measurable_ofReal.comp
        (by unfold gaussianSeqLikelihoodRatio; fun_prop : Continuous _).measurable
    have hM2 : ∀ x, M x ^ 2 = ∫⁻ p, L p.1 x * L p.2 x ∂(π.prod π) := by
      intro x
      dsimp only [M]
      rw [sq, ← lintegral_prod_mul (hLx_meas x).aemeasurable (hLx_meas x).aemeasurable]
    simp_rw [hM2]
    let G : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p x ↦ L p.1 x * L p.2 x
    have hGswap_eq : Function.uncurry (fun x p ↦ G p x) = fun w ↦ ENNReal.ofReal
        (gaussianSeqLikelihoodRatio n w.2.1 w.1 * gaussianSeqLikelihoodRatio n w.2.2 w.1) := by
      ext ⟨x, ⟨θ₁, θ₂⟩⟩
      simp [G, L, ENNReal.ofReal_mul (Real.exp_nonneg _), gaussianSeqLikelihoodRatio]
    have hGswap_meas : Measurable (Function.uncurry fun x p ↦ G p x) := by
      rw [hGswap_eq]
      exact ENNReal.measurable_ofReal.comp
        (by unfold gaussianSeqLikelihoodRatio; fun_prop : Continuous _).measurable
    change (∫⁻ x, ∫⁻ p, G p x ∂(π.prod π) ∂P₀) = _
    rw [lintegral_lintegral_swap hGswap_meas.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    have hG_p : ∀ x, G p x =
        ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪p.1, p.2⟫)) * L (p.1 + p.2) x := by
      intro x
      simp only [G, L, gaussianSeqLikelihoodRatio]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      rw [inner_add_right, norm_add_sq_real]
      ring
    simp_rw [hG_p]
    have hLp_meas : Measurable (L (p.1 + p.2)) :=
      ENNReal.measurable_ofReal.comp
        (by unfold gaussianSeqLikelihoodRatio; fun_prop : Continuous _).measurable
    rw [lintegral_const_mul _ hLp_meas, hL_int_one (p.1 + p.2), mul_one]
  rw [chiSqDiv_of_ac hAC]
  have hPointwise : ∀ᵐ x ∂P₀,
      ENNReal.ofReal ((((π.bind (gaussianSeqMeasure d n)).rnDeriv P₀ x).toReal - 1) ^ 2) +
        2 * M x = M x ^ 2 + 1 := by
    filter_upwards [hRN, hM_ae_lt_top] with x hx hxFin
    rw [hx]
    set m := (M x).toReal
    have hm_ofReal : ENNReal.ofReal m = M x := ENNReal.ofReal_toReal hxFin.ne
    have hAlg : (m - 1) ^ 2 + 2 * m = m ^ 2 + 1 := by ring
    calc
      ENNReal.ofReal ((m - 1) ^ 2) + 2 * M x
        = ENNReal.ofReal ((m - 1) ^ 2) + ENNReal.ofReal (2 * m) := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hm_ofReal]
      _ = ENNReal.ofReal ((m - 1) ^ 2 + 2 * m) :=
            (ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg zero_le_two ENNReal.toReal_nonneg)).symm
      _ = ENNReal.ofReal (m ^ 2 + 1) := by rw [hAlg]
      _ = ENNReal.ofReal (m ^ 2) + 1 := by
            rw [ENNReal.ofReal_add (sq_nonneg _) zero_le_one, ENNReal.ofReal_one]
      _ = M x ^ 2 + 1 := by
            rw [sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, hm_ofReal, ← sq]
  have hIntEq : (∫⁻ x, ENNReal.ofReal
        ((((π.bind (gaussianSeqMeasure d n)).rnDeriv P₀ x).toReal - 1) ^ 2) ∂P₀) + 2 =
      (∫⁻ x, M x ^ 2 ∂P₀) + 1 := by
    have hL : (∫⁻ x, (ENNReal.ofReal
          ((((π.bind (gaussianSeqMeasure d n)).rnDeriv P₀ x).toReal - 1) ^ 2) + 2 * M x) ∂P₀) =
        (∫⁻ x, ENNReal.ofReal
          ((((π.bind (gaussianSeqMeasure d n)).rnDeriv P₀ x).toReal - 1) ^ 2) ∂P₀) + 2 := by
      rw [lintegral_add_right _ (hM_meas.const_mul 2), lintegral_const_mul 2 hM_meas,
        hM_int_one, mul_one]
    have hR : ∫⁻ x, (M x ^ 2 + 1) ∂P₀ = (∫⁻ x, M x ^ 2 ∂P₀) + 1 := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul, measure_univ]
    rw [← hL, ← hR]
    exact lintegral_congr_ae hPointwise
  rw [← hSqProd]
  set A := ∫⁻ x, ENNReal.ofReal
    ((((π.bind (gaussianSeqMeasure d n)).rnDeriv P₀ x).toReal - 1) ^ 2) ∂P₀
  set B := ∫⁻ x, M x ^ 2 ∂P₀
  have hA2 : (1 + A) + 1 = B + 1 := by
    calc
      (1 + A) + 1 = A + 2 := by ring
      _ = B + 1 := hIntEq
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hA2

/-- **Proposition C.1 (`\label{prop:IngsterSuslina}`, real Bochner identity)**: when
$(\theta, \theta') \mapsto \exp(n \langle \theta, \theta' \rangle)$ is integrable under
$\pi \times \pi$, $\chi^2(P_\pi, P_0) < \infty$ and
$1 + \chi^2(P_\pi, P_0) = \iint \exp(n \langle \theta, \theta' \rangle) \, d(\pi \times \pi)$. -/
theorem one_add_toReal_chiSqDiv_bind_gaussianSeqMeasure {d n : ℕ} (hn : 0 < n)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π]
    (hInt : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp ((n : ℝ) * ⟪p.1, p.2⟫)) (π.prod π)) :
    chiSqDiv (π.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n) ≠ ∞ ∧
      1 + (chiSqDiv (π.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n)).toReal =
        ∫ p, Real.exp ((n : ℝ) * ⟪p.1, p.2⟫) ∂(π.prod π) := by
  have hId := one_add_chiSqDiv_bind_gaussianSeqMeasure hn π
  have hRhs : ∫⁻ p, ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪p.1, p.2⟫)) ∂(π.prod π) =
      ENNReal.ofReal (∫ p, Real.exp ((n : ℝ) * ⟪p.1, p.2⟫) ∂(π.prod π)) :=
    (ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).symm
  rw [hRhs] at hId
  have hFinSum : 1 + chiSqDiv (π.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n) ≠ ∞ := by
    rw [hId]
    exact ENNReal.ofReal_ne_top
  have hFin : chiSqDiv (π.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n) ≠ ∞ :=
    fun hTop ↦ hFinSum (by simp [hTop])
  refine ⟨hFin, ?_⟩
  have hNonneg : 0 ≤ ∫ p, Real.exp ((n : ℝ) * ⟪p.1, p.2⟫) ∂(π.prod π) :=
    integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hToReal := congrArg ENNReal.toReal hId
  rw [ENNReal.toReal_add ENNReal.one_ne_top hFin, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hNonneg] at hToReal
  exact hToReal

/-! ### 2. Uniform-Sphere Sub-Gaussian MGF Bound -/

section UniformSphereSubGaussian

private lemma half_sqrt_finrank_le_integral_norm_stdGaussian
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (2 : ℝ)⁻¹ * Real.sqrt (Module.finrank ℝ E : ℝ) ≤ ∫ g : E, ‖g‖ ∂stdGaussian E := by
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  have hm_pos_nat : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hm_ge_one_nat : 1 ≤ Module.finrank ℝ E := Nat.succ_le_of_lt hm_pos_nat
  have hm_ge_one : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_ge_one_nat
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge_one
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure m) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hm_pos.le
  have hLawSq : (stdGaussian E).map (fun x : E ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure m := by
    simp [m, TauCeti.Probability.stdGaussian_map_norm_sq]
  have hInt1 : Integrable (fun g : E ↦ ‖g‖) (stdGaussian E) :=
    IsGaussian.integrable_id.norm
  have hInt2 : Integrable (fun g : E ↦ ‖g‖ ^ 2) (stdGaussian E) := by
    have hMem2 := ProbabilityTheory.IsGaussian.memLp_id (stdGaussian E) 2 (by simp)
    simpa using hMem2.integrable_norm_pow (by norm_num)
  have hInt4 : Integrable (fun g : E ↦ ‖g‖ ^ 4) (stdGaussian E) := by
    have hMem4 := ProbabilityTheory.IsGaussian.memLp_id (stdGaussian E) 4 (by simp)
    simpa using hMem4.integrable_norm_pow (by norm_num)
  have hMeanSq : ∫ g : E, ‖g‖ ^ 2 ∂stdGaussian E = m := by
    have hMap := integral_map (μ := stdGaussian E)
      (φ := fun x : E ↦ ‖x‖ ^ 2) (by fun_prop) (f := fun y : ℝ ↦ y) (by fun_prop)
    rw [hLawSq, TauCeti.Probability.integral_id_chiSquaredMeasure hm_pos.le] at hMap
    exact hMap.symm
  have hMeanPow4 : ∫ g : E, ‖g‖ ^ 4 ∂stdGaussian E = 2 * m + m ^ 2 := by
    have hVar := TauCeti.Probability.variance_id_chiSquaredMeasure hm_pos.le
    have hIdL2 : MemLp id 2 (TauCeti.Probability.chiSquaredMeasure m) := by
      rw [← hLawSq]
      refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable (by fun_prop)).mpr ?_
      have hIntSq : Integrable (fun g : E ↦ (‖g‖ ^ 2) ^ 2) (stdGaussian E) := by
        convert hInt4 using 1
        ext g
        ring
      exact (memLp_two_iff_integrable_sq (by fun_prop)).mpr hIntSq
    rw [variance_eq_sub hIdL2] at hVar
    simp only [id_eq, Pi.pow_apply] at hVar
    rw [TauCeti.Probability.integral_id_chiSquaredMeasure hm_pos.le] at hVar
    have hSqChi : ∫ y : ℝ, y ^ 2 ∂TauCeti.Probability.chiSquaredMeasure m = 2 * m + m ^ 2 := by
      linarith
    have hMap := integral_map (μ := stdGaussian E)
      (φ := fun x : E ↦ ‖x‖ ^ 2) (by fun_prop) (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)
    rw [hLawSq, hSqChi] at hMap
    have hPow : ∀ g : E, (‖g‖ ^ 2) ^ 2 = ‖g‖ ^ 4 := fun g ↦ by ring
    simp_rw [hPow] at hMap
    exact hMap.symm
  set s : ℝ := Real.sqrt (2 * m)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hPoly : ∀ g : E, ‖g‖ ^ 2 / (2 * m) ≤
      (2 / 3 : ℝ) * (‖g‖ / s) + (1 / 3 : ℝ) * (‖g‖ ^ 4 / (4 * m ^ 2)) := by
    intro g
    set t : ℝ := ‖g‖ / s
    have ht_nonneg : 0 ≤ t := div_nonneg (norm_nonneg g) hs_pos.le
    have ht2 : ‖g‖ ^ 2 / (2 * m) = t ^ 2 := by
      rw [div_pow, hs_sq]
    have ht4 : ‖g‖ ^ 4 / (4 * m ^ 2) = t ^ 4 := by
      have hs4 : s ^ 4 = 4 * m ^ 2 := by
        calc
          s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = (2 * m) ^ 2 := by rw [hs_sq]
          _ = 4 * m ^ 2 := by ring
      rw [div_pow, hs4]
    rw [ht2, ht4]
    have hDiff : (2 / 3 : ℝ) * t + (1 / 3 : ℝ) * t ^ 4 - t ^ 2 =
        (1 / 3 : ℝ) * t * (t - 1) ^ 2 * (t + 2) := by ring
    have hNonneg : 0 ≤ (1 / 3 : ℝ) * t * (t - 1) ^ 2 * (t + 2) := by positivity
    linarith
  have hTerm1 : Integrable (fun g : E ↦ (2 / 3 : ℝ) * (‖g‖ / s)) (stdGaussian E) :=
    (hInt1.div_const s).const_mul (2 / 3)
  have hTerm2 : Integrable (fun g : E ↦ (1 / 3 : ℝ) * (‖g‖ ^ 4 / (4 * m ^ 2)))
      (stdGaussian E) := (hInt4.div_const (4 * m ^ 2)).const_mul (1 / 3)
  have hIntIneq : ∫ g : E, ‖g‖ ^ 2 / (2 * m) ∂stdGaussian E ≤
      ∫ g : E, ((2 / 3 : ℝ) * (‖g‖ / s) + (1 / 3 : ℝ) * (‖g‖ ^ 4 / (4 * m ^ 2))) ∂stdGaussian E :=
    integral_mono (hInt2.div_const (2 * m)) (hTerm1.add hTerm2) hPoly
  rw [integral_div, hMeanSq, integral_add hTerm1 hTerm2, integral_const_mul, integral_div,
    integral_const_mul, integral_div, hMeanPow4] at hIntIneq
  have hLhs : m / (2 * m) = (1 / 2 : ℝ) := by field_simp
  have hRhs4 : (2 * m + m ^ 2) / (4 * m ^ 2) ≤ (3 / 4 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hBound1 : (1 / 4 : ℝ) ≤ (2 / 3 : ℝ) * ((∫ g : E, ‖g‖ ∂stdGaussian E) / s) := by
    linarith
  have hBound2 : (3 / 8 : ℝ) * s ≤ ∫ g : E, ‖g‖ ∂stdGaussian E := by
    have h1 : (3 / 8 : ℝ) ≤ (∫ g : E, ‖g‖ ∂stdGaussian E) / s := by linarith
    rwa [le_div_iff₀ hs_pos] at h1
  have hSqrt : (2 : ℝ)⁻¹ * Real.sqrt m ≤ (3 / 8 : ℝ) * s := by
    change (2 : ℝ)⁻¹ * Real.sqrt m ≤ (3 / 8 : ℝ) * Real.sqrt (2 * m)
    rw [Real.sqrt_mul zero_le_two]
    have h2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg m]
  exact hSqrt.trans hBound2

/-- Sub-Gaussian moment generating function bound on the uniform sphere: for any nontrivial
finite-dimensional real inner product space $E$ of dimension $m = \mathrm{finrank}\,\mathbb{R}\,E$
and any $v \in E$,
$\int_{u \in S^{m-1}} \exp\langle v, \sqrt{m} u \rangle \, d\sigma(u) \le \exp(2 \|v\|^2)$. -/
theorem integral_exp_inner_uniformSphereMeasure_le
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (v : E) :
    ∫ u : Metric.sphere (0 : E) 1,
      Real.exp ⟪v, Real.sqrt (Module.finrank ℝ E : ℝ) • (u : E)⟫
        ∂TauCeti.Probability.uniformSphereMeasure E ≤
      Real.exp (2 * ‖v‖ ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have he_mem : (‖x₀‖)⁻¹ • x₀ ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  let e : Metric.sphere (0 : E) 1 := ⟨(‖x₀‖)⁻¹ • x₀, he_mem⟩
  set σ := TauCeti.Probability.uniformSphereMeasure E
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  set χ := TauCeti.Probability.chiMeasure m 1
  have : IsProbabilityMeasure σ := inferInstance
  have : IsProbabilityMeasure χ :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hm_pos.le zero_lt_one
  have hProd := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e
  set μR : ℝ := ∫ r : ℝ, r ∂χ
  have hμR_eq : μR = ∫ g : E, ‖g‖ ∂stdGaussian E := by
    have hNormLaw := TauCeti.Probability.stdGaussian_map_norm (E := E)
    have hMap := integral_map (μ := stdGaussian E) (φ := fun g : E ↦ ‖g‖) (by fun_prop)
      (f := fun r : ℝ ↦ r) (by fun_prop)
    simpa [μR, χ, m, hNormLaw] using hMap
  have hμR_ge : (2 : ℝ)⁻¹ * Real.sqrt m ≤ μR := by
    rw [hμR_eq]
    exact half_sqrt_finrank_le_integral_norm_stdGaussian E
  have hμR_pos : 0 < μR := lt_of_lt_of_le (by positivity) hμR_ge
  have hSymm : ∀ z : E, ∫ u : Metric.sphere (0 : E) 1, Real.exp ⟪z, (u : E)⟫ ∂σ =
      ∫ u : Metric.sphere (0 : E) 1, Real.cosh ⟪z, (u : E)⟫ ∂σ := by
    intro z
    have hNegMap :=
      LinearIsometryEquiv.map_uniformSphereMeasure (LinearIsometryEquiv.neg ℝ (E := E))
    let negS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
      Subtype.map (LinearIsometryEquiv.neg ℝ (E := E)) (fun x hx ↦ by simpa using hx)
    have hNegMeas : Measurable negS :=
      Measurable.subtype_map (LinearIsometryEquiv.neg ℝ (E := E)).continuous.measurable _
    have hIntZ := TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure (E := E) z
    have hIntNegZ := TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure (E := E) (-z)
    have hEqNeg : ∫ u : Metric.sphere (0 : E) 1, Real.exp (-⟪z, (u : E)⟫) ∂σ =
        ∫ u : Metric.sphere (0 : E) 1, Real.exp ⟪z, (u : E)⟫ ∂σ := by
      let fZ : Metric.sphere (0 : E) 1 → ℝ := fun u' ↦ Real.exp ⟪z, (u' : E)⟫
      have hfZ_meas : Measurable fZ := by unfold fZ; fun_prop
      have hStep1 : (fun u : Metric.sphere (0 : E) 1 ↦ Real.exp (-⟪z, (u : E)⟫)) =
          fun u ↦ fZ (negS u) := by
        ext u
        change Real.exp (-⟪z, (u : E)⟫) = Real.exp ⟪z, (-(u : E))⟫
        rw [inner_neg_right]
      have hStep2 := integral_map (μ := σ) (φ := negS) hNegMeas.aemeasurable
        (f := fZ) hfZ_meas.aestronglyMeasurable
      have hMapEq : σ.map negS = σ := hNegMap
      rw [hStep1, ← hStep2, hMapEq]
    have hCosh : ∀ u : Metric.sphere (0 : E) 1,
        Real.cosh ⟪z, (u : E)⟫ = (Real.exp ⟪z, (u : E)⟫ + Real.exp (-⟪z, (u : E)⟫)) / 2 :=
      fun u ↦ Real.cosh_eq ⟪z, (u : E)⟫
    simp_rw [hCosh, add_div]
    have hIntNeg' : Integrable (fun u : Metric.sphere (0 : E) 1 ↦ Real.exp (-⟪z, (u : E)⟫)) σ := by
      simpa [inner_neg_left] using hIntNegZ
    rw [integral_add (hIntZ.div_const 2) (hIntNeg'.div_const 2), integral_div, integral_div, hEqNeg]
    ring
  set w : E := (Real.sqrt m / μR) • v with hw_def
  have hRewriteW : ∀ u : Metric.sphere (0 : E) 1,
      Real.exp ⟪v, Real.sqrt m • (u : E)⟫ = Real.exp ⟪μR • w, (u : E)⟫ := by
    intro u
    congr 1
    rw [hw_def, smul_smul, mul_div_cancel₀ _ hμR_pos.ne', inner_smul_right, inner_smul_left]
    simp
  simp_rw [hRewriteW]
  rw [hSymm (μR • w)]
  have hLawZ : ∀ z : E, (stdGaussian E).map (innerSL ℝ z) =
      gaussianReal 0 (Real.toNNReal (‖z‖ ^ 2)) := by
    intro z
    rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ z), integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    simp [innerSL_apply_norm]
  have hMGF_pos : ∀ z : E, ∫ g : E, Real.exp ⟪z, g⟫ ∂stdGaussian E =
      Real.exp (‖z‖ ^ 2 / 2) := by
    intro z
    have hMGF := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := Real.toNNReal (‖z‖ ^ 2))) 1
    rw [← hLawZ z, mgf] at hMGF
    have hMap := integral_map (μ := stdGaussian E) (φ := innerSL ℝ z)
      (innerSL ℝ z).continuous.measurable.aemeasurable
      (f := fun y : ℝ ↦ Real.exp (1 * y)) (by fun_prop)
    rw [hMap, Real.coe_toNNReal _ (sq_nonneg ‖z‖)] at hMGF
    simpa [innerSL_apply_apply] using hMGF
  have hGaussInt : ∀ z : E, Integrable (fun g : E ↦ Real.exp ⟪z, g⟫) (stdGaussian E) := by
    intro z
    have hInt := integrable_exp_mul_gaussianReal (μ := 0) (v := Real.toNNReal (‖z‖ ^ 2)) 1
    rw [← hLawZ z] at hInt
    have hAESM : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (1 * y))
        ((stdGaussian E).map (innerSL ℝ z)) := by fun_prop
    have hComp := (integrable_map_measure hAESM
      (innerSL ℝ z).continuous.measurable.aemeasurable).mp hInt
    simpa [Function.comp_def, innerSL_apply_apply] using hComp
  have hGaussIntNeg : Integrable (fun g : E ↦ Real.exp (-⟪w, g⟫)) (stdGaussian E) := by
    simpa [inner_neg_left] using hGaussInt (-w)
  have hCoshGaussInt : Integrable (fun g : E ↦ Real.cosh ⟪w, g⟫) (stdGaussian E) := by
    have hEq : (fun g : E ↦ Real.cosh ⟪w, g⟫) =
        fun g ↦ (Real.exp ⟪w, g⟫ + Real.exp (-⟪w, g⟫)) / 2 :=
      funext fun g ↦ Real.cosh_eq ⟪w, g⟫
    rw [hEq]
    exact ((hGaussInt w).add hGaussIntNeg).div_const 2
  have hCoshGaussEq : ∫ g : E, Real.cosh ⟪w, g⟫ ∂stdGaussian E = Real.exp (‖w‖ ^ 2 / 2) := by
    have hEq : (fun g : E ↦ Real.cosh ⟪w, g⟫) =
        fun g ↦ (Real.exp ⟪w, g⟫ + Real.exp (-⟪w, g⟫)) / 2 :=
      funext fun g ↦ Real.cosh_eq ⟪w, g⟫
    have hNegEq : (fun g : E ↦ Real.exp (-⟪w, g⟫)) = fun g ↦ Real.exp ⟪-w, g⟫ :=
      funext fun g ↦ by simp
    rw [hEq, integral_div, integral_add (hGaussInt w) hGaussIntNeg, hNegEq, hMGF_pos w,
      hMGF_pos (-w), norm_neg]
    ring
  have hPolar : ∀ g : E, ‖g‖ • (TauCeti.sphereDirection e g : E) = g := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    · rw [TauCeti.coe_sphereDirection_of_ne_zero e hg, NormedSpace.normalize, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_smul]
  let Φ : E → Metric.sphere (0 : E) 1 × ℝ := fun g ↦ (TauCeti.sphereDirection e g, ‖g‖)
  have hΦ_meas : Measurable Φ := (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
  let F : Metric.sphere (0 : E) 1 × ℝ → ℝ := fun p ↦ Real.cosh (p.2 * ⟪w, (p.1 : E)⟫)
  have hF_meas : Measurable F := by
    unfold F
    fun_prop
  have hCompEq : ∀ g : E, F (Φ g) = Real.cosh ⟪w, g⟫ := by
    intro g
    simp only [F, Φ]
    rw [← inner_smul_right, hPolar g]
  have hF_int : Integrable F (σ.prod χ) := by
    rw [← hProd]
    refine (integrable_map_measure hF_meas.aestronglyMeasurable hΦ_meas.aemeasurable).mpr ?_
    simpa [Function.comp_def, hCompEq] using hCoshGaussInt
  have hF_eq : ∫ p, F p ∂(σ.prod χ) = Real.exp (‖w‖ ^ 2 / 2) := by
    rw [← hProd, integral_map hΦ_meas.aemeasurable hF_meas.aestronglyMeasurable]
    simp_rw [hCompEq]
    exact hCoshGaussEq
  have hR_int : Integrable id χ := by
    have hNormLaw := TauCeti.Probability.stdGaussian_map_norm (E := E)
    have hInt1 : Integrable (fun g : E ↦ ‖g‖) (stdGaussian E) :=
      IsGaussian.integrable_id.norm
    have hMapInt : Integrable id ((stdGaussian E).map (fun g : E ↦ ‖g‖)) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable
        measurable_norm.aemeasurable).mpr hInt1
    rwa [hNormLaw] at hMapInt
  have hJensen : ∀ᵐ (u : Metric.sphere (0 : E) 1) ∂σ,
      Real.cosh ⟪μR • w, (u : E)⟫ ≤ ∫ r : ℝ, F (u, r) ∂χ := by
    filter_upwards [hF_int.prod_right_ae] with u huInt
    set c : ℝ := ⟪w, (u : E)⟫
    have hConv : ConvexOn ℝ Set.univ (fun r : ℝ ↦ Real.cosh (r * c)) := by
      have hExpPos : ConvexOn ℝ Set.univ (fun r : ℝ ↦ Real.exp (c * r)) :=
        convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ c)
      have hExpNeg : ConvexOn ℝ Set.univ (fun r : ℝ ↦ Real.exp ((-c) * r)) :=
        convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (-c))
      have hSum := hExpPos.add hExpNeg
      have hScale := hSum.smul (by positivity : (0 : ℝ) ≤ 2⁻¹)
      refine hScale.congr fun r _ ↦ ?_
      simp [Real.cosh_eq, mul_comm r c, div_eq_inv_mul]
    have hCont : ContinuousOn (fun r : ℝ ↦ Real.cosh (r * c)) Set.univ :=
      (by fun_prop : Continuous fun r : ℝ ↦ Real.cosh (r * c)).continuousOn
    have hJ := hConv.map_integral_le hCont isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ trivial) hR_int huInt
    simpa [F, c, μR, inner_smul_left] using hJ
  have hCoshSphereInt : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
      Real.cosh ⟪μR • w, (u : E)⟫) σ := by
    have h1 := TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure (E := E) (μR • w)
    have h2 : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        Real.exp (-⟪μR • w, (u : E)⟫)) σ := by
      simpa [inner_neg_left] using
        TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure (E := E) (-(μR • w))
    have hEq : (fun u : Metric.sphere (0 : E) 1 ↦ Real.cosh ⟪μR • w, (u : E)⟫) =
        fun u : Metric.sphere (0 : E) 1 ↦
          (Real.exp ⟪μR • w, (u : E)⟫ + Real.exp (-⟪μR • w, (u : E)⟫)) / 2 :=
      funext fun u ↦ Real.cosh_eq _
    rw [hEq]
    exact (h1.add h2).div_const 2
  have hIntLe : ∫ u : Metric.sphere (0 : E) 1, Real.cosh ⟪μR • w, (u : E)⟫ ∂σ ≤
      Real.exp (‖w‖ ^ 2 / 2) := by
    calc
      ∫ u : Metric.sphere (0 : E) 1, Real.cosh ⟪μR • w, (u : E)⟫ ∂σ
        ≤ ∫ u : Metric.sphere (0 : E) 1, (∫ r : ℝ, F (u, r) ∂χ) ∂σ :=
            integral_mono_ae hCoshSphereInt hF_int.integral_prod_left hJensen
      _ = ∫ p, F p ∂(σ.prod χ) := (integral_prod F hF_int).symm
      _ = Real.exp (‖w‖ ^ 2 / 2) := hF_eq
  refine hIntLe.trans (Real.exp_le_exp.mpr ?_)
  have hw_norm : ‖w‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
    rw [hw_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hRatio : Real.sqrt m / μR ≤ 2 := by
      rw [div_le_iff₀ hμR_pos]
      linarith
    have hSq : (Real.sqrt m / μR) ^ 2 ≤ 4 := by
      have h0 : 0 ≤ Real.sqrt m / μR := div_nonneg (Real.sqrt_nonneg m) hμR_pos.le
      nlinarith
    exact mul_le_mul_of_nonneg_right hSq (sq_nonneg ‖v‖)
  linarith

end UniformSphereSubGaussian

/-! ### 3. Proposition D.1: Hypergeometric and Binomial Convex Ordering -/

/-- **Proposition D.1**: for
$X \sim \mathrm{Hypergeometric}(N, k, n)$ and $Y \sim \mathrm{Binomial}(n, k/N)$ with $k \le N$,
$n \le N$, and $p = k/N \in [0, 1]$:
1. $\mathbb{E}[f(X)] \le \mathbb{E}[f(Y)]$ for every function $f : \mathbb{R} \to \mathbb{R}$
   convex on $[0, n]$ (in particular for every globally convex $f$), and
2. for every $\lambda \in \mathbb{R}$,
   $\mathbb{E}[e^{\lambda X}] \le \mathbb{E}[e^{\lambda Y}] =
   (1 - \frac{k}{N} + \frac{k}{N} e^\lambda)^n \le \exp(\frac{k n}{N} (e^\lambda - 1))$. -/
theorem prop_convex_ordering {N k n : ℕ} (hk : k ≤ N) (hn : n ≤ N)
    {p : unitInterval} (hp : (p : ℝ) = (k : ℝ) / N) :
    (∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) n) f →
      ∫ x, f x ∂((TauCeti.Probability.hypergeometricMeasure N k n).map (Nat.cast : ℕ → ℝ)) ≤
        ∫ y, f y ∂Bin(ℝ, n, p)) ∧
    (∀ t : ℝ,
      mgf id ((TauCeti.Probability.hypergeometricMeasure N k n).map (Nat.cast : ℕ → ℝ)) t ≤
        mgf id Bin(ℝ, n, p) t ∧
      mgf id Bin(ℝ, n, p) t =
        (1 - (k : ℝ) / N + ((k : ℝ) / N) * Real.exp t) ^ n ∧
      (1 - (k : ℝ) / N + ((k : ℝ) / N) * Real.exp t) ^ n ≤
        Real.exp (((k : ℝ) * n / N) * (Real.exp t - 1))) := by
  refine ⟨fun f hf ↦
    TauCeti.Probability.integral_map_cast_hypergeometricMeasure_le_binomial hk hn hp hf,
    fun t ↦ ⟨TauCeti.Probability.mgf_id_map_cast_hypergeometricMeasure_le_binomial hk hn hp t,
      ?_, ?_⟩⟩
  · rw [TauCeti.Probability.mgf_id_map_cast_binomial, hp]
  · have hexp := ProbabilityTheory.mgf_id_map_cast_binomial_le_exp n p t
    rw [TauCeti.Probability.mgf_id_map_cast_binomial, hp] at hexp
    convert hexp using 2
    ring

end Papers.arxiv_2608_10155
