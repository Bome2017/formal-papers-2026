module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato de Paula, Helena Mouriño, Tiago Dias
   Domingues, "Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of
   Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference",
   arXiv:2605.07829 (v1), https://arxiv.org/abs/2605.07829v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_07829.CramerMLE
public import Papers.arxiv_2605_07829.Defs
public import Papers.arxiv_2605_07829.LocalRegularity
public import Papers.arxiv_2605_07829.SmsnModel

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Papers.arxiv_2605_07829.RocAndCutoff
import Papers.arxiv_2605_07829.SeparateMLE
import Papers.arxiv_2605_07829.YoudenAndAsymptotics
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Concrete Non-Vacuity Witnesses for Skew-Normal Cutoffs and Separate-Group MLE Asymptotics

Intended-domain non-vacuity witnesses (`arXiv:2605.07829v1`) under standard Lean axioms:
* `Papers.arxiv_2605_07829.exists_skewNormal_asymmetric_smsn_cutoff_witness`: skewed
  ($\alpha = 1$) pair (`costPrevRatio = 4 / 15 < 1`) instantiating Props 5.2, 5.3, 5.7, 5.10 &
  Thms 5.5, 5.12.
* `exists_separateMLE_smsn_iid_witness`: `Fin 2` Gaussian SMSN submodel verifying all 17
  `IsRegularParametricModel` conditions, box MLEs
  `IsEmpiricalMaximizerOn`, and Prop 5.14 with `0 < V_sep`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_07829

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Shared Boundary-Limit, Euclidean, and Skew-Normal MLR Helpers -/

private lemma abs_coord_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma norm_fin2_le (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]⟩

private lemma opNorm_toEuclideanCLM_fin2_le (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hrow (i : Fin 2) : |(Matrix.toEuclideanCLM (𝕜 := ℝ) M v) i| ≤
      (|M i 0| + |M i 1|) * ‖v‖ := by
    simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (abs_coord_le_norm v 0) (abs_nonneg _)))
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (abs_coord_le_norm v 1) (abs_nonneg _))))
  linarith [norm_fin2_le (Matrix.toEuclideanCLM (𝕜 := ℝ) M v), hrow 0, hrow 1]

private lemma tendstoInDistribution_sqrt_inv_smul_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θStar : EuclideanSpace ℝ ι) :
    let P : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (1 : Matrix ι ι ℝ)
    TendstoInDistribution (fun (n : ℕ) z ↦ √(n : ℝ) • ((θStar + (√(n : ℝ))⁻¹ • z) - θStar))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ P) P := by
  intro P; refine ⟨fun _ ↦ by fun_prop, aemeasurable_id, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn; apply ProbabilityMeasure.toMeasure_injective
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  change Measure.map id P =
    Measure.map (fun z : EuclideanSpace ℝ ι ↦ √(n : ℝ) • ((θStar + (√(n : ℝ))⁻¹ • z) - θStar)) P
  rw [show (fun z : EuclideanSpace ℝ ι ↦ √(n : ℝ) • ((θStar + (√(n : ℝ))⁻¹ • z) - θStar)) = id
    from funext fun z ↦ by ext i; simp [smul_smul, mul_inv_cancel₀ hs]]

private lemma tendstoInDistribution_congr_measure {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P Q : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    [∀ m, IsProbabilityMeasure (Q m)] {l : Filter ℕ} {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {F : (m : ℕ) → Ω m → E} {Z : Ω' → E}
    (hPQ : ∀ m, P m = Q m) (h : TendstoInDistribution F l Z P P') :
    TendstoInDistribution F l Z Q P' := by
  rcases h with ⟨h1, h2, h3⟩; refine ⟨fun m ↦ (hPQ m ▸ h1 m), h2, h3.congr fun m ↦ ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (F m) (P m) = Measure.map (F m) (Q m); rw [hPQ m]

private lemma snLocationShift_cutoff_data (α π₀ π₁ : ℝ) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) :
    let θ₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![0, 0, α]
    let θ₁ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![2, 0, α]
    let f₀ : ℝ → ℝ := fun c ↦ snParamPDF c θ₀; let f₁ : ℝ → ℝ := fun c ↦ snParamPDF c θ₁
    let P₀ : Measure ℝ := snParamMeasure θ₀; let P₁ : Measure ℝ := snParamMeasure θ₁
    ∃ a b cStar₀ cY : ℝ, a < b ∧ cStar₀ ∈ Ioo a b ∧ cY ∈ Ioo a b ∧
      ContinuousOn (cdf P₀) (Icc a b) ∧ ContinuousOn (cdf P₁) (Icc a b) ∧
      (∀ c ∈ Ioo a b, HasDerivAt (cdf P₀) (f₀ c) c) ∧
      (∀ c ∈ Ioo a b, HasDerivAt (cdf P₁) (f₁ c) c) ∧ ContinuousOn f₀ (Ioo a b) ∧
      ContinuousOn f₁ (Ioo a b) ∧ StrictMonoOn (likelihoodRatio f₀ f₁) (Ioo a b) ∧
      (∃ La : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[>] a) (𝓝 La) ∧
        La < (costPrevRatio 1 3 π₀ π₁ : EReal)) ∧
      (∃ Lb : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[<] b) (𝓝 Lb) ∧
        (costPrevRatio 1 3 π₀ π₁ : EReal) < Lb) ∧
      (∃ La : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[>] a) (𝓝 La) ∧
        La < 1) ∧
      (∃ Lb : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[<] b) (𝓝 Lb) ∧
        1 < Lb) ∧ optimalCutoffSet a b 1 3 π₀ π₁ (cdf P₀) (cdf P₁) = {cStar₀} ∧
      youdenMaximizerSet a b P₀ P₁ = {cY} ∧ estimatingFunction 1 3 π₀ π₁ f₀ f₁ cStar₀ = 0 ∧
      likelihoodRatio f₀ f₁ cStar₀ = costPrevRatio 1 3 π₀ π₁ ∧ likelihoodRatio f₀ f₁ cY = 1 := by
  intro θ₀ θ₁ f₀ f₁ P₀ P₁
  have hτ : 0 < costPrevRatio 1 3 π₀ π₁ := costPrevRatio_pos zero_lt_one (by norm_num) hπ₀ hπ₁
  obtain ⟨a, b, hab, ha_lt, hb_gt⟩ :=
    exists_snLocationShift_bracket (by norm_num : (0 : ℝ) < 2) 0 α hτ
  have hF₀_c := (continuous_cdf_snParamMeasure θ₀).continuousOn (s := Icc a b)
  have hF₁_c := (continuous_cdf_snParamMeasure θ₁).continuousOn (s := Icc a b)
  have hF₀_d : ∀ c ∈ Ioo a b, HasDerivAt (cdf P₀) (f₀ c) c :=
    fun c _ ↦ hasDerivAt_cdf_snParamMeasure θ₀ c
  have hF₁_d : ∀ c ∈ Ioo a b, HasDerivAt (cdf P₁) (f₁ c) c :=
    fun c _ ↦ hasDerivAt_cdf_snParamMeasure θ₁ c
  have hf₀_c := (continuous_snParamPDF θ₀).continuousOn (s := Ioo a b)
  have hf₁_c := (continuous_snParamPDF θ₁).continuousOn (s := Ioo a b)
  have hmlr : StrictMonoOn (likelihoodRatio f₀ f₁) (Ioo a b) :=
    (strictMono_likelihoodRatio_snLocationShift (by norm_num : (0 : ℝ) < 2) 0 α).strictMonoOn _
  have hLR_c : Continuous (likelihoodRatio f₀ f₁) := by
    rw [likelihoodRatio_def]; exact (continuous_snParamPDF θ₁).div (continuous_snParamPDF θ₀)
      fun c ↦ (snParamPDF_pos c θ₀).ne'
  have hlim_lt {r : ℝ} (hr : likelihoodRatio f₀ f₁ a < r) : ∃ La : EReal,
      Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[>] a) (𝓝 La) ∧ La < (r : EReal) :=
    ⟨_, (EReal.tendsto_coe.mpr (hLR_c.tendsto a)).mono_left nhdsWithin_le_nhds,
      EReal.coe_lt_coe_iff.mpr hr⟩
  have hlim_gt {r : ℝ} (hr : r < likelihoodRatio f₀ f₁ b) : ∃ Lb : EReal,
      Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[<] b) (𝓝 Lb) ∧ (r : EReal) < Lb :=
    ⟨_, (EReal.tendsto_coe.mpr (hLR_c.tendsto b)).mono_left nhdsWithin_le_nhds,
      EReal.coe_lt_coe_iff.mpr hr⟩
  have hLa_c := hlim_lt (lt_of_lt_of_le ha_lt (min_le_right _ _))
  have hLb_c := hlim_gt (lt_of_le_of_lt (le_max_right _ _) hb_gt)
  have hLa_1 := hlim_lt (lt_of_lt_of_le ha_lt (min_le_left _ _))
  have hLb_1 := hlim_gt (lt_of_le_of_lt (le_max_left _ _) hb_gt)
  obtain ⟨⟨cStar₀, ⟨hcStar₀_m, hcStar₀_lr⟩, _⟩, hopt⟩ := existsUnique_optimalCutoff_of_mlr hab
    zero_lt_one (by norm_num) hπ₀ hπ₁ hF₀_c hF₁_c hF₀_d hF₁_d hf₀_c hf₁_c
    (fun c _ ↦ snParamPDF_pos c θ₀) hmlr hLa_c hLb_c
  obtain ⟨⟨cY, ⟨hcY_m, hcY_lr⟩, _⟩, hyoud⟩ := existsUnique_youdenCutoff_of_mlr hab hF₀_c hF₁_c
    hF₀_d hF₁_d hf₀_c hf₁_c (fun c _ ↦ snParamPDF_pos c θ₀) hmlr hLa_1 hLb_1
  have hR_d : ∀ c ∈ Ioo a b, HasDerivAt (misclassificationRisk 1 3 π₀ π₁ (cdf P₀) (cdf P₁))
      (estimatingFunction 1 3 π₀ π₁ f₀ f₁ c) c :=
    fun c hc ↦ hasDerivAt_misclassificationRisk (hF₀_d c hc) (hF₁_d c hc)
  have hcStar₀_s := (hopt cStar₀ hcStar₀_m hcStar₀_lr).1
  exact ⟨a, b, cStar₀, cY, hab, hcStar₀_m, hcY_m, hF₀_c, hF₁_c, hF₀_d, hF₁_d, hf₀_c, hf₁_c,
    hmlr, hLa_c, hLb_c, hLa_1, hLb_1, hcStar₀_s, (hyoud cY hcY_m hcY_lr).1,
    estimatingFunction_eq_zero_of_mem_optimalCutoffSet hcStar₀_m
      (hcStar₀_s ▸ mem_singleton cStar₀) hR_d,
    likelihoodRatio_eq_costPrevRatio_of_mem_optimalCutoffSet (by norm_num) hπ₁ hcStar₀_m
      (hcStar₀_s ▸ mem_singleton cStar₀) hR_d (snParamPDF_pos cStar₀ θ₀).ne', hcY_lr⟩

/-! ### 2. Skewed Non-Gaussian (`α = 1`) Asymmetric Cutoff Witness -/

/-- Joint intended-domain non-vacuity witness for a genuinely skewed (`α = 1 ≠ 0`) skew-normal pair
with `costPrevRatio = 4 / 15 < 1` (`lam₀ = 1`, `lam₁ = 3`, `π₀ = 4 / 9`, `π₁ = 5 / 9`),
instantiating Propositions 5.2, 5.3, 5.7, 5.10 and Theorems 5.5, 5.12. -/
theorem exists_skewNormal_asymmetric_smsn_cutoff_witness :
    let θStar₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![0, 0, 1]
    let θStar₁ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![2, 0, 1]
    let θStar : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) := joinParams θStar₀ θStar₁
    let f₀ : ℝ → ℝ := fun c ↦ snParamPDF c θStar₀; let f₁ : ℝ → ℝ := fun c ↦ snParamPDF c θStar₁
    let P₀ : Measure ℝ := snParamMeasure θStar₀; let P₁ : Measure ℝ := snParamMeasure θStar₁
    let φ := jointEstimatingFunction 1 3 (4 / 9) (5 / 9) snParamPDF snParamPDF
    let P : ℕ → Measure (EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) :=
      fun _ ↦ multivariateGaussian 0 (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
    let θHat : ℕ → EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) → EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) :=
      fun n z ↦ θStar + (√(n : ℝ))⁻¹ • z
    θStar₀ 2 ≠ 0 ∧ θStar₁ 2 ≠ 0 ∧ costPrevRatio 1 3 (4 / 9) (5 / 9) = 4 / 15 ∧
      costPrevRatio 1 3 (4 / 9) (5 / 9) < 1 ∧ ∃ a b cStar₀ cY : ℝ, a < b ∧ cStar₀ ∈ Ioo a b ∧
        cY ∈ Ioo a b ∧ cStar₀ < cY ∧ (optimalCutoffSet a b 1 3 (4 / 9) (5 / 9)
          (cdf P₀) (cdf P₁)).Nonempty ∧ estimatingFunction 1 3 (4 / 9) (5 / 9) f₀ f₁ cStar₀ = 0 ∧
        likelihoodRatio f₀ f₁ cStar₀ = costPrevRatio 1 3 (4 / 9) (5 / 9) ∧
        optimalCutoffSet a b 1 3 (4 / 9) (5 / 9) (cdf P₀) (cdf P₁) = {cStar₀} ∧
        youdenMaximizerSet a b P₀ P₁ = {cY} ∧ likelihoodRatio f₀ f₁ cY = 1 ∧
        (deriv (logLikelihoodRatio f₀ f₁) cY = (deriv f₁ cY - deriv f₀ cY) / f₁ cY ∧
          deriv (logLikelihoodRatio f₀ f₁) cY = (deriv f₁ cY - deriv f₀ cY) / f₀ cY) ∧
        (∃ cOpt : ℝ → ℝ, cOpt 0 = cY ∧ (∀ᶠ δ in 𝓝 0, cOpt δ ∈ Ioo a b ∧
            likelihoodRatio f₀ f₁ (cOpt δ) = Real.exp δ) ∧
          ((fun δ : ℝ ↦ cOpt δ - cY - δ / deriv (logLikelihoodRatio f₀ f₁) cY) =o[𝓝 0]
            fun δ : ℝ ↦ δ)) ∧ 0 < deriv (fun c ↦ φ c θStar) cStar₀ ∧
        (∃ (U₁ : Set (EuclideanSpace ℝ (Fin 3 ⊕ Fin 3))) (W₁ : Set ℝ)
            (c₁ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) → ℝ), IsOpen U₁ ∧ θStar ∈ U₁ ∧ IsOpen W₁ ∧
          W₁ ⊆ Ioo a b ∧ cStar₀ ∈ W₁ ∧ Measurable c₁ ∧ ContDiffOn ℝ 1 c₁ U₁ ∧ c₁ θStar = cStar₀ ∧
          (∀ θ ∈ U₁, ∀ c ∈ W₁, φ c θ = 0 ↔ c = c₁ θ) ∧ (∀ g : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) → ℝ,
            ContinuousOn g U₁ → MapsTo g U₁ (Ioo a b) → (∀ θ ∈ U₁, φ (g θ) θ = 0) →
            g θStar = cStar₀ → EqOn g c₁ U₁) ∧ (∀ θ ∈ U₁, gradTheta (fun _ t ↦ c₁ t) 0 θ =
            -(deriv (fun c ↦ φ c θ) (c₁ θ))⁻¹ • gradTheta φ (c₁ θ) θ)) ∧
        let gradCStar := -(deriv (fun c ↦ φ c θStar) cStar₀)⁻¹ • gradTheta φ cStar₀ θStar
        let V_var := asymptoticCutoffVariance (gradTheta φ cStar₀ θStar)
          (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) (deriv (fun c ↦ φ c θStar) cStar₀)
        ∃ (U₂ : Set (EuclideanSpace ℝ (Fin 3 ⊕ Fin 3))) (W₂ : Set ℝ)
            (c₂ : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) → ℝ), IsOpen U₂ ∧ θStar ∈ U₂ ∧ IsOpen W₂ ∧
          W₂ ⊆ Ioo a b ∧ cStar₀ ∈ W₂ ∧ Measurable c₂ ∧ ContDiffOn ℝ 1 c₂ U₂ ∧ c₂ θStar = cStar₀ ∧
          (∀ θ ∈ U₂, ∀ c ∈ W₂, φ c θ = 0 ↔ c = c₂ θ) ∧ (∀ ε > 0, Tendsto
            (fun n ↦ (P n).real {ω | ε ≤ |c₂ (θHat n ω) - cStar₀|}) atTop (𝓝 0)) ∧
          IsLittleOP P (fun n ω ↦ c₂ (θHat n ω) - cStar₀) (fun _ ↦ 1) ∧
          IsLittleOP P (fun n ω ↦ c₂ (θHat n ω) - cStar₀ - ⟪gradCStar, θHat n ω - θStar⟫)
            (fun n ↦ (√(n : ℝ))⁻¹) ∧ ∀ {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
            [IsProbabilityMeasure P''] {W : Ω'' → ℝ}, HasLaw W (gaussianReal 0
              ⟨V_var, asymptoticCutoffVariance_nonneg _ Matrix.PosSemidef.one _⟩) P'' →
            TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (c₂ (θHat n ω) - cStar₀)) atTop
              W P P'' := by
  intro θStar₀ θStar₁ θStar f₀ f₁ P₀ P₁ φ P θHat
  have hcpr : costPrevRatio 1 3 (4 / 9) (5 / 9) = 4 / 15 := by rw [costPrevRatio_apply]; norm_num
  have hcpr_lt : costPrevRatio 1 3 (4 / 9) (5 / 9) < 1 := by rw [hcpr]; norm_num
  have h1 : (1 : ℝ) = costPrevRatio 1 1 1 1 := by rw [costPrevRatio_apply]; norm_num
  obtain ⟨a, b, cStar₀, cY, hab, hcStar₀_m, hcY_m, hF₀_c, hF₁_c, hF₀_d, hF₁_d, hf₀_c, hf₁_c,
    hmlr, hLa_c, hLb_c, hLa_1, hLb_1, hcStar₀_s, hcY_s, hcStar₀_z, hcStar₀_lr, hcY_lr⟩ :=
    snLocationShift_cutoff_data 1 (4 / 9) (5 / 9) (by norm_num) (by norm_num)
  obtain ⟨cOpt, hcOpt₀, hcOpt_ev, hcOpt_o, _⟩ := optimalCutoff_sub_youdenCutoff_isLittleO hab
    hF₀_c hF₁_c hF₀_d hF₁_d hf₀_c hf₁_c (fun c _ ↦ snParamPDF_pos c θStar₀) hmlr hLa_1 hLb_1
    (hcY_s ▸ mem_singleton cY) (contDiff_logLikelihoodRatio_snParamPDF θStar₀ θStar₁).contDiffAt
    (deriv_logLikelihoodRatio_snLocationShift_pos (by norm_num : (0 : ℝ) < 2) 0 1 cY).ne'
  have hslope := deriv_jointEstimatingFunction_snLocationShift_pos (by norm_num : (0 : ℝ) < 2)
    (by norm_num) (by norm_num) hcStar₀_z
  have hφ_sm : ContDiffOn ℝ 1 (Function.uncurry φ) univ :=
    (contDiff_uncurry_jointEstimatingFunction_snParamPDF 1 3 (4 / 9) (5 / 9)).contDiffOn
  have hφ_z : φ cStar₀ θStar = 0 := by simpa only [φ, θStar, f₀, f₁,
    jointEstimatingFunction_def, projGroup0_joinParams, projGroup1_joinParams] using hcStar₀_z
  obtain ⟨U₁, W₁, c₁, hU₁_o, _, hθU₁, hW₁_o, hW₁_s, hcStarW₁, hc₁_m, hc₁_sm, _, _, _, hc₁_self,
      hc₁_uniq, hroot₁, _, _, hc₁_grad⟩ := exists_local_regular_cutoff_branch hcStar₀_m
    isOpen_univ (mem_univ θStar) isOpen_univ (mem_univ _) hφ_z hφ_sm hslope.ne'
  obtain ⟨U₂, W₂, c₂, hU₂_o, _, hθU₂, hW₂_o, hW₂_s, hcStarW₂, hc₂_m, hc₂_sm, hc₂_self, hroot₂,
      hc₂_cons, hc₂_op1, hc₂_rem, _, hc₂_an⟩ :=
    exists_consistent_asymptoticallyNormal_cutoff_estimator hab (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hF₀_c hF₁_c hF₀_d hF₁_d hf₀_c hf₁_c
      (fun c _ ↦ snParamPDF_pos c θStar₀) hmlr hLa_c hLb_c (hcStar₀_s ▸ mem_singleton cStar₀)
      isOpen_univ (mem_univ _) (fun c _ ↦ by dsimp only [φ, θStar, f₀, f₁]; simp only
        [jointEstimatingFunction_def, projGroup0_joinParams, projGroup1_joinParams])
      isOpen_univ (mem_univ _) hφ_sm hslope.ne' Matrix.PosSemidef.one
      (tendstoInDistribution_sqrt_inv_smul_add θStar) HasLaw.id
  refine ⟨by simp [θStar₀], by simp [θStar₁], hcpr, hcpr_lt, a, b, cStar₀, cY, hab, hcStar₀_m,
    hcY_m, optimalCutoff_lt_of_costPrevRatio_lt hmlr hcStar₀_m hcY_m hcStar₀_lr (hcY_lr.trans h1)
      (hcpr_lt.trans_eq h1), nonempty_optimalCutoffSet hab.le (by
        simp_rw [misclassificationRisk_def]; exact (continuousOn_const.mul hF₁_c).add
          (continuousOn_const.mul (continuousOn_const.sub hF₀_c))),
    hcStar₀_z, hcStar₀_lr, hcStar₀_s, hcY_s, hcY_lr,
    deriv_logLikelihoodRatio_at_youden (differentiable_snParamPDF_c θStar₀ cY)
      (differentiable_snParamPDF_c θStar₁ cY) (snParamPDF_pos cY θStar₀)
      (snParamPDF_pos cY θStar₁) hcY_lr,
    ⟨cOpt, hcOpt₀, hcOpt_ev.mono fun δ hδ ↦ ⟨hδ.1, hδ.2.1⟩, hcOpt_o⟩, hslope,
    ⟨U₁, W₁, c₁, hU₁_o, hθU₁, hW₁_o, hW₁_s, hcStarW₁, hc₁_m, hc₁_sm, hc₁_self, hroot₁,
      hc₁_uniq, hc₁_grad⟩, ⟨U₂, W₂, c₂, hU₂_o, hθU₂, hW₂_o, hW₂_s, hcStarW₂, hc₂_m, hc₂_sm,
      hc₂_self, hroot₂, hc₂_cons, hc₂_op1, hc₂_rem, fun hW ↦ hc₂_an hW⟩⟩

/-! ### 3. Gaussian Location-Log-Scale SMSN (`α = 0`) Regular Model -/

private def gaussSubPDF (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  snParamPDF x (toLp 2 ![θ 0, θ 1, 0])
private def gaussBox (ξStar : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 ∈ Icc (ξStar - 1 / 2) (ξStar + 1 / 2) ∧ θ 1 ∈ Icc (-1 / 2) (1 / 2)}
private def gaussScore (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![(x - θ 0) * Real.exp (-2 * θ 1), (x - θ 0) ^ 2 * Real.exp (-2 * θ 1) - 1]
private def gaussHess (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-Real.exp (-2 * θ 1), -2 * (x - θ 0) * Real.exp (-2 * θ 1)],
    ![-2 * (x - θ 0) * Real.exp (-2 * θ 1), -2 * (x - θ 0) ^ 2 * Real.exp (-2 * θ 1)]]
private def gaussBoxMLE (ξStar : ℝ) (N : ℕ) (x : Fin N → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let ξHat := max (ξStar - 1 / 2) (min (ξStar + 1 / 2) ((N : ℝ)⁻¹ * ∑ i : Fin N, x i))
  let vn := (N : ℝ)⁻¹ * ∑ i : Fin N, (x i - ξHat) ^ 2
  toLp 2 ![ξHat, if vn ≤ Real.exp (-1) then -1 / 2 else min (1 / 2) ((1 / 2) * Real.log vn)]

private lemma gaussSubPDF_eq_gaussianPDFReal (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    gaussSubPDF x θ = gaussianPDFReal (θ 0) ((Real.exp (θ 1)) ^ 2).toNNReal x := by
  simpa [gaussSubPDF] using snParamPDF_zero_skew x (θ := toLp 2 ![θ 0, θ 1, 0]) (by simp)
private lemma gaussSubPDF_var_ne_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    ((Real.exp (θ 1)) ^ 2).toNNReal ≠ 0 := by
  rw [ne_eq, ← NNReal.coe_inj, NNReal.coe_zero, Real.coe_toNNReal _ (sq_nonneg _)]
  exact pow_ne_zero 2 (Real.exp_pos _).ne'
private lemma densityMeasure_gaussSubPDF (θ : EuclideanSpace ℝ (Fin 2)) :
    densityMeasure gaussSubPDF θ = gaussianReal (θ 0) ((Real.exp (θ 1)) ^ 2).toNNReal := by
  rw [densityMeasure_def, gaussianReal_of_var_ne_zero _ (gaussSubPDF_var_ne_zero θ)]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [gaussianPDF_def, gaussSubPDF_eq_gaussianPDFReal])
private lemma densityMeasure_gaussSubPDF_star (ξStar : ℝ) :
    densityMeasure gaussSubPDF (toLp 2 ![ξStar, 0]) = gaussianReal ξStar 1 := by
  rw [densityMeasure_gaussSubPDF]; simp
private lemma log_gaussSubPDF_eq (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    Real.log (gaussSubPDF x θ) =
      -(1 / 2) * Real.log (2 * π) - θ 1 - (1 / 2) * (x - θ 0) ^ 2 * Real.exp (-2 * θ 1) := by
  have he := Real.exp_pos (θ 1)
  rw [gaussSubPDF_eq_gaussianPDFReal, gaussianPDFReal_def]; dsimp only
  rw [show √(2 * π * (((Real.exp (θ 1)) ^ 2).toNNReal : ℝ)) = √(2 * π) * Real.exp (θ 1) by
      rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq he.le],
    show (((Real.exp (θ 1)) ^ 2).toNNReal : ℝ) = Real.exp (2 * θ 1) by
      rw [Real.coe_toNNReal _ (sq_nonneg _), sq, ← Real.exp_add, two_mul],
    Real.log_mul (inv_ne_zero (mul_pos (Real.sqrt_pos.mpr (by positivity)) he).ne')
      (Real.exp_ne_zero _),
    Real.log_inv, Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' he.ne', Real.log_exp,
    Real.log_sqrt (by positivity), Real.log_exp,
    show Real.exp (-2 * θ 1) = (Real.exp (2 * θ 1))⁻¹ by rw [neg_mul, Real.exp_neg]]; ring
private lemma contDiff_one_uncurry_gaussSubPDF :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ gaussSubPDF p.1 p.2) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (toLp 2 ![1, 0, 0]) +
      (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (toLp 2 ![0, 1, 0])
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ gaussSubPDF p.1 p.2) = fun p ↦
      snParamPDF p.1 (L p.2) from funext fun ⟨x, θ⟩ ↦ by
    simp [gaussSubPDF, show L θ = toLp 2 ![θ 0, θ 1, 0] from by ext i; fin_cases i <;> simp [L]]]
  exact (contDiff_top_uncurry_snParamPDF.comp
    (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd))).of_le (by simp)
private lemma hasFDerivAt_sub_proj0 (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) ↦ x - t 0)
      (-(EuclideanSpace.proj (𝕜 := ℝ) 0)) θ :=
  ((hasFDerivAt_const x θ).sub (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt).congr_fderiv
    (zero_sub _)
private lemma hasFDerivAt_log_gaussSubPDF (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun t ↦ Real.log (gaussSubPDF x t)) (innerSL ℝ (gaussScore x θ)) θ := by
  rw [funext (log_gaussSubPDF_eq x)]
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  refine (((hasFDerivAt_const _ θ).sub p1.hasFDerivAt).sub
    ((((hasFDerivAt_sub_proj0 x θ).pow 2).const_mul (1 / 2 : ℝ)).mul
      ((p1.hasFDerivAt (x := θ)).const_mul (-2)).exp)).congr_fderiv ?_
  ext v; simp [p1, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, gaussScore]; ring
private lemma hasFDerivAt_gaussScore (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun t ↦ gaussScore x t) (Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussHess x θ)) θ := by
  let e0 : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 1]
  rw [show (fun t ↦ gaussScore x t) = fun t ↦ ((x - t 0) * Real.exp (-2 * t 1)) • e0 +
      ((x - t 0) ^ 2 * Real.exp (-2 * t 1) - 1) • e1 from funext fun t ↦ by
    ext i; fin_cases i <;> simp [gaussScore, e0, e1]]
  have hdexp := (((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := θ)).const_mul (-2)).exp
  refine ((((hasFDerivAt_sub_proj0 x θ).mul hdexp).smul_const e0).add
    (((((hasFDerivAt_sub_proj0 x θ).pow 2).mul hdexp).sub
      (hasFDerivAt_const (1 : ℝ) θ)).smul_const e1)).congr_fderiv ?_
  ext v i; fin_cases i <;> simp only [add_apply, sub_apply, zero_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, EuclideanSpace.coe_proj, Matrix.of_apply,
    Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, gaussHess, Fin.isValue, Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, e0, e1] <;> ring
private lemma hasFDerivAt_gaussSubPDF (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun t ↦ gaussSubPDF x t) (innerSL ℝ (gaussSubPDF x θ • gaussScore x θ)) θ := by
  rw [show (fun t ↦ gaussSubPDF x t) = fun t ↦ Real.exp (Real.log (gaussSubPDF x t)) from
    funext fun t ↦ (Real.exp_log (snParamPDF_pos x _)).symm]
  refine ((hasFDerivAt_log_gaussSubPDF x θ).exp).congr_fderiv ?_
  have hpos : 0 < gaussSubPDF x θ := snParamPDF_pos x _; rw [Real.exp_log hpos]; ext v; simp
private lemma isCompact_gaussBox (ξStar : ℝ) : IsCompact (gaussBox ξStar) := by
  refine (isCompact_closedBall (toLp 2 ![ξStar, 0]) 1).of_isClosed_subset
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))) fun θ hθ ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_one.mpr ?_; simp only [PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
  nlinarith [hθ.1.1, hθ.1.2, hθ.2.1, hθ.2.2]
private lemma ball_subset_gaussBox (ξStar : ℝ) :
    Metric.ball (toLp 2 ![ξStar, 0]) (1 / 2) ⊆ gaussBox ξStar := fun θ hθ ↦ by
  rw [Metric.mem_ball, dist_eq_norm] at hθ
  have hc (i : Fin 2) : |(θ - toLp 2 ![ξStar, 0]) i| < 1 / 2 := (abs_coord_le_norm _ i).trans_lt hθ
  have h0 := abs_lt.mp (by simpa using hc 0); have h1 := abs_lt.mp (by simpa using hc 1)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
private lemma integrable_poly_abs_gaussianReal (ξStar a b c : ℝ) :
    Integrable (fun x ↦ a * |x - ξStar| ^ 2 + b * |x - ξStar| + c) (gaussianReal ξStar 1) := by
  have hsub : MemLp (fun x ↦ x - ξStar) 2 (gaussianReal ξStar 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const ξStar)
  have hsq : Integrable (fun x ↦ |x - ξStar| ^ 2) (gaussianReal ξStar 1) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hsub.integrable_sq
  exact ((hsq.const_mul a).add ((hsub.integrable one_le_two).norm.const_mul b)).add
    (integrable_const c)
private lemma integrable_sub_pow_gaussianReal (ξStar : ℝ) (k : ℕ) :
    Integrable (fun x ↦ (x - ξStar) ^ k) (gaussianReal ξStar 1) := by
  rw [show (fun x : ℝ ↦ (x - ξStar) ^ k) = fun x ↦ ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) * (-ξStar) ^ (k - j)) * x ^ j from funext fun x ↦ by
    rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  induction (Finset.range (k + 1)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((TauCeti.integrable_pow_gaussianReal ξStar 1 a).const_mul _).add ih
private lemma integral_sub_odd_gaussianReal (ξStar : ℝ) (n : ℕ) :
    ∫ x, (x - ξStar) ^ (2 * n + 1) ∂gaussianReal ξStar 1 = 0 := by
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal] using
    centralMoment_id_two_mul_add_one_gaussianReal ξStar 1 n
private lemma abs_exp_neg_two_sub_one_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp (-2 * t) - 1| ≤ 2 * Real.exp 1 * |t| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp)
    (s := Icc (-1 : ℝ) 1) (x := 0) (y := -2 * t)
    (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt)
    (fun s hs ↦ by rw [Real.norm_of_nonneg (Real.exp_pos s).le]; exact Real.exp_le_exp.mpr hs.2)
    (convex_Icc _ _) (by norm_num) ⟨by linarith [(abs_le.mp ht).2], by linarith [(abs_le.mp ht).1]⟩
  rw [Real.exp_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_mul,
    show |(-2 : ℝ)| = 2 by norm_num] at hmv; linarith
private lemma abs_sub_le_of_box (ξStar x t₀ : ℝ) (ht : |t₀ - ξStar| ≤ 1 / 2) :
    |x - t₀| ≤ |x - ξStar| + 1 / 2 := by
  rw [show x - t₀ = (x - ξStar) - (t₀ - ξStar) by ring]; linarith [abs_sub (x - ξStar) (t₀ - ξStar)]

private lemma gaussSubPDF_lip_B0 (ξStar x : ℝ) {θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)}
    (hθ₁ : θ₁ ∈ gaussBox ξStar) (hθ₂ : θ₂ ∈ gaussBox ξStar) :
    |Real.log (gaussSubPDF x θ₁) - Real.log (gaussSubPDF x θ₂)| ≤
      (Real.exp 1 * |x - ξStar| ^ 2 + 2 * Real.exp 1 * |x - ξStar| + (Real.exp 1 + 1)) *
        dist θ₁ θ₂ := by
  have hconv : Convex ℝ (gaussBox ξStar) :=
    ((convex_Icc _ _).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Icc _ _).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hbd : ∀ t ∈ gaussBox ξStar, ‖innerSL ℝ (gaussScore x t)‖ ≤ Real.exp 1 * |x - ξStar| ^ 2 +
      2 * Real.exp 1 * |x - ξStar| + (Real.exp 1 + 1) := fun t ht ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [innerSL_apply_apply]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hxt := abs_sub_le_of_box ξStar x (t 0)
      (abs_le.mpr ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩)
    have hexp : Real.exp (-2 * t 1) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [ht.2.1])
    have hc0 : |(x - t 0) * Real.exp (-2 * t 1)| ≤ (|x - ξStar| + 1 / 2) * Real.exp 1 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul hxt hexp (Real.exp_pos _).le
        (by positivity)
    have hc1 : |(x - t 0) ^ 2 * Real.exp (-2 * t 1) - 1| ≤
        (|x - ξStar| + 1 / 2) ^ 2 * Real.exp 1 + 1 := (abs_sub _ _).trans (add_le_add (by
      rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxt 2) hexp (Real.exp_pos _).le
        (by positivity)) (by norm_num))
    have hgn : ‖gaussScore x t‖ ≤
        |(x - t 0) * Real.exp (-2 * t 1)| + |(x - t 0) ^ 2 * Real.exp (-2 * t 1) - 1| := by
      simpa only [gaussScore, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] using
        norm_fin2_le (gaussScore x t)
    nlinarith [abs_nonneg (x - ξStar), Real.one_le_exp zero_le_one]
  simpa only [Real.norm_eq_abs, dist_eq_norm] using
    hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t _ ↦ (hasFDerivAt_log_gaussSubPDF x t).hasFDerivWithinAt) hbd hθ₂ hθ₁

private lemma gaussHess_lip_B2 (ξStar x : ℝ) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ Metric.ball (toLp 2 ![ξStar, 0]) (1 / 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussHess x θ - gaussHess x (toLp 2 ![ξStar, 0]))‖ ≤
      (4 * Real.exp 1 * |x - ξStar| ^ 2 + (12 * Real.exp 1 + 4) * |x - ξStar| +
        (7 * Real.exp 1 + 5)) * ‖θ - toLp 2 ![ξStar, 0]‖ := by
  set θStar : EuclideanSpace ℝ (Fin 2) := toLp 2 ![ξStar, 0]
  have hball : ‖θ - θStar‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hθ
  have hn0 : |θ 0 - ξStar| ≤ ‖θ - θStar‖ := by simpa [θStar] using abs_coord_le_norm (θ - θStar) 0
  have hn1 : |θ 1| ≤ ‖θ - θStar‖ := by simpa [θStar] using abs_coord_le_norm (θ - θStar) 1
  have hexp : |Real.exp (-2 * θ 1) - 1| ≤ 2 * Real.exp 1 * ‖θ - θStar‖ :=
    (abs_exp_neg_two_sub_one_le (hn1.trans hball.le)).trans
      (mul_le_mul_of_nonneg_left hn1 (by positivity))
  have hxt := abs_sub_le_of_box ξStar x (θ 0) (hn0.trans hball.le)
  have hm00 : |-Real.exp (-2 * θ 1) - (-1 : ℝ)| ≤ 2 * Real.exp 1 * ‖θ - θStar‖ := by
    rwa [show -Real.exp (-2 * θ 1) - (-1 : ℝ) = -(Real.exp (-2 * θ 1) - 1) by ring, abs_neg]
  have hm01 : |-2 * (x - θ 0) * Real.exp (-2 * θ 1) - (-2 * (x - ξStar))| ≤
      (4 * Real.exp 1 * |x - ξStar| + (2 * Real.exp 1 + 2)) * ‖θ - θStar‖ := by
    rw [show -2 * (x - θ 0) * Real.exp (-2 * θ 1) - (-2 * (x - ξStar)) = -2 * ((x - θ 0) *
      (Real.exp (-2 * θ 1) - 1) - (θ 0 - ξStar)) by ring, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have hd : |(x - θ 0) * (Real.exp (-2 * θ 1) - 1) - (θ 0 - ξStar)| ≤
        |x - θ 0| * |Real.exp (-2 * θ 1) - 1| + |θ 0 - ξStar| := by
      simpa only [abs_mul] using abs_sub ((x - θ 0) * (Real.exp (-2 * θ 1) - 1)) (θ 0 - ξStar)
    nlinarith [mul_le_mul hxt hexp (abs_nonneg _) (by positivity), hn0]
  have hm11 : |-2 * (x - θ 0) ^ 2 * Real.exp (-2 * θ 1) - (-2 * (x - ξStar) ^ 2)| ≤
      (4 * Real.exp 1 * |x - ξStar| ^ 2 + (4 * Real.exp 1 + 4) * |x - ξStar| +
        (Real.exp 1 + 1)) * ‖θ - θStar‖ := by
    rw [show -2 * (x - θ 0) ^ 2 * Real.exp (-2 * θ 1) - (-2 * (x - ξStar) ^ 2) = -2 *
      ((x - θ 0) ^ 2 * (Real.exp (-2 * θ 1) - 1) - (θ 0 - ξStar) * ((x - θ 0) + (x - ξStar)))
      by ring, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have hsum : |(x - θ 0) + (x - ξStar)| ≤ 2 * |x - ξStar| + 1 / 2 :=
      (abs_add_le _ _).trans (by linarith)
    have hd : |(x - θ 0) ^ 2 * (Real.exp (-2 * θ 1) - 1) - (θ 0 - ξStar) *
        ((x - θ 0) + (x - ξStar))| ≤ |x - θ 0| ^ 2 * |Real.exp (-2 * θ 1) - 1| +
        |θ 0 - ξStar| * |(x - θ 0) + (x - ξStar)| :=
      (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_pow]) (by rw [abs_mul]))
    nlinarith [mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxt 2) hexp (abs_nonneg _)
      (by positivity), mul_le_mul hn0 hsum (abs_nonneg _) (norm_nonneg _)]
  refine (opNorm_toEuclideanCLM_fin2_le _).trans ?_
  simp only [Matrix.sub_apply, gaussHess, θStar, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.exp_zero, mul_zero, mul_one]; linarith [hm00, hm01, hm11]

private lemma isRegularParametricModel_gaussBox (ξStar : ℝ) :
    IsRegularParametricModel univ (gaussBox ξStar) gaussSubPDF gaussScore gaussHess
      (toLp 2 ![ξStar, 0]) (Matrix.diagonal ![1, 2]) := by
  let θStar : EuclideanSpace ℝ (Fin 2) := toLp 2 ![ξStar, 0]
  have hscore_eq : (fun x ↦ gaussScore x θStar) = fun x ↦
      (x - ξStar) • (toLp 2 ![1, 0]) + ((x - ξStar) ^ 2 - 1) • (toLp 2 ![0, 1]) := by
    ext x i; fin_cases i <;> simp [gaussScore, θStar]
  have hscore_meas : Measurable (fun x ↦ gaussScore x θStar) := by rw [hscore_eq]; fun_prop
  have hint1 : Integrable (fun x ↦ x - ξStar) (gaussianReal ξStar 1) := by
    simpa using integrable_sub_pow_gaussianReal ξStar 1
  have hint2 := integrable_sub_pow_gaussianReal ξStar 2
  have hscore_Lp : MemLp (fun x ↦ gaussScore x θStar) 2 (densityMeasure gaussSubPDF θStar) := by
    rw [densityMeasure_gaussSubPDF_star, memLp_two_iff_integrable_sq_norm
      hscore_meas.aestronglyMeasurable, show (fun x ↦ ‖gaussScore x θStar‖ ^ 2) =
      fun x ↦ (x - ξStar) ^ 4 - (x - ξStar) ^ 2 + 1 from funext fun x ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [gaussScore, θStar, Real.norm_eq_abs]; ring]
    exact ((integrable_sub_pow_gaussianReal ξStar 4).sub hint2).add (integrable_const 1)
  have hm0 : ∫ x, (x - ξStar) ∂gaussianReal ξStar 1 = 0 := by
    simpa using integral_sub_odd_gaussianReal ξStar 0
  have hsq : ∫ x, (x - ξStar) ^ 2 ∂gaussianReal ξStar 1 = 1 := by
    simpa using integral_sub_pow_two_mul_gaussianReal ξStar 1 1
  have hm1 : ∫ x, ((x - ξStar) ^ 2 - 1) ∂gaussianReal ξStar 1 = 0 := by
    rw [integral_sub hint2 (integrable_const 1), hsq, integral_const, probReal_univ, one_smul,
      sub_self]
  have hscore_mean : ∫ x, gaussScore x θStar ∂densityMeasure gaussSubPDF θStar = 0 := by
    have hi0 : Integrable (fun x ↦ (x - ξStar) • (toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)))
        (gaussianReal ξStar 1) := hint1.smul_const _
    have hi1 : Integrable (fun x ↦ ((x - ξStar) ^ 2 - 1) •
        (toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) (gaussianReal ξStar 1) :=
      (hint2.sub (integrable_const 1)).smul_const _
    rw [densityMeasure_gaussSubPDF_star, hscore_eq, integral_add hi0 hi1, integral_smul_const,
      integral_smul_const, hm0, hm1, zero_smul, zero_smul, add_zero]
  have hcross : ∫ x, (x - ξStar) * ((x - ξStar) ^ 2 - 1) ∂gaussianReal ξStar 1 = 0 := by
    simp_rw [show ∀ x : ℝ, (x - ξStar) * ((x - ξStar) ^ 2 - 1) = (x - ξStar) ^ 3 - (x - ξStar)
      by intro x; ring]
    rw [integral_sub (integrable_sub_pow_gaussianReal ξStar 3) hint1,
      integral_sub_odd_gaussianReal ξStar 1, hm0, sub_self]
  have hcov : Matrix.diagonal ![1, 2] = TauCeti.covMatrix
      ((densityMeasure gaussSubPDF θStar).map (fun x ↦ gaussScore x θStar)) := by
    ext a b; rw [covMatrix_map_apply hscore_Lp a b, densityMeasure_gaussSubPDF_star, covariance]
    have hs0 : ∀ x, gaussScore x θStar 0 = x - ξStar := fun x ↦ by simp [gaussScore, θStar]
    have hs1 : ∀ x, gaussScore x θStar 1 = (x - ξStar) ^ 2 - 1 := fun x ↦ by
      simp [gaussScore, θStar]
    fin_cases a <;> fin_cases b <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hs0, hs1,
      hm0, hm1, sub_zero, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · simp_rw [← sq]; exact hsq.symm
    · exact hcross.symm
    · exact (show ∫ x, ((x - ξStar) ^ 2 - 1) * (x - ξStar) ∂gaussianReal ξStar 1 = 0 from by
        simpa only [mul_comm] using hcross).symm
    · simp_rw [show ∀ x : ℝ, ((x - ξStar) ^ 2 - 1) * ((x - ξStar) ^ 2 - 1) =
        (x - ξStar) ^ 4 - 2 * (x - ξStar) ^ 2 + 1 by intro x; ring]
      have hi42 : Integrable (fun x ↦ (x - ξStar) ^ 4 - 2 * (x - ξStar) ^ 2)
          (gaussianReal ξStar 1) :=
        (integrable_sub_pow_gaussianReal ξStar 4).sub (hint2.const_mul 2)
      rw [integral_add hi42 (integrable_const 1), integral_sub
        (integrable_sub_pow_gaussianReal ξStar 4) (hint2.const_mul 2), integral_const_mul,
        integral_sub_pow_four_gaussianReal, hsq, integral_const, probReal_univ, one_smul]; norm_num
  have hhess : ∀ a b : Fin 2, Measurable (fun x ↦ gaussHess x θStar a b) ∧
      Integrable (fun x ↦ gaussHess x θStar a b) (densityMeasure gaussSubPDF θStar) ∧
      ∫ x, gaussHess x θStar a b ∂densityMeasure gaussSubPDF θStar =
        -(Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) a b := fun a b ↦ by
    rw [densityMeasure_gaussSubPDF_star]
    fin_cases a <;> fin_cases b <;> simp only [gaussHess, θStar, Matrix.of_apply, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply,
      Fin.reduceEq, ↓reduceIte, Real.exp_zero, neg_zero, mul_zero, mul_one]
    · exact ⟨measurable_const, integrable_const _, by simp⟩
    · exact ⟨by fun_prop, hint1.const_mul (-2), by rw [integral_const_mul, hm0, mul_zero]⟩
    · exact ⟨by fun_prop, hint1.const_mul (-2), by rw [integral_const_mul, hm0, mul_zero]⟩
    · exact ⟨by fun_prop, hint2.const_mul (-2), by rw [integral_const_mul, hsq]; norm_num⟩
  let B₀ : ℝ → ℝ := fun x ↦
    Real.exp 1 * |x - ξStar| ^ 2 + 2 * Real.exp 1 * |x - ξStar| + (Real.exp 1 + 1)
  let B₂ : ℝ → ℝ := fun x ↦
    4 * Real.exp 1 * |x - ξStar| ^ 2 + (12 * Real.exp 1 + 4) * |x - ξStar| + (7 * Real.exp 1 + 5)
  have hid : ∀ θ ∈ gaussBox ξStar, (∀ᵐ x ∂volume, gaussSubPDF x θ = gaussSubPDF x θStar) →
      θ = θStar := fun θ _ hae ↦ by
    have hdm : densityMeasure gaussSubPDF θ = densityMeasure gaussSubPDF θStar := by
      rw [densityMeasure_def, densityMeasure_def]
      exact withDensity_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [densityMeasure_gaussSubPDF, densityMeasure_gaussSubPDF_star, gaussianReal_ext_iff] at hdm
    have hv : Real.exp (θ 1) ^ 2 = 1 ^ 2 := by
      simpa only [NNReal.coe_one, Real.coe_toNNReal _ (sq_nonneg _), one_pow] using
        congrArg ((↑) : ℝ≥0 → ℝ) hdm.2
    ext i; fin_cases i <;> [exact hdm.1; exact Real.exp_injective
      (((sq_eq_sq₀ (Real.exp_pos _).le zero_le_one).mp hv).trans Real.exp_zero.symm)]
  have hlog_int : Integrable (fun x ↦ Real.log (gaussSubPDF x θStar))
      (densityMeasure gaussSubPDF θStar) := by
    rw [densityMeasure_gaussSubPDF_star, show (fun x ↦ Real.log (gaussSubPDF x θStar)) =
      fun x ↦ -(1 / 2) * Real.log (2 * π) - (1 / 2) * (x - ξStar) ^ 2 from funext fun x ↦ by
        rw [log_gaussSubPDF_eq]; simp [θStar]]
    exact (integrable_const _).sub (hint2.const_mul _)
  rw [isRegularParametricModel_iff]
  exact ⟨isOpen_univ, isCompact_gaussBox ξStar, subset_univ _, mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, ball_subset_gaussBox ξStar⟩),
    fun x θ _ ↦ snParamPDF_pos x _, fun θ _ ↦ (contDiff_one_uncurry_gaussSubPDF.continuous.comp
      (continuous_id.prodMk continuous_const)).measurable, fun θ _ ↦ by
      simp_rw [gaussSubPDF_eq_gaussianPDFReal]; exact ⟨integrable_gaussianPDFReal _ _,
        integral_gaussianPDFReal_eq_one _ (gaussSubPDF_var_ne_zero θ)⟩, hid, hlog_int,
    ⟨B₀, by fun_prop, (by rw [densityMeasure_gaussSubPDF_star]; exact
        integrable_poly_abs_gaussianReal ξStar _ _ _),
      fun _ ↦ by positivity, fun x _ h₁ _ h₂ ↦ gaussSubPDF_lip_B0 ξStar x h₁ h₂⟩,
    fun x θ _ ↦ ⟨hasFDerivAt_log_gaussSubPDF x θ, hasFDerivAt_gaussScore x θ⟩, hscore_meas,
    hscore_Lp, hscore_mean, hcov, Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num,
    hhess, ⟨1 / 2, by norm_num, B₂, fun θ hθ ↦ mem_interior.mpr ⟨Metric.ball θStar (1 / 2),
        ball_subset_gaussBox ξStar, Metric.isOpen_ball, hθ⟩, by fun_prop,
      (by rw [densityMeasure_gaussSubPDF_star]; exact
        integrable_poly_abs_gaussianReal ξStar _ _ _),
      fun _ ↦ by positivity, fun x θ hθ ↦ gaussHess_lip_B2 ξStar x hθ⟩⟩

/-! ### 4. Closed-Form Box MLE and Separate-Group Asymptotics Witness -/

private lemma measurable_gaussBoxMLE (ξStar : ℝ) (N : ℕ) : Measurable (gaussBoxMLE ξStar N) := by
  have hξ : Measurable fun x : Fin N → ℝ ↦ max (ξStar - 1 / 2)
      (min (ξStar + 1 / 2) ((N : ℝ)⁻¹ * ∑ i : Fin N, x i)) := by fun_prop
  have hvn : Measurable fun x : Fin N → ℝ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (x i - max (ξStar - 1 / 2)
      (min (ξStar + 1 / 2) ((N : ℝ)⁻¹ * ∑ j : Fin N, x j))) ^ 2 := by fun_prop
  have hη : Measurable fun x : Fin N → ℝ ↦
      let vn := (N : ℝ)⁻¹ * ∑ i : Fin N, (x i -
        max (ξStar - 1 / 2) (min (ξStar + 1 / 2) ((N : ℝ)⁻¹ * ∑ j : Fin N, x j))) ^ 2
      if vn ≤ Real.exp (-1) then -1 / 2 else min (1 / 2) ((1 / 2) * Real.log vn) :=
    Measurable.ite (measurableSet_le hvn measurable_const) measurable_const
      (measurable_const.min ((Real.measurable_log.comp hvn).const_mul (1 / 2)))
  refine (@PiLp.continuous_toLp 2 (Fin 2) (fun _ ↦ ℝ) _).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i <;> [simpa [gaussBoxMLE] using hξ; simpa [gaussBoxMLE] using hη]

private lemma sum_sq_sub_bias_variance {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) (m : ℝ) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, (x i - m) ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N,
      (x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j) ^ 2 + ((N : ℝ)⁻¹ * ∑ j : Fin N, x j - m) ^ 2 := by
  set xBar := (N : ℝ)⁻¹ * ∑ j : Fin N, x j
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcross : ∑ i : Fin N, (x i - xBar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp only [xBar]; field_simp; ring
  have hexp : ∑ i : Fin N, (x i - m) ^ 2 = ∑ i : Fin N, (x i - xBar) ^ 2 +
      2 * (xBar - m) * ∑ i : Fin N, (x i - xBar) + (N : ℝ) * (xBar - m) ^ 2 := by
    simp_rw [show ∀ i : Fin N, (x i - m) ^ 2 = (x i - xBar) ^ 2 + 2 * (xBar - m) * (x i - xBar) +
        (xBar - m) ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hexp, hcross, mul_zero, add_zero, mul_add]; congr 1; field_simp

private lemma proj_interval_sq_le {a b t : ℝ} (xBar : ℝ) (hab : a ≤ b) (ht : t ∈ Icc a b) :
    (xBar - max a (min b xBar)) ^ 2 ≤ (xBar - t) ^ 2 := by
  rw [sq_le_sq]
  rcases le_total xBar a with hlo | hge_lo
  · rw [max_eq_left ((min_le_right _ _).trans hlo), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith [ht.1])]; linarith [ht.1]
  · rcases le_total xBar b with hhi | hgt_hi
    · rw [min_eq_right hhi, max_eq_right hge_lo, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hgt_hi, max_eq_right hab, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]

private lemma quad_exp_max_box (vn : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    let ηHat : ℝ := if vn ≤ Real.exp (-1) then -1 / 2 else min (1 / 2) ((1 / 2) * Real.log vn);
    -t - (1 / 2) * vn * Real.exp (-2 * t) ≤ -ηHat - (1 / 2) * vn * Real.exp (-2 * ηHat) := by
  intro ηHat; let g : ℝ → ℝ := fun s ↦ -s - (1 / 2) * vn * Real.exp (-2 * s)
  have hg_d (s : ℝ) : HasDerivAt g (-1 + vn * Real.exp (-2 * s)) s :=
    (((hasDerivAt_id s).neg).sub
      ((((hasDerivAt_id s).const_mul (-2)).exp).const_mul ((1 / 2) * vn))).congr_deriv
      (by simp only [id_eq]; ring)
  have hmono {u v : ℝ} (h : ∀ s ∈ Ioo u v, 0 ≤ -1 + vn * Real.exp (-2 * s)) :
      MonotoneOn g (Icc u v) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by fun_prop)
    (fun s _ ↦ (hg_d s).hasDerivWithinAt) fun s hs ↦ by rw [interior_Icc] at hs; exact h s hs
  have hanti {u v : ℝ} (h : ∀ s ∈ Ioo u v, -1 + vn * Real.exp (-2 * s) ≤ 0) :
      AntitoneOn g (Icc u v) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (by fun_prop)
    (fun s _ ↦ (hg_d s).hasDerivWithinAt) fun s hs ↦ by rw [interior_Icc] at hs; exact h s hs
  change g t ≤ g ηHat
  by_cases hv1 : vn ≤ Real.exp (-1)
  · rw [show ηHat = -1 / 2 by simp [ηHat, hv1]]
    refine (hanti fun s hs ↦ ?_) ⟨by norm_num, by norm_num⟩ ht ht.1
    have hm := mul_le_mul hv1 (Real.exp_le_exp.mpr (by linarith [hs.1] : -2 * s ≤ 1))
      (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm; linarith
  · have hv_pos : 0 < vn := lt_trans (Real.exp_pos _) (lt_of_not_ge hv1)
    by_cases hv2 : Real.exp 1 ≤ vn
    · rw [show ηHat = 1 / 2 by dsimp [ηHat]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv1,
        min_eq_left (by linarith [(Real.le_log_iff_exp_le hv_pos).mpr hv2])]]
      refine (hmono fun s hs ↦ ?_) ht ⟨by norm_num, by norm_num⟩ ht.2
      have hm := mul_le_mul hv2 (Real.exp_le_exp.mpr (by linarith [hs.2] : -1 ≤ -2 * s))
        (Real.exp_pos _).le hv_pos.le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm; linarith
    · set s₀ : ℝ := (1 / 2) * Real.log vn
      have hs₀_lo : -1 / 2 ≤ s₀ := by
        dsimp [s₀]; linarith [(Real.lt_log_iff_exp_lt hv_pos).mpr (lt_of_not_ge hv1)]
      have hs₀_hi : s₀ ≤ 1 / 2 := by
        dsimp [s₀]; linarith [(Real.log_lt_iff_lt_exp hv_pos).mpr (lt_of_not_ge hv2)]
      rw [show ηHat = s₀ by
        dsimp [ηHat]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv1, min_eq_right hs₀_hi]]
      have heq_one : vn * Real.exp (-2 * s₀) = 1 := by
        rw [show -2 * s₀ = -Real.log vn by dsimp [s₀]; ring, Real.exp_neg, Real.exp_log hv_pos,
          mul_inv_cancel₀ hv_pos.ne']
      rcases le_total t s₀ with hle | hge
      · exact (hmono fun s hs ↦ by
          have := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [hs.2] : -2 * s₀ ≤ -2 * s)) hv_pos.le
          linarith [heq_one]) ⟨ht.1, hle⟩ ⟨hs₀_lo, le_rfl⟩ hle
      · exact (hanti fun s hs ↦ by
          have := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [hs.1] : -2 * s ≤ -2 * s₀)) hv_pos.le
          linarith [heq_one]) ⟨le_rfl, hs₀_hi⟩ ⟨hge, ht.2⟩ hge

private lemma isEmpiricalMaximizerOn_gaussBoxMLE (ξStar : ℝ) {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    IsEmpiricalMaximizerOn (gaussBox ξStar)
      (fun θ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (gaussSubPDF (x i) θ))
      (gaussBoxMLE ξStar N x) := by
  set xBar := (N : ℝ)⁻¹ * ∑ i : Fin N, x i
  set ξHat := max (ξStar - 1 / 2) (min (ξStar + 1 / 2) xBar)
  set vn := (N : ℝ)⁻¹ * ∑ i : Fin N, (x i - ξHat) ^ 2
  set ηHat := if vn ≤ Real.exp (-1) then -1 / 2 else min (1 / 2) ((1 / 2) * Real.log vn)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hη_mem : ηHat ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    by_cases hv : vn ≤ Real.exp (-1)
    · simp only [ηHat, hv, ↓reduceIte, mem_Icc]; constructor <;> norm_num
    · have hlog := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) (lt_of_not_ge hv))).mpr
        (lt_of_not_ge hv)
      simp only [ηHat, hv, ↓reduceIte, mem_Icc]
      exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
  refine ⟨by
      simp only [gaussBox, mem_ofPred_eq, gaussBoxMLE, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, hη_mem⟩,
    fun θ hθ ↦ ?_⟩
  have havg (t : EuclideanSpace ℝ (Fin 2)) :
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (gaussSubPDF (x i) t) = -(1 / 2) * Real.log (2 * π) -
        t 1 - (1 / 2) * ((N : ℝ)⁻¹ * ∑ i : Fin N, (x i - t 0) ^ 2) * Real.exp (-2 * t 1) := by
    simp_rw [log_gaussSubPDF_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, mul_sub]
    rw [show (N : ℝ)⁻¹ * ((N : ℝ) * (-(1 / 2) * Real.log (2 * π))) = -(1 / 2) * Real.log (2 * π)
      by field_simp, show (N : ℝ)⁻¹ * ((N : ℝ) * t 1) = t 1 by field_simp]; ring
  have hsq_le : vn ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (x i - θ 0) ^ 2 := by
    change (N : ℝ)⁻¹ * ∑ i : Fin N, (x i - ξHat) ^ 2 ≤ _
    rw [sum_sq_sub_bias_variance hN x ξHat, sum_sq_sub_bias_variance hN x (θ 0)]
    have hbias := proj_interval_sq_le xBar (by linarith) hθ.1; gcongr
  have h0 : gaussBoxMLE ξStar N x 0 = ξHat := rfl; have h1 : gaussBoxMLE ξStar N x 1 = ηHat := rfl
  dsimp only; rw [havg θ, havg (gaussBoxMLE ξStar N x), h0, h1]
  have hη_max : -θ 1 - (1 / 2) * vn * Real.exp (-2 * θ 1) ≤
      -ηHat - (1 / 2) * vn * Real.exp (-2 * ηHat) := quad_exp_max_box vn hθ.2
  have hterm : -(1 / 2) * ((N : ℝ)⁻¹ * ∑ i : Fin N, (x i - θ 0) ^ 2) * Real.exp (-2 * θ 1) ≤
      -(1 / 2) * vn * Real.exp (-2 * θ 1) := by nlinarith [hsq_le, Real.exp_pos (-2 * θ 1)]
  change _ ≤ -(1 / 2) * Real.log (2 * π) - ηHat - (1 / 2) * vn * Real.exp (-2 * ηHat); linarith

/-- Joint intended-domain non-vacuity witness for separate-group i.i.d. maximum likelihood on the
`Fin 2` (joint `Fin 2 ⊕ Fin 2`) Gaussian location-log-scale submodel ($\alpha = 0$), verifying all
17 `IsRegularParametricModel` conditions, Borel-measurable box MLEs, and Prop 5.14 asymptotic
normality with `0 < V_sep`. -/
theorem exists_separateMLE_smsn_iid_witness :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun x θ ↦ snParamPDF x (toLp 2 ![θ 0, θ 1, 0])
    let K : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun ξStar ↦
      {θ | θ 0 ∈ Icc (ξStar - 1 / 2) (ξStar + 1 / 2) ∧ θ 1 ∈ Icc (-1 / 2) (1 / 2)}
    let θStar₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 0]
    let θStar₁ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![2, 0]
    let score : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x θ ↦
      toLp 2 ![(x - θ 0) * Real.exp (-2 * θ 1), (x - θ 0) ^ 2 * Real.exp (-2 * θ 1) - 1]
    let hess : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x θ ↦
      Matrix.of ![![-Real.exp (-2 * θ 1), -2 * (x - θ 0) * Real.exp (-2 * θ 1)],
        ![-2 * (x - θ 0) * Real.exp (-2 * θ 1), -2 * (x - θ 0) ^ 2 * Real.exp (-2 * θ 1)]]
    let I_fish : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let θHat : ℝ → (N : ℕ) → (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2) := fun ξStar N x ↦
      let ξHat := max (ξStar - 1 / 2) (min (ξStar + 1 / 2) ((N : ℝ)⁻¹ * ∑ i : Fin N, x i))
      let vn := (N : ℝ)⁻¹ * ∑ i : Fin N, (x i - ξHat) ^ 2
      toLp 2 ![ξHat, if vn ≤ Real.exp (-1) then -1 / 2 else min (1 / 2) ((1 / 2) * Real.log vn)]
    let n₀ : ℕ → ℕ := fun m ↦ 2 * (m + 1); let n₁ : ℕ → ℕ := fun m ↦ 3 * (m + 1)
    let η₀ : ℝ := 2 / 5; let η₁ : ℝ := 3 / 5
    let φ := jointEstimatingFunction 1 3 (4 / 5) (1 / 5) f f
    let θStar := joinParams θStar₀ θStar₁
    let SigmaSep := separateGroupCovMatrix η₀ η₁ I_fish I_fish
    let P : (m : ℕ) → Measure ((Fin (n₀ m) → ℝ) × (Fin (n₁ m) → ℝ)) := fun m ↦
      (Measure.pi fun _ : Fin (n₀ m) ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (n₁ m) ↦ gaussianReal 2 1)
    let θHatJoint : (m : ℕ) → (Fin (n₀ m) → ℝ) × (Fin (n₁ m) → ℝ) →
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
      fun m ω ↦ joinParams (θHat 0 (n₀ m) ω.1) (θHat 2 (n₁ m) ω.2)
    let n : ℕ → ℕ := fun m ↦ n₀ m + n₁ m
    (∀ x θ, f x θ = gaussianPDFReal (θ 0) ((Real.exp (θ 1)) ^ 2).toNNReal x) ∧
      densityMeasure f θStar₀ = gaussianReal 0 1 ∧ densityMeasure f θStar₁ = gaussianReal 2 1 ∧
      IsRegularParametricModel univ (K 0) f score hess θStar₀ I_fish ∧
      IsRegularParametricModel univ (K 2) f score hess θStar₁ I_fish ∧
      (∀ m, Measurable (θHat 0 (n₀ m))) ∧ (∀ m, Measurable (θHat 2 (n₁ m))) ∧
      (∀ m (x₀ : Fin (n₀ m) → ℝ), IsEmpiricalMaximizerOn (K 0)
        (fun θ ↦ (n₀ m : ℝ)⁻¹ * ∑ i : Fin (n₀ m), Real.log (f (x₀ i) θ)) (θHat 0 (n₀ m) x₀)) ∧
      (∀ m (x₁ : Fin (n₁ m) → ℝ), IsEmpiricalMaximizerOn (K 2)
        (fun θ ↦ (n₁ m : ℝ)⁻¹ * ∑ j : Fin (n₁ m), Real.log (f (x₁ j) θ)) (θHat 2 (n₁ m) x₁)) ∧
      ∃ a b cStar₀ : ℝ, a < b ∧ cStar₀ ∈ Ioo a b ∧ cStar₀ ∈ optimalCutoffSet a b 1 3 (4 / 5)
          (1 / 5) (cdf (densityMeasure f θStar₀)) (cdf (densityMeasure f θStar₁)) ∧
        let V_sep := asymptoticCutoffVariance (gradTheta φ cStar₀ θStar) SigmaSep
          (deriv (fun c ↦ φ c θStar) cStar₀)
        let gradCStar := -(deriv (fun c ↦ φ c θStar) cStar₀)⁻¹ • gradTheta φ cStar₀ θStar
        SigmaSep.PosDef ∧ 0 < V_sep ∧
          (∀ ε > 0, Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖θHatJoint m ω - θStar‖}) atTop
            (𝓝 0)) ∧
          (∀ {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
            {ZJoint : Ω'' → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)},
            HasLaw ZJoint (multivariateGaussian 0 SigmaSep) P'' → TendstoInDistribution
              (fun m ω ↦ √(n m : ℝ) • (θHatJoint m ω - θStar)) atTop ZJoint P P'') ∧
          ∃ (U : Set (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))) (W₀ : Set ℝ)
            (cBranch : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℝ),
            IsOpen U ∧ θStar ∈ U ∧ IsOpen W₀ ∧ W₀ ⊆ Ioo a b ∧ cStar₀ ∈ W₀ ∧ Measurable cBranch ∧
            ContDiffOn ℝ 1 cBranch U ∧ cBranch θStar = cStar₀ ∧ (∀ θ ∈ U, ∀ c ∈ W₀,
              φ c θ = 0 ↔ c = cBranch θ) ∧ (∀ ε > 0, Tendsto (fun m ↦
              (P m).real {ω | ε ≤ |cBranch (θHatJoint m ω) - cStar₀|}) atTop (𝓝 0)) ∧
            IsLittleOP P (fun m ω ↦ cBranch (θHatJoint m ω) - cStar₀) (fun _ ↦ 1) ∧
            IsLittleOP P (fun m ω ↦ cBranch (θHatJoint m ω) - cStar₀ -
              ⟪gradCStar, θHatJoint m ω - θStar⟫) (fun m ↦ (√(n m : ℝ))⁻¹) ∧
            ∀ {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
              {WCutoff : Ω'' → ℝ} (hV_nn : 0 ≤ V_sep),
              HasLaw WCutoff (gaussianReal 0 ⟨V_sep, hV_nn⟩) P'' →
              TendstoInDistribution (fun m ω ↦ √(n m : ℝ) * (cBranch (θHatJoint m ω) - cStar₀))
                atTop WCutoff P P'' := by
  intro f K θStar₀ θStar₁ score hess I_fish θHat n₀ n₁ η₀ η₁ φ θStar SigmaSep P θHatJoint n
  have hReg₀ : IsRegularParametricModel univ (K 0) f score hess θStar₀ I_fish :=
    isRegularParametricModel_gaussBox 0
  have hReg₁ : IsRegularParametricModel univ (K 2) f score hess θStar₁ I_fish :=
    isRegularParametricModel_gaussBox 2
  have := hReg₀.isProbabilityMeasure; have := hReg₁.isProbabilityMeasure
  have hmeas₀ : ∀ m, Measurable (θHat 0 (n₀ m)) := fun m ↦ measurable_gaussBoxMLE 0 (n₀ m)
  have hmeas₁ : ∀ m, Measurable (θHat 2 (n₁ m)) := fun m ↦ measurable_gaussBoxMLE 2 (n₁ m)
  have hdm₀ : densityMeasure f θStar₀ = gaussianReal 0 1 := densityMeasure_gaussSubPDF_star 0
  have hdm₁ : densityMeasure f θStar₁ = gaussianReal 2 1 := densityMeasure_gaussSubPDF_star 2
  let θ3₀ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![0, 0, 0]
  let θ3₁ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![2, 0, 0]
  have hf₀_sn : ∀ c, f c θStar₀ = snParamPDF c θ3₀ := fun _ ↦ rfl
  have hf₁_sn : ∀ c, f c θStar₁ = snParamPDF c θ3₁ := fun _ ↦ rfl
  have hF₀_sn : cdf (densityMeasure f θStar₀) = cdf (snParamMeasure θ3₀) := by
    rw [hdm₀, snParamMeasure_zero_skew (θ := θ3₀) (by simp [θ3₀])]; simp [θ3₀]
  have hF₁_sn : cdf (densityMeasure f θStar₁) = cdf (snParamMeasure θ3₁) := by
    rw [hdm₁, snParamMeasure_zero_skew (θ := θ3₁) (by simp [θ3₁])]; simp [θ3₁]
  obtain ⟨a, b, cStar₀, _, hab, hcStar₀_m, _, _, _, hF₀_d, hF₁_d, hf₀_c, hf₁_c, hmlr, hLa, hLb,
    _, _, hcStar₀_s, _, hcStar₀_z, _, _⟩ :=
    snLocationShift_cutoff_data 0 (4 / 5) (1 / 5) (by norm_num) (by norm_num)
  have hcStar₀_opt : cStar₀ ∈ optimalCutoffSet a b 1 3 (4 / 5) (1 / 5)
      (cdf (densityMeasure f θStar₀)) (cdf (densityMeasure f θStar₁)) := by
    rw [hF₀_sn, hF₁_sn, hcStar₀_s]; exact mem_singleton cStar₀
  have hf_sm : ContDiffOn ℝ 1 (Function.uncurry f) univ :=
    contDiff_one_uncurry_gaussSubPDF.contDiffOn
  have hφ_sm : ContDiffOn ℝ 1 (Function.uncurry φ) univ := by
    simpa [φ] using contDiffOn_jointEstimatingFunction 1 3 (4 / 5) (1 / 5) hf_sm hf_sm
  have hφ_slope : deriv (fun c ↦ φ c θStar) cStar₀ ≠ 0 := by
    rw [show (fun c ↦ φ c θStar) = fun c ↦ jointEstimatingFunction 1 3 (4 / 5) (1 / 5)
        snParamPDF snParamPDF c (joinParams θ3₀ θ3₁) by ext c; simp [φ, θStar, hf₀_sn, hf₁_sn]]
    exact deriv_jointEstimatingFunction_snLocationShift_ne_zero (by norm_num : (0 : ℝ) < 2)
      (by norm_num) (by norm_num) hcStar₀_z
  have hf₀_c' : DifferentiableAt ℝ (fun x ↦ f x θStar₀) cStar₀ :=
    differentiable_snParamPDF_c θ3₀ cStar₀
  have hrat (c : ℕ) (η : ℝ) (hc : (c : ℝ) / 5 = η) :
      Tendsto (fun m ↦ ((c * (m + 1) : ℕ) : ℝ) / ((n₀ m + n₁ m : ℕ) : ℝ)) atTop (𝓝 η) :=
    tendsto_const_nhds.congr fun m ↦ by
      dsimp [n₀, n₁]; push_cast
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [← hc]; field_simp; ring
  obtain ⟨hS_pos, _, hV_eq, hcons_θ, hAN_joint, U, W₀, cBranch, hU_o, _, hθU, hW₀_o, hW₀_s,
      hcStarW₀, hc_m, hc_sm, hc_self, hroot_iff, hc_cons, hc_op1, hc_rem, hc_an⟩ :=
    separate_mle_pi_joint_and_cutoff_asymptotics hReg₀ hReg₁
      (fun m ↦ (hmeas₀ m).aemeasurable) (fun m ↦ (hmeas₁ m).aemeasurable)
      (fun m x₀ hn₀ ↦ isEmpiricalMaximizerOn_gaussBoxMLE 0 hn₀ x₀)
      (fun m x₁ hn₁ ↦ isEmpiricalMaximizerOn_gaussBoxMLE 2 hn₁ x₁) hab
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rwa [hF₀_sn]) (by rwa [hF₁_sn])
      (fun c hc ↦ by simp_rw [hF₀_sn, hf₀_sn]; exact hF₀_d c hc)
      (fun c hc ↦ by simp_rw [hF₁_sn, hf₁_sn]; exact hF₁_d c hc)
      (by simp_rw [hf₀_sn]; exact hf₀_c) (by simp_rw [hf₁_sn]; exact hf₁_c)
      (by simp_rw [hf₀_sn, hf₁_sn]; exact hmlr) (by simp_rw [hf₀_sn, hf₁_sn]; exact hLa)
      (by simp_rw [hf₀_sn, hf₁_sn]; exact hLb) hcStar₀_opt isOpen_univ (mem_univ _) hφ_sm
      hφ_slope hf₀_c' (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ by dsimp [n₀, n₁]; omega⟩)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (hrat 2 η₀ (by norm_num [η₀])) (hrat 3 η₁ (by norm_num [η₁]))
  have hgrad₀_ne : (gradTheta f cStar₀ θStar₀).ofLp ≠ 0 := fun hz ↦ by
    have hge : gradTheta f cStar₀ θStar₀ = f cStar₀ θStar₀ • score cStar₀ θStar₀ :=
      gradTheta_eq_of_hasFDerivAt (hasFDerivAt_gaussSubPDF cStar₀ θStar₀)
    have h0 := congrFun hz 0; have h1 := congrFun hz 1; rw [hge] at h0 h1
    simp only [PiLp.smul_apply, smul_eq_mul, score, Matrix.cons_val_zero, Matrix.cons_val_one,
      θStar₀, sub_zero, mul_zero, Real.exp_zero, mul_one, Pi.zero_apply] at h0 h1
    have hc0 := (mul_eq_zero.mp h0).resolve_left (snParamPDF_pos cStar₀ _).ne'
    have hc1 := (mul_eq_zero.mp h1).resolve_left (snParamPDF_pos cStar₀ _).ne'
    rw [hc0] at hc1; norm_num at hc1
  have hI_pos : I_fish.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hden_ne : 3 * (1 / 5 : ℝ) * deriv (fun x ↦ f x θStar₁) cStar₀ -
      1 * (4 / 5 : ℝ) * deriv (fun x ↦ f x θStar₀) cStar₀ ≠ 0 := by
    have h0c : DifferentiableAt ℝ (fun x ↦ f x (projGroup0 θStar)) cStar₀ := by
      simpa only [θStar, projGroup0_joinParams] using hf₀_c'
    have h1c : DifferentiableAt ℝ (fun x ↦ f x (projGroup1 θStar)) cStar₀ := by
      rw [projGroup1_joinParams]; exact differentiable_snParamPDF_c θ3₁ cStar₀
    simpa only [φ, θStar, projGroup0_joinParams, projGroup1_joinParams] using
      (deriv_jointEstimatingFunction_c (1 : ℝ) 3 (4 / 5) (1 / 5) h0c h1c).symm.trans_ne hφ_slope
  have hV_sep_pos : 0 < asymptoticCutoffVariance (gradTheta φ cStar₀ θStar) SigmaSep
      (deriv (fun c ↦ φ c θStar) cStar₀) := by
    dsimp only [φ, θStar, SigmaSep]; rw [hV_eq]
    refine add_pos_of_pos_of_nonneg (div_pos (mul_pos (by norm_num) ?_)
      (sq_pos_of_ne_zero hden_ne)) (div_nonneg (mul_nonneg (by norm_num) ?_) (sq_nonneg _))
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < η₀))
        (by simpa only [star_trivial] using hI_pos.inv.dotProduct_mulVec_pos hgrad₀_ne)
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ η₁))
        (hI_pos.inv.posSemidef.dotProduct_mulVec_nonneg _)
  have hP_eq : ∀ m, (Measure.pi fun _ : Fin (n₀ m) ↦ densityMeasure f θStar₀).prod
      (Measure.pi fun _ : Fin (n₁ m) ↦ densityMeasure f θStar₁) = P m := fun m ↦ by
    simp only [P, hdm₀, hdm₁]
  rw [hdm₀, hdm₁] at hcons_θ hc_cons hc_op1 hc_rem
  exact ⟨gaussSubPDF_eq_gaussianPDFReal, hdm₀, hdm₁, hReg₀, hReg₁, hmeas₀, hmeas₁,
    fun m x₀ ↦ isEmpiricalMaximizerOn_gaussBoxMLE 0 (by dsimp [n₀]; omega) x₀,
    fun m x₁ ↦ isEmpiricalMaximizerOn_gaussBoxMLE 2 (by dsimp [n₁]; omega) x₁,
    a, b, cStar₀, hab, hcStar₀_m, hcStar₀_opt, hS_pos, hV_sep_pos, hcons_θ,
    fun hZ ↦ tendstoInDistribution_congr_measure hP_eq (hAN_joint hZ), U, W₀, cBranch, hU_o,
    hθU, hW₀_o, hW₀_s, hcStarW₀, hc_m, hc_sm, hc_self, hroot_iff, hc_cons, hc_op1, hc_rem,
    fun hV_nn hW ↦ tendstoInDistribution_congr_measure hP_eq (hc_an hV_nn hW)⟩

end Papers.arxiv_2605_07829
