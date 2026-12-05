module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato de Paula, Helena Mouriño, Tiago Dias
   Domingues, "Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of
   Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference",
   arXiv:2605.07829 (v1), https://arxiv.org/abs/2605.07829v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See Papers/arxiv_2605_07829/README.md. -/
public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Papers.arxiv_2605_07829.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Moments.Covariance
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution
/-! # Regular Parametric Maximum Likelihood Asymptotics and Two-Group Product Rescaling
Single-observation Cramér regularity (`IsRegularParametricModel`), KL identifiability, consistency
and asymptotic normality of single-group MLEs, positive definiteness of `separateGroupCovMatrix`,
and rescaled two-group joint asymptotic normality (`arXiv:2605.07829v1`, Section 5.6, Prop. 5.14)
under standard Lean axioms. Source discrepancies: None. -/
public section
noncomputable section
namespace Papers.arxiv_2605_07829
open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology
/-! ### 1. Parametric Density Measures, Cramér Regularity, and KL Identifiability -/
/-- Lebesgue-dominated measure on `ℝ` with density `x ↦ f x θ`. -/
def densityMeasure {E : Type*} (f : ℝ → E → ℝ) (θ : E) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f x θ))
/-- Unfolding formula for `densityMeasure`. -/
theorem densityMeasure_def {E : Type*} (f : ℝ → E → ℝ) (θ : E) :
    densityMeasure f θ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x θ)) := by rfl
/-- When `f · θ ≥ 0` integrates to `1`, `densityMeasure f θ` is a probability measure. -/
theorem isProbabilityMeasure_densityMeasure {E : Type*} {f : ℝ → E → ℝ} {θ : E}
    (hnn : ∀ x, 0 ≤ f x θ) (hint : Integrable (fun x ↦ f x θ) volume) (hone : ∫ x, f x θ = 1) :
    IsProbabilityMeasure (densityMeasure f θ) :=
  ⟨by rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn), hone,
        ENNReal.ofReal_one]⟩
section RegularModelAPI
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- Single-observation Cramér regularity conditions for a parametric density family `f` on `K ⊆ Θ`
around `θStar ∈ interior K`, with score `score`, score Jacobian `hess`, and Fisher information
`fisherInfo` under `densityMeasure f θStar`. -/
def IsRegularParametricModel (Θ K : Set (EuclideanSpace ℝ κ)) (f : ℝ → EuclideanSpace ℝ κ → ℝ)
    (score : ℝ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (hess : ℝ → EuclideanSpace ℝ κ → Matrix κ κ ℝ) (θStar : EuclideanSpace ℝ κ)
    (fisherInfo : Matrix κ κ ℝ) : Prop :=
  IsOpen Θ ∧ IsCompact K ∧ K ⊆ Θ ∧ θStar ∈ interior K ∧ (∀ x, ∀ θ ∈ K, 0 < f x θ) ∧
    (∀ θ ∈ K, Measurable (fun x ↦ f x θ)) ∧ (∀ θ ∈ K, Integrable (fun x ↦ f x θ) volume ∧
      ∫ x, f x θ = 1) ∧ (∀ θ ∈ K, (∀ᵐ x ∂volume, f x θ = f x θStar) → θ = θStar) ∧
    Integrable (fun x ↦ Real.log (f x θStar)) (densityMeasure f θStar) ∧
    (∃ B₀ : ℝ → ℝ, Measurable B₀ ∧ Integrable B₀ (densityMeasure f θStar) ∧ (∀ x, 0 ≤ B₀ x) ∧
      ∀ x, ∀ θ₁ ∈ K, ∀ θ₂ ∈ K, |Real.log (f x θ₁) - Real.log (f x θ₂)| ≤ B₀ x * dist θ₁ θ₂) ∧
    (∀ x, ∀ θ ∈ interior K, HasFDerivAt (fun t ↦ Real.log (f x t)) (innerSL ℝ (score x θ)) θ ∧
      HasFDerivAt (fun t ↦ score x t) (Matrix.toEuclideanCLM (𝕜 := ℝ) (hess x θ)) θ) ∧
    Measurable (fun x ↦ score x θStar) ∧ MemLp (fun x ↦ score x θStar) 2 (densityMeasure f θStar) ∧
    ∫ x, score x θStar ∂densityMeasure f θStar = 0 ∧
    fisherInfo = TauCeti.covMatrix ((densityMeasure f θStar).map (fun x ↦ score x θStar)) ∧
    fisherInfo.PosDef ∧ (∀ a b : κ, Measurable (fun x ↦ hess x θStar a b) ∧
      Integrable (fun x ↦ hess x θStar a b) (densityMeasure f θStar) ∧
      ∫ x, hess x θStar a b ∂densityMeasure f θStar = -fisherInfo a b) ∧
    (∃ δ₀ > 0, ∃ B₂ : ℝ → ℝ, Metric.ball θStar δ₀ ⊆ interior K ∧ Measurable B₂ ∧
      Integrable B₂ (densityMeasure f θStar) ∧ (∀ x, 0 ≤ B₂ x) ∧ ∀ x, ∀ θ ∈ Metric.ball θStar δ₀,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hess x θ - hess x θStar)‖ ≤ B₂ x * ‖θ - θStar‖)
/-- Definitional characterization of `IsRegularParametricModel`. -/
@[simp, grind =] theorem isRegularParametricModel_iff {Θ K : Set (EuclideanSpace ℝ κ)}
    {f : ℝ → EuclideanSpace ℝ κ → ℝ} {score : ℝ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {hess : ℝ → EuclideanSpace ℝ κ → Matrix κ κ ℝ} {θStar : EuclideanSpace ℝ κ}
    {fisherInfo : Matrix κ κ ℝ} : IsRegularParametricModel Θ K f score hess θStar fisherInfo ↔
      IsOpen Θ ∧ IsCompact K ∧ K ⊆ Θ ∧ θStar ∈ interior K ∧ (∀ x, ∀ θ ∈ K, 0 < f x θ) ∧
        (∀ θ ∈ K, Measurable (fun x ↦ f x θ)) ∧ (∀ θ ∈ K, Integrable (fun x ↦ f x θ) volume ∧
          ∫ x, f x θ = 1) ∧ (∀ θ ∈ K, (∀ᵐ x ∂volume, f x θ = f x θStar) → θ = θStar) ∧
        Integrable (fun x ↦ Real.log (f x θStar)) (densityMeasure f θStar) ∧
        (∃ B₀ : ℝ → ℝ, Measurable B₀ ∧ Integrable B₀ (densityMeasure f θStar) ∧ (∀ x, 0 ≤ B₀ x) ∧
          ∀ x, ∀ θ₁ ∈ K, ∀ θ₂ ∈ K, |Real.log (f x θ₁) - Real.log (f x θ₂)| ≤ B₀ x * dist θ₁ θ₂) ∧
        (∀ x, ∀ θ ∈ interior K, HasFDerivAt (fun t ↦ Real.log (f x t)) (innerSL ℝ (score x θ)) θ ∧
          HasFDerivAt (fun t ↦ score x t) (Matrix.toEuclideanCLM (𝕜 := ℝ) (hess x θ)) θ) ∧
        Measurable (fun x ↦ score x θStar) ∧
        MemLp (fun x ↦ score x θStar) 2 (densityMeasure f θStar) ∧
        ∫ x, score x θStar ∂densityMeasure f θStar = 0 ∧
        fisherInfo = TauCeti.covMatrix ((densityMeasure f θStar).map (fun x ↦ score x θStar)) ∧
        fisherInfo.PosDef ∧ (∀ a b : κ, Measurable (fun x ↦ hess x θStar a b) ∧
          Integrable (fun x ↦ hess x θStar a b) (densityMeasure f θStar) ∧
          ∫ x, hess x θStar a b ∂densityMeasure f θStar = -fisherInfo a b) ∧
        (∃ δ₀ > 0, ∃ B₂ : ℝ → ℝ, Metric.ball θStar δ₀ ⊆ interior K ∧ Measurable B₂ ∧
          Integrable B₂ (densityMeasure f θStar) ∧ (∀ x, 0 ≤ B₂ x) ∧ ∀ x,
            ∀ θ ∈ Metric.ball θStar δ₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
              (hess x θ - hess x θStar)‖ ≤ B₂ x * ‖θ - θStar‖) := by rfl
variable {Θ K : Set (EuclideanSpace ℝ κ)} {f : ℝ → EuclideanSpace ℝ κ → ℝ}
  {score : ℝ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
  {hess : ℝ → EuclideanSpace ℝ κ → Matrix κ κ ℝ} {θStar : EuclideanSpace ℝ κ}
  {fisherInfo : Matrix κ κ ℝ} (hReg : IsRegularParametricModel Θ K f score hess θStar fisherInfo)
include hReg
private lemma IsRegularParametricModel.mem_compact : θStar ∈ K := interior_subset hReg.2.2.2.1
/-- Under `IsRegularParametricModel`, `densityMeasure f θStar` is a probability measure. -/
theorem IsRegularParametricModel.isProbabilityMeasure :
    IsProbabilityMeasure (densityMeasure f θStar) :=
  isProbabilityMeasure_densityMeasure (fun x ↦ (hReg.2.2.2.2.1 x θStar hReg.mem_compact).le)
    (hReg.2.2.2.2.2.2.1 θStar hReg.mem_compact).1 (hReg.2.2.2.2.2.2.1 θStar hReg.mem_compact).2
private lemma IsRegularParametricModel.integrable_log {θ : EuclideanSpace ℝ κ} (hθ : θ ∈ K) :
    Integrable (fun x ↦ Real.log (f x θ)) (densityMeasure f θStar) := by
  have hθStar := hReg.mem_compact; obtain ⟨B₀, _, hB₀_int, _, hB₀_lip⟩ := hReg.2.2.2.2.2.2.2.2.2.1
  have hm : AEStronglyMeasurable (fun x ↦ Real.log (f x θ) - Real.log (f x θStar))
      (densityMeasure f θStar) := ((Real.measurable_log.comp (hReg.2.2.2.2.2.1 θ hθ)).sub
    (Real.measurable_log.comp (hReg.2.2.2.2.2.1 θStar hθStar))).aestronglyMeasurable
  exact (((hB₀_int.mul_const (dist θ θStar)).mono' hm (Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using hB₀_lip x θ hθ θStar hθStar)).add
      hReg.2.2.2.2.2.2.2.2.1).congr (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
private lemma IsRegularParametricModel.continuousOn_expectedLogLikelihood :
    ContinuousOn (fun θ ↦ ∫ x, Real.log (f x θ) ∂densityMeasure f θStar) K := by
  obtain ⟨B₀, _, hB₀_int, _, hB₀_lip⟩ := hReg.2.2.2.2.2.2.2.2.2.1
  let L := max (∫ x, B₀ x ∂densityMeasure f θStar) 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine Metric.continuousOn_iff.mpr fun θ₁ hθ₁ ε hε ↦ ⟨ε / L, div_pos hε hL, fun θ₂ hθ₂ hd ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hReg.integrable_log hθ₂) (hReg.integrable_log hθ₁)]
  exact (abs_integral_le_integral_abs.trans (integral_mono
    ((hReg.integrable_log hθ₂).sub (hReg.integrable_log hθ₁)).abs (hB₀_int.mul_const (dist θ₂ θ₁))
    fun x ↦ hB₀_lip x θ₂ hθ₂ θ₁ hθ₁)).trans_lt <| ((integral_mul_const _ _).trans_le
    (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)).trans_lt
    ((mul_lt_mul_of_pos_left hd hL).trans_eq (mul_div_cancel₀ ε hL.ne'))
/-- **Kullback–Leibler strict identifiability** of the expected log-likelihood on `K`. -/
theorem IsRegularParametricModel.isKLIdentifiableOn :
    IsKLIdentifiableOn K (fun θ ↦ ∫ x, Real.log (f x θ) ∂densityMeasure f θStar) θStar := by
  have := hReg.isProbabilityMeasure; have hθStar := hReg.mem_compact
  rw [isKLIdentifiableOn_iff]; refine ⟨hθStar, fun θ hθ hne ↦ ?_⟩
  let μ := densityMeasure f θStar; let φ (x : ℝ) : ℝ≥0 := Real.toNNReal (f x θStar)
  have hφ : Measurable φ := (hReg.2.2.2.2.2.1 θStar hθStar).real_toNNReal
  have hsm (x : ℝ) : φ x • (f x θ / f x θStar) = f x θ := by
    have hp := hReg.2.2.2.2.1 x θStar hθStar
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hp.le, mul_div_cancel₀ _ hp.ne']
  have hr_int : Integrable (fun x ↦ f x θ / f x θStar) μ := by
    rw [show μ = volume.withDensity (fun x ↦ (φ x : ℝ≥0∞)) from rfl,
      integrable_withDensity_iff_integrable_smul hφ]; simpa [hsm] using (hReg.2.2.2.2.2.2.1 θ hθ).1
  have hr_one : ∫ x, f x θ / f x θStar ∂μ = 1 := by
    rw [show μ = volume.withDensity (fun x ↦ (φ x : ℝ≥0∞)) from rfl,
      integral_withDensity_eq_integral_smul hφ]; simpa [hsm] using (hReg.2.2.2.2.2.2.1 θ hθ).2
  let D (x : ℝ) := (f x θ / f x θStar - 1) - (Real.log (f x θ) - Real.log (f x θStar))
  have hD_nn (x : ℝ) : 0 ≤ D x := by
    linarith [Real.log_sub_div_le_log_sub_one (hReg.2.2.2.2.1 x θStar hθStar)
      (hReg.2.2.2.2.1 x θ hθ)]
  have h1 : Integrable (fun x ↦ f x θ / f x θStar - 1) μ := hr_int.sub (integrable_const 1)
  have h2 : Integrable (fun x ↦ Real.log (f x θ) - Real.log (f x θStar)) μ :=
    (hReg.integrable_log hθ).sub (hReg.integrable_log hθStar)
  have hD_eq : ∫ x, D x ∂μ = ∫ x, Real.log (f x θStar) ∂μ - ∫ x, Real.log (f x θ) ∂μ := by
    change ∫ x, (f x θ / f x θStar - 1) - (Real.log (f x θ) - Real.log (f x θStar)) ∂μ = _
    rw [integral_sub h1 h2, integral_sub hr_int (integrable_const 1),
      integral_sub (hReg.integrable_log hθ) (hReg.integrable_log hθStar), hr_one, integral_const,
      probReal_univ, smul_eq_mul, mul_one]; ring
  have hD_pos : 0 < ∫ x, D x ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg hD_nn) fun hzero ↦ hne (hReg.2.2.2.2.2.2.2.1 θ hθ ?_)
    have hae := (integral_eq_zero_iff_of_nonneg hD_nn (h1.sub h2)).mp hzero.symm
    filter_upwards [(ae_withDensity_iff hφ.coe_nnreal_ennreal).mp hae] with x hx
    have hp := hReg.2.2.2.2.1 x θStar hθStar
    have hx0 : D x = 0 := hx (by simpa [φ, hp.le, pos_iff_ne_zero] using hp)
    exact (Real.log_sub_div_eq_log_sub_one_iff hp (hReg.2.2.2.2.1 x θ hθ)).mp
      (by dsimp only [D] at hx0; linarith)
  linarith [hD_eq]
end RegularModelAPI
/-! ### 2. Single-Group Cramér MLE Consistency and Asymptotic Normality -/
private lemma ae_eventually_of_eventually_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : ℕ → Ω → Prop} (h : ∀ᶠ k in atTop, ∀ᵐ ω ∂P, Q k ω) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, Q k ω := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h
  filter_upwards [ae_all_iff.mpr fun n ↦ hK₀ (K₀ + n) (Nat.le_add_right K₀ n)] with ω hω
  exact eventually_atTop.mpr ⟨K₀, fun k hk ↦ by simpa [Nat.add_sub_of_le hk] using hω (k - K₀)⟩
private lemma integrable_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {Y : Ω → ℝ} {g : ℝ → ℝ} (hLaw : HasLaw Y μ P) (hg : Measurable g)
    (hint : Integrable g μ) : Integrable (fun ω ↦ g (Y ω)) P := by
  rw [← hLaw.map_eq] at hint
  exact (integrable_map_measure hg.aestronglyMeasurable hLaw.aemeasurable).mp hint
private lemma integral_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {Y : Ω → ℝ} {g : ℝ → ℝ} (hLaw : HasLaw Y μ P) (hg : Measurable g) :
    ∫ ω, g (Y ω) ∂P = ∫ x, g x ∂μ := by
  rw [← hLaw.map_eq, integral_map hLaw.aemeasurable hg.aestronglyMeasurable]
private lemma norm_score_taylor_remainder_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {score : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {hess : EuclideanSpace ℝ κ → Matrix κ κ ℝ}
    {θStar θ : EuclideanSpace ℝ κ} {δ₀ B : ℝ} (hB : 0 ≤ B) (hθ : θ ∈ Metric.ball θStar δ₀)
    (hd : ∀ t ∈ Metric.ball θStar δ₀, HasFDerivAt score (Matrix.toEuclideanCLM (𝕜 := ℝ) (hess t)) t)
    (hlip : ∀ t ∈ Metric.ball θStar δ₀,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hess t - hess θStar)‖ ≤ B * ‖t - θStar‖) :
    ‖score θ - score θStar - Matrix.toEuclideanCLM (𝕜 := ℝ) (hess θStar) (θ - θStar)‖ ≤
      B * ‖θ - θStar‖ ^ 2 := by
  have hseg : segment ℝ θStar θ ⊆ Metric.ball θStar δ₀ := (convex_ball θStar δ₀).segment_subset
    (Metric.mem_ball_self (dist_nonneg.trans_lt (Metric.mem_ball.mp hθ))) hθ
  have hbd : ∀ t ∈ segment ℝ θStar θ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hess t) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (hess θStar)‖ ≤ B * ‖θ - θStar‖ := fun t ht ↦ by
    rw [← map_sub]; refine (hlip t (hseg ht)).trans (mul_le_mul_of_nonneg_left ?_ hB)
    rcases ht with ⟨a, b, _, hb, hab, rfl⟩; rw [show a • θStar + b • θ - θStar = b • (θ - θStar) by
      rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg hb]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  exact (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun t ht ↦ (hd t (hseg ht)).hasFDerivWithinAt) hbd (convex_segment θStar θ)
    (left_mem_segment ℝ θStar θ) (right_mem_segment ℝ θStar θ)).trans_eq (by ring)
private lemma sqrt_mul_inv_eq_inv_sqrt (N : ℕ) : √(N : ℝ) * (N : ℝ)⁻¹ = (√(N : ℝ))⁻¹ := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hs : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; exact mul_left_cancel₀ hs
    (by rw [← mul_assoc, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne', mul_inv_cancel₀ hs])
private lemma hasFDerivAt_sampleAvgLog {κ : Type*} [Fintype κ] {f : ℝ → EuclideanSpace ℝ κ → ℝ}
    {score : ℝ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {N : ℕ} (x : ℕ → ℝ)
    {θ : EuclideanSpace ℝ κ} (hderiv : ∀ j < N,
      HasFDerivAt (fun t ↦ Real.log (f (x j) t)) (innerSL ℝ (score (x j) θ)) θ) :
    HasFDerivAt (fun t ↦ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, Real.log (f (x j) t))
      (innerSL ℝ ((N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, score (x j) θ)) θ := by
  refine (((HasFDerivAt.sum fun j hj ↦ hderiv j (Finset.mem_range.mp hj)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply])).const_mul
    (N : ℝ)⁻¹).congr_fderiv ?_
  ext v; simp only [smul_apply, sum_apply, innerSL_apply_apply, real_inner_smul_left, sum_inner,
    smul_eq_mul]
section SingleGroupIID
variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω}
  {Θ K : Set (EuclideanSpace ℝ κ)} {f : ℝ → EuclideanSpace ℝ κ → ℝ}
  {score : ℝ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
  {hess : ℝ → EuclideanSpace ℝ κ → Matrix κ κ ℝ} {θStar : EuclideanSpace ℝ κ}
  {fisherInfo : Matrix κ κ ℝ} (hReg : IsRegularParametricModel Θ K f score hess θStar fisherInfo)
  {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hLaw : ∀ j, HasLaw (X j) (densityMeasure f θStar) P)
include hReg hindep hLaw
private lemma ae_tendsto_mle_subseq {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {θHat : ℕ → Ω → EuclideanSpace ℝ κ} (hmax : ∀ᶠ k in atTop, ∀ᵐ ω ∂P, IsEmpiricalMaximizerOn K
      (fun θ ↦ (m k : ℝ)⁻¹ * ∑ j ∈ Finset.range (m k), Real.log (f (X j ω) θ)) (θHat k ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ θHat k ω) atTop (𝓝 θStar) := by
  obtain ⟨B₀, hB₀_meas, hB₀_int, hB₀_nn, hB₀_lip⟩ := hReg.2.2.2.2.2.2.2.2.2.1
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(hLaw j).aemeasurable, (hLaw 0).aemeasurable, (hLaw j).map_eq.trans (hLaw 0).map_eq.symm⟩
  have hlm (θ : EuclideanSpace ℝ κ) (hθ : θ ∈ K) : Measurable (fun x ↦ Real.log (f x θ)) :=
    Real.measurable_log.comp (hReg.2.2.2.2.2.1 θ hθ)
  have hunif := ae_uniform_tendsto_sampleAvgCriterion_of_iid hReg.2.1
    (fun _ _ hij ↦ hindep.indepFun hij) hident hB₀_nn hB₀_lip hlm hB₀_meas
    (fun θ hθ ↦ integrable_comp_of_hasLaw (g := fun x ↦ Real.log (f x θ)) (hLaw 0) (hlm θ hθ)
      (hReg.integrable_log hθ)) (integrable_comp_of_hasLaw (hLaw 0) hB₀_meas hB₀_int)
  filter_upwards [hunif, ae_eventually_of_eventually_ae hmax] with ω hω_u hω_m
  exact tendsto_of_uniform_tendsto_of_isEmpiricalMaximizerOn hReg.2.1
    hReg.continuousOn_expectedLogLikelihood hReg.isKLIdentifiableOn
    (fun ε hε ↦ (hm.eventually (hω_u ε hε)).mono fun k hk θ hθ ↦ by
      simpa only [sampleAvgCriterion_def, integral_comp_of_hasLaw (g := fun x ↦ Real.log (f x θ))
        (hLaw 0) (hlm θ hθ)] using hk θ hθ) hω_m
/-- **Almost-sure strong consistency of the single-group Cramér MLE**. -/
theorem ae_tendsto_mle {θHat : ℕ → Ω → EuclideanSpace ℝ κ}
    (hmax : ∀ (n : ℕ) ω, 1 ≤ n → IsEmpiricalMaximizerOn K
      (fun θ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (f (X j ω) θ)) (θHat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θStar) :=
  ae_tendsto_mle_subseq hReg hindep hLaw tendsto_id
    ((eventually_ge_atTop 1).mono fun n hn ↦ Eventually.of_forall fun ω ↦ hmax n ω hn)
variable [IsProbabilityMeasure P]
/-- **Consistency in probability of the single-group Cramér MLE**. -/
theorem tendsto_measureReal_mle {θHat : ℕ → Ω → EuclideanSpace ℝ κ}
    (hθ_meas : ∀ n, AEMeasurable (θHat n) P) (hmax : ∀ (n : ℕ) ω, 1 ≤ n → IsEmpiricalMaximizerOn K
      (fun θ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (f (X j ω) θ)) (θHat n ω))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n ↦ P.real {ω | ε ≤ ‖θHat n ω - θStar‖}) atTop (𝓝 0) :=
  tendstoInMeasure_iff_measureReal_norm.mp (tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (hθ_meas n).aestronglyMeasurable) (ae_tendsto_mle hReg hindep hLaw hmax)) ε hε
private lemma tendsto_measureReal_score_equicont {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {θHat : ℕ → Ω → EuclideanSpace ℝ κ} (hθ_meas : ∀ k, AEMeasurable (θHat k) P)
    (hθ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ θHat k ω) atTop (𝓝 θStar))
    (hθ_cons : ∀ ε > 0, Tendsto (fun k ↦ P.real {ω | ε ≤ ‖θHat k ω - θStar‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P.real {ω | ε * ((√(m k : ℝ))⁻¹ + ‖θHat k ω - θStar‖) ≤
      ‖(-((m k : ℝ)⁻¹ • ∑ j ∈ Finset.range (m k), score (X j ω) (θHat k ω)) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) fisherInfo (θHat k ω - θStar)) -
        (-((m k : ℝ)⁻¹ • ∑ j ∈ Finset.range (m k), score (X j ω) θStar) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) fisherInfo (θStar - θStar))‖}) atTop (𝓝 0) := by
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(hLaw j).aemeasurable, (hLaw 0).aemeasurable, (hLaw j).map_eq.trans (hLaw 0).map_eq.symm⟩
  obtain ⟨_, _, _, _, _, hhess, ⟨δ₀, hδ₀_pos, B₂, hball_int, hB₂_meas, hB₂_int, hB₂_nn, hB₂_lip⟩⟩ :=
    hReg.2.2.2.2.2.2.2.2.2.2.2; let H (N : ℕ) (ω : Ω) : Matrix κ κ ℝ :=
      (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, hess (X j ω) θStar + fisherInfo
  let c_rem (k : ℕ) (ω : Ω) : ℝ := ((m k : ℝ)⁻¹ * ∑ j ∈ Finset.range (m k), B₂ (X j ω)) *
    ‖θHat k ω - θStar‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H (m k) ω)‖
  have hH_m (N : ℕ) : AEMeasurable (H N) P := aemeasurable_pi_iff.mpr fun a ↦
    aemeasurable_pi_iff.mpr fun b ↦ by
      simp only [H, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact ((Finset.aemeasurable_fun_sum _ fun j _ ↦
        (hhess a b).1.comp_aemeasurable (hLaw j).aemeasurable).const_mul _).add_const _
  have hc_m (k : ℕ) : AEMeasurable (c_rem k) P := (((Finset.aemeasurable_fun_sum _ fun j _ ↦
      hB₂_meas.comp_aemeasurable (hLaw j).aemeasurable).const_mul _).mul
    (continuous_norm.measurable.comp_aemeasurable ((hθ_meas k).sub_const θStar))).add
    ((continuous_norm.comp Matrix.continuous_toEuclideanCLM).measurable.comp_aemeasurable
      (hH_m (m k))); have hB_lln := strong_law_ae_real (fun j ω ↦ B₂ (X j ω))
    (integrable_comp_of_hasLaw (hLaw 0) hB₂_meas hB₂_int)
    (fun _ _ hij ↦ (hindep.indepFun hij).comp hB₂_meas hB₂_meas) (fun j ↦ (hident j).comp hB₂_meas)
  have hH_lln : ∀ᵐ ω ∂P, ∀ a b : κ, Tendsto (fun N : ℕ ↦ H N ω a b) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
    filter_upwards [strong_law_ae_real (fun j ω ↦ hess (X j ω) θStar a b)
      (integrable_comp_of_hasLaw (hLaw 0) (hhess a b).1 (hhess a b).2.1)
      (fun _ _ hij ↦ (hindep.indepFun hij).comp (hhess a b).1 (hhess a b).1)
      (fun j ↦ (hident j).comp (hhess a b).1)] with ω hω
    simpa only [H, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      div_eq_inv_mul, integral_comp_of_hasLaw (hLaw 0) (hhess a b).1, (hhess a b).2.2,
      neg_add_cancel] using hω.add_const (fisherInfo a b)
  have hc_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ c_rem k ω) atTop (𝓝 0) := by
    filter_upwards [hθ_ae, hB_lln, hH_lln] with ω hω_θ hω_B hω_H
    have hn0 : Tendsto (fun k ↦ ‖θHat k ω - θStar‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using (continuous_norm.tendsto
        (0 : EuclideanSpace ℝ κ)).comp (by simpa only [sub_self] using hω_θ.sub_const θStar)
    have hBm : Tendsto (fun k ↦ (m k : ℝ)⁻¹ * ∑ j ∈ Finset.range (m k), B₂ (X j ω))
        atTop (𝓝 (∫ ω', B₂ (X 0 ω') ∂P)) := by
      simpa only [Function.comp_def, div_eq_inv_mul] using hω_B.comp hm
    have hH_mat : Tendsto (fun k ↦ H (m k) ω) atTop (𝓝 (0 : Matrix κ κ ℝ)) :=
      tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ (hω_H a b).comp hm
    have hHm : Tendsto (fun k ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H (m k) ω)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero, norm_zero] using
        ((continuous_norm.comp Matrix.continuous_toEuclideanCLM).tendsto 0).comp hH_mat
    simpa only [c_rem, mul_zero, add_zero] using (hBm.mul hn0).add hHm
  have hc_p := tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_of_tendsto_ae (fun k ↦ (hc_m k).aestronglyMeasurable) hc_ae) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (hθ_cons δ₀ hδ₀_pos).add hc_p)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with k hk1
  have hr_pos : 0 < (√(m k : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)))
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_union_le {ω | δ₀ ≤ ‖θHat k ω - θStar‖} {ω | ε ≤ ‖c_rem k ω - 0‖})
  by_contra hnot; simp only [mem_union, mem_ofPred_eq, sub_zero, Real.norm_eq_abs, not_or,
    not_le] at hnot; have hball : θHat k ω ∈ Metric.ball θStar δ₀ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hnot.1
  have ht1 : ‖-((m k : ℝ)⁻¹ • ∑ j ∈ Finset.range (m k), (score (X j ω) (θHat k ω) -
      score (X j ω) θStar - Matrix.toEuclideanCLM (𝕜 := ℝ) (hess (X j ω) θStar)
        (θHat k ω - θStar)))‖ ≤
      ((m k : ℝ)⁻¹ * ∑ j ∈ Finset.range (m k), B₂ (X j ω)) * ‖θHat k ω - θStar‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦
      norm_score_taylor_remainder_le (hB₂_nn (X j ω)) hball
        (fun t ht ↦ (hReg.2.2.2.2.2.2.2.2.2.2.1 (X j ω) t (hball_int ht)).2)
        (hB₂_lip (X j ω))) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
      (by rw [← Finset.sum_mul, mul_assoc])
  have hdec : (-((m k : ℝ)⁻¹ • ∑ j ∈ Finset.range (m k), score (X j ω) (θHat k ω)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) fisherInfo (θHat k ω - θStar)) -
      (-((m k : ℝ)⁻¹ • ∑ j ∈ Finset.range (m k), score (X j ω) θStar) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) fisherInfo (θStar - θStar)) =
      -((m k : ℝ)⁻¹ • ∑ j ∈ Finset.range (m k), (score (X j ω) (θHat k ω) -
          score (X j ω) θStar - Matrix.toEuclideanCLM (𝕜 := ℝ) (hess (X j ω) θStar)
            (θHat k ω - θStar))) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (H (m k) ω) (θHat k ω - θStar) := by
    dsimp only [H]; rw [sub_self, map_zero, sub_zero, map_add, map_smul, map_sum, add_apply,
      smul_apply, sum_apply, Finset.sum_sub_distrib, Finset.sum_sub_distrib, smul_sub, smul_sub]
    abel
  have hn_le : ‖(-((m k : ℝ)⁻¹ • ∑ j ∈ Finset.range (m k), score (X j ω) (θHat k ω)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) fisherInfo (θHat k ω - θStar)) -
      (-((m k : ℝ)⁻¹ • ∑ j ∈ Finset.range (m k), score (X j ω) θStar) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) fisherInfo (θStar - θStar))‖ ≤
      c_rem k ω * ‖θHat k ω - θStar‖ := by
    rw [hdec]; exact (norm_sub_le _ _).trans ((add_le_add ht1
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (H (m k) ω)).le_opNorm _)).trans_eq
      (by dsimp only [c_rem]; ring))
  have h1 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hnot.2.le)
    (norm_nonneg (θHat k ω - θStar)); exact not_le_of_gt (hn_le.trans_lt (by nlinarith)) hω
/-- **Cramér MLE asymptotic normality along a sample-size schedule `m k → ∞`**. -/
theorem tendstoInDistribution_mle_subseq {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {θHat : ℕ → Ω → EuclideanSpace ℝ κ} (hθ_meas : ∀ k, AEMeasurable (θHat k) P)
    (hmax : ∀ᶠ k in atTop, ∀ᵐ ω ∂P, IsEmpiricalMaximizerOn K
      (fun θ ↦ (m k : ℝ)⁻¹ * ∑ j ∈ Finset.range (m k), Real.log (f (X j ω) θ)) (θHat k ω))
    {W : Ω'' → EuclideanSpace ℝ κ} (hW : HasLaw W (multivariateGaussian 0 fisherInfo⁻¹) P'') :
    TendstoInDistribution (fun k ω ↦ √(m k : ℝ) • (θHat k ω - θStar)) atTop W (fun _ ↦ P) P'' := by
  have := hReg.isProbabilityMeasure; have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(hLaw j).aemeasurable, (hLaw 0).aemeasurable, (hLaw j).map_eq.trans (hLaw 0).map_eq.symm⟩
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) fisherInfo; let Ψ (θ : _) := L (θ - θStar)
  let Ψ_est (k : ℕ) (ω : Ω) (θ : _) := -((m k : ℝ)⁻¹ • ∑ j ∈ Finset.range (m k), score (X j ω) θ)
  have hΨ_deriv : HasFDerivAt Ψ L θStar := (((L.hasFDerivAt (x := θStar)).sub
    (hasFDerivAt_const (L θStar) θStar)).congr_of_eventuallyEq
      (Eventually.of_forall fun θ ↦ map_sub L θ θStar)).congr_fderiv (sub_zero L)
  have hθ_ae := ae_tendsto_mle_subseq hReg hindep hLaw hm hmax
  have hθ_cons : ∀ ε > 0, Tendsto (fun k ↦ P.real {ω | ε ≤ ‖θHat k ω - θStar‖}) atTop (𝓝 0) :=
    fun ε hε ↦ tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_of_tendsto_ae (fun k ↦ (hθ_meas k).aestronglyMeasurable) hθ_ae) ε hε
  obtain ⟨hscore_meas, hscore_Lp, hscore_mean, hfisher_eq, hfisher_pos, _,
    ⟨δ₀, hδ₀_pos, _, hball_int, _, _, _, _⟩⟩ := hReg.2.2.2.2.2.2.2.2.2.2.2
  have hZ_approx : ∀ ε > 0,
      Tendsto (fun k ↦ P.real {ω | ε ≤ ‖√(m k : ℝ) • Ψ_est k ω (θHat k ω)‖}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hθ_cons δ₀ hδ₀_pos)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hmax.mono fun k hk_ae ↦ by
        let N_bad := {ω | ¬ IsEmpiricalMaximizerOn K
          (fun θ ↦ (m k : ℝ)⁻¹ * ∑ j ∈ Finset.range (m k), Real.log (f (X j ω) θ)) (θHat k ω)}
        have hN0 : P.real N_bad = 0 := by rw [measureReal_def, ae_iff.mp hk_ae, ENNReal.toReal_zero]
        refine (measureReal_mono fun ω hω ↦ ?_).trans
          ((measureReal_union_le {ω | δ₀ ≤ ‖θHat k ω - θStar‖} N_bad).trans_eq (by simp [hN0]))
        by_contra hnot; simp only [mem_union, mem_ofPred_eq, N_bad, not_or, not_le,
          Classical.not_not] at hnot
        have hint := hball_int (by simpa only [Metric.mem_ball, dist_eq_norm] using hnot.1)
        have hm_on : IsMaxOn (fun θ ↦ (m k : ℝ)⁻¹ * ∑ j ∈ Finset.range (m k),
            Real.log (f (X j ω) θ)) K (θHat k ω) := (isEmpiricalMaximizerOn_iff.mp hnot.2).2
        have hz := (hm_on.isLocalMax (mem_interior_iff_mem_nhds.mp hint)).hasFDerivAt_eq_zero
          (hasFDerivAt_sampleAvgLog (f := f) (score := score) (fun j ↦ X j ω) fun j _ ↦
            (hReg.2.2.2.2.2.2.2.2.2.2.1 (X j ω) (θHat k ω) hint).1)
        let v := (m k : ℝ)⁻¹ • ∑ j ∈ Finset.range (m k), score (X j ω) (θHat k ω)
        have hv : v = 0 := inner_self_eq_zero.mp <| by
          simpa only [innerSL_apply_apply, zero_apply] using DFunLike.congr_fun hz v
        linarith [show ε ≤ 0 by simpa [Ψ_est, v, hv] using hω])
  let Y (j : ℕ) (ω : Ω) := -score (X j ω) θStar
  have hS0 : MemLp (fun ω ↦ score (X 0 ω) θStar) 2 P := by
    have h1 := hscore_Lp; rw [← (hLaw 0).map_eq] at h1
    exact (memLp_map_measure_iff hscore_meas.aestronglyMeasurable (hLaw 0).aemeasurable).mp h1
  have hY_Lp : MemLp (Y 0) 2 P := hS0.neg; have hY_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    change ∫ ω, -score (X 0 ω) θStar ∂P = 0; rw [integral_neg, ← neg_eq_zero.mpr hscore_mean,
      neg_inj, ← (hLaw 0).map_eq, integral_map (hLaw 0).aemeasurable
        hscore_meas.aestronglyMeasurable]
  have hcov_Y : TauCeti.covMatrix (P.map (Y 0)) = fisherInfo := by
    ext a b; rw [covMatrix_map_apply hY_Lp a b]
    change cov[-(fun ω ↦ score (X 0 ω) θStar a), -(fun ω ↦ score (X 0 ω) θStar b); P] = _
    rw [covariance_neg_left, covariance_neg_right, neg_neg, ← covMatrix_map_apply hS0 a b]
    have hm0 : P.map (fun ω ↦ score (X 0 ω) θStar) =
        (densityMeasure f θStar).map (fun x ↦ score x θStar) := by rw [← (hLaw 0).map_eq,
      AEMeasurable.map_map_of_aemeasurable hscore_meas.aemeasurable (hLaw 0).aemeasurable]; rfl
    rw [hm0, hfisher_eq]
  have hCLT : TendstoInDistribution (fun k ω ↦ √(m k : ℝ) • Ψ_est k ω θStar) atTop
      (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (fun _ ↦ P)
      (multivariateGaussian 0 fisherInfo) := by
    have hN : TendstoInDistribution (fun (N : ℕ) ω ↦ (√(N : ℝ))⁻¹ •
        (∑ j ∈ Finset.range N, Y j ω - (N : ℝ) • ∫ ω', Y 0 ω' ∂P)) atTop
        (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (fun _ ↦ P)
        (multivariateGaussian 0 fisherInfo) := by
      rw [← hcov_Y]; exact tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
        (hindep.comp (fun _ x ↦ -score x θStar) (fun _ ↦ hscore_meas.neg))
        (fun j ↦ (hident j).comp hscore_meas.neg) hY_Lp HasLaw.id
    refine (hN.comp_tendsto hm).congr (fun k ↦ Eventually.of_forall fun ω ↦ ?_) .rfl
    dsimp only [Ψ_est, Y]; rw [hY_mean, smul_zero, sub_zero, Finset.sum_neg_distrib, smul_neg,
      smul_neg, smul_smul, sqrt_mul_inv_eq_inv_sqrt]
  exact tendstoInDistribution_information_equality_multivariateGaussian hfisher_pos
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)) (by simp [Ψ]) hΨ_deriv
    hθ_meas hθ_cons hZ_approx (fun _ hε ↦ tendsto_measureReal_score_equicont hReg hindep hLaw hm
      hθ_meas hθ_ae hθ_cons hε) hCLT HasLaw.id hW
/-- **Single-group Cramér MLE asymptotic normality**. -/
theorem tendstoInDistribution_mle {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {θHat : ℕ → Ω → EuclideanSpace ℝ κ}
    (hθ_meas : ∀ n, AEMeasurable (θHat n) P) (hmax : ∀ (n : ℕ) ω, 1 ≤ n → IsEmpiricalMaximizerOn K
      (fun θ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (f (X j ω) θ)) (θHat n ω))
    {W : Ω'' → EuclideanSpace ℝ κ} (hW : HasLaw W (multivariateGaussian 0 fisherInfo⁻¹) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θStar)) atTop W (fun _ ↦ P) P'' :=
  tendstoInDistribution_mle_subseq hReg hindep hLaw tendsto_id hθ_meas
    ((eventually_ge_atTop 1).mono fun n hn ↦ Eventually.of_forall fun ω ↦ hmax n ω hn) hW
end SingleGroupIID
section FiniteSamplePiTransfer
private def prefixProj (N : ℕ) (ω : ℕ → ℝ) : Fin N → ℝ := fun i ↦ ω i.1
private lemma measurePreserving_prefixProj (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) :
    MeasurePreserving (prefixProj N) (Measure.infinitePi fun _ : ℕ ↦ μ)
      (Measure.pi fun _ : Fin N ↦ μ) := ⟨Measurable.of_eval fun i ↦ measurable_pi_apply i.1, by
  change (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω (i : Fin N) ↦ ω (Fin.val i)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]⟩
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ K : Set (EuclideanSpace ℝ κ)}
  {f : ℝ → EuclideanSpace ℝ κ → ℝ} {score : ℝ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
  {hess : ℝ → EuclideanSpace ℝ κ → Matrix κ κ ℝ} {θStar : EuclideanSpace ℝ κ}
  {fisherInfo : Matrix κ κ ℝ} (hReg : IsRegularParametricModel Θ K f score hess θStar fisherInfo)
  {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {θHat : (k : ℕ) → (Fin (m k) → ℝ) → EuclideanSpace ℝ κ}
  (hθ_meas : ∀ k, AEMeasurable (θHat k) (Measure.pi fun _ : Fin (m k) ↦ densityMeasure f θStar))
  (hmax : ∀ k (x : Fin (m k) → ℝ), 1 ≤ m k → IsEmpiricalMaximizerOn K
    (fun θ ↦ (m k : ℝ)⁻¹ * ∑ i : Fin (m k), Real.log (f (x i) θ)) (θHat k x))
include hReg hm hθ_meas hmax
/-- **Finite-sample `Measure.pi` asymptotic normality of the Cramér MLE**. -/
theorem tendstoInDistribution_mle_pi {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {W : Ω'' → EuclideanSpace ℝ κ}
    (hW : HasLaw W (multivariateGaussian 0 fisherInfo⁻¹) P'') : have := hReg.isProbabilityMeasure
    TendstoInDistribution (fun k (x : Fin (m k) → ℝ) ↦ √(m k : ℝ) • (θHat k x - θStar))
      atTop W (fun k ↦ Measure.pi fun _ : Fin (m k) ↦ densityMeasure f θStar) P'' := by
  have := hReg.isProbabilityMeasure; let μ := densityMeasure f θStar
  let P_inf := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmp (k : ℕ) := measurePreserving_prefixProj μ (m k)
  have hLift : ∀ᶠ k in atTop, ∀ᵐ ω ∂P_inf, IsEmpiricalMaximizerOn K
      (fun θ ↦ (m k : ℝ)⁻¹ * ∑ j ∈ Finset.range (m k), Real.log (f (ω j) θ))
      (θHat k (prefixProj (m k) ω)) :=
    (hm.eventually (eventually_ge_atTop 1)).mono fun k hk1 ↦ Eventually.of_forall fun ω ↦ by
      have hs (θ : EuclideanSpace ℝ κ) : ∑ j ∈ Finset.range (m k), Real.log (f (ω j) θ) =
          ∑ i : Fin (m k), Real.log (f (prefixProj (m k) ω i) θ) :=
        (Fin.sum_univ_eq_sum_range (fun j ↦ Real.log (f (ω j) θ)) (m k)).symm
      simpa only [hs] using hmax k (prefixProj (m k) ω) hk1
  have hCLT := tendstoInDistribution_mle_subseq hReg
    (iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
    (fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩) hm
    (fun k ↦ (hθ_meas k).comp_quasiMeasurePreserving (hmp k).quasiMeasurePreserving) hLift hW
  refine ⟨fun k ↦ (measurable_const_smul √(m k : ℝ)).comp_aemeasurable
    ((hθ_meas k).sub_const θStar), hW.aemeasurable, hCLT.tendsto.congr fun k ↦ ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  let g : (Fin (m k) → ℝ) → EuclideanSpace ℝ κ := fun x ↦ √(m k : ℝ) • (θHat k x - θStar)
  have hg : AEMeasurable g (P_inf.map (prefixProj (m k))) := by
    rw [(hmp k).map_eq]
    exact (measurable_const_smul √(m k : ℝ)).comp_aemeasurable ((hθ_meas k).sub_const θStar)
  change P_inf.map (g ∘ prefixProj (m k)) = (Measure.pi fun _ : Fin (m k) ↦ μ).map g
  rw [← AEMeasurable.map_map_of_aemeasurable hg (hmp k).measurable.aemeasurable, (hmp k).map_eq]
/-- **Finite-sample `Measure.pi` consistency in probability of the Cramér MLE**. -/
theorem tendsto_measureReal_mle_pi {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (Measure.pi fun _ : Fin (m k) ↦ densityMeasure f θStar).real
      {x | ε ≤ ‖θHat k x - θStar‖}) atTop (𝓝 0) := by
  have := hReg.isProbabilityMeasure
  have hI : fisherInfo.PosDef := hReg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := hI.inv.posSemidef
  exact tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
    (tendstoInDistribution_mle_pi hReg hm hθ_meas hmax
      (HasLaw.id (μ := multivariateGaussian 0 fisherInfo⁻¹))) hε
end FiniteSamplePiTransfer
/-! ### 3. Block Covariance `separateGroupCovMatrix` and Independent Two-Group Rescaling -/
private lemma continuous_joinParams_uncurry {ι₀ ι₁ : Type*} :
    Continuous (fun p : EuclideanSpace ℝ ι₀ × EuclideanSpace ℝ ι₁ ↦ joinParams p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ ι₀ × EuclideanSpace ℝ ι₁ ↦ joinParams p.1 p.2) =
      fun p ↦ toLp 2 (Sum.elim p.1.ofLp p.2.ofLp) from funext fun p ↦ joinParams_def p.1 p.2]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_); cases k with
  | inl i => exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
  | inr j => exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
/-- Positive limiting sample proportion `n₀ m / n m → η > 0` with `n m → ∞` implies `n₀ m → ∞`. -/
theorem tendsto_nat_atTop_of_ratio_pos {n₀ n : ℕ → ℕ} {η : ℝ} (hn : Tendsto n atTop atTop)
    (hη : 0 < η) (hrat : Tendsto (fun m ↦ (n₀ m : ℝ) / (n m : ℝ)) atTop (𝓝 η)) :
    Tendsto n₀ atTop atTop := by
  rw [tendsto_atTop]; intro B; obtain ⟨M, hM⟩ := exists_nat_gt ((B : ℝ) / (η / 2))
  filter_upwards [hrat.eventually (lt_mem_nhds (half_lt_self hη)),
    hn.eventually (eventually_ge_atTop (max M 1))] with m hdiv hnm
  have hn_pos : (0 : ℝ) < (n m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hnm))
  have h1 : (B : ℝ) < (η / 2) * (n m : ℝ) := by
    rw [mul_comm]; exact (div_lt_iff₀ (half_pos hη)).mp
      (hM.trans_le (Nat.cast_le.mpr ((le_max_left M 1).trans hnm)))
  exact Nat.cast_le.mp (h1.trans ((lt_div_iff₀ hn_pos).mp hdiv)).le
private lemma tendstoInDistribution_rescaled_proj {κ Ω' : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n_k n : ℕ → ℕ} {η : ℝ} {I_k : Matrix κ κ ℝ}
    {θHat : (m : ℕ) → Ω m → EuclideanSpace ℝ κ} {θStar u : EuclideanSpace ℝ κ}
    {Z : Ω' → EuclideanSpace ℝ κ} (hn : Tendsto n atTop atTop) (hη : 0 < η)
    (hrat : Tendsto (fun m ↦ (n_k m : ℝ) / (n m : ℝ)) atTop (𝓝 η)) (hI : I_k.PosDef)
    (hθ_meas : ∀ m, AEMeasurable (θHat m) (P m))
    (hAN : TendstoInDistribution (fun m ω ↦ √(n_k m : ℝ) • (θHat m ω - θStar)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 I_k⁻¹) P') :
    TendstoInDistribution (fun m ω ↦ ⟪√(n m : ℝ) • (θHat m ω - θStar), u⟫) atTop
      (fun x : ℝ ↦ √(η⁻¹) * x) P (gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ I_k⁻¹.mulVec u.ofLp)
        (hI.inv.posSemidef.dotProduct_mulVec_nonneg u.ofLp))) := by
  have hnk_top := tendsto_nat_atTop_of_ratio_pos hn hη hrat
  have ha_lim : Tendsto (fun m ↦ √((n m : ℝ) / (n_k m : ℝ))) atTop (𝓝 √(η⁻¹)) :=
    (Real.continuous_sqrt.tendsto η⁻¹).comp <| (hrat.inv₀ hη.ne').congr' <|
      (hnk_top.eventually (eventually_ge_atTop 1)).mono fun _ _ ↦ by rw [inv_div]
  have h1d := (tendstoInDistribution_multivariateGaussian_iff hI.inv.posSemidef
    hAN.forall_aemeasurable hZ).mp hAN u; rw [inner_zero_left] at h1d
  have hprod := h1d.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun m _ ↦ √((n m : ℝ) / (n_k m : ℝ))) (c := √(η⁻¹)) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
    (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const) fun ε hε ↦
      tendsto_const_nhds.congr' <| (ha_lim.eventually (Metric.ball_mem_nhds _ hε)).mono
        fun m hm ↦ by
          dsimp only; have hemp : {ω : Ω m | ε ≤ dist √((n m : ℝ) / (n_k m : ℝ)) √(η⁻¹)} = ∅ :=
            eq_empty_of_forall_notMem fun _ hle ↦ not_le_of_gt (Metric.mem_ball.mp hm) hle
          rw [hemp, measureReal_empty]
  refine hprod.congr' (fun m ↦ (continuous_id.inner continuous_const).measurable.comp_aemeasurable
    ((measurable_const_smul √(n m : ℝ)).comp_aemeasurable ((hθ_meas m).sub_const θStar))) ?_ .rfl
  filter_upwards [hnk_top.eventually (eventually_ge_atTop 1)] with m hm1
  refine Eventually.of_forall fun ω ↦ ?_
  have hnk_pos : (0 : ℝ) < (n_k m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
  dsimp only [Function.comp_def]; rw [real_inner_smul_left, real_inner_smul_left, ← mul_assoc,
    ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hnk_pos.le), div_mul_cancel₀ _ hnk_pos.ne']
section SeparateGroupRescaling
variable {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
private lemma dotProduct_mulVec_separateGroupCovMatrix (η₀ η₁ : ℝ) (I₀ : Matrix ι₀ ι₀ ℝ)
    (I₁ : Matrix ι₁ ι₁ ℝ) (u : EuclideanSpace ℝ (ι₀ ⊕ ι₁)) :
    u.ofLp ⬝ᵥ (separateGroupCovMatrix η₀ η₁ I₀ I₁).mulVec u.ofLp =
      η₀⁻¹ * ((projGroup0 u).ofLp ⬝ᵥ I₀⁻¹.mulVec (projGroup0 u).ofLp) +
        η₁⁻¹ * ((projGroup1 u).ofLp ⬝ᵥ I₁⁻¹.mulVec (projGroup1 u).ofLp) := by
  rw [separateGroupCovMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add, show u.ofLp ∘ Sum.inl = (projGroup0 u).ofLp from funext fun i ↦
      (projGroup0_apply_coord u i).symm, show u.ofLp ∘ Sum.inr = (projGroup1 u).ofLp from
      funext fun j ↦ (projGroup1_apply_coord u j).symm]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, projGroup0_apply_coord, projGroup1_apply_coord, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)
private lemma isHermitian_separateGroupCovMatrix (η₀ η₁ : ℝ) {I₀ : Matrix ι₀ ι₀ ℝ}
    {I₁ : Matrix ι₁ ι₁ ℝ} (hI₀ : I₀.PosDef) (hI₁ : I₁.PosDef) :
    (separateGroupCovMatrix η₀ η₁ I₀ I₁).IsHermitian := by
  rw [separateGroupCovMatrix_def]; exact Matrix.IsHermitian.fromBlocks
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hI₀.inv.isHermitian])
    Matrix.conjTranspose_zero
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hI₁.inv.isHermitian])
/-- Positive definiteness of `separateGroupCovMatrix η₀ η₁ I₀ I₁`. -/
theorem posDef_separateGroupCovMatrix {η₀ η₁ : ℝ} {I₀ : Matrix ι₀ ι₀ ℝ} {I₁ : Matrix ι₁ ι₁ ℝ}
    (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) (hI₀ : I₀.PosDef) (hI₁ : I₁.PosDef) :
    (separateGroupCovMatrix η₀ η₁ I₀ I₁).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_separateGroupCovMatrix η₀ η₁ hI₀ hI₁) fun x hx ↦ ?_
  let u : EuclideanSpace ℝ (ι₀ ⊕ ι₁) := toLp 2 x
  change 0 < u.ofLp ⬝ᵥ (separateGroupCovMatrix η₀ η₁ I₀ I₁).mulVec u.ofLp
  rw [dotProduct_mulVec_separateGroupCovMatrix]
  have hnn0 : 0 ≤ η₀⁻¹ * ((projGroup0 u).ofLp ⬝ᵥ I₀⁻¹.mulVec (projGroup0 u).ofLp) := mul_nonneg
    (inv_nonneg.mpr hη₀.le) (hI₀.inv.posSemidef.dotProduct_mulVec_nonneg (projGroup0 u).ofLp)
  have hnn1 : 0 ≤ η₁⁻¹ * ((projGroup1 u).ofLp ⬝ᵥ I₁⁻¹.mulVec (projGroup1 u).ofLp) := mul_nonneg
    (inv_nonneg.mpr hη₁.le) (hI₁.inv.posSemidef.dotProduct_mulVec_nonneg (projGroup1 u).ofLp)
  by_cases h0 : (projGroup0 u).ofLp = 0
  · have h1 : (projGroup1 u).ofLp ≠ 0 := fun h1 ↦ hx <| by
      ext (i | j)
      · simpa only [u, projGroup0_apply_coord, ofLp_toLp, Pi.zero_apply] using congrFun h0 i
      · simpa only [u, projGroup1_apply_coord, ofLp_toLp, Pi.zero_apply] using congrFun h1 j
    have hp1 : 0 < (projGroup1 u).ofLp ⬝ᵥ I₁⁻¹.mulVec (projGroup1 u).ofLp := by
      simpa only [star_trivial] using hI₁.inv.dotProduct_mulVec_pos h1
    linarith [mul_pos (inv_pos.mpr hη₁) hp1]
  · have hp0 : 0 < (projGroup0 u).ofLp ⬝ᵥ I₀⁻¹.mulVec (projGroup0 u).ofLp := by
      simpa only [star_trivial] using hI₀.inv.dotProduct_mulVec_pos h0
    linarith [mul_pos (inv_pos.mpr hη₀) hp0]
/-- Positive semidefiniteness of `separateGroupCovMatrix η₀ η₁ I₀ I₁`. -/
theorem posSemidef_separateGroupCovMatrix {η₀ η₁ : ℝ} {I₀ : Matrix ι₀ ι₀ ℝ} {I₁ : Matrix ι₁ ι₁ ℝ}
    (hη₀ : 0 ≤ η₀) (hη₁ : 0 ≤ η₁) (hI₀ : I₀.PosDef) (hI₁ : I₁.PosDef) :
    (separateGroupCovMatrix η₀ η₁ I₀ I₁).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_separateGroupCovMatrix η₀ η₁ hI₀ hI₁) fun x ↦ ?_
  let u : EuclideanSpace ℝ (ι₀ ⊕ ι₁) := toLp 2 x
  change 0 ≤ u.ofLp ⬝ᵥ (separateGroupCovMatrix η₀ η₁ I₀ I₁).mulVec u.ofLp
  rw [dotProduct_mulVec_separateGroupCovMatrix]
  exact add_nonneg (mul_nonneg (inv_nonneg.mpr hη₀) (hI₀.inv.posSemidef.dotProduct_mulVec_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hη₁) (hI₁.inv.posSemidef.dotProduct_mulVec_nonneg _))
section JointProductParams
variable {Ω₀ Ω₁ : ℕ → Type*} [∀ m, MeasurableSpace (Ω₀ m)] [∀ m, MeasurableSpace (Ω₁ m)]
  {P₀ : (m : ℕ) → Measure (Ω₀ m)} [∀ m, IsProbabilityMeasure (P₀ m)]
  {P₁ : (m : ℕ) → Measure (Ω₁ m)} [∀ m, IsProbabilityMeasure (P₁ m)]
  {Ω₀' Ω₁' : Type*} [MeasurableSpace Ω₀'] {P₀' : Measure Ω₀'} [IsProbabilityMeasure P₀']
  [MeasurableSpace Ω₁'] {P₁' : Measure Ω₁'} [IsProbabilityMeasure P₁']
  {n₀ n₁ n : ℕ → ℕ} {η₀ η₁ : ℝ} {I₀ : Matrix ι₀ ι₀ ℝ} {I₁ : Matrix ι₁ ι₁ ℝ}
  {θHat₀ : (m : ℕ) → Ω₀ m → EuclideanSpace ℝ ι₀} {θStar₀ : EuclideanSpace ℝ ι₀}
  {θHat₁ : (m : ℕ) → Ω₁ m → EuclideanSpace ℝ ι₁} {θStar₁ : EuclideanSpace ℝ ι₁}
  {Z₀ : Ω₀' → EuclideanSpace ℝ ι₀} {Z₁ : Ω₁' → EuclideanSpace ℝ ι₁}
  (hn : Tendsto n atTop atTop) (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) (hI₀ : I₀.PosDef) (hI₁ : I₁.PosDef)
  (hrat₀ : Tendsto (fun m ↦ (n₀ m : ℝ) / (n m : ℝ)) atTop (𝓝 η₀))
  (hrat₁ : Tendsto (fun m ↦ (n₁ m : ℝ) / (n m : ℝ)) atTop (𝓝 η₁))
  (hθ₀_meas : ∀ m, AEMeasurable (θHat₀ m) (P₀ m)) (hθ₁_meas : ∀ m, AEMeasurable (θHat₁ m) (P₁ m))
  (hAN₀ : TendstoInDistribution (fun m ω₀ ↦ √(n₀ m : ℝ) • (θHat₀ m ω₀ - θStar₀)) atTop Z₀ P₀ P₀')
  (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 I₀⁻¹) P₀')
  (hAN₁ : TendstoInDistribution (fun m ω₁ ↦ √(n₁ m : ℝ) • (θHat₁ m ω₁ - θStar₁)) atTop Z₁ P₁ P₁')
  (hZ₁ : HasLaw Z₁ (multivariateGaussian 0 I₁⁻¹) P₁')
include hn hη₀ hη₁ hI₀ hI₁ hrat₀ hrat₁ hθ₀_meas hθ₁_meas hAN₀ hZ₀ hAN₁ hZ₁
/-- **Independent two-group rescaled joint asymptotic normality** under `n m → ∞` and positive
limiting sample proportions `n_k m / n m → η_k > 0`. -/
theorem tendstoInDistribution_joinParams_separateGroup {Ω'' : Type*} [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {W : Ω'' → EuclideanSpace ℝ (ι₀ ⊕ ι₁)}
    (hW : HasLaw W (multivariateGaussian 0 (separateGroupCovMatrix η₀ η₁ I₀ I₁)) P'') :
    TendstoInDistribution (fun m (ω : Ω₀ m × Ω₁ m) ↦ √(n m : ℝ) •
      (joinParams (θHat₀ m ω.1) (θHat₁ m ω.2) - joinParams θStar₀ θStar₁))
      atTop W (fun m ↦ (P₀ m).prod (P₁ m)) P'' := by
  let S := separateGroupCovMatrix η₀ η₁ I₀ I₁
  have hS : S.PosSemidef := (posDef_separateGroupCovMatrix hη₀ hη₁ hI₀ hI₁).posSemidef
  have hjm (m : ℕ) : AEMeasurable (fun ω : Ω₀ m × Ω₁ m ↦ √(n m : ℝ) •
      (joinParams (θHat₀ m ω.1) (θHat₁ m ω.2) - joinParams θStar₀ θStar₁))
      ((P₀ m).prod (P₁ m)) := by
    have hf0 := (hθ₀_meas m).comp_quasiMeasurePreserving
      (measurePreserving_fst (μ := P₀ m) (ν := P₁ m)).quasiMeasurePreserving
    have hf1 := (hθ₁_meas m).comp_quasiMeasurePreserving
      (measurePreserving_snd (μ := P₀ m) (ν := P₁ m)).quasiMeasurePreserving
    exact (measurable_const_smul _).comp_aemeasurable
      ((continuous_joinParams_uncurry.measurable.comp_aemeasurable (hf0.prodMk hf1)).sub_const _)
  rw [tendstoInDistribution_multivariateGaussian_iff hS hjm hW]; intro u; rw [inner_zero_left]
  let Y₀ (m : ℕ) (ω₀ : Ω₀ m) := ⟪√(n m : ℝ) • (θHat₀ m ω₀ - θStar₀), projGroup0 u⟫
  let Y₁ (m : ℕ) (ω₁ : Ω₁ m) := ⟪√(n m : ℝ) • (θHat₁ m ω₁ - θStar₁), projGroup1 u⟫
  have hY₀ := tendstoInDistribution_rescaled_proj hn hη₀ hrat₀ hI₀ hθ₀_meas hAN₀ hZ₀
    (u := projGroup0 u)
  have hY₁ := tendstoInDistribution_rescaled_proj hn hη₁ hrat₁ hI₁ hθ₁_meas hAN₁ hZ₁
    (u := projGroup1 u)
  refine TendstoInDistribution.of_tendsto_charFun
    (fun m ↦ (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hjm m))
    aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id]
  have hcf (m : ℕ) : charFun (((P₀ m).prod (P₁ m)).map (fun ω ↦ ⟪√(n m : ℝ) •
      (joinParams (θHat₀ m ω.1) (θHat₁ m ω.2) - joinParams θStar₀ θStar₁), u⟫)) t =
      charFun ((P₀ m).map (Y₀ m)) t * charFun ((P₁ m).map (Y₁ m)) t := by
    have hsum : (fun ω : Ω₀ m × Ω₁ m ↦ ⟪√(n m : ℝ) •
        (joinParams (θHat₀ m ω.1) (θHat₁ m ω.2) - joinParams θStar₀ θStar₁), u⟫) =
        fun ω ↦ (Y₀ m ∘ Prod.fst) ω + (Y₁ m ∘ Prod.snd) ω := by
      ext ω; conv_lhs => rw [← joinParams_proj u, ← joinParams_sub, ← joinParams_smul,
        inner_joinParams]
      rfl
    rw [hsum]; have hf0 := hY₀.forall_aemeasurable m; have hf1 := hY₁.forall_aemeasurable m
    have hmp0 := measurePreserving_fst (μ := P₀ m) (ν := P₁ m)
    have hmp1 := measurePreserving_snd (μ := P₀ m) (ν := P₁ m)
    have hmul := congrFun ((indepFun_prod₀ (μ := P₀ m) (ν := P₁ m) hf0
      hf1).charFun_map_fun_add_eq_mul (hf0.comp_quasiMeasurePreserving hmp0.quasiMeasurePreserving)
      (hf1.comp_quasiMeasurePreserving hmp1.quasiMeasurePreserving)) t
    have hm0 : ((P₀ m).prod (P₁ m)).map (Y₀ m ∘ Prod.fst) = (P₀ m).map (Y₀ m) := by
      have hf0' : AEMeasurable (Y₀ m) (((P₀ m).prod (P₁ m)).map Prod.fst) := by rwa [hmp0.map_eq]
      rw [← AEMeasurable.map_map_of_aemeasurable hf0' measurable_fst.aemeasurable, hmp0.map_eq]
    have hm1 : ((P₀ m).prod (P₁ m)).map (Y₁ m ∘ Prod.snd) = (P₁ m).map (Y₁ m) := by
      have hf1' : AEMeasurable (Y₁ m) (((P₀ m).prod (P₁ m)).map Prod.snd) := by rwa [hmp1.map_eq]
      rw [← AEMeasurable.map_map_of_aemeasurable hf1' measurable_snd.aemeasurable, hmp1.map_eq]
    dsimp only [Y₀, Y₁] at hm0 hm1 ⊢; rwa [Pi.mul_apply, hm0, hm1] at hmul
  let w₀ := NNReal.mk ((projGroup0 u).ofLp ⬝ᵥ I₀⁻¹.mulVec (projGroup0 u).ofLp)
    (hI₀.inv.posSemidef.dotProduct_mulVec_nonneg _)
  let w₁ := NNReal.mk ((projGroup1 u).ofLp ⬝ᵥ I₁⁻¹.mulVec (projGroup1 u).ofLp)
    (hI₁.inv.posSemidef.dotProduct_mulVec_nonneg _)
  let wS := NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) (hS.dotProduct_mulVec_nonneg u.ofLp)
  have htarget : charFun ((gaussianReal 0 w₀).map (fun x : ℝ ↦ √(η₀⁻¹) * x)) t *
      charFun ((gaussianReal 0 w₁).map (fun x : ℝ ↦ √(η₁⁻¹) * x)) t =
      charFun (gaussianReal 0 wS) t := by
    rw [charFun_map_mul, charFun_map_mul, charFun_gaussianReal, charFun_gaussianReal,
      charFun_gaussianReal, ← Complex.exp_add]; congr 1
    have hC : (wS : ℂ) = (√(η₀⁻¹) : ℂ) ^ 2 * (w₀ : ℂ) + (√(η₁⁻¹) : ℂ) ^ 2 * (w₁ : ℂ) := by
      exact_mod_cast (by
        rw [Real.sq_sqrt (inv_nonneg.mpr hη₀.le), Real.sq_sqrt (inv_nonneg.mpr hη₁.le)]
        exact dotProduct_mulVec_separateGroupCovMatrix η₀ η₁ I₀ I₁ u)
    push_cast; linear_combination (-(t : ℂ) ^ 2 / 2) * hC.symm
  change Tendsto _ atTop (𝓝 (charFun (gaussianReal 0 wS) t)); rw [← htarget]
  exact ((hY₀.tendsto_charFun t).mul (hY₁.tendsto_charFun t)).congr fun m ↦ (hcf m).symm
/-- **Joint consistency in probability on `(P₀ m).prod (P₁ m)`**. -/
theorem tendsto_measureReal_joinParams_separateGroup {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ ((P₀ m).prod (P₁ m)).real
      {ω | ε ≤ ‖joinParams (θHat₀ m ω.1) (θHat₁ m ω.2) - joinParams θStar₀ θStar₁‖}) atTop (𝓝 0) :=
  tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
    (tendstoInDistribution_joinParams_separateGroup hn hη₀ hη₁ hI₀ hI₁ hrat₀ hrat₁ hθ₀_meas hθ₁_meas
      hAN₀ hZ₀ hAN₁ hZ₁
      (HasLaw.id (μ := multivariateGaussian 0 (separateGroupCovMatrix η₀ η₁ I₀ I₁)))) hε
end JointProductParams
/-- **End-to-end joint asymptotic normality of separate-group finite-sample MLEs** under
`IsRegularParametricModel` on each biomarker group and `n_k m / (n₀ m + n₁ m) → η_k ∈ Ioo 0 1`. -/
theorem tendstoInDistribution_separate_mle_joinParams {Θ₀ K₀ : Set (EuclideanSpace ℝ ι₀)}
    {f₀ : ℝ → EuclideanSpace ℝ ι₀ → ℝ} {score₀ : ℝ → EuclideanSpace ℝ ι₀ → EuclideanSpace ℝ ι₀}
    {hess₀ : ℝ → EuclideanSpace ℝ ι₀ → Matrix ι₀ ι₀ ℝ} {θStar₀ : EuclideanSpace ℝ ι₀}
    {I₀ : Matrix ι₀ ι₀ ℝ} {Θ₁ K₁ : Set (EuclideanSpace ℝ ι₁)} {f₁ : ℝ → EuclideanSpace ℝ ι₁ → ℝ}
    {score₁ : ℝ → EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₁}
    {hess₁ : ℝ → EuclideanSpace ℝ ι₁ → Matrix ι₁ ι₁ ℝ} {θStar₁ : EuclideanSpace ℝ ι₁}
    {I₁ : Matrix ι₁ ι₁ ℝ} {n₀ n₁ : ℕ → ℕ} {η₀ η₁ : ℝ} {Ω'' : Type*} [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {W : Ω'' → EuclideanSpace ℝ (ι₀ ⊕ ι₁)}
    {θHat₀ : (m : ℕ) → (Fin (n₀ m) → ℝ) → EuclideanSpace ℝ ι₀}
    {θHat₁ : (m : ℕ) → (Fin (n₁ m) → ℝ) → EuclideanSpace ℝ ι₁}
    (hReg₀ : IsRegularParametricModel Θ₀ K₀ f₀ score₀ hess₀ θStar₀ I₀)
    (hReg₁ : IsRegularParametricModel Θ₁ K₁ f₁ score₁ hess₁ θStar₁ I₁)
    (hn : Tendsto (fun m ↦ n₀ m + n₁ m) atTop atTop) (hη₀ : η₀ ∈ Ioo 0 1) (hη₁ : η₁ ∈ Ioo 0 1)
    (hrat₀ : Tendsto (fun m ↦ (n₀ m : ℝ) / ((n₀ m + n₁ m : ℕ) : ℝ)) atTop (𝓝 η₀))
    (hrat₁ : Tendsto (fun m ↦ (n₁ m : ℝ) / ((n₀ m + n₁ m : ℕ) : ℝ)) atTop (𝓝 η₁))
    (hθ₀_m : ∀ m, AEMeasurable (θHat₀ m) (Measure.pi fun _ : Fin (n₀ m) ↦ densityMeasure f₀ θStar₀))
    (hθ₁_m : ∀ m, AEMeasurable (θHat₁ m) (Measure.pi fun _ : Fin (n₁ m) ↦ densityMeasure f₁ θStar₁))
    (hmax₀ : ∀ m (x₀ : Fin (n₀ m) → ℝ), 1 ≤ n₀ m → IsEmpiricalMaximizerOn K₀
      (fun θ₀ ↦ (n₀ m : ℝ)⁻¹ * ∑ i : Fin (n₀ m), Real.log (f₀ (x₀ i) θ₀)) (θHat₀ m x₀))
    (hmax₁ : ∀ m (x₁ : Fin (n₁ m) → ℝ), 1 ≤ n₁ m → IsEmpiricalMaximizerOn K₁
      (fun θ₁ ↦ (n₁ m : ℝ)⁻¹ * ∑ j : Fin (n₁ m), Real.log (f₁ (x₁ j) θ₁)) (θHat₁ m x₁))
    (hW : HasLaw W (multivariateGaussian 0 (separateGroupCovMatrix η₀ η₁ I₀ I₁)) P'') :
    have := hReg₀.isProbabilityMeasure; have := hReg₁.isProbabilityMeasure
    TendstoInDistribution (fun m (ω : (Fin (n₀ m) → ℝ) × (Fin (n₁ m) → ℝ)) ↦
        √((n₀ m + n₁ m : ℕ) : ℝ) •
          (joinParams (θHat₀ m ω.1) (θHat₁ m ω.2) - joinParams θStar₀ θStar₁))
      atTop W (fun m ↦ (Measure.pi fun _ : Fin (n₀ m) ↦ densityMeasure f₀ θStar₀).prod
        (Measure.pi fun _ : Fin (n₁ m) ↦ densityMeasure f₁ θStar₁)) P'' := by
  have := hReg₀.isProbabilityMeasure; have := hReg₁.isProbabilityMeasure
  have hI₀ : I₀.PosDef := hReg₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hI₁ : I₁.PosDef := hReg₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := hI₀.inv.posSemidef; have := hI₁.inv.posSemidef
  exact tendstoInDistribution_joinParams_separateGroup hn hη₀.1 hη₁.1 hI₀ hI₁ hrat₀ hrat₁ hθ₀_m
    hθ₁_m (tendstoInDistribution_mle_pi hReg₀ (tendsto_nat_atTop_of_ratio_pos hn hη₀.1 hrat₀)
      hθ₀_m hmax₀ (HasLaw.id (μ := multivariateGaussian 0 I₀⁻¹))) HasLaw.id
    (tendstoInDistribution_mle_pi hReg₁ (tendsto_nat_atTop_of_ratio_pos hn hη₁.1 hrat₁) hθ₁_m
      hmax₁ (HasLaw.id (μ := multivariateGaussian 0 I₁⁻¹))) HasLaw.id hW
end SeparateGroupRescaling
end Papers.arxiv_2605_07829
