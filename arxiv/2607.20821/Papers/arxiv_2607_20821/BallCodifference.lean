module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Ball-Codifference Screening for Heavy-Tailed Predictors

Lean 4 formalization of the population and empirical Ball-codifference measures, normalized
Ball-codifference correlations, and the sure independence screening active set from Mohsen
Rezapour and Vahed Maroufy, "Ball-Codifference Screening for Heavy-Tailed Predictors"
(`arXiv:2607.20821v1`), under `namespace Papers.arxiv_2607_20821`.

## Main declarations

* `Papers.arxiv_2607_20821.closedMetricBall`, `Papers.arxiv_2607_20821.prodMetricBall`,
  `Papers.arxiv_2607_20821.ballDiscrepancy`,
  `Papers.arxiv_2607_20821.measurable_prodMetricBall_indicator`,
  `Papers.arxiv_2607_20821.abs_ballDiscrepancy_le_one`,
  `Papers.arxiv_2607_20821.ballDiscrepancy_prod_eq_zero`.
* `Papers.arxiv_2607_20821.localCodiffWeight`, `Papers.arxiv_2607_20821.ballCodiffSq`,
  `Papers.arxiv_2607_20821.ballCodiffAbsSq`, `Papers.arxiv_2607_20821.ballCodiffCorSq`,
  `Papers.arxiv_2607_20821.ballCodiffAbsCorSq`, `Papers.arxiv_2607_20821.twoPointBallMeasure`,
  `Papers.arxiv_2607_20821.ballCodiffSq_twoPoint_pos`,
  `Papers.arxiv_2607_20821.ballCodiffSq_twoPoint_neg`.
* `Papers.arxiv_2607_20821.deltaX`, `Papers.arxiv_2607_20821.deltaY`,
  `Papers.arxiv_2607_20821.deltaXY`, `Papers.arxiv_2607_20821.empDeltaX`,
  `Papers.arxiv_2607_20821.empDeltaY`, `Papers.arxiv_2607_20821.empDeltaXY`,
  `Papers.arxiv_2607_20821.empCountXY`, `Papers.arxiv_2607_20821.empLocalCodiff`,
  `Papers.arxiv_2607_20821.empBallCodiffSq`, `Papers.arxiv_2607_20821.empBallCodiffAbsSq`,
  `Papers.arxiv_2607_20821.empBallCovSq`, `Papers.arxiv_2607_20821.empBallCodiffCorSq`,
  `Papers.arxiv_2607_20821.empBallCodiffAbsCorSq`, `Papers.arxiv_2607_20821.empMeasureXY`.
* `Papers.arxiv_2607_20821.activePredictors`,
  `Papers.arxiv_2607_20821.mem_activePredictors_iff_not_ae_eq_const`,
  `Papers.arxiv_2607_20821.not_mem_activePredictors_iff_indepFun`,
  `Papers.arxiv_2607_20821.ballCodiffSq_eq_zero_of_not_mem_activePredictors`,
  `Papers.arxiv_2607_20821.ballCodiffAbsSq_eq_zero_of_not_mem_activePredictors`,
  `Papers.arxiv_2607_20821.ballCodiffCorSq_eq_zero_of_not_mem_activePredictors`,
  `Papers.arxiv_2607_20821.ballCodiffAbsCorSq_eq_zero_of_not_mem_activePredictors`.

## Source correspondence

* Section `\label{sec:bcodif}` (`\eqref{eq:local_codiff}`, `\eqref{eq:bcodif_population}`,
  `\eqref{eq:local_codiff_empirical}`, `\eqref{eq:bcodif_empirical}`, `\eqref{eq:bcodifcor}`) and
  Appendix `\label{app:proof_clt}` (`\widehat{\BCodif}_s^2(X,Y) = \Phi(F_n)`).
* Subsection `\label{sec:sis}` (`\eqref{eq:active_set}`): `activePredictors` and independence.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_20821

/-! ### Metric balls and ball discrepancy -/

section MetricBalls
variable {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [PseudoMetricSpace 𝓨]

/-- The closed metric ball `B_X(x₁, x₂) = {x ∈ 𝓧 | dist x x₁ ≤ dist x₂ x₁}`. -/
def closedMetricBall (x₁ x₂ : 𝓧) : Set 𝓧 := Metric.closedBall x₁ (dist x₂ x₁)

theorem closedMetricBall_def (x₁ x₂ : 𝓧) :
    closedMetricBall x₁ x₂ = Metric.closedBall x₁ (dist x₂ x₁) := rfl

@[simp] theorem mem_closedMetricBall {x x₁ x₂ : 𝓧} :
    x ∈ closedMetricBall x₁ x₂ ↔ dist x x₁ ≤ dist x₂ x₁ := Metric.mem_closedBall

/-- Every point `x₁` belongs to `closedMetricBall x₁ x₂`. -/
theorem left_mem_closedMetricBall (x₁ x₂ : 𝓧) : x₁ ∈ closedMetricBall x₁ x₂ := by
  simp [closedMetricBall_def]

/-- The boundary witness `x₂` belongs to `closedMetricBall x₁ x₂`. -/
theorem right_mem_closedMetricBall (x₁ x₂ : 𝓧) : x₂ ∈ closedMetricBall x₁ x₂ := by
  simp [closedMetricBall_def]

/-- Closed metric balls are measurable when open sets are measurable. -/
theorem measurableSet_closedMetricBall [MeasurableSpace 𝓧] [OpensMeasurableSpace 𝓧]
    (x₁ x₂ : 𝓧) : MeasurableSet (closedMetricBall x₁ x₂) := measurableSet_closedBall

/-- The product of closed metric balls `A₁₂ = B_X(w₁.1, w₂.1) ×ˢ B_Y(w₁.2, w₂.2)`. -/
def prodMetricBall (w₁ w₂ : 𝓧 × 𝓨) : Set (𝓧 × 𝓨) :=
  closedMetricBall w₁.1 w₂.1 ×ˢ closedMetricBall w₁.2 w₂.2

theorem prodMetricBall_def (w₁ w₂ : 𝓧 × 𝓨) :
    prodMetricBall w₁ w₂ = closedMetricBall w₁.1 w₂.1 ×ˢ closedMetricBall w₁.2 w₂.2 := rfl

@[simp] theorem mem_prodMetricBall {w w₁ w₂ : 𝓧 × 𝓨} :
    w ∈ prodMetricBall w₁ w₂ ↔
      w.1 ∈ closedMetricBall w₁.1 w₂.1 ∧ w.2 ∈ closedMetricBall w₁.2 w₂.2 := mem_prod

/-- The first endpoint `w₁` lies in `prodMetricBall w₁ w₂`. -/
theorem fst_mem_prodMetricBall (w₁ w₂ : 𝓧 × 𝓨) : w₁ ∈ prodMetricBall w₁ w₂ :=
  ⟨left_mem_closedMetricBall _ _, left_mem_closedMetricBall _ _⟩

/-- The second endpoint `w₂` lies in `prodMetricBall w₁ w₂`. -/
theorem snd_mem_prodMetricBall (w₁ w₂ : 𝓧 × 𝓨) : w₂ ∈ prodMetricBall w₁ w₂ :=
  ⟨right_mem_closedMetricBall _ _, right_mem_closedMetricBall _ _⟩

/-- Product metric balls are measurable in the product σ-algebra. -/
theorem measurableSet_prodMetricBall [MeasurableSpace 𝓧] [OpensMeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [OpensMeasurableSpace 𝓨] (w₁ w₂ : 𝓧 × 𝓨) :
    MeasurableSet (prodMetricBall w₁ w₂) :=
  (measurableSet_closedMetricBall w₁.1 w₂.1).prod (measurableSet_closedMetricBall w₁.2 w₂.2)

/-- Joint measurability of the product-ball indicator as a function of `(w₁, (w₂, w))`. -/
theorem measurable_prodMetricBall_indicator
    [MeasurableSpace 𝓧] [BorelSpace 𝓧] [SecondCountableTopology 𝓧]
    [MeasurableSpace 𝓨] [BorelSpace 𝓨] [SecondCountableTopology 𝓨] :
    Measurable (fun p : (𝓧 × 𝓨) × (𝓧 × 𝓨) × (𝓧 × 𝓨) ↦
      (prodMetricBall p.1 p.2.1).indicator (fun _ ↦ (1 : ℝ)) p.2.2) := by
  let S : Set ((𝓧 × 𝓨) × (𝓧 × 𝓨) × (𝓧 × 𝓨)) :=
    {p | dist p.2.2.1 p.1.1 ≤ dist p.2.1.1 p.1.1 ∧ dist p.2.2.2 p.1.2 ≤ dist p.2.1.2 p.1.2}
  have c22 : Continuous fun p : (𝓧 × 𝓨) × (𝓧 × 𝓨) × (𝓧 × 𝓨) ↦ p.2.2 :=
    continuous_snd.comp continuous_snd
  have c21 : Continuous fun p : (𝓧 × 𝓨) × (𝓧 × 𝓨) × (𝓧 × 𝓨) ↦ p.2.1 :=
    continuous_fst.comp continuous_snd
  have hS : MeasurableSet S := (measurableSet_le
      ((continuous_fst.comp c22).dist (continuous_fst.comp continuous_fst)).measurable
      ((continuous_fst.comp c21).dist (continuous_fst.comp continuous_fst)).measurable).inter
    (measurableSet_le
      ((continuous_snd.comp c22).dist (continuous_snd.comp continuous_fst)).measurable
      ((continuous_snd.comp c21).dist (continuous_snd.comp continuous_fst)).measurable)
  have heq : (fun p : (𝓧 × 𝓨) × (𝓧 × 𝓨) × (𝓧 × 𝓨) ↦
      (prodMetricBall p.1 p.2.1).indicator (fun _ ↦ (1 : ℝ)) p.2.2) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    funext p; classical
    by_cases hp : p ∈ S
    · have hp' : p.2.2 ∈ prodMetricBall p.1 p.2.1 := by simpa [S, mem_prodMetricBall] using hp
      simp [hp, hp']
    · have hp' : p.2.2 ∉ prodMetricBall p.1 p.2.1 := by simpa [S, mem_prodMetricBall] using hp
      simp [hp, hp']
  rw [heq]; exact measurable_const.indicator hS
end MetricBalls

section Discrepancy
variable {𝓧 𝓨 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧] [MetricSpace 𝓨] [MeasurableSpace 𝓨]

/-- The ball discrepancy `D₁₂ = θ(A₁₂) - θ₁(B_X(x₁, x₂)) θ₂(B_Y(y₁, y₂))`. -/
def ballDiscrepancy (θ : Measure (𝓧 × 𝓨)) (w₁ w₂ : 𝓧 × 𝓨) : ℝ :=
  θ.real (prodMetricBall w₁ w₂) -
    θ.fst.real (closedMetricBall w₁.1 w₂.1) * θ.snd.real (closedMetricBall w₁.2 w₂.2)

theorem ballDiscrepancy_def (θ : Measure (𝓧 × 𝓨)) (w₁ w₂ : 𝓧 × 𝓨) :
    ballDiscrepancy θ w₁ w₂ =
      θ.real (prodMetricBall w₁ w₂) -
        θ.fst.real (closedMetricBall w₁.1 w₂.1) * θ.snd.real (closedMetricBall w₁.2 w₂.2) := rfl

/-- For any probability measure `θ`, the ball discrepancy has absolute value at most `1`. -/
theorem abs_ballDiscrepancy_le_one (θ : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure θ]
    (w₁ w₂ : 𝓧 × 𝓨) : |ballDiscrepancy θ w₁ w₂| ≤ 1 := by
  rw [ballDiscrepancy_def]
  have ha0 : 0 ≤ θ.real (prodMetricBall w₁ w₂) := measureReal_nonneg
  have ha1 : θ.real (prodMetricBall w₁ w₂) ≤ 1 := measureReal_le_one
  have hb0 : 0 ≤ θ.fst.real (closedMetricBall w₁.1 w₂.1) := measureReal_nonneg
  have hb1 : θ.fst.real (closedMetricBall w₁.1 w₂.1) ≤ 1 := measureReal_le_one
  have hc0 : 0 ≤ θ.snd.real (closedMetricBall w₁.2 w₂.2) := measureReal_nonneg
  have hc1 : θ.snd.real (closedMetricBall w₁.2 w₂.2) ≤ 1 := measureReal_le_one
  have hbc0 : 0 ≤ θ.fst.real (closedMetricBall w₁.1 w₂.1) *
      θ.snd.real (closedMetricBall w₁.2 w₂.2) := mul_nonneg hb0 hc0
  have hbc1 : θ.fst.real (closedMetricBall w₁.1 w₂.1) *
      θ.snd.real (closedMetricBall w₁.2 w₂.2) ≤ 1 := by nlinarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- For a product probability measure `μ.prod ν`, the ball discrepancy vanishes everywhere. -/
theorem ballDiscrepancy_prod_eq_zero (μ : Measure 𝓧) (ν : Measure 𝓨)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (w₁ w₂ : 𝓧 × 𝓨) :
    ballDiscrepancy (μ.prod ν) w₁ w₂ = 0 := by
  rw [ballDiscrepancy_def, prodMetricBall_def, Measure.fst_prod, Measure.snd_prod,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  simp [measureReal_def]
end Discrepancy

/-! ### Local codifference weight and population Ball-codifference -/

section Population

/-- The local codifference weight `κ₁₂` on `prodMetricBall w₁ w₂` (`0` on null balls). -/
def localCodiffWeight (θ : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) : ℝ :=
  if θ.real (prodMetricBall w₁ w₂) = 0 then 0
  else (∫ w in prodMetricBall w₁ w₂, Real.cos (w.1 - w.2) ∂θ) /
      θ.real (prodMetricBall w₁ w₂) -
    ((∫ w in prodMetricBall w₁ w₂, Real.cos w.1 ∂θ) / θ.real (prodMetricBall w₁ w₂)) *
      ((∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂θ) / θ.real (prodMetricBall w₁ w₂))

theorem localCodiffWeight_def (θ : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    localCodiffWeight θ w₁ w₂ =
      if θ.real (prodMetricBall w₁ w₂) = 0 then 0
      else (∫ w in prodMetricBall w₁ w₂, Real.cos (w.1 - w.2) ∂θ) /
          θ.real (prodMetricBall w₁ w₂) -
        ((∫ w in prodMetricBall w₁ w₂, Real.cos w.1 ∂θ) / θ.real (prodMetricBall w₁ w₂)) *
          ((∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂θ) / θ.real (prodMetricBall w₁ w₂)) := rfl

@[simp] theorem localCodiffWeight_of_measureReal_eq_zero {θ : Measure (ℝ × ℝ)} {w₁ w₂ : ℝ × ℝ}
    (h : θ.real (prodMetricBall w₁ w₂) = 0) : localCodiffWeight θ w₁ w₂ = 0 := by
  rw [localCodiffWeight_def, ite_eq_left h]

/-- Expression of `localCodiffWeight` via the conditional probability `θ[|prodMetricBall w₁ w₂]`. -/
theorem localCodiffWeight_eq_cond {θ : Measure (ℝ × ℝ)} {w₁ w₂ : ℝ × ℝ}
    (h0 : θ (prodMetricBall w₁ w₂) ≠ 0) (htop : θ (prodMetricBall w₁ w₂) ≠ ⊤) :
    localCodiffWeight θ w₁ w₂ =
      (∫ w, Real.cos (w.1 - w.2) ∂θ[|prodMetricBall w₁ w₂]) -
        (∫ w, Real.cos w.1 ∂θ[|prodMetricBall w₁ w₂]) *
          (∫ w, Real.cos w.2 ∂θ[|prodMetricBall w₁ w₂]) := by
  have hreal0 : θ.real (prodMetricBall w₁ w₂) ≠ 0 := by
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using And.intro h0 htop
  rw [localCodiffWeight_def, ite_eq_right hreal0]
  have hcond (f : ℝ × ℝ → ℝ) :
      (∫ w in prodMetricBall w₁ w₂, f w ∂θ) / θ.real (prodMetricBall w₁ w₂) =
        ∫ w, f w ∂θ[|prodMetricBall w₁ w₂] := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      smul_eq_mul, inv_mul_eq_div]
  rw [hcond, hcond, hcond]

private lemma abs_setIntegral_cos_div_le_one (θ : Measure (ℝ × ℝ)) (A : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (hf : ∀ w, |f w| ≤ 1) : |(∫ w in A, f w ∂θ) / θ.real A| ≤ 1 := by
  by_cases hA : θ.real A = 0
  · simp [hA]
  have hpos : 0 < θ.real A := measureReal_nonneg.lt_of_ne' hA
  have hfin : θ A < ∞ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop; simp [measureReal_def, htop] at hA
  have hnorm : ‖∫ w in A, f w ∂θ‖ ≤ 1 * θ.real A :=
    norm_setIntegral_le_of_norm_le_const_ae hfin (ae_of_all _ fun w ↦ by
      simpa only [Real.norm_eq_abs] using hf w)
  rw [Real.norm_eq_abs, one_mul] at hnorm; rwa [abs_div, abs_of_pos hpos, div_le_one hpos]

/-- The local codifference weight satisfies `|κ₁₂| ≤ 2` for every measure `θ`. -/
theorem abs_localCodiffWeight_le_two (θ : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    |localCodiffWeight θ w₁ w₂| ≤ 2 := by
  rw [localCodiffWeight_def]; split_ifs
  · norm_num
  · set a := (∫ w in prodMetricBall w₁ w₂, Real.cos (w.1 - w.2) ∂θ) / θ.real (prodMetricBall w₁ w₂)
    set b := (∫ w in prodMetricBall w₁ w₂, Real.cos w.1 ∂θ) / θ.real (prodMetricBall w₁ w₂)
    set c := (∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂θ) / θ.real (prodMetricBall w₁ w₂)
    have ha : |a| ≤ 1 := abs_setIntegral_cos_div_le_one _ _ _ fun _ ↦ Real.abs_cos_le_one _
    have hb : |b| ≤ 1 := abs_setIntegral_cos_div_le_one _ _ _ fun _ ↦ Real.abs_cos_le_one _
    have hc : |c| ≤ 1 := abs_setIntegral_cos_div_le_one _ _ _ fun _ ↦ Real.abs_cos_le_one _
    calc |a - b * c| ≤ |a| + |b * c| := abs_sub _ _
      _ = |a| + |b| * |c| := by rw [abs_mul]
      _ ≤ 2 := by nlinarith [abs_nonneg b, abs_nonneg c]

/-- On a diagonal coupling `μ.map (fun x ↦ (x, x))`, `localCodiffWeight` is nonnegative. -/
theorem localCodiffWeight_self_nonneg (μ : Measure ℝ) (w₁ w₂ : ℝ × ℝ) :
    0 ≤ localCodiffWeight (μ.map (fun x ↦ (x, x))) w₁ w₂ := by
  let diag : ℝ → ℝ × ℝ := fun x ↦ (x, x)
  rw [localCodiffWeight_def]; split_ifs with h0
  · exact le_rfl
  have hA : MeasurableSet (prodMetricBall w₁ w₂) := measurableSet_prodMetricBall w₁ w₂
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  have h1 : ∫ w in prodMetricBall w₁ w₂, Real.cos (w.1 - w.2) ∂(μ.map diag) =
      (μ.map diag).real (prodMetricBall w₁ w₂) := by
    rw [setIntegral_map hA (by fun_prop) hdiag.aemeasurable]
    simp [diag, measureReal_def, Measure.map_apply hdiag hA]
  have h2 : ∫ w in prodMetricBall w₁ w₂, Real.cos w.1 ∂(μ.map diag) =
      ∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂(μ.map diag) := by
    rw [setIntegral_map hA (by fun_prop) hdiag.aemeasurable,
      setIntegral_map hA (by fun_prop) hdiag.aemeasurable]
  rw [h1, div_self h0, h2]
  set c := (∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂(μ.map diag)) /
    (μ.map diag).real (prodMetricBall w₁ w₂)
  have hc : |c| ≤ 1 := abs_setIntegral_cos_div_le_one _ _ _ fun _ ↦ Real.abs_cos_le_one _
  have hc2 : c * c ≤ 1 := by nlinarith [abs_le.1 hc]
  linarith

/-- The signed population Ball-codifference `BCodif_s²(θ) = ∫ D₁₂² κ₁₂ ∂(θ × θ)`. -/
def ballCodiffSq (θ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p, (ballDiscrepancy θ p.1 p.2) ^ 2 * localCodiffWeight θ p.1 p.2 ∂(θ.prod θ)

theorem ballCodiffSq_def (θ : Measure (ℝ × ℝ)) :
    ballCodiffSq θ =
      ∫ p, (ballDiscrepancy θ p.1 p.2) ^ 2 * localCodiffWeight θ p.1 p.2 ∂(θ.prod θ) := rfl

/-- The nonnegative absolute-weight population Ball-codifference `∫ D₁₂² |κ₁₂| ∂(θ × θ)`. -/
def ballCodiffAbsSq (θ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p, (ballDiscrepancy θ p.1 p.2) ^ 2 * |localCodiffWeight θ p.1 p.2| ∂(θ.prod θ)

theorem ballCodiffAbsSq_def (θ : Measure (ℝ × ℝ)) :
    ballCodiffAbsSq θ =
      ∫ p, (ballDiscrepancy θ p.1 p.2) ^ 2 * |localCodiffWeight θ p.1 p.2| ∂(θ.prod θ) := rfl

/-- Normalized population signed Ball-codifference correlation `BCodifCor_s²(θ)`. -/
def ballCodiffCorSq (θ : Measure (ℝ × ℝ)) : ℝ :=
  let d := Real.sqrt (ballCodiffSq (θ.fst.map fun x ↦ (x, x)) *
    ballCodiffSq (θ.snd.map fun y ↦ (y, y)))
  if 0 < d then ballCodiffSq θ / d else 0

theorem ballCodiffCorSq_def (θ : Measure (ℝ × ℝ)) :
    ballCodiffCorSq θ =
      let d := Real.sqrt (ballCodiffSq (θ.fst.map fun x ↦ (x, x)) *
        ballCodiffSq (θ.snd.map fun y ↦ (y, y)))
      if 0 < d then ballCodiffSq θ / d else 0 := rfl

/-- Normalized population absolute-weight Ball-codifference correlation `BCodifCor²(θ)`. -/
def ballCodiffAbsCorSq (θ : Measure (ℝ × ℝ)) : ℝ :=
  let d := Real.sqrt (ballCodiffAbsSq (θ.fst.map fun x ↦ (x, x)) *
    ballCodiffAbsSq (θ.snd.map fun y ↦ (y, y)))
  if 0 < d then ballCodiffAbsSq θ / d else 0

theorem ballCodiffAbsCorSq_def (θ : Measure (ℝ × ℝ)) :
    ballCodiffAbsCorSq θ =
      let d := Real.sqrt (ballCodiffAbsSq (θ.fst.map fun x ↦ (x, x)) *
        ballCodiffAbsSq (θ.snd.map fun y ↦ (y, y)))
      if 0 < d then ballCodiffAbsSq θ / d else 0 := rfl

private lemma measurable_setIntegral_prodMetricBall (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ]
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ∫ w in prodMetricBall p.1 p.2, f w ∂θ := by
  have hproj : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ (q.1.1, (q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hind : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦
      (prodMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 :=
    (measurable_prodMetricBall_indicator (𝓧 := ℝ) (𝓨 := ℝ)).comp hproj
  have hsm : StronglyMeasurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ∫ w, (prodMetricBall p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) w * f w ∂θ :=
    (hind.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ∫ w in prodMetricBall p.1 p.2, f w ∂θ) =
      fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ∫ w, (prodMetricBall p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) w * f w ∂θ := by
    funext p; rw [← integral_indicator (measurableSet_prodMetricBall p.1 p.2)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    classical
    by_cases hw : w ∈ prodMetricBall p.1 p.2 <;> simp [hw]
  rw [heq]; exact hsm.measurable

/-- Borel measurability of `p ↦ θ.real (prodMetricBall p.1 p.2)` for any finite measure `θ`. -/
theorem measurable_measureReal_prodMetricBall (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ] :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ θ.real (prodMetricBall p.1 p.2) := by
  have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ θ.real (prodMetricBall p.1 p.2)) =
      fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ∫ w in prodMetricBall p.1 p.2, (1 : ℝ) ∂θ := by funext p; simp
  rw [heq]; exact measurable_setIntegral_prodMetricBall θ measurable_const

private lemma measurable_measureReal_closedMetricBall (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable fun p : ℝ × ℝ ↦ μ.real (closedMetricBall p.1 p.2) := by
  let S : Set ((ℝ × ℝ) × ℝ) := {q | dist q.2 q.1.1 ≤ dist q.1.2 q.1.1}
  have hS : MeasurableSet S := measurableSet_le
    (continuous_dist.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).measurable
    (continuous_dist.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_fst))).measurable
  have heq : (fun p : ℝ × ℝ ↦ μ.real (closedMetricBall p.1 p.2)) =
      fun p : ℝ × ℝ ↦ ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) (p, x) ∂μ := by
    funext p
    have hset : (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) (p, x)) =
        (closedMetricBall p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) := by
      funext x; classical
      by_cases hx : (p, x) ∈ S
      · have hx' : x ∈ closedMetricBall p.1 p.2 := by simpa [S, mem_closedMetricBall] using hx
        simp [hx, hx']
      · have hx' : x ∉ closedMetricBall p.1 p.2 := by simpa [S, mem_closedMetricBall] using hx
        simp [hx, hx']
    rw [hset, integral_indicator (measurableSet_closedMetricBall p.1 p.2)]; simp
  rw [heq]; exact (measurable_const.indicator hS).stronglyMeasurable.integral_prod_right'.measurable

/-- Borel measurability of `p ↦ ballDiscrepancy θ p.1 p.2` for any finite measure `θ`. -/
theorem measurable_ballDiscrepancy (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ] :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ballDiscrepancy θ p.1 p.2 := by
  simp_rw [ballDiscrepancy_def]
  have h0 := measurable_measureReal_prodMetricBall θ
  have h1 := (measurable_measureReal_closedMetricBall θ.fst).comp
    (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1, p.2.1)) (by fun_prop)
  have h2 := (measurable_measureReal_closedMetricBall θ.snd).comp
    (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.2, p.2.2)) (by fun_prop)
  exact h0.sub (h1.mul h2)

/-- Borel measurability of `p ↦ localCodiffWeight θ p.1 p.2` for any finite measure `θ`. -/
theorem measurable_localCodiffWeight (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ] :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ localCodiffWeight θ p.1 p.2 := by
  simp_rw [localCodiffWeight_def]
  have hp := measurable_measureReal_prodMetricBall θ
  have h1 := measurable_setIntegral_prodMetricBall θ
    (Real.continuous_cos.comp (continuous_fst.sub continuous_snd)).measurable
  have h2 := measurable_setIntegral_prodMetricBall θ
    (Real.continuous_cos.comp continuous_fst).measurable
  have h3 := measurable_setIntegral_prodMetricBall θ
    (Real.continuous_cos.comp continuous_snd).measurable
  exact Measurable.ite (measurableSet_eq_fun hp measurable_const) measurable_const
    ((h1.div hp).sub ((h2.div hp).mul (h3.div hp)))

private lemma norm_ballCodiff_integrand_le_two (θ : Measure (ℝ × ℝ)) [IsProbabilityMeasure θ]
    (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    ‖(ballDiscrepancy θ p.1 p.2) ^ 2 * localCodiffWeight θ p.1 p.2‖ ≤ 2 := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hd : |ballDiscrepancy θ p.1 p.2| ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_ballDiscrepancy_le_one θ p.1 p.2) 2
  have hk := abs_localCodiffWeight_le_two θ p.1 p.2
  nlinarith [sq_nonneg |ballDiscrepancy θ p.1 p.2|, abs_nonneg (localCodiffWeight θ p.1 p.2)]

/-- For any probability measure `θ` on `ℝ × ℝ`, `|ballCodiffSq θ| ≤ 2`. -/
theorem abs_ballCodiffSq_le_two (θ : Measure (ℝ × ℝ)) [IsProbabilityMeasure θ] :
    |ballCodiffSq θ| ≤ 2 := by
  rw [ballCodiffSq_def]
  have hnorm := norm_integral_le_of_norm_le_const (μ := θ.prod θ)
    (ae_of_all _ (norm_ballCodiff_integrand_le_two θ))
  simpa [Real.norm_eq_abs] using hnorm

/-- The absolute-weight population Ball-codifference is always nonnegative. -/
theorem ballCodiffAbsSq_nonneg (θ : Measure (ℝ × ℝ)) : 0 ≤ ballCodiffAbsSq θ := by
  rw [ballCodiffAbsSq_def]; exact integral_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)

/-- For any probability measure `θ` on `ℝ × ℝ`, `ballCodiffAbsSq θ ≤ 2`. -/
theorem ballCodiffAbsSq_le_two (θ : Measure (ℝ × ℝ)) [IsProbabilityMeasure θ] :
    ballCodiffAbsSq θ ≤ 2 := by
  rw [ballCodiffAbsSq_def]
  have hbound : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      ‖(ballDiscrepancy θ p.1 p.2) ^ 2 * |localCodiffWeight θ p.1 p.2|‖ ≤ 2 :=
    fun p ↦ by simpa [abs_mul, abs_abs] using norm_ballCodiff_integrand_le_two θ p
  have hnorm : ‖∫ p, (ballDiscrepancy θ p.1 p.2) ^ 2 * |localCodiffWeight θ p.1 p.2|
      ∂(θ.prod θ)‖ ≤ 2 := by
    simpa using norm_integral_le_of_norm_le_const (μ := θ.prod θ) (ae_of_all _ hbound)
  exact (le_abs_self _).trans hnorm

/-- The normalized population absolute-weight Ball-codifference correlation is nonnegative. -/
theorem ballCodiffAbsCorSq_nonneg (θ : Measure (ℝ × ℝ)) : 0 ≤ ballCodiffAbsCorSq θ := by
  rw [ballCodiffAbsCorSq_def]; dsimp only
  split_ifs with h
  · exact div_nonneg (ballCodiffAbsSq_nonneg θ) h.le
  · exact le_rfl

/-- For any product probability measure `μ.prod ν` on `ℝ × ℝ`, `ballCodiffSq (μ.prod ν) = 0`. -/
theorem ballCodiffSq_prod_eq_zero (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : ballCodiffSq (μ.prod ν) = 0 := by
  rw [ballCodiffSq_def]
  exact integral_eq_zero_of_ae (ae_of_all _ fun p ↦ by simp [ballDiscrepancy_prod_eq_zero])

/-- For any product probability measure `μ.prod ν` on `ℝ × ℝ`, `ballCodiffAbsSq (μ.prod ν) = 0`. -/
theorem ballCodiffAbsSq_prod_eq_zero (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : ballCodiffAbsSq (μ.prod ν) = 0 := by
  rw [ballCodiffAbsSq_def]
  exact integral_eq_zero_of_ae (ae_of_all _ fun p ↦ by simp [ballDiscrepancy_prod_eq_zero])

/-- For any product probability measure `μ.prod ν` on `ℝ × ℝ`, `ballCodiffCorSq (μ.prod ν) = 0`. -/
theorem ballCodiffCorSq_prod_eq_zero (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : ballCodiffCorSq (μ.prod ν) = 0 := by
  rw [ballCodiffCorSq_def]; dsimp only; rw [ballCodiffSq_prod_eq_zero]; split_ifs <;> simp

/-- For any product probability measure `μ.prod ν`, `ballCodiffAbsCorSq (μ.prod ν) = 0`. -/
theorem ballCodiffAbsCorSq_prod_eq_zero (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : ballCodiffAbsCorSq (μ.prod ν) = 0 := by
  rw [ballCodiffAbsCorSq_def]; dsimp only; rw [ballCodiffAbsSq_prod_eq_zero]; split_ifs <;> simp

/-- On a diagonal self-coupling `μ.map (fun x ↦ (x, x))`, `ballCodiffSq` is nonnegative. -/
theorem ballCodiffSq_self_nonneg (μ : Measure ℝ) :
    0 ≤ ballCodiffSq (μ.map (fun x ↦ (x, x))) := by
  rw [ballCodiffSq_def]
  exact integral_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (localCodiffWeight_self_nonneg μ p.1 p.2)

/-! #### Two-point dependent sign witnesses -/

/-- Equal-weight two-point discrete probability measure `½ δ_a + ½ δ_b` on `ℝ × ℝ`. -/
def twoPointBallMeasure (a b : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b

theorem twoPointBallMeasure_def (a b : ℝ × ℝ) :
    twoPointBallMeasure a b = (1 / 2 : ℝ≥0∞) • Measure.dirac a +
      (1 / 2 : ℝ≥0∞) • Measure.dirac b := rfl

instance isProbabilityMeasure_twoPointBallMeasure (a b : ℝ × ℝ) :
    IsProbabilityMeasure (twoPointBallMeasure a b) := by
  refine ⟨?_⟩
  simp only [twoPointBallMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma halfDirac_real_apply {α : Type*} [MeasurableSpace α] (a b : α) {s : Set α}
    (hs : MeasurableSet s) :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b).real s =
      s.indicator (fun _ ↦ (1 / 2 : ℝ)) a + s.indicator (fun _ ↦ (1 / 2 : ℝ)) b := by
  classical
  have hfin (x : α) : s.indicator (1 : α → ℝ≥0∞) x ≠ ∞ := by by_cases hx : x ∈ s <;> simp [hx]
  rw [measureReal_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' a hs,
    Measure.dirac_apply' b hs, smul_eq_mul, smul_eq_mul, ENNReal.toReal_add
    (ENNReal.mul_ne_top (by norm_num) (hfin a)) (ENNReal.mul_ne_top (by norm_num) (hfin b))]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp [ha, hb]

private lemma setIntegral_twoPointBallMeasure (a b : ℝ × ℝ) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (f : ℝ × ℝ → ℝ) :
    ∫ w in s, f w ∂(twoPointBallMeasure a b) =
      (1 / 2 : ℝ) * s.indicator f a + (1 / 2 : ℝ) * s.indicator f b := by
  rw [← integral_indicator hs, twoPointBallMeasure_def, integral_add_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  · simp
  · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  · exact (integrable_dirac (by simp)).smul_measure (by norm_num)

private lemma integral_prod_twoPointBallMeasure (a b : ℝ × ℝ)
    {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : StronglyMeasurable f) :
    ∫ p, f p ∂((twoPointBallMeasure a b).prod (twoPointBallMeasure a b)) =
      (1 / 4 : ℝ) * (f (a, a) + f (a, b) + f (b, a) + f (b, b)) := by
  let M : ℝ := max (max ‖f (a, a)‖ ‖f (a, b)‖) (max ‖f (b, a)‖ ‖f (b, b)‖)
  have hint : Integrable f ((twoPointBallMeasure a b).prod (twoPointBallMeasure a b)) := by
    refine Integrable.of_bound hf.aestronglyMeasurable M ?_
    have hae : ∀ᵐ x ∂twoPointBallMeasure a b, x = a ∨ x = b := by
      rw [twoPointBallMeasure_def, ae_add_measure_iff]
      exact ⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; simp) _,
        Measure.ae_smul_measure (by rw [ae_dirac_eq]; simp) _⟩
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm.measurable measurable_const)]
    filter_upwards [hae] with x hx; filter_upwards [hae] with y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [M]
  rw [integral_prod _ hint]
  have hinner (x : ℝ × ℝ) :
      ∫ y, f (x, y) ∂twoPointBallMeasure a b = (1 / 2 : ℝ) * f (x, a) + (1 / 2 : ℝ) * f (x, b) := by
    simpa [Set.indicator_univ] using
      setIntegral_twoPointBallMeasure a b MeasurableSet.univ (fun y ↦ f (x, y))
  simp_rw [hinner]
  have houter := setIntegral_twoPointBallMeasure a b MeasurableSet.univ
    (fun x ↦ (1 / 2 : ℝ) * f (x, a) + (1 / 2 : ℝ) * f (x, b))
  simp only [setIntegral_univ, Set.indicator_univ] at houter; rw [houter]; ring

private lemma twoPoint_discrepancy_diag {a b : ℝ × ℝ} (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2) :
    ballDiscrepancy (twoPointBallMeasure a b) a a = 1 / 4 ∧
      localCodiffWeight (twoPointBallMeasure a b) a a =
        Real.cos (a.1 - a.2) - Real.cos a.1 * Real.cos a.2 := by
  have hb1 : b.1 ∉ closedMetricBall a.1 a.1 :=
    fun h ↦ h1 (by simpa [mem_closedMetricBall, dist_comm] using h : a.1 = b.1)
  have hb2 : b.2 ∉ closedMetricBall a.2 a.2 :=
    fun h ↦ h2 (by simpa [mem_closedMetricBall, dist_comm] using h : a.2 = b.2)
  have haa : a ∈ prodMetricBall a a ∧ b ∉ prodMetricBall a a :=
    ⟨fst_mem_prodMetricBall a a, fun h ↦ hb1 (mem_prodMetricBall.1 h).1⟩
  have hfst : (twoPointBallMeasure a b).fst =
      (1 / 2 : ℝ≥0∞) • Measure.dirac a.1 + (1 / 2 : ℝ≥0∞) • Measure.dirac b.1 := by
    rw [Measure.fst, twoPointBallMeasure_def, Measure.map_add, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst] <;> fun_prop
  have hsnd : (twoPointBallMeasure a b).snd =
      (1 / 2 : ℝ≥0∞) • Measure.dirac a.2 + (1 / 2 : ℝ≥0∞) • Measure.dirac b.2 := by
    rw [Measure.snd, twoPointBallMeasure_def, Measure.map_add, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd] <;> fun_prop
  refine ⟨?_, ?_⟩
  · rw [ballDiscrepancy_def, hfst, hsnd, twoPointBallMeasure_def,
      halfDirac_real_apply a b (measurableSet_prodMetricBall a a),
      halfDirac_real_apply a.1 b.1 (measurableSet_closedMetricBall a.1 a.1),
      halfDirac_real_apply a.2 b.2 (measurableSet_closedMetricBall a.2 a.2),
      Set.indicator_of_mem haa.1, Set.indicator_of_notMem haa.2,
      Set.indicator_of_mem (left_mem_closedMetricBall _ _), Set.indicator_of_notMem hb1,
      Set.indicator_of_mem (left_mem_closedMetricBall _ _), Set.indicator_of_notMem hb2]; norm_num
  · rw [localCodiffWeight_def, twoPointBallMeasure_def,
      halfDirac_real_apply a b (measurableSet_prodMetricBall a a), ← twoPointBallMeasure_def,
      setIntegral_twoPointBallMeasure a b (measurableSet_prodMetricBall a a),
      setIntegral_twoPointBallMeasure a b (measurableSet_prodMetricBall a a),
      setIntegral_twoPointBallMeasure a b (measurableSet_prodMetricBall a a)]
    simp only [haa.1, haa.2, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem]
    norm_num

private lemma twoPoint_discrepancy_offdiag (a b : ℝ × ℝ) :
    ballDiscrepancy (twoPointBallMeasure a b) a b = 0 := by
  have hfst : (twoPointBallMeasure a b).fst =
      (1 / 2 : ℝ≥0∞) • Measure.dirac a.1 + (1 / 2 : ℝ≥0∞) • Measure.dirac b.1 := by
    rw [Measure.fst, twoPointBallMeasure_def, Measure.map_add, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst] <;> fun_prop
  have hsnd : (twoPointBallMeasure a b).snd =
      (1 / 2 : ℝ≥0∞) • Measure.dirac a.2 + (1 / 2 : ℝ≥0∞) • Measure.dirac b.2 := by
    rw [Measure.snd, twoPointBallMeasure_def, Measure.map_add, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd] <;> fun_prop
  rw [ballDiscrepancy_def, hfst, hsnd, twoPointBallMeasure_def,
    halfDirac_real_apply a b (measurableSet_prodMetricBall a b),
    halfDirac_real_apply a.1 b.1 (measurableSet_closedMetricBall a.1 b.1),
    halfDirac_real_apply a.2 b.2 (measurableSet_closedMetricBall a.2 b.2),
    Set.indicator_of_mem (fst_mem_prodMetricBall a b),
    Set.indicator_of_mem (snd_mem_prodMetricBall a b),
    Set.indicator_of_mem (left_mem_closedMetricBall _ _),
    Set.indicator_of_mem (right_mem_closedMetricBall _ _),
    Set.indicator_of_mem (left_mem_closedMetricBall _ _),
    Set.indicator_of_mem (right_mem_closedMetricBall _ _)]; norm_num

/-- Exact closed form of `ballCodiffSq (twoPointBallMeasure a b)` when `a.1 ≠ b.1` and
`a.2 ≠ b.2`. -/
theorem ballCodiffSq_twoPointBallMeasure {a b : ℝ × ℝ} (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2) :
    ballCodiffSq (twoPointBallMeasure a b) =
      (1 / 64 : ℝ) * ((Real.cos (a.1 - a.2) - Real.cos a.1 * Real.cos a.2) +
        (Real.cos (b.1 - b.2) - Real.cos b.1 * Real.cos b.2)) := by
  have hsm : StronglyMeasurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (ballDiscrepancy (twoPointBallMeasure a b) p.1 p.2) ^ 2 *
        localCodiffWeight (twoPointBallMeasure a b) p.1 p.2 :=
    (((measurable_ballDiscrepancy _).pow_const 2).mul
      (measurable_localCodiffWeight _)).stronglyMeasurable
  have hcomm : twoPointBallMeasure b a = twoPointBallMeasure a b := add_comm _ _
  obtain ⟨hDaa, hkaa⟩ := twoPoint_discrepancy_diag h1 h2
  obtain ⟨hDbb, hkbb⟩ := twoPoint_discrepancy_diag h1.symm h2.symm
  rw [hcomm] at hDbb hkbb
  have hDab := twoPoint_discrepancy_offdiag a b
  have hDba := twoPoint_discrepancy_offdiag b a
  rw [hcomm] at hDba
  rw [ballCodiffSq_def, integral_prod_twoPointBallMeasure a b hsm]
  simp only [hDaa, hDbb, hDab, hDba, hkaa, hkbb]; ring

/-- Two-point dependent probability measure with strictly positive `ballCodiffSq`. -/
theorem ballCodiffSq_twoPoint_pos :
    0 < ballCodiffSq (twoPointBallMeasure (Real.pi / 2, Real.pi / 2)
      (-(Real.pi / 2), -(Real.pi / 2))) := by
  have hne : Real.pi / 2 ≠ -(Real.pi / 2) := by linarith [Real.pi_pos]
  rw [ballCodiffSq_twoPointBallMeasure hne hne]; norm_num

/-- Two-point dependent probability measure with strictly negative `ballCodiffSq`. -/
theorem ballCodiffSq_twoPoint_neg :
    ballCodiffSq (twoPointBallMeasure (Real.pi / 2, -(Real.pi / 2))
      (-(Real.pi / 2), Real.pi / 2)) < 0 := by
  have h1 : Real.pi / 2 ≠ -(Real.pi / 2) := by linarith [Real.pi_pos]
  rw [ballCodiffSq_twoPointBallMeasure h1 h1.symm]
  have hpi : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
  have hpi' : -(Real.pi / 2) - Real.pi / 2 = -Real.pi := by ring
  rw [hpi, hpi']; norm_num
end Population

/-! ### Empirical Ball-codifference and normalized correlation -/

section Empirical

section GeneralMetric
variable {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [PseudoMetricSpace 𝓨] {n : ℕ}

/-- Empirical `X`-ball indicator `δ^X_{ij;k}`. -/
def deltaX (x : Fin n → 𝓧) (i j k : Fin n) : ℝ :=
  (closedMetricBall (x i) (x j)).indicator (fun _ ↦ (1 : ℝ)) (x k)

theorem deltaX_def (x : Fin n → 𝓧) (i j k : Fin n) :
    deltaX x i j k = (closedMetricBall (x i) (x j)).indicator (fun _ ↦ (1 : ℝ)) (x k) := rfl

@[simp] theorem deltaX_of_mem {x : Fin n → 𝓧} {i j k : Fin n}
    (hk : x k ∈ closedMetricBall (x i) (x j)) : deltaX x i j k = 1 := Set.indicator_of_mem hk _

@[simp] theorem deltaX_of_notMem {x : Fin n → 𝓧} {i j k : Fin n}
    (hk : x k ∉ closedMetricBall (x i) (x j)) : deltaX x i j k = 0 := Set.indicator_of_notMem hk _

/-- Empirical `Y`-ball indicator `δ^Y_{ij;k}`. -/
def deltaY (y : Fin n → 𝓨) (i j k : Fin n) : ℝ :=
  (closedMetricBall (y i) (y j)).indicator (fun _ ↦ (1 : ℝ)) (y k)

theorem deltaY_def (y : Fin n → 𝓨) (i j k : Fin n) :
    deltaY y i j k = (closedMetricBall (y i) (y j)).indicator (fun _ ↦ (1 : ℝ)) (y k) := rfl

@[simp] theorem deltaY_of_mem {y : Fin n → 𝓨} {i j k : Fin n}
    (hk : y k ∈ closedMetricBall (y i) (y j)) : deltaY y i j k = 1 := Set.indicator_of_mem hk _

@[simp] theorem deltaY_of_notMem {y : Fin n → 𝓨} {i j k : Fin n}
    (hk : y k ∉ closedMetricBall (y i) (y j)) : deltaY y i j k = 0 := Set.indicator_of_notMem hk _

/-- Empirical joint product-ball indicator `δ^{XY}_{ij;k} = δ^X_{ij;k} * δ^Y_{ij;k}`. -/
def deltaXY (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j k : Fin n) : ℝ :=
  deltaX x i j k * deltaY y i j k

theorem deltaXY_def (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j k : Fin n) :
    deltaXY x y i j k = deltaX x i j k * deltaY y i j k := rfl

/-- `deltaXY` equals the indicator of `prodMetricBall (x i, y i) (x j, y j)` at `(x k, y k)`. -/
theorem deltaXY_eq_indicator (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j k : Fin n) :
    deltaXY x y i j k =
      (prodMetricBall (x i, y i) (x j, y j)).indicator (fun _ ↦ (1 : ℝ)) (x k, y k) := by
  classical
  rw [deltaXY_def, deltaX_def, deltaY_def]
  by_cases hx : x k ∈ closedMetricBall (x i) (x j) <;>
    by_cases hy : y k ∈ closedMetricBall (y i) (y j) <;> simp [mem_prodMetricBall, hx, hy]

private lemma deltaX_nonneg (x : Fin n → 𝓧) (i j k : Fin n) : 0 ≤ deltaX x i j k := by
  classical
  by_cases h : x k ∈ closedMetricBall (x i) (x j) <;> simp [h]

private lemma deltaX_le_one (x : Fin n → 𝓧) (i j k : Fin n) : deltaX x i j k ≤ 1 := by
  classical
  by_cases h : x k ∈ closedMetricBall (x i) (x j) <;> simp [h]

private lemma deltaXY_nonneg (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j k : Fin n) :
    0 ≤ deltaXY x y i j k := mul_nonneg (deltaX_nonneg x i j k) (deltaX_nonneg y i j k)

private lemma deltaXY_le_one (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j k : Fin n) :
    deltaXY x y i j k ≤ 1 := by
  rw [deltaXY_def]
  have hy0 : 0 ≤ deltaY y i j k := deltaX_nonneg y i j k
  have hy1 : deltaY y i j k ≤ 1 := deltaX_le_one y i j k
  exact (mul_le_mul (deltaX_le_one x i j k) hy1 hy0 zero_le_one).trans_eq (one_mul 1)

/-- Empirical marginal ball frequency `Δ^X_{ij} = n⁻¹ ∑ k, δ^X_{ij;k}`. -/
def empDeltaX (x : Fin n → 𝓧) (i j : Fin n) : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, deltaX x i j k

theorem empDeltaX_def (x : Fin n → 𝓧) (i j : Fin n) :
    empDeltaX x i j = (n : ℝ)⁻¹ * ∑ k : Fin n, deltaX x i j k := rfl

/-- Empirical marginal ball frequency `Δ^Y_{ij} = n⁻¹ ∑ k, δ^Y_{ij;k}`. -/
def empDeltaY (y : Fin n → 𝓨) (i j : Fin n) : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, deltaY y i j k

theorem empDeltaY_def (y : Fin n → 𝓨) (i j : Fin n) :
    empDeltaY y i j = (n : ℝ)⁻¹ * ∑ k : Fin n, deltaY y i j k := rfl

/-- Empirical joint ball frequency `Δ^{XY}_{ij} = n⁻¹ ∑ k, δ^{XY}_{ij;k}`. -/
def empDeltaXY (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k

theorem empDeltaXY_def (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j : Fin n) :
    empDeltaXY x y i j = (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k := rfl

/-- Empirical joint ball count `N^{XY}_{ij} = ∑ k, δ^{XY}_{ij;k}`. -/
def empCountXY (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, deltaXY x y i j k

theorem empCountXY_def (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j : Fin n) :
    empCountXY x y i j = ∑ k : Fin n, deltaXY x y i j k := rfl

/-- Every empirical ball contains at least its center `(x i, y i)`, so `1 ≤ empCountXY x y i j`. -/
theorem one_le_empCountXY (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j : Fin n) :
    1 ≤ empCountXY x y i j := by
  rw [empCountXY_def]
  have hle := Finset.single_le_sum (f := fun k ↦ deltaXY x y i j k)
    (fun k _ ↦ deltaXY_nonneg x y i j k) (Finset.mem_univ i)
  have hi : deltaXY x y i j i = 1 := by
    rw [deltaXY_def, deltaX_of_mem (left_mem_closedMetricBall _ _),
      deltaY_of_mem (left_mem_closedMetricBall _ _), mul_one]
  linarith

/-- Every empirical joint ball frequency is strictly positive. -/
theorem zero_lt_empDeltaXY (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j : Fin n) :
    0 < empDeltaXY x y i j := by
  rw [empDeltaXY_def, ← empCountXY_def]
  exact mul_pos (inv_pos.2 (by exact_mod_cast i.pos))
    (zero_lt_one.trans_le (one_le_empCountXY x y i j))

private lemma empDeltaX_nonneg (x : Fin n → 𝓧) (i j : Fin n) : 0 ≤ empDeltaX x i j :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun k _ ↦ deltaX_nonneg x i j k)

private lemma empDeltaX_le_one (x : Fin n → 𝓧) (i j : Fin n) : empDeltaX x i j ≤ 1 := by
  rw [empDeltaX_def]; have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hsum : ∑ k : Fin n, deltaX x i j k ≤ n :=
    (Finset.sum_le_sum fun k _ ↦ deltaX_le_one x i j k).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn.le)).trans_eq (inv_mul_cancel₀ hn.ne')

private lemma empDeltaXY_le_one (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j : Fin n) :
    empDeltaXY x y i j ≤ 1 := by
  rw [empDeltaXY_def]; have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hsum : ∑ k : Fin n, deltaXY x y i j k ≤ n :=
    (Finset.sum_le_sum fun k _ ↦ deltaXY_le_one x y i j k).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn.le)).trans_eq (inv_mul_cancel₀ hn.ne')

/-- Standard empirical Ball-covariance score `n⁻² ∑_{i,j} (Δ^{XY}_{ij} - Δ^X_{ij} Δ^Y_{ij})²`. -/
def empBallCovSq (x : Fin n → 𝓧) (y : Fin n → 𝓨) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 *
    ∑ i : Fin n, ∑ j : Fin n, (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2

theorem empBallCovSq_def (x : Fin n → 𝓧) (y : Fin n → 𝓨) :
    empBallCovSq x y = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 := rfl

/-- The empirical Ball-covariance score is nonnegative. -/
theorem empBallCovSq_nonneg (x : Fin n → 𝓧) (y : Fin n → 𝓨) : 0 ≤ empBallCovSq x y := by
  rw [empBallCovSq_def]
  exact mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
end GeneralMetric

section EmpiricalReal
variable {n : ℕ}

/-- Empirical local codifference weight `\widehat{κ}_{ij}`. -/
def empLocalCodiff (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if empCountXY x y i j = 0 then 0
  else (empCountXY x y i j)⁻¹ * (∑ k : Fin n, deltaXY x y i j k * Real.cos (x k - y k)) -
    ((empCountXY x y i j)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (x k)) *
      ((empCountXY x y i j)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (y k))

theorem empLocalCodiff_def (x y : Fin n → ℝ) (i j : Fin n) :
    empLocalCodiff x y i j =
      if empCountXY x y i j = 0 then 0
      else (empCountXY x y i j)⁻¹ * (∑ k : Fin n, deltaXY x y i j k * Real.cos (x k - y k)) -
        ((empCountXY x y i j)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (x k)) *
          ((empCountXY x y i j)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (y k)) := rfl

private lemma abs_empWeightedAvg_le_one (x y : Fin n → ℝ) (i j : Fin n) (g : Fin n → ℝ)
    (hg : ∀ k, |g k| ≤ 1) :
    |(empCountXY x y i j)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * g k| ≤ 1 := by
  have hNpos : 0 < empCountXY x y i j := zero_lt_one.trans_le (one_le_empCountXY x y i j)
  rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
  have hsum : |∑ k : Fin n, deltaXY x y i j k * g k| ≤ empCountXY x y i j := by
    calc |∑ k : Fin n, deltaXY x y i j k * g k| ≤
          ∑ k : Fin n, |deltaXY x y i j k * g k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, deltaXY x y i j k := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (deltaXY_nonneg x y i j k)]
        exact mul_le_of_le_one_right (deltaXY_nonneg x y i j k) (hg k)
      _ = empCountXY x y i j := (empCountXY_def x y i j).symm
  exact (mul_le_mul_of_nonneg_left hsum (inv_pos.2 hNpos).le).trans_eq (inv_mul_cancel₀ hNpos.ne')

/-- The empirical local codifference weight satisfies `|\widehat{κ}_{ij}| ≤ 2`. -/
theorem abs_empLocalCodiff_le_two (x y : Fin n → ℝ) (i j : Fin n) :
    |empLocalCodiff x y i j| ≤ 2 := by
  have hNne : empCountXY x y i j ≠ 0 := (zero_lt_one.trans_le (one_le_empCountXY x y i j)).ne'
  rw [empLocalCodiff_def, ite_eq_right hNne]
  set a := (empCountXY x y i j)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (x k - y k)
  set b := (empCountXY x y i j)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (x k)
  set c := (empCountXY x y i j)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (y k)
  have ha : |a| ≤ 1 := abs_empWeightedAvg_le_one x y i j _ fun _ ↦ Real.abs_cos_le_one _
  have hb : |b| ≤ 1 := abs_empWeightedAvg_le_one x y i j _ fun _ ↦ Real.abs_cos_le_one _
  have hc : |c| ≤ 1 := abs_empWeightedAvg_le_one x y i j _ fun _ ↦ Real.abs_cos_le_one _
  calc |a - b * c| ≤ |a| + |b * c| := abs_sub _ _
    _ = |a| + |b| * |c| := by rw [abs_mul b c]
    _ ≤ 2 := by nlinarith [abs_nonneg b, abs_nonneg c]

/-- On `(x, x)`, the empirical local codifference weight is nonnegative. -/
theorem empLocalCodiff_self_nonneg (x : Fin n → ℝ) (i j : Fin n) :
    0 ≤ empLocalCodiff x x i j := by
  have hNpos : 0 < empCountXY x x i j := zero_lt_one.trans_le (one_le_empCountXY x x i j)
  rw [empLocalCodiff_def, ite_eq_right hNpos.ne']
  have h1 : (empCountXY x x i j)⁻¹ * ∑ k : Fin n, deltaXY x x i j k * Real.cos (x k - x k) = 1 := by
    simp only [sub_self, Real.cos_zero, mul_one, ← empCountXY_def]; exact inv_mul_cancel₀ hNpos.ne'
  rw [h1]
  set c := (empCountXY x x i j)⁻¹ * ∑ k : Fin n, deltaXY x x i j k * Real.cos (x k)
  have hc : |c| ≤ 1 := abs_empWeightedAvg_le_one x x i j (fun k ↦ Real.cos (x k))
    (fun k ↦ Real.abs_cos_le_one _)
  have hc2 : c * c ≤ 1 := by nlinarith [abs_le.1 hc]
  linarith

/-- Empirical signed Ball-codifference score `\widehat{BCodif}_s²(x, y)`. -/
def empBallCodiffSq (x y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
    (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 * empLocalCodiff x y i j

theorem empBallCodiffSq_def (x y : Fin n → ℝ) :
    empBallCodiffSq x y = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 * empLocalCodiff x y i j := rfl

/-- Empirical absolute-weight Ball-codifference score. -/
def empBallCodiffAbsSq (x y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
    (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 * |empLocalCodiff x y i j|

theorem empBallCodiffAbsSq_def (x y : Fin n → ℝ) :
    empBallCodiffAbsSq x y = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 * |empLocalCodiff x y i j| := rfl

/-- Normalized empirical signed Ball-codifference correlation `\widehat{BCodifCor}_s²(x, y)`. -/
def empBallCodiffCorSq (x y : Fin n → ℝ) : ℝ :=
  if 0 < Real.sqrt (empBallCodiffSq x x * empBallCodiffSq y y) then
    empBallCodiffSq x y / Real.sqrt (empBallCodiffSq x x * empBallCodiffSq y y)
  else 0

theorem empBallCodiffCorSq_def (x y : Fin n → ℝ) :
    empBallCodiffCorSq x y =
      if 0 < Real.sqrt (empBallCodiffSq x x * empBallCodiffSq y y) then
        empBallCodiffSq x y / Real.sqrt (empBallCodiffSq x x * empBallCodiffSq y y)
      else 0 := rfl

/-- Normalized empirical absolute-weight Ball-codifference correlation. -/
def empBallCodiffAbsCorSq (x y : Fin n → ℝ) : ℝ :=
  if 0 < Real.sqrt (empBallCodiffAbsSq x x * empBallCodiffAbsSq y y) then
    empBallCodiffAbsSq x y / Real.sqrt (empBallCodiffAbsSq x x * empBallCodiffAbsSq y y)
  else 0

theorem empBallCodiffAbsCorSq_def (x y : Fin n → ℝ) :
    empBallCodiffAbsCorSq x y =
      if 0 < Real.sqrt (empBallCodiffAbsSq x x * empBallCodiffAbsSq y y) then
        empBallCodiffAbsSq x y / Real.sqrt (empBallCodiffAbsSq x x * empBallCodiffAbsSq y y)
      else 0 := rfl

private lemma abs_empDiff_sq_le_one (x y : Fin n → ℝ) (i j : Fin n) :
    (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 ≤ 1 := by
  have hxy0 := (zero_lt_empDeltaXY x y i j).le; have hxy1 := empDeltaXY_le_one x y i j
  have hx0 := empDeltaX_nonneg x i j; have hx1 := empDeltaX_le_one x i j
  have hy0 : 0 ≤ empDeltaY y i j := empDeltaX_nonneg y i j
  have hy1 : empDeltaY y i j ≤ 1 := empDeltaX_le_one y i j
  have hprod0 : 0 ≤ empDeltaX x i j * empDeltaY y i j := mul_nonneg hx0 hy0
  have hprod1 : empDeltaX x i j * empDeltaY y i j ≤ 1 := by nlinarith
  have habs : |empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j| ≤ 1 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  simpa using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- The empirical signed Ball-codifference satisfies `|\widehat{BCodif}_s²(x, y)| ≤ 2`. -/
theorem abs_empBallCodiffSq_le_two (x y : Fin n → ℝ) : |empBallCodiffSq x y| ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empBallCodiffSq_def]
  rw [empBallCodiffSq_def, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hsum : |∑ i : Fin n, ∑ j : Fin n,
      (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 * empLocalCodiff x y i j| ≤
      2 * (n : ℝ) ^ 2 := by
    calc |∑ i : Fin n, ∑ j : Fin n, _| ≤ ∑ i : Fin n, |∑ j : Fin n, _| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          |(empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 *
            empLocalCodiff x y i j| := Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hd := abs_empDiff_sq_le_one x y i j; have hk := abs_empLocalCodiff_le_two x y i j
        nlinarith [sq_nonneg (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j)]
      _ = 2 * (n : ℝ) ^ 2 := by simp [sq]; ring
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by field_simp [hn'])

/-- The empirical absolute-weight Ball-codifference score is nonnegative. -/
theorem empBallCodiffAbsSq_nonneg (x y : Fin n → ℝ) : 0 ≤ empBallCodiffAbsSq x y := by
  rw [empBallCodiffAbsSq_def]
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (sq_nonneg _) (abs_nonneg _))

/-- On identical samples `(x, x)`, the empirical signed Ball-codifference is nonnegative. -/
theorem empBallCodiffSq_self_nonneg (x : Fin n → ℝ) : 0 ≤ empBallCodiffSq x x := by
  rw [empBallCodiffSq_def]
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (empLocalCodiff_self_nonneg x i j))

/-- The normalized empirical absolute-weight correlation is nonnegative. -/
theorem empBallCodiffAbsCorSq_nonneg (x y : Fin n → ℝ) : 0 ≤ empBallCodiffAbsCorSq x y := by
  rw [empBallCodiffAbsCorSq_def]; split_ifs with h
  · exact div_nonneg (empBallCodiffAbsSq_nonneg x y) h.le
  · exact le_rfl

/-- If the denominator is nonpositive, `empBallCodiffCorSq x y = 0`. -/
theorem empBallCodiffCorSq_eq_zero_of_denom_nonpos {x y : Fin n → ℝ}
    (h : Real.sqrt (empBallCodiffSq x x * empBallCodiffSq y y) ≤ 0) :
    empBallCodiffCorSq x y = 0 := by
  rw [empBallCodiffCorSq_def, ite_eq_right (not_lt.2 h)]

/-- When every empirical local codifference weight equals `c`, `empBallCodiffSq` equals
`c * empBallCovSq`. -/
theorem empBallCodiffSq_eq_mul_empBallCovSq_of_const_weight (x y : Fin n → ℝ) {c : ℝ}
    (h : ∀ i j : Fin n, empLocalCodiff x y i j = c) :
    empBallCodiffSq x y = c * empBallCovSq x y := by
  rw [empBallCodiffSq_def, empBallCovSq_def]; simp_rw [h, ← Finset.sum_mul]; ring

/-- When every empirical local codifference weight equals `1`, `empBallCodiffSq` reduces to
the standard empirical Ball-covariance score `empBallCovSq`. -/
theorem empBallCodiffSq_eq_empBallCovSq_of_const_weight (x y : Fin n → ℝ)
    (h : ∀ i j : Fin n, empLocalCodiff x y i j = 1) : empBallCodiffSq x y = empBallCovSq x y := by
  simpa using empBallCodiffSq_eq_mul_empBallCovSq_of_const_weight x y h

private lemma empDeltaX_perm (e : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i j : Fin n) :
    empDeltaX (x ∘ e) i j = empDeltaX x (e i) (e j) := by
  rw [empDeltaX_def, empDeltaX_def]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Fintype.sum_equiv e _ _ fun _ ↦ rfl)

private lemma empDeltaY_perm (e : Equiv.Perm (Fin n)) (y : Fin n → ℝ) (i j : Fin n) :
    empDeltaY (y ∘ e) i j = empDeltaY y (e i) (e j) := by
  rw [empDeltaY_def, empDeltaY_def]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Fintype.sum_equiv e _ _ fun _ ↦ rfl)

private lemma empDeltaXY_perm (e : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) (i j : Fin n) :
    empDeltaXY (x ∘ e) (y ∘ e) i j = empDeltaXY x y (e i) (e j) := by
  rw [empDeltaXY_def, empDeltaXY_def]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Fintype.sum_equiv e _ _ fun _ ↦ rfl)

private lemma empCountXY_perm (e : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) (i j : Fin n) :
    empCountXY (x ∘ e) (y ∘ e) i j = empCountXY x y (e i) (e j) := by
  rw [empCountXY_def, empCountXY_def]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma empLocalCodiff_perm (e : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) (i j : Fin n) :
    empLocalCodiff (x ∘ e) (y ∘ e) i j = empLocalCodiff x y (e i) (e j) := by
  rw [empLocalCodiff_def, empLocalCodiff_def, empCountXY_perm]
  have s1 := Fintype.sum_equiv e
    (fun k ↦ deltaXY (x ∘ e) (y ∘ e) i j k * Real.cos ((x ∘ e) k - (y ∘ e) k))
    (fun k ↦ deltaXY x y (e i) (e j) k * Real.cos (x k - y k)) fun _ ↦ rfl
  have s2 := Fintype.sum_equiv e (fun k ↦ deltaXY (x ∘ e) (y ∘ e) i j k * Real.cos ((x ∘ e) k))
    (fun k ↦ deltaXY x y (e i) (e j) k * Real.cos (x k)) fun _ ↦ rfl
  have s3 := Fintype.sum_equiv e (fun k ↦ deltaXY (x ∘ e) (y ∘ e) i j k * Real.cos ((y ∘ e) k))
    (fun k ↦ deltaXY x y (e i) (e j) k * Real.cos (y k)) fun _ ↦ rfl
  rw [s1, s2, s3]

private lemma sum_double_perm (e : Equiv.Perm (Fin n)) (f : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, f (e i) (e j) = ∑ i : Fin n, ∑ j : Fin n, f i j := by
  trans ∑ i : Fin n, ∑ j : Fin n, f (e i) j
  · exact Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Permutation invariance of the empirical signed Ball-codifference score. -/
theorem empBallCodiffSq_perm (e : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) :
    empBallCodiffSq (x ∘ e) (y ∘ e) = empBallCodiffSq x y := by
  rw [empBallCodiffSq_def, empBallCodiffSq_def]
  simp_rw [empDeltaXY_perm, empDeltaX_perm, empDeltaY_perm, empLocalCodiff_perm]
  rw [sum_double_perm e fun i j ↦
    (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 * empLocalCodiff x y i j]

/-- Permutation invariance of the empirical absolute-weight Ball-codifference score. -/
theorem empBallCodiffAbsSq_perm (e : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) :
    empBallCodiffAbsSq (x ∘ e) (y ∘ e) = empBallCodiffAbsSq x y := by
  rw [empBallCodiffAbsSq_def, empBallCodiffAbsSq_def]
  simp_rw [empDeltaXY_perm, empDeltaX_perm, empDeltaY_perm, empLocalCodiff_perm]
  rw [sum_double_perm e fun i j ↦
    (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 * |empLocalCodiff x y i j|]

/-- Permutation invariance of the normalized empirical Ball-codifference correlation. -/
theorem empBallCodiffCorSq_perm (e : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) :
    empBallCodiffCorSq (x ∘ e) (y ∘ e) = empBallCodiffCorSq x y := by
  simp only [empBallCodiffCorSq_def, empBallCodiffSq_perm]

/-- Permutation invariance of the normalized empirical absolute-weight correlation. -/
theorem empBallCodiffAbsCorSq_perm (e : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) :
    empBallCodiffAbsCorSq (x ∘ e) (y ∘ e) = empBallCodiffAbsCorSq x y := by
  simp only [empBallCodiffAbsCorSq_def, empBallCodiffAbsSq_perm]

/-- The joint empirical measure `Fₙ = n⁻¹ ∑ k, δ_{(x k, y k)}` on `ℝ × ℝ`. -/
def empMeasureXY (x y : Fin n → ℝ) : Measure (ℝ × ℝ) :=
  (TauCeti.Probability.empiricalFiniteMeasure (fun k : Fin n ↦ (x k, y k)) : Measure (ℝ × ℝ))

theorem empMeasureXY_def (x y : Fin n → ℝ) :
    empMeasureXY x y =
      (TauCeti.Probability.empiricalFiniteMeasure (fun k : Fin n ↦ (x k, y k)) :
        Measure (ℝ × ℝ)) := rfl

private lemma isProbabilityMeasure_empMeasureXY (x y : Fin n → ℝ) (hn : 0 < n) :
    IsProbabilityMeasure (empMeasureXY x y) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  change IsProbabilityMeasure
    (TauCeti.Probability.empiricalFiniteMeasure (fun k : Fin n ↦ (x k, y k)) : Measure (ℝ × ℝ))
  infer_instance

private lemma empMeasureXY_fst (x y : Fin n → ℝ) :
    (empMeasureXY x y).fst = (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ) := by
  rw [Measure.fst, empMeasureXY_def, ← FiniteMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalFiniteMeasure measurable_fst]; rfl

private lemma empMeasureXY_snd (x y : Fin n → ℝ) :
    (empMeasureXY x y).snd = (TauCeti.Probability.empiricalFiniteMeasure y : Measure ℝ) := by
  rw [Measure.snd, empMeasureXY_def, ← FiniteMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalFiniteMeasure measurable_snd]; rfl

private lemma empMeasureXY_fst_map_diag (x y : Fin n → ℝ) :
    (empMeasureXY x y).fst.map (fun t ↦ (t, t)) = empMeasureXY x x := by
  have hm : Measurable fun t : ℝ ↦ (t, t) := by fun_prop
  rw [empMeasureXY_fst, ← FiniteMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalFiniteMeasure hm]; rfl

private lemma empMeasureXY_snd_map_diag (x y : Fin n → ℝ) :
    (empMeasureXY x y).snd.map (fun t ↦ (t, t)) = empMeasureXY y y := by
  have hm : Measurable fun t : ℝ ↦ (t, t) := by fun_prop
  rw [empMeasureXY_snd, ← FiniteMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalFiniteMeasure hm]; rfl

private lemma empiricalFiniteMeasure_real_apply {α : Type*} [MeasurableSpace α]
    (z : Fin n → α) {s : Set α} (hs : MeasurableSet s) :
    (TauCeti.Probability.empiricalFiniteMeasure z : Measure α).real s =
      (n : ℝ)⁻¹ * ∑ k : Fin n, s.indicator (fun _ ↦ (1 : ℝ)) (z k) := by
  rw [measureReal_def, TauCeti.Probability.empiricalFiniteMeasure_apply hs, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    classical
    by_cases hk : z k ∈ s <;> simp [hk]
  · intro k _
    classical
    by_cases hk : z k ∈ s <;> simp [hk]

private lemma ballDiscrepancy_empMeasureXY (x y : Fin n → ℝ) (i j : Fin n) :
    ballDiscrepancy (empMeasureXY x y) (x i, y i) (x j, y j) =
      empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j := by
  rw [ballDiscrepancy_def]
  have hA : (empMeasureXY x y).real (prodMetricBall (x i, y i) (x j, y j)) =
      empDeltaXY x y i j := by
    rw [empMeasureXY_def, empiricalFiniteMeasure_real_apply _ (measurableSet_prodMetricBall _ _),
      empDeltaXY_def]
    exact congrArg ((n : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun k _ ↦ (deltaXY_eq_indicator x y i j k).symm)
  have hX : (empMeasureXY x y).fst.real (closedMetricBall (x i) (x j)) = empDeltaX x i j := by
    rw [empMeasureXY_fst, empiricalFiniteMeasure_real_apply _ (measurableSet_closedMetricBall _ _),
      empDeltaX_def]; rfl
  have hY : (empMeasureXY x y).snd.real (closedMetricBall (y i) (y j)) = empDeltaY y i j := by
    rw [empMeasureXY_snd, empiricalFiniteMeasure_real_apply _ (measurableSet_closedMetricBall _ _),
      empDeltaY_def]; rfl
  rw [hA, hX, hY]

private lemma localCodiffWeight_empMeasureXY (x y : Fin n → ℝ) (hn : 0 < n) (i j : Fin n) :
    localCodiffWeight (empMeasureXY x y) (x i, y i) (x j, y j) = empLocalCodiff x y i j := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hA : (empMeasureXY x y).real (prodMetricBall (x i, y i) (x j, y j)) =
      (n : ℝ)⁻¹ * empCountXY x y i j := by
    rw [empMeasureXY_def, empiricalFiniteMeasure_real_apply _ (measurableSet_prodMetricBall _ _),
      empCountXY_def]
    exact congrArg ((n : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun k _ ↦ (deltaXY_eq_indicator x y i j k).symm)
  have hNpos : 0 < empCountXY x y i j := zero_lt_one.trans_le (one_le_empCountXY x y i j)
  have hApos : 0 < (empMeasureXY x y).real (prodMetricBall (x i, y i) (x j, y j)) := by
    rw [hA]; exact mul_pos (inv_pos.2 (by exact_mod_cast hn)) hNpos
  have hset (g : ℝ × ℝ → ℝ) :
      (∫ w in prodMetricBall (x i, y i) (x j, y j), g w ∂empMeasureXY x y) /
          (empMeasureXY x y).real (prodMetricBall (x i, y i) (x j, y j)) =
        (empCountXY x y i j)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * g (x k, y k) := by
    rw [← integral_indicator (measurableSet_prodMetricBall _ _)]
    have hint_ind :=
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass
        (x := fun k : Fin n ↦ (x k, y k)) ((prodMetricBall (x i, y i) (x j, y j)).indicator g)
    simp only [Fintype.card_fin, smul_eq_mul] at hint_ind
    rw [← empMeasureXY_def] at hint_ind
    rw [hint_ind, hA]
    have hterm : ∑ k : Fin n, (prodMetricBall (x i, y i) (x j, y j)).indicator g (x k, y k) =
        ∑ k : Fin n, deltaXY x y i j k * g (x k, y k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [deltaXY_eq_indicator]
      classical
      by_cases hk : (x k, y k) ∈ prodMetricBall (x i, y i) (x j, y j) <;> simp [hk]
    rw [hterm]; field_simp [hn', hNpos.ne']
  rw [localCodiffWeight_def, ite_eq_right hApos.ne', empLocalCodiff_def, ite_eq_right hNpos.ne',
    hset (fun w ↦ Real.cos (w.1 - w.2)), hset (fun w ↦ Real.cos w.1),
    hset (fun w ↦ Real.cos w.2)]

private lemma integral_prod_empMeasureXY (x y : Fin n → ℝ) (hn : 0 < n)
    {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : StronglyMeasurable f) (hf2 : ∀ p, ‖f p‖ ≤ 2) :
    ∫ p, f p ∂((empMeasureXY x y).prod (empMeasureXY x y)) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, f ((x i, y i), (x j, y j)) := by
  have hprob := isProbabilityMeasure_empMeasureXY x y hn
  have hint : Integrable f ((empMeasureXY x y).prod (empMeasureXY x y)) :=
    Integrable.of_bound hf.aestronglyMeasurable 2 (ae_of_all _ hf2)
  rw [integral_prod _ hint]
  have hinner (w₁ : ℝ × ℝ) :
      ∫ w₂, f (w₁, w₂) ∂empMeasureXY x y = (n : ℝ)⁻¹ * ∑ j : Fin n, f (w₁, (x j, y j)) := by
    simpa [empMeasureXY_def, Fintype.card_fin] using
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass
        (x := fun k : Fin n ↦ (x k, y k)) (fun w₂ ↦ f (w₁, w₂))
  simp_rw [hinner]
  have houter :=
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass
      (x := fun k : Fin n ↦ (x k, y k)) (fun w₁ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f (w₁, (x j, y j)))
  simp only [Fintype.card_fin, smul_eq_mul] at houter
  rw [← empMeasureXY_def] at houter
  rw [houter, ← Finset.mul_sum, ← mul_assoc, sq]

/-- The empirical signed Ball-codifference coincides with `ballCodiffSq (empMeasureXY x y)`. -/
theorem empBallCodiffSq_eq_ballCodiffSq_empMeasureXY (x y : Fin n → ℝ) (hn : 0 < n) :
    empBallCodiffSq x y = ballCodiffSq (empMeasureXY x y) := by
  have hprob := isProbabilityMeasure_empMeasureXY x y hn
  have hsm : StronglyMeasurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (ballDiscrepancy (empMeasureXY x y) p.1 p.2) ^ 2 *
        localCodiffWeight (empMeasureXY x y) p.1 p.2 :=
    (((measurable_ballDiscrepancy _).pow_const 2).mul
      (measurable_localCodiffWeight _)).stronglyMeasurable
  rw [ballCodiffSq_def, integral_prod_empMeasureXY x y hn hsm
    (norm_ballCodiff_integrand_le_two (empMeasureXY x y)), empBallCodiffSq_def]
  exact congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    by rw [ballDiscrepancy_empMeasureXY, localCodiffWeight_empMeasureXY x y hn])

/-- The empirical absolute-weight score coincides with `ballCodiffAbsSq (empMeasureXY x y)`. -/
theorem empBallCodiffAbsSq_eq_ballCodiffAbsSq_empMeasureXY (x y : Fin n → ℝ) (hn : 0 < n) :
    empBallCodiffAbsSq x y = ballCodiffAbsSq (empMeasureXY x y) := by
  have hprob := isProbabilityMeasure_empMeasureXY x y hn
  have hsm : StronglyMeasurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (ballDiscrepancy (empMeasureXY x y) p.1 p.2) ^ 2 *
        |localCodiffWeight (empMeasureXY x y) p.1 p.2| :=
    (((measurable_ballDiscrepancy _).pow_const 2).mul
      (continuous_abs.measurable.comp (measurable_localCodiffWeight _))).stronglyMeasurable
  have hbound : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      ‖(ballDiscrepancy (empMeasureXY x y) p.1 p.2) ^ 2 *
        |localCodiffWeight (empMeasureXY x y) p.1 p.2|‖ ≤ 2 := fun p ↦ by
    simpa [abs_mul, abs_abs] using norm_ballCodiff_integrand_le_two (empMeasureXY x y) p
  rw [ballCodiffAbsSq_def, integral_prod_empMeasureXY x y hn hsm hbound, empBallCodiffAbsSq_def]
  exact congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    by rw [ballDiscrepancy_empMeasureXY, localCodiffWeight_empMeasureXY x y hn])

/-- The normalized empirical signed correlation equals `ballCodiffCorSq (empMeasureXY x y)`. -/
theorem empBallCodiffCorSq_eq_ballCodiffCorSq_empMeasureXY (x y : Fin n → ℝ) (hn : 0 < n) :
    empBallCodiffCorSq x y = ballCodiffCorSq (empMeasureXY x y) := by
  rw [empBallCodiffCorSq_def, ballCodiffCorSq_def]; dsimp only
  rw [empMeasureXY_fst_map_diag, empMeasureXY_snd_map_diag,
    empBallCodiffSq_eq_ballCodiffSq_empMeasureXY x y hn,
    empBallCodiffSq_eq_ballCodiffSq_empMeasureXY x x hn,
    empBallCodiffSq_eq_ballCodiffSq_empMeasureXY y y hn]

/-- The normalized empirical absolute-weight correlation equals
`ballCodiffAbsCorSq (empMeasureXY x y)`. -/
theorem empBallCodiffAbsCorSq_eq_ballCodiffAbsCorSq_empMeasureXY (x y : Fin n → ℝ) (hn : 0 < n) :
    empBallCodiffAbsCorSq x y = ballCodiffAbsCorSq (empMeasureXY x y) := by
  rw [empBallCodiffAbsCorSq_def, ballCodiffAbsCorSq_def]; dsimp only
  rw [empMeasureXY_fst_map_diag, empMeasureXY_snd_map_diag,
    empBallCodiffAbsSq_eq_ballCodiffAbsSq_empMeasureXY x y hn,
    empBallCodiffAbsSq_eq_ballCodiffAbsSq_empMeasureXY x x hn,
    empBallCodiffAbsSq_eq_ballCodiffAbsSq_empMeasureXY y y hn]
end EmpiricalReal

end Empirical

/-! ### Active set and conditional independence -/

section ActiveSet
variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

/-- The sure-screening active predictor set
`A = {r | ∃ B measurable, P(Y ∈ B | X_r) is not a.s. constant P(Y ∈ B)}`, formulated for
predictors in general measurable spaces `𝓧 r` and response in `𝓨`. -/
def activePredictors {𝓧 : Fin p → Type*} [∀ r, MeasurableSpace (𝓧 r)] {𝓨 : Type*}
    [MeasurableSpace 𝓨] (P : Measure Ω) (X : Ω → (r : Fin p) → 𝓧 r) (Y : Ω → 𝓨) :
    Set (Fin p) :=
  {r : Fin p | ∃ B : Set 𝓨, MeasurableSet B ∧
    ¬ (P[(Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun ω ↦ X ω r) inferInstance] =ᵐ[P]
      fun _ ↦ P.real (Y ⁻¹' B))}

theorem activePredictors_def {𝓧 : Fin p → Type*} [∀ r, MeasurableSpace (𝓧 r)] {𝓨 : Type*}
    [MeasurableSpace 𝓨] (P : Measure Ω) (X : Ω → (r : Fin p) → 𝓧 r) (Y : Ω → 𝓨) :
    activePredictors P X Y =
      {r : Fin p | ∃ B : Set 𝓨, MeasurableSet B ∧
        ¬ (P[(Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap (fun ω ↦ X ω r) inferInstance] =ᵐ[P]
          fun _ ↦ P.real (Y ⁻¹' B))} := rfl

theorem mem_activePredictors_iff {𝓧 : Fin p → Type*} [∀ r, MeasurableSpace (𝓧 r)] {𝓨 : Type*}
    [MeasurableSpace 𝓨] (P : Measure Ω) (X : Ω → (r : Fin p) → 𝓧 r) (Y : Ω → 𝓨)
    (r : Fin p) :
    r ∈ activePredictors P X Y ↔
      ∃ B : Set 𝓨, MeasurableSet B ∧
        ¬ (P[(Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap (fun ω ↦ X ω r) inferInstance] =ᵐ[P]
          fun _ ↦ P.real (Y ⁻¹' B)) := Iff.rfl

/-- Equivalent formulation of `activePredictors`: `P(Y ∈ B | X_r)` is not almost surely equal
to *any* constant `c : ℝ` for some measurable set `B`. -/
theorem mem_activePredictors_iff_not_ae_eq_const {𝓧 : Fin p → Type*}
    [∀ r, MeasurableSpace (𝓧 r)] {𝓨 : Type*} [MeasurableSpace 𝓨] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → (r : Fin p) → 𝓧 r) (Y : Ω → 𝓨) {r : Fin p}
    (hX : Measurable fun ω ↦ X ω r) (hY : Measurable Y) :
    r ∈ activePredictors P X Y ↔
      ∃ B : Set 𝓨, MeasurableSet B ∧
        ¬ ∃ c : ℝ,
          P[(Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap (fun ω ↦ X ω r) inferInstance] =ᵐ[P]
            fun _ ↦ c := by
  have hm : MeasurableSpace.comap (fun ω ↦ X ω r) inferInstance ≤ ‹MeasurableSpace Ω› :=
    hX.comap_le
  refine exists_congr fun B ↦ and_congr_right fun hB ↦ not_congr ⟨fun h ↦ ⟨P.real (Y ⁻¹' B), h⟩,
    fun ⟨c, hc⟩ ↦ ?_⟩
  have hfint : Integrable ((Y ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hY hB)
  have hc_eq : c = P.real (Y ⁻¹' B) := by
    calc c = ∫ _, c ∂P := by rw [integral_const, probReal_univ, one_smul]
      _ = ∫ ω, P[(Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap (fun ω ↦ X ω r) inferInstance] ω ∂P :=
          integral_congr_ae hc.symm
      _ = ∫ ω, (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [← setIntegral_univ, setIntegral_condExp hm hfint MeasurableSet.univ, setIntegral_univ]
      _ = P.real (Y ⁻¹' B) := by
          rw [integral_indicator (hY hB), setIntegral_const, smul_eq_mul, mul_one]
  exact hc_eq ▸ hc

/-- A predictor `X_r` lies outside `activePredictors P X Y` iff `X_r` is independent of `Y`. -/
theorem not_mem_activePredictors_iff_indepFun {𝓧 : Fin p → Type*}
    [∀ r, MeasurableSpace (𝓧 r)] {𝓨 : Type*} [MeasurableSpace 𝓨] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → (r : Fin p) → 𝓧 r} {Y : Ω → 𝓨} {r : Fin p}
    (hX : Measurable fun ω ↦ X ω r) (hY : Measurable Y) :
    r ∉ activePredictors P X Y ↔ IndepFun (fun ω ↦ X ω r) Y P := by
  have hm : MeasurableSpace.comap (fun ω ↦ X ω r) inferInstance ≤ ‹MeasurableSpace Ω› :=
    hX.comap_le
  rw [mem_activePredictors_iff]; push Not; constructor
  · intro h; rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro S B hS hB
    have hAm : MeasurableSet[MeasurableSpace.comap (fun ω ↦ X ω r) inferInstance]
        ((fun ω ↦ X ω r) ⁻¹' S) := ⟨S, hS, rfl⟩
    have hfint : Integrable ((Y ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hY hB)
    have hset1 : ∫ ω in (fun ω ↦ X ω r) ⁻¹' S,
        (P[(Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun ω ↦ X ω r) inferInstance]) ω ∂P =
        P.real ((fun ω ↦ X ω r) ⁻¹' S ∩ Y ⁻¹' B) := by
      rw [setIntegral_condExp hm hfint hAm, setIntegral_indicator (hY hB), setIntegral_const,
        smul_eq_mul, mul_one, Set.inter_comm]
    have hset2 : ∫ ω in (fun ω ↦ X ω r) ⁻¹' S,
        (P[(Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun ω ↦ X ω r) inferInstance]) ω ∂P =
        P.real ((fun ω ↦ X ω r) ⁻¹' S) * P.real (Y ⁻¹' B) := by
      rw [setIntegral_congr_ae (hm _ hAm) ((h B hB).mono fun ω hω _ ↦ hω),
        setIntegral_const, smul_eq_mul]
    have hof := congrArg ENNReal.ofReal (hset1.symm.trans hset2)
    rw [ENNReal.ofReal_mul measureReal_nonneg] at hof
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using hof
  · intro hindep B hB
    have hfint : Integrable ((Y ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hY hB)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfint
      (fun A _ _ ↦ (integrable_const _).integrableOn) (fun A hA _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    rcases hA with ⟨S, hS, rfl⟩
    rw [setIntegral_const, smul_eq_mul, setIntegral_indicator (hY hB), setIntegral_const,
      smul_eq_mul, mul_one]
    simp only [measureReal_def, hindep.measure_inter_preimage_eq_mul S B hS hB, ENNReal.toReal_mul]

/-- The population signed Ball-codifference vanishes on every inactive predictor. -/
theorem ballCodiffSq_eq_zero_of_not_mem_activePredictors (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → Fin p → ℝ} {Y : Ω → ℝ} {r : Fin p}
    (hX : Measurable fun ω ↦ X ω r) (hY : Measurable Y) (hr : r ∉ activePredictors P X Y) :
    ballCodiffSq (P.map fun ω ↦ (X ω r, Y ω)) = 0 := by
  have hindep : IndepFun (fun ω ↦ X ω r) Y P :=
    (not_mem_activePredictors_iff_indepFun P hX hY).1 hr
  rw [hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  exact ballCodiffSq_prod_eq_zero (P.map fun ω ↦ X ω r) (P.map Y)

/-- The population absolute-weight Ball-codifference vanishes on every inactive predictor. -/
theorem ballCodiffAbsSq_eq_zero_of_not_mem_activePredictors (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → ℝ} {r : Fin p}
    (hX : Measurable fun ω ↦ X ω r) (hY : Measurable Y) (hr : r ∉ activePredictors P X Y) :
    ballCodiffAbsSq (P.map fun ω ↦ (X ω r, Y ω)) = 0 := by
  have hindep : IndepFun (fun ω ↦ X ω r) Y P :=
    (not_mem_activePredictors_iff_indepFun P hX hY).1 hr
  rw [hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  exact ballCodiffAbsSq_prod_eq_zero (P.map fun ω ↦ X ω r) (P.map Y)

/-- The normalized population signed Ball-codifference correlation vanishes on every inactive
predictor. -/
theorem ballCodiffCorSq_eq_zero_of_not_mem_activePredictors (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → ℝ} {r : Fin p}
    (hX : Measurable fun ω ↦ X ω r) (hY : Measurable Y) (hr : r ∉ activePredictors P X Y) :
    ballCodiffCorSq (P.map fun ω ↦ (X ω r, Y ω)) = 0 := by
  have hindep : IndepFun (fun ω ↦ X ω r) Y P :=
    (not_mem_activePredictors_iff_indepFun P hX hY).1 hr
  rw [hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  exact ballCodiffCorSq_prod_eq_zero (P.map fun ω ↦ X ω r) (P.map Y)

/-- The normalized population absolute-weight Ball-codifference correlation vanishes on every
inactive predictor. -/
theorem ballCodiffAbsCorSq_eq_zero_of_not_mem_activePredictors (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → ℝ} {r : Fin p}
    (hX : Measurable fun ω ↦ X ω r) (hY : Measurable Y) (hr : r ∉ activePredictors P X Y) :
    ballCodiffAbsCorSq (P.map fun ω ↦ (X ω r, Y ω)) = 0 := by
  have hindep : IndepFun (fun ω ↦ X ω r) Y P :=
    (not_mem_activePredictors_iff_indepFun P hX hY).1 hr
  rw [hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  exact ballCodiffAbsCorSq_prod_eq_zero (P.map fun ω ↦ X ω r) (P.map Y)
end ActiveSet

end Papers.arxiv_2607_20821
