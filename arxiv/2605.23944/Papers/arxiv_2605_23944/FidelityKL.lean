module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23944.Defs
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Distributions.Beta
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
public import TauCeti.Probability.Distributions.VonMisesFisher.Projection

/-!
# Message Fidelity Distribution and Kullback--Leibler Simplification

This module formalizes the message-fidelity density $p_{\kappa, d}(w)$ (`eq:cos_dist`,
Lemma 1(i)) and the Kullback--Leibler divergence simplification (`lem:kl_div_simplifiction`,
Lemma 1(iii)) of Dong, Jhunjhunwala, and Kanoria,
*Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search*
(`arXiv:2605.23944v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23944.msgFidelity`: message fidelity $W = \langle \mathbf{m}, \mathbf{x}
  \rangle$.
* `Papers.arxiv_2605_23944.fidelityPDF`, `Papers.arxiv_2605_23944.fidelityNormConst`,
  `Papers.arxiv_2605_23944.fidelityMeasure`: marginal density $p_{\kappa, d}(w) =
  \tilde{C}_d(\kappa) e^{\kappa w} (1 - w^2)^{(d-3)/2}$, normalization constant
  $\tilde{C}_d(\kappa)$, and induced probability measure on $\mathbb{R}$.
* `Papers.arxiv_2605_23944.map_msgFidelity_posteriorMeasure`,
  `Papers.arxiv_2605_23944.fidelityPDF_eq_normConst_mul`: Lemma 1(i) marginal law of $W$.
* `Papers.arxiv_2605_23944.klDiv_posteriorMeasure_priorMeasure`,
  `Papers.arxiv_2605_23944.expectedCommKL_eq`: Lemma 1(iii) communication cost simplification.

## Source correspondence

* Section 2.1 (`sec:decomposition`) and Lemma 1 (`lem:prelim_results`), `lem:fidelity_dist`,
  `eq:cos_dist`, `lem:kl_div_simplifiction`, Appendix A.1 (`sec:proof_lem_prelims`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23944

open MeasureTheory ProbabilityTheory InformationTheory Real Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-- Message fidelity $W = \langle \mathbf{m}, \mathbf{x} \rangle$ measuring the alignment of a
sphere vector $\mathbf{x}$ with message $\mathbf{m}$. -/
def msgFidelity {d : ℕ} (m x : FeatureSphere d) : ℝ :=
  ⟪(m : FeatureSpace d), (x : FeatureSpace d)⟫

theorem msgFidelity_def {d : ℕ} :
    msgFidelity (d := d) =
      fun m x : FeatureSphere d ↦ ⟪(m : FeatureSpace d), (x : FeatureSpace d)⟫ := by rfl

@[simp]
theorem msgFidelity_eq_inner {d : ℕ} (m x : FeatureSphere d) :
    msgFidelity m x = ⟪(m : FeatureSpace d), (x : FeatureSpace d)⟫ := by rfl

/-- Message fidelity lies in $[-1, 1]$. -/
theorem abs_msgFidelity_le_one {d : ℕ} (m x : FeatureSphere d) :
    |msgFidelity m x| ≤ 1 := by
  rw [msgFidelity_eq_inner, ← productUtility_apply]; exact abs_productUtility_le_one m x

/-- Squared message fidelity is at most `1`. -/
theorem msgFidelity_sq_le_one {d : ℕ} (m x : FeatureSphere d) :
    (msgFidelity m x) ^ 2 ≤ 1 := by
  nlinarith [abs_le.mp (abs_msgFidelity_le_one m x)]

@[fun_prop]
theorem measurable_msgFidelity {d : ℕ} (m : FeatureSphere d) :
    Measurable (msgFidelity m) := by
  rw [msgFidelity_def]; fun_prop

/-- Marginal probability density function $p_{\kappa, d}(w)$ of message fidelity $W = \langle
\mathbf{m}, \mathbf{h} \rangle$ under `posteriorMeasure m κ`. -/
def fidelityPDF (d : ℕ) (κ w : ℝ) : ℝ :=
  TauCeti.Probability.vonMisesFisherProjectionPDFReal d κ w

theorem fidelityPDF_def (d : ℕ) (κ w : ℝ) :
    fidelityPDF d κ w = TauCeti.Probability.vonMisesFisherProjectionPDFReal d κ w := by rfl

@[fun_prop]
theorem measurable_fidelityPDF (d : ℕ) (κ : ℝ) : Measurable (fidelityPDF d κ) := by
  have heq : fidelityPDF d κ = TauCeti.Probability.vonMisesFisherProjectionPDFReal d κ := by
    ext w; exact fidelityPDF_def d κ w
  rw [heq]; exact TauCeti.Probability.measurable_vonMisesFisherProjectionPDFReal d κ

/-- The density `fidelityPDF d κ w` is everywhere nonnegative. -/
theorem fidelityPDF_nonneg (d : ℕ) (κ w : ℝ) : 0 ≤ fidelityPDF d κ w := by
  rw [fidelityPDF_def]
  exact TauCeti.Probability.vonMisesFisherProjectionPDFReal_nonneg d κ w

/-- Outside `(-1, 1)`, `fidelityPDF d κ w` vanishes. -/
theorem fidelityPDF_of_notMem_Ioo {d : ℕ} {κ w : ℝ} (hw : w ∉ Set.Ioo (-1) 1) :
    fidelityPDF d κ w = 0 := by
  rw [fidelityPDF_def]
  exact TauCeti.Probability.vonMisesFisherProjectionPDFReal_of_notMem_Ioo hw

/-- For `2 ≤ d` and `0 ≤ κ`, `fidelityPDF d κ` integrates to `1` over `ℝ`. -/
theorem integral_fidelityPDF_eq_one {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ w, fidelityPDF d κ w = 1 := by
  simp_rw [fidelityPDF_def]
  exact TauCeti.Probability.integral_vonMisesFisherProjectionPDFReal_eq_one hd hκ

/-- Normalization constant $\tilde{C}_d(\kappa) = \left(\int_{-1}^1 e^{\kappa w}
(1 - w^2)^{(d-3)/2}\,dw\right)^{-1}$ of the marginal message-fidelity density. -/
def fidelityNormConst (d : ℕ) (κ : ℝ) : ℝ :=
  (∫ w in Set.Ioo (-1 : ℝ) 1, Real.exp (κ * w) * (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2))⁻¹

theorem fidelityNormConst_def (d : ℕ) (κ : ℝ) :
    fidelityNormConst d κ =
      (∫ w in Set.Ioo (-1 : ℝ) 1, Real.exp (κ * w) * (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2))⁻¹ := by
  rfl

/-- Explicit formula $p_{\kappa, d}(w) = \tilde{C}_d(\kappa) e^{\kappa w} (1 - w^2)^{(d-3)/2}$
for $w \in (-1, 1)$, $d \ge 2$, and $\kappa \ge 0$, together with $\tilde{C}_d(\kappa) > 0$. -/
theorem fidelityPDF_eq_normConst_mul {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < fidelityNormConst d κ ∧
      ∀ w ∈ Set.Ioo (-1 : ℝ) 1,
        fidelityPDF d κ w =
          fidelityNormConst d κ * Real.exp (κ * w) * (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  set D : ℝ := (2 : ℝ) ^ ((d : ℝ) - 2) *
    ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) *
    ∫ y, Real.exp (κ * (-1 + 2 * y)) ∂
      ProbabilityTheory.betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)
  have hmem : ∀ w ∈ Set.Ioo (-1 : ℝ) 1,
      fidelityPDF d κ w = Real.exp (κ * w) * (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2) / D := fun w hw ↦ by
    rw [fidelityPDF_def]
    exact TauCeti.Probability.vonMisesFisherProjectionPDFReal_of_mem hd hκ hw
  have hpos0 : 0 < fidelityPDF d κ 0 := by
    rw [fidelityPDF_def]
    exact (TauCeti.Probability.vonMisesFisherProjectionPDFReal_pos_iff hd hκ 0).mpr (by norm_num)
  have hD_pos : 0 < D := by
    have h0 := hmem 0 (by norm_num)
    simp only [mul_zero, Real.exp_zero, sq, sub_zero, Real.one_rpow, one_mul, one_div] at h0
    exact inv_pos.mp (h0 ▸ hpos0)
  have hint_pdf : ∫ w in Set.Ioo (-1 : ℝ) 1, fidelityPDF d κ w = 1 := by
    rw [← integral_indicator measurableSet_Ioo]
    have heq : (Set.Ioo (-1 : ℝ) 1).indicator (fidelityPDF d κ) = fidelityPDF d κ := by
      ext w; by_cases hw : w ∈ Set.Ioo (-1 : ℝ) 1
      · exact Set.indicator_of_mem hw _
      · rw [Set.indicator_of_notMem hw, fidelityPDF_of_notMem_Ioo hw]
    rw [heq, integral_fidelityPDF_eq_one hd hκ]
  have hint_eq : ∫ w in Set.Ioo (-1 : ℝ) 1,
      Real.exp (κ * w) * (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2) = D := by
    have hcongr : EqOn (fidelityPDF d κ)
        (fun w ↦ D⁻¹ * (Real.exp (κ * w) * (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2)))
        (Set.Ioo (-1 : ℝ) 1) := fun w hw ↦ by rw [hmem w hw, div_eq_inv_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul] at hint_pdf
    have hD_ne : D ≠ 0 := hD_pos.ne'
    field_simp at hint_pdf
    linarith
  refine ⟨by rw [fidelityNormConst_def, hint_eq]; exact inv_pos.mpr hD_pos, fun w hw ↦ ?_⟩
  rw [fidelityNormConst_def, hint_eq, hmem w hw]
  ring

/-- Scalar probability measure on `ℝ` with density `fidelityPDF d κ`. -/
def fidelityMeasure (d : ℕ) (κ : ℝ) : Measure ℝ :=
  volume.withDensity (fun w ↦ ENNReal.ofReal (fidelityPDF d κ w))

theorem fidelityMeasure_def (d : ℕ) (κ : ℝ) :
    fidelityMeasure d κ = volume.withDensity (fun w ↦ ENNReal.ofReal (fidelityPDF d κ w)) := by rfl

/-- For `2 ≤ d` and `0 ≤ κ`, `fidelityMeasure d κ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_fidelityMeasure {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsProbabilityMeasure (fidelityMeasure d κ) := by
  constructor
  rw [fidelityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have heq : (fun w ↦ ENNReal.ofReal (fidelityPDF d κ w)) =
      TauCeti.Probability.vonMisesFisherProjectionPDF d κ := by
    ext w
    rw [fidelityPDF_def, TauCeti.Probability.vonMisesFisherProjectionPDF_eq_ofReal]
  rw [heq]
  exact TauCeti.Probability.lintegral_vonMisesFisherProjectionPDF_eq_one hd hκ

/-- Under `posteriorMeasure m κ` (`2 ≤ d`), the message fidelity `msgFidelity m` has law
`fidelityMeasure d κ` (density `fidelityPDF d κ` with respect to Lebesgue measure). -/
theorem map_msgFidelity_posteriorMeasure {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d) (κ : ℝ) :
    (posteriorMeasure m κ).map (msgFidelity m) = fidelityMeasure d κ := by
  have hd' : 2 ≤ Module.finrank ℝ (FeatureSpace d) := by rw [finrank_featureSpace]; exact hd
  have h := TauCeti.Probability.map_inner_vonMisesFisherMeasure_eq_withDensity hd' m κ
  rw [posteriorMeasure_def, msgFidelity_def, h, finrank_featureSpace, fidelityMeasure_def]
  congr 1; ext w
  rw [fidelityPDF_def, TauCeti.Probability.vonMisesFisherProjectionPDF_eq_ofReal]

/-- Ratio `vmfNormalizer d 0 / vmfNormalizer d κ` expressed as the exponential integral against
`fidelityPDF d 0` for `2 ≤ d`. -/
theorem vmfNormalizer_zero_div_eq_integral_fidelityPDF_zero {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) :
    vmfNormalizer d 0 / vmfNormalizer d κ = ∫ w, Real.exp (κ * w) * fidelityPDF d 0 w := by
  let m := canonicalPole (by omega : 1 ≤ d)
  rw [vmfNormalizer_zero_div_eq_integral_exp m κ]
  simp_rw [← msgFidelity_eq_inner]
  have hmap := map_msgFidelity_posteriorMeasure hd m 0
  rw [posteriorMeasure_zero] at hmap
  have hcont : Continuous (fun w : ℝ ↦ Real.exp (κ * w)) := by fun_prop
  have h1 : (∫ x : FeatureSphere d, Real.exp (κ * msgFidelity m x) ∂priorMeasure d) =
      ∫ w, Real.exp (κ * w) ∂(priorMeasure d).map (msgFidelity m) :=
    (integral_map (measurable_msgFidelity m).aemeasurable hcont.aestronglyMeasurable).symm
  rw [h1, hmap, fidelityMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_fidelityPDF d 0).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (fidelityPDF_nonneg d 0 w), smul_eq_mul, mul_comm]

/-- Surface normalizer identity $C_d(\kappa) = C_{d-1}(0) \tilde{C}_d(\kappa)$ expressed via
`vmfNormalizer d 0 / vmfNormalizer d κ = fidelityNormConst d 0 / fidelityNormConst d κ`. -/
theorem vmfNormalizer_zero_div_eq_fidelityNormConst_div {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) :
    vmfNormalizer d 0 / vmfNormalizer d κ =
      fidelityNormConst d 0 / fidelityNormConst d κ := by
  obtain ⟨_, hC0_mem⟩ := fidelityPDF_eq_normConst_mul hd (κ := 0) le_rfl
  rw [vmfNormalizer_zero_div_eq_integral_fidelityPDF_zero hd κ]
  have hind : (fun w ↦ Real.exp (κ * w) * fidelityPDF d 0 w) =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun w ↦
        fidelityNormConst d 0 * (Real.exp (κ * w) * (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
    ext w; by_cases hw : w ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hw, hC0_mem w hw]; simp [mul_assoc, mul_left_comm, mul_comm]
    · rw [Set.indicator_of_notMem hw, fidelityPDF_of_notMem_Ioo hw, mul_zero]
  rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul]
  have hinv : ∫ w in Set.Ioo (-1 : ℝ) 1,
      Real.exp (κ * w) * (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2) = (fidelityNormConst d κ)⁻¹ := by
    rw [fidelityNormConst_def, inv_inv]
  rw [hinv, div_eq_mul_inv]

/-- For `2 ≤ d` and `0 ≤ κ`, `klDiv (posteriorMeasure m κ) (priorMeasure d)` is finite. -/
theorem klDiv_posteriorMeasure_ne_top {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    InformationTheory.klDiv (posteriorMeasure m κ) (priorMeasure d) ≠ ⊤ := by
  have := isProbabilityMeasure_priorMeasure (by omega : 1 ≤ d)
  have hpost : posteriorMeasure m κ =
      (priorMeasure d).tilted (fun x ↦ κ * msgFidelity m x) := by
    rw [posteriorMeasure_def, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg m hκ,
      TauCeti.Probability.vonMisesFisherNaturalMeasure_def, priorMeasure_def]
    congr 1; ext x; simp [msgFidelity_eq_inner, real_inner_smul_left]
  rw [hpost]
  have hac : (priorMeasure d).tilted (fun x ↦ κ * msgFidelity m x) ≪ priorMeasure d :=
    withDensity_absolutelyContinuous _ _
  have hexp : Integrable (fun x : FeatureSphere d ↦ Real.exp (κ * msgFidelity m x))
      (priorMeasure d) := by
    simp_rw [msgFidelity_eq_inner, ← real_inner_smul_left, priorMeasure_def]
    exact TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure _
  have hllr_prior := llr_tilted_left Measure.AbsolutelyContinuous.rfl hexp
    ((measurable_msgFidelity m).const_mul κ).aemeasurable
  have hllr : llr ((priorMeasure d).tilted (fun x ↦ κ * msgFidelity m x)) (priorMeasure d)
      =ᵐ[(priorMeasure d).tilted (fun x ↦ κ * msgFidelity m x)]
      fun x ↦ κ * msgFidelity m x -
        Real.log (∫ z, Real.exp (κ * msgFidelity m z) ∂priorMeasure d) := by
    filter_upwards [hac.ae_le hllr_prior, hac.ae_le (llr_self (priorMeasure d))] with x hx h0
    rw [hx, h0]; simp
  have := isProbabilityMeasure_tilted hexp
  have hint_rhs : Integrable (fun x : FeatureSphere d ↦ κ * msgFidelity m x -
      Real.log (∫ z, Real.exp (κ * msgFidelity m z) ∂priorMeasure d))
      ((priorMeasure d).tilted (fun x ↦ κ * msgFidelity m x)) := by
    refine (Integrable.of_bound (((measurable_msgFidelity m).const_mul κ).aestronglyMeasurable)
      |κ| (Filter.Eventually.of_forall fun x ↦ ?_)).sub (integrable_const _)
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_of_le_one_right (abs_nonneg κ) (abs_msgFidelity_le_one m x)
  exact InformationTheory.klDiv_ne_top hac ((integrable_congr hllr).mpr hint_rhs)

/-- Real-valued posterior-to-prior KL divergence (`2 ≤ d`, `0 ≤ κ`):
$(D_{\mathrm{KL}}(q_\kappa(\cdot \mid \mathbf{m}) \Vert p)).\mathrm{toReal} = \kappa \mathbb{E}[W] -
\log \frac{C_d(0)}{C_d(\kappa)}$. -/
theorem toReal_klDiv_posteriorMeasure_priorMeasure {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    (InformationTheory.klDiv (posteriorMeasure m κ) (priorMeasure d)).toReal =
      κ * (∫ w, w * fidelityPDF d κ w) - Real.log (vmfNormalizer d 0 / vmfNormalizer d κ) := by
  have := isProbabilityMeasure_priorMeasure (by omega : 1 ≤ d)
  have := isProbabilityMeasure_posteriorMeasure m hκ
  have hpost : posteriorMeasure m κ =
      (priorMeasure d).tilted (fun x ↦ κ * msgFidelity m x) := by
    rw [posteriorMeasure_def, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg m hκ,
      TauCeti.Probability.vonMisesFisherNaturalMeasure_def, priorMeasure_def]
    congr 1; ext x; simp [msgFidelity_eq_inner, real_inner_smul_left]
  have hac_tilt : (priorMeasure d).tilted (fun x ↦ κ * msgFidelity m x) ≪ priorMeasure d :=
    withDensity_absolutelyContinuous _ _
  have hac : posteriorMeasure m κ ≪ priorMeasure d := hpost ▸ hac_tilt
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]
  have hexp : Integrable (fun x : FeatureSphere d ↦ Real.exp (κ * msgFidelity m x))
      (priorMeasure d) := by
    simp_rw [msgFidelity_eq_inner, ← real_inner_smul_left, priorMeasure_def]
    exact TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure _
  have hllr_prior := llr_tilted_left Measure.AbsolutelyContinuous.rfl hexp
    ((measurable_msgFidelity m).const_mul κ).aemeasurable
  have hllr : llr (posteriorMeasure m κ) (priorMeasure d) =ᵐ[posteriorMeasure m κ]
      fun x ↦ κ * msgFidelity m x -
        Real.log (∫ z, Real.exp (κ * msgFidelity m z) ∂priorMeasure d) := by
    rw [hpost]
    filter_upwards [hac_tilt.ae_le hllr_prior, hac_tilt.ae_le (llr_self (priorMeasure d))]
      with x hx h0
    rw [hx, h0]; simp
  have hfid_int : Integrable (msgFidelity m) (posteriorMeasure m κ) :=
    Integrable.of_bound (measurable_msgFidelity m).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_msgFidelity_le_one m x)
  rw [integral_congr_ae hllr, integral_sub (hfid_int.const_mul κ) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hexp_eq : ∫ z, Real.exp (κ * msgFidelity m z) ∂priorMeasure d =
      vmfNormalizer d 0 / vmfNormalizer d κ := by
    simp_rw [msgFidelity_eq_inner]
    exact (vmfNormalizer_zero_div_eq_integral_exp m κ).symm
  rw [hexp_eq]
  congr 2
  have h1 : (∫ x, msgFidelity m x ∂posteriorMeasure m κ) =
      ∫ w, w ∂(posteriorMeasure m κ).map (msgFidelity m) :=
    (integral_map (measurable_msgFidelity m).aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [h1, map_msgFidelity_posteriorMeasure hd m κ, fidelityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_fidelityPDF d κ).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (fidelityPDF_nonneg d κ w), smul_eq_mul, mul_comm]

/-- Explicit formula for the posterior-to-prior KL divergence (`2 ≤ d`, `0 ≤ κ`):
$D_{\mathrm{KL}}(q_\kappa(\cdot \mid \mathbf{m}) \Vert p) = \kappa \mathbb{E}[W] -
\log \frac{C_d(0)}{C_d(\kappa)}$. -/
theorem klDiv_posteriorMeasure_priorMeasure {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    InformationTheory.klDiv (posteriorMeasure m κ) (priorMeasure d) =
      ENNReal.ofReal
        (κ * (∫ w, w * fidelityPDF d κ w) - Real.log (vmfNormalizer d 0 / vmfNormalizer d κ)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_posteriorMeasure_ne_top hd m hκ),
    toReal_klDiv_posteriorMeasure_priorMeasure hd m hκ]

/-- Expected communication KL cost simplification (`2 ≤ d`, `0 ≤ κ`):
$\mathbb{E}_{\mathbf{h}, \mathbf{m}}[D_{\mathrm{KL}}(q_\kappa(\cdot \mid \mathbf{m}) \Vert p)] =
\kappa \mathbb{E}[W] - \log \frac{C_d(0)}{C_d(\kappa)}$. -/
theorem expectedCommKL_eq {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    expectedCommKL d κ =
      κ * (∫ w, w * fidelityPDF d κ w) - Real.log (vmfNormalizer d 0 / vmfNormalizer d κ) := by
  have := isProbabilityMeasure_jointPrefMsgMeasure (by omega : 1 ≤ d) hκ
  rw [expectedCommKL_def]
  simp_rw [toReal_klDiv_posteriorMeasure_priorMeasure hd _ hκ]
  simp

end Papers.arxiv_2605_23944

end
end
