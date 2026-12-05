module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.ConfidenceIntervals
public import Papers.arxiv_2609_28336.SampleStats

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2609_28336.Auxiliary
import Papers.arxiv_2609_28336.ExtremeValues
import Papers.arxiv_2609_28336.RStarDkw

/-!
# Adaptive Confidence Intervals Under Symmetry Constraints

This module formalizes Section 3.2 and Appendix F of Ma, Verchand, Gao, and Samworth
(`arXiv:2609.28336v1`), establishing adaptive coverage and length guarantees for the symmetric
nonparametric confidence interval $\widehat{\mathrm{CI}}_{n,\alpha}^{(\mathrm{Sym})}$:

- `qSym`, `ciSym`: the quantile threshold $q_{n,\alpha}^{\mathrm{Sym}} = 1/2 +
  \sqrt{\log(4/\alpha)/(2n)}$ and confidence interval
  $[Q_n^+(q_{n,\alpha}^{\mathrm{Sym}}),\, Q_n^-(q_{n,\alpha}^{\mathrm{Sym}})]$.
- `pSymDensity`, `measureFromDensity`: symmetric Lebesgue probability densities positive and
  continuous at their center of symmetry $\theta$, together with their induced probability
  measures, reflection invariance, half-line mass identities, local density lower bounds, and
  canonical Gaussian witness (`gaussianPDFReal_pSymDensity`).
- `thm_symmetric_coverage`, `thm_symmetric_coverage_density`: finite-sample $(1-\alpha)$-coverage
  of `ciSym` for symmetric atom-free distributions and symmetric densities.
- `thm_symmetric_length`, `thm_symmetric_length_asymp`, `thm_symmetric`: Theorem `thm:symmetric`,
  combining $(1-\alpha)$-coverage and $(1-\alpha/2)$-high-probability length bounds of order
  $f(\theta)^{-1}(n^{-1/2} + \epsilon_1 + \epsilon_2)$ under small contamination.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Quantile Threshold, Confidence Interval, and Symmetric Density Class -/

section Definitions

/-- Quantile threshold $q_{n,\alpha}^{\mathrm{Sym}} = \frac{1}{2} +
\sqrt{\frac{\log(4/\alpha)}{2n}}$ for the symmetric nonparametric confidence interval. -/
def qSym (n : ℕ) (α : ℝ) : ℝ :=
  1 / 2 + Real.sqrt (Real.log (4 / α) / (2 * n))

lemma qSym_def (n : ℕ) (α : ℝ) :
    qSym n α = 1 / 2 + Real.sqrt (Real.log (4 / α) / (2 * n)) := by
  unfold qSym; rfl

lemma half_le_qSym (n : ℕ) (α : ℝ) : 1 / 2 ≤ qSym n α := by
  rw [qSym_def]
  linarith [Real.sqrt_nonneg (Real.log (4 / α) / (2 * n))]

lemma qSym_pos (n : ℕ) (α : ℝ) : 0 < qSym n α := by
  linarith [half_le_qSym n α]

/-- Symmetric nonparametric confidence interval
$\widehat{\mathrm{CI}}_{n,\alpha}^{(\mathrm{Sym})} = [Q_n^+(q_{n,\alpha}^{\mathrm{Sym}}),\,
Q_n^-(q_{n,\alpha}^{\mathrm{Sym}})]$ (`sec:adaptation-shape`). -/
def ciSym (n : ℕ) (α : ℝ) : ConfidenceInterval n where
  lower z := QnPlus z (qSym n α)
  upper z := QnMinus z (qSym n α)
  measurable_lower := measurable_QnPlus (qSym_pos n α).le
  measurable_upper := measurable_QnMinus (qSym_pos n α)

lemma ciSym_def (n : ℕ) (α : ℝ) :
    ciSym n α =
      { lower := fun z ↦ QnPlus z (qSym n α)
        upper := fun z ↦ QnMinus z (qSym n α)
        measurable_lower := measurable_QnPlus (qSym_pos n α).le
        measurable_upper := measurable_QnMinus (qSym_pos n α) } := by
  unfold ciSym; rfl

@[simp]
lemma ciSym_lower (n : ℕ) (α : ℝ) (z : Fin n → RStar) :
    (ciSym n α).lower z = QnPlus z (qSym n α) := by
  unfold ciSym; rfl

@[simp]
lemma ciSym_upper (n : ℕ) (α : ℝ) (z : Fin n → RStar) :
    (ciSym n α).upper z = QnMinus z (qSym n α) := by
  unfold ciSym; rfl

lemma ciSym_lower_le_upper (n : ℕ) (α : ℝ) (z : Fin n → RStar) :
    (ciSym n α).lower z ≤ (ciSym n α).upper z := by
  rw [ciSym_lower, ciSym_upper]
  exact QnPlus_le_QnMinus (qSym_pos n α) (half_le_qSym n α)

/-- Lebesgue probability density `f` symmetric about `θ`, positive and continuous at `θ`. -/
def pSymDensity (θ : ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x : ℝ, 0 ≤ f x) ∧ (∫⁻ x : ℝ, ENNReal.ofReal (f x)) = 1 ∧
    (∀ x : ℝ, f (2 * θ - x) = f x) ∧ 0 < f θ ∧ ContinuousAt f θ

lemma pSymDensity_def (θ : ℝ) (f : ℝ → ℝ) :
    pSymDensity θ f =
      (Measurable f ∧ (∀ x : ℝ, 0 ≤ f x) ∧ (∫⁻ x : ℝ, ENNReal.ofReal (f x)) = 1 ∧
        (∀ x : ℝ, f (2 * θ - x) = f x) ∧ 0 < f θ ∧ ContinuousAt f θ) := by
  unfold pSymDensity; rfl

/-- Measure on `ℝ` with Lebesgue density `x ↦ ENNReal.ofReal (f x)`. -/
def measureFromDensity (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (f x)

lemma measureFromDensity_def (f : ℝ → ℝ) :
    measureFromDensity f = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  unfold measureFromDensity; rfl

end Definitions

/-! ### Symmetry, Half-Line Masses, and Local Density Lower Bounds -/

section SymmetricMeasures

lemma isProbabilityMeasure_measureFromDensity {θ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f) :
    IsProbabilityMeasure (measureFromDensity f) := by
  rw [pSymDensity_def] at hf
  refine ⟨?_⟩
  rw [measureFromDensity_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hf.2.2.1

lemma measureFromDensity_singleton (f : ℝ → ℝ) (θ : ℝ) :
    measureFromDensity f {θ} = 0 := by
  rw [measureFromDensity_def, withDensity_apply _ (MeasurableSet.singleton θ)]
  exact setLIntegral_measure_zero {θ} _ Real.volume_singleton

lemma measureFromDensity_map_reflect {θ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f) :
    (measureFromDensity f).map (fun x ↦ 2 * θ - x) = measureFromDensity f := by
  rw [pSymDensity_def] at hf
  rcases hf with ⟨hf_meas, -, -, hf_sym, -, -⟩
  let refl : ℝ → ℝ := fun x ↦ 2 * θ - x
  have hrefl_meas : Measurable refl := measurable_const.sub measurable_id
  have hvol_map : volume.map refl = volume := Measure.map_sub_left_eq_self volume (2 * θ)
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hrefl_meas hB, measureFromDensity_def,
    withDensity_apply _ (hrefl_meas hB), withDensity_apply _ hB,
    ← lintegral_indicator (hrefl_meas hB), ← lintegral_indicator hB]
  have hcomp : ∀ x : ℝ, Set.indicator (refl ⁻¹' B) (fun x ↦ ENNReal.ofReal (f x)) x =
      Set.indicator B (fun y ↦ ENNReal.ofReal (f y)) (refl x) := fun x ↦ by
    by_cases hx : refl x ∈ B
    · have hpre : x ∈ refl ⁻¹' B := hx
      simp only [Set.indicator_of_mem hpre, Set.indicator_of_mem hx, refl, hf_sym x]
    · have hpre : x ∉ refl ⁻¹' B := hx
      simp only [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hx]
  simp_rw [hcomp]
  rw [← lintegral_map (hf_meas.ennreal_ofReal.indicator hB) hrefl_meas, hvol_map]

/-- Any probability measure symmetric about `θ` with no atom at `θ` assigns mass `1/2` to all
four half-lines bounded by `θ`. -/
lemma symmetric_measure_halves {θ : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hsym : P.map (fun x ↦ 2 * θ - x) = P) (hatom : P {θ} = 0) :
    P (Set.Iio θ) = ENNReal.ofReal (1 / 2) ∧ P (Set.Iic θ) = ENNReal.ofReal (1 / 2) ∧
      P (Set.Ioi θ) = ENNReal.ofReal (1 / 2) ∧ P (Set.Ici θ) = ENNReal.ofReal (1 / 2) := by
  have hrefl_meas : Measurable fun x : ℝ ↦ 2 * θ - x := measurable_const.sub measurable_id
  have hpre : (fun x : ℝ ↦ 2 * θ - x) ⁻¹' Set.Ioi θ = Set.Iio θ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have heq : P (Set.Iio θ) = P (Set.Ioi θ) := by
    rw [← hpre, ← Measure.map_apply hrefl_meas measurableSet_Ioi, hsym]
  have hunion : Set.Iio θ ∪ Set.Ioi θ = ({θ} : Set ℝ)ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  have hdisj : Disjoint (Set.Iio θ) (Set.Ioi θ) := by
    rw [Set.disjoint_iff]
    intro x ⟨h1, h2⟩
    exact absurd (lt_trans h1 h2) (lt_irrefl x)
  have hsum : P (Set.Iio θ) + P (Set.Ioi θ) = 1 := by
    rw [← measure_union hdisj measurableSet_Ioi, hunion,
      prob_compl_eq_one_sub (MeasurableSet.singleton θ), hatom, tsub_zero]
  have htwo : 2 * P (Set.Ioi θ) = 1 := by
    calc
      2 * P (Set.Ioi θ) = P (Set.Ioi θ) + P (Set.Ioi θ) := two_mul _
      _ = P (Set.Iio θ) + P (Set.Ioi θ) := by rw [heq]
      _ = 1 := hsum
  have hIoi : P (Set.Ioi θ) = ENNReal.ofReal (1 / 2) := by
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have h1 : P (Set.Ioi θ) = (2 : ℝ≥0∞)⁻¹ := by
      calc
        P (Set.Ioi θ) = (2 : ℝ≥0∞)⁻¹ * (2 * P (Set.Ioi θ)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2top, one_mul]
        _ = (2 : ℝ≥0∞)⁻¹ := by rw [htwo, mul_one]
    rw [h1, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hIio : P (Set.Iio θ) = ENNReal.ofReal (1 / 2) := heq.trans hIoi
  have hIic : P (Set.Iic θ) = ENNReal.ofReal (1 / 2) := by
    have hdisj1 : Disjoint (Set.Iio θ) {θ} := by
      rw [Set.disjoint_singleton_right]
      exact lt_irrefl θ
    have hu1 : Set.Iio θ ∪ {θ} = Set.Iic θ := Set.Iio_union_right
    rw [← hu1, measure_union hdisj1 (MeasurableSet.singleton θ), hIio, hatom, add_zero]
  have hIci : P (Set.Ici θ) = ENNReal.ofReal (1 / 2) := by
    have hdisj2 : Disjoint ({θ} : Set ℝ) (Set.Ioi θ) := by
      rw [Set.disjoint_singleton_left]
      exact lt_irrefl θ
    have hu2 : {θ} ∪ Set.Ioi θ = Set.Ici θ := by
      rw [Set.union_comm]
      exact Set.Ioi_union_left
    rw [← hu2, measure_union hdisj2 measurableSet_Ioi, hatom, zero_add, hIoi]
  exact ⟨hIio, hIic, hIoi, hIci⟩

lemma measureFromDensity_halves {θ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f) :
    measureFromDensity f (Set.Iio θ) = ENNReal.ofReal (1 / 2) ∧
      measureFromDensity f (Set.Iic θ) = ENNReal.ofReal (1 / 2) ∧
      measureFromDensity f (Set.Ioi θ) = ENNReal.ofReal (1 / 2) ∧
      measureFromDensity f (Set.Ici θ) = ENNReal.ofReal (1 / 2) := by
  have : IsProbabilityMeasure (measureFromDensity f) :=
    isProbabilityMeasure_measureFromDensity hf
  exact symmetric_measure_halves (measureFromDensity_map_reflect hf)
    (measureFromDensity_singleton f θ)

/-- When an integrable probability distribution is symmetric about `θ`, its mean equals `θ`. -/
lemma symmetric_measure_integral_eq {θ : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hsym : P.map (fun x ↦ 2 * θ - x) = P) (hint : Integrable id P) :
    (∫ x : ℝ, x ∂P) = θ := by
  have hrefl_meas : Measurable fun x : ℝ ↦ 2 * θ - x := measurable_const.sub measurable_id
  have hid_eq : (∫ x : ℝ, x ∂P) = ∫ x : ℝ, (2 * θ - x) ∂P := by
    calc
      (∫ x : ℝ, x ∂P) = ∫ x : ℝ, x ∂(P.map fun y ↦ 2 * θ - y) := by rw [hsym]
      _ = ∫ y : ℝ, (2 * θ - y) ∂P :=
          integral_map hrefl_meas.aemeasurable aestronglyMeasurable_id
  have hsub : (∫ x : ℝ, (2 * θ - x) ∂P) = 2 * θ - ∫ x : ℝ, x ∂P := by
    have hint' : Integrable (fun x : ℝ ↦ x) P := hint
    rw [integral_sub (integrable_const (2 * θ)) hint', integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  linarith [hid_eq, hsub]

private lemma exists_density_lower_bound {θ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x ∈ Set.Icc (θ - c₁) (θ + c₁), f θ / 2 ≤ f x := by
  rw [pSymDensity_def] at hf
  rcases hf with ⟨-, -, -, -, hf_pos, hf_cont⟩
  have hnhds : Set.Ioi (f θ / 2) ∈ 𝓝 (f θ) := Ioi_mem_nhds (by linarith)
  have hev : ∀ᶠ x in 𝓝 θ, f θ / 2 < f x := hf_cont.eventually hnhds
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨r, hr_pos, hr⟩
  refine ⟨r / 2, half_pos hr_pos, fun x hx ↦ ?_⟩
  have hdist : dist x θ < r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  exact (hr hdist).le

lemma measureFromDensity_Iic_add_ge {θ c₁ δ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f)
    (hloc : ∀ x ∈ Set.Icc (θ - c₁) (θ + c₁), f θ / 2 ≤ f x)
    (hδ0 : 0 ≤ δ) (hδc : δ ≤ c₁) :
    ENNReal.ofReal (1 / 2 + (f θ / 2) * δ) ≤ measureFromDensity f (Set.Iic (θ + δ)) := by
  have hhalf : measureFromDensity f (Set.Iic θ) = ENNReal.ofReal (1 / 2) :=
    (measureFromDensity_halves hf).2.1
  have hf_pos : 0 < f θ := (pSymDensity_def θ f ▸ hf).2.2.2.2.1
  have hu : Set.Iic θ ∪ Set.Ioc θ (θ + δ) = Set.Iic (θ + δ) :=
    Set.Iic_union_Ioc_eq_Iic (by linarith)
  have hdisj : Disjoint (Set.Iic θ) (Set.Ioc θ (θ + δ)) := by
    rw [Set.disjoint_iff]
    intro x ⟨h1, h2⟩
    exact absurd h2.1 (not_lt.mpr h1)
  rw [← hu, measure_union hdisj measurableSet_Ioc, hhalf,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  rw [measureFromDensity_def, withDensity_apply _ measurableSet_Ioc]
  have hmono :
      ∫⁻ _ in Set.Ioc θ (θ + δ), ENNReal.ofReal (f θ / 2) ≤
        ∫⁻ x in Set.Ioc θ (θ + δ), ENNReal.ofReal (f x) := by
    refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
    exact ENNReal.ofReal_le_ofReal (hloc x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine le_trans ?_ hmono
  rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left,
    ← ENNReal.ofReal_mul (by positivity)]

lemma measureFromDensity_Ioi_sub_ge {θ c₁ δ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f)
    (hloc : ∀ x ∈ Set.Icc (θ - c₁) (θ + c₁), f θ / 2 ≤ f x)
    (hδ0 : 0 ≤ δ) (hδc : δ ≤ c₁) :
    ENNReal.ofReal (1 / 2 + (f θ / 2) * δ) ≤ measureFromDensity f (Set.Ioi (θ - δ)) := by
  have hhalf : measureFromDensity f (Set.Ioi θ) = ENNReal.ofReal (1 / 2) :=
    (measureFromDensity_halves hf).2.2.1
  have hf_pos : 0 < f θ := (pSymDensity_def θ f ▸ hf).2.2.2.2.1
  have hu : Set.Ioc (θ - δ) θ ∪ Set.Ioi θ = Set.Ioi (θ - δ) :=
    Set.Ioc_union_Ioi_eq_Ioi (by linarith)
  have hdisj : Disjoint (Set.Ioc (θ - δ) θ) (Set.Ioi θ) := by
    rw [Set.disjoint_iff]
    intro x ⟨h1, h2⟩
    exact absurd h2 (not_lt.mpr h1.2)
  rw [← hu, measure_union hdisj measurableSet_Ioi, hhalf, add_comm,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  rw [measureFromDensity_def, withDensity_apply _ measurableSet_Ioc]
  have hmono :
      ∫⁻ _ in Set.Ioc (θ - δ) θ, ENNReal.ofReal (f θ / 2) ≤
        ∫⁻ x in Set.Ioc (θ - δ) θ, ENNReal.ofReal (f x) := by
    refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
    exact ENNReal.ofReal_le_ofReal (hloc x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine le_trans ?_ hmono
  rw [setLIntegral_const, Real.volume_Ioc, sub_sub_cancel,
    ← ENNReal.ofReal_mul (by positivity)]

/-- Non-vacuity witness: every nondegenerate Gaussian density `N(θ, σ^2)` (`0 < σ`) belongs to
`pSymDensity θ` and induces `normalDist θ σ`. -/
lemma gaussianPDFReal_pSymDensity (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    pSymDensity θ (gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  change pSymDensity θ (gaussianPDFReal θ v)
  rw [pSymDensity_def]
  refine ⟨measurable_gaussianPDFReal θ v, gaussianPDFReal_nonneg θ v, ?_, ?_,
    gaussianPDFReal_pos θ v θ hv, ?_⟩
  · have heq : (fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal θ v x)) = gaussianPDF θ v := by
      ext x
      rfl
    rw [heq]
    exact lintegral_gaussianPDF_eq_one θ hv
  · intro x
    rw [gaussianPDFReal_def]
    dsimp only
    congr 3
    ring
  · have hcont : Continuous (gaussianPDFReal θ v) := by
      rw [gaussianPDFReal_def]
      fun_prop
    exact hcont.continuousAt

lemma measureFromDensity_gaussianPDFReal (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    measureFromDensity (gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩) = normalDist θ σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  rw [measureFromDensity_def, normalDist_def, gaussianReal_of_var_ne_zero θ hv]
  rfl

end SymmetricMeasures

/-! ### Main Theorem (`thm:symmetric`): Coverage and Length Guarantees -/

section SymmetricCI

private lemma exp_neg_two_mul_sq_sym {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Real.exp (-2 * (n : ℝ) * (Real.sqrt (Real.log (4 / α) / (2 * n))) ^ 2) = α / 4 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h4_ge : (1 : ℝ) ≤ 4 / α := by
    rw [le_div_iff₀ hα0]
    linarith
  have hlog_nn : 0 ≤ Real.log (4 / α) := Real.log_nonneg h4_ge
  have hsq : (Real.sqrt (Real.log (4 / α) / (2 * n))) ^ 2 = Real.log (4 / α) / (2 * n) :=
    Real.sq_sqrt (div_nonneg hlog_nn (by positivity))
  rw [hsq]
  have hmul : -2 * (n : ℝ) * (Real.log (4 / α) / (2 * n)) = -Real.log (4 / α) := by
    field_simp [hn_pos.ne']
  rw [hmul, Real.exp_neg, Real.exp_log (by positivity), inv_div]

private lemma ofReal_one_sub_le_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    {r : ℝ} (hr0 : 0 ≤ r) (hcompl : μ sᶜ ≤ ENNReal.ofReal r) :
    ENNReal.ofReal (1 - r) ≤ μ s := by
  have hs_eq : μ s = 1 - μ sᶜ := by
    have h1 := prob_compl_eq_one_sub (μ := μ) hs.compl
    simpa only [compl_compl] using h1
  rw [hs_eq, ENNReal.ofReal_sub 1 hr0, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hcompl 1

/-- Coverage part of Theorem `thm:symmetric` (`main.tex:715`): for any probability distribution `P`
symmetric about `θ` with `P {θ} = 0`, `1 ≤ n`, `α ∈ (0, 1]`,
`ε₁ + ε₂ ≤ 1 - 4 * logb 2 (8 / α) / n`, and `M ∈ realisableModel P ε₁ ε₂`,
`ciSym n α` covers `θ` with probability at least `1 - α`. -/
theorem thm_symmetric_coverage {n : ℕ} (hn : 1 ≤ n) {α ε₁ ε₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
    {θ : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hsym : P.map (fun x ↦ 2 * θ - x) = P) (hatom : P {θ} = 0)
    {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂) :
    ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciSym n α).set z} := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  obtain ⟨h1, h2, h12m, -⟩ := realisableModel_def P ε₁ ε₂ ▸ hM
  have hbounds := ((mem_realisableModel_iff_measure P h1 h2 h12m).mp hM).2
  obtain ⟨hIio, hIic, hIoi, -⟩ := symmetric_measure_halves hsym hatom
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let t : ℝ := Real.sqrt (Real.log (4 / α) / (2 * n))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hq_eq : qSym n α = 1 / 2 + t := qSym_def n α
  have hM_Iic : M.real (RStar.ofReal '' Set.Iic θ) ≤ 1 / 2 := by
    have hle : M (RStar.ofReal '' Set.Iic θ) ≤ ENNReal.ofReal (1 / 2) := by
      calc
        M (RStar.ofReal '' Set.Iic θ)
          ≤ ENNReal.ofReal (1 - ε₁) * P (Set.Iic θ) := (hbounds (Set.Iic θ) measurableSet_Iic).2
        _ = ENNReal.ofReal (1 - ε₁) * ENNReal.ofReal (1 / 2) := by rw [hIic]
        _ ≤ 1 * ENNReal.ofReal (1 / 2) := by
            gcongr
            exact ENNReal.ofReal_le_one.mpr (by linarith)
        _ = ENNReal.ofReal (1 / 2) := one_mul _
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle
  have hM_Ioi : M.real (RStar.ofReal '' Set.Ioi θ) ≤ 1 / 2 := by
    have hle : M (RStar.ofReal '' Set.Ioi θ) ≤ ENNReal.ofReal (1 / 2) := by
      calc
        M (RStar.ofReal '' Set.Ioi θ)
          ≤ ENNReal.ofReal (1 - ε₁) * P (Set.Ioi θ) := (hbounds (Set.Ioi θ) measurableSet_Ioi).2
        _ = ENNReal.ofReal (1 - ε₁) * ENNReal.ofReal (1 / 2) := by rw [hIoi]
        _ ≤ 1 * ENNReal.ofReal (1 / 2) := by
            gcongr
            exact ENNReal.ofReal_le_one.mpr (by linarith)
        _ = ENNReal.ofReal (1 / 2) := one_mul _
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle
  have hcdf_bad : μ {z | qSym n α ≤ empCdf z θ} ≤ ENNReal.ofReal (α / 4) := by
    have hsub : {z : Fin n → RStar | qSym n α ≤ empCdf z θ} ⊆
        {z | ∃ u : ℝ, t ≤ empCdf z u - M.real (RStar.ofReal '' Set.Iic u)} := fun z hz ↦
      ⟨θ, by linarith [show qSym n α ≤ empCdf z θ from hz, hq_eq, hM_Iic]⟩
    have hreal : μ.real {z | qSym n α ≤ empCdf z θ} ≤ α / 4 := by
      calc
        μ.real {z | qSym n α ≤ empCdf z θ}
          ≤ μ.real {z | ∃ u : ℝ, t ≤ empCdf z u - M.real (RStar.ofReal '' Set.Iic u)} :=
            measureReal_mono hsub
        _ ≤ Real.exp (-2 * (n : ℝ) * t ^ 2) := (dkw_rStar_one_sided_cdf hn M ht0).1
        _ = α / 4 := exp_neg_two_mul_sq_sym hn hα0 hα1
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsurv_bad : μ {z | qSym n α < empSurv z θ} ≤ ENNReal.ofReal (α / 4) := by
    have hsub : {z : Fin n → RStar | qSym n α < empSurv z θ} ⊆
        {z | ∃ u : ℝ, t ≤ empSurv z u - M.real (RStar.ofReal '' Set.Ioi u)} := fun z hz ↦
      ⟨θ, by linarith [show qSym n α < empSurv z θ from hz, hq_eq, hM_Ioi]⟩
    have hreal : μ.real {z | qSym n α < empSurv z θ} ≤ α / 4 := by
      calc
        μ.real {z | qSym n α < empSurv z θ}
          ≤ μ.real {z | ∃ u : ℝ, t ≤ empSurv z u - M.real (RStar.ofReal '' Set.Ioi u)} :=
            measureReal_mono hsub
        _ ≤ Real.exp (-2 * (n : ℝ) * t ^ 2) := (dkw_rStar_one_sided_surv hn M ht0).1
        _ = α / 4 := exp_neg_two_mul_sq_sym hn hα0 hα1
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  have hzmax_bad : μ {z | Zmax z ≤ (θ : EReal)} ≤ ENNReal.ofReal (α / 4) :=
    realisableModel_Zmax_le_theta hn hα0 hα1 hM h12 hIoi.ge
  have hzmin_bad : μ {z | (θ : EReal) < Zmin z} ≤ ENNReal.ofReal (α / 4) := by
    have hzmin_sub : {z : Fin n → RStar | (θ : EReal) < Zmin z} ⊆ {z | (θ : EReal) ≤ Zmin z} :=
      fun _ hz ↦ (show (θ : EReal) < Zmin _ from hz).le
    exact (measure_mono hzmin_sub).trans
      (realisableModel_Zmin_ge_theta hn hα0 hα1 hM h12 hIio.ge)
  have hupper_bad : μ {z | QnMinus z (qSym n α) ≤ (θ : EReal)} ≤ ENNReal.ofReal (α / 2) := by
    calc
      μ {z | QnMinus z (qSym n α) ≤ (θ : EReal)}
        ≤ μ {z | qSym n α ≤ empCdf z θ} + μ {z | Zmax z ≤ (θ : EReal)} :=
          (empirical_quantile_property_lower μ θ (qSym_pos n α)).2
      _ ≤ ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 4) := add_le_add hcdf_bad hzmax_bad
      _ = ENNReal.ofReal (α / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hlower_bad : μ {z | (θ : EReal) < QnPlus z (qSym n α)} ≤ ENNReal.ofReal (α / 2) := by
    calc
      μ {z | (θ : EReal) < QnPlus z (qSym n α)}
        ≤ μ {z | qSym n α < empSurv z θ} + μ {z | (θ : EReal) < Zmin z} :=
          (empirical_quantile_property_upper μ θ (qSym_pos n α).le).2
      _ ≤ ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 4) := add_le_add hsurv_bad hzmin_bad
      _ = ENNReal.ofReal (α / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hcompl_sub : ({z : Fin n → RStar | θ ∈ (ciSym n α).set z})ᶜ ⊆
      {z | (θ : EReal) < QnPlus z (qSym n α)} ∪ {z | QnMinus z (qSym n α) ≤ (θ : EReal)} := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ConfidenceInterval.mem_set_iff, ciSym_lower,
      ciSym_upper, not_and_or, not_le] at hz
    rcases hz with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr hgt.le
  have hcompl_le : μ ({z : Fin n → RStar | θ ∈ (ciSym n α).set z})ᶜ ≤ ENNReal.ofReal α := by
    calc
      μ ({z : Fin n → RStar | θ ∈ (ciSym n α).set z})ᶜ
        ≤ μ {z | (θ : EReal) < QnPlus z (qSym n α)} +
            μ {z | QnMinus z (qSym n α) ≤ (θ : EReal)} :=
          (measure_mono hcompl_sub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add hlower_bad hupper_bad
      _ = ENNReal.ofReal α := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact ofReal_one_sub_le_of_compl_le ((ciSym n α).measurableSet_mem θ) hα0.le hcompl_le

/-- Specialization of `thm_symmetric_coverage` to a symmetric Lebesgue density `pSymDensity θ f`. -/
theorem thm_symmetric_coverage_density {n : ℕ} (hn : 1 ≤ n) {α ε₁ ε₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (h12 : ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
    {θ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f)
    {M : Measure RStar} (hM : M ∈ realisableModel (measureFromDensity f) ε₁ ε₂) :
    ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciSym n α).set z} := by
  have : IsProbabilityMeasure (measureFromDensity f) :=
    isProbabilityMeasure_measureFromDensity hf
  exact thm_symmetric_coverage hn hα0 hα1 h12
    (measureFromDensity_map_reflect hf) (measureFromDensity_singleton f θ) hM

/-- Length part of Theorem `thm:symmetric` (`main.tex:718–722` & Appendix F `main.tex:2338–2360`):
for a symmetric Lebesgue density `f` positive and continuous at `θ` and `α ∈ (0, 1]`, there exist
`c ∈ (0, 1/2)` and `C > 0` depending only on `f` and `α` such that for all `n ≥ C`,
`ε₁ + ε₂ ≤ c`, and `M ∈ realisableModel (measureFromDensity f) ε₁ ε₂`,
`|(ciSym n α)(Z)| ≤ (4 / f θ) * (2 * √(log(4/α)/(2n)) + ε₁ + ε₂)` with probability at least
`1 - α/2`. -/
theorem thm_symmetric_length {θ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ c ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, C ≤ (n : ℝ) →
      ∀ ε₁ ε₂ : ℝ, ε₁ + ε₂ ≤ c →
      ∀ M ∈ realisableModel (measureFromDensity f) ε₁ ε₂,
        ENNReal.ofReal (1 - α / 2) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | (ciSym n α).length z ≤
              ENNReal.ofReal ((4 / f θ) *
                (2 * Real.sqrt (Real.log (4 / α) / (2 * n)) + ε₁ + ε₂))} := by
  have : IsProbabilityMeasure (measureFromDensity f) :=
    isProbabilityMeasure_measureFromDensity hf
  have hf_pos : 0 < f θ := (pSymDensity_def θ f ▸ hf).2.2.2.2.1
  obtain ⟨c₁, hc₁_pos, hloc⟩ := exists_density_lower_bound hf
  let C₁ : ℝ := 2 / f θ
  have hC₁_pos : 0 < C₁ := div_pos two_pos hf_pos
  let c : ℝ := min (c₁ / (2 * C₁)) (1 / 4)
  have hc_pos : 0 < c := lt_min (div_pos hc₁_pos (mul_pos two_pos hC₁_pos)) (by norm_num)
  have hc_le_quarter : c ≤ 1 / 4 := min_le_right _ _
  have hc_lt_half : c < 1 / 2 := lt_of_le_of_lt hc_le_quarter (by norm_num)
  let C : ℝ := max 1 (2 * Real.log (4 / α) / c ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, ⟨hc_pos, hc_lt_half⟩, C, hC_pos, fun n hnC ε₁ ε₂ hεc M hM ↦ ?_⟩
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hnC
  have hn : 1 ≤ n := by exact_mod_cast hn1_real
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨h1, h2, h12m, -⟩ := realisableModel_def (measureFromDensity f) ε₁ ε₂ ▸ hM
  have hbounds := ((mem_realisableModel_iff_measure (measureFromDensity f) h1 h2 h12m).mp hM).2
  let t : ℝ := Real.sqrt (Real.log (4 / α) / (2 * n))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hlog_nn : 0 ≤ Real.log (4 / α) :=
    Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  have h2t_le_c : 2 * t ≤ c := by
    have hsq_le : (2 * t) ^ 2 ≤ c ^ 2 := by
      have htsq : t ^ 2 = Real.log (4 / α) / (2 * n) :=
        Real.sq_sqrt (div_nonneg hlog_nn (by positivity))
      have hCn : 2 * Real.log (4 / α) / c ^ 2 ≤ (n : ℝ) := (le_max_right _ _).trans hnC
      have hmul : 2 * Real.log (4 / α) ≤ (n : ℝ) * c ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hc_pos)).mp hCn
      calc
        (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        _ = 4 * (Real.log (4 / α) / (2 * n)) := by rw [htsq]
        _ = (2 * Real.log (4 / α)) / n := by field_simp [hn_pos.ne']; ring
        _ ≤ ((n : ℝ) * c ^ 2) / n := div_le_div_of_nonneg_right hmul hn_pos.le
        _ = c ^ 2 := mul_div_cancel_left₀ (c ^ 2) hn_pos.ne'
    nlinarith [sq_nonneg (2 * t - c)]
  have hsum_le_half : 2 * t + (ε₁ + ε₂) ≤ 1 / 2 := by linarith
  let δ : ℝ := C₁ * (2 * t + ε₁ + ε₂)
  have hδ0 : 0 ≤ δ := mul_nonneg hC₁_pos.le (by linarith)
  have hδ_le_c1 : δ ≤ c₁ := by
    have hc_le : c ≤ c₁ / (2 * C₁) := min_le_left _ _
    have h2c : 2 * C₁ * c ≤ c₁ := by
      have h := (le_div_iff₀ (mul_pos two_pos hC₁_pos)).mp hc_le
      linarith
    have h2te : 2 * t + ε₁ + ε₂ ≤ 2 * c := by linarith
    calc
      δ = C₁ * (2 * t + ε₁ + ε₂) := rfl
      _ ≤ C₁ * (2 * c) := mul_le_mul_of_nonneg_left h2te hC₁_pos.le
      _ = 2 * C₁ * c := by ring
      _ ≤ c₁ := h2c
  have hfδ : (f θ / 2) * δ = 2 * t + ε₁ + ε₂ := by
    dsimp [δ, C₁]
    field_simp [hf_pos.ne']
  have hprod_ge : 1 / 2 + 2 * t ≤ (1 - ε₁ - ε₂) * (1 / 2 + (2 * t + ε₁ + ε₂)) := by
    have halg :
        (1 - ε₁ - ε₂) * (1 / 2 + (2 * t + ε₁ + ε₂)) - (1 / 2 + 2 * t) =
          (ε₁ + ε₂) * (1 / 2 - (2 * t + (ε₁ + ε₂))) := by ring
    have hnn : 0 ≤ (ε₁ + ε₂) * (1 / 2 - (2 * t + (ε₁ + ε₂))) :=
      mul_nonneg (add_nonneg h1 h2) (by linarith)
    linarith
  let θ' : ℝ := θ + δ
  let θ'' : ℝ := θ - δ
  have hM_Iic_ge : 1 / 2 + 2 * t ≤ M.real (RStar.ofReal '' Set.Iic θ') := by
    have hP_ge : ENNReal.ofReal (1 / 2 + (2 * t + ε₁ + ε₂)) ≤
        measureFromDensity f (Set.Iic θ') := by
      have h := measureFromDensity_Iic_add_ge hf hloc hδ0 hδ_le_c1
      rwa [hfδ] at h
    have hM_ge : ENNReal.ofReal (1 / 2 + 2 * t) ≤ M (RStar.ofReal '' Set.Iic θ') := by
      calc
        ENNReal.ofReal (1 / 2 + 2 * t)
          ≤ ENNReal.ofReal ((1 - ε₁ - ε₂) * (1 / 2 + (2 * t + ε₁ + ε₂))) :=
            ENNReal.ofReal_le_ofReal hprod_ge
        _ = ENNReal.ofReal (1 - ε₁ - ε₂) * ENNReal.ofReal (1 / 2 + (2 * t + ε₁ + ε₂)) :=
            ENNReal.ofReal_mul (by linarith)
        _ ≤ ENNReal.ofReal (1 - ε₁ - ε₂) * measureFromDensity f (Set.Iic θ') := by gcongr
        _ ≤ M (RStar.ofReal '' Set.Iic θ') := (hbounds (Set.Iic θ') measurableSet_Iic).1
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top M _)).mp hM_ge
  have hM_Ioi_ge : 1 / 2 + 2 * t ≤ M.real (RStar.ofReal '' Set.Ioi θ'') := by
    have hP_ge : ENNReal.ofReal (1 / 2 + (2 * t + ε₁ + ε₂)) ≤
        measureFromDensity f (Set.Ioi θ'') := by
      have h := measureFromDensity_Ioi_sub_ge hf hloc hδ0 hδ_le_c1
      rwa [hfδ] at h
    have hM_ge : ENNReal.ofReal (1 / 2 + 2 * t) ≤ M (RStar.ofReal '' Set.Ioi θ'') := by
      calc
        ENNReal.ofReal (1 / 2 + 2 * t)
          ≤ ENNReal.ofReal ((1 - ε₁ - ε₂) * (1 / 2 + (2 * t + ε₁ + ε₂))) :=
            ENNReal.ofReal_le_ofReal hprod_ge
        _ = ENNReal.ofReal (1 - ε₁ - ε₂) * ENNReal.ofReal (1 / 2 + (2 * t + ε₁ + ε₂)) :=
            ENNReal.ofReal_mul (by linarith)
        _ ≤ ENNReal.ofReal (1 - ε₁ - ε₂) * measureFromDensity f (Set.Ioi θ'') := by gcongr
        _ ≤ M (RStar.ofReal '' Set.Ioi θ'') := (hbounds (Set.Ioi θ'') measurableSet_Ioi).1
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top M _)).mp hM_ge
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  have hq_eq : qSym n α = 1 / 2 + t := qSym_def n α
  have hbad_hi : μ {z | ¬ QnMinus z (qSym n α) ≤ (θ' : EReal)} ≤ ENNReal.ofReal (α / 4) := by
    have hsub : {z : Fin n → RStar | ¬ QnMinus z (qSym n α) ≤ (θ' : EReal)} ⊆
        {z | ∃ u : ℝ, t ≤ M.real (RStar.ofReal '' Set.Iic u) - empCdf z u} := by
      intro z hz
      have hnot_cdf : ¬ qSym n α ≤ empCdf z θ' := fun hcdf ↦
        hz ((QnMinus_le_coe_iff (qSym_pos n α) θ').mpr
          (Or.inl ⟨hcdf.trans (empCdf_le_pHat z θ'), hcdf⟩))
      exact ⟨θ', by linarith [not_le.mp hnot_cdf, hq_eq, hM_Iic_ge]⟩
    have hreal : μ.real {z | ¬ QnMinus z (qSym n α) ≤ (θ' : EReal)} ≤ α / 4 := by
      calc
        μ.real {z | ¬ QnMinus z (qSym n α) ≤ (θ' : EReal)}
          ≤ μ.real {z | ∃ u : ℝ, t ≤ M.real (RStar.ofReal '' Set.Iic u) - empCdf z u} :=
            measureReal_mono hsub
        _ ≤ Real.exp (-2 * (n : ℝ) * t ^ 2) := (dkw_rStar_one_sided_cdf hn M ht0).2
        _ = α / 4 := exp_neg_two_mul_sq_sym hn hα0 hα1
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  have hbad_lo : μ {z | ¬ (θ'' : EReal) ≤ QnPlus z (qSym n α)} ≤ ENNReal.ofReal (α / 4) := by
    have hsub : {z : Fin n → RStar | ¬ (θ'' : EReal) ≤ QnPlus z (qSym n α)} ⊆
        {z | ∃ u : ℝ, t ≤ M.real (RStar.ofReal '' Set.Ioi u) - empSurv z u} := by
      intro z hz
      have hnot_surv : ¬ qSym n α < empSurv z θ'' := fun hsurv ↦
        hz (le_of_lt ((coe_lt_QnPlus_iff (qSym_pos n α).le θ'').mpr
          (Or.inl ⟨hsurv.trans_le (empSurv_le_pHat z θ''), hsurv⟩)))
      exact ⟨θ'', by linarith [not_lt.mp hnot_surv, hq_eq, hM_Ioi_ge]⟩
    have hreal : μ.real {z | ¬ (θ'' : EReal) ≤ QnPlus z (qSym n α)} ≤ α / 4 := by
      calc
        μ.real {z | ¬ (θ'' : EReal) ≤ QnPlus z (qSym n α)}
          ≤ μ.real {z | ∃ u : ℝ, t ≤ M.real (RStar.ofReal '' Set.Ioi u) - empSurv z u} :=
            measureReal_mono hsub
        _ ≤ Real.exp (-2 * (n : ℝ) * t ^ 2) := (dkw_rStar_one_sided_surv hn M ht0).2
        _ = α / 4 := exp_neg_two_mul_sq_sym hn hα0 hα1
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  let R : ℝ := (4 / f θ) * (2 * t + ε₁ + ε₂)
  have hR_eq : θ' - θ'' = R := by
    dsimp [θ', θ'', δ, C₁, R]
    ring
  have hcompl_sub : ({z : Fin n → RStar | (ciSym n α).length z ≤ ENNReal.ofReal R})ᶜ ⊆
      {z | ¬ (θ'' : EReal) ≤ QnPlus z (qSym n α)} ∪
        {z | ¬ QnMinus z (qSym n α) ≤ (θ' : EReal)} := by
    intro z hz
    by_contra hunion
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hunion
    apply hz
    rw [Set.mem_ofPred_eq, ConfidenceInterval.length_def, ciSym_lower, ciSym_upper]
    calc
      intervalLength (QnPlus z (qSym n α)) (QnMinus z (qSym n α))
        ≤ intervalLength (θ'' : EReal) (θ' : EReal) :=
          intervalLength_mono hunion.1 hunion.2
      _ = ENNReal.ofReal (θ' - θ'') := intervalLength_coe_coe θ'' θ'
      _ = ENNReal.ofReal R := by rw [hR_eq]
  have hcompl_le :
      μ ({z : Fin n → RStar | (ciSym n α).length z ≤ ENNReal.ofReal R})ᶜ ≤
        ENNReal.ofReal (α / 2) := by
    calc
      μ ({z : Fin n → RStar | (ciSym n α).length z ≤ ENNReal.ofReal R})ᶜ
        ≤ μ {z | ¬ (θ'' : EReal) ≤ QnPlus z (qSym n α)} +
            μ {z | ¬ QnMinus z (qSym n α) ≤ (θ' : EReal)} :=
          (measure_mono hcompl_sub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 4) := add_le_add hbad_lo hbad_hi
      _ = ENNReal.ofReal (α / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact ofReal_one_sub_le_of_compl_le ((ciSym n α).measurable_length measurableSet_Iic)
    (by positivity) hcompl_le

/-- Asymptotic form of the length guarantee in Theorem `thm:symmetric` (`main.tex:720`):
$|\widehat{\mathrm{CI}}_{n,\alpha}^{(\mathrm{Sym})}| \le \frac{K_\alpha}{f(\theta)}
(\frac{1}{\sqrt{n}} + \epsilon_1 + \epsilon_2)$ with probability at least $1 - \alpha/2$, where
$K_\alpha = 4\sqrt{2\log(4/\alpha)}$ depends only on $\alpha$. -/
theorem thm_symmetric_length_asymp {θ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ c ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, C ≤ (n : ℝ) →
      ∀ ε₁ ε₂ : ℝ, ε₁ + ε₂ ≤ c →
      ∀ M ∈ realisableModel (measureFromDensity f) ε₁ ε₂,
        ENNReal.ofReal (1 - α / 2) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | (ciSym n α).length z ≤
              ENNReal.ofReal ((4 * Real.sqrt (2 * Real.log (4 / α)) / f θ) *
                (1 / Real.sqrt n + (ε₁ + ε₂)))} := by
  have hf_pos : 0 < f θ := (pSymDensity_def θ f ▸ hf).2.2.2.2.1
  obtain ⟨c, hc, C, -, hlen⟩ := thm_symmetric_length hf hα0 hα1
  refine ⟨c, hc, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n hn ε₁ ε₂ hεc M hM ↦ ?_⟩
  have hnC : C ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  obtain ⟨h1, h2, -, -⟩ := realisableModel_def (measureFromDensity f) ε₁ ε₂ ▸ hM
  have hlog_ge1 : 1 ≤ Real.log (4 / α) := by
    have h4 : Real.exp 1 ≤ 4 / α := by
      have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      have h4a : (4 : ℝ) ≤ 4 / α := by rw [le_div_iff₀ hα0]; linarith
      linarith
    rwa [← Real.log_exp 1, Real.log_le_log_iff (Real.exp_pos 1) (by positivity)]
  have hsqrt_ge1 : 1 ≤ Real.sqrt (2 * Real.log (4 / α)) :=
    Real.one_le_sqrt.mpr (by linarith)
  have h2sqrt :
      2 * Real.sqrt (Real.log (4 / α) / (2 * n)) =
        Real.sqrt (2 * Real.log (4 / α)) * (1 / Real.sqrt n) := by
    have hdiv : Real.log (4 / α) / (2 * n) = (2 * Real.log (4 / α)) / (4 * n) := by
      field_simp [hn_pos.ne']
      ring
    have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsq4]
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
  have hbound_le :
      (4 / f θ) * (2 * Real.sqrt (Real.log (4 / α) / (2 * n)) + ε₁ + ε₂) ≤
        (4 * Real.sqrt (2 * Real.log (4 / α)) / f θ) * (1 / Real.sqrt n + (ε₁ + ε₂)) := by
    have hinner :
        2 * Real.sqrt (Real.log (4 / α) / (2 * n)) + ε₁ + ε₂ ≤
          Real.sqrt (2 * Real.log (4 / α)) * (1 / Real.sqrt n + (ε₁ + ε₂)) := by
      rw [h2sqrt, mul_add]
      have hε_le : ε₁ + ε₂ ≤ Real.sqrt (2 * Real.log (4 / α)) * (ε₁ + ε₂) := by
        nlinarith [add_nonneg h1 h2]
      linarith
    calc
      (4 / f θ) * (2 * Real.sqrt (Real.log (4 / α) / (2 * n)) + ε₁ + ε₂)
        ≤ (4 / f θ) * (Real.sqrt (2 * Real.log (4 / α)) * (1 / Real.sqrt n + (ε₁ + ε₂))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (4 * Real.sqrt (2 * Real.log (4 / α)) / f θ) * (1 / Real.sqrt n + (ε₁ + ε₂)) := by ring
  exact (hlen n hnC ε₁ ε₂ hεc M hM).trans
    (measure_mono fun _ hz ↦ hz.trans (ENNReal.ofReal_le_ofReal hbound_le))

/-- Theorem `thm:symmetric` (`main.tex:713–723`): for a symmetric Lebesgue probability density `f`
positive and continuous at `θ` and `α ∈ (0, 1]`, `ciSym n α` achieves uniform `(1 - α)`-coverage
whenever `1 ≤ n` and `ε₁ + ε₂ ≤ 1 - 4 * logb 2 (8 / α) / n`, and there exist `c ∈ (0, 1/2)` and
`C > 0` depending only on `f` and `α` such that for `n ≥ C` and `ε₁ + ε₂ ≤ c`,
`|(ciSym n α)(Z)| ≤ (4 / f θ) * (2 * √(log(4/α)/(2n)) + ε₁ + ε₂)` with probability at least
`1 - α/2`. -/
theorem thm_symmetric {θ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ ε₁ ε₂ : ℝ, ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n →
      ∀ M ∈ realisableModel (measureFromDensity f) ε₁ ε₂,
        ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciSym n α).set z}) ∧
    (∃ c ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, C ≤ (n : ℝ) → ∀ ε₁ ε₂ : ℝ, ε₁ + ε₂ ≤ c →
      ∀ M ∈ realisableModel (measureFromDensity f) ε₁ ε₂,
        ENNReal.ofReal (1 - α / 2) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | (ciSym n α).length z ≤
              ENNReal.ofReal ((4 / f θ) *
                (2 * Real.sqrt (Real.log (4 / α) / (2 * n)) + ε₁ + ε₂))}) :=
  ⟨fun _ hn _ _ h12 _ hM ↦ thm_symmetric_coverage_density hn hα0 hα1 h12 hf hM,
    thm_symmetric_length hf hα0 hα1⟩

/-- Asymptotic combined form of Theorem `thm:symmetric` (`main.tex:713–723`), with explicit
`α`-dependent prefactor `4 * √(2 * log (4 / α))` multiplying `(1 / √n + (ε₁ + ε₂)) / f θ`. -/
theorem thm_symmetric_asymp {θ : ℝ} {f : ℝ → ℝ} (hf : pSymDensity θ f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ ε₁ ε₂ : ℝ, ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / α) / n →
      ∀ M ∈ realisableModel (measureFromDensity f) ε₁ ε₂,
        ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) {z | θ ∈ (ciSym n α).set z}) ∧
    (∃ c ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, C ≤ (n : ℝ) → ∀ ε₁ ε₂ : ℝ, ε₁ + ε₂ ≤ c →
      ∀ M ∈ realisableModel (measureFromDensity f) ε₁ ε₂,
        ENNReal.ofReal (1 - α / 2) ≤
          (Measure.pi fun _ : Fin n ↦ M)
            {z | (ciSym n α).length z ≤
              ENNReal.ofReal ((4 * Real.sqrt (2 * Real.log (4 / α)) / f θ) *
                (1 / Real.sqrt n + (ε₁ + ε₂)))}) :=
  ⟨fun _ hn _ _ h12 _ hM ↦ thm_symmetric_coverage_density hn hα0 hα1 h12 hf hM,
    thm_symmetric_length_asymp hf hα0 hα1⟩

end SymmetricCI

end Papers.arxiv_2609_28336
