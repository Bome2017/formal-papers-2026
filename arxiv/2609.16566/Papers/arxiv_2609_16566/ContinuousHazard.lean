module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.ContinuousLaplace
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Continuous-Time Age-Based Catastrophe Mechanisms and General Wald Identity

This module formalizes general continuous-time age-based catastrophe mechanisms specified by a
measurable, locally integrable positive hazard rate `h`, their survival and cumulative survival
functions, single-attempt conditional laws, canonical attempt decomposition, and the unconditional
continuous-time Wald identity `E[T] = E[F(T₀)] / E[S(T₀)]` under standard Lean axioms
(`arXiv:2609.16566`, §§5.1, 5.4).

## Main declarations

* `Papers.arxiv_2609_16566.IsContHazardMech`, `contSurvival`, `contCumSurvival` — hazard
  mechanism predicate, survival function, and cumulative survival function.
* `Papers.arxiv_2609_16566.contGenSuccessProb`, `contGenAttemptMean`, `contGenSuccLaw`,
  `contGenFailLaw`, `contGenDecompMeasure`, `contGenCompletionLaw` — general attempt and
  completion laws.
* `Papers.arxiv_2609_16566.integral_id_contGenCompletionLaw` — general Wald expected completion
  time.

## Source correspondence

* `arXiv:2609.16566`, §5.1, §5.4.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 2. Continuous-Time Age-Based Catastrophe Mechanisms and General Wald Identity -/

private lemma measure_Iic_zero_eq_zero_iff {μ₀ : Measure ℝ} :
    μ₀ (Iic 0) = 0 ↔ ∀ᵐ x ∂μ₀, 0 < x := by
  rw [ae_iff]; suffices Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} by rw [this]
  ext x; simp

private lemma measure_Iio_zero_of_measure_Iic_zero {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    μ₀ (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hμ₀

private lemma ae_nonneg_of_measure_Iio_zero {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iio 0) = 0) :
    ∀ᵐ x ∂μ₀, 0 ≤ x := by rw [ae_iff]; simpa only [not_le, ← Iio_def] using hμ₀

private lemma restrict_Ioi_zero_eq_self {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    μ₀.restrict (Ioi 0) = μ₀ :=
  Measure.restrict_eq_self_of_ae_mem (measure_Iic_zero_eq_zero_iff.mp hμ₀)

private lemma measure_Ioi_zero_eq_one {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) : μ₀ (Ioi 0) = 1 := by
  rw [← Measure.restrict_apply_univ, restrict_Ioi_zero_eq_self hμ₀, measure_univ]

/-- Continuous-time age-based catastrophe mechanism specified by a measurable, locally Lebesgue
integrable hazard rate `h : ℝ → ℝ` strictly positive on `(0, ∞)`. -/
structure IsContHazardMech (h : ℝ → ℝ) : Prop where
  /-- Measurability of the hazard rate `h`. -/
  measurable : Measurable h
  /-- Strict positivity of `h` on `(0, ∞)`. -/
  pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < h t
  /-- Local Lebesgue integrability of `h` on `(0, x]` for every `x > 0`. -/
  integrableOn_Ioc : ∀ ⦃x : ℝ⦄, 0 < x → IntegrableOn h (Ioc 0 x) volume

@[simp]
theorem isContHazardMech_iff (h : ℝ → ℝ) :
    IsContHazardMech h ↔
      Measurable h ∧ (∀ t > 0, 0 < h t) ∧ (∀ x > 0, IntegrableOn h (Ioc 0 x) volume) :=
  ⟨fun hh ↦ ⟨hh.measurable, fun _ ht ↦ hh.pos ht, fun _ hx ↦ hh.integrableOn_Ioc hx⟩,
    fun ⟨hm, hp, hi⟩ ↦ ⟨hm, fun _ ht ↦ hp _ ht, fun _ hx ↦ hi _ hx⟩⟩

theorem isContHazardMech_def (h : ℝ → ℝ) :
    IsContHazardMech h ↔
      Measurable h ∧ (∀ t > 0, 0 < h t) ∧ (∀ x > 0, IntegrableOn h (Ioc 0 x) volume) :=
  isContHazardMech_iff h

private lemma continuous_Ioc_primitive {g : ℝ → ℝ}
    (hg : ∀ T > 0, IntegrableOn g (Ioc 0 T) volume) :
    Continuous (fun x ↦ ∫ t in Ioc 0 x, g t) := by
  rw [continuous_iff_continuousAt]; intro x₀
  let T : ℝ := max x₀ 0 + 1
  have hT_pos : 0 < T := by positivity
  have hx₀T : x₀ < T := lt_of_le_of_lt (le_max_left x₀ 0) (lt_add_one _)
  have hcont_pos : ContinuousOn (fun x ↦ ∫ t in Ioc 0 x, g t) (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive
      ((integrableOn_Icc_iff_integrableOn_Ioc (ha := by simp)).mpr (hg T hT_pos))
  have hcont_neg : ContinuousOn (fun x ↦ ∫ t in Ioc 0 x, g t) (Iic 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by simp [Ioc_eq_empty (not_lt.mpr hx)]
  have hunion : Iic 0 ∪ Icc 0 T = Iic T := by
    ext x; simp only [mem_union, mem_Iic, mem_Icc]; constructor
    · rintro (h1 | ⟨_, h2⟩) <;> linarith
    · intro h1; rcases le_total x 0 with h2 | h2 <;> [exact Or.inl h2; exact Or.inr ⟨h2, h1⟩]
  exact (hunion ▸ hcont_neg.union_of_isClosed hcont_pos isClosed_Iic isClosed_Icc).continuousAt
    (Iic_mem_nhds hx₀T)

/-- Survival function `S(x) = exp(-∫_{(0, x]} h(t) dt)` of a hazard rate `h` (`1` for `x ≤ 0`). -/
def contSurvival (h : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-∫ t in Ioc 0 x, h t)

theorem contSurvival_def (h : ℝ → ℝ) (x : ℝ) :
    contSurvival h x = Real.exp (-∫ t in Ioc 0 x, h t) := by rfl

theorem contSurvival_of_nonpos (h : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : contSurvival h x = 1 := by
  simp [contSurvival, Ioc_eq_empty (not_lt.mpr hx)]

@[simp] theorem contSurvival_zero (h : ℝ → ℝ) : contSurvival h 0 = 1 :=
  contSurvival_of_nonpos h le_rfl

theorem contSurvival_pos (h : ℝ → ℝ) (x : ℝ) : 0 < contSurvival h x := Real.exp_pos _

private lemma integrableOn_Ioc_of_nonneg {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {x : ℝ} (hx : 0 ≤ x) : IntegrableOn h (Ioc 0 x) volume := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos <;> [simp; exact hh.integrableOn_Ioc hx_pos]

private lemma setIntegral_hazard_pos_Ioc {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : 0 < ∫ t in Ioc a b, h t := by
  have hint : IntegrableOn h (Ioc a b) volume :=
    (hh.integrableOn_Ioc (ha.trans_lt hab)).mono_set (Ioc_subset_Ioc ha le_rfl)
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hvol : 0 < volume (Ioc a b) := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hvol.trans_le (measure_mono fun t ht ↦ ⟨(hh.pos (ha.trans_lt ht.1)).ne', ht⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hh.pos (ha.trans_lt ht.1)).le
  · exact hint

theorem contSurvival_lt_one {h : ℝ → ℝ} (hh : IsContHazardMech h) {x : ℝ} (hx : 0 < x) :
    contSurvival h x < 1 := by
  rw [contSurvival_def, Real.exp_lt_one_iff, Left.neg_neg_iff]
  exact setIntegral_hazard_pos_Ioc hh le_rfl hx

theorem contSurvival_mem_Ioo {h : ℝ → ℝ} (hh : IsContHazardMech h) {x : ℝ} (hx : 0 < x) :
    contSurvival h x ∈ Ioo 0 1 := ⟨contSurvival_pos h x, contSurvival_lt_one hh hx⟩

theorem contSurvival_le_one {h : ℝ → ℝ} (hh : IsContHazardMech h) (x : ℝ) :
    contSurvival h x ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · exact (contSurvival_of_nonpos h hx).le
  · exact (contSurvival_lt_one hh hx).le

/-- Under any `IsContHazardMech h`, `contSurvival h` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_contSurvival {h : ℝ → ℝ} (hh : IsContHazardMech h) :
    StrictAntiOn (contSurvival h) (Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  rw [contSurvival_def, contSurvival_def, Real.exp_lt_exp, neg_lt_neg_iff,
    ← Ioc_union_Ioc_eq_Ioc hx0 hxy.le,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_Ioc_of_nonneg hh hx0)
      ((hh.integrableOn_Ioc (hx0.trans_lt hxy)).mono_set (Ioc_subset_Ioc hx0 le_rfl))]
  linarith [setIntegral_hazard_pos_Ioc hh hx0 hxy]

/-- Global continuity of `contSurvival h` on `ℝ` for any `IsContHazardMech h`. -/
theorem continuous_contSurvival {h : ℝ → ℝ} (hh : IsContHazardMech h) :
    Continuous (contSurvival h) :=
  Real.continuous_exp.comp (continuous_Ioc_primitive fun _ hT ↦ hh.integrableOn_Ioc hT).neg

theorem continuousOn_contSurvival {h : ℝ → ℝ} (hh : IsContHazardMech h) :
    ContinuousOn (contSurvival h) (Ici 0) := (continuous_contSurvival hh).continuousOn

/-- Pointwise exponential survival `S(x) = exp(-r x)` on `(0, ∞)` is equivalent to `h = r` a.e.
on `(0, ∞)`. -/
theorem contSurvival_eq_exp_iff_ae_eq {h : ℝ → ℝ} (hh : IsContHazardMech h) {r : ℝ} (hr : 0 < r) :
    (∀ x > 0, contSurvival h x = Real.exp (-r * x)) ↔
      h =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ r := by
  constructor
  · intro hS
    have hint_eq : ∀ y : ℝ, ∫ t in Ioc 0 y, h t = ∫ t in Ioc 0 y, r := fun y ↦ by
      rcases le_or_gt y 0 with hy | hy
      · simp [Ioc_eq_empty (not_lt.mpr hy)]
      · have hinj := Real.exp_injective (contSurvival_def h y ▸ hS y hy)
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hy.le, smul_eq_mul]; linarith
    have hIoi : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 (n + 1 : ℝ) := by
      ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      exact ⟨fun ht ↦ ⟨⌊t⌋₊, ht, (Nat.lt_floor_add_one t).le⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [EventuallyEq, hIoi, ae_restrict_iUnion_iff]; intro n
    let T : ℝ := n + 1
    have hT : 0 < T := by positivity
    let μT : Measure ℝ := volume.restrict (Ioc 0 T)
    have hint_h : IntegrableOn h (Ioc 0 T) volume := hh.integrableOn_Ioc hT
    have hint_r : IntegrableOn (fun _ : ℝ ↦ r) (Ioc 0 T) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    let ν₁ : Measure ℝ := μT.withDensity fun t ↦ ENNReal.ofReal (h t)
    let ν₂ : Measure ℝ := μT.withDensity fun _ ↦ ENNReal.ofReal r
    have hnn_T : 0 ≤ᵐ[μT] h := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (hh.pos ht.1).le
    let _ : IsFiniteMeasure ν₁ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (ofReal_integral_eq_lintegral_ofReal hint_h hnn_T) ▸ ENNReal.ofReal_lt_top⟩
    let _ : IsFiniteMeasure ν₂ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (ofReal_integral_eq_lintegral_ofReal hint_r (ae_of_all _ fun _ ↦ hr.le)) ▸
        ENNReal.ofReal_lt_top⟩
    have hν_eq : ν₁ = ν₂ := Measure.ext_of_Iic ν₁ ν₂ fun x ↦ by
      have hinter : Iic x ∩ Ioc 0 T = Ioc 0 (min x T) := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
      have hl₁ : ν₁ (Iic x) = ENNReal.ofReal (∫ t in Ioc 0 (min x T), h t) := by
        rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          hinter, ← ofReal_integral_eq_lintegral_ofReal
            (hint_h.mono_set (Ioc_subset_Ioc le_rfl (min_le_right x T)))]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (hh.pos ht.1).le
      have hl₂ : ν₂ (Iic x) = ENNReal.ofReal (∫ t in Ioc 0 (min x T), r) := by
        rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          hinter, ← ofReal_integral_eq_lintegral_ofReal
            (hint_r.mono_set (Ioc_subset_Ioc le_rfl (min_le_right x T)))
            (ae_of_all _ fun _ ↦ hr.le)]
      rw [hl₁, hl₂, hint_eq]
    have hae_of : (fun t ↦ ENNReal.ofReal (h t)) =ᵐ[μT] fun _ ↦ ENNReal.ofReal r :=
      (withDensity_eq_iff_of_sigmaFinite (ENNReal.measurable_ofReal.comp hh.measurable).aemeasurable
        measurable_const.aemeasurable).mp hν_eq
    filter_upwards [hae_of, hnn_T] with t ht hnn
    exact (ENNReal.ofReal_eq_ofReal_iff hnn hr.le).mp ht
  · intro hae x hx
    rw [contSurvival_def]
    have hcongr : ∫ t in Ioc 0 x, h t = ∫ t in Ioc 0 x, r := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_imp_of_ae_restrict hae] with t ht hmem using ht hmem.1
    rw [hcongr, setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hx.le, smul_eq_mul]; congr 1; ring

/-- Cumulative survival function `F(x) = ∫_{(0, x]} S(t) dt`. -/
def contCumSurvival (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioc 0 x, contSurvival h t

theorem contCumSurvival_def (h : ℝ → ℝ) (x : ℝ) :
    contCumSurvival h x = ∫ t in Ioc 0 x, contSurvival h t := by rfl

theorem contCumSurvival_of_nonpos (h : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    contCumSurvival h x = 0 := by simp [contCumSurvival, Ioc_eq_empty (not_lt.mpr hx)]

@[simp] theorem contCumSurvival_zero (h : ℝ → ℝ) : contCumSurvival h 0 = 0 :=
  contCumSurvival_of_nonpos h le_rfl

theorem contCumSurvival_nonneg (h : ℝ → ℝ) (x : ℝ) : 0 ≤ contCumSurvival h x :=
  integral_nonneg fun t ↦ (contSurvival_pos h t).le

theorem contCumSurvival_pos {h : ℝ → ℝ} (hh : IsContHazardMech h) {x : ℝ} (hx : 0 < x) :
    0 < contCumSurvival h x := by
  have hcont := continuous_contSurvival hh
  rw [contCumSurvival_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hvol : 0 < volume (Ioc 0 x) := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hvol.trans_le (measure_mono fun t ht ↦ ⟨(contSurvival_pos h t).ne', ht⟩)
  · exact ae_of_all _ fun t ↦ (contSurvival_pos h t).le
  · exact hcont.integrableOn_Ioc

theorem continuous_contCumSurvival {h : ℝ → ℝ} (hh : IsContHazardMech h) :
    Continuous (contCumSurvival h) :=
  continuous_Ioc_primitive fun _ _ ↦ (continuous_contSurvival hh).integrableOn_Ioc

/-- Derivative `F'(x) = S(x)` of cumulative survival for all `x > 0`. -/
theorem hasDerivAt_contCumSurvival {h : ℝ → ℝ} (hh : IsContHazardMech h) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (contCumSurvival h) (contSurvival h x) x := by
  have hcont := continuous_contSurvival hh
  have heq : contCumSurvival h =ᶠ[𝓝 x] fun y ↦ ∫ t in (0 : ℝ)..y, contSurvival h t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (intervalIntegral.integral_of_le (mem_Ioi.mp hy).le).symm
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt).congr_of_eventuallyEq heq

/-- General single-attempt success probability `p = ∫ S(x) dμ₀(x)`. -/
def contGenSuccessProb (h : ℝ → ℝ) (μ₀ : Measure ℝ) : ℝ := ∫ x, contSurvival h x ∂μ₀

theorem contGenSuccessProb_def (h : ℝ → ℝ) (μ₀ : Measure ℝ) :
    contGenSuccessProb h μ₀ = ∫ x, contSurvival h x ∂μ₀ := by rfl

@[simp] theorem contGenSuccessProb_dirac (h : ℝ → ℝ) (x : ℝ) :
    contGenSuccessProb h (Measure.dirac x) = contSurvival h x := by simp [contGenSuccessProb]

theorem integrable_contSurvival {h : ℝ → ℝ} (hh : IsContHazardMech h)
    (μ₀ : Measure ℝ) [IsFiniteMeasure μ₀] : Integrable (contSurvival h) μ₀ := by
  refine Integrable.of_bound (continuous_contSurvival hh).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (contSurvival_pos h x).le]; exact contSurvival_le_one hh x

/-- For any `IsContHazardMech h` and positive probability measure `μ₀`,
`contGenSuccessProb h μ₀ ∈ (0, 1)`. -/
theorem contGenSuccessProb_mem_Ioo {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) :
    contGenSuccessProb h μ₀ ∈ Ioo 0 1 := by
  have hint := integrable_contSurvival hh μ₀
  constructor
  · rw [contGenSuccessProb_def, ← Measure.restrict_univ (μ := μ₀),
      setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (contSurvival h) ∩ univ = univ :=
        eq_univ_of_forall fun x ↦ ⟨(contSurvival_pos h x).ne', trivial⟩
      rw [hsupp, measure_univ]; exact zero_lt_one
    · exact ae_of_all _ fun x ↦ (contSurvival_pos h x).le
    · exact hint.integrableOn
  · suffices hdiff : 0 < ∫ x, (1 - contSurvival h x) ∂μ₀ by
      rw [integral_sub (integrable_const 1) hint] at hdiff
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hdiff
      linarith [contGenSuccessProb_def h μ₀]
    rw [← Measure.restrict_univ (μ := μ₀), setIntegral_pos_iff_support_of_nonneg_ae]
    · exact (measure_Ioi_zero_eq_one hμ₀ ▸ zero_lt_one).trans_le (measure_mono fun x hx ↦
        ⟨sub_ne_zero.mpr (contSurvival_lt_one hh hx).ne', trivial⟩)
    · rw [Measure.restrict_univ]
      exact ae_of_all _ fun x ↦ sub_nonneg.mpr (contSurvival_le_one hh x)
    · exact ((integrable_const 1).sub hint).integrableOn

/-- General expected single-attempt duration `E[ℓ] = ∫ F(x) dμ₀(x)`. -/
def contGenAttemptMean (h : ℝ → ℝ) (μ₀ : Measure ℝ) : ℝ := ∫ x, contCumSurvival h x ∂μ₀

theorem contGenAttemptMean_def (h : ℝ → ℝ) (μ₀ : Measure ℝ) :
    contGenAttemptMean h μ₀ = ∫ x, contCumSurvival h x ∂μ₀ := by rfl

@[simp] theorem contGenAttemptMean_dirac (h : ℝ → ℝ) (x : ℝ) :
    contGenAttemptMean h (Measure.dirac x) = contCumSurvival h x := by simp [contGenAttemptMean]

/-- Generalized inverse catastrophe time `sInf {t ≥ 0 | S(t) ≤ u}` associated with `h`. -/
def contCatastropheTime (h : ℝ → ℝ) (u : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ contSurvival h t ≤ u}

theorem contCatastropheTime_def (h : ℝ → ℝ) (u : ℝ) :
    contCatastropheTime h u = sInf {t : ℝ | 0 ≤ t ∧ contSurvival h t ≤ u} := by rfl

private lemma contCatastropheTime_le_iff_of_exists {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {u c : ℝ} (hdom : ∃ t ≥ 0, contSurvival h t ≤ u) (hc : 0 ≤ c) :
    contCatastropheTime h u ≤ c ↔ contSurvival h c ≤ u := by
  let S_set : Set ℝ := {t : ℝ | 0 ≤ t ∧ contSurvival h t ≤ u}
  have hne : S_set.Nonempty := let ⟨t, ht0, htu⟩ := hdom; ⟨t, ht0, htu⟩
  have hbdd : BddBelow S_set := ⟨0, fun _ ht ↦ ht.1⟩
  have hclosed : IsClosed S_set :=
    isClosed_Ici.inter (isClosed_le (continuous_contSurvival hh) continuous_const)
  refine ⟨fun hle ↦ ?_, fun hcu ↦ csInf_le hbdd ⟨hc, hcu⟩⟩
  have hmem := hclosed.csInf_mem hne hbdd
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq ▸ hmem.2
  · exact ((strictAntiOn_contSurvival hh hmem.1 hc hlt).le).trans hmem.2

private lemma measurable_contCatastropheTime {h : ℝ → ℝ} (hh : IsContHazardMech h) :
    Measurable (contCatastropheTime h) := by
  refine measurable_of_Iic fun c ↦ ?_
  rcases lt_or_ge c 0 with hc | hc
  · have hemp : contCatastropheTime h ⁻¹' Iic c = ∅ := by
      ext u; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      by_cases hne : ({t : ℝ | 0 ≤ t ∧ contSurvival h t ≤ u}).Nonempty
      · exact hc.trans_le (le_csInf hne fun _ ht ↦ ht.1)
      · rw [contCatastropheTime, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]; exact hc
    rw [hemp]; exact MeasurableSet.empty
  · let D : Set ℝ := ⋃ n : ℕ, Ici (contSurvival h (n : ℝ))
    have hD_iff : ∀ u, u ∈ D ↔ ∃ t ≥ 0, contSurvival h t ≤ u := fun u ↦ by
      simp only [D, mem_iUnion, mem_Ici]; constructor
      · rintro ⟨n, hn⟩; exact ⟨n, Nat.cast_nonneg n, hn⟩
      · rintro ⟨t, ht0, htu⟩; obtain ⟨n, htn⟩ := exists_nat_ge t; refine ⟨n, ?_⟩
        rcases eq_or_lt_of_le htn with rfl | hlt
        · exact htu
        · exact ((strictAntiOn_contSurvival hh ht0 (Nat.cast_nonneg n) hlt).le).trans htu
    have hset : contCatastropheTime h ⁻¹' Iic c = Dᶜ ∪ Ici (contSurvival h c) := by
      ext u; simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, mem_Ici]
      by_cases hu : u ∈ D
      · simp [hu, contCatastropheTime_le_iff_of_exists hh ((hD_iff u).mp hu) hc]
      · simp only [hu, not_false_eq_true, true_or, iff_true]
        have hemp : {t : ℝ | 0 ≤ t ∧ contSurvival h t ≤ u} = ∅ :=
          eq_empty_of_forall_notMem fun t ⟨ht0, htu⟩ ↦ hu ((hD_iff u).mpr ⟨t, ht0, htu⟩)
        rw [contCatastropheTime, hemp, Real.sInf_empty]; exact hc
    rw [hset]; exact (MeasurableSet.iUnion fun _ ↦ measurableSet_Ici).compl.union measurableSet_Ici

/-- Conditional law of a successful attempt under hazard rate `h` and base law `μ₀`. -/
def contGenSuccLaw (h : ℝ → ℝ) (μ₀ : Measure ℝ) : Measure ℝ :=
  μ₀.withDensity fun x ↦ ENNReal.ofReal (contSurvival h x / contGenSuccessProb h μ₀)

theorem contGenSuccLaw_def (h : ℝ → ℝ) (μ₀ : Measure ℝ) :
    contGenSuccLaw h μ₀ =
      μ₀.withDensity fun x ↦ ENNReal.ofReal (contSurvival h x / contGenSuccessProb h μ₀) := by rfl

/-- Conditional law of a failed attempt under hazard rate `h` and base law `μ₀`. -/
def contGenFailLaw (h : ℝ → ℝ) (μ₀ : Measure ℝ) : Measure ℝ :=
  (cond (μ₀.prod (volume.restrict (Ioo (0 : ℝ) 1)))
    {z : ℝ × ℝ | contSurvival h z.1 < z.2}).map (fun z ↦ contCatastropheTime h z.2)

theorem contGenFailLaw_def (h : ℝ → ℝ) (μ₀ : Measure ℝ) :
    contGenFailLaw h μ₀ =
      (cond (μ₀.prod (volume.restrict (Ioo (0 : ℝ) 1)))
        {z : ℝ × ℝ | contSurvival h z.1 < z.2}).map (fun z ↦ contCatastropheTime h z.2) := by rfl

/-- Canonical sample space `ℕ × (ℕ → ℝ) × ℝ` for the attempt decomposition `(N, (A_i)_{i≥0}, B)`. -/
abbrev ContCatastropheSpace : Type := ℕ × (ℕ → ℝ) × ℝ

/-- Total completion time `∑_{i < N} A_i + B` on `ContCatastropheSpace`. -/
def contDecompCompletionTime (ω : ContCatastropheSpace) : ℝ :=
  ∑ i ∈ Finset.range ω.1, ω.2.1 i + ω.2.2

theorem contDecompCompletionTime_def :
    contDecompCompletionTime = fun ω : ContCatastropheSpace ↦
      ∑ i ∈ Finset.range ω.1, ω.2.1 i + ω.2.2 := by rfl

@[simp] theorem contDecompCompletionTime_apply (ω : ContCatastropheSpace) :
    contDecompCompletionTime ω = ∑ i ∈ Finset.range ω.1, ω.2.1 i + ω.2.2 := by rfl

theorem measurable_contDecompCompletionTime : Measurable contDecompCompletionTime := by
  have hsum : Measurable (fun ω : ContCatastropheSpace ↦ ∑ i ∈ Finset.range ω.1, ω.2.1 i) := by
    intro s hs
    have hpre : (fun ω : ContCatastropheSpace ↦ ∑ i ∈ Finset.range ω.1, ω.2.1 i) ⁻¹' s =
        ⋃ n : ℕ, (Prod.fst ⁻¹' {n}) ∩
          ((fun ω : ContCatastropheSpace ↦ ∑ i ∈ Finset.range n, ω.2.1 i) ⁻¹' s) := by ext ω; simp
    rw [hpre]
    refine MeasurableSet.iUnion fun n ↦ (measurable_fst (measurableSet_singleton n)).inter ?_
    exact (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) hs
  exact hsum.add (measurable_snd.comp measurable_snd)

/-- Product measure `Geom₀(p) ⊗ (⨂_{i : ℕ} FailLaw) ⊗ SuccLaw` on `ContCatastropheSpace`. -/
def contGenDecompMeasure (h : ℝ → ℝ) (μ₀ : Measure ℝ) : Measure ContCatastropheSpace :=
  (geometricMeasure (projIcc 0 1 zero_le_one (contGenSuccessProb h μ₀))).prod
    ((Measure.infinitePi fun _ : ℕ ↦ contGenFailLaw h μ₀).prod (contGenSuccLaw h μ₀))

theorem contGenDecompMeasure_def (h : ℝ → ℝ) (μ₀ : Measure ℝ) :
    contGenDecompMeasure h μ₀ =
      (geometricMeasure (projIcc 0 1 zero_le_one (contGenSuccessProb h μ₀))).prod
        ((Measure.infinitePi fun _ : ℕ ↦ contGenFailLaw h μ₀).prod (contGenSuccLaw h μ₀)) := by rfl

/-- General continuous-time completion-time law under hazard rate `h` and base law `μ₀`. -/
def contGenCompletionLaw (h : ℝ → ℝ) (μ₀ : Measure ℝ) : Measure ℝ :=
  (contGenDecompMeasure h μ₀).map contDecompCompletionTime

theorem contGenCompletionLaw_def (h : ℝ → ℝ) (μ₀ : Measure ℝ) :
    contGenCompletionLaw h μ₀ = (contGenDecompMeasure h μ₀).map contDecompCompletionTime := by rfl

theorem contGenSuccessProb_congr_contSurvival {h₁ h₂ : ℝ → ℝ}
    (hS : contSurvival h₁ = contSurvival h₂) (μ₀ : Measure ℝ) :
    contGenSuccessProb h₁ μ₀ = contGenSuccessProb h₂ μ₀ := by simp [contGenSuccessProb_def, hS]

theorem contGenCompletionLaw_congr_contSurvival {h₁ h₂ : ℝ → ℝ}
    (hS : contSurvival h₁ = contSurvival h₂) (μ₀ : Measure ℝ) :
    contGenCompletionLaw h₁ μ₀ = contGenCompletionLaw h₂ μ₀ := by
  simp only [contGenCompletionLaw_def, contGenDecompMeasure_def, contGenSuccLaw_def,
    contGenFailLaw_def, contGenSuccessProb_def, contCatastropheTime_def, hS]

private lemma isProbabilityMeasure_volume_restrict_Ioo :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

private lemma prod_unif_failEvent {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) :
    (μ₀.prod (volume.restrict (Ioo (0 : ℝ) 1))) {z : ℝ × ℝ | contSurvival h z.1 < z.2} =
      ENNReal.ofReal (1 - contGenSuccessProb h μ₀) := by
  let _ := isProbabilityMeasure_volume_restrict_Ioo
  have hmeas : MeasurableSet {z : ℝ × ℝ | contSurvival h z.1 < z.2} :=
    isOpen_lt ((continuous_contSurvival hh).comp continuous_fst) continuous_snd |>.measurableSet
  rw [Measure.prod_apply hmeas]
  have hae : (fun x ↦ (volume.restrict (Ioo (0 : ℝ) 1))
      (Prod.mk x ⁻¹' {z : ℝ × ℝ | contSurvival h z.1 < z.2})) =ᵐ[μ₀]
      fun x ↦ ENNReal.ofReal (1 - contSurvival h x) := by
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
    have hS := contSurvival_mem_Ioo hh hx
    change (volume.restrict (Ioo (0 : ℝ) 1)) (Ioi (contSurvival h x)) = _
    rw [Measure.restrict_apply measurableSet_Ioi]
    have hinter : Ioi (contSurvival h x) ∩ Ioo 0 1 = Ioo (contSurvival h x) 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hS.1.trans h1, h2⟩⟩
    rw [hinter, Real.volume_Ioo]
  have hint1 : Integrable (fun a ↦ 1 - contSurvival h a) μ₀ :=
    (integrable_const 1).sub (integrable_contSurvival hh μ₀)
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint1
      (ae_of_all _ fun x ↦ sub_nonneg.mpr (contSurvival_le_one hh x)),
    integral_sub (integrable_const 1) (integrable_contSurvival hh μ₀)]
  simp [contGenSuccessProb_def]

theorem isProbabilityMeasure_contGenSuccLaw {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) :
    IsProbabilityMeasure (contGenSuccLaw h μ₀) := by
  have hp := (contGenSuccessProb_mem_Ioo hh hμ₀).1
  refine ⟨?_⟩
  rw [contGenSuccLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_contSurvival hh μ₀).div_const _)
      (ae_of_all _ fun x ↦ div_nonneg (contSurvival_pos h x).le hp.le),
    integral_div, ← contGenSuccessProb_def, div_self hp.ne', ENNReal.ofReal_one]

theorem contGenSuccLaw_Iic_zero {h : ℝ → ℝ} {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    contGenSuccLaw h μ₀ (Iic 0) = 0 :=
  withDensity_absolutelyContinuous μ₀ _ hμ₀

theorem isProbabilityMeasure_contGenFailLaw {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) :
    IsProbabilityMeasure (contGenFailLaw h μ₀) := by
  let _ := isProbabilityMeasure_volume_restrict_Ioo
  have hp := contGenSuccessProb_mem_Ioo hh hμ₀
  have hne : (μ₀.prod (volume.restrict (Ioo (0 : ℝ) 1)))
      {z : ℝ × ℝ | contSurvival h z.1 < z.2} ≠ 0 := by
    rw [prod_unif_failEvent hh hμ₀]; exact (ENNReal.ofReal_pos.mpr (by linarith [hp.2])).ne'
  let _ := cond_isProbabilityMeasure hne
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_contCatastropheTime hh).comp measurable_snd).aemeasurable).mpr inferInstance

/-- Failed-attempt upper-tail probability under a general hazard mechanism:
`P(A > t) = (∫_{x > t} (S(t) - S(x)) dμ₀(x)) / (1 - p)` for `t ≥ 0`. -/
theorem measure_Ioi_contGenFailLaw {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    contGenFailLaw h μ₀ (Ioi t) =
      ENNReal.ofReal ((∫ x in Ioi t, (contSurvival h t - contSurvival h x) ∂μ₀) /
        (1 - contGenSuccessProb h μ₀)) := by
  let _ := isProbabilityMeasure_volume_restrict_Ioo
  have hp := contGenSuccessProb_mem_Ioo hh hμ₀
  have hE_meas : MeasurableSet {z : ℝ × ℝ | contSurvival h z.1 < z.2} :=
    isOpen_lt ((continuous_contSurvival hh).comp continuous_fst) continuous_snd |>.measurableSet
  have hm_cat := measurable_contCatastropheTime hh
  have hm_snd : Measurable (fun z : ℝ × ℝ ↦ contCatastropheTime h z.2) :=
    hm_cat.comp measurable_snd
  rw [contGenFailLaw_def, Measure.map_apply hm_snd measurableSet_Ioi,
    cond_apply hE_meas, prod_unif_failEvent hh hμ₀,
    Measure.prod_apply (hE_meas.inter (hm_snd measurableSet_Ioi))]
  have hae : (fun x ↦ (volume.restrict (Ioo (0 : ℝ) 1))
      (Prod.mk x ⁻¹' ({z | contSurvival h z.1 < z.2} ∩
        (fun z : ℝ × ℝ ↦ contCatastropheTime h z.2) ⁻¹' Ioi t))) =ᵐ[μ₀]
      fun x ↦ (Ioi t).indicator
        (fun y ↦ ENNReal.ofReal (contSurvival h t - contSurvival h y)) x := by
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
    have hSx := contSurvival_mem_Ioo hh hx
    have hm_set : MeasurableSet {u | contSurvival h x < u ∧ t < contCatastropheTime h u} :=
      isOpen_Ioi.measurableSet.inter (hm_cat measurableSet_Ioi)
    change (volume.restrict (Ioo (0 : ℝ) 1))
      {u | contSurvival h x < u ∧ t < contCatastropheTime h u} = _
    rw [Measure.restrict_apply hm_set]
    have hinter : {u | contSurvival h x < u ∧ t < contCatastropheTime h u} ∩ Ioo 0 1 =
        Ioo (contSurvival h x) (contSurvival h t) := by
      ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]; constructor
      · rintro ⟨⟨h1, h2⟩, _, _⟩; refine ⟨h1, ?_⟩; by_contra! hle
        exact (not_le.mpr h2)
          ((contCatastropheTime_le_iff_of_exists hh ⟨x, hx.le, h1.le⟩ ht).mpr hle)
      · rintro ⟨h1, h2⟩; refine ⟨⟨h1, ?_⟩, hSx.1.trans h1, h2.trans_le (contSurvival_le_one hh t)⟩
        by_contra! hle
        exact (not_le.mpr h2)
          ((contCatastropheTime_le_iff_of_exists hh ⟨x, hx.le, h1.le⟩ ht).mp hle)
    rw [hinter, Real.volume_Ioo]
    by_cases hxt : t < x
    · rw [indicator_of_mem hxt]
    · rw [indicator_of_notMem hxt, ENNReal.ofReal_eq_zero]
      rcases eq_or_lt_of_le (not_lt.mp hxt) with rfl | hlt
      · linarith
      · linarith [strictAntiOn_contSurvival hh hx.le ht hlt]
  have hint_sub : IntegrableOn (fun x ↦ contSurvival h t - contSurvival h x) (Ioi t) μ₀ :=
    ((integrable_const _).sub (integrable_contSurvival hh μ₀)).integrableOn
  have hnn_sub : 0 ≤ᵐ[μ₀.restrict (Ioi t)] fun x ↦ contSurvival h t - contSurvival h x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sub_nonneg.mpr (strictAntiOn_contSurvival hh ht (ht.trans (mem_Ioi.mp hx).le) hx).le
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub,
    ← ENNReal.ofReal_inv_of_pos (by linarith [hp.2]),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith [hp.2])), inv_mul_eq_div]

theorem measureReal_Ioi_contGenFailLaw {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    (contGenFailLaw h μ₀).real (Ioi t) =
      (∫ x in Ioi t, (contSurvival h t - contSurvival h x) ∂μ₀) /
        (1 - contGenSuccessProb h μ₀) := by
  have hp := contGenSuccessProb_mem_Ioo hh hμ₀
  have hnn : 0 ≤ (∫ x in Ioi t, (contSurvival h t - contSurvival h x) ∂μ₀) /
      (1 - contGenSuccessProb h μ₀) := by
    refine div_nonneg (integral_nonneg_of_ae ?_) (by linarith [hp.2])
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sub_nonneg.mpr (strictAntiOn_contSurvival hh ht (ht.trans (mem_Ioi.mp hx).le) hx).le
  rw [measureReal_def, measure_Ioi_contGenFailLaw hh hμ₀ ht, ENNReal.toReal_ofReal hnn]

theorem contGenFailLaw_Iic_zero {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) :
    contGenFailLaw h μ₀ (Iic 0) = 0 := by
  let _ := isProbabilityMeasure_contGenFailLaw hh hμ₀
  have hp := contGenSuccessProb_mem_Ioo hh hμ₀
  have h1 : contGenFailLaw h μ₀ (Ioi 0) = 1 := by
    rw [measure_Ioi_contGenFailLaw hh hμ₀ le_rfl, restrict_Ioi_zero_eq_self hμ₀, contSurvival_zero,
      integral_sub (integrable_const 1) (integrable_contSurvival hh μ₀)]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, ← contGenSuccessProb_def]
    rw [div_self (by linarith [hp.2]), ENNReal.ofReal_one]
  have hu : contGenFailLaw h μ₀ (Iic 0 ∪ Ioi 0) = 1 := by rw [Iic_union_Ioi, measure_univ]
  rw [measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, h1] at hu
  exact (ENNReal.add_left_inj (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mp (by simpa [add_comm] using hu)

theorem isProbabilityMeasure_contGenDecompMeasure {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) :
    IsProbabilityMeasure (contGenDecompMeasure h μ₀) := by
  let _ := isProbabilityMeasure_contGenFailLaw hh hμ₀
  let _ := isProbabilityMeasure_contGenSuccLaw hh hμ₀
  rw [contGenDecompMeasure_def]; infer_instance

theorem isProbabilityMeasure_contGenCompletionLaw {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) :
    IsProbabilityMeasure (contGenCompletionLaw h μ₀) := by
  let _ := isProbabilityMeasure_contGenDecompMeasure hh hμ₀
  exact (Measure.isProbabilityMeasure_map_iff measurable_contDecompCompletionTime.aemeasurable).mpr
    inferInstance

theorem contGenCompletionLaw_Iic_zero {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) :
    contGenCompletionLaw h μ₀ (Iic 0) = 0 := by
  let _ := isProbabilityMeasure_contGenFailLaw hh hμ₀
  let _ := isProbabilityMeasure_contGenSuccLaw hh hμ₀
  rw [measure_Iic_zero_eq_zero_iff, contGenCompletionLaw_def,
    ae_map_iff measurable_contDecompCompletionTime.aemeasurable measurableSet_Ioi]
  have hB_map : (contGenDecompMeasure h μ₀).map (Prod.snd ∘ Prod.snd) = contGenSuccLaw h μ₀ := by
    rw [contGenDecompMeasure_def, ← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hB : ∀ᵐ ω : ContCatastropheSpace ∂contGenDecompMeasure h μ₀, 0 < ω.2.2 :=
    (ae_map_iff (measurable_snd.comp measurable_snd).aemeasurable measurableSet_Ioi).mp
      (hB_map.symm ▸ measure_Iic_zero_eq_zero_iff.mp (contGenSuccLaw_Iic_zero hμ₀))
  have hA : ∀ i : ℕ, ∀ᵐ ω : ContCatastropheSpace ∂contGenDecompMeasure h μ₀, 0 < ω.2.1 i :=
    fun i ↦ by
      have hA_map : (contGenDecompMeasure h μ₀).map
          (((fun a : ℕ → ℝ ↦ a i) ∘ Prod.fst) ∘ Prod.snd) = contGenFailLaw h μ₀ := by
        rw [contGenDecompMeasure_def,
          ← Measure.map_map ((measurable_pi_apply i).comp measurable_fst) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul,
          ← Measure.map_map (measurable_pi_apply i) measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
      exact (ae_map_iff (((measurable_pi_apply i).comp measurable_fst).comp
          measurable_snd).aemeasurable measurableSet_Ioi).mp
        (hA_map.symm ▸ measure_Iic_zero_eq_zero_iff.mp (contGenFailLaw_Iic_zero hh hμ₀))
  filter_upwards [hB, ae_all_iff.mpr hA] with ω hBω hAω
  rw [contDecompCompletionTime_apply]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range ω.1) ↦ (hAω i).le]

/-- Extended-real Wald identity for general continuous-time age-based catastrophe mechanisms. -/
theorem lintegral_id_contGenCompletionLaw {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) :
    ∫⁻ t, ENNReal.ofReal t ∂(contGenCompletionLaw h μ₀) =
      (∫⁻ x, ENNReal.ofReal (contCumSurvival h x) ∂μ₀) /
        ENNReal.ofReal (contGenSuccessProb h μ₀) := by
  set p := contGenSuccessProb h μ₀
  have hp := contGenSuccessProb_mem_Ioo hh hμ₀
  set A_law := contGenFailLaw h μ₀
  set B_law := contGenSuccLaw h μ₀
  let _ := isProbabilityMeasure_contGenFailLaw hh hμ₀
  let _ := isProbabilityMeasure_contGenSuccLaw hh hμ₀
  have hsingle : ENNReal.ofReal (1 - p) * (∫⁻ a, ENNReal.ofReal a ∂A_law) +
      ENNReal.ofReal p * (∫⁻ b, ENNReal.ofReal b ∂B_law) =
      ∫⁻ x, ENNReal.ofReal (contCumSurvival h x) ∂μ₀ := by
    have hA_nn : 0 ≤ᵐ[A_law] (fun a : ℝ ↦ a) :=
      (measure_Iic_zero_eq_zero_iff.mp (contGenFailLaw_Iic_zero hh hμ₀)).mono fun _ ha ↦ ha.le
    have hA_lc : ENNReal.ofReal (1 - p) * (∫⁻ a, ENNReal.ofReal a ∂A_law) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, (Ioi t).indicator
          (fun y ↦ ENNReal.ofReal (contSurvival h t - contSurvival h y)) x ∂μ₀ := by
      have hm_tail : Measurable fun t : ℝ ↦ A_law {a | t < a} :=
        Antitone.measurable fun u v huv ↦ A_law.mono fun _ ha ↦ huv.trans_lt ha
      rw [lintegral_eq_lintegral_meas_lt A_law hA_nn aemeasurable_id,
        ← lintegral_const_mul _ hm_tail]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hint_sub : IntegrableOn (fun x ↦ contSurvival h t - contSurvival h x) (Ioi t) μ₀ :=
        ((integrable_const _).sub (integrable_contSurvival hh μ₀)).integrableOn
      have hnn_sub : 0 ≤ᵐ[μ₀.restrict (Ioi t)] fun x ↦ contSurvival h t - contSurvival h x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact sub_nonneg.mpr (strictAntiOn_contSurvival hh (mem_Ioi.mp ht).le
          ((mem_Ioi.mp ht).le.trans (mem_Ioi.mp hx).le) hx).le
      change ENNReal.ofReal (1 - p) * contGenFailLaw h μ₀ (Ioi t) = _
      rw [measure_Ioi_contGenFailLaw hh hμ₀ (mem_Ioi.mp ht).le,
        ← ENNReal.ofReal_mul (by linarith [hp.2]), mul_div_cancel₀ _ (by linarith [hp.2]),
        lintegral_indicator measurableSet_Ioi, ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub]
    have hA_fub : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, (Ioi t).indicator
          (fun y ↦ ENNReal.ofReal (contSurvival h t - contSurvival h y)) x ∂μ₀ =
        ∫⁻ x, (∫⁻ t in Ioc 0 x, ENNReal.ofReal (contSurvival h t - contSurvival h x)) ∂μ₀ := by
      have hm2 : Measurable fun q : ℝ × ℝ ↦ (Ioi q.1).indicator
          (fun y ↦ ENNReal.ofReal (contSurvival h q.1 - contSurvival h y)) q.2 := by
        have heq_fn : (fun q : ℝ × ℝ ↦ (Ioi q.1).indicator
            (fun y ↦ ENNReal.ofReal (contSurvival h q.1 - contSurvival h y)) q.2) =
            {q : ℝ × ℝ | q.1 < q.2}.indicator
              (fun q ↦ ENNReal.ofReal (contSurvival h q.1 - contSurvival h q.2)) := by
          ext ⟨t, x⟩; by_cases htx : t < x <;> simp [htx]
        rw [heq_fn]
        exact Measurable.indicator (ENNReal.measurable_ofReal.comp
          (((continuous_contSurvival hh).comp continuous_fst).sub
            ((continuous_contSurvival hh).comp continuous_snd)).measurable)
          (isOpen_lt continuous_fst continuous_snd).measurableSet
      rw [lintegral_lintegral_swap hm2.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x _
      rw [← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun t ↦ by
        by_cases ht0 : 0 < t <;> by_cases htx : t < x <;> simp [ht0, htx]
    have hB_eq : ENNReal.ofReal p * (∫⁻ b, ENNReal.ofReal b ∂B_law) =
        ∫⁻ x, ENNReal.ofReal (max x 0 * contSurvival h x) ∂μ₀ := by
      have hm_dens : Measurable fun x ↦ ENNReal.ofReal (contSurvival h x / p) :=
        ENNReal.measurable_ofReal.comp ((continuous_contSurvival hh).measurable.div_const p)
      rw [show B_law = contGenSuccLaw h μ₀ from rfl, contGenSuccLaw_def,
        lintegral_withDensity_eq_lintegral_mul _ hm_dens ENNReal.measurable_ofReal,
        ← lintegral_const_mul _ (hm_dens.mul ENNReal.measurable_ofReal)]
      refine lintegral_congr_ae ?_
      filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
      dsimp only [Pi.mul_apply]
      rw [max_eq_left hx.le, ← ENNReal.ofReal_mul (div_nonneg (contSurvival_pos h x).le hp.1.le),
        ← ENNReal.ofReal_mul hp.1.le]
      congr 1; field_simp [hp.1.ne']
    have hm_rhs : Measurable fun x : ℝ ↦ ENNReal.ofReal (max x 0 * contSurvival h x) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_id.max continuous_const).mul (continuous_contSurvival hh)).measurable
    rw [hA_lc, hA_fub, hB_eq, ← lintegral_add_right _ hm_rhs]
    refine lintegral_congr_ae ?_
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
    have hconst_int : ENNReal.ofReal (max x 0 * contSurvival h x) =
        ∫⁻ _ in Ioc 0 x, ENNReal.ofReal (contSurvival h x) := by
      rw [max_eq_left hx.le, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, ← ENNReal.ofReal_mul (contSurvival_pos h x).le, mul_comm]
    have hsum_ioc : (∫⁻ t in Ioc 0 x, ENNReal.ofReal (contSurvival h t - contSurvival h x)) +
        (∫⁻ _ in Ioc 0 x, ENNReal.ofReal (contSurvival h x)) =
        ∫⁻ t in Ioc 0 x, ENNReal.ofReal (contSurvival h t) := by
      rw [← lintegral_add_right _ measurable_const]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hle_tx : contSurvival h x ≤ contSurvival h t := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact le_rfl
        · exact (strictAntiOn_contSurvival hh ht.1.le hx.le hlt).le
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle_tx) (contSurvival_pos h x).le, sub_add_cancel]
    rw [hconst_int, hsum_ioc,
      ← ofReal_integral_eq_lintegral_ofReal (continuous_contSurvival hh).integrableOn_Ioc
        (ae_of_all _ fun t ↦ (contSurvival_pos h t).le), contCumSurvival_def]
  let p_u : unitInterval := projIcc 0 1 zero_le_one p
  have hp_coe : (p_u : ℝ) = p := by rw [coe_projIcc, min_eq_right hp.2.le, max_eq_right hp.1.le]
  have hp_ne : p_u ≠ 0 := fun h0 ↦ by
    have := congrArg Subtype.val h0; simp [hp_coe] at this; linarith [hp.1]
  have hm_comp : Measurable fun a : ContCatastropheSpace ↦
      ENNReal.ofReal (contDecompCompletionTime a) :=
    ENNReal.measurable_ofReal.comp measurable_contDecompCompletionTime
  rw [contGenCompletionLaw_def,
    lintegral_map ENNReal.measurable_ofReal measurable_contDecompCompletionTime,
    contGenDecompMeasure_def, lintegral_prod _ hm_comp.aemeasurable]
  have hinner : ∀ n : ℕ,
      ∫⁻ y : (ℕ → ℝ) × ℝ, ENNReal.ofReal (contDecompCompletionTime (n, y))
        ∂((Measure.infinitePi fun _ : ℕ ↦ A_law).prod B_law) =
      (n : ℝ≥0∞) * (∫⁻ a, ENNReal.ofReal a ∂A_law) + (∫⁻ b, ENNReal.ofReal b ∂B_law) := fun n ↦ by
    have hA_ae : ∀ i : ℕ, ∀ᵐ a : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ A_law), 0 ≤ a i :=
      fun i ↦ (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ici).mp
        ((Measure.infinitePi_map_eval (fun _ : ℕ ↦ A_law) i).symm ▸
          (measure_Iic_zero_eq_zero_iff.mp (contGenFailLaw_Iic_zero hh hμ₀)).mono fun _ hx ↦ hx.le)
    have hB_ae : ∀ᵐ b : ℝ ∂B_law, 0 ≤ b :=
      (measure_Iic_zero_eq_zero_iff.mp (contGenSuccLaw_Iic_zero hμ₀)).mono fun _ hx ↦ hx.le
    have hsplit : (fun y : (ℕ → ℝ) × ℝ ↦ ENNReal.ofReal (contDecompCompletionTime (n, y))) =ᵐ[
        (Measure.infinitePi fun _ : ℕ ↦ A_law).prod B_law]
        fun y ↦ (∑ i ∈ Finset.range n, ENNReal.ofReal (y.1 i)) + ENNReal.ofReal y.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr hA_ae),
        Measure.quasiMeasurePreserving_snd.ae hB_ae] with y hy1 hy2
      rw [contDecompCompletionTime_apply,
        ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ hy1 i) hy2,
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hy1 i]
    have hm_snd_b : Measurable fun y : (ℕ → ℝ) × ℝ ↦ ENNReal.ofReal y.2 :=
      ENNReal.measurable_ofReal.comp measurable_snd
    rw [lintegral_congr_ae hsplit, lintegral_add_right _ hm_snd_b]
    have hm_sum : Measurable fun y : (ℕ → ℝ) × ℝ ↦
        ∑ i ∈ Finset.range n, ENNReal.ofReal (y.1 i) :=
      Finset.measurable_sum _ fun i _ ↦
        ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_fst)
    have hfst : ∫⁻ y : (ℕ → ℝ) × ℝ, (∑ i ∈ Finset.range n, ENNReal.ofReal (y.1 i))
        ∂((Measure.infinitePi fun _ : ℕ ↦ A_law).prod B_law) =
        (n : ℝ≥0∞) * ∫⁻ a, ENNReal.ofReal a ∂A_law := by
      rw [lintegral_prod _ hm_sum.aemeasurable]; dsimp only
      simp only [lintegral_const, measure_univ, mul_one]
      have heval : ∀ i : ℕ, ∫⁻ a : ℕ → ℝ, ENNReal.ofReal (a i)
          ∂(Measure.infinitePi fun _ : ℕ ↦ A_law) = ∫⁻ x, ENNReal.ofReal x ∂A_law := fun i ↦ by
        rw [← lintegral_map ENNReal.measurable_ofReal (measurable_pi_apply i),
          Measure.infinitePi_map_eval]
      have hsum_pi : ∀ m : ℕ, ∫⁻ x : ℕ → ℝ, (∑ i ∈ Finset.range m, ENNReal.ofReal (x i))
          ∂(Measure.infinitePi fun _ : ℕ ↦ A_law) =
          (m : ℝ≥0∞) * ∫⁻ a, ENNReal.ofReal a ∂A_law := fun m ↦ by
        induction m with
        | zero => simp
        | succ k ih =>
          simp only [Finset.sum_range_succ]
          have hmk : Measurable fun x : ℕ → ℝ ↦ ENNReal.ofReal (x k) :=
            ENNReal.measurable_ofReal.comp (measurable_pi_apply k)
          rw [lintegral_add_right _ hmk, ih, heval k, Nat.cast_succ, add_mul, one_mul]
      exact hsum_pi n
    have hsnd : ∫⁻ y : (ℕ → ℝ) × ℝ, ENNReal.ofReal y.2
        ∂((Measure.infinitePi fun _ : ℕ ↦ A_law).prod B_law) =
        ∫⁻ b, ENNReal.ofReal b ∂B_law := by
      rw [← lintegral_map ENNReal.measurable_ofReal measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
    rw [hfst, hsnd]
  rw [lintegral_congr hinner, geometricMeasure_eq hp_ne, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_add, tsum_add, ← mul_assoc]
  have hsum1 : ∑' n : ℕ, ENNReal.ofReal ((1 - (p_u : ℝ)) ^ n * (p_u : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (geometricMeasure_nonneg p_u)
      (hasSum_one_geometricMeasure hp_ne).summable,
      (hasSum_one_geometricMeasure hp_ne).tsum_eq, ENNReal.ofReal_one]
  have hsum_n : ∑' n : ℕ, ENNReal.ofReal ((1 - (p_u : ℝ)) ^ n * (p_u : ℝ)) * (n : ℝ≥0∞) =
      ENNReal.ofReal ((1 - p) / p) := by
    have hterm : ∀ n : ℕ, ENNReal.ofReal ((1 - (p_u : ℝ)) ^ n * (p_u : ℝ)) * (n : ℝ≥0∞) =
        ENNReal.ofReal (((1 - (p_u : ℝ)) ^ n * (p_u : ℝ)) * (n : ℝ)) := fun n ↦ by
      rw [ENNReal.ofReal_mul (geometricMeasure_nonneg p_u n), ENNReal.ofReal_natCast]
    simp_rw [hterm]
    have hint_cast := TauCeti.Probability.integrable_cast_geometricMeasure (p := p_u)
    have hsumm : Summable fun n : ℕ ↦ ((1 - (p_u : ℝ)) ^ n * (p_u : ℝ)) * (n : ℝ) := by
      simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using
        (integrable_geometricMeasure_iff hp_ne (f := (Nat.cast : ℕ → ℝ))).mp hint_cast
    have hval : ∑' n : ℕ, ((1 - (p_u : ℝ)) ^ n * (p_u : ℝ)) * (n : ℝ) = (1 - p) / p := by
      have hm := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p_u)
      rw [integral_map (f := fun x : ℝ ↦ x)
        (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable aestronglyMeasurable_id,
        integral_geometricMeasure hp_ne] at hm
      simpa [smul_eq_mul, hp_coe] using hm
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (geometricMeasure_nonneg p_u n) (Nat.cast_nonneg n)) hsumm, hval]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hsum_n, hsum1, one_mul]
  have hp_enn_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp.1).ne'
  have hp_enn_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← hsingle, ENNReal.ofReal_div_of_pos hp.1, div_eq_mul_inv, div_eq_mul_inv, add_mul]
  congr 1
  · change ENNReal.ofReal (1 - p) * (ENNReal.ofReal p)⁻¹ * _ = _; ring
  · rw [mul_comm (ENNReal.ofReal p), mul_assoc, ENNReal.mul_inv_cancel hp_enn_ne0 hp_enn_top,
      mul_one]

theorem integrable_id_contGenCompletionLaw_iff {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) :
    Integrable (fun t : ℝ ↦ t) (contGenCompletionLaw h μ₀) ↔
      Integrable (contCumSurvival h) μ₀ := by
  have hp := contGenSuccessProb_mem_Ioo hh hμ₀
  have hT_nn : 0 ≤ᵐ[contGenCompletionLaw h μ₀] (fun t : ℝ ↦ t) :=
    (measure_Iic_zero_eq_zero_iff.mp (contGenCompletionLaw_Iic_zero hh hμ₀)).mono fun _ ht ↦ ht.le
  have hnorm_T : ∫⁻ t, ‖t‖ₑ ∂(contGenCompletionLaw h μ₀) =
      ∫⁻ t, ENNReal.ofReal t ∂(contGenCompletionLaw h μ₀) :=
    lintegral_congr_ae (hT_nn.mono fun t ht ↦ by rw [← ofReal_norm, Real.norm_of_nonneg ht])
  have hnorm_F : ∫⁻ x, ‖contCumSurvival h x‖ₑ ∂μ₀ =
      ∫⁻ x, ENNReal.ofReal (contCumSurvival h x) ∂μ₀ :=
    lintegral_congr fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (contCumSurvival_nonneg h x)]
  constructor
  · intro hT
    refine ⟨(continuous_contCumSurvival hh).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, hnorm_F]
    have hlt := hT.2
    rw [hasFiniteIntegral_def, hnorm_T, lintegral_id_contGenCompletionLaw hh hμ₀] at hlt
    calc ∫⁻ x, ENNReal.ofReal (contCumSurvival h x) ∂μ₀
      _ = (∫⁻ x, ENNReal.ofReal (contCumSurvival h x) ∂μ₀) /
            ENNReal.ofReal (contGenSuccessProb h μ₀) *
            ENNReal.ofReal (contGenSuccessProb h μ₀) :=
          (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hp.1).ne' ENNReal.ofReal_ne_top).symm
      _ < ⊤ := ENNReal.mul_lt_top hlt ENNReal.ofReal_lt_top
  · intro hF
    refine ⟨aestronglyMeasurable_id, ?_⟩
    rw [hasFiniteIntegral_def, hnorm_T, lintegral_id_contGenCompletionLaw hh hμ₀]
    have hF_lt := hF.2
    rw [hasFiniteIntegral_def, hnorm_F] at hF_lt
    exact ENNReal.div_lt_top hF_lt.ne (ENNReal.ofReal_pos.mpr hp.1).ne'

/-- **General Wald Expected Completion Time**: whenever `contCumSurvival h` is `μ₀`-integrable
(in particular for every bounded-support positive `μ₀`), `E[T] = E[F(T₀)] / E[S(T₀)]`. -/
theorem integral_id_contGenCompletionLaw {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0)
    (hF : Integrable (contCumSurvival h) μ₀) :
    ∫ t, t ∂(contGenCompletionLaw h μ₀) = contGenAttemptMean h μ₀ / contGenSuccessProb h μ₀ := by
  have hp := contGenSuccessProb_mem_Ioo hh hμ₀
  have hT_int := (integrable_id_contGenCompletionLaw_iff hh hμ₀).mpr hF
  have hT_nn : 0 ≤ᵐ[contGenCompletionLaw h μ₀] (fun t : ℝ ↦ t) :=
    (measure_Iic_zero_eq_zero_iff.mp (contGenCompletionLaw_Iic_zero hh hμ₀)).mono fun _ ht ↦ ht.le
  have hof : ENNReal.ofReal (∫ t, t ∂(contGenCompletionLaw h μ₀)) =
      ENNReal.ofReal (contGenAttemptMean h μ₀ / contGenSuccessProb h μ₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal hT_int hT_nn,
      lintegral_id_contGenCompletionLaw hh hμ₀, ENNReal.ofReal_div_of_pos hp.1,
      contGenAttemptMean_def,
      ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ (contCumSurvival_nonneg h))]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hT_nn)
    (div_nonneg (integral_nonneg (contCumSurvival_nonneg h)) hp.1.le)).mp hof


end Papers.arxiv_2609_16566
