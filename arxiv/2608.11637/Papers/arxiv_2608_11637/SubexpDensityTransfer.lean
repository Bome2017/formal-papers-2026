module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.Auxiliary
public import Papers.arxiv_2608_11637.BigJumpMoment
public import PaperLib.Probability.ExtremeValue.LocalSubexponential

/-!
# Normalized Big-Jump Measure and Subexponential Density Tail Transfer

Defines the normalized big-jump probability measure $q = \nu(\cdot \cap (1, \infty)) /
\nu((1, \infty))$ (`bigJumpProbMeasure`) and proves that it inherits local long-tailedness,
almost decrease, subexponential density / O-regular variation, and finite $\alpha$-th moment
from Condition 1.1 (`arXiv:2608.11637`, Section 3.2, lines 1296–1305 and 1350–1355).

## Main declarations

- `Papers.«arxiv-2608.11637».bigJumpProbMeasure`
- `Papers.«arxiv-2608.11637».bigJumpMeasure_Ioi_one_pos`
- `Papers.«arxiv-2608.11637».isProbabilityMeasure_bigJumpProbMeasure`
- `Papers.«arxiv-2608.11637».integrable_abs_rpow_bigJumpProbMeasure`
- `Papers.«arxiv-2608.11637».integral_id_bigJumpProbMeasure_ge_one`
- `Papers.«arxiv-2608.11637».shifted_measureReal_Ioc_isSubexponentialDensity`
- `Papers.«arxiv-2608.11637».bigJumpProbMeasure_local_conditions`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Section 3.2 (lines 1296–1305, 1350–1355).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology Asymptotics

/-! ### 1. Normalized Big-Jump Probability Measure $q$ -/

/-- Normalized probability law $q = \nu(\cdot \cap (1, \infty)) / \nu((1, \infty))$ of an
individual big jump exceeding $1$. -/
def bigJumpProbMeasure (ν : Measure ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (ν.restrict (Ioi 1)) Set.univ

lemma bigJumpProbMeasure_def (ν : Measure ℝ) :
    bigJumpProbMeasure ν = ProbabilityTheory.cond (ν.restrict (Ioi 1)) Set.univ := by rfl

section BigJumpProbAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ}

lemma bigJumpMeasure_Ioi_one_pos (hX : IsCenteredLevyProcess P X σ ν)
    (hloc : SatisfiesLocalHeavyTail ν α b) :
    0 < ν.real (Ioi 1) ∧ ν (Ioi 1) ≠ 0 ∧ ν (Ioi 1) < ∞ := by
  have hfin := hX.measure_Ioi_lt_top zero_lt_one
  obtain ⟨x, hx1, hpos⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hloc.eventually_measureReal_pos zero_lt_one)).exists
  have hr_pos : 0 < ν.real (Ioi 1) := hpos.trans_le (measureReal_mono
    (fun _ hy ↦ hx1.trans_lt hy.1) hfin.ne)
  have hne : ν (Ioi 1) ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hr_pos; exact lt_irrefl 0 hr_pos
  exact ⟨hr_pos, hne, hfin⟩

lemma isProbabilityMeasure_bigJumpProbMeasure (hX : IsCenteredLevyProcess P X σ ν)
    (hloc : SatisfiesLocalHeavyTail ν α b) :
    IsProbabilityMeasure (bigJumpProbMeasure ν) := by
  obtain ⟨_, hne, hfin⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  let : IsFiniteMeasure (ν.restrict (Ioi 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  exact cond_isProbabilityMeasure (by rw [Measure.restrict_apply_univ]; exact hne)

lemma bigJumpProbMeasure_Iic_one (ν : Measure ℝ) : bigJumpProbMeasure ν (Iic 1) = 0 := by
  simp only [bigJumpProbMeasure, ProbabilityTheory.cond, Measure.restrict_univ,
    smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
  rw [show Iic (1 : ℝ) ∩ Ioi 1 = ∅ by ext y; simp]
  simp

lemma bigJumpProbMeasure_Iic_zero (ν : Measure ℝ) : bigJumpProbMeasure ν (Iic 0) = 0 :=
  measure_mono_null (Iic_subset_Iic.mpr zero_le_one) (bigJumpProbMeasure_Iic_one ν)

lemma bigJumpProbMeasure_real_Ioc_of_one_le (ν : Measure ℝ) {x δ : ℝ} (hx : 1 ≤ x) :
    (bigJumpProbMeasure ν).real (Ioc x (x + δ)) =
      (ν.real (Ioi 1))⁻¹ * ν.real (Ioc x (x + δ)) := by
  rw [bigJumpProbMeasure, ProbabilityTheory.cond, Measure.restrict_univ, measureReal_def,
    smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (fun (y : ℝ) (hy : y ∈ Ioc x (x + δ)) ↦ hx.trans_lt hy.1),
    Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def]

lemma integrable_abs_rpow_bigJumpProbMeasure (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hloc : SatisfiesLocalHeavyTail ν α b) :
    Integrable (fun y : ℝ ↦ |y| ^ α) (bigJumpProbMeasure ν) := by
  obtain ⟨_, hne, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hν_mom := (integrable_posPart_rpow_iff hX hα).mp hmom
  rw [bigJumpProbMeasure, ProbabilityTheory.cond, Measure.restrict_univ]
  refine (hν_mom.congr_fun (fun y (hy : 1 < y) ↦ by
    rw [abs_of_pos (zero_lt_one.trans hy)]) measurableSet_Ioi).smul_measure
    (ENNReal.inv_ne_top.mpr (by rw [Measure.restrict_apply_univ]; exact hne))

lemma integral_id_bigJumpProbMeasure_ge_one (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hloc : SatisfiesLocalHeavyTail ν α b) :
    Integrable (fun y : ℝ ↦ y) (bigJumpProbMeasure ν) ∧
      1 ≤ ∫ y, y ∂(bigJumpProbMeasure ν) := by
  let q := bigJumpProbMeasure ν
  let : IsProbabilityMeasure q := isProbabilityMeasure_bigJumpProbMeasure hX hloc
  have hq_mom := integrable_abs_rpow_bigJumpProbMeasure hX hα hmom hloc
  have hq_id : Integrable (fun y : ℝ ↦ y) q :=
    (hq_mom.add (integrable_const (1 : ℝ))).mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        change ‖y‖ ≤ |y| ^ α + 1; rw [Real.norm_eq_abs]
        by_cases hy : |y| ≤ 1
        · linarith [Real.rpow_nonneg (abs_nonneg y) α]
        · linarith [Real.self_le_rpow_of_one_le (not_le.mp hy).le hα.1.le])
  have hae : ∀ᵐ y ∂q, (1 : ℝ) ≤ y := by
    rw [ae_iff, show {y : ℝ | ¬ (1 : ℝ) ≤ y} = Iio 1 by ext; simp]
    exact measure_mono_null Iio_subset_Iic_self (bigJumpProbMeasure_Iic_one ν)
  have hle := integral_mono_ae (integrable_const (1 : ℝ)) hq_id hae
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact ⟨hq_id, hle⟩

private lemma measurable_measureReal_Ioc_fin (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ) :
    Measurable (fun x : ℝ ↦ μ.real (Ioc x (x + δ))) := by
  by_cases hδ : 0 < δ
  · have hm : Monotone (fun t : ℝ ↦ μ.real (Iic t)) :=
      fun _ _ hab ↦ measureReal_mono (Iic_subset_Iic.mpr hab) (measure_ne_top μ _)
    have heq : (fun x : ℝ ↦ μ.real (Ioc x (x + δ))) =
        fun x : ℝ ↦ μ.real (Iic (x + δ)) - μ.real (Iic x) := by
      ext x
      have hd : Disjoint (Iic x) (Ioc x (x + δ)) :=
        disjoint_left.mpr fun _ h1 (h2 : _ ∈ Ioc x (x + δ)) ↦ not_lt_of_ge (mem_Iic.mp h1) h2.1
      rw [← Iic_union_Ioc_eq_Iic (by linarith : x ≤ x + δ),
        measureReal_union hd measurableSet_Ioc (measure_ne_top μ _) (measure_ne_top μ _),
        add_sub_cancel_left]
    rw [heq]; exact (hm.measurable.comp (measurable_id.add_const δ)).sub hm.measurable
  · have heq : (fun x : ℝ ↦ μ.real (Ioc x (x + δ))) = fun _ ↦ 0 := by
      ext x; rw [Ioc_eq_empty (by linarith), measureReal_empty]
    rw [heq]; exact measurable_const

/-! ### 2. Subexponential Density Tail Transfer -/

private lemma aeStronglyMeasurable_sub_Ioc {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0) volume)
    {u M : ℝ} (hu : M < u) :
    AEStronglyMeasurable (fun z : ℝ ↦ f (u - z)) (volume.restrict (Ioc 0 M)) := by
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator f
  have hg_int : Integrable (fun z : ℝ ↦ g (u - z)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hf).comp_sub_left u
  refine hg_int.aestronglyMeasurable.restrict.congr
    (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_)
  exact indicator_of_mem (by linarith [hz.2] : 0 < u - z) f

private lemma tendsto_conv_trunc_div_of_sd {f : ℝ → ℝ}
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hf_long : ∀ y : ℝ, Tendsto (fun x ↦ f (x + y) / f x) atTop (𝓝 1))
    (hf_bd : ∃ C > 0, ∀ M > 0, ∃ X > 0, ∀ x ≥ X, ∀ z ∈ Icc 0 M, f (x - z) ≤ C * f x)
    {M : ℝ} (hM : 0 < M) :
    Tendsto (fun x ↦ (∫ z in (0 : ℝ)..M, f (x - z) * f z) / f x) atTop
      (𝓝 (∫ z in Ioc 0 M, f z)) := by
  obtain ⟨Cf, _, hfb⟩ := hf_bd
  obtain ⟨X, _, hX_bd⟩ := hfb M hM
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hf_pos
  let x₀ := max (max X 1) (max (X₁ + M) (2 * M))
  have heq_f : (fun x ↦ (∫ z in (0 : ℝ)..M, f (x - z) * f z) / f x) =ᶠ[atTop]
      fun x ↦ ∫ z in Ioc 0 M, (f (x - z) / f x) * f z := by
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hfx : 0 < f x :=
      hX₁ x (by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hx)])
    rw [intervalIntegral.integral_of_le hM.le, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_; ring
  refine Tendsto.congr' heq_f.symm ?_
  rw [tendsto_iff_seq_tendsto]; intro u hu
  have hu_ev := hu.eventually_ge_atTop x₀
  have hf_ioc : IntegrableOn f (Ioc 0 M) volume := hf_int.mono_set Ioc_subset_Ioi_self
  have hmeas_seq : ∀ n : ℕ,
      AEStronglyMeasurable (fun z : ℝ ↦ if x₀ ≤ u n then (f (u n - z) / f (u n)) * f z else f z)
        (volume.restrict (Ioc 0 M)) := fun n ↦ by
    by_cases hn : x₀ ≤ u n
    · simp only [hn, ↓reduceIte]
      have hM_lt : M < u n := by
        linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hn)]
      exact (((aeStronglyMeasurable_sub_Ioc hf_int hM_lt).const_mul (f (u n))⁻¹).mul
        hf_ioc.aestronglyMeasurable).congr (Eventually.of_forall fun z ↦ by
          dsimp only [Pi.mul_apply]; rw [mul_comm (f (u n))⁻¹, ← div_eq_mul_inv])
    · simp only [hn, ↓reduceIte]; exact hf_ioc.aestronglyMeasurable
  have htend_seq : Tendsto (fun n : ℕ ↦
      ∫ z in Ioc 0 M, (if x₀ ≤ u n then (f (u n - z) / f (u n)) * f z else f z))
      atTop (𝓝 (∫ z in Ioc 0 M, f z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ max 1 Cf * f z)
      hmeas_seq (hf_ioc.const_mul (max 1 Cf)) (fun n ↦ ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_
      have hfzn : 0 ≤ f z := hf_nn z hz.1.le
      by_cases hn : x₀ ≤ u n
      · simp only [hn, ↓reduceIte]
        have hxX : X ≤ u n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
        have hfx_pos : 0 < f (u n) :=
          hX₁ (u n) (by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hn)])
        have hfxz_nn : 0 ≤ f (u n - z) := hf_nn _ (by
          linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hn), hz.2])
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hfxz_nn hfx_pos.le) hfzn)]
        have h1 := (div_le_iff₀ hfx_pos).mpr (hX_bd (u n) hxX z ⟨hz.1.le, hz.2⟩)
        exact mul_le_mul_of_nonneg_right (h1.trans (le_max_right 1 Cf)) hfzn
      · simp only [hn, ↓reduceIte, Real.norm_of_nonneg hfzn]
        exact le_mul_of_one_le_left hfzn (le_max_left 1 Cf)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun z _ ↦ ?_
      have hl : Tendsto (fun n ↦ (f (u n + (-z)) / f (u n)) * f z) atTop (𝓝 (1 * f z)) :=
        ((hf_long (-z)).comp hu).mul_const (f z)
      rw [one_mul] at hl
      refine hl.congr' (hu_ev.mono fun n hn ↦ ?_)
      dsimp only [Function.comp_def]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, sub_eq_add_neg]
  exact htend_seq.congr' (hu_ev.mono fun n hn ↦ by
    dsimp only [Function.comp_def]; refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd hn h)

private lemma intervalIntegrable_conv_of_bdd {f : ℝ → ℝ} (hf_nn : ∀ x ≥ 0, 0 ≤ f x)
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hf_bd1 : ∃ C X : ℝ, ∀ x ≥ X, ∀ z ∈ Icc (0 : ℝ) 1, f (x - z) ≤ C * f x)
    (hf_bdd_Icc : ∀ x ≥ (2 : ℝ), ∃ B : ℝ, ∀ u ∈ Icc (1 : ℝ) x, |f u| ≤ B) :
    ∀ᶠ x in atTop, IntervalIntegrable (fun z ↦ f (x - z) * f z) volume 0 x := by
  obtain ⟨C, X, hbd⟩ := hf_bd1
  filter_upwards [eventually_ge_atTop (max 2 (X + 1))] with x hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hxX : X + 1 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨B, hB⟩ := hf_bdd_Icc x hx2
  have hi1 : IntervalIntegrable (fun z ↦ f (x - z) * f z) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ((hf_int.mono_set Ioc_subset_Ioi_self).const_mul (C * f x)).mono'
      ((aeStronglyMeasurable_sub_Ioc hf_int (by linarith)).mul
        (hf_int.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_)
    have hnn1 : 0 ≤ f (x - z) := hf_nn _ (by linarith [hz.2])
    have hnn2 : 0 ≤ f z := hf_nn z hz.1.le
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
    exact mul_le_mul_of_nonneg_right (hbd x (by linarith) z ⟨hz.1.le, hz.2⟩) hnn2
  have hi2 : IntervalIntegrable (fun z ↦ f (x - z) * f z) volume 1 (x - 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hsub1 : Ioc (1 : ℝ) (x - 1) ⊆ Ioi 0 := fun _ hy ↦ zero_lt_one.trans hy.1
    have hae_sub : AEStronglyMeasurable (fun z : ℝ ↦ f (x - z))
        (volume.restrict (Ioc 1 (x - 1))) :=
      (aeStronglyMeasurable_sub_Ioc hf_int (by linarith : x - 1 < x)).mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc_left zero_le_one) le_rfl)
    refine ((hf_int.mono_set hsub1).const_mul B).mono'
      (hae_sub.mul (hf_int.mono_set hsub1).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_)
    have hnn1 : 0 ≤ f (x - z) := hf_nn _ (by linarith [hz.2])
    have hnn2 : 0 ≤ f z := hf_nn z (zero_le_one.trans hz.1.le)
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
    exact mul_le_mul_of_nonneg_right
      ((abs_le.mp (hB (x - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩)).2) hnn2
  have hi3 : IntervalIntegrable (fun z ↦ f (x - z) * f z) volume (x - 1) x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator f
    have hg_sub : IntegrableOn (fun z : ℝ ↦ g (x - z)) (Ioc (x - 1) x) volume :=
      (((integrable_indicator_iff measurableSet_Ioi).mpr hf_int).comp_sub_left x).integrableOn
    have hf_sub : IntegrableOn (fun z : ℝ ↦ f (x - z)) (Ioc (x - 1) x) volume := by
      refine hg_sub.congr ?_
      have hx0_ae : ∀ᵐ z ∂(volume.restrict (Ioc (x - 1) x)), z ≠ x := by
        rw [ae_iff, show {z : ℝ | ¬z ≠ x} = {x} by ext z; simp]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton x)) bot_le
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hx0_ae] with z hz hzx
      exact indicator_of_mem (sub_pos.mpr (lt_of_le_of_ne hz.2 hzx)) f
    have hsub2 : Ioc (x - 1) x ⊆ Ioi 0 := fun _ hy ↦ lt_of_le_of_lt (by linarith) hy.1
    refine (hf_sub.const_mul (C * f x)).mono'
      (hf_sub.aestronglyMeasurable.mul (hf_int.mono_set hsub2).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_)
    have hnn1 : 0 ≤ f (x - z) := hf_nn _ (sub_nonneg.mpr hz.2)
    have hnn2 : 0 ≤ f z := hf_nn z (by linarith [hz.1])
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2), mul_comm (C * f x)]
    have hxz_le : f z ≤ C * f x := by
      simpa [sub_sub_cancel] using
        hbd x (by linarith) (x - z) ⟨sub_nonneg.mpr hz.2, by linarith [hz.1]⟩
    exact mul_le_mul_of_nonneg_left hxz_le hnn1
  exact (hi1.trans hi2).trans hi3

private lemma tendsto_setIntegral_Ioi_atTop_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0) volume) :
    Tendsto (fun M : ℝ ↦ ∫ z in Ioi M, f z) atTop (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]; intro u hu
  have hu0 := hu.eventually_ge_atTop (0 : ℝ)
  let F : ℕ → ℝ → ℝ := fun n z ↦
    if 0 ≤ u n then (Ioi (u n)).indicator ((Ioi (0 : ℝ)).indicator f) z else 0
  have hint0 : Integrable ((Ioi (0 : ℝ)).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦ by
    by_cases hn : 0 ≤ u n
    · simp only [F, hn, ↓reduceIte]; exact hint0.aestronglyMeasurable.indicator measurableSet_Ioi
    · simp only [F, hn, ↓reduceIte]; exact aestronglyMeasurable_const
  have hlim : Tendsto (fun n : ℕ ↦ ∫ z, F n z) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖(Ioi (0 : ℝ)).indicator f z‖)
      hmeas hint0.norm (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · by_cases hn : 0 ≤ u n
      · simp only [F, hn, ↓reduceIte]; exact norm_indicator_le_norm_self _ _
      · simp only [F, hn, ↓reduceIte, norm_zero]; exact norm_nonneg _
    · refine tendsto_const_nhds.congr'
        ((hu0.and (hu.eventually_ge_atTop z)).mono fun n ⟨hn, hz⟩ ↦ ?_)
      simp only [F, hn, ↓reduceIte]
      exact (indicator_of_notMem (not_lt.mpr hz) _).symm
  rw [integral_zero] at hlim
  refine hlim.congr' (hu0.mono fun n hn ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [F, hn, ↓reduceIte]
  by_cases hz : u n < z
  · simp [hz, hn.trans_lt hz]
  · simp [hz]

private lemma isSubexponentialDensity_transfer {f₁ f₂ : ℝ → ℝ}
    (hf₁_nn : ∀ x ≥ 0, 0 ≤ f₁ x) (hf₁_int : IntegrableOn f₁ (Ioi 0) volume)
    (hf₂_sd : IsSubexponentialDensity f₂) {a : ℝ} (ha : 0 < a)
    (heq : f₁ ~[atTop] (fun x ↦ a * f₂ x))
    (hf₂_shift : ∃ C > 0, ∀ M > 0, ∃ X > 0, ∀ x ≥ X, ∀ z ∈ Icc 0 M, f₂ (x - z) ≤ C * f₂ x)
    (hf₂_intI : ∀ᶠ x in atTop, IntervalIntegrable (fun z ↦ f₂ (x - z) * f₂ z) volume 0 x)
    (hf₁_intI : ∀ᶠ x in atTop, IntervalIntegrable (fun z ↦ f₁ (x - z) * f₁ z) volume 0 x) :
    IsSubexponentialDensity f₁ := by
  have hf₂_nn := hf₂_sd.1; have hf₂_pos := hf₂_sd.2.1; have hf₂_int := hf₂_sd.2.2.1
  have hf₂_conv := hf₂_sd.2.2.2.1; have hf₂_long := hf₂_sd.2.2.2.2
  have hr_lim : Tendsto (fun x : ℝ ↦ f₁ x / (a * f₂ x)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hf₂_pos.mono fun x hx ↦ mul_ne_zero ha.ne' hx.ne')).mp heq
  have hf₁_pos : ∀ᶠ x in atTop, 0 < f₁ x := by
    filter_upwards [hf₂_pos, hr_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
      x hx hlt
    exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos ha hx)).trans
      ((lt_div_iff₀ (mul_pos ha hx)).mp hlt)
  have hf₁_long : ∀ y : ℝ, Tendsto (fun x ↦ f₁ (x + y) / f₁ x) atTop (𝓝 1) := fun y ↦ by
    have hshift : Tendsto (fun x : ℝ ↦ f₁ (x + y) / (a * f₂ (x + y))) atTop (𝓝 1) :=
      hr_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := y)))
    have hprod := (hshift.div hr_lim one_ne_zero).mul (hf₂_long y)
    rw [div_one, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [((tendsto_id.atTop_add (tendsto_const_nhds (x := y))).eventually hf₂_pos),
      hf₂_pos, hf₁_pos] with x hx1 hx2 hf1x
    dsimp only [Pi.div_apply, id_eq] at hx1 ⊢; field_simp [ha.ne', hx1.ne', hx2.ne', hf1x.ne']
  obtain ⟨C₂, hC₂_pos, hbd₂⟩ := hf₂_shift
  have hf₁_bd : ∃ C₁ > 0, ∀ M > 0, ∃ X > 0, ∀ x ≥ X, ∀ z ∈ Icc 0 M, f₁ (x - z) ≤ C₁ * f₁ x := by
    refine ⟨4 * C₂, by positivity, fun M hM ↦ ?_⟩
    obtain ⟨X₂, _, hbd⟩ := hbd₂ M hM
    obtain ⟨X₃, hX₃⟩ := eventually_atTop.mp (hf₂_pos.and (hr_lim.eventually
      ((gt_mem_nhds (by norm_num : (1 : ℝ) < 2)).and
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))))
    refine ⟨max (X₂ + M) (max (X₃ + M) 1), by positivity, fun x hx z hz ↦ ?_⟩
    have hxX₂ : X₂ ≤ x := by linarith [(le_max_left _ _).trans hx, hM]
    have hxz₃ : X₃ ≤ x - z := by
      linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hx), hz.2]
    have hxX₃ : X₃ ≤ x := by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hx), hz.1]
    obtain ⟨hfxz_p, hxz_hi, _⟩ := hX₃ (x - z) hxz₃
    obtain ⟨hfx_p, _, hx_lo⟩ := hX₃ x hxX₃
    have h1 : f₁ (x - z) ≤ 2 * (a * f₂ (x - z)) := (div_lt_iff₀ (mul_pos ha hfxz_p)).mp hxz_hi |>.le
    have h2 : a * f₂ x ≤ 2 * f₁ x := by
      have h := (lt_div_iff₀ (mul_pos ha hfx_p)).mp hx_lo; linarith
    have h3 : f₂ (x - z) ≤ C₂ * f₂ x := hbd x hxX₂ z hz
    calc f₁ (x - z) ≤ 2 * (a * f₂ (x - z)) := h1
      _ ≤ 2 * (a * (C₂ * f₂ x)) := by gcongr
      _ = 2 * C₂ * (a * f₂ x) := by ring
      _ ≤ 2 * C₂ * (2 * f₁ x) := by gcongr
      _ = (4 * C₂) * f₁ x := by ring
  refine ⟨hf₁_nn, hf₁_pos, hf₁_int, ?_, hf₁_long⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let I₁ := ∫ z in Ioi (0 : ℝ), f₁ z
  let I₂ := ∫ z in Ioi (0 : ℝ), f₂ z
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi fun z hz ↦ hf₁_nn z hz.le
  have hI₂_pos : 0 < I₂ := hf₂_sd.setIntegral_pos
  let η := min (1 / 4) (ε / (16 * (2 * a * I₂ + 2 * I₁ + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨X_r, hX_r⟩ := eventually_atTop.mp ((hf₂_pos.and hf₁_pos).and
    (hr_lim.eventually (Metric.ball_mem_nhds (1 : ℝ) hη_pos)))
  obtain ⟨M, hM1, hM_int1, hM_int2, hM_xr⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and
      ((tendsto_setIntegral_Ioi_atTop_zero hf₁_int).eventually (gt_mem_nhds hη_pos) |>.and
        ((tendsto_setIntegral_Ioi_atTop_zero hf₂_int).eventually
          (gt_mem_nhds (by positivity : 0 < η / (4 * (a + 1)))) |>.and
          (eventually_ge_atTop X_r)))).exists
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hL₁ := tendsto_conv_trunc_div_of_sd hf₁_nn hf₁_pos hf₁_int hf₁_long hf₁_bd hM_pos
  have hL₂ := tendsto_conv_trunc_div_of_sd hf₂_nn hf₂_pos hf₂_int hf₂_long ⟨C₂, hC₂_pos, hbd₂⟩
    hM_pos
  have huM : Ioc 0 M ∪ Ioi M = Ioi 0 := by
    ext t; simp only [mem_union, mem_Ioc, mem_Ioi]; constructor <;> intro ht
    · rcases ht with ⟨h1, _⟩ | h1 <;> linarith
    · exact by_cases (fun hm : t ≤ M ↦ Or.inl ⟨ht, hm⟩) (fun hm ↦ Or.inr (not_le.mp hm))
  have hM_diff1 : ∫ z in Ioi M, f₁ z = I₁ - ∫ z in Ioc 0 M, f₁ z := by
    dsimp only [I₁]
    rw [← huM, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf₁_int.mono_set Ioc_subset_Ioi_self) (hf₁_int.mono_set (Ioi_subset_Ioi hM_pos.le))]
    ring
  have hM_diff2 : ∫ z in Ioi M, f₂ z = I₂ - ∫ z in Ioc 0 M, f₂ z := by
    dsimp only [I₂]
    rw [← huM, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf₂_int.mono_set Ioc_subset_Ioi_self) (hf₂_int.mono_set (Ioi_subset_Ioi hM_pos.le))]
    ring
  have hmid₂_lim : Tendsto (fun x : ℝ ↦ (∫ z in M..(x - M), f₂ (x - z) * f₂ z) / f₂ x) atTop
      (𝓝 (2 * ∫ z in Ioi M, f₂ z)) := by
    have heq_m : (fun x : ℝ ↦ (∫ z in M..(x - M), f₂ (x - z) * f₂ z) / f₂ x) =ᶠ[atTop]
        fun x ↦ (∫ z in (0 : ℝ)..x, f₂ (x - z) * f₂ z) / f₂ x -
          2 * ((∫ z in (0 : ℝ)..M, f₂ (x - z) * f₂ z) / f₂ x) := by
      filter_upwards [eventually_ge_atTop (2 * M), hf₂_intI] with x hx hix
      have h0M : IntervalIntegrable (fun z ↦ f₂ (x - z) * f₂ z) volume 0 M :=
        hix.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (mem_uIcc.mpr (Or.inl ⟨hM_pos.le, by linarith⟩)))
      have hMxM : IntervalIntegrable (fun z ↦ f₂ (x - z) * f₂ z) volume M (x - M) :=
        hix.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hM_pos.le, by linarith⟩))
          (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
      have hxMx : IntervalIntegrable (fun z ↦ f₂ (x - z) * f₂ z) volume (x - M) x :=
        hix.mono_set (uIcc_subset_uIcc
          (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) right_mem_uIcc)
      have hsym : ∫ z in (x - M)..x, f₂ (x - z) * f₂ z = ∫ z in (0 : ℝ)..M, f₂ (x - z) * f₂ z := by
        have hsub := (intervalIntegral.integral_comp_sub_left
          (fun t ↦ f₂ (x - t) * f₂ t) x (a := 0) (b := M)).symm
        simp only [sub_zero] at hsub
        rw [hsub]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        rw [sub_sub_cancel, mul_comm]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h0M (hMxM.trans hxMx)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hMxM hxMx
      rw [hsym] at hsplit2; rw [← hsplit, ← hsplit2]; ring
    refine Tendsto.congr' heq_m.symm ?_
    rw [show 2 * ∫ z in Ioi M, f₂ z = 2 * I₂ - 2 * ∫ z in Ioc 0 M, f₂ z by rw [hM_diff2]; ring]
    exact hf₂_conv.sub (hL₂.const_mul 2)
  have hmid₂_bd : ∀ᶠ x in atTop,
      (∫ z in M..(x - M), f₂ (x - z) * f₂ z) / f₂ x < η / (a + 1) := by
    have ha1 : a + 1 ≠ 0 := by linarith
    have h2 : 2 * ∫ z in Ioi M, f₂ z < η / (2 * (a + 1)) := by
      calc 2 * ∫ z in Ioi M, f₂ z < 2 * (η / (4 * (a + 1))) := by linarith
        _ = η / (2 * (a + 1)) := by field_simp; ring
    exact hmid₂_lim.eventually (gt_mem_nhds (lt_trans h2 (by
      have : 0 < η / (2 * (a + 1)) := by positivity
      have h_eq : η / (a + 1) = 2 * (η / (2 * (a + 1))) := by field_simp
      rw [h_eq]; linarith)))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (max (2 * M) M)).and <|
    hf₁_intI.and <|
    hf₂_intI.and <|
    (hL₁.eventually (Metric.ball_mem_nhds _ hη_pos)).and <|
    hmid₂_bd
  refine ⟨max X₀ M, fun x hx ↦ ?_⟩
  obtain ⟨hx2M, hix₁, hix₂, hL₁x, hmid₂x⟩ := hX₀ x ((le_max_left X₀ M).trans hx)
  have hxM : M ≤ x := (le_max_right X₀ M).trans hx
  have hxXr : X_r ≤ x := hM_xr.trans hxM
  obtain ⟨⟨hfx₂, hfx₁⟩, hrx⟩ := hX_r x hxXr
  have hx2M' : 2 * M ≤ x := (le_max_left (2 * M) M).trans hx2M
  have h0M : IntervalIntegrable (fun z ↦ f₁ (x - z) * f₁ z) volume 0 M :=
    hix₁.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (mem_uIcc.mpr (Or.inl ⟨hM_pos.le, by linarith⟩)))
  have hMxM : IntervalIntegrable (fun z ↦ f₁ (x - z) * f₁ z) volume M (x - M) :=
    hix₁.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hM_pos.le, by linarith⟩))
      (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hxMx : IntervalIntegrable (fun z ↦ f₁ (x - z) * f₁ z) volume (x - M) x :=
    hix₁.mono_set (uIcc_subset_uIcc
      (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) right_mem_uIcc)
  have hsym₁ : ∫ z in (x - M)..x, f₁ (x - z) * f₁ z = ∫ z in (0 : ℝ)..M, f₁ (x - z) * f₁ z := by
    have hsub := (intervalIntegral.integral_comp_sub_left
      (fun t ↦ f₁ (x - t) * f₁ t) x (a := 0) (b := M)).symm
    simp only [sub_zero] at hsub
    rw [hsub]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [sub_sub_cancel, mul_comm]
  have hsplit_eq : (∫ z in (0 : ℝ)..x, f₁ (x - z) * f₁ z) / f₁ x =
      2 * ((∫ z in (0 : ℝ)..M, f₁ (x - z) * f₁ z) / f₁ x) +
        (∫ z in M..(x - M), f₁ (x - z) * f₁ z) / f₁ x := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals h0M (hMxM.trans hxMx)
    have h2 := intervalIntegral.integral_add_adjacent_intervals hMxM hxMx
    rw [hsym₁] at h2; rw [← h1, ← h2]; ring
  have hmid₁_bd : (∫ z in M..(x - M), f₁ (x - z) * f₁ z) / f₁ x ≤ 8 * η := by
    have hnum_le : ∫ z in M..(x - M), f₁ (x - z) * f₁ z ≤
        (2 * a) ^ 2 * ∫ z in M..(x - M), f₂ (x - z) * f₂ z := by
      have hMxM2 : IntervalIntegrable (fun z ↦ f₂ (x - z) * f₂ z) volume M (x - M) :=
        hix₂.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hM_pos.le, by linarith⟩))
          (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) hMxM (hMxM2.const_mul _) fun z hz ↦ ?_
      have hz_xr : X_r ≤ z := hM_xr.trans hz.1
      have hxz_xr : X_r ≤ x - z := hM_xr.trans (by linarith [hz.2])
      obtain ⟨⟨h1p, _⟩, hr1⟩ := hX_r (x - z) hxz_xr
      obtain ⟨⟨h2p, _⟩, hr2⟩ := hX_r z hz_xr
      rw [Real.dist_eq] at hr1 hr2
      have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hb1 : f₁ (x - z) ≤ 2 * a * f₂ (x - z) := by
        have hlt1 : f₁ (x - z) / (a * f₂ (x - z)) ≤ 2 := by linarith [(abs_lt.mp hr1).2]
        exact ((div_le_iff₀ (mul_pos ha h1p)).mp hlt1).trans_eq (by ring)
      have hb2 : f₁ z ≤ 2 * a * f₂ z := by
        have hlt2 : f₁ z / (a * f₂ z) ≤ 2 := by linarith [(abs_lt.mp hr2).2]
        exact ((div_le_iff₀ (mul_pos ha h2p)).mp hlt2).trans_eq (by ring)
      calc f₁ (x - z) * f₁ z ≤ (2 * a * f₂ (x - z)) * (2 * a * f₂ z) :=
            mul_le_mul hb1 hb2 (hf₁_nn z (hM_pos.le.trans hz.1)) (by positivity)
        _ = (2 * a) ^ 2 * (f₂ (x - z) * f₂ z) := by ring
    have hden_ge : (1 / 2) * (a * f₂ x) ≤ f₁ x := by
      rw [Real.dist_eq] at hrx
      have hη1 : η ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
      have hlt : (1 / 2 : ℝ) ≤ f₁ x / (a * f₂ x) := by linarith [(abs_lt.mp hrx).1]
      exact (le_div_iff₀ (mul_pos ha hfx₂)).mp hlt
    have hmid2_nn : 0 ≤ (2 * a) ^ 2 * ∫ z in M..(x - M), f₂ (x - z) * f₂ z :=
      mul_nonneg (sq_nonneg _)
        (intervalIntegral.integral_nonneg (by linarith [hx2M']) fun z hz ↦
          mul_nonneg (hf₂_nn _ (by linarith [hz.2, hM_pos])) (hf₂_nn z (hM_pos.le.trans hz.1)))
    calc (∫ z in M..(x - M), f₁ (x - z) * f₁ z) / f₁ x
        ≤ ((2 * a) ^ 2 * ∫ z in M..(x - M), f₂ (x - z) * f₂ z) / ((1 / 2) * (a * f₂ x)) :=
          div_le_div₀ hmid2_nn hnum_le (by positivity) hden_ge
      _ = 8 * a * ((∫ z in M..(x - M), f₂ (x - z) * f₂ z) / f₂ x) := by
          field_simp [ha.ne', hfx₂.ne']; ring
      _ ≤ 8 * a * (η / (a + 1)) := by gcongr
      _ = (8 * η) * (a / (a + 1)) := by ring
      _ ≤ (8 * η) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = 8 * η := by ring
  have hmid₁_nn : 0 ≤ (∫ z in M..(x - M), f₁ (x - z) * f₁ z) / f₁ x :=
    div_nonneg (intervalIntegral.integral_nonneg (by linarith [hx2M']) fun z hz ↦
      mul_nonneg (hf₁_nn _ (by linarith [hz.2, hM_pos])) (hf₁_nn z (hM_pos.le.trans hz.1)))
      hfx₁.le
  rw [Real.dist_eq] at hL₁x ⊢
  have hI_diff : |(∫ z in Ioc 0 M, f₁ z) - I₁| < η := by
    rw [show (∫ z in Ioc 0 M, f₁ z) - I₁ = -(∫ z in Ioi M, f₁ z) by rw [hM_diff1]; ring, abs_neg,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun z hz ↦
        hf₁_nn z (hM_pos.le.trans hz.le))]
    exact hM_int1
  rw [hsplit_eq]
  have hη_eps : 12 * η < ε := by
    have h1 := min_le_right (1 / 4 : ℝ) (ε / (16 * (2 * a * I₂ + 2 * I₁ + 1)))
    have hden1 : 1 ≤ 2 * a * I₂ + 2 * I₁ + 1 := by linarith [mul_pos ha hI₂_pos]
    have h2 : ε / (16 * (2 * a * I₂ + 2 * I₁ + 1)) ≤ ε / 16 :=
      div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
    linarith
  exact abs_lt.mpr
    ⟨by linarith [(abs_lt.mp hL₁x).1, (abs_lt.mp hI_diff).1],
     by linarith [(abs_lt.mp hL₁x).2, (abs_lt.mp hI_diff).2]⟩

lemma shifted_measureReal_Ioc_isSubexponentialDensity {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] {α δ : ℝ} (hα : 0 < α)
    (had₂ : IsAlmostDecreasing (fun x ↦ μ₂.real (Ioc x (x + δ))))
    (hsd₂ : IsSubexponentialDensity (fun x ↦ x ^ α * μ₂.real (Ioc x (x + δ))))
    (hfin₂ : μ₂ (Ioi 1) < ∞) {a : ℝ} (ha : 0 < a)
    (heq : (fun x ↦ μ₁.real (Ioc x (x + δ))) ~[atTop] fun x ↦ a * μ₂.real (Ioc x (x + δ))) :
    let f₁ := fun x : ℝ ↦ x ^ α * μ₁.real (Ioc x (x + δ))
    IntegrableOn f₁ (Ioi 0) volume → IsSubexponentialDensity f₁ := by
  intro f₁ hf₁_int
  let g₂ := fun x : ℝ ↦ μ₂.real (Ioc x (x + δ))
  let f₂ := fun x : ℝ ↦ x ^ α * g₂ x
  have heq_f : f₁ ~[atTop] (fun x ↦ a * f₂ x) :=
    (IsEquivalent.refl.mul heq).congr_right
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply, f₂, g₂]; ring)
  have hlt_long : ∀ y : ℝ, Tendsto (fun x ↦ g₂ (x + y) / g₂ x) atTop (𝓝 1) := fun y ↦ by
    have hp := hsd₂.2.2.2.2 y
    have hpow : Tendsto (fun x : ℝ ↦ x ^ α / (x + y) ^ α) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ ((1 + y * x⁻¹) ^ α)⁻¹) atTop (𝓝 (((1 + y * 0) ^ α)⁻¹)) :=
        ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul y)).rpow_const
          (Or.inl (by norm_num : (1 + y * (0 : ℝ)) ≠ 0))).inv₀ (by norm_num)
      simp only [mul_zero, add_zero, Real.one_rpow, inv_one] at h1
      refine h1.congr' ((eventually_gt_atTop (max 0 (-y))).mono fun x hx ↦ ?_)
      have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hxy : 0 < x + y := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
      rw [show 1 + y * x⁻¹ = (x + y) / x by field_simp [hx0.ne'],
        Real.div_rpow hxy.le hx0.le, inv_div]
    have hm := hp.mul hpow
    rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-y)), hsd₂.2.1] with x hx hfx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxy : 0 < x + y := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
    have hxp : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
    have hxyp : 0 < (x + y) ^ α := Real.rpow_pos_of_pos hxy α
    dsimp only [f₂, g₂]; field_simp [hxp.ne', hxyp.ne']
  obtain ⟨c_ad, hc_ad, x_ad, _, h_ad⟩ := had₂.exists_bound
  have hf₂_shift : ∃ C > 0, ∀ M > 0, ∃ X > 0, ∀ x ≥ X, ∀ z ∈ Icc 0 M, f₂ (x - z) ≤ C * f₂ x := by
    refine ⟨2 * c_ad⁻¹, by positivity, fun M _ ↦ ?_⟩
    obtain ⟨X, hX⟩ := eventually_atTop.mp <|
      ((hlt_long (-M)).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).and hsd₂.2.1
    refine ⟨max (x_ad + M) (max X (M + 1)), by positivity, fun x hx z hz ↦ ?_⟩
    have hxM : X ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hxad : x_ad ≤ x - M := by linarith [(le_max_left _ _).trans hx]
    have hxz_pos : 0 < x - z := by
      linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hx), hz.2]
    have hx0 : 0 < x := by linarith [hz.1]
    obtain ⟨hlim, hfxp⟩ := hX x hxM
    have hgx_pos : 0 < g₂ x := pos_of_mul_pos_right hfxp (Real.rpow_pos_of_pos hx0 α).le
    have hg_ad : g₂ (x - z) ≤ c_ad⁻¹ * g₂ (x - M) :=
      (le_inv_mul_iff₀ hc_ad).mpr (h_ad (x - M) hxad (x - z) (by linarith [hz.2]))
    have hg_m : g₂ (x - M) ≤ 2 * g₂ x :=
      (div_lt_iff₀ hgx_pos).mp (by simpa only [← sub_eq_add_neg] using hlim) |>.le
    have hpow_le : (x - z) ^ α ≤ x ^ α := Real.rpow_le_rpow hxz_pos.le (by linarith [hz.1]) hα.le
    calc f₂ (x - z) = (x - z) ^ α * g₂ (x - z) := rfl
      _ ≤ x ^ α * (c_ad⁻¹ * (2 * g₂ x)) :=
          mul_le_mul hpow_le
            (hg_ad.trans (mul_le_mul_of_nonneg_left hg_m (inv_nonneg.mpr hc_ad.le)))
            measureReal_nonneg (Real.rpow_nonneg hx0.le α)
      _ = (2 * c_ad⁻¹) * f₂ x := by dsimp [f₂]; ring
  have hf₂_bdd : ∀ x ≥ (2 : ℝ), ∃ B : ℝ, ∀ u ∈ Icc (1 : ℝ) x, |f₂ u| ≤ B := fun x _ ↦
    ⟨x ^ α * μ₂.real (Ioi 1), fun u hu ↦ by
      have hnn : 0 ≤ f₂ u :=
        mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hu.1) _) measureReal_nonneg
      rw [abs_of_nonneg hnn]
      have hsub : Ioc u (u + δ) ⊆ Ioi 1 := fun _ ht ↦ hu.1.trans_lt ht.1
      exact mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans hu.1) hu.2 hα.le)
        (measureReal_mono hsub hfin₂.ne) measureReal_nonneg (Real.rpow_nonneg (by linarith) _)⟩
  have hf₁_bdd : ∀ x ≥ (2 : ℝ), ∃ B : ℝ, ∀ u ∈ Icc (1 : ℝ) x, |f₁ u| ≤ B := fun x _ ↦
    ⟨x ^ α * 1, fun u hu ↦ by
      have hnn : 0 ≤ f₁ u :=
        mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hu.1) _) measureReal_nonneg
      rw [abs_of_nonneg hnn]
      exact mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans hu.1) hu.2 hα.le)
        ((measureReal_mono (subset_univ _) (measure_ne_top μ₁ _)).trans_eq probReal_univ)
        measureReal_nonneg (Real.rpow_nonneg (by linarith) _)⟩
  have hf₁_nn : ∀ x ≥ 0, 0 ≤ f₁ x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg hx α) measureReal_nonneg
  obtain ⟨C₂, _, hshift⟩ := id hf₂_shift
  obtain ⟨X₁, _, hbd₁⟩ := hshift 1 zero_lt_one
  have hf₂_intI := intervalIntegrable_conv_of_bdd (fun x hx ↦ hsd₂.1 x hx) hsd₂.2.2.1
    ⟨C₂, X₁, hbd₁⟩ hf₂_bdd
  have hf₁_intI := intervalIntegrable_conv_of_bdd hf₁_nn hf₁_int (by
    have hr := (isEquivalent_iff_tendsto_one (hsd₂.2.1.mono fun x hx ↦
      mul_ne_zero ha.ne' hx.ne')).mp heq_f
    obtain ⟨X₃, hX₃⟩ := eventually_atTop.mp (hsd₂.2.1.and (hr.eventually
      ((gt_mem_nhds (by norm_num : (1 : ℝ) < 2)).and
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))))
    refine ⟨4 * C₂, max (X₁ + 1) (max (X₃ + 1) 1), fun x hx z hz ↦ ?_⟩
    obtain ⟨h1p, h1hi, _⟩ :=
      hX₃ (x - z) (by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hx), hz.2])
    obtain ⟨h2p, _, h2lo⟩ :=
      hX₃ x (by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hx), hz.1])
    have h1 := (div_lt_iff₀ (mul_pos ha h1p)).mp h1hi |>.le
    have h2 : a * f₂ x ≤ 2 * f₁ x := by have := (lt_div_iff₀ (mul_pos ha h2p)).mp h2lo; linarith
    have h3 : f₂ (x - z) ≤ C₂ * f₂ x := hbd₁ x (by linarith [(le_max_left _ _).trans hx]) z hz
    calc f₁ (x - z) ≤ 2 * (a * f₂ (x - z)) := h1
      _ ≤ 2 * (a * (C₂ * f₂ x)) := by gcongr
      _ = 2 * C₂ * (a * f₂ x) := by ring
      _ ≤ 2 * C₂ * (2 * f₁ x) := by gcongr
      _ = 4 * C₂ * f₁ x := by ring) hf₁_bdd
  exact isSubexponentialDensity_transfer hf₁_nn hf₁_int hsd₂ ha heq_f hf₂_shift hf₂_intI hf₁_intI

lemma bigJumpProbMeasure_local_conditions (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hb : SatisfiesFluctuationScale P X α b)
    (hloc : SatisfiesLocalHeavyTail ν α b) {δ : ℝ} (hδ : 0 < δ) :
    IsLocalLongTailed (bigJumpProbMeasure ν) δ ∧
      IsAlmostDecreasing (fun x ↦ (bigJumpProbMeasure ν).real (Ioc x (x + δ))) ∧
      (IsSubexponentialDensity (fun x ↦ x ^ α * (bigJumpProbMeasure ν).real (Ioc x (x + δ))) ∨
        IsORegularlyVarying (fun x ↦ x ^ α * (bigJumpProbMeasure ν).real (Ioc x (x + δ)))) := by
  let q := bigJumpProbMeasure ν
  let : IsProbabilityMeasure q := isProbabilityMeasure_bigJumpProbMeasure hX hloc
  obtain ⟨hr_pos, _, hfin⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hr_inv : 0 < (ν.real (Ioi 1))⁻¹ := inv_pos.mpr hr_pos
  have heq_q : (fun x : ℝ ↦ q.real (Ioc x (x + δ))) =ᶠ[atTop]
      fun x ↦ (ν.real (Ioi 1))⁻¹ * ν.real (Ioc x (x + δ)) :=
    (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ bigJumpProbMeasure_real_Ioc_of_one_le ν hx
  have hllt : IsLocalLongTailed q δ := by
    rw [isLocalLongTailed_iff]; refine ⟨hδ, ?_, fun y ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop (1 : ℝ),
        hloc.eventually_measureReal_pos hδ] with x hx hpos
      rw [bigJumpProbMeasure_real_Ioc_of_one_le ν hx]; positivity
    · have h1 (ε : ℝ) (hε : 0 < ε) := prop_2070_eventually_lt hα hb hloc (K := 1) zero_le_one hδ hε
      have hby := (hb.tendsto_atTop (zero_lt_one.trans hα.1)).eventually_ge_atTop |y|
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (eventually_ge_atTop (max 1 (1 - y)) |>.and
        (hby.and (h1 ε hε)))
      refine ⟨X₀, fun x hx ↦ ?_⟩
      obtain ⟨hx1, hbyx, hins⟩ := hX₀ x hx
      rw [bigJumpProbMeasure_real_Ioc_of_one_le ν ((le_max_left _ _).trans hx1),
        bigJumpProbMeasure_real_Ioc_of_one_le ν (by linarith [(le_max_right _ _).trans hx1]),
        mul_div_mul_left _ _ hr_inv.ne', Real.dist_eq]
      simpa only [sub_neg_eq_add] using hins (-y) (by
        rw [one_mul]; exact ⟨by linarith [(abs_le.mp hbyx).2], by linarith [(abs_le.mp hbyx).1]⟩)
  have had_q : IsAlmostDecreasing (fun x ↦ q.real (Ioc x (x + δ))) :=
    ((hloc.isAlmostDecreasing hδ).const_mul hr_inv).of_isEquivalent
      (fun _ _ ↦ measureReal_nonneg) (EventuallyEq.isEquivalent heq_q)
  refine ⟨hllt, had_q, ?_⟩
  rcases hloc.subexp_or_orv hδ with hsd | hor
  · left
    have hq_meas : Measurable (fun x : ℝ ↦ x ^ α * q.real (Ioc x (x + δ))) :=
      (measurable_id.pow_const α).mul (measurable_measureReal_Ioc_fin q δ)
    have hq_ioc : IntegrableOn (fun x : ℝ ↦ x ^ α * q.real (Ioc x (x + δ))) (Ioc 0 1) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
        hq_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) measureReal_nonneg)]
      have hx_pow : x ^ α ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by linarith [hα.1])
      have hq_le : q.real (Ioc x (x + δ)) ≤ 1 :=
        (measureReal_mono (subset_univ _) (measure_ne_top q _)).trans_eq probReal_univ
      exact (mul_le_mul_of_nonneg_right hx_pow measureReal_nonneg).trans (by linarith)
    have hq_ioi : IntegrableOn (fun x : ℝ ↦ x ^ α * q.real (Ioc x (x + δ))) (Ioi 1) volume := by
      have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := fun _ hy ↦ zero_lt_one.trans hy
      refine ((hsd.2.2.1.mono_set hsub).const_mul (ν.real (Ioi 1))⁻¹).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_)
      dsimp only; rw [bigJumpProbMeasure_real_Ioc_of_one_le ν hx.le]; ring
    have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
      ext t; simp only [mem_union, mem_Ioc, mem_Ioi]; constructor <;> intro ht
      · rcases ht with ⟨h1, _⟩ | h1 <;> linarith
      · exact by_cases (fun hm : t ≤ 1 ↦ Or.inl ⟨ht, hm⟩) (fun hm ↦ Or.inr (not_le.mp hm))
    have hq_int : IntegrableOn (fun x : ℝ ↦ x ^ α * q.real (Ioc x (x + δ))) (Ioi 0) volume :=
      hu ▸ hq_ioc.union hq_ioi
    exact shifted_measureReal_Ioc_isSubexponentialDensity (zero_lt_one.trans hα.1)
      (hloc.isAlmostDecreasing hδ) hsd hfin hr_inv (EventuallyEq.isEquivalent heq_q) hq_int
  · right
    have heq_f : (fun x : ℝ ↦ x ^ α * q.real (Ioc x (x + δ))) =ᶠ[atTop]
        fun x ↦ (ν.real (Ioi 1))⁻¹ * (x ^ α * ν.real (Ioc x (x + δ))) :=
      heq_q.mono fun x hx ↦ by dsimp only at *; rw [hx]; ring
    exact ((isSlowlyVarying_const hr_inv).isORegularlyVarying.mul hor).congr heq_f.symm

end BigJumpProbAPI

end Papers.arxiv_2608_11637
