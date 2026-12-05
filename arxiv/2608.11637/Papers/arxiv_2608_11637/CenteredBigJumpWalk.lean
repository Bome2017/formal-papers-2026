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

public import Papers.arxiv_2608_11637.BigJumpWalks

import PaperLib.Probability.RandomWalk.LocalSubexponentialWalk

/-!
# Centered Big-Jump Random Walk Asymptotics (Proposition 3.7)

Defines the centered big-jump probability measure `centeredBigJumpProbMeasure ν` (law of
$Y_1 - m$ where $Y_1 \sim q$ and $m = \mathbf{E}[Y_1] = \mathrm{bigJumpMean}\ \nu$), establishes its
mean zero, $\alpha$-th moment, convolution-power shift identity, local long-tailedness, almost
decrease, subexponential/O-regular-variation transfer, and scale-$x^{1/\alpha}$ insensitivity, and
proves Proposition 3.7 (`prop_305_tendsto` = `\label{eqn.3261}`, and the repaired large-level
version `prop_305_bound` of `\label{eqn.3262}`).

## Main declarations

- `Papers.«arxiv-2608.11637».bigJumpMean`
- `Papers.«arxiv-2608.11637».centeredBigJumpProbMeasure`
- `Papers.«arxiv-2608.11637».bigJumpProbMeasure_real_mul_bigJumpMean_eq`
- `Papers.«arxiv-2608.11637».convolutionPower_centeredBigJumpProbMeasure`
- `Papers.«arxiv-2608.11637».prop_305_tendsto`
- `Papers.«arxiv-2608.11637».prop_305_bound`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Section 3.2 (lines 1296–1311, 1396–1445):
  `\label{Prop.305}`, `\label{eqn.3261}`, and `\label{eqn.3262}`.

## Formalization notes

- `26LocalProbSub1001.tex` Proposition 3.7 (3.40) (L1403–1406) omits a large-level
  threshold $x \ge x_0$: for $n = 1$ and small $x \ge \theta$, $\nu(x + \Delta_\delta) = 0$ on
  distributions supported on $(1, \infty)$ while $\mathbf{P}(\widetilde{S}_1 \in x + \Delta_\delta)
  > 0$. `prop_305_bound` states and proves the sharp repaired bound for $x \ge \max(x_0, \theta n)$;
  see `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology Asymptotics

/-! ### 1. Centered Big-Jump Measure and Convolution Shift Identity -/

/-- Mean $m = \mathbf{E}[Y_1] = \int y\,q(dy)$ of a normalized big jump exceeding $1$. -/
def bigJumpMean (ν : Measure ℝ) : ℝ :=
  ∫ y : ℝ, y ∂(bigJumpProbMeasure ν)

lemma bigJumpMean_def (ν : Measure ℝ) :
    bigJumpMean ν = ∫ y : ℝ, y ∂(bigJumpProbMeasure ν) := by rfl

/-- Centered single-step law of $\widetilde{Y}_1 = Y_1 - m$. -/
def centeredBigJumpProbMeasure (ν : Measure ℝ) : Measure ℝ :=
  (bigJumpProbMeasure ν).map (fun y ↦ y - bigJumpMean ν)

lemma centeredBigJumpProbMeasure_def (ν : Measure ℝ) :
    centeredBigJumpProbMeasure ν = (bigJumpProbMeasure ν).map (fun y ↦ y - bigJumpMean ν) := by
  rfl

section CenteredBigJumpAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ}

lemma bigJumpMean_ge_one (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hloc : SatisfiesLocalHeavyTail ν α b) :
    Integrable (fun y : ℝ ↦ y) (bigJumpProbMeasure ν) ∧ 1 ≤ bigJumpMean ν :=
  integral_id_bigJumpProbMeasure_ge_one hX hα hmom hloc

lemma bigJumpProbMeasure_real_mul_bigJumpMean_eq (hX : IsCenteredLevyProcess P X σ ν)
    (hloc : SatisfiesLocalHeavyTail ν α b) :
    ν.real (Ioi 1) * bigJumpMean ν = ∫ y in Ioi (1 : ℝ), y ∂ν := by
  obtain ⟨hr_pos, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  rw [bigJumpMean_def, bigJumpProbMeasure_def, ProbabilityTheory.cond, Measure.restrict_univ,
    Measure.restrict_apply_univ, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]

lemma isProbabilityMeasure_centeredBigJumpProbMeasure (hX : IsCenteredLevyProcess P X σ ν)
    (hloc : SatisfiesLocalHeavyTail ν α b) :
    IsProbabilityMeasure (centeredBigJumpProbMeasure ν) := by
  let : IsProbabilityMeasure (bigJumpProbMeasure ν) :=
    isProbabilityMeasure_bigJumpProbMeasure hX hloc
  rw [centeredBigJumpProbMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_id.sub_const _).aemeasurable).mpr inferInstance

lemma integral_id_centeredBigJumpProbMeasure (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hloc : SatisfiesLocalHeavyTail ν α b) :
    ∫ y : ℝ, y ∂(centeredBigJumpProbMeasure ν) = 0 := by
  let q := bigJumpProbMeasure ν
  let : IsProbabilityMeasure q := isProbabilityMeasure_bigJumpProbMeasure hX hloc
  obtain ⟨hq_id, _⟩ := bigJumpMean_ge_one hX hα hmom hloc
  have him := integral_map (μ := q)
    (by fun_prop : Measurable fun y : ℝ ↦ y - bigJumpMean ν).aemeasurable
    measurable_id.aestronglyMeasurable
  dsimp only [id_eq] at him
  rw [centeredBigJumpProbMeasure_def, him, integral_sub hq_id (integrable_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul, ← bigJumpMean_def, sub_self]

lemma integrable_abs_rpow_centeredBigJumpProbMeasure (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hloc : SatisfiesLocalHeavyTail ν α b) :
    Integrable (fun y : ℝ ↦ |y| ^ α) (centeredBigJumpProbMeasure ν) := by
  let q := bigJumpProbMeasure ν
  let : IsProbabilityMeasure q := isProbabilityMeasure_bigJumpProbMeasure hX hloc
  have hα0 : 0 ≤ α := zero_le_one.trans hα.1.le
  have hq_mom := integrable_abs_rpow_bigJumpProbMeasure hX hα hmom hloc
  have hm_ge := (bigJumpMean_ge_one hX hα hmom hloc).2
  have hm0 : 0 ≤ bigJumpMean ν := zero_le_one.trans hm_ge
  rw [centeredBigJumpProbMeasure_def]
  refine (integrable_map_measure (by fun_prop) (measurable_id.sub_const _).aemeasurable).mpr ?_
  refine ((hq_mom.add (integrable_const ((bigJumpMean ν) ^ α))).const_mul ((2 : ℝ) ^ α)).mono'
    (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_def, id_eq, Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have htri : |y - bigJumpMean ν| ≤ 2 * max |y| (bigJumpMean ν) := by
    calc |y - bigJumpMean ν| ≤ |y| + |bigJumpMean ν| := abs_sub _ _
      _ = |y| + bigJumpMean ν := by rw [abs_of_nonneg hm0]
      _ ≤ max |y| (bigJumpMean ν) + max |y| (bigJumpMean ν) :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |y| (bigJumpMean ν) := by ring
  have hpow : (max |y| (bigJumpMean ν)) ^ α ≤ |y| ^ α + (bigJumpMean ν) ^ α := by
    rcases le_total |y| (bigJumpMean ν) with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg y) α]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hm0 α]
  calc |y - bigJumpMean ν| ^ α ≤ (2 * max |y| (bigJumpMean ν)) ^ α :=
        Real.rpow_le_rpow (abs_nonneg _) htri hα0
    _ = 2 ^ α * (max |y| (bigJumpMean ν)) ^ α :=
        Real.mul_rpow zero_le_two (le_trans hm0 (le_max_right _ _))
    _ ≤ 2 ^ α * (|y| ^ α + (bigJumpMean ν) ^ α) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg zero_le_two _)

lemma centeredBigJumpProbMeasure_real_Ioc_eq (ν : Measure ℝ) (x δ : ℝ) :
    (centeredBigJumpProbMeasure ν).real (Ioc x (x + δ)) =
      (bigJumpProbMeasure ν).real (Ioc (x + bigJumpMean ν) (x + bigJumpMean ν + δ)) := by
  rw [centeredBigJumpProbMeasure_def, measureReal_def,
    Measure.map_apply (by fun_prop : Measurable fun y : ℝ ↦ y - bigJumpMean ν) measurableSet_Ioc]
  have hpre : (fun y : ℝ ↦ y - bigJumpMean ν) ⁻¹' Ioc x (x + δ) =
      Ioc (x + bigJumpMean ν) (x + bigJumpMean ν + δ) := by
    ext y; simp only [mem_preimage, mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre, ← measureReal_def]

private lemma dirac_conv_eq_map_add (μ : Measure ℝ) [SFinite μ] (a : ℝ) :
    Measure.dirac a ∗ μ = μ.map (fun y : ℝ ↦ y + a) := by
  rw [Measure.conv, Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
  congr 1; ext y; dsimp only [Function.comp_def]; exact add_comm a y

theorem convolutionPower_centeredBigJumpProbMeasure (hX : IsCenteredLevyProcess P X σ ν)
    (hloc : SatisfiesLocalHeavyTail ν α b) (n : ℕ) :
    (centeredBigJumpProbMeasure ν).convolutionPower n =
      ((bigJumpProbMeasure ν).convolutionPower n).map
        (fun y ↦ y - (n : ℝ) * bigJumpMean ν) := by
  let q := bigJumpProbMeasure ν
  let : IsProbabilityMeasure q := isProbabilityMeasure_bigJumpProbMeasure hX hloc
  let qc := centeredBigJumpProbMeasure ν
  let : IsProbabilityMeasure qc := isProbabilityMeasure_centeredBigJumpProbMeasure hX hloc
  let m := bigJumpMean ν
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, Measure.convolutionPower_zero]
    ext s hs
    rw [Measure.map_apply (by fun_prop : Measurable fun y : ℝ ↦ y - (0 : ℕ) * m) hs]
    simp [Measure.dirac_apply' _ hs]
  | succ n ih =>
    have hqc : centeredBigJumpProbMeasure ν =
        (bigJumpProbMeasure ν).map (fun y : ℝ ↦ y - bigJumpMean ν) := rfl
    rw [Measure.convolutionPower_succ, ih, Measure.convolutionPower_succ, hqc]
    simp_rw [sub_eq_add_neg, ← dirac_conv_eq_map_add]
    rw [Measure.conv_assoc (Measure.dirac (-((n : ℝ) * bigJumpMean ν)))
        ((bigJumpProbMeasure ν).convolutionPower n),
      ← Measure.conv_assoc ((bigJumpProbMeasure ν).convolutionPower n)
        (Measure.dirac (-bigJumpMean ν)) (bigJumpProbMeasure ν),
      Measure.conv_comm ((bigJumpProbMeasure ν).convolutionPower n)
        (Measure.dirac (-bigJumpMean ν)),
      Measure.conv_assoc (Measure.dirac (-bigJumpMean ν))
        ((bigJumpProbMeasure ν).convolutionPower n) (bigJumpProbMeasure ν),
      ← Measure.conv_assoc (Measure.dirac _) (Measure.dirac _),
      Measure.dirac_conv_dirac]
    congr 2; push_cast; ring

lemma convolutionPower_centeredBigJumpProbMeasure_real_Ioc
    (hX : IsCenteredLevyProcess P X σ ν) (hloc : SatisfiesLocalHeavyTail ν α b)
    (n : ℕ) (x δ : ℝ) :
    ((centeredBigJumpProbMeasure ν).convolutionPower n).real (Ioc x (x + δ)) =
      ((bigJumpProbMeasure ν).convolutionPower n).real
        (Ioc (x + (n : ℝ) * bigJumpMean ν) (x + (n : ℝ) * bigJumpMean ν + δ)) := by
  rw [convolutionPower_centeredBigJumpProbMeasure hX hloc n, measureReal_def,
    Measure.map_apply (by fun_prop : Measurable fun y : ℝ ↦ y - (n : ℝ) * bigJumpMean ν)
      measurableSet_Ioc]
  have hpre : (fun y : ℝ ↦ y - (n : ℝ) * bigJumpMean ν) ⁻¹' Ioc x (x + δ) =
      Ioc (x + (n : ℝ) * bigJumpMean ν) (x + (n : ℝ) * bigJumpMean ν + δ) := by
    ext y; simp only [mem_preimage, mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre, ← measureReal_def]

/-! ### 2. Local Heavy-Tail and Insensitivity Transfer for $\widetilde{Y}_1$ -/

private lemma measurable_measureReal_Ioc_fin' (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ) :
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

private lemma tendsto_enorm_zero' {ι : Type*} {l : Filter ι} {g : ι → ℝ≥0∞}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ x in l, g x ≤ ENNReal.ofReal ε) : Tendsto g l (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ by
    rcases eq_or_ne ε ∞ with rfl | ht; · exact Eventually.of_forall fun _ ↦ le_top
    simpa only [ENNReal.ofReal_toReal ht] using h ε.toReal (ENNReal.toReal_pos hε.ne' ht)

private lemma centeredBigJumpProbMeasure_local_conditions (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {δ : ℝ} (hδ : 0 < δ) :
    IsLocalLongTailed (centeredBigJumpProbMeasure ν) δ ∧
      IsAlmostDecreasing (fun x ↦ (centeredBigJumpProbMeasure ν).real (Ioc x (x + δ))) ∧
      (IsSubexponentialDensity
          (fun x ↦ x ^ α * (centeredBigJumpProbMeasure ν).real (Ioc x (x + δ))) ∨
        IsORegularlyVarying
          (fun x ↦ x ^ α * (centeredBigJumpProbMeasure ν).real (Ioc x (x + δ)))) ∧
      Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-(x ^ (1 / α))) (x ^ (1 / α)),
        ‖(centeredBigJumpProbMeasure ν).real (Ioc (x - y) (x - y + δ)) /
          (centeredBigJumpProbMeasure ν).real (Ioc x (x + δ)) - 1‖ₑ) atTop (𝓝 0) := by
  let q := bigJumpProbMeasure ν; let qc := centeredBigJumpProbMeasure ν
  let m := bigJumpMean ν
  let : IsProbabilityMeasure q := isProbabilityMeasure_bigJumpProbMeasure hX hloc
  let : IsProbabilityMeasure qc := isProbabilityMeasure_centeredBigJumpProbMeasure hX hloc
  obtain ⟨hr_pos, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  obtain ⟨hllt_q, had_q, hclass_q⟩ := bigJumpProbMeasure_local_conditions hX hα hb hloc hδ
  have hm_ge1 := (bigJumpMean_ge_one hX hα hmom hloc).2
  have heq_qc (x : ℝ) : qc.real (Ioc x (x + δ)) = q.real (Ioc (x + m) (x + m + δ)) :=
    centeredBigJumpProbMeasure_real_Ioc_eq ν x δ
  have hadd_m : Tendsto (fun x : ℝ ↦ x + m) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hllt_qc : IsLocalLongTailed qc δ := by
    rw [isLocalLongTailed_iff]; refine ⟨hδ, ?_, fun y ↦ ?_⟩
    · simp_rw [heq_qc]; exact hadd_m.eventually hllt_q.eventually_measureReal_pos
    · have hlim := (hllt_q.tendsto_shift y).comp hadd_m
      refine hlim.congr fun x ↦ ?_
      dsimp only [Function.comp_def, qc, q] at *
      rw [add_right_comm x m y, ← heq_qc x, ← heq_qc (x + y)]
  have hequiv_qc_q : (fun x ↦ qc.real (Ioc x (x + δ))) ~[atTop] fun x ↦ q.real (Ioc x (x + δ)) := by
    rw [isEquivalent_iff_tendsto_one (hllt_q.eventually_measureReal_pos.mono fun x hx ↦ hx.ne')]
    exact (hllt_q.tendsto_shift m).congr fun x ↦ by dsimp only [Pi.div_apply]; rw [heq_qc]
  have had_qc : IsAlmostDecreasing (fun x ↦ qc.real (Ioc x (x + δ))) :=
    had_q.of_isEquivalent (fun _ _ ↦ measureReal_nonneg) hequiv_qc_q
  refine ⟨hllt_qc, had_qc, ?_, ?_⟩
  · rcases hclass_q with hsd_q | hor_q
    · left
      have hqc_meas : Measurable (fun x : ℝ ↦ x ^ α * qc.real (Ioc x (x + δ))) :=
        (measurable_id.pow_const α).mul (measurable_measureReal_Ioc_fin' qc δ)
      have hqc_ioc : IntegrableOn (fun x : ℝ ↦ x ^ α * qc.real (Ioc x (x + δ)))
          (Ioc 0 1) volume := by
        refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
          hqc_meas.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) measureReal_nonneg)]
        have hx_pow : x ^ α ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by linarith [hα.1])
        have hqc_le : qc.real (Ioc x (x + δ)) ≤ 1 :=
          (measureReal_mono (subset_univ _) (measure_ne_top qc _)).trans_eq probReal_univ
        exact (mul_le_mul_of_nonneg_right hx_pow measureReal_nonneg).trans (by linarith)
      have hqc_ioi : IntegrableOn (fun x : ℝ ↦ x ^ α * qc.real (Ioc x (x + δ)))
          (Ioi 1) volume := by
        have hint_global : Integrable (fun x : ℝ ↦
            (Ioi (0 : ℝ)).indicator (fun u ↦ u ^ α * q.real (Ioc u (u + δ))) (x + m)) volume :=
          ((integrable_indicator_iff measurableSet_Ioi).mpr hsd_q.2.2.1).comp_add_right m
        refine hint_global.integrableOn.mono' hqc_meas.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_)
        have hx0 : 0 ≤ x := by linarith
        have hxm_pos : 0 < x + m := by linarith
        rw [indicator_of_mem hxm_pos, Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hx0 α) measureReal_nonneg), heq_qc]
        have hpow : x ^ α ≤ (x + m) ^ α :=
          Real.rpow_le_rpow hx0 (by linarith) (zero_le_one.trans hα.1.le)
        exact mul_le_mul_of_nonneg_right hpow measureReal_nonneg
      have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
        ext t; simp only [mem_union, mem_Ioc, mem_Ioi]; constructor <;> intro ht
        · rcases ht with ⟨h1, _⟩ | h1 <;> linarith
        · exact by_cases (fun hm : t ≤ 1 ↦ Or.inl ⟨ht, hm⟩) (fun hm ↦ Or.inr (not_le.mp hm))
      have hqc_int : IntegrableOn (fun x : ℝ ↦ x ^ α * qc.real (Ioc x (x + δ)))
          (Ioi 0) volume :=
        hu ▸ hqc_ioc.union hqc_ioi
      exact shifted_measureReal_Ioc_isSubexponentialDensity (zero_lt_one.trans hα.1) had_q hsd_q
        (measure_lt_top q (Ioi 1)) zero_lt_one (by simpa only [one_mul] using hequiv_qc_q) hqc_int
    · right
      have heq_f : (fun x : ℝ ↦ x ^ α * qc.real (Ioc x (x + δ))) ~[atTop]
          fun x ↦ x ^ α * q.real (Ioc x (x + δ)) := IsEquivalent.refl.mul hequiv_qc_q
      exact hor_q.of_isEquivalent heq_f
  · have hα_pos : 0 < α := zero_lt_one.trans hα.1
    obtain ⟨c, hc_pos, hev_rpow⟩ := hb.exists_rpow_le
    obtain ⟨b', hbn, hev_b', hbs', _⟩ := exists_isNormalizedScale_eventuallyEq (ν := ν) hα_pos hb
    obtain ⟨C₀, hC₀_ge1, X_b, _, h_orv⟩ :=
      prop_204 hbn hbs'.isORegularlyVarying (η := 2) (by norm_num)
    have hrpow_half : ∀ᶠ x : ℝ in atTop, x ^ (1 / α) ≤ x / 2 := by
      have hdiv : Tendsto (fun x : ℝ ↦ x ^ (1 / α) / x) atTop (𝓝 0) := by
        have h0 := (hb.tendsto_div_id_zero.const_mul c⁻¹)
        rw [mul_zero] at h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
          ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
            div_nonneg (Real.rpow_nonneg hx.le _) hx.le) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ), hev_rpow] with x hx hrp
        have h1 : x ^ (1 / α) ≤ c⁻¹ * b x := (le_inv_mul_iff₀ hc_pos).mpr hrp
        exact (div_le_div_of_nonneg_right h1 hx.le).trans_eq (by ring)
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hdiv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx hlt
      exact ((div_lt_iff₀ hx).mp hlt).le |>.trans_eq (by ring)
    refine tendsto_enorm_zero' fun ε' hε' ↦ ?_
    have h_ins := prop_2070_eventually_lt hα hb hloc (K := c⁻¹ * C₀) (by positivity) hδ hε'
    filter_upwards [eventually_ge_atTop (max 2 (max X_b m)), hev_rpow, hrpow_half,
      hev_b', hadd_m.eventually hev_b', hadd_m.eventually h_ins]
      with x hx hrp hr_half hbx hbm hins
    refine iSup₂_le fun y hy ↦ ?_
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxXb : X_b ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hxm : m ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hy_abs : |y| ≤ x ^ (1 / α) := abs_le.mpr hy
    have hxm_ge : X_b ≤ x + m := by linarith
    have hbx_le : b x ≤ C₀ * b (x + m) := by
      have h1 : b' x ≤ C₀ * b' (x + m) := by
        have hx_ioc : x ∈ Ioc 0 (2 * (x + m)) := ⟨by linarith, by linarith⟩
        exact (div_le_iff₀ (hbs'.pos (x + m))).mp ((h_orv (x + m) hxm_ge).1 x hx_ioc)
      rw [hbx, hbm] at h1; exact h1
    have hy_bd : |y| ≤ c⁻¹ * C₀ * b (x + m) := by
      have h1 : x ^ (1 / α) ≤ c⁻¹ * b x := (le_inv_mul_iff₀ hc_pos).mpr hrp
      calc |y| ≤ x ^ (1 / α) := hy_abs
        _ ≤ c⁻¹ * b x := h1
        _ ≤ c⁻¹ * (C₀ * b (x + m)) := mul_le_mul_of_nonneg_left hbx_le (inv_nonneg.mpr hc_pos.le)
        _ = c⁻¹ * C₀ * b (x + m) := by ring
    have hxy_m1 : 1 ≤ x + m - y := by
      have hy_le : y ≤ x / 2 := hy.2.trans hr_half
      linarith
    have hx_m1 : 1 ≤ x + m := by linarith
    rw [centeredBigJumpProbMeasure_real_Ioc_eq, centeredBigJumpProbMeasure_real_Ioc_eq,
      show x - y + m = x + m - y by ring,
      bigJumpProbMeasure_real_Ioc_of_one_le ν hxy_m1,
      bigJumpProbMeasure_real_Ioc_of_one_le ν hx_m1,
      mul_div_mul_left _ _ (inv_ne_zero hr_pos.ne')]
    have hlt := hins y ⟨by linarith [(abs_le.mp hy_bd).1], (abs_le.mp hy_bd).2⟩
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hlt.le

/-! ### 3. Proposition 3.7 (`Prop.305`) -/

private lemma prop_305_tendsto_zero (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hb : SatisfiesFluctuationScale P X α b)
    (hloc : SatisfiesLocalHeavyTail ν α b)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {θ δ₀ δ₁ : ℝ} (hθ : 0 < θ) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    Tendsto (fun n : ℕ ↦ ⨆ x ∈ Ici (θ * (n : ℝ)), ⨆ δ ∈ Icc δ₀ δ₁,
      ‖ν.real (Ioi 1) * ((centeredBigJumpProbMeasure ν).convolutionPower n).real
        (Ioc x (x + δ)) / ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1‖ₑ) atTop (𝓝 0) := by
  let q := bigJumpProbMeasure ν; let qc := centeredBigJumpProbMeasure ν
  let m := bigJumpMean ν
  let : IsProbabilityMeasure q := isProbabilityMeasure_bigJumpProbMeasure hX hloc
  let : IsProbabilityMeasure qc := isProbabilityMeasure_centeredBigJumpProbMeasure hX hloc
  obtain ⟨hr_pos, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hmean := integral_id_centeredBigJumpProbMeasure hX hα hmom hloc
  have hmom_c := integrable_abs_rpow_centeredBigJumpProbMeasure hX hα hmom hloc
  have hsingle : ∀ d > 0, Tendsto (fun n : ℕ ↦ ⨆ x ∈ Ici (θ * (n : ℝ)),
      ‖ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + d)) /
        ((n : ℝ) * ν.real (Ioc x (x + d))) - 1‖ₑ) atTop (𝓝 0) := fun d hd ↦ by
    obtain ⟨hllt_qc, had_qc, hclass_qc, hins_qc⟩ :=
      centeredBigJumpProbMeasure_local_conditions hX hα hmom hb hloc hd
    obtain ⟨hllt_q, _, _⟩ := bigJumpProbMeasure_local_conditions hX hα hb hloc hd
    have hwalk := tendsto_convolutionPower_div_of_centered_rpow_moment hα hθ hmom_c hmean
      hllt_qc had_qc hclass_qc hins_qc
    refine tendsto_enorm_zero' fun ε' hε' ↦ ?_
    let η : ℝ := min (ε' / 4) (1 / 2)
    have hη : 0 < η := lt_min (by positivity) (by norm_num)
    have hwalk_ev := (ENNReal.tendsto_nhds_zero.mp hwalk) (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.mpr hη)
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp <|
      (eventually_ge_atTop (1 : ℝ)).and <|
      hloc.eventually_measureReal_pos hd |>.and <|
      hllt_qc.eventually_measureReal_pos.and <|
      ((hllt_q.tendsto_shift m).eventually (Metric.ball_mem_nhds 1 hη))
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hθ).eventually
        (eventually_ge_atTop X₁), hwalk_ev] with n hn hθn hwn
    refine iSup₂_le fun x hx ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hxx1 : X₁ ≤ x := hθn.trans hx
    obtain ⟨hx1, hν_pos, hqc_pos, hshift⟩ := hX₁ x hxx1
    have hwn_x := (iSup₂_le_iff.mp hwn) x hx
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at hwn_x
    rw [Real.dist_eq] at hshift
    have hB_eq : qc.real (Ioc x (x + d)) / q.real (Ioc x (x + d)) =
        q.real (Ioc (x + m) (x + m + d)) / q.real (Ioc x (x + d)) := by
      rw [centeredBigJumpProbMeasure_real_Ioc_eq]
    rw [← hB_eq] at hshift
    have hq_pos : 0 < q.real (Ioc x (x + d)) := by
      rw [bigJumpProbMeasure_real_Ioc_of_one_le ν hx1]; positivity
    have hid : ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + d)) /
        ((n : ℝ) * ν.real (Ioc x (x + d))) - 1 =
        ((qc.convolutionPower n).real (Ioc x (x + d)) /
          ((n : ℝ) * qc.real (Ioc x (x + d))) - 1) *
          (qc.real (Ioc x (x + d)) / q.real (Ioc x (x + d))) +
        (qc.real (Ioc x (x + d)) / q.real (Ioc x (x + d)) - 1) := by
      rw [bigJumpProbMeasure_real_Ioc_of_one_le ν hx1]
      dsimp only [qc, q] at hqc_pos hq_pos ⊢
      field_simp [hr_pos.ne', hn_pos.ne', hν_pos.ne', hqc_pos.ne', hq_pos.ne']; ring
    have hB_nn : 0 ≤ qc.real (Ioc x (x + d)) / q.real (Ioc x (x + d)) := by positivity
    have hB_le : qc.real (Ioc x (x + d)) / q.real (Ioc x (x + d)) ≤ 3 / 2 := by
      have := (abs_lt.mp hshift).2; linarith [min_le_right (ε' / 4) (1 / 2)]
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hid]
    calc |((qc.convolutionPower n).real (Ioc x (x + d)) /
            ((n : ℝ) * qc.real (Ioc x (x + d))) - 1) *
            (qc.real (Ioc x (x + d)) / q.real (Ioc x (x + d))) +
            (qc.real (Ioc x (x + d)) / q.real (Ioc x (x + d)) - 1)|
        ≤ |(qc.convolutionPower n).real (Ioc x (x + d)) /
            ((n : ℝ) * qc.real (Ioc x (x + d))) - 1| *
            |qc.real (Ioc x (x + d)) / q.real (Ioc x (x + d))| +
          |qc.real (Ioc x (x + d)) / q.real (Ioc x (x + d)) - 1| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ η * (3 / 2) + η := by
          rw [abs_of_nonneg hB_nn]
          exact add_le_add (mul_le_mul hwn_x hB_le hB_nn hη.le) hshift.le
      _ ≤ ε' := by linarith [min_le_left (ε' / 4) (1 / 2)]
  refine tendsto_enorm_zero' fun ε' hε' ↦ ?_
  rcases eq_or_lt_of_le hδ₀₁ with rfl | hlt
  · filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hsingle δ₀ hδ₀)) (ENNReal.ofReal ε')
      (ENNReal.ofReal_pos.mpr hε')] with n hn
    refine iSup₂_le fun x hx ↦ iSup₂_le fun δ hδ ↦ ?_
    rw [le_antisymm hδ.2 hδ.1]
    exact (iSup₂_le_iff.mp hn) x hx
  · let η : ℝ := min (ε' / 8) (1 / 4)
    have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
    let N : ℕ := ⌈(δ₁ - δ₀) / (η * δ₀)⌉₊ + 1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
    let s : ℝ := (δ₁ - δ₀) / (N : ℝ)
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hlt) hN_pos
    have hs_lt : s < η * δ₀ := by
      have hceil : (δ₁ - δ₀) / (η * δ₀) < (N : ℝ) :=
        (Nat.le_ceil _).trans_lt (by dsimp only [N]; push_cast; linarith)
      exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀' (mul_pos hη_pos hδ₀)).mp hceil)
    let r : ℕ → ℝ := fun j ↦ δ₀ + (j : ℝ) * s
    have hrp : ∀ j : ℕ, 0 < r j := fun j ↦ by
      dsimp only [r]; linarith [mul_nonneg (Nat.cast_nonneg j) hs_pos.le]
    have hθn_top : Tendsto (fun n : ℕ ↦ θ * (n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hθ
    have hall : ∀ᶠ n : ℕ in atTop, ∀ j : Fin N,
        (∀ x ∈ Ici (θ * (n : ℝ)),
          0 < ν.real (Ioc x (x + r j.1)) ∧
          |ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r j.1)) /
            ((n : ℝ) * ν.real (Ioc x (x + r j.1))) - 1| ≤ η ∧
          |ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
            ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1)))) - 1| ≤ η ∧
          |ν.real (Ioc x (x + r j.1)) / ν.real (Ioc x (x + r (j.1 + 1))) -
            r j.1 / r (j.1 + 1)| < η ∧
          |ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1)) -
            r (j.1 + 1) / r j.1| < η) := by
      refine Filter.eventually_all.mpr fun j : Fin N ↦ ?_
      have h2 := (ENNReal.tendsto_nhds_zero.mp (hsingle (r j.1) (hrp j.1)))
        (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos)
      have h3 := (ENNReal.tendsto_nhds_zero.mp (hsingle (r (j.1 + 1)) (hrp (j.1 + 1))))
        (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos)
      have h145 : ∀ᶠ x : ℝ in atTop, 0 < ν.real (Ioc x (x + r j.1)) ∧
          |ν.real (Ioc x (x + r j.1)) / ν.real (Ioc x (x + r (j.1 + 1))) -
            r j.1 / r (j.1 + 1)| < η ∧
          |ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1)) -
            r (j.1 + 1) / r j.1| < η := by
        have h1 := hloc.eventually_measureReal_pos (hrp j.1)
        have h4 := prop_207_eventually_lt hX.isLevyMeasure hα hb hloc (K := 0) le_rfl
          (hrp j.1) (hrp (j.1 + 1)) hη_pos
        have h5 := prop_207_eventually_lt hX.isLevyMeasure hα hb hloc (K := 0) le_rfl
          (hrp (j.1 + 1)) (hrp j.1) hη_pos
        filter_upwards [h1, h4, h5] with x hx1 hx4 hx5
        exact ⟨hx1, by simpa using hx4 0 (by simp), by simpa using hx5 0 (by simp)⟩
      obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h145
      filter_upwards [hθn_top.eventually (eventually_ge_atTop X₀), h2, h3]
        with n hnX hn2 hn3 x hx
      obtain ⟨hx1, hx4, hx5⟩ := hX₀ x (hnX.trans hx)
      have h2x := (iSup₂_le_iff.mp hn2) x hx
      have h3x := (iSup₂_le_iff.mp hn3) x hx
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη_pos.le] at h2x h3x
      exact ⟨hx1, h2x, h3x, hx4, hx5⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ), hθn_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hall] with n hn hθn_pos hjall
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine iSup₂_le fun x hx ↦ iSup₂_le fun δ hδ ↦ ?_
    have hx0 : 0 < x := hθn_pos.trans_le hx
    have hfin_ν : ν (Ioc x (x + δ₁)) ≠ ∞ := by
      have hsub : Ioc x (x + δ₁) ⊆ {y : ℝ | x ≤ ‖y‖} := fun y hy ↦ by
        change x ≤ ‖y‖; rw [Real.norm_eq_abs, abs_of_pos (hx0.trans hy.1)]; exact hy.1.le
      exact ne_top_of_le_ne_top (hX.isLevyMeasure.measure_norm_ge_lt_top hx0).ne
        (measure_mono hsub)
    let k := min (⌊(δ - δ₀) / s⌋₊) (N - 1)
    have hk_lt : k < N := lt_of_le_of_lt (min_le_right _ _) (Nat.pred_lt (Nat.succ_ne_zero _))
    let j : Fin N := ⟨k, hk_lt⟩
    have hj_lo : r j.1 ≤ δ := by
      dsimp only [r, j]
      have hfl : (k : ℝ) ≤ (δ - δ₀) / s :=
        (Nat.cast_le.mpr (min_le_left _ _)).trans
          (Nat.floor_le (div_nonneg (sub_nonneg.mpr hδ.1) hs_pos.le))
      linarith [(le_div_iff₀ hs_pos).mp hfl]
    have hj_hi : δ ≤ r (j.1 + 1) := by
      dsimp only [r, j, k]
      by_cases hmin : ⌊(δ - δ₀) / s⌋₊ ≤ N - 1
      · rw [min_eq_left hmin]; push_cast
        linarith [(div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one ((δ - δ₀) / s))]
      · rw [min_eq_right (le_of_not_ge hmin)]
        have hN_eq : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.succ_pos _)
        rw [hN_eq]; dsimp only [s]; rw [mul_div_cancel₀ _ hN_pos.ne']; linarith [hδ.2]
    have hj_r1 : r (j.1 + 1) ≤ δ₁ := by
      have hle : j.1 + 1 ≤ N := hk_lt
      have : ((j.1 + 1 : ℕ) : ℝ) * s ≤ (N : ℝ) * s :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hs_pos.le
      dsimp only [r, s] at this ⊢; rw [mul_div_cancel₀ _ hN_pos.ne'] at this; linarith
    obtain ⟨hν_lo_pos, hq_lo, hq_hi, hν_lo, hν_hi⟩ := hjall j x hx
    have hν_δ_pos : 0 < ν.real (Ioc x (x + δ)) := hν_lo_pos.trans_le (measureReal_mono
      (Ioc_subset_Ioc_right (add_le_add_right hj_lo x))
      (ne_top_of_le_ne_top hfin_ν
        (measure_mono (Ioc_subset_Ioc_right (add_le_add_right hδ.2 x)))))
    have hν_hi_pos : 0 < ν.real (Ioc x (x + r (j.1 + 1))) := hν_δ_pos.trans_le (measureReal_mono
      (Ioc_subset_Ioc_right (add_le_add_right hj_hi x))
      (ne_top_of_le_ne_top hfin_ν
        (measure_mono (Ioc_subset_Ioc_right (add_le_add_right hj_r1 x)))))
    have hqn_lo : (qc.convolutionPower n).real (Ioc x (x + r j.1)) ≤
        (qc.convolutionPower n).real (Ioc x (x + δ)) :=
      measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hj_lo x)) (by simp)
    have hqn_hi : (qc.convolutionPower n).real (Ioc x (x + δ)) ≤
        (qc.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) :=
      measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hj_hi x)) (by simp)
    have hν_m1 : ν.real (Ioc x (x + r j.1)) ≤ ν.real (Ioc x (x + δ)) :=
      measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hj_lo x))
        (ne_top_of_le_ne_top hfin_ν
          (measure_mono (Ioc_subset_Ioc_right (add_le_add_right hδ.2 x))))
    have hν_m2 : ν.real (Ioc x (x + δ)) ≤ ν.real (Ioc x (x + r (j.1 + 1))) :=
      measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hj_hi x))
        (ne_top_of_le_ne_top hfin_ν
          (measure_mono (Ioc_subset_Ioc_right (add_le_add_right hj_r1 x))))
    have hr_up : r (j.1 + 1) / r j.1 ≤ 1 + η := by
      have hrs : r (j.1 + 1) = r j.1 + s := by dsimp only [r]; push_cast; ring
      have hsr : s < η * r j.1 := hs_lt.trans_le (mul_le_mul_of_nonneg_left
        (by dsimp only [r]; linarith [mul_nonneg (Nat.cast_nonneg j.1) hs_pos.le]) hη_pos.le)
      rw [hrs, add_div, div_self (hrp j.1).ne']
      linarith [(div_lt_iff₀ (hrp j.1)).mpr hsr]
    have hr_dn : 1 - η ≤ r j.1 / r (j.1 + 1) := by
      have hrs : r (j.1 + 1) = r j.1 + s := by dsimp only [r]; push_cast; ring
      have hsr : s < η * r j.1 := hs_lt.trans_le (mul_le_mul_of_nonneg_left
        (by dsimp only [r]; linarith [mul_nonneg (Nat.cast_nonneg j.1) hs_pos.le]) hη_pos.le)
      rw [le_div_iff₀ (hrp (j.1 + 1)), hrs]
      nlinarith [hsr.le, hrp j.1]
    have hlo_eq : ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r j.1)) /
        ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1)))) =
        (ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r j.1)) /
          ((n : ℝ) * ν.real (Ioc x (x + r j.1)))) *
          (ν.real (Ioc x (x + r j.1)) / ν.real (Ioc x (x + r (j.1 + 1)))) := by
      field_simp [hn_pos.ne', hν_lo_pos.ne', hν_hi_pos.ne']
    have hhi_eq : ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
        ((n : ℝ) * ν.real (Ioc x (x + r j.1))) =
        (ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
          ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1))))) *
          (ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1))) := by
      field_simp [hn_pos.ne', hν_lo_pos.ne', hν_hi_pos.ne']
    have hsand_lo : ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r j.1)) /
        ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1)))) ≤
        ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + δ)) /
          ((n : ℝ) * ν.real (Ioc x (x + δ))) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqn_lo hr_pos.le)
        (mul_pos hn_pos hν_δ_pos) (mul_le_mul_of_nonneg_left hν_m2 hn_pos.le)
    have hsand_hi : ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + δ)) /
        ((n : ℝ) * ν.real (Ioc x (x + δ))) ≤
        ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
          ((n : ℝ) * ν.real (Ioc x (x + r j.1))) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqn_hi hr_pos.le)
        (mul_pos hn_pos hν_lo_pos) (mul_le_mul_of_nonneg_left hν_m1 hn_pos.le)
    have h1 := (abs_le.mp hq_lo).1; have h2 := (abs_lt.mp hν_lo).1
    have h3 := (abs_le.mp hq_hi).2; have h4 := (abs_lt.mp hν_hi).2
    have hη_le1 : η ≤ 1 / 4 := min_le_right _ _
    have hη_leε : 8 * η ≤ ε' := by linarith [min_le_left (ε' / 8) (1 / 4)]
    have hprod_lo : 1 - ε' ≤
        (ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r j.1)) /
          ((n : ℝ) * ν.real (Ioc x (x + r j.1)))) *
          (ν.real (Ioc x (x + r j.1)) / ν.real (Ioc x (x + r (j.1 + 1)))) := by
      have ha1 : 1 - η ≤ ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r j.1)) /
          ((n : ℝ) * ν.real (Ioc x (x + r j.1))) := by linarith
      have hb1 : 1 - 2 * η ≤ ν.real (Ioc x (x + r j.1)) / ν.real (Ioc x (x + r (j.1 + 1))) := by
        linarith [h2, hr_dn]
      calc 1 - ε' ≤ 1 - 8 * η := by linarith
        _ ≤ (1 - η) * (1 - 2 * η) := by nlinarith only [hη_pos]
        _ ≤ _ := mul_le_mul ha1 hb1 (by linarith [hη_le1]) (by linarith [hη_le1])
    have hprod_hi :
        (ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
          ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1))))) *
          (ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1))) ≤ 1 + ε' := by
      have ha2 : ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc x (x + r (j.1 + 1))) /
          ((n : ℝ) * ν.real (Ioc x (x + r (j.1 + 1)))) ≤ 1 + η := by linarith
      have hb2 : ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1)) ≤ 1 + 2 * η := by
        linarith [h4, hr_up]
      have hnn2 : 0 ≤ ν.real (Ioc x (x + r (j.1 + 1))) / ν.real (Ioc x (x + r j.1)) := by
        positivity
      calc _ ≤ (1 + η) * (1 + 2 * η) := mul_le_mul ha2 hb2 hnn2 (by linarith [hη_pos])
        _ ≤ 1 + 8 * η := by nlinarith only [hη_pos, hη_le1]
        _ ≤ 1 + ε' := by linarith
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [hsand_lo, hlo_eq, hprod_lo],
      by linarith [hsand_hi, hhi_eq, hprod_hi]⟩)

/-- **Proposition 3.7(1)** (`\label{Prop.305}`, `\label{eqn.3261}`, L1397–1402): uniform local
large-deviation asymptotics for the centered big-jump random walk $\widetilde{S}_n$ over
$x \ge \theta n$, $|y| \le K b(x)$, and $\delta \in [\delta_0, \delta_1]$ as $n \to \infty$. -/
theorem prop_305_tendsto (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {θ K δ₀ δ₁ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    Tendsto (fun n : ℕ ↦ ⨆ x ∈ Ici (θ * (n : ℝ)), ⨆ y ∈ Icc (-K * b x) (K * b x),
      ⨆ δ ∈ Icc δ₀ δ₁,
        ‖ν.real (Ioi 1) * ((centeredBigJumpProbMeasure ν).convolutionPower n).real
          (Ioc (x - y) (x - y + δ)) / ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1‖ₑ)
      atTop (𝓝 0) := by
  let qc := centeredBigJumpProbMeasure ν
  refine tendsto_enorm_zero' fun ε' hε' ↦ ?_
  let η : ℝ := min (ε' / 4) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have h0_lt := (ENNReal.tendsto_nhds_zero.mp
    (prop_305_tendsto_zero hX hα hb hloc hmom (half_pos hθ) hδ₀ hδ₀₁))
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  have hbx_half : ∀ᶠ x : ℝ in atTop, K * b x ≤ x / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (hb.tendsto_div_id_zero.const_mul K).eventually (gt_mem_nhds (by norm_num : K * 0 < 1 / 2))]
      with x hx0 hlt
    linarith [(div_lt_iff₀ hx0).mp (by simpa [mul_div_assoc] using hlt : K * b x / x < 1 / 2)]
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hbx_half.and <|
    (hloc.eventually_measureReal_pos hδ₀).and <|
    prop_205_insensitivity_eventually_lt hX.isLevyMeasure hα hb hloc hK hδ₀ hδ₀₁ hη
  have hθn_top : Tendsto (fun n : ℕ ↦ θ * (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hθ
  filter_upwards [eventually_ge_atTop (1 : ℕ), hθn_top.eventually (eventually_ge_atTop X₀),
    h0_lt] with n hn hθn h0n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨hx0, hKb, hνx_pos, hins⟩ := hX₀ x (hθn.trans hx)
  have hxy_half : x / 2 ≤ x - y := by linarith [hy.2]
  have hxy_mem : x - y ∈ Ici ((θ / 2) * (n : ℝ)) := by
    change (θ / 2) * (n : ℝ) ≤ x - y; linarith [mem_Ici.mp hx]
  have hfin_ν : ν (Ioc x (x + δ)) ≠ ∞ := by
    have hsub : Ioc x (x + δ) ⊆ {z : ℝ | x ≤ ‖z‖} := fun z hz ↦ by
      change x ≤ ‖z‖; rw [Real.norm_eq_abs, abs_of_pos (hx0.trans hz.1)]; exact hz.1.le
    exact ne_top_of_le_ne_top (hX.isLevyMeasure.measure_norm_ge_lt_top hx0).ne (measure_mono hsub)
  have hν_x_pos : 0 < ν.real (Ioc x (x + δ)) :=
    hνx_pos.trans_le (measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hδ.1 x)) hfin_ν)
  have h0_xy := ((iSup₂_le_iff.mp h0n) (x - y) hxy_mem)
  have h0_xy' := (iSup₂_le_iff.mp h0_xy) δ hδ
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at h0_xy'
  have h_ins := hins y hy δ hδ
  have hν_xy_pos : 0 < ν.real (Ioc (x - y) (x - y + δ)) := by
    have hlt := (abs_lt.mp h_ins).1
    have hη1 : η ≤ 1 / 2 := min_le_right _ _
    have hdiv : 1 / 2 < ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) := by linarith
    have hmul := (lt_div_iff₀ hν_x_pos).mp hdiv
    linarith
  have hid : ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
      ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1 =
      (ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
        ((n : ℝ) * ν.real (Ioc (x - y) (x - y + δ))) - 1) *
        (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))) +
      (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1) := by
    field_simp [hn_pos.ne', hν_x_pos.ne', hν_xy_pos.ne']; ring
  have hrat_nn : 0 ≤ ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) := by positivity
  have hrat_le : ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) ≤ 3 / 2 := by
    have := (abs_lt.mp h_ins).2; linarith [min_le_right (ε' / 4) (1 / 2)]
  have htri : |ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
      ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1| ≤ ε' := by
    rw [hid]
    calc |(_ : ℝ) * _ + _|
        ≤ |ν.real (Ioi 1) * (qc.convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
            ((n : ℝ) * ν.real (Ioc (x - y) (x - y + δ))) - 1| *
            |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))| +
          |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ η * (3 / 2) + η := by
          rw [abs_of_nonneg hrat_nn]
          exact add_le_add (mul_le_mul h0_xy' hrat_le hrat_nn hη.le) h_ins.le
      _ ≤ ε' := by linarith [min_le_left (ε' / 4) (1 / 2)]
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal htri

/-- **Proposition 3.7(2)** (`\label{Prop.305}`, repaired `\label{eqn.3262}`, L1403–1406):
uniform linear upper bound on $\mathbf{P}(\widetilde{S}_n \in x - y + \Delta_\delta)$ for all
$n \ge 1$ and $x \ge \max(x_0, \theta n)$. The large-level threshold $x \ge x_0$ repairs the
small-$x$ counterexample to the paper's unrestricted $x \ge \theta n$ formulation. -/
theorem prop_305_bound (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {θ K δ₀ δ₁ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    ∃ C > 0, ∃ x₀ > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ≥ max x₀ (θ * (n : ℝ)),
      ∀ δ ∈ Icc δ₀ δ₁, ∀ y ∈ Icc (-K * b x) (K * b x),
        ((centeredBigJumpProbMeasure ν).convolutionPower n).real
          (Ioc (x - y) (x - y + δ)) ≤ C * (n : ℝ) * ν.real (Ioc x (x + δ)) := by
  obtain ⟨hr_pos, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hm0 : 0 ≤ bigJumpMean ν := zero_le_one.trans (bigJumpMean_ge_one hX hα hmom hloc).2
  have htail := (ENNReal.tendsto_nhds_zero.mp
    (prop_305_tendsto hX hα hb hloc hmom hθ hK hδ₀ hδ₀₁))
    (ENNReal.ofReal 1) (ENNReal.ofReal_pos.mpr zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  obtain ⟨C₁, hC₁, x₁, hx₁, h304⟩ :=
    prop_304_bound hX hα hb hloc (K := K + 1) (by linarith) hδ₀ hδ₀₁ (ρ := 1) zero_lt_one
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    (hloc.eventually_measureReal_pos hδ₀).and <|
    ((hb.tendsto_atTop (zero_lt_one.trans hα.1)).eventually_ge_atTop ((N : ℝ) * bigJumpMean ν))
  let C := max (2 * (ν.real (Ioi 1))⁻¹) (C₁ * (2 : ℝ) ^ N)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), max x₁ x₂,
    lt_of_lt_of_le hx₁ (le_max_left _ _), fun n hn x hx δ hδ y hy ↦ ?_⟩
  have hxx1 : x₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxx2 : x₂ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx_θn : θ * (n : ℝ) ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hx0, hνx0, hbx_N⟩ := hx₂ x hxx2
  have hfin_ν : ν (Ioc x (x + δ)) ≠ ∞ := by
    have hsub : Ioc x (x + δ) ⊆ {z : ℝ | x ≤ ‖z‖} := fun z hz ↦ by
      change x ≤ ‖z‖; rw [Real.norm_eq_abs, abs_of_pos (hx0.trans hz.1)]; exact hz.1.le
    exact ne_top_of_le_ne_top (hX.isLevyMeasure.measure_norm_ge_lt_top hx0).ne (measure_mono hsub)
  have hν_pos : 0 < ν.real (Ioc x (x + δ)) :=
    hνx0.trans_le (measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hδ.1 x)) hfin_ν)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hnN : N ≤ n
  · have hstep :=
      (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp (hN n hnN)) x hx_θn)) y hy)) δ hδ
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hstep
    have hle2 : ν.real (Ioi 1) * ((centeredBigJumpProbMeasure ν).convolutionPower n).real
        (Ioc (x - y) (x - y + δ)) / ((n : ℝ) * ν.real (Ioc x (x + δ))) ≤ 2 := by
      linarith [(abs_le.mp hstep).2]
    have hmul := (div_le_iff₀ (mul_pos hn_pos hν_pos)).mp hle2
    calc ((centeredBigJumpProbMeasure ν).convolutionPower n).real (Ioc (x - y) (x - y + δ))
        = (ν.real (Ioi 1))⁻¹ * (ν.real (Ioi 1) *
            ((centeredBigJumpProbMeasure ν).convolutionPower n).real
              (Ioc (x - y) (x - y + δ))) := by
          field_simp [hr_pos.ne']
      _ ≤ (ν.real (Ioi 1))⁻¹ * (2 * ((n : ℝ) * ν.real (Ioc x (x + δ)))) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hr_pos.le)
      _ = (2 * (ν.real (Ioi 1))⁻¹) * ((n : ℝ) * ν.real (Ioc x (x + δ))) := by ring
      _ ≤ C * ((n : ℝ) * ν.real (Ioc x (x + δ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hn_pos.le measureReal_nonneg)
      _ = C * (n : ℝ) * ν.real (Ioc x (x + δ)) := by ring
  · have hn_lt : n < N := not_le.mp hnN
    have hnm_le : (n : ℝ) * bigJumpMean ν ≤ b x :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_lt.le) hm0).trans hbx_N
    have hy'_mem : y - (n : ℝ) * bigJumpMean ν ∈ Icc (-(K + 1) * b x) ((K + 1) * b x) := by
      have h1 : -K * b x ≤ y := hy.1
      have h2 : y ≤ K * b x := hy.2
      exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm0],
        by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm0]⟩
    have h304_n := h304 n hn x hxx1 δ hδ (y - (n : ℝ) * bigJumpMean ν) hy'_mem
    rw [show x - (y - (n : ℝ) * bigJumpMean ν) = x - y + (n : ℝ) * bigJumpMean ν by ring,
      ← convolutionPower_centeredBigJumpProbMeasure_real_Ioc hX hloc n (x - y) δ,
      show (1 : ℝ) + 1 = 2 by norm_num] at h304_n
    have hpow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hn_lt.le
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc ((centeredBigJumpProbMeasure ν).convolutionPower n).real (Ioc (x - y) (x - y + δ))
        ≤ C₁ * (2 : ℝ) ^ n * ν.real (Ioc x (x + δ)) := h304_n
      _ ≤ (C₁ * (2 : ℝ) ^ N) * (n : ℝ) * ν.real (Ioc x (x + δ)) := by
          have ha : C₁ * (2 : ℝ) ^ n ≤ C₁ * (2 : ℝ) ^ N :=
            mul_le_mul_of_nonneg_left hpow_le hC₁.le
          have hb1 : C₁ * (2 : ℝ) ^ N ≤ (C₁ * (2 : ℝ) ^ N) * (n : ℝ) :=
            le_mul_of_one_le_right (by positivity) h1_le_n
          exact mul_le_mul_of_nonneg_right (ha.trans hb1) measureReal_nonneg
      _ ≤ C * (n : ℝ) * ν.real (Ioc x (x + δ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hn_pos.le) measureReal_nonneg

end CenteredBigJumpAPI

end Papers.arxiv_2608_11637
