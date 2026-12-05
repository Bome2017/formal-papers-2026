module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.VelocityMixedNorms

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exact Velocity Mixed-Norm Ranges and Terminal Profile Convergence

Exact mixed-norm classifications
`\eqref{eq:velocity-mixed-iff}`--`\eqref{eq:velocity-space-endpoint}` of the pure-swirl velocity
$v(x, t) = W(r, t)e_\theta$, definition of the singular terminal profile
$v_T(x) = W_T(r)e_\theta = \beta(r - r^{\alpha-1})e_\theta$ (`\eqref{eq:terminal-profile}`),
characterization $v_T \in L^m(D) \iff \alpha > 1 - 2/m$, and strong $L^m(D)$ convergence
$v(t) \to v_T$ as $t \uparrow T$.

## Main declarations

* `velocity_memMixedLp_iff`: $v \in L^\sigma(0, T; L^m(D)) \iff \alpha > 1 - 2/m - 2/\sigma$ for
  $1 \le m, \sigma < \infty$ (`\eqref{eq:velocity-mixed-iff}`).
* `velocity_memMixedLp_top_left_iff`: $v \in L^\infty(0, T; L^m(D)) \iff \alpha > 1 - 2/m$ for
  $1 \le m < \infty$ (`\eqref{eq:velocity-time-endpoint}`).
* `velocity_memMixedLp_top_right_iff`:
  $v \in L^\sigma(0, T; L^\infty(D)) \iff \alpha > 1 - 2/\sigma$ for $1 \le \sigma < \infty$
  (`\eqref{eq:velocity-space-endpoint}`).
* `terminalSwirlAmp`, `terminalSwirlVel`: terminal profile $W_T(r) = \beta(r - r^{\alpha-1})$ and
  $v_T = W_T e_\theta$ (`\eqref{eq:terminal-profile}`).
* `terminalSwirlVel_memLp_iff`, `tendsto_eLpNorm_sub_terminalSwirlVel`: $L^m(D)$ membership and
  strong $L^m(D)$ convergence $v(t) \to v_T$ as $t \uparrow T$.

## Source correspondence (`main.tex`)

* Section 4, Lemma `\label{lem:velocity-mixed}`
  (`\eqref{eq:velocity-mixed-iff}`--`\eqref{eq:velocity-space-endpoint}`):
  `velocity_memMixedLp_iff`, `velocity_memMixedLp_top_left_iff`,
  `velocity_memMixedLp_top_right_iff`, `terminalSwirlVel_memLp_iff`,
  `tendsto_eLpNorm_sub_terminalSwirlVel`.
* Section 4, Proposition `\label{prop:extension}` (`\eqref{eq:terminal-profile}`):
  `terminalSwirlAmp`, `terminalSwirlVel`, `tendsto_swirlAmp_terminalSwirlAmp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open Filter IncompressibleNavierStokes MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Measurability and compact-subinterval bounds for `swirlVel` -/

theorem aestronglyMeasurable_swirlVel (P : AnnularBump) (α : ℝ) :
    AEStronglyMeasurable (swirlVel P α) (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
  have hcont : ContinuousOn (swirlVel P α) (cylinderSet ×ˢ Ioo 0 P.T) := by
    intro z hz
    let T' : ℝ := (z.2 + P.T) / 2
    have hT'_lt : T' < P.T := by dsimp [T']; linarith [hz.2.2]
    have hz_lt : z.2 < T' := by dsimp [T']; linarith [hz.2.2]
    exact ((contDiffOn_swirlVel_spacetime α hT'_lt).continuousOn.continuousAt
      ((isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ _, hz_lt⟩)).continuousWithinAt
  have haes := hcont.aestronglyMeasurable (μ := volume)
    (measurableSet_cylinderSet.prod measurableSet_Ioo)
  rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at haes

theorem aestronglyMeasurable_eLpNorm_swirlVel (P : AnnularBump) (α m : ℝ) (hm : 1 ≤ m) :
    AEStronglyMeasurable
      (fun t ↦ (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal)
      (timeIntervalMeas P.T) := by
  have hm_pos : 0 < m := by linarith
  have hprod_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ q.1 * |swirlAmp P α q.1 q.2| ^ m) (Ioo 0 1 ×ˢ Ioo 0 P.T) := by
    have hR_cont : ContinuousOn (fun q : ℝ × ℝ ↦ P.rescaleR q.2) (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      P.contDiffOn_rescaleR.continuousOn.comp continuousOn_snd fun _ hq ↦ hq.2.2
    have harg_cont : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 / P.rescaleR q.2)
        (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      continuousOn_fst.div hR_cont fun _ hq ↦ (P.rescaleR_pos hq.2.2).ne'
    have hphi_cont : ContinuousOn (fun q : ℝ × ℝ ↦ P.scaledPhi q.1 q.2)
        (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      P.contDiff_phi0.continuous.comp_continuousOn harg_cont |>.div hR_cont
        fun _ hq ↦ (P.rescaleR_pos hq.2.2).ne'
    have hrpow : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ α) (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      continuousOn_fst.rpow_const fun _ hq ↦ Or.inl hq.1.1.ne'
    have hW_cont : ContinuousOn (fun q : ℝ × ℝ ↦ swirlAmp P α q.1 q.2)
        (Ioo 0 1 ×ˢ Ioo 0 P.T) :=
      (hrpow.mul hphi_cont).add (continuousOn_const.mul continuousOn_fst)
    exact continuousOn_fst.mul (hW_cont.abs.rpow_const fun _ _ ↦ Or.inr hm_pos.le)
  have haes_prod : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ q.2 * |swirlAmp P α q.2 q.1| ^ m)
      ((volume.restrict (Ioo 0 P.T)).prod (volume.restrict (Ioo 0 1))) := by
    have hswap : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 * |swirlAmp P α q.2 q.1| ^ m)
        (Ioo 0 P.T ×ˢ Ioo 0 1) :=
      hprod_cont.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩
    have haes := hswap.aestronglyMeasurable (μ := volume)
      (measurableSet_Ioo.prod measurableSet_Ioo)
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at haes
  have hint_meas := haes_prod.integral_prod_right'
  have hpow_meas : AEStronglyMeasurable
      (fun t ↦ (2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m) ^ (1 / m))
      (timeIntervalMeas P.T) :=
    (continuous_id.rpow_const fun _ ↦
      Or.inr (one_div_nonneg.mpr hm_pos.le)).comp_aestronglyMeasurable
      (hint_meas.const_mul (2 * Real.pi))
  refine hpow_meas.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hnorm_pow := eLpNorm_pureSwirlVec_toReal_rpow
    ((continuousOn_swirlAmp_Ioo P α ht.2).aestronglyMeasurable measurableSet_Ioo)
    hm (integrableOn_radial_swirlAmp_rpow P α m ht.2 hm)
  have hsw : (fun x ↦ swirlVel P α (x, t)) = pureSwirlVec (fun r ↦ swirlAmp P α r t) := rfl
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hnorm_pow
  rw [hsw, ← hnorm_pow, ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_one_div_cancel hm_pos.ne', Real.rpow_one]

private lemma sSup_image_Ioo_eq_ciSup_rat {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioo (0 : ℝ) 1))
    (hg_bdd : BddAbove (g '' Ioo (0 : ℝ) 1)) :
    sSup (g '' Ioo (0 : ℝ) 1) =
      ⨆ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}, g (q : ℝ) := by
  have : Nonempty {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1} :=
    ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩
  have hbdd_rat : BddAbove (range fun q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1} ↦ g (q : ℝ)) := by
    obtain ⟨M, hM⟩ := hg_bdd
    refine ⟨M, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hM ⟨(q : ℝ), q.2, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_Ioo.mpr zero_lt_one).image g) ?_
    rintro _ ⟨r, hr, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hnhds : {x ∈ Ioo (0 : ℝ) 1 | g r - ε < g x} ∈ 𝓝 r := by
      have h1 : Ioo (0 : ℝ) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
      have h2 : ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1] r, g r - ε < g x :=
        (hg_cont r hr).eventually (Ioi_mem_nhds (by linarith))
      rw [eventually_nhdsWithin_iff] at h2
      filter_upwards [h1, h2] with x hx1 hx2
      exact ⟨hx1, hx2 hx1⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open isOpen_ball ⟨r, mem_ball_self hδ_pos⟩
    have hq_mem := hδ_sub hq
    have hq_le : g (q : ℝ) ≤ ⨆ q' : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}, g (q' : ℝ) :=
      le_ciSup hbdd_rat ⟨q, hq_mem.1⟩
    linarith [hq_mem.2]
  · refine ciSup_le fun q ↦ ?_
    exact le_csSup hg_bdd ⟨(q : ℝ), q.2, rfl⟩

private lemma bddAbove_swirlAmp_Ioo' (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t < P.T) :
    BddAbove ((fun r ↦ |swirlAmp P α r t|) '' Ioo (0 : ℝ) 1) := by
  obtain ⟨C, hC_pos, hC⟩ := abs_swirlAmp_le P hα0
  have hs_pos : 0 < P.T - t := sub_pos.mpr ht
  refine ⟨C * (1 / (P.T - t)) + P.beta, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hr_pow_le : r ^ (α + 1) ≤ 1 := Real.rpow_le_one hr.1.le hr.2.le (by linarith)
  have hden_ge : P.T - t ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_left (sq_nonneg r)
  have hquot : r ^ (α + 1) / (r ^ 2 + (P.T - t)) ≤ 1 / (P.T - t) :=
    div_le_div₀ zero_le_one hr_pow_le hs_pos hden_ge
  calc |swirlAmp P α r t|
      ≤ C * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) + P.beta * r := hC r hr.1.le t ht
    _ ≤ C * (1 / (P.T - t)) + P.beta * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hquot hC_pos.le)
          (mul_le_mul_of_nonneg_left hr.2.le P.beta_pos.le)
    _ = C * (1 / (P.T - t)) + P.beta := by ring

theorem swirlVel_memLp_top_slice (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t < P.T) :
    MemLp (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas := by
  have haes : AEStronglyMeasurable (fun x ↦ swirlVel P α (x, t)) cylDomainMeas :=
    ((contDiff_swirlVel_space α ht).continuous.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  obtain ⟨M, hM⟩ := bddAbove_swirlAmp_Ioo' P hα0 hα1 ht
  refine MemLp.of_bound haes (max 0 M) ?_
  filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
  change ‖pureSwirlVec (fun r ↦ swirlAmp P α r t) x‖ ≤ max 0 M
  by_cases hr0 : TauCeti.PDE.cylRadius x = 0
  · have hzero : pureSwirlVec (fun r ↦ swirlAmp P α r t) x = 0 := by
      ext i; fin_cases i <;> simp [pureSwirlVec_def, hr0]
    rw [hzero, norm_zero]
    exact le_max_left 0 M
  · have hr_pos : 0 < TauCeti.PDE.cylRadius x :=
      lt_of_le_of_ne (TauCeti.PDE.cylRadius_nonneg x) (Ne.symm hr0)
    rw [norm_pureSwirlVec hr0]
    exact (hM ⟨TauCeti.PDE.cylRadius x, ⟨hr_pos, hx.1⟩, rfl⟩).trans (le_max_right 0 M)

theorem aestronglyMeasurable_eLpNorm_top_swirlVel (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    AEStronglyMeasurable
      (fun t ↦ (eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal)
      (timeIntervalMeas P.T) := by
  have : Nonempty {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1} :=
    ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩
  have hR_cont : ContinuousOn P.rescaleR (Ioo 0 P.T) :=
    P.contDiffOn_rescaleR.continuousOn.mono Ioo_subset_Iio_self
  have haes_sup : AEStronglyMeasurable
      (fun t : ℝ ↦ ⨆ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}, |swirlAmp P α (q : ℝ) t|)
      (timeIntervalMeas P.T) := by
    refine AEMeasurable.aestronglyMeasurable ?_
    have hq_meas (q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}) :
        AEMeasurable (fun t : ℝ ↦ |swirlAmp P α (q : ℝ) t|) (timeIntervalMeas P.T) := by
      have harg : ContinuousOn (fun t : ℝ ↦ (q : ℝ) / P.rescaleR t) (Ioo 0 P.T) :=
        continuousOn_const.div hR_cont fun _ ht ↦ (P.rescaleR_pos ht.2).ne'
      have hphi : ContinuousOn (fun t : ℝ ↦ P.scaledPhi (q : ℝ) t) (Ioo 0 P.T) :=
        (P.contDiff_phi0.continuous.comp_continuousOn harg).div
          hR_cont fun _ ht ↦ (P.rescaleR_pos ht.2).ne'
      exact ((continuousOn_const.mul hphi).add continuousOn_const).abs.aemeasurable
        measurableSet_Ioo
    exact AEMeasurable.iSup hq_meas
  refine haes_sup.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsw : (fun x ↦ swirlVel P α (x, t)) = pureSwirlVec (fun r ↦ swirlAmp P α r t) := rfl
  rw [hsw, eLpNorm_top_pureSwirlVec_of_continuousOn (continuousOn_swirlAmp_Ioo P α ht.2)
    (bddAbove_swirlAmp_Ioo' P hα0 hα1 ht.2),
    sSup_image_Ioo_eq_ciSup_rat
      (continuousOn_swirlAmp_Ioo P α ht.2).abs (bddAbove_swirlAmp_Ioo' P hα0 hα1 ht.2)]

private lemma eLpNorm_swirlVel_bdd_Icc (P : AnnularBump) (α : ℝ) {m tₘ : ℝ}
    (hm : 1 ≤ m) (htₘ : tₘ < P.T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 tₘ,
      (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤ M := by
  have hm_pos : 0 < m := by linarith
  let T' : ℝ := (tₘ + P.T) / 2
  have hT'_lt : T' < P.T := by dsimp [T']; linarith
  have htₘ_lt : tₘ < T' := by dsimp [T']; linarith
  have hcont : ContinuousOn (swirlVel P α) (cylinderClosure ×ˢ Icc 0 tₘ) := by
    intro z hz
    have hz_lt : z.2 < T' := lt_of_le_of_lt hz.2.2 htₘ_lt
    exact ((contDiffOn_swirlVel_spacetime α hT'_lt).continuousOn.continuousAt
      ((isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ _, hz_lt⟩)).continuousWithinAt
  obtain ⟨B, hB⟩ :=
    (isCompact_cylinderClosure.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  let B₀ : ℝ := max 0 B
  have hB₀ : 0 ≤ B₀ := le_max_left 0 B
  let M : ℝ := (cylDomainMeas univ).toReal ^ (1 / m) * B₀
  refine ⟨M, mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hB₀, fun t ht ↦ ?_⟩
  have haes : AEStronglyMeasurable (fun x ↦ swirlVel P α (x, t)) cylDomainMeas :=
    ((contDiff_swirlVel_space α (lt_of_le_of_lt ht.2 htₘ)).continuous.aestronglyMeasurable
      ).mono_measure Measure.restrict_le_self
  have hle : eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas ≤
      cylDomainMeas univ ^ (1 / m) * ENNReal.ofReal B₀ := by
    have h0 := eLpNorm_le_of_ae_bound haes (p := ENNReal.ofReal m) (C := B₀) ?_
    · rw [ENNReal.toReal_ofReal hm_pos.le] at h0
      rwa [one_div]
    · filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
      exact (hB (x, t) ⟨cylinderSet_subset_cylinderClosure hx, ht⟩).trans (le_max_right 0 B)
  have hfin : cylDomainMeas univ ^ (1 / m) * ENNReal.ofReal B₀ ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hm_pos.le) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top
  calc (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal
      ≤ (cylDomainMeas univ ^ (1 / m) * ENNReal.ofReal B₀).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = M := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hB₀]

private lemma abs_log_rpow_le_rpow_neg_half {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hq : 0 < q) :
    |Real.log s| ^ q ≤ (2 * q) ^ q * s ^ (-(1 : ℝ) / 2) := by
  let ε : ℝ := 1 / (2 * q)
  have hε_pos : 0 < ε := by positivity
  have hlog_neg : Real.log s < 0 := Real.log_neg hs0 hs1
  have hlog_le : |Real.log s| ≤ (2 * q) * s ^ (-ε) := by
    rw [abs_of_neg hlog_neg]
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs0 (-ε))
    rw [Real.log_rpow hs0] at h1
    have h2 : -ε * Real.log s ≤ s ^ (-ε) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * q)
    have hsimpl : (2 * q) * (-ε * Real.log s) = -Real.log s := by
      dsimp [ε]; field_simp [hq.ne']
    linarith
  calc |Real.log s| ^ q ≤ ((2 * q) * s ^ (-ε)) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) hlog_le hq.le
    _ = (2 * q) ^ q * (s ^ (-ε)) ^ q :=
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hs0.le _)
    _ = (2 * q) ^ q * s ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_mul hs0.le]
        congr 2; dsimp [ε]; field_simp [hq.ne']

private lemma integrableOn_abs_log_rpow_sub (P : AnnularBump) {tₘ q : ℝ}
    (htₘ : tₘ < P.T) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ |Real.log (P.T - t)| ^ q) (Ioo tₘ P.T) volume := by
  let δ : ℝ := min (1 / 2) ((P.T - tₘ) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  let t₁ : ℝ := P.T - δ
  have htₘ_lt_t₁ : tₘ < t₁ := by
    have : δ ≤ (P.T - tₘ) / 2 := min_le_right _ _
    dsimp [t₁]; linarith
  have ht₁_lt_T : t₁ < P.T := by dsimp [t₁]; linarith
  have hcont_left : ContinuousOn (fun t : ℝ ↦ |Real.log (P.T - t)| ^ q) (Icc tₘ t₁) :=
    (((continuousOn_const.sub continuousOn_id).log fun x (hx : x ∈ Icc tₘ t₁) ↦
      sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hx.2 ht₁_lt_T))).abs.rpow_const
      fun _ _ ↦ Or.inr hq.le)
  have hint_left : IntegrableOn (fun t : ℝ ↦ |Real.log (P.T - t)| ^ q) (Ioo tₘ t₁) volume :=
    hcont_left.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_right : IntegrableOn (fun t : ℝ ↦ |Real.log (P.T - t)| ^ q) (Ioo t₁ P.T) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ |Real.log (P.T - t)| ^ q) (Ioo t₁ P.T) :=
      (((continuousOn_const.sub continuousOn_id).log fun x (hx : x ∈ Ioo t₁ P.T) ↦
        sub_ne_zero.mpr (ne_of_gt hx.2)).abs.rpow_const
        fun _ _ ↦ Or.inr hq.le)
    have haes : AEStronglyMeasurable (fun t : ℝ ↦ |Real.log (P.T - t)| ^ q)
        (volume.restrict (Ioo t₁ P.T)) :=
      hcont.aestronglyMeasurable measurableSet_Ioo
    have hint_dom : IntegrableOn (fun t : ℝ ↦ (2 * q) ^ q * (P.T - t) ^ (-(1 : ℝ) / 2))
        (Ioo t₁ P.T) volume :=
      ((integrableOn_sub_rpow_Ioo_of_lt_iff ht₁_lt_T).mpr (by norm_num)).const_mul _
    refine hint_dom.mono' haes (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
    have hs0 : 0 < P.T - t := sub_pos.mpr ht.2
    have hs1 : P.T - t < 1 := by
      have h1 : P.T - t < δ := by dsimp [t₁] at ht; linarith [ht.1]
      have h2 : δ ≤ 1 / 2 := min_le_left _ _
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact abs_log_rpow_le_rpow_neg_half hs0 hs1 hq
  have h1 : IntervalIntegrable (fun t : ℝ ↦ |Real.log (P.T - t)| ^ q) volume tₘ t₁ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htₘ_lt_t₁.le).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_left)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ |Real.log (P.T - t)| ^ q) volume t₁ P.T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁_lt_T.le).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_right)
  have hcomb := h1.trans h2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (htₘ_lt_t₁.trans ht₁_lt_T).le,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hcomb
  exact hcomb

/-! ### 2. Exact mixed-norm classifications
`\eqref{eq:velocity-mixed-iff}`--`\eqref{eq:velocity-space-endpoint}` -/

private lemma integrableOn_eLpNorm_swirlVel_Ioo_iff_Ioo_tail (P : AnnularBump) (α : ℝ)
    {m σ tₘ : ℝ} (hm : 1 ≤ m) (hσ : 1 ≤ σ) (htₘ0 : 0 ≤ tₘ) (htₘ : tₘ < P.T) :
    IntegrableOn
        (fun t ↦
          |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal| ^ σ)
        (Ioo 0 P.T) volume ↔
      IntegrableOn
        (fun t ↦
          |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal| ^ σ)
        (Ioo tₘ P.T) volume := by
  have hσ_pos : 0 < σ := by linarith
  constructor
  · exact fun h ↦ h.mono_set (Ioo_subset_Ioo_left htₘ0)
  · intro hint_tail
    obtain ⟨M, hM0, hM⟩ := eLpNorm_swirlVel_bdd_Icc P α hm htₘ
    have haes_all : AEStronglyMeasurable
        (fun t ↦
          |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal| ^ σ)
        (volume.restrict (Ioo 0 P.T)) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hσ_pos.le).comp_aestronglyMeasurable
        (aestronglyMeasurable_eLpNorm_swirlVel P α m hm)
    have hint_head : IntegrableOn
        (fun t ↦
          |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal| ^ σ)
        (Ioo 0 tₘ) volume := by
      refine (integrableOn_const (C := M ^ σ) (hs := measure_Ioo_lt_top.ne)).mono'
        (haes_all.mono_set (Ioo_subset_Ioo_right htₘ.le))
        (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hM t ⟨ht.1.le, ht.2.le⟩) hσ_pos.le
    have h1 : IntervalIntegrable
        (fun t ↦
          |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal| ^ σ)
        volume 0 tₘ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htₘ0).mpr
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_head)
    have h2 : IntervalIntegrable
        (fun t ↦
          |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal| ^ σ)
        volume tₘ P.T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htₘ.le).mpr
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_tail)
    have hcomb := h1.trans h2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le P.T_pos.le,
      integrableOn_Ioc_iff_integrableOn_Ioo] at hcomb
    exact hcomb

/-- Exact mixed-norm range of the velocity `\eqref{eq:velocity-mixed-iff}`:
for $0 < \alpha < 1$ and $1 \le m, \sigma < \infty$,
$v \in L^\sigma(0, T; L^m(D)) \iff \alpha > 1 - 2/m - 2/\sigma$. -/
theorem velocity_memMixedLp_iff (P : AnnularBump) {α m σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) (hσ : 1 ≤ σ) :
    MeasureTheory.MemMixedLp (swirlVel P α) (ENNReal.ofReal m) (ENNReal.ofReal σ)
        cylDomainMeas (timeIntervalMeas P.T) ↔
      α > 1 - 2 / m - 2 / σ := by
  have hm_pos : 0 < m := by linarith
  have hσ_pos : 0 < σ := by linarith
  have hslice_ae : ∀ᵐ t ∂timeIntervalMeas P.T,
      MemLp (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact swirlVel_memLp_slice P α m ht.2 hm
  rw [memMixedLp_cyl_iff_of_ae_memLp (aestronglyMeasurable_swirlVel P α) hslice_ae,
    memLp_ofReal_Ioo_iff_integrableOn_rpow hσ (aestronglyMeasurable_eLpNorm_swirlVel P α m hm)]
  have haes_pow : AEStronglyMeasurable
      (fun t ↦
        |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal| ^ σ)
      (volume.restrict (Ioo 0 P.T)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hσ_pos.le).comp_aestronglyMeasurable
      (aestronglyMeasurable_eLpNorm_swirlVel P α m hm)
  rcases lt_trichotomy (m * (1 - α)) 2 with hsub | hcrit | hsup
  · have hα_gt : α > 1 - 2 / m - 2 / σ := by
      have h1 : 1 - α < 2 / m := (lt_div_iff₀' hm_pos).mpr hsub
      have h2 : 0 < 2 / σ := by positivity
      linarith
    simp only [hα_gt, iff_true]
    obtain ⟨_, C, _, _, hC, _, _, hup, _⟩ :=
      velocity_eLpNorm_subcritical_rate P hα0 hα1 hm hsub
    refine (integrableOn_const (C := C ^ σ) (hs := measure_Ioo_lt_top.ne)).mono' haes_pow
      (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hup t ⟨ht.1.le, ht.2⟩) hσ_pos.le
  · have hα_gt : α > 1 - 2 / m - 2 / σ := by
      have h1 : 1 - α = 2 / m := (eq_div_iff hm_pos.ne').mpr (by linarith [hcrit])
      have h2 : 0 < 2 / σ := by positivity
      linarith
    simp only [hα_gt, iff_true]
    obtain ⟨_, C, tₘ, _, hC, htₘ_lt, htₘ0, hrate⟩ :=
      velocity_eLpNorm_critical_rate P hα0 hα1 hm hcrit
    rw [integrableOn_eLpNorm_swirlVel_Ioo_iff_Ioo_tail P α hm hσ htₘ0 htₘ_lt]
    have hint_log := (integrableOn_abs_log_rpow_sub P htₘ_lt
      (by positivity : 0 < σ / m)).const_mul (C ^ σ)
    refine hint_log.mono' (haes_pow.mono_set (Ioo_subset_Ioo_left htₘ0))
      (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg ENNReal.toReal_nonneg]
    calc (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ σ
        ≤ (C * |Real.log (P.T - t)| ^ (1 / m)) ^ σ :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg (hrate t ht).2 hσ_pos.le
      _ = C ^ σ * |Real.log (P.T - t)| ^ (σ / m) := by
          rw [Real.mul_rpow hC.le (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), one_div_mul_eq_div]
  · obtain ⟨c, C, tₘ, hc, hC, htₘ_lt, htₘ0, hup, hlow⟩ :=
      velocity_eLpNorm_supercritical_rate P hα0 hα1 hm hsup
    rw [integrableOn_eLpNorm_swirlVel_Ioo_iff_Ioo_tail P α hm hσ htₘ0 htₘ_lt]
    have hexp_iff : -1 < (-(1 - α) / 2 + 1 / m) * σ ↔ α > 1 - 2 / m - 2 / σ := by
      have h1 : (-(1 - α) / 2 + 1 / m) * σ - (-1) =
          (σ / 2) * (α - (1 - 2 / m - 2 / σ)) := by
        field_simp [hm_pos.ne', hσ_pos.ne']
        ring
      constructor <;> intro h <;> nlinarith [show 0 < σ / 2 by positivity]
    rw [← hexp_iff]
    constructor
    · intro hint_tail
      have haes_t : AEStronglyMeasurable
          (fun t : ℝ ↦ (P.T - t) ^ ((-(1 - α) / 2 + 1 / m) * σ))
          (volume.restrict (Ioo tₘ P.T)) :=
        ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
      have hint_pow : IntegrableOn
          (fun t : ℝ ↦ (P.T - t) ^ ((-(1 - α) / 2 + 1 / m) * σ)) (Ioo tₘ P.T) volume := by
        refine (hint_tail.const_mul (c ^ (-σ))).mono' haes_t
          (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
        have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _),
          abs_of_nonneg ENNReal.toReal_nonneg]
        have hpow := Real.rpow_le_rpow (by positivity) (hlow t ht) hσ_pos.le
        rw [Real.mul_rpow hc.le (Real.rpow_nonneg hs_pos.le _),
          ← Real.rpow_mul hs_pos.le] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hc.le (-σ))
        rwa [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
      exact (integrableOn_sub_rpow_Ioo_of_lt_iff htₘ_lt).mp hint_pow
    · intro hexp
      have hint_pow := ((integrableOn_sub_rpow_Ioo_of_lt_iff htₘ_lt).mpr hexp).const_mul (C ^ σ)
      refine hint_pow.mono' (haes_pow.mono_set (Ioo_subset_Ioo_left htₘ0))
        (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
      have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg ENNReal.toReal_nonneg]
      calc (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ σ
          ≤ (C * (P.T - t) ^ (-(1 - α) / 2 + 1 / m)) ^ σ :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg (hup t ⟨htₘ0.trans ht.1.le, ht.2⟩) hσ_pos.le
        _ = C ^ σ * (P.T - t) ^ ((-(1 - α) / 2 + 1 / m) * σ) := by
            rw [Real.mul_rpow hC.le (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_mul hs_pos.le]

/-- Time-endpoint mixed-norm classification `\eqref{eq:velocity-time-endpoint}`:
for $0 < \alpha < 1$ and $1 \le m < \infty$,
$v \in L^\infty(0, T; L^m(D)) \iff \alpha > 1 - 2/m$. -/
theorem velocity_memMixedLp_top_left_iff (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) :
    MeasureTheory.MemMixedLp (swirlVel P α) (ENNReal.ofReal m) (∞ : ℝ≥0∞)
        cylDomainMeas (timeIntervalMeas P.T) ↔
      α > 1 - 2 / m := by
  have hm_pos : 0 < m := by linarith
  have hslice_ae : ∀ᵐ t ∂timeIntervalMeas P.T,
      MemLp (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact swirlVel_memLp_slice P α m ht.2 hm
  rw [memMixedLp_cyl_iff_of_ae_memLp (aestronglyMeasurable_swirlVel P α) hslice_ae]
  have hsub_iff : m * (1 - α) < 2 ↔ α > 1 - 2 / m := by
    have h1 : m * (1 - α) < 2 ↔ 1 - α < 2 / m := (lt_div_iff₀' hm_pos).symm
    rw [h1]; constructor <;> intro h <;> linarith
  rw [← hsub_iff]
  constructor
  · intro hmem
    by_contra hge
    push Not at hge
    have haes := aestronglyMeasurable_eLpNorm_swirlVel P α m hm
    have hlt_top : eLpNorm (fun t ↦ (eLpNorm (fun x ↦ swirlVel P α (x, t))
        (ENNReal.ofReal m) cylDomainMeas).toReal) (∞ : ℝ≥0∞) (timeIntervalMeas P.T) <
        (∞ : ℝ≥0∞) := hmem.eLpNorm_lt_top
    rw [eLpNorm_exponent_top haes] at hlt_top
    let M : ℝ := (eLpNormEssSup (fun t ↦ (eLpNorm (fun x ↦ swirlVel P α (x, t))
        (ENNReal.ofReal m) cylDomainMeas).toReal) (timeIntervalMeas P.T)).toReal
    have hae_bdd : ∀ᵐ t ∂timeIntervalMeas P.T,
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤ M := by
      filter_upwards [ae_le_eLpNormEssSup (f := fun t ↦ (eLpNorm (fun x ↦ swirlVel P α (x, t))
          (ENNReal.ofReal m) cylDomainMeas).toReal) (μ := timeIntervalMeas P.T)] with t ht
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hlt_top.ne] at ht
      have hle := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ht
      rwa [Real.norm_of_nonneg ENNReal.toReal_nonneg] at hle
    rcases eq_or_lt_of_le hge with heq | hgt
    · obtain ⟨c, _, tₘ, hc, _, htₘ_lt, htₘ0, hrate⟩ :=
        velocity_eLpNorm_critical_rate P hα0 hα1 hm heq.symm
      let δ : ℝ := min (1 / 2) (Real.exp (-(((M + 1) / c) ^ m)))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
      let t₁ : ℝ := max tₘ (P.T - δ)
      have ht₁_lt_T : t₁ < P.T := max_lt htₘ_lt (by linarith)
      have hsub_all : Ioo t₁ P.T ⊆ Ioo 0 P.T :=
        Ioo_subset_Ioo_left (htₘ0.trans (le_max_left _ _))
      have hzero : timeIntervalMeas P.T (Ioo t₁ P.T) = 0 := by
        refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae_bdd)
        have ht_rate : t ∈ Ioo tₘ P.T := ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩
        have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
        have hs_lt_δ : P.T - t < δ := by
          have : P.T - δ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
          linarith
        have hs_lt_exp : P.T - t < Real.exp (-(((M + 1) / c) ^ m)) :=
          lt_of_lt_of_le hs_lt_δ (min_le_right _ _)
        have hlog_lt : Real.log (P.T - t) < -(((M + 1) / c) ^ m) :=
          (Real.log_lt_iff_lt_exp hs_pos).mpr hs_lt_exp
        have hpow_lt : ((M + 1) / c) ^ m < |Real.log (P.T - t)| := by
          have hlog_neg : Real.log (P.T - t) < 0 := by
            have : 0 ≤ ((M + 1) / c) ^ m := Real.rpow_nonneg (by positivity [hc]) m
            linarith
          rw [abs_of_neg hlog_neg]; linarith
        have hrpow := Real.rpow_lt_rpow (by positivity [hc]) hpow_lt (one_div_pos.mpr hm_pos)
        rw [← Real.rpow_mul (by positivity [hc]), mul_one_div_cancel hm_pos.ne',
          Real.rpow_one] at hrpow
        have hgt_M : M < (eLpNorm (fun x ↦ swirlVel P α (x, t))
            (ENNReal.ofReal m) cylDomainMeas).toReal := by
          have hmul : M + 1 < c * |Real.log (P.T - t)| ^ (1 / m) := by
            have := mul_lt_mul_of_pos_left hrpow hc
            rwa [mul_div_cancel₀ _ hc.ne'] at this
          linarith [(hrate t ht_rate).1]
        exact not_le.mpr hgt_M
      rw [timeIntervalMeas_def, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left hsub_all, Real.volume_Ioo] at hzero
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht₁_lt_T)).ne' hzero
    · obtain ⟨c, _, tₘ, hc, _, htₘ_lt, htₘ0, _, hlow⟩ :=
        velocity_eLpNorm_supercritical_rate P hα0 hα1 hm hgt
      let γ : ℝ := (m * (1 - α) - 2) / (2 * m)
      have hγ_pos : 0 < γ := by positivity
      have hexp_eq : -(1 - α) / 2 + 1 / m = -γ := by
        dsimp [γ]; field_simp [hm_pos.ne']; ring
      let δ : ℝ := (c / (M + 1)) ^ (1 / γ)
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity [hc]) _
      let t₁ : ℝ := max tₘ (P.T - δ)
      have ht₁_lt_T : t₁ < P.T := max_lt htₘ_lt (by linarith)
      have hsub_all : Ioo t₁ P.T ⊆ Ioo 0 P.T :=
        Ioo_subset_Ioo_left (htₘ0.trans (le_max_left _ _))
      have hzero : timeIntervalMeas P.T (Ioo t₁ P.T) = 0 := by
        refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae_bdd)
        have ht_rate : t ∈ Ioo tₘ P.T := ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩
        have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
        have hs_lt_δ : P.T - t < δ := by
          have : P.T - δ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
          linarith
        have hp1 := Real.rpow_lt_rpow hs_pos.le hs_lt_δ hγ_pos
        rw [← Real.rpow_mul (by positivity [hc]), one_div_mul_cancel hγ_pos.ne',
          Real.rpow_one] at hp1
        have hp2 : (M + 1) / c < (P.T - t) ^ (-γ) := by
          have hmul1 : (M + 1) * (P.T - t) ^ γ < c := by
            have := mul_lt_mul_of_pos_left hp1 (by positivity : (0 : ℝ) < M + 1)
            rwa [mul_div_cancel₀ _ (by positivity : (M + 1 : ℝ) ≠ 0)] at this
          rw [Real.rpow_neg hs_pos.le, ← one_div,
            div_lt_div_iff₀ hc (Real.rpow_pos_of_pos hs_pos γ)]
          linarith
        have hgt_M : M < (eLpNorm (fun x ↦ swirlVel P α (x, t))
            (ENNReal.ofReal m) cylDomainMeas).toReal := by
          have hmul : M + 1 < c * (P.T - t) ^ (-γ) := by
            have := mul_lt_mul_of_pos_left hp2 hc
            rwa [mul_div_cancel₀ _ hc.ne'] at this
          have hlow' := hlow t ht_rate
          rw [hexp_eq] at hlow'
          linarith
        exact not_le.mpr hgt_M
      rw [timeIntervalMeas_def, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left hsub_all, Real.volume_Ioo] at hzero
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht₁_lt_T)).ne' hzero
  · intro hsub
    obtain ⟨_, C, _, _, hC, _, _, hup, _⟩ :=
      velocity_eLpNorm_subcritical_rate P hα0 hα1 hm hsub
    refine MemLp.of_bound (aestronglyMeasurable_eLpNorm_swirlVel P α m hm) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hup t ⟨ht.1.le, ht.2⟩

/-- Space-endpoint mixed-norm classification `\eqref{eq:velocity-space-endpoint}`:
for $0 < \alpha < 1$ and $1 \le \sigma < \infty$,
$v \in L^\sigma(0, T; L^\infty(D)) \iff \alpha > 1 - 2/\sigma$. -/
theorem velocity_memMixedLp_top_right_iff (P : AnnularBump) {α σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : 1 ≤ σ) :
    MeasureTheory.MemMixedLp (swirlVel P α) (∞ : ℝ≥0∞) (ENNReal.ofReal σ)
        cylDomainMeas (timeIntervalMeas P.T) ↔
      α > 1 - 2 / σ := by
  have hσ_pos : 0 < σ := by linarith
  have hslice_ae : ∀ᵐ t ∂timeIntervalMeas P.T,
      MemLp (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact swirlVel_memLp_top_slice P hα0 hα1 ht.2
  have haes_top := aestronglyMeasurable_eLpNorm_top_swirlVel P hα0 hα1
  rw [memMixedLp_cyl_iff_of_ae_memLp (aestronglyMeasurable_swirlVel P α) hslice_ae,
    memLp_ofReal_Ioo_iff_integrableOn_rpow hσ haes_top]
  obtain ⟨c, C, t₀, hc, hC, ht₀_lt, ht₀0, hrate⟩ := velocity_eLpNorm_top_rate P hα0 hα1
  have haes_pow : AEStronglyMeasurable
      (fun t ↦
        |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal| ^ σ)
      (volume.restrict (Ioo 0 P.T)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hσ_pos.le).comp_aestronglyMeasurable haes_top
  have htail_iff :
      IntegrableOn
          (fun t ↦
            |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal| ^ σ)
          (Ioo 0 P.T) volume ↔
        IntegrableOn
          (fun t ↦
            |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal| ^ σ)
          (Ioo t₀ P.T) volume := by
    constructor
    · exact fun h ↦ h.mono_set (Ioo_subset_Ioo_left ht₀0)
    · intro hint_tail
      obtain ⟨C₁, hC₁, hup₁⟩ := velocity_eLpNorm_top_upper P hα0 hα1
      let M : ℝ := C₁ * (P.T - t₀) ^ (-(1 - α) / 2)
      have hint_head : IntegrableOn
          (fun t ↦
            |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal| ^ σ)
          (Ioo 0 t₀) volume := by
        refine (integrableOn_const (C := M ^ σ) (hs := measure_Ioo_lt_top.ne)).mono'
          (haes_pow.mono_set (Ioo_subset_Ioo_right ht₀_lt.le))
          (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg ENNReal.toReal_nonneg]
        have hle_M :
            (eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal ≤ M := by
          calc (eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal
              ≤ C₁ * (P.T - t) ^ (-(1 - α) / 2) := hup₁ t ⟨ht.1.le, ht.2.trans ht₀_lt⟩
            _ ≤ C₁ * (P.T - t₀) ^ (-(1 - α) / 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht₀_lt) (by linarith [ht.2])
                    (by linarith)) hC₁.le
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg hle_M hσ_pos.le
      have h1 : IntervalIntegrable
          (fun t ↦
            |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal| ^ σ)
          volume 0 t₀ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀0).mpr
          ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_head)
      have h2 : IntervalIntegrable
          (fun t ↦
            |(eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal| ^ σ)
          volume t₀ P.T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_lt.le).mpr
          ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_tail)
      have hcomb := h1.trans h2
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le P.T_pos.le,
        integrableOn_Ioc_iff_integrableOn_Ioo] at hcomb
      exact hcomb
  rw [htail_iff]
  have hexp_iff : -1 < (-(1 - α) / 2) * σ ↔ α > 1 - 2 / σ := by
    have h1 : (-(1 - α) / 2) * σ - (-1) = (σ / 2) * (α - (1 - 2 / σ)) := by
      field_simp [hσ_pos.ne']; ring
    constructor <;> intro h <;> nlinarith [show 0 < σ / 2 by positivity]
  rw [← hexp_iff]
  constructor
  · intro hint_tail
    have haes_t : AEStronglyMeasurable (fun t : ℝ ↦ (P.T - t) ^ ((-(1 - α) / 2) * σ))
        (volume.restrict (Ioo t₀ P.T)) :=
      ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
    have hint_pow : IntegrableOn (fun t : ℝ ↦ (P.T - t) ^ ((-(1 - α) / 2) * σ))
        (Ioo t₀ P.T) volume := by
      refine (hint_tail.const_mul (c ^ (-σ))).mono' haes_t
        (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
      have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _),
        abs_of_nonneg ENNReal.toReal_nonneg]
      have hpow := Real.rpow_le_rpow (by positivity) (hrate t ht).1 hσ_pos.le
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_mul hs_pos.le] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hc.le (-σ))
      rwa [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    exact (integrableOn_sub_rpow_Ioo_of_lt_iff ht₀_lt).mp hint_pow
  · intro hexp
    have hint_pow := ((integrableOn_sub_rpow_Ioo_of_lt_iff ht₀_lt).mpr hexp).const_mul (C ^ σ)
    refine hint_pow.mono' (haes_pow.mono_set (Ioo_subset_Ioo_left ht₀0))
      (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
    have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg ENNReal.toReal_nonneg]
    calc (eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal ^ σ
        ≤ (C * (P.T - t) ^ (-(1 - α) / 2)) ^ σ :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg (hrate t ht).2 hσ_pos.le
      _ = C ^ σ * (P.T - t) ^ ((-(1 - α) / 2) * σ) := by
          rw [Real.mul_rpow hC.le (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_mul hs_pos.le]

/-! ### 3. Singular terminal profile $v_T(x) = W_T(r)e_\theta$ and strong $L^m(D)$ convergence -/

/-- Terminal swirl amplitude $W_T(r) = \beta(r - r^{\alpha - 1})$
(`\eqref{eq:terminal-profile}`). -/
def terminalSwirlAmp (P : AnnularBump) (α r : ℝ) : ℝ :=
  P.beta * (r - r ^ (α - 1))

theorem terminalSwirlAmp_def (P : AnnularBump) (α r : ℝ) :
    terminalSwirlAmp P α r = P.beta * (r - r ^ (α - 1)) := rfl

/-- Terminal pure-swirl velocity profile $v_T(x) = W_T(r) e_\theta$ (`\eqref{eq:strong-trace}`). -/
def terminalSwirlVel (P : AnnularBump) (α : ℝ) : Vec3 → Vec3 :=
  pureSwirlVec (terminalSwirlAmp P α)

theorem terminalSwirlVel_def (P : AnnularBump) (α : ℝ) :
    terminalSwirlVel P α = pureSwirlVec (terminalSwirlAmp P α) := rfl

/-- For every fixed $r > 0$, $W(r, t) = W_T(r)$ for all $t$ sufficiently close to $T$, and hence
$W(r, t) \to W_T(r)$ as $t \uparrow T$ (`\eqref{eq:terminal-profile}`). -/
theorem tendsto_swirlAmp_terminalSwirlAmp (P : AnnularBump) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t ↦ swirlAmp P α r t) (𝓝[<] P.T) (𝓝 (terminalSwirlAmp P α r)) := by
  refine tendsto_const_nhds.congr' ?_
  let δ : ℝ := (r / P.b) ^ 2 / 2
  have hδ_pos : 0 < δ := by positivity [P.b_pos]
  filter_upwards [Ioo_mem_nhdsLT (show P.T - δ < P.T by linarith)] with t ht
  have hr_ge : P.b * P.rescaleR t ≤ r := by
    have hsq : (P.b * P.rescaleR t) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow, P.rescaleR_sq ht.2.le]
      have hs_lt : P.T - t < δ := by linarith [ht.1]
      have h1 : P.b ^ 2 * (2 * (P.T - t)) ≤ P.b ^ 2 * (2 * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_lt.le zero_le_two) (sq_nonneg _)
      have h2 : P.b ^ 2 * (2 * δ) = r ^ 2 := by
        dsimp [δ]; field_simp [P.b_pos.ne']
      linarith
    nlinarith [P.b_pos, P.rescaleR_pos ht.2]
  exact (swirlAmp_outer ht.2 hr_ge).symm

/-- Spatial $L^m(D)$ membership of the terminal profile $v_T$ (`lem:velocity-mixed`):
for $0 < \alpha < 1$ and $1 \le m < \infty$,
$v_T \in L^m(D) \iff \alpha > 1 - 2/m$. -/
theorem terminalSwirlVel_memLp_iff (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) :
    MemLp (terminalSwirlVel P α) (ENNReal.ofReal m) cylDomainMeas ↔ α > 1 - 2 / m := by
  have hm_pos : 0 < m := by linarith
  have hcont : ContinuousOn (terminalSwirlAmp P α) (Ioo (0 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_id.sub
      (continuousOn_id.rpow_const fun _ h ↦ Or.inl (ne_of_gt h.1)))
  rw [terminalSwirlVel_def,
    memLp_pureSwirlVec_iff (hcont.aestronglyMeasurable measurableSet_Ioo) hm]
  have hsub_iff : m * (1 - α) < 2 ↔ α > 1 - 2 / m := by
    have h1 : m * (1 - α) < 2 ↔ 1 - α < 2 / m := (lt_div_iff₀' hm_pos).symm
    rw [h1]; constructor <;> intro h <;> linarith
  rw [← hsub_iff]
  constructor
  · intro hint
    let r₀ : ℝ := min (1 / 2) ((1 / 2 : ℝ) ^ (1 / (2 - α)))
    have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    have hr₀_lt_one : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hint_r₀ : IntegrableOn (fun r ↦ r * |terminalSwirlAmp P α r| ^ m) (Ioo 0 r₀) volume :=
      hint.mono_set (Ioo_subset_Ioo_right hr₀_lt_one.le)
    let p : ℝ := 1 - m * (1 - α)
    have hhalf_pos : 0 < P.beta / 2 := div_pos P.beta_pos zero_lt_two
    have hint_pow : IntegrableOn (fun r : ℝ ↦ r ^ p) (Ioo 0 r₀) volume := by
      refine (hint_r₀.const_mul ((P.beta / 2) ^ (-m))).mono'
        ((measurable_id.pow_const p).aestronglyMeasurable)
        (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
      have hr_sub_le : r ^ (2 - α) ≤ 1 / 2 := by
        calc r ^ (2 - α) ≤ r₀ ^ (2 - α) := Real.rpow_le_rpow hr.1.le hr.2.le (by linarith)
          _ ≤ ((1 / 2 : ℝ) ^ (1 / (2 - α))) ^ (2 - α) :=
              Real.rpow_le_rpow hr₀_pos.le (min_le_right _ _) (by linarith)
          _ = 1 / 2 := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
      have hW_ge : (P.beta / 2) * r ^ (α - 1) ≤ |terminalSwirlAmp P α r| := by
        have h1 : P.beta * (r - r ^ (α - 1)) = -(P.beta * r ^ (α - 1) * (1 - r ^ (2 - α))) := by
          have hprod : r ^ (α - 1) * r ^ (2 - α) = r := by
            rw [← Real.rpow_add hr.1, show α - 1 + (2 - α) = 1 by ring, Real.rpow_one]
          calc P.beta * (r - r ^ (α - 1))
              = P.beta * (r ^ (α - 1) * r ^ (2 - α) - r ^ (α - 1)) := by rw [hprod]
            _ = -(P.beta * r ^ (α - 1) * (1 - r ^ (2 - α))) := by ring
        have hpos_term : 0 < P.beta * r ^ (α - 1) :=
          mul_pos P.beta_pos (Real.rpow_pos_of_pos hr.1 (α - 1))
        rw [terminalSwirlAmp_def, h1, abs_neg,
          abs_of_pos (mul_pos hpos_term (by linarith))]
        calc (P.beta / 2) * r ^ (α - 1)
            = P.beta * r ^ (α - 1) * (1 / 2) := by ring
          _ ≤ P.beta * r ^ (α - 1) * (1 - r ^ (2 - α)) :=
              mul_le_mul_of_nonneg_left (by linarith) hpos_term.le
      have hpow := Real.rpow_le_rpow (mul_nonneg hhalf_pos.le (Real.rpow_nonneg hr.1.le _))
        hW_ge hm_pos.le
      rw [Real.mul_rpow hhalf_pos.le (Real.rpow_nonneg hr.1.le _),
        ← Real.rpow_mul hr.1.le] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (Real.rpow_nonneg hhalf_pos.le (-m)) hr.1.le)
      have hlhs : ((P.beta / 2) ^ (-m) * r) * ((P.beta / 2) ^ m * r ^ ((α - 1) * m)) = r ^ p := by
        have hcancel : (P.beta / 2) ^ (-m) * (P.beta / 2) ^ m = 1 := by
          rw [← Real.rpow_add hhalf_pos, neg_add_cancel, Real.rpow_zero]
        calc ((P.beta / 2) ^ (-m) * r) * ((P.beta / 2) ^ m * r ^ ((α - 1) * m))
            = ((P.beta / 2) ^ (-m) * (P.beta / 2) ^ m) * (r ^ ((α - 1) * m) * r) := by ring
          _ = 1 * r ^ p := by
              rw [hcancel, ← Real.rpow_add_one hr.1.ne']
              dsimp [p]; congr 2; ring
          _ = r ^ p := one_mul _
      rw [hlhs] at hmul
      linarith
    have hp_gt := (integrableOn_rpow_Ioo_iff hr₀_pos).mp hint_pow
    dsimp [p] at hp_gt; linarith
  · intro hsub
    let p : ℝ := 1 - m * (1 - α)
    have hp_gt : -1 < p := by dsimp [p]; linarith
    have h2b_pos : 0 < 2 * P.beta := mul_pos zero_lt_two P.beta_pos
    have hint_dom := ((integrableOn_rpow_Ioo_iff zero_lt_one).mpr hp_gt).const_mul
      ((2 * P.beta) ^ m)
    refine hint_dom.mono' ((continuousOn_id.mul (hcont.abs.rpow_const
        fun _ _ ↦ Or.inr hm_pos.le)).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.rpow_nonneg (abs_nonneg _) _))]
    have hr_le_pow : r ≤ r ^ (α - 1) := by
      have h1 : (1 : ℝ) ≤ r ^ (α - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (by linarith)
      linarith [hr.2]
    have hW_le : |terminalSwirlAmp P α r| ≤ 2 * P.beta * r ^ (α - 1) := by
      rw [terminalSwirlAmp_def, abs_mul, abs_of_pos P.beta_pos]
      calc P.beta * |r - r ^ (α - 1)|
          ≤ P.beta * (|r| + |r ^ (α - 1)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) P.beta_pos.le
        _ = P.beta * (r + r ^ (α - 1)) := by
            rw [abs_of_pos hr.1, abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
        _ ≤ P.beta * (r ^ (α - 1) + r ^ (α - 1)) := by gcongr; exact P.beta_pos.le
        _ = 2 * P.beta * r ^ (α - 1) := by ring
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hW_le hm_pos.le
    rw [Real.mul_rpow h2b_pos.le (Real.rpow_nonneg hr.1.le _),
      ← Real.rpow_mul hr.1.le] at hpow
    calc r * |terminalSwirlAmp P α r| ^ m
        ≤ r * ((2 * P.beta) ^ m * r ^ ((α - 1) * m)) := mul_le_mul_of_nonneg_left hpow hr.1.le
      _ = (2 * P.beta) ^ m * (r ^ ((α - 1) * m) * r) := by ring
      _ = (2 * P.beta) ^ m * r ^ p := by
          rw [← Real.rpow_add_one hr.1.ne']; dsimp [p]; congr 2; ring

/-- Strong $L^m(D)$ convergence $v(t) \to v_T$ as $t \uparrow T$ whenever $0 < \alpha < 1$,
$1 \le m < \infty$, and $\alpha > 1 - 2/m$ (`lem:velocity-mixed`). -/
theorem tendsto_eLpNorm_sub_terminalSwirlVel (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) (hαm : α > 1 - 2 / m) :
    Tendsto
      (fun t ↦ (eLpNorm (fun x ↦ swirlVel P α (x, t) - terminalSwirlVel P α x)
        (ENNReal.ofReal m) cylDomainMeas).toReal)
      (𝓝[<] P.T) (𝓝 0) := by
  have hm_pos : 0 < m := by linarith
  have hsub : m * (1 - α) < 2 := by
    have h1 : 1 - α < 2 / m := by linarith
    exact (lt_div_iff₀' hm_pos).mp h1
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_swirlAmp_le_rpow_add_self P hα0
  let K : ℝ := 2 * C₀ + 2 * P.beta
  have hK_pos : 0 < K := by positivity [P.beta_pos]
  let p : ℝ := 1 - m * (1 - α)
  have hp_gt : -1 < p := by dsimp [p]; linarith
  have hint_dom : IntegrableOn (fun r : ℝ ↦ K ^ m * r ^ p) (Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_rpow_Ioo_iff zero_lt_one).mpr hp_gt).const_mul (K ^ m)
  have hW_diff_cont {t : ℝ} (ht : t < P.T) :
      ContinuousOn (fun r ↦ swirlAmp P α r t - terminalSwirlAmp P α r) (Ioo (0 : ℝ) 1) :=
    (continuousOn_swirlAmp_Ioo P α ht).sub (continuousOn_const.mul (continuousOn_id.sub
      (continuousOn_id.rpow_const fun _ h ↦ Or.inl (ne_of_gt h.1))))
  have hdom_ptwise {t : ℝ} (ht : t < P.T) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      r * |swirlAmp P α r t - terminalSwirlAmp P α r| ^ m ≤ K ^ m * r ^ p := by
    have hr_le_pow : r ≤ r ^ (α - 1) := by
      have h1 : (1 : ℝ) ≤ r ^ (α - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (by linarith)
      linarith [hr.2]
    have hW1 : |swirlAmp P α r t| ≤ 2 * C₀ * r ^ (α - 1) := by
      calc |swirlAmp P α r t|
          ≤ C₀ * (r ^ (α - 1) + r) := hC₀ r hr.1 t ht
        _ ≤ C₀ * (r ^ (α - 1) + r ^ (α - 1)) := by gcongr
        _ = 2 * C₀ * r ^ (α - 1) := by ring
    have hW2 : |terminalSwirlAmp P α r| ≤ 2 * P.beta * r ^ (α - 1) := by
      rw [terminalSwirlAmp_def, abs_mul, abs_of_pos P.beta_pos]
      calc P.beta * |r - r ^ (α - 1)|
          ≤ P.beta * (|r| + |r ^ (α - 1)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) P.beta_pos.le
        _ = P.beta * (r + r ^ (α - 1)) := by
            rw [abs_of_pos hr.1, abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
        _ ≤ P.beta * (r ^ (α - 1) + r ^ (α - 1)) := by gcongr; exact P.beta_pos.le
        _ = 2 * P.beta * r ^ (α - 1) := by ring
    have hdiff_le : |swirlAmp P α r t - terminalSwirlAmp P α r| ≤ K * r ^ (α - 1) := by
      calc |swirlAmp P α r t - terminalSwirlAmp P α r|
          ≤ |swirlAmp P α r t| + |terminalSwirlAmp P α r| := abs_sub _ _
        _ ≤ 2 * C₀ * r ^ (α - 1) + 2 * P.beta * r ^ (α - 1) := add_le_add hW1 hW2
        _ = K * r ^ (α - 1) := by dsimp [K]; ring
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hdiff_le hm_pos.le
    rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hr.1.le _), ← Real.rpow_mul hr.1.le] at hpow
    calc r * |swirlAmp P α r t - terminalSwirlAmp P α r| ^ m
        ≤ r * (K ^ m * r ^ ((α - 1) * m)) := mul_le_mul_of_nonneg_left hpow hr.1.le
      _ = K ^ m * (r ^ ((α - 1) * m) * r) := by ring
      _ = K ^ m * r ^ p := by
          rw [← Real.rpow_add_one hr.1.ne']; dsimp [p]; congr 2; ring
  have hint_tendsto :
      Tendsto (fun t ↦ ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t - terminalSwirlAmp P α r| ^ m)
        (𝓝[<] P.T) (𝓝 0) := by
    have hlim0 :
        Tendsto (fun t ↦ ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t - terminalSwirlAmp P α r| ^ m)
          (𝓝[<] P.T) (𝓝 (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun r : ℝ ↦ K ^ m * r ^ p) ?_ ?_ hint_dom ?_
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t < P.T)
        exact (continuousOn_id.mul ((hW_diff_cont ht).abs.rpow_const
          fun _ _ ↦ Or.inr hm_pos.le)).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t < P.T)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.rpow_nonneg (abs_nonneg _) _))]
        exact hdom_ptwise ht hr
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have h1 : Tendsto (fun t ↦ swirlAmp P α r t - terminalSwirlAmp P α r) (𝓝[<] P.T) (𝓝 0) := by
          have hsub_t := (tendsto_swirlAmp_terminalSwirlAmp P α hr.1).sub
            (tendsto_const_nhds (x := terminalSwirlAmp P α r))
          rwa [sub_self] at hsub_t
        have h2 : Tendsto (fun t ↦ |swirlAmp P α r t - terminalSwirlAmp P α r| ^ m)
            (𝓝[<] P.T) (𝓝 0) := by
          have hcont0 : ContinuousAt (fun y : ℝ ↦ |y| ^ m) 0 :=
            (continuous_abs.rpow_const fun _ ↦ Or.inr hm_pos.le).continuousAt
          have hval0 : (|0| : ℝ) ^ m = 0 := by simp [Real.zero_rpow hm_pos.ne']
          have hcomp : Tendsto (fun t ↦ |swirlAmp P α r t - terminalSwirlAmp P α r| ^ m)
              (𝓝[<] P.T) (𝓝 (|0| ^ m)) := hcont0.tendsto.comp h1
          rwa [hval0] at hcomp
        simpa using tendsto_const_nhds.mul h2
    rwa [integral_zero] at hlim0
  have hpow_tendsto :
      Tendsto
        (fun t ↦ (2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1,
          r * |swirlAmp P α r t - terminalSwirlAmp P α r| ^ m) ^ (1 / m))
        (𝓝[<] P.T) (𝓝 0) := by
    have hmul : Tendsto
        (fun t ↦ 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1,
          r * |swirlAmp P α r t - terminalSwirlAmp P α r| ^ m)
        (𝓝[<] P.T) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hint_tendsto
    have hcont0 : ContinuousAt (fun y : ℝ ↦ y ^ (1 / m)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hm_pos.le)).continuousAt
    have hval0 : (0 : ℝ) ^ (1 / m) = 0 := Real.zero_rpow (one_div_ne_zero hm_pos.ne')
    have hcomp : Tendsto
        (fun t ↦ (2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1,
          r * |swirlAmp P α r t - terminalSwirlAmp P α r| ^ m) ^ (1 / m))
        (𝓝[<] P.T) (𝓝 ((0 : ℝ) ^ (1 / m))) := hcont0.tendsto.comp hmul
    rwa [hval0] at hcomp
  refine hpow_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < P.T)
  have hdiff_fn : (fun x ↦ swirlVel P α (x, t) - terminalSwirlVel P α x) =
      pureSwirlVec (fun r ↦ swirlAmp P α r t - terminalSwirlAmp P α r) := by
    ext x i
    simp only [swirlVel_def, terminalSwirlVel_def, pureSwirlVec_def]
    split_ifs <;> simp [sub_smul]
  have hint_t : IntegrableOn (fun r ↦ r * |swirlAmp P α r t - terminalSwirlAmp P α r| ^ m)
      (Ioo (0 : ℝ) 1) volume :=
    hint_dom.mono'
      ((continuousOn_id.mul ((hW_diff_cont ht).abs.rpow_const
        fun _ _ ↦ Or.inr hm_pos.le)).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.rpow_nonneg (abs_nonneg _) _))]
        exact hdom_ptwise ht hr)
  have hnorm_pow := eLpNorm_pureSwirlVec_toReal_rpow
    ((hW_diff_cont ht).aestronglyMeasurable measurableSet_Ioo) hm hint_t
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hnorm_pow
  rw [hdiff_fn, ← hnorm_pow, ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_one_div_cancel hm_pos.ne', Real.rpow_one]

end Papers.arxiv_2608_11553
