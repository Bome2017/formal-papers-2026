module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2601_01447.InteriorVolterra
public import Papers.arxiv_2601_01447.Model
public import Papers.arxiv_2601_01447.TailIDE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Interior Volterra Solution and Global Classical Solution of the Reduced IDE

This module formalizes Section 2, Lemma 2 of Platon Promyslov's *"On the integro-differential
equation arising in the ruin problem for annuity payment models"* (`arXiv:2601.01447`): for
$\gamma > 1$, the Volterra integral equation (12) admits a unique
strictly positive solution $g_*$ on $(0, u_0]$ extending continuously to $[0, u_0]$, and gluing
$g_*$ with $g^*$ at $u_0$ yields the unique strictly positive classical solution $\hat{g}$ of
(5) on $[0, \infty)$ satisfying $u^\gamma \hat{g}(u) \to 1$ as $u \to \infty$ and
$\int_0^\infty \hat{g}(s)\,ds < \infty$.

## Main declarations

* `Papers.arxiv_2601_01447.volterraForcingExt`,
  `Papers.arxiv_2601_01447.volterraKernelExt`,
  `Papers.arxiv_2601_01447.volterraWeightRate`,
  `Papers.arxiv_2601_01447.weightedVolterraOp`,
  `Papers.arxiv_2601_01447.contractingWith_weightedVolterraOp`,
  `Papers.arxiv_2601_01447.interiorSolution`,
  `Papers.arxiv_2601_01447.interiorSolution_pos`,
  `Papers.arxiv_2601_01447.interiorSolution_continuousOn`,
  `Papers.arxiv_2601_01447.interiorSolution_eq_volterra`,
  `Papers.arxiv_2601_01447.interiorSolution_unique`.
* `Papers.arxiv_2601_01447.globalReducedSolution`,
  `Papers.arxiv_2601_01447.globalReducedSolution_pos`,
  `Papers.arxiv_2601_01447.globalReducedSolution_continuousOn`,
  `Papers.arxiv_2601_01447.globalReducedSolution_satisfiesReducedIDE`,
  `Papers.arxiv_2601_01447.globalReducedSolution_continuousOn_deriv`,
  `Papers.arxiv_2601_01447.globalReducedSolution_unique`,
  `Papers.arxiv_2601_01447.globalReducedSolution_integrableOn_Ioi`,
  `Papers.arxiv_2601_01447.integral_globalReducedSolution_pos`,
  `Papers.arxiv_2601_01447.globalReducedSolution_standard_witness`.

## Source correspondence

* Section 2, Lemma 2 (lines 244–328) and eqs. (10)–(12):
  all definitions and theorems in this module.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory BoundedContinuousFunction
open scoped Topology NNReal

namespace Papers.arxiv_2601_01447

/-! ### 1. Boundary Extensions and Weighted Volterra Contraction on $[0, u_0]$ -/

/-- Continuous extension of the Volterra forcing function $f(u)$ to $[0, u_0]$ with
$f(0) := H(0) / \alpha$. -/
def volterraForcingExt (p : AnnuityParams) (ν : Measure ℝ) (u₀ u : ℝ) : ℝ :=
  if u = 0 then interiorSourceH p ν u₀ 0 / p.alpha else volterraForcing p ν u₀ u

theorem volterraForcingExt_def (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ) :
    volterraForcingExt p ν u₀ = fun u ↦
      if u = 0 then interiorSourceH p ν u₀ 0 / p.alpha else volterraForcing p ν u₀ u :=
  rfl

@[simp]
theorem volterraForcingExt_zero (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ) :
    volterraForcingExt p ν u₀ 0 = interiorSourceH p ν u₀ 0 / p.alpha :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem volterraForcingExt_of_ne_zero (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ)
    {u : ℝ} (hu : u ≠ 0) :
    volterraForcingExt p ν u₀ u = volterraForcing p ν u₀ u :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hu

/-- Extension of the Volterra kernel $K(u, y)$ to $u = 0$ via
$K(0, y) := \frac{\mu}{\alpha} \bar{F}(y-)$. -/
def volterraKernelExt (p : AnnuityParams) (ν : Measure ℝ) (u y : ℝ) : ℝ :=
  if u = 0 then p.mu * tailCdfLeft ν y / p.alpha else volterraKernel p ν u y

theorem volterraKernelExt_def (p : AnnuityParams) (ν : Measure ℝ) :
    volterraKernelExt p ν = fun u y ↦
      if u = 0 then p.mu * tailCdfLeft ν y / p.alpha else volterraKernel p ν u y :=
  rfl

@[simp]
theorem volterraKernelExt_zero (p : AnnuityParams) (ν : Measure ℝ) (y : ℝ) :
    volterraKernelExt p ν 0 y = p.mu * tailCdfLeft ν y / p.alpha :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem volterraKernelExt_of_ne_zero (p : AnnuityParams) (ν : Measure ℝ) {u : ℝ} (hu : u ≠ 0)
    (y : ℝ) :
    volterraKernelExt p ν u y = volterraKernel p ν u y :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hu

theorem u₀_pos_of_gt {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) : 0 < u₀ :=
  (mul_pos hp.mu_pos hν.expectation_pos).trans hu₀

private lemma volterraForcingExt_continuousOn {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContinuousOn (volterraForcingExt p ν u₀) (Icc 0 u₀) := by
  let fExt : ℝ → ℝ := fun u ↦
    if u = 0 then interiorSourceH p ν u₀ 0 / p.alpha else volterraForcing p ν u₀ u
  have hf_cont : ContinuousOn fExt (Icc 0 u₀) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · dsimp only [fExt]
      rw [ContinuousWithinAt, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_volterraForcing_nhdsGT_zero hp hν hγ hu₀) ε hε
      refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simpa using hε
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_pos.ne']
        exact hδ hy_pos hdist
    · have hcont_within : ContinuousWithinAt (volterraForcing p ν u₀) (Icc 0 u₀) x :=
        (volterraForcing_continuousOn hp hν hγ hu₀ x hx_pos).mono_of_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos))
      have hev : fExt =ᶠ[𝓝[Icc 0 u₀] x] volterraForcing p ν u₀ := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos)] with y hy
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hy.ne'
      have hat : fExt x = volterraForcing p ν u₀ x :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hx_pos.ne'
      exact hcont_within.congr_of_eventuallyEq hev hat
  exact hf_cont

private lemma volterraKernelExt_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} {u y : ℝ} (hu : 0 ≤ u) (huy : u ≤ y) :
    0 ≤ volterraKernelExt p ν u y := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [volterraKernelExt_zero]
    exact div_nonneg (mul_nonneg hp.mu_pos.le (tailCdfLeft_nonneg ν y)) hp.alpha_pos.le
  · rw [volterraKernelExt_of_ne_zero p ν hu_pos.ne']
    exact volterraKernel_nonneg hp hu_pos huy

private lemma volterraKernelExt_le_bound {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ u y : ℝ}
    (hu₀_pos : 0 < u₀) (hu : 0 ≤ u) (huy : u ≤ y) (hyu₀ : y ≤ u₀) :
    volterraKernelExt p ν u y ≤ volterraKernelBound p u₀ := by
  have := hν.isProbabilityMeasure
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [volterraKernelExt_zero, volterraKernelBound_def]
    let δ := volterraDelta p u₀
    have hδ_pos : 0 < δ := volterraDelta_pos hp hγ hu₀_pos
    have h1 : tailCdfLeft ν y / p.alpha ≤ 2 / p.alpha := by
      have hle1 : tailCdfLeft ν y ≤ 1 := tailCdfLeft_le_one ν y
      exact div_le_div_of_nonneg_right (hle1.trans one_le_two) hp.alpha_pos.le
    have h2 : 0 ≤ (u₀ ^ (p.gamma - 2) + δ ^ (p.gamma - 2)) * Real.exp (p.alpha / δ) * u₀ /
        (δ ^ p.gamma * Real.exp (p.alpha / u₀)) := by
      positivity [hp.alpha_pos]
    calc p.mu * tailCdfLeft ν y / p.alpha
        = p.mu * (tailCdfLeft ν y / p.alpha) := by ring
      _ ≤ p.mu * (2 / p.alpha +
            (u₀ ^ (p.gamma - 2) + δ ^ (p.gamma - 2)) * Real.exp (p.alpha / δ) * u₀ /
              (δ ^ p.gamma * Real.exp (p.alpha / u₀))) :=
          mul_le_mul_of_nonneg_left (by linarith) hp.mu_pos.le
  · rw [volterraKernelExt_of_ne_zero p ν hu_pos.ne']
    exact volterraKernel_le_bound hp hν hγ hu_pos huy hyu₀

private lemma measurable_volterraKernelExt_right (p : AnnuityParams) {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) (u : ℝ) :
    Measurable (fun y ↦ volterraKernelExt p ν u y) := by
  have := hν.isProbabilityMeasure
  by_cases hu : u = 0
  · subst hu
    simp only [volterraKernelExt_zero]
    exact ((measurable_tailCdfLeft ν).const_mul p.mu).div_const p.alpha
  · simp only [volterraKernelExt_of_ne_zero p ν hu, volterraKernel_def]
    refine Measurable.const_mul ?_ _
    let φ : ℝ → ℝ := fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t)
    have hjoint : StronglyMeasurable (fun q : ℝ × ℝ ↦
        (Ioc u q.1).indicator (fun t ↦ φ t * tailCdf ν (q.1 - t)) q.2) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦ φ q.2 * tailCdf ν (q.1 - q.2)) :=
        (((measurable_snd.pow_const _).mul
          (Real.continuous_exp.measurable.comp (measurable_const.div measurable_snd))).mul
          ((measurable_tailCdf ν).comp (measurable_fst.sub measurable_snd)))
      have hset : MeasurableSet {q : ℝ × ℝ | u < q.2 ∧ q.2 ≤ q.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)
      have heq : (fun q : ℝ × ℝ ↦
          (Ioc u q.1).indicator (fun t ↦ φ t * tailCdf ν (q.1 - t)) q.2) =
          {q : ℝ × ℝ | u < q.2 ∧ q.2 ≤ q.1}.indicator
            (fun q : ℝ × ℝ ↦ φ q.2 * tailCdf ν (q.1 - q.2)) := by
        ext ⟨y, t⟩
        simp [Set.indicator, mem_Ioc]
      rw [heq]
      exact (hm.indicator hset).stronglyMeasurable
    have hjoint_neg : StronglyMeasurable (fun q : ℝ × ℝ ↦
        (Ioc q.1 u).indicator (fun t ↦ φ t * tailCdf ν (q.1 - t)) q.2) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦ φ q.2 * tailCdf ν (q.1 - q.2)) :=
        (((measurable_snd.pow_const _).mul
          (Real.continuous_exp.measurable.comp (measurable_const.div measurable_snd))).mul
          ((measurable_tailCdf ν).comp (measurable_fst.sub measurable_snd)))
      have hset : MeasurableSet {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ u} :=
        (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
      have heq : (fun q : ℝ × ℝ ↦
          (Ioc q.1 u).indicator (fun t ↦ φ t * tailCdf ν (q.1 - t)) q.2) =
          {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ u}.indicator
            (fun q : ℝ × ℝ ↦ φ q.2 * tailCdf ν (q.1 - q.2)) := by
        ext ⟨y, t⟩
        simp [Set.indicator, mem_Ioc]
      rw [heq]
      exact (hm.indicator hset).stronglyMeasurable
    have hm1 : Measurable (fun y ↦
        ∫ t, (Ioc u y).indicator (fun t ↦ φ t * tailCdf ν (y - t)) t) :=
      hjoint.integral_prod_right'.measurable
    have hm2 : Measurable (fun y ↦
        -(∫ t, (Ioc y u).indicator (fun t ↦ φ t * tailCdf ν (y - t)) t)) :=
      hjoint_neg.integral_prod_right'.measurable.neg
    have hint_eq : (fun y ↦ ∫ t in u..y, φ t * tailCdf ν (y - t)) =
        fun y ↦ if u ≤ y then
          ∫ t, (Ioc u y).indicator (fun t ↦ φ t * tailCdf ν (y - t)) t
        else
          -(∫ t, (Ioc y u).indicator (fun t ↦ φ t * tailCdf ν (y - t)) t) := by
      ext y
      split_ifs with huy
      · rw [intervalIntegral.integral_of_le huy, integral_indicator measurableSet_Ioc]
      · rw [intervalIntegral.integral_symm,
          intervalIntegral.integral_of_le (lt_of_not_ge huy).le,
          integral_indicator measurableSet_Ioc]
    rw [hint_eq]
    exact Measurable.ite measurableSet_Ici hm1 hm2

/-- Exponential weighting rate $L := C_K + 1 > C_K$ turning the Volterra operator on
$C_b([0, u_0])$ into a strict contraction. -/
def volterraWeightRate (p : AnnuityParams) (u₀ : ℝ) : ℝ :=
  volterraKernelBound p u₀ + 1

theorem volterraWeightRate_def (p : AnnuityParams) (u₀ : ℝ) :
    volterraWeightRate p u₀ = volterraKernelBound p u₀ + 1 :=
  rfl

theorem volterraWeightRate_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    (hγ : 0 < p.gamma) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    0 < volterraWeightRate p u₀ := by
  rw [volterraWeightRate_def]
  linarith [volterraKernelBound_pos hp hγ hu₀]

private lemma integrableOn_volterra_piece {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ a u : ℝ}
    (hu₀_pos : 0 < u₀) (hau₀ : a ≤ u₀) (hu : u ∈ Icc 0 u₀)
    (h : Icc a u₀ →ᵇ ℝ) :
    IntegrableOn (fun y ↦ Real.exp (volterraWeightRate p u₀ * (u - y)) *
      volterraKernelExt p ν u y * h ⟨max a (min y u₀),
        ⟨le_max_left _ _, max_le hau₀ (min_le_right _ _)⟩⟩)
      (Ioc u u₀) volume := by
  let L := volterraWeightRate p u₀
  let C_K := volterraKernelBound p u₀
  have hL_pos : 0 < L := volterraWeightRate_pos hp hγ hu₀_pos
  have hCK_pos : 0 < C_K := volterraKernelBound_pos hp hγ hu₀_pos
  let proj : ℝ → Icc a u₀ := fun y ↦
    ⟨max a (min y u₀), ⟨le_max_left _ _, max_le hau₀ (min_le_right _ _)⟩⟩
  have hproj_meas : Measurable proj :=
    ((measurable_const.max (measurable_id.min measurable_const)).subtype_mk)
  have hmeas : AEStronglyMeasurable
      (fun y ↦ Real.exp (L * (u - y)) * volterraKernelExt p ν u y * h (proj y))
      (volume.restrict (Ioc u u₀)) :=
    (((Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_const.sub measurable_id))).mul
      (measurable_volterraKernelExt_right p hν u)).mul
      (h.continuous.measurable.comp hproj_meas)).aestronglyMeasurable
  have hfin : volume (Ioc u u₀) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin hmeas (Real.exp (L * u₀) * C_K * ‖h‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y (hy : u < y ∧ y ≤ u₀)
  have hK_nn : 0 ≤ volterraKernelExt p ν u y := volterraKernelExt_nonneg hp hu.1 hy.1.le
  have hK_le : volterraKernelExt p ν u y ≤ C_K :=
    volterraKernelExt_le_bound hp hν hγ hu₀_pos hu.1 hy.1.le hy.2
  have hexp_le : Real.exp (L * (u - y)) ≤ Real.exp (L * u₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hu.2, hy.1]) hL_pos.le)
  have hh_le : |h (proj y)| ≤ ‖h‖ := by
    simpa [Real.norm_eq_abs] using h.norm_coe_le_norm (proj y)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hK_nn]
  calc Real.exp (L * (u - y)) * volterraKernelExt p ν u y * |h (proj y)|
      ≤ (Real.exp (L * u₀) * C_K) * ‖h‖ :=
        mul_le_mul (mul_le_mul hexp_le hK_le hK_nn (Real.exp_pos _).le) hh_le (abs_nonneg _)
          (mul_nonneg (Real.exp_pos _).le hCK_pos.le)
    _ = Real.exp (L * u₀) * C_K * ‖h‖ := by ring

private lemma continuous_weightedVolterra_Icc {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ a : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (ha : 0 ≤ a) (hau₀ : a ≤ u₀) (h : Icc a u₀ →ᵇ ℝ) :
    Continuous (fun u : Icc a u₀ ↦
      Real.exp (volterraWeightRate p u₀ * u.1) * volterraForcingExt p ν u₀ u.1 +
        ∫ y in Ioc u.1 u₀, Real.exp (volterraWeightRate p u₀ * (u.1 - y)) *
          volterraKernelExt p ν u.1 y * h ⟨max a (min y u₀),
            ⟨le_max_left _ _, max_le hau₀ (min_le_right _ _)⟩⟩) := by
  have := hν.isProbabilityMeasure
  have hu₀_pos : 0 < u₀ := u₀_pos_of_gt hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  let L := volterraWeightRate p u₀
  let C_K := volterraKernelBound p u₀
  have hL_pos : 0 < L := volterraWeightRate_pos hp hγ0 hu₀_pos
  have hCK_pos : 0 < C_K := volterraKernelBound_pos hp hγ0 hu₀_pos
  let proj : ℝ → Icc a u₀ := fun y ↦
    ⟨max a (min y u₀), ⟨le_max_left _ _, max_le hau₀ (min_le_right _ _)⟩⟩
  have hproj_meas : Measurable proj :=
    ((measurable_const.max (measurable_id.min measurable_const)).subtype_mk)
  have hterm1 : Continuous (fun u : Icc a u₀ ↦
      Real.exp (L * u.1) * volterraForcingExt p ν u₀ u.1) := by
    have he : Continuous (fun u : Icc a u₀ ↦ Real.exp (L * u.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
    have hf : Continuous (fun u : Icc a u₀ ↦ volterraForcingExt p ν u₀ u.1) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((volterraForcingExt_continuousOn hp hν hγ hu₀).mono (Icc_subset_Icc_left ha))
    exact he.mul hf
  have hterm2 : Continuous (fun u : Icc a u₀ ↦
      ∫ y in Ioc u.1 u₀, Real.exp (L * (u.1 - y)) *
        volterraKernelExt p ν u.1 y * h (proj y)) := by
    rw [continuous_iff_seqContinuous]
    intro un u_lim hun
    let G : ℕ → ℝ → ℝ := fun n y ↦
      (Ioc (un n).1 u₀).indicator (fun y ↦
        Real.exp (L * ((un n).1 - y)) * volterraKernelExt p ν (un n).1 y * h (proj y)) y
    let G₀ : ℝ → ℝ :=
      (Ioc u_lim.1 u₀).indicator (fun y ↦
        Real.exp (L * (u_lim.1 - y)) * volterraKernelExt p ν u_lim.1 y * h (proj y))
    have hu_tend : Tendsto (fun n ↦ (un n).1) atTop (𝓝 u_lim.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hun
    have heq_n : ∀ n, (∫ y in Ioc (un n).1 u₀, Real.exp (L * ((un n).1 - y)) *
        volterraKernelExt p ν (un n).1 y * h (proj y)) = ∫ y in Ioc a u₀, G n y := by
      intro n
      have hsub : Ioc (un n).1 u₀ ⊆ Ioc a u₀ := Ioc_subset_Ioc_left (un n).2.1
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hmem : y ∈ Ioc (un n).1 u₀
      · simp [G, hmem, hsub hmem]
      · by_cases hmem2 : y ∈ Ioc a u₀ <;> simp [G, hmem, hmem2]
    have heq_0 : (∫ y in Ioc u_lim.1 u₀, Real.exp (L * (u_lim.1 - y)) *
        volterraKernelExt p ν u_lim.1 y * h (proj y)) = ∫ y in Ioc a u₀, G₀ y := by
      have hsub : Ioc u_lim.1 u₀ ⊆ Ioc a u₀ := Ioc_subset_Ioc_left u_lim.2.1
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hmem : y ∈ Ioc u_lim.1 u₀
      · simp [G₀, hmem, hsub hmem]
      · by_cases hmem2 : y ∈ Ioc a u₀ <;> simp [G₀, hmem, hmem2]
    let B : ℝ := Real.exp (L * u₀) * C_K * ‖h‖
    have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (Real.exp_pos _).le hCK_pos.le) (norm_nonneg h)
    have hB_int : IntegrableOn (fun _ : ℝ ↦ B) (Ioc a u₀) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    have hlim_int : Tendsto (fun n ↦ ∫ y in Ioc a u₀, G n y) atTop (𝓝 (∫ y in Ioc a u₀, G₀ y)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_ hB_int ?_
      · refine .of_forall fun n ↦ ?_
        have hm : AEStronglyMeasurable
            (fun y ↦ Real.exp (L * ((un n).1 - y)) * volterraKernelExt p ν (un n).1 y * h (proj y))
            (volume.restrict (Ioc a u₀)) :=
          (((Real.continuous_exp.measurable.comp (measurable_const.mul
            (measurable_const.sub measurable_id))).mul
            (measurable_volterraKernelExt_right p hν (un n).1)).mul
            (h.continuous.measurable.comp hproj_meas)).aestronglyMeasurable
        exact hm.indicator measurableSet_Ioc
      · refine .of_forall fun n ↦
          (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun y hy ↦ ?_)
        dsimp only [G]
        by_cases hmem : y ∈ Ioc (un n).1 u₀
        · have hun_nn : 0 ≤ (un n).1 := ha.trans (un n).2.1
          rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (volterraKernelExt_nonneg hp hun_nn hmem.1.le)]
          have hexp_le : Real.exp (L * ((un n).1 - y)) ≤ Real.exp (L * u₀) :=
            Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (by linarith [(un n).2.2, hmem.1]) hL_pos.le)
          have hK_le := volterraKernelExt_le_bound hp hν hγ0 hu₀_pos hun_nn hmem.1.le hmem.2
          have hh_le : |h (proj y)| ≤ ‖h‖ := by
            simpa [Real.norm_eq_abs] using h.norm_coe_le_norm (proj y)
          exact mul_le_mul (mul_le_mul hexp_le hK_le
            (volterraKernelExt_nonneg hp hun_nn hmem.1.le) (Real.exp_pos _).le)
            hh_le (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hCK_pos.le)
        · rw [indicator_of_notMem hmem, norm_zero]
          exact hB_nn
      · have h_ae_ne : ∀ᵐ y ∂(volume.restrict (Ioc a u₀)), y ≠ u_lim.1 :=
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton u_lim.1))
        filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ae_ne] with y hy hne
        rcases lt_or_gt_of_ne hne with hy_lt | hu_lt
        · have hnot0 : y ∉ Ioc u_lim.1 u₀ := fun hm ↦ hy_lt.not_ge hm.1.le
          have hev_not : ∀ᶠ n in atTop, y ∉ Ioc (un n).1 u₀ :=
            (hu_tend.eventually (Ioi_mem_nhds hy_lt)).mono fun n hn hm ↦ hn.not_ge hm.1.le
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev_not] with n hn
          simp [G, G₀, hnot0, hn]
        · have hmem0 : y ∈ Ioc u_lim.1 u₀ := ⟨hu_lt, hy.2⟩
          have hev_mem : ∀ᶠ n in atTop, y ∈ Ioc (un n).1 u₀ :=
            (hu_tend.eventually (Iio_mem_nhds hu_lt)).mono fun n hn ↦ ⟨hn, hy.2⟩
          have hexp_lim : Tendsto (fun n ↦ Real.exp (L * ((un n).1 - y))) atTop
              (𝓝 (Real.exp (L * (u_lim.1 - y)))) :=
            Real.continuous_exp.continuousAt.tendsto.comp
              (tendsto_const_nhds.mul (hu_tend.sub tendsto_const_nhds))
          have hK_lim : Tendsto (fun n ↦ volterraKernelExt p ν (un n).1 y) atTop
              (𝓝 (volterraKernelExt p ν u_lim.1 y)) := by
            rcases eq_or_lt_of_le (ha.trans u_lim.2.1) with hu0 | hu_pos
            · rw [← hu0, volterraKernelExt_zero]
              rw [Metric.tendsto_atTop]
              intro ε hε
              obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
                (tendsto_volterraKernel_nhdsGT_zero hp hν hγ0 (ha.trans_lt hy.1))
                ε hε
              obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tend δ hδ_pos
              refine ⟨N, fun n hn ↦ ?_⟩
              have hd := hN n hn
              have hun_nn : 0 ≤ (un n).1 := ha.trans (un n).2.1
              rw [← hu0, Real.dist_eq, sub_zero, abs_of_nonneg hun_nn] at hd
              rcases eq_or_lt_of_le hun_nn with hun0 | hun_pos
              · rw [← hun0, volterraKernelExt_zero, dist_self]
                exact hε
              · rw [volterraKernelExt_of_ne_zero p ν hun_pos.ne']
                exact hδ hun_pos (by simpa [Real.dist_eq, abs_of_pos hun_pos] using hd)
            · set S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ u₀}
              have hq0 : (u_lim.1, y) ∈ S := ⟨hu_pos, hu_lt.le, hy.2⟩
              have hev_pos : ∀ᶠ n in atTop, 0 < (un n).1 ∧ (un n).1 < y :=
                (hu_tend.eventually (Ioi_mem_nhds hu_pos)).and
                  (hu_tend.eventually (Iio_mem_nhds hu_lt))
              have hlim_pair : Tendsto (fun n ↦ ((un n).1, y)) atTop (𝓝 (u_lim.1, y)) :=
                hu_tend.prodMk_nhds tendsto_const_nhds
              have hcont_at : ContinuousWithinAt
                  (fun q : ℝ × ℝ ↦ volterraKernel p ν q.1 q.2) S (u_lim.1, y) :=
                volterraKernel_continuousOn p hν u₀ (u_lim.1, y) hq0
              have hev_memS : ∀ᶠ n in atTop, ((un n).1, y) ∈ S :=
                hev_pos.mono fun n ⟨h1, h2⟩ ↦ ⟨h1, h2.le, hy.2⟩
              have hlim_K := (hcont_at.tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_pair hev_memS))
              rw [volterraKernelExt_of_ne_zero p ν hu_pos.ne']
              refine hlim_K.congr' ?_
              filter_upwards [hev_pos] with n ⟨h1, _⟩
              exact (volterraKernelExt_of_ne_zero p ν h1.ne' y).symm
          have hprod_lim : Tendsto (fun n ↦
              Real.exp (L * ((un n).1 - y)) * volterraKernelExt p ν (un n).1 y * h (proj y))
              atTop (𝓝 (Real.exp (L * (u_lim.1 - y)) * volterraKernelExt p ν u_lim.1 y *
                h (proj y))) :=
            (hexp_lim.mul hK_lim).mul tendsto_const_nhds
          rw [show G₀ y = Real.exp (L * (u_lim.1 - y)) * volterraKernelExt p ν u_lim.1 y *
              h (proj y) from indicator_of_mem hmem0 _]
          refine hprod_lim.congr' ?_
          filter_upwards [hev_mem] with n hn
          simp [G, hn]
    dsimp only [Function.comp_def]
    simp only [heq_n, heq_0]
    exact hlim_int
  exact hterm1.add hterm2

theorem continuous_weightedVolterra_raw {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (h : Icc (0 : ℝ) u₀ →ᵇ ℝ) :
    Continuous (fun u : Icc (0 : ℝ) u₀ ↦
      Real.exp (volterraWeightRate p u₀ * u.1) * volterraForcingExt p ν u₀ u.1 +
        ∫ y in Ioc u.1 u₀, Real.exp (volterraWeightRate p u₀ * (u.1 - y)) *
          volterraKernelExt p ν u.1 y * h ⟨max 0 (min y u₀),
            ⟨le_max_left _ _, max_le (u₀_pos_of_gt hp hν hu₀).le (min_le_right _ _)⟩⟩) :=
  continuous_weightedVolterra_Icc hp hν hγ hu₀ le_rfl (u₀_pos_of_gt hp hν hu₀).le h

/-- Exponentially weighted Volterra operator on $C_b([0, u_0])$. -/
def weightedVolterraOp (p : AnnuityParams) (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (h : Icc (0 : ℝ) u₀ →ᵇ ℝ) :
    Icc (0 : ℝ) u₀ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun u : Icc (0 : ℝ) u₀ ↦
      Real.exp (volterraWeightRate p u₀ * u.1) * volterraForcingExt p ν u₀ u.1 +
        ∫ y in Ioc u.1 u₀, Real.exp (volterraWeightRate p u₀ * (u.1 - y)) *
          volterraKernelExt p ν u.1 y * h ⟨max 0 (min y u₀),
            ⟨le_max_left _ _, max_le (u₀_pos_of_gt hp hν hu₀).le (min_le_right _ _)⟩⟩,
      continuous_weightedVolterra_raw hp hν hγ hu₀ h⟩

theorem weightedVolterraOp_apply (p : AnnuityParams) (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (h : Icc (0 : ℝ) u₀ →ᵇ ℝ) (u : Icc (0 : ℝ) u₀) :
    weightedVolterraOp p hp hν hγ hu₀ h u =
      Real.exp (volterraWeightRate p u₀ * u.1) * volterraForcingExt p ν u₀ u.1 +
        ∫ y in Ioc u.1 u₀, Real.exp (volterraWeightRate p u₀ * (u.1 - y)) *
          volterraKernelExt p ν u.1 y * h ⟨max 0 (min y u₀),
            ⟨le_max_left _ _, max_le (u₀_pos_of_gt hp hν hu₀).le (min_le_right _ _)⟩⟩ :=
  rfl

/-- Contraction constant $\theta_V := C_K / (C_K + 1) \in [0, 1)$ for `weightedVolterraOp`. -/
def volterraContractionConst (p : AnnuityParams) (hp : IsValidAnnuityParams p)
    (hγ : 0 < p.gamma) {u₀ : ℝ} (hu₀ : 0 < u₀) : ℝ≥0 :=
  ⟨volterraKernelBound p u₀ / volterraWeightRate p u₀,
    div_nonneg (volterraKernelBound_pos hp hγ hu₀).le (volterraWeightRate_pos hp hγ hu₀).le⟩

theorem volterraContractionConst_lt_one {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    (hγ : 0 < p.gamma) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    volterraContractionConst p hp hγ hu₀ < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  change volterraKernelBound p u₀ / volterraWeightRate p u₀ < 1
  rw [div_lt_one (volterraWeightRate_pos hp hγ hu₀), volterraWeightRate_def]
  linarith

private lemma contraction_bound_weightedVolterra_Icc {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 0 < p.gamma) {u₀ a : ℝ} (hu₀_pos : 0 < u₀) (ha : 0 ≤ a) (hau₀ : a ≤ u₀)
    (h₁ h₂ : Icc a u₀ →ᵇ ℝ) (u : Icc a u₀) :
    dist
      (Real.exp (volterraWeightRate p u₀ * u.1) * volterraForcingExt p ν u₀ u.1 +
        ∫ y in Ioc u.1 u₀, Real.exp (volterraWeightRate p u₀ * (u.1 - y)) *
          volterraKernelExt p ν u.1 y * h₁ ⟨max a (min y u₀),
            ⟨le_max_left _ _, max_le hau₀ (min_le_right _ _)⟩⟩)
      (Real.exp (volterraWeightRate p u₀ * u.1) * volterraForcingExt p ν u₀ u.1 +
        ∫ y in Ioc u.1 u₀, Real.exp (volterraWeightRate p u₀ * (u.1 - y)) *
          volterraKernelExt p ν u.1 y * h₂ ⟨max a (min y u₀),
            ⟨le_max_left _ _, max_le hau₀ (min_le_right _ _)⟩⟩) ≤
      (volterraContractionConst p hp hγ hu₀_pos : ℝ) * dist h₁ h₂ := by
  let L := volterraWeightRate p u₀
  let C_K := volterraKernelBound p u₀
  have hL_pos : 0 < L := volterraWeightRate_pos hp hγ hu₀_pos
  have hCK_pos : 0 < C_K := volterraKernelBound_pos hp hγ hu₀_pos
  let proj : ℝ → Icc a u₀ := fun y ↦
    ⟨max a (min y u₀), ⟨le_max_left _ _, max_le hau₀ (min_le_right _ _)⟩⟩
  have hu_mem : u.1 ∈ Icc 0 u₀ := ⟨ha.trans u.2.1, u.2.2⟩
  rw [Real.dist_eq, add_sub_add_left_eq_sub,
    ← integral_sub (integrableOn_volterra_piece hp hν hγ hu₀_pos hau₀ hu_mem h₁)
      (integrableOn_volterra_piece hp hν hγ hu₀_pos hau₀ hu_mem h₂)]
  have hint_norm : ‖∫ y in Ioc u.1 u₀,
      (Real.exp (L * (u.1 - y)) * volterraKernelExt p ν u.1 y * h₁ (proj y) -
       Real.exp (L * (u.1 - y)) * volterraKernelExt p ν u.1 y * h₂ (proj y))‖ ≤
      ∫ y in Ioc u.1 u₀,
        (C_K * dist h₁ h₂) * Real.exp (L * (u.1 - y)) := by
    have hdom : IntegrableOn (fun y ↦ (C_K * dist h₁ h₂) * Real.exp (L * (u.1 - y)))
        (Ioc u.1 u₀) volume := by
      have hc : Continuous (fun y : ℝ ↦ (C_K * dist h₁ h₂) * Real.exp (L * (u.1 - y))) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))
      exact hc.integrableOn_Ioc
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y (hy : u.1 < y ∧ y ≤ u₀)
    have hK_nn : 0 ≤ volterraKernelExt p ν u.1 y := volterraKernelExt_nonneg hp hu_mem.1 hy.1.le
    have hK_le : volterraKernelExt p ν u.1 y ≤ C_K :=
      volterraKernelExt_le_bound hp hν hγ hu₀_pos hu_mem.1 hy.1.le hy.2
    have hdiff_le : |h₁ (proj y) - h₂ (proj y)| ≤ dist h₁ h₂ := by
      rw [← Real.dist_eq]
      exact dist_coe_le_dist (proj y)
    have hfac : Real.exp (L * (u.1 - y)) * volterraKernelExt p ν u.1 y * h₁ (proj y) -
        Real.exp (L * (u.1 - y)) * volterraKernelExt p ν u.1 y * h₂ (proj y) =
        (volterraKernelExt p ν u.1 y * (h₁ (proj y) - h₂ (proj y))) *
          Real.exp (L * (u.1 - y)) := by ring
    rw [hfac, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK_nn,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hK_le hdiff_le (abs_nonneg _) hCK_pos.le)
      (Real.exp_pos _).le
  have hint_eval : ∫ y in Ioc u.1 u₀, Real.exp (L * (u.1 - y)) =
      (1 - Real.exp (L * (u.1 - u₀))) / L := by
    rw [← intervalIntegral.integral_of_le u.2.2]
    have hderiv : ∀ y ∈ uIcc u.1 u₀,
        HasDerivAt (fun x ↦ -Real.exp (L * (u.1 - x)) / L) (Real.exp (L * (u.1 - y))) y := by
      intro y _
      have hd1 : HasDerivAt (fun x ↦ L * (u.1 - x)) (-L) y := by
        simpa using ((hasDerivAt_id y).const_sub u.1).const_mul L
      have hd2 : HasDerivAt (fun x ↦ Real.exp (L * (u.1 - x)))
          (Real.exp (L * (u.1 - y)) * (-L)) y :=
        (Real.hasDerivAt_exp _).comp y hd1
      refine (hd2.neg.div_const L).congr_deriv ?_
      field_simp [hL_pos.ne']
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable u.1 u₀)
    rw [hint_eq, sub_self, mul_zero, Real.exp_zero]
    field_simp [hL_pos.ne']
    ring
  rw [← Real.norm_eq_abs]
  calc ‖∫ y in Ioc u.1 u₀,
        (Real.exp (L * (u.1 - y)) * volterraKernelExt p ν u.1 y * h₁ (proj y) -
         Real.exp (L * (u.1 - y)) * volterraKernelExt p ν u.1 y * h₂ (proj y))‖
      ≤ ∫ y in Ioc u.1 u₀, (C_K * dist h₁ h₂) * Real.exp (L * (u.1 - y)) := hint_norm
    _ = (C_K * dist h₁ h₂) * ∫ y in Ioc u.1 u₀, Real.exp (L * (u.1 - y)) :=
        integral_const_mul _ _
    _ = (C_K * dist h₁ h₂) * ((1 - Real.exp (L * (u.1 - u₀))) / L) := by rw [hint_eval]
    _ ≤ (C_K * dist h₁ h₂) * (1 / L) := by
        have hpos_exp : 0 ≤ Real.exp (L * (u.1 - u₀)) := (Real.exp_pos _).le
        have hnum_le : 1 - Real.exp (L * (u.1 - u₀)) ≤ 1 := by linarith
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hL_pos.le)
          (mul_nonneg hCK_pos.le dist_nonneg)
    _ = (volterraContractionConst p hp hγ hu₀_pos : ℝ) * dist h₁ h₂ := by
        change (C_K * dist h₁ h₂) * (1 / L) = (C_K / L) * dist h₁ h₂
        ring

theorem contractingWith_weightedVolterraOp (p : AnnuityParams) (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContractingWith (volterraContractionConst p hp (zero_lt_one.trans hγ)
      (u₀_pos_of_gt hp hν hu₀)) (weightedVolterraOp p hp hν hγ hu₀) := by
  have hu₀_pos : 0 < u₀ := u₀_pos_of_gt hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  refine ⟨volterraContractionConst_lt_one hp hγ0 hu₀_pos, fun h₁ h₂ ↦ ?_⟩
  rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
  intro u
  exact contraction_bound_weightedVolterra_Icc hp hν hγ0 hu₀_pos le_rfl hu₀_pos.le h₁ h₂ u

/-- Unique fixed point of `weightedVolterraOp` in $C_b([0, u_0])$. -/
def volterraFixedPoint (p : AnnuityParams) (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Icc (0 : ℝ) u₀ →ᵇ ℝ :=
  (contractingWith_weightedVolterraOp p hp hν hγ hu₀).fixedPoint
    (weightedVolterraOp p hp hν hγ hu₀)

/-- Continuous solution $g_*$ of the interior Volterra equation (\ref{eq:volterra_final+})
on $[0, u_0]$, extended by $0$ outside $[0, u_0]$. -/
def interiorSolution (p : AnnuityParams) (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (u : ℝ) : ℝ :=
  if hu : u ∈ Icc 0 u₀ then
    Real.exp (-volterraWeightRate p u₀ * u) * volterraFixedPoint p hp hν hγ hu₀ ⟨u, hu⟩
  else 0

theorem interiorSolution_of_mem {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : u ∈ Icc 0 u₀) :
    interiorSolution p hp hν hγ hu₀ u =
      Real.exp (-volterraWeightRate p u₀ * u) * volterraFixedPoint p hp hν hγ hu₀ ⟨u, hu⟩ := by
  simp [interiorSolution, hu]

theorem interiorSolution_continuousOn {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContinuousOn (interiorSolution p hp hν hγ hu₀) (Icc 0 u₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous (fun u : Icc (0 : ℝ) u₀ ↦
      Real.exp (-volterraWeightRate p u₀ * u.1) * volterraFixedPoint p hp hν hγ hu₀ u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
      (volterraFixedPoint p hp hν hγ hu₀).continuous
  refine hcont.congr fun u ↦ ?_
  dsimp only [Set.domRestrict_apply]
  exact (interiorSolution_of_mem hp hν hγ hu₀ u.2).symm

theorem volterraFixedPoint_eq {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    volterraFixedPoint p hp hν hγ hu₀ =
      weightedVolterraOp p hp hν hγ hu₀ (volterraFixedPoint p hp hν hγ hu₀) :=
  ((contractingWith_weightedVolterraOp p hp hν hγ hu₀).fixedPoint_isFixedPt).symm

theorem interiorSolution_eq_volterraExt {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : u ∈ Icc 0 u₀) :
    interiorSolution p hp hν hγ hu₀ u =
      volterraForcingExt p ν u₀ u +
        ∫ y in Ioc u u₀, volterraKernelExt p ν u y * interiorSolution p hp hν hγ hu₀ y := by
  have hu₀_pos : 0 < u₀ := u₀_pos_of_gt hp hν hu₀
  let L := volterraWeightRate p u₀
  let h := volterraFixedPoint p hp hν hγ hu₀
  have hfix : h ⟨u, hu⟩ = weightedVolterraOp p hp hν hγ hu₀ h ⟨u, hu⟩ :=
    DFunLike.congr_fun (volterraFixedPoint_eq hp hν hγ hu₀) ⟨u, hu⟩
  rw [weightedVolterraOp_apply] at hfix
  rw [interiorSolution_of_mem hp hν hγ hu₀ hu]
  change Real.exp (-L * u) * h ⟨u, hu⟩ = _
  rw [hfix, mul_add]
  have hterm1 : Real.exp (-L * u) * (Real.exp (L * u) * volterraForcingExt p ν u₀ u) =
      volterraForcingExt p ν u₀ u := by
    rw [← mul_assoc, ← Real.exp_add, show -L * u + L * u = 0 by ring, Real.exp_zero, one_mul]
  have hint_congr : Real.exp (-L * u) *
      (∫ y in Ioc u u₀, Real.exp (L * (u - y)) * volterraKernelExt p ν u y *
        h ⟨max 0 (min y u₀), ⟨le_max_left _ _, max_le hu₀_pos.le (min_le_right _ _)⟩⟩) =
      ∫ y in Ioc u u₀, volterraKernelExt p ν u y * interiorSolution p hp hν hγ hu₀ y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y (hy : u < y ∧ y ≤ u₀) ↦ ?_
    have hy_mem : y ∈ Icc 0 u₀ := ⟨hu.1.trans hy.1.le, hy.2⟩
    have hproj_eq : (⟨max 0 (min y u₀),
        ⟨le_max_left _ _, max_le hu₀_pos.le (min_le_right _ _)⟩⟩ : Icc (0 : ℝ) u₀) =
        ⟨y, hy_mem⟩ := by
      ext; simp [min_eq_left hy.2, max_eq_right hy_mem.1]
    rw [hproj_eq, interiorSolution_of_mem hp hν hγ hu₀ hy_mem]
    change Real.exp (-L * u) *
        (Real.exp (L * (u - y)) * volterraKernelExt p ν u y * h ⟨y, hy_mem⟩) =
      volterraKernelExt p ν u y * (Real.exp (-L * y) * h ⟨y, hy_mem⟩)
    calc Real.exp (-L * u) *
          (Real.exp (L * (u - y)) * volterraKernelExt p ν u y * h ⟨y, hy_mem⟩)
        = (Real.exp (-L * u) * Real.exp (L * (u - y))) *
            (volterraKernelExt p ν u y * h ⟨y, hy_mem⟩) := by ring
      _ = Real.exp (-L * y) * (volterraKernelExt p ν u y * h ⟨y, hy_mem⟩) := by
          rw [← Real.exp_add, show -L * u + L * (u - y) = -L * y by ring]
      _ = volterraKernelExt p ν u y * (Real.exp (-L * y) * h ⟨y, hy_mem⟩) := by ring
  rw [hterm1, hint_congr]

theorem interiorSolution_eq_volterra {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : u ∈ Ioc 0 u₀) :
    interiorSolution p hp hν hγ hu₀ u =
      volterraForcing p ν u₀ u +
        ∫ y in u..u₀, volterraKernel p ν u y * interiorSolution p hp hν hγ hu₀ y := by
  rw [interiorSolution_eq_volterraExt hp hν hγ hu₀ ⟨hu.1.le, hu.2⟩,
    volterraForcingExt_of_ne_zero p ν u₀ hu.1.ne',
    intervalIntegral.integral_of_le hu.2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
  rw [volterraKernelExt_of_ne_zero p ν hu.1.ne']

theorem interiorSolution_u₀ {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    interiorSolution p hp hν hγ hu₀ u₀ = tailSolution p ν u₀ u₀ := by
  have hu₀_pos : 0 < u₀ := u₀_pos_of_gt hp hν hu₀
  rw [interiorSolution_eq_volterra hp hν hγ hu₀ ⟨hu₀_pos, le_rfl⟩,
    intervalIntegral.integral_same, add_zero, volterraForcing_apply,
    div_self (integratingFactor_pos p hu₀_pos).ne', one_mul,
    intervalIntegral.integral_same, mul_zero, add_zero]

theorem interiorSolution_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : u ∈ Icc 0 u₀) :
    0 ≤ interiorSolution p hp hν hγ hu₀ u := by
  let V := weightedVolterraOp p hp hν hγ hu₀
  have hV_nonneg : ∀ h : Icc (0 : ℝ) u₀ →ᵇ ℝ, (∀ x, 0 ≤ h x) → ∀ x, 0 ≤ V h x := by
    intro h hh x
    dsimp only [V]
    rw [weightedVolterraOp_apply]
    refine add_nonneg (mul_nonneg (Real.exp_pos _).le ?_) ?_
    · rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
      · rw [← hx0, volterraForcingExt_zero]
        exact div_nonneg (interiorSourceH_nonneg hp hν hγ hu₀ 0) hp.alpha_pos.le
      · rw [volterraForcingExt_of_ne_zero p ν u₀ hx_pos.ne']
        exact (volterraForcing_pos hp hν hγ hu₀ ⟨hx_pos, x.2.2⟩).le
    · refine setIntegral_nonneg measurableSet_Ioc fun y (hy : x.1 < y ∧ y ≤ u₀) ↦ ?_
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (volterraKernelExt_nonneg hp x.2.1 hy.1.le)) (hh _)
  have hiter_nonneg : ∀ n : ℕ, ∀ x, 0 ≤ (V^[n] 0) x := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hV_nonneg _ ih
  have hlim_bcf : Tendsto (fun n ↦ V^[n] 0) atTop (𝓝 (volterraFixedPoint p hp hν hγ hu₀)) :=
    (contractingWith_weightedVolterraOp p hp hν hγ hu₀).tendsto_iterate_fixedPoint 0
  have hlim_pt : Tendsto (fun n ↦ (V^[n] 0) ⟨u, hu⟩) atTop
      (𝓝 (volterraFixedPoint p hp hν hγ hu₀ ⟨u, hu⟩)) := by
    rw [Metric.tendsto_atTop] at hlim_bcf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim_bcf ε hε
    exact ⟨N, fun n hn ↦ (dist_coe_le_dist ⟨u, hu⟩).trans_lt (hN n hn)⟩
  rw [interiorSolution_of_mem hp hν hγ hu₀ hu]
  exact mul_nonneg (Real.exp_pos _).le (ge_of_tendsto' hlim_pt fun n ↦ hiter_nonneg n ⟨u, hu⟩)

private lemma tendsto_tailCdfLeft_nhdsGT_zero {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) :
    Tendsto (tailCdfLeft ν) (𝓝[>] 0) (𝓝 1) := by
  have := hν.isProbabilityMeasure
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by positivity
  have ha_anti : Antitone fun n ↦ Iio (a n) := by
    intro m n hmn
    refine Iio_subset_Iio ?_
    have h1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le (by positivity) h1
  have hiInter : (⋂ n : ℕ, Iio (a n)) = Iic 0 := by
    ext x
    simp only [mem_iInter, mem_Iio, mem_Iic]
    refine ⟨fun hx ↦ ?_, fun hx n ↦ hx.trans_lt (ha_pos n)⟩
    by_contra hx0
    push Not at hx0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
    exact (hx n).not_ge hn.le
  have hlim_seq : Tendsto (fun n ↦ ν.real (Iio (a n))) atTop (𝓝 0) := by
    have hmeas_lim : Tendsto (fun n ↦ ν (Iio (a n))) atTop (𝓝 (ν (Iic 0))) := by
      rw [← hiInter]
      exact tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Iio.nullMeasurableSet)
        ha_anti ⟨0, measure_ne_top ν _⟩
    rw [hν.measure_Iic_zero] at hmeas_lim
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas_lim
    simpa [Measure.real_def, Function.comp_def] using hcomp
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_seq ε hε
  refine ⟨a N, ha_pos N, fun y (hy_pos : 0 < y) hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos] at hdist
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN0
  have hle : ν.real (Iio y) ≤ ν.real (Iio (a N)) :=
    measureReal_mono (Iio_subset_Iio hdist.le)
  have hcompl : ν.real (Iio y) + ν.real (Ici y) = 1 := by
    have h1 := measureReal_add_measureReal_compl (μ := ν) measurableSet_Iio (s := Iio y)
    rwa [Set.compl_Iio, probReal_univ] at h1
  rw [tailCdfLeft_def, Real.dist_eq, show ν.real (Ici y) - 1 = -ν.real (Iio y) by linarith,
    abs_neg, abs_of_nonneg measureReal_nonneg]
  exact hle.trans_lt hN0

theorem interiorSolution_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : u ∈ Icc 0 u₀) :
    0 < interiorSolution p hp hν hγ hu₀ u := by
  have hu₀_pos : 0 < u₀ := u₀_pos_of_gt hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  rw [interiorSolution_eq_volterraExt hp hν hγ hu₀ hu]
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [volterraForcingExt_zero]
    have hH0 : 0 ≤ interiorSourceH p ν u₀ 0 / p.alpha :=
      div_nonneg (interiorSourceH_nonneg hp hν hγ hu₀ 0) hp.alpha_pos.le
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_tailCdfLeft_nhdsGT_zero hν) (1 / 2 : ℝ) (by norm_num)
    let b : ℝ := min u₀ (δ / 2)
    have hb_pos : 0 < b := lt_min hu₀_pos (half_pos hδ_pos)
    have hb_le_u₀ : b ≤ u₀ := min_le_left _ _
    have hb_lt_δ : b < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hint_pos : 0 < ∫ y in Ioc 0 u₀, volterraKernelExt p ν 0 y *
        interiorSolution p hp hν hγ hu₀ y := by
      have hint_ig : IntegrableOn (fun y ↦ volterraKernelExt p ν 0 y *
          interiorSolution p hp hν hγ hu₀ y) (Ioc 0 u₀) volume := by
        have hdom : IntegrableOn (fun _ : ℝ ↦ volterraKernelBound p u₀ *
            ‖volterraFixedPoint p hp hν hγ hu₀‖) (Ioc 0 u₀) volume :=
          integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
        let f_cont : ℝ → ℝ := fun y ↦ Real.exp (-volterraWeightRate p u₀ * y) *
          volterraFixedPoint p hp hν hγ hu₀ ⟨max 0 (min y u₀),
            ⟨le_max_left _ _, max_le hu₀_pos.le (min_le_right _ _)⟩⟩
        have hf_cont_meas : Measurable f_cont :=
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
            ((volterraFixedPoint p hp hν hγ hu₀).continuous.measurable.comp
              ((measurable_const.max (measurable_id.min measurable_const)).subtype_mk))
        have hmeas : AEStronglyMeasurable (fun y ↦ volterraKernelExt p ν 0 y *
            interiorSolution p hp hν hγ hu₀ y) (volume.restrict (Ioc 0 u₀)) := by
          refine ((measurable_volterraKernelExt_right p hν 0).mul hf_cont_meas)
            |>.aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y (hy : 0 < y ∧ y ≤ u₀)
          have hy_mem : y ∈ Icc 0 u₀ := ⟨hy.1.le, hy.2⟩
          dsimp only [f_cont]
          rw [interiorSolution_of_mem hp hν hγ hu₀ hy_mem]
          simp [min_eq_left hy.2, max_eq_right hy.1.le]
        refine hdom.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y (hy : 0 < y ∧ y ≤ u₀)
        have hK_nn : 0 ≤ volterraKernelExt p ν 0 y := volterraKernelExt_nonneg hp le_rfl hy.1.le
        have hg_nn : 0 ≤ interiorSolution p hp hν hγ hu₀ y :=
          interiorSolution_nonneg hp hν hγ hu₀ ⟨hy.1.le, hy.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn, abs_of_nonneg hg_nn]
        refine mul_le_mul (volterraKernelExt_le_bound hp hν hγ0 hu₀_pos le_rfl hy.1.le hy.2)
          ?_ hg_nn (volterraKernelBound_pos hp hγ0 hu₀_pos).le
        rw [interiorSolution_of_mem hp hν hγ hu₀ ⟨hy.1.le, hy.2⟩]
        have hexp1 : Real.exp (-volterraWeightRate p u₀ * y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have := (volterraWeightRate_pos hp hγ0 hu₀_pos).le
            nlinarith [hy.1])
        have hf_le : volterraFixedPoint p hp hν hγ hu₀ ⟨y, ⟨hy.1.le, hy.2⟩⟩ ≤
            ‖volterraFixedPoint p hp hν hγ hu₀‖ :=
          (le_abs_self _).trans (by
            simpa [Real.norm_eq_abs] using
              (volterraFixedPoint p hp hν hγ hu₀).norm_coe_le_norm ⟨y, ⟨hy.1.le, hy.2⟩⟩)
        calc Real.exp (-volterraWeightRate p u₀ * y) *
              volterraFixedPoint p hp hν hγ hu₀ ⟨y, ⟨hy.1.le, hy.2⟩⟩
            ≤ 1 * ‖volterraFixedPoint p hp hν hγ hu₀‖ :=
              mul_le_mul hexp1 hf_le (by
                have := interiorSolution_nonneg hp hν hγ hu₀ ⟨hy.1.le, hy.2⟩
                rw [interiorSolution_of_mem hp hν hγ hu₀ ⟨hy.1.le, hy.2⟩] at this
                exact nonneg_of_mul_nonneg_right this (Real.exp_pos _)) zero_le_one
          _ = ‖volterraFixedPoint p hp hν hγ hu₀‖ := one_mul _
      rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_ig]
      · have hsub : Ioc 0 b ⊆ Function.support (fun y ↦ volterraKernelExt p ν 0 y *
            interiorSolution p hp hν hγ hu₀ y) ∩ Ioc 0 u₀ := by
          intro y hy
          refine ⟨Function.mem_support.mpr (mul_ne_zero ?_ ?_), ⟨hy.1, hy.2.trans hb_le_u₀⟩⟩
          · rw [volterraKernelExt_zero]
            have hd := hδ hy.1 (by
              rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
              exact hy.2.trans_lt hb_lt_δ)
            rw [Real.dist_eq, abs_lt] at hd
            have htail_pos : 0 < tailCdfLeft ν y := by linarith [hd.1]
            exact (div_pos (mul_pos hp.mu_pos htail_pos) hp.alpha_pos).ne'
          · by_contra hg0
            have hg_eq0 : interiorSolution p hp hν hγ hu₀ y = 0 := hg0
            have hy_mem : y ∈ Icc 0 u₀ := ⟨hy.1.le, hy.2.trans hb_le_u₀⟩
            rw [interiorSolution_eq_volterraExt hp hν hγ hu₀ hy_mem,
              volterraForcingExt_of_ne_zero p ν u₀ hy.1.ne'] at hg_eq0
            have hf_pos := volterraForcing_pos hp hν hγ hu₀ ⟨hy.1, hy.2.trans hb_le_u₀⟩
            have hi_nn : 0 ≤ ∫ z in Ioc y u₀, volterraKernelExt p ν y z *
                interiorSolution p hp hν hγ hu₀ z :=
              setIntegral_nonneg measurableSet_Ioc fun z hz ↦
                mul_nonneg (volterraKernelExt_nonneg hp hy.1.le hz.1.le)
                  (interiorSolution_nonneg hp hν hγ hu₀ ⟨hy.1.le.trans hz.1.le, hz.2⟩)
            linarith
        have hvol_pos : (0 : ENNReal) < volume (Ioc 0 b) := by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hb_pos)
        exact hvol_pos.trans_le (measure_mono hsub)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact mul_nonneg (volterraKernelExt_nonneg hp le_rfl hy.1.le)
          (interiorSolution_nonneg hp hν hγ hu₀ ⟨hy.1.le, hy.2⟩)
    linarith
  · rw [volterraForcingExt_of_ne_zero p ν u₀ hu_pos.ne']
    have hf_pos := volterraForcing_pos hp hν hγ hu₀ ⟨hu_pos, hu.2⟩
    have hi_nn : 0 ≤ ∫ y in Ioc u u₀, volterraKernelExt p ν u y *
        interiorSolution p hp hν hγ hu₀ y :=
      setIntegral_nonneg measurableSet_Ioc fun y hy ↦
        mul_nonneg (volterraKernelExt_nonneg hp hu.1 hy.1.le)
          (interiorSolution_nonneg hp hν hγ hu₀ ⟨hu.1.trans hy.1.le, hy.2⟩)
    linarith

/-! ### 2. Uniqueness of the Interior Volterra Solution on $(0, u_0]$ -/

private lemma continuous_subinterval_volterra {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ ε : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hε : 0 < ε) (hεu₀ : ε ≤ u₀)
    (h : Icc ε u₀ →ᵇ ℝ) :
    Continuous (fun u : Icc ε u₀ ↦
      Real.exp (volterraWeightRate p u₀ * u.1) * volterraForcing p ν u₀ u.1 +
        ∫ y in Ioc u.1 u₀, Real.exp (volterraWeightRate p u₀ * (u.1 - y)) *
          volterraKernel p ν u.1 y * h ⟨max ε (min y u₀),
            ⟨le_max_left _ _, max_le hεu₀ (min_le_right _ _)⟩⟩) := by
  refine (continuous_weightedVolterra_Icc hp hν hγ hu₀ hε.le hεu₀ h).congr fun u ↦ ?_
  have hu_ne : u.1 ≠ 0 := (hε.trans_le u.2.1).ne'
  rw [volterraForcingExt_of_ne_zero p ν u₀ hu_ne]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
  rw [volterraKernelExt_of_ne_zero p ν hu_ne]

/-- Uniqueness of the continuous Volterra solution on $(0, u_0]$ (Section 2, line 285). -/
theorem interiorSolution_unique {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioc 0 u₀))
    (hg_vol : ∀ u ∈ Ioc 0 u₀,
      g u = volterraForcing p ν u₀ u + ∫ y in u..u₀, volterraKernel p ν u y * g y) :
    ∀ u ∈ Ioc 0 u₀, g u = interiorSolution p hp hν hγ hu₀ u := by
  have hu₀_pos : 0 < u₀ := u₀_pos_of_gt hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  let L := volterraWeightRate p u₀
  intro ε hε_mem
  have hε : 0 < ε := hε_mem.1
  have hεu₀ : ε ≤ u₀ := hε_mem.2
  let proj : ℝ → Icc ε u₀ := fun y ↦
    ⟨max ε (min y u₀), ⟨le_max_left _ _, max_le hεu₀ (min_le_right _ _)⟩⟩
  let V_ε : (Icc ε u₀ →ᵇ ℝ) → (Icc ε u₀ →ᵇ ℝ) := fun h ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun u : Icc ε u₀ ↦
        Real.exp (L * u.1) * volterraForcing p ν u₀ u.1 +
          ∫ y in Ioc u.1 u₀, Real.exp (L * (u.1 - y)) * volterraKernel p ν u.1 y * h (proj y),
        continuous_subinterval_volterra hp hν hγ hu₀ hε hεu₀ h⟩
  have hV_contr : ContractingWith (volterraContractionConst p hp hγ0 hu₀_pos) V_ε := by
    refine ⟨volterraContractionConst_lt_one hp hγ0 hu₀_pos, fun h₁ h₂ ↦ ?_⟩
    rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
    intro u
    have hu_ne : u.1 ≠ 0 := (hε.trans_le u.2.1).ne'
    have hcongr : ∀ h : Icc ε u₀ →ᵇ ℝ, V_ε h u =
        Real.exp (L * u.1) * volterraForcingExt p ν u₀ u.1 +
          ∫ y in Ioc u.1 u₀, Real.exp (L * (u.1 - y)) *
            volterraKernelExt p ν u.1 y * h (proj y) := by
      intro h
      change Real.exp (L * u.1) * volterraForcing p ν u₀ u.1 +
        ∫ y in Ioc u.1 u₀, Real.exp (L * (u.1 - y)) * volterraKernel p ν u.1 y * h (proj y) = _
      rw [volterraForcingExt_of_ne_zero p ν u₀ hu_ne]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      rw [volterraKernelExt_of_ne_zero p ν hu_ne]
    rw [hcongr h₁, hcongr h₂]
    exact contraction_bound_weightedVolterra_Icc hp hν hγ0 hu₀_pos hε.le hεu₀ h₁ h₂ u
  let toBcf : ∀ f : ℝ → ℝ, ContinuousOn f (Icc ε u₀) → (Icc ε u₀ →ᵇ ℝ) := fun f hf ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun u : Icc ε u₀ ↦ Real.exp (L * u.1) * f u.1,
        (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
          (continuousOn_iff_continuous_domRestrict.mp hf)⟩
  have h_isFix : ∀ f : ℝ → ℝ, (hf : ContinuousOn f (Icc ε u₀)) →
      (∀ u ∈ Ioc 0 u₀,
        f u = volterraForcing p ν u₀ u + ∫ y in u..u₀, volterraKernel p ν u y * f y) →
      Function.IsFixedPt V_ε (toBcf f hf) := by
    intro f hf hf_vol
    ext u
    have hu_mem : u.1 ∈ Ioc 0 u₀ := ⟨hε.trans_le u.2.1, u.2.2⟩
    change Real.exp (L * u.1) * volterraForcing p ν u₀ u.1 +
        ∫ y in Ioc u.1 u₀, Real.exp (L * (u.1 - y)) * volterraKernel p ν u.1 y *
          (Real.exp (L * (proj y).1) * f (proj y).1) = Real.exp (L * u.1) * f u.1
    rw [hf_vol u.1 hu_mem, mul_add]
    congr 1
    rw [intervalIntegral.integral_of_le u.2.2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y (hy : u.1 < y ∧ y ≤ u₀) ↦ ?_
    have hy_mem : y ∈ Icc ε u₀ := ⟨u.2.1.trans hy.1.le, hy.2⟩
    have hproj_y : (proj y).1 = y := by
      dsimp only [proj]
      rw [min_eq_left hy.2, max_eq_right hy_mem.1]
    rw [hproj_y]
    calc Real.exp (L * (u.1 - y)) * volterraKernel p ν u.1 y * (Real.exp (L * y) * f y)
        = (Real.exp (L * (u.1 - y)) * Real.exp (L * y)) * (volterraKernel p ν u.1 y * f y) := by
            ring
      _ = Real.exp (L * u.1) * (volterraKernel p ν u.1 y * f y) := by
          rw [← Real.exp_add, show L * (u.1 - y) + L * y = L * u.1 by ring]
  have hg_cont_Icc : ContinuousOn g (Icc ε u₀) :=
    hg_cont.mono fun x hx ↦ ⟨hε.trans_le hx.1, hx.2⟩
  have hg_star_cont_Icc : ContinuousOn (interiorSolution p hp hν hγ hu₀) (Icc ε u₀) :=
    (interiorSolution_continuousOn hp hν hγ hu₀).mono fun x hx ↦ ⟨hε.le.trans hx.1, hx.2⟩
  have heq_bcf : toBcf g hg_cont_Icc = toBcf (interiorSolution p hp hν hγ hu₀) hg_star_cont_Icc :=
    (hV_contr.fixedPoint_unique (h_isFix g hg_cont_Icc hg_vol)).trans
      (hV_contr.fixedPoint_unique (h_isFix (interiorSolution p hp hν hγ hu₀) hg_star_cont_Icc
        (fun u hu ↦ interiorSolution_eq_volterra hp hν hγ hu₀ hu))).symm
  have hval := DFunLike.congr_fun heq_bcf ⟨ε, ⟨le_rfl, hεu₀⟩⟩
  change Real.exp (L * ε) * g ε = Real.exp (L * ε) * interiorSolution p hp hν hγ hu₀ ε at hval
  exact mul_left_cancel₀ (Real.exp_pos _).ne' hval

end Papers.arxiv_2601_01447

end

end
