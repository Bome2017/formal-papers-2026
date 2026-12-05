module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.SolutionDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Spatial Muller's Ratchet: Classical-to-Duhamel Representation and Initial-Time Continuity

Gaussian heat-kernel calculus helpers, smooth spatial cutoffs, the Duhamel integral formula for
bounded $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R})$ solutions to linear inhomogeneous
parabolic equations $\partial_t v = \frac{m}{2} \Delta v + R$, its $t_0 \to 0^+$ limit for
$L_\infty(\mathbb{R})$ initial data attained almost everywhere, and joint space-time convergence
at continuity points of the initial datum (`arXiv:2607.12864`):
* `classical_to_duhamel`: Duhamel formula on $[t_0, t_0 + s]$ for $t_0 > 0$.
* `classical_to_duhamel_zero`: Duhamel formula down to $t_0 = 0$ via $t_0 \to 0^+$.
* `classical_to_duhamel_tendsto_init`: joint convergence $(t, z) \to (0^+, y)$ at points $y$
  where the initial profile $f$ is continuous.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2607_12864

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Convolution ENNReal NNReal Topology

/-! ### 1. Measurability, Change-of-Variables, and Gaussian Kernel Calculus Helpers -/

/-- Extending a function that is continuous on an open set by zero outside yields a Borel
measurable function. -/
lemma measurable_indicator_of_continuousOn_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hf : ContinuousOn f U) : Measurable (U.indicator f) := by
  rw [(BorelSpace.measurable_eq (α := ℝ) : (inferInstance : MeasurableSpace ℝ) = borel ℝ)]
  refine measurable_generateFrom fun V (hV : IsOpen V) ↦ ?_
  obtain ⟨W, hW_open, hUW⟩ := continuousOn_iff'.mp hf V hV
  rw [Set.indicator_preimage, Set.ite, hUW, Set.sdiff_eq]
  exact (hW_open.inter hU).measurableSet.union
    ((measurable_const hV.measurableSet).inter hU.measurableSet.compl)

/-- Parametric set integrals over variable closed intervals `[a x, b x]` preserve measurability
of jointly measurable integrands. -/
lemma measurable_setIntegral_Icc {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b)
    {F : α → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun x ↦ ∫ τ in Icc (a x) (b x), F x τ) := by
  have heq : (fun x ↦ ∫ τ in Icc (a x) (b x), F x τ) = fun x ↦ ∫ τ : ℝ,
      {q : α × ℝ | a q.1 ≤ q.2 ∧ q.2 ≤ b q.1}.indicator (Function.uncurry F) (x, τ) := by
    ext x; rw [← integral_indicator measurableSet_Icc]; congr 1
  rw [heq]
  have hS : MeasurableSet {q : α × ℝ | a q.1 ≤ q.2 ∧ q.2 ≤ b q.1} :=
    (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  exact ((hF.indicator hS).stronglyMeasurable.integral_prod_right').measurable

/-- Reflection change of variables `r ↦ s - r` on `Icc 0 s`. -/
lemma setIntegral_Icc_sub_left (s : ℝ) (f : ℝ → ℝ) :
    ∫ r in Icc (0 : ℝ) s, f (s - r) = ∫ σ in Icc (0 : ℝ) s, f σ := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_sub_left_eq_self (fun σ ↦ (Icc (0 : ℝ) s).indicator f σ) volume s]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  have hmem : s - r ∈ Icc (0 : ℝ) s ↔ r ∈ Icc (0 : ℝ) s := by
    simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hr : r ∈ Icc (0 : ℝ) s <;> simp [hr, hmem.mpr, mt hmem.mp]

/-- Translation change of variables `u = r + τ` mapping `Icc r (r + d)` to `Icc 0 d`. -/
lemma setIntegral_Icc_add_left (r d : ℝ) (f : ℝ → ℝ) :
    ∫ u in Icc r (r + d), f u = ∫ τ in Icc (0 : ℝ) d, f (r + τ) := by
  rw [← integral_indicator measurableSet_Icc,
    ← integral_add_left_eq_self (fun u ↦ (Icc r (r + d)).indicator f u) r,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  have hmem : r + τ ∈ Icc r (r + d) ↔ τ ∈ Icc (0 : ℝ) d := by
    simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hτ : τ ∈ Icc (0 : ℝ) d <;> simp [hτ, hmem.mpr, mt hmem.mp]

private def gaussD1 (m r z : ℝ) : ℝ := -(z / (m * r)) * gaussianKernel m r z
private def gaussD2 (m r z : ℝ) : ℝ :=
  (z ^ 2 / (m ^ 2 * r ^ 2) - 1 / (m * r)) * gaussianKernel m r z

private lemma hasDerivAt_gaussianKernel_sub {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (x y : ℝ) :
    HasDerivAt (fun w ↦ gaussianKernel m r (x - w)) (-gaussD1 m r (x - y)) y := by
  have hmr : m * r ≠ 0 := (mul_pos hm hr).ne'
  have hsub : HasDerivAt (fun w ↦ x - w) (-1) y :=
    ((hasDerivAt_const y x).sub (hasDerivAt_id y)).congr_deriv (zero_sub 1)
  have hq : HasDerivAt (fun w ↦ -(x - w) ^ 2 / (2 * m * r)) ((x - y) / (m * r)) y :=
    ((hsub.pow 2).neg.div_const (2 * m * r)).congr_deriv (by field_simp; ring)
  refine ((hq.exp.const_mul (1 / √(2 * π * m * r))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (gaussianKernel_def m r (x - w)).symm)).congr_deriv ?_
  rw [gaussD1, gaussianKernel_def]; ring

private lemma hasDerivAt_neg_gaussD1_sub {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (x y : ℝ) :
    HasDerivAt (fun w ↦ -gaussD1 m r (x - w)) (gaussD2 m r (x - y)) y := by
  have hmr : m * r ≠ 0 := (mul_pos hm hr).ne'
  have hlin : HasDerivAt (fun w ↦ (x - w) / (m * r)) (-1 / (m * r)) y :=
    (((hasDerivAt_const y x).sub (hasDerivAt_id y)).congr_deriv (zero_sub 1)).div_const (m * r)
  refine ((hlin.mul (hasDerivAt_gaussianKernel_sub hm hr x y)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply, gaussD1]; ring)).congr_deriv ?_
  rw [gaussD1, gaussD2]; field_simp; ring

private lemma hasDerivAt_gaussianKernel_time_rev {m s σ : ℝ} (hm : 0 < m) (hσ : σ < s) (z : ℝ) :
    HasDerivAt (fun τ ↦ gaussianKernel m (s - τ) z) (-(m / 2) * gaussD2 m (s - σ) z) σ := by
  let r : ℝ := s - σ
  have hr : 0 < r := sub_pos.mpr hσ
  have h2pmr : 0 < 2 * π * m * r := by positivity
  have hsq : √(2 * π * m * r) ≠ 0 := (Real.sqrt_pos.mpr h2pmr).ne'
  have h1 : HasDerivAt (fun ρ ↦ 1 / √(2 * π * m * ρ))
      (-(1 / (2 * r)) * (1 / √(2 * π * m * r))) r := by
    have hmul : HasDerivAt (fun ρ ↦ 2 * π * m * ρ) (2 * π * m) r :=
      ((hasDerivAt_id r).const_mul (2 * π * m)).congr_deriv (mul_one _)
    refine (((hmul.sqrt h2pmr.ne').inv hsq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ρ ↦ by simp [one_div])).congr_deriv ?_
    have hsq2 : √(2 * π * m * r) ^ 2 = 2 * π * m * r := Real.sq_sqrt h2pmr.le
    field_simp [hr.ne', hsq, h2pmr.ne']; rw [hsq2]
  have h2 : HasDerivAt (fun ρ ↦ exp (-(z ^ 2) / (2 * m * ρ)))
      ((z ^ 2 / (2 * m * r ^ 2)) * exp (-(z ^ 2) / (2 * m * r))) r := by
    refine (((hasDerivAt_inv hr.ne').const_mul (-(z ^ 2) / (2 * m))).exp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ρ ↦ by congr 1; ring)).congr_deriv ?_
    field_simp [hm.ne', hr.ne']
  have hK : HasDerivAt (fun ρ ↦ gaussianKernel m ρ z) ((m / 2) * gaussD2 m r z) r := by
    refine ((h1.mul h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ρ ↦ (gaussianKernel_def m ρ z).symm)).congr_deriv ?_
    rw [gaussD2, gaussianKernel_def]; field_simp [hm.ne', hr.ne', hsq]; ring
  have hsub : HasDerivAt (fun τ ↦ s - τ) (-1) σ :=
    ((hasDerivAt_const σ s).sub (hasDerivAt_id σ)).congr_deriv (zero_sub 1)
  refine (hK.comp σ hsub).congr_deriv ?_
  dsimp [r]; ring

/-- Continuity of the shifted Gaussian heat kernel `y ↦ gaussianKernel m r (x - y)` for `r > 0`. -/
lemma continuous_gaussianKernel_sub {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (x : ℝ) :
    Continuous (fun y ↦ gaussianKernel m r (x - y)) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_gaussianKernel_sub hm hr x y).continuousAt

/-- Joint continuity of `(t, z) ↦ gaussianKernel m t z` on `(0, ∞) × ℝ`. -/
lemma continuousOn_gaussianKernel_prod {m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussianKernel m p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  refine ContinuousOn.congr ?_ fun p _ ↦ (gaussianKernel_def m p.1 p.2).symm
  refine (ContinuousOn.div (s := Ioi (0 : ℝ) ×ˢ univ) continuousOn_const
    (Real.continuous_sqrt.comp_continuousOn (continuous_const.mul continuous_fst).continuousOn)
    fun p hp ↦ (Real.sqrt_pos.mpr (mul_pos (by positivity : 0 < 2 * π * m) hp.1)).ne').mul ?_
  exact Real.continuous_exp.comp_continuousOn (ContinuousOn.div (s := Ioi (0 : ℝ) ×ˢ univ)
    (continuous_snd.pow 2).neg.continuousOn (continuous_const.mul continuous_fst).continuousOn
    fun p hp ↦ (mul_pos (by positivity : 0 < 2 * m) hp.1).ne')

private lemma gaussianKernel_le_of_Icc {m a b : ℝ} (hm : 0 < m) (ha : 0 < a)
    {r : ℝ} (hr : r ∈ Icc a b) (z : ℝ) :
    gaussianKernel m r z ≤ √(b / a) * TauCeti.heatKernel (m * b / 2) z := by
  have hr0 : 0 < r := ha.trans_le hr.1
  have hb0 : 0 < b := hr0.trans_le hr.2
  rw [gaussianKernel_eq_heatKernel hm hr0 z]
  refine (TauCeti.heatKernel_le_mul_heatKernel (by positivity : 0 < m * r / 2)
    (by linarith [mul_le_mul_of_nonneg_left hr.2 hm.le] : m * r / 2 ≤ m * b / 2) z).trans ?_
  rw [show (Module.finrank ℝ ℝ : ℝ) / 2 = 1 / 2 by simp, ← Real.sqrt_eq_rpow,
    show (m * b / 2) / (m * r / 2) = b / r by field_simp [hm.ne', hr0.ne']]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hb0.le ha hr.1))
    (TauCeti.heatKernel_pos (by positivity) z).le

/-- Unit total mass of the shifted Gaussian heat kernel `y ↦ gaussianKernel m r (x - y)`. -/
lemma integral_gaussianKernel_sub_eq_one {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (x : ℝ) :
    ∫ y : ℝ, gaussianKernel m r (x - y) = 1 := by
  rw [integral_sub_left_eq_self (gaussianKernel m r) volume x,
    funext (gaussianKernel_eq_heatKernel hm hr), TauCeti.integral_heatKernel (by positivity)]

/-- Integrability of the shifted Gaussian heat kernel `y ↦ gaussianKernel m r (x - y)`. -/
lemma integrable_gaussianKernel_sub_right {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (x : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianKernel m r (x - y)) volume := by
  have h : Integrable (gaussianKernel m r) volume := by
    rw [funext (gaussianKernel_eq_heatKernel hm hr)]
    exact TauCeti.integrable_heatKernel (by positivity)
  exact h.comp_sub_left x

/-- Pointwise supremum contraction bound for `heatSemigroupReal` on uniformly bounded inputs. -/
lemma norm_heatSemigroupReal_le {m r M : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (_hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : ∀ y : ℝ, |g y| ≤ M) (x : ℝ) :
    |heatSemigroupReal m r g x| ≤ M := by
  rcases eq_or_lt_of_le hr with rfl | hr0
  · rw [heatSemigroupReal_zero]; exact hg x
  · rw [heatSemigroupReal_of_pos hr0, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_gaussianKernel_sub_right hm hr0 x).mul_const M)
      (Filter.Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (hg y) (gaussianKernel_nonneg _ _ _)
    · rw [integral_mul_const, integral_gaussianKernel_sub_eq_one hm hr0 x, one_mul]

private lemma heatSemigroupReal_eq_heatKernel_conv {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (g : ℝ → ℝ) (x : ℝ) :
    (∫ y : ℝ, gaussianKernel m r (x - y) * g y) = (TauCeti.heatKernel (m * r / 2) ⋆ g) x := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun z ↦ TauCeti.heatKernel (m * r / 2) z * g (x - z)) volume x]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [sub_sub_cancel, gaussianKernel_eq_heatKernel hm hr])

private lemma aestronglyMeasurable_duhamel_slice {m t₀ s : ℝ} (hm : 0 < m) (ht₀ : 0 ≤ t₀)
    {R : ℝ → ℝ → ℝ} (hR_cont : ContinuousOn (Function.uncurry R) (Ioi (0 : ℝ) ×ˢ univ)) (x : ℝ) :
    (0 < s → ∀ᵐ σ ∂volume.restrict (Icc (0 : ℝ) s), σ ∈ Ioo (0 : ℝ) s) ∧
      AEStronglyMeasurable (fun σ ↦ heatSemigroupReal m (s - σ) (R (t₀ + σ)) x)
        (volume.restrict (Icc (0 : ℝ) s)) := by
  have hIoo_ae (hs0 : 0 < s) : ∀ᵐ σ ∂volume.restrict (Icc (0 : ℝ) s), σ ∈ Ioo (0 : ℝ) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr
      (measure_union_null (s := {0}) (t := {s}) Real.volume_singleton Real.volume_singleton)]
      with σ hσ hmem
    exact ⟨lt_of_le_of_ne hmem.1 (fun h ↦ hσ (Or.inl h.symm)),
      lt_of_le_of_ne hmem.2 (fun h ↦ hσ (Or.inr h))⟩
  refine ⟨hIoo_ae, ?_⟩
  rcases le_or_gt s 0 with hs_le | hs0
  · rcases lt_or_eq_of_le hs_le with hs_neg | rfl
    · rw [Icc_eq_empty (not_le.mpr hs_neg), Measure.restrict_empty]
      exact aestronglyMeasurable_zero_measure _
    · rw [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
      exact aestronglyMeasurable_zero_measure _
  · let g : ℝ → ℝ := fun σ ↦ heatSemigroupReal m (s - σ) (R (t₀ + σ)) x
    let Hprod : ℝ × ℝ → ℝ := (Ioo (0 : ℝ) s ×ˢ univ).indicator
      (fun p ↦ gaussianKernel m (s - p.1) (x - p.2) * R (t₀ + p.1) p.2)
    have hH_meas : Measurable Hprod := by
      refine measurable_indicator_of_continuousOn_isOpen (isOpen_Ioo.prod isOpen_univ) ?_
      exact ((continuousOn_gaussianKernel_prod hm).comp (s := Ioo (0 : ℝ) s ×ˢ univ)
        ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd)).continuousOn
        fun p hp ↦ ⟨mem_Ioi.mpr (sub_pos.mpr hp.1.2), trivial⟩).mul
        (hR_cont.comp (s := Ioo (0 : ℝ) s ×ˢ univ)
          ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
          fun p hp ↦ ⟨mem_Ioi.mpr (add_pos_of_nonneg_of_pos ht₀ hp.1.1), trivial⟩)
    have heq : (Ioo (0 : ℝ) s).indicator g = fun σ ↦ ∫ y : ℝ, Hprod (σ, y) := by
      ext σ; by_cases hσ : σ ∈ Ioo (0 : ℝ) s
      · rw [indicator_of_mem hσ]; dsimp [g, Hprod]
        rw [heatSemigroupReal_of_pos (sub_pos.mpr hσ.2)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          dsimp only; rw [indicator_of_mem (s := Ioo 0 s ×ˢ univ) ⟨hσ, trivial⟩])
      · rw [indicator_of_notMem hσ]
        have h0 : (fun y ↦ Hprod (σ, y)) = 0 := by
          ext y; exact indicator_of_notMem (s := Ioo 0 s ×ˢ univ) (fun h ↦ hσ h.1) _
        rw [h0, Pi.zero_def, integral_zero]
    have hg_meas_open : Measurable ((Ioo (0 : ℝ) s).indicator g) := by
      rw [heq]; exact (hH_meas.stronglyMeasurable.integral_prod_right').measurable
    exact hg_meas_open.aestronglyMeasurable.congr
      ((hIoo_ae hs0).mono fun σ hσ ↦ indicator_of_mem hσ g)

/-! ### 2. Smooth Spatial Cutoff and Classical-to-Duhamel Identity -/

private def spatialCutoff (z : ℝ) : ℝ := smoothTransition (2 - z) * smoothTransition (2 + z)
private lemma contDiff_spatialCutoff : ContDiff ℝ ∞ spatialCutoff :=
  (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
private lemma spatialCutoff_nonneg (z : ℝ) : 0 ≤ spatialCutoff z :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
private lemma spatialCutoff_le_one (z : ℝ) : spatialCutoff z ≤ 1 :=
  (mul_le_mul (smoothTransition.le_one (2 - z)) (smoothTransition.le_one (2 + z))
    (smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one 1)
private lemma spatialCutoff_eq_zero {z : ℝ} (hz : 2 ≤ |z|) : spatialCutoff z = 0 := by
  rw [spatialCutoff]; rcases le_abs.mp hz with h | h
  · rw [smoothTransition.zero_of_nonpos (x := 2 - z) (by linarith), zero_mul]
  · rw [smoothTransition.zero_of_nonpos (x := 2 + z) (by linarith), mul_zero]
private lemma spatialCutoff_zero : spatialCutoff 0 = 1 := by
  rw [spatialCutoff, sub_zero, add_zero, smoothTransition.one_of_one_le (by norm_num), mul_one]

private lemma spatialCutoff_deriv_zero_of_gt {z : ℝ} (hz : 2 < |z|) :
    spatialCutoff z = 0 ∧ deriv spatialCutoff z = 0 ∧ deriv (deriv spatialCutoff) z = 0 := by
  have hopen : IsOpen {w : ℝ | 2 < |w|} := isOpen_lt continuous_const continuous_abs
  have hev0 : spatialCutoff =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun w hw ↦ spatialCutoff_eq_zero hw.out.le
  have hev1 : deriv spatialCutoff =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    simpa using (Filter.eventuallyEq_of_mem (hopen.mem_nhds hw)
      fun u hu ↦ (spatialCutoff_eq_zero hu.out.le : spatialCutoff u = (fun _ ↦ 0) u)).deriv_eq
  exact ⟨spatialCutoff_eq_zero hz.le, by simpa using hev0.deriv_eq, by simpa using hev1.deriv_eq⟩

private lemma spatialCutoff_scaled_zero {x L y : ℝ} (hL : 0 < L)
    (hy : y ∉ Icc (x - 2 * L) (x + 2 * L)) :
    spatialCutoff ((y - x) / L) = 0 ∧ deriv spatialCutoff ((y - x) / L) = 0 ∧
      deriv (deriv spatialCutoff) ((y - x) / L) = 0 := by
  refine spatialCutoff_deriv_zero_of_gt ?_
  rw [abs_div, abs_of_pos hL, lt_div_iff₀ hL]
  by_contra hle; exact hy ⟨by linarith [(abs_le.mp (not_lt.mp hle)).1],
    by linarith [(abs_le.mp (not_lt.mp hle)).2]⟩

private lemma exists_deriv_spatialCutoff_bound :
    ∃ Cη ≥ 0, ∀ z : ℝ, |deriv spatialCutoff z| ≤ Cη ∧ |deriv (deriv spatialCutoff) z| ≤ Cη := by
  have hd1 : Continuous (deriv spatialCutoff) := (contDiff_spatialCutoff.iterate_deriv 1).continuous
  have hd2 : Continuous (deriv (deriv spatialCutoff)) :=
    (contDiff_spatialCutoff.iterate_deriv 2).continuous
  let g : ℝ → ℝ := fun z ↦ max |deriv spatialCutoff z| |deriv (deriv spatialCutoff) z|
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (-2 : ℝ) 2) ⟨0, by norm_num⟩
    ((continuous_abs.comp hd1).max (continuous_abs.comp hd2)).continuousOn
  refine ⟨max 0 (g z₀), le_max_left _ _, fun z ↦ ?_⟩
  by_cases hz : |z| ≤ 2
  · have hle : g z ≤ max 0 (g z₀) := (hz₀ (abs_le.mp hz)).trans (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  · obtain ⟨_, h1, h2⟩ := spatialCutoff_deriv_zero_of_gt (lt_of_not_ge hz); simp [h1, h2]

private lemma integrable_of_support_subset_Icc (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : ∀ y, y ∉ Icc a b → f y = 0) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    fun y hy ↦ by by_contra h; exact hy (hsupp y h))

private lemma cutoff_ibp_slice {m r : ℝ} (hm : 0 < m) (hr : 0 < r) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (x : ℝ) {L : ℝ} (hL : 0 < L) :
    (∫ y : ℝ, gaussianKernel m r (x - y) * spatialCutoff ((y - x) / L) * deriv (deriv u) y) =
      ∫ y : ℝ, u y * (gaussD2 m r (x - y) * spatialCutoff ((y - x) / L) +
        2 * (-gaussD1 m r (x - y)) * (deriv spatialCutoff ((y - x) / L) * L⁻¹) +
        gaussianKernel m r (x - y) * (deriv (deriv spatialCutoff) ((y - x) / L) * (L⁻¹) ^ 2)) := by
  let ψ (y : ℝ) := spatialCutoff ((y - x) / L)
  let ψ1 (y : ℝ) := deriv spatialCutoff ((y - x) / L) * L⁻¹
  let ψ2 (y : ℝ) := deriv (deriv spatialCutoff) ((y - x) / L) * (L⁻¹) ^ 2
  let K (y : ℝ) := gaussianKernel m r (x - y); let K1 (y : ℝ) := -gaussD1 m r (x - y)
  let K2 (y : ℝ) := gaussD2 m r (x - y); let φ (y : ℝ) := K y * ψ y
  let φ1 (y : ℝ) := K1 y * ψ y + K y * ψ1 y
  let φ2 (y : ℝ) := K2 y * ψ y + 2 * K1 y * ψ1 y + K y * ψ2 y
  have hlin (y : ℝ) : HasDerivAt (fun w ↦ (w - x) / L) L⁻¹ y :=
    (((hasDerivAt_id y).sub (hasDerivAt_const y x) |>.congr_deriv (sub_zero 1)).div_const
      L).congr_deriv (one_div L)
  have hd_ψ (y : ℝ) : HasDerivAt ψ (ψ1 y) y :=
    ((contDiff_spatialCutoff.differentiable (by norm_num) _).hasDerivAt).comp y (hlin y)
  have hd_ψ1 (y : ℝ) : HasDerivAt ψ1 (ψ2 y) y :=
    ((((contDiff_spatialCutoff.iterate_deriv 1).differentiable (by norm_num) _).hasDerivAt).comp
      y (hlin y) |>.mul_const L⁻¹).congr_deriv (by dsimp [ψ2]; ring)
  have hd_φ (y : ℝ) : HasDerivAt φ (φ1 y) y :=
    (hasDerivAt_gaussianKernel_sub hm hr x y).mul (hd_ψ y)
  have hd_φ1 (y : ℝ) : HasDerivAt φ1 (φ2 y) y :=
    (((hasDerivAt_neg_gaussD1_sub hm hr x y).mul (hd_ψ y)).add
      ((hasDerivAt_gaussianKernel_sub hm hr x y).mul (hd_ψ1 y))).congr_deriv
      (by dsimp [φ2, K2, K1, K, ψ2, ψ1, ψ]; ring)
  have hd_u (y : ℝ) : HasDerivAt u (deriv u y) y := (hu.differentiable (by norm_num) y).hasDerivAt
  have hd_du (y : ℝ) : HasDerivAt (deriv u) (deriv (deriv u) y) y :=
    (hu.differentiable_deriv_two y).hasDerivAt
  have hcφ : Continuous φ := continuous_iff_continuousAt.mpr fun y ↦ (hd_φ y).continuousAt
  have hcφ1 : Continuous φ1 := continuous_iff_continuousAt.mpr fun y ↦ (hd_φ1 y).continuousAt
  have hcφ2 : Continuous φ2 := by
    have hcK : Continuous K := continuous_gaussianKernel_sub hm hr x
    have hcK1 : Continuous K1 :=
      continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_neg_gaussD1_sub hm hr x y).continuousAt
    have hcK2 : Continuous K2 :=
      ((((continuous_const.sub continuous_id).pow 2).div_const _).sub continuous_const).mul hcK
    have hcψ2 : Continuous ψ2 := (((contDiff_spatialCutoff.iterate_deriv 2).continuous).comp
      ((continuous_id.sub continuous_const).div_const L)).mul continuous_const
    exact ((hcK2.mul (continuous_iff_continuousAt.mpr fun y ↦ (hd_ψ y).continuousAt)).add
      ((continuous_const.mul hcK1).mul
        (continuous_iff_continuousAt.mpr fun y ↦ (hd_ψ1 y).continuousAt))).add (hcK.mul hcψ2)
  have hz := fun y (hy : y ∉ Icc (x - 2 * L) (x + 2 * L)) ↦ spatialCutoff_scaled_zero hL hy
  have hcu : Continuous u := hu.continuous
  have hcdu : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
  have hcd2u : Continuous (deriv (deriv u)) :=
    ((contDiff_succ_iff_deriv.mp hu).2.2).continuous_deriv le_rfl
  let aL := x - 2 * L; let bL := x + 2 * L
  have hi1 := integrable_of_support_subset_Icc aL bL (hcφ.mul hcd2u)
    fun y hy ↦ by simp [φ, ψ, (hz y hy).1]
  have hi2 := integrable_of_support_subset_Icc aL bL (hcφ1.mul hcdu)
    fun y hy ↦ by simp [φ1, ψ, ψ1, (hz y hy).1, (hz y hy).2.1]
  have hi3 := integrable_of_support_subset_Icc aL bL (hcφ.mul hcdu)
    fun y hy ↦ by simp [φ, ψ, (hz y hy).1]
  have hi4 := integrable_of_support_subset_Icc aL bL (hcφ2.mul hcu)
    fun y hy ↦ by simp [φ2, ψ, ψ1, ψ2, (hz y hy).1, (hz y hy).2.1, (hz y hy).2.2]
  have hi5 := integrable_of_support_subset_Icc aL bL (hcφ1.mul hcu)
    fun y hy ↦ by simp [φ1, ψ, ψ1, (hz y hy).1, (hz y hy).2.1]
  change ∫ y : ℝ, φ y * deriv (deriv u) y = ∫ y : ℝ, u y * φ2 y
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ ↦ hd_φ y) (fun y _ ↦ hd_du y)
      hi1 hi2 hi3,
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun y _ ↦ hd_φ1 y) (fun y _ ↦ hd_u y)
      hi2 hi4 hi5, neg_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)

private lemma classical_to_duhamel_eps {m t₀ s ε : ℝ} (hm : 0 < m) (ht₀ : 0 < t₀)
    (hε : 0 < ε) (h2ε : 2 * ε < s) {v R : ℝ → ℝ → ℝ} (hv_reg : IsContDiffTimeOneSpaceTwo v)
    (hR_cont : ContinuousOn (Function.uncurry R) (Ioi (0 : ℝ) ×ˢ univ)) {M : ℝ} (hM : 0 ≤ M)
    (h_bdd : ∀ τ ∈ Icc t₀ (t₀ + s), ∀ y : ℝ, |v τ y| ≤ M ∧ |R τ y| ≤ M)
    (hv_pde : ∀ τ > 0, ∀ y : ℝ,
      deriv (fun r ↦ v r y) τ = (m / 2) * deriv (deriv (v τ)) y + R τ y) (x : ℝ) :
    (∫ y : ℝ, gaussianKernel m ε (x - y) * v (t₀ + s - ε) y) -
        (∫ y : ℝ, gaussianKernel m (s - ε) (x - y) * v (t₀ + ε) y) =
      ∫ σ in ε..(s - ε), heatSemigroupReal m (s - σ) (R (t₀ + σ)) x := by
  have hs : 0 < s := by linarith
  have hab : ε ≤ s - ε := by linarith
  obtain ⟨C₁, _, hC₁⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) (t := m * s / 2) (by positivity) 1
  obtain ⟨Cη, hCη_nn, hCη⟩ := exists_deriv_spatialCutoff_bound
  let Lseq (n : ℕ) : ℝ := (n : ℝ) + 1
  have hL_pos (n : ℕ) : 0 < Lseq n := by dsimp [Lseq]; positivity
  have hL_ge1 (n : ℕ) : 1 ≤ Lseq n := by dsimp [Lseq]; linarith
  have hLinv_tendsto : Tendsto (fun n : ℕ ↦ (Lseq n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hψ_tendsto (y : ℝ) : Tendsto (fun n : ℕ ↦ spatialCutoff ((y - x) / Lseq n)) atTop (𝓝 1) := by
    rw [← spatialCutoff_zero]
    exact (contDiff_spatialCutoff.continuous.tendsto 0).comp
      (by simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hLinv_tendsto)
  let bSlice (n : ℕ) (σ : ℝ) : ℝ :=
    ∫ y : ℝ, R (t₀ + σ) y * gaussianKernel m (s - σ) (x - y) * spatialCutoff ((y - x) / Lseq n)
  let eSlice (n : ℕ) (σ : ℝ) : ℝ := ∫ y : ℝ, (m / 2) * v (t₀ + σ) y *
    (2 * (-gaussD1 m (s - σ) (x - y)) * (deriv spatialCutoff ((y - x) / Lseq n) * (Lseq n)⁻¹) +
      gaussianKernel m (s - σ) (x - y) *
        (deriv (deriv spatialCutoff) ((y - x) / Lseq n) * ((Lseq n)⁻¹) ^ 2))
  let A_L (n : ℕ) : ℝ :=
    (∫ y : ℝ, gaussianKernel m ε (x - y) * spatialCutoff ((y - x) / Lseq n) * v (t₀ + s - ε) y) -
      ∫ y : ℝ, gaussianKernel m (s - ε) (x - y) * spatialCutoff ((y - x) / Lseq n) * v (t₀ + ε) y
  let majK (y : ℝ) := √(s / ε) * TauCeti.heatKernel (m * s / 2) (x - y)
  let majD1 (y : ℝ) := (√(s / ε) * C₁ / (m * ε)) * TauCeti.heatKernel (2 * (m * s / 2)) (x - y)
  have hmajK_int : Integrable majK volume :=
    ((TauCeti.integrable_heatKernel (by positivity)).comp_sub_left x).const_mul _
  have hmajD1_int : Integrable majD1 volume :=
    ((TauCeti.integrable_heatKernel (by positivity)).comp_sub_left x).const_mul _
  have hK_le (σ : ℝ) (hσ : σ ∈ Icc ε (s - ε)) (y : ℝ) :
      gaussianKernel m (s - σ) (x - y) ≤ majK y :=
    gaussianKernel_le_of_Icc hm hε ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (x - y)
  have hD1_le (σ : ℝ) (hσ : σ ∈ Icc ε (s - ε)) (y : ℝ) :
      |-gaussD1 m (s - σ) (x - y)| ≤ majD1 y := by
    have hsσ : ε ≤ s - σ := by linarith [hσ.2]
    rw [gaussD1, neg_mul, neg_neg, abs_mul, abs_div, abs_of_pos (mul_pos hm (hε.trans_le hsσ)),
      abs_of_nonneg (gaussianKernel_nonneg _ _ _)]
    have h1 : |x - y| / (m * (s - σ)) ≤ (1 + ‖x - y‖) / (m * ε) := by
      rw [Real.norm_eq_abs]
      exact div_le_div₀ (by positivity) (by linarith [abs_nonneg (x - y)]) (mul_pos hm hε)
        (mul_le_mul_of_nonneg_left hsσ hm.le)
    calc (|x - y| / (m * (s - σ))) * gaussianKernel m (s - σ) (x - y)
        ≤ ((1 + ‖x - y‖) / (m * ε)) * (√(s / ε) * TauCeti.heatKernel (m * s / 2) (x - y)) :=
          mul_le_mul h1 (hK_le σ hσ y) (gaussianKernel_nonneg _ _ _) (by positivity)
      _ = (√(s / ε) / (m * ε)) * ((1 + ‖x - y‖) * TauCeti.heatKernel (m * s / 2) (x - y)) := by ring
      _ ≤ (√(s / ε) / (m * ε)) * (C₁ * TauCeti.heatKernel (2 * (m * s / 2)) (x - y)) :=
          mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hC₁ (x - y)) (by positivity)
      _ = majD1 y := by dsimp [majD1]; ring
  have hident (n : ℕ) : A_L n = ∫ σ in Ioc ε (s - ε), (bSlice n σ + eSlice n σ) ∧
      AEStronglyMeasurable (fun σ ↦ bSlice n σ + eSlice n σ) (volume.restrict (Ioc ε (s - ε))) := by
    let L := Lseq n; have hL : 0 < L := hL_pos n; let ψ (y : ℝ) := spatialCutoff ((y - x) / L)
    let F (σ y : ℝ) := v (t₀ + σ) y * (gaussianKernel m (s - σ) (x - y) * ψ y)
    let F' (σ y : ℝ) :=
      deriv (fun r ↦ v r y) (t₀ + σ) * (gaussianKernel m (s - σ) (x - y) * ψ y) +
        v (t₀ + σ) y * (-(m / 2) * gaussD2 m (s - σ) (x - y) * ψ y)
    have hψ_supp := fun y (hy : y ∉ Icc (x - 2 * L) (x + 2 * L)) ↦ spatialCutoff_scaled_zero hL hy
    have hF_deriv : ∀ y : ℝ, ∀ σ ∈ uIcc ε (s - ε), HasDerivAt (fun τ ↦ F τ y) (F' σ y) σ := by
      intro y σ hσ; rw [uIcc_of_le hab] at hσ
      have hv_d : HasDerivAt (fun τ ↦ v (t₀ + τ) y) (deriv (fun r ↦ v r y) (t₀ + σ)) σ :=
        (((hv_reg.differentiableAt_time (t₀ + σ) (by linarith [hσ.1]) y).hasDerivAt).comp
          σ ((hasDerivAt_id σ).const_add t₀)).congr_deriv (mul_one _)
      exact hv_d.mul ((hasDerivAt_gaussianKernel_time_rev hm (by linarith [hσ.2])
        (x - y)).mul_const (ψ y))
    have hmap1 : Continuous (fun p : ℝ × ℝ ↦ (t₀ + p.1, p.2)) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd
    have hsub1 : MapsTo (fun p : ℝ × ℝ ↦ (t₀ + p.1, p.2)) (Icc ε (s - ε) ×ˢ univ) (Ioi 0 ×ˢ univ) :=
      fun p hp ↦ ⟨mem_Ioi.mpr (by linarith [hp.1.1]), trivial⟩
    have hmap2 : Continuous (fun p : ℝ × ℝ ↦ (s - p.1, x - p.2)) :=
      (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
    have hsub2 : MapsTo (fun p : ℝ × ℝ ↦ (s - p.1, x - p.2))
        (Icc ε (s - ε) ×ˢ univ) (Ioi 0 ×ˢ univ) :=
      fun p hp ↦ ⟨mem_Ioi.mpr (sub_pos.mpr (by linarith [hp.1.2])), trivial⟩
    have hcK := (continuousOn_gaussianKernel_prod hm).comp hmap2.continuousOn hsub2
    have hcψ : Continuous (fun p : ℝ × ℝ ↦ ψ p.2) :=
      contDiff_spatialCutoff.continuous.comp ((continuous_snd.sub continuous_const).div_const L)
    have hF'_cont : ContinuousOn (Function.uncurry F') (Icc ε (s - ε) ×ˢ univ) := by
      have hc_dt := hv_reg.continuousOn_deriv_time.comp hmap1.continuousOn hsub1
      have hc_v := hv_reg.continuousOn.comp hmap1.continuousOn hsub1
      have hc_D2 : ContinuousOn (fun p : ℝ × ℝ ↦ gaussD2 m (s - p.1) (x - p.2))
          (Icc ε (s - ε) ×ˢ univ) := by
        refine (ContinuousOn.sub ?_ ?_).mul hcK
        · exact (((continuous_const.sub continuous_snd).pow 2).continuousOn).div
            ((continuous_const.mul ((continuous_const.sub continuous_fst).pow 2)).continuousOn)
            fun p hp ↦ (mul_pos (pow_pos hm 2) (pow_pos (by linarith [hp.1.2]) 2)).ne'
        · exact continuousOn_const.div
            ((continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn)
            fun p hp ↦ (mul_pos hm (by linarith [hp.1.2])).ne'
      exact (hc_dt.mul (hcK.mul hcψ.continuousOn)).add
        (hc_v.mul ((continuousOn_const.mul hc_D2).mul hcψ.continuousOn))
    have hF'_int_prod :
        Integrable (Function.uncurry F') ((volume.restrict (uIoc ε (s - ε))).prod volume) := by
      have hmeas_eq : ((volume.restrict (uIoc ε (s - ε))).prod (volume : Measure ℝ)) =
          (volume : Measure (ℝ × ℝ)).restrict (Ioc ε (s - ε) ×ˢ univ) := by
        rw [uIoc_of_le hab, Measure.volume_eq_prod ℝ ℝ,
          ← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
        simp only [Measure.restrict_univ]
      rw [hmeas_eq]
      change IntegrableOn (Function.uncurry F') (Ioc ε (s - ε) ×ˢ univ) volume
      have hint_box : IntegrableOn (Function.uncurry F')
          (Icc ε (s - ε) ×ˢ Icc (x - 2 * L) (x + 2 * L)) volume :=
        (hF'_cont.mono (prod_mono_right (subset_univ _))).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hind : IntegrableOn
          ((Icc ε (s - ε) ×ˢ Icc (x - 2 * L) (x + 2 * L)).indicator (Function.uncurry F'))
          (Ioc ε (s - ε) ×ˢ univ) volume :=
        ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
          hint_box).integrableOn
      exact hind.congr_fun (fun p hp ↦ by
        by_cases hy : p.2 ∈ Icc (x - 2 * L) (x + 2 * L)
        · exact indicator_of_mem (s := Icc ε (s - ε) ×ˢ Icc (x - 2 * L) (x + 2 * L))
            ⟨Ioc_subset_Icc_self hp.1, hy⟩ _
        · rw [indicator_of_notMem (s := Icc ε (s - ε) ×ˢ Icc (x - 2 * L) (x + 2 * L))
            (fun h ↦ hy h.2)]
          simp [Function.uncurry, F', ψ, (hψ_supp p.2 hy).1])
        (measurableSet_Ioc.prod .univ)
    have hFTC (y : ℝ) : ∫ σ in ε..(s - ε), F' σ y = F (s - ε) y - F ε y := by
      have hc_slice : ContinuousOn (fun σ ↦ F' σ y) (uIcc ε (s - ε)) := by
        rw [uIcc_of_le hab]
        exact hF'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun σ hσ ↦ ⟨hσ, trivial⟩
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (hF_deriv y) hc_slice.intervalIntegrable
    have hint_end (σ : ℝ) (hσ : 0 < t₀ + σ) (hsσ : 0 < s - σ) : Integrable (F σ) volume :=
      integrable_of_support_subset_Icc (x - 2 * L) (x + 2 * L)
        ((hv_reg.contDiff_space (t₀ + σ) hσ).continuous.mul
          ((continuous_gaussianKernel_sub hm hsσ x).mul
            (contDiff_spatialCutoff.continuous.comp
              ((continuous_id.sub continuous_const).div_const L))))
        fun y hy ↦ by simp [F, ψ, (hψ_supp y hy).1]
    have hlhs : ∫ σ in ε..(s - ε), ∫ y : ℝ, F' σ y = A_L n := by
      rw [intervalIntegral_integral_swap hF'_int_prod,
        integral_congr_ae (Filter.Eventually.of_forall hFTC),
        integral_sub (hint_end (s - ε) (by linarith) (by linarith))
          (hint_end ε (by linarith) (by linarith))]
      dsimp [A_L, F, ψ, L]; congr 1
      · exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          rw [sub_sub_cancel, show t₀ + (s - ε) = t₀ + s - ε by ring]; ring)
      · exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
    have hslice_eq (σ : ℝ) (hσ : σ ∈ Icc ε (s - ε)) :
        ∫ y : ℝ, F' σ y = bSlice n σ + eSlice n σ := by
      have htσ : 0 < t₀ + σ := by linarith [hσ.1]
      have hsσ : 0 < s - σ := by linarith [hσ.2]
      have hcu : ContDiff ℝ 2 (v (t₀ + σ)) := hv_reg.contDiff_space (t₀ + σ) htσ
      have hcR : Continuous (R (t₀ + σ)) :=
        hR_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨mem_Ioi.mpr htσ, trivial⟩
      have hcKs : Continuous (fun y ↦ gaussianKernel m (s - σ) (x - y)) :=
        continuous_gaussianKernel_sub hm hsσ x
      have hcD1 : Continuous (fun y ↦ -gaussD1 m (s - σ) (x - y)) :=
        continuous_iff_continuousAt.mpr fun y ↦
          (hasDerivAt_neg_gaussD1_sub hm hsσ x y).continuousAt
      have hcD2 : Continuous (fun y ↦ gaussD2 m (s - σ) (x - y)) :=
        ((((continuous_const.sub continuous_id).pow 2).div_const _).sub continuous_const).mul hcKs
      have hcψ0 : Continuous ψ :=
        contDiff_spatialCutoff.continuous.comp ((continuous_id.sub continuous_const).div_const L)
      have hc1 : Continuous (fun y ↦ deriv spatialCutoff ((y - x) / L) * L⁻¹) :=
        ((contDiff_spatialCutoff.iterate_deriv 1).continuous.comp
          ((continuous_id.sub continuous_const).div_const L)).mul continuous_const
      have hc2 : Continuous (fun y ↦ deriv (deriv spatialCutoff) ((y - x) / L) * (L⁻¹) ^ 2) :=
        ((contDiff_spatialCutoff.iterate_deriv 2).continuous.comp
          ((continuous_id.sub continuous_const).div_const L)).mul continuous_const
      have hcd2 : Continuous (deriv (deriv (v (t₀ + σ)))) :=
        ((contDiff_succ_iff_deriv.mp hcu).2.2).continuous_deriv le_rfl
      let aL := x - 2 * L; let bL := x + 2 * L
      have hi_d2u : Integrable (fun y ↦
          (m / 2) * (gaussianKernel m (s - σ) (x - y) * ψ y * deriv (deriv (v (t₀ + σ))) y))
          volume :=
        integrable_of_support_subset_Icc aL bL
          (continuous_const.mul ((hcKs.mul hcψ0).mul hcd2)) fun y hy ↦ by
            simp [ψ, (hψ_supp y hy).1]
      have hi_R : Integrable (fun y ↦ R (t₀ + σ) y * gaussianKernel m (s - σ) (x - y) * ψ y)
          volume :=
        integrable_of_support_subset_Icc aL bL ((hcR.mul hcKs).mul hcψ0)
          fun y hy ↦ by simp [ψ, (hψ_supp y hy).1]
      have hi1 : Integrable (fun y ↦ v (t₀ + σ) y * (gaussD2 m (s - σ) (x - y) * ψ y)) volume :=
        integrable_of_support_subset_Icc aL bL (hcu.continuous.mul (hcD2.mul hcψ0))
          fun y hy ↦ by simp [ψ, (hψ_supp y hy).1]
      have hi_K2 : Integrable (fun y ↦
          v (t₀ + σ) y * (-(m / 2) * gaussD2 m (s - σ) (x - y) * ψ y)) volume :=
        integrable_of_support_subset_Icc aL bL
          (hcu.continuous.mul ((continuous_const.mul hcD2).mul hcψ0))
          fun y hy ↦ by simp [ψ, (hψ_supp y hy).1]
      have hi_err : Integrable (fun y ↦ v (t₀ + σ) y *
          (2 * (-gaussD1 m (s - σ) (x - y)) * (deriv spatialCutoff ((y - x) / L) * L⁻¹) +
            gaussianKernel m (s - σ) (x - y) *
              (deriv (deriv spatialCutoff) ((y - x) / L) * (L⁻¹) ^ 2))) volume :=
        integrable_of_support_subset_Icc aL bL
          (hcu.continuous.mul (((continuous_const.mul hcD1).mul hc1).add (hcKs.mul hc2)))
          fun y hy ↦ by simp [(hψ_supp y hy).2.1, (hψ_supp y hy).2.2]
      let errTerm (y : ℝ) := 2 * (-gaussD1 m (s - σ) (x - y)) *
          (deriv spatialCutoff ((y - x) / L) * L⁻¹) +
        gaussianKernel m (s - σ) (x - y) * (deriv (deriv spatialCutoff) ((y - x) / L) * (L⁻¹) ^ 2)
      have hsplit : (fun y ↦ F' σ y) = fun y ↦
          ((m / 2) * (gaussianKernel m (s - σ) (x - y) * ψ y * deriv (deriv (v (t₀ + σ))) y) +
            R (t₀ + σ) y * gaussianKernel m (s - σ) (x - y) * ψ y) +
            v (t₀ + σ) y * (-(m / 2) * gaussD2 m (s - σ) (x - y) * ψ y) := by
        ext y; dsimp [F']; rw [hv_pde (t₀ + σ) htσ y]; ring
      have hi_12 : Integrable (fun y ↦
          (m / 2) * (gaussianKernel m (s - σ) (x - y) * ψ y * deriv (deriv (v (t₀ + σ))) y) +
            R (t₀ + σ) y * gaussianKernel m (s - σ) (x - y) * ψ y) volume := hi_d2u.add hi_R
      rw [hsplit, integral_add hi_12 hi_K2, integral_add hi_d2u hi_R,
        integral_const_mul, cutoff_ibp_slice hm hsσ hcu x hL,
        show (fun y ↦ v (t₀ + σ) y * (gaussD2 m (s - σ) (x - y) * ψ y +
              2 * (-gaussD1 m (s - σ) (x - y)) * (deriv spatialCutoff ((y - x) / L) * L⁻¹) +
              gaussianKernel m (s - σ) (x - y) *
                (deriv (deriv spatialCutoff) ((y - x) / L) * (L⁻¹) ^ 2))) =
          fun y ↦ v (t₀ + σ) y * (gaussD2 m (s - σ) (x - y) * ψ y) + v (t₀ + σ) y * errTerm y
          by ext y; dsimp [errTerm]; ring,
        integral_add hi1 hi_err, mul_add, ← integral_const_mul, ← integral_const_mul]
      have hcancel : (∫ y : ℝ, (m / 2) * (v (t₀ + σ) y * (gaussD2 m (s - σ) (x - y) * ψ y))) +
          (∫ y : ℝ, v (t₀ + σ) y * (-(m / 2) * gaussD2 m (s - σ) (x - y) * ψ y)) = 0 := by
        rw [← integral_add (hi1.const_mul (m / 2)) hi_K2]
        convert integral_zero ℝ ℝ using 1; congr 1; ext y; ring
      have he_eq : (∫ y : ℝ, (m / 2) * (v (t₀ + σ) y * errTerm y)) = eSlice n σ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp [errTerm, L]; ring)
      rw [he_eq]; dsimp [bSlice, ψ, L]; linarith
    have haesm : AEStronglyMeasurable (fun σ ↦ ∫ y : ℝ, F' σ y)
        (volume.restrict (Ioc ε (s - ε))) := by
      rw [uIoc_of_le hab] at hF'_int_prod
      exact hF'_int_prod.aestronglyMeasurable.integral_prod_right'
    refine ⟨by rw [← hlhs, intervalIntegral.integral_of_le hab]
               exact setIntegral_congr_fun measurableSet_Ioc
                 fun σ hσ ↦ hslice_eq σ (Ioc_subset_Icc_self hσ),
      haesm.congr ((ae_restrict_mem measurableSet_Ioc).mono
        fun σ hσ ↦ hslice_eq σ (Ioc_subset_Icc_self hσ))⟩
  let Cerr : ℝ := (m / 2) * M * (2 * Cη * (√(s / ε) * C₁ / (m * ε)) + Cη * √(s / ε))
  have hCerr_nn : 0 ≤ Cerr := by positivity
  have he_bd (n : ℕ) (σ : ℝ) (hσ : σ ∈ Icc ε (s - ε)) :
      |eSlice n σ| ≤ Cerr * (Lseq n)⁻¹ := by
    let L := Lseq n; have hL : 0 < L := hL_pos n; have hL1 : 1 ≤ L := hL_ge1 n
    have hLsq : (L⁻¹) ^ 2 ≤ L⁻¹ := by
      rw [sq]; exact mul_le_of_le_one_right (inv_nonneg.mpr hL.le) (inv_le_one_of_one_le₀ hL1)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (((hmajD1_int.const_mul (2 * Cη * L⁻¹)).add
        (hmajK_int.const_mul (Cη * L⁻¹))).const_mul (m / 2 * M))
      (Filter.Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
      have hvM := (h_bdd (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y).1
      have hsum : |2 * (-gaussD1 m (s - σ) (x - y)) * (deriv spatialCutoff ((y - x) / L) * L⁻¹) +
            gaussianKernel m (s - σ) (x - y) *
              (deriv (deriv spatialCutoff) ((y - x) / L) * (L⁻¹) ^ 2)| ≤
          (2 * Cη * L⁻¹) * majD1 y + (Cη * L⁻¹) * majK y := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (inv_pos.mpr hL)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hD1_le σ hσ y) (by norm_num))
            (mul_le_mul_of_nonneg_right (hCη _).1 (inv_nonneg.mpr hL.le)) (by positivity)
            (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hD1_le σ hσ y)))).trans_eq (by ring)
        · rw [abs_mul, abs_mul, abs_of_nonneg (gaussianKernel_nonneg _ _ _),
            abs_of_pos (pow_pos (inv_pos.mpr hL) 2)]
          exact (mul_le_mul (hK_le σ hσ y) (mul_le_mul (hCη _).2 hLsq (by positivity) hCη_nn)
            (by positivity) ((gaussianKernel_nonneg _ _ _).trans (hK_le σ hσ y))).trans_eq (by ring)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hvM (by positivity)) hsum
        (abs_nonneg _) (by positivity)
    · rw [integral_const_mul, Pi.add_def,
        integral_add (hmajD1_int.const_mul _) (hmajK_int.const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp [majD1, majK]
      rw [integral_const_mul, integral_const_mul, integral_sub_left_eq_self _ volume x,
        integral_sub_left_eq_self _ volume x, TauCeti.integral_heatKernel (by positivity),
        TauCeti.integral_heatKernel (by positivity), mul_one, mul_one]
      dsimp [Cerr, L]; ring
  have hb_pt (n : ℕ) (σ : ℝ) (hσ : σ ∈ Icc ε (s - ε)) (y : ℝ) :
      ‖R (t₀ + σ) y * gaussianKernel m (s - σ) (x - y) * spatialCutoff ((y - x) / Lseq n)‖ ≤
        M * gaussianKernel m (s - σ) (x - y) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianKernel_nonneg _ _ _),
      abs_of_nonneg (spatialCutoff_nonneg _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right
      (h_bdd (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y).2
      (gaussianKernel_nonneg _ _ _)) (spatialCutoff_le_one _)
      (spatialCutoff_nonneg _) (mul_nonneg hM (gaussianKernel_nonneg _ _ _))).trans_eq (mul_one _)
  have hb_bd (n : ℕ) (σ : ℝ) (hσ : σ ∈ Icc ε (s - ε)) : |bSlice n σ| ≤ M := by
    have hsσ : 0 < s - σ := by linarith [hσ.2]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_gaussianKernel_sub_right hm hsσ x).const_mul M)
      (Filter.Eventually.of_forall (hb_pt n σ hσ))).trans_eq ?_
    rw [integral_const_mul, integral_gaussianKernel_sub_eq_one hm hsσ x, mul_one]
  have hb_lim (σ : ℝ) (hσ : σ ∈ Icc ε (s - ε)) :
      Tendsto (fun n ↦ bSlice n σ) atTop (𝓝 (heatSemigroupReal m (s - σ) (R (t₀ + σ)) x)) := by
    have hsσ : 0 < s - σ := by linarith [hσ.2]
    have htσ : 0 < t₀ + σ := by linarith [hσ.1]
    rw [heatSemigroupReal_of_pos hsσ]
    have hcR : Continuous (R (t₀ + σ)) :=
      hR_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨mem_Ioi.mpr htσ, trivial⟩
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ M * gaussianKernel m (s - σ) (x - y))
      (fun n ↦ ((hcR.mul (continuous_gaussianKernel_sub hm hsσ x)).mul
        (contDiff_spatialCutoff.continuous.comp
          ((continuous_id.sub continuous_const).div_const (Lseq n)))).aestronglyMeasurable)
      ((integrable_gaussianKernel_sub_right hm hsσ x).const_mul M)
      (fun n ↦ Filter.Eventually.of_forall (hb_pt n σ hσ))
      (Filter.Eventually.of_forall fun y ↦ by
        simpa [mul_comm (R (t₀ + σ) y)] using (hψ_tendsto y).const_mul _)
  have he_lim (σ : ℝ) (hσ : σ ∈ Icc ε (s - ε)) : Tendsto (fun n ↦ eSlice n σ) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n ↦ Cerr * (Lseq n)⁻¹)
      (fun n ↦ by rw [Real.norm_eq_abs]; exact he_bd n σ hσ)
      (by simpa using hLinv_tendsto.const_mul Cerr)
  have hA_rhs : Tendsto A_L atTop
      (𝓝 (∫ σ in ε..(s - ε), heatSemigroupReal m (s - σ) (R (t₀ + σ)) x)) := by
    rw [intervalIntegral.integral_of_le hab]
    exact (tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc ε (s - ε)))
      (F := fun n σ ↦ bSlice n σ + eSlice n σ)
      (f := fun σ ↦ heatSemigroupReal m (s - σ) (R (t₀ + σ)) x)
      (bound := fun _ ↦ M + Cerr) (fun n ↦ (hident n).2)
      (integrableOn_const measure_Ioc_lt_top.ne)
      (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add (hb_bd n σ (Ioc_subset_Icc_self hσ))
          ((he_bd n σ (Ioc_subset_Icc_self hσ)).trans
            (mul_le_of_le_one_right hCerr_nn (inv_le_one_of_one_le₀ (hL_ge1 n))))))
      ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ by
        simpa using (hb_lim σ (Ioc_subset_Icc_self hσ)).add
          (he_lim σ (Ioc_subset_Icc_self hσ)))).congr fun n ↦ ((hident n).1).symm
  have hend_lim (r τ : ℝ) (hr : 0 < r) (hτ0 : 0 < τ) (hτ : τ ∈ Icc t₀ (t₀ + s)) :
      Tendsto (fun n ↦ ∫ y : ℝ, gaussianKernel m r (x - y) *
          spatialCutoff ((y - x) / Lseq n) * v τ y) atTop
        (𝓝 (∫ y : ℝ, gaussianKernel m r (x - y) * v τ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ M * gaussianKernel m r (x - y))
      (fun n ↦ (((continuous_gaussianKernel_sub hm hr x).mul
        (contDiff_spatialCutoff.continuous.comp ((continuous_id.sub continuous_const).div_const
          (Lseq n)))).mul (hv_reg.contDiff_space τ hτ0).continuous).aestronglyMeasurable)
      ((integrable_gaussianKernel_sub_right hm hr x).const_mul M)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_) (Filter.Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianKernel_nonneg _ _ _),
        abs_of_nonneg (spatialCutoff_nonneg _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (spatialCutoff_le_one _)
        (gaussianKernel_nonneg _ _ _)) (h_bdd τ hτ y).1 (abs_nonneg _)
        (mul_nonneg (gaussianKernel_nonneg _ _ _) zero_le_one)).trans_eq (by ring)
    · simpa [mul_assoc] using ((hψ_tendsto y).const_mul (gaussianKernel m r (x - y))).mul_const _
  have hA_lhs := (hend_lim ε (t₀ + s - ε) hε (by linarith) ⟨by linarith, by linarith⟩).sub
    (hend_lim (s - ε) (t₀ + ε) (by linarith) (by linarith) ⟨by linarith, by linarith⟩)
  exact tendsto_nhds_unique hA_lhs hA_rhs

/-- Duhamel variation-of-constants formula on `[t₀, t₀ + s]` (`t₀ > 0`) for bounded
$\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R})$ solutions to
$\partial_t v = \frac{m}{2} \Delta v + R$. -/
theorem classical_to_duhamel {m t₀ s : ℝ} (hm : 0 < m) (ht₀ : 0 < t₀) (hs : 0 ≤ s)
    {v R : ℝ → ℝ → ℝ} (hv_reg : IsContDiffTimeOneSpaceTwo v)
    (hR_cont : ContinuousOn (Function.uncurry R) (Ioi (0 : ℝ) ×ˢ univ)) {M : ℝ} (hM : 0 ≤ M)
    (h_bdd : ∀ τ ∈ Icc t₀ (t₀ + s), ∀ y : ℝ, |v τ y| ≤ M ∧ |R τ y| ≤ M)
    (hv_pde : ∀ τ > 0, ∀ y : ℝ,
      deriv (fun r ↦ v r y) τ = (m / 2) * deriv (deriv (v τ)) y + R τ y) (x : ℝ) :
    v (t₀ + s) x = heatSemigroupReal m s (v t₀) x +
      ∫ σ in Icc (0 : ℝ) s, heatSemigroupReal m (s - σ) (R (t₀ + σ)) x := by
  rcases eq_or_lt_of_le hs with rfl | hs0
  · rw [add_zero, heatSemigroupReal_zero, Icc_self, Measure.restrict_singleton,
      Real.volume_singleton, zero_smul, integral_zero_measure, add_zero]
  · let εn (n : ℕ) : ℝ := s / (4 * ((n : ℝ) + 1))
    have hε_pos (n : ℕ) : 0 < εn n := by dsimp [εn]; positivity
    have h2ε (n : ℕ) : 2 * εn n < s := by
      dsimp [εn]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hε_le (n : ℕ) : εn n ≤ s / 4 := by
      dsimp [εn]; exact div_le_div_of_nonneg_left hs0.le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hε_lim : Tendsto εn atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hstep (n : ℕ) :=
      classical_to_duhamel_eps hm ht₀ (hε_pos n) (h2ε n) hv_reg hR_cont hM h_bdd hv_pde x
    have hlim1 : Tendsto (fun n ↦ ∫ y : ℝ, gaussianKernel m (εn n) (x - y) *
        v (t₀ + s - εn n) y) atTop (𝓝 (v (t₀ + s) x)) := by
      rw [Metric.tendsto_atTop]; intro η hη
      obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousOn_iff.mp hv_reg.continuousOn (t₀ + s, x)
        ⟨mem_Ioi.mpr (add_pos ht₀ hs0), trivial⟩ (η / 2) (half_pos hη)
      have hmε_nhds : Tendsto (fun n ↦ m * εn n / 2) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hε_lim.const_mul m).div_const 2,
          Filter.Eventually.of_forall fun n ↦ mem_Ioi.mpr (by have := hε_pos n; positivity)⟩
      have htail : Tendsto (fun n ↦ (M + |v (t₀ + s) x|) *
          ∫ z in (Metric.ball (0 : ℝ) δ)ᶜ, TauCeti.heatKernel (m * εn n / 2) z) atTop (𝓝 0) := by
        simpa using ((TauCeti.tendsto_setIntegral_compl_ball_heatKernel (E := ℝ) hδ).comp
          hmε_nhds).const_mul (M + |v (t₀ + s) x|)
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htail) (η / 2) (half_pos hη)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hε_lim) δ hδ
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hε_lt_δ : εn n < δ := by
        simpa [Real.dist_eq, abs_of_pos (hε_pos n)] using hN₂ n ((le_max_right _ _).trans hn)
      have hτ_mem : t₀ + s - εn n ∈ Icc t₀ (t₀ + s) :=
        ⟨by linarith [hε_le n], by linarith [hε_pos n]⟩
      rw [heatSemigroupReal_eq_heatKernel_conv hm (hε_pos n), Real.dist_eq, ← Real.norm_eq_abs]
      have hbd := TauCeti.norm_heatKernel_convolution_sub_le (r := δ) (ε := η / 2)
        (by have := hε_pos n; positivity : 0 < m * εn n / 2)
        (hv_reg.contDiff_space _ (ht₀.trans_le hτ_mem.1)).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact (h_bdd _ hτ_mem y).1)
        x (v (t₀ + s) x) (half_pos hη).le fun z hz ↦ by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
          refine (hcont_δ (t₀ + s - εn n, x - z)
            ⟨mem_Ioi.mpr (ht₀.trans_le hτ_mem.1), trivial⟩ ?_).le
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq,
            show t₀ + s - εn n - (t₀ + s) = -εn n by ring,
            show x - z - x = -z by ring, abs_neg, abs_neg, abs_of_pos (hε_pos n)]
          exact max_lt hε_lt_δ hz
      have htail_n := hN₁ n ((le_max_left _ _).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_ball.compl
          fun z _ ↦ (TauCeti.heatKernel_pos (by have := hε_pos n; positivity) z).le)),
        ← Real.norm_eq_abs (v (t₀ + s) x)] at htail_n
      linarith
    have hlim2 : Tendsto (fun n ↦ ∫ y : ℝ, gaussianKernel m (s - εn n) (x - y) *
        v (t₀ + εn n) y) atTop (𝓝 (heatSemigroupReal m s (v t₀) x)) := by
      rw [heatSemigroupReal_of_pos hs0]
      refine tendsto_integral_of_dominated_convergence
        (fun y ↦ M * (√(s / (s / 2)) * TauCeti.heatKernel (m * s / 2) (x - y)))
        (fun n ↦ ((continuous_gaussianKernel_sub hm (by linarith [hε_le n]) x).mul
          (hv_reg.contDiff_space _ (by linarith [hε_pos n])).continuous).aestronglyMeasurable)
        (((TauCeti.integrable_heatKernel (by positivity)).comp_sub_left x).const_mul _ |>.const_mul
          M)
        (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_) (Filter.Eventually.of_forall fun y ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg _ _ _), mul_comm]
        exact mul_le_mul
          (h_bdd (t₀ + εn n) ⟨by linarith [hε_pos n], by linarith [hε_le n]⟩ y).1
          (gaussianKernel_le_of_Icc hm (half_pos hs0)
            ⟨by linarith [hε_le n], by linarith [hε_pos n]⟩ (x - y))
          (gaussianKernel_nonneg _ _ _) hM
      · exact (((continuousOn_gaussianKernel_prod hm).continuousAt
          (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) ⟨mem_Ioi.mpr hs0, trivial⟩)).tendsto.comp
          (Filter.Tendsto.prodMk_nhds (by simpa [sub_zero] using tendsto_const_nhds.sub hε_lim)
            tendsto_const_nhds)).mul ((hv_reg.continuousOn.continuousAt
          (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) ⟨mem_Ioi.mpr ht₀, trivial⟩)).tendsto.comp
          (Filter.Tendsto.prodMk_nhds (by simpa [add_zero] using tendsto_const_nhds.add hε_lim)
            tendsto_const_nhds))
    have hlim3 : Tendsto (fun n ↦ ∫ σ in εn n..(s - εn n),
        heatSemigroupReal m (s - σ) (R (t₀ + σ)) x) atTop
        (𝓝 (∫ σ in Icc (0 : ℝ) s, heatSemigroupReal m (s - σ) (R (t₀ + σ)) x)) := by
      let g (σ : ℝ) := heatSemigroupReal m (s - σ) (R (t₀ + σ)) x
      obtain ⟨hIoo_ae', hg_aem⟩ := aestronglyMeasurable_duhamel_slice hm ht₀.le hR_cont x
      have hIoo_ae := hIoo_ae' hs0
      have hrew (n : ℕ) : (∫ σ in εn n..(s - εn n), g σ) =
          ∫ σ in Icc (0 : ℝ) s, (Ioc (εn n) (s - εn n)).indicator g σ := by
        symm; rw [← integral_indicator measurableSet_Icc, indicator_indicator,
          (inter_eq_right (s := Icc (0 : ℝ) s) (t := Ioc (εn n) (s - εn n))).mpr
            (fun u hu ↦ ⟨(hε_pos n).le.trans hu.1.le, hu.2.trans (by linarith [hε_pos n])⟩),
          integral_indicator measurableSet_Ioc,
          intervalIntegral.integral_of_le (by linarith [h2ε n])]
      refine (tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun n ↦ hg_aem.indicator measurableSet_Ioc)
        (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        (fun n ↦ hIoo_ae.mono fun σ hσ ↦ ?_)
        (hIoo_ae.mono fun σ hσ ↦ ?_)).congr fun n ↦ (hrew n).symm
      · rw [Real.norm_eq_abs]; by_cases h : σ ∈ Ioc (εn n) (s - εn n)
        · rw [indicator_of_mem h]; exact norm_heatSemigroupReal_le hm (sub_pos.mpr hσ.2).le hM
            (fun y ↦ (h_bdd (t₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y).2) x
        · rw [indicator_of_notMem h, abs_zero]; exact hM
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hε_lim.eventually (gt_mem_nhds hσ.1),
          hε_lim.eventually (gt_mem_nhds (sub_pos.mpr hσ.2))] with n hn1 hn2
        rw [indicator_of_mem (s := Ioc (εn n) (s - εn n)) ⟨hn1, by linarith⟩]
    linarith [tendsto_nhds_unique (hlim1.sub hlim2) (hlim3.congr fun n ↦ (hstep n).symm)]

/-! ### 3. Initial-Time Duhamel Limit (`t₀ → 0⁺`) and Joint Continuity at `t = 0` -/

/-- Duhamel variation-of-constants formula down to initial time `0` for bounded classical
solutions attaining initial profile `f` almost everywhere as `t → 0⁺`. -/
theorem classical_to_duhamel_zero {m s S : ℝ} (hm : 0 < m) (hs : 0 < s) (hsS : s < S)
    {f : ℝ → ℝ} (hf_cont : ∃ N : Set ℝ, volume N = 0 ∧ ∀ w ∈ univ \ N, ContinuousAt f w)
    {v R : ℝ → ℝ → ℝ} (hv_reg : IsContDiffTimeOneSpaceTwo v)
    (hR_cont : ContinuousOn (Function.uncurry R) (Ioi (0 : ℝ) ×ˢ univ))
    (hv_init : ∀ w : ℝ, ContinuousAt f w → Tendsto (fun t ↦ v t w) (𝓝[>] 0) (𝓝 (f w)))
    {M MR : ℝ} (hM : 0 ≤ M) (hMR : 0 ≤ MR)
    (h_bdd : ∀ τ ∈ Ioc (0 : ℝ) S, ∀ w : ℝ, |v τ w| ≤ M ∧ |R τ w| ≤ MR)
    (hv_pde : ∀ τ > 0, ∀ w : ℝ,
      deriv (fun r ↦ v r w) τ = (m / 2) * deriv (deriv (v τ)) w + R τ w) (y : ℝ) :
    v s y = heatSemigroupReal m s f y +
      ∫ σ in Icc (0 : ℝ) s, heatSemigroupReal m (s - σ) (R σ) y := by
  let t₀ (n : ℕ) : ℝ := (S - s) / (2 * ((n : ℝ) + 1))
  have ht₀_pos (n : ℕ) : 0 < t₀ n := by have := sub_pos.mpr hsS; dsimp [t₀]; positivity
  have ht₀_le (n : ℕ) : t₀ n ≤ (S - s) / 2 := by
    dsimp [t₀]; exact div_le_div_of_nonneg_left (sub_pos.mpr hsS).le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht₀_lim : Tendsto t₀ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have ht₀_nhdsGT : Tendsto t₀ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht₀_lim, Filter.Eventually.of_forall ht₀_pos⟩
  have hstep (n : ℕ) : v (t₀ n + s) y = heatSemigroupReal m s (v (t₀ n)) y +
      ∫ σ in Icc (0 : ℝ) s, heatSemigroupReal m (s - σ) (R (t₀ n + σ)) y :=
    classical_to_duhamel hm (ht₀_pos n) hs.le hv_reg hR_cont (le_max_of_le_left hM)
      (fun τ hτ w ↦
        have hτ_mem : τ ∈ Ioc (0 : ℝ) S := ⟨(ht₀_pos n).trans_le hτ.1, by linarith [hτ.2, ht₀_le n]⟩
        ⟨(h_bdd τ hτ_mem w).1.trans (le_max_left _ _),
          (h_bdd τ hτ_mem w).2.trans (le_max_right _ _)⟩) hv_pde y
  have hlhs : Tendsto (fun n ↦ v (t₀ n + s) y) atTop (𝓝 (v s y)) :=
    (hv_reg.continuousOn.continuousAt
      (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) ⟨mem_Ioi.mpr hs, trivial⟩)).tendsto.comp
      (Filter.Tendsto.prodMk_nhds (by simpa [zero_add] using ht₀_lim.add_const s)
        tendsto_const_nhds)
  have hlim1 : Tendsto (fun n ↦ heatSemigroupReal m s (v (t₀ n)) y) atTop
      (𝓝 (heatSemigroupReal m s f y)) := by
    simp only [heatSemigroupReal_of_pos hs]; obtain ⟨N, hN_null, hN_cont⟩ := hf_cont
    refine tendsto_integral_of_dominated_convergence (fun w ↦ M * gaussianKernel m s (y - w))
      (fun n ↦ ((continuous_gaussianKernel_sub hm hs y).mul
        (hv_reg.contDiff_space (t₀ n) (ht₀_pos n)).continuous).aestronglyMeasurable)
      ((integrable_gaussianKernel_sub_right hm hs y).const_mul M)
      (fun n ↦ Filter.Eventually.of_forall fun w ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg _ _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (h_bdd (t₀ n) ⟨ht₀_pos n, by linarith [ht₀_le n]⟩ w).1 (gaussianKernel_nonneg _ _ _)
    · filter_upwards [compl_mem_ae_iff.mpr hN_null] with w hw
      exact ((hv_init w (hN_cont w ⟨trivial, hw⟩)).comp ht₀_nhdsGT).const_mul _
  have hlim2 : Tendsto (fun n ↦ ∫ σ in Icc (0 : ℝ) s,
      heatSemigroupReal m (s - σ) (R (t₀ n + σ)) y) atTop
      (𝓝 (∫ σ in Icc (0 : ℝ) s, heatSemigroupReal m (s - σ) (R σ) y)) := by
    have hIoo_ae := (aestronglyMeasurable_duhamel_slice hm le_rfl hR_cont y).1 hs
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ MR)
      (fun n ↦ (aestronglyMeasurable_duhamel_slice hm (ht₀_pos n).le hR_cont y).2)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      (fun n ↦ hIoo_ae.mono fun σ hσ ↦ ?_) (hIoo_ae.mono fun σ hσ ↦ ?_)
    · rw [Real.norm_eq_abs]
      exact norm_heatSemigroupReal_le hm (sub_pos.mpr hσ.2).le hMR
        (fun w ↦ (h_bdd (t₀ n + σ)
          ⟨by linarith [ht₀_pos n, hσ.1], by linarith [ht₀_le n, hσ.2]⟩ w).2) y
    · have hsσ : 0 < s - σ := sub_pos.mpr hσ.2
      simp only [heatSemigroupReal_of_pos hsσ]
      refine tendsto_integral_of_dominated_convergence
        (fun w ↦ MR * gaussianKernel m (s - σ) (y - w))
        (fun n ↦ ((continuous_gaussianKernel_sub hm hsσ y).mul
          (hR_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun _ ↦ ⟨mem_Ioi.mpr (add_pos (ht₀_pos n) hσ.1), trivial⟩)).aestronglyMeasurable)
        ((integrable_gaussianKernel_sub_right hm hsσ y).const_mul MR)
        (fun n ↦ Filter.Eventually.of_forall fun w ↦ ?_) (Filter.Eventually.of_forall fun w ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg _ _ _), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (h_bdd (t₀ n + σ) ⟨add_pos (ht₀_pos n) hσ.1, by linarith [ht₀_le n, hσ.2]⟩ w).2
          (gaussianKernel_nonneg _ _ _)
      · exact ((hR_cont.continuousAt (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ)
          ⟨mem_Ioi.mpr hσ.1, trivial⟩)).tendsto.comp
          (Filter.Tendsto.prodMk_nhds (by simpa [zero_add] using ht₀_lim.add_const σ)
            tendsto_const_nhds)).const_mul _
  exact tendsto_nhds_unique hlhs ((hlim1.add hlim2).congr fun n ↦ (hstep n).symm)

/-- Joint space-time convergence `(t, z) → (0⁺, y)` of a bounded classical solution `v` to `f y`
at every point `y` where the initial profile `f ∈ L_∞(ℝ)` is continuous. -/
theorem classical_to_duhamel_tendsto_init {m : ℝ} (hm : 0 < m)
    {f : ℝ → ℝ} (hf_lp : MemLp f ⊤ volume)
    (hf_cont : ∃ N : Set ℝ, volume N = 0 ∧ ∀ w ∈ univ \ N, ContinuousAt f w)
    {v R : ℝ → ℝ → ℝ} (hv_reg : IsContDiffTimeOneSpaceTwo v)
    (hR_cont : ContinuousOn (Function.uncurry R) (Ioi (0 : ℝ) ×ˢ univ))
    (hv_init : ∀ w : ℝ, ContinuousAt f w → Tendsto (fun t ↦ v t w) (𝓝[>] 0) (𝓝 (f w)))
    {M MR : ℝ} (hM : 0 ≤ M) (hMR : 0 ≤ MR)
    (h_bdd : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ w : ℝ, |v τ w| ≤ M ∧ |R τ w| ≤ MR)
    (hv_pde : ∀ τ > 0, ∀ w : ℝ,
      deriv (fun r ↦ v r w) τ = (m / 2) * deriv (deriv (v τ)) w + R τ w)
    {y : ℝ} (hy_cont : ContinuousAt f y) :
    Tendsto (Function.uncurry v) (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 (f y)) := by
  obtain ⟨N, hN_null, hN_cont⟩ := hf_cont
  have hIoo_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
  have hf_ae_bd : ∀ᵐ w ∂volume, ‖f w‖ ≤ M := by
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with w hw
    refine le_of_tendsto ((hv_init w (hN_cont w ⟨trivial, hw⟩)).norm) ?_
    filter_upwards [hIoo_mem] with t ht; rw [Real.norm_eq_abs]; exact (h_bdd t ⟨ht.1, ht.2.le⟩ w).1
  have hm_tendsto : Tendsto (fun s : ℝ ↦ m * s / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (((continuous_id.const_mul m).div_const 2).tendsto 0)),
      eventually_mem_nhdsWithin.mono fun s hs ↦ mem_Ioi.mpr (by have : 0 < s := hs; positivity)⟩
  have hconv : Tendsto (fun p : ℝ × ℝ ↦ heatSemigroupReal m p.1 f p.2)
      (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 (f y)) := by
    refine ((TauCeti.tendsto_heatKernel_convolution (E := ℝ) (F := ℝ)
      hf_lp.aestronglyMeasurable hf_ae_bd hy_cont).comp (hm_tendsto.prodMap tendsto_id)).congr' ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with ⟨s, z⟩ ⟨hs, _⟩
    dsimp [Prod.map]; rw [heatSemigroupReal_of_pos hs, heatSemigroupReal_eq_heatKernel_conv hm hs]
  have hrem : Tendsto (fun p : ℝ × ℝ ↦
      ∫ σ in Icc (0 : ℝ) p.1, heatSemigroupReal m (p.1 - σ) (R σ) p.2)
      (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun p : ℝ × ℝ ↦ MR * p.1) ?_ ?_
    · filter_upwards [Filter.prod_mem_prod hIoo_mem Filter.univ_mem] with ⟨s, z⟩ ⟨hs, _⟩
      have hae0 : ∀ᵐ σ ∂volume, σ ∈ Icc (0 : ℝ) s →
          ‖heatSemigroupReal m (s - σ) (R σ) z‖ ≤ MR := by
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with σ hσ0 hσ
        rw [Real.norm_eq_abs]
        exact norm_heatSemigroupReal_le hm (sub_nonneg.mpr hσ.2) hMR
          (fun w ↦ (h_bdd σ ⟨lt_of_le_of_ne hσ.1 (Ne.symm (by simpa using hσ0)),
            hσ.2.trans hs.2.le⟩ w).2) z
      exact (norm_setIntegral_le_of_norm_le_const_ae' isCompact_Icc.measure_lt_top hae0).trans_eq
        (by rw [Real.volume_real_Icc_of_le hs.1.le, sub_zero])
    · have hp1 : Tendsto (fun p : ℝ × ℝ ↦ p.1) (𝓝[>] 0 ×ˢ 𝓝 y) (𝓝 0) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_fst
      simpa using hp1.const_mul MR
  refine (by simpa using hconv.add hrem : Tendsto _ _ (𝓝 (f y))).congr' ?_
  filter_upwards [Filter.prod_mem_prod hIoo_mem Filter.univ_mem] with ⟨s, z⟩ ⟨hs, _⟩
  exact (classical_to_duhamel_zero hm hs.1 hs.2 ⟨N, hN_null, hN_cont⟩ hv_reg hR_cont hv_init
    hM hMR h_bdd hv_pde z).symm

end Papers.arxiv_2607_12864
