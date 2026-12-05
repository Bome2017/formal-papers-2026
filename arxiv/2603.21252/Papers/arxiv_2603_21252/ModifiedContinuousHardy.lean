module
/-
Source paper attribution (adapted work):
- Title: "A sharp logarithmic condition for the Hardy operator on L^1(0,\infty) and \ell^1"
- Creators: Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- Source: arXiv:2603.21252 (v1), https://arxiv.org/abs/2603.21252v1
- Copyright © 2026 Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
  (see Section 5 disclaimer of warranties).
- Adaptation: AI-generated Lean 4 formalization adapted from the source preprint; modifications
  consist of formalizing definitions, statements, proofs, and statement-discrepancy repairs in
  Lean 4. No endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2603_21252.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modified Continuous Hardy Operator and Logarithmic $L^1(0,\infty)$ Characterization

This module formalizes under standard Lean axioms the basic properties and global $L^1(0,\infty)$
characterization of `modifiedHardyOp`:

1. Smoothness and unit integrability of `hardyPerturbKernel`, together with linearity,
   a.e. congruence, mean-zero perturbation identities, continuity on `(0, ∞)`, and the
   weighted forward/conjugate Hardy splitting of `modifiedHardyOp`.
2. Tonelli identities establishing sufficiency and necessity of logarithmic integrability
   (Theorem 2.3) and qualitative equivalence on the nonnegative $L^1(0,\infty)$ cone
   (Corollary 2.4).
3. The unconditional $L^1(0,\infty)$ upper bound of norm `1`, kernel annihilation of
   `hardyPerturbKernel`, and the quantitative lower-bound inequality in `ℝ`.
-/

public section

namespace Papers.arxiv_2603_21252

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

/-! ### Section 1: Perturbation Kernel and Modified Continuous Hardy Operator -/

/-- `hardyPerturbKernel` is real-analytic (and in particular smooth) on `(0, ∞)`. -/
theorem contDiffOn_hardyPerturbKernel : ContDiffOn ℝ ⊤ hardyPerturbKernel (Ioi 0) := by
  rw [funext hardyPerturbKernel_def]
  exact contDiffOn_const.div ((contDiffOn_const.add contDiffOn_id).pow 2) fun t ht ↦
    (sq_pos_of_pos (by linarith [mem_Ioi.mp ht])).ne'

private lemma hasDerivAt_neg_inv_one_add {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ -((1 + s)⁻¹)) (hardyPerturbKernel t) t := by
  have h1 : 0 < 1 + t := by linarith
  exact (((hasDerivAt_id t).const_add (1 : ℝ)).inv h1.ne').neg.congr_deriv
    (by rw [hardyPerturbKernel_def, id_eq]; ring)

private lemma tendsto_neg_inv_one_add_atTop :
    Tendsto (fun s : ℝ ↦ -((1 + s)⁻¹)) atTop (𝓝 0) := by
  rw [← neg_zero]
  exact (tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)).neg

/-- The perturbation kernel `θ(t) = 1 / (1 + t) ^ 2` is integrable on `(0, ∞)`. -/
theorem integrableOn_hardyPerturbKernel : IntegrableOn hardyPerturbKernel (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun t (ht : 0 ≤ t) ↦ hasDerivAt_neg_inv_one_add (by linarith))
    (fun t _ ↦ hardyPerturbKernel_nonneg t) tendsto_neg_inv_one_add_atTop

/-- The perturbation kernel `θ(t) = 1 / (1 + t) ^ 2` has unit integral on `(0, ∞)`. -/
theorem integral_hardyPerturbKernel : ∫ t in Ioi (0 : ℝ), hardyPerturbKernel t = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t (ht : 0 ≤ t) ↦ hasDerivAt_neg_inv_one_add (by linarith))
    (fun t _ ↦ hardyPerturbKernel_nonneg t) tendsto_neg_inv_one_add_atTop]
  norm_num

/-- On `(0, ∞)`, the averaging Hardy operator maps `hardyPerturbKernel` to `x ↦ 1 / (1 + x)`. -/
@[simp]
theorem hardyAvgOp_hardyPerturbKernel {x : ℝ} (hx : 0 < x) :
    hardyAvgOp hardyPerturbKernel x = 1 / (1 + x) := by
  have hint : IntervalIntegrable hardyPerturbKernel volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr
      (integrableOn_hardyPerturbKernel.mono_set Ioc_subset_Ioi_self)
  have hH : hardyOp hardyPerturbKernel x = x / (1 + x) := by
    rw [hardyOp_def, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_neg_inv_one_add (by rw [uIcc_of_le hx.le] at ht; linarith [ht.1]))
        hint]
    have hx1 : 1 + x ≠ 0 := by linarith
    field_simp [hx1]; ring
  rw [hardyAvgOp_def, hH]
  have hx1 : 1 + x ≠ 0 := by linarith
  field_simp [hx.ne', hx1]

private lemma hardyAvgOp_add_of_integrableOn {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (x : ℝ) :
    hardyAvgOp (fun t ↦ f t + g t) x = hardyAvgOp f x + hardyAvgOp g x := by
  by_cases hx : x ≤ 0
  · simp [hardyAvgOp_of_nonpos _ hx]
  · push Not at hx
    rw [hardyAvgOp_def, hardyAvgOp_def, hardyAvgOp_def, hardyOp_def, hardyOp_def, hardyOp_def,
      integral_add (hf.mono_set Ioo_subset_Ioi_self) (hg.mono_set Ioo_subset_Ioi_self), mul_add]

/-- `modifiedHardyOp` is additive on `L^1(0, ∞)`. -/
theorem modifiedHardyOp_add {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (x : ℝ) :
    modifiedHardyOp (fun t ↦ f t + g t) x = modifiedHardyOp f x + modifiedHardyOp g x := by
  rw [modifiedHardyOp_def, hardyAvgOp_add_of_integrableOn hf hg, integral_add hf hg,
    modifiedHardyOp_def, modifiedHardyOp_def]; ring

/-- `modifiedHardyOp` preserves subtraction on `L^1(0, ∞)`. -/
theorem modifiedHardyOp_sub {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (x : ℝ) :
    modifiedHardyOp (fun t ↦ f t - g t) x = modifiedHardyOp f x - modifiedHardyOp g x := by
  have hsub : (fun t ↦ f t - g t) = fun t ↦ f t + (-1 : ℝ) * g t := by ext t; ring
  rw [hsub, modifiedHardyOp_add hf (hg.const_mul (-1)), modifiedHardyOp_const_mul]; ring

/-- `modifiedHardyOp` depends only on the equivalence class of `f` almost everywhere on
`(0, ∞)`. -/
theorem modifiedHardyOp_congr_ae {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) (x : ℝ) :
    modifiedHardyOp f x = modifiedHardyOp g x := by
  have hQ : hardyAvgOp f x = hardyAvgOp g x := by
    by_cases hx : x ≤ 0
    · simp [hardyAvgOp_of_nonpos _ hx]
    · push Not at hx
      rw [hardyAvgOp_def, hardyAvgOp_def, hardyOp_def, hardyOp_def,
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hfg)]
  rw [modifiedHardyOp_def, modifiedHardyOp_def, hQ, integral_congr_ae hfg]

/-- When `f` has total integral zero on `(0, ∞)`, `modifiedHardyOp f` coincides with
`hardyAvgOp f`. -/
theorem modifiedHardyOp_eq_hardyAvgOp_of_integral_eq_zero {f : ℝ → ℝ}
    (h0 : ∫ t in Ioi (0 : ℝ), f t = 0) (x : ℝ) :
    modifiedHardyOp f x = hardyAvgOp f x := by simp [modifiedHardyOp_def, h0]

/-- If `f` is integrable on `(0, ∞)`, then its unit-integral perturbation
`t ↦ f t - hardyPerturbKernel t * ∫ s in (0, ∞), f s` is integrable on `(0, ∞)`. -/
theorem integrableOn_sub_hardyPerturbKernel_mul_integral {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun t ↦ f t - hardyPerturbKernel t * ∫ s in Ioi (0 : ℝ), f s) (Ioi 0) :=
  hf.sub (integrableOn_hardyPerturbKernel.mul_const _)

/-- For `f ∈ L^1(0, ∞)`, the perturbed function
`t ↦ f t - hardyPerturbKernel t * ∫ s in (0, ∞), f s` has mean zero on `(0, ∞)`. -/
theorem integral_sub_hardyPerturbKernel_mul_integral {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), (f t - hardyPerturbKernel t * ∫ s in Ioi (0 : ℝ), f s) = 0 := by
  rw [integral_sub hf (integrableOn_hardyPerturbKernel.mul_const _), integral_mul_const,
    integral_hardyPerturbKernel, one_mul, sub_self]

/-- On `(0, ∞)`, `modifiedHardyOp f` equals the averaging Hardy operator applied to the mean-zero
perturbation `t ↦ f t - hardyPerturbKernel t * ∫ s in (0, ∞), f s`. -/
theorem modifiedHardyOp_eq_hardyAvgOp_sub {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    modifiedHardyOp f x =
      hardyAvgOp (fun t ↦ f t - hardyPerturbKernel t * ∫ s in Ioi (0 : ℝ), f s) x := by
  set c : ℝ := ∫ s in Ioi (0 : ℝ), f s
  have heq : (fun t ↦ f t - hardyPerturbKernel t * c) =
      fun t ↦ f t + (-c) * hardyPerturbKernel t := by ext t; ring
  rw [heq, hardyAvgOp_add_of_integrableOn hf (integrableOn_hardyPerturbKernel.const_mul (-c)),
    hardyAvgOp_const_mul, hardyAvgOp_hardyPerturbKernel hx, modifiedHardyOp_def]; ring

/-- For `f ∈ L^1(0, ∞)`, `modifiedHardyOp f` is continuous on `(0, ∞)`. -/
theorem continuousOn_modifiedHardyOp_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    ContinuousOn (modifiedHardyOp f) (Ioi 0) := by
  rw [funext (modifiedHardyOp_def f)]
  refine (continuousOn_hardyAvgOp_Ioi fun x _ ↦ hf.mono_set Ioo_subset_Ioi_self).sub ?_
  exact (continuousOn_const.div (Continuous.continuousOn (by fun_prop))
    fun x (hx : 0 < x) ↦ by linarith).mul continuousOn_const

/-- For `f ∈ L^1(0, ∞)`, `modifiedHardyOp f` is almost everywhere strongly measurable on
`(0, ∞)`. -/
theorem aestronglyMeasurable_modifiedHardyOp_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    AEStronglyMeasurable (modifiedHardyOp f) (volume.restrict (Ioi 0)) :=
  (continuousOn_modifiedHardyOp_Ioi hf).aestronglyMeasurable measurableSet_Ioi

/-- For `f ∈ L^1(0, ∞)`, `modifiedHardyOp f` is almost everywhere measurable on `(0, ∞)`. -/
theorem aemeasurable_modifiedHardyOp_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    AEMeasurable (modifiedHardyOp f) (volume.restrict (Ioi 0)) :=
  (aestronglyMeasurable_modifiedHardyOp_Ioi hf).aemeasurable

/-- Splitting identity for `modifiedHardyOp f` on `(0, ∞)` into weighted forward and conjugate
Hardy operators:
`modifiedHardyOp f x = (1 / x - 1 / (x + 1)) * hardyOp f x - (1 / (x + 1)) * conjHardyOp f x`. -/
theorem modifiedHardyOp_eq_split {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    modifiedHardyOp f x =
      (1 / x - 1 / (x + 1)) * hardyOp f x - (1 / (x + 1)) * conjHardyOp f x := by
  have hunion : ∫ t in Ioi (0 : ℝ), f t = hardyOp f x + conjHardyOp f x := by
    rw [← Ioc_union_Ioi_eq_Ioi hx.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hx.le)),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← hardyOp_def, ← conjHardyOp_def]
  rw [modifiedHardyOp_def, hardyAvgOp_def, hunion, show 1 + x = x + 1 by ring, one_div x]; ring

/-! ### Section 2: Tonelli Identities, Sufficiency, and Necessity -/

private lemma log_weight_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ Real.log (1 + 1 / t) + Real.log (1 + t) := by
  simpa only [hardyLogWeight_def] using hardyLogWeight_nonneg ht

private lemma aestronglyMeasurable_log_weight :
    AEStronglyMeasurable (fun t : ℝ ↦ Real.log (1 + 1 / t) + Real.log (1 + t))
      (volume.restrict (Ioi 0)) := by
  simpa only [funext hardyLogWeight_def] using aestronglyMeasurable_hardyLogWeight_Ioi

private lemma hasDerivAt_log_div_add_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ Real.log (s / (s + 1))) (1 / x - 1 / (x + 1)) x := by
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (x + 1)) x :=
    ((Real.hasDerivAt_log (by linarith : 1 + x ≠ 0)).comp x
      ((hasDerivAt_id x).const_add (1 : ℝ))).congr_deriv (by ring)
  have hcongr : (fun s : ℝ ↦ Real.log s - Real.log (1 + s)) =ᶠ[𝓝 x]
      fun s : ℝ ↦ Real.log (s / (s + 1)) := by
    filter_upwards [Ioi_mem_nhds hx] with s (hs : 0 < s)
    rw [Real.log_div hs.ne' (by linarith), add_comm 1 s]
  exact (((Real.hasDerivAt_log hx.ne').sub hd2).congr_of_eventuallyEq hcongr.symm).congr_deriv
    (by simp [one_div])

private lemma tendsto_log_div_add_one_atTop :
    Tendsto (fun s : ℝ ↦ Real.log (s / (s + 1))) atTop (𝓝 0) := by
  have hrat : Tendsto (fun s : ℝ ↦ 1 - (s + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_id))
  rw [sub_zero] at hrat
  have hcongr : (fun s : ℝ ↦ 1 - (s + 1)⁻¹) =ᶠ[atTop] fun s : ℝ ↦ s / (s + 1) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    have hs1 : s + 1 ≠ 0 := by linarith [mem_Ioi.mp hs]
    field_simp [hs1]; ring
  rw [← Real.log_one]
  exact (Real.continuousAt_log one_ne_zero).tendsto.comp (hrat.congr' hcongr)

private lemma lintegral_Ioi_sub_inv_eq {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (1 / x - 1 / (x + 1)) =
      ENNReal.ofReal (Real.log (1 + 1 / a)) := by
  have hnn : ∀ x ∈ Ioi a, 0 ≤ 1 / x - 1 / (x + 1) := fun x hx ↦
    sub_nonneg.mpr (one_div_le_one_div_of_le (ha.trans hx) (by linarith))
  have hint : IntegrableOn (fun x : ℝ ↦ 1 / x - 1 / (x + 1)) (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x (hx : a ≤ x) ↦ hasDerivAt_log_div_add_one (ha.trans_le hx))
      hnn tendsto_log_div_add_one_atTop
  have heval : ∫ x in Ioi a, (1 / x - 1 / (x + 1)) = Real.log (1 + 1 / a) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x (hx : a ≤ x) ↦ hasDerivAt_log_div_add_one (ha.trans_le hx))
      hnn tendsto_log_div_add_one_atTop, zero_sub, ← Real.log_inv, inv_div,
      show (a + 1) / a = 1 + 1 / a by field_simp [ha.ne']]
  rw [← heval, ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]

private lemma lintegral_Ioo_inv_add_one_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (1 / (x + 1)) =
      ENNReal.ofReal (Real.log (1 + b) - Real.log (1 + a)) := by
  have hint_Ioc : IntegrableOn (fun x : ℝ ↦ 1 / (x + 1)) (Ioc a b) :=
    (continuousOn_const.div (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ by linarith [hx.1]).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (x + 1)) x := by
    intro x hx; rw [uIcc_of_le hab] at hx
    exact ((Real.hasDerivAt_log (by linarith [hx.1] : 1 + x ≠ 0)).comp x
      ((hasDerivAt_id x).const_add (1 : ℝ))).congr_deriv (by ring)
  have heval : ∫ x in Ioo a b, (1 / (x + 1)) = Real.log (1 + b) - Real.log (1 + a) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint_Ioc)]
  rw [← heval, ofReal_integral_eq_lintegral_ofReal (hint_Ioc.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      have : 0 ≤ x := ha.trans hx.1.le; positivity)]

private lemma lintegral_Ioi_sub_inv_mul_eHardyOp (c : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi c, ENNReal.ofReal (1 / x - 1 / (x + 1)) * eHardyOp g x =
      ∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + 1 / max c t)) := by
  let g' : ℝ → ℝ≥0∞ := hg.mk g
  have hg'_m : Measurable g' := hg.measurable_mk
  have hRHS_congr : ∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + 1 / max c t)) =
      ∫⁻ t in Ioi (0 : ℝ), g' t * ENNReal.ofReal (Real.log (1 + 1 / max c t)) :=
    lintegral_congr_ae (hg.ae_eq_mk.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (fun x _ ↦ by rw [eHardyOp_congr_ae hg.ae_eq_mk]), hRHS_congr]
  let K : ℝ → ℝ → ℝ≥0∞ := fun x t ↦ {p : ℝ × ℝ | p.2 < p.1}.indicator
    (fun p ↦ ENNReal.ofReal (1 / p.1 - 1 / (p.1 + 1)) * g' p.2) (x, t)
  have hm_w : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 / x - 1 / (x + 1)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_id).sub
      (measurable_const.div (measurable_id.add measurable_const)))
  have hK_m : Measurable (Function.uncurry K) := ((hm_w.comp measurable_fst).mul
    (hg'_m.comp measurable_snd)).indicator (measurableSet_lt measurable_snd measurable_fst)
  have h1 : ∀ x ∈ Ioi c,
      ENNReal.ofReal (1 / x - 1 / (x + 1)) * eHardyOp g' x = ∫⁻ t in Ioi (0 : ℝ), K x t := by
    intro x _
    have hind : (fun t ↦ K x t) =
        (Iio x).indicator (fun t ↦ ENNReal.ofReal (1 / x - 1 / (x + 1)) * g' t) := by
      ext t; by_cases htx : t < x <;> simp [K, htx]
    rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio, lintegral_const_mul _ hg'_m, eHardyOp_def]
  have h2 : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x in Ioi c, K x t = g' t * ENNReal.ofReal (Real.log (1 + 1 / max c t)) := by
    intro t (ht : 0 < t)
    have hind : (fun x ↦ K x t) =
        (Ioi t).indicator (fun x ↦ ENNReal.ofReal (1 / x - 1 / (x + 1)) * g' t) := by
      ext x; by_cases htx : t < x <;> simp [K, htx]
    have hinter : Ioi t ∩ Ioi c = Ioi (max c t) := by ext x; simp [max_lt_iff, and_comm]
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hinter, lintegral_mul_const _ hm_w, lintegral_Ioi_sub_inv_eq (lt_max_of_lt_right ht),
      mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_lintegral_swap hK_m.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi h2]

private lemma lintegral_Ioi_inv_add_one_mul_eConjHardyOp {c : ℝ} (hc : 0 ≤ c) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi c, ENNReal.ofReal (1 / (x + 1)) * eConjHardyOp g x =
      ∫⁻ t in Ioi c, g t * ENNReal.ofReal (Real.log (1 + t) - Real.log (1 + c)) := by
  let g' : ℝ → ℝ≥0∞ := hg.mk g
  have hg'_m : Measurable g' := hg.measurable_mk
  have hae_c : g =ᵐ[volume.restrict (Ioi c)] g' :=
    ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hc) hg.ae_eq_mk
  have hRHS_congr : ∫⁻ t in Ioi c, g t * ENNReal.ofReal (Real.log (1 + t) - Real.log (1 + c)) =
      ∫⁻ t in Ioi c, g' t * ENNReal.ofReal (Real.log (1 + t) - Real.log (1 + c)) :=
    lintegral_congr_ae (hae_c.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (fun x hx ↦ by rw [eConjHardyOp_congr_ae hg.ae_eq_mk (hc.trans hx.le)]), hRHS_congr]
  let G : ℝ → ℝ → ℝ≥0∞ := fun x t ↦ {p : ℝ × ℝ | p.1 < p.2}.indicator
    (fun p ↦ ENNReal.ofReal (1 / (p.1 + 1)) * g' p.2) (x, t)
  have hm_w : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 / (x + 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.add measurable_const))
  have hG_m : Measurable (Function.uncurry G) := ((hm_w.comp measurable_fst).mul
    (hg'_m.comp measurable_snd)).indicator (measurableSet_lt measurable_fst measurable_snd)
  have h1 : ∀ x ∈ Ioi c,
      ENNReal.ofReal (1 / (x + 1)) * eConjHardyOp g' x = ∫⁻ t in Ioi c, G x t := by
    intro x hx
    have hind : (fun t ↦ G x t) =
        (Ioi x).indicator (fun t ↦ ENNReal.ofReal (1 / (x + 1)) * g' t) := by
      ext t; by_cases hxt : x < t <;> simp [G, hxt]
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hx.le), lintegral_const_mul _ hg'_m, eConjHardyOp_def]
  have h2 : ∀ t ∈ Ioi c,
      ∫⁻ x in Ioi c, G x t = g' t * ENNReal.ofReal (Real.log (1 + t) - Real.log (1 + c)) := by
    intro t (ht : c < t)
    have hind : (fun x ↦ G x t) =
        (Iio t).indicator (fun x ↦ ENNReal.ofReal (1 / (x + 1)) * g' t) := by
      ext x; by_cases hxt : x < t <;> simp [G, hxt]
    rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_mul_const _ hm_w, lintegral_Ioo_inv_add_one_eq hc ht.le, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_lintegral_swap hG_m.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi h2]

private lemma lintegral_enorm_modifiedHardyOp_le {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    ∫⁻ x in Ioi (0 : ℝ), ‖modifiedHardyOp f x‖ₑ ≤
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (|f t| * (Real.log (1 + 1 / t) + Real.log (1 + t))) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ ‖f t‖ₑ
  have hg : AEMeasurable g (volume.restrict (Ioi 0)) := hf.aestronglyMeasurable.eNorm
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ‖modifiedHardyOp f x‖ₑ ≤
      ENNReal.ofReal (1 / x - 1 / (x + 1)) * eHardyOp g x +
        ENNReal.ofReal (1 / (x + 1)) * eConjHardyOp g x := by
    intro x (hx : 0 < x)
    have hnn1 : 0 ≤ 1 / x - 1 / (x + 1) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hx (by linarith))
    have hnn2 : 0 ≤ 1 / (x + 1) := by positivity
    rw [modifiedHardyOp_eq_split hf hx]
    calc ‖(1 / x - 1 / (x + 1)) * hardyOp f x - (1 / (x + 1)) * conjHardyOp f x‖ₑ
        ≤ ‖(1 / x - 1 / (x + 1)) * hardyOp f x‖ₑ + ‖(1 / (x + 1)) * conjHardyOp f x‖ₑ :=
          eNorm_sub_le
      _ = ENNReal.ofReal (1 / x - 1 / (x + 1)) * ‖hardyOp f x‖ₑ +
            ENNReal.ofReal (1 / (x + 1)) * ‖conjHardyOp f x‖ₑ := by
          rw [eNorm_mul, eNorm_mul, Real.eNorm_of_nonneg hnn1, Real.eNorm_of_nonneg hnn2]
      _ ≤ ENNReal.ofReal (1 / x - 1 / (x + 1)) * eHardyOp g x +
            ENNReal.ofReal (1 / (x + 1)) * eConjHardyOp g x := by
          gcongr; exacts [enorm_hardyOp_le_eHardyOp_enorm f x,
            enorm_conjHardyOp_le_eConjHardyOp_enorm f x]
  have hm1 : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 / x - 1 / (x + 1)) * eHardyOp g x :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_id).sub
      (measurable_const.div (measurable_id.add measurable_const)))).mul (measurable_eHardyOp g)
  have hm_left : AEMeasurable (fun t : ℝ ↦ g t * ENNReal.ofReal (Real.log (1 + 1 / max 0 t)))
      (volume.restrict (Ioi 0)) :=
    hg.mul (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
      (measurable_const.add (measurable_const.div
        (measurable_const.max measurable_id))))).aemeasurable
  calc ∫⁻ x in Ioi (0 : ℝ), ‖modifiedHardyOp f x‖ₑ
      ≤ ∫⁻ x in Ioi (0 : ℝ), (ENNReal.ofReal (1 / x - 1 / (x + 1)) * eHardyOp g x +
          ENNReal.ofReal (1 / (x + 1)) * eConjHardyOp g x) :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)
    _ = (∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + 1 / max 0 t))) +
          (∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + t) - Real.log (1 + 0))) := by
        rw [lintegral_add_left hm1 _, lintegral_Ioi_sub_inv_mul_eHardyOp 0 hg,
          lintegral_Ioi_inv_add_one_mul_eConjHardyOp le_rfl hg]
    _ = ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (|f t| * (Real.log (1 + 1 / t) + Real.log (1 + t))) := by
        rw [← lintegral_add_left' hm_left]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [max_eq_right ht.le, add_zero, Real.log_one, sub_zero, ← mul_add,
          ← ENNReal.ofReal_add (Real.log_nonneg (by linarith [one_div_pos.mpr ht]))
            (Real.log_nonneg (by linarith)),
          show g t = ENNReal.ofReal |f t| from Real.eNorm_eq_ofReal_abs (f t),
          ENNReal.ofReal_mul (abs_nonneg _)]

/-- **Sufficiency of the logarithmic integrability condition**: if `f ∈ L^1(0, ∞)` satisfies
`∫_0^∞ |f(t)| [ln(1 + 1/t) + ln(1 + t)] dt < ∞`, then `modifiedHardyOp f ∈ L^1(0, ∞)`. -/
theorem integrableOn_modifiedHardyOp_of_log_integrable {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hlog : IntegrableOn (fun t ↦ |f t| * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0)) :
    IntegrableOn (modifiedHardyOp f) (Ioi 0) := by
  refine ⟨aestronglyMeasurable_modifiedHardyOp_Ioi hf, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_enorm_modifiedHardyOp_le hf).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hlog (ae_restrict_of_forall_mem measurableSet_Ioi
    fun _ ht ↦ mul_nonneg (abs_nonneg _) (log_weight_nonneg ht))]
  exact ENNReal.ofReal_lt_top

/-- `hardyLogWeight` formulation of sufficiency for `IntegrableOn (modifiedHardyOp f) (Ioi 0)`. -/
theorem integrableOn_modifiedHardyOp_of_hardyLogWeight {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hlog : IntegrableOn (fun t ↦ |f t| * hardyLogWeight t) (Ioi 0)) :
    IntegrableOn (modifiedHardyOp f) (Ioi 0) := by
  simp only [hardyLogWeight_def] at hlog
  exact integrableOn_modifiedHardyOp_of_log_integrable hf hlog

/-- Combined-logarithm `ln(2 + t + 1 / t)` formulation of sufficiency for
`IntegrableOn (modifiedHardyOp f) (Ioi 0)`. -/
theorem integrableOn_modifiedHardyOp_of_log_two_add {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hlog : IntegrableOn (fun t ↦ |f t| * Real.log (2 + t + 1 / t)) (Ioi 0)) :
    IntegrableOn (modifiedHardyOp f) (Ioi 0) :=
  integrableOn_modifiedHardyOp_of_log_integrable hf
    (hlog.congr_fun (fun t ht ↦ by dsimp only; rw [← hardyLogWeight_eq_log ht, hardyLogWeight_def])
      measurableSet_Ioi)

private lemma lintegral_Ioi_sub_inv_mul_hardyOp_eq {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
    ∫⁻ x in Ioi c, ENNReal.ofReal ((1 / x - 1 / (x + 1)) * hardyOp f x) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) * ENNReal.ofReal (Real.log (1 + 1 / max c t)) := by
  have hg : AEMeasurable (fun t ↦ ENNReal.ofReal (f t)) (volume.restrict (Ioi 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable
  rw [← lintegral_Ioi_sub_inv_mul_eHardyOp c hg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : c < x) ↦ ?_
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr (one_div_le_one_div_of_le (hc.trans_lt hx) (by linarith))),
    hardyOp_def, eHardyOp_def, ofReal_integral_eq_lintegral_ofReal (hf.mono_set Ioo_subset_Ioi_self)
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf_nn)]

private lemma lintegral_Ioi_inv_add_one_mul_conjHardyOp_eq {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
    ∫⁻ x in Ioi c, ENNReal.ofReal ((1 / (x + 1)) * conjHardyOp f x) =
      ∫⁻ t in Ioi c,
        ENNReal.ofReal (f t) * ENNReal.ofReal (Real.log (1 + t) - Real.log (1 + c)) := by
  have hg : AEMeasurable (fun t ↦ ENNReal.ofReal (f t)) (volume.restrict (Ioi 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable
  rw [← lintegral_Ioi_inv_add_one_mul_eConjHardyOp hc hg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : c < x) ↦ ?_
  have hx0 : 0 < x := hc.trans_lt hx
  rw [ENNReal.ofReal_mul (by positivity), conjHardyOp_def, eConjHardyOp_def,
    ofReal_integral_eq_lintegral_ofReal (hf.mono_set (Ioi_subset_Ioi hx0.le))
      (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx0.le) hf_nn)]

/-- Quantitative `ℝ≥0∞` bound on `ln(1 + t)` for a.e.-nonnegative `f ∈ L^1(0, ∞)`. -/
private lemma lintegral_mul_log_one_add_le_of_ae_nonneg {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) * ENNReal.ofReal (Real.log (1 + t)) ≤
      (∫⁻ x in Ioi (0 : ℝ), ‖modifiedHardyOp f x‖ₑ) +
        ENNReal.ofReal (2 * Real.log 2) * (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t)) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (f t)
  have hg : AEMeasurable g (volume.restrict (Ioi 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable
  set M : ℝ≥0∞ := ∫⁻ x in Ioi (0 : ℝ), ‖modifiedHardyOp f x‖ₑ
  set F : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), g t
  have hJ1_tail : ∫⁻ x in Ioi (1 : ℝ),
      ENNReal.ofReal ((1 / x - 1 / (x + 1)) * hardyOp f x) ≤ ENNReal.ofReal (Real.log 2) * F := by
    rw [lintegral_Ioi_sub_inv_mul_hardyOp_eq zero_le_one hf hf_nn]
    calc ∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + 1 / max 1 t))
        ≤ ∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log 2) := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t _ ↦ ?_)
          have hmax : (1 : ℝ) ≤ max 1 t := le_max_left 1 t
          have hpos : 0 < 1 + 1 / max 1 t := by positivity
          gcongr; linarith [div_le_one_of_le₀ hmax (zero_le_one.trans hmax)]
      _ = ENNReal.ofReal (Real.log 2) * F := by rw [lintegral_mul_const'' _ hg, mul_comm]
  have hJ2_tail : ∫⁻ x in Ioi (1 : ℝ),
      ENNReal.ofReal ((1 / (x + 1)) * conjHardyOp f x) ≤ M + ENNReal.ofReal (Real.log 2) * F := by
    have hpt : ∀ x ∈ Ioi (1 : ℝ), ENNReal.ofReal ((1 / (x + 1)) * conjHardyOp f x) ≤
        ‖modifiedHardyOp f x‖ₑ + ENNReal.ofReal ((1 / x - 1 / (x + 1)) * hardyOp f x) := by
      intro x (hx : 1 < x)
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hH_nn : 0 ≤ hardyOp f x := by
        rw [hardyOp_def]
        exact setIntegral_nonneg_of_ae_restrict
          (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf_nn)
      have hsplit := modifiedHardyOp_eq_split hf hx0
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg
        (sub_nonneg.mpr (one_div_le_one_div_of_le hx0 (by linarith))) hH_nn)]
      exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (modifiedHardyOp f x)])
    have hm_H : AEMeasurable (fun x ↦ ‖modifiedHardyOp f x‖ₑ) (volume.restrict (Ioi 1)) :=
      ((aestronglyMeasurable_modifiedHardyOp_Ioi hf).mono_measure
        (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)).eNorm
    calc ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((1 / (x + 1)) * conjHardyOp f x)
        ≤ ∫⁻ x in Ioi (1 : ℝ), (‖modifiedHardyOp f x‖ₑ +
            ENNReal.ofReal ((1 / x - 1 / (x + 1)) * hardyOp f x)) :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)
      _ = (∫⁻ x in Ioi (1 : ℝ), ‖modifiedHardyOp f x‖ₑ) +
            ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((1 / x - 1 / (x + 1)) * hardyOp f x) :=
          lintegral_add_left' hm_H _
      _ ≤ M + ENNReal.ofReal (Real.log 2) * F :=
          add_le_add (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)) hJ1_tail
  have hton1 : ∫⁻ t in Ioi (1 : ℝ), g t * ENNReal.ofReal (Real.log (1 + t) - Real.log 2) =
      ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((1 / (x + 1)) * conjHardyOp f x) := by
    have h := lintegral_Ioi_inv_add_one_mul_conjHardyOp_eq zero_le_one hf hf_nn
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h; exact h.symm
  have hpt : ∀ t ∈ Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + t)) ≤
      (Ioi (1 : ℝ)).indicator (fun s ↦ g s * ENNReal.ofReal (Real.log (1 + s) - Real.log 2)) t +
        g t * ENNReal.ofReal (Real.log 2) := by
    intro t (ht : 0 < t)
    by_cases ht1 : 1 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht1), ← mul_add,
        ← ENNReal.ofReal_add (sub_nonneg.mpr (Real.log_le_log zero_lt_two (by linarith)))
          (Real.log_nonneg one_le_two), sub_add_cancel]
    · rw [indicator_of_notMem ht1, zero_add]; push Not at ht1
      have h1t : 0 < 1 + t := by linarith
      gcongr; linarith
  have hm_ind : AEMeasurable
      ((Ioi (1 : ℝ)).indicator (fun s ↦ g s * ENNReal.ofReal (Real.log (1 + s) - Real.log 2)))
      (volume.restrict (Ioi 0)) :=
    (hg.mul (ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp
      (measurable_const.add measurable_id)).sub measurable_const)).aemeasurable).indicator
      measurableSet_Ioi
  calc ∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + t))
      ≤ ∫⁻ t in Ioi (0 : ℝ), ((Ioi (1 : ℝ)).indicator
          (fun s ↦ g s * ENNReal.ofReal (Real.log (1 + s) - Real.log 2)) t +
          g t * ENNReal.ofReal (Real.log 2)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)
    _ = (∫⁻ t in Ioi (1 : ℝ), g t * ENNReal.ofReal (Real.log (1 + t) - Real.log 2)) +
          ENNReal.ofReal (Real.log 2) * F := by
        rw [lintegral_add_left' hm_ind, setLIntegral_indicator measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one), lintegral_mul_const'' _ hg, mul_comm]
    _ ≤ (M + ENNReal.ofReal (Real.log 2) * F) + ENNReal.ofReal (Real.log 2) * F := by
        rw [hton1]; exact add_le_add_left hJ2_tail _
    _ = M + ENNReal.ofReal (2 * Real.log 2) * F := by
        rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (Real.log_nonneg one_le_two)
          (Real.log_nonneg one_le_two), two_mul]

/-- Quantitative `ℝ≥0∞` core estimate for necessity on almost-everywhere nonnegative functions. -/
private lemma lintegral_mul_log_le_of_ae_nonneg {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) ≤
      3 * (∫⁻ x in Ioi (0 : ℝ), ‖modifiedHardyOp f x‖ₑ) +
        ENNReal.ofReal (4 * Real.log 2) * (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t)) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (f t)
  have hg : AEMeasurable g (volume.restrict (Ioi 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable
  set M : ℝ≥0∞ := ∫⁻ x in Ioi (0 : ℝ), ‖modifiedHardyOp f x‖ₑ
  set F : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), g t
  have hlog_large : ∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + t)) ≤
      M + ENNReal.ofReal (2 * Real.log 2) * F :=
    lintegral_mul_log_one_add_le_of_ae_nonneg hf hf_nn
  have hJ2_full : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 / (x + 1)) * conjHardyOp f x) ≤
      M + ENNReal.ofReal (2 * Real.log 2) * F := by
    rw [lintegral_Ioi_inv_add_one_mul_conjHardyOp_eq le_rfl hf hf_nn]
    simpa [add_zero, Real.log_one, sub_zero] using hlog_large
  have hlog_small : ∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + 1 / t)) ≤
      2 * M + ENNReal.ofReal (2 * Real.log 2) * F := by
    have hton0 : ∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + 1 / t)) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 / x - 1 / (x + 1)) * hardyOp f x) := by
      rw [lintegral_Ioi_sub_inv_mul_hardyOp_eq le_rfl hf hf_nn]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by rw [max_eq_right ht.le]
    have hpt : ∀ x ∈ Ioi (0 : ℝ),
        ENNReal.ofReal ((1 / x - 1 / (x + 1)) * hardyOp f x) ≤
          ‖modifiedHardyOp f x‖ₑ + ENNReal.ofReal ((1 / (x + 1)) * conjHardyOp f x) := by
      intro x (hx : 0 < x)
      have hHs_nn : 0 ≤ conjHardyOp f x := by
        rw [conjHardyOp_def]
        exact setIntegral_nonneg_of_ae_restrict
          (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx.le) hf_nn)
      have hsplit := modifiedHardyOp_eq_split hf hx
      rw [Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg (by positivity) hHs_nn)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (modifiedHardyOp f x)])
    rw [hton0]
    calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 / x - 1 / (x + 1)) * hardyOp f x)
        ≤ ∫⁻ x in Ioi (0 : ℝ),
            (‖modifiedHardyOp f x‖ₑ + ENNReal.ofReal ((1 / (x + 1)) * conjHardyOp f x)) :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)
      _ = M + ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 / (x + 1)) * conjHardyOp f x) :=
          lintegral_add_left' (aestronglyMeasurable_modifiedHardyOp_Ioi hf).eNorm _
      _ ≤ M + (M + ENNReal.ofReal (2 * Real.log 2) * F) := add_le_add_right hJ2_full M
      _ = 2 * M + ENNReal.ofReal (2 * Real.log 2) * F := by rw [← add_assoc, ← two_mul]
  have hm_s : AEMeasurable (fun t ↦ g t * ENNReal.ofReal (Real.log (1 + 1 / t)))
      (volume.restrict (Ioi 0)) :=
    hg.mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_log.comp (measurable_const.add (measurable_const.div measurable_id)))
      ).aemeasurable
  have hlhs : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) =
        (∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + 1 / t))) +
          (∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + t))) := by
    rw [← lintegral_add_left' hm_s]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_nn, ae_restrict_mem measurableSet_Ioi] with t hft (ht : 0 < t)
    have hft0 : 0 ≤ f t := hft
    rw [ENNReal.ofReal_mul hft0, ENNReal.ofReal_add
      (Real.log_nonneg (by linarith [one_div_pos.mpr ht])) (Real.log_nonneg (by linarith)),
      mul_add]
  rw [hlhs]
  have h2nn : 0 ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_nonneg one_le_two)
  calc (∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + 1 / t))) +
        (∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (Real.log (1 + t)))
      ≤ (2 * M + ENNReal.ofReal (2 * Real.log 2) * F) +
          (M + ENNReal.ofReal (2 * Real.log 2) * F) := add_le_add hlog_small hlog_large
    _ = 3 * M + ENNReal.ofReal (4 * Real.log 2) * F := by
        rw [add_add_add_comm, show (2 : ℝ≥0∞) * M + M = 3 * M by
            rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, one_mul],
          ← add_mul, ← ENNReal.ofReal_add h2nn h2nn]
        ring_nf

/-- **Necessity of the logarithmic integrability condition (a.e.-nonnegative form)**:
if `f ∈ L^1(0, ∞)` satisfies `0 ≤ f` almost everywhere on `(0, ∞)` and
`modifiedHardyOp f ∈ L^1(0, ∞)`, then
`∫_0^∞ |f(t)| [ln(1 + 1/t) + ln(1 + t)] dt < ∞`. -/
theorem integrableOn_mul_log_of_integrableOn_modifiedHardyOp_ae {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f)
    (hHf : IntegrableOn (modifiedHardyOp f) (Ioi 0)) :
    IntegrableOn (fun t ↦ |f t| * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) := by
  refine ⟨hf.aestronglyMeasurable.norm.mul aestronglyMeasurable_log_weight, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ t in Ioi (0 : ℝ), ‖|f t| * (Real.log (1 + 1 / t) + Real.log (1 + t))‖ₑ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf_nn, ae_restrict_mem measurableSet_Ioi] with t hft (ht : 0 < t)
    have hft0 : 0 ≤ f t := hft
    rw [abs_of_nonneg hft0, Real.eNorm_eq_ofReal (mul_nonneg hft0 (log_weight_nonneg ht))]
  rw [hcongr]
  have hF_lt : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf hf_nn]; exact ENNReal.ofReal_lt_top
  exact (lintegral_mul_log_le_of_ae_nonneg hf hf_nn).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hHf.2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_lt⟩)

/-- **Necessity of the logarithmic integrability condition**:
if `f ∈ L^1(0, ∞)` is nonnegative on `(0, ∞)` and `modifiedHardyOp f ∈ L^1(0, ∞)`, then
`∫_0^∞ |f(t)| [ln(1 + 1/t) + ln(1 + t)] dt < ∞`. -/
theorem integrableOn_mul_log_of_integrableOn_modifiedHardyOp {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hHf : IntegrableOn (modifiedHardyOp f) (Ioi 0)) :
    IntegrableOn (fun t ↦ |f t| * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) :=
  integrableOn_mul_log_of_integrableOn_modifiedHardyOp_ae hf
    (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn) hHf

/-- `hardyLogWeight` formulation of necessity for nonnegative `f ∈ L^1(0, ∞)`. -/
theorem integrableOn_mul_hardyLogWeight_of_integrableOn_modifiedHardyOp {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hHf : IntegrableOn (modifiedHardyOp f) (Ioi 0)) :
    IntegrableOn (fun t ↦ f t * hardyLogWeight t) (Ioi 0) :=
  (integrableOn_mul_log_of_integrableOn_modifiedHardyOp hf hf_nn hHf).congr_fun
    (fun t ht ↦ by dsimp only; rw [abs_of_nonneg (hf_nn t ht), hardyLogWeight_def])
    measurableSet_Ioi

/-! ### Section 3: Qualitative Equivalence, `L^1` Upper Bound, and Quantitative Estimate -/

/-- **Qualitative `L^1(0, ∞)` characterization (a.e.-nonnegative form)**:
for `f ∈ L^1(0, ∞)` with `0 ≤ f` a.e. on `(0, ∞)`, `modifiedHardyOp f ∈ L^1(0, ∞)` if and only if
`t ↦ f t * (ln(1 + 1 / t) + ln(1 + t))` is integrable on `(0, ∞)`. -/
theorem integrableOn_modifiedHardyOp_iff_ae {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
    IntegrableOn (modifiedHardyOp f) (Ioi 0) ↔
      IntegrableOn (fun t ↦ f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) := by
  have hae_eq : (fun t ↦ |f t| * (Real.log (1 + 1 / t) + Real.log (1 + t))) =ᵐ[
      volume.restrict (Ioi 0)]
      fun t ↦ f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) :=
    hf_nn.mono fun t hft ↦ by
      have hft0 : 0 ≤ f t := hft
      dsimp only; rw [abs_of_nonneg hft0]
  exact ⟨fun hHf ↦ (integrableOn_mul_log_of_integrableOn_modifiedHardyOp_ae hf hf_nn
      hHf).congr_fun_ae hae_eq,
    fun hlog ↦ integrableOn_modifiedHardyOp_of_log_integrable hf (hlog.congr_fun_ae hae_eq.symm)⟩

/-- **Qualitative `L^1(0, ∞)` characterization for nonnegative integrable functions**:
for `f ∈ L^1(0, ∞)` nonnegative on `(0, ∞)`, `modifiedHardyOp f ∈ L^1(0, ∞)` if and only if
`t ↦ f t * (ln(1 + 1 / t) + ln(1 + t))` is integrable on `(0, ∞)`. -/
theorem integrableOn_modifiedHardyOp_iff {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : ∀ t > 0, 0 ≤ f t) :
    IntegrableOn (modifiedHardyOp f) (Ioi 0) ↔
      IntegrableOn (fun t ↦ f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) :=
  integrableOn_modifiedHardyOp_iff_ae hf (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)

/-- `hardyLogWeight` formulation of the qualitative `L^1(0, ∞)` characterization for nonnegative
`f ∈ L^1(0, ∞)`. -/
theorem integrableOn_modifiedHardyOp_iff_hardyLogWeight {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : ∀ t > 0, 0 ≤ f t) :
    IntegrableOn (modifiedHardyOp f) (Ioi 0) ↔
      IntegrableOn (fun t ↦ f t * hardyLogWeight t) (Ioi 0) := by
  simp only [hardyLogWeight_def]
  exact integrableOn_modifiedHardyOp_iff hf hf_nn

/-- Combined-logarithm `ln(2 + t + 1 / t)` formulation of the qualitative `L^1(0, ∞)`
characterization for nonnegative `f ∈ L^1(0, ∞)`. -/
theorem integrableOn_modifiedHardyOp_iff_log_two_add {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : ∀ t > 0, 0 ≤ f t) :
    IntegrableOn (modifiedHardyOp f) (Ioi 0) ↔
      IntegrableOn (fun t ↦ f t * Real.log (2 + t + 1 / t)) (Ioi 0) := by
  rw [integrableOn_modifiedHardyOp_iff hf hf_nn]
  exact integrableOn_congr_fun
    (fun t ht ↦ by rw [← hardyLogWeight_eq_log ht, hardyLogWeight_def]) measurableSet_Ioi

/-- Extended `L^1(0, ∞)` norm bound `‖ℋ f‖_{L^1(0, ∞)} ≤ ‖f · hardyLogWeight‖_{L^1(0, ∞)}`
for every `f ∈ L^1(0, ∞)`. -/
theorem eLpNorm_modifiedHardyOp_le {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    eLpNorm (modifiedHardyOp f) 1 (volume.restrict (Ioi 0)) ≤
      eLpNorm (fun t ↦ f t * hardyLogWeight t) 1 (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun t ↦ f t * hardyLogWeight t) (volume.restrict (Ioi 0)) :=
    hf.aestronglyMeasurable.mul aestronglyMeasurable_hardyLogWeight_Ioi
  rw [eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_modifiedHardyOp_Ioi hf),
    eLpNorm_one_eq_lintegral_eNorm hm]
  refine (lintegral_enorm_modifiedHardyOp_le hf).trans_eq ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (hardyLogWeight_pos ht), hardyLogWeight_def]

/-- **Unconditional `L^1(0, ∞)` upper bound** with constant `1` for `modifiedHardyOp`:
`∫_0^∞ |ℋ f(x)| dx ≤ ∫_0^∞ |f(t)| [ln(1 + 1/t) + ln(1 + t)] dt`. -/
theorem integral_abs_modifiedHardyOp_le {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hlog : IntegrableOn (fun t ↦ |f t| * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x| ≤
      ∫ t in Ioi (0 : ℝ), |f t| * (Real.log (1 + 1 / t) + Real.log (1 + t)) := by
  have hHf : IntegrableOn (modifiedHardyOp f) (Ioi 0) :=
    integrableOn_modifiedHardyOp_of_log_integrable hf hlog
  have hRHS_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), |f t| * (Real.log (1 + 1 / t) + Real.log (1 + t)) :=
    setIntegral_nonneg measurableSet_Ioi fun _ ht ↦ mul_nonneg (abs_nonneg _) (log_weight_nonneg ht)
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
    ofReal_integral_eq_lintegral_ofReal hHf.abs (ae_of_all _ fun _ ↦ abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hlog (ae_restrict_of_forall_mem measurableSet_Ioi
      fun _ ht ↦ mul_nonneg (abs_nonneg _) (log_weight_nonneg ht))]
  simpa only [Real.eNorm_eq_ofReal_abs] using lintegral_enorm_modifiedHardyOp_le hf

/-- The perturbation kernel `hardyPerturbKernel` lies in the kernel of `modifiedHardyOp` on
`(0, ∞)`. -/
@[simp]
theorem modifiedHardyOp_hardyPerturbKernel {x : ℝ} (hx : 0 < x) :
    modifiedHardyOp hardyPerturbKernel x = 0 := by
  rw [modifiedHardyOp_def, hardyAvgOp_hardyPerturbKernel hx, integral_hardyPerturbKernel,
    mul_one, sub_self]

/-- The `L^1(0, ∞)` norm of `modifiedHardyOp hardyPerturbKernel` is zero. -/
theorem integral_abs_modifiedHardyOp_hardyPerturbKernel :
    ∫ x in Ioi (0 : ℝ), |modifiedHardyOp hardyPerturbKernel x| = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ by simp [modifiedHardyOp_hardyPerturbKernel hx]

/-- Explicit quantitative lower-bound inequality in `ℝ` from the necessity argument:
for nonnegative `f ∈ L^1(0, ∞)` with `modifiedHardyOp f ∈ L^1(0, ∞)`,
`∫_0^∞ f(t) [ln(1 + 1/t) + ln(1 + t)] dt ≤ 3 * ∫_0^∞ |ℋ f(x)| dx + (4 ln 2) * ∫_0^∞ f(t) dt`. -/
theorem integral_mul_log_le_modifiedHardyOp_add_integral {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hHf : IntegrableOn (modifiedHardyOp f) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), f t * (Real.log (1 + 1 / t) + Real.log (1 + t)) ≤
      3 * (∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x|) +
        (4 * Real.log 2) * (∫ t in Ioi (0 : ℝ), f t) := by
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioi hf_nn
  have hlog : IntegrableOn (fun t ↦ f t * (Real.log (1 + 1 / t) + Real.log (1 + t))) (Ioi 0) :=
    (integrableOn_modifiedHardyOp_iff hf hf_nn).mp hHf
  have hM_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), |modifiedHardyOp f x| :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _
  have hF_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), f t := setIntegral_nonneg measurableSet_Ioi hf_nn
  have h4_nn : 0 ≤ 4 * Real.log 2 := by positivity [Real.log_pos one_lt_two]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hlog (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht ↦ mul_nonneg (hf_nn t ht) (log_weight_nonneg ht)),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_mul h4_nn,
    ofReal_integral_eq_lintegral_ofReal hHf.abs (ae_of_all _ fun _ ↦ abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hf hae_nn]
  simpa only [Real.eNorm_eq_ofReal_abs] using lintegral_mul_log_le_of_ae_nonneg hf hae_nn

end Papers.arxiv_2603_21252
