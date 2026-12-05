module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406 (v1), https://arxiv.org/abs/2609.33406. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_33406.SFOR

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous 1D $L^2(0, L_1)$ Energy Stability for the SFOR Coupled System

Formalizes genuine continuous spatial $L^2(0, L_1)$ energy stability and uniform-in-time supremum
bounds (`sfor_coupled_system_energy_stability_L2_1D`, `_sup`, `_witness`) for the Symmetric
Fractional-Order Reduction (SFOR) coupled PDE system `Eq. (eq-gov-trans)` and `Lemma L176–L199`
of Dakang Cen, Caixia Ou, Seakweng Vong, and Zhibo Wang, *Some new numerical schemes for delay
sub-diffusion equations via the idea of symmetry*, `arXiv:2609.33406v1`, together with shared
1D/2D spatial integration-by-parts and Cauchy–Schwarz helpers.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Spatial Integration by Parts, Cauchy–Schwarz, and Product Integrability Helpers -/

section SpatialIBPHelpers

lemma intervalIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b)) :
    ∫ x in a..b, g x * h x ≤
      Real.sqrt (∫ x in a..b, g x ^ 2) * Real.sqrt (∫ x in a..b, h x ^ 2) := by
  set A : ℝ := ∫ x in a..b, g x ^ 2; set B : ℝ := ∫ x in a..b, h x ^ 2
  set C : ℝ := ∫ x in a..b, g x * h x
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hg.pow 2)
  have hh2 : IntervalIntegrable (fun x ↦ h x ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hh.pow 2)
  have hgh : IntervalIntegrable (fun x ↦ g x * h x) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hg.mul hh)
  have hquad : ∀ c : ℝ, 0 ≤ A - 2 * c * C + c ^ 2 * B := fun c ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (g x - c * h x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hcongr : ∫ x in a..b, (g x - c * h x) ^ 2 =
        ∫ x in a..b, (g x ^ 2 - (2 * c) * (g x * h x) + c ^ 2 * h x ^ 2) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add (hg2.sub (hgh.const_mul (2 * c)))
        (hh2.const_mul (c ^ 2)), intervalIntegral.integral_sub hg2 (hgh.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · rw [← hB0, Real.sqrt_zero, mul_zero]; by_contra hCpos; push Not at hCpos
    have hq := hquad ((A + 1) / (2 * C)); rw [← hB0, mul_zero, add_zero] at hq
    have hsimp : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [hCpos.ne']
    linarith
  · have hq := hquad (C / B)
    have hsimp : A - 2 * (C / B) * C + (C / B) ^ 2 * B = A - C ^ 2 / B := by
      field_simp [hBpos.ne']; ring
    rw [hsimp] at hq
    have hsq : C ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; exact (div_le_iff₀ hBpos).mp (by linarith)
    exact le_trans (le_abs_self C) ((sq_le_sq.mp hsq).trans_eq
      (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

lemma sqrt_intervalIntegral_sub_sq_le {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b)) :
    Real.sqrt (∫ x in a..b, (g x - h x) ^ 2) ≤
      Real.sqrt (∫ x in a..b, g x ^ 2) + Real.sqrt (∫ x in a..b, h x ^ 2) := by
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hg.pow 2)
  have hh2 : IntervalIntegrable (fun x ↦ h x ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hh.pow 2)
  have hgh : IntervalIntegrable (fun x ↦ (-g x) * h x) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hg.neg.mul hh)
  have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt hab hg.neg hh
  simp only [Pi.neg_apply, neg_sq] at hcs
  have hA : 0 ≤ ∫ x in a..b, g x ^ 2 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ ∫ x in a..b, h x ^ 2 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hexp : ∫ x in a..b, (g x - h x) ^ 2 =
      (∫ x in a..b, g x ^ 2) + 2 * (∫ x in a..b, (-g x) * h x) + ∫ x in a..b, h x ^ 2 := by
    rw [intervalIntegral.integral_congr (fun _ _ ↦ by ring :
        EqOn (fun x ↦ (g x - h x) ^ 2) (fun x ↦ g x ^ 2 + 2 * ((-g x) * h x) + h x ^ 2) _),
      intervalIntegral.integral_add (hg2.add (hgh.const_mul 2)) hh2,
      intervalIntegral.integral_add hg2 (hgh.const_mul 2), intervalIntegral.integral_const_mul]
  have hle : ∫ x in a..b, (g x - h x) ^ 2 ≤
      (Real.sqrt (∫ x in a..b, g x ^ 2) + Real.sqrt (∫ x in a..b, h x ^ 2)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB, hexp]; linarith
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

lemma continuousOn_intervalIntegral_of_continuousOn {L₁ T : ℝ} (hL₁ : 0 < L₁)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (Icc 0 L₁ ×ˢ Icc 0 T)) :
    ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..L₁, G (x, s)) (Icc 0 T) := by
  have heq : (fun s ↦ ∫ x in (0 : ℝ)..L₁, G (x, s)) = fun s ↦ ∫ x in Ioo 0 L₁, G (x, s) := by
    ext s; rw [intervalIntegral.integral_of_le hL₁.le, integral_Ioc_eq_integral_Ioo]
  rw [heq]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
    (fun s hs ↦ (hG.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      ⟨Ioo_subset_Icc_self hx, hs⟩).aestronglyMeasurable measurableSet_Ioo)
    (fun s hs ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hM (x, s) ⟨Ioo_subset_Icc_self hx, hs⟩)
    (integrableOn_const (by simp)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hG.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨Ioo_subset_Icc_self hx, hs⟩

private lemma integrable_rpow_prod_of_continuousOn {T β t : ℝ} {L₁ : ℝ} (hβ0 : 0 < β)
    (ht : t ∈ Icc 0 T) {Φ : ℝ → ℝ → ℝ}
    (hΦ : ContinuousOn (Function.uncurry Φ) (Icc 0 L₁ ×ˢ Icc 0 T)) :
    Integrable (Function.uncurry fun x s ↦ (t - s) ^ (β - 1) * Φ x s)
      ((volume.restrict (Ioo 0 L₁)).prod (volume.restrict (Ioo 0 t))) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦ
  have hdom := (integrableOn_const (by simp) : Integrable (fun _ : ℝ ↦ M)
    (volume.restrict (Ioo 0 L₁))).mul_prod
      ((integrableOn_rpow_mul_of_continuousOn (t := t) hβ0 (φ := fun _ ↦ (1 : ℝ))
        continuousOn_const).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioo)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x s ↦ (t - s) ^ (β - 1) * Φ x s)
      ((volume.restrict (Ioo 0 L₁)).prod (volume.restrict (Ioo 0 t))) := by
    rw [Measure.prod_restrict]
    have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ (t - p.2) ^ (β - 1)) (Ioo 0 L₁ ×ˢ Ioo 0 t) :=
      (continuousOn_const.sub continuousOn_snd).rpow_const fun p hp ↦
        Or.inl (sub_pos.mpr hp.2.2).ne'
    exact (hpow.mul (hΦ.mono (prod_mono Ioo_subset_Icc_self
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))))).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
  refine hdom.mono' hmeas ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  have hts_nn : 0 ≤ (t - p.2) ^ (β - 1) := Real.rpow_nonneg (sub_pos.mpr hp.2.2).le _
  have hΦ_le := hM p ⟨Ioo_subset_Icc_self hp.1, ⟨hp.2.1.le, hp.2.2.le.trans ht.2⟩⟩
  simp only [Function.uncurry, norm_mul, Real.norm_of_nonneg hts_nn]
  calc (t - p.2) ^ (β - 1) * ‖Φ p.1 p.2‖ ≤ (t - p.2) ^ (β - 1) * M :=
        mul_le_mul_of_nonneg_left hΦ_le hts_nn
    _ = M * (t - p.2) ^ (β - 1) := mul_comm _ _

lemma intervalIntegral_neg_iteratedDeriv_two_mul {L₁ : ℝ} (hL₁ : 0 < L₁)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc 0 L₁)) (hv : ContDiffOn ℝ 1 v (Icc 0 L₁))
    (hv0 : v 0 = 0) (hvL : v L₁ = 0) :
    ∫ x in (0 : ℝ)..L₁, (-iteratedDeriv 2 u x) * v x =
      ∫ x in (0 : ℝ)..L₁, deriv u x * deriv v x := by
  let u' : ℝ → ℝ := derivWithin u (Icc 0 L₁)
  let u'' : ℝ → ℝ := derivWithin u' (Icc 0 L₁)
  let v' : ℝ → ℝ := derivWithin v (Icc 0 L₁)
  have hud : UniqueDiffOn ℝ (Icc 0 L₁) := uniqueDiffOn_Icc hL₁
  have hu'_cd : ContDiffOn ℝ 1 u' (Icc 0 L₁) := hu.derivWithin hud (m := 1) (by norm_num)
  have hu''_cont : ContinuousOn u'' (Icc 0 L₁) := hu'_cd.continuousOn_derivWithin hud le_rfl
  have hv'_cont : ContinuousOn v' (Icc 0 L₁) := hv.continuousOn_derivWithin hud le_rfl
  have hu'_eq : ∀ x ∈ Ioo 0 L₁, u' x = deriv u x := fun _ hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hv'_eq : ∀ x ∈ Ioo 0 L₁, v' x = deriv v x := fun _ hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hu''_eq : ∀ x ∈ Ioo 0 L₁, u'' x = iteratedDeriv 2 u x := fun x hx ↦ by
    have hev : u' =ᶠ[𝓝 x] deriv u := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hu'_eq y hy
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).trans hev.deriv_eq
  have hv_deriv : ∀ x ∈ Ioo (min 0 L₁) (max 0 L₁), HasDerivAt v (v' x) x := by
    rw [min_eq_left hL₁.le, max_eq_right hL₁.le]; intro x hx
    exact ((hv.differentiableOn one_ne_zero x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hu'_deriv : ∀ x ∈ Ioo (min 0 L₁) (max 0 L₁), HasDerivAt u' (u'' x) x := by
    rw [min_eq_left hL₁.le, max_eq_right hL₁.le]; intro x hx
    exact ((hu'_cd.differentiableOn one_ne_zero x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by rw [uIcc_of_le hL₁.le]; exact hv.continuousOn)
    (by rw [uIcc_of_le hL₁.le]; exact hu'_cd.continuousOn) hv_deriv hu'_deriv
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hL₁.le]; exact hv'_cont))
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hL₁.le]; exact hu''_cont))
  rw [hvL, hv0, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hlhs : ∫ x in (0 : ℝ)..L₁, (-iteratedDeriv 2 u x) * v x =
      -(∫ x in (0 : ℝ)..L₁, v x * u'' x) := by
    rw [intervalIntegral.integral_of_le hL₁.le, intervalIntegral.integral_of_le hL₁.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hu''_eq x hx]; ring
  have hrhs : ∫ x in (0 : ℝ)..L₁, deriv u x * deriv v x = ∫ x in (0 : ℝ)..L₁, v' x * u' x := by
    rw [intervalIntegral.integral_of_le hL₁.le, intervalIntegral.integral_of_le hL₁.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [hu'_eq x hx, hv'_eq x hx, mul_comm]
  rw [hlhs, hibp, neg_neg, hrhs]

private lemma deriv_x_eq_fderivWithin_uncurry {L₁ T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Icc 0 L₁ ×ˢ Icc 0 T))
    {x s : ℝ} (hx : x ∈ Ioo 0 L₁) (hs : s ∈ Icc 0 T) :
    deriv (fun z ↦ u z s) x =
      fderivWithin ℝ (Function.uncurry u) (Icc 0 L₁ ×ˢ Icc 0 T) (x, s) (1, 0) := by
  have hg : HasFDerivWithinAt (fun z : ℝ ↦ (z, s))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) (Ioo 0 L₁) x :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)).hasFDerivWithinAt
  have hmaps : MapsTo (fun z : ℝ ↦ (z, s)) (Ioo 0 L₁) (Icc 0 L₁ ×ˢ Icc 0 T) := fun _ hz ↦
    ⟨Ioo_subset_Icc_self hz, hs⟩
  have hfd : HasFDerivWithinAt (Function.uncurry u)
      (fderivWithin ℝ (Function.uncurry u) (Icc 0 L₁ ×ˢ Icc 0 T) (x, s))
      (Icc 0 L₁ ×ˢ Icc 0 T) (x, s) :=
    (hu.differentiableOn one_ne_zero (x, s) ⟨Ioo_subset_Icc_self hx, hs⟩).hasFDerivWithinAt
  simpa [Function.comp_def] using
    (((hfd.comp x hg hmaps).hasFDerivAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt).deriv

private lemma deriv_t_eq_fderivWithin_uncurry {L₁ T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Icc 0 L₁ ×ˢ Icc 0 T))
    {x r : ℝ} (hx : x ∈ Icc 0 L₁) (hr : r ∈ Ioo 0 T) :
    deriv (fun r' ↦ u x r') r =
      fderivWithin ℝ (Function.uncurry u) (Icc 0 L₁ ×ˢ Icc 0 T) (x, r) (0, 1) := by
  have hg : HasFDerivWithinAt (fun r' : ℝ ↦ (x, r'))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) (Ioo 0 T) r :=
    ((hasFDerivAt_const x r).prodMk (hasFDerivAt_id r)).hasFDerivWithinAt
  have hmaps : MapsTo (fun r' : ℝ ↦ (x, r')) (Ioo 0 T) (Icc 0 L₁ ×ˢ Icc 0 T) := fun _ hr' ↦
    ⟨hx, Ioo_subset_Icc_self hr'⟩
  have hfd : HasFDerivWithinAt (Function.uncurry u)
      (fderivWithin ℝ (Function.uncurry u) (Icc 0 L₁ ×ˢ Icc 0 T) (x, r))
      (Icc 0 L₁ ×ˢ Icc 0 T) (x, r) :=
    (hu.differentiableOn one_ne_zero (x, r) ⟨hx, Ioo_subset_Icc_self hr⟩).hasFDerivWithinAt
  simpa [Function.comp_def] using
    (((hfd.comp r hg hmaps).hasFDerivAt (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt).deriv

private lemma contDiffOn_t_deriv_x {L₁ T : ℝ} (hL₁ : 0 < L₁) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 L₁ ×ˢ Icc 0 T))
    {x : ℝ} (hx : x ∈ Ioo 0 L₁) :
    ContDiffOn ℝ 1 (fun s ↦ deriv (fun z ↦ u z s) x) (Icc 0 T) := by
  have hD1 := hu.fderivWithin ((uniqueDiffOn_Icc hL₁).prod (uniqueDiffOn_Icc hT)) (m := 1)
    (by norm_num)
  exact (((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp_contDiffOn hD1).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hs ↦ ⟨Ioo_subset_Icc_self hx, hs⟩).congr
    fun _ hs ↦ deriv_x_eq_fderivWithin_uncurry (hu.of_le (by norm_num)) hx hs

lemma deriv_caputoDeriv_eq_caputoDeriv_deriv {L₁ T β : ℝ} (hL₁ : 0 < L₁) (hT : 0 < T)
    (hβ1 : β < 1) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 L₁ ×ˢ Icc 0 T))
    {x₀ s : ℝ} (hx₀ : x₀ ∈ Ioo 0 L₁) (hs : s ∈ Ioo 0 T) :
    deriv (fun z ↦ caputoDeriv β 0 (fun r ↦ u z r) s) x₀ =
      caputoDeriv β 0 (fun r ↦ deriv (fun z ↦ u z r) x₀) s := by
  let S : Set (ℝ × ℝ) := Icc 0 L₁ ×ˢ Icc 0 T
  have hS_ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hL₁).prod (uniqueDiffOn_Icc hT)
  let D1 : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderivWithin ℝ (Function.uncurry u) S
  let D2 : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) := fderivWithin ℝ D1 S
  have hD1_cd : ContDiffOn ℝ 1 D1 S := hu.fderivWithin hS_ud (m := 1) (by norm_num)
  have hD2_cont : ContinuousOn D2 S := (hD1_cd.fderivWithin hS_ud (m :=
    0) (by norm_num)).continuousOn
  have hD2_eval_cont : ContinuousOn (fun p ↦ D2 p (1, 0) (0, 1)) S :=
    (hD2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hsymm : ∀ x ∈ Ioo 0 L₁, ∀ r ∈ Ioo 0 T,
      HasDerivAt (fun z ↦ deriv (fun r' ↦ u z r') r) (D2 (x, r) (1, 0) (0, 1)) x ∧
        deriv (fun r' ↦ deriv (fun z ↦ u z r') x) r = D2 (x, r) (1, 0) (0, 1) := by
    intro x hx r hr
    have hU : Ioo 0 L₁ ×ˢ Ioo 0 T ∈ 𝓝 (x, r) := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, hr⟩
    have hS_nhds : S ∈ 𝓝 (x, r) :=
      Filter.mem_of_superset hU (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hD2_at : HasFDerivAt D1 (D2 (x, r)) (x, r) :=
      ((hD1_cd.differentiableOn one_ne_zero (x, r)
        ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hr⟩).hasFDerivWithinAt).hasFDerivAt hS_nhds
    have hD1_ev : ∀ᶠ p in 𝓝 (x, r), HasFDerivAt (Function.uncurry u) (D1 p) p := by
      filter_upwards [hU] with p hp
      have hpS : S ∈ 𝓝 p := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      exact ((hu.differentiableOn (by norm_num) p
        ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).hasFDerivWithinAt).hasFDerivAt hpS
    have hschwarz : D2 (x, r) (1, 0) (0, 1) = D2 (x, r) (0, 1) (1, 0) :=
      second_derivative_symmetric_of_eventually hD1_ev hD2_at (1, 0) (0, 1)
    have hd_x_D1 : HasDerivAt (fun z ↦ D1 (z, r) (0, 1)) (D2 (x, r) (1, 0) (0, 1)) x :=
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt x
        (hD2_at.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x r)))
    have hev_x : (fun z ↦ deriv (fun r' ↦ u z r') r) =ᶠ[𝓝 x] (fun z ↦ D1 (z, r) (0, 1)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
      exact deriv_t_eq_fderivWithin_uncurry (hu.of_le (by norm_num)) (Ioo_subset_Icc_self hz) hr
    have hd_t_D1 : HasDerivAt (fun r' ↦ D1 (x, r') (1, 0)) (D2 (x, r) (0, 1) (1, 0)) r :=
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r
        (hD2_at.comp_hasDerivAt r ((hasDerivAt_const r x).prodMk (hasDerivAt_id r)))
    have hev_t : (fun r' ↦ deriv (fun z ↦ u z r') x) =ᶠ[𝓝 r] (fun r' ↦ D1 (x, r') (1, 0)) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with r' hr'
      exact deriv_x_eq_fderivWithin_uncurry (hu.of_le (by norm_num)) hx (Ioo_subset_Icc_self hr')
    exact ⟨hd_x_D1.congr_of_eventuallyEq hev_x,
      by rw [(hd_t_D1.congr_of_eventuallyEq hev_t).deriv, hschwarz]⟩
  let K : ℝ → ℝ := fun r ↦ (s - r) ^ ((1 - β) - 1) / Real.Gamma (1 - β)
  let F : ℝ → ℝ → ℝ := fun z r ↦ K r * deriv (fun r' ↦ u z r') r
  let F' : ℝ → ℝ → ℝ := fun z r ↦ K r * D2 (z, r) (1, 0) (0, 1)
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hK_nn : ∀ r ∈ Ioo 0 s, 0 ≤ K r := fun _ hr ↦
    div_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _) hG1β.le
  have hK_cont : ContinuousOn K (Ioo 0 s) :=
    ContinuousOn.div_const
      (ContinuousOn.rpow_const ((continuousOn_const (c := s)).sub continuousOn_id)
        (fun x (hx : x ∈ Ioo 0 s) ↦ Or.inl (sub_pos.mpr hx.2).ne')) _
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hD2_eval_cont
  have hF_meas : ∀ᶠ z in 𝓝 x₀, AEStronglyMeasurable (F z) (volume.restrict (Ioo 0 s)) := by
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with z hz
    have hD1_r : ContinuousOn (fun r ↦ D1 (z, r) (0, 1)) (Ioo 0 s) :=
      (hD1_cd.continuousOn.clm_apply continuousOn_const).comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hr ↦
          ⟨Ioo_subset_Icc_self hz, ⟨hr.1.le, hr.2.le.trans hs.2.le⟩⟩
    refine ((hK_cont.mul hD1_r).aestronglyMeasurable measurableSet_Ioo).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    change K r * D1 (z, r) (0, 1) = K r * deriv (fun r' ↦ u z r') r
    rw [deriv_t_eq_fderivWithin_uncurry (hu.of_le (by norm_num)) (Ioo_subset_Icc_self hz)
      ⟨hr.1, hr.2.trans hs.2⟩]
  have hF_int : Integrable (F x₀) (volume.restrict (Ioo 0 s)) := by
    have hD1_c : ContinuousOn (fun r ↦ D1 (x₀, r) (0, 1)) (Icc 0 s) :=
      (hD1_cd.continuousOn.clm_apply continuousOn_const).comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hr ↦
          ⟨Ioo_subset_Icc_self hx₀, ⟨hr.1, hr.2.trans hs.2.le⟩⟩
    refine (ContinuousOn.riemannLiouvilleIntegrable (by linarith : 0 < 1 - β) hD1_c).congr_fun
      (fun r hr ↦ ?_) measurableSet_Ioo
    dsimp only [F, K]
    rw [smul_eq_mul, deriv_t_eq_fderivWithin_uncurry (hu.of_le (by norm_num))
      (Ioo_subset_Icc_self hx₀) ⟨hr.1, hr.2.trans hs.2⟩]
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ioo 0 s)) :=
    (hK_cont.mul (hD2_eval_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hr ↦
      ⟨Ioo_subset_Icc_self hx₀, ⟨hr.1.le, hr.2.le.trans hs.2.le⟩⟩)).aestronglyMeasurable
      measurableSet_Ioo
  have hbound_int : Integrable (fun r ↦ M * K r) (volume.restrict (Ioo 0 s)) :=
    (ContinuousOn.riemannLiouvilleIntegrable (by linarith : 0 < 1 - β)
      (f := fun _ : ℝ ↦ M) continuousOn_const).congr_fun
        (fun _ _ ↦ by dsimp only [K]; rw [smul_eq_mul, mul_comm]) measurableSet_Ioo
  have hbound : ∀ᵐ r ∂(volume.restrict (Ioo 0 s)), ∀ z ∈ Ioo 0 L₁, ‖F' z r‖ ≤ M * K r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr z hz
    dsimp only [F']; rw [norm_mul, Real.norm_of_nonneg (hK_nn r hr), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hM (z, r) ⟨Ioo_subset_Icc_self hz, ⟨hr.1.le, hr.2.le.trans hs.2.le⟩⟩) (hK_nn r hr)
  have hdiff : ∀ᵐ r ∂(volume.restrict (Ioo 0 s)),
      ∀ z ∈ Ioo 0 L₁, HasDerivAt (fun z' ↦ F z' r) (F' z r) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr z hz
    exact (hsymm z hz r ⟨hr.1, hr.2.trans hs.2⟩).1.const_mul (K r)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hx₀.1 hx₀.2)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hcap_eq : (fun z ↦ caputoDeriv β 0 (fun r ↦ u z r) s) =
      fun z ↦ ∫ r in Ioo 0 s, F z r := by
    ext z; rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp only [F, K, smul_eq_mul]
  have hrhs_eq : ∫ r in Ioo 0 s, F' x₀ r =
      caputoDeriv β 0 (fun r ↦ deriv (fun z ↦ u z r) x₀) s := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    dsimp only [F', K]; rw [smul_eq_mul, (hsymm x₀ hx₀ r ⟨hr.1, hr.2.trans hs.2⟩).2]
  rw [hcap_eq, hd.deriv, hrhs_eq]

private lemma prod_restrict_Ioo (a b c d : ℝ) :
    (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c d) :=
  Measure.prod_restrict (Ioo a b) (Ioo c d)

lemma setIntegral_add3 {s : Set ℝ} {f g h : ℝ → ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) (hh : IntegrableOn h s) :
    (∫ x in s, f x) + ((∫ x in s, g x) + (∫ x in s, h x)) = ∫ x in s, (f x + (g x + h x)) := by
  have h1 : (∫ x in s, g x) + (∫ x in s, h x) = ∫ x in s, (g x + h x) := (integral_add hg hh).symm
  have h2 : (∫ x in s, f x) + (∫ x in s, (g x + h x)) = ∫ x in s, (f x + (g x + h x)) :=
    (integral_add hf (hg.add hh)).symm
  rw [h1, h2]

lemma caputoDeriv_quarter_quad (c s : ℝ) (hs : 0 < s) :
    caputoDeriv (1 / 4 : ℝ) 0 (fun r ↦ c * (1 + r ^ 2)) s =
      c * ((2 / Real.Gamma (11 / 4)) * s ^ (7 / 4 : ℝ)) := by
  have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    have h21 : (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h21, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have hcongr : caputoDeriv (1 / 4 : ℝ) 0 (fun r ↦ c * (1 + r ^ 2)) s =
      caputoDeriv (1 / 4 : ℝ) 0 (c • fun r : ℝ ↦ (r - 0) ^ (2 : ℝ)) s := by
    rw [caputoDeriv_def, caputoDeriv_def]
    refine riemannLiouvilleIntegral_congr fun r _ ↦ ?_
    have hd1 : HasDerivAt (fun r' ↦ c * (1 + r' ^ 2)) (c * (2 * r)) r := by
      simpa using ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)).const_mul c
    have hd2 : HasDerivAt (c • fun r' : ℝ ↦ (r' - 0) ^ (2 : ℝ)) (c * (2 * r)) r := by
      have hfun : (c • fun r' : ℝ ↦ (r' - 0) ^ (2 : ℝ)) = fun r' : ℝ ↦ c * r' ^ 2 := by
        ext r'; simp
      rw [hfun]; simpa using (hasDerivAt_pow 2 r).const_mul c
    rw [hd1.deriv, hd2.deriv]
  rw [hcongr, ← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
    caputoDeriv_sub_rpow (by norm_num) (by norm_num) hs, hG3]
  simp only [sub_zero, smul_eq_mul]; norm_num

lemma caputoDeriv_quarter_rpow74 (c s : ℝ) (hs : 0 < s) :
    caputoDeriv (1 / 4 : ℝ) 0 (fun r ↦ c * ((2 / Real.Gamma (11 / 4)) * r ^ (7 / 4 : ℝ))) s =
      c * ((2 / Real.Gamma (5 / 2)) * s ^ (3 / 2 : ℝ)) := by
  have hfun : (fun r ↦ c * ((2 / Real.Gamma (11 / 4)) * r ^ (7 / 4 : ℝ))) =
      ((c * (2 / Real.Gamma (11 / 4))) • fun r : ℝ ↦ (r - 0) ^ (7 / 4 : ℝ)) := by
    ext r; simp [mul_assoc]
  rw [hfun, ← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
    caputoDeriv_sub_rpow (by norm_num) (by norm_num) hs]
  have hG : Real.Gamma (11 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  simp only [sub_zero, smul_eq_mul]; norm_num; field_simp [hG]

end SpatialIBPHelpers

/-! ### 2. Continuous 1D $L^2(0, L_1)$ SFOR Stability via Spatial Integration by Parts -/

section ContinuousL2Stability1D

/-- **Continuous 1D $L^2(0, L_1)$ SFOR coupled-PDE energy stability**: for $L_1 > 0$,
$\beta \in (0, 1)$, and classical solutions $u \in C^2([0, L_1] \times [0, T])$,
$v \in C^1([0, L_1] \times [0, T])$ with continuous $u_{\mathrm{delay}}, f$ satisfying
$v(0, s) = v(L_1, s) = 0$, $v(x, 0) = 0$, and the coupled SFOR PDE
$$v(x, s) = {}^C D_{0^+}^\beta u(x, \cdot)(s), \qquad
  {}^C D_{0^+}^\beta v(x, \cdot)(s) - \partial_{xx} u(x, s) + u_{\mathrm{delay}}(x, s)
    = f(x, s)$$
on $(0, L_1) \times (0, T)$, genuine 1D integration by parts, Fubini's theorem, and fractional
coercivity yield for every $t \in [0, T]$:
$$\|v(\cdot, t)\|_{L^2}^2 + \|\partial_x u(\cdot, t)\|_{L^2}^2 \le
  \|\partial_x u(\cdot, 0)\|_{L^2}^2 + \frac{2}{\Gamma(\beta)} \int_0^t (t - s)^{\beta - 1}
    \|f(\cdot, s) - u_{\mathrm{delay}}(\cdot, s)\|_{L^2} \|v(\cdot, s)\|_{L^2}\,\mathrm{d}s.$$ -/
theorem sfor_coupled_system_energy_stability_L2_1D {L₁ β T t : ℝ}
    (hL₁ : 0 < L₁) (hβ0 : 0 < β) (hβ1 : β < 1)
    {u v u_delay f : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 L₁ ×ˢ Icc 0 T))
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (Icc 0 L₁ ×ˢ Icc 0 T))
    (hu_delay : ContinuousOn (Function.uncurry u_delay) (Icc 0 L₁ ×ˢ Icc 0 T))
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 L₁ ×ˢ Icc 0 T))
    (hv_bc : ∀ s ∈ Icc 0 T, v 0 s = 0 ∧ v L₁ s = 0)
    (hv0 : ∀ x ∈ Icc 0 L₁, v x 0 = 0)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioo 0 T, v x s = caputoDeriv β 0 (fun r ↦ u x r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioo 0 T,
      caputoDeriv β 0 (fun r ↦ v x r) s - iteratedDeriv 2 (fun z ↦ u z s) x + u_delay x s =
        f x s)
    (ht : t ∈ Icc 0 T) :
    (∫ x in (0 : ℝ)..L₁, v x t ^ 2) + (∫ x in (0 : ℝ)..L₁, deriv (fun z ↦ u z t) x ^ 2) ≤
      (∫ x in (0 : ℝ)..L₁, deriv (fun z ↦ u z 0) x ^ 2) +
        (2 / Real.Gamma β) * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) *
          (Real.sqrt (∫ x in (0 : ℝ)..L₁, (f x s - u_delay x s) ^ 2) *
            Real.sqrt (∫ x in (0 : ℝ)..L₁, v x s ^ 2)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hv0_int : ∫ x in (0 : ℝ)..L₁, v x 0 ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (fun x hx ↦ by
        rw [uIcc_of_le hL₁.le] at hx; dsimp only; rw [hv0 x hx, zero_pow two_ne_zero] :
        EqOn (fun x ↦ v x 0 ^ 2) (fun _ ↦ (0 : ℝ)) _), intervalIntegral.integral_zero]
    rw [hv0_int, zero_add]; simp
  · have hT : 0 < T := ht_pos.trans_le ht.2
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
    let S : Set (ℝ × ℝ) := Icc 0 L₁ ×ˢ Icc 0 T
    have hS_ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hL₁).prod (uniqueDiffOn_Icc hT)
    let Du1 := fderivWithin ℝ (Function.uncurry u) S
    let Du2 := fderivWithin ℝ Du1 S
    let Dv1 := fderivWithin ℝ (Function.uncurry v) S
    have hDu1_cd : ContDiffOn ℝ 1 Du1 S := hu.fderivWithin hS_ud (m := 1) (by norm_num)
    have hDu2_cont : ContinuousOn Du2 S :=
      (hDu1_cd.fderivWithin hS_ud (m := 0) (by norm_num)).continuousOn
    have hDv1_cont : ContinuousOn Dv1 S := (hv.fderivWithin hS_ud (m :=
      0) (by norm_num)).continuousOn
    let ux : ℝ → ℝ → ℝ := fun x s ↦ Du1 (x, s) (1, 0)
    let uxx : ℝ → ℝ → ℝ := fun x s ↦ Du2 (x, s) (1, 0) (1, 0)
    let vx : ℝ → ℝ → ℝ := fun x s ↦ Dv1 (x, s) (1, 0)
    have hux_cont : ContinuousOn (Function.uncurry ux) S :=
      hDu1_cd.continuousOn.clm_apply continuousOn_const
    have huxx_cont : ContinuousOn (Function.uncurry uxx) S :=
      (hDu2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
    have hvx_cont : ContinuousOn (Function.uncurry vx) S := hDv1_cont.clm_apply continuousOn_const
    have hux_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc 0 T, deriv (fun z ↦ u z s) x = ux x s :=
      fun _ hx _ hs ↦ deriv_x_eq_fderivWithin_uncurry (hu.of_le (by norm_num)) hx hs
    have hvx_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc 0 T, deriv (fun z ↦ v z s) x = vx x s :=
      fun _ hx _ hs ↦ deriv_x_eq_fderivWithin_uncurry hv hx hs
    have huxx_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioo 0 T,
        iteratedDeriv 2 (fun z ↦ u z s) x = uxx x s := fun x hx s hs ↦ by
      have hS_nhds : S ∈ 𝓝 (x, s) := Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, hs⟩)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      have hDu2_at : HasFDerivAt Du1 (Du2 (x, s)) (x, s) :=
        ((hDu1_cd.differentiableOn one_ne_zero (x, s)
          ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hs⟩).hasFDerivWithinAt).hasFDerivAt
          hS_nhds
      have hd1 : HasDerivAt (fun z ↦ Du1 (z, s) (1, 0)) (Du2 (x, s) (1, 0) (1, 0)) x :=
        (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt x
          (hDu2_at.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x s)))
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hd1.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
        exact hux_eq z hz s (Ioo_subset_Icc_self hs))).deriv
    let Φ : ℝ → ℝ → ℝ := fun x s ↦
      v x s * (f x s - u_delay x s + uxx x s) + ux x s * vx x s
    have hΦ_cont : ContinuousOn (Function.uncurry Φ) S :=
      (hv.continuousOn.mul ((hf.sub hu_delay).add huxx_cont)).add (hux_cont.mul hvx_cont)
    have hpt : ∀ x ∈ Ioo 0 L₁, v x t ^ 2 + ux x t ^ 2 - ux x 0 ^ 2 ≤
        (2 / Real.Gamma β) * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Φ x s := by
      intro x hx
      have hv_t : ContDiffOn ℝ 1 (fun s ↦ v x s) (Icc 0 T) :=
        hv.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hs ↦ ⟨Ioo_subset_Icc_self hx, hs⟩
      have hux_t : ContDiffOn ℝ 1 (fun s ↦ deriv (fun z ↦ u z s) x) (Icc 0 T) :=
        contDiffOn_t_deriv_x hL₁ hT hu hx
      have hv_coer := fractional_weighted_coercivity_contDiffOn hβ0 hβ1 hv_t ht
      have hu_coer := fractional_weighted_coercivity_contDiffOn hβ0 hβ1 hux_t ht
      rw [hv0 x (Ioo_subset_Icc_self hx), zero_pow two_ne_zero, sub_zero] at hv_coer
      rw [hux_eq x hx t ht, hux_eq x hx 0 (left_mem_Icc.mpr hT.le)] at hu_coer
      have hint_v := integrableOn_rpow_mul_of_continuousOn hβ0
        ((hv_t.continuousOn.mul (continuousOn_caputoDeriv hβ1 hT hv_t)).mono
          (Icc_subset_Icc_right ht.2))
      have hint_u := integrableOn_rpow_mul_of_continuousOn hβ0
        ((hux_t.continuousOn.mul (continuousOn_caputoDeriv hβ1 hT hux_t)).mono
          (Icc_subset_Icc_right ht.2))
      have hsum_eq :
          (∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (v x s * caputoDeriv β 0 (fun r ↦ v x r) s)) +
            (∫ s in Ioo 0 t, (t - s) ^ (β - 1) *
              (deriv (fun z ↦ u z s) x * caputoDeriv β 0 (fun r ↦ deriv (fun z ↦ u z r) x) s)) =
            ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Φ x s := by
        refine (integral_add hint_v hint_u).symm.trans
          (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_)
        have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hpde_s : caputoDeriv β 0 (fun r ↦ v x r) s =
            f x s - u_delay x s + iteratedDeriv 2 (fun z ↦ u z s) x := by
          linarith [hpde x hx s hsT]
        have hcomm : caputoDeriv β 0 (fun r ↦ deriv (fun z ↦ u z r) x) s =
            deriv (fun z ↦ v z s) x := by
          rw [← deriv_caputoDeriv_eq_caputoDeriv_deriv hL₁ hT hβ1 hu hx hsT]
          exact Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz; exact (hv_eq z hz s hsT).symm)
        rw [Pi.mul_apply, Pi.mul_apply]
        rw [hpde_s, hcomm, huxx_eq x hx s hsT, hux_eq x hx s (Ioo_subset_Icc_self hsT),
          hvx_eq x hx s (Ioo_subset_Icc_self hsT)]
        dsimp only [Φ]; ring
      have hadd_le := add_le_add hv_coer hu_coer
      rw [← mul_add, hsum_eq] at hadd_le
      linarith
    have hint_prod := integrable_rpow_prod_of_continuousOn hβ0 ht hΦ_cont
    have hint_x : ∀ {g : ℝ × ℝ → ℝ} {s : ℝ}, s ∈ Icc 0 T → ContinuousOn g S →
        IntegrableOn (fun x ↦ g (x, s)) (Ioo 0 L₁) := fun hs hg ↦
      ((hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦
        ⟨hx, hs⟩).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hint_lhs : IntegrableOn (fun x ↦ v x t ^ 2 + ux x t ^ 2 - ux x 0 ^ 2) (Ioo 0 L₁) :=
      ((hint_x ht (hv.continuousOn.pow 2)).add (hint_x ht (hux_cont.pow 2))).sub
        (hint_x (left_mem_Icc.mpr hT.le) (hux_cont.pow 2))
    have hint_mono :
        ∫ x in Ioo 0 L₁, (v x t ^ 2 + ux x t ^ 2 - ux x 0 ^ 2) ≤
          (2 / Real.Gamma β) *
            ∫ x in Ioo 0 L₁, ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Φ x s := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_lhs
        ((hint_prod.integral_prod_left).const_mul (2 / Real.Gamma β)) measurableSet_Ioo hpt
    have hfub :
        ∫ x in Ioo 0 L₁, ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Φ x s =
          ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * ∫ x in Ioo 0 L₁, Φ x s := by
      rw [MeasureTheory.integral_integral_swap hint_prod]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
        integral_const_mul ((t - s) ^ (β - 1)) (fun x ↦ Φ x s)
    have hs_bound : ∀ s ∈ Ioo 0 t,
        ∫ x in Ioo 0 L₁, Φ x s ≤
          Real.sqrt (∫ x in (0 : ℝ)..L₁, (f x s - u_delay x s) ^ 2) *
            Real.sqrt (∫ x in (0 : ℝ)..L₁, v x s ^ 2) := by
      intro s hs
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hsIcc : s ∈ Icc 0 T := Ioo_subset_Icc_self hsT
      have hu_x : ContDiffOn ℝ 2 (fun x ↦ u x s) (Icc 0 L₁) :=
        hu.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hx ↦ ⟨hx, hsIcc⟩
      have hv_x : ContDiffOn ℝ 1 (fun x ↦ v x s) (Icc 0 L₁) :=
        hv.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hx ↦ ⟨hx, hsIcc⟩
      have hibp := intervalIntegral_neg_iteratedDeriv_two_mul hL₁ hu_x hv_x
        (hv_bc s hsIcc).1 (hv_bc s hsIcc).2
      have hcancel : ∫ x in Ioo 0 L₁, Φ x s =
          ∫ x in (0 : ℝ)..L₁, (f x s - u_delay x s) * v x s := by
        have ha := hint_x hsIcc ((hf.sub hu_delay).mul hv.continuousOn)
        have hb := hint_x hsIcc (huxx_cont.neg.mul hv.continuousOn)
        have hc := hint_x hsIcc (hux_cont.mul hvx_cont)
        have hcongr_b : ∫ x in (0 : ℝ)..L₁, (-iteratedDeriv 2 (fun z ↦ u z s) x) * v x s =
            ∫ x in Ioo 0 L₁, (-uxx x s) * v x s := by
          rw [intervalIntegral.integral_of_le hL₁.le, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [huxx_eq x hx s hsT]
        have hcongr_c : ∫ x in (0 : ℝ)..L₁, deriv (fun z ↦ u z s) x * deriv (fun z ↦ v z s) x =
            ∫ x in Ioo 0 L₁, ux x s * vx x s := by
          rw [intervalIntegral.integral_of_le hL₁.le, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
            rw [hux_eq x hx s hsIcc, hvx_eq x hx s hsIcc]
        have hsub1 : (∫ x in Ioo 0 L₁, (f x s - u_delay x s) * v x s) -
            (∫ x in Ioo 0 L₁, (-uxx x s) * v x s) =
            ∫ x in Ioo 0 L₁, ((f x s - u_delay x s) * v x s - (-uxx x s) * v x s) :=
          (integral_sub ha hb).symm
        have hadd1 : (∫ x in Ioo 0 L₁, ((f x s - u_delay x s) * v x s - (-uxx x s) * v x s)) +
            (∫ x in Ioo 0 L₁, ux x s * vx x s) =
            ∫ x in Ioo 0 L₁, (((f x s - u_delay x s) * v x s - (-uxx x s) * v x s) +
              ux x s * vx x s) := (integral_add (ha.sub hb) hc).symm
        have h1 : ∫ x in Ioo 0 L₁, Φ x s =
            (∫ x in (0 : ℝ)..L₁, (f x s - u_delay x s) * v x s) -
              (∫ x in (0 : ℝ)..L₁, (-iteratedDeriv 2 (fun z ↦ u z s) x) * v x s) +
              (∫ x in (0 : ℝ)..L₁, deriv (fun z ↦ u z s) x * deriv (fun z ↦ v z s) x) := by
          rw [intervalIntegral.integral_of_le hL₁.le, integral_Ioc_eq_integral_Ioo,
            hcongr_b, hcongr_c, hsub1, hadd1]
          exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [Φ]; ring
        rw [h1, hibp, sub_add_cancel]
      rw [hcancel]
      exact intervalIntegral_mul_le_sqrt_mul_sqrt hL₁.le
        ((hf.sub hu_delay).comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hsIcc⟩)
        (hv.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hsIcc⟩)
    have hint_s_lhs : IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * ∫ x in Ioo 0 L₁, Φ x s)
        (Ioo 0 t) :=
      IntegrableOn.congr_fun hint_prod.integral_prod_right
        (fun s _ ↦ integral_const_mul ((t - s) ^ (β - 1)) (fun x ↦ Φ x s)) measurableSet_Ioo
    have hint_s_rhs : IntegrableOn (fun s ↦ (t - s) ^ (β - 1) *
        (Real.sqrt (∫ x in (0 : ℝ)..L₁, (f x s - u_delay x s) ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..L₁, v x s ^ 2))) (Ioo 0 t) :=
      integrableOn_rpow_mul_of_continuousOn hβ0
        (((continuousOn_intervalIntegral_of_continuousOn hL₁ ((hf.sub hu_delay).pow 2)).sqrt.mul
          (continuousOn_intervalIntegral_of_continuousOn hL₁ (hv.continuousOn.pow 2)).sqrt).mono
          (Icc_subset_Icc_right ht.2))
    have houter :
        ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * ∫ x in Ioo 0 L₁, Φ x s ≤
          ∫ s in Ioo 0 t, (t - s) ^ (β - 1) *
            (Real.sqrt (∫ x in (0 : ℝ)..L₁, (f x s - u_delay x s) ^ 2) *
              Real.sqrt (∫ x in (0 : ℝ)..L₁, v x s ^ 2)) :=
      setIntegral_mono_on hint_s_lhs hint_s_rhs measurableSet_Ioo fun s hs ↦
        mul_le_mul_of_nonneg_left (hs_bound s hs) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    have hlhs_split :
        ∫ x in Ioo 0 L₁, (v x t ^ 2 + ux x t ^ 2 - ux x 0 ^ 2) =
          (∫ x in (0 : ℝ)..L₁, v x t ^ 2) + (∫ x in (0 : ℝ)..L₁, deriv (fun z ↦ u z t) x ^ 2) -
            (∫ x in (0 : ℝ)..L₁, deriv (fun z ↦ u z 0) x ^ 2) := by
      have hv_i := hint_x ht (hv.continuousOn.pow 2)
      have hu_t_i := hint_x ht (hux_cont.pow 2)
      have hu_0_i := hint_x (left_mem_Icc.mpr hT.le) (hux_cont.pow 2)
      have hadd_i : (∫ x in Ioo 0 L₁, v x t ^ 2) + (∫ x in Ioo 0 L₁, ux x t ^ 2) =
          ∫ x in Ioo 0 L₁, (v x t ^ 2 + ux x t ^ 2) := (integral_add hv_i hu_t_i).symm
      have hsub_i : (∫ x in Ioo 0 L₁, (v x t ^ 2 + ux x t ^ 2)) - (∫ x in Ioo 0 L₁, ux x 0 ^ 2) =
          ∫ x in Ioo 0 L₁, (v x t ^ 2 + ux x t ^ 2 - ux x 0 ^ 2) :=
        (integral_sub (hv_i.add hu_t_i) hu_0_i).symm
      rw [← hsub_i, ← hadd_i, intervalIntegral.integral_of_le hL₁.le,
        intervalIntegral.integral_of_le hL₁.le, intervalIntegral.integral_of_le hL₁.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ (by rw [hux_eq x hx t ht] :
          ux x t ^ 2 = deriv (fun z ↦ u z t) x ^ 2),
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
          (by rw [hux_eq x hx 0 (left_mem_Icc.mpr hT.le)] :
            ux x 0 ^ 2 = deriv (fun z ↦ u z 0) x ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left houter (div_nonneg two_pos.le hGβ.le)
    rw [hlhs_split, hfub] at hint_mono
    linarith

/-- **Uniform-in-time 1D $L^2(0, L_1)$ SFOR stability bound**: under $L^2(0, L_1)$ sup-norm bounds
$\|u_{\mathrm{delay}}(\cdot, s)\|_{L^2} \le M_d$ and $\|f(\cdot, s)\|_{L^2} \le M_f$ for
$s \in [0, T]$,
$$\|v(\cdot, t)\|_{L^2} + \|\partial_x u(\cdot, t)\|_{L^2} \le
  \sqrt{2}\|\partial_x u(\cdot, 0)\|_{L^2} + \frac{4 T^\beta}{\Gamma(\beta + 1)}(M_d + M_f).$$ -/
theorem sfor_coupled_system_energy_stability_L2_1D_sup {L₁ β T M_d M_f : ℝ}
    (hL₁ : 0 < L₁) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hMd : 0 ≤ M_d) (hMf : 0 ≤ M_f)
    {u v u_delay f : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 L₁ ×ˢ Icc 0 T))
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (Icc 0 L₁ ×ˢ Icc 0 T))
    (hu_delay : ContinuousOn (Function.uncurry u_delay) (Icc 0 L₁ ×ˢ Icc 0 T))
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 L₁ ×ˢ Icc 0 T))
    (hv_bc : ∀ s ∈ Icc 0 T, v 0 s = 0 ∧ v L₁ s = 0)
    (hv0 : ∀ x ∈ Icc 0 L₁, v x 0 = 0)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioo 0 T, v x s = caputoDeriv β 0 (fun r ↦ u x r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioo 0 T,
      caputoDeriv β 0 (fun r ↦ v x r) s - iteratedDeriv 2 (fun z ↦ u z s) x + u_delay x s =
        f x s)
    (hu_delay_bd : ∀ s ∈ Icc 0 T, Real.sqrt (∫ x in (0 : ℝ)..L₁, u_delay x s ^ 2) ≤ M_d)
    (hf_bd : ∀ s ∈ Icc 0 T, Real.sqrt (∫ x in (0 : ℝ)..L₁, f x s ^ 2) ≤ M_f) :
    ∀ t ∈ Icc 0 T,
      Real.sqrt (∫ x in (0 : ℝ)..L₁, v x t ^ 2) +
          Real.sqrt (∫ x in (0 : ℝ)..L₁, deriv (fun z ↦ u z t) x ^ 2) ≤
        Real.sqrt 2 * Real.sqrt (∫ x in (0 : ℝ)..L₁, deriv (fun z ↦ u z 0) x ^ 2) +
          (4 * T ^ β / Real.Gamma (β + 1)) * (M_d + M_f) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · intro t ht; have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
    have hv0_int : ∫ x in (0 : ℝ)..L₁, v x 0 ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (fun x hx ↦ by
        rw [uIcc_of_le hL₁.le] at hx; dsimp only; rw [hv0 x hx, zero_pow two_ne_zero] :
        EqOn (fun x ↦ v x 0 ^ 2) (fun _ ↦ (0 : ℝ)) _), intervalIntegral.integral_zero]
    rw [hv0_int, Real.sqrt_zero, zero_add, Real.zero_rpow hβ0.ne', mul_zero, zero_div, zero_mul,
      add_zero]
    have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (∫ x in (0 : ℝ)..L₁, deriv (fun z ↦ u z 0) x ^ 2)]
  · let S : Set (ℝ × ℝ) := Icc 0 L₁ ×ˢ Icc 0 T
    have hS_ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hL₁).prod (uniqueDiffOn_Icc hT_pos)
    let ux : ℝ → ℝ → ℝ := fun x s ↦ fderivWithin ℝ (Function.uncurry u) S (x, s) (1, 0)
    have hux_cont : ContinuousOn (Function.uncurry ux) S :=
      (hu.fderivWithin hS_ud (m := 1) (by norm_num)).continuousOn.clm_apply continuousOn_const
    have hux_norm_cont :
        ContinuousOn (fun s ↦ Real.sqrt (∫ x in (0 : ℝ)..L₁, deriv (fun z ↦ u z s) x ^ 2))
          (Icc 0 T) := by
      refine (continuousOn_intervalIntegral_of_continuousOn hL₁ (hux_cont.pow 2)).sqrt.congr
        fun s hs ↦ ?_
      congr 1
      rw [intervalIntegral.integral_of_le hL₁.le, intervalIntegral.integral_of_le hL₁.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [deriv_x_eq_fderivWithin_uncurry (hu.of_le (by norm_num)) hx hs]; rfl
    refine supremum_energy_bootstrap hβ0 hT (add_nonneg hMd hMf)
      (continuousOn_intervalIntegral_of_continuousOn hL₁ (hv.continuousOn.pow 2)).sqrt
      hux_norm_cont
      (G := fun s ↦ Real.sqrt (∫ x in (0 : ℝ)..L₁, (f x s - u_delay x s) ^ 2))
      (continuousOn_intervalIntegral_of_continuousOn hL₁ ((hf.sub hu_delay).pow 2)).sqrt
      (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
      (fun s hs ↦ ?_) (fun t ht ↦ ?_)
    · have htri := sqrt_intervalIntegral_sub_sq_le hL₁.le (g := fun x ↦ f x s)
        (h := fun x ↦ u_delay x s)
        (hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hs⟩)
        (hu_delay.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hs⟩)
      linarith [hf_bd s hs, hu_delay_bd s hs]
    · rw [Real.sq_sqrt (intervalIntegral.integral_nonneg hL₁.le fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (intervalIntegral.integral_nonneg hL₁.le fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (intervalIntegral.integral_nonneg hL₁.le fun _ _ ↦ sq_nonneg _)]
      exact sfor_coupled_system_energy_stability_L2_1D hL₁ hβ0 hβ1
        hu hv hu_delay hf hv_bc hv0 hv_eq hpde ht

/-- **Concrete non-vacuity witness for `sfor_coupled_system_energy_stability_L2_1D`**: on
$[0, \pi] \times [0, 1]$ with $\beta = 1/4$, the smooth classical solution
$u(x, t) = \sin(x)(1 + t^2)$, $v(x, t) = \sin(x) \frac{2}{\Gamma(11/4)} t^{7/4}$,
$u_{\mathrm{delay}} = 0$, $f(x, t) = \sin(x)(\frac{2}{\Gamma(5/2)} t^{3/2} + 1 + t^2)$
satisfies every hypothesis of `sfor_coupled_system_energy_stability_L2_1D` with strictly positive
gradient and velocity energies. -/
theorem sfor_coupled_system_energy_stability_L2_1D_witness :
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.sin x * (1 + t ^ 2)
    let v : ℝ → ℝ → ℝ := fun x t ↦ Real.sin x * ((2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ))
    let f : ℝ → ℝ → ℝ :=
      fun x t ↦ Real.sin x * ((2 / Real.Gamma (5 / 2)) * t ^ (3 / 2 : ℝ) + (1 + t ^ 2))
    (0 < ∫ x in (0 : ℝ)..Real.pi, v x 1 ^ 2) ∧
      (0 < ∫ x in (0 : ℝ)..Real.pi, deriv (fun z ↦ u z 0) x ^ 2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, u 0 s = 0 ∧ u Real.pi s = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∫ x in (0 : ℝ)..Real.pi, v x t ^ 2) +
            (∫ x in (0 : ℝ)..Real.pi, deriv (fun z ↦ u z t) x ^ 2) ≤
          (∫ x in (0 : ℝ)..Real.pi, deriv (fun z ↦ u z 0) x ^ 2) +
            (2 / Real.Gamma (1 / 4)) * ∫ s in Ioo 0 t, (t - s) ^ ((1 / 4 : ℝ) - 1) *
              (Real.sqrt (∫ x in (0 : ℝ)..Real.pi, (f x s - 0) ^ 2) *
                Real.sqrt (∫ x in (0 : ℝ)..Real.pi, v x s ^ 2))) := by
  intro u v f
  have hu_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 Real.pi ×ˢ Icc 0 1) :=
    ((Real.contDiff_sin.comp contDiff_fst).mul
      (contDiff_const.add (contDiff_snd.pow 2))).contDiffOn
  have hv_cd : ContDiffOn ℝ 1 (Function.uncurry v) (Icc 0 Real.pi ×ˢ Icc 0 1) :=
    ((Real.contDiff_sin.comp contDiff_fst).mul
      (contDiff_const.mul
        ((Real.contDiff_rpow_const_of_le (p := 7 / 4) (n := 1) (by norm_num)).comp
          contDiff_snd))).contDiffOn
  have hf_cont : ContinuousOn (Function.uncurry f) (Icc 0 Real.pi ×ˢ Icc 0 1) :=
    ((Real.continuous_sin.comp continuous_fst).mul
      ((continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp continuous_snd)).add
        (continuous_const.add (continuous_snd.pow 2)))).continuousOn
  have hv_bc : ∀ s ∈ Icc (0 : ℝ) 1, v 0 s = 0 ∧ v Real.pi s = 0 := fun _ _ ↦ by simp [v]
  have hv0 : ∀ x ∈ Icc (0 : ℝ) Real.pi, v x 0 = 0 := fun _ _ ↦ by
    dsimp only [v]; rw [Real.zero_rpow (by norm_num), mul_zero, mul_zero]
  have huxx : ∀ x s : ℝ, iteratedDeriv 2 (fun z ↦ u z s) x = -(Real.sin x * (1 + s ^ 2)) := by
    intro x s
    have h1 : deriv (fun z ↦ u z s) = fun z ↦ Real.cos z * (1 + s ^ 2) := by
      ext z; exact ((Real.hasDerivAt_sin z).mul_const (1 + s ^ 2)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
      ((Real.hasDerivAt_cos x).mul_const (1 + s ^ 2)).deriv]; ring
  have hv_pos : 0 < ∫ x in (0 : ℝ)..Real.pi, v x 1 ^ 2 := by
    refine intervalIntegral.integral_pos Real.pi_pos
      ((Real.continuous_sin.mul continuous_const).pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    dsimp only [v]; rw [Real.sin_pi_div_two, one_mul, Real.one_rpow, mul_one]
    exact sq_pos_of_pos (div_pos two_pos (Real.Gamma_pos_of_pos (by norm_num)))
  have hux0_pos : 0 < ∫ x in (0 : ℝ)..Real.pi, deriv (fun z ↦ u z 0) x ^ 2 := by
    have hcongr : ∫ x in (0 : ℝ)..Real.pi, deriv (fun z ↦ u z 0) x ^ 2 =
        ∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by
        have hfun : (fun z ↦ u z 0) = Real.sin := by ext z; simp [u]
        rw [hfun, (Real.hasDerivAt_sin x).deriv]
    rw [hcongr]
    exact intervalIntegral.integral_pos Real.pi_pos
      (Real.continuous_cos.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
      ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by simp⟩
  refine ⟨hv_pos, hux0_pos, fun _ _ ↦ by simp [u], fun t ht ↦ ?_⟩
  exact sfor_coupled_system_energy_stability_L2_1D Real.pi_pos (by norm_num) (by norm_num)
    hu_cd hv_cd continuousOn_const hf_cont hv_bc hv0
    (fun x _ s hs ↦ (caputoDeriv_quarter_quad (Real.sin x) s hs.1).symm)
    (fun x _ s hs ↦ by
      rw [caputoDeriv_quarter_rpow74 (Real.sin x) s hs.1, huxx x s]; dsimp only [f]; ring) ht

end ContinuousL2Stability1D


end Papers.arxiv_2609_33406
