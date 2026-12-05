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
public import Papers.arxiv_2609_33406.SFORContinuousL2_1D

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous 2D $L^2((0, L_1) \times (0, L_2))$ Energy Stability for the SFOR Coupled System

Formalizes genuine continuous spatial $L^2((0, L_1) \times (0, L_2))$ energy stability and
uniform-in-time supremum bounds (`sfor_coupled_system_energy_stability_L2_2D`, `_sup`, `_witness`)
for the Symmetric Fractional-Order Reduction (SFOR) coupled PDE system `Eq. (eq-gov-trans)` and
`Lemma L176–L199` of Dakang Cen, Caixia Ou, Seakweng Vong, and Zhibo Wang, *Some new numerical
schemes for delay sub-diffusion equations via the idea of symmetry*, `arXiv:2609.33406v1`, via
iterated spatial integration by parts, Fubini's theorem, 2D Cauchy–Schwarz, and Caputo coercivity.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2609_33406

/-! ### 3. Continuous 2D $L^2((0, L_1) \times (0, L_2))$ SFOR Stability via Spatial IBP -/

section ContinuousL2Stability2D

private def uncurry3 (f : ℝ → ℝ → ℝ → ℝ) : (ℝ × ℝ) × ℝ → ℝ :=
  fun p ↦ f p.1.1 p.1.2 p.2

private lemma continuousOn_rectIntegral_of_continuousOn {L₁ L₂ T : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {G : (ℝ × ℝ) × ℝ → ℝ} (hG : ContinuousOn G ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T)) :
    ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, G ((x, y), s)) (Icc 0 T) := by
  have hinner :
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..L₂, G ((p.1, y), p.2))
        (Icc 0 L₁ ×ˢ Icc 0 T) := by
    have heq :
        (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..L₂, G ((p.1, y), p.2)) =
          fun p : ℝ × ℝ ↦ ∫ y in Ioo 0 L₂, G ((p.1, y), p.2) := by
      ext p; rw [intervalIntegral.integral_of_le hL₂.le, integral_Ioc_eq_integral_Ioo]
    rw [heq]
    obtain ⟨M, hM⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hG
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
      (fun p hp ↦ (hG.comp ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
        fun y hy ↦ ⟨⟨hp.1, Ioo_subset_Icc_self hy⟩, hp.2⟩).aestronglyMeasurable
        measurableSet_Ioo)
      (fun p hp ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact hM ((p.1, y), p.2) ⟨⟨hp.1, Ioo_subset_Icc_self hy⟩, hp.2⟩)
      (integrableOn_const (by simp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hG.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
      fun p hp ↦ ⟨⟨hp.1, Ioo_subset_Icc_self hy⟩, hp.2⟩
  exact continuousOn_intervalIntegral_of_continuousOn hL₁ hinner

private lemma rectIntegral_mul_le_sqrt_mul_sqrt {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {g h : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 L₁ ×ˢ Icc 0 L₂))
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 L₁ ×ˢ Icc 0 L₂)) :
    (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, g x y * h x y) ≤
      Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, g x y ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, h x y ^ 2) := by
  let G : ℝ → ℝ := fun x ↦ Real.sqrt (∫ y in (0 : ℝ)..L₂, g x y ^ 2)
  let H : ℝ → ℝ := fun x ↦ Real.sqrt (∫ y in (0 : ℝ)..L₂, h x y ^ 2)
  have hG_cont : ContinuousOn G (Icc 0 L₁) :=
    (continuousOn_intervalIntegral_of_continuousOn hL₂
      ((hg.pow 2).comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)).sqrt
  have hH_cont : ContinuousOn H (Icc 0 L₁) :=
    (continuousOn_intervalIntegral_of_continuousOn hL₂
      ((hh.pow 2).comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)).sqrt
  have hgh_cont : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..L₂, g x y * h x y) (Icc 0 L₁) :=
    continuousOn_intervalIntegral_of_continuousOn hL₂
      ((hg.mul hh).comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have houter1 :
      (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, g x y * h x y) ≤ ∫ x in (0 : ℝ)..L₁, G x * H x :=
    intervalIntegral.integral_mono_on hL₁.le
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hL₁.le]; exact hgh_cont))
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hL₁.le]; exact hG_cont.mul hH_cont))
      fun x hx ↦ intervalIntegral_mul_le_sqrt_mul_sqrt hL₂.le
        (hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩)
        (hh.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩)
  have houter2 := intervalIntegral_mul_le_sqrt_mul_sqrt hL₁.le hG_cont hH_cont
  have hG2 : (∫ x in (0 : ℝ)..L₁, G x ^ 2) = ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, g x y ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ Real.sq_sqrt
      (intervalIntegral.integral_nonneg hL₂.le fun _ _ ↦ sq_nonneg _)
  have hH2 : (∫ x in (0 : ℝ)..L₁, H x ^ 2) = ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, h x y ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ Real.sq_sqrt
      (intervalIntegral.integral_nonneg hL₂.le fun _ _ ↦ sq_nonneg _)
  rw [hG2, hH2] at houter2
  exact houter1.trans houter2

private lemma sqrt_rectIntegral_sub_sq_le {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {g h : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 L₁ ×ˢ Icc 0 L₂))
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 L₁ ×ˢ Icc 0 L₂)) :
    Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (g x y - h x y) ^ 2) ≤
      Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, g x y ^ 2) +
        Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, h x y ^ 2) := by
  let G : ℝ → ℝ := fun x ↦ Real.sqrt (∫ y in (0 : ℝ)..L₂, g x y ^ 2)
  let H : ℝ → ℝ := fun x ↦ Real.sqrt (∫ y in (0 : ℝ)..L₂, h x y ^ 2)
  have hG_cont : ContinuousOn G (Icc 0 L₁) :=
    (continuousOn_intervalIntegral_of_continuousOn hL₂
      ((hg.pow 2).comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)).sqrt
  have hH_cont : ContinuousOn H (Icc 0 L₁) :=
    (continuousOn_intervalIntegral_of_continuousOn hL₂
      ((hh.pow 2).comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)).sqrt
  have hsub_cont : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..L₂, (g x y - h x y) ^ 2) (Icc 0 L₁) :=
    continuousOn_intervalIntegral_of_continuousOn hL₂
      (((hg.sub hh).pow 2).comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have houter1 :
      (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (g x y - h x y) ^ 2) ≤
        ∫ x in (0 : ℝ)..L₁, (G x + H x) ^ 2 :=
    intervalIntegral.integral_mono_on hL₁.le
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hL₁.le]; exact hsub_cont))
      (ContinuousOn.intervalIntegrable
        (by rw [uIcc_of_le hL₁.le]; exact (hG_cont.add hH_cont).pow 2))
      fun x hx ↦ by
        have h1d := sqrt_intervalIntegral_sub_sq_le hL₂.le
          (hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩)
          (hh.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩)
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1d 2
        rwa [Real.sq_sqrt (intervalIntegral.integral_nonneg hL₂.le fun _ _ ↦ sq_nonneg _)] at hsq
  have houter2 := sqrt_intervalIntegral_sub_sq_le hL₁.le hG_cont hH_cont.neg
  simp only [Pi.neg_apply, sub_neg_eq_add, neg_sq] at houter2
  have hG2 : (∫ x in (0 : ℝ)..L₁, G x ^ 2) = ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, g x y ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ Real.sq_sqrt
      (intervalIntegral.integral_nonneg hL₂.le fun _ _ ↦ sq_nonneg _)
  have hH2 : (∫ x in (0 : ℝ)..L₁, H x ^ 2) =
      ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, h x y ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦
      Real.sq_sqrt (intervalIntegral.integral_nonneg hL₂.le fun _ _ ↦ sq_nonneg _)
  rw [hG2, hH2] at houter2
  exact (Real.sqrt_le_sqrt houter1).trans houter2

private lemma integrable_rpow_prod3_of_continuousOn {T β t L₁ L₂ : ℝ} (hβ0 : 0 < β)
    (ht : t ∈ Icc 0 T) {Φ : (ℝ × ℝ) × ℝ → ℝ}
    (hΦ : ContinuousOn Φ ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T)) :
    Integrable (fun p : (ℝ × ℝ) × ℝ ↦ (t - p.2) ^ (β - 1) * Φ p)
      ((volume.restrict (Ioo 0 L₁ ×ˢ Ioo 0 L₂)).prod (volume.restrict (Ioo 0 t))) := by
  let Ω := Ioo 0 L₁ ×ˢ Ioo 0 L₂
  have hΩ_meas : MeasurableSet Ω := measurableSet_Ioo.prod measurableSet_Ioo
  obtain ⟨M, hM⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hΦ
  have hΩ_lt : (volume : Measure (ℝ × ℝ)) Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hdom : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ M * (t - p.2) ^ (β - 1))
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 t))) :=
    (integrableOn_const hΩ_lt.ne : Integrable (fun _ : ℝ × ℝ ↦ M) (volume.restrict Ω)).mul_prod
      ((integrableOn_rpow_mul_of_continuousOn (t := t) hβ0 (φ := fun _ ↦ (1 : ℝ))
        continuousOn_const).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioo)
  have hmeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ ↦ (t - p.2) ^ (β - 1) * Φ p)
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 t))) := by
    rw [Measure.prod_restrict]
    have hpow : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ (t - p.2) ^ (β - 1)) (Ω ×ˢ Ioo 0 t) :=
      (continuousOn_const.sub continuousOn_snd).rpow_const fun p hp ↦
        Or.inl (sub_pos.mpr hp.2.2).ne'
    exact (hpow.mul (hΦ.mono (prod_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))))).aestronglyMeasurable
      (hΩ_meas.prod measurableSet_Ioo)
  refine hdom.mono' hmeas ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (hΩ_meas.prod measurableSet_Ioo)] with p hp
  have hts_nn : 0 ≤ (t - p.2) ^ (β - 1) := Real.rpow_nonneg (sub_pos.mpr hp.2.2).le _
  have hΦ_le := hM p
    ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩, ⟨hp.2.1.le, hp.2.2.le.trans ht.2⟩⟩
  simp only [norm_mul, Real.norm_of_nonneg hts_nn]
  exact (mul_le_mul_of_nonneg_left hΦ_le hts_nn).trans_eq (mul_comm _ _)

private lemma deriv_x_eq_fderivWithin_uncurry3 {L₁ L₂ T : ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry3 u) ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    {x y s : ℝ} (hx : x ∈ Ioo 0 L₁) (hy : y ∈ Icc 0 L₂) (hs : s ∈ Icc 0 T) :
    deriv (fun z ↦ u z y s) x =
      fderivWithin ℝ (uncurry3 u) ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T) ((x, y), s) ((1, 0), 0) := by
  have hg : HasFDerivWithinAt (fun z : ℝ ↦ ((z, y), s))
      (((ContinuousLinearMap.id ℝ ℝ).prod 0).prod 0) (Ioo 0 L₁) x :=
    (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).prodMk
      (hasFDerivAt_const s x)).hasFDerivWithinAt
  have hmaps : MapsTo (fun z : ℝ ↦ ((z, y), s)) (Ioo 0 L₁)
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T) := fun _ hz ↦ ⟨⟨Ioo_subset_Icc_self hz, hy⟩, hs⟩
  have hfd : HasFDerivWithinAt (uncurry3 u)
      (fderivWithin ℝ (uncurry3 u) ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T) ((x, y), s))
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T) ((x, y), s) :=
    (hu.differentiableOn one_ne_zero ((x, y), s)
      ⟨⟨Ioo_subset_Icc_self hx, hy⟩, hs⟩).hasFDerivWithinAt
  simpa [Function.comp_def, uncurry3] using
    (((hfd.comp x hg hmaps).hasFDerivAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt).deriv

private lemma deriv_y_eq_fderivWithin_uncurry3 {L₁ L₂ T : ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry3 u) ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    {x y s : ℝ} (hx : x ∈ Icc 0 L₁) (hy : y ∈ Ioo 0 L₂) (hs : s ∈ Icc 0 T) :
    deriv (fun w ↦ u x w s) y =
      fderivWithin ℝ (uncurry3 u) ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T) ((x, y), s) ((0, 1), 0) := by
  have hg : HasFDerivWithinAt (fun w : ℝ ↦ ((x, w), s))
      (((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)).prod 0) (Ioo 0 L₂) y :=
    (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).prodMk
      (hasFDerivAt_const s y)).hasFDerivWithinAt
  have hmaps : MapsTo (fun w : ℝ ↦ ((x, w), s)) (Ioo 0 L₂)
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T) := fun _ hw ↦ ⟨⟨hx, Ioo_subset_Icc_self hw⟩, hs⟩
  have hfd : HasFDerivWithinAt (uncurry3 u)
      (fderivWithin ℝ (uncurry3 u) ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T) ((x, y), s))
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T) ((x, y), s) :=
    (hu.differentiableOn one_ne_zero ((x, y), s)
      ⟨⟨hx, Ioo_subset_Icc_self hy⟩, hs⟩).hasFDerivWithinAt
  simpa [Function.comp_def, uncurry3] using
    (((hfd.comp y hg hmaps).hasFDerivAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt).deriv

private lemma integrableOn_rectSlice {L₁ L₂ T : ℝ} {g : (ℝ × ℝ) × ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Icc 0 T) (hg : ContinuousOn g ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ g (p, s)) (Ioo 0 L₁ ×ˢ Ioo 0 L₂) := by
  have hg_slice : ContinuousOn (fun p : ℝ × ℝ ↦ g (p, s)) (Icc 0 L₁ ×ˢ Icc 0 L₂) :=
    hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hp ↦ ⟨hp, hs⟩
  exact (hg_slice.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private lemma rectSetIntegral_eq_intervalIntegral {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (φ : ℝ → ℝ → ℝ) (hφ : IntegrableOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Ioo 0 L₁ ×ˢ Ioo 0 L₂)) :
    (∫ p in Ioo 0 L₁ ×ˢ Ioo 0 L₂, φ p.1 p.2) = ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, φ x y := by
  have hφ' : Integrable (fun p : ℝ × ℝ ↦ φ p.1 p.2)
      ((volume.restrict (Ioo 0 L₁)).prod (volume.restrict (Ioo 0 L₂))) := by
    rw [Measure.prod_restrict]; exact hφ
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ φ p.1 p.2) hφ',
    intervalIntegral.integral_of_le hL₁.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [intervalIntegral.integral_of_le hL₂.le, integral_Ioc_eq_integral_Ioo]

private lemma rectIBP_x {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (v uxx ux vx : ℝ → ℝ → ℝ)
    (hint1 : IntegrableOn (fun p : ℝ × ℝ ↦ (-uxx p.1 p.2) * v p.1 p.2) (Ioo 0 L₁ ×ˢ Ioo 0 L₂))
    (hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ ux p.1 p.2 * vx p.1 p.2) (Ioo 0 L₁ ×ˢ Ioo 0 L₂))
    (h1d : ∀ y ∈ Ioo 0 L₂,
      (∫ x in Ioo 0 L₁, (-uxx x y) * v x y) = ∫ x in Ioo 0 L₁, ux x y * vx x y) :
    (∫ p in Ioo 0 L₁ ×ˢ Ioo 0 L₂, (-uxx p.1 p.2) * v p.1 p.2) =
      ∫ p in Ioo 0 L₁ ×ˢ Ioo 0 L₂, ux p.1 p.2 * vx p.1 p.2 := by
  have hr1 : (∫ p in Ioo 0 L₁ ×ˢ Ioo 0 L₂, (-uxx p.1 p.2) * v p.1 p.2) =
      ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (-uxx x y) * v x y :=
    rectSetIntegral_eq_intervalIntegral hL₁ hL₂ (fun x y ↦ (-uxx x y) * v x y) hint1
  have hr2 : (∫ p in Ioo 0 L₁ ×ˢ Ioo 0 L₂, ux p.1 p.2 * vx p.1 p.2) =
      ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, ux x y * vx x y :=
    rectSetIntegral_eq_intervalIntegral hL₁ hL₂ (fun x y ↦ ux x y * vx x y) hint2
  rw [hr1, hr2]
  have h1_prod : Integrable (Function.uncurry fun x y ↦ (-uxx x y) * v x y)
      ((volume.restrict (Ioo 0 L₁)).prod (volume.restrict (Ioo 0 L₂))) := by
    rw [Measure.prod_restrict]; exact hint1
  have h2_prod : Integrable (Function.uncurry fun x y ↦ ux x y * vx x y)
      ((volume.restrict (Ioo 0 L₁)).prod (volume.restrict (Ioo 0 L₂))) := by
    rw [Measure.prod_restrict]; exact hint2
  have hswap1 := MeasureTheory.integral_integral_swap h1_prod
  have hswap2 := MeasureTheory.integral_integral_swap h2_prod
  rw [intervalIntegral.integral_of_le hL₁.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hL₁.le, integral_Ioc_eq_integral_Ioo]
  have heq1 : ∀ x, (∫ y in (0 : ℝ)..L₂, (-uxx x y) * v x y) = ∫ y in Ioo 0 L₂, (-uxx x y) * v x y :=
    fun _ ↦ by rw [intervalIntegral.integral_of_le hL₂.le, integral_Ioc_eq_integral_Ioo]
  have heq2 : ∀ x, (∫ y in (0 : ℝ)..L₂, ux x y * vx x y) = ∫ y in Ioo 0 L₂, ux x y * vx x y :=
    fun _ ↦ by rw [intervalIntegral.integral_of_le hL₂.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [heq1, heq2]; rw [hswap1, hswap2]
  exact setIntegral_congr_fun measurableSet_Ioo h1d

private lemma rectIBP_y {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (v uyy uy vy : ℝ → ℝ → ℝ)
    (hint1 : IntegrableOn (fun p : ℝ × ℝ ↦ (-uyy p.1 p.2) * v p.1 p.2) (Ioo 0 L₁ ×ˢ Ioo 0 L₂))
    (hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ uy p.1 p.2 * vy p.1 p.2) (Ioo 0 L₁ ×ˢ Ioo 0 L₂))
    (h1d : ∀ x ∈ Ioo 0 L₁,
      (∫ y in (0 : ℝ)..L₂, (-uyy x y) * v x y) = ∫ y in (0 : ℝ)..L₂, uy x y * vy x y) :
    (∫ p in Ioo 0 L₁ ×ˢ Ioo 0 L₂, (-uyy p.1 p.2) * v p.1 p.2) =
      ∫ p in Ioo 0 L₁ ×ˢ Ioo 0 L₂, uy p.1 p.2 * vy p.1 p.2 := by
  have hr1 : (∫ p in Ioo 0 L₁ ×ˢ Ioo 0 L₂, (-uyy p.1 p.2) * v p.1 p.2) =
      ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (-uyy x y) * v x y :=
    rectSetIntegral_eq_intervalIntegral hL₁ hL₂ (fun x y ↦ (-uyy x y) * v x y) hint1
  have hr2 : (∫ p in Ioo 0 L₁ ×ˢ Ioo 0 L₂, uy p.1 p.2 * vy p.1 p.2) =
      ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, uy x y * vy x y :=
    rectSetIntegral_eq_intervalIntegral hL₁ hL₂ (fun x y ↦ uy x y * vy x y) hint2
  rw [hr1, hr2, intervalIntegral.integral_of_le hL₁.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hL₁.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h1d

private lemma iteratedDeriv2_x_eq_fderiv2 {L₁ L₂ T : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hT : 0 < T)
    {u : ℝ → ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 2 (uncurry3 u) ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    {x y s : ℝ} (hx : x ∈ Ioo 0 L₁) (hy : y ∈ Ioo 0 L₂) (hs : s ∈ Ioo 0 T) :
    iteratedDeriv 2 (fun z ↦ u z y s) x =
      fderivWithin ℝ (fderivWithin ℝ (uncurry3 u) ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
        ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T) ((x, y), s) ((1, 0), 0) ((1, 0), 0) := by
  let S := (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T
  have hS_ud : UniqueDiffOn ℝ S :=
    ((uniqueDiffOn_Icc hL₁).prod (uniqueDiffOn_Icc hL₂)).prod (uniqueDiffOn_Icc hT)
  have hDu1_cd := hu.fderivWithin hS_ud (m := 1) (by norm_num)
  have hS_nhds : S ∈ 𝓝 ((x, y), s) := Filter.mem_of_superset
    (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo).mem_nhds ⟨⟨hx, hy⟩, hs⟩)
    (prod_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) Ioo_subset_Icc_self)
  have hDu2_at := ((hDu1_cd.differentiableOn one_ne_zero ((x, y), s)
    ⟨⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩,
      Ioo_subset_Icc_self hs⟩).hasFDerivWithinAt).hasFDerivAt
    hS_nhds
  have hd1 : HasDerivAt (fun z ↦ fderivWithin ℝ (uncurry3 u) S ((z, y), s) ((1, 0), 0))
      (fderivWithin ℝ (fderivWithin ℝ (uncurry3 u) S) S ((x, y), s) ((1, 0), 0) ((1, 0), 0)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (((1, 0), 0) : (ℝ × ℝ) × ℝ)).hasFDerivAt.comp_hasDerivAt x
      (hDu2_at.comp_hasDerivAt x
        (((hasDerivAt_id x).prodMk (hasDerivAt_const x y)).prodMk (hasDerivAt_const x s)))
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hd1.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact deriv_x_eq_fderivWithin_uncurry3 (hu.of_le (by norm_num)) hz
      (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hs))).deriv

private lemma iteratedDeriv2_y_eq_fderiv2 {L₁ L₂ T : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hT : 0 < T)
    {u : ℝ → ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 2 (uncurry3 u) ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    {x y s : ℝ} (hx : x ∈ Ioo 0 L₁) (hy : y ∈ Ioo 0 L₂) (hs : s ∈ Ioo 0 T) :
    iteratedDeriv 2 (fun w ↦ u x w s) y =
      fderivWithin ℝ (fderivWithin ℝ (uncurry3 u) ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
        ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T) ((x, y), s) ((0, 1), 0) ((0, 1), 0) := by
  let S := (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T
  have hS_ud : UniqueDiffOn ℝ S :=
    ((uniqueDiffOn_Icc hL₁).prod (uniqueDiffOn_Icc hL₂)).prod (uniqueDiffOn_Icc hT)
  have hDu1_cd := hu.fderivWithin hS_ud (m := 1) (by norm_num)
  have hS_nhds : S ∈ 𝓝 ((x, y), s) := Filter.mem_of_superset
    (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo).mem_nhds ⟨⟨hx, hy⟩, hs⟩)
    (prod_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) Ioo_subset_Icc_self)
  have hDu2_at := ((hDu1_cd.differentiableOn one_ne_zero ((x, y), s)
    ⟨⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩,
      Ioo_subset_Icc_self hs⟩).hasFDerivWithinAt).hasFDerivAt
    hS_nhds
  have hd1 : HasDerivAt (fun w ↦ fderivWithin ℝ (uncurry3 u) S ((x, w), s) ((0, 1), 0))
      (fderivWithin ℝ (fderivWithin ℝ (uncurry3 u) S) S ((x, y), s) ((0, 1), 0) ((0, 1), 0)) y :=
    (ContinuousLinearMap.apply ℝ ℝ (((0, 1), 0) : (ℝ × ℝ) × ℝ)).hasFDerivAt.comp_hasDerivAt y
      (hDu2_at.comp_hasDerivAt y
        (((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y s)))
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hd1.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with w hw
    exact deriv_y_eq_fderivWithin_uncurry3 (hu.of_le (by norm_num))
      (Ioo_subset_Icc_self hx) hw (Ioo_subset_Icc_self hs))).deriv

private lemma rect_eq_zero_of_eq_zero {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {g : ℝ → ℝ → ℝ} (hg : ∀ x ∈ Icc 0 L₁, ∀ y ∈ Icc 0 L₂, g x y = 0) :
    (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, g x y) = 0 := by
  rw [intervalIntegral.integral_congr (fun x hx ↦ by
    rw [uIcc_of_le hL₁.le] at hx
    exact intervalIntegral.integral_congr (fun y hy ↦ by
      rw [uIcc_of_le hL₂.le] at hy; exact hg x hx y hy :
      EqOn (fun y ↦ g x y) (fun _ ↦ (0 : ℝ)) _) :
    EqOn (fun x ↦ ∫ y in (0 : ℝ)..L₂, g x y) (fun _ ↦ ∫ _ in (0 : ℝ)..L₂, (0 : ℝ)) _)]
  simp

private lemma rect_sub_add_cancel {Ω : Set (ℝ × ℝ)} {a b1 b2 c1 c2 : ℝ × ℝ → ℝ}
    (ha : IntegrableOn a Ω) (hb1 : IntegrableOn b1 Ω) (hb2 : IntegrableOn b2 Ω)
    (hc1 : IntegrableOn c1 Ω) (hc2 : IntegrableOn c2 Ω)
    (h1 : (∫ p in Ω, b1 p) = ∫ p in Ω, c1 p) (h2 : (∫ p in Ω, b2 p) = ∫ p in Ω, c2 p) :
    (∫ p in Ω, (a p - b1 p - b2 p + (c1 p + c2 p))) = ∫ p in Ω, a p := by
  have hs1 : (∫ p in Ω, a p) - (∫ p in Ω, b1 p) = ∫ p in Ω, (a p - b1 p) :=
    (integral_sub ha hb1).symm
  have hs2 : (∫ p in Ω, (a p - b1 p)) - (∫ p in Ω, b2 p) = ∫ p in Ω, (a p - b1 p - b2 p) :=
    (integral_sub (ha.sub hb1) hb2).symm
  have had : (∫ p in Ω, c1 p) + (∫ p in Ω, c2 p) = ∫ p in Ω, (c1 p + c2 p) :=
    (integral_add hc1 hc2).symm
  have hal : (∫ p in Ω, (a p - b1 p - b2 p)) + (∫ p in Ω, (c1 p + c2 p)) =
      ∫ p in Ω, (a p - b1 p - b2 p + (c1 p + c2 p)) :=
    (integral_add ((ha.sub hb1).sub hb2) (hc1.add hc2)).symm
  rw [← hal, ← had, ← hs2, ← hs1, h1, h2]; ring

/-- **Continuous 2D $L^2((0, L_1) \times (0, L_2))$ SFOR coupled-PDE energy stability**: for
$L_1, L_2 > 0$, $\beta \in (0, 1)$, and classical solutions
$u \in C^2([0, L_1] \times [0, L_2] \times [0, T])$,
$v \in C^1([0, L_1] \times [0, L_2] \times [0, T])$ with continuous $u_{\mathrm{delay}}, f$
satisfying homogeneous Dirichlet boundary conditions on $\partial\Omega \times [0, T]$
($v(0, y, s) = v(L_1, y, s) = v(x, 0, s) = v(x, L_2, s) = 0$), initial velocity
$v(x, y, 0) = 0$, and the 2D coupled SFOR PDE
$$v(x, y, s) = {}^C D_{0^+}^\beta u(x, y, \cdot)(s), \qquad
  {}^C D_{0^+}^\beta v(x, y, \cdot)(s) - (\partial_{xx} u + \partial_{yy} u)(x, y, s) +
    u_{\mathrm{delay}}(x, y, s) = f(x, y, s)$$
on $(0, L_1) \times (0, L_2) \times (0, T)$, genuine 2D spatial integration by parts (iterated 1D
IBP in $x$ and in $y$), Fubini's theorem, 2D Cauchy–Schwarz, and fractional coercivity yield for
every $t \in [0, T]$:
$$\|v(\cdot, \cdot, t)\|_{L^2(\Omega)}^2 + \|\nabla u(\cdot, \cdot, t)\|_{L^2(\Omega)}^2 \le
  \|\nabla u(\cdot, \cdot, 0)\|_{L^2(\Omega)}^2 + \frac{2}{\Gamma(\beta)} \int_0^t
    (t - s)^{\beta - 1} \|f(\cdot, \cdot, s) - u_{\mathrm{delay}}(\cdot, \cdot, s)\|_{L^2(\Omega)}
    \|v(\cdot, \cdot, s)\|_{L^2(\Omega)}\,\mathrm{d}s.$$ -/
theorem sfor_coupled_system_energy_stability_L2_2D {L₁ L₂ β T t : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hβ0 : 0 < β) (hβ1 : β < 1)
    {u v u_delay f : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.1.2 p.2)
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    (hv : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ v p.1.1 p.1.2 p.2)
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    (hu_delay : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ u_delay p.1.1 p.1.2 p.2)
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    (hf : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    (hv_bc_x : ∀ y ∈ Icc 0 L₂, ∀ s ∈ Icc 0 T, v 0 y s = 0 ∧ v L₁ y s = 0)
    (hv_bc_y : ∀ x ∈ Icc 0 L₁, ∀ s ∈ Icc 0 T, v x 0 s = 0 ∧ v x L₂ s = 0)
    (hv0 : ∀ x ∈ Icc 0 L₁, ∀ y ∈ Icc 0 L₂, v x y 0 = 0)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Ioo 0 T,
      v x y s = caputoDeriv β 0 (fun r ↦ u x y r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Ioo 0 T,
      caputoDeriv β 0 (fun r ↦ v x y r) s -
        (iteratedDeriv 2 (fun z ↦ u z y s) x + iteratedDeriv 2 (fun w ↦ u x w s) y) +
        u_delay x y s = f x y s)
    (ht : t ∈ Icc 0 T) :
    (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, v x y t ^ 2) +
        (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
          deriv (fun z ↦ u z y t) x ^ 2 + deriv (fun w ↦ u x w t) y ^ 2) ≤
      (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
        deriv (fun z ↦ u z y 0) x ^ 2 + deriv (fun w ↦ u x w 0) y ^ 2) +
        (2 / Real.Gamma β) * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) *
          (Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (f x y s - u_delay x y s) ^ 2) *
            Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, v x y s ^ 2)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [rect_eq_zero_of_eq_zero hL₁ hL₂ fun x hx y hy ↦ by rw [hv0 x hx y hy, zero_pow two_ne_zero],
      zero_add]
    simp
  · have hT : 0 < T := ht_pos.trans_le ht.2
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
    let S : Set ((ℝ × ℝ) × ℝ) := (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T
    let Ω : Set (ℝ × ℝ) := Ioo 0 L₁ ×ˢ Ioo 0 L₂
    have hΩ_meas : MeasurableSet Ω := measurableSet_Ioo.prod measurableSet_Ioo
    have hS_ud : UniqueDiffOn ℝ S :=
      ((uniqueDiffOn_Icc hL₁).prod (uniqueDiffOn_Icc hL₂)).prod (uniqueDiffOn_Icc hT)
    let Du1 := fderivWithin ℝ (uncurry3 u) S
    let Du2 := fderivWithin ℝ Du1 S
    let Dv1 := fderivWithin ℝ (uncurry3 v) S
    have hDu1_cd : ContDiffOn ℝ 1 Du1 S := hu.fderivWithin hS_ud (m := 1) (by norm_num)
    have hDu2_cont : ContinuousOn Du2 S :=
      (hDu1_cd.fderivWithin hS_ud (m := 0) (by norm_num)).continuousOn
    have hDv1_cont : ContinuousOn Dv1 S := (hv.fderivWithin hS_ud (m :=
      0) (by norm_num)).continuousOn
    let ux : ℝ → ℝ → ℝ → ℝ := fun x y s ↦ Du1 ((x, y), s) ((1, 0), 0)
    let uy : ℝ → ℝ → ℝ → ℝ := fun x y s ↦ Du1 ((x, y), s) ((0, 1), 0)
    let uxx : ℝ → ℝ → ℝ → ℝ := fun x y s ↦ Du2 ((x, y), s) ((1, 0), 0) ((1, 0), 0)
    let uyy : ℝ → ℝ → ℝ → ℝ := fun x y s ↦ Du2 ((x, y), s) ((0, 1), 0) ((0, 1), 0)
    let vx : ℝ → ℝ → ℝ → ℝ := fun x y s ↦ Dv1 ((x, y), s) ((1, 0), 0)
    let vy : ℝ → ℝ → ℝ → ℝ := fun x y s ↦ Dv1 ((x, y), s) ((0, 1), 0)
    have hux_cont : ContinuousOn (uncurry3 ux) S :=
      hDu1_cd.continuousOn.clm_apply continuousOn_const
    have huy_cont : ContinuousOn (uncurry3 uy) S :=
      hDu1_cd.continuousOn.clm_apply continuousOn_const
    have huxx_cont : ContinuousOn (uncurry3 uxx) S :=
      (hDu2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
    have huyy_cont : ContinuousOn (uncurry3 uyy) S :=
      (hDu2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
    have hvx_cont : ContinuousOn (uncurry3 vx) S := hDv1_cont.clm_apply continuousOn_const
    have hvy_cont : ContinuousOn (uncurry3 vy) S := hDv1_cont.clm_apply continuousOn_const
    have hux_eq : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Icc 0 L₂, ∀ s ∈ Icc 0 T,
        deriv (fun z ↦ u z y s) x = ux x y s := fun _ hx _ hy _ hs ↦
      deriv_x_eq_fderivWithin_uncurry3 (hu.of_le (by norm_num)) hx hy hs
    have huy_eq : ∀ x ∈ Icc 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Icc 0 T,
        deriv (fun w ↦ u x w s) y = uy x y s := fun _ hx _ hy _ hs ↦
      deriv_y_eq_fderivWithin_uncurry3 (hu.of_le (by norm_num)) hx hy hs
    have hvx_eq : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Icc 0 L₂, ∀ s ∈ Icc 0 T,
        deriv (fun z ↦ v z y s) x = vx x y s := fun _ hx _ hy _ hs ↦
      deriv_x_eq_fderivWithin_uncurry3 hv hx hy hs
    have hvy_eq : ∀ x ∈ Icc 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Icc 0 T,
        deriv (fun w ↦ v x w s) y = vy x y s := fun _ hx _ hy _ hs ↦
      deriv_y_eq_fderivWithin_uncurry3 hv hx hy hs
    let Φ : ℝ → ℝ → ℝ → ℝ := fun x y s ↦
      v x y s * (f x y s - u_delay x y s + (uxx x y s + uyy x y s)) +
        (ux x y s * vx x y s + uy x y s * vy x y s)
    have hΦ_cont : ContinuousOn (uncurry3 Φ) S :=
      (hv.continuousOn.mul ((hf.sub hu_delay).add (huxx_cont.add huyy_cont))).add
        ((hux_cont.mul hvx_cont).add (huy_cont.mul hvy_cont))
    have hpt : ∀ p ∈ Ω,
        v p.1 p.2 t ^ 2 + (ux p.1 p.2 t ^ 2 + uy p.1 p.2 t ^ 2) -
            (ux p.1 p.2 0 ^ 2 + uy p.1 p.2 0 ^ 2) ≤
          (2 / Real.Gamma β) * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Φ p.1 p.2 s := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hv_t : ContDiffOn ℝ 1 (fun s ↦ v x y s) (Icc 0 T) :=
        hv.comp ((contDiffOn_const.prodMk contDiffOn_const).prodMk contDiffOn_id)
          fun _ hs ↦ ⟨⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩, hs⟩
      have hux_t : ContDiffOn ℝ 1 (fun s ↦ deriv (fun z ↦ u z y s) x) (Icc 0 T) :=
        (((ContinuousLinearMap.apply ℝ ℝ (((1, 0), 0) : (ℝ × ℝ) × ℝ)).contDiff.comp_contDiffOn
          hDu1_cd).comp ((contDiffOn_const.prodMk contDiffOn_const).prodMk contDiffOn_id)
          fun _ hs ↦ ⟨⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩, hs⟩).congr
          fun _ hs ↦ hux_eq x hx y (Ioo_subset_Icc_self hy) _ hs
      have huy_t : ContDiffOn ℝ 1 (fun s ↦ deriv (fun w ↦ u x w s) y) (Icc 0 T) :=
        (((ContinuousLinearMap.apply ℝ ℝ (((0, 1), 0) : (ℝ × ℝ) × ℝ)).contDiff.comp_contDiffOn
          hDu1_cd).comp ((contDiffOn_const.prodMk contDiffOn_const).prodMk contDiffOn_id)
          fun _ hs ↦ ⟨⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩, hs⟩).congr
          fun _ hs ↦ huy_eq x (Ioo_subset_Icc_self hx) y hy _ hs
      have hv_coer := fractional_weighted_coercivity_contDiffOn hβ0 hβ1 hv_t ht
      have hux_coer := fractional_weighted_coercivity_contDiffOn hβ0 hβ1 hux_t ht
      have huy_coer := fractional_weighted_coercivity_contDiffOn hβ0 hβ1 huy_t ht
      rw [hv0 x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy),
        zero_pow two_ne_zero, sub_zero] at hv_coer
      rw [hux_eq x hx y (Ioo_subset_Icc_self hy) t ht,
        hux_eq x hx y (Ioo_subset_Icc_self hy) 0 (left_mem_Icc.mpr hT.le)] at hux_coer
      rw [huy_eq x (Ioo_subset_Icc_self hx) y hy t ht,
        huy_eq x (Ioo_subset_Icc_self hx) y hy 0 (left_mem_Icc.mpr hT.le)] at huy_coer
      have hint_v := integrableOn_rpow_mul_of_continuousOn hβ0
        ((hv_t.continuousOn.mul (continuousOn_caputoDeriv hβ1 hT hv_t)).mono
          (Icc_subset_Icc_right ht.2))
      have hint_ux := integrableOn_rpow_mul_of_continuousOn hβ0
        ((hux_t.continuousOn.mul (continuousOn_caputoDeriv hβ1 hT hux_t)).mono
          (Icc_subset_Icc_right ht.2))
      have hint_uy := integrableOn_rpow_mul_of_continuousOn hβ0
        ((huy_t.continuousOn.mul (continuousOn_caputoDeriv hβ1 hT huy_t)).mono
          (Icc_subset_Icc_right ht.2))
      have hu_sl_x : ContDiffOn ℝ 2 (Function.uncurry fun z r ↦ u z y r) (Icc 0 L₁ ×ˢ Icc 0 T) :=
        hu.comp ((contDiffOn_fst.prodMk contDiffOn_const).prodMk contDiffOn_snd)
          fun _ hp ↦ ⟨⟨hp.1, Ioo_subset_Icc_self hy⟩, hp.2⟩
      have hu_sl_y : ContDiffOn ℝ 2 (Function.uncurry fun w r ↦ u x w r) (Icc 0 L₂ ×ˢ Icc 0 T) :=
        hu.comp ((contDiffOn_const.prodMk contDiffOn_fst).prodMk contDiffOn_snd)
          fun _ hp ↦ ⟨⟨Ioo_subset_Icc_self hx, hp.1⟩, hp.2⟩
      have hsum_eq :
          (∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (v x y s * caputoDeriv β 0 (fun r ↦ v x y r) s)) +
            ((∫ s in Ioo 0 t, (t - s) ^ (β - 1) *
              (deriv (fun z ↦ u z y s) x *
                caputoDeriv β 0 (fun r ↦ deriv (fun z ↦ u z y r) x) s)) +
            (∫ s in Ioo 0 t, (t - s) ^ (β - 1) *
              (deriv (fun w ↦ u x w s) y *
                caputoDeriv β 0 (fun r ↦ deriv (fun w ↦ u x w r) y) s))) =
            ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Φ x y s := by
        have hadd3 :
            (∫ s in Ioo 0 t,
                (t - s) ^ (β - 1) * (v x y s * caputoDeriv β 0 (fun r ↦ v x y r) s)) +
              ((∫ s in Ioo 0 t, (t - s) ^ (β - 1) *
                (deriv (fun z ↦ u z y s) x *
                  caputoDeriv β 0 (fun r ↦ deriv (fun z ↦ u z y r) x) s)) +
              (∫ s in Ioo 0 t, (t - s) ^ (β - 1) *
                (deriv (fun w ↦ u x w s) y *
                  caputoDeriv β 0 (fun r ↦ deriv (fun w ↦ u x w r) y) s))) =
            ∫ s in Ioo 0 t, ((t - s) ^ (β - 1) *
                (v x y s * caputoDeriv β 0 (fun r ↦ v x y r) s) +
              ((t - s) ^ (β - 1) *
                (deriv (fun z ↦ u z y s) x *
                  caputoDeriv β 0 (fun r ↦ deriv (fun z ↦ u z y r) x) s) +
              (t - s) ^ (β - 1) *
                (deriv (fun w ↦ u x w s) y *
                  caputoDeriv β 0 (fun r ↦ deriv (fun w ↦ u x w r) y) s))) :=
          setIntegral_add3 hint_v hint_ux hint_uy
        refine hadd3.trans (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_)
        have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hsIcc := Ioo_subset_Icc_self hsT
        have hpde_s : caputoDeriv β 0 (fun r ↦ v x y r) s =
            f x y s - u_delay x y s +
              (iteratedDeriv 2 (fun z ↦ u z y s) x + iteratedDeriv 2 (fun w ↦ u x w s) y) := by
          linarith [hpde x hx y hy s hsT]
        have hcomm_x : caputoDeriv β 0 (fun r ↦ deriv (fun z ↦ u z y r) x) s =
            deriv (fun z ↦ v z y s) x := by
          rw [← deriv_caputoDeriv_eq_caputoDeriv_deriv hL₁ hT hβ1 hu_sl_x hx hsT]
          exact Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
            exact (hv_eq z hz y hy s hsT).symm)
        have hcomm_y : caputoDeriv β 0 (fun r ↦ deriv (fun w ↦ u x w r) y) s =
            deriv (fun w ↦ v x w s) y := by
          rw [← deriv_caputoDeriv_eq_caputoDeriv_deriv hL₂ hT hβ1 hu_sl_y hy hsT]
          exact Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioo_mem_nhds hy.1 hy.2] with w hw
            exact (hv_eq x hx w hw s hsT).symm)
        rw [hpde_s, hcomm_x, hcomm_y,
          iteratedDeriv2_x_eq_fderiv2 hL₁ hL₂ hT hu hx hy hsT,
          iteratedDeriv2_y_eq_fderiv2 hL₁ hL₂ hT hu hx hy hsT,
          hux_eq x hx y (Ioo_subset_Icc_self hy) s hsIcc,
          huy_eq x (Ioo_subset_Icc_self hx) y hy s hsIcc,
          hvx_eq x hx y (Ioo_subset_Icc_self hy) s hsIcc,
          hvy_eq x (Ioo_subset_Icc_self hx) y hy s hsIcc]
        dsimp only [Φ]; ring
      have hadd_le := add_le_add hv_coer (add_le_add hux_coer huy_coer)
      rw [← mul_add, ← mul_add, hsum_eq] at hadd_le
      linarith
    have hint_prod := integrable_rpow_prod3_of_continuousOn (L₁ := L₁) (L₂ := L₂) hβ0 ht hΦ_cont
    have hint_xy : ∀ {g : (ℝ × ℝ) × ℝ → ℝ} {s : ℝ}, s ∈ Icc 0 T → ContinuousOn g S →
        IntegrableOn (fun p : ℝ × ℝ ↦ g (p, s)) Ω := fun hs hg ↦
      integrableOn_rectSlice hs hg
    have hint_lhs : IntegrableOn (fun p : ℝ × ℝ ↦
        v p.1 p.2 t ^ 2 + (ux p.1 p.2 t ^ 2 + uy p.1 p.2 t ^ 2) -
          (ux p.1 p.2 0 ^ 2 + uy p.1 p.2 0 ^ 2)) Ω :=
      ((hint_xy ht (hv.continuousOn.pow 2)).add
        ((hint_xy ht (hux_cont.pow 2)).add (hint_xy ht (huy_cont.pow 2)))).sub
        ((hint_xy (left_mem_Icc.mpr hT.le) (hux_cont.pow 2)).add
          (hint_xy (left_mem_Icc.mpr hT.le) (huy_cont.pow 2)))
    have hint_mono :
        ∫ p in Ω, (v p.1 p.2 t ^ 2 + (ux p.1 p.2 t ^ 2 + uy p.1 p.2 t ^ 2) -
            (ux p.1 p.2 0 ^ 2 + uy p.1 p.2 0 ^ 2)) ≤
          (2 / Real.Gamma β) *
            ∫ p in Ω, ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Φ p.1 p.2 s := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_lhs
        ((hint_prod.integral_prod_left).const_mul (2 / Real.Gamma β)) hΩ_meas hpt
    have hfub :
        ∫ p in Ω, ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * Φ p.1 p.2 s =
          ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * ∫ p in Ω, Φ p.1 p.2 s := by
      rw [MeasureTheory.integral_integral_swap hint_prod]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
        integral_const_mul ((t - s) ^ (β - 1)) (fun p : ℝ × ℝ ↦ Φ p.1 p.2 s)
    have hs_bound : ∀ s ∈ Ioo 0 t,
        ∫ p in Ω, Φ p.1 p.2 s ≤
          Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (f x y s - u_delay x y s) ^ 2) *
            Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, v x y s ^ 2) := by
      intro s hs
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hsIcc : s ∈ Icc 0 T := Ioo_subset_Icc_self hsT
      have hcancel_x :
          (∫ p in Ω, (-uxx p.1 p.2 s) * v p.1 p.2 s) =
            ∫ p in Ω, ux p.1 p.2 s * vx p.1 p.2 s := by
        refine rectIBP_x hL₁ hL₂ (fun x y ↦ v x y s) (fun x y ↦ uxx x y s)
          (fun x y ↦ ux x y s) (fun x y ↦ vx x y s)
          (hint_xy hsIcc (huxx_cont.neg.mul hv.continuousOn))
          (hint_xy hsIcc (hux_cont.mul hvx_cont)) fun y hy ↦ ?_
        have hu_x : ContDiffOn ℝ 2 (fun x ↦ u x y s) (Icc 0 L₁) :=
          hu.comp ((contDiffOn_id.prodMk contDiffOn_const).prodMk contDiffOn_const)
            fun _ hx ↦ ⟨⟨hx, Ioo_subset_Icc_self hy⟩, hsIcc⟩
        have hv_x : ContDiffOn ℝ 1 (fun x ↦ v x y s) (Icc 0 L₁) :=
          hv.comp ((contDiffOn_id.prodMk contDiffOn_const).prodMk contDiffOn_const)
            fun _ hx ↦ ⟨⟨hx, Ioo_subset_Icc_self hy⟩, hsIcc⟩
        have hibp := intervalIntegral_neg_iteratedDeriv_two_mul hL₁ hu_x hv_x
          (hv_bc_x y (Ioo_subset_Icc_self hy) s hsIcc).1
          (hv_bc_x y (Ioo_subset_Icc_self hy) s hsIcc).2
        rw [intervalIntegral.integral_of_le hL₁.le, intervalIntegral.integral_of_le hL₁.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
        have h1 : (∫ x in Ioo 0 L₁, (-uxx x y s) * v x y s) =
            ∫ x in Ioo 0 L₁, (-iteratedDeriv 2 (fun z ↦ u z y s) x) * v x y s :=
          setIntegral_congr_fun measurableSet_Ioo
            fun x hx ↦ by rw [iteratedDeriv2_x_eq_fderiv2 hL₁ hL₂ hT hu hx hy hsT]
        have h2 : (∫ x in Ioo 0 L₁, ux x y s * vx x y s) =
            ∫ x in Ioo 0 L₁, deriv (fun z ↦ u z y s) x * deriv (fun z ↦ v z y s) x :=
          setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
            rw [hux_eq x hx y (Ioo_subset_Icc_self hy) s hsIcc,
              hvx_eq x hx y (Ioo_subset_Icc_self hy) s hsIcc]
        rw [h1, h2, hibp]
      have hcancel_y :
          (∫ p in Ω, (-uyy p.1 p.2 s) * v p.1 p.2 s) =
            ∫ p in Ω, uy p.1 p.2 s * vy p.1 p.2 s := by
        refine rectIBP_y hL₁ hL₂ (fun x y ↦ v x y s) (fun x y ↦ uyy x y s)
          (fun x y ↦ uy x y s) (fun x y ↦ vy x y s)
          (hint_xy hsIcc (huyy_cont.neg.mul hv.continuousOn))
          (hint_xy hsIcc (huy_cont.mul hvy_cont)) fun x hx ↦ ?_
        have hu_y : ContDiffOn ℝ 2 (fun y ↦ u x y s) (Icc 0 L₂) :=
          hu.comp ((contDiffOn_const.prodMk contDiffOn_id).prodMk contDiffOn_const)
            fun _ hy ↦ ⟨⟨Ioo_subset_Icc_self hx, hy⟩, hsIcc⟩
        have hv_y : ContDiffOn ℝ 1 (fun y ↦ v x y s) (Icc 0 L₂) :=
          hv.comp ((contDiffOn_const.prodMk contDiffOn_id).prodMk contDiffOn_const)
            fun _ hy ↦ ⟨⟨Ioo_subset_Icc_self hx, hy⟩, hsIcc⟩
        have hibp := intervalIntegral_neg_iteratedDeriv_two_mul hL₂ hu_y hv_y
          (hv_bc_y x (Ioo_subset_Icc_self hx) s hsIcc).1
          (hv_bc_y x (Ioo_subset_Icc_self hx) s hsIcc).2
        have h1 : (∫ y in (0 : ℝ)..L₂, (-uyy x y s) * v x y s) =
            ∫ y in (0 : ℝ)..L₂, (-iteratedDeriv 2 (fun w ↦ u x w s) y) * v x y s := by
          rw [intervalIntegral.integral_of_le hL₂.le, intervalIntegral.integral_of_le hL₂.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo
            fun y hy ↦ by rw [iteratedDeriv2_y_eq_fderiv2 hL₁ hL₂ hT hu hx hy hsT]
        have h2 : (∫ y in (0 : ℝ)..L₂, uy x y s * vy x y s) =
            ∫ y in (0 : ℝ)..L₂, deriv (fun w ↦ u x w s) y * deriv (fun w ↦ v x w s) y := by
          rw [intervalIntegral.integral_of_le hL₂.le, intervalIntegral.integral_of_le hL₂.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
            rw [huy_eq x (Ioo_subset_Icc_self hx) y hy s hsIcc,
              hvy_eq x (Ioo_subset_Icc_self hx) y hy s hsIcc]
        rw [h1, h2, hibp]
      have ha : IntegrableOn (fun p : ℝ × ℝ ↦ (f p.1 p.2 s - u_delay p.1 p.2 s) * v p.1 p.2 s) Ω :=
        hint_xy hsIcc ((hf.sub hu_delay).mul hv.continuousOn)
      have hb1 : IntegrableOn (fun p : ℝ × ℝ ↦ (-uxx p.1 p.2 s) * v p.1 p.2 s) Ω :=
        hint_xy hsIcc (huxx_cont.neg.mul hv.continuousOn)
      have hb2 : IntegrableOn (fun p : ℝ × ℝ ↦ (-uyy p.1 p.2 s) * v p.1 p.2 s) Ω :=
        hint_xy hsIcc (huyy_cont.neg.mul hv.continuousOn)
      have hc1 : IntegrableOn (fun p : ℝ × ℝ ↦ ux p.1 p.2 s * vx p.1 p.2 s) Ω :=
        hint_xy hsIcc (hux_cont.mul hvx_cont)
      have hc2 : IntegrableOn (fun p : ℝ × ℝ ↦ uy p.1 p.2 s * vy p.1 p.2 s) Ω :=
        hint_xy hsIcc (huy_cont.mul hvy_cont)
      have hcongr_Φ : (∫ p in Ω, Φ p.1 p.2 s) =
          ∫ p in Ω, ((f p.1 p.2 s - u_delay p.1 p.2 s) * v p.1 p.2 s -
            (-uxx p.1 p.2 s) * v p.1 p.2 s - (-uyy p.1 p.2 s) * v p.1 p.2 s +
            (ux p.1 p.2 s * vx p.1 p.2 s + uy p.1 p.2 s * vy p.1 p.2 s)) :=
        setIntegral_congr_fun hΩ_meas fun _ _ ↦ by dsimp only [Φ]; ring
      have hr_a : (∫ p in Ω, (f p.1 p.2 s - u_delay p.1 p.2 s) * v p.1 p.2 s) =
          ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (f x y s - u_delay x y s) * v x y s :=
        rectSetIntegral_eq_intervalIntegral hL₁ hL₂
          (fun x y ↦ (f x y s - u_delay x y s) * v x y s) ha
      have hcancel := rect_sub_add_cancel ha hb1 hb2 hc1 hc2 hcancel_x hcancel_y
      exact (hcongr_Φ.trans (hcancel.trans hr_a)).trans_le
        (rectIntegral_mul_le_sqrt_mul_sqrt hL₁ hL₂
          ((hf.sub hu_delay).comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hp ↦ ⟨hp, hsIcc⟩)
          (hv.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hp ↦ ⟨hp, hsIcc⟩))
    have hint_s_lhs : IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * ∫ p in Ω, Φ p.1 p.2 s) (Ioo 0 t) :=
      IntegrableOn.congr_fun hint_prod.integral_prod_right
        (fun s _ ↦ integral_const_mul ((t - s) ^ (β - 1)) (fun p : ℝ × ℝ ↦ Φ p.1 p.2 s))
        measurableSet_Ioo
    have hint_s_rhs : IntegrableOn (fun s ↦ (t - s) ^ (β - 1) *
        (Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (f x y s - u_delay x y s) ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, v x y s ^ 2))) (Ioo 0 t) :=
      integrableOn_rpow_mul_of_continuousOn hβ0
        (((continuousOn_rectIntegral_of_continuousOn hL₁ hL₂
            ((hf.sub hu_delay).pow 2)).sqrt.mul
          (continuousOn_rectIntegral_of_continuousOn hL₁ hL₂
            (hv.continuousOn.pow 2)).sqrt).mono
          (Icc_subset_Icc_right ht.2))
    have houter :
        ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * ∫ p in Ω, Φ p.1 p.2 s ≤
          ∫ s in Ioo 0 t, (t - s) ^ (β - 1) *
            (Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (f x y s - u_delay x y s) ^ 2) *
              Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, v x y s ^ 2)) :=
      setIntegral_mono_on hint_s_lhs hint_s_rhs measurableSet_Ioo fun s hs ↦
        mul_le_mul_of_nonneg_left (hs_bound s hs) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    have hlhs_split :
        ∫ p in Ω, (v p.1 p.2 t ^ 2 + (ux p.1 p.2 t ^ 2 + uy p.1 p.2 t ^ 2) -
            (ux p.1 p.2 0 ^ 2 + uy p.1 p.2 0 ^ 2)) =
          (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, v x y t ^ 2) +
            (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
              deriv (fun z ↦ u z y t) x ^ 2 + deriv (fun w ↦ u x w t) y ^ 2) -
            (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
              deriv (fun z ↦ u z y 0) x ^ 2 + deriv (fun w ↦ u x w 0) y ^ 2) := by
      have hv_i := hint_xy ht (hv.continuousOn.pow 2)
      have hut_i := hint_xy ht ((hux_cont.pow 2).add (huy_cont.pow 2))
      have hu0_i := hint_xy (left_mem_Icc.mpr hT.le) ((hux_cont.pow 2).add (huy_cont.pow 2))
      have hadd_i : (∫ p in Ω, v p.1 p.2 t ^ 2) +
          (∫ p in Ω, (ux p.1 p.2 t ^ 2 + uy p.1 p.2 t ^ 2)) =
          ∫ p in Ω, (v p.1 p.2 t ^ 2 + (ux p.1 p.2 t ^ 2 + uy p.1 p.2 t ^ 2)) :=
        (integral_add hv_i hut_i).symm
      have hsub_i : (∫ p in Ω, (v p.1 p.2 t ^ 2 + (ux p.1 p.2 t ^ 2 + uy p.1 p.2 t ^ 2))) -
          (∫ p in Ω, (ux p.1 p.2 0 ^ 2 + uy p.1 p.2 0 ^ 2)) =
          ∫ p in Ω, (v p.1 p.2 t ^ 2 + (ux p.1 p.2 t ^ 2 + uy p.1 p.2 t ^ 2) -
            (ux p.1 p.2 0 ^ 2 + uy p.1 p.2 0 ^ 2)) :=
        (integral_sub (hv_i.add hut_i) hu0_i).symm
      have hrv := rectSetIntegral_eq_intervalIntegral hL₁ hL₂ (fun x y ↦ v x y t ^ 2) hv_i
      have hrt := rectSetIntegral_eq_intervalIntegral hL₁ hL₂
        (fun x y ↦ ux x y t ^ 2 + uy x y t ^ 2) hut_i
      have hr0 := rectSetIntegral_eq_intervalIntegral hL₁ hL₂
        (fun x y ↦ ux x y 0 ^ 2 + uy x y 0 ^ 2) hu0_i
      rw [← hsub_i, ← hadd_i, hrv, hrt, hr0]
      have hcongr_grad : ∀ s ∈ Icc 0 T,
          (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, ux x y s ^ 2 + uy x y s ^ 2) =
            ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
              deriv (fun z ↦ u z y s) x ^ 2 + deriv (fun w ↦ u x w s) y ^ 2 := by
        intro s hs
        rw [intervalIntegral.integral_of_le hL₁.le, intervalIntegral.integral_of_le hL₁.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        rw [intervalIntegral.integral_of_le hL₂.le, intervalIntegral.integral_of_le hL₂.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
          rw [hux_eq x hx y (Ioo_subset_Icc_self hy) s hs,
            huy_eq x (Ioo_subset_Icc_self hx) y hy s hs]
      rw [hcongr_grad t ht, hcongr_grad 0 (left_mem_Icc.mpr hT.le)]
    have hmul := mul_le_mul_of_nonneg_left houter (div_nonneg two_pos.le hGβ.le)
    rw [hlhs_split, hfub] at hint_mono
    linarith

/-- **Uniform-in-time 2D $L^2((0, L_1) \times (0, L_2))$ SFOR stability bound**: under
$L^2(\Omega)$ sup-norm bounds $\|u_{\mathrm{delay}}(\cdot, \cdot, s)\|_{L^2(\Omega)} \le M_d$ and
$\|f(\cdot, \cdot, s)\|_{L^2(\Omega)} \le M_f$ for $s \in [0, T]$,
$$\|v(\cdot, \cdot, t)\|_{L^2(\Omega)} + \|\nabla u(\cdot, \cdot, t)\|_{L^2(\Omega)} \le
  \sqrt{2}\|\nabla u(\cdot, \cdot, 0)\|_{L^2(\Omega)} +
    \frac{4 T^\beta}{\Gamma(\beta + 1)}(M_d + M_f).$$ -/
theorem sfor_coupled_system_energy_stability_L2_2D_sup {L₁ L₂ β T M_d M_f : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hMd : 0 ≤ M_d) (hMf : 0 ≤ M_f)
    {u v u_delay f : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.1.2 p.2)
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    (hv : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ v p.1.1 p.1.2 p.2)
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    (hu_delay : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ u_delay p.1.1 p.1.2 p.2)
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    (hf : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T))
    (hv_bc_x : ∀ y ∈ Icc 0 L₂, ∀ s ∈ Icc 0 T, v 0 y s = 0 ∧ v L₁ y s = 0)
    (hv_bc_y : ∀ x ∈ Icc 0 L₁, ∀ s ∈ Icc 0 T, v x 0 s = 0 ∧ v x L₂ s = 0)
    (hv0 : ∀ x ∈ Icc 0 L₁, ∀ y ∈ Icc 0 L₂, v x y 0 = 0)
    (hv_eq : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Ioo 0 T,
      v x y s = caputoDeriv β 0 (fun r ↦ u x y r) s)
    (hpde : ∀ x ∈ Ioo 0 L₁, ∀ y ∈ Ioo 0 L₂, ∀ s ∈ Ioo 0 T,
      caputoDeriv β 0 (fun r ↦ v x y r) s -
        (iteratedDeriv 2 (fun z ↦ u z y s) x + iteratedDeriv 2 (fun w ↦ u x w s) y) +
        u_delay x y s = f x y s)
    (hu_delay_bd : ∀ s ∈ Icc 0 T,
      Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, u_delay x y s ^ 2) ≤ M_d)
    (hf_bd : ∀ s ∈ Icc 0 T,
      Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, f x y s ^ 2) ≤ M_f) :
    ∀ t ∈ Icc 0 T,
      Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, v x y t ^ 2) +
          Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
            deriv (fun z ↦ u z y t) x ^ 2 + deriv (fun w ↦ u x w t) y ^ 2) ≤
        Real.sqrt 2 * Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
            deriv (fun z ↦ u z y 0) x ^ 2 + deriv (fun w ↦ u x w 0) y ^ 2) +
          (4 * T ^ β / Real.Gamma (β + 1)) * (M_d + M_f) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · intro t ht; have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
    rw [rect_eq_zero_of_eq_zero hL₁ hL₂ fun x hx y hy ↦ by rw [hv0 x hx y hy, zero_pow two_ne_zero],
      Real.sqrt_zero, zero_add, Real.zero_rpow hβ0.ne', mul_zero, zero_div, zero_mul, add_zero]
    have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
      deriv (fun z ↦ u z y 0) x ^ 2 + deriv (fun w ↦ u x w 0) y ^ 2)]
  · let S := (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Icc 0 T
    have hS_ud : UniqueDiffOn ℝ S :=
      ((uniqueDiffOn_Icc hL₁).prod (uniqueDiffOn_Icc hL₂)).prod (uniqueDiffOn_Icc hT_pos)
    let ux : ℝ → ℝ → ℝ → ℝ := fun x y s ↦ fderivWithin ℝ (uncurry3 u) S ((x, y), s) ((1, 0), 0)
    let uy : ℝ → ℝ → ℝ → ℝ := fun x y s ↦ fderivWithin ℝ (uncurry3 u) S ((x, y), s) ((0, 1), 0)
    have hux_cont : ContinuousOn (uncurry3 ux) S :=
      (hu.fderivWithin hS_ud (m := 1) (by norm_num)).continuousOn.clm_apply continuousOn_const
    have huy_cont : ContinuousOn (uncurry3 uy) S :=
      (hu.fderivWithin hS_ud (m := 1) (by norm_num)).continuousOn.clm_apply continuousOn_const
    have hgrad_norm_cont :
        ContinuousOn (fun s ↦ Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
          deriv (fun z ↦ u z y s) x ^ 2 + deriv (fun w ↦ u x w s) y ^ 2)) (Icc 0 T) := by
      refine (continuousOn_rectIntegral_of_continuousOn hL₁ hL₂
        ((hux_cont.pow 2).add (huy_cont.pow 2))).sqrt.congr fun s hs ↦ ?_
      congr 1
      rw [intervalIntegral.integral_of_le hL₁.le, intervalIntegral.integral_of_le hL₁.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [intervalIntegral.integral_of_le hL₂.le, intervalIntegral.integral_of_le hL₂.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
        rw [deriv_x_eq_fderivWithin_uncurry3 (hu.of_le (by norm_num)) hx
            (Ioo_subset_Icc_self hy) hs,
          deriv_y_eq_fderivWithin_uncurry3 (hu.of_le (by norm_num))
            (Ioo_subset_Icc_self hx) hy hs]; rfl
    refine supremum_energy_bootstrap hβ0 hT (add_nonneg hMd hMf)
      (continuousOn_rectIntegral_of_continuousOn hL₁ hL₂ (hv.continuousOn.pow 2)).sqrt
      hgrad_norm_cont
      (G := fun s ↦ Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (f x y s -
        u_delay x y s) ^ 2))
      (continuousOn_rectIntegral_of_continuousOn hL₁ hL₂ ((hf.sub hu_delay).pow 2)).sqrt
      (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
      (fun s hs ↦ ?_) (fun t ht ↦ ?_)
    · have htri := sqrt_rectIntegral_sub_sq_le hL₁ hL₂ (g := fun x y ↦ f x y s)
        (h := fun x y ↦ u_delay x y s)
        (hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hp ↦ ⟨hp, hs⟩)
        (hu_delay.comp (continuousOn_id.prodMk continuousOn_const) fun _ hp ↦ ⟨hp, hs⟩)
      linarith [hf_bd s hs, hu_delay_bd s hs]
    · have h1 : Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, v x y t ^ 2) ^ 2 =
          ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, v x y t ^ 2 := Real.sq_sqrt
        (intervalIntegral.integral_nonneg hL₁.le fun _ _ ↦
          intervalIntegral.integral_nonneg hL₂.le fun _ _ ↦ sq_nonneg _)
      have h2 : Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
            deriv (fun z ↦ u z y t) x ^ 2 + deriv (fun w ↦ u x w t) y ^ 2) ^ 2 =
          ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
            deriv (fun z ↦ u z y t) x ^ 2 + deriv (fun w ↦ u x w t) y ^ 2 := Real.sq_sqrt
        (intervalIntegral.integral_nonneg hL₁.le fun _ _ ↦
          intervalIntegral.integral_nonneg hL₂.le fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      have h3 : Real.sqrt (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
            deriv (fun z ↦ u z y 0) x ^ 2 + deriv (fun w ↦ u x w 0) y ^ 2) ^ 2 =
          ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
            deriv (fun z ↦ u z y 0) x ^ 2 + deriv (fun w ↦ u x w 0) y ^ 2 := Real.sq_sqrt
        (intervalIntegral.integral_nonneg hL₁.le fun _ _ ↦
          intervalIntegral.integral_nonneg hL₂.le fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [h1, h2, h3]
      exact sfor_coupled_system_energy_stability_L2_2D hL₁ hL₂ hβ0 hβ1
        hu hv hu_delay hf hv_bc_x hv_bc_y hv0 hv_eq hpde ht

/-- **Concrete non-vacuity witness for `sfor_coupled_system_energy_stability_L2_2D`**: on
$[0, \pi] \times [0, \pi] \times [0, 1]$ with $\beta = 1/4$, the smooth classical solution
$u(x, y, t) = \sin(x)\sin(y)(1 + t^2)$,
$v(x, y, t) = \sin(x)\sin(y)\frac{2}{\Gamma(11/4)} t^{7/4}$,
$u_{\mathrm{delay}} = 0$,
$f(x, y, t) = \sin(x)\sin(y)(\frac{2}{\Gamma(5/2)} t^{3/2} + 2(1 + t^2))$
satisfies every hypothesis of `sfor_coupled_system_energy_stability_L2_2D` with strictly positive
gradient and velocity energies. -/
theorem sfor_coupled_system_energy_stability_L2_2D_witness :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ Real.sin x * Real.sin y * (1 + t ^ 2)
    let v : ℝ → ℝ → ℝ → ℝ :=
      fun x y t ↦ Real.sin x * Real.sin y * ((2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ))
    let f : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
      Real.sin x * Real.sin y * ((2 / Real.Gamma (5 / 2)) * t ^ (3 / 2 : ℝ) + 2 * (1 + t ^ 2))
    (0 < ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, v x y 1 ^ 2) ∧
      (0 < ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
        deriv (fun z ↦ u z y 0) x ^ 2 + deriv (fun w ↦ u x w 0) y ^ 2) ∧
      (∀ y ∈ Icc (0 : ℝ) Real.pi, ∀ s ∈ Icc (0 : ℝ) 1, u 0 y s = 0 ∧ u Real.pi y s = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, ∀ s ∈ Icc (0 : ℝ) 1, u x 0 s = 0 ∧ u x Real.pi s = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, v x y t ^ 2) +
            (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
              deriv (fun z ↦ u z y t) x ^ 2 + deriv (fun w ↦ u x w t) y ^ 2) ≤
          (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
            deriv (fun z ↦ u z y 0) x ^ 2 + deriv (fun w ↦ u x w 0) y ^ 2) +
            (2 / Real.Gamma (1 / 4)) * ∫ s in Ioo 0 t, (t - s) ^ ((1 / 4 : ℝ) - 1) *
              (Real.sqrt (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, (f x y s - 0) ^ 2) *
                Real.sqrt (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, v x y s ^ 2))) := by
  intro u v f
  have hu_cd : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.1.2 p.2)
      ((Icc 0 Real.pi ×ˢ Icc 0 Real.pi) ×ˢ Icc 0 1) :=
    (((Real.contDiff_sin.comp (contDiff_fst.comp contDiff_fst)).mul
      (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_fst))).mul
      (contDiff_const.add (contDiff_snd.pow 2))).contDiffOn
  have hv_cd : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ v p.1.1 p.1.2 p.2)
      ((Icc 0 Real.pi ×ˢ Icc 0 Real.pi) ×ˢ Icc 0 1) :=
    (((Real.contDiff_sin.comp (contDiff_fst.comp contDiff_fst)).mul
      (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_fst))).mul
      (contDiff_const.mul
        ((Real.contDiff_rpow_const_of_le (p := 7 / 4) (n := 1) (by norm_num)).comp
          contDiff_snd))).contDiffOn
  have hf_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((Icc 0 Real.pi ×ˢ Icc 0 Real.pi) ×ˢ Icc 0 1) :=
    (((Real.continuous_sin.comp (continuous_fst.comp continuous_fst)).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))).mul
      ((continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp continuous_snd)).add
        (continuous_const.mul (continuous_const.add (continuous_snd.pow 2))))).continuousOn
  have hv_bc_x : ∀ y ∈ Icc (0 : ℝ) Real.pi, ∀ s ∈ Icc (0 : ℝ) 1,
      v 0 y s = 0 ∧ v Real.pi y s = 0 := fun _ _ _ _ ↦ by simp [v]
  have hv_bc_y : ∀ x ∈ Icc (0 : ℝ) Real.pi, ∀ s ∈ Icc (0 : ℝ) 1,
      v x 0 s = 0 ∧ v x Real.pi s = 0 := fun _ _ _ _ ↦ by simp [v]
  have hv0 : ∀ x ∈ Icc (0 : ℝ) Real.pi, ∀ y ∈ Icc (0 : ℝ) Real.pi, v x y 0 = 0 :=
    fun _ _ _ _ ↦ by dsimp only [v]; rw [Real.zero_rpow (by norm_num), mul_zero, mul_zero]
  have huxx : ∀ x y s : ℝ,
      iteratedDeriv 2 (fun z ↦ u z y s) x = -(Real.sin x * Real.sin y * (1 + s ^ 2)) := by
    intro x y s
    have h1 : deriv (fun z ↦ u z y s) = fun z ↦ Real.cos z * (Real.sin y * (1 + s ^ 2)) := by
      ext z
      have hfun : (fun z' ↦ u z' y s) = fun z' ↦ Real.sin z' * (Real.sin y * (1 + s ^ 2)) := by
        ext z'; dsimp only [u]; ring
      rw [hfun, ((Real.hasDerivAt_sin z).mul_const (Real.sin y * (1 + s ^ 2))).deriv]
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
      ((Real.hasDerivAt_cos x).mul_const (Real.sin y * (1 + s ^ 2))).deriv]; ring
  have huyy : ∀ x y s : ℝ,
      iteratedDeriv 2 (fun w ↦ u x w s) y = -(Real.sin x * Real.sin y * (1 + s ^ 2)) := by
    intro x y s
    have h1 : deriv (fun w ↦ u x w s) = fun w ↦ Real.cos w * (Real.sin x * (1 + s ^ 2)) := by
      ext w
      have hfun : (fun w' ↦ u x w' s) = fun w' ↦ Real.sin w' * (Real.sin x * (1 + s ^ 2)) := by
        ext w'; dsimp only [u]; ring
      rw [hfun, ((Real.hasDerivAt_sin w).mul_const (Real.sin x * (1 + s ^ 2))).deriv]
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
      ((Real.hasDerivAt_cos y).mul_const (Real.sin x * (1 + s ^ 2))).deriv]; ring
  have hv_pos : 0 < ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, v x y 1 ^ 2 := by
    let g1 : ℝ × ℝ → ℝ := fun p ↦ v p.2 p.1 1 ^ 2
    have hg1 : ContinuousOn g1 (Icc 0 Real.pi ×ˢ Icc 0 Real.pi) :=
      ((((Real.continuous_sin.comp continuous_snd).mul
        (Real.continuous_sin.comp continuous_fst)).mul continuous_const).pow 2).continuousOn
    refine intervalIntegral.integral_pos Real.pi_pos
      (continuousOn_intervalIntegral_of_continuousOn Real.pi_pos hg1)
      (fun x _ ↦ intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _)
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    refine intervalIntegral.integral_pos Real.pi_pos
      (((continuous_const.mul Real.continuous_sin).mul continuous_const).pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _)
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    dsimp only [v]; rw [Real.sin_pi_div_two, one_mul, one_mul, Real.one_rpow, mul_one]
    exact sq_pos_of_pos (div_pos two_pos (Real.Gamma_pos_of_pos (by norm_num)))
  have hgrad0_pos : 0 < ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
      deriv (fun z ↦ u z y 0) x ^ 2 + deriv (fun w ↦ u x w 0) y ^ 2 := by
    have hcongr :
        (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
          deriv (fun z ↦ u z y 0) x ^ 2 + deriv (fun w ↦ u x w 0) y ^ 2) =
          ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
            (Real.cos x * Real.sin y) ^ 2 + (Real.sin x * Real.cos y) ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
      have hx_d : HasDerivAt (fun z ↦ u z y 0) (Real.cos x * Real.sin y) x := by
        have hfun : (fun z ↦ u z y 0) = fun z ↦ Real.sin z * Real.sin y := by ext z; simp [u]
        rw [hfun]; exact (Real.hasDerivAt_sin x).mul_const (Real.sin y)
      have hy_d : HasDerivAt (fun w ↦ u x w 0) (Real.sin x * Real.cos y) y := by
        have hfun : (fun w ↦ u x w 0) = fun w ↦ Real.sin w * Real.sin x := by
          ext w; dsimp only [u]; ring
        rw [hfun]; simpa [mul_comm] using (Real.hasDerivAt_sin y).mul_const (Real.sin x)
      rw [hx_d.deriv, hy_d.deriv]
    rw [hcongr]
    let g2 : ℝ × ℝ → ℝ := fun p ↦
      (Real.cos p.2 * Real.sin p.1) ^ 2 + (Real.sin p.2 * Real.cos p.1) ^ 2
    have hg2 : ContinuousOn g2 (Icc 0 Real.pi ×ˢ Icc 0 Real.pi) :=
      (((Real.continuous_cos.comp continuous_snd).mul
          (Real.continuous_sin.comp continuous_fst)).pow 2 |>.add
        (((Real.continuous_sin.comp continuous_snd).mul
          (Real.continuous_cos.comp continuous_fst)).pow 2)).continuousOn
    refine intervalIntegral.integral_pos Real.pi_pos
      (continuousOn_intervalIntegral_of_continuousOn Real.pi_pos hg2)
      (fun x _ ↦ intervalIntegral.integral_nonneg Real.pi_pos.le
        fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    refine intervalIntegral.integral_pos Real.pi_pos
      (((continuous_const.mul Real.continuous_sin).pow 2).add
        ((continuous_const.mul Real.continuous_cos).pow 2)).continuousOn
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by simp⟩
  refine ⟨hv_pos, hgrad0_pos, fun _ _ _ _ ↦ by simp [u], fun _ _ _ _ ↦ by simp [u], fun t ht ↦ ?_⟩
  exact sfor_coupled_system_energy_stability_L2_2D Real.pi_pos Real.pi_pos (by norm_num)
    (by norm_num)
    hu_cd hv_cd continuousOn_const hf_cont hv_bc_x hv_bc_y hv0
    (fun x _ y _ s hs ↦ (caputoDeriv_quarter_quad (Real.sin x * Real.sin y) s hs.1).symm)
    (fun x _ y _ s hs ↦ by
      rw [caputoDeriv_quarter_rpow74 (Real.sin x * Real.sin y) s hs.1, huxx x y s, huyy x y s]
      dsimp only [f]; ring) ht

end ContinuousL2Stability2D

end Papers.arxiv_2609_33406
