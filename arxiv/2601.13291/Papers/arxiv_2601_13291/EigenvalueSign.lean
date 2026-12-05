/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.GreensGmSign

import Papers.arxiv_2601_13291.GreensGmKernel
import Papers.arxiv_2601_13291.GreensGmProps
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dirichlet Eigenvalue Characterizations for $G_m$ and $H_{m,M}$

Formalizes Section 6 (`L921–1048`, `L1264–1313`) of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`)
under standard Lean axioms (with shifted-problem proofs in `EigenvalueSignShift.lean`):

* **Theorem `\ref{autovalorm}`**: `(π / (2 T))²` is the smallest positive Dirichlet eigenvalue
  of `z''(t) = -m z(-t)`, `z(-T) = z(T) = 0`, and `G_m > 0` on `I × I` iff `m < (π / (2 T))²`
  (`isDirichletEigenSimp_pi_div_two_sq`, `not_isDirichletEigenSimp_of_lt`, `theorem_autovalorm`).
* **Small-period eigenvalue `firstDirichletEigenFullSmall` & Corollary `\ref{coltmenor}`**: sharp
  repaired characterization for `0 < T ≤ 1` and `0 ≤ m < (π / (2 T))²` including `m = 0`
  (`firstDirichletEigenFullSmall`, `coltmenor_repaired`).
* **Remark Conjecture**: formal statement of the general-`T` Dirichlet eigenvalue conjecture
  (`ConjecturePosRegionDirichletEigen`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Common analytic helpers on `W^{2,1}([-T, T])` -/

private lemma sqrt_mul_lt_pi_div_two {T m : ℝ} (hT : 0 < T)
    (hm : m < (Real.pi / (2 * T)) ^ 2) : Real.sqrt m * T < Real.pi / 2 := by
  have h1 := (Real.sqrt_lt' (by positivity)).mpr hm
  calc
    Real.sqrt m * T < Real.pi / (2 * T) * T := mul_lt_mul_of_pos_right h1 hT
    _ = Real.pi / 2 := by field_simp [hT.ne']

/-- Almost every real number differs from any fixed point `c`. -/
lemma ae_ne_point (c : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := by
  rw [ae_iff]
  simp only [not_not, ofPred_eq_eq_singleton, Real.volume_singleton]

/-- A continuous function on `[a, b]` (`a < b`) that vanishes almost everywhere on
`(a, b]` vanishes everywhere on `[a, b]`. -/
lemma eq_zero_on_Icc_of_ae_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_ae : f =ᵐ[volume.restrict (Ioc a b ∪ Ioc b a)] 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  have hIoc : Ioc a b ∪ Ioc b a = Ioc a b := by
    rw [Ioc_eq_empty (not_lt.mpr hab.le), union_empty]
  rw [hIoc] at hf_ae
  have hIoo_eq : EqOn f 0 (Ioo a b) :=
    MeasureTheory.Measure.eqOn_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hf_ae)
      (hf_cont.mono Ioo_subset_Icc_self) continuousOn_const
      (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
  intro t ht
  have : (𝓝[Ioo a b] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ht)
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf_cont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    tendsto_const_nhds (eventually_nhdsWithin_of_forall fun _ hx ↦ hIoo_eq hx)

/-- An absolutely continuous function on `[a, b]` with derivative `0` almost everywhere on
`[a, b]` is constant on `[a, b]`. -/
lemma ac_eq_of_hasDerivAt_ae_zero {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg_ac : AbsolutelyContinuousOnInterval g a b)
    (hg_ae : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt g 0 t) :
    ∀ t ∈ Icc a b, g t = g a := by
  intro t ht
  have hsub := hg_ac.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hint : ∫ x in a..t, deriv g x = g t - g a := hsub.integral_deriv_eq_sub
  have hae_sub : ∀ᵐ x ∂volume.restrict (Ioc a t ∪ Ioc t a), deriv g x = 0 := by
    rw [Ioc_eq_empty (not_lt.mpr ht.1), union_empty]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hg_ae] with _ hx using hx.deriv
  have hzero : ∫ x in a..t, deriv g x = 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (hae_sub.mono fun _ h ↦ h.ge) hsub.intervalIntegrable_deriv).mpr hae_sub
  linarith

private lemma ac_comp_neg {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g (-T) T) :
    AbsolutelyContinuousOnInterval (fun t ↦ g (-t)) (-T) T := by
  have hint : IntervalIntegrable (fun x ↦ deriv g (-x)) volume (-T) T := by
    have h0 := (hg.intervalIntegrable_deriv.comp_mul_left (c := -1)).symm
    simpa [div_neg, div_one, neg_neg, neg_one_mul] using h0
  have hac := (contDiffOn_const (c := g T)).absolutelyContinuousOnInterval.sub
    (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine hac.congr fun t ht ↦ ?_
  rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
  have hsub : AbsolutelyContinuousOnInterval g (-t) T := hg.mono (by
    rw [uIcc_of_le (by linarith [ht.1] : -t ≤ T), uIcc_of_le (by linarith : -T ≤ T)]
    exact Icc_subset_Icc (by linarith [ht.2]) le_rfl)
  have heq : (∫ x in (-T)..t, deriv g (-x)) = ∫ x in (-t)..T, deriv g x := by
    simp [neg_neg]
  dsimp only [Pi.sub_apply]
  rw [heq, hsub.integral_deriv_eq_sub]; ring

/-- Right translation preserves absolute continuity on an interval. -/
lemma ac_comp_add_const {a b c : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g (a + c) (b + c)) :
    AbsolutelyContinuousOnInterval (fun x ↦ g (x + c)) a b := by
  have hint : IntervalIntegrable (fun x ↦ deriv g (x + c)) volume a b := by
    simpa [add_sub_cancel_right] using hg.intervalIntegrable_deriv.comp_add_right c
  have hac := (contDiffOn_const (c := g (a + c))).absolutelyContinuousOnInterval.add
    (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine hac.congr fun x hx ↦ ?_
  rw [uIcc_of_le hab] at hx
  have hsub : AbsolutelyContinuousOnInterval g (a + c) (x + c) := hg.mono (by
    rw [uIcc_of_le (by linarith [hx.1]), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith [hx.2]))
  dsimp only [Pi.add_apply]
  rw [intervalIntegral.integral_comp_add_right (f := deriv g) c, hsub.integral_deriv_eq_sub]
  ring

private lemma odd_part_w21_eq_zero {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    {z : ℝ → ℝ} (hz_w21 : IsW21On T z) (hzNeg : z (-T) = 0) (hzPos : z T = 0)
    (hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z) (deriv (deriv z) t) t)
    (hodd_eq : ∀ᵐ t ∂volume.restrict (symInterval T),
      deriv (deriv z) t - deriv (deriv z) (-t) = m * (z t - z (-t))) :
    ∀ t ∈ symInterval T, z (-t) = z t := by
  obtain ⟨hz_cd, hdz_ac⟩ := isW21On_iff.mp hz_w21
  have hz_ac : AbsolutelyContinuousOnInterval z (-T) T := by
    have hc := hz_cd; rw [symInterval_def, ← uIcc_of_le (by linarith : -T ≤ T)] at hc
    exact hc.absolutelyContinuousOnInterval
  let w : ℝ → ℝ := fun t ↦ z t - z (-t)
  let dw : ℝ → ℝ := fun t ↦ deriv z t + deriv z (-t)
  have hw_ac : AbsolutelyContinuousOnInterval w (-T) T := hz_ac.sub (ac_comp_neg hT hz_ac)
  have hdw_ac : AbsolutelyContinuousOnInterval dw (-T) T := hdz_ac.add (ac_comp_neg hT hdz_ac)
  let energy : ℝ → ℝ := fun t ↦ m * (w t) ^ 2 + (dw t) ^ 2
  have henergy_cont : ContinuousOn energy (Icc (-T) T) := by
    have hw_c : ContinuousOn w (Icc (-T) T) := by
      rw [← uIcc_of_le (by linarith : -T ≤ T)]; exact hw_ac.continuousOn
    have hdw_c : ContinuousOn dw (Icc (-T) T) := by
      rw [← uIcc_of_le (by linarith : -T ≤ T)]; exact hdw_ac.continuousOn
    exact (continuousOn_const.mul (hw_c.pow 2)).add (hdw_c.pow 2)
  have hae_w : ∀ᵐ t ∂volume, t ∈ Ι (-T) T → deriv (fun x ↦ dw x * w x) t = energy t := by
    have h1 := (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hae
    have h2 := (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hodd_eq
    have hcomp := MeasureTheory.Measure.quasiMeasurePreserving_smul
      (μ := (volume : Measure ℝ)) (by norm_num : (-1 : ℝ) ≠ 0)
    have h1n : ∀ᵐ t ∂volume, -t ∈ symInterval T →
        HasDerivAt (deriv z) (deriv (deriv z) (-t)) (-t) :=
      (hcomp.ae h1).mono fun t ht ↦ by simp only [neg_smul, one_smul] at ht; exact ht
    filter_upwards [h1, h1n, h2, ae_ne_point T] with t hdt1 hdt2 hodd htT ht_mem
    rw [uIoc_of_le (by linarith)] at ht_mem
    have ht_lt : t < T := lt_of_le_of_ne ht_mem.2 htT
    have ht_sym : t ∈ symInterval T := mem_symInterval_iff.mpr ⟨ht_mem.1.le, ht_lt.le⟩
    have hnt_mem : -t ∈ symInterval T :=
      mem_symInterval_iff.mpr ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
    have hnhds1 : symInterval T ∈ 𝓝 t := by
      rw [symInterval_def]
      exact mem_of_superset (Ioo_mem_nhds ht_mem.1 ht_lt) Ioo_subset_Icc_self
    have hnhds2 : symInterval T ∈ 𝓝 (-t) := by
      rw [symInterval_def]
      exact mem_of_superset (Ioo_mem_nhds (by linarith [ht_lt]) (by linarith [ht_mem.1]))
        Ioo_subset_Icc_self
    have hzd1 : HasDerivAt z (deriv z t) t :=
      ((hz_cd.differentiableOn one_ne_zero).differentiableAt hnhds1).hasDerivAt
    have hzd2 : HasDerivAt (fun x ↦ z (-x)) (-deriv z (-t)) t := by
      have hc := (((hz_cd.differentiableOn one_ne_zero).differentiableAt hnhds2).hasDerivAt).comp
        t (hasDerivAt_neg t)
      change HasDerivAt (fun x ↦ z (-x)) (deriv z (-t) * -1) t at hc
      exact hc.congr_deriv (by ring)
    have hdd2 : HasDerivAt (fun x ↦ deriv z (-x)) (-deriv (deriv z) (-t)) t := by
      have hc := (hdt2 hnt_mem).comp t (hasDerivAt_neg t)
      change HasDerivAt (fun x ↦ deriv z (-x)) (deriv (deriv z) (-t) * -1) t at hc
      exact hc.congr_deriv (by ring)
    have hdw_d : HasDerivAt dw (m * w t) t := by
      refine ((hdt1 ht_sym).add hdd2).congr_deriv ?_
      have ho := hodd ht_sym; dsimp only [w]; linarith
    have hw_d : HasDerivAt w (dw t) t :=
      (hzd1.sub hzd2).congr_deriv (by dsimp only [dw]; ring)
    change deriv (dw * w) t = energy t
    rw [(hdw_d.mul hw_d).deriv]; dsimp only [energy]; ring
  have hint_w : ∫ t in (-T)..T, energy t = 0 := by
    have hint_eq : (∫ t in (-T)..T, deriv (fun x ↦ dw x * w x) t) = ∫ t in (-T)..T, energy t :=
      intervalIntegral.integral_congr_ae hae_w
    have hsub_int : (∫ t in (-T)..T, deriv (fun x ↦ dw x * w x) t) =
        (dw * w) T - (dw * w) (-T) := (hdw_ac.mul hw_ac).integral_deriv_eq_sub
    rw [← hint_eq, hsub_int]
    simp [w, hzNeg, hzPos]
  have henergy_nn : 0 ≤ᵐ[volume.restrict (Ioc (-T) T ∪ Ioc T (-T))] energy := by
    rw [Ioc_eq_empty (by linarith : ¬ T < -T), union_empty]
    exact Eventually.of_forall fun _ ↦ by dsimp only [energy]; positivity
  have henergy_zero := eq_zero_on_Icc_of_ae_eq_zero (by linarith : -T < T) henergy_cont
    ((intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      henergy_nn (henergy_cont.intervalIntegrable_of_Icc (by linarith))).mp hint_w)
  intro t ht
  rw [symInterval_def] at ht
  have he0 := henergy_zero t ht; dsimp only [energy] at he0
  have h1 : m * (w t) ^ 2 ≤ 0 := by linarith [sq_nonneg (dw t)]
  have hw0 : w t = 0 := sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h1 hm) (sq_nonneg (w t)))
  dsimp only [w] at hw0; linarith

private lemma even_w21_eq_const_of_secondDeriv_add_mul {T m c0 : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) {u : ℝ → ℝ} (hu : IsW21On T u)
    (hu_even : ∀ t ∈ symInterval T, u (-t) = u t) (huPos : u T = 0)
    (hae : ∀ᵐ t ∂volume.restrict (symInterval T), HasDerivAt (deriv u) (-m * (u t - c0)) t) :
    ∀ t ∈ symInterval T,
      u t - c0 = -c0 / Real.cos (Real.sqrt m * T) * Real.cos (Real.sqrt m * t) := by
  obtain ⟨hu_cd, hdu_ac⟩ := isW21On_iff.mp hu
  set β : ℝ := Real.sqrt m
  have hβ : 0 < β := Real.sqrt_pos.mpr hm0
  have hβ_sq : β ^ 2 = m := Real.sq_sqrt hm0.le
  have hβT : β * T < Real.pi / 2 := sqrt_mul_lt_pi_div_two hT hm
  have hcos_pos : ∀ t ∈ symInterval T, 0 < Real.cos (β * t) := fun t ht ↦ by
    rw [mem_symInterval_iff] at ht
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have hlo : -(β * T) ≤ β * t := by
        have := mul_le_mul_of_nonneg_left ht.1 hβ.le
        linarith
      linarith
    · have hhi : β * t ≤ β * T := mul_le_mul_of_nonneg_left ht.2 hβ.le
      linarith
  have hu_ac : AbsolutelyContinuousOnInterval u (-T) T := by
    have hc := hu_cd; rw [symInterval_def, ← uIcc_of_le (by linarith : -T ≤ T)] at hc
    exact hc.absolutelyContinuousOnInterval
  let g : ℝ → ℝ := fun t ↦ deriv u t * Real.cos (β * t) + β * (u t - c0) * Real.sin (β * t)
  have hcos_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (β * t)) (-T) T :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn.of_le
      le_top).absolutelyContinuousOnInterval
  have hsin_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (β * t)) (-T) T :=
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn.of_le
      le_top).absolutelyContinuousOnInterval
  have hg_ac : AbsolutelyContinuousOnInterval g (-T) T :=
    (hdu_ac.mul hcos_ac).add
      (((hu_ac.sub contDiffOn_const.absolutelyContinuousOnInterval).const_mul β).mul hsin_ac)
  have hnT : ∀ᵐ t ∂volume.restrict (symInterval T), t ≠ -T ∧ t ≠ T := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_ne_point (-T), ae_ne_point T] with t ht1 ht2 using ⟨ht1, ht2⟩
  have hg_ae : ∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt g 0 t := by
    rw [← symInterval_def]
    filter_upwards [hae, hnT,
      ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hdu_at hne ht
    rw [mem_symInterval_iff] at ht
    have ht_Ioo : t ∈ Ioo (-T) T :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
    have hnhds : symInterval T ∈ 𝓝 t := by
      rw [symInterval_def]
      exact mem_of_superset (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2) Ioo_subset_Icc_self
    have hu_d : HasDerivAt (fun x ↦ u x - c0) (deriv u t) t :=
      (((hu_cd.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt).sub_const c0
    have hlin : HasDerivAt (fun x ↦ β * x) β t := by simpa using (hasDerivAt_id t).const_mul β
    have hcs_d : HasDerivAt (fun x ↦ Real.cos (β * x)) (-Real.sin (β * t) * β) t :=
      (Real.hasDerivAt_cos (β * t)).comp t hlin
    have hsn_d : HasDerivAt (fun x ↦ Real.sin (β * x)) (Real.cos (β * t) * β) t :=
      (Real.hasDerivAt_sin (β * t)).comp t hlin
    refine ((hdu_at.mul hcs_d).add ((hu_d.const_mul β).mul hsn_d)).congr_deriv ?_
    calc
      -m * (u t - c0) * Real.cos (β * t) + deriv u t * (-Real.sin (β * t) * β) +
          (β * deriv u t * Real.sin (β * t) + β * (u t - c0) * (Real.cos (β * t) * β)) =
          (-m + β ^ 2) * (u t - c0) * Real.cos (β * t) := by ring
      _ = 0 := by rw [hβ_sq]; ring
  have hg_const := ac_eq_of_hasDerivAt_ae_zero (by linarith : -T ≤ T) hg_ac hg_ae
  have hg0 : g 0 = 0 := by
    have hnhds0 : symInterval T ∈ 𝓝 (0 : ℝ) := by
      rw [symInterval_def]
      exact mem_of_superset (Ioo_mem_nhds (by linarith : -T < 0) hT) Ioo_subset_Icc_self
    have hu_d0 : HasDerivAt u (deriv u 0) 0 :=
      ((hu_cd.differentiableOn one_ne_zero).differentiableAt hnhds0).hasDerivAt
    have hneg_d0 : HasDerivAt (fun x ↦ u (-x)) (-deriv u 0) 0 := by
      have h0 : HasDerivAt u (deriv u (-0)) (-0) := by rw [neg_zero]; exact hu_d0
      have hc := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      change HasDerivAt (fun x ↦ u (-x)) (deriv u (-0) * -1) 0 at hc
      exact hc.congr_deriv (by rw [neg_zero]; ring)
    have heq_ev : (fun x ↦ u (-x)) =ᶠ[𝓝 (0 : ℝ)] u := by
      filter_upwards [hnhds0] with x hx using hu_even x hx
    have hderiv0 : deriv u 0 = 0 := by
      have h1 : deriv (fun x ↦ u (-x)) 0 = deriv u 0 := Filter.EventuallyEq.deriv_eq heq_ev
      linarith [hneg_d0.deriv]
    simp [g, hderiv0]
  have hg_zero : ∀ t ∈ symInterval T, g t = 0 := fun t ht ↦ by
    rw [symInterval_def] at ht
    rw [hg_const t ht, ← hg_const 0 ⟨by linarith, hT.le⟩, hg0]
  let q : ℝ → ℝ := fun t ↦ (u t - c0) / Real.cos (β * t)
  have hq_ac : AbsolutelyContinuousOnInterval q (-T) T := by
    have hcos_inv_cd : ContDiffOn ℝ 1 (fun t ↦ (Real.cos (β * t))⁻¹) (uIcc (-T) T) := by
      rw [uIcc_of_le (by linarith : -T ≤ T)]
      exact ContDiffOn.inv
        ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn.of_le le_top)
        fun t ht ↦ (hcos_pos t (mem_symInterval_iff.mpr ht)).ne'
    have hq_eq : q = fun t ↦ (u t - c0) * (Real.cos (β * t))⁻¹ :=
      funext fun t ↦ div_eq_mul_inv _ _
    rw [hq_eq]
    exact (hu_ac.sub contDiffOn_const.absolutelyContinuousOnInterval).mul
      hcos_inv_cd.absolutelyContinuousOnInterval
  have hq_ae : ∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt q 0 t := by
    rw [← symInterval_def]
    filter_upwards [hnT, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hne ht
    have ht_sym := ht; rw [mem_symInterval_iff] at ht
    have ht_Ioo : t ∈ Ioo (-T) T :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
    have hnhds : symInterval T ∈ 𝓝 t := by
      rw [symInterval_def]
      exact mem_of_superset (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2) Ioo_subset_Icc_self
    have hu_d : HasDerivAt (fun x ↦ u x - c0) (deriv u t) t :=
      (((hu_cd.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt).sub_const c0
    have hlin : HasDerivAt (fun x ↦ β * x) β t := by simpa using (hasDerivAt_id t).const_mul β
    have hcs_d : HasDerivAt (fun x ↦ Real.cos (β * x)) (-Real.sin (β * t) * β) t :=
      (Real.hasDerivAt_cos (β * t)).comp t hlin
    have hq_d := hu_d.div hcs_d (hcos_pos t ht_sym).ne'
    have hgt := hg_zero t ht_sym; dsimp only [g] at hgt
    have hnum : deriv u t * Real.cos (β * t) - (u t - c0) * (-Real.sin (β * t) * β) = 0 := by
      linarith
    exact hq_d.congr_deriv (by rw [hnum, zero_div])
  have hq_const := ac_eq_of_hasDerivAt_ae_zero (by linarith : -T ≤ T) hq_ac hq_ae
  intro t ht
  have ht_Icc : t ∈ Icc (-T) T := by rwa [← symInterval_def]
  have hqt : q t = q T := by rw [hq_const t ht_Icc, hq_const T ⟨by linarith, le_rfl⟩]
  dsimp only [q] at hqt; rw [huPos, zero_sub] at hqt
  calc
    u t - c0 = ((u t - c0) / Real.cos (β * t)) * Real.cos (β * t) :=
        (div_mul_cancel₀ _ (hcos_pos t ht).ne').symm
    _ = (-c0 / Real.cos (β * T)) * Real.cos (β * t) := by rw [hqt]

/-! ### Section 1: Theorem `\ref{autovalorm}` (`L1031–1037`) — Eigenvalues for `M = 0` -/

/-- `(π / (2 T))²` is a positive Dirichlet eigenvalue of `z''(t) = -m z(-t)`, `z(-T) = z(T) = 0`,
witnessed by `z(t) = cos(π t / (2 T))` (Theorem `\ref{autovalorm}`). -/
theorem isDirichletEigenSimp_pi_div_two_sq {T : ℝ} (hT : 0 < T) :
    IsDirichletEigenSimp T ((Real.pi / (2 * T)) ^ 2) := by
  rw [isDirichletEigenSimp_iff, isDirichletEigenFull_def]
  let c : ℝ := Real.pi / (2 * T)
  let z : ℝ → ℝ := fun t ↦ Real.cos (c * t)
  have hz_cd : ContDiff ℝ ⊤ z := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hz_d1 : ∀ t : ℝ, HasDerivAt z (-c * Real.sin (c * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun x ↦ c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
    exact ((Real.hasDerivAt_cos (c * t)).comp t hlin).congr_deriv (by ring)
  have hderiv_eq : deriv z = fun t ↦ -c * Real.sin (c * t) := funext fun t ↦ (hz_d1 t).deriv
  have hdv_cd : ContDiff ℝ ⊤ (deriv z) := by
    rw [hderiv_eq]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hz_d2 : ∀ t : ℝ, HasDerivAt (deriv z) (-c ^ 2 * z (-t)) t := fun t ↦ by
    rw [hderiv_eq]
    have hlin : HasDerivAt (fun x ↦ c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hsin := ((Real.hasDerivAt_sin (c * t)).comp t hlin).const_mul (-c)
    exact hsin.congr_deriv (by
      change -c * (Real.cos (c * t) * c) = -c ^ 2 * Real.cos (c * -t)
      rw [mul_neg, Real.cos_neg]; ring)
  have hbcNeg : z (-T) = 0 := by
    dsimp only [z, c]
    rw [show Real.pi / (2 * T) * -T = -(Real.pi / 2) by field_simp [hT.ne'],
      Real.cos_neg, Real.cos_pi_div_two]
  have hbcPos : z T = 0 := by
    dsimp only [z, c]
    rw [show Real.pi / (2 * T) * T = Real.pi / 2 by field_simp [hT.ne'], Real.cos_pi_div_two]
  refine ⟨z, (isW21On_iff).mpr ⟨hz_cd.contDiffOn.of_le le_top,
      (hdv_cd.contDiffOn.of_le le_top).absolutelyContinuousOnInterval⟩,
    ⟨0, mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩, by simp [z]⟩, hbcNeg, hbcPos,
    Eventually.of_forall fun t ↦ ?_⟩
  exact (hz_d2 t).congr_deriv (by ring)

/-- No `m ∈ (0, (π / (2 T))²)` is a Dirichlet eigenvalue of `z''(t) = -m z(-t)`,
`z(-T) = z(T) = 0` (Theorem `\ref{autovalorm}`). -/
theorem not_isDirichletEigenSimp_of_lt {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) : ¬ IsDirichletEigenSimp T m := by
  rw [isDirichletEigenSimp_iff, isDirichletEigenFull_def]
  rintro ⟨z, hz_w21, ⟨t₀, ht₀, hzt₀⟩, hzNeg, hzPos, hae⟩
  have hae1 : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z) (deriv (deriv z) t) t := by
    filter_upwards [hae] with t hdt; rwa [hdt.deriv]
  have hodd : ∀ᵐ t ∂volume.restrict (symInterval T),
      deriv (deriv z) t - deriv (deriv z) (-t) = m * (z t - z (-t)) := by
    have h1 := (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hae
    rw [ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)]
    have hcomp := MeasureTheory.Measure.quasiMeasurePreserving_smul
      (μ := (volume : Measure ℝ)) (by norm_num : (-1 : ℝ) ≠ 0)
    have h1n : ∀ᵐ t ∂volume, -t ∈ symInterval T →
        HasDerivAt (deriv z) (-m * z (- -t) - 0 * z (piecewiseArg (-t))) (-t) :=
      (hcomp.ae h1).mono fun t ht ↦ by simp only [neg_smul, one_smul] at ht; exact ht
    filter_upwards [h1, h1n] with t hdt1 hdt2 ht
    have ht_sym := ht
    rw [mem_symInterval_iff] at ht
    have hnt : -t ∈ symInterval T :=
      mem_symInterval_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [(hdt1 ht_sym).deriv, (hdt2 hnt).deriv]
    simp only [neg_neg, zero_mul, sub_zero]; ring
  have hz_even := odd_part_w21_eq_zero hT hm0 hz_w21 hzNeg hzPos hae1 hodd
  have hae_z : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z) (-m * (z t - 0)) t := by
    filter_upwards [hae, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hdt ht
    exact hdt.congr_deriv (by rw [hz_even t ht]; ring)
  have hz_zero := even_w21_eq_const_of_secondDeriv_add_mul (c0 := 0)
    hT hm0 hm hz_w21 hz_even hzPos hae_z t₀ ht₀
  simp only [sub_zero, neg_zero, zero_div, zero_mul] at hz_zero; exact hzt₀ hz_zero

/-- Any continuous Green's kernel of `(simp1)` forces `m` to be non-resonant (`|m| ≠ (k π / T)²`
for all `k : ℕ`). -/
theorem isNonResonantSimp_of_isGreensKernelTot1_zero {T m : ℝ} {G : ℝ → ℝ → ℝ}
    (hG : IsGreensKernelTot1 T m 0 G) : IsNonResonantSimp T m := by
  rcases (isGreensKernelTot1_iff).mp hG with ⟨hT, -, -, huniq⟩
  rw [isNonResonantSimp_iff]
  intro k hk
  rcases le_or_gt 0 m with hm_nn | hm_neg
  · let c : ℝ := (k : ℝ) * Real.pi / T
    let v : ℝ → ℝ := fun t ↦ Real.cos (c * t)
    have hm_eq : m = c ^ 2 := by
      rw [abs_of_nonneg hm_nn] at hk
      exact hk
    have hv_cd : ContDiff ℝ ⊤ v := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hv_d1 : ∀ t : ℝ, HasDerivAt v (-c * Real.sin (c * t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun x ↦ c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
      exact ((Real.hasDerivAt_cos (c * t)).comp t hlin).congr_deriv (by ring)
    have hderiv_eq : deriv v = fun t ↦ -c * Real.sin (c * t) := funext fun t ↦ (hv_d1 t).deriv
    have hdv_cd : ContDiff ℝ ⊤ (deriv v) := by
      rw [hderiv_eq]
      exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have hv_w21 : IsW21On T v :=
      (isW21On_iff).mpr ⟨hv_cd.contDiffOn.of_le le_top,
        (hdv_cd.contDiffOn.of_le le_top).absolutelyContinuousOnInterval⟩
    have hv_d2 : ∀ t : ℝ,
        HasDerivAt (deriv v) ((0 : ℝ → ℝ) t - m * v (-t) - 0 * v (piecewiseArg t)) t := by
      intro t
      rw [hderiv_eq]
      have hlin : HasDerivAt (fun x ↦ c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
      have hsin := ((Real.hasDerivAt_sin (c * t)).comp t hlin).const_mul (-c)
      refine hsin.congr_deriv ?_
      dsimp only [v]
      rw [Pi.zero_apply, hm_eq, mul_neg, Real.cos_neg]
      ring
    have hcT : c * T = (k : ℝ) * Real.pi := div_mul_cancel₀ _ hT.ne'
    have hbc1 : v T = v (-T) := by
      dsimp only [v]
      rw [mul_neg, Real.cos_neg]
    have hbc2 : deriv v (-T) = deriv v T := by
      rw [hderiv_eq]
      dsimp only
      rw [show c * -T = -((k : ℝ) * Real.pi) by rw [mul_neg, hcT], hcT,
        Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
    have hv : IsLinearSolW21 T m 0 0 v :=
      (isLinearSolW21_iff).mpr ⟨hv_w21, Filter.Eventually.of_forall hv_d2, hbc1, hbc2⟩
    have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩
    have h0_eq := huniq 0 v integrableOn_zero hv 0 h0_mem
    dsimp only [v] at h0_eq
    rw [mul_zero, Real.cos_zero] at h0_eq
    have hint0 : (∫ s in (-T)..T, G 0 s * (0 : ℝ → ℝ) s) = 0 := by
      rw [show (fun s ↦ G 0 s * (0 : ℝ → ℝ) s) = fun _ ↦ (0 : ℝ) from
        funext fun s ↦ mul_zero (G 0 s), intervalIntegral.integral_zero]
    exact one_ne_zero (h0_eq.trans hint0)
  · have hk_ne : k ≠ 0 := by
      rintro rfl
      have hdiv0 : (0 : ℝ) / T = 0 := (div_eq_iff hT.ne').mpr (zero_mul T).symm
      rw [Nat.cast_zero, zero_mul, hdiv0, zero_pow two_ne_zero, abs_eq_zero] at hk
      exact hm_neg.ne hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk_ne
    let c : ℝ := (k : ℝ) * Real.pi / T
    let v : ℝ → ℝ := fun t ↦ Real.sin (c * t)
    have hm_eq : m = -(c ^ 2) := by
      rw [abs_of_neg hm_neg] at hk
      linarith
    have hv_cd : ContDiff ℝ ⊤ v := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hv_d1 : ∀ t : ℝ, HasDerivAt v (c * Real.cos (c * t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun x ↦ c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
      exact ((Real.hasDerivAt_sin (c * t)).comp t hlin).congr_deriv (by ring)
    have hderiv_eq : deriv v = fun t ↦ c * Real.cos (c * t) := funext fun t ↦ (hv_d1 t).deriv
    have hdv_cd : ContDiff ℝ ⊤ (deriv v) := by
      rw [hderiv_eq]
      exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hv_w21 : IsW21On T v :=
      (isW21On_iff).mpr ⟨hv_cd.contDiffOn.of_le le_top,
        (hdv_cd.contDiffOn.of_le le_top).absolutelyContinuousOnInterval⟩
    have hv_d2 : ∀ t : ℝ,
        HasDerivAt (deriv v) ((0 : ℝ → ℝ) t - m * v (-t) - 0 * v (piecewiseArg t)) t := by
      intro t
      rw [hderiv_eq]
      have hlin : HasDerivAt (fun x ↦ c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
      have hcos := ((Real.hasDerivAt_cos (c * t)).comp t hlin).const_mul c
      refine hcos.congr_deriv ?_
      dsimp only [v]
      rw [Pi.zero_apply, hm_eq, mul_neg, Real.sin_neg]
      ring
    have hcT : c * T = (k : ℝ) * Real.pi := div_mul_cancel₀ _ hT.ne'
    have hbc1 : v T = v (-T) := by
      dsimp only [v]
      rw [show c * -T = -((k : ℝ) * Real.pi) by rw [mul_neg, hcT], hcT,
        Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
    have hbc2 : deriv v (-T) = deriv v T := by
      rw [hderiv_eq]
      dsimp only
      rw [mul_neg, Real.cos_neg]
    have hv : IsLinearSolW21 T m 0 0 v :=
      (isLinearSolW21_iff).mpr ⟨hv_w21, Filter.Eventually.of_forall hv_d2, hbc1, hbc2⟩
    let t₀ : ℝ := T / (2 * (k : ℝ))
    have ht₀_nn : 0 ≤ t₀ := div_nonneg hT.le (by positivity)
    have ht₀_le : t₀ ≤ T := div_le_self hT.le (by linarith)
    have ht₀_mem : t₀ ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, ht₀_le⟩
    have hct₀ : c * t₀ = Real.pi / 2 := by
      dsimp only [c, t₀]
      field_simp [hT.ne', hk_pos.ne']
    have ht₀_eq := huniq 0 v integrableOn_zero hv t₀ ht₀_mem
    dsimp only [v] at ht₀_eq
    rw [hct₀, Real.sin_pi_div_two] at ht₀_eq
    have hint0 : (∫ s in (-T)..T, G t₀ s * (0 : ℝ → ℝ) s) = 0 := by
      rw [show (fun s ↦ G t₀ s * (0 : ℝ → ℝ) s) = fun _ ↦ (0 : ℝ) from
        funext fun s ↦ mul_zero (G t₀ s), intervalIntegral.integral_zero]
    exact one_ne_zero (ht₀_eq.trans hint0)

/-- At every resonant value `|m| = (k π / T)²`, no continuous Green's kernel of `(simp1)` exists.
-/
theorem not_isGreensKernelTot1_zero_of_resonant {T m : ℝ} (_hT : 0 < T) (k : ℕ)
    (hk : |m| = (k * Real.pi / T) ^ 2) (G : ℝ → ℝ → ℝ) : ¬ IsGreensKernelTot1 T m 0 G :=
  fun hG ↦ (isNonResonantSimp_iff).mp (isNonResonantSimp_of_isGreensKernelTot1_zero hG) k hk

private lemma isGreensKernelTot1_zero_eq_greensGm {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {G : ℝ → ℝ → ℝ} (hG : IsGreensKernelTot1 T m 0 G) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, G t s = greensGm T m t s := by
  rcases (isGreensKernelTot1_iff).mp hG with ⟨_, hcont, hex, -⟩
  intro t ht
  let σ : ℝ → ℝ := fun s ↦ G t s - greensGm T m t s
  have hG_cont : ContinuousOn (fun s ↦ G t s) (symInterval T) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
  have hGm_cont : ContinuousOn (fun s ↦ greensGm T m t s) (symInterval T) :=
    (greensGm_continuousOn T m).comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨ht, hs⟩
  have hσ_cont : ContinuousOn σ (symInterval T) := hG_cont.sub hGm_cont
  have hσ_int : IntegrableOn σ (symInterval T) := by
    rw [symInterval_def] at hσ_cont ⊢
    exact hσ_cont.integrableOn_Icc
  have hσ_ii : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
    exact hσ_int
  let v₁ : ℝ → ℝ := fun x ↦ ∫ s in (-T)..T, G x s * σ s
  have hv₁ : IsSimpBVP1Sol T m σ v₁ := (isSimpBVP1Sol_iff).mpr (hex σ hσ_int)
  have hrep := isSimpBVP1Sol_eq_integral_greensGm hT hm hσ_int hv₁ t ht
  have hint₁ : IntervalIntegrable (fun s ↦ G t s * σ s) volume (-T) T :=
    hσ_ii.continuousOn_mul (by
      rw [uIcc_of_le (by linarith), ← symInterval_def]
      exact hG_cont)
  have hint₂ : IntervalIntegrable (fun s ↦ greensGm T m t s * σ s) volume (-T) T :=
    hσ_ii.continuousOn_mul (by
      rw [uIcc_of_le (by linarith), ← symInterval_def]
      exact hGm_cont)
  have hsq_eq : (fun s ↦ σ s * σ s) = fun s ↦ G t s * σ s - greensGm T m t s * σ s := by
    ext s; dsimp only [σ]; ring
  have hint_zero : ∫ s in (-T)..T, σ s * σ s = 0 := by
    rw [hsq_eq, intervalIntegral.integral_sub hint₁ hint₂]
    dsimp only [v₁] at hrep
    linarith
  have hsq_ii : IntervalIntegrable (fun s ↦ σ s * σ s) volume (-T) T :=
    hσ_ii.continuousOn_mul (by rwa [uIcc_of_le (by linarith), ← symInterval_def])
  have hae0' : (fun s ↦ σ s * σ s) =ᵐ[volume.restrict (Ioc (-T) T ∪ Ioc T (-T))] 0 := by
    rw [Ioc_eq_empty (by linarith : ¬ T < -T), union_empty]
    exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith)
      (Filter.Eventually.of_forall fun s ↦ mul_self_nonneg (σ s)) hsq_ii).mp hint_zero
  have hzero := eq_zero_on_Icc_of_ae_eq_zero (by linarith : -T < T)
    (by rw [← symInterval_def]; exact hσ_cont.mul hσ_cont) hae0'
  intro s hs
  rw [symInterval_def] at hs
  have hss := hzero s hs
  have hs0 : σ s = 0 := mul_self_eq_zero.mp hss
  dsimp only [σ] at hs0
  linarith

/-- Theorem `\ref{autovalorm}` (`L1031–1037`): for `T > 0`, `m > 0`, and any Green's kernel `G` of
`(simp1)` (`IsGreensKernelTot1 T m 0 G`), `G > 0` on `I × I` if and only if `m < (π / (2 T))²`,
where `(π / (2 T))²` is the smallest positive Dirichlet eigenvalue of `z''(t) = -m z(-t)`,
`z(-T) = z(T) = 0`. -/
theorem theorem_autovalorm {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    {G : ℝ → ℝ → ℝ} (hG : IsGreensKernelTot1 T m 0 G) :
    ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < G t s) ↔
      m < (Real.pi / (2 * T)) ^ 2) ∧
    IsDirichletEigenSimp T ((Real.pi / (2 * T)) ^ 2) ∧
    (∀ μ : ℝ, 0 < μ → IsDirichletEigenSimp T μ → (Real.pi / (2 * T)) ^ 2 ≤ μ) := by
  have hnr : IsNonResonantSimp T m := isNonResonantSimp_of_isGreensKernelTot1_zero hG
  have hG_eq : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, G t s = greensGm T m t s :=
    isGreensKernelTot1_zero_eq_greensGm hT hnr hG
  refine ⟨⟨fun hpos ↦ ?_, fun hm_lt t ht s hs ↦ ?_⟩,
    isDirichletEigenSimp_pi_div_two_sq hT, fun μ hμ0 hμ_eig ↦ ?_⟩
  · by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩
      have h00 := (greensGm_eq_zero_iff_of_pi_div_two_sq hT heq.symm 0 h0_mem 0 h0_mem).mpr
        (by simp)
      have hG00 : G 0 0 = 0 := (hG_eq 0 h0_mem 0 h0_mem).trans h00
      linarith [hpos 0 h0_mem 0 h0_mem]
    · obtain ⟨-, ⟨t₂, ht₂, s₂, hs₂, hneg⟩⟩ :=
        greensGm_sign_change_outside hT hnr (Or.inr hlt)
      rw [← hG_eq t₂ ht₂ s₂ hs₂] at hneg
      linarith [hpos t₂ ht₂ s₂ hs₂]
  · rw [hG_eq t ht s hs]
    exact greensGm_pos_of_pos_lt_pi_div_two_sq hT hm0 hm_lt t ht s hs
  · by_contra hlt; push Not at hlt; exact not_isDirichletEigenSimp_of_lt hT hμ0 hlt hμ_eig

/-- Specialization of `theorem_autovalorm` to the explicit kernel `G = greensGm T m` for
non-resonant `m > 0`. -/
theorem theorem_autovalorm_greensGm {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hm : IsNonResonantSimp T m) :
    ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensGm T m t s) ↔
      m < (Real.pi / (2 * T)) ^ 2) ∧
    IsDirichletEigenSimp T ((Real.pi / (2 * T)) ^ 2) ∧
    (∀ μ : ℝ, 0 < μ → IsDirichletEigenSimp T μ → (Real.pi / (2 * T)) ^ 2 ≤ μ) :=
  theorem_autovalorm hT hm0 (isGreensKernelTot1_greensGm hT hm)

/-- Non-vacuity witness for `theorem_autovalorm` at `T = 1`, `m = 1`, and `G = greensGm 1 1`. -/
theorem theorem_autovalorm_witness :
    ∃ T m : ℝ, ∃ G : ℝ → ℝ → ℝ,
      0 < T ∧ 0 < m ∧ IsNonResonantSimp T m ∧ IsGreensKernelTot1 T m 0 G ∧
      ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < G t s := by
  have hpi : (1 : ℝ) < Real.pi / (2 * 1) := by linarith [Real.pi_gt_three]
  have hm_lt : (1 : ℝ) < (Real.pi / (2 * 1)) ^ 2 := by rw [sq]; nlinarith
  exact ⟨1, 1, greensGm 1 1, zero_lt_one, zero_lt_one,
    isNonResonantSimp_of_pos_lt_pi_div_two_sq zero_lt_one zero_lt_one hm_lt,
    isGreensKernelTot1_greensGm_of_pos_lt_pi_div_two_sq zero_lt_one zero_lt_one hm_lt,
    greensGm_pos_of_pos_lt_pi_div_two_sq zero_lt_one zero_lt_one hm_lt⟩

/-! ### Section 2: Positivity kernel bounds and `firstDirichletEigenFullSmall` -/

/-- First positive Dirichlet eigenvalue `λ₁` of `(ausim)` (`z''(t) = -m z(-t) - M z([t])`,
`z(-T) = z(T) = 0`) for `T ∈ (0, 1]` and `0 ≤ m < (π / (2 T))²`, repaired at `m = 0` via
`lim_{m → 0⁺} m / (-1 + sec(√m T)) = 2 / T²` (Corollary `\ref{coltmenor}`). -/
def firstDirichletEigenFullSmall (T m : ℝ) : ℝ :=
  if 0 < m then m / (-1 + 1 / Real.cos (Real.sqrt m * T)) else 2 / T ^ 2

/-- Definitional unfolding of `firstDirichletEigenFullSmall`. -/
lemma firstDirichletEigenFullSmall_def (T m : ℝ) :
    firstDirichletEigenFullSmall T m =
      if 0 < m then m / (-1 + 1 / Real.cos (Real.sqrt m * T)) else 2 / T ^ 2 := by
  rw [firstDirichletEigenFullSmall]

private lemma cos_lt_one_of_mem_Ioo_pi_div_two {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    Real.cos x < 1 := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (lt_trans hxpi (half_lt_self Real.pi_pos))
  have hcos_nn : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxpi.le⟩
  have hsq : Real.cos x ^ 2 < 1 := by nlinarith [Real.cos_sq_add_sin_sq x]
  nlinarith

/-- Positivity of `firstDirichletEigenFullSmall T m` for `0 < T` and `0 ≤ m < (π / (2 T))²`. -/
lemma firstDirichletEigenFullSmall_pos {T m : ℝ} (hT0 : 0 < T) (_hm0 : 0 ≤ m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) : 0 < firstDirichletEigenFullSmall T m := by
  rw [firstDirichletEigenFullSmall_def]
  split_ifs with hm_pos
  · have hβ : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hβT_pos : 0 < Real.sqrt m * T := mul_pos hβ hT0
    have hβT_lt : Real.sqrt m * T < Real.pi / 2 := sqrt_mul_lt_pi_div_two hT0 hm
    have hcos_pos : 0 < Real.cos (Real.sqrt m * T) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hβT_pos], hβT_lt⟩
    have hcos_lt : Real.cos (Real.sqrt m * T) < 1 :=
      cos_lt_one_of_mem_Ioo_pi_div_two hβT_pos hβT_lt
    have hden : 0 < -1 + 1 / Real.cos (Real.sqrt m * T) := by
      have : 1 < 1 / Real.cos (Real.sqrt m * T) := (one_lt_div hcos_pos).mpr hcos_lt
      linarith
    exact div_pos hm_pos hden
  · positivity

private lemma isDirichletEigenFull_small_zero_iff {T μ : ℝ} (hT0 : 0 < T) (_hT1 : T ≤ 1)
    (_hμ0 : 0 < μ) :
    IsDirichletEigenFull T 0 μ ↔ μ = 2 / T ^ 2 := by
  rw [isDirichletEigenFull_def]
  have hnT : ∀ᵐ t ∂volume.restrict (symInterval T), t ≠ -T ∧ t ≠ T := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_ne_point (-T), ae_ne_point T] with t h1' h2' using ⟨h1', h2'⟩
  constructor
  · rintro ⟨z, hz_w21, ⟨t₀, ht₀, hzt₀⟩, hzNeg, hzPos, hae⟩
    obtain ⟨hz_cd, hdz_ac⟩ := isW21On_iff.mp hz_w21
    have hz_ac : AbsolutelyContinuousOnInterval z (-T) T := by
      have hc := hz_cd; rw [symInterval_def, ← uIcc_of_le (by linarith : -T ≤ T)] at hc
      exact hc.absolutelyContinuousOnInterval
    let w : ℝ → ℝ := fun t ↦ z t + (μ * z 0 / 2) * (t ^ 2 - T ^ 2)
    have hw_cd : ContDiffOn ℝ 1 w (symInterval T) :=
      hz_cd.add (contDiffOn_const.mul (contDiffOn_id.pow 2 |>.sub contDiffOn_const))
    have hdw_eq : ∀ t ∈ Ioo (-T) T, deriv w t = deriv z t + μ * z 0 * t := fun t ht ↦ by
      have hnhds : symInterval T ∈ 𝓝 t := by
        rw [symInterval_def]; exact mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
      have hzd : HasDerivAt z (deriv z t) t :=
        ((hz_cd.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
      have hpd : HasDerivAt (fun x ↦ (μ * z 0 / 2) * (x ^ 2 - T ^ 2)) (μ * z 0 * t) t :=
        (((hasDerivAt_pow 2 t).sub_const (T ^ 2)).const_mul (μ * z 0 / 2)).congr_deriv (by ring)
      exact (hzd.add hpd).deriv
    let dw0 : ℝ → ℝ := fun t ↦ deriv z t + μ * z 0 * t
    have hdw0_ac : AbsolutelyContinuousOnInterval dw0 (-T) T :=
      hdz_ac.add ((contDiffOn_const.mul contDiffOn_id).absolutelyContinuousOnInterval)
    have hae_w : ∀ᵐ t ∂volume.restrict (symInterval T), HasDerivAt dw0 0 t := by
      filter_upwards [hae, hnT,
        ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hdt hne ht
      rw [mem_symInterval_iff] at ht
      have hp0 : piecewiseArg t = 0 := piecewiseArg_Ioo_neg_one_one
        ⟨by linarith [lt_of_le_of_ne ht.1 (Ne.symm hne.1)],
          by linarith [lt_of_le_of_ne ht.2 hne.2]⟩
      rw [hp0] at hdt
      exact (hdt.add ((hasDerivAt_id t).const_mul (μ * z 0))).congr_deriv (by ring)
    have hdw0_const := ac_eq_of_hasDerivAt_ae_zero (by linarith : -T ≤ T) hdw0_ac
      (by rwa [← symInterval_def])
    have hw_ac : AbsolutelyContinuousOnInterval w (-T) T :=
      hz_ac.add ((contDiffOn_const.mul
        (contDiffOn_id.pow 2 |>.sub contDiffOn_const)).absolutelyContinuousOnInterval)
    have hw_ae : ∀ᵐ t ∂volume.restrict (Icc (-T) T), HasDerivAt w (dw0 (-T)) t := by
      rw [← symInterval_def]
      filter_upwards [hnT, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hne ht
      have ht_Icc : t ∈ Icc (-T) T := by rwa [← symInterval_def]
      rw [mem_symInterval_iff] at ht
      have ht_Ioo : t ∈ Ioo (-T) T :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
      have hnhds : symInterval T ∈ 𝓝 t := by
        rw [symInterval_def]
        exact mem_of_superset (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2) Ioo_subset_Icc_self
      have hwd : HasDerivAt w (deriv w t) t :=
        ((hw_cd.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
      rw [hdw_eq t ht_Ioo] at hwd
      change HasDerivAt w (dw0 t) t at hwd
      rwa [hdw0_const t ht_Icc] at hwd
    let g : ℝ → ℝ := fun t ↦ w t - dw0 (-T) * (t + T)
    have hg_ac : AbsolutelyContinuousOnInterval g (-T) T :=
      hw_ac.sub ((contDiffOn_const.mul
        (contDiffOn_id.add contDiffOn_const)).absolutelyContinuousOnInterval)
    have hg_const := ac_eq_of_hasDerivAt_ae_zero (by linarith : -T ≤ T) hg_ac
      (by filter_upwards [hw_ae] with t hwt
          exact (hwt.sub (((hasDerivAt_id t).add_const T).const_mul (dw0 (-T)))).congr_deriv
            (by ring))
    have hwNeg : w (-T) = 0 := by simp [w, hzNeg]
    have hwPos : w T = 0 := by simp [w, hzPos]
    have hgT := hg_const T ⟨by linarith, le_rfl⟩
    dsimp only [g] at hgT
    rw [hwNeg, hwPos] at hgT
    have hdw0_zero : dw0 (-T) = 0 := by
      have : dw0 (-T) * (2 * T) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (by positivity)
    have hw_zero : ∀ t ∈ symInterval T, w t = 0 := fun t ht ↦ by
      rw [symInterval_def] at ht
      have hgt := hg_const t ht; dsimp only [g] at hgt
      rw [hwNeg, hdw0_zero] at hgt; linarith
    have hz0_ne : z 0 ≠ 0 := fun hz0 ↦ hzt₀ (by
      have := hw_zero t₀ ht₀
      dsimp only [w] at this
      rw [hz0] at this
      simp only [mul_zero, zero_div, zero_mul, add_zero] at this
      exact this)
    have h0_eq := hw_zero 0 (mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩)
    dsimp only [w] at h0_eq
    have hμ_eq : 1 = μ * T ^ 2 / 2 := mul_left_cancel₀ hz0_ne (by linarith)
    field_simp [hT0.ne'] at hμ_eq ⊢; linarith
  · rintro rfl
    let z : ℝ → ℝ := fun t ↦ T ^ 2 - t ^ 2
    have hz_cd : ContDiff ℝ ⊤ z := contDiff_const.sub (contDiff_id.pow 2)
    have hz_d1 : ∀ t : ℝ, HasDerivAt z (-2 * t) t := fun t ↦
      ((hasDerivAt_const t (T ^ 2)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hderiv_eq : deriv z = fun t ↦ -2 * t := funext fun t ↦ (hz_d1 t).deriv
    have hdv_cd : ContDiff ℝ ⊤ (deriv z) := by
      rw [hderiv_eq]; exact contDiff_const.mul contDiff_id
    refine ⟨z, (isW21On_iff).mpr ⟨hz_cd.contDiffOn.of_le le_top,
        (hdv_cd.contDiffOn.of_le le_top).absolutelyContinuousOnInterval⟩,
      ⟨0, mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩, by simp [z, hT0.ne']⟩,
      by simp [z], by simp [z], ?_⟩
    filter_upwards [hnT, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hne ht
    rw [mem_symInterval_iff] at ht
    have hp0 : piecewiseArg t = 0 := piecewiseArg_Ioo_neg_one_one
      ⟨by linarith [lt_of_le_of_ne ht.1 (Ne.symm hne.1)],
        by linarith [lt_of_le_of_ne ht.2 hne.2]⟩
    rw [hderiv_eq, hp0]
    refine ((hasDerivAt_id t).const_mul (-2 : ℝ)).congr_deriv ?_
    dsimp only [z]
    simp only [zero_mul, neg_zero, zero_sub, zero_pow two_ne_zero, sub_zero]
    field_simp [hT0.ne']

private lemma isDirichletEigenFull_small_pos_iff {T m μ : ℝ} (hT0 : 0 < T) (_hT1 : T ≤ 1)
    (hm_pos : 0 < m) (hm : m < (Real.pi / (2 * T)) ^ 2) :
    IsDirichletEigenFull T m μ ↔ μ = m / (-1 + 1 / Real.cos (Real.sqrt m * T)) := by
  rw [isDirichletEigenFull_def]
  have hnT : ∀ᵐ t ∂volume.restrict (symInterval T), t ≠ -T ∧ t ≠ T := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_ne_point (-T), ae_ne_point T] with t h1' h2' using ⟨h1', h2'⟩
  set β := Real.sqrt m
  have hβ : 0 < β := Real.sqrt_pos.mpr hm_pos
  have hβ_sq : β ^ 2 = m := Real.sq_sqrt hm_pos.le
  have hβT_pos : 0 < β * T := mul_pos hβ hT0
  have hβT_lt : β * T < Real.pi / 2 := sqrt_mul_lt_pi_div_two hT0 hm
  have hcos_pos : 0 < Real.cos (β * T) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hβT_pos], hβT_lt⟩
  have hcos_lt : Real.cos (β * T) < 1 :=
    cos_lt_one_of_mem_Ioo_pi_div_two hβT_pos hβT_lt
  have h1m : -Real.cos (β * T) + 1 ≠ 0 := by linarith
  have hden_ne : -1 + 1 / Real.cos (β * T) ≠ 0 := by
    have : 1 < 1 / Real.cos (β * T) := (one_lt_div hcos_pos).mpr hcos_lt
    linarith
  constructor
  · rintro ⟨z, hz_w21, ⟨t₀, ht₀, hzt₀⟩, hzNeg, hzPos, hae⟩
    have hae0 : ∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv z) (-m * z (-t) - μ * z 0) t := by
      filter_upwards [hae, hnT,
        ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hdt hne ht
      rw [mem_symInterval_iff] at ht
      have hp0 : piecewiseArg t = 0 := piecewiseArg_Ioo_neg_one_one
        ⟨by linarith [lt_of_le_of_ne ht.1 (Ne.symm hne.1)],
          by linarith [lt_of_le_of_ne ht.2 hne.2]⟩
      rwa [hp0] at hdt
    have hae1 : ∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv z) (deriv (deriv z) t) t := by
      filter_upwards [hae0] with t hdt; rwa [hdt.deriv]
    have hodd : ∀ᵐ t ∂volume.restrict (symInterval T),
        deriv (deriv z) t - deriv (deriv z) (-t) = m * (z t - z (-t)) := by
      have h1 := (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hae0
      rw [ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)]
      have hcomp := MeasureTheory.Measure.quasiMeasurePreserving_smul
        (μ := (volume : Measure ℝ)) (by norm_num : (-1 : ℝ) ≠ 0)
      have h1n : ∀ᵐ t ∂volume, -t ∈ symInterval T →
          HasDerivAt (deriv z) (-m * z (- -t) - μ * z 0) (-t) :=
        (hcomp.ae h1).mono fun t ht ↦ by simp only [neg_smul, one_smul] at ht; exact ht
      filter_upwards [h1, h1n] with t hdt1 hdt2 ht
      have ht_sym := ht
      rw [mem_symInterval_iff] at ht
      have hnt : -t ∈ symInterval T :=
        mem_symInterval_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [(hdt1 ht_sym).deriv, (hdt2 hnt).deriv]
      simp only [neg_neg]; ring
    have hz_even := odd_part_w21_eq_zero hT0 hm_pos hz_w21 hzNeg hzPos hae1 hodd
    let c0 : ℝ := -(μ / m) * z 0
    have hae_z : ∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv z) (-m * (z t - c0)) t := by
      filter_upwards [hae0,
        ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hdt ht
      exact hdt.congr_deriv (by rw [hz_even t ht]; dsimp only [c0]; field_simp [hm_pos.ne']; ring)
    have hsol := even_w21_eq_const_of_secondDeriv_add_mul (c0 := c0)
      hT0 hm_pos hm hz_w21 hz_even hzPos hae_z
    have hz0_ne : z 0 ≠ 0 := by
      intro hz0
      have hzt := hsol t₀ ht₀
      have hc0 : c0 = 0 := by simp [c0, hz0]
      rw [hc0] at hzt; simp only [sub_zero, neg_zero, zero_div, zero_mul] at hzt; exact hzt₀ hzt
    have heq0 := hsol 0 (mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩)
    simp only [mul_zero, Real.cos_zero, mul_one] at heq0
    dsimp only [c0] at heq0
    rw [show Real.sqrt m = β from rfl] at heq0
    have hratio : 1 + μ / m = (μ / m) / Real.cos (β * T) := by
      refine mul_left_cancel₀ hz0_ne ?_
      calc
        z 0 * (1 + μ / m) = z 0 - -(μ / m) * z 0 := by ring
        _ = -(-(μ / m) * z 0) / Real.cos (β * T) := heq0
        _ = z 0 * (μ / m / Real.cos (β * T)) := by ring
    have hmul_eq : m * Real.cos (β * T) = μ * (-Real.cos (β * T) + 1) := by
      have h1 : (m + μ) / m = (μ / m) / Real.cos (β * T) := by
        have : 1 + μ / m = (m + μ) / m := by field_simp [hm_pos.ne']
        linarith
      rw [div_div, div_eq_div_iff hm_pos.ne' (mul_ne_zero hm_pos.ne' hcos_pos.ne')] at h1
      have h2 : (m + μ) * Real.cos (β * T) = μ :=
        mul_left_cancel₀ hm_pos.ne' (by linarith)
      linarith
    rw [eq_div_iff hden_ne]
    calc
      μ * (-1 + 1 / Real.cos (β * T)) =
          μ * (-Real.cos (β * T) + 1) / Real.cos (β * T) := by
        field_simp [hcos_pos.ne']
      _ = m * Real.cos (β * T) / Real.cos (β * T) := by rw [hmul_eq]
      _ = m := mul_div_cancel_right₀ m hcos_pos.ne'
  · rintro rfl
    let z : ℝ → ℝ := fun t ↦ Real.cos (β * T) - Real.cos (β * t)
    have hz_cd : ContDiff ℝ ⊤ z :=
      contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hz_d1 : ∀ t : ℝ, HasDerivAt z (β * Real.sin (β * t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun x ↦ β * x) β t := by simpa using (hasDerivAt_id t).const_mul β
      have hcos : HasDerivAt (fun x ↦ Real.cos (β * x)) (-Real.sin (β * t) * β) t :=
        (Real.hasDerivAt_cos (β * t)).comp t hlin
      exact ((hasDerivAt_const t (Real.cos (β * T))).sub hcos).congr_deriv (by ring)
    have hderiv_eq : deriv z = fun t ↦ β * Real.sin (β * t) := funext fun t ↦ (hz_d1 t).deriv
    have hdv_cd : ContDiff ℝ ⊤ (deriv z) := by
      rw [hderiv_eq]
      exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have hz0_ne : z 0 ≠ 0 := by
      have : z 0 = Real.cos (β * T) - 1 := by simp [z]
      rw [this]; linarith
    refine ⟨z, (isW21On_iff).mpr ⟨hz_cd.contDiffOn.of_le le_top,
        (hdv_cd.contDiffOn.of_le le_top).absolutelyContinuousOnInterval⟩,
      ⟨0, mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩, hz0_ne⟩,
      by simp [z, mul_neg, Real.cos_neg], by simp [z], ?_⟩
    filter_upwards [hnT, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t hne ht
    rw [mem_symInterval_iff] at ht
    have hp0 : piecewiseArg t = 0 := piecewiseArg_Ioo_neg_one_one
      ⟨by linarith [lt_of_le_of_ne ht.1 (Ne.symm hne.1)],
        by linarith [lt_of_le_of_ne ht.2 hne.2]⟩
    rw [hderiv_eq, hp0]
    have hlin : HasDerivAt (fun x ↦ β * x) β t := by simpa using (hasDerivAt_id t).const_mul β
    have hsin : HasDerivAt (fun x ↦ Real.sin (β * x)) (Real.cos (β * t) * β) t :=
      (Real.hasDerivAt_sin (β * t)).comp t hlin
    refine (hsin.const_mul β).congr_deriv ?_
    dsimp only [z]
    simp only [mul_neg, Real.cos_neg, mul_zero, Real.cos_zero]
    have hβ2 : β * (Real.cos (β * t) * β) = m * Real.cos (β * t) := by
      calc
        β * (Real.cos (β * t) * β) = β ^ 2 * Real.cos (β * t) := by ring
        _ = m * Real.cos (β * t) := by rw [hβ_sq]
    rw [hβ2]; field_simp [hcos_pos.ne', hden_ne, h1m]; ring

/-- Characterization of positive Dirichlet eigenvalues of `(ausim)` for `T ∈ (0, 1]` and
`0 ≤ m < (π / (2 T))²`. -/
lemma isDirichletEigenFull_small_iff {T m μ : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm0 : 0 ≤ m) (hm : m < (Real.pi / (2 * T)) ^ 2) (hμ0 : 0 < μ) :
    IsDirichletEigenFull T m μ ↔ μ = firstDirichletEigenFullSmall T m := by
  rw [firstDirichletEigenFullSmall_def]
  rcases hm0.eq_or_lt with rfl | hm_pos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
    exact isDirichletEigenFull_small_zero_iff hT0 hT1 hμ0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h]
    exact isDirichletEigenFull_small_pos_iff hT0 hT1 hm_pos hm

private lemma cos_div_sin_add_cosh_div_sinh_ge {x y : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2)
    (hy : |y| ≤ x) :
    Real.cos x / Real.sin x + Real.cosh x / Real.sinh x ≤
      Real.cos y / Real.sin x + Real.cosh y / Real.sinh x := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (lt_trans hxpi (half_lt_self Real.pi_pos))
  have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx0
  let f : ℝ → ℝ := fun t ↦ Real.cos t / Real.sin x + Real.cosh t / Real.sinh x
  let g : ℝ → ℝ := fun t ↦ -Real.sin t / Real.sin x + Real.sinh t / Real.sinh x
  let g' : ℝ → ℝ := fun t ↦ -Real.cos t / Real.sin x + Real.cosh t / Real.sinh x
  have hf_d : ∀ t, HasDerivAt f (g t) t := fun t ↦
    (((Real.hasDerivAt_cos t).div_const (Real.sin x)).add
      ((Real.hasDerivAt_cosh t).div_const (Real.sinh x))).congr_deriv (by dsimp only [g])
  have hg_d : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    ((((Real.hasDerivAt_sin t).neg).div_const (Real.sin x)).add
      ((Real.hasDerivAt_sinh t).div_const (Real.sinh x))).congr_deriv (by dsimp only [g'])
  have hg'_d : ∀ t, HasDerivAt g' (Real.sin t / Real.sin x + Real.sinh t / Real.sinh x) t :=
    fun t ↦
      ((((Real.hasDerivAt_cos t).neg).div_const (Real.sin x)).add
        ((Real.hasDerivAt_cosh t).div_const (Real.sinh x))).congr_deriv (by ring)
  have hg'_mono : MonotoneOn g' (Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t _ ↦ (hg'_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg'_d t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hg'_d t).deriv]
        have h1 : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, hxpi, Real.pi_pos])
        have h2 : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht.1.le
        positivity
  have hg_conv : ConvexOn ℝ (Icc 0 x) g := by
    have hdeq : deriv g = g' := funext fun t ↦ (hg_d t).deriv
    exact MonotoneOn.convexOn_of_deriv (convex_Icc 0 x)
      (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
      (by rw [hdeq]; exact hg'_mono.mono interior_subset)
  have hg_nonpos : ∀ t ∈ Icc 0 x, g t ≤ 0 := fun t ht ↦ by
    have h0 : g 0 = 0 := by simp [g]
    have hx : g x = 0 := by simp [g, hsin_pos.ne', hsinh_pos.ne']
    have ha : 0 ≤ 1 - t / x := sub_nonneg.mpr ((div_le_one hx0).mpr ht.2)
    have hb : 0 ≤ t / x := div_nonneg ht.1 hx0.le
    have hab : (1 - t / x) + t / x = 1 := by ring
    have hcomb : (1 - t / x) • (0 : ℝ) + (t / x) • x = t := by
      simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ t hx0.ne'
    have hc := hg_conv.2 ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ ha hb hab
    rw [hcomb, h0, hx] at hc; simpa using hc
  have hf_anti : AntitoneOn f (Icc 0 x) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (fun t _ ↦ (hf_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_d t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hf_d t).deriv]; exact hg_nonpos t (interior_subset ht)
  have hev : f |y| = f y := by simp [f, Real.cos_abs, Real.cosh_abs]
  change f x ≤ f y
  rw [← hev]
  exact hf_anti ⟨abs_nonneg y, hy⟩ ⟨hx0.le, le_rfl⟩ hy

private lemma greensGm_zero_left_eq {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) {s : ℝ}
    (_hs : s ∈ symInterval T) :
    greensGm T (β ^ 2) 0 s = Real.cos (β * (T - |s|)) / (2 * β * Real.sin (β * T)) := by
  have hm0 : 0 < β ^ 2 := by positivity
  have hsqrt : Real.sqrt (β ^ 2) = β := Real.sqrt_sq hβ.le
  have hsinh : Real.sinh (β * T) ≠ 0 := Real.sinh_ne_zero.mpr (mul_pos hβ hT).ne'
  have hzero_sinh : (0 : ℝ) / Real.sinh (β * T) = 0 :=
    (div_eq_iff hsinh).mpr (zero_mul (Real.sinh (β * T))).symm
  rw [greensGm_symm]
  rcases le_total 0 s with hs0 | hs0
  · have hf : foldTriangle s 0 = (s, 0) := by
      rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, hs0⟩ h]
    rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hf, greensGmTriPos_def,
      hsqrt, abs_of_nonneg hs0]
    simp only [mul_zero, Real.cos_zero, Real.sinh_zero, one_mul, zero_mul, hzero_sinh, add_zero]
    rw [show β * (s - T) = -(β * (T - s)) by ring, Real.cos_neg]; ring
  · have hf : foldTriangle s 0 = (-s, 0) := by
      rw [foldTriangle_eq_abs]; simp only [add_zero, sub_zero, abs_of_nonpos hs0]
      ext <;> dsimp <;> ring
    rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hf, greensGmTriPos_def,
      hsqrt, abs_of_nonpos hs0]
    simp only [mul_zero, Real.cos_zero, Real.sinh_zero, one_mul, zero_mul, hzero_sinh, add_zero]
    rw [show β * (-s - T) = -(β * (T - -s)) by ring, Real.cos_neg]; ring

private lemma greensGm_diag_ge_cos_div {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hβT_lt : β * T < Real.pi / 2) {u : ℝ} (hu : u ∈ symInterval T) :
    Real.cos (β * T) / (2 * β * Real.sin (β * T)) ≤ greensGm T (β ^ 2) u u := by
  have hm0 : 0 < β ^ 2 := by positivity
  have hsqrt : Real.sqrt (β ^ 2) = β := Real.sqrt_sq hβ.le
  have hβT_pos : 0 < β * T := mul_pos hβ hT
  have hsin_w : 0 < Real.sin (β * T) :=
    Real.sin_pos_of_pos_of_lt_pi hβT_pos (lt_trans hβT_lt (half_lt_self Real.pi_pos))
  have hsinh_w : 0 < Real.sinh (β * T) := Real.sinh_pos_iff.mpr hβT_pos
  rw [mem_symInterval_iff] at hu
  have hf : foldTriangle u u = (|u|, |u|) := by
    rw [foldTriangle_eq_abs]
    simp only [sub_self, abs_zero, show u + u = 2 * u by ring, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    ext <;> dsimp <;> ring
  rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hf, greensGmTriPos_def, hsqrt]
  set y := 2 * β * |u| - β * T
  have hy_abs : |y| ≤ β * T := by
    have hu_abs : |u| ≤ T := abs_le.mpr hu
    have hlo : -(β * T) ≤ y := by
      have : 0 ≤ 2 * β * |u| := by positivity
      dsimp [y]; linarith
    have hhi : y ≤ β * T := by
      have h1 : β * |u| ≤ β * T := mul_le_mul_of_nonneg_left hu_abs hβ.le
      dsimp [y]; linarith
    exact abs_le.mpr ⟨hlo, hhi⟩
  have halg : 4 * β * ((Real.cos (β * |u|) * Real.cos (β * (|u| - T)) / Real.sin (β * T) +
      Real.sinh (β * |u|) * Real.sinh (β * (|u| - T)) / Real.sinh (β * T)) / (2 * β)) =
      (Real.cos y + Real.cos (β * T)) / Real.sin (β * T) +
        (Real.cosh y - Real.cosh (β * T)) / Real.sinh (β * T) := by
    have ha1 : β * |u| + β * (|u| - T) = y := by dsimp [y]; ring
    have ha2 : β * |u| - β * (|u| - T) = β * T := by ring
    have hc : 2 * Real.cos (β * |u|) * Real.cos (β * (|u| - T)) =
        Real.cos y + Real.cos (β * T) := by
      rw [← ha1, ← ha2, Real.cos_add, Real.cos_sub]; ring
    have hs : 2 * Real.sinh (β * |u|) * Real.sinh (β * (|u| - T)) =
        Real.cosh y - Real.cosh (β * T) := by
      rw [← ha1, ← ha2, Real.cosh_add, Real.cosh_sub]; ring
    have hc' : Real.cos (β * |u|) * Real.cos (β * (|u| - T)) =
        (Real.cos y + Real.cos (β * T)) / 2 := by linarith
    have hs' : Real.sinh (β * |u|) * Real.sinh (β * (|u| - T)) =
        (Real.cosh y - Real.cosh (β * T)) / 2 := by linarith
    rw [hc', hs']; field_simp [hβ.ne', hsin_w.ne', hsinh_w.ne']; ring
  have hcore := cos_div_sin_add_cosh_div_sinh_ge hβT_pos hβT_lt hy_abs
  have h_lhs : 4 * β * (Real.cos (β * T) / (2 * β * Real.sin (β * T))) =
      2 * Real.cos (β * T) / Real.sin (β * T) := by
    field_simp [hβ.ne', hsin_w.ne']; ring
  have h_ineq : 4 * β * (Real.cos (β * T) / (2 * β * Real.sin (β * T))) ≤
      4 * β * ((Real.cos (β * |u|) * Real.cos (β * (|u| - T)) / Real.sin (β * T) +
        Real.sinh (β * |u|) * Real.sinh (β * (|u| - T)) / Real.sinh (β * T)) / (2 * β)) := by
    rw [h_lhs, halg]
    have : (Real.cos y + Real.cos (β * T)) / Real.sin (β * T) +
        (Real.cosh y - Real.cosh (β * T)) / Real.sinh (β * T) -
        2 * Real.cos (β * T) / Real.sin (β * T) =
        (Real.cos y / Real.sin (β * T) + Real.cosh y / Real.sinh (β * T)) -
        (Real.cos (β * T) / Real.sin (β * T) + Real.cosh (β * T) / Real.sinh (β * T)) := by
      ring
    linarith
  exact le_of_mul_le_mul_left h_ineq (by positivity)

/-- For `0 < T` and `0 < m < (π / (2 T))²`, the Green's function satisfies
`cos(√m T) * G_m(0, s) ≤ G_m(t, s)` for all `t, s ∈ [-T, T]`. -/
lemma greensGm_sub_cos_mul_zero_nonneg_neg_v {T β u v : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hβT_lt : β * T < Real.pi / 2) (_hu0 : 0 ≤ u) (huT : u ≤ T) (huv1 : -u ≤ v) (hv0 : v ≤ 0) :
    Real.cos (β * T) * greensGm T (β ^ 2) 0 v ≤ greensGmTriPos T (β ^ 2) u v := by
  have hβT_pos : 0 < β * T := mul_pos hβ hT
  have hsin_w : 0 < Real.sin (β * T) :=
    Real.sin_pos_of_pos_of_lt_pi hβT_pos (lt_trans hβT_lt (half_lt_self Real.pi_pos))
  have hsinh_w : 0 < Real.sinh (β * T) := Real.sinh_pos_iff.mpr hβT_pos
  have hsqrt : Real.sqrt (β ^ 2) = β := Real.sqrt_sq hβ.le
  have hv_mem : v ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩
  rw [greensGmTriPos_def, hsqrt, greensGm_zero_left_eq hT hβ hv_mem, abs_of_nonpos hv0]
  have ht2_nn : 0 ≤ Real.sinh (β * v) * Real.sinh (β * (u - T)) / Real.sinh (β * T) := by
    have h1 : β * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le hv0
    have h2 : β * (u - T) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith)
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (Real.sinh_nonpos_iff.mpr h1) (Real.sinh_nonpos_iff.mpr h2)) hsinh_w.le
  have hnegv_le_T : -v ≤ T := by linarith
  have hbv_nn : 0 ≤ β * -v := mul_nonneg hβ.le (by linarith)
  have hbv_le : β * -v ≤ β * T := mul_le_mul_of_nonneg_left hnegv_le_T hβ.le
  have hc1 : Real.cos (β * T) ≤ Real.cos (β * v) := by
    rw [show β * v = -(β * -v) by ring, Real.cos_neg]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hbv_nn, by linarith [hβT_lt]⟩
      ⟨hβT_pos.le, by linarith [hβT_lt]⟩ hbv_le
  have hTu_nn : 0 ≤ T - u := by linarith
  have hT_v_nn : 0 ≤ T + v := by linarith
  have hbTu_le : β * (T - u) ≤ β * (T + v) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
  have hbTv_le : β * (T + v) ≤ β * T := mul_le_mul_of_nonneg_left (by linarith) hβ.le
  have hc2 : Real.cos (β * (T + v)) ≤ Real.cos (β * (u - T)) := by
    rw [show β * (u - T) = -(β * (T - u)) by ring, Real.cos_neg]
    exact Real.strictAntiOn_cos.antitoneOn ⟨mul_nonneg hβ.le hTu_nn, by linarith [hβT_lt]⟩
      ⟨mul_nonneg hβ.le hT_v_nn, by linarith [hβT_lt]⟩ hbTu_le
  have hcos_Tv_nn : 0 ≤ Real.cos (β * (T + v)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg hβ.le hT_v_nn, Real.pi_pos],
      by linarith [hbTv_le, hβT_lt]⟩
  have hcos_v_nn : 0 ≤ Real.cos (β * v) := by
    rw [show β * v = -(β * -v) by ring, Real.cos_neg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hbv_nn, Real.pi_pos], by linarith [hbv_le,
      hβT_lt]⟩
  have hmul : Real.cos (β * T) * Real.cos (β * (T + v)) ≤
      Real.cos (β * v) * Real.cos (β * (u - T)) :=
    mul_le_mul hc1 hc2 hcos_Tv_nn hcos_v_nn
  have h1 : Real.cos (β * T) * Real.cos (β * (T - -v)) / Real.sin (β * T) ≤
      Real.cos (β * v) * Real.cos (β * (u - T)) / Real.sin (β * T) :=
    div_le_div_of_nonneg_right (by simpa [sub_neg_eq_add] using hmul) hsin_w.le
  have hdiv : Real.cos (β * T) * Real.cos (β * (T - -v)) / (2 * β * Real.sin (β * T)) ≤
      (Real.cos (β * v) * Real.cos (β * (u - T)) / Real.sin (β * T) +
        Real.sinh (β * v) * Real.sinh (β * (u - T)) / Real.sinh (β * T)) / (2 * β) := by
    rw [show Real.cos (β * T) * Real.cos (β * (T - -v)) / (2 * β * Real.sin (β * T)) =
      (Real.cos (β * T) * Real.cos (β * (T - -v)) / Real.sin (β * T)) / (2 * β) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hmul_eq : Real.cos (β * T) * (Real.cos (β * (T - -v)) / (2 * β * Real.sin (β * T))) =
      Real.cos (β * T) * Real.cos (β * (T - -v)) / (2 * β * Real.sin (β * T)) := by ring
  linarith

/-- For `0 < T` and `0 < m < (π / (2 T))²`, the Green's function satisfies
`cos(√m T) * G_m(0, s) ≤ G_m(t, s)` for all `t, s ∈ [-T, T]`. -/
lemma greensGm_sub_cos_mul_zero_nonneg_pos_v {T β u v : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hβT_lt : β * T < Real.pi / 2) (huT : u ≤ T) (hv0 : 0 < v) (hvu : v ≤ u) :
    Real.cos (β * T) * greensGm T (β ^ 2) 0 v ≤ greensGmTriPos T (β ^ 2) u v := by
  have hm0 : 0 < β ^ 2 := by positivity
  have hβT_pos : 0 < β * T := mul_pos hβ hT
  have hsin_w : 0 < Real.sin (β * T) :=
    Real.sin_pos_of_pos_of_lt_pi hβT_pos (lt_trans hβT_lt (half_lt_self Real.pi_pos))
  have hsinh_w : 0 < Real.sinh (β * T) := Real.sinh_pos_iff.mpr hβT_pos
  have hcos_w_pos : 0 < Real.cos (β * T) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hβT_pos], hβT_lt⟩
  have hsqrt : Real.sqrt (β ^ 2) = β := Real.sqrt_sq hβ.le
  have hvT : v ≤ T := hvu.trans huT
  have hv_mem : v ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hvT⟩
  let phi : ℝ → ℝ := fun x ↦ greensGmTriPos T (β ^ 2) x v
  let A : ℝ := Real.cos (β * v) / Real.sin (β * T)
  let B : ℝ := Real.sinh (β * v) / Real.sinh (β * T)
  have hbv_pos : 0 < β * v := mul_pos hβ hv0
  have hbv_le : β * v ≤ β * T := mul_le_mul_of_nonneg_left hvT hβ.le
  have hA_pos : 0 < A := div_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hbv_pos, Real.pi_pos], by linarith [hbv_le, hβT_lt]⟩)
    hsin_w
  have hB_pos : 0 < B := div_pos (Real.sinh_pos_iff.mpr hbv_pos) hsinh_w
  have hphi_eq : phi = fun x ↦
      (A * Real.cos (β * (x - T)) + B * Real.sinh (β * (x - T))) / (2 * β) := by
    ext x; dsimp only [phi, A, B]; rw [greensGmTriPos_def, hsqrt]; ring
  have hphi_cont : Continuous phi := by rw [hphi_eq]; fun_prop
  have hphi_deriv : ∀ x, HasDerivAt phi
      ((-A * Real.sin (β * (x - T)) + B * Real.cosh (β * (x - T))) / 2) x := fun x ↦ by
    have hlin : HasDerivAt (fun y ↦ β * (y - T)) β x := by
      simpa using ((hasDerivAt_id x).sub_const T).const_mul β
    have hcs : HasDerivAt (fun y ↦ Real.cos (β * (y - T))) (-Real.sin (β * (x - T)) * β) x :=
      hlin.cos
    have hsn : HasDerivAt (fun y ↦ Real.sinh (β * (y - T))) (Real.cosh (β * (x - T)) * β) x :=
      hlin.sinh
    rw [hphi_eq]
    exact (((hcs.const_mul A).add (hsn.const_mul B)).div_const (2 * β)).congr_deriv (by
      field_simp [hβ.ne'])
  have hderiv_anti : StrictAntiOn (deriv phi) (interior (Icc v T)) := by
    intro x₁ hx₁ x₂ hx₂ hx12
    rw [interior_Icc] at hx₁ hx₂
    rw [(hphi_deriv x₁).deriv, (hphi_deriv x₂).deriv]
    have hx1_nonpos : β * (x₁ - T) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith [hx₁.2])
    have hx2_nonpos : β * (x₂ - T) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith [hx₂.2])
    have h1_lo : -(β * T) ≤ β * (x₁ - T) := by
      have : -T ≤ x₁ - T := by linarith [hx₁.1]
      linarith [mul_le_mul_of_nonneg_left this hβ.le]
    have h2_lo : -(β * T) ≤ β * (x₂ - T) := by
      have : -T ≤ x₂ - T := by linarith [hx₂.1]
      linarith [mul_le_mul_of_nonneg_left this hβ.le]
    have hm1 : β * (x₁ - T) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hβT_lt], by linarith [Real.pi_pos]⟩
    have hm2 : β * (x₂ - T) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hβT_lt], by linarith [Real.pi_pos]⟩
    have hsin_lt : Real.sin (β * (x₁ - T)) < Real.sin (β * (x₂ - T)) :=
      Real.strictMonoOn_sin hm1 hm2 (mul_lt_mul_of_pos_left (sub_lt_sub_right hx12 T) hβ)
    have hcosh_lt : Real.cosh (β * (x₂ - T)) < Real.cosh (β * (x₁ - T)) := by
      rw [Real.cosh_lt_cosh, abs_of_nonpos hx2_nonpos, abs_of_nonpos hx1_nonpos]
      have : β * (x₁ - T) < β * (x₂ - T) := mul_lt_mul_of_pos_left (sub_lt_sub_right hx12 T) hβ
      linarith
    have hterm1 : -A * Real.sin (β * (x₂ - T)) < -A * Real.sin (β * (x₁ - T)) := by
      have := mul_lt_mul_of_pos_left hsin_lt hA_pos; linarith
    have hterm2 : B * Real.cosh (β * (x₂ - T)) < B * Real.cosh (β * (x₁ - T)) :=
      mul_lt_mul_of_pos_left hcosh_lt hB_pos
    linarith
  have hphi_concave : StrictConcaveOn ℝ (Icc v T) phi :=
    hderiv_anti.strictConcaveOn_of_deriv (convex_Icc v T) hphi_cont.continuousOn
  have hphi_v : Real.cos (β * T) * greensGm T (β ^ 2) 0 v ≤ phi v := by
    have hv_eq : phi v = greensGm T (β ^ 2) v v := by
      have hfv : foldTriangle v v = (v, v) := by
        rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, le_rfl⟩ h]
      rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hfv]
    rw [hv_eq]
    have hG0v_le : greensGm T (β ^ 2) 0 v ≤ 1 / (2 * β * Real.sin (β * T)) := by
      rw [greensGm_zero_left_eq hT hβ hv_mem]
      exact div_le_div_of_nonneg_right (Real.cos_le_one _) (by positivity)
    have hscale : Real.cos (β * T) * (1 / (2 * β * Real.sin (β * T))) =
        Real.cos (β * T) / (2 * β * Real.sin (β * T)) := by ring
    exact (mul_le_mul_of_nonneg_left hG0v_le hcos_w_pos.le).trans
      (hscale ▸ greensGm_diag_ge_cos_div hT hβ hβT_lt hv_mem)
  have hphi_T : Real.cos (β * T) * greensGm T (β ^ 2) 0 v ≤ phi T := by
    dsimp only [phi]
    rw [greensGmTriPos_def, hsqrt, greensGm_zero_left_eq hT hβ hv_mem, abs_of_pos hv0]
    simp only [sub_self, mul_zero, Real.cos_zero, Real.sinh_zero, mul_one, zero_div, add_zero]
    have htrig : Real.cos (β * T) * Real.cos (β * (T - v)) ≤ Real.cos (β * v) := by
      have hsub : Real.cos (β * v) - Real.cos (β * T) * Real.cos (β * (T - v)) =
          Real.sin (β * T) * Real.sin (β * (T - v)) := by
        have := Real.cos_sub (β * T) (β * (T - v))
        rw [show β * T - β * (T - v) = β * v by ring] at this; linarith
      have hTv_nn : 0 ≤ β * (T - v) := mul_nonneg hβ.le (by linarith)
      have hTv_le : β * (T - v) ≤ Real.pi := by
        have : β * (T - v) ≤ β * T := mul_le_mul_of_nonneg_left (by linarith) hβ.le
        linarith [hβT_lt, Real.pi_pos]
      have hprod_nn : 0 ≤ Real.sin (β * T) * Real.sin (β * (T - v)) :=
        mul_nonneg hsin_w.le (Real.sin_nonneg_of_nonneg_of_le_pi hTv_nn hTv_le)
      linarith
    rw [show (Real.cos (β * v) / Real.sin (β * T)) / (2 * β) =
      Real.cos (β * v) / (2 * β * Real.sin (β * T)) by ring,
      show Real.cos (β * T) * (Real.cos (β * (T - v)) / (2 * β * Real.sin (β * T))) =
      (Real.cos (β * T) * Real.cos (β * (T - v))) / (2 * β * Real.sin (β * T)) by ring]
    exact div_le_div_of_nonneg_right htrig (by positivity)
  change Real.cos (β * T) * greensGm T (β ^ 2) 0 v ≤ phi u
  rcases hvu.eq_or_lt with rfl | hvu'
  · exact hphi_v
  · rcases huT.eq_or_lt with rfl | huT'
    · exact hphi_T
    · have hTv : 0 < T - v := by linarith
      let a : ℝ := (T - u) / (T - v)
      let b : ℝ := (u - v) / (T - v)
      have ha : 0 < a := div_pos (by linarith) hTv
      have hb : 0 < b := div_pos (by linarith) hTv
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hTv.ne']; ring
      have hcomb : a • v + b • T = u := by
        simp only [smul_eq_mul, a, b]; field_simp [hTv.ne']; ring
      have hcc := hphi_concave.concaveOn.2 ⟨le_rfl, hvT⟩ ⟨hvT, le_rfl⟩ ha.le hb.le hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcc
      have h1 : a * min (phi v) (phi T) ≤ a * phi v :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
      have h2 : b * min (phi v) (phi T) ≤ b * phi T :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le
      have hmin : min (phi v) (phi T) ≤ a * phi v + b * phi T := by
        calc
          min (phi v) (phi T) = (a + b) * min (phi v) (phi T) := by rw [hab, one_mul]
          _ = a * min (phi v) (phi T) + b * min (phi v) (phi T) := by ring
          _ ≤ a * phi v + b * phi T := add_le_add h1 h2
      exact (le_min hphi_v hphi_T).trans (hmin.trans hcc)

/-- For `0 < T` and `0 < m < (π / (2 T))²`, the Green's function satisfies
`cos(√m T) * G_m(0, s) ≤ G_m(t, s)` for all `t, s ∈ [-T, T]`. -/
lemma greensGm_sub_cos_mul_zero_nonneg_key {T β u v : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hβT_lt : β * T < Real.pi / 2) (hu0 : 0 ≤ u) (huT : u ≤ T) (huv1 : -u ≤ v) (huv2 : v ≤ u) :
    Real.cos (β * T) * greensGm T (β ^ 2) 0 v ≤ greensGm T (β ^ 2) u v := by
  have hm0 : 0 < β ^ 2 := by positivity
  have hf : foldTriangle u v = (u, v) := by
    rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨huv1, huv2⟩ h]
  have hguv : greensGm T (β ^ 2) u v = greensGmTriPos T (β ^ 2) u v := by
    rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hf]
  rw [hguv]
  rcases le_or_gt v 0 with hv0 | hv0
  · exact greensGm_sub_cos_mul_zero_nonneg_neg_v hT hβ hβT_lt hu0 huT huv1 hv0
  · exact greensGm_sub_cos_mul_zero_nonneg_pos_v hT hβ hβT_lt huT hv0 huv2

/-- For `0 < T` and `0 < m < (π / (2 T))²`, the Green's function satisfies
`cos(√m T) * G_m(0, s) ≤ G_m(t, s)` for all `t, s ∈ [-T, T]`. -/
lemma greensGm_sub_cos_mul_zero_nonneg_half {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hβT_lt : β * T < Real.pi / 2)
    (hm : β ^ 2 < (Real.pi / (2 * T)) ^ 2) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 ≤ s →
      Real.cos (β * T) * greensGm T (β ^ 2) 0 s ≤ greensGm T (β ^ 2) t s := by
  have hm0 : 0 < β ^ 2 := by positivity
  have hβT_pos : 0 < β * T := mul_pos hβ hT
  have hsin_w : 0 < Real.sin (β * T) :=
    Real.sin_pos_of_pos_of_lt_pi hβT_pos (lt_trans hβT_lt (half_lt_self Real.pi_pos))
  have hsinh_w : 0 < Real.sinh (β * T) := Real.sinh_pos_iff.mpr hβT_pos
  have hcos_w_pos : 0 < Real.cos (β * T) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hβT_pos], hβT_lt⟩
  have hsqrt : Real.sqrt (β ^ 2) = β := Real.sqrt_sq hβ.le
  intro t ht s hs hs0
  rw [mem_symInterval_iff] at ht hs
  by_cases hts1 : s ≤ t
  · exact greensGm_sub_cos_mul_zero_nonneg_key hT hβ hβT_lt (hs0.trans hts1) ht.2 (by linarith) hts1
  · by_cases hts2 : t ≤ -s
    · rw [← greensGm_neg_neg T (β ^ 2) t s,
        show greensGm T (β ^ 2) 0 s = greensGm T (β ^ 2) 0 (-s) by
          simpa using (greensGm_neg_neg T (β ^ 2) 0 s).symm]
      exact greensGm_sub_cos_mul_zero_nonneg_key hT hβ hβT_lt
        (by linarith) (by linarith) (by linarith) (by linarith)
    · push Not at hts1 hts2
      have hfold : foldTriangle t s = (s, t) := by
        rw [foldTriangle_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hts1),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hts2.le, hts1.le⟩ h]
      have hgt : greensGm T (β ^ 2) t s = greensGmTriPos T (β ^ 2) s t := by
        rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hfold]
      rcases le_or_gt t 0 with ht0 | ht0
      · rw [hgt, greensGmTriPos_def, hsqrt,
          greensGm_zero_left_eq hT hβ (mem_symInterval_iff.mpr hs), abs_of_nonneg hs0]
        have ht2_nn : 0 ≤ Real.sinh (β * t) * Real.sinh (β * (s - T)) / Real.sinh (β * T) := by
          have h1 : β * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le ht0
          have h2 : β * (s - T) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith)
          exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
            (Real.sinh_nonpos_iff.mpr h1) (Real.sinh_nonpos_iff.mpr h2)) hsinh_w.le
        have hnt_le : β * -t ≤ β * T := mul_le_mul_of_nonneg_left (by linarith) hβ.le
        have hc1 : Real.cos (β * T) ≤ Real.cos (β * t) := by
          rw [show β * t = -(β * -t) by ring, Real.cos_neg]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨mul_nonneg hβ.le (by linarith), by linarith [hβT_lt]⟩
            ⟨hβT_pos.le, by linarith [hβT_lt]⟩ hnt_le
        have hbTs_nn : 0 ≤ β * (T - s) := mul_nonneg hβ.le (by linarith)
        have hbTs_le : β * (T - s) ≤ β * T := mul_le_mul_of_nonneg_left (by linarith) hβ.le
        have hcs_nn : 0 ≤ Real.cos (β * (T - s)) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hbTs_nn, Real.pi_pos], by linarith [hbTs_le,
            hβT_lt]⟩
        have hcos_eq : Real.cos (β * (s - T)) = Real.cos (β * (T - s)) := by
          rw [show β * (s - T) = -(β * (T - s)) by ring, Real.cos_neg]
        rw [hcos_eq]
        have h1 : Real.cos (β * T) * Real.cos (β * (T - s)) / Real.sin (β * T) ≤
            Real.cos (β * t) * Real.cos (β * (T - s)) / Real.sin (β * T) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hcs_nn) hsin_w.le
        have hmul_eq : Real.cos (β * T) *
            (Real.cos (β * (T - s)) / (2 * β * Real.sin (β * T))) =
            (Real.cos (β * T) * Real.cos (β * (T - s)) / Real.sin (β * T)) / (2 * β) := by ring
        rw [hmul_eq]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · let ψ : ℝ → ℝ := fun x ↦ greensGmTriPos T (β ^ 2) s x
        let C1 : ℝ := Real.cos (β * (s - T)) / Real.sin (β * T)
        let C2 : ℝ := Real.sinh (β * (s - T)) / Real.sinh (β * T)
        have hbTs_nn : 0 ≤ β * (T - s) := mul_nonneg hβ.le (by linarith)
        have hbTs_le : β * (T - s) ≤ β * T := mul_le_mul_of_nonneg_left (by linarith) hβ.le
        have hC1_nn : 0 ≤ C1 := by
          have hc : 0 ≤ Real.cos (β * (s - T)) := by
            rw [show β * (s - T) = -(β * (T - s)) by ring, Real.cos_neg]
            exact Real.cos_nonneg_of_mem_Icc
              ⟨by linarith [hbTs_nn, Real.pi_pos], by linarith [hbTs_le, hβT_lt]⟩
          exact div_nonneg hc hsin_w.le
        have hC2_np : C2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith))) hsinh_w.le
        have hψ_eq : ψ = fun x ↦ (C1 * Real.cos (β * x) + C2 * Real.sinh (β * x)) / (2 * β) := by
          ext x; dsimp only [ψ, C1, C2]; rw [greensGmTriPos_def, hsqrt]; ring
        have hψ_d1 : ∀ x, HasDerivAt ψ
            ((-C1 * Real.sin (β * x) + C2 * Real.cosh (β * x)) / 2) x := fun x ↦ by
          have hlin : HasDerivAt (fun y ↦ β * y) β x := by
            simpa using (hasDerivAt_id x).const_mul β
          rw [hψ_eq]
          exact ((((Real.hasDerivAt_cos (β * x)).comp x hlin).const_mul C1).add
            (((Real.hasDerivAt_sinh (β * x)).comp x hlin).const_mul C2)).div_const
            (2 * β) |>.congr_deriv (by field_simp [hβ.ne'])
        have hψ_d2 : ∀ x, HasDerivAt (deriv ψ)
            (β * (-C1 * Real.cos (β * x) + C2 * Real.sinh (β * x)) / 2) x := fun x ↦ by
          have hdeq : deriv ψ = fun y ↦ (-C1 * Real.sin (β * y) + C2 * Real.cosh (β * y)) / 2 :=
            funext fun y ↦ (hψ_d1 y).deriv
          rw [hdeq]
          have hlin : HasDerivAt (fun y ↦ β * y) β x := by
            simpa using (hasDerivAt_id x).const_mul β
          exact ((((Real.hasDerivAt_sin (β * x)).comp x hlin).const_mul (-C1)).add
            (((Real.hasDerivAt_cosh (β * x)).comp x hlin).const_mul C2)).div_const
            2 |>.congr_deriv (by ring)
        have hψ_conc : ConcaveOn ℝ (Icc 0 s) ψ :=
          AntitoneOn.concaveOn_of_deriv (convex_Icc 0 s)
            (fun x _ ↦ (hψ_d1 x).continuousAt.continuousWithinAt)
            (fun x _ ↦ (hψ_d1 x).differentiableAt.differentiableWithinAt)
            ((antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
              (fun x _ ↦ (hψ_d2 x).continuousAt.continuousWithinAt)
              (fun x _ ↦ (hψ_d2 x).differentiableAt.differentiableWithinAt)
              fun x hx ↦ by
                rw [interior_Icc] at hx
                rw [(hψ_d2 x).deriv]
                have hbx_nn : 0 ≤ β * x := mul_nonneg hβ.le hx.1.le
                have hbx_le : β * x ≤ β * T :=
                  mul_le_mul_of_nonneg_left (hx.2.le.trans hs.2) hβ.le
                have hcosx : 0 ≤ Real.cos (β * x) := Real.cos_nonneg_of_mem_Icc
                  ⟨by linarith [hbx_nn, Real.pi_pos], by linarith [hbx_le, hβT_lt]⟩
                have hsinhx : 0 ≤ Real.sinh (β * x) := Real.sinh_nonneg_iff.mpr hbx_nn
                have ht1 : 0 ≤ C1 * Real.cos (β * x) := mul_nonneg hC1_nn hcosx
                have ht2 : C2 * Real.sinh (β * x) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg hC2_np hsinhx
                have hnum : -C1 * Real.cos (β * x) + C2 * Real.sinh (β * x) ≤ 0 := by linarith
                exact div_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonneg_of_nonpos hβ.le hnum) zero_le_two).mono
              interior_subset)
        have hψ0 : Real.cos (β * T) * greensGm T (β ^ 2) 0 s ≤ ψ 0 := by
          have h0eq : ψ 0 = greensGm T (β ^ 2) 0 s := by
            rw [greensGm_symm]
            have hf0 : foldTriangle s 0 = (s, 0) := by
              rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, hs0⟩ h]
            rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hf0]
          rw [h0eq]
          have hG0_pos : 0 < greensGm T (β ^ 2) 0 s :=
            greensGm_pos_of_pos_lt_pi_div_two_sq hT hm0 hm 0
              (mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩) s (mem_symInterval_iff.mpr hs)
          exact mul_le_of_le_one_left hG0_pos.le (Real.cos_le_one _)
        have hψs : Real.cos (β * T) * greensGm T (β ^ 2) 0 s ≤ ψ s := by
          have hseq : ψ s = greensGm T (β ^ 2) s s := by
            have hfs : foldTriangle s s = (s, s) := by
              rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, le_rfl⟩ h]
            rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, hfs]
          rw [hseq]
          have hG0s_le : greensGm T (β ^ 2) 0 s ≤ 1 / (2 * β * Real.sin (β * T)) := by
            rw [greensGm_zero_left_eq hT hβ (mem_symInterval_iff.mpr hs)]
            exact div_le_div_of_nonneg_right (Real.cos_le_one _) (by positivity)
          have hscale : Real.cos (β * T) * (1 / (2 * β * Real.sin (β * T))) =
              Real.cos (β * T) / (2 * β * Real.sin (β * T)) := by ring
          exact (mul_le_mul_of_nonneg_left hG0s_le hcos_w_pos.le).trans
            (hscale ▸ greensGm_diag_ge_cos_div hT hβ hβT_lt (mem_symInterval_iff.mpr hs))
        rw [hgt]
        have hs_pos : 0 < s := ht0.trans hts1
        let a : ℝ := (s - t) / s
        let b : ℝ := t / s
        have ha : 0 ≤ a := div_nonneg (by linarith) hs_pos.le
        have hb : 0 ≤ b := div_nonneg ht0.le hs_pos.le
        have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hs_pos.ne']; ring
        have hcomb : a • (0 : ℝ) + b • s = t := by
          simp only [smul_eq_mul, mul_zero, zero_add, b]; exact div_mul_cancel₀ t hs_pos.ne'
        have hcc := hψ_conc.2 ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ ha hb hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hcc
        have h1 : a * min (ψ 0) (ψ s) ≤ a * ψ 0 := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
        have h2 : b * min (ψ 0) (ψ s) ≤ b * ψ s := mul_le_mul_of_nonneg_left (min_le_right _ _) hb
        have hmin : min (ψ 0) (ψ s) ≤ a * ψ 0 + b * ψ s := by
          calc
            min (ψ 0) (ψ s) = (a + b) * min (ψ 0) (ψ s) := by rw [hab, one_mul]
            _ = a * min (ψ 0) (ψ s) + b * min (ψ 0) (ψ s) := by ring
            _ ≤ a * ψ 0 + b * ψ s := add_le_add h1 h2
        exact (le_min hψ0 hψs).trans (hmin.trans hcc)

/-- For `0 < T` and `0 < m < (π / (2 T))²`, the Green's function satisfies
`cos(√m T) * G_m(0, s) ≤ G_m(t, s)` for all `t, s ∈ [-T, T]`. -/
lemma greensGm_sub_cos_mul_zero_nonneg {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      Real.cos (Real.sqrt m * T) * greensGm T m 0 s ≤ greensGm T m t s := by
  have hβT_lt : Real.sqrt m * T < Real.pi / 2 := sqrt_mul_lt_pi_div_two hT hm
  obtain ⟨β, hβ, rfl⟩ : ∃ β : ℝ, 0 < β ∧ β ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hm0, Real.sq_sqrt hm0.le⟩
  rw [Real.sqrt_sq hβ.le] at hβT_lt ⊢
  intro t ht s hs
  rcases le_total 0 s with hs0 | hs0
  · exact greensGm_sub_cos_mul_zero_nonneg_half hT hβ hβT_lt hm t ht s hs hs0
  · rw [← greensGm_neg_neg T (β ^ 2) t s,
      show greensGm T (β ^ 2) 0 s = greensGm T (β ^ 2) 0 (-s) by
        simpa using (greensGm_neg_neg T (β ^ 2) 0 s).symm]
    exact greensGm_sub_cos_mul_zero_nonneg_half hT hβ hβT_lt hm
      (-t) (mem_symInterval_iff.mpr ⟨by linarith [(mem_symInterval_iff.mp ht).2],
        by linarith [(mem_symInterval_iff.mp ht).1]⟩)
      (-s) (mem_symInterval_iff.mpr ⟨by linarith [(mem_symInterval_iff.mp hs).2],
        by linarith [(mem_symInterval_iff.mp hs).1]⟩) (by linarith)


end Papers.arxiv_2601_13291
