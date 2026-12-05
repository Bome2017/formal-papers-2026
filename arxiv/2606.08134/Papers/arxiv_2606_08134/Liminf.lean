/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Abdilaziz Zoir Ugli
   Komilov, "Homogenization in fractional phase transitions at the critical scale",
   arXiv:2606.08134, https://arxiv.org/abs/2606.08134v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08134.SmallScaleLiminf
public import PaperLib.Analysis.CalculusOfVariations.FilterGamma

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Averaging and `Γ`-Liminf Inequality for Critical Phase Transitions

Medium-scale periodic-averaging lower bounds, single-jump local lower bounds, and the sequential
and filter-indexed `Γ`-liminf inequalities for critical-scale $H^{1/2}$ phase-transition
functionals with periodic coefficients (`arXiv:2606.08134`, Section 4.1 and
Theorem `\ref{sub-main}(i)`).

## Main declarations

* `Papers.arxiv_2606_08134.step2_periodic_averaging_lower_bound`: medium-scale periodic-averaging
  lower bound `8 θ'' (1 - τ)² (ā - 6 τ β_a)` on `(t₁ - ρ, t₁ + ρ) \ I_1^ε` (`\eqref{second-lb}`).
* `Papers.arxiv_2606_08134.local_jump_liminf`: single-jump local lower bound
  `8 ((1 - λ) a_min + λ ā)` (`\eqref{local liminf}`).
* `Papers.arxiv_2606_08134.gamma_liminf_seq`, `Papers.arxiv_2606_08134.gamma_liminf_filter`:
  sequential and filter-indexed `Γ`-liminf inequalities (`Theorem \ref{sub-main}(i)`).

## Source correspondence

* `2026BK.tex`:
  * Section 4.1, Step 2 (`\eqref{second-lb}`, lines 704–836):
    `step2_periodic_averaging_lower_bound`.
  * Section 4.1 & Theorem `\ref{sub-main}(i)` (`\eqref{local liminf}`, lines 515–516 & 537–840):
    `local_jump_liminf`, `gamma_liminf_seq`, `gamma_liminf_filter`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08134

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

/-! ### Step 2: Medium-scale periodic-averaging lower bound -/

section Step2PeriodicAveraging

private lemma measurableSet_gridOpenCell (x₀ h : ℝ) (k : ℤ) :
    MeasurableSet (gridOpenCell x₀ h k) := by
  rw [gridOpenCell_def]
  exact measurableSet_Ioo

private lemma measurableSet_gridCell (x₀ h : ℝ) (k : ℤ) :
    MeasurableSet (gridCell x₀ h k) := by
  rw [gridCell_def]
  exact measurableSet_Ico

private lemma card_filter_not_disjoint_gridOpenCell_le_two {t₁ ρ h l₁ r₁ : ℝ}
    [DecidablePred fun k ↦ ¬ Disjoint (gridOpenCell t₁ h k) (Ioo l₁ r₁)]
    (hh : 0 < h) (hlen : r₁ - l₁ < h) :
    ((centeredGridIdx ρ h).filter fun k ↦
      ¬ Disjoint (gridOpenCell t₁ h k) (Ioo l₁ r₁)).card ≤ 2 := by
  set S := (centeredGridIdx ρ h).filter fun k ↦
    ¬ Disjoint (gridOpenCell t₁ h k) (Ioo l₁ r₁)
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; simp
  · let k₀ := S.min' hne
    have hk₀_mem := Finset.mem_filter.mp (S.min'_mem hne)
    obtain ⟨x₀, hx₀_cell, hx₀_I⟩ := Set.not_disjoint_iff.mp hk₀_mem.2
    have hsub : S ⊆ Finset.Icc k₀ (k₀ + 1) := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      obtain ⟨y, hy_cell, hy_I⟩ := Set.not_disjoint_iff.mp hk_mem.2
      have hge : k₀ ≤ k := Finset.min'_le S k hk
      have hle : k ≤ k₀ + 1 := by
        by_contra! hgt
        have hgt2 : (k₀ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : k₀ + 2 ≤ k)
        have hstep1 : t₁ + ((k₀ : ℝ) + 1) * h < t₁ + (k : ℝ) * h := by nlinarith
        have hstep2 : x₀ < t₁ + ((k₀ : ℝ) + 1) * h := (mem_gridOpenCell.mp hx₀_cell).2
        have hstep3 : t₁ + (k : ℝ) * h < y := (mem_gridOpenCell.mp hy_cell).1
        have hstep4 : y - x₀ < r₁ - l₁ := by linarith [hx₀_I.1, hy_I.2]
        have hstep5 : h ≤ ((k : ℝ) - ((k₀ : ℝ) + 1)) * h := by nlinarith
        linarith
      exact Finset.mem_Icc.mpr ⟨hge, hle⟩
    calc S.card ≤ (Finset.Icc k₀ (k₀ + 1)).card := Finset.card_le_card hsub
      _ = 2 := by rw [Int.card_Icc]; omega

private lemma periodic_intervalIntegral_nat_mul {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hc : Continuous f) (c : ℝ) (N : ℕ) :
    ∫ x in c..(c + (N : ℝ)), f x = (N : ℝ) * ∫ x in (0 : ℝ)..1, f x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, ← add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      ih, hf.intervalIntegral_add_eq (c + (N : ℝ)) 0, zero_add]
    ring

private lemma intervalIntegral_scaled_periodic_nat {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hc : Continuous f) {δ₀ h x₀ : ℝ} {N : ℕ}
    (hδ₀ : 0 < δ₀) (hh : h = (N : ℝ) * δ₀) :
    ∫ s in Ioo x₀ (x₀ + h), f (s / δ₀) = h * ∫ u in (0 : ℝ)..1, f u := by
  have hN_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hh_nn : 0 ≤ h := hh ▸ mul_nonneg hN_nn hδ₀.le
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hsub := intervalIntegral.integral_comp_mul_left (fun s ↦ f (s / δ₀)) hδ₀.ne'
    (a := x₀ / δ₀) (b := x₀ / δ₀ + (N : ℝ))
  have hlim1 : δ₀ * (x₀ / δ₀) = x₀ := mul_div_cancel₀ _ hδ₀.ne'
  have hlim2 : δ₀ * (x₀ / δ₀ + (N : ℝ)) = x₀ + h := by rw [mul_add, hlim1, hh, mul_comm]
  rw [hlim1, hlim2] at hsub
  have hclean : ∫ u in (x₀ / δ₀)..(x₀ / δ₀ + (N : ℝ)), f ((δ₀ * u) / δ₀) =
      ∫ u in (x₀ / δ₀)..(x₀ / δ₀ + (N : ℝ)), f u :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [mul_div_cancel_left₀ u hδ₀.ne']
  rw [hclean] at hsub
  have hmul := congrArg (δ₀ * ·) hsub
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hδ₀.ne', one_mul] at hmul
  rw [← hmul, periodic_intervalIntegral_nat_mul hf hc (x₀ / δ₀) N,
    ← mul_assoc, mul_comm δ₀ (N : ℝ), ← hh]

private lemma lintegral_gridCell_square_eq {a : ℝ → ℝ → ℝ} {α β δ₀ h x₁ x₂ : ℝ} {N : ℕ}
    (ha : IsPeriodicKernel a α β) (hδ₀ : 0 < δ₀) (hN : 1 ≤ N) (hh : h = (N : ℝ) * δ₀) :
    ∫⁻ t in Ioo x₂ (x₂ + h), ∫⁻ s in Ioo x₁ (x₁ + h), ENNReal.ofReal (a (s / δ₀) (t / δ₀)) =
      ENNReal.ofReal (h ^ 2 * kernelMean a) := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := hh ▸ mul_pos hN_pos hδ₀
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ ENNReal.ofReal (a (s / δ₀) (t / δ₀))
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    ENNReal.continuous_ofReal.measurable.comp
      (ha.continuous.measurable.comp ((measurable_snd.div_const δ₀).prodMk
        (measurable_fst.div_const δ₀)))
  change (∫⁻ t in Ioo x₂ (x₂ + h), ∫⁻ s in Ioo x₁ (x₁ + h), Φ t s) =
    ENNReal.ofReal (h ^ 2 * kernelMean a)
  rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
  have ha_cont_s (s : ℝ) : Continuous fun t : ℝ ↦ a (s / δ₀) (t / δ₀) :=
    ha.continuous.comp (continuous_const.prodMk (continuous_id.div_const δ₀))
  have hinner (s : ℝ) :
      (∫⁻ t in Ioo x₂ (x₂ + h), Φ t s) =
        ENNReal.ofReal (h * ∫ v in (0 : ℝ)..1, a (s / δ₀) v) := by
    have hint : IntegrableOn (fun t ↦ a (s / δ₀) (t / δ₀)) (Ioo x₂ (x₂ + h)) volume :=
      ((ha_cont_s s).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    dsimp only [Φ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t ↦ ha.nonneg _ _),
      intervalIntegral_scaled_periodic_nat (ha.periodic_snd (s / δ₀))
        (ha.continuous.comp (continuous_const.prodMk continuous_id)) hδ₀ hh]
  simp_rw [hinner]
  have hmean_cont : Continuous fun u : ℝ ↦ h * ∫ v in (0 : ℝ)..1, a u v :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ha.continuous 0 1)
  have hmean_per : Function.Periodic (fun u : ℝ ↦ h * ∫ v in (0 : ℝ)..1, a u v) 1 := fun u ↦ by
    simp only [ha.periodic_fst _ u]
  have hout_int : IntegrableOn (fun s ↦ h * ∫ v in (0 : ℝ)..1, a (s / δ₀) v)
      (Ioo x₁ (x₁ + h)) volume :=
    ((hmean_cont.comp (continuous_id.div_const δ₀)).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hout_nn : 0 ≤ᵐ[volume.restrict (Ioo x₁ (x₁ + h))]
      fun s ↦ h * ∫ v in (0 : ℝ)..1, a (s / δ₀) v :=
    Eventually.of_forall fun s ↦ mul_nonneg hh_pos.le
      (intervalIntegral.integral_nonneg zero_le_one fun v _ ↦ ha.nonneg _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hout_int hout_nn,
    intervalIntegral_scaled_periodic_nat hmean_per hmean_cont hδ₀ hh,
    intervalIntegral.integral_const_mul, kernelMean_def]
  congr 1
  ring

private lemma volume_gridCell_sdiff_well_le {t₁ h τ : ℝ} {u u₀ : ℝ → ℝ} {k : ℤ}
    {P : ℝ → Prop} (hP : MeasurableSet {x : ℝ | P x})
    (hτ : τ < 1 / 8) (hh : 0 < h)
    (hu₀_meas : Measurable u₀)
    (hae_k : u =ᵐ[volume.restrict (gridOpenCell t₁ h k)] u₀)
    (hvol_ge : (1 - 2 * τ) * h ≤ (volume {t ∈ gridCell t₁ h k | P (u t)}).toReal) :
    volume (gridOpenCell t₁ h k \ {t ∈ gridOpenCell t₁ h k | P (u₀ t)}) ≤
      ENNReal.ofReal (2 * τ * h) := by
  let Ik := gridOpenCell t₁ h k
  have hIk_meas : MeasurableSet Ik := measurableSet_gridOpenCell t₁ h k
  let S₀ := {t ∈ Ik | P (u₀ t)}
  have hS₀_meas : MeasurableSet S₀ := hIk_meas.inter (hu₀_meas hP)
  have hIk_vol : volume Ik = ENNReal.ofReal h := volume_gridOpenCell t₁ h k
  have hae_cell : u =ᵐ[volume.restrict (gridCell t₁ h k)] u₀ := by
    rwa [gridCell_def, ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
  have h1 : ({t ∈ gridCell t₁ h k | P (u t)} : Set ℝ) =ᵐ[volume]
      {t ∈ gridCell t₁ h k | P (u₀ t)} :=
    Filter.eventuallyEqSet_iff.mpr <| by
      filter_upwards [(ae_restrict_iff' (measurableSet_gridCell t₁ h k)).mp hae_cell] with t ht
      exact and_congr_right fun htI ↦ by rw [ht htI]
  have h2 : ({t ∈ gridCell t₁ h k | P (u₀ t)} : Set ℝ) =ᵐ[volume] S₀ :=
    Filter.eventuallyEqSet_iff.mpr <| by
      have hae_I : gridCell t₁ h k =ᵐ[volume] Ik := by
        dsimp only [Ik]
        rw [gridCell_def, gridOpenCell_def]
        exact Ioo_ae_eq_Ico.symm
      filter_upwards [Filter.eventuallyEqSet_iff.mp hae_I] with t ht
      exact and_congr_left fun _ ↦ ht
  have hfin : volume S₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (hIk_vol ▸ ENNReal.ofReal_ne_top) (measure_mono (sep_subset _ _))
  have hS₀_eq : volume S₀ = ENNReal.ofReal (volume {t ∈ gridCell t₁ h k | P (u t)}).toReal := by
    rw [measure_congr (h1.trans h2), ENNReal.ofReal_toReal hfin]
  have hsum := measure_union (μ := volume) (s₁ := S₀) (s₂ := Ik \ S₀)
    disjoint_sdiff_self_right (hIk_meas.diff hS₀_meas)
  rw [union_sdiff_cancel (sep_subset _ _), hIk_vol] at hsum
  have hS₀_ge : ENNReal.ofReal ((1 - 2 * τ) * h) ≤ volume S₀ :=
    hS₀_eq ▸ ENNReal.ofReal_le_ofReal hvol_ge
  have hleft : ENNReal.ofReal h - volume S₀ = volume (Ik \ S₀) :=
    ENNReal.sub_eq_of_eq_add_rev hfin hsum
  rw [← hleft]
  refine (tsub_le_tsub_left hS₀_ge (ENNReal.ofReal h)).trans ?_
  rw [← ENNReal.ofReal_sub _ (mul_nonneg (by linarith) hh.le)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma kernel_pure_cells_lintegral_ge {a : ℝ → ℝ → ℝ} {α β δ₀ h t₁ ρ τ : ℝ}
    {u u₀ : ℝ → ℝ} {K : Finset ℤ} {k m : ℤ} {N : ℕ}
    (ha : IsPeriodicKernel a α β) (hδ₀ : 0 < δ₀) (hN : 1 ≤ N)
    (hh : h = (N : ℝ) * δ₀) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hu₀_meas : Measurable u₀)
    (hu_ae : u =ᵐ[volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))] u₀)
    (hkK : k ∈ K) (hmK : m ∈ K)
    (hK_sub : ∀ j ∈ K, gridOpenCell t₁ h j ⊆ Ioo (t₁ - ρ) (t₁ + ρ))
    (hk1 : k ∈ indexSetP1 τ t₁ h u K)
    (hm2 : m ∈ indexSetP2 τ t₁ h u K) :
    ENNReal.ofReal ((kernelMean a - 6 * τ * β) * h ^ 2) ≤
      ∫⁻ t in {t ∈ gridOpenCell t₁ h m | 1 - τ ≤ u₀ t},
        ∫⁻ s in {s ∈ gridOpenCell t₁ h k | u₀ s ≤ τ - 1},
          ENNReal.ofReal (a (s / δ₀) (t / δ₀)) := by
  by_cases hpos : kernelMean a - 6 * τ * β ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hpos (sq_nonneg h))]
    exact zero_le
  · push Not at hpos
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
    have hh_pos : 0 < h := hh ▸ mul_pos hN_pos hδ₀
    have hτ₀ : 0 < τ := hτ.1
    have hβ₀ : 0 < β := ha.beta_pos
    let Ik := gridOpenCell t₁ h k
    let Im := gridOpenCell t₁ h m
    have hIk_meas : MeasurableSet Ik := measurableSet_gridOpenCell t₁ h k
    have hIm_meas : MeasurableSet Im := measurableSet_gridOpenCell t₁ h m
    let A₀ := {s ∈ Ik | u₀ s ≤ τ - 1}
    let B₀ := {t ∈ Im | 1 - τ ≤ u₀ t}
    have hA₀_meas : MeasurableSet A₀ := hIk_meas.inter (hu₀_meas measurableSet_Iic)
    have hB₀_meas : MeasurableSet B₀ := hIm_meas.inter (hu₀_meas measurableSet_Ici)
    have hIk_vol : volume Ik = ENNReal.ofReal h := volume_gridOpenCell t₁ h k
    have hIm_vol : volume Im = ENNReal.ofReal h := volume_gridOpenCell t₁ h m
    have hIk_diff := volume_gridCell_sdiff_well_le measurableSet_Iic hτ.2 hh_pos hu₀_meas
      (ae_restrict_of_ae_restrict_of_subset (hK_sub k hkK) hu_ae)
      (by simpa only [cellMinusVol_def, cellMinusSet_def] using (mem_indexSetP1.mp hk1).2)
    have hIm_diff := volume_gridCell_sdiff_well_le measurableSet_Ici hτ.2 hh_pos hu₀_meas
      (ae_restrict_of_ae_restrict_of_subset (hK_sub m hmK) hu_ae)
      (by simpa only [cellPlusVol_def, cellPlusSet_def] using (mem_indexSetP2.mp hm2).2)
    let Φ : ℝ → ℝ → ℝ≥0∞ := fun s t ↦ ENNReal.ofReal (a (s / δ₀) (t / δ₀))
    have hΦ_le : ∀ s t, Φ s t ≤ ENNReal.ofReal β :=
      fun s t ↦ ENNReal.ofReal_le_ofReal (ha.le_beta _ _)
    have htot := lintegral_gridCell_square_eq (x₁ := t₁ + (k : ℝ) * h)
      (x₂ := t₁ + (m : ℝ) * h) ha hδ₀ hN hh
    have htot_rw : (∫⁻ t in Im, ∫⁻ s in Ik, Φ s t) = ENNReal.ofReal (h ^ 2 * kernelMean a) := by
      have h1 : t₁ + ((k : ℝ) + 1) * h = (t₁ + (k : ℝ) * h) + h := by ring
      have h2 : t₁ + ((m : ℝ) + 1) * h = (t₁ + (m : ℝ) * h) + h := by ring
      dsimp only [Ik, Im, Φ]
      rw [gridOpenCell_def, gridOpenCell_def, h1, h2]
      exact htot
    have hsplit1 :
        (∫⁻ t in Im, ∫⁻ s in Ik, Φ s t) =
          (∫⁻ t in Im, ∫⁻ s in A₀, Φ s t) +
            (∫⁻ t in Im, ∫⁻ s in Ik \ A₀, Φ s t) := by
      have hinner (t : ℝ) :
          (∫⁻ s in Ik, Φ s t) = (∫⁻ s in A₀, Φ s t) + (∫⁻ s in Ik \ A₀, Φ s t) := by
        rw [← lintegral_union (hIk_meas.diff hA₀_meas) disjoint_sdiff_self_right,
          union_sdiff_cancel (sep_subset _ _)]
      simp_rw [hinner]
      have hm1 : Measurable fun t : ℝ ↦ ∫⁻ s in A₀, Φ s t :=
        (ENNReal.continuous_ofReal.measurable.comp
          (ha.continuous.measurable.comp ((measurable_snd.div_const δ₀).prodMk
            (measurable_fst.div_const δ₀)))).lintegral_prod_right'
      exact lintegral_add_left hm1 _
    have hsplit2 :
        (∫⁻ t in Im, ∫⁻ s in A₀, Φ s t) =
          (∫⁻ t in B₀, ∫⁻ s in A₀, Φ s t) +
            (∫⁻ t in Im \ B₀, ∫⁻ s in A₀, Φ s t) := by
      rw [← lintegral_union (hIm_meas.diff hB₀_meas) disjoint_sdiff_self_right,
        union_sdiff_cancel (sep_subset _ _)]
    have herr1 :
        (∫⁻ t in Im, ∫⁻ s in Ik \ A₀, Φ s t) ≤ ENNReal.ofReal (2 * τ * β * h ^ 2) := by
      calc (∫⁻ t in Im, ∫⁻ s in Ik \ A₀, Φ s t)
          ≤ ∫⁻ _t in Im, ∫⁻ _s in Ik \ A₀, ENNReal.ofReal β :=
            lintegral_mono fun t ↦ lintegral_mono fun s ↦ hΦ_le s t
        _ = volume Im * (volume (Ik \ A₀) * ENNReal.ofReal β) := by
            simp only [lintegral_const, Measure.restrict_apply_univ]; ring
        _ ≤ ENNReal.ofReal h * (ENNReal.ofReal (2 * τ * h) * ENNReal.ofReal β) := by
            rw [hIm_vol]; exact mul_le_mul' le_rfl (mul_le_mul' hIk_diff le_rfl)
        _ = ENNReal.ofReal (2 * τ * β * h ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hh_pos.le]
            congr 1; ring
    have herr2 :
        (∫⁻ t in Im \ B₀, ∫⁻ s in A₀, Φ s t) ≤ ENNReal.ofReal (2 * τ * β * h ^ 2) := by
      have hA₀_le : volume A₀ ≤ ENNReal.ofReal h :=
        (measure_mono (sep_subset _ _)).trans hIk_vol.le
      calc (∫⁻ t in Im \ B₀, ∫⁻ s in A₀, Φ s t)
          ≤ ∫⁻ _t in Im \ B₀, ∫⁻ _s in A₀, ENNReal.ofReal β :=
            lintegral_mono fun t ↦ lintegral_mono fun s ↦ hΦ_le s t
        _ = volume (Im \ B₀) * (volume A₀ * ENNReal.ofReal β) := by
            simp only [lintegral_const, Measure.restrict_apply_univ]; ring
        _ ≤ ENNReal.ofReal (2 * τ * h) * (ENNReal.ofReal h * ENNReal.ofReal β) :=
            mul_le_mul' hIm_diff (mul_le_mul' hA₀_le le_rfl)
        _ = ENNReal.ofReal (2 * τ * β * h ^ 2) := by
            rw [← ENNReal.ofReal_mul hh_pos.le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have h46 : ENNReal.ofReal (2 * τ * β * h ^ 2) + ENNReal.ofReal (2 * τ * β * h ^ 2) ≤
        ENNReal.ofReal (6 * τ * β * h ^ 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ τ * β * h ^ 2 by positivity])
    have hsum_le :
        ENNReal.ofReal (h ^ 2 * kernelMean a) ≤
          (∫⁻ t in B₀, ∫⁻ s in A₀, Φ s t) + ENNReal.ofReal (6 * τ * β * h ^ 2) := by
      rw [← htot_rw, hsplit1, hsplit2, add_assoc]
      exact add_le_add le_rfl ((add_le_add herr2 herr1).trans h46)
    have hsub := tsub_le_tsub_right hsum_le (ENNReal.ofReal (6 * τ * β * h ^ 2))
    rw [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_sub _ (by positivity)] at hsub
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hsub

private lemma criticalEnergyOnSet_sdiff_ge_pure_cell_sum {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {u : ℝ → ℝ} {α β δ₀ ε₀ t₁ ρ l₁ r₁ h τ : ℝ} {P₀ : Finset ℤ} {N : ℕ}
    (ha : IsPeriodicKernel a α β) (hρ : 0 < ρ)
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1)
    (hδ₀ : 0 < δ₀) (hN : 1 ≤ N) (hh : h = (N : ℝ) * δ₀)
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hmean_nn : 0 ≤ kernelMean a - 6 * τ * β)
    (hu : AEMeasurable u (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hdisj_sub : ∀ k ∈ centeredGridIdx ρ h \ P₀,
      Disjoint (gridOpenCell t₁ h k) (Ioo l₁ r₁)) :
    let K := centeredGridIdx ρ h
    let Ptilde₁ := indexSetP1 τ t₁ h u K \ P₀
    let Ptilde₂ := indexSetP2 τ t₁ h u K \ P₀
    (((8 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β)) *
        ((1 / |Real.log ε₀|) *
          ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂, 1 / (|(m - k : ℝ)| + 1) ^ 2) : ℝ) : EReal) ≤
      criticalEnergyOnSet W a δ₀ ε₀ (Ioo (t₁ - ρ) (t₁ + ρ) \ Ioo l₁ r₁) u := by
  intro K Ptilde₁ Ptilde₂
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hh_pos : 0 < h := hh ▸ mul_pos hN_pos hδ₀
  let u₀ := hu.mk u
  have hu₀_meas : Measurable u₀ := hu.measurable_mk
  have hu_ae : u =ᵐ[volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))] u₀ := hu.ae_eq_mk
  let J := Ioo (t₁ - ρ) (t₁ + ρ) \ Ioo l₁ r₁
  have hae_J : u =ᵐ[volume.restrict J] u₀ :=
    ae_restrict_of_ae_restrict_of_subset sdiff_subset hu_ae
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    ENNReal.ofReal (a (s / δ₀) (t / δ₀)) *
      (‖u₀ t - u₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (ha.continuous.measurable.comp ((measurable_snd.div_const δ₀).prodMk
        (measurable_fst.div_const δ₀)))).mul
      ((((hu₀_meas.comp measurable_fst).sub
        (hu₀_meas.comp measurable_snd)).eNorm.pow_const 2).div
        (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal))
  have hE_ge :
      (((ENNReal.ofReal |Real.log ε₀|)⁻¹ *
          ∫⁻ t in J, ∫⁻ s in J, Φ t s : ℝ≥0∞) : EReal) ≤
        criticalEnergyOnSet W a δ₀ ε₀ J u := by
    rw [criticalEnergyOnSet_def, EReal.coe_ennreal_le_coe_ennreal_iff]
    have hK_eq :
        (∫⁻ t in J, ∫⁻ s in J,
            ENNReal.ofReal (a (s / δ₀) (t / δ₀)) *
              (‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))) =
          ∫⁻ t in J, ∫⁻ s in J, Φ t s :=
      lintegral_congr_ae (hae_J.mono fun _ ht ↦
        lintegral_congr_ae (hae_J.mono fun _ hs ↦ by dsimp only [Φ]; rw [ht, hs]))
    rw [hK_eq]
    exact le_add_of_nonneg_left zero_le
  have hP12_disj : Disjoint Ptilde₁ Ptilde₂ :=
    (disjoint_indexSetP1_indexSetP2 (by linarith [hτ.2]) hh_pos
      (fun k hk ↦ gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hh_pos hk) hu).mono
      Finset.sdiff_subset Finset.sdiff_subset
  let U := Ptilde₁ ∪ Ptilde₂
  have hU_sub_J : ∀ j ∈ U, gridOpenCell t₁ h j ⊆ J := by
    intro j hj
    have hjK : j ∈ K \ P₀ := by
      rcases Finset.mem_union.mp hj with hj1 | hj2
      · exact Finset.mem_sdiff.mpr
          ⟨indexSetP1_subset _ _ _ _ _ (Finset.mem_sdiff.mp hj1).1,
            (Finset.mem_sdiff.mp hj1).2⟩
      · exact Finset.mem_sdiff.mpr
          ⟨indexSetP2_subset _ _ _ _ _ (Finset.mem_sdiff.mp hj2).1,
            (Finset.mem_sdiff.mp hj2).2⟩
    exact subset_sdiff.mpr
      ⟨gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hh_pos (Finset.mem_sdiff.mp hjK).1,
        hdisj_sub j hjK⟩
  have hU_disj : (U : Set ℤ).PairwiseDisjoint fun j ↦ gridOpenCell t₁ h j :=
    fun _ _ _ _ hne ↦ pairwise_disjoint_gridOpenCell t₁ h hne
  have hJ_split :
      ∑ j ∈ U, ∑ i ∈ U,
          ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in gridOpenCell t₁ h i, Φ t s ≤
        ∫⁻ t in J, ∫⁻ s in J, Φ t s := by
    have hinner (j : ℤ) :
        (∑ i ∈ U, ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in gridOpenCell t₁ h i, Φ t s) =
          ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in ⋃ i ∈ U, gridOpenCell t₁ h i, Φ t s := by
      rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        (lintegral_biUnion_finset (μ := volume) hU_disj
          (fun i _ ↦ measurableSet_gridOpenCell t₁ h i)
          (fun s ↦ ∫⁻ t in gridOpenCell t₁ h j, Φ t s)).symm
      exact lintegral_lintegral_swap hΦ_meas.aemeasurable
    simp_rw [hinner]
    calc ∑ j ∈ U, ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in ⋃ i ∈ U, gridOpenCell t₁ h i, Φ t s
        ≤ ∑ j ∈ U, ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in J, Φ t s :=
          Finset.sum_le_sum fun j _ ↦
            lintegral_mono fun _ ↦ lintegral_mono_set (iUnion₂_subset hU_sub_J)
      _ = ∫⁻ t in ⋃ j ∈ U, gridOpenCell t₁ h j, ∫⁻ s in J, Φ t s :=
          (lintegral_biUnion_finset (μ := volume) hU_disj
            (fun j _ ↦ measurableSet_gridOpenCell t₁ h j) _).symm
      _ ≤ ∫⁻ t in J, ∫⁻ s in J, Φ t s :=
          lintegral_mono_set (iUnion₂_subset hU_sub_J)
  have hcross :
      2 * ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂,
          ∫⁻ t in gridOpenCell t₁ h m, ∫⁻ s in gridOpenCell t₁ h k, Φ t s ≤
        ∑ j ∈ U, ∑ i ∈ U,
          ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in gridOpenCell t₁ h i, Φ t s := by
    have hsplit_outer := Finset.sum_union hP12_disj (f := fun j ↦
      ∑ i ∈ U, ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in gridOpenCell t₁ h i, Φ t s)
    have hterm1 :
        (∑ j ∈ Ptilde₁, ∑ i ∈ Ptilde₂,
            ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in gridOpenCell t₁ h i, Φ t s) ≤
          ∑ j ∈ Ptilde₁, ∑ i ∈ U,
            ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in gridOpenCell t₁ h i, Φ t s :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_right fun _ _ _ ↦ zero_le
    have hterm2 :
        (∑ j ∈ Ptilde₂, ∑ i ∈ Ptilde₁,
            ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in gridOpenCell t₁ h i, Φ t s) ≤
          ∑ j ∈ Ptilde₂, ∑ i ∈ U,
            ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in gridOpenCell t₁ h i, Φ t s :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left fun _ _ _ ↦ zero_le
    have hswap_sum :
        (∑ j ∈ Ptilde₁, ∑ i ∈ Ptilde₂,
            ∫⁻ t in gridOpenCell t₁ h j, ∫⁻ s in gridOpenCell t₁ h i, Φ t s) =
          ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂,
            ∫⁻ t in gridOpenCell t₁ h m, ∫⁻ s in gridOpenCell t₁ h k, Φ t s := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
      refine lintegral_congr fun t ↦ lintegral_congr fun s ↦ ?_
      dsimp only [Φ]
      rw [ha.symm (s / δ₀) (t / δ₀),
        show ‖u₀ s - u₀ t‖ₑ = ‖u₀ t - u₀ s‖ₑ by rw [← eNorm_neg, neg_sub],
        show (s - t) ^ 2 = (t - s) ^ 2 by ring]
    rw [hsplit_outer, two_mul]
    exact add_le_add (hswap_sum ▸ hterm1) (Finset.sum_comm.trans_le hterm2)
  have hcell_pair (k : ℤ) (hk : k ∈ Ptilde₁) (m : ℤ) (hm : m ∈ Ptilde₂) :
      ENNReal.ofReal ((4 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β)) /
          (|(m - k : ℝ)| + 1) ^ 2) ≤
        ∫⁻ t in gridOpenCell t₁ h m, ∫⁻ s in gridOpenCell t₁ h k, Φ t s := by
    have hk_ne_m : k ≠ m := fun heq ↦ Finset.disjoint_left.mp hP12_disj hk (heq ▸ hm)
    let A₀ := {s ∈ gridOpenCell t₁ h k | u₀ s ≤ τ - 1}
    let B₀ := {t ∈ gridOpenCell t₁ h m | 1 - τ ≤ u₀ t}
    have hA₀_meas : MeasurableSet A₀ :=
      (measurableSet_gridOpenCell t₁ h k).inter (hu₀_meas measurableSet_Iic)
    have hB₀_meas : MeasurableSet B₀ :=
      (measurableSet_gridOpenCell t₁ h m).inter (hu₀_meas measurableSet_Ici)
    have hdist_le : ∀ s ∈ A₀, ∀ t ∈ B₀,
        ENNReal.ofReal ((2 * (1 - τ)) ^ 2 / ((|(m - k : ℝ)| + 1) * h) ^ 2) *
            ENNReal.ofReal (a (s / δ₀) (t / δ₀)) ≤
          Φ t s := by
      intro s hs t ht
      dsimp only [Φ]
      rw [mul_comm]
      refine mul_le_mul' le_rfl ?_
      have hst_ne : t ≠ s := fun heq ↦ Set.disjoint_left.mp
        (pairwise_disjoint_gridOpenCell t₁ h hk_ne_m) hs.1 (heq ▸ ht.1)
      have hts_pos : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hst_ne)
      have hts_abs : |t - s| ≤ (|(m - k : ℝ)| + 1) * h := by
        rw [abs_le]
        have hsk := mem_gridOpenCell.mp hs.1
        have htm := mem_gridOpenCell.mp ht.1
        have hmk_le : (m : ℝ) - (k : ℝ) ≤ |(m - k : ℝ)| := le_abs_self _
        have hkm_le : (k : ℝ) - (m : ℝ) ≤ |(m - k : ℝ)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        constructor <;> nlinarith
      have hden_le : (t - s) ^ 2 ≤ ((|(m - k : ℝ)| + 1) * h) ^ 2 := by
        rw [← sq_abs (t - s)]
        exact pow_le_pow_left₀ (abs_nonneg _) hts_abs 2
      have hu_ge : 2 * (1 - τ) ≤ u₀ t - u₀ s := by linarith [hs.2, ht.2]
      have hunorm : ENNReal.ofReal ((2 * (1 - τ)) ^ 2) ≤ ‖u₀ t - u₀ s‖ₑ ^ 2 := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by linarith [hτ.2]),
          ← ENNReal.ofReal_pow (by linarith [hτ.2])]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith [hτ.2]) hu_ge 2)
      calc ENNReal.ofReal ((2 * (1 - τ)) ^ 2 / ((|(m - k : ℝ)| + 1) * h) ^ 2)
          ≤ ENNReal.ofReal ((2 * (1 - τ)) ^ 2 / (t - s) ^ 2) :=
            ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) hts_pos hden_le)
        _ = ENNReal.ofReal ((2 * (1 - τ)) ^ 2) / ENNReal.ofReal ((t - s) ^ 2) :=
            ENNReal.ofReal_div_of_pos hts_pos
        _ ≤ ‖u₀ t - u₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) :=
            ENNReal.div_le_div_right hunorm _
    have hker := kernel_pure_cells_lintegral_ge ha hδ₀ hN hh hτ hu₀_meas hu_ae
      (indexSetP1_subset _ _ _ _ _ (Finset.mem_sdiff.mp hk).1)
      (indexSetP2_subset _ _ _ _ _ (Finset.mem_sdiff.mp hm).1)
      (fun j hj ↦ gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hh_pos hj)
      (Finset.mem_sdiff.mp hk).1 (Finset.mem_sdiff.mp hm).1
    have hsub_dom :
        (∫⁻ t in B₀, ∫⁻ s in A₀, Φ t s) ≤
          ∫⁻ t in gridOpenCell t₁ h m, ∫⁻ s in gridOpenCell t₁ h k, Φ t s :=
      (lintegral_mono_set (sep_subset _ _)).trans
        (lintegral_mono fun _ ↦ lintegral_mono_set (sep_subset _ _))
    let c_fac : ℝ := (2 * (1 - τ)) ^ 2 / ((|(m - k : ℝ)| + 1) * h) ^ 2
    have hc_fac_nn : 0 ≤ c_fac := by positivity
    calc ENNReal.ofReal ((4 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β)) /
            (|(m - k : ℝ)| + 1) ^ 2)
        = ENNReal.ofReal c_fac * ENNReal.ofReal ((kernelMean a - 6 * τ * β) * h ^ 2) := by
          rw [← ENNReal.ofReal_mul hc_fac_nn]
          congr 1; dsimp [c_fac]; field_simp [hh_pos.ne']; ring
      _ ≤ ENNReal.ofReal c_fac *
            ∫⁻ t in B₀, ∫⁻ s in A₀, ENNReal.ofReal (a (s / δ₀) (t / δ₀)) :=
          mul_le_mul' le_rfl hker
      _ = ∫⁻ t in B₀, ∫⁻ s in A₀, ENNReal.ofReal c_fac * ENNReal.ofReal (a (s / δ₀) (t / δ₀)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun t ↦ ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ t in B₀, ∫⁻ s in A₀, Φ t s :=
          setLIntegral_mono' hB₀_meas fun t ht ↦
            setLIntegral_mono' hA₀_meas fun s hs ↦ hdist_le s hs t ht
      _ ≤ ∫⁻ t in gridOpenCell t₁ h m, ∫⁻ s in gridOpenCell t₁ h k, Φ t s := hsub_dom
  have hlog_pos : 0 < |Real.log ε₀| :=
    abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε₀ hε₁.ne)
  have hc0 : 0 ≤ 4 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β) := by positivity
  have hsum_cast :
      ENNReal.ofReal ((4 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β)) *
          ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂, 1 / (|(m - k : ℝ)| + 1) ^ 2) ≤
        ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂,
          ∫⁻ t in gridOpenCell t₁ h m, ∫⁻ s in gridOpenCell t₁ h k, Φ t s := by
    simp only [Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg hc0 (by positivity))]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg hc0 (by positivity))]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [mul_one_div]
    exact hcell_pair k hk m hm
  have htot_enn :
      ENNReal.ofReal ((8 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β)) *
          ((1 / |Real.log ε₀|) *
            ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂, 1 / (|(m - k : ℝ)| + 1) ^ 2)) ≤
        (ENNReal.ofReal |Real.log ε₀|)⁻¹ * ∫⁻ t in J, ∫⁻ s in J, Φ t s := by
    calc ENNReal.ofReal ((8 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β)) *
            ((1 / |Real.log ε₀|) *
              ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂, 1 / (|(m - k : ℝ)| + 1) ^ 2))
        = (ENNReal.ofReal |Real.log ε₀|)⁻¹ *
            (2 * ENNReal.ofReal ((4 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β)) *
              ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂, 1 / (|(m - k : ℝ)| + 1) ^ 2)) := by
          rw [← ENNReal.ofReal_inv_of_pos hlog_pos,
            ← ENNReal.ofReal_ofNat (n := 2),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hlog_pos.le)]
          congr 1; ring
      _ ≤ (ENNReal.ofReal |Real.log ε₀|)⁻¹ *
            (2 * ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂,
              ∫⁻ t in gridOpenCell t₁ h m, ∫⁻ s in gridOpenCell t₁ h k, Φ t s) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hsum_cast)
      _ ≤ (ENNReal.ofReal |Real.log ε₀|)⁻¹ * ∫⁻ t in J, ∫⁻ s in J, Φ t s :=
          mul_le_mul' le_rfl (hcross.trans hJ_split)
  have hcoe_eq :
      (((8 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β)) *
          ((1 / |Real.log ε₀|) *
            ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂, 1 / (|(m - k : ℝ)| + 1) ^ 2) : ℝ) : EReal) =
        ((ENNReal.ofReal ((8 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β)) *
          ((1 / |Real.log ε₀|) *
            ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂, 1 / (|(m - k : ℝ)| + 1) ^ 2)) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  rw [hcoe_eq]
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr htot_enn).trans hE_ge

/-- **Step 2 medium-scale periodic-averaging lower bound (`\eqref{second-lb}`)**: around an
isolated jump point `t₁` with `0 < θ'' < effScaleExponent λ₀` and small-scale intervals
`(l₁ n, r₁ n)` of length `≤ 2 (ε n) ^ θ'` (`θ'' < θ'`), the complementary energy on
`(t₁ - ρ, t₁ + ρ) \ (l₁ n, r₁ n)` satisfies
`8 θ'' (1 - τ)² (ā - 6 τ β_a) ≤ liminf F_{ε_n}(u_n, (t₁ - ρ, t₁ + ρ) \ (l₁ n, r₁ n))`. -/
theorem step2_periodic_averaging_lower_bound {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    {ε l₁ r₁ : ℕ → ℝ} {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ} {α β lam₀ t₁ ρ s C τ θ' θ'' : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hE : ∀ n, criticalEnergyOn W a (δ (ε n)) (ε n) (t₁ - ρ) (t₁ + ρ) (u n) ≤ (C : EReal))
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hθ''₀ : 0 < θ'') (hθ'' : θ'' < effScaleExponent lam₀)
    (hθ : θ'' < θ')
    (hlen : ∀ᶠ n in atTop, r₁ n - l₁ n ≤ 2 * (ε n) ^ θ') :
    ((8 * θ'' * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β) : ℝ) : EReal) ≤
      liminf (fun n ↦ criticalEnergyOnSet W a (δ (ε n)) (ε n)
        (Ioo (t₁ - ρ) (t₁ + ρ) \ Ioo (l₁ n) (r₁ n)) (u n)) atTop := by
  classical
  by_cases hmean_le : kernelMean a - 6 * τ * β ≤ 0
  · have hnonpos : 8 * θ'' * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hmean_le
    exact (EReal.coe_le_coe_iff.mpr hnonpos).trans
      (le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ criticalEnergyOnSet_nonneg _ _ _ _ _ _))
  · push Not at hmean_le
    have hθ''_lam : θ'' < lam₀ :=
      lt_of_lt_of_le hθ'' (by rw [effScaleExponent_def]; exact min_le_left _ _)
    have hθ''_one : θ'' < 1 := lt_of_lt_of_le hθ'' (effScaleExponent_le_one lam₀)
    let h'' : ℕ → ℝ := fun n ↦ periodicMesh (δ (ε n)) (ε n) θ''
    have hh''_gt := tendsto_periodicMesh_nhdsGT_zero hε hδ hθ''₀ hθ''_lam
    have hh''_pos : ∀ᶠ n in atTop, 0 < h'' n := hh''_gt.eventually eventually_mem_nhdsWithin
    have hlog'' := tendsto_log_periodicMesh_div_log hε hδ hθ''_lam
    have hcnt := tendsto_periodicMeshCount_atTop hε hδ hθ''_lam
    have hδ_pos : ∀ᶠ n in atTop, 0 < δ (ε n) := (hδ.tendsto_pos.comp hε) self_mem_nhdsWithin
    have hK_sub : ∀ᶠ n in atTop, ∀ k ∈ centeredGridIdx ρ (h'' n),
        gridOpenCell t₁ (h'' n) k ⊆ Ioo (t₁ - ρ) (t₁ + ρ) := by
      filter_upwards [hh''_pos] with n hhn k hk
      exact gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hhn hk
    have hpart := discretization_partition_eventually (a := a)
      (δ := fun n ↦ δ (ε n)) (x₀ := fun _ ↦ t₁)
      (K := fun n ↦ centeredGridIdx ρ (h'' n)) (u := u)
      (l := t₁ - ρ) (r := t₁ + ρ) (C := C) hW hε hh''_pos hlog'' hθ''_one hK_sub
      (Eventually.of_forall fun n ↦ (hu_meas n).aemeasurable)
      (Eventually.of_forall hE) τ hτ
    have hbad_le := discretization_bad_card_le_eventually (a := a)
      (δ := fun n ↦ δ (ε n)) (x₀ := fun _ ↦ t₁)
      (K := fun n ↦ centeredGridIdx ρ (h'' n)) (u := u)
      (l := t₁ - ρ) (r := t₁ + ρ) (C := C) hW ha hε hh''_pos hlog'' hθ''_one hK_sub
      (Eventually.of_forall fun n ↦ (hu_meas n).aemeasurable)
      (Eventually.of_forall hE) τ hτ
    let S_hit : ℕ → Finset ℤ := fun n ↦
      (centeredGridIdx ρ (h'' n)).filter fun k ↦
        ¬ Disjoint (gridOpenCell t₁ (h'' n) k) (Ioo (l₁ n) (r₁ n))
    let P₀ : ℕ → Finset ℤ := fun n ↦
      indexSetP3 τ t₁ (h'' n) (u n) (centeredGridIdx ρ (h'' n)) ∪ S_hit n
    let N'' : ℕ := 3 * ⌊C / ((1 - θ'') * α)⌋₊ + 2
    have hN''_ge : 1 ≤ N'' := by dsimp [N'']; omega
    have hP₀_card : ∀ᶠ n in atTop, (P₀ n).card ≤ N'' := by
      have hsmall := eventually_two_mul_rpow_lt_periodicMesh hε hδ hθ''_lam hθ
      filter_upwards [hh''_pos, hbad_le, hlen, hsmall] with n hhn hbn hlenn hsmn
      have hhit_le : (S_hit n).card ≤ 2 :=
        card_filter_not_disjoint_gridOpenCell_le_two hhn (hlenn.trans_lt hsmn)
      have hP3_le : (indexSetP3 τ t₁ (h'' n) (u n) (centeredGridIdx ρ (h'' n))).card ≤
          3 * ⌊C / ((1 - θ'') * α)⌋₊ :=
        (Finset.card_le_card Finset.subset_union_right).trans hbn
      calc (P₀ n).card
          ≤ (indexSetP3 τ t₁ (h'' n) (u n) (centeredGridIdx ρ (h'' n))).card + (S_hit n).card :=
            Finset.card_union_le _ _
        _ ≤ 3 * ⌊C / ((1 - θ'') * α)⌋₊ + 2 := Nat.add_le_add hP3_le hhit_le
    have hinter := harmonic_sum_interaction_bound hρ hu_meas hu_ae hs hu_left hu_right
      hε hh''_gt hlog'' hτ hN''_ge
      (Eventually.of_forall fun _ ↦ Finset.subset_union_left)
      hP₀_card hpart
    let c_pref : ℝ := 8 * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β)
    have h1τ_pos : 0 < 1 - τ := by linarith [hτ.2]
    have hc_pos : 0 < c_pref := mul_pos (by positivity) hmean_le
    refine ereal_le_liminf_of_forall_lt fun η hη ↦ ?_
    have hη_div : η / c_pref < θ'' := by
      rw [div_lt_iff₀ hc_pos]
      dsimp [c_pref]; linarith
    filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hδ_pos,
      hcnt.eventually (eventually_ge_atTop 1),
      hinter (η / c_pref) hη_div] with n hi hδi hNi hsum_ge
    have hdisj_sub : ∀ k ∈ centeredGridIdx ρ (h'' n) \ P₀ n,
        Disjoint (gridOpenCell t₁ (h'' n) k) (Ioo (l₁ n) (r₁ n)) := by
      intro k hk
      obtain ⟨hkK, hk_not_P0⟩ := Finset.mem_sdiff.mp hk
      by_contra hnot
      exact hk_not_P0 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkK, hnot⟩))
    have hcell_sum := criticalEnergyOnSet_sdiff_ge_pure_cell_sum (W := W) (a := a)
      (δ₀ := δ (ε n)) (ε₀ := ε n) (l₁ := l₁ n) (r₁ := r₁ n) (P₀ := P₀ n)
      (N := periodicMeshCount (δ (ε n)) (ε n) θ'')
      ha hρ hi.1 hi.2 hδi hNi (periodicMesh_def (δ (ε n)) (ε n) θ'') hτ hmean_le.le
      (hu_meas n).aemeasurable hdisj_sub
    have hη_le : η ≤ c_pref *
        ((1 / |Real.log (ε n)|) *
          ∑ k ∈ indexSetP1 τ t₁ (h'' n) (u n) (centeredGridIdx ρ (h'' n)) \ P₀ n,
            ∑ m ∈ indexSetP2 τ t₁ (h'' n) (u n) (centeredGridIdx ρ (h'' n)) \ P₀ n,
              1 / (|(m - k : ℝ)| + 1) ^ 2) := by
      calc η = c_pref * (η / c_pref) := by field_simp [hc_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge hc_pos.le
    exact (EReal.coe_le_coe_iff.mpr hη_le).trans hcell_sum

end Step2PeriodicAveraging

/-! ### Single-jump local liminf and main `Γ`-liminf theorems -/

section MainLiminf

/-- **Single-jump local `liminf` bound (`\eqref{local liminf}`)**: around an isolated jump point
`t₁` of `u₀`,
`effectiveSurfaceDensity a (effScaleExponent λ₀) ≤ liminf F_{ε_n}(u_n, (t₁ - ρ, t₁ + ρ))`. -/
theorem local_jump_liminf {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {ε : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ} {α β lam₀ t₁ ρ s C : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hE : ∀ n, criticalEnergyOn W a (δ (ε n)) (ε n) (t₁ - ρ) (t₁ + ρ) (u n) ≤ (C : EReal)) :
    ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal) ≤
      liminf (fun n ↦ criticalEnergyOn W a (δ (ε n)) (ε n) (t₁ - ρ) (t₁ + ρ) (u n)) atTop := by
  let lam := effScaleExponent lam₀
  have hlam_mem : lam ∈ Icc (0 : ℝ) 1 := effScaleExponent_mem_Icc hδ.nonneg
  refine ereal_le_of_forall_lt fun η hη ↦ ?_
  rcases eq_or_lt_of_le hlam_mem.1 with hlam0 | hlam_pos
  · have hdens0 : effectiveSurfaceDensity a lam = 8 * kernelDiagMin a := by
      rw [effectiveSurfaceDensity_def, ← hlam0]; ring
    have hamin_pos : 0 < kernelDiagMin a := ha.kernelDiagMin_pos
    have hdiff_pos : 0 < 8 * kernelDiagMin a - η := by linarith [hdens0 ▸ hη]
    let δ_err := (8 * kernelDiagMin a - η) / (24 * kernelDiagMin a)
    have hδ_pos : 0 < δ_err := div_pos hdiff_pos (by positivity)
    let τ : ℝ := min (1 / 16) δ_err
    let θ' : ℝ := min (1 / 2) δ_err
    have hτ_mem : τ ∈ Ioo (0 : ℝ) (1 / 8) :=
      ⟨lt_min (by norm_num) hδ_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
    have hθ'_gt : lam < θ' := by
      rw [← hlam0]; exact lt_min (by norm_num) hδ_pos
    obtain ⟨l₁, r₁, hsub, _, hstep1⟩ :=
      step1_small_scale_lower_bound hW ha hε hδ hρ hu_meas hu_ae hs hu_left hu_right
        hE hτ_mem hθ'_gt
    have hmono :
        liminf (fun n ↦ criticalEnergyOn W a (δ (ε n)) (ε n) (l₁ n) (r₁ n) (u n)) atTop ≤
          liminf (fun n ↦ criticalEnergyOn W a (δ (ε n)) (ε n) (t₁ - ρ) (t₁ + ρ) (u n)) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        (by isBoundedDefault) (by isBoundedDefault)
      rcases le_or_gt (r₁ n) (l₁ n) with hle | hlt
      · rw [criticalEnergyOn_def, slobodeckijTransitionEnergyWeighted_def, Ioo_eq_empty_of_le hle]
        simp only [Measure.restrict_empty, lintegral_zero_measure, mul_zero, add_zero,
          EReal.coe_ennreal_zero]
        exact criticalEnergyOn_nonneg _ _ _ _ _ _ _
      · have hsub' := (Ioo_subset_Ioo_iff hlt).mp (hsub n)
        exact criticalEnergyOn_mono_interval _ _ _ _ hsub'.1 hsub'.2 _
    have hη_le : η ≤ 8 * (1 - τ) ^ 2 * (1 - θ') * kernelDiagMin a := by
      have hτ_le : τ ≤ δ_err := min_le_right _ _
      have hθ'_le : θ' ≤ δ_err := min_le_right _ _
      have hτ1 : 1 - 2 * τ ≤ (1 - τ) ^ 2 := by nlinarith [hτ_mem.1]
      have h1θ' : 0 ≤ 1 - θ' := by linarith [min_le_left (1 / 2 : ℝ) δ_err]
      have hprod : 1 - (2 * τ + θ') ≤ (1 - τ) ^ 2 * (1 - θ') := by nlinarith [hτ_mem.1]
      have h3δ : 3 * δ_err * (8 * kernelDiagMin a) = 8 * kernelDiagMin a - η := by
        dsimp [δ_err]; field_simp [hamin_pos.ne']; ring
      nlinarith [hprod, hamin_pos]
    exact (EReal.coe_le_coe_iff.mpr hη_le).trans (hstep1.trans hmono)
  · let g : ℝ × ℝ × ℝ → ℝ := fun p ↦
      8 * (1 - p.1) ^ 2 *
        ((1 - p.2.1) * kernelDiagMin a + p.2.2 * (kernelMean a - 6 * p.1 * β))
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hg_val : g (0, lam, lam) = effectiveSurfaceDensity a lam := by
      dsimp [g]; rw [effectiveSurfaceDensity_def]; ring
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
      (effectiveSurfaceDensity a lam - η) (sub_pos.mpr hη)
    let τ : ℝ := min (1 / 16) (r / 2)
    let θ' : ℝ := lam + min (1 / 2) (r / 2)
    let θ'' : ℝ := lam - min (lam / 2) (r / 2)
    have hτ_mem : τ ∈ Ioo (0 : ℝ) (1 / 8) :=
      ⟨lt_min (by norm_num) (half_pos hr_pos), (min_le_left _ _).trans_lt (by norm_num)⟩
    have hθ'_gt : lam < θ' := by
      dsimp [θ']; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hr_pos)]
    have hθ''₀ : 0 < θ'' := by
      dsimp [θ'']; linarith [min_le_left (lam / 2) (r / 2)]
    have hθ''_lt : θ'' < lam := by
      dsimp [θ'']; linarith [lt_min (half_pos hlam_pos) (half_pos hr_pos)]
    have hdist : dist (τ, θ', θ'') (0, lam, lam) < r := by
      rw [Prod.dist_eq, Prod.dist_eq]
      have h1 : dist τ 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ_mem.1]
        exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
      have h2 : dist θ' lam < r := by
        dsimp [θ']
        rw [Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (lt_min (by norm_num) (half_pos hr_pos))]
        exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
      have h3 : dist θ'' lam < r := by
        dsimp [θ'']
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (lt_min (half_pos hlam_pos) (half_pos hr_pos))]
        exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
      exact max_lt h1 (max_lt h2 h3)
    have hg_gt : η < g (τ, θ', θ'') := by
      have hd := hr_ball hdist
      rw [Real.dist_eq, hg_val, abs_lt] at hd
      linarith
    obtain ⟨l₁, r₁, hsub, hlen, hstep1⟩ :=
      step1_small_scale_lower_bound hW ha hε hδ hρ hu_meas hu_ae hs hu_left hu_right
        hE hτ_mem hθ'_gt
    have hstep2 := step2_periodic_averaging_lower_bound (l₁ := l₁) (r₁ := r₁)
      hW ha hε hδ hρ hu_meas hu_ae hs hu_left hu_right hE hτ_mem hθ''₀ hθ''_lt
      (hθ''_lt.trans hθ'_gt) (hlen.mono fun _ h ↦ h.2)
    have hsum_step :
        ((g (τ, θ', θ'') : ℝ) : EReal) ≤
          liminf (fun n ↦ criticalEnergyOnSet W a (δ (ε n)) (ε n) (Ioo (l₁ n) (r₁ n)) (u n))
              atTop +
            liminf (fun n ↦ criticalEnergyOnSet W a (δ (ε n)) (ε n)
              (Ioo (t₁ - ρ) (t₁ + ρ) \ Ioo (l₁ n) (r₁ n)) (u n)) atTop := by
      have heq_g : g (τ, θ', θ'') =
          8 * (1 - τ) ^ 2 * (1 - θ') * kernelDiagMin a +
            8 * θ'' * (1 - τ) ^ 2 * (kernelMean a - 6 * τ * β) := by
        dsimp [g]; ring
      rw [heq_g, EReal.coe_add]
      simp_rw [criticalEnergyOnSet_Ioo]
      exact add_le_add hstep1 hstep2
    have hadd_lim :
        liminf (fun n ↦ criticalEnergyOnSet W a (δ (ε n)) (ε n) (Ioo (l₁ n) (r₁ n)) (u n))
            atTop +
            liminf (fun n ↦ criticalEnergyOnSet W a (δ (ε n)) (ε n)
              (Ioo (t₁ - ρ) (t₁ + ρ) \ Ioo (l₁ n) (r₁ n)) (u n)) atTop ≤
          liminf (fun n ↦ criticalEnergyOn W a (δ (ε n)) (ε n) (t₁ - ρ) (t₁ + ρ) (u n))
            atTop := by
      refine EReal.le_liminf_add.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        (by isBoundedDefault) (by isBoundedDefault))
      exact criticalEnergyOn_add_sdiff_le W a (δ (ε n)) (ε n) (t₁ - ρ) (t₁ + ρ)
        measurableSet_Ioo (hsub n) (u n)
    exact (EReal.coe_le_coe_iff.mpr hg_gt.le).trans (hsum_step.trans hadd_lim)

private lemma exists_strictMono_comp_tendsto_atTop {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ StrictMono (ψ ∘ σ) := by
  have hex (k : ℕ) : ∃ m : ℕ, k < m ∧ ψ k < ψ m := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((eventually_gt_atTop k).and (hψ (eventually_gt_atTop (ψ k))))
    exact ⟨N, hN N le_rfl⟩
  let step : ℕ → ℕ := fun k ↦ (hex k).choose
  let σ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ step prev)
  have hσ_step (n : ℕ) : σ n < σ (n + 1) ∧ ψ (σ n) < ψ (σ (n + 1)) :=
    (hex (σ n)).choose_spec
  refine ⟨σ, strictMono_nat_of_lt_succ fun n ↦ (hσ_step n).1,
    strictMono_nat_of_lt_succ fun n ↦ (hσ_step n).2⟩

private lemma finset_sum_liminf_le {ι : Type*} (S : Finset ι) (f : ι → ℕ → EReal) :
    ∑ i ∈ S, liminf (f i) atTop ≤ liminf (fun n ↦ ∑ i ∈ S, f i n) atTop := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    calc liminf (f a) atTop + ∑ i ∈ s, liminf (f i) atTop
        ≤ liminf (f a) atTop + liminf (fun n ↦ ∑ i ∈ s, f i n) atTop :=
          add_le_add le_rfl ih
      _ ≤ liminf (fun n ↦ f a n + ∑ i ∈ s, f i n) atTop := EReal.le_liminf_add
      _ = liminf (fun n ↦ ∑ i ∈ Finset.cons a s ha, f i n) atTop := by
          simp only [Finset.sum_cons]

/-- **Sequential `Γ`-liminf inequality (`Theorem \ref{sub-main}(i)`)**: for every sequence
`ε_n → 0⁺` and `u_n → u₀` in `L²(0, 1)`, `F(u₀) ≤ liminf_{n → ∞} F_{ε_n}(u_n)`. -/
theorem gamma_liminf_seq {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {ε : ℕ → ℝ}
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    {u₀ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    {α β lam₀ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hδ : IsCriticalOscillationScale δ lam₀)
    (hu : Tendsto u atTop (𝓝 u₀)) :
    sharpInterfaceLimit a (effScaleExponent lam₀) u₀ ≤
      liminf (fun n ↦ criticalEnergy W a (δ (ε n)) (ε n) (u n)) atTop := by
  classical
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hL_nn : (0 : EReal) ≤ liminf (fun n ↦ criticalEnergy W a (δ (ε n)) (ε n) (u n)) atTop :=
    le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ criticalEnergy_nonneg _ _ _ _ _)
  generalize hL : liminf (fun n ↦ criticalEnergy W a (δ (ε n)) (ε n) (u n)) atTop = L at hL_nn ⊢
  induction L using EReal.rec with
  | bot => exact absurd hL_nn (not_le.mpr (EReal.bot_lt_coe 0))
  | top => exact le_top
  | coe r =>
    have hr_nn : 0 ≤ r := EReal.coe_le_coe_iff.mp hL_nn
    obtain ⟨ψ, hψ_lim, hψ_top⟩ :=
      exists_seq_tendsto_liminf (f := atTop)
        (u := fun n ↦ criticalEnergy W a (δ (ε n)) (ε n) (u n))
    rw [hL] at hψ_lim
    obtain ⟨σ, hσ_mono, hφ₁_mono⟩ := exists_strictMono_comp_tendsto_atTop hψ_top
    let φ₁ : ℕ → ℕ := ψ ∘ σ
    have hφ₁_lim :
        Tendsto (fun k ↦ criticalEnergy W a (δ (ε (φ₁ k))) (ε (φ₁ k)) (u (φ₁ k)))
          atTop (𝓝 (r : EReal)) :=
      hψ_lim.comp hσ_mono.tendsto_atTop
    have hlt_r1 : (r : EReal) < ((r + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hφ₁_lim (Iio_mem_nhds hlt_r1))
    let φ₀ : ℕ → ℕ := fun k ↦ φ₁ (k + N₀)
    have hφ₀_mono : StrictMono φ₀ := hφ₁_mono.comp (fun _ _ hab ↦ Nat.add_lt_add_right hab N₀)
    have hφ₀_bdd : ∀ k, criticalEnergy W a (δ (ε (φ₀ k))) (ε (φ₀ k)) (u (φ₀ k)) ≤
        ((r + 1 : ℝ) : EReal) := fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le
    have hφ₀_lim :
        Tendsto (fun k ↦ criticalEnergy W a (δ (ε (φ₀ k))) (ε (φ₀ k)) (u (φ₀ k)))
          atTop (𝓝 (r : EReal)) :=
      hφ₁_lim.comp (tendsto_add_atTop_nat N₀)
    obtain ⟨v, ξ, hξ_mono, hv_bv, hv_lp, hv_ae⟩ :=
      compactness (δ := fun k ↦ δ (ε (φ₀ k))) (ε := ε ∘ φ₀) (u := u ∘ φ₀)
        hW ha (hε.comp hφ₀_mono.tendsto_atTop) hφ₀_bdd
    let φ : ℕ → ℕ := φ₀ ∘ ξ
    have hφ_mono : StrictMono φ := hφ₀_mono.comp hξ_mono
    have hu_sub_lp : Tendsto (u ∘ φ) atTop (𝓝 u₀) := hu.comp hφ_mono.tendsto_atTop
    have hu₀_eq_v : u₀ = v := tendsto_nhds_unique hu_sub_lp hv_lp
    have hu₀_bv : MeasureTheory.MemBinaryBV 0 1 (u₀ : ℝ → ℝ) := hu₀_eq_v ▸ hv_bv
    have hu₀_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        Tendsto (fun k ↦ u (φ k) t) atTop (𝓝 (u₀ t)) :=
      hu₀_eq_v ▸ hv_ae
    have hφ_lim :
        Tendsto (fun k ↦ criticalEnergy W a (δ (ε (φ k))) (ε (φ k)) (u (φ k)))
          atTop (𝓝 (r : EReal)) :=
      hφ₀_lim.comp hξ_mono.tendsto_atTop
    rw [sharpInterfaceLimit_of_mem hu₀_bv]
    let S := MeasureTheory.binaryJumpSet 0 1 (u₀ : ℝ → ℝ)
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · simp only [S] at hS_empty
      rw [hS_empty, Finset.card_empty, Nat.cast_zero, mul_zero, EReal.coe_zero]
      exact EReal.coe_le_coe_iff.mpr hr_nn
    · let m : ℕ := S.card
      have hm_pos : 0 < m := Finset.card_pos.mpr hS_ne
      have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
      let e : Fin m ≃o S := S.orderIsoOfFin rfl
      let t_jump : Fin m → ℝ := fun j ↦ (e j).1
      have ht_mem : ∀ j : Fin m, t_jump j ∈ Ioo (0 : ℝ) 1 := fun j ↦
        MeasureTheory.binaryJumpSet_subset_Ioo 0 1 (u₀ : ℝ → ℝ) (e j).2
      let gap : Fin m → ℝ := fun j ↦
        if h : ∃ i : Fin m, i ≠ j then
          (Finset.univ.filter (· ≠ j)).inf'
            (Finset.filter_nonempty_iff.mpr (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_univ i, hi⟩))
            fun i ↦ |t_jump i - t_jump j| / 2
        else 1
      have hgap_pos : ∀ j : Fin m, 0 < gap j := by
        intro j
        dsimp only [gap]
        split_ifs with h
        · rw [Finset.lt_inf'_iff]
          intro i hi
          have hij : i ≠ j := (Finset.mem_filter.mp hi).2
          have ht_ne : t_jump i ≠ t_jump j := fun heq ↦
            hij (e.injective (Subtype.ext heq))
          exact half_pos (abs_pos.mpr (sub_ne_zero.mpr ht_ne))
        · exact zero_lt_one
      let ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin m ↦
        min (t_jump j / 2) (min ((1 - t_jump j) / 2) (gap j))
      have hρ_pos : 0 < ρ := by
        rw [Finset.lt_inf'_iff]
        intro j _
        exact lt_min (half_pos (ht_mem j).1)
          (lt_min (half_pos (sub_pos.mpr (ht_mem j).2)) (hgap_pos j))
      have hρ_le_left : ∀ j : Fin m, ρ ≤ t_jump j / 2 := fun j ↦
        (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_left _ _)
      have hρ_le_right : ∀ j : Fin m, ρ ≤ (1 - t_jump j) / 2 := fun j ↦
        (Finset.inf'_le _ (Finset.mem_univ j)).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hρ_le_gap : ∀ j : Fin m, ρ ≤ gap j := fun j ↦
        (Finset.inf'_le _ (Finset.mem_univ j)).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hsub_01 : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          Ioo (t_jump j - ρ) (t_jump j + ρ) ⊆ Ioo (0 : ℝ) 1 := by
        intro j _
        exact Ioo_subset_Ioo (by linarith [hρ_le_left j, (ht_mem j).1])
          (by linarith [hρ_le_right j, (ht_mem j).2])
      have hdisj_jump : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
          fun j ↦ Ioo (t_jump j - ρ) (t_jump j + ρ) := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        have hgap_ij : 2 * ρ ≤ |t_jump i - t_jump j| := by
          have hg := hρ_le_gap j
          dsimp only [gap] at hg
          rw [dite_eq_left ⟨i, hij⟩] at hg
          have hle := hg.trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩))
          linarith
        have habs_lt : |t_jump i - t_jump j| < 2 * ρ := by
          rw [abs_lt]
          constructor <;> linarith [hxi.1, hxi.2, hxj.1, hxj.2]
        linarith
      have hlocal_j : ∀ j : Fin m,
          ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal) ≤
            liminf (fun k ↦ criticalEnergyOn W a (δ (ε (φ k))) (ε (φ k))
              (t_jump j - ρ) (t_jump j + ρ) (u (φ k))) atTop := by
        intro j
        have hiso : ∀ t ∈ S, t ∈ Ioo (t_jump j - ρ) (t_jump j + ρ) → t = t_jump j := by
          intro t htS htI
          obtain ⟨i, hi_eq⟩ := e.surjective ⟨t, htS⟩
          have ht_eq : t = t_jump i := congrArg Subtype.val hi_eq.symm
          by_cases hij : i = j
          · rw [ht_eq, hij]
          · exfalso
            have hgap_ij : 2 * ρ ≤ |t_jump i - t_jump j| := by
              have hg := hρ_le_gap j
              dsimp only [gap] at hg
              rw [dite_eq_left ⟨i, hij⟩] at hg
              have hle := hg.trans
                (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩))
              linarith
            rw [ht_eq] at htI
            have habs_lt : |t_jump i - t_jump j| < 2 * ρ :=
              abs_lt.mpr ⟨by linarith [htI.1], by linarith [htI.2]⟩
            linarith
        obtain ⟨sj, hsj, hstep_L, hstep_R⟩ :=
          MeasureTheory.exists_binaryStepRep_jump_local zero_lt_one hu₀_bv (e j).2 hρ_pos
            (by linarith [hρ_le_left j, (ht_mem j).1])
            (by linarith [hρ_le_right j, (ht_mem j).2]) hiso
        have hstep_ae := MeasureTheory.binaryStepRep_ae_eq_self zero_lt_one hu₀_bv
        have hu₀_L :
            (u₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (t_jump j - ρ) (t_jump j))] fun _ ↦ sj := by
          have hsubL : Ioo (t_jump j - ρ) (t_jump j) ⊆ Ioo (0 : ℝ) 1 :=
            Ioo_subset_Ioo (by linarith [hρ_le_left j, (ht_mem j).1]) (ht_mem j).2.le
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
            (ae_restrict_of_ae_restrict_of_subset hsubL hstep_ae)] with t ht htI
          exact (ht htI).symm.trans (hstep_L t htI)
        have hu₀_R :
            (u₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (t_jump j) (t_jump j + ρ))] fun _ ↦ -sj := by
          have hsubR : Ioo (t_jump j) (t_jump j + ρ) ⊆ Ioo (0 : ℝ) 1 :=
            Ioo_subset_Ioo (ht_mem j).1.le (by linarith [hρ_le_right j, (ht_mem j).2])
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
            (ae_restrict_of_ae_restrict_of_subset hsubR hstep_ae)] with t ht htI
          exact (ht htI).symm.trans (hstep_R t ⟨htI.1.le, htI.2⟩)
        refine local_jump_liminf (C := r + 1) hW ha (hε.comp hφ_mono.tendsto_atTop) hδ hρ_pos
          (fun k ↦ (Lp.aestronglyMeasurable (u (φ k))).mono_measure
            (Measure.restrict_mono (hsub_01 j (Finset.mem_univ j)) le_rfl))
          (ae_restrict_of_ae_restrict_of_subset (hsub_01 j (Finset.mem_univ j)) hu₀_ae)
          hsj hu₀_L hu₀_R (fun k ↦ ?_)
        have hk_bdd := hφ₀_bdd (ξ k)
        rw [criticalEnergy_def, criticalEnergyFun_def] at hk_bdd
        exact (criticalEnergyOn_mono_interval W a (δ (ε (φ k))) (ε (φ k))
          (by linarith [hρ_le_left j, (ht_mem j).1])
          (by linarith [hρ_le_right j, (ht_mem j).2]) (u (φ k))).trans hk_bdd
      have hsum_local :
          ((effectiveSurfaceDensity a (effScaleExponent lam₀) * (m : ℝ) : ℝ) : EReal) =
            ∑ _j ∈ (Finset.univ : Finset (Fin m)),
              ((effectiveSurfaceDensity a (effScaleExponent lam₀) : ℝ) : EReal) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        induction m with
        | zero => simp
        | succ d ih =>
          rw [succ_nsmul, ← ih]
          have hr : effectiveSurfaceDensity a (effScaleExponent lam₀) * ((d + 1 : ℕ) : ℝ) =
              effectiveSurfaceDensity a (effScaleExponent lam₀) * (d : ℝ) +
                effectiveSurfaceDensity a (effScaleExponent lam₀) := by push_cast; ring
          rw [hr, EReal.coe_add]
      have hsum_le :
          liminf (fun k ↦ ∑ j ∈ (Finset.univ : Finset (Fin m)),
              criticalEnergyOn W a (δ (ε (φ k))) (ε (φ k))
                (t_jump j - ρ) (t_jump j + ρ) (u (φ k))) atTop ≤
            (r : EReal) := by
        rw [← hφ_lim.liminf_eq]
        refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
          (by isBoundedDefault) (by isBoundedDefault)
        rw [criticalEnergy_def, criticalEnergyFun_def]
        exact sum_criticalEnergyOn_le_criticalEnergyOn Finset.univ
          (fun j ↦ t_jump j - ρ) (fun j ↦ t_jump j + ρ)
          W a (δ (ε (φ k))) (ε (φ k)) 0 1 hsub_01 hdisj_jump (u (φ k))
      rw [hsum_local]
      exact (Finset.sum_le_sum fun j _ ↦ hlocal_j j).trans
        ((finset_sum_liminf_le Finset.univ _).trans hsum_le)

/-- **Filter-indexed `Γ`-liminf inequality (`Theorem \ref{sub-main}(i)`)**: as `ε → 0⁺`,
`sharpInterfaceLimit a (effScaleExponent λ₀)` is a `Γ`-liminf of `criticalEnergy W a (δ ε) ε`
on `Lp ℝ 2 (volume.restrict (Ioo 0 1))`. -/
theorem gamma_liminf_filter {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {α β lam₀ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hδ : IsCriticalOscillationScale δ lam₀) :
    TauCeti.HasGammaLiminf (𝓝[>] (0 : ℝ))
      (fun ε ↦ criticalEnergy W a (δ ε) ε)
      (sharpInterfaceLimit a (effScaleExponent lam₀)) := by
  rw [TauCeti.hasGammaLiminf_iff]
  intro u₀ u hu
  obtain ⟨ε, hlim, hε⟩ :=
    exists_seq_tendsto_liminf (f := 𝓝[>] (0 : ℝ))
      (u := fun ε ↦ criticalEnergy W a (δ ε) ε (u ε))
  have hseq := gamma_liminf_seq hW ha hε hδ (hu.comp hε)
  rwa [← hlim.liminf_eq]

end MainLiminf

end Papers.arxiv_2606_08134

end
