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

public import Papers.arxiv_2601_13291.EigenvalueSignGeneral

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# General-Period Unshifted Representation and Eigenvalue Non-Existence Bridges

Formalizes the reverse (unshift) half of the general-`T` (`T > 0`) shifted-eigenfunction ↔
Green's-kernel bridge for Cabada–Cambeses-Franco (`arXiv:2601.13291v1`) under standard Lean
axioms:

* **Non-existence in the positivity region**: `not_isDirichletEigenShift_of_greensKernel_pos`
  showing that if `H > 0` on `[-T, T] × [-T, T]`, then `M` is not a shifted Dirichlet eigenvalue
  at `s₀ ∈ [0, T]`.
* **Comparison bound**: `not_greensKernel_pos_of_gt_nonneg_shift_eigen` showing that for `M < M₁`,
  no Green's kernel at `(m, M₁)` can stay strictly positive if `(s₀, M)` admits a nontrivial
  nonnegative shifted eigenfunction.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval Matrix

namespace Papers.arxiv_2601_13291

private lemma dirichletShiftRHS_unshift_left {T m M s₀ t : ℝ} (hT : 0 < T)
    (hs₀0 : 0 ≤ s₀) (ht1 : -T < t) (ht2 : t < s₀)
    (z : ℝ → ℝ) :
    let v : ℝ → ℝ := fun x ↦ if x ≤ s₀ then z (x + T - s₀) else z (x - T - s₀)
    dirichletShiftRHS T m M s₀ z (t + T - s₀) =
      -m * v (-t) - M * v (piecewiseArg t) := by
  intro v
  let τ := t + T - s₀
  have hτ_gt : -s₀ < τ := by dsimp only [τ]; linarith
  have hτ_lt : τ < T := by dsimp only [τ]; linarith
  have hnot1 : ¬ τ < -s₀ := not_lt.mpr hτ_gt.le
  have hp_arg : -T + τ + s₀ = t := by dsimp only [τ]; ring
  have hp_bounds := piecewiseArg_Ioo_neg_T_bound hT hs₀0 ⟨ht1, ht2⟩
  have hv_piece : v (piecewiseArg t) = z (T + piecewiseArg t - s₀) := by
    dsimp only [v]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp_bounds.2 h)]
    congr 1; ring
  have hzm_eq : (if τ < T - 2 * s₀ then -m * z (-τ - 2 * s₀)
      else -m * z (-τ - 2 * s₀ + 2 * T)) = -m * v (-t) := by
    split_ifs with hlt
    · have hgt : ¬ (-t ≤ s₀) := not_le.mpr (by dsimp only [τ] at hlt; linarith)
      dsimp only [v]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt)]
      congr 2; dsimp only [τ]; ring
    · have hle : -t ≤ s₀ := by dsimp only [τ] at hlt; linarith
      dsimp only [v]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
      congr 2; dsimp only [τ]; ring
  by_cases hnat : ∃ n : ℕ, s₀ = (n : ℝ)
  · rw [dirichletShiftRHS_of_nat hnat, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
      hp_arg, ← hzm_eq, hv_piece]
    split_ifs <;> ring
  · rw [dirichletShiftRHS_of_not_nat hnat]
    dsimp only
    have hnot_cut : ¬ τ < min (piecewiseArg s₀ + 1 - s₀ - T) (-s₀) :=
      not_lt.mpr ((min_le_right _ _).trans hτ_gt.le)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_cut),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1), hp_arg, ← hzm_eq, hv_piece]
    split_ifs <;> ring

private lemma dirichletShiftRHS_unshift_right {T m M s₀ t : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀T : s₀ < T) (ht1 : s₀ < t) (ht2 : t < T)
    {z : ℝ → ℝ} (hzNeg : z (-T) = 0) (hzPos : z T = 0) :
    let v : ℝ → ℝ := fun x ↦ if x ≤ s₀ then z (x + T - s₀) else z (x - T - s₀)
    dirichletShiftRHS T m M s₀ z (t - T - s₀) =
      -m * v (-t) - M * v (piecewiseArg t) := by
  intro v
  let τ := t - T - s₀
  have hτ_lt : τ < -s₀ := by dsimp only [τ]; linarith
  have hnt_le : -t ≤ s₀ := by linarith
  have hzm : z (-τ - 2 * s₀) = v (-t) := by
    dsimp only [v]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnt_le h)]
    congr 1; dsimp only [τ]; ring
  have hp_arg : T + τ + s₀ = t := by dsimp only [τ]; ring
  have ht_pos : 0 < t := lt_of_le_of_lt hs₀0 ht1
  have hp_nn : 0 ≤ piecewiseArg t := by
    rw [piecewiseArg_def, piecewiseArgInt_of_nonneg ht_pos.le]
    exact_mod_cast Int.floor_nonneg.mpr ht_pos.le
  have hp_le : piecewiseArg t ≤ t := by
    rw [piecewiseArg_def, piecewiseArgInt_of_nonneg ht_pos.le]
    exact Int.floor_le t
  by_cases hnat : ∃ n : ℕ, s₀ = (n : ℝ)
  · rw [dirichletShiftRHS_of_nat hnat, ite_eq_left_iff.mpr (fun h ↦ absurd hτ_lt h), hzm, hp_arg]
    rcases hnat with ⟨n, rfl⟩
    have hn_le : (n : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have hn_le_p : (n : ℝ) ≤ piecewiseArg t := by
      rw [piecewiseArg_def, piecewiseArgInt_of_nonneg ht_pos.le]
      exact_mod_cast hn_le
    rcases eq_or_lt_of_le hn_le_p with hp_eq | hp_lt
    · rw [← hp_eq]
      have h1 : -T + (n : ℝ) - (n : ℝ) = -T := by ring
      have h2 : v (n : ℝ) = 0 := by
        dsimp only [v]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
        have : (n : ℝ) + T - (n : ℝ) = T := by ring
        rw [this, hzPos]
      rw [h1, hzNeg, h2]
    · have hgt : ¬ (piecewiseArg t ≤ (n : ℝ)) := not_le.mpr hp_lt
      have hv_p : v (piecewiseArg t) = z (-T + piecewiseArg t - (n : ℝ)) := by
        dsimp only [v]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt)]
        congr 1; ring
      rw [hv_p]
  · rw [dirichletShiftRHS_of_not_nat hnat]
    dsimp only
    set cut := min (piecewiseArg s₀ + 1 - s₀ - T) (-s₀)
    have hps_nn : 0 ≤ piecewiseArg s₀ := by
      rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0]
      exact_mod_cast Int.floor_nonneg.mpr hs₀0
    by_cases hcut : τ < cut
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcut h), hzm, hp_arg]
      have ht_lt_p1 : t < piecewiseArg s₀ + 1 := by
        have h1 : cut ≤ piecewiseArg s₀ + 1 - s₀ - T := min_le_left _ _
        dsimp only [τ] at hcut; linarith
      have hp_eq : piecewiseArg t = piecewiseArg s₀ := by
        rw [piecewiseArg_def, piecewiseArgInt_of_nonneg ht_pos.le,
          piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0]
        congr 1
        refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · exact_mod_cast (Int.floor_le s₀).trans ht1.le
        · rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0] at ht_lt_p1
          exact ht_lt_p1
      rw [hp_eq]
      have hps_le : piecewiseArg s₀ ≤ s₀ := by
        rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0]
        exact Int.floor_le s₀
      have hv_p : v (piecewiseArg s₀) = z (T + piecewiseArg s₀ - s₀) := by
        dsimp only [v]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hps_le h)]
        congr 1; ring
      rw [hv_p]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcut),
        ite_eq_left_iff.mpr (fun h ↦ absurd hτ_lt h), hzm, hp_arg]
      have hcut_eq : cut = piecewiseArg s₀ + 1 - s₀ - T := by
        by_contra hne
        have hle : -s₀ ≤ piecewiseArg s₀ + 1 - s₀ - T := by
          by_contra hlt; push Not at hlt
          exact hne (min_eq_left hlt.le)
        have hmin : cut = -s₀ := min_eq_right hle
        exact hcut (hmin ▸ hτ_lt)
      have hp1_le_t : piecewiseArg s₀ + 1 ≤ t := by
        have : cut ≤ τ := not_lt.mp hcut
        rw [hcut_eq] at this; dsimp only [τ] at this; linarith
      have hp1_le_p : piecewiseArg s₀ + 1 ≤ piecewiseArg t := by
        rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0] at hp1_le_t ⊢
        rw [piecewiseArg_def, piecewiseArgInt_of_nonneg ht_pos.le]
        have hle : ⌊s₀⌋ + 1 ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; linarith)
        exact_mod_cast hle
      have hps_lt_p1 : s₀ < piecewiseArg s₀ + 1 := by
        rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0]
        exact Int.lt_floor_add_one s₀
      have hgt : ¬ (piecewiseArg t ≤ s₀) := not_le.mpr (by linarith)
      have hv_p : v (piecewiseArg t) = z (-T + piecewiseArg t - s₀) := by
        dsimp only [v]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt)]
        congr 1; ring
      rw [hv_p]

private lemma unshift_repr_of_dirichletShift {T m M M₁ s₀ : ℝ} (hT : 0 < T)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) T) {z : ℝ → ℝ}
    (hz_w21 : IsW21On T z) (hzNeg : z (-T) = 0) (hzPos : z T = 0)
    (hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z) (dirichletShiftRHS T m M s₀ z t) t)
    {H₁ : ℝ → ℝ → ℝ} (hH₁ : IsGreensKernelTot1 T m M₁ H₁)
    (hcar₁ : SatisfiesPropCarah T m M₁ H₁) (hjump₁ : HasGreensUnitJumpAt T s₀ H₁) :
    let v : ℝ → ℝ :=
      if s₀ = T then z else fun t ↦ if t ≤ s₀ then z (t + T - s₀) else z (t - T - s₀)
    let Δ : ℝ := deriv z (-T) - deriv z T
    ∀ t ∈ symInterval T,
      v t = Δ * H₁ t s₀ + (M₁ - M) * ∫ s in (-T)..T, H₁ t s * v (piecewiseArg s) := by
  intro v Δ
  rcases (isGreensKernelTot1_iff).mp hH₁ with ⟨_, _, _, huniq₁⟩
  obtain ⟨hz_cd, hdz_ac⟩ := (isW21On_iff).mp hz_w21
  have hz_cont : ContinuousOn z (Icc (-T) T) := by rw [← symInterval_def]; exact hz_cd.continuousOn
  have hdz_cont : ContinuousOn (deriv z) (Icc (-T) T) := by
    have hc := hdz_ac.continuousOn; rwa [uIcc_of_le (by linarith : -T ≤ T)] at hc
  have hs₀_mem : s₀ ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith [hs₀.1], hs₀.2⟩
  have hH_cont : ContinuousOn (fun x ↦ H₁ x s₀) (Icc (-T) T) := by
    rw [← symInterval_def]
    exact hcar₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, hs₀_mem⟩
  let u₀ : ℝ → ℝ := fun t ↦ v t - Δ * H₁ t s₀
  let σ : ℝ → ℝ := fun t ↦ (M₁ - M) * v (piecewiseArg t)
  have hσ_int : IntegrableOn σ (symInterval T) :=
    (integrableOn_comp_piecewiseArg T v).const_mul (M₁ - M)
  have hu_sol : ∃ u : ℝ → ℝ, (∀ t ∈ symInterval T, u t = u₀ t) ∧ IsLinearSolW21 T m M₁ σ u := by
    rcases lt_or_eq_of_le hs₀.2 with hs_lt | hs_eq
    · have hs₀_Ioo : s₀ ∈ Ioo (-T) T := ⟨by linarith [hs₀.1], hs_lt⟩
      have hv_eq_fun : v = fun t ↦ if t ≤ s₀ then z (t + T - s₀) else z (t - T - s₀) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hs_lt.ne
      have hv_cont : ContinuousOn v (Icc (-T) T) := by
        rw [hv_eq_fun]
        have hIic : {r : ℝ | r ≤ s₀} = Iic s₀ := rfl
        refine ContinuousOn.if (fun y hy ↦ ?_) ?_ ?_
        · have hy_eq : y = s₀ := by rw [hIic, frontier_Iic] at hy; exact hy.2
          rw [hy_eq, show s₀ + T - s₀ = T by ring, show s₀ - T - s₀ = -T by ring, hzPos, hzNeg]
        · rw [hIic, closure_Iic]
          exact hz_cont.comp
            (continuous_id.add continuous_const |>.sub continuous_const).continuousOn
            fun y hy ↦ ⟨by linarith [hy.1.1, hs_lt], by linarith [mem_Iic.mp hy.2]⟩
        · rw [show {r : ℝ | ¬ r ≤ s₀} = Ioi s₀ from ext fun _ ↦ not_le, closure_Ioi]
          exact hz_cont.comp
            (continuous_id.sub continuous_const |>.sub continuous_const).continuousOn
            fun y hy ↦ ⟨by linarith [mem_Ici.mp hy.2], by linarith [hy.1.2, hs₀.1, hs_lt]⟩
      have hu₀_cont : ContinuousOn u₀ (Icc (-T) T) :=
        hv_cont.sub (continuousOn_const.mul hH_cont)
      rw [hasGreensUnitJumpAt_iff_lt hs_lt] at hjump₁
      obtain ⟨lMinus, lPlus, hlM, hlP, hdiff⟩ := hjump₁
      set dHT : ℝ := deriv (fun y ↦ H₁ y s₀) T
      have hd_negT : deriv (fun y ↦ H₁ y s₀) (-T) = dHT :=
        (hcar₁.deriv_t_periodic s₀ hs₀_Ioo).symm
      have htend_T := hcar₁.deriv_t_periodic_tendsto s₀ hs₀_Ioo
      let dEnd : ℝ := deriv z (-s₀) - Δ * dHT
      let dMid : ℝ := deriv z (-T) - Δ * lPlus
      have hdMid_eq : deriv z T - Δ * lMinus = dMid := by
        have hlP_eq : lPlus = lMinus + 1 := by linarith [hdiff]
        dsimp only [dMid, Δ]; rw [hlP_eq]; ring
      let duL : ℝ → ℝ := fun t ↦ deriv z (t + T - s₀) - Δ * deriv (fun y ↦ H₁ y s₀) t
      let duR : ℝ → ℝ := fun t ↦ deriv z (t - T - s₀) - Δ * deriv (fun y ↦ H₁ y s₀) t
      let f₂ : ℝ → ℝ := fun t ↦ if t ≤ -T then dEnd else if t < s₀ then duL t else dMid
      let f₃ : ℝ → ℝ := fun t ↦ if t ≤ s₀ then dMid else if t < T then duR t else dEnd
      have hdz_L_tend_negT : Tendsto (fun t ↦ deriv z (t + T - s₀)) (𝓝[>] (-T))
          (𝓝 (deriv z (-s₀))) := by
        have hns₀_mem : -s₀ ∈ Icc (-T) T := ⟨by linarith [hs_lt], by linarith [hs₀.1]⟩
        have h1 : Tendsto (fun t : ℝ ↦ t + T - s₀) (𝓝[>] (-T)) (𝓝[Icc (-T) T] (-s₀)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem
            (Ioo_mem_nhdsGT (by linarith [hs₀.1] : -T < s₀))
            fun x hx ↦ ⟨by linarith [hx.1, hs_lt], by linarith [hx.2]⟩⟩
          have hc : Continuous (fun t : ℝ ↦ t + T - s₀) := by fun_prop
          have heq : -T + T - s₀ = -s₀ := by ring
          simpa [heq] using
            (hc.continuousAt (x := -T)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-T)))
        exact (hdz_cont (-s₀) hns₀_mem).tendsto.comp h1
      have hdz_L_tend_s0 : Tendsto (fun t ↦ deriv z (t + T - s₀)) (𝓝[<] s₀)
          (𝓝 (deriv z T)) := by
        have hT_mem : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
        have h1 : Tendsto (fun t : ℝ ↦ t + T - s₀) (𝓝[<] s₀) (𝓝[Icc (-T) T] T) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem
            (Ioo_mem_nhdsLT (by linarith [hs₀.1] : -T < s₀))
            fun x hx ↦ ⟨by linarith [hx.1, hs_lt], by linarith [hx.2]⟩⟩
          have hc : Continuous (fun t : ℝ ↦ t + T - s₀) := by fun_prop
          have heq : s₀ + T - s₀ = T := by ring
          simpa [heq] using
            (hc.continuousAt (x := s₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s₀))
        exact (hdz_cont T hT_mem).tendsto.comp h1
      have hdz_R_tend_s0 : Tendsto (fun t ↦ deriv z (t - T - s₀)) (𝓝[>] s₀)
          (𝓝 (deriv z (-T))) := by
        have hnegT_mem : (-T : ℝ) ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
        have h1 : Tendsto (fun t : ℝ ↦ t - T - s₀) (𝓝[>] s₀) (𝓝[Icc (-T) T] (-T)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem (Ioo_mem_nhdsGT hs_lt)
            fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, hs₀.1]⟩⟩
          have hc : Continuous (fun t : ℝ ↦ t - T - s₀) := by fun_prop
          have heq : s₀ - T - s₀ = -T := by ring
          simpa [heq] using
            (hc.continuousAt (x := s₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s₀))
        exact (hdz_cont (-T) hnegT_mem).tendsto.comp h1
      have hdz_R_tend_T : Tendsto (fun t ↦ deriv z (t - T - s₀)) (𝓝[<] T)
          (𝓝 (deriv z (-s₀))) := by
        have hns₀_mem : -s₀ ∈ Icc (-T) T := ⟨by linarith [hs_lt], by linarith [hs₀.1]⟩
        have h1 : Tendsto (fun t : ℝ ↦ t - T - s₀) (𝓝[<] T) (𝓝[Icc (-T) T] (-s₀)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem (Ioo_mem_nhdsLT hs_lt)
            fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, hs₀.1]⟩⟩
          have hc : Continuous (fun t : ℝ ↦ t - T - s₀) := by fun_prop
          have heq : T - T - s₀ = -s₀ := by ring
          simpa [heq] using
            (hc.continuousAt (x := T)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))
        exact (hdz_cont (-s₀) hns₀_mem).tendsto.comp h1
      have hf₂_Icc : ContinuousOn f₂ (Icc (-T) s₀) := by
        refine continuousOn_of_tendsto_endpoints (by linarith [hs₀.1] : -T < s₀) ?_ ?_ ?_
        · refine (hdz_cont.comp (show Continuous (fun t : ℝ ↦ t + T - s₀) by fun_prop).continuousOn
            fun t ht ↦ ⟨by linarith [ht.1, hs_lt], by linarith [ht.2]⟩).sub
            (continuousOn_const.mul ((hcar₁.deriv_t_continuousOn s₀ hs₀_mem).mono
              fun t ht ↦ ⟨mem_symInterval_iff.mpr ⟨ht.1.le, by linarith [ht.2, hs_lt]⟩, ht.2.ne⟩))
        · exact hdz_L_tend_negT.sub (tendsto_const_nhds.mul (hd_negT ▸ htend_T.2))
        · rw [← hdMid_eq]
          exact hdz_L_tend_s0.sub (tendsto_const_nhds.mul hlM)
      have hf₃_Icc : ContinuousOn f₃ (Icc s₀ T) := by
        refine continuousOn_of_tendsto_endpoints hs_lt ?_ ?_ ?_
        · refine (hdz_cont.comp (show Continuous (fun t : ℝ ↦ t - T - s₀) by fun_prop).continuousOn
            fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, hs₀.1]⟩).sub
            (continuousOn_const.mul ((hcar₁.deriv_t_continuousOn s₀ hs₀_mem).mono
              fun t ht ↦ ⟨mem_symInterval_iff.mpr ⟨by linarith [ht.1, hs₀.1], ht.2.le⟩,
                ht.1.ne'⟩))
        · exact hdz_R_tend_s0.sub (tendsto_const_nhds.mul hlP)
        · exact hdz_R_tend_T.sub (tendsto_const_nhds.mul htend_T.1)
      have hf₂_Iic : ContinuousOn f₂ (Iic s₀) :=
        (continuousOn_Iic_glue (continuousOn_const (c := dEnd)) hf₂_Icc (by simp [f₂])).congr
          fun t _ ↦ by dsimp only [f₂]; split_ifs <;> rfl
      have hf₃_Ici : ContinuousOn f₃ (Ici s₀) :=
        (continuousOn_Ici_glue hf₃_Icc (continuousOn_const (c := dEnd))
          (by simp [f₃, (by linarith : ¬ T ≤ s₀)])).congr fun t _ ↦ by
          dsimp only [f₃]; split_ifs <;> try rfl
          · linarith
          · linarith
      let du : ℝ → ℝ := fun t ↦ if t ≤ s₀ then f₂ t else f₃ t
      have hdu_cont : Continuous du :=
        continuous_if_le continuous_id continuous_const hf₂_Iic hf₃_Ici
          (fun x hx ↦ by rw [hx]; simp [f₂, f₃, (by linarith [hs₀.1] : ¬ s₀ ≤ -T)])
      let u : ℝ → ℝ := fun t ↦ u₀ (-T) + ∫ r in (-T)..t, du r
      have hu_d : ∀ t : ℝ, HasDerivAt u (du t) t := fun t ↦
        (hdu_cont.integral_hasStrictDerivAt (-T) t).hasDerivAt.const_add (u₀ (-T))
      have hderiv_u : deriv u = du := funext fun t ↦ (hu_d t).deriv
      have hu_cd : ContDiff ℝ 1 u :=
        contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hu_d t).differentiableAt, hderiv_u ▸ hdu_cont⟩
      have hu_eq : ∀ t ∈ Icc (-T) T, u t = u₀ t := by
        intro t ht
        have hd_off : ∀ x ∈ Ioo (-T) t, x ∉ (({s₀} : Finset ℝ) : Set ℝ) →
            HasDerivAt u₀ (du x) x := by
          intro x hx hxs
          have hxs' : x ≠ s₀ := by simpa using hxs
          rcases lt_or_gt_of_ne hxs' with hlt | hgt
          · have hdu_x : du x = duL x := by
              dsimp only [du, f₂]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
                ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
            rw [hdu_x]
            have hnhds : symInterval T ∈ 𝓝 (x + T - s₀) := by
              rw [symInterval_def]
              exact mem_of_superset (Ioo_mem_nhds (by linarith [hx.1, hs_lt]) (by linarith))
                Ioo_subset_Icc_self
            have hzd : HasDerivAt (fun y ↦ z (y + T - s₀)) (deriv z (x + T - s₀)) x := by
              have h1 :=
                (((hz_cd.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt).comp
                  x (((hasDerivAt_id x).add_const T).sub_const s₀)
              exact h1.congr_deriv (by ring)
            have hHd :=
              (hcar₁.hasDerivAt_t s₀ hs₀_mem x ⟨hx.1, hx.2.trans_le ht.2⟩ hlt.ne).const_mul Δ
            refine (hzd.sub hHd).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds hx.1 hlt] with y hy
            dsimp only [u₀]; rw [hv_eq_fun]; simp [hy.2.le]
          · have hdu_x : du x = duR x := by
              dsimp only [du, f₃]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
                ite_eq_left_iff.mpr (fun h ↦ absurd (hx.2.trans_le ht.2) h)]
            rw [hdu_x]
            have hnhds : symInterval T ∈ 𝓝 (x - T - s₀) := by
              rw [symInterval_def]
              exact mem_of_superset
                (Ioo_mem_nhds (by linarith) (by linarith [hx.2.trans_le ht.2, hs₀.1]))
                Ioo_subset_Icc_self
            have hzd : HasDerivAt (fun y ↦ z (y - T - s₀)) (deriv z (x - T - s₀)) x := by
              have h1 :=
                (((hz_cd.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt).comp
                  x (((hasDerivAt_id x).sub_const T).sub_const s₀)
              exact h1.congr_deriv (by ring)
            have hHd :=
              (hcar₁.hasDerivAt_t s₀ hs₀_mem x ⟨hx.1, hx.2.trans_le ht.2⟩ hgt.ne').const_mul Δ
            refine (hzd.sub hHd).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds hgt (hx.2.trans_le ht.2)] with y hy
            dsimp only [u₀]; rw [hv_eq_fun]; dsimp only
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy.1))]; rfl
        have hsub := integral_eq_sub_of_hasDerivAt_off_finset {s₀} ht.1
          (hu₀_cont.mono (Icc_subset_Icc_right ht.2)) (hdu_cont.intervalIntegrable (-T) t) hd_off
        dsimp only [u]; linarith
      have hdu_ac : AbsolutelyContinuousOnInterval (deriv u) (-T) T := by
        let gL : ℝ → ℝ := fun y ↦ if y < s₀ then deriv (fun w ↦ H₁ w s₀) y else lMinus
        have hgL_cont : ContinuousOn gL (Icc (-T) s₀) := by
          have h1 : ContinuousOn (fun y ↦ if y ≤ -T then dHT else if y < s₀ then
              deriv (fun w ↦ H₁ w s₀) y else lMinus) (Icc (-T) s₀) := by
            refine continuousOn_of_tendsto_endpoints (by linarith [hs₀.1] : -T < s₀) ?_
              (hd_negT ▸ htend_T.2) hlM
            exact (hcar₁.deriv_t_continuousOn s₀ hs₀_mem).mono fun y hy ↦
              ⟨mem_symInterval_iff.mpr ⟨hy.1.le, by linarith [hy.2, hs_lt]⟩, hy.2.ne⟩
          refine h1.congr fun y hy ↦ ?_
          rcases eq_or_lt_of_le hy.1 with hy_eq | hgt
          · rw [← hy_eq]
            simp [gL, (by linarith [hs₀.1] : -T < s₀), hd_negT, dHT]
          · simp [gL, not_le.mpr hgt]
        have hgL_ac : AbsolutelyContinuousOnInterval gL (-T) s₀ :=
          greensKernel_deriv_t_ac_off hT hcar₁ hs₀_mem (by linarith [hs₀.1] : -T ≤ s₀)
            (fun y hy ↦ mem_symInterval_iff.mpr ⟨hy.1, by linarith [hy.2, hs_lt]⟩)
            (fun h ↦ lt_irrefl s₀ h.2) hgL_cont
            fun y hy ↦ by dsimp only [gL]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]
        have hdu_acL : AbsolutelyContinuousOnInterval du (-T) s₀ := by
          have hdz_L := ac_comp_add_const (by linarith [hs₀.1] : -T ≤ s₀) (c := T - s₀)
            (hdz_ac.mono (by
              rw [uIcc_of_le (by linarith [hs₀.1] : -T + (T - s₀) ≤ s₀ + (T - s₀)),
                uIcc_of_le (by linarith : -T ≤ T)]
              exact Icc_subset_Icc (by linarith [hs_lt]) (by linarith)))
          refine (hdz_L.sub (hgL_ac.const_mul Δ)).congr fun t ht ↦ ?_
          rw [uIcc_of_le (by linarith [hs₀.1] : -T ≤ s₀)] at ht
          dsimp only [du, f₂, duL, gL, Pi.sub_apply, Pi.mul_apply]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)]
          rcases eq_or_lt_of_le ht.1 with ht_eq | hgt
          · rw [← ht_eq]
            simp [dEnd, hd_negT, (by linarith [hs₀.1] : -T < s₀)]
            congr 1; ring
          · rcases eq_or_lt_of_le ht.2 with ht_eq | hlt
            · rw [ht_eq]
              simp [hdMid_eq, (by linarith [hs₀.1] : ¬ s₀ ≤ -T)]
            · simp [not_le.mpr hgt, hlt, add_sub_assoc]
        let gR : ℝ → ℝ := fun y ↦ if y ≤ s₀ then lPlus else deriv (fun w ↦ H₁ w s₀) y
        have hgR_cont : ContinuousOn gR (Icc s₀ T) := by
          have h1 : ContinuousOn (fun y ↦ if y ≤ s₀ then lPlus else if y < T then
              deriv (fun w ↦ H₁ w s₀) y else dHT) (Icc s₀ T) := by
            refine continuousOn_of_tendsto_endpoints hs_lt ?_ hlP htend_T.1
            exact (hcar₁.deriv_t_continuousOn s₀ hs₀_mem).mono fun y hy ↦
              ⟨mem_symInterval_iff.mpr ⟨by linarith [hy.1, hs₀.1], hy.2.le⟩, hy.1.ne'⟩
          refine h1.congr fun y hy ↦ ?_
          rcases eq_or_lt_of_le hy.2 with hy_eq | hlt
          · rw [hy_eq]
            simp [gR, (by linarith : ¬ T ≤ s₀), dHT]
          · dsimp only [gR]; split_ifs <;> simp_all
        have hgR_ac : AbsolutelyContinuousOnInterval gR s₀ T :=
          greensKernel_deriv_t_ac_off hT hcar₁ hs₀_mem hs_lt.le
            (fun y hy ↦ mem_symInterval_iff.mpr ⟨by linarith [hy.1, hs₀.1], hy.2⟩)
            (fun h ↦ lt_irrefl s₀ h.1) hgR_cont
            fun y hy ↦ by
              dsimp only [gR]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy.1))]
        have hdu_acR : AbsolutelyContinuousOnInterval du s₀ T := by
          have hdz_R := ac_comp_add_const hs_lt.le (c := -T - s₀)
            (hdz_ac.mono (by
              rw [uIcc_of_le (by linarith : s₀ + (-T - s₀) ≤ T + (-T - s₀)),
                uIcc_of_le (by linarith : -T ≤ T)]
              exact Icc_subset_Icc (by linarith) (by linarith [hs₀.1])))
          refine (hdz_R.sub (hgR_ac.const_mul Δ)).congr fun t ht ↦ ?_
          rw [uIcc_of_le hs_lt.le] at ht
          dsimp only [du, f₃, duR, gR, Pi.sub_apply, Pi.mul_apply]
          rcases eq_or_lt_of_le ht.1 with ht_eq | hgt
          · rw [← ht_eq]
            simp [f₂, dMid, (by linarith [hs₀.1] : ¬ s₀ ≤ -T)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]
            rcases eq_or_lt_of_le ht.2 with ht_eq | hlt
            · rw [ht_eq]
              simp [dEnd, dHT]
              congr 1; ring
            · simp [hlt, sub_eq_add_neg, add_assoc]
        rw [hderiv_u]
        exact ac_join (by linarith [hs₀.1] : -T ≤ s₀) hs_lt.le hdu_acL hdu_acR
      have hae_u : ∀ᵐ t ∂volume.restrict (symInterval T),
          HasDerivAt (deriv u) (σ t - m * u (-t) - M₁ * u (piecewiseArg t)) t := by
        have hae' := (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hae
        have haddL := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (T - s₀))
          |>.quasiMeasurePreserving
        have haddR := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-T - s₀))
          |>.quasiMeasurePreserving
        have hL_ae : ∀ᵐ t ∂volume, t + (T - s₀) ∈ symInterval T →
            HasDerivAt (deriv z) (dirichletShiftRHS T m M s₀ z (t + (T - s₀))) (t + (T - s₀)) :=
          haddL.ae hae'
        have hR_ae : ∀ᵐ t ∂volume, t + (-T - s₀) ∈ symInterval T →
            HasDerivAt (deriv z) (dirichletShiftRHS T m M s₀ z (t + (-T - s₀))) (t + (-T - s₀)) :=
          haddR.ae hae'
        let S : Finset ℝ := {-T, s₀, T} ∪ (jumpIndices T).image (fun j : ℤ ↦ (j : ℝ))
        have hS_null : (volume.restrict (symInterval T)) (S : Set ℝ) = 0 :=
          S.finite_toSet.measure_zero _
        have hae_notS : ∀ᵐ t ∂volume.restrict (symInterval T), t ∉ (S : Set ℝ) := by
          rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hS_null
        filter_upwards [ae_restrict_of_ae hL_ae, ae_restrict_of_ae hR_ae, hae_notS,
          ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)]
          with t hdzL hdzR htS ht_mem
        have ht_negT : t ≠ -T := fun h ↦ htS (by simp [S, h])
        have ht_s0 : t ≠ s₀ := fun h ↦ htS (by simp [S, h])
        have ht_T : t ≠ T := fun h ↦ htS (by simp [S, h])
        have htD : t ∉ jumpPoints T \ {0} := by
          rintro ⟨hjp, _⟩; apply htS
          rw [jumpPoints_def] at hjp; rcases hjp with ⟨j, hj, rfl⟩
          simp only [S, Finset.coe_union, mem_union, Finset.mem_coe, Finset.mem_image]
          right; exact ⟨j, hj, rfl⟩
        have ht_sym := ht_mem
        rw [mem_symInterval_iff] at ht_mem
        have ht1 : -T < t := lt_of_le_of_ne ht_mem.1 ht_negT.symm
        have ht2 : t < T := lt_of_le_of_ne ht_mem.2 ht_T
        have hH_d2 := (hcar₁.hasDerivAt_t_deriv s₀ hs₀_mem t ⟨ht1, ht2⟩ ht_s0 htD).const_mul Δ
        have hnt_mem : -t ∈ symInterval T :=
          mem_symInterval_iff.mpr ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
        have hp_mem : piecewiseArg t ∈ symInterval T := piecewiseArg_mem_symInterval hT.le ht_sym
        have hrhs_eq :
            (-m * v (-t) - M * v (piecewiseArg t)) -
              Δ * (-m * H₁ (-t) s₀ - M₁ * H₁ (piecewiseArg t) s₀) =
            σ t - m * u (-t) - M₁ * u (piecewiseArg t) := by
          rw [hu_eq (-t) (by rwa [symInterval_def] at hnt_mem),
            hu_eq (piecewiseArg t) (by rwa [symInterval_def] at hp_mem)]
          dsimp only [σ, u₀]; ring
        rw [hderiv_u, ← hrhs_eq]
        rcases lt_or_gt_of_ne ht_s0 with hlt | hgt
        · have hτ_mem : t + (T - s₀) ∈ symInterval T :=
            mem_symInterval_iff.mpr ⟨by linarith [ht1, hs_lt], by linarith [hlt]⟩
          have hzd := (hdzL hτ_mem).comp t ((hasDerivAt_id t).add_const (T - s₀))
          have hzd' : HasDerivAt (fun x ↦ deriv z (x + T - s₀))
              (-m * v (-t) - M * v (piecewiseArg t)) t := by
            have h1 : HasDerivAt (fun x ↦ deriv z (x + (T - s₀)))
                (-m * v (-t) - M * v (piecewiseArg t)) t := hzd.congr_deriv (by
              have heq := dirichletShiftRHS_unshift_left (m := m) (M := M) hT hs₀.1 ht1 hlt z
              rw [mul_one, show t + (T - s₀) = t + T - s₀ by ring, heq, ← hv_eq_fun])
            simpa [add_sub_assoc] using h1
          refine (hzd'.sub hH_d2).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht1 hlt] with x hx
          dsimp only [du, f₂, duL]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx.2.le h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)]; rfl
        · have hτ_mem : t + (-T - s₀) ∈ symInterval T :=
            mem_symInterval_iff.mpr ⟨by linarith [hgt], by linarith [ht2, hs₀.1]⟩
          have hzd := (hdzR hτ_mem).comp t ((hasDerivAt_id t).add_const (-T - s₀))
          have hzd' : HasDerivAt (fun x ↦ deriv z (x - T - s₀))
              (-m * v (-t) - M * v (piecewiseArg t)) t := by
            have h1 : HasDerivAt (fun x ↦ deriv z (x + (-T - s₀)))
                (-m * v (-t) - M * v (piecewiseArg t)) t := hzd.congr_deriv (by
              have heq :=
                dirichletShiftRHS_unshift_right (m := m) (M := M) hs₀.1 hs_lt hgt ht2 hzNeg hzPos
              rw [mul_one, show t + (-T - s₀) = t - T - s₀ by ring, heq, ← hv_eq_fun])
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
          refine (hzd'.sub hH_d2).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hgt ht2] with x hx
          dsimp only [du, f₃, duR]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)]; rfl
      have hbc1 : u T = u (-T) := by
        rw [hu_eq T ⟨by linarith, le_rfl⟩, hu_eq (-T) ⟨le_rfl, by linarith⟩]
        dsimp only [u₀]; rw [hv_eq_fun]; dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs_lt)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [hs₀.1] : -T ≤ s₀) h)]
        have h1 : T - T - s₀ = -s₀ := by ring
        have h2 : -T + T - s₀ = -s₀ := by ring
        rw [h1, h2, hcar₁.periodic_t s₀ hs₀_mem]
      have hbc2 : deriv u (-T) = deriv u T := by
        rw [hderiv_u]
        have h1 : du (-T) = dEnd := by simp [du, f₂, (by linarith [hs₀.1] : -T ≤ s₀)]
        have h2 : du T = dEnd := by
          dsimp only [du, f₃]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs_lt)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs_lt)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl T))]
        rw [h1, h2]
      exact ⟨u, fun t ht ↦ hu_eq t (by rwa [symInterval_def] at ht),
        (isLinearSolW21_iff).mpr ⟨(isW21On_iff).mpr ⟨hu_cd.contDiffOn, hdu_ac⟩,
          hae_u, hbc1, hbc2⟩⟩
    · subst s₀
      have hv_eq_fun : v = z := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hu₀_cont : ContinuousOn u₀ (Icc (-T) T) :=
        (hv_eq_fun ▸ hz_cont).sub (continuousOn_const.mul hH_cont)
      rw [hasGreensUnitJumpAt_iff_eq] at hjump₁
      obtain ⟨lMinus, lPlus, hlM, hlP, hdiff⟩ := hjump₁
      let dEnd : ℝ := deriv z (-T) - Δ * lPlus
      have hdEnd_eq : deriv z T - Δ * lMinus = dEnd := by
        have hlP_eq : lPlus = lMinus + 1 := by linarith [hdiff]
        dsimp only [dEnd, Δ]; rw [hlP_eq]; ring
      let du : ℝ → ℝ := fun t ↦
        if t ≤ -T then dEnd else if t < T then deriv z t - Δ * deriv (fun y ↦ H₁ y T) t else dEnd
      have hdu_Icc : ContinuousOn du (Icc (-T) T) := by
        refine continuousOn_of_tendsto_endpoints (by linarith : -T < T) ?_ ?_ ?_
        · exact (hdz_cont.mono Ioo_subset_Icc_self).sub
            (continuousOn_const.mul ((hcar₁.deriv_t_continuousOn T hs₀_mem).mono
              fun t ht ↦ ⟨mem_symInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩, ht.2.ne⟩))
        · exact (hdz_cont (-T) ⟨le_rfl, by linarith⟩).tendsto.mono_left
            (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : -T < T))
              Ioo_subset_Icc_self)) |>.sub (tendsto_const_nhds.mul hlP)
        · rw [← hdEnd_eq]
          exact (hdz_cont T ⟨by linarith, le_rfl⟩).tendsto.mono_left
            (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : -T < T))
              Ioo_subset_Icc_self)) |>.sub (tendsto_const_nhds.mul hlM)
      have hdu_Iic : ContinuousOn du (Iic T) :=
        (continuousOn_Iic_glue (continuousOn_const (c := dEnd)) hdu_Icc (by simp [du])).congr
          fun t _ ↦ by dsimp only [du]; split_ifs <;> rfl
      have hdu_cont : Continuous du :=
        (continuous_if_le continuous_id continuous_const hdu_Iic (continuousOn_const (c := dEnd))
          (fun x hx ↦ by
            dsimp only [id] at hx; rw [hx]; simp [du, (by linarith : ¬ T ≤ -T)])).congr fun t ↦ by
          dsimp only [du, id]; split_ifs <;> try rfl
          linarith
      let u : ℝ → ℝ := fun t ↦ u₀ (-T) + ∫ r in (-T)..t, du r
      have hu_d : ∀ t : ℝ, HasDerivAt u (du t) t := fun t ↦
        (hdu_cont.integral_hasStrictDerivAt (-T) t).hasDerivAt.const_add (u₀ (-T))
      have hderiv_u : deriv u = du := funext fun t ↦ (hu_d t).deriv
      have hu_cd : ContDiff ℝ 1 u :=
        contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hu_d t).differentiableAt, hderiv_u ▸ hdu_cont⟩
      have hu_eq : ∀ t ∈ Icc (-T) T, u t = u₀ t := by
        intro t ht
        have hd_off : ∀ x ∈ Ioo (-T) t, x ∉ (∅ : Finset ℝ) → HasDerivAt u₀ (du x) x := by
          intro x hx _
          have hdu_x : du x = deriv z x - Δ * deriv (fun y ↦ H₁ y T) x := by
            dsimp only [du]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
              ite_eq_left_iff.mpr (fun h ↦ absurd (hx.2.trans_le ht.2) h)]
          rw [hdu_x]
          have hnhds : symInterval T ∈ 𝓝 x := by
            rw [symInterval_def]
            exact mem_of_superset (Ioo_mem_nhds hx.1 (hx.2.trans_le ht.2)) Ioo_subset_Icc_self
          have hzd : HasDerivAt z (deriv z x) x :=
            ((hz_cd.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
          have hHd := (hcar₁.hasDerivAt_t T hs₀_mem x ⟨hx.1, hx.2.trans_le ht.2⟩
            (hx.2.trans_le ht.2).ne).const_mul Δ
          refine (hzd.sub hHd).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hx.1 (hx.2.trans_le ht.2)] with y _
          dsimp only [u₀]; rw [hv_eq_fun]; rfl
        have hsub := integral_eq_sub_of_hasDerivAt_off_finset ∅ ht.1
          (hu₀_cont.mono (Icc_subset_Icc_right ht.2)) (hdu_cont.intervalIntegrable (-T) t) hd_off
        dsimp only [u]; linarith
      have hdu_ac : AbsolutelyContinuousOnInterval (deriv u) (-T) T := by
        let gL : ℝ → ℝ := fun y ↦ if y ≤ -T then lPlus else if y < T then
          deriv (fun w ↦ H₁ w T) y else lMinus
        have hgL_cont : ContinuousOn gL (Icc (-T) T) :=
          continuousOn_of_tendsto_endpoints (by linarith : -T < T)
            ((hcar₁.deriv_t_continuousOn T hs₀_mem).mono fun y hy ↦
              ⟨mem_symInterval_iff.mpr ⟨hy.1.le, hy.2.le⟩, hy.2.ne⟩) hlP hlM
        have hgL_ac : AbsolutelyContinuousOnInterval gL (-T) T :=
          greensKernel_deriv_t_ac_off hT hcar₁ hs₀_mem (by linarith : -T ≤ T)
            (fun y hy ↦ mem_symInterval_iff.mpr hy) (fun h ↦ lt_irrefl T h.2) hgL_cont
            fun y hy ↦ by
              dsimp only [gL]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy.1)),
                ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]
        rw [hderiv_u]
        refine (hdz_ac.sub (hgL_ac.const_mul Δ)).congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
        dsimp only [du, gL, Pi.sub_apply, Pi.mul_apply]
        rcases eq_or_lt_of_le ht.1 with ht_eq | hgt
        · rw [← ht_eq]
          simp [dEnd]
        · rcases eq_or_lt_of_le ht.2 with ht_eq | hlt
          · rw [ht_eq]
            simp [hdEnd_eq, (by linarith : ¬ T ≤ -T)]
          · simp [not_le.mpr hgt, hlt]
      have hae_u : ∀ᵐ t ∂volume.restrict (symInterval T),
          HasDerivAt (deriv u) (σ t - m * u (-t) - M₁ * u (piecewiseArg t)) t := by
        let S : Finset ℝ := {-T, T} ∪ (jumpIndices T).image (fun j : ℤ ↦ (j : ℝ))
        have hS_null : (volume.restrict (symInterval T)) (S : Set ℝ) = 0 :=
          S.finite_toSet.measure_zero _
        have hae_notS : ∀ᵐ t ∂volume.restrict (symInterval T), t ∉ (S : Set ℝ) := by
          rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hS_null
        filter_upwards [hae, hae_notS, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)]
          with t hdz htS ht_mem
        have ht_negT : t ≠ -T := fun h ↦ htS (by simp [S, h])
        have ht_T : t ≠ T := fun h ↦ htS (by simp [S, h])
        have htD : t ∉ jumpPoints T \ {0} := by
          rintro ⟨hjp, _⟩; apply htS
          rw [jumpPoints_def] at hjp; rcases hjp with ⟨j, hj, rfl⟩
          simp only [S, Finset.coe_union, mem_union, Finset.mem_coe, Finset.mem_image]
          right; exact ⟨j, hj, rfl⟩
        have ht_sym := ht_mem
        rw [mem_symInterval_iff] at ht_mem
        have ht_Ioo : t ∈ Ioo (-T) T :=
          ⟨lt_of_le_of_ne ht_mem.1 ht_negT.symm, lt_of_le_of_ne ht_mem.2 ht_T⟩
        have hH_d2 := (hcar₁.hasDerivAt_t_deriv T hs₀_mem t ht_Ioo ht_T htD).const_mul Δ
        have hnt_mem : -t ∈ symInterval T :=
          mem_symInterval_iff.mpr ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
        have hp_mem : piecewiseArg t ∈ symInterval T := piecewiseArg_mem_symInterval hT.le ht_sym
        have hrhs_eq :
            (-m * v (-t) - M * v (piecewiseArg t)) -
              Δ * (-m * H₁ (-t) T - M₁ * H₁ (piecewiseArg t) T) =
            σ t - m * u (-t) - M₁ * u (piecewiseArg t) := by
          rw [hu_eq (-t) (by rwa [symInterval_def] at hnt_mem),
            hu_eq (piecewiseArg t) (by rwa [symInterval_def] at hp_mem)]
          dsimp only [σ, u₀]; ring
        rw [hderiv_u, ← hrhs_eq]
        have hdz' : HasDerivAt (deriv z) (-m * v (-t) - M * v (piecewiseArg t)) t :=
          hdz.congr_deriv (by rw [dirichletShiftRHS_eq_of_at_T z ht_Ioo, hv_eq_fun])
        refine (hdz'.sub hH_d2).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with x hx
        dsimp only [du]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)]; rfl
      have hbc1 : u T = u (-T) := by
        rw [hu_eq T ⟨by linarith, le_rfl⟩, hu_eq (-T) ⟨le_rfl, by linarith⟩]
        dsimp only [u₀]; rw [hv_eq_fun, hzPos, hzNeg, hcar₁.periodic_t T hs₀_mem]
      have hbc2 : deriv u (-T) = deriv u T := by
        rw [hderiv_u]
        have h1 : du (-T) = dEnd := by simp [du]
        have h2 : du T = dEnd := by
          dsimp only [du]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith : -T < T))),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl T))]
        rw [h1, h2]
      exact ⟨u, fun t ht ↦ hu_eq t (by rwa [symInterval_def] at ht),
        (isLinearSolW21_iff).mpr ⟨(isW21On_iff).mpr ⟨hu_cd.contDiffOn, hdu_ac⟩,
          hae_u, hbc1, hbc2⟩⟩
  obtain ⟨u, hu_eq, hu_sol⟩ := hu_sol
  intro t ht
  have hrep := huniq₁ σ u hσ_int hu_sol t ht
  rw [hu_eq t ht] at hrep
  dsimp only [u₀, σ] at hrep
  have hint_eq : (∫ s in (-T)..T, H₁ t s * ((M₁ - M) * v (piecewiseArg s))) =
      (M₁ - M) * ∫ s in (-T)..T, H₁ t s * v (piecewiseArg s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  linarith

private lemma shift_vanish_of_unshift_vanish {T s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) T)
    {z : ℝ → ℝ} (hzNeg : z (-T) = 0)
    (hv0 : ∀ t ∈ symInterval T,
      (if s₀ = T then z else fun x ↦ if x ≤ s₀ then z (x + T - s₀) else z (x - T - s₀)) t = 0) :
    ∀ t ∈ symInterval T, z t = 0 := by
  rcases lt_or_eq_of_le hs₀.2 with hs_lt | hs_eq
  · have hv' : ∀ t ∈ symInterval T,
        (if t ≤ s₀ then z (t + T - s₀) else z (t - T - s₀)) = 0 := fun t ht ↦ by
      simpa [hs_lt.ne] using hv0 t ht
    intro t ht
    rw [mem_symInterval_iff] at ht
    rcases le_or_gt t (-s₀) with hle | hgt
    · let x := t + T + s₀
      have hx_mem : x ∈ symInterval T :=
        mem_symInterval_iff.mpr ⟨by dsimp only [x]; linarith [hs₀.1], by dsimp only [x]; linarith⟩
      have hx_ge : s₀ ≤ x := by dsimp only [x]; linarith
      rcases eq_or_lt_of_le hx_ge with hx_eq | hx_gt
      · have : t = -T := by dsimp only [x] at hx_eq; linarith
        rw [this, hzNeg]
      · have h1 := hv' x hx_mem
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx_gt))] at h1
        have heq : x - T - s₀ = t := by dsimp only [x]; ring
        rwa [heq] at h1
    · let x := t - T + s₀
      have hx_mem : x ∈ symInterval T :=
        mem_symInterval_iff.mpr ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith [hs₀.2]⟩
      have hx_le : x ≤ s₀ := by dsimp only [x]; linarith
      have h1 := hv' x hx_mem
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_le h)] at h1
      have heq : x + T - s₀ = t := by dsimp only [x]; ring
      rwa [heq] at h1
  · subst s₀
    intro t ht
    simpa using hv0 t ht

/-- Non-existence of shifted Dirichlet eigenvalues in the positivity region:
if `H` is a continuous Green's kernel of `(tot1)` satisfying Proposition `\ref{carah}` and the
unit jump condition at `s₀ ∈ [0, T]`, and `H > 0` everywhere on `[-T, T] × [-T, T]`, then `M` is
not a shifted Dirichlet eigenvalue at `s₀`. -/
theorem not_isDirichletEigenShift_of_greensKernel_pos {T m M s₀ : ℝ} (hT : 0 < T)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) T) {H : ℝ → ℝ → ℝ}
    (hH : IsGreensKernelTot1 T m M H) (hcar : SatisfiesPropCarah T m M H)
    (hjump : HasGreensUnitJumpAt T s₀ H)
    (hpos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s) :
    ¬ IsDirichletEigenShift T m s₀ M := by
  rw [isDirichletEigenShift_def]
  rintro ⟨z, hz_w21, ⟨t₀, ht₀, hzt₀⟩, hzNeg, hzPos, hae⟩
  have hrep := unshift_repr_of_dirichletShift (M₁ := M) hT hs₀ hz_w21 hzNeg hzPos hae hH hcar hjump
  dsimp only at hrep
  let v : ℝ → ℝ :=
    if s₀ = T then z else fun t ↦ if t ≤ s₀ then z (t + T - s₀) else z (t - T - s₀)
  let Δ : ℝ := deriv z (-T) - deriv z T
  have hs₀_mem : s₀ ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith [hs₀.1], hs₀.2⟩
  have hvs₀ : v s₀ = 0 := by
    dsimp only [v]
    split_ifs with hs_eq
    · rwa [hs_eq]
    · dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), show s₀ + T - s₀ = T by ring, hzPos]
  have hrep_s₀ := hrep s₀ hs₀_mem
  change v s₀ = Δ * H s₀ s₀ + (M - M) * _ at hrep_s₀
  rw [hvs₀, sub_self, zero_mul, add_zero] at hrep_s₀
  have hΔ0 : Δ = 0 := (mul_eq_zero.mp hrep_s₀.symm).resolve_right (hpos s₀ hs₀_mem s₀ hs₀_mem).ne'
  have hv0 : ∀ t ∈ symInterval T, v t = 0 := fun t ht ↦ by
    have h1 := hrep t ht
    change v t = Δ * H t s₀ + (M - M) * _ at h1
    rw [hΔ0, zero_mul, sub_self, zero_mul, add_zero] at h1
    exact h1
  exact hzt₀ (shift_vanish_of_unshift_vanish hs₀ hzNeg hv0 t₀ ht₀)

private lemma deriv_jump_nonneg_of_nonneg_w21 {T : ℝ} (hT : 0 < T) {z : ℝ → ℝ}
    (hz_w21 : IsW21On T z) (hz_nn : ∀ t ∈ symInterval T, 0 ≤ z t)
    (hzNeg : z (-T) = 0) (hzPos : z T = 0) :
    0 ≤ deriv z (-T) - deriv z T := by
  obtain ⟨hz_cd, hdz_ac⟩ := (isW21On_iff).mp hz_w21
  have hz_cont : ContinuousOn z (Icc (-T) T) := by rw [← symInterval_def]; exact hz_cd.continuousOn
  have hdz_cont : ContinuousOn (deriv z) (Icc (-T) T) := by
    have hc := hdz_ac.continuousOn; rwa [uIcc_of_le (by linarith : -T ≤ T)] at hc
  have hd_negT : 0 ≤ deriv z (-T) := by
    by_contra hlt; push Not at hlt
    have hev : ∀ᶠ x in 𝓝[>] (-T), deriv z x < 0 := by
      have h1 : Tendsto (deriv z) (𝓝[>] (-T)) (𝓝 (deriv z (-T))) :=
        (hdz_cont (-T) ⟨le_rfl, by linarith⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : -T < T))
            Ioo_subset_Icc_self))
      exact h1.eventually (Iio_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (Ioo_mem_nhdsGT (lt_min (by linarith : -T < T)
      (by linarith : -T < -T + ε)))
    have hx_Ioo : x ∈ Ioo (-T) T := ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope z hx_Ioo.1
      (hz_cont.mono (Icc_subset_Icc_right hx_Ioo.2.le))
      (fun y hy ↦ ((hz_cd.differentiableOn one_ne_zero).differentiableAt (by
        rw [symInterval_def]
        exact mem_of_superset (Ioo_mem_nhds hy.1 (hy.2.trans hx_Ioo.2))
          Ioo_subset_Icc_self)).differentiableWithinAt)
    have hc_dist : dist c (-T) < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      have : x < -T + ε := lt_of_lt_of_le hx.2 (min_le_right _ _)
      linarith [hc.2]
    have hc_neg : deriv z c < 0 := hball hc_dist hc.1
    have hslope_nn : 0 ≤ (z x - z (-T)) / (x - -T) := by
      rw [hzNeg, sub_zero]
      exact div_nonneg (hz_nn x (mem_symInterval_iff.mpr ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩))
        (by linarith [hx_Ioo.1])
    linarith
  have hd_T : deriv z T ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hev : ∀ᶠ x in 𝓝[<] T, 0 < deriv z x := by
      have h1 : Tendsto (deriv z) (𝓝[<] T) (𝓝 (deriv z T)) :=
        (hdz_cont T ⟨by linarith, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : -T < T))
            Ioo_subset_Icc_self))
      exact h1.eventually (Ioi_mem_nhds hgt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (Ioo_mem_nhdsLT (max_lt (by linarith : -T < T)
      (by linarith : T - ε < T)))
    have hx_Ioo : x ∈ Ioo (-T) T := ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope z hx_Ioo.2
      (hz_cont.mono (Icc_subset_Icc_left hx_Ioo.1.le))
      (fun y hy ↦ ((hz_cd.differentiableOn one_ne_zero).differentiableAt (by
        rw [symInterval_def]
        exact mem_of_superset (Ioo_mem_nhds (hx_Ioo.1.trans hy.1) hy.2)
          Ioo_subset_Icc_self)).differentiableWithinAt)
    have hc_dist : dist c T < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      have : T - ε < x := lt_of_le_of_lt (le_max_right _ _) hx.1
      linarith [hc.1]
    have hc_pos : 0 < deriv z c := hball hc_dist hc.2
    have hslope_np : (z T - z x) / (T - x) ≤ 0 := by
      rw [hzPos, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hz_nn x (mem_symInterval_iff.mpr ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩)))
        (by linarith [hx_Ioo.2])
    linarith
  linarith

/-- Comparison bound against a nonnegative shifted eigenfunction: if `M < M₁`, `H₁` is a
continuous Green's kernel of `(tot1)` at `(m, M₁)` satisfying Proposition `\ref{carah}` and the
unit jump condition at `s₀ ∈ [0, T]`, and `(s₀, M)` admits a nontrivial nonnegative `W^{2,1}`
shifted eigenfunction `z ≥ 0`, then `H₁` cannot be strictly positive everywhere on
`[-T, T] × [-T, T]`. -/
theorem not_greensKernel_pos_of_gt_nonneg_shift_eigen {T m M M₁ s₀ : ℝ} (hT : 0 < T)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) T) (hMM₁ : M < M₁) {H₁ : ℝ → ℝ → ℝ}
    (hH₁ : IsGreensKernelTot1 T m M₁ H₁) (hcar₁ : SatisfiesPropCarah T m M₁ H₁)
    (hjump₁ : HasGreensUnitJumpAt T s₀ H₁)
    {z : ℝ → ℝ} (hz_w21 : IsW21On T z) (hz_nn : ∀ t ∈ symInterval T, 0 ≤ z t)
    (hzNeg : z (-T) = 0) (hzPos : z T = 0) (hz_ne : ∃ t ∈ symInterval T, z t ≠ 0)
    (hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z) (dirichletShiftRHS T m M s₀ z t) t) :
    ¬ (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H₁ t s) := by
  intro hpos₁
  have hrep := unshift_repr_of_dirichletShift (M₁ := M₁) hT hs₀ hz_w21 hzNeg hzPos hae
    hH₁ hcar₁ hjump₁
  dsimp only at hrep
  let v : ℝ → ℝ :=
    if s₀ = T then z else fun t ↦ if t ≤ s₀ then z (t + T - s₀) else z (t - T - s₀)
  let Δ : ℝ := deriv z (-T) - deriv z T
  have hΔ_nn : 0 ≤ Δ := deriv_jump_nonneg_of_nonneg_w21 hT hz_w21 hz_nn hzNeg hzPos
  have hv_nn : ∀ t ∈ symInterval T, 0 ≤ v t := by
    intro t ht
    rw [mem_symInterval_iff] at ht
    dsimp only [v]
    split_ifs with hs_eq
    · exact hz_nn t (mem_symInterval_iff.mpr ht)
    · dsimp only
      split_ifs with hle
      · exact hz_nn _ (mem_symInterval_iff.mpr ⟨by linarith [ht.1, hs₀.2], by linarith⟩)
      · exact hz_nn _ (mem_symInterval_iff.mpr ⟨by linarith [not_le.mp hle], by linarith [ht.2,
        hs₀.1]⟩)
  have hs₀_mem : s₀ ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith [hs₀.1], hs₀.2⟩
  have hvs₀ : v s₀ = 0 := by
    dsimp only [v]
    split_ifs with hs_eq
    · rwa [hs_eq]
    · dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), show s₀ + T - s₀ = T by ring, hzPos]
  have hrep_s₀ := hrep s₀ hs₀_mem
  change v s₀ = Δ * H₁ s₀ s₀ + (M₁ - M) * ∫ s in (-T)..T, H₁ s₀ s * v (piecewiseArg s) at hrep_s₀
  rw [hvs₀] at hrep_s₀
  have hint_nn : 0 ≤ ∫ s in (-T)..T, H₁ s₀ s * v (piecewiseArg s) :=
    intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
      mul_nonneg (hpos₁ s₀ hs₀_mem s (mem_symInterval_iff.mpr hs)).le
        (hv_nn _ (piecewiseArg_mem_symInterval hT.le (mem_symInterval_iff.mpr hs)))
  have hterm1_nn : 0 ≤ Δ * H₁ s₀ s₀ := mul_nonneg hΔ_nn (hpos₁ s₀ hs₀_mem s₀ hs₀_mem).le
  have hterm2_nn : 0 ≤ (M₁ - M) * ∫ s in (-T)..T, H₁ s₀ s * v (piecewiseArg s) :=
    mul_nonneg (sub_pos.mpr hMM₁).le hint_nn
  have hterm1_zero : Δ * H₁ s₀ s₀ = 0 := by linarith
  have hterm2_zero : (M₁ - M) * ∫ s in (-T)..T, H₁ s₀ s * v (piecewiseArg s) = 0 := by linarith
  have hΔ0 : Δ = 0 := (mul_eq_zero.mp hterm1_zero).resolve_right (hpos₁ s₀ hs₀_mem s₀ hs₀_mem).ne'
  have hint_zero : ∫ s in (-T)..T, H₁ s₀ s * v (piecewiseArg s) = 0 :=
    (mul_eq_zero.mp hterm2_zero).resolve_left (sub_pos.mpr hMM₁).ne'
  have hv_piece_zero : ∀ s ∈ Ioo (-T) T, v (piecewiseArg s) = 0 := by
    intro s hs
    by_contra hne
    have hvp_pos : 0 < v (piecewiseArg s) :=
      lt_of_le_of_ne (hv_nn _ (piecewiseArg_mem_symInterval hT.le
        (mem_symInterval_iff.mpr ⟨hs.1.le, hs.2.le⟩))) (Ne.symm hne)
    obtain ⟨a, b, hab, ha_ge, hb_le, hconst⟩ :
        ∃ a b : ℝ, a < b ∧ -T ≤ a ∧ b ≤ T ∧ ∀ r ∈ Icc a b, piecewiseArg r = piecewiseArg s := by
      rcases le_total 0 s with h0 | h0
      · let k : ℕ := ⌊s⌋.natAbs
        have hk_eq : (k : ℤ) = ⌊s⌋ := Int.natAbs_of_nonneg (Int.floor_nonneg.mpr h0)
        have hk_le : (k : ℝ) ≤ s := by exact_mod_cast hk_eq ▸ Int.floor_le s
        have hs_lt_k1 : s < (k : ℝ) + 1 := by
          have : (⌊s⌋ : ℝ) + 1 = (k : ℝ) + 1 := by exact_mod_cast congrArg (· + 1) hk_eq.symm
          linarith [Int.lt_floor_add_one s]
        let u := min T ((k : ℝ) + 1)
        have hsu : s < u := lt_min hs.2 hs_lt_k1
        refine ⟨s, (s + u) / 2, by linarith, hs.1.le,
          by linarith [min_le_left T ((k : ℝ) + 1)], fun r hr ↦ ?_⟩
        have hr_lt : r < (k : ℝ) + 1 :=
          lt_of_le_of_lt hr.2 (by linarith [min_le_right T ((k : ℝ) + 1)])
        rw [piecewiseArg_def, piecewiseArg_def,
          piecewiseArgInt_Ico (hk_le.trans hr.1) hr_lt,
          piecewiseArgInt_Ico hk_le hs_lt_k1]
      · let k : ℕ := ⌊-s⌋.natAbs
        have hk_eq : (k : ℤ) = ⌊-s⌋ := Int.natAbs_of_nonneg (Int.floor_nonneg.mpr (by linarith))
        have hnk_ge : s ≤ -(k : ℝ) := by
          have : (-⌊-s⌋ : ℝ) = -(k : ℝ) := by exact_mod_cast congrArg Neg.neg hk_eq.symm
          linarith [Int.floor_le (-s)]
        have hk1_lt_s : -(k : ℝ) - 1 < s := by
          have : (-⌊-s⌋ : ℝ) - 1 = -(k : ℝ) - 1 := by
            exact_mod_cast congrArg (fun x : ℤ ↦ -x - 1) hk_eq.symm
          linarith [Int.lt_floor_add_one (-s)]
        let l := max (-T) (-(k : ℝ) - 1)
        have hls : l < s := max_lt hs.1 hk1_lt_s
        refine ⟨(l + s) / 2, s, by linarith,
          by linarith [le_max_left (-T) (-(k : ℝ) - 1)], hs.2.le, fun r hr ↦ ?_⟩
        have hr_gt : -(k : ℝ) - 1 < r :=
          lt_of_lt_of_le (by linarith [le_max_right (-T) (-(k : ℝ) - 1)]) hr.1
        rw [piecewiseArg_def, piecewiseArg_def,
          piecewiseArgInt_Ioc hr_gt (hr.2.trans hnk_ge),
          piecewiseArgInt_Ioc hk1_lt_s hnk_ge]
    have hHs₀_cont : ContinuousOn (fun r ↦ H₁ s₀ r) (Icc a b) :=
      hcar₁.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦
        ⟨hs₀_mem, mem_symInterval_iff.mpr ⟨ha_ge.trans hr.1, hr.2.trans hb_le⟩⟩
    obtain ⟨r₀, hr₀, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab.le⟩⟩ hHs₀_cont
    have hc_pos : 0 < H₁ s₀ r₀ :=
      hpos₁ s₀ hs₀_mem r₀ (mem_symInterval_iff.mpr ⟨ha_ge.trans hr₀.1, hr₀.2.trans hb_le⟩)
    have hint_ab_pos : 0 < ∫ r in a..b, H₁ s₀ r * v (piecewiseArg r) := by
      have hge_const : ∀ r ∈ Icc a b, H₁ s₀ r₀ * v (piecewiseArg s) ≤
          H₁ s₀ r * v (piecewiseArg r) := fun r hr ↦ by
        rw [hconst r hr]
        exact mul_le_mul_of_nonneg_right (hr₀_min hr) hvp_pos.le
      have hcont_ab : ContinuousOn (fun r ↦ H₁ s₀ r * v (piecewiseArg r)) (Icc a b) :=
        (hHs₀_cont.mul (continuousOn_const (c := v (piecewiseArg s)))).congr fun r hr ↦ by
          rw [hconst r hr]; rfl
      have hint_mono := intervalIntegral.integral_mono_on hab.le
        (intervalIntegrable_const (μ := volume)) (hcont_ab.intervalIntegrable_of_Icc hab.le)
        hge_const
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_mono
      have hpos_prod : 0 < (b - a) * (H₁ s₀ r₀ * v (piecewiseArg s)) :=
        mul_pos (sub_pos.mpr hab) (mul_pos hc_pos hvp_pos)
      linarith
    have hint_all_ii : IntervalIntegrable (fun r ↦ H₁ s₀ r * v (piecewiseArg r)) volume (-T) T := by
      have hHs₀_T : ContinuousOn (fun r ↦ H₁ s₀ r) (uIcc (-T) T) := by
        rw [uIcc_of_le (by linarith), ← symInterval_def]
        exact hcar₁.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun r hr ↦ ⟨hs₀_mem, hr⟩
      have hv_ii : IntervalIntegrable (fun r ↦ v (piecewiseArg r)) volume (-T) T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
        exact integrableOn_comp_piecewiseArg T v
      exact hv_ii.continuousOn_mul hHs₀_T
    have hi1 : IntervalIntegrable (fun r ↦ H₁ s₀ r * v (piecewiseArg r)) volume (-T) a :=
      hint_all_ii.mono_set (by
        rw [uIcc_of_le ha_ge, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_right (hab.le.trans hb_le))
    have hi2 : IntervalIntegrable (fun r ↦ H₁ s₀ r * v (piecewiseArg r)) volume a b :=
      hint_all_ii.mono_set (by
        rw [uIcc_of_le hab.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc ha_ge hb_le)
    have hi3 : IntervalIntegrable (fun r ↦ H₁ s₀ r * v (piecewiseArg r)) volume b T :=
      hint_all_ii.mono_set (by
        rw [uIcc_of_le hb_le, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_left (ha_ge.trans hab.le))
    have hsplit : (∫ r in (-T)..T, H₁ s₀ r * v (piecewiseArg r)) =
        ((∫ r in (-T)..a, H₁ s₀ r * v (piecewiseArg r)) +
          (∫ r in a..b, H₁ s₀ r * v (piecewiseArg r))) +
        (∫ r in b..T, H₁ s₀ r * v (piecewiseArg r)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
    have hnn1 : 0 ≤ ∫ r in (-T)..a, H₁ s₀ r * v (piecewiseArg r) :=
      intervalIntegral.integral_nonneg ha_ge fun r hr ↦
        mul_nonneg
          (hpos₁ s₀ hs₀_mem r (mem_symInterval_iff.mpr ⟨hr.1, hr.2.trans (hab.le.trans hb_le)⟩)).le
          (hv_nn _ (piecewiseArg_mem_symInterval hT.le
            (mem_symInterval_iff.mpr ⟨hr.1, hr.2.trans (hab.le.trans hb_le)⟩)))
    have hnn3 : 0 ≤ ∫ r in b..T, H₁ s₀ r * v (piecewiseArg r) :=
      intervalIntegral.integral_nonneg hb_le fun r hr ↦
        mul_nonneg
          (hpos₁ s₀ hs₀_mem r (mem_symInterval_iff.mpr ⟨(ha_ge.trans hab.le).trans hr.1, hr.2⟩)).le
          (hv_nn _ (piecewiseArg_mem_symInterval hT.le
            (mem_symInterval_iff.mpr ⟨(ha_ge.trans hab.le).trans hr.1, hr.2⟩)))
    linarith
  have hv0 : ∀ t ∈ symInterval T, v t = 0 := by
    intro t ht
    have h1 := hrep t ht
    change v t = Δ * H₁ t s₀ + (M₁ - M) * ∫ s in (-T)..T, H₁ t s * v (piecewiseArg s) at h1
    have hint0 : (∫ s in (-T)..T, H₁ t s * v (piecewiseArg s)) = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards [ae_ne_point (-T), ae_ne_point T] with s hs1 hs2 hs_mem
      rw [uIoc_of_le (by linarith)] at hs_mem
      have hs_Ioo : s ∈ Ioo (-T) T := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs2⟩
      rw [hv_piece_zero s hs_Ioo, mul_zero]
    rw [hΔ0, zero_mul, hint0, mul_zero, add_zero] at h1
    exact h1
  obtain ⟨t₀, ht₀, hzt₀⟩ := hz_ne
  exact hzt₀ (shift_vanish_of_unshift_vanish hs₀ hzNeg hv0 t₀ ht₀)

end Papers.arxiv_2601_13291
