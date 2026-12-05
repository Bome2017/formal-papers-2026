module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16191.CollocationR0Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `O(h^4)` Remainder Estimate for `r = 0` Modified Collocation

Formalizes the `r = 0` Kulkarni--Nidhin Proposition 3.7 fourth-order bound
`‖K (I - Q_n) K (I - Q_n) x‖ ≤ C ‖x‖_{2,∞} h^4` (assuming piecewise-`C^1` regularity of
`\partial_{ss} \kappa_i`), used in `CollocationRates.lean` to prove `Lemma \ref{lem4}` and
`Theorem \ref{tc2}` at `r = 0`.

* `interpProjFun_r0_eq_midpoint`: cellwise midpoint evaluation of `Q_n` at `r = 0`.
* `hasDerivAt_kernelDerivTerm0_on_cell`: interior cell derivative `(K (I - Q_n) x)'`.
* `norm_fredholmLInfOp_sub_interpProj_sq_r0_le_four`: `O(h^4)` estimate via Taylor expansion
  and midpoint antisymmetry on off-diagonal cells.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff BoundedContinuousFunction Interval ENNReal Real Polynomial

namespace Papers.arxiv_2602_16191

private lemma interpProjFun_r0_eq_midpoint {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (j : Fin n)
    {t : ℝ} (ht : t ∈ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1))) :
    interpProjFun n 0 hn f t = f ((gridPt n j.1 + gridPt n (j.1 + 1)) / 2) := by
  rw [interpProjFun_eq_eval_subInterpPoly f (Ioo_subset_subIntervalPart hn j ht),
    subInterpPoly_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  have huniv : (Finset.univ : Finset (Fin (2 * 0 + 1))) = {0} := by ext x; simp
  rw [huniv, Finset.sum_singleton]
  have hbas : Lagrange.basis ({0} : Finset (Fin (2 * 0 + 1))) (collocNode n 0 j) 0 = 1 := by
    simp [Lagrange.basis]
  rw [hbas, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, mul_one]
  congr 1
  simp only [collocNode_def, affineFromUnit_def, refNode_zero, gridPt_succ]
  ring

private lemma hasDerivAt_kernelDerivTerm0_on_cell {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel 0 κ₁ κ₂)
    (hκ3_lo : ContDiffOn ℝ 1 (partialDerivWithin2D 2 0 κ₁ omegaLower) omegaLower)
    (hκ3_hi : ContDiffOn ℝ 1 (partialDerivWithin2D 2 0 κ₂ omegaUpper) omegaUpper)
    {n : ℕ} (hn : 1 ≤ n) (x : C(unitIcc, ℝ))
    (j : Fin n) {w : ℝ} (hw : w ∈ Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1))) :
    let u : UnitLInf := (1 - interpProjLInf n 0 hn) (unitContToLInf x)
    let f : ℝ → ℝ := fun t ↦ x (Set.projIcc 0 1 zero_le_one t)
    let m : ℝ := (gridPt n j.1 + gridPt n (j.1 + 1)) / 2
    let α : ℝ → ℝ := fun s ↦
      partialDerivWithin2D 1 0 κ₁ omegaLower (s, s) -
        partialDerivWithin2D 1 0 κ₂ omegaUpper (s, s)
    let g₂ : ℝ → ℝ := fun s ↦
      ∫ t in (0 : ℝ)..1,
        greensPiecewiseKernel (partialDerivWithin2D 2 0 κ₁ omegaLower)
          (partialDerivWithin2D 2 0 κ₂ omegaUpper) s t * (f t - interpProjFun n 0 hn f t)
    HasDerivAt (kernelDerivTerm0 κ₁ κ₂ u) (α w * (f w - f m) + g₂ w) w := by
  intro u f m α g₂
  let a := gridPt n j.1; let b := gridPt n (j.1 + 1)
  have ha0 : 0 ≤ a := (gridPt_mem_Icc j.2.le).1
  have hb1 : b ≤ 1 := (gridPt_mem_Icc j.2).2
  have hw_icc : w ∈ unitIcc := ⟨ha0.trans hw.1.le, hw.2.le.trans hb1⟩
  let ell₁ := partialDerivWithin2D 1 0 κ₁ omegaLower
  let ell₂ := partialDerivWithin2D 1 0 κ₂ omegaUpper
  let ell₁' := partialDerivWithin2D 2 0 κ₁ omegaLower
  let ell₂' := partialDerivWithin2D 2 0 κ₂ omegaUpper
  have hF₁ := partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1
    (by omega : 1 + 0 ≤ 2 * 0 + 2)
  have hF₂ := partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1
    (by omega : 1 + 0 ≤ 2 * 0 + 2)
  have hd_ell₁ : ∀ t, 0 ≤ t → ∀ s ∈ Ioo t 1, HasDerivAt (fun v ↦ ell₁ (v, t)) (ell₁' (s, t)) s :=
    fun t ht s hs ↦ by
      simpa [ell₁, ell₁'] using hasDerivAt_partialDerivWithin2D_lower hκ
        (j := 1) (k := 0) (by omega) ht hs
  have hd_ell₂ : ∀ t, t ≤ 1 → ∀ s ∈ Ioo 0 t, HasDerivAt (fun v ↦ ell₂ (v, t)) (ell₂' (s, t)) s :=
    fun t ht s hs ↦ by
      simpa [ell₂, ell₂'] using hasDerivAt_partialDerivWithin2D_upper hκ
        (j := 1) (k := 0) (by omega) ht hs
  obtain ⟨B₁, hB₁, hbd_ell₁'⟩ := exists_bound_compact_rates isCompact_omegaLower hκ3_lo.continuousOn
  obtain ⟨B₂, hB₂, hbd_ell₂'⟩ := exists_bound_compact_rates isCompact_omegaUpper hκ3_hi.continuousOn
  let δ : ℝ := min (w - a) (b - w) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hw.1) (sub_pos.mpr hw.2))
  have hball_oo : ∀ v ∈ Metric.ball w δ, v ∈ Ioo a b := fun v hv ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv; dsimp only [δ] at hv
    exact ⟨by linarith [min_le_left (w - a) (b - w)], by linarith [min_le_right (w - a) (b - w)]⟩
  have hu_int := intervalIntegrable_unitLInf_rates u
  have hae_u : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), |u t| ≤ ‖u‖ :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (Lp.ae_norm_le_norm_top u)
  have hae_cell : ∀ᵐ t ∂volume.restrict (Ioo a b), u t = f t - f m := by
    filter_upwards [ae_mono (Measure.restrict_mono
        ((Ioo_subset_subIntervalPart hn j).trans (subIntervalPart_subset_Icc hn j)) le_rfl)
        (unitContToLInf_sub_interpProj_ae_eq (r := 0) hn x),
      ae_restrict_mem measurableSet_Ioo] with t ht1 ht2
    change (((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n 0 hn) (unitContToLInf x) :
      ℝ → ℝ) t = _
    rw [ht1, interpProjFun_r0_eq_midpoint hn f j ht2]
  have hd_0a : HasDerivAt (fun v ↦ ∫ t in (0 : ℝ)..a, ell₁ (v, t) * u t)
      (∫ t in (0 : ℝ)..a, ell₁' (w, t) * u t) w := by
    rw [show (fun v ↦ ∫ t in (0 : ℝ)..a, ell₁ (v, t) * u t) =
        fun v ↦ ∫ t in Ioc 0 a, ell₁ (v, t) * u t from
      funext fun _ ↦ intervalIntegral.integral_of_le ha0,
      intervalIntegral.integral_of_le ha0]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun v t ↦ ell₁ (v, t) * u t) (F' := fun v t ↦ ell₁' (v, t) * u t)
      (bound := fun _ ↦ B₁ * ‖u‖)
      (Metric.ball_mem_nhds w hδ)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds w hδ) fun v hv ↦
        (intervalIntegrable_lower_mul hF₁ u
          ⟨ha0.trans (hball_oo v hv).1.le, (hball_oo v hv).2.le.trans hb1⟩
          ⟨le_rfl, ha0.trans (hball_oo v hv).1.le⟩
          ⟨ha0, (hball_oo v hv).1.le⟩).1.aestronglyMeasurable)
      (intervalIntegrable_lower_mul hF₁ u hw_icc
        ⟨le_rfl, ha0.trans hw.1.le⟩ ⟨ha0, hw.1.le⟩).1
      (intervalIntegrable_lower_mul hκ3_lo.continuousOn u hw_icc
        ⟨le_rfl, ha0.trans hw.1.le⟩ ⟨ha0, hw.1.le⟩).1.aestronglyMeasurable
      ?_ (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (gridPt_mem_Icc j.2.le).2) le_rfl)
          hae_u] with t ht htu v hv
      have hv_oo := hball_oo v hv; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hbd_ell₁' (v, t) ⟨ht.1.le, ht.2.trans hv_oo.1.le, hv_oo.2.le.trans hb1⟩)
        htu (abs_nonneg _) hB₁
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht v hv
      have hv_oo := hball_oo v hv
      exact (hd_ell₁ t ht.1.le v ⟨lt_of_le_of_lt ht.2 hv_oo.1, hv_oo.2.trans_le hb1⟩).mul_const
        (u t)
  have hd_b1 : HasDerivAt (fun v ↦ ∫ t in b..1, ell₂ (v, t) * u t)
      (∫ t in b..1, ell₂' (w, t) * u t) w := by
    rw [show (fun v ↦ ∫ t in b..1, ell₂ (v, t) * u t) =
        fun v ↦ ∫ t in Ioc b 1, ell₂ (v, t) * u t from
      funext fun _ ↦ intervalIntegral.integral_of_le hb1,
      intervalIntegral.integral_of_le hb1]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun v t ↦ ell₂ (v, t) * u t) (F' := fun v t ↦ ell₂' (v, t) * u t)
      (bound := fun _ ↦ B₂ * ‖u‖)
      (Metric.ball_mem_nhds w hδ)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds w hδ) fun v hv ↦
        (intervalIntegrable_upper_mul hF₂ u
          ⟨ha0.trans (hball_oo v hv).1.le, (hball_oo v hv).2.le.trans hb1⟩
          ⟨(hball_oo v hv).2.le, hb1⟩
          ⟨(hball_oo v hv).2.le.trans hb1, le_rfl⟩).1.aestronglyMeasurable)
      (intervalIntegrable_upper_mul hF₂ u hw_icc
        ⟨hw.2.le, hb1⟩ ⟨hw.2.le.trans hb1, le_rfl⟩).1
      (intervalIntegrable_upper_mul hκ3_hi.continuousOn u hw_icc
        ⟨hw.2.le, hb1⟩ ⟨hw.2.le.trans hb1, le_rfl⟩).1.aestronglyMeasurable
      ?_ (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left (gridPt_mem_Icc j.2).1) le_rfl)
          hae_u] with t ht htu v hv
      have hv_oo := hball_oo v hv; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hbd_ell₂' (v, t) ⟨ha0.trans hv_oo.1.le, hv_oo.2.le.trans ht.1.le, ht.2⟩)
        htu (abs_nonneg _) hB₂
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht v hv
      have hv_oo := hball_oo v hv
      exact (hd_ell₂ t ht.2 v ⟨lt_of_le_of_lt ha0 hv_oo.1, lt_trans hv_oo.2 ht.1⟩).mul_const (u t)
  have hf_cont : Continuous f := x.continuous.comp continuous_projIcc
  have hd_av := hasDerivAt_integral_lower_on_cell
    (hF₁.mul ((hf_cont.sub continuous_const).comp_continuousOn continuous_snd.continuousOn))
    (hκ3_lo.continuousOn.mul
      ((hf_cont.sub continuous_const).comp_continuousOn continuous_snd.continuousOn))
    (fun t ht s hs ↦ (hd_ell₁ t ht s hs).mul_const (f t - f m)) ha0 hb1 hw
  have hd_vb := hasDerivAt_integral_upper_on_cell
    (hF₂.mul ((hf_cont.sub continuous_const).comp_continuousOn continuous_snd.continuousOn))
    (hκ3_hi.continuousOn.mul
      ((hf_cont.sub continuous_const).comp_continuousOn continuous_snd.continuousOn))
    (fun t ht s hs ↦ (hd_ell₂ t ht s hs).mul_const (f t - f m)) ha0 hb1 hw
  refine (((hd_0a.add hd_av).add (hd_vb.add hd_b1)).congr_of_eventuallyEq
    (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {v} hv ↦ ?_⟩)).congr_deriv ?_
  · have hv_oo := hball_oo v hv
    have hv_icc : v ∈ unitIcc := ⟨ha0.trans hv_oo.1.le, hv_oo.2.le.trans hb1⟩
    have h1 {c d : ℝ} (hc : c ∈ Icc 0 v) (hd : d ∈ Icc 0 v) :=
      intervalIntegrable_lower_mul hF₁ u hv_icc hc hd
    have h2 {c d : ℝ} (hc : c ∈ Icc v 1) (hd : d ∈ Icc v 1) :=
      intervalIntegrable_upper_mul hF₂ u hv_icc hc hd
    rw [kernelDerivTerm0_def]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (h1 ⟨le_rfl, hv_icc.1⟩ ⟨ha0, hv_oo.1.le⟩) (h1 ⟨ha0, hv_oo.1.le⟩ ⟨hv_icc.1, le_rfl⟩),
      ← intervalIntegral.integral_add_adjacent_intervals
        (h2 ⟨le_rfl, hv_icc.2⟩ ⟨hv_oo.2.le, hb1⟩) (h2 ⟨hv_oo.2.le, hb1⟩ ⟨hv_icc.2, le_rfl⟩)]
    have hae_cell_mem : ∀ᵐ t ∂volume, t ∈ Ioo a b → u t = f t - f m :=
      (ae_restrict_iff' measurableSet_Ioo).mp hae_cell
    congr 1
    · congr 1; refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hv_oo.1.le]
      filter_upwards [hae_cell_mem] with t ht htv
      rw [ht ⟨htv.1, htv.2.trans_lt hv_oo.2⟩]; rfl
    · congr 1; refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hv_oo.2.le]
      filter_upwards [hae_cell_mem,
        (ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ b} = 0) : ∀ᵐ t ∂volume, t ≠ b)] with
        t ht htb htv
      rw [ht ⟨lt_trans hv_oo.1 htv.1, lt_of_le_of_ne htv.2 htb⟩]; rfl
  · have h1' {c d : ℝ} (hc : c ∈ Icc 0 w) (hd : d ∈ Icc 0 w) :=
      intervalIntegrable_lower_mul hκ3_lo.continuousOn u hw_icc hc hd
    have h2' {c d : ℝ} (hc : c ∈ Icc w 1) (hd : d ∈ Icc w 1) :=
      intervalIntegrable_upper_mul hκ3_hi.continuousOn u hw_icc hc hd
    have hae_cell_mem : ∀ᵐ t ∂volume, t ∈ Ioo a b → u t = f t - f m :=
      (ae_restrict_iff' measurableSet_Ioo).mp hae_cell
    have haw_eq : (∫ t in a..w, ell₁' (w, t) * (f t - f m)) = ∫ t in a..w, ell₁' (w, t) * u t := by
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hw.1.le]
      filter_upwards [hae_cell_mem] with t ht htw
      rw [ht ⟨htw.1, htw.2.trans_lt hw.2⟩]
    have hwb_eq : (∫ t in w..b, ell₂' (w, t) * (f t - f m)) = ∫ t in w..b, ell₂' (w, t) * u t := by
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hw.2.le]
      filter_upwards [hae_cell_mem,
        (ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ b} = 0) : ∀ᵐ t ∂volume, t ≠ b)] with
        t ht htb htw
      rw [ht ⟨lt_trans hw.1 htw.1, lt_of_le_of_ne htw.2 htb⟩]
    have hg₂_eq : g₂ w = ∫ t in (0 : ℝ)..1,
        greensPiecewiseKernel ell₁' ell₂' w t * u t := by
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le zero_le_one]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (unitContToLInf_sub_interpProj_ae_eq (r := 0) hn x)] with t ht hmem
      have ht' : (u : ℝ → ℝ) t = f t - interpProjFun n 0 hn f t := ht (Ioc_subset_Icc_self hmem)
      rw [ht']
    dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply,
      ell₁, ell₂, ell₁', ell₂', f, α] at haw_eq hwb_eq h1' h2' hg₂_eq ⊢
    rw [haw_eq, hwb_eq]
    have hsum :
        (∫ t in (0 : ℝ)..a, partialDerivWithin2D 2 0 κ₁ omegaLower (w, t) * u t) +
          (partialDerivWithin2D 1 0 κ₁ omegaLower (w, w) *
              (x (Set.projIcc 0 1 zero_le_one w) - x (Set.projIcc 0 1 zero_le_one m)) +
            (∫ t in a..w, partialDerivWithin2D 2 0 κ₁ omegaLower (w, t) * u t)) +
          ((-(partialDerivWithin2D 1 0 κ₂ omegaUpper (w, w) *
              (x (Set.projIcc 0 1 zero_le_one w) - x (Set.projIcc 0 1 zero_le_one m))) +
            (∫ t in w..b, partialDerivWithin2D 2 0 κ₂ omegaUpper (w, t) * u t)) +
            (∫ t in b..1, partialDerivWithin2D 2 0 κ₂ omegaUpper (w, t) * u t)) =
        (partialDerivWithin2D 1 0 κ₁ omegaLower (w, w) -
            partialDerivWithin2D 1 0 κ₂ omegaUpper (w, w)) *
          (x (Set.projIcc 0 1 zero_le_one w) - x (Set.projIcc 0 1 zero_le_one m)) +
          (((∫ t in (0 : ℝ)..a, partialDerivWithin2D 2 0 κ₁ omegaLower (w, t) * u t) +
              (∫ t in a..w, partialDerivWithin2D 2 0 κ₁ omegaLower (w, t) * u t)) +
            ((∫ t in w..b, partialDerivWithin2D 2 0 κ₂ omegaUpper (w, t) * u t) +
              (∫ t in b..1, partialDerivWithin2D 2 0 κ₂ omegaUpper (w, t) * u t))) := by
      ring
    rw [hsum,
      intervalIntegral.integral_add_adjacent_intervals
        (h1' ⟨le_rfl, hw_icc.1⟩ ⟨ha0, hw.1.le⟩) (h1' ⟨ha0, hw.1.le⟩ ⟨hw_icc.1, le_rfl⟩),
      intervalIntegral.integral_add_adjacent_intervals
        (h2' ⟨le_rfl, hw_icc.2⟩ ⟨hw.2.le, hb1⟩) (h2' ⟨hw.2.le, hb1⟩ ⟨hw_icc.2, le_rfl⟩),
      ← integral_unitIcc_greensPiecewiseKernel_mul hκ3_lo.continuousOn hκ3_hi.continuousOn u hw_icc,
      ← hg₂_eq]

/-- `O(h^4)` bound on `‖K (I - Q_n) K (I - Q_n) x‖` at `r = 0` under piecewise-`C^1`
regularity of `\partial_{ss} \kappa_i` (Kulkarni--Nidhin Proposition 3.7). -/
theorem norm_fredholmLInfOp_sub_interpProj_sq_r0_le_four
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel 0 κ₁ κ₂)
    (hκ3_lo : ContDiffOn ℝ 1 (partialDerivWithin2D 2 0 κ₁ omegaLower) omegaLower)
    (hκ3_hi : ContDiffOn ℝ 1 (partialDerivWithin2D 2 0 κ₂ omegaUpper) omegaUpper) :
    ∃ C > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : C(unitIcc, ℝ)),
      ContDiffOn ℝ 2 (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc →
      ‖fredholmLInfOp hκ ((1 - interpProjLInf n 0 hn)
          (unitContToLInf (fredholmLInfToCont hκ
            ((1 - interpProjLInf n 0 hn) (unitContToLInf x)))))‖ ≤
        C * normC2r2 0 x * (meshStep n) ^ 4 := by
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_interpProj_error_const 0 1 le_rfl (by omega)
  let C₁ : ℝ := greensKernelConst 0 κ₁ κ₂
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg 0 κ₁ κ₂
  obtain ⟨B₂₀_lo, _, hB₂₀_lo⟩ := exists_bound_compact_rates isCompact_omegaLower hκ3_lo.continuousOn
  obtain ⟨B₂₀_hi, _, hB₂₀_hi⟩ := exists_bound_compact_rates isCompact_omegaUpper hκ3_hi.continuousOn
  obtain ⟨B₂₁_lo, _, hB₂₁_lo⟩ := exists_bound_compact_rates isCompact_omegaLower
    (partialDerivWithin2D_continuousOn (j := 0) (k := 1) uniqueDiffOn_omegaLower hκ3_lo (by omega))
  obtain ⟨B₂₁_hi, _, hB₂₁_hi⟩ := exists_bound_compact_rates isCompact_omegaUpper
    (partialDerivWithin2D_continuousOn (j := 0) (k := 1) uniqueDiffOn_omegaUpper hκ3_hi (by omega))
  let B₃ : ℝ := max C₁ (max (max B₂₀_lo B₂₀_hi) (max B₂₁_lo B₂₁_hi))
  have hB₃ : 0 ≤ B₃ := hC₁.trans (le_max_left _ _)
  let C_tot : ℝ := 2 * C₄ * C₁ ^ 2 + 2 * C₁ ^ 2 + (1 / 3) * C₁ ^ 2 + C₁ * (5 * C₁ + 2 * B₃) + 1
  refine ⟨C_tot, by positivity, fun n hn x hx ↦ ?_⟩
  let u : UnitLInf := (1 - interpProjUnitLInf n 0 hn) (unitContToLInf x)
  let f : ℝ → ℝ := fun t ↦ x (Set.projIcc 0 1 zero_le_one t)
  let z : C(unitIcc, ℝ) := fredholmLInfToCont hκ u
  let g : ℝ → ℝ := fun t ↦ z (Set.projIcc 0 1 zero_le_one t)
  let g' : ℝ → ℝ := kernelDerivTerm0 κ₁ κ₂ u
  have hg_cd : ContDiffOn ℝ 1 g unitIcc := contDiffOn_one_fredholmLInfToCont hκ _
  have hg'_eq : ∀ s ∈ unitIcc, iteratedDerivWithin 1 g unitIcc s = g' s := fun s hs ↦
    iteratedDerivWithin_one_fredholmLInfToCont hκ _ hs
  have hg'_bd : ∀ s ∈ unitIcc, |g' s| ≤ 2 * C₁ * normC2r2 0 x * (meshStep n) ^ 2 := fun s hs ↦ by
    rw [← hg'_eq s hs]
    exact abs_iteratedDerivWithin_one_fredholmLInfToCont_sub_interpProj_r0_le hκ hn x hx hs
  have hNx : 0 ≤ normC2r2 0 x := normC2r2_nonneg 0 x
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  let α : ℝ → ℝ := fun s ↦
    partialDerivWithin2D 1 0 κ₁ omegaLower (s, s) - partialDerivWithin2D 1 0 κ₂ omegaUpper (s, s)
  have hdiag_α := contDiffOn_and_bound_diag_partialDeriv (n := 2) uniqueDiffOn_omegaLower
    omegaLower_subset_closure_interior (fun s hs ↦ ⟨hs.1, le_rfl, hs.2⟩) hκ.1
    (fun j k hjk p hp ↦ (abs_partialDerivWithin2D_le_greensKernelConst hκ hjk).1 p hp)
  have hdiag_α2 := contDiffOn_and_bound_diag_partialDeriv (n := 2) uniqueDiffOn_omegaUpper
    omegaUpper_subset_closure_interior (fun s hs ↦ ⟨hs.1, le_rfl, hs.2⟩) hκ.2.1
    (fun j k hjk p hp ↦ (abs_partialDerivWithin2D_le_greensKernelConst hκ hjk).2 p hp)
  have hα_cd : ContDiffOn ℝ 1 α unitIcc :=
    (hdiag_α 1 1 0 (by omega)).1.sub (hdiag_α2 1 1 0 (by omega)).1
  have hα_bd0 : ∀ s ∈ unitIcc, |α s| ≤ 2 * C₁ := fun s hs ↦ by
    have h1 := (hdiag_α 0 1 0 (by omega)).2 s hs
    have h2 := (hdiag_α2 0 1 0 (by omega)).2 s hs
    rw [iteratedDerivWithin_zero, pow_zero, one_mul] at h1 h2
    exact (abs_sub _ _).trans (by linarith)
  have hα_bd1 : ∀ s ∈ unitIcc, |iteratedDerivWithin 1 α unitIcc s| ≤ 4 * C₁ := fun s hs ↦ by
    change |iteratedDerivWithin 1 ((fun w ↦ partialDerivWithin2D 1 0 κ₁ omegaLower (w, w)) -
      (fun w ↦ partialDerivWithin2D 1 0 κ₂ omegaUpper (w, w))) unitIcc s| ≤ _
    rw [iteratedDerivWithin_sub hs uniqueDiffOn_unitIcc
      ((hdiag_α 1 1 0 (by omega)).1 s hs) ((hdiag_α2 1 1 0 (by omega)).1 s hs)]
    have h1 := (hdiag_α 1 1 0 (by omega)).2 s hs
    have h2 := (hdiag_α2 1 1 0 (by omega)).2 s hs
    rw [pow_one] at h1 h2
    exact (abs_sub _ _).trans (by linarith)
  let g₂ : ℝ → ℝ := fun s ↦
    ∫ t in (0 : ℝ)..1,
      greensPiecewiseKernel (partialDerivWithin2D 2 0 κ₁ omegaLower)
        (partialDerivWithin2D 2 0 κ₂ omegaUpper) s t * (f t - interpProjFun n 0 hn f t)
  have hg₂_cont : ContinuousOn g₂ unitIcc := by
    refine ((continuousOn_integral_lower_mul_unitLInf hκ3_lo.continuousOn u).add
      (continuousOn_integral_upper_mul_unitLInf hκ3_hi.continuousOn u)).congr fun s hs ↦ ?_
    rw [Pi.add_apply,
      ← integral_unitIcc_greensPiecewiseKernel_mul hκ3_lo.continuousOn hκ3_hi.continuousOn u hs]
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le zero_le_one]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (unitContToLInf_sub_interpProj_ae_eq (r := 0) hn x)] with t ht hmem
    have ht' : (u : ℝ → ℝ) t = f t - interpProjFun n 0 hn f t := ht (Ioc_subset_Icc_self hmem)
    rw [ht']
  have hg₂_bd : ∀ s ∈ unitIcc, |g₂ s| ≤ 2 * B₃ * normC2r2 0 x * (meshStep n) ^ 2 := fun s hs ↦
    abs_integral_greensPiecewiseKernel_sub_interpProj_le (r := 0) hκ3_lo hκ3_hi hB₃
      (fun p hp ↦ (hB₂₀_lo p hp).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
      (fun p hp ↦ (hB₂₀_hi p hp).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
      (fun p hp ↦ (hB₂₁_lo p hp).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      (fun p hp ↦ (hB₂₁_hi p hp).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      hn x hx hs
  have heq : fredholmLInfOp hκ ((1 - interpProjUnitLInf n 0 hn) (unitContToLInf z)) =
      unitContToLInf (fredholmContOp hκ z -
        fredholmLInfToCont hκ (interpProjUnitLInf n 0 hn (unitContToLInf z))) := by
    rw [sub_apply, one_apply_eq_self, map_sub, map_sub]
    exact congrArg₂ (· - ·) (fredholmLInfOp_unitContToLInf hκ z) (fredholmLInfOp_apply hκ _)
  change ‖fredholmLInfOp hκ ((1 - interpProjUnitLInf n 0 hn) (unitContToLInf z))‖ ≤ _
  rw [heq, norm_unitContToLInf, ContinuousMap.norm_le _ (by positivity)]
  intro s₀
  let s : ℝ := s₀.1; have hs : s ∈ unitIcc := s₀.2
  have hz_memLp : MeasureTheory.MemLp g ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    memLp_cont_unitIcc z
  have hz_toLp : unitContToLInf z = hz_memLp.toLp g :=
    Lp.ext ((unitContToLInf_ae_eq z).trans hz_memLp.coeFn_toLp.symm)
  have hq_ae : (interpProjUnitLInf n 0 hn (unitContToLInf z) : ℝ → ℝ) =ᵐ[volume.restrict unitIcc]
      interpProjFun n 0 hn g := by
    rw [hz_toLp]
    exact interpProjLInf_eq_of_continuousOn n 0 hn
      (z.continuous.comp continuous_projIcc).continuousOn hz_memLp
  have hK_cont : ContinuousOn (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s t) unitIcc :=
    (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs, ht⟩
  have hK_bd : ∀ t ∈ unitIcc, |greensPiecewiseKernel κ₁ κ₂ s t| ≤ C₁ := by
    have hbd0 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 0) (by omega)
    intro t ht
    rcases le_total t s with hts | hst
    · rw [greensPiecewiseKernel_of_le κ₁ κ₂ hts]
      simpa [partialDerivWithin2D_zero_zero] using hbd0.1 (s, t) ⟨ht.1, hts, hs.2⟩
    · rcases eq_or_lt_of_le hst with rfl | hlt
      · rw [greensPiecewiseKernel_diag]
        simpa [partialDerivWithin2D_zero_zero] using hbd0.1 (s, s) ⟨hs.1, le_rfl, hs.2⟩
      · rw [greensPiecewiseKernel_of_gt κ₁ κ₂ hlt]
        simpa [partialDerivWithin2D_zero_zero] using hbd0.2 (s, t) ⟨hs.1, hlt.le, ht.2⟩
  have hint1 : IntervalIntegrable (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s t * g t) volume 0 1 :=
    (hK_cont.mul (z.continuous.comp continuous_projIcc).continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have hu_int_q : IntervalIntegrable (interpProjUnitLInf n 0 hn (unitContToLInf z)) volume 0 1 :=
    intervalIntegrable_unitLInf_rates _
  have hq_int : IntervalIntegrable (interpProjFun n 0 hn g) volume 0 1 := by
    refine hu_int_q.congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one]
    exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hq_ae
  have hint_tot : IntervalIntegrable
      (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s t * (g t - interpProjFun n 0 hn g t)) volume 0 1 := by
    simpa only [mul_sub] using hint1.sub
      (hq_int.continuousOn_mul (by simpa [Set.uIcc_of_le zero_le_one] using hK_cont))
  have h_eval : (fredholmContOp hκ z -
      fredholmLInfToCont hκ (interpProjUnitLInf n 0 hn (unitContToLInf z))) s₀ =
      ∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s t * (g t - interpProjFun n 0 hn g t) := by
    rw [ContinuousMap.sub_apply, fredholmContOp_apply, fredholmLInfToCont_apply,
      ← intervalIntegral.integral_sub hint1
        (hu_int_q.continuousOn_mul (by simpa [Set.uIcc_of_le zero_le_one] using hK_cont))]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_ioc := (ae_restrict_iff' measurableSet_Icc).mp hq_ae
    filter_upwards [hae_ioc] with t ht hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem; rw [ht (Set.Ioc_subset_Icc_self hmem), mul_sub]
  rw [Real.norm_eq_abs, h_eval, integral_unitIcc_eq_sum_subInterval hn hint_tot]
  obtain ⟨i, hi_part, _⟩ := exists_unique_mem_subIntervalPart hn hs
  have h_diag : |∫ t in gridPt n i.1..gridPt n (i.1 + 1),
      greensPiecewiseKernel κ₁ κ₂ s t * (g t - interpProjFun n 0 hn g t)| ≤
      2 * C₄ * C₁ ^ 2 * normC2r2 0 x * (meshStep n) ^ 4 := by
    have hab := (gridPt_lt_succ hn i.1).le
    have hsup_g : sSup ((fun w ↦ |iteratedDerivWithin 1 g unitIcc w|) '' unitIcc) ≤
        2 * C₁ * normC2r2 0 x * (meshStep n) ^ 2 := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, ⟨le_rfl, zero_le_one⟩⟩) ?_
      rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [hg'_eq w hw]; exact hg'_bd w hw
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C₁ * (C₄ * (2 * C₁ * normC2r2 0 x * (meshStep n) ^ 2) * meshStep n))
        fun t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le hab] at ht
      have hdiff := (hC₄ n hn g hg_cd).2 t (subInterval_subset i (Ioc_subset_Icc_self ht))
      rw [pow_one] at hdiff
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK_bd t (subInterval_subset i (Ioc_subset_Icc_self ht)))
        (hdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_g hC₄_pos.le) hh))
        (abs_nonneg _) hC₁
    · rw [gridPt_succ, add_sub_cancel_left, abs_of_pos (meshStep_pos hn)]
      exact le_of_eq (by ring)
  obtain ⟨f_ext, hf_ext_cd, hf_ext_iter⟩ := exists_contDiff_extend_unitIcc hx
  have hf_ext_eq : ∀ t ∈ unitIcc, f_ext t = f t := fun t ht ↦ by
    have h0 := hf_ext_iter 0 (Nat.zero_le _) t ht
    rwa [iteratedDeriv_zero, iteratedDerivWithin_zero] at h0
  have h_off : ∀ j : Fin n, j ≠ i →
      |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        greensPiecewiseKernel κ₁ κ₂ s t * (g t - interpProjFun n 0 hn g t)| ≤
      (2 * C₁ ^ 2 + (1 / 3) * C₁ ^ 2 + C₁ * (5 * C₁ + 2 * B₃)) *
        normC2r2 0 x * (meshStep n) ^ 5 := by
    intro j hji
    let a := gridPt n j.1; let b := gridPt n (j.1 + 1); let m := (a + b) / 2
    have hab : a < b := gridPt_lt_succ hn j.1
    have hba : b - a = meshStep n := by simp [a, b, gridPt_succ]
    have hm_mem : m ∈ subInterval n j := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_icc : m ∈ unitIcc := subInterval_subset j hm_mem
    have hs_not_oo : s ∉ Set.Ioo a b := fun h ↦ Set.disjoint_left.mp
      (pairwiseDisjoint_subIntervalPart hn (Set.mem_univ i) (Set.mem_univ j) hji.symm)
      hi_part (Ioo_subset_subIntervalPart hn j h)
    have hbd0 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 0) (by omega)
    have hbd1 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 1) (by omega)
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hs_not_oo
    have hderiv_snd {F : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
        (hs_uniq : UniqueDiffOn ℝ S) (hF : ContDiffOn ℝ (2 * 0 + 2 : ℕ) F S)
        (hmem_icc : ∀ w ∈ Icc a b, (s, w) ∈ S) {t : ℝ} (ht : t ∈ Icc a b) :
        HasDerivWithinAt (fun w ↦ F (s, w)) (partialDerivWithin2D 0 1 F S (s, t))
          (Icc a b) t := by
      have hcurve : HasFDerivWithinAt (fun w : ℝ ↦ (s, w))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) (Icc a b) t :=
        ((hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)).hasFDerivWithinAt
      have hfderiv := (hF.differentiableOn (by norm_num : ((2 * 0 + 2 : ℕ) : ℕ∞ω) ≠ 0)
        (s, t) (hmem_icc t ht)).hasFDerivWithinAt
      have hcomp := hfderiv.comp t hcurve hmem_icc
      have hd : HasDerivWithinAt (fun w ↦ F (s, w))
          (fderivWithin ℝ F S (s, t) (0, 1)) (Icc a b) t :=
        hcomp.hasDerivWithinAt
      rw [← partialDerivWithin2D_zero_one hs_uniq (hmem_icc t ht)] at hd
      exact hd
    have hslice : ∃ κ_s κ_s' : ℝ → ℝ,
        (∀ t ∈ Ioo a b, greensPiecewiseKernel κ₁ κ₂ s t = κ_s t) ∧
        ContinuousOn κ_s (Icc a b) ∧
        (∀ t ∈ Icc a b, |κ_s t| ≤ C₁) ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt κ_s (κ_s' t) (Icc a b) t ∧ |κ_s' t| ≤ C₁) := by
      rcases hs_not_oo with hs_le | hs_ge
      · have hmem_icc : ∀ w ∈ Icc a b, (s, w) ∈ omegaUpper :=
          fun w hw ↦ ⟨hs.1, hs_le.trans hw.1, (subInterval_subset j hw).2⟩
        exact ⟨fun t ↦ κ₂ (s, t), fun t ↦ partialDerivWithin2D 0 1 κ₂ omegaUpper (s, t),
          fun t ht ↦ greensPiecewiseKernel_of_gt κ₁ κ₂ (hs_le.trans_lt ht.1),
          hκ.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmem_icc,
          fun t ht ↦ by
            simpa [partialDerivWithin2D_zero_zero] using hbd0.2 (s, t) (hmem_icc t ht),
          fun t ht ↦ ⟨hderiv_snd uniqueDiffOn_omegaUpper hκ.2.1 hmem_icc ht,
            hbd1.2 (s, t) (hmem_icc t ht)⟩⟩
      · have hmem_icc : ∀ w ∈ Icc a b, (s, w) ∈ omegaLower :=
          fun w hw ↦ ⟨(subInterval_subset j hw).1, hw.2.trans hs_ge, hs.2⟩
        exact ⟨fun t ↦ κ₁ (s, t), fun t ↦ partialDerivWithin2D 0 1 κ₁ omegaLower (s, t),
          fun t ht ↦ greensPiecewiseKernel_of_le κ₁ κ₂ ((Ioo_subset_Icc_self ht).2.trans hs_ge),
          hκ.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmem_icc,
          fun t ht ↦ by
            simpa [partialDerivWithin2D_zero_zero] using hbd0.1 (s, t) (hmem_icc t ht),
          fun t ht ↦ ⟨hderiv_snd uniqueDiffOn_omegaLower hκ.1 hmem_icc ht,
            hbd1.1 (s, t) (hmem_icc t ht)⟩⟩
    obtain ⟨κ_s, κ_s', hκ_eq, hκ_cont, hκ_bd, hκ_deriv⟩ := hslice
    have hκ_diff_m : ∀ t ∈ Icc a b, |κ_s t - κ_s m| ≤ C₁ * meshStep n := fun t ht ↦ by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := κ_s) (f' := κ_s')
        (fun w hw ↦ (hκ_deriv w hw).1)
        (fun w hw ↦ by rw [Real.norm_eq_abs]; exact (hκ_deriv w hw).2)
        (convex_Icc a b) hm_mem ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hC₁)
      rw [abs_le]; constructor <;> dsimp [m] <;> linarith [ht.1, ht.2, hba]
    have hcongr_ab : (∫ t in a..b,
        greensPiecewiseKernel κ₁ κ₂ s t * (g t - interpProjFun n 0 hn g t)) =
        ∫ t in a..b, κ_s t * (g t - g m) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (by simp : volume {t | ¬t ≠ b} = 0)] with t htb ht
      rw [uIoc_of_le hab.le] at ht
      have ht_oo : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
      rw [hκ_eq t ht_oo, interpProjFun_r0_eq_midpoint hn g j ht_oo]
    rw [hcongr_ab]
    let g'' : ℝ → ℝ := fun w ↦ α w * (f w - f m) + g₂ w
    have hg'_deriv : ∀ w ∈ Ioo a b, HasDerivAt g' (g'' w) w := fun w hw ↦
      hasDerivAt_kernelDerivTerm0_on_cell hκ hκ3_lo hκ3_hi hn x j hw
    have hg_deriv : ∀ w ∈ Ioo a b, HasDerivAt g (g' w) w := fun w hw ↦
      hasDerivAt_fredholmLInfToCont_unitIcc hκ _
        ⟨(gridPt_mem_Icc j.2.le).1.trans_lt hw.1, hw.2.trans_le (gridPt_mem_Icc j.2).2⟩
    let c₁ : ℝ := g' m
    let c₃ : ℝ := (1 / 6) * (α m * iteratedDerivWithin 1 f unitIcc m)
    let rem : ℝ → ℝ := fun t ↦
      ∫ w in m..t, (t - w) * (g'' w - α m * iteratedDerivWithin 1 f unitIcc m * (w - m))
    have htaylor_id : ∀ t ∈ Ioo a b, g t - g m = c₁ * (t - m) + c₃ * (t - m) ^ 3 + rem t := by
      intro t ht
      have hm_oo : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hsub_oo : ∀ w ∈ uIcc m t, w ∈ Ioo a b := fun w hw ↦ by
        rw [mem_uIcc] at hw
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [hm_oo.1, ht.1], by linarith [hm_oo.2, ht.2]⟩
      have hint_main : IntervalIntegrable (fun w ↦ (t - w) * g'' w) volume m t :=
        ((continuous_const.sub continuous_id).continuousOn.mul
          (((hα_cd.continuousOn.mono fun w hw ↦ subInterval_subset j
              (Ioo_subset_Icc_self (hsub_oo w hw))).mul
            ((hx.continuousOn.mono fun w hw ↦ subInterval_subset j
              (Ioo_subset_Icc_self (hsub_oo w hw))).sub continuousOn_const)).add
            (hg₂_cont.mono fun w hw ↦ subInterval_subset j
              (Ioo_subset_Icc_self (hsub_oo w hw))))).intervalIntegrable
      have hint_lead : IntervalIntegrable
          (fun w ↦ (t - w) * (α m * iteratedDerivWithin 1 f unitIcc m * (w - m))) volume m t := by
        have hc : Continuous
            (fun w : ℝ ↦ (t - w) * (α m * iteratedDerivWithin 1 f unitIcc m * (w - m))) := by
          fun_prop
        exact hc.intervalIntegrable m t
      have hftc1 : ∫ w in m..t, (t - w) * g'' w = g t - g m - g' m * (t - m) := by
        have hd : ∀ w ∈ uIcc m t,
            HasDerivAt (fun v ↦ g v + (t - v) * g' v) ((t - w) * g'' w) w := fun w hw ↦
          ((hg_deriv w (hsub_oo w hw)).fun_add
            (((hasDerivAt_const w t).fun_sub (hasDerivAt_id w)).fun_mul
              (hg'_deriv w (hsub_oo w hw)))).congr_deriv (by simp only [id_eq]; ring)
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_main).trans (by ring)
      have hftc2 : ∫ w in m..t, (t - w) * (w - m) = (t - m) ^ 3 / 6 := by
        have hd : ∀ w ∈ uIcc m t,
            HasDerivAt (fun v ↦ (t - v) * (v - m) ^ 2 / 2 + (v - m) ^ 3 / 6)
              ((t - w) * (w - m)) w := fun w _ ↦ by
          have h1 : HasDerivAt (fun v : ℝ ↦ (v - m) ^ 2) (2 * (w - m) ^ 1) w :=
            (((hasDerivAt_id w).fun_sub (hasDerivAt_const w m)).fun_pow 2).congr_deriv
              (by simp only [id_eq]; ring)
          have h2 : HasDerivAt (fun v : ℝ ↦ (v - m) ^ 3) (3 * (w - m) ^ 2) w :=
            (((hasDerivAt_id w).fun_sub (hasDerivAt_const w m)).fun_pow 3).congr_deriv
              (by simp only [id_eq]; ring)
          exact (((((hasDerivAt_const w t).fun_sub (hasDerivAt_id w)).fun_mul h1).div_const
            2).fun_add (h2.div_const 6)).congr_deriv (by simp only [id_eq]; ring)
        have hc : Continuous (fun w : ℝ ↦ (t - w) * (w - m)) := by fun_prop
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable m t)).trans
          (by ring)
      dsimp only [rem, c₁, c₃]
      have heq_lead : (∫ w in m..t, (t - w) * (α m * iteratedDerivWithin 1 f unitIcc m * (w - m))) =
          (α m * iteratedDerivWithin 1 f unitIcc m) * ∫ w in m..t, (t - w) * (w - m) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun w _ ↦ by ring
      rw [show (∫ w in m..t,
            (t - w) * (g'' w - α m * iteratedDerivWithin 1 f unitIcc m * (w - m))) =
          (∫ w in m..t, (t - w) * g'' w) -
            (α m * iteratedDerivWithin 1 f unitIcc m) * ∫ w in m..t, (t - w) * (w - m) by
        rw [← heq_lead, ← intervalIntegral.integral_sub hint_main hint_lead]
        exact intervalIntegral.integral_congr fun w _ ↦ by ring, hftc1, hftc2]; ring
    have hrem_bd : ∀ t ∈ Ioo a b,
        |rem t| ≤ (5 * C₁ + 2 * B₃) * normC2r2 0 x * (meshStep n) ^ 4 := by
      intro t ht
      have ht_mem : t ∈ Icc a b := Ioo_subset_Icc_self ht
      have htm_le : |t - m| ≤ meshStep n := by
        rw [abs_le]; constructor <;> dsimp [m] <;> linarith [ht_mem.1, ht_mem.2, hba]
      have h_ig : ∀ w ∈ uIoc m t,
          |(t - w) * (g'' w - α m * iteratedDerivWithin 1 f unitIcc m * (w - m))| ≤
            meshStep n * ((5 * C₁ + 2 * B₃) * normC2r2 0 x * (meshStep n) ^ 2) := by
        intro w hw
        have hw_ab : w ∈ Icc a b := (uIcc_subset_Icc hm_mem ht_mem) (uIoc_subset_uIcc hw)
        have hw_icc : w ∈ unitIcc := subInterval_subset j hw_ab
        have hwm_le : |w - m| ≤ meshStep n := by
          rw [abs_le]; constructor <;> dsimp [m] <;> linarith [hw_ab.1, hw_ab.2, hba]
        have htw_le : |t - w| ≤ meshStep n := by
          rw [abs_le]; constructor <;> linarith [ht_mem.1, ht_mem.2, hw_ab.1, hw_ab.2, hba]
        have hα_diff : |α w - α m| ≤ 4 * C₁ * meshStep n := by
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := α) (f' := iteratedDerivWithin 1 α unitIcc)
            (fun v hv ↦ by
              have hd := (hα_cd.differentiableOn one_ne_zero v hv).hasDerivWithinAt
              rwa [← iteratedDerivWithin_one] at hd)
            (fun v hv ↦ by rw [Real.norm_eq_abs]; exact hα_bd1 v hv)
            convex_unitIcc hm_icc hw_icc
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          exact hmv.trans (mul_le_mul_of_nonneg_left hwm_le (by positivity))
        have hf_diff1 : |f w - f m| ≤ normC2r2 0 x * meshStep n := by
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := f) (f' := iteratedDerivWithin 1 f unitIcc)
            (fun v hv ↦ by
              have hd := (hx.differentiableOn (by norm_num) v hv).hasDerivWithinAt
              rwa [← iteratedDerivWithin_one] at hd)
            (fun v hv ↦ by
              rw [Real.norm_eq_abs]
              exact abs_iteratedDerivWithin_le_normC2r2 (r := 0) hx (by omega) hv)
            convex_unitIcc hm_icc hw_icc
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          exact hmv.trans (mul_le_mul_of_nonneg_left hwm_le hNx)
        have hf_diff2 : |f w - f m - iteratedDerivWithin 1 f unitIcc m * (w - m)| ≤
            (1 / 2) * normC2r2 0 x * (meshStep n) ^ 2 := by
          have hf_ext_d1 : ∀ v : ℝ, HasDerivAt f_ext (iteratedDeriv 1 f_ext v) v := fun v ↦ by
            rw [iteratedDeriv_one]; exact (hf_ext_cd.differentiable (by norm_num) v).hasDerivAt
          have hf_ext_d2 : ∀ v : ℝ,
              HasDerivAt (iteratedDeriv 1 f_ext) (iteratedDeriv 2 f_ext v) v := fun v ↦ by
            have hd := (hf_ext_cd.differentiable_iteratedDeriv 1 (by norm_num) v).hasDerivAt
            rwa [← congrFun (iteratedDeriv_succ (n := 1) (f := f_ext)) v] at hd
          have hf_ftc : ∫ v in m..w, (iteratedDeriv 1 f_ext v - iteratedDeriv 1 f_ext m) =
              f w - f m - iteratedDerivWithin 1 f unitIcc m * (w - m) := by
            have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun v _ ↦ (hf_ext_d1 v).fun_sub
                (((hasDerivAt_id v).const_mul (iteratedDeriv 1 f_ext m)).congr_deriv (mul_one _)))
              (((hf_ext_cd.continuous_iteratedDeriv 1 (by norm_num)).sub
                continuous_const).intervalIntegrable m w)
            dsimp only [id_eq] at h
            rw [h, hf_ext_eq w hw_icc, hf_ext_eq m hm_icc,
              hf_ext_iter 1 (Nat.le_succ 1) m hm_icc]
            dsimp only [f]; ring
          have hd1_lip : ∀ v ∈ uIcc m w,
              |iteratedDeriv 1 f_ext v - iteratedDeriv 1 f_ext m| ≤ normC2r2 0 x * |v - m| := by
            intro v hv
            have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := iteratedDeriv 1 f_ext) (f' := iteratedDeriv 2 f_ext)
              (fun s _ ↦ (hf_ext_d2 s).hasDerivWithinAt)
              (fun s hs_icc ↦ by
                rw [Real.norm_eq_abs, hf_ext_iter 2 le_rfl s hs_icc]
                exact abs_iteratedDerivWithin_le_normC2r2 (r := 0) hx le_rfl hs_icc)
              convex_unitIcc hm_icc ((uIcc_subset_Icc hm_icc hw_icc) hv)
            rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          have hint_abs : |∫ v in m..w, (iteratedDeriv 1 f_ext v - iteratedDeriv 1 f_ext m)| ≤
              (1 / 2) * normC2r2 0 x * (w - m) ^ 2 := by
            rcases le_total m w with hmw | hwm
            · rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le hmw]
              have hint_rhs : IntervalIntegrable (fun v ↦ normC2r2 0 x * (v - m)) volume m w :=
                (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable m w
              have hle_int := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hmw).mp hint_rhs)
                ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun v hv ↦ by
                  dsimp only
                  rw [Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hv.1.le)]
                  exact hd1_lip v (uIcc_of_le hmw ▸ Ioc_subset_Icc_self hv)))
              have hval_rhs : ∫ v in m..w, normC2r2 0 x * (v - m) =
                  (1 / 2) * normC2r2 0 x * (w - m) ^ 2 := by
                have hd_sq : ∀ v ∈ uIcc m w, HasDerivAt
                    (fun s ↦ (1 / 2) * normC2r2 0 x * (s - m) ^ 2)
                    (normC2r2 0 x * (v - m)) v := fun v _ ↦ by
                  have hp : HasDerivAt (fun s : ℝ ↦ (s - m) ^ 2) (2 * (v - m) ^ 1) v :=
                    (((hasDerivAt_id v).fun_sub (hasDerivAt_const v m)).fun_pow 2).congr_deriv
                      (by simp only [id_eq]; ring)
                  exact (hp.const_mul ((1 / 2) * normC2r2 0 x)).congr_deriv (by ring)
                exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sq hint_rhs).trans
                  (by ring)
              rw [intervalIntegral.integral_of_le hmw] at hval_rhs
              exact (norm_integral_le_integral_norm _).trans (hle_int.trans_eq hval_rhs)
            · rw [intervalIntegral.integral_symm w m, abs_neg, ← Real.norm_eq_abs,
                intervalIntegral.integral_of_le hwm]
              have hint_rhs : IntervalIntegrable (fun v ↦ normC2r2 0 x * (m - v)) volume w m :=
                (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable w m
              have hle_int := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hwm).mp hint_rhs)
                ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun v hv ↦ by
                  dsimp only
                  rw [Real.norm_eq_abs, show m - v = |v - m| from
                    (by rw [abs_of_nonpos (sub_nonpos.mpr hv.2), neg_sub])]
                  exact hd1_lip v (((uIcc_comm m w).trans (uIcc_of_le hwm)) ▸
                    Ioc_subset_Icc_self hv)))
              have hval_rhs : ∫ v in w..m, normC2r2 0 x * (m - v) =
                  (1 / 2) * normC2r2 0 x * (w - m) ^ 2 := by
                have hd_sq : ∀ v ∈ uIcc w m, HasDerivAt
                    (fun s ↦ -((1 / 2) * normC2r2 0 x * (m - s) ^ 2))
                    (normC2r2 0 x * (m - v)) v := fun v _ ↦ by
                  have hp : HasDerivAt (fun s : ℝ ↦ (m - s) ^ 2) (2 * (m - v) ^ 1 * (0 - 1)) v :=
                    (((hasDerivAt_const v m).fun_sub (hasDerivAt_id v)).fun_pow 2).congr_deriv
                      (by simp only [id_eq]; ring)
                  exact (hp.const_mul ((1 / 2) * normC2r2 0 x)).neg.congr_deriv (by ring)
                exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sq hint_rhs).trans
                  (by ring)
              rw [intervalIntegral.integral_of_le hwm] at hval_rhs
              exact (norm_integral_le_integral_norm _).trans (hle_int.trans_eq hval_rhs)
          rw [← hf_ftc]
          refine hint_abs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwm_le 2
        rw [abs_mul]
        have h_inner : |g'' w - α m * iteratedDerivWithin 1 f unitIcc m * (w - m)| ≤
            (5 * C₁ + 2 * B₃) * normC2r2 0 x * (meshStep n) ^ 2 := by
          rw [show g'' w - α m * iteratedDerivWithin 1 f unitIcc m * (w - m) =
              (α w - α m) * (f w - f m) +
              α m * (f w - f m - iteratedDerivWithin 1 f unitIcc m * (w - m)) + g₂ w by
            dsimp [g'']; ring]
          have t1 : |(α w - α m) * (f w - f m)| ≤ 4 * C₁ * normC2r2 0 x * (meshStep n) ^ 2 := by
            rw [abs_mul]
            exact (mul_le_mul hα_diff hf_diff1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have t2 : |α m * (f w - f m - iteratedDerivWithin 1 f unitIcc m * (w - m))| ≤
              C₁ * normC2r2 0 x * (meshStep n) ^ 2 := by
            rw [abs_mul]
            exact (mul_le_mul (hα_bd0 m hm_icc) hf_diff2 (abs_nonneg _) (by positivity)).trans_eq
              (by ring)
          have t3 := hg₂_bd w hw_icc
          exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
        exact mul_le_mul htw_le h_inner (abs_nonneg _) hh
      dsimp only [rem]; rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const h_ig).trans ?_
      calc meshStep n * ((5 * C₁ + 2 * B₃) * normC2r2 0 x * (meshStep n) ^ 2) * |t - m|
          ≤ meshStep n * ((5 * C₁ + 2 * B₃) * normC2r2 0 x * (meshStep n) ^ 2) * meshStep n :=
            mul_le_mul_of_nonneg_left htm_le (by positivity)
        _ = (5 * C₁ + 2 * B₃) * normC2r2 0 x * (meshStep n) ^ 4 := by ring
    let rem_c : ℝ → ℝ := fun t ↦ (g t - g m) - c₁ * (t - m) - c₃ * (t - m) ^ 3
    have hint_t1 : IntervalIntegrable (fun t ↦ κ_s t * (t - m)) volume a b :=
      (hκ_cont.mul (continuous_id.sub continuous_const).continuousOn).intervalIntegrable_of_Icc
        hab.le
    have hint_t3 : IntervalIntegrable (fun t ↦ κ_s t * (t - m) ^ 3) volume a b :=
      (hκ_cont.mul
        ((continuous_id.sub continuous_const).pow 3).continuousOn).intervalIntegrable_of_Icc
        hab.le
    have hint_rem : IntervalIntegrable (fun t ↦ κ_s t * rem_c t) volume a b :=
      (hκ_cont.mul ((((z.continuous.comp continuous_projIcc).continuousOn.mono
          (subInterval_subset j)).sub continuousOn_const).sub
        (continuousOn_const.mul (continuous_id.sub continuous_const).continuousOn) |>.sub
        (continuousOn_const.mul
          ((continuous_id.sub continuous_const).pow 3).continuousOn))).intervalIntegrable_of_Icc
        hab.le
    have hsplit_ab : (∫ t in a..b, κ_s t * (g t - g m)) =
        c₁ * (∫ t in a..b, κ_s t * (t - m)) + c₃ * (∫ t in a..b, κ_s t * (t - m) ^ 3) +
        (∫ t in a..b, κ_s t * rem_c t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint_t1.const_mul c₁) (hint_t3.const_mul c₃),
        ← intervalIntegral.integral_add
          ((hint_t1.const_mul c₁).add (hint_t3.const_mul c₃)) hint_rem]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [rem_c]; ring
    have hodd1 : (∫ t in a..b, t - m) = 0 := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun t ↦ t - m) (a + b) (a := a) (b := b)
      rw [add_sub_cancel_left, add_sub_cancel_right] at hsub
      have hneg : ∀ t : ℝ, (a + b - t) - m = -(t - m) := fun t ↦ by dsimp only [m]; ring
      simp_rw [hneg, intervalIntegral.integral_neg] at hsub; linarith
    have hodd3 : (∫ t in a..b, (t - m) ^ 3) = 0 := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun t ↦ (t - m) ^ 3) (a + b)
        (a := a) (b := b)
      rw [add_sub_cancel_left, add_sub_cancel_right] at hsub
      have hneg : ∀ t : ℝ, ((a + b - t) - m) ^ 3 = -((t - m) ^ 3) := fun t ↦ by
        dsimp only [m]; ring
      simp_rw [hneg, intervalIntegral.integral_neg] at hsub; linarith
    have hint1_bd : |∫ t in a..b, κ_s t * (t - m)| ≤ C₁ * (meshStep n) ^ 3 := by
      have hsub : (∫ t in a..b, κ_s t * (t - m)) = ∫ t in a..b, (κ_s t - κ_s m) * (t - m) := by
        have hint_m : IntervalIntegrable (fun t ↦ κ_s m * (t - m)) volume a b :=
          (by fun_prop : Continuous fun t ↦ κ_s m * (t - m)).intervalIntegrable a b
        have h0 : (∫ t in a..b, κ_s m * (t - m)) = 0 := by
          rw [intervalIntegral.integral_const_mul, hodd1, mul_zero]
        rw [← sub_zero (∫ t in a..b, κ_s t * (t - m)), ← h0,
          ← intervalIntegral.integral_sub hint_t1 hint_m]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hsub, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * (meshStep n) ^ 2) fun t ht ↦ ?_).trans ?_
      · rw [uIoc_of_le hab.le] at ht; have ht_icc := Ioc_subset_Icc_self ht
        have htm_le : |t - m| ≤ meshStep n := by
          rw [abs_le]; constructor <;> dsimp [m] <;> linarith [ht_icc.1, ht_icc.2, hba]
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hκ_diff_m t ht_icc) htm_le (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      · rw [hba, abs_of_pos (meshStep_pos hn)]
        exact le_of_eq (by ring)
    have hint3_bd : |∫ t in a..b, κ_s t * (t - m) ^ 3| ≤ C₁ * (meshStep n) ^ 5 := by
      have hsub : (∫ t in a..b, κ_s t * (t - m) ^ 3) =
          ∫ t in a..b, (κ_s t - κ_s m) * (t - m) ^ 3 := by
        have hint_m : IntervalIntegrable (fun t ↦ κ_s m * (t - m) ^ 3) volume a b :=
          (by fun_prop : Continuous fun t ↦ κ_s m * (t - m) ^ 3).intervalIntegrable a b
        have h0 : (∫ t in a..b, κ_s m * (t - m) ^ 3) = 0 := by
          rw [intervalIntegral.integral_const_mul, hodd3, mul_zero]
        rw [← sub_zero (∫ t in a..b, κ_s t * (t - m) ^ 3), ← h0,
          ← intervalIntegral.integral_sub hint_t3 hint_m]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hsub, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * (meshStep n) ^ 4) fun t ht ↦ ?_).trans ?_
      · rw [uIoc_of_le hab.le] at ht; have ht_icc := Ioc_subset_Icc_self ht
        have htm_le : |t - m| ≤ meshStep n := by
          rw [abs_le]; constructor <;> dsimp [m] <;> linarith [ht_icc.1, ht_icc.2, hba]
        have htm3 : |(t - m) ^ 3| ≤ (meshStep n) ^ 3 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) htm_le 3
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hκ_diff_m t ht_icc) htm3 (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      · rw [hba, abs_of_pos (meshStep_pos hn)]
        exact le_of_eq (by ring)
    have hrem_int_bd : |∫ t in a..b, κ_s t * rem_c t| ≤
        C₁ * (5 * C₁ + 2 * B₃) * normC2r2 0 x * (meshStep n) ^ 5 := by
      rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le hab.le]
      have hne_b : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ b} = 0)
      have hae : ∀ᵐ t ∂volume.restrict (Ioc a b),
          ‖κ_s t * rem_c t‖ ≤ C₁ * ((5 * C₁ + 2 * B₃) * normC2r2 0 x * (meshStep n) ^ 4) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          (ae_restrict_iff' measurableSet_Ioc).mpr (hne_b.mono fun _ ht _ ↦ ht)] with t ht htb
        have ht_oo : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
        rw [Real.norm_eq_abs, abs_mul,
          show rem_c t = rem t by dsimp only [rem_c]; rw [htaylor_id t ht_oo]; ring]
        exact mul_le_mul (hκ_bd t (Ioc_subset_Icc_self ht)) (hrem_bd t ht_oo) (abs_nonneg _) hC₁
      refine (norm_integral_le_of_norm_le
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hae).trans ?_
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul, hba]
      exact le_of_eq (by ring)
    have hc1_bd : |c₁| ≤ 2 * C₁ * normC2r2 0 x * (meshStep n) ^ 2 := hg'_bd m hm_icc
    have hc3_bd : |c₃| ≤ (1 / 3) * C₁ * normC2r2 0 x := by
      dsimp only [c₃]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 6)]
      have hf1_bd := abs_iteratedDerivWithin_le_normC2r2 (r := 0) hx (q := 1) (by norm_num) hm_icc
      calc (1 / 6 : ℝ) * (|α m| * |iteratedDerivWithin 1 f unitIcc m|)
          ≤ (1 / 6 : ℝ) * ((2 * C₁) * normC2r2 0 x) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hα_bd0 m hm_icc) hf1_bd (abs_nonneg _) (by positivity)) (by positivity)
        _ = (1 / 3) * C₁ * normC2r2 0 x := by ring
    rw [hsplit_ab]
    have ht1 : |c₁ * ∫ t in a..b, κ_s t * (t - m)| ≤
        2 * C₁ ^ 2 * normC2r2 0 x * (meshStep n) ^ 5 := by
      rw [abs_mul]
      exact (mul_le_mul hc1_bd hint1_bd (abs_nonneg _) (by positivity)).trans_eq
        (by rw [show (5 : ℕ) = 2 + 3 by omega, pow_add]; ring)
    have ht2 : |c₃ * ∫ t in a..b, κ_s t * (t - m) ^ 3| ≤
        (1 / 3) * C₁ ^ 2 * normC2r2 0 x * (meshStep n) ^ 5 := by
      rw [abs_mul]
      exact (mul_le_mul hc3_bd hint3_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by linarith [ht1, ht2, hrem_int_bd])
  have herase_le : (∑ j ∈ Finset.univ.erase i, |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      greensPiecewiseKernel κ₁ κ₂ s t * (g t - interpProjFun n 0 hn g t)|) ≤
      (2 * C₁ ^ 2 + (1 / 3) * C₁ ^ 2 + C₁ * (5 * C₁ + 2 * B₃)) *
        normC2r2 0 x * (meshStep n) ^ 4 := by
    refine (Finset.sum_le_sum fun j hj ↦ h_off j (Finset.ne_of_mem_erase hj)).trans ?_
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hcard : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hn_mul : (n : ℝ) * meshStep n = 1 := by
      rw [meshStep_def]; exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))
    calc ((n - 1 : ℕ) : ℝ) *
          ((2 * C₁ ^ 2 + (1 / 3) * C₁ ^ 2 + C₁ * (5 * C₁ + 2 * B₃)) *
            normC2r2 0 x * (meshStep n) ^ 5)
        ≤ (n : ℝ) *
            ((2 * C₁ ^ 2 + (1 / 3) * C₁ ^ 2 + C₁ * (5 * C₁ + 2 * B₃)) *
              normC2r2 0 x * (meshStep n) ^ 5) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((n : ℝ) * meshStep n) *
            ((2 * C₁ ^ 2 + (1 / 3) * C₁ ^ 2 + C₁ * (5 * C₁ + 2 * B₃)) *
              normC2r2 0 x * (meshStep n) ^ 4) := by ring
      _ = (2 * C₁ ^ 2 + (1 / 3) * C₁ ^ 2 + C₁ * (5 * C₁ + 2 * B₃)) *
            normC2r2 0 x * (meshStep n) ^ 4 := by
          rw [hn_mul, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hnn : 0 ≤ normC2r2 0 x * (meshStep n) ^ 4 := by positivity
  calc |∫ t in gridPt n i.1..gridPt n (i.1 + 1),
          greensPiecewiseKernel κ₁ κ₂ s t * (g t - interpProjFun n 0 hn g t)| +
        ∑ j ∈ Finset.univ.erase i, |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
          greensPiecewiseKernel κ₁ κ₂ s t * (g t - interpProjFun n 0 hn g t)|
      ≤ (2 * C₄ * C₁ ^ 2 + (2 * C₁ ^ 2 + (1 / 3) * C₁ ^ 2 + C₁ * (5 * C₁ + 2 * B₃))) *
          (normC2r2 0 x * (meshStep n) ^ 4) := by
        linarith [h_diag, herase_le]
    _ ≤ C_tot * (normC2r2 0 x * (meshStep n) ^ 4) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) hnn
    _ = C_tot * normC2r2 0 x * (meshStep n) ^ 4 := by ring
end Papers.arxiv_2602_16191

end
