module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Papers.arxiv_2603_06019.Defs
public import Papers.arxiv_2603_06019.SpanRigidity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Reflection Symmetry (`t ↦ 1 - t`) of `L^1([0, 1])` Maximizers

Extracts the reflection symmetry proof for `arXiv:2603.06019` (`Theorem 1.1`, lines 337, 974–975):
precomposition `q^*(t) = q(1 - t)` preserves the `L^1([0, 1])` norm and `potEigSum`, forcing
the unique maximizer `\check{q}_r \in S_1[r]` (and its piecewise smooth representative `M.qCont`
and eigenpair `(M.y, M.z)` with node `M.τ = 1 / 2`) to be symmetric about `t = 1 / 2`.

## Main declarations

* `Papers.arxiv_2603_06019.measurePreserving_reflect_Icc`: `t ↦ 1 - t` preserves Lebesgue
  measure on `[0, 1]`.
* `Papers.arxiv_2603_06019.reflectLp1`: reflection operator `q ↦ (t ↦ q(1 - t))` on `L^1([0, 1])`.
* `Papers.arxiv_2603_06019.reflectLp1_def`, `Papers.arxiv_2603_06019.coeFn_reflectLp1`,
  `Papers.arxiv_2603_06019.norm_reflectLp1`, `Papers.arxiv_2603_06019.reflectLp1_involutive`.
* `Papers.arxiv_2603_06019.potEigSum_reflectLp1`: `potEigSum (reflectLp1 q) = potEigSum q`.
* `Papers.arxiv_2603_06019.maximizer_symmetric`: `reflectLp1 q = q` for maximizers on `S_1[r]`.
* `Papers.arxiv_2603_06019.limitingMaximizer_qCont_symmetric`: `M.τ = 1 / 2` and pointwise
  symmetry of `M.y`, `M.z`, and `M.qCont` about `t = 1 / 2`.

## Source correspondence

* `sum-max-v1.tex`: Theorem 1.1 (`\label{M21}`, line 337) and
  Proof of Theorem 1.1 (lines 974–975).

## Formalization notes

None.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2603_06019

public section

noncomputable section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private instance instIsProbabilityMeasureIccRefl :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-! ### Reflection Symmetry (`t ↦ 1 - t`) on `L^1([0, 1])` -/

/-- The involution `t ↦ 1 - t` preserves Lebesgue measure restricted to `[0, 1]`. -/
theorem measurePreserving_reflect_Icc :
    MeasurePreserving (fun t : ℝ ↦ 1 - t)
      (volume.restrict (Icc (0 : ℝ) 1)) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ -t + 1) volume volume :=
    (measurePreserving_add_right volume (1 : ℝ)).comp
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving
  have heq_fn : (fun t : ℝ ↦ 1 - t) = fun t : ℝ ↦ -t + 1 := by ext t; ring
  have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Icc (0 : ℝ) 1 = Icc 0 1 := by
    ext t; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hres := (heq_fn ▸ hmp).restrict_preimage (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  rwa [hpre] at hres

/-- Reflection operator `(reflectLp1 q)(t) = q(1 - t)` on `L^1([0, 1])`
(`sum-max-v1.tex`, line 974). -/
def reflectLp1 (q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
  Lp.compMeasurePreserving (fun t : ℝ ↦ 1 - t) measurePreserving_reflect_Icc q

/-- Definitional unfolding of `reflectLp1`. -/
theorem reflectLp1_def (q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    reflectLp1 q = Lp.compMeasurePreserving (fun t : ℝ ↦ 1 - t) measurePreserving_reflect_Icc q :=
  by unfold reflectLp1; rfl

/-- Almost-everywhere evaluation of `reflectLp1 q`. -/
theorem coeFn_reflectLp1 (q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    (reflectLp1 q : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ (q : ℝ → ℝ) (1 - t) :=
  Lp.coeFn_compMeasurePreserving q measurePreserving_reflect_Icc

/-- `reflectLp1` is an `L^1([0, 1])` isometry. -/
@[simp]
theorem norm_reflectLp1 (q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖reflectLp1 q‖ = ‖q‖ :=
  Lp.norm_compMeasurePreserving q measurePreserving_reflect_Icc

/-- `reflectLp1` is an involution on `L^1([0, 1])`. -/
@[simp]
theorem reflectLp1_involutive (q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    reflectLp1 (reflectLp1 q) = q := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectLp1 (reflectLp1 q),
    measurePreserving_reflect_Icc.quasiMeasurePreserving.ae (coeFn_reflectLp1 q)] with t h1 h2
  rw [h1, h2]; ring_nf

private lemma reflect_mdeSol_lp1 (q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    {lam z₀ : ℝ} {y dy : ℝ → ℝ}
    (hsol : ODE.IsMeasureDiffEqSol 0 1
      (radonMeasureOfLp (reflectLp1 q) + lam • ODE.lebesgueIcc 0 1) 0 y dy 0 z₀)
    (hy0 : y 0 = 0) (hy1 : y 1 = 0) :
    ∃ u_ref : H10Main,
      (∀ t : Icc (0 : ℝ) 1, ODE.h10RepL zero_lt_one u_ref t = y (1 - t.1)) ∧
      ∀ w : H10Main, ODE.sturmForm zero_lt_one (radonMeasureOfLp q) u_ref w =
        lam * ⟪TauCeti.W1p0.valueL u_ref, TauCeti.W1p0.valueL w⟫_ℝ := by
  let μ_star := radonMeasureOfLp (reflectLp1 q)
  let μ := radonMeasureOfLp q
  have hy_c := hsol.continuousOn_y
  have hdy_rep : ∀ u ∈ Icc (0 : ℝ) 1,
      dy u = z₀ - ∫ r in (0 : ℝ)..u, ((reflectLp1 q : ℝ → ℝ) r + lam) * y r := fun u hu ↦ by
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · simp [hsol.2.2.2.1]
    · have h1 := hsol.dy_eq ⟨hu_pos, hu.2⟩
      have hm : ODE.mdeIntegral (μ_star + lam • ODE.lebesgueIcc 0 1) y (Icc 0 u) =
          ∫ r in (0 : ℝ)..u, ((reflectLp1 q : ℝ → ℝ) r + lam) * y r := by
        dsimp only [μ_star]
        rw [ODE.mdeIntegral_add _ _ hy_c measurableSet_Icc, ODE.mdeIntegral_smul,
          radonMeasureOfLp_def,
          ODE.mdeIntegral_radonSignedMeasureOfIntegrable (integrableOn_of_lp (reflectLp1 q))
            hy_c measurableSet_Icc,
          ODE.lebesgueIcc_def,
          ODE.mdeIntegral_radonSignedMeasureOfIntegrable _ hy_c measurableSet_Icc,
          inter_eq_right.mpr (Icc_subset_Icc_right hu.2),
          integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hu_pos.le,
          ← intervalIntegral.integral_of_le hu_pos.le]
        simp only [one_mul]
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add
            (((integrableOn_of_lp (reflectLp1 q)).mul_continuousOn hy_c isCompact_Icc).mono_set
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)) |>
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hu_pos.le).mpr)
            (((hy_c.const_mul lam).mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc
              (μ := volume) hu_pos.le)]
        exact intervalIntegral.integral_congr fun r _ ↦ by ring
      change dy u = z₀ - _ + ∫ r in (0 : ℝ)..u, (0 : ℝ) at h1
      rw [hm, intervalIntegral.integral_zero, add_zero] at h1
      exact h1
  let y_ref : ℝ → ℝ := fun t ↦ y (1 - t)
  let dy_ref : ℝ → ℝ := fun t ↦ -dy (1 - t)
  have hy_ref_c : ContinuousOn y_ref (Icc (0 : ℝ) 1) :=
    hy_c.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hdy_ii : IntervalIntegrable dy volume 0 1 := by
    have hq_ii : IntervalIntegrable (fun r ↦ ((reflectLp1 q : ℝ → ℝ) r + lam) * y r) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        ((((integrableOn_of_lp (reflectLp1 q)).add
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := lam))).mul_continuousOn
            hy_c isCompact_Icc).mono_set Ioo_subset_Icc_self)
    have hprim_c := intervalIntegral.continuousOn_primitive_interval' hq_ii
      (by rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one)
    rw [uIcc_of_le zero_le_one] at hprim_c
    exact ((continuousOn_const.sub hprim_c).congr hdy_rep).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hsol_ref : ODE.IsMeasureDiffEqSol 0 1 (μ + lam • ODE.lebesgueIcc 0 1)
      0 y_ref dy_ref 0 (-dy 1) := by
    refine ⟨hy_ref_c, IntervalIntegrable.zero, fun t ht ↦ ?_, by simp [dy_ref], fun t ht ↦ ?_⟩
    · have h1m : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hy_1 : y 1 = ∫ u in (0 : ℝ)..1, dy u := by
        simpa using hsol.y_eq (right_mem_Icc.mpr zero_le_one)
      have hy_1t : y (1 - t) = ∫ u in (0 : ℝ)..(1 - t), dy u := by simpa using hsol.y_eq h1m
      have hadj := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1 - t) (c := 1)
        (hdy_ii.mono_set (by
          rw [uIcc_of_le h1m.1, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right h1m.2))
        (hdy_ii.mono_set (by
          rw [uIcc_of_le h1m.2, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left h1m.1))
      have hcomp : ∫ s in (0 : ℝ)..t, dy_ref s = -(∫ u in (1 - t)..1, dy u) := by
        dsimp [dy_ref]
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left (f := dy) 1,
          sub_zero]
      dsimp [y_ref]
      linarith [hy1, hy_1, hy_1t, hadj, hcomp]
    · have h1m : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1.le]⟩
      have hdy1 := hdy_rep 1 (right_mem_Icc.mpr zero_le_one)
      have hdy1t := hdy_rep (1 - t) h1m
      have hq_ii : IntervalIntegrable (fun r ↦ ((reflectLp1 q : ℝ → ℝ) r + lam) * y r) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
          ((((integrableOn_of_lp (reflectLp1 q)).add
            (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
              (C := lam))).mul_continuousOn hy_c isCompact_Icc).mono_set Ioo_subset_Icc_self)
      have hadj := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1 - t) (c := 1)
        (hq_ii.mono_set (by
          rw [uIcc_of_le h1m.1, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right h1m.2))
        (hq_ii.mono_set (by
          rw [uIcc_of_le h1m.2, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left h1m.1))
      have hm_ref : ODE.mdeIntegral (μ + lam • ODE.lebesgueIcc 0 1) y_ref (Icc 0 t) =
          ∫ s in (0 : ℝ)..t, ((q : ℝ → ℝ) s + lam) * y (1 - s) := by
        dsimp only [μ]
        rw [ODE.mdeIntegral_add _ _ hy_ref_c measurableSet_Icc, ODE.mdeIntegral_smul,
          radonMeasureOfLp_def,
          ODE.mdeIntegral_radonSignedMeasureOfIntegrable (integrableOn_of_lp q)
            hy_ref_c measurableSet_Icc,
          ODE.lebesgueIcc_def,
          ODE.mdeIntegral_radonSignedMeasureOfIntegrable _ hy_ref_c measurableSet_Icc,
          inter_eq_right.mpr (Icc_subset_Icc_right ht.2),
          integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le ht.1.le,
          ← intervalIntegral.integral_of_le ht.1.le]
        simp only [one_mul]
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add
            (((integrableOn_of_lp q).mul_continuousOn hy_ref_c isCompact_Icc).mono_set
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) |>
              (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr)
            (((hy_ref_c.const_mul lam).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
              (μ := volume) ht.1.le)]
        exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [y_ref]; ring
      have hchg : ∫ u in (1 - t)..1, ((reflectLp1 q : ℝ → ℝ) u + lam) * y u =
          ∫ s in (0 : ℝ)..t, ((q : ℝ → ℝ) s + lam) * y (1 - s) := by
        have hcongr_u : ∫ u in (1 - t)..1, ((reflectLp1 q : ℝ → ℝ) u + lam) * y u =
            ∫ u in (1 - t)..1, ((q : ℝ → ℝ) (1 - u) + lam) * y u := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le h1m.2]
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (coeFn_reflectLp1 q)] with u hu hm
          rw [hu ⟨h1m.1.trans hm.1.le, hm.2⟩]
        have hcomp := intervalIntegral.integral_comp_sub_left
          (f := fun u ↦ ((q : ℝ → ℝ) (1 - u) + lam) * y u) (a := 0) (b := t) 1
        rw [sub_zero] at hcomp
        rw [hcongr_u, ← hcomp]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [show (1 : ℝ) - (1 - s) = s by ring]
      dsimp [dy_ref]
      change -dy (1 - t) = -dy 1 - _ + ∫ r in (0 : ℝ)..t, (0 : ℝ)
      rw [hm_ref, intervalIntegral.integral_zero, add_zero, ← hchg]
      linarith [hdy1, hdy1t, hadj]
  obtain ⟨u_ref, hu_rep, hw_form⟩ := ODE.sturmForm_eq_zero_of_isMeasureDiffEqSol zero_lt_one
    hsol_ref (by dsimp [y_ref]; rw [sub_self, hy0])
  refine ⟨u_ref, hu_rep, fun w ↦ ?_⟩
  have h1 := hw_form w
  rw [ODE.sturmForm_add_smul_lebesgueIcc] at h1
  linarith

private lemma inner_valueL_reflect_eq {u₁ u₂ u₁_ref u₂_ref : H10Main}
    (h1 : ∀ t : Icc (0 : ℝ) 1, ODE.h10RepL zero_lt_one u₁_ref t =
      ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one (1 - t.1)))
    (h2 : ∀ t : Icc (0 : ℝ) 1, ODE.h10RepL zero_lt_one u₂_ref t =
      ODE.h10RepL zero_lt_one u₂ (Set.projIcc 0 1 zero_le_one (1 - t.1))) :
    ⟪TauCeti.W1p0.valueL u₁_ref, TauCeti.W1p0.valueL u₂_ref⟫_ℝ =
      ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL u₂⟫_ℝ := by
  rw [ODE.inner_valueL_eq_intervalIntegral_h10RepL zero_lt_one,
    ODE.inner_valueL_eq_intervalIntegral_h10RepL zero_lt_one]
  let f : ℝ → ℝ := fun s ↦
    ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one s) *
      ODE.h10RepL zero_lt_one u₂ (Set.projIcc 0 1 zero_le_one s)
  have hcongr : EqOn (fun t ↦
      ODE.h10RepL zero_lt_one u₁_ref (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one u₂_ref (Set.projIcc 0 1 zero_le_one t))
      (fun t ↦ f (1 - t)) (uIcc 0 1) := fun t ht ↦ by
    dsimp only
    rw [uIcc_of_le zero_le_one] at ht
    rw [Set.projIcc_of_mem zero_le_one ht, h1 ⟨t, ht⟩, h2 ⟨t, ht⟩]
  rw [intervalIntegral.integral_congr hcongr]
  simpa [f] using intervalIntegral.integral_comp_sub_left (f := f) (a := 0) (b := 1) 1

private lemma potEigSum_le_reflectLp1 (q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    potEigSum q ≤ potEigSum (reflectLp1 q) := by
  obtain ⟨u, v, hu_norm, hv_norm, horth0, hu_eig, hv_eig⟩ :=
    exists_orthoEigenpair_mde (radonMeasureOfLp (reflectLp1 q))
  let lam₀ := ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp (reflectLp1 q)) 0
  let lam₁ := ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp (reflectLp1 q)) 1
  obtain ⟨z₀_u, dy_u, hsol_u, _, _⟩ :=
    (ODE.sturmForm_eigenvalue_iff_isMeasureDiffEqSol zero_lt_one
      (radonMeasureOfLp (reflectLp1 q)) lam₀ u).mp hu_eig
  obtain ⟨z₀_v, dy_v, hsol_v, _, _⟩ :=
    (ODE.sturmForm_eigenvalue_iff_isMeasureDiffEqSol zero_lt_one
      (radonMeasureOfLp (reflectLp1 q)) lam₁ v).mp hv_eig
  obtain ⟨u_ref, hu_rep, hu_eig_ref⟩ := reflect_mdeSol_lp1 q hsol_u
    (by rw [Set.projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one), ODE.h10RepL_left])
    (by rw [Set.projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one), ODE.h10RepL_right])
  obtain ⟨v_ref, hv_rep, hv_eig_ref⟩ := reflect_mdeSol_lp1 q hsol_v
    (by rw [Set.projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one), ODE.h10RepL_left])
    (by rw [Set.projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one), ODE.h10RepL_right])
  have hu_norm_ref : ‖TauCeti.W1p0.valueL u_ref‖ = 1 := by
    have hsq : ‖TauCeti.W1p0.valueL u_ref‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_valueL_reflect_eq hu_rep hu_rep,
        real_inner_self_eq_norm_sq, hu_norm, one_pow]
    nlinarith [norm_nonneg (TauCeti.W1p0.valueL u_ref)]
  have hv_norm_ref : ‖TauCeti.W1p0.valueL v_ref‖ = 1 := by
    have hsq : ‖TauCeti.W1p0.valueL v_ref‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_valueL_reflect_eq hv_rep hv_rep,
        real_inner_self_eq_norm_sq, hv_norm, one_pow]
    nlinarith [norm_nonneg (TauCeti.W1p0.valueL v_ref)]
  have horth : ⟪TauCeti.W1p0.valueL u_ref, TauCeti.W1p0.valueL v_ref⟫_ℝ = 0 := by
    rw [inner_valueL_reflect_eq hu_rep hv_rep, horth0]
  have hky := ODE.mdeEigenvalue_zero_add_one_le zero_lt_one (radonMeasureOfLp q)
    hu_norm_ref hv_norm_ref horth
  have hbu := hu_eig_ref u_ref
  rw [real_inner_self_eq_norm_sq, hu_norm_ref, one_pow, mul_one] at hbu
  have hbv := hv_eig_ref v_ref
  rw [real_inner_self_eq_norm_sq, hv_norm_ref, one_pow, mul_one] at hbv
  rw [potEigSum_of_one_le, potEigSum_of_one_le, mdeEigSum_def, mdeEigSum_def]
  linarith [hky, hbu, hbv]

/-- Reflection invariance `potEigSum (reflectLp1 q) = potEigSum q` (`sum-max-v1.tex`, line 974). -/
theorem potEigSum_reflectLp1 (q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    potEigSum (reflectLp1 q) = potEigSum q :=
  le_antisymm
    (by simpa only [reflectLp1_involutive] using potEigSum_le_reflectLp1 (reflectLp1 q))
    (potEigSum_le_reflectLp1 q)

/-- **Reflection symmetry of the `L^1([0, 1])` maximizer** (`sum-max-v1.tex`, lines 337, 974–975):
any maximizing potential `q ∈ S_1[r]` (`r > 0`) satisfies `reflectLp1 q = q`. -/
theorem maximizer_symmetric {r : ℝ} (hr : 0 < r)
    {q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))}
    (hq_sph : q ∈ lpSphere 1 r) (hq_max : potEigSum q = maxEigSumL1 r) :
    reflectLp1 q = q :=
  eq_of_maximizer_eigSumL1 hr
    (by rw [mem_lpSphere_iff, norm_reflectLp1]; exact mem_lpSphere_iff.mp hq_sph)
    (by rw [potEigSum_reflectLp1, hq_max]) hq_sph hq_max

/-- **Pointwise symmetry of `M.y`, `M.z`, `M.τ`, and `M.qCont`** (`sum-max-v1.tex`, lines 974–975):
for any `M : LimitingMaximizer r`, the node of `M.z` lies at `M.τ = 1 / 2`, `M.y` is even about
`1 / 2`, `M.z` is odd about `1 / 2`, and `M.qCont (1 - t) = M.qCont t` for all `t ∈ [0, 1]`. -/
theorem limitingMaximizer_qCont_symmetric {r : ℝ} (M : LimitingMaximizer r) :
    M.τ = 1 / 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        M.y (1 - t) = M.y t ∧ M.z (1 - t) = -M.z t ∧ M.qCont (1 - t) = M.qCont t := by
  have href_q : reflectLp1 M.q = M.q := maximizer_symmetric M.hr M.hq_sph M.hq_max
  have hμ_star : M.μ = radonMeasureOfLp (reflectLp1 M.q) := by rw [href_q, M.hμ_eq]
  obtain ⟨u_y, hu_y_rep, hu_y_form⟩ :=
    ODE.sturmForm_eq_zero_of_isMeasureDiffEqSol zero_lt_one M.hy_mde M.hy_bc1
  have hu_y_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one M.μ u_y w =
      M.ξ * ⟪TauCeti.W1p0.valueL u_y, TauCeti.W1p0.valueL w⟫_ℝ := fun w ↦ by
    have h1 := hu_y_form w; rw [ODE.sturmForm_add_smul_lebesgueIcc] at h1; linarith
  have hy_mde_star : ODE.IsMeasureDiffEqSol 0 1
      (radonMeasureOfLp (reflectLp1 M.q) + M.ξ • ODE.lebesgueIcc 0 1) 0 M.y M.dy 0 M.a := by
    rw [← hμ_star]; exact M.hy_mde
  obtain ⟨u_y_ref, hu_y_ref_rep, hu_y_ref_eig0⟩ :=
    reflect_mdeSol_lp1 M.q hy_mde_star M.hy_bc0 M.hy_bc1
  have hu_y_ref_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one M.μ u_y_ref w =
      M.ξ * ⟪TauCeti.W1p0.valueL u_y_ref, TauCeti.W1p0.valueL w⟫_ℝ := fun w ↦ by
    rw [M.hμ_eq]; exact hu_y_ref_eig0 w
  have hu_y_ne : u_y ≠ 0 := fun h0 ↦ by
    have h1 := hu_y_rep ⟨1 / 2, by norm_num, by norm_num⟩
    rw [h0, map_zero, ContinuousMap.zero_apply] at h1
    linarith [M.hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩]
  obtain ⟨cy, hcy⟩ := Submodule.mem_span_singleton.mp
    (ODE.mde_eigenspace_le_span zero_lt_one M.μ M.ξ hu_y_ne hu_y_eig hu_y_ref_eig)
  have hy_sc : ∀ t ∈ Icc (0 : ℝ) 1, M.y (1 - t) = cy * M.y t := fun t ht ↦ by
    have h := congrArg (fun w ↦ ODE.h10RepL zero_lt_one w ⟨t, ht⟩) hcy
    simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hu_y_rep, hu_y_ref_rep] at h
    exact h.symm
  have hcy_one : cy = 1 := by
    have h1 := hy_sc (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at h1
    have hpos := M.hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩
    nlinarith
  have hy_symm : ∀ t ∈ Icc (0 : ℝ) 1, M.y (1 - t) = M.y t := fun t ht ↦ by
    rw [hy_sc t ht, hcy_one, one_mul]
  obtain ⟨u_z, hu_z_rep, hu_z_form⟩ :=
    ODE.sturmForm_eq_zero_of_isMeasureDiffEqSol zero_lt_one M.hz_mde M.hz_bc1
  have hu_z_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one M.μ u_z w =
      M.η * ⟪TauCeti.W1p0.valueL u_z, TauCeti.W1p0.valueL w⟫_ℝ := fun w ↦ by
    have h1 := hu_z_form w; rw [ODE.sturmForm_add_smul_lebesgueIcc] at h1; linarith
  have hz_mde_star : ODE.IsMeasureDiffEqSol 0 1
      (radonMeasureOfLp (reflectLp1 M.q) + M.η • ODE.lebesgueIcc 0 1) 0 M.z M.dz 0 M.b := by
    rw [← hμ_star]; exact M.hz_mde
  obtain ⟨u_z_ref, hu_z_ref_rep, hu_z_ref_eig0⟩ :=
    reflect_mdeSol_lp1 M.q hz_mde_star M.hz_bc0 M.hz_bc1
  have hu_z_ref_eig : ∀ w : H10Main, ODE.sturmForm zero_lt_one M.μ u_z_ref w =
      M.η * ⟪TauCeti.W1p0.valueL u_z_ref, TauCeti.W1p0.valueL w⟫_ℝ := fun w ↦ by
    rw [M.hμ_eq]; exact hu_z_ref_eig0 w
  have ht₀_mem : M.τ / 2 ∈ Ioo (0 : ℝ) M.τ := ⟨by linarith [M.hτ_mem.1], by linarith [M.hτ_mem.1]⟩
  have ht₀_icc : M.τ / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨ht₀_mem.1.le, ht₀_mem.2.le.trans M.hτ_mem.2.le⟩
  have hu_z_ne : u_z ≠ 0 := fun h0 ↦ by
    have h1 := hu_z_rep ⟨M.τ / 2, ht₀_icc⟩
    rw [h0, map_zero, ContinuousMap.zero_apply] at h1
    linarith [M.hz_pos (M.τ / 2) ht₀_mem]
  obtain ⟨cz, hcz⟩ := Submodule.mem_span_singleton.mp
    (ODE.mde_eigenspace_le_span zero_lt_one M.μ M.η hu_z_ne hu_z_eig hu_z_ref_eig)
  have hz_sc : ∀ t ∈ Icc (0 : ℝ) 1, M.z (1 - t) = cz * M.z t := fun t ht ↦ by
    have h := congrArg (fun w ↦ ODE.h10RepL zero_lt_one w ⟨t, ht⟩) hcz
    simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hu_z_rep, hu_z_ref_rep] at h
    exact h.symm
  have hcz_sq : cz ^ 2 = 1 := by
    have h1 := hz_sc (M.τ / 2) ht₀_icc
    have h2 := hz_sc (1 - M.τ / 2) ⟨by linarith [ht₀_icc.2], by linarith [ht₀_icc.1]⟩
    rw [show (1 : ℝ) - (1 - M.τ / 2) = M.τ / 2 by ring, h1] at h2
    have hpos := M.hz_pos (M.τ / 2) ht₀_mem
    exact mul_right_cancel₀ hpos.ne' (by linear_combination -h2)
  have hτ_half : M.τ = 1 / 2 := by
    have hz_1mτ : M.z (1 - M.τ) = 0 := by
      rw [hz_sc M.τ (Ioo_subset_Icc_self M.hτ_mem), M.hz_τ, mul_zero]
    rcases lt_trichotomy (1 - M.τ) M.τ with hlt | heq | hgt
    · exfalso; linarith [M.hz_pos (1 - M.τ) ⟨by linarith [M.hτ_mem.2], hlt⟩, hz_1mτ]
    · linarith
    · exfalso; linarith [M.hz_neg (1 - M.τ) ⟨hgt, by linarith [M.hτ_mem.1]⟩, hz_1mτ]
  have hcz_neg_one : cz = -1 := by
    have hpos_q : 0 < M.z (1 / 4) := M.hz_pos (1 / 4) ⟨by norm_num, by linarith [hτ_half]⟩
    have hneg_q : M.z (3 / 4) < 0 := M.hz_neg (3 / 4) ⟨by linarith [hτ_half], by norm_num⟩
    have hrel := hz_sc (1 / 4) ⟨by norm_num, by norm_num⟩
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by ring] at hrel
    rcases sq_eq_one_iff.mp hcz_sq with rfl | rfl
    · exfalso; linarith
    · rfl
  have hz_symm : ∀ t ∈ Icc (0 : ℝ) 1, M.z (1 - t) = -M.z t := fun t ht ↦ by
    rw [hz_sc t ht, hcz_neg_one, neg_one_mul]
  refine ⟨hτ_half, fun t ht ↦ ⟨hy_symm t ht, hz_symm t ht, ?_⟩⟩
  have h1m : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [M.hq_formula (1 - t) h1m, M.hq_formula t ht, hy_symm t ht, hz_symm t ht, neg_sq]

end

end

end Papers.arxiv_2603_06019
