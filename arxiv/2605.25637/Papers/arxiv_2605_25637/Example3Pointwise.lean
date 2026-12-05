module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.MainTheorem

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Kalyabin Pointwise Inequality (`ρ = δ(x - a)`)

This module formalizes the pointwise Kalyabin estimate for `u(a)` on `H^k_0(0, 1)` using the 1D
Boggio Green kernel `boggioGreenKernel`.

## Main declarations

* `Papers.arxiv_2605_25637.boggioGreenKernel_inH1k0`: `x ↦ G_k(x, a)` belongs to `H^k_0(0, 1)`.
* `Papers.arxiv_2605_25637.boggioGreenKernel_self`: diagonal value
  `G_k(a, a) = (a(1 - a))^{2k - 1} / ((2k - 1)((k - 1)!)^2)`.
* `Papers.arxiv_2605_25637.example3_kalyabin_pointwise`: sharp pointwise bound
  `|u(a)| ≤ √((a(1 - a))^{2k - 1} / ((2k - 1)((k - 1)!)^2)) * ‖u^{(k)}‖_{L^2}` for all
  `u ∈ H^k_0(0, 1)`, saturated by `x ↦ G_k(x, a)`.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 1, Example 3 (lines 228–232), establishing the sharp pointwise constant and
    extremizer `x ↦ boggioGreenKernel k x a`.

## Formalization Notes

* None in this module (the closed-form piecewise polynomial expression printed on lines 234–242 of
  `Final_arxiv_valid.tex` is verified and corrected in `Example3Boggio.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff Polynomial

private lemma zero_le_one_ex3 : (0 : ℝ) ≤ 1 := zero_le_one

private lemma zero_mem_uIcc_ex3 : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_ex3]
  exact left_mem_Icc.mpr zero_le_one_ex3

private lemma mem_uIcc_ex3 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_ex3]
  exact hx

private lemma poly_contDiff_ex3 (P : ℝ[X]) (n : ℕ∞ω) :
    ContDiff ℝ n (fun x => P.eval x) := by
  have heq : (fun x => P.eval x) =
      fun x => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i := by
    ext x
    exact Polynomial.eval_eq_sum_range (p := P) x
  rw [heq]
  fun_prop

private noncomputable def boggioPiecewiseDeriv (k : ℕ) (a : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if x ≤ a then iteratedDeriv j (fun t => (boggioLeftPoly k a).eval t) x
  else iteratedDeriv j (fun t => (boggioRightPoly k a).eval t) x

private lemma boggioPiecewiseDeriv_continuous {k : ℕ} (hk : 1 ≤ k) (a : ℝ) {j : ℕ}
    (hj : j < 2 * k - 1) : Continuous (boggioPiecewiseDeriv k a j) := by
  unfold boggioPiecewiseDeriv
  refine Continuous.if_le
    (ContDiff.continuous_iteratedDeriv' j (poly_contDiff_ex3 (boggioLeftPoly k a) j))
    (ContDiff.continuous_iteratedDeriv' j (poly_contDiff_ex3 (boggioRightPoly k a) j))
    continuous_id continuous_const fun x hx => ?_
  subst hx
  have hjump := iteratedDeriv_boggioLeft_sub_right_at hk hj.le x
  have hne : j ≠ 2 * k - 1 := hj.ne
  simp only [hne, ↓reduceIte] at hjump
  exact sub_eq_zero.mp hjump

private lemma boggioPiecewiseDeriv_eq_integral {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) {j : ℕ} (hj : j < k) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    boggioPiecewiseDeriv k a j y =
      ∫ t in (0 : ℝ)..y, boggioPiecewiseDeriv k a (j + 1) t := by
  have hj_lt : j < 2 * k - 1 := by omega
  have hPL_cd : ContDiff ℝ (j + 1 : ℕ) (fun t => (boggioLeftPoly k a).eval t) :=
    poly_contDiff_ex3 (boggioLeftPoly k a) (j + 1 : ℕ)
  have hPR_cd : ContDiff ℝ (j + 1 : ℕ) (fun t => (boggioRightPoly k a).eval t) :=
    poly_contDiff_ex3 (boggioRightPoly k a) (j + 1 : ℕ)
  have hdL : ∀ t, HasDerivAt (iteratedDeriv j (fun s => (boggioLeftPoly k a).eval s))
      (iteratedDeriv (j + 1) (fun s => (boggioLeftPoly k a).eval s) t) t := fun t => by
    rw [iteratedDeriv_succ]
    exact ((ContDiff.differentiable_iteratedDeriv' j hPL_cd) t).hasDerivAt
  have hdR : ∀ t, HasDerivAt (iteratedDeriv j (fun s => (boggioRightPoly k a).eval s))
      (iteratedDeriv (j + 1) (fun s => (boggioRightPoly k a).eval s) t) t := fun t => by
    rw [iteratedDeriv_succ]
    exact ((ContDiff.differentiable_iteratedDeriv' j hPR_cd) t).hasDerivAt
  have hcontL : Continuous (iteratedDeriv (j + 1) (fun s => (boggioLeftPoly k a).eval s)) :=
    ContDiff.continuous_iteratedDeriv' (j + 1) hPL_cd
  have hcontR : Continuous (iteratedDeriv (j + 1) (fun s => (boggioRightPoly k a).eval s)) :=
    ContDiff.continuous_iteratedDeriv' (j + 1) hPR_cd
  by_cases hya : y ≤ a
  · have hcongr : ∀ t ∈ uIcc (0 : ℝ) y, boggioPiecewiseDeriv k a (j + 1) t =
        iteratedDeriv (j + 1) (fun s => (boggioLeftPoly k a).eval s) t := fun t ht => by
      rw [uIcc_of_le hy.1] at ht
      simp [boggioPiecewiseDeriv, ht.2.trans hya]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdL t)
        (hcontL.intervalIntegrable 0 y),
      iteratedDeriv_boggioLeftPoly_zero hj a, sub_zero]
    simp [boggioPiecewiseDeriv, hya]
  · have hay : a < y := lt_of_not_ge hya
    have h0a_int : IntervalIntegrable (boggioPiecewiseDeriv k a (j + 1)) volume 0 a := by
      refine (hcontL.intervalIntegrable 0 a).congr fun t ht => ?_
      rw [uIoc_of_le ha.1.le] at ht
      simp [boggioPiecewiseDeriv, ht.2]
    have hay_int : IntervalIntegrable (boggioPiecewiseDeriv k a (j + 1)) volume a y := by
      refine (hcontR.intervalIntegrable a y).congr fun t ht => ?_
      rw [uIoc_of_le hay.le] at ht
      have hgt : ¬ (t ≤ a) := not_le.mpr ht.1
      simp [boggioPiecewiseDeriv, hgt]
    have hL_int : ∫ t in (0 : ℝ)..a, boggioPiecewiseDeriv k a (j + 1) t =
        iteratedDeriv j (fun s => (boggioLeftPoly k a).eval s) a := by
      have hc : ∫ t in (0 : ℝ)..a, boggioPiecewiseDeriv k a (j + 1) t =
          ∫ t in (0 : ℝ)..a, iteratedDeriv (j + 1) (fun s => (boggioLeftPoly k a).eval s) t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le ha.1.le] at ht
          simp [boggioPiecewiseDeriv, ht.2]
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdL t)
        (hcontL.intervalIntegrable 0 a), iteratedDeriv_boggioLeftPoly_zero hj a, sub_zero]
    have hR_int : ∫ t in a..y, boggioPiecewiseDeriv k a (j + 1) t =
        iteratedDeriv j (fun s => (boggioRightPoly k a).eval s) y -
          iteratedDeriv j (fun s => (boggioRightPoly k a).eval s) a := by
      have hc : ∫ t in a..y, boggioPiecewiseDeriv k a (j + 1) t =
          ∫ t in a..y, iteratedDeriv (j + 1) (fun s => (boggioRightPoly k a).eval s) t := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [uIoc_of_le hay.le] at ht
        simp [boggioPiecewiseDeriv, not_le.mpr ht.1]
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdR t)
        (hcontR.intervalIntegrable a y)]
    have hmatch : iteratedDeriv j (fun s => (boggioLeftPoly k a).eval s) a =
        iteratedDeriv j (fun s => (boggioRightPoly k a).eval s) a := by
      have hjump := iteratedDeriv_boggioLeft_sub_right_at hk hj_lt.le a
      simp only [hj_lt.ne, ↓reduceIte] at hjump
      exact sub_eq_zero.mp hjump
    rw [← intervalIntegral.integral_add_adjacent_intervals h0a_int hay_int, hL_int, hR_int,
      hmatch, add_sub_cancel]
    simp [boggioPiecewiseDeriv, hya]

private lemma boggioGreenKernel_iteratedDerivWithin_lower {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∀ j < k, EqOn (iteratedDerivWithin j (fun x => boggioGreenKernel k x a) (Icc (0 : ℝ) 1))
      (boggioPiecewiseDeriv k a j) (Icc (0 : ℝ) 1) := by
  intro j hj
  induction j with
  | zero =>
    intro x _
    rw [iteratedDerivWithin_zero]
    simp only [boggioGreenKernel_def, boggioPiecewiseDeriv, iteratedDeriv_zero]
    split_ifs
    · rw [← boggioLeftPoly_eval hk]
    · rw [← boggioRightPoly_eval hk]
  | succ j ih =>
    have hj_lt : j < k := Nat.lt_of_succ_lt hj
    have ihj := ih hj_lt
    have hcont_next : Continuous (boggioPiecewiseDeriv k a (j + 1)) :=
      boggioPiecewiseDeriv_continuous hk a (by omega)
    intro x hx
    have hderiv_at : HasDerivWithinAt (boggioPiecewiseDeriv k a j)
        (boggioPiecewiseDeriv k a (j + 1) x) (Icc (0 : ℝ) 1) x := by
      have hmeas : StronglyMeasurableAtFilter (boggioPiecewiseDeriv k a (j + 1))
          (𝓝 x) volume :=
        hcont_next.stronglyMeasurableAtFilter volume (𝓝 x)
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hcont_next.intervalIntegrable 0 x) hmeas hcont_next.continuousAt
      exact hd.hasDerivWithinAt.congr
        (fun y hy => boggioPiecewiseDeriv_eq_integral hk ha hj_lt y hy)
        (boggioPiecewiseDeriv_eq_integral hk ha hj_lt x hx)
    rw [iteratedDerivWithin_succ, derivWithin_congr ihj (ihj hx),
      hderiv_at.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]

private lemma boggioGreenKernel_iteratedDerivWithin_top_ae {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (_ha : a ∈ Ioo (0 : ℝ) 1) :
    iteratedDerivWithin k (fun x => boggioGreenKernel k x a) (Icc (0 : ℝ) 1)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] boggioPiecewiseDeriv k a k := by
  let w : ℝ → ℝ := fun x => boggioGreenKernel k x a
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [volume.ae_ne a] with x hxa hx
  rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hx]
  rcases lt_or_gt_of_ne hxa with hlt | hgt
  · have hnhds : w =ᶠ[𝓝 x] fun t => (boggioLeftPoly k a).eval t := by
      refine Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun t ht => ?_
      simp [w, boggioGreenKernel_def, ht.le, boggioLeftPoly_eval hk]
    rw [hnhds.iteratedDeriv_eq]
    simp [boggioPiecewiseDeriv, hlt.le]
  · have hnhds : w =ᶠ[𝓝 x] fun t => (boggioRightPoly k a).eval t := by
      refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun t ht => ?_
      simp [w, boggioGreenKernel_def, not_le.mpr ht, boggioRightPoly_eval hk]
    rw [hnhds.iteratedDeriv_eq]
    simp [boggioPiecewiseDeriv, not_le.mpr hgt]

/-- For `k ≥ 1` and `a ∈ (0, 1)`, `x ↦ boggioGreenKernel k x a` belongs to `H^k_0(0, 1)`. -/
theorem boggioGreenKernel_inH1k0 {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    InH1k0 k (fun x => boggioGreenKernel k x a) where
  hk := hk
  memLp_top := by
    have hcontL : Continuous (iteratedDeriv k (fun t => (boggioLeftPoly k a).eval t)) :=
      ContDiff.continuous_iteratedDeriv' k (poly_contDiff_ex3 (boggioLeftPoly k a) k)
    have hcontR : Continuous (iteratedDeriv k (fun t => (boggioRightPoly k a).eval t)) :=
      ContDiff.continuous_iteratedDeriv' k (poly_contDiff_ex3 (boggioRightPoly k a) k)
    obtain ⟨ML, hML⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontL.continuousOn
    obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontR.continuousOn
    have hmeas : AEStronglyMeasurable (boggioPiecewiseDeriv k a k)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Measurable.ite measurableSet_Iic hcontL.measurable hcontR.measurable).aestronglyMeasurable
    have hmem : MemLp (boggioPiecewiseDeriv k a k) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine MemLp.of_bound hmeas (max (max ML MR) 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx_icc := Ioo_subset_Icc_self hx
      rw [Real.norm_eq_abs]
      unfold boggioPiecewiseDeriv
      split_ifs
      · have h1 := hML x hx_icc
        rw [Real.norm_eq_abs] at h1
        exact h1.trans ((le_max_left ML MR).trans (le_max_left _ 0))
      · have h1 := hMR x hx_icc
        rw [Real.norm_eq_abs] at h1
        exact h1.trans ((le_max_right ML MR).trans (le_max_left _ 0))
    exact hmem.ae_eq (boggioGreenKernel_iteratedDerivWithin_top_ae hk ha).symm
  integral_iteratedDeriv j hj x hx := by
    rw [boggioGreenKernel_iteratedDerivWithin_lower hk ha j hj hx,
      boggioPiecewiseDeriv_eq_integral hk ha hj x hx]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hjk | hjk
    · subst hjk
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).mp
        (boggioGreenKernel_iteratedDerivWithin_top_ae hk ha)
      filter_upwards [hae, volume.ae_ne 0, volume.ae_ne 1] with t ht ht0 ht1 hmem
      rw [uIoc_of_le hx.1] at hmem
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hmem.1.le ht0.symm, lt_of_le_of_ne (hmem.2.trans hx.2) ht1⟩
      exact (ht ht_oo).symm
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx.1] at ht
      exact (boggioGreenKernel_iteratedDerivWithin_lower hk ha (j + 1) hjk
        ⟨ht.1, ht.2.trans hx.2⟩).symm
  right_zero j hj := by
    rw [boggioGreenKernel_iteratedDerivWithin_lower hk ha j hj
      (right_mem_Icc.mpr zero_le_one_ex3)]
    simp [boggioPiecewiseDeriv, not_le.mpr ha.2, iteratedDeriv_boggioRightPoly_one hj a]

private lemma inH1k0_integral_poly_ibp {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) (P : ℝ[X])
    (hdeg : P.natDegree ≤ 2 * k - 1) {c d : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hd : d ∈ Icc (0 : ℝ) 1) (hcd : c ≤ d) :
    ∫ x in c..d, iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
        iteratedDeriv k (fun t => P.eval t) x =
      ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r *
        (iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) d *
            iteratedDeriv (k + r) (fun t => P.eval t) d -
          iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) c *
            iteratedDeriv (k + r) (fun t => P.eval t) c) := by
  have hk1 : 1 ≤ k := hu.hk
  have hsub : uIcc c d ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc (mem_uIcc_ex3 hc) (mem_uIcc_ex3 hd)
  have hgen : ∀ m : ℕ, m ≤ k →
      ∫ x in c..d, iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
          iteratedDeriv k (fun t => P.eval t) x =
        (∑ r ∈ Finset.range m, (-1 : ℝ) ^ r *
          (iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) d *
              iteratedDeriv (k + r) (fun t => P.eval t) d -
            iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) c *
              iteratedDeriv (k + r) (fun t => P.eval t) c)) +
        (-1 : ℝ) ^ m * ∫ x in c..d,
          iteratedDerivWithin (k - m) u (Icc (0 : ℝ) 1) x *
            iteratedDeriv (k + m) (fun t => P.eval t) x := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have h_ih := ih (Nat.le_of_succ_le hm)
      have hkm_lt : k - 1 - m < k := by omega
      have hac_u : AbsolutelyContinuousOnInterval
          (iteratedDerivWithin (k - 1 - m) u (Icc (0 : ℝ) 1)) c d :=
        (hu.absolutelyContinuousOnInterval_iteratedDeriv hkm_lt).mono hsub
      have hac_P : AbsolutelyContinuousOnInterval
          (iteratedDeriv (k + m) (fun t => P.eval t)) c d := by
        rw [Polynomial.iteratedDeriv]
        exact (poly_contDiff_ex3 _ 1).contDiffOn.absolutelyContinuousOnInterval
      have hdu : ∀ᵐ x ∂volume, x ∈ uIoc c d →
          HasDerivAt (iteratedDerivWithin (k - 1 - m) u (Icc (0 : ℝ) 1))
            (iteratedDerivWithin (k - m) u (Icc (0 : ℝ) 1) x) x := by
        filter_upwards [hu.ae_hasDerivAt_iteratedDeriv hkm_lt] with x hx hmem
        rw [uIoc_of_le hcd] at hmem
        have hx01 : x ∈ uIoc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one_ex3]
          exact ⟨hc.1.trans_lt hmem.1, hmem.2.trans hd.2⟩
        have hord : k - 1 - m + 1 = k - m := by omega
        simpa only [hord] using hx hx01
      have hdP : ∀ᵐ x ∂volume, x ∈ uIoc c d →
          HasDerivAt (iteratedDeriv (k + m) (fun t => P.eval t))
            (iteratedDeriv (k + (m + 1)) (fun t => P.eval t) x) x :=
        Filter.Eventually.of_forall fun x _ => by
          rw [Polynomial.iteratedDeriv, Polynomial.iteratedDeriv,
            show k + (m + 1) = (k + m) + 1 by omega, Function.iterate_succ_apply']
          exact (Polynomial.derivative^[k + m] P).hasDerivAt x
      have hibp := hac_u.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hac_P hdu hdP
      have hswap : ∫ x in c..d, iteratedDerivWithin (k - m) u (Icc (0 : ℝ) 1) x *
            iteratedDeriv (k + m) (fun t => P.eval t) x =
          (iteratedDerivWithin (k - 1 - m) u (Icc (0 : ℝ) 1) d *
              iteratedDeriv (k + m) (fun t => P.eval t) d -
            iteratedDerivWithin (k - 1 - m) u (Icc (0 : ℝ) 1) c *
              iteratedDeriv (k + m) (fun t => P.eval t) c) -
          ∫ x in c..d, iteratedDerivWithin (k - (m + 1)) u (Icc (0 : ℝ) 1) x *
            iteratedDeriv (k + (m + 1)) (fun t => P.eval t) x := by
        rw [show k - (m + 1) = k - 1 - m by omega]
        linarith
      rw [h_ih, Finset.sum_range_succ, hswap, pow_succ]
      ring
  have hfull := hgen k le_rfl
  have hzero : ∫ x in c..d, iteratedDerivWithin (k - k) u (Icc (0 : ℝ) 1) x *
      iteratedDeriv (k + k) (fun t => P.eval t) x = 0 := by
    have hfn : (fun x => iteratedDerivWithin (k - k) u (Icc (0 : ℝ) 1) x *
        iteratedDeriv (k + k) (fun t => P.eval t) x) = fun _ => (0 : ℝ) := by
      ext x
      rw [Polynomial.iteratedDeriv,
        Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hdeg (by omega))]
      simp
    rw [hfn, intervalIntegral.integral_zero]
  rw [hzero, mul_zero, add_zero] at hfull
  exact hfull

private lemma kalyabin_reproducing_formula {k : ℕ} {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {u : ℝ → ℝ} (hu : InH1k0 k u) :
    u a = ∫ x in (0 : ℝ)..1,
      iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin k (fun t => boggioGreenKernel k t a) (Icc (0 : ℝ) 1) x := by
  have hk1 : 1 ≤ k := hu.hk
  have hw := boggioGreenKernel_inH1k0 hk1 ha
  have hprod_int : IntervalIntegrable (fun x =>
      iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin k (fun t => boggioGreenKernel k t a) (Icc (0 : ℝ) 1) x)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_ex3]
    exact hu.memLp_top.integrable_mul hw.memLp_top
  have h0a := hprod_int.mono_set (uIcc_subset_uIcc zero_mem_uIcc_ex3
    (mem_uIcc_ex3 (Ioo_subset_Icc_self ha)))
  have ha1 := hprod_int.mono_set (uIcc_subset_uIcc (mem_uIcc_ex3 (Ioo_subset_Icc_self ha))
    (mem_uIcc_ex3 (right_mem_Icc.mpr zero_le_one_ex3)))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals h0a ha1).symm
  have hae_top := (ae_restrict_iff' measurableSet_Ioo).mp
    (boggioGreenKernel_iteratedDerivWithin_top_ae hk1 ha)
  have hL : ∫ x in (0 : ℝ)..a, iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin k (fun t => boggioGreenKernel k t a) (Icc (0 : ℝ) 1) x =
      ∫ x in (0 : ℝ)..a, iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
        iteratedDeriv k (fun t => (boggioLeftPoly k a).eval t) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_top, volume.ae_ne 0, volume.ae_ne a] with x hx hx0 hxa hmem
    rw [uIoc_of_le ha.1.le] at hmem
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, hmem.2.trans_lt ha.2⟩
    rw [hx hx_oo]
    simp [boggioPiecewiseDeriv, hmem.2]
  have hR : ∫ x in a..1, iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin k (fun t => boggioGreenKernel k t a) (Icc (0 : ℝ) 1) x =
      ∫ x in a..1, iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
        iteratedDeriv k (fun t => (boggioRightPoly k a).eval t) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_top, volume.ae_ne 1] with x hx hx1 hmem
    rw [uIoc_of_le ha.2.le] at hmem
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha.1 hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
    rw [hx hx_oo]
    simp [boggioPiecewiseDeriv, not_le.mpr hmem.1]
  rw [hsplit, hL, hR,
    inH1k0_integral_poly_ibp hu (boggioLeftPoly k a) (boggioLeftPoly_natDegree_le k a)
      (left_mem_Icc.mpr zero_le_one_ex3) (Ioo_subset_Icc_self ha) ha.1.le,
    inH1k0_integral_poly_ibp hu (boggioRightPoly k a) (boggioRightPoly_natDegree_le k a)
      (Ioo_subset_Icc_self ha) (right_mem_Icc.mpr zero_le_one_ex3) ha.2.le,
    ← Finset.sum_add_distrib]
  have hterm : ∀ r ∈ Finset.range k,
      (-1 : ℝ) ^ r *
          (iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) a *
              iteratedDeriv (k + r) (fun t => (boggioLeftPoly k a).eval t) a -
            iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) 0 *
              iteratedDeriv (k + r) (fun t => (boggioLeftPoly k a).eval t) 0) +
        (-1 : ℝ) ^ r *
          (iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) 1 *
              iteratedDeriv (k + r) (fun t => (boggioRightPoly k a).eval t) 1 -
            iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) a *
              iteratedDeriv (k + r) (fun t => (boggioRightPoly k a).eval t) a) =
        if r = k - 1 then u a else 0 := fun r hr => by
    rw [Finset.mem_range] at hr
    have hbc0 := hu.left_zero (by omega : k - 1 - r < k)
    have hbc1 := hu.right_zero (k - 1 - r) (by omega : k - 1 - r < k)
    have hjump := iteratedDeriv_boggioLeft_sub_right_at hk1 (by omega : k + r ≤ 2 * k - 1) a
    rw [hbc0, hbc1, zero_mul, zero_mul, sub_zero, zero_sub]
    have halg : (-1 : ℝ) ^ r *
          (iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) a *
            iteratedDeriv (k + r) (fun t => (boggioLeftPoly k a).eval t) a) +
        (-1 : ℝ) ^ r *
          (-(iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) a *
            iteratedDeriv (k + r) (fun t => (boggioRightPoly k a).eval t) a)) =
        (-1 : ℝ) ^ r * iteratedDerivWithin (k - 1 - r) u (Icc (0 : ℝ) 1) a *
          (iteratedDeriv (k + r) (fun t => (boggioLeftPoly k a).eval t) a -
            iteratedDeriv (k + r) (fun t => (boggioRightPoly k a).eval t) a) := by ring
    rw [halg, hjump]
    by_cases hrk : r = k - 1
    · subst hrk
      have htop : k + (k - 1) = 2 * k - 1 := by omega
      simp only [htop, ↓reduceIte, Nat.sub_self, iteratedDerivWithin_zero]
      have hsign : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
        rw [← pow_add, show k - 1 + (k + 1) = 2 * k by omega, pow_mul]
        norm_num
      calc
        (-1 : ℝ) ^ (k - 1) * u a * (-1 : ℝ) ^ (k + 1)
          = ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k + 1)) * u a := by ring
        _ = u a := by rw [hsign, one_mul]
    · have hnot : k + r ≠ 2 * k - 1 := by omega
      simp only [hrk, hnot, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr (by omega : k - 1 < k), ↓reduceIte]

/-- Diagonal value of the Boggio Green kernel:
`G_k(a, a) = (a(1 - a))^{2k - 1} / ((2k - 1) ((k - 1)!)^2)`. -/
theorem boggioGreenKernel_self {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    boggioGreenKernel k a a =
      (a * (1 - a)) ^ (2 * k - 1) / (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) ^ 2) := by
  simp only [boggioGreenKernel_def, le_rfl, ↓reduceIte, boggioLeft_def]
  have heq : (fun t : ℝ => t ^ (k - 1) * (t + a - a) ^ (k - 1)) =
      fun t : ℝ => t ^ (2 * k - 2) := by
    ext t
    rw [add_sub_cancel_right, ← pow_add, show k - 1 + (k - 1) = 2 * k - 2 by omega]
  have hcast : ((2 * k - 2 : ℕ) : ℝ) + 1 = ((2 * k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * k - 2 + 1 = 2 * k - 1)
  rw [heq, integral_pow, zero_pow (by omega : 2 * k - 2 + 1 ≠ 0), sub_zero,
    show 2 * k - 2 + 1 = 2 * k - 1 by omega, hcast]
  ring

/-- Sharp pointwise Kalyabin inequality for `k ≥ 1` and `a ∈ (0, 1)`:
`w(x) = boggioGreenKernel k x a` belongs to `H^k_0(0, 1)` with `L^2` derivative energy
`∫_0^1 (w^{(k)}(x))^2 dx = boggioGreenKernel k a a`, every `u ∈ H^k_0(0, 1)` satisfies
`|u(a)| ≤ √((a(1 - a))^{2k - 1} / ((2k - 1)((k - 1)!)^2)) * (∫_0^1 (u^{(k)})^2)^{1/2}`, and
`w` achieves equality. -/
theorem example3_kalyabin_pointwise {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let w : ℝ → ℝ := fun x => boggioGreenKernel k x a
    InH1k0 k w ∧
      (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 =
        boggioGreenKernel k a a) ∧
      (∀ u : ℝ → ℝ, InH1k0 k u →
        |u a| ≤
          Real.sqrt ((a * (1 - a)) ^ (2 * k - 1) /
              (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) ^ 2)) *
            Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2)) ∧
      (|w a| =
        Real.sqrt ((a * (1 - a)) ^ (2 * k - 1) /
            (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) ^ 2)) *
          Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2)) := by
  intro w
  have hw := boggioGreenKernel_inH1k0 hk ha
  have henergy : ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 =
      boggioGreenKernel k a a := by
    have hrep := kalyabin_reproducing_formula ha hw
    simpa only [← sq] using hrep.symm
  have hdiag := boggioGreenKernel_self hk a
  have hdiag_nn : 0 ≤ boggioGreenKernel k a a :=
    boggioGreenKernel_nonneg hk (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self ha)
  refine ⟨hw, henergy, fun u hu => ?_, ?_⟩
  · rw [kalyabin_reproducing_formula ha hu]
    have hprod_int : IntervalIntegrable (fun x =>
        |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| *
          |iteratedDerivWithin k w (Icc (0 : ℝ) 1) x|) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_ex3]
      exact hu.memLp_top.abs.integrable_mul hw.memLp_top.abs
    have hcs1 : |∫ x in (0 : ℝ)..1,
          iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
            iteratedDerivWithin k w (Icc (0 : ℝ) 1) x| ≤
        ∫ x in (0 : ℝ)..1,
          |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| *
            |iteratedDerivWithin k w (Icc (0 : ℝ) 1) x| := by
      have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one_ex3
        (f := fun x => iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
          iteratedDerivWithin k w (Icc (0 : ℝ) 1) x)
      simpa only [abs_mul] using habs
    have hle_sq : ∫ x in (0 : ℝ)..1,
          |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| *
            |iteratedDerivWithin k w (Icc (0 : ℝ) 1) x| ≤
        Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2) := by
      have hnonneg : ∀ x,
          0 ≤ (Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2) *
              |iteratedDerivWithin k w (Icc (0 : ℝ) 1) x| -
            Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) t) ^ 2) *
              |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x|) ^ 2 := fun _ => sq_nonneg _
      have h_int_w := hw.intervalIntegrable_top_sq
      have h_int_u := hu.intervalIntegrable_top_sq
      let Su := ∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2
      let Sw := ∫ t in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) t) ^ 2
      have hSu_nn : 0 ≤ Su :=
        intervalIntegral.integral_nonneg zero_le_one_ex3 fun _ _ => sq_nonneg _
      have hSw_nn : 0 ≤ Sw :=
        intervalIntegral.integral_nonneg zero_le_one_ex3 fun _ _ => sq_nonneg _
      have hquad : 0 ≤ ∫ x in (0 : ℝ)..1,
          (Su * (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 +
            Sw * (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 -
            2 * Real.sqrt Su * Real.sqrt Sw *
              (|iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| *
                |iteratedDerivWithin k w (Icc (0 : ℝ) 1) x|)) := by
        refine intervalIntegral.integral_nonneg zero_le_one_ex3 fun x _ => ?_
        have hsq := hnonneg x
        have hlin : (Real.sqrt Su * |iteratedDerivWithin k w (Icc (0 : ℝ) 1) x| -
            Real.sqrt Sw * |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x|) ^ 2 =
            (Real.sqrt Su) ^ 2 * |iteratedDerivWithin k w (Icc (0 : ℝ) 1) x| ^ 2 +
              (Real.sqrt Sw) ^ 2 * |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| ^ 2 -
              2 * Real.sqrt Su * Real.sqrt Sw *
                (|iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| *
                  |iteratedDerivWithin k w (Icc (0 : ℝ) 1) x|) := by ring
        rw [hlin, Real.sq_sqrt hSu_nn, Real.sq_sqrt hSw_nn, sq_abs, sq_abs] at hsq
        exact hsq
      rw [intervalIntegral.integral_sub
          ((h_int_w.const_mul Su).add (h_int_u.const_mul Sw))
          (hprod_int.const_mul (2 * Real.sqrt Su * Real.sqrt Sw)),
        intervalIntegral.integral_add (h_int_w.const_mul Su) (h_int_u.const_mul Sw),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hquad
      change 0 ≤ Su * Sw + Sw * Su - 2 * Real.sqrt Su * Real.sqrt Sw * _ at hquad
      have hrw : Su * Sw + Sw * Su = 2 * (Real.sqrt Su * Real.sqrt Sw) *
          (Real.sqrt Su * Real.sqrt Sw) := by
        have : (Real.sqrt Su * Real.sqrt Sw) ^ 2 = Su * Sw := by
          rw [mul_pow, Real.sq_sqrt hSu_nn, Real.sq_sqrt hSw_nn]
        linarith
      by_cases h0 : Real.sqrt Su * Real.sqrt Sw = 0
      · rcases mul_eq_zero.mp h0 with hSu0 | hSw0
        · have hSu_z : Su = 0 := by
            have := congrArg (· ^ 2) hSu0
            simpa [Real.sq_sqrt hSu_nn] using this
          have h_ae : (fun x => |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| *
              |iteratedDerivWithin k w (Icc (0 : ℝ) 1) x|) =ᵐ[volume.restrict (Ioc 0 1)]
              fun _ => (0 : ℝ) := by
            have hnn_u : 0 ≤ᵐ[volume.restrict (Ioc 0 1)]
                fun x => (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 :=
              Filter.Eventually.of_forall fun _ => sq_nonneg _
            have hiu : IntegrableOn (fun x => (iteratedDerivWithin k u (Icc 0 1) x) ^ 2)
                (Ioc 0 1) volume :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_ex3).mp h_int_u
            have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_u hiu).mp
              (by rw [← intervalIntegral.integral_of_le zero_le_one_ex3]; exact hSu_z)
            filter_upwards [hae0] with x hx
            have hux : iteratedDerivWithin k u (Icc (0 : ℝ) 1) x = 0 :=
              sq_eq_zero_iff.mp hx
            simp [hux]
          rw [intervalIntegral.integral_of_le zero_le_one_ex3, integral_congr_ae h_ae,
            integral_zero]
          exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · have hSw_z : Sw = 0 := by
            have := congrArg (· ^ 2) hSw0
            simpa [Real.sq_sqrt hSw_nn] using this
          have h_ae : (fun x => |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| *
              |iteratedDerivWithin k w (Icc (0 : ℝ) 1) x|) =ᵐ[volume.restrict (Ioc 0 1)]
              fun _ => (0 : ℝ) := by
            have hnn_w : 0 ≤ᵐ[volume.restrict (Ioc 0 1)]
                fun x => (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 :=
              Filter.Eventually.of_forall fun _ => sq_nonneg _
            have hiw : IntegrableOn (fun x => (iteratedDerivWithin k w (Icc 0 1) x) ^ 2)
                (Ioc 0 1) volume :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_ex3).mp h_int_w
            have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_w hiw).mp
              (by rw [← intervalIntegral.integral_of_le zero_le_one_ex3]; exact hSw_z)
            filter_upwards [hae0] with x hx
            have hwx : iteratedDerivWithin k w (Icc (0 : ℝ) 1) x = 0 :=
              sq_eq_zero_iff.mp hx
            simp [hwx]
          rw [intervalIntegral.integral_of_le zero_le_one_ex3, integral_congr_ae h_ae,
            integral_zero]
          exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · have hpos_p : 0 < Real.sqrt Su * Real.sqrt Sw :=
          lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm h0)
        nlinarith
    calc
      |∫ x in (0 : ℝ)..1,
          iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
            iteratedDerivWithin k w (Icc (0 : ℝ) 1) x|
        ≤ Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) *
            Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2) :=
          hcs1.trans hle_sq
      _ = Real.sqrt ((a * (1 - a)) ^ (2 * k - 1) /
              (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) ^ 2)) *
            Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) := by
          rw [henergy, hdiag, mul_comm]
  · rw [henergy, ← hdiag, abs_of_nonneg hdiag_nn, Real.mul_self_sqrt hdiag_nn]

end Papers.arxiv_2605_25637
