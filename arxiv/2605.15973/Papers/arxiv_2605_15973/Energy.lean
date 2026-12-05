module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.ComplexOperator
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert

/-!
# Energy Dissipation and Spectral Half-Plane Bounds for the TMB Operator

Quadratic energy-dissipation identity (with the exact `1/2` boundary factors), dissipativity of
`tmbOperatorReal v R P`, compiling counterexample to the printed `\eqref{dEdt}` expression omitting
`1/2`, and the eigenvalue half-plane bounds `λ.re ≤ 0` and `λ.re < 0` (`arXiv:2605.15973`,
Section 2).

## Main declarations

* `re_inner_tmbOperatorComplex_self`, `inner_tmbOperatorReal_self`,
  `re_inner_tmbOperatorComplex_self_nonpos`, `inner_tmbOperatorReal_self_nonpos`,
  `isDissipative_tmbOperatorReal`, `exists_printed_dEdt_missing_half_ne`,
  `re_eigenvalue_le_zero`, `re_eigenvalue_lt_zero`, `real_eigenvalue_le_zero`,
  `real_eigenvalue_lt_zero`.

## Source correspondence

* Section 2, `\label{lem:dEdt}` part `(i)` and `\eqref{dEdt}`: `re_inner_tmbOperatorComplex_self`,
  `inner_tmbOperatorReal_self`, `isDissipative_tmbOperatorReal`,
  `exists_printed_dEdt_missing_half_ne`.
* Section 2, `\label{prop:Reneg}`: `re_eigenvalue_le_zero`, `re_eigenvalue_lt_zero`,
  `real_eigenvalue_le_zero`, `real_eigenvalue_lt_zero`.

## Formalization notes

* `\eqref{dEdt}` (lines 347–351 of `arXiv:2605.15973`) omits the factor `1/2` on all four boundary
  terms when expanding line 344. Both `re_inner_tmbOperatorComplex_self` and
  `inner_tmbOperatorReal_self` include the exact `1/2` factor, and
  `exists_printed_dEdt_missing_half_ne` refutes the printed equality without `1/2`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### Energy Dissipation, Boundary-Factor Counterexample, and Spectral Half-Plane Bounds -/

private lemma re_intervalIntegral_deriv_mul_star {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℂ}
    (hw : TauCeti.IsInH1Interval a b w) :
    (∫ t in a..b, deriv w t * star (w t)).re =
      (1 / 2 : ℝ) * (‖w b‖ ^ 2 - ‖w a‖ ^ 2) := by
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hab hw hw
  have hconj : ∫ t in a..b, w t * star (deriv w t) =
      star (∫ t in a..b, deriv w t * star (w t)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    simp only [Complex.star_def]
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp [mul_comm])
  have hre := congrArg Complex.re hibp
  rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re] at hre
  have hba : (w b * (starRingEnd ℂ) (w b) - w a * (starRingEnd ℂ) (w a)).re =
      ‖w b‖ ^ 2 - ‖w a‖ ^ 2 := by
    rw [Complex.sub_re]; simp only [Complex.mul_conj']; norm_cast
  have h2 : (∫ t in a..b, deriv w t * (starRingEnd ℂ) (w t)).re =
      (∫ t in a..b, deriv w t * star (w t)).re := rfl
  rw [h2, hba] at hre
  linarith

/-- Exact complex energy-dissipation identity with factor `1/2` on all four port-boundary terms. -/
theorem re_inner_tmbOperatorComplex_self {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (R P : ℝ)
    (u : (tmbOperatorComplex v R P).domain) :
    (⟪tmbOperatorComplex v R P u, (u : TMBComplexSpace)⟫_ℂ).re =
      -R * (∫ x in Set.Ioo (-2 : ℝ) 2,
          ‖(P : ℂ) * (u : TMBComplexSpace).fst x - (u : TMBComplexSpace).snd x‖ ^ 2)
        - (1 / 2 : ℝ) * (v 0 - v 1) * ‖cTraceRightComplex v u 0‖ ^ 2
        - (1 / 2 : ℝ) * (v 2 - v 3) * ‖cTraceRightComplex v u 2‖ ^ 2
        - (1 / 2 : ℝ) * (v 0 - v 3) *
            ‖cTraceLeftComplex v u 0‖ * ‖cTraceRightComplex v u 3‖
        - (1 / 2 : ℝ) * (v 2 - v 1) *
            ‖cTraceRightComplex v u 1‖ * ‖cTraceLeftComplex v u 2‖ := by
  have hint_inner : (⟪tmbOperatorComplex v R P u, (u : TMBComplexSpace)⟫_ℂ).re =
      ∫ x in Set.Ioo (-2 : ℝ) 2,
        ((tmbOperatorComplex v R P u).fst x * star ((u : TMBComplexSpace).fst x) +
         (tmbOperatorComplex v R P u).snd x * star ((u : TMBComplexSpace).snd x)).re := by
    rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    have hint : Integrable (fun a ↦
        ⟪(tmbOperatorComplex v R P u).fst a, (u : TMBComplexSpace).fst a⟫_ℂ +
        ⟪(tmbOperatorComplex v R P u).snd a, (u : TMBComplexSpace).snd a⟫_ℂ)
        (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
      (L2.integrable_inner _ _).add (L2.integrable_inner _ _)
    change Complex.reCLM (∫ a in Set.Ioo (-2 : ℝ) 2,
      (⟪(tmbOperatorComplex v R P u).fst a, (u : TMBComplexSpace).fst a⟫_ℂ +
       ⟪(tmbOperatorComplex v R P u).snd a, (u : TMBComplexSpace).snd a⟫_ℂ)) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.add_re, RCLike.inner_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.star_def]; ring
  have hint_int_lhs : IntegrableOn (fun x ↦
      ((tmbOperatorComplex v R P u).fst x * star ((u : TMBComplexSpace).fst x) +
       (tmbOperatorComplex v R P u).snd x * star ((u : TMBComplexSpace).snd x)).re)
      (Set.Ioo (-2 : ℝ) 2) volume := by
    refine (Complex.reCLM.integrable_comp
      ((L2.integrable_inner (tmbOperatorComplex v R P u).fst (u : TMBComplexSpace).fst).add
      (L2.integrable_inner (tmbOperatorComplex v R P u).snd (u : TMBComplexSpace).snd))).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.reCLM_apply, Pi.add_apply, RCLike.inner_apply, Complex.add_re,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def]; ring
  have hint_pq : IntegrableOn (fun x ↦
      ‖(P : ℂ) * (u : TMBComplexSpace).fst x - (u : TMBComplexSpace).snd x‖ ^ 2)
      (Set.Ioo (-2 : ℝ) 2) volume := by
    have hmem := ((Lp.memLp (u : TMBComplexSpace).fst).const_smul (P : ℂ)).sub
      (Lp.memLp (u : TMBComplexSpace).snd)
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  rw [hint_inner, integral_Ioo_eq_sum_zones _ hint_int_lhs,
    integral_Ioo_eq_sum_zones _ hint_pq]
  have hzone : ∀ i : Fin 4,
      (∫ x in zoneLeft i..zoneRight i,
        ((tmbOperatorComplex v R P u).fst x * star ((u : TMBComplexSpace).fst x) +
         (tmbOperatorComplex v R P u).snd x * star ((u : TMBComplexSpace).snd x)).re) =
      (1 / 2 : ℝ) * v i *
          (‖zonePieceComplex (cPieceComplex u) i (zoneLeft i)‖ ^ 2 -
            ‖zonePieceComplex (cPieceComplex u) i (zoneRight i)‖ ^ 2) +
        (1 / 2 : ℝ) *
          (‖zonePieceComplex (qPieceComplex u) i (zoneRight i)‖ ^ 2 -
            ‖zonePieceComplex (qPieceComplex u) i (zoneLeft i)‖ ^ 2) -
        R * ∫ x in zoneLeft i..zoneRight i,
          ‖(P : ℂ) * (u : TMBComplexSpace).fst x - (u : TMBComplexSpace).snd x‖ ^ 2 := by
    intro i
    let c := zonePieceComplex (cPieceComplex u) i
    let q := zonePieceComplex (qPieceComplex u) i
    have hc := zonePieceComplex_isInH1 (cPieceComplex u) i
    have hq := zonePieceComplex_isInH1 (qPieceComplex u) i
    have hca : ((u : TMBComplexSpace).fst : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] c :=
      zonePieceComplex_ae (cPieceComplex u) i
    have hqa : ((u : TMBComplexSpace).snd : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] q :=
      zonePieceComplex_ae (qPieceComplex u) i
    have hi_lhs : ∫ x in zoneLeft i..zoneRight i,
        ((tmbOperatorComplex v R P u).fst x * star ((u : TMBComplexSpace).fst x) +
         (tmbOperatorComplex v R P u).snd x * star ((u : TMBComplexSpace).snd x)).re =
        ∫ x in zoneLeft i..zoneRight i,
          (-v i * (deriv c x * star (c x)).re + (deriv q x * star (q x)).re -
            R * ‖(P : ℂ) * c x - q x‖ ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ x ∂volume, x ∈ Set.Ioo (zoneLeft i) (zoneRight i) →
          ((tmbOperatorComplex v R P u).fst x * star ((u : TMBComplexSpace).fst x) +
           (tmbOperatorComplex v R P u).snd x * star ((u : TMBComplexSpace).snd x)).re =
            -v i * (deriv c x * star (c x)).re + (deriv q x * star (q x)).re -
              R * ‖(P : ℂ) * c x - q x‖ ^ 2 := by
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
            (tmbOperatorComplex_apply_fst_ae_zone v R P u i),
          (ae_restrict_iff' measurableSet_Ioo).1 (tmbOperatorComplex_apply_snd_ae_zone v R P u i),
          (ae_restrict_iff' measurableSet_Ioo).1 hca,
          (ae_restrict_iff' measurableSet_Ioo).1 hqa] with x p1 p2 p3 p4 hx
        rw [p1 hx, p2 hx, p3 hx, p4 hx]
        have hreact : ((-(v i : ℂ) * deriv c x - ((R * P ^ 2 : ℝ) : ℂ) * c x +
            ((R * P : ℝ) : ℂ) * q x) * star (c x) +
            (deriv q x + ((R * P : ℝ) : ℂ) * c x - (R : ℂ) * q x) * star (q x)) =
            -(v i : ℂ) * (deriv c x * star (c x)) + (deriv q x * star (q x)) -
              (R : ℂ) * (((P : ℂ) * c x - q x) * star ((P : ℂ) * c x - q x)) := by
          simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
        rw [hreact, Complex.sub_re, Complex.add_re]
        have h1 : (-(v i : ℂ) * (deriv c x * star (c x))).re =
            -v i * (deriv c x * star (c x)).re := by
          rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]
        have h2 : ((R : ℂ) * (((P : ℂ) * c x - q x) * star ((P : ℂ) * c x - q x))).re =
            R * ‖(P : ℂ) * c x - q x‖ ^ 2 := by
          simp only [Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj']; norm_cast
        rw [h1, h2]
      filter_upwards [hae, volume.ae_ne (zoneRight i)] with x hx hne hxu
      rw [Set.uIoc_of_le (zoneLeft_lt_zoneRight i).le] at hxu
      exact hx ⟨hxu.1, lt_of_le_of_ne hxu.2 hne⟩
    have hi_pq : ∫ x in zoneLeft i..zoneRight i,
        ‖(P : ℂ) * (u : TMBComplexSpace).fst x - (u : TMBComplexSpace).snd x‖ ^ 2 =
        ∫ x in zoneLeft i..zoneRight i, ‖(P : ℂ) * c x - q x‖ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hca,
        (ae_restrict_iff' measurableSet_Ioo).1 hqa, volume.ae_ne (zoneRight i)]
        with x p1 p2 hne hxu
      rw [Set.uIoc_of_le (zoneLeft_lt_zoneRight i).le] at hxu
      have hx : x ∈ Set.Ioo (zoneLeft i) (zoneRight i) := ⟨hxu.1, lt_of_le_of_ne hxu.2 hne⟩
      rw [p1 hx, p2 hx]
    have hcd_int : IntervalIntegrable (fun x ↦ deriv c x * star (c x))
        volume (zoneLeft i) (zoneRight i) :=
      TauCeti.intervalIntegrable_mul_star_of_isInL2Interval (zoneLeft_lt_zoneRight i).le
        (TauCeti.isInL2Interval_iff.mpr hc.memLp_deriv) hc.isInL2Interval
    have hqd_int : IntervalIntegrable (fun x ↦ deriv q x * star (q x))
        volume (zoneLeft i) (zoneRight i) :=
      TauCeti.intervalIntegrable_mul_star_of_isInL2Interval (zoneLeft_lt_zoneRight i).le
        (TauCeti.isInL2Interval_iff.mpr hq.memLp_deriv) hq.isInL2Interval
    have hint_c : IntervalIntegrable (fun x ↦ -v i * (deriv c x * star (c x)).re)
        volume (zoneLeft i) (zoneRight i) :=
      IntervalIntegrable.const_mul
        ⟨Complex.reCLM.integrable_comp hcd_int.1, Complex.reCLM.integrable_comp hcd_int.2⟩ (-v i)
    have hint_q : IntervalIntegrable (fun x ↦ (deriv q x * star (q x)).re)
        volume (zoneLeft i) (zoneRight i) :=
      ⟨Complex.reCLM.integrable_comp hqd_int.1, Complex.reCLM.integrable_comp hqd_int.2⟩
    have hint_r : IntervalIntegrable (fun x ↦ R * ‖(P : ℂ) * c x - q x‖ ^ 2)
        volume (zoneLeft i) (zoneRight i) :=
      ContinuousOn.intervalIntegrable_of_Icc (zoneLeft_lt_zoneRight i).le <| by
        have hc0 := hc.continuousOn; have hq0 := hq.continuousOn; fun_prop
    rw [hi_lhs, hi_pq, intervalIntegral.integral_sub (hint_c.add hint_q) hint_r,
      intervalIntegral.integral_add hint_c hint_q, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hre_c : (∫ x in zoneLeft i..zoneRight i, (deriv c x * star (c x)).re) =
        (1 / 2 : ℝ) * (‖c (zoneRight i)‖ ^ 2 - ‖c (zoneLeft i)‖ ^ 2) := by
      change (∫ x in zoneLeft i..zoneRight i, Complex.reCLM (deriv c x * star (c x))) = _
      rw [Complex.reCLM.intervalIntegral_comp_comm hcd_int]
      exact re_intervalIntegral_deriv_mul_star (zoneLeft_lt_zoneRight i).le hc
    have hre_q : (∫ x in zoneLeft i..zoneRight i, (deriv q x * star (q x)).re) =
        (1 / 2 : ℝ) * (‖q (zoneRight i)‖ ^ 2 - ‖q (zoneLeft i)‖ ^ 2) := by
      change (∫ x in zoneLeft i..zoneRight i, Complex.reCLM (deriv q x * star (q x))) = _
      rw [Complex.reCLM.intervalIntegral_comp_comm hqd_int]
      exact re_intervalIntegral_deriv_mul_star (zoneLeft_lt_zoneRight i).le hq
    rw [hre_c, hre_q]; ring
  simp_rw [hzone]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Fin.sum_univ_four,
    Fin.sum_univ_four]
  have hq_eq : (1 / 2 : ℝ) *
      ((‖zonePieceComplex (qPieceComplex u) 0 (zoneRight 0)‖ ^ 2 -
          ‖zonePieceComplex (qPieceComplex u) 0 (zoneLeft 0)‖ ^ 2) +
        (‖zonePieceComplex (qPieceComplex u) 1 (zoneRight 1)‖ ^ 2 -
          ‖zonePieceComplex (qPieceComplex u) 1 (zoneLeft 1)‖ ^ 2) +
        (‖zonePieceComplex (qPieceComplex u) 2 (zoneRight 2)‖ ^ 2 -
          ‖zonePieceComplex (qPieceComplex u) 2 (zoneLeft 2)‖ ^ 2) +
        (‖zonePieceComplex (qPieceComplex u) 3 (zoneRight 3)‖ ^ 2 -
          ‖zonePieceComplex (qPieceComplex u) 3 (zoneLeft 3)‖ ^ 2)) = 0 := by
    change (1 / 2 : ℝ) * ((‖qTraceRightComplex v u 0‖ ^ 2 - ‖qTraceLeftComplex v u 0‖ ^ 2) +
      (‖qTraceRightComplex v u 1‖ ^ 2 - ‖qTraceLeftComplex v u 1‖ ^ 2) +
      (‖qTraceRightComplex v u 2‖ ^ 2 - ‖qTraceLeftComplex v u 2‖ ^ 2) +
      (‖qTraceRightComplex v u 3‖ ^ 2 - ‖qTraceLeftComplex v u 3‖ ^ 2)) = 0
    rw [qTraceRightComplex_eq_succ v u 0, qTraceRightComplex_eq_succ v u 1,
      qTraceRightComplex_eq_succ v u 2, qTraceRightComplex_eq_succ v u 3]
    simp only [Fin.reduceAdd]; ring
  rw [hq_eq, add_zero]
  have h03 : v 0 * ‖cTraceLeftComplex v u 0‖ = v 3 * ‖cTraceRightComplex v u 3‖ := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv 0), abs_of_pos (hv 3)]
      using congrArg norm (v_zero_mul_cTraceLeftComplex_zero v u)
  have h21 : v 2 * ‖cTraceLeftComplex v u 2‖ = v 1 * ‖cTraceRightComplex v u 1‖ := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv 2), abs_of_pos (hv 1)]
      using congrArg norm (v_two_mul_cTraceLeftComplex_two v u)
  have hbd03 : v 0 * ‖cTraceLeftComplex v u 0‖ ^ 2 - v 3 * ‖cTraceRightComplex v u 3‖ ^ 2 =
      -(v 0 - v 3) * ‖cTraceLeftComplex v u 0‖ * ‖cTraceRightComplex v u 3‖ := by
    linear_combination (‖cTraceLeftComplex v u 0‖ + ‖cTraceRightComplex v u 3‖) * h03
  have hbd21 : v 2 * ‖cTraceLeftComplex v u 2‖ ^ 2 - v 1 * ‖cTraceRightComplex v u 1‖ ^ 2 =
      -(v 2 - v 1) * ‖cTraceRightComplex v u 1‖ * ‖cTraceLeftComplex v u 2‖ := by
    linear_combination (‖cTraceLeftComplex v u 2‖ + ‖cTraceRightComplex v u 1‖) * h21
  rw [← Finset.mul_sum]
  change (1 / 2 : ℝ) * v 0 *
      (‖cTraceLeftComplex v u 0‖ ^ 2 - ‖cTraceRightComplex v u 0‖ ^ 2) +
    (1 / 2 : ℝ) * v 1 *
      (‖cTraceLeftComplex v u 1‖ ^ 2 - ‖cTraceRightComplex v u 1‖ ^ 2) +
    (1 / 2 : ℝ) * v 2 *
      (‖cTraceLeftComplex v u 2‖ ^ 2 - ‖cTraceRightComplex v u 2‖ ^ 2) +
    (1 / 2 : ℝ) * v 3 *
      (‖cTraceLeftComplex v u 3‖ ^ 2 - ‖cTraceRightComplex v u 3‖ ^ 2) - _ = _
  rw [← cTraceRightComplex_zero_eq v u, ← cTraceRightComplex_two_eq v u]
  linarith [hbd03, hbd21]

/-- Exact real energy-dissipation identity with factor `1/2` on all four port-boundary terms. -/
theorem inner_tmbOperatorReal_self {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (R P : ℝ)
    (u : (tmbOperatorReal v R P).domain) :
    ⟪tmbOperatorReal v R P u, (u : TMBRealSpace)⟫_ℝ =
      -R * (∫ x in Set.Ioo (-2 : ℝ) 2,
          (P * (u : TMBRealSpace).fst x - (u : TMBRealSpace).snd x) ^ 2)
        - (1 / 2 : ℝ) * (v 0 - v 1) * (cTraceRightReal v u 0) ^ 2
        - (1 / 2 : ℝ) * (v 2 - v 3) * (cTraceRightReal v u 2) ^ 2
        - (1 / 2 : ℝ) * (v 0 - v 3) * |cTraceLeftReal v u 0| * |cTraceRightReal v u 3|
        - (1 / 2 : ℝ) * (v 2 - v 1) * |cTraceRightReal v u 1| * |cTraceLeftReal v u 2| := by
  let uR : tmbDomainReal v := u
  let uC : tmbDomainComplex v := ofRealDomain v uR
  have hinner : ⟪tmbOperatorReal v R P u, (u : TMBRealSpace)⟫_ℝ =
      (⟪tmbOperatorComplex v R P uC, (uC : TMBComplexSpace)⟫_ℂ).re := by
    rw [show (uC : (tmbOperatorComplex v R P).domain) = ofRealDomain v u from rfl,
      tmbOperatorComplex_ofRealDomain v R P u]
    have huC : (uC : TMBComplexSpace) = tmbComplexifyEquiv
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal (u : TMBRealSpace))) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;>
        (simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]; rfl)
    rw [huC, inner_tmbComplexifyEquiv]
    simp [WithLp.complexification_re_inner]
  rw [hinner, re_inner_tmbOperatorComplex_self hv R P uC]
  have htr : ∀ i : Fin 4,
      ‖cTraceLeftComplex v uC i‖ = |cTraceLeftReal v u i| ∧
      ‖cTraceRightComplex v uC i‖ = |cTraceRightReal v u i| := fun i ↦ by
    have h1 := trace_complex_re_im (cPieceComplex uC) i
    have hre : reLpCLM (cPieceComplex uC).1 = (cPieceReal u).1 := by
      change reLpCLM (ofRealLpCLM (u : TMBRealSpace).fst) = (u : TMBRealSpace).fst
      simpa using reLpCLM_ofReal_add_I_smul (u : TMBRealSpace).fst 0
    have him : imLpCLM (cPieceComplex uC).1 = 0 := by
      change imLpCLM (ofRealLpCLM (u : TMBRealSpace).fst) = 0
      simpa using imLpCLM_ofReal_add_I_smul (u : TMBRealSpace).fst 0
    have hre_mem :=
      ((mem_piecewiseH1SubmoduleComplex_iff_re_im (cPieceComplex uC).1).mp (cPieceComplex uC).2).1
    have him_mem :=
      ((mem_piecewiseH1SubmoduleComplex_iff_re_im (cPieceComplex uC).1).mp (cPieceComplex uC).2).2
    have him_sub : (⟨imLpCLM (cPieceComplex uC).1, him_mem⟩ : piecewiseH1SubmoduleReal) = 0 :=
      Subtype.ext him
    have hLr : traceLeftReal ⟨reLpCLM (cPieceComplex uC).1, hre_mem⟩ i = cTraceLeftReal v u i := by
      change traceLeftReal _ i = traceLeftReal (cPieceReal u) i; congr 2
    have hLi : traceLeftReal ⟨imLpCLM (cPieceComplex uC).1, him_mem⟩ i = 0 := by
      rw [him_sub, traceLeftReal_zero]
    have hRr : traceRightReal ⟨reLpCLM (cPieceComplex uC).1, hre_mem⟩ i =
        cTraceRightReal v u i := by
      change traceRightReal _ i = traceRightReal (cPieceReal u) i; congr 2
    have hRi : traceRightReal ⟨imLpCLM (cPieceComplex uC).1, him_mem⟩ i = 0 := by
      rw [him_sub, traceRightReal_zero]
    change ‖traceLeftComplex (cPieceComplex uC) i‖ = |cTraceLeftReal v u i| ∧
      ‖traceRightComplex (cPieceComplex uC) i‖ = |cTraceRightReal v u i|
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_eq_sqrt_sq_add_sq, h1.1, h1.2.1, hLr, hLi]
      simp [Real.sqrt_sq_eq_abs]
    · rw [Complex.norm_eq_sqrt_sq_add_sq, h1.2.2.1, h1.2.2.2, hRr, hRi]
      simp [Real.sqrt_sq_eq_abs]
  have hint_eq : ∫ x in Set.Ioo (-2 : ℝ) 2,
      ‖(P : ℂ) * (uC : TMBComplexSpace).fst x - (uC : TMBComplexSpace).snd x‖ ^ 2 =
      ∫ x in Set.Ioo (-2 : ℝ) 2,
        (P * (u : TMBRealSpace).fst x - (u : TMBRealSpace).snd x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ofRealLpCLM_ae (u : TMBRealSpace).fst,
      ofRealLpCLM_ae (u : TMBRealSpace).snd] with x h1 h2
    change ‖(P : ℂ) * (ofRealLpCLM (u : TMBRealSpace).fst) x -
        (ofRealLpCLM (u : TMBRealSpace).snd) x‖ ^ 2 = _
    rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [hint_eq]
  change _ = _
  rw [(htr 0).2, (htr 2).2, (htr 0).1, (htr 3).2, (htr 1).2, (htr 2).1]
  simp [sq_abs]

/-- Under `IsNonStrictDissipative v`, `(⟪A u, u⟫_ℂ).re ≤ 0` for all `u ∈ D(A)`. -/
theorem re_inner_tmbOperatorComplex_self_nonpos {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    (u : (tmbOperatorComplex v R P).domain) :
    (⟪tmbOperatorComplex v R P u, (u : TMBComplexSpace)⟫_ℂ).re ≤ 0 := by
  rw [re_inner_tmbOperatorComplex_self hv_pos R P u, neg_mul]
  have h1 : 0 ≤ R * ∫ x in Set.Ioo (-2 : ℝ) 2,
      ‖(P : ℂ) * (u : TMBComplexSpace).fst x - (u : TMBComplexSpace).snd x‖ ^ 2 :=
    mul_nonneg hR.le (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * (v 0 - v 1) * ‖cTraceRightComplex v u 0‖ ^ 2 := by
    have := sub_nonneg.mpr hv.1; positivity
  have h3 : 0 ≤ (1 / 2 : ℝ) * (v 2 - v 3) * ‖cTraceRightComplex v u 2‖ ^ 2 := by
    have := sub_nonneg.mpr hv.2.2.1; positivity
  have h4 : 0 ≤ (1 / 2 : ℝ) * (v 0 - v 3) *
      ‖cTraceLeftComplex v u 0‖ * ‖cTraceRightComplex v u 3‖ := by
    have := sub_nonneg.mpr hv.2.2.2; positivity
  have h5 : 0 ≤ (1 / 2 : ℝ) * (v 2 - v 1) *
      ‖cTraceRightComplex v u 1‖ * ‖cTraceLeftComplex v u 2‖ := by
    have := sub_nonneg.mpr hv.2.1; positivity
  linarith

/-- Under `IsNonStrictDissipative v`, `⟪A u, u⟫_ℝ ≤ 0` for all `u ∈ D(A)`. -/
theorem inner_tmbOperatorReal_self_nonpos {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    (u : (tmbOperatorReal v R P).domain) :
    ⟪tmbOperatorReal v R P u, (u : TMBRealSpace)⟫_ℝ ≤ 0 := by
  rw [inner_tmbOperatorReal_self hv_pos R P u, neg_mul]
  have h1 : 0 ≤ R * ∫ x in Set.Ioo (-2 : ℝ) 2,
      (P * (u : TMBRealSpace).fst x - (u : TMBRealSpace).snd x) ^ 2 :=
    mul_nonneg hR.le (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * (v 0 - v 1) * (cTraceRightReal v u 0) ^ 2 := by
    have := sub_nonneg.mpr hv.1; positivity
  have h3 : 0 ≤ (1 / 2 : ℝ) * (v 2 - v 3) * (cTraceRightReal v u 2) ^ 2 := by
    have := sub_nonneg.mpr hv.2.2.1; positivity
  have h4 : 0 ≤ (1 / 2 : ℝ) * (v 0 - v 3) *
      |cTraceLeftReal v u 0| * |cTraceRightReal v u 3| := by
    have := sub_nonneg.mpr hv.2.2.2; positivity
  have h5 : 0 ≤ (1 / 2 : ℝ) * (v 2 - v 1) *
      |cTraceRightReal v u 1| * |cTraceLeftReal v u 2| := by
    have := sub_nonneg.mpr hv.2.1; positivity
  linarith

/-- Under non-strict dissipative velocity inequalities, `tmbOperatorReal v R P` is dissipative on
`TMBRealSpace`. -/
theorem isDissipative_tmbOperatorReal {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v) :
    TauCeti.Semigroups.IsDissipative (tmbOperatorReal v R P) :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mpr
    (inner_tmbOperatorReal_self_nonpos hv_pos hR hv)

/-- Explicit piecewise-linear domain element on the case-study parameters with `q = 0` and all
boundary traces nonzero that refutes the printed dissipation expression lacking the `1/2` factor
on the four boundary terms. -/
theorem exists_printed_dEdt_missing_half_ne :
    ∃ u : (tmbOperatorReal caseStudyV caseStudyR caseStudyP).domain,
      (u : TMBRealSpace).snd = 0 ∧
      cTraceRightReal caseStudyV u 0 ≠ 0 ∧
      cTraceRightReal caseStudyV u 2 ≠ 0 ∧
      cTraceLeftReal caseStudyV u 0 ≠ 0 ∧
      cTraceRightReal caseStudyV u 3 ≠ 0 ∧
      cTraceRightReal caseStudyV u 1 ≠ 0 ∧
      cTraceLeftReal caseStudyV u 2 ≠ 0 ∧
      ⟪tmbOperatorReal caseStudyV caseStudyR caseStudyP u, (u : TMBRealSpace)⟫_ℝ ≠
        -caseStudyR * (∫ x in Set.Ioo (-2 : ℝ) 2,
            (caseStudyP * (u : TMBRealSpace).fst x - (u : TMBRealSpace).snd x) ^ 2)
          - (caseStudyV 0 - caseStudyV 1) * (cTraceRightReal caseStudyV u 0) ^ 2
          - (caseStudyV 2 - caseStudyV 3) * (cTraceRightReal caseStudyV u 2) ^ 2
          - (caseStudyV 0 - caseStudyV 3) *
              |cTraceLeftReal caseStudyV u 0| * |cTraceRightReal caseStudyV u 3|
          - (caseStudyV 2 - caseStudyV 1) *
              |cTraceRightReal caseStudyV u 1| * |cTraceLeftReal caseStudyV u 2| := by
  let z : Fin 4 → ℝ × ℝ := fun
    | 0 => (caseStudyV 3, 1)
    | 1 => (1, caseStudyV 2)
    | 2 => (caseStudyV 1, 1)
    | 3 => (1, caseStudyV 0)
  let c : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
    glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value
      (TauCeti.W1p.intervalLiftL (zoneLeft i) (zoneRight i) (z i) : ZoneH1Real i))
  have hc : c ∈ piecewiseH1SubmoduleReal := glueZoneLp_mem_piecewiseH1SubmoduleReal _
  have htrL : ∀ i, traceLeftReal ⟨c, hc⟩ i = (z i).1 := traceLeftReal_intervalLiftL z
  have htrR : ∀ i, traceRightReal ⟨c, hc⟩ i = (z i).2 := traceRightReal_intervalLiftL z
  have hmem : WithLp.toLp 2 (c, (0 : Lp ℝ 2 _)) ∈ tmbDomainReal caseStudyV := by
    refine ⟨hc, piecewiseH1SubmoduleReal.zero_mem, ?_, ?_, ?_, ?_, ?_⟩
    · change traceRightReal ⟨c, hc⟩ 0 = traceLeftReal ⟨c, hc⟩ 1; rw [htrR 0, htrL 1]
    · change traceRightReal ⟨c, hc⟩ 2 = traceLeftReal ⟨c, hc⟩ 3; rw [htrR 2, htrL 3]
    · change caseStudyV 0 * traceLeftReal ⟨c, hc⟩ 0 = caseStudyV 3 * traceRightReal ⟨c, hc⟩ 3
      rw [htrL 0, htrR 3]; dsimp [z]; ring
    · change caseStudyV 2 * traceLeftReal ⟨c, hc⟩ 2 = caseStudyV 1 * traceRightReal ⟨c, hc⟩ 1
      rw [htrL 2, htrR 1]; dsimp [z]; ring
    · intro i; change traceRightReal 0 i = traceLeftReal 0 (i + 1); simp
  let u : (tmbOperatorReal caseStudyV caseStudyR caseStudyP).domain := ⟨WithLp.toLp 2 (c, 0), hmem⟩
  have hcR0 : cTraceRightReal caseStudyV u 0 = 1 := htrR 0
  have hcR2 : cTraceRightReal caseStudyV u 2 = 1 := htrR 2
  have hcL0 : cTraceLeftReal caseStudyV u 0 = 102 / 100 := htrL 0
  have hcR3 : cTraceRightReal caseStudyV u 3 = 153 / 100 := htrR 3
  have hcR1 : cTraceRightReal caseStudyV u 1 = 143 / 100 := htrR 1
  have hcL2 : cTraceLeftReal caseStudyV u 2 = 112 / 100 := htrL 2
  refine ⟨u, rfl, by rw [hcR0]; norm_num, by rw [hcR2]; norm_num, by rw [hcL0]; norm_num,
    by rw [hcR3]; norm_num, by rw [hcR1]; norm_num, by rw [hcL2]; norm_num, ?_⟩
  rw [inner_tmbOperatorReal_self caseStudyV_pos, hcR0, hcR2, hcL0, hcR3, hcR1, hcL2]
  intro heq
  have hdiff : (1 / 2 : ℝ) * (caseStudyV 0 - caseStudyV 1) * 1 ^ 2 +
      (1 / 2 : ℝ) * (caseStudyV 2 - caseStudyV 3) * 1 ^ 2 +
      (1 / 2 : ℝ) * (caseStudyV 0 - caseStudyV 3) * |102 / 100| * |153 / 100| +
      (1 / 2 : ℝ) * (caseStudyV 2 - caseStudyV 1) * |143 / 100| * |112 / 100| = 0 := by linarith
  simp only [caseStudyV_zero, caseStudyV_one, caseStudyV_two, caseStudyV_three] at hdiff
  norm_num at hdiff

/-- Under non-strict dissipative inequalities, every eigenvalue `λ` of `tmbOperatorComplex v R P`
satisfies `λ.re ≤ 0`. -/
theorem re_eigenvalue_le_zero {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {lam : ℂ} {u : (tmbOperatorComplex v R P).domain} (hu : (u : TMBComplexSpace) ≠ 0)
    (heig : tmbOperatorComplex v R P u = lam • (u : TMBComplexSpace)) :
    lam.re ≤ 0 := by
  have hre : (⟪tmbOperatorComplex v R P u, (u : TMBComplexSpace)⟫_ℂ).re =
      lam.re * ‖(u : TMBComplexSpace)‖ ^ 2 := by
    rw [heig, inner_smul_left, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hnorm : (⟪(u : TMBComplexSpace), (u : TMBComplexSpace)⟫_ℂ) =
        ((‖(u : TMBComplexSpace)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hnorm, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hnonpos := re_inner_tmbOperatorComplex_self_nonpos hv_pos hR hv u
  rw [hre] at hnonpos
  exact nonpos_of_mul_nonpos_left hnonpos (sq_pos_of_pos (norm_pos_iff.mpr hu))

private lemma isInH1_ode_zero_endpoints {a b : ℝ} (hab : a < b) {w : ℝ → ℂ}
    (hw : TauCeti.IsInH1Interval a b w) {μ : ℂ}
    (hode : deriv w =ᵐ[volume.restrict (Set.Ioo a b)] fun t ↦ μ * w t) :
    (w a = 0 ↔ w b = 0) ∧ (w a = 0 → ∀ t ∈ Set.Icc a b, w t = 0) := by
  let φ : ℝ → ℂ := fun t ↦ Complex.exp (-μ * (t : ℂ))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ t * (-μ)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -μ * (s : ℂ)) (-μ) t := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
        (-μ))
    simpa [φ] using hlin.cexp
  have hφ_c1 : ContDiff ℝ 1 φ :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
    (TauCeti.isInH1Interval_of_contDiff hφ_c1).absolutelyContinuousOnInterval hab.le
  have hconst : ∀ x ∈ Set.Icc a b, w x * φ x = w a * φ a := fun x hx ↦ by
    have hsub : Set.uIcc a x ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right hx.2
    have hderiv_w : ∀ᵐ t, t ∈ Set.uIoc a x → HasDerivAt w (deriv w t) t := by
      filter_upwards [hw.ae_hasDerivAt hab.le] with t ht hmem
      rw [Set.uIoc_of_le hx.1] at hmem
      exact ht (by rw [Set.uIoc_of_le hab.le]; exact Set.Ioc_subset_Ioc_right hx.2 hmem)
    have hibp := ((hw.absolutelyContinuousOnInterval hab.le).mono hsub
      ).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hφ_ac.mono hsub) hderiv_w (Filter.Eventually.of_forall fun t _ ↦ hφ_deriv t)
    have hint_l : IntervalIntegrable (fun t ↦ w t * (φ t * (-μ))) volume a x :=
      ((ContinuousOn.intervalIntegrable (hw.continuousOn.mono
        (Set.uIcc_of_le hx.1 ▸ Set.Icc_subset_Icc_right hx.2))).mul_continuousOn
        ((hφ_c1.continuous.mul continuous_const).continuousOn))
    have hint_r : IntervalIntegrable (fun t ↦ deriv w t * φ t) volume a x :=
      ((hw.intervalIntegrable_deriv hab.le).mono_set hsub).mul_continuousOn
        hφ_c1.continuous.continuousOn
    have hint0 : (∫ t in a..x, w t * (φ t * (-μ))) + ∫ t in a..x, deriv w t * φ t = 0 := by
      rw [← intervalIntegral.integral_add hint_l hint_r]
      have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a x →
          w t * (φ t * (-μ)) + deriv w t * φ t = 0 := by
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hode, volume.ae_ne x]
          with t ht hne hmem
        rw [Set.uIoc_of_le hx.1] at hmem
        rw [ht ⟨hmem.1, (lt_of_le_of_ne hmem.2 hne).trans_le hx.2⟩]; ring
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    linear_combination -hibp + hint0
  refine ⟨⟨fun ha ↦ ?_, fun hb ↦ ?_⟩, fun ha t ht ↦ ?_⟩
  · have := hconst b (Set.right_mem_Icc.mpr hab.le)
    rw [ha, zero_mul, mul_eq_zero] at this
    exact this.resolve_right (Complex.exp_ne_zero _)
  · have := hconst b (Set.right_mem_Icc.mpr hab.le)
    rw [hb, zero_mul, eq_comm, mul_eq_zero] at this
    exact this.resolve_right (Complex.exp_ne_zero _)
  · have := hconst t ht
    rw [ha, zero_mul, mul_eq_zero] at this
    exact this.resolve_right (Complex.exp_ne_zero _)

/-- When non-strict dissipative inequalities hold and at least one port inequality is strict, every
eigenvalue `λ` of `tmbOperatorComplex v R P` satisfies `λ.re < 0`. -/
theorem re_eigenvalue_lt_zero {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsAnyStrictDissipative v)
    {lam : ℂ} {u : (tmbOperatorComplex v R P).domain} (hu : (u : TMBComplexSpace) ≠ 0)
    (heig : tmbOperatorComplex v R P u = lam • (u : TMBComplexSpace)) :
    lam.re < 0 := by
  by_contra hnot
  have hre0 : lam.re = 0 := le_antisymm (re_eigenvalue_le_zero hv_pos hR hv.1 hu heig)
    (not_lt.mp hnot)
  have hre_inner : (⟪tmbOperatorComplex v R P u, (u : TMBComplexSpace)⟫_ℂ).re = 0 := by
    rw [heig, inner_smul_left, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hnorm : (⟪(u : TMBComplexSpace), (u : TMBComplexSpace)⟫_ℂ) =
        ((‖(u : TMBComplexSpace)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hnorm, Complex.ofReal_re, Complex.ofReal_im, hre0]; ring
  rw [re_inner_tmbOperatorComplex_self hv_pos R P u, neg_mul] at hre_inner
  have hI_nonneg : 0 ≤ R * ∫ x in Set.Ioo (-2 : ℝ) 2,
      ‖(P : ℂ) * (u : TMBComplexSpace).fst x - (u : TMBComplexSpace).snd x‖ ^ 2 :=
    mul_nonneg hR.le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB0 : 0 ≤ (1 / 2 : ℝ) * (v 0 - v 1) * ‖cTraceRightComplex v u 0‖ ^ 2 := by
    have := sub_nonneg.mpr hv.1.1; positivity
  have hB2 : 0 ≤ (1 / 2 : ℝ) * (v 2 - v 3) * ‖cTraceRightComplex v u 2‖ ^ 2 := by
    have := sub_nonneg.mpr hv.1.2.2.1; positivity
  have hB03 : 0 ≤ (1 / 2 : ℝ) * (v 0 - v 3) *
      ‖cTraceLeftComplex v u 0‖ * ‖cTraceRightComplex v u 3‖ := by
    have := sub_nonneg.mpr hv.1.2.2.2; positivity
  have hB21 : 0 ≤ (1 / 2 : ℝ) * (v 2 - v 1) *
      ‖cTraceRightComplex v u 1‖ * ‖cTraceLeftComplex v u 2‖ := by
    have := sub_nonneg.mpr hv.1.2.1; positivity
  have hI0 : R * ∫ x in Set.Ioo (-2 : ℝ) 2,
      ‖(P : ℂ) * (u : TMBComplexSpace).fst x - (u : TMBComplexSpace).snd x‖ ^ 2 = 0 := by linarith
  have hB0_eq : (1 / 2 : ℝ) * (v 0 - v 1) * ‖cTraceRightComplex v u 0‖ ^ 2 = 0 := by linarith
  have hB2_eq : (1 / 2 : ℝ) * (v 2 - v 3) * ‖cTraceRightComplex v u 2‖ ^ 2 = 0 := by linarith
  have hB03_eq : (1 / 2 : ℝ) * (v 0 - v 3) *
      ‖cTraceLeftComplex v u 0‖ * ‖cTraceRightComplex v u 3‖ = 0 := by linarith
  have hB21_eq : (1 / 2 : ℝ) * (v 2 - v 1) *
      ‖cTraceRightComplex v u 1‖ * ‖cTraceLeftComplex v u 2‖ = 0 := by linarith
  have hint0 := (mul_eq_zero.mp hI0).resolve_left hR.ne'
  have hpq_zone : ∀ (i : Fin 4), ∀ x ∈ Set.Icc (zoneLeft i) (zoneRight i),
      zonePieceComplex (qPieceComplex u) i x =
        (P : ℂ) * zonePieceComplex (cPieceComplex u) i x := by
    have hint_pq : IntegrableOn (fun x ↦
        ‖(P : ℂ) * (u : TMBComplexSpace).fst x - (u : TMBComplexSpace).snd x‖ ^ 2)
        (Set.Ioo (-2 : ℝ) 2) volume := by
      have hmem := ((Lp.memLp (u : TMBComplexSpace).fst).const_smul (P : ℂ)).sub
        (Lp.memLp (u : TMBComplexSpace).snd)
      exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
    have hsplit : ∑ i : Fin 4, ∫ x in Set.Ioo (zoneLeft i) (zoneRight i),
        ‖(P : ℂ) * zonePieceComplex (cPieceComplex u) i x -
          zonePieceComplex (qPieceComplex u) i x‖ ^ 2 = 0 := by
      rw [← hint0, integral_Ioo_eq_sum_zones _ hint_pq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_of_le (zoneLeft_lt_zoneRight i).le,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [zonePieceComplex_ae (cPieceComplex u) i,
        zonePieceComplex_ae (qPieceComplex u) i] with x p1 p2
      exact congrArg (fun z ↦ ‖z‖ ^ 2) (congrArg₂ (fun a b ↦ (P : ℂ) * a - b) p1.symm p2.symm)
    intro i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ integral_nonneg (E := ℝ)
      fun _ ↦ sq_nonneg _)).mp hsplit i (Finset.mem_univ i)
    have hcont : ContinuousOn (fun x ↦
        ‖(P : ℂ) * zonePieceComplex (cPieceComplex u) i x -
          zonePieceComplex (qPieceComplex u) i x‖ ^ 2)
        (Set.Icc (zoneLeft i) (zoneRight i)) := by
      have hc0 := (zonePieceComplex_isInH1 (cPieceComplex u) i).continuousOn
      have hq0 := (zonePieceComplex_isInH1 (qPieceComplex u) i).continuousOn
      fun_prop
    have hae0 := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp hi0
    have hcc0 : (fun x ↦ ‖(P : ℂ) * zonePieceComplex (cPieceComplex u) i x -
        zonePieceComplex (qPieceComplex u) i x‖ ^ 2) =ᵐ[
        volume.restrict (Set.Icc (zoneLeft i) (zoneRight i))] 0 := by
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    intro x hx
    have hnx := Measure.eqOn_Icc_of_ae_eq volume (zoneLeft_lt_zoneRight i).ne hcc0 hcont
      continuousOn_const hx
    rw [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnx
    exact hnx.symm
  have hode_zone : ∀ i : Fin 4,
      (cTraceLeftComplex v u i = 0 ↔ cTraceRightComplex v u i = 0) ∧
      (cTraceLeftComplex v u i = 0 → ∀ x ∈ Set.Icc (zoneLeft i) (zoneRight i),
        zonePieceComplex (cPieceComplex u) i x = 0) := fun i ↦ by
    have heig_fst : ((tmbOperatorComplex v R P u).fst : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        fun x ↦ lam * zonePieceComplex (cPieceComplex u) i x := by
      have h := congrArg (fun z : TMBComplexSpace ↦ z.fst) heig
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (Lp.coeFn_smul lam (u : TMBComplexSpace).fst), zonePieceComplex_ae (cPieceComplex u) i]
        with x hx hpc
      rw [h, WithLp.smul_fst, hx, Pi.smul_apply, smul_eq_mul]
      exact congrArg (lam * ·) hpc
    have hode : deriv (zonePieceComplex (cPieceComplex u) i) =ᵐ[
        volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        fun x ↦ -(lam / (v i : ℂ)) * zonePieceComplex (cPieceComplex u) i x := by
      filter_upwards [tmbOperatorComplex_apply_fst_ae_zone v R P u i, heig_fst,
        ae_restrict_mem measurableSet_Ioo] with x p1 p2 hxi
      have hqp := hpq_zone i x (Set.Ioo_subset_Icc_self hxi)
      have hv0 : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv_pos i).ne'
      have heq : -(v i : ℂ) * deriv (zonePieceComplex (cPieceComplex u) i) x -
          ((R * P ^ 2 : ℝ) : ℂ) * zonePieceComplex (cPieceComplex u) i x +
          ((R * P : ℝ) : ℂ) * ((P : ℂ) * zonePieceComplex (cPieceComplex u) i x) =
          lam * zonePieceComplex (cPieceComplex u) i x := by rw [← hqp, ← p1, p2]
      have hlin : -(v i : ℂ) * deriv (zonePieceComplex (cPieceComplex u) i) x =
          lam * zonePieceComplex (cPieceComplex u) i x := by
        calc -(v i : ℂ) * deriv (zonePieceComplex (cPieceComplex u) i) x
            = -(v i : ℂ) * deriv (zonePieceComplex (cPieceComplex u) i) x -
                ((R * P ^ 2 : ℝ) : ℂ) * zonePieceComplex (cPieceComplex u) i x +
                ((R * P : ℝ) : ℂ) * ((P : ℂ) * zonePieceComplex (cPieceComplex u) i x) := by
              push_cast; ring
          _ = lam * zonePieceComplex (cPieceComplex u) i x := heq
      field_simp [hv0]; linear_combination -hlin
    exact isInH1_ode_zero_endpoints (zoneLeft_lt_zoneRight i)
      (zonePieceComplex_isInH1 (cPieceComplex u) i) hode
  have hc_any : cTraceLeftComplex v u 0 = 0 ∨ cTraceLeftComplex v u 1 = 0 ∨
      cTraceLeftComplex v u 2 = 0 ∨ cTraceLeftComplex v u 3 = 0 := by
    have hv0 : (v 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv_pos 0).ne'
    have hv2 : (v 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv_pos 2).ne'
    rcases hv.2 with hlt | hlt | hlt | hlt
    · have h0 : ‖cTraceRightComplex v u 0‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hB0_eq).resolve_left (by positivity [sub_pos.mpr hlt])
      rw [sq_eq_zero_iff, norm_eq_zero, cTraceRightComplex_zero_eq v u] at h0
      exact Or.inr (Or.inl h0)
    · rcases mul_eq_zero.mp hB21_eq with hmul1 | h2
      · have h1 := (mul_eq_zero.mp hmul1).resolve_left (by positivity [sub_pos.mpr hlt])
        rw [norm_eq_zero] at h1
        have h2 := v_two_mul_cTraceLeftComplex_two v u
        rw [h1, mul_zero, mul_eq_zero] at h2
        exact Or.inr (Or.inr (Or.inl (h2.resolve_left hv2)))
      · rw [norm_eq_zero] at h2; exact Or.inr (Or.inr (Or.inl h2))
    · have h0 : ‖cTraceRightComplex v u 2‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hB2_eq).resolve_left (by positivity [sub_pos.mpr hlt])
      rw [sq_eq_zero_iff, norm_eq_zero, cTraceRightComplex_two_eq v u] at h0
      exact Or.inr (Or.inr (Or.inr h0))
    · rcases mul_eq_zero.mp hB03_eq with hmul1 | h3'
      · have h0' := (mul_eq_zero.mp hmul1).resolve_left (by positivity [sub_pos.mpr hlt])
        rw [norm_eq_zero] at h0'; exact Or.inl h0'
      · rw [norm_eq_zero] at h3'
        have h0' := v_zero_mul_cTraceLeftComplex_zero v u
        rw [h3', mul_zero, mul_eq_zero] at h0'
        exact Or.inl (h0'.resolve_left hv0)
  have h01 : cTraceLeftComplex v u 0 = 0 ↔ cTraceLeftComplex v u 1 = 0 := by
    simpa [cTraceRightComplex_zero_eq v u] using (hode_zone 0).1
  have h12 : cTraceLeftComplex v u 1 = 0 ↔ cTraceLeftComplex v u 2 = 0 := by
    have hv1 : (v 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv_pos 1).ne'
    have hv2 : (v 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv_pos 2).ne'
    have h := v_two_mul_cTraceLeftComplex_two v u
    rw [(hode_zone 1).1]
    exact ⟨fun hz ↦ by rw [hz, mul_zero, mul_eq_zero] at h; exact h.resolve_left hv2,
      fun hz ↦ by rw [hz, mul_zero, eq_comm, mul_eq_zero] at h; exact h.resolve_left hv1⟩
  have h23 : cTraceLeftComplex v u 2 = 0 ↔ cTraceLeftComplex v u 3 = 0 := by
    simpa [cTraceRightComplex_two_eq v u] using (hode_zone 2).1
  have h30 : cTraceLeftComplex v u 3 = 0 ↔ cTraceLeftComplex v u 0 = 0 := by
    have hv0 : (v 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv_pos 0).ne'
    have hv3 : (v 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv_pos 3).ne'
    have h := v_zero_mul_cTraceLeftComplex_zero v u
    rw [(hode_zone 3).1]
    exact ⟨fun hz ↦ by rw [hz, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left hv0,
      fun hz ↦ by rw [hz, mul_zero] at h; exact (mul_eq_zero.mp h.symm).resolve_left hv3⟩
  have hc_all : ∀ i : Fin 4, cTraceLeftComplex v u i = 0 := by
    have hc0 : cTraceLeftComplex v u 0 = 0 := by
      rcases hc_any with h | h | h | h
      · exact h
      · exact h01.mpr h
      · exact h01.mpr (h12.mpr h)
      · exact h30.mp h
    intro i; fin_cases i
    · exact hc0
    · exact h01.mp hc0
    · exact h12.mp (h01.mp hc0)
    · exact h23.mp (h12.mp (h01.mp hc0))
  have hzero_zone : ∀ i : Fin 4,
      ((u : TMBComplexSpace).fst : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        0 ∧
      ((u : TMBComplexSpace).snd : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        0 := fun i ↦ by
    have hc0 := (hode_zone i).2 (hc_all i)
    refine ⟨?_, ?_⟩
    · filter_upwards [zonePieceComplex_ae (cPieceComplex u) i,
        ae_restrict_mem measurableSet_Ioo] with x hx hxi
      exact hx.trans (hc0 x (Set.Ioo_subset_Icc_self hxi))
    · filter_upwards [zonePieceComplex_ae (qPieceComplex u) i,
        ae_restrict_mem measurableSet_Ioo] with x hx hxi
      change ((qPieceComplex u).1 : ℝ → ℂ) x = 0
      rw [hx, hpq_zone i x (Set.Ioo_subset_Icc_self hxi),
        hc0 x (Set.Ioo_subset_Icc_self hxi), mul_zero]
  have hcomp : ∀ (g : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))),
      (∀ i : Fin 4, (g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] 0) →
      g = 0 := fun g hg ↦ by
    apply Lp.ext
    have hzones : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        x ∈ Set.Ioo (zoneLeft i) (zoneRight i) → (g : ℝ → ℂ) x = (0 : Lp ℂ 2 _) x := fun i ↦ by
      have hi := (hg i).trans (Filter.EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_zero ℂ 2 _)))
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hi
      exact ae_restrict_of_ae hi
    filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzones] with x ⟨i, hi⟩ hx
    exact hx i hi
  exact hu (WithLp.ofLp_injective 2 (Prod.ext (hcomp _ fun i ↦ (hzero_zone i).1)
    (hcomp _ fun i ↦ (hzero_zone i).2)))

/-- Real eigenvalue bound under non-strict dissipative inequalities. -/
theorem real_eigenvalue_le_zero {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {lam : ℝ} {u : (tmbOperatorReal v R P).domain} (hu : (u : TMBRealSpace) ≠ 0)
    (heig : tmbOperatorReal v R P u = lam • (u : TMBRealSpace)) :
    lam ≤ 0 := by
  have hre : ⟪tmbOperatorReal v R P u, (u : TMBRealSpace)⟫_ℝ = lam * ‖(u : TMBRealSpace)‖ ^ 2 := by
    rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnonpos := inner_tmbOperatorReal_self_nonpos hv_pos hR hv u
  rw [hre] at hnonpos
  exact nonpos_of_mul_nonpos_left hnonpos (sq_pos_of_pos (norm_pos_iff.mpr hu))

/-- Strict negativity of real eigenvalues when at least one port inequality is strict. -/
theorem real_eigenvalue_lt_zero {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsAnyStrictDissipative v)
    {lam : ℝ} {u : (tmbOperatorReal v R P).domain} (hu : (u : TMBRealSpace) ≠ 0)
    (heig : tmbOperatorReal v R P u = lam • (u : TMBRealSpace)) :
    lam < 0 := by
  let uR : tmbDomainReal v := u
  let uC : (tmbOperatorComplex v R P).domain := ofRealDomain v uR
  have huC : (uC : TMBComplexSpace) ≠ 0 := by
    intro h0; apply hu
    have hre : (tmbComplexifyEquiv.symm (uC : TMBComplexSpace)).ofLp.re = (u : TMBRealSpace) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · change reLpCLM (ofRealLpCLM (u : TMBRealSpace).fst) = (u : TMBRealSpace).fst
        simpa using reLpCLM_ofReal_add_I_smul (u : TMBRealSpace).fst 0
      · change reLpCLM (ofRealLpCLM (u : TMBRealSpace).snd) = (u : TMBRealSpace).snd
        simpa using reLpCLM_ofReal_add_I_smul (u : TMBRealSpace).snd 0
    rw [h0, map_zero] at hre
    exact hre.symm
  have hofReal_smul : ∀ (r : ℝ) (f : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))),
      ofRealLpCLM (r • f) = (r : ℂ) • ofRealLpCLM f := fun r f ↦ by
    apply Lp.ext
    filter_upwards [ofRealLpCLM_ae (r • f), Lp.coeFn_smul r f,
      Lp.coeFn_smul (r : ℂ) (ofRealLpCLM f), ofRealLpCLM_ae f] with x p1 p2 p3 p4
    rw [p1, p2, p3, Pi.smul_apply, Pi.smul_apply, p4]; simp
  have heigC : tmbOperatorComplex v R P uC = (lam : ℂ) • (uC : TMBComplexSpace) := by
    rw [show uC = ofRealDomain v u from rfl, tmbOperatorComplex_ofRealDomain, heig]
    have hfst : (tmbComplexifyEquiv
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal (lam • (u : TMBRealSpace))))).fst =
        ((lam : ℂ) • (ofRealDomain v uR : TMBComplexSpace)).fst := by
      simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im, hofReal_smul]
      rfl
    have hsnd : (tmbComplexifyEquiv
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal (lam • (u : TMBRealSpace))))).snd =
        ((lam : ℂ) • (ofRealDomain v uR : TMBComplexSpace)).snd := by
      simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im, hofReal_smul]
      rfl
    exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
  simpa using re_eigenvalue_lt_zero hv_pos hR hv huC heigC

end Papers.arxiv_2605_15973
