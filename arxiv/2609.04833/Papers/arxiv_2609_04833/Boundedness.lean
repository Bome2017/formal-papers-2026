module
/- Source paper attribution (adapted work):
Authors: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
Title: Norm of the generalized Hilbert operator on weighted Bergman spaces.
Source: arXiv:2609.04833v1, https://arxiv.org/abs/2609.04833v1.
Copyright (c) 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed WITHOUT WARRANTY OF ANY KIND (CC BY 4.0 Section 5).
Modifications: Adapted and formalized in Lean 4 by Formal Papers; no endorsement by the original
authors is implied. -/

public import Papers.arxiv_2609_04833.Operator

import PaperLib.Analysis.Complex.DiskSpace.ForelliRudin
import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanComposition
import PaperLib.Analysis.IntegralOperator.WeightedSchur
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Boundedness of the Generalized Hilbert Operator $\mathcal{H}_b$ on $A_\alpha^p$

Formalizes the weighted Schur boundedness of $\mathcal{H}_b$ (`genHilbertCLM`) and the
necessary and sufficient boundedness criterion $\alpha + 2 < p(b + 1)$ (Proposition 2.1).

## Main declarations

* `Papers.«arxiv-2609.04833».lintegral_genHilbertIntegral_rpow_le`, `memLp_genHilbertIntegral`,
  `genHilbertCLM`, `genHilbertCLM_def`, `genHilbertCLM_apply_of_mem`,
  `genHilbertCLM_apply_of_notMem`, `taylorCoeffCLM_genHilbertCLM`,
  `taylorCoeffCLM_genHilbertCLM_monomial`:
  weighted Schur boundedness and bounded linear operator `genHilbertCLM` on
  `Complex.DiskWeightedBergmanSpace p α` when `-1 < α`, `1 < p`, and `α + 2 < p * (b + 1)`.
* `Papers.«arxiv-2609.04833».prop_2_1`, `prop_2_1_iff_matrix`:
  necessity and sufficiency of $\alpha + 2 < p(b + 1)$ for boundedness of $\mathcal{H}_b$ on
  $A_\alpha^p(\mathbb{D})$ when `-1 < α`, `0 ≤ b`, and `1 < p` (both integral and canonical
  monomial-matrix formulations).

## Source correspondence

Formalizes Section 2.3 (lines 381–425: Proposition 2.1) of
`GeneralizedhilbertOperators+20260802.tex`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2609_04833

private lemma p_pos_bd {p : ℝ} [Fact (1 ≤ p)] : 0 < p :=
  lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma alpha_add_one_pos_bd {α : ℝ} [Fact (-1 < α)] : 0 < α + 1 := by
  linarith [(Fact.out : -1 < α)]

private lemma norm_factor_pos_bd {p α : ℝ} [Fact (-1 < α)] : 0 < (α + 1) ^ (1 / p) :=
  Real.rpow_pos_of_pos (alpha_add_one_pos_bd (α := α)) _

section SchurBoundedness

private lemma integral_one_sub_rpow_div_one_sub_mul_le {u v r : ℝ} (hu : -1 < u) (hv : 0 < v)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ u / (1 - t * r) ^ (u + 1 + v)) (Ioo (0 : ℝ) 1) volume ∧
      ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ u / (1 - t * r) ^ (u + 1 + v) ≤
        2 ^ (u + 1 + v) * ((u + 1)⁻¹ + v⁻¹) * (1 - r) ^ (-v) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have huv : 0 < u + 1 + v := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ u / (1 - t * r) ^ (u + 1 + v))
      (Ioo (0 : ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦
      Or.inl (sub_pos.mpr ht.2).ne').div
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
        fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by nlinarith [ht.1, ht.2] : 1 - t * r ≠ 0))
      fun t ht ↦ (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ u / (1 - t * r) ^ (u + 1 + v))
      (Ioo (0 : ℝ) 1) volume := by
    refine ((integrableOn_one_sub_rpow_Ioo hu).const_mul ((1 - r) ^ (-(u + 1 + v)))).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hden : 1 - r ≤ 1 - t * r := by nlinarith [ht.1, ht.2]
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg h1t.le _)
      (Real.rpow_nonneg (h1r.trans_le hden).le _)), div_eq_mul_inv,
      ← Real.rpow_neg (h1r.trans_le hden).le, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos h1r hden (neg_nonpos.mpr huv.le)) (Real.rpow_nonneg h1t.le _)
  refine ⟨hint, ?_⟩
  let a : ℝ := 1 - r
  have ha0 : 0 < a := h1r
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hI_as : IntegrableOn (fun s : ℝ ↦ s ^ u / (a + s) ^ (u + 1 + v)) (Ioo (0 : ℝ) 1) volume := by
    have hrpow : IntegrableOn (fun s : ℝ ↦ s ^ u) (Ioo (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hu)
    have hc : ContinuousOn (fun s : ℝ ↦ s ^ u / (a + s) ^ (u + 1 + v)) (Ioo (0 : ℝ) 1) :=
      (continuousOn_id.rpow_const fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hs.1.ne').div
        ((continuousOn_const.add continuousOn_id).rpow_const fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦
          Or.inl (by linarith [hs.1] : a + s ≠ 0))
        fun s hs ↦ (Real.rpow_pos_of_pos (by linarith [hs.1]) _).ne'
    refine (hrpow.const_mul (a ^ (-(u + 1 + v)))).mono'
      (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hden_pos : 0 < a + s := by linarith [hs.1]
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs.1.le _)
      (Real.rpow_nonneg hden_pos.le _)), div_eq_mul_inv, ← Real.rpow_neg hden_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ha0 (by linarith [hs.1]) (neg_nonpos.mpr huv.le))
      (Real.rpow_nonneg hs.1.le _)
  have hI01_ii := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hI_as
  have hI_0a := hI01_ii.mono_set (by
    rw [uIcc_of_le ha0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ha1)
  have hI_a1 := hI01_ii.mono_set (by
    rw [uIcc_of_le ha1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ha0.le)
  have hpart1 : ∫ s in (0 : ℝ)..a, s ^ u / (a + s) ^ (u + 1 + v) ≤ (u + 1)⁻¹ * a ^ (-v) := by
    have hdom := intervalIntegral.integral_mono_on ha0.le hI_0a
      ((intervalIntegral.intervalIntegrable_rpow' hu).const_mul (a ^ (-(u + 1 + v)))) fun s hs ↦ by
      rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith [hs.1]), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos ha0 (by linarith [hs.1]) (neg_nonpos.mpr huv.le))
        (Real.rpow_nonneg hs.1 _)
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hu),
      Real.zero_rpow (by linarith), sub_zero] at hdom
    refine hdom.trans_eq ?_
    rw [div_eq_mul_inv, mul_left_comm, ← mul_assoc, ← Real.rpow_add ha0,
      show (u + 1) + -(u + 1 + v) = -v by ring, mul_comm]
  have hpart2 : ∫ s in a..1, s ^ u / (a + s) ^ (u + 1 + v) ≤ v⁻¹ * a ^ (-v) := by
    have hrpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (-(1 + v))) (uIcc a 1) := by
      rw [uIcc_of_le ha1]
      exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (ha0.trans_le hs.1).ne'
    have hdom := intervalIntegral.integral_mono_on ha1 hI_a1 hrpow_cont.intervalIntegrable
      fun s hs ↦ by
        have hs_pos : 0 < s := ha0.trans_le hs.1
        calc s ^ u / (a + s) ^ (u + 1 + v) ≤ s ^ u / s ^ (u + 1 + v) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hs_pos.le _)
                (Real.rpow_pos_of_pos hs_pos _)
                (Real.rpow_le_rpow hs_pos.le (by linarith) huv.le)
          _ = s ^ (-(1 + v)) := by rw [← Real.rpow_sub hs_pos]; congr 1; ring
    have h0mem : (0 : ℝ) ∉ uIcc a 1 := fun h0 ↦ by
      rw [uIcc_of_le ha1] at h0; linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨by linarith, h0mem⟩), Real.one_rpow,
      show -(1 + v) + 1 = -v by ring] at hdom
    refine hdom.trans ?_
    have h1 : (1 - a ^ (-v)) / (-v) = (a ^ (-v) - 1) * v⁻¹ := by field_simp [hv.ne']; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hv.le) |>.trans_eq (mul_comm _ _)
  have hsplit : ∫ s in (0 : ℝ)..1, s ^ u / (a + s) ^ (u + 1 + v) ≤
      ((u + 1)⁻¹ + v⁻¹) * a ^ (-v) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hI_0a hI_a1]; linarith
  have hrefl : ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ u / (1 - t * r) ^ (u + 1 + v) =
      ∫ s in (0 : ℝ)..1, s ^ u / (1 - (1 - s) * r) ^ (u + 1 + v) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hc := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ u / (1 - (1 - t) * r) ^ (u + 1 + v)) 1 (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self, sub_sub_cancel] at hc
    exact hc
  have hii_refl : IntervalIntegrable (fun s : ℝ ↦ s ^ u / (1 - (1 - s) * r) ^ (u + 1 + v))
      volume 0 1 := by
    have h1 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint).comp_sub_left
      1
    simpa [sub_sub_cancel] using h1.symm
  rw [hrefl]
  have hle2 := intervalIntegral.integral_mono_on zero_le_one hii_refl
    (hI01_ii.const_mul (2 ^ (u + 1 + v))) fun s hs ↦ by
      have hhalf : (a + s) / 2 ≤ 1 - (1 - s) * r := by dsimp [a]; nlinarith [hs.1, hs.2]
      have has_pos : 0 < (a + s) / 2 := by linarith [hs.1]
      have hpow : (1 - (1 - s) * r) ^ (-(u + 1 + v)) ≤ ((a + s) / 2) ^ (-(u + 1 + v)) :=
        Real.rpow_le_rpow_of_nonpos has_pos hhalf (neg_nonpos.mpr huv.le)
      rw [div_eq_mul_inv, ← Real.rpow_neg (has_pos.trans_le hhalf).le]
      calc s ^ u * (1 - (1 - s) * r) ^ (-(u + 1 + v))
          ≤ s ^ u * ((a + s) / 2) ^ (-(u + 1 + v)) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hs.1 _)
        _ = 2 ^ (u + 1 + v) * (s ^ u / (a + s) ^ (u + 1 + v)) := by
            rw [Real.div_rpow (by linarith [hs.1]) zero_le_two,
              Real.rpow_neg (by linarith [hs.1]), Real.rpow_neg zero_le_two, div_eq_mul_inv,
              inv_inv, div_eq_mul_inv]; ring
  rw [intervalIntegral.integral_const_mul] at hle2
  exact hle2.trans ((mul_le_mul_of_nonneg_left hsplit (by positivity)).trans_eq (by ring))

private lemma exists_schur_exponent {b p α : ℝ} (hα : -1 < α) (hp : 1 < p)
    (hbp : α + 2 < p * (b + 1)) :
    ∃ γ : ℝ,
      -1 < b - (α + 1) / p - γ * p.conjExponent ∧
      0 < γ * p.conjExponent + α / p ∧
      -1 < α / p - γ * p ∧
      0 < γ * p + b - (α + 1) / p := by
  let q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hpq.symm.pos
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq_sub : q * (p - 1) = p := by
    have hinv := hpq.inv_add_inv_eq_one
    field_simp [hp0.ne', hq0.ne'] at hinv; linarith
  have hgap : 0 < b + 1 - 1 / p := by
    have : 1 / p < (α + 2) / p := div_lt_div_of_pos_right (by linarith) hp0
    have : (α + 2) / p < b + 1 := (div_lt_iff₀ hp0).mpr (by linarith)
    linarith
  have h13 : -α / (p * q) < (b + 1 - (α + 1) / p) / q := by
    rw [div_lt_div_iff₀ (mul_pos hp0 hq0) hq0]
    have hmul : -α < (b + 1 - (α + 1) / p) * p := by
      rw [sub_mul, div_mul_cancel₀ _ hp0.ne']; linarith
    nlinarith [hq0]
  have h14 : -α / (p * q) < (α / p + 1) / p := by
    rw [div_lt_div_iff₀ (mul_pos hp0 hq0) hp0]
    have hsum : p * q = p + q := by linarith
    have h0 : 0 < (α + 1) * (p * q) := mul_pos (by linarith) (mul_pos hp0 hq0)
    field_simp [hp0.ne']; nlinarith [hsum, h0]
  have h23 : ((α + 1) / p - b) / p < (b + 1 - (α + 1) / p) / q := by
    rw [div_lt_div_iff₀ hp0 hq0]
    have hmul : (((α + 1) / p - b) * q) * (p - 1) < ((b + 1 - (α + 1) / p) * p) * (p - 1) := by
      have hL : (((α + 1) / p - b) * q) * (p - 1) = α + 1 - b * p := by
        rw [mul_assoc, hq_sub, sub_mul, div_mul_cancel₀ _ hp0.ne']
      have hR : ((b + 1 - (α + 1) / p) * p) * (p - 1) = (p * (b + 1) - (α + 1)) * (p - 1) := by
        rw [sub_mul, div_mul_cancel₀ _ hp0.ne', mul_comm (b + 1) p]
      rw [hL, hR]; nlinarith
    exact lt_of_mul_lt_mul_right hmul hp1.le
  have h24 : ((α + 1) / p - b) / p < (α / p + 1) / p := by
    rw [div_lt_div_iff₀ hp0 hp0, add_mul, sub_mul, div_mul_cancel₀ _ hp0.ne',
      div_mul_cancel₀ _ hp0.ne', one_mul]
    nlinarith [hgap]
  obtain ⟨γ, hA, hB⟩ := exists_between (max_lt (lt_min h13 h14) (lt_min h23 h24))
  have hA1 : -α / (p * q) < γ := (le_max_left _ _).trans_lt hA
  have hA2 : ((α + 1) / p - b) / p < γ := (le_max_right _ _).trans_lt hA
  have hB1 : γ < (b + 1 - (α + 1) / p) / q := hB.trans_le (min_le_left _ _)
  have hB2 : γ < (α / p + 1) / p := hB.trans_le (min_le_right _ _)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · have := (lt_div_iff₀ hq0).mp hB1; linarith
  · have h := (div_lt_iff₀ (mul_pos hp0 hq0)).mp hA1
    have h' : -α < p * (γ * q) := by linarith
    have h'' := (div_lt_iff₀' hp0).mpr h'
    linarith [show -α / p = -(α / p) by ring]
  · have := (lt_div_iff₀ hp0).mp hB2; linarith
  · have := (div_lt_iff₀ hp0).mp hA2; linarith

private lemma measurable_ball_indicator_enorm_rpow {g : ℂ → ℂ} {p : ℝ} (hp : 0 ≤ p)
    (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    Measurable (fun z : ℂ ↦ (ball (0 : ℂ) 1).indicator (fun w ↦ ‖g w‖ₑ ^ p) z) := by
  have hc : ContinuousOn (fun w ↦ ‖g w‖ ^ p) (ball (0 : ℂ) 1) :=
    hg.norm.rpow_const fun _ _ ↦ Or.inr hp
  have hcr : Measurable ((ball (0 : ℂ) 1).indicator (fun w ↦ ‖g w‖ ^ p)) := by
    classical
    rw [show (ball (0 : ℂ) 1).indicator (fun w ↦ ‖g w‖ ^ p) =
        (ball (0 : ℂ) 1).piecewise (fun w ↦ ‖g w‖ ^ p) 0 from by
      ext w; simp [Set.piecewise, Set.indicator]]
    exact hc.measurable_piecewise continuousOn_const isOpen_ball.measurableSet
  have heq : (fun z : ℂ ↦ (ball (0 : ℂ) 1).indicator (fun w ↦ ‖g w‖ₑ ^ p) z) =
      fun z ↦ ENNReal.ofReal ((ball (0 : ℂ) 1).indicator (fun w ↦ ‖g w‖ ^ p) z) := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [hz, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
  rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hcr

private lemma lintegral_norm_one_sub_mul_exp_Ioo {t s C : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hcirc : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s) ≤ C) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s)) ≤
      ENNReal.ofReal C := by
  have hper : Function.Periodic (fun θ : ℝ ↦
      ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s)) (2 * Real.pi) := by
    intro θ; dsimp only
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift : ∫ θ in (-Real.pi)..Real.pi,
      ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-s) := by
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    rwa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  rw [← ofReal_integral_eq_lintegral_ofReal
      (((continuous_norm_one_sub_mul_exp_rpow ht0 ht1).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hshift]
  exact ENNReal.ofReal_le_ofReal hcirc

private lemma mul_one_sub_sq_rpow_le (α : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r * (1 - r ^ 2) ^ α ≤ max 1 ((2 : ℝ) ^ α) * (1 - r) ^ α := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rsq : (1 - r ^ 2) ^ α = (1 - r) ^ α * (1 + r) ^ α := by
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, Real.mul_rpow h1r.le (by linarith)]
  have h1pr : (1 + r) ^ α ≤ max 1 ((2 : ℝ) ^ α) := by
    rcases le_or_gt 0 α with hα0 | hα0
    · exact (Real.rpow_le_rpow (by linarith) (by linarith) hα0).trans (le_max_right _ _)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hα0.le).trans (le_max_left _ _)
  exact (mul_le_mul hr1.le (h1rsq ▸ mul_le_mul_of_nonneg_left h1pr (Real.rpow_nonneg h1r.le _))
    (Real.rpow_nonneg (by nlinarith) _) zero_le_one).trans_eq (by ring)

private lemma lintegral_enorm_rpow_eq_polar (α : ℝ) {p : ℝ} (hp : 0 ≤ p) {g : ℂ → ℂ}
    (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    ∫⁻ z, ‖g z‖ₑ ^ p ∂weightedDiskAreaMeasure α =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) * ‖g (circleMap 0 r θ)‖ₑ ^ p := by
  have hmeas_g : Measurable (fun z : ℂ ↦
      (ball (0 : ℂ) 1).indicator (fun w ↦ ‖g w‖ₑ ^ p) z) :=
    measurable_ball_indicator_enorm_rpow hp hg
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
  have hc0 : ∫⁻ z, ‖g z‖ₑ ^ p ∂weightedDiskAreaMeasure α =
      ∫⁻ z, (ball (0 : ℂ) 1).indicator (fun w ↦ ‖g w‖ₑ ^ p) z ∂weightedDiskAreaMeasure α :=
    lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by simp [hz])
  rw [hc0, weightedDiskAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      hw_meas.aemeasurable hmeas_g.aemeasurable,
    lintegral_diskAreaMeasure_eq_polar _ (hw_meas.mul hmeas_g)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  have hcm : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
  simp [hcm]

private lemma ofReal_norm_eq_lintegral_rpow {p α : ℝ} [Fact (1 ≤ p)] (hp0 : 0 < p)
    (g : DiskWeightedBergmanSpace p α) :
    ENNReal.ofReal ‖g‖ =
      (∫⁻ z, ‖(g : ℂ → ℂ) z‖ₑ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have heLp : eLpNorm (g : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) =
      (∫⁻ z, ‖(g : ℂ → ℂ) z‖ₑ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      g.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  rw [DiskWeightedBergmanSpace.norm_eq_eLpNorm, heLp, ENNReal.ofReal_toReal]
  rw [← heLp]
  exact g.memLp.eLpNorm_ne_top

/-- Quantitative weighted $L^p(A_\alpha)$ bound for `genHilbertIntegral b f` via the weighted Schur
test on `(0, 1)` and Minkowski's integral inequality (`-1 < α`, `1 < p`, `α + 2 < p * (b + 1)`).
-/
theorem lintegral_genHilbertIntegral_rpow_le {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : DiskWeightedBergmanSpace p α,
      ∫⁻ z, ‖genHilbertIntegral b f z‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤
        ENNReal.ofReal ((C * ‖f‖) ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ) ≤ p := hp.le
  have hα : -1 < α := Fact.out
  have hα2 : 0 < α + 2 := by linarith
  have hb : -1 < b := by nlinarith
  have hs_gt : 1 < p * (b + 1) := by linarith
  obtain ⟨C_circ, hC_circ, hcirc⟩ := intervalIntegral_norm_one_sub_mul_exp_rpow_le hs_gt
  obtain ⟨C_FR, hC_FR, hFR⟩ :=
    DiskWeightedBergmanSpace.exists_integral_circleSupNorm_rpow_mul_one_sub_rpow_le p α
  obtain ⟨γ, hu1, hv1, hu2, hv2⟩ := exists_schur_exponent hα hp hbp
  let q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < q := hpq.symm.pos
  let u₁ : ℝ := b - (α + 1) / p - γ * q
  let v₁ : ℝ := γ * q + α / p
  let u₂ : ℝ := α / p - γ * p
  let v₂ : ℝ := γ * p + b - (α + 1) / p
  let C₁ : ℝ := 2 ^ (u₁ + 1 + v₁) * ((u₁ + 1)⁻¹ + v₁⁻¹)
  let C₂ : ℝ := 2 ^ (u₂ + 1 + v₂) * ((u₂ + 1)⁻¹ + v₂⁻¹)
  have hC₁_nn : 0 ≤ C₁ := by
    have : 0 < u₁ + 1 := by dsimp [u₁]; linarith
    have : 0 < v₁ := by dsimp [v₁]; linarith
    dsimp [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := by
    have : 0 < u₂ + 1 := by dsimp [u₂]; linarith
    have : 0 < v₂ := by dsimp [v₂]; linarith
    dsimp [C₂]; positivity
  let K_rad : ℝ := Real.pi⁻¹ * max 1 ((2 : ℝ) ^ α) * C_circ
  have hK_rad_nn : 0 ≤ K_rad := by
    dsimp [K_rad]; positivity [Real.pi_pos, Real.rpow_nonneg zero_le_two α]
  let C_tot : ℝ := (K_rad * (C₁ ^ (1 / q) * C₂ ^ (1 / p)) ^ p * C_FR) ^ (1 / p)
  have hC_tot_nn : 0 ≤ C_tot := Real.rpow_nonneg (by positivity) _
  refine ⟨C_tot, hC_tot_nn, fun f ↦ ?_⟩
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let μθ : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
  have hS_meas : Measurable ((Ioo (0 : ℝ) 1).indicator (circleSupNorm f)) :=
    measurable_indicator_circleSupNorm_Ioo f.continuousOn
  have hmeas_G : Measurable (fun z : ℂ ↦
      (ball (0 : ℂ) 1).indicator (fun w ↦ ‖genHilbertIntegral b f w‖ₑ ^ p) z) :=
    measurable_ball_indicator_enorm_rpow hp0.le
      (differentiableOn_genHilbertIntegral hbp f).continuousOn
  have hpolar : ∫⁻ z, ‖genHilbertIntegral b f z‖ₑ ^ p ∂weightedDiskAreaMeasure α =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) *
            ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p :=
    lintegral_enorm_rpow_eq_polar α hp0.le (differentiableOn_genHilbertIntegral hbp f).continuousOn
  -- Bound the inner `θ`-integral for each `r ∈ (0, 1)` using Minkowski + circle bound.
  let g_schur : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (circleSupNorm f) t * (1 - t) ^ ((α + 1) / p))
  let K_schur : ℝ → ℝ → ℝ≥0∞ := fun r t ↦
    ENNReal.ofReal ((1 - r) ^ (α / p) * (1 - t) ^ (b - (α + 1) / p) /
      (1 - t * r) ^ (b + 1 - 1 / p))
  have hinner_bd : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) *
            ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p ≤
        ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * C_circ) *
          (∫⁻ t, K_schur r t * g_schur t ∂μ) ^ p := fun r ⟨hr0, hr1⟩ ↦ by
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    let F_θ : ℝ → ℝ → ℝ≥0∞ := fun θ t ↦
      ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (circleSupNorm f) t * (1 - t) ^ b *
        ‖(1 : ℂ) - ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-(b + 1)))
    have hF_meas : Measurable (Function.uncurry F_θ) := by
      refine ENNReal.measurable_ofReal.comp ?_
      refine ((hS_meas.comp measurable_snd).mul
        (((continuous_const.sub continuous_id).measurable.pow_const b).comp measurable_snd)).mul ?_
      exact ((continuous_const.sub ((Complex.continuous_ofReal.comp
        (continuous_snd.mul continuous_const)).mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            continuous_fst))))).norm.measurable.pow_const (-(b + 1)))
    have hpt_enorm : ∀ θ : ℝ, ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ≤ ∫⁻ t, F_θ θ t ∂μ :=
      fun θ ↦ by
        rw [genHilbertIntegral_def, intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine (eNorm_integral_le_lintegral_eNorm _).trans
          (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_))
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have htr : ‖((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
          rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg ht.1.le hr0.le),
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (mul_le_of_le_one_left hr0.le ht.2.le).trans_lt hr1
        have hden_ne : (1 : ℂ) - ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
          fun h0 ↦ by rw [← sub_eq_zero.mp h0, norm_one] at htr; exact lt_irrefl 1 htr
        have hcm_eq : (t : ℂ) * circleMap 0 r θ =
            ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
          rw [circleMap_zero, Complex.ofReal_mul, mul_comm (θ : ℂ) Complex.I]; ring
        have hsup : ‖f (t : ℂ)‖ ≤ (Ioo (0 : ℝ) 1).indicator (circleSupNorm f) t := by
          rw [indicator_of_mem ht]
          refine norm_apply_le_circleSupNorm (f.continuousOn.mono
            (sphere_subset_closedBall.trans (closedBall_subset_ball ht.2))) ?_
          rw [mem_sphere_zero_iff_norm, Complex.norm_of_nonneg ht.1.le]
        have heq_norm :
            ‖f (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) /
                (1 - (t : ℂ) * circleMap 0 r θ) ^ ((b + 1 : ℝ) : ℂ)‖ =
              ‖f (t : ℂ)‖ * (1 - t) ^ b *
                ‖(1 : ℂ) - ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-(b + 1)) := by
          rw [hcm_eq, norm_div, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg h1t.le _),
            Complex.norm_cpow_of_ne_zero hden_ne, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            Real.exp_zero, div_one, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]
        rw [← ofReal_norm, heq_norm]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsup (Real.rpow_nonneg h1t.le _))
          (Real.rpow_nonneg (norm_nonneg _) _))
    have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := μθ) (ν := μ)
      hF_meas.aemeasurable hp1
    have hθ_pow : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p ≤
        ENNReal.ofReal C_circ *
          (∫⁻ t, ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (circleSupNorm f) t * (1 - t) ^ b /
            (1 - t * r) ^ (b + 1 - 1 / p)) ∂μ) ^ p := by
      have h1 : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p) ^ (1 / p) ≤
          ∫⁻ t, (∫⁻ θ in Ioo (-Real.pi) Real.pi, F_θ θ t ^ p) ^ (1 / p) ∂μ :=
        (ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioo fun θ _ ↦
          ENNReal.rpow_le_rpow (hpt_enorm θ) hp0.le) (by positivity)).trans hmink
      have hinner_t : ∀ t ∈ Ioo (0 : ℝ) 1,
          (∫⁻ θ in Ioo (-Real.pi) Real.pi, F_θ θ t ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C_circ ^ (1 / p)) *
              ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (circleSupNorm f) t * (1 - t) ^ b /
                (1 - t * r) ^ (b + 1 - 1 / p)) := fun t ht ↦ by
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have htr0 : 0 ≤ t * r := mul_nonneg ht.1.le hr0.le
        have htr1 : t * r < 1 := (mul_le_of_le_one_left hr0.le ht.2.le).trans_lt hr1
        have h1tr : 0 < 1 - t * r := sub_pos.mpr htr1
        let c_t : ℝ := (Ioo (0 : ℝ) 1).indicator (circleSupNorm f) t * (1 - t) ^ b
        have hc_t_nn : 0 ≤ c_t :=
          mul_nonneg (Set.indicator_nonneg (fun s _ ↦ circleSupNorm_nonneg (f : ℂ → ℂ) s) t)
            (Real.rpow_nonneg h1t.le _)
        have hcongr_θ : ∀ θ : ℝ, F_θ θ t ^ p = ENNReal.ofReal (c_t ^ p) *
            ENNReal.ofReal (‖(1 : ℂ) - ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^
              (-(p * (b + 1)))) := fun θ ↦ by
          dsimp only [F_θ, c_t]
          rw [ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg hc_t_nn (Real.rpow_nonneg (norm_nonneg _) _)) hp0.le,
            Real.mul_rpow hc_t_nn (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hc_t_nn _)]
          congr 2; ring_nf
        simp_rw [hcongr_θ]
        rw [lintegral_const_mul _
          ((continuous_norm_one_sub_mul_exp_rpow htr0 htr1).measurable.ennreal_ofReal)]
        have hlint_θ := lintegral_norm_one_sub_mul_exp_Ioo htr0 htr1
          (hcirc (t := t * r) ⟨htr0, htr1⟩)
        calc (ENNReal.ofReal (c_t ^ p) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, _) ^ (1 / p)
            ≤ (ENNReal.ofReal (c_t ^ p) *
                ENNReal.ofReal (C_circ / (1 - t * r) ^ (p * (b + 1) - 1))) ^ (1 / p) :=
              ENNReal.rpow_le_rpow (mul_le_mul_right hlint_θ _) (by positivity)
          _ = ENNReal.ofReal (C_circ ^ (1 / p)) *
                ENNReal.ofReal (c_t / (1 - t * r) ^ (b + 1 - 1 / p)) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc_t_nn _),
                ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hc_t_nn _)
                  (div_nonneg hC_circ.le (Real.rpow_nonneg h1tr.le _))) (by positivity),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_circ.le _)]
              congr 1
              rw [Real.mul_rpow (Real.rpow_nonneg hc_t_nn _)
                  (div_nonneg hC_circ.le (Real.rpow_nonneg h1tr.le _)),
                ← Real.rpow_mul hc_t_nn, mul_one_div_cancel hp0.ne', Real.rpow_one,
                Real.div_rpow hC_circ.le (Real.rpow_nonneg h1tr.le _), ← Real.rpow_mul h1tr.le,
                show (p * (b + 1) - 1) * (1 / p) = b + 1 - 1 / p by field_simp [hp0.ne']]; ring
      have h2 : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (C_circ ^ (1 / p)) *
            ∫⁻ t, ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (circleSupNorm f) t * (1 - t) ^ b /
              (1 - t * r) ^ (b + 1 - 1 / p)) ∂μ := by
        refine h1.trans ((setLIntegral_mono_ae' measurableSet_Ioo
          (Eventually.of_forall hinner_t)).trans_eq ?_)
        exact lintegral_const_mul' (ENNReal.ofReal (C_circ ^ (1 / p))) _ ENNReal.ofReal_ne_top
      calc ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p
          = ((∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p) ^ (1 / p)) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal (C_circ ^ (1 / p)) * ∫⁻ t, _ ∂μ) ^ p :=
            ENNReal.rpow_le_rpow h2 hp0.le
        _ = ENNReal.ofReal C_circ * (∫⁻ t, _ ∂μ) ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC_circ.le _) hp0.le,
              ← Real.rpow_mul hC_circ.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hweight_r : ENNReal.ofReal r *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) *
              ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p =
        ENNReal.ofReal (r * (1 - r ^ 2) ^ α) *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p := by
      have hcongr : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
        rw [norm_circleMap_zero, abs_of_pos hr0]
      simp_rw [hcongr]
      have hcm_meas : Measurable (fun θ : ℝ ↦ ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p) := by
        have hcm : Measurable (fun θ : ℝ ↦ circleMap 0 r θ) := (continuous_circleMap 0 r).measurable
        have heq_θ : (fun θ : ℝ ↦ ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p) =
            fun θ ↦ (ball (0 : ℂ) 1).indicator (fun w ↦ ‖genHilbertIntegral b f w‖ₑ ^ p)
              (circleMap 0 r θ) := by
          ext θ
          have hc : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
          simp [hc]
        rw [heq_θ]
        exact hmeas_G.comp hcm
      rw [lintegral_const_mul _ hcm_meas, ← mul_assoc, ← ENNReal.ofReal_mul hr0.le]
    have hr_le : r * (1 - r ^ 2) ^ α ≤ max 1 ((2 : ℝ) ^ α) * (1 - r) ^ α :=
      mul_one_sub_sq_rpow_le α hr0 hr1
    have hfactor : ENNReal.ofReal ((1 - r) ^ α) *
          (∫⁻ t, ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (circleSupNorm f) t * (1 - t) ^ b /
            (1 - t * r) ^ (b + 1 - 1 / p)) ∂μ) ^ p =
        (∫⁻ t, K_schur r t * g_schur t ∂μ) ^ p := by
      rw [show (1 - r) ^ α = ((1 - r) ^ (α / p)) ^ p by
        rw [← Real.rpow_mul h1r.le, div_mul_cancel₀ _ hp0.ne'],
        ← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1r.le _) hp0.le,
        ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ← lintegral_const_mul' (ENNReal.ofReal ((1 - r) ^ (α / p))) _ ENNReal.ofReal_ne_top]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1tr : 0 < 1 - t * r := by nlinarith [ht.1, ht.2]
      dsimp only [K_schur, g_schur]
      rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.rpow_nonneg h1r.le _)
          (Real.rpow_nonneg h1t.le _)) (Real.rpow_nonneg h1tr.le _)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h1r.le _)]
      congr 1
      rw [show (1 - t) ^ b = (1 - t) ^ (b - (α + 1) / p) * (1 - t) ^ ((α + 1) / p) by
        rw [← Real.rpow_add h1t]; ring_nf]
      ring
    rw [hweight_r]
    calc ENNReal.ofReal (r * (1 - r ^ 2) ^ α) *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖genHilbertIntegral b f (circleMap 0 r θ)‖ₑ ^ p
        ≤ ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * (1 - r) ^ α) *
            (ENNReal.ofReal C_circ *
              (∫⁻ t, ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (circleSupNorm f) t *
                (1 - t) ^ b / (1 - t * r) ^ (b + 1 - 1 / p)) ∂μ) ^ p) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hr_le) hθ_pow bot_le bot_le
      _ = ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * C_circ) *
            (ENNReal.ofReal ((1 - r) ^ α) *
              (∫⁻ t, ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (circleSupNorm f) t *
                (1 - t) ^ b / (1 - t * r) ^ (b + 1 - 1 / p)) ∂μ) ^ p) := by
          rw [ENNReal.ofReal_mul (by positivity [Real.rpow_nonneg zero_le_two α]),
            ENNReal.ofReal_mul (by positivity [Real.rpow_nonneg zero_le_two α])]; ring
      _ = ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * C_circ) * (∫⁻ t, K_schur r t * g_schur t ∂μ) ^ p :=
          by rw [hfactor]
  -- Apply WeightedSchur on `μ = volume.restrict (Ioo 0 1)`.
  have hK_meas : AEMeasurable (Function.uncurry K_schur) (μ.prod μ) :=
    (ENNReal.measurable_ofReal.comp
      ((((measurable_const.sub measurable_fst).pow_const (α / p)).mul
        ((measurable_const.sub measurable_snd).pow_const (b - (α + 1) / p))).div
        ((measurable_const.sub (measurable_snd.mul measurable_fst)).pow_const
          (b + 1 - 1 / p)))).aemeasurable
  let h₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((1 - t) ^ (-γ))
  let h₂ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((1 - r) ^ (-γ))
  have hh_meas : Measurable h₁ :=
    ENNReal.measurable_ofReal.comp ((continuous_const.sub continuous_id).measurable.pow_const (-γ))
  have hh₁_pos : ∀ᵐ t ∂μ, 0 < h₁ t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
  have hh₁_top : ∀ᵐ t ∂μ, h₁ t ≠ ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have hrow : ∀ᵐ r ∂μ, ∫⁻ t, K_schur r t ^ ((1 / q) * q) * h₁ t ^ q ∂μ ≤
      ENNReal.ofReal C₁ * h₂ r ^ q := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    simp_rw [one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1, K_schur r t * h₁ t ^ q =
        ENNReal.ofReal ((1 - r) ^ (α / p)) *
          ENNReal.ofReal ((1 - t) ^ u₁ / (1 - t * r) ^ (u₁ + 1 + v₁)) := fun t ht ↦ by
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1tr : 0 < 1 - t * r := by nlinarith [ht.1, ht.2, hr.1, hr.2]
      dsimp only [K_schur, h₁, u₁, v₁]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1t.le _) hq0.le,
        ← Real.rpow_mul h1t.le,
        ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.rpow_nonneg h1r.le _)
          (Real.rpow_nonneg h1t.le _)) (Real.rpow_nonneg h1tr.le _)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h1r.le _)]
      congr 1
      have hnum : (1 - t) ^ (b - (α + 1) / p) * (1 - t) ^ (-γ * q) =
          (1 - t) ^ (b - (α + 1) / p - γ * q) := by
        rw [← Real.rpow_add h1t]; ring_nf
      have hexp_eq : b - (α + 1) / p - γ * q + 1 + (γ * q + α / p) = b + 1 - 1 / p := by
        field_simp [hp0.ne']; ring
      rw [hexp_eq, div_mul_eq_mul_div, mul_assoc ((1 - r) ^ (α / p)), hnum, mul_div_assoc]
    have hsub := integral_one_sub_rpow_div_one_sub_mul_le hu1 hv1 hr.1.le hr.2
    calc ∫⁻ t, K_schur r t * h₁ t ^ q ∂μ
        = ENNReal.ofReal ((1 - r) ^ (α / p)) *
            ∫⁻ t in Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((1 - t) ^ u₁ / (1 - t * r) ^ (u₁ + 1 + v₁)) := by
          exact (setLIntegral_congr_fun measurableSet_Ioo hcongr).trans
            (lintegral_const_mul' (ENNReal.ofReal ((1 - r) ^ (α / p))) _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal ((1 - r) ^ (α / p)) *
            ENNReal.ofReal (C₁ * (1 - r) ^ (-v₁)) := by
          gcongr
          rw [← ofReal_integral_eq_lintegral_ofReal hsub.1 ((ae_restrict_mem measurableSet_Ioo).mono
            fun t ht ↦ div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
              (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hr.1, hr.2]) _))]
          exact ENNReal.ofReal_le_ofReal hsub.2
      _ = ENNReal.ofReal C₁ * h₂ r ^ q := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1r.le _),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1r.le _) hq0.le,
            ← Real.rpow_mul h1r.le, ← ENNReal.ofReal_mul hC₁_nn]
          congr 1
          rw [mul_left_comm, ← Real.rpow_add h1r]; dsimp [v₁]; ring_nf
  have hcol : ∀ᵐ t ∂μ, ∫⁻ r, K_schur r t ^ ((1 / p) * p) * h₂ r ^ p ∂μ ≤
      ENNReal.ofReal C₂ * h₁ t ^ p := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    simp_rw [one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hcongr : ∀ r ∈ Ioo (0 : ℝ) 1, K_schur r t * h₂ r ^ p =
        ENNReal.ofReal ((1 - t) ^ (b - (α + 1) / p)) *
          ENNReal.ofReal ((1 - r) ^ u₂ / (1 - r * t) ^ (u₂ + 1 + v₂)) := fun r hr ↦ by
      have h1r : 0 < 1 - r := sub_pos.mpr hr.2
      have h1tr : 0 < 1 - t * r := by nlinarith [ht.1, ht.2, hr.1, hr.2]
      dsimp only [K_schur, h₂, u₂, v₂]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1r.le _) hp0.le,
        ← Real.rpow_mul h1r.le,
        ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.rpow_nonneg h1r.le _)
          (Real.rpow_nonneg h1t.le _)) (Real.rpow_nonneg h1tr.le _)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h1t.le _)]
      congr 1
      have hnum : (1 - r) ^ (α / p) * (1 - r) ^ (-γ * p) = (1 - r) ^ (α / p - γ * p) := by
        rw [← Real.rpow_add h1r]; ring_nf
      have hexp_eq : α / p - γ * p + 1 + (γ * p + b - (α + 1) / p) = b + 1 - 1 / p := by
        field_simp [hp0.ne']; ring
      have hnum' : (1 - r) ^ (α / p) * (1 - t) ^ (b - (α + 1) / p) * (1 - r) ^ (-γ * p) =
          (1 - t) ^ (b - (α + 1) / p) * (1 - r) ^ (α / p - γ * p) := by
        calc (1 - r) ^ (α / p) * (1 - t) ^ (b - (α + 1) / p) * (1 - r) ^ (-γ * p)
            = (1 - t) ^ (b - (α + 1) / p) * ((1 - r) ^ (α / p) * (1 - r) ^ (-γ * p)) := by ring
          _ = _ := by rw [hnum]
      rw [hexp_eq, mul_comm (r : ℝ) t, div_mul_eq_mul_div, hnum', mul_div_assoc]
    have hsub := integral_one_sub_rpow_div_one_sub_mul_le hu2 hv2 ht.1.le ht.2
    calc ∫⁻ r, K_schur r t * h₂ r ^ p ∂μ
        = ENNReal.ofReal ((1 - t) ^ (b - (α + 1) / p)) *
            ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((1 - r) ^ u₂ / (1 - r * t) ^ (u₂ + 1 + v₂)) := by
          exact (setLIntegral_congr_fun measurableSet_Ioo hcongr).trans
            (lintegral_const_mul' (ENNReal.ofReal ((1 - t) ^ (b - (α + 1) / p))) _
              ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal ((1 - t) ^ (b - (α + 1) / p)) *
            ENNReal.ofReal (C₂ * (1 - t) ^ (-v₂)) := by
          gcongr
          rw [← ofReal_integral_eq_lintegral_ofReal hsub.1 ((ae_restrict_mem measurableSet_Ioo).mono
            fun r hr ↦ div_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
              (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hr.1, hr.2]) _))]
          exact ENNReal.ofReal_le_ofReal hsub.2
      _ = ENNReal.ofReal C₂ * h₁ t ^ p := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1t.le _),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1t.le _) hp0.le,
            ← Real.rpow_mul h1t.le, ← ENNReal.ofReal_mul hC₂_nn]
          congr 1
          rw [mul_left_comm, ← Real.rpow_add h1t]; dsimp [v₂]; ring_nf
  have hg_meas : AEMeasurable g_schur μ :=
    (ENNReal.measurable_ofReal.comp
      (hS_meas.mul ((continuous_const.sub continuous_id).measurable.pow_const
        ((α + 1) / p)))).aemeasurable
  have hschur := MeasureTheory.lintegral_rpow_lintegral_mul_le_weighted hK_meas hp hpq le_rfl
    (by positivity) (by positivity)
    (by simpa only [one_div, add_comm] using hpq.inv_add_inv_eq_one)
    hh_meas.aemeasurable hh₁_pos hh₁_top hh_meas.aemeasurable hrow hcol hg_meas
  have hschur_p : ∫⁻ r, (∫⁻ t, K_schur r t * g_schur t ∂μ) ^ p ∂μ ≤
      ENNReal.ofReal ((C₁ ^ (1 / q) * C₂ ^ (1 / p)) ^ p) * ∫⁻ t, g_schur t ^ p ∂μ := by
    calc ∫⁻ r, (∫⁻ t, K_schur r t * g_schur t ∂μ) ^ p ∂μ
        = ((∫⁻ r, (∫⁻ t, K_schur r t * g_schur t ∂μ) ^ p ∂μ) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal C₁ ^ (1 / q) * ENNReal.ofReal C₂ ^ (1 / p) *
            (∫⁻ t, g_schur t ^ p ∂μ) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hschur hp0.le
      _ = ENNReal.ofReal ((C₁ ^ (1 / q) * C₂ ^ (1 / p)) ^ p) * ∫⁻ t, g_schur t ^ p ∂μ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ← ENNReal.rpow_mul (∫⁻ t, g_schur t ^ p ∂μ), one_div_mul_cancel hp0.ne',
            ENNReal.rpow_one, Real.mul_rpow (Real.rpow_nonneg hC₁_nn _) (Real.rpow_nonneg hC₂_nn _),
            ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hC₁_nn _) _),
            ← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC₁_nn _) hp0.le,
            ← ENNReal.ofReal_rpow_of_nonneg hC₁_nn (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC₂_nn _) hp0.le,
            ← ENNReal.ofReal_rpow_of_nonneg hC₂_nn (by positivity)]
  have hFR_enn : ∫⁻ t, g_schur t ^ p ∂μ ≤ ENNReal.ofReal (C_FR * ‖f‖ ^ p) := by
    have hf_fr := hFR f
    have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1, g_schur t ^ p =
        ENNReal.ofReal (circleSupNorm f t ^ p * (1 - t) ^ (α + 1)) := fun t ht ↦ by
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      dsimp only [g_schur]
      rw [indicator_of_mem ht, ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (circleSupNorm_nonneg _ _) (Real.rpow_nonneg h1t.le _)) hp0.le,
        Real.mul_rpow (circleSupNorm_nonneg _ _) (Real.rpow_nonneg h1t.le _),
        ← Real.rpow_mul h1t.le, div_mul_cancel₀ _ hp0.ne']
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hf_fr.1 ((ae_restrict_mem measurableSet_Ioo).mono
        fun t ht ↦ mul_nonneg (Real.rpow_nonneg (circleSupNorm_nonneg _ _) _)
          (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))]
    exact ENNReal.ofReal_le_ofReal hf_fr.2
  calc ∫⁻ z, ‖genHilbertIntegral b f z‖ₑ ^ p ∂weightedDiskAreaMeasure α
      ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r,
          ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * C_circ) *
            (∫⁻ t, K_schur r t * g_schur t ∂μ) ^ p ∂μ := by
        rw [hpolar]; exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hinner_bd) _
    _ = ENNReal.ofReal K_rad * ∫⁻ r, (∫⁻ t, K_schur r t * g_schur t ∂μ) ^ p ∂μ := by
        rw [lintegral_const_mul' (ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * C_circ)) _
            ENNReal.ofReal_ne_top,
          ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le,
          ← mul_assoc Real.pi⁻¹]
    _ ≤ ENNReal.ofReal K_rad *
          (ENNReal.ofReal ((C₁ ^ (1 / q) * C₂ ^ (1 / p)) ^ p) * ENNReal.ofReal (C_FR * ‖f‖ ^ p)) :=
        mul_le_mul_right (hschur_p.trans (mul_le_mul_right hFR_enn _)) _
    _ = ENNReal.ofReal ((C_tot * ‖f‖) ^ p) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hC₁_nn _)
            (Real.rpow_nonneg hC₂_nn _)) _),
          ← ENNReal.ofReal_mul hK_rad_nn]
        congr 1
        rw [Real.mul_rpow hC_tot_nn (norm_nonneg f), ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
        ring

/-- For `-1 < α`, `1 < p`, and `α + 2 < p * (b + 1)`, `genHilbertIntegral b f` belongs to
$L^p(\mathbb{D}, \mathrm{d}A_\alpha)$ for every `f : DiskWeightedBergmanSpace p α`. -/
theorem memLp_genHilbertIntegral {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) :
    MemLp (genHilbertIntegral b f) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C, hC_nn, hbd⟩ := lintegral_genHilbertIntegral_rpow_le (b := b) (p := p) (α := α) hp hbp
  have hmeas := aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
    (α := α) (differentiableOn_genHilbertIntegral hbp f).continuousOn
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le)
    ((hbd f).trans_lt ENNReal.ofReal_lt_top).ne

/-- Positive Schur-test norm bound constant for `genHilbertIntegral b` on
`DiskWeightedBergmanSpace p α`. -/
noncomputable def genHilbertBoundConst (b p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) : ℝ :=
  (lintegral_genHilbertIntegral_rpow_le (b := b) (p := p) (α := α) hp hbp).choose

private lemma genHilbertBoundConst_spec {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) :
    0 ≤ genHilbertBoundConst b p α hp hbp ∧
      ∀ f : DiskWeightedBergmanSpace p α,
        ∫⁻ z, ‖genHilbertIntegral b f z‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤
          ENNReal.ofReal ((genHilbertBoundConst b p α hp hbp * ‖f‖) ^ p) :=
  (lintegral_genHilbertIntegral_rpow_le (b := b) (p := p) (α := α) hp hbp).choose_spec

private lemma norm_genHilbertOp_bound {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) :
    ‖DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (genHilbertIntegral b f)
        (differentiableOn_genHilbertIntegral hbp f) (memLp_genHilbertIntegral hp hbp f)‖ ≤
      genHilbertBoundConst b p α hp hbp * ‖f‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨hC_nn, hbd⟩ := genHilbertBoundConst_spec hp hbp
  let F : DiskWeightedBergmanSpace p α :=
    DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (genHilbertIntegral b f)
      (differentiableOn_genHilbertIntegral hbp f) (memLp_genHilbertIntegral hp hbp f)
  have hlint : ∫⁻ z, ‖(F : ℂ → ℂ) z‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤
      ENNReal.ofReal ((genHilbertBoundConst b p α hp hbp * ‖f‖) ^ p) := by
    refine (lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
      dsimp only [F]
      rw [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz])).trans_le
      (hbd f)
  have heLp : eLpNorm (F : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ≤
      ENNReal.ofReal (genHilbertBoundConst b p α hp hbp * ‖f‖) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      F.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    calc (∫⁻ z, ‖(F : ℂ → ℂ) z‖ₑ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p)
        ≤ (ENNReal.ofReal ((genHilbertBoundConst b p α hp hbp * ‖f‖) ^ p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = ENNReal.ofReal (genHilbertBoundConst b p α hp hbp * ‖f‖) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg
              (mul_nonneg hC_nn (norm_nonneg f)) _) (by positivity),
            ← Real.rpow_mul (mul_nonneg hC_nn (norm_nonneg f)), mul_one_div_cancel hp0.ne',
            Real.rpow_one]
  rw [DiskWeightedBergmanSpace.norm_eq_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC_nn (norm_nonneg f)))

/-- Bounded generalized Hilbert operator `genHilbertCLM` on `DiskWeightedBergmanSpace p α`
for `-1 < α`, `1 < p`, and `α + 2 < p * (b + 1)`. -/
def genHilbertCLM (b p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) :
    DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (genHilbertIntegral b f)
        (differentiableOn_genHilbertIntegral hbp f) (memLp_genHilbertIntegral hp hbp f)
      map_add' := fun f g ↦ DiskWeightedBergmanSpace.ext fun z hz ↦ by
        simp only [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
          DiskWeightedBergmanSpace.add_apply, genHilbertIntegral_def, add_mul, add_div]
        exact intervalIntegral.integral_add (intervalIntegrable_genHilbertIntegral_fun hbp f hz)
          (intervalIntegrable_genHilbertIntegral_fun hbp g hz)
      map_smul' := fun c f ↦ DiskWeightedBergmanSpace.ext fun z hz ↦ by
        simp only [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz,
          DiskWeightedBergmanSpace.smul_apply, genHilbertIntegral_def, mul_assoc, mul_div_assoc,
          intervalIntegral.integral_const_mul, RingHom.id_apply] }
    (genHilbertBoundConst b p α hp hbp) (fun f ↦ by exact norm_genHilbertOp_bound hp hbp f)

/-- Definitional expansion of `genHilbertCLM`. -/
theorem genHilbertCLM_def {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    genHilbertCLM b p α hp hbp f z = (ball (0 : ℂ) 1).indicator (genHilbertIntegral b f) z := rfl

@[simp, grind =]
theorem genHilbertCLM_apply_of_mem {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genHilbertCLM b p α hp hbp f z = genHilbertIntegral b f z := by
  rw [genHilbertCLM_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `genHilbertCLM b p α hp hbp f` vanishes. -/
@[grind =]
theorem genHilbertCLM_apply_of_notMem {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    genHilbertCLM b p α hp hbp f z = 0 :=
  (genHilbertCLM b p α hp hbp f).eq_zero_of_notMem hz

/-- Exact matrix-series identity for the `n`-th Taylor coefficient of `genHilbertCLM` under
`Summable`. -/
theorem taylorCoeffCLM_genHilbertCLM {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (f : DiskWeightedBergmanSpace p α) (n : ℕ)
    (hsumm : Summable (fun k : ℕ ↦
      (genHilbertCoeff b n k : ℂ) * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f)) :
    DiskWeightedBergmanSpace.taylorCoeffCLM p α n (genHilbertCLM b p α hp hbp f) =
      ∑' k : ℕ, (genHilbertCoeff b n k : ℂ) * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f := by
  have hev : (genHilbertCLM b p α hp hbp f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] genHilbertIntegral b f := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact genHilbertCLM_apply_of_mem hp hbp f hz
  rw [DiskWeightedBergmanSpace.taylorCoeffCLM_apply, hev.iteratedDeriv_eq n]
  exact taylorCoeff_genHilbertIntegral_eq_tsum hbp f n hsumm

/-- Action of `genHilbertCLM` on the Taylor coefficients of monomials. -/
theorem taylorCoeffCLM_genHilbertCLM_monomial {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (n m : ℕ) :
    DiskWeightedBergmanSpace.taylorCoeffCLM p α n
        (genHilbertCLM b p α hp hbp (DiskWeightedBergmanSpace.monomial p α m)) =
      (genHilbertCoeff b n m : ℂ) := by
  have hsumm : Summable (fun k : ℕ ↦ (genHilbertCoeff b n k : ℂ) *
      DiskWeightedBergmanSpace.taylorCoeffCLM p α k (DiskWeightedBergmanSpace.monomial p α m)) := by
    refine summable_of_ne_finset_zero (s := {m}) fun k hk ↦ ?_
    rw [DiskWeightedBergmanSpace.taylorCoeffCLM_monomial]
    simp [Finset.mem_singleton.not.mp hk]
  rw [taylorCoeffCLM_genHilbertCLM hp hbp _ n hsumm, tsum_eq_single m]
  · rw [DiskWeightedBergmanSpace.taylorCoeffCLM_monomial]; simp
  · intro k hk
    rw [DiskWeightedBergmanSpace.taylorCoeffCLM_monomial]
    simp [hk]

end SchurBoundedness

/-! ### 5. Boundedness Characterization (Proposition 2.1) -/

section Proposition21

private lemma exists_powerSubOne_weightedBergman {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ (α + 1) / (2 * p)) :
    ∃ f : DiskWeightedBergmanSpace p α,
      (∀ z ∈ ball (0 : ℂ) 1, f z = (1 - z) ^ (-(((α + 2) / p - δ : ℝ) : ℂ))) ∧
      ‖f‖ ≤ ((Real.pi⁻¹ * max 1 ((2 : ℝ) ^ α) *
        max (4 * Real.pi) (2 ^ ((α + 2) / 2 + 1) * Real.pi / ((α + 1) / 2)) / p) ^ (1 / p)) *
        δ ^ (-(1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα1 : 0 < α + 1 := alpha_add_one_pos_bd (α := α)
  let s : ℝ := (α + 2) / p - δ
  let t_exp : ℝ := p * s
  have ht_eq : t_exp = α + 2 - p * δ := by dsimp [t_exp, s]; field_simp [hp0.ne']
  have ht_lo : 1 + (α + 1) / 2 ≤ t_exp := by
    have hpd : p * δ ≤ (α + 1) / 2 := by
      have h1 : δ * p ≤ (α + 1) / 2 := (le_div_iff₀ hp0).mp (by
        simpa only [div_div, mul_comm p 2] using hδ1)
      linarith
    linarith [ht_eq]
  have ht_hi : t_exp ≤ α + 2 := by nlinarith [ht_eq]
  have ht1 : 1 < t_exp := by linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ (-(s : ℂ))) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const fun z hz ↦
      Or.inl <| by dsimp; linarith [Complex.re_le_norm z, mem_ball_zero_iff.mp hz]
  let K₀ : ℝ := max (4 * Real.pi) (2 ^ ((α + 2) / 2 + 1) * Real.pi / ((α + 1) / 2))
  have hK₀_ge : max (4 * Real.pi) (2 ^ (t_exp / 2 + 1) * Real.pi / (t_exp - 1)) ≤ K₀ :=
    max_le (le_max_left _ _) ((le_max_right _ _).trans' (div_le_div₀ (by positivity [Real.pi_pos])
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        Real.pi_pos.le) (by linarith) (by linarith)))
  have hlint_bd : ∫⁻ z, ‖(1 - z) ^ (-(s : ℂ))‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤
      ENNReal.ofReal (Real.pi⁻¹ * max 1 ((2 : ℝ) ^ α) * K₀ / (p * δ)) := by
    rw [lintegral_enorm_rpow_eq_polar α hp0.le hdiff.continuousOn]
    have hrad_bd : ∀ r ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) *
              ‖(1 - circleMap 0 r θ) ^ (-(s : ℂ))‖ₑ ^ p ≤
          ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * K₀ * (1 - r) ^ (p * δ - 1)) := fun r ⟨hr0, hr1⟩ ↦ by
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      have hcongr_norm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
        rw [norm_circleMap_zero, abs_of_pos hr0]
      have hpt_θ : ∀ θ : ℝ, ‖(1 - circleMap 0 r θ) ^ (-(s : ℂ))‖ₑ ^ p =
          ENNReal.ofReal (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-t_exp)) :=
        fun θ ↦ by
          have hne : (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
            intro h0
            have h1 : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
              rw [norm_mul, Complex.norm_of_nonneg hr0.le, mul_comm Complex.I,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            rw [← sub_eq_zero.mp h0, norm_one] at h1; linarith
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
            circleMap_zero, mul_comm (θ : ℂ) Complex.I, Complex.norm_cpow_of_ne_zero hne,
            Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
            mul_zero, Real.exp_zero, div_one, ← Real.rpow_mul (norm_nonneg _),
            show -s * p = -t_exp by dsimp [t_exp]; ring]
      have hθ_eq : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) *
              ‖(1 - circleMap 0 r θ) ^ (-(s : ℂ))‖ₑ ^ p =
          ENNReal.ofReal ((1 - r ^ 2) ^ α) * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal
              (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-t_exp)) := by
        rw [← lintegral_const_mul _
          ((continuous_norm_one_sub_mul_exp_rpow hr0.le hr1).measurable.ennreal_ofReal)]
        exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by rw [hcongr_norm, hpt_θ]
      have hcirc_r : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-t_exp)) ≤
          ENNReal.ofReal (K₀ / (1 - r) ^ (t_exp - 1)) :=
        lintegral_norm_one_sub_mul_exp_Ioo hr0.le hr1
          ((norm_one_sub_mul_exp_rpow_le_explicit ht1 hr0.le hr1).trans
            (div_le_div_of_nonneg_right hK₀_ge (Real.rpow_nonneg h1r.le _)))
      rw [hθ_eq, ← mul_assoc, ← ENNReal.ofReal_mul hr0.le]
      refine (mul_le_mul (ENNReal.ofReal_le_ofReal (mul_one_sub_sq_rpow_le α hr0 hr1)) hcirc_r
        bot_le bot_le).trans_eq ?_
      have h2α : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg zero_le_two α
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp : (1 - r) ^ α * (1 - r) ^ (-(t_exp - 1)) = (1 - r) ^ (p * δ - 1) := by
        rw [← Real.rpow_add h1r, show α + -(t_exp - 1) = p * δ - 1 by linarith [ht_eq]]
      calc max 1 ((2 : ℝ) ^ α) * (1 - r) ^ α * (K₀ / (1 - r) ^ (t_exp - 1))
          = max 1 ((2 : ℝ) ^ α) * K₀ * ((1 - r) ^ α * (1 - r) ^ (-(t_exp - 1))) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg h1r.le]; ring
        _ = max 1 ((2 : ℝ) ^ α) * K₀ * (1 - r) ^ (p * δ - 1) := by rw [hexp]
    have hint_rpow : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (p * δ - 1)) (Ioo (0 : ℝ) 1) volume :=
      integrableOn_one_sub_rpow_Ioo (by linarith [mul_pos hp0 hδ0])
    have heval_r : ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (p * δ - 1) = (p * δ)⁻¹ := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ x ^ (p * δ - 1)) 1 (a := (0 : ℝ)) (b := 1)
      simp only [sub_zero, sub_self] at hcomp
      rw [hcomp, integral_rpow (Or.inl (by linarith [mul_pos hp0 hδ0])),
        show p * δ - 1 + 1 = p * δ by ring, Real.zero_rpow (mul_pos hp0 hδ0).ne', sub_zero,
        Real.one_rpow, one_div]
    calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1, _
        ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * K₀ * (1 - r) ^ (p * δ - 1)) :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hrad_bd) _
      _ = ENNReal.ofReal (Real.pi⁻¹ * max 1 ((2 : ℝ) ^ α) * K₀ / (p * δ)) := by
          have h2α : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg zero_le_two α
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_rpow.const_mul _)
              ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
                mul_nonneg (by positivity) (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)),
            integral_const_mul, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le]
          congr 1; rw [heval_r]; ring
  have hmemLp : MemLp (fun z : ℂ ↦ (1 - z) ^ (-(s : ℂ)))
      (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        hdiff.continuousOn), ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le)
      (hlint_bd.trans_lt ENNReal.ofReal_lt_top).ne
  let f : DiskWeightedBergmanSpace p α :=
    DiskWeightedBergmanSpace.mkOfDifferentiableOn p α _ hdiff hmemLp
  refine ⟨f, fun z hz ↦ DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz, ?_⟩
  have hf_le : ∫⁻ z, ‖(f : ℂ → ℂ) z‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤
      ENNReal.ofReal (Real.pi⁻¹ * max 1 ((2 : ℝ) ^ α) * K₀ / (p * δ)) :=
    (lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
      dsimp only [f]
      rw [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz])).trans_le
      hlint_bd
  have hreal : ‖f‖ ≤ ((Real.pi⁻¹ * max 1 ((2 : ℝ) ^ α) * K₀ / p) * δ⁻¹) ^ (1 / p) := by
    have h2α : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg zero_le_two α
    have he :=
      (ofReal_norm_eq_lintegral_rpow hp0 f).symm ▸ ENNReal.rpow_le_rpow hf_le (by positivity)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at he
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he).trans_eq (by ring_nf)
  refine hreal.trans_eq ?_
  have h2α : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg zero_le_two α
  rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hδ0.le),
    ← Real.rpow_neg_one δ, ← Real.rpow_mul hδ0.le, neg_one_mul]

private lemma prop_2_1_case2_absurd {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hb : 0 ≤ b) (hp : 1 < p) (h_lt : b + 1 < (α + 2) / p)
    (T : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α)
    (hT_rad : ∀ (f : DiskWeightedBergmanSpace p α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      IntervalIntegrable (fun t : ℝ ↦ (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) (t : ℂ) *
        (((1 - t) ^ b : ℝ) : ℂ) / (1 - (t : ℂ) * 0) ^ ((b + 1 : ℝ) : ℂ)) volume 0 1 →
      T (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) 0 =
        genHilbertIntegral b (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) 0) : False := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα1 : 0 < α + 1 := alpha_add_one_pos_bd (α := α)
  let δ : ℝ := min ((α + 1) / (2 * p)) (((α + 2) / p - (b + 1)) / 2)
  have hδ0 : 0 < δ := lt_min (div_pos hα1 (by positivity)) (half_pos (sub_pos.mpr h_lt))
  have hδ1 : δ ≤ (α + 1) / (2 * p) := min_le_left _ _
  let s : ℝ := (α + 2) / p - δ
  have hs_gt : b + 1 < s := by
    have := min_le_right ((α + 1) / (2 * p)) (((α + 2) / p - (b + 1)) / 2)
    dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  obtain ⟨f, hf_eq, _⟩ := exists_powerSubOne_weightedBergman (p := p) (α := α) hp hδ0 hδ1
  let M : ℝ := (α + 1) ^ (1 / p) * ‖T‖ * ‖f‖
  have hlim : Tendsto (fun r : ℝ ↦ 2 ^ (-s) / (b + 1) * (1 - r) ^ (b + 1 - s))
      (𝓝[<] (1 : ℝ)) atTop := by
    have hcomp : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      have hc : Continuous (fun r : ℝ ↦ (1 : ℝ) - r) := by fun_prop
      have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h1, by filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1); exact sub_pos.mpr hr⟩
    exact ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hs_gt)).comp hcomp).const_mul_atTop
      (div_pos (Real.rpow_pos_of_pos zero_lt_two _) (by linarith))
  obtain ⟨r, hr_gt, hr_mem⟩ :=
    ((hlim.eventually_gt_atTop M).and (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hr0 : 0 ≤ r := by linarith [hr_mem.1]
  have hr1 : r < 1 := hr_mem.2
  let g_r := DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f
  have hg_norm : ‖g_r‖ ≤ ‖f‖ := DiskWeightedBergmanSpace.norm_radDil_le r hr0 hr1.le f
  have hT_ub : ‖T g_r 0‖ ≤ M := calc
    ‖T g_r 0‖ ≤ (α + 1) ^ (1 / p) * ‖T g_r‖ := (T g_r).norm_apply_zero_le
    _ ≤ (α + 1) ^ (1 / p) * (‖T‖ * ‖g_r‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm g_r) (Real.rpow_nonneg hα1.le _)
    _ ≤ (α + 1) ^ (1 / p) * (‖T‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_norm (norm_nonneg T))
          (Real.rpow_nonneg hα1.le _)
    _ = M := by dsimp [M]; ring
  have hint_r : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ b * (1 - r * t) ^ (-s))
      (Ioo (0 : ℝ) 1) volume := by
    refine ((integrableOn_one_sub_rpow_Ioo (by linarith : -1 < b)).const_mul
      ((1 - r) ^ (-s))).mono' ?_ ?_
    · exact (((continuousOn_const.sub continuousOn_id).rpow_const fun t
        (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr ht.2).ne').mul
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
          fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦
            Or.inl (show 1 - r * t ≠ 0 by nlinarith [ht.1, ht.2]))).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1t.le _)
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - r * t) _))]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr1)
        (by nlinarith [ht.1, ht.2] : 1 - r ≤ 1 - r * t) (neg_nonpos.mpr hs_pos.le))
        (Real.rpow_nonneg h1t.le _)).trans_eq (mul_comm _ _)
  have hcongr_gr : EqOn
      (fun t : ℝ ↦ g_r (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) /
        (1 - (t : ℂ) * 0) ^ ((b + 1 : ℝ) : ℂ))
      (fun t : ℝ ↦ (((1 - t) ^ b * (1 - r * t) ^ (-s) : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) :=
    fun t ht ↦ by
      have htB : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2
      have hrtB : (r : ℂ) * (t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
          Complex.norm_of_nonneg ht.1.le, mul_comm r t]
        exact (mul_le_of_le_one_left hr0 ht.2.le).trans_lt hr1
      dsimp only [g_r]
      rw [DiskWeightedBergmanSpace.radDil_apply_of_mem r hr0 hr1.le f htB, hf_eq _ hrtB,
        mul_zero, sub_zero, Complex.one_cpow, div_one,
        show 1 - (r : ℂ) * (t : ℂ) = ((1 - r * t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - r * t),
        ← Complex.ofReal_mul, mul_comm ((1 - t) ^ b)]
  have hii_gr : IntervalIntegrable
      (fun t : ℝ ↦ g_r (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) /
        (1 - (t : ℂ) * 0) ^ ((b + 1 : ℝ) : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((Complex.ofRealCLM.integrable_comp hint_r).congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hcongr_gr ht).symm))
  have hgen_r : T g_r 0 =
      ((∫ t in (0 : ℝ)..1, (1 - t) ^ b * (1 - r * t) ^ (-s) : ℝ) : ℂ) := by
    rw [hT_rad f hr0 hr1 hii_gr, genHilbertIntegral_def]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_r
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← hcomm]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr_gr
  have hii : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ b * (1 - r * t) ^ (-s)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_r
  have h0r := hii.mono_set (by
    rw [uIcc_of_le hr0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hr1.le)
  have hr1_ii := hii.mono_set (by
    rw [uIcc_of_le hr1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hr0)
  have h0r_nn : 0 ≤ ∫ t in (0 : ℝ)..r, (1 - t) ^ b * (1 - r * t) ^ (-s) :=
    intervalIntegral.integral_nonneg hr0 fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _)
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
  have hr1_ge : 2 ^ (-s) / (b + 1) * (1 - r) ^ (b + 1 - s) ≤
      ∫ t in r..1, (1 - t) ^ b * (1 - r * t) ^ (-s) := by
    have hpt : ∀ t ∈ uIcc r 1,
        (1 - t) ^ b * (2 * (1 - r)) ^ (-s) ≤ (1 - t) ^ b * (1 - r * t) ^ (-s) := fun t ht ↦ by
      rw [uIcc_of_le hr1.le] at ht
      have h1rt_pos : 0 < 1 - r * t := by nlinarith [ht.1, ht.2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1rt_pos
        (by nlinarith [ht.1, ht.2] : 1 - r * t ≤ 2 * (1 - r)) (neg_nonpos.mpr hs_pos.le))
        (Real.rpow_nonneg (by linarith [ht.2]) _)
    have hconst_ii : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ b * (2 * (1 - r)) ^ (-s))
        volume r 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (integrableOn_one_sub_rpow_Ioo (by linarith : -1 < b))).mono_set (by
          rw [uIcc_of_le hr1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hr0)
        |>.mul_const _
    have hmono := intervalIntegral.integral_mono_on hr1.le hconst_ii hr1_ii
      fun t ht ↦ hpt t (uIcc_of_le hr1.le ▸ ht)
    rw [intervalIntegral.integral_mul_const] at hmono
    have heval_b : ∫ t in r..1, (1 - t) ^ b = (1 - r) ^ (b + 1) / (b + 1) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ b) 1 (a := r) (b := 1)
      simp only [sub_self] at hc
      rw [hc, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
    rw [heval_b, Real.mul_rpow zero_le_two (sub_nonneg.mpr hr1.le)] at hmono
    refine le_trans (le_of_eq ?_) hmono
    rw [show b + 1 - s = (b + 1) + (-s) by ring, Real.rpow_add (sub_pos.mpr hr1)]; ring
  have hI_ge : 2 ^ (-s) / (b + 1) * (1 - r) ^ (b + 1 - s) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ b * (1 - r * t) ^ (-s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h0r hr1_ii]; linarith
  have hT_lb : 2 ^ (-s) / (b + 1) * (1 - r) ^ (b + 1 - s) ≤ ‖T g_r 0‖ := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ b * (1 - r * t) ^ (-s) :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
          (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
    rwa [hgen_r, Complex.norm_of_nonneg hnn]
  linarith

private lemma prop_2_1_eq_case_absurd {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hb : 0 ≤ b) (hp : 1 < p) (h_eq : b + 1 = (α + 2) / p)
    (T : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α)
    (hT_rad : ∀ (f : DiskWeightedBergmanSpace p α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      IntervalIntegrable (fun t : ℝ ↦ (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) (t : ℂ) *
        (((1 - t) ^ b : ℝ) : ℂ) / (1 - (t : ℂ) * 0) ^ ((b + 1 : ℝ) : ℂ)) volume 0 1 →
      T (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) 0 =
        genHilbertIntegral b (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) 0) : False := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα1 : 0 < α + 1 := alpha_add_one_pos_bd (α := α)
  let K₀ : ℝ := max (4 * Real.pi) (2 ^ ((α + 2) / 2 + 1) * Real.pi / ((α + 1) / 2))
  let K₁ : ℝ := (Real.pi⁻¹ * max 1 ((2 : ℝ) ^ α) * K₀ / p) ^ (1 / p)
  have h_exp_pos : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  have hlim : Tendsto (fun δ : ℝ ↦ 2 ^ (-(2 + b)) * δ ^ (-1 + 1 / p))
      (𝓝[>] (0 : ℝ)) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr h_exp_pos)).const_mul_atTop
      (Real.rpow_pos_of_pos zero_lt_two (-(2 + b)))).congr fun δ ↦ by
        rw [show -(1 - 1 / p) = -1 + 1 / p by ring]
  let M : ℝ := (α + 1) ^ (1 / p) * ‖T‖ * K₁
  obtain ⟨δ, hδ_gt, hδ_mem⟩ := ((hlim.eventually_gt_atTop M).and
    (Ioc_mem_nhdsGT (div_pos hα1 (by positivity : (0 : ℝ) < 2 * p)))).exists
  obtain ⟨hδ0, hδ1⟩ := hδ_mem
  obtain ⟨f, hf_eq, hf_norm⟩ := exists_powerSubOne_weightedBergman (p := p) (α := α) hp hδ0 hδ1
  let r : ℝ := 1 - (1 / 2 : ℝ) ^ δ⁻¹
  have hhalf_lt : (1 / 2 : ℝ) ^ δ⁻¹ < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hδ0)
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by
    dsimp [r]; linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) δ⁻¹]
  have h1r_delta : (1 - r) ^ δ = 1 / 2 := by
    rw [show 1 - r = (1 / 2 : ℝ) ^ δ⁻¹ by dsimp [r]; ring, ← Real.rpow_mul (by norm_num),
      inv_mul_cancel₀ hδ0.ne', Real.rpow_one]
  let g_r := DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f
  have hg_norm : ‖g_r‖ ≤ ‖f‖ := DiskWeightedBergmanSpace.norm_radDil_le r hr0 hr1.le f
  have hT_ub : ‖T g_r 0‖ ≤ M * δ ^ (-(1 / p)) := calc
    ‖T g_r 0‖ ≤ (α + 1) ^ (1 / p) * ‖T g_r‖ := (T g_r).norm_apply_zero_le
    _ ≤ (α + 1) ^ (1 / p) * (‖T‖ * ‖g_r‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm g_r) (Real.rpow_nonneg hα1.le _)
    _ ≤ (α + 1) ^ (1 / p) * (‖T‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_norm (norm_nonneg T))
          (Real.rpow_nonneg hα1.le _)
    _ ≤ (α + 1) ^ (1 / p) * (‖T‖ * (K₁ * δ ^ (-(1 / p)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_norm (norm_nonneg T))
          (Real.rpow_nonneg hα1.le _)
    _ = M * δ ^ (-(1 / p)) := by dsimp [M, K₁]; ring
  let s : ℝ := (α + 2) / p - δ
  have hs_eq : s = b + 1 - δ := by dsimp [s]; linarith [h_eq]
  have hs_pos : 0 < s := by
    have h1 : (α + 1) / (2 * p) < (α + 2) / p := by
      have : α + 1 < 2 * (α + 2) := by linarith
      rw [div_lt_div_iff₀ (by positivity) hp0]; nlinarith
    dsimp [s] at *; linarith
  have hint_r : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ b * (1 - r * t) ^ (-s))
      (Ioo (0 : ℝ) 1) volume := by
    refine ((integrableOn_one_sub_rpow_Ioo (by linarith : -1 < b)).const_mul
      ((1 - r) ^ (-s))).mono' ?_ ?_
    · exact (((continuousOn_const.sub continuousOn_id).rpow_const fun t
        (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr ht.2).ne').mul
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
          fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦
            Or.inl (show 1 - r * t ≠ 0 by nlinarith [ht.1, ht.2]))).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1t.le _)
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - r * t) _))]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr1)
        (by nlinarith [ht.1, ht.2] : 1 - r ≤ 1 - r * t) (neg_nonpos.mpr hs_pos.le))
        (Real.rpow_nonneg h1t.le _)).trans_eq (mul_comm _ _)
  have hcongr_gr : EqOn
      (fun t : ℝ ↦ g_r (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) /
        (1 - (t : ℂ) * 0) ^ ((b + 1 : ℝ) : ℂ))
      (fun t : ℝ ↦ (((1 - t) ^ b * (1 - r * t) ^ (-s) : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) :=
    fun t ht ↦ by
      have htB : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2
      have hrtB : (r : ℂ) * (t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
          Complex.norm_of_nonneg ht.1.le, mul_comm r t]
        exact (mul_le_of_le_one_left hr0 ht.2.le).trans_lt hr1
      dsimp only [g_r]
      rw [DiskWeightedBergmanSpace.radDil_apply_of_mem r hr0 hr1.le f htB, hf_eq _ hrtB,
        mul_zero, sub_zero, Complex.one_cpow, div_one,
        show 1 - (r : ℂ) * (t : ℂ) = ((1 - r * t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - r * t),
        ← Complex.ofReal_mul, mul_comm ((1 - t) ^ b)]
  have hii_gr : IntervalIntegrable
      (fun t : ℝ ↦ g_r (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) /
        (1 - (t : ℂ) * 0) ^ ((b + 1 : ℝ) : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((Complex.ofRealCLM.integrable_comp hint_r).congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hcongr_gr ht).symm))
  have hgen_r : T g_r 0 =
      ((∫ t in (0 : ℝ)..1, (1 - t) ^ b * (1 - r * t) ^ (-s) : ℝ) : ℂ) := by
    rw [hT_rad f hr0 hr1 hii_gr, genHilbertIntegral_def]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_r
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← hcomm]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr_gr
  have hii : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ b * (1 - r * t) ^ (-s)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_r
  have h0r_ii := hii.mono_set (by
    rw [uIcc_of_le hr0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hr1.le)
  have hr1_ii := hii.mono_set (by
    rw [uIcc_of_le hr1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hr0)
  have hr1_nn : 0 ≤ ∫ t in r..1, (1 - t) ^ b * (1 - r * t) ^ (-s) :=
    intervalIntegral.integral_nonneg hr1.le fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _)
        (Real.rpow_nonneg (by nlinarith [hr0, ht.1, ht.2]) _)
  have h0r_ge : 2 ^ (-(2 + b)) * δ⁻¹ ≤ ∫ t in (0 : ℝ)..r, (1 - t) ^ b * (1 - r * t) ^ (-s) := by
    have hii_low : IntervalIntegrable (fun t : ℝ ↦ 2 ^ (-s) * (1 - t) ^ (δ - 1)) volume 0 r := by
      refine (ContinuousOn.const_mul ?_ _).intervalIntegrable
      rw [uIcc_of_le hr0]
      exact (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
        Or.inl (sub_pos.mpr (ht.2.trans_lt hr1)).ne'
    have hpt : ∀ t ∈ Icc (0 : ℝ) r,
        2 ^ (-s) * (1 - t) ^ (δ - 1) ≤ (1 - t) ^ b * (1 - r * t) ^ (-s) := fun t ht ↦ by
      have h1t_pos : 0 < 1 - t := by linarith [ht.2, hr1]
      have h1rt_pos : 0 < 1 - r * t := by nlinarith [hr0, hr1, ht.1, ht.2]
      have hpow_le := Real.rpow_le_rpow_of_nonpos h1rt_pos
        (by nlinarith [hr0, hr1, ht.1, ht.2] : 1 - r * t ≤ 2 * (1 - t))
        (neg_nonpos.mpr hs_pos.le)
      rw [Real.mul_rpow zero_le_two h1t_pos.le] at hpow_le
      calc 2 ^ (-s) * (1 - t) ^ (δ - 1)
          = (1 - t) ^ b * (2 ^ (-s) * (1 - t) ^ (-s)) := by
            rw [mul_left_comm ((1 - t) ^ b), ← mul_assoc, mul_assoc (2 ^ (-s)),
              ← Real.rpow_add h1t_pos, hs_eq]; congr 2; ring
        _ ≤ (1 - t) ^ b * (1 - r * t) ^ (-s) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg h1t_pos.le _)
    have hmono := intervalIntegral.integral_mono_on hr0 hii_low h0r_ii hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have heval_d : ∫ t in (0 : ℝ)..r, (1 - t) ^ (δ - 1) = (1 - (1 - r) ^ δ) / δ := by
      have hc := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (δ - 1)) 1
        (a := (0 : ℝ)) (b := r)
      simp only [sub_zero] at hc
      rw [hc, integral_rpow (Or.inl (by linarith : -1 < δ - 1)), show δ - 1 + 1 = δ by ring,
        Real.one_rpow]
    rw [heval_d, h1r_delta] at hmono
    have h2_le : (2 : ℝ) ^ (-(2 + b)) ≤ 2 ^ (-s) * (1 - 1 / 2) := by
      rw [show (1 - 1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hs_eq])
    calc 2 ^ (-(2 + b)) * δ⁻¹ = (2 ^ (-(2 + b))) * (1 / δ) := by ring
      _ ≤ (2 ^ (-s) * (1 - 1 / 2)) * (1 / δ) :=
          mul_le_mul_of_nonneg_right h2_le (div_nonneg zero_le_one hδ0.le)
      _ = 2 ^ (-s) * ((1 - 1 / 2) / δ) := by ring
      _ ≤ _ := hmono
  have hI_ge : 2 ^ (-(2 + b)) * δ⁻¹ ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ b * (1 - r * t) ^ (-s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h0r_ii hr1_ii]; linarith
  have hT_lb : 2 ^ (-(2 + b)) * δ⁻¹ ≤ ‖T g_r 0‖ := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ b * (1 - r * t) ^ (-s) :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
          (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
    rwa [hgen_r, Complex.norm_of_nonneg hnn]
  have hmul := mul_le_mul_of_nonneg_right (hT_lb.trans hT_ub) (Real.rpow_nonneg hδ0.le (1 / p))
  rw [mul_assoc, ← Real.rpow_neg_one δ, ← Real.rpow_add hδ0, mul_assoc M, ← Real.rpow_add hδ0,
    neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  linarith

/-- Necessary and sufficient boundedness criterion (integral formulation): for `-1 < α`, `0 ≤ b`,
and `1 < p`, `genHilbertIntegral b` extends to a bounded linear operator on
`DiskWeightedBergmanSpace p α` on all `IntervalIntegrable` inputs if and only if
`α + 2 < p * (b + 1)`. -/
theorem prop_2_1 (b p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] (hb : 0 ≤ b) (hp : 1 < p) :
    (∃ T : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α,
      ∀ (f : DiskWeightedBergmanSpace p α) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        IntervalIntegrable
          (fun t : ℝ ↦ f (t : ℂ) * (((1 - t) ^ b : ℝ) : ℂ) /
            (1 - (t : ℂ) * z) ^ ((b + 1 : ℝ) : ℂ)) volume 0 1 →
        T f z = genHilbertIntegral b f z) ↔
      α + 2 < p * (b + 1) := by
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun hbp ↦ ⟨genHilbertCLM b p α hp hbp, fun f _ hz _ ↦
    genHilbertCLM_apply_of_mem hp hbp f hz⟩⟩
  by_contra hle; push Not at hle
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbp_le : b + 1 ≤ (α + 2) / p := (le_div_iff₀ hp0).mpr (by linarith)
  have hT_rad : ∀ (f : DiskWeightedBergmanSpace p α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      IntervalIntegrable (fun t : ℝ ↦ (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) (t : ℂ) *
        (((1 - t) ^ b : ℝ) : ℂ) / (1 - (t : ℂ) * 0) ^ ((b + 1 : ℝ) : ℂ)) volume 0 1 →
      T (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) 0 =
        genHilbertIntegral b (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) 0 :=
    fun f _ hr0 hr1 hii ↦ hT _ (mem_ball_self zero_lt_one) hii
  rcases hbp_le.eq_or_lt with h_eq | h_lt
  · exact prop_2_1_eq_case_absurd hb hp h_eq T hT_rad
  · exact prop_2_1_case2_absurd hb hp h_lt T hT_rad

private lemma hasSum_radDil_taylor_monomial {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : DiskWeightedBergmanSpace p α) :
    HasSum (fun k : ℕ ↦ ((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f) •
        DiskWeightedBergmanSpace.monomial p α k)
      (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) := by
  have hp0 : 0 < p := p_pos_bd (p := p)
  have hα1 : 0 < α + 1 := alpha_add_one_pos_bd (α := α)
  let R : ℝ := (1 + r) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_lt : R < 1 := by dsimp [R]; linarith
  let C : ℝ := (α + 1) ^ (1 / p) * (1 - R ^ 2) ^ (-((α + 2) / p)) * ‖f‖
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (Real.rpow_nonneg hα1.le _)
    (Real.rpow_nonneg (by nlinarith [hR_pos, hR_lt]) _)) (norm_nonneg _)
  have hcoeff : ∀ k : ℕ, ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α k f‖ ≤ C / R ^ k := fun k ↦ by
    have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) R) :=
      ⟨f.differentiableOn.mono (ball_subset_ball hR_lt.le),
        f.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR_lt))⟩
    have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos hdiff
      (C := C) fun w hw ↦ by
        have hwn : ‖w‖ = R := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] using hw
        have hev := f.norm_eval_le (by rw [mem_ball_zero_iff, hwn]; exact hR_lt)
        rwa [hwn] at hev
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [DiskWeightedBergmanSpace.taylorCoeffCLM_apply, norm_mul, norm_inv, Complex.norm_natCast]
    calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖
        ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * C / R ^ k) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
      _ = C / R ^ k := by field_simp [hfac.ne']
  let M0 : ℝ := ‖DiskWeightedBergmanSpace.monomial p α 0‖
  have hm_le : ∀ k : ℕ, ‖DiskWeightedBergmanSpace.monomial p α k‖ ≤ M0 := fun k ↦ by
    have hpow : ‖DiskWeightedBergmanSpace.monomial p α k‖ ^ p ≤ M0 ^ p := by
      rw [DiskWeightedBergmanSpace.norm_rpow_eq_integral,
        DiskWeightedBergmanSpace.norm_rpow_eq_integral]
      refine integral_mono_ae (DiskWeightedBergmanSpace.monomial p α k).integrable_norm_rpow
        (DiskWeightedBergmanSpace.monomial p α 0).integrable_norm_rpow
        ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
      dsimp only
      rw [DiskWeightedBergmanSpace.monomial_apply_of_mem p α k hz,
        DiskWeightedBergmanSpace.monomial_apply_of_mem p α 0 hz, pow_zero, norm_one, norm_pow,
        Real.one_rpow]
      exact Real.rpow_le_one (pow_nonneg (norm_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le) hp0.le
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0).mp hpow
  have hgeom : Summable (fun k : ℕ ↦ (C * M0) * (r / R) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hR_pos.le)
      ((div_lt_one hR_pos).mpr (by dsimp [R]; linarith))).mul_left (C * M0)
  have hsumm_norm : Summable (fun k : ℕ ↦
      ‖((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f) •
        DiskWeightedBergmanSpace.monomial p α k‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_smul, norm_mul, norm_pow, Complex.norm_of_nonneg hr0, div_pow]
      calc r ^ k * ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α k f‖ *
              ‖DiskWeightedBergmanSpace.monomial p α k‖
          ≤ r ^ k * (C / R ^ k) * M0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hcoeff k) (pow_nonneg hr0 k)) (hm_le k)
              (norm_nonneg _) (mul_nonneg (pow_nonneg hr0 k) (div_nonneg hC_nn (pow_nonneg hR_pos.le
                k)))
        _ = (C * M0) * (r ^ k / R ^ k) := by ring
  let S : DiskWeightedBergmanSpace p α := ∑' k : ℕ,
    ((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f) •
      DiskWeightedBergmanSpace.monomial p α k
  have hS : HasSum (fun k : ℕ ↦
      ((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f) •
        DiskWeightedBergmanSpace.monomial p α k) S := hsumm_norm.of_norm.hasSum
  suffices hseq : S = DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f from hseq ▸ hS
  ext z hz
  have hev := hS.map (DiskWeightedBergmanSpace.evalCLM p α z hz) (ContinuousLinearMap.continuous _)
  have hpt : HasSum (fun k : ℕ ↦
      ((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f) * z ^ k) (S z) :=
    hev.congr_fun fun k ↦ by
      simp [DiskWeightedBergmanSpace.evalCLM_apply, DiskWeightedBergmanSpace.monomial_apply_of_mem
        p α k hz]
  have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_left (norm_nonneg z) hr1.le).trans_lt (mem_ball_zero_iff.mp hz)
  have hrad : HasSum (fun k : ℕ ↦
      ((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f) * z ^ k)
      (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f z) := by
    rw [DiskWeightedBergmanSpace.radDil_apply_of_mem r hr0 hr1.le f hz]
    exact (f.hasSum_taylorCoeffCLM_mul_pow hrz).congr_fun fun k ↦ by rw [mul_pow]; ring
  exact hpt.unique hrad

/-- Necessary and sufficient boundedness criterion (canonical monomial-matrix formulation):
for `-1 < α`, `0 ≤ b`, and `1 < p`, there exists a bounded linear operator `T` on
`DiskWeightedBergmanSpace p α` agreeing with the generalized Hilbert matrix `genHilbertCoeff b` on
monomials if and only if `α + 2 < p * (b + 1)`. -/
theorem prop_2_1_iff_matrix (b p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hb : 0 ≤ b) (hp : 1 < p) :
    (∃ T : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α,
      ∀ n k : ℕ, DiskWeightedBergmanSpace.taylorCoeffCLM p α n
        (T (DiskWeightedBergmanSpace.monomial p α k)) = (genHilbertCoeff b n k : ℂ)) ↔
      α + 2 < p * (b + 1) := by
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun hbp ↦ ⟨genHilbertCLM b p α hp hbp, fun n k ↦
    taylorCoeffCLM_genHilbertCLM_monomial hp hbp n k⟩⟩
  have hb1 : -1 < b := by linarith
  have hT_rad0 : ∀ (f : DiskWeightedBergmanSpace p α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      IntervalIntegrable (fun t : ℝ ↦ (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) (t : ℂ) *
        (((1 - t) ^ b : ℝ) : ℂ) / (1 - (t : ℂ) * 0) ^ ((b + 1 : ℝ) : ℂ)) volume 0 1 →
      T (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) 0 =
        genHilbertIntegral b (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) 0 := by
    intro f r hr0 hr1 _
    have hcoeff0 : ∀ g : DiskWeightedBergmanSpace p α,
        DiskWeightedBergmanSpace.taylorCoeffCLM p α 0 g = g 0 := fun g ↦ by
      simp [DiskWeightedBergmanSpace.taylorCoeffCLM_apply]
    have hhas := (hasSum_radDil_taylor_monomial hr0 hr1 f).map
      ((DiskWeightedBergmanSpace.taylorCoeffCLM p α 0).comp T)
      (ContinuousLinearMap.continuous _)
    have hlhs : HasSum (fun k : ℕ ↦ (genHilbertCoeff b 0 k : ℂ) *
        ((r : ℂ) ^ k * DiskWeightedBergmanSpace.taylorCoeffCLM p α k f))
        (T (DiskWeightedBergmanSpace.radDil p α r hr0 hr1.le f) 0) := by
      rw [← hcoeff0]
      exact hhas.congr_fun fun k ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul, hT 0 k,
          smul_eq_mul]
        ring
    have hrhs := integral_radDil_weighted_mul_pow hb1 hr0 hr1 f 0
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one, one_mul, pow_zero, mul_one] at hrhs
    rw [div_self (Real.Gamma_pos_of_pos (by linarith : 0 < b + 1)).ne'] at hrhs
    simp only [Complex.ofReal_one, one_mul] at hrhs
    rw [← hlhs.tsum_eq, ← hrhs, genHilbertIntegral_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp [mul_zero, sub_zero, Complex.one_cpow, div_one]
  by_contra hle; push Not at hle
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbp_le : b + 1 ≤ (α + 2) / p := (le_div_iff₀ hp0).mpr (by linarith)
  rcases hbp_le.eq_or_lt with h_eq | h_lt
  · exact prop_2_1_eq_case_absurd hb hp h_eq T hT_rad0
  · exact prop_2_1_case2_absurd hb hp h_lt T hT_rad0

end Proposition21
end Papers.arxiv_2609_04833
end
