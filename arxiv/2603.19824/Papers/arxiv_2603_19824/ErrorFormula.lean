module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yonghui Xia, Meirong Zhang, "A
   dynamical system framework yielding quantitative inverse spectral results for Sturm-Liouville
   operators", arXiv:2603.19824, https://arxiv.org/abs/2603.19824. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19824.TimeMapsAndMoments

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Exact Quantitative Error Function and Threshold Continuity

Formalization of Remark 4.1 and Theorem 4.2 (`\label{Th6}`, `\eqref{result}`) from Section 4 of
`arXiv:2603.19824`: the five-regime quantitative `L^p` optimal-potential error formula across all
`q₀, lamStar ∈ ℝ` (`1 < p < ∞`, `1 ≤ m`), positivity of the threshold moments `I₀, I₁`, global
continuity of `lamStar ↦ errorFormula p m q₀ lamStar` on `ℝ`, and the two-sided continuity limits
at `lamStar = q₀ + m² π²` and `lamStar = q₀`, proved under standard Lean axioms.

## Main declarations

- **Threshold moment positivity and exact five-regime `L^p` error function**:
  `Papers.arxiv_2603_19824.thresholdMoments_pos`,
  `Papers.arxiv_2603_19824.errorFormula`,
  `Papers.arxiv_2603_19824.norm_sub_eq_errorFormula_of_isIOSPSolution`.
- **Global continuity and two-sided threshold limits (Remark 4.1)**:
  `Papers.arxiv_2603_19824.continuous_errorFormula`,
  `Papers.arxiv_2603_19824.tendsto_errorFormula_nhdsGT_priorEigenvalue`,
  `Papers.arxiv_2603_19824.tendsto_errorFormula_nhdsLT_priorEigenvalue`,
  `Papers.arxiv_2603_19824.tendsto_errorFormula_nhdsGT_priorValue`,
  `Papers.arxiv_2603_19824.tendsto_errorFormula_nhdsLT_priorValue`.

## Source correspondence

- Source file: `isp2603014_final_arxiv.tex` (`arXiv:2603.19824`).
- Section 4, `\eqref{wucha}` and lines 644–691: intermediate, focusing, and sub-prior branches of
  `norm_sub_eq_errorFormula_of_isIOSPSolution`.
- Remark 4.1 (lines 708–724): `thresholdMoments_pos`, `continuous_errorFormula`,
  `tendsto_errorFormula_nhdsGT_priorEigenvalue`,
  `tendsto_errorFormula_nhdsLT_priorEigenvalue`,
  `tendsto_errorFormula_nhdsGT_priorValue`,
  `tendsto_errorFormula_nhdsLT_priorValue`.
- Theorem 4.2 (`\label{Th6}`, `\eqref{result}`, lines 732–744): `errorFormula`,
  `norm_sub_eq_errorFormula_of_isIOSPSolution`.

## Formalization Notes

- **Threshold error at `lamStar = q₀` (Remark 4.1 line 714 and Theorem 4.2 `\eqref{result}` line
  740)**: the paper prints `(4 m² / p^*)^p I₀^(2p - 1) I₁`, inverting `√(p^*)` and omitting the
  outer `(·)^(1/p)` norm root. The exact `L^p` error is
  `4 m² p^* I₀^((2p - 1)/p) I₁^(1/p)`, formalized in `errorFormula` and verified to be the common
  two-sided limit as `lamStar → q₀` in `continuous_errorFormula`. See
  `README.md#formalization-notes` (Item 2).
-/

public section

namespace Papers.arxiv_2603_19824

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Unified Defocusing Parametric Moments and Threshold Positivity -/

private lemma two_mul_conj_sub_two_mul_self {p : ℝ} (hp : 1 < p) :
    (2 * p.conjExponent - 2) * p = 2 * p.conjExponent := by
  rw [Real.conjExponent]
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  field_simp [hp1]
  ring

private lemma half_sub_one_mul_two_conj_sub_two' {p : ℝ} (hp : 1 < p) :
    ((p - 1) / 2) * (2 * p.conjExponent - 2) = 1 := by
  rw [Real.conjExponent]
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  field_simp [hp1]
  ring

private noncomputable def defocusingMoment (r p η : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ r / Real.sqrt ((1 - t ^ (2 * p.conjExponent)) + η * (1 - t ^ 2))

private lemma defocusingKernel_lowerBound {p η t : ℝ} (hp : 1 < p) (ht : t ∈ Icc (0 : ℝ) 1) :
    min 1 (1 + η) * (1 - t ^ 2) ≤ (1 - t ^ (2 * p.conjExponent)) + η * (1 - t ^ 2) := by
  have hp' : 1 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.lt
  have ht_pow : t ^ (2 * p.conjExponent) ≤ t ^ 2 :=
    Real.rpow_two t ▸ Real.rpow_le_rpow_of_exponent_ge' ht.1 ht.2 (by norm_num) (by linarith)
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rcases le_or_gt 0 η with hη | hη
  · rw [min_eq_left (by linarith)]
    nlinarith
  · rw [min_eq_right (by linarith)]
    nlinarith

private lemma intervalIntegrable_defocusingMoment {r p η : ℝ} (hp : 1 < p) (hη : -1 < η)
    (hr : 0 ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦
      t ^ r / Real.sqrt ((1 - t ^ (2 * p.conjExponent)) + η * (1 - t ^ 2))) volume 0 1 := by
  have hp' : 1 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.lt
  set c : ℝ := min 1 (1 + η)
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  have hdom := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (ODE.intervalIntegrable_inv_sqrt_one_sub_sq.const_mul (Real.sqrt c)⁻¹)
  have hK_cont : ContinuousOn
      (fun t : ℝ ↦ (1 - t ^ (2 * p.conjExponent)) + η * (1 - t ^ 2)) (Ioo 0 1) :=
    (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))).add
      (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2)))
  have hcont : ContinuousOn (fun t : ℝ ↦
      t ^ r / Real.sqrt ((1 - t ^ (2 * p.conjExponent)) + η * (1 - t ^ 2))) (Ioo 0 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr).div hK_cont.sqrt fun t ht ↦ by
      have hpos : 0 < (1 - t ^ (2 * p.conjExponent)) + η * (1 - t ^ 2) :=
        (mul_pos hc (by nlinarith [ht.1, ht.2])).trans_le
          (defocusingKernel_lowerBound hp ⟨ht.1.le, ht.2.le⟩)
      exact (Real.sqrt_pos.mpr hpos).ne'
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht.1.le r)
    (Real.sqrt_nonneg _)), div_eq_mul_inv, ← mul_inv, ← Real.sqrt_mul hc.le]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht.1.le ht.2.le hr)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans ?_
  rw [one_mul]
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc (by nlinarith [ht.1, ht.2])))
    (Real.sqrt_le_sqrt (defocusingKernel_lowerBound hp ⟨ht.1.le, ht.2.le⟩))

private lemma defocusingMoment_pos {r p η : ℝ} (hp : 1 < p) (hη : -1 < η) (hr : 0 ≤ r) :
    0 < defocusingMoment r p η :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_defocusingMoment hp hη hr)
    (fun t ht ↦ by
      have hc : 0 < min 1 (1 + η) := lt_min zero_lt_one (by linarith)
      have hK : 0 < (1 - t ^ (2 * p.conjExponent)) + η * (1 - t ^ 2) :=
        (mul_pos hc (by nlinarith [ht.1, ht.2])).trans_le
          (defocusingKernel_lowerBound hp ⟨ht.1.le, ht.2.le⟩)
      exact div_pos (Real.rpow_pos_of_pos ht.1 r) (Real.sqrt_pos.mpr hK))
    zero_lt_one

private lemma continuousAt_defocusingMoment {r p η₀ : ℝ} (hp : 1 < p) (hη₀ : -1 < η₀)
    (hr : 0 ≤ r) : ContinuousAt (defocusingMoment r p) η₀ := by
  let η₁ : ℝ := (-1 + η₀) / 2
  have hη₁ : -1 < η₁ := by dsimp [η₁]; linarith
  set c : ℝ := min 1 (1 + η₁)
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  have hnhds : Ici η₁ ∈ 𝓝 η₀ := Ici_mem_nhds (by dsimp [η₁]; linarith)
  have hae_Ioo : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun t ↦ (Real.sqrt c)⁻¹ * (Real.sqrt (1 - t ^ 2))⁻¹)
    (Filter.eventually_of_mem hnhds fun η hη ↦ by
      rw [uIoc_of_le zero_le_one]
      exact (intervalIntegrable_defocusingMoment hp (hη₁.trans_le hη) hr).1.aestronglyMeasurable)
    (Filter.eventually_of_mem hnhds fun η hη ↦ hae_Ioo.mono fun t ht htI ↦ by
      have ht' := ht htI
      have hK : c * (1 - t ^ 2) ≤ (1 - t ^ (2 * p.conjExponent)) + η * (1 - t ^ 2) :=
        (defocusingKernel_lowerBound hp ⟨ht'.1.le, ht'.2.le⟩).trans (by
          have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
          nlinarith [show η₁ ≤ η from hη])
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht'.1.le r)
        (Real.sqrt_nonneg _)), div_eq_mul_inv, ← mul_inv, ← Real.sqrt_mul hc.le]
      refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one ht'.1.le ht'.2.le hr)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans ?_
      rw [one_mul]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc (by nlinarith [ht'.1, ht'.2])))
        (Real.sqrt_le_sqrt hK))
    (ODE.intervalIntegrable_inv_sqrt_one_sub_sq.const_mul (Real.sqrt c)⁻¹)
    (hae_Ioo.mono fun t ht htI ↦ ?_)
  have ht' := ht htI
  have hc0 : 0 < min 1 (1 + η₀) := lt_min zero_lt_one (by linarith)
  have hK0 : 0 < (1 - t ^ (2 * p.conjExponent)) + η₀ * (1 - t ^ 2) :=
    (mul_pos hc0 (by nlinarith [ht'.1, ht'.2])).trans_le
      (defocusingKernel_lowerBound hp ⟨ht'.1.le, ht'.2.le⟩)
  exact continuousAt_const.div
    ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).sqrt)
    (Real.sqrt_pos.mpr hK0).ne'

private lemma defocusingMoment_zero_zero (p : ℝ) :
    defocusingMoment 0 p 0 = thresholdMomentI0 p := by
  rw [defocusingMoment, thresholdMomentI0_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp

private lemma defocusingMoment_two_conj_zero (p : ℝ) :
    defocusingMoment (2 * p.conjExponent) p 0 = thresholdMomentI1 p := by
  rw [defocusingMoment, thresholdMomentI1_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp

/-- Positivity of `thresholdMomentI0 p` and `thresholdMomentI1 p` for `1 < p`. -/
theorem thresholdMoments_pos {p : ℝ} (hp : 1 < p) :
    0 < thresholdMomentI0 p ∧ 0 < thresholdMomentI1 p := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hpstar : 0 < p.conjExponent := hpq.symm.pos
  rw [← defocusingMoment_zero_zero, ← defocusingMoment_two_conj_zero]
  exact ⟨defocusingMoment_pos hp (by norm_num) le_rfl,
    defocusingMoment_pos hp (by norm_num) (by positivity)⟩

/-! ### 2. Exact Five-Regime `L^p` Error Function and Theorem 4.2 -/

/-- Exact five-regime `L^p` error function for Problem `(IOSP)` with constant prior `q₀`,
taking the repaired threshold value `4 m² p^* I₀^((2p - 1)/p) I₁^(1/p)` at `lamStar = q₀`. -/
noncomputable def errorFormula (p : ℝ) (m : ℕ) (q₀ lamStar : ℝ) : ℝ :=
  if q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar then
    (2 * (m : ℝ) * (lamStar - q₀) ^ (p - 1 / 2) *
      funcU2 p q₀ lamStar (funcV2Inv p q₀ lamStar
        (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ))))) ^ (1 / p)
  else if lamStar = q₀ + ((m : ℝ) * Real.pi) ^ 2 then
    0
  else if q₀ < lamStar then
    (2 * (m : ℝ) * (lamStar - q₀) ^ (p - 1 / 2) *
      funcU1 p q₀ lamStar (funcV1Inv p q₀ lamStar
        (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ))))) ^ (1 / p)
  else if lamStar = q₀ then
    4 * (m : ℝ) ^ 2 * p.conjExponent *
      thresholdMomentI0 p ^ ((2 * p - 1) / p) * thresholdMomentI1 p ^ (1 / p)
  else
    (2 * (m : ℝ) * (q₀ - lamStar) ^ (p - 1 / 2) *
      funcU3 p q₀ lamStar (funcV3Inv p q₀ lamStar
        (Real.sqrt (q₀ - lamStar) / (2 * (m : ℝ))))) ^ (1 / p)

theorem errorFormula_def (p : ℝ) (m : ℕ) (q₀ lamStar : ℝ) :
    errorFormula p m q₀ lamStar =
      if q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar then
        (2 * (m : ℝ) * (lamStar - q₀) ^ (p - 1 / 2) *
          funcU2 p q₀ lamStar (funcV2Inv p q₀ lamStar
            (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ))))) ^ (1 / p)
      else if lamStar = q₀ + ((m : ℝ) * Real.pi) ^ 2 then
        0
      else if q₀ < lamStar then
        (2 * (m : ℝ) * (lamStar - q₀) ^ (p - 1 / 2) *
          funcU1 p q₀ lamStar (funcV1Inv p q₀ lamStar
            (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ))))) ^ (1 / p)
      else if lamStar = q₀ then
        4 * (m : ℝ) ^ 2 * p.conjExponent *
          thresholdMomentI0 p ^ ((2 * p - 1) / p) * thresholdMomentI1 p ^ (1 / p)
      else
        (2 * (m : ℝ) * (q₀ - lamStar) ^ (p - 1 / 2) *
          funcU3 p q₀ lamStar (funcV3Inv p q₀ lamStar
            (Real.sqrt (q₀ - lamStar) / (2 * (m : ℝ))))) ^ (1 / p) := by rfl

private lemma lp_norm_sub_const_eq_rpow_integral {p q₀ ε : ℝ} (hp : 1 < p)
    (hε : ε = 1 ∨ ε = -1) {qHat : Lp ℝ (ENNReal.ofReal p) μ01} {u : ℝ → ℝ}
    (hae : (fun x ↦ qHat x - q₀) =ᵐ[μ01] fun x ↦ ε * |u x| ^ (2 * p.conjExponent - 2)) :
    ‖qHat - constPotential (ENNReal.ofReal p) q₀‖ =
      (∫ x in Icc (0 : ℝ) 1, |u x| ^ (2 * p.conjExponent)) ^ (1 / p) := by
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ p') := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hp0 : p' ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
  have hp_top : p' ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_to : p'.toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  let f : Lp ℝ p' μ01 := qHat - constPotential p' q₀
  have hf_rpow : ‖f‖ ^ p = ∫ x, ‖f x‖ ^ p ∂μ01 := by
    rw [← hp_to, ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f]
  have hf_eq : ∫ x, ‖f x‖ ^ p ∂μ01 = ∫ x in Icc (0 : ℝ) 1, |u x| ^ (2 * p.conjExponent) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub qHat (constPotential p' q₀), constPotential_coeFn_ae p' q₀,
      hae] with x hsub h0 hx
    rw [show (f : ℝ → ℝ) x = (qHat - constPotential p' q₀ : Lp ℝ p' μ01) x from rfl,
      hsub, Pi.sub_apply, h0, hx, Real.norm_eq_abs, abs_mul]
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [hε_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), two_mul_conj_sub_two_mul_self hp]
  calc ‖qHat - constPotential (ENNReal.ofReal p) q₀‖
      = ‖f‖ := rfl
    _ = (‖f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel (zero_lt_one.trans hp).ne',
          Real.rpow_one]
    _ = (∫ x in Icc (0 : ℝ) 1, |u x| ^ (2 * p.conjExponent)) ^ (1 / p) := by
        rw [hf_rpow, hf_eq]

private lemma setIntegral_halfWave_eq_defocusing {p q₀ lamStar : ℝ} (hp : 1 < p) {m : ℕ}
    {u : ℝ → ℝ}
    (hu : ODE.IsDirichletHalfWaveOn (lamStar - q₀) (-1) (2 * p.conjExponent - 1) 0 1 m u) :
    ∃ η : ℝ, -1 < η ∧
      lamStar - q₀ = 4 * (m : ℝ) ^ 2 * η * (defocusingMoment 0 p η) ^ 2 ∧
      (∫ x in Icc (0 : ℝ) 1, |u x| ^ (2 * p.conjExponent)) ^ (1 / p) =
        4 * (m : ℝ) ^ 2 * p.conjExponent *
          (defocusingMoment 0 p η) ^ ((2 * p - 1) / p) *
            (defocusingMoment (2 * p.conjExponent) p η) ^ (1 / p) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hpstar : 0 < p.conjExponent := hpq.symm.pos
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  obtain ⟨h01, hm, a_m, s, hs, hturn, hQX, hlen, heq⟩ :=
    (ODE.isDirichletHalfWaveOn_iff_exists_turningPoint (Or.inr rfl) hq).mp hu
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha : 0 < a_m := hturn.1
  have htime : ODE.signChangingTimeMap (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m =
      2 / (m : ℝ) := by
    field_simp [hm_pos.ne'] at hlen ⊢; linarith
  set A : ℝ := a_m ^ (2 * p.conjExponent - 2) / p.conjExponent
  have hA_pos : 0 < A := div_pos (Real.rpow_pos_of_pos ha _) hpstar
  set η : ℝ := (lamStar - q₀) / A
  have hη_gt : -1 < η := by
    rcases le_or_gt q₀ lamStar with hge | hlt
    · exact lt_of_lt_of_le (by norm_num) (div_nonneg (sub_nonneg.mpr hge) hA_pos.le)
    · have ha_gt := turningAmplitude_gt_of_lt hp hlt hs hturn
      have hexp : 0 < 2 * p.conjExponent - 2 := by linarith [hpq.symm.lt]
      have hrpow := Real.rpow_lt_rpow
        (Real.rpow_nonneg (mul_nonneg hpstar.le (sub_pos.mpr hlt).le) _) ha_gt hexp
      rw [← Real.rpow_mul (mul_nonneg hpstar.le (sub_pos.mpr hlt).le),
        half_sub_one_mul_two_conj_sub_two' hp, Real.rpow_one] at hrpow
      have hlt_A : q₀ - lamStar < A := by
        dsimp [A]; exact (lt_div_iff₀ hpstar).mpr (by linarith)
      dsimp [η]
      rw [show lamStar - q₀ = -(q₀ - lamStar) by ring, neg_div, neg_lt_neg_iff]
      exact (div_lt_one hA_pos).mpr hlt_A
  have hker : ∀ t, ODE.signChangingKernel (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m t =
      A * ((1 - t ^ (2 * p.conjExponent)) + η * (1 - t ^ 2)) := fun t ↦ by
    rw [ODE.signChangingKernel_apply,
      show (2 * p.conjExponent - 1) - 1 = 2 * p.conjExponent - 2 by ring,
      show (2 * p.conjExponent - 1) + 1 = 2 * p.conjExponent by ring]
    dsimp [A, η]
    field_simp [hA_pos.ne', hpstar.ne']
    ring
  have hM0_pos : 0 < defocusingMoment 0 p η := defocusingMoment_pos hp hη_gt le_rfl
  have hM1_pos : 0 < defocusingMoment (2 * p.conjExponent) p η :=
    defocusingMoment_pos hp hη_gt (by positivity)
  have hsqrtA : Real.sqrt A = 2 * (m : ℝ) * defocusingMoment 0 p η := by
    rw [ODE.signChangingTimeMap_eq_kernel_integral _ _ _ ha] at htime
    have hint_eq : (∫ τ in (0 : ℝ)..1,
          (Real.sqrt (ODE.signChangingKernel (lamStar - q₀) (-1)
            (2 * p.conjExponent - 1) a_m τ))⁻¹) =
        (Real.sqrt A)⁻¹ * defocusingMoment 0 p η := by
      rw [defocusingMoment, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hker t, Real.sqrt_mul hA_pos.le, mul_inv, Real.rpow_zero, one_div]
    rw [hint_eq] at htime
    have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    field_simp [hsA, hm_pos.ne'] at htime ⊢
    linarith
  have hA_eq : A = 4 * (m : ℝ) ^ 2 * (defocusingMoment 0 p η) ^ 2 := by
    calc A = (Real.sqrt A) ^ 2 := (Real.sq_sqrt hA_pos.le).symm
      _ = 4 * (m : ℝ) ^ 2 * (defocusingMoment 0 p η) ^ 2 := by rw [hsqrtA]; ring
  have hμ_eq : lamStar - q₀ = 4 * (m : ℝ) ^ 2 * η * (defocusingMoment 0 p η) ^ 2 := by
    have h1 : lamStar - q₀ = η * A := by dsimp [η]; exact (div_mul_cancel₀ _ hA_pos.ne').symm
    rw [h1, hA_eq]; ring
  have hint_u := ODE.setIntegral_abs_rpow_Icc_of_isDirichletHalfWaveOn hq
    (show 0 ≤ 2 * p.conjExponent by positivity) h01 hturn hQX hlen heq
  have hint_res : (∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) /
        Real.sqrt (ODE.signChangingKernel (lamStar - q₀) (-1)
          (2 * p.conjExponent - 1) a_m t)) =
      (Real.sqrt A)⁻¹ * defocusingMoment (2 * p.conjExponent) p η := by
    rw [defocusingMoment, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hker t, Real.sqrt_mul hA_pos.le, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  have ha_2p : a_m ^ (2 * p.conjExponent) =
      (4 * (m : ℝ) ^ 2 * p.conjExponent) ^ p * (defocusingMoment 0 p η) ^ (2 * p) := by
    have ha_sub : a_m ^ (2 * p.conjExponent - 2) =
        4 * (m : ℝ) ^ 2 * p.conjExponent * (defocusingMoment 0 p η) ^ 2 := by
      dsimp [A] at hA_eq
      field_simp [hpstar.ne'] at hA_eq
      rw [show 2 * p.conjExponent - 2 = 2 * (p.conjExponent - 1) by ring]
      linarith
    calc a_m ^ (2 * p.conjExponent)
        = (a_m ^ (2 * p.conjExponent - 2)) ^ p := by
            rw [← Real.rpow_mul ha.le, two_mul_conj_sub_two_mul_self hp]
      _ = (4 * (m : ℝ) ^ 2 * p.conjExponent * (defocusingMoment 0 p η) ^ 2) ^ p := by
            rw [ha_sub]
      _ = (4 * (m : ℝ) ^ 2 * p.conjExponent) ^ p *
            ((defocusingMoment 0 p η) ^ (2 : ℝ)) ^ p := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_two]
      _ = (4 * (m : ℝ) ^ 2 * p.conjExponent) ^ p * (defocusingMoment 0 p η) ^ (2 * p) := by
            rw [← Real.rpow_mul hM0_pos.le]
  have hint_total : (∫ x in Icc (0 : ℝ) 1, |u x| ^ (2 * p.conjExponent)) =
      (4 * (m : ℝ) ^ 2 * p.conjExponent) ^ p *
        (defocusingMoment 0 p η) ^ (2 * p - 1) * defocusingMoment (2 * p.conjExponent) p η := by
    rw [hint_u, hint_res, ha_2p, hsqrtA]
    have hpow_sub : (defocusingMoment 0 p η) ^ (2 * p) * (defocusingMoment 0 p η)⁻¹ =
        (defocusingMoment 0 p η) ^ (2 * p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hM0_pos, show 2 * p + -1 = 2 * p - 1 by ring]
    have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
    calc 2 * (m : ℝ) * ((4 * (m : ℝ) ^ 2 * p.conjExponent) ^ p *
            (defocusingMoment 0 p η) ^ (2 * p)) *
            ((2 * (m : ℝ) * defocusingMoment 0 p η)⁻¹ *
              defocusingMoment (2 * p.conjExponent) p η)
        = (2 * (m : ℝ) * (2 * (m : ℝ))⁻¹) * (4 * (m : ℝ) ^ 2 * p.conjExponent) ^ p *
            ((defocusingMoment 0 p η) ^ (2 * p) * (defocusingMoment 0 p η)⁻¹) *
            defocusingMoment (2 * p.conjExponent) p η := by rw [mul_inv]; ring
      _ = (4 * (m : ℝ) ^ 2 * p.conjExponent) ^ p *
            (defocusingMoment 0 p η) ^ (2 * p - 1) *
            defocusingMoment (2 * p.conjExponent) p η := by
          rw [mul_inv_cancel₀ hm_ne, one_mul, hpow_sub]
  refine ⟨η, hη_gt, hμ_eq, ?_⟩
  rw [hint_total, Real.mul_rpow (by positivity) hM1_pos.le,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ 4 * (m : ℝ) ^ 2 * p.conjExponent),
    mul_one_div_cancel (zero_lt_one.trans hp).ne', Real.rpow_one,
    ← Real.rpow_mul hM0_pos.le, show (2 * p - 1) * (1 / p) = (2 * p - 1) / p by ring]

/-- Quantitative `L^p` error formula: for all `1 < p < ∞`, `1 ≤ m`, and `q₀, lamStar ∈ ℝ`, every
optimal potential `qHat` solving Problem `(IOSP)` satisfies
`‖qHat - q₀‖_{L^p} = errorFormula p m q₀ lamStar`. -/
theorem norm_sub_eq_errorFormula_of_isIOSPSolution {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    {q₀ lamStar : ℝ} {qHat : Lp ℝ (ENNReal.ofReal p) μ01}
    (hsol : IsIOSPSolution (ENNReal.ofReal p) m lamStar
      (constPotential (ENNReal.ofReal p) q₀) qHat) :
    ‖qHat - constPotential (ENNReal.ofReal p) q₀‖ = errorFormula p m q₀ lamStar := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hpstar : 0 < p.conjExponent := hpq.symm.pos
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [errorFormula_def]
  split_ifs with hgt_p heq_p hgt0 heq0
  · obtain ⟨u, -, hu, hae_q⟩ := optimalPotential_ae_eq_of_gt hp hm hgt_p hsol
    have hae_sub : (fun x ↦ qHat x - q₀) =ᵐ[μ01]
        fun x ↦ 1 * |u x| ^ (2 * p.conjExponent - 2) := by
      filter_upwards [hae_q] with x hx; linarith
    rw [lp_norm_sub_const_eq_rpow_integral hp (Or.inl rfl) hae_sub]
    obtain ⟨h01, -, a_m, s, _, hturn, hQ, hlen, heq⟩ :=
      (ODE.isDirichletHalfWaveOn_iff_exists_turningPoint (Or.inl rfl) hq).mp hu
    have htime : ODE.signChangingTimeMap (lamStar - q₀) 1 (2 * p.conjExponent - 1) a_m =
        2 / (m : ℝ) := by field_simp [hm_pos.ne'] at hlen ⊢; linarith
    have ha_eq := turningAmplitude_eq_funcV2Inv hp hm hgt_p hturn.1 hQ htime
    have hgt0' : q₀ < lamStar := by
      have : 0 < ((m : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hm_pos Real.pi_pos)
      linarith
    have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt0'
    rw [ODE.setIntegral_abs_rpow_Icc_of_isDirichletHalfWaveOn hq (by positivity) h01 hturn hQ
      hlen heq]
    congr 1
    have hint_eq : (∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) /
          Real.sqrt (ODE.signChangingKernel (lamStar - q₀) 1 (2 * p.conjExponent - 1) a_m t)) =
        (Real.sqrt (lamStar - q₀))⁻¹ * (a_m ^ (2 * p.conjExponent))⁻¹ *
          (lamStar - q₀) ^ p * funcU2 p q₀ lamStar a_m := by
      rw [funcU2_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [ODE.signChangingKernel_eq_mul_halfWaveKernel hμ.ne', Real.sqrt_mul hμ.le,
        ODE.halfWaveKernel_apply, Real.rpow_neg hμ.le]
      have ha_ne : a_m ^ (2 * p.conjExponent) ≠ 0 := (Real.rpow_pos_of_pos hturn.1 _).ne'
      have hμp_ne : (lamStar - q₀) ^ p ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
      have hsq_ne : Real.sqrt (lamStar - q₀) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
      have hker_eq : 1 - t ^ 2 + -(1 : ℝ) * a_m ^ (2 * p.conjExponent - 2) / (lamStar - q₀) /
            p.conjExponent * (1 - t ^ (2 * p.conjExponent)) =
          1 - t ^ 2 - a_m ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
            (1 - t ^ (2 * p.conjExponent)) := by
        field_simp [hpstar.ne', hμ.ne']; ring
      rw [hker_eq]
      field_simp [ha_ne, hμp_ne, hsq_ne]
    rw [hint_eq, ← ha_eq]
    have ha_ne : a_m ^ (2 * p.conjExponent) ≠ 0 := (Real.rpow_pos_of_pos hturn.1 _).ne'
    have hμ_rpow : (Real.sqrt (lamStar - q₀))⁻¹ * (lamStar - q₀) ^ p =
        (lamStar - q₀) ^ (p - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hμ.le, ← Real.rpow_add hμ,
        show -(1 / 2) + p = p - 1 / 2 by ring]
    calc 2 * (m : ℝ) * a_m ^ (2 * p.conjExponent) *
          ((Real.sqrt (lamStar - q₀))⁻¹ * (a_m ^ (2 * p.conjExponent))⁻¹ *
            (lamStar - q₀) ^ p * funcU2 p q₀ lamStar a_m)
        = 2 * (m : ℝ) * (a_m ^ (2 * p.conjExponent) * (a_m ^ (2 * p.conjExponent))⁻¹) *
            ((Real.sqrt (lamStar - q₀))⁻¹ * (lamStar - q₀) ^ p) *
            funcU2 p q₀ lamStar a_m := by ring
      _ = 2 * (m : ℝ) * (lamStar - q₀) ^ (p - 1 / 2) * funcU2 p q₀ lamStar a_m := by
          rw [mul_inv_cancel₀ ha_ne, mul_one, hμ_rpow]
  · have hq0_ev : ODE.slDirichletEigenvalue (constPotential (ENNReal.ofReal p) q₀) 0 1 m =
        lamStar := by
      rw [slDirichletEigenvalue_constPotential _ q₀ hm, heq_p]
    rw [(isIOSPSolution_iff_eq_of_eigenvalue_eq (ENNReal.one_le_ofReal.mpr hp.le) hq0_ev).mp hsol,
      sub_self, Lp.norm_zero]
  · have hlt_p : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2 :=
      lt_of_le_of_ne (not_lt.mp hgt_p) heq_p
    obtain ⟨u, -, hu, hae_q⟩ := optimalPotential_ae_eq_of_lt hp hm hlt_p hsol
    have hae_sub : (fun x ↦ qHat x - q₀) =ᵐ[μ01]
        fun x ↦ (-1) * |u x| ^ (2 * p.conjExponent - 2) := by
      filter_upwards [hae_q] with x hx; linarith
    rw [lp_norm_sub_const_eq_rpow_integral hp (Or.inr rfl) hae_sub]
    obtain ⟨h01, -, a_m, s, _, hturn, hQ, hlen, heq⟩ :=
      (ODE.isDirichletHalfWaveOn_iff_exists_turningPoint (Or.inr rfl) hq).mp hu
    have htime : ODE.signChangingTimeMap (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m =
        2 / (m : ℝ) := by field_simp [hm_pos.ne'] at hlen ⊢; linarith
    have ha_eq := turningAmplitude_eq_funcV1Inv hp hm hgt0 hturn.1 htime
    have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt0
    rw [ODE.setIntegral_abs_rpow_Icc_of_isDirichletHalfWaveOn hq (by positivity) h01 hturn hQ
      hlen heq]
    congr 1
    have hint_eq : (∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) /
          Real.sqrt (ODE.signChangingKernel (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m t)) =
        (Real.sqrt (lamStar - q₀))⁻¹ * (a_m ^ (2 * p.conjExponent))⁻¹ *
          (lamStar - q₀) ^ p * funcU1 p q₀ lamStar a_m := by
      rw [funcU1_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [ODE.signChangingKernel_eq_mul_halfWaveKernel hμ.ne', Real.sqrt_mul hμ.le,
        ODE.halfWaveKernel_apply, Real.rpow_neg hμ.le]
      have ha_ne : a_m ^ (2 * p.conjExponent) ≠ 0 := (Real.rpow_pos_of_pos hturn.1 _).ne'
      have hμp_ne : (lamStar - q₀) ^ p ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
      have hsq_ne : Real.sqrt (lamStar - q₀) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
      have hker_eq : 1 - t ^ 2 + -(-1 : ℝ) * a_m ^ (2 * p.conjExponent - 2) / (lamStar - q₀) /
            p.conjExponent * (1 - t ^ (2 * p.conjExponent)) =
          1 - t ^ 2 + a_m ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
            (1 - t ^ (2 * p.conjExponent)) := by
        field_simp [hpstar.ne', hμ.ne']
      rw [hker_eq]
      field_simp [ha_ne, hμp_ne, hsq_ne]
    rw [hint_eq, ← ha_eq]
    have ha_ne : a_m ^ (2 * p.conjExponent) ≠ 0 := (Real.rpow_pos_of_pos hturn.1 _).ne'
    have hμ_rpow : (Real.sqrt (lamStar - q₀))⁻¹ * (lamStar - q₀) ^ p =
        (lamStar - q₀) ^ (p - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hμ.le, ← Real.rpow_add hμ,
        show -(1 / 2) + p = p - 1 / 2 by ring]
    calc 2 * (m : ℝ) * a_m ^ (2 * p.conjExponent) *
          ((Real.sqrt (lamStar - q₀))⁻¹ * (a_m ^ (2 * p.conjExponent))⁻¹ *
            (lamStar - q₀) ^ p * funcU1 p q₀ lamStar a_m)
        = 2 * (m : ℝ) * (a_m ^ (2 * p.conjExponent) * (a_m ^ (2 * p.conjExponent))⁻¹) *
            ((Real.sqrt (lamStar - q₀))⁻¹ * (lamStar - q₀) ^ p) *
            funcU1 p q₀ lamStar a_m := by ring
      _ = 2 * (m : ℝ) * (lamStar - q₀) ^ (p - 1 / 2) * funcU1 p q₀ lamStar a_m := by
          rw [mul_inv_cancel₀ ha_ne, mul_one, hμ_rpow]
  · have hlt_p : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2 := by
      have : 0 < ((m : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hm_pos Real.pi_pos)
      linarith [heq0]
    obtain ⟨u, -, hu, hae_q⟩ := optimalPotential_ae_eq_of_lt hp hm hlt_p hsol
    have hae_sub : (fun x ↦ qHat x - q₀) =ᵐ[μ01]
        fun x ↦ (-1) * |u x| ^ (2 * p.conjExponent - 2) := by
      filter_upwards [hae_q] with x hx; linarith
    rw [lp_norm_sub_const_eq_rpow_integral hp (Or.inr rfl) hae_sub]
    obtain ⟨η, hη_gt, hμ_eq, hval⟩ := setIntegral_halfWave_eq_defocusing hp hu
    rw [heq0, sub_self] at hμ_eq
    have hM0_ne : (defocusingMoment 0 p η) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (defocusingMoment_pos hp hη_gt le_rfl).ne'
    have h4m_ne : (4 * (m : ℝ) ^ 2) ≠ 0 := by positivity
    have hη0 : η = 0 := by
      have h1 : (4 * (m : ℝ) ^ 2 * (defocusingMoment 0 p η) ^ 2) * η = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero h4m_ne hM0_ne)
    subst hη0
    rwa [defocusingMoment_zero_zero, defocusingMoment_two_conj_zero] at hval
  · have hlt0 : lamStar < q₀ := lt_of_le_of_ne (not_lt.mp hgt0) heq0
    have hlt_p : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2 := by
      have : 0 < ((m : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hm_pos Real.pi_pos)
      linarith
    obtain ⟨u, -, hu, hae_q⟩ := optimalPotential_ae_eq_of_lt hp hm hlt_p hsol
    have hae_sub : (fun x ↦ qHat x - q₀) =ᵐ[μ01]
        fun x ↦ (-1) * |u x| ^ (2 * p.conjExponent - 2) := by
      filter_upwards [hae_q] with x hx; linarith
    rw [lp_norm_sub_const_eq_rpow_integral hp (Or.inr rfl) hae_sub]
    obtain ⟨h01, -, a_m, s, hs, hturn, hQ, hlen, heq⟩ :=
      (ODE.isDirichletHalfWaveOn_iff_exists_turningPoint (Or.inr rfl) hq).mp hu
    have htime : ODE.signChangingTimeMap (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m =
        2 / (m : ℝ) := by field_simp [hm_pos.ne'] at hlen ⊢; linarith
    have ha_eq := turningAmplitude_eq_funcV3Inv hp hm hlt0 hs hturn htime
    have hμ : 0 < q₀ - lamStar := sub_pos.mpr hlt0
    rw [ODE.setIntegral_abs_rpow_Icc_of_isDirichletHalfWaveOn hq (by positivity) h01 hturn hQ
      hlen heq]
    congr 1
    have hint_eq : (∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) /
          Real.sqrt (ODE.signChangingKernel (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m t)) =
        (Real.sqrt (q₀ - lamStar))⁻¹ * (a_m ^ (2 * p.conjExponent))⁻¹ *
          (q₀ - lamStar) ^ p * funcU3 p q₀ lamStar a_m := by
      rw [funcU3_apply]
      have ha_ne : a_m ^ (2 * p.conjExponent) ≠ 0 := (Real.rpow_pos_of_pos hturn.1 _).ne'
      have hμp_ne : (q₀ - lamStar) ^ p ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
      have hcancel : (Real.sqrt (q₀ - lamStar))⁻¹ * (a_m ^ (2 * p.conjExponent))⁻¹ *
            (q₀ - lamStar) ^ p *
            (a_m ^ (2 * p.conjExponent) * (q₀ - lamStar) ^ (-p) *
              ∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) / Real.sqrt
                (a_m ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
                  (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2))) =
          (Real.sqrt (q₀ - lamStar))⁻¹ *
            ∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) / Real.sqrt
              (a_m ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
                (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2)) := by
        rw [Real.rpow_neg hμ.le]
        field_simp [ha_ne, hμp_ne]
      rw [hcancel, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hker : ODE.signChangingKernel (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m t =
          (q₀ - lamStar) * (a_m ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
            (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2)) := by
        rw [ODE.signChangingKernel_apply,
          show (2 * p.conjExponent - 1) - 1 = 2 * p.conjExponent - 2 by ring,
          show (2 * p.conjExponent - 1) + 1 = 2 * p.conjExponent by ring]
        field_simp [hpstar.ne', hμ.ne']; ring
      rw [hker, Real.sqrt_mul hμ.le, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    rw [hint_eq, ← ha_eq]
    have ha_ne : a_m ^ (2 * p.conjExponent) ≠ 0 := (Real.rpow_pos_of_pos hturn.1 _).ne'
    have hμ_rpow : (Real.sqrt (q₀ - lamStar))⁻¹ * (q₀ - lamStar) ^ p =
        (q₀ - lamStar) ^ (p - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hμ.le, ← Real.rpow_add hμ,
        show -(1 / 2) + p = p - 1 / 2 by ring]
    calc 2 * (m : ℝ) * a_m ^ (2 * p.conjExponent) *
          ((Real.sqrt (q₀ - lamStar))⁻¹ * (a_m ^ (2 * p.conjExponent))⁻¹ *
            (q₀ - lamStar) ^ p * funcU3 p q₀ lamStar a_m)
        = 2 * (m : ℝ) * (a_m ^ (2 * p.conjExponent) * (a_m ^ (2 * p.conjExponent))⁻¹) *
            ((Real.sqrt (q₀ - lamStar))⁻¹ * (q₀ - lamStar) ^ p) *
            funcU3 p q₀ lamStar a_m := by ring
      _ = 2 * (m : ℝ) * (q₀ - lamStar) ^ (p - 1 / 2) * funcU3 p q₀ lamStar a_m := by
          rw [mul_inv_cancel₀ ha_ne, mul_one, hμ_rpow]

/-! ### 3. Remark 4.1: Global Continuity and Two-Sided Threshold Limits of `errorFormula` -/

private lemma errorFormula_eq_unified_of_gt {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    {q₀ lamStar : ℝ} (hgt : q₀ < lamStar) :
    errorFormula p m q₀ lamStar =
      (2 * (m : ℝ) * (lamStar - q₀) ^ (p - 1 / 2) *
        |ODE.halfWaveMomentInv p (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ)))| ^ p *
          ODE.halfWavePowerMoment (2 * p.conjExponent) p
            (ODE.halfWaveMomentInv p (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ))))) ^ (1 / p) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  set y : ℝ := Real.sqrt (lamStar - q₀) / (2 * (m : ℝ))
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr hμ) (by positivity)
  rw [errorFormula_def]
  split_ifs with hgt_p heq_p
  · have hy_gt : Real.pi / 2 < y := by
      have hmul : (m : ℝ) * Real.pi < Real.sqrt (lamStar - q₀) := by
        by_contra! hle
        have hsq : lamStar - q₀ ≤ ((m : ℝ) * Real.pi) ^ 2 := by
          nlinarith [Real.sq_sqrt hμ.le, Real.sqrt_pos.mpr hμ]
        linarith
      dsimp [y]
      field_simp [hm_pos.ne']
      linarith
    have hσ_neg : ODE.halfWaveMomentInv p y < 0 :=
      (ODE.halfWaveMomentInv_neg_iff hp hy_pos).mpr hy_gt
    have hα_pos : 0 ≤ funcV2Inv p q₀ lamStar y := (funcV2Inv_mem_Ioo hp hgt hy_gt).1.le
    rw [funcU2_eq_halfWavePowerMoment hp hgt hα_pos, funcV2Inv_eq_halfWaveMomentInv hp hgt hy_gt]
    have hpow : (((lamStar - q₀) * (-ODE.halfWaveMomentInv p y)) ^ ((p - 1) / 2)) ^
          (2 * p.conjExponent - 2) / (lamStar - q₀) = -ODE.halfWaveMomentInv p y := by
      rw [← Real.rpow_mul (mul_pos hμ (neg_pos.mpr hσ_neg)).le,
        half_sub_one_mul_two_conj_sub_two' hp, Real.rpow_one, mul_div_cancel_left₀ _ hμ.ne']
    have hneg_pow : -(((lamStar - q₀) * (-ODE.halfWaveMomentInv p y)) ^ ((p - 1) / 2)) ^
          (2 * p.conjExponent - 2) / (lamStar - q₀) = ODE.halfWaveMomentInv p y := by
      rw [neg_div, hpow, neg_neg]
    rw [hpow, hneg_pow, abs_of_neg hσ_neg]
    congr 1
    ring
  · have hy_eq : y = Real.pi / 2 := by
      dsimp [y]
      rw [heq_p, add_sub_cancel_left, Real.sqrt_sq (mul_pos hm_pos Real.pi_pos).le]
      field_simp [hm_pos.ne']
    rw [hy_eq, ODE.halfWaveMomentInv_pi_div_two hp, abs_zero,
      Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero, zero_mul,
      Real.zero_rpow (one_div_ne_zero (zero_lt_one.trans hp).ne')]
  · have hlt_p : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2 :=
      lt_of_le_of_ne (not_lt.mp hgt_p) heq_p
    have hy_lt : y < Real.pi / 2 := by
      have hmul : Real.sqrt (lamStar - q₀) < (m : ℝ) * Real.pi := by
        by_contra! hge
        have hsq : ((m : ℝ) * Real.pi) ^ 2 ≤ lamStar - q₀ := by
          nlinarith [Real.sq_sqrt hμ.le, mul_pos hm_pos Real.pi_pos]
        linarith
      dsimp [y]
      field_simp [hm_pos.ne']
      linarith
    have hy_mem : y ∈ Ioo 0 (Real.pi / 2) := ⟨hy_pos, hy_lt⟩
    have hσ_pos : 0 < ODE.halfWaveMomentInv p y :=
      (ODE.halfWaveMomentInv_pos_iff hp hy_pos).mpr hy_lt
    have hα_pos : 0 ≤ funcV1Inv p q₀ lamStar y := (funcV1Inv_mem_Ioi hp hgt hy_mem).le
    rw [funcU1_eq_halfWavePowerMoment hp hgt hα_pos, funcV1Inv_eq_halfWaveMomentInv hp hgt hy_mem]
    have hpow : (((lamStar - q₀) * ODE.halfWaveMomentInv p y) ^ ((p - 1) / 2)) ^
          (2 * p.conjExponent - 2) / (lamStar - q₀) = ODE.halfWaveMomentInv p y := by
      rw [← Real.rpow_mul (mul_pos hμ hσ_pos).le, half_sub_one_mul_two_conj_sub_two' hp,
        Real.rpow_one, mul_div_cancel_left₀ _ hμ.ne']
    rw [hpow, abs_of_pos hσ_pos]
    congr 1
    ring

private lemma continuousOn_errorFormula_Ioi {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) (q₀ : ℝ) :
    ContinuousOn (errorFormula p m q₀) (Ioi q₀) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hpstar : 0 < p.conjExponent := hpq.symm.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ContinuousOn.congr (f := fun lamStar ↦
    (2 * (m : ℝ) * (lamStar - q₀) ^ (p - 1 / 2) *
      |ODE.halfWaveMomentInv p (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ)))| ^ p *
        ODE.halfWavePowerMoment (2 * p.conjExponent) p
          (ODE.halfWaveMomentInv p (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ))))) ^ (1 / p)) ?_
    fun lamStar hlam ↦ errorFormula_eq_unified_of_gt hp hm hlam
  intro lamStar hlam
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hlam
  set y₀ : ℝ := Real.sqrt (lamStar - q₀) / (2 * (m : ℝ))
  have hy₀ : 0 < y₀ := div_pos (Real.sqrt_pos.mpr hμ) (by positivity)
  have hy_cont : ContinuousAt (fun z : ℝ ↦ Real.sqrt (z - q₀) / (2 * (m : ℝ))) lamStar :=
    ((continuousAt_id.sub continuousAt_const).sqrt).div_const _
  have hσ_cont : ContinuousAt
      (fun z : ℝ ↦ ODE.halfWaveMomentInv p (Real.sqrt (z - q₀) / (2 * (m : ℝ)))) lamStar :=
    (ODE.continuousAt_halfWaveMomentInv hp hy₀).tendsto.comp hy_cont.tendsto
  have hσ_gt : -1 < ODE.halfWaveMomentInv p y₀ := ODE.halfWaveMomentInv_mem_Ioi hp hy₀
  have hM_cont : ContinuousAt (fun z : ℝ ↦ ODE.halfWavePowerMoment (2 * p.conjExponent) p
      (ODE.halfWaveMomentInv p (Real.sqrt (z - q₀) / (2 * (m : ℝ))))) lamStar :=
    ((ODE.continuousOn_halfWavePowerMoment hp (by positivity)).continuousAt
      (Ioi_mem_nhds hσ_gt)).tendsto.comp hσ_cont.tendsto
  have hrpow1 : ContinuousAt (fun z : ℝ ↦ (z - q₀) ^ (p - 1 / 2)) lamStar :=
    (continuousAt_id.sub continuousAt_const).rpow_const (Or.inl hμ.ne')
  have hrpow2 : ContinuousAt (fun z : ℝ ↦
      |ODE.halfWaveMomentInv p (Real.sqrt (z - q₀) / (2 * (m : ℝ)))| ^ p) lamStar :=
    hσ_cont.abs.rpow_const (Or.inr (zero_lt_one.trans hp).le)
  exact ((((continuousAt_const.mul hrpow1).mul hrpow2).mul hM_cont).rpow_const
    (Or.inr (by positivity))).continuousWithinAt

private lemma continuousOn_errorFormula_Iio_priorEigenvalue {p : ℝ} (hp : 1 < p) {m : ℕ}
    (hm : 1 ≤ m) (q₀ : ℝ) :
    ContinuousOn (errorFormula p m q₀) (Iio (q₀ + ((m : ℝ) * Real.pi) ^ 2)) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hpstar : 0 < p.conjExponent := hpq.symm.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hex_eta : ∀ z < q₀ + ((m : ℝ) * Real.pi) ^ 2, ∃ η : ℝ,
      -1 < η ∧ z - q₀ = 4 * (m : ℝ) ^ 2 * η * (defocusingMoment 0 p η) ^ 2 ∧
      errorFormula p m q₀ z = 4 * (m : ℝ) ^ 2 * p.conjExponent *
        (defocusingMoment 0 p η) ^ ((2 * p - 1) / p) *
          (defocusingMoment (2 * p.conjExponent) p η) ^ (1 / p) := fun z hz ↦ by
    obtain ⟨qHat, hsol⟩ := exists_isIOSPSolution_ofReal hp hm z
      (constPotential (ENNReal.ofReal p) q₀)
    obtain ⟨u, -, hu, hae_q⟩ := optimalPotential_ae_eq_of_lt hp hm hz hsol
    have hae_sub : (fun x ↦ qHat x - q₀) =ᵐ[μ01]
        fun x ↦ (-1) * |u x| ^ (2 * p.conjExponent - 2) := by
      filter_upwards [hae_q] with x hx; linarith
    obtain ⟨η, hη, hμ_eq, hval⟩ := setIntegral_halfWave_eq_defocusing hp hu
    refine ⟨η, hη, hμ_eq, ?_⟩
    rw [← norm_sub_eq_errorFormula_of_isIOSPSolution hp hm hsol,
      lp_norm_sub_const_eq_rpow_integral hp (Or.inr rfl) hae_sub, hval]
  let Φ : ℝ → ℝ := fun η ↦ 4 * (m : ℝ) ^ 2 * η * (defocusingMoment 0 p η) ^ 2
  have hΦ_strict : StrictMonoOn Φ (Ioi (-1)) := by
    intro η₁ hη₁ η₂ hη₂ hlt_η
    dsimp [Φ]
    have hη₁' : -1 < η₁ := hη₁
    have hM₁ : 0 < defocusingMoment 0 p η₁ := defocusingMoment_pos hp hη₁ le_rfl
    have hM₂ : 0 < defocusingMoment 0 p η₂ := defocusingMoment_pos hp hη₂ le_rfl
    rcases lt_or_ge η₁ 0 with hneg₁ | hnonneg₁
    · rcases le_or_gt 0 η₂ with hnonneg₂ | hneg₂
      · have hL : 4 * (m : ℝ) ^ 2 * η₁ * (defocusingMoment 0 p η₁) ^ 2 < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg₁) (sq_pos_of_pos hM₁)
        have hR : 0 ≤ 4 * (m : ℝ) ^ 2 * η₂ * (defocusingMoment 0 p η₂) ^ 2 :=
          mul_nonneg (mul_nonneg (by positivity) hnonneg₂) (sq_nonneg _)
        exact lt_of_lt_of_le hL hR
      · have hle_M : defocusingMoment 0 p η₂ ≤ defocusingMoment 0 p η₁ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (intervalIntegrable_defocusingMoment hp hη₂ le_rfl)
            (intervalIntegrable_defocusingMoment hp hη₁ le_rfl) fun t ht ↦ ?_
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · simp
          · have hc₁ : 0 < min 1 (1 + η₁) := lt_min zero_lt_one (by linarith)
            have hK₁ : 0 < (1 - t ^ (2 * p.conjExponent)) + η₁ * (1 - t ^ 2) :=
              (mul_pos hc₁ (by nlinarith [ht.1, ht1])).trans_le
                (defocusingKernel_lowerBound hp ⟨ht.1, ht1.le⟩)
            have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht1]
            simp only [Real.rpow_zero, one_div]
            exact inv_anti₀ (Real.sqrt_pos.mpr hK₁)
              (Real.sqrt_le_sqrt (by nlinarith))
        have hsq_le : (defocusingMoment 0 p η₂) ^ 2 ≤ (defocusingMoment 0 p η₁) ^ 2 :=
          pow_le_pow_left₀ hM₂.le hle_M 2
        have hmul_lt : η₁ * (defocusingMoment 0 p η₁) ^ 2 <
            η₂ * (defocusingMoment 0 p η₂) ^ 2 :=
          lt_of_le_of_lt (mul_le_mul_of_nonpos_left hsq_le hneg₁.le)
            (mul_lt_mul_of_pos_right hlt_η (sq_pos_of_pos hM₂))
        have hscaled :=
          mul_lt_mul_of_pos_left hmul_lt (by positivity : (0 : ℝ) < 4 * (m : ℝ) ^ 2)
        linarith
    · have hpos₂ : 0 < η₂ := lt_of_le_of_lt hnonneg₁ hlt_η
      have hscale : ∀ η > (0 : ℝ), η * (defocusingMoment 0 p η) ^ 2 =
          (ODE.halfWaveMoment 0 p (p.conjExponent / η)) ^ 2 := fun η hη_pos ↦ by
        have hrew : defocusingMoment 0 p η =
            (Real.sqrt η)⁻¹ * ODE.halfWaveMoment 0 p (p.conjExponent / η) := by
          rw [defocusingMoment, ODE.halfWaveMoment_apply, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          have hker : (1 - t ^ (2 * p.conjExponent)) + η * (1 - t ^ 2) =
              η * ODE.halfWaveKernel p (p.conjExponent / η) t := by
            rw [ODE.halfWaveKernel_apply]
            field_simp [hη_pos.ne', hpstar.ne']; ring
          rw [hker, Real.sqrt_mul hη_pos.le, Real.rpow_zero, pow_zero, one_div, one_div, mul_inv]
        rw [hrew, mul_pow, inv_pow, Real.sq_sqrt hη_pos.le, ← mul_assoc,
          mul_inv_cancel₀ hη_pos.ne', one_mul]
      rcases eq_or_lt_of_le hnonneg₁ with rfl | hpos₁
      · simp only [mul_zero, zero_mul]
        exact mul_pos (mul_pos (by positivity) hpos₂) (sq_pos_of_pos hM₂)
      · have hlt_inv : p.conjExponent / η₂ < p.conjExponent / η₁ :=
          div_lt_div_of_pos_left hpstar hpos₁ hlt_η
        have hlt_hw := ODE.strictAntiOn_halfWaveMoment 0 hp
          (lt_trans (by norm_num) (div_pos hpstar hpos₂))
          (lt_trans (by norm_num) (div_pos hpstar hpos₁)) hlt_inv
        have hhw_pos : 0 < ODE.halfWaveMoment 0 p (p.conjExponent / η₁) :=
          ODE.halfWaveMoment_pos 0 hp (lt_trans (by norm_num) (div_pos hpstar hpos₁))
        have hsq_lt : (ODE.halfWaveMoment 0 p (p.conjExponent / η₁)) ^ 2 <
            (ODE.halfWaveMoment 0 p (p.conjExponent / η₂)) ^ 2 :=
          pow_lt_pow_left₀ hlt_hw hhw_pos.le two_ne_zero
        have h4m : 0 < 4 * (m : ℝ) ^ 2 := by positivity
        have h1 := hscale η₁ hpos₁
        have h2 := hscale η₂ hpos₂
        nlinarith
  have himg_sub : (fun z ↦ z - q₀) '' Iio (q₀ + ((m : ℝ) * Real.pi) ^ 2) ⊆ Φ '' Ioi (-1) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨η, hη, hμ_eq, -⟩ := hex_eta z hz
    exact ⟨η, hη, hμ_eq.symm⟩
  let ΦInv : ℝ → ℝ := Function.invFunOn Φ (Ioi (-1))
  have hΦInv_cont : ContinuousOn ΦInv (Φ '' Ioi (-1)) :=
    ODE.strictMono_inv_continuousOn hΦ_strict (fun y hy ↦ Function.invFunOn_mem hy)
      (fun y hy ↦ Function.invFunOn_eq hy) (convex_Ioi (-1))
  intro z₀ hz₀
  have hz₀_mem : z₀ - q₀ ∈ Φ '' Ioi (-1) := himg_sub ⟨z₀, hz₀, rfl⟩
  have hsub_tendsto : Tendsto (fun z : ℝ ↦ z - q₀)
      (𝓝[Iio (q₀ + ((m : ℝ) * Real.pi) ^ 2)] z₀) (𝓝[Φ '' Ioi (-1)] (z₀ - q₀)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuousWithinAt_id.sub continuousWithinAt_const).tendsto,
        eventually_mem_nhdsWithin.mono fun z hz ↦ himg_sub ⟨z, hz, rfl⟩⟩
  have hη_cont : ContinuousWithinAt (fun z ↦ ΦInv (z - q₀))
      (Iio (q₀ + ((m : ℝ) * Real.pi) ^ 2)) z₀ :=
    (hΦInv_cont (z₀ - q₀) hz₀_mem).tendsto.comp hsub_tendsto
  have hη₀_gt : -1 < ΦInv (z₀ - q₀) := Function.invFunOn_mem hz₀_mem
  have hM0_pos : 0 < defocusingMoment 0 p (ΦInv (z₀ - q₀)) :=
    defocusingMoment_pos hp hη₀_gt le_rfl
  have hM1_pos : 0 < defocusingMoment (2 * p.conjExponent) p (ΦInv (z₀ - q₀)) :=
    defocusingMoment_pos hp hη₀_gt (by positivity)
  let G : ℝ → ℝ := fun η ↦ 4 * (m : ℝ) ^ 2 * p.conjExponent *
    (defocusingMoment 0 p η) ^ ((2 * p - 1) / p) *
      (defocusingMoment (2 * p.conjExponent) p η) ^ (1 / p)
  have hG_cont : ContinuousAt G (ΦInv (z₀ - q₀)) :=
    (continuousAt_const.mul
      ((continuousAt_defocusingMoment hp hη₀_gt le_rfl).rpow_const (Or.inl hM0_pos.ne'))).mul
      ((continuousAt_defocusingMoment hp hη₀_gt (by positivity)).rpow_const
        (Or.inl hM1_pos.ne'))
  have hcomp : ContinuousWithinAt (fun z ↦ G (ΦInv (z - q₀)))
      (Iio (q₀ + ((m : ℝ) * Real.pi) ^ 2)) z₀ :=
    hG_cont.tendsto.comp hη_cont.tendsto
  refine hcomp.congr (fun z hz ↦ ?_) ?_
  · obtain ⟨η, hη, hμ_eq, herr⟩ := hex_eta z hz
    have hΦ_eq : ΦInv (z - q₀) = η := by
      change Function.invFunOn Φ (Ioi (-1)) (z - q₀) = η
      rw [hμ_eq]
      exact hΦ_strict.injOn (Function.invFunOn_mem ⟨η, hη, rfl⟩) hη
        (Function.invFunOn_eq ⟨η, hη, rfl⟩)
    rw [herr, hΦ_eq]
  · obtain ⟨η, hη, hμ_eq, herr⟩ := hex_eta z₀ hz₀
    have hΦ_eq : ΦInv (z₀ - q₀) = η := by
      change Function.invFunOn Φ (Ioi (-1)) (z₀ - q₀) = η
      rw [hμ_eq]
      exact hΦ_strict.injOn (Function.invFunOn_mem ⟨η, hη, rfl⟩) hη
        (Function.invFunOn_eq ⟨η, hη, rfl⟩)
    rw [herr, hΦ_eq]

/-- Global continuity: for all `1 < p < ∞`, `1 ≤ m`, and `q₀ ∈ ℝ`, the five-regime optimal error
function `lamStar ↦ errorFormula p m q₀ lamStar` is continuous on all of `ℝ`. -/
theorem continuous_errorFormula {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) (q₀ : ℝ) :
    Continuous (errorFormula p m q₀) := by
  rw [continuous_iff_continuousAt]
  intro lamStar
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos_pi : 0 < ((m : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hm_pos Real.pi_pos)
  rcases lt_or_ge q₀ lamStar with hgt | hle
  · exact (continuousOn_errorFormula_Ioi hp hm q₀).continuousAt (Ioi_mem_nhds hgt)
  · have hlt_pi : lamStar < q₀ + ((m : ℝ) * Real.pi) ^ 2 := by linarith
    exact (continuousOn_errorFormula_Iio_priorEigenvalue hp hm q₀).continuousAt
      (Iio_mem_nhds hlt_pi)

/-- Right-hand limit of `errorFormula p m q₀` at the unperturbed prior eigenvalue
`q₀ + m² π²`. -/
theorem tendsto_errorFormula_nhdsGT_priorEigenvalue {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (q₀ : ℝ) :
    Tendsto (errorFormula p m q₀) (𝓝[>] (q₀ + ((m : ℝ) * Real.pi) ^ 2))
      (𝓝 (errorFormula p m q₀ (q₀ + ((m : ℝ) * Real.pi) ^ 2))) :=
  (continuous_errorFormula hp hm q₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Left-hand limit of `errorFormula p m q₀` at the unperturbed prior eigenvalue
`q₀ + m² π²`. -/
theorem tendsto_errorFormula_nhdsLT_priorEigenvalue {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (q₀ : ℝ) :
    Tendsto (errorFormula p m q₀) (𝓝[<] (q₀ + ((m : ℝ) * Real.pi) ^ 2))
      (𝓝 (errorFormula p m q₀ (q₀ + ((m : ℝ) * Real.pi) ^ 2))) :=
  (continuous_errorFormula hp hm q₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand limit of `errorFormula p m q₀` at the threshold `q₀`. -/
theorem tendsto_errorFormula_nhdsGT_priorValue {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (q₀ : ℝ) :
    Tendsto (errorFormula p m q₀) (𝓝[>] q₀) (𝓝 (errorFormula p m q₀ q₀)) :=
  (continuous_errorFormula hp hm q₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Left-hand limit of `errorFormula p m q₀` at the threshold `q₀`. -/
theorem tendsto_errorFormula_nhdsLT_priorValue {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (q₀ : ℝ) :
    Tendsto (errorFormula p m q₀) (𝓝[<] q₀) (𝓝 (errorFormula p m q₀ q₀)) :=
  (continuous_errorFormula hp hm q₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end Papers.arxiv_2603_19824

end
