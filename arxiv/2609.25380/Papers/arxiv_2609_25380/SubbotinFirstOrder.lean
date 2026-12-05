module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Eichelsbacher, "Stein Solution
   Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions",
   arXiv:2609.25380 (v1), https://arxiv.org/abs/2609.25380. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25380.SubbotinBelowTwo

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subbotin Stein Solution Factors: Sub-Gaussian First-Order Sharpness (`1 < β < 2`)

Formalization under standard Lean axioms of the pointwise indicator envelope bounds and sharp
unit first-order Stein solution factors in the sub-Gaussian Subbotin regime `1 < β < 2` (Section 8
of Peter Eichelsbacher, *Stein Solution Factors via Mills Ratios: Affine Birth Rates and Symmetric
Potential Distributions*, `arXiv:2609.25380v1`), re-exporting
`Papers.«arxiv-2609.25380».SubbotinBelowTwo`.

## Main declarations

* `Papers.«arxiv-2609.25380».subbotin_below_two_iSup_indSol`,
  `Papers.«arxiv-2609.25380».subbotin_below_two_iSup_z_indSol`,
  `Papers.«arxiv-2609.25380».subbotin_below_two_firstOrder_sharp`: pointwise indicator envelope
  identities (`sup_x |f_z(x)| = H_{β, lam}(z)` and `sup_z |f_z(x)| = H_{β, lam}(x)`) and sharp
  unit first-order derivative and score-weighted Stein solution factors for `1 < β < 2`.

## Source correspondence

Formalizes the pointwise envelope representation and first-order sharpness part of Proposition
`prop:subbotin-below-two` in Section 8 (`\label{sec:continuous-examples}`) of
`MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Interval Topology

namespace Papers.arxiv_2609_25380

/-! ### 3B. Sub-Gaussian First-Order Sharpness (`1 < β < 2`) -/

section SubGaussianFirstOrder

private lemma deriv_subbotinPotential_pos_of_pos {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam)
    {y : ℝ} (hy : 0 < y) :
    0 < deriv (subbotinPotential β lam) y := by
  rw [deriv_subbotinPotential hβ lam y, Real.sign_of_pos hy, abs_of_pos hy]
  positivity

private lemma second_deriv_subbotinPotential_nonneg_of_pos {β lam : ℝ} (hβ : 1 < β)
    (hlam : 0 < lam) {y : ℝ} (hy : 0 < y) :
    0 ≤ deriv (deriv (subbotinPotential β lam)) y := by
  rw [second_deriv_subbotinPotential_ne hβ lam hy.ne', abs_of_pos hy]
  have hβ1 : 0 ≤ β - 1 := by linarith
  positivity

private lemma subbotin_second_deriv_div_sq {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 < t) :
    deriv (deriv (subbotinPotential β lam)) t / (deriv (subbotinPotential β lam) t) ^ 2 =
      (β - 1) / (β * lam * t ^ β) := by
  have hβ_pos : 0 < β := by linarith
  rw [deriv_subbotinPotential hβ lam t, second_deriv_subbotinPotential_ne hβ lam ht.ne',
    Real.sign_of_pos ht, abs_of_pos ht, one_mul]
  have hpow : (t ^ (β - 1)) ^ 2 = t ^ (β - 2) * t ^ β := by
    rw [← Real.rpow_natCast (t ^ (β - 1)) 2, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    ring_nf
  have ht2 : t ^ (β - 2) ≠ 0 := (Real.rpow_pos_of_pos ht (β - 2)).ne'
  have htβ : t ^ β ≠ 0 := (Real.rpow_pos_of_pos ht β).ne'
  calc
    β * (β - 1) * lam * t ^ (β - 2) / (β * lam * t ^ (β - 1)) ^ 2
        = β * (β - 1) * lam * t ^ (β - 2) /
            (β ^ 2 * lam ^ 2 * (t ^ (β - 1)) ^ 2) := by ring
    _ = β * (β - 1) * lam * t ^ (β - 2) / (β ^ 2 * lam ^ 2 * (t ^ (β - 2) * t ^ β)) := by
          rw [hpow]
    _ = (β - 1) / (β * lam * t ^ β) := by
          field_simp [hβ_pos.ne', hlam.ne', ht2, htβ]

private lemma subbotin_deriv_mono_of_one_lt {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam) :
    Monotone (deriv (subbotinPotential β lam)) := by
  intro x y hxy
  rw [deriv_subbotinPotential hβ lam x, deriv_subbotinPotential hβ lam y]
  have hβ1 : 0 ≤ β - 1 := by linarith
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := hx.trans hxy
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp only [Real.sign_zero, zero_mul]
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp
      · rw [Real.sign_of_pos hy_pos]
        positivity
    · rw [Real.sign_of_pos hx_pos, Real.sign_of_pos (hx_pos.trans_le hxy)]
      gcongr
  · have hx_neg : x < 0 := not_le.mp hx
    rw [Real.sign_of_neg hx_neg, abs_of_neg hx_neg]
    by_cases hy : 0 ≤ y
    · have h1 : (-1 : ℝ) * β * lam * (-x) ^ (β - 1) ≤ 0 := by
        have hβ0 : 0 ≤ β := by linarith
        have hpos : 0 ≤ β * lam * (-x) ^ (β - 1) :=
          mul_nonneg (mul_nonneg hβ0 hlam.le)
            (Real.rpow_nonneg (neg_nonneg.mpr hx_neg.le) _)
        linarith
      have h2 : 0 ≤ Real.sign y * β * lam * |y| ^ (β - 1) := by
        rcases eq_or_lt_of_le hy with rfl | hy_pos
        · simp
        · rw [Real.sign_of_pos hy_pos, abs_of_pos hy_pos]
          positivity
      exact h1.trans h2
    · have hy_neg : y < 0 := not_le.mp hy
      rw [Real.sign_of_neg hy_neg, abs_of_neg hy_neg]
      have hle : (-y) ^ (β - 1) ≤ (-x) ^ (β - 1) :=
        Real.rpow_le_rpow (neg_pos.mpr hy_neg).le (neg_le_neg hxy) hβ1
      have hmul : β * lam * (-y) ^ (β - 1) ≤ β * lam * (-x) ^ (β - 1) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      linarith

private lemma subbotin_tendsto_pdf_atTop {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam) :
    Tendsto (symmetricPotentialPDF (subbotinPotential β lam)) atTop (𝓝 0) := by
  have hβ_pos : 0 < β := by linarith
  have hInt := integrable_exp_neg_subbotinPotential hβ_pos hlam
  let p0 := symmetricPotentialPDF (subbotinPotential β lam) 0
  have h0 : Tendsto (fun x : ℝ ↦ p0 * Real.exp (-lam * x)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp ((-lam) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    simpa only [neg_mul, mul_zero] using hexp.const_mul p0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · exact Eventually.of_forall fun x ↦ (symmetricPotentialPDF_pos hInt x).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hpow : x ≤ x ^ β := Real.self_le_rpow_of_one_le hx1 hβ.le
    rw [subbotin_symmetricPotentialPDF_eq hβ_pos hlam x, abs_of_pos hx_pos]
    have hp0_eq : p0 = β * lam ^ (1 / β) / (2 * Real.Gamma (1 / β)) := by
      dsimp only [p0]
      rw [subbotin_symmetricPotentialPDF_eq hβ_pos hlam 0]
      simp [Real.zero_rpow hβ_pos.ne']
    rw [← hp0_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (symmetricPotentialPDF_pos hInt 0).le

private lemma subbotin_pos_c1_even_int {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam) :
    0 < β ∧ ContDiff ℝ 1 (subbotinPotential β lam) ∧
      Function.Even (subbotinPotential β lam) ∧
      Integrable (fun x : ℝ ↦ Real.exp (-subbotinPotential β lam x)) volume := by
  have hβ_pos : 0 < β := by linarith
  exact ⟨hβ_pos, contDiff_one_subbotinPotential hβ lam, subbotinPotential_even β lam,
    integrable_exp_neg_subbotinPotential hβ_pos hlam⟩

private lemma subbotin_upperMills_le_inv_deriv {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam)
    {x : ℝ} (hx : 0 < x) :
    symmetricPotentialUpperMills (subbotinPotential β lam) x ≤
      (deriv (subbotinPotential β lam) x)⁻¹ := by
  let V := subbotinPotential β lam
  obtain ⟨hβ_pos, hC1, hEven, hInt⟩ := subbotin_pos_c1_even_int hβ hlam
  have hp_int := integrable_symmetricPotentialPDF hInt
  have hp_cont : Continuous (symmetricPotentialPDF V) :=
    (Real.continuous_exp.comp hC1.continuous.neg).const_mul (symmetricPotentialNorm V)⁻¹
  have hdV_cont : Continuous (deriv V) := hC1.continuous_deriv le_rfl
  have hdV_mono := subbotin_deriv_mono_of_one_lt hβ hlam
  have hdV_x_pos : 0 < deriv V x := deriv_subbotinPotential_pos_of_pos hβ hlam hx
  have hp_x_pos : 0 < symmetricPotentialPDF V x := symmetricPotentialPDF_pos hInt x
  have hbound : ∀ᶠ b : ℝ in atTop,
      deriv V x * ∫ t in x..b, symmetricPotentialPDF V t ≤ symmetricPotentialPDF V x := by
    filter_upwards [eventually_ge_atTop x] with b hxb
    have hint_p : IntervalIntegrable (symmetricPotentialPDF V) volume x b :=
      hp_int.intervalIntegrable
    have hint_dp : IntervalIntegrable (fun t ↦ deriv V t * symmetricPotentialPDF V t) volume x b :=
      (hdV_cont.mul hp_cont).intervalIntegrable x b
    have hftc : ∫ t in x..b, deriv V t * symmetricPotentialPDF V t =
        symmetricPotentialPDF V x - symmetricPotentialPDF V b := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hasDerivAt_symmetricPotentialPDF hC1 t).neg.congr_deriv (by ring)) hint_dp
      rw [Pi.neg_apply, Pi.neg_apply] at h
      linarith
    have hmono : ∫ t in x..b, deriv V x * symmetricPotentialPDF V t ≤
        ∫ t in x..b, deriv V t * symmetricPotentialPDF V t :=
      intervalIntegral.integral_mono_on hxb (hint_p.const_mul _) hint_dp fun t ht ↦
        mul_le_mul_of_nonneg_right (hdV_mono ht.1) (symmetricPotentialPDF_pos hInt t).le
    rw [intervalIntegral.integral_const_mul, hftc] at hmono
    linarith [(symmetricPotentialPDF_pos hInt b).le]
  have htend : Tendsto (fun b : ℝ ↦ deriv V x * ∫ t in x..b, symmetricPotentialPDF V t)
      atTop (𝓝 (deriv V x * (1 - symmetricPotentialCDF V x))) := by
    have hIoi : ∫ t in Set.Ioi x, symmetricPotentialPDF V t = 1 - symmetricPotentialCDF V x := by
      have hsp := integral_add_compl (s := Set.Iic x) measurableSet_Iic hp_int
      rw [compl_Iic, integral_symmetricPotentialPDF_eq_one hInt,
        ← symmetricPotentialCDF_apply] at hsp
      linarith
    rw [← hIoi]
    exact (intervalIntegral_tendsto_integral_Ioi x hp_int.integrableOn tendsto_id).const_mul _
  have hineq := le_of_tendsto htend hbound
  rw [symmetricPotentialUpperMills_eq hEven hInt x]
  calc
    (1 - symmetricPotentialCDF V x) / symmetricPotentialPDF V x
        = (deriv V x * (1 - symmetricPotentialCDF V x)) *
            (deriv V x * symmetricPotentialPDF V x)⁻¹ := by
          field_simp [hdV_x_pos.ne', hp_x_pos.ne']
    _ ≤ symmetricPotentialPDF V x * (deriv V x * symmetricPotentialPDF V x)⁻¹ :=
          mul_le_mul_of_nonneg_right hineq (by positivity)
    _ = (deriv V x)⁻¹ := by field_simp [hdV_x_pos.ne', hp_x_pos.ne']

private lemma subbotin_deriv_lowerMills_nonneg {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam)
    (x : ℝ) :
    0 ≤ deriv (symmetricPotentialLowerMills (subbotinPotential β lam)) x := by
  let V := subbotinPotential β lam
  obtain ⟨hβ_pos, hC1, hEven, hInt⟩ := subbotin_pos_c1_even_int hβ hlam
  rw [(hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).deriv]
  by_cases hx : 0 ≤ x
  · have hdV : 0 ≤ deriv V x := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · dsimp only [V]
        rw [deriv_subbotinPotential hβ lam 0]
        simp
      · exact (deriv_subbotinPotential_pos_of_pos hβ hlam hx_pos).le
    have hm : 0 ≤ symmetricPotentialLowerMills V x := by
      rw [symmetricPotentialLowerMills_apply]
      exact div_nonneg (symmetricPotentialCDF_pos hInt x).le (symmetricPotentialPDF_pos hInt x).le
    linarith [mul_nonneg hdV hm]
  · have hy_pos : 0 < -x := neg_pos.mpr (not_le.mp hx)
    have hupper := subbotin_upperMills_le_inv_deriv hβ hlam hy_pos
    have hdV_pos : 0 < deriv V (-x) := deriv_subbotinPotential_pos_of_pos hβ hlam hy_pos
    have hmul : deriv V (-x) * symmetricPotentialUpperMills V (-x) ≤ 1 := by
      calc
        deriv V (-x) * symmetricPotentialUpperMills V (-x)
            ≤ deriv V (-x) * (deriv V (-x))⁻¹ :=
          mul_le_mul_of_nonneg_left hupper hdV_pos.le
        _ = 1 := mul_inv_cancel₀ hdV_pos.ne'
    have hodd : deriv V x = -deriv V (-x) := by
      have h := (deriv_even_odd hC1 hEven).1 (-x)
      rwa [neg_neg] at h
    have hrm : symmetricPotentialLowerMills V x = symmetricPotentialUpperMills V (-x) := by
      rw [symmetricPotentialUpperMills_apply, neg_neg]
    rw [hodd, hrm]
    linarith

/-- Pointwise indicator Stein solution bound over `x : ℝ`:
`⨆ x, |f_z(x)| = H_{β, lam}(z)` for `1 < β` and `lam > 0` (including `1 < β < 2`). -/
theorem subbotin_below_two_iSup_indSol {β lam : ℝ} (hβ1 : 1 < β)
    (hlam : 0 < lam) (z : ℝ) :
    (⨆ x : ℝ, |symmetricPotentialIndSol (subbotinPotential β lam) z x|) =
      symmetricPotentialEnvelope (subbotinPotential β lam) z := by
  have hβ_pos : 0 < β := by linarith
  exact iSup_abs_symmetricPotentialIndSol_eq_envelope (contDiff_one_subbotinPotential hβ1 lam)
    (subbotinPotential_even β lam) (integrable_exp_neg_subbotinPotential hβ_pos hlam)
    (subbotin_deriv_lowerMills_nonneg hβ1 hlam) z

/-- Pointwise indicator Stein solution envelope over thresholds `z : ℝ`:
`⨆ z, |f_z(x)| = H_{β, lam}(x)` for `1 < β` and `lam > 0` (including `1 < β < 2`). -/
theorem subbotin_below_two_iSup_z_indSol {β lam : ℝ} (hβ1 : 1 < β)
    (hlam : 0 < lam) (x : ℝ) :
    (⨆ z : ℝ, |symmetricPotentialIndSol (subbotinPotential β lam) z x|) =
      symmetricPotentialEnvelope (subbotinPotential β lam) x := by
  let V := subbotinPotential β lam
  have hβ_pos : 0 < β := by linarith
  have hC1 := contDiff_one_subbotinPotential hβ1 lam
  have hInt := integrable_exp_neg_subbotinPotential hβ_pos hlam
  have hF_mono := (strictMono_symmetricPotentialCDF hC1 hInt).monotone
  have hp_pos : 0 < symmetricPotentialPDF V x := symmetricPotentialPDF_pos hInt x
  have hle : ∀ z : ℝ, |symmetricPotentialIndSol V z x| ≤ symmetricPotentialEnvelope V x := by
    intro z
    rw [symmetricPotentialIndSol_apply, symmetricPotentialEnvelope_apply]
    split_ifs with hxz
    · have hFx : 0 ≤ symmetricPotentialCDF V x := (symmetricPotentialCDF_pos hInt x).le
      have h1Fz : 0 ≤ 1 - symmetricPotentialCDF V z :=
        sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt z).le
      have hnonneg : 0 ≤ symmetricPotentialCDF V x * (1 - symmetricPotentialCDF V z) /
          symmetricPotentialPDF V x :=
        div_nonneg (mul_nonneg hFx h1Fz) hp_pos.le
      rw [abs_of_nonneg hnonneg]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hF_mono hxz) 1) hFx) hp_pos.le
    · have hxz_le : z ≤ x := (not_le.mp hxz).le
      have hFz : 0 ≤ symmetricPotentialCDF V z := (symmetricPotentialCDF_pos hInt z).le
      have h1Fx : 0 ≤ 1 - symmetricPotentialCDF V x :=
        sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt x).le
      have hnonneg : 0 ≤ symmetricPotentialCDF V z * (1 - symmetricPotentialCDF V x) /
          symmetricPotentialPDF V x :=
        div_nonneg (mul_nonneg hFz h1Fx) hp_pos.le
      rw [abs_of_nonneg hnonneg]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hF_mono hxz_le) h1Fx) hp_pos.le
  have hmem : |symmetricPotentialIndSol V x x| = symmetricPotentialEnvelope V x := by
    rw [symmetricPotentialIndSol_apply, symmetricPotentialEnvelope_apply]
    simp only [le_rfl, ↓reduceIte]
    exact abs_of_nonneg (div_nonneg (mul_nonneg
      (symmetricPotentialCDF_pos hInt x).le
      (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt x).le)) hp_pos.le)
  have hbdd : BddAbove (Set.range fun z : ℝ ↦ |symmetricPotentialIndSol V z x|) :=
    ⟨symmetricPotentialEnvelope V x, by rintro _ ⟨z, rfl⟩; exact hle z⟩
  refine le_antisymm (ciSup_le hle) ?_
  calc
    symmetricPotentialEnvelope V x = |symmetricPotentialIndSol V x x| := hmem.symm
    _ ≤ ⨆ z : ℝ, |symmetricPotentialIndSol V z x| := le_ciSup hbdd x

private lemma subbotin_inv_deriv_add_le_upperMills {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam)
    {x : ℝ} (hx : 0 < x) :
    deriv (subbotinPotential β lam) x /
        (deriv (subbotinPotential β lam) x ^ 2 + deriv (deriv (subbotinPotential β lam)) x) ≤
      symmetricPotentialUpperMills (subbotinPotential β lam) x := by
  let V := subbotinPotential β lam
  obtain ⟨hβ_pos, hC1, hEven, hInt⟩ := subbotin_pos_c1_even_int hβ hlam
  have hp_int := integrable_symmetricPotentialPDF hInt
  have hp_cont : Continuous (symmetricPotentialPDF V) :=
    (Real.continuous_exp.comp hC1.continuous.neg).const_mul (symmetricPotentialNorm V)⁻¹
  let k : ℝ → ℝ := fun t ↦ (β - 1) / (β * lam * t ^ β)
  have hk_anti : AntitoneOn k (Set.Ioi 0) := by
    intro s (hs : 0 < s) t (ht : 0 < t) hst
    dsimp only [k]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hst hβ_pos.le) (by positivity))
  have hk_eq : ∀ t : ℝ, 0 < t → deriv (deriv V) t / (deriv V t) ^ 2 = k t :=
    fun t ht ↦ subbotin_second_deriv_div_sq hβ hlam ht
  have hdV_x_pos : 0 < deriv V x := deriv_subbotinPotential_pos_of_pos hβ hlam hx
  have hp_x_pos : 0 < symmetricPotentialPDF V x := symmetricPotentialPDF_pos hInt x
  have hbound : ∀ᶠ b : ℝ in atTop,
      symmetricPotentialPDF V x / deriv V x ≤
        (1 + k x) * (∫ t in x..b, symmetricPotentialPDF V t) +
          symmetricPotentialPDF V b / deriv V b := by
    filter_upwards [eventually_ge_atTop x] with b hxb
    have hcont_k : ContinuousOn k (Set.Icc x b) := by
      refine continuousOn_const.div ?_ fun t ht ↦ ?_
      · exact continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr hβ_pos.le).continuousOn
      · have ht_pos : 0 < t := hx.trans_le ht.1
        positivity
    have hcont_g : ContinuousOn (fun t ↦ (1 + k t) * symmetricPotentialPDF V t) (Set.uIcc x b) := by
      rw [Set.uIcc_of_le hxb]
      exact (continuousOn_const.add hcont_k).mul hp_cont.continuousOn
    have hint_g : IntervalIntegrable
        (fun t ↦ (1 + k t) * symmetricPotentialPDF V t) volume x b :=
      hcont_g.intervalIntegrable
    have hderiv_ibp : ∀ t ∈ Set.uIcc x b,
        HasDerivAt (fun s ↦ -symmetricPotentialPDF V s / deriv V s)
          ((1 + k t) * symmetricPotentialPDF V t) t := by
      intro t ht
      rw [Set.uIcc_of_le hxb] at ht
      have ht_pos : 0 < t := hx.trans_le ht.1
      have hdV_t_pos : 0 < deriv V t := deriv_subbotinPotential_pos_of_pos hβ hlam ht_pos
      have hdp := hasDerivAt_symmetricPotentialPDF hC1 t
      have hdV := hasDerivAt_deriv_subbotinPotential_ne hβ lam ht_pos.ne'
      refine ((hdp.div hdV hdV_t_pos.ne').neg.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ neg_div _ _)).congr_deriv ?_
      have hdV_t_ne : deriv (subbotinPotential β lam) t ≠ 0 := hdV_t_pos.ne'
      dsimp only [V]
      rw [← hk_eq t ht_pos, hdV.deriv, abs_of_pos ht_pos]
      field_simp [hdV_t_ne]
      ring
    have hftc : ∫ t in x..b, (1 + k t) * symmetricPotentialPDF V t =
        symmetricPotentialPDF V x / deriv V x - symmetricPotentialPDF V b / deriv V b := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ibp hint_g
      rw [neg_div, neg_div] at h
      linarith
    have hmono : ∫ t in x..b, (1 + k t) * symmetricPotentialPDF V t ≤
        ∫ t in x..b, (1 + k x) * symmetricPotentialPDF V t :=
      intervalIntegral.integral_mono_on hxb hint_g (hp_int.intervalIntegrable.const_mul _)
        fun t ht ↦ mul_le_mul_of_nonneg_right
          (add_le_add_right (hk_anti hx (hx.trans_le ht.1) ht.1) 1)
          (symmetricPotentialPDF_pos hInt t).le
    rw [hftc, intervalIntegral.integral_const_mul] at hmono
    exact sub_le_iff_le_add.mp hmono
  have htend_int : Tendsto (fun b : ℝ ↦ (1 + k x) * ∫ t in x..b, symmetricPotentialPDF V t)
      atTop (𝓝 ((1 + k x) * (1 - symmetricPotentialCDF V x))) := by
    have hIoi : ∫ t in Set.Ioi x, symmetricPotentialPDF V t = 1 - symmetricPotentialCDF V x := by
      have hsp := integral_add_compl (s := Set.Iic x) measurableSet_Iic hp_int
      rw [compl_Iic, integral_symmetricPotentialPDF_eq_one hInt,
        ← symmetricPotentialCDF_apply] at hsp
      linarith
    rw [← hIoi]
    exact (intervalIntegral_tendsto_integral_Ioi x hp_int.integrableOn tendsto_id).const_mul _
  have htend_tail : Tendsto (fun b : ℝ ↦ symmetricPotentialPDF V b / deriv V b) atTop (𝓝 0) := by
    have hdV_mono := subbotin_deriv_mono_of_one_lt hβ hlam
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_div] using
        (subbotin_tendsto_pdf_atTop hβ hlam).div_const (deriv V x)) ?_ ?_
    · filter_upwards [eventually_ge_atTop x] with b hxb
      exact div_nonneg (symmetricPotentialPDF_pos hInt b).le (hdV_x_pos.le.trans (hdV_mono hxb))
    · filter_upwards [eventually_ge_atTop x] with b hxb
      exact div_le_div_of_nonneg_left (symmetricPotentialPDF_pos hInt b).le hdV_x_pos
        (hdV_mono hxb)
  have hineq : symmetricPotentialPDF V x / deriv V x ≤
      (1 + k x) * (1 - symmetricPotentialCDF V x) := by
    have htend := htend_int.add htend_tail
    rw [add_zero] at htend
    exact ge_of_tendsto htend hbound
  have hddV_x_pos : 0 < deriv (deriv V) x := by
    dsimp only [V]
    rw [second_deriv_subbotinPotential_ne hβ lam hx.ne', abs_of_pos hx]
    have hβ1 : 0 < β - 1 := by linarith
    positivity
  have hdenom_pos : 0 < deriv V x ^ 2 + deriv (deriv V) x := by positivity
  dsimp only [V] at hdV_x_pos hp_x_pos hddV_x_pos hdenom_pos hineq ⊢
  calc
    deriv (subbotinPotential β lam) x /
        (deriv (subbotinPotential β lam) x ^ 2 + deriv (deriv (subbotinPotential β lam)) x)
        = (symmetricPotentialPDF (subbotinPotential β lam) x /
            deriv (subbotinPotential β lam) x) *
            (deriv (subbotinPotential β lam) x ^ 2 /
              (symmetricPotentialPDF (subbotinPotential β lam) x *
                (deriv (subbotinPotential β lam) x ^ 2 +
                  deriv (deriv (subbotinPotential β lam)) x))) := by
          field_simp [hdV_x_pos.ne', hp_x_pos.ne', hdenom_pos.ne']
    _ ≤ ((1 + k x) * (1 - symmetricPotentialCDF (subbotinPotential β lam) x)) *
            (deriv (subbotinPotential β lam) x ^ 2 /
              (symmetricPotentialPDF (subbotinPotential β lam) x *
                (deriv (subbotinPotential β lam) x ^ 2 +
                  deriv (deriv (subbotinPotential β lam)) x))) :=
          mul_le_mul_of_nonneg_right hineq (by positivity)
    _ = symmetricPotentialUpperMills (subbotinPotential β lam) x := by
          have hk_x : deriv (deriv (subbotinPotential β lam)) x /
              deriv (subbotinPotential β lam) x ^ 2 = k x := hk_eq x hx
          rw [symmetricPotentialUpperMills_eq hEven hInt x, ← hk_x]
          field_simp [hdV_x_pos.ne', hp_x_pos.ne', hdenom_pos.ne']

private lemma subbotin_tendsto_deriv_mul_upperMills {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam) :
    Tendsto (fun x : ℝ ↦
      deriv (subbotinPotential β lam) x *
        symmetricPotentialUpperMills (subbotinPotential β lam) x) atTop (𝓝 1) := by
  let V := subbotinPotential β lam
  have hβ_pos : 0 < β := by linarith
  let k : ℝ → ℝ := fun t ↦ (β - 1) / (β * lam * t ^ β)
  have hk_zero : Tendsto k atTop (𝓝 0) := by
    have htop : Tendsto (fun t : ℝ ↦ β * lam * t ^ β) atTop atTop :=
      (tendsto_rpow_atTop hβ_pos).const_mul_atTop (by positivity)
    exact tendsto_const_nhds.div_atTop htop
  have hlow : Tendsto (fun x : ℝ ↦ (1 + k x)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, inv_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hk_zero).inv₀ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hdV_pos : 0 < deriv V x := deriv_subbotinPotential_pos_of_pos hβ hlam hx
    have hk_eq : deriv (deriv V) x / (deriv V x) ^ 2 = k x :=
      subbotin_second_deriv_div_sq hβ hlam hx
    have heq : (1 + k x)⁻¹ = deriv V x / (deriv V x ^ 2 + deriv (deriv V) x) * deriv V x := by
      rw [← hk_eq]
      field_simp [hdV_pos.ne']
    rw [heq, mul_comm (deriv V x) (symmetricPotentialUpperMills V x)]
    exact mul_le_mul_of_nonneg_right (subbotin_inv_deriv_add_le_upperMills hβ hlam hx) hdV_pos.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hdV_pos : 0 < deriv V x := deriv_subbotinPotential_pos_of_pos hβ hlam hx
    calc
      deriv V x * symmetricPotentialUpperMills V x
          ≤ deriv V x * (deriv V x)⁻¹ :=
        mul_le_mul_of_nonneg_left (subbotin_upperMills_le_inv_deriv hβ hlam hx) hdV_pos.le
      _ = 1 := mul_inv_cancel₀ hdV_pos.ne'

private lemma subbotin_monotone_deriv_lowerMills {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam) :
    Monotone (deriv (symmetricPotentialLowerMills (subbotinPotential β lam))) := by
  let V := subbotinPotential β lam
  let m := symmetricPotentialLowerMills V
  have hβ_pos : 0 < β := by linarith
  have hC1 := contDiff_one_subbotinPotential hβ lam
  have hEven := subbotinPotential_even β lam
  have hInt := integrable_exp_neg_subbotinPotential hβ_pos hlam
  have hp_cont : Continuous (symmetricPotentialPDF V) :=
    (Real.continuous_exp.comp hC1.continuous.neg).const_mul (symmetricPotentialNorm V)⁻¹
  have hm_cont : Continuous m :=
    (continuous_symmetricPotentialCDF hInt).div hp_cont fun x ↦
      (symmetricPotentialPDF_pos hInt x).ne'
  have hm'_eq : deriv m = fun x : ℝ ↦ 1 + deriv V x * m x :=
    funext fun x ↦ (hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).deriv
  have hm'_cont : Continuous (deriv m) := by
    rw [hm'_eq]
    exact continuous_const.add ((hC1.continuous_deriv le_rfl).mul hm_cont)
  have hm'_diff_ne : ∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ (deriv m) x := fun x hx ↦
    (hasDerivAt_deriv_symmetricPotentialLowerMills_of_contDiffOn hC1 hInt isOpen_compl_singleton
      (contDiffOn_subbotinPotential_compl_zero β lam 2) hx).differentiableAt
  have hm''_nonneg_ne : ∀ x : ℝ, x ≠ 0 → 0 ≤ deriv (deriv m) x := by
    intro x hx
    rw [(hasDerivAt_deriv_symmetricPotentialLowerMills_of_contDiffOn hC1 hInt
      isOpen_compl_singleton (contDiffOn_subbotinPotential_compl_zero β lam 2) hx).deriv]
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have hy_pos : 0 < -x := neg_pos.mpr hx_neg
      have hlow := subbotin_inv_deriv_add_le_upperMills hβ hlam hy_pos
      have hdV_pos : 0 < deriv V (-x) := deriv_subbotinPotential_pos_of_pos hβ hlam hy_pos
      have hddV_nonneg : 0 ≤ deriv (deriv V) (-x) :=
        second_deriv_subbotinPotential_nonneg_of_pos hβ hlam hy_pos
      have hdenom_pos : 0 < deriv V (-x) ^ 2 + deriv (deriv V) (-x) := by positivity
      have hineq : deriv V (-x) ≤
          (deriv (deriv V) (-x) + deriv V (-x) ^ 2) * symmetricPotentialUpperMills V (-x) := by
        have h := mul_le_mul_of_nonneg_left hlow hdenom_pos.le
        rw [mul_div_cancel₀ _ hdenom_pos.ne'] at h
        linarith
      have heven : deriv (deriv V) x = deriv (deriv V) (-x) := by
        dsimp only [V]
        rw [second_deriv_subbotinPotential_ne hβ lam hx,
          second_deriv_subbotinPotential_ne hβ lam hy_pos.ne', abs_neg]
      have hodd : deriv V x = -deriv V (-x) := by
        have h := (deriv_even_odd hC1 hEven).1 (-x)
        rwa [neg_neg] at h
      have hrm : m x = symmetricPotentialUpperMills V (-x) := by
        dsimp only [m]
        rw [symmetricPotentialUpperMills_apply, neg_neg]
      dsimp only [V, m] at hddV_nonneg hineq hrm ⊢
      rw [heven, hodd, hrm]
      linarith
    · have hdV_pos : 0 < deriv V x := deriv_subbotinPotential_pos_of_pos hβ hlam hx_pos
      have hddV_nonneg : 0 ≤ deriv (deriv V) x :=
        second_deriv_subbotinPotential_nonneg_of_pos hβ hlam hx_pos
      have hm_nonneg : 0 ≤ m x :=
        div_nonneg (symmetricPotentialCDF_pos hInt x).le (symmetricPotentialPDF_pos hInt x).le
      have h1 : 0 ≤ (deriv (deriv V) x + deriv V x ^ 2) * m x :=
        mul_nonneg (add_nonneg hddV_nonneg (sq_nonneg _)) hm_nonneg
      dsimp only [V, m] at hdV_pos h1 ⊢
      linarith
  have hmono_pos : MonotoneOn (deriv m) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hm'_cont.continuousOn ?_ ?_
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      exact (hm'_diff_ne x hx.ne').differentiableWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      exact hm''_nonneg_ne x hx.ne'
  have hmono_neg : MonotoneOn (deriv m) (Set.Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hm'_cont.continuousOn ?_ ?_
    · intro x hx
      rw [interior_Iic, mem_Iio] at hx
      exact (hm'_diff_ne x hx.ne).differentiableWithinAt
    · intro x hx
      rw [interior_Iic, mem_Iio] at hx
      exact hm''_nonneg_ne x hx.ne
  intro x y hxy
  rcases le_total x 0 with hx0 | hx0
  · rcases le_total y 0 with hy0 | hy0
    · exact hmono_neg hx0 hy0 hxy
    · exact (hmono_neg hx0 le_rfl hx0).trans (hmono_pos le_rfl hy0 hy0)
  · exact hmono_pos hx0 (hx0.trans hxy) hxy

/-- Sharp unit first-order Stein factors for `subbotinPotential β lam` for `1 < β` and
`lam > 0` (including the sub-Gaussian regime `1 < β < 2`). -/
theorem subbotin_below_two_firstOrder_sharp {β lam : ℝ} (hβ1 : 1 < β)
    (hlam : 0 < lam) :
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol
        (subbotinPotential β lam) z) x|) '' {z}ᶜ))) = 1 ∧
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦
        |deriv (subbotinPotential β lam) x *
          symmetricPotentialIndSol (subbotinPotential β lam) z x|)))) = 1 := by
  have hβ_pos : 0 < β := by linarith
  have hsharp := firstOrder_sharp_of_monotone_deriv_lowerMills
    (contDiff_one_subbotinPotential hβ1 lam) (subbotinPotential_even β lam)
    (integrable_exp_neg_subbotinPotential hβ_pos hlam)
    (subbotin_deriv_lowerMills_nonneg hβ1 hlam)
    (subbotin_monotone_deriv_lowerMills hβ1 hlam)
    (subbotin_tendsto_deriv_mul_upperMills hβ1 hlam)
  exact ⟨hsharp.2.2.2.1, hsharp.2.2.2.2⟩

end SubGaussianFirstOrder

end Papers.arxiv_2609_25380
