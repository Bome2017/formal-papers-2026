module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Fast Convergence for
   Weighted Least Squares Estimates", arXiv:2605.00198, https://arxiv.org/abs/2605.00198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00198.WeightsAndScales
public import Papers.arxiv_2605_00198.RatesAndErrata
public import PaperLib.Analysis.Asymptotics.RegularVariation

import Papers.arxiv_2605_00198.RegularVariationAux
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 5 Density Witnesses and Convergence Rate Realizability (`arXiv:2605.00198`)

Formalizes the public intended-domain density witnesses and Section 5 rate realizability theorems
from `sts-review.tex` under standard Lean axioms:
- `exists_cdfW_asymp_rpow_mul_log_log`, `exists_cdfW_asymp_rpow_mul_log`: smooth positive
  weight densities `gW` satisfying `IsBasicAssumption` and `IsIidSample` with prescribed asymptotic
  behavior `cdfW gW u ~ c u^β |log u|^γ (log |log u|)^δ` as `u → 0⁺`.
- `exists_rate_rpow_mul_log`: realizability of convergence rates `t^a (log t)^b` for all
  `a > 1 / 2` and `b : ℝ` (`sts-review.tex:473`).
- `exists_rate_sqrt_mul_log`: realizability of convergence rates `t^(1/2) (log t)^b` for all
  `b > 0` (`sts-review.tex:508`).
- `exists_rate_iterated_log`: realizability of iterated-logarithmic convergence rates
  `t^a (log t)^b (log (log t))^c` whenever `a > 1/2`, or `a = 1/2` with `b > 0` or `b = 0 < c`
  (`sts-review.tex:511`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2605_00198

/-- Intended-domain witness: for every `β > 0`, `γ δ : ℝ`, `c > 0`, and `μ : ℝ`, there exists
an i.i.d. variance-mixture model with `Z 0 ~ N(0, 1)`, smooth positive density `gW` on `(0, ∞)`,
and `cdfW gW u ~ c * u^β * |log u|^γ * (log |log u|)^δ` as `u → 0⁺`. -/
theorem exists_cdfW_asymp_rpow_mul_log_log (β γ δ c μ : ℝ) (hβ : 0 < β) (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      cdfW gW ~[𝓝[>] 0]
        (fun u ↦ c * u ^ β * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ) := by
  let M : ℝ := max (Real.exp 1) (4 * (|γ| + |δ| + 1) / β)
  let A : ℝ := Real.exp M
  have hM_exp : Real.exp 1 ≤ M := le_max_left _ _
  have hM_bd : 4 * (|γ| + |δ| + 1) / β ≤ M := le_max_right _ _
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hM_gt1 : 1 < M := hexp1.trans_le hM_exp
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have hA_pos : 0 < A := Real.exp_pos M
  let L : ℝ → ℝ := fun u ↦ Real.log (A + u⁻¹)
  let LL : ℝ → ℝ := fun u ↦ Real.log (L u)
  let Q : ℝ → ℝ := fun u ↦ u * (A + u⁻¹)
  let H₀ : ℝ → ℝ := fun u ↦ c * u ^ β * (L u) ^ γ * (LL u) ^ δ
  let H₀' : ℝ → ℝ := fun u ↦
    c * u ^ (β - 1) * (L u) ^ γ * (LL u) ^ δ *
      (β - γ / (Q u * L u) - δ / (Q u * L u * LL u))
  let G : ℝ → ℝ := fun u ↦ H₀ u / (1 + H₀ u)
  let gW : ℝ → ℝ := fun u ↦ if 0 < u then H₀' u / (1 + H₀ u) ^ 2 else 0
  have hAu : ∀ {u}, 0 < u → A < A + u⁻¹ := fun hu ↦ lt_add_of_pos_right _ (inv_pos.mpr hu)
  have hL_gt_M : ∀ {u}, 0 < u → M < L u := fun hu ↦
    (Real.log_exp M) ▸ Real.log_lt_log hA_pos (hAu hu)
  have hL_gt1 : ∀ {u}, 0 < u → 1 < L u := fun hu ↦ hM_gt1.trans (hL_gt_M hu)
  have hL_pos : ∀ {u}, 0 < u → 0 < L u := fun hu ↦ zero_lt_one.trans (hL_gt1 hu)
  have hLL_gt1 : ∀ {u}, 0 < u → 1 < LL u := fun hu ↦
    (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) (hM_exp.trans_lt (hL_gt_M hu))
  have hLL_pos : ∀ {u}, 0 < u → 0 < LL u := fun hu ↦ zero_lt_one.trans (hLL_gt1 hu)
  have hQ_eq : ∀ {u}, 0 < u → Q u = u * A + 1 := fun {u} hu ↦ by
    dsimp only [Q]; rw [mul_add, mul_inv_cancel₀ hu.ne']
  have hQ_gt1 : ∀ {u}, 0 < u → 1 < Q u := fun {u} hu ↦ by
    rw [hQ_eq hu]; linarith [mul_pos hu hA_pos]
  have hQL_gt_M : ∀ {u}, 0 < u → M < Q u * L u := fun {u} hu ↦ by
    nlinarith [hQ_gt1 hu, hL_gt_M hu]
  have hQLL_gt_M : ∀ {u}, 0 < u → M < Q u * L u * LL u := fun {u} hu ↦ by
    nlinarith [hQL_gt_M hu, hLL_gt1 hu]
  have hfac_ge : ∀ {u}, 0 < u → β / 2 ≤ β - γ / (Q u * L u) - δ / (Q u * L u * LL u) := by
    intro u hu
    have h4M : 4 * (|γ| + |δ| + 1) ≤ β * M := by
      linarith [(div_le_iff₀ hβ).mp hM_bd]
    have hQLp : 0 < Q u * L u := hM_pos.trans (hQL_gt_M hu)
    have hQLLp : 0 < Q u * L u * LL u := hM_pos.trans (hQLL_gt_M hu)
    have hbd1 : |γ / (Q u * L u)| ≤ β / 4 := by
      rw [abs_div, abs_of_pos hQLp]
      exact (div_le_iff₀ hQLp).mpr (by nlinarith [hQL_gt_M hu, abs_nonneg γ, abs_nonneg δ])
    have hbd2 : |δ / (Q u * L u * LL u)| ≤ β / 4 := by
      rw [abs_div, abs_of_pos hQLLp]
      exact (div_le_iff₀ hQLLp).mpr (by nlinarith [hQLL_gt_M hu, abs_nonneg γ, abs_nonneg δ])
    linarith [(abs_le.mp hbd1).2, (abs_le.mp hbd2).2]
  have hH₀_pos : ∀ {u}, 0 < u → 0 < H₀ u := fun hu ↦
    mul_pos (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hu β))
      (Real.rpow_pos_of_pos (hL_pos hu) γ)) (Real.rpow_pos_of_pos (hLL_pos hu) δ)
  have hH₀'_pos : ∀ {u}, 0 < u → 0 < H₀' u := fun hu ↦
    mul_pos (mul_pos (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hu (β - 1)))
      (Real.rpow_pos_of_pos (hL_pos hu) γ)) (Real.rpow_pos_of_pos (hLL_pos hu) δ))
      (lt_of_lt_of_le (half_pos hβ) (hfac_ge hu))
  have hL_deriv : ∀ {u}, 0 < u → HasDerivAt L (-(u * Q u)⁻¹) u := fun {u} hu ↦ by
    have h_au : 0 < A + u⁻¹ := hA_pos.trans (hAu hu)
    refine (((hasDerivAt_inv hu.ne').const_add A).log h_au.ne').congr_deriv ?_
    dsimp only [Q]
    field_simp [hu.ne', h_au.ne']
  have hLL_deriv : ∀ {u}, 0 < u → HasDerivAt LL (-(u * Q u * L u)⁻¹) u := fun {u} hu ↦ by
    refine ((hL_deriv hu).log (hL_pos hu).ne').congr_deriv ?_
    field_simp [hu.ne', (zero_lt_one.trans (hQ_gt1 hu)).ne', (hL_pos hu).ne']
  have hH₀_deriv : ∀ u > 0, HasDerivAt H₀ (H₀' u) u := fun u hu ↦ by
    have h1 := ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hu.ne')).comp u
      (hasDerivAt_id u)).const_mul c
    have h2 := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl (hL_pos hu).ne')).comp u
      (hL_deriv hu)
    have h3 := (Real.hasDerivAt_rpow_const (p := δ) (Or.inl (hLL_pos hu).ne')).comp u
      (hLL_deriv hu)
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    dsimp only [H₀', Function.comp_apply, Pi.mul_apply, id_eq]
    rw [Real.rpow_sub_one hu.ne', Real.rpow_sub_one (hL_pos hu).ne',
      Real.rpow_sub_one (hLL_pos hu).ne']
    field_simp [hu.ne', (hL_pos hu).ne', (hLL_pos hu).ne', (zero_lt_one.trans (hQ_gt1 hu)).ne']
    ring
  have hG_deriv : ∀ u > 0, HasDerivAt G (gW u) u := fun u hu ↦ by
    refine ((hH₀_deriv u hu).div ((hH₀_deriv u hu).const_add 1)
      (by linarith [hH₀_pos hu])).congr_deriv ?_
    simp only [gW, hu, ↓reduceIte]; ring
  have hgW_pos : ∀ w > 0, 0 < gW w := fun w hw ↦ by
    simp only [gW, hw, ↓reduceIte]
    exact div_pos (hH₀'_pos hw) (sq_pos_of_pos (by linarith [hH₀_pos hw]))
  have hgW_cont : ContinuousOn gW (Ioi 0) := by
    have h_u0 : ∀ u ∈ Ioi (0 : ℝ), u ≠ 0 := fun _ hu ↦ (mem_Ioi.mp hu).ne'
    have h_au : ContinuousOn (fun u : ℝ ↦ A + u⁻¹) (Ioi 0) :=
      continuousOn_const.add
        ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) (Ioi 0)).inv₀ h_u0)
    have h_L : ContinuousOn L (Ioi 0) :=
      Real.continuousOn_log.comp h_au fun u hu ↦ (hA_pos.trans (hAu (mem_Ioi.mp hu))).ne'
    have h_LL : ContinuousOn LL (Ioi 0) :=
      Real.continuousOn_log.comp h_L fun u hu ↦ (hL_pos (mem_Ioi.mp hu)).ne'
    have h_Q : ContinuousOn Q (Ioi 0) :=
      (continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) (Ioi 0)).mul h_au
    have h_H₀ : ContinuousOn H₀ (Ioi 0) :=
      ((continuousOn_const.mul
        ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) (Ioi 0)).rpow_const
          fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul
        (h_L.rpow_const fun u hu ↦ Or.inl (hL_pos (mem_Ioi.mp hu)).ne')).mul
        (h_LL.rpow_const fun u hu ↦ Or.inl (hLL_pos (mem_Ioi.mp hu)).ne')
    have h_H₀' : ContinuousOn H₀' (Ioi 0) :=
      ((((continuousOn_const.mul
        ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) (Ioi 0)).rpow_const
          fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul
        (h_L.rpow_const fun u hu ↦ Or.inl (hL_pos (mem_Ioi.mp hu)).ne')).mul
        (h_LL.rpow_const fun u hu ↦ Or.inl (hLL_pos (mem_Ioi.mp hu)).ne')).mul
        ((continuousOn_const.sub (continuousOn_const.div (h_Q.mul h_L) fun u hu ↦
          (mul_pos (zero_lt_one.trans (hQ_gt1 (mem_Ioi.mp hu)))
            (hL_pos (mem_Ioi.mp hu))).ne')).sub
          (continuousOn_const.div ((h_Q.mul h_L).mul h_LL) fun u hu ↦
            (mul_pos (mul_pos (zero_lt_one.trans (hQ_gt1 (mem_Ioi.mp hu)))
              (hL_pos (mem_Ioi.mp hu))) (hLL_pos (mem_Ioi.mp hu))).ne')))
    refine ContinuousOn.congr
      (h_H₀'.div (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0)).add
        h_H₀).pow 2) fun u hu ↦ by
        dsimp only [Pi.pow_apply, Pi.add_apply]
        exact pow_ne_zero 2 (by linarith [hH₀_pos (mem_Ioi.mp hu)])) ?_
    intro u hu
    simp only [gW, mem_Ioi.mp hu, ↓reduceIte, Pi.div_apply, Pi.pow_apply, Pi.add_apply]
  have hH₀_zero : Tendsto H₀ (𝓝[>] 0) (𝓝 0) := by
    let C₁ : ℝ := |Real.log (A + 1)| + 1
    have hC₁_ge1 : 1 ≤ C₁ := by linarith [abs_nonneg (Real.log (A + 1))]
    have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
    have hlim := ((isLittleO_log_rpow_nhdsGT_zero_neg hβ (|γ| + |δ|)).const_mul
      (c * C₁ ^ |γ| * C₁ ^ |δ|))
    rw [mul_zero] at hlim
    refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ (hH₀_pos hu).le)
      ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with u hu
    have hu1 : u < 1 := hu.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    have hlu_lt : Real.log u < -1 := by simpa using Real.log_lt_log hu.1 hu.2
    have habs_ge1 : 1 ≤ |Real.log u| := by rw [abs_of_neg (by linarith)]; linarith
    have habs_pos : 0 < |Real.log u| := zero_lt_one.trans_le habs_ge1
    have hA_le : A + u⁻¹ ≤ (A + 1) * u⁻¹ := by
      have h1u : 1 ≤ u⁻¹ := (one_le_inv₀ hu.1).mpr hu1.le
      nlinarith [hA_pos]
    have hLu_le : L u ≤ C₁ * |Real.log u| := by
      have hlog_mul : L u ≤ Real.log ((A + 1) * u⁻¹) :=
        Real.log_le_log (hA_pos.trans (hAu hu.1)) hA_le
      rw [Real.log_mul (by linarith : A + 1 ≠ 0) (inv_pos.mpr hu.1).ne', Real.log_inv,
        ← abs_of_neg (Real.log_neg hu.1 hu1)] at hlog_mul
      have h1 : Real.log (A + 1) ≤ |Real.log (A + 1)| * |Real.log u| :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) habs_ge1)
      dsimp only [C₁]; linarith
    have hLLu_le : LL u ≤ C₁ * |Real.log u| :=
      (Real.log_le_self (hL_pos hu.1).le).trans hLu_le
    have hL_pow : (L u) ^ γ ≤ C₁ ^ |γ| * |Real.log u| ^ |γ| :=
      (Real.rpow_le_rpow_of_exponent_le (hL_gt1 hu.1).le (le_abs_self γ)).trans
        ((Real.rpow_le_rpow (hL_pos hu.1).le hLu_le (abs_nonneg γ)).trans_eq
          (Real.mul_rpow hC₁_pos.le habs_pos.le))
    have hLL_pow : (LL u) ^ δ ≤ C₁ ^ |δ| * |Real.log u| ^ |δ| :=
      (Real.rpow_le_rpow_of_exponent_le (hLL_gt1 hu.1).le (le_abs_self δ)).trans
        ((Real.rpow_le_rpow (hLL_pos hu.1).le hLLu_le (abs_nonneg δ)).trans_eq
          (Real.mul_rpow hC₁_pos.le habs_pos.le))
    dsimp only [H₀]
    rw [Real.rpow_add habs_pos]
    calc c * u ^ β * (L u) ^ γ * (LL u) ^ δ
        ≤ c * u ^ β * (C₁ ^ |γ| * |Real.log u| ^ |γ|) * (C₁ ^ |δ| * |Real.log u| ^ |δ|) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hL_pow
            (mul_nonneg hc.le (Real.rpow_nonneg hu.1.le _))) hLL_pow
            (Real.rpow_nonneg (hLL_pos hu.1).le _)
            (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hu.1.le _))
              (mul_nonneg (Real.rpow_nonneg hC₁_pos.le _) (Real.rpow_nonneg habs_pos.le _)))
      _ = c * C₁ ^ |γ| * C₁ ^ |δ| * (u ^ β * (|Real.log u| ^ |γ| * |Real.log u| ^ |δ|)) := by
          ring
  have hG_zero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h0 := hH₀_zero.div (tendsto_const_nhds.add hH₀_zero) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, zero_div] at h0
    exact h0
  have hH₀_top : Tendsto H₀ atTop atTop := by
    let l₁ : ℝ := Real.log (A + 1)
    let l₂ : ℝ := Real.log l₁
    have hl₁_gt : M < l₁ := (Real.log_exp M) ▸ Real.log_lt_log hA_pos (by linarith)
    have hl₁_pos : 0 < l₁ := hM_pos.trans hl₁_gt
    have hl₂_gt1 : 1 < l₂ := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1)
      (hM_exp.trans_lt hl₁_gt)
    let c_L : ℝ := min (M ^ γ) (l₁ ^ γ)
    let c_LL : ℝ := min ((1 : ℝ) ^ δ) (l₂ ^ δ)
    have hc_L : 0 < c_L := lt_min (Real.rpow_pos_of_pos hM_pos _) (Real.rpow_pos_of_pos hl₁_pos _)
    have hc_LL : 0 < c_LL :=
      lt_min (by simp : (0 : ℝ) < (1 : ℝ) ^ δ) (Real.rpow_pos_of_pos (zero_lt_one.trans hl₂_gt1) _)
    have hlow : ∀ᶠ u in atTop, (c * c_L * c_LL) * u ^ β ≤ H₀ u := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := zero_lt_one.trans_le hu
      have hLu_le : L u ≤ l₁ := Real.log_le_log (hA_pos.trans (hAu hu_pos))
        (by linarith [inv_le_one_of_one_le₀ hu])
      have hLLu_le : LL u ≤ l₂ := Real.log_le_log (hL_pos hu_pos) hLu_le
      have hL_ge : c_L ≤ (L u) ^ γ := by
        rcases le_or_gt 0 γ with hγ_nn | hγ_neg
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hM_pos.le (hL_gt_M hu_pos).le hγ_nn)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (hL_pos hu_pos) hLu_le hγ_neg.le)
      have hLL_ge : c_LL ≤ (LL u) ^ δ := by
        rcases le_or_gt 0 δ with hδ_nn | hδ_neg
        · exact (min_le_left _ _).trans
            (Real.rpow_le_rpow zero_le_one (hLL_gt1 hu_pos).le hδ_nn)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (hLL_pos hu_pos) hLLu_le hδ_neg.le)
      dsimp only [H₀]
      calc (c * c_L * c_LL) * u ^ β = c * u ^ β * c_L * c_LL := by ring
        _ ≤ c * u ^ β * (L u) ^ γ * (LL u) ^ δ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_ge
              (mul_nonneg hc.le (Real.rpow_nonneg hu_pos.le _))) hLL_ge hc_LL.le
              (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hu_pos.le _))
                (Real.rpow_nonneg (hL_pos hu_pos).le _))
    exact tendsto_atTop_mono' atTop hlow
      ((tendsto_rpow_atTop hβ).const_mul_atTop (mul_pos (mul_pos hc hc_L) hc_LL))
  have hG_one : Tendsto G atTop (𝓝 1) := by
    have hinv : Tendsto (fun u ↦ (1 + (H₀ u)⁻¹)⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hH₀_top)).inv₀ (by norm_num)
    rw [add_zero, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hHp := hH₀_pos hu
    dsimp only [G]
    field_simp [hHp.ne', (by linarith : 1 + H₀ u ≠ 0)]
    ring
  obtain ⟨_, _, hlint_Ioi, hcdf⟩ :=
    hasDerivAt_cdfW_witness hG_deriv hgW_cont hgW_pos hG_zero hG_one
  obtain ⟨Ω, hΩ, P, hP_prob, X, W, Z, gZ, hZ0_gauss, hbasic, hiid⟩ :=
    exists_iid_witness_of_density gW μ hgW_cont hgW_pos hlint_Ioi
  have hG_eq_H₀ : cdfW gW ~[𝓝[>] 0] H₀ := by
    have h1 : Tendsto (fun u ↦ (1 + H₀ u)⁻¹) (𝓝[>] 0) (𝓝 (1 + 0)⁻¹) :=
      (tendsto_const_nhds.add hH₀_zero).inv₀ (by norm_num)
    rw [add_zero, inv_one] at h1
    have hG_H₀ : G ~[𝓝[>] 0] H₀ := by
      refine Asymptotics.isEquivalent_of_tendsto_one (h1.congr' ?_)
      filter_upwards [eventually_mem_nhdsWithin] with u (hu : 0 < u)
      dsimp only [Pi.div_apply, G]
      rw [div_div, div_mul_cancel_right₀ (hH₀_pos hu).ne']
    exact hG_H₀.congr_left
      (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ (hcdf u hu).symm)
  have hL_eq : L ~[𝓝[>] 0] (fun u ↦ |Real.log u|) := by
    have hlogA : Tendsto (fun u : ℝ ↦ Real.log (A * u + 1)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ Real.log (A * u + 1)) (𝓝 0) (𝓝 (Real.log (A * 0 + 1))) :=
        (Real.continuousAt_log (by norm_num)).comp
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
      rw [mul_zero, zero_add, Real.log_one] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h_abs_top : Tendsto (fun u : ℝ ↦ |Real.log u|) (𝓝[>] 0) atTop := by
      refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      exact (abs_of_neg (Real.log_neg hu.1 hu.2)).symm
    have h1 : Tendsto (fun u : ℝ ↦ 1 + Real.log (A * u + 1) / |Real.log u|) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlogA.div_atTop h_abs_top)
    refine Asymptotics.isEquivalent_of_tendsto_one (h1.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hAu1 : 0 < A * u + 1 := by linarith [mul_pos hA_pos hu.1]
    have hL_split : L u = |Real.log u| + Real.log (A * u + 1) := by
      have hinv_eq : A + u⁻¹ = u⁻¹ * (A * u + 1) := by field_simp [hu.1.ne']
      dsimp only [L]
      rw [hinv_eq, Real.log_mul (inv_pos.mpr hu.1).ne' hAu1.ne', Real.log_inv,
        ← abs_of_neg (Real.log_neg hu.1 hu.2)]
    have habs_pos : 0 < |Real.log u| := abs_pos.mpr (Real.log_neg hu.1 hu.2).ne
    dsimp only [Pi.div_apply]
    rw [hL_split, add_div, div_self habs_pos.ne']
  have hIoo1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hIooe : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 (Real.exp (-1)) :=
    Ioo_mem_nhdsGT (Real.exp_pos (-1))
  have hLL_eq : LL ~[𝓝[>] 0] (fun u ↦ Real.log |Real.log u|) := by
    have hll_top : Tendsto (fun u : ℝ ↦ Real.log |Real.log u|) (𝓝[>] 0) atTop := by
      refine Real.tendsto_log_atTop.comp ?_
      refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      exact (abs_of_neg (Real.log_neg hu.1 hu.2)).symm
    have hlog_div : Tendsto (fun u : ℝ ↦ Real.log (L u / |Real.log u|)) (𝓝[>] 0) (𝓝 0) := by
      have hlim := (Asymptotics.isEquivalent_iff_tendsto_one
        (hIoo1.mono fun u hu ↦ (abs_pos.mpr (Real.log_neg hu.1 hu.2).ne).ne')).mp hL_eq
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
    have h1 : Tendsto (fun u : ℝ ↦ 1 + Real.log (L u / |Real.log u|) / Real.log |Real.log u|)
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_div.div_atTop hll_top)
    refine Asymptotics.isEquivalent_of_tendsto_one (h1.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with u hu
    have hu1 : u < 1 := hu.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    have hlu_lt : Real.log u < -1 := by simpa using Real.log_lt_log hu.1 hu.2
    have habs_gt1 : 1 < |Real.log u| := by rw [abs_of_neg (Real.log_neg hu.1 hu1)]; linarith
    have hll_pos : 0 < Real.log |Real.log u| := Real.log_pos habs_gt1
    dsimp only [Pi.div_apply, LL]
    rw [Real.log_div (hL_pos hu.1).ne' (zero_lt_one.trans habs_gt1).ne']
    field_simp [hll_pos.ne']
    ring
  have hL_pow := isEquivalent_rpow hL_eq
    (hIoo1.mono fun u hu ↦ abs_pos.mpr (Real.log_neg hu.1 hu.2).ne) γ
  have hLL_pow := isEquivalent_rpow hLL_eq (hIooe.mono fun u hu ↦ by
    have hlu_lt : Real.log u < -1 := by simpa using Real.log_lt_log hu.1 hu.2
    exact Real.log_pos (by rw [abs_of_neg (by linarith)]; linarith)) δ
  have hH₀_asymp :
      H₀ ~[𝓝[>] 0] (fun u ↦ c * u ^ β * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ) :=
    ((Asymptotics.IsEquivalent.refl.mul hL_pow).mul hLL_pow).congr_left
      (Eventually.of_forall fun _ ↦ rfl)
  exact ⟨Ω, hΩ, P, hP_prob, X, W, Z, gZ, gW, hZ0_gauss, hbasic, hiid, hG_eq_H₀.trans hH₀_asymp⟩

/-- Intended-domain witness: for every `β > 0`, `γ : ℝ`, `c > 0`, and `μ : ℝ`, there exists an
i.i.d. variance-mixture model with `Z 0 ~ N(0, 1)`, smooth positive density `gW` on `(0, ∞)`,
and `cdfW gW u ~ c * u^β * |log u|^γ` as `u → 0⁺`. -/
theorem exists_cdfW_asymp_rpow_mul_log (β γ c μ : ℝ) (hβ : 0 < β) (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u ^ β * |Real.log u| ^ γ) := by
  obtain ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, hcdf⟩ :=
    exists_cdfW_asymp_rpow_mul_log_log β γ 0 c μ hβ hc
  exact ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid,
    by simpa only [Real.rpow_zero, mul_one] using hcdf⟩

/-- Section 5 rate realizability (`sts-review.tex:473`): for every `a > 1 / 2`, `b : ℝ`,
and `μ : ℝ`, there exists an i.i.d. variance-mixture model with `Z 0 ~ N(0, 1)`,
`β = 1 / (2a) ∈ (0, 1)`, `IsRegularlyVaryingAtZero (cdfW gW) β`, `E[1/W] = ∞`, and
`√(scaleB gW t) ~ t^a * (log t)^b`. -/
theorem exists_rate_rpow_mul_log {a : ℝ} (ha : 1 / 2 < a) (b μ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ) (β : ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      0 < β ∧ β < 1 ∧
      Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β ∧
      expInvWENN P (W 0) = ⊤ ∧
      (fun t ↦ √(scaleB gW t)) ~[atTop] (fun t ↦ t ^ a * (Real.log t) ^ b) := by
  let β : ℝ := 1 / (2 * a)
  let γ : ℝ := 2 * b * β
  let c : ℝ := β ^ γ
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hβ1 : β < 1 := (div_lt_one (by linarith : 0 < 2 * a)).mpr (by linarith)
  have hc : 0 < c := Real.rpow_pos_of_pos hβ0 γ
  obtain ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, hcdf⟩ :=
    exists_cdfW_asymp_rpow_mul_log β γ c μ hβ0 hc
  have hrv0 : Asymptotics.IsRegularlyVaryingAtZero (fun u ↦ c * u ^ β * |Real.log u| ^ γ) β := by
    simpa only [Real.rpow_zero, mul_one] using
      isRegularlyVaryingAtZero_rpow_mul_abs_log_log (β := β) (γ := γ) (δ := 0) hc
  have hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β :=
    Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr
      ((Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hrv0).of_isEquivalent
        (hcdf.comp_tendsto tendsto_inv_atTop_nhdsGT_zero))
  have hexp : expInvWENN P (W 0) = ⊤ := expInvWENN_eq_top_of_lt_one hbasic hβ1 hrv
  have hrate0 := example1_sqrt_scaleB_asymp hbasic hβ0 γ hc hcdf
  have hc_eq : √((c * β ^ (-γ)) ^ β⁻¹) = 1 := by
    dsimp only [c]
    rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero, Real.one_rpow, Real.sqrt_one]
  have ha_eq : 1 / (2 * β) = a := by dsimp only [β]; field_simp [show a ≠ 0 by linarith]
  have hb_eq : γ / (2 * β) = b := by dsimp only [γ]; field_simp [hβ0.ne']
  rw [hc_eq, ha_eq, hb_eq] at hrate0
  exact ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, β, hZ0, hbasic, hiid, hβ0, hβ1, hrv, hexp,
    hrate0.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [one_mul]))⟩

/-- Section 5 rate realizability (`sts-review.tex:508`): for every `b > 0` and `μ : ℝ`, there exists
an i.i.d. variance-mixture model with `Z 0 ~ N(0, 1)`, `IsRegularlyVaryingAtZero (cdfW gW) 1`,
`E[1/W] = ∞`, and `√(scaleA gW t) ~ t^(1/2) * (log t)^b`. -/
theorem exists_rate_sqrt_mul_log {b : ℝ} (hb : 0 < b) (μ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1 ∧
      expInvWENN P (W 0) = ⊤ ∧
      (fun t ↦ √(scaleA gW t)) ~[atTop] (fun t ↦ t ^ (1 / 2 : ℝ) * (Real.log t) ^ b) := by
  let γ : ℝ := 2 * b - 1
  let c : ℝ := 2 * b
  have hγ : -1 < γ := by dsimp only [γ]; linarith
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, hcdf⟩ :=
    exists_cdfW_asymp_rpow_mul_log 1 γ c μ one_pos hc
  have hcdf1 : cdfW gW ~[𝓝[>] 0] (fun u ↦ c * u * |Real.log u| ^ γ) := by
    simpa only [Real.rpow_one] using hcdf
  have hrv0 : Asymptotics.IsRegularlyVaryingAtZero (fun u ↦ c * u * |Real.log u| ^ γ) 1 := by
    simpa only [Real.rpow_one, Real.rpow_zero, mul_one] using
      isRegularlyVaryingAtZero_rpow_mul_abs_log_log (β := 1) (γ := γ) (δ := 0) hc
  have hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1 :=
    Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr
      ((Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hrv0).of_isEquivalent
        (hcdf1.comp_tendsto tendsto_inv_atTop_nhdsGT_zero))
  have hexp : expInvWENN P (W 0) = ⊤ :=
    (expInvWENN_eq_top_iff_neg_one_le_of_cdfW_asymp hbasic hc γ hcdf1).mpr hγ.le
  have hrate0 := example3_sqrt_scaleA_asymp hbasic hγ hc hcdf1
  have hc_eq : √(c / (1 + γ)) = 1 := by
    dsimp only [c, γ]; rw [show 1 + (2 * b - 1) = 2 * b by ring, div_self hc.ne', Real.sqrt_one]
  have hb_eq : (1 + γ) / 2 = b := by dsimp only [γ]; ring
  rw [hc_eq, hb_eq] at hrate0
  exact ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, hrv, hexp,
    hrate0.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [one_mul]))⟩

/-- Section 5 iterated-logarithm rate realizability (`sts-review.tex:511`): for all `a, b, c : ℝ`
with `1 / 2 < a`, or `a = 1 / 2` and `0 < b`, or `a = 1 / 2, b = 0`, and `0 < c`, there exists an
i.i.d. variance-mixture model with `Z 0 ~ N(0, 1)`, `0 < β ≤ 1`,
`IsRegularlyVaryingAtZero (cdfW gW) β`, `E[1/W] = ∞`, and
`√(if β < 1 then scaleB gW t else scaleA gW t) ~ t^a * (log t)^b * (log (log t))^c`. -/
theorem exists_rate_iterated_log {a b c : ℝ}
    (h : 1 / 2 < a ∨ (a = 1 / 2 ∧ (0 < b ∨ (b = 0 ∧ 0 < c)))) (μ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ) (β : ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      0 < β ∧ β ≤ 1 ∧
      Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β ∧
      expInvWENN P (W 0) = ⊤ ∧
      (fun t ↦ √(if β < 1 then scaleB gW t else scaleA gW t)) ~[atTop]
        (fun t ↦ t ^ a * (Real.log t) ^ b * (Real.log (Real.log t)) ^ c) := by
  rcases h with ha | ⟨rfl, hb | ⟨rfl, hc⟩⟩
  · let β : ℝ := 1 / (2 * a)
    let γ : ℝ := 2 * b * β
    let δ : ℝ := 2 * c * β
    let c₀ : ℝ := β ^ γ
    have hβ0 : 0 < β := by dsimp only [β]; positivity
    have hβ1 : β < 1 := (div_lt_one (by linarith : 0 < 2 * a)).mpr (by linarith)
    have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos hβ0 γ
    obtain ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, hcdf⟩ :=
      exists_cdfW_asymp_rpow_mul_log_log β γ δ c₀ μ hβ0 hc₀
    have hrv0 : Asymptotics.IsRegularlyVaryingAtZero
        (fun u ↦ c₀ * u ^ β * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ) β :=
      isRegularlyVaryingAtZero_rpow_mul_abs_log_log (β := β) (γ := γ) (δ := δ) hc₀
    have hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β :=
      Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr
        ((Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hrv0).of_isEquivalent
          (hcdf.comp_tendsto tendsto_inv_atTop_nhdsGT_zero))
    have hexp : expInvWENN P (W 0) = ⊤ := expInvWENN_eq_top_of_lt_one hbasic hβ1 hrv
    have hB := scaleB_asymp_of_cdfW_asymp_log_log hbasic hβ0 γ δ hc₀ hcdf
    have hK_eq : (c₀ * β ^ (-γ)) ^ β⁻¹ = 1 := by
      dsimp only [c₀]
      rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero, Real.one_rpow]
    have ha_eq : β⁻¹ = 2 * a := by dsimp only [β]; rw [one_div, inv_inv]
    have hb_eq : γ / β = 2 * b := by dsimp only [γ]; field_simp [hβ0.ne']
    have hc_eq : δ / β = 2 * c := by dsimp only [δ]; field_simp [hβ0.ne']
    rw [hK_eq, ha_eq, hb_eq, hc_eq] at hB
    have hB' : scaleB gW ~[atTop]
        (fun t ↦ t ^ (2 * a) * (Real.log t) ^ (2 * b) * (Real.log (Real.log t)) ^ (2 * c)) :=
      hB.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [one_mul]))
    have hsqrt : (fun t ↦ √(scaleB gW t)) ~[atTop]
        (fun t ↦ √(t ^ (2 * a) * (Real.log t) ^ (2 * b) * (Real.log (Real.log t)) ^ (2 * c))) := by
      simpa only [Real.sqrt_eq_rpow] using isEquivalent_rpow hB'
        ((eventually_gt_atTop (Real.exp 1)).mono fun t ht ↦ by
          have hl1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
          exact mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ((Real.one_lt_exp_iff.mpr
            one_pos).trans ht)) _) (Real.rpow_pos_of_pos (zero_lt_one.trans hl1) _))
            (Real.rpow_pos_of_pos (Real.log_pos hl1) _)) (1 / 2)
    have hrate : (fun t ↦ √(scaleB gW t)) ~[atTop]
        (fun t ↦ t ^ a * (Real.log t) ^ b * (Real.log (Real.log t)) ^ c) := by
      refine hsqrt.trans (Filter.EventuallyEq.isEquivalent ((eventually_gt_atTop (Real.exp 1)).mono
        fun t ht ↦ ?_))
      have ht0 : 0 < t := zero_lt_one.trans ((Real.one_lt_exp_iff.mpr one_pos).trans ht)
      have hl1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
      have hl0 : 0 < Real.log t := zero_lt_one.trans hl1
      have hll0 : 0 < Real.log (Real.log t) := Real.log_pos hl1
      dsimp only
      rw [Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg hl0.le _)),
        Real.sqrt_mul (Real.rpow_nonneg ht0.le _), Real.sqrt_eq_rpow (t ^ (2 * a)),
        Real.sqrt_eq_rpow ((Real.log t) ^ (2 * b)),
        Real.sqrt_eq_rpow ((Real.log (Real.log t)) ^ (2 * c)),
        ← Real.rpow_mul ht0.le, ← Real.rpow_mul hl0.le, ← Real.rpow_mul hll0.le,
        show 2 * a * (1 / 2) = a by ring, show 2 * b * (1 / 2) = b by ring,
        show 2 * c * (1 / 2) = c by ring]
    exact ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, β, hZ0, hbasic, hiid, hβ0, hβ1.le, hrv, hexp,
      by simpa only [hβ1, ↓reduceIte] using hrate⟩
  · let γ : ℝ := 2 * b - 1
    let δ : ℝ := 2 * c
    let c₀ : ℝ := 2 * b
    have hγ : -1 < γ := by dsimp only [γ]; linarith
    have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
    obtain ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, hcdf⟩ :=
      exists_cdfW_asymp_rpow_mul_log_log 1 γ δ c₀ μ one_pos hc₀
    have hcdf1 : cdfW gW ~[𝓝[>] 0]
        (fun u ↦ c₀ * u * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ) := by
      simpa only [Real.rpow_one] using hcdf
    have hrv0 : Asymptotics.IsRegularlyVaryingAtZero
        (fun u ↦ c₀ * u * |Real.log u| ^ γ * (Real.log |Real.log u|) ^ δ) 1 := by
      simpa only [Real.rpow_one] using
        isRegularlyVaryingAtZero_rpow_mul_abs_log_log (β := 1) (γ := γ) (δ := δ) hc₀
    have hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1 :=
      Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr
        ((Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hrv0).of_isEquivalent
          (hcdf1.comp_tendsto tendsto_inv_atTop_nhdsGT_zero))
    obtain ⟨hA, hexp⟩ := scaleA_asymp_beta_one_gt_neg_one_log_log hbasic hγ hc₀ hcdf1
    have hc_eq : c₀ / (1 + γ) = 1 := by
      dsimp only [c₀, γ]; rw [show 1 + (2 * b - 1) = 2 * b by ring, div_self hc₀.ne']
    have hb_eq : 1 + γ = 2 * b := by dsimp only [γ]; ring
    rw [hc_eq, hb_eq] at hA
    have hA' : scaleA gW ~[atTop]
        (fun t ↦ t * (Real.log t) ^ (2 * b) * (Real.log (Real.log t)) ^ (2 * c)) :=
      hA.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
        dsimp only [δ]; rw [one_mul]))
    have hsqrt : (fun t ↦ √(scaleA gW t)) ~[atTop]
        (fun t ↦ √(t * (Real.log t) ^ (2 * b) * (Real.log (Real.log t)) ^ (2 * c))) := by
      simpa only [Real.sqrt_eq_rpow] using isEquivalent_rpow hA'
        ((eventually_gt_atTop (Real.exp 1)).mono fun t ht ↦ by
          have hl1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
          exact mul_pos (mul_pos (zero_lt_one.trans ((Real.one_lt_exp_iff.mpr one_pos).trans ht))
            (Real.rpow_pos_of_pos (zero_lt_one.trans hl1) _))
            (Real.rpow_pos_of_pos (Real.log_pos hl1) _)) (1 / 2)
    have hrate : (fun t ↦ √(scaleA gW t)) ~[atTop]
        (fun t ↦ t ^ (1 / 2 : ℝ) * (Real.log t) ^ b * (Real.log (Real.log t)) ^ c) := by
      refine hsqrt.trans (Filter.EventuallyEq.isEquivalent ((eventually_gt_atTop (Real.exp 1)).mono
        fun t ht ↦ ?_))
      have ht0 : 0 < t := zero_lt_one.trans ((Real.one_lt_exp_iff.mpr one_pos).trans ht)
      have hl1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
      have hl0 : 0 < Real.log t := zero_lt_one.trans hl1
      have hll0 : 0 < Real.log (Real.log t) := Real.log_pos hl1
      dsimp only
      rw [Real.sqrt_mul (mul_nonneg ht0.le (Real.rpow_nonneg hl0.le _)), Real.sqrt_mul ht0.le,
        Real.sqrt_eq_rpow t, Real.sqrt_eq_rpow ((Real.log t) ^ (2 * b)),
        Real.sqrt_eq_rpow ((Real.log (Real.log t)) ^ (2 * c)),
        ← Real.rpow_mul hl0.le, ← Real.rpow_mul hll0.le,
        show 2 * b * (1 / 2) = b by ring, show 2 * c * (1 / 2) = c by ring]
    exact ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, 1, hZ0, hbasic, hiid, one_pos, le_rfl, hrv, hexp,
      by simpa only [lt_self_iff_false, ↓reduceIte] using hrate⟩
  · let δ : ℝ := 2 * c - 1
    let c₀ : ℝ := 2 * c
    have hδ : -1 < δ := by dsimp only [δ]; linarith
    have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
    obtain ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, hcdf⟩ :=
      exists_cdfW_asymp_rpow_mul_log_log 1 (-1) δ c₀ μ one_pos hc₀
    have hcdf1 : cdfW gW ~[𝓝[>] 0]
        (fun u ↦ c₀ * u * |Real.log u| ^ (-1 : ℝ) * (Real.log |Real.log u|) ^ δ) := by
      simpa only [Real.rpow_one] using hcdf
    have hrv0 : Asymptotics.IsRegularlyVaryingAtZero
        (fun u ↦ c₀ * u * |Real.log u| ^ (-1 : ℝ) * (Real.log |Real.log u|) ^ δ) 1 := by
      simpa only [Real.rpow_one] using
        isRegularlyVaryingAtZero_rpow_mul_abs_log_log (β := 1) (γ := -1) (δ := δ) hc₀
    have hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1 :=
      Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr
        ((Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hrv0).of_isEquivalent
          (hcdf1.comp_tendsto tendsto_inv_atTop_nhdsGT_zero))
    obtain ⟨hA, hexp⟩ := scaleA_asymp_beta_one_eq_neg_one_log hbasic hδ hc₀ hcdf1
    have hc_eq : c₀ / (1 + δ) = 1 := by
      dsimp only [c₀, δ]; rw [show 1 + (2 * c - 1) = 2 * c by ring, div_self hc₀.ne']
    have hc2_eq : 1 + δ = 2 * c := by dsimp only [δ]; ring
    rw [hc_eq, hc2_eq] at hA
    have hA' : scaleA gW ~[atTop] (fun t ↦ t * (Real.log (Real.log t)) ^ (2 * c)) :=
      hA.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [one_mul]))
    have hsqrt : (fun t ↦ √(scaleA gW t)) ~[atTop]
        (fun t ↦ √(t * (Real.log (Real.log t)) ^ (2 * c))) := by
      simpa only [Real.sqrt_eq_rpow] using isEquivalent_rpow hA'
        ((eventually_gt_atTop (Real.exp 1)).mono fun t ht ↦ by
          have hl1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
          exact mul_pos (zero_lt_one.trans ((Real.one_lt_exp_iff.mpr one_pos).trans ht))
            (Real.rpow_pos_of_pos (Real.log_pos hl1) _)) (1 / 2)
    have hrate : (fun t ↦ √(scaleA gW t)) ~[atTop]
        (fun t ↦ t ^ (1 / 2 : ℝ) * (Real.log t) ^ (0 : ℝ) * (Real.log (Real.log t)) ^ c) := by
      refine hsqrt.trans (Filter.EventuallyEq.isEquivalent ((eventually_gt_atTop (Real.exp 1)).mono
        fun t ht ↦ ?_))
      have ht0 : 0 < t := zero_lt_one.trans ((Real.one_lt_exp_iff.mpr one_pos).trans ht)
      have hl1 : 1 < Real.log t := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) ht
      have hll0 : 0 < Real.log (Real.log t) := Real.log_pos hl1
      dsimp only
      rw [Real.sqrt_mul ht0.le, Real.sqrt_eq_rpow t,
        Real.sqrt_eq_rpow ((Real.log (Real.log t)) ^ (2 * c)),
        ← Real.rpow_mul hll0.le, show 2 * c * (1 / 2) = c by ring, Real.rpow_zero, mul_one]
    exact ⟨Ω, hΩ, P, hP, X, W, Z, gZ, gW, 1, hZ0, hbasic, hiid, one_pos, le_rfl, hrv, hexp,
      by simpa only [lt_self_iff_false, ↓reduceIte] using hrate⟩

end Papers.arxiv_2605_00198
