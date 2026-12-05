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

public import Papers.arxiv_2609_04833.ExactNorms
import PaperLib.Analysis.SpecialFunctions.BetaBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-!
# Small-Exponent Norm Characterizations and Outer-Integral Convergence (`arXiv:2609.04833`)

Formalizes the small-exponent norm characterization near $\alpha + 2$ (Theorem 3.4,
`\label{thm3.8}`) together with the $s \to 0^+$ outer-integral convergence and divergence
boundaries for Theorem 3.3(iii) (`\label{thm3.1}`) and Propositions 3.1--3.2 (`\label{pro5.1}`,
`\label{pro5..11}`) from Section 3 (lines 1129--1132 and 1382--1505) of
`GeneralizedhilbertOperators+20260802.tex` (`staged 2026-09-04`):

* `Papers.«arxiv-2609.04833».thm_3_4_iii_divergent_witness`: at $\alpha = 1, b = 1, p = 2$, the
  algebraic parameter inequalities of Theorem 3.3(iii) hold while the outer $s$-integral diverges.
* `Papers.«arxiv-2609.04833».eq3_12_counterexample`,
  `Papers.«arxiv-2609.04833».exists_eq3_12_counterexample`: counterexample to inequality
  `\eqref{eq3.12}` in the proof of Theorem 3.4 (`\label{thm3.8}`) at $\alpha = 1, b = 1 / 2$ across
  $(3, 7 / 2]$.
* `Papers.«arxiv-2609.04833».norm_genHilbertCLM_eq_beta_near_add_two_of_four_mul_lt`,
  `Papers.«arxiv-2609.04833».norm_genHilbertCLM_zero_eq_beta_near_add_two`: repaired general
  $(4 b < B(1 + \alpha, 2 + \alpha / 2))$ and $b = 0$ versions of Theorem 3.4 (`\label{thm3.8}`).
* `Papers.«arxiv-2609.04833».integrableOn_prop_3_10_of_gt`,
  `Papers.«arxiv-2609.04833».one_lt_of_integrableOn_prop_3_10`,
  `Papers.«arxiv-2609.04833».prop_3_10_divergent_witness`,
  `Papers.«arxiv-2609.04833».prop_3_11_divergent_first_integral`, and
  `Papers.«arxiv-2609.04833».prop_3_11_convergent_slice_counterexample`: convergence above
  $(3 + \sqrt{3}) / 2$, divergence witnesses at $(b, p) = (1, 2)$ and $(1, 3 / 2)$ for
  Propositions 3.1 and 3.2, and convergent-parameter disproof of the $\alpha = 0$ slice bound
  with $(1 - r)$ weight at $(b, p) = (0, 3)$.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2609_04833

/-- Scoped `Fact` witness for `(1 : ℝ) ≤ 3`. -/
scoped instance instFactOneLeThree : Fact ((1 : ℝ) ≤ 3) := ⟨by norm_num⟩

section Helpers
private lemma integral_Ioo_zero_one_eq_se (f : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

private lemma integrableOn_Ioo_rpow_sub_one_se {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun s : ℝ ↦ s ^ (u - 1) * (1 - s) ^ (v - 1)) (Ioo (0 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hu hv ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩)

private lemma beta_two_five_halves_se : beta (1 + (1 : ℝ)) (2 + (1 : ℝ) / 2) = 4 / 35 := by
  have hG52 : Real.Gamma (5 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [beta, show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num,
    show (2 : ℝ) + 5 / 2 = 7 / 2 + 1 by norm_num, Real.Gamma_two,
    Real.Gamma_add_one (by norm_num), show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num)]
  field_simp [hG52]; norm_num

private lemma not_integrableOn_Ioo_of_rpow_le {g : ℝ → ℝ} {δ c γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : 0 < c) (hγ : γ ≤ -1) (hle : ∀ s ∈ Ioo (0 : ℝ) δ, c * s ^ γ ≤ g s) :
    ¬ IntegrableOn g (Ioo (0 : ℝ) 1) volume := fun hInt ↦ by
  have hm : AEStronglyMeasurable (fun s : ℝ ↦ c * s ^ γ) (volume.restrict (Ioo (0 : ℝ) δ)) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun s (hs : s ∈ Ioo (0 : ℝ) δ) ↦
      Or.inl hs.1.ne')).aestronglyMeasurable measurableSet_Ioo
  have hsub : IntegrableOn (fun s : ℝ ↦ c * s ^ γ) (Ioo (0 : ℝ) δ) volume :=
    (hInt.mono_set (Ioo_subset_Ioo_right hδ1)).mono' hm ((ae_restrict_mem measurableSet_Ioo).mono
      fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_pos hc (Real.rpow_pos_of_pos hs.1 _)).le]; exact hle s hs)
  have hrpow : IntegrableOn (fun s : ℝ ↦ s ^ γ) (Ioo (0 : ℝ) δ) volume :=
    IntegrableOn.congr_fun (hsub.const_mul c⁻¹) (fun _ _ ↦ inv_mul_cancel_left₀ hc.ne' _)
      measurableSet_Ioo
  exact not_lt_of_ge hγ ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ0).mp hrpow)

private lemma lower_bound_inner_sq_one {s γ c₀ : ℝ} {w : ℝ → ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 4))
    (hγ : γ ≤ 0) (hc₀ : 0 ≤ c₀) (hw_cont : ContinuousOn w (Icc (s ^ 2) 1))
    (hw_nn : ∀ r ∈ Icc (s ^ 2) 1, 0 ≤ w r) (hw_lb : ∀ r ∈ Icc (s ^ 2) (1 / 4), c₀ ≤ w r) :
    3 * c₀ * (4 : ℝ) ^ γ * s ^ (2 * (γ + 1)) ≤ ∫ r in (s ^ 2 : ℝ)..1, r ^ γ * w r := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
  have hs2_4 : s ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  have h4_q : 4 * s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
  have h4_1 : 4 * s ^ 2 ≤ 1 := by linarith
  have hf_cont : ContinuousOn (fun r : ℝ ↦ r ^ γ * w r) (Icc (s ^ 2) 1) :=
    (continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
      Or.inl (hs2.trans_le hr.1).ne').mul hw_cont
  have hii₁ : IntervalIntegrable (fun r : ℝ ↦ r ^ γ * w r) volume (s ^ 2) (4 * s ^ 2) :=
    (hf_cont.mono (by rw [uIcc_of_le hs2_4]; exact Icc_subset_Icc_right h4_1)).intervalIntegrable
  have hii₂ : IntervalIntegrable (fun r : ℝ ↦ r ^ γ * w r) volume (4 * s ^ 2) 1 :=
    (hf_cont.mono (by rw [uIcc_of_le h4_1]; exact Icc_subset_Icc_left hs2_4)).intervalIntegrable
  have htail : 0 ≤ ∫ r in (4 * s ^ 2)..1, r ^ γ * w r := intervalIntegral.integral_nonneg h4_1
    fun r hr ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hr.1]) _) (hw_nn r ⟨hs2_4.trans hr.1,
      hr.2⟩)
  have hhead : 3 * c₀ * (4 : ℝ) ^ γ * s ^ (2 * (γ + 1)) ≤
      ∫ r in (s ^ 2)..(4 * s ^ 2), r ^ γ * w r := by
      have hconst := intervalIntegral.integral_mono_on (μ := volume) hs2_4 intervalIntegrable_const
        hii₁ fun r hr ↦ mul_le_mul (Real.rpow_le_rpow_of_nonpos (hs2.trans_le hr.1) hr.2 hγ)
          (hw_lb r ⟨hr.1, hr.2.trans h4_q⟩) hc₀ (Real.rpow_nonneg (hs2.trans_le hr.1).le _)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
      refine (le_of_eq ?_).trans hconst
      rw [Real.mul_rpow (by norm_num) (sq_nonneg s), ← Real.rpow_natCast s 2,
        ← Real.rpow_mul hs.1.le, Nat.cast_ofNat]
      calc 3 * c₀ * (4 : ℝ) ^ γ * s ^ (2 * (γ + 1))
          = 3 * c₀ * (4 : ℝ) ^ γ * (s ^ (2 : ℝ) * s ^ (2 * γ)) := by
              rw [← Real.rpow_add hs.1, show (2 : ℝ) + 2 * γ = 2 * (γ + 1) by ring]
        _ = (4 * s ^ (2 : ℝ) - s ^ (2 : ℝ)) * ((4 : ℝ) ^ γ * s ^ (2 * γ) * c₀) := by ring
  linarith [intervalIntegral.integral_add_adjacent_intervals hii₁ hii₂]
end Helpers

/-! ### 1. Theorem 3.3(iii) Divergence Witness -/

/-- Outer-integral divergence witness at `α = 1`, `b = 1`, `p = 2`: the algebraic parameter
inequalities `(α + 2) / (b + 1) < p < pThreshold α` and `b < (α + 2) / p` hold, while the outer
integral on `(0, 1)` fails to be integrable. -/
theorem thm_3_4_iii_divergent_witness :
    (1 + 2 : ℝ) / (1 + 1) < 2 ∧ (2 : ℝ) < pThreshold 1 ∧ (1 : ℝ) < (1 + 2) / 2 ∧
      ¬ IntegrableOn (fun s : ℝ ↦ betaKernel 1 2 1 s *
          ∫ r in Ioo (s ^ 2) 1, (1 - r) ^ (1 : ℝ) * r ^ ((2 : ℝ) - 1 - 3))
        (Ioo (0 : ℝ) 1) volume := by
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩
  · rw [pThreshold_one]; linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (9 : ℝ) ^ 2 < 97)]
  · refine not_integrableOn_Ioo_of_rpow_le (δ := 1 / 4) (c := 9 / 64) (γ := -3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun s hs ↦ ?_
    have hs1 : s < 1 := by linarith [hs.2]
    have hbk : s ^ (1 / 2 : ℝ) ≤ betaKernel 1 2 1 s := by
      rw [betaKernel_def, show (1 + 2 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
        show (1 : ℝ) - (1 + 2) / 2 = -1 / 2 by norm_num]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hs.1.le _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hs1) (by linarith [hs.1])
          (by norm_num))
    have hinner := lower_bound_inner_sq_one (γ := -2) (c₀ := 3 / 4) (w := fun r ↦ 1 - r) hs
      (by norm_num) (by norm_num) (continuousOn_const.sub continuousOn_id)
      (fun _ hr ↦ by linarith [hr.2]) (fun _ hr ↦ by linarith [hr.2])
    have heq_int : ∫ r in (s ^ 2 : ℝ)..1, r ^ (-2 : ℝ) * (1 - r) =
        ∫ r in Ioo (s ^ 2) 1, (1 - r) ^ (1 : ℝ) * r ^ ((2 : ℝ) - 1 - 3) := by
      rw [intervalIntegral.integral_of_le (by nlinarith [hs.1, hs.2]), integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        rw [Real.rpow_one, show (2 : ℝ) - 1 - 3 = -2 by norm_num]; ring
    rw [heq_int, show (3 : ℝ) * (3 / 4) * (4 : ℝ) ^ (-2 : ℝ) = 9 / 64 by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num, show (2 : ℝ) * (-2 + 1) = -2 by norm_num] at hinner
    calc (9 / 64 : ℝ) * s ^ (-3 / 2 : ℝ) = s ^ (1 / 2 : ℝ) * ((9 / 64) * s ^ (-2 : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hs.1]; norm_num
      _ ≤ _ := mul_le_mul hbk hinner (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _))
            (betaKernel_nonneg 1 2 1 hs.1.le hs1.le)

/-! ### 2. Small-Exponent Norm Characterization Near $\alpha + 2$ (Theorem 3.4) -/

section Theorem39
/-- Counterexample to the Beta-ratio inequality for `b > 0`: at `α = 1`, `b = 1 / 2`, and every
`p ∈ (3, 7 / 2]`, `0 ≤ b < (α + 2) / p` and `α + 2 < p < pThreshold α` hold, yet the Beta-ratio
inequality fails strictly. -/
theorem eq3_12_counterexample {p : ℝ} (hp : p ∈ Ioc (3 : ℝ) (7 / 2)) :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < ((1 : ℝ) + 2) / p ∧ (1 : ℝ) + 2 < p ∧ p < pThreshold 1 ∧
      beta (1 + (1 : ℝ)) (2 + (1 : ℝ) / 2) <
        (p * ((1 / 2 : ℝ) + 1) - 1 - 2) / (p - 1 - 2) ^ 2 - (p * ((1 / 2 : ℝ) + 1) - 1 - 2) /
          (2 * (p - 2 - 1) ^ 3 * beta (((1 : ℝ) + 2) / p) (2 * (p - 1 - 2))) := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hc : 0 < p - 3 := by linarith [hp.1]
  refine ⟨by norm_num, (lt_div_iff₀ hp0).mpr (by linarith [hp.2]), by linarith [hp.1],
    hp.2.trans_lt (by linarith [three_halves_mul_add_lt_pThreshold (α := 1) zero_le_one]), ?_⟩
  let x : ℝ := 3 / p; let y : ℝ := 2 * (p - 3)
  have hx0 : 0 < x := div_pos (by norm_num) hp0
  have hx1 : x ≤ 1 := (div_le_one hp0).mpr (by linarith [hp.1])
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith [hp.2]
  have hblb := beta_ge_add_sub_mul_div hx0 hx1 hy0 hy1
  rw [show (x + y - x * y) / (x * y) = (2 * (p - 3) ^ 2 + 3) / (6 * (p - 3)) by
    dsimp [x, y]; field_simp [hp0.ne', hc.ne']; ring] at hblb
  have hD_pos : 0 < p * ((1 / 2 : ℝ) + 1) - 1 - 2 := by linarith [hp.1]
  have hinv : (2 * (p - 2 - 1) ^ 3 * beta x y)⁻¹ ≤
      (2 * (p - 3) ^ 3 * ((2 * (p - 3) ^ 2 + 3) / (6 * (p - 3))))⁻¹ := by
    rw [show p - 2 - 1 = p - 3 by ring]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hblb (by positivity))
  have hsub_ge : (3 * p - 6) / (2 * (p - 3) ^ 2 + 3) ≤
      (p * ((1 / 2 : ℝ) + 1) - 1 - 2) / (p - 1 - 2) ^ 2 -
        (p * ((1 / 2 : ℝ) + 1) - 1 - 2) / (2 * (p - 2 - 1) ^ 3 * beta x y) := by
    have hsimp : (p * ((1 / 2 : ℝ) + 1) - 1 - 2) / (p - 1 - 2) ^ 2 -
        (p * ((1 / 2 : ℝ) + 1) - 1 - 2) *
          (2 * (p - 3) ^ 3 * ((2 * (p - 3) ^ 2 + 3) / (6 * (p - 3))))⁻¹ =
        (3 * p - 6) / (2 * (p - 3) ^ 2 + 3) := by
      rw [show p - 1 - 2 = p - 3 by ring]
      field_simp [hc.ne', (by positivity : 2 * (p - 3) ^ 2 + 3 ≠ 0)]; ring
    rw [← hsimp, div_eq_mul_inv (_ * _ - _ - _) (2 * _ * _)]
    nlinarith [mul_le_mul_of_nonneg_left hinv hD_pos.le]
  have hgt_one : 1 < (3 * p - 6) / (2 * (p - 3) ^ 2 + 3) := by
    rw [one_lt_div (by positivity)]; nlinarith [hp.1, hp.2]
  rw [beta_two_five_halves_se, show ((1 : ℝ) + 2) / p = x by dsimp [x]; norm_num,
    show 2 * (p - 1 - 2) = y by dsimp [y]; ring]
  linarith

/-- Existential form of `eq3_12_counterexample`: there exist `α ≥ 0` and `b ≥ 0` for which the
Beta-ratio inequality fails throughout `(α + 2, α + 5 / 2]`. -/
theorem exists_eq3_12_counterexample :
    ∃ α b : ℝ, 0 ≤ α ∧ 0 ≤ b ∧ ∀ p ∈ Ioc (α + 2) (α + 5 / 2),
      b < (α + 2) / p ∧ p < pThreshold α ∧
        beta (1 + α) (2 + α / 2) <
          (p * (b + 1) - α - 2) / (p - α - 2) ^ 2 - (p * (b + 1) - α - 2) /
            (2 * (p - 2 - α) ^ 3 * beta ((α + 2) / p) (2 * (p - α - 2))) := by
  refine ⟨1, 1 / 2, zero_le_one, by norm_num, fun p hp ↦ ?_⟩
  have h := eq3_12_counterexample (p := p) ⟨by linarith [hp.1], by linarith [hp.2]⟩
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Repaired small-exponent norm characterization for general `b ≥ 0`: for `0 ≤ α`, `0 ≤ b`, and
`4 * b < B(1 + α, 2 + α / 2)`, there exists `β ∈ (α + 2, α + 5 / 2]` such that for every
`p ∈ (α + 2, β]`, `b < (α + 2) / p` and
`‖genHilbertCLM b p α‖ = B((α + 2) / p, b + 1 - (α + 2) / p)`. -/
theorem norm_genHilbertCLM_eq_beta_near_add_two_of_four_mul_lt {α b : ℝ} [Fact (-1 < α)]
    (hα : 0 ≤ α) (hb : 0 ≤ b) (hb_small : 4 * b < beta (1 + α) (2 + α / 2)) :
    ∃ β : ℝ, α + 2 < β ∧ β ≤ α + 5 / 2 ∧
      ∀ (p : ℝ) [Fact (1 ≤ p)] (hp_lo : α + 2 < p), p ≤ β →
        b < (α + 2) / p ∧ ‖genHilbertCLM b p α (by linarith) (by nlinarith)‖ =
          beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hα2 : 0 < α + 2 := by linarith
  have hbeta_le_half : beta (1 + α) (2 + α / 2) ≤ 1 / 2 := by
    have hii1 : IntervalIntegrable (fun t : ℝ ↦ 1 - t) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 + α) (b := 2 + α / 2)
        (by linarith) (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) hii1 fun t ht ↦ by
        have ht1 : t ^ (1 + α - 1) ≤ 1 := by
          rw [add_sub_cancel_left]; exact Real.rpow_le_one ht.1 ht.2 hα
        have ht2 : (1 - t) ^ (2 + α / 2 - 1) ≤ 1 - t := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
            (sub_nonneg.mpr ht.2) (by linarith [ht.1]) zero_le_one (by linarith)
        exact (mul_le_mul ht1 ht2 (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _) zero_le_one).trans_eq
          (one_mul _)
    rw [TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 + α) (b := 2 + α / 2) (by linarith)
      (by linarith)] at hmono
    have heval : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      simpa only [show (1 : ℝ) - 1 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.rpow_zero, Real.rpow_one, one_mul, beta_one_left (by norm_num : (0 : ℝ) < 2)] using
        TauCeti.integral_rpow_mul_one_sub_rpow (a := 1) (b := 2) zero_lt_one (by norm_num)
    linarith
  let Φ : ℝ → ℝ := fun p ↦
    2 * (p * (b + 1) - α - 2) * (p + α + 2) / (p ^ 2 * ((α + 2) / p + 2 * (p - α - 2)))
  have hΦ_val : Φ (α + 2) = 4 * b := by dsimp [Φ]; field_simp [hα2.ne']; ring
  have hΦ_cont : ContinuousAt Φ (α + 2) := ContinuousAt.div (by fun_prop)
    ((continuousAt_id.pow 2).mul ((continuousAt_const.div continuousAt_id hα2.ne').add
      (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).sub continuousAt_const))))
    (mul_ne_zero (pow_ne_zero 2 hα2.ne') (by rw [div_self hα2.ne']; norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hΦ_cont.eventually (gt_mem_nhds (hΦ_val ▸ hb_small)))
  refine ⟨min (α + 2 + ε / 2) (α + 5 / 2), lt_min (by linarith) (by linarith), min_le_right _ _,
    fun p _ hp_lo hp_le ↦ ?_⟩
  have hp_hi52 : p ≤ α + 5 / 2 := hp_le.trans (min_le_right _ _)
  have hp0 : 0 < p := by linarith
  have hb_lt_p : b < (α + 2) / p := by rw [lt_div_iff₀ hp0]; nlinarith [hb_small, hbeta_le_half]
  refine ⟨hb_lt_p, norm_genHilbertCLM_eq_beta_of_weak_beta_le hα hp_lo
    (hp_hi52.trans_lt (by linarith [three_halves_mul_add_lt_pThreshold hα])) hb hb_lt_p ?_⟩
  have hΦ_lt : Φ p < beta (1 + α) (2 + α / 2) := hball (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hp_le.trans (min_le_left _ _)])
  let x : ℝ := (α + 2) / p; let y : ℝ := 2 * (p - α - 2)
  have hx0 : 0 < x := div_pos hα2 hp0
  have hx1 : x ≤ 1 := (div_le_one hp0).mpr hp_lo.le
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  have hbub := beta_le_add_div_mul_one_add_mul hx0 hx1 hy0 hy1
  have hB_pos : 0 < beta x y := beta_pos hx0 hy0
  have hc_pos : 0 < p - α - 2 := by linarith
  have hc2 : p - 2 - α = p - α - 2 := by ring
  have hxy_pos : 0 < x + y := add_pos hx0 hy0
  have hdiv_le : (p * (b + 1) - α - 2) /
        (2 * (p - 2 - α) ^ 3 * ((x + y) / (x * y * (1 + x * y)))) ≤
      (p * (b + 1) - α - 2) / (2 * (p - 2 - α) ^ 3 * beta x y) := by
    rw [hc2]
    exact div_le_div_of_nonneg_left (by nlinarith) (by positivity)
      (mul_le_mul_of_nonneg_left hbub (by positivity))
  have halg : (p * (b + 1) - α - 2) / (p - α - 2) ^ 2 -
      (p * (b + 1) - α - 2) / (2 * (p - 2 - α) ^ 3 * ((x + y) / (x * y * (1 + x * y)))) = Φ p := by
    dsimp [Φ, x, y]; rw [hc2]
    field_simp [hp0.ne', hα2.ne', hc_pos.ne', hxy_pos.ne',
      (by positivity : 1 + (α + 2) / p * (2 * (p - α - 2)) ≠ 0)]; ring
  linarith

/-- Small-exponent norm characterization for `b = 0`: for every `α ≥ 0`, there exists a constant
`β_α` depending only on `α`, with `α + 2 < β_α ≤ α + 5 / 2`, such that
`‖genHilbertCLM 0 p α‖ = B((α + 2) / p, 1 - (α + 2) / p)` for all `p ∈ (α + 2, β_α]`. -/
theorem norm_genHilbertCLM_zero_eq_beta_near_add_two {α : ℝ} [Fact (-1 < α)] (hα : 0 ≤ α) :
    ∃ β_α : ℝ, α + 2 < β_α ∧ β_α ≤ α + 5 / 2 ∧
      ∀ (p : ℝ) [Fact (1 ≤ p)] (hp_lo : α + 2 < p), p ≤ β_α →
        ‖genHilbertCLM 0 p α (by linarith) (by linarith)‖ =
          beta ((α + 2) / p) (1 - (α + 2) / p) := by
  obtain ⟨β_α, hlo, hhi, hnorm⟩ := norm_genHilbertCLM_eq_beta_near_add_two_of_four_mul_lt (α := α)
    (b := 0) hα le_rfl (by rw [mul_zero]; exact beta_pos (by linarith) (by linarith))
  exact ⟨β_α, hlo, hhi, fun p _ hp_lo hp_hi ↦ by simpa [zero_add] using (hnorm p hp_lo hp_hi).2⟩
end Theorem39

/-! ### 3. Outer-Integral Convergence and Divergence for Propositions 3.1--3.2 -/

section OuterIntegrability
/-- Convergence criterion for the two outer `α = 1` integrals: both are integrable on `(0, 1)`
whenever `0 ≤ b`, `3 / (b + 1) < p`, and `(3 + √3) / 2 < p`. -/
theorem integrableOn_prop_3_10_of_gt {b p : ℝ} (hb : 0 ≤ b) (hbp : 3 / (b + 1) < p)
    (hp_gt : (3 + Real.sqrt 3) / 2 < p) :
    IntegrableOn
      (fun s : ℝ ↦ betaKernel b p 1 s * ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 4) * (1 - r))
      (Ioo (0 : ℝ) 1) volume ∧
    IntegrableOn
      (fun s : ℝ ↦ s * betaKernel b p 1 s / (1 - s) *
        ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)))
      (Ioo (0 : ℝ) 1) volume := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hp0 : 0 < p := by linarith
  have hquad : 0 < 2 * p - 6 + 3 / p := by
    have hprod : 0 < 2 * (p - (3 + Real.sqrt 3) / 2) * (p - (3 - Real.sqrt 3) / 2) :=
      mul_pos (mul_pos two_pos (by linarith)) (by linarith)
    rw [show 2 * (p - (3 + Real.sqrt 3) / 2) * (p - (3 - Real.sqrt 3) / 2) =
        2 * p ^ 2 - 6 * p + 3 by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]] at hprod
    exact (div_pos hprod hp0).trans_eq (by field_simp [hp0.ne'])
  let q : ℝ := min (p - 3) (-3 / (4 * p))
  have hq_neg : q < 0 := (min_le_right _ _).trans_lt
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hq_le : q ≤ p - 3 := min_le_left _ _
  have hu_pos : 0 < 3 / p + 2 * q := by
    rcases min_cases (p - 3) (-3 / (4 * p)) with ⟨h1, _⟩ | ⟨h2, _⟩
    · dsimp [q]; rw [h1]; linarith
    · dsimp [q]; rw [h2, show 3 / p + 2 * (-3 / (4 * p)) = 3 / (2 * p) by
        field_simp [hp0.ne']; ring]; positivity
  have hv_pos : 0 < b + 1 - 3 / p := by
    rw [sub_pos, div_lt_iff₀ hp0]; have := (div_lt_iff₀ (by linarith)).mp hbp; linarith
  have hanti₁ : AntitoneOn (fun s : ℝ ↦ ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 4) * (1 - r))
      (Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    have hs₁2 : 0 < s₁ ^ 2 := sq_pos_of_pos hs₁.1
    have hs₂1 : s₂ ^ 2 ≤ 1 := sq_le_one_iff₀ hs₂.1.le |>.mpr hs₂.2.le
    have hs12 : s₁ ^ 2 ≤ s₂ ^ 2 := by nlinarith [hs₁.1]
    have hc : ContinuousOn (fun r : ℝ ↦ r ^ (p - 4) * (1 - r)) (Icc (s₁ ^ 2) 1) :=
      (continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s₁ ^ 2) 1) ↦
        Or.inl (hs₁2.trans_le hr.1).ne').mul (continuousOn_const.sub continuousOn_id)
    have hii_a := (hc.mono (by
      rw [uIcc_of_le hs12]; exact Icc_subset_Icc_right hs₂1)).intervalIntegrable (μ := volume)
    have hii_b := (hc.mono (by
      rw [uIcc_of_le hs₂1]; exact Icc_subset_Icc_left hs12)).intervalIntegrable (μ := volume)
    have hpos_a : 0 ≤ ∫ r in (s₁ ^ 2)..(s₂ ^ 2), r ^ (p - 4) * (1 - r) :=
      intervalIntegral.integral_nonneg hs12 fun r hr ↦ mul_nonneg
        (Real.rpow_nonneg (hs₁2.trans_le hr.1).le _) (by linarith [hr.2, hs₂1])
    linarith [intervalIntegral.integral_add_adjacent_intervals hii_a hii_b]
  have hanti₂ : AntitoneOn
      (fun s : ℝ ↦ ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)))
      (Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    have hs₁2 : 0 < s₁ ^ 2 := sq_pos_of_pos hs₁.1
    have hs₂1 : s₂ ^ 2 ≤ 1 := sq_le_one_iff₀ hs₂.1.le |>.mpr hs₂.2.le
    have hs12 : s₁ ^ 2 ≤ s₂ ^ 2 := by nlinarith [hs₁.1]
    have hc : ContinuousOn (fun r : ℝ ↦ r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)))
        (Icc (s₁ ^ 2) 1) :=
      ((continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s₁ ^ 2) 1) ↦
        Or.inl (hs₁2.trans_le hr.1).ne').mul (continuousOn_const.sub continuousOn_id)).mul
        (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)))
    have hii_a := (hc.mono (by
      rw [uIcc_of_le hs12]; exact Icc_subset_Icc_right hs₂1)).intervalIntegrable (μ := volume)
    have hii_b := (hc.mono (by
      rw [uIcc_of_le hs₂1]; exact Icc_subset_Icc_left hs12)).intervalIntegrable (μ := volume)
    have hpos_a : 0 ≤ ∫ r in (s₁ ^ 2)..(s₂ ^ 2),
        r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)) :=
      intervalIntegral.integral_nonneg hs12 fun r hr ↦ mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (hs₁2.trans_le hr.1).le _) (by linarith [hr.2, hs₂1]))
        (sub_nonneg.mpr (Real.rpow_le_one (hs₁2.trans_le hr.1).le (hr.2.trans hs₂1) (by norm_num)))
    linarith [intervalIntegral.integral_add_adjacent_intervals hii_a hii_b]
  refine ⟨?_, ?_⟩
  · have hm : AEStronglyMeasurable
        (fun s : ℝ ↦ betaKernel b p 1 s * ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 4) * (1 - r))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((continuousOn_betaKernel b p 1).aestronglyMeasurable measurableSet_Ioo).mul
        (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ h₁ _ h₂ h12 ↦
          neg_le_neg (hanti₁ h₁ h₂ h12)).aestronglyMeasurable.neg).congr
          (Eventually.of_forall fun _ ↦ neg_neg _))
    refine ((integrableOn_Ioo_rpow_sub_one_se hu_pos hv_pos).const_mul ((-q)⁻¹)).mono' hm
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hs2_1 : s ^ 2 ≤ 1 := sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le
    have h0mem : (0 : ℝ) ∉ uIcc (s ^ 2) 1 := fun h0 ↦ by
      rw [uIcc_of_le hs2_1] at h0; linarith [h0.1]
    have hc_l : ContinuousOn (fun r : ℝ ↦ r ^ (p - 4) * (1 - r)) (uIcc (s ^ 2) 1) := by
      rw [uIcc_of_le hs2_1]; exact (continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
        Or.inl (hs2.trans_le hr.1).ne').mul (continuousOn_const.sub continuousOn_id)
    have hc_r : ContinuousOn (fun r : ℝ ↦ r ^ (q - 1)) (uIcc (s ^ 2) 1) := by
      rw [uIcc_of_le hs2_1]; exact continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
        Or.inl (hs2.trans_le hr.1).ne'
    have hinner_le : ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 4) * (1 - r) ≤ (-q)⁻¹ * s ^ (2 * q) := by
      have hm_int := intervalIntegral.integral_mono_on (μ := volume) hs2_1 hc_l.intervalIntegrable
        hc_r.intervalIntegrable fun r hr ↦ by
          have hr0 : 0 < r := hs2.trans_le hr.1
          rw [show r ^ (p - 4) = r ^ (p - 3 - q) * r ^ (q - 1) by
            rw [← Real.rpow_add hr0]; congr 1; ring]
          exact (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hr0.le _)
            (Real.rpow_nonneg hr0.le _)) (by linarith [hr0])).trans
            (mul_le_of_le_one_left (Real.rpow_nonneg hr0.le _)
              (Real.rpow_le_one hr0.le hr.2 (by linarith)))
      rw [integral_rpow (Or.inr ⟨by linarith, h0mem⟩), Real.one_rpow, show q - 1 + 1 = q by ring,
        show (s ^ 2) ^ q = s ^ (2 * q) by
          rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.1.le, Nat.cast_ofNat],
        show (1 - s ^ (2 * q)) / q = (-q)⁻¹ * (s ^ (2 * q) - 1) by
          field_simp [hq_neg.ne']; ring] at hm_int
      exact hm_int.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
        (inv_nonneg.mpr (by linarith)))
    rw [Real.norm_of_nonneg (mul_nonneg (betaKernel_nonneg b p 1 hs.1.le hs.2.le)
      (intervalIntegral.integral_nonneg hs2_1 fun r hr ↦ mul_nonneg
        (Real.rpow_nonneg (hs2.trans_le hr.1).le _) (by linarith [hr.2])))]
    refine (mul_le_mul_of_nonneg_left hinner_le (betaKernel_nonneg b p 1 hs.1.le hs.2.le)).trans_eq
      ?_
    rw [betaKernel_def, show (1 + 2 : ℝ) / p = 3 / p by norm_num]
    calc s ^ (3 / p - 1) * (1 - s) ^ (b - 3 / p) * ((-q)⁻¹ * s ^ (2 * q))
        = (-q)⁻¹ * ((s ^ (3 / p - 1) * s ^ (2 * q)) * (1 - s) ^ (b - 3 / p)) := by ring
      _ = (-q)⁻¹ * (s ^ (3 / p + 2 * q - 1) * (1 - s) ^ (b + 1 - 3 / p - 1)) := by
          rw [← Real.rpow_add hs.1, show 3 / p - 1 + 2 * q = 3 / p + 2 * q - 1 by ring,
            show b - 3 / p = b + 1 - 3 / p - 1 by ring]
  · have hm : AEStronglyMeasurable (fun s : ℝ ↦ s * betaKernel b p 1 s / (1 - s) *
          ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (((continuousOn_id.mul (continuousOn_betaKernel b p 1)).div
        (continuousOn_const.sub continuousOn_id) fun _ hs ↦
          (sub_pos.mpr hs.2).ne').aestronglyMeasurable measurableSet_Ioo).mul
        (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ h₁ _ h₂ h12 ↦
          neg_le_neg (hanti₂ h₁ h₂ h12)).aestronglyMeasurable.neg).congr
          (Eventually.of_forall fun _ ↦ neg_neg _))
    refine ((integrableOn_Ioo_rpow_sub_one_se hu_pos (by linarith : 0 < b + 2 - 3 / p)).const_mul
      (2 * (1 / 2 - q)⁻¹)).mono' hm ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hs2_1 : s ^ 2 ≤ 1 := sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have h0mem : (0 : ℝ) ∉ uIcc (s ^ 2) 1 := fun h0 ↦ by
      rw [uIcc_of_le hs2_1] at h0; linarith [h0.1]
    have hc_l : ContinuousOn
        (fun r : ℝ ↦ r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ))) (uIcc (s ^ 2) 1) := by
      rw [uIcc_of_le hs2_1]
      exact ((continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
        Or.inl (hs2.trans_le hr.1).ne').mul (continuousOn_const.sub continuousOn_id)).mul
        (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)))
    have hc_r : ContinuousOn (fun r : ℝ ↦ 2 * (1 - s) ^ 2 * r ^ (q - 3 / 2)) (uIcc (s ^ 2) 1) := by
      rw [uIcc_of_le hs2_1]; exact continuousOn_const.mul (continuousOn_id.rpow_const
        fun r (hr : r ∈ Icc (s ^ 2) 1) ↦ Or.inl (hs2.trans_le hr.1).ne')
    have hinner_le : ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)) ≤
        2 * (1 / 2 - q)⁻¹ * (1 - s) ^ 2 * s ^ (2 * q - 1) := by
      have hm_int := intervalIntegral.integral_mono_on (μ := volume) hs2_1 hc_l.intervalIntegrable
        hc_r.intervalIntegrable fun r hr ↦ by
          have hr0 : 0 < r := hs2.trans_le hr.1
          have h1r_le : 1 - r ≤ 2 * (1 - s) := by nlinarith [hr.1, hs.2]
          have hsr_le : s ≤ r ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hs.1.le]; exact Real.sqrt_le_sqrt hr.1
          have hprod_le : (1 - r) * (1 - r ^ (1 / 2 : ℝ)) ≤ 2 * (1 - s) ^ 2 := by
            refine (mul_le_mul h1r_le (by linarith : 1 - r ^ (1 / 2 : ℝ) ≤ 1 - s)
              (sub_nonneg.mpr (Real.rpow_le_one hr0.le hr.2 (by norm_num)))
              (by linarith)).trans_eq ?_
            ring
          have hrpow_le : r ^ (p - 9 / 2) ≤ r ^ (q - 3 / 2) := by
            rw [show r ^ (p - 9 / 2) = r ^ (p - 3 - q) * r ^ (q - 3 / 2) by
              rw [← Real.rpow_add hr0]; congr 1; ring]
            exact mul_le_of_le_one_left (Real.rpow_nonneg hr0.le _)
              (Real.rpow_le_one hr0.le hr.2 (by linarith))
          calc r ^ (p - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ))
              = r ^ (p - 9 / 2) * ((1 - r) * (1 - r ^ (1 / 2 : ℝ))) := by ring
            _ ≤ r ^ (q - 3 / 2) * (2 * (1 - s) ^ 2) := mul_le_mul hrpow_le hprod_le
                (mul_nonneg (by linarith [hr.2])
                  (sub_nonneg.mpr (Real.rpow_le_one hr0.le hr.2 (by norm_num))))
                (Real.rpow_nonneg hr0.le _)
            _ = 2 * (1 - s) ^ 2 * r ^ (q - 3 / 2) := by ring
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0mem⟩),
        Real.one_rpow, show q - 3 / 2 + 1 = q - 1 / 2 by ring,
        show (s ^ 2) ^ (q - 1 / 2) = s ^ (2 * q - 1) by
          rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.1.le, Nat.cast_ofNat]
          congr 1; ring] at hm_int
      have hden_pos : 0 < 1 / 2 - q := by linarith
      have hdiv_le : (1 - s ^ (2 * q - 1)) / (q - 1 / 2) ≤ (1 / 2 - q)⁻¹ * s ^ (2 * q - 1) := by
        rw [show q - 1 / 2 = -(1 / 2 - q) by ring, div_neg, ← neg_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hden_pos.le)
      refine (hm_int.trans (mul_le_mul_of_nonneg_left hdiv_le (by positivity))).trans_eq ?_
      ring
    have houter_nn : 0 ≤ s * betaKernel b p 1 s / (1 - s) :=
      div_nonneg (mul_nonneg hs.1.le (betaKernel_nonneg b p 1 hs.1.le hs.2.le)) h1s.le
    rw [Real.norm_of_nonneg (mul_nonneg houter_nn (intervalIntegral.integral_nonneg hs2_1
      fun r hr ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hs2.trans_le hr.1).le _)
        (by linarith [hr.2]))
        (sub_nonneg.mpr (Real.rpow_le_one (hs2.trans_le hr.1).le hr.2 (by norm_num)))))]
    refine (mul_le_mul_of_nonneg_left hinner_le houter_nn).trans_eq ?_
    rw [betaKernel_def, show (1 + 2 : ℝ) / p = 3 / p by norm_num]
    have hs_eq : s * (s ^ (3 / p - 1) * s ^ (2 * q - 1)) = s ^ (3 / p + 2 * q - 1) := by
      rw [← Real.rpow_add hs.1]; conv_lhs => lhs; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs.1]; congr 1; ring
    have h1s_eq : (1 - s) ^ (b - 3 / p) / (1 - s) * (1 - s) ^ 2 =
        (1 - s) ^ (b + 2 - 3 / p - 1) := by
      rw [div_eq_mul_inv, mul_assoc, show (1 - s)⁻¹ * (1 - s) ^ 2 = 1 - s by field_simp [h1s.ne'],
        ← Real.rpow_add_one h1s.ne']; congr 1; ring
    calc s * (s ^ (3 / p - 1) * (1 - s) ^ (b - 3 / p)) / (1 - s) *
            (2 * (1 / 2 - q)⁻¹ * (1 - s) ^ 2 * s ^ (2 * q - 1))
        = 2 * (1 / 2 - q)⁻¹ * ((s * (s ^ (3 / p - 1) * s ^ (2 * q - 1))) *
            ((1 - s) ^ (b - 3 / p) / (1 - s) * (1 - s) ^ 2)) := by ring
      _ = _ := by rw [hs_eq, h1s_eq]

/-- Integrability of the first outer `α = 1` integral on `(0, 1)` forces `1 < p` under
`[Fact (1 ≤ p)]` (at `p = 1`, the integrand grows at least like `s ^ (-2)` near `0`). -/
theorem one_lt_of_integrableOn_prop_3_10 {b p : ℝ} [Fact (1 ≤ p)]
    (hInt₁ : IntegrableOn
      (fun s : ℝ ↦ betaKernel b p 1 s * ∫ r in (s ^ 2 : ℝ)..1, r ^ (p - 4) * (1 - r))
      (Ioo (0 : ℝ) 1) volume) : 1 < p := by
  refine lt_of_le_of_ne (Fact.out : 1 ≤ p) fun hp1 ↦ ?_
  subst hp1
  let c_b : ℝ := min 1 ((3 / 4 : ℝ) ^ (b - 3))
  have hcb_pos : 0 < c_b := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  refine not_integrableOn_Ioo_of_rpow_le (δ := 1 / 4) (c := c_b * (9 / 256)) (γ := -2)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (fun s hs ↦ ?_) hInt₁
  have hs1 : s < 1 := by linarith [hs.2]
  have h1s_bd : c_b ≤ (1 - s) ^ (b - 3) := by
    rcases le_or_gt 0 (b - 3) with hexp | hexp
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) (by linarith [hs.2]) hexp)
    · exact (min_le_left _ _).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith [hs.1]) hexp.le)
  have hbk : c_b * s ^ (2 : ℝ) ≤ betaKernel b 1 1 s := by
    rw [betaKernel_def, show (1 + 2 : ℝ) / 1 - 1 = 2 by norm_num,
      show b - (1 + 2 : ℝ) / 1 = b - 3 by norm_num, mul_comm c_b]
    exact mul_le_mul_of_nonneg_left h1s_bd (Real.rpow_nonneg hs.1.le _)
  have hinner := lower_bound_inner_sq_one (γ := -3) (c₀ := 3 / 4) (w := fun r ↦ 1 - r) hs
    (by norm_num) (by norm_num) (continuousOn_const.sub continuousOn_id)
    (fun _ hr ↦ by linarith [hr.2]) (fun _ hr ↦ by linarith [hr.2])
  rw [show (3 : ℝ) * (3 / 4) * (4 : ℝ) ^ (-3 : ℝ) = 9 / 256 by
    rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num, show (2 : ℝ) * (-3 + 1) = -4 by norm_num,
    show (-3 : ℝ) = (1 : ℝ) - 4 by norm_num] at hinner
  calc (c_b * (9 / 256)) * s ^ (-2 : ℝ)
      = (c_b * s ^ (2 : ℝ)) * ((9 / 256) * s ^ (-4 : ℝ)) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hs.1]; norm_num
    _ ≤ betaKernel b 1 1 s * ∫ r in (s ^ 2 : ℝ)..1, r ^ ((1 : ℝ) - 4) * (1 - r) :=
        mul_le_mul hbk hinner (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _))
          (betaKernel_nonneg b 1 1 hs.1.le hs1.le)

/-- Outer-integral divergence witness for the refined `α = 1` criterion: at `b = 1` and `p = 2`,
the algebraic parameter inequalities hold, yet both outer integrals fail to be integrable on
`(0, 1)`. -/
theorem prop_3_10_divergent_witness :
    (0 : ℝ) ≤ 1 ∧ (3 : ℝ) / ((1 : ℝ) + 1) < 2 ∧ (1 : ℝ) < 3 / (2 : ℝ) ∧
      (2 : ℝ) < (11 + Real.sqrt 97) / 4 ∧
      ¬ IntegrableOn
        (fun s : ℝ ↦ betaKernel 1 2 1 s * ∫ r in (s ^ 2 : ℝ)..1, r ^ ((2 : ℝ) - 4) * (1 - r))
        (Ioo (0 : ℝ) 1) volume ∧
      ¬ IntegrableOn
        (fun s : ℝ ↦ s * betaKernel 1 2 1 s / (1 - s) *
          ∫ r in (s ^ 2 : ℝ)..1, r ^ ((2 : ℝ) - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)))
        (Ioo (0 : ℝ) 1) volume := by
  refine ⟨zero_le_one, by norm_num, by norm_num,
    by linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (9 : ℝ) ^ 2 < 97)], ?_, ?_⟩
  · intro hInt
    refine thm_3_4_iii_divergent_witness.2.2.2 (hInt.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo)
    dsimp only; rw [intervalIntegral.integral_of_le (sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le),
      integral_Ioc_eq_integral_Ioo]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      rw [Real.rpow_one, show (2 : ℝ) - 4 = (2 : ℝ) - 1 - 3 by norm_num]; ring
  · refine not_integrableOn_Ioo_of_rpow_le (δ := 1 / 4) (c := 9 / 256) (γ := -3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun s hs ↦ ?_
    have hs1 : s < 1 := by linarith [hs.2]
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have houter : s ^ (3 / 2 : ℝ) ≤ s * betaKernel 1 2 1 s / (1 - s) := by
      rw [betaKernel_def, show (1 + 2 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
        show (1 : ℝ) - (1 + 2) / 2 = -1 / 2 by norm_num,
        show s * (s ^ (1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ)) / (1 - s) =
          s ^ (3 / 2 : ℝ) * ((1 - s) ^ (-1 / 2 : ℝ) / (1 - s)) by
          rw [← mul_assoc, ← Real.rpow_one_add' hs.1.le (by norm_num)]; norm_num; ring]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hs.1.le _) ((one_le_div h1s).mpr
        ((by linarith [hs.1] : 1 - s ≤ 1).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1s (by linarith [hs.1]) (by norm_num))))
    have hinner := lower_bound_inner_sq_one (γ := -5 / 2) (c₀ := 3 / 8)
      (w := fun r ↦ (1 - r) * (1 - r ^ (1 / 2 : ℝ))) hs (by norm_num) (by norm_num)
      ((continuousOn_const.sub continuousOn_id).mul
        (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))))
      (fun r hr ↦ mul_nonneg (by linarith [hr.2]) (sub_nonneg.mpr
        (Real.rpow_le_one (by nlinarith [hs.1, hr.1]) hr.2 (by norm_num))))
      (fun r hr ↦ by
        have hr_le : r ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
          rw [← Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt hr.2
        nlinarith [hr.2])
    rw [show (3 : ℝ) * (3 / 8) * (4 : ℝ) ^ (-5 / 2 : ℝ) = 9 / 256 by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        show (2 : ℝ) * (-5 / 2) = -(5 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]; norm_num,
      show (2 : ℝ) * (-5 / 2 + 1) = -3 by norm_num,
      intervalIntegral.integral_congr fun r _ ↦ show
        r ^ (-5 / 2 : ℝ) * ((1 - r) * (1 - r ^ (1 / 2 : ℝ))) =
          r ^ ((2 : ℝ) - 9 / 2) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)) by
        rw [show (2 : ℝ) - 9 / 2 = -5 / 2 by norm_num]; ring] at hinner
    calc (9 / 256 : ℝ) * s ^ (-3 / 2 : ℝ) = s ^ (3 / 2 : ℝ) * ((9 / 256) * s ^ (-3 : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hs.1]; norm_num
      _ ≤ _ := mul_le_mul houter hinner (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _))
            (div_nonneg (mul_nonneg hs.1.le (betaKernel_nonneg 1 2 1 hs.1.le hs1.le)) h1s.le)

/-- Divergence witness for the printed `α = 0` refined criterion: at `b = 1` and `p = 3 / 2`,
all printed parameter inequalities hold, the first outer integral diverges on `(0, 1)`, while the
second outer integral converges to a strictly positive value. -/
theorem prop_3_11_divergent_first_integral :
    (0 : ℝ) ≤ 1 ∧ (1 : ℝ) < 3 / 2 ∧ (2 : ℝ) / ((1 : ℝ) + 1) < 3 / 2 ∧
      (3 / 2 : ℝ) < 2 / (1 : ℝ) ∧ (3 / 2 : ℝ) < 2 + Real.sqrt 3 ∧
      ¬ IntegrableOn
        (fun s : ℝ ↦
          betaKernel 1 (3 / 2) 0 s * ∫ r in (s ^ 2 : ℝ)..1, r ^ ((3 / 2 : ℝ) - 4) * (1 - r))
        (Ioo (0 : ℝ) 1) volume ∧
      IntegrableOn
        (fun s : ℝ ↦ s * betaKernel 1 (3 / 2) 0 s / (1 - s) *
          ∫ r in (s ^ 2 : ℝ)..1,
            r ^ ((3 / 2 : ℝ) - 2 / (3 / 2)) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)))
        (Ioo (0 : ℝ) 1) volume ∧
      0 < (∫ s in (0 : ℝ)..1, s * betaKernel 1 (3 / 2) 0 s / (1 - s) *
        ∫ r in (s ^ 2 : ℝ)..1,
          r ^ ((3 / 2 : ℝ) - 2 / (3 / 2)) * (1 - r) * (1 - r ^ (1 / 2 : ℝ))) := by
  let F₁ : ℝ → ℝ := fun s ↦
    betaKernel 1 (3 / 2) 0 s * ∫ r in (s ^ 2 : ℝ)..1, r ^ ((3 / 2 : ℝ) - 4) * (1 - r)
  let h₂ : ℝ → ℝ := fun r ↦ r ^ ((3 / 2 : ℝ) - 2 / (3 / 2)) * (1 - r) * (1 - r ^ (1 / 2 : ℝ))
  let F₂ : ℝ → ℝ := fun s ↦ s * betaKernel 1 (3 / 2) 0 s / (1 - s) * ∫ r in (s ^ 2 : ℝ)..1, h₂ r
  have hnot₁ : ¬ IntegrableOn F₁ (Ioo (0 : ℝ) 1) volume := by
    refine not_integrableOn_Ioo_of_rpow_le (δ := 1 / 4) (c := 9 / 128) (γ := -8 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun s hs ↦ ?_
    have hs1 : s < 1 := by linarith [hs.2]
    have hbk : s ^ (1 / 3 : ℝ) ≤ betaKernel 1 (3 / 2) 0 s := by
      rw [betaKernel_def, show (0 + 2 : ℝ) / (3 / 2) - 1 = 1 / 3 by norm_num,
        show (1 : ℝ) - (0 + 2) / (3 / 2) = -1 / 3 by norm_num]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hs.1.le _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hs1) (by linarith [hs.1])
          (by norm_num))
    have hinner := lower_bound_inner_sq_one (γ := -5 / 2) (c₀ := 3 / 4) (w := fun r ↦ 1 - r) hs
      (by norm_num) (by norm_num) (continuousOn_const.sub continuousOn_id)
      (fun _ hr ↦ by linarith [hr.2]) (fun _ hr ↦ by linarith [hr.2])
    rw [show (3 : ℝ) * (3 / 4) * (4 : ℝ) ^ (-5 / 2 : ℝ) = 9 / 128 by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        show (2 : ℝ) * (-5 / 2) = -(5 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]; norm_num,
      show (2 : ℝ) * (-5 / 2 + 1) = -3 by norm_num,
      show (-5 / 2 : ℝ) = (3 / 2 : ℝ) - 4 by norm_num] at hinner
    calc (9 / 128 : ℝ) * s ^ (-8 / 3 : ℝ) = s ^ (1 / 3 : ℝ) * ((9 / 128) * s ^ (-3 : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hs.1]; norm_num
      _ ≤ F₁ s := mul_le_mul hbk hinner (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _))
            (betaKernel_nonneg 1 (3 / 2) 0 hs.1.le hs1.le)
  have hh₂_cont : Continuous h₂ :=
    ((Real.continuous_rpow_const (by norm_num)).mul (continuous_const.sub continuous_id)).mul
      (continuous_const.sub (Real.continuous_rpow_const (by norm_num)))
  have hh₂_nn : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ h₂ r := fun r hr ↦ mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hr.1 _) (sub_nonneg.mpr hr.2))
    (sub_nonneg.mpr (Real.rpow_le_one hr.1 hr.2 (by norm_num)))
  have hanti₂ : AntitoneOn (fun s : ℝ ↦ ∫ r in (s ^ 2 : ℝ)..1, h₂ r) (Ioo (0 : ℝ) 1) :=
    fun s₁ hs₁ s₂ hs₂ h12 ↦ by
      have hs12 : s₁ ^ 2 ≤ s₂ ^ 2 := by nlinarith [hs₁.1]
      have hs₂1 : s₂ ^ 2 ≤ 1 := sq_le_one_iff₀ hs₂.1.le |>.mpr hs₂.2.le
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hh₂_cont.intervalIntegrable (μ := volume) (s₁ ^ 2) (s₂ ^ 2))
        (hh₂_cont.intervalIntegrable (μ := volume) (s₂ ^ 2) 1),
        intervalIntegral.integral_nonneg (μ := volume) hs12 fun r hr ↦
          hh₂_nn r ⟨(sq_nonneg s₁).trans hr.1, hr.2.trans hs₂1⟩]
  have hint₂ : IntegrableOn F₂ (Ioo (0 : ℝ) 1) volume := by
    have hm : AEStronglyMeasurable F₂ (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (((continuousOn_id.mul (continuousOn_betaKernel 1 (3 / 2) 0)).div
        (continuousOn_const.sub continuousOn_id) fun _ hs ↦
          (sub_pos.mpr hs.2).ne').aestronglyMeasurable measurableSet_Ioo).mul
        (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ h₁ _ h₂ h12 ↦
          neg_le_neg (hanti₂ h₁ h₂ h12)).aestronglyMeasurable.neg).congr
          (Eventually.of_forall fun _ ↦ neg_neg _))
    refine (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono' hm
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hs2_1 : s ^ 2 ≤ 1 := sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hs.1.le
      (betaKernel_nonneg 1 (3 / 2) 0 hs.1.le hs.2.le)) h1s.le)
      (intervalIntegral.integral_nonneg hs2_1 fun r hr ↦
        hh₂_nn r ⟨(sq_nonneg s).trans hr.1, hr.2⟩))]
    have hin_le : ∫ r in (s ^ 2 : ℝ)..1, h₂ r ≤ 2 * (1 - s) ^ 2 := by
      have hm_in := intervalIntegral.integral_mono_on (μ := volume) hs2_1
        (hh₂_cont.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const fun r hr ↦ by
          have hr0 : 0 ≤ r := (sq_nonneg s).trans hr.1
          have hsr : s ≤ r ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hs.1.le]; exact Real.sqrt_le_sqrt hr.1
          calc h₂ r ≤ 1 * (2 * (1 - s)) * (1 - s) :=
                mul_le_mul (mul_le_mul (Real.rpow_le_one hr0 hr.2 (by norm_num))
                  (by nlinarith [hr.1, hs.2]) (by linarith [hr.2]) zero_le_one) (by linarith)
                  (sub_nonneg.mpr (Real.rpow_le_one hr0 hr.2 (by norm_num))) (by linarith)
            _ = 2 * (1 - s) ^ 2 := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm_in
      exact hm_in.trans (mul_le_of_le_one_left (by positivity) (by nlinarith [hs.1]))
    refine (mul_le_mul_of_nonneg_left hin_le (div_nonneg (mul_nonneg hs.1.le
      (betaKernel_nonneg 1 (3 / 2) 0 hs.1.le hs.2.le)) h1s.le)).trans ?_
    rw [betaKernel_def, show (0 + 2 : ℝ) / (3 / 2) - 1 = 1 / 3 by norm_num,
      show (1 : ℝ) - (0 + 2) / (3 / 2) = -1 / 3 by norm_num]
    have hs_p : s * s ^ (1 / 3 : ℝ) = s ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' hs.1.le (by norm_num)]; norm_num
    have h1s_p : (1 - s) ^ (-1 / 3 : ℝ) / (1 - s) * (1 - s) ^ 2 = (1 - s) ^ (2 / 3 : ℝ) := by
      rw [div_eq_mul_inv, mul_assoc, show (1 - s)⁻¹ * (1 - s) ^ 2 = 1 - s by field_simp [h1s.ne'],
        ← Real.rpow_add_one h1s.ne']; norm_num
    rw [show s * (s ^ (1 / 3 : ℝ) * (1 - s) ^ (-1 / 3 : ℝ)) / (1 - s) * (2 * (1 - s) ^ 2) =
        2 * ((s * s ^ (1 / 3 : ℝ)) * ((1 - s) ^ (-1 / 3 : ℝ) / (1 - s) * (1 - s) ^ 2)) by ring,
      hs_p, h1s_p]
    exact mul_le_of_le_one_right zero_le_two ((mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le _)
      (Real.rpow_le_one h1s.le (by linarith [hs.1]) (by norm_num))).trans
      (Real.rpow_le_one hs.1.le hs.2.le (by norm_num)))
  have hpos₂ : 0 < ∫ s in (0 : ℝ)..1, F₂ s := by
    rw [← integral_Ioo_zero_one_eq_se]
    have hsub : ∫ s in Ioo (1 / 4 : ℝ) (1 / 2), F₂ s ≤ ∫ s in Ioo (0 : ℝ) 1, F₂ s :=
      setIntegral_mono_set hint₂ ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        mul_nonneg (div_nonneg (mul_nonneg hs.1.le (betaKernel_nonneg 1 (3 / 2) 0 hs.1.le hs.2.le))
          (sub_pos.mpr hs.2).le) (intervalIntegral.integral_nonneg
          (sq_le_one_iff₀ hs.1.le |>.mpr hs.2.le) fun r hr ↦ hh₂_nn r ⟨(sq_nonneg s).trans hr.1,
            hr.2⟩)) (Eventually.of_forall (Ioo_subset_Ioo (by norm_num) (by norm_num)))
    have hlb : ∀ s ∈ Ioo (1 / 4 : ℝ) (1 / 2), (1 / 2048 : ℝ) ≤ F₂ s := fun s hs ↦ by
      have hs2_q : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
      have hin_lb : (1 / 128 : ℝ) ≤ ∫ r in (s ^ 2 : ℝ)..1, h₂ r := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hh₂_cont.intervalIntegrable (μ := volume) (s ^ 2) (1 / 4))
          (hh₂_cont.intervalIntegrable (μ := volume) (1 / 4) 1)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hh₂_cont.intervalIntegrable (μ := volume) (1 / 4) (1 / 2))
          (hh₂_cont.intervalIntegrable (μ := volume) (1 / 2) 1)
        have hnn_a : 0 ≤ ∫ r in (s ^ 2)..(1 / 4 : ℝ), h₂ r :=
          intervalIntegral.integral_nonneg hs2_q fun r hr ↦
            hh₂_nn r ⟨(sq_nonneg s).trans hr.1, by linarith [hr.2]⟩
        have hnn_c : 0 ≤ ∫ r in (1 / 2 : ℝ)..1, h₂ r :=
          intervalIntegral.integral_nonneg (by norm_num) fun r hr ↦
            hh₂_nn r ⟨by linarith [hr.1], hr.2⟩
        have hmid : (1 / 128 : ℝ) ≤ ∫ r in (1 / 4 : ℝ)..(1 / 2), h₂ r := by
          have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
            (intervalIntegrable_const (c := (1 / 32 : ℝ)))
            (hh₂_cont.intervalIntegrable (1 / 4) (1 / 2)) fun r hr ↦ by
              have hrp : (1 / 4 : ℝ) ≤ r ^ ((3 / 2 : ℝ) - 2 / (3 / 2)) :=
                (by norm_num : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 : ℝ)).trans
                  ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
                    (by norm_num : (3 / 2 : ℝ) - 2 / (3 / 2) ≤ 1)).trans
                    (Real.rpow_le_rpow (by norm_num) hr.1 (by norm_num)))
              have hr_sqrt : r ^ (1 / 2 : ℝ) ≤ 3 / 4 := by
                rw [← Real.sqrt_eq_rpow, show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by
                  rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
                exact Real.sqrt_le_sqrt (by linarith [hr.2])
              calc (1 / 32 : ℝ) = (1 / 4) * (1 / 2) * (1 / 4) := by norm_num
                _ ≤ h₂ r := mul_le_mul (mul_le_mul hrp (by linarith [hr.2]) (by norm_num)
                    (Real.rpow_nonneg (by linarith [hr.1]) _)) (by linarith) (by norm_num)
                    (mul_nonneg (Real.rpow_nonneg (by linarith [hr.1]) _) (by linarith [hr.2]))
          rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
        linarith
      have hout_lb : (1 / 16 : ℝ) ≤ s * betaKernel 1 (3 / 2) 0 s / (1 - s) := by
        have h1s : 0 < 1 - s := by linarith [hs.2]
        rw [betaKernel_def, show (0 + 2 : ℝ) / (3 / 2) - 1 = 1 / 3 by norm_num,
          show (1 : ℝ) - (0 + 2) / (3 / 2) = -1 / 3 by norm_num]
        have hs_p : (1 / 16 : ℝ) ≤ s * s ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_one_add' (by linarith [hs.1] : 0 ≤ s) (by norm_num)]
          exact (by norm_num : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ)).trans_le
            ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)).trans
              (Real.rpow_le_rpow (by norm_num) hs.1.le (by norm_num)))
        have h1s_p : 1 ≤ (1 - s) ^ (-1 / 3 : ℝ) / (1 - s) :=
          (one_le_div h1s).mpr ((by linarith [hs.1] : 1 - s ≤ 1).trans
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1s (by linarith [hs.1]) (by norm_num)))
        calc (1 / 16 : ℝ) = (1 / 16) * 1 := by ring
          _ ≤ (s * s ^ (1 / 3 : ℝ)) * ((1 - s) ^ (-1 / 3 : ℝ) / (1 - s)) :=
              mul_le_mul hs_p h1s_p zero_le_one (by positivity)
          _ = s * (s ^ (1 / 3 : ℝ) * (1 - s) ^ (-1 / 3 : ℝ)) / (1 - s) := by ring
      calc (1 / 2048 : ℝ) = (1 / 16) * (1 / 128) := by norm_num
        _ ≤ F₂ s := mul_le_mul hout_lb hin_lb (by norm_num) (div_nonneg (mul_nonneg
            (by linarith [hs.1]) (betaKernel_nonneg 1 (3 / 2) 0 (by linarith [hs.1])
              (by linarith [hs.2]))) (by linarith [hs.2]))
    have hconst_le := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hint₂.mono_set (Ioo_subset_Ioo (by norm_num) (by norm_num))) measurableSet_Ioo hlb
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul] at hconst_le
    linarith
  refine ⟨zero_le_one, by norm_num, by norm_num, by norm_num,
    by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)],
    hnot₁, hint₂, hpos₂⟩

/-- Convergent-parameter counterexample to the copy-pasted `(1 - r)` slice inequality for
`α = 0`: at `(b, p) = (0, 3)`, both outer integrals of Proposition 3.2 converge (`IntegrableOn`
on `(0, 1)`), yet at `s = 1 / 2` and `f = monomial 3 0 6`, the slice norm strictly exceeds the
`r ^ (p - 4) * (1 - r)` integral upper bound copied from `α = 1`. -/
theorem prop_3_11_convergent_slice_counterexample :
    (0 : ℝ) ≤ 0 ∧ (1 : ℝ) < 3 ∧ (2 : ℝ) / ((0 : ℝ) + 1) < 3 ∧
      (3 : ℝ) < 2 + Real.sqrt 3 ∧
      IntegrableOn
        (fun s : ℝ ↦
          betaKernel 0 3 0 s * ∫ r in Ioo (s ^ 2) 1, r ^ ((3 : ℝ) - 4) * (1 - r))
        (Ioo (0 : ℝ) 1) volume ∧
      IntegrableOn
        (fun s : ℝ ↦ s * betaKernel 0 3 0 s / (1 - s) *
          ∫ r in Ioo (s ^ 2) 1,
            r ^ ((3 : ℝ) - 2 / (3 : ℝ)) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)))
        (Ioo (0 : ℝ) 1) volume ∧
      let f : DiskWeightedBergmanSpace 3 0 := DiskWeightedBergmanSpace.monomial 3 0 6
      let hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      betaKernel 0 3 0 (1 / 2) ^ (3 : ℝ) *
          ∫ r in Ioo ((1 / 2 : ℝ) ^ 2) 1, radialCircleMean 3 f r * r ^ ((3 : ℝ) - 4) * (1 - r) <
        weightedBergmanNorm 3 0 (genHilbertSliceCLM 0 3 0 hs f) ^ (3 : ℝ) := by
  have h1s : IntegrableOn (fun s : ℝ ↦ s ^ (-1 / 3 : ℝ) * (1 - s) ^ (-2 / 3 : ℝ))
      (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_Ioo_rpow_sub_one_se (u := 2 / 3) (v := 1 / 3) (by norm_num)
      (by norm_num)).congr_fun (fun s _ ↦ by norm_num) measurableSet_Ioo
  have hbk_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
      betaKernel 0 3 0 s = s ^ (-1 / 3 : ℝ) * (1 - s) ^ (-2 / 3 : ℝ) := fun s _ ↦ by
    rw [betaKernel_def]; norm_num
  have hInt₁ : IntegrableOn
      (fun s : ℝ ↦ betaKernel 0 3 0 s * ∫ r in Ioo (s ^ 2) 1, r ^ ((3 : ℝ) - 4) * (1 - r))
      (Ioo (0 : ℝ) 1) volume := by
    have hh1 : Continuous (fun r : ℝ ↦ (1 - r : ℝ)) := continuous_const.sub continuous_id
    have hanti : AntitoneOn
        (fun s : ℝ ↦ ∫ r in Ioo (s ^ 2) 1, r ^ ((3 : ℝ) - 4) * (1 - r)) (Ioo (0 : ℝ) 1) :=
      fun s₁ hs₁ s₂ hs₂ h12 ↦ setIntegral_mono_set
        (((continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s₁ ^ 2) 1) ↦
          Or.inl ((sq_pos_of_pos hs₁.1).trans_le hr.1).ne').mul
          hh1.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ mul_nonneg
          (Real.rpow_nonneg ((sq_pos_of_pos hs₁.1).trans hr.1).le _) (sub_pos.mpr hr.2).le)
        (Eventually.of_forall (Ioo_subset_Ioo_left (by nlinarith [hs₁.1])))
    have hm : AEStronglyMeasurable
        (fun s : ℝ ↦ betaKernel 0 3 0 s * ∫ r in Ioo (s ^ 2) 1, r ^ ((3 : ℝ) - 4) * (1 - r))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((continuousOn_betaKernel 0 3 0).aestronglyMeasurable measurableSet_Ioo).mul
        (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ h₁ _ h₂ h12 ↦
          neg_le_neg (hanti h₁ h₂ h12)).aestronglyMeasurable.neg).congr
          (Eventually.of_forall fun _ ↦ neg_neg _))
    have hlog_int : IntegrableOn (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-2 / 3 : ℝ))
        (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_Ioo_rpow_sub_one_se (u := 1 / 2) (v := 1 / 3) (by norm_num)
        (by norm_num)).congr_fun (fun s _ ↦ by norm_num) measurableSet_Ioo
    refine (hlog_int.const_mul (12 : ℝ)).mono' hm ((ae_restrict_mem measurableSet_Ioo).mono
      fun s hs ↦ ?_)
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hs2_lt : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have hhi : IntegrableOn (fun r : ℝ ↦ r ^ ((3 : ℝ) - 4) * (1 - r)) (Ioo (s ^ 2) 1) volume :=
      ((continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
        Or.inl (hs2.trans_le hr.1).ne').mul hh1.continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hnn : 0 ≤ ∫ r in Ioo (s ^ 2) 1, r ^ ((3 : ℝ) - 4) * (1 - r) :=
      setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (hs2.trans hr.1).le _) (sub_pos.mpr hr.2).le
    rw [Real.norm_of_nonneg (mul_nonneg (betaKernel_nonneg 0 3 0 hs.1.le hs.2.le) hnn),
      hbk_eq s hs]
    have hin_le : ∫ r in Ioo (s ^ 2) 1, r ^ ((3 : ℝ) - 4) * (1 - r) ≤ 12 * s ^ (-1 / 6 : ℝ) := by
      have hsub_int : IntegrableOn (fun r : ℝ ↦ r ^ (-13 / 12 : ℝ)) (Ioo (s ^ 2) 1) volume :=
        (continuousOn_id.rpow_const fun r (hr : r ∈ Icc (s ^ 2) 1) ↦
          Or.inl (hs2.trans_le hr.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h1 : ∫ r in Ioo (s ^ 2) 1, r ^ ((3 : ℝ) - 4) * (1 - r) ≤
          ∫ r in Ioo (s ^ 2) 1, r ^ (-13 / 12 : ℝ) := by
        refine setIntegral_mono_on hhi hsub_int measurableSet_Ioo fun r hr ↦ ?_
        have hr0 : 0 < r := hs2.trans hr.1
        have hr_le : r ^ (-1 : ℝ) ≤ r ^ (-13 / 12 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr0 hr.2.le (by norm_num)
        calc r ^ ((3 : ℝ) - 4) * (1 - r) ≤ r ^ (-1 : ℝ) * 1 := by
              rw [show (3 : ℝ) - 4 = -1 by norm_num]
              exact mul_le_mul_of_nonneg_left (by linarith [hr.1, hs2])
                (Real.rpow_nonneg hr0.le _)
          _ ≤ r ^ (-13 / 12 : ℝ) := by simpa using hr_le
      have heval : ∫ r in Ioo (s ^ 2) 1, r ^ (-13 / 12 : ℝ) = 12 * s ^ (-1 / 6 : ℝ) - 12 := by
        have h0mem : (0 : ℝ) ∉ uIcc (s ^ 2) 1 := fun h0 ↦ by
          rw [uIcc_of_le hs2_lt.le] at h0; linarith [h0.1]
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs2_lt.le,
          integral_rpow (Or.inr ⟨by norm_num, h0mem⟩),
          show (-13 / 12 : ℝ) + 1 = -1 / 12 by norm_num, Real.one_rpow,
          ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.1.le,
          show ((2 : ℕ) : ℝ) * (-1 / 12 : ℝ) = -1 / 6 by norm_num]
        ring
      linarith [h1, heval]
    have hmul := mul_le_mul_of_nonneg_left hin_le
      (mul_nonneg (Real.rpow_nonneg hs.1.le (-1 / 3 : ℝ))
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le (-2 / 3 : ℝ)))
    refine hmul.trans_eq ?_
    rw [show s ^ (-1 / 3 : ℝ) * (1 - s) ^ (-2 / 3 : ℝ) * (12 * s ^ (-1 / 6 : ℝ)) =
        12 * ((s ^ (-1 / 3 : ℝ) * s ^ (-1 / 6 : ℝ)) * (1 - s) ^ (-2 / 3 : ℝ)) by ring,
      ← Real.rpow_add hs.1, show (-1 / 3 : ℝ) + -1 / 6 = -1 / 2 by norm_num]
  have hInt₂ : IntegrableOn
      (fun s : ℝ ↦ s * betaKernel 0 3 0 s / (1 - s) *
        ∫ r in Ioo (s ^ 2) 1, r ^ ((3 : ℝ) - 2 / (3 : ℝ)) * (1 - r) * (1 - r ^ (1 / 2 : ℝ)))
      (Ioo (0 : ℝ) 1) volume := by
    let h₂ : ℝ → ℝ := fun r ↦ r ^ ((3 : ℝ) - 2 / (3 : ℝ)) * (1 - r) * (1 - r ^ (1 / 2 : ℝ))
    have hh₂_cont : Continuous h₂ :=
      ((Real.continuous_rpow_const (by norm_num)).mul (continuous_const.sub continuous_id)).mul
        (continuous_const.sub (Real.continuous_rpow_const (by norm_num)))
    have hh₂_nn : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ h₂ r := fun r hr ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hr.1 _) (sub_nonneg.mpr hr.2))
      (sub_nonneg.mpr (Real.rpow_le_one hr.1 hr.2 (by norm_num)))
    have hanti : AntitoneOn (fun s : ℝ ↦ ∫ r in Ioo (s ^ 2) 1, h₂ r) (Ioo (0 : ℝ) 1) :=
      fun s₁ hs₁ s₂ hs₂ h12 ↦ setIntegral_mono_set
        (hh₂_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          hh₂_nn r ⟨(sq_nonneg s₁).trans hr.1.le, hr.2.le⟩)
        (Eventually.of_forall (Ioo_subset_Ioo_left (by nlinarith [hs₁.1])))
    have hm : AEStronglyMeasurable
        (fun s : ℝ ↦ s * betaKernel 0 3 0 s / (1 - s) * ∫ r in Ioo (s ^ 2) 1, h₂ r)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (((continuousOn_id.mul (continuousOn_betaKernel 0 3 0)).div
        (continuousOn_const.sub continuousOn_id) fun _ hs ↦
          (sub_pos.mpr hs.2).ne').aestronglyMeasurable measurableSet_Ioo).mul
        (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ h₁ _ h₂ h12 ↦
          neg_le_neg (hanti h₁ h₂ h12)).aestronglyMeasurable.neg).congr
          (Eventually.of_forall fun _ ↦ neg_neg _))
    refine (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono' hm
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hs2_lt : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have hin_nn : 0 ≤ ∫ r in Ioo (s ^ 2) 1, h₂ r := setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      hh₂_nn r ⟨(sq_nonneg s).trans hr.1.le, hr.2.le⟩
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hs.1.le
      (betaKernel_nonneg 0 3 0 hs.1.le hs.2.le)) h1s.le) hin_nn)]
    have hin_le : ∫ r in Ioo (s ^ 2) 1, h₂ r ≤ 2 * (1 - s) ^ 2 := by
      have hm_in := setIntegral_mono_on
        (hh₂_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (integrableOn_const (C := 2 * (1 - s) ^ 2) (s := Ioo (s ^ 2) 1) (μ := volume)
          (hs := measure_Ioo_lt_top.ne))
        measurableSet_Ioo fun r hr ↦ by
          have hr0 : 0 ≤ r := (sq_nonneg s).trans hr.1.le
          have hsr : s ≤ r ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hs.1.le]; exact Real.sqrt_le_sqrt hr.1.le
          calc h₂ r ≤ 1 * (2 * (1 - s)) * (1 - s) :=
                mul_le_mul (mul_le_mul (Real.rpow_le_one hr0 hr.2.le (by norm_num))
                  (by nlinarith [hr.1, hs.2]) (by linarith [hr.2]) zero_le_one) (by linarith)
                  (sub_nonneg.mpr (Real.rpow_le_one hr0 hr.2.le (by norm_num))) (by linarith)
            _ = 2 * (1 - s) ^ 2 := by ring
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
        smul_eq_mul] at hm_in
      exact hm_in.trans (mul_le_of_le_one_left (by positivity) (by nlinarith [hs.1]))
    refine (mul_le_mul_of_nonneg_left hin_le (div_nonneg (mul_nonneg hs.1.le
      (betaKernel_nonneg 0 3 0 hs.1.le hs.2.le)) h1s.le)).trans ?_
    rw [hbk_eq s hs]
    have hs_p : s * s ^ (-1 / 3 : ℝ) = s ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' hs.1.le (by norm_num)]; norm_num
    have h1s_p : (1 - s) ^ (-2 / 3 : ℝ) / (1 - s) * (1 - s) ^ 2 = (1 - s) ^ (1 / 3 : ℝ) := by
      rw [div_eq_mul_inv, mul_assoc, show (1 - s)⁻¹ * (1 - s) ^ 2 = 1 - s by field_simp [h1s.ne'],
        ← Real.rpow_add_one h1s.ne']; norm_num
    rw [show s * (s ^ (-1 / 3 : ℝ) * (1 - s) ^ (-2 / 3 : ℝ)) / (1 - s) * (2 * (1 - s) ^ 2) =
        2 * ((s * s ^ (-1 / 3 : ℝ)) * ((1 - s) ^ (-2 / 3 : ℝ) / (1 - s) * (1 - s) ^ 2)) by ring,
      hs_p, h1s_p]
    exact mul_le_of_le_one_right zero_le_two ((mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le _)
      (Real.rpow_le_one h1s.le (by linarith [hs.1]) (by norm_num))).trans
      (Real.rpow_le_one hs.1.le hs.2.le (by norm_num)))
  refine ⟨le_rfl, by norm_num, by norm_num,
    by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3],
    hInt₁, hInt₂, ?_⟩
  intro f hs
  have hbk_half : betaKernel 0 3 0 (1 / 2) = 2 := by
    rw [betaKernel_def, show ((0 : ℝ) + 2) / 3 - 1 = -1 / 3 by norm_num,
      show (0 : ℝ) - ((0 : ℝ) + 2) / 3 = -2 / 3 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hrad_f : ∀ r ∈ Ioo (0 : ℝ) 1, radialCircleMean 3 f r = 2 * r ^ (18 : ℝ) := fun r hr ↦ by
    rw [radialCircleMean_def]
    have hcongr : Real.circleAverage (fun z : ℂ ↦ ‖f z‖ ^ (3 : ℝ)) 0 r =
        Real.circleAverage (fun _ ↦ r ^ (18 : ℝ)) 0 r :=
      Real.circleAverage_congr_sphere fun z hz ↦ by
        have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz
        have hzB : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzn]; exact hr.2
        dsimp only [f]
        rw [DiskWeightedBergmanSpace.monomial_apply_of_mem 3 0 6 hzB, norm_pow, hzn,
          ← Real.rpow_natCast, ← Real.rpow_mul hr.1.le]; norm_num
    rw [hcongr, Real.circleAverage_const]
  have hLHS_lt : betaKernel 0 3 0 (1 / 2) ^ (3 : ℝ) *
      ∫ r in Ioo ((1 / 2 : ℝ) ^ 2) 1, radialCircleMean 3 f r * r ^ ((3 : ℝ) - 4) * (1 - r) <
      47 / 1000 := by
    have hcongr : EqOn
        (fun r : ℝ ↦ radialCircleMean 3 f r * r ^ ((3 : ℝ) - 4) * (1 - r))
        (fun r : ℝ ↦ 2 * (r ^ (17 : ℕ) - r ^ (18 : ℕ))) (Ioo ((1 / 2 : ℝ) ^ 2) 1) := fun r hr ↦ by
      have hr0 : 0 < r := (by norm_num : (0 : ℝ) < (1 / 2) ^ 2).trans hr.1
      dsimp only
      rw [hrad_f r (Ioo_subset_Ioo_left (by norm_num) hr), mul_comm (2 * r ^ (18 : ℝ)),
        ← mul_assoc _ 2, mul_comm _ 2, mul_assoc 2]
      have hrp : r ^ ((3 : ℝ) - 4) * r ^ (18 : ℝ) = r ^ (17 : ℕ) := by
        rw [← Real.rpow_add hr0, show (3 : ℝ) - 4 + 18 = ((17 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      rw [hrp]; ring
    have heval : ∫ r in Ioo ((1 / 2 : ℝ) ^ 2) 1,
        radialCircleMean 3 f r * r ^ ((3 : ℝ) - 4) * (1 - r) =
        2 * ((1 - (1 / 4 : ℝ) ^ 18) / 18 - (1 - (1 / 4 : ℝ) ^ 19) / 19) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((continuous_pow 17).intervalIntegrable _ _)
          ((continuous_pow 18).intervalIntegrable _ _),
        integral_pow, integral_pow]
      norm_num
    rw [hbk_half, heval]; norm_num
  have hRHS_gt : (48 / 1000 : ℝ) <
      weightedBergmanNorm 3 0 (genHilbertSliceCLM 0 3 0 hs f) ^ (3 : ℝ) := by
    have heq := weightedBergmanNorm_rpow_sliceCLM_monomial_eq (p := 3) (α := 0) 0 hs 6
    simp only [zero_mul, Real.rpow_zero, one_mul, Nat.cast_ofNat, zero_add] at heq
    have heq' : ((1 / 2 : ℝ) ^ (18 : ℝ)) *
        ordinaryHypergeometric (21 / 2 : ℝ) (21 / 2) 2 (1 / 4 : ℝ) =
        weightedBergmanNorm 3 0 (genHilbertSliceCLM 0 3 0 hs f) ^ (3 : ℝ) := by
      rw [heq]; congr 1
      · norm_num
      · congr 1 <;> norm_num
    have hcoeff_nn : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient (21 / 2 : ℝ) (21 / 2) 2 n *
        ((1 / 4 : ℝ) ^ n) := fun n ↦ by
      have ha : ∀ k : ℕ, (ascPochhammer ℝ k).eval (21 / 2 : ℝ) =
          ∏ j ∈ Finset.range k, ((21 / 2 : ℝ) + j) := fun k ↦ by
        induction k with
        | zero => simp
        | succ m ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]
      have hc : ∀ k : ℕ, (ascPochhammer ℝ k).eval (2 : ℝ) = ((Nat.factorial (k + 1) : ℕ) : ℝ) :=
        fun k ↦ by
          induction k with
          | zero => simp
          | succ m ih =>
            rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (m + 1)]; push_cast; ring
      simp only [ordinaryHypergeometricCoefficient, ha, hc]
      have hp1 : 0 ≤ ∏ j ∈ Finset.range n, ((21 / 2 : ℝ) + j) :=
        Finset.prod_nonneg fun (j : ℕ) _ ↦ by positivity
      have hp2 : 0 ≤ ((Nat.factorial n : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have hp3 : 0 ≤ ((Nat.factorial (n + 1) : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have hp4 : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp2 hp1) hp1) hp3) hp4
    have hsum := hasSum_ordinaryHypergeometric (21 / 2 : ℝ) (21 / 2) 2
      (z := (1 / 4 : ℝ)) (by norm_num)
    have hsum_le : ∑ n ∈ Finset.range 14,
        ordinaryHypergeometricCoefficient (21 / 2 : ℝ) (21 / 2) 2 n * (1 / 4 : ℝ) ^ n ≤
        ordinaryHypergeometric (21 / 2 : ℝ) (21 / 2) 2 (1 / 4 : ℝ) :=
      hsum.summable.sum_le_tsum (Finset.range 14) (fun n _ ↦ hcoeff_nn n) |>.trans_eq
        hsum.tsum_eq
    have hfin_gt : (12700 : ℝ) < ∑ n ∈ Finset.range 14,
        ordinaryHypergeometricCoefficient (21 / 2 : ℝ) (21 / 2) 2 n * (1 / 4 : ℝ) ^ n := by
      have ha : ∀ k : ℕ, (ascPochhammer ℝ k).eval (21 / 2 : ℝ) =
          ∏ j ∈ Finset.range k, ((21 / 2 : ℝ) + j) := fun k ↦ by
        induction k with
        | zero => simp
        | succ n ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]
      have hc : ∀ k : ℕ, (ascPochhammer ℝ k).eval (2 : ℝ) = ((Nat.factorial (k + 1) : ℕ) : ℝ) :=
        fun k ↦ by
          induction k with
          | zero => simp
          | succ n ih =>
            rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (n + 1)]
            push_cast; ring
      have hterm : ∀ k : ℕ,
          ordinaryHypergeometricCoefficient (21 / 2 : ℝ) (21 / 2) 2 k * (1 / 4 : ℝ) ^ k =
            ((Nat.factorial k : ℕ) : ℝ)⁻¹ * (∏ j ∈ Finset.range k, ((21 / 2 : ℝ) + j)) ^ 2 *
              ((Nat.factorial (k + 1) : ℕ) : ℝ)⁻¹ * (1 / 4 : ℝ) ^ k := fun k ↦ by
        simp only [ordinaryHypergeometricCoefficient, ha, hc]; ring
      simp_rw [hterm, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Finset.prod_empty, Finset.prod_range_succ]
      norm_num [Nat.factorial_succ]
    rw [← heq']
    linarith [hfin_gt.trans_le hsum_le, show (1 / 2 : ℝ) ^ (18 : ℝ) = 1 / 262144 by norm_num]
  linarith

end OuterIntegrability

end Papers.arxiv_2609_04833
end
