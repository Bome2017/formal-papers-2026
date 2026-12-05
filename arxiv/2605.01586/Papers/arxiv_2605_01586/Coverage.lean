module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Devroye, Joe R. Hill, "The Pearson IV
   distribution: Random variate generation and applications", arXiv:2605.01586,
   https://arxiv.org/abs/2605.01586. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01586.Defs
public import Papers.arxiv_2605_01586.Basic
public import Papers.arxiv_2605_01586.GammaAndSmallA
public import Papers.arxiv_2605_01586.RejectionMethods
public import Papers.arxiv_2605_01586.GaussianRejection

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Putting Things Together Across the Full Parameter Space (`§10`)

Formalizes Section 10 of Luc Devroye and Joe R. Hill, *"The Pearson IV distribution: Random variate
generation and applications"* (`arXiv:2605.01586`), combining Algorithms 1–5 and the exact
skewed-Cauchy and Bailey Student-$t$ one-liners to establish uniform expected-time coverage over
all `(a, s)` with `1 / 2 < a` and `s : ℝ`.
-/

public section

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2605_01586

open MeasureTheory ProbabilityTheory Real Set

section Section10

private lemma arctanPDF_eq_zero_of_notMem_Ioo_cov {a : ℝ} (ha : 1 < a) (s : ℝ) {u : ℝ}
    (hu : u ∉ Ioo (-Real.pi / 2) (Real.pi / 2)) : arctanPearsonIVPDFReal a s u = 0 := by
  by_cases habs : |u| ≤ π / 2
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hu
    have hcos : cos u = 0 := by
      rcases abs_le.mp habs with ⟨_, _⟩; rcases hu with hu | hu
      · rw [show u = -π / 2 by linarith, neg_div, cos_neg, cos_pi_div_two]
      · rw [show u = π / 2 by linarith, cos_pi_div_two]
    change pearsonIVArctanPDFReal a s u = 0; rw [pearsonIVArctanPDFReal_of_mem
      (by linarith) s habs, hcos, zero_pow two_ne_zero, zero_rpow (by linarith), mul_zero]
  · exact pearsonIVArctanPDFReal_of_notMem s fun h' ↦ habs h'.2

private lemma tan_arctanMode_cov {a : ℝ} (ha : 1 < a) (s : ℝ) :
    Real.tan (arctanMode a s) = arctanModeSlope a s := by
  set m := arctanMode a s; set y₀ := arctan (arctanModeSlope a s)
  have ha12 : 1 / 2 < a := (by linarith)
  have hy₀_mem : y₀ ∈ Ioo (-π / 2) (π / 2) :=
    ⟨by linarith [neg_pi_div_two_lt_arctan (arctanModeSlope a s)], arctan_lt_pi_div_two _⟩
  have hm_mem : m ∈ Ioo (-π / 2) (π / 2) := by_contra fun hnot ↦ by
    linarith [(pearsonIVArctanPDFReal_pos ha12 s ⟨by linarith [pi_pos], by positivity⟩).trans_le
      (arctanPearsonIV_le_mode ha.le s 0), arctanPDF_eq_zero_of_notMem_Ioo_cov ha s hnot]
  have hlog_le : log (arctanPearsonIVPDFReal a s y₀) ≤ log (arctanPearsonIVPDFReal a s m) :=
    (log_le_log_iff (pearsonIVArctanPDFReal_pos ha12 s hy₀_mem)
      (pearsonIVArctanPDFReal_pos ha12 s hm_mem)).mpr (arctanPearsonIV_le_mode ha.le s y₀)
  have htan_y₀ : tan y₀ = s / (2 * (a - 1)) := (tan_arctan _).trans (arctanModeSlope_def a s)
  set g : ℝ → ℝ := fun t ↦ log (arctanPearsonIVPDFReal a s t)
  have hmvt : ∀ {u v : ℝ}, u ∈ Ioo (-π / 2) (π / 2) → v ∈ Ioo (-π / 2) (π / 2) → u < v →
      ∃ c ∈ Ioo u v, s - 2 * (a - 1) * tan c = (g v - g u) / (v - u) := fun hu hv huv ↦
    exists_hasDerivAt_eq_slope g (fun t ↦ s - 2 * (a - 1) * tan t) huv
      (fun t ht ↦ (hasDerivAt_log_arctanPearsonIV ha12 s
        ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hasDerivAt_log_arctanPearsonIV ha12 s ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩)
  have hmy : m = y₀ := by
    rcases lt_trichotomy m y₀ with hlt | heq | hgt
    · obtain ⟨c, hc, _⟩ := hmvt hm_mem hy₀_mem hlt
      have htan_lt := (strictMonoOn_tan ⟨by linarith [hm_mem.1, hc.1], hc.2.trans hy₀_mem.2⟩
        (by simpa [neg_div] using hy₀_mem) hc.2).trans_eq htan_y₀
      linarith [(lt_div_iff₀' (by linarith : 0 < 2 * (a - 1))).mp htan_lt,
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog_le) (sub_pos.mpr hlt).le]
    · exact heq
    · obtain ⟨c, hc, _⟩ := hmvt hy₀_mem hm_mem hgt
      have htan_gt := htan_y₀.symm.trans_lt (strictMonoOn_tan (by simpa [neg_div] using hy₀_mem)
        ⟨by linarith [hy₀_mem.1, hc.1], hc.2.trans hm_mem.2⟩ hc.1)
      linarith [(div_lt_iff₀' (by linarith : 0 < 2 * (a - 1))).mp htan_gt,
        div_nonneg (sub_nonneg.mpr hlog_le) (sub_pos.mpr hgt).le]
  exact (congrArg tan hmy).trans (tan_arctan _)

private lemma pi_div_two_mul_exp_lt_eight : (Real.pi / 2) * Real.exp (Real.pi / 2) < 8 := by
  have hexp8 : Real.exp 8 < (5 : ℝ) ^ 5 := by
    have h1 : Real.exp 1 < 272 / 100 := lt_trans exp_one_lt_d9 (by norm_num)
    have h8 : (Real.exp 1) ^ 8 < (272 / 100 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ h1 (exp_pos 1).le (by norm_num)
    rw [← exp_nat_mul] at h8
    exact (by simpa using h8 : Real.exp 8 < (272 / 100 : ℝ) ^ 8).trans (by norm_num)
  have hexp_pow : Real.exp (Real.pi / 2) ^ 5 < 5 ^ 5 := by
    have h5 : (Real.exp (Real.pi / 2)) ^ 5 = Real.exp (5 * (Real.pi / 2)) := by
      rw [← exp_nat_mul]; norm_num
    rw [h5]
    exact (exp_lt_exp.mpr (by nlinarith [pi_lt_d4])).trans hexp8
  have hexp5 : Real.exp (Real.pi / 2) < 5 := lt_of_pow_lt_pow_left₀ 5 (by norm_num) hexp_pow
  nlinarith [pi_lt_d4, exp_pos (Real.pi / 2)]

private lemma eight_lt_pi_sq_div : (8 : ℝ) < Real.pi ^ 2 / (Real.pi - 2) := by
  rw [lt_div_iff₀ (by linarith [pi_gt_d4])]
  nlinarith [pi_gt_d4, pi_lt_d4]

/-- Uniform expected-time constant `π^2 / (π - 2) < 9` from Algorithms 2 and 5 (`§10`). -/
theorem pi_sq_div_pi_sub_two_lt_nine : Real.pi ^ 2 / (Real.pi - 2) < 9 := by
  rw [div_lt_iff₀ (by linarith [pi_gt_d4])]
  nlinarith [pi_gt_d4, pi_lt_d4]

private lemma signed_map_abs_eq {a : ℝ} (s : ℝ) :
    (pearsonIVLaw a |s|).map (fun x ↦ if 0 ≤ s then x else -x) = pearsonIVLaw a s := by
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte, abs_of_nonneg, Measure.map_id']
  · simp only [hs, ↓reduceIte, abs_of_neg (not_le.mp hs)]
    exact (pearsonIVLaw_map_neg a (-s)).trans (by rw [neg_neg])

/-- Full parameter-space coverage (`main.tex:1121-1123`): Algorithms 2 and 5 together cover every
`(a, s)` with `1 / 2 < a` and `s : ℝ` via reflection `P_{a, s} =Law -P_{a, -s}`, with expected
iteration count uniformly at most `π^2 / (π - 2) < 9`. -/
theorem coverage_universal_alg2_alg5 {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    ∃ (μ : Measure ℝ) (iter : ℝ),
      μ = pearsonIVLaw a |s| ∧
      μ.map (fun x ↦ if 0 ≤ s then x else -x) = pearsonIVLaw a s ∧
      iter ≤ Real.pi ^ 2 / (Real.pi - 2) ∧
      ((1 ≤ a ∧
        let m := arctanMode a |s|
        let Δ := Real.exp (|s| * m) * (Real.cos m ^ 2) ^ (a - 1)
        let L := pearsonIVGammaMinus a |s| * Δ
        let h := arctanPearsonIVPDFReal a |s|
        let ν := (TauCeti.Probability.uniformMeasure (-2) 2).map fun v ↦ m + alg2FoldedVar v / L
        let D := fun y : ℝ ↦ h y / (h m * min 1 (Real.exp (1 - L * |y - m|)))
        μ = (rejectionAcceptedLaw ν D 1).map Real.tan ∧ iter = (rejectionAcceptProb ν D 1)⁻¹) ∨
      (a ≤ 1 ∧ 1 ≤ |s| ∧
        let ν := gammaMeasure (2 * a - 1) |s|
        let D := Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioLargeS a |s|)
        μ = (skewFlipKernel |s| ∘ₘ (symSignArctanKernel ∘ₘ rejectionAcceptedLaw ν D 1)) ∧
          iter = (rejectionAcceptProb ν D 1)⁻¹) ∨
      (a ≤ 1 ∧ |s| ≤ 1 ∧
        let ν := (TauCeti.Probability.uniformMeasure 0 1).map fun v : ℝ ↦
          v ^ (1 / (2 * a - 1)) * (Real.pi / 2)
        let D := Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioSmallS a |s|)
        μ = (skewFlipKernel |s| ∘ₘ (symSignArctanKernel ∘ₘ rejectionAcceptedLaw ν D 1)) ∧
          iter = (rejectionAcceptProb ν D 1)⁻¹)) := by
  by_cases ha1 : 1 ≤ a
  · have hgm := alg2_gamma_minus_exact_and_uniform_bound ha1 |s|
    have halg2 := alg2_exact ha1 |s| hgm.1.1 hgm.1.2
    let m := arctanMode a |s|
    let Δ := Real.exp (|s| * m) * (Real.cos m ^ 2) ^ (a - 1)
    let L := pearsonIVGammaMinus a |s| * Δ
    let h := arctanPearsonIVPDFReal a |s|
    let ν := (TauCeti.Probability.uniformMeasure (-2) 2).map fun v ↦ m + alg2FoldedVar v / L
    let D := fun y : ℝ ↦ h y / (h m * min 1 (Real.exp (1 - L * |y - m|)))
    have hiter_lt : (rejectionAcceptProb ν D 1)⁻¹ < 8 := by
      have h_eq : (rejectionAcceptProb ν D 1)⁻¹ = 4 * h m / L := halg2.2.2.2.1
      rw [h_eq, hgm.2.1]
      exact hgm.2.2.1.trans_lt hgm.2.2.2.2.2
    refine ⟨pearsonIVLaw a |s|, (rejectionAcceptProb ν D 1)⁻¹, rfl, signed_map_abs_eq s,
      (hiter_lt.trans eight_lt_pi_sq_div).le, Or.inl ⟨ha1, halg2.2.2.1.symm, rfl⟩⟩
  · have ha_le : a ≤ 1 := (not_le.mp ha1).le
    by_cases hs1 : 1 ≤ |s|
    · let ν := gammaMeasure (2 * a - 1) |s|
      let D := Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioLargeS a |s|)
      refine ⟨pearsonIVLaw a |s|, (rejectionAcceptProb ν D 1)⁻¹, rfl, signed_map_abs_eq s,
        repairedSmallA_largeS_expected_iter_le ha ha_le hs1,
        Or.inr (Or.inl ⟨ha_le, hs1, ?_, rfl⟩)⟩
      rw [repairedSmallA_largeS_exact ha ha_le hs1, reconstruct_pearsonIVLaw ha |s|]
    · have hs_le : |s| ≤ 1 := (not_le.mp hs1).le
      let ν := (TauCeti.Probability.uniformMeasure 0 1).map fun v : ℝ ↦
        v ^ (1 / (2 * a - 1)) * (Real.pi / 2)
      let D := Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioSmallS a |s|)
      have hiter : (rejectionAcceptProb ν D 1)⁻¹ ≤ Real.pi ^ 2 / (Real.pi - 2) :=
        (repairedSmallA_smallS_expected_iter_le ha ha_le (abs_nonneg s) hs_le).trans
          (pi_div_two_mul_exp_lt_eight.trans eight_lt_pi_sq_div).le
      refine ⟨pearsonIVLaw a |s|, (rejectionAcceptProb ν D 1)⁻¹, rfl, signed_map_abs_eq s,
        hiter, Or.inr (Or.inr ⟨ha_le, hs_le, ?_, rfl⟩)⟩
      rw [repairedSmallA_smallS_exact ha ha_le (abs_nonneg s), reconstruct_pearsonIVLaw ha |s|]

/-- Combined summary of all seven parameter regimes `(i)–(vii)` in Section 10
(`main.tex:1125-1133`): `(i)` Alg 2 (`1 ≤ a`), `(ii)` Alg 1 (`|s| ≤ 5`),
`(iii)` Alg 3 (`1 ≤ a ≤ 3`, `|s| ≤ 3`), `(iv)` Alg 4 (`1 < a`, `|s| ≤ 3 * (a - 1) / (2 * π)`),
`(v)` Alg 5 (`1 / 2 < a ≤ 1`), `(vi)` skewed Cauchy (`a = 1`), and `(vii)` Bailey's Student-$t$
polar one-liner (`s = 0`). -/
theorem coverage_all_seven_regimes :
    (∀ {a : ℝ}, 1 ≤ a → ∀ s : ℝ,
      let m := arctanMode a |s|
      let L := pearsonIVGammaMinus a |s| * (Real.exp (|s| * m) * (Real.cos m ^ 2) ^ (a - 1))
      let ν := (TauCeti.Probability.uniformMeasure (-2) 2).map fun v ↦ m + alg2FoldedVar v / L
      let D := fun y : ℝ ↦ arctanPearsonIVPDFReal a |s| y /
        (arctanPearsonIVPDFReal a |s| m * min 1 (Real.exp (1 - L * |y - m|)))
      (rejectionAcceptedLaw ν D 1).map Real.tan = pearsonIVLaw a |s| ∧
        (rejectionAcceptProb ν D 1)⁻¹ < 8) ∧
    (∀ {a : ℝ}, 1 / 2 < a → ∀ {s : ℝ}, |s| ≤ 5 →
      rejectionAcceptedLaw (pearsonIVLaw a 0) (fun x ↦ Real.exp (|s| * Real.arctan x))
          (Real.exp (|s| * Real.pi / 2)) = pearsonIVLaw a |s| ∧
        (rejectionAcceptProb (pearsonIVLaw a 0) (fun x ↦ Real.exp (|s| * Real.arctan x))
          (Real.exp (|s| * Real.pi / 2)))⁻¹ ≤ Real.exp (5 * Real.pi)) ∧
    (∃ B : ℝ, ∀ {a s : ℝ}, a ∈ Set.Icc 1 3 → |s| ≤ 3 →
      rejectionAcceptedLaw (arctanPearsonIVMeasure 1 |s|)
          (fun y ↦ (Real.cos y ^ 2) ^ (a - 1)) 1 = arctanPearsonIVMeasure a |s| ∧
        (rejectionAcceptProb (arctanPearsonIVMeasure 1 |s|)
          (fun y ↦ (Real.cos y ^ 2) ^ (a - 1)) 1)⁻¹ ≤ B) ∧
    (∀ {a : ℝ}, 1 < a → ∀ {s : ℝ}, |s| ≤ 3 * (a - 1) / (2 * Real.pi) →
      alg4ExpectedIter a |s| ≤ √(2 * Real.pi + Real.pi ^ 2)) ∧
    (∀ {a : ℝ}, 1 / 2 < a → a ≤ 1 → ∀ s : ℝ,
      ∃ iter : ℝ, iter ≤ Real.pi ^ 2 / (Real.pi - 2) ∧
        (if 1 ≤ |s| then
          (skewFlipKernel |s| ∘ₘ (symSignArctanKernel ∘ₘ rejectionAcceptedLaw
            (gammaMeasure (2 * a - 1) |s|)
            (Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioLargeS a |s|)) 1)) =
            pearsonIVLaw a |s| ∧
          iter = (rejectionAcceptProb (gammaMeasure (2 * a - 1) |s|)
            (Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioLargeS a |s|)) 1)⁻¹
        else
          (skewFlipKernel |s| ∘ₘ (symSignArctanKernel ∘ₘ rejectionAcceptedLaw
            ((TauCeti.Probability.uniformMeasure 0 1).map fun v : ℝ ↦
              v ^ (1 / (2 * a - 1)) * (Real.pi / 2))
            (Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioSmallS a |s|)) 1)) =
            pearsonIVLaw a |s| ∧
          iter = (rejectionAcceptProb ((TauCeti.Probability.uniformMeasure 0 1).map fun v : ℝ ↦
              v ^ (1 / (2 * a - 1)) * (Real.pi / 2))
            (Set.indicator (Set.Ioo 0 (Real.pi / 2)) (smallAAcceptRatioSmallS a |s|)) 1)⁻¹)) ∧
    (∀ s : ℝ, (TauCeti.Probability.uniformMeasure 0 1).map
      (fun u ↦ Real.tan (skewedCauchyMap |s| u)) = pearsonIVLaw 1 |s|) ∧
    (∀ {a : ℝ}, 1 / 2 < a →
      ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)).map
        (fun z : ℝ × ℝ ↦ (Real.sqrt (2 * a - 1) * Real.sin (2 * Real.pi * z.2) *
          Real.sqrt (z.1 ^ (-(2 / (2 * a - 1))) - 1)) / Real.sqrt (2 * a - 1)) =
        pearsonIVLaw a 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha s
    have hgm := alg2_gamma_minus_exact_and_uniform_bound ha |s|
    have halg2 := alg2_exact ha |s| hgm.1.1 hgm.1.2
    refine ⟨halg2.2.2.1, ?_⟩
    rw [halg2.2.2.2.1, hgm.2.1]
    exact hgm.2.2.1.trans_lt hgm.2.2.2.2.2
  · intro a ha s hs
    refine ⟨(alg1_exact ha (abs_nonneg s)).1, (alg1_expected_iter_le_exp_pi_s ha
      (abs_nonneg s)).trans (exp_le_exp.mpr (by nlinarith [pi_pos]))⟩
  · obtain ⟨B, hB⟩ := alg3_uniform_compact_bound 3 3
    refine ⟨B, fun {a s} ha_mem hs_abs ↦ ?_⟩
    exact ⟨(alg3_exact ha_mem.1 |s|).2.1,
      hB ha_mem ⟨abs_nonneg s, hs_abs⟩⟩
  · intro a ha s hs
    refine alg4_expected_iter_le ha (abs_nonneg s) ?_
    rw [tan_arctanMode_cov ha |s|, arctanModeSlope_def, div_le_iff₀ (by linarith)]
    linarith [show |s| * 2 ≤ 3 * (a - 1) / Real.pi by
      calc |s| * 2 ≤ (3 * (a - 1) / (2 * Real.pi)) * 2 := by nlinarith
        _ = 3 * (a - 1) / Real.pi := by field_simp [pi_ne_zero],
      show 3 * (a - 1) / Real.pi = 3 / (4 * Real.pi) * (2 * (a - 1)) * 2 by
        field_simp [pi_ne_zero]; ring]
  · intro a ha ha1 s
    by_cases hs1 : 1 ≤ |s|
    · refine ⟨_, repairedSmallA_largeS_expected_iter_le ha ha1 hs1, ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs1 h,
        repairedSmallA_largeS_exact ha ha1 hs1, reconstruct_pearsonIVLaw ha |s|]
      exact ⟨rfl, rfl⟩
    · have hs_le : |s| ≤ 1 := (not_le.mp hs1).le
      refine ⟨_, (repairedSmallA_smallS_expected_iter_le ha ha1 (abs_nonneg s) hs_le).trans
        (pi_div_two_mul_exp_lt_eight.trans eight_lt_pi_sq_div).le, ?_⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs1,
        repairedSmallA_smallS_exact ha ha1 (abs_nonneg s), reconstruct_pearsonIVLaw ha |s|]
      exact ⟨rfl, rfl⟩
  · intro s
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) := inferInstance
    have hlaw := skewedCauchy_hasLaw (abs_nonneg s)
      (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw (id : ℝ → ℝ)
        (TauCeti.Probability.uniformMeasure 0 1) (TauCeti.Probability.uniformMeasure 0 1))
    exact hlaw.map_eq
  · intro a ha
    have ha2 : 0 < 2 * a - 1 := by linarith
    have hbailey := uniformMeasure_prod_map_bailey_polar ha2
    have hmeas1 : Measurable (fun x : ℝ ↦ x / Real.sqrt (2 * a - 1)) := by fun_prop
    have hmeas2 : Measurable (fun z : ℝ × ℝ ↦ Real.sqrt (2 * a - 1) * Real.sin (2 * Real.pi * z.2) *
        Real.sqrt (z.1 ^ (-(2 / (2 * a - 1))) - 1)) := by fun_prop
    rw [show (fun z : ℝ × ℝ ↦ (Real.sqrt (2 * a - 1) * Real.sin (2 * Real.pi * z.2) *
        Real.sqrt (z.1 ^ (-(2 / (2 * a - 1))) - 1)) / Real.sqrt (2 * a - 1)) =
        (fun x : ℝ ↦ x / Real.sqrt (2 * a - 1)) ∘
        (fun z : ℝ × ℝ ↦ Real.sqrt (2 * a - 1) * Real.sin (2 * Real.pi * z.2) *
          Real.sqrt (z.1 ^ (-(2 / (2 * a - 1))) - 1)) from rfl,
      ← Measure.map_map hmeas1 hmeas2, hbailey, studentT_rescaled_eq_pearsonIVLaw ha]

end Section10

end Papers.arxiv_2605_01586
