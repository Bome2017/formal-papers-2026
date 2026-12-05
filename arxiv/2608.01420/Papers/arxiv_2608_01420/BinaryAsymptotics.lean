module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01420.BinaryBalancing

import Mathlib.Analysis.Convex.Continuous

/-!
# Uniform Third-Order Asymptotics of Local Divergences and Balancing Residual

Formalizes the uniform third-order divergence expansions `D_f(r^ε ‖ p_t^ε)`, `D_f(s^ε ‖ p_t^ε)`,
and balancing residual expansion `Φ_ε(t) = ε^2 Φ_2(t) + ε^3 Φ_3(t) + o(ε^3)` (Section 4,
lines 267–300, and Appendix A.1–A.2, lines 740–868) of Ratan Bahadur Thapa, "Local Second-Order
Bounds for Aggregation-Order Variation in Density Fusion" (`arXiv:2608.01420`).

## Main declarations

- `fDiv_left_asymptotic`: uniform `o(ε^3)` expansion of `D_f(r^ε ‖ (1 - t) r^ε + t s^ε)`.
- `fDiv_right_asymptotic`: uniform `o(ε^3)` expansion of `D_f(s^ε ‖ (1 - t) r^ε + t s^ε)`.
- `balancingResidual_asymptotic`: uniform `o(ε^3)` expansion of `Φ_ε(t)`.

## Source correspondence

- Appendix A.1 (lines 781–856): `fDiv_left_asymptotic`, `fDiv_right_asymptotic`.
- Section 4 & Appendix A.2 (lines 290–300, 860–868): `balancingResidual_asymptotic`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics

public section

/-- Uniform third-order expansion of `D_f(r^ε ‖ (1 - t) r^ε + t s^ε)` for `t ∈ [0, 1]`. -/
lemma fDiv_left_asymptotic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} {p hA BA hB BB : Ω → ℝ} {r s : ℝ → Ω → ℝ}
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hr : LocalChartPerturbation μ p hA BA r)
    (hs : LocalChartPerturbation μ p hB BB s) :
    ∀ η > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |fDiv μ f (r ε) (segmentDensity (r ε) (s ε) t) -
        (ε ^ 2 * (coeffA2 f * t ^ 2 * quadraticMoment μ p hA hB) +
          ε ^ 3 * (coeffA2 f * t ^ 2 *
            (2 * (∫ ω, contrastRatio p hA hB ω *
              (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω ∂μ) -
              (∫ ω, (contrastRatio p hA hB ω) ^ 2 *
                (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω ∂μ)) -
            coeffA3 f * t ^ 3 * cubicMoment μ p hA hB))| ≤ η * |ε| ^ 3 := by
  have ⟨⟨c₁, c₂, hc₁, hc₂, hchart_comp⟩, hchart_conv⟩ := lem_chart hp hr hs
  have ⟨δ₀, hδ₀, hf0_diff, _, htaylor⟩ := taylor_bounds_at_one hf
  have hp_prob := hp
  rw [localChartPerturbation_iff, pInfLittleO2_iff] at hr hs
  rw [probDensity_iff] at hp
  rw [smoothDivergenceGen_iff] at hf
  obtain ⟨hhA_b, hBA_b, _, _, hr_meas, hr_rem_b, hr_rem_o⟩ := hr
  obtain ⟨hhB_b, hBB_b, _, _, hs_meas, hs_rem_b, hs_rem_o⟩ := hs
  have hhA := hhA_b; have hBA := hBA_b; have hhB := hhB_b; have hBB := hBB_b
  rw [pInfBounded_iff] at hhA hBA hhB hBB
  obtain ⟨M, hM, hM_hA, hM_hB, hM_BA, hM_BB⟩ :
      ∃ M > 0, pInfNorm μ p hA ≤ M ∧ pInfNorm μ p hB ≤ M ∧
        pInfNorm μ p BA ≤ M ∧ pInfNorm μ p BB ≤ M := by
    refine ⟨max (max (pInfNorm μ p hA) (pInfNorm μ p hB))
      (max (pInfNorm μ p BA) (pInfNorm μ p BB)) + 1, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [pInfNorm_nonneg μ p hA, le_max_left (pInfNorm μ p hA) (pInfNorm μ p hB),
        le_max_left (max (pInfNorm μ p hA) (pInfNorm μ p hB))
          (max (pInfNorm μ p BA) (pInfNorm μ p BB))]
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  intro η hη
  set C_big := (10 : ℝ) ^ 9 * (|coeffA2 f| + |coeffA3 f| + 1) * (M + 1) ^ 12 + 1
  have hC_big : 0 < C_big := by positivity
  set η_f := η / (2 * C_big)
  have hη_f : 0 < η_f := by positivity
  obtain ⟨δ_f, hδ_f, _, htf⟩ := htaylor η_f hη_f
  set δ_min := min (δ_f / 2) (1 / 2)
  have hδ_min : 0 < δ_min := lt_min (half_pos hδ_f) (by norm_num)
  set η_rem := min (1 / (16 * (M + 1))) (η / (4 * C_big))
  have hη_rem : 0 < η_rem := lt_min (by positivity) (by positivity)
  have hη_rem1 : η_rem ≤ 1 :=
    (min_le_left _ _).trans (by rw [div_le_one (by positivity)]; linarith)
  have hε_small : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| ≤ η_rem := by
    have h := Metric.ball_mem_nhds (0 : ℝ) hη_rem
    filter_upwards [h] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    exact le_of_lt hε
  filter_upwards [hchart_comp, hchart_conv δ_min hδ_min,
    hr_rem_b, hr_rem_o.bound hη_rem, hs_rem_b, hs_rem_o.bound hη_rem, hε_small] with
    ε hcomp hconv hr_b hr_o hs_b hs_o hε_le t ht
  rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _), Real.norm_eq_abs, abs_sq] at hr_o hs_o
  have hε1 : |ε| ≤ 1 := hε_le.trans hη_rem1
  set pt := segmentDensity (r ε) (s ε) t
  set M_val := ∫ ω, contrastRatio p hA hB ω * (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω ∂μ
  set K_val := ∫ ω, (contrastRatio p hA hB ω) ^ 2 *
    (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω ∂μ
  let main_integrand : Ω → ℝ := fun ω ↦
    (ε ^ 2 * (coeffA2 f * t ^ 2 * (contrastRatio p hA hB ω) ^ 2) +
      ε ^ 3 * (coeffA2 f * t ^ 2 *
        (2 * (contrastRatio p hA hB ω * (ratioPerturb p BB ω - ratioPerturb p BA ω)) -
          (contrastRatio p hA hB ω) ^ 2 * (ratioPerturb p hA ω + t * contrastRatio p hA hB ω)) -
        coeffA3 f * t ^ 3 * (contrastRatio p hA hB ω) ^ 3)) * p ω
  have hmain_int : Integrable main_integrand μ := by
    have hmeas : Measurable main_integrand := by
      unfold main_integrand
      simp only [contrastRatio_apply, ratioPerturb_apply]
      have := hhA.1; have := hhB.1; have := hBA.1; have := hBB.1; have := hp.1
      fun_prop
    refine (hp.2.2.1.const_mul (C_big * |ε| ^ 2)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hhA_b.ae_le hp_prob, hhB_b.ae_le hp_prob, hBA_b.ae_le hp_prob,
      hBB_b.ae_le hp_prob] with ω hωA hωB hωBA hωBB
    have hpω : 0 < p ω := hp.2.1 ω
    have huA : |ratioPerturb p hA ω| ≤ M := by
      rw [ratioPerturb_apply, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωA.trans (by gcongr)
    have huB : |ratioPerturb p hB ω| ≤ M := by
      rw [ratioPerturb_apply, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωB.trans (by gcongr)
    have hbA : |ratioPerturb p BA ω| ≤ M := by
      rw [ratioPerturb_apply, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]
      exact hωBA.trans (by gcongr)
    have hbB : |ratioPerturb p BB ω| ≤ M := by
      rw [ratioPerturb_apply, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]
      exact hωBB.trans (by gcongr)
    have hΔ : |contrastRatio p hA hB ω| ≤ 2 * M := by
      rw [contrastRatio_apply]; exact (abs_sub _ _).trans (by linarith [huA, huB])
    have hbd : |ratioPerturb p BB ω - ratioPerturb p BA ω| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hbA, hbB])
    have hnu : |ratioPerturb p hA ω + t * contrastRatio p hA hB ω| ≤ 3 * M := by
      calc _ ≤ |ratioPerturb p hA ω| + |t * contrastRatio p hA hB ω| := abs_add_le _ _
        _ = |ratioPerturb p hA ω| + |t| * |contrastRatio p hA hB ω| := by rw [abs_mul]
        _ ≤ M + 1 * (2 * M) := by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
        _ = 3 * M := by ring
    have ht2 : |t ^ 2| ≤ 1 := by rw [abs_pow, abs_of_nonneg ht.1]; exact pow_le_one₀ ht.1 ht.2
    have ht3 : |t ^ 3| ≤ 1 := by rw [abs_pow, abs_of_nonneg ht.1]; exact pow_le_one₀ ht.1 ht.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpω]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hpω)
    have hε3 : |ε| ^ 3 ≤ |ε| ^ 2 := by
      calc |ε| ^ 3 = |ε| ^ 2 * |ε| := by ring
        _ ≤ |ε| ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 (sq_nonneg _)
        _ = |ε| ^ 2 := mul_one _
    have hb1 : |ε ^ 2 * (coeffA2 f * t ^ 2 * (contrastRatio p hA hB ω) ^ 2)| ≤
        |coeffA2 f| * (2 * M) ^ 2 * |ε| ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow]
      calc |ε| ^ 2 * (|coeffA2 f| * |t ^ 2| * |contrastRatio p hA hB ω ^ 2|)
          ≤ |ε| ^ 2 * (|coeffA2 f| * 1 * (2 * M) ^ 2) := by
              have hcr2 : |contrastRatio p hA hB ω ^ 2| ≤ (2 * M) ^ 2 := by
                rw [abs_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
              gcongr
        _ = |coeffA2 f| * (2 * M) ^ 2 * |ε| ^ 2 := by ring
    have hb2 : |ε ^ 3 * (coeffA2 f * t ^ 2 *
        (2 * (contrastRatio p hA hB ω * (ratioPerturb p BB ω - ratioPerturb p BA ω)) -
          (contrastRatio p hA hB ω) ^ 2 * (ratioPerturb p hA ω + t * contrastRatio p hA hB ω)) -
        coeffA3 f * t ^ 3 * (contrastRatio p hA hB ω) ^ 3)| ≤
        (|coeffA2 f| * (8 * M ^ 2 + 12 * M ^ 3) + |coeffA3 f| * (8 * M ^ 3)) * |ε| ^ 2 := by
      rw [abs_mul, abs_pow]
      have hinner : |coeffA2 f * t ^ 2 *
          (2 * (contrastRatio p hA hB ω * (ratioPerturb p BB ω - ratioPerturb p BA ω)) -
            (contrastRatio p hA hB ω) ^ 2 * (ratioPerturb p hA ω + t * contrastRatio p hA hB ω)) -
          coeffA3 f * t ^ 3 * (contrastRatio p hA hB ω) ^ 3| ≤
          |coeffA2 f| * (8 * M ^ 2 + 12 * M ^ 3) + |coeffA3 f| * (8 * M ^ 3) := by
        calc _ ≤ |coeffA2 f * t ^ 2 *
              (2 * (contrastRatio p hA hB ω * (ratioPerturb p BB ω - ratioPerturb p BA ω)) -
                (contrastRatio p hA hB ω) ^ 2 *
                  (ratioPerturb p hA ω + t * contrastRatio p hA hB ω))| +
              |coeffA3 f * t ^ 3 * (contrastRatio p hA hB ω) ^ 3| := abs_sub _ _
          _ ≤ |coeffA2 f| * 1 * (2 * (2 * M * (2 * M)) + (2 * M) ^ 2 * (3 * M)) +
              |coeffA3 f| * 1 * (2 * M) ^ 3 := by
              refine add_le_add ?_ ?_
              · rw [abs_mul, abs_mul]
                refine mul_le_mul (mul_le_mul_of_nonneg_left ht2 (abs_nonneg _)) ?_
                  (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
                calc _ ≤ |2 * (contrastRatio p hA hB ω *
                      (ratioPerturb p BB ω - ratioPerturb p BA ω))| +
                    |(contrastRatio p hA hB ω) ^ 2 *
                      (ratioPerturb p hA ω + t * contrastRatio p hA hB ω)| := abs_sub _ _
                  _ ≤ 2 * (2 * M * (2 * M)) + (2 * M) ^ 2 * (3 * M) := by
                      rw [abs_mul, abs_mul, abs_mul, abs_pow,
                        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                      gcongr
              · rw [abs_mul, abs_mul]
                exact mul_le_mul (mul_le_mul_of_nonneg_left ht3 (abs_nonneg _))
                  (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 3) (abs_nonneg _)
                  (mul_nonneg (abs_nonneg _) zero_le_one)
          _ = _ := by ring
      calc |ε| ^ 3 * _ ≤ |ε| ^ 2 * _ := mul_le_mul_of_nonneg_right hε3 (abs_nonneg _)
        _ ≤ |ε| ^ 2 * (|coeffA2 f| * (8 * M ^ 2 + 12 * M ^ 3) + |coeffA3 f| * (8 * M ^ 3)) :=
            mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
        _ = _ := by ring
    calc _ ≤ |ε ^ 2 * (coeffA2 f * t ^ 2 * (contrastRatio p hA hB ω) ^ 2)| +
          |ε ^ 3 * _| := abs_add_le _ _
      _ ≤ (|coeffA2 f| * (2 * M) ^ 2 +
          (|coeffA2 f| * (8 * M ^ 2 + 12 * M ^ 3) + |coeffA3 f| * (8 * M ^ 3))) * |ε| ^ 2 := by
          linarith [hb1, hb2]
      _ ≤ C_big * |ε| ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hM_le : M ≤ M + 1 := by linarith
          have hM2_le : M ^ 2 ≤ (M + 1) ^ 12 :=
            (pow_le_pow_left₀ (le_of_lt hM) hM_le 2).trans
              (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 12))
          have hM3_le : M ^ 3 ≤ (M + 1) ^ 12 :=
            (pow_le_pow_left₀ (le_of_lt hM) hM_le 3).trans
              (pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 12))
          have hA2_b : |coeffA2 f| * ((2 * M) ^ 2 + (8 * M ^ 2 + 12 * M ^ 3)) ≤
              (|coeffA2 f| + |coeffA3 f| + 1) * (10 ^ 8 * (M + 1) ^ 12) := by
            have hpoly2 : (2 * M) ^ 2 + (8 * M ^ 2 + 12 * M ^ 3) ≤ 10 ^ 8 * (M + 1) ^ 12 := by
              have hexp :
                  (2 * M) ^ 2 + (8 * M ^ 2 + 12 * M ^ 3) = 12 * M ^ 2 + 12 * M ^ 3 := by ring
              have h108 : (10 : ℝ) ^ 8 = 100000000 := by norm_num
              rw [h108]
              linarith [pow_nonneg (by linarith : 0 ≤ M + 1) 12]
            exact mul_le_mul (by linarith [abs_nonneg (coeffA3 f)]) hpoly2
              (by positivity) (by positivity)
          have hA3_b : |coeffA3 f| * (8 * M ^ 3) ≤
              (|coeffA2 f| + |coeffA3 f| + 1) * (10 ^ 8 * (M + 1) ^ 12) := by
            have hpoly3 : 8 * M ^ 3 ≤ 10 ^ 8 * (M + 1) ^ 12 := by
              have h108 : (10 : ℝ) ^ 8 = 100000000 := by norm_num
              rw [h108]
              linarith [pow_nonneg (by linarith : 0 ≤ M + 1) 12]
            exact mul_le_mul (by linarith [abs_nonneg (coeffA2 f)]) hpoly3
              (by positivity) (by positivity)
          have hC_eq : C_big =
              2 * ((|coeffA2 f| + |coeffA3 f| + 1) * (10 ^ 8 * (M + 1) ^ 12)) +
              8 * 10 ^ 8 * (|coeffA2 f| + |coeffA3 f| + 1) * (M + 1) ^ 12 + 1 := by
            simp only [C_big]; ring
          linarith [pow_nonneg (by linarith : 0 ≤ M + 1) 12]
  have hmain_eq : ∫ ω, main_integrand ω ∂μ =
      ε ^ 2 * (coeffA2 f * t ^ 2 * quadraticMoment μ p hA hB) +
      ε ^ 3 * (coeffA2 f * t ^ 2 * (2 * M_val - K_val) -
        coeffA3 f * t ^ 3 * cubicMoment μ p hA hB) := by
    have hintJ := PInfBounded.integrable_contrast_sq hp_prob hhA_b hhB_b
    have hintL := PInfBounded.integrable_contrast_cube hp_prob hhA_b hhB_b
    have hintM : Integrable (fun ω ↦ contrastRatio p hA hB ω *
        (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω) μ := by
      have hm : Measurable (fun ω ↦ contrastRatio p hA hB ω *
          (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω) := by
        simp only [contrastRatio_apply, ratioPerturb_apply]
        exact (((hhB.1.div hp.1).sub (hhA.1.div hp.1)).mul
          ((hBB.1.div hp.1).sub (hBA.1.div hp.1))).mul hp.1
      refine (hp.2.2.1.const_mul ((2 * M) * (2 * M))).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hhA_b.ae_le hp_prob, hhB_b.ae_le hp_prob, hBA_b.ae_le hp_prob,
        hBB_b.ae_le hp_prob] with ω hωA hωB hωBA hωBB
      have hpω : 0 < p ω := hp.2.1 ω
      have hΔ : |contrastRatio p hA hB ω| ≤ 2 * M := by
        rw [contrastRatio_apply, ratioPerturb_apply, ratioPerturb_apply]
        calc |hB ω / p ω - hA ω / p ω| ≤ |hB ω / p ω| + |hA ω / p ω| := abs_sub _ _
          _ ≤ M + M := by
              rw [abs_div, abs_div, abs_of_pos hpω]
              exact add_le_add ((div_le_iff₀ hpω).mpr (hωB.trans (by gcongr)))
                ((div_le_iff₀ hpω).mpr (hωA.trans (by gcongr)))
          _ = 2 * M := by ring
      have hbd : |ratioPerturb p BB ω - ratioPerturb p BA ω| ≤ 2 * M := by
        rw [ratioPerturb_apply, ratioPerturb_apply]
        calc |BB ω / p ω - BA ω / p ω| ≤ |BB ω / p ω| + |BA ω / p ω| := abs_sub _ _
          _ ≤ M + M := by
              rw [abs_div, abs_div, abs_of_pos hpω]
              exact add_le_add ((div_le_iff₀ hpω).mpr (hωBB.trans (by gcongr)))
                ((div_le_iff₀ hpω).mpr (hωBA.trans (by gcongr)))
          _ = 2 * M := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hpω]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hΔ hbd (abs_nonneg _) (by positivity)) (le_of_lt hpω)
    have hintK : Integrable (fun ω ↦ (contrastRatio p hA hB ω) ^ 2 *
        (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω) μ := by
      have hm : Measurable (fun ω ↦ (contrastRatio p hA hB ω) ^ 2 *
          (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω) := by
        simp only [contrastRatio_apply, ratioPerturb_apply]
        exact ((((hhB.1.div hp.1).sub (hhA.1.div hp.1)).pow_const 2).mul
          ((hhA.1.div hp.1).add (measurable_const.mul
            ((hhB.1.div hp.1).sub (hhA.1.div hp.1))))).mul hp.1
      refine (hp.2.2.1.const_mul ((2 * M) ^ 2 * (3 * M))).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hhA_b.ae_le hp_prob, hhB_b.ae_le hp_prob] with ω hωA hωB
      have hpω : 0 < p ω := hp.2.1 ω
      have huA : |ratioPerturb p hA ω| ≤ M := by
        rw [ratioPerturb_apply, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]
        exact hωA.trans (by gcongr)
      have hΔ : |contrastRatio p hA hB ω| ≤ 2 * M := by
        rw [contrastRatio_apply, ratioPerturb_apply, ratioPerturb_apply]
        calc |hB ω / p ω - hA ω / p ω| ≤ |hB ω / p ω| + |hA ω / p ω| := abs_sub _ _
          _ ≤ M + M := by
              rw [abs_div, abs_div, abs_of_pos hpω]
              exact add_le_add ((div_le_iff₀ hpω).mpr (hωB.trans (by gcongr)))
                ((div_le_iff₀ hpω).mpr (hωA.trans (by gcongr)))
          _ = 2 * M := by ring
      have hnu : |ratioPerturb p hA ω + t * contrastRatio p hA hB ω| ≤ 3 * M := by
        calc _ ≤ |ratioPerturb p hA ω| + |t * contrastRatio p hA hB ω| := abs_add_le _ _
          _ = |ratioPerturb p hA ω| + |t| * |contrastRatio p hA hB ω| := by rw [abs_mul]
          _ ≤ M + 1 * (2 * M) := by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
          _ = 3 * M := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hpω]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hΔ 2) hnu (abs_nonneg _) (sq_nonneg _))
        (le_of_lt hpω)
    have hdecomp : main_integrand =
        fun ω ↦ (ε ^ 2 * coeffA2 f * t ^ 2) * ((contrastRatio p hA hB ω) ^ 2 * p ω) +
          ((ε ^ 3 * coeffA2 f * t ^ 2 * 2) *
            (contrastRatio p hA hB ω * (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω) -
            ((ε ^ 3 * coeffA2 f * t ^ 2) *
              ((contrastRatio p hA hB ω) ^ 2 *
                (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω) +
            (ε ^ 3 * coeffA3 f * t ^ 3) * ((contrastRatio p hA hB ω) ^ 3 * p ω))) := by
      ext ω; simp only [main_integrand]; ring
    rw [hdecomp]
    dsimp only
    rw [integral_add _ _, integral_sub _ _, integral_add _ _]
    · rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        quadraticMoment_def, cubicMoment_def]
      simp only [M_val, K_val]
      ring
    · exact hintK.const_mul _
    · exact hintL.const_mul _
    · exact hintM.const_mul _
    · exact (hintK.const_mul _).add (hintL.const_mul _)
    · exact hintJ.const_mul _
    · exact (hintM.const_mul _).sub ((hintK.const_mul _).add (hintL.const_mul _))
  have hae_diff : ∀ᵐ ω ∂μ, |pt ω * f (r ε ω / pt ω) - main_integrand ω| ≤ η * |ε| ^ 3 * p ω := by
    filter_upwards [hconv, hhA_b.ae_le hp_prob, hhB_b.ae_le hp_prob, hBA_b.ae_le hp_prob,
      hBB_b.ae_le hp_prob, hr_b.ae_le hp_prob, hs_b.ae_le hp_prob] with
      ω hω_conv hωA hωB hωBA hωBB hωr hωs
    obtain ⟨hzr_small, _⟩ := hω_conv t ht
    have hpω : 0 < p ω := hp.2.1 ω
    have huA : |ratioPerturb p hA ω| ≤ M := by
      rw [ratioPerturb_apply, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωA.trans (by gcongr)
    have huB : |ratioPerturb p hB ω| ≤ M := by
      rw [ratioPerturb_apply, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωB.trans (by gcongr)
    have hbA : |ratioPerturb p BA ω| ≤ M := by
      rw [ratioPerturb_apply, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]
      exact hωBA.trans (by gcongr)
    have hbB : |ratioPerturb p BB ω| ≤ M := by
      rw [ratioPerturb_apply, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]
      exact hωBB.trans (by gcongr)
    have hρA : |(r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω)) / p ω| ≤ η_rem * |ε| ^ 2 := by
      rw [abs_div, abs_of_pos hpω, div_le_iff₀ hpω]
      exact hωr.trans (mul_le_mul_of_nonneg_right (by simpa [abs_sq] using hr_o) (le_of_lt hpω))
    have hρB : |(s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω)) / p ω| ≤ η_rem * |ε| ^ 2 := by
      rw [abs_div, abs_of_pos hpω, div_le_iff₀ hpω]
      exact hωs.trans (mul_le_mul_of_nonneg_right (by simpa [abs_sq] using hs_o) (le_of_lt hpω))
    have hr_ratio : r ε ω / p ω = 1 + ε * ratioPerturb p hA ω + ε ^ 2 * ratioPerturb p BA ω +
        (r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω)) / p ω := by
      simp only [ratioPerturb_apply]; field_simp [ne_of_gt hpω]; ring
    have hs_ratio : s ε ω / p ω = 1 + ε * ratioPerturb p hB ω + ε ^ 2 * ratioPerturb p BB ω +
        (s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω)) / p ω := by
      simp only [ratioPerturb_apply]; field_simp [ne_of_gt hpω]; ring
    have hpt_ratio : pt ω / p ω = 1 +
        ε * (ratioPerturb p hA ω + t * (ratioPerturb p hB ω - ratioPerturb p hA ω)) +
        ε ^ 2 * (ratioPerturb p BA ω + t * (ratioPerturb p BB ω - ratioPerturb p BA ω)) +
        ((1 - t) * ((r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω)) / p ω) +
          t * ((s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω)) / p ω)) := by
      have : pt ω / p ω = (1 - t) * (r ε ω / p ω) + t * (s ε ω / p ω) := by
        simp only [pt, segmentDensity_apply]; ring
      rw [this, hr_ratio, hs_ratio]; ring
    have hpt_close : |pt ω / p ω - 1| ≤ 1 / 2 := by
      have hε_M : |ε| * (3 * M) ≤ 3 / 16 := by
        have h1 : |ε| ≤ 1 / (16 * (M + 1)) := hε_le.trans (min_le_left _ _)
        calc |ε| * (3 * M) ≤ (1 / (16 * (M + 1))) * (3 * M) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ (1 / (16 * (M + 1))) * (3 * (M + 1)) := by gcongr; linarith
          _ = 3 / 16 := by field_simp [show M + 1 ≠ 0 by linarith]
      have hε2_M : |ε| ^ 2 * (3 * M) ≤ 3 / 16 := by
        calc |ε| ^ 2 * (3 * M) = |ε| * (|ε| * (3 * M)) := by ring
          _ ≤ 1 * (3 / 16) := mul_le_mul hε1 hε_M (by positivity) zero_le_one
          _ = 3 / 16 := one_mul _
      have hnu :
          |ratioPerturb p hA ω + t * (ratioPerturb p hB ω - ratioPerturb p hA ω)| ≤ 3 * M := by
        have hΔ : |ratioPerturb p hB ω - ratioPerturb p hA ω| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [huA, huB])
        calc _ ≤ |ratioPerturb p hA ω| +
              |t * (ratioPerturb p hB ω - ratioPerturb p hA ω)| := abs_add_le _ _
          _ = |ratioPerturb p hA ω| + |t| * |ratioPerturb p hB ω - ratioPerturb p hA ω| := by
              rw [abs_mul]
          _ ≤ M + 1 * (2 * M) := by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
          _ = 3 * M := by ring
      have hct :
          |ratioPerturb p BA ω + t * (ratioPerturb p BB ω - ratioPerturb p BA ω)| ≤ 3 * M := by
        have hbd : |ratioPerturb p BB ω - ratioPerturb p BA ω| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hbA, hbB])
        calc _ ≤ |ratioPerturb p BA ω| +
              |t * (ratioPerturb p BB ω - ratioPerturb p BA ω)| := abs_add_le _ _
          _ = |ratioPerturb p BA ω| + |t| * |ratioPerturb p BB ω - ratioPerturb p BA ω| := by
              rw [abs_mul]
          _ ≤ M + 1 * (2 * M) := by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
          _ = 3 * M := by ring
      have hρt : |(1 - t) * ((r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω)) / p ω) +
          t * ((s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω)) / p ω)| ≤ 1 / 16 := by
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        calc _ ≤ |(1 - t) * _| + |t * _| := abs_add_le _ _
          _ = (1 - t) * |_ / p ω| + t * |_ / p ω| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
          _ ≤ (1 - t) * (η_rem * |ε| ^ 2) + t * (η_rem * |ε| ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hρA h1t) (mul_le_mul_of_nonneg_left hρB ht.1)
          _ = η_rem * |ε| ^ 2 := by ring
          _ ≤ 1 * (1 / 16) := by
              refine mul_le_mul hη_rem1 ?_ (sq_nonneg _) zero_le_one
              have h1 : |ε| ≤ 1 / 16 :=
                hε_le.trans ((min_le_left _ _).trans
                  (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith))
              calc |ε| ^ 2 = |ε| * |ε| := sq _
                _ ≤ (1 / 16) * (1 / 16) := mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)
                _ ≤ 1 / 16 := by norm_num
          _ = 1 / 16 := one_mul _
      have heq1 : pt ω / p ω - 1 =
          ε * (ratioPerturb p hA ω + t * (ratioPerturb p hB ω - ratioPerturb p hA ω)) +
          ε ^ 2 * (ratioPerturb p BA ω + t * (ratioPerturb p BB ω - ratioPerturb p BA ω)) +
          ((1 - t) * ((r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω)) / p ω) +
            t * ((s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω)) / p ω)) := by
        rw [hpt_ratio]; ring
      rw [heq1]
      calc _ ≤ |ε * _| + |ε ^ 2 * _| + |_ + _| := by
            calc _ ≤ |ε * _ + ε ^ 2 * _| + |_ + _| := abs_add_le _ _
              _ ≤ |ε * _| + |ε ^ 2 * _| + |_ + _| := by gcongr; exact abs_add_le _ _
        _ = |ε| * |_| + |ε| ^ 2 * |_| + |_ + _| := by rw [abs_mul, abs_mul, abs_pow]
        _ ≤ |ε| * (3 * M) + |ε| ^ 2 * (3 * M) + 1 / 16 :=
            add_le_add
              (add_le_add (mul_le_mul_of_nonneg_left hnu (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hct (sq_nonneg _)))
              hρt
        _ ≤ 3 / 16 + 3 / 16 + 1 / 16 := by linarith [hε_M, hε2_M]
        _ ≤ 1 / 2 := by norm_num
    have hpt_div_ge : 1 / 2 ≤ pt ω / p ω := by rw [abs_le] at hpt_close; linarith [hpt_close.1]
    have hpt_div_le : pt ω / p ω ≤ 3 / 2 := by rw [abs_le] at hpt_close; linarith [hpt_close.2]
    have hzr_le_δ : |r ε ω / pt ω - 1| ≤ δ_f :=
      hzr_small.trans ((min_le_left _ _).trans (half_le_self (le_of_lt hδ_f)))
    have htf_zr := (htf (r ε ω / pt ω - 1) hzr_le_δ).1
    have h1zr : 1 + (r ε ω / pt ω - 1) = r ε ω / pt ω := by ring
    rw [h1zr] at htf_zr
    have hrat_eq : (r ε ω / p ω) / (pt ω / p ω) = r ε ω / pt ω :=
      div_div_div_cancel_right₀ (ne_of_gt hpω) (r ε ω) (pt ω)
    rw [← hrat_eq, sub_sub] at htf_zr
    have hpt_bound := pointwise_fDiv_ratio_bound hM rfl hη_f rfl hη_rem hη_rem1
      (min_le_right _ _) ht hε1 hε_le huA huB hbA hbB hρA hρB hpt_div_ge hpt_div_le
      hr_ratio hpt_ratio htf_zr
    rw [hrat_eq] at hpt_bound
    have hprod : pt ω * f (r ε ω / pt ω) - main_integrand ω =
        ((pt ω / p ω) * f (r ε ω / pt ω) -
          (ε ^ 2 * (coeffA2 f * t ^ 2 * (ratioPerturb p hB ω - ratioPerturb p hA ω) ^ 2) +
            ε ^ 3 * (coeffA2 f * t ^ 2 *
              (2 * ((ratioPerturb p hB ω - ratioPerturb p hA ω) *
                (ratioPerturb p BB ω - ratioPerturb p BA ω)) -
                (ratioPerturb p hB ω - ratioPerturb p hA ω) ^ 2 *
                  (ratioPerturb p hA ω + t * (ratioPerturb p hB ω - ratioPerturb p hA ω))) -
              coeffA3 f * t ^ 3 * (ratioPerturb p hB ω - ratioPerturb p hA ω) ^ 3))) * p ω := by
      have : pt ω = (pt ω / p ω) * p ω := (div_mul_cancel₀ _ (ne_of_gt hpω)).symm
      conv_lhs => arg 1; arg 1; rw [this]
      simp only [main_integrand, contrastRatio_apply]
      ring
    rw [hprod, abs_mul, abs_of_pos hpω]
    exact mul_le_mul_of_nonneg_right hpt_bound (le_of_lt hpω)
  have hdiff_int : Integrable (fun ω ↦ pt ω * f (r ε ω / pt ω) - main_integrand ω) μ := by
    have hpt_m : Measurable pt := by
      have heq : pt = fun ω ↦ (1 - t) * r ε ω + t * s ε ω := by
        ext ω; simp only [pt, segmentDensity_apply]
      rw [heq]; exact (measurable_const.mul (hr_meas ε)).add (measurable_const.mul (hs_meas ε))
    have hrat_pos : ∀ᵐ ω ∂μ, r ε ω / pt ω ∈ Ioi (0 : ℝ) := by
      filter_upwards [hconv] with ω hω_conv
      obtain ⟨hzr, _⟩ := hω_conv t ht
      have hdm : δ_min ≤ 1 / 2 := min_le_right _ _
      rw [abs_le] at hzr
      rw [mem_Ioi]; linarith [hzr.1]
    have hf_cont : ContinuousOn f (Ioi (0 : ℝ)) := by
      simpa [interior_Ioi] using ConvexOn.continuousOn_interior hf.1
    have h_fexp_cont : Continuous (fun y : ℝ ↦ f (Real.exp y)) :=
      hf_cont.comp_continuous Real.continuous_exp (fun y ↦ Real.exp_pos y)
    have hm_comp : Measurable (fun ω ↦ f (Real.exp (Real.log (r ε ω / pt ω)))) :=
      h_fexp_cont.measurable.comp (Real.measurable_log.comp ((hr_meas ε).div hpt_m))
    have hae_eq : (fun ω ↦ f (Real.exp (Real.log (r ε ω / pt ω)))) =ᵐ[μ]
        (fun ω ↦ f (r ε ω / pt ω)) :=
      hrat_pos.mono fun ω hω ↦ by dsimp only; rw [Real.exp_log hω]
    have hm1 : AEStronglyMeasurable (fun ω ↦ pt ω * f (r ε ω / pt ω)) μ :=
      hpt_m.aestronglyMeasurable.mul (hm_comp.aestronglyMeasurable.congr hae_eq)
    have hm2 : Measurable main_integrand := by
      unfold main_integrand
      simp only [contrastRatio_apply, ratioPerturb_apply]
      have := hhA.1; have := hhB.1; have := hBA.1; have := hBB.1; have := hp.1
      fun_prop
    refine (hp.2.2.1.const_mul (η * |ε| ^ 3)).mono' (hm1.sub hm2.aestronglyMeasurable) ?_
    filter_upwards [hae_diff] with ω hω
    rwa [Real.norm_eq_abs]
  have hfdiv_int : Integrable (fun ω ↦ pt ω * f (r ε ω / pt ω)) μ := by
    have heq : (fun ω ↦ pt ω * f (r ε ω / pt ω)) =
        fun ω ↦ main_integrand ω + (pt ω * f (r ε ω / pt ω) - main_integrand ω) := by
      ext ω; ring
    rw [heq]; exact hmain_int.add hdiff_int
  have hint_sub : fDiv μ f (r ε) pt - ∫ ω, main_integrand ω ∂μ =
      ∫ ω, (pt ω * f (r ε ω / pt ω) - main_integrand ω) ∂μ := by
    rw [fDiv_def]; exact (integral_sub hfdiv_int hmain_int).symm
  rw [← hmain_eq, hint_sub]
  calc |∫ ω, (pt ω * f (r ε ω / pt ω) - main_integrand ω) ∂μ|
      ≤ ∫ ω, |pt ω * f (r ε ω / pt ω) - main_integrand ω| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, η * |ε| ^ 3 * p ω ∂μ :=
        integral_mono_ae hdiff_int.abs (hp.2.2.1.const_mul _) hae_diff
    _ = η * |ε| ^ 3 * ∫ ω, p ω ∂μ := integral_const_mul _ _
    _ = η * |ε| ^ 3 := by rw [hp.2.2.2, mul_one]

/-- Uniform third-order expansion of `D_f(s^ε ‖ (1 - t) r^ε + t s^ε)` for `t ∈ [0, 1]`,
obtained by swapping `(r, hA, BA, t) ↔ (s, hB, BB, 1 - t)` in `fDiv_left_asymptotic`. -/
lemma fDiv_right_asymptotic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} {p hA BA hB BB : Ω → ℝ} {r s : ℝ → Ω → ℝ}
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hr : LocalChartPerturbation μ p hA BA r)
    (hs : LocalChartPerturbation μ p hB BB s) :
    ∀ η > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |fDiv μ f (s ε) (segmentDensity (r ε) (s ε) t) -
        (ε ^ 2 * (coeffA2 f * (1 - t) ^ 2 * quadraticMoment μ p hA hB) +
          ε ^ 3 * (coeffA2 f * (1 - t) ^ 2 *
            (2 * (∫ ω, contrastRatio p hA hB ω *
              (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω ∂μ) -
              (∫ ω, (contrastRatio p hA hB ω) ^ 2 *
                (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω ∂μ)) +
            coeffA3 f * (1 - t) ^ 3 * cubicMoment μ p hA hB))| ≤ η * |ε| ^ 3 := by
  intro η hη
  filter_upwards [fDiv_left_asymptotic hp hf hs hr η hη] with ε hε t ht
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hseg : segmentDensity (s ε) (r ε) (1 - t) = segmentDensity (r ε) (s ε) t := by
    ext ω; simp only [segmentDensity_apply]; ring
  have hJ : quadraticMoment μ p hB hA = quadraticMoment μ p hA hB := by
    rw [quadraticMoment_def, quadraticMoment_def]
    congr 1; ext ω; simp only [contrastRatio_apply, ratioPerturb_apply]; ring
  have hL : cubicMoment μ p hB hA = -cubicMoment μ p hA hB := by
    rw [cubicMoment_def, cubicMoment_def, ← integral_neg]
    congr 1; ext ω; simp only [contrastRatio_apply, ratioPerturb_apply]; ring
  have hM : (∫ ω, contrastRatio p hB hA ω *
      (ratioPerturb p BA ω - ratioPerturb p BB ω) * p ω ∂μ) =
      ∫ ω, contrastRatio p hA hB ω *
        (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω ∂μ := by
    congr 1; ext ω; simp only [contrastRatio_apply, ratioPerturb_apply]; ring
  have hK : (∫ ω, (contrastRatio p hB hA ω) ^ 2 *
      (ratioPerturb p hB ω + (1 - t) * contrastRatio p hB hA ω) * p ω ∂μ) =
      ∫ ω, (contrastRatio p hA hB ω) ^ 2 *
        (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω ∂μ := by
    congr 1; ext ω; simp only [contrastRatio_apply, ratioPerturb_apply]; ring
  have hmain := hε (1 - t) h1t
  rw [hseg, hJ, hL, hM, hK] at hmain
  convert hmain using 2
  ring

/-- Uniform third-order expansion of the balancing residual
`Φ_ε(t) = a D_f(r^ε ‖ p_t^ε) - b D_f(s^ε ‖ p_t^ε) = ε^2 Φ_2(t) + ε^3 Φ_3(t) + o(ε^3)`
for `t ∈ [0, 1]`. -/
lemma balancingResidual_asymptotic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} {p hA BA hB BB : Ω → ℝ} {r s : ℝ → Ω → ℝ} (a b : ℝ)
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hr : LocalChartPerturbation μ p hA BA r)
    (hs : LocalChartPerturbation μ p hB BB s) :
    ∀ η > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |balancingResidual μ f r s a b ε t -
        (ε ^ 2 * quadBalancePhi2 μ f p hA hB a b t +
          ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b t)| ≤ η * |ε| ^ 3 := by
  intro η hη
  set C := |a| + |b| + 1
  have hC : 0 < C := by positivity
  have hηC : 0 < η / C := by positivity
  filter_upwards [fDiv_left_asymptotic hp hf hr hs (η / C) hηC,
    fDiv_right_asymptotic hp hf hr hs (η / C) hηC] with ε hL hR t ht
  have hL_t := hL t ht
  have hR_t := hR t ht
  have hdecomp : balancingResidual μ f r s a b ε t -
      (ε ^ 2 * quadBalancePhi2 μ f p hA hB a b t +
        ε ^ 3 * cubicBalancePhi3 μ f p hA hB BA BB a b t) =
      a * (fDiv μ f (r ε) (segmentDensity (r ε) (s ε) t) -
        (ε ^ 2 * (coeffA2 f * t ^ 2 * quadraticMoment μ p hA hB) +
          ε ^ 3 * (coeffA2 f * t ^ 2 *
            (2 * (∫ ω, contrastRatio p hA hB ω *
              (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω ∂μ) -
              (∫ ω, (contrastRatio p hA hB ω) ^ 2 *
                (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω ∂μ)) -
            coeffA3 f * t ^ 3 * cubicMoment μ p hA hB))) -
      b * (fDiv μ f (s ε) (segmentDensity (r ε) (s ε) t) -
        (ε ^ 2 * (coeffA2 f * (1 - t) ^ 2 * quadraticMoment μ p hA hB) +
          ε ^ 3 * (coeffA2 f * (1 - t) ^ 2 *
            (2 * (∫ ω, contrastRatio p hA hB ω *
              (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω ∂μ) -
              (∫ ω, (contrastRatio p hA hB ω) ^ 2 *
                (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω ∂μ)) +
            coeffA3 f * (1 - t) ^ 3 * cubicMoment μ p hA hB))) := by
    rw [balancingResidual_def, quadBalancePhi2_def, cubicBalancePhi3_def]
    dsimp only
    ring
  rw [hdecomp]
  calc _ ≤ |a * _| + |b * _| := abs_sub _ _
    _ = |a| * |fDiv μ f (r ε) (segmentDensity (r ε) (s ε) t) - _| +
        |b| * |fDiv μ f (s ε) (segmentDensity (r ε) (s ε) t) - _| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * ((η / C) * |ε| ^ 3) + |b| * ((η / C) * |ε| ^ 3) := by gcongr
    _ = ((|a| + |b|) / C) * (η * |ε| ^ 3) := by ring
    _ ≤ 1 * (η * |ε| ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (le_of_lt hη) (pow_nonneg (abs_nonneg _) 3))
        rw [div_le_one hC]; simp [C]
    _ = η * |ε| ^ 3 := one_mul _

end

end Papers.arxiv_2608_01420
