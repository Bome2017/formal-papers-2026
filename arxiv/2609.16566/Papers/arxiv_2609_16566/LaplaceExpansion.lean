module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.PerturbationParams
public import PaperLib.Probability.Distributions.LaplaceConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Second-Order Discrete Laplace Expansion and Exponential Limit

This module proves the quantitative second-order Laplace-transform expansion (`Theorem 1.3` /
`Theorem 4.4`) for normalized completion times under discrete memoryless catastrophe, where the
first-order error vanishes identically by `1 + α - β = 0`, and deduces weak convergence to `Exp(1)`
as `p → 0` (`Corollary 4.6`) under standard Lean axioms (`arXiv:2609.16566`, §§1.3, 4.2). It
publicly re-exports `PerturbationParams`.

## Main declarations

* `Papers.arxiv_2609_16566.exists_laplace_expansion_normalizedCompletionLaw`,
  `exists_laplace_expansion_catastropheDecomp` — Theorem 1.3 / Theorem 4.4.
* `Papers.arxiv_2609_16566.tendsto_laplace_normalizedCompletionLaw`,
  `tendsto_normalizedCompletionLaw_expMeasure`,
  `tendstoInDistribution_normalizedCompletionTime_expMeasure` — Corollary 4.6.

## Source correspondence

* `arXiv:2609.16566`, §1.3 Theorem 1.3, §4.2 Theorem 4.4, Corollary 4.6.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Theorem 1.3 / Theorem 4.4: Second-Order Discrete Laplace Expansion -/

private lemma laplace_raw_remainders_le {q p D₁ ε w gu M₁ C_g : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hw0 : 0 < w) (hw1 : w < 1)
    (hM₁ : 0 < M₁) (hCg : 0 < C_g)
    (hsD1_nn : 0 ≤ (1 - q) * D₁) (hsD1_le : (1 - q) * D₁ ≤ M₁)
    (hgu_nn : 0 ≤ gu) (hgu_le : gu ≤ p)
    (hrw_nn : 0 ≤ w - (1 - ε)) (hrw_le : w - (1 - ε) ≤ ε ^ 2 / 2)
    (hrg_nn : 0 ≤ gu - (p - (1 - q) * D₁ * ε))
    (hrg_le : gu - (p - (1 - q) * D₁ * ε) ≤ C_g * ε ^ 2) :
    |(gu - (p - (1 - q) * D₁ * ε)) * (q + (1 - q) * ε) - (1 - q) ^ 2 * D₁ * ε ^ 2 -
        gu * (1 - q) * (w - (1 - ε))| ≤ (C_g + M₁ + 1 / 2) * ε ^ 2 ∧
      |-(1 - q * p) * (w - (1 - ε)) + q * ((1 - q) * D₁) * ε * (1 - w) +
          q * w * (gu - (p - (1 - q) * D₁ * ε))| ≤ (C_g + M₁ + 1 / 2) * ε ^ 2 := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hq_pos : 0 < q := hq.1
  set r_w := w - (1 - ε)
  set r_g := gu - (p - (1 - q) * D₁ * ε)
  refine ⟨?_, ?_⟩
  · have hqs : |q + (1 - q) * ε| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith [hq.2, hε1]
    have ht1 : |r_g * (q + (1 - q) * ε)| ≤ C_g * ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg hrg_nn]
      exact (mul_le_mul hrg_le hqs (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have ht2 : |(1 - q) ^ 2 * D₁ * ε ^ 2| ≤ M₁ * ε ^ 2 := by
      have hsq_nn : 0 ≤ (1 - q) * ((1 - q) * D₁) * ε ^ 2 := by positivity
      rw [show (1 - q) ^ 2 * D₁ * ε ^ 2 = (1 - q) * ((1 - q) * D₁) * ε ^ 2 by ring,
        abs_of_nonneg hsq_nn]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) hsD1_le hsD1_nn zero_le_one) (sq_nonneg ε)).trans_eq (by ring)
    have ht3 : |gu * (1 - q) * r_w| ≤ (1 / 2 : ℝ) * ε ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hgu_nn hs_pos.le) hrw_nn)]
      have hgu1 : gu * (1 - q) ≤ 1 := by nlinarith [hgu_le, hp.2, hq.1]
      exact (mul_le_mul hgu1 hrw_le hrw_nn zero_le_one).trans_eq (by ring)
    have htri1 := abs_sub (r_g * (q + (1 - q) * ε) - (1 - q) ^ 2 * D₁ * ε ^ 2)
      (gu * (1 - q) * r_w)
    have htri2 := abs_sub (r_g * (q + (1 - q) * ε)) ((1 - q) ^ 2 * D₁ * ε ^ 2)
    linarith
  · have ht1 : |-(1 - q * p) * r_w| ≤ (1 / 2 : ℝ) * ε ^ 2 := by
      have hsub_pos : 0 < 1 - q * p := by nlinarith [hq.2, hp.2]
      have hsub_le : 1 - q * p ≤ 1 := by nlinarith [hq_pos, hp.1]
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos hsub_pos, abs_of_nonneg hrw_nn]
      exact (mul_le_mul hsub_le hrw_le hrw_nn zero_le_one).trans_eq (by ring)
    have h1w_nn : 0 ≤ 1 - w := sub_nonneg.mpr hw1.le
    have h1w_le : 1 - w ≤ ε := by linarith
    have ht2 : |q * ((1 - q) * D₁) * ε * (1 - w)| ≤ M₁ * ε ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hqM : q * ((1 - q) * D₁) ≤ M₁ :=
        (mul_le_mul hq.2.le hsD1_le hsD1_nn zero_le_one).trans_eq (one_mul M₁)
      have hew : ε * (1 - w) ≤ ε ^ 2 := by nlinarith
      calc
        q * ((1 - q) * D₁) * ε * (1 - w) = (q * ((1 - q) * D₁)) * (ε * (1 - w)) := by ring
        _ ≤ M₁ * ε ^ 2 := mul_le_mul hqM hew (mul_nonneg hε0.le h1w_nn) hM₁.le
    have ht3 : |q * w * r_g| ≤ C_g * ε ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hqw1 : q * w ≤ 1 := by nlinarith [hq.2, hw1]
      exact (mul_le_mul hqw1 hrg_le hrg_nn zero_le_one).trans_eq (one_mul _)
    have htri1 := abs_add_le (-(1 - q * p) * r_w + q * ((1 - q) * D₁) * ε * (1 - w))
      (q * w * r_g)
    have htri2 := abs_add_le (-(1 - q * p) * r_w) (q * ((1 - q) * D₁) * ε * (1 - w))
    linarith

private lemma laplace_ratio_bound {α θ p K R_N R_D : ℝ}
    (hθ : 0 < θ) (hp : 0 ≤ p) (hK : 0 ≤ K) (hα : |α| ≤ 1 / 4)
    (hRN : |R_N| ≤ K * p * θ ^ 2) (hRD : |R_D| ≤ K * p * θ ^ 2)
    (hRD_lin : |R_D| ≤ (1 / 4 : ℝ) * (1 + θ)) :
    0 < 1 + (1 + α) * θ + R_D ∧
      |(1 + α * θ + R_N) / (1 + (1 + α) * θ + R_D) - 1 / (1 + θ) - α * θ ^ 2 / (1 + θ) ^ 2| ≤
        2 * (|α| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) + (4 * K) * (p * θ ^ 2 / (1 + θ)) := by
  set D_star := 1 + (1 + α) * θ + R_D with hD_def
  have h1θ : 0 < 1 + θ := by linarith
  have h1θ_ne : 1 + θ ≠ 0 := h1θ.ne'
  have hD_ge : (1 / 2 : ℝ) * (1 + θ) ≤ D_star := by
    have hα1 : -(1 / 4 : ℝ) * θ ≤ α * θ := by nlinarith [(abs_le.mp hα).1]
    rw [hD_def]; linarith [(abs_le.mp hRD_lin).1]
  have hD_pos : 0 < D_star := by linarith
  have hD_ne : D_star ≠ 0 := hD_pos.ne'
  refine ⟨hD_pos, ?_⟩
  have halg : (1 + α * θ + R_N) / D_star - 1 / (1 + θ) - α * θ ^ 2 / (1 + θ) ^ 2 =
      -(α ^ 2 * θ ^ 3) / (D_star * (1 + θ) ^ 2) +
        ((1 + θ) ^ 2 * R_N - (1 + θ + α * θ ^ 2) * R_D) / (D_star * (1 + θ) ^ 2) := by
    field_simp
    rw [hD_def]; ring
  rw [halg]
  have hden_ge : (1 / 2 : ℝ) * (1 + θ) ^ 3 ≤ D_star * (1 + θ) ^ 2 := by
    calc
      (1 / 2 : ℝ) * (1 + θ) ^ 3 = ((1 / 2 : ℝ) * (1 + θ)) * (1 + θ) ^ 2 := by ring
      _ ≤ D_star * (1 + θ) ^ 2 := mul_le_mul_of_nonneg_right hD_ge (sq_nonneg _)
  have hden_pos : 0 < D_star * (1 + θ) ^ 2 := mul_pos hD_pos (sq_pos_of_pos h1θ)
  have ht1 : |-(α ^ 2 * θ ^ 3) / (D_star * (1 + θ) ^ 2)| ≤
      2 * (|α| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) := by
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg α), abs_of_pos (pow_pos hθ 3),
      abs_of_pos hden_pos, ← sq_abs, div_le_iff₀ hden_pos]
    calc
      |α| ^ 2 * θ ^ 3 = (2 * (|α| ^ 2 * θ ^ 3 / (1 + θ) ^ 3)) * ((1 / 2 : ℝ) * (1 + θ) ^ 3) := by
          field_simp
      _ ≤ (2 * (|α| ^ 2 * θ ^ 3 / (1 + θ) ^ 3)) * (D_star * (1 + θ) ^ 2) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have ht2 : |((1 + θ) ^ 2 * R_N - (1 + θ + α * θ ^ 2) * R_D) / (D_star * (1 + θ) ^ 2)| ≤
      (4 * K) * (p * θ ^ 2 / (1 + θ)) := by
    have hcoeff : |1 + θ + α * θ ^ 2| ≤ (1 + θ) ^ 2 := by
      have h1 := abs_add_le (1 + θ) (α * θ ^ 2)
      rw [abs_of_pos h1θ, abs_mul, abs_of_pos (sq_pos_of_pos hθ)] at h1
      nlinarith [hα, sq_nonneg θ]
    have hnum : |(1 + θ) ^ 2 * R_N - (1 + θ + α * θ ^ 2) * R_D| ≤
        2 * (1 + θ) ^ 2 * (K * p * θ ^ 2) := by
      calc
        |(1 + θ) ^ 2 * R_N - (1 + θ + α * θ ^ 2) * R_D|
            ≤ |(1 + θ) ^ 2 * R_N| + |(1 + θ + α * θ ^ 2) * R_D| := abs_sub _ _
        _ = (1 + θ) ^ 2 * |R_N| + |1 + θ + α * θ ^ 2| * |R_D| := by
              rw [abs_mul, abs_of_pos (sq_pos_of_pos h1θ), abs_mul]
        _ ≤ (1 + θ) ^ 2 * (K * p * θ ^ 2) + (1 + θ) ^ 2 * (K * p * θ ^ 2) := by gcongr
        _ = 2 * (1 + θ) ^ 2 * (K * p * θ ^ 2) := by ring
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc
      |(1 + θ) ^ 2 * R_N - (1 + θ + α * θ ^ 2) * R_D|
          ≤ 2 * (1 + θ) ^ 2 * (K * p * θ ^ 2) := hnum
      _ = ((4 * K) * (p * θ ^ 2 / (1 + θ))) * ((1 / 2 : ℝ) * (1 + θ) ^ 3) := by field_simp; ring
      _ ≤ ((4 * K) * (p * θ ^ 2 / (1 + θ))) * (D_star * (1 + θ) ^ 2) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

/-- **Theorem 1.3 / Theorem 4.4 (Discrete Laplace Expansion)**. For every fixed `q ∈ (0, 1)`, there
exist positive constants `p₀, ε₀, C₁, C₂` depending only on `q` such that for every positive-integer
probability law `π` (`π {0} = 0`) with `memSuccessProb π q ≤ p₀` and every `θ > 0` with
`θ * memSuccessProb π q * q / (1 - memSuccessProb π q) ≤ ε₀`,
`|E[e^{-θ W}] - 1 / (1 + θ) - α θ^2 / (1 + θ)^2| ≤ C₁ |α|^2 θ^3 / (1 + θ)^3 + C₂ p θ^2 / (1 + θ)`.
-/
theorem exists_laplace_expansion_normalizedCompletionLaw {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ p₀ > 0, ∃ ε₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (π : Measure ℕ) [IsProbabilityMeasure π],
        π {0} = 0 → memSuccessProb π q ≤ p₀ → ∀ θ : ℝ, 0 < θ →
          θ * memSuccessProb π q * q / (1 - memSuccessProb π q) ≤ ε₀ →
          |(∫ x, Real.exp (-θ * x) ∂(normalizedCompletionLaw π q)) -
              1 / (1 + θ) - memAlpha π q * θ ^ 2 / (1 + θ) ^ 2| ≤
            C₁ * (|memAlpha π q| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) +
              C₂ * (memSuccessProb π q * θ ^ 2 / (1 + θ)) := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hq_pos : 0 < q := hq.1
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have ha_pos : 0 < |Real.log (1 - q)| := abs_pos.mpr (Real.log_neg hs_pos (by linarith)).ne
  obtain ⟨C_α, hCα_pos, hCα⟩ := abs_memAlpha_le_sqrt hq
  have hCα_ne : C_α ≠ 0 := hCα_pos.ne'
  let M₁ := (1 : ℝ) / (Real.exp 1 * |Real.log (1 - q)|)
  let C_g := 2 / (Real.exp 1 * |Real.log (1 - q)|) ^ 2
  let K_q := 4 * q * (C_g + M₁ + 1 / 2)
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; positivity
  have hCg_pos : 0 < C_g := by dsimp [C_g]; positivity
  have hKq_pos : 0 < K_q := by dsimp [K_q]; positivity
  have hKq_ne : K_q ≠ 0 := hKq_pos.ne'
  let p₀ := min (1 / 2) (1 / (4 * C_α) ^ 2)
  let ε₀ := min 1 (q / (4 * K_q))
  refine ⟨p₀, lt_min (by norm_num) (by positivity), ε₀, lt_min zero_lt_one (by positivity),
    2, by norm_num, 4 * K_q, by positivity, ?_⟩
  intro π _ hπ0 hp_le θ hθ hε_le
  have hp_mem := memSuccessProb_mem_Ioo hπ0 hq
  have hp_pos : 0 < memSuccessProb π q := hp_mem.1
  have hp_ne : memSuccessProb π q ≠ 0 := hp_pos.ne'
  have hp_half : memSuccessProb π q ≤ 1 / 2 := hp_le.trans (min_le_left _ _)
  have hp1_pos : 0 < 1 - memSuccessProb π q := by linarith [hp_mem.2]
  have hp1_ne : 1 - memSuccessProb π q ≠ 0 := hp1_pos.ne'
  have hα_quarter : |memAlpha π q| ≤ 1 / 4 := by
    have hsqrt_le : Real.sqrt (memSuccessProb π q) ≤ 1 / (4 * C_α) := by
      calc
        Real.sqrt (memSuccessProb π q)
            ≤ Real.sqrt (1 / (4 * C_α) ^ 2) := Real.sqrt_le_sqrt (hp_le.trans (min_le_right _ _))
        _ = 1 / (4 * C_α) := by rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), ← one_div]
    calc
      |memAlpha π q| ≤ C_α * Real.sqrt (memSuccessProb π q) := hCα π hπ0 hp_half
      _ ≤ C_α * (1 / (4 * C_α)) := by gcongr
      _ = 1 / 4 := by field_simp
  let ε := θ * memSuccessProb π q * q / (1 - memSuccessProb π q)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let w := Real.exp (-ε)
  have hw_pos : 0 < w := Real.exp_pos _
  have hw_lt_one : w < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlaplace_eq : ∫ x, Real.exp (-θ * x) ∂(normalizedCompletionLaw π q) =
      pgf id (memorylessCompletionLaw π q) w := by
    rw [integral_exp_neg_normalizedCompletionLaw_eq_pgf]
    congr 2; dsimp [ε]; rw [memMean_apply]; field_simp
  rw [hlaplace_eq, pgf_memorylessCompletionLaw hπ0 hq ⟨by linarith, hw_lt_one.le⟩]
  obtain ⟨hrw_nn, hrw_le⟩ := exp_neg_sub_linear_bounds hε_pos.le
  obtain ⟨hrg_nn, hrg_le⟩ := pgf_exp_neg_sub_linear_bounds π hq hε_pos.le
  have hsD1_nn : 0 ≤ (1 - q) * memJet π q 1 := mul_nonneg hs_pos.le (memJet_nonneg π hq 1)
  have hsD1_le : (1 - q) * memJet π q 1 ≤ M₁ := by simpa [M₁] using pow_mul_memJet_le π hq le_rfl
  have hws_nn : 0 ≤ w * (1 - q) := mul_nonneg hw_pos.le hs_pos.le
  have hws_le : w * (1 - q) ≤ 1 - q := mul_le_of_le_one_left hs_pos.le hw_lt_one.le
  have hgu_nn : 0 ≤ pgf id π (w * (1 - q)) := by
    rw [pgf_def]; exact integral_nonneg fun n ↦ pow_nonneg hws_nn n
  have hgu_le_p : pgf id π (w * (1 - q)) ≤ memSuccessProb π q := by
    rw [memSuccessProb_apply, pgf_def, pgf_def]
    exact integral_mono
      (integrable_pow_of_abs_le_one aemeasurable_id (abs_le.mpr ⟨by linarith, by linarith⟩))
      (integrable_pow_of_abs_le_one aemeasurable_id (abs_le.mpr ⟨by linarith, by linarith⟩))
      fun n ↦ pow_le_pow_left₀ hws_nn hws_le n
  obtain ⟨hRN_raw_le, hRD_raw_le⟩ := laplace_raw_remainders_le hq hp_mem hε_pos
    (hε_le.trans (min_le_left _ _)) hw_pos hw_lt_one hM₁_pos hCg_pos hsD1_nn hsD1_le
    hgu_nn hgu_le_p hrw_nn hrw_le hrg_nn hrg_le
  set R_N_raw := (pgf id π (w * (1 - q)) - (memSuccessProb π q - (1 - q) * memJet π q 1 * ε)) *
      (q + (1 - q) * ε) - (1 - q) ^ 2 * memJet π q 1 * ε ^ 2 -
      pgf id π (w * (1 - q)) * (1 - q) * (w - (1 - ε))
  set R_D_raw := -(1 - q * memSuccessProb π q) * (w - (1 - ε)) +
      q * ((1 - q) * memJet π q 1) * ε * (1 - w) +
      q * w * (pgf id π (w * (1 - q)) - (memSuccessProb π q - (1 - q) * memJet π q 1 * ε))
  let R_N := R_N_raw / (memSuccessProb π q * q)
  let R_D := R_D_raw / (memSuccessProb π q * q)
  have hpq_pos : 0 < memSuccessProb π q * q := mul_pos hp_pos hq_pos
  have hnum_poly : pgf id π (w * (1 - q)) * (1 - w * (1 - q)) =
      memSuccessProb π q * q +
        (1 - q) * (memSuccessProb π q - q * memJet π q 1) * ε + R_N_raw := by
    dsimp [R_N_raw]; ring
  have hden_poly : 1 - w + q * w * pgf id π (w * (1 - q)) =
      q * memSuccessProb π q +
        (1 - q * memSuccessProb π q - q * (1 - q) * memJet π q 1) * ε + R_D_raw := by
    dsimp [R_D_raw]; ring
  have hnum_id : pgf id π (w * (1 - q)) * (1 - w * (1 - q)) / (memSuccessProb π q * q) =
      1 + memAlpha π q * θ + R_N := by
    rw [hnum_poly]; dsimp [R_N, ε]; rw [memAlpha_apply]; field_simp
  have hden_id : (1 - w + q * w * pgf id π (w * (1 - q))) / (memSuccessProb π q * q) =
      1 + (1 + memAlpha π q) * θ + R_D := by
    rw [← memBeta_eq_one_add_memAlpha hπ0 hq, hden_poly]; dsimp [R_D, ε]; rw [memBeta_apply]
    field_simp
  have hε_sq_div : ε ^ 2 / (memSuccessProb π q * q) ≤
      4 * q * memSuccessProb π q * θ ^ 2 := by
    have heq : ε ^ 2 / (memSuccessProb π q * q) =
        q * memSuccessProb π q * θ ^ 2 / (1 - memSuccessProb π q) ^ 2 := by
      dsimp [ε]; field_simp
    rw [heq, div_le_iff₀ (sq_pos_of_pos hp1_pos)]
    have h1p_half : (1 / 2 : ℝ) ≤ 1 - memSuccessProb π q := by linarith [hp_half]
    have h1p_sq : (1 / 4 : ℝ) ≤ (1 - memSuccessProb π q) ^ 2 := by
      calc
        (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (1 - memSuccessProb π q) ^ 2 := pow_le_pow_left₀ (by norm_num) h1p_half 2
    calc
      q * memSuccessProb π q * θ ^ 2
          = (4 * q * memSuccessProb π q * θ ^ 2) * (1 / 4 : ℝ) := by ring
      _ ≤ (4 * q * memSuccessProb π q * θ ^ 2) * (1 - memSuccessProb π q) ^ 2 :=
          mul_le_mul_of_nonneg_left h1p_sq (by positivity)
  have hRN_abs : |R_N| ≤ K_q * memSuccessProb π q * θ ^ 2 := by
    dsimp [R_N]; rw [abs_div, abs_of_pos hpq_pos]
    calc
      |R_N_raw| / (memSuccessProb π q * q)
          ≤ (C_g + M₁ + 1 / 2) * (ε ^ 2 / (memSuccessProb π q * q)) := by
            have := div_le_div_of_nonneg_right hRN_raw_le hpq_pos.le
            rwa [mul_div_assoc] at this
      _ ≤ (C_g + M₁ + 1 / 2) * (4 * q * memSuccessProb π q * θ ^ 2) :=
            mul_le_mul_of_nonneg_left hε_sq_div (by positivity)
      _ = K_q * memSuccessProb π q * θ ^ 2 := by dsimp [K_q]; ring
  have hRD_abs : |R_D| ≤ K_q * memSuccessProb π q * θ ^ 2 := by
    dsimp [R_D]; rw [abs_div, abs_of_pos hpq_pos]
    calc
      |R_D_raw| / (memSuccessProb π q * q)
          ≤ (C_g + M₁ + 1 / 2) * (ε ^ 2 / (memSuccessProb π q * q)) := by
            have := div_le_div_of_nonneg_right hRD_raw_le hpq_pos.le
            rwa [mul_div_assoc] at this
      _ ≤ (C_g + M₁ + 1 / 2) * (4 * q * memSuccessProb π q * θ ^ 2) :=
            mul_le_mul_of_nonneg_left hε_sq_div (by positivity)
      _ = K_q * memSuccessProb π q * θ ^ 2 := by dsimp [K_q]; ring
  have hRD_lin : |R_D| ≤ (1 / 4 : ℝ) * (1 + θ) := by
    have hpθ_le : memSuccessProb π q * θ ≤ q / (4 * K_q) / q := by
      have h1 : memSuccessProb π q * θ = (1 - memSuccessProb π q) * ε / q := by
        dsimp [ε]; field_simp
      rw [h1]
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left hε_pos.le (by linarith [hp_pos])).trans
          (hε_le.trans (min_le_right _ _))) hq_pos.le
    calc
      |R_D| ≤ (K_q * (memSuccessProb π q * θ)) * θ := by
            simpa [mul_assoc, sq] using hRD_abs
      _ ≤ (K_q * (q / (4 * K_q) / q)) * (1 + θ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpθ_le hKq_pos.le) (by linarith [hθ])
              hθ.le (by positivity)
      _ = (1 / 4 : ℝ) * (1 + θ) := by field_simp
  obtain ⟨_, hmain⟩ :=
    laplace_ratio_bound hθ hp_pos.le hKq_pos.le hα_quarter hRN_abs hRD_abs hRD_lin
  have hquot : pgf id π (w * (1 - q)) * (1 - w * (1 - q)) /
      (1 - w + q * w * pgf id π (w * (1 - q))) =
      (1 + memAlpha π q * θ + R_N) / (1 + (1 + memAlpha π q) * θ + R_D) := by
    rw [← div_div_div_cancel_right₀ hpq_pos.ne', hnum_id, hden_id]
  rwa [hquot]

/-- Random-variable formulation of Theorem 1.3 / Theorem 4.4 under `IsMemorylessCatastropheDecomp`.
-/
theorem exists_laplace_expansion_catastropheDecomp {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ p₀ > 0, ∃ ε₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (T₀ : Ω → ℕ) (N : Ω → ℕ) (A : ℕ → Ω → ℕ) (B T : Ω → ℕ),
        IsMemorylessCatastropheDecomp P T₀ q N A B T →
        memSuccessProb (P.map T₀) q ≤ p₀ → ∀ θ : ℝ, 0 < θ →
          θ * memSuccessProb (P.map T₀) q * q / (1 - memSuccessProb (P.map T₀) q) ≤ ε₀ →
          |(∫ ω, Real.exp (-θ * ((T ω : ℝ) / memMean (P.map T₀) q)) ∂P) -
              1 / (1 + θ) - memAlpha (P.map T₀) q * θ ^ 2 / (1 + θ) ^ 2| ≤
            C₁ * (|memAlpha (P.map T₀) q| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) +
              C₂ * (memSuccessProb (P.map T₀) q * θ ^ 2 / (1 + θ)) := by
  obtain ⟨p₀, hp₀, ε₀, hε₀, C₁, hC₁, C₂, hC₂, hexp⟩ :=
    exists_laplace_expansion_normalizedCompletionLaw hq
  refine ⟨p₀, hp₀, ε₀, hε₀, C₁, hC₁, C₂, hC₂, ?_⟩
  intro Ω _ P _ T₀ N A B T h hp_le θ hθ hε_le
  let _ : IsProbabilityMeasure (P.map T₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_base MeasurableSet.univ]; simp⟩
  have hlaw := h.hasLaw_normalizedCompletionTime
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-θ * x)) := by fun_prop
  rw [show ∫ ω, Real.exp (-θ * ((T ω : ℝ) / memMean (P.map T₀) q)) ∂P =
      ∫ x, Real.exp (-θ * x) ∂(normalizedCompletionLaw (P.map T₀) q) by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hcont.aestronglyMeasurable]]
  exact hexp (P.map T₀) h.decomp.base_zero hp_le θ hθ hε_le

/-! ### Corollary 4.6: Weak Convergence to the Standard Exponential Distribution -/

/-- Pointwise convergence of the Laplace transform of `normalizedCompletionLaw (π i) q` to
`1 / (1 + θ)` for every `θ > 0` as `memSuccessProb (π i) q → 0`. -/
theorem tendsto_laplace_normalizedCompletionLaw {ι : Type*} {l : Filter ι}
    {π : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (π i)]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hπ0 : ∀ᶠ i in l, (π i) {0} = 0)
    (hp : Tendsto (fun i ↦ memSuccessProb (π i) q) l (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun i ↦ ∫ x, Real.exp (-θ * x) ∂(normalizedCompletionLaw (π i) q)) l
      (𝓝 (1 / (1 + θ))) := by
  obtain ⟨p₀, hp₀, ε₀, hε₀, C₁, _, C₂, _, hexp⟩ :=
    exists_laplace_expansion_normalizedCompletionLaw hq
  have hα := tendsto_memAlpha_zero hq hπ0 hp
  have hp_le : ∀ᶠ i in l, memSuccessProb (π i) q ≤ p₀ := hp.eventually (ge_mem_nhds hp₀)
  have hε_tend : Tendsto
      (fun i ↦ θ * memSuccessProb (π i) q * q / (1 - memSuccessProb (π i) q)) l (𝓝 0) := by
    rw [show (0 : ℝ) = θ * 0 * q / (1 - 0) by norm_num]
    exact ((hp.const_mul θ).mul_const q).div (tendsto_const_nhds.sub hp) (by norm_num)
  have hε_le : ∀ᶠ i in l,
      θ * memSuccessProb (π i) q * q / (1 - memSuccessProb (π i) q) ≤ ε₀ :=
    hε_tend.eventually (ge_mem_nhds hε₀)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hα_abs : Tendsto (fun i ↦ |memAlpha (π i) q|) l (𝓝 0) := by simpa using hα.abs
  have hB_tend : Tendsto (fun i ↦ |memAlpha (π i) q| * θ ^ 2 / (1 + θ) ^ 2 +
      (C₁ * (|memAlpha (π i) q| ^ 2 * θ ^ 3 / (1 + θ) ^ 3) +
        C₂ * (memSuccessProb (π i) q * θ ^ 2 / (1 + θ)))) l (𝓝 0) := by
    rw [show (0 : ℝ) = 0 * θ ^ 2 / (1 + θ) ^ 2 +
        (C₁ * (0 ^ 2 * θ ^ 3 / (1 + θ) ^ 3) + C₂ * (0 * θ ^ 2 / (1 + θ))) by ring]
    exact ((hα_abs.mul_const (θ ^ 2)).div_const ((1 + θ) ^ 2)).add
      (((((hα_abs.pow 2).mul_const (θ ^ 3)).div_const ((1 + θ) ^ 3)).const_mul C₁).add
        (((hp.mul_const (θ ^ 2)).div_const (1 + θ)).const_mul C₂))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB_tend
  filter_upwards [hπ0, hp_le, hε_le] with i hi0 hip hiε
  rw [Real.norm_eq_abs]
  have hmain := hexp (π i) hi0 hip θ hθ hiε
  have htri : |(∫ x, Real.exp (-θ * x) ∂(normalizedCompletionLaw (π i) q)) - 1 / (1 + θ)| ≤
      |memAlpha (π i) q * θ ^ 2 / (1 + θ) ^ 2| +
        |(∫ x, Real.exp (-θ * x) ∂(normalizedCompletionLaw (π i) q)) -
          1 / (1 + θ) - memAlpha (π i) q * θ ^ 2 / (1 + θ) ^ 2| := by
    have hid : (∫ x, Real.exp (-θ * x) ∂(normalizedCompletionLaw (π i) q)) - 1 / (1 + θ) =
        memAlpha (π i) q * θ ^ 2 / (1 + θ) ^ 2 +
          ((∫ x, Real.exp (-θ * x) ∂(normalizedCompletionLaw (π i) q)) -
            1 / (1 + θ) - memAlpha (π i) q * θ ^ 2 / (1 + θ) ^ 2) := by ring
    conv_lhs => rw [hid]
    exact abs_add_le _ _
  have habs_lead : |memAlpha (π i) q * θ ^ 2 / (1 + θ) ^ 2| =
      |memAlpha (π i) q| * θ ^ 2 / (1 + θ) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hθ),
      abs_of_pos (sq_pos_of_pos (add_pos one_pos hθ))]
  rw [habs_lead] at htri
  exact htri.trans (add_le_add_right hmain _)

/-- **Corollary 4.6 (Exponential Limit in `ProbabilityMeasure ℝ`)**.
Fix `q ∈ (0, 1)`. Along any countably generated filter `l`, if `(π i)` are positive-integer
probability laws (`(π i) {0} = 0`) with `memSuccessProb (π i) q → 0`, then
`normalizedCompletionLaw (π i) q` converges weakly to `expMeasure 1`. -/
theorem tendsto_normalizedCompletionLaw_expMeasure {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {π : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (π i)]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hπ0 : ∀ i, (π i) {0} = 0)
    (hp : Tendsto (fun i ↦ memSuccessProb (π i) q) l (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun i ↦ ⟨normalizedCompletionLaw (π i) q,
        isProbabilityMeasure_normalizedCompletionLaw (hπ0 i) hq⟩)
      l (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_laplace ?_ ?_ fun θ hθ ↦ ?_
  · exact Filter.Eventually.of_forall fun i ↦ normalizedCompletionLaw_Iio_zero (hπ0 i) hq
  · change expMeasure 1 (Set.Iio 0) = 0
    have hae : ∀ᵐ x ∂(expMeasure 1), 0 ≤ x :=
      (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
    rw [← ae_iff.mp hae]; congr 1; ext x; simp [not_le]
  · simpa only [ProbabilityMeasure.coe_mk, integral_exp_neg_mul_expMeasure one_pos (by linarith)]
      using tendsto_laplace_normalizedCompletionLaw hq (Filter.Eventually.of_forall hπ0) hp hθ

/-- **Corollary 4.6 (Convergence in Distribution for Random Variables)**.
Fix `q ∈ (0, 1)`. Along any countably generated filter `l`, for a family of memoryless catastrophe
decompositions whose success probabilities `memSuccessProb ((P i).map (T₀ i)) q` tend to `0`, the
normalized completion times `(T i ω : ℝ) / memMean ((P i).map (T₀ i)) q` converge in distribution
to `expMeasure 1`. -/
theorem tendstoInDistribution_normalizedCompletionTime_expMeasure {ι : Type*}
    {Ω : ι → Type*} [m : ∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {T₀ N B T : (i : ι) → Ω i → ℕ}
    {A : (i : ι) → ℕ → Ω i → ℕ} {l : Filter ι} [l.IsCountablyGenerated]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hdecomp : ∀ i, IsMemorylessCatastropheDecomp (P i) (T₀ i) q (N i) (A i) (B i) (T i))
    (hp : Tendsto (fun i ↦ memSuccessProb ((P i).map (T₀ i)) q) l (𝓝 0)) :
    @TendstoInDistribution ι ℝ ℝ Ω m _ _ _ _
      (fun i ω ↦ (T i ω : ℝ) / memMean ((P i).map (T₀ i)) q) l id P _
      (expMeasure 1) (isProbabilityMeasure_expMeasure one_pos) := by
  let hprob : ∀ i, IsProbabilityMeasure ((P i).map (T₀ i)) := fun i ↦
    ⟨by
      rw [Measure.map_apply_of_aemeasurable (hdecomp i).aemeasurable_base MeasurableSet.univ]
      simp⟩
  refine tendstoInDistribution_expMeasure_one_of_tendsto_laplace
    (fun i ↦ (hdecomp i).hasLaw_normalizedCompletionTime.aemeasurable)
    (Filter.Eventually.of_forall fun i ↦ Filter.Eventually.of_forall fun ω ↦
      div_nonneg (Nat.cast_nonneg _) (memMean_pos (hdecomp i).decomp.base_zero hq).le)
    fun θ hθ ↦ ?_
  have hlap := tendsto_laplace_normalizedCompletionLaw (π := fun i ↦ (P i).map (T₀ i)) hq
    (Filter.Eventually.of_forall fun i ↦ (hdecomp i).decomp.base_zero) hp hθ
  refine hlap.congr fun i ↦ ?_
  have hlaw := (hdecomp i).hasLaw_normalizedCompletionTime
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-θ * x)) := by fun_prop
  rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hcont.aestronglyMeasurable]

end Papers.arxiv_2609_16566
