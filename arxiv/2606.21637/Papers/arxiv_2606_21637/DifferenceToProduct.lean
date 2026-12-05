module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "A Critical-Scale
   Extension of Zhizhiashvili's Theorem for Rectangular Fourier Series", arXiv:2606.21637,
   https://arxiv.org/abs/2606.21637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21637.Defs
public import Papers.arxiv_2606_21637.Oscillation

import Mathlib.Analysis.MeanInequalities

/-!
# From Coordinate Translation-Difference Dini Control to Product-Logarithmic Fourier Coefficients

This module formalizes Proposition `\label{prop:difference-to-product}` and every intermediate
identity and inequality in its proof (`\eqref{eq:tonelli-coordinate}`,
`\eqref{eq:one-coordinate-weight}`, `\eqref{eq:all-coordinate-weight}`, and the AM–GM reduction to
`\eqref{eq:product-log-condition}`) from Section 3 of Ushangi Goginava, *A Critical-Scale Extension
of Zhizhiashvili's Theorem for Rectangular Fourier Series* (`arXiv:2606.21637`, lines 193–232 of
`MRL_Zhizhiashvili_endpoint.tex`).

All proofs rest on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2606_21637.summable_tonelli_coordinate`: formalizes
  `\eqref{eq:tonelli-coordinate}` via Plancherel (`hasSum_sq_norm_coordDiff`) and Tonelli
  (`MeasureTheory.lintegral_tsum`).
* `Papers.arxiv_2606_21637.summable_log_pow_nonzero_coord`: formalizes
  `\eqref{eq:one-coordinate-weight}` using Lemma `\ref{lem:oscillation}`
  (`integral_oscillation_weight_ge`).
* `Papers.arxiv_2606_21637.summable_log_pow_coord`: formalizes `\eqref{eq:all-coordinate-weight}`
  by adjoining the `k_j = 0` hyperplane via Plancherel (`summable_sq_mFourierCoeff`).
* `Papers.arxiv_2606_21637.prod_le_inv_card_mul_sum_pow`: formalizes the AM–GM inequality
  `∏_{j=1}^d a_j ≤ (1 / d) ∑_{j=1}^d a_j^d` (`MRL_Zhizhiashvili_endpoint.tex`, line 229).
* `Papers.arxiv_2606_21637.summable_prod_log_of_coord_dini`: formalizes Proposition
  `\ref{prop:difference-to-product}` (`\eqref{eq:coordinate-dini}` ⇒
  `\eqref{eq:product-log-condition}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21637

open AddCircle Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

local instance instFactTwoPiPosDiff : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-! ### 1. Tonelli Interchange (`\eqref{eq:tonelli-coordinate}`, L214–218) -/

private lemma oscillationWeight_nonneg {d : ℕ} {η : ℝ} (hη1 : η < 1) (m : ℤ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) η) :
    0 ≤ ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
      (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
  have ht_pos : 0 < t := ht.1
  have ht_lt1 : t < 1 := ht.2.trans hη1
  have hdiv_gt1 : 1 < Real.exp 1 / t := by
    rw [one_lt_div ht_pos]
    exact ht_lt1.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlog_pos : 0 < Real.log (Real.exp 1 / t) := Real.log_pos hdiv_gt1
  positivity

/-- Equation `\eqref{eq:tonelli-coordinate}` (`MRL_Zhizhiashvili_endpoint.tex`, lines 215–218):
if `f ∈ L²(𝕋ᵈ)`, `η < 1`, `j : Fin d`, and `∫_0^η ‖Δ_j(t) f‖_2^2 (log(e / t))^{d - 1} dt / t` is
integrable, then the series
`∑_{k ∈ ℤ^d} |f̂(k)|^2 ∫_0^η |e^{i k_j t} - 1|^2 (log(e / t))^{d - 1} dt / t` is summable. -/
theorem summable_tonelli_coordinate {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {η : ℝ} (hη1 : η < 1) (j : Fin d)
    (hdini : IntegrableOn (fun t : ℝ ↦
      l2TorusNorm (coordDiff j t f) ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (Ioo 0 η) volume) :
    Summable (fun k : Fin d → ℤ ↦
      ‖mFourierCoeff f k‖ ^ 2 *
        ∫ t in Ioo 0 η,
          ‖Complex.exp (Complex.I * (k j : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
            (Real.log (Real.exp 1 / t)) ^ (d - 1) / t) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 η)
  let W : (Fin d → ℤ) → ℝ → ℝ := fun k t ↦
    ‖Complex.exp (Complex.I * (k j : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
      (Real.log (Real.exp 1 / t)) ^ (d - 1) / t
  have hW_int (k : Fin d → ℤ) : Integrable (W k) μ₀ :=
    integrableOn_oscillation_weight (d := d) hη1 (k j)
  have hW_nn (k : Fin d → ℤ) : ∀ᵐ t ∂μ₀, 0 ≤ W k t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ oscillationWeight_nonneg hη1 (k j) ht
  have hterm_meas (k : Fin d → ℤ) :
      AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (‖mFourierCoeff f k‖ ^ 2 * W k t)) μ₀ :=
    ((hW_int k).aestronglyMeasurable.const_mul _).aemeasurable.ennreal_ofReal
  have hpointwise : ∀ᵐ t ∂μ₀,
      (∑' k : Fin d → ℤ, ENNReal.ofReal (‖mFourierCoeff f k‖ ^ 2 * W k t)) =
        ENNReal.ofReal (l2TorusNorm (coordDiff j t f) ^ 2 *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) / t) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    have ht_lt1 : t < 1 := ht.2.trans hη1
    have hdiv_gt1 : 1 < Real.exp 1 / t :=
      (one_lt_div ht_pos).mpr (ht_lt1.trans (by linarith [Real.add_one_le_exp (1 : ℝ)]))
    have hwt_nn : 0 ≤ (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
      have := Real.log_pos hdiv_gt1
      positivity
    have hhas := (hasSum_sq_norm_coordDiff j t hf).mul_right
      ((Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
    have hhas' : HasSum (fun k : Fin d → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2 * W k t)
        (l2TorusNorm (coordDiff j t f) ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t) := by
      rw [mul_div_assoc]
      refine hhas.congr_fun fun k ↦ ?_
      simp only [W]
      ring
    have hnn_k (k : Fin d → ℤ) : 0 ≤ ‖mFourierCoeff f k‖ ^ 2 * W k t :=
      mul_nonneg (sq_nonneg _) (oscillationWeight_nonneg hη1 (k j) ht)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn_k hhas'.summable, hhas'.tsum_eq]
  have htonelli :
      (∑' k : Fin d → ℤ, ∫⁻ t, ENNReal.ofReal (‖mFourierCoeff f k‖ ^ 2 * W k t) ∂μ₀) < ∞ := by
    rw [← lintegral_tsum hterm_meas, lintegral_congr_ae hpointwise]
    refine (lintegral_mono fun t ↦ ?_).trans_lt hdini.hasFiniteIntegral
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
  have hterm_eq (k : Fin d → ℤ) :
      ∫⁻ t, ENNReal.ofReal (‖mFourierCoeff f k‖ ^ 2 * W k t) ∂μ₀ =
        ENNReal.ofReal (‖mFourierCoeff f k‖ ^ 2 * ∫ t, W k t ∂μ₀) := by
    have h1 : ∫ t, ‖mFourierCoeff f k‖ ^ 2 * W k t ∂μ₀ =
        ‖mFourierCoeff f k‖ ^ 2 * ∫ t, W k t ∂μ₀ :=
      integral_const_mul _ _
    rw [← h1, ← ofReal_integral_eq_lintegral_ofReal ((hW_int k).const_mul _)]
    exact (hW_nn k).mono fun t ht ↦ mul_nonneg (sq_nonneg _) ht
  simp_rw [hterm_eq] at htonelli
  have hnn_int (k : Fin d → ℤ) : 0 ≤ ‖mFourierCoeff f k‖ ^ 2 * ∫ t, W k t ∂μ₀ :=
    mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae (hW_nn k))
  change Summable fun k : Fin d → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2 * ∫ t, W k t ∂μ₀
  refine summable_of_sum_le (c := (∑' k : Fin d → ℤ,
      ENNReal.ofReal (‖mFourierCoeff f k‖ ^ 2 * ∫ t, W k t ∂μ₀)).toReal) hnn_int fun s ↦ ?_
  have hle : ∑ k ∈ s, ENNReal.ofReal (‖mFourierCoeff f k‖ ^ 2 * ∫ t, W k t ∂μ₀) ≤
      ∑' k : Fin d → ℤ, ENNReal.ofReal (‖mFourierCoeff f k‖ ^ 2 * ∫ t, W k t ∂μ₀) :=
    sum_le_tsum s
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn_int k] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal htonelli.ne).mp hle

/-! ### 2. Single-Coordinate Logarithmic Coefficient Control -/

/-- Equation `\eqref{eq:one-coordinate-weight}` (`MRL_Zhizhiashvili_endpoint.tex`, lines 220–222):
under `\eqref{eq:coordinate-dini}`, the nonzero-frequency slice
`∑_{|k_j| ≥ 1} |f̂(k)|^2 log^d(|k_j| + 2)` is summable. -/
theorem summable_log_pow_nonzero_coord {d : ℕ} (hd : 1 ≤ d) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (j : Fin d)
    (hdini : IntegrableOn (fun t : ℝ ↦
      l2TorusNorm (coordDiff j t f) ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (Ioo 0 η) volume) :
    Summable (fun k : Fin d → ℤ ↦
      if 1 ≤ |k j| then ‖mFourierCoeff f k‖ ^ 2 * (Real.log (|(k j : ℝ)| + 2)) ^ d else 0) := by
  have hton := summable_tonelli_coordinate hf hη1 j hdini
  obtain ⟨c, hc_pos, hc_osc⟩ := integral_oscillation_weight_ge hd hη0 hη1
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hton.mul_left c⁻¹)
  · split_ifs
    · have hlog : 0 ≤ Real.log (|(k j : ℝ)| + 2) :=
        Real.log_nonneg (by linarith [abs_nonneg (k j : ℝ)])
      positivity
    · exact le_rfl
  · split_ifs with hkj
    · have hosc := hc_osc (k j) hkj
      have hmul := mul_le_mul_of_nonneg_left hosc (sq_nonneg ‖mFourierCoeff f k‖)
      have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)
      calc ‖mFourierCoeff f k‖ ^ 2 * (Real.log (|(k j : ℝ)| + 2)) ^ d
          = c⁻¹ * (‖mFourierCoeff f k‖ ^ 2 * (c * (Real.log (|(k j : ℝ)| + 2)) ^ d)) := by
              field_simp [hc_pos.ne']
        _ ≤ c⁻¹ * (‖mFourierCoeff f k‖ ^ 2 *
              ∫ t in Ioo 0 η,
                ‖Complex.exp (Complex.I * (k j : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
                  (Real.log (Real.exp 1 / t)) ^ (d - 1) / t) := hdiv
    · have hnn : 0 ≤ ∫ t in Ioo 0 η,
          ‖Complex.exp (Complex.I * (k j : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
            (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
        refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
        exact oscillationWeight_nonneg hη1 (k j) ht
      exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (mul_nonneg (sq_nonneg _) hnn)

/-- Equation `\eqref{eq:all-coordinate-weight}` (`MRL_Zhizhiashvili_endpoint.tex`, lines 224–226):
adjoining the `k_j = 0` slice via Plancherel gives summability of
`∑_{k ∈ ℤ^d} |f̂(k)|^2 log^d(|k_j| + 2)`. -/
theorem summable_log_pow_coord {d : ℕ} (hd : 1 ≤ d) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (j : Fin d)
    (hdini : IntegrableOn (fun t : ℝ ↦
      l2TorusNorm (coordDiff j t f) ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (Ioo 0 η) volume) :
    Summable (fun k : Fin d → ℤ ↦
      ‖mFourierCoeff f k‖ ^ 2 * (Real.log (|(k j : ℝ)| + 2)) ^ d) := by
  have h1 := summable_log_pow_nonzero_coord hd hf hη0 hη1 j hdini
  have h0 : Summable (fun k : Fin d → ℤ ↦
      ‖mFourierCoeff f k‖ ^ 2 * (Real.log 2) ^ d) := by
    have hf' : MemLp f 2 (haarTorus (2 * Real.pi) (Fin d)) := by
      rwa [← haarTwoPiTorus_def]
    exact (summable_sq_mFourierCoeff hf').mul_right ((Real.log 2) ^ d)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (h1.add h0)
  · have hlog : 0 ≤ Real.log (|(k j : ℝ)| + 2) :=
      Real.log_nonneg (by linarith [abs_nonneg (k j : ℝ)])
    positivity
  · by_cases hkj : 1 ≤ |k j|
    · simp only [hkj, ↓reduceIte]
      have hnn : 0 ≤ ‖mFourierCoeff f k‖ ^ 2 * (Real.log 2) ^ d := by
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity
      linarith
    · have hkj0 : k j = 0 := by
        rcases le_or_gt 0 (k j) with h0 | h0
        · rw [abs_of_nonneg h0] at hkj; omega
        · rw [abs_of_neg h0] at hkj; omega
      simp [hkj0]

/-! ### 3. Arithmetic–Geometric Mean Inequality and Product-Logarithmic Summability -/

/-- Arithmetic–geometric mean inequality `∏_{j=1}^d a_j ≤ (1 / d) ∑_{j=1}^d a_j^d` for nonnegative
real numbers `a_1, …, a_d` (`MRL_Zhizhiashvili_endpoint.tex`, lines 227–230). -/
theorem prod_le_inv_card_mul_sum_pow {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ j : Fin d, 0 ≤ a j) :
    (∏ j : Fin d, a j) ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, a j ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hw_nn : ∀ j ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ (d : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hd_pos.le
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin d)), (d : ℝ)⁻¹ = 1 := by
    simp [hd_pos.ne']
  have hz_nn : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ a j ^ d :=
    fun j _ ↦ pow_nonneg (ha j) d
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (d : ℝ)⁻¹)
    (fun j ↦ a j ^ d) hw_nn hw_sum hz_nn
  have hLHS : ∏ j ∈ (Finset.univ : Finset (Fin d)), (a j ^ d) ^ ((d : ℝ)⁻¹) =
      ∏ j : Fin d, a j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast (a j) d, ← Real.rpow_mul (ha j), mul_inv_cancel₀ hd_pos.ne',
      Real.rpow_one]
  have hRHS : ∑ j ∈ (Finset.univ : Finset (Fin d)), (d : ℝ)⁻¹ * a j ^ d =
      (d : ℝ)⁻¹ * ∑ j : Fin d, a j ^ d := by
    rw [Finset.mul_sum]
  rwa [hLHS, hRHS] at hamgm

/-- **Proposition 3.2** of Goginava (`arXiv:2606.21637`,
`MRL_Zhizhiashvili_endpoint.tex`, lines 193–202):
Let `d ≥ 2` and `f ∈ L²(𝕋^d)`. If for some `η ∈ (0, 1)` and every coordinate `j ∈ {1, …, d}`,
`∫_0^η ‖Δ_j(t) f‖_2^2 (log(e / t))^{d - 1} dt / t < ∞`, then
`∑_{k ∈ ℤ^d} |f̂(k)|^2 ∏_{j=1}^d log(|k_j| + 2) < ∞`. -/
theorem summable_prod_log_of_coord_dini {d : ℕ} (hd : 2 ≤ d) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hdini : ∀ j : Fin d, IntegrableOn (fun t : ℝ ↦
      l2TorusNorm (coordDiff j t f) ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (Ioo 0 η) volume) :
    Summable (fun k : Fin d → ℤ ↦
      ‖mFourierCoeff f k‖ ^ 2 * ∏ j : Fin d, Real.log (|(k j : ℝ)| + 2)) := by
  have hd1 : 1 ≤ d := by omega
  have hcoord (j : Fin d) :
      Summable (fun k : Fin d → ℤ ↦
        ‖mFourierCoeff f k‖ ^ 2 * (Real.log (|(k j : ℝ)| + 2)) ^ d) :=
    summable_log_pow_coord hd1 hf hη0 hη1 j (hdini j)
  have hsum_fin : Summable (fun k : Fin d → ℤ ↦
      ∑ j ∈ (Finset.univ : Finset (Fin d)),
        ‖mFourierCoeff f k‖ ^ 2 * (Real.log (|(k j : ℝ)| + 2)) ^ d) := by
    have haux (S : Finset (Fin d)) : Summable (fun k : Fin d → ℤ ↦
        ∑ j ∈ S, ‖mFourierCoeff f k‖ ^ 2 * (Real.log (|(k j : ℝ)| + 2)) ^ d) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simpa only [Finset.sum_insert ha] using (hcoord a).add ih
    exact haux Finset.univ
  have hsum_coords :
      Summable (fun k : Fin d → ℤ ↦
        (d : ℝ)⁻¹ * ∑ j : Fin d, ‖mFourierCoeff f k‖ ^ 2 * (Real.log (|(k j : ℝ)| + 2)) ^ d) :=
    hsum_fin.mul_left (d : ℝ)⁻¹
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsum_coords
  · refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ ?_)
    exact Real.log_nonneg (by linarith [abs_nonneg (k j : ℝ)])
  · have hamgm := prod_le_inv_card_mul_sum_pow hd1
      (a := fun j : Fin d ↦ Real.log (|(k j : ℝ)| + 2))
      (fun j ↦ Real.log_nonneg (by linarith [abs_nonneg (k j : ℝ)]))
    calc ‖mFourierCoeff f k‖ ^ 2 * ∏ j : Fin d, Real.log (|(k j : ℝ)| + 2)
        ≤ ‖mFourierCoeff f k‖ ^ 2 *
            ((d : ℝ)⁻¹ * ∑ j : Fin d, (Real.log (|(k j : ℝ)| + 2)) ^ d) :=
          mul_le_mul_of_nonneg_left hamgm (sq_nonneg _)
      _ = (d : ℝ)⁻¹ *
            ∑ j : Fin d, ‖mFourierCoeff f k‖ ^ 2 * (Real.log (|(k j : ℝ)| + 2)) ^ d := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

end Papers.arxiv_2606_21637
