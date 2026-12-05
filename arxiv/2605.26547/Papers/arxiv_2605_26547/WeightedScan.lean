module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2605_26547.HarmonicSums

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2605_26547.MaximalBernstein
import Papers.arxiv_2605_26547.ProjectionSums

/-!
# Uniform Weighted Scan Bounds for Normalized Gaussian Projections

Simultaneous high-probability lower and prefix upper bounds for weighted sums of adaptive
normalized Gaussian directional projections with weights `w t = 1 / (t + T₀)`.

## Main declarations

* `Papers.arxiv_2605_26547.zoScanConst`, `Papers.arxiv_2605_26547.zoGammaScan`: universal
  scan constant and logarithmic confidence factor `Γ_T^{scan}(δ)`.
* `Papers.arxiv_2605_26547.measureReal_weighted_scan_bounds`: simultaneous `1 - δ` lower scan
  over all subintervals `[a₀, b₀] ⊆ [0, T - 1]` and prefix upper bound over all `1 ≤ K ≤ T`.
* `Papers.arxiv_2605_26547.weighted_suffix_sum_of_weighted_lower_scan`: suffix lower bound
  corollary on `Finset.Ico s K` (`s ≤ K - 1`).

## Source correspondence

* `\label{lem:weighted_scan_bounds}`, `\eqref{eq:weighted_lower_scan_loglog}`,
  `\eqref{eq:weighted_prefix_upper_loglog}`, `\eqref{eq:weighted_low_suffix_sum_corrected}`
  (`zo_hp_stochastic_subgaussian_arxiv.tex:L2591-2935`):
  `Papers.arxiv_2605_26547.zoScanConst`, `Papers.arxiv_2605_26547.zoGammaScan`,
  `Papers.arxiv_2605_26547.measureReal_weighted_scan_bounds`,
  `Papers.arxiv_2605_26547.weighted_suffix_sum_of_weighted_lower_scan`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace

/-! ### 1. Constants and deterministic bounds -/

section ConstantsAndHelpers

/-- Universal numerical constant for the uniform weighted scan bounds. -/
def zoScanConst : ℝ := 2500

/-- Defining formula for `Papers.arxiv_2605_26547.zoScanConst`. -/
theorem zoScanConst_def : zoScanConst = 2500 := by rfl

/-- Positivity `0 < zoScanConst`. -/
theorem zoScanConst_pos : 0 < zoScanConst := by
  rw [zoScanConst_def]; norm_num

/-- Logarithmic scan confidence factor
`Γ_T^{scan}(δ) = 1 + log (1 / δ) + log J_T + log (e + T₀)`. -/
def zoGammaScan (T : ℕ) (T₀ δ : ℝ) : ℝ :=
  1 + Real.log (1 / δ) + Real.log (zoJT T T₀) + Real.log (Real.exp 1 + T₀)

/-- Defining formula for `Papers.arxiv_2605_26547.zoGammaScan`. -/
theorem zoGammaScan_def (T : ℕ) (T₀ δ : ℝ) :
    zoGammaScan T T₀ δ =
      1 + Real.log (1 / δ) + Real.log (zoJT T T₀) + Real.log (Real.exp 1 + T₀) := by rfl

/-- Lower bound `1 ≤ zoGammaScan T T₀ δ` for `0 < T₀` and `0 < δ ≤ 1`. -/
theorem one_le_zoGammaScan (T : ℕ) {T₀ δ : ℝ} (hT₀ : 0 < T₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ zoGammaScan T T₀ δ := by
  rw [zoGammaScan_def]
  have h1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have h2 : 0 ≤ Real.log (zoJT T T₀) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (one_le_zoJT T T₀))
  have h3 : 0 ≤ Real.log (Real.exp 1 + T₀) := by
    refine Real.log_nonneg ?_
    linarith [Real.one_le_exp zero_le_one]
  linarith

/-- Comparison `Real.log (2 / δ) ≤ zoGammaScan T T₀ δ` for `0 < T₀` and `0 < δ`. -/
theorem log_two_div_le_zoGammaScan (T : ℕ) {T₀ δ : ℝ} (hT₀ : 0 < T₀) (hδ0 : 0 < δ) :
    Real.log (2 / δ) ≤ zoGammaScan T T₀ δ := by
  rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity),
    zoGammaScan_def]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h2 : 0 ≤ Real.log (zoJT T T₀) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (one_le_zoJT T T₀))
  have h3 : 0 ≤ Real.log (Real.exp 1 + T₀) := by
    refine Real.log_nonneg ?_
    linarith [Real.one_le_exp zero_le_one]
  linarith

private lemma sum_range_inv_sq_succ_le_two (L : ℕ) :
    ∑ ℓ ∈ Finset.range L, (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have hstep : ∀ m : ℕ,
      ∑ ℓ ∈ Finset.range (m + 1), (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ) ^ 2 ≤
        2 - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have htele : 1 / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
        have hdiff : 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) =
            1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
          field_simp [hm1.ne', hm2.ne']; push_cast; ring
        rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
        have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
        nlinarith
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by norm_cast
      rw [hcast]
      linarith
  rcases L with _ | m
  · simp
  · have hpos : 0 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith [hstep m]

private lemma sum_range_half_pow_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have hstep : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hstep N]
  have hpos : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma sum_range_mul_half_pow_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 := by
  rcases N with _ | m
  · simp
  have hstep : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (1 / 2 : ℝ) ^ j =
        2 - ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [hstep m]
  have hpos : 0 ≤ ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by positivity
  linarith

end ConstantsAndHelpers

/-! ### 2. Weighted maximal Bernstein block estimate -/

section WeightedBlockMaximal

private lemma measureReal_max_weighted_proj_diff_ge_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d T r N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) (hrN : r + N ≤ T)
    {u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu_meas : ∀ t, Measurable (u t))
    (hu_adp : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (ha_meas : ∀ t < T, StronglyMeasurable[ℱ t] (a t))
    (ha_norm : ∀ t < T, ∀ ω, ‖a t ω‖ = 1)
    {w : ℕ → ℝ} {m₀ Vw sgn x : ℝ} (hm₀ : 0 < m₀) (hVw : 0 < Vw)
    (hw_nn : ∀ s < N, 0 ≤ w (r + s)) (hw_le : ∀ s < N, w (r + s) ≤ m₀)
    (hw_sq : ∑ s ∈ Finset.range N, (w (r + s)) ^ 2 ≤ Vw)
    (hsgn : |sgn| ≤ 1) (hx : 0 < x) :
    P.real {ω | x ≤ (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
        (fun n ↦ ∑ s ∈ Finset.range n,
          sgn * w (r + s) *
            (⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2 - 1 / (d : ℝ)))} ≤
      Real.exp (-x ^ 2 / (2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x))) := by
  let 𝒢 := shiftedFiltration ℱ r
  let D : ℕ → Ω → ℝ := fun s ω ↦
    sgn * w (r + s) * (⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2 - 1 / (d : ℝ))
  let v : ℕ → ℝ := fun s ↦ Real.sqrt 32 * w (r + s) / (d : ℝ)
  let V : ℝ := 32 * Vw / (d : ℝ) ^ 2
  let b : ℝ := 4 * m₀ / (d : ℝ)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hv_nn (s : ℕ) (hs : s < N) : 0 ≤ v s := by
    dsimp [v]; exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hw_nn s hs)) hd_pos.le
  have hV_pos : 0 < V := by dsimp [V]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hv_sum : ∑ s ∈ Finset.range N, (v s) ^ 2 ≤ V := by
    have hsq (s : ℕ) : (v s) ^ 2 = 32 / (d : ℝ) ^ 2 * (w (r + s)) ^ 2 := by
      dsimp [v]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    simp_rw [hsq, ← Finset.mul_sum]
    calc 32 / (d : ℝ) ^ 2 * ∑ s ∈ Finset.range N, (w (r + s)) ^ 2
        ≤ 32 / (d : ℝ) ^ 2 * Vw := mul_le_mul_of_nonneg_left hw_sq (by positivity)
      _ = V := by dsimp [V]; ring
  have hadp (s : ℕ) (hs : s < N) : StronglyMeasurable[𝒢 (s + 1)] (D s) := by
    have hrs : r + s < T := by omega
    rw [show 𝒢 (s + 1) = ℱ ((r + s) + 1) by
      rw [show 𝒢 = shiftedFiltration ℱ r from rfl, shiftedFiltration_apply, Nat.add_assoc]]
    have hζ : StronglyMeasurable[ℱ ((r + s) + 1)]
        (fun ω ↦ ⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2) :=
      stronglyMeasurable_sq_inner_div_norm_sq (hu_adp (r + s))
        ((ha_meas (r + s) hrs).mono (ℱ.mono (Nat.le_succ _)))
    exact (hζ.sub stronglyMeasurable_const).const_mul (sgn * w (r + s))
  have hζ_sub_abs (s : ℕ) (hs : s < N) (ω : Ω) :
      |⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2 - 1 / (d : ℝ)| ≤ 1 := by
    have hmem := sq_inner_div_norm_sq_mem_Icc (u (r + s) ω) (ha_norm (r + s) (by omega) ω)
    have h1d0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    have h1d1 : 1 / (d : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) hd_pos.le
    exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hD_abs (s : ℕ) (hs : s < N) (ω : Ω) : |D s ω| ≤ m₀ := by
    dsimp [D]
    rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn s hs)]
    have h1 : |sgn| * w (r + s) ≤ 1 * m₀ :=
      mul_le_mul hsgn (hw_le s hs) (hw_nn s hs) zero_le_one
    calc |sgn| * w (r + s) *
          |⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2 - 1 / (d : ℝ)|
        ≤ (1 * m₀) * 1 := mul_le_mul h1 (hζ_sub_abs s hs ω) (abs_nonneg _) (by positivity)
      _ = m₀ := by ring
  have hint (s : ℕ) (hs : s < N) : Integrable (D s) P := by
    refine Integrable.of_bound ((hadp s hs).mono (𝒢.le (s + 1))).aestronglyMeasurable m₀
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hD_abs s hs ω
  have hmean (s : ℕ) (hs : s < N) : P[D s | 𝒢 s] =ᵐ[P] 0 := by
    have hrs : r + s < T := by omega
    rw [show 𝒢 s = ℱ (r + s) from shiftedFiltration_apply _ _ _]
    have hfn : D s = (-sgn * w (r + s)) •
        (fun ω ↦ 1 / (d : ℝ) - ⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2) := by
      ext ω; simp [D, smul_eq_mul]; ring
    rw [hfn]
    have hce0 := condExp_sub_proj_eq_zero hd hu_meas hu_indep hu (ha_meas (r + s) hrs)
      (ha_norm (r + s) hrs)
    filter_upwards [condExp_smul (-sgn * w (r + s))
      (fun ω ↦ 1 / (d : ℝ) - ⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2)
      (ℱ (r + s)), hce0] with ω hsm h0
    rw [hsm, Pi.smul_apply, h0, Pi.zero_apply, smul_zero]
  have hmom (s : ℕ) (hs : s < N) (m : ℕ) (hm : 2 ≤ m) :
      Integrable (fun ω ↦ |D s ω| ^ m) P ∧
        (P[fun ω ↦ |D s ω| ^ m | 𝒢 s] ≤ᵐ[P]
          fun _ ↦ (m.factorial : ℝ) / 2 * (v s) ^ 2 * b ^ (m - 2)) := by
    have hrs : r + s < T := by omega
    have hint_m : Integrable (fun ω ↦ |D s ω| ^ m) P := by
      refine Integrable.of_bound
        ((((hadp s hs).mono (𝒢.le (s + 1))).norm).pow m).aestronglyMeasurable (m₀ ^ m)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD_abs s hs ω) m
    refine ⟨hint_m, ?_⟩
    rw [show 𝒢 s = ℱ (r + s) from shiftedFiltration_apply _ _ _]
    let g_abs : Ω → ℝ := fun ω ↦
      |⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2 - 1 / (d : ℝ)| ^ m
    have hg_sm : StronglyMeasurable g_abs := by
      have hζ := stronglyMeasurable_sq_inner_div_norm_sq
        (hu_meas (r + s)).stronglyMeasurable ((ha_meas (r + s) hrs).mono (ℱ.le (r + s)))
      exact ((hζ.sub stronglyMeasurable_const).norm).pow m
    have hg_int : Integrable g_abs P := by
      refine Integrable.of_bound hg_sm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
      exact pow_le_one₀ (abs_nonneg _) (hζ_sub_abs s hs ω)
    have hpt : (fun ω ↦ |D s ω| ^ m) ≤ᵐ[P] fun ω ↦ w (r + s) ^ m * g_abs ω :=
      ae_of_all _ fun ω ↦ by
        dsimp [D, g_abs]
        rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn s hs), mul_pow, mul_pow]
        have hsgn_m : |sgn| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) hsgn
        have hw_m : 0 ≤ w (r + s) ^ m := pow_nonneg (hw_nn s hs) m
        have hg_nn : 0 ≤ |⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2 - 1 / (d : ℝ)| ^ m :=
          pow_nonneg (abs_nonneg _) m
        nlinarith [mul_le_mul_of_nonneg_right hsgn_m hw_m]
    have hce_mono : P[fun ω ↦ |D s ω| ^ m | ℱ (r + s)] ≤ᵐ[P]
        P[fun ω ↦ w (r + s) ^ m * g_abs ω | ℱ (r + s)] :=
      condExp_mono hint_m (hg_int.const_mul _) hpt
    have hce_smul : P[fun ω ↦ w (r + s) ^ m * g_abs ω | ℱ (r + s)] =ᵐ[P]
        w (r + s) ^ m • P[g_abs | ℱ (r + s)] :=
      condExp_smul (w (r + s) ^ m) g_abs (ℱ (r + s))
    have hce_beta := condExp_abs_proj_sub_pow_le hd hm hu_meas hu_indep hu
      (ha_meas (r + s) hrs) (ha_norm (r + s) hrs)
    filter_upwards [hce_mono, hce_smul, hce_beta] with ω h1 h2 h3
    refine h1.trans (h2.trans_le ?_)
    rw [Pi.smul_apply, smul_eq_mul]
    have hw_m : 0 ≤ w (r + s) ^ m := pow_nonneg (hw_nn s hs) m
    have hstep1 := mul_le_mul_of_nonneg_left h3 hw_m
    refine hstep1.trans ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsub : k + 2 - 2 = k := Nat.add_sub_cancel k 2
    rw [hsub]
    have hpow_split : w (r + s) ^ (k + 2) = w (r + s) ^ 2 * w (r + s) ^ k := by ring
    have hv_sq : (v s) ^ 2 = 32 / (d : ℝ) ^ 2 * w (r + s) ^ 2 := by
      dsimp [v]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hpow_k : (4 * w (r + s) / (d : ℝ)) ^ k = (4 / (d : ℝ)) ^ k * w (r + s) ^ k := by
      rw [div_pow, mul_pow, div_pow]; ring
    have hmul_eq : w (r + s) ^ (k + 2) *
          (((k + 2).factorial : ℝ) / 2 * (32 / (d : ℝ) ^ 2) * (4 / (d : ℝ)) ^ k) =
        ((k + 2).factorial : ℝ) / 2 * (v s) ^ 2 * (4 * w (r + s) / (d : ℝ)) ^ k := by
      rw [hpow_split, hv_sq, hpow_k]; ring
    rw [hmul_eq]
    have hle_b : (4 * w (r + s) / (d : ℝ)) ^ k ≤ b ^ k := by
      refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) (hw_nn s hs)) hd_pos.le) ?_ k
      dsimp [b]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw_le s hs) (by norm_num))
        hd_pos.le
    exact mul_le_mul_of_nonneg_left hle_b (by positivity)
  exact measureReal_max_martingale_diff_ge_le_bernstein_weights hN hv_nn hV_pos hv_sum hb_pos hx
    hadp hint hmean hmom

private lemma weighted_block_maximal_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d T r N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) (hrN : r + N ≤ T)
    {u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu_meas : ∀ t, Measurable (u t))
    (hu_adp : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (ha_meas : ∀ t < T, StronglyMeasurable[ℱ t] (a t))
    (ha_norm : ∀ t < T, ∀ ω, ‖a t ω‖ = 1)
    {w : ℕ → ℝ} {m₀ sgn α : ℝ} (hm₀ : 0 < m₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hw_nn : ∀ s < N, 0 ≤ w (r + s)) (hw_le : ∀ s < N, w (r + s) ≤ m₀)
    (hA_pos : 0 < ∑ s ∈ Finset.range N, w (r + s)) (hsgn : |sgn| ≤ 1) :
    ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ α ∧
      ∀ ω ∉ B, ∀ b₀ : ℕ, r ≤ b₀ → b₀ < r + N →
        (∑ s ∈ Finset.range N, w (r + s)) ≤ 2 * (∑ t ∈ Finset.Icc r b₀, w t) →
        ∑ t ∈ Finset.Icc r b₀,
          sgn * w t * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2 - 1 / (d : ℝ)) ≤
          (1 / (2 * (d : ℝ))) * (∑ t ∈ Finset.Icc r b₀, w t) +
            136 * m₀ / (d : ℝ) * Real.log (1 / α) := by
  let A_top : ℝ := ∑ s ∈ Finset.range N, w (r + s)
  let Vw : ℝ := m₀ * A_top
  have hVw_pos : 0 < Vw := mul_pos hm₀ hA_pos
  have hw_sq : ∑ s ∈ Finset.range N, (w (r + s)) ^ 2 ≤ Vw := by
    calc ∑ s ∈ Finset.range N, (w (r + s)) ^ 2
        ≤ ∑ s ∈ Finset.range N, m₀ * w (r + s) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hw_le s (Finset.mem_range.mp hs))
            (hw_nn s (Finset.mem_range.mp hs))
      _ = Vw := by rw [← Finset.mul_sum]
  let L : ℝ := Real.log (1 / α)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hα0).mpr hα1)
  have hd_pos : (0 : ℝ) < d := by positivity
  let x : ℝ := (8 * Real.sqrt (m₀ * A_top * L) + 8 * m₀ * L) / (d : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  let D : ℕ → Ω → ℝ := fun s ω ↦
    sgn * w (r + s) * (⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2 - 1 / (d : ℝ))
  let Mmax : Ω → ℝ := fun ω ↦
    (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) (fun n ↦ ∑ s ∈ Finset.range n, D s ω)
  have hbern := measureReal_max_weighted_proj_diff_ge_le hd hN hrN hu_meas hu_adp hu_indep hu
    ha_meas ha_norm hm₀ hVw_pos hw_nn hw_le hw_sq hsgn hx_pos
  have hexp_le :
      Real.exp (-x ^ 2 / (2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x))) ≤ α := by
    have hα_eq : α = Real.exp (-L) := by
      dsimp [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hα0]
    rw [hα_eq, Real.exp_le_exp, neg_div, neg_le_neg_iff,
      le_div_iff₀ (by positivity : 0 < 2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x))]
    set sq_rt : ℝ := Real.sqrt (m₀ * A_top * L)
    have hsq_nn : 0 ≤ sq_rt := Real.sqrt_nonneg _
    have hsq_sq : sq_rt ^ 2 = m₀ * A_top * L := Real.sq_sqrt (by positivity)
    have hdx : (d : ℝ) * x = 8 * sq_rt + 8 * m₀ * L := by
      dsimp [x, sq_rt]; field_simp [hd_pos.ne']
    have hmul :
        (d : ℝ) ^ 2 * (L * (2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x))) ≤
          (d : ℝ) ^ 2 * x ^ 2 := by
      have hlhs :
          (d : ℝ) ^ 2 * (L * (2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x))) =
            64 * m₀ * A_top * L + 8 * m₀ * L * ((d : ℝ) * x) := by
        dsimp [Vw]; field_simp [hd_pos.ne']; ring
      have hrhs : (d : ℝ) ^ 2 * x ^ 2 = ((d : ℝ) * x) ^ 2 := by ring
      rw [hlhs, hrhs, hdx]
      nlinarith [hsq_sq, mul_nonneg (show 0 ≤ m₀ * L by positivity) hsq_nn]
    exact le_of_mul_le_mul_left hmul (by positivity : 0 < (d : ℝ) ^ 2)
  have hMmax_meas : Measurable Mmax := by
    have hfn : Mmax = (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
        (fun n ω ↦ ∑ s ∈ Finset.range n, D s ω) := by ext ω; simp [Mmax]
    rw [hfn]
    refine Finset.measurable_sup' (Finset.nonempty_Icc.mpr hN) fun n hn ↦ ?_
    refine Finset.measurable_sum (Finset.range n) fun s hs ↦ ?_
    have hsN : s < N := lt_of_lt_of_le (Finset.mem_range.mp hs) (Finset.mem_Icc.mp hn).2
    have hrs : r + s < T := by omega
    have hsm : StronglyMeasurable (fun ω ↦
        ⟪u (r + s) ω, a (r + s) ω⟫_ℝ ^ 2 / ‖u (r + s) ω‖ ^ 2) :=
      stronglyMeasurable_sq_inner_div_norm_sq (hu_meas (r + s)).stronglyMeasurable
        ((ha_meas (r + s) hrs).mono (ℱ.le (r + s)))
    exact ((hsm.sub stronglyMeasurable_const).const_mul (sgn * w (r + s))).measurable
  refine ⟨{ω | x ≤ Mmax ω}, measurableSet_le measurable_const hMmax_meas, hbern.trans hexp_le,
    fun ω hω b₀ hrb₀ hb₀_lt hA_dbl ↦ ?_⟩
  have hlt : Mmax ω < x := not_le.mp hω
  let n : ℕ := b₀ - r + 1
  have hn_mem : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_eq : ∑ t ∈ Finset.Icc r b₀,
      sgn * w t * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2 - 1 / (d : ℝ)) =
      ∑ s ∈ Finset.range n, D s ω := by
    have hIcc : Finset.Icc r b₀ = Finset.Ico r (r + n) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range, show r + n - r = n by omega]
  have hle_x : ∑ s ∈ Finset.range n, D s ω ≤ x :=
    (Finset.le_sup' (fun m ↦ ∑ s ∈ Finset.range m, D s ω) hn_mem).trans hlt.le
  rw [hsum_eq]
  set A := ∑ t ∈ Finset.Icc r b₀, w t
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun t ht ↦ by
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    rw [show t = r + (t - r) by omega]
    exact hw_nn (t - r) (by omega)
  have hsqrt_le : 8 * Real.sqrt (m₀ * A_top * L) ≤ A / 2 + 128 * m₀ * L := by
    have h1 : 64 * (m₀ * A_top * L) ≤ 128 * m₀ * A * L := by
      nlinarith [show 0 ≤ m₀ * L by positivity]
    have hsq : Real.sqrt (64 * (m₀ * A_top * L)) = 8 * Real.sqrt (m₀ * A_top * L) := by
      rw [show 64 * (m₀ * A_top * L) = (8 : ℝ) ^ 2 * (m₀ * A_top * L) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [← hsq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq2 : 128 * m₀ * A * L ≤ (A / 2 + 128 * m₀ * L) ^ 2 := by
      nlinarith [sq_nonneg (A / 2 - 128 * m₀ * L)]
    linarith
  have hx_le : x ≤ (1 / (2 * (d : ℝ))) * A + 136 * m₀ / (d : ℝ) * L := by
    dsimp [x]
    have hdiv : (8 * Real.sqrt (m₀ * A_top * L) + 8 * m₀ * L) / (d : ℝ) ≤
        (A / 2 + 128 * m₀ * L + 8 * m₀ * L) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hd_pos.le
    refine hdiv.trans_eq ?_
    field_simp [hd_pos.ne']; ring
  exact hle_x.trans hx_le

end WeightedBlockMaximal

/-! ### 3. Dyadic annuli and lower scan event -/

section DyadicAnnuli

private def scanAnnulus (T : ℕ) (T₀ : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.range T).filter (fun t ↦
    (2 : ℝ) ^ j * T₀ ≤ (t : ℝ) + T₀ ∧ (t : ℝ) + T₀ < (2 : ℝ) ^ (j + 1) * T₀)

private lemma mem_scanAnnulus_exists {T : ℕ} (hT : 1 ≤ T) {T₀ : ℝ} (hT₀ : 1 ≤ T₀)
    {t : ℕ} (ht : t < T) :
    ∃ j ∈ Finset.range (zoJT T T₀), t ∈ scanAnnulus T T₀ j := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hratio_ge : 1 ≤ ((t : ℝ) + T₀) / T₀ := by
    rw [one_le_div hT₀_pos]; linarith [Nat.cast_nonneg (α := ℝ) t]
  set n : ℕ := Nat.floor (((t : ℝ) + T₀) / T₀)
  have hn_pos : 1 ≤ n := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hratio_ge)
  let j : ℕ := Nat.log 2 n
  have hj_lo : (2 : ℝ) ^ j * T₀ ≤ (t : ℝ) + T₀ := by
    have h2 : (2 : ℝ) ^ j ≤ n := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hn_le : (n : ℝ) ≤ ((t : ℝ) + T₀) / T₀ := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hT₀_pos).mp (h2.trans hn_le)
  have hj_hi : (t : ℝ) + T₀ < (2 : ℝ) ^ (j + 1) * T₀ := by
    have hn_lt : ((t : ℝ) + T₀) / T₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    exact (div_lt_iff₀ hT₀_pos).mp (hn_lt.trans_le h2)
  have hj_lt : j < zoJT T T₀ := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow_le : (2 : ℝ) ^ j ≤ (T : ℝ) * ((T : ℝ) + T₀) / T₀ := by
      have h1 : (2 : ℝ) ^ j ≤ ((t : ℝ) + T₀) / T₀ := (le_div_iff₀ hT₀_pos).mpr hj_lo
      have ht_le : (t : ℝ) + T₀ ≤ (T : ℝ) + T₀ := by
        have : (t : ℝ) ≤ T := by exact_mod_cast ht.le
        linarith
      have h2 : ((t : ℝ) + T₀) / T₀ ≤ ((T : ℝ) + T₀) / T₀ :=
        div_le_div_of_nonneg_right ht_le hT₀_pos.le
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have h3 : ((T : ℝ) + T₀) / T₀ ≤ (T : ℝ) * ((T : ℝ) + T₀) / T₀ := by
        refine div_le_div_of_nonneg_right ?_ hT₀_pos.le
        nlinarith [show 0 ≤ (T : ℝ) + T₀ by positivity]
      exact h1.trans (h2.trans h3)
    have hlog_le : (j : ℝ) ≤ Real.log ((T : ℝ) * ((T : ℝ) + T₀) / T₀) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le
    have hceil_r :
        (j : ℝ) ≤ (Nat.ceil (Real.log ((T : ℝ) * ((T : ℝ) + T₀) / T₀) / Real.log 2) : ℝ) :=
      hlog_le.trans (Nat.le_ceil _)
    have hceil_nat : j ≤ Nat.ceil (Real.log ((T : ℝ) * ((T : ℝ) + T₀) / T₀) / Real.log 2) :=
      Nat.cast_le.mp hceil_r
    rw [zoJT_def]
    omega
  exact ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hj_lo,
    hj_hi⟩⟩

private lemma pairwiseDisjoint_scanAnnulus (T : ℕ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    Set.PairwiseDisjoint (Finset.range (zoJT T T₀) : Set ℕ) (scanAnnulus T T₀) := by
  intro j₁ _ j₂ _ hne
  refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
  have h1 := (Finset.mem_filter.mp ht₁).2
  have h2 := (Finset.mem_filter.mp ht₂).2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hpow : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ :=
      pow_le_pow_right₀ (by norm_num) hlt
    have : (2 : ℝ) ^ (j₁ + 1) * T₀ ≤ (2 : ℝ) ^ j₂ * T₀ :=
      mul_le_mul_of_nonneg_right hpow hT₀
    linarith
  · have hpow : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ j₁ :=
      pow_le_pow_right₀ (by norm_num) hlt
    have : (2 : ℝ) ^ (j₂ + 1) * T₀ ≤ (2 : ℝ) ^ j₁ * T₀ :=
      mul_le_mul_of_nonneg_right hpow hT₀
    linarith

private lemma scanAnnulus_card_le {T : ℕ} {T₀ : ℝ} (hT₀ : 1 ≤ T₀) (j : ℕ) :
    ((scanAnnulus T T₀ j).card : ℝ) ≤ (2 : ℝ) ^ j * T₀ + 1 := by
  by_cases hne : (scanAnnulus T T₀ j).Nonempty
  · set u₀ := (scanAnnulus T T₀ j).min' hne
    set v₀ := (scanAnnulus T T₀ j).max' hne
    have hu := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hv := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have huv : u₀ ≤ v₀ := Finset.min'_le _ _ (Finset.max'_mem _ hne)
    have hsub : scanAnnulus T T₀ j ⊆ Finset.Icc u₀ v₀ := fun t ht ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ t ht, Finset.le_max' _ t ht⟩
    have hcard : (scanAnnulus T T₀ j).card ≤ v₀ - u₀ + 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    have hcard_r : ((scanAnnulus T T₀ j).card : ℝ) ≤ (v₀ : ℝ) - (u₀ : ℝ) + 1 := by
      have hle : ((scanAnnulus T T₀ j).card : ℝ) ≤ ((v₀ - u₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard
      rwa [Nat.cast_add, Nat.cast_sub huv, Nat.cast_one] at hle
    have hdiff : (v₀ : ℝ) - (u₀ : ℝ) < (2 : ℝ) ^ j * T₀ := by
      have hp : (2 : ℝ) ^ (j + 1) * T₀ = 2 * ((2 : ℝ) ^ j * T₀) := by rw [pow_succ]; ring
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma scanAnnulus_weight_sum_le {T : ℕ} {T₀ : ℝ} (hT₀ : 1 ≤ T₀) (j : ℕ) :
    ∑ t ∈ scanAnnulus T T₀ j, (1 / ((t : ℝ) + T₀)) ≤ 2 := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j * T₀ := by positivity
  have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j * T₀ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  calc ∑ t ∈ scanAnnulus T T₀ j, (1 / ((t : ℝ) + T₀))
      ≤ ∑ _t ∈ scanAnnulus T T₀ j, (1 / ((2 : ℝ) ^ j * T₀)) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        exact one_div_le_one_div_of_le h2j_pos (Finset.mem_filter.mp ht).2.1
    _ = ((scanAnnulus T T₀ j).card : ℝ) / ((2 : ℝ) ^ j * T₀) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ((2 : ℝ) ^ j * T₀ + 1) / ((2 : ℝ) ^ j * T₀) :=
        div_le_div_of_nonneg_right (scanAnnulus_card_le hT₀ j) h2j_pos.le
    _ = 1 + 1 / ((2 : ℝ) ^ j * T₀) := by field_simp [h2j_pos.ne']
    _ ≤ 1 + 1 := by gcongr; exact div_le_one_of_le₀ h2j_ge h2j_pos.le
    _ = 2 := by norm_num

private lemma log_delta_block_le {T j ℓ : ℕ} {T₀ δ : ℝ}
    (hT₀ : 1 ≤ T₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hℓ : ℓ < j + 3 + Nat.ceil (Real.log T₀ / Real.log 2)) :
    Real.log (1 / (δ / (4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 *
        ((2 : ℝ) ^ j * T₀ + 1) * (zoJT T T₀ : ℝ)))) ≤
      6 * zoGammaScan T T₀ δ + 3 * (j : ℝ) := by
  have hNj_pos : (0 : ℝ) < (2 : ℝ) ^ j * T₀ + 1 := by positivity
  have hJT_pos : (0 : ℝ) < (zoJT T T₀ : ℝ) := Nat.cast_pos.mpr (one_le_zoJT T T₀)
  have hℓ_pos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
  have hinv_eq :
      1 / (δ / (4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ j * T₀ + 1) * (zoJT T T₀ : ℝ))) =
        4 * (1 / δ) * (zoJT T T₀ : ℝ) * ((2 : ℝ) ^ j * T₀ + 1) * ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
    field_simp [hδ0.ne', hℓ_pos.ne', hNj_pos.ne', hJT_pos.ne']
  rw [hinv_eq,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hlog_Nj : Real.log ((2 : ℝ) ^ j * T₀ + 1) ≤ (j : ℝ) + Real.log (Real.exp 1 + T₀) := by
    have h1 : (2 : ℝ) ^ j * T₀ + 1 ≤ (2 : ℝ) ^ j * (Real.exp 1 + T₀) := by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    calc Real.log ((2 : ℝ) ^ j * T₀ + 1)
        ≤ Real.log ((2 : ℝ) ^ j * (Real.exp 1 + T₀)) := Real.log_le_log hNj_pos h1
      _ = (j : ℝ) * Real.log 2 + Real.log (Real.exp 1 + T₀) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ (j : ℝ) + Real.log (Real.exp 1 + T₀) := by
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hlog_ℓ : Real.log ((ℓ : ℝ) + 1) ≤ (j : ℝ) + 2 + Real.log (Real.exp 1 + T₀) := by
    have hlogT₀ : 0 ≤ Real.log T₀ := Real.log_nonneg hT₀
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hceil_le : (Nat.ceil (Real.log T₀ / Real.log 2) : ℝ) < Real.log T₀ / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlogT₀ hlog2_pos.le)
    have hdiv_le : Real.log T₀ / Real.log 2 ≤ 2 * Real.log T₀ := by
      rw [div_le_iff₀ hlog2_pos]
      have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hℓ_r : (ℓ : ℝ) + 1 ≤ (j : ℝ) + 4 + 2 * Real.log T₀ := by
      have h1 : ℓ + 1 ≤ j + 3 + Nat.ceil (Real.log T₀ / Real.log 2) := hℓ
      have h2 : ((ℓ + 1 : ℕ) : ℝ) ≤
          (j : ℝ) + 3 + (Nat.ceil (Real.log T₀ / Real.log 2) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      linarith
    have hprod_le : (j : ℝ) + 4 + 2 * Real.log T₀ ≤
        ((j : ℝ) + 4) * (1 + Real.log T₀) := by
      have _hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    have h1logT₀ : 1 + Real.log T₀ ≤ Real.exp 1 + T₀ := by
      have hlt : Real.log T₀ ≤ T₀ - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith [Real.one_le_exp zero_le_one]
    have hj4_exp : (j : ℝ) + 4 ≤ 4 * Real.exp (j : ℝ) := by
      have hexp := Real.add_one_le_exp (j : ℝ)
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hcomb : (ℓ : ℝ) + 1 ≤ 4 * Real.exp (j : ℝ) * (Real.exp 1 + T₀) :=
      hℓ_r.trans (hprod_le.trans (mul_le_mul hj4_exp h1logT₀ (by positivity) (by positivity)))
    calc Real.log ((ℓ : ℝ) + 1)
        ≤ Real.log (4 * Real.exp (j : ℝ) * (Real.exp 1 + T₀)) :=
          Real.log_le_log (by positivity) hcomb
      _ = Real.log 4 + (j : ℝ) + Real.log (Real.exp 1 + T₀) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_exp]
      _ ≤ (j : ℝ) + 2 + Real.log (Real.exp 1 + T₀) := by linarith
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hlogJT : 0 ≤ Real.log (zoJT T T₀) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (one_le_zoJT T T₀))
  have hlogT₀ : 0 ≤ Real.log (Real.exp 1 + T₀) := by
    refine Real.log_nonneg ?_
    linarith [Real.one_le_exp zero_le_one]
  rw [zoGammaScan_def]
  push_cast
  linarith

private lemma lower_scan_single_annulus_bad_event
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d T : ℕ} (hd : 2 ≤ d)
    {T₀ δ : ℝ} (hT₀ : 1 ≤ T₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu_meas : ∀ t, Measurable (u t))
    (hu_adp : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (ha_meas : ∀ t < T, StronglyMeasurable[ℱ t] (a t))
    (ha_norm : ∀ t < T, ∀ ω, ‖a t ω‖ = 1)
    (j : ℕ) :
    ∃ B_j : Set Ω, MeasurableSet B_j ∧
      P.real B_j ≤ δ / (2 * (zoJT T T₀ : ℝ)) ∧
      ∀ ω ∉ B_j, ∀ a₀ b₀ : ℕ, a₀ ∈ scanAnnulus T T₀ j → b₀ ∈ scanAnnulus T T₀ j → a₀ ≤ b₀ →
        ∑ t ∈ Finset.Icc a₀ b₀,
            (1 / ((t : ℝ) + T₀)) *
              (1 / (d : ℝ) - ⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) ≤
          (1 / (2 * (d : ℝ))) * ∑ t ∈ Finset.Icc a₀ b₀, (1 / ((t : ℝ) + T₀)) +
            136 / ((d : ℝ) * (2 : ℝ) ^ j * T₀) *
              (6 * zoGammaScan T T₀ δ + 3 * (j : ℝ)) := by
  let w : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + T₀)
  let m_j : ℝ := 1 / ((2 : ℝ) ^ j * T₀)
  let N_j : ℝ := (2 : ℝ) ^ j * T₀ + 1
  let L_j : ℕ := j + 3 + Nat.ceil (Real.log T₀ / Real.log 2)
  have hm_j_pos : 0 < m_j := by dsimp [m_j]; positivity
  have hNj_pos : 0 < N_j := by dsimp [N_j]; positivity
  have hJT_pos : (0 : ℝ) < (zoJT T T₀ : ℝ) := Nat.cast_pos.mpr (one_le_zoJT T T₀)
  let δ_blk : ℕ → ℝ := fun ℓ ↦
    δ / (4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * N_j * (zoJT T T₀ : ℝ))
  let block : ℕ → ℕ → Finset ℕ := fun a₀ ℓ ↦
    (scanAnnulus T T₀ j).filter (fun b₀ ↦
      a₀ ≤ b₀ ∧ (2 : ℝ) ^ ℓ * (m_j / 2) ≤ ∑ t ∈ Finset.Icc a₀ b₀, w t ∧
        ∑ t ∈ Finset.Icc a₀ b₀, w t < (2 : ℝ) ^ (ℓ + 1) * (m_j / 2))
  have hblk_lemma (a₀ : ℕ) (ha₀ : a₀ ∈ scanAnnulus T T₀ j) (ℓ : ℕ) :
      ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ δ_blk ℓ ∧
        ∀ ω ∉ B, ∀ b₀ ∈ block a₀ ℓ,
          ∑ t ∈ Finset.Icc a₀ b₀,
              w t * (1 / (d : ℝ) - ⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) ≤
            (1 / (2 * (d : ℝ))) * ∑ t ∈ Finset.Icc a₀ b₀, w t +
              136 * m_j / (d : ℝ) * Real.log (1 / δ_blk ℓ) := by
    have hδ_pos : 0 < δ_blk ℓ := by dsimp [δ_blk]; positivity
    have hδ_lt : δ_blk ℓ < 1 := by
      dsimp [δ_blk]
      rw [div_lt_one (by positivity)]
      have hℓ1 : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ℓ
        nlinarith
      have hNj1 : 2 ≤ N_j := by
        dsimp [N_j]; have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith
      have hJT1 : (1 : ℝ) ≤ (zoJT T T₀ : ℝ) := by exact_mod_cast one_le_zoJT T T₀
      calc δ < 1 := hδ1
        _ ≤ 4 * 1 * 2 * 1 := by norm_num
        _ ≤ 4 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * N_j * (zoJT T T₀ : ℝ) := by gcongr
    by_cases hne : (block a₀ ℓ).Nonempty
    · set b_max := (block a₀ ℓ).max' hne
      have hb_mem := Finset.max'_mem (block a₀ ℓ) hne
      have hb_ann : b_max ∈ scanAnnulus T T₀ j := (Finset.mem_filter.mp hb_mem).1
      have ha_le_b : a₀ ≤ b_max := (Finset.mem_filter.mp hb_mem).2.1
      have hb_lt_T : b_max < T := Finset.mem_range.mp (Finset.mem_filter.mp hb_ann).1
      let N : ℕ := b_max - a₀ + 1
      have hN : 1 ≤ N := by omega
      have hrN : a₀ + N ≤ T := by omega
      have hw_nn (s : ℕ) (_ : s < N) : 0 ≤ w (a₀ + s) := by dsimp [w]; positivity
      have hw_le (s : ℕ) (_ : s < N) : w (a₀ + s) ≤ m_j := by
        dsimp [w, m_j]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have ha_ann := (Finset.mem_filter.mp ha₀).2.1
        have hcast : (a₀ : ℝ) ≤ ((a₀ + s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a₀ s
        linarith
      have hA_pos : 0 < ∑ s ∈ Finset.range N, w (a₀ + s) := by
        have h0 : 0 < w (a₀ + 0) := by dsimp [w]; positivity
        exact lt_of_lt_of_le h0
          (Finset.single_le_sum (f := fun s ↦ w (a₀ + s))
            (fun s _ ↦ by dsimp [w]; positivity) (Finset.mem_range.mpr hN))
      obtain ⟨B, hB_meas, hB_prob, hB_good⟩ := weighted_block_maximal_bound hd hN hrN
        hu_meas hu_adp hu_indep hu ha_meas ha_norm hm_j_pos hδ_pos hδ_lt hw_nn hw_le hA_pos
        (sgn := -1) (by norm_num)
      refine ⟨B, hB_meas, hB_prob, fun ω hω b₀ hb₀ ↦ ?_⟩
      have hb₀_mem := Finset.mem_filter.mp hb₀
      have hb₀_le_max : b₀ ≤ b_max := Finset.le_max' _ b₀ hb₀
      have hsum_top : ∑ s ∈ Finset.range N, w (a₀ + s) = ∑ t ∈ Finset.Icc a₀ b_max, w t := by
        have hIcc : Finset.Icc a₀ b_max = Finset.Ico a₀ (a₀ + N) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc, Finset.sum_Ico_eq_sum_range, show a₀ + N - a₀ = N by omega]
      have hA_dbl : ∑ s ∈ Finset.range N, w (a₀ + s) ≤ 2 * ∑ t ∈ Finset.Icc a₀ b₀, w t := by
        rw [hsum_top]
        have h1 : ∑ t ∈ Finset.Icc a₀ b_max, w t < (2 : ℝ) ^ (ℓ + 1) * (m_j / 2) :=
          hb_mem |> Finset.mem_filter.mp |>.2.2.2
        have h2 : (2 : ℝ) ^ ℓ * (m_j / 2) ≤ ∑ t ∈ Finset.Icc a₀ b₀, w t := hb₀_mem.2.2.1
        rw [pow_succ] at h1
        linarith
      have hres := hB_good ω hω b₀ hb₀_mem.2.1 (by omega) hA_dbl
      have hrew : ∑ t ∈ Finset.Icc a₀ b₀,
            (-1 : ℝ) * w t * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2 - 1 / (d : ℝ)) =
          ∑ t ∈ Finset.Icc a₀ b₀, w t * (1 / (d : ℝ) - ⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) :=
        Finset.sum_congr rfl fun t _ ↦ by ring
      linarith [hrew]
    · refine ⟨∅, MeasurableSet.empty, by simp [hδ_pos.le], fun _ _ b₀ hb₀ ↦ ?_⟩
      exact absurd ⟨b₀, hb₀⟩ hne
  let Bfn : ℕ → ℕ → Set Ω := fun a₀ ℓ ↦
    if ha₀ : a₀ ∈ scanAnnulus T T₀ j then (hblk_lemma a₀ ha₀ ℓ).choose else ∅
  let B_j : Set Ω := ⋃ a₀ ∈ scanAnnulus T T₀ j, ⋃ ℓ ∈ Finset.range L_j, Bfn a₀ ℓ
  have hB_meas : MeasurableSet B_j := by
    refine Finset.measurableSet_biUnion _ fun a₀ ha₀ ↦
      Finset.measurableSet_biUnion _ fun ℓ _ ↦ ?_
    simp only [Bfn, ha₀, ↓reduceDIte]
    exact (hblk_lemma a₀ ha₀ ℓ).choose_spec.1
  have hB_prob : P.real B_j ≤ δ / (2 * (zoJT T T₀ : ℝ)) := by
    calc P.real B_j
        ≤ ∑ a₀ ∈ scanAnnulus T T₀ j, P.real (⋃ ℓ ∈ Finset.range L_j, Bfn a₀ ℓ) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ a₀ ∈ scanAnnulus T T₀ j, ∑ ℓ ∈ Finset.range L_j, P.real (Bfn a₀ ℓ) :=
          Finset.sum_le_sum fun a₀ _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _a₀ ∈ scanAnnulus T T₀ j, ∑ ℓ ∈ Finset.range L_j, δ_blk ℓ := by
          refine Finset.sum_le_sum fun a₀ ha₀ ↦ Finset.sum_le_sum fun ℓ _ ↦ ?_
          simp only [Bfn, ha₀, ↓reduceDIte]
          exact (hblk_lemma a₀ ha₀ ℓ).choose_spec.2.1
      _ = ((scanAnnulus T T₀ j).card : ℝ) *
            ((δ / (4 * N_j * (zoJT T T₀ : ℝ))) *
              ∑ ℓ ∈ Finset.range L_j, (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          simp only [δ_blk]; ring
      _ ≤ N_j * ((δ / (4 * N_j * (zoJT T T₀ : ℝ))) * 2) := by
          have hcard := scanAnnulus_card_le (T := T) hT₀ j
          have hsum2 := sum_range_inv_sq_succ_le_two L_j
          have hcoef : 0 ≤ δ / (4 * N_j * (zoJT T T₀ : ℝ)) := by positivity
          have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.range L_j, (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          exact mul_le_mul hcard (mul_le_mul_of_nonneg_left hsum2 hcoef)
            (mul_nonneg hcoef hsum_nn) hNj_pos.le
      _ = δ / (2 * (zoJT T T₀ : ℝ)) := by field_simp [hNj_pos.ne', hJT_pos.ne']; ring
  refine ⟨B_j, hB_meas, hB_prob, fun ω hω a₀ b₀ ha₀ hb₀ hab ↦ ?_⟩
  let A : ℝ := ∑ t ∈ Finset.Icc a₀ b₀, w t
  have hA_lo : m_j / 2 ≤ A := by
    have ha₀_mem : a₀ ∈ Finset.Icc a₀ b₀ := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
    have hwa₀ : m_j / 2 ≤ w a₀ := by
      dsimp [m_j, w]
      have ha_hi := (Finset.mem_filter.mp ha₀).2.2
      have ha_pos : 0 < (a₀ : ℝ) + T₀ := by linarith [Nat.cast_nonneg (α := ℝ) a₀]
      rw [div_div, one_div_le_one_div (by positivity) ha_pos]
      rw [pow_succ'] at ha_hi
      linarith
    have hsingle : w a₀ ≤ A := Finset.single_le_sum (fun t _ ↦ by dsimp [w]; positivity) ha₀_mem
    exact hwa₀.trans hsingle
  have hA_hi : A ≤ 2 := by
    have hsub : Finset.Icc a₀ b₀ ⊆ scanAnnulus T T₀ j := fun t ht ↦ by
      have ht_icc := Finset.mem_Icc.mp ht
      have ht_T : t < T := lt_of_le_of_lt ht_icc.2
        (Finset.mem_range.mp (Finset.mem_filter.mp hb₀).1)
      have ha_lo := (Finset.mem_filter.mp ha₀).2.1
      have hb_hi := (Finset.mem_filter.mp hb₀).2.2
      have hta : (a₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_icc.1
      have htb : (t : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast ht_icc.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_T, by linarith, by linarith⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by dsimp [w]; positivity).trans
      (scanAnnulus_weight_sum_le hT₀ j)
  have hratio_ge : 1 ≤ A / (m_j / 2) := (one_le_div (by positivity)).mpr hA_lo
  set m_int : ℕ := Nat.floor (A / (m_j / 2))
  have hm_pos : 1 ≤ m_int := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hratio_ge)
  let ℓ : ℕ := Nat.log 2 m_int
  have hℓ_lo : (2 : ℝ) ^ ℓ * (m_j / 2) ≤ A := by
    have h2 : (2 : ℝ) ^ ℓ ≤ (m_int : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : m_int ≠ 0)
    exact (le_div_iff₀ (by positivity : 0 < m_j / 2)).mp
      (h2.trans (Nat.floor_le (by positivity)))
  have hℓ_hi : A < (2 : ℝ) ^ (ℓ + 1) * (m_j / 2) := by
    have hlt : A / (m_j / 2) < (m_int : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (m_int : ℝ) + 1 ≤ (2 : ℝ) ^ (ℓ + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m_int
    exact (div_lt_iff₀ (by positivity : 0 < m_j / 2)).mp (hlt.trans_le h2)
  have hℓ_lt : ℓ < L_j := by
    have h2pow : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (j + 2) * T₀ := by
      have _h1 : (2 : ℝ) ^ ℓ * (m_j / 2) ≤ 2 := hℓ_lo.trans hA_hi
      have h2 : (2 : ℝ) ^ ℓ ≤ 4 / m_j := by
        rw [le_div_iff₀ hm_j_pos]
        linarith
      calc (2 : ℝ) ^ ℓ ≤ 4 / m_j := h2
        _ = (2 : ℝ) ^ (j + 2) * T₀ := by
            dsimp [m_j]; rw [pow_add]; field_simp; norm_num
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : (ℓ : ℝ) ≤ (j : ℝ) + 2 + Real.log T₀ / Real.log 2 := by
      have h1 : (ℓ : ℝ) * Real.log 2 ≤ ((j : ℝ) + 2) * Real.log 2 + Real.log T₀ := by
        have hpow_eq : ((j : ℝ) + 2) * Real.log 2 = Real.log ((2 : ℝ) ^ (j + 2)) := by
          rw [Real.log_pow]; push_cast; ring
        rw [← Real.log_pow, hpow_eq, ← Real.log_mul (by positivity) (by linarith)]
        exact Real.log_le_log (by positivity) h2pow
      rw [← le_div_iff₀ hlog2_pos] at h1
      calc (ℓ : ℝ) ≤ (((j : ℝ) + 2) * Real.log 2 + Real.log T₀) / Real.log 2 := h1
        _ = (j : ℝ) + 2 + Real.log T₀ / Real.log 2 := by
            field_simp [hlog2_pos.ne']
    have hceil_ge : Real.log T₀ / Real.log 2 ≤ (Nat.ceil (Real.log T₀ / Real.log 2) : ℝ) :=
      Nat.le_ceil _
    have hcast_lt : (ℓ : ℝ) < (L_j : ℝ) := by
      dsimp [L_j]; push_cast; linarith
    exact_mod_cast hcast_lt
  have hω_sub : ω ∉ Bfn a₀ ℓ := fun hmem ↦
    hω (Set.mem_biUnion ha₀ (Set.mem_biUnion (Finset.mem_range.mpr hℓ_lt) hmem))
  simp only [Bfn, ha₀, ↓reduceDIte] at hω_sub
  have hb₀_blk : b₀ ∈ block a₀ ℓ :=
    Finset.mem_filter.mpr ⟨hb₀, hab, hℓ_lo, hℓ_hi⟩
  have hgood := (hblk_lemma a₀ ha₀ ℓ).choose_spec.2.2 ω hω_sub b₀ hb₀_blk
  have hlog_bnd := log_delta_block_le (T := T) hT₀ hδ0 hδ1 hℓ_lt
  have hm_eq : 136 * m_j / (d : ℝ) = 136 / ((d : ℝ) * (2 : ℝ) ^ j * T₀) := by
    dsimp [m_j]; ring
  have hcoef_nn : 0 ≤ 136 * m_j / (d : ℝ) := by positivity
  have herr := mul_le_mul_of_nonneg_left hlog_bnd hcoef_nn
  rw [hm_eq] at herr
  dsimp only [w, m_j, δ_blk, N_j] at hgood
  have hm_eq' : 136 * (1 / ((2 : ℝ) ^ j * T₀)) / (d : ℝ) = 136 / ((d : ℝ) * (2 : ℝ) ^ j * T₀) := by
    ring
  rw [hm_eq'] at hgood
  linarith

private lemma lower_scan_bad_event
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d T : ℕ} (hT : 1 ≤ T) (hd : 2 ≤ d)
    {T₀ δ : ℝ} (hT₀ : 1 ≤ T₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu_meas : ∀ t, Measurable (u t))
    (hu_adp : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (ha_meas : ∀ t < T, StronglyMeasurable[ℱ t] (a t))
    (ha_norm : ∀ t < T, ∀ ω, ‖a t ω‖ = 1) :
    ∃ B_low : Set Ω, MeasurableSet B_low ∧ P.real B_low ≤ δ / 2 ∧
      ∀ ω ∉ B_low, ∀ a₀ b₀ : ℕ, a₀ ≤ b₀ → b₀ < T →
        (1 / (2 * (d : ℝ))) * ∑ t ∈ Finset.Icc a₀ b₀, (1 / ((t : ℝ) + T₀)) -
          zoScanConst / ((d : ℝ) * T₀) * zoGammaScan T T₀ δ ≤
        ∑ t ∈ Finset.Icc a₀ b₀,
          (1 / ((t : ℝ) + T₀)) * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) := by
  have hann (j : ℕ) := lower_scan_single_annulus_bad_event hd hT₀ hδ0 hδ1
    hu_meas hu_adp hu_indep hu ha_meas ha_norm j
  let B : ℕ → Set Ω := fun j ↦ (hann j).choose
  let B_low : Set Ω := ⋃ j ∈ Finset.range (zoJT T T₀), B j
  have hB_meas : MeasurableSet B_low :=
    Finset.measurableSet_biUnion _ fun j _ ↦ (hann j).choose_spec.1
  have hJT_pos : (0 : ℝ) < (zoJT T T₀ : ℝ) := Nat.cast_pos.mpr (one_le_zoJT T T₀)
  have hB_prob : P.real B_low ≤ δ / 2 := by
    calc P.real B_low
        ≤ ∑ j ∈ Finset.range (zoJT T T₀), P.real (B j) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range (zoJT T T₀), δ / (2 * (zoJT T T₀ : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ (hann j).choose_spec.2.1
      _ = (zoJT T T₀ : ℝ) * (δ / (2 * (zoJT T T₀ : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = δ / 2 := by field_simp [hJT_pos.ne']
  refine ⟨B_low, hB_meas, hB_prob, fun ω hω a₀ b₀ _hab hbT ↦ ?_⟩
  let w : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + T₀)
  let ζ : ℕ → ℝ := fun t ↦ ⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2
  let S : ℕ → Finset ℕ := fun j ↦ (scanAnnulus T T₀ j) ∩ Finset.Icc a₀ b₀
  have hpart : Finset.Icc a₀ b₀ = (Finset.range (zoJT T T₀)).biUnion S := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_range, S, Finset.mem_inter, Finset.mem_Icc]
    constructor
    · intro ⟨hat, htb⟩
      obtain ⟨j, hj, ht_ann⟩ := mem_scanAnnulus_exists hT hT₀ (lt_of_le_of_lt htb hbT)
      exact ⟨j, Finset.mem_range.mp hj, ht_ann, hat, htb⟩
    · rintro ⟨j, _, _, hat, htb⟩
      exact ⟨hat, htb⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (zoJT T T₀) : Set ℕ) S := by
    intro j₁ hj₁ j₂ hj₂ hne
    exact ((pairwiseDisjoint_scanAnnulus T (by linarith : 0 ≤ T₀)) hj₁ hj₂ hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hsum_def :
      ∑ t ∈ Finset.Icc a₀ b₀, w t * (1 / (d : ℝ) - ζ t) =
        ∑ j ∈ Finset.range (zoJT T T₀), ∑ t ∈ S j, w t * (1 / (d : ℝ) - ζ t) := by
    rw [hpart, Finset.sum_biUnion hdisj]
  have hsum_w :
      ∑ t ∈ Finset.Icc a₀ b₀, w t =
        ∑ j ∈ Finset.range (zoJT T T₀), ∑ t ∈ S j, w t := by
    rw [hpart, Finset.sum_biUnion hdisj]
  have hpiece (j : ℕ) (hj : j ∈ Finset.range (zoJT T T₀)) :
      ∑ t ∈ S j, w t * (1 / (d : ℝ) - ζ t) ≤
        (1 / (2 * (d : ℝ))) * ∑ t ∈ S j, w t +
          136 / ((d : ℝ) * (2 : ℝ) ^ j * T₀) * (6 * zoGammaScan T T₀ δ + 3 * (j : ℝ)) := by
    by_cases hne : (S j).Nonempty
    · set u₀ := (S j).min' hne
      set v₀ := (S j).max' hne
      have hu_mem := Finset.min'_mem (S j) hne
      have hv_mem := Finset.max'_mem (S j) hne
      have hu_ann : u₀ ∈ scanAnnulus T T₀ j := (Finset.mem_inter.mp hu_mem).1
      have hv_ann : v₀ ∈ scanAnnulus T T₀ j := (Finset.mem_inter.mp hv_mem).1
      have huv : u₀ ≤ v₀ := Finset.min'_le _ _ hv_mem
      have hS_eq : S j = Finset.Icc u₀ v₀ := by
        ext t
        refine ⟨fun ht ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ t ht, Finset.le_max' _ t ht⟩,
          fun ht ↦ ?_⟩
        have ht_icc := Finset.mem_Icc.mp ht
        have hu_icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hu_mem).2
        have hv_icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hv_mem).2
        have ht_T : t < T := lt_of_le_of_lt ht_icc.2
          (Finset.mem_range.mp (Finset.mem_filter.mp hv_ann).1)
        have hu_lo := (Finset.mem_filter.mp hu_ann).2.1
        have hv_hi := (Finset.mem_filter.mp hv_ann).2.2
        have htu : (u₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_icc.1
        have htv : (t : ℝ) ≤ (v₀ : ℝ) := by exact_mod_cast ht_icc.2
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_T, by linarith, by linarith⟩,
            Finset.mem_Icc.mpr ⟨le_trans hu_icc.1 ht_icc.1, le_trans ht_icc.2 hv_icc.2⟩⟩
      rw [hS_eq]
      have hω_j : ω ∉ B j := fun hmem ↦ hω (Set.mem_biUnion hj hmem)
      exact (hann j).choose_spec.2.2 ω hω_j u₀ v₀ hu_ann hv_ann huv
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Finset.sum_empty,
        mul_zero, zero_add]
      have hΓ := one_le_zoGammaScan T (T₀ := T₀) (δ := δ) (by linarith) hδ0 hδ1.le
      positivity
  have hsum_piece :
      ∑ j ∈ Finset.range (zoJT T T₀), ∑ t ∈ S j, w t * (1 / (d : ℝ) - ζ t) ≤
        (1 / (2 * (d : ℝ))) * ∑ j ∈ Finset.range (zoJT T T₀), ∑ t ∈ S j, w t +
          ∑ j ∈ Finset.range (zoJT T T₀),
            136 / ((d : ℝ) * (2 : ℝ) ^ j * T₀) * (6 * zoGammaScan T T₀ δ + 3 * (j : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpiece
  have herr_sum :
      ∑ j ∈ Finset.range (zoJT T T₀),
          136 / ((d : ℝ) * (2 : ℝ) ^ j * T₀) * (6 * zoGammaScan T T₀ δ + 3 * (j : ℝ)) ≤
        zoScanConst / ((d : ℝ) * T₀) * zoGammaScan T T₀ δ := by
    have hsplit (j : ℕ) :
        136 / ((d : ℝ) * (2 : ℝ) ^ j * T₀) * (6 * zoGammaScan T T₀ δ + 3 * (j : ℝ)) =
          (816 * zoGammaScan T T₀ δ / ((d : ℝ) * T₀)) * (1 / 2 : ℝ) ^ j +
            (408 / ((d : ℝ) * T₀)) * ((j : ℝ) * (1 / 2 : ℝ) ^ j) := by
      rw [one_div, inv_pow]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := sum_range_half_pow_le_two (zoJT T T₀)
    have h2 := sum_range_mul_half_pow_le_two (zoJT T T₀)
    have hΓ := one_le_zoGammaScan T (T₀ := T₀) (δ := δ) (by linarith) hδ0 hδ1.le
    have _hd_pos : (0 : ℝ) < d := by positivity
    have hcoef1 : 0 ≤ 816 * zoGammaScan T T₀ δ / ((d : ℝ) * T₀) := by positivity
    have hcoef2 : 0 ≤ 408 / ((d : ℝ) * T₀) := by positivity
    calc (816 * zoGammaScan T T₀ δ / ((d : ℝ) * T₀)) *
            ∑ j ∈ Finset.range (zoJT T T₀), (1 / 2 : ℝ) ^ j +
          (408 / ((d : ℝ) * T₀)) *
            ∑ j ∈ Finset.range (zoJT T T₀), (j : ℝ) * (1 / 2 : ℝ) ^ j
        ≤ (816 * zoGammaScan T T₀ δ / ((d : ℝ) * T₀)) * 2 +
            (408 / ((d : ℝ) * T₀)) * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hcoef1) (mul_le_mul_of_nonneg_left h2 hcoef2)
      _ = (1632 * zoGammaScan T T₀ δ + 816) / ((d : ℝ) * T₀) := by ring
      _ ≤ (2500 * zoGammaScan T T₀ δ) / ((d : ℝ) * T₀) := by
          refine div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = zoScanConst / ((d : ℝ) * T₀) * zoGammaScan T T₀ δ := by
          rw [zoScanConst_def]; ring
  have hdef_eq :
      ∑ t ∈ Finset.Icc a₀ b₀, w t * (1 / (d : ℝ) - ζ t) =
        (1 / (d : ℝ)) * ∑ t ∈ Finset.Icc a₀ b₀, w t - ∑ t ∈ Finset.Icc a₀ b₀, w t * ζ t := by
    have h1 (t : ℕ) : w t * (1 / (d : ℝ) - ζ t) = (1 / (d : ℝ)) * w t - w t * ζ t := by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← hsum_def, ← hsum_w, hdef_eq] at hsum_piece
  have hd_pos : (0 : ℝ) < d := by positivity
  have hhalf : (1 / (d : ℝ)) * ∑ t ∈ Finset.Icc a₀ b₀, w t -
      (1 / (2 * (d : ℝ))) * ∑ t ∈ Finset.Icc a₀ b₀, w t =
      (1 / (2 * (d : ℝ))) * ∑ t ∈ Finset.Icc a₀ b₀, w t := by
    field_simp [hd_pos.ne']; ring
  linarith

end DyadicAnnuli

/-! ### 4. Prefix upper bound event and main theorem -/

section PrefixUpperAndMain

private lemma prefix_upper_bad_event
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d T : ℕ} (hT : 1 ≤ T) (hd : 2 ≤ d)
    {T₀ δ : ℝ} (hT₀ : 1 ≤ T₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu_meas : ∀ t, Measurable (u t))
    (hu_adp : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (ha_meas : ∀ t < T, StronglyMeasurable[ℱ t] (a t))
    (ha_norm : ∀ t < T, ∀ ω, ‖a t ω‖ = 1) :
    ∃ B_pref : Set Ω, MeasurableSet B_pref ∧ P.real B_pref ≤ δ / 2 ∧
      ∀ ω ∉ B_pref, ∀ K : ℕ, 1 ≤ K → K ≤ T →
        (d : ℝ) * ∑ t ∈ Finset.range K,
            (1 / ((t : ℝ) + T₀)) * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) ≤
          zoScanConst * (1 + Real.log ((T : ℝ) + T₀)) +
            zoScanConst / T₀ * zoGammaScan T T₀ δ := by
  let w : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + T₀)
  let m₀ : ℝ := 1 / T₀
  let Vw : ℝ := 2 / T₀
  let Γ : ℝ := zoGammaScan T T₀ δ
  have hT₀_pos : 0 < T₀ := by linarith
  have hm₀_pos : 0 < m₀ := by dsimp [m₀]; positivity
  have hVw_pos : 0 < Vw := by dsimp [Vw]; positivity
  have hΓ_ge : 1 ≤ Γ := one_le_zoGammaScan T hT₀_pos hδ0 hδ1.le
  have hd_pos : (0 : ℝ) < d := by positivity
  have hw_nn (t : ℕ) (_ : t < T) : 0 ≤ w (0 + t) := by dsimp [w]; positivity
  have hw_le (t : ℕ) (_ : t < T) : w (0 + t) ≤ m₀ := by
    dsimp [w, m₀]
    exact one_div_le_one_div_of_le hT₀_pos (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hw_sq : ∑ t ∈ Finset.range T, (w (0 + t)) ^ 2 ≤ Vw := by
    have hsum := sum_Ico_inv_add_sq_le_two_div (Nat.zero_le T) hT₀
    rw [Nat.Ico_zero_eq_range, Nat.cast_zero, zero_add] at hsum
    simpa [w, Vw, one_div, inv_pow] using hsum
  let x : ℝ := (8 * Real.sqrt (2 * Γ / T₀) + 8 * Γ / T₀) / (d : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  let D : ℕ → Ω → ℝ := fun t ω ↦
    1 * w (0 + t) * (⟪u (0 + t) ω, a (0 + t) ω⟫_ℝ ^ 2 / ‖u (0 + t) ω‖ ^ 2 - 1 / (d : ℝ))
  let Mmax : Ω → ℝ := fun ω ↦
    (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) (fun n ↦ ∑ t ∈ Finset.range n, D t ω)
  have hbern := measureReal_max_weighted_proj_diff_ge_le (r := 0) hd hT (by omega)
    hu_meas hu_adp hu_indep hu ha_meas ha_norm hm₀_pos hVw_pos hw_nn hw_le hw_sq
    (sgn := 1) (by norm_num) hx_pos
  have hexp_le :
      Real.exp (-x ^ 2 / (2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x))) ≤ δ / 2 := by
    have hlog_le : Real.log (2 / δ) ≤ Γ := log_two_div_le_zoGammaScan T hT₀_pos hδ0
    have hδ_eq : δ / 2 = Real.exp (-Real.log (2 / δ)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_of_eq hδ_eq.symm)
    rw [neg_div, neg_le_neg_iff,
      le_div_iff₀ (by positivity : 0 < 2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x))]
    have hstep1 :
        Real.log (2 / δ) * (2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x)) ≤
          Γ * (2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x)) :=
      mul_le_mul_of_nonneg_right hlog_le (by positivity)
    refine hstep1.trans ?_
    set s : ℝ := Real.sqrt (2 * Γ / T₀)
    have _hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 2 * Γ / T₀ := Real.sq_sqrt (by positivity)
    have hdx : (d : ℝ) * x = 8 * s + 8 * Γ / T₀ := by
      dsimp [x, s]; field_simp [hd_pos.ne']
    have hmul :
        (d : ℝ) ^ 2 * (Γ * (2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x))) ≤
          (d : ℝ) ^ 2 * x ^ 2 := by
      have hlhs :
          (d : ℝ) ^ 2 * (Γ * (2 * (32 * Vw / (d : ℝ) ^ 2 + 4 * m₀ / (d : ℝ) * x))) =
            128 * Γ / T₀ + 8 * Γ / T₀ * ((d : ℝ) * x) := by
        dsimp [Vw, m₀]; field_simp [hd_pos.ne', hT₀_pos.ne']; ring
      have hrhs : (d : ℝ) ^ 2 * x ^ 2 = ((d : ℝ) * x) ^ 2 := by ring
      rw [hlhs, hrhs, hdx]
      have hrem : (8 * s + 8 * Γ / T₀) ^ 2 - (128 * Γ / T₀ + 8 * Γ / T₀ * (8 * s + 8 * Γ / T₀)) =
          64 * (s ^ 2 - 2 * Γ / T₀) + 64 * (Γ / T₀) * s := by ring
      have hge0 : 0 ≤ 64 * (s ^ 2 - 2 * Γ / T₀) + 64 * (Γ / T₀) * s := by
        rw [hs_sq, sub_self, mul_zero, zero_add]
        positivity
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity : 0 < (d : ℝ) ^ 2)
  have hMmax_meas : Measurable Mmax := by
    have hfn : Mmax = (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
        (fun n ω ↦ ∑ t ∈ Finset.range n, D t ω) := by ext ω; simp [Mmax]
    rw [hfn]
    refine Finset.measurable_sup' (Finset.nonempty_Icc.mpr hT) fun n hn ↦ ?_
    refine Finset.measurable_sum (Finset.range n) fun t ht ↦ ?_
    have htT : t < T := lt_of_lt_of_le (Finset.mem_range.mp ht) (Finset.mem_Icc.mp hn).2
    have hsm : StronglyMeasurable (fun ω ↦
        ⟪u (0 + t) ω, a (0 + t) ω⟫_ℝ ^ 2 / ‖u (0 + t) ω‖ ^ 2) :=
      stronglyMeasurable_sq_inner_div_norm_sq (hu_meas (0 + t)).stronglyMeasurable
        ((ha_meas (0 + t) (by omega)).mono (ℱ.le (0 + t)))
    exact ((hsm.sub stronglyMeasurable_const).const_mul (1 * w (0 + t))).measurable
  refine ⟨{ω | x ≤ Mmax ω}, measurableSet_le measurable_const hMmax_meas, hbern.trans hexp_le,
    fun ω hω K hK1 hKT ↦ ?_⟩
  have hlt : Mmax ω < x := not_le.mp hω
  have hK_mem : K ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hK1, hKT⟩
  have hDK : ∑ t ∈ Finset.range K, D t ω ≤ x :=
    (Finset.le_sup' (fun n ↦ ∑ t ∈ Finset.range n, D t ω) hK_mem).trans hlt.le
  have hDK_eq : ∑ t ∈ Finset.range K, D t ω =
      ∑ t ∈ Finset.range K, w t * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) -
        (1 / (d : ℝ)) * ∑ t ∈ Finset.range K, w t := by
    have hterm (t : ℕ) :
        D t ω = w t * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) - (1 / (d : ℝ)) * w t := by
      dsimp [D]; simp only [zero_add, one_mul]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hDK_eq] at hDK
  have hdx_le : (d : ℝ) * x ≤ 8 + 24 / T₀ * Γ := by
    have hdx : (d : ℝ) * x = 8 * Real.sqrt (2 * Γ / T₀) + 8 * Γ / T₀ := by
      dsimp [x]; field_simp [hd_pos.ne']
    have hsqrt : Real.sqrt (2 * Γ / T₀) ≤ 1 + 2 * Γ / T₀ := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg (2 * Γ / T₀)]
    have _h8 := mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 8)
    have hrew : 8 * (1 + 2 * Γ / T₀) + 8 * Γ / T₀ = 8 + 24 / T₀ * Γ := by ring
    linarith
  have hw_sum : ∑ t ∈ Finset.range K, w t ≤ 1 + Real.log ((T : ℝ) + T₀) := by
    have h1 := sum_Ico_inv_add_le_one_add_log_div (Nat.zero_le K) hT₀
    rw [Nat.Ico_zero_eq_range, Nat.cast_zero, zero_add] at h1
    have h2 := one_add_log_div_le_one_add_log 0 K hT₀
    rw [Nat.cast_zero, zero_add] at h2
    have h3 : 1 + Real.log ((K : ℝ) + T₀) ≤ 1 + Real.log ((T : ℝ) + T₀) := by
      have hKT' : (K : ℝ) + T₀ ≤ (T : ℝ) + T₀ := by
        have : (K : ℝ) ≤ T := by exact_mod_cast hKT
        linarith
      linarith [Real.log_le_log (by positivity) hKT']
    exact h1.trans (h2.trans h3)
  have _hlog_nn : 0 ≤ 1 + Real.log ((T : ℝ) + T₀) := by
    have h2 : (1 : ℝ) ≤ (T : ℝ) + T₀ := by
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    linarith [Real.log_nonneg h2]
  have hscaled : (d : ℝ) * ∑ t ∈ Finset.range K, w t * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) ≤
      ∑ t ∈ Finset.range K, w t + (d : ℝ) * x := by
    have hmul := mul_le_mul_of_nonneg_left hDK hd_pos.le
    have hlhs : (d : ℝ) * (∑ t ∈ Finset.range K, w t * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) -
        (1 / (d : ℝ)) * ∑ t ∈ Finset.range K, w t) =
        (d : ℝ) * ∑ t ∈ Finset.range K, w t * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) -
          ∑ t ∈ Finset.range K, w t := by
      rw [mul_sub, ← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul]
    linarith
  have hfinal : ∑ t ∈ Finset.range K, w t + (d : ℝ) * x ≤
      zoScanConst * (1 + Real.log ((T : ℝ) + T₀)) + zoScanConst / T₀ * Γ := by
    have h1 : 1 ≤ 1 + Real.log ((T : ℝ) + T₀) := by
      have h2 : (1 : ℝ) ≤ (T : ℝ) + T₀ := by
        have : (1 : ℝ) ≤ T := by exact_mod_cast hT
        linarith
      linarith [Real.log_nonneg h2]
    rw [zoScanConst_def]
    have hΓ_nn : 0 ≤ Γ / T₀ := by positivity
    have _h8_le : (8 : ℝ) ≤ 2499 * (1 + Real.log ((T : ℝ) + T₀)) := by linarith
    have h24_le : 24 / T₀ * Γ ≤ 2500 / T₀ * Γ := by
      have _h1' : 24 * (Γ / T₀) ≤ 2500 * (Γ / T₀) := by linarith
      linarith [show 24 / T₀ * Γ = 24 * (Γ / T₀) by ring,
        show 2500 / T₀ * Γ = 2500 * (Γ / T₀) by ring]
    linarith
  exact hscaled.trans hfinal

private lemma one_sub_le_measureReal_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ᵐ ω ∂P, ω ∈ s) :
    1 - δ ≤ P.real s := by
  have huniv : P.real Set.univ ≤ P.real s :=
    ENNReal.toReal_mono (measure_ne_top P s) (measure_mono_ae (h.mono fun _ hω _ ↦ hω))
  rw [probReal_univ] at huniv
  linarith

/-- Uniform weighted scan bounds:
for `T ≥ 1`, `d ≥ 1`, `T₀ ≥ 1`, `0 < δ < 1`, an arbitrary filtration `ℱ`, adapted standard
Gaussian directions `u t` independent of `ℱ t`, and `ℱ t`-strongly measurable unit vectors `a t`,
with probability at least `1 - δ`, the lower scan bound (`\eqref{eq:weighted_lower_scan_loglog}`)
holds simultaneously for all intervals `0 ≤ a₀ ≤ b₀ ≤ T - 1` and the prefix upper bound
(`\eqref{eq:weighted_prefix_upper_loglog}`) holds simultaneously for all `1 ≤ K ≤ T`. -/
theorem measureReal_weighted_scan_bounds
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d T : ℕ} (hT : 1 ≤ T) (hd : 1 ≤ d) {T₀ δ : ℝ} (hT₀ : 1 ≤ T₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ℱ : Filtration ℕ mΩ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu_meas : ∀ t, Measurable (u t))
    (hu_adp : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (ha_meas : ∀ t < T, StronglyMeasurable[ℱ t] (a t))
    (ha_norm : ∀ t < T, ∀ ω, ‖a t ω‖ = 1) :
    let w : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + T₀)
    let ζ : ℕ → Ω → ℝ := fun t ω ↦ ⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2
    1 - δ ≤ P.real {ω |
      (∀ a₀ b₀, a₀ ≤ b₀ → b₀ < T →
        (1 / (2 * (d : ℝ))) * ∑ t ∈ Finset.Icc a₀ b₀, w t -
          zoScanConst / ((d : ℝ) * T₀) * zoGammaScan T T₀ δ ≤
        ∑ t ∈ Finset.Icc a₀ b₀, w t * ζ t ω) ∧
      (∀ K, 1 ≤ K → K ≤ T →
        (d : ℝ) * ∑ t ∈ Finset.range K, w t * ζ t ω ≤
          zoScanConst * (1 + Real.log ((T : ℝ) + T₀)) +
            zoScanConst / T₀ * zoGammaScan T T₀ δ)} := by
  by_cases hd1 : d = 1
  · have hall : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range T,
        ⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2 = 1 :=
      (Finset.eventually_all (I := Finset.range T)).mpr fun t ht ↦
        sq_inner_div_norm_sq_ae_eq_one_random hd1 (hu t) (ha_norm t (Finset.mem_range.mp ht))
    refine one_sub_le_measureReal_of_ae hδ0.le ?_
    filter_upwards [hall] with ω hω
    subst hd1
    refine ⟨fun a₀ b₀ _hab hbT ↦ ?_, fun K hK1 hKT ↦ ?_⟩
    · have hsum_eq :
          ∑ t ∈ Finset.Icc a₀ b₀,
              (1 / ((t : ℝ) + T₀)) * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) =
            ∑ t ∈ Finset.Icc a₀ b₀, (1 / ((t : ℝ) + T₀)) :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [hω t (Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp ht).2 hbT)), mul_one]
      rw [hsum_eq]
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc a₀ b₀, (1 / ((t : ℝ) + T₀)) :=
        Finset.sum_nonneg fun t _ ↦ by positivity
      have hΓ := one_le_zoGammaScan T (T₀ := T₀) (δ := δ) (by linarith) hδ0 hδ1.le
      have hc := zoScanConst_pos
      have herr_nn : 0 ≤ zoScanConst / ((1 : ℕ) * T₀) * zoGammaScan T T₀ δ := by positivity
      simp only [Nat.cast_one, mul_one, one_mul] at herr_nn ⊢
      linarith
    · have hsum_eq :
          ∑ t ∈ Finset.range K,
              (1 / ((t : ℝ) + T₀)) * (⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) =
            ∑ t ∈ Finset.range K, (1 / ((t : ℝ) + T₀)) :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [hω t (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht) hKT)), mul_one]
      rw [hsum_eq, Nat.cast_one, one_mul]
      have hw_sum :
          ∑ t ∈ Finset.range K, (1 / ((t : ℝ) + T₀)) ≤ 1 + Real.log ((T : ℝ) + T₀) := by
        have h1 := sum_Ico_inv_add_le_one_add_log_div (Nat.zero_le K) hT₀
        rw [Nat.Ico_zero_eq_range, Nat.cast_zero, zero_add] at h1
        have h2 := one_add_log_div_le_one_add_log 0 K hT₀
        rw [Nat.cast_zero, zero_add] at h2
        have h3 : 1 + Real.log ((K : ℝ) + T₀) ≤ 1 + Real.log ((T : ℝ) + T₀) := by
          have hKT' : (K : ℝ) + T₀ ≤ (T : ℝ) + T₀ := by
            have : (K : ℝ) ≤ T := by exact_mod_cast hKT
            linarith
          linarith [Real.log_le_log (by positivity) hKT']
        exact h1.trans (h2.trans h3)
      have hΓ := one_le_zoGammaScan T (T₀ := T₀) (δ := δ) (by linarith) hδ0 hδ1.le
      have herr_nn : 0 ≤ zoScanConst / T₀ * zoGammaScan T T₀ δ := by
        have := zoScanConst_pos; positivity
      have hlog_nn : 0 ≤ 1 + Real.log ((T : ℝ) + T₀) := by
        have h2 : (1 : ℝ) ≤ (T : ℝ) + T₀ := by
          have : (1 : ℝ) ≤ T := by exact_mod_cast hT
          linarith
        linarith [Real.log_nonneg h2]
      have hC_ge : 1 ≤ zoScanConst := by rw [zoScanConst_def]; norm_num
      nlinarith
  have hd2 : 2 ≤ d := by omega
  obtain ⟨B_low, hBlow_meas, hBlow_prob, hBlow_good⟩ :=
    lower_scan_bad_event hT hd2 hT₀ hδ0 hδ1 hu_meas hu_adp hu_indep hu ha_meas ha_norm
  obtain ⟨B_pref, hBpref_meas, hBpref_prob, hBpref_good⟩ :=
    prefix_upper_bad_event hT hd2 hT₀ hδ0 hδ1 hu_meas hu_adp hu_indep hu ha_meas ha_norm
  have hB_prob : P.real (B_low ∪ B_pref) ≤ δ := by
    calc P.real (B_low ∪ B_pref)
        ≤ P.real B_low + P.real B_pref := measureReal_union_le B_low B_pref
      _ ≤ δ / 2 + δ / 2 := add_le_add hBlow_prob hBpref_prob
      _ = δ := by ring
  have hBc_prob : 1 - δ ≤ P.real (B_low ∪ B_pref)ᶜ := by
    rw [probReal_compl_eq_one_sub (hBlow_meas.union hBpref_meas)]
    linarith
  refine hBc_prob.trans (measureReal_mono fun ω hω ↦ ?_)
  have hω_low : ω ∉ B_low := fun hmem ↦ hω (Or.inl hmem)
  have hω_pref : ω ∉ B_pref := fun hmem ↦ hω (Or.inr hmem)
  exact ⟨hBlow_good ω hω_low, hBpref_good ω hω_pref⟩

/-- Suffix lower bound (`\eqref{eq:weighted_low_suffix_sum_corrected}`) deduced from the uniform
lower scan bound (`\eqref{eq:weighted_lower_scan_loglog}`): for `1 ≤ K ≤ T` and `s ≤ K - 1`
(covering `s = 0`, i.e., `k = -1`, as well as `s = k + 1` for `0 ≤ k ≤ K - 2`), the weighted
suffix sum on `Finset.Ico s K` inherits the same lower bound. -/
theorem weighted_suffix_sum_of_weighted_lower_scan
    {T : ℕ} {w ζ : ℕ → ℝ} {c Γ : ℝ}
    (hlow : ∀ a₀ b₀, a₀ ≤ b₀ → b₀ < T →
      c * ∑ t ∈ Finset.Icc a₀ b₀, w t - Γ ≤ ∑ t ∈ Finset.Icc a₀ b₀, w t * ζ t)
    {K s : ℕ} (hK1 : 1 ≤ K) (hKT : K ≤ T) (hs : s ≤ K - 1) :
    c * ∑ t ∈ Finset.Ico s K, w t - Γ ≤ ∑ t ∈ Finset.Ico s K, w t * ζ t := by
  have hIco : Finset.Ico s K = Finset.Icc s (K - 1) := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]
  exact hlow s (K - 1) hs (by omega)

end PrefixUpperAndMain

end Papers.arxiv_2605_26547

end
