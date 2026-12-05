module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nabadwip Sarkar and Pradip Das, "Improved Bohr inequalities involving Fréchet derivatives
associated with Holomorphic mappings in Banach spaces", arXiv:2607.25269,
https://arxiv.org/abs/2607.25269. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_25269.Defs
public import Papers.arxiv_2607_25269.Radii

/-!
# Higher-Order Fréchet-Derivative Bohr Inequalities in Banach Spaces

Proves the higher-order Fréchet-derivative tail bound, the sharp higher-order derivative Bohr
inequalities up to `Papers.arxiv_2607_25269.bohrRadiusThree` and
`Papers.arxiv_2607_25269.bohrRadiusFour` on complex Banach spaces, an explicit counterexample
showing the un-squared form can exceed `1` at `Papers.arxiv_2607_25269.bohrRadiusFour 1 2`, and
one-dimensional specializations on `ℂ` from Sarkar--Das (`arXiv:2607.25269`).

## Main declarations

* **Higher-order derivative tail bound**:
  - `Papers.arxiv_2607_25269.summable_inv_factorial_mul_norm_iteratedFDeriv`
  - `Papers.arxiv_2607_25269.tsum_inv_factorial_mul_norm_iteratedFDeriv_le`
* **Higher-order derivative Bohr inequalities and sharpness**:
  - `Papers.arxiv_2607_25269.derivBohrSumOne_le_one`
  - `Papers.arxiv_2607_25269.derivBohrSumTwo_le_one`
  - `Papers.arxiv_2607_25269.exists_derivBohrSumTwo_gt_one_of_gt`
  - `Papers.arxiv_2607_25269.exists_derivBohrSumOne_gt_one_of_gt`
* **Counterexample to the un-squared inequality at the fourth Bohr radius**:
  - `Papers.arxiv_2607_25269.exists_literal_thm4_counterexample`
* **One-dimensional specializations on `ℂ`**:
  - `Papers.arxiv_2607_25269.derivBohrSumOne_id_le_one_complex`
  - `Papers.arxiv_2607_25269.derivBohrSumTwo_id_le_one_complex`

## Source correspondence

* `Banach_4_S_file_.tex` (v2):
  - §3 (higher-order Fréchet-derivative tail estimate):
    `tsum_inv_factorial_mul_norm_iteratedFDeriv_le`.
  - Theorem 3.3: `derivBohrSumOne_le_one` and `exists_derivBohrSumOne_gt_one_of_gt`.
  - Theorem 3.4: `derivBohrSumTwo_le_one`, `exists_derivBohrSumTwo_gt_one_of_gt`, and
    `exists_literal_thm4_counterexample`.
  - Remarks following Theorems 3.3 and 3.4 (recovering `[LSX2018]` Theorems A & B and
    `[ABM2026]` Theorems 3.4 & 3.6): `derivBohrSumOne_id_le_one_complex` and
    `derivBohrSumTwo_id_le_one_complex`.
-/

@[expose] public section

namespace Papers.arxiv_2607_25269

open Complex Filter Metric Set
open scoped Topology

/-! ### 1. Higher-order Fréchet-derivative tail bound -/

section DerivativeTail

private lemma diag_ratio_mono {x₁ x₂ : ℝ} {k : ℕ} (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (hx₂ : x₂ < 1) (hk : 1 ≤ k) :
    x₁ ^ k / ((1 - x₁) ^ k * (1 + x₁)) ≤ x₂ ^ k / ((1 - x₂) ^ k * (1 + x₂)) := by
  have hx₂0 : 0 ≤ x₂ := hx₁.trans hx₁₂
  have hx₁1 : x₁ < 1 := hx₁₂.trans_lt hx₂
  have hden_eq (x : ℝ) : (1 - x) ^ k * (1 + x) = (1 - x) ^ (k - 1) * (1 - x ^ 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    ring
  rw [hden_eq x₁, hden_eq x₂]
  have hden₂_pos : 0 < (1 - x₂) ^ (k - 1) * (1 - x₂ ^ 2) := by
    have h1 : 0 < 1 - x₂ := sub_pos.mpr hx₂
    have h2 : 0 < 1 - x₂ ^ 2 := by nlinarith
    positivity
  have hden_le : (1 - x₂) ^ (k - 1) * (1 - x₂ ^ 2) ≤ (1 - x₁) ^ (k - 1) * (1 - x₁ ^ 2) := by
    have hpow : (1 - x₂) ^ (k - 1) ≤ (1 - x₁) ^ (k - 1) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hx₂.le) (by linarith) (k - 1)
    have hsq : 1 - x₂ ^ 2 ≤ 1 - x₁ ^ 2 := by nlinarith
    exact mul_le_mul hpow hsq (by nlinarith) (pow_nonneg (sub_nonneg.mpr hx₁1.le) _)
  exact div_le_div₀ (pow_nonneg hx₂0 k) (pow_le_pow_left₀ hx₁ hx₁₂ k) hden₂_pos hden_le

private lemma diag_tail_term_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : E → ℂ} {μ_m : E → E} {m s : ℕ} {z : E}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    (hμ_m : IsBanachSchwarzMap μ_m) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hord_m : HasZeroOrderAt μ_m m) (hz_lt : ‖z‖ < 1) :
    ((s.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℂ s F (μ_m z) (fun _ ↦ μ_m z)‖) ≤
      (1 - ‖F (μ_m z)‖ ^ 2) * (‖z‖ ^ (m * s) / ((1 - ‖z‖ ^ m) ^ s * (1 + ‖z‖ ^ m))) := by
  have hz_ball : z ∈ Metric.ball (0 : E) 1 := mem_ball_zero_iff.mpr hz_lt
  have hw_ball : μ_m z ∈ Metric.ball (0 : E) 1 := hμ_m.mapsTo hz_ball
  have hw_le : ‖μ_m z‖ ≤ ‖z‖ ^ m := hμ_m.norm_le_pow_of_hasZeroOrderAt hord_m hz_ball
  have hrm_lt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  have hw_lt : ‖μ_m z‖ < 1 := hw_le.trans_lt hrm_lt
  have hF_le : ‖F (μ_m z)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hF_maps hw_ball)
  have h1F : 0 ≤ 1 - ‖F (μ_m z)‖ ^ 2 := by nlinarith [norm_nonneg (F (μ_m z))]
  have hsp := norm_iteratedFDeriv_diag_le_of_mapsTo_ball hF_diff hF_maps hs hw_ball
  have hfact_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hmul := mul_le_mul_of_nonneg_left hsp (inv_nonneg.mpr hfact_pos.le)
  have hw_1m : 1 - ‖μ_m z‖ ≠ 0 := (sub_pos.mpr hw_lt).ne'
  have hw_1p : 1 + ‖μ_m z‖ ≠ 0 := by positivity
  have h1w2 : 1 - ‖μ_m z‖ ^ 2 = (1 - ‖μ_m z‖) * (1 + ‖μ_m z‖) := by ring
  have hrewrite : (s.factorial : ℝ)⁻¹ * ((s.factorial : ℝ) * (1 - ‖F (μ_m z)‖ ^ 2) /
        (1 - ‖μ_m z‖ ^ 2) ^ s * (1 + ‖μ_m z‖) ^ (s - 1) * ‖μ_m z‖ ^ s) =
      (1 - ‖F (μ_m z)‖ ^ 2) * (‖μ_m z‖ ^ s / ((1 - ‖μ_m z‖) ^ s * (1 + ‖μ_m z‖))) := by
    rw [h1w2, mul_pow]
    conv_lhs =>
      rw [← Nat.sub_add_cancel hs, pow_succ (1 + ‖μ_m z‖) (s - 1), Nat.sub_add_cancel hs]
    field_simp [hfact_pos.ne', hw_1m, hw_1p]
  rw [hrewrite] at hmul
  have hmono := mul_le_mul_of_nonneg_left
    (diag_ratio_mono (norm_nonneg _) hw_le hrm_lt hs) h1F
  rw [← pow_mul] at hmono
  exact hmul.trans hmono

private lemma norm_lt_one_of_two_mul_pow_lt_one {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {z : E} (hz : 2 * ‖z‖ ^ m < 1) : ‖z‖ < 1 := by
  by_contra! h1
  have hpow : 1 ≤ ‖z‖ ^ m := one_le_pow₀ h1
  linarith

private lemma geom_tail_eq {a q : ℝ} {N k : ℕ} (hq : q < 1) :
    a * (q ^ (k + N) / ((1 - q) ^ (k + N) * (1 + q))) =
      (a * (q ^ N / ((1 - q) ^ N * (1 + q)))) * (q / (1 - q)) ^ k := by
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq).ne'
  rw [pow_add, pow_add, div_pow]
  field_simp [h1q]

/-- Summability of the higher-order Fréchet-derivative tail series at `μ_m z` whenever
`2 * ‖z‖ ^ m < 1`, `1 ≤ m`, and `1 ≤ N`. -/
theorem summable_inv_factorial_mul_norm_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} {μ_m : E → E} {m N : ℕ} {z : E}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    (hμ_m : IsBanachSchwarzMap μ_m) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hord_m : HasZeroOrderAt μ_m m) (hz : 2 * ‖z‖ ^ m < 1) :
    Summable fun k : ℕ ↦ ((k + N).factorial : ℝ)⁻¹ *
      ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖ := by
  have hz_lt : ‖z‖ < 1 := norm_lt_one_of_two_mul_pow_lt_one hz
  let q : ℝ := ‖z‖ ^ m
  have hq0 : 0 ≤ q := pow_nonneg (norm_nonneg z) m
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hρ0 : 0 ≤ q / (1 - q) := div_nonneg hq0 h1q.le
  have hρ1 : q / (1 - q) < 1 := (div_lt_one h1q).mpr (by linarith)
  have hgeom : Summable fun k : ℕ ↦
      (1 - ‖F (μ_m z)‖ ^ 2) * (q ^ N / ((1 - q) ^ N * (1 + q))) * (q / (1 - q)) ^ k :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
  rw [← geom_tail_eq hq1, ← pow_mul]
  exact diag_tail_term_le hF_diff hF_maps hμ_m hm (by omega) hord_m hz_lt

/-- Higher-order Fréchet-derivative tail bound: for `1 ≤ m`, `1 ≤ N`, `2 * ‖z‖ ^ m < 1`, and a
Banach Schwarz map `μ_m` vanishing to order `m` at `0`, the normalized `k ≥ N` derivative tail at
`μ_m z` is bounded by `(1 - ‖F (μ_m z)‖ ^ 2) * (‖z‖ ^ (m * N) / ((1 - ‖z‖ ^ m) ^ (N - 1) *`
`(1 + ‖z‖ ^ m) * (1 - 2 * ‖z‖ ^ m)))`. -/
theorem tsum_inv_factorial_mul_norm_iteratedFDeriv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} {μ_m : E → E} {m N : ℕ} {z : E}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    (hμ_m : IsBanachSchwarzMap μ_m) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hord_m : HasZeroOrderAt μ_m m) (hz : 2 * ‖z‖ ^ m < 1) :
    (∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ *
        ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖) ≤
      (1 - ‖F (μ_m z)‖ ^ 2) *
        (‖z‖ ^ (m * N) / ((1 - ‖z‖ ^ m) ^ (N - 1) * (1 + ‖z‖ ^ m) * (1 - 2 * ‖z‖ ^ m))) := by
  have hz_lt : ‖z‖ < 1 := norm_lt_one_of_two_mul_pow_lt_one hz
  let q : ℝ := ‖z‖ ^ m
  have hq0 : 0 ≤ q := pow_nonneg (norm_nonneg z) m
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h12q : 0 < 1 - 2 * q := sub_pos.mpr hz
  have hρ0 : 0 ≤ q / (1 - q) := div_nonneg hq0 h1q.le
  have hρ1 : q / (1 - q) < 1 := (div_lt_one h1q).mpr (by linarith)
  let c : ℝ := (1 - ‖F (μ_m z)‖ ^ 2) * (q ^ N / ((1 - q) ^ N * (1 + q)))
  have hsum_lhs :=
    summable_inv_factorial_mul_norm_iteratedFDeriv hF_diff hF_maps hμ_m hm hN hord_m hz
  have hsum_rhs : Summable fun k : ℕ ↦ c * (q / (1 - q)) ^ k :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left c
  have hle : (∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ *
        ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖) ≤
      ∑' k : ℕ, c * (q / (1 - q)) ^ k := by
    refine hsum_lhs.tsum_le_tsum (fun k ↦ ?_) hsum_rhs
    dsimp only [c]
    rw [← geom_tail_eq hq1, ← pow_mul]
    exact diag_tail_term_le hF_diff hF_maps hμ_m hm (by omega) hord_m hz_lt
  have htsum_rhs : (∑' k : ℕ, c * (q / (1 - q)) ^ k) =
      (1 - ‖F (μ_m z)‖ ^ 2) *
        (‖z‖ ^ (m * N) / ((1 - q) ^ (N - 1) * (1 + q) * (1 - 2 * q))) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    have h1ρ : 1 - q / (1 - q) = (1 - 2 * q) / (1 - q) := by
      field_simp [h1q.ne']
      ring
    have h1qN : (1 - q) ^ N = (1 - q) ^ (N - 1) * (1 - q) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
    have hqN : q ^ N = ‖z‖ ^ (m * N) := by rw [← pow_mul]
    dsimp only [c]
    rw [h1ρ, h1qN, hqN]
    field_simp [h1q.ne', h12q.ne', (by positivity : (0 : ℝ) < 1 + q)]
  exact hle.trans_eq htsum_rhs

end DerivativeTail

/-! ### 2. Higher-order derivative Bohr inequalities -/

section MainInequalities

/-- First higher-order derivative Bohr inequality: for `1 ≤ m`, `1 ≤ N`, a holomorphic map
`F : E → ℂ` sending `Metric.ball 0 1` into `Metric.closedBall 0 1`, and a Banach Schwarz map
`μ_m : E → E` with a zero of order `m` at `0`, `derivBohrSumOne F μ_m N z ≤ 1`
whenever `‖z‖ ≤ Papers.arxiv_2607_25269.bohrRadiusThree m N`. -/
theorem derivBohrSumOne_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} {μ_m : E → E} {m N : ℕ} {z : E}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    (hμ_m : IsBanachSchwarzMap μ_m) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hord_m : HasZeroOrderAt μ_m m) (hz : ‖z‖ ≤ bohrRadiusThree m N) :
    derivBohrSumOne F μ_m N z ≤ 1 := by
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (bohrRadiusThree_lt_one hm hN)
  have hz_ball : z ∈ Metric.ball (0 : E) 1 := mem_ball_zero_iff.mpr hz_lt
  have hpow_le : ‖z‖ ^ m ≤ (bohrRadiusThree m N) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz m
  have h2pow : 2 * ‖z‖ ^ m < 1 := by linarith [bohrRadiusThree_pow_lt_half hm hN]
  have htail :=
    tsum_inv_factorial_mul_norm_iteratedFDeriv_le hF_diff hF_maps hμ_m hm hN hord_m h2pow
  have ht_le : ‖F (μ_m z)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hF_maps (hμ_m.mapsTo hz_ball))
  have h1t : 0 ≤ 1 - ‖F (μ_m z)‖ ^ 2 := by nlinarith [norm_nonneg (F (μ_m z))]
  have hpoly : bohrPolyThree m N ‖z‖ ≤ 0 := bohrPolyThree_nonpos_of_le hm hN (norm_nonneg z) hz
  rw [bohrPolyThree_apply] at hpoly
  let D : ℝ := (1 - ‖z‖ ^ m) ^ (N - 1) * (1 + ‖z‖ ^ m) * (1 - 2 * ‖z‖ ^ m)
  have hD_pos : 0 < D := by
    have h1 : 0 < 1 - ‖z‖ ^ m := by linarith [pow_nonneg (norm_nonneg z) m]
    have h2 : 0 < 1 + ‖z‖ ^ m := by positivity
    have h3 : 0 < 1 - 2 * ‖z‖ ^ m := sub_pos.mpr h2pow
    positivity
  have hlam : ‖z‖ ^ (m * N) / D ≤ 1 / 2 := (div_le_iff₀ hD_pos).mpr (by linarith)
  rw [derivBohrSumOne_apply]
  calc ‖F (μ_m z)‖ + ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ *
          ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖
      ≤ ‖F (μ_m z)‖ + (1 - ‖F (μ_m z)‖ ^ 2) * (‖z‖ ^ (m * N) / D) := by linarith
    _ ≤ ‖F (μ_m z)‖ + (1 - ‖F (μ_m z)‖ ^ 2) * (1 / 2) := by gcongr
    _ = 1 - (1 - ‖F (μ_m z)‖) ^ 2 / 2 := by ring
    _ ≤ 1 := by linarith [sq_nonneg (1 - ‖F (μ_m z)‖)]

/-- Second higher-order derivative Bohr inequality: for `1 ≤ m`, `1 ≤ N`, a holomorphic map
`F : E → ℂ` sending `Metric.ball 0 1` into `Metric.closedBall 0 1`, and a Banach Schwarz map
`μ_m : E → E` with a zero of order `m` at `0`, `derivBohrSumTwo F μ_m N z ≤ 1`
whenever `‖z‖ ≤ Papers.arxiv_2607_25269.bohrRadiusFour m N`. -/
theorem derivBohrSumTwo_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} {μ_m : E → E} {m N : ℕ} {z : E}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    (hμ_m : IsBanachSchwarzMap μ_m) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hord_m : HasZeroOrderAt μ_m m) (hz : ‖z‖ ≤ bohrRadiusFour m N) :
    derivBohrSumTwo F μ_m N z ≤ 1 := by
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (bohrRadiusFour_lt_one hm hN)
  have hz_ball : z ∈ Metric.ball (0 : E) 1 := mem_ball_zero_iff.mpr hz_lt
  have hpow_le : ‖z‖ ^ m ≤ (bohrRadiusFour m N) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz m
  have h2pow : 2 * ‖z‖ ^ m < 1 := by linarith [bohrRadiusFour_pow_lt_half hm hN]
  have htail :=
    tsum_inv_factorial_mul_norm_iteratedFDeriv_le hF_diff hF_maps hμ_m hm hN hord_m h2pow
  have ht_le : ‖F (μ_m z)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hF_maps (hμ_m.mapsTo hz_ball))
  have h1t : 0 ≤ 1 - ‖F (μ_m z)‖ ^ 2 := by nlinarith [norm_nonneg (F (μ_m z))]
  have hpoly : bohrPolyFour m N ‖z‖ ≤ 0 := bohrPolyFour_nonpos_of_le hm hN (norm_nonneg z) hz
  rw [bohrPolyFour_apply] at hpoly
  let D : ℝ := (1 - ‖z‖ ^ m) ^ (N - 1) * (1 + ‖z‖ ^ m) * (1 - 2 * ‖z‖ ^ m)
  have hD_pos : 0 < D := by
    have h1 : 0 < 1 - ‖z‖ ^ m := by linarith [pow_nonneg (norm_nonneg z) m]
    have h2 : 0 < 1 + ‖z‖ ^ m := by positivity
    have h3 : 0 < 1 - 2 * ‖z‖ ^ m := sub_pos.mpr h2pow
    positivity
  have hlam : ‖z‖ ^ (m * N) / D ≤ 1 := (div_le_iff₀ hD_pos).mpr (by linarith)
  rw [derivBohrSumTwo_apply]
  calc ‖F (μ_m z)‖ ^ 2 + ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ *
          ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖
      ≤ ‖F (μ_m z)‖ ^ 2 + (1 - ‖F (μ_m z)‖ ^ 2) * (‖z‖ ^ (m * N) / D) := by linarith
    _ ≤ ‖F (μ_m z)‖ ^ 2 + (1 - ‖F (μ_m z)‖ ^ 2) * 1 := by gcongr
    _ = 1 := by ring

end MainInequalities

/-! ### 3. Sharpness of `bohrRadiusThree` and `bohrRadiusFour` -/

section Sharpness

private lemma exists_unit_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] :
    ∃ (z₀ : E) (ℓ : E →L[ℂ] ℂ), ‖z₀‖ = 1 ∧ ‖ℓ‖ = 1 ∧ ℓ z₀ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let z₀ : E := (‖x‖ : ℂ)⁻¹ • x
  have hz₀ : ‖z₀‖ = 1 := by
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
      inv_mul_cancel₀ hxpos.ne']
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀]; exact one_ne_zero)
  obtain ⟨ℓ, hℓ⟩ := nonempty_dualNormingSet hz₀_ne
  rw [mem_dualNormingSet_iff, hz₀, Complex.ofReal_one] at hℓ
  exact ⟨z₀, ℓ, hz₀, hℓ.2, hℓ.1⟩

private lemma exists_b_tail_gt_one_of_half_lt {m N : ℕ} {r : ℝ} (hm : 1 ≤ m)
    (hr0 : 0 < r) (hr1 : r < 1) (h2q : 1 < 2 * r ^ m) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ 2 * b * r ^ m < 1 ∧
      1 < (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) /
        ((1 - b * r ^ m) ^ N * (1 - 2 * b * r ^ m)) := by
  let q : ℝ := r ^ m
  have hq0 : 0 < q := pow_pos hr0 m
  have hq1 : q < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  let b₀ : ℝ := (2 * q)⁻¹
  have hb₀_pos : 0 < b₀ := by positivity
  have hb₀_lt1 : b₀ < 1 := inv_lt_one_of_one_lt₀ h2q
  have h2b₀q : 2 * b₀ * q = 1 := by
    dsimp only [b₀]
    field_simp [hq0.ne']
  let C : ℝ := (1 - b₀ ^ 2) * (b₀ / 2) ^ (N - 1) * r ^ (m * N)
  have hC_pos : 0 < C := by
    have h1 : 0 < 1 - b₀ ^ 2 := by nlinarith
    positivity
  let ε : ℝ := min (b₀ / 2) (C / (4 * q))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_half : ε ≤ b₀ / 2 := min_le_left _ _
  have hε_C : ε ≤ C / (4 * q) := min_le_right _ _
  let b : ℝ := b₀ - ε
  have hb_ge : b₀ / 2 ≤ b := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb_ge
  have hbb₀ : b < b₀ := by linarith
  have hb1 : b < 1 := hbb₀.trans hb₀_lt1
  have h2b : 2 * b * q < 1 := by
    have hmul : 2 * b * q < 2 * b₀ * q := by nlinarith
    linarith [h2b₀q]
  refine ⟨b, hb0, hb1, h2b, ?_⟩
  have h1bq_pos : 0 < 1 - b * q := by linarith [mul_pos hb0 hq0]
  have h1bq_le : 1 - b * q ≤ 1 := by linarith [mul_pos hb0 hq0]
  have h12bq_pos : 0 < 1 - 2 * b * q := sub_pos.mpr h2b
  have h12bq_eq : 1 - 2 * b * q = 2 * q * ε := by
    dsimp only [b]
    linarith [h2b₀q]
  have h12bq_le : 1 - 2 * b * q ≤ C / 2 := by
    rw [h12bq_eq]
    calc 2 * q * ε ≤ 2 * q * (C / (4 * q)) := mul_le_mul_of_nonneg_left hε_C (by positivity)
      _ = C / 2 := by field_simp [hq0.ne']; ring
  have hden_pos : 0 < (1 - b * q) ^ N * (1 - 2 * b * q) := by positivity
  have hden_le : (1 - b * q) ^ N * (1 - 2 * b * q) ≤ C / 2 := by
    calc (1 - b * q) ^ N * (1 - 2 * b * q) ≤ 1 * (C / 2) :=
          mul_le_mul (pow_le_one₀ h1bq_pos.le h1bq_le) h12bq_le h12bq_pos.le zero_le_one
      _ = C / 2 := one_mul _
  have hnum_ge : C ≤ (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) := by
    have h1 : 1 - b₀ ^ 2 ≤ 1 - b ^ 2 := by nlinarith
    have h2 : (b₀ / 2) ^ (N - 1) ≤ b ^ (N - 1) := pow_le_pow_left₀ (by positivity) hb_ge (N - 1)
    have h3 : 0 ≤ r ^ (m * N) := pow_nonneg hr0.le _
    dsimp only [C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by nlinarith)) h3
  have hge2 : 2 ≤ (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) /
      ((1 - b * q) ^ N * (1 - 2 * b * q)) := by
    calc (2 : ℝ) = C / (C / 2) := by field_simp [hC_pos.ne']
      _ ≤ (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) / ((1 - b * q) ^ N * (1 - 2 * b * q)) :=
          div_le_div₀ (hC_pos.le.trans hnum_ge) hnum_ge hden_pos hden_le
  linarith

private lemma exists_b_derivBohrSumTwo_gt_one_of_half_eq {m N : ℕ} {r : ℝ}
    (h2q : 2 * r ^ m = 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ 2 * b * r ^ m < 1 ∧
      1 < ((b - r ^ m) / (1 - b * r ^ m)) ^ 2 +
        (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) / ((1 - b * r ^ m) ^ N * (1 - 2 * b * r ^ m)) := by
  let g : ℝ → ℝ := fun b ↦ ((b - 1 / 2) / (1 - b / 2)) ^ 2 +
    (1 + b) * b ^ (N - 1) * (1 / 2 : ℝ) ^ N / (1 - b / 2) ^ N
  have hg_cont : ContinuousAt g 1 := by
    have hden1 : (1 - (1 : ℝ) / 2) ≠ 0 := by norm_num
    have hdenN : (1 - (1 : ℝ) / 2) ^ N ≠ 0 := pow_ne_zero N hden1
    refine ContinuousAt.add ?_ ?_
    · exact (((continuousAt_id.sub continuousAt_const).div
        (continuousAt_const.sub (continuousAt_id.div_const 2)) hden1).pow 2)
    · exact (((continuousAt_const.add continuousAt_id).mul
        (continuousAt_id.pow (N - 1))).mul continuousAt_const).div
        ((continuousAt_const.sub (continuousAt_id.div_const 2)).pow N) hdenN
  have hg1 : 1 < g 1 := by
    have hval : g 1 = 3 := by
      dsimp only [g]
      have h12 : (1 - (1 : ℝ) / 2) ^ N = (1 / 2 : ℝ) ^ N := by norm_num
      rw [h12]
      field_simp [pow_ne_zero N (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      norm_num
    linarith
  have hev : ∀ᶠ b in 𝓝 (1 : ℝ), 1 < g b := hg_cont.tendsto.eventually (lt_mem_nhds hg1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  let b : ℝ := 1 - min (1 / 4) (δ / 2)
  have hmin_pos : 0 < min (1 / 4) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
  have hmin_le1 : min (1 / 4) (δ / 2) ≤ 1 / 4 := min_le_left _ _
  have hmin_le2 : min (1 / 4) (δ / 2) ≤ δ / 2 := min_le_right _ _
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hq_eq : r ^ m = 1 / 2 := by linarith
  have h2b : 2 * b * r ^ m < 1 := by rw [hq_eq]; linarith
  have hb_mem : b ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  have hgb : 1 < g b := hδ hb_mem
  have hrmN : r ^ (m * N) = (1 / 2 : ℝ) ^ N := by rw [pow_mul, hq_eq]
  have hge_eq : ((b - r ^ m) / (1 - b * r ^ m)) ^ 2 +
      (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) / ((1 - b * r ^ m) ^ N * (1 - 2 * b * r ^ m)) =
      g b := by
    dsimp only [g]
    rw [hq_eq, hrmN]
    have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.ne'
    have h1b2 : 1 - b / 2 ≠ 0 := by linarith
    have hfac : 1 - b ^ 2 = (1 - b) * (1 + b) := by ring
    have h2 : 1 - 2 * b * (1 / 2) = 1 - b := by ring
    have hmul : b * (1 / 2) = b / 2 := by ring
    rw [hfac, h2, hmul]
    field_simp [h1b, pow_ne_zero N h1b2]
  exact ⟨b, hb0, hb1, h2b, hge_eq ▸ hgb⟩

private lemma exists_b_derivBohrSumTwo_gt_one_of_half_lt_r {m N : ℕ} {r : ℝ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) (hr_gt : bohrRadiusFour m N < r) (h2q : 2 * r ^ m < 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ 2 * b * r ^ m < 1 ∧
      1 < ((b - r ^ m) / (1 - b * r ^ m)) ^ 2 +
        (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) / ((1 - b * r ^ m) ^ N * (1 - 2 * b * r ^ m)) := by
  have hr0 : 0 < r := (bohrRadiusFour_pos hm hN).trans hr_gt
  let q : ℝ := r ^ m
  have hpoly : 0 < bohrPolyFour m N r := bohrPolyFour_pos_of_lt hm hN hr_gt h2q
  rw [bohrPolyFour_apply] at hpoly
  let D4 : ℝ → ℝ := fun b ↦
    -(1 - q ^ 2) / (1 - b * q) ^ 2 + b ^ (N - 1) * r ^ (m * N) / ((1 - b * q) ^ N * (1 - 2 * b * q))
  have h1q : 1 - q ≠ 0 := by linarith [pow_nonneg hr0.le m]
  have h12q : 1 - 2 * q ≠ 0 := (sub_pos.mpr h2q).ne'
  have hD4_cont : ContinuousAt D4 1 := by
    have hd1 : (1 - 1 * q) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using h1q)
    have hd2 : (1 - 1 * q) ^ N * (1 - 2 * 1 * q) ≠ 0 := by
      simp only [one_mul, mul_one]
      exact mul_ne_zero (pow_ne_zero N h1q) h12q
    refine ContinuousAt.add ?_ ?_
    · exact continuousAt_const.div
        ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow 2) hd1
    · exact ((continuousAt_id.pow (N - 1)).mul continuousAt_const).div
        (((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow N).mul
          (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul
            continuousAt_const))) hd2
  have hD4_1 : 0 < D4 1 := by
    have hden_pos : 0 < (1 - q) ^ N * (1 - 2 * q) :=
      mul_pos (pow_pos (by linarith [pow_nonneg hr0.le m]) N) (sub_pos.mpr h2q)
    have hD4_eq : D4 1 = (r ^ (m * N) - (1 - q) ^ (N - 1) * (1 + q) * (1 - 2 * q)) /
        ((1 - q) ^ N * (1 - 2 * q)) := by
      rw [eq_div_iff hden_pos.ne']
      dsimp only [D4]
      simp only [one_mul, mul_one, one_pow]
      have h1qN : (1 - q) ^ N = (1 - q) ^ (N - 1) * (1 - q) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
      have h1q2 : -(1 - q ^ 2) / (1 - q) ^ 2 = -(1 + q) / (1 - q) := by
        rw [show -(1 - q ^ 2) = -((1 - q) * (1 + q)) by ring, sq, neg_div, neg_div,
          mul_div_mul_left _ _ h1q]
      rw [h1q2, add_mul, div_mul_cancel₀ _ hden_pos.ne', h1qN]
      calc -(1 + q) / (1 - q) * ((1 - q) ^ (N - 1) * (1 - q) * (1 - 2 * q)) + r ^ (m * N)
          = -(1 + q) * (1 - q) ^ (N - 1) * (1 - 2 * q) * ((1 - q) / (1 - q)) + r ^ (m * N) := by
              ring
        _ = r ^ (m * N) - (1 - q) ^ (N - 1) * (1 + q) * (1 - 2 * q) := by
            rw [div_self h1q, mul_one]; ring
    rw [hD4_eq]
    exact div_pos hpoly hden_pos
  have hev : ∀ᶠ b in 𝓝 (1 : ℝ), 0 < D4 b := hD4_cont.tendsto.eventually (lt_mem_nhds hD4_1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  let b : ℝ := 1 - min (1 / 2) (δ / 2)
  have hmin_pos : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
  have hmin_le1 : min (1 / 2) (δ / 2) ≤ 1 / 2 := min_le_left _ _
  have hmin_le2 : min (1 / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have h2b : 2 * b * r ^ m < 1 := by
    have hq_nn : 0 ≤ r ^ m := pow_nonneg hr0.le m
    nlinarith
  have hb_mem : b ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  have hD4_b : 0 < D4 b := hδ hb_mem
  have h1b2_pos : 0 < 1 - b ^ 2 := by nlinarith
  have h1bq_ne : 1 - b * q ≠ 0 := by
    have hq_lt : q < 1 := by linarith [pow_nonneg hr0.le m]
    nlinarith
  have h12bq_ne : 1 - 2 * b * q ≠ 0 := (sub_pos.mpr h2b).ne'
  have hid : ((b - q) / (1 - b * q)) ^ 2 +
      (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) / ((1 - b * q) ^ N * (1 - 2 * b * q)) - 1 =
      (1 - b ^ 2) * D4 b := by
    dsimp only [D4]
    field_simp [h1bq_ne, h12bq_ne, pow_ne_zero N h1bq_ne]
    ring
  refine ⟨b, hb0, hb1, h2b, ?_⟩
  rw [← sub_pos, hid]
  exact mul_pos h1b2_pos hD4_b

/-- Sharpness of `bohrRadiusFour`: on any nontrivial complex normed space `E`,
for any `1 ≤ m`, `1 ≤ N`, and `bohrRadiusFour m N < r < 1`, there exist a holomorphic unit-ball
self-map `F`, a Banach Schwarz map `μ_m` vanishing to order `m` at `0`, and `z` with `‖z‖ = r` such
that `1 < Papers.arxiv_2607_25269.derivBohrSumTwo F μ_m N z`. -/
theorem exists_derivBohrSumTwo_gt_one_of_gt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {r : ℝ}
    (hr_gt : bohrRadiusFour m N < r) (hr1 : r < 1) :
    ∃ (F : E → ℂ) (μ_m : E → E) (z : E),
      DifferentiableOn ℂ F (Metric.ball (0 : E) 1) ∧
      Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.ball (0 : ℂ) 1) ∧
      IsBanachSchwarzMap μ_m ∧ HasZeroOrderAt μ_m m ∧
      ‖z‖ = r ∧ 1 < derivBohrSumTwo F μ_m N z := by
  have hr0 : 0 < r := (bohrRadiusFour_pos hm hN).trans hr_gt
  obtain ⟨z₀, ℓ, hz₀, hℓ, hℓz⟩ := exists_unit_dual (E := E)
  have hb_ex : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ 2 * b * r ^ m < 1 ∧
      1 < ((b - r ^ m) / (1 - b * r ^ m)) ^ 2 +
        (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) /
          ((1 - b * r ^ m) ^ N * (1 - 2 * b * r ^ m)) := by
    rcases lt_trichotomy (2 * r ^ m) 1 with hlt | heq | hgt
    · exact exists_b_derivBohrSumTwo_gt_one_of_half_lt_r hm hN hr_gt hlt
    · exact exists_b_derivBohrSumTwo_gt_one_of_half_eq heq
    · obtain ⟨b, hb0, hb1, h2b, htail⟩ := exists_b_tail_gt_one_of_half_lt hm hr0 hr1 hgt
      exact ⟨b, hb0, hb1, h2b, lt_add_of_nonneg_of_lt (sq_nonneg _) htail⟩
  obtain ⟨b, hb0, hb1, h2b, hval⟩ := hb_ex
  let F : E → ℂ := extremalMapTwo b ℓ
  let μ_m : E → E := extremalSchwarzMap ℓ m
  let z : E := (r : ℂ) • z₀
  refine ⟨F, μ_m, z, differentiableOn_extremalMapTwo hb0.le hb1 hℓ.le,
    mapsTo_ball_extremalMapTwo hb0.le hb1 hℓ.le,
    isBanachSchwarzMap_extremalSchwarzMap hm hℓ.le,
    hasZeroOrderAt_extremalSchwarzMap hm hℓ, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hz₀, mul_one]
  · rw [derivBohrSumTwo_extremalMapTwo hb0 hb1 hr0.le hr1 h2b hm hN hz₀ hℓz hℓ.le]
    exact hval

private lemma exists_b_derivBohrSumOne_gt_one_of_half_lt_r {m N : ℕ} {r : ℝ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) (hr_gt : bohrRadiusThree m N < r) (hr1 : r < 1) (h2q : 2 * r ^ m < 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ 2 * b * r ^ m < 1 ∧
      1 < |b - r ^ m| / (1 - b * r ^ m) +
        (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) /
          ((1 - b * r ^ m) ^ N * (1 - 2 * b * r ^ m)) := by
  have hr0 : 0 < r := (bohrRadiusThree_pos hm hN).trans hr_gt
  let q : ℝ := r ^ m
  have hq0 : 0 < q := pow_pos hr0 m
  have hq1 : q < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hpoly : 0 < bohrPolyThree m N r := bohrPolyThree_pos_of_lt hm hN hr_gt h2q
  rw [bohrPolyThree_apply] at hpoly
  let D3 : ℝ → ℝ := fun b ↦
    -(1 + q) + (1 + b) * b ^ (N - 1) * r ^ (m * N) / ((1 - b * q) ^ (N - 1) * (1 - 2 * b * q))
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have h12q : 1 - 2 * q ≠ 0 := (sub_pos.mpr h2q).ne'
  have hD3_cont : ContinuousAt D3 1 := by
    have hd : (1 - 1 * q) ^ (N - 1) * (1 - 2 * 1 * q) ≠ 0 := by
      simp only [one_mul, mul_one]
      exact mul_ne_zero (pow_ne_zero (N - 1) h1q) h12q
    refine ContinuousAt.add continuousAt_const ?_
    exact (((continuousAt_const.add continuousAt_id).mul (continuousAt_id.pow (N - 1))).mul
      continuousAt_const).div
      (((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow (N - 1)).mul
        (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul
          continuousAt_const))) hd
  have hD3_1 : 0 < D3 1 := by
    have hden_pos : 0 < (1 - q) ^ (N - 1) * (1 - 2 * q) :=
      mul_pos (pow_pos (sub_pos.mpr hq1) (N - 1)) (sub_pos.mpr h2q)
    have hD3_eq : D3 1 = (2 * r ^ (m * N) - (1 - q) ^ (N - 1) * (1 + q) * (1 - 2 * q)) /
        ((1 - q) ^ (N - 1) * (1 - 2 * q)) := by
      rw [eq_div_iff hden_pos.ne']
      dsimp only [D3]
      simp only [one_mul, mul_one, one_pow]
      rw [add_mul, div_mul_cancel₀ _ hden_pos.ne']
      ring
    rw [hD3_eq]
    exact div_pos hpoly hden_pos
  have hev : ∀ᶠ b in 𝓝 (1 : ℝ), 0 < D3 b := hD3_cont.tendsto.eventually (lt_mem_nhds hD3_1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  let b : ℝ := 1 - min ((1 - q) / 2) (δ / 2)
  have hmin_pos : 0 < min ((1 - q) / 2) (δ / 2) := lt_min (half_pos (sub_pos.mpr hq1))
    (half_pos hδ_pos)
  have hmin_le1 : min ((1 - q) / 2) (δ / 2) ≤ (1 - q) / 2 := min_le_left _ _
  have hmin_le2 : min ((1 - q) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
  have hqb : q < b := by linarith
  have hb0 : 0 < b := hq0.trans hqb
  have hb1 : b < 1 := by linarith
  have h2b : 2 * b * r ^ m < 1 := by nlinarith
  have hb_mem : b ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  have hD3_b : 0 < D3 b := hδ hb_mem
  have h1bq_pos : 0 < 1 - b * q := by nlinarith
  have h12bq_ne : 1 - 2 * b * q ≠ 0 := (sub_pos.mpr h2b).ne'
  have hfac_pos : 0 < (1 - b) / (1 - b * q) := div_pos (sub_pos.mpr hb1) h1bq_pos
  have hid : (b - q) / (1 - b * q) +
      (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) / ((1 - b * q) ^ N * (1 - 2 * b * q)) - 1 =
      ((1 - b) / (1 - b * q)) * D3 b := by
    dsimp only [D3]
    have h1bqN : (1 - b * q) ^ N = (1 - b * q) ^ (N - 1) * (1 - b * q) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
    rw [h1bqN]
    field_simp [h1bq_pos.ne', h12bq_ne, pow_ne_zero (N - 1) h1bq_pos.ne']
    ring
  refine ⟨b, hb0, hb1, h2b, ?_⟩
  rw [abs_of_pos (sub_pos.mpr hqb), ← sub_pos, hid]
  exact mul_pos hfac_pos hD3_b

/-- Sharpness of `bohrRadiusThree`: on any nontrivial complex normed space `E`,
for any `1 ≤ m`, `1 ≤ N`, and `bohrRadiusThree m N < r < 1`, there exist a holomorphic unit-ball
self-map `F`, a Banach Schwarz map `μ_m` vanishing to order `m` at `0`, and `z` with `‖z‖ = r` such
that `1 < Papers.arxiv_2607_25269.derivBohrSumOne F μ_m N z`. -/
theorem exists_derivBohrSumOne_gt_one_of_gt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {r : ℝ}
    (hr_gt : bohrRadiusThree m N < r) (hr1 : r < 1) :
    ∃ (F : E → ℂ) (μ_m : E → E) (z : E),
      DifferentiableOn ℂ F (Metric.ball (0 : E) 1) ∧
      Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.ball (0 : ℂ) 1) ∧
      IsBanachSchwarzMap μ_m ∧ HasZeroOrderAt μ_m m ∧
      ‖z‖ = r ∧ 1 < derivBohrSumOne F μ_m N z := by
  by_cases h4 : bohrRadiusFour m N < r
  · obtain ⟨F, μ_m, z, hF_diff, hF_maps, hμ_m, hord_m, hz_norm, hgt⟩ :=
      exists_derivBohrSumTwo_gt_one_of_gt (E := E) hm hN h4 hr1
    have hz_ball : z ∈ Metric.ball (0 : E) 1 := mem_ball_zero_iff.mpr (hz_norm.symm ▸ hr1)
    have hF_le : ‖F (μ_m z)‖ ≤ 1 :=
      (mem_ball_zero_iff.mp (hF_maps (hμ_m.mapsTo hz_ball))).le
    exact ⟨F, μ_m, z, hF_diff, hF_maps, hμ_m, hord_m, hz_norm,
      hgt.trans_le (derivBohrSumTwo_le_derivBohrSumOne hF_le)⟩
  · push Not at h4
    have hpow_le : r ^ m ≤ (bohrRadiusFour m N) ^ m :=
      pow_le_pow_left₀ ((bohrRadiusThree_pos hm hN).trans hr_gt).le h4 m
    have h2q : 2 * r ^ m < 1 := by linarith [bohrRadiusFour_pow_lt_half hm hN]
    have hr0 : 0 < r := (bohrRadiusThree_pos hm hN).trans hr_gt
    obtain ⟨z₀, ℓ, hz₀, hℓ, hℓz⟩ := exists_unit_dual (E := E)
    obtain ⟨b, hb0, hb1, h2b, hval⟩ :=
      exists_b_derivBohrSumOne_gt_one_of_half_lt_r hm hN hr_gt hr1 h2q
    let F : E → ℂ := extremalMapTwo b ℓ
    let μ_m : E → E := extremalSchwarzMap ℓ m
    let z : E := (r : ℂ) • z₀
    refine ⟨F, μ_m, z, differentiableOn_extremalMapTwo hb0.le hb1 hℓ.le,
      mapsTo_ball_extremalMapTwo hb0.le hb1 hℓ.le,
      isBanachSchwarzMap_extremalSchwarzMap hm hℓ.le,
      hasZeroOrderAt_extremalSchwarzMap hm hℓ, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hz₀, mul_one]
    · rw [derivBohrSumOne_extremalMapTwo hb0 hb1 hr0.le hr1 h2b hm hN hz₀ hℓz hℓ.le]
      exact hval

end Sharpness

/-! ### 4. Counterexample to the linear-modulus form at `bohrRadiusFour 1 2` -/

section Counterexample

/-- Explicit counterexample showing that the linear-modulus higher-order derivative Bohr sum
`Papers.arxiv_2607_25269.derivBohrSumOne` can exceed `1` at
`r = 38 / 100 < Papers.arxiv_2607_25269.bohrRadiusFour 1 2` (`E = ℂ`, `m = 1`, `N = 2`). -/
theorem exists_literal_thm4_counterexample :
    ∃ (F : ℂ → ℂ) (μ : ℂ → ℂ) (z : ℂ),
      DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      IsBanachSchwarzMap μ ∧ HasZeroOrderAt μ 1 ∧
      ‖z‖ ≤ bohrRadiusFour 1 2 ∧ 1 < derivBohrSumOne F μ 2 z := by
  let ℓ : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
  let F : ℂ → ℂ := extremalMapTwo (99 / 100) ℓ
  let z : ℂ := ((38 / 100 : ℝ) : ℂ) • (1 : ℂ)
  have hℓ : ‖ℓ‖ ≤ 1 := by simp [ℓ]
  have hμ_eq : extremalSchwarzMap ℓ 1 = id := by ext w; simp
  have hsum := derivBohrSumOne_extremalMapTwo (E := ℂ) (b := 99 / 100) (r := 38 / 100)
    (ℓ := ℓ) (z₀ := (1 : ℂ)) (m := 1) (N := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by omega) norm_one (by simp [ℓ]) hℓ
  rw [hμ_eq] at hsum
  refine ⟨F, id, z, differentiableOn_extremalMapTwo (by norm_num) (by norm_num) hℓ,
    mapsTo_ball_extremalMapTwo (by norm_num) (by norm_num) hℓ,
    isBanachSchwarzMap_id, hasZeroOrderAt_id_one, ?_, ?_⟩
  · have hz_norm : ‖z‖ = 38 / 100 := by simp [z]
    exact hz_norm.le.trans lt_bohrRadiusFour_one_two.le
  · rw [show derivBohrSumOne F id 2 z = _ from hsum]
    norm_num

end Counterexample

/-! ### 5. One-dimensional specializations on `ℂ` -/

section ComplexSpecializations

private lemma norm_iteratedFDeriv_complex_diag (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℂ n f z (fun _ ↦ z)‖ = ‖iteratedDeriv n f z‖ * ‖z‖ ^ n := by
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
    smul_eq_mul, norm_mul, norm_pow, mul_comm]

/-- One-dimensional specialization (`E = ℂ`, `m = 1`, `μ = id`) of
`Papers.arxiv_2607_25269.derivBohrSumOne_le_one`: for any holomorphic `f : ℂ → ℂ` mapping
`Metric.ball 0 1` into `Metric.closedBall 0 1` and `1 ≤ N`,
`‖f z‖ + ∑' k, ((k + N)! : ℝ)⁻¹ * ‖iteratedDeriv (k + N) f z‖ * ‖z‖ ^ (k + N) ≤ 1` whenever
`‖z‖ ≤ Papers.arxiv_2607_25269.bohrRadiusThree 1 N`. -/
theorem derivBohrSumOne_id_le_one_complex {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ ≤ bohrRadiusThree 1 N) :
    ‖f z‖ + ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ * ‖iteratedDeriv (k + N) f z‖ *
        ‖z‖ ^ (k + N) ≤ 1 := by
  have hle := derivBohrSumOne_le_one hf_diff hf_maps isBanachSchwarzMap_id le_rfl hN
    hasZeroOrderAt_id_one hz
  rw [derivBohrSumOne_apply] at hle
  simpa only [id_eq, norm_iteratedFDeriv_complex_diag, mul_assoc] using hle

/-- One-dimensional specialization (`E = ℂ`, `m = 1`, `μ = id`) of
`Papers.arxiv_2607_25269.derivBohrSumTwo_le_one`: for any holomorphic `f : ℂ → ℂ` mapping
`Metric.ball 0 1` into `Metric.closedBall 0 1` and `1 ≤ N`,
`‖f z‖ ^ 2 + ∑' k, ((k + N)! : ℝ)⁻¹ * ‖iteratedDeriv (k + N) f z‖ * ‖z‖ ^ (k + N) ≤ 1` whenever
`‖z‖ ≤ Papers.arxiv_2607_25269.bohrRadiusFour 1 N`. -/
theorem derivBohrSumTwo_id_le_one_complex {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ ≤ bohrRadiusFour 1 N) :
    ‖f z‖ ^ 2 + ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ * ‖iteratedDeriv (k + N) f z‖ *
        ‖z‖ ^ (k + N) ≤ 1 := by
  have hle := derivBohrSumTwo_le_one hf_diff hf_maps isBanachSchwarzMap_id le_rfl hN
    hasZeroOrderAt_id_one hz
  rw [derivBohrSumTwo_apply] at hle
  simpa only [id_eq, norm_iteratedFDeriv_complex_diag, mul_assoc] using hle

end ComplexSpecializations

end Papers.arxiv_2607_25269
