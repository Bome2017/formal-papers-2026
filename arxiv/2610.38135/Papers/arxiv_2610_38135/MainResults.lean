module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Giannitsi and José Madrid,
   "Exponential decay of threshold correlations for symmetric periodic functions",
   arXiv:2610.38135 (v1), https://arxiv.org/abs/2610.38135. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_38135.IntegerUpper
public import Papers.arxiv_2610_38135.LowerBound
public import Papers.arxiv_2610_38135.Submultiplicative

/-!
# Main Threshold Decay Theorems, Cosine Specialization, and Asymptotic Loss

This module assembles the main results and limitations analysis from Sections 1.1, 5, and 6 of
Christina Giannitsi and José Madrid, *"Exponential decay of threshold correlations for symmetric
periodic functions"* (`arXiv:2610.38135v1`):

1. **Exponential decay rate bounds and exact integer-reciprocal value** (Section 5 and
   `\label{thm:main}`):
   * `Papers.arxiv_2610_38135.thresholdRadius_le_thresholdDecayRate` (`ρ_α ≤ lim F_α(n)^{1 / n}`)
   * `Papers.arxiv_2610_38135.thresholdDecayRate_eq_thresholdRadius_of_inv_eq_natCast`,
     `Papers.arxiv_2610_38135.thresholdDecayRate_eq_thresholdRadius_of_inv_mem_natCast`, and
     `Papers.arxiv_2610_38135.thresholdDecayRate_eq_thresholdRadius_of_eq_apply_one_div`
     (`lim F_α(n)^{1 / n} = ρ_α` when `ρ_α⁻¹ ∈ ℕ`)
   * `Papers.arxiv_2610_38135.thresholdDecayRate_le_inv_floor_of_inv_not_natCast`,
     `Papers.arxiv_2610_38135.thresholdDecayRate_le_inv_intFloor_of_inv_not_natCast`, and
     `Papers.arxiv_2610_38135.thresholdDecayRate_le_one_div_intFloor_of_inv_not_natCast`
     (`lim F_α(n)^{1 / n} ≤ ⌊ρ_α⁻¹⌋⁻¹` when `ρ_α⁻¹ ∉ ℕ`)
2. **Assembled main theorem** (`\label{thm:main}`):
   `Papers.arxiv_2610_38135.main_theorem`, `Papers.arxiv_2610_38135.main_theorem_integer_part`, and
   `Papers.arxiv_2610_38135.main_theorem_noninteger_part`.
3. **Cosine specialization** (Section 1.1):
   `Papers.arxiv_2610_38135.exists_thresholdRadius_inv_eq_natCast_cosineWave_iff`,
   `Papers.arxiv_2610_38135.thresholdDecayRate_cosineWave_cos_div`,
   `Papers.arxiv_2610_38135.tendsto_minThresholdProb_cosineWave_cos_div_rpow`,
   `Papers.arxiv_2610_38135.thresholdDecayRate_cosineWave_zero`,
   `Papers.arxiv_2610_38135.tendsto_minThresholdProb_cosineWave_zero_rpow`, and
   `Papers.arxiv_2610_38135.minThresholdProb_cosineWave_zero_eq_four_rpow`
   (`F_0(n) = 4^{-n + o(n)}`).
4. **Polynomial loss along the maximal sequence and cyclic-cover limit** (Section 6,
   `\label{sec:limitations}` and `\label{prop:loss}`):
   `Papers.arxiv_2610_38135.thresholdProb_intMaxSeq_asymp` and
   `Papers.arxiv_2610_38135.isTheta_thresholdProb_intMaxSeq` (`P_α(B_j) ≃ |B_j|^p ρ_α^{|B_j|}`),
   together with `Papers.arxiv_2610_38135.thresholdRadius_ratio_lt_one`,
   `Papers.arxiv_2610_38135.tendsto_cyclicModulus_mul_thresholdRadius_pow`,
   `Papers.arxiv_2610_38135.not_tendsto_mul_thresholdRadius_pow_one_of_strict_cover`, and
   `Papers.arxiv_2610_38135.not_tendsto_cyclicModulus_mul_thresholdRadius_pow_one`
   (`q_d ρ_α^d → (1 - 2 ρ_α) / (1 - ρ_α) < 1`).

## Main declarations

* `Papers.arxiv_2610_38135.thresholdRadius_le_thresholdDecayRate`
* `Papers.arxiv_2610_38135.thresholdDecayRate_eq_thresholdRadius_of_inv_eq_natCast`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_eq_thresholdRadius_of_inv_mem_natCast`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_eq_thresholdRadius_of_eq_apply_one_div`,
  `Papers.arxiv_2610_38135.tendsto_minThresholdProb_rpow_of_inv_eq_natCast`,
  `Papers.arxiv_2610_38135.tendsto_minThresholdProb_rpow_of_inv_mem_natCast`,
  `Papers.arxiv_2610_38135.tendsto_minThresholdProb_rpow_of_eq_apply_one_div`
* `Papers.arxiv_2610_38135.thresholdDecayRate_le_inv_floor_of_inv_not_natCast`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_le_inv_intFloor_of_inv_not_natCast`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_le_one_div_intFloor_of_inv_not_natCast`
* `Papers.arxiv_2610_38135.main_theorem_integer_part`,
  `Papers.arxiv_2610_38135.main_theorem_noninteger_part`,
  `Papers.arxiv_2610_38135.main_theorem`
* `Papers.arxiv_2610_38135.exists_thresholdRadius_inv_eq_natCast_cosineWave_iff`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_cosineWave_cos_div`,
  `Papers.arxiv_2610_38135.tendsto_minThresholdProb_cosineWave_cos_div_rpow`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_cosineWave_zero`,
  `Papers.arxiv_2610_38135.tendsto_minThresholdProb_cosineWave_zero_rpow`,
  `Papers.arxiv_2610_38135.minThresholdProb_cosineWave_zero_eq_four_rpow`
* `Papers.arxiv_2610_38135.thresholdProb_intMaxSeq_asymp`,
  `Papers.arxiv_2610_38135.isTheta_thresholdProb_intMaxSeq`
* `Papers.arxiv_2610_38135.thresholdRadius_ratio_lt_one`,
  `Papers.arxiv_2610_38135.tendsto_cyclicModulus_mul_thresholdRadius_pow`,
  `Papers.arxiv_2610_38135.not_tendsto_mul_thresholdRadius_pow_one_of_strict_cover`,
  `Papers.arxiv_2610_38135.not_tendsto_cyclicModulus_mul_thresholdRadius_pow_one`

## Source correspondence

* Section 1.1 (`\label{thm:main}`, `\label{eq:main-lower}`, `\label{pt:main-integer}`,
  `\label{pt:main-noninteger}`) and Section 5 (completion of `\label{thm:main}`):
  `Papers.arxiv_2610_38135.thresholdRadius_le_thresholdDecayRate`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_eq_thresholdRadius_of_inv_eq_natCast`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_eq_thresholdRadius_of_inv_mem_natCast`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_eq_thresholdRadius_of_eq_apply_one_div`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_le_inv_floor_of_inv_not_natCast`,
  `Papers.arxiv_2610_38135.main_theorem_integer_part`,
  `Papers.arxiv_2610_38135.main_theorem_noninteger_part`,
  `Papers.arxiv_2610_38135.main_theorem`.
* Section 1.1 (cosine specialization `α = cos(2 π / m)` and `α = 0`, `F_0(n) = 4^{-n + o(n)}`):
  `Papers.arxiv_2610_38135.exists_thresholdRadius_inv_eq_natCast_cosineWave_iff`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_cosineWave_cos_div`,
  `Papers.arxiv_2610_38135.tendsto_minThresholdProb_cosineWave_cos_div_rpow`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_cosineWave_zero`,
  `Papers.arxiv_2610_38135.tendsto_minThresholdProb_cosineWave_zero_rpow`,
  `Papers.arxiv_2610_38135.minThresholdProb_cosineWave_zero_eq_four_rpow`.
* Section 6 (`\label{sec:limitations}`), `\label{prop:loss}`:
  `Papers.arxiv_2610_38135.thresholdProb_intMaxSeq_asymp`,
  `Papers.arxiv_2610_38135.isTheta_thresholdProb_intMaxSeq`.
* Section 6 (`\label{sec:limitations}`), cyclic-cover ratio limit
  `q_d ρ_α^d → (1 - 2 ρ_α) / (1 - ρ_α) < 1`:
  `Papers.arxiv_2610_38135.thresholdRadius_ratio_lt_one`,
  `Papers.arxiv_2610_38135.tendsto_cyclicModulus_mul_thresholdRadius_pow`,
  `Papers.arxiv_2610_38135.not_tendsto_mul_thresholdRadius_pow_one_of_strict_cover`,
  `Papers.arxiv_2610_38135.not_tendsto_cyclicModulus_mul_thresholdRadius_pow_one`.
-/

public noncomputable section

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2610_38135

/-! ### Private root-limit and asymptotic helpers -/

private lemma tendsto_const_rpow_one_div_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun n : ℕ ↦ c ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 (c ^ (0 : ℝ))) :=
    (tendsto_const_nhds (x := c)).rpow hdiv (Or.inl hc.ne')
  simpa only [Real.rpow_zero] using hrpow

private lemma tendsto_natCast_rpow_one_div :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
  tendsto_rpow_div.comp tendsto_natCast_atTop_atTop

private lemma thresholdDecayRate_le_of_bound {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α C p b : ℝ}
    (hα₀ : 0 ≤ α) (hC : 0 < C) (hb : 0 < b)
    (hbound : ∀ n : ℕ, 1 ≤ n → minThresholdProb f α n ≤ C * (n : ℝ) ^ p * b ^ n) :
    thresholdDecayRate f α ≤ b := by
  have hle : ∀ᶠ n : ℕ in atTop,
      minThresholdProb f α n ^ (1 / (n : ℝ)) ≤
        C ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (1 / (n : ℝ))) ^ p * b := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hinv_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
    have hrpow_le := Real.rpow_le_rpow (minThresholdProb_nonneg f α n) (hbound n hn) hinv_nonneg
    have hnp_nonneg : 0 ≤ (n : ℝ) ^ p := Real.rpow_nonneg hn_pos.le p
    have hmul1 : (C * (n : ℝ) ^ p * b ^ n) ^ (1 / (n : ℝ)) =
        (C * (n : ℝ) ^ p) ^ (1 / (n : ℝ)) * (b ^ n) ^ (1 / (n : ℝ)) :=
      Real.mul_rpow (mul_nonneg hC.le hnp_nonneg) (pow_nonneg hb.le n)
    have hmul2 : (C * (n : ℝ) ^ p) ^ (1 / (n : ℝ)) =
        C ^ (1 / (n : ℝ)) * ((n : ℝ) ^ p) ^ (1 / (n : ℝ)) :=
      Real.mul_rpow hC.le hnp_nonneg
    have hnp_eq : ((n : ℝ) ^ p) ^ (1 / (n : ℝ)) = ((n : ℝ) ^ (1 / (n : ℝ))) ^ p := by
      rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le, mul_comm]
    have hbn_eq : (b ^ n) ^ (1 / (n : ℝ)) = b := by
      rw [← Real.rpow_natCast b n, ← Real.rpow_mul hb.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rwa [hmul1, hmul2, hnp_eq, hbn_eq] at hrpow_le
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ C ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (1 / (n : ℝ))) ^ p * b)
      atTop (𝓝 b) := by
    have hC_lim := tendsto_const_rpow_one_div_nat hC
    have hn_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (n : ℝ))) ^ p) atTop (𝓝 (1 ^ p)) :=
      tendsto_natCast_rpow_one_div.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hn_lim
    simpa only [mul_one, one_mul] using (hC_lim.mul hn_lim).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto (tendsto_minThresholdProb_rpow hf hα₀) hlim_rhs hle

/-! ### Exponential decay rate bounds and exact integer-reciprocal value -/

/-- Universal lower bound `ρ_α ≤ thresholdDecayRate f α` on the exponential threshold decay rate
for every antipodal wave `f ∈ 𝒲` and `0 ≤ α < 1`. -/
theorem thresholdRadius_le_thresholdDecayRate {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    thresholdRadius f α ≤ thresholdDecayRate f α := by
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hle : ∀ᶠ n : ℕ in atTop,
      (4 : ℝ) ^ (1 / (n : ℝ)) * thresholdRadius f α ≤
        minThresholdProb f α n ^ (1 / (n : ℝ)) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hinv_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
    have hlow := four_mul_thresholdRadius_pow_le_minThresholdProb hf hα₀ hα₁ hn
    have hrpow_le := Real.rpow_le_rpow (by positivity) hlow hinv_nonneg
    have hmul : (4 * thresholdRadius f α ^ n) ^ (1 / (n : ℝ)) =
        (4 : ℝ) ^ (1 / (n : ℝ)) * (thresholdRadius f α ^ n) ^ (1 / (n : ℝ)) :=
      Real.mul_rpow (by norm_num) (pow_nonneg hρ_pos.le n)
    have hρn : (thresholdRadius f α ^ n) ^ (1 / (n : ℝ)) = thresholdRadius f α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rwa [hmul, hρn] at hrpow_le
  have hlim_lhs : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (1 / (n : ℝ)) * thresholdRadius f α)
      atTop (𝓝 (thresholdRadius f α)) := by
    simpa only [one_mul] using
      (tendsto_const_rpow_one_div_nat (by norm_num : (0 : ℝ) < 4)).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlim_lhs (tendsto_minThresholdProb_rpow hf hα₀) hle

/-- In the reciprocal-integer regime `(ρ_α)⁻¹ = m` (`m : ℕ`), the exponential decay rate
`thresholdDecayRate f α` equals `thresholdRadius f α`. -/
theorem thresholdDecayRate_eq_thresholdRadius_of_inv_eq_natCast {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {m : ℕ} (hm : (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    thresholdDecayRate f α = thresholdRadius f α := by
  refine le_antisymm ?_ (thresholdRadius_le_thresholdDecayRate hf hα₀ hα₁)
  obtain ⟨C, hC, hbound⟩ := exists_minThresholdProb_le_of_inv_eq_natCast hf hα₀ hα₁ hm
  exact thresholdDecayRate_le_of_bound hf hα₀ hC (thresholdRadius_pos hf hα₀ hα₁) hbound

/-- In the reciprocal-integer regime `∃ m ≥ 1, (ρ_α)⁻¹ = m`, `thresholdDecayRate f α = ρ_α`. -/
theorem thresholdDecayRate_eq_thresholdRadius_of_inv_mem_natCast {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    thresholdDecayRate f α = thresholdRadius f α := by
  obtain ⟨m, -, hm⟩ := hρ
  exact thresholdDecayRate_eq_thresholdRadius_of_inv_eq_natCast hf hα₀ hα₁ hm

/-- When `α = f (1 / m)` for an integer `m ≥ 4`, `thresholdDecayRate f α = thresholdRadius f α`. -/
theorem thresholdDecayRate_eq_thresholdRadius_of_eq_apply_one_div {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {m : ℕ} (hm : 4 ≤ m)
    (hα : α = f (1 / (m : ℝ))) :
    thresholdDecayRate f α = thresholdRadius f α :=
  thresholdDecayRate_eq_thresholdRadius_of_inv_eq_natCast hf hα₀ hα₁
    ((thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mpr ⟨hm, hα⟩)

/-- Convergence `F_α(n)^{1 / n} → ρ_α` when `(ρ_α)⁻¹ = m` (`m : ℕ`). -/
theorem tendsto_minThresholdProb_rpow_of_inv_eq_natCast {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {m : ℕ} (hm : (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) atTop
      (𝓝 (thresholdRadius f α)) := by
  rw [← thresholdDecayRate_eq_thresholdRadius_of_inv_eq_natCast hf hα₀ hα₁ hm]
  exact tendsto_minThresholdProb_rpow hf hα₀

/-- Convergence `F_α(n)^{1 / n} → ρ_α` when `∃ m ≥ 1, (ρ_α)⁻¹ = m`. -/
theorem tendsto_minThresholdProb_rpow_of_inv_mem_natCast {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) atTop
      (𝓝 (thresholdRadius f α)) := by
  obtain ⟨m, -, hm⟩ := hρ
  exact tendsto_minThresholdProb_rpow_of_inv_eq_natCast hf hα₀ hα₁ hm

/-- Convergence `F_α(n)^{1 / n} → ρ_α` when `α = f (1 / m)` for an integer `m ≥ 4`. -/
theorem tendsto_minThresholdProb_rpow_of_eq_apply_one_div {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {m : ℕ} (hm : 4 ≤ m) (hα : α = f (1 / (m : ℝ))) :
    Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) atTop
      (𝓝 (thresholdRadius f α)) :=
  tendsto_minThresholdProb_rpow_of_inv_eq_natCast hf hα₀ hα₁
    ((thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mpr ⟨hm, hα⟩)

/-- Upper bound `thresholdDecayRate f α ≤ (⌊ρ_α⁻¹⌋₊ : ℝ)⁻¹` in the non-integer reciprocal
regime. -/
theorem thresholdDecayRate_le_inv_floor_of_inv_not_natCast {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    thresholdDecayRate f α ≤ ((⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ))⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_minThresholdProb_le_of_inv_not_natCast hf hα₀ hα₁ hρ
  have hℓ4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  have hinv_pos : 0 < ((⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ))⁻¹ := by
    have : (0 : ℝ) < (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < _)
    exact inv_pos.mpr this
  refine thresholdDecayRate_le_of_bound hf hα₀ hC hinv_pos (p := 0) fun n hn ↦ ?_
  simpa only [Real.rpow_zero, mul_one] using hbound n hn

/-- Unqualified `ℕ` variant of `thresholdDecayRate_le_inv_floor_of_inv_not_natCast`. -/
theorem thresholdDecayRate_le_inv_floor_of_inv_not_natCast' {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    thresholdDecayRate f α ≤ ((⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ))⁻¹ :=
  thresholdDecayRate_le_inv_floor_of_inv_not_natCast hf hα₀ hα₁
    ((not_exists_one_le_thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mpr hρ)

/-- `Int.floor` inverse formulation `thresholdDecayRate f α ≤ (⌊ρ_α⁻¹⌋ : ℝ)⁻¹` in the
non-integer reciprocal regime. -/
theorem thresholdDecayRate_le_inv_intFloor_of_inv_not_natCast {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    thresholdDecayRate f α ≤ ((⌊(thresholdRadius f α)⁻¹⌋ : ℝ))⁻¹ := by
  rw [cast_int_floor_thresholdRadius_inv_eq hf hα₀ hα₁]
  exact thresholdDecayRate_le_inv_floor_of_inv_not_natCast hf hα₀ hα₁ hρ

/-- `Int.floor` reciprocal formulation `thresholdDecayRate f α ≤ 1 / (⌊ρ_α⁻¹⌋ : ℝ)` in the
non-integer reciprocal regime. -/
theorem thresholdDecayRate_le_one_div_intFloor_of_inv_not_natCast {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    thresholdDecayRate f α ≤ 1 / (⌊(thresholdRadius f α)⁻¹⌋ : ℝ) := by
  rw [one_div]
  exact thresholdDecayRate_le_inv_intFloor_of_inv_not_natCast hf hα₀ hα₁ hρ

/-! ### Assembled main threshold decay theorem -/

/-- Integer-reciprocal part of the main threshold decay theorem, including the equivalence between
`(ρ_α)⁻¹ ∈ ℕ` (`1 ≤ m`) and `∃ m ≥ 4, α = f (1 / m)`, the polynomial-times-exponential upper
bound, and convergence `F_α(n)^{1 / n} → ρ_α`. -/
theorem main_theorem_integer_part {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ((∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) ↔
      ∃ m : ℕ, 4 ≤ m ∧ α = f (1 / (m : ℝ))) ∧
    ((∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) →
      (∃ C > 0, ∀ n : ℕ, 1 ≤ n →
        minThresholdProb f α n ≤
          C * (n : ℝ) ^ Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) *
            thresholdRadius f α ^ n) ∧
      Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) atTop
        (𝓝 (thresholdRadius f α))) :=
  ⟨exists_one_le_thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁, fun hρ ↦
    ⟨exists_minThresholdProb_le_of_inv_mem_natCast hf hα₀ hα₁ hρ,
      tendsto_minThresholdProb_rpow_of_inv_mem_natCast hf hα₀ hα₁ hρ⟩⟩

/-- Non-integer reciprocal part of the main threshold decay theorem: when `(ρ_α)⁻¹ ∉ ℕ`, there
exists `C > 0` with `F_α(n) ≤ C * (⌊ρ_α⁻¹⌋ : ℝ)⁻¹ ^ n` for all `n ≥ 1`, and `F_α(n)^{1 / n}`
converges to a limit `L ∈ [ρ_α, 1 / ⌊ρ_α⁻¹⌋]`. -/
theorem main_theorem_noninteger_part {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    (∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb f α n ≤ C * ((⌊(thresholdRadius f α)⁻¹⌋ : ℝ)⁻¹) ^ n) ∧
    (∃ L : ℝ, Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      thresholdRadius f α ≤ L ∧ L ≤ 1 / (⌊(thresholdRadius f α)⁻¹⌋ : ℝ)) := by
  refine ⟨?_, ⟨thresholdDecayRate f α, tendsto_minThresholdProb_rpow hf hα₀,
    thresholdRadius_le_thresholdDecayRate hf hα₀ hα₁,
    thresholdDecayRate_le_one_div_intFloor_of_inv_not_natCast hf hα₀ hα₁ hρ⟩⟩
  obtain ⟨C, hC, hbound⟩ := exists_minThresholdProb_le_of_inv_not_natCast hf hα₀ hα₁ hρ
  refine ⟨C, hC, fun n hn ↦ (hbound n hn).trans_eq ?_⟩
  rw [cast_int_floor_thresholdRadius_inv_eq hf hα₀ hα₁]

/-- Complete threshold correlation decay theorem for every antipodal wave `f ∈ 𝒲` and
threshold `0 ≤ α < 1`:
1. universal lower bound `F_α(n) ≥ 4 ρ_α^n` for every `n ≥ 1`;
2. existence of the exponential decay rate `lim_{n → ∞} F_α(n)^{1 / n}`;
3. in the integer-reciprocal regime `ρ_α⁻¹ ∈ ℕ`, `F_α(n) ≤ C n^{log_2((1 - ρ_α)/(1 - 2 ρ_α))} ρ_α^n`
   and `lim_{n → ∞} F_α(n)^{1 / n} = ρ_α`;
4. in the non-integer reciprocal regime `ρ_α⁻¹ ∉ ℕ`, `F_α(n) ≤ C ⌊ρ_α⁻¹⌋⁻ⁿ` and
   `ρ_α ≤ lim_{n → ∞} F_α(n)^{1 / n} ≤ 1 / ⌊ρ_α⁻¹⌋`. -/
theorem main_theorem {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (∀ n : ℕ, 1 ≤ n → 4 * thresholdRadius f α ^ n ≤ minThresholdProb f α n) ∧
    (∃ L : ℝ, Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) atTop (𝓝 L)) ∧
    ((∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) →
      (∃ C > 0, ∀ n : ℕ, 1 ≤ n →
        minThresholdProb f α n ≤
          C * (n : ℝ) ^ Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) *
            thresholdRadius f α ^ n) ∧
      Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) atTop
        (𝓝 (thresholdRadius f α))) ∧
    ((¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) →
      (∃ C > 0, ∀ n : ℕ, 1 ≤ n →
        minThresholdProb f α n ≤ C * ((⌊(thresholdRadius f α)⁻¹⌋ : ℝ)⁻¹) ^ n) ∧
      (∃ L : ℝ, Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
        thresholdRadius f α ≤ L ∧ L ≤ 1 / (⌊(thresholdRadius f α)⁻¹⌋ : ℝ))) :=
  ⟨fun _ hn ↦ four_mul_thresholdRadius_pow_le_minThresholdProb hf hα₀ hα₁ hn,
    exists_tendsto_minThresholdProb_rpow hf hα₀,
    (main_theorem_integer_part hf hα₀ hα₁).2,
    fun hρ ↦ main_theorem_noninteger_part hf hα₀ hα₁ hρ⟩

/-! ### Cosine specialization -/

private lemma cos_two_pi_div_mem_Ico {m : ℕ} (hm : 4 ≤ m) :
    Real.cos (2 * Real.pi / (m : ℝ)) ∈ Ico (0 : ℝ) 1 := by
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg_pos : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  have harg_le_half : 2 * Real.pi / (m : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    nlinarith
  have hcos_nonneg : 0 ≤ Real.cos (2 * Real.pi / (m : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, harg_le_half⟩
  have hcos_lt_one : Real.cos (2 * Real.pi / (m : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨harg_pos.le, by linarith⟩ harg_pos
  exact ⟨hcos_nonneg, hcos_lt_one⟩

/-- For the cosine wave `t ↦ cos(2 π t)` and `0 ≤ α < 1`, `(ρ_α)⁻¹ ∈ ℕ` if and only if
`α = cos(2 π / m)` for some integer `m ≥ 4`. -/
theorem exists_thresholdRadius_inv_eq_natCast_cosineWave_iff {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius cosineWave α)⁻¹ = (m : ℝ)) ↔
      ∃ m : ℕ, 4 ≤ m ∧ α = Real.cos (2 * Real.pi / (m : ℝ)) := by
  rw [exists_one_le_thresholdRadius_inv_eq_natCast_iff isAntipodalWave_cosineWave hα₀ hα₁]
  simp only [cosineWave_def, mul_one_div]

/-- For every integer `m ≥ 4`, the cosine threshold `α = cos(2 π / m)` has exact exponential decay
rate `1 / m`. -/
theorem thresholdDecayRate_cosineWave_cos_div {m : ℕ} (hm : 4 ≤ m) :
    thresholdDecayRate cosineWave (Real.cos (2 * Real.pi / (m : ℝ))) = 1 / (m : ℝ) := by
  have hmem := cos_two_pi_div_mem_Ico hm
  have hcos : Real.cos (2 * Real.pi / (m : ℝ)) = cosineWave (1 / (m : ℝ)) := by
    rw [cosineWave_def, mul_one_div]
  rw [thresholdDecayRate_eq_thresholdRadius_of_eq_apply_one_div isAntipodalWave_cosineWave
    hmem.1 hmem.2 hm hcos, thresholdRadius_cosineWave_cos_div hm]

/-- Convergence `F_{cos(2 π / m)}(n)^{1 / n} → 1 / m` for every integer `m ≥ 4` in the cosine
model. -/
theorem tendsto_minThresholdProb_cosineWave_cos_div_rpow {m : ℕ} (hm : 4 ≤ m) :
    Tendsto
      (fun n : ℕ ↦ minThresholdProb cosineWave (Real.cos (2 * Real.pi / (m : ℝ))) n ^ (1 / (n : ℝ)))
      atTop (𝓝 (1 / (m : ℝ))) := by
  have hmem := cos_two_pi_div_mem_Ico hm
  rw [← thresholdDecayRate_cosineWave_cos_div hm]
  exact tendsto_minThresholdProb_rpow isAntipodalWave_cosineWave hmem.1

/-- For the sign-correlation problem `α = 0` in the cosine model, the exponential decay rate
equals `1 / 4`. -/
theorem thresholdDecayRate_cosineWave_zero : thresholdDecayRate cosineWave 0 = 1 / 4 := by
  have h4 : (thresholdRadius cosineWave 0)⁻¹ = ((4 : ℕ) : ℝ) := by
    rw [thresholdRadius_cosineWave_zero]
    norm_num
  rw [thresholdDecayRate_eq_thresholdRadius_of_inv_eq_natCast isAntipodalWave_cosineWave
    le_rfl zero_lt_one h4, thresholdRadius_cosineWave_zero]

/-- Sharp exponential rate `lim_{n → ∞} F_0(n)^{1 / n} = 1 / 4` for common-sign correlations of
integer-frequency cosines. -/
theorem tendsto_minThresholdProb_cosineWave_zero_rpow :
    Tendsto (fun n : ℕ ↦ minThresholdProb cosineWave 0 n ^ (1 / (n : ℝ))) atTop (𝓝 (1 / 4)) := by
  rw [← thresholdDecayRate_cosineWave_zero]
  exact tendsto_minThresholdProb_rpow isAntipodalWave_cosineWave le_rfl

/-- Asymptotic form `F_0(n) = 4^{-n + o(n)}` for common-sign cosine correlations: there exists
`e =o[atTop] (n : ℝ)` such that `F_0(n) = 4 ^ (-n + e n)` for every `n ≥ 1`. -/
theorem minThresholdProb_cosineWave_zero_eq_four_rpow :
    ∃ e : ℕ → ℝ, (e =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n → minThresholdProb cosineWave 0 n = (4 : ℝ) ^ (-(n : ℝ) + e n) := by
  let e : ℕ → ℝ := fun n ↦ Real.logb 4 (minThresholdProb cosineWave 0 n) + (n : ℝ)
  refine ⟨e, ?_, fun n hn ↦ ?_⟩
  · have hratio : Tendsto (fun n : ℕ ↦ e n / (n : ℝ)) atTop (𝓝 0) := by
      have hlog_lim : Tendsto
          (fun n : ℕ ↦ Real.logb 4 (minThresholdProb cosineWave 0 n ^ (1 / (n : ℝ))) + 1)
          atTop (𝓝 (Real.logb 4 (1 / 4 : ℝ) + 1)) := by
        have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 4 x) (1 / 4 : ℝ) := by
          change ContinuousAt (fun x : ℝ ↦ Real.log x / Real.log 4) (1 / 4 : ℝ)
          exact (Real.continuousAt_log (by norm_num)).div_const _
        exact (hcont.tendsto.comp tendsto_minThresholdProb_cosineWave_zero_rpow).add
          tendsto_const_nhds
      have hlog4 : Real.logb 4 (1 / 4 : ℝ) + 1 = 0 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
        ring
      rw [hlog4] at hlog_lim
      refine hlog_lim.congr' ?_
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hF_pos : 0 < minThresholdProb cosineWave 0 n :=
        minThresholdProb_pos isAntipodalWave_cosineWave le_rfl zero_lt_one hn
      dsimp only [e]
      rw [Real.logb_rpow_eq_mul_logb_of_pos hF_pos]
      field_simp [hn_pos.ne']
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop 1, hratio.eventually (Metric.ball_mem_nhds 0 hc)] with
      n hn hball
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [dist_zero_right, Real.norm_eq_abs, abs_div,
      abs_of_pos hn_pos, div_lt_iff₀ hn_pos] at hball
    simpa [Real.norm_eq_abs, abs_of_pos hn_pos] using hball.le
  · have hF_pos : 0 < minThresholdProb cosineWave 0 n :=
      minThresholdProb_pos isAntipodalWave_cosineWave le_rfl zero_lt_one hn
    have heq : -(n : ℝ) + e n = Real.logb 4 (minThresholdProb cosineWave 0 n) := by
      dsimp only [e]
      ring
    rw [heq, Real.rpow_logb (by norm_num) (by norm_num) hF_pos]

/-! ### Section 6: Polynomial loss along the maximal isolating sequence -/

private lemma geom_sum_one_third_le (j : ℕ) :
    ∑ i ∈ Finset.range j, (1 / 3 : ℝ) ^ i ≤ 3 / 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1) j]
  have hnonneg : 0 ≤ (1 / 3 : ℝ) ^ j := by positivity
  have heq : ((1 / 3 : ℝ) ^ j - 1) / (1 / 3 - 1) = (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ j) := by
    ring
  rw [heq]
  linarith

private lemma three_pow_le_natCast_pow_intMaxStep {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (i : ℕ) :
    (3 : ℝ) ^ i ≤ (ℓ : ℝ) ^ intMaxStep f α i := by
  have h1 : 3 ^ (2 ^ i) ≤ (intMaxSeq f α i).sup id :=
    three_pow_two_pow_le_sup_intMaxSeq hf hα₀ hα₁ i
  have h2 : (intMaxSeq f α i).sup id < ℓ ^ intMaxStep f α i := by
    have h := sup_intMaxSeq_lt_pow_intMaxStep hf hα₀ hα₁ i
    rwa [hℓ, Nat.floor_natCast] at h
  have hi_le : i ≤ 2 ^ i := Nat.lt_two_pow_self.le
  have h3_le : 3 ^ i ≤ 3 ^ (2 ^ i) := Nat.pow_le_pow_right (by omega) hi_le
  exact_mod_cast (h3_le.trans (h1.trans h2.le))

private lemma exp_neg_le_prod_intMaxStep {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    Real.exp (-(3 / 2 : ℝ) / ((ℓ : ℝ) - 2)) ≤
      ∏ i ∈ Finset.range j, (1 + ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ / ((ℓ : ℝ) - 2))⁻¹ := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_real : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have hℓ2_pos : 0 < (ℓ : ℝ) - 2 := by linarith
  let a : ℕ → ℝ := fun i ↦ ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ / ((ℓ : ℝ) - 2)
  have ha_nonneg (i : ℕ) : 0 ≤ a i := by positivity
  have hexp_le (i : ℕ) : Real.exp (-a i) ≤ (1 + a i)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith [ha_nonneg i]) (by linarith [Real.add_one_le_exp (a i)])
  have hprod_ge : Real.exp (-∑ i ∈ Finset.range j, a i) ≤
      ∏ i ∈ Finset.range j, (1 + a i)⁻¹ := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos (-a i)).le) fun i _ ↦ hexp_le i
  have hsum_le : ∑ i ∈ Finset.range j, a i ≤ (3 / 2 : ℝ) / ((ℓ : ℝ) - 2) := by
    have hterm (i : ℕ) : a i ≤ (1 / 3 : ℝ) ^ i / ((ℓ : ℝ) - 2) := by
      have hpow := three_pow_le_natCast_pow_intMaxStep hf hα₀ hα₁ hℓ i
      have hinv : ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ ≤ (1 / 3 : ℝ) ^ i := by
        refine (inv_anti₀ (by positivity) hpow).trans_eq ?_
        rw [one_div, inv_pow]
      exact div_le_div_of_nonneg_right hinv hℓ2_pos.le
    calc
      ∑ i ∈ Finset.range j, a i
          ≤ ∑ i ∈ Finset.range j, (1 / 3 : ℝ) ^ i / ((ℓ : ℝ) - 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i ∈ Finset.range j, (1 / 3 : ℝ) ^ i) / ((ℓ : ℝ) - 2) := by
            rw [Finset.sum_div]
      _ ≤ (3 / 2 : ℝ) / ((ℓ : ℝ) - 2) :=
            div_le_div_of_nonneg_right (geom_sum_one_third_le j) hℓ2_pos.le
  have hexp_mono : Real.exp (-(3 / 2 : ℝ) / ((ℓ : ℝ) - 2)) ≤
      Real.exp (-∑ i ∈ Finset.range j, a i) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    exact neg_le_neg hsum_le
  exact hexp_mono.trans hprod_ge

private lemma intMaxStep_lt_logb_sup_add_two {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (i : ℕ) :
    (intMaxStep f α i : ℝ) <
      Real.logb (ℓ : ℝ) (((intMaxSeq f α i).sup id : ℕ) : ℝ) + 2 := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hN3 := three_le_sup_intMaxSeq hf hα₀ hα₁ i
  have hN_gt : (1 : ℝ) < (((intMaxSeq f α i).sup id : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < (intMaxSeq f α i).sup id)
  have hL_pos : 0 < Real.logb (ℓ : ℝ) (((intMaxSeq f α i).sup id : ℕ) : ℝ) :=
    Real.logb_pos hℓ_gt hN_gt
  set d : ℕ := intMaxStep f α i
  have hd1 : 1 ≤ d := one_le_intMaxStep f α i
  rcases Nat.eq_or_lt_of_le hd1 with hd_eq | hd_gt
  · rw [← hd_eq, Nat.cast_one]
    linarith
  · have hpred_le : cyclicModulusNat ℓ (d - 1) ≤ (intMaxSeq f α i).sup id := by
      have h := cyclicModulus_pred_intMaxStep_le hf hα₀ hα₁ i
      rwa [cyclicModulus_eq_cyclicModulusNat hℓ] at h
    have hpow_lt : ℓ ^ (d - 2) < (intMaxSeq f α i).sup id := by
      have hlt := pow_pred_lt_cyclicModulusNat (by omega : 3 ≤ ℓ) (by omega : 1 ≤ d - 1)
      have hsub : d - 1 - 1 = d - 2 := by omega
      rw [hsub] at hlt
      exact hlt.trans_le hpred_le
    have hpow_real : (ℓ : ℝ) ^ (d - 2) < (((intMaxSeq f α i).sup id : ℕ) : ℝ) := by
      exact_mod_cast hpow_lt
    have hlog := Real.logb_lt_logb hℓ_gt (pow_pos hℓ_pos (d - 2)) hpow_real
    rw [Real.logb_pow, Real.logb_self_eq_one hℓ_gt, mul_one] at hlog
    have hcast_sub : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
      have : 2 ≤ d := hd_gt
      exact_mod_cast (by omega : ((d - 2 : ℕ) : ℤ) = d - 2)
    linarith

private lemma logb_sup_intMaxSeq_add_one_le {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (i : ℕ) :
    Real.logb (ℓ : ℝ) (((intMaxSeq f α i).sup id : ℕ) : ℝ) + 1 ≤
      (2 : ℝ) ^ i * (Real.logb (ℓ : ℝ) 3 + 1) := by
  induction i with
  | zero =>
      rw [sup_intMaxSeq_zero, pow_zero, one_mul]
      norm_num
  | succ i ih =>
      have hsucc := logb_sup_intMaxSeq_succ_lt hf hα₀ hα₁ hℓ i
      rw [pow_succ']
      linarith

private lemma sum_two_pow_range_le (j : ℕ) :
    ∑ i ∈ Finset.range j, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
  have hnat : ∑ i ∈ Finset.range j, 2 ^ i < 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Finset.sum_range_succ, pow_succ']
        omega
  exact_mod_cast hnat.le

private lemma card_intMaxSeq_bounds {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {ℓ : ℕ} (hℓ : (thresholdRadius f α)⁻¹ = (ℓ : ℝ)) (j : ℕ) :
    Real.logb (ℓ : ℝ) 3 * (2 : ℝ) ^ j ≤ ((intMaxSeq f α j).card : ℝ) ∧
      ((intMaxSeq f α j).card : ℝ) ≤ (Real.logb (ℓ : ℝ) 3 + 5) * (2 : ℝ) ^ j := by
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hL0_pos : 0 < Real.logb (ℓ : ℝ) 3 := Real.logb_pos hℓ_gt (by norm_num)
  have hcard_eq : ((intMaxSeq f α j).card : ℝ) =
      3 + ∑ i ∈ Finset.range j, (intMaxStep f α i : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [card_intMaxSeq_succ hf hα₀ hα₁ j, Nat.cast_add, ih, Finset.sum_range_succ]
        ring
  have hlow : Real.logb (ℓ : ℝ) 3 * (2 : ℝ) ^ j ≤ ((intMaxSeq f α j).card : ℝ) := by
    have h1 := two_pow_mul_logb_le_logb_sup_intMaxSeq hf hα₀ hα₁ hℓ j
    have h2 := logb_sup_intMaxSeq_lt_card hf hα₀ hα₁ hℓ j
    linarith
  have hstep_le (i : ℕ) :
      (intMaxStep f α i : ℝ) ≤ (2 : ℝ) ^ i * (Real.logb (ℓ : ℝ) 3 + 1) + 1 := by
    have h1 := intMaxStep_lt_logb_sup_add_two hf hα₀ hα₁ hℓ i
    have h2 := logb_sup_intMaxSeq_add_one_le hf hα₀ hα₁ hℓ i
    linarith
  have hsum_le : ∑ i ∈ Finset.range j, (intMaxStep f α i : ℝ) ≤
      (Real.logb (ℓ : ℝ) 3 + 1) * (2 : ℝ) ^ j + (2 : ℝ) ^ j := by
    have h1 : ∑ i ∈ Finset.range j, (intMaxStep f α i : ℝ) ≤
        ∑ i ∈ Finset.range j, ((2 : ℝ) ^ i * (Real.logb (ℓ : ℝ) 3 + 1) + 1) :=
      Finset.sum_le_sum fun i _ ↦ hstep_le i
    have h2 : ∑ i ∈ Finset.range j, ((2 : ℝ) ^ i * (Real.logb (ℓ : ℝ) 3 + 1) + 1) =
        (Real.logb (ℓ : ℝ) 3 + 1) * ∑ i ∈ Finset.range j, (2 : ℝ) ^ i + (j : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, mul_comm]
    have h3 : (Real.logb (ℓ : ℝ) 3 + 1) * ∑ i ∈ Finset.range j, (2 : ℝ) ^ i ≤
        (Real.logb (ℓ : ℝ) 3 + 1) * (2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left (sum_two_pow_range_le j) (by linarith)
    have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
    linarith
  have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hhigh : ((intMaxSeq f α j).card : ℝ) ≤ (Real.logb (ℓ : ℝ) 3 + 5) * (2 : ℝ) ^ j := by
    rw [hcard_eq]
    linarith
  exact ⟨hlow, hhigh⟩

/-- Two-sided asymptotic comparability with explicit positive constants along the maximal
iterative isolating sequence `B_j = intMaxSeq f α j` in the integer-reciprocal regime: there exist
constants `c₁, c₂ > 0` (depending only on `f` and `α`) such that
`c₁ * |B_j|^{log_2((1 - ρ_α)/(1 - 2 ρ_α))} ρ_α^{|B_j|} ≤ P_α(B_j) ≤`
`c₂ * |B_j|^{log_2((1 - ρ_α)/(1 - 2 ρ_α))} ρ_α^{|B_j|}` for every `j : ℕ`. -/
theorem thresholdProb_intMaxSeq_asymp {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ j : ℕ,
      c₁ * (((intMaxSeq f α j).card : ℝ) ^
          Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) *
          thresholdRadius f α ^ (intMaxSeq f α j).card) ≤
        thresholdProb f α (intMaxSeq f α j) ∧
      thresholdProb f α (intMaxSeq f α j) ≤
        c₂ * (((intMaxSeq f α j).card : ℝ) ^
          Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) *
          thresholdRadius f α ^ (intMaxSeq f α j).card) := by
  obtain ⟨ℓ, -, hℓ⟩ := hρ
  have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
  have hℓ_real : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := by linarith
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  set r : ℝ := ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)
  have hr_gt : 1 < r := by
    dsimp only [r]
    rw [one_lt_div (by linarith)]
    linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  set p : ℝ := Real.logb 2 r
  have hp_pos : 0 < p := Real.logb_pos (by norm_num) hr_gt
  have hp_eq : Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) = p := by
    rw [one_sub_thresholdRadius_div_eq hf hα₀ hα₁ hℓ]
  set c_low : ℝ := Real.logb (ℓ : ℝ) 3
  set c_high : ℝ := Real.logb (ℓ : ℝ) 3 + 5
  have hc_low_pos : 0 < c_low := Real.logb_pos hℓ_gt (by norm_num)
  have hc_high_pos : 0 < c_high := by linarith
  set c_prod : ℝ := (2 * (ℓ : ℝ) ^ 2 / 3) * Real.exp (-(3 / 2 : ℝ) / ((ℓ : ℝ) - 2))
  have hc_prod_pos : 0 < c_prod := by positivity
  set c₁ : ℝ := c_prod * (c_high ^ p)⁻¹
  set c₂ : ℝ := (2 * (ℓ : ℝ) ^ 2 / 3) * (c_low ^ p)⁻¹
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun j ↦ ?_⟩
  rw [hp_eq]
  have hr_pow_eq : r ^ j = ((2 : ℝ) ^ j) ^ p := by
    have h2_eq : (2 : ℝ) ^ p = r := Real.rpow_logb (by norm_num) (by norm_num) hr_pos
    calc
      r ^ j = r ^ (j : ℝ) := (Real.rpow_natCast r j).symm
      _ = ((2 : ℝ) ^ p) ^ (j : ℝ) := by rw [h2_eq]
      _ = (2 : ℝ) ^ (p * (j : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((j : ℝ) * p) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ (j : ℝ)) ^ p := Real.rpow_mul (by norm_num) (j : ℝ) p
      _ = ((2 : ℝ) ^ j) ^ p := by rw [Real.rpow_natCast]
  obtain ⟨hcard_low, hcard_high⟩ := card_intMaxSeq_bounds hf hα₀ hα₁ hℓ j
  have hpow_low : c_low ^ p * r ^ j ≤ ((intMaxSeq f α j).card : ℝ) ^ p := by
    rw [hr_pow_eq, ← Real.mul_rpow hc_low_pos.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hcard_low hp_pos.le
  have hpow_high : ((intMaxSeq f α j).card : ℝ) ^ p ≤ c_high ^ p * r ^ j := by
    rw [hr_pow_eq, ← Real.mul_rpow hc_high_pos.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hcard_high hp_pos.le
  have hr_low : (c_high ^ p)⁻¹ * ((intMaxSeq f α j).card : ℝ) ^ p ≤ r ^ j :=
    (inv_mul_le_iff₀ (by positivity)).mpr hpow_high
  have hr_high : r ^ j ≤ (c_low ^ p)⁻¹ * ((intMaxSeq f α j).card : ℝ) ^ p :=
    (le_inv_mul_iff₀ (by positivity)).mpr hpow_low
  have hprod_low : c_prod * r ^ j ≤
      (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card *
        thresholdProb f α (intMaxSeq f α j) := by
    rw [thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq hf hα₀ hα₁ hℓ j]
    have hexp := exp_neg_le_prod_intMaxStep hf hα₀ hα₁ hℓ j
    have hpref : 0 ≤ (2 * (ℓ : ℝ) ^ 2 / 3) * r ^ j := by positivity
    calc
      c_prod * r ^ j
          = ((2 * (ℓ : ℝ) ^ 2 / 3) * r ^ j) * Real.exp (-(3 / 2 : ℝ) / ((ℓ : ℝ) - 2)) := by
              dsimp only [c_prod]; ring
      _ ≤ ((2 * (ℓ : ℝ) ^ 2 / 3) * r ^ j) *
            ∏ i ∈ Finset.range j, (1 + ((ℓ : ℝ) ^ intMaxStep f α i)⁻¹ / ((ℓ : ℝ) - 2))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp hpref
  have hprod_high := thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq_le hf hα₀ hα₁ hℓ j
  have hscaled_low : c₁ * ((intMaxSeq f α j).card : ℝ) ^ p ≤
      (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card *
        thresholdProb f α (intMaxSeq f α j) := by
    calc
      c₁ * ((intMaxSeq f α j).card : ℝ) ^ p
          = c_prod * ((c_high ^ p)⁻¹ * ((intMaxSeq f α j).card : ℝ) ^ p) := by
              dsimp only [c₁]; ring
      _ ≤ c_prod * r ^ j := mul_le_mul_of_nonneg_left hr_low hc_prod_pos.le
      _ ≤ (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card *
            thresholdProb f α (intMaxSeq f α j) := hprod_low
  have hscaled_high :
      (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card *
          thresholdProb f α (intMaxSeq f α j) ≤
        c₂ * ((intMaxSeq f α j).card : ℝ) ^ p := by
    calc
      (thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card *
            thresholdProb f α (intMaxSeq f α j)
          ≤ (2 * (ℓ : ℝ) ^ 2 / 3) * r ^ j := hprod_high
      _ ≤ (2 * (ℓ : ℝ) ^ 2 / 3) * ((c_low ^ p)⁻¹ * ((intMaxSeq f α j).card : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left hr_high (by positivity)
      _ = c₂ * ((intMaxSeq f α j).card : ℝ) ^ p := by dsimp only [c₂]; ring
  have hinv_cancel :
      thresholdRadius f α ^ (intMaxSeq f α j).card *
          ((thresholdRadius f α)⁻¹ ^ (intMaxSeq f α j).card *
            thresholdProb f α (intMaxSeq f α j)) =
        thresholdProb f α (intMaxSeq f α j) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow, one_mul]
  constructor
  · have h := mul_le_mul_of_nonneg_left hscaled_low
      (pow_nonneg hρ_pos.le (intMaxSeq f α j).card)
    rw [hinv_cancel] at h
    exact h.trans_eq' (by ring)
  · have h := mul_le_mul_of_nonneg_left hscaled_high
      (pow_nonneg hρ_pos.le (intMaxSeq f α j).card)
    rw [hinv_cancel] at h
    exact h.trans_eq (by ring)

/-- `Asymptotics.IsTheta` formulation of the polynomial-loss equivalence along
`B_j = intMaxSeq f α j` in the integer-reciprocal regime:
`P_α(B_j) =Θ[atTop] |B_j|^{log_2((1 - ρ_α)/(1 - 2 ρ_α))} ρ_α^{|B_j|}`. -/
theorem isTheta_thresholdProb_intMaxSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    (fun j : ℕ ↦ thresholdProb f α (intMaxSeq f α j)) =Θ[atTop]
      fun j : ℕ ↦
        ((intMaxSeq f α j).card : ℝ) ^
            Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) *
          thresholdRadius f α ^ (intMaxSeq f α j).card := by
  obtain ⟨c₁, hc₁, c₂, _, hbound⟩ := thresholdProb_intMaxSeq_asymp hf hα₀ hα₁ hρ
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hg_nonneg (j : ℕ) :
      0 ≤ ((intMaxSeq f α j).card : ℝ) ^
          Real.logb 2 ((1 - thresholdRadius f α) / (1 - 2 * thresholdRadius f α)) *
        thresholdRadius f α ^ (intMaxSeq f α j).card :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hρ_pos.le _)
  refine ⟨IsBigO.of_bound c₂ (Eventually.of_forall fun j ↦ ?_),
    IsBigO.of_bound c₁⁻¹ (Eventually.of_forall fun j ↦ ?_)⟩
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (thresholdProb_nonneg _ _ _),
      abs_of_nonneg (hg_nonneg j)]
    exact (hbound j).2
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg j),
      abs_of_nonneg (thresholdProb_nonneg _ _ _)]
    exact (le_inv_mul_iff₀ hc₁).mpr (hbound j).1

/-! ### Cyclic-cover ratio limit -/

/-- For every antipodal wave `f ∈ 𝒲` and threshold `0 ≤ α < 1`, the limiting cyclic-cover ratio
`(1 - 2 ρ_α) / (1 - ρ_α)` is strictly less than `1`. -/
theorem thresholdRadius_ratio_lt_one {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (1 - 2 * thresholdRadius f α) / (1 - thresholdRadius f α) < 1 := by
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hρ_le : thresholdRadius f α ≤ 1 / 4 := thresholdRadius_le_quarter hf hα₀ hα₁
  rw [div_lt_one (by linarith)]
  linarith

/-- In the integer-reciprocal regime `(ρ_α)⁻¹ ∈ ℕ`, the normalized optimal cyclic modulus
`q_d * ρ_α^d` converges to `(1 - 2 ρ_α) / (1 - ρ_α) < 1` as `d → ∞`. -/
theorem tendsto_cyclicModulus_mul_thresholdRadius_pow {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    Tendsto (fun d : ℕ ↦ (cyclicModulus f α d : ℝ) * thresholdRadius f α ^ d) atTop
      (𝓝 ((1 - 2 * thresholdRadius f α) / (1 - thresholdRadius f α))) := by
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hρ_le : thresholdRadius f α ≤ 1 / 4 := thresholdRadius_le_quarter hf hα₀ hα₁
  have heq (d : ℕ) : (cyclicModulus f α d : ℝ) * thresholdRadius f α ^ d =
      ((1 - 2 * thresholdRadius f α) + thresholdRadius f α * thresholdRadius f α ^ d) /
        (1 - thresholdRadius f α) := by
    rw [cyclicModulus_cast_eq_cyclicModulusReal hf hα₀ hα₁ hρ d, cyclicModulusReal_def]
    have hcancel : thresholdRadius f α ^ (-(d : ℤ)) * thresholdRadius f α ^ d = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero d hρ_pos.ne')]
    rw [div_mul_eq_mul_div, add_mul, mul_assoc, hcancel, mul_one]
  simp_rw [heq]
  have hpow_lim : Tendsto (fun d : ℕ ↦ thresholdRadius f α ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le (by linarith)
  simpa only [mul_zero, add_zero] using
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hpow_lim)).div_const _)

/-- No sequence of strict cyclic covers `(q_d, b_{d,1}, …, b_{d,d})` (`d ≥ 1`) beyond `ρ_α` in
the integer-reciprocal regime can satisfy `q_d * ρ_α^d → 1` as `d → ∞`. -/
theorem not_tendsto_mul_thresholdRadius_pow_one_of_strict_cover {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {q : ℕ → ℕ} (hq : ∀ d : ℕ, 1 ≤ d → 2 ≤ q d) (b : ∀ d : ℕ, Fin d → ℤ)
    (hcov : ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → k < q d →
      ∃ j : Fin d,
        thresholdRadius f α < ‖((((k : ℤ) * b d j : ℤ) : ℝ) / (q d : ℝ) : UnitAddCircle)‖) :
    ¬ Tendsto (fun d : ℕ ↦ (q d : ℝ) * thresholdRadius f α ^ d) atTop (𝓝 1) := by
  intro hlim
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hle : ∀ᶠ d : ℕ in atTop,
      (q d : ℝ) * thresholdRadius f α ^ d ≤
        (cyclicModulus f α d : ℝ) * thresholdRadius f α ^ d := by
    refine eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ_pos.le d)
    exact_mod_cast le_cyclicModulus_of_strict_cover hf hα₀ hα₁ hρ (hq d hd)
      (fun k hk₀ hk₁ ↦ hcov d k hd hk₀ hk₁)
  have hone_le := le_of_tendsto_of_tendsto hlim
    (tendsto_cyclicModulus_mul_thresholdRadius_pow hf hα₀ hα₁ hρ) hle
  exact hone_le.not_gt (thresholdRadius_ratio_lt_one hf hα₀ hα₁)

/-- In particular, the optimal cyclic covering sequence `(q_d, D_d)_{d ≥ 1}` itself satisfies the
hypotheses of `not_tendsto_mul_thresholdRadius_pow_one_of_strict_cover` and has
`¬ Tendsto (fun d ↦ q_d * ρ_α^d) atTop (𝓝 1)`. -/
theorem not_tendsto_cyclicModulus_mul_thresholdRadius_pow_one {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    ¬ Tendsto (fun d : ℕ ↦ (cyclicModulus f α d : ℝ) * thresholdRadius f α ^ d) atTop (𝓝 1) := by
  have hq : ∀ d : ℕ, 1 ≤ d → 2 ≤ cyclicModulus f α d := by
    intro d hd
    obtain ⟨ℓ, -, hℓ⟩ := hρ
    have hℓ4 : 4 ≤ ℓ := four_le_of_thresholdRadius_inv_eq_natCast hf hα₀ hα₁ hℓ
    rw [cyclicModulus_eq_cyclicModulusNat hℓ]
    have hq1 : cyclicModulusNat ℓ 1 = ℓ - 1 := cyclicModulusNat_one ℓ
    have hmono := (strictMono_cyclicModulusNat (by omega : 3 ≤ ℓ)).monotone hd
    omega
  let b : ∀ d : ℕ, Fin d → ℤ := fun d j ↦
    (((cyclicMultipliers f α d).orderIsoOfFin (card_cyclicMultipliers hf hα₀ hα₁ d) j : ℕ) : ℤ)
  refine not_tendsto_mul_thresholdRadius_pow_one_of_strict_cover hf hα₀ hα₁ hρ hq b
    fun d k hd hk₀ hk₁ ↦ ?_
  obtain ⟨m, hm, hm_norm⟩ := exists_mem_cyclicMultipliers hf hα₀ hα₁ hρ hd hk₀ hk₁
  let e := (cyclicMultipliers f α d).orderIsoOfFin (card_cyclicMultipliers hf hα₀ hα₁ d)
  refine ⟨e.symm ⟨m, hm⟩, ?_⟩
  have hbm : b d (e.symm ⟨m, hm⟩) = (m : ℤ) := by
    dsimp only [b]
    change (((e (e.symm ⟨m, hm⟩) : {x // x ∈ cyclicMultipliers f α d}) : ℕ) : ℤ) = (m : ℤ)
    rw [e.apply_symm_apply]
  have hcast : ((((k : ℤ) * b d (e.symm ⟨m, hm⟩) : ℤ) : ℝ)) = ((m * k : ℕ) : ℝ) := by
    rw [hbm]
    push_cast
    ring
  rwa [hcast]

end Papers.arxiv_2610_38135
