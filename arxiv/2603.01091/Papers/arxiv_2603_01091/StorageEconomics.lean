module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Blanco-Romero, Florina Almenares
   Mendoza, Carlos García Rubio, Celeste Campo, Daniel Díaz Sánchez, "On the Practical
   Feasibility of Harvest-Now, Decrypt-Later Attacks", arXiv:2603.01091,
   https://arxiv.org/abs/2603.01091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01091.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Storage Economics and Multi-Year Cumulative Expenditure

This module proves the global storage-economics and multi-year compounding theorems from
Section 5.3 (`sec:global-traffic`, `tab:harvest-cost`, `eq:cumulative-cost`, `main.tex:275-355`)
of Blanco-Romero et al., *On the Practical Feasibility of Harvest-Now, Decrypt-Later Attacks*
(`arXiv:2603.01091`):

- Monotonicity, Table 2 (`tab:harvest-cost`) point verification, and `±30%` price-band bounds for
  the annual storage cost `C₁ = f · V · α · c` (`main.tex:300-327`),
- Exact first and second finite differences, strict monotonicity and discrete convexity in
  retention horizon `T`, and archive-year double-sum equivalence for `eq:cumulative-cost`
  (`main.tex:332-336`),
- Exact closed-form arithmetico-geometric formulas for `cumulativeCost` in both the balanced
  regime `(1 + γ)(1 - δ) = 1` and the general regime `(1 + γ)(1 - δ) ≠ 1`,
- Analytical worst-case envelope proving that every draw in the paper's 10-year Monte Carlo
  parameter box (`γ ∈ [20%, 30%]`, `δ ∈ [-10%, +20%]`, `c ∈ ±30%` around `$12.16/TB-yr`,
  `α ∈ [1, 1.05]`, 1% harvest of `8.8` ZB/yr) satisfies `3.6 × 10¹⁰ < C(10) < 3.6 × 10¹¹` USD
  (`main.tex:338-340`).
-/

public section

namespace Papers.arxiv_2603_01091

/-! ## Section 5.3: Annual Harvest Cost (`tab:harvest-cost`, `main.tex:300-327`) -/

/-- Monotonicity of annual archive storage cost `C₁ = f · V · α · c` in all four nonnegative
factors (`main.tex:322`). -/
theorem annualHarvestCost_mono {f₁ f₂ V₁ V₂ α₁ α₂ c₁ c₂ : ℝ}
    (hf₁ : 0 ≤ f₁) (hV₁ : 0 ≤ V₁) (hα₁ : 0 ≤ α₁) (hc₁ : 0 ≤ c₁)
    (hf : f₁ ≤ f₂) (hV : V₁ ≤ V₂) (hα : α₁ ≤ α₂) (hc : c₁ ≤ c₂) :
    annualHarvestCost f₁ V₁ α₁ c₁ ≤ annualHarvestCost f₂ V₂ α₂ c₂ := by
  rw [annualHarvestCost_eq_mul, annualHarvestCost_eq_mul]
  have h1 : f₁ * V₁ ≤ f₂ * V₂ := mul_le_mul hf hV hV₁ (le_trans hf₁ hf)
  have h2 : f₁ * V₁ * α₁ ≤ f₂ * V₂ * α₂ :=
    mul_le_mul h1 hα hα₁ (mul_nonneg (le_trans hf₁ hf) (le_trans hV₁ hV))
  exact mul_le_mul h2 hc hc₁
    (mul_nonneg (mul_nonneg (le_trans hf₁ hf) (le_trans hV₁ hV)) (le_trans hα₁ hα))

/-- Exact Table 2 (`tab:harvest-cost`, `main.tex:300-316`) annual volumes (in EB), daily ingest
rates (in PB/day, within `0.5` PB of the rounded table entries `241`, `2411`, `24110`), and annual
costs (in USD at `V = 8.8 × 10⁹` TB/yr, `α = 1`, `c = $12.16/TB-yr`). -/
theorem harvestCost_table_values :
    (0.01 : ℝ) * 8800 = 88 ∧
      (0.10 : ℝ) * 8800 = 880 ∧
      (1.00 : ℝ) * 8800 = 8800 ∧
      |(0.01 : ℝ) * 8800000 / 365 - 241| < 0.5 ∧
      |(0.10 : ℝ) * 8800000 / 365 - 2411| < 0.5 ∧
      |(1.00 : ℝ) * 8800000 / 365 - 24110| < 0.5 ∧
      annualHarvestCost 0.01 (8.8e9) 1 12.16 = 1.07008e9 ∧
      annualHarvestCost 0.10 (8.8e9) 1 12.16 = 1.07008e10 ∧
      annualHarvestCost 1.00 (8.8e9) 1 12.16 = 1.07008e11 := by
  simp only [annualHarvestCost_eq_mul]
  norm_num

/-- **Annual 1% selective-harvest uncertainty envelope (`main.tex:321-327`).**
Across the full `±30%` cloud-storage price band around `$12.16/TB-yr` and bulk overhead
`α ∈ [1, 1.05]`, annual retention cost stays strictly within `(7.4 × 10⁸, 1.5 × 10⁹)` USD,
confirming the `O(10⁹)` USD annual scale. -/
theorem annualHarvestCost_onePercent_uncertainty_envelope {α c : ℝ}
    (hα_lo : 1 ≤ α) (hα_hi : α ≤ 1.05)
    (hc_lo : 0.7 * 12.16 ≤ c) (hc_hi : c ≤ 1.3 * 12.16) :
    7.4e8 < annualHarvestCost 0.01 (8.8e9) α c ∧
      annualHarvestCost 0.01 (8.8e9) α c < 1.5e9 := by
  have hlo : annualHarvestCost 0.01 (8.8e9) 1 (0.7 * 12.16) ≤
      annualHarvestCost 0.01 (8.8e9) α c :=
    annualHarvestCost_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl hα_lo hc_lo
  have hhi : annualHarvestCost 0.01 (8.8e9) α c ≤
      annualHarvestCost 0.01 (8.8e9) 1.05 (1.3 * 12.16) :=
    annualHarvestCost_mono (by norm_num) (by norm_num) (by linarith) (by linarith)
      le_rfl le_rfl hα_hi hc_hi
  simp only [annualHarvestCost_eq_mul] at hlo hhi ⊢
  constructor <;> linarith

/-! ## Section 5.3: Multi-Year Cumulative Storage Expenditure (`eq:cumulative-cost`) -/

private lemma retentionSum_succ (q : ℝ) (T : ℕ) :
    (∑ i ∈ Finset.range (T + 1), (((T + 1 : ℕ) : ℝ) - (i : ℝ)) * q ^ i) =
      (∑ i ∈ Finset.range T, ((T : ℝ) - (i : ℝ)) * q ^ i) +
        ∑ i ∈ Finset.range (T + 1), q ^ i := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hlast : (((T + 1 : ℕ) : ℝ) - (T : ℝ)) * q ^ T = q ^ T := by push_cast; ring
  rw [hlast]
  have hsplit :
      (∑ i ∈ Finset.range T, (((T + 1 : ℕ) : ℝ) - (i : ℝ)) * q ^ i) =
        (∑ i ∈ Finset.range T, ((T : ℝ) - (i : ℝ)) * q ^ i) +
          ∑ i ∈ Finset.range T, q ^ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hsplit]
  ring

private lemma geom_sum_mul_sub_one (q : ℝ) (n : ℕ) :
    (q - 1) * ∑ i ∈ Finset.range n, q ^ i = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma retentionSum_mul_sq (q : ℝ) (T : ℕ) :
    (q - 1) ^ 2 * (∑ i ∈ Finset.range T, ((T : ℝ) - (i : ℝ)) * q ^ i) =
      q ^ (T + 1) - ((T : ℝ) + 1) * q + (T : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [retentionSum_succ, mul_add, ih]
    have hgeom : (q - 1) * ∑ i ∈ Finset.range (T + 1), q ^ i = q ^ (T + 1) - 1 :=
      geom_sum_mul_sub_one q (T + 1)
    have hstep :
        (q - 1) ^ 2 * ∑ i ∈ Finset.range (T + 1), q ^ i = (q - 1) * (q ^ (T + 1) - 1) := by
      calc (q - 1) ^ 2 * ∑ i ∈ Finset.range (T + 1), q ^ i
          = (q - 1) * ((q - 1) * ∑ i ∈ Finset.range (T + 1), q ^ i) := by ring
        _ = (q - 1) * (q ^ (T + 1) - 1) := by rw [hgeom]
    rw [hstep]
    push_cast
    ring

/-- **Exact first difference of cumulative storage cost (`eq:cumulative-cost`, `main.tex:332`).**
Extending the retention horizon from `T` to `T + 1` years adds one year of storage for all
cohorts `i = 0, ..., T`: `C(T + 1) - C(T) = V₀ C₀ ∑_{i=0}^T qⁱ`. -/
theorem cumulativeCost_succ_sub (V₀ C₀ γ δ : ℝ) (T : ℕ) :
    cumulativeCost V₀ C₀ γ δ (T + 1) - cumulativeCost V₀ C₀ γ δ T =
      V₀ * C₀ * ∑ i ∈ Finset.range (T + 1), (netGrowthFactor γ δ) ^ i := by
  rw [cumulativeCost_eq_mul_sum, cumulativeCost_eq_mul_sum, retentionSum_succ]
  ring

/-- **Exact second difference (discrete convexity) of cumulative storage cost in horizon `T`.** -/
theorem cumulativeCost_second_diff (V₀ C₀ γ δ : ℝ) (T : ℕ) :
    (cumulativeCost V₀ C₀ γ δ (T + 2) - cumulativeCost V₀ C₀ γ δ (T + 1)) -
        (cumulativeCost V₀ C₀ γ δ (T + 1) - cumulativeCost V₀ C₀ γ δ T) =
      V₀ * C₀ * (netGrowthFactor γ δ) ^ (T + 1) := by
  rw [cumulativeCost_succ_sub V₀ C₀ γ δ (T + 1), cumulativeCost_succ_sub V₀ C₀ γ δ T,
    Finset.sum_range_succ]
  ring

/-- **Archive-year cohort double-sum equivalence (`eq:cumulative-cost`, `main.tex:336`).**
Summing each cohort's remaining retention obligation `(T - i)` equals summing over each calendar
year `t = 0, ..., T - 1` the cohorts `i = 0, ..., t` retained during year `t`. -/
theorem cumulativeCost_eq_double_sum (V₀ C₀ γ δ : ℝ) (T : ℕ) :
    cumulativeCost V₀ C₀ γ δ T =
      V₀ * C₀ * ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range (t + 1), (netGrowthFactor γ δ) ^ i := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hdiff := cumulativeCost_succ_sub V₀ C₀ γ δ T
    rw [Finset.sum_range_succ, mul_add, ← ih]
    linarith

/-- **Strict monotonicity in retention horizon `T` (`eq:cumulative-cost`).**
When `V₀ > 0`, `C₀ > 0`, and `q = (1 + γ)(1 - δ) ≥ 0`, extending the retention horizon strictly
increases cumulative storage expenditure. -/
theorem cumulativeCost_strictMono_horizon {V₀ C₀ γ δ : ℝ}
    (hV : 0 < V₀) (hC : 0 < C₀) (hq : 0 ≤ netGrowthFactor γ δ) :
    StrictMono (cumulativeCost V₀ C₀ γ δ) := by
  refine strictMono_nat_of_lt_succ fun T ↦ ?_
  have hdiff := cumulativeCost_succ_sub V₀ C₀ γ δ T
  have hsum_pos : 0 < ∑ i ∈ Finset.range (T + 1), (netGrowthFactor γ δ) ^ i := by
    have h0 : (0 : ℕ) ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.succ_pos T)
    have hle : (netGrowthFactor γ δ) ^ 0 ≤
        ∑ i ∈ Finset.range (T + 1), (netGrowthFactor γ δ) ^ i :=
      Finset.single_le_sum (fun i _ ↦ pow_nonneg hq i) h0
    simp only [pow_zero] at hle
    linarith
  have hprod : 0 < V₀ * C₀ * ∑ i ∈ Finset.range (T + 1), (netGrowthFactor γ δ) ^ i :=
    mul_pos (mul_pos hV hC) hsum_pos
  linarith

/-- **Closed form of `eq:cumulative-cost` in the balanced-growth regime `(1 + γ)(1 - δ) = 1`.**
When annual traffic growth exactly offsets media-price decline, cumulative cost grows quadratically
as `V₀ · C₀ · T(T + 1) / 2`. -/
theorem cumulativeCost_closed_form_eq_one (V₀ C₀ γ δ : ℝ) (T : ℕ)
    (hq : netGrowthFactor γ δ = 1) :
    cumulativeCost V₀ C₀ γ δ T = V₀ * C₀ * ((T : ℝ) * ((T : ℝ) + 1) / 2) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hdiff := cumulativeCost_succ_sub V₀ C₀ γ δ T
    rw [hq] at hdiff
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hdiff
    have hstep : cumulativeCost V₀ C₀ γ δ (T + 1) =
        cumulativeCost V₀ C₀ γ δ T + V₀ * C₀ * ((T + 1 : ℕ) : ℝ) := by linarith
    rw [hstep, ih]
    push_cast
    ring

/-- **Closed form of `eq:cumulative-cost` in the general regime `q = (1 + γ)(1 - δ) ≠ 1`.**
`C(T) = V₀ · C₀ · (q^(T+1) - (T + 1) q + T) / (q - 1)²`. -/
theorem cumulativeCost_closed_form_ne_one (V₀ C₀ γ δ : ℝ) (T : ℕ)
    (hq : netGrowthFactor γ δ ≠ 1) :
    cumulativeCost V₀ C₀ γ δ T =
      V₀ * C₀ *
        ((netGrowthFactor γ δ) ^ (T + 1) - ((T : ℝ) + 1) * netGrowthFactor γ δ + (T : ℝ)) /
        (netGrowthFactor γ δ - 1) ^ 2 := by
  rw [cumulativeCost_eq_mul_sum]
  have hsq : (netGrowthFactor γ δ - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq)
  have hident := retentionSum_mul_sq (netGrowthFactor γ δ) T
  field_simp [hsq]
  linarith [congrArg (fun x ↦ V₀ * C₀ * x) hident]

/-- **Monotonicity of `eq:cumulative-cost` in volume `V₀`, unit price `C₀`, traffic growth `γ`,
and negative price decline `-δ` (`main.tex:332-339`).** -/
theorem cumulativeCost_mono_params {V₁ V₂ C₁ C₂ γ₁ γ₂ δ₁ δ₂ : ℝ} (T : ℕ)
    (hV₁ : 0 ≤ V₁) (hC₁ : 0 ≤ C₁) (hγ₁ : -1 ≤ γ₁) (hδ₁ : δ₁ ≤ 1)
    (hV : V₁ ≤ V₂) (hC : C₁ ≤ C₂) (hγ : γ₁ ≤ γ₂) (hδ : δ₂ ≤ δ₁) :
    cumulativeCost V₁ C₁ γ₁ δ₁ T ≤ cumulativeCost V₂ C₂ γ₂ δ₂ T := by
  rw [cumulativeCost_eq_mul_sum, cumulativeCost_eq_mul_sum]
  have hq₁_nonneg : 0 ≤ netGrowthFactor γ₁ δ₁ := by
    rw [netGrowthFactor_eq_mul]
    exact mul_nonneg (by linarith) (by linarith)
  have hq_le : netGrowthFactor γ₁ δ₁ ≤ netGrowthFactor γ₂ δ₂ := by
    rw [netGrowthFactor_eq_mul, netGrowthFactor_eq_mul]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hsum_nonneg :
      0 ≤ ∑ i ∈ Finset.range T, ((T : ℝ) - (i : ℝ)) * (netGrowthFactor γ₁ δ₁) ^ i := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hi_lt : (i : ℝ) < (T : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
    exact mul_nonneg (by linarith) (pow_nonneg hq₁_nonneg i)
  have hsum_le :
      (∑ i ∈ Finset.range T, ((T : ℝ) - (i : ℝ)) * (netGrowthFactor γ₁ δ₁) ^ i) ≤
        ∑ i ∈ Finset.range T, ((T : ℝ) - (i : ℝ)) * (netGrowthFactor γ₂ δ₂) ^ i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : (i : ℝ) < (T : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₁_nonneg hq_le i) (by linarith)
  have hVC : V₁ * C₁ ≤ V₂ * C₂ := mul_le_mul hV hC hC₁ (le_trans hV₁ hV)
  exact mul_le_mul hVC hsum_le hsum_nonneg (mul_nonneg (le_trans hV₁ hV) (le_trans hC₁ hC))

/-- **Analytical 10-year Monte Carlo box envelope (`main.tex:338-340`).**
For every draw in the paper's 10-year 1%-harvest Monte Carlo box (`V₀ = 8.8 × 10⁷ · α` TB/yr with
`α ∈ [1, 1.05]`, `C₀ ∈ [0.7 · 12.16, 1.3 · 12.16]` USD/TB-yr, traffic growth `γ ∈ [20%, 30%]`,
and storage price decline `δ ∈ [-10%, +20%]`), cumulative 10-year expenditure lies strictly within
`(3.6 × 10¹⁰, 3.6 × 10¹¹)` USD, analytically proving the `O(10¹⁰–10¹¹)` USD scale. -/
theorem cumulativeCost_tenYear_onePercent_envelope {α C₀ γ δ : ℝ}
    (hα_lo : 1 ≤ α) (hα_hi : α ≤ 1.05)
    (hC_lo : 0.7 * 12.16 ≤ C₀) (hC_hi : C₀ ≤ 1.3 * 12.16)
    (hγ_lo : 0.20 ≤ γ) (hγ_hi : γ ≤ 0.30)
    (hδ_lo : -0.10 ≤ δ) (hδ_hi : δ ≤ 0.20) :
    3.6e10 < cumulativeCost (8.8e7 * α) C₀ γ δ 10 ∧
      cumulativeCost (8.8e7 * α) C₀ γ δ 10 < 3.6e11 := by
  have hlo_mono :
      cumulativeCost (8.8e7 * 1) (0.7 * 12.16) 0.20 0.20 10 ≤
        cumulativeCost (8.8e7 * α) C₀ γ δ 10 :=
    cumulativeCost_mono_params 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) hC_lo hγ_lo hδ_hi
  have hhi_mono :
      cumulativeCost (8.8e7 * α) C₀ γ δ 10 ≤
        cumulativeCost (8.8e7 * 1.05) (1.3 * 12.16) 0.30 (-0.10) 10 :=
    cumulativeCost_mono_params 10 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) hC_hi hγ_hi hδ_lo
  have hlo_val :
      3.6e10 < cumulativeCost (8.8e7 * 1) (0.7 * 12.16) 0.20 0.20 10 := by
    have hq_ne : netGrowthFactor 0.20 0.20 ≠ 1 := by
      rw [netGrowthFactor_eq_mul]; norm_num
    rw [cumulativeCost_closed_form_ne_one _ _ _ _ 10 hq_ne, netGrowthFactor_eq_mul]
    norm_num
  have hhi_val :
      cumulativeCost (8.8e7 * 1.05) (1.3 * 12.16) 0.30 (-0.10) 10 < 3.6e11 := by
    have hq_ne : netGrowthFactor 0.30 (-0.10) ≠ 1 := by
      rw [netGrowthFactor_eq_mul]; norm_num
    rw [cumulativeCost_closed_form_ne_one _ _ _ _ 10 hq_ne, netGrowthFactor_eq_mul]
    norm_num
  exact ⟨lt_of_lt_of_le hlo_val hlo_mono, lt_of_le_of_lt hhi_mono hhi_val⟩

end Papers.arxiv_2603_01091

end
