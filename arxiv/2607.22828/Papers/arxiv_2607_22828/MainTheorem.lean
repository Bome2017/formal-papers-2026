module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyula Károlyi, József Solymosi, "A
   Salem-Spencer-Type Construction for Large Subsets of Integer Grids with No Isosceles Right
   Triangles", arXiv:2607.22828, https://arxiv.org/abs/2607.22828v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_22828.Certificate
public import Papers.arxiv_2607_22828.ExamplesAndScheme
public import Papers.arxiv_2607_22828.GeneralConstruction

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Asymptotic Lower Bounds for IRT-Free Grid Subsets (`arXiv:2607.22828v1`)

This module combines the general Salem--Spencer-type peeling construction (`GeneralConstruction`),
the concrete 3-digit and 10-digit examples (`ExamplesAndScheme`), and the certified 281-digit
AlphaEvolve construction in base `51 + 51i` (`Certificate`) to prove the main asymptotic bounds on
`maxIRTFreeCard n` (`F(n)`) from Gyula Károlyi and József Solymosi (`arXiv:2607.22828v1`) under
standard Lean axioms:

1. **Concrete asymptotic corollaries of the 3-point and 10-point examples**:
   * `example1_maxIRTFreeCard_lower_bound`:
     `∃ C > 0, ∀ n : ℕ, 2 ≤ n → C * n ^ (2 * log 3 / (3 * log 2)) / log n ≤ maxIRTFreeCard n`.
   * `example2_maxIRTFreeCard_lower_bound`:
     `∃ C > 0, ∀ n : ℕ, 2 ≤ n → C * n ^ (log 100 / log 61) / (log n) ^ (9 / 2) ≤ maxIRTFreeCard n`.
2. **AlphaEvolve 281-point exponent (`mainExponent`)**:
   * `mainExponent := 2 * Real.log 281 / Real.log 5202`,
     `mainExponent_eq_log_div_log_norm`, and numerical bounds
     `1.317 < mainExponent` (`one_point_three_one_seven_lt_mainExponent`),
     `mainExponent < 1.318` (`mainExponent_lt_one_point_three_one_eight`).
3. **Main theorem (`maxIRTFreeCard_lower_bound`, `isBigO_main_lower_bound`,
   `eventually_rpow_sub_le_maxIRTFreeCard`, `isBigO_n_rpow_one_point_three_maxIRTFreeCard`)**:
   * For every integer `n > 1`, `F(n) ≥ C * n ^ mainExponent / (log n) ^ 140` for an absolute
     constant `C > 0`, `F(n) ≥ n ^ (mainExponent - ε)` eventually for every `ε > 0`, and
     `n ^ (1.3 : ℝ) =O[atTop] F(n)`.

## Main declarations

* `example1_maxIRTFreeCard_lower_bound`, `example2_maxIRTFreeCard_lower_bound`.
* `mainExponent`, `mainExponent_def`, `mainExponent_eq_log_div_log_norm`,
  `one_point_three_one_seven_lt_mainExponent`, `mainExponent_lt_one_point_three_one_eight`.
* `maxIRTFreeCard_lower_bound`, `isBigO_main_lower_bound`,
  `eventually_rpow_sub_le_maxIRTFreeCard`, `isBigO_n_rpow_one_point_three_maxIRTFreeCard`.

## Source correspondence

* `main.tex`:
  * Abstract (`F(n) = Ω(n^{1.3})`, line 129): `isBigO_n_rpow_one_point_three_maxIRTFreeCard`.
  * Display after Theorem `\ref{thm:general-construction}` (lines 435–443):
    `example1_maxIRTFreeCard_lower_bound`.
  * Equation `\eqref{eq:1.12024}` in Example `\ref{ex:2ndnontrivial}` (lines 480–488):
    `example2_maxIRTFreeCard_lower_bound`.
  * Theorem `\label{thm:main}` (lines 646–657): `mainExponent`, `mainExponent_eq_log_div_log_norm`,
    `one_point_three_one_seven_lt_mainExponent`, `mainExponent_lt_one_point_three_one_eight`,
    `maxIRTFreeCard_lower_bound`, `isBigO_main_lower_bound`,
    `eventually_rpow_sub_le_maxIRTFreeCard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_22828

open Asymptotics Complex Filter

/-! ### Asymptotic bounds for the 3-point and 10-point examples -/

section ExampleBounds

private theorem complex_norm_eq_sqrt_norm (z : GaussianInt) :
    ‖(z : ℂ)‖ = Real.sqrt (z.norm : ℝ) := by
  have hsq : ‖(z : ℂ)‖ ^ 2 = (z.norm : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Asymptotic grid bound from the 3-digit construction `{0, 1, i}` in base `2 + 2i`:
there exists `C > 0` such that for all `n ≥ 2`,
`C * n ^ (2 * log 3 / (3 * log 2)) / log n ≤ maxIRTFreeCard n`. -/
theorem example1_maxIRTFreeCard_lower_bound :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      C * (n : ℝ) ^ (2 * Real.log 3 / (3 * Real.log 2)) / Real.log (n : ℝ) ≤
        (maxIRTFreeCard n : ℝ) := by
  have hp_ne : 0 < example1Order.length := by simp
  obtain ⟨C, hC_pos, hbound⟩ :=
    general_construction_asymptotic hp_ne isIRTCarryFree_example1 isIRTPeelingOrder_example1Order
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hb : ‖(example1Base : ℂ)‖ = 2 * Real.sqrt 2 := by
    rw [complex_norm_eq_sqrt_norm, norm_example1Base]
    have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [show ((8 : ℤ) : ℝ) = 8 by norm_num, h8, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hexp :
      Real.log (example1Order.length : ℝ) / Real.log ‖(example1Base : ℂ)‖ =
        2 * Real.log 3 / (3 * Real.log 2) := by
    rw [length_example1Order, hb]
    simpa using example1_exponent_eq
  have hpow_log :
      (Real.log (n : ℝ)) ^ (((example1Order.length : ℝ) - 1) / 2) = Real.log (n : ℝ) := by
    rw [length_example1Order]
    norm_num
  have h := hbound n hn
  rwa [hexp, hpow_log] at h

/-- Asymptotic grid bound from the 10-digit staircase construction in base `6 + 5i`:
there exists `C > 0` such that for all `n ≥ 2`,
`C * n ^ (log 100 / log 61) / (log n) ^ (9 / 2) ≤ maxIRTFreeCard n`. -/
theorem example2_maxIRTFreeCard_lower_bound :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      C * (n : ℝ) ^ (Real.log 100 / Real.log 61) / (Real.log (n : ℝ)) ^ ((9 : ℝ) / 2) ≤
        (maxIRTFreeCard n : ℝ) := by
  have hp_ne : 0 < example2Order.length := by simp
  obtain ⟨C, hC_pos, hbound⟩ :=
    general_construction_asymptotic hp_ne isIRTCarryFree_example2 isIRTPeelingOrder_example2Order
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hb : ‖(example2Base : ℂ)‖ = Real.sqrt 61 := by
    rw [complex_norm_eq_sqrt_norm, norm_example2Base]
    norm_num
  have hexp :
      Real.log (example2Order.length : ℝ) / Real.log ‖(example2Base : ℂ)‖ =
        Real.log 100 / Real.log 61 := by
    rw [length_example2Order, hb]
    simpa using example2_exponent_eq
  have hpow_log : (((example2Order.length : ℝ) - 1) / 2) = (9 : ℝ) / 2 := by
    rw [length_example2Order]
    norm_num
  have h := hbound n hn
  rwa [hexp, hpow_log] at h

end ExampleBounds

/-! ### The 281-point AlphaEvolve exponent and main theorem -/

section MainResult

/-- The asymptotic growth exponent `α = 2 * log 281 / log 5202` of the 281-point construction in
base `51 + 51i`. -/
noncomputable def mainExponent : ℝ :=
  2 * Real.log 281 / Real.log 5202

/-- Definitional unfolding of `mainExponent`. -/
theorem mainExponent_def : mainExponent = 2 * Real.log 281 / Real.log 5202 := by rfl

/-- Norm of `diagBase 25 = 51 + 51i` is `5202`. -/
theorem norm_diagBase_25 : (diagBase 25).norm = 5202 := by
  rw [norm_diagBase]
  norm_num

/-- Identity `log 281 / log ‖(51 + 51i : ℂ)‖ = 2 * log 281 / log 5202`. -/
theorem mainExponent_eq_log_div_log_norm :
    Real.log 281 / Real.log ‖(diagBase 25 : ℂ)‖ = mainExponent := by
  rw [complex_norm_eq_sqrt_norm, norm_diagBase_25]
  have h5202_pos : (0 : ℝ) < 5202 := by norm_num
  have hlog_ne : Real.log 5202 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one h5202_pos (by norm_num)
  rw [show ((5202 : ℤ) : ℝ) = 5202 by norm_num, Real.log_sqrt (le_of_lt h5202_pos),
    mainExponent_def]
  field_simp [hlog_ne]

/-- Lower bound `1.317 < mainExponent` (`1317 / 1000 < 2 * log 281 / log 5202`). -/
theorem one_point_three_one_seven_lt_mainExponent : (1317 / 1000 : ℝ) < mainExponent := by
  rw [mainExponent_def]
  have hlog_pos : 0 < Real.log 5202 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000) hlog_pos]
  have hpow : (5202 : ℝ) ^ 27 < (281 : ℝ) ^ 41 := by norm_num
  have hlog_lt : 27 * Real.log 5202 < 41 * Real.log 281 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hpow
  have hfrac : (1317 : ℝ) * 41 ≤ 2000 * 27 := by norm_num
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 281)]

/-- Upper bound `mainExponent < 1.318` (`2 * log 281 / log 5202 < 1318 / 1000`). -/
theorem mainExponent_lt_one_point_three_one_eight : mainExponent < (1318 / 1000 : ℝ) := by
  rw [mainExponent_def]
  have hlog_pos : 0 < Real.log 5202 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 1000)]
  have hpow : ((281 : ℝ) ^ 200) ^ 5 < (5202 : ℝ) ^ 131 * ((5202 : ℝ) ^ 132) ^ 4 := by norm_num
  have hlog_lt := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  linarith

/-- Lower bound `1.3 < mainExponent`. -/
theorem one_point_three_lt_mainExponent : (13 / 10 : ℝ) < mainExponent :=
  lt_trans (by norm_num : (13 / 10 : ℝ) < 1317 / 1000) one_point_three_one_seven_lt_mainExponent

/-- For every integer `n > 1`, `maxIRTFreeCard n` (`F(n)`) satisfies
`C * n ^ mainExponent / (log n) ^ 140 ≤ maxIRTFreeCard n` for a positive absolute constant `C`,
where `mainExponent = 2 * log 281 / log 5202`. -/
theorem maxIRTFreeCard_lower_bound :
    ∃ C > 0, ∀ n : ℕ, 1 < n →
      C * (n : ℝ) ^ mainExponent / (Real.log (n : ℝ)) ^ (140 : ℕ) ≤ (maxIRTFreeCard n : ℝ) := by
  have hp_ne : 0 < alphaEvolvePoints.length := by simp
  obtain ⟨C, hC_pos, hbound⟩ := general_construction_asymptotic hp_ne
    isIRTCarryFree_alphaEvolvePoints isIRTPeelingOrder_alphaEvolvePoints
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have h := hbound n hn2
  have hexp :
      Real.log (alphaEvolvePoints.length : ℝ) / Real.log ‖(diagBase 25 : ℂ)‖ = mainExponent := by
    rw [alphaEvolvePoints_length]
    simpa using mainExponent_eq_log_div_log_norm
  have hlog_pow :
      (Real.log (n : ℝ)) ^ (((alphaEvolvePoints.length : ℝ) - 1) / 2) =
        (Real.log (n : ℝ)) ^ (140 : ℕ) := by
    rw [alphaEvolvePoints_length]
    norm_num
  rwa [hexp, hlog_pow] at h

/-- Vinogradov / `IsBigO` formulation of the main theorem:
`(fun n : ℕ ↦ (n : ℝ) ^ mainExponent / (Real.log n) ^ 140) =O[atTop]
  (fun n ↦ (maxIRTFreeCard n : ℝ))`. -/
theorem isBigO_main_lower_bound :
    (fun n : ℕ ↦ (n : ℝ) ^ mainExponent / (Real.log (n : ℝ)) ^ (140 : ℕ)) =O[atTop]
      (fun n : ℕ ↦ (maxIRTFreeCard n : ℝ)) := by
  obtain ⟨C, hC_pos, hbound⟩ := maxIRTFreeCard_lower_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨C⁻¹, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn))
  have hval_nonneg : 0 ≤ (n : ℝ) ^ mainExponent / (Real.log (n : ℝ)) ^ (140 : ℕ) := by positivity
  rw [Real.norm_of_nonneg hval_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h := hbound n (by omega)
  rw [le_inv_mul_iff₀ hC_pos, ← mul_div_assoc]
  exact h

/-- Corollary (`F(n) ≥ n ^ (α - o(1))`): for every `ε > 0`, for all sufficiently large `n : ℕ`,
`(n : ℝ) ^ (mainExponent - ε) ≤ maxIRTFreeCard n`. -/
theorem eventually_rpow_sub_le_maxIRTFreeCard {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (mainExponent - ε) ≤ (maxIRTFreeCard n : ℝ) := by
  obtain ⟨C, hC_pos, hbound⟩ := maxIRTFreeCard_lower_bound
  have hlim_real :
      Tendsto (fun x : ℝ ↦ (Real.log x) ^ (140 : ℝ) / x ^ ε) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (140 : ℝ) hε).tendsto_div_nhds_zero
  have hlim :
      Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (140 : ℕ) / (n : ℝ) ^ ε) atTop (nhds 0) := by
    refine (hlim_real.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    norm_cast
  filter_upwards [Filter.eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds hC_pos)] with n hn hlt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn))
  have hrpow_pos : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn_pos ε
  have hlog_le : (Real.log (n : ℝ)) ^ (140 : ℕ) ≤ C * (n : ℝ) ^ ε :=
    le_of_lt ((div_lt_iff₀ hrpow_pos).mp hlt)
  have h1 : (n : ℝ) ^ (mainExponent - ε) ≤
      C * (n : ℝ) ^ mainExponent / (Real.log (n : ℝ)) ^ (140 : ℕ) := by
    rw [le_div_iff₀ (pow_pos hlog_pos 140), Real.rpow_sub hn_pos, div_mul_eq_mul_div,
      div_le_iff₀ hrpow_pos]
    calc
      (n : ℝ) ^ mainExponent * (Real.log (n : ℝ)) ^ (140 : ℕ)
        ≤ (n : ℝ) ^ mainExponent * (C * (n : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = C * (n : ℝ) ^ mainExponent * (n : ℝ) ^ ε := by ring
  exact h1.trans (hbound n (by omega))

/-- Abstract headline bound (`F(n) = Ω(n ^ 1.3)`):
`(fun n : ℕ ↦ (n : ℝ) ^ (13 / 10 : ℝ)) =O[atTop] (fun n : ℕ ↦ (maxIRTFreeCard n : ℝ))`. -/
theorem isBigO_n_rpow_one_point_three_maxIRTFreeCard :
    (fun n : ℕ ↦ (n : ℝ) ^ (13 / 10 : ℝ)) =O[atTop] (fun n : ℕ ↦ (maxIRTFreeCard n : ℝ)) := by
  let ε : ℝ := mainExponent - 13 / 10
  have hε : 0 < ε := sub_pos.mpr one_point_three_lt_mainExponent
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_rpow_sub_le_maxIRTFreeCard hε]
    with n hn hle
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsub : mainExponent - ε = 13 / 10 := by dsimp [ε]; ring
  rw [hsub] at hle
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle

end MainResult

end Papers.arxiv_2607_22828
