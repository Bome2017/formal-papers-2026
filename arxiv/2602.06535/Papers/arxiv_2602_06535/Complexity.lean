module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Belli, Michele Amoretti, "Algebraic
   Reduction to Improve an Optimally Bounded Quantum State Preparation Algorithm",
   arXiv:2602.06535, https://arxiv.org/abs/2602.06535. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit-Constant Complexity Analysis for SUN and OSUN

This module formalizes the depth-complexity analysis in Sections 2.1 (`main.tex:184-208`) and 3.1
(`main.tex:305-387`) of Belli and Amoretti (`arXiv:2602.06535`):

- Representative `Λ`-operator depth `D_Λ(n, m) = log₂ m + 2^n / m`, its evaluation at the lower
  endpoint `m = 2n`, and the overall SUN depth identity (`main.tex:186-190`).
- Smooth-regime bounds unifying `2n ≤ m ≤ 2^n / n` and `0 ≤ m < 2n` into `O(n + 2^n / (n + m))`
  (`main.tex:193-201`, `main.tex:309-331`), including compiled counterexamples and sharp repairs
  for three literal constant-formula discrepancies in `main.tex:201`, `main.tex:323-324`, and
  `main.tex:327-329`.
- Total SUN depth bounds `D(n, m)^{anc}` (Equation (6), `main.tex:335`), the exponential-harmonic
  sum `S_n = ∑_{j=1}^n 2^j / j ≤ 7 · 2^n / n`, `D(n)^{no-anc} = O(2^n / n)` (Equation (7),
  `main.tex:339-351`), and edge consistency at `m = 2n` (`main.tex:353-357`).
- Total OSUN depth bounds `D_{opt}^{anc}(n, m)` (Equation (8), `main.tex:370-376`) and
  `D_{opt}^{no-anc}(n)` (Equation (9), `main.tex:380-386`), proving the exact factor-of-3
  improvement on the `n log₂ m` prefactor, the exact factor-of-2 improvement on the `2^n / m`
  prefactor, strict pointwise dominance over SUN, and prefactor reduction in the no-ancilla
  regime.

## Main definitions

- `Papers.arxiv_2602_06535.dLambda`: representative `Λ`-operator depth `log₂ m + 2^n / m`.
- `Papers.arxiv_2602_06535.sunDepthOf`, `sunLevelBoundAnc`, `sunLevelBoundNoAnc`,
  `sunLevelSmoothBound`, `sunTotalUpperAnc`, `sunTotalUpperNoAnc`: SUN depth-model functions.
- `Papers.arxiv_2602_06535.expHarmonicSum`: the sum `S_n = ∑_{j=1}^n 2^j / j`.
- `Papers.arxiv_2602_06535.osunTotalDepthAnc`, `osunTotalUpperAnc`, `osunTotalDepthNoAnc`:
  OSUN depth-model functions.

## Main results

- `Papers.arxiv_2602_06535.sunLevelSmoothBound_le` (via `two_pow_div_mono`): uniform constant
  bound `D_j^{case}(m) ≤ k (n + 2^n / (n + m))` across `0 ≤ m ≤ 2^n / n` (`main.tex:319-331`).
- `Papers.arxiv_2602_06535.expHarmonicSum_le`: `S_n ≤ 7 · (2^n / n)` (`main.tex:341-349`).
- `Papers.arxiv_2602_06535.sunTotalUpperNoAnc_isBigO` and
  `Papers.arxiv_2602_06535.sunTotalUpperAnc_two_mul_isBigO`: `O(2^n / n)` asymptotics and edge
  consistency at `m = 2n` (`main.tex:351-357`).
- `Papers.arxiv_2602_06535.osunTotalDepthAnc_le`: Equation (8) (`main.tex:374`).
- `Papers.arxiv_2602_06535.osun_strictly_improves_sun_anc`: strict dominance of OSUN over SUN
  with exact factor-of-3 (`n log₂ m`) and factor-of-2 (`2^n / m`) prefactor reductions
  (`main.tex:376, 677`).
- `Papers.arxiv_2602_06535.osunTotalDepthNoAnc_le` and
  `Papers.arxiv_2602_06535.osun_noanc_prefactor_lt`: Equation (9) and no-ancilla prefactor
  improvement (`main.tex:384-386`).
-/

public section

namespace Papers.arxiv_2602_06535

open Finset Filter Asymptotics

/-! ### Section 2.1: Representative `Λ`-depth and SUN depth identities -/

/-- Representative asymptotic upper bound `D_Λ(n, m) = log₂ m + 2^n / m` for a `Λ_n` circuit with
`m` ancillary qubits (`main.tex:186`). -/
@[expose] noncomputable def dLambda (n : ℕ) (m : ℝ) : ℝ :=
  Real.logb 2 m + (2 : ℝ) ^ n / m

/-- Evaluation of `D_Λ(n, m)` at the lower endpoint `m = 2n` (`main.tex:186`):
`D_Λ(n, 2n) = log₂ n + 1 + 2^{n-1} / n`. -/
theorem dLambda_two_mul {n : ℕ} (hn : 1 ≤ n) :
    dLambda n (2 * (n : ℝ)) = Real.logb 2 n + 1 + (2 : ℝ) ^ (n - 1) / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hlog : Real.logb 2 (2 * (n : ℝ)) = Real.logb 2 n + 1 := by
    rw [Real.logb_mul (by norm_num) hn_ne, Real.logb_self_eq_one (by norm_num), add_comm]
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  rw [dLambda, hlog, hpow]
  field_simp [hn_ne]

/-- Overall SUN depth `D(n, m) = ∑_{k=1}^n [3 D_Λ(k, m) + 4] + 1` (`main.tex:190`). -/
@[expose] def sunDepthOf (dL : ℕ → ℝ → ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (3 * dL k m + 4)) + 1

/-- Algebraic simplification `D(n, m) = 3 ∑_{k=1}^n D_Λ(k, m) + 4n + 1` (`main.tex:190`). -/
theorem sunDepthOf_eq (dL : ℕ → ℝ → ℝ) (n : ℕ) (m : ℝ) :
    sunDepthOf dL n m = 3 * (∑ k ∈ Finset.Icc 1 n, dL k m) + 4 * n + 1 := by
  rw [sunDepthOf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
  have hcard : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hcard, nsmul_eq_mul]
  ring

/-! ### Elementary inequalities and geometric sums -/

/-- Geometric sum `∑_{j=1}^n 2^j = 2^{n+1} - 2` (`main.tex:205, 335`). -/
theorem sum_two_pow_Icc_one (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (2 : ℝ) ^ j = (2 : ℝ) ^ (n + 1) - 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hmem, ih]
    ring

/-- Geometric sum `∑_{j=2}^n 2^j = 2^{n+1} - 4` for `n ≥ 1` (`main.tex:372`). -/
theorem sum_two_pow_Icc_two {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 2 n, (2 : ℝ) ^ j = (2 : ℝ) ^ (n + 1) - 4 := by
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  have h1 := sum_two_pow_Icc_one n
  rw [hIcc, Finset.sum_insert hnot] at h1
  linarith

/-- Logarithmic bound `log₂ m ≤ n - log₂ n` for `0 < m ≤ 2^n / n` (`main.tex:194`). -/
theorem logb_two_le_sub_logb {n : ℕ} {m : ℝ} (hn : 1 ≤ n) (hm₀ : 0 < m)
    (hm : m ≤ (2 : ℝ) ^ n / n) :
    Real.logb 2 m ≤ (n : ℝ) - Real.logb 2 n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmono : Real.logb 2 m ≤ Real.logb 2 ((2 : ℝ) ^ n / n) :=
    Real.logb_le_logb_of_le (by norm_num) hm₀ hm
  have hdiv : Real.logb 2 ((2 : ℝ) ^ n / n) = (n : ℝ) - Real.logb 2 n := by
    rw [Real.logb_div (by positivity) (ne_of_gt hn_pos), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  linarith

/-- Logarithmic bound `log₂ m ≤ n` for `1 ≤ n` and `0 < m ≤ 2^n / n` (`main.tex:194, 321`). -/
theorem logb_two_le_self {n : ℕ} {m : ℝ} (hn : 1 ≤ n) (hm₀ : 0 < m)
    (hm : m ≤ (2 : ℝ) ^ n / n) :
    Real.logb 2 m ≤ n := by
  have h1 := logb_two_le_sub_logb hn hm₀ hm
  have hlogn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  linarith

/-- Ratio bound `2^n / m ≤ 2 · (2^n / (m + n))` for `n ≤ m` (`main.tex:198`). -/
theorem two_pow_div_le_two_mul_div_add {n : ℕ} {m : ℝ} (hm₀ : 0 < m) (hm : (n : ℝ) ≤ m) :
    (2 : ℝ) ^ n / m ≤ 2 * ((2 : ℝ) ^ n / (m + n)) := by
  have hmn : 0 < m + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [show 2 * ((2 : ℝ) ^ n / (m + n)) = (2 * (2 : ℝ) ^ n) / (m + n) by ring]
  rw [div_le_div_iff₀ hm₀ hmn]
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  nlinarith

/-- Tighter ratio bound `2^j / m ≤ (3 / 2) · (2^j / (m + n))` for `2n ≤ m` (`main.tex:321`). -/
theorem two_pow_div_le_three_halves_div_add {n j : ℕ} {m : ℝ} (hn : 1 ≤ n)
    (hm : 2 * (n : ℝ) ≤ m) :
    (2 : ℝ) ^ j / m ≤ (3 / 2) * ((2 : ℝ) ^ j / (m + n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hm₀ : 0 < m := by linarith
  have hmn : 0 < m + n := by linarith
  have hrew : (3 / 2) * ((2 : ℝ) ^ j / (m + n)) = (3 * (2 : ℝ) ^ j) / (2 * (m + n)) := by
    field_simp [ne_of_gt hmn]
  rw [hrew, div_le_div_iff₀ hm₀ (by linarith)]
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
  nlinarith

/-- **Formalization Note 2 (counterexample to `main.tex:201`)**:
the literal inequality `2^n / (m + n) ≥ (1 / 2) · (2^n / n)` claimed for `0 ≤ m < 2n` fails when
`n < m < 2n` (here `n = 2`, `m = 3`, giving `4 / 5 < 1`). -/
theorem not_two_pow_div_add_ge_half_of_lt_two_mul :
    ∃ (n : ℕ) (m : ℝ), 1 ≤ n ∧ 0 ≤ m ∧ m < 2 * (n : ℝ) ∧
      (2 : ℝ) ^ n / (m + n) < (1 / 2) * ((2 : ℝ) ^ n / n) := by
  refine ⟨2, 3, by omega, by norm_num, by norm_num, ?_⟩
  norm_num

/-- **Sharp repair of `main.tex:201`**: for `1 ≤ n` and `0 ≤ m < 2n`, we have `m + n < 3n`, hence
`(1 / 3) · (2^n / n) < 2^n / (m + n)`. -/
theorem two_pow_div_add_gt_third {n : ℕ} {m : ℝ} (hn : 1 ≤ n) (hm₀ : 0 ≤ m)
    (hm : m < 2 * (n : ℝ)) :
    (1 / 3) * ((2 : ℝ) ^ n / n) < (2 : ℝ) ^ n / (m + n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmn : 0 < m + n := by linarith
  rw [show (1 / 3) * ((2 : ℝ) ^ n / n) = (2 : ℝ) ^ n / (3 * n) by ring]
  rw [div_lt_div_iff₀ (by linarith) hmn]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  nlinarith

/-- Consequence of the sharp repair of `main.tex:201`:
`2^n / n ≤ 3 · (n + 2^n / (n + m))` for `1 ≤ n` and `0 ≤ m < 2n`, confirming
`O(2^n / n) ⊆ O(n + 2^n / (n + m))`. -/
theorem two_pow_div_le_three_mul_add {n : ℕ} {m : ℝ} (hn : 1 ≤ n) (hm₀ : 0 ≤ m)
    (hm : m < 2 * (n : ℝ)) :
    (2 : ℝ) ^ n / n ≤ 3 * ((n : ℝ) + (2 : ℝ) ^ n / (n + m)) := by
  have h := two_pow_div_add_gt_third hn hm₀ hm
  have hcomm : m + (n : ℝ) = (n : ℝ) + m := add_comm m n
  rw [hcomm] at h
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Section 2.1 summed upper bound (`main.tex:205`): exact evaluation of
`∑_{j=1}^n (log₂ m + 2^j / m) + n`. -/
theorem sum_dLambda_add_eq (n : ℕ) (m : ℝ) :
    (∑ j ∈ Finset.Icc 1 n, (Real.logb 2 m + (2 : ℝ) ^ j / m)) + n =
      n * Real.logb 2 m + ((2 : ℝ) ^ (n + 1) - 2) / m + n := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
  have hcard : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hcard, nsmul_eq_mul, ← Finset.sum_div, sum_two_pow_Icc_one]

/-- Section 2.1 summed bound (`main.tex:205`):
for `1 ≤ n` and `0 < m ≤ 2^n / n`, `∑_{j=1}^n (log₂ m + 2^j / m) + n ≤ 2 n^2 + 2 (2^n / m)`. -/
theorem sum_dLambda_add_le {n : ℕ} {m : ℝ} (hn : 1 ≤ n) (hm₀ : 0 < m)
    (hm : m ≤ (2 : ℝ) ^ n / n) :
    (∑ j ∈ Finset.Icc 1 n, (Real.logb 2 m + (2 : ℝ) ^ j / m)) + n ≤
      2 * (n : ℝ) ^ 2 + 2 * ((2 : ℝ) ^ n / m) := by
  rw [sum_dLambda_add_eq]
  have hlog : Real.logb 2 m ≤ n := logb_two_le_self hn hm₀ hm
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) * Real.logb 2 m ≤ (n : ℝ) ^ 2 := by nlinarith
  have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h3 : ((2 : ℝ) ^ (n + 1) - 2) / m ≤ 2 * ((2 : ℝ) ^ n / m) := by
    rw [show 2 * ((2 : ℝ) ^ n / m) = (2 * (2 : ℝ) ^ n) / m by ring]
    rw [div_le_div_iff_of_pos_right hm₀, pow_succ]
    linarith
  linarith

/-! ### Monotonicity helper lemmas for `2^j / j` and `2^j / (j + m)` -/

private lemma two_pow_ge_add_one (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Monotonicity of `j ↦ 2^j / (j + m)` on `1 ≤ j ≤ n` for any `m ≥ 0` (`main.tex:327`). -/
theorem two_pow_div_add_mono {j n : ℕ} {m : ℝ} (hj : 1 ≤ j) (hjn : j ≤ n) (hm : 0 ≤ m) :
    (2 : ℝ) ^ j / (j + m) ≤ (2 : ℝ) ^ n / (n + m) := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hj hjn))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ j * (2 : ℝ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjn]
  rw [hsplit]
  have hpow_ge : ((n - j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n - j) := by
    exact_mod_cast two_pow_ge_add_one (n - j)
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - j) := by
    have : (1 : ℕ) ≤ 2 ^ (n - j) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  have hnj : (n : ℝ) = (j : ℝ) + ((n - j : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hjn).symm
  have hj_ge1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hmul_j : (n : ℝ) ≤ (2 : ℝ) ^ (n - j) * j := by
    push_cast at hpow_ge
    nlinarith
  have hmul_m : m ≤ (2 : ℝ) ^ (n - j) * m := by nlinarith
  have hpow_j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  nlinarith

/-- Monotonicity of `j ↦ 2^j / j` on `1 ≤ j ≤ n`. -/
theorem two_pow_div_mono {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (2 : ℝ) ^ j / j ≤ (2 : ℝ) ^ n / n := by
  simpa using two_pow_div_add_mono (m := 0) hj hjn le_rfl

/-! ### Section 3.1: SUN Explicit-Constant Model -/

/-- Per-level SUN depth bound in the ancilla regime `2n ≤ m ≤ 2^n / n` (`main.tex:314`):
`3 a log₂ m + 3 b (2^j / m) + c`. -/
@[expose] noncomputable def sunLevelBoundAnc (a b c : ℝ) (j : ℕ) (m : ℝ) : ℝ :=
  3 * a * Real.logb 2 m + 3 * b * ((2 : ℝ) ^ j / m) + c

/-- Per-level SUN depth bound in the no-ancilla regime `0 ≤ m < 2n` (`main.tex:315`):
`3 d (2^j / j) + c`. -/
@[expose] noncomputable def sunLevelBoundNoAnc (d c : ℝ) (j : ℕ) : ℝ :=
  3 * d * ((2 : ℝ) ^ j / j) + c

/-- Piecewise smooth per-level SUN depth bound across `m ≥ 0` (`main.tex:312-317`). -/
@[expose] noncomputable def sunLevelSmoothBound (a b c d : ℝ) (n j : ℕ) (m : ℝ) : ℝ :=
  if 2 * (n : ℝ) ≤ m then sunLevelBoundAnc a b c j m else sunLevelBoundNoAnc d c j

/-- **Formalization Note 3a (counterexample to the intermediate constant `k₁` in
`main.tex:323-324`)**: taking `k₁ = max {3a, 9b/2, c}` fails for the claimed inequality
`3 a n + (9b/2) (2^j / (m + n)) + c ≤ k₁ (n + 2^n / (m + n))` at EVERY `n` and `m` when
`a = 1`, `b = 2/3`, `c = 3`, `j = n` (the additive `+ c` is not absorbed into
`max {3a, c} · n`). -/
theorem not_sunLevelAnc_intermediate_le_max_three (n : ℕ) (m : ℝ) :
    let a : ℝ := 1
    let b : ℝ := 2 / 3
    let c : ℝ := 3
    let k₁ : ℝ := max (3 * a) (max (9 * b / 2) c)
    k₁ * ((n : ℝ) + (2 : ℝ) ^ n / (m + n)) <
      3 * a * n + (9 * b / 2) * ((2 : ℝ) ^ n / (m + n)) + c := by
  dsimp only
  have hk₁ : max (3 * (1 : ℝ)) (max (9 * (2 / 3 : ℝ) / 2) 3) = 3 := by norm_num
  rw [hk₁]
  linarith

/-- **Formalization Note 3b (counterexample to `sunLevelBoundAnc` with `k₁ = max {3a, 9b/2, c}`
in `main.tex:323-324`)**: even the end-to-end inequality
`sunLevelBoundAnc a b c j m ≤ max {3a, 9b/2, c} · (n + 2^n / (m + n))` fails inside the valid
domain `2n ≤ m ≤ 2^n / n` (here `n = 1`, `j = 1`, `m = 2`, `a = 1`, `b = 1`, `c = 9/2`). -/
theorem not_sunLevelBoundAnc_le_max_three :
    ∃ (a b c : ℝ) (n j : ℕ) (m : ℝ),
      0 < a ∧ 0 < b ∧ 0 < c ∧ 1 ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧
      2 * (n : ℝ) ≤ m ∧ m ≤ (2 : ℝ) ^ n / n ∧
      max (3 * a) (max (9 * b / 2) c) * ((n : ℝ) + (2 : ℝ) ^ n / (m + n)) <
        sunLevelBoundAnc a b c j m := by
  refine ⟨1, 1, 9 / 2, 1, 1, 2, by norm_num, by norm_num, by norm_num,
    le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, ?_⟩
  rw [sunLevelBoundAnc]
  have hlog : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  rw [hlog]
  norm_num

/-- **Sharp repair of `main.tex:321-324` (item a)**: for `a, b > 0`, `c ≥ 0`, `1 ≤ n`,
`1 ≤ j ≤ n`, `2n ≤ m ≤ 2^n / n`, and any `k₁ ≥ max (3a + c) (9b / 2)`,
`sunLevelBoundAnc a b c j m ≤ 3 a n + (9b/2) (2^j / (m + n)) + c ≤ k₁ (n + 2^n / (m + n))`. -/
theorem sunLevelBoundAnc_le {a b c k₁ : ℝ} {n j : ℕ} {m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hn : 1 ≤ n) (hjn : j ≤ n) (hm₁ : 2 * (n : ℝ) ≤ m) (hm₂ : m ≤ (2 : ℝ) ^ n / n)
    (hk₁ : max (3 * a + c) (9 * b / 2) ≤ k₁) :
    sunLevelBoundAnc a b c j m ≤ k₁ * ((n : ℝ) + (2 : ℝ) ^ n / (m + n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm₀ : 0 < m := by linarith
  have hmn : 0 < m + n := by linarith
  have hlog : Real.logb 2 m ≤ n := logb_two_le_self hn hm₀ hm₂
  have hfrac : (2 : ℝ) ^ j / m ≤ (3 / 2) * ((2 : ℝ) ^ j / (m + n)) :=
    two_pow_div_le_three_halves_div_add hn hm₁
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hjn
  have hfrac_n : (2 : ℝ) ^ j / (m + n) ≤ (2 : ℝ) ^ n / (m + n) :=
    div_le_div_of_nonneg_right hpow (le_of_lt hmn)
  have hstep1 :
      sunLevelBoundAnc a b c j m ≤
        3 * a * n + (9 * b / 2) * ((2 : ℝ) ^ n / (m + n)) + c := by
    rw [sunLevelBoundAnc]
    nlinarith
  have hk1_a : 3 * a + c ≤ k₁ := le_trans (le_max_left _ _) hk₁
  have hk1_b : 9 * b / 2 ≤ k₁ := le_trans (le_max_right _ _) hk₁
  have hterm_n : 3 * a * n + c ≤ k₁ * n := by nlinarith
  have hterm_exp : (9 * b / 2) * ((2 : ℝ) ^ n / (m + n)) ≤ k₁ * ((2 : ℝ) ^ n / (m + n)) := by
    have hnn : 0 ≤ (2 : ℝ) ^ n / (m + n) := by positivity
    nlinarith
  linarith

/-- Intermediate inequality of item b) (`main.tex:325-327`):
for `1 ≤ j ≤ n` and `0 ≤ m < 2n`, `2^j / j ≤ (2n / j + 1) · (2^j / (j + m))`. -/
theorem two_pow_div_le_factor_mul_div_add {n j : ℕ} {m : ℝ} (hj : 1 ≤ j)
    (hm₀ : 0 ≤ m) (hm : m < 2 * (n : ℝ)) :
    (2 : ℝ) ^ j / j ≤ (2 * (n : ℝ) / j + 1) * ((2 : ℝ) ^ j / (j + m)) := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
  have hjm : 0 < (j : ℝ) + m := by linarith
  have hpow : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hrewrite :
      (2 * (n : ℝ) / j + 1) * ((2 : ℝ) ^ j / (j + m)) =
        ((2 * (n : ℝ) + j) * (2 : ℝ) ^ j) / (j * (j + m)) := by
    field_simp [ne_of_gt hj_pos, ne_of_gt hjm]
  rw [hrewrite, div_le_div_iff₀ hj_pos (by positivity)]
  have hprod : (0 : ℝ) < (2 : ℝ) ^ j * j := by positivity
  nlinarith

/-- **Formalization Note 4 (counterexample to `k₂` in `main.tex:327-329`)**:
(1) the claimed formula `k₂ = max {3d(2n/j + 1), c}` fails the intermediate inequality
`3d(2n/j + 1)(n + 2^n / (n + m)) + c ≤ k₂ (n + 2^n / (n + m))` when `c = 3d(2n/j + 1) > 0`;
(2) moreover, at `j = 1`, `3d(2n/j + 1) = 3d(2n + 1)` is unbounded as `n → ∞`, so it is not an
`n`-independent constant. -/
theorem not_sunLevelNoAnc_k2_valid :
    (∀ d : ℝ, 0 < d → ∀ n j : ℕ, 1 ≤ n → 1 ≤ j → ∀ m : ℝ, 0 ≤ m →
      let c : ℝ := 3 * d * (2 * (n : ℝ) / j + 1)
      let k₂ : ℝ := max (3 * d * (2 * (n : ℝ) / j + 1)) c
      k₂ * ((n : ℝ) + (2 : ℝ) ^ n / (n + m)) <
        3 * d * (2 * (n : ℝ) / j + 1) * ((n : ℝ) + (2 : ℝ) ^ n / (n + m)) + c) ∧
    (∀ d : ℝ, 0 < d → ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧ M < 3 * d * (2 * (n : ℝ) / (1 : ℕ) + 1)) := by
  constructor
  · intro d hd n j hn hj m _
    dsimp only
    rw [max_self]
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hpos : 0 < 3 * d * (2 * (n : ℝ) / j + 1) := by positivity
    linarith
  · intro d hd M
    obtain ⟨N, hN⟩ := exists_nat_gt (M / (6 * d))
    refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    have h6d : 0 < 6 * d := by linarith
    have hM : M < 6 * d * N := by
      have := (div_lt_iff₀ h6d).mp hN
      linarith
    push_cast
    rw [div_one]
    nlinarith

/-- **Sharp uniform repair of `main.tex:325-330` (item b)**:
for `d > 0`, `c ≥ 0`, `1 ≤ n`, `1 ≤ j ≤ n`, `0 ≤ m < 2n`, and ANY `n, j, m`-independent constant
`k₂ ≥ max (9 d) c`, we have `sunLevelBoundNoAnc d c j ≤ k₂ (n + 2^n / (n + m))`. -/
theorem sunLevelBoundNoAnc_le {d c k₂ : ℝ} {n j : ℕ} {m : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hj : 1 ≤ j) (hjn : j ≤ n) (hm₀ : 0 ≤ m)
    (hm : m < 2 * (n : ℝ)) (hk₂ : max (9 * d) c ≤ k₂) :
    sunLevelBoundNoAnc d c j ≤ k₂ * ((n : ℝ) + (2 : ℝ) ^ n / (n + m)) := by
  have hn : 1 ≤ n := le_trans hj hjn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmono : (2 : ℝ) ^ j / j ≤ (2 : ℝ) ^ n / n := two_pow_div_mono hj hjn
  have hthird := two_pow_div_add_gt_third hn hm₀ hm
  have hcomm : m + (n : ℝ) = (n : ℝ) + m := add_comm m n
  rw [hcomm] at hthird
  have hfrac : (2 : ℝ) ^ j / j ≤ 3 * ((2 : ℝ) ^ n / (n + m)) := by linarith
  have hk2_d : 9 * d ≤ k₂ := le_trans (le_max_left _ _) hk₂
  have hk2_c : c ≤ k₂ := le_trans (le_max_right _ _) hk₂
  have hnn : 0 ≤ (2 : ℝ) ^ n / (n + m) := by positivity
  rw [sunLevelBoundNoAnc]
  nlinarith

/-- **Unified smooth per-level SUN bound (`main.tex:319, 331`)**:
taking the `n, j, m`-independent constant `k = max (max (3a + c) (9b / 2)) (max (9d) c)`,
`sunLevelSmoothBound a b c d n j m ≤ k (n + 2^n / (n + m))` for every `1 ≤ n`, `1 ≤ j ≤ n`, and
`0 ≤ m ≤ 2^n / n`. -/
theorem sunLevelSmoothBound_le {a b c d : ℝ} {n j : ℕ} {m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d)
    (hj : 1 ≤ j) (hjn : j ≤ n) (hm₀ : 0 ≤ m) (hm₂ : m ≤ (2 : ℝ) ^ n / n) :
    sunLevelSmoothBound a b c d n j m ≤
      max (max (3 * a + c) (9 * b / 2)) (max (9 * d) c) *
        ((n : ℝ) + (2 : ℝ) ^ n / (n + m)) := by
  rw [sunLevelSmoothBound]
  split_ifs with hm
  · have hcomm : m + (n : ℝ) = (n : ℝ) + m := add_comm m n
    rw [← hcomm]
    exact sunLevelBoundAnc_le ha hb hc (le_trans hj hjn) hjn hm hm₂ (le_max_left _ _)
  · push Not at hm
    exact sunLevelBoundNoAnc_le hd hc hj hjn hm₀ hm (le_max_right _ _)

/-! ### Section 3.1: SUN Total Depth (Ancilla and No-Ancilla Regimes) and Edge Consistency -/

/-- Exact closed-form SUN total-depth upper bound in the ancilla regime (`eqn:D_anc`,
`main.tex:335`): `3 a n log₂ m + (3b / m)(2^{n+1} - 2) + c n`. -/
@[expose] noncomputable def sunTotalUpperAnc (a b c : ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  3 * a * n * Real.logb 2 m + (3 * b / m) * ((2 : ℝ) ^ (n + 1) - 2) + c * n

/-- **Equation (6) (`eqn:D_anc`, `main.tex:335`)**: summing the per-level SUN ancilla bounds
over `j = 1, …, n` gives `3 a n log₂ m + (3b / m)(2^{n+1} - 2) + c n`. -/
theorem sum_sunLevelBoundAnc_eq (a b c : ℝ) (n : ℕ) (m : ℝ) :
    ∑ j ∈ Finset.Icc 1 n, sunLevelBoundAnc a b c j m = sunTotalUpperAnc a b c n m := by
  simp only [sunLevelBoundAnc]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcard : (Finset.Icc 1 n).card = n := by
    rw [Nat.card_Icc]; exact Nat.add_sub_cancel n 1
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_div, sum_two_pow_Icc_one, sunTotalUpperAnc]
  ring

/-- Quadratic-plus-exponential bound for `D(n, m)^{anc}` (`eqn:D_anc`, `main.tex:335`):
on `2n ≤ m ≤ 2^n / n`, `sunTotalUpperAnc a b c n m ≤ (3a + c) n^2 + 6b (2^n / m)`. -/
theorem sunTotalUpperAnc_le_quad_exp {a b c : ℝ} {n : ℕ} {m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hn : 1 ≤ n)
    (hm₀ : 0 < m) (hm₂ : m ≤ (2 : ℝ) ^ n / n) :
    sunTotalUpperAnc a b c n m ≤ (3 * a + c) * (n : ℝ) ^ 2 + 6 * b * ((2 : ℝ) ^ n / m) := by
  rw [sunTotalUpperAnc]
  have hlog : Real.logb 2 m ≤ n := logb_two_le_self hn hm₀ hm₂
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3an : 0 ≤ 3 * a * n := by positivity
  have h1 : 3 * a * n * Real.logb 2 m ≤ 3 * a * (n : ℝ) ^ 2 := by
    calc 3 * a * n * Real.logb 2 m ≤ 3 * a * n * n := mul_le_mul_of_nonneg_left hlog h3an
      _ = 3 * a * (n : ℝ) ^ 2 := by ring
  have h2 : c * n ≤ c * (n : ℝ) ^ 2 := by
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hnsq hc
  have h3 : (3 * b / m) * ((2 : ℝ) ^ (n + 1) - 2) ≤ 6 * b * ((2 : ℝ) ^ n / m) := by
    have hbm : 0 < 3 * b / m := by positivity
    have hpow : (2 : ℝ) ^ (n + 1) - 2 ≤ 2 * (2 : ℝ) ^ n := by rw [pow_succ]; linarith
    calc (3 * b / m) * ((2 : ℝ) ^ (n + 1) - 2)
        ≤ (3 * b / m) * (2 * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hpow (le_of_lt hbm)
      _ = 6 * b * ((2 : ℝ) ^ n / m) := by ring
  linarith

/-- The exponential-harmonic sum `S_n := ∑_{j=1}^n 2^j / j` (`main.tex:341`). -/
@[expose] noncomputable def expHarmonicSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (2 : ℝ) ^ j / j

/-- Splitting `S_n` at `⌊n / 2⌋` (`main.tex:341`). -/
theorem expHarmonicSum_split (n : ℕ) :
    expHarmonicSum n =
      (∑ j ∈ Finset.Icc 1 (n / 2), (2 : ℝ) ^ j / j) +
        (∑ j ∈ Finset.Icc (n / 2 + 1) n, (2 : ℝ) ^ j / j) := by
  rw [expHarmonicSum, ← Finset.sum_union]
  · congr 1
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega

/-- Lower-half bound on `S_n` (`main.tex:343`):
`∑_{j=1}^{⌊n/2⌋} 2^j / j ≤ ∑_{j=1}^{⌊n/2⌋} 2^j ≤ 2^{n/2 + 1}`. -/
theorem expHarmonicSum_lower_half_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (n / 2), (2 : ℝ) ^ j / j ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) := by
  have h1 : ∑ j ∈ Finset.Icc 1 (n / 2), (2 : ℝ) ^ j / j ≤
      ∑ j ∈ Finset.Icc 1 (n / 2), (2 : ℝ) ^ j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    exact div_le_self (by positivity) hj1
  have h2 : ∑ j ∈ Finset.Icc 1 (n / 2), (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (n / 2 + 1) := by
    rw [sum_two_pow_Icc_one]; linarith
  have h3 : ((2 : ℝ) ^ (n / 2 + 1) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hdiv : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have hmul : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have hmul' : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmul
      linarith
    push_cast
    linarith
  linarith

/-- Upper-half bound on `S_n` (`main.tex:347`):
`∑_{j=⌊n/2⌋+1}^n 2^j / j ≤ (2 / n) · 2^{n+1}`. -/
theorem expHarmonicSum_upper_half_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc (n / 2 + 1) n, (2 : ℝ) ^ j / j ≤ (2 / (n : ℝ)) * (2 : ℝ) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h1 : ∑ j ∈ Finset.Icc (n / 2 + 1) n, (2 : ℝ) ^ j / j ≤
      ∑ j ∈ Finset.Icc (n / 2 + 1) n, (2 / (n : ℝ)) * (2 : ℝ) ^ j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lo : n / 2 + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_gt : (n : ℝ) < 2 * (j : ℝ) := by
      have : n < 2 * j := by omega
      exact_mod_cast this
    have hj_pos : (0 : ℝ) < j := by linarith
    rw [show (2 / (n : ℝ)) * (2 : ℝ) ^ j = (2 * (2 : ℝ) ^ j) / n by ring]
    rw [div_le_div_iff₀ hj_pos hn_pos]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    nlinarith
  have h2 : ∑ j ∈ Finset.Icc (n / 2 + 1) n, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (n + 1) := by
    have hsub : Finset.Icc (n / 2 + 1) n ⊆ Finset.Icc 1 n := by
      intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun (k : ℕ) _ _ =>
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k
    rw [sum_two_pow_Icc_one] at hle
    linarith
  rw [← Finset.mul_sum] at h1
  have h2n_nn : 0 ≤ 2 / (n : ℝ) := by positivity
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 h2n_nn)

/-- Combined split bound `S_n ≤ 2^{n/2 + 1} + (4 / n) 2^n` (`main.tex:349`). -/
theorem expHarmonicSum_le_split_bound {n : ℕ} (hn : 1 ≤ n) :
    expHarmonicSum n ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) + (4 / (n : ℝ)) * (2 : ℝ) ^ n := by
  rw [expHarmonicSum_split]
  have hlo := expHarmonicSum_lower_half_le n
  have hhi := expHarmonicSum_upper_half_le hn
  have hsimp : (2 / (n : ℝ)) * (2 : ℝ) ^ (n + 1) = (4 / (n : ℝ)) * (2 : ℝ) ^ n := by
    rw [pow_succ]; ring
  linarith

private lemma nat_sq_le_two_pow_of_four_le {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hlin _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma two_pow_half_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) / 2 + 1) ≤ 3 * ((2 : ℝ) ^ n / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hsplit_lhs : (2 : ℝ) ^ ((n : ℝ) / 2 + 1) = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  have hsplit_rhs : (2 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
  rw [hsplit_lhs, show 3 * ((2 : ℝ) ^ n / n) = (3 * (2 : ℝ) ^ n) / n by ring, le_div_iff₀' hn_pos]
  -- Goal: n * (2 * 2^(n/2)) ≤ 3 * 2^n, equivalent to 2n ≤ 3 * 2^(n/2)
  have hsq : (2 * (n : ℝ)) ^ 2 ≤ (3 * (2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by
    have hrhs : (3 * (2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = 9 * (2 : ℝ) ^ n := by
      rw [mul_pow, sq, hsplit_rhs]; ring
    rw [hrhs]
    have hnat : 4 * n ^ 2 ≤ 9 * 2 ^ n := by
      by_cases h4 : 4 ≤ n
      · have hle := nat_sq_le_two_pow_of_four_le h4
        omega
      · interval_cases n <;> norm_num
    have hreal : (4 * n ^ 2 : ℝ) ≤ 9 * (2 : ℝ) ^ n := by exact_mod_cast hnat
    linarith
  have hlin : 2 * (n : ℝ) ≤ 3 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    nlinarith [sq_nonneg (3 * (2 : ℝ) ^ ((n : ℝ) / 2) - 2 * (n : ℝ))]
  rw [hsplit_rhs]
  nlinarith

/-- **Explicit constant bound on `S_n` (`main.tex:349`)**:
`S_n ≤ 7 · (2^n / n)` for every `n ≥ 1` (instantiating `k₃ = 7`). -/
theorem expHarmonicSum_le {n : ℕ} (hn : 1 ≤ n) :
    expHarmonicSum n ≤ 7 * ((2 : ℝ) ^ n / n) := by
  have h1 := expHarmonicSum_le_split_bound hn
  have h2 := two_pow_half_add_one_le hn
  have h3 : (4 / (n : ℝ)) * (2 : ℝ) ^ n = 4 * ((2 : ℝ) ^ n / n) := by ring
  linarith

/-- Lower bound `2^n / n ≤ S_n` for every `n ≥ 1` (the `j = n` summand is nonnegative). -/
theorem expHarmonicSum_ge_main_term {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / n ≤ expHarmonicSum n := by
  rw [expHarmonicSum]
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  exact Finset.single_le_sum (f := fun j : ℕ => (2 : ℝ) ^ j / (j : ℝ))
    (fun j _ => div_nonneg (by positivity) (Nat.cast_nonneg j)) hmem

/-- Total SUN depth upper bound in the no-ancilla regime (`main.tex:339`):
`∑_{j=1}^n D_j^{no-anc}`. -/
@[expose] noncomputable def sunTotalUpperNoAnc (d c : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, sunLevelBoundNoAnc d c j

/-- Exact formula `sunTotalUpperNoAnc d c n = 3 d S_n + c n` (`main.tex:339`). -/
theorem sunTotalUpperNoAnc_eq (d c : ℝ) (n : ℕ) :
    sunTotalUpperNoAnc d c n = 3 * d * expHarmonicSum n + c * n := by
  simp only [sunTotalUpperNoAnc, sunLevelBoundNoAnc, expHarmonicSum]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
  have hcard : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hcard, nsmul_eq_mul]
  ring

private lemma nat_le_nine_eighths_two_pow_div {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ (9 / 8) * ((2 : ℝ) ^ n / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [show (9 / 8) * ((2 : ℝ) ^ n / n) = (9 * (2 : ℝ) ^ n) / (8 * n) by ring]
  rw [le_div_iff₀ (by linarith)]
  have hnat : 8 * n ^ 2 ≤ 9 * 2 ^ n := by
    by_cases h4 : 4 ≤ n
    · have := nat_sq_le_two_pow_of_four_le h4; omega
    · interval_cases n <;> norm_num
  have hreal : (8 * (n : ℝ) ^ 2) ≤ 9 * (2 : ℝ) ^ n := by exact_mod_cast hnat
  nlinarith

/-- **Equation (7) (`eqn:D_noanc`, `main.tex:351`)**:
`D(n)^{no-anc} ≤ 21 d (2^n / n) + c n ≤ (21 d + (9 / 8) c) (2^n / n)` for all `n ≥ 1`. -/
theorem sunTotalUpperNoAnc_le {d c : ℝ} {n : ℕ} (hd : 0 < d) (hc : 0 ≤ c) (hn : 1 ≤ n) :
    sunTotalUpperNoAnc d c n ≤ (21 * d + (9 / 8) * c) * ((2 : ℝ) ^ n / n) := by
  rw [sunTotalUpperNoAnc_eq]
  have hS := expHarmonicSum_le hn
  have hlin := nat_le_nine_eighths_two_pow_div hn
  nlinarith

/-- Asymptotic complexity `D(n)^{no-anc} = O(2^n / n)` (`eqn:D_noanc`, `main.tex:351`). -/
theorem sunTotalUpperNoAnc_isBigO {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) :
    (fun n : ℕ => sunTotalUpperNoAnc d c n) =O[atTop] (fun n : ℕ => (2 : ℝ) ^ n / n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨21 * d + (9 / 8) * c, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnn_lhs : 0 ≤ sunTotalUpperNoAnc d c n := by
    rw [sunTotalUpperNoAnc_eq]
    have hS_nn : 0 ≤ expHarmonicSum n := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hnn_rhs : 0 ≤ (2 : ℝ) ^ n / n := by positivity
  rw [Real.norm_of_nonneg hnn_lhs, Real.norm_of_nonneg hnn_rhs]
  exact sunTotalUpperNoAnc_le hd hc hn

/-- **Edge consistency identity at `m = 2n` (`main.tex:355`)**:
`D(n, 2n)^{anc} = 3 a n log₂ n + (3b / n) 2^n + (3a + c) n - 3b / n`. -/
theorem sunTotalUpperAnc_two_mul_eq (a b c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    sunTotalUpperAnc a b c n (2 * (n : ℝ)) =
      3 * a * n * Real.logb 2 n + (3 * b / n) * (2 : ℝ) ^ n + (3 * a + c) * n - 3 * b / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hlog : Real.logb 2 (2 * (n : ℝ)) = Real.logb 2 n + 1 := by
    rw [Real.logb_mul (by norm_num) hn_ne, Real.logb_self_eq_one (by norm_num), add_comm]
  rw [sunTotalUpperAnc, hlog, pow_succ]
  field_simp [hn_ne]
  ring

private lemma logb_two_le_id {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 n ≤ n := by
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmono : Real.logb 2 n ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
    Real.logb_le_logb_of_le (by norm_num) hn_pos h1
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hmono
  exact hmono

private lemma nat_cube_le_two_pow {n : ℕ} (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hdom : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
    calc (k + 1) ^ 3 = k ^ 3 + (3 * k ^ 2 + 3 * k + 1) := by ring
      _ ≤ k ^ 3 + k ^ 3 := Nat.add_le_add_left hdom _
      _ = 2 * k ^ 3 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma nat_mul_logb_two_le_two_pow_div {n : ℕ} (hn : 10 ≤ n) :
    (n : ℝ) * Real.logb 2 n ≤ (2 : ℝ) ^ n / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.logb 2 n ≤ n := logb_two_le_id (by omega)
  have hcube' : ((n : ℝ) ^ 3) ≤ (2 : ℝ) ^ n := by exact_mod_cast nat_cube_le_two_pow hn
  rw [le_div_iff₀ hn_pos]
  have hnn : (0 : ℝ) ≤ (n : ℝ) * n := by positivity
  calc (n : ℝ) * Real.logb 2 n * n = (n * n) * Real.logb 2 n := by ring
    _ ≤ (n * n) * n := mul_le_mul_of_nonneg_left hlog hnn
    _ = (n : ℝ) ^ 3 := by ring
    _ ≤ (2 : ℝ) ^ n := hcube'

/-- **Edge consistency at `m = 2n` (`main.tex:355-357`)**:
`D(n, 2n)^{anc} = O(2^n / n)`, matching the no-ancilla regime without jumps. -/
theorem sunTotalUpperAnc_two_mul_isBigO {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (fun n : ℕ => sunTotalUpperAnc a b c n (2 * (n : ℝ))) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ n / n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 * a + 3 * b + (9 / 8) * (3 * a + c), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 10] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [sunTotalUpperAnc_two_mul_eq a b c hn1]
  have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  have hnn_lhs : 0 ≤ 3 * a * n * Real.logb 2 n + (3 * b / n) * (2 : ℝ) ^ n +
      (3 * a + c) * n - 3 * b / n := by
    have hdiff : 0 ≤ (3 * b / n) * ((2 : ℝ) ^ n - 1) :=
      mul_nonneg (by positivity) (by linarith)
    have h1 : 0 ≤ 3 * a * n * Real.logb 2 n := by positivity
    have h2 : 0 ≤ (3 * a + c) * n := by positivity
    linarith
  have hnn_rhs : 0 ≤ (2 : ℝ) ^ n / n := by positivity
  rw [Real.norm_of_nonneg hnn_lhs, Real.norm_of_nonneg hnn_rhs]
  have hmlog := nat_mul_logb_two_le_two_pow_div hn
  have hlin := nat_le_nine_eighths_two_pow_div hn1
  have h3bn : 0 ≤ 3 * b / n := by positivity
  have hre : (3 * b / n) * (2 : ℝ) ^ n = 3 * b * ((2 : ℝ) ^ n / n) := by ring
  nlinarith

/-! ### Section 3.1: OSUN Explicit-Constant Model and Improvement over SUN -/

/-- Total OSUN circuit depth in the ancilla regime (`main.tex:370`):
`D_{opt}^{anc}(n, m) = c₀ + ∑_{j=2}^n [D_Λ^{anc}(j, m) + c₁] + D_Λ^{anc}(n, m) + c₃`. -/
@[expose] def osunTotalDepthAnc (dL : ℕ → ℝ → ℝ) (c₀ c₁ c₃ : ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  c₀ + (∑ j ∈ Finset.Icc 2 n, (dL j m + c₁)) + dL n m + c₃

/-- Closed-form OSUN explicit-constant upper bound in the ancilla regime (`eqn:D_anc_opt`,
`main.tex:374`): `a n log₂ m + (b / m)(3 · 2^n - 4) + c₁ n + (c₀ - c₁ + c₃)`. -/
@[expose] noncomputable def osunTotalUpperAnc (a b c₀ c₁ c₃ : ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  a * n * Real.logb 2 m + (b / m) * (3 * (2 : ℝ) ^ n - 4) + c₁ * n + (c₀ - c₁ + c₃)

/-- **Equation (8) (`eqn:D_anc_opt`, `main.tex:374`)**:
if `D_Λ^{anc}(j, m) ≤ a log₂ m + b (2^j / m)` for all `1 ≤ j ≤ n` and `n ≥ 1`, then
`D_{opt}^{anc}(n, m) ≤ a n log₂ m + (b / m)(3 · 2^n - 4) + c₁ n + (c₀ - c₁ + c₃)`. -/
theorem osunTotalDepthAnc_le {dL : ℕ → ℝ → ℝ} {a b c₀ c₁ c₃ : ℝ} {n : ℕ} {m : ℝ}
    (hn : 1 ≤ n)
    (hdL : ∀ j ∈ Finset.Icc 1 n, dL j m ≤ a * Real.logb 2 m + b * ((2 : ℝ) ^ j / m)) :
    osunTotalDepthAnc dL c₀ c₁ c₃ n m ≤ osunTotalUpperAnc a b c₀ c₁ c₃ n m := by
  rw [osunTotalDepthAnc, osunTotalUpperAnc]
  have hsum_le :
      ∑ j ∈ Finset.Icc 2 n, (dL j m + c₁) ≤
        ∑ j ∈ Finset.Icc 2 n, (a * Real.logb 2 m + b * ((2 : ℝ) ^ j / m) + c₁) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ∈ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    linarith [hdL j hj']
  have hn_le : dL n m ≤ a * Real.logb 2 m + b * ((2 : ℝ) ^ n / m) :=
    hdL n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hcard : (Finset.Icc 2 n).card = n - 1 := by
    rw [Nat.card_Icc]; omega
  have hcard_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hsum_eval :
      ∑ j ∈ Finset.Icc 2 n, (a * Real.logb 2 m + b * ((2 : ℝ) ^ j / m) + c₁) =
        ((n : ℝ) - 1) * (a * Real.logb 2 m) + (b / m) * ((2 : ℝ) ^ (n + 1) - 4) +
          ((n : ℝ) - 1) * c₁ := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      hcard, nsmul_eq_mul, nsmul_eq_mul, hcard_cast, ← Finset.mul_sum, ← Finset.sum_div,
      sum_two_pow_Icc_two hn]
    ring
  rw [hsum_eval] at hsum_le
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
  linarith [show (b / m) * ((2 : ℝ) ^ (n + 1) - 4) + b * ((2 : ℝ) ^ n / m) =
      (b / m) * (3 * (2 : ℝ) ^ n - 4) by rw [hpow]; ring]

/-- Same asymptotic complexity class `O(n^2 + 2^n / m)` for OSUN on `2n ≤ m ≤ 2^n / n`
(`main.tex:376`). -/
theorem osunTotalUpperAnc_le_quad_exp {a b c₀ c₁ c₃ : ℝ} {n : ℕ} {m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc₁ : 0 ≤ c₁) (hn : 1 ≤ n)
    (hm₀ : 0 < m) (hm₂ : m ≤ (2 : ℝ) ^ n / n) :
    osunTotalUpperAnc a b c₀ c₁ c₃ n m ≤
      (a + c₁ + |c₀ - c₁ + c₃|) * (n : ℝ) ^ 2 + 3 * b * ((2 : ℝ) ^ n / m) := by
  rw [osunTotalUpperAnc]
  have hlog : Real.logb 2 m ≤ n := logb_two_le_self hn hm₀ hm₂
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1 : a * n * Real.logb 2 m ≤ a * (n : ℝ) ^ 2 := by
    have han : 0 ≤ a * n := by positivity
    calc a * n * Real.logb 2 m ≤ a * n * n := mul_le_mul_of_nonneg_left hlog han
      _ = a * (n : ℝ) ^ 2 := by ring
  have h2 : c₁ * n ≤ c₁ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hnsq hc₁
  have h3 : c₀ - c₁ + c₃ ≤ |c₀ - c₁ + c₃| * (n : ℝ) ^ 2 := by
    have habs : c₀ - c₁ + c₃ ≤ |c₀ - c₁ + c₃| := le_abs_self _
    have hnn : 0 ≤ |c₀ - c₁ + c₃| := abs_nonneg _
    have h1le : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1le hnn
    linarith
  have h4 : (b / m) * (3 * (2 : ℝ) ^ n - 4) ≤ 3 * b * ((2 : ℝ) ^ n / m) := by
    have hbm : 0 < b / m := by positivity
    have hsub : 3 * (2 : ℝ) ^ n - 4 ≤ 3 * (2 : ℝ) ^ n := by linarith
    calc (b / m) * (3 * (2 : ℝ) ^ n - 4)
        ≤ (b / m) * (3 * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hsub (le_of_lt hbm)
      _ = 3 * b * ((2 : ℝ) ^ n / m) := by ring
  linarith

/-- Exact difference between SUN (`eqn:D_anc`) and OSUN (`eqn:D_anc_opt`) upper bounds
(`main.tex:376`):
`B_{SUN} - B_{OSUN} = 2 a n log₂ m + (b / m)(3 · 2^n - 2) + (c - c₁) n - (c₀ - c₁ + c₃)`. -/
theorem sun_sub_osun_anc_eq (a b c c₀ c₁ c₃ : ℝ) (n : ℕ) (m : ℝ) :
    sunTotalUpperAnc a b c n m - osunTotalUpperAnc a b c₀ c₁ c₃ n m =
      2 * a * n * Real.logb 2 m + (b / m) * (3 * (2 : ℝ) ^ n - 2) +
        (c - c₁) * n - (c₀ - c₁ + c₃) := by
  rw [sunTotalUpperAnc, osunTotalUpperAnc, pow_succ]
  ring

/-- **Strict pointwise dominance of OSUN over SUN** (`main.tex:376, 677`):
for the paper's single-qubit layer costs (`c = 5` for SUN, `c₀ = 2, c₁ = 2, c₃ ≤ 1` for OSUN) and
any `a, b > 0`, `n ≥ 1`, `m ≥ 1`, the OSUN explicit upper bound is strictly smaller than the SUN
upper bound, with leading prefactor reductions of factor `3` on `n log₂ m` (`3a` vs `a`) and
factor `2` on `2^n / m` (`6b` vs `3b`). -/
theorem osun_strictly_improves_sun_anc {a b c₃ : ℝ} {n : ℕ} {m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc₃ : c₃ ≤ 1) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    osunTotalUpperAnc a b 2 2 c₃ n m < sunTotalUpperAnc a b 5 n m := by
  have hdiff := sun_sub_osun_anc_eq a b 5 2 2 c₃ n m
  have hlog : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) hm
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  have hm_pos : 0 < m := by linarith
  have hterm1 : 0 ≤ 2 * a * n * Real.logb 2 m := by positivity
  have hterm2 : 0 < (b / m) * (3 * (2 : ℝ) ^ n - 2) :=
    mul_pos (div_pos hb hm_pos) (by linarith)
  linarith

/-- Total OSUN circuit depth in the no-ancilla regime (`main.tex:380`):
`D_{opt}^{no-anc}(n) = c₀ + ∑_{j=2}^n [D_Λ^{no-anc}(j) + c₁] + D_Λ^{no-anc}(n) + c₃`. -/
@[expose] def osunTotalDepthNoAnc (dL : ℕ → ℝ) (c₀ c₁ c₃ : ℝ) (n : ℕ) : ℝ :=
  c₀ + (∑ j ∈ Finset.Icc 2 n, (dL j + c₁)) + dL n + c₃

/-- **Equation (9) (`eqn:D_noanc_opt`, `main.tex:384`)**:
for `n ≥ 1`, `d > 0`, if `D_Λ^{no-anc}(j) ≤ d (2^j / j)` for `1 ≤ j ≤ n` and
`S_n ≤ k (2^n / n)`, then
`D_{opt}^{no-anc}(n) ≤ d (k + 1) (2^n / n) + c₁ n + (c₀ - c₁ + c₃)`. -/
theorem osunTotalDepthNoAnc_le {dL : ℕ → ℝ} {d c₀ c₁ c₃ k : ℝ} {n : ℕ}
    (hd : 0 < d) (hn : 1 ≤ n)
    (hdL : ∀ j ∈ Finset.Icc 1 n, dL j ≤ d * ((2 : ℝ) ^ j / j))
    (hS : expHarmonicSum n ≤ k * ((2 : ℝ) ^ n / n)) :
    osunTotalDepthNoAnc dL c₀ c₁ c₃ n ≤
      d * (k + 1) * ((2 : ℝ) ^ n / n) + c₁ * n + (c₀ - c₁ + c₃) := by
  rw [osunTotalDepthNoAnc]
  have hsum_le :
      ∑ j ∈ Finset.Icc 2 n, (dL j + c₁) ≤
        ∑ j ∈ Finset.Icc 2 n, (d * ((2 : ℝ) ^ j / j) + c₁) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ∈ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    linarith [hdL j hj']
  have hn_le : dL n ≤ d * ((2 : ℝ) ^ n / n) :=
    hdL n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hcard : (Finset.Icc 2 n).card = n - 1 := by
    rw [Nat.card_Icc]; omega
  have hcard_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hsub : ∑ j ∈ Finset.Icc 2 n, (2 : ℝ) ^ j / j ≤ expHarmonicSum n := by
    rw [expHarmonicSum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  have hsum_eval :
      ∑ j ∈ Finset.Icc 2 n, (d * ((2 : ℝ) ^ j / j) + c₁) =
        d * (∑ j ∈ Finset.Icc 2 n, (2 : ℝ) ^ j / j) + ((n : ℝ) - 1) * c₁ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul,
      hcard_cast]
  rw [hsum_eval] at hsum_le
  nlinarith

/-- Asymptotic complexity `D_{opt}^{no-anc}(n) = O(2^n / n)` (`eqn:D_noanc_opt`,
`main.tex:384`). -/
theorem osunTotalUpperNoAnc_isBigO {d c₀ c₁ c₃ : ℝ} (hd : 0 < d) (hc₁ : 0 ≤ c₁) :
    (fun n : ℕ => d * (7 + 1) * ((2 : ℝ) ^ n / n) + c₁ * n + (c₀ - c₁ + c₃)) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ n / n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 * d + (9 / 8) * (c₁ + |c₀ - c₁ + c₃|), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hlin := nat_le_nine_eighths_two_pow_div hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn_rhs : 0 ≤ (2 : ℝ) ^ n / n := by positivity
  rw [Real.norm_of_nonneg hnn_rhs, Real.norm_eq_abs]
  have habs_const : |c₀ - c₁ + c₃| ≤ |c₀ - c₁ + c₃| * n := by
    have hnn : 0 ≤ |c₀ - c₁ + c₃| := abs_nonneg _
    nlinarith
  have hupper : |d * (7 + 1) * ((2 : ℝ) ^ n / n) + c₁ * n + (c₀ - c₁ + c₃)| ≤
      8 * d * ((2 : ℝ) ^ n / n) + c₁ * n + |c₀ - c₁ + c₃| := by
    calc |d * (7 + 1) * ((2 : ℝ) ^ n / n) + c₁ * n + (c₀ - c₁ + c₃)|
        ≤ |d * (7 + 1) * ((2 : ℝ) ^ n / n) + c₁ * n| + |c₀ - c₁ + c₃| := abs_add_le _ _
      _ = 8 * d * ((2 : ℝ) ^ n / n) + c₁ * n + |c₀ - c₁ + c₃| := by
          rw [abs_of_nonneg (by positivity)]; ring
  have hlin_scaled :
      (c₁ + |c₀ - c₁ + c₃|) * n ≤ (c₁ + |c₀ - c₁ + c₃|) * ((9 / 8) * ((2 : ℝ) ^ n / n)) :=
    mul_le_mul_of_nonneg_left hlin (by positivity)
  linarith

/-- **No-ancilla prefactor improvement (`main.tex:386`)**: for any `d > 0` and any valid constant
`k` with `S_n ≤ k (2^n / n)` (which forces `k ≥ 1` by `expHarmonicSum_ge_main_term`), the OSUN
dominant prefactor `d (k + 1)` is strictly smaller than the SUN prefactor `3 d k`. -/
theorem osun_noanc_prefactor_lt {d k : ℝ} (hd : 0 < d) (hk : 1 ≤ k) :
    d * (k + 1) < 3 * d * k := by
  nlinarith

private lemma two_mul_sq_le_two_pow {n : ℕ} (hn : 7 ≤ n) : 2 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc 2 * (k + 1) ^ 2 = 2 * k ^ 2 + 2 * (2 * k + 1) := by ring
      _ ≤ 2 * k ^ 2 + 2 * k ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hlin) _
      _ = 2 * (2 * k ^ 2) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- Non-degenerate inhabitation of the ancilla parametric range `2n ≤ m ≤ 2^n / n`:
satisfied concretely at `n = 7`, `m = 16`, and for every `n ≥ 7` at `m = 2n`. -/
theorem ancilla_regime_nonempty :
    (∀ n : ℕ, 7 ≤ n → 2 * (n : ℝ) ≤ (2 : ℝ) ^ n / n) ∧
      (2 * ((7 : ℕ) : ℝ) ≤ (16 : ℝ) ∧ (16 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) / (7 : ℕ)) := by
  refine ⟨fun n hn => ?_, by norm_num, by norm_num⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ hn_pos]
  have hreal : (2 * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ n := by exact_mod_cast two_mul_sq_le_two_pow hn
  nlinarith

end Papers.arxiv_2602_06535
