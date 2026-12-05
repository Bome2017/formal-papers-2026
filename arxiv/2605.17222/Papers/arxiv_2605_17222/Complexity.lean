module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang,
   "Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS Homomorphic Encryption
   and Hardware Accelerator", arXiv:2605.17222, https://arxiv.org/abs/2605.17222. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis and Parameter Trade-Offs for HE-LT Algorithms

This module formalizes the operation-count analysis (Table I and Section III, lines 277–362)
and parameter-tuning optimality claims (lines 208, 360) of Sajjad Akherati and Xinmiao Zhang,
*Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS Homomorphic Encryption
and Hardware Accelerator* (`arXiv:2605.17222`, `main.tex`):

- Exact operation counts (Decompose, ModDown, distinct switching keys, switching-key inner
  products, and coefficient-wise polynomial multiplications) for the hoisted diagonal method,
  BSGS, DH-BSGS (Algorithm 1), and TH-BSGS (Algorithm 2).
- Exact discrepancy proofs between Algorithm 2's loop counts (confirmed by prose at line 351)
  and Table I's TH-BSGS row (lines 336, 338, 341).
- Two-factor and three-factor AM-GM minimality theorems proving that switching-key memory is
  minimized at `n₁ = n₂ = √n` (BSGS) and `n'₁ = n'₂ = n'₃ = n^(1/3)` (TH-BSGS), and that
  for fixed `n'₂`, Decompose/ModDown cost is minimized at `n'₁ = n'₃ = √(n / n'₂)`.
- Strict switching-key reduction of balanced TH-BSGS over arbitrary 2-factor BSGS/DH-BSGS for
  all cubic dimensions `n = k^3` (`k ≥ 3`), plus parameter verification for Sets A, B, and C
  (Tables IV–V).
-/

public section

namespace Papers.arxiv_2605_17222

/-! ### RNS Limb Counts and Operation Counts (Table I, lines 277–351) -/

/-- Number of RNS limbs at modulus `Q = q_0 ⋯ q_L`. -/
public def limbsQ (L : ℕ) : ℕ := L + 1

/-- Number of RNS limbs at raised modulus `PQ = p_0 ⋯ p_{α-1} q_0 ⋯ q_L`. -/
public def limbsPQ (L α : ℕ) : ℕ := L + 1 + α

/-- Formula lemma for `limbsPQ`. -/
theorem limbsPQ_eq (L α : ℕ) : limbsPQ L α = L + 1 + α := by unfold limbsPQ; rfl

/-- Decomposition group count `β = ⌈(L + 1) / α⌉` (Section II-A, line 148). -/
public def decompGroups (L α : ℕ) : ℕ := (L + 1 + α - 1) / α

/-- Hoisted diagonal method Decompose count (Table I, line 289). -/
public def diagDecompCount : ℕ := 1

/-- Hoisted diagonal method ModDown count (Table I, line 291). -/
public def diagModDownCount : ℕ := 2

/-- Hoisted diagonal method distinct switching-key count (Table I, line 299). -/
public def diagSwkCount (n : ℕ) : ℕ := n - 1

/-- Hoisted diagonal method switching-key polynomial-pair limb count (Table I, line 299). -/
public def diagSwkLimbPairs (n L α β : ℕ) : ℕ := β * diagSwkCount n * limbsPQ L α

/-- Hoisted diagonal method coefficient-wise polynomial multiplication count
(Table I, lines 294–295). -/
public def diagCwpmCount (n L α β : ℕ) : ℕ :=
  2 * β * diagSwkCount n * limbsPQ L α + 2 * n * limbsPQ L α

/-- Standard BSGS rotation / Decompose / switching-key count for `n = n₁ * n₂`
(Eq. (5), line 208; Table I, line 304). -/
public def bsgsRotationCount (n₁ n₂ : ℕ) : ℕ := (n₁ - 1) + (n₂ - 1)

/-- Standard BSGS ModDown count (Table I, line 306). -/
public def bsgsModDownCount (n₁ n₂ : ℕ) : ℕ := 2 * bsgsRotationCount n₁ n₂

/-- Standard BSGS switching-key polynomial-pair limb count (Table I, line 314). -/
public def bsgsSwkLimbPairs (n₁ n₂ L α β : ℕ) : ℕ :=
  β * bsgsRotationCount n₁ n₂ * limbsPQ L α

/-- Standard BSGS coefficient-wise polynomial multiplication count (Table I, lines 309–310). -/
public def bsgsCwpmCount (n₁ n₂ L α β : ℕ) : ℕ :=
  2 * β * bsgsRotationCount n₁ n₂ * limbsPQ L α + 2 * (n₁ * n₂) * limbsQ L

/-- DH-BSGS (Algorithm 1) Decompose count: `1` initial + `n₂ - 1` outer loop (Table I, line 321). -/
public def dhBsgsDecompCount (n₂ : ℕ) : ℕ := 1 + (n₂ - 1)

/-- DH-BSGS (Algorithm 1) ModDown count: `n₂ - 1` outer loop + `2` final (Table I, line 323). -/
public def dhBsgsModDownCount (n₂ : ℕ) : ℕ := (n₂ - 1) + 2

/-- DH-BSGS (Algorithm 1) distinct switching-key count (line 210; Table I, line 330). -/
public def dhBsgsSwkCount (n₁ n₂ : ℕ) : ℕ := (n₁ - 1) + (n₂ - 1)

/-- DH-BSGS (Algorithm 1) switching-key polynomial-pair limb count (Table I, line 330). -/
public def dhBsgsSwkLimbPairs (n₁ n₂ L α β : ℕ) : ℕ :=
  β * dhBsgsSwkCount n₁ n₂ * limbsPQ L α

/-- DH-BSGS (Algorithm 1) coefficient-wise polynomial multiplication count
(Table I, lines 326–327). -/
public def dhBsgsCwpmCount (n₁ n₂ L α β : ℕ) : ℕ :=
  2 * β * dhBsgsSwkCount n₁ n₂ * limbsPQ L α + 2 * (n₁ * n₂) * limbsPQ L α

/-- TH-BSGS (Algorithm 2) exact Decompose count from lines 239, 246, and 259:
`1` initial + `(n'₁ - 1)` inner loop + `(n'₃ - 1)` outer loop. -/
public def thBsgsDecompCount (n'₁ n'₃ : ℕ) : ℕ := 1 + (n'₁ - 1) + (n'₃ - 1)

/-- TH-BSGS (Algorithm 2) exact ModDown count from lines 245, 258, and 265–266:
`(n'₁ - 1)` inner loop + `(n'₃ - 1)` outer loop + `2` final. -/
public def thBsgsModDownCount (n'₁ n'₃ : ℕ) : ℕ := (n'₁ - 1) + (n'₃ - 1) + 2

/-- TH-BSGS (Algorithm 2) exact distinct switching-key count (line 351; Table I, line 345):
`(n'₁ - 1)` inner + `(n'₂ - 1)` middle + `(n'₃ - 1)` outer. -/
public def thBsgsSwkCount (n'₁ n'₂ n'₃ : ℕ) : ℕ := (n'₁ - 1) + (n'₂ - 1) + (n'₃ - 1)

/-- TH-BSGS (Algorithm 2) switching-key polynomial-pair limb count (Table I, line 345). -/
public def thBsgsSwkLimbPairs (n'₁ n'₂ n'₃ L α β : ℕ) : ℕ :=
  β * thBsgsSwkCount n'₁ n'₂ n'₃ * limbsPQ L α

/-- Formula lemma for `thBsgsSwkLimbPairs`. -/
theorem thBsgsSwkLimbPairs_eq (n'₁ n'₂ n'₃ L α β : ℕ) :
    thBsgsSwkLimbPairs n'₁ n'₂ n'₃ L α β =
      β * ((n'₁ - 1) + (n'₂ - 1) + (n'₃ - 1)) * limbsPQ L α := by
  unfold thBsgsSwkLimbPairs thBsgsSwkCount; rfl

/-- TH-BSGS (Algorithm 2) exact number of switching-key inner products executed across
lines 243–244 (`n'₁ - 1`), lines 251–252 (`n'₁ * (n'₂ - 1)`), and lines 260–261 (`n'₃ - 1`). -/
public def thBsgsInnerProdCount (n'₁ n'₂ n'₃ : ℕ) : ℕ :=
  (n'₁ - 1) + n'₁ * (n'₂ - 1) + (n'₃ - 1)

/-- TH-BSGS (Algorithm 2) exact coefficient-wise polynomial multiplication count:
`2β (n'₁ n'₂ + n'₃ - 2) (L + 1 + α) + 2n (L + 1 + α)`. -/
public def thBsgsCwpmCount (n'₁ n'₂ n'₃ L α β : ℕ) : ℕ :=
  2 * β * thBsgsInnerProdCount n'₁ n'₂ n'₃ * limbsPQ L α +
    2 * (n'₁ * n'₂ * n'₃) * limbsPQ L α

/-- The literal Table I formula (lines 341–342) for TH-BSGS CWPM, which substitutes the distinct
switching-key count `n'₁ + n'₂ + n'₃ - 3` in place of the executed inner-product count. -/
public def thBsgsTable1LiteralCwpm (n'₁ n'₂ n'₃ L α β : ℕ) : ℕ :=
  2 * β * thBsgsSwkCount n'₁ n'₂ n'₃ * limbsPQ L α +
    2 * (n'₁ * n'₂ * n'₃) * limbsPQ L α

/-! ### Closed-Form Count Identities and Table I Discrepancy Proofs -/

/-- Closed form for BSGS rotation count: `(n₁ - 1) + (n₂ - 1) = n₁ + n₂ - 2`
for `1 ≤ n₁, 1 ≤ n₂` (line 208). -/
theorem bsgsRotationCount_eq {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) :
    bsgsRotationCount n₁ n₂ = n₁ + n₂ - 2 := by
  unfold bsgsRotationCount; omega

/-- Closed form for DH-BSGS Decompose count: `n₂` for `1 ≤ n₂` (Table I, line 321). -/
theorem dhBsgsDecompCount_eq {n₂ : ℕ} (h₂ : 1 ≤ n₂) :
    dhBsgsDecompCount n₂ = n₂ := by
  unfold dhBsgsDecompCount; omega

/-- Closed form for DH-BSGS ModDown count: `n₂ + 1` for `1 ≤ n₂` (Table I, line 323). -/
theorem dhBsgsModDownCount_eq {n₂ : ℕ} (h₂ : 1 ≤ n₂) :
    dhBsgsModDownCount n₂ = n₂ + 1 := by
  unfold dhBsgsModDownCount; omega

/-- Closed form for TH-BSGS exact Decompose count: `n'₁ + n'₃ - 1` for `1 ≤ n'₁, 1 ≤ n'₃`
(matching prose at Section III, line 351). -/
theorem thBsgsDecompCount_eq {n'₁ n'₃ : ℕ} (h₁ : 1 ≤ n'₁) (h₃ : 1 ≤ n'₃) :
    thBsgsDecompCount n'₁ n'₃ = n'₁ + n'₃ - 1 := by
  unfold thBsgsDecompCount; omega

/-- Closed form for TH-BSGS exact ModDown count: `n'₁ + n'₃` for `1 ≤ n'₁, 1 ≤ n'₃`
(matching prose at Section III, line 351). -/
theorem thBsgsModDownCount_eq {n'₁ n'₃ : ℕ} (h₁ : 1 ≤ n'₁) (h₃ : 1 ≤ n'₃) :
    thBsgsModDownCount n'₁ n'₃ = n'₁ + n'₃ := by
  unfold thBsgsModDownCount; omega

/-- Closed form for TH-BSGS distinct switching-key count: `n'₁ + n'₂ + n'₃ - 3`
for `1 ≤ n'₁, 1 ≤ n'₂, 1 ≤ n'₃` (matching line 351 and Table I, line 345). -/
theorem thBsgsSwkCount_eq {n'₁ n'₂ n'₃ : ℕ} (h₁ : 1 ≤ n'₁) (h₂ : 1 ≤ n'₂) (h₃ : 1 ≤ n'₃) :
    thBsgsSwkCount n'₁ n'₂ n'₃ = n'₁ + n'₂ + n'₃ - 3 := by
  unfold thBsgsSwkCount; omega

/-- Closed form for TH-BSGS switching-key inner-product count: `n'₁ * n'₂ + n'₃ - 2`
for `1 ≤ n'₁, 1 ≤ n'₂, 1 ≤ n'₃`. -/
theorem thBsgsInnerProdCount_eq {n'₁ n'₂ n'₃ : ℕ} (h₁ : 1 ≤ n'₁) (h₂ : 1 ≤ n'₂) (h₃ : 1 ≤ n'₃) :
    thBsgsInnerProdCount n'₁ n'₂ n'₃ = n'₁ * n'₂ + n'₃ - 2 := by
  unfold thBsgsInnerProdCount
  have hmul : n'₁ * (n'₂ - 1) = n'₁ * n'₂ - n'₁ := by
    simpa using Nat.mul_sub_left_distrib n'₁ n'₂ 1
  have hle : n'₁ ≤ n'₁ * n'₂ := Nat.le_mul_of_pos_right n'₁ (by omega)
  omega

/-- Exact excess of Algorithm 2's inner-product count over its distinct switching-key count:
`(n'₁ - 1) * (n'₂ - 1)` repeated multiplications in the middle loop (lines 249–254). -/
theorem thBsgsInnerProdCount_sub_swkCount {n'₁ n'₂ n'₃ : ℕ}
    (h₁ : 1 ≤ n'₁) :
    thBsgsInnerProdCount n'₁ n'₂ n'₃ =
      thBsgsSwkCount n'₁ n'₂ n'₃ + (n'₁ - 1) * (n'₂ - 1) := by
  unfold thBsgsInnerProdCount thBsgsSwkCount
  have hmul : n'₁ * (n'₂ - 1) = (n'₁ - 1) * (n'₂ - 1) + (n'₂ - 1) := by
    have : n'₁ = (n'₁ - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  omega

/-- **Formalization Note Discrepancy (Table I, line 336 vs. Algorithm 2 and line 351)**:
Table I lists `n'₁ + n'₃` Decompose operations, which exceeds Algorithm 2's exact count
`n'₁ + n'₃ - 1` (stated in prose at line 351) by `1`. -/
theorem thBsgs_table1_decomp_discrepancy {n'₁ n'₃ : ℕ} (h₁ : 1 ≤ n'₁) (h₃ : 1 ≤ n'₃) :
    thBsgsDecompCount n'₁ n'₃ + 1 = n'₁ + n'₃ ∧ thBsgsDecompCount n'₁ n'₃ ≠ n'₁ + n'₃ := by
  rw [thBsgsDecompCount_eq h₁ h₃]
  omega

/-- **Formalization Note Discrepancy (Table I, line 338 vs. Algorithm 2 and line 351)**:
Table I lists `n'₁ + n'₃ + 1` ModDown operations, which exceeds Algorithm 2's exact count
`n'₁ + n'₃` (stated in prose at line 351) by `1`. -/
theorem thBsgs_table1_modDown_discrepancy {n'₁ n'₃ : ℕ} (h₁ : 1 ≤ n'₁) (h₃ : 1 ≤ n'₃) :
    thBsgsModDownCount n'₁ n'₃ + 1 = n'₁ + n'₃ + 1 ∧
      thBsgsModDownCount n'₁ n'₃ ≠ n'₁ + n'₃ + 1 := by
  rw [thBsgsModDownCount_eq h₁ h₃]
  omega

/-- **Formalization Note Discrepancy (Table I, lines 341–342 vs. Algorithm 2 lines 249–254)**:
Algorithm 2's exact CWPM count exceeds Table I's literal formula by
`2 * β * (n'₁ - 1) * (n'₂ - 1) * (L + 1 + α)`, which is strictly positive whenever
`2 ≤ n'₁`, `2 ≤ n'₂`, and `1 ≤ β`. -/
theorem thBsgs_table1_cwpm_discrepancy {n'₁ n'₂ n'₃ L α β : ℕ}
    (h₁ : 1 ≤ n'₁) :
    thBsgsCwpmCount n'₁ n'₂ n'₃ L α β =
      thBsgsTable1LiteralCwpm n'₁ n'₂ n'₃ L α β +
        2 * β * ((n'₁ - 1) * (n'₂ - 1)) * limbsPQ L α := by
  unfold thBsgsCwpmCount thBsgsTable1LiteralCwpm
  rw [thBsgsInnerProdCount_sub_swkCount h₁]
  ring

/-- Concrete counterexample on Set-C (`(n'₁, n'₂, n'₃) = (16, 128, 16)`, `L = 31`, `α = 12`,
`β = 3`) showing Table I's literal CWPM formula strictly undercounts Algorithm 2's CWPMs. -/
theorem thBsgs_table1_cwpm_counterexample_setC :
    thBsgsTable1LiteralCwpm 16 128 16 31 12 3 < thBsgsCwpmCount 16 128 16 31 12 3 := by
  decide

/-! ### AM-GM Parameter Optimality Theorems (lines 208, 360) -/

/-- Two-variable AM-GM optimality for BSGS rotation / switching-key count (Section II-B,
line 208): for positive reals `n₁, n₂`, `2 √(n₁ n₂) ≤ n₁ + n₂` with equality iff `n₁ = n₂`. -/
theorem bsgs_amgm_bound {n₁ n₂ : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    2 * Real.sqrt (n₁ * n₂) ≤ n₁ + n₂ := by
  have hsq : 0 ≤ (Real.sqrt n₁ - Real.sqrt n₂) ^ 2 := sq_nonneg _
  have hmul : Real.sqrt (n₁ * n₂) = Real.sqrt n₁ * Real.sqrt n₂ :=
    Real.sqrt_mul h₁.le n₂
  rw [hmul]
  have hs1 : Real.sqrt n₁ ^ 2 = n₁ := Real.sq_sqrt h₁.le
  have hs2 : Real.sqrt n₂ ^ 2 = n₂ := Real.sq_sqrt h₂.le
  nlinarith

/-- Equality characterization for two-variable BSGS optimality:
`n₁ + n₂ = 2 √(n₁ n₂)` iff `n₁ = n₂` (for `n₁, n₂ > 0`). -/
theorem bsgs_amgm_eq_iff {n₁ n₂ : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    n₁ + n₂ = 2 * Real.sqrt (n₁ * n₂) ↔ n₁ = n₂ := by
  constructor
  · intro heq
    have hmul : Real.sqrt (n₁ * n₂) = Real.sqrt n₁ * Real.sqrt n₂ :=
      Real.sqrt_mul h₁.le n₂
    rw [hmul] at heq
    have hs1 : Real.sqrt n₁ ^ 2 = n₁ := Real.sq_sqrt h₁.le
    have hs2 : Real.sqrt n₂ ^ 2 = n₂ := Real.sq_sqrt h₂.le
    have hdiff : (Real.sqrt n₁ - Real.sqrt n₂) ^ 2 = 0 := by nlinarith
    have hsqrt : Real.sqrt n₁ = Real.sqrt n₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt
    simpa [hs1, hs2] using hsq
  · intro h
    subst h
    rw [Real.sqrt_mul_self h₁.le]
    ring

/-- Three-variable AM-GM optimality for TH-BSGS switching-key memory (Section III, line 360):
for positive reals `n₁, n₂, n₃`, `3 (n₁ n₂ n₃)^(1/3) ≤ n₁ + n₂ + n₃`. -/
theorem thBsgs_amgm_bound {n₁ n₂ n₃ : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (h₃ : 0 < n₃) :
    3 * (n₁ * n₂ * n₃) ^ ((1 : ℝ) / 3) ≤ n₁ + n₂ + n₃ := by
  have ham := Real.geom_mean_le_arith_mean3_weighted
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    h₁.le h₂.le h₃.le (by norm_num)
  have hrhs : (n₁ * n₂ * n₃) ^ ((1 : ℝ) / 3) =
      n₁ ^ ((1 : ℝ) / 3) * n₂ ^ ((1 : ℝ) / 3) * n₃ ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (mul_nonneg h₁.le h₂.le) h₃.le, Real.mul_rpow h₁.le h₂.le]
  rw [hrhs]
  linarith

/-- Equality characterization for three-variable TH-BSGS switching-key optimality:
`n₁ + n₂ + n₃ = 3 (n₁ n₂ n₃)^(1/3)` iff `n₁ = n₂ ∧ n₂ = n₃` (line 360: minimized when
`n'₁ = n'₂ = n'₃ = n^(1/3)`). -/
theorem thBsgs_amgm_eq_iff {n₁ n₂ n₃ : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (h₃ : 0 < n₃) :
    n₁ + n₂ + n₃ = 3 * (n₁ * n₂ * n₃) ^ ((1 : ℝ) / 3) ↔ n₁ = n₂ ∧ n₂ = n₃ := by
  constructor
  · intro heq
    set a := n₁ ^ ((1 : ℝ) / 3)
    set b := n₂ ^ ((1 : ℝ) / 3)
    set c := n₃ ^ ((1 : ℝ) / 3)
    have ha : 0 < a := Real.rpow_pos_of_pos h₁ _
    have hb : 0 < b := Real.rpow_pos_of_pos h₂ _
    have hc : 0 < c := Real.rpow_pos_of_pos h₃ _
    have ha3 : a ^ 3 = n₁ := by
      rw [← Real.rpow_natCast a 3]
      change (n₁ ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = n₁
      rw [← Real.rpow_mul h₁.le]
      norm_num
    have hb3 : b ^ 3 = n₂ := by
      rw [← Real.rpow_natCast b 3]
      change (n₂ ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = n₂
      rw [← Real.rpow_mul h₂.le]
      norm_num
    have hc3 : c ^ 3 = n₃ := by
      rw [← Real.rpow_natCast c 3]
      change (n₃ ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = n₃
      rw [← Real.rpow_mul h₃.le]
      norm_num
    have habc : (n₁ * n₂ * n₃) ^ ((1 : ℝ) / 3) = a * b * c := by
      rw [Real.mul_rpow (mul_nonneg h₁.le h₂.le) h₃.le, Real.mul_rpow h₁.le h₂.le]
    rw [habc, ← ha3, ← hb3, ← hc3] at heq
    have hfactor : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
    have hzero : (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) = 0 := by linarith
    have hpos : 0 < a + b + c := by linarith
    have hsumsq : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hpos.ne'
    have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    have hbc : b = c := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    exact ⟨by rw [← ha3, ← hb3, hab], by rw [← hb3, ← hc3, hbc]⟩
  · rintro ⟨h12, h23⟩
    subst h12; subst h23
    have hpow : n₁ * n₁ * n₁ = n₁ ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hpow, ← Real.rpow_mul h₁.le]
    norm_num
    ring

/-- Fixed-`n'₂` computational optimality (Section III, line 360): for fixed `n'₂ > 0`
and `n'₁ * n'₂ * n'₃ = n`, the Decompose/ModDown cost driver `n'₁ + n'₃` is bounded below
by `2 √(n / n'₂)` with equality iff `n'₁ = n'₃`. -/
theorem thBsgs_fixed_middle_amgm {n n'₁ n'₂ n'₃ : ℝ}
    (h₁ : 0 < n'₁) (h₂ : 0 < n'₂) (h₃ : 0 < n'₃) (hprod : n'₁ * n'₂ * n'₃ = n) :
    2 * Real.sqrt (n / n'₂) ≤ n'₁ + n'₃ ∧
      (n'₁ + n'₃ = 2 * Real.sqrt (n / n'₂) ↔ n'₁ = n'₃) := by
  have hdiv : n / n'₂ = n'₁ * n'₃ := by
    rw [← hprod]
    field_simp [h₂.ne']
  rw [hdiv]
  exact ⟨bsgs_amgm_bound h₁ h₃, bsgs_amgm_eq_iff h₁ h₃⟩

/-- Strict switching-key reduction of balanced TH-BSGS over every 2-factor BSGS/DH-BSGS
split for all cubic matrix dimensions `n = k^3` with `k ≥ 3`:
`3k - 3 < n₁ + n₂ - 2` whenever `n₁ * n₂ = k^3`. -/
theorem thBsgs_fewer_swk_than_bsgs {k n₁ n₂ : ℕ} (hk : 3 ≤ k) (hprod : n₁ * n₂ = k ^ 3) :
    thBsgsSwkCount k k k < dhBsgsSwkCount n₁ n₂ := by
  have hk1 : 1 ≤ k := by omega
  have hpos : 0 < n₁ * n₂ := by rw [hprod]; positivity
  have h₁ : 1 ≤ n₁ := Nat.pos_of_mul_pos_right hpos
  have h₂ : 1 ≤ n₂ := Nat.pos_of_mul_pos_left hpos
  rw [thBsgsSwkCount_eq hk1 hk1 hk1]
  unfold dhBsgsSwkCount
  have hsq : 4 * (n₁ * n₂) ≤ (n₁ + n₂) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((n₁ : ℤ) - (n₂ : ℤ))]
  rw [hprod] at hsq
  have hstrict : (3 * k - 1) ^ 2 < 4 * k ^ 3 := by
    have hk_int : (3 : ℤ) ≤ k := by exact_mod_cast hk
    have hsub : ((3 * k - 1 : ℕ) : ℤ) = 3 * (k : ℤ) - 1 := by omega
    have hdiff : ((3 * k - 1 : ℕ) : ℤ) ^ 2 < 4 * (k : ℤ) ^ 3 := by
      rw [hsub]
      have hnonneg : (0 : ℤ) ≤ ((k : ℤ) - 3) * (4 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 15) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    exact_mod_cast hdiff
  have hlt : 3 * k - 1 < n₁ + n₂ := by nlinarith
  omega

/-! ### Parameter-Set Verification (Tables IV–V, lines 684–688, 727–731) -/

/-- Set-A parameter verification (Tables IV & V): `N = 2^13`, `n = N/2 = 2^12`,
`(n'₁, n'₂, n'₃) = (2^3, 2^6, 2^3)`, `L + 1 = 5`, `α = 5`, `β = 1`. -/
theorem setA_params_valid :
    2 ^ 13 / 2 = 2 ^ 12 ∧
      2 ^ 3 * 2 ^ 6 * 2 ^ 3 = 2 ^ 12 ∧
      decompGroups 4 5 = 1 ∧
      thBsgsSwkCount (2 ^ 3) (2 ^ 6) (2 ^ 3) = 77 ∧
      dhBsgsSwkCount (2 ^ 6) (2 ^ 6) = 126 := by
  decide

/-- Set-B parameter verification (Tables IV & V): `N = 2^15`, `n = N/2 = 2^14`,
`(n'₁, n'₂, n'₃) = (2^4, 2^7, 2^3)`, `L + 1 = 16`, `α = 8`, `β = 2`. -/
theorem setB_params_valid :
    2 ^ 15 / 2 = 2 ^ 14 ∧
      2 ^ 4 * 2 ^ 7 * 2 ^ 3 = 2 ^ 14 ∧
      decompGroups 15 8 = 2 ∧
      thBsgsSwkCount (2 ^ 4) (2 ^ 7) (2 ^ 3) = 149 ∧
      dhBsgsSwkCount (2 ^ 7) (2 ^ 7) = 254 := by
  decide

/-- Set-C parameter verification (Tables IV & V): `N = 2^16`, `n = N/2 = 2^15`,
`(n'₁, n'₂, n'₃) = (2^4, 2^7, 2^4)`, `L + 1 = 32`, `α = 12`, `β = 3`. -/
theorem setC_params_valid :
    2 ^ 16 / 2 = 2 ^ 15 ∧
      2 ^ 4 * 2 ^ 7 * 2 ^ 4 = 2 ^ 15 ∧
      decompGroups 31 12 = 3 ∧
      thBsgsSwkCount (2 ^ 4) (2 ^ 7) (2 ^ 4) = 157 ∧
      dhBsgsSwkCount (2 ^ 8) (2 ^ 7) = 382 := by
  decide

end Papers.arxiv_2605_17222
