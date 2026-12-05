module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihua Yu, Yanzhi Wang, Tianchi Chen,
   "Coarse-Graining Recursive Expert Computation: Continuation-Relative Interfaces and Failure
   Modes", arXiv:2610.14413, https://arxiv.org/abs/2610.14413. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Illustrative Finite Discrete Construction (`arXiv:2610.14413`)

This module formalizes the finite constructive example (Section 2.2 and Appendix B) from
Yu, Wang, and Chen, *Coarse-Graining Recursive Expert Computation: Continuation-Relative
Interfaces and Failure Modes* (`arXiv:2610.14413`), using standard Lean axioms only.

## Main definitions

* `BlockInput`, `MultiBlockInput`, `queryTarget`: independent fair bit triples $(A_i, B_i, P_i)$
  and continuation query target $Y_i = A_i \oplus B_i$ if $P_i = 0$ and $Y_i = B_i$ if $P_i = 1$.
* `ControllerAction`, `BlockPolicy`, `SummaryFn`, `xorSummary`, `armGSummary`, `armBSummary`:
  deterministic block controllers ($3^4 = 81$ policies) and fixed 1-bit summaries.
* `inputRisk`, `inputFee`, `expectedRisk`, `expectedFee`, `singleBlockRisk`, `singleBlockCallRate`:
  exact population averages over all $2^{3k}$ inputs.

## Main results

* `card_multiBlockInput`, `card_multiBlockInput_k234`, `card_blockPolicy`: exact population and
  policy-class cardinalities ($2^{3k} = 64, 512, 4096$ and $3^4 = 81$).
* `expectedRisk_eq_avg_singleBlockRisk`, `expectedFee_eq_base_add_sum_singleBlockCallRate`,
  `expectedRisk_shared`, `expectedFee_shared`: exact factorization across blocks for all $k \ge 1$.
* `armC_min_zeroRisk_fee_isLeast`, `armB_min_zeroRisk_fee_isLeast`,
  `armG_min_zeroRisk_fee_isLeast`, `armG_min_risk_under_armC_budget_isLeast`,
  `armS_min_zeroRisk_fee_isLeast`, `armAS_min_risk_isLeast`: exact optimality characterizations
  across all arms for every $k \ge 1$.
* `armS_strictly_improves_frontier_k2`: strict frontier separation between block-index-dependent
  control `S` and shared-controller arm `C` at $k = 2$.
* `prespecified_criteria_G1_G2_G3_k234`: exact verification of criteria G1, G2, G3 and all
  reported fee and risk values for $k \in \{2, 3, 4\}$.
-/

namespace Papers.arxiv_2610_14413

public section

/-! ### 1. Exact model definitions -/

/-- Single-block independent bit triple `(A_i, B_i, P_i)`. -/
public abbrev BlockInput : Type := Bool × Bool × Bool

/-- Full `k`-block input consisting of `k` independent bit triples. -/
public abbrev MultiBlockInput (k : ℕ) : Type := Fin k → BlockInput

/-- Continuation query target: `A ⊕ B` when `P = false`, and `B` when `P = true`. -/
@[expose] public def queryTarget (t : BlockInput) : Bool :=
  if t.2.2 then t.2.1 else xor t.1 t.2.1

/-- Deterministic controller action on a `(summary, queryType)` pair. -/
public inductive ControllerAction : Type
  | stop0
  | stop1
  | call
  deriving DecidableEq

public instance instFintypeControllerAction : Fintype ControllerAction where
  elems := {.stop0, .stop1, .call}
  complete a := by cases a <;> simp

/-- Deterministic controller mapping each `(Z_i, P_i)` pair to an action. -/
public abbrev BlockPolicy : Type := Bool × Bool → ControllerAction

/-- One-bit block summary function `(A_i, B_i) ↦ Z_i`. -/
public abbrev SummaryFn : Type := Bool → Bool → Bool

/-- XOR summary `Z_i = A_i ⊕ B_i` (Arm C, Arm S, Arm AS). -/
@[expose] public def xorSummary (a b : Bool) : Bool := xor a b

/-- Generic baseline summary `Z_i = A_i` (Arm G). -/
@[expose] public def armGSummary (a _b : Bool) : Bool := a

/-- Tied alternative summary `Z_i = B_i` (Arm B). -/
@[expose] public def armBSummary (_a b : Bool) : Bool := b

/-- Per-block query error indicator in `{0, 1}`. -/
@[expose] public def blockError (σ : SummaryFn) (π : BlockPolicy) (t : BlockInput) : ℝ :=
  match π (σ t.1 t.2.1, t.2.2) with
  | .call => 0
  | .stop0 => if queryTarget t = false then 0 else 1
  | .stop1 => if queryTarget t = true then 0 else 1

/-- Per-block expert-call indicator in `{0, 1}`. -/
@[expose] public def blockCall (σ : SummaryFn) (π : BlockPolicy) (t : BlockInput) : ℝ :=
  match π (σ t.1 t.2.1, t.2.2) with
  | .call => 1
  | .stop0 => 0
  | .stop1 => 0

/-- Per-input average query risk across `k` blocks. -/
@[expose] public noncomputable def inputRisk (k : ℕ) (σ : SummaryFn)
    (prof : Fin k → BlockPolicy) (x : MultiBlockInput k) : ℝ :=
  (∑ i : Fin k, blockError σ (prof i) (x i)) / (k : ℝ)

/-- Per-input total fee `1.60 + 1.10 * n_call`. -/
@[expose] public noncomputable def inputFee (k : ℕ) (σ : SummaryFn)
    (prof : Fin k → BlockPolicy) (x : MultiBlockInput k) : ℝ :=
  (8 / 5 : ℝ) + (11 / 10 : ℝ) * ∑ i : Fin k, blockCall σ (prof i) (x i)

/-- Population-averaged risk over all `2 ^ (3 * k)` inputs. -/
@[expose] public noncomputable def expectedRisk (k : ℕ) (σ : SummaryFn)
    (prof : Fin k → BlockPolicy) : ℝ :=
  (∑ x : MultiBlockInput k, inputRisk k σ prof x) / ((2 : ℝ) ^ (3 * k))

/-- Population-averaged fee over all `2 ^ (3 * k)` inputs. -/
@[expose] public noncomputable def expectedFee (k : ℕ) (σ : SummaryFn)
    (prof : Fin k → BlockPolicy) : ℝ :=
  (∑ x : MultiBlockInput k, inputFee k σ prof x) / ((2 : ℝ) ^ (3 * k))

/-- Policy profile reusing a single deterministic controller across all `k` blocks. -/
@[expose] public def sharedProfile (k : ℕ) (π : BlockPolicy) : Fin k → BlockPolicy :=
  fun _ ↦ π

/-- Always-expert policy calling the expert on every `(Z, P)` pair (Arm AE). -/
@[expose] public def alwaysCallPolicy : BlockPolicy :=
  fun _ ↦ .call

/-- Optimal zero-risk controller for `xorSummary`: emit `Z` when `P = false`, call when `P = true`.
-/
@[expose] public def xorOptimalPolicy : BlockPolicy :=
  fun (z, p) ↦ if p then .call else if z then .stop1 else .stop0

/-- Optimal zero-risk controller for `armBSummary`: emit `Z` when `P = true`, call when `P = false`.
-/
@[expose] public def armBOptimalPolicy : BlockPolicy :=
  fun (z, p) ↦ if p then (if z then .stop1 else .stop0) else .call

/-- Single-block population-averaged error over all 8 bit triples. -/
@[expose] public noncomputable def singleBlockRisk (σ : SummaryFn) (π : BlockPolicy) : ℝ :=
  (∑ t : BlockInput, blockError σ π t) / 8

/-- Single-block population-averaged expert-call rate over all 8 bit triples. -/
@[expose] public noncomputable def singleBlockCallRate (σ : SummaryFn) (π : BlockPolicy) : ℝ :=
  (∑ t : BlockInput, blockCall σ π t) / 8

/-! ### 2. Population and policy-class cardinalities -/

/-- Exact cardinality `2 ^ (3 * k)` of the `k`-block input space. -/
public theorem card_multiBlockInput (k : ℕ) :
    Fintype.card (MultiBlockInput k) = 2 ^ (3 * k) := by
  have hB : Fintype.card BlockInput = 2 ^ 3 := by decide
  rw [Fintype.card_fun, hB, Fintype.card_fin, ← pow_mul]

/-- Explicit input-space cardinalities `64`, `512`, and `4096` for `k = 2, 3, 4`. -/
public theorem card_multiBlockInput_k234 :
    Fintype.card (MultiBlockInput 2) = 64 ∧
    Fintype.card (MultiBlockInput 3) = 512 ∧
    Fintype.card (MultiBlockInput 4) = 4096 := by
  simp only [card_multiBlockInput]
  norm_num

/-- Exact cardinality `3 ^ 4 = 81` of the deterministic single-block controller class. -/
public theorem card_blockPolicy : Fintype.card BlockPolicy = 81 := by
  have hA : Fintype.card ControllerAction = 3 := by decide
  have hD : Fintype.card (Bool × Bool) = 4 := by decide
  rw [Fintype.card_fun, hA, hD]
  norm_num

/-! ### 3. Multi-block factorization across independent blocks -/

private lemma card_sub_ne_fin {k : ℕ} (i : Fin k) :
    Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
  simp [Fintype.card_subtype_compl]

private lemma sum_eval_pi {k : ℕ} (i : Fin k) (f : BlockInput → ℝ) :
    (∑ x : MultiBlockInput k, f (x i)) / ((2 : ℝ) ^ (3 * k)) =
      (∑ t : BlockInput, f t) / 8 := by
  have hsum : ∑ x : MultiBlockInput k, f (x i) =
      (Fintype.card ({j : Fin k // j ≠ i} → BlockInput) : ℝ) * ∑ t : BlockInput, f t := by
    let e := Equiv.piSplitAt i (fun _ : Fin k ↦ BlockInput)
    rw [Fintype.sum_equiv e (fun x ↦ f (x i)) (fun p ↦ f p.1) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardB : Fintype.card BlockInput = 8 := by decide
  have hcard : Fintype.card ({j : Fin k // j ≠ i} → BlockInput) = 8 ^ (k - 1) := by
    rw [Fintype.card_fun, hcardB, card_sub_ne_fin]
  have hkpos : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos i)
  have hpow : (2 : ℝ) ^ (3 * k) = (8 : ℝ) ^ (k - 1) * 8 := by
    have hk : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
    calc (2 : ℝ) ^ (3 * k) = ((2 : ℝ) ^ 3) ^ k := by rw [pow_mul]
      _ = (8 : ℝ) ^ k := by norm_num
      _ = (8 : ℝ) ^ (k - 1 + 1) := by rw [hk]
      _ = (8 : ℝ) ^ (k - 1) * 8 := by rw [pow_succ]
  rw [hsum, hcard, Nat.cast_pow, Nat.cast_ofNat, hpow]
  have hne : (8 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hne]

/-- Expected `k`-block risk equals the average of the `k` single-block risks. -/
public theorem expectedRisk_eq_avg_singleBlockRisk {k : ℕ} (σ : SummaryFn)
    (prof : Fin k → BlockPolicy) :
    expectedRisk k σ prof = (∑ i : Fin k, singleBlockRisk σ (prof i)) / (k : ℝ) := by
  unfold expectedRisk inputRisk
  rw [← Finset.sum_div, div_right_comm, Finset.sum_comm, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_eval_pi i (blockError σ (prof i))

/-- Expected `k`-block fee equals `1.60` plus `1.10` times the sum of single-block call rates. -/
public theorem expectedFee_eq_base_add_sum_singleBlockCallRate {k : ℕ} (σ : SummaryFn)
    (prof : Fin k → BlockPolicy) :
    expectedFee k σ prof =
      (8 / 5 : ℝ) + (11 / 10 : ℝ) * ∑ i : Fin k, singleBlockCallRate σ (prof i) := by
  unfold expectedFee inputFee
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_multiBlockInput, Nat.cast_pow, Nat.cast_ofNat, add_div]
  have hpow_ne : ((2 : ℝ) ^ (3 * k)) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hpow_ne, ← Finset.mul_sum, Finset.sum_comm, mul_div_assoc,
    Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_eval_pi i (blockCall σ (prof i))

/-- For a shared controller across `k > 0` blocks, expected risk equals single-block risk. -/
public theorem expectedRisk_shared {k : ℕ} (hk : 0 < k) (σ : SummaryFn) (π : BlockPolicy) :
    expectedRisk k σ (sharedProfile k π) = singleBlockRisk σ π := by
  rw [expectedRisk_eq_avg_singleBlockRisk]
  simp only [sharedProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  exact mul_div_cancel_left₀ _ hk_ne

/-- For a shared controller across `k` blocks, expected fee is linear in `k` times the
single-block call rate. -/
public theorem expectedFee_shared {k : ℕ} (σ : SummaryFn) (π : BlockPolicy) :
    expectedFee k σ (sharedProfile k π) =
      (8 / 5 : ℝ) + (11 / 10 : ℝ) * (k : ℝ) * singleBlockCallRate σ π := by
  rw [expectedFee_eq_base_add_sum_singleBlockCallRate]
  simp only [sharedProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### 4. Single-block exact characterizations -/

private def errTarget0 : ControllerAction → ℝ
  | .stop1 => 2
  | _ => 0

private def errTarget1 : ControllerAction → ℝ
  | .stop0 => 2
  | _ => 0

private def errMixed : ControllerAction → ℝ
  | .call => 0
  | _ => 1

private def callInd : ControllerAction → ℝ
  | .call => 1
  | _ => 0

private lemma errTarget0_nonneg (a : ControllerAction) : 0 ≤ errTarget0 a := by
  cases a <;> norm_num [errTarget0]

private lemma errTarget1_nonneg (a : ControllerAction) : 0 ≤ errTarget1 a := by
  cases a <;> norm_num [errTarget1]

private lemma errMixed_nonneg (a : ControllerAction) : 0 ≤ errMixed a := by
  cases a <;> norm_num [errMixed]

private lemma callInd_nonneg (a : ControllerAction) : 0 ≤ callInd a := by
  cases a <;> norm_num [callInd]

private lemma errMixed_add_callInd (a : ControllerAction) : errMixed a + callInd a = 1 := by
  cases a <;> norm_num [errMixed, callInd]

private lemma errTarget0_eq_zero_iff (a : ControllerAction) : errTarget0 a = 0 ↔ a ≠ .stop1 := by
  cases a <;> simp [errTarget0]

private lemma errTarget1_eq_zero_iff (a : ControllerAction) : errTarget1 a = 0 ↔ a ≠ .stop0 := by
  cases a <;> simp [errTarget1]

private lemma errMixed_eq_zero_iff (a : ControllerAction) : errMixed a = 0 ↔ a = .call := by
  cases a <;> simp [errMixed]

private lemma errMixed_of_ne_call {a : ControllerAction} (h : a ≠ .call) : errMixed a = 1 := by
  cases a <;> simp_all [errMixed]

private lemma sum_blockInput (f : BlockInput → ℝ) :
    ∑ t : BlockInput, f t =
      f (false, false, false) + f (false, false, true) +
      f (false, true, false) + f (false, true, true) +
      f (true, false, false) + f (true, false, true) +
      f (true, true, false) + f (true, true, true) := by
  simp [Fintype.sum_prod_type]
  ring

private lemma pair_err_00 (a : ControllerAction) :
    (match a with | .call => (0 : ℝ) | .stop0 => 0 | .stop1 => 1) +
    (match a with | .call => (0 : ℝ) | .stop0 => 0 | .stop1 => 1) = errTarget0 a := by
  cases a <;> norm_num [errTarget0]

private lemma pair_err_11 (a : ControllerAction) :
    (match a with | .call => (0 : ℝ) | .stop0 => 1 | .stop1 => 0) +
    (match a with | .call => (0 : ℝ) | .stop0 => 1 | .stop1 => 0) = errTarget1 a := by
  cases a <;> norm_num [errTarget1]

private lemma pair_err_01 (a : ControllerAction) :
    (match a with | .call => (0 : ℝ) | .stop0 => 0 | .stop1 => 1) +
    (match a with | .call => (0 : ℝ) | .stop0 => 1 | .stop1 => 0) = errMixed a := by
  cases a <;> norm_num [errMixed]

private lemma pair_err_10 (a : ControllerAction) :
    (match a with | .call => (0 : ℝ) | .stop0 => 1 | .stop1 => 0) +
    (match a with | .call => (0 : ℝ) | .stop0 => 0 | .stop1 => 1) = errMixed a := by
  cases a <;> norm_num [errMixed]

private lemma pair_call (a : ControllerAction) :
    (match a with | .call => (1 : ℝ) | .stop0 => 0 | .stop1 => 0) +
    (match a with | .call => (1 : ℝ) | .stop0 => 0 | .stop1 => 0) = 2 * callInd a := by
  cases a <;> norm_num [callInd]

private lemma singleBlockRisk_xor_eq (π : BlockPolicy) :
    singleBlockRisk xorSummary π =
      (errTarget0 (π (false, false)) + errTarget1 (π (true, false)) +
        errMixed (π (false, true)) + errMixed (π (true, true))) / 8 := by
  unfold singleBlockRisk
  rw [sum_blockInput]
  simp only [blockError, xorSummary, queryTarget]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_self, Bool.xor_true, Bool.xor_false,
    Bool.true_eq_false, Bool.not_false]
  linarith [pair_err_00 (π (false, false)), pair_err_11 (π (true, false)),
    pair_err_01 (π (false, true)), pair_err_10 (π (true, true))]

private lemma singleBlockCallRate_xor_eq (π : BlockPolicy) :
    singleBlockCallRate xorSummary π =
      (callInd (π (false, false)) + callInd (π (true, false)) +
        callInd (π (false, true)) + callInd (π (true, true))) / 4 := by
  unfold singleBlockCallRate
  rw [sum_blockInput]
  simp only [blockCall, xorSummary, Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.not_false]
  linarith [pair_call (π (false, false)), pair_call (π (true, false)),
    pair_call (π (false, true)), pair_call (π (true, true))]

private lemma singleBlockRisk_armB_eq (π : BlockPolicy) :
    singleBlockRisk armBSummary π =
      (errMixed (π (false, false)) + errMixed (π (true, false)) +
        errTarget0 (π (false, true)) + errTarget1 (π (true, true))) / 8 := by
  unfold singleBlockRisk
  rw [sum_blockInput]
  simp only [blockError, armBSummary, queryTarget]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_self, Bool.xor_true, Bool.xor_false,
    Bool.true_eq_false, Bool.not_false]
  linarith [pair_err_01 (π (false, false)), pair_err_10 (π (true, false)),
    pair_err_00 (π (false, true)), pair_err_11 (π (true, true))]

private lemma singleBlockCallRate_armB_eq (π : BlockPolicy) :
    singleBlockCallRate armBSummary π =
      (callInd (π (false, false)) + callInd (π (true, false)) +
        callInd (π (false, true)) + callInd (π (true, true))) / 4 := by
  unfold singleBlockCallRate
  rw [sum_blockInput]
  simp only [blockCall, armBSummary]
  linarith [pair_call (π (false, false)), pair_call (π (true, false)),
    pair_call (π (false, true)), pair_call (π (true, true))]

private lemma singleBlockRisk_armG_eq (π : BlockPolicy) :
    singleBlockRisk armGSummary π =
      (errMixed (π (false, false)) + errMixed (π (true, false)) +
        errMixed (π (false, true)) + errMixed (π (true, true))) / 8 := by
  unfold singleBlockRisk
  rw [sum_blockInput]
  simp only [blockError, armGSummary, queryTarget]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_self, Bool.xor_true, Bool.xor_false,
    Bool.true_eq_false, Bool.not_false]
  linarith [pair_err_01 (π (false, false)), pair_err_10 (π (true, false)),
    pair_err_01 (π (false, true)), pair_err_01 (π (true, true))]

private lemma singleBlockCallRate_armG_eq (π : BlockPolicy) :
    singleBlockCallRate armGSummary π =
      (callInd (π (false, false)) + callInd (π (true, false)) +
        callInd (π (false, true)) + callInd (π (true, true))) / 4 := by
  unfold singleBlockCallRate
  rw [sum_blockInput]
  simp only [blockCall, armGSummary]
  linarith [pair_call (π (false, false)), pair_call (π (true, false)),
    pair_call (π (false, true)), pair_call (π (true, true))]

/-- Single-block risk is always nonnegative. -/
public theorem singleBlockRisk_nonneg (σ : SummaryFn) (π : BlockPolicy) :
    0 ≤ singleBlockRisk σ π := by
  unfold singleBlockRisk
  have hsum : 0 ≤ ∑ t : BlockInput, blockError σ π t := by
    refine Finset.sum_nonneg fun t _ ↦ ?_
    unfold blockError
    cases π (σ t.1 t.2.1, t.2.2) <;> split_ifs <;> norm_num
  positivity

/-- Exact characterization of zero single-block risk under `xorSummary`. -/
public theorem singleBlockRisk_xor_eq_zero_iff (π : BlockPolicy) :
    singleBlockRisk xorSummary π = 0 ↔
      π (false, false) ≠ .stop1 ∧ π (true, false) ≠ .stop0 ∧
      π (false, true) = .call ∧ π (true, true) = .call := by
  rw [singleBlockRisk_xor_eq]
  have h00 := errTarget0_nonneg (π (false, false))
  have h10 := errTarget1_nonneg (π (true, false))
  have h01 := errMixed_nonneg (π (false, true))
  have h11 := errMixed_nonneg (π (true, true))
  constructor
  · intro h
    have e00 : errTarget0 (π (false, false)) = 0 := by linarith
    have e10 : errTarget1 (π (true, false)) = 0 := by linarith
    have e01 : errMixed (π (false, true)) = 0 := by linarith
    have e11 : errMixed (π (true, true)) = 0 := by linarith
    exact ⟨(errTarget0_eq_zero_iff _).mp e00, (errTarget1_eq_zero_iff _).mp e10,
      (errMixed_eq_zero_iff _).mp e01, (errMixed_eq_zero_iff _).mp e11⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [(errTarget0_eq_zero_iff _).mpr h1, (errTarget1_eq_zero_iff _).mpr h2,
      (errMixed_eq_zero_iff _).mpr h3, (errMixed_eq_zero_iff _).mpr h4]
    norm_num

/-- Every zero-risk controller for `xorSummary` calls the expert on at least half of all queries. -/
public theorem half_le_singleBlockCallRate_xor_of_zeroRisk {π : BlockPolicy}
    (h : singleBlockRisk xorSummary π = 0) :
    (1 / 2 : ℝ) ≤ singleBlockCallRate xorSummary π := by
  obtain ⟨_, _, h01, h11⟩ := (singleBlockRisk_xor_eq_zero_iff π).mp h
  rw [singleBlockCallRate_xor_eq, h01, h11]
  have c00 := callInd_nonneg (π (false, false))
  have c10 := callInd_nonneg (π (true, false))
  norm_num [callInd] at *
  linarith

/-- `xorOptimalPolicy` attains zero single-block risk and exact call rate `1 / 2`. -/
public theorem xorOptimalPolicy_risk_and_callRate :
    singleBlockRisk xorSummary xorOptimalPolicy = 0 ∧
    singleBlockCallRate xorSummary xorOptimalPolicy = 1 / 2 := by
  constructor
  · rw [singleBlockRisk_xor_eq_zero_iff]
    simp [xorOptimalPolicy]
  · rw [singleBlockCallRate_xor_eq]
    norm_num [xorOptimalPolicy, callInd]

/-- Every zero-risk controller for `armBSummary` calls the expert on at least half of all
queries. -/
public theorem half_le_singleBlockCallRate_armB_of_zeroRisk {π : BlockPolicy}
    (h : singleBlockRisk armBSummary π = 0) :
    (1 / 2 : ℝ) ≤ singleBlockCallRate armBSummary π := by
  rw [singleBlockRisk_armB_eq] at h
  have h00 := errMixed_nonneg (π (false, false))
  have h10 := errMixed_nonneg (π (true, false))
  have h01 := errTarget0_nonneg (π (false, true))
  have h11 := errTarget1_nonneg (π (true, true))
  have e00 : π (false, false) = .call := (errMixed_eq_zero_iff _).mp (by linarith)
  have e10 : π (true, false) = .call := (errMixed_eq_zero_iff _).mp (by linarith)
  rw [singleBlockCallRate_armB_eq, e00, e10]
  have c01 := callInd_nonneg (π (false, true))
  have c11 := callInd_nonneg (π (true, true))
  norm_num [callInd] at *
  linarith

/-- `armBOptimalPolicy` attains zero single-block risk and exact call rate `1 / 2`. -/
public theorem armBOptimalPolicy_risk_and_callRate :
    singleBlockRisk armBSummary armBOptimalPolicy = 0 ∧
    singleBlockCallRate armBSummary armBOptimalPolicy = 1 / 2 := by
  constructor
  · rw [singleBlockRisk_armB_eq]
    norm_num [armBOptimalPolicy, errMixed, errTarget0, errTarget1]
  · rw [singleBlockCallRate_armB_eq]
    norm_num [armBOptimalPolicy, callInd]

/-- Exact risk–call-rate identity for `armGSummary`: for every deterministic controller,
single-block risk equals `(1 - singleBlockCallRate) / 2`. -/
public theorem singleBlockRisk_armG_eq_half_one_sub_callRate (π : BlockPolicy) :
    singleBlockRisk armGSummary π = (1 - singleBlockCallRate armGSummary π) / 2 := by
  rw [singleBlockRisk_armG_eq, singleBlockCallRate_armG_eq]
  linarith [errMixed_add_callInd (π (false, false)), errMixed_add_callInd (π (true, false)),
    errMixed_add_callInd (π (false, true)), errMixed_add_callInd (π (true, true))]

/-- Under `armGSummary`, zero risk is attained if and only if the controller always calls. -/
public theorem singleBlockRisk_armG_eq_zero_iff (π : BlockPolicy) :
    singleBlockRisk armGSummary π = 0 ↔ π = alwaysCallPolicy := by
  rw [singleBlockRisk_armG_eq]
  have h00 := errMixed_nonneg (π (false, false))
  have h10 := errMixed_nonneg (π (true, false))
  have h01 := errMixed_nonneg (π (false, true))
  have h11 := errMixed_nonneg (π (true, true))
  constructor
  · intro h
    have e00 : π (false, false) = .call := (errMixed_eq_zero_iff _).mp (by linarith)
    have e10 : π (true, false) = .call := (errMixed_eq_zero_iff _).mp (by linarith)
    have e01 : π (false, true) = .call := (errMixed_eq_zero_iff _).mp (by linarith)
    have e11 : π (true, true) = .call := (errMixed_eq_zero_iff _).mp (by linarith)
    funext ⟨z, p⟩
    cases z <;> cases p <;> simp [alwaysCallPolicy, e00, e10, e01, e11]
  · rintro rfl
    norm_num [alwaysCallPolicy, errMixed]

/-- Under `armGSummary`, any controller with call rate at most `1 / 2` has risk at least `1 / 4`. -/
public theorem quarter_le_singleBlockRisk_armG_of_callRate_le_half {π : BlockPolicy}
    (h : singleBlockCallRate armGSummary π ≤ 1 / 2) :
    (1 / 4 : ℝ) ≤ singleBlockRisk armGSummary π := by
  rw [singleBlockRisk_armG_eq_half_one_sub_callRate]
  linarith

/-- Under `xorSummary`, every STOP-only controller (never calling the expert) has single-block
risk at least `1 / 4`. -/
public theorem quarter_le_singleBlockRisk_xor_of_stopOnly {π : BlockPolicy}
    (h : ∀ x : Bool × Bool, π x ≠ .call) :
    (1 / 4 : ℝ) ≤ singleBlockRisk xorSummary π := by
  rw [singleBlockRisk_xor_eq]
  have h00 := errTarget0_nonneg (π (false, false))
  have h10 := errTarget1_nonneg (π (true, false))
  have h01 : errMixed (π (false, true)) = 1 := errMixed_of_ne_call (h (false, true))
  have h11 : errMixed (π (true, true)) = 1 := errMixed_of_ne_call (h (true, true))
  linarith

/-! ### 5. Full `k`-block optimality theorems -/

/-- Exact minimum zero-risk fee for Arm C (`xorSummary`, shared controller): `1.60 + 1.10 * k / 2`.
-/
public theorem armC_min_zeroRisk_fee_isLeast {k : ℕ} (hk : 0 < k) :
    IsLeast
      {f : ℝ | ∃ π : BlockPolicy,
        expectedRisk k xorSummary (sharedProfile k π) = 0 ∧
        f = expectedFee k xorSummary (sharedProfile k π)}
      ((8 / 5 : ℝ) + (11 / 10 : ℝ) * ((k : ℝ) / 2)) := by
  constructor
  · refine ⟨xorOptimalPolicy, ?_, ?_⟩
    · rw [expectedRisk_shared hk]
      exact xorOptimalPolicy_risk_and_callRate.1
    · rw [expectedFee_shared, xorOptimalPolicy_risk_and_callRate.2]
      ring
  · rintro f ⟨π, hr, rfl⟩
    rw [expectedRisk_shared hk] at hr
    have hc := half_le_singleBlockCallRate_xor_of_zeroRisk hr
    rw [expectedFee_shared]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

/-- Exact minimum zero-risk fee for Arm B (`armBSummary`, shared controller) ties Arm C. -/
public theorem armB_min_zeroRisk_fee_isLeast {k : ℕ} (hk : 0 < k) :
    IsLeast
      {f : ℝ | ∃ π : BlockPolicy,
        expectedRisk k armBSummary (sharedProfile k π) = 0 ∧
        f = expectedFee k armBSummary (sharedProfile k π)}
      ((8 / 5 : ℝ) + (11 / 10 : ℝ) * ((k : ℝ) / 2)) := by
  constructor
  · refine ⟨armBOptimalPolicy, ?_, ?_⟩
    · rw [expectedRisk_shared hk]
      exact armBOptimalPolicy_risk_and_callRate.1
    · rw [expectedFee_shared, armBOptimalPolicy_risk_and_callRate.2]
      ring
  · rintro f ⟨π, hr, rfl⟩
    rw [expectedRisk_shared hk] at hr
    have hc := half_le_singleBlockCallRate_armB_of_zeroRisk hr
    rw [expectedFee_shared]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

/-- Exact minimum zero-risk fee for Arm G (`armGSummary`, shared controller): `1.60 + 1.10 * k`,
equal to always-expert (Arm AE). -/
public theorem armG_min_zeroRisk_fee_isLeast {k : ℕ} (hk : 0 < k) :
    IsLeast
      {f : ℝ | ∃ π : BlockPolicy,
        expectedRisk k armGSummary (sharedProfile k π) = 0 ∧
        f = expectedFee k armGSummary (sharedProfile k π)}
      ((8 / 5 : ℝ) + (11 / 10 : ℝ) * (k : ℝ)) := by
  have hcall : singleBlockCallRate armGSummary alwaysCallPolicy = 1 := by
    rw [singleBlockCallRate_armG_eq]
    norm_num [alwaysCallPolicy, callInd]
  constructor
  · refine ⟨alwaysCallPolicy, ?_, ?_⟩
    · rw [expectedRisk_shared hk, singleBlockRisk_armG_eq_zero_iff]
    · rw [expectedFee_shared, hcall]
      ring
  · rintro f ⟨π, hr, rfl⟩
    rw [expectedRisk_shared hk, singleBlockRisk_armG_eq_zero_iff] at hr
    subst hr
    rw [expectedFee_shared, hcall]
    linarith

/-- Expected fee of the always-expert baseline (Arm AE) equals `1.60 + 1.10 * k`. -/
public theorem armAE_expectedFee (k : ℕ) (σ : SummaryFn) :
    expectedFee k σ (sharedProfile k alwaysCallPolicy) =
      (8 / 5 : ℝ) + (11 / 10 : ℝ) * (k : ℝ) := by
  rw [expectedFee_shared]
  have hcall : singleBlockCallRate σ alwaysCallPolicy = 1 := by
    unfold singleBlockCallRate
    rw [sum_blockInput]
    norm_num [blockCall, alwaysCallPolicy]
  rw [hcall]
  ring

/-- Under Arm C's minimum zero-risk fee budget, Arm G's exact minimum attainable risk is `1 / 4`. -/
public theorem armG_min_risk_under_armC_budget_isLeast {k : ℕ} (hk : 0 < k) :
    IsLeast
      {r : ℝ | ∃ π : BlockPolicy,
        expectedFee k armGSummary (sharedProfile k π) ≤
          (8 / 5 : ℝ) + (11 / 10 : ℝ) * ((k : ℝ) / 2) ∧
        r = expectedRisk k armGSummary (sharedProfile k π)}
      (1 / 4 : ℝ) := by
  let πHalf : BlockPolicy := fun (_, p) ↦ if p then .call else .stop0
  have hHalfCall : singleBlockCallRate armGSummary πHalf = 1 / 2 := by
    rw [singleBlockCallRate_armG_eq]
    norm_num [πHalf, callInd]
  constructor
  · refine ⟨πHalf, ?_, ?_⟩
    · rw [expectedFee_shared, hHalfCall]
      linarith
    · rw [expectedRisk_shared hk, singleBlockRisk_armG_eq_half_one_sub_callRate, hHalfCall]
      norm_num
  · rintro r ⟨π, hfee, rfl⟩
    rw [expectedFee_shared] at hfee
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hc : singleBlockCallRate armGSummary π ≤ 1 / 2 := by nlinarith
    rw [expectedRisk_shared hk]
    exact quarter_le_singleBlockRisk_armG_of_callRate_le_half hc

/-- Block-index-dependent control (Arm S) ties Arm C on minimum zero-risk fee for every `k > 0`. -/
public theorem armS_min_zeroRisk_fee_isLeast {k : ℕ} (hk : 0 < k) :
    IsLeast
      {f : ℝ | ∃ prof : Fin k → BlockPolicy,
        expectedRisk k xorSummary prof = 0 ∧ f = expectedFee k xorSummary prof}
      ((8 / 5 : ℝ) + (11 / 10 : ℝ) * ((k : ℝ) / 2)) := by
  constructor
  · refine ⟨sharedProfile k xorOptimalPolicy, ?_, ?_⟩
    · rw [expectedRisk_shared hk]
      exact xorOptimalPolicy_risk_and_callRate.1
    · rw [expectedFee_shared, xorOptimalPolicy_risk_and_callRate.2]
      ring
  · rintro f ⟨prof, hr, rfl⟩
    rw [expectedRisk_eq_avg_singleBlockRisk] at hr
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hsum0 : ∑ i : Fin k, singleBlockRisk xorSummary (prof i) = 0 :=
      (div_eq_zero_iff.mp hr).resolve_right hk_ne
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin k)), singleBlockRisk xorSummary (prof i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        singleBlockRisk_nonneg xorSummary (prof i)).mp hsum0
    have hcalls : (k : ℝ) / 2 ≤ ∑ i : Fin k, singleBlockCallRate xorSummary (prof i) := by
      have h1 : ∑ _i : Fin k, (1 / 2 : ℝ) ≤ ∑ i : Fin k, singleBlockCallRate xorSummary (prof i) :=
        Finset.sum_le_sum fun i _ ↦
          half_le_singleBlockCallRate_xor_of_zeroRisk (hall i (Finset.mem_univ i))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    rw [expectedFee_eq_base_add_sum_singleBlockCallRate]
    linarith

/-- Always-shallow control (Arm AS, STOP-only with `xorSummary`) has exact minimum risk `1 / 4`. -/
public theorem armAS_min_risk_isLeast {k : ℕ} (hk : 0 < k) :
    IsLeast
      {r : ℝ | ∃ π : BlockPolicy,
        (∀ x : Bool × Bool, π x ≠ .call) ∧
        r = expectedRisk k xorSummary (sharedProfile k π)}
      (1 / 4 : ℝ) := by
  let πStop : BlockPolicy := fun (z, p) ↦ if p then .stop0 else if z then .stop1 else .stop0
  constructor
  · refine ⟨πStop, ?_, ?_⟩
    · intro ⟨z, p⟩
      cases z <;> cases p <;> simp [πStop]
    · rw [expectedRisk_shared hk, singleBlockRisk_xor_eq]
      norm_num [πStop, errTarget0, errTarget1, errMixed]
  · rintro r ⟨π, hstop, rfl⟩
    rw [expectedRisk_shared hk]
    exact quarter_le_singleBlockRisk_xor_of_stopOnly hstop

/-! ### 6. Strict risk–fee frontier separation between Arm S and Arm C at `k = 2` -/

private lemma one_le_errMixed_add_of_callInd_add_le {a b : ControllerAction}
    (h : callInd a + callInd b ≤ 3 / 2) :
    1 ≤ errMixed a + errMixed b := by
  cases a <;> cases b <;> simp only [callInd, errMixed] at h ⊢ <;> linarith

/-- Although Arm S ties Arm C on minimum zero-risk fee, their full risk–fee frontiers do not
coincide: at `k = 2` and fee budget `97 / 40 = 2.425`, a block-index-dependent profile achieves
risk `1 / 16` whereas every shared controller within that fee budget has risk at least `1 / 8`. -/
public theorem armS_strictly_improves_frontier_k2 :
    (∃ prof : Fin 2 → BlockPolicy,
      expectedFee 2 xorSummary prof ≤ 97 / 40 ∧
      expectedRisk 2 xorSummary prof = 1 / 16) ∧
    (∀ π : BlockPolicy,
      expectedFee 2 xorSummary (sharedProfile 2 π) ≤ 97 / 40 →
      (1 / 8 : ℝ) ≤ expectedRisk 2 xorSummary (sharedProfile 2 π)) := by
  constructor
  · let πOne : BlockPolicy := fun (z, p) ↦
      match z, p with
      | false, false => .stop0
      | true, false => .stop1
      | false, true => .call
      | true, true => .stop0
    let prof : Fin 2 → BlockPolicy := ![xorOptimalPolicy, πOne]
    have hOneRisk : singleBlockRisk xorSummary πOne = 1 / 8 := by
      rw [singleBlockRisk_xor_eq]
      norm_num [πOne, errTarget0, errTarget1, errMixed]
    have hOneCall : singleBlockCallRate xorSummary πOne = 1 / 4 := by
      rw [singleBlockCallRate_xor_eq]
      norm_num [πOne, callInd]
    refine ⟨prof, ?_, ?_⟩
    · rw [expectedFee_eq_base_add_sum_singleBlockCallRate, Fin.sum_univ_two]
      change (8 / 5 : ℝ) + (11 / 10 : ℝ) *
        (singleBlockCallRate xorSummary xorOptimalPolicy + singleBlockCallRate xorSummary πOne) ≤
        97 / 40
      rw [xorOptimalPolicy_risk_and_callRate.2, hOneCall]
      norm_num
    · rw [expectedRisk_eq_avg_singleBlockRisk, Fin.sum_univ_two]
      change (singleBlockRisk xorSummary xorOptimalPolicy + singleBlockRisk xorSummary πOne) / 2 =
        1 / 16
      rw [xorOptimalPolicy_risk_and_callRate.1, hOneRisk]
      norm_num
  · intro π hfee
    rw [expectedFee_shared, singleBlockCallRate_xor_eq] at hfee
    have c00 := callInd_nonneg (π (false, false))
    have c10 := callInd_nonneg (π (true, false))
    have hcalls : callInd (π (false, true)) + callInd (π (true, true)) ≤ 3 / 2 := by
      norm_num at hfee
      linarith
    have herr := one_le_errMixed_add_of_callInd_add_le hcalls
    rw [expectedRisk_shared (by decide : 0 < 2), singleBlockRisk_xor_eq]
    have e00 := errTarget0_nonneg (π (false, false))
    have e10 := errTarget1_nonneg (π (true, false))
    linarith

/-! ### 7. Prespecified criteria G1, G2, G3 for `k ∈ {2, 3, 4}` -/

/-- Exact verification of prespecified criteria G1, G2, and G3 and all reported fees, fee gaps,
and constrained minimum risks for `k = 2, 3, 4`. -/
public theorem prespecified_criteria_G1_G2_G3_k234 :
    IsLeast {f : ℝ | ∃ π : BlockPolicy, expectedRisk 2 xorSummary (sharedProfile 2 π) = 0 ∧
      f = expectedFee 2 xorSummary (sharedProfile 2 π)} (27 / 10 : ℝ) ∧
    IsLeast {f : ℝ | ∃ π : BlockPolicy, expectedRisk 3 xorSummary (sharedProfile 3 π) = 0 ∧
      f = expectedFee 3 xorSummary (sharedProfile 3 π)} (13 / 4 : ℝ) ∧
    IsLeast {f : ℝ | ∃ π : BlockPolicy, expectedRisk 4 xorSummary (sharedProfile 4 π) = 0 ∧
      f = expectedFee 4 xorSummary (sharedProfile 4 π)} (19 / 5 : ℝ) ∧
    IsLeast {f : ℝ | ∃ π : BlockPolicy, expectedRisk 2 armGSummary (sharedProfile 2 π) = 0 ∧
      f = expectedFee 2 armGSummary (sharedProfile 2 π)} (19 / 5 : ℝ) ∧
    IsLeast {f : ℝ | ∃ π : BlockPolicy, expectedRisk 3 armGSummary (sharedProfile 3 π) = 0 ∧
      f = expectedFee 3 armGSummary (sharedProfile 3 π)} (49 / 10 : ℝ) ∧
    IsLeast {f : ℝ | ∃ π : BlockPolicy, expectedRisk 4 armGSummary (sharedProfile 4 π) = 0 ∧
      f = expectedFee 4 armGSummary (sharedProfile 4 π)} (6 : ℝ) ∧
    (19 / 5 : ℝ) - (27 / 10 : ℝ) = 11 / 10 ∧
    (49 / 10 : ℝ) - (13 / 4 : ℝ) = 33 / 20 ∧
    (6 : ℝ) - (19 / 5 : ℝ) = 11 / 5 ∧
    IsLeast {r : ℝ | ∃ π : BlockPolicy,
      expectedFee 2 armGSummary (sharedProfile 2 π) ≤ 27 / 10 ∧
      r = expectedRisk 2 armGSummary (sharedProfile 2 π)} (1 / 4 : ℝ) ∧
    IsLeast {r : ℝ | ∃ π : BlockPolicy,
      expectedFee 3 armGSummary (sharedProfile 3 π) ≤ 13 / 4 ∧
      r = expectedRisk 3 armGSummary (sharedProfile 3 π)} (1 / 4 : ℝ) ∧
    IsLeast {r : ℝ | ∃ π : BlockPolicy,
      expectedFee 4 armGSummary (sharedProfile 4 π) ≤ 19 / 5 ∧
      r = expectedRisk 4 armGSummary (sharedProfile 4 π)} (1 / 4 : ℝ) := by
  have hc2 := armC_min_zeroRisk_fee_isLeast (by decide : 0 < 2)
  have hc3 := armC_min_zeroRisk_fee_isLeast (by decide : 0 < 3)
  have hc4 := armC_min_zeroRisk_fee_isLeast (by decide : 0 < 4)
  have hg2 := armG_min_zeroRisk_fee_isLeast (by decide : 0 < 2)
  have hg3 := armG_min_zeroRisk_fee_isLeast (by decide : 0 < 3)
  have hg4 := armG_min_zeroRisk_fee_isLeast (by decide : 0 < 4)
  have hr2 := armG_min_risk_under_armC_budget_isLeast (by decide : 0 < 2)
  have hr3 := armG_min_risk_under_armC_budget_isLeast (by decide : 0 < 3)
  have hr4 := armG_min_risk_under_armC_budget_isLeast (by decide : 0 < 4)
  norm_num at hc2 hc3 hc4 hg2 hg3 hg4 hr2 hr3 hr4
  exact ⟨hc2, hc3, hc4, hg2, hg3, hg4, by norm_num, by norm_num, by norm_num, hr2, hr3, hr4⟩

end

end Papers.arxiv_2610_14413
