module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "The Thue-Morse Transform",
   arXiv:2604.06243, https://arxiv.org/abs/2604.06243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Order.Interval.Set.Defs
public import Papers.arxiv_2604_06243.Basic

import Mathlib.Data.Nat.Bitwise

/-!
# Generalized Evil and Odious Numbers: Composition Laws

This module formalizes Section 4 of Benoit Cloitre's
*The Thue-Morse Transform* (`arXiv:2604.06243`), establishing the pairing formulas and composition
laws for the generalized odious numbers `odiousSeq m` (`u_m`) and generalized evil numbers
`evilSeq m` (`v_m`) associated with each iterate `orbit m` (`a_m`).

## Main declarations

- `odiousSeq`, `evilSeq`, `uvSeq`: the generalized odious sequence `u_m = onePos (orbit m)`,
  the generalized evil sequence `v_m = zeroPos (orbit m)`, and their unified Boolean-indexed form
  `w_m^\alpha`.
- `odiousSeq_eq`, `evilSeq_eq`, `uvSeq_eq`: pairing formulas expressing `u_m(n)` and `v_m(n)`
  in terms of `a_m(2n)`.
- `correctionPeriod`, `correctionSet`, `correctionFn`: the periodic correction sets `C_m` and
  correction functions `c_m(n) = \bigoplus_{q \in C_m} b_q(n)`, together with periodicity,
  window characterization on `[0, P)`, explicit examples for `m = 1, \dots, 7`, and verification
  of the first `28` values for `m = 1, 2, 3, 4`.
- `orbit_four_mul_add_two`: step relation between `a_m(4n)` and `a_m(4n + 2)`.
- `xor_decide_land_even_shift`: bitwise XOR-mask shift lemma for even masks `M \ge 2`.
- `correctionFn_even`, `correctionFn_odd`: expressions for `c_m(n)` directly in terms of
  `a_m(4n)` and `a_m(2n)`.
- `uvSeq_comp` and the eight explicit composition identities (`odiousSeq_odiousSeq_even`,
  `evilSeq_evilSeq_even`, `odiousSeq_evilSeq_even`, `evilSeq_odiousSeq_even`,
  `odiousSeq_odiousSeq_odd`, `evilSeq_evilSeq_odd`, `odiousSeq_evilSeq_odd`,
  `evilSeq_odiousSeq_odd`).

## Source correspondence

- Section 4 (`\label{sec:composition}`, lines 578–909): entire module.
- `\label{lem:pairing-uv}`: `odiousSeq_eq`, `evilSeq_eq`, `uvSeq_eq`.
- Correction-set and function definition (lines 606–637): `correctionPeriod`, `correctionSet`,
  `periodic_mem_correctionSet`, `correctionSet_inter_Iio_even`, `correctionSet_odd`,
  `correctionFn`.
- Examples and `\label{tab:correction}` (lines 639–672): `correctionSet_one`, `correctionSet_three`,
  `mem_correctionSet_two`, `mem_correctionSet_three`, `correctionSet_five`,
  `mem_correctionSet_four`, `mem_correctionSet_five`, `correctionSet_seven`,
  `mem_correctionSet_six`, `mem_correctionSet_seven`, `table2_correctionFn_one`,
  `table2_correctionFn_two`, `table2_correctionFn_three`, `table2_correctionFn_four`.
- `\label{lem:am-4n2}`: `orbit_four_mul_add_two`.
- `\label{lem:mask-even-shift}`: `xor_decide_land_even_shift`.
- `\label{lem:correction-as-values}`: `correctionFn_even`, `correctionFn_odd`.
- `\label{thm:compositions-evil-odious}` and lines 892–909: `uvSeq_comp`,
  `odiousSeq_odiousSeq_even`, `evilSeq_evilSeq_even`, `odiousSeq_evilSeq_even`,
  `evilSeq_odiousSeq_even`, `odiousSeq_odiousSeq_odd`, `evilSeq_evilSeq_odd`,
  `odiousSeq_evilSeq_odd`, `evilSeq_odiousSeq_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_06243

/-! ### Local ZMod 2 and bitwise helpers -/

private lemma bool_eq_iff_zmod {a b : Bool} :
    a = b ↔ (if a then (1 : ZMod 2) else 0) = (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

private lemma xor_to_zmod (a b : Bool) :
    (if xor a b then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

private lemma decide_mod_two_to_zmod (k : ℕ) :
    (if decide (k % 2 = 1) then (1 : ZMod 2) else 0) = (k : ZMod 2) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have h : (k : ZMod 2) = 0 := by
      rw [← Nat.div_add_mod k 2, hk, add_zero]
      push_cast
      have : (2 : ZMod 2) = 0 := rfl
      simp [this]
    simp [hk, h]
  · have h : (k : ZMod 2) = 1 := by
      rw [← Nat.div_add_mod k 2, hk]
      push_cast
      have : (2 : ZMod 2) = 0 := rfl
      simp [this]
    simp [hk, h]

private lemma xorFinset_to_zmod (S : Finset ℕ) (n : ℕ) :
    (if xorFinset S n then (1 : ZMod 2) else 0) =
      ∑ p ∈ S, if n.testBit p then (1 : ZMod 2) else 0 := by
  rw [xorFinset_def, decide_mod_two_to_zmod, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases n.testBit p <;> simp

private lemma testBit_div_two_pow (n j r : ℕ) :
    (n / 2 ^ j).testBit r = n.testBit (r + j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  simp [Nat.div_div_eq_div_mul, pow_add, mul_comm (2 ^ j) (2 ^ r)]

private lemma testBit_mod_two_pow {x K i : ℕ} (hi : i < K) :
    (x % 2 ^ K).testBit i = x.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  congr 2
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hi
  have hx : x = x % 2 ^ K + 2 ^ i * (2 * q * (x / 2 ^ K)) := by
    calc
      x = x % 2 ^ K + 2 ^ K * (x / 2 ^ K) := (Nat.mod_add_div x (2 ^ K)).symm
      _ = x % 2 ^ K + 2 ^ (i + 1) * q * (x / 2 ^ K) := by rw [hq]
      _ = x % 2 ^ K + 2 ^ i * (2 * q * (x / 2 ^ K)) := by rw [pow_succ]; ring
  conv_rhs =>
    rw [hx, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), mul_assoc, Nat.add_mul_mod_self_left]

private lemma land_mod_two_pow_eq_of_lt {x y K : ℕ} (hy : y < 2 ^ K) :
    (x % 2 ^ K) &&& y = x &&& y := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_land, Nat.testBit_land]
  by_cases hi : i < K
  · rw [testBit_mod_two_pow hi]
  · have hlt : y < 2 ^ i := hy.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    simp [Nat.testBit_eq_false_of_lt hlt]

/-! ### Generalized odious and evil numbers and pairing formulas -/

/-- The generalized odious sequence `u_m(n)`, giving the position of the `n`-th `1` (`true`) in
the `m`-th iterate `orbit m`. -/
noncomputable def odiousSeq (m n : ℕ) : ℕ :=
  onePos (orbit m) n

/-- Definitional equation for `odiousSeq`. -/
theorem odiousSeq_def (m n : ℕ) : odiousSeq m n = onePos (orbit m) n := rfl

/-- The generalized evil sequence `v_m(n)`, giving the position of the `n`-th `0` (`false`) in
the `m`-th iterate `orbit m`. -/
noncomputable def evilSeq (m n : ℕ) : ℕ :=
  zeroPos (orbit m) n

/-- Definitional equation for `evilSeq`. -/
theorem evilSeq_def (m n : ℕ) : evilSeq m n = zeroPos (orbit m) n := rfl

/-- Unified Boolean-indexed notation `w_m^\alpha(n)` for `evilSeq m n` (`\alpha = false`) and
`odiousSeq m n` (`\alpha = true`). -/
noncomputable def uvSeq (m : ℕ) (α : Bool) (n : ℕ) : ℕ :=
  if α then odiousSeq m n else evilSeq m n

/-- Definitional equation for `uvSeq`. -/
theorem uvSeq_def (m : ℕ) (α : Bool) (n : ℕ) :
    uvSeq m α n = if α then odiousSeq m n else evilSeq m n := rfl

/-- Evaluation of `uvSeq` at `false` gives `evilSeq`. -/
@[simp, grind =]
theorem uvSeq_false (m n : ℕ) : uvSeq m false n = evilSeq m n := rfl

/-- Evaluation of `uvSeq` at `true` gives `odiousSeq`. -/
@[simp, grind =]
theorem uvSeq_true (m n : ℕ) : uvSeq m true n = odiousSeq m n := rfl

/-- Pairing formula for generalized odious numbers: for `m ≥ 1`,
`odiousSeq m n = 2 * n + 1 - (orbit m (2 * n)).toNat`. -/
theorem odiousSeq_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    odiousSeq m n = 2 * n + 1 - (orbit m (2 * n)).toNat := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [odiousSeq_def, onePos_pairBalanced (isPairBalanced_orbit (k + 1)) n]
  cases orbit (k + 1) (2 * n) <;> simp

/-- Pairing formula for generalized evil numbers: for `m ≥ 1`,
`evilSeq m n = 2 * n + (orbit m (2 * n)).toNat`. -/
theorem evilSeq_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    evilSeq m n = 2 * n + (orbit m (2 * n)).toNat := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [evilSeq_def, zeroPos_pairBalanced (isPairBalanced_orbit (k + 1)) n]
  cases orbit (k + 1) (2 * n) <;> simp

/-- Unified pairing formula: `uvSeq m α n = 2 * n + (xor (orbit m (2 * n)) α).toNat`. -/
theorem uvSeq_eq (m : ℕ) (α : Bool) (n : ℕ) :
    uvSeq m α n = 2 * n + (xor (orbit m (2 * n)) α).toNat := by
  cases α
  · rw [uvSeq_false, evilSeq_def, zeroPos_pairBalanced (isPairBalanced_orbit m) n]
    cases orbit m (2 * n) <;> rfl
  · rw [uvSeq_true, odiousSeq_def, onePos_pairBalanced (isPairBalanced_orbit m) n]
    cases orbit m (2 * n) <;> rfl

/-! ### Correction sets and correction functions -/

/-- Period `P = 2 ^ ⌈log₂ m⌉` associated with an even level `m ≥ 2` (or with `m - 1` for odd
`m ≥ 3`, and `1` for `m ≤ 1`). -/
def correctionPeriod (m : ℕ) : ℕ :=
  if m ≤ 1 then 1
  else if m % 2 = 0 then 2 ^ Nat.clog 2 m
  else 2 ^ Nat.clog 2 (m - 1)

/-- Definitional equation for `correctionPeriod`. -/
theorem correctionPeriod_def (m : ℕ) :
    correctionPeriod m =
      if m ≤ 1 then 1
      else if m % 2 = 0 then 2 ^ Nat.clog 2 m
      else 2 ^ Nat.clog 2 (m - 1) := rfl

/-- The periodic correction set `C_m ⊂ ℕ`: empty for `m = 1`, periodic with period
`P = 2 ^ ⌈log₂ m⌉` and condition `(q % P + 2) &&& (m - 1) = 0` for even `m ≥ 2`, and equal to
`C_{m - 1}` for odd `m ≥ 3`. -/
def correctionSet (m : ℕ) : Set ℕ :=
  {q | 2 ≤ m ∧ (q % correctionPeriod m + 2) &&& ((if m % 2 = 0 then m else m - 1) - 1) = 0}

/-- Definitional characterization of membership in `correctionSet`. -/
theorem mem_correctionSet_def (m q : ℕ) :
    q ∈ correctionSet m ↔
      2 ≤ m ∧ (q % correctionPeriod m + 2) &&& ((if m % 2 = 0 then m else m - 1) - 1) = 0 :=
  Iff.rfl

/-- Decidability of membership in `correctionSet m`. -/
instance instDecidableMemCorrectionSet (m : ℕ) : DecidablePred (· ∈ correctionSet m) :=
  fun q ↦ inferInstanceAs
    (Decidable
      (2 ≤ m ∧ (q % correctionPeriod m + 2) &&& ((if m % 2 = 0 then m else m - 1) - 1) = 0))

/-- For `m = 0`, `correctionSet 0 = ∅`. -/
@[simp, grind =]
theorem correctionSet_zero : correctionSet 0 = ∅ := by
  ext q
  simp [mem_correctionSet_def]

/-- For `m = 1`, `correctionSet 1 = ∅`. -/
@[simp, grind =]
theorem correctionSet_one : correctionSet 1 = ∅ := by
  ext q
  simp [mem_correctionSet_def]

/-- Characterization of `correctionSet m` for even `m ≥ 2`. -/
theorem mem_correctionSet_even {m q : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    q ∈ correctionSet m ↔ (q % 2 ^ Nat.clog 2 m + 2) &&& (m - 1) = 0 := by
  have hmod : m % 2 = 0 := Nat.even_iff.mp heven
  have hnot : ¬ m ≤ 1 := by omega
  simp [mem_correctionSet_def, correctionPeriod_def, hm, hnot, hmod]

/-- Alternative characterization of `correctionSet m` for even `m ≥ 2` without modular reduction:
`q ∈ correctionSet m ↔ (q + 2) &&& (m - 1) = 0`. -/
theorem mem_correctionSet_even_iff_add_two {m q : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    q ∈ correctionSet m ↔ (q + 2) &&& (m - 1) = 0 := by
  rw [mem_correctionSet_even hm heven]
  let P := 2 ^ Nat.clog 2 m
  have hmP : m ≤ P := Nat.le_pow_clog Nat.one_lt_two m
  have hlt : m - 1 < P := by omega
  have hL : (q % P + 2) &&& (m - 1) = ((q % P + 2) % P) &&& (m - 1) :=
    (land_mod_two_pow_eq_of_lt hlt).symm
  have hR : (q + 2) &&& (m - 1) = ((q + 2) % P) &&& (m - 1) :=
    (land_mod_two_pow_eq_of_lt hlt).symm
  have hmod : (q % P + 2) % P = (q + 2) % P := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hL, hmod, ← hR]

/-- For even `m ≥ 2`, membership in `correctionSet m` is periodic with period `2 ^ Nat.clog 2 m`. -/
theorem periodic_mem_correctionSet {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    Function.Periodic (· ∈ correctionSet m) (2 ^ Nat.clog 2 m) := by
  intro q
  dsimp only
  refine propext ?_
  rw [mem_correctionSet_even hm heven, mem_correctionSet_even hm heven, Nat.add_mod_right]

/-- Window characterization of `correctionSet m` on `[0, P)` for even `m ≥ 2`. -/
theorem correctionSet_inter_Iio_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    correctionSet m ∩ Set.Iio (2 ^ Nat.clog 2 m) =
      {q | q < 2 ^ Nat.clog 2 m ∧ (q + 2) &&& (m - 1) = 0} := by
  ext q
  simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, hlt⟩
    rw [mem_correctionSet_even_iff_add_two hm heven] at hq
    exact ⟨hlt, hq⟩
  · rintro ⟨hlt, hq⟩
    refine ⟨?_, hlt⟩
    rwa [mem_correctionSet_even_iff_add_two hm heven]

/-- For odd `m ≥ 3`, `correctionSet m = correctionSet (m - 1)`. -/
theorem correctionSet_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    correctionSet m = correctionSet (m - 1) := by
  have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd
  have hne : m % 2 ≠ 0 := by omega
  have heven : Even (m - 1) := Nat.even_iff.mpr (by omega)
  have h2 : 2 ≤ m := by omega
  have h2' : 2 ≤ m - 1 := by omega
  have hnot1 : ¬ m ≤ 1 := by omega
  have hnot2 : ¬ m - 1 ≤ 1 := by omega
  have hmod' : (m - 1) % 2 = 0 := Nat.even_iff.mp heven
  ext q
  simp [mem_correctionSet_def, correctionPeriod_def, h2, h2', hne, hnot1, hnot2, hmod']

/-- For odd `m ≥ 3`, membership in `correctionSet m` is periodic with period
`2 ^ Nat.clog 2 (m - 1)`. -/
theorem periodic_mem_correctionSet_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    Function.Periodic (· ∈ correctionSet m) (2 ^ Nat.clog 2 (m - 1)) := by
  have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd
  rw [correctionSet_odd hm hodd]
  exact periodic_mem_correctionSet (by omega) (Nat.even_iff.mpr (by omega))

/-- The correction function `c_m(n) = \bigoplus_{q \in C_m} b_q(n)`. -/
def correctionFn (m n : ℕ) : Bool :=
  xorFinset ((Finset.range (n + 1)).filter fun q ↦ q ∈ correctionSet m) n

/-- Definitional equation for `correctionFn`. -/
theorem correctionFn_def (m n : ℕ) :
    correctionFn m n = xorFinset ((Finset.range (n + 1)).filter fun q ↦ q ∈ correctionSet m) n :=
  rfl

/-- At `m = 0`, `correctionFn 0 n = false`. -/
@[simp, grind =]
theorem correctionFn_zero_left (n : ℕ) : correctionFn 0 n = false := by
  simp [correctionFn_def, correctionSet_zero, xorFinset_def]

/-- At `m = 1`, `correctionFn 1 n = false`. -/
@[simp, grind =]
theorem correctionFn_one (n : ℕ) : correctionFn 1 n = false := by
  simp [correctionFn_def, correctionSet_one, xorFinset_def]

/-- At `n = 0`, `correctionFn m 0 = false`. -/
@[simp, grind =]
theorem correctionFn_zero (m : ℕ) : correctionFn m 0 = false := by
  simp [correctionFn_def, xorFinset_def]

/-- For odd `m ≥ 3`, `correctionFn m n = correctionFn (m - 1) n`. -/
theorem correctionFn_odd_eq {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (n : ℕ) :
    correctionFn m n = correctionFn (m - 1) n := by
  simp only [correctionFn_def, correctionSet_odd hm hodd]

/-- Invariance of `correctionFn` under replacing the range bound by any `N` with `n < 2 ^ N`. -/
theorem correctionFn_eq_xorFinset_of_lt_two_pow {m n N : ℕ} (hN : n < 2 ^ N) :
    correctionFn m n = xorFinset ((Finset.range N).filter fun q ↦ q ∈ correctionSet m) n := by
  have hset :
      ((Finset.range (n + 1)).filter fun q ↦ q ∈ correctionSet m).filter (fun q ↦ n.testBit q) =
        ((Finset.range N).filter fun q ↦ q ∈ correctionSet m).filter (fun q ↦ n.testBit q) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hq⟩, hbit⟩
      refine ⟨⟨?_, hq⟩, hbit⟩
      by_contra! hle
      have hlt : n < 2 ^ q := hN.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hle)
      rw [Nat.testBit_eq_false_of_lt hlt] at hbit
      exact absurd hbit (by decide)
    · rintro ⟨⟨_, hq⟩, hbit⟩
      refine ⟨⟨?_, hq⟩, hbit⟩
      by_contra! hle
      have hn : n < 2 ^ (n + 1) := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
      have hlt : n < 2 ^ q := hn.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hle)
      rw [Nat.testBit_eq_false_of_lt hlt] at hbit
      exact absurd hbit (by decide)
  rw [correctionFn_def, xorFinset_def, xorFinset_def, hset]

/-- Invariance of `correctionFn` under enlarging the range bound past `n`. -/
theorem correctionFn_eq_xorFinset_of_le {m n N : ℕ} (hN : n + 1 ≤ N) :
    correctionFn m n = xorFinset ((Finset.range N).filter fun q ↦ q ∈ correctionSet m) n :=
  correctionFn_eq_xorFinset_of_lt_two_pow
    ((Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two hN))

/-! ### Explicit examples of correction sets and small values -/

/-- The correction sets at `m = 2` and `m = 3` coincide. -/
theorem correctionSet_three : correctionSet 3 = correctionSet 2 :=
  correctionSet_odd (by decide) (by decide)

/-- `q ∈ correctionSet 2` if and only if `q` is even. -/
theorem mem_correctionSet_two (q : ℕ) : q ∈ correctionSet 2 ↔ q % 2 = 0 := by
  rw [mem_correctionSet_even (by decide) (by decide)]
  have hclog : Nat.clog 2 2 = 1 := by decide
  rw [hclog, pow_one]
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]

/-- `q ∈ correctionSet 3` if and only if `q` is even. -/
theorem mem_correctionSet_three (q : ℕ) : q ∈ correctionSet 3 ↔ q % 2 = 0 := by
  rw [correctionSet_three, mem_correctionSet_two]

/-- The correction sets at `m = 4` and `m = 5` coincide. -/
theorem correctionSet_five : correctionSet 5 = correctionSet 4 :=
  correctionSet_odd (by decide) (by decide)

/-- `q ∈ correctionSet 4` if and only if `q % 4 = 2`. -/
theorem mem_correctionSet_four (q : ℕ) : q ∈ correctionSet 4 ↔ q % 4 = 2 := by
  rw [mem_correctionSet_even (by decide) (by decide)]
  have hclog : Nat.clog 2 4 = 2 := by decide
  rw [hclog]
  have hmod : q % 4 < 4 := Nat.mod_lt q (by decide)
  rcases (show q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 by omega) with
    h | h | h | h <;> simp [h]

/-- `q ∈ correctionSet 5` if and only if `q % 4 = 2`. -/
theorem mem_correctionSet_five (q : ℕ) : q ∈ correctionSet 5 ↔ q % 4 = 2 := by
  rw [correctionSet_five, mem_correctionSet_four]

/-- The correction sets at `m = 6` and `m = 7` coincide. -/
theorem correctionSet_seven : correctionSet 7 = correctionSet 6 :=
  correctionSet_odd (by decide) (by decide)

/-- `q ∈ correctionSet 6` if and only if `q % 8 = 0` or `q % 8 = 6`. -/
theorem mem_correctionSet_six (q : ℕ) : q ∈ correctionSet 6 ↔ q % 8 = 0 ∨ q % 8 = 6 := by
  rw [mem_correctionSet_even (by decide) (by decide)]
  have hclog : Nat.clog 2 6 = 3 := by decide
  rw [hclog]
  have hmod : q % 8 < 8 := Nat.mod_lt q (by decide)
  rcases (show q % 8 = 0 ∨ q % 8 = 1 ∨ q % 8 = 2 ∨ q % 8 = 3 ∨
      q % 8 = 4 ∨ q % 8 = 5 ∨ q % 8 = 6 ∨ q % 8 = 7 by omega) with
    h | h | h | h | h | h | h | h <;> simp [h]

/-- `q ∈ correctionSet 7` if and only if `q % 8 = 0` or `q % 8 = 6`. -/
theorem mem_correctionSet_seven (q : ℕ) : q ∈ correctionSet 7 ↔ q % 8 = 0 ∨ q % 8 = 6 := by
  rw [correctionSet_seven, mem_correctionSet_six]

/-- Verification of the first `28` values (`0..27`) of `correctionFn 1`. -/
theorem table2_correctionFn_one :
    (List.range 28).map (correctionFn 1) = List.replicate 28 false := by
  decide

/-- Verification of the first `28` values (`0..27`) of `correctionFn 2`. -/
theorem table2_correctionFn_two :
    (List.range 28).map (correctionFn 2) =
      [false, true, false, true, true, false, true, false,
       false, true, false, true, true, false, true, false,
       true, false, true, false, false, true, false, true,
       true, false, true, false] := by
  decide

/-- Verification of the first `28` values (`0..27`) of `correctionFn 3`. -/
theorem table2_correctionFn_three :
    (List.range 28).map (correctionFn 3) =
      [false, true, false, true, true, false, true, false,
       false, true, false, true, true, false, true, false,
       true, false, true, false, false, true, false, true,
       true, false, true, false] := by
  decide

/-- Verification of the first `28` values (`0..27`) of `correctionFn 4`. -/
theorem table2_correctionFn_four :
    (List.range 28).map (correctionFn 4) =
      [false, false, false, false, true, true, true, true,
       false, false, false, false, true, true, true, true,
       false, false, false, false, true, true, true, true,
       false, false, false, false] := by
  decide

/-! ### Bitwise lemmas and correction values in terms of `orbit` -/

private lemma land_one_eq_zero_iff {k : ℕ} : 1 &&& k = 0 ↔ k % 2 = 0 := by
  rw [Nat.land_comm, Nat.and_one_is_mod]

/-- Relation between `orbit m (4 * n + 2)` and `orbit m (4 * n)` for `m ≥ 1`. -/
theorem orbit_four_mul_add_two {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    orbit m (4 * n + 2) = xor (orbit m (4 * n)) (decide (m % 2 = 1)) := by
  let N := 4 * n + 3
  have hlt1 : 4 * n + 2 < 2 ^ N :=
    Nat.lt_trans (Nat.lt_succ_self (4 * n + 2)) Nat.lt_two_pow_self
  have hlt0 : 4 * n < 2 ^ N := (by omega : 4 * n < 4 * n + 2).trans hlt1
  rw [bool_eq_iff_zmod, xor_to_zmod, orbit_eq_binXorMask hm, orbit_eq_binXorMask hm,
    binXorMask_eq_xorFinset_of_lt_two_pow hlt1, binXorMask_eq_xorFinset_of_lt_two_pow hlt0,
    xorFinset_to_zmod, xorFinset_to_zmod, Finset.sum_filter, Finset.sum_filter]
  have hN1 : 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hdiff :
      ∑ p ∈ Finset.range N,
          (if p &&& (m - 1) = 0 then if (4 * n + 2).testBit p then (1 : ZMod 2) else 0 else 0) -
        ∑ p ∈ Finset.range N,
          (if p &&& (m - 1) = 0 then if (4 * n).testBit p then (1 : ZMod 2) else 0 else 0) =
        if decide (m % 2 = 1) then (1 : ZMod 2) else 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
    · have hb1 : (4 * n + 2).testBit 1 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_one, show (4 * n + 2) / 2 % 2 = 1 by omega]
        rfl
      have hb0 : (4 * n).testBit 1 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_one, show 4 * n / 2 % 2 = 0 by omega]
        rfl
      have heq : 1 &&& (m - 1) = 0 ↔ m % 2 = 1 := by
        rw [land_one_eq_zero_iff]
        omega
      rw [hb1, hb0]
      by_cases h1 : m % 2 = 1
      · have h1' : 1 &&& (m - 1) = 0 := heq.mpr h1
        rw [ite_eq_left h1', ite_eq_left (decide_eq_true h1)]
        simp
      · have h1' : 1 &&& (m - 1) ≠ 0 := fun hc ↦ h1 (heq.mp hc)
        have h1d : decide (m % 2 = 1) ≠ true := by simp [h1]
        rw [ite_eq_right h1', ite_eq_right h1', ite_eq_right h1d, sub_self]
    · intro p _ hp1
      have hbit : (4 * n + 2).testBit p = (4 * n).testBit p := by
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · rw [Nat.testBit_zero, Nat.testBit_zero,
            show (4 * n + 2) % 2 = 0 by omega, show 4 * n % 2 = 0 by omega]
        · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            add_comm q 2, pow_add, show 2 ^ 2 = 4 by decide, ← Nat.div_div_eq_div_mul,
            ← Nat.div_div_eq_div_mul, show (4 * n + 2) / 4 = n by omega,
            show 4 * n / 4 = n by omega]
      rw [hbit, sub_self]
    · intro hc
      exact absurd hN1 hc
  have hadd := congrArg (· + ∑ p ∈ Finset.range N,
      if p &&& (m - 1) = 0 then if (4 * n).testBit p then (1 : ZMod 2) else 0 else 0) hdiff
  simpa [sub_add_cancel, add_comm] using hadd

private lemma bit_false_eq (k : ℕ) : Nat.bit false k = 2 * k := by
  simp [Nat.bit]

private lemma bit_true_eq (k : ℕ) : Nat.bit true k = 2 * k + 1 := by
  simp [Nat.bit]

private lemma land_two_mul_bit (X K : ℕ) : (2 * X) &&& (2 * K) = 2 * (X &&& K) := by
  rw [← bit_false_eq X, ← bit_false_eq K, Nat.land_bit, Bool.and_self, bit_false_eq]

private lemma land_two_mul_add_one_two_mul (X K : ℕ) :
    (2 * X + 1) &&& (2 * K) = 2 * (X &&& K) := by
  rw [← bit_true_eq X, ← bit_false_eq K, Nat.land_bit, Bool.and_false, bit_false_eq]

private lemma land_two_mul_two_mul_add_one (X K : ℕ) :
    (2 * X) &&& (2 * K + 1) = 2 * (X &&& K) := by
  rw [← bit_false_eq X, ← bit_true_eq K, Nat.land_bit, Bool.false_and, bit_false_eq]

private lemma land_two_mul_add_one_ne_zero (X K : ℕ) :
    (2 * X + 1) &&& (2 * K + 1) ≠ 0 := by
  rw [← bit_true_eq X, ← bit_true_eq K, Nat.land_bit, Bool.and_self, bit_true_eq]
  omega

/-- Bitwise XOR-mask shift identity for even masks `M ≥ 2` and integers `x ≥ 1`. -/
theorem xor_decide_land_even_shift {M x : ℕ} (hM : 2 ≤ M) (hMeven : Even M) (hx : 1 ≤ x) :
    xor (decide (x &&& M = 0)) (decide ((x - 1) &&& M = 0)) = decide (x &&& (M - 1) = 0) := by
  induction M using Nat.strong_induction_on generalizing x with
  | ind M ih =>
    obtain ⟨K, rfl⟩ : ∃ K, M = 2 * K := by
      obtain ⟨k, rfl⟩ := hMeven
      exact ⟨k, by omega⟩
    have hKpos : 1 ≤ K := by omega
    rcases Nat.even_or_odd' x with ⟨X, rfl | rfl⟩
    · have hXpos : 1 ≤ X := by omega
      have hx1 : 2 * X - 1 = 2 * (X - 1) + 1 := by omega
      have hM1 : 2 * K - 1 = 2 * (K - 1) + 1 := by omega
      rw [hx1, hM1, land_two_mul_bit, land_two_mul_add_one_two_mul, land_two_mul_two_mul_add_one]
      have hmul2 : ∀ a, 2 * a = 0 ↔ a = 0 := fun a ↦ by omega
      simp only [hmul2]
      rcases Nat.even_or_odd' K with ⟨q, rfl | rfl⟩
      · have hK2 : 2 ≤ 2 * q := by omega
        exact ih (2 * q) (by omega) hK2 (even_two_mul q) hXpos
      · rcases Nat.even_or_odd' X with ⟨Y, rfl | rfl⟩
        · have hYpos : 1 ≤ Y := by omega
          have hX1 : 2 * Y - 1 = 2 * (Y - 1) + 1 := by omega
          have h2q : 2 * q + 1 - 1 = 2 * q := by omega
          rw [hX1, h2q, land_two_mul_two_mul_add_one, land_two_mul_bit]
          have hne : (2 * (Y - 1) + 1) &&& (2 * q + 1) ≠ 0 :=
            land_two_mul_add_one_ne_zero (Y - 1) q
          simp [hne, hmul2]
        · have hX1 : 2 * Y + 1 - 1 = 2 * Y := by omega
          have h2q : 2 * q + 1 - 1 = 2 * q := by omega
          rw [hX1, h2q, land_two_mul_two_mul_add_one, land_two_mul_add_one_two_mul]
          have hne : (2 * Y + 1) &&& (2 * q + 1) ≠ 0 :=
            land_two_mul_add_one_ne_zero Y q
          simp [hne, hmul2]
    · have hx1 : 2 * X + 1 - 1 = 2 * X := by omega
      have hM1 : 2 * K - 1 = 2 * (K - 1) + 1 := by omega
      rw [hx1, hM1, land_two_mul_add_one_two_mul, land_two_mul_bit, Bool.xor_self]
      have hne : (2 * X + 1) &&& (2 * (K - 1) + 1) ≠ 0 :=
        land_two_mul_add_one_ne_zero X (K - 1)
      simp [hne]

private lemma orbit_four_mul_eq_zmod {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (if orbit m (4 * n) then (1 : ZMod 2) else 0) =
      ∑ q ∈ Finset.range (n + 1),
        if (q + 2) &&& (m - 1) = 0 then (if n.testBit q then (1 : ZMod 2) else 0) else 0 := by
  have hn : n < 2 ^ (n + 1) := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
  have h4n : 4 * n < 2 ^ (n + 3) := by
    calc
      4 * n < 4 * 2 ^ (n + 1) := by omega
      _ = 2 ^ (n + 3) := by rw [pow_add]; ring
  rw [orbit_eq_binXorMask hm, binXorMask_eq_xorFinset_of_lt_two_pow h4n, xorFinset_to_zmod,
    Finset.sum_filter, show n + 3 = (n + 1) + 2 by omega, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have hb0 : (4 * n).testBit 0 = false := by
    rw [Nat.testBit_zero, show 4 * n % 2 = 0 by omega]
    rfl
  have hb1 : (4 * n).testBit 1 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_one, show 4 * n / 2 % 2 = 0 by omega]
    rfl
  rw [hb0, hb1]
  simp only [Bool.false_eq_true, ↓reduceIte, ite_self, add_zero]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq : (4 * n).testBit (q + 1 + 1) = n.testBit q := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      show q + 1 + 1 = 2 + q by omega, pow_add, show 2 ^ 2 = 4 by decide,
      ← Nat.div_div_eq_div_mul, show 4 * n / 4 = n by omega]
  rw [hq, show q + 1 + 1 = q + 2 by omega]

private lemma orbit_two_mul_eq_zmod {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (if orbit m (2 * n) then (1 : ZMod 2) else 0) =
      ∑ q ∈ Finset.range (n + 1),
        if (q + 1) &&& (m - 1) = 0 then (if n.testBit q then (1 : ZMod 2) else 0) else 0 := by
  have hn : n < 2 ^ (n + 1) := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
  have h2n : 2 * n < 2 ^ (n + 2) := by
    calc
      2 * n < 2 * 2 ^ (n + 1) := by omega
      _ = 2 ^ (n + 2) := by rw [pow_succ']; ring
  rw [orbit_eq_binXorMask hm, binXorMask_eq_xorFinset_of_lt_two_pow h2n, xorFinset_to_zmod,
    Finset.sum_filter, show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ']
  have hb0 : (2 * n).testBit 0 = false := by
    rw [Nat.testBit_zero, show 2 * n % 2 = 0 by omega]
    rfl
  rw [hb0]
  simp only [Bool.false_eq_true, ↓reduceIte, ite_self, add_zero]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq : (2 * n).testBit (q + 1) = n.testBit q := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      add_comm q 1, pow_add, pow_one, ← Nat.div_div_eq_div_mul,
      show 2 * n / 2 = n by omega]
  rw [hq]

/-- For even `m ≥ 1`, the correction function equals `orbit m (4 * n)`. -/
theorem correctionFn_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m) (n : ℕ) :
    correctionFn m n = orbit m (4 * n) := by
  have hm2 : 2 ≤ m := by
    obtain ⟨k, rfl⟩ := heven
    omega
  rw [bool_eq_iff_zmod, correctionFn_def, xorFinset_to_zmod, Finset.sum_filter,
    orbit_four_mul_eq_zmod hm n]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q ∈ correctionSet m
  · have hq' : (q + 2) &&& (m - 1) = 0 :=
      (mem_correctionSet_even_iff_add_two hm2 heven).mp hq
    rw [ite_eq_left hq, ite_eq_left hq']
  · have hq' : (q + 2) &&& (m - 1) ≠ 0 :=
      mt (mem_correctionSet_even_iff_add_two hm2 heven).mpr hq
    rw [ite_eq_right hq, ite_eq_right hq']

/-- For odd `m ≥ 1`, `correctionFn m n = xor (orbit m (4 * n)) (orbit m (2 * n))`. -/
theorem correctionFn_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) (n : ℕ) :
    correctionFn m n = xor (orbit m (4 * n)) (orbit m (2 * n)) := by
  rcases eq_or_lt_of_le hm with rfl | hm1
  · rw [correctionFn_one, orbit_one_eq_thueMorse]
    have h4 : TauCeti.thueMorse (4 * n) = TauCeti.thueMorse (2 * n) := by
      rw [show 4 * n = 2 * (2 * n) by omega, TauCeti.thueMorse_two_mul]
    rw [h4, Bool.xor_self]
  · have hm3 : 3 ≤ m := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    have hm1_even : Even (m - 1) := Nat.even_iff.mpr (by
      obtain ⟨k, rfl⟩ := hodd
      omega)
    have hm1_ge2 : 2 ≤ m - 1 := by omega
    rw [bool_eq_iff_zmod, xor_to_zmod, correctionFn_def, xorFinset_to_zmod, Finset.sum_filter,
      orbit_four_mul_eq_zmod hm n, orbit_two_mul_eq_zmod hm n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hshift := xor_decide_land_even_shift (M := m - 1) (x := q + 2) hm1_ge2 hm1_even (by omega)
    rw [show q + 2 - 1 = q + 1 by omega, show m - 1 - 1 = m - 2 by omega] at hshift
    have hmem : q ∈ correctionSet m ↔ (q + 2) &&& (m - 2) = 0 := by
      rw [correctionSet_odd hm3 hodd, mem_correctionSet_even_iff_add_two hm1_ge2 hm1_even,
        show m - 1 - 1 = m - 2 by omega]
    have hcond :
        (if (q + 2) &&& (m - 2) = 0 then (1 : ZMod 2) else 0) =
          (if (q + 2) &&& (m - 1) = 0 then 1 else 0) +
            (if (q + 1) &&& (m - 1) = 0 then 1 else 0) := by
      have h1 := xor_to_zmod (decide ((q + 2) &&& (m - 1) = 0)) (decide ((q + 1) &&& (m - 1) = 0))
      rw [hshift] at h1
      simpa only [decide_eq_true_eq] using h1
    cases htb : n.testBit q
    · simp only [Bool.false_eq_true, ↓reduceIte, ite_self, add_zero]
    · simp only [↓reduceIte]
      by_cases hc : (q + 2) &&& (m - 2) = 0
      · have hq : q ∈ correctionSet m := hmem.mpr hc
        have hcond' :
            (if (q + 2) &&& (m - 1) = 0 then (1 : ZMod 2) else 0) +
              (if (q + 1) &&& (m - 1) = 0 then 1 else 0) = 1 := by
          rw [ite_eq_left hc] at hcond
          exact hcond.symm
        rw [ite_eq_left hq, hcond']
      · have hq : q ∉ correctionSet m := fun h ↦ hc (hmem.mp h)
        have hcond' :
            (if (q + 2) &&& (m - 1) = 0 then (1 : ZMod 2) else 0) +
              (if (q + 1) &&& (m - 1) = 0 then 1 else 0) = 0 := by
          rw [ite_eq_right hc] at hcond
          exact hcond.symm
        rw [ite_eq_right hq, hcond']

/-! ### Composition laws for generalized evil and odious numbers -/

/-- General composition law for `uvSeq m α (uvSeq m β n)`:
for `m ≥ 1`, `α β : Bool`, and `n : ℕ`,
`uvSeq m α (uvSeq m β n) = 2 * uvSeq m β n + (xor (correctionFn m n) (xor α (ε_m && β))).toNat`,
where `ε_m = decide (m % 2 = 1)`. -/
theorem uvSeq_comp {m : ℕ} (hm : 1 ≤ m) (α β : Bool) (n : ℕ) :
    uvSeq m α (uvSeq m β n) =
      2 * uvSeq m β n + (xor (correctionFn m n) (xor α (decide (m % 2 = 1) && β))).toNat := by
  rw [uvSeq_eq m α (uvSeq m β n)]
  congr 1
  congr 1
  have hinner : uvSeq m β n = 2 * n + (xor (orbit m (2 * n)) β).toNat := uvSeq_eq m β n
  have h2w :
      orbit m (2 * uvSeq m β n) =
        xor (orbit m (4 * n)) (decide (m % 2 = 1) && xor (orbit m (2 * n)) β) := by
    rw [hinner]
    cases hx : xor (orbit m (2 * n)) β
    · have heq : 2 * (2 * n + false.toNat) = 4 * n := by simp; omega
      rw [heq, Bool.and_false, Bool.xor_false]
    · have heq : 2 * (2 * n + true.toNat) = 4 * n + 2 := by simp; omega
      rw [heq, Bool.and_true, orbit_four_mul_add_two hm n]
  rw [h2w]
  rcases Nat.even_or_odd m with heven | hodd
  · have hmod : m % 2 = 0 := Nat.even_iff.mp heven
    rw [correctionFn_even hm heven n]
    cases orbit m (4 * n) <;> cases α <;> cases β <;> simp [hmod]
  · have hmod : m % 2 = 1 := Nat.odd_iff.mp hodd
    rw [correctionFn_odd hm hodd n]
    cases orbit m (4 * n) <;> cases orbit m (2 * n) <;> cases α <;> cases β <;> simp [hmod]

/-- Composition identity `u_m(u_m(n)) = 2 * u_m(n) + 1 - c_m(n)` for even `m ≥ 1`. -/
theorem odiousSeq_odiousSeq_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m) (n : ℕ) :
    odiousSeq m (odiousSeq m n) = 2 * odiousSeq m n + 1 - (correctionFn m n).toNat := by
  have hmod : m % 2 = 0 := Nat.even_iff.mp heven
  have h := uvSeq_comp hm true true n
  simp only [uvSeq_true, hmod] at h
  rw [h]
  cases correctionFn m n <;> simp

/-- Composition identity `v_m(v_m(n)) = 2 * v_m(n) + c_m(n)` for even `m ≥ 1`. -/
theorem evilSeq_evilSeq_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m) (n : ℕ) :
    evilSeq m (evilSeq m n) = 2 * evilSeq m n + (correctionFn m n).toNat := by
  have hmod : m % 2 = 0 := Nat.even_iff.mp heven
  have h := uvSeq_comp hm false false n
  simp only [uvSeq_false, hmod] at h
  rw [h]
  cases correctionFn m n <;> simp

/-- Composition identity `u_m(v_m(n)) = 2 * v_m(n) + 1 - c_m(n)` for even `m ≥ 1`. -/
theorem odiousSeq_evilSeq_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m) (n : ℕ) :
    odiousSeq m (evilSeq m n) = 2 * evilSeq m n + 1 - (correctionFn m n).toNat := by
  have hmod : m % 2 = 0 := Nat.even_iff.mp heven
  have h := uvSeq_comp hm true false n
  simp only [uvSeq_true, uvSeq_false, hmod] at h
  rw [h]
  cases correctionFn m n <;> simp

/-- Composition identity `v_m(u_m(n)) = 2 * u_m(n) + c_m(n)` for even `m ≥ 1`. -/
theorem evilSeq_odiousSeq_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m) (n : ℕ) :
    evilSeq m (odiousSeq m n) = 2 * odiousSeq m n + (correctionFn m n).toNat := by
  have hmod : m % 2 = 0 := Nat.even_iff.mp heven
  have h := uvSeq_comp hm false true n
  simp only [uvSeq_false, uvSeq_true, hmod] at h
  rw [h]
  cases correctionFn m n <;> simp

/-- Composition identity `u_m(u_m(n)) = 2 * u_m(n) + c_m(n)` for odd `m ≥ 1`. -/
theorem odiousSeq_odiousSeq_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) (n : ℕ) :
    odiousSeq m (odiousSeq m n) = 2 * odiousSeq m n + (correctionFn m n).toNat := by
  have hmod : m % 2 = 1 := Nat.odd_iff.mp hodd
  have h := uvSeq_comp hm true true n
  simp only [uvSeq_true, hmod] at h
  rw [h]
  cases correctionFn m n <;> simp

/-- Composition identity `v_m(v_m(n)) = 2 * v_m(n) + c_m(n)` for odd `m ≥ 1`. -/
theorem evilSeq_evilSeq_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) (n : ℕ) :
    evilSeq m (evilSeq m n) = 2 * evilSeq m n + (correctionFn m n).toNat := by
  have hmod : m % 2 = 1 := Nat.odd_iff.mp hodd
  have h := uvSeq_comp hm false false n
  simp only [uvSeq_false, hmod] at h
  rw [h]
  cases correctionFn m n <;> simp

/-- Composition identity `u_m(v_m(n)) = 2 * v_m(n) + 1 - c_m(n)` for odd `m ≥ 1`. -/
theorem odiousSeq_evilSeq_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) (n : ℕ) :
    odiousSeq m (evilSeq m n) = 2 * evilSeq m n + 1 - (correctionFn m n).toNat := by
  have hmod : m % 2 = 1 := Nat.odd_iff.mp hodd
  have h := uvSeq_comp hm true false n
  simp only [uvSeq_true, uvSeq_false, hmod] at h
  rw [h]
  cases correctionFn m n <;> simp

/-- Composition identity `v_m(u_m(n)) = 2 * u_m(n) + 1 - c_m(n)` for odd `m ≥ 1`. -/
theorem evilSeq_odiousSeq_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) (n : ℕ) :
    evilSeq m (odiousSeq m n) = 2 * odiousSeq m n + 1 - (correctionFn m n).toNat := by
  have hmod : m % 2 = 1 := Nat.odd_iff.mp hodd
  have h := uvSeq_comp hm false true n
  simp only [uvSeq_false, uvSeq_true, hmod] at h
  rw [h]
  cases correctionFn m n <;> simp

end Papers.arxiv_2604_06243
