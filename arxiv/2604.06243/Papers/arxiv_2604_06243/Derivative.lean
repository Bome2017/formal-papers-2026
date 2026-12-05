module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "The Thue-Morse Transform",
   arXiv:2604.06243, https://arxiv.org/abs/2604.06243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2604_06243.Morphic

import Mathlib.Data.Nat.Bitwise

/-!
# The Thue-Morse Transform: Derivative Word, Synchronization, and Desubstitution

This module formalizes Section 6.1.1 of Benoit Cloitre's
*The Thue-Morse Transform* (`arXiv:2604.06243`), introducing the binary derivative word
`\Delta_m(n) = a_m(n) \oplus a_m(n + 1)` of each orbit word `orbit m`, deriving its `2`-adic
valuation formula, establishing its block structure and absence of the factor `00`, proving the
general complexity relation `p_m(n) = 2 q_m(n - 1)`, and reducing the factor-complexity
recurrence system to phase synchronization of `\Delta_m` at delay `2B - 1`.

## Main declarations

- `derivWord`, `derivWord_def`: the derivative word `\Delta_m(n) = a_m(n) \oplus a_m(n + 1)`.
- `gammaFn`, `gammaFn_def`, `gammaFn_zero`, `gammaFn_succ`: the masked bit-count parity function
  `\gamma_m(t)`.
- `derivWord_eq_gammaFn`: the explicit formula `\Delta_m(n) = \gamma_m(\nu_2(n + 1))`.
- `thetaPattern`, `etaBit`, `etaBit_eq_gammaFn`, `gammaFn_add_blockExp`,
  `derivWord_block_internal`, `derivWord_block_end`: block structure of `\Delta_m` at block
  length `B = blockLen m`.
- `derivWord_two_mul`, `no_false_false_derivWord`,
  `not_mem_oneSidedWordFactors_false_false_derivWord`: even-index `true` property and absence of
  the factor `[false, false]` in `\Delta_m`.
- `wordComplexity`, `derivComplexity`, `orbit_add_two_pow_two_pow`,
  `map_not_mem_oneSidedLanguageOfLength_orbit`, `wordComplexity_eq_two_mul_derivComplexity`:
  factor complexity definitions `p_m`, `q_m`, complementation stability of factors of `orbit m`,
  and the general identity `p_m(n) = 2 q_m(n - 1)` for `n ≥ 1`.
- `SynchronizesAt`, `synchronizesAt_def`, `synchronizesAt_iff`, `synchronizesAt_iff_exact`:
  phase synchronization of `\Delta_m` modulo `blockLen m`.
- `derivComplexity_desubstitution`, `wordComplexity_recurrence_zero_of_sync`,
  `wordComplexity_recurrence_pos_of_sync`: desubstitution identity for `q_m` and conditional
  complexity recurrence for `p_m` under synchronization at delay `2B - 1`.

## Source correspondence

- Section 6.1.1 (`\label{subsec:reduction-generale}`, lines 1053–1298): entire module.
- `\label{lem:derivative-formula}`: `gammaFn`, `derivWord_eq_gammaFn`.
- `\label{lem:block-form-derivative}`: `thetaPattern`, `etaBit`, `etaBit_eq_gammaFn`,
  `gammaFn_add_blockExp`, `derivWord_block_internal`, `derivWord_block_end`.
- `\label{lem:no-00}`: `derivWord_two_mul`, `no_false_false_derivWord`,
  `not_mem_oneSidedWordFactors_false_false_derivWord`.
- `\label{lem:complexity-derivative-general}`: `wordComplexity`, `derivComplexity`,
  `orbit_add_two_pow_two_pow`, `map_not_mem_oneSidedLanguageOfLength_orbit`,
  `wordComplexity_eq_two_mul_derivComplexity`.
- Synchronization definition (lines 1191–1193): `SynchronizesAt`, `synchronizesAt_def`,
  `synchronizesAt_iff`, `synchronizesAt_iff_exact`.
- `\label{lem:desubstitution-generale}`: `derivComplexity_desubstitution`.
- `\label{prop:dnc-conditional}`: `wordComplexity_recurrence_zero_of_sync`,
  `wordComplexity_recurrence_pos_of_sync`.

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

private lemma testBit_two_pow_mul_add_of_lt {h n r p : ℕ} (hp : p < h) :
    (2 ^ h * n + r).testBit p = r.testBit p := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨k, hk⟩ : ∃ k, h = p + (k + 1) := ⟨h - p - 1, by omega⟩
  have hpow : 2 ^ h = 2 ^ p * (2 * 2 ^ k) := by
    rw [hk, pow_add, pow_succ']
  rw [hpow, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos p), mul_assoc, Nat.mul_add_mod]

private lemma testBit_two_pow_mul_add_add {h n r q : ℕ} (hr : r < 2 ^ h) :
    (2 ^ h * n + r).testBit (h + q) = n.testBit q := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos h),
    Nat.div_eq_of_lt hr, add_zero]

private lemma testBit_two_pow_sub_one (t s : ℕ) : (2 ^ t - 1).testBit s = decide (s < t) := by
  by_cases hs : s < t
  · simp only [hs, decide_true]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    obtain ⟨k, hk⟩ : ∃ k, t = s + (k + 1) := ⟨t - s - 1, by omega⟩
    have hsub : 2 ^ t - 1 = (2 ^ s - 1) + 2 ^ s * (2 ^ (k + 1) - 1) := by
      rw [hk, pow_add]
      have hspos : 0 < 2 ^ s := Nat.two_pow_pos s
      have hkpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      zify [show 1 ≤ 2 ^ s * 2 ^ (k + 1) by nlinarith, hkpos, hspos]
      ring
    rw [hsub, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos s) Nat.zero_lt_one), zero_add]
    have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by
      rw [pow_succ']
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    simp [hodd]
  · simp only [hs, decide_false]
    have ht : 0 < 2 ^ t := Nat.two_pow_pos t
    have hpow : 2 ^ t ≤ 2 ^ s := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact Nat.testBit_eq_false_of_lt (by omega)

private lemma testBit_mod_two_pow_aux {x K i : ℕ} (hi : i < K) :
    (x % 2 ^ K).testBit i = x.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨k, hk⟩ : ∃ k, K = i + (k + 1) := ⟨K - i - 1, by omega⟩
  have hx : x = x % 2 ^ K + 2 ^ i * (2 * (2 ^ k * (x / 2 ^ K))) := by
    calc
      x = x % 2 ^ K + 2 ^ K * (x / 2 ^ K) := (Nat.mod_add_div x (2 ^ K)).symm
      _ = x % 2 ^ K + 2 ^ i * (2 * (2 ^ k * (x / 2 ^ K))) := by
        rw [hk, pow_add, pow_succ']
        ring
  conv_rhs => rw [hx, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]

private lemma land_add_two_pow_left_eq_of_lt {a q K : ℕ} (ha : a < 2 ^ K) :
    (2 ^ K + q) &&& a = q &&& a := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < K
  · rw [← testBit_mod_two_pow_aux (x := 2 ^ K + q) hi, Nat.add_mod_left,
      testBit_mod_two_pow_aux hi]
  · have hlt : a < 2 ^ i := ha.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    simp [Nat.testBit_eq_false_of_lt hlt]

private lemma two_pow_land_eq_zero_of_lt {a e : ℕ} (ha : a < 2 ^ e) : 2 ^ e &&& a = 0 := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i = e
  · subst hi
    simp [Nat.testBit_eq_false_of_lt ha]
  · simp [Nat.testBit_two_pow_of_ne (Ne.symm hi)]

/-! ### Derivative word and the 2-adic valuation parity formula -/

/-- The binary derivative word `\Delta_m(n) = a_m(n) \oplus a_m(n + 1)` of `orbit m`. -/
def derivWord (m n : ℕ) : Bool :=
  xor (orbit m n) (orbit m (n + 1))

/-- Definitional equation for `derivWord`. -/
theorem derivWord_def (m n : ℕ) :
    derivWord m n = xor (orbit m n) (orbit m (n + 1)) := rfl

/-- The parity function `\gamma_m(t)` counting positions `0 \le s \le t` satisfying
`s &&& (m - 1) = 0` modulo `2`. -/
def gammaFn (m t : ℕ) : Bool :=
  decide (((Finset.range (t + 1)).filter fun s ↦ s &&& (m - 1) = 0).card % 2 = 1)

/-- Definitional equation for `gammaFn`. -/
theorem gammaFn_def (m t : ℕ) :
    gammaFn m t =
      decide (((Finset.range (t + 1)).filter fun s ↦ s &&& (m - 1) = 0).card % 2 = 1) := rfl

private lemma gammaFn_to_zmod (m t : ℕ) :
    (if gammaFn m t then (1 : ZMod 2) else 0) =
      ∑ s ∈ Finset.range (t + 1), if s &&& (m - 1) = 0 then (1 : ZMod 2) else 0 := by
  rw [gammaFn_def, decide_mod_two_to_zmod, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  rfl

/-- At `t = 0`, `gammaFn m 0 = true` for every `m`. -/
@[simp, grind =]
theorem gammaFn_zero (m : ℕ) : gammaFn m 0 = true := by
  have hfilt : ((Finset.range 1).filter fun s ↦ s &&& (m - 1) = 0) = {0} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, _⟩; omega
    · rintro rfl; exact ⟨Nat.zero_lt_one, Nat.zero_and _⟩
  rw [gammaFn_def, zero_add, hfilt, Finset.card_singleton]
  decide

/-- Step relation for `gammaFn`: `gammaFn m (t + 1)` toggles `gammaFn m t` iff
`(t + 1) &&& (m - 1) = 0`. -/
theorem gammaFn_succ (m t : ℕ) :
    gammaFn m (t + 1) = xor (gammaFn m t) (decide ((t + 1) &&& (m - 1) = 0)) := by
  rw [bool_eq_iff_zmod, gammaFn_to_zmod, xor_to_zmod, gammaFn_to_zmod, Finset.sum_range_succ]
  by_cases h : (t + 1) &&& (m - 1) = 0 <;> simp [h]

private lemma xor_testBit_succ_eq_decide_le (n s : ℕ) :
    xor (n.testBit s) ((n + 1).testBit s) = decide (s ≤ padicValNat 2 (n + 1)) := by
  let t := padicValNat 2 (n + 1)
  change xor (n.testBit s) ((n + 1).testBit s) = decide (s ≤ t)
  let k := (n + 1).divMaxPow 2
  have hmul : k * 2 ^ t = n + 1 := Nat.divMaxPow_mul_pow_padicValNat 2 (n + 1)
  have hnotdvd : ¬ 2 ∣ k := Nat.not_dvd_divMaxPow Nat.one_lt_two (Nat.succ_ne_zero n)
  let u := k / 2
  have hk_eq : k = 2 * u + 1 := by
    have hmod : k % 2 = 1 := Nat.mod_two_ne_zero.mp fun h0 ↦ hnotdvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hsucc : n + 1 = 2 ^ (t + 1) * u + 2 ^ t := by
    rw [← hmul, hk_eq, pow_succ']
    ring
  have hn_eq : n = 2 ^ (t + 1) * u + (2 ^ t - 1) := by
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  by_cases hs : s < t + 1
  · have hlt1 : 2 ^ t - 1 < 2 ^ (t + 1) := by
      have : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self t)
      omega
    rw [hsucc, testBit_two_pow_mul_add_of_lt hs, hn_eq, testBit_two_pow_mul_add_of_lt hs,
      testBit_two_pow_sub_one, Nat.testBit_two_pow]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · have hle : s ≤ t := hlt.le
      have hne : t ≠ s := hlt.ne'
      simp [hlt, hle, hne]
    · simp
  · obtain ⟨q, hq⟩ : ∃ q, s = (t + 1) + q := ⟨s - (t + 1), by omega⟩
    have hpow1 : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self t)
    have hpow0 : 2 ^ t - 1 < 2 ^ (t + 1) := by omega
    rw [hq, hsucc, testBit_two_pow_mul_add_add hpow1, hn_eq, testBit_two_pow_mul_add_add hpow0,
      Bool.xor_self]
    have hnotle : ¬ (t + 1 + q ≤ t) := by omega
    simp [hnotle]

/-- Explicit derivative formula: for `1 ≤ m` and `n : ℕ`,
`derivWord m n = gammaFn m (padicValNat 2 (n + 1))`. -/
theorem derivWord_eq_gammaFn {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    derivWord m n = gammaFn m (padicValNat 2 (n + 1)) := by
  let t := padicValNat 2 (n + 1)
  change derivWord m n = gammaFn m t
  let N := n + 2
  have hn_lt : n < 2 ^ N := by
    have : n < n + 2 := by omega
    exact this.trans Nat.lt_two_pow_self
  have hn1_lt : n + 1 < 2 ^ N := (Nat.lt_succ_self (n + 1)).trans Nat.lt_two_pow_self
  have ht_lt : t < N := by
    have hle : t ≤ n + 1 := by
      simpa [t, Nat.padicValNat_def] using Nat.multiplicity_le_self (p := 2) (n + 1)
    omega
  rw [derivWord_def, orbit_eq_binXorMask hm, orbit_eq_binXorMask hm,
    binXorMask_eq_xorFinset_of_lt_two_pow hn_lt,
    binXorMask_eq_xorFinset_of_lt_two_pow hn1_lt,
    bool_eq_iff_zmod, xor_to_zmod, xorFinset_to_zmod, xorFinset_to_zmod, gammaFn_to_zmod]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  have hsum :
      (∑ s ∈ Finset.range N,
          ((if s &&& (m - 1) = 0 then if n.testBit s then (1 : ZMod 2) else 0 else 0) +
            if s &&& (m - 1) = 0 then if (n + 1).testBit s then (1 : ZMod 2) else 0 else 0)) =
        ∑ s ∈ Finset.range N,
          if s ≤ t then if s &&& (m - 1) = 0 then (1 : ZMod 2) else 0 else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hbit :
        (if n.testBit s then (1 : ZMod 2) else 0) +
            (if (n + 1).testBit s then (1 : ZMod 2) else 0) =
          if s ≤ t then (1 : ZMod 2) else 0 := by
      have hx := congrArg (fun b ↦ if b then (1 : ZMod 2) else 0)
        (xor_testBit_succ_eq_decide_le n s)
      rw [xor_to_zmod] at hx
      by_cases hst : s ≤ t <;> simpa [t, hst] using hx
    by_cases hs : s &&& (m - 1) = 0
    · simp only [hs, ↓reduceIte, hbit]
    · simp [hs]
  rw [hsum, ← Finset.sum_filter]
  have hfilter : (Finset.range N).filter (· ≤ t) = Finset.range (t + 1) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]

/-! ### Block form of the derivative word and absence of `00` -/

/-- Internal block pattern `\theta_m(r) = \gamma_m(\nu_2(r + 1))` of length `blockLen m - 1`. -/
def thetaPattern (m r : ℕ) : Bool :=
  gammaFn m (padicValNat 2 (r + 1))

/-- Definitional equation for `thetaPattern`. -/
theorem thetaPattern_def (m r : ℕ) :
    thetaPattern m r = gammaFn m (padicValNat 2 (r + 1)) := rfl

/-- End-of-block toggle bit `\eta_m = |R_m| \bmod 2`, where
`R_m = activeBlockBits m = {p < blockExp m | p &&& (m - 1) = 0}`. -/
def etaBit (m : ℕ) : Bool :=
  decide ((activeBlockBits m).card % 2 = 1)

/-- Definitional equation for `etaBit`. -/
theorem etaBit_def (m : ℕ) :
    etaBit m = decide ((activeBlockBits m).card % 2 = 1) := rfl

/-- Expressing `etaBit m` in terms of `gammaFn` at `blockExp m - 1`. -/
theorem etaBit_eq_gammaFn (m : ℕ) : etaBit m = gammaFn m (blockExp m - 1) := by
  rw [etaBit_def, gammaFn_def, activeBlockBits_def, Nat.sub_add_cancel (one_le_blockExp m)]

private lemma etaBit_to_zmod (m : ℕ) :
    (if etaBit m then (1 : ZMod 2) else 0) =
      ∑ s ∈ Finset.range (blockExp m), if s &&& (m - 1) = 0 then (1 : ZMod 2) else 0 := by
  rw [etaBit_def, decide_mod_two_to_zmod, activeBlockBits_def, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  push_cast
  rfl

/-- Shift identity for `gammaFn`: adding `blockExp m` toggles `gammaFn` by `etaBit m`. -/
theorem gammaFn_add_blockExp {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    gammaFn m (blockExp m + t) = xor (etaBit m) (gammaFn m t) := by
  rw [bool_eq_iff_zmod, gammaFn_to_zmod, xor_to_zmod, etaBit_to_zmod, gammaFn_to_zmod,
    add_assoc, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hm_lt : m - 1 < 2 ^ clog2 m := lt_blockExp_of_pos hm
  have hland : (blockExp m + s) &&& (m - 1) = s &&& (m - 1) := by
    simpa [blockExp_def] using land_add_two_pow_left_eq_of_lt (q := s) hm_lt
  rw [hland]

private lemma padicValNat_mul_two_pow_add_of_lt {h q r : ℕ} (hr_pos : 0 < r) (hr : r < 2 ^ h) :
    padicValNat 2 (q * 2 ^ h + r) = padicValNat 2 r := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  let v := multiplicity 2 r
  have hv_dvd : 2 ^ v ∣ r := pow_multiplicity_dvd 2 r
  have hv_not_dvd : ¬ 2 ^ (v + 1) ∣ r :=
    pow_succ_multiplicity_not_dvd (p := 2) (Nat.ne_of_gt hr_pos)
  have hle_r : 2 ^ v ≤ r := Nat.le_of_dvd hr_pos hv_dvd
  have hv_lt_h : v < h := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hle_r.trans_lt hr)
  have hv1_dvd_pow : 2 ^ (v + 1) ∣ 2 ^ h := Nat.pow_dvd_pow 2 hv_lt_h
  have hv_dvd_pow : 2 ^ v ∣ 2 ^ h := Nat.pow_dvd_pow 2 hv_lt_h.le
  refine multiplicity_eq_of_dvd_of_not_dvd ?_ ?_
  · exact dvd_add (dvd_mul_of_dvd_right hv_dvd_pow q) hv_dvd
  · intro hdvd
    exact hv_not_dvd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hv1_dvd_pow q)).mp hdvd)

/-- Internal positions `0 ≤ r ≤ blockLen m - 2` of each block of `\Delta_m` carry the fixed
pattern `thetaPattern m r`. -/
theorem derivWord_block_internal {m q r : ℕ} (hm : 1 ≤ m) (hr : r ≤ blockLen m - 2) :
    derivWord m (q * blockLen m + r) = thetaPattern m r := by
  have hB : 2 ≤ blockLen m := two_le_blockLen m
  have hr1_lt : r + 1 < 2 ^ blockExp m := by
    rw [← blockLen_def]
    omega
  have hadd : q * blockLen m + r + 1 = q * 2 ^ blockExp m + (r + 1) := by
    rw [blockLen_def]
    ring
  rw [derivWord_eq_gammaFn hm, hadd,
    padicValNat_mul_two_pow_add_of_lt (Nat.succ_pos r) hr1_lt, thetaPattern_def]

/-- End-of-block positions `q * blockLen m + (blockLen m - 1)` carry
`xor (etaBit m) (derivWord m q)`. -/
theorem derivWord_block_end {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    derivWord m (q * blockLen m + (blockLen m - 1)) = xor (etaBit m) (derivWord m q) := by
  have hB : 2 ≤ blockLen m := two_le_blockLen m
  have hadd : q * blockLen m + (blockLen m - 1) + 1 = 2 ^ blockExp m * (q + 1) := by
    rw [← blockLen_def]
    calc
      q * blockLen m + (blockLen m - 1) + 1 = q * blockLen m + blockLen m := by omega
      _ = blockLen m * (q + 1) := by ring
  have hval : padicValNat 2 (2 ^ blockExp m * (q + 1)) = blockExp m + padicValNat 2 (q + 1) := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def,
      multiplicity_base_pow_mul Nat.one_lt_two (Nat.succ_ne_zero q), add_comm]
  rw [derivWord_eq_gammaFn hm, hadd, hval, gammaFn_add_blockExp hm, derivWord_eq_gammaFn hm]

/-- At every even index `2 * n`, `derivWord m (2 * n) = true`. -/
theorem derivWord_two_mul {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : derivWord m (2 * n) = true := by
  have hodd : ¬ 2 ∣ 2 * n + 1 := by omega
  have hval : padicValNat 2 (2 * n + 1) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hodd
  rw [derivWord_eq_gammaFn hm, hval, gammaFn_zero]

/-- A finite word `u` is a factor in the sense of `List.IsFactorOfInf u w` iff
`u ∈ InfiniteWord.oneSidedWordFactors w`. -/
theorem isFactorOfInf_iff_mem_oneSidedWordFactors {α : Type*} {u : List α} {w : ℕ → α} :
    List.IsFactorOfInf u w ↔ u ∈ InfiniteWord.oneSidedWordFactors w := by
  simp only [List.isFactorOfInf_iff, InfiniteWord.mem_oneSidedWordFactors_iff,
    List.infSlice_eq_ofFn, InfiniteWord.infSlice_def]

/-- For every `1 ≤ m`, `[false, false]` is not a factor of `derivWord m`. -/
theorem no_false_false_derivWord {m : ℕ} (hm : 1 ≤ m) :
    ¬ List.IsFactorOfInf [false, false] (derivWord m) := by
  rintro ⟨i, hi⟩
  have hlen : ([false, false] : List Bool).length = 2 := rfl
  rw [hlen] at hi
  have h0 : derivWord m i = false := by
    have := congrArg (·[0]?) hi
    simpa [List.infSlice_def] using this
  have h1 : derivWord m (i + 1) = false := by
    have := congrArg (·[1]?) hi
    simpa [List.infSlice_def] using this
  rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
  · have ht := derivWord_two_mul hm q
    rw [ht] at h0
    exact absurd h0 (by decide)
  · have ht := derivWord_two_mul hm (q + 1)
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega] at ht
    rw [ht] at h1
    exact absurd h1 (by decide)

/-- Membership formulation of `no_false_false_derivWord`: `[false, false]` does not belong to
`InfiniteWord.oneSidedWordFactors (derivWord m)`. -/
theorem not_mem_oneSidedWordFactors_false_false_derivWord {m : ℕ} (hm : 1 ≤ m) :
    [false, false] ∉ InfiniteWord.oneSidedWordFactors (derivWord m) := by
  rw [← isFactorOfInf_iff_mem_oneSidedWordFactors]
  exact no_false_false_derivWord hm

/-! ### Factor complexity and reduction to the derivative word -/

/-- Factor complexity `p_m(n)` of the iterate `orbit m`. -/
noncomputable def wordComplexity (m n : ℕ) : ℕ :=
  InfiniteWord.oneSidedComplexity (orbit m) n

/-- Definitional equation for `wordComplexity`. -/
theorem wordComplexity_def (m n : ℕ) :
    wordComplexity m n = InfiniteWord.oneSidedComplexity (orbit m) n := rfl

/-- Complexity of `orbit m` at length `0` is `1`. -/
@[simp]
theorem wordComplexity_zero (m : ℕ) : wordComplexity m 0 = 1 :=
  InfiniteWord.oneSidedComplexity_zero (orbit m)

/-- Factor complexity `q_m(L)` of the derivative word `derivWord m`. -/
noncomputable def derivComplexity (m L : ℕ) : ℕ :=
  InfiniteWord.oneSidedComplexity (derivWord m) L

/-- Definitional equation for `derivComplexity`. -/
theorem derivComplexity_def (m L : ℕ) :
    derivComplexity m L = InfiniteWord.oneSidedComplexity (derivWord m) L := rfl

/-- Complexity of `derivWord m` at length `0` is `1`. -/
@[simp]
theorem derivComplexity_zero (m : ℕ) : derivComplexity m 0 = 1 :=
  InfiniteWord.oneSidedComplexity_zero (derivWord m)

/-- Shifting `orbit m` by `2 ^ (2 ^ e)` flips every value on `[t, t + n)` whenever `m - 1 < 2 ^ e`
and `t + n < 2 ^ (2 ^ e)`. -/
theorem orbit_add_two_pow_two_pow {m e t n : ℕ} (hm : 1 ≤ m) (he : m - 1 < 2 ^ e)
    (htn : t + n < 2 ^ (2 ^ e)) {j : ℕ} (hj : j < n) :
    orbit m (t + j + 2 ^ (2 ^ e)) = !orbit m (t + j) := by
  let J := 2 ^ e
  let x := t + j
  change orbit m (x + 2 ^ J) = !orbit m x
  have hx : x < 2 ^ J := lt_of_lt_of_le (by omega) htn.le
  have hbound : x + 2 ^ J < 2 ^ (J + 1) := by
    rw [pow_succ']
    omega
  rw [orbit_eq_binXorMask hm, orbit_eq_binXorMask hm,
    binXorMask_eq_xorFinset_of_lt_two_pow hbound, binXorMask_eq_xorFinset_of_lt_two_pow hx,
    bool_eq_iff_zmod, xorFinset_to_zmod]
  have hnot : (if !(xorFinset ((Finset.range J).filter fun p ↦ p &&& (m - 1) = 0) x) then
      (1 : ZMod 2) else 0) =
      1 + (if xorFinset ((Finset.range J).filter fun p ↦ p &&& (m - 1) = 0) x then
        (1 : ZMod 2) else 0) := by
    cases xorFinset ((Finset.range J).filter fun p ↦ p &&& (m - 1) = 0) x <;> decide
  rw [hnot, xorFinset_to_zmod, Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
  have hJland : J &&& (m - 1) = 0 := two_pow_land_eq_zero_of_lt he
  have hJbit : (x + 2 ^ J).testBit J = true := by
    simpa [Nat.add_comm] using testBit_two_pow_mul_add_add (n := 1) (q := 0) hx
  have htail :
      (∑ p ∈ Finset.range J,
          if p &&& (m - 1) = 0 then if (x + 2 ^ J).testBit p then (1 : ZMod 2) else 0 else 0) =
        ∑ p ∈ Finset.range J,
          if p &&& (m - 1) = 0 then if x.testBit p then (1 : ZMod 2) else 0 else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpJ : p < J := Finset.mem_range.mp hp
    have hbit : (x + 2 ^ J).testBit p = x.testBit p := by
      simpa [Nat.add_comm] using testBit_two_pow_mul_add_of_lt (n := 1) hpJ
    rw [hbit]
  rw [hJland, hJbit, htail, add_comm]
  simp

/-- The length-`n` factor language of `orbit m` is closed under bitwise complementation. -/
theorem map_not_mem_oneSidedLanguageOfLength_orbit {m n : ℕ} (hm : 1 ≤ m) {u : List Bool}
    (hu : u ∈ InfiniteWord.oneSidedLanguageOfLength (orbit m) n) :
    u.map (!·) ∈ InfiniteWord.oneSidedLanguageOfLength (orbit m) n := by
  rcases hu with ⟨t, rfl⟩
  let e := (m - 1) + (t + n) + 1
  have he1 : m - 1 < 2 ^ e := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
  have he2 : t + n < 2 ^ (2 ^ e) := by
    have h1 : t + n < e := by omega
    have h2 : e < 2 ^ e := Nat.lt_two_pow_self
    exact (h1.trans h2).trans Nat.lt_two_pow_self
  refine ⟨t + 2 ^ (2 ^ e), List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_⟩
  have hj : j < n := by simpa using hj₁
  rw [InfiniteWord.getElem_infSlice _ _ _ _ hj₁, List.getElem_map,
    InfiniteWord.getElem_infSlice _ _ _ _ (by simpa using hj)]
  rw [show t + 2 ^ (2 ^ e) + j = t + j + 2 ^ (2 ^ e) by omega]
  exact orbit_add_two_pow_two_pow hm he1 he2 hj

private def listDeriv : List Bool → List Bool
  | [] => []
  | [_] => []
  | a :: b :: rest => xor a b :: listDeriv (b :: rest)

private lemma length_listDeriv (u : List Bool) : (listDeriv u).length = u.length - 1 := by
  match u with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest =>
    simp [listDeriv, length_listDeriv (b :: rest)]

private lemma getElem_listDeriv (u : List Bool) (k : ℕ) (hk : k < (listDeriv u).length) :
    (listDeriv u)[k] = xor (u[k]'(by rw [length_listDeriv] at hk; omega))
      (u[k + 1]'(by rw [length_listDeriv] at hk; omega)) := by
  match u with
  | [] => simp [listDeriv] at hk
  | [_] => simp [listDeriv] at hk
  | a :: b :: rest =>
    cases k with
    | zero => simp [listDeriv]
    | succ k =>
      simp only [listDeriv, List.getElem_cons_succ]
      exact getElem_listDeriv (b :: rest) k (by simpa [listDeriv] using hk)

private lemma listDeriv_map_not (u : List Bool) : listDeriv (u.map (!·)) = listDeriv u := by
  refine List.ext_getElem (by simp [length_listDeriv]) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_listDeriv _ k hk₁, getElem_listDeriv _ k hk₂, List.getElem_map, List.getElem_map]
  cases u[k]'(by rw [length_listDeriv] at hk₂; omega) <;>
    cases u[k + 1]'(by rw [length_listDeriv] at hk₂; omega) <;> rfl

private lemma listDeriv_infSlice_orbit (m i L : ℕ) :
    listDeriv (InfiniteWord.infSlice (orbit m) i (L + 1)) =
      InfiniteWord.infSlice (derivWord m) i L := by
  refine List.ext_getElem (by simp [length_listDeriv]) fun k hk₁ hk₂ ↦ ?_
  have hk : k < L := by simpa using hk₂
  rw [getElem_listDeriv _ k hk₁, InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice,
    InfiniteWord.getElem_infSlice, derivWord_def, Nat.add_assoc]

private lemma eq_of_length_eq_of_headI_eq_of_listDeriv_eq {u₁ u₂ : List Bool}
    (hlen : u₁.length = u₂.length) (hhead : u₁.headI = u₂.headI)
    (hderiv : listDeriv u₁ = listDeriv u₂) : u₁ = u₂ := by
  match u₁, u₂ with
  | [], [] => rfl
  | [], _ :: _ => simp at hlen
  | _ :: _, [] => simp at hlen
  | a₁ :: r₁, a₂ :: r₂ =>
    have ha : a₁ = a₂ := by simpa using hhead
    subst ha
    congr 1
    match r₁, r₂ with
    | [], [] => rfl
    | [], _ :: _ => simp at hlen
    | _ :: _, [] => simp at hlen
    | b₁ :: t₁, b₂ :: t₂ =>
      simp only [listDeriv, List.cons.injEq] at hderiv
      have hb : b₁ = b₂ := by
        cases a₁ <;> cases b₁ <;> cases b₂ <;> simp_all
      subst hb
      have hlen' : (b₁ :: t₁).length = (b₁ :: t₂).length := by simpa using hlen
      exact eq_of_length_eq_of_headI_eq_of_listDeriv_eq hlen' rfl hderiv.2

/-- Complexity reduction: for `1 ≤ m` and `1 ≤ n`,
`wordComplexity m n = 2 * derivComplexity m (n - 1)`. -/
theorem wordComplexity_eq_two_mul_derivComplexity {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    wordComplexity m n = 2 * derivComplexity m (n - 1) := by
  classical
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, wordComplexity_def, derivComplexity_def,
    InfiniteWord.oneSidedComplexity_def]
  have hfinA := InfiniteWord.oneSidedLanguageOfLength_finite (orbit m) (L + 1)
  have hfinB := InfiniteWord.oneSidedLanguageOfLength_finite (derivWord m) L
  rw [Set.ncard_eq_toFinset_card _ hfinA, Set.ncard_eq_toFinset_card _ hfinB]
  have hcard :
      hfinA.toFinset.card = ((Finset.univ : Finset Bool) ×ˢ hfinB.toFinset).card := by
    refine Finset.card_bij (fun u _ ↦ (u.headI, listDeriv u)) ?_ ?_ ?_
    · intro u hu
      rw [Set.Finite.mem_toFinset] at hu
      rcases hu with ⟨i, rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Set.Finite.mem_toFinset, listDeriv_infSlice_orbit]
      exact ⟨i, rfl⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Set.Finite.mem_toFinset] at hu₁ hu₂
      have hlen₁ := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₁
      have hlen₂ := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₂
      have hpair := Prod.ext_iff.mp heq
      exact eq_of_length_eq_of_headI_eq_of_listDeriv_eq (hlen₁.trans hlen₂.symm) hpair.1 hpair.2
    · rintro ⟨b, v⟩ hbv
      obtain ⟨_, hv⟩ := Finset.mem_product.mp hbv
      rw [Set.Finite.mem_toFinset] at hv
      rcases hv with ⟨i, rfl⟩
      let u₀ := InfiniteWord.infSlice (orbit m) i (L + 1)
      have hu₀ : u₀ ∈ hfinA.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨i, rfl⟩
      by_cases hb : u₀.headI = b
      · refine ⟨u₀, hu₀, ?_⟩
        rw [hb, listDeriv_infSlice_orbit]
      · refine ⟨u₀.map (!·), ?_, ?_⟩
        · rw [Set.Finite.mem_toFinset]
          exact map_not_mem_oneSidedLanguageOfLength_orbit hm ⟨i, rfl⟩
        · have hne : u₀ ≠ [] := by
            intro hnil
            have := congrArg List.length hnil
            simp [u₀] at this
          have hhead : (u₀.map (!·)).headI = !(u₀.headI) := by
            rcases List.exists_cons_of_ne_nil hne with ⟨c, cs, hcs⟩
            simp [hcs]
          have hnot : (!u₀.headI) = b := by
            cases hb0 : u₀.headI <;> cases b <;> simp_all
          rw [hhead, hnot, listDeriv_map_not, listDeriv_infSlice_orbit]
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool]

/-! ### Synchronization and desubstitution of the derivative word -/

/-- The derivative word `derivWord m` synchronizes at delay `d` if every factor of `derivWord m`
of length at least `d` uniquely determines its starting index modulo `blockLen m`. -/
def SynchronizesAt (m d : ℕ) : Prop :=
  ∀ L ≥ d, ∀ i j : ℕ,
    InfiniteWord.infSlice (derivWord m) i L = InfiniteWord.infSlice (derivWord m) j L →
      i % blockLen m = j % blockLen m

/-- Definitional unfolding of `SynchronizesAt`. -/
theorem synchronizesAt_def (m d : ℕ) :
    SynchronizesAt m d ↔
      ∀ L ≥ d, ∀ i j : ℕ,
        InfiniteWord.infSlice (derivWord m) i L = InfiniteWord.infSlice (derivWord m) j L →
          i % blockLen m = j % blockLen m := Iff.rfl

/-- Characterization of `SynchronizesAt`. -/
theorem synchronizesAt_iff (m d : ℕ) :
    SynchronizesAt m d ↔
      ∀ L ≥ d, ∀ i j : ℕ,
        InfiniteWord.infSlice (derivWord m) i L = InfiniteWord.infSlice (derivWord m) j L →
          i % blockLen m = j % blockLen m := Iff.rfl

/-- It suffices to check `SynchronizesAt m d` at the exact length `L = d`. -/
theorem synchronizesAt_iff_exact (m d : ℕ) :
    SynchronizesAt m d ↔
      ∀ i j : ℕ,
        InfiniteWord.infSlice (derivWord m) i d = InfiniteWord.infSlice (derivWord m) j d →
          i % blockLen m = j % blockLen m := by
  constructor
  · intro h i j hij
    exact h d le_rfl i j hij
  · intro h L hL i j hij
    have htake := congrArg (List.take d) hij
    rw [InfiniteWord.infSlice_take, InfiniteWord.infSlice_take, Nat.min_eq_left hL] at htake
    exact h i j htake

private noncomputable def phaseFactors (m L s : ℕ) : Finset (List Bool) :=
  let _ := Classical.propDecidable
  (InfiniteWord.oneSidedLanguageOfLength_finite (derivWord m) L).toFinset.filter fun u ↦
    ∃ i : ℕ, i % blockLen m = s ∧ InfiniteWord.infSlice (derivWord m) i L = u

private def decodePhase (m L s : ℕ) (u : List Bool) : List Bool :=
  (List.range ((L + s) / blockLen m)).map fun j ↦
    xor (etaBit m) (u[j * blockLen m + blockLen m - 1 - s]?.getD false)

private lemma length_decodePhase (m L s : ℕ) (u : List Bool) :
    (decodePhase m L s u).length = (L + s) / blockLen m := by
  simp [decodePhase]

private lemma getElem_decodePhase (m L s : ℕ) (u : List Bool) (j : ℕ)
    (hj : j < (decodePhase m L s u).length) :
    (decodePhase m L s u)[j] =
      xor (etaBit m) (u[j * blockLen m + blockLen m - 1 - s]?.getD false) := by
  simp [decodePhase]

private lemma endPos_lt_iff {B L s j : ℕ} (hB : 2 ≤ B) (hs : s < B) :
    j * B + B - 1 - s < L ↔ j < (L + s) / B := by
  have hge : s ≤ j * B + B - 1 := by
    have : B ≤ j * B + B := Nat.le_add_left B (j * B)
    omega
  have hpos : 0 < j * B + B := by omega
  constructor
  · intro hlt
    have hmul : (j + 1) * B ≤ L + s := by
      rw [Nat.add_one_mul]
      omega
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).mpr hmul)
  · intro hlt
    have hmul : (j + 1) * B ≤ L + s := (Nat.le_div_iff_mul_le (by omega)).mp hlt
    rw [Nat.add_one_mul] at hmul
    omega

private lemma div_mul_add_mod_eq {x B s : ℕ} (h : x % B = s) : x = x / B * B + s := by
  calc
    x = B * (x / B) + x % B := (Nat.div_add_mod x B).symm
    _ = x / B * B + s := by rw [h, Nat.mul_comm]

private lemma card_phaseFactors {m : ℕ} (hm : 1 ≤ m) (L : ℕ) {s : ℕ} (hs : s < blockLen m) :
    (phaseFactors m L s).card = derivComplexity m ((L + s) / blockLen m) := by
  classical
  let B := blockLen m
  have hB : 2 ≤ B := two_le_blockLen m
  let t := (L + s) / B
  have hfin := InfiniteWord.oneSidedLanguageOfLength_finite (derivWord m) t
  rw [derivComplexity_def, InfiniteWord.oneSidedComplexity_def,
    Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_bij (fun u _ ↦ decodePhase m L s u) ?_ ?_ ?_
  · intro u hu
    simp only [phaseFactors, Finset.mem_filter, Set.Finite.mem_toFinset] at hu
    rcases hu with ⟨_, i, his, rfl⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨i / B, List.ext_getElem (by simp [length_decodePhase, B, t]) fun j hj₁ hj₂ ↦ ?_⟩
    have hj : j < t := by simpa [length_decodePhase, B, t] using hj₂
    have hk : j * B + B - 1 - s < L := (endPos_lt_iff hB hs).mpr hj
    have hidiv : i = i / B * B + s := div_mul_add_mod_eq his
    have hind : i + (j * B + B - 1 - s) = (i / B + j) * B + (B - 1) := by
      have hge : s ≤ j * B + B - 1 := by
        have : B ≤ j * B + B := Nat.le_add_left B (j * B)
        omega
      calc
        i + (j * B + B - 1 - s) = i / B * B + s + (j * B + B - 1 - s) := by nth_rw 1 [hidiv]
        _ = i / B * B + (j * B + B - 1) := by omega
        _ = (i / B + j) * B + (B - 1) := by
          rw [Nat.add_mul]
          have : B ≤ j * B + B := Nat.le_add_left B (j * B)
          omega
    rw [InfiniteWord.getElem_infSlice _ _ _ _ hj₁, getElem_decodePhase _ _ _ _ _ hj₂]
    have hlen_lt : j * B + B - 1 - s < (InfiniteWord.infSlice (derivWord m) i L).length := by
      simpa using hk
    rw [List.getElem?_eq_getElem hlen_lt, Option.getD_some,
      InfiniteWord.getElem_infSlice _ _ _ _ hlen_lt, hind, derivWord_block_end hm (i / B + j)]
    cases etaBit m <;> cases derivWord m (i / B + j) <;> rfl
  · intro u₁ hu₁ u₂ hu₂ hdec
    simp only [phaseFactors, Finset.mem_filter, Set.Finite.mem_toFinset] at hu₁ hu₂
    rcases hu₁ with ⟨_, i₁, hi₁, rfl⟩
    rcases hu₂ with ⟨_, i₂, hi₂, rfl⟩
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    have hk : k < L := by simpa using hk₁
    rw [InfiniteWord.getElem_infSlice _ _ _ _ hk₁, InfiniteWord.getElem_infSlice _ _ _ _ hk₂]
    have hi₁_eq : i₁ = i₁ / B * B + s := div_mul_add_mod_eq hi₁
    have hi₂_eq : i₂ = i₂ / B * B + s := div_mul_add_mod_eq hi₂
    have hmod1 : (i₁ + k) % B = (s + k) % B := by
      have : i₁ + k = i₁ / B * B + (s + k) := by
        nth_rw 1 [hi₁_eq]
        rw [Nat.add_assoc]
      rw [this, Nat.mul_add_mod']
    have hmod2 : (i₂ + k) % B = (s + k) % B := by
      have : i₂ + k = i₂ / B * B + (s + k) := by
        nth_rw 1 [hi₂_eq]
        rw [Nat.add_assoc]
      rw [this, Nat.mul_add_mod']
    by_cases hrem : (s + k) % B = B - 1
    · let q := (s + k) / B
      have hsk : s + k = q * B + (B - 1) := div_mul_add_mod_eq hrem
      have hk_eq : k = q * B + B - 1 - s := by
        have : B ≤ q * B + B := Nat.le_add_left B (q * B)
        omega
      have hq : q < t := (endPos_lt_iff hB hs).mp (hk_eq ▸ hk)
      have hq_len1 :
          q < (decodePhase m L s (InfiniteWord.infSlice (derivWord m) i₁ L)).length := by
        simpa [length_decodePhase, B, t] using hq
      have hq_len2 :
          q < (decodePhase m L s (InfiniteWord.infSlice (derivWord m) i₂ L)).length := by
        simpa [length_decodePhase, B, t] using hq
      have hget := congrArg (·[q]?) hdec
      rw [List.getElem?_eq_getElem hq_len1, List.getElem?_eq_getElem hq_len2] at hget
      have hval := Option.some.inj hget
      rw [getElem_decodePhase _ _ _ _ _ hq_len1, getElem_decodePhase _ _ _ _ _ hq_len2] at hval
      have hlen1 : q * B + B - 1 - s < (InfiniteWord.infSlice (derivWord m) i₁ L).length := by
        simpa [hk_eq] using hk
      have hlen2 : q * B + B - 1 - s < (InfiniteWord.infSlice (derivWord m) i₂ L).length := by
        simpa [hk_eq] using hk
      rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2, Option.getD_some,
        Option.getD_some, InfiniteWord.getElem_infSlice _ _ _ _ hlen1,
        InfiniteWord.getElem_infSlice _ _ _ _ hlen2, ← hk_eq] at hval
      revert hval
      cases etaBit m <;> cases derivWord m (i₁ + k) <;> cases derivWord m (i₂ + k) <;> decide
    · have hr_lt : (s + k) % B < B := Nat.mod_lt (s + k) (by omega)
      have hr_le : (s + k) % B ≤ B - 2 := by omega
      have h1 : i₁ + k = (i₁ + k) / B * B + (s + k) % B :=
        div_mul_add_mod_eq hmod1
      have h2 : i₂ + k = (i₂ + k) / B * B + (s + k) % B :=
        div_mul_add_mod_eq hmod2
      rw [h1, derivWord_block_internal hm hr_le, h2, derivWord_block_internal hm hr_le]
  · intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    rcases hv with ⟨q₀, rfl⟩
    let i := q₀ * B + s
    refine ⟨InfiniteWord.infSlice (derivWord m) i L, ?_, ?_⟩
    · simp only [phaseFactors, Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨i, rfl⟩, i, ?_, rfl⟩
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hs]
    · refine List.ext_getElem (by simp [length_decodePhase, B, t]) fun j hj₁ hj₂ ↦ ?_
      have hj : j < t := by simpa [length_decodePhase, B, t] using hj₁
      have hk : j * B + B - 1 - s < L := (endPos_lt_iff hB hs).mpr hj
      have hind : i + (j * B + B - 1 - s) = (q₀ + j) * B + (B - 1) := by
        have hge : s ≤ j * B + B - 1 := by
          have : B ≤ j * B + B := Nat.le_add_left B (j * B)
          omega
        calc
          i + (j * B + B - 1 - s) = q₀ * B + s + (j * B + B - 1 - s) := rfl
          _ = q₀ * B + (j * B + B - 1) := by omega
          _ = (q₀ + j) * B + (B - 1) := by
            rw [Nat.add_mul]
            have : B ≤ j * B + B := Nat.le_add_left B (j * B)
            omega
      rw [getElem_decodePhase _ _ _ _ _ hj₁, InfiniteWord.getElem_infSlice _ _ _ _ hj₂]
      have hlen : j * B + B - 1 - s < (InfiniteWord.infSlice (derivWord m) i L).length := by
        simpa using hk
      rw [List.getElem?_eq_getElem hlen, Option.getD_some,
        InfiniteWord.getElem_infSlice _ _ _ _ hlen, hind, derivWord_block_end hm (q₀ + j)]
      cases etaBit m <;> cases derivWord m (q₀ + j) <;> rfl

/-- Desubstitution identity for the derivative word complexity under synchronization at delay
`2 * blockLen m - 1`: for `L ≥ 2 * blockLen m - 1`,
`derivComplexity m L = (B - L % B) * derivComplexity m (L / B) +
  (L % B) * derivComplexity m (L / B + 1)`. -/
theorem derivComplexity_desubstitution {m : ℕ} (hm : 1 ≤ m)
    (hsync : SynchronizesAt m (2 * blockLen m - 1)) :
    ∀ L ≥ 2 * blockLen m - 1,
      derivComplexity m L =
        (blockLen m - L % blockLen m) * derivComplexity m (L / blockLen m) +
          (L % blockLen m) * derivComplexity m (L / blockLen m + 1) := by
  classical
  intro L hL
  let B := blockLen m
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (blockLen_ne_zero m)
  have hfin := InfiniteWord.oneSidedLanguageOfLength_finite (derivWord m) L
  rw [derivComplexity_def, InfiniteWord.oneSidedComplexity_def,
    Set.ncard_eq_toFinset_card _ hfin]
  have hunion : hfin.toFinset = (Finset.range B).biUnion (phaseFactors m L) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, phaseFactors, Finset.mem_filter,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i % B, Nat.mod_lt i hB_pos, ⟨i, rfl⟩, i, rfl, rfl⟩
    · rintro ⟨_, _, hu, _⟩
      exact hu
  have hdisj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) (phaseFactors m L) := by
    intro s₁ _ s₂ _ hne
    change Disjoint (phaseFactors m L s₁) (phaseFactors m L s₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [phaseFactors, Finset.mem_filter, Set.Finite.mem_toFinset] at hu₁ hu₂
    rcases hu₁ with ⟨_, i₁, hi₁, hinf₁⟩
    rcases hu₂ with ⟨_, i₂, hi₂, hinf₂⟩
    have heq : i₁ % B = i₂ % B := hsync L hL i₁ i₂ (hinf₁.trans hinf₂.symm)
    exact hne (hi₁.symm.trans (heq.trans hi₂))
  rw [hunion, Finset.card_biUnion hdisj]
  have hsum :
      (∑ s ∈ Finset.range B, (phaseFactors m L s).card) =
        ∑ s ∈ Finset.range B, derivComplexity m ((L + s) / B) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    exact card_phaseFactors hm L (Finset.mem_range.mp hs)
  rw [hsum]
  let a := L / B
  let r := L % B
  have hr_lt : r < B := Nat.mod_lt L hB_pos
  have hL_eq : L = a * B + r := div_mul_add_mod_eq rfl
  have hsplit : B = (B - r) + r := (Nat.sub_add_cancel hr_lt.le).symm
  nth_rw 1 [hsplit]
  rw [Finset.sum_range_add]
  have h1 :
      (∑ s ∈ Finset.range (B - r), derivComplexity m ((L + s) / B)) =
        (B - r) * derivComplexity m a := by
    have hcongr :
        (∑ s ∈ Finset.range (B - r), derivComplexity m ((L + s) / B)) =
          ∑ _ ∈ Finset.range (B - r), derivComplexity m a := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s < B - r := Finset.mem_range.mp hs
      have hdiv : (L + s) / B = a := by
        have hadd : L + s = r + s + B * a := by rw [hL_eq]; ring
        rw [hadd, Nat.add_mul_div_left _ _ hB_pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 :
      (∑ s ∈ Finset.range r, derivComplexity m ((L + (B - r + s)) / B)) =
        r * derivComplexity m (a + 1) := by
    have hcongr :
        (∑ s ∈ Finset.range r, derivComplexity m ((L + (B - r + s)) / B)) =
          ∑ _ ∈ Finset.range r, derivComplexity m (a + 1) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s < r := Finset.mem_range.mp hs
      have hdiv : (L + (B - r + s)) / B = a + 1 := by
        have hadd : L + (B - r + s) = s + B * (a + 1) := by
          rw [hL_eq]
          have : r ≤ B := hr_lt.le
          calc
            a * B + r + (B - r + s) = a * B + (r + (B - r)) + s := by ring
            _ = a * B + B + s := by rw [Nat.add_sub_cancel' this]
            _ = s + B * (a + 1) := by ring
        rw [hadd, Nat.add_mul_div_left _ _ hB_pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [h1, h2]

/-- Conditional complexity recurrence at residue `r = 0`: under synchronization of `derivWord m`
at delay `2 * blockLen m - 1`, `p_m(B * n) = p_m(n) + (B - 1) * p_m(n + 1)` for all `n ≥ 2`. -/
theorem wordComplexity_recurrence_zero_of_sync {m : ℕ} (hm : 1 ≤ m)
    (hsync : SynchronizesAt m (2 * blockLen m - 1)) :
    ∀ n ≥ 2,
      wordComplexity m (blockLen m * n) =
        wordComplexity m n + (blockLen m - 1) * wordComplexity m (n + 1) := by
  intro n hn
  let B := blockLen m
  have hB : 2 ≤ B := two_le_blockLen m
  have hBn_ge : 2 * B ≤ B * n := by
    rw [mul_comm 2 B]
    exact Nat.mul_le_mul_left B hn
  have hBn1 : 1 ≤ B * n := by omega
  have hL : 2 * B - 1 ≤ B * n - 1 := by omega
  have hdes := derivComplexity_desubstitution hm hsync (B * n - 1) hL
  have hdecomp : B * n - 1 = (B - 1) + B * (n - 1) := by
    calc
      B * n - 1 = B * ((n - 1) + 1) - 1 := by rw [Nat.sub_add_cancel (by omega)]
      _ = B * (n - 1) + B - 1 := by ring_nf
      _ = (B - 1) + B * (n - 1) := by omega
  have hdiv : (B * n - 1) / B = n - 1 := by
    rw [hdecomp, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega : B - 1 < B), zero_add]
  have hmod : (B * n - 1) % B = B - 1 := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : B - 1 < B)]
  rw [hdiv, hmod] at hdes
  have hsub_rem : B - (B - 1) = 1 := by omega
  have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  rw [hsub_rem, one_mul, hsucc] at hdes
  rw [wordComplexity_eq_two_mul_derivComplexity hm hBn1, hdes, Nat.mul_add,
    ← wordComplexity_eq_two_mul_derivComplexity hm (by omega : 1 ≤ n),
    mul_left_comm 2 (B - 1) (derivComplexity m n),
    show derivComplexity m n = derivComplexity m (n + 1 - 1) from rfl,
    ← wordComplexity_eq_two_mul_derivComplexity hm (by omega : 1 ≤ n + 1)]

/-- Conditional complexity recurrence at residue `1 ≤ r ≤ blockLen m - 1`: under synchronization of
`derivWord m` at delay `2 * blockLen m - 1`,
`p_m(B * n + r) = (B + 1 - r) * p_m(n + 1) + (r - 1) * p_m(n + 2)` for all `n ≥ 2`. -/
theorem wordComplexity_recurrence_pos_of_sync {m : ℕ} (hm : 1 ≤ m)
    (hsync : SynchronizesAt m (2 * blockLen m - 1)) :
    ∀ n ≥ 2, ∀ r, 1 ≤ r → r ≤ blockLen m - 1 →
      wordComplexity m (blockLen m * n + r) =
        (blockLen m + 1 - r) * wordComplexity m (n + 1) +
          (r - 1) * wordComplexity m (n + 2) := by
  intro n hn r hr1 hr2
  let B := blockLen m
  have hB : 2 ≤ B := two_le_blockLen m
  have hBn_ge : 2 * B ≤ B * n := by
    rw [mul_comm 2 B]
    exact Nat.mul_le_mul_left B hn
  have hBnr1 : 1 ≤ B * n + r := by omega
  have hL : 2 * B - 1 ≤ B * n + r - 1 := by omega
  have hdes := derivComplexity_desubstitution hm hsync (B * n + r - 1) hL
  have hdecomp : B * n + r - 1 = (r - 1) + B * n := by omega
  have hdiv : (B * n + r - 1) / B = n := by
    rw [hdecomp, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega : r - 1 < B), zero_add]
  have hmod : (B * n + r - 1) % B = r - 1 := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r - 1 < B)]
  rw [hdiv, hmod] at hdes
  have hsub_rem : B - (r - 1) = B + 1 - r := by omega
  rw [hsub_rem] at hdes
  rw [wordComplexity_eq_two_mul_derivComplexity hm hBnr1, hdes, Nat.mul_add,
    mul_left_comm 2 (B + 1 - r) (derivComplexity m n),
    mul_left_comm 2 (r - 1) (derivComplexity m (n + 1)),
    show derivComplexity m n = derivComplexity m (n + 1 - 1) from rfl,
    show derivComplexity m (n + 1) = derivComplexity m (n + 2 - 1) from rfl,
    ← wordComplexity_eq_two_mul_derivComplexity hm (by omega : 1 ≤ n + 1),
    ← wordComplexity_eq_two_mul_derivComplexity hm (by omega : 1 ≤ n + 2)]

private lemma synchronizesAt_one_nonvacuity : SynchronizesAt 1 (2 * blockLen 1 - 1) := by
  rw [synchronizesAt_iff_exact, blockLen_one]
  intro i j hij
  by_contra hne
  have hmod : (i % 2 = 0 ∧ j % 2 = 1) ∨ (i % 2 = 1 ∧ j % 2 = 0) := by omega
  have hpair : ∀ a b : ℕ, InfiniteWord.infSlice (derivWord 1) (2 * a) 3 =
      InfiniteWord.infSlice (derivWord 1) (2 * b + 1) 3 → False := by
    intro a b hab
    have hget : ∀ k < 3, derivWord 1 (2 * a + k) = derivWord 1 (2 * b + 1 + k) := by
      intro k hk
      have h0 := congrArg (·[k]?) hab
      rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem (by simp [hk]),
        InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at h0
      exact Option.some.inj h0
    have h0 : derivWord 1 (2 * b + 1) = true := by
      have hg := hget 0 (by decide)
      rw [add_zero, derivWord_two_mul le_rfl, add_zero] at hg
      exact hg.symm
    have h2 : derivWord 1 (2 * (b + 1) + 1) = true := by
      have hg := hget 2 (by decide)
      rw [show 2 * a + 2 = 2 * (a + 1) by omega, derivWord_two_mul le_rfl,
        show 2 * b + 1 + 2 = 2 * (b + 1) + 1 by omega] at hg
      exact hg.symm
    have heta : etaBit 1 = true := by decide
    have hb0 : derivWord 1 b = false := by
      have hend := derivWord_block_end le_rfl b
      rw [blockLen_one, heta, show b * 2 + (2 - 1) = 2 * b + 1 by omega, h0] at hend
      revert hend
      cases derivWord 1 b <;> decide
    have hb1 : derivWord 1 (b + 1) = false := by
      have hend := derivWord_block_end le_rfl (b + 1)
      rw [blockLen_one, heta, show (b + 1) * 2 + (2 - 1) = 2 * (b + 1) + 1 by omega, h2] at hend
      revert hend
      cases derivWord 1 (b + 1) <;> decide
    refine no_false_false_derivWord le_rfl ⟨b, ?_⟩
    refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
    have hk : k < 2 := by simpa using hk₁
    rw [List.getElem_infSlice]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp [hb0, hb1]
  rcases hmod with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have hi_eq : i = 2 * (i / 2) := by omega
    have hj_eq : j = 2 * (j / 2) + 1 := by omega
    exact hpair (i / 2) (j / 2) (by simpa [← hi_eq, ← hj_eq] using hij)
  · have hi_eq : i = 2 * (i / 2) + 1 := by omega
    have hj_eq : j = 2 * (j / 2) := by omega
    exact hpair (j / 2) (i / 2) (by simpa [← hi_eq, ← hj_eq] using hij.symm)

end Papers.arxiv_2604_06243
