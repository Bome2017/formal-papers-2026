module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Binary Representations, Least Significant Bit, and Bit-Reversal Permutation

This module formalizes the binary-string primitives from Section 2.1 of Shibata and Fujie
(`arXiv:2608.03351`), reusing `Cslib.BitString.lowBits`, `Cslib.BitString.binaryValue`, and
`Cslib.BitString.lsbValue` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2608_03351.binK`: `k`-bit big-endian binary representation `bin_k(x)`.
* `Papers.arxiv_2608_03351.binInt`: integer value `int(B)` of a binary string `B`.
* `Papers.arxiv_2608_03351.bitRev`: the `k`-bit reversal permutation `π_k : Z_{2^k} → Z_{2^k}`.
* `Papers.arxiv_2608_03351.lsb`: position of the least significant `1`-bit `LSB(x)`.

## Main results

* `Papers.arxiv_2608_03351.bitRev_involutive`: `π_k(π_k(x)) = x` for `x < 2 ^ k`.
* `Papers.arxiv_2608_03351.bitRev_mul_pow_add`: decomposition formula
  `π_{q+r}(a * 2^q + b) = π_q(b) * 2^r + π_r(a)` for `b < 2 ^ q`.
* `Papers.arxiv_2608_03351.binK_eq_lsb`: `bin_α(x) = bin_{α-k-1}(u) ++ [true] ++ 0^k`
  for `0 < x < 2 ^ α` with `k = lsb x` and `u = x / 2 ^ (k + 1)`.
-/

public section

namespace Papers.arxiv_2608_03351

open Cslib.BitString

/-- The `k`-bit most-significant-first binary representation `bin_k(x)` of `x < 2 ^ k`. -/
def binK (k x : ℕ) : List Bool := (lowBits k x).reverse

/-- The integer `int(B)` represented by a most-significant-first binary string `B`. -/
abbrev binInt (B : List Bool) : ℕ := binaryValue B

/-- The `k`-bit reversal permutation `π_k(x) = int(bin_k(x)^R)`. -/
def bitRev (k x : ℕ) : ℕ := binaryValue (lowBits k x)

/-- The position `LSB(x)` of the least significant `1`-bit in the binary representation of `x`
(equals the 2-adic valuation of `x` for `x ≥ 1`, and `0` for `x = 0`). -/
def lsb (x : ℕ) : ℕ := x.factorization 2

@[simp] theorem length_binK (k x : ℕ) : (binK k x).length = k := by
  simp [binK]

theorem binInt_binK {k x : ℕ} (hx : x < 2 ^ k) : binInt (binK k x) = x := by
  rw [binK, binInt, ← lsbValue_eq_binaryValue_reverse, lsbValue_lowBits hx]

theorem bitRev_eq_binInt_reverse (k x : ℕ) : bitRev k x = binInt (binK k x).reverse := by
  simp [bitRev, binK, binInt]

theorem bitRev_lt (k x : ℕ) : bitRev k x < 2 ^ k := by
  rw [bitRev]
  simpa only [length_lowBits] using binaryValue_lt_two_pow (lowBits k x)

theorem bitRev_involutive {k x : ℕ} (hx : x < 2 ^ k) : bitRev k (bitRev k x) = x := by
  have hval : bitRev k x = lsbValue (lowBits k x).reverse := by
    rw [bitRev, lsbValue_eq_binaryValue_reverse, List.reverse_reverse]
  have h1 : lowBits k (bitRev k x) = (lowBits k x).reverse := by
    have h2 := lowBits_lsbValue (lowBits k x).reverse
    rw [List.length_reverse, length_lowBits] at h2
    rwa [← hval] at h2
  rw [bitRev, h1, ← lsbValue_eq_binaryValue_reverse, lsbValue_lowBits hx]

theorem bitRev_injective {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : bitRev k x = bitRev k y) : x = y := by
  have h' := congrArg (bitRev k) h
  rwa [bitRev_involutive hx, bitRev_involutive hy] at h'

theorem bitRev_mod (k x : ℕ) : bitRev k (x % 2 ^ k) = bitRev k x := by
  rw [bitRev, lowBits_mod_two_pow, bitRev]

@[simp] theorem bitRev_zero (k : ℕ) : bitRev k 0 = 0 := by
  have hlow : lowBits k 0 = List.replicate k false := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [lowBits]
  rw [bitRev, hlow]
  simpa [binaryValue] using binaryValue_replicate_false_append k []

theorem bitRev_zero_iff {k x : ℕ} (hx : x < 2 ^ k) : bitRev k x = 0 ↔ x = 0 :=
  ⟨fun h => bitRev_injective hx (Nat.pos_of_ne_zero (by positivity)) (h.trans (bitRev_zero k).symm),
    fun h => h ▸ bitRev_zero k⟩

theorem bitRev_max (k : ℕ) : bitRev k (2 ^ k - 1) = 2 ^ k - 1 := by
  have hlow : lowBits k (2 ^ k - 1) = List.replicate k true := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [length_lowBits] at hi
    simp [lowBits, Nat.testBit_two_pow_sub_one, hi]
  rw [bitRev, hlow]
  have h := binaryValue_replicate_true k
  omega

/-- Big-endian binary value of a concatenation of binary words. -/
theorem binaryValue_append (u v : List Bool) :
    binaryValue (u ++ v) = binaryValue u * 2 ^ v.length + binaryValue v := by
  induction v using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton v b ih =>
    rw [← List.append_assoc, binaryValue_snoc, binaryValue_snoc, ih,
      List.length_append, List.length_singleton, Nat.pow_succ]
    ring

/-- Splitting `lowBits (q + r) (a * 2 ^ q + b)` into low `q` bits and high `r` bits. -/
theorem lowBits_mul_pow_add (q r a b : ℕ) (hb : b < 2 ^ q) :
    lowBits (q + r) (a * 2 ^ q + b) = lowBits q b ++ lowBits r a := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [length_lowBits] at hi
  by_cases hiq : i < q
  · rw [List.getElem_append_left (by simp [hiq])]
    simp only [lowBits, List.getElem_map, List.getElem_range]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (a * 2 ^ q + b) / 2 ^ i = a * 2 ^ (q - i) + b / 2 ^ i := by
      have hpow : 2 ^ q = 2 ^ (q - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel hiq.le]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (a * 2 ^ (q - i)) (2 ^ i),
        Nat.mul_add_div (Nat.two_pow_pos i)]
    rw [hdiv]
    have h2 : 2 ∣ 2 ^ (q - i) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨c, hc⟩
    rw [hc, Nat.mul_left_comm, Nat.mul_add_mod]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [lowBits, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ q * 2 ^ (i - q) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ q),
      Nat.mul_add_div (Nat.two_pow_pos q), Nat.div_eq_of_lt hb, Nat.add_zero]

/-- Master decomposition formula for the bit-reversal permutation:
`π_{q + r}(a * 2 ^ q + b) = π_q(b) * 2 ^ r + π_r(a)` whenever `b < 2 ^ q`. -/
theorem bitRev_mul_pow_add {q r a b : ℕ} (hb : b < 2 ^ q) :
    bitRev (q + r) (a * 2 ^ q + b) = bitRev q b * 2 ^ r + bitRev r a := by
  rw [bitRev, lowBits_mul_pow_add q r a b hb, binaryValue_append, length_lowBits, bitRev, bitRev]

/-- Big-endian decomposition of `binK (q + r) (a * 2 ^ q + b)` as `binK r a ++ binK q b`. -/
theorem binK_mul_pow_add {q r a b : ℕ} (hb : b < 2 ^ q) :
    binK (q + r) (a * 2 ^ q + b) = binK r a ++ binK q b := by
  rw [binK, lowBits_mul_pow_add q r a b hb, List.reverse_append, binK, binK]

@[simp] theorem bitRev_one_bit (b : ℕ) : bitRev 1 b = b % 2 := by
  rw [bitRev, lowBits]
  simp only [List.range_one, List.map_cons, List.map_nil, binaryValue, List.foldl_cons,
    List.foldl_nil, Nat.mul_zero, Nat.zero_add, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h]

theorem bitRev_one {k : ℕ} (hk : 1 ≤ k) : bitRev k 1 = 2 ^ (k - 1) := by
  have h : k = 1 + (k - 1) := by omega
  conv_lhs => rw [h]
  have := bitRev_mul_pow_add (q := 1) (r := k - 1) (a := 0) (b := 1) (by omega)
  simpa using this

theorem bitRev_two_bits (b : ℕ) (hb : b < 4) :
    bitRev 2 b = (b % 2) * 2 + b / 2 := by
  have := bitRev_mul_pow_add (q := 1) (r := 1) (a := b / 2) (b := b % 2) (by omega)
  have hdecomp : b / 2 * 2 ^ 1 + b % 2 = b := by omega
  rw [hdecomp] at this
  simpa [Nat.mod_eq_of_lt (show b / 2 < 2 by omega)] using this

theorem pow_lsb_dvd (x : ℕ) : 2 ^ lsb x ∣ x :=
  Nat.ordProj_dvd x 2

theorem not_pow_lsb_succ_dvd {x : ℕ} (hx : x ≠ 0) : ¬ (2 ^ (lsb x + 1) ∣ x) :=
  Nat.pow_succ_factorization_not_dvd hx Nat.prime_two

theorem lsb_lt_of_lt_two_pow {α x : ℕ} (hx0 : 0 < x) (hx : x < 2 ^ α) : lsb x < α := by
  by_contra h
  have hle : α ≤ lsb x := by omega
  have hdvd : 2 ^ α ∣ x := (Nat.pow_dvd_pow 2 hle).trans (pow_lsb_dvd x)
  have hle' : 2 ^ α ≤ x := Nat.le_of_dvd hx0 hdvd
  omega

theorem pow_dvd_iff_le_lsb {x k : ℕ} (hx : x ≠ 0) : 2 ^ k ∣ x ↔ k ≤ lsb x :=
  Nat.prime_two.pow_dvd_iff_le_factorization hx

/-- Decomposition of any positive integer `x` as `(2 * u + 1) * 2 ^ (lsb x)`. -/
theorem eq_two_mul_add_one_mul_pow_lsb {x : ℕ} (hx : x ≠ 0) :
    x = (2 * (x / 2 ^ (lsb x + 1)) + 1) * 2 ^ lsb x := by
  set k := lsb x with hk_def
  obtain ⟨q, hq⟩ : 2 ^ k ∣ x := pow_lsb_dvd x
  have hq_odd : q % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2 with ⟨c, rfl⟩
    have hdvd : 2 ^ (k + 1) ∣ x := ⟨c, by rw [hq, Nat.pow_succ]; ring⟩
    exact not_pow_lsb_succ_dvd hx (hk_def ▸ hdvd)
  have hdiv : x / 2 ^ (k + 1) = q / 2 := by
    rw [hq, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
  rw [hdiv]
  have hq' : 2 * (q / 2) + 1 = q := by omega
  rw [hq', hq, Nat.mul_comm]

/-- Explicit decomposition `x = u * 2 ^ (lsb x + 1) + 2 ^ lsb x`. -/
theorem eq_div_mul_pow_succ_add_pow_lsb {x : ℕ} (hx : x ≠ 0) :
    x = (x / 2 ^ (lsb x + 1)) * 2 ^ (lsb x + 1) + 2 ^ lsb x := by
  set k := lsb x
  set u := x / 2 ^ (k + 1)
  have h : x = (2 * u + 1) * 2 ^ k := eq_two_mul_add_one_mul_pow_lsb hx
  calc
    x = (2 * u + 1) * 2 ^ k := h
    _ = u * (2 ^ k * 2) + 2 ^ k := by ring
    _ = u * 2 ^ (k + 1) + 2 ^ k := by rw [Nat.pow_succ]

/-- Binary-string form of `lsb`: `bin_α(x) = bin_{α - k - 1}(u) ++ [true] ++ 0^k`. -/
theorem binK_eq_lsb {α x : ℕ} (hx0 : 0 < x) (hx : x < 2 ^ α) :
    binK α x = binK (α - lsb x - 1) (x / 2 ^ (lsb x + 1)) ++
      [true] ++ List.replicate (lsb x) false := by
  set k := lsb x
  set u := x / 2 ^ (k + 1)
  have hk : k < α := lsb_lt_of_lt_two_pow hx0 hx
  have hdecomp : x = u * 2 ^ (k + 1) + 2 ^ k := eq_div_mul_pow_succ_add_pow_lsb (by omega)
  have hα : α = (k + 1) + (α - k - 1) := by omega
  conv_lhs => rw [hα, hdecomp]
  rw [binK_mul_pow_add (Nat.pow_lt_pow_right (by omega) (by omega))]
  have hpow : binK (k + 1) (2 ^ k) = [true] ++ List.replicate k false := by
    have h1 : 2 ^ k = 1 * 2 ^ k + 0 := by omega
    rw [h1, binK_mul_pow_add (Nat.two_pow_pos k)]
    have hzero : binK k 0 = List.replicate k false := by
      rw [binK]
      have : lowBits k 0 = List.replicate k false := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp [lowBits]
      simp [this]
    have hone : binK 1 1 = [true] := by simp [binK, lowBits]
    rw [hone, hzero]
  rw [hpow, List.append_assoc]

/-- `lsb` of `x = (2 * u + 1) * 2 ^ k` is `k`. -/
theorem lsb_two_mul_add_one_mul_pow (u k : ℕ) : lsb ((2 * u + 1) * 2 ^ k) = k := by
  have hne : (2 * u + 1) * 2 ^ k ≠ 0 := by positivity
  apply le_antisymm
  · by_contra hgt
    have hle : k + 1 ≤ lsb ((2 * u + 1) * 2 ^ k) := by omega
    have hdvd : 2 ^ (k + 1) ∣ (2 * u + 1) * 2 ^ k :=
      (Nat.pow_dvd_pow 2 hle).trans (pow_lsb_dvd _)
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2] at hdvd
    have h2 : 2 ∣ 2 * u + 1 :=
      (Nat.mul_dvd_mul_iff_right (Nat.two_pow_pos k)).mp hdvd
    omega
  · exact (pow_dvd_iff_le_lsb hne).mp ⟨2 * u + 1, by ring⟩

/-- For `k < α`, the count of `x ∈ {1, ..., 2 ^ α - 1}` with `lsb x = k` is `2 ^ (α - k - 1)`. -/
theorem card_filter_lsb_eq {α k : ℕ} (hk : k < α) :
    ((Finset.Ico 1 (2 ^ α)).filter (fun x => lsb x = k)).card = 2 ^ (α - k - 1) := by
  have hcard : (Finset.range (2 ^ (α - k - 1))).card = 2 ^ (α - k - 1) := Finset.card_range _
  rw [← hcard]
  refine Finset.card_bij (fun x _ => x / 2 ^ (k + 1)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    have hpow : 2 ^ α = 2 ^ (α - k - 1) * 2 ^ (k + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx hy
    have hx' := eq_div_mul_pow_succ_add_pow_lsb (x := x) (by omega)
    have hy' := eq_div_mul_pow_succ_add_pow_lsb (x := y) (by omega)
    rw [hx.2] at hx'
    rw [hy.2] at hy'
    rw [hxy] at hx'
    omega
  · intro u hu
    rw [Finset.mem_range] at hu
    refine ⟨(2 * u + 1) * 2 ^ k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.mul_pos (by omega) (Nat.two_pow_pos k), ?_⟩, lsb_two_mul_add_one_mul_pow u k⟩
      have hpow : 2 ^ α = 2 ^ (α - k - 1) * 2 ^ (k + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.pow_succ]
      have : 2 * u + 1 < 2 * 2 ^ (α - k - 1) := by omega
      calc
        (2 * u + 1) * 2 ^ k < (2 * 2 ^ (α - k - 1)) * 2 ^ k :=
          Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos k)
        _ = 2 ^ (α - k - 1) * (2 ^ k * 2) := by ring
    · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      omega

end Papers.arxiv_2608_03351
