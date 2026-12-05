module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dortmann, Markus Vieth, Bertil Schmidt,
   "Cuckoo-GPU: Accelerating Cuckoo Filters on Modern GPUs", arXiv:2603.15486,
   https://arxiv.org/abs/2603.15486. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15486.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
# SWAR Bitwise Primitives and Aligned Vectorized Bucket Scanning

Formalizes the SIMD-Within-A-Register (SWAR) primitives and bucket scanning routines used in
*Cuckoo-GPU* (`arXiv:2603.15486`, Sections 4.3–4.5, Algorithms 1–3):

- **SWAR zero-lane detection** (`main.tex:286, 353, 419, 464`): Mycroft / Bit Twiddling Hacks
  mask `zeroMask p w = (w - lowMask p) &&& ~~~w &&& highMask p`, `hasZeroSegment`, and
  least-significant set bit lane decoding `findFirstSetLane` (modeling CUDA `FindFirstSet`).
- **Exactness despite upper-lane borrow propagation**: proves that `zeroMask p w ≠ 0` iff some
  lane is zero, that `ctzOpt (zeroMask p w)` identifies bit `j₀ * f + (f - 1)` for the *exact*
  smallest zero lane `j₀` (even though upper lanes can exhibit borrow artifacts, illustrated by a
  concrete theorem at `w = 0x0100#64`), and proves exact matching for `w ^^^ broadcastTag p tag`.
- **Wrap-around and aligned vectorized bucket scanning** (`main.tex:348-351, 408-425, 458-462`):
  proves that wrap-around starting from `startWordIdx` visits every word once, and that aligned
  vectorized loads (`AlignDown` + stride `loadWidthWords`) stay strictly in-bounds and partition
  the bucket whenever `0 < loadWidthWords` and `loadWidthWords ∣ p.wordsPerBucket`, yielding exact
  correctness of Algorithm 2's `Find(bucket, tag)`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_15486

/-! ## SWAR Lane Masks and Mycroft Zero-Lane Detection -/

/-- Packed word mask with the most-significant bit of every `fpBits`-wide lane set to `1`
(e.g. `0x8080808080808080` for `f = 8, W = 64` or `0x8000800080008000` for `f = 16, W = 64`). -/
@[expose] def highMask (p : LayoutParams) : BitVec p.wordBits :=
  broadcastTag p (BitVec.ofNat p.fpBits (2 ^ (p.fpBits - 1)))

/-- Helper: `1 < 2 ^ n` for any `n > 0`. -/
private theorem one_lt_two_pow_of_pos {n : ℕ} (hn : 0 < n) : 1 < 2 ^ n := by
  have := Nat.one_le_two_pow (n := n - 1)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  omega

/-- Helper: `(1 : BitVec f).toNat = 1` whenever `0 < f`. -/
private theorem toNat_one_of_pos {f : ℕ} (hf : 0 < f) : (1 : BitVec f).toNat = 1 := by
  simp [Nat.mod_eq_of_lt (one_lt_two_pow_of_pos hf)]

/-- Extracting any lane of `lowMask p` yields `1`. -/
@[simp]
theorem extractTag_lowMask (p : LayoutParams) (slot : Fin p.tagsPerWord) :
    extractTag p (lowMask p) slot = 1 := by
  rw [← broadcastTag_one, extractTag_broadcastTag]

/-- Extracting any lane of `highMask p` yields `2 ^ (p.fpBits - 1)` (the lane MSB). -/
@[simp]
theorem extractTag_highMask (p : LayoutParams) (slot : Fin p.tagsPerWord) :
    extractTag p (highMask p) slot = BitVec.ofNat p.fpBits (2 ^ (p.fpBits - 1)) :=
  extractTag_broadcastTag p _ slot

/-- Bitwise characterization of `highMask p`: for `i < p.wordBits`, bit `i` is `true` iff
`i % p.fpBits = p.fpBits - 1` (the MSB of its lane). -/
theorem getLsbD_highMask (p : LayoutParams) {i : ℕ} (hi : i < p.wordBits) :
    (highMask p).getLsbD i = decide (i % p.fpBits = p.fpBits - 1) := by
  have hq : i / p.fpBits < p.tagsPerWord := by
    rw [← p.hpack] at hi
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr : i % p.fpBits < p.fpBits := Nat.mod_lt i p.fpBits_pos
  have hdecomp : (i / p.fpBits) * p.fpBits + i % p.fpBits = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i p.fpBits
  have hbit := congrArg (fun v => v.getLsbD (i % p.fpBits))
    (extractTag_highMask p ⟨i / p.fpBits, hq⟩)
  rw [getLsbD_extractTag p (highMask p) ⟨i / p.fpBits, hq⟩ hr, hdecomp] at hbit
  rw [hbit]
  simp only [BitVec.getLsbD_ofNat, hr, decide_true, Bool.true_and, Nat.testBit_two_pow]
  exact decide_eq_decide.mpr eq_comm

/-- Mycroft / Bit Twiddling Hacks SWAR zero-lane mask (Section 4.3, `main.tex:286, 353, 419, 464`):
`zeroMask p w = (w - lowMask p) &&& ~~~w &&& highMask p`. -/
@[expose] def zeroMask (p : LayoutParams) (w : BitVec p.wordBits) : BitVec p.wordBits :=
  (w - lowMask p) &&& ~~~w &&& highMask p

/-- SWAR predicate testing whether a packed word has at least one zero lane
(Algorithm 2, `main.tex:419`). -/
@[expose] def hasZeroSegment (p : LayoutParams) (w : BitVec p.wordBits) : Bool :=
  zeroMask p w != 0

/-! ### Base-`2^f` Lane Arithmetic and Exact SWAR Proof -/

/-- Exact base-`2^f` lane decomposition of a packed word. -/
theorem toNat_eq_sum_extractTag (p : LayoutParams) (w : BitVec p.wordBits) :
    w.toNat = ∑ j : Fin p.tagsPerWord, (extractTag p w j).toNat * 2 ^ (j.val * p.fpBits) := by
  conv_lhs => rw [← packLanes_extractTag p w]
  exact toNat_packLanes p (extractTag p w)

/-- Helper: integer prefix decomposition of `w.toNat` modulo `2 ^ (m * p.fpBits)`. -/
private theorem toNat_mod_two_pow_mul (p : LayoutParams) (w : BitVec p.wordBits) {m : ℕ}
    (hm : m ≤ p.tagsPerWord) :
    w.toNat % 2 ^ (m * p.fpBits) =
      ∑ j : Fin m, (extractTag p w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).toNat *
        2 ^ (j.val * p.fpBits) := by
  rw [toNat_eq_sum_extractTag p w]
  let loSet := Finset.univ.filter fun j : Fin p.tagsPerWord => j.val < m
  let hiSet := Finset.univ.filter fun j : Fin p.tagsPerWord => ¬(j.val < m)
  have hsplit : (∑ j : Fin p.tagsPerWord, (extractTag p w j).toNat * 2 ^ (j.val * p.fpBits)) =
      (∑ j ∈ loSet, (extractTag p w j).toNat * 2 ^ (j.val * p.fpBits)) +
      (∑ j ∈ hiSet, (extractTag p w j).toNat * 2 ^ (j.val * p.fpBits)) := by
    simpa only [loSet, hiSet] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p.tagsPerWord => j.val < m)
        (fun j => (extractTag p w j).toNat * 2 ^ (j.val * p.fpBits))).symm
  have hlo_eq : (∑ j ∈ loSet, (extractTag p w j).toNat * 2 ^ (j.val * p.fpBits)) =
      ∑ j : Fin m, (extractTag p w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).toNat *
        2 ^ (j.val * p.fpBits) := by
    refine Finset.sum_bij (fun (j : Fin p.tagsPerWord) (hj : j ∈ loSet) =>
        (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro b _
      refine ⟨⟨b.val, Nat.lt_of_lt_of_le b.isLt hm⟩, ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩
    · intro _ _; rfl
  have hhi_dvd : 2 ^ (m * p.fpBits) ∣
      ∑ j ∈ hiSet, (extractTag p w j).toNat * 2 ^ (j.val * p.fpBits) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hge : m ≤ j.val := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
    refine dvd_mul_of_dvd_right ?_ _
    exact Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right p.fpBits hge)
  obtain ⟨q, hq⟩ := hhi_dvd
  rw [hsplit, hlo_eq, hq, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt
    (sum_lane_fn_lt_two_pow m fun j => (extractTag p w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).isLt)

/-- Helper: lane-wise low-mask prefix modulo `2 ^ (m * p.fpBits)`. -/
private theorem lowMask_toNat_mod (p : LayoutParams) {m : ℕ} (hm : m ≤ p.tagsPerWord) :
    (lowMask p).toNat % 2 ^ (m * p.fpBits) = ∑ j : Fin m, 2 ^ (j.val * p.fpBits) := by
  rw [toNat_mod_two_pow_mul p (lowMask p) hm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extractTag_lowMask, toNat_one_of_pos p.fpBits_pos, one_mul]

/-- Helper: for non-zero `v : BitVec f` (`f > 0`), `(v - 1).toNat = v.toNat - 1`. -/
private theorem toNat_sub_one_of_ne_zero {f : ℕ} (hf : 0 < f) {v : BitVec f} (hv : v ≠ 0) :
    (v - 1).toNat = v.toNat - 1 := by
  have hv_pos : 0 < v.toNat := by
    by_contra h0
    exact hv (BitVec.eq_of_toNat_eq (by simp; omega))
  rw [BitVec.toNat_sub, toNat_one_of_pos hf]
  have hlt : v.toNat < 2 ^ f := v.isLt
  have hadd : 2 ^ f - 1 + v.toNat = (v.toNat - 1) + 2 ^ f := by omega
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Helper: `(0 : BitVec n).toNat = 0` stated with `OfNat` zero for `rw`. -/
private theorem bitVec_toNat_zero (n : ℕ) : (0 : BitVec n).toNat = 0 :=
  BitVec.toNat_zero

/-- Helper: `(0 : BitVec n).getLsbD i = false` stated with `OfNat` zero for `rw`. -/
private theorem bitVec_getLsbD_zero (n i : ℕ) : (0 : BitVec n).getLsbD i = false :=
  BitVec.getLsbD_zero

/-- Single-lane SWAR step: for any non-zero `v : BitVec f` (`f > 0`),
`(v - 1) &&& ~~~v &&& 2^(f-1) = 0`. -/
private theorem lane_swar_eq_zero_of_ne_zero {f : ℕ} (hf : 0 < f) {v : BitVec f} (hv : v ≠ 0) :
    (v - 1) &&& ~~~v &&& BitVec.ofNat f (2 ^ (f - 1)) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [bitVec_getLsbD_zero]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    hb, decide_true, Bool.true_and, Nat.testBit_two_pow]
  by_cases hmsb : f - 1 = b
  · subst hmsb
    have hv_sub : (v - 1).toNat = v.toNat - 1 := toNat_sub_one_of_ne_zero hf hv
    have hpow : 2 ^ f = 2 * 2 ^ (f - 1) := by
      conv_lhs => rw [show f = (f - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    by_cases hhi : 2 ^ (f - 1) ≤ v.toNat
    · have hv_msb : v.getLsbD (f - 1) = true := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq]
        have hlt := v.isLt
        rw [hpow] at hlt
        have hdiv : v.toNat / 2 ^ (f - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [hdiv]
      rw [hv_msb]
      simp
    · have hsub_msb : (v - 1).getLsbD (f - 1) = false := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, hv_sub,
          Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (v.toNat - 1) / 2 ^ (f - 1) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      rw [hsub_msb]
      simp
  · simp [hmsb]

/-- Helper: modular subtraction congruence `(2^W - b + a) % M = a % M - b % M` when `M ∣ 2^W`,
`b < 2^W`, and `b % M ≤ a % M`. -/
private theorem sub_mod_of_dvd_of_mod_le {W M a b : ℕ} (hdvd : M ∣ 2 ^ W) (hb : b < 2 ^ W)
    (hle : b % M ≤ a % M) :
    (2 ^ W - b + a) % M = a % M - b % M := by
  obtain ⟨q, hq⟩ := hdvd
  have hM_pos : 0 < M := by
    by_contra h0
    have : M = 0 := by omega
    rw [this, zero_mul] at hq
    exact absurd hq (Nat.ne_of_gt (Nat.two_pow_pos W))
  have hb_lt_q : b / M < q := by
    have : b < M * q := hq ▸ hb
    exact Nat.div_lt_of_lt_mul this
  have hmul_sub : M * (q - b / M) = 2 ^ W - M * (b / M) := by
    rw [Nat.mul_sub, ← hq]
  have hdiv_b : M * (b / M) + b % M = b := Nat.div_add_mod b M
  have hdiv_a : M * (a / M) + a % M = a := Nat.div_add_mod a M
  have h1 : M * (b / M) ≤ 2 ^ W := by omega
  have hrearr : 2 ^ W - b + a = (a % M - b % M) + M * (q - b / M + a / M) := by
    rw [Nat.mul_add, hmul_sub]
    omega
  rw [hrearr, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt a hM_pos))

/-- Helper: modular subtraction with borrow `(2^W - b + a) % M = M + a % M - b % M` when `M ∣ 2^W`,
`b < 2^W`, and `a % M < b % M`. -/
private theorem sub_mod_of_dvd_of_mod_lt {W M a b : ℕ} (hdvd : M ∣ 2 ^ W) (hb : b < 2 ^ W)
    (hlt : a % M < b % M) :
    (2 ^ W - b + a) % M = M + a % M - b % M := by
  obtain ⟨q, hq⟩ := hdvd
  have hM_pos : 0 < M := by
    by_contra h0
    have : M = 0 := by omega
    rw [this, zero_mul] at hq
    exact absurd hq (Nat.ne_of_gt (Nat.two_pow_pos W))
  have hb_lt_q : b / M < q := by
    have : b < M * q := hq ▸ hb
    exact Nat.div_lt_of_lt_mul this
  have hdiv_b : M * (b / M) + b % M = b := Nat.div_add_mod b M
  have hdiv_a : M * (a / M) + a % M = a := Nat.div_add_mod a M
  have hq1 : 1 ≤ q := Nat.lt_of_le_of_lt (Nat.zero_le _) hb_lt_q
  have hb_le_q1 : b / M ≤ q - 1 := by omega
  have hb_mod_le : b % M ≤ M + a % M := by
    have := Nat.mod_lt b hM_pos
    omega
  have hrearr : 2 ^ W - b + a = (M + a % M - b % M) + M * (q - 1 - b / M + a / M) := by
    have hb_le : b ≤ 2 ^ W := Nat.le_of_lt hb
    have hqZ : (2 ^ W : ℤ) = (M : ℤ) * (q : ℤ) := by exact_mod_cast hq
    have hbZ : (M : ℤ) * (b / M : ℤ) + (b % M : ℤ) = (b : ℤ) := by exact_mod_cast hdiv_b
    have haZ : (M : ℤ) * (a / M : ℤ) + (a % M : ℤ) = (a : ℤ) := by exact_mod_cast hdiv_a
    zify [hb_le, hb_mod_le, hq1, hb_le_q1]
    nlinarith
  rw [hrearr, Nat.add_mul_mod_self_left]
  have hltM : M + a % M - b % M < M := by omega
  exact Nat.mod_eq_of_lt hltM

/-- Helper: extracting a lane from `(x % 2^(m*f))` agrees with extracting from `x` whenever
`j < m`. -/
private theorem div_mod_of_mod_two_pow_mul {f m j x : ℕ} (hj : j < m) :
    (x % 2 ^ (m * f)) / 2 ^ (j * f) % 2 ^ f = x / 2 ^ (j * f) % 2 ^ f := by
  have hdvd : 2 ^ (j * f) * 2 ^ f ∣ 2 ^ (m * f) := by
    rw [← Nat.pow_add, show j * f + f = (j + 1) * f by ring]
    exact Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right f hj)
  obtain ⟨r, hr⟩ := hdvd
  have hsplit : x = x % 2 ^ (m * f) + (x / 2 ^ (m * f) * r * 2 ^ f) * 2 ^ (j * f) := by
    have hdm : x % 2 ^ (m * f) + 2 ^ (m * f) * (x / 2 ^ (m * f)) = x := Nat.mod_add_div x _
    calc x = x % 2 ^ (m * f) + 2 ^ (m * f) * (x / 2 ^ (m * f)) := hdm.symm
      _ = x % 2 ^ (m * f) + (2 ^ (j * f) * 2 ^ f * r) * (x / 2 ^ (m * f)) := by rw [hr]
      _ = x % 2 ^ (m * f) + (x / 2 ^ (m * f) * r * 2 ^ f) * 2 ^ (j * f) := by ring
  conv_rhs => rw [hsplit]
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]

/-- Helper: extracting lane `j < m` from `w - lowMask p` when all lanes `< m` are non-zero
yields `extractTag p w j - 1`, and at the first zero lane `j₀ = m` yields `allOnes`. -/
private theorem extractTag_sub_lowMask_prefix (p : LayoutParams) (w : BitVec p.wordBits)
    {m : ℕ} (hm : m ≤ p.tagsPerWord)
    (hnz : ∀ j : Fin p.tagsPerWord, j.val < m → extractTag p w j ≠ 0) :
    (∀ j : Fin p.tagsPerWord, j.val < m →
      extractTag p (w - lowMask p) j = extractTag p w j - 1) ∧
    (∀ (j₀ : Fin p.tagsPerWord), j₀.val = m → extractTag p w j₀ = 0 →
      extractTag p (w - lowMask p) j₀ = BitVec.allOnes p.fpBits) := by
  have hpos_lane : ∀ j : Fin m,
      1 ≤ (extractTag p w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).toNat := by
    intro j
    have hne := hnz ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ j.isLt
    by_contra h0
    exact hne (BitVec.eq_of_toNat_eq (by simp; omega))
  have hw_lo := toNat_mod_two_pow_mul p w hm
  have hL_lo := lowMask_toNat_mod p hm
  have hle_lo : (lowMask p).toNat % 2 ^ (m * p.fpBits) ≤ w.toNat % 2 ^ (m * p.fpBits) := by
    rw [hw_lo, hL_lo]
    exact Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (hpos_lane j)
  have hdiff_lo : w.toNat % 2 ^ (m * p.fpBits) - (lowMask p).toNat % 2 ^ (m * p.fpBits) =
      ∑ j : Fin m, ((extractTag p w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).toNat - 1) *
        2 ^ (j.val * p.fpBits) := by
    have hadd : (∑ j : Fin m, ((extractTag p w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).toNat - 1) *
        2 ^ (j.val * p.fpBits)) + (∑ j : Fin m, 2 ^ (j.val * p.fpBits)) =
        ∑ j : Fin m, (extractTag p w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).toNat *
          2 ^ (j.val * p.fpBits) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hpos_lane j
      calc ((extractTag p w ⟨j.val, _⟩).toNat - 1) * 2 ^ (j.val * p.fpBits) +
            2 ^ (j.val * p.fpBits)
          = ((extractTag p w ⟨j.val, _⟩).toNat - 1 + 1) * 2 ^ (j.val * p.fpBits) := by ring
        _ = (extractTag p w ⟨j.val, _⟩).toNat * 2 ^ (j.val * p.fpBits) := by
            rw [Nat.sub_add_cancel hj]
    rw [hw_lo, hL_lo]
    omega
  have hdvd_m : 2 ^ (m * p.fpBits) ∣ 2 ^ p.wordBits := by
    rw [← p.hpack]
    exact Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right p.fpBits hm)
  have hsub_mod_m : (w - lowMask p).toNat % 2 ^ (m * p.fpBits) =
      w.toNat % 2 ^ (m * p.fpBits) - (lowMask p).toNat % 2 ^ (m * p.fpBits) := by
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ hdvd_m]
    exact sub_mod_of_dvd_of_mod_le hdvd_m (lowMask p).isLt hle_lo
  constructor
  · intro j hj
    apply BitVec.eq_of_toNat_eq
    rw [toNat_sub_one_of_ne_zero p.fpBits_pos (hnz j hj)]
    have hsum := sum_lane_fn_div_mod (f := p.fpBits) m
      (c := fun l : Fin m => (extractTag p w ⟨l.val, Nat.lt_of_lt_of_le l.isLt hm⟩).toNat - 1)
      (fun l => lt_of_le_of_lt (Nat.sub_le _ _)
        (extractTag p w ⟨l.val, Nat.lt_of_lt_of_le l.isLt hm⟩).isLt)
      ⟨j.val, hj⟩
    have hlhs : (extractTag p (w - lowMask p) j).toNat =
        (w - lowMask p).toNat / 2 ^ (j.val * p.fpBits) % 2 ^ p.fpBits :=
      toNat_extractTag p (w - lowMask p) j
    rw [hlhs, ← div_mod_of_mod_two_pow_mul hj, hsub_mod_m, hdiff_lo]
    exact hsum
  · intro j₀ hj₀_eq hj₀_zero
    apply BitVec.eq_of_toNat_eq
    have hm_lt : m + 1 ≤ p.tagsPerWord := by omega
    have hdvd_m1 : 2 ^ ((m + 1) * p.fpBits) ∣ 2 ^ p.wordBits := by
      rw [← p.hpack]
      exact Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right p.fpBits hm_lt)
    have hM1_pow : 2 ^ ((m + 1) * p.fpBits) = 2 ^ (m * p.fpBits) * 2 ^ p.fpBits := by
      rw [Nat.add_mul, one_mul, Nat.pow_add]
    have hw_m1 : w.toNat % 2 ^ ((m + 1) * p.fpBits) = w.toNat % 2 ^ (m * p.fpBits) := by
      rw [toNat_mod_two_pow_mul p w hm_lt, Fin.sum_univ_castSucc, toNat_mod_two_pow_mul p w hm]
      have hlast_eq : (⟨m, hm_lt⟩ : Fin p.tagsPerWord) = j₀ := Fin.ext hj₀_eq.symm
      simp [Fin.val_last, hlast_eq, hj₀_zero]
    have hL_m1 : (lowMask p).toNat % 2 ^ ((m + 1) * p.fpBits) =
        (lowMask p).toNat % 2 ^ (m * p.fpBits) + 2 ^ (m * p.fpBits) := by
      rw [lowMask_toNat_mod p hm_lt, Fin.sum_univ_castSucc, lowMask_toNat_mod p hm]
      simp [Fin.val_last]
    have hw_lt_L_m1 : w.toNat % 2 ^ ((m + 1) * p.fpBits) <
        (lowMask p).toNat % 2 ^ ((m + 1) * p.fpBits) := by
      rw [hw_m1, hL_m1]
      have hlt_w := Nat.mod_lt w.toNat (Nat.two_pow_pos (m * p.fpBits))
      omega
    have hsub_mod_m1 : (w - lowMask p).toNat % 2 ^ ((m + 1) * p.fpBits) =
        (w.toNat % 2 ^ (m * p.fpBits) - (lowMask p).toNat % 2 ^ (m * p.fpBits)) +
        (2 ^ p.fpBits - 1) * 2 ^ (m * p.fpBits) := by
      rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ hdvd_m1,
        sub_mod_of_dvd_of_mod_lt hdvd_m1 (lowMask p).isLt hw_lt_L_m1, hw_m1, hL_m1]
      have h1 : 1 ≤ 2 ^ p.fpBits := Nat.one_le_two_pow
      have hM1_sub : 2 ^ ((m + 1) * p.fpBits) - 2 ^ (m * p.fpBits) =
          (2 ^ p.fpBits - 1) * 2 ^ (m * p.fpBits) := by
        rw [hM1_pow]
        have : (2 ^ p.fpBits - 1) * 2 ^ (m * p.fpBits) + 2 ^ (m * p.fpBits) =
            2 ^ (m * p.fpBits) * 2 ^ p.fpBits := by
          calc (2 ^ p.fpBits - 1) * 2 ^ (m * p.fpBits) + 2 ^ (m * p.fpBits)
              = (2 ^ p.fpBits - 1 + 1) * 2 ^ (m * p.fpBits) := by ring
            _ = 2 ^ p.fpBits * 2 ^ (m * p.fpBits) := by rw [Nat.sub_add_cancel h1]
            _ = 2 ^ (m * p.fpBits) * 2 ^ p.fpBits := Nat.mul_comm _ _
        omega
      omega
    rw [toNat_extractTag, hj₀_eq, BitVec.toNat_allOnes,
      ← div_mod_of_mod_two_pow_mul (Nat.lt_succ_self m), hsub_mod_m1]
    have hdiff_lt : w.toNat % 2 ^ (m * p.fpBits) - (lowMask p).toNat % 2 ^ (m * p.fpBits) <
        2 ^ (m * p.fpBits) :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hdiff_lt, Nat.zero_add,
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (by omega))]

/-- Helper: lane extraction distributes over `zeroMask`. -/
private theorem extractTag_zeroMask (p : LayoutParams) (w : BitVec p.wordBits)
    (slot : Fin p.tagsPerWord) :
    extractTag p (zeroMask p w) slot =
      extractTag p (w - lowMask p) slot &&& ~~~(extractTag p w slot) &&&
        BitVec.ofNat p.fpBits (2 ^ (p.fpBits - 1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hlt : slot.val * p.fpBits + b < p.wordBits := by
    have h1 : (slot.val + 1) * p.fpBits ≤ p.tagsPerWord * p.fpBits :=
      Nat.mul_le_mul_right p.fpBits slot.isLt
    rw [p.hpack, Nat.add_mul, one_mul] at h1
    omega
  rw [getLsbD_extractTag p (zeroMask p w) slot hb]
  simp only [zeroMask, BitVec.getLsbD_and, BitVec.getLsbD_not, hlt, hb, decide_true,
    Bool.true_and, getLsbD_extractTag p _ slot hb, getLsbD_highMask p hlt]
  have hmod : (slot.val * p.fpBits + b) % p.fpBits = b := by
    rw [Nat.mul_comm slot.val p.fpBits, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  rw [hmod]
  simp only [BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and, Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.mpr eq_comm

/-- Exact characterization of `zeroMask p w = 0`: the SWAR zero-lane mask vanishes if and only
if every packed fingerprint lane in `w` is non-zero (Section 4.3, `main.tex:286, 353`). -/
theorem zeroMask_eq_zero_iff (p : LayoutParams) (w : BitVec p.wordBits) :
    zeroMask p w = 0 ↔ ∀ j : Fin p.tagsPerWord, extractTag p w j ≠ 0 := by
  constructor
  · intro hzero
    by_contra hnot
    push Not at hnot
    have hex : ∃ n : ℕ, ∃ h : n < p.tagsPerWord, extractTag p w ⟨n, h⟩ = 0 := by
      obtain ⟨j, hj⟩ := hnot
      exact ⟨j.val, j.isLt, hj⟩
    classical
    let m := Nat.find hex
    obtain ⟨hm_lt, hm_zero⟩ := Nat.find_spec hex
    have hnz : ∀ j : Fin p.tagsPerWord, j.val < m → extractTag p w j ≠ 0 := by
      intro j hj h0
      exact Nat.find_min hex hj ⟨j.isLt, h0⟩
    have hsub := (extractTag_sub_lowMask_prefix p w (Nat.le_of_lt hm_lt) hnz).2
      ⟨m, hm_lt⟩ rfl hm_zero
    have hzm : extractTag p (zeroMask p w) ⟨m, hm_lt⟩ =
        BitVec.ofNat p.fpBits (2 ^ (p.fpBits - 1)) := by
      rw [extractTag_zeroMask, hsub, hm_zero]
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_not,
        bitVec_getLsbD_zero, hb, decide_true, Bool.not_false, Bool.true_and]
    have hex0 : extractTag p 0 ⟨m, hm_lt⟩ = 0 := extractTag_zero p ⟨m, hm_lt⟩
    rw [hzero, hex0] at hzm
    have hpow_pos : 0 < (BitVec.ofNat p.fpBits (2 ^ (p.fpBits - 1))).toNat := by
      have hf := p.fpBits_pos
      have hlt_pow : 2 ^ (p.fpBits - 1) < 2 ^ p.fpBits :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow]
      exact Nat.two_pow_pos _
    have hnat := congrArg BitVec.toNat hzm
    rw [bitVec_toNat_zero] at hnat
    omega
  · intro hnz
    have hsub := (extractTag_sub_lowMask_prefix p w (le_refl p.tagsPerWord)
      (fun j _ => hnz j)).1
    apply word_eq_of_extractTag_eq p
    intro j
    have hex0 : extractTag p 0 j = 0 := extractTag_zero p j
    rw [extractTag_zeroMask, hsub j j.isLt, hex0]
    exact lane_swar_eq_zero_of_ne_zero p.fpBits_pos (hnz j)

/-- Exact correctness of `hasZeroSegment` (Algorithm 2, `main.tex:419`): returns `true` iff at
least one lane in `w` is `0`. -/
theorem hasZeroSegment_eq_true_iff (p : LayoutParams) (w : BitVec p.wordBits) :
    hasZeroSegment p w = true ↔ ∃ j : Fin p.tagsPerWord, extractTag p w j = 0 := by
  simp only [hasZeroSegment, bne_iff_ne, ne_eq, zeroMask_eq_zero_iff]
  push Not
  rfl

/-- Exact SWAR tag-matching theorem (Algorithm 2, `main.tex:419`; Algorithm 3, `main.tex:464`):
`hasZeroSegment p (w ^^^ broadcastTag p tag) = true` iff `tag` appears in some lane of `w`. -/
theorem hasZeroSegment_xor_broadcast_iff (p : LayoutParams) (w : BitVec p.wordBits)
    (tag : BitVec p.fpBits) :
    hasZeroSegment p (w ^^^ broadcastTag p tag) = true ↔
      ∃ j : Fin p.tagsPerWord, extractTag p w j = tag := by
  rw [hasZeroSegment_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [extractTag_xor, extractTag_broadcastTag] at hj
    have := congrArg (· ^^^ tag) hj
    simpa [BitVec.xor_assoc] using this
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    simp [extractTag_xor, extractTag_broadcastTag]

/-! ### `FindFirstSet` / Trailing-Zeros Lane Extraction (Algorithms 1 & 3, `main.tex:356, 467`) -/

/-- Exact bit position of the least-significant set bit (`ctz`) of a bitvector `v`, returning
`none` if `v = 0`. Models hardware `__ffsll(mask) - 1`. -/
@[expose] def ctzOpt {W : ℕ} (v : BitVec W) : Option (Fin W) :=
  (List.finRange W).find? fun i : Fin W => v.getLsbD i.val

/-- Decode the slot index `FindFirstSet(mask) / fpBits` from a SWAR zero-lane mask
(Algorithms 1 & 3, `main.tex:356, 467`). -/
@[expose] def findFirstSetLane (p : LayoutParams) (mask : BitVec p.wordBits) :
    Option (Fin p.tagsPerWord) :=
  (ctzOpt mask).map fun i =>
    ⟨i.val / p.fpBits,
      Nat.div_lt_of_lt_mul (by
        have hi : i.val < p.tagsPerWord * p.fpBits := Nat.lt_of_lt_of_eq i.isLt p.hpack.symm
        rwa [Nat.mul_comm])⟩

/-- Exact characterization of `ctzOpt`: returns `some i` iff bit `i` is set and all lower bits
are `0`. -/
theorem ctzOpt_eq_some_iff {W : ℕ} (v : BitVec W) (i : Fin W) :
    ctzOpt v = some i ↔ v.getLsbD i.val = true ∧ ∀ j : Fin W, j < i → v.getLsbD j.val = false := by
  simp only [ctzOpt, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hi, l₁, l₂, hsplit, hlow⟩
    refine ⟨hi, fun j hj => ?_⟩
    have hj_mem : j ∈ l₁ := by
      have hlen_lt : l₁.length < W := by
        have htot := congrArg List.length hsplit
        simp only [List.length_finRange, List.length_append, List.length_cons] at htot
        omega
      have hlen_l1 : l₁.length = i.val := by
        have hget : (List.finRange W)[l₁.length]'(by simp [hlen_lt]) = i := by
          have hq : (List.finRange W)[l₁.length]? = some i := by
            rw [hsplit]
            simp
          rw [List.getElem?_eq_getElem (by simp [hlen_lt])] at hq
          exact Option.some.inj hq
        have hval := congrArg Fin.val hget
        simpa only [List.getElem_finRange, Fin.val_cast, Fin.val_mk] using hval
      have hlt_l1 : j.val < l₁.length := hlen_l1 ▸ hj
      have hget_j : (List.finRange W)[j.val]? = some j := by
        rw [List.getElem?_eq_getElem (by simp [j.isLt])]
        simp
      rw [hsplit, List.getElem?_append_left hlt_l1] at hget_j
      exact List.mem_of_getElem? hget_j
    cases hb : v.getLsbD j.val
    · rfl
    · have hfalse := hlow j hj_mem
      rw [hb] at hfalse
      cases hfalse
  · rintro ⟨hi, hlow⟩
    refine ⟨hi, (List.finRange W).take i.val, (List.finRange W).drop (i.val + 1), ?_, ?_⟩
    · have hget : (List.finRange W)[i.val] = i := by simp
      have h1 := List.take_append_drop i.val (List.finRange W)
      have h2 : (List.finRange W).drop i.val = i :: (List.finRange W).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [i.isLt]), hget]
      rw [← h2, h1]
    · intro j hj
      rw [List.mem_iff_getElem] at hj
      obtain ⟨k, hk, hjk⟩ := hj
      have hk_lt : k < i.val := by
        have hlen : ((List.finRange W).take i.val).length = i.val := by
          simp [Nat.le_of_lt i.isLt]
        omega
      have hj_eq : j.val = k := by
        have hval := congrArg Fin.val hjk
        simp only [List.getElem_take, List.getElem_finRange] at hval
        exact hval.symm
      have hj_lt : j < i := Fin.lt_def.mpr (by omega)
      rw [hlow j hj_lt]
      decide

/-- `ctzOpt v = none` iff `v = 0`. -/
theorem ctzOpt_eq_none_iff {W : ℕ} (v : BitVec W) : ctzOpt v = none ↔ v = 0 := by
  simp only [ctzOpt, List.find?_eq_none, List.mem_finRange, true_implies]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hni := h ⟨i, hi⟩
    cases hb : v.getLsbD i
    · simp
    · exact absurd hb hni
  · rintro rfl i
    simp

/-- Exact bit position of `ctzOpt (zeroMask p w)` when `j₀` is the smallest zero lane:
despite any borrow propagation into upper lanes `j > j₀`, the least-significant set bit of
`zeroMask p w` lies at **exact** bit index `j₀ * fpBits + (fpBits - 1)`. -/
theorem ctzOpt_zeroMask_eq_some (p : LayoutParams) (w : BitVec p.wordBits)
    (j₀ : Fin p.tagsPerWord) (hz : extractTag p w j₀ = 0)
    (hmin : ∀ j : Fin p.tagsPerWord, j < j₀ → extractTag p w j ≠ 0) :
    ∃ hlt : j₀.val * p.fpBits + (p.fpBits - 1) < p.wordBits,
      ctzOpt (zeroMask p w) = some ⟨j₀.val * p.fpBits + (p.fpBits - 1), hlt⟩ := by
  have hlt : j₀.val * p.fpBits + (p.fpBits - 1) < p.wordBits := by
    have h1 : (j₀.val + 1) * p.fpBits ≤ p.tagsPerWord * p.fpBits :=
      Nat.mul_le_mul_right p.fpBits j₀.isLt
    rw [p.hpack, Nat.add_mul, one_mul] at h1
    have hf := p.fpBits_pos
    omega
  refine ⟨hlt, ?_⟩
  rw [ctzOpt_eq_some_iff]
  have hpref := extractTag_sub_lowMask_prefix p w (Nat.le_of_lt j₀.isLt)
    (fun j hj => hmin j hj)
  have hf := p.fpBits_pos
  constructor
  · have hr : p.fpBits - 1 < p.fpBits := by omega
    rw [← getLsbD_extractTag p (zeroMask p w) j₀ hr, extractTag_zeroMask, hpref.2 j₀ rfl hz, hz]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_not,
      bitVec_getLsbD_zero, BitVec.getLsbD_ofNat, hr, decide_true,
      Bool.not_false, Bool.true_and, Nat.testBit_two_pow]
  · intro b hb
    have hb_lt_pack : b.val < p.tagsPerWord * p.fpBits := Nat.lt_of_lt_of_eq b.isLt p.hpack.symm
    have hq : b.val / p.fpBits < p.tagsPerWord :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : b.val % p.fpBits < p.fpBits := Nat.mod_lt b.val hf
    have hdecomp : (b.val / p.fpBits) * p.fpBits + b.val % p.fpBits = b.val := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod b.val p.fpBits
    by_cases hq_lt : b.val / p.fpBits < j₀.val
    · have hlane_zero : extractTag p (zeroMask p w) ⟨b.val / p.fpBits, hq⟩ = 0 := by
        rw [extractTag_zeroMask, hpref.1 ⟨b.val / p.fpBits, hq⟩ hq_lt]
        exact lane_swar_eq_zero_of_ne_zero hf (hmin ⟨b.val / p.fpBits, hq⟩ hq_lt)
      have hbit := congrArg (fun v => v.getLsbD (b.val % p.fpBits)) hlane_zero
      rw [getLsbD_extractTag p (zeroMask p w) ⟨b.val / p.fpBits, hq⟩ hr, hdecomp] at hbit
      simpa using hbit
    · have hq_le : b.val / p.fpBits ≤ j₀.val := by
        have hlt_b : b.val < j₀.val * p.fpBits + p.fpBits := by
          have : b.val < j₀.val * p.fpBits + (p.fpBits - 1) := hb
          omega
        have hmul : j₀.val * p.fpBits + p.fpBits = (j₀.val + 1) * p.fpBits := by ring
        rw [hmul] at hlt_b
        have hdiv_lt : b.val / p.fpBits < j₀.val + 1 :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        omega
      have hq_eq : b.val / p.fpBits = j₀.val := by omega
      have hrem_ne : b.val % p.fpBits ≠ p.fpBits - 1 := by
        have : b.val < j₀.val * p.fpBits + (p.fpBits - 1) := hb
        rw [← hdecomp, hq_eq] at this
        omega
      simp only [zeroMask, BitVec.getLsbD_and, getLsbD_highMask p b.isLt, hrem_ne, decide_false,
        Bool.and_false]

/-- Exact specification of `findFirstSetLane p (zeroMask p w)` (Algorithm 1, `main.tex:353-356`):
returns `some j` iff `j` is the smallest empty (`0`) lane in `w`. -/
theorem findFirstSetLane_zeroMask_eq_some_iff (p : LayoutParams) (w : BitVec p.wordBits)
    (j : Fin p.tagsPerWord) :
    findFirstSetLane p (zeroMask p w) = some j ↔
      extractTag p w j = 0 ∧ ∀ j' : Fin p.tagsPerWord, j' < j → extractTag p w j' ≠ 0 := by
  constructor
  · intro hsome
    have hnz_mask : zeroMask p w ≠ 0 := by
      intro h0
      have hnone : ctzOpt (zeroMask p w) = none := (ctzOpt_eq_none_iff _).mpr h0
      simp [findFirstSetLane, hnone] at hsome
    have hex : ∃ n : ℕ, ∃ h : n < p.tagsPerWord, extractTag p w ⟨n, h⟩ = 0 := by
      have hhas_true : hasZeroSegment p w = true := by
        simp only [hasZeroSegment, bne_iff_ne]
        exact hnz_mask
      have hhas := (hasZeroSegment_eq_true_iff p w).mp hhas_true
      obtain ⟨l, hl⟩ := hhas
      exact ⟨l.val, l.isLt, hl⟩
    classical
    let m := Nat.find hex
    obtain ⟨hm_lt, hm_zero⟩ := Nat.find_spec hex
    have hmin : ∀ l : Fin p.tagsPerWord, l < ⟨m, hm_lt⟩ → extractTag p w l ≠ 0 := by
      intro l hl h0
      exact Nat.find_min hex hl ⟨l.isLt, h0⟩
    obtain ⟨hlt, hctz⟩ := ctzOpt_zeroMask_eq_some p w ⟨m, hm_lt⟩ hm_zero hmin
    simp only [findFirstSetLane, hctz, Option.map_some, Option.some.injEq] at hsome
    have hdiv : (m * p.fpBits + (p.fpBits - 1)) / p.fpBits = m := by
      have hf := p.fpBits_pos
      rw [Nat.mul_comm m p.fpBits, Nat.mul_add_div hf, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hjm : (⟨m, hm_lt⟩ : Fin p.tagsPerWord) = j := by
      rw [← hsome]
      exact Fin.ext hdiv.symm
    subst hjm
    exact ⟨hm_zero, hmin⟩
  · rintro ⟨hz, hmin⟩
    obtain ⟨hlt, hctz⟩ := ctzOpt_zeroMask_eq_some p w j hz hmin
    simp only [findFirstSetLane, hctz, Option.map_some, Option.some.injEq]
    apply Fin.ext
    change (j.val * p.fpBits + (p.fpBits - 1)) / p.fpBits = j.val
    have hf := p.fpBits_pos
    rw [Nat.mul_comm j.val p.fpBits, Nat.mul_add_div hf, Nat.div_eq_of_lt (by omega), Nat.add_zero]

/-- `findFirstSetLane p (zeroMask p w) = none` iff every lane in `w` is non-zero. -/
theorem findFirstSetLane_zeroMask_eq_none_iff (p : LayoutParams) (w : BitVec p.wordBits) :
    findFirstSetLane p (zeroMask p w) = none ↔
      ∀ j : Fin p.tagsPerWord, extractTag p w j ≠ 0 := by
  simp only [findFirstSetLane, Option.map_eq_none_iff, ctzOpt_eq_none_iff, zeroMask_eq_zero_iff]

/-- Exact specification of SWAR tag search in Algorithm 3 (`TryRemove`, `main.tex:464-467`):
`findFirstSetLane p (zeroMask p (w ^^^ broadcastTag p tag)) = some j` iff `j` is the smallest
lane holding `tag`. -/
theorem findFirstSetLane_xor_broadcast_eq_some_iff (p : LayoutParams) (w : BitVec p.wordBits)
    (tag : BitVec p.fpBits) (j : Fin p.tagsPerWord) :
    findFirstSetLane p (zeroMask p (w ^^^ broadcastTag p tag)) = some j ↔
      extractTag p w j = tag ∧ ∀ j' : Fin p.tagsPerWord, j' < j → extractTag p w j' ≠ tag := by
  rw [findFirstSetLane_zeroMask_eq_some_iff]
  have hiff : ∀ l : Fin p.tagsPerWord,
      extractTag p (w ^^^ broadcastTag p tag) l = 0 ↔ extractTag p w l = tag := by
    intro l
    rw [extractTag_xor, extractTag_broadcastTag]
    constructor
    · intro h
      have := congrArg (· ^^^ tag) h
      simpa [BitVec.xor_assoc] using this
    · rintro rfl
      simp
  simp only [ne_eq, hiff]

/-- Borrow-propagation artifact in Mycroft's `zeroMask` on `fig2Layout` (`W = 64, f = 8`):
for `w = 0x0100#64` (lane 0 is `0x00`, lane 1 is `0x01 ≠ 0`), `zeroMask` sets the MSB of lane 1
(bit 15) due to borrow from lane 0, yet `findFirstSetLane` still recovers lane 0 exactly. This
explains why Algorithms 1 and 3 use `FindFirstSet` + reload-recompute rather than iterating over
all set bits of `zeroMask`. -/
theorem zeroMask_borrow_artifact_example :
    let w : BitVec LayoutParams.fig2Layout.wordBits := BitVec.ofNat _ 0x0100
    extractTag LayoutParams.fig2Layout w ⟨0, by decide⟩ = BitVec.ofNat _ 0x00 ∧
    extractTag LayoutParams.fig2Layout w ⟨1, by decide⟩ = BitVec.ofNat _ 0x01 ∧
    (zeroMask LayoutParams.fig2Layout w).getLsbD 15 = true ∧
    findFirstSetLane LayoutParams.fig2Layout (zeroMask LayoutParams.fig2Layout w) =
      some ⟨0, by decide⟩ := by
  dsimp only
  set w : BitVec LayoutParams.fig2Layout.wordBits := BitVec.ofNat _ 0x0100
  have h0 : extractTag LayoutParams.fig2Layout w ⟨0, by decide⟩ = BitVec.ofNat _ 0x00 := by decide
  have h1 : extractTag LayoutParams.fig2Layout w ⟨1, by decide⟩ = BitVec.ofNat _ 0x01 := by decide
  refine ⟨h0, h1, ?_, ?_⟩
  · have hlow : lowMask LayoutParams.fig2Layout = BitVec.ofNat _ 0x0101010101010101 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_lowMask]
      decide
    have hhigh : highMask LayoutParams.fig2Layout = BitVec.ofNat _ 0x8080808080808080 := by
      apply word_eq_of_extractTag_eq LayoutParams.fig2Layout
      intro slot
      rw [extractTag_highMask]
      fin_cases slot <;> decide
    simp only [zeroMask, hlow, hhigh, w]
    decide
  · rw [findFirstSetLane_zeroMask_eq_some_iff]
    exact ⟨h0, fun j hj => absurd hj (Nat.not_lt_zero j.val)⟩

/-! ## Wrap-Around Scanning and Aligned Vectorized Loads (Algorithms 1, 2, 3) -/

/-- Pseudo-random starting word index `(tag % bucketSize) / tagsPerWord` inside a bucket
(Algorithms 1, 2, 3, `main.tex:348, 409, 458`). -/
@[expose] def startWordIdx (p : LayoutParams) (tag : BitVec p.fpBits) : Fin p.wordsPerBucket :=
  ⟨(tag.toNat % p.bucketSize) / p.tagsPerWord, Nat.div_lt_of_lt_mul (by
    calc tag.toNat % p.bucketSize < p.bucketSize := Nat.mod_lt _ p.bucketSize_pos
      _ = p.tagsPerWord * p.wordsPerBucket := by rw [LayoutParams.bucketSize_eq_mul, Nat.mul_comm])⟩

/-- Wrap-around word index `(start + i) % wordsPerBucket` (Algorithms 1 & 3,
`main.tex:351, 462`). -/
@[expose] def wrapWordIdx (p : LayoutParams) (start : Fin p.wordsPerBucket)
    (i : Fin p.wordsPerBucket) : Fin p.wordsPerBucket :=
  ⟨(start.val + i.val) % p.wordsPerBucket, Nat.mod_lt _ p.wordsPerBucket_pos⟩

/-- Inverse of `wrapWordIdx`. -/
@[expose] def unwrapWordIdx (p : LayoutParams) (start : Fin p.wordsPerBucket)
    (idx : Fin p.wordsPerBucket) : Fin p.wordsPerBucket :=
  ⟨(idx.val + p.wordsPerBucket - start.val) % p.wordsPerBucket,
    Nat.mod_lt _ p.wordsPerBucket_pos⟩

/-- `unwrapWordIdx` is left inverse to `wrapWordIdx`. -/
theorem unwrapWordIdx_wrapWordIdx (p : LayoutParams) (start i : Fin p.wordsPerBucket) :
    unwrapWordIdx p start (wrapWordIdx p start i) = i := by
  apply Fin.ext
  simp only [unwrapWordIdx, wrapWordIdx]
  have hi := i.isLt
  have hs := start.isLt
  by_cases hsum : start.val + i.val < p.wordsPerBucket
  · rw [Nat.mod_eq_of_lt hsum]
    have h1 : start.val + i.val + p.wordsPerBucket - start.val = i.val + p.wordsPerBucket := by
      omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hge : p.wordsPerBucket ≤ start.val + i.val := by omega
    have hlt2 : start.val + i.val - p.wordsPerBucket < p.wordsPerBucket := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    have h1 : start.val + i.val - p.wordsPerBucket + p.wordsPerBucket - start.val = i.val := by
      omega
    rw [h1, Nat.mod_eq_of_lt hi]

/-- `wrapWordIdx` is left inverse to `unwrapWordIdx`. -/
theorem wrapWordIdx_unwrapWordIdx (p : LayoutParams) (start idx : Fin p.wordsPerBucket) :
    wrapWordIdx p start (unwrapWordIdx p start idx) = idx := by
  apply Fin.ext
  simp only [unwrapWordIdx, wrapWordIdx]
  have hidx := idx.isLt
  have hs := start.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : start.val + (idx.val + p.wordsPerBucket - start.val) =
      idx.val + p.wordsPerBucket := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]

/-- Wrap-around indexing `i ↦ (start + i) % wordsPerBucket` is a bijection on
`Fin p.wordsPerBucket`, ensuring every word in the bucket is visited exactly once. -/
@[expose] def wrapScanEquiv (p : LayoutParams) (start : Fin p.wordsPerBucket) :
    Fin p.wordsPerBucket ≃ Fin p.wordsPerBucket where
  toFun := wrapWordIdx p start
  invFun := unwrapWordIdx p start
  left_inv := unwrapWordIdx_wrapWordIdx p start
  right_inv := wrapWordIdx_unwrapWordIdx p start

/-- Application of `wrapScanEquiv`. -/
@[simp]
theorem wrapScanEquiv_apply (p : LayoutParams) (start i : Fin p.wordsPerBucket) :
    wrapScanEquiv p start i = wrapWordIdx p start i := rfl

/-- Inverse application of `wrapScanEquiv`. -/
@[simp]
theorem wrapScanEquiv_symm_apply (p : LayoutParams) (start idx : Fin p.wordsPerBucket) :
    (wrapScanEquiv p start).symm idx = unwrapWordIdx p start idx := rfl

/-- Align `start` down to a multiple of `loadWidth` (Algorithm 2 `AlignDown`, `main.tex:410`). -/
@[expose] def alignDown (start loadWidth : ℕ) : ℕ :=
  (start / loadWidth) * loadWidth

/-- Vectorized aligned chunk start `(alignDown start loadWidth + q * loadWidth) % wordsPerBucket`
for chunk index `q` (Algorithm 2 `Find`, `main.tex:410-425`). -/
@[expose] def alignedChunkStart (p : LayoutParams) (start : Fin p.wordsPerBucket)
    (loadWidth : ℕ) (q : ℕ) : ℕ :=
  (alignDown start.val loadWidth + q * loadWidth) % p.wordsPerBucket

/-- Helper: modular reduction `(a * b) % (b * c) = (a % c) * b`. -/
private theorem mul_mod_mul_eq (a b c : ℕ) : (a * b) % (b * c) = (a % c) * b := by
  rw [Nat.mul_comm b c, Nat.mul_mod_mul_right]

/-- Aligned vectorized loads stay strictly within `[0, wordsPerBucket)` without cross-boundary
wrap-around whenever `loadWidth ∣ p.wordsPerBucket` (Algorithm 2, `main.tex:408-425`). -/
theorem alignedChunkStart_add_lt (p : LayoutParams) (start : Fin p.wordsPerBucket)
    {loadWidth : ℕ} (hdvd : loadWidth ∣ p.wordsPerBucket)
    (q : ℕ) {off : ℕ} (hoff : off < loadWidth) :
    alignedChunkStart p start loadWidth q + off < p.wordsPerBucket := by
  obtain ⟨numChunks, hchunks⟩ := hdvd
  have hnc_pos : 0 < numChunks := by
    have := p.wordsPerBucket_pos
    by_contra h0
    have : numChunks = 0 := by omega
    rw [this, Nat.mul_zero] at hchunks
    omega
  have hmod_eq : alignedChunkStart p start loadWidth q =
      ((start.val / loadWidth + q) % numChunks) * loadWidth := by
    simp only [alignedChunkStart, alignDown]
    rw [← Nat.add_mul]
    calc (start.val / loadWidth + q) * loadWidth % p.wordsPerBucket
        = (start.val / loadWidth + q) * loadWidth % (loadWidth * numChunks) :=
          congrArg ((start.val / loadWidth + q) * loadWidth % ·) hchunks
      _ = ((start.val / loadWidth + q) % numChunks) * loadWidth :=
          mul_mod_mul_eq _ _ _
  rw [hmod_eq]
  have hq_lt : (start.val / loadWidth + q) % numChunks < numChunks := Nat.mod_lt _ hnc_pos
  have hle : ((start.val / loadWidth + q) % numChunks + 1) * loadWidth ≤ numChunks * loadWidth :=
    Nat.mul_le_mul_right loadWidth hq_lt
  rw [Nat.add_mul, one_mul, Nat.mul_comm numChunks loadWidth, ← hchunks] at hle
  omega

/-- Exact partition theorem for aligned vectorized bucket scanning (Algorithm 2,
`main.tex:408-425`): when `0 < loadWidth` and `loadWidth ∣ p.wordsPerBucket`, the map
`(q, off) ↦ alignedChunkStart p start loadWidth q + off` is a bijection from
`Fin (p.wordsPerBucket / loadWidth) × Fin loadWidth` onto `Fin p.wordsPerBucket`. Every word in
the bucket is loaded in a single aligned vector transaction and inspected exactly once. -/
theorem alignedVectorScan_bijective (p : LayoutParams) (start : Fin p.wordsPerBucket)
    {loadWidth : ℕ} (hlw : 0 < loadWidth) (hdvd : loadWidth ∣ p.wordsPerBucket) :
    Function.Bijective fun (pair : Fin (p.wordsPerBucket / loadWidth) × Fin loadWidth) =>
      (⟨alignedChunkStart p start loadWidth pair.1.val + pair.2.val,
        alignedChunkStart_add_lt p start hdvd pair.1.val pair.2.isLt⟩ :
        Fin p.wordsPerBucket) := by
  obtain ⟨numChunks, hchunks⟩ := hdvd
  have hnc_pos : 0 < numChunks := by
    have := p.wordsPerBucket_pos
    by_contra h0
    have : numChunks = 0 := by omega
    rw [this, Nat.mul_zero] at hchunks
    omega
  have hdiv_eq : p.wordsPerBucket / loadWidth = numChunks := by
    rw [hchunks, Nat.mul_div_cancel_left _ hlw]
  have hchunk_formula : ∀ q : ℕ, alignedChunkStart p start loadWidth q =
      ((start.val / loadWidth + q) % numChunks) * loadWidth := by
    intro q
    simp only [alignedChunkStart, alignDown]
    rw [← Nat.add_mul]
    calc (start.val / loadWidth + q) * loadWidth % p.wordsPerBucket
        = (start.val / loadWidth + q) * loadWidth % (loadWidth * numChunks) :=
          congrArg ((start.val / loadWidth + q) * loadWidth % ·) hchunks
      _ = ((start.val / loadWidth + q) % numChunks) * loadWidth :=
          mul_mod_mul_eq _ _ _
  have hs_lt : start.val / loadWidth < numChunks :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq start.isLt hchunks)
  constructor
  · rintro ⟨q₁, off₁⟩ ⟨q₂, off₂⟩ heq
    have hval := congrArg Fin.val heq
    simp only [hchunk_formula] at hval
    have hoff_eq : off₁.val = off₂.val := by
      have h1 := congrArg (· % loadWidth) hval
      rw [Nat.mul_comm _ loadWidth, Nat.mul_comm _ loadWidth,
        Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt off₁.isLt, Nat.mod_eq_of_lt off₂.isLt] at h1
      exact h1
    have hqmod_eq : (start.val / loadWidth + q₁.val) % numChunks =
        (start.val / loadWidth + q₂.val) % numChunks := by
      have h1 := congrArg (· / loadWidth) hval
      rw [Nat.mul_comm _ loadWidth, Nat.mul_comm _ loadWidth,
        Nat.mul_add_div hlw, Nat.mul_add_div hlw,
        Nat.div_eq_of_lt off₁.isLt, Nat.div_eq_of_lt off₂.isLt,
        Nat.add_zero, Nat.add_zero] at h1
      exact h1
    have hq1_lt : q₁.val < numChunks := Nat.lt_of_lt_of_eq q₁.isLt hdiv_eq
    have hq2_lt : q₂.val < numChunks := Nat.lt_of_lt_of_eq q₂.isLt hdiv_eq
    have hq_eq : q₁.val = q₂.val := by
      have hsub : ∀ x < numChunks,
          (((start.val / loadWidth + x) % numChunks) + numChunks - start.val / loadWidth) %
            numChunks = x := by
        intro x hx
        by_cases hsum : start.val / loadWidth + x < numChunks
        · rw [Nat.mod_eq_of_lt hsum]
          have h1 : start.val / loadWidth + x + numChunks - start.val / loadWidth =
              x + numChunks := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · have hge : numChunks ≤ start.val / loadWidth + x := by omega
          have hlt2 : start.val / loadWidth + x - numChunks < numChunks := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
          have h1 : start.val / loadWidth + x - numChunks + numChunks - start.val / loadWidth =
              x := by omega
          rw [h1, Nat.mod_eq_of_lt hx]
      rw [← hsub q₁.val hq1_lt, ← hsub q₂.val hq2_lt, hqmod_eq]
    exact Prod.ext (Fin.ext hq_eq) (Fin.ext hoff_eq)
  · intro wIdx
    have hw_div_lt : wIdx.val / loadWidth < numChunks :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq wIdx.isLt hchunks)
    let qVal := (wIdx.val / loadWidth + numChunks - start.val / loadWidth) % numChunks
    have hq_lt : qVal < p.wordsPerBucket / loadWidth := by
      rw [hdiv_eq]
      exact Nat.mod_lt _ hnc_pos
    let offVal := wIdx.val % loadWidth
    have hoff_lt : offVal < loadWidth := Nat.mod_lt _ hlw
    refine ⟨(⟨qVal, hq_lt⟩, ⟨offVal, hoff_lt⟩), ?_⟩
    apply Fin.ext
    simp only [hchunk_formula, qVal, offVal]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hle_sum : start.val / loadWidth ≤ wIdx.val / loadWidth + numChunks :=
      Nat.le_trans (Nat.le_of_lt hs_lt) (Nat.le_add_left numChunks (wIdx.val / loadWidth))
    have hcancel : start.val / loadWidth +
        (wIdx.val / loadWidth + numChunks - start.val / loadWidth) =
        wIdx.val / loadWidth + numChunks := by
      rw [Nat.add_comm, Nat.sub_add_cancel hle_sum]
    rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt hw_div_lt, Nat.mul_comm]
    exact Nat.div_add_mod wIdx.val loadWidth

/-- Concrete Algorithm 2 `Find(bucket, tag)` using aligned vectorized loads and SWAR
`hasZeroSegment (w ^^^ broadcastTag p tag)` (`main.tex:404-427`). -/
@[expose] def findInBucket (p : LayoutParams) (loadWidth : ℕ) (_hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) (bucket : PackedBucket p)
    (tag : BitVec p.fpBits) : Bool :=
  let pattern := broadcastTag p tag
  let start := startWordIdx p tag
  (List.finRange (p.wordsPerBucket / loadWidth)).any fun q =>
    (List.finRange loadWidth).any fun off =>
      let wIdx : Fin p.wordsPerBucket :=
        ⟨alignedChunkStart p start loadWidth q.val + off.val,
          alignedChunkStart_add_lt p start hdvd q.val off.isLt⟩
      hasZeroSegment p (bucket wIdx ^^^ pattern)

/-- Exact correctness of Algorithm 2 `Find(bucket, tag)` (`main.tex:404-427`): under any aligned
vector load width `loadWidth ∣ p.wordsPerBucket` (e.g. `1`, `2`, or `4` for 64-, 128-, or 256-bit
GPU loads), `findInBucket` returns `true` iff `tag` occupies at least one slot of `bucket`. -/
theorem findInBucket_eq_true_iff (p : LayoutParams) (loadWidth : ℕ) (hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) (bucket : PackedBucket p)
    (tag : BitVec p.fpBits) :
    findInBucket p loadWidth hlw hdvd bucket tag = true ↔
      ∃ s : Fin p.bucketSize, readSlot p bucket s = tag := by
  simp only [findInBucket, List.any_eq_true, List.mem_finRange, true_and]
  have hbij := alignedVectorScan_bijective p (startWordIdx p tag) hlw hdvd
  constructor
  · rintro ⟨q, off, hhas⟩
    rw [hasZeroSegment_xor_broadcast_iff] at hhas
    obtain ⟨lane, hlane⟩ := hhas
    let wIdx : Fin p.wordsPerBucket :=
      ⟨alignedChunkStart p (startWordIdx p tag) loadWidth q.val + off.val,
        alignedChunkStart_add_lt p (startWordIdx p tag) hdvd q.val off.isLt⟩
    refine ⟨mkSlotIdx p wIdx lane, ?_⟩
    rw [readSlot_mkSlotIdx]
    exact hlane
  · rintro ⟨s, hs⟩
    obtain ⟨⟨q, off⟩, hpair⟩ := hbij.2 (slotWordIdx p s)
    dsimp only at hpair
    refine ⟨q, off, ?_⟩
    rw [hasZeroSegment_xor_broadcast_iff]
    refine ⟨slotLaneIdx p s, ?_⟩
    rw [hpair, extractTag_slotWordIdx_slotLaneIdx]
    exact hs

end Papers.arxiv_2603_15486
