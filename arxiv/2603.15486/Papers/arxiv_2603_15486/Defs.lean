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

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cuckoo-GPU Core Data Layout and Bucket Placement Policies

Core data structures and algebraic properties for *Cuckoo-GPU* (`arXiv:2603.15486`,
Tim Dortmann, Markus Vieth, Bertil Schmidt), covering:

- Section 4.2 (`main.tex:253-269`, Fig. `fig:memory-layout`): hierarchical GPU memory layout
  packing `f`-bit fingerprints into `W`-bit words (64-bit words in Cuckoo-GPU) grouped into
  fixed-size buckets, with bitwise extraction, replacement, broadcast, and slot flattening.
- Section 2.1 (`main.tex:169-179`, Eqs. 1–3): partial-key XOR bucket placement policy,
  involution, and exact characterization of the power-of-two bucket-count requirement
  (Section 4.6.2, `main.tex:504`).
- Section 4.6.2 (`main.tex:501-522`): flexible offset-plus-choice-bit bucket placement policy
  supporting arbitrary bucket counts `m > 0`, round-trip involution, power-of-two
  over-provisioning analysis, and collision characterization.
- Section 4.3 step 1 (`main.tex:277-280`): 64-bit hash splitting into upper/lower 32-bit halves.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_15486

/-! ## Section 4.2: Hierarchical Packed GPU Memory Layout -/

/-- Configuration parameters for the hierarchical packed Cuckoo-GPU bucket layout
(Section 4.2, `main.tex:253-269`). Each bucket consists of `wordsPerBucket` words of width
`wordBits` (64 bits in CUDA), with `tagsPerWord` fingerprints of width `fpBits` tightly
packed into every word (`tagsPerWord * fpBits = wordBits`). -/
@[ext]
structure LayoutParams where
  /-- Bit width of each machine word (`64` in Cuckoo-GPU). -/
  wordBits : ℕ
  /-- Bit width `f` of each stored fingerprint tag (e.g. `8`, `16`, or `32`). -/
  fpBits : ℕ
  /-- Number of fingerprint lanes packed per machine word (`tagsPerWord`). -/
  tagsPerWord : ℕ
  /-- Number of machine words per bucket (`wordsPerBucket`). -/
  wordsPerBucket : ℕ
  /-- Fingerprint width is positive. -/
  fpBits_pos : 0 < fpBits
  /-- At least one fingerprint fits in a word. -/
  tagsPerWord_pos : 0 < tagsPerWord
  /-- Each bucket contains at least one word. -/
  wordsPerBucket_pos : 0 < wordsPerBucket
  /-- Tight packing identity `tagsPerWord * fpBits = wordBits`. -/
  hpack : tagsPerWord * fpBits = wordBits

namespace LayoutParams

/-- Total fingerprint capacity `b = wordsPerBucket * tagsPerWord` of a single bucket. -/
@[expose] def bucketSize (p : LayoutParams) : ℕ :=
  p.wordsPerBucket * p.tagsPerWord

/-- Bucket capacity equals the product `wordsPerBucket * tagsPerWord`. -/
theorem bucketSize_eq_mul (p : LayoutParams) :
    p.bucketSize = p.wordsPerBucket * p.tagsPerWord := rfl

/-- A bucket always has positive slot capacity. -/
theorem bucketSize_pos (p : LayoutParams) : 0 < p.bucketSize :=
  Nat.mul_pos p.wordsPerBucket_pos p.tagsPerWord_pos

/-- Machine word bit width is positive. -/
theorem wordBits_pos (p : LayoutParams) : 0 < p.wordBits := by
  rw [← p.hpack]
  exact Nat.mul_pos p.tagsPerWord_pos p.fpBits_pos

/-- Fingerprint bit width does not exceed the word width. -/
theorem fpBits_le_wordBits (p : LayoutParams) : p.fpBits ≤ p.wordBits := by
  rw [← p.hpack]
  exact Nat.le_mul_of_pos_left p.fpBits p.tagsPerWord_pos

/-- Figure 2 (`fig:memory-layout`, `main.tex:262-269`) layout: 4 words of 64 bits per bucket,
each packing 8 fingerprints of 8 bits (`bucketSize = 32`). -/
@[expose] def fig2Layout : LayoutParams where
  wordBits := 64
  fpBits := 8
  tagsPerWord := 8
  wordsPerBucket := 4
  fpBits_pos := by omega
  tagsPerWord_pos := by omega
  wordsPerBucket_pos := by omega
  hpack := by norm_num

/-- Section 5 evaluation layout (`main.tex:578, 660`): 4 words of 64 bits per bucket,
each packing 4 fingerprints of 16 bits (`bucketSize = 16`). -/
@[expose] def evalLayout : LayoutParams where
  wordBits := 64
  fpBits := 16
  tagsPerWord := 4
  wordsPerBucket := 4
  fpBits_pos := by omega
  tagsPerWord_pos := by omega
  wordsPerBucket_pos := by omega
  hpack := by norm_num

/-- Fingerprint bit width of `evalLayout` is `16`. -/
theorem evalLayout_fpBits : evalLayout.fpBits = 16 := rfl

end LayoutParams

/-! ### Bit-Packed Word Operations (`ExtractTag`, `ReplaceTag`, `BroadcastTag`) -/

/-- Bitmask selecting bit range `[slot * fpBits, (slot + 1) * fpBits)` inside a packed word. -/
@[expose] def laneMask (p : LayoutParams) (slot : Fin p.tagsPerWord) : BitVec p.wordBits :=
  ((BitVec.allOnes p.fpBits).setWidth p.wordBits) <<< (slot.val * p.fpBits)

/-- Bitwise characterization of `laneMask`: bit `i` is set iff `i` falls in lane `slot`. -/
theorem getLsbD_laneMask (p : LayoutParams) (slot : Fin p.tagsPerWord) {i : ℕ}
    (hi : i < p.wordBits) :
    (laneMask p slot).getLsbD i =
      decide (slot.val * p.fpBits ≤ i ∧ i < (slot.val + 1) * p.fpBits) := by
  simp only [laneMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases hle : slot.val * p.fpBits ≤ i
  · have hlt_sub : i - slot.val * p.fpBits < p.wordBits := by omega
    have hge : ¬(i < slot.val * p.fpBits) := by omega
    simp only [hi, hge, hlt_sub, decide_true, decide_false, Bool.not_false, Bool.true_and,
      Bool.and_true]
    have hiff : i - slot.val * p.fpBits < p.fpBits ↔
        slot.val * p.fpBits ≤ i ∧ i < (slot.val + 1) * p.fpBits := by
      rw [Nat.add_mul, one_mul]
      omega
    exact decide_eq_decide.mpr hiff
  · have hlt : i < slot.val * p.fpBits := by omega
    have hneg : ¬(slot.val * p.fpBits ≤ i ∧ i < (slot.val + 1) * p.fpBits) := fun h => hle h.1
    simp only [hi, hlt, hneg, decide_true, decide_false, Bool.not_true, Bool.and_false,
      Bool.false_and]

/-- Extract the `slot`-th `fpBits`-wide fingerprint from packed word `w` via bitwise right-shift
and truncation (Section 4.2, `main.tex:259`; Algorithm 1, `main.tex:329`). -/
@[expose] def extractTag (p : LayoutParams) (w : BitVec p.wordBits)
    (slot : Fin p.tagsPerWord) : BitVec p.fpBits :=
  (w >>> (slot.val * p.fpBits)).setWidth p.fpBits

/-- Bit `j` (`j < fpBits`) of `extractTag p w slot` is bit `slot * fpBits + j` of `w`. -/
theorem getLsbD_extractTag (p : LayoutParams) (w : BitVec p.wordBits)
    (slot : Fin p.tagsPerWord) {j : ℕ} (hj : j < p.fpBits) :
    (extractTag p w slot).getLsbD j = w.getLsbD (slot.val * p.fpBits + j) := by
  simp only [extractTag, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true,
    Bool.true_and]

/-- Integer value of `extractTag p w slot` via base-`2^fpBits` division and remainder. -/
theorem toNat_extractTag (p : LayoutParams) (w : BitVec p.wordBits)
    (slot : Fin p.tagsPerWord) :
    (extractTag p w slot).toNat = w.toNat / 2 ^ (slot.val * p.fpBits) % 2 ^ p.fpBits := by
  simp only [extractTag, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

/-- Extracting any lane from the zero word returns `0` (`EMPTY`). -/
@[simp]
theorem extractTag_zero (p : LayoutParams) (slot : Fin p.tagsPerWord) :
    extractTag p (0#p.wordBits) slot = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_extractTag p (0#p.wordBits) slot hj]
  simp

/-- `extractTag` distributes over bitwise XOR (used by Algorithms 2 and 3, `main.tex:419, 464`). -/
@[simp]
theorem extractTag_xor (p : LayoutParams) (w₁ w₂ : BitVec p.wordBits)
    (slot : Fin p.tagsPerWord) :
    extractTag p (w₁ ^^^ w₂) slot = extractTag p w₁ slot ^^^ extractTag p w₂ slot := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_xor, getLsbD_extractTag p _ slot hj]

/-- Replace the `slot`-th `fpBits`-wide fingerprint in packed word `w` with `tag` via bitwise
mask-and-clear followed by shifted OR (Algorithms 1 & 3, `main.tex:330, 357, 468`). -/
@[expose] def replaceTag (p : LayoutParams) (w : BitVec p.wordBits)
    (slot : Fin p.tagsPerWord) (tag : BitVec p.fpBits) : BitVec p.wordBits :=
  (w &&& ~~~(laneMask p slot)) ||| ((tag.setWidth p.wordBits) <<< (slot.val * p.fpBits))

/-- Helper: bit `i` of `(tag.setWidth wordBits) <<< (slot * fpBits)`. -/
private theorem getLsbD_shiftedTag (p : LayoutParams) (slot : Fin p.tagsPerWord)
    (tag : BitVec p.fpBits) {i : ℕ} (hi : i < p.wordBits) :
    ((tag.setWidth p.wordBits) <<< (slot.val * p.fpBits)).getLsbD i =
      if slot.val * p.fpBits ≤ i ∧ i < (slot.val + 1) * p.fpBits then
        tag.getLsbD (i - slot.val * p.fpBits)
      else
        false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  split_ifs with h
  · have hge : ¬(i < slot.val * p.fpBits) := by omega
    have hlt_w : i - slot.val * p.fpBits < p.wordBits := by omega
    simp only [hge, hlt_w, decide_false, decide_true, Bool.not_false, Bool.true_and]
  · by_cases hlt : i < slot.val * p.fpBits
    · simp [hlt]
    · have hge_f : p.fpBits ≤ i - slot.val * p.fpBits := by
        by_contra hc
        apply h
        refine ⟨by omega, ?_⟩
        rw [Nat.add_mul, one_mul]
        omega
      have hfalse : tag.getLsbD (i - slot.val * p.fpBits) = false :=
        BitVec.getLsbD_of_ge tag (i - slot.val * p.fpBits) hge_f
      simp [hlt, hfalse]

/-- Bit-level characterization of `replaceTag`. -/
theorem getLsbD_replaceTag (p : LayoutParams) (w : BitVec p.wordBits)
    (slot : Fin p.tagsPerWord) (tag : BitVec p.fpBits) {i : ℕ} (hi : i < p.wordBits) :
    (replaceTag p w slot tag).getLsbD i =
      if slot.val * p.fpBits ≤ i ∧ i < (slot.val + 1) * p.fpBits then
        tag.getLsbD (i - slot.val * p.fpBits)
      else
        w.getLsbD i := by
  simp only [replaceTag, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and, getLsbD_laneMask p slot hi, getLsbD_shiftedTag p slot tag hi]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Extracting the lane just written by `replaceTag` recovers `tag`. -/
@[simp]
theorem extractTag_replaceTag_self (p : LayoutParams) (w : BitVec p.wordBits)
    (slot : Fin p.tagsPerWord) (tag : BitVec p.fpBits) :
    extractTag p (replaceTag p w slot tag) slot = tag := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hlt : slot.val * p.fpBits + j < p.wordBits := by
    have h1 : (slot.val + 1) * p.fpBits ≤ p.tagsPerWord * p.fpBits :=
      Nat.mul_le_mul_right p.fpBits slot.isLt
    rw [p.hpack, Nat.add_mul, one_mul] at h1
    omega
  rw [getLsbD_extractTag p _ slot hj, getLsbD_replaceTag p w slot tag hlt]
  have hcond : slot.val * p.fpBits ≤ slot.val * p.fpBits + j ∧
      slot.val * p.fpBits + j < (slot.val + 1) * p.fpBits := by
    rw [Nat.add_mul, one_mul]
    omega
  simp [hcond]

/-- `replaceTag` leaves every other lane `slot' ≠ slot` completely unchanged. -/
theorem extractTag_replaceTag_ne (p : LayoutParams) (w : BitVec p.wordBits)
    {slot slot' : Fin p.tagsPerWord} (hne : slot' ≠ slot) (tag : BitVec p.fpBits) :
    extractTag p (replaceTag p w slot tag) slot' = extractTag p w slot' := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hlt : slot'.val * p.fpBits + j < p.wordBits := by
    have h1 : (slot'.val + 1) * p.fpBits ≤ p.tagsPerWord * p.fpBits :=
      Nat.mul_le_mul_right p.fpBits slot'.isLt
    rw [p.hpack, Nat.add_mul, one_mul] at h1
    omega
  rw [getLsbD_extractTag p _ slot' hj, getLsbD_extractTag p w slot' hj,
    getLsbD_replaceTag p w slot tag hlt]
  have hnot : ¬(slot.val * p.fpBits ≤ slot'.val * p.fpBits + j ∧
      slot'.val * p.fpBits + j < (slot.val + 1) * p.fpBits) := by
    intro ⟨h1, h2⟩
    rw [Nat.add_mul, one_mul] at h2
    have hval : slot'.val ≠ slot.val := fun heq => hne (Fin.ext heq)
    rcases Nat.lt_or_gt_of_ne hval with hlt_s | hgt_s
    · have : (slot'.val + 1) * p.fpBits ≤ slot.val * p.fpBits :=
        Nat.mul_le_mul_right p.fpBits hlt_s
      rw [Nat.add_mul, one_mul] at this
      omega
    · have : (slot.val + 1) * p.fpBits ≤ slot'.val * p.fpBits :=
        Nat.mul_le_mul_right p.fpBits hgt_s
      rw [Nat.add_mul, one_mul] at this
      omega
  simp [hnot]

/-- Two packed words are equal iff all of their extracted lanes coincide. -/
theorem word_eq_of_extractTag_eq (p : LayoutParams) {w₁ w₂ : BitVec p.wordBits}
    (h : ∀ slot : Fin p.tagsPerWord, extractTag p w₁ slot = extractTag p w₂ slot) :
    w₁ = w₂ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hq : i / p.fpBits < p.tagsPerWord := by
    rw [← p.hpack] at hi
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr : i % p.fpBits < p.fpBits := Nat.mod_lt i p.fpBits_pos
  have hdecomp : (i / p.fpBits) * p.fpBits + i % p.fpBits = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i p.fpBits
  have hbit := congrArg (fun v => v.getLsbD (i % p.fpBits)) (h ⟨i / p.fpBits, hq⟩)
  rw [getLsbD_extractTag p w₁ ⟨i / p.fpBits, hq⟩ hr,
    getLsbD_extractTag p w₂ ⟨i / p.fpBits, hq⟩ hr] at hbit
  simpa only [hdecomp] using hbit

/-- Replacing a lane with its current fingerprint is the identity on the word. -/
@[simp]
theorem replaceTag_extractTag (p : LayoutParams) (w : BitVec p.wordBits)
    (slot : Fin p.tagsPerWord) :
    replaceTag p w slot (extractTag p w slot) = w := by
  apply word_eq_of_extractTag_eq p
  intro s
  by_cases hs : s = slot
  · subst hs; simp
  · exact extractTag_replaceTag_ne p w hs _

/-- Overwriting the same lane twice keeps the second tag. -/
@[simp]
theorem replaceTag_replaceTag_self (p : LayoutParams) (w : BitVec p.wordBits)
    (slot : Fin p.tagsPerWord) (tag₁ tag₂ : BitVec p.fpBits) :
    replaceTag p (replaceTag p w slot tag₁) slot tag₂ = replaceTag p w slot tag₂ := by
  apply word_eq_of_extractTag_eq p
  intro s
  by_cases hs : s = slot
  · subst hs; simp
  · rw [extractTag_replaceTag_ne p _ hs, extractTag_replaceTag_ne p _ hs,
      extractTag_replaceTag_ne p _ hs]

/-- Replacements in distinct lanes commute. -/
theorem replaceTag_comm (p : LayoutParams) (w : BitVec p.wordBits)
    {s₁ s₂ : Fin p.tagsPerWord} (hne : s₁ ≠ s₂) (t₁ t₂ : BitVec p.fpBits) :
    replaceTag p (replaceTag p w s₁ t₁) s₂ t₂ = replaceTag p (replaceTag p w s₂ t₂) s₁ t₁ := by
  apply word_eq_of_extractTag_eq p
  intro s
  by_cases hs1 : s = s₁
  · subst hs1
    rw [extractTag_replaceTag_ne p _ hne, extractTag_replaceTag_self, extractTag_replaceTag_self]
  · by_cases hs2 : s = s₂
    · subst hs2
      rw [extractTag_replaceTag_self, extractTag_replaceTag_ne p _ (Ne.symm hne),
        extractTag_replaceTag_self]
    · rw [extractTag_replaceTag_ne p _ hs2, extractTag_replaceTag_ne p _ hs1,
        extractTag_replaceTag_ne p _ hs1, extractTag_replaceTag_ne p _ hs2]

/-- Base-`2^f` polynomial upper bound: `∑_{j < k} c j * 2^{j * f} < 2^{k * f}` when every
digit satisfies `c j < 2^f`. -/
theorem sum_lane_fn_lt_two_pow {f : ℕ} (k : ℕ) {c : Fin k → ℕ} (hc : ∀ j, c j < 2 ^ f) :
    (∑ j : Fin k, c j * 2 ^ (j.val * f)) < 2 ^ (k * f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hpow : 2 ^ ((k + 1) * f) = 2 ^ f * 2 ^ (k * f) := by
      rw [Nat.add_mul, one_mul, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have hprev := ih (c := fun j : Fin k => c j.castSucc) (fun j => hc j.castSucc)
    have hlast : c (Fin.last k) * 2 ^ (k * f) + 2 ^ (k * f) ≤ 2 ^ f * 2 ^ (k * f) := by
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right _ (hc (Fin.last k))
    simp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
    omega

/-- Constant-digit specialization of `sum_lane_fn_lt_two_pow`. -/
theorem sum_lane_mul_lt_two_pow {f : ℕ} (k : ℕ) {c : ℕ} (hc : c < 2 ^ f) :
    (∑ j : Fin k, c * 2 ^ (j.val * f)) < 2 ^ (k * f) :=
  sum_lane_fn_lt_two_pow k (fun _ => hc)

/-- Digit extraction from a base-`2^f` sum: shifting right by `slot * f` and reducing modulo
`2^f` recovers `c slot`. -/
theorem sum_lane_fn_div_mod {f : ℕ} (k : ℕ) {c : Fin k → ℕ} (hc : ∀ j, c j < 2 ^ f)
    (slot : Fin k) :
    (∑ j : Fin k, c j * 2 ^ (j.val * f)) / 2 ^ (slot.val * f) % 2 ^ f = c slot := by
  have hsplit : (∑ j : Fin k, c j * 2 ^ (j.val * f)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < slot.val), c j * 2 ^ (j.val * f)) +
      c slot * 2 ^ (slot.val * f) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => slot.val < j.val), c j * 2 ^ (j.val * f)) := by
    have hlt_eq : Finset.univ.filter (fun j : Fin k => j.val < slot.val) ∪
        {slot} ∪ Finset.univ.filter (fun j : Fin k => slot.val < j.val) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy j.val slot.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    have hd1 : Disjoint (Finset.univ.filter (fun j : Fin k => j.val < slot.val)) {slot} := by
      rw [Finset.disjoint_singleton_right]
      simp
    have hd2 : Disjoint (Finset.univ.filter (fun j : Fin k => j.val < slot.val) ∪ {slot})
        (Finset.univ.filter (fun j : Fin k => slot.val < j.val)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hj1 hj2
      rcases hj1 with hlt | rfl <;> omega
    conv_lhs => rw [← hlt_eq]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hlo : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < slot.val),
      c j * 2 ^ (j.val * f)) < 2 ^ (slot.val * f) := by
    have hbi : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < slot.val),
        c j * 2 ^ (j.val * f)) =
        ∑ j : Fin slot.val, c ⟨j.val, Nat.lt_trans j.isLt slot.isLt⟩ * 2 ^ (j.val * f) := by
      refine Finset.sum_bij (fun (j : Fin k) (hj : j ∈ _) =>
          (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin slot.val)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro b _
        refine ⟨⟨b.val, Nat.lt_trans b.isLt slot.isLt⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩
      · intro j hj; rfl
    rw [hbi]
    exact sum_lane_fn_lt_two_pow slot.val (fun j => hc ⟨j.val, Nat.lt_trans j.isLt slot.isLt⟩)
  have hhi_dvd : 2 ^ ((slot.val + 1) * f) ∣
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => slot.val < j.val), c j * 2 ^ (j.val * f) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hgt : slot.val + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    refine dvd_mul_of_dvd_right ?_ (c j)
    exact Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right f hgt)
  obtain ⟨q, hq⟩ := hhi_dvd
  rw [hsplit, hq]
  have hpow : 2 ^ ((slot.val + 1) * f) = 2 ^ (slot.val * f) * 2 ^ f := by
    rw [Nat.add_mul, one_mul, Nat.pow_add]
  rw [hpow, Nat.mul_assoc]
  have hpos : 0 < 2 ^ (slot.val * f) := Nat.two_pow_pos _
  have hrearr : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < slot.val),
      c j * 2 ^ (j.val * f)) + c slot * 2 ^ (slot.val * f) + 2 ^ (slot.val * f) * (2 ^ f * q) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < slot.val),
        c j * 2 ^ (j.val * f)) + (c slot + 2 ^ f * q) * 2 ^ (slot.val * f) := by
    ring
  rw [hrearr, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc slot)]

/-- Pack an array of `tagsPerWord` fingerprints of width `fpBits` into one `wordBits`-bit word
as the base-`2^fpBits` integer sum `∑ j, (lanes j).toNat * 2 ^ (j * fpBits)`. -/
@[expose] def packLanes (p : LayoutParams)
    (lanes : Fin p.tagsPerWord → BitVec p.fpBits) : BitVec p.wordBits :=
  BitVec.ofNat p.wordBits
    (∑ j : Fin p.tagsPerWord, (lanes j).toNat * 2 ^ (j.val * p.fpBits))

/-- Integer value of `packLanes p lanes`. -/
theorem toNat_packLanes (p : LayoutParams)
    (lanes : Fin p.tagsPerWord → BitVec p.fpBits) :
    (packLanes p lanes).toNat =
      ∑ j : Fin p.tagsPerWord, (lanes j).toNat * 2 ^ (j.val * p.fpBits) := by
  simp only [packLanes, BitVec.toNat_ofNat]
  have hlt : (∑ j : Fin p.tagsPerWord, (lanes j).toNat * 2 ^ (j.val * p.fpBits)) <
      2 ^ p.wordBits := by
    rw [← p.hpack]
    exact sum_lane_fn_lt_two_pow p.tagsPerWord (fun j => (lanes j).isLt)
  exact Nat.mod_eq_of_lt hlt

/-- Extracting lane `slot` from `packLanes p lanes` recovers `lanes slot`. -/
@[simp]
theorem extractTag_packLanes (p : LayoutParams)
    (lanes : Fin p.tagsPerWord → BitVec p.fpBits) (slot : Fin p.tagsPerWord) :
    extractTag p (packLanes p lanes) slot = lanes slot := by
  apply BitVec.eq_of_toNat_eq
  simp only [extractTag, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, toNat_packLanes]
  exact sum_lane_fn_div_mod p.tagsPerWord (fun j => (lanes j).isLt) slot

/-- Packing the extracted lanes of a word recovers the original word. -/
@[simp]
theorem packLanes_extractTag (p : LayoutParams) (w : BitVec p.wordBits) :
    packLanes p (extractTag p w) = w := by
  apply word_eq_of_extractTag_eq p
  intro slot
  exact extractTag_packLanes p (extractTag p w) slot

/-- Explicit equivalence between a packed machine word `BitVec p.wordBits` and its vector
of `p.tagsPerWord` fingerprints `Fin p.tagsPerWord → BitVec p.fpBits`. -/
@[expose] def wordEquivLanes (p : LayoutParams) :
    BitVec p.wordBits ≃ (Fin p.tagsPerWord → BitVec p.fpBits) where
  toFun := extractTag p
  invFun := packLanes p
  left_inv := packLanes_extractTag p
  right_inv lanes := funext (extractTag_packLanes p lanes)

/-- Application of `wordEquivLanes` computes `extractTag`. -/
@[simp]
theorem wordEquivLanes_apply (p : LayoutParams) (w : BitVec p.wordBits) :
    wordEquivLanes p w = extractTag p w := rfl

/-- Inverse application of `wordEquivLanes` computes `packLanes`. -/
@[simp]
theorem wordEquivLanes_symm_apply (p : LayoutParams)
    (lanes : Fin p.tagsPerWord → BitVec p.fpBits) :
    (wordEquivLanes p).symm lanes = packLanes p lanes := rfl

/-- Natural-number value of the lane-low-bit mask `L = ∑_{j < k} 2^{j * f}`
(e.g. `0x0101010101010101` for `f = 8, W = 64`). -/
@[expose] def lowMaskNat (p : LayoutParams) : ℕ :=
  ∑ j : Fin p.tagsPerWord, 2 ^ (j.val * p.fpBits)

/-- Packed word mask with the least-significant bit of every fingerprint lane set to `1`. -/
@[expose] def lowMask (p : LayoutParams) : BitVec p.wordBits :=
  BitVec.ofNat p.wordBits (lowMaskNat p)

/-- `lowMaskNat p` fits strictly inside `2 ^ p.wordBits`. -/
theorem lowMaskNat_lt_two_pow (p : LayoutParams) : lowMaskNat p < 2 ^ p.wordBits := by
  rw [← p.hpack]
  have h1 : (1 : ℕ) < 2 ^ p.fpBits := by
    have := Nat.one_le_two_pow (n := p.fpBits - 1)
    have hpow : 2 ^ p.fpBits = 2 * 2 ^ (p.fpBits - 1) := by
      have hf := p.fpBits_pos
      conv_lhs => rw [show p.fpBits = (p.fpBits - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  simpa only [lowMaskNat, one_mul] using sum_lane_mul_lt_two_pow p.tagsPerWord h1

/-- Integer value of `lowMask p` equals `lowMaskNat p`. -/
theorem toNat_lowMask (p : LayoutParams) : (lowMask p).toNat = lowMaskNat p := by
  simp only [lowMask, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lowMaskNat_lt_two_pow p)

/-- Broadcast a single `fpBits`-bit fingerprint into every lane of a `wordBits`-bit word via
SWAR multiplication `tag * lowMask` (Algorithms 2 & 3, `main.tex:405, 459`). -/
@[expose] def broadcastTag (p : LayoutParams) (tag : BitVec p.fpBits) : BitVec p.wordBits :=
  tag.setWidth p.wordBits * lowMask p

/-- Extracting any lane of `broadcastTag p tag` returns `tag`
(exact correctness of SWAR tag broadcast in Algorithms 2 & 3, `main.tex:405, 459`). -/
@[simp]
theorem extractTag_broadcastTag (p : LayoutParams) (tag : BitVec p.fpBits)
    (slot : Fin p.tagsPerWord) :
    extractTag p (broadcastTag p tag) slot = tag := by
  apply BitVec.eq_of_toNat_eq
  have hlt_tag : tag.toNat < 2 ^ p.fpBits := tag.isLt
  have hprod : tag.toNat * lowMaskNat p =
      ∑ j : Fin p.tagsPerWord, tag.toNat * 2 ^ (j.val * p.fpBits) := by
    simp only [lowMaskNat, Finset.mul_sum]
  have hprod_lt : tag.toNat * lowMaskNat p < 2 ^ p.wordBits := by
    rw [hprod, ← p.hpack]
    exact sum_lane_mul_lt_two_pow p.tagsPerWord hlt_tag
  have hbc : (broadcastTag p tag).toNat =
      ∑ j : Fin p.tagsPerWord, tag.toNat * 2 ^ (j.val * p.fpBits) := by
    simp only [broadcastTag, BitVec.toNat_mul, BitVec.toNat_setWidth, toNat_lowMask]
    have htag_lt_w : tag.toNat < 2 ^ p.wordBits :=
      lt_of_lt_of_le hlt_tag (Nat.pow_le_pow_right (by omega) p.fpBits_le_wordBits)
    rw [Nat.mod_eq_of_lt htag_lt_w, Nat.mod_eq_of_lt hprod_lt, hprod]
  simp only [extractTag, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hbc]
  rw [Nat.shiftRight_eq_div_pow]
  exact sum_lane_fn_div_mod p.tagsPerWord (fun _ => hlt_tag) slot

/-- `broadcastTag` coincides with `packLanes` applied to the constant lane vector. -/
theorem broadcastTag_eq_packLanes (p : LayoutParams) (tag : BitVec p.fpBits) :
    broadcastTag p tag = packLanes p (fun _ => tag) := by
  apply word_eq_of_extractTag_eq p
  intro slot
  simp

/-- Broadcasting `1` produces `lowMask p`. -/
theorem broadcastTag_one (p : LayoutParams) : broadcastTag p 1 = lowMask p := by
  apply BitVec.eq_of_toNat_eq
  have hpow_f : 1 < 2 ^ p.fpBits := by
    have hf := p.fpBits_pos
    have h1 := Nat.one_le_two_pow (n := p.fpBits - 1)
    have hp : 2 ^ p.fpBits = 2 * 2 ^ (p.fpBits - 1) := by
      conv_lhs => rw [show p.fpBits = (p.fpBits - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  have hpow_w : 1 < 2 ^ p.wordBits := lt_of_lt_of_le hpow_f
    (Nat.pow_le_pow_right (by omega) p.fpBits_le_wordBits)
  have h1w : ((1 : BitVec p.fpBits).setWidth p.wordBits).toNat = 1 := by
    rw [BitVec.toNat_setWidth]
    simp [Nat.mod_eq_of_lt hpow_f, Nat.mod_eq_of_lt hpow_w]
  simp only [broadcastTag, BitVec.toNat_mul, h1w, one_mul, toNat_lowMask]
  exact Nat.mod_eq_of_lt (lowMaskNat_lt_two_pow p)

/-! ### Packed Buckets and Filters -/

/-- A single GPU Cuckoo filter bucket: `p.wordsPerBucket` packed words (Section 4.2). -/
abbrev PackedBucket (p : LayoutParams) : Type :=
  Fin p.wordsPerBucket → BitVec p.wordBits

/-- The full Cuckoo-GPU filter: a contiguous array of `m` buckets (Section 4.2, `main.tex:254`). -/
abbrev PackedFilter (p : LayoutParams) (m : ℕ) : Type :=
  Fin m → PackedBucket p

/-- The empty bucket (all slots initialized to `0 = EMPTY`). -/
@[expose] def emptyBucket (p : LayoutParams) : PackedBucket p :=
  fun _ => 0#p.wordBits

/-- The empty filter of `m` buckets (all slots initialized to `0 = EMPTY`). -/
@[expose] def emptyFilter (p : LayoutParams) (m : ℕ) : PackedFilter p m :=
  fun _ => emptyBucket p

/-- Every bucket of `emptyFilter p m` is `emptyBucket p`. -/
theorem emptyFilter_apply (p : LayoutParams) (m : ℕ) (i : Fin m) :
    emptyFilter p m i = emptyBucket p := rfl

/-- Word index `s / tagsPerWord` of flat bucket slot `s` (Algorithm 1, `main.tex:322`). -/
@[expose] def slotWordIdx (p : LayoutParams) (s : Fin p.bucketSize) : Fin p.wordsPerBucket :=
  ⟨s.val / p.tagsPerWord, Nat.div_lt_of_lt_mul (by
    have hs := s.isLt
    simpa [LayoutParams.bucketSize, Nat.mul_comm] using hs)⟩

/-- In-word lane index `s % tagsPerWord` of flat bucket slot `s` (Algorithm 1, `main.tex:323`). -/
@[expose] def slotLaneIdx (p : LayoutParams) (s : Fin p.bucketSize) : Fin p.tagsPerWord :=
  ⟨s.val % p.tagsPerWord, Nat.mod_lt s.val p.tagsPerWord_pos⟩

/-- Flat bucket slot index `wordIdx * tagsPerWord + laneIdx` from word and lane indices. -/
@[expose] def mkSlotIdx (p : LayoutParams) (w : Fin p.wordsPerBucket)
    (l : Fin p.tagsPerWord) : Fin p.bucketSize :=
  ⟨w.val * p.tagsPerWord + l.val, by
    have h1 : (w.val + 1) * p.tagsPerWord ≤ p.wordsPerBucket * p.tagsPerWord :=
      Nat.mul_le_mul_right p.tagsPerWord w.isLt
    rw [Nat.add_mul, one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l.isLt _) h1⟩

/-- Helper: `mkSlotIdx` inverts `(slotWordIdx, slotLaneIdx)`. -/
theorem mkSlotIdx_slotWordIdx_slotLaneIdx (p : LayoutParams) (s : Fin p.bucketSize) :
    mkSlotIdx p (slotWordIdx p s) (slotLaneIdx p s) = s := by
  apply Fin.ext
  simp only [mkSlotIdx, slotWordIdx, slotLaneIdx]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod s.val p.tagsPerWord

/-- Helper: `slotWordIdx (mkSlotIdx p w l) = w`. -/
@[simp]
theorem slotWordIdx_mkSlotIdx (p : LayoutParams) (w : Fin p.wordsPerBucket)
    (l : Fin p.tagsPerWord) :
    slotWordIdx p (mkSlotIdx p w l) = w := by
  apply Fin.ext
  simp only [slotWordIdx, mkSlotIdx]
  rw [Nat.mul_comm w.val p.tagsPerWord, Nat.mul_add_div p.tagsPerWord_pos,
    Nat.div_eq_of_lt l.isLt, Nat.add_zero]

/-- Helper: `slotLaneIdx (mkSlotIdx p w l) = l`. -/
@[simp]
theorem slotLaneIdx_mkSlotIdx (p : LayoutParams) (w : Fin p.wordsPerBucket)
    (l : Fin p.tagsPerWord) :
    slotLaneIdx p (mkSlotIdx p w l) = l := by
  apply Fin.ext
  simp only [slotLaneIdx, mkSlotIdx]
  rw [Nat.mul_comm w.val p.tagsPerWord, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]

/-- Bijection between flat slot indices `Fin p.bucketSize` and hierarchical
`(wordIdx, slotIdx)` pairs (Algorithm 1, `main.tex:321-323`). -/
@[expose] def slotEquiv (p : LayoutParams) :
    Fin p.bucketSize ≃ Fin p.wordsPerBucket × Fin p.tagsPerWord where
  toFun s := (slotWordIdx p s, slotLaneIdx p s)
  invFun wl := mkSlotIdx p wl.1 wl.2
  left_inv := mkSlotIdx_slotWordIdx_slotLaneIdx p
  right_inv wl := Prod.ext (slotWordIdx_mkSlotIdx p wl.1 wl.2) (slotLaneIdx_mkSlotIdx p wl.1 wl.2)

/-- Application of `slotEquiv`. -/
@[simp]
theorem slotEquiv_apply (p : LayoutParams) (s : Fin p.bucketSize) :
    slotEquiv p s = (slotWordIdx p s, slotLaneIdx p s) := rfl

/-- Inverse application of `slotEquiv`. -/
@[simp]
theorem slotEquiv_symm_apply (p : LayoutParams)
    (wl : Fin p.wordsPerBucket × Fin p.tagsPerWord) :
    (slotEquiv p).symm wl = mkSlotIdx p wl.1 wl.2 := rfl

/-- Read the fingerprint stored at flat slot `s` of `bucket`. -/
@[expose] def readSlot (p : LayoutParams) (bucket : PackedBucket p)
    (s : Fin p.bucketSize) : BitVec p.fpBits :=
  extractTag p (bucket (slotWordIdx p s)) (slotLaneIdx p s)

/-- Reading hierarchical slot `mkSlotIdx p w l` extracts lane `l` from word `bucket w`. -/
theorem readSlot_mkSlotIdx (p : LayoutParams) (bucket : PackedBucket p)
    (w : Fin p.wordsPerBucket) (l : Fin p.tagsPerWord) :
    readSlot p bucket (mkSlotIdx p w l) = extractTag p (bucket w) l := by
  simp only [readSlot, slotWordIdx_mkSlotIdx, slotLaneIdx_mkSlotIdx]

/-- Extracting lane `slotLaneIdx p s` from word `bucket (slotWordIdx p s)` is `readSlot`. -/
theorem extractTag_slotWordIdx_slotLaneIdx (p : LayoutParams) (bucket : PackedBucket p)
    (s : Fin p.bucketSize) :
    extractTag p (bucket (slotWordIdx p s)) (slotLaneIdx p s) = readSlot p bucket s := rfl

/-- Write `tag` into flat slot `s` of `bucket` by updating only its containing word. -/
@[expose] def writeSlot (p : LayoutParams) (bucket : PackedBucket p)
    (s : Fin p.bucketSize) (tag : BitVec p.fpBits) : PackedBucket p :=
  Function.update bucket (slotWordIdx p s)
    (replaceTag p (bucket (slotWordIdx p s)) (slotLaneIdx p s) tag)

/-- Reading a slot from `emptyBucket` returns `0` (`EMPTY`). -/
@[simp]
theorem readSlot_emptyBucket (p : LayoutParams) (s : Fin p.bucketSize) :
    readSlot p (emptyBucket p) s = 0 := by
  simp only [readSlot, emptyBucket, extractTag_zero]

/-- Reading the slot just written by `writeSlot` returns `tag`. -/
@[simp]
theorem readSlot_writeSlot_self (p : LayoutParams) (bucket : PackedBucket p)
    (s : Fin p.bucketSize) (tag : BitVec p.fpBits) :
    readSlot p (writeSlot p bucket s tag) s = tag := by
  simp only [readSlot, writeSlot, Function.update_self, extractTag_replaceTag_self]

/-- Writing slot `s` does not alter any other slot `s' ≠ s`. -/
theorem readSlot_writeSlot_ne (p : LayoutParams) (bucket : PackedBucket p)
    {s s' : Fin p.bucketSize} (hne : s' ≠ s) (tag : BitVec p.fpBits) :
    readSlot p (writeSlot p bucket s tag) s' = readSlot p bucket s' := by
  simp only [readSlot, writeSlot]
  by_cases hw : slotWordIdx p s' = slotWordIdx p s
  · have hl : slotLaneIdx p s' ≠ slotLaneIdx p s := by
      intro hl_eq
      apply hne
      have hp : (slotWordIdx p s', slotLaneIdx p s') = (slotWordIdx p s, slotLaneIdx p s) :=
        Prod.ext hw hl_eq
      have := congrArg (slotEquiv p).symm hp
      simpa only [slotEquiv_symm_apply, mkSlotIdx_slotWordIdx_slotLaneIdx] using this
    rw [hw, Function.update_self]
    exact extractTag_replaceTag_ne p _ hl tag
  · rw [Function.update_of_ne hw]

/-- Replacing a single word `wIdx` at lane `lIdx` coincides with `writeSlot` at
`mkSlotIdx p wIdx lIdx`. -/
theorem update_replaceTag_eq_writeSlot (p : LayoutParams) (bucket : PackedBucket p)
    (wIdx : Fin p.wordsPerBucket) (lIdx : Fin p.tagsPerWord) (tag : BitVec p.fpBits) :
    Function.update bucket wIdx (replaceTag p (bucket wIdx) lIdx tag) =
      writeSlot p bucket (mkSlotIdx p wIdx lIdx) tag := by
  simp only [writeSlot, slotWordIdx_mkSlotIdx, slotLaneIdx_mkSlotIdx]

/-- Pack a flat array of bucket slots into a `PackedBucket p`. -/
@[expose] def packBucket (p : LayoutParams) (slots : Fin p.bucketSize → BitVec p.fpBits) :
    PackedBucket p :=
  fun wIdx => packLanes p (fun lIdx => slots (mkSlotIdx p wIdx lIdx))

/-- Helper: `packBucket` is left inverse to `readSlot`. -/
theorem packBucket_readSlot (p : LayoutParams) (bucket : PackedBucket p) :
    packBucket p (readSlot p bucket) = bucket := by
  funext wIdx
  apply word_eq_of_extractTag_eq p
  intro lIdx
  simp only [packBucket, extractTag_packLanes, readSlot, slotWordIdx_mkSlotIdx,
    slotLaneIdx_mkSlotIdx]

/-- Helper: `readSlot` is left inverse to `packBucket`. -/
theorem readSlot_packBucket (p : LayoutParams) (slots : Fin p.bucketSize → BitVec p.fpBits) :
    readSlot p (packBucket p slots) = slots := by
  funext s
  simp only [readSlot, packBucket, extractTag_packLanes, mkSlotIdx_slotWordIdx_slotLaneIdx]

/-- Equivalence between a hierarchical `PackedBucket p` and its flat slot array
`Fin p.bucketSize → BitVec p.fpBits`. -/
@[expose] def bucketEquivSlots (p : LayoutParams) :
    PackedBucket p ≃ (Fin p.bucketSize → BitVec p.fpBits) where
  toFun := readSlot p
  invFun := packBucket p
  left_inv := packBucket_readSlot p
  right_inv := readSlot_packBucket p

/-- Application of `bucketEquivSlots`. -/
@[simp]
theorem bucketEquivSlots_apply (p : LayoutParams) (bucket : PackedBucket p) :
    bucketEquivSlots p bucket = readSlot p bucket := rfl

/-- Inverse application of `bucketEquivSlots`. -/
@[simp]
theorem bucketEquivSlots_symm_apply (p : LayoutParams)
    (slots : Fin p.bucketSize → BitVec p.fpBits) :
    (bucketEquivSlots p).symm slots = packBucket p slots := rfl

/-- Number of non-empty (occupied) fingerprint slots in a single bucket. -/
@[expose] def bucketOccupancy (p : LayoutParams) (bucket : PackedBucket p) : ℕ :=
  (Finset.univ.filter fun s : Fin p.bucketSize => readSlot p bucket s ≠ 0).card

/-- Total number of non-empty (occupied) fingerprint slots across the filter. -/
@[expose] def filterOccupancy (p : LayoutParams) {m : ℕ} (flt : PackedFilter p m) : ℕ :=
  ∑ i : Fin m, bucketOccupancy p (flt i)

/-- The cardinality of the non-empty slot set in a bucket equals `bucketOccupancy`. -/
theorem card_filter_readSlot_ne_zero (p : LayoutParams) (bucket : PackedBucket p) :
    (Finset.univ.filter fun s : Fin p.bucketSize => readSlot p bucket s ≠ 0).card =
      bucketOccupancy p bucket := rfl

/-- Total filter occupancy is the sum of per-bucket occupancies. -/
theorem filterOccupancy_eq_sum (p : LayoutParams) {m : ℕ} (flt : PackedFilter p m) :
    filterOccupancy p flt = ∑ i : Fin m, bucketOccupancy p (flt i) := rfl

/-- The empty bucket has occupancy `0`. -/
@[simp]
theorem bucketOccupancy_emptyBucket (p : LayoutParams) :
    bucketOccupancy p (emptyBucket p) = 0 := by
  simp [bucketOccupancy]

/-- The empty filter has occupancy `0`. -/
@[simp]
theorem filterOccupancy_emptyFilter (p : LayoutParams) (m : ℕ) :
    filterOccupancy p (emptyFilter p m) = 0 := by
  simp [filterOccupancy, emptyFilter]

/-- Bucket occupancy never exceeds `p.bucketSize`. -/
theorem bucketOccupancy_le_bucketSize (p : LayoutParams) (bucket : PackedBucket p) :
    bucketOccupancy p bucket ≤ p.bucketSize := by
  simpa [bucketOccupancy] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin p.bucketSize)) _)

/-- Filter occupancy never exceeds total capacity `m * p.bucketSize`. -/
theorem filterOccupancy_le_capacity (p : LayoutParams) {m : ℕ} (flt : PackedFilter p m) :
    filterOccupancy p flt ≤ m * p.bucketSize := by
  calc filterOccupancy p flt
      ≤ ∑ _i : Fin m, p.bucketSize :=
        Finset.sum_le_sum fun i _ => bucketOccupancy_le_bucketSize p (flt i)
    _ = m * p.bucketSize := by simp

/-! ## Section 4.3 Step 1: 64-Bit Hash Splitting -/

/-- Split a 64-bit hash into `(upper32, lower32)` halves (Section 4.3, `main.tex:277-280`):
the upper 32 bits derive the fingerprint and the lower 32 bits determine the primary bucket
index. -/
@[expose] def splitHash64 (h : BitVec 64) : BitVec 32 × BitVec 32 :=
  ((h >>> 32).setWidth 32, h.setWidth 32)

/-- Recombine upper and lower 32-bit halves into a 64-bit hash word. -/
@[expose] def combineHash64 (halves : BitVec 32 × BitVec 32) : BitVec 64 :=
  (halves.1.setWidth 64 <<< 32) ||| halves.2.setWidth 64

/-- `combineHash64` is left inverse to `splitHash64`. -/
theorem combineHash64_splitHash64 (h : BitVec 64) :
    combineHash64 (splitHash64 h) = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [combineHash64, splitHash64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · have hlt64 : i < 64 := hi
    simp only [hlt64, h32, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, Bool.true_and,
      BitVec.getLsbD_setWidth]
  · have hsub32 : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    have hlo_false : (h.setWidth 32).getLsbD i = false :=
      BitVec.getLsbD_of_ge (h.setWidth 32) i (by omega)
    simp only [hi, h32, hsub64, hsub32, hlo_false, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_false, Bool.or_false, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, hadd]

/-- `splitHash64` is left inverse to `combineHash64`. -/
theorem splitHash64_combineHash64 (halves : BitVec 32 × BitVec 32) :
    splitHash64 (combineHash64 halves) = halves := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [splitHash64, combineHash64, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth]
    have hlt64 : 32 + i < 64 := by omega
    have hge32 : ¬(32 + i < 32) := by omega
    have hsub : 32 + i - 32 = i := by omega
    have hi64 : i < 64 := by omega
    have hhi_false : halves.2.getLsbD (32 + i) = false :=
      BitVec.getLsbD_of_ge halves.2 (32 + i) (by omega)
    simp only [hi, hlt64, hge32, hsub, hi64, hhi_false, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_false, Bool.or_false]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [splitHash64, combineHash64, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have hi64 : i < 64 := by omega
    simp only [hi, hi64, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, Bool.true_and,
      BitVec.getLsbD_setWidth]

/-- Bijection between 64-bit hashes and disjoint `(upper32, lower32)` pairs
(Section 4.3, `main.tex:278-279`). -/
@[expose] def splitHash64Equiv : BitVec 64 ≃ BitVec 32 × BitVec 32 where
  toFun := splitHash64
  invFun := combineHash64
  left_inv := combineHash64_splitHash64
  right_inv := splitHash64_combineHash64

/-- Application of `splitHash64Equiv`. -/
@[simp]
theorem splitHash64Equiv_apply (h : BitVec 64) : splitHash64Equiv h = splitHash64 h := rfl

/-- Inverse application of `splitHash64Equiv`. -/
@[simp]
theorem splitHash64Equiv_symm_apply (halves : BitVec 32 × BitVec 32) :
    splitHash64Equiv.symm halves = combineHash64 halves := rfl

/-! ## Sections 2.1 & 4.6.2: Bucket Placement Policies (XOR vs. Offset + Choice-Bit) -/

/-- General involutive partial-key bucket placement policy over `m` buckets and stored tag type
`Tag`, unifying both the standard XOR policy (Section 2.1, Eqs. 1–3) and the offset-plus-choice-bit
policy (Section 4.6.2, `main.tex:501-522`). -/
@[ext]
structure BucketPolicy (m : ℕ) (Tag : Type*) where
  /-- Alternate bucket index computed solely from the current bucket and stored tag. -/
  altBucket : Fin m → Tag → Fin m
  /-- Tag transformation applied upon relocation (`id` for XOR, choice-bit flip for Offset). -/
  altTag : Tag → Tag
  /-- Relocating twice returns to the original bucket index. -/
  altBucket_invol : ∀ (i : Fin m) (t : Tag), altBucket (altBucket i t) (altTag t) = i
  /-- Relocating twice restores the original tag. -/
  altTag_invol : ∀ (t : Tag), altTag (altTag t) = t

namespace BucketPolicy

/-- Single relocation step `(i, t) ↦ (altBucket i t, altTag t)`. -/
@[expose] def relocate {m : ℕ} {Tag : Type*} (pol : BucketPolicy m Tag)
    (e : Fin m × Tag) : Fin m × Tag :=
  (pol.altBucket e.1 e.2, pol.altTag e.2)

/-- Relocation is an involution on `(bucket, tag)` placements. -/
@[simp]
theorem relocate_relocate {m : ℕ} {Tag : Type*} (pol : BucketPolicy m Tag)
    (e : Fin m × Tag) :
    pol.relocate (pol.relocate e) = e :=
  Prod.ext (pol.altBucket_invol e.1 e.2) (pol.altTag_invol e.2)

/-- Canonical 2-element relocation orbit `{(i, t), (altBucket i t, altTag t)}` identifying an
item independently of which of its two candidate buckets it currently occupies. -/
@[expose] def entryOrbit {m : ℕ} {Tag : Type*} (pol : BucketPolicy m Tag)
    (i : Fin m) (t : Tag) : Sym2 (Fin m × Tag) :=
  s((i, t), (pol.altBucket i t, pol.altTag t))

/-- Moving an entry to its alternate bucket preserves its canonical relocation orbit. -/
@[simp]
theorem entryOrbit_alt {m : ℕ} {Tag : Type*} (pol : BucketPolicy m Tag)
    (i : Fin m) (t : Tag) :
    pol.entryOrbit (pol.altBucket i t) (pol.altTag t) = pol.entryOrbit i t := by
  simp only [entryOrbit, pol.altBucket_invol, pol.altTag_invol]
  exact Sym2.eq_swap

/-- Two placements share the same canonical orbit iff they are equal or direct alternates. -/
theorem entryOrbit_eq_iff {m : ℕ} {Tag : Type*} (pol : BucketPolicy m Tag)
    (i₁ i₂ : Fin m) (t₁ t₂ : Tag) :
    pol.entryOrbit i₁ t₁ = pol.entryOrbit i₂ t₂ ↔
      (i₁ = i₂ ∧ t₁ = t₂) ∨ (i₁ = pol.altBucket i₂ t₂ ∧ t₁ = pol.altTag t₂) := by
  simp only [entryOrbit, Sym2.eq_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨⟨rfl, rfl⟩, ⟨pol.altBucket_invol i₂ t₂, pol.altTag_invol t₂⟩⟩

end BucketPolicy

/-! ### Standard Partial-Key XOR Policy (Section 2.1 Eqs. 1–3 & Section 4.6.2 Power-of-Two Gate) -/

/-- Exact characterization of the power-of-two bucket-count requirement for partial-key XOR Cuckoo
hashing (Section 4.6.2, `main.tex:504`): for positive `m`, bitwise XOR maps `[0, m) × [0, m)` into
`[0, m)` if and only if `m = 2 ^ k` for some `k : ℕ`. -/
theorem xor_closed_iff_isPowTwo {m : ℕ} (hm : 0 < m) :
    (∀ i < m, ∀ h < m, i ^^^ h < m) ↔ ∃ k : ℕ, m = 2 ^ k := by
  constructor
  · intro hclosed
    refine ⟨Nat.log 2 m, ?_⟩
    have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
    by_contra hne
    have hstrict : 2 ^ Nat.log 2 m < m := lt_of_le_of_ne hle (Ne.symm hne)
    have hpred_lt : 2 ^ Nat.log 2 m - 1 < m := by omega
    have hxor_eq : (2 ^ Nat.log 2 m) ^^^ (2 ^ Nat.log 2 m - 1) = 2 ^ (Nat.log 2 m + 1) - 1 := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
        Nat.testBit_two_pow_sub_one]
      by_cases hlt_b : b < Nat.log 2 m
      · have hne_b : Nat.log 2 m ≠ b := by omega
        have hlt_succ : b < Nat.log 2 m + 1 := by omega
        simp [hlt_b, hne_b, hlt_succ]
      · by_cases heq_b : b = Nat.log 2 m
        · subst heq_b
          simp
        · have hne_b : Nat.log 2 m ≠ b := by omega
          have hnot_succ : ¬(b < Nat.log 2 m + 1) := by omega
          simp [hlt_b, hne_b, hnot_succ]
    have hbad := hclosed (2 ^ Nat.log 2 m) hstrict (2 ^ Nat.log 2 m - 1) hpred_lt
    rw [hxor_eq] at hbad
    omega
  · rintro ⟨k, rfl⟩ i hi h hh
    exact Nat.xor_lt_two_pow hi hh

/-- Standard partial-key XOR bucket placement policy over `m = 2 ^ k` buckets
(Section 2.1, Eqs. 1–3, `main.tex:173-179`): `i₂ = i₁ ⊕ H(fp)`, with unchanged tag on eviction. -/
@[expose] def xorPolicy (k f : ℕ) (fpHash : BitVec f → Fin (2 ^ k)) :
    BucketPolicy (2 ^ k) (BitVec f) where
  altBucket i fp := ⟨i.val ^^^ (fpHash fp).val, Nat.xor_lt_two_pow i.isLt (fpHash fp).isLt⟩
  altTag := id
  altBucket_invol i fp := by
    apply Fin.ext
    simp only [id_eq]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  altTag_invol _ := rfl

/-- Numerical value of the XOR alternate bucket index. -/
theorem xorPolicy_altBucket_val {k f : ℕ} (fpHash : BitVec f → Fin (2 ^ k))
    (i : Fin (2 ^ k)) (fp : BitVec f) :
    ((xorPolicy k f fpHash).altBucket i fp).val = i.val ^^^ (fpHash fp).val := rfl

/-- In `xorPolicy`, the alternate bucket is distinct from `i` iff `fpHash fp ≠ 0`. -/
theorem xorPolicy_alt_ne_self_iff {k f : ℕ} (fpHash : BitVec f → Fin (2 ^ k))
    (i : Fin (2 ^ k)) (fp : BitVec f) :
    (xorPolicy k f fpHash).altBucket i fp ≠ i ↔ (fpHash fp).val ≠ 0 := by
  constructor
  · intro hne hzero
    apply hne
    apply Fin.ext
    simp [xorPolicy, hzero]
  · intro hnz heq
    apply hnz
    have hval : i.val ^^^ (fpHash fp).val = i.val := congrArg Fin.val heq
    have h1 : i.val ^^^ (i.val ^^^ (fpHash fp).val) = i.val ^^^ i.val := congrArg (i.val ^^^ ·) hval
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
    exact h1

/-- Exact bucket-collision characterization under `xorPolicy`: two items with equal fingerprints
share a candidate bucket iff their primary indices are either equal or XOR-alternates (at most two
choices of `j₁` for fixed `(i₁, fp)`). -/
theorem xorPolicy_bucket_collision_iff {k f : ℕ} (fpHash : BitVec f → Fin (2 ^ k))
    (i₁ j₁ : Fin (2 ^ k)) (fp : BitVec f) :
    let alt := (xorPolicy k f fpHash).altBucket
    (j₁ = i₁ ∨ j₁ = alt i₁ fp ∨ alt j₁ fp = i₁ ∨ alt j₁ fp = alt i₁ fp) ↔
      (j₁ = i₁ ∨ j₁ = alt i₁ fp) := by
  dsimp only
  set pol := xorPolicy k f fpHash
  have hinvol : ∀ b : Fin (2 ^ k), pol.altBucket (pol.altBucket b fp) fp = b :=
    fun b => pol.altBucket_invol b fp
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · right
      have h1 := congrArg (fun b => pol.altBucket b fp) h
      rwa [hinvol] at h1
    · left
      have h1 := congrArg (fun b => pol.altBucket b fp) h
      rwa [hinvol, hinvol] at h1
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-! ### Flexible Offset + Choice-Bit Bucket Policy (Section 4.6.2, `main.tex:501-522`) -/

/-- Stored entry for the offset-based bucket placement policy (Section 4.6.2, `main.tex:508-522`):
an `(f' = f - 1)`-bit effective fingerprint paired with a 1-bit `choice` flag (`false` = bit 0,
primary bucket `i₁`; `true` = bit 1, alternate bucket `i₂`). -/
@[ext]
structure ChoiceTag (f' : ℕ) where
  /-- Effective `(f - 1)`-bit fingerprint payload. -/
  fp : BitVec f'
  /-- Choice bit (`false` = 0 means primary bucket `i₁`; `true` = 1 means alternate bucket `i₂`). -/
  choice : Bool
  deriving DecidableEq

/-- Pack a `ChoiceTag f'` into an `(f' + 1)`-bit fingerprint word by storing the choice bit in
the most-significant bit (index `f'`) and the effective fingerprint in bits `0 .. f' - 1`. -/
@[expose] def packChoiceTag {f' : ℕ} (t : ChoiceTag f') : BitVec (f' + 1) :=
  BitVec.cons t.choice t.fp

/-- Unpack an `(f' + 1)`-bit stored tag into its effective `f'`-bit fingerprint and choice bit. -/
@[expose] def unpackChoiceTag {f' : ℕ} (v : BitVec (f' + 1)) : ChoiceTag f' where
  fp := v.setWidth f'
  choice := v.msb

/-- `unpackChoiceTag` is left inverse to `packChoiceTag`. -/
theorem unpackChoiceTag_packChoiceTag {f' : ℕ} (t : ChoiceTag f') :
    unpackChoiceTag (packChoiceTag t) = t := by
  apply ChoiceTag.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [unpackChoiceTag, packChoiceTag, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_cons, Nat.ne_of_lt hi, ↓reduceIte]
  · simp [unpackChoiceTag, packChoiceTag]

/-- `packChoiceTag` is left inverse to `unpackChoiceTag`. -/
theorem packChoiceTag_unpackChoiceTag {f' : ℕ} (v : BitVec (f' + 1)) :
    packChoiceTag (unpackChoiceTag v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [packChoiceTag, unpackChoiceTag, BitVec.getLsbD_cons]
  split_ifs with h
  · subst h
    simp [BitVec.msb_eq_getLsbD_last]
  · have hlt : i < f' := by omega
    simp [hlt]

/-- Exact bijection between `ChoiceTag f'` and `BitVec (f' + 1)` (1-bit choice-bit encoding,
Section 4.6.2, `main.tex:522`). -/
@[expose] def choiceTagEquivBitVec (f' : ℕ) : ChoiceTag f' ≃ BitVec (f' + 1) where
  toFun := packChoiceTag
  invFun := unpackChoiceTag
  left_inv := unpackChoiceTag_packChoiceTag
  right_inv := packChoiceTag_unpackChoiceTag

/-- Application of `choiceTagEquivBitVec`. -/
@[simp]
theorem choiceTagEquivBitVec_apply {f' : ℕ} (t : ChoiceTag f') :
    choiceTagEquivBitVec f' t = packChoiceTag t := rfl

/-- Inverse application of `choiceTagEquivBitVec`. -/
@[simp]
theorem choiceTagEquivBitVec_symm_apply {f' : ℕ} (v : BitVec (f' + 1)) :
    (choiceTagEquivBitVec f').symm v = unpackChoiceTag v := rfl

/-- Offset-based alternate bucket calculation for arbitrary bucket count `m > 0`
(Section 4.6.2, `main.tex:510-518`):
- choice bit `false` (`0`): `(i + offset fp) mod m`,
- choice bit `true` (`1`): `(i - offset fp) mod m` represented canonically in `[0, m)`. -/
@[expose] def offsetAltBucket (m : ℕ) (hm : 0 < m) {f' : ℕ} (offset : BitVec f' → ℕ)
    (i : Fin m) (t : ChoiceTag f') : Fin m :=
  if t.choice then
    ⟨(i.val + m - offset t.fp % m) % m, Nat.mod_lt _ hm⟩
  else
    ⟨(i.val + offset t.fp) % m, Nat.mod_lt _ hm⟩

/-- Modular round-trip `(i + off) % m` followed by subtracting `off` modulo `m` recovers `i`. -/
theorem offsetAltBucket_false_true {m : ℕ} (hm : 0 < m) {f' : ℕ} (offset : BitVec f' → ℕ)
    (i : Fin m) (fp : BitVec f') :
    offsetAltBucket m hm offset
      (offsetAltBucket m hm offset i ⟨fp, false⟩) ⟨fp, true⟩ = i := by
  apply Fin.ext
  simp only [offsetAltBucket, Bool.false_eq_true, ↓reduceIte]
  have hi : i.val < m := i.isLt
  have hmod : offset fp % m < m := Nat.mod_lt _ hm
  have h1 : (i.val + offset fp) % m = (i.val + offset fp % m) % m := by
    rw [Nat.add_mod_mod]
  rw [h1]
  by_cases hsum : i.val + offset fp % m < m
  · rw [Nat.mod_eq_of_lt hsum]
    have hsub : i.val + offset fp % m + m - offset fp % m = i.val + m := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hmod_val : (i.val + offset fp % m) % m = i.val + offset fp % m - m := by
      have hsub_ge : m ≤ i.val + offset fp % m := by omega
      rw [Nat.mod_eq_sub_mod hsub_ge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_val]
    have hsub : i.val + offset fp % m - m + m - offset fp % m = i.val := by omega
    rw [hsub, Nat.mod_eq_of_lt hi]

/-- Modular round-trip `(i - off) % m` followed by adding `off` modulo `m` recovers `i`. -/
theorem offsetAltBucket_true_false {m : ℕ} (hm : 0 < m) {f' : ℕ} (offset : BitVec f' → ℕ)
    (i : Fin m) (fp : BitVec f') :
    offsetAltBucket m hm offset
      (offsetAltBucket m hm offset i ⟨fp, true⟩) ⟨fp, false⟩ = i := by
  apply Fin.ext
  simp only [offsetAltBucket, ↓reduceIte, Bool.false_eq_true]
  have hi : i.val < m := i.isLt
  have hmod : offset fp % m < m := Nat.mod_lt _ hm
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : (i.val + m - offset fp % m + offset fp) % m =
      (i.val + m - offset fp % m + offset fp % m) % m := by
    rw [Nat.add_mod_mod]
  rw [h1]
  have hcancel : i.val + m - offset fp % m + offset fp % m = i.val + m := by omega
  rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Flexible Offset + Choice-Bit bucket placement policy for **any** positive bucket count `m > 0`
(Section 4.6.2, `main.tex:507-522`). Relocating flips the choice bit and recovers the exact
partner bucket modulo `m`. -/
@[expose] def offsetPolicy (m : ℕ) (hm : 0 < m) (f' : ℕ) (offset : BitVec f' → ℕ) :
    BucketPolicy m (ChoiceTag f') where
  altBucket := offsetAltBucket m hm offset
  altTag t := ⟨t.fp, !t.choice⟩
  altBucket_invol i t := by
    cases t with
    | mk fp choice =>
      cases choice
      · exact offsetAltBucket_false_true hm offset i fp
      · exact offsetAltBucket_true_false hm offset i fp
  altTag_invol t := by
    cases t
    simp

/-- In `offsetPolicy`, the alternate bucket matches the primary bucket in `ZMod m` via
`i₂ = i₁ + offset fp` when `choice = false` and `i₁ = i₂ - offset fp` when `choice = true`. -/
theorem offsetPolicy_zmod_eq {m : ℕ} (hm : 0 < m) {f' : ℕ} (offset : BitVec f' → ℕ)
    (i : Fin m) (fp : BitVec f') :
    (((offsetPolicy m hm f' offset).altBucket i ⟨fp, false⟩).val : ZMod m) =
      (i.val : ZMod m) + (offset fp : ZMod m) ∧
    (((offsetPolicy m hm f' offset).altBucket i ⟨fp, true⟩).val : ZMod m) =
      (i.val : ZMod m) - (offset fp : ZMod m) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  constructor
  · simp only [offsetPolicy, offsetAltBucket, Bool.false_eq_true, ↓reduceIte]
    rw [ZMod.natCast_mod, Nat.cast_add]
  · simp only [offsetPolicy, offsetAltBucket, ↓reduceIte]
    have hle : offset fp % m ≤ i.val + m := by
      have := Nat.mod_lt (offset fp) hm
      omega
    rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
      add_zero, ZMod.natCast_mod]

/-- Exact collision characterization for `offsetPolicy`: two items share the same canonical
choice-tagged orbit iff they have the same primary bucket `i₁ = j₁` AND the same effective
fingerprint `fp₁ = fp₂`. -/
theorem offsetPolicy_orbit_eq_iff {m : ℕ} (hm : 0 < m) {f' : ℕ} (offset : BitVec f' → ℕ)
    (i₁ j₁ : Fin m) (fp₁ fp₂ : BitVec f') :
    (offsetPolicy m hm f' offset).entryOrbit i₁ ⟨fp₁, false⟩ =
      (offsetPolicy m hm f' offset).entryOrbit j₁ ⟨fp₂, false⟩ ↔
      i₁ = j₁ ∧ fp₁ = fp₂ := by
  rw [BucketPolicy.entryOrbit_eq_iff]
  simp [offsetPolicy]

/-- Memory over-provisioning of strict power-of-two sizing (Section 4.6.2, `main.tex:505`):
for any required bucket count `m = 2 ^ n + 1` (`n ≥ 1`), every power-of-two allocation `M = 2 ^ k`
satisfying `m ≤ M` must allocate at least `2 ^ (n + 1) = 2 * m - 2` buckets. -/
theorem powTwo_overprovisioning {n k : ℕ} (hge : 2 ^ n + 1 ≤ 2 ^ k) :
    2 ^ (n + 1) ≤ 2 ^ k ∧ 2 * (2 ^ n + 1) - 2 ≤ 2 ^ k := by
  have hlt : n < k := by
    by_contra hle
    have : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h1 : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlt
  have h2 : 2 * (2 ^ n + 1) - 2 = 2 ^ (n + 1) := by
    rw [Nat.pow_succ]
    omega
  exact ⟨h1, h2 ▸ h1⟩

end Papers.arxiv_2603_15486
