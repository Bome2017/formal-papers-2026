module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Sharif Curi Martínez, Rodrigo
   Ramele, "Renting the Cracking Machine with a Cost-and-Time Analysis of Exhaustive DES-56 Key
   Search in the Cloud", arXiv:2607.23443, https://arxiv.org/abs/2607.23443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2607_23443.Optimizations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keyspace Partitioning, Canonical Trial Keys, COA Scoring, and Early Rejection

This module formalizes:

1. **Keyspace partitioning across `W` workers** (Section 3.1, `main.tex:140-145`): disjointness,
   exact coverage of `[0, K)`, chunk cardinalities, and complete soundness/completeness of the
   `W = 37` partition of the `2^56` effective DES keyspace.
2. **Exact canonical key verification for all 15 experimental trials** (Section 3.4, Table 1, and
   Section 4.3, `main.tex:294-305, 342-358, 469-470`).
3. **Ciphertext-only attack (COA) log-frequency scoring** (Section 3.2, Eq. (1),
   `main.tex:232-254`): score bounds and threshold separation at `-4.0 * n`.
4. **Printable-ASCII early-rejection probability** (Section 3.3, `main.tex:276-280`): exact
   uniform probability `(95/256)^8` via `toOuterMeasure_uniformOfFintype_toReal`,
   numerical bounds (`0.0359% < p < 0.0360%`, `99.964% < 1 - p < 99.965%`), and geometric expected
   block count `1 ≤ E[blocks] < 1.0004` for multi-block sequential early rejection.

## Main results

* `Papers.arxiv_2607_23443.workerRange_pairwiseDisjoint`,
  `Papers.arxiv_2607_23443.workerRange_biUnion_eq_range`,
  `Papers.arxiv_2607_23443.exhaustiveSearch_complete`: exact partition and full DES coverage.
* `Papers.arxiv_2607_23443.all_15_trial_canonicalKeys`: exact bit-for-bit verification of all
  15 recovered hexadecimal keys in Table 1.
* `Papers.arxiv_2607_23443.prob_uniformBlock_printable`,
  `Papers.arxiv_2607_23443.expectedBlocksEvaluated_bounds`: exact `(95/256)^8` early-rejection
  probability and `< 1.0004` expected block count.
-/

public section

namespace Papers.arxiv_2607_23443

open Cslib.Probability.PMF

/-! ### Keyspace partitioning into `W` disjoint worker ranges (`main.tex:140-145`) -/

/-- Starting effective-key index assigned to worker `i` when partitioning `[0, K)` across `W`
workers (`main.tex:144-145`). -/
@[expose] def workerStart (K W i : ℕ) : ℕ :=
  i * (K / W)

/-- Exclusive ending effective-key index assigned to worker `i`; the last worker extends to `K`
(`main.tex:144-145`). -/
@[expose] def workerEnd (K W i : ℕ) : ℕ :=
  if i + 1 = W then K else (i + 1) * (K / W)

/-- The finite set of effective-key indices `[workerStart K W i, workerEnd K W i)` assigned to
worker `i`. -/
def workerRange (K W i : ℕ) : Finset ℕ :=
  Finset.Ico (workerStart K W i) (workerEnd K W i)

theorem mem_workerRange {K W i e : ℕ} :
    e ∈ workerRange K W i ↔ workerStart K W i ≤ e ∧ e < workerEnd K W i := by
  simp [workerRange]

theorem workerEnd_le {K W i : ℕ} (hi : i < W) : workerEnd K W i ≤ K := by
  unfold workerEnd
  split_ifs with h
  · exact le_refl K
  · calc (i + 1) * (K / W) ≤ W * (K / W) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ K := Nat.mul_div_le K W

theorem workerStart_lt_workerEnd {K W i : ℕ} (hW : 1 ≤ W) (hWK : W ≤ K) (hi : i < W) :
    workerStart K W i < workerEnd K W i := by
  have hq : 1 ≤ K / W := (Nat.le_div_iff_mul_le (by omega : 0 < W)).mpr (by omega)
  unfold workerStart workerEnd
  split_ifs with h
  · have hle : W * (K / W) ≤ K := Nat.mul_div_le K W
    have hlt : i * (K / W) < W * (K / W) := by nlinarith
    omega
  · nlinarith

/-- Distinct workers receive pairwise disjoint effective-key ranges (`main.tex:140-145`). -/
theorem workerRange_pairwiseDisjoint (K W : ℕ) :
    (↑(Finset.range W) : Set ℕ).PairwiseDisjoint (workerRange K W) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  change Disjoint (workerRange K W i) (workerRange K W j)
  rw [Finset.disjoint_left]
  intro e hei hej
  rw [mem_workerRange] at hei hej
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hne : i + 1 ≠ W := by omega
    have hend : workerEnd K W i = (i + 1) * (K / W) := by simp [workerEnd, hne]
    have hle : (i + 1) * (K / W) ≤ j * (K / W) := Nat.mul_le_mul_right _ (by omega)
    unfold workerStart at hej
    omega
  · have hne : j + 1 ≠ W := by omega
    have hend : workerEnd K W j = (j + 1) * (K / W) := by simp [workerEnd, hne]
    have hle : (j + 1) * (K / W) ≤ i * (K / W) := Nat.mul_le_mul_right _ (by omega)
    unfold workerStart at hei
    omega

/-- Every key index `e < K` belongs to at least one worker in `Finset.range W`. -/
theorem exists_worker_of_lt {K W e : ℕ} (hW : 1 ≤ W) (hWK : W ≤ K) (he : e < K) :
    ∃ i < W, e ∈ workerRange K W i := by
  have hq : 0 < K / W := Nat.div_pos hWK (by omega)
  by_cases hlast : (W - 1) * (K / W) ≤ e
  · refine ⟨W - 1, by omega, ?_⟩
    rw [mem_workerRange, workerStart, workerEnd]
    have hlast_eq : W - 1 + 1 = W := by omega
    simp [hlast_eq, hlast, he]
  · refine ⟨e / (K / W), ?_, ?_⟩
    · have : e / (K / W) < W - 1 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
      omega
    · rw [mem_workerRange, workerStart, workerEnd]
      have hdiv_lt : e / (K / W) < W - 1 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
      have hne : e / (K / W) + 1 ≠ W := by omega
      simp only [hne, ↓reduceIte]
      have hle : e / (K / W) * (K / W) ≤ e := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le e (K / W)
      have hlt : e < (e / (K / W) + 1) * (K / W) := by
        have hdm := Nat.div_add_mod e (K / W)
        have hmod := Nat.mod_lt e hq
        nlinarith
      exact ⟨hle, hlt⟩

/-- Exhaustive coverage: the union of all `W` worker ranges is exactly `[0, K)`
(`main.tex:140-145`). -/
theorem workerRange_biUnion_eq_range {K W : ℕ} (hW : 1 ≤ W) (hWK : W ≤ K) :
    (Finset.range W).biUnion (workerRange K W) = Finset.range K := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [mem_workerRange] at he
    exact lt_of_lt_of_le he.2 (workerEnd_le hi)
  · intro he
    exact exists_worker_of_lt hW hWK he

/-- Every key index `e < K` is assigned to a unique worker `i < W`. -/
theorem existsUnique_worker_of_lt {K W e : ℕ} (hW : 1 ≤ W) (hWK : W ≤ K) (he : e < K) :
    ∃! i, i < W ∧ e ∈ workerRange K W i := by
  obtain ⟨i, hi, hei⟩ := exists_worker_of_lt hW hWK he
  refine ⟨i, ⟨hi, hei⟩, ?_⟩
  rintro j ⟨hj, hej⟩
  by_contra hne
  have hdisj := workerRange_pairwiseDisjoint K W
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hi)) hne
  exact Finset.disjoint_left.mp hdisj hej hei

/-- Each non-final worker covers exactly `⌊K / W⌋` keys (`main.tex:144-145`). -/
theorem workerRange_card_lt {K W i : ℕ} (hi : i + 1 < W) :
    (workerRange K W i).card = K / W := by
  have hne : i + 1 ≠ W := by omega
  simp only [workerRange, Nat.card_Ico, workerStart, workerEnd, hne, ↓reduceIte]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

/-- The final worker covers `⌊K / W⌋ + (K mod W)` keys (`main.tex:145`). -/
theorem workerRange_card_last {K W : ℕ} (hW : 1 ≤ W) :
    (workerRange K W (W - 1)).card = K / W + K % W := by
  have hlast : W - 1 + 1 = W := by omega
  simp only [workerRange, Nat.card_Ico, workerStart, workerEnd, hlast, ↓reduceIte]
  have hdm : W * (K / W) + K % W = K := Nat.div_add_mod K W
  have hsplit : (W - 1) * (K / W) + (K / W + K % W) = K := by
    calc (W - 1) * (K / W) + (K / W + K % W)
        = ((W - 1) * (K / W) + 1 * (K / W)) + K % W := by omega
      _ = (W - 1 + 1) * (K / W) + K % W := by rw [← Nat.add_mul]
      _ = W * (K / W) + K % W := by rw [hlast]
      _ = K := hdm
  exact Nat.sub_eq_of_eq_add' hsplit.symm

/-! ### AWS `W = 37` partition of the `2^56` DES keyspace (`main.tex:144-145`) -/

/-- Effective DES-56 keyspace size `2 ^ 56`. -/
@[expose] def desKeyspaceSize : ℕ := 2 ^ 56

/-- Number of AWS EC2 `c6i.2xlarge` worker instances in the paper (`main.tex:68, 144`). -/
@[expose] def awsWorkerCount : ℕ := 37

/-- Per-worker keyspace chunk `δ = ⌊2^56 / 37⌋` (`main.tex:144-145`). -/
@[expose] def awsWorkerChunk : ℕ := desKeyspaceSize / awsWorkerCount

theorem awsWorkerChunk_eq : awsWorkerChunk = 1947502541565619 := by decide

theorem awsWorkerRem_eq : desKeyspaceSize % awsWorkerCount = 33 := by decide

/-- Verifies `δ ≈ 1.95 × 10^15` keys per worker (`main.tex:145`). -/
theorem awsWorkerChunk_approx :
    (1947 : ℝ) * 10 ^ 12 < (awsWorkerChunk : ℝ) ∧ (awsWorkerChunk : ℝ) < 1948 * 10 ^ 12 := by
  rw [awsWorkerChunk_eq]
  norm_num

/-- End-to-end soundness and completeness of the 37-worker AWS exhaustive search over canonical
56-bit DES keys (`main.tex:140-145, 467-471`): for every 64-bit DES key `k`, there is a unique
worker `i : Fin 37` and unique effective key index `e` in worker `i`'s range whose canonical 64-bit
key encrypts and decrypts identically to `k`. -/
theorem exhaustiveSearch_complete (k : BitVec 64) :
    ∃! i : Fin awsWorkerCount,
      (stripParity k).toNat ∈ workerRange desKeyspaceSize awsWorkerCount i.val ∧
      (∀ m, desEncrypt (canonicalKey (BitVec.ofNat 56 (stripParity k).toNat)) m =
        desEncrypt k m) ∧
      (∀ c, desDecrypt (canonicalKey (BitVec.ofNat 56 (stripParity k).toNat)) c =
        desDecrypt k c) := by
  have he_lt : (stripParity k).toNat < desKeyspaceSize := (stripParity k).isLt
  obtain ⟨i, ⟨hi, hmem⟩, huniq⟩ :=
    existsUnique_worker_of_lt (K := desKeyspaceSize) (W := awsWorkerCount)
      (by decide) (by decide) he_lt
  have hofNat : BitVec.ofNat 56 (stripParity k).toNat = stripParity k := by
    simp
  refine ⟨⟨i, hi⟩, ⟨hmem, fun m => ?_, fun c => ?_⟩, ?_⟩
  · rw [hofNat]
    exact desEncrypt_canonicalKey_stripParity k m
  · rw [hofNat]
    exact desDecrypt_canonicalKey_stripParity k c
  · rintro ⟨j, hj⟩ ⟨hmemj, _, _⟩
    exact Fin.ext (huniq j ⟨hj, hmemj⟩)

/-! ### Exact verification of all 15 recovered keys in Table 1 (`main.tex:294-305, 342-358, 469`) -/

/-- Effective 56-bit key constructed as `k_start^(w) + δ = w * ⌊2^56 / 37⌋ + δ`
(`main.tex:297`). -/
@[expose] def trialEffectiveKey (workerIdx offset : ℕ) : BitVec 56 :=
  BitVec.ofNat 56 (workerStart desKeyspaceSize awsWorkerCount workerIdx + offset)

/-- Canonical 64-bit DES key (zeroed parity bits) for a given worker index and offset. -/
@[expose] def trialCanonicalKey (workerIdx offset : ℕ) : BitVec 64 :=
  canonicalKey (trialEffectiveKey workerIdx offset)

/-- Fast bit-level arithmetic form of `canonicalKey` for kernel verification of Table 1 keys. -/
private def canonicalKeyNat (e : ℕ) : ℕ :=
  ((((e >>> 49) &&& 0x7F) <<< 57) |||
   (((e >>> 42) &&& 0x7F) <<< 49) |||
   (((e >>> 35) &&& 0x7F) <<< 41) |||
   (((e >>> 28) &&& 0x7F) <<< 33) |||
   (((e >>> 21) &&& 0x7F) <<< 25) |||
   (((e >>> 14) &&& 0x7F) <<< 17) |||
   (((e >>> 7) &&& 0x7F) <<< 9) |||
   ((e &&& 0x7F) <<< 1))

private theorem testBit_127 (k : ℕ) : (127 : ℕ).testBit k = decide (k < 7) := by
  by_cases hk : k < 7
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hpow : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    have hfalse : (127 : ℕ).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 127 < 2 ^ 7) hpow)
    simp [hfalse, hk]

private theorem canonicalKey_eq_nat (e : BitVec 56) :
    canonicalKey e = BitVec.ofNat 64 (canonicalKeyNat e.toNat) := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [getMsbD_canonicalKey e hi]
  rw [BitVec.getMsbD_eq_getLsbD (x := BitVec.ofNat 64 (canonicalKeyNat e.toNat)),
    BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, canonicalKeyNat, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, testBit_127]
  have hbi : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  have hmi : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
      i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
  have hdecomp : i = 8 * (i / 8) + i % 8 := by omega
  rcases hbi with hb | hb | hb | hb | hb | hb | hb | hb <;>
    rcases hmi with hm | hm | hm | hm | hm | hm | hm | hm <;>
    (have hi_val : i = 8 * (i / 8) + i % 8 := hdecomp
     rw [hb, hm] at hi_val
     subst hi_val
     simp [BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat])

/-- Table 1, Trial 1 (`main.tex:342, 469-470`): worker 0, offset `10^6`, canonical key
`0x00000000007a0880`. -/
theorem trial1_canonicalKey :
    trialCanonicalKey 0 (10 ^ 6) = 0x00000000007a0880#64 := by
  rw [trialCanonicalKey, canonicalKey_eq_nat]; decide

/-- Exact bit-for-bit verification of all 15 recovered keys in Table 1 (`main.tex:294-305,
342-358`): Group A (trials 1--10, workers `0, 4, ..., 36`) and Group B (trials 11--15, workers
`2, 10, 18, 26, 34`), together with worker-range membership. -/
theorem all_15_trial_canonicalKeys :
    trialCanonicalKey 0 1000000 = 0x00000000007a0880#64 ∧
    trialCanonicalKey 4 5000000 = 0x1ad63e2250701818#64 ∧
    trialCanonicalKey 8 10000000 = 0x36ac7c44a0e03030#64 ∧
    trialCanonicalKey 12 20000000 = 0x5282ba66f6b274c8#64 ∧
    trialCanonicalKey 16 30000000 = 0x6e58f88a4c84ba60#64 ∧
    trialCanonicalKey 20 50000000 = 0x8a3036acac1c58f8#64 ∧
    trialCanonicalKey 24 70000000 = 0xa60674d00ab2f890#64 ∧
    trialCanonicalKey 28 80000000 = 0xc0dcb2f260863e28#64 ∧
    trialCanonicalKey 32 90000000 = 0xdcb2f214b65882c0#64 ∧
    trialCanonicalKey 36 100000000 = 0xf88a30380c2ac858#64 ∧
    trialCanonicalKey 2 1000000000 = 0x0cea9e985edc9ccc#64 ∧
    trialCanonicalKey 10 3000000000 = 0x44981aec6aa4c2fc#64 ∧
    trialCanonicalKey 18 5000000000 = 0x7c449840766cea2c#64 ∧
    trialCanonicalKey 26 10000000000 = 0xb2f214aaaeb8885c#64 ∧
    trialCanonicalKey 34 15000000000 = 0xea9e9214e804268c#64 := by
  simp only [trialCanonicalKey, canonicalKey_eq_nat]
  decide

/-! ### Printable ASCII filter and COA log-frequency scoring (`main.tex:232-254, 276-280`) -/

/-- Printable ASCII predicate `[0x20, 0x7E]` (`main.tex:277`). -/
@[expose] def isPrintableAscii (b : BitVec 8) : Bool :=
  0x20#8 ≤ b && b ≤ 0x7E#8

/-- Exactly 95 of the 256 byte values lie in the printable ASCII range `[0x20, 0x7E]`
(`main.tex:277`). -/
theorem card_printableAscii :
    (Finset.univ.filter fun b : BitVec 8 => isPrintableAscii b = true).card = 95 := by
  have heq : (Finset.univ.filter fun b : BitVec 8 => isPrintableAscii b = true).card =
      (Finset.Icc 32 126).card := by
    refine Finset.card_bij (fun b _ => b.toNat) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPrintableAscii,
        Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def] at hb
      simp only [Finset.mem_Icc]
      exact ⟨hb.1, hb.2⟩
    · intro a _ b _ hab
      exact BitVec.eq_of_toNat_eq hab
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      refine ⟨BitVec.ofNat 8 n, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPrintableAscii,
          Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]
        have hmod : n % 2 ^ 8 = n := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        constructor <;> simp <;> omega
      · simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
  rw [heq, Nat.card_Icc]

/-- Extract the 8 bytes of a 64-bit DES block (big-endian). -/
@[expose] def blockBytes (blk : BitVec 64) : Fin 8 → BitVec 8 :=
  fun k => extractByte (B := 8) k blk

/-- Reassemble 8 big-endian bytes into a 64-bit DES block. -/
@[expose] def ofBlockBytes (bytes : Fin 8 → BitVec 8) : BitVec 64 :=
  ofMsbFn fun i => (bytes ⟨i.val / 8, by omega⟩).getMsbD (i.val % 8)

/-- Bijection between 64-bit blocks and 8-tuples of bytes. -/
def blockBytesEquiv : BitVec 64 ≃ (Fin 8 → BitVec 8) where
  toFun := blockBytes
  invFun := ofBlockBytes
  left_inv blk := by
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    have hmod : i % 8 < 8 := Nat.mod_lt i (by omega)
    have hrec : 8 * (i / 8) + i % 8 = i := by omega
    simp only [ofBlockBytes, blockBytes, getMsbD_ofMsbFn, hi, ↓reduceDIte]
    rw [getMsbD_extractByte (B := 8) ⟨i / 8, by omega⟩ blk hmod, hrec]
  right_inv bytes := by
    funext k
    apply BitVec.eq_of_getMsbD_eq
    intro j hj
    have hlt : 8 * k.val + j < 64 := by omega
    have hdiv : (8 * k.val + j) / 8 = k.val := by omega
    have hmod : (8 * k.val + j) % 8 = j := by omega
    simp only [blockBytes, ofBlockBytes]
    rw [getMsbD_extractByte k _ hj, getMsbD_ofMsbFn]
    simp only [hlt, ↓reduceDIte, hdiv, hmod]

/-- Predicate testing whether all 8 bytes of a decrypted 64-bit DES block are printable ASCII
(`main.tex:276-278`). -/
@[expose] def blockIsPrintable (blk : BitVec 64) : Bool :=
  (List.finRange 8).all fun k => isPrintableAscii (blockBytes blk k)

theorem blockIsPrintable_eq_true_iff (blk : BitVec 64) :
    blockIsPrintable blk = true ↔ ∀ k : Fin 8, isPrintableAscii (blockBytes blk k) = true := by
  simp [blockIsPrintable, List.all_eq_true]

/-- Ciphertext-only attack (COA) log-frequency score `score(k) = ∑_{b ∈ dec(k)} w(b)`
(Eq. (1), `main.tex:246-249`). -/
def coaScore (w : BitVec 8 → ℝ) (bytes : List (BitVec 8)) : ℝ :=
  (bytes.map w).sum

/-- Early-exit COA score threshold `-4.0 × n_bytes` (`main.tex:252-253`). -/
def earlyExitThreshold (n : ℕ) : ℝ :=
  (-4 : ℝ) * (n : ℝ)

theorem coaScore_bounds_of_printable (w : BitVec 8 → ℝ) (bytes : List (BitVec 8))
    (hw : ∀ b ∈ bytes, (-6.2 : ℝ) ≤ w b ∧ w b ≤ -2.0) :
    (-6.2 : ℝ) * (bytes.length : ℝ) ≤ coaScore w bytes ∧
      coaScore w bytes ≤ (-2.0 : ℝ) * (bytes.length : ℝ) := by
  induction bytes with
  | nil => simp [coaScore]
  | cons b rest ih =>
    have hb := hw b (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hw x (List.mem_cons_of_mem b hx))
    simp only [coaScore, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at hrest ⊢
    constructor <;> linarith

/-- Separation of legitimate Spanish text from the `-4.0 × n` early-exit threshold
(`main.tex:251-253`): if the mean per-byte log-frequency score is at least `-3.5`, the total score
strictly exceeds `-4.0 × n` by at least `0.5 × n`. -/
theorem coaScore_gt_threshold_of_spanish (w : BitVec 8 → ℝ) (bytes : List (BitVec 8))
    (hne : 0 < bytes.length) (hmean : (-3.5 : ℝ) ≤ coaScore w bytes / (bytes.length : ℝ)) :
    earlyExitThreshold bytes.length < coaScore w bytes := by
  have hpos : (0 : ℝ) < (bytes.length : ℝ) := Nat.cast_pos.mpr hne
  have hmul : (-3.5 : ℝ) * (bytes.length : ℝ) ≤ coaScore w bytes :=
    (le_div_iff₀ hpos).mp hmean
  unfold earlyExitThreshold
  linarith

/-- Separation of random printable-ASCII false positives from the `-4.0 × n` threshold
(`main.tex:251-253`): if the mean per-byte log-frequency score is at most `-4.7`, the total score
falls strictly below `-4.0 × n`. -/
theorem coaScore_lt_threshold_of_random (w : BitVec 8 → ℝ) (bytes : List (BitVec 8))
    (hne : 0 < bytes.length) (hmean : coaScore w bytes / (bytes.length : ℝ) ≤ (-4.7 : ℝ)) :
    coaScore w bytes < earlyExitThreshold bytes.length := by
  have hpos : (0 : ℝ) < (bytes.length : ℝ) := Nat.cast_pos.mpr hne
  have hmul : coaScore w bytes ≤ (-4.7 : ℝ) * (bytes.length : ℝ) :=
    (div_le_iff₀ hpos).mp hmean
  unfold earlyExitThreshold
  linarith

/-- Single-block `-100` penalty rejection (`main.tex:244-252`): an 8-byte block containing at least
one non-printable byte (weight `-100`) and remaining bytes with weights `≤ -2.0` scores at most
`-114`, strictly below the single-block threshold `-32`. -/
theorem coaScore_singleBlock_nonPrintable_lt_threshold (w : BitVec 8 → ℝ)
    (bytes : List (BitVec 8)) (hlen : bytes.length = 8)
    (hupper : ∀ b ∈ bytes, w b ≤ (-2.0 : ℝ))
    (hbad : ∃ b ∈ bytes, w b = (-100 : ℝ)) :
    coaScore w bytes ≤ (-114 : ℝ) ∧ coaScore w bytes < earlyExitThreshold 8 := by
  obtain ⟨b, hb_mem, hb_val⟩ := hbad
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb_mem
  have hsum_le : ∀ l : List (BitVec 8), (∀ x ∈ l, w x ≤ (-2.0 : ℝ)) →
      (l.map w).sum ≤ (-2.0 : ℝ) * (l.length : ℝ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha := hl a (List.mem_cons_self ..)
      have ht := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have h1 := hsum_le l₁ (fun x hx => hupper x (by simp [hx]))
  have h2 := hsum_le l₂ (fun x hx => hupper x (by simp [hx]))
  have hlen' : l₁.length + l₂.length = 7 := by
    simp only [List.length_append, List.length_cons] at hlen
    omega
  have hcast : (l₁.length : ℝ) + (l₂.length : ℝ) = 7 := by exact_mod_cast hlen'
  have hscore : coaScore w (l₁ ++ b :: l₂) = (l₁.map w).sum + w b + (l₂.map w).sum := by
    simp [coaScore, List.map_append, List.sum_append]
    ring
  have hle114 : coaScore w (l₁ ++ b :: l₂) ≤ -114 := by
    rw [hscore, hb_val]
    linarith
  refine ⟨hle114, ?_⟩
  unfold earlyExitThreshold
  norm_num
  linarith

/-! ### Exact early-rejection probability `(95/256)^8` (`main.tex:276-280`) -/

/-- Predicate testing whether all 8 bytes of an 8-byte block are printable ASCII `[0x20, 0x7E]`. -/
@[expose] def bytesArePrintable (bytes : Fin 8 → BitVec 8) : Bool :=
  (List.finRange 8).all fun k => isPrintableAscii (bytes k)

theorem blockIsPrintable_eq_bytesArePrintable (blk : BitVec 64) :
    blockIsPrintable blk = bytesArePrintable (blockBytesEquiv blk) := by
  rfl

theorem bytesArePrintable_eq_true_iff (bytes : Fin 8 → BitVec 8) :
    bytesArePrintable bytes = true ↔ ∀ k : Fin 8, isPrintableAscii (bytes k) = true := by
  simp [bytesArePrintable, List.all_eq_true]

/-- Under the uniform distribution on 8-byte decrypted blocks
(`uniformOfFintype (Fin 8 → BitVec 8)`, equivalent to `BitVec 64` via `blockBytesEquiv`), the
probability that all 8 bytes fall in printable ASCII `[0x20, 0x7E]` is exactly `(95/256)^8`
(`main.tex:276-278`). -/
theorem prob_uniformBlock_printable :
    ((uniformOfFintype (Fin 8 → BitVec 8)).toOuterMeasure
      {bytes : Fin 8 → BitVec 8 | bytesArePrintable bytes = true}).toReal = (95 / 256 : ℝ) ^ 8 := by
  rw [toOuterMeasure_uniformOfFintype_toReal]
  let P : Finset (BitVec 8) := Finset.univ.filter fun b : BitVec 8 => isPrintableAscii b = true
  have hfilt :
      (Finset.univ.filter fun bytes : Fin 8 → BitVec 8 =>
        bytes ∈ {bytes : Fin 8 → BitVec 8 | bytesArePrintable bytes = true}) =
      Fintype.piFinset fun _ : Fin 8 => P := by
    ext bytes
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      bytesArePrintable_eq_true_iff, Fintype.mem_piFinset, P]
  have hcard_filt :
      (Finset.univ.filter fun bytes : Fin 8 → BitVec 8 =>
        bytes ∈ {bytes : Fin 8 → BitVec 8 | bytesArePrintable bytes = true}).card = 95 ^ 8 := by
    rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg (· ^ 8) card_printableAscii
  have hcard_all : Fintype.card (Fin 8 → BitVec 8) = 256 ^ 8 := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h8 : Fintype.card (BitVec 8) = 256 := by
      rw [Fintype.card_congr Cslib.BitString.equivBitVec.symm, Cslib.BitString.card]
      norm_num
    rw [h8]
  rw [hcard_filt, hcard_all, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, div_pow]

/-- Numerical verification of `(95/256)^8 ≈ 0.036%` (`main.tex:277`). -/
theorem prob_uniformBlock_printable_bounds :
    (359 : ℝ) / 1000000 < (95 / 256 : ℝ) ^ 8 ∧ (95 / 256 : ℝ) ^ 8 < (360 : ℝ) / 1000000 := by
  constructor <;> norm_num

/-- Numerical verification of the `99.96%` single-block rejection probability (`main.tex:278`). -/
theorem prob_uniformBlock_rejected_bounds :
    (99964 : ℝ) / 100000 < 1 - (95 / 256 : ℝ) ^ 8 ∧
      1 - (95 / 256 : ℝ) ^ 8 < (99965 : ℝ) / 100000 := by
  constructor <;> norm_num

/-- Expected number of DES blocks evaluated per random candidate key when sequentially testing `N`
independent uniform ciphertext blocks with early rejection at pass probability `p`
(`main.tex:278-280`): `∑_{j=0}^{N-1} p^j`. -/
def expectedBlocksEvaluated (p : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, p ^ j

theorem expectedBlocksEvaluated_eq {p : ℝ} (hp : p ≠ 1) (N : ℕ) :
    expectedBlocksEvaluated p N = (1 - p ^ N) / (1 - p) := by
  unfold expectedBlocksEvaluated
  have := geom_sum_eq hp N
  rw [this]
  have h1 : p - 1 = -(1 - p) := by ring
  have h2 : p ^ N - 1 = -(1 - p ^ N) := by ring
  rw [h1, h2, neg_div_neg_eq]

/-- Effective per-key block count under early rejection (`main.tex:278-280`): for any block count
`N ≥ 1` (and in particular `N = 10`), the expected number of decrypted blocks per random key is
strictly less than `1.0004`, confirming `≈ 1×` one block rather than `10×`. -/
theorem expectedBlocksEvaluated_bounds {N : ℕ} (hN : 1 ≤ N) :
    (1 : ℝ) ≤ expectedBlocksEvaluated ((95 / 256 : ℝ) ^ 8) N ∧
      expectedBlocksEvaluated ((95 / 256 : ℝ) ^ 8) N < 1 + 4 / 10000 := by
  have hp_pos : (0 : ℝ) < (95 / 256 : ℝ) ^ 8 := by positivity
  have hp_le1 : (95 / 256 : ℝ) ^ 8 ≤ 1 := by norm_num
  have hp_ne1 : (95 / 256 : ℝ) ^ 8 ≠ 1 := by norm_num
  have h1mp : (0 : ℝ) < 1 - (95 / 256 : ℝ) ^ 8 := by norm_num
  have hbound : (1 : ℝ) < (1 + 4 / 10000 : ℝ) * (1 - (95 / 256 : ℝ) ^ 8) := by norm_num
  rw [expectedBlocksEvaluated_eq hp_ne1]
  have hpN_pos : (0 : ℝ) < ((95 / 256 : ℝ) ^ 8) ^ N := pow_pos hp_pos N
  have hpN_le : ((95 / 256 : ℝ) ^ 8) ^ N ≤ (95 / 256 : ℝ) ^ 8 := by
    calc ((95 / 256 : ℝ) ^ 8) ^ N ≤ ((95 / 256 : ℝ) ^ 8) ^ 1 :=
          pow_le_pow_of_le_one (le_of_lt hp_pos) hp_le1 hN
      _ = (95 / 256 : ℝ) ^ 8 := pow_one _
  constructor
  · rw [le_div_iff₀ h1mp]
    linarith
  · rw [div_lt_iff₀ h1mp]
    linarith

/-- Non-vacuity witness on genuine 80-byte (10-block) inputs showing that both Spanish-text passing
and random-printable rejection hypotheses are concretely inhabited (`main.tex:251-253`). -/
theorem coaScore_separation_nonvacuity :
    ∃ (w : BitVec 8 → ℝ) (spanish random : List (BitVec 8)),
      spanish.length = 80 ∧ random.length = 80 ∧
      earlyExitThreshold spanish.length < coaScore w spanish ∧
      coaScore w random < earlyExitThreshold random.length := by
  let w : BitVec 8 → ℝ := fun b => if b = 0x65#8 then -2.5 else -5.0
  refine ⟨w, List.replicate 80 0x65#8, List.replicate 80 0x7A#8, by simp, by simp, ?_, ?_⟩
  · apply coaScore_gt_threshold_of_spanish w (List.replicate 80 0x65#8) (by simp)
    simp [coaScore, w]
    norm_num
  · apply coaScore_lt_threshold_of_random w (List.replicate 80 0x7A#8) (by simp)
    simp [coaScore, w]
    norm_num

end Papers.arxiv_2607_23443
