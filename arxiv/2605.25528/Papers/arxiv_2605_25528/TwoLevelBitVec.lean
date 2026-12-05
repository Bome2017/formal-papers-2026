module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishant Garg, "Engineering Practical
   Succinct Bit Vectors: A Space-Time Pareto Analysis on Apple Silicon ARM64 Cores",
   arXiv:2605.25528, https://arxiv.org/abs/2605.25528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2605_25528.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Two-Level Succinct Bit Vectors: `BlockBitVec` and `FastBitVec`

Formalization of the two uncompressed two-level rank/select structures from Section 3.1,
Section 3.2, Section 3.4, and Section 5.3 of Ishant Garg, *"Engineering Practical Succinct Bit
Vectors: A Space-Time Pareto Analysis on Apple Silicon ARM64 Cores"* (`arXiv:2605.25528`).

## Main definitions

* `Papers.arxiv_2605_25528.TwoLevelIndex`: generic `(S, B)` two-level superblock/block rank
  directory with 64-bit machine-word popcount scanning.
* `Papers.arxiv_2605_25528.BlockBitVec`: classic baseline with `S = 2048`-bit superblocks,
  `B = 512`-bit blocks, and global binary-search select (§3.1).
* `Papers.arxiv_2605_25528.SelectSampler`: coarse-grained power-of-two (`R = 256`) select
  sampling directory (§3.2).
* `Papers.arxiv_2605_25528.FastBitVec`: asymmetric `S = 4096` / `B = 256` structure equipped
  with coarse-grained `select₁` and `select₀` samplers (§3.2, §3.4).

## Main results

* `Papers.arxiv_2605_25528.TwoLevelIndex.queryRank1_build`: exact `rank₁` correctness for any
  divisible `(S, B)` layout using 64-bit word popcount scans.
* `Papers.arxiv_2605_25528.blockBitVec_overhead`: Equation (1),
  `64 / 2048 + 16 / 512 = 0.0625` (`6.25%`).
* `Papers.arxiv_2605_25528.fastBitVec_overhead`: Equation (2),
  `64 / 4096 + 16 / 256 = 0.078125` (`7.8125%`).
* `Papers.arxiv_2605_25528.blockBitVec_fullWords_le_seven` and
  `Papers.arxiv_2605_25528.fastBitVec_fullWords_le_three`: 64-bit word scan bounds (§3.2).
* `Papers.arxiv_2605_25528.FastBitVec.select1_window`: Equation (3), exact bracketing of
  `select₁(B, j)` by `samples[j >>> 8]` and `samples[(j >>> 8) + 1]`.
* `Papers.arxiv_2605_25528.BlockBitVec.rank1_build`, `BlockBitVec.rank0_build`,
  `BlockBitVec.select1_build`, `BlockBitVec.select0_build`, `FastBitVec.rank1_build`,
  `FastBitVec.rank0_build`, `FastBitVec.select1_build`, `FastBitVec.select0_build`: full query
  correctness for both structures.
-/

public section

namespace Papers.arxiv_2605_25528

open Cslib
open Cslib.DataStructure.Dictionary.KickTree

/-! ### Constants and Space Overhead Formulas -/

/-- Number of blocks of size `BSize` covering `N` bits (ceiling division `(N + BSize - 1) / BSize`
for `BSize > 0`). -/
def numBlocks (N BSize : ℕ) : ℕ :=
  (N + BSize - 1) / BSize

/-- Explicit formula for `numBlocks`. -/
theorem numBlocks_eq (N BSize : ℕ) : numBlocks N BSize = (N + BSize - 1) / BSize := by
  rfl

/-- Machine word width in bits (`64`-bit ARM64 words, `main.tex:75, 93`). -/
def wordBits : ℕ := 64

/-- Superblock size of `BlockBitVec`: `S = 2048` bits (`main.tex:74`). -/
def blockSuperblockSize : ℕ := 2048

/-- Block size of `BlockBitVec`: `B = 512` bits (`main.tex:74`). -/
def blockBlockSize : ℕ := 512

/-- Superblock size of `FastBitVec`: `S = 4096` bits (`main.tex:84`). -/
def fastSuperblockSize : ℕ := 4096

/-- Block size of `FastBitVec`: `B = 256` bits (`main.tex:85`). -/
def fastBlockSize : ℕ := 256

/-- Select sampling rate `R = 256` (`2^8`, `main.tex:95`). -/
def selectSampleRate : ℕ := 256

/-- Value of `selectSampleRate`. -/
theorem selectSampleRate_eq : selectSampleRate = 256 := by rfl

/-- Positivity of `selectSampleRate`. -/
theorem selectSampleRate_pos : 0 < selectSampleRate := by decide

/-- Bit-shift corresponding to division by `R = 256` (`j >>> 8`, `main.tex:95-97`). -/
def selectSampleShift : ℕ := 8

/-- Index space overhead in bits per element for a two-level `(S, BSize)` directory with 64-bit
superblock entries and 16-bit block relative offsets (`main.tex:78, 90`). -/
noncomputable def twoLevelOverhead (S BSize : ℕ) : ℝ :=
  (64 : ℝ) / (S : ℝ) + (16 : ℝ) / (BSize : ℝ)

/-- **Equation (1)** (`main.tex:78`): `BlockBitVec` rank index overhead equals
`64 / 2048 + 16 / 512 = 0.03125 + 0.03125 = 0.0625` bits per element (`6.25%`). -/
theorem blockBitVec_overhead :
    twoLevelOverhead blockSuperblockSize blockBlockSize = 1 / 16 := by
  unfold twoLevelOverhead blockSuperblockSize blockBlockSize
  norm_num

/-- **Equation (1)** component breakdown (`main.tex:78`): both the superblock and block levels of
`BlockBitVec` contribute exactly `0.03125` bits per element. -/
theorem blockBitVec_overhead_components :
    (64 : ℝ) / (blockSuperblockSize : ℝ) = 0.03125 ∧
      (16 : ℝ) / (blockBlockSize : ℝ) = 0.03125 ∧
      twoLevelOverhead blockSuperblockSize blockBlockSize = 0.0625 := by
  unfold twoLevelOverhead blockSuperblockSize blockBlockSize
  norm_num

/-- **Equation (2)** (`main.tex:90`): `FastBitVec` rank index overhead equals
`64 / 4096 + 16 / 256 = 0.015625 + 0.0625 = 0.078125` bits per element (`7.8125%`). -/
theorem fastBitVec_overhead :
    twoLevelOverhead fastSuperblockSize fastBlockSize = 5 / 64 := by
  unfold twoLevelOverhead fastSuperblockSize fastBlockSize
  norm_num

/-- **Equation (2)** component breakdown (`main.tex:90`): `FastBitVec` superblocks contribute
`0.015625` bpe and blocks contribute `0.0625` bpe, totaling `0.078125` bpe. -/
theorem fastBitVec_overhead_components :
    (64 : ℝ) / (fastSuperblockSize : ℝ) = 0.015625 ∧
      (16 : ℝ) / (fastBlockSize : ℝ) = 0.0625 ∧
      twoLevelOverhead fastSuperblockSize fastBlockSize = 0.078125 := by
  unfold twoLevelOverhead fastSuperblockSize fastBlockSize
  norm_num

/-- Total space footprints at 50% density (Table 4, `main.tex:280, 282`): `BlockBitVec` uses
`1.0625` bpe (`≈ 1.063`) and `FastBitVec` with 32-bit select samples at rate `256` uses
`1.140625` bpe (`≈ 1.141`). -/
theorem uncompressed_total_footprint_half_density :
    (1 : ℝ) + twoLevelOverhead blockSuperblockSize blockBlockSize = 1.0625 ∧
      (1 : ℝ) + twoLevelOverhead fastSuperblockSize fastBlockSize +
        ((32 : ℝ) / (selectSampleRate : ℝ)) * (1 / 2 : ℝ) = 1.140625 := by
  unfold twoLevelOverhead blockSuperblockSize blockBlockSize fastSuperblockSize fastBlockSize
    selectSampleRate
  norm_num

/-- Single-cycle right-shift equivalence (`main.tex:95, 301`): `j >>> 8 = j / 256` for all `j`. -/
theorem shiftRight_eight_eq_div_256 (j : ℕ) : j >>> selectSampleShift = j / selectSampleRate := by
  simp [selectSampleShift, selectSampleRate, Nat.shiftRight_eq_div_pow]

/-! ### 64-Bit Machine Word Extraction and Popcount Bridge -/

/-- Extract a 64-bit word from `B` starting at bit index `wStart`, zero-padded past `N`. -/
def extractWordBits {N : ℕ} (B : BitString N) (wStart : ℕ) : BitString wordBits :=
  fun k ↦ if h : wStart + k.val < N then B ⟨wStart + k.val, h⟩ else false

/-- Extract a 64-bit word from `B` encoded as `Fin (2 ^ 64)` for `FourRussians` popcount/rank. -/
def extractWord {N : ℕ} (B : BitString N) (wStart : ℕ) : Fin (2 ^ wordBits) :=
  BitString.equivFin wordBits (extractWordBits B wStart)

/-- `FourRussians.rank1` on an extracted 64-bit word equals `rangePopcount` on
`[wStart, wStart + r)`. -/
theorem fourRussians_rank1_extractWord {N : ℕ} (B : BitString N) (wStart : ℕ)
    (r : Fin (wordBits + 1)) :
    FourRussians.rank1 wordBits (extractWord B wStart) r =
      rangePopcount B wStart (wStart + r.val) := by
  rw [extractWord, ← rank1Prefix_eq_fourRussians (extractWordBits B wStart) r,
    rank1Prefix_eq_card_filter, rangePopcount_eq_card_filter]
  refine Finset.card_bij
    (fun k hk ↦ ⟨wStart + k.val, by
      have hk' := (Finset.mem_filter.mp hk).2.2
      unfold extractWordBits at hk'
      split_ifs at hk' with hlt
      exact hlt⟩)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_) (fun j hj ↦ ?_)
  · have ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
    unfold extractWordBits at hk2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right wStart k.val,
      Nat.add_lt_add_left hk1 wStart, ?_⟩
    split_ifs at hk2 with hlt
    exact hk2
  · have hval : wStart + k₁.val = wStart + k₂.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel hval)
  · have ⟨hj1, hj2, hj3⟩ := (Finset.mem_filter.mp hj).2
    have hlt_w : j.val - wStart < wordBits := by omega
    refine ⟨⟨j.val - wStart, hlt_w⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
      unfold extractWordBits
      dsimp only
      have hsub : wStart + (j.val - wStart) = j.val := by omega
      have hltN : wStart + (j.val - wStart) < N := by omega
      simp only [hltN, ↓reduceDIte]
      have hfin : (⟨wStart + (j.val - wStart), hltN⟩ : Fin N) = j := Fin.ext hsub
      rw [hfin]
      exact hj3
    · exact Fin.ext (by dsimp only; omega)

/-- `FourRussians.popcount` on an extracted 64-bit word equals `rangePopcount` on
`[wStart, wStart + 64)`. -/
theorem fourRussians_popcount_extractWord {N : ℕ} (B : BitString N) (wStart : ℕ) :
    FourRussians.popcount wordBits (extractWord B wStart) =
      rangePopcount B wStart (wStart + wordBits) := by
  rw [← FourRussians.rank1_eq_popcount]
  exact fourRussians_rank1_extractWord B wStart ⟨wordBits, Nat.lt_succ_self _⟩

/-- Summing 64-bit word popcounts over `k` consecutive words starting at `base` equals
`rangePopcount B base (base + k * 64)`. -/
theorem sum_popcount_extractWord {N : ℕ} (B : BitString N) (base k : ℕ) :
    (∑ t ∈ Finset.range k,
        FourRussians.popcount wordBits (extractWord B (base + t * wordBits))) =
      rangePopcount B base (base + k * wordBits) := by
  induction k with
  | zero =>
    simp [rangePopcount_of_ge]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, fourRussians_popcount_extractWord,
      ← rangePopcount_add B (by omega) (by omega), Nat.succ_mul, Nat.add_assoc]

/-! ### Generic Two-Level Index (`S`-bit Superblocks, `BSize`-bit Blocks) -/

/-- Helper bound: `i / BSize < numBlocks N BSize` whenever `i < N` and `0 < BSize`. -/
theorem div_lt_numBlocks {N BSize i : ℕ} (hi : i < N) (hB : 0 < BSize) :
    i / BSize < numBlocks N BSize := by
  unfold numBlocks
  exact (Nat.div_lt_iff_lt_mul hB).mpr (by
    have : i / BSize * BSize ≤ i := Nat.div_mul_le_self i BSize
    have hdm : (N + BSize - 1) / BSize * BSize + (N + BSize - 1) % BSize = N + BSize - 1 := by
      simpa [Nat.mul_comm] using Nat.div_add_mod (N + BSize - 1) BSize
    have hmod : (N + BSize - 1) % BSize < BSize := Nat.mod_lt _ hB
    omega)

/-- Generic two-level rank index dividing an `N`-bit vector into superblocks of size `S` and
blocks of size `BSize`. -/
@[ext]
structure TwoLevelIndex (S BSize N : ℕ) where
  /-- Underlying raw bit vector `B[0 .. N-1]`. -/
  bits : BitString N
  /-- Cumulative 1-bit rank at the start of each `S`-bit superblock (`uint64_t` in C++). -/
  superblockRank : Fin (numBlocks N S) → ℕ
  /-- Relative 1-bit rank from the enclosing superblock start to each `BSize`-bit block start
  (`uint16_t` in C++). -/
  blockRelRank : Fin (numBlocks N BSize) → ℕ

namespace TwoLevelIndex

/-- Construct the two-level rank index for `bits` with superblock size `S` and block size
`BSize`. -/
def build (S BSize : ℕ) {N : ℕ} (bits : BitString N) : TwoLevelIndex S BSize N where
  bits := bits
  superblockRank s := rank1Prefix bits (s.val * S)
  blockRelRank b :=
    let bStart := b.val * BSize
    let sbStart := (bStart / S) * S
    rangePopcount bits sbStart bStart

/-- Number of full 64-bit words preceding bit `i` within its `BSize`-bit block. -/
def fullWordsInBlock (BSize : ℕ) (i : ℕ) : ℕ :=
  (i % BSize) / wordBits

/-- Execute a two-level `rank₁` query at position `i : Fin N` by summing:
1. the enclosing superblock cumulative rank,
2. the enclosing block relative rank,
3. the popcounts of all preceding full 64-bit words inside the block, and
4. the prefix rank inside the target 64-bit word. -/
def queryRank1 {S BSize N : ℕ} (idx : TwoLevelIndex S BSize N) (hS : 0 < S) (hB : 0 < BSize)
    (i : Fin N) : ℕ :=
  let sbIdx : Fin (numBlocks N S) := ⟨i.val / S, div_lt_numBlocks i.isLt hS⟩
  let blkIdx : Fin (numBlocks N BSize) := ⟨i.val / BSize, div_lt_numBlocks i.isLt hB⟩
  let blkStart := (i.val / BSize) * BSize
  let fullWords := fullWordsInBlock BSize i.val
  let lastWordStart := blkStart + fullWords * wordBits
  let inWord := i.val % wordBits
  idx.superblockRank sbIdx +
    idx.blockRelRank blkIdx +
    (∑ t ∈ Finset.range fullWords,
      FourRussians.popcount wordBits (extractWord idx.bits (blkStart + t * wordBits))) +
    FourRussians.rank1 wordBits (extractWord idx.bits lastWordStart)
      ⟨inWord + 1, Nat.succ_lt_succ (Nat.mod_lt i.val (by decide : 0 < wordBits))⟩

/-- Every relative block rank stored in `build S BSize bits` is bounded by `S` (in fact `< S` when
`0 < S`), guaranteeing `uint16_t` storage without overflow whenever `S ≤ 2 ^ 16`
(`main.tex:75, 85`). -/
theorem blockRelRank_lt_superblock {S BSize N : ℕ} (hS : 0 < S) (bits : BitString N)
    (b : Fin (numBlocks N BSize)) :
    (build S BSize bits).blockRelRank b < S := by
  dsimp [build]
  have hle := rangePopcount_le bits ((b.val * BSize / S) * S) (b.val * BSize)
  have hmod : b.val * BSize % S < S := Nat.mod_lt _ hS
  have hdm : b.val * BSize / S * S + b.val * BSize % S = b.val * BSize := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (b.val * BSize) S
  omega

/-- Exactness of the two-level word-popcount `queryRank1` for any layout with `64 ∣ BSize ∣ S`. -/
theorem queryRank1_build {S BSize N : ℕ} (hS : 0 < S) (hB : 0 < BSize)
    (hBS : BSize ∣ S) (hWB : wordBits ∣ BSize) (bits : BitString N) (i : Fin N) :
    (build S BSize bits).queryRank1 hS hB i = rank1 bits i := by
  unfold queryRank1 build fullWordsInBlock
  dsimp only
  rw [sum_popcount_extractWord, fourRussians_rank1_extractWord]
  -- Show `(i / BSize) * BSize / S = i / S` using `BSize ∣ S`.
  obtain ⟨qS, hqS⟩ := hBS
  obtain ⟨qW, hqW⟩ := hWB
  have hsb_eq : (i.val / BSize * BSize) / S = i.val / S := by
    rw [hqS, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hB]
    exact Nat.div_div_eq_div_mul i.val BSize qS
  have hsb_le : i.val / S * S ≤ i.val / BSize * BSize := by
    rw [← hsb_eq]
    exact Nat.div_mul_le_self _ S
  have hword_pos :
      i.val / BSize * BSize + i.val % BSize / wordBits * wordBits + (i.val % wordBits + 1) =
        i.val + 1 := by
    have hrem : i.val % BSize % wordBits = i.val % wordBits := by
      rw [hqW, Nat.mod_mul_right_mod]
    have hdm1 : i.val / BSize * BSize + i.val % BSize = i.val := by
      simpa [Nat.mul_comm] using Nat.div_add_mod i.val BSize
    have hdm2 : i.val % BSize / wordBits * wordBits + i.val % BSize % wordBits = i.val % BSize := by
      simpa [Nat.mul_comm] using Nat.div_add_mod (i.val % BSize) wordBits
    omega
  rw [hsb_eq,
    ← rank1Prefix_eq_add_rangePopcount bits hsb_le,
    ← rank1Prefix_eq_add_rangePopcount bits (Nat.le_add_right _ _),
    ← rank1Prefix_eq_add_rangePopcount bits (Nat.le_add_right _ _),
    hword_pos, rank1_eq_rank1Prefix_succ]

/-- Number of full 64-bit words scanned inside a `BSize`-bit block is strictly below
`BSize / 64`. -/
theorem fullWordsInBlock_lt {BSize : ℕ} (hB : 0 < BSize) (hWB : wordBits ∣ BSize) (i : ℕ) :
    fullWordsInBlock BSize i < BSize / wordBits := by
  unfold fullWordsInBlock
  obtain ⟨q, hq⟩ := hWB
  have hw : 0 < wordBits := by decide
  rw [hq, Nat.mul_div_cancel_left q hw]
  have hmod : i % (wordBits * q) < q * wordBits := by
    rw [Nat.mul_comm q wordBits]
    exact Nat.mod_lt i (hq ▸ hB)
  exact (Nat.div_lt_iff_lt_mul hw).mpr hmod

end TwoLevelIndex

/-- In `BlockBitVec` (`B = 512` bits = `8` machine words), a rank query scans and popcounts at
most `7` full preceding 64-bit words (`main.tex:93, 211`). -/
theorem blockBitVec_fullWords_le_seven (i : ℕ) :
    TwoLevelIndex.fullWordsInBlock blockBlockSize i ≤ 7 := by
  have hlt := TwoLevelIndex.fullWordsInBlock_lt (BSize := blockBlockSize) (by decide)
    ⟨8, by decide⟩ i
  have hdiv : blockBlockSize / wordBits = 8 := by decide
  omega

/-- In `FastBitVec` (`B = 256` bits = `4` machine words), a rank query scans and popcounts at most
`3` full preceding 64-bit words (`main.tex:93, 213`). -/
theorem fastBitVec_fullWords_le_three (i : ℕ) :
    TwoLevelIndex.fullWordsInBlock fastBlockSize i ≤ 3 := by
  have hlt := TwoLevelIndex.fullWordsInBlock_lt (BSize := fastBlockSize) (by decide)
    ⟨4, by decide⟩ i
  have hdiv : fastBlockSize / wordBits = 4 := by decide
  omega

/-! ### `BlockBitVec` (§3.1) -/

/-- Classic two-level succinct bit vector (`S = 2048`, `B = 512`, global binary-search select;
`main.tex:73-79, 280, 333`). -/
@[ext]
structure BlockBitVec (N : ℕ) where
  /-- Underlying two-level `(2048, 512)` rank directory. -/
  index : TwoLevelIndex blockSuperblockSize blockBlockSize N

namespace BlockBitVec

/-- Build a `BlockBitVec` from raw bit string `bits`. -/
def build {N : ℕ} (bits : BitString N) : BlockBitVec N :=
  ⟨TwoLevelIndex.build blockSuperblockSize blockBlockSize bits⟩

/-- Execute `rank₁(B, i)` on `BlockBitVec`. -/
def queryRank1 {N : ℕ} (bv : BlockBitVec N) (i : Fin N) : ℕ :=
  bv.index.queryRank1 (by decide) (by decide) i

/-- Execute `rank₀(B, i)` via direct subtraction `(i + 1) - rank₁(B, i)` (Equation (7),
`main.tex:142`). -/
def queryRank0 {N : ℕ} (bv : BlockBitVec N) (i : Fin N) : ℕ :=
  (i.val + 1) - bv.queryRank1 i

/-- Total number of 1-bits computed from the index. -/
def totalOnes {N : ℕ} (bv : BlockBitVec N) : ℕ :=
  if h : 0 < N then bv.queryRank1 ⟨N - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0

/-- Total number of 0-bits computed from the index. -/
def totalZeros {N : ℕ} (bv : BlockBitVec N) : ℕ :=
  N - bv.totalOnes

/-- Execute `select₁(B, j)` via global binary search over `[0, N - 1]` (`main.tex:280, 333`). -/
def querySelect1 {N : ℕ} (bv : BlockBitVec N) (j : ℕ) : Option (Fin N) :=
  if 0 < N ∧ j < bv.totalOnes then
    let f : ℕ → ℕ := fun k ↦ if hk : k < N then bv.queryRank1 ⟨k, hk⟩ else bv.totalOnes
    let pos := lowerBound f j 0 (N - 1)
    if hpos : pos < N then some ⟨pos, hpos⟩ else none
  else
    none

/-- Execute `select₀(B, j)` via global binary search over `[0, N - 1]` on `queryRank0`. -/
def querySelect0 {N : ℕ} (bv : BlockBitVec N) (j : ℕ) : Option (Fin N) :=
  if 0 < N ∧ j < bv.totalZeros then
    let f : ℕ → ℕ := fun k ↦ if hk : k < N then bv.queryRank0 ⟨k, hk⟩ else bv.totalZeros
    let pos := lowerBound f j 0 (N - 1)
    if hpos : pos < N then some ⟨pos, hpos⟩ else none
  else
    none

/-- Relative ranks in `BlockBitVec` stay strictly below `2048 < 2 ^ 16` (`uint16_t`,
`main.tex:75`). -/
theorem blockRelRank_fits_uint16 {N : ℕ} (bits : BitString N)
    (b : Fin (numBlocks N blockBlockSize)) :
    (build bits).index.blockRelRank b < 2 ^ 16 := by
  have hlt := TwoLevelIndex.blockRelRank_lt_superblock (S := blockSuperblockSize)
    (BSize := blockBlockSize) (by decide) bits b
  have h2048 : blockSuperblockSize < 2 ^ 16 := by decide
  exact lt_trans hlt h2048

/-- Exactness of `BlockBitVec.queryRank1`. -/
theorem queryRank1_build {N : ℕ} (bits : BitString N) (i : Fin N) :
    (build bits).queryRank1 i = rank1 bits i :=
  TwoLevelIndex.queryRank1_build (by decide) (by decide) ⟨4, by decide⟩ ⟨8, by decide⟩ bits i

/-- Exactness of `BlockBitVec.queryRank0` (Equation (7), `main.tex:142`). -/
theorem queryRank0_build {N : ℕ} (bits : BitString N) (i : Fin N) :
    (build bits).queryRank0 i = rank0 bits i := by
  rw [queryRank0, queryRank1_build, rank0_eq_sub_rank1]

/-- `BlockBitVec.totalOnes` recovers `BitString.weight bits`. -/
theorem totalOnes_build {N : ℕ} (bits : BitString N) :
    (build bits).totalOnes = BitString.weight bits := by
  unfold totalOnes
  split_ifs with hN
  · rw [queryRank1_build, rank1_last_eq_weight bits hN]
  · have hzero : N = 0 := by omega
    subst hzero
    exact (BitString.weight_le_length bits |> Nat.eq_zero_of_le_zero).symm

/-- `BlockBitVec.totalZeros` recovers `N - BitString.weight bits`. -/
theorem totalZeros_build {N : ℕ} (bits : BitString N) :
    (build bits).totalZeros = N - BitString.weight bits := by
  rw [totalZeros, totalOnes_build]

/-- Exactness of `BlockBitVec.querySelect1` via global binary search. -/
theorem querySelect1_build {N : ℕ} (bits : BitString N) (j : ℕ) :
    (build bits).querySelect1 j = select1 bits j := by
  unfold querySelect1
  rw [totalOnes_build]
  by_cases hj : j < BitString.weight bits
  · have hN : 0 < N := by
      have hw := BitString.weight_le_length bits
      omega
    simp only [hN, hj, and_self, ↓reduceIte]
    set f : ℕ → ℕ :=
      fun k ↦ if hk : k < N then (build bits).queryRank1 ⟨k, hk⟩ else BitString.weight bits
    have hf_eq : ∀ (k : ℕ) (hk : k < N), f k = rank1 bits ⟨k, hk⟩ := by
      intro k hk
      simp only [f, hk, ↓reduceDIte, queryRank1_build]
    have hf_mono : Monotone f := by
      intro a b hab
      by_cases hb : b < N
      · have ha : a < N := lt_of_le_of_lt hab hb
        rw [hf_eq a ha, hf_eq b hb]
        exact rank1_mono bits hab
      · by_cases ha : a < N
        · rw [hf_eq a ha]
          simp only [f, hb, ↓reduceDIte]
          exact rank1_le_weight bits ⟨a, ha⟩
        · simp only [f, ha, hb, ↓reduceDIte, le_rfl]
    have hhi : j < f (N - 1) := by
      rw [hf_eq (N - 1) (Nat.sub_lt hN Nat.zero_lt_one), rank1_last_eq_weight bits hN]
      exact hj
    have hmem := lowerBound_mem_Icc f j 0 (N - 1) (Nat.zero_le _)
    have hpos_lt : lowerBound f j 0 (N - 1) < N := by omega
    have hspec := lowerBound_spec hf_mono j 0 (N - 1) (Nat.zero_le _) (fun k hk ↦ by omega) hhi
    simp only [hpos_lt, ↓reduceDIte]
    symm
    rw [select1_eq_some_iff_least]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [← hf_eq _ hpos_lt]
      exact hspec.1
    · rw [← hf_eq k.val k.isLt]
      exact hspec.2 k.val hk
  · have hnot : ¬ (0 < N ∧ j < BitString.weight bits) := fun h ↦ hj h.2
    simp only [hnot, ↓reduceIte]
    exact ((select1_eq_none_iff bits j).mpr (not_lt.mp hj)).symm

/-- Exactness of `BlockBitVec.querySelect0` via global binary search on `queryRank0`. -/
theorem querySelect0_build {N : ℕ} (bits : BitString N) (j : ℕ) :
    (build bits).querySelect0 j = select0 bits j := by
  unfold querySelect0
  rw [totalZeros_build]
  by_cases hj : j < N - BitString.weight bits
  · have hN : 0 < N := by omega
    simp only [hN, hj, and_self, ↓reduceIte]
    set f : ℕ → ℕ :=
      fun k ↦ if hk : k < N then (build bits).queryRank0 ⟨k, hk⟩ else N - BitString.weight bits
    have hf_eq : ∀ (k : ℕ) (hk : k < N), f k = rank0 bits ⟨k, hk⟩ := by
      intro k hk
      simp only [f, hk, ↓reduceDIte, queryRank0_build]
    have hf_mono : Monotone f := by
      intro a b hab
      by_cases hb : b < N
      · have ha : a < N := lt_of_le_of_lt hab hb
        rw [hf_eq a ha, hf_eq b hb]
        exact rank0_mono bits hab
      · by_cases ha : a < N
        · rw [hf_eq a ha]
          simp only [f, hb, ↓reduceDIte]
          rw [rank0_eq_rank1_not]
          have hw := BitString.weight_not bits
          simp only [Fintype.card_fin] at hw
          rw [← hw]
          exact rank1_le_weight (fun k ↦ !bits k) ⟨a, ha⟩
        · simp only [f, ha, hb, ↓reduceDIte, le_rfl]
    have hhi : j < f (N - 1) := by
      rw [hf_eq (N - 1) (Nat.sub_lt hN Nat.zero_lt_one), rank0_last_eq_sub_weight bits hN]
      exact hj
    have hmem := lowerBound_mem_Icc f j 0 (N - 1) (Nat.zero_le _)
    have hpos_lt : lowerBound f j 0 (N - 1) < N := by omega
    have hspec := lowerBound_spec hf_mono j 0 (N - 1) (Nat.zero_le _) (fun k hk ↦ by omega) hhi
    simp only [hpos_lt, ↓reduceDIte]
    symm
    rw [select0_eq_some_iff_least]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [← hf_eq _ hpos_lt]
      exact hspec.1
    · rw [← hf_eq k.val k.isLt]
      exact hspec.2 k.val hk
  · have hnot : ¬ (0 < N ∧ j < N - BitString.weight bits) := fun h ↦ hj h.2
    simp only [hnot, ↓reduceIte]
    exact ((select0_eq_none_iff bits j).mpr (not_lt.mp hj)).symm

/-- Global binary search step bound for `BlockBitVec` (`main.tex:333`): at most `⌈log₂ N⌉`
comparison steps. -/
theorem select_steps_le_clog {N : ℕ} (hN : 0 < N) :
    lowerBoundSteps 0 (N - 1) ≤ Nat.clog 2 N := by
  have h := lowerBoundSteps_le_clog 0 (N - 1) (Nat.zero_le _)
  have hsub : N - 1 - 0 + 1 = N := by omega
  rwa [hsub] at h

end BlockBitVec

/-! ### Coarse-Grained Power-of-Two Select Sampler and `FastBitVec` (§3.2, §3.4) -/

/-- Coarse-grained select sampler storing the bit position of every `selectSampleRate`-th (`256`-th)
occurrence of the target bit, plus a trailing sentinel (`main.tex:95-99`). -/
@[ext]
structure SelectSampler (total : ℕ) where
  /-- Sample array indexed by `0 .. total / 256 + 1`. -/
  samples : Fin (total / selectSampleRate + 2) → ℕ

namespace SelectSampler

/-- Build the 1-bit select sampler for `bits`. -/
def buildOnes {N : ℕ} (bits : BitString N) : SelectSampler (BitString.weight bits) where
  samples k :=
    if h : k.val * selectSampleRate < BitString.weight bits then
      ((select1 bits (k.val * selectSampleRate)).get ((select1_isSome_iff bits _).mpr h)).val
    else
      N - 1

/-- Build the 0-bit select sampler for `bits` (`main.tex:146`). -/
def buildZeros {N : ℕ} (bits : BitString N) : SelectSampler (N - BitString.weight bits) where
  samples k :=
    if h : k.val * selectSampleRate < N - BitString.weight bits then
      ((select0 bits (k.val * selectSampleRate)).get ((select0_isSome_iff bits _).mpr h)).val
    else
      N - 1

/-- Lower window endpoint `samples[j >>> 8]` (Equation (3), `main.tex:97`). -/
def lowerBoundPos {total : ℕ} (s : SelectSampler total) {j : ℕ} (hj : j < total) : ℕ :=
  s.samples ⟨j >>> selectSampleShift, by
    rw [shiftRight_eight_eq_div_256]
    have hdiv : j / selectSampleRate ≤ total / selectSampleRate :=
      Nat.div_le_div_right (Nat.le_of_lt hj)
    omega⟩

/-- Upper window endpoint `samples[(j >>> 8) + 1]` (Equation (3), `main.tex:97`). -/
def upperBoundPos {total : ℕ} (s : SelectSampler total) {j : ℕ} (hj : j < total) : ℕ :=
  s.samples ⟨(j >>> selectSampleShift) + 1, by
    rw [shiftRight_eight_eq_div_256]
    have hdiv : j / selectSampleRate ≤ total / selectSampleRate :=
      Nat.div_le_div_right (Nat.le_of_lt hj)
    omega⟩

/-- **Equation (3)** (`main.tex:97`): exact window bracketing for the 1-bit sampler. For every
valid `j < weight bits` with `select1 bits j = some idx`, `idx` lies in
`[samples[j >>> 8], samples[(j >>> 8) + 1]]`, and every position strictly before the lower bound
has `rank1 ≤ j`. -/
theorem buildOnes_window {N : ℕ} (bits : BitString N) {j : ℕ} (hj : j < BitString.weight bits)
    {idx : Fin N} (hidx : select1 bits j = some idx) :
    let s := buildOnes bits
    let lo := s.lowerBoundPos hj
    let hi := s.upperBoundPos hj
    lo ≤ idx.val ∧ idx.val ≤ hi ∧ hi < N ∧
      (∀ (k : Fin N), k.val < lo → rank1 bits k ≤ j) ∧
      j < rank1 bits ⟨hi, by
        have hN : 0 < N := by
          have hw := BitString.weight_le_length bits
          omega
        dsimp [hi, upperBoundPos, s, buildOnes]
        split_ifs
        · exact Fin.isLt _
        · exact Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  have hN : 0 < N := by
    have hw := BitString.weight_le_length bits
    omega
  have hR : 0 < selectSampleRate := by decide
  set b := j / selectSampleRate
  have hb_mul_le : b * selectSampleRate ≤ j := by
    simpa [b, Nat.mul_comm] using Nat.div_mul_le_self j selectSampleRate
  have hb_mul_lt : b * selectSampleRate < BitString.weight bits := lt_of_le_of_lt hb_mul_le hj
  have hshift : j >>> selectSampleShift = b := shiftRight_eight_eq_div_256 j
  set loIdx : Fin N := (select1 bits (b * selectSampleRate)).get
    ((select1_isSome_iff bits _).mpr hb_mul_lt)
  have hloIdx_eq : select1 bits (b * selectSampleRate) = some loIdx :=
    (Option.some_get _).symm
  have hlo_eq : (buildOnes bits).lowerBoundPos hj = loIdx.val := by
    simp only [lowerBoundPos, buildOnes, hshift, hb_mul_lt, ↓reduceDIte, loIdx]
  have hlo_le_idx : loIdx.val ≤ idx.val := select1_mono bits hb_mul_le hloIdx_eq hidx
  have hlo_rank : ∀ k : Fin N, k.val < loIdx.val → rank1 bits k ≤ j := by
    intro k hk
    have hleast := (select1_eq_some_iff_least bits (b * selectSampleRate) loIdx).mp hloIdx_eq
    exact (hleast.2 k hk).trans hb_mul_le
  by_cases hnext : (b + 1) * selectSampleRate < BitString.weight bits
  · set hiIdx : Fin N := (select1 bits ((b + 1) * selectSampleRate)).get
      ((select1_isSome_iff bits _).mpr hnext)
    have hhiIdx_eq : select1 bits ((b + 1) * selectSampleRate) = some hiIdx :=
      (Option.some_get _).symm
    have hhi_eq : (buildOnes bits).upperBoundPos hj = hiIdx.val := by
      simp only [upperBoundPos, buildOnes, hshift, hnext, ↓reduceDIte, hiIdx]
    have hj_lt_next : j < (b + 1) * selectSampleRate := by
      have hdm : b * selectSampleRate + j % selectSampleRate = j := by
        simpa [b, Nat.mul_comm] using Nat.div_add_mod j selectSampleRate
      have hmod := Nat.mod_lt j hR
      rw [Nat.succ_mul]
      omega
    have hidx_le_hi : idx.val ≤ hiIdx.val :=
      le_of_lt (select1_strictMono bits hj_lt_next hidx hhiIdx_eq)
    have hrank_hi : j < rank1 bits hiIdx := by
      rw [select1_rank1 bits hhiIdx_eq]
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rwa [hlo_eq]
    · rwa [hhi_eq]
    · rw [hhi_eq]; exact hiIdx.isLt
    · intro k hk; rw [hlo_eq] at hk; exact hlo_rank k hk
    · convert hrank_hi using 1
      exact congrArg (rank1 bits) (Fin.ext hhi_eq)
  · have hhi_eq : (buildOnes bits).upperBoundPos hj = N - 1 := by
      simp only [upperBoundPos, buildOnes, hshift, hnext, ↓reduceDIte]
    have hrank_last : j < rank1 bits ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
      rw [rank1_last_eq_weight bits hN]
      exact hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rwa [hlo_eq]
    · rw [hhi_eq]; omega
    · rw [hhi_eq]; exact Nat.sub_lt hN Nat.zero_lt_one
    · intro k hk; rw [hlo_eq] at hk; exact hlo_rank k hk
    · convert hrank_last using 1
      exact congrArg (rank1 bits) (Fin.ext hhi_eq)

/-- Symmetric window bracketing for the 0-bit sampler (`main.tex:146`). -/
theorem buildZeros_window {N : ℕ} (bits : BitString N) {j : ℕ}
    (hj : j < N - BitString.weight bits) {idx : Fin N} (hidx : select0 bits j = some idx) :
    let s := buildZeros bits
    let lo := s.lowerBoundPos hj
    let hi := s.upperBoundPos hj
    lo ≤ idx.val ∧ idx.val ≤ hi ∧ hi < N ∧
      (∀ (k : Fin N), k.val < lo → rank0 bits k ≤ j) ∧
      j < rank0 bits ⟨hi, by
        have hN : 0 < N := by omega
        dsimp [hi, upperBoundPos, s, buildZeros]
        split_ifs
        · exact Fin.isLt _
        · exact Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  have hw_not : BitString.weight (fun k ↦ !bits k) = N - BitString.weight bits := by
    simpa [Fintype.card_fin] using BitString.weight_not bits
  have hj' : j < BitString.weight (fun k ↦ !bits k) := hw_not.symm ▸ hj
  have hidx' : select1 (fun k ↦ !bits k) j = some idx := (select0_eq_select1_not bits j) ▸ hidx
  have hwin := buildOnes_window (fun k ↦ !bits k) hj' hidx'
  have hlo_eq : (buildZeros bits).lowerBoundPos hj =
      (buildOnes (fun k ↦ !bits k)).lowerBoundPos hj' := by
    simp only [lowerBoundPos, buildZeros, buildOnes, hw_not, select0_eq_select1_not]
  have hhi_eq : (buildZeros bits).upperBoundPos hj =
      (buildOnes (fun k ↦ !bits k)).upperBoundPos hj' := by
    simp only [upperBoundPos, buildZeros, buildOnes, hw_not, select0_eq_select1_not]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hlo_eq]; exact hwin.1
  · rw [hhi_eq]; exact hwin.2.1
  · rw [hhi_eq]; exact hwin.2.2.1
  · intro k hk
    rw [rank0_eq_rank1_not]
    rw [hlo_eq] at hk
    exact hwin.2.2.2.1 k hk
  · rw [rank0_eq_rank1_not]
    convert hwin.2.2.2.2 using 1
    exact congrArg (rank1 (fun k ↦ !bits k)) (Fin.ext hhi_eq)

end SelectSampler

/-- Asymmetric two-level succinct bit vector (`S = 4096`, `B = 256`, coarse-grained `R = 256`
select samplers for both 1-bits and 0-bits; `main.tex:81-100, 146`). -/
@[ext]
structure FastBitVec (N : ℕ) where
  /-- Underlying two-level `(4096, 256)` rank directory. -/
  index : TwoLevelIndex fastSuperblockSize fastBlockSize N
  /-- Total number of 1-bits stored at construction time. -/
  onesCount : ℕ
  /-- Coarse-grained 1-bit select sampler (`R = 256`). -/
  select1Sampler : SelectSampler onesCount
  /-- Coarse-grained 0-bit select sampler (`R = 256`). -/
  select0Sampler : SelectSampler (N - onesCount)

namespace FastBitVec

/-- Build a `FastBitVec` from raw bit string `bits`. -/
def build {N : ℕ} (bits : BitString N) : FastBitVec N where
  index := TwoLevelIndex.build fastSuperblockSize fastBlockSize bits
  onesCount := BitString.weight bits
  select1Sampler := SelectSampler.buildOnes bits
  select0Sampler := SelectSampler.buildZeros bits

/-- Execute `rank₁(B, i)` on `FastBitVec`. -/
def queryRank1 {N : ℕ} (fv : FastBitVec N) (i : Fin N) : ℕ :=
  fv.index.queryRank1 (by decide) (by decide) i

/-- Execute `rank₀(B, i)` via direct subtraction `(i + 1) - rank₁(B, i)` (Equation (7),
`main.tex:142`). -/
def queryRank0 {N : ℕ} (fv : FastBitVec N) (i : Fin N) : ℕ :=
  (i.val + 1) - fv.queryRank1 i

/-- Execute `select₁(B, j)` by looking up the sampled window `[samples[j >>> 8],
samples[(j >>> 8) + 1]]` (Equation (3)) and running localized binary search. -/
def querySelect1 {N : ℕ} (fv : FastBitVec N) (j : ℕ) : Option (Fin N) :=
  if hj : j < fv.onesCount then
    let lo := fv.select1Sampler.lowerBoundPos hj
    let hi := fv.select1Sampler.upperBoundPos hj
    let f : ℕ → ℕ := fun k ↦ if hk : k < N then fv.queryRank1 ⟨k, hk⟩ else fv.onesCount
    let pos := lowerBound f j lo hi
    if hpos : pos < N then some ⟨pos, hpos⟩ else none
  else
    none

/-- Execute `select₀(B, j)` by looking up the 0-bit sampled window and running localized binary
search on `queryRank0` (`main.tex:146`). -/
def querySelect0 {N : ℕ} (fv : FastBitVec N) (j : ℕ) : Option (Fin N) :=
  if hj : j < N - fv.onesCount then
    let lo := fv.select0Sampler.lowerBoundPos hj
    let hi := fv.select0Sampler.upperBoundPos hj
    let f : ℕ → ℕ := fun k ↦ if hk : k < N then fv.queryRank0 ⟨k, hk⟩ else N - fv.onesCount
    let pos := lowerBound f j lo hi
    if hpos : pos < N then some ⟨pos, hpos⟩ else none
  else
    none

/-- Relative ranks in `FastBitVec` stay strictly below `4096 < 2 ^ 16` (`uint16_t`,
`main.tex:85`). -/
theorem blockRelRank_fits_uint16 {N : ℕ} (bits : BitString N)
    (b : Fin (numBlocks N fastBlockSize)) :
    (build bits).index.blockRelRank b < 2 ^ 16 := by
  have hlt := TwoLevelIndex.blockRelRank_lt_superblock (S := fastSuperblockSize)
    (BSize := fastBlockSize) (by decide) bits b
  have h4096 : fastSuperblockSize < 2 ^ 16 := by decide
  exact lt_trans hlt h4096

/-- Exactness of `FastBitVec.queryRank1`. -/
theorem queryRank1_build {N : ℕ} (bits : BitString N) (i : Fin N) :
    (build bits).queryRank1 i = rank1 bits i :=
  TwoLevelIndex.queryRank1_build (by decide) (by decide) ⟨16, by decide⟩ ⟨4, by decide⟩ bits i

/-- Exactness of `FastBitVec.queryRank0` (Equation (7), `main.tex:142`). -/
theorem queryRank0_build {N : ℕ} (bits : BitString N) (i : Fin N) :
    (build bits).queryRank0 i = rank0 bits i := by
  rw [queryRank0, queryRank1_build, rank0_eq_sub_rank1]

/-- **Equation (3)** (`main.tex:97`): `FastBitVec`'s sampled bounds bracket `select1 bits j`. -/
theorem select1_window {N : ℕ} (bits : BitString N) {j : ℕ}
    (hj : j < (build bits).onesCount) {idx : Fin N} (hidx : select1 bits j = some idx) :
    (build bits).select1Sampler.lowerBoundPos hj ≤ idx.val ∧
      idx.val ≤ (build bits).select1Sampler.upperBoundPos hj := by
  have h := SelectSampler.buildOnes_window bits hj hidx
  exact ⟨h.1, h.2.1⟩

/-- Exactness of `FastBitVec.querySelect1` using localized binary search within the sampled window.
-/
theorem querySelect1_build {N : ℕ} (bits : BitString N) (j : ℕ) :
    (build bits).querySelect1 j = select1 bits j := by
  unfold querySelect1
  by_cases hj : j < (build bits).onesCount
  · simp only [hj, ↓reduceDIte]
    have hj_w : j < BitString.weight bits := hj
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp ((select1_isSome_iff bits j).mpr hj_w)
    have hwin := SelectSampler.buildOnes_window bits hj_w hidx
    set lo := (build bits).select1Sampler.lowerBoundPos hj
    set hi := (build bits).select1Sampler.upperBoundPos hj
    set f : ℕ → ℕ :=
      fun k ↦ if hk : k < N then (build bits).queryRank1 ⟨k, hk⟩ else (build bits).onesCount
    have hf_eq : ∀ (k : ℕ) (hk : k < N), f k = rank1 bits ⟨k, hk⟩ := by
      intro k hk
      simp only [f, hk, ↓reduceDIte, queryRank1_build]
    have hf_mono : Monotone f := by
      intro a b hab
      by_cases hb : b < N
      · have ha : a < N := lt_of_le_of_lt hab hb
        rw [hf_eq a ha, hf_eq b hb]
        exact rank1_mono bits hab
      · by_cases ha : a < N
        · rw [hf_eq a ha]
          simp only [f, hb, ↓reduceDIte]
          exact rank1_le_weight bits ⟨a, ha⟩
        · simp only [f, ha, hb, ↓reduceDIte, le_rfl]
    have hle : lo ≤ hi := le_trans hwin.1 hwin.2.1
    have hlo_lt : ∀ k < lo, f k ≤ j := by
      intro k hk
      have hkN : k < N := lt_of_lt_of_le hk (le_trans hle (le_of_lt hwin.2.2.1))
      rw [hf_eq k hkN]
      exact hwin.2.2.2.1 ⟨k, hkN⟩ hk
    have hhi_gt : j < f hi := by
      rw [hf_eq hi hwin.2.2.1]
      exact hwin.2.2.2.2
    have hmem := lowerBound_mem_Icc f j lo hi hle
    have hpos_lt : lowerBound f j lo hi < N := lt_of_le_of_lt hmem.2 hwin.2.2.1
    have hspec := lowerBound_spec hf_mono j lo hi hle hlo_lt hhi_gt
    simp only [hpos_lt, ↓reduceDIte]
    symm
    rw [select1_eq_some_iff_least]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [← hf_eq _ hpos_lt]
      exact hspec.1
    · rw [← hf_eq k.val k.isLt]
      exact hspec.2 k.val hk
  · simp only [hj, ↓reduceDIte]
    exact ((select1_eq_none_iff bits j).mpr (not_lt.mp hj)).symm

/-- Exactness of `FastBitVec.querySelect0` using the symmetric 0-bit sampler and localized binary
search (`main.tex:146`). -/
theorem querySelect0_build {N : ℕ} (bits : BitString N) (j : ℕ) :
    (build bits).querySelect0 j = select0 bits j := by
  unfold querySelect0
  by_cases hj : j < N - (build bits).onesCount
  · simp only [hj, ↓reduceDIte]
    have hj_w : j < N - BitString.weight bits := hj
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp ((select0_isSome_iff bits j).mpr hj_w)
    have hwin := SelectSampler.buildZeros_window bits hj_w hidx
    set lo := (build bits).select0Sampler.lowerBoundPos hj
    set hi := (build bits).select0Sampler.upperBoundPos hj
    set f : ℕ → ℕ :=
      fun k ↦ if hk : k < N then (build bits).queryRank0 ⟨k, hk⟩ else N - (build bits).onesCount
    have hf_eq : ∀ (k : ℕ) (hk : k < N), f k = rank0 bits ⟨k, hk⟩ := by
      intro k hk
      simp only [f, hk, ↓reduceDIte, queryRank0_build]
    have hf_mono : Monotone f := by
      intro a b hab
      by_cases hb : b < N
      · have ha : a < N := lt_of_le_of_lt hab hb
        rw [hf_eq a ha, hf_eq b hb]
        exact rank0_mono bits hab
      · by_cases ha : a < N
        · rw [hf_eq a ha]
          simp only [f, hb, ↓reduceDIte, build]
          rw [rank0_eq_rank1_not]
          have hw := BitString.weight_not bits
          simp only [Fintype.card_fin] at hw
          rw [← hw]
          exact rank1_le_weight (fun k ↦ !bits k) ⟨a, ha⟩
        · simp only [f, ha, hb, ↓reduceDIte, le_rfl]
    have hle : lo ≤ hi := le_trans hwin.1 hwin.2.1
    have hlo_lt : ∀ k < lo, f k ≤ j := by
      intro k hk
      have hkN : k < N := lt_of_lt_of_le hk (le_trans hle (le_of_lt hwin.2.2.1))
      rw [hf_eq k hkN]
      exact hwin.2.2.2.1 ⟨k, hkN⟩ hk
    have hhi_gt : j < f hi := by
      rw [hf_eq hi hwin.2.2.1]
      exact hwin.2.2.2.2
    have hmem := lowerBound_mem_Icc f j lo hi hle
    have hpos_lt : lowerBound f j lo hi < N := lt_of_le_of_lt hmem.2 hwin.2.2.1
    have hspec := lowerBound_spec hf_mono j lo hi hle hlo_lt hhi_gt
    simp only [hpos_lt, ↓reduceDIte]
    symm
    rw [select0_eq_some_iff_least]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [← hf_eq _ hpos_lt]
      exact hspec.1
    · rw [← hf_eq k.val k.isLt]
      exact hspec.2 k.val hk
  · simp only [hj, ↓reduceDIte]
    exact ((select0_eq_none_iff bits j).mpr (not_lt.mp hj)).symm

end FastBitVec

end Papers.arxiv_2605_25528
