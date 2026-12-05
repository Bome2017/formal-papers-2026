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
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2605_25528.Basic
public import Papers.arxiv_2605_25528.TwoLevelBitVec
public import Papers.arxiv_2605_25528.RRRBlockCoding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum

/-!
# Compressed `RRRBitVec` Data Structure: Packed Bitstream, Rank, and Sampled Select

Formalization of the complete `RRRBitVec` compressed succinct bit vector from Sections 3.3, 3.4,
5.2, and 5.3 of Ishant Garg, *"Engineering Practical Succinct Bit Vectors: A Space-Time Pareto
Analysis on Apple Silicon ARM64 Cores"* (`arXiv:2605.25528`).

`RRRBitVec N` stores **only** the compressed representation (no raw bit vector):
* 4-bit block classes `classes : Fin (rrrPaddedBlocks N) → Fin 16`,
* bit-packed offset stream `offsetStream : List Bool` of total length `∑ b, W(classes b)`,
* 240-bit superblock cumulative 1-ranks `superblockRank` and offset-stream bit pointers
  `superblockOffsetPtr`,
* superblock-level `select₁` and `select₀` sampling arrays at power-of-two rate `R = 256`
  (Equation (9)).

## Main definitions

* `Papers.arxiv_2605_25528.encodeNatBits` / `Papers.arxiv_2605_25528.decodeNatBits`:
  exact `w`-bit little-endian bitstream packing and unpacking.
* `Papers.arxiv_2605_25528.RRRSuperblockSampler`: superblock-level select sampler (`R = 256`,
  Equation (9)).
* `Papers.arxiv_2605_25528.RRRBitVec`: the compressed RRR data structure with `build`,
  `decodeBlock`, `queryRank1`, `queryRank0`, `querySelect1`, and `querySelect0`.

## Main results

* `Papers.arxiv_2605_25528.rrrStructuralOverhead_eq`: structural index overhead
  `128 / 240 + 4 / 15 = 4 / 5 = 0.8` bits per element (§3.3.2, §5.2).
* `Papers.arxiv_2605_25528.RRRBitVec.offsetStream_length_build`: exact packed bitstream size
  `∑ b, W(classes b)`.
* `Papers.arxiv_2605_25528.RRRBitVec.decodeBlock_build`: lossless recovery of every 15-bit block
  from `(classes, superblockOffsetPtr, offsetStream)`.
* `Papers.arxiv_2605_25528.RRRBitVec.queryRank1_build` and `RRRBitVec.queryRank0_build`: exact
  `rank₁` (with `c ∈ {0, 15}` zero-offset bypass) and `rank₀` (Equation (7)).
* `Papers.arxiv_2605_25528.RRRBitVec.select1_superblock_window`: Equation (9), exact bracketing
  of the target superblock by `samples[j >>> 8]` and `samples[(j >>> 8) + 1]`.
* `Papers.arxiv_2605_25528.RRRBitVec.querySelect1_build` and `RRRBitVec.querySelect0_build`:
  exact `select₁` and class-complement (`15 - c`, Equation (8)) `select₀` correctness.
-/

public section

namespace Papers.arxiv_2605_25528

open Cslib

/-! ### Bit-Level Offset Stream Packing -/

/-- Pack a natural number `n` into `w` little-endian bits. -/
def encodeNatBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, n => (n % 2 == 1) :: encodeNatBits w (n / 2)

/-- Unpack a little-endian bit slice into a natural number. -/
def decodeNatBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeNatBits bs

/-- `encodeNatBits w n` emits exactly `w` bits. -/
@[simp]
theorem length_encodeNatBits (w n : ℕ) : (encodeNatBits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encodeNatBits, ih]

/-- Lossless round-trip for `w`-bit packed natural numbers whenever `n < 2 ^ w`. -/
theorem decodeNatBits_encodeNatBits : ∀ (w n : ℕ), n < 2 ^ w →
    decodeNatBits (encodeNatBits w n) = n
  | 0, n, hn => by
    simp only [pow_zero] at hn
    simp only [encodeNatBits, decodeNatBits]
    omega
  | w + 1, n, hn => by
    unfold encodeNatBits decodeNatBits
    have hdiv : n / 2 < 2 ^ w := by
      rw [pow_succ'] at hn
      omega
    rw [decodeNatBits_encodeNatBits w (n / 2) hdiv]
    by_cases hmod : n % 2 = 1
    · simp only [hmod, beq_self_eq_true, Bool.toNat_true]
      omega
    · have h0 : n % 2 = 0 := by omega
      rw [h0]
      have hbf : (0 == 1) = false := rfl
      rw [hbf, Bool.toNat_false]
      omega

private theorem flatten_length_eq_sum {M : ℕ} (f : Fin M → List Bool) :
    (List.ofFn f).flatten.length = ∑ k : Fin M, (f k).length := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih, Fin.sum_univ_succ]

private theorem flatten_drop_take_eq {M : ℕ} (f : Fin M → List Bool) (k : Fin M) :
    (((List.ofFn f).flatten).drop
        (∑ i ∈ Finset.range k.val,
          if h : i < M then (f ⟨i, h⟩).length else 0)).take (f k).length = f k := by
  induction M with
  | zero => exact k.elim0
  | succ M ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [List.ofFn_succ]
    · rw [List.ofFn_succ, List.flatten_cons]
      have hsum :
          (∑ i ∈ Finset.range (j.val + 1),
              if h : i < M + 1 then (f ⟨i, h⟩).length else 0) =
            (f 0).length +
              ∑ i ∈ Finset.range j.val,
                if h : i < M then (f ⟨i + 1, Nat.succ_lt_succ h⟩).length else 0 := by
        rw [Finset.sum_range_succ']
        simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i < M
        · have hi' : i + 1 < M + 1 := Nat.succ_lt_succ hi
          simp only [hi, hi', ↓reduceDIte]
        · have hi' : ¬ (i + 1 < M + 1) := by omega
          simp only [hi, hi', ↓reduceDIte]
      rw [Fin.val_succ, hsum, ← List.drop_drop, List.drop_left]
      exact ih (fun i ↦ f i.succ) j

/-! ### RRR Superblock Geometry and Structural Overhead (§3.3.2, §5.2) -/

/-- Number of 240-bit superblocks covering `N` bits. -/
def rrrNumSuperblocks (N : ℕ) : ℕ :=
  numBlocks N rrrSuperblockSize

/-- Total number of 15-bit blocks across all `rrrNumSuperblocks N` superblocks (`16` per
superblock). -/
def rrrPaddedBlocks (N : ℕ) : ℕ :=
  rrrNumSuperblocks N * rrrSuperblockBlocks

/-- Structural index overhead in bits per element (`128` bits per `240`-bit superblock for 64-bit
cumulative rank + 64-bit offset pointer, plus `4` bits per `15`-bit block class;
`main.tex:136, 247`). -/
noncomputable def rrrStructuralOverhead : ℝ :=
  (128 : ℝ) / (rrrSuperblockSize : ℝ) + (4 : ℝ) / (rrrBlockSize : ℝ)

/-- Exact asymptotic structural index overhead (`main.tex:136, 247`):
`128 / 240 + 4 / 15 = 4 / 5 = 0.8` bits per element. -/
theorem rrrStructuralOverhead_eq : rrrStructuralOverhead = 4 / 5 := by
  unfold rrrStructuralOverhead
  rw [rrrSuperblockSize_eq_240, rrrBlockSize_eq]
  norm_num

/-- At `N = 1,000,000` with one trailing sentinel superblock, the structural index footprint is
`0.800172` bpe, matching the reported `0.8002` bpe in Table 3 (`main.tex:247, 258-262`). -/
theorem rrrStructuralOverhead_oneMillion :
    (((rrrNumSuperblocks 1000000 + 1) * 128 + numBlocks 1000000 rrrBlockSize * 4 : ℕ) : ℝ) /
      1000000 = 0.800172 := by
  have hsb : rrrNumSuperblocks 1000000 = 4167 := by
    rw [rrrNumSuperblocks, numBlocks_eq, rrrSuperblockSize_eq_240]
  have hblk : numBlocks 1000000 rrrBlockSize = 66667 := by
    rw [numBlocks_eq, rrrBlockSize_eq]
  rw [hsb, hblk]
  norm_num

/-- Helper bound: `N ≤ rrrNumSuperblocks N * 240`. -/
theorem le_rrrNumSuperblocks_mul (N : ℕ) : N ≤ rrrNumSuperblocks N * rrrSuperblockSize := by
  rw [rrrNumSuperblocks, numBlocks_eq]
  have hS : 0 < rrrSuperblockSize := rrrSuperblockSize_pos
  have hdm :
      (N + rrrSuperblockSize - 1) / rrrSuperblockSize * rrrSuperblockSize +
        (N + rrrSuperblockSize - 1) % rrrSuperblockSize = N + rrrSuperblockSize - 1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (N + rrrSuperblockSize - 1) rrrSuperblockSize
  have hmod : (N + rrrSuperblockSize - 1) % rrrSuperblockSize < rrrSuperblockSize :=
    Nat.mod_lt _ hS
  omega

/-- Extract the `b`-th 15-bit block of `bits` (zero-padded with `false` past `N`). -/
def extractRRRBlock {N : ℕ} (bits : BitString N) (b : ℕ) : BitString rrrBlockSize :=
  fun k ↦ if h : b * rrrBlockSize + k.val < N then bits ⟨b * rrrBlockSize + k.val, h⟩ else false

/-- The padded bit vector of length `rrrNumSuperblocks N * 240` agreeing with `bits` on `[0, N)`
and `false` on `[N, rrrNumSuperblocks N * 240)`. -/
def padRRRBits {N : ℕ} (bits : BitString N) :
    BitString (rrrNumSuperblocks N * rrrSuperblockSize) :=
  fun k ↦ if h : k.val < N then bits ⟨k.val, h⟩ else false

private theorem weight_extractRRRBlock_eq {N : ℕ} (bits : BitString N) (b : ℕ) :
    BitString.weight (extractRRRBlock bits b) =
      rangePopcount bits (b * rrrBlockSize) ((b + 1) * rrrBlockSize) := by
  rw [← rank1Prefix_full, rank1Prefix_eq_card_filter, rangePopcount_eq_card_filter]
  refine Finset.card_bij
    (fun k hk ↦ ⟨b * rrrBlockSize + k.val, by
      have hk' := (Finset.mem_filter.mp hk).2.2
      unfold extractRRRBlock at hk'
      split_ifs at hk' with hlt
      exact hlt⟩)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_) (fun j hj ↦ ?_)
  · have ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
    unfold extractRRRBlock at hk2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
      dsimp only; rw [Nat.succ_mul]; omega, ?_⟩
    split_ifs at hk2 with hlt
    exact hk2
  · have hval : b * rrrBlockSize + k₁.val = b * rrrBlockSize + k₂.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel hval)
  · have ⟨hj1, hj2, hj3⟩ := (Finset.mem_filter.mp hj).2
    rw [Nat.succ_mul] at hj2
    have hlt_b : j.val - b * rrrBlockSize < rrrBlockSize := by omega
    refine ⟨⟨j.val - b * rrrBlockSize, hlt_b⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_b, ?_⟩
      unfold extractRRRBlock
      dsimp only
      have hsub : b * rrrBlockSize + (j.val - b * rrrBlockSize) = j.val := by omega
      have hltN : b * rrrBlockSize + (j.val - b * rrrBlockSize) < N := by omega
      simp only [hltN, ↓reduceDIte]
      have hfin : (⟨b * rrrBlockSize + (j.val - b * rrrBlockSize), hltN⟩ : Fin N) = j :=
        Fin.ext hsub
      rw [hfin]
      exact hj3
    · exact Fin.ext (by dsimp only; omega)

private theorem rank1_extractRRRBlock_eq {N : ℕ} (bits : BitString N) (b : ℕ)
    (r : Fin rrrBlockSize) :
    rank1 (extractRRRBlock bits b) r =
      rangePopcount bits (b * rrrBlockSize) (b * rrrBlockSize + r.val + 1) := by
  rw [rank1_eq_rank1Prefix_succ, rank1Prefix_eq_card_filter, rangePopcount_eq_card_filter]
  refine Finset.card_bij
    (fun k hk ↦ ⟨b * rrrBlockSize + k.val, by
      have hk' := (Finset.mem_filter.mp hk).2.2
      unfold extractRRRBlock at hk'
      split_ifs at hk' with hlt
      exact hlt⟩)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_) (fun j hj ↦ ?_)
  · have ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
    unfold extractRRRBlock at hk2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
      dsimp only; omega, ?_⟩
    split_ifs at hk2 with hlt
    exact hk2
  · have hval : b * rrrBlockSize + k₁.val = b * rrrBlockSize + k₂.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel hval)
  · have ⟨hj1, hj2, hj3⟩ := (Finset.mem_filter.mp hj).2
    have hlt_b : j.val - b * rrrBlockSize < rrrBlockSize := by omega
    refine ⟨⟨j.val - b * rrrBlockSize, hlt_b⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
      unfold extractRRRBlock
      dsimp only
      have hsub : b * rrrBlockSize + (j.val - b * rrrBlockSize) = j.val := by omega
      have hltN : b * rrrBlockSize + (j.val - b * rrrBlockSize) < N := by omega
      simp only [hltN, ↓reduceDIte]
      have hfin : (⟨b * rrrBlockSize + (j.val - b * rrrBlockSize), hltN⟩ : Fin N) = j :=
        Fin.ext hsub
      rw [hfin]
      exact hj3
    · exact Fin.ext (by dsimp only; omega)

private theorem sum_weight_extractRRRBlock {N : ℕ} (bits : BitString N) (base k : ℕ) :
    (∑ m ∈ Finset.range k, BitString.weight (extractRRRBlock bits (base + m))) =
      rangePopcount bits (base * rrrBlockSize) ((base + k) * rrrBlockSize) := by
  induction k with
  | zero =>
    simp [rangePopcount_of_ge]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, weight_extractRRRBlock_eq,
      ← rangePopcount_add bits (Nat.mul_le_mul_right _ (Nat.le_add_right base k))
        (Nat.mul_le_mul_right _ (Nat.le_succ (base + k)))]
    rfl

/-! ### Superblock-Level Select Sampler (Equation (9), `main.tex:298`) -/

/-- Superblock-level select sampler storing the 240-bit superblock index containing every
`selectSampleRate`-th (`256`-th) target bit (`main.tex:296-302, 146`). -/
@[ext]
structure RRRSuperblockSampler (total : ℕ) where
  /-- Superblock indices indexed by `0 .. total / 256 + 1`. -/
  samples : Fin (total / selectSampleRate + 2) → ℕ

namespace RRRSuperblockSampler

/-- Build the 1-bit superblock select sampler for `bits`. -/
def buildOnes {N : ℕ} (bits : BitString N) : RRRSuperblockSampler (BitString.weight bits) where
  samples k :=
    if h : k.val * selectSampleRate < BitString.weight bits then
      ((select1 bits (k.val * selectSampleRate)).get ((select1_isSome_iff bits _).mpr h)).val /
        rrrSuperblockSize
    else
      rrrNumSuperblocks N - 1

/-- Build the 0-bit superblock select sampler for `bits` (`main.tex:146`). -/
def buildZeros {N : ℕ} (bits : BitString N) :
    RRRSuperblockSampler (N - BitString.weight bits) where
  samples k :=
    if h : k.val * selectSampleRate < N - BitString.weight bits then
      ((select0 bits (k.val * selectSampleRate)).get ((select0_isSome_iff bits _).mpr h)).val /
        rrrSuperblockSize
    else
      rrrNumSuperblocks N - 1

/-- Lower superblock bound `lo_super = samples[j >>> 8]` (Equation (9), `main.tex:298`). -/
def loSuper {total : ℕ} (s : RRRSuperblockSampler total) {j : ℕ} (hj : j < total) : ℕ :=
  s.samples ⟨j >>> selectSampleShift, by
    rw [shiftRight_eight_eq_div_256]
    have hdiv : j / selectSampleRate ≤ total / selectSampleRate :=
      Nat.div_le_div_right (Nat.le_of_lt hj)
    omega⟩

/-- Upper superblock bound `hi_super = samples[(j >>> 8) + 1]` (Equation (9), `main.tex:298`). -/
def hiSuper {total : ℕ} (s : RRRSuperblockSampler total) {j : ℕ} (hj : j < total) : ℕ :=
  s.samples ⟨(j >>> selectSampleShift) + 1, by
    rw [shiftRight_eight_eq_div_256]
    have hdiv : j / selectSampleRate ≤ total / selectSampleRate :=
      Nat.div_le_div_right (Nat.le_of_lt hj)
    omega⟩

/-- **Equation (9)** (`main.tex:298`): exact superblock window
bracketing for 1-bit selection in `RRRBitVec`. For every `j < weight bits` with
`select1 bits j = some idx`, the target superblock `s* = idx.val / 240` satisfies
`lo_super ≤ s* ≤ hi_super < rrrNumSuperblocks N`. -/
theorem buildOnes_window {N : ℕ} (bits : BitString N) {j : ℕ} (hj : j < BitString.weight bits)
    {idx : Fin N} (hidx : select1 bits j = some idx) :
    let s := buildOnes bits
    let lo := s.loSuper hj
    let hi := s.hiSuper hj
    lo ≤ idx.val / rrrSuperblockSize ∧
      idx.val / rrrSuperblockSize ≤ hi ∧
      hi < rrrNumSuperblocks N ∧
      rank1Prefix bits (lo * rrrSuperblockSize) ≤ j ∧
      j < rank1Prefix bits ((hi + 1) * rrrSuperblockSize) := by
  have hS : 0 < rrrSuperblockSize := rrrSuperblockSize_pos
  have hR : 0 < selectSampleRate := selectSampleRate_pos
  have hN : 0 < N := by
    have hw := BitString.weight_le_length bits
    omega
  have hNumSB_pos : 0 < rrrNumSuperblocks N :=
    lt_of_le_of_lt (Nat.zero_le _) (div_lt_numBlocks hN hS)
  set b := j / selectSampleRate
  have hb_mul_le : b * selectSampleRate ≤ j := by
    simpa [b, Nat.mul_comm] using Nat.div_mul_le_self j selectSampleRate
  have hb_mul_lt : b * selectSampleRate < BitString.weight bits := lt_of_le_of_lt hb_mul_le hj
  have hshift : j >>> selectSampleShift = b := shiftRight_eight_eq_div_256 j
  set loIdx : Fin N := (select1 bits (b * selectSampleRate)).get
    ((select1_isSome_iff bits _).mpr hb_mul_lt)
  have hloIdx_eq : select1 bits (b * selectSampleRate) = some loIdx := (Option.some_get _).symm
  have hlo_eq : (buildOnes bits).loSuper hj = loIdx.val / rrrSuperblockSize := by
    simp only [loSuper, buildOnes, hshift, hb_mul_lt, ↓reduceDIte, loIdx]
  have hlo_le : loIdx.val / rrrSuperblockSize ≤ idx.val / rrrSuperblockSize :=
    Nat.div_le_div_right (select1_mono bits hb_mul_le hloIdx_eq hidx)
  have hlo_rank : rank1Prefix bits (loIdx.val / rrrSuperblockSize * rrrSuperblockSize) ≤ j := by
    have hmul_le : loIdx.val / rrrSuperblockSize * rrrSuperblockSize ≤ loIdx.val :=
      Nat.div_mul_le_self _ _
    have hmono := rank1Prefix_mono bits hmul_le
    rw [select1_rank1Prefix bits hloIdx_eq] at hmono
    exact hmono.trans hb_mul_le
  by_cases hnext : (b + 1) * selectSampleRate < BitString.weight bits
  · set hiIdx : Fin N := (select1 bits ((b + 1) * selectSampleRate)).get
      ((select1_isSome_iff bits _).mpr hnext)
    have hhiIdx_eq : select1 bits ((b + 1) * selectSampleRate) = some hiIdx :=
      (Option.some_get _).symm
    have hhi_eq : (buildOnes bits).hiSuper hj = hiIdx.val / rrrSuperblockSize := by
      simp only [hiSuper, buildOnes, hshift, hnext, ↓reduceDIte, hiIdx]
    have hj_lt_next : j < (b + 1) * selectSampleRate := by
      have hdm : b * selectSampleRate + j % selectSampleRate = j := by
        simpa [b, Nat.mul_comm] using Nat.div_add_mod j selectSampleRate
      have hmod := Nat.mod_lt j hR
      rw [Nat.succ_mul]
      omega
    have hidx_le : idx.val / rrrSuperblockSize ≤ hiIdx.val / rrrSuperblockSize :=
      Nat.div_le_div_right (le_of_lt (select1_strictMono bits hj_lt_next hidx hhiIdx_eq))
    have hhi_lt_sb : hiIdx.val / rrrSuperblockSize < rrrNumSuperblocks N :=
      div_lt_numBlocks hiIdx.isLt hS
    have hhi_rank :
        j < rank1Prefix bits ((hiIdx.val / rrrSuperblockSize + 1) * rrrSuperblockSize) := by
      have hle_end : hiIdx.val + 1 ≤ (hiIdx.val / rrrSuperblockSize + 1) * rrrSuperblockSize := by
        have hdm :
            hiIdx.val / rrrSuperblockSize * rrrSuperblockSize + hiIdx.val % rrrSuperblockSize =
              hiIdx.val := by
          simpa [Nat.mul_comm] using Nat.div_add_mod hiIdx.val rrrSuperblockSize
        have hmod := Nat.mod_lt hiIdx.val hS
        rw [Nat.succ_mul]
        omega
      have hmono := rank1Prefix_mono bits hle_end
      rw [← rank1_eq_rank1Prefix_succ, select1_rank1 bits hhiIdx_eq] at hmono
      omega
    dsimp only
    rw [hlo_eq, hhi_eq]
    exact ⟨hlo_le, hidx_le, hhi_lt_sb, hlo_rank, hhi_rank⟩
  · have hhi_eq : (buildOnes bits).hiSuper hj = rrrNumSuperblocks N - 1 := by
      simp only [hiSuper, buildOnes, hshift, hnext, ↓reduceDIte]
    have hidx_lt : idx.val / rrrSuperblockSize < rrrNumSuperblocks N :=
      div_lt_numBlocks idx.isLt hS
    have hhi_rank :
        j < rank1Prefix bits (((rrrNumSuperblocks N - 1) + 1) * rrrSuperblockSize) := by
      rw [Nat.sub_add_cancel hNumSB_pos, rank1Prefix_of_ge bits (le_rrrNumSuperblocks_mul N)]
      exact hj
    dsimp only
    rw [hlo_eq, hhi_eq]
    exact ⟨hlo_le, by omega, Nat.sub_lt hNumSB_pos Nat.zero_lt_one, hlo_rank, hhi_rank⟩

/-- Symmetric superblock window bracketing for 0-bit selection (`main.tex:146`). -/
theorem buildZeros_window {N : ℕ} (bits : BitString N) {j : ℕ}
    (hj : j < N - BitString.weight bits) {idx : Fin N} (hidx : select0 bits j = some idx) :
    let s := buildZeros bits
    let lo := s.loSuper hj
    let hi := s.hiSuper hj
    lo ≤ idx.val / rrrSuperblockSize ∧
      idx.val / rrrSuperblockSize ≤ hi ∧
      hi < rrrNumSuperblocks N ∧
      lo * rrrSuperblockSize - rank1Prefix bits (lo * rrrSuperblockSize) ≤ j ∧
      j < (hi + 1) * rrrSuperblockSize - rank1Prefix bits ((hi + 1) * rrrSuperblockSize) := by
  have hw_not : BitString.weight (fun k ↦ !bits k) = N - BitString.weight bits := by
    simpa [Fintype.card_fin] using BitString.weight_not bits
  have hj' : j < BitString.weight (fun k ↦ !bits k) := hw_not.symm ▸ hj
  have hidx' : select1 (fun k ↦ !bits k) j = some idx := (select0_eq_select1_not bits j) ▸ hidx
  have hwin := buildOnes_window (fun k ↦ !bits k) hj' hidx'
  have hlo_eq : (buildZeros bits).loSuper hj =
      (buildOnes (fun k ↦ !bits k)).loSuper hj' := by
    simp only [loSuper, buildZeros, buildOnes, hw_not, select0_eq_select1_not]
  have hhi_eq : (buildZeros bits).hiSuper hj =
      (buildOnes (fun k ↦ !bits k)).hiSuper hj' := by
    simp only [hiSuper, buildZeros, buildOnes, hw_not, select0_eq_select1_not]
  have hlo_le : (buildZeros bits).loSuper hj ≤ idx.val / rrrSuperblockSize := by
    rw [hlo_eq]; exact hwin.1
  have hhi_ge : idx.val / rrrSuperblockSize ≤ (buildZeros bits).hiSuper hj := by
    rw [hhi_eq]; exact hwin.2.1
  have hhi_lt : (buildZeros bits).hiSuper hj < rrrNumSuperblocks N := by
    rw [hhi_eq]; exact hwin.2.2.1
  have hlo_r0 : rank0Prefix bits ((buildZeros bits).loSuper hj * rrrSuperblockSize) ≤ j := by
    rw [rank0Prefix_eq_rank1Prefix_not, hlo_eq]
    exact hwin.2.2.2.1
  have hhi_r0 : j < rank0Prefix bits (((buildZeros bits).hiSuper hj + 1) * rrrSuperblockSize) := by
    rw [rank0Prefix_eq_rank1Prefix_not, hhi_eq]
    exact hwin.2.2.2.2
  have hlo_mul_le : (buildZeros bits).loSuper hj * rrrSuperblockSize ≤ N := by
    have hmul := Nat.mul_le_mul_right rrrSuperblockSize hlo_le
    have hdiv := Nat.div_mul_le_self idx.val rrrSuperblockSize
    omega
  have hlo_sub :
      (buildZeros bits).loSuper hj * rrrSuperblockSize -
          rank1Prefix bits ((buildZeros bits).loSuper hj * rrrSuperblockSize) =
        rank0Prefix bits ((buildZeros bits).loSuper hj * rrrSuperblockSize) := by
    have hadd := rank0Prefix_add_rank1Prefix bits ((buildZeros bits).loSuper hj * rrrSuperblockSize)
    rw [Nat.min_eq_right hlo_mul_le] at hadd
    omega
  have hhi_sub_ge :
      rank0Prefix bits (((buildZeros bits).hiSuper hj + 1) * rrrSuperblockSize) ≤
        ((buildZeros bits).hiSuper hj + 1) * rrrSuperblockSize -
          rank1Prefix bits (((buildZeros bits).hiSuper hj + 1) * rrrSuperblockSize) := by
    have hadd := rank0Prefix_add_rank1Prefix bits
      (((buildZeros bits).hiSuper hj + 1) * rrrSuperblockSize)
    have hmin := Nat.min_le_right N (((buildZeros bits).hiSuper hj + 1) * rrrSuperblockSize)
    omega
  exact ⟨hlo_le, hhi_ge, hhi_lt, hlo_sub ▸ hlo_r0, lt_of_lt_of_le hhi_r0 hhi_sub_ge⟩

end RRRSuperblockSampler

/-! ### Compressed `RRRBitVec` Data Structure (§3.3.2, §3.4, §5.3) -/

/-- Compressed RRR succinct bit vector (`b = 15`, 240-bit superblocks of 16 blocks, packed offset
bitstream, and coarse-grained `R = 256` superblock select samplers for 1-bits and 0-bits;
`main.tex:101-151, 296-348`). Stores zero raw bit-vector bits. -/
@[ext]
structure RRRBitVec (N : ℕ) where
  /-- 4-bit popcount class `c ∈ [0, 15]` for every 15-bit block (`main.tex:136`). -/
  classes : Fin (rrrPaddedBlocks N) → Fin (rrrBlockSize + 1)
  /-- Flat bit-packed offset stream of exact length `∑ b, W(classes b)` (`main.tex:136`). -/
  offsetStream : List Bool
  /-- 64-bit cumulative 1-bit rank at each 240-bit superblock boundary (with trailing sentinel).
  -/
  superblockRank : Fin (rrrNumSuperblocks N + 1) → ℕ
  /-- 64-bit pointer into `offsetStream` for the start of each superblock's packed offsets. -/
  superblockOffsetPtr : Fin (rrrNumSuperblocks N + 1) → ℕ
  /-- Total 1-bit count. -/
  onesCount : ℕ
  /-- Coarse-grained superblock sampler for `select₁` (`R = 256`, Equation (9)). -/
  select1Samples : RRRSuperblockSampler onesCount
  /-- Coarse-grained superblock sampler for `select₀` (`R = 256`, `main.tex:146`). -/
  select0Samples : RRRSuperblockSampler (N - onesCount)

namespace RRRBitVec

/-- Bit-packed offset slice for block `b` of `bits`. -/
def blockOffsetBits {N : ℕ} (bits : BitString N) (b : Fin (rrrPaddedBlocks N)) : List Bool :=
  let blk := extractRRRBlock bits b.val
  encodeNatBits (rrrOffsetWidth15 (BitString.weight blk)) (lexRank blk)

/-- Construct the compressed `RRRBitVec N` from raw bit string `bits`. -/
def build {N : ℕ} (bits : BitString N) : RRRBitVec N where
  classes b := rrrClass (extractRRRBlock bits b.val)
  offsetStream := (List.ofFn (blockOffsetBits bits)).flatten
  superblockRank s := rank1Prefix bits (s.val * rrrSuperblockSize)
  superblockOffsetPtr s :=
    ∑ b ∈ Finset.range (s.val * rrrSuperblockBlocks),
      rrrOffsetWidth15 (BitString.weight (extractRRRBlock bits b))
  onesCount := BitString.weight bits
  select1Samples := RRRSuperblockSampler.buildOnes bits
  select0Samples := RRRSuperblockSampler.buildZeros bits

/-- Bit offset inside `offsetStream` of block `b` computed from its enclosing superblock pointer
plus the preceding local block widths (`main.tex:136, 345`). -/
def blockBitOffset {N : ℕ} (rv : RRRBitVec N) (b : Fin (rrrPaddedBlocks N)) : ℕ :=
  let sbIdx := b.val / rrrSuperblockBlocks
  let localIdx := b.val % rrrSuperblockBlocks
  have hsb : sbIdx < rrrNumSuperblocks N + 1 := by
    have hlt := b.isLt
    unfold rrrPaddedBlocks at hlt
    have h16 : 0 < rrrSuperblockBlocks := rrrSuperblockBlocks_pos
    have hdiv : b.val / rrrSuperblockBlocks < rrrNumSuperblocks N :=
      (Nat.div_lt_iff_lt_mul h16).mpr hlt
    omega
  rv.superblockOffsetPtr ⟨sbIdx, hsb⟩ +
    ∑ m ∈ Finset.range localIdx,
      if hm : sbIdx * rrrSuperblockBlocks + m < rrrPaddedBlocks N then
        rrrOffsetWidth15 (rv.classes ⟨sbIdx * rrrSuperblockBlocks + m, hm⟩).val
      else 0

/-- Reconstruct a 15-bit block from its class, superblock offset pointer, and packed offset
bitstream (`main.tex:133, 136`). -/
def decodeBlock {N : ℕ} (rv : RRRBitVec N) (b : Fin (rrrPaddedBlocks N)) :
    BitString rrrBlockSize :=
  let c := (rv.classes b).val
  let w := rrrOffsetWidth15 c
  let ptr := rv.blockBitOffset b
  let o := decodeNatBits ((rv.offsetStream.drop ptr).take w)
  lexUnrank rrrBlockSize c o

/-- Exact packed offset stream length: equals `∑ b, W(classes b)` (`main.tex:113, 136`). -/
theorem offsetStream_length_build {N : ℕ} (bits : BitString N) :
    (build bits).offsetStream.length =
      ∑ b : Fin (rrrPaddedBlocks N), rrrOffsetWidth15 ((build bits).classes b).val := by
  unfold build
  dsimp only
  rw [flatten_length_eq_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [blockOffsetBits, length_encodeNatBits, rrrClass_val]

/-- `blockBitOffset` equals the exact prefix sum of offset bit-widths prior to block `b`. -/
theorem blockBitOffset_build {N : ℕ} (bits : BitString N) (b : Fin (rrrPaddedBlocks N)) :
    (build bits).blockBitOffset b =
      ∑ i ∈ Finset.range b.val,
        rrrOffsetWidth15 (BitString.weight (extractRRRBlock bits i)) := by
  unfold blockBitOffset build
  dsimp only
  set sb := b.val / rrrSuperblockBlocks
  set loc := b.val % rrrSuperblockBlocks
  have hdm : sb * rrrSuperblockBlocks + loc = b.val := by
    simpa [sb, loc, Nat.mul_comm] using Nat.div_add_mod b.val rrrSuperblockBlocks
  have hsum_loc :
      (∑ m ∈ Finset.range loc,
          if _ : sb * rrrSuperblockBlocks + m < rrrPaddedBlocks N then
            rrrOffsetWidth15 (rrrClass (extractRRRBlock bits (sb * rrrSuperblockBlocks + m))).val
          else 0) =
        ∑ m ∈ Finset.range loc,
          rrrOffsetWidth15 (BitString.weight (extractRRRBlock bits (sb * rrrSuperblockBlocks + m)))
        := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < loc := Finset.mem_range.mp hm
    have hlt_pad : sb * rrrSuperblockBlocks + m < rrrPaddedBlocks N := by
      have := b.isLt
      omega
    simp only [hlt_pad, ↓reduceDIte, rrrClass_val]
  rw [hsum_loc, ← Finset.sum_range_add, hdm]

/-- Lossless block decompression: decoding block `b` from the compressed `RRRBitVec` recovers
the exact original 15-bit block `extractRRRBlock bits b`. -/
theorem decodeBlock_build {N : ℕ} (bits : BitString N) (b : Fin (rrrPaddedBlocks N)) :
    (build bits).decodeBlock b = extractRRRBlock bits b.val := by
  unfold decodeBlock
  dsimp only
  rw [blockBitOffset_build]
  have hlen :
      (∑ i ∈ Finset.range b.val,
          rrrOffsetWidth15 (BitString.weight (extractRRRBlock bits i))) =
        ∑ i ∈ Finset.range b.val,
          if h : i < rrrPaddedBlocks N then (blockOffsetBits bits ⟨i, h⟩).length else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < rrrPaddedBlocks N := lt_trans (Finset.mem_range.mp hi) b.isLt
    simp only [hi_lt, ↓reduceDIte, blockOffsetBits, length_encodeNatBits]
  have hw_eq :
      rrrOffsetWidth15 ((build bits).classes b).val = (blockOffsetBits bits b).length := by
    simp only [build, blockOffsetBits, length_encodeNatBits, rrrClass_val]
  rw [hlen, hw_eq]
  change lexUnrank rrrBlockSize (rrrClass (extractRRRBlock bits b.val)).val
    (decodeNatBits (((List.ofFn (blockOffsetBits bits)).flatten.drop _).take _)) = _
  rw [rrrClass_val, flatten_drop_take_eq (blockOffsetBits bits) b]
  unfold blockOffsetBits
  dsimp only
  rw [decodeNatBits_encodeNatBits _ _ (lexRank_lt_two_pow_width15 _), lexUnrank_lexRank]

/-! ### `RRRBitVec` `rank₁` and `rank₀` Queries (with Boundary Zero-Offset Bypass) -/

/-- Execute `rank₁(B, i)` on `RRRBitVec` (`main.tex:124, 136, 243`):
1. read superblock cumulative 1-rank,
2. sum the 4-bit classes of preceding blocks in the superblock,
3. for the target block, bypass offset decoding completely when `c = 0` or `c = 15`, and otherwise
   decode the target block and compute its local prefix rank. -/
def queryRank1 {N : ℕ} (rv : RRRBitVec N) (i : Fin N) : ℕ :=
  have hS : 0 < rrrSuperblockSize := rrrSuperblockSize_pos
  have h15 : 0 < rrrBlockSize := rrrBlockSize_pos
  let sbIdx := i.val / rrrSuperblockSize
  let blkIdx := i.val / rrrBlockSize
  let localBlk := blkIdx % rrrSuperblockBlocks
  let localBit := i.val % rrrBlockSize
  have hsb_lt : sbIdx < rrrNumSuperblocks N := div_lt_numBlocks i.isLt hS
  have hblk_lt : blkIdx < rrrPaddedBlocks N := by
    unfold rrrPaddedBlocks
    have hmul : i.val < rrrNumSuperblocks N * rrrSuperblockSize :=
      lt_of_lt_of_le i.isLt (le_rrrNumSuperblocks_mul N)
    rw [← rrrSuperblockSize_eq, ← Nat.mul_assoc] at hmul
    exact (Nat.div_lt_iff_lt_mul h15).mpr hmul
  let blkFin : Fin (rrrPaddedBlocks N) := ⟨blkIdx, hblk_lt⟩
  let c := (rv.classes blkFin).val
  let inBlockRank :=
    if c = 0 then 0
    else if c = rrrBlockSize then localBit + 1
    else rank1 (rv.decodeBlock blkFin) ⟨localBit, Nat.mod_lt i.val h15⟩
  rv.superblockRank ⟨sbIdx, Nat.lt_succ_of_lt hsb_lt⟩ +
    (∑ m ∈ Finset.range localBlk,
      if hm : sbIdx * rrrSuperblockBlocks + m < rrrPaddedBlocks N then
        (rv.classes ⟨sbIdx * rrrSuperblockBlocks + m, hm⟩).val
      else 0) +
    inBlockRank

/-- Execute `rank₀(B, i)` on `RRRBitVec` via direct subtraction `(i + 1) - rank₁(B, i)`
without block decompression (Equation (7), `main.tex:142-144`). -/
def queryRank0 {N : ℕ} (rv : RRRBitVec N) (i : Fin N) : ℕ :=
  (i.val + 1) - rv.queryRank1 i

/-- Exactness of `RRRBitVec.queryRank1` (including the `c ∈ {0, 15}` zero-offset bypass). -/
theorem queryRank1_build {N : ℕ} (bits : BitString N) (i : Fin N) :
    (build bits).queryRank1 i = rank1 bits i := by
  unfold queryRank1
  dsimp only
  have h15 : 0 < rrrBlockSize := rrrBlockSize_pos
  set sbIdx := i.val / rrrSuperblockSize
  set blkIdx := i.val / rrrBlockSize
  set localBlk := blkIdx % rrrSuperblockBlocks
  set localBit := i.val % rrrBlockSize
  have hblk_lt : blkIdx < rrrPaddedBlocks N := by
    unfold rrrPaddedBlocks
    have hmul : i.val < rrrNumSuperblocks N * rrrSuperblockSize :=
      lt_of_lt_of_le i.isLt (le_rrrNumSuperblocks_mul N)
    rw [← rrrSuperblockSize_eq, ← Nat.mul_assoc] at hmul
    exact (Nat.div_lt_iff_lt_mul h15).mpr hmul
  have hsb_eq : sbIdx = blkIdx / rrrSuperblockBlocks := by
    dsimp [sbIdx, blkIdx]
    rw [← rrrSuperblockSize_eq, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  have hdm_blk : sbIdx * rrrSuperblockBlocks + localBlk = blkIdx := by
    rw [hsb_eq]
    simpa [localBlk, Nat.mul_comm] using Nat.div_add_mod blkIdx rrrSuperblockBlocks
  have hsum_cls :
      (∑ m ∈ Finset.range localBlk,
          if hm : sbIdx * rrrSuperblockBlocks + m < rrrPaddedBlocks N then
            ((build bits).classes ⟨sbIdx * rrrSuperblockBlocks + m, hm⟩).val
          else 0) =
        rangePopcount bits (sbIdx * rrrSuperblockSize) (blkIdx * rrrBlockSize) := by
    have hcongr :
        (∑ m ∈ Finset.range localBlk,
            if hm : sbIdx * rrrSuperblockBlocks + m < rrrPaddedBlocks N then
              ((build bits).classes ⟨sbIdx * rrrSuperblockBlocks + m, hm⟩).val
            else 0) =
          ∑ m ∈ Finset.range localBlk,
            BitString.weight (extractRRRBlock bits (sbIdx * rrrSuperblockBlocks + m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < localBlk := Finset.mem_range.mp hm
      have hlt_pad : sbIdx * rrrSuperblockBlocks + m < rrrPaddedBlocks N := by omega
      simp only [hlt_pad, ↓reduceDIte, build, rrrClass_val]
    rw [hcongr, sum_weight_extractRRRBlock, hdm_blk, Nat.mul_assoc, rrrSuperblockSize_eq]
  have hin_blk :
      (if ((build bits).classes ⟨blkIdx, hblk_lt⟩).val = 0 then 0
        else if ((build bits).classes ⟨blkIdx, hblk_lt⟩).val = rrrBlockSize then localBit + 1
        else rank1 ((build bits).decodeBlock ⟨blkIdx, hblk_lt⟩) ⟨localBit, Nat.mod_lt i.val h15⟩) =
        rangePopcount bits (blkIdx * rrrBlockSize) (i.val + 1) := by
    have hblk_rank :
        rank1 (extractRRRBlock bits blkIdx) ⟨localBit, Nat.mod_lt i.val h15⟩ =
          rangePopcount bits (blkIdx * rrrBlockSize) (i.val + 1) := by
      rw [rank1_extractRRRBlock_eq]
      have hdm : blkIdx * rrrBlockSize + localBit = i.val := by
        simpa [blkIdx, localBit, Nat.mul_comm] using Nat.div_add_mod i.val rrrBlockSize
      rw [hdm]
    split_ifs with hc0 hc15
    · have hw0 : BitString.weight (extractRRRBlock bits blkIdx) = 0 := by
        simpa [build, rrrClass_val] using hc0
      rw [← hblk_rank, rank1_of_class_zero hw0]
    · have hw15 : BitString.weight (extractRRRBlock bits blkIdx) = rrrBlockSize := by
        simpa [build, rrrClass_val] using hc15
      rw [← hblk_rank, rank1_of_class_full hw15]
    · rw [decodeBlock_build, hblk_rank]
  rw [hsum_cls, hin_blk]
  change rank1Prefix bits (sbIdx * rrrSuperblockSize) +
      rangePopcount bits (sbIdx * rrrSuperblockSize) (blkIdx * rrrBlockSize) +
      rangePopcount bits (blkIdx * rrrBlockSize) (i.val + 1) = rank1 bits i
  have hle1 : sbIdx * rrrSuperblockSize ≤ blkIdx * rrrBlockSize := by
    rw [← rrrSuperblockSize_eq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hle2 : blkIdx * rrrBlockSize ≤ i.val + 1 := by
    have hdiv := Nat.div_mul_le_self i.val rrrBlockSize
    dsimp [blkIdx]
    omega
  rw [← rank1Prefix_eq_add_rangePopcount bits hle1,
    ← rank1Prefix_eq_add_rangePopcount bits hle2,
    rank1_eq_rank1Prefix_succ]

/-- Exactness of `RRRBitVec.queryRank0` via subtraction (Equation (7), `main.tex:142-144`). -/
theorem queryRank0_build {N : ℕ} (bits : BitString N) (i : Fin N) :
    (build bits).queryRank0 i = rank0 bits i := by
  rw [queryRank0, queryRank1_build, rank0_eq_sub_rank1]

/-! ### `RRRBitVec` Sampled `select₁` and Class-Complement `select₀` (§3.4 Eq. (8), §5.3 Eq. (9)) -/

/-- Scan sequentially through the 16 blocks of a superblock to find the first local block index
`r ∈ [0, 15]` whose cumulative count strictly exceeds `rem` (reading only block classes, never
decompressing non-target blocks; `main.tex:345`). -/
def scanBlocks (blockCount : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, r, rem => (r, rem)
  | fuel + 1, r, rem =>
    let c := blockCount r
    if rem < c then
      (r, rem)
    else
      scanBlocks blockCount fuel (r + 1) (rem - c)

private theorem scanBlocks_spec (blockCount : ℕ → ℕ) :
    ∀ (fuel r rem : ℕ), rem < ∑ m ∈ Finset.range fuel, blockCount (r + m) →
      let res := scanBlocks blockCount fuel r rem
      r ≤ res.1 ∧ res.1 < r + fuel ∧
        res.2 < blockCount res.1 ∧
        (∑ m ∈ Finset.range (res.1 - r), blockCount (r + m)) + res.2 = rem
  | 0, _, _, h => by simp at h
  | fuel + 1, r, rem, h => by
    unfold scanBlocks
    dsimp only
    split_ifs with hlt
    · refine ⟨le_rfl, by omega, hlt, by simp⟩
    · have hsum_split :
          (∑ m ∈ Finset.range (fuel + 1), blockCount (r + m)) =
            blockCount r + ∑ m ∈ Finset.range fuel, blockCount (r + 1 + m) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, Nat.add_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1
        omega
      rw [hsum_split] at h
      have hrem' : rem - blockCount r < ∑ m ∈ Finset.range fuel, blockCount (r + 1 + m) := by omega
      have ih := scanBlocks_spec blockCount fuel (r + 1) (rem - blockCount r) hrem'
      set res := scanBlocks blockCount fuel (r + 1) (rem - blockCount r)
      have hsub_eq : res.1 - r = (res.1 - (r + 1)) + 1 := by omega
      have hsum_back :
          (∑ m ∈ Finset.range (res.1 - r), blockCount (r + m)) =
            blockCount r + ∑ m ∈ Finset.range (res.1 - (r + 1)), blockCount (r + 1 + m) := by
        rw [hsub_eq, Finset.sum_range_succ']
        simp only [Nat.add_zero, Nat.add_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1
        omega
      refine ⟨by omega, by omega, ih.2.2.1, ?_⟩
      rw [hsum_back]
      have := ih.2.2.2
      omega

/-- Execute `select₁(B, j)` on `RRRBitVec` (`main.tex:296-302, 345`):
1. look up `[lo_super, hi_super] = [samples[j >>> 8], samples[(j >>> 8) + 1]]` (Equation (9)),
2. binary search `superblockRank` over `[lo_super, hi_super]` to find the target superblock `s*`,
3. scan the 16 4-bit block classes in `s*` without decoding offsets, and
4. decode only the single target block and select the remaining 1-bit inside it. -/
def querySelect1 {N : ℕ} (rv : RRRBitVec N) (j : ℕ) : Option (Fin N) :=
  if hj : j < rv.onesCount then
    let lo := rv.select1Samples.loSuper hj
    let hi := rv.select1Samples.hiSuper hj
    let sbEndRank : ℕ → ℕ := fun s ↦
      if hs : s + 1 < rrrNumSuperblocks N + 1 then rv.superblockRank ⟨s + 1, hs⟩ else rv.onesCount
    let sb := lowerBound sbEndRank j lo hi
    if hsb : sb < rrrNumSuperblocks N then
      let rem0 := j - rv.superblockRank ⟨sb, Nat.lt_succ_of_lt hsb⟩
      let blkCount : ℕ → ℕ := fun r ↦
        if hr : sb * rrrSuperblockBlocks + r < rrrPaddedBlocks N then
          (rv.classes ⟨sb * rrrSuperblockBlocks + r, hr⟩).val
        else 0
      let (locBlk, rem1) := scanBlocks blkCount rrrSuperblockBlocks 0 rem0
      let gBlk := sb * rrrSuperblockBlocks + locBlk
      if hg : gBlk < rrrPaddedBlocks N then
        match select1 (rv.decodeBlock ⟨gBlk, hg⟩) rem1 with
        | some locBit =>
          let pos := gBlk * rrrBlockSize + locBit.val
          if hpos : pos < N then some ⟨pos, hpos⟩ else none
        | none => none
      else none
    else none
  else none

/-- Execute `select₀(B, j)` on `RRRBitVec` using the **same `classes` array** via the class
complement `15 - c` (Equation (8), `main.tex:146-150`) and `select0Samples`. -/
def querySelect0 {N : ℕ} (rv : RRRBitVec N) (j : ℕ) : Option (Fin N) :=
  if hj : j < N - rv.onesCount then
    let lo := rv.select0Samples.loSuper hj
    let hi := rv.select0Samples.hiSuper hj
    let sbEndZeroRank : ℕ → ℕ := fun s ↦
      if hs : s + 1 < rrrNumSuperblocks N + 1 then
        (s + 1) * rrrSuperblockSize - rv.superblockRank ⟨s + 1, hs⟩
      else
        rrrNumSuperblocks N * rrrSuperblockSize - rv.onesCount
    let sb := lowerBound sbEndZeroRank j lo hi
    if hsb : sb < rrrNumSuperblocks N then
      let rem0 := j - (sb * rrrSuperblockSize - rv.superblockRank ⟨sb, Nat.lt_succ_of_lt hsb⟩)
      -- Class complement `15 - c` (Equation (8), `main.tex:148`): zero extra class storage!
      let blkZeroCount : ℕ → ℕ := fun r ↦
        if hr : sb * rrrSuperblockBlocks + r < rrrPaddedBlocks N then
          rrrBlockSize - (rv.classes ⟨sb * rrrSuperblockBlocks + r, hr⟩).val
        else 0
      let (locBlk, rem1) := scanBlocks blkZeroCount rrrSuperblockBlocks 0 rem0
      let gBlk := sb * rrrSuperblockBlocks + locBlk
      if hg : gBlk < rrrPaddedBlocks N then
        match select0 (rv.decodeBlock ⟨gBlk, hg⟩) rem1 with
        | some locBit =>
          let pos := gBlk * rrrBlockSize + locBit.val
          if hpos : pos < N then some ⟨pos, hpos⟩ else none
        | none => none
      else none
    else none
  else none

/-- **Equation (9)** (`main.tex:298`): `RRRBitVec`'s superblock sampler brackets the target
superblock `idx / 240` for `select1`. -/
theorem select1_superblock_window {N : ℕ} (bits : BitString N) {j : ℕ}
    (hj : j < (build bits).onesCount) {idx : Fin N} (hidx : select1 bits j = some idx) :
    (build bits).select1Samples.loSuper hj ≤ idx.val / rrrSuperblockSize ∧
      idx.val / rrrSuperblockSize ≤ (build bits).select1Samples.hiSuper hj := by
  have h := RRRSuperblockSampler.buildOnes_window bits hj hidx
  exact ⟨h.1, h.2.1⟩

/-- Exactness of `RRRBitVec.querySelect1`: superblock sampling + localized binary search +
class-only block scan + single target-block decompression returns exact `select1 bits j`. -/
theorem querySelect1_build {N : ℕ} (bits : BitString N) (j : ℕ) :
    (build bits).querySelect1 j = select1 bits j := by
  unfold querySelect1
  by_cases hj : j < (build bits).onesCount
  · simp only [hj, ↓reduceDIte]
    have hj_w : j < BitString.weight bits := hj
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp ((select1_isSome_iff bits j).mpr hj_w)
    have hwin := RRRSuperblockSampler.buildOnes_window bits hj_w hidx
    set lo := (build bits).select1Samples.loSuper hj
    set hi := (build bits).select1Samples.hiSuper hj
    set sbEndRank : ℕ → ℕ := fun s ↦
      if hs : s + 1 < rrrNumSuperblocks N + 1 then
        (build bits).superblockRank ⟨s + 1, hs⟩
      else (build bits).onesCount
    have hf_eq : ∀ s, sbEndRank s = rank1Prefix bits ((s + 1) * rrrSuperblockSize) := by
      intro s
      by_cases hs : s + 1 < rrrNumSuperblocks N + 1
      · simp only [sbEndRank, hs, ↓reduceDIte, build]
      · simp only [sbEndRank, hs, ↓reduceDIte, build]
        have hge : N ≤ (s + 1) * rrrSuperblockSize :=
          le_trans (le_rrrNumSuperblocks_mul N) (Nat.mul_le_mul_right _ (by omega))
        exact (rank1Prefix_of_ge bits hge).symm
    have hf_mono : Monotone sbEndRank := by
      intro a b hab
      rw [hf_eq a, hf_eq b]
      exact rank1Prefix_mono bits (Nat.mul_le_mul_right _ (Nat.add_le_add_right hab 1))
    have hle : lo ≤ hi := le_trans hwin.1 hwin.2.1
    have hlo_lt : ∀ k < lo, sbEndRank k ≤ j := by
      intro k hk
      rw [hf_eq k]
      exact (rank1Prefix_mono bits (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk))).trans
        hwin.2.2.2.1
    have hhi_gt : j < sbEndRank hi := by
      rw [hf_eq hi]
      exact hwin.2.2.2.2
    set sb := lowerBound sbEndRank j lo hi
    have hmem := lowerBound_mem_Icc sbEndRank j lo hi hle
    have hsb_lt : sb < rrrNumSuperblocks N := lt_of_le_of_lt hmem.2 hwin.2.2.1
    have hspec := lowerBound_spec hf_mono j lo hi hle hlo_lt hhi_gt
    have hsb_lo_le : rank1Prefix bits (sb * rrrSuperblockSize) ≤ j := by
      cases hsb_val : sb with
      | zero => simp only [Nat.zero_mul, rank1Prefix_zero, Nat.zero_le]
      | succ s' =>
        have hlt : s' < sb := by omega
        have hle' := hspec.2 s' hlt
        rw [hf_eq s'] at hle'
        exact hle'
    have hsb_hi_gt : j < rank1Prefix bits ((sb + 1) * rrrSuperblockSize) := by
      rw [← hf_eq sb]
      exact hspec.1
    set rem0 := j - (build bits).superblockRank ⟨sb, Nat.lt_succ_of_lt hsb_lt⟩
    set blkCount : ℕ → ℕ := fun r ↦
      if hr : sb * rrrSuperblockBlocks + r < rrrPaddedBlocks N then
        ((build bits).classes ⟨sb * rrrSuperblockBlocks + r, hr⟩).val
      else 0
    have hbc_eq : ∀ r < rrrSuperblockBlocks,
        blkCount r = BitString.weight (extractRRRBlock bits (sb * rrrSuperblockBlocks + r)) := by
      intro r hr
      have hlt_pad : sb * rrrSuperblockBlocks + r < rrrPaddedBlocks N := by
        unfold rrrPaddedBlocks
        have h1 : (sb + 1) * rrrSuperblockBlocks ≤ rrrNumSuperblocks N * rrrSuperblockBlocks :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsb_lt)
        rw [Nat.succ_mul] at h1
        omega
      simp only [blkCount, hlt_pad, ↓reduceDIte, build, rrrClass_val]
    have hrem0_lt : rem0 < ∑ m ∈ Finset.range rrrSuperblockBlocks, blkCount (0 + m) := by
      have hsum_eq :
          (∑ m ∈ Finset.range rrrSuperblockBlocks, blkCount (0 + m)) =
            rangePopcount bits (sb * rrrSuperblockSize) ((sb + 1) * rrrSuperblockSize) := by
        have hc :
            (∑ m ∈ Finset.range rrrSuperblockBlocks, blkCount (0 + m)) =
              ∑ m ∈ Finset.range rrrSuperblockBlocks,
                BitString.weight (extractRRRBlock bits (sb * rrrSuperblockBlocks + m)) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Nat.zero_add, hbc_eq m (Finset.mem_range.mp hm)]
        rw [hc, sum_weight_extractRRRBlock, Nat.mul_assoc, rrrSuperblockSize_eq,
          ← Nat.succ_mul, Nat.mul_assoc, rrrSuperblockSize_eq]
      rw [hsum_eq]
      have htele := rank1Prefix_eq_add_rangePopcount bits
        (Nat.mul_le_mul_right rrrSuperblockSize (Nat.le_succ sb))
      simp only [Nat.succ_eq_add_one] at htele
      change j - rank1Prefix bits (sb * rrrSuperblockSize) < _
      omega
    have hscan := scanBlocks_spec blkCount rrrSuperblockBlocks 0 rem0 hrem0_lt
    set res := scanBlocks blkCount rrrSuperblockBlocks 0 rem0
    set locBlk := res.1
    set rem1 := res.2
    have hloc_lt : locBlk < rrrSuperblockBlocks := by omega
    have hg_lt : sb * rrrSuperblockBlocks + locBlk < rrrPaddedBlocks N := by
      unfold rrrPaddedBlocks
      have h1 : (sb + 1) * rrrSuperblockBlocks ≤ rrrNumSuperblocks N * rrrSuperblockBlocks :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsb_lt)
      rw [Nat.succ_mul] at h1
      omega
    set gBlk := sb * rrrSuperblockBlocks + locBlk
    change (if sb < rrrNumSuperblocks N then
      if hg : gBlk < rrrPaddedBlocks N then
        match select1 ((build bits).decodeBlock ⟨gBlk, hg⟩) rem1 with
        | some locBit =>
          if hpos : gBlk * rrrBlockSize + locBit.val < N then
            some ⟨gBlk * rrrBlockSize + locBit.val, hpos⟩
          else none
        | none => none
      else none
    else none) = select1 bits j
    simp only [hsb_lt, hg_lt, ↓reduceIte, ↓reduceDIte]
    rw [decodeBlock_build]
    have hrem1_lt : rem1 < BitString.weight (extractRRRBlock bits gBlk) := by
      have h := hscan.2.2.1
      rwa [hbc_eq locBlk hloc_lt] at h
    obtain ⟨locBit, hlocBit⟩ := Option.isSome_iff_exists.mp
      ((select1_isSome_iff (extractRRRBlock bits gBlk) rem1).mpr hrem1_lt)
    rw [hlocBit]
    have hbit_true : (extractRRRBlock bits gBlk) locBit = true :=
      select1_sound _ hlocBit
    have hpos_lt : gBlk * rrrBlockSize + locBit.val < N := by
      unfold extractRRRBlock at hbit_true
      split_ifs at hbit_true with hlt
      exact hlt
    have hbits_true : bits ⟨gBlk * rrrBlockSize + locBit.val, hpos_lt⟩ = true := by
      unfold extractRRRBlock at hbit_true
      simp only [hpos_lt, ↓reduceDIte] at hbit_true
      exact hbit_true
    simp only [hpos_lt, ↓reduceDIte]
    -- Show `rank1Prefix bits (gBlk * 15 + locBit) = j` to finish via `select1_eq_some_iff`.
    have hpref_blk :
        rank1Prefix bits (gBlk * rrrBlockSize) =
          rank1Prefix bits (sb * rrrSuperblockSize) +
            ∑ m ∈ Finset.range locBlk, blkCount (0 + m) := by
      have hc :
          (∑ m ∈ Finset.range locBlk, blkCount (0 + m)) =
            ∑ m ∈ Finset.range locBlk,
              BitString.weight (extractRRRBlock bits (sb * rrrSuperblockBlocks + m)) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Nat.zero_add, hbc_eq m (lt_trans (Finset.mem_range.mp hm) hloc_lt)]
      rw [hc, sum_weight_extractRRRBlock, Nat.mul_assoc, rrrSuperblockSize_eq,
        ← rank1Prefix_eq_add_rangePopcount bits (by
          rw [← rrrSuperblockSize_eq, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))]
    have hpref_pos :
        rank1Prefix bits (gBlk * rrrBlockSize + locBit.val) = j := by
      have hloc_rank := select1_rank1Prefix (extractRRRBlock bits gBlk) hlocBit
      have hrange :
          rank1Prefix (extractRRRBlock bits gBlk) locBit.val =
            rangePopcount bits (gBlk * rrrBlockSize) (gBlk * rrrBlockSize + locBit.val) := by
        have hsucc1 := rank1Prefix_succ (extractRRRBlock bits gBlk) locBit
        have hsucc2 := rank1Prefix_succ bits ⟨gBlk * rrrBlockSize + locBit.val, hpos_lt⟩
        have hfull := rank1_extractRRRBlock_eq bits gBlk locBit
        rw [rank1_eq_rank1Prefix_succ] at hfull
        have htele1 := rank1Prefix_eq_add_rangePopcount bits
          (Nat.le_add_right (gBlk * rrrBlockSize) locBit.val)
        have htele2 := rank1Prefix_eq_add_rangePopcount bits
          (Nat.le_trans (Nat.le_add_right (gBlk * rrrBlockSize) locBit.val) (Nat.le_succ _))
        rw [hbit_true, Bool.toNat_true] at hsucc1
        rw [hbits_true, Bool.toNat_true] at hsucc2
        dsimp only at hsucc2
        simp only [Nat.succ_eq_add_one] at htele2
        omega
      rw [rank1Prefix_eq_add_rangePopcount bits (Nat.le_add_right _ _), hpref_blk, ← hrange,
        hloc_rank]
      have h4 := hscan.2.2.2
      simp only [Nat.sub_zero] at h4
      have hrem_def : rem0 = j - rank1Prefix bits (sb * rrrSuperblockSize) := rfl
      rw [hrem_def] at h4
      dsimp only [locBlk, rem1]
      omega
    symm
    exact (select1_eq_some_iff bits j ⟨gBlk * rrrBlockSize + locBit.val, hpos_lt⟩).mpr
      ⟨hbits_true, hpref_pos⟩
  · simp only [hj, ↓reduceDIte]
    exact ((select1_eq_none_iff bits j).mpr (not_lt.mp hj)).symm

/-- Exactness of `RRRBitVec.querySelect0` using the shared `classes` array via class complement
`15 - c` (Equation (8), `main.tex:146-150`). -/
theorem querySelect0_build {N : ℕ} (bits : BitString N) (j : ℕ) :
    (build bits).querySelect0 j = select0 bits j := by
  unfold querySelect0
  by_cases hj : j < N - (build bits).onesCount
  · simp only [hj, ↓reduceDIte]
    have hj_w : j < N - BitString.weight bits := hj
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp ((select0_isSome_iff bits j).mpr hj_w)
    have hwin := RRRSuperblockSampler.buildZeros_window bits hj_w hidx
    set lo := (build bits).select0Samples.loSuper hj
    set hi := (build bits).select0Samples.hiSuper hj
    set sbEndZeroRank : ℕ → ℕ := fun s ↦
      if hs : s + 1 < rrrNumSuperblocks N + 1 then
        (s + 1) * rrrSuperblockSize - (build bits).superblockRank ⟨s + 1, hs⟩
      else
        rrrNumSuperblocks N * rrrSuperblockSize - (build bits).onesCount
    have hf_eq : ∀ s < rrrNumSuperblocks N,
        sbEndZeroRank s =
          (s + 1) * rrrSuperblockSize - rank1Prefix bits ((s + 1) * rrrSuperblockSize) := by
      intro s hs
      have hs' : s + 1 < rrrNumSuperblocks N + 1 := Nat.succ_lt_succ hs
      simp only [sbEndZeroRank, hs', ↓reduceDIte, build]
    have hzero_mono : Monotone (fun m ↦ m - rank1Prefix bits m) := by
      intro a b hab
      dsimp only
      have htele := rank1Prefix_eq_add_rangePopcount bits hab
      have hle := rangePopcount_le bits a b
      omega
    have hf_mono : Monotone sbEndZeroRank := by
      intro a b hab
      by_cases hb : b < rrrNumSuperblocks N
      · have ha : a < rrrNumSuperblocks N := lt_of_le_of_lt hab hb
        rw [hf_eq a ha, hf_eq b hb]
        exact hzero_mono (Nat.mul_le_mul_right _ (Nat.add_le_add_right hab 1))
      · by_cases ha : a < rrrNumSuperblocks N
        · rw [hf_eq a ha]
          have hb' : ¬ (b + 1 < rrrNumSuperblocks N + 1) := by omega
          simp only [sbEndZeroRank, hb', ↓reduceDIte, build]
          rw [← rank1Prefix_of_ge bits (le_rrrNumSuperblocks_mul N)]
          exact hzero_mono (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ha))
        · have ha' : ¬ (a + 1 < rrrNumSuperblocks N + 1) := by omega
          have hb' : ¬ (b + 1 < rrrNumSuperblocks N + 1) := by omega
          simp only [sbEndZeroRank, ha', hb', ↓reduceDIte, le_rfl]
    have hle : lo ≤ hi := le_trans hwin.1 hwin.2.1
    have hlo_lt : ∀ k < lo, sbEndZeroRank k ≤ j := by
      intro k hk
      have hk_sb : k < rrrNumSuperblocks N := lt_of_lt_of_le hk (le_trans hle (le_of_lt hwin.2.2.1))
      rw [hf_eq k hk_sb]
      exact (hzero_mono (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk))).trans hwin.2.2.2.1
    have hhi_gt : j < sbEndZeroRank hi := by
      rw [hf_eq hi hwin.2.2.1]
      exact hwin.2.2.2.2
    set sb := lowerBound sbEndZeroRank j lo hi
    have hmem := lowerBound_mem_Icc sbEndZeroRank j lo hi hle
    have hsb_lt : sb < rrrNumSuperblocks N := lt_of_le_of_lt hmem.2 hwin.2.2.1
    have hspec := lowerBound_spec hf_mono j lo hi hle hlo_lt hhi_gt
    have hsb_lo_le :
        sb * rrrSuperblockSize - rank1Prefix bits (sb * rrrSuperblockSize) ≤ j := by
      cases hsb_val : sb with
      | zero =>
        simp only [Nat.zero_mul, rank1Prefix_zero, Nat.sub_zero, Nat.zero_le]
      | succ s' =>
        have hlt : s' < sb := by omega
        have hs'_sb : s' < rrrNumSuperblocks N := lt_trans hlt hsb_lt
        have hle' := hspec.2 s' hlt
        rw [hf_eq s' hs'_sb] at hle'
        exact hle'
    have hsb_hi_gt :
        j < (sb + 1) * rrrSuperblockSize - rank1Prefix bits ((sb + 1) * rrrSuperblockSize) := by
      rw [← hf_eq sb hsb_lt]
      exact hspec.1
    set rem0 :=
      j - (sb * rrrSuperblockSize - (build bits).superblockRank ⟨sb, Nat.lt_succ_of_lt hsb_lt⟩)
    set blkZeroCount : ℕ → ℕ := fun r ↦
      if hr : sb * rrrSuperblockBlocks + r < rrrPaddedBlocks N then
        rrrBlockSize - ((build bits).classes ⟨sb * rrrSuperblockBlocks + r, hr⟩).val
      else 0
    have hbzc_eq : ∀ r < rrrSuperblockBlocks,
        blkZeroCount r =
          rrrBlockSize - BitString.weight (extractRRRBlock bits (sb * rrrSuperblockBlocks + r)) :=
      by
        intro r hr
        have hlt_pad : sb * rrrSuperblockBlocks + r < rrrPaddedBlocks N := by
          unfold rrrPaddedBlocks
          have h1 : (sb + 1) * rrrSuperblockBlocks ≤ rrrNumSuperblocks N * rrrSuperblockBlocks :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsb_lt)
          rw [Nat.succ_mul] at h1
          omega
        simp only [blkZeroCount, hlt_pad, ↓reduceDIte, build, rrrClass_val]
    have hsum_zero_prefix : ∀ k ≤ rrrSuperblockBlocks,
        (∑ m ∈ Finset.range k, blkZeroCount (0 + m)) =
          k * rrrBlockSize -
            rangePopcount bits (sb * rrrSuperblockSize)
              ((sb * rrrSuperblockBlocks + k) * rrrBlockSize) := by
      intro k hk
      have hc :
          (∑ m ∈ Finset.range k, blkZeroCount (0 + m)) +
            (∑ m ∈ Finset.range k,
              BitString.weight (extractRRRBlock bits (sb * rrrSuperblockBlocks + m))) =
            k * rrrBlockSize := by
        rw [← Finset.sum_add_distrib]
        have hterm :
            (∑ m ∈ Finset.range k,
                (blkZeroCount (0 + m) +
                  BitString.weight (extractRRRBlock bits (sb * rrrSuperblockBlocks + m)))) =
              ∑ _m ∈ Finset.range k, rrrBlockSize := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_lt : m < rrrSuperblockBlocks := lt_of_lt_of_le (Finset.mem_range.mp hm) hk
          rw [Nat.zero_add, hbzc_eq m hm_lt]
          have hle_w := BitString.weight_le_length
            (extractRRRBlock bits (sb * rrrSuperblockBlocks + m))
          omega
        rw [hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [sum_weight_extractRRRBlock, Nat.mul_assoc, rrrSuperblockSize_eq] at hc
      omega
    have hrem0_lt : rem0 < ∑ m ∈ Finset.range rrrSuperblockBlocks, blkZeroCount (0 + m) := by
      rw [hsum_zero_prefix rrrSuperblockBlocks le_rfl]
      rw [rrrSuperblockSize_eq, ← Nat.succ_mul, Nat.mul_assoc, rrrSuperblockSize_eq]
      have htele := rank1Prefix_eq_add_rangePopcount bits
        (Nat.mul_le_mul_right rrrSuperblockSize (Nat.le_succ sb))
      simp only [Nat.succ_eq_add_one] at htele ⊢
      have hrle1 := rank1Prefix_le bits (sb * rrrSuperblockSize)
      have hrle2 := rangePopcount_le bits (sb * rrrSuperblockSize) ((sb + 1) * rrrSuperblockSize)
      have hmul_sub : (sb + 1) * rrrSuperblockSize - sb * rrrSuperblockSize = rrrSuperblockSize :=
        by rw [Nat.succ_mul]; omega
      change j - (sb * rrrSuperblockSize - rank1Prefix bits (sb * rrrSuperblockSize)) < _
      omega
    have hscan := scanBlocks_spec blkZeroCount rrrSuperblockBlocks 0 rem0 hrem0_lt
    set res := scanBlocks blkZeroCount rrrSuperblockBlocks 0 rem0
    set locBlk := res.1
    set rem1 := res.2
    have hloc_lt : locBlk < rrrSuperblockBlocks := by omega
    have hg_lt : sb * rrrSuperblockBlocks + locBlk < rrrPaddedBlocks N := by
      unfold rrrPaddedBlocks
      have h1 : (sb + 1) * rrrSuperblockBlocks ≤ rrrNumSuperblocks N * rrrSuperblockBlocks :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsb_lt)
      rw [Nat.succ_mul] at h1
      omega
    set gBlk := sb * rrrSuperblockBlocks + locBlk
    change (if sb < rrrNumSuperblocks N then
      if hg : gBlk < rrrPaddedBlocks N then
        match select0 ((build bits).decodeBlock ⟨gBlk, hg⟩) rem1 with
        | some locBit =>
          if hpos : gBlk * rrrBlockSize + locBit.val < N then
            some ⟨gBlk * rrrBlockSize + locBit.val, hpos⟩
          else none
        | none => none
      else none
    else none) = select0 bits j
    simp only [hsb_lt, hg_lt, ↓reduceIte, ↓reduceDIte]
    rw [decodeBlock_build]
    have hrem1_lt : rem1 < rrrBlockSize - BitString.weight (extractRRRBlock bits gBlk) := by
      have h := hscan.2.2.1
      rwa [hbzc_eq locBlk hloc_lt] at h
    obtain ⟨locBit, hlocBit⟩ := Option.isSome_iff_exists.mp
      ((select0_isSome_iff (extractRRRBlock bits gBlk) rem1).mpr hrem1_lt)
    rw [hlocBit]
    have hbit_false : (extractRRRBlock bits gBlk) locBit = false :=
      select0_sound _ hlocBit
    -- Compute `gBlk * 15 + locBit - rank1Prefix bits (gBlk * 15 + locBit) = j`.
    have hpref_zero :
        gBlk * rrrBlockSize + locBit.val -
            rank1Prefix bits (gBlk * rrrBlockSize + locBit.val) = j := by
      have hloc_r0 := select0_rank0Prefix (extractRRRBlock bits gBlk) hlocBit
      have hloc_add := rank0Prefix_add_rank1Prefix (extractRRRBlock bits gBlk) locBit.val
      rw [Nat.min_eq_right (le_of_lt locBit.isLt)] at hloc_add
      have hloc_r1 :
          rank1Prefix (extractRRRBlock bits gBlk) locBit.val =
            rangePopcount bits (gBlk * rrrBlockSize) (gBlk * rrrBlockSize + locBit.val) := by
        have hsucc1 := rank1Prefix_succ (extractRRRBlock bits gBlk) locBit
        have hfull := rank1_extractRRRBlock_eq bits gBlk locBit
        rw [rank1_eq_rank1Prefix_succ] at hfull
        rw [hbit_false, Bool.toNat_false, add_zero] at hsucc1
        have hlast_zero :
            rangePopcount bits (gBlk * rrrBlockSize + locBit.val)
              (gBlk * rrrBlockSize + locBit.val + 1) = 0 := by
          by_cases hltN : gBlk * rrrBlockSize + locBit.val < N
          · have hbf : bits ⟨gBlk * rrrBlockSize + locBit.val, hltN⟩ = false := by
              unfold extractRRRBlock at hbit_false
              simp only [hltN, ↓reduceDIte] at hbit_false
              exact hbit_false
            have hs := rank1Prefix_succ bits ⟨gBlk * rrrBlockSize + locBit.val, hltN⟩
            have ht := rank1Prefix_eq_add_rangePopcount bits
              (Nat.le_succ (gBlk * rrrBlockSize + locBit.val))
            rw [hbf, Bool.toNat_false, add_zero] at hs
            dsimp only at hs
            simp only [Nat.succ_eq_add_one] at ht
            omega
          · rw [rangePopcount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _
            omega
        have hadd_rp := rangePopcount_add bits
          (Nat.le_add_right (gBlk * rrrBlockSize) locBit.val)
          (Nat.le_succ (gBlk * rrrBlockSize + locBit.val))
        simp only [Nat.succ_eq_add_one] at hadd_rp
        omega
      have hsum_loc := hsum_zero_prefix locBlk (le_of_lt hloc_lt)
      change (∑ m ∈ Finset.range locBlk, blkZeroCount (0 + m)) =
          locBlk * rrrBlockSize -
            rangePopcount bits (sb * rrrSuperblockSize) (gBlk * rrrBlockSize) at hsum_loc
      have htele1 := rank1Prefix_eq_add_rangePopcount bits (by
        rw [← rrrSuperblockSize_eq, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right rrrBlockSize (Nat.le_add_right (sb * rrrSuperblockBlocks) locBlk)
        : sb * rrrSuperblockSize ≤ gBlk * rrrBlockSize)
      have htele2 := rank1Prefix_eq_add_rangePopcount bits
        (Nat.le_add_right (gBlk * rrrBlockSize) locBit.val)
      have h4 := hscan.2.2.2
      simp only [Nat.sub_zero] at h4
      have hrem_def :
          rem0 = j - (sb * rrrSuperblockSize - rank1Prefix bits (sb * rrrSuperblockSize)) := rfl
      rw [hrem_def] at h4
      change (∑ m ∈ Finset.range locBlk, blkZeroCount (0 + m)) + rem1 =
          j - (sb * rrrSuperblockSize - rank1Prefix bits (sb * rrrSuperblockSize)) at h4
      rw [hsum_loc] at h4
      have hmul_g : gBlk * rrrBlockSize = sb * rrrSuperblockSize + locBlk * rrrBlockSize := by
        dsimp [gBlk]
        rw [Nat.add_mul, Nat.mul_assoc, rrrSuperblockSize_eq]
      have hrle_sb := rank1Prefix_le bits (sb * rrrSuperblockSize)
      have hrle_loc := rangePopcount_le bits (sb * rrrSuperblockSize) (gBlk * rrrBlockSize)
      omega
    -- Because `j < N - weight bits`, the position `gBlk * 15 + locBit` must satisfy `< N`!
    have hpos_lt : gBlk * rrrBlockSize + locBit.val < N := by
      by_contra hge
      have hN_le : N ≤ gBlk * rrrBlockSize + locBit.val := not_lt.mp hge
      rw [rank1Prefix_of_ge bits hN_le] at hpref_zero
      omega
    have hbits_false : bits ⟨gBlk * rrrBlockSize + locBit.val, hpos_lt⟩ = false := by
      unfold extractRRRBlock at hbit_false
      simp only [hpos_lt, ↓reduceDIte] at hbit_false
      exact hbit_false
    simp only [hpos_lt, ↓reduceDIte]
    have hr0_pref : rank0Prefix bits (gBlk * rrrBlockSize + locBit.val) = j := by
      have hadd := rank0Prefix_add_rank1Prefix bits (gBlk * rrrBlockSize + locBit.val)
      rw [Nat.min_eq_right (le_of_lt hpos_lt)] at hadd
      omega
    symm
    rw [select0_eq_select1_not, select1_eq_some_iff]
    refine ⟨by simp [hbits_false], ?_⟩
    rwa [← rank0Prefix_eq_rank1Prefix_not]
  · simp only [hj, ↓reduceDIte]
    exact ((select0_eq_none_iff bits j).mpr (not_lt.mp hj)).symm

end RRRBitVec

end Papers.arxiv_2605_25528
