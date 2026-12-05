module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Groot Koerkamp, "QuadRank: Engineering a
   High Throughput Rank", arXiv:2602.04103, https://arxiv.org/abs/2602.04103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Papers.arxiv_2602_04103.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BiRank: Cache-Line Interleaved Binary Rank Data Structure (§3, §3.1)

Formalization of Section 3 (`main.tex:490-613`) of R. Groot Koerkamp,
*"QuadRank: Engineering a High Throughput Rank"* (`arXiv:2602.04103`):

- `BiRankBlock`: exact 512-bit cache-line layout (`lo`, `hi : BitVec 256`) with an inlined 16-bit
  L2 delta `b_j` in bits `0..15` of `lo`, bits `0..239` in `lo[16..255]`, and bits `240..495` in
  `hi[0..255]` (`main.tex:513-558`).
- `BiRank16`: two-level shifted superblock + interleaved midpoint-block binary rank structure,
  with 32-bit L1 no-overflow (`n < 2^43`, `biRank_maxInput_bytes` = 1 TiB) and 16-bit L2
  no-overflow (`b_j ≤ S + 2^11 - 1 < 2^16`) proofs (`main.tex:524-558`).
- `biRankMask`: precomputed 512-entry 256-bit mask table (`biRankMask_table_bytes` = 16 KiB) and
  branchless masked popcount query `BiRank16.query`, proved exact (`BiRank16.query_eq_binRank`)
  with unsigned no-underflow and `≤ 256`-bit popcount width (`main.tex:560-582`).
- Exact rational space overheads and L3 cache capacity for `BiRank16` (`main.tex:543-547`), plus
  all eight §3.1 variants (`main.tex:591-613`) including 2-anchor quarter-block correctness for
  `BiRank16x2` and `BiRank23_9`.
-/

public section

namespace Papers.arxiv_2602_04103

open Cslib

/-! ## BiRank16 Arithmetic Offsets & Bit-Width Bounds (§3, `main.tex:513-558`) -/

/-- Maximum number of 496-bit blocks fitting inside a 16-bit delta range: `⌊2^16 / 496⌋ = 132`
(`main.tex:533`). -/
theorem biRank_maxBlocksPerSuper : 2 ^ 16 / biBlockBits = 132 := by decide

/-- Shifted 32-bit L1 superblock offset `s_i := ⌊rank(i * S) / 2^11⌋` (`main.tex:524`). -/
def biRankSuperOffset {n : ℕ} (T : BitString n) (i : ℕ) : ℕ :=
  twoLevelSuperOffset (padText T false) biBlockBits biBlocksPerSuper biShift i true

/-- Inlined 16-bit L2 midpoint block delta `b_j := rank(j * B + 240) - 2^11 * s_{⌊j / 128⌋}`
(`main.tex:556`). -/
def biRankBlockDelta {n : ℕ} (T : BitString n) (j : ℕ) : ℕ :=
  twoLevelBlockDelta (padText T false) biBlockBits biBlocksPerSuper biBlockMid biShift j true

/-- 32-bit no-overflow for `s_i` (`main.tex:528-529`): if `n < 2^43` and `i * S ≤ n`, then
`s_i < 2^32`. -/
theorem biRank_superOffset_lt_two_pow_32 {n : ℕ} (hn : n < 2 ^ 43) (T : BitString n)
    {i : ℕ} (hi : i * biSuperBits ≤ n) :
    biRankSuperOffset T i < 2 ^ 32 := by
  refine twoLevelSuperOffset_lt_of_lt (padText T false) ?_ true
  calc
    i * (biBlocksPerSuper * biBlockBits) ≤ n := hi
    _ < 2 ^ 43 := hn
    _ = 2 ^ 32 * 2 ^ biShift := by decide

/-- Maximum input capacity `2^(32 + biShift) = 2^43` bits equals `1 TiB` (`2^40` bytes,
`main.tex:528`). -/
theorem biRank_maxInput_bytes : 2 ^ (32 + biShift) / 8 = 2 ^ 40 := by decide

/-- Sharp upper bound on `biRankBlockDelta`: `b_j ≤ 127 * 496 + 240 + (2^11 - 1) = 65279`. -/
theorem biRank_blockDelta_le_sharp {n : ℕ} (T : BitString n) (j : ℕ) :
    biRankBlockDelta T j ≤ 65279 := by
  have h := twoLevelBlockDelta_le (padText T false) (B := biBlockBits)
    (K := biBlocksPerSuper) (M := biBlockMid) (d := biShift) (by decide) j true
  exact h.trans (by decide)

/-- Paper 16-bit no-overflow bound (`main.tex:557`):
`b_j ≤ S + (2^11 - 1) < 2^16`. -/
theorem biRank_blockDelta_lt_two_pow_16 {n : ℕ} (T : BitString n) (j : ℕ) :
    biRankBlockDelta T j ≤ biSuperBits + (2 ^ biShift - 1) ∧
      biSuperBits + (2 ^ biShift - 1) < 2 ^ 16 := by
  refine ⟨(biRank_blockDelta_le_sharp T j).trans (by decide), by decide⟩

/-- Exact midpoint reconstruction for BiRank16 (`main.tex:563`):
`2^11 * s_{⌊q / S⌋} + b_{⌊q / B⌋} = rank(⌊q / B⌋ * B + 240)` on the zero-padded text. -/
theorem biRank_mid_eq {n : ℕ} (T : BitString n) (q : ℕ) :
    2 ^ biShift * biRankSuperOffset T (q / biSuperBits) +
      biRankBlockDelta T (q / biBlockBits) =
      seqRank (padText T false) ((q / biBlockBits) * biBlockBits + biBlockMid) true :=
  twoLevel_mid_reconstruct (padText T false) biBlockBits biBlocksPerSuper biBlockMid biShift q true

/-- Equation (1) of the paper (`main.tex:566-572`): exact bidirectional signed rank identity for
BiRank16 for every `q ≤ n`. -/
theorem biRank_eq_one {n : ℕ} (T : BitString n) {q : ℕ} (hq : q ≤ n) :
    ((2 ^ biShift * biRankSuperOffset T (q / biSuperBits) +
      biRankBlockDelta T (q / biBlockBits) : ℕ) : ℤ) +
      (if (q / biBlockBits) * biBlockBits + biBlockMid ≤ q then
        ((∑ k ∈ Finset.Ico ((q / biBlockBits) * biBlockBits + biBlockMid) q,
          if padText T false k = true then 1 else 0 : ℕ) : ℤ)
      else
        -((∑ k ∈ Finset.Ico q ((q / biBlockBits) * biBlockBits + biBlockMid),
          if padText T false k = true then 1 else 0 : ℕ) : ℤ)) =
      (binRank T q : ℤ) := by
  rw [binRank_eq_seqRank T hq]
  exact twoLevel_query_int_eq_seqRank (padText T false) biBlockBits biBlocksPerSuper
    biBlockMid biShift q true

/-- Unsigned no-underflow for BiRank16: when `q < j_q * B + 240`, the suffix count in
`[q, j_q * B + 240)` never exceeds `b_{j_q}`. -/
theorem biRank_suffix_le_blockDelta {n : ℕ} (T : BitString n) {q : ℕ}
    (hlt : q < (q / biBlockBits) * biBlockBits + biBlockMid) :
    (∑ k ∈ Finset.Ico q ((q / biBlockBits) * biBlockBits + biBlockMid),
      if padText T false k = true then 1 else 0) ≤
      biRankBlockDelta T (q / biBlockBits) :=
  twoLevel_suffix_le_blockDelta (padText T false) q hlt true

/-- Maximum popcount window width (`main.tex:573`): at most 240 bits in the left half and at most
255 `< 256` bits in the right half. -/
theorem biRank_popcount_width_le_256 (q : ℕ) :
    (if q < (q / biBlockBits) * biBlockBits + biBlockMid then
      (q / biBlockBits) * biBlockBits + biBlockMid - q
    else
      q - ((q / biBlockBits) * biBlockBits + biBlockMid)) ≤ 256 := by
  have hmod : q % 496 < 496 := Nat.mod_lt q (by decide)
  have hdm : (q / 496) * 496 + q % 496 = q := by
    simpa [Nat.mul_comm] using Nat.div_add_mod q 496
  simp only [biBlockBits_val, biBlockMid_val]
  split_ifs <;> omega

/-! ## 512-Bit Cache Line & 256-Bit Mask-Lookup Implementation (§3, `main.tex:576-582`) -/

/-- A 512-bit BiRank16 cache line stored as two 256-bit halves (`lo`, `hi`).
Bits `0..15` of `lo` store the 16-bit L2 delta `b_j`; bits `16..255` of `lo` store the first
`240` text bits; bits `0..255` of `hi` store the remaining `256` text bits. -/
@[ext]
structure BiRankBlock where
  /-- Low 256 bits: 16-bit L2 delta `b_j` in bits `0..15`, followed by text bits `0..239`. -/
  lo : BitVec 256
  /-- High 256 bits: text bits `240..495`. -/
  hi : BitVec 256

/-- Pack a 16-bit delta `delta` and `496` payload bits into a 512-bit `BiRankBlock`. -/
def BiRankBlock.build (delta : BitVec 16) (bits : BitString biBlockBits) : BiRankBlock where
  lo := bvOfBits fun i : Fin 256 ↦
    if h : i.val < 16 then delta.getLsbD i.val
    else bits ⟨i.val - 16, by simp only [biBlockBits_val]; omega⟩
  hi := bvOfBits fun i : Fin 256 ↦
    bits ⟨240 + i.val, by simp only [biBlockBits_val]; omega⟩

/-- Extract the inlined 16-bit L2 delta from bits `0..15` of `blk.lo`. -/
def BiRankBlock.extractDelta (blk : BiRankBlock) : BitVec 16 :=
  blk.lo.truncate 16

/-- Extracting the inlined delta from a built block recovers `delta` exactly. -/
@[simp]
theorem BiRankBlock.extractDelta_build (delta : BitVec 16) (bits : BitString biBlockBits) :
    (BiRankBlock.build delta bits).extractDelta = delta := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold BiRankBlock.extractDelta BiRankBlock.build
  rw [BitVec.truncate, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  have hi256 : i < 256 := by omega
  rw [getLsbD_bvOfBits_of_lt _ hi256]
  simp [hi]

/-- Precomputed 256-bit mask table for `0 ≤ pos < 512` (`[u256; 512]`, `main.tex:579-582`):
- for `pos < 256`, bits `[pos, 256)` are `1` (suffix mask on `lo`, automatically masking out the
  16-bit delta in bits `0..15` whenever `pos ≥ 16`);
- for `pos ≥ 256`, bits `[0, pos - 256)` are `1` (prefix mask on `hi`). -/
def biRankMask (pos : Fin 512) : BitVec 256 :=
  bvOfBits fun i : Fin 256 ↦
    if pos.val < 256 then decide (pos.val ≤ i.val) else decide (i.val < pos.val - 256)

/-- Size of the precomputed mask table `[u256; 512]`: `16 KiB` (`main.tex:581`). -/
theorem biRankMask_table_bytes : 512 * 256 / 8 = 16 * 1024 := by decide

/-- Left-half masked popcount: for `r < 240`, masking `blk.lo` with `biRankMask (r + 16)` ignores
the 16-bit delta header and counts exactly the 1-bits in `[r, 240)`. -/
theorem biRankBlock_lo_masked_popcount (delta : BitVec 16) (bits : BitString biBlockBits)
    {r : ℕ} (hr : r < biBlockMid) :
    bvPopcount ((BiRankBlock.build delta bits).lo &&&
      biRankMask ⟨r + biHeaderBits, by
        simp only [biBlockMid_val, biHeaderBits_val] at hr ⊢; omega⟩) =
      ∑ k ∈ Finset.Ico r biBlockMid, if padText bits false k = true then 1 else 0 := by
  have hr240 : r < 240 := hr
  rw [bvPopcount_and_eq_sum_filter]
  have hfilt : (Finset.range 256).filter
      (fun i ↦ (biRankMask ⟨r + biHeaderBits, by
        simp only [biHeaderBits_val]; omega⟩).getLsbD i) =
      Finset.Ico (r + 16) 256 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi256, hm⟩
      rw [biRankMask, getLsbD_bvOfBits_of_lt _ hi256] at hm
      have hlt : r + 16 < 256 := by omega
      simp only [biHeaderBits_val, hlt, ↓reduceIte, decide_eq_true_eq] at hm
      exact ⟨hm, hi256⟩
    · rintro ⟨hle, hi256⟩
      refine ⟨hi256, ?_⟩
      rw [biRankMask, getLsbD_bvOfBits_of_lt _ hi256]
      have hlt : r + 16 < 256 := by omega
      simp only [biHeaderBits_val, hlt, ↓reduceIte, decide_eq_true_eq]
      exact hle
  rw [hfilt]
  refine Finset.sum_bij (fun i _ ↦ i - 16) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ico] at hi ⊢
    change r ≤ i - 16 ∧ i - 16 < 240
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨k + 16, ?_, by omega⟩
    rw [Finset.mem_Ico]
    change r ≤ k ∧ k < 240 at hk
    omega
  · intro i hi
    rw [Finset.mem_Ico] at hi
    have hi256 : i < 256 := hi.2
    have hnot16 : ¬ i < 16 := by omega
    have hlt496 : i - 16 < biBlockBits := by simp only [biBlockBits_val]; omega
    unfold BiRankBlock.build
    rw [getLsbD_bvOfBits_of_lt _ hi256, padText_of_lt bits false hlt496]
    simp [hnot16]

/-- Right-half masked popcount: for `240 ≤ r < 496`, masking `blk.hi` with `biRankMask (r + 16)`
counts exactly the 1-bits in `[240, r)`. -/
theorem biRankBlock_hi_masked_popcount (delta : BitVec 16) (bits : BitString biBlockBits)
    {r : ℕ} (hlo : biBlockMid ≤ r) (hhi : r < biBlockBits) :
    bvPopcount ((BiRankBlock.build delta bits).hi &&&
      biRankMask ⟨r + biHeaderBits, by
        simp only [biBlockBits_val, biHeaderBits_val] at hhi ⊢; omega⟩) =
      ∑ k ∈ Finset.Ico biBlockMid r, if padText bits false k = true then 1 else 0 := by
  have hlo240 : 240 ≤ r := hlo
  have hhi496 : r < 496 := hhi
  rw [bvPopcount_and_eq_sum_filter]
  have hfilt : (Finset.range 256).filter
      (fun i ↦ (biRankMask ⟨r + biHeaderBits, by
        simp only [biHeaderBits_val]; omega⟩).getLsbD i) =
      Finset.range (r - 240) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi256, hm⟩
      rw [biRankMask, getLsbD_bvOfBits_of_lt _ hi256] at hm
      have hge : ¬ r + 16 < 256 := by omega
      simp only [biHeaderBits_val, hge, ↓reduceIte, decide_eq_true_eq] at hm
      omega
    · intro hi
      have hi256 : i < 256 := by omega
      refine ⟨hi256, ?_⟩
      rw [biRankMask, getLsbD_bvOfBits_of_lt _ hi256]
      have hge : ¬ r + 16 < 256 := by omega
      simp only [biHeaderBits_val, hge, ↓reduceIte, decide_eq_true_eq]
      omega
  rw [hfilt]
  refine Finset.sum_bij (fun i _ ↦ 240 + i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    change 240 ≤ 240 + i ∧ 240 + i < r
    omega
  · intro i₁ _ i₂ _ heq
    omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨k - 240, ?_, by change 240 ≤ k ∧ k < r at hk; omega⟩
    rw [Finset.mem_range]
    change 240 ≤ k ∧ k < r at hk
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    have hi256 : i < 256 := by omega
    have hlt496 : 240 + i < biBlockBits := by simp only [biBlockBits_val]; omega
    unfold BiRankBlock.build
    rw [getLsbD_bvOfBits_of_lt _ hi256, padText_of_lt bits false hlt496]

/-- The complete BiRank16 data structure for a binary string of length `n`:
an array of shifted 32-bit L1 superblock offsets and an array of 512-bit cache-line blocks
(`main.tex:513-582`). -/
@[ext]
structure BiRank16 (n : ℕ) where
  /-- Shifted 32-bit L1 superblock offsets `s_i` (`⌊n / S⌋ + 1` entries support all `0 ≤ q ≤ n`). -/
  superOffsets : Fin (n / biSuperBits + 1) → BitVec 32
  /-- 512-bit cache-line blocks containing inlined 16-bit deltas `b_j` and 496 payload bits. -/
  blocks : Fin (n / biBlockBits + 1) → BiRankBlock

/-- Construct `BiRank16` from a binary text `T : Cslib.BitString n` (`main.tex:513-558`). -/
def BiRank16.build {n : ℕ} (T : BitString n) : BiRank16 n where
  superOffsets i := BitVec.ofNat 32 (biRankSuperOffset T i.val)
  blocks j :=
    BiRankBlock.build
      (BitVec.ofNat 16 (biRankBlockDelta T j.val))
      (fun k : Fin biBlockBits ↦ padText T false (j.val * biBlockBits + k.val))

/-- Answer `rank(q)` using the BiRank16 data structure and precomputed 256-bit mask lookup
(`main.tex:560-582`). -/
def BiRank16.query {n : ℕ} (ds : BiRank16 n) (q : ℕ) (hq : q ≤ n) : ℕ :=
  let iq : Fin (n / biSuperBits + 1) :=
    ⟨q / biSuperBits, Nat.lt_succ_of_le (Nat.div_le_div_right hq)⟩
  let jq : Fin (n / biBlockBits + 1) :=
    ⟨q / biBlockBits, Nat.lt_succ_of_le (Nat.div_le_div_right hq)⟩
  let r := q % biBlockBits
  have hr : r < biBlockBits := Nat.mod_lt q (by decide)
  let pos : Fin 512 := ⟨r + biHeaderBits, by
    simp only [biBlockBits_val, biHeaderBits_val] at hr ⊢; omega⟩
  let blk := ds.blocks jq
  let delta := blk.extractDelta.toNat
  let half := if pos.val < 256 then blk.lo else blk.hi
  let pop := bvPopcount (half &&& biRankMask pos)
  2 ^ biShift * (ds.superOffsets iq).toNat + (if pos.val < 256 then delta - pop else delta + pop)

/-- Headline correctness theorem for BiRank16 (§3, `main.tex:513-582`):
for every binary text `T` of length `n < 2^43` (1 TiB) and every query `0 ≤ q ≤ n`, the packed
512-bit cache-line structure with 32-bit L1 offsets, 16-bit inlined L2 deltas, and 256-bit mask
lookup computes `binRank T q` exactly. -/
theorem BiRank16.query_eq_binRank {n : ℕ} (hn : n < 2 ^ 43) (T : BitString n)
    (q : ℕ) (hq : q ≤ n) :
    (BiRank16.build T).query q hq = binRank T q := by
  unfold BiRank16.query BiRank16.build
  dsimp only
  set j := q / biBlockBits
  set r := q % biBlockBits
  have hr : r < biBlockBits := Nat.mod_lt q (by decide)
  have hdm : j * biBlockBits + r = q := by
    simpa [j, r, Nat.mul_comm] using Nat.div_add_mod q biBlockBits
  have hi_le : (q / biSuperBits) * biSuperBits ≤ n :=
    (Nat.div_mul_le_self q biSuperBits).trans hq
  have hs_lt : biRankSuperOffset T (q / biSuperBits) < 2 ^ 32 :=
    biRank_superOffset_lt_two_pow_32 hn T hi_le
  have hb_lt : biRankBlockDelta T j < 2 ^ 16 :=
    lt_of_le_of_lt (biRank_blockDelta_lt_two_pow_16 T j).1
      (biRank_blockDelta_lt_two_pow_16 T j).2
  rw [BiRankBlock.extractDelta_build, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hb_lt]
  rw [binRank_eq_seqRank T hq, ← twoLevel_query_eq_seqRank (padText T false)
    biBlockBits biBlocksPerSuper biBlockMid biShift q true]
  change 2 ^ biShift * biRankSuperOffset T (q / biSuperBits) + _ =
    2 ^ biShift * biRankSuperOffset T (q / biSuperBits) + _
  congr 1
  by_cases hlt : r < biBlockMid
  · have hpos : q % biBlockBits + biHeaderBits < 256 := by
      change r < 240 at hlt; change r + 16 < 256; omega
    have hq_lt : q < (q / biBlockBits) * biBlockBits + biBlockMid := by
      change q < j * biBlockBits + biBlockMid; omega
    simp only [hpos, ↓reduceIte, hq_lt]
    refine congrArg (biRankBlockDelta T j - ·) ?_
    have hpop := biRankBlock_lo_masked_popcount
      (BitVec.ofNat 16 (biRankBlockDelta T j))
      (fun k : Fin biBlockBits ↦ padText T false (j * biBlockBits + k.val)) hlt
    rw [hpop]
    refine Finset.sum_bij (fun k _ ↦ j * biBlockBits + k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      change q ≤ j * biBlockBits + k ∧ j * biBlockBits + k < j * biBlockBits + biBlockMid
      omega
    · intro k₁ _ k₂ _ heq
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hm' : j * biBlockBits + r ≤ m ∧ m < j * biBlockBits + biBlockMid := by
        simpa [j, hdm] using hm
      refine ⟨m - j * biBlockBits, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hk496 : k < biBlockBits := by simp only [biBlockBits_val, biBlockMid_val] at hk ⊢; omega
      rw [padText_of_lt _ false hk496]
  · have hge : biBlockMid ≤ r := Nat.le_of_not_lt hlt
    have hpos : ¬ q % biBlockBits + biHeaderBits < 256 := by
      change 240 ≤ r at hge; change ¬ r + 16 < 256; omega
    have hq_not_lt : ¬ q < (q / biBlockBits) * biBlockBits + biBlockMid := by
      change ¬ q < j * biBlockBits + biBlockMid; omega
    simp only [hpos, ↓reduceIte, hq_not_lt]
    refine congrArg (biRankBlockDelta T j + ·) ?_
    have hpop := biRankBlock_hi_masked_popcount
      (BitVec.ofNat 16 (biRankBlockDelta T j))
      (fun k : Fin biBlockBits ↦ padText T false (j * biBlockBits + k.val)) hge hr
    rw [hpop]
    refine Finset.sum_bij (fun k _ ↦ j * biBlockBits + k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      change j * biBlockBits + biBlockMid ≤ j * biBlockBits + k ∧
        j * biBlockBits + k < q
      omega
    · intro k₁ _ k₂ _ heq
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hm' : j * biBlockBits + biBlockMid ≤ m ∧ m < q := by
        simpa [j] using hm
      refine ⟨m - j * biBlockBits, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hk496 : k < biBlockBits := by simp only [biBlockBits_val] at hr ⊢; omega
      rw [padText_of_lt _ false hk496]

/-! ## BiRank16 Space Overheads, L3 Capacity & §3.1 Variants (`main.tex:543-547, 591-613`) -/

/-- Block-delta space overhead of BiRank16 (`main.tex:544`): `16 / 496 = 1 / 31 ≈ 3.226%`. -/
theorem biRank16_blockOverhead :
    (16 : ℚ) / biBlockBits = 1 / 31 ∧
      (3225 : ℚ) / 100000 < 16 / biBlockBits ∧ (16 : ℚ) / biBlockBits < 3226 / 100000 := by
  norm_num [biBlockBits_val]

/-- Superblock-offset space overhead of BiRank16 (`main.tex:545`):
`32 / 63488 = 1 / 1984 ≈ 0.05%`. -/
theorem biRank16_superOverhead :
    (32 : ℚ) / biSuperBits = 1 / 1984 ∧
      (50 : ℚ) / 100000 < 32 / biSuperBits ∧ (32 : ℚ) / biSuperBits < 51 / 100000 := by
  norm_num [biSuperBits_val, biBlocksPerSuper_val, biBlockBits_val]

/-- Total space overhead of BiRank16 (`main.tex:545-546`): `65 / 1984 ≈ 3.2762%` (`3.28%`). -/
theorem biRank16_totalOverhead :
    (16 : ℚ) / biBlockBits + (32 : ℚ) / biSuperBits = 65 / 1984 ∧
      (3276 : ℚ) / 100000 < (16 : ℚ) / biBlockBits + 32 / biSuperBits ∧
      (16 : ℚ) / biBlockBits + (32 : ℚ) / biSuperBits < 3277 / 100000 := by
  norm_num [biSuperBits_val, biBlocksPerSuper_val, biBlockBits_val]

/-- Exact L3 cache capacity of BiRank16's 32-bit superblock array (`main.tex:546-547`):
a `16 MiB` (`16 * 2^20` bytes) superblock table stores `4 * 2^20` 4-byte offsets covering
exactly `31 GiB` (`31 * 2^30` bytes = `33,285,996,544` bytes; strictly less than `32 GiB`, while
exceeding `33 GB` in decimal gigabytes). -/
theorem biRank16_l3_capacity_exact :
    (16 * 2 ^ 20 / 4) * biSuperBits / 8 = 31 * 2 ^ 30 ∧
      31 * 2 ^ 30 < 32 * 2 ^ 30 ∧
      33 * 10 ^ 9 < 31 * 2 ^ 30 := by
  decide

/-- Exact block-header overheads for all eight §3.1 BiRank variants (`main.tex:596-613`):
- `BiRank32` (`32 / 480 = 1/15 ≈ 6.67%`)
- `BiRank16x2` (`32 / 480 + 32 / (128 * 480) = 43 / 640 ≈ 6.72%`)
- `BiRank23_9` (`32 / 480 = 1/15 ≈ 6.67%`)
- `BiRank64` and `BiRank32x2` (`64 / 448 = 1/7 ≈ 14.29%`)
- `BiRank64x2` and `BiRankR9` (`128 / 384 = 1/3 ≈ 33.33%`). -/
theorem biRank_variants_overheads :
    (32 : ℚ) / (512 - 32) = 1 / 15 ∧
    (32 : ℚ) / (512 - 32) + 32 / (128 * (512 - 32)) = 43 / 640 ∧
    (64 : ℚ) / (512 - 64) = 1 / 7 ∧
    (128 : ℚ) / (512 - 128) = 1 / 3 := by
  norm_num

/-- Two-anchor quarter-block correctness (`BiRank16x2` and `BiRank23_9`, `main.tex:601-604`):
with 32 header bits and `480` payload bits, anchors at offsets `96` (slot `128`, 1/4 cache line)
and `352` (slot `384`, 3/4 cache line) ensure:
1. the L3 delta between the two anchors fits in 9 bits (`≤ 256 < 2^9`, justifying `BiRank23_9`);
2. every in-block position `r < 480` is within `≤ 128` bits (two 64-bit words) of the nearer
   anchor (`96` for `r < 224`, `352` for `r ≥ 224`);
3. bidirectional counting from the nearer anchor reconstructs `seqRank` exactly. -/
theorem biRank_twoAnchor_quarter_correct {α : Type*} [DecidableEq α] (f : ℕ → α)
    (j r : ℕ) (hr : r < 480) (c : α) :
    seqRank f (j * 480 + 352) c - seqRank f (j * 480 + 96) c ≤ 256 ∧
    (let m := if r < 224 then 96 else 352
     (if r < m then m - r else r - m) ≤ 128 ∧
     ((seqRank f (j * 480 + m) c : ℤ) +
       (if m ≤ r then
         ((∑ k ∈ Finset.Ico (j * 480 + m) (j * 480 + r), if f k = c then 1 else 0 : ℕ) : ℤ)
       else
         -((∑ k ∈ Finset.Ico (j * 480 + r) (j * 480 + m), if f k = c then 1 else 0 : ℕ) : ℤ)) =
       (seqRank f (j * 480 + r) c : ℤ))) := by
  refine ⟨?_, ?_⟩
  · have hsub := seqRank_sub_le f (a := j * 480 + 96) (b := j * 480 + 352) (by omega) c
    omega
  · dsimp only
    by_cases hhalf : r < 224
    · simp only [hhalf, ↓reduceIte]
      refine ⟨by split_ifs <;> omega, ?_⟩
      split_ifs with hge
      · have hsplit := seqRank_eq_add_sum_Ico f (a := j * 480 + 96) (b := j * 480 + r)
          (by omega) c
        omega
      · have hsplit := seqRank_eq_add_sum_Ico f (a := j * 480 + r) (b := j * 480 + 96)
          (by omega) c
        omega
    · simp only [hhalf, ↓reduceIte]
      refine ⟨by split_ifs <;> omega, ?_⟩
      split_ifs with hge
      · have hsplit := seqRank_eq_add_sum_Ico f (a := j * 480 + 352) (b := j * 480 + r)
          (by omega) c
        omega
      · have hsplit := seqRank_eq_add_sum_Ico f (a := j * 480 + r) (b := j * 480 + 352)
          (by omega) c
        omega

/-! ## Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate witness verifying `BiRank16.query_eq_binRank` across multiple blocks on a
non-trivial `1000`-bit string (spanning 3 cache-line blocks) at both left-of-midpoint (`q = 100`)
and right-of-midpoint (`q = 800`) query positions. -/
theorem biRank16_nonvacuity_witness :
    let T : BitString 1000 := fun i ↦ decide (i.val % 3 = 0 ∨ i.val % 7 = 1)
    (BiRank16.build T).query 100 (by decide) = binRank T 100 ∧
    (BiRank16.build T).query 800 (by decide) = binRank T 800 ∧
    (BiRank16.build T).query 1000 (by decide) = binRank T 1000 ∧
    0 < binRank T 100 ∧ binRank T 100 < binRank T 800 := by
  intro T
  refine ⟨BiRank16.query_eq_binRank (by decide) T 100 (by decide),
    BiRank16.query_eq_binRank (by decide) T 800 (by decide),
    BiRank16.query_eq_binRank (by decide) T 1000 (by decide), ?_, ?_⟩
  · rw [binRank_eq_seqRank T (by decide)]
    have h1 : seqRank (padText T false) 1 true ≤ seqRank (padText T false) 100 true :=
      seqRank_mono _ (by decide) true
    have h0 : seqRank (padText T false) 1 true = 1 := by
      rw [seqRank_succ, seqRank_zero, padText_of_lt T false (by decide)]
      decide
    omega
  · rw [binRank_eq_seqRank T (by decide), binRank_eq_seqRank T (by decide),
      seqRank_eq_add_sum_Ico _ (by decide : 100 ≤ 800) true]
    have hmem : 102 ∈ Finset.Ico 100 800 := by decide
    have hpos : 0 < if padText T false 102 = true then 1 else 0 := by
      rw [padText_of_lt T false (by decide)]
      decide
    have hle : (if padText T false 102 = true then 1 else 0) ≤
        ∑ i ∈ Finset.Ico 100 800, if padText T false i = true then 1 else 0 :=
      Finset.single_le_sum (f := fun i ↦ if padText T false i = true then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hmem
    omega

end Papers.arxiv_2602_04103
