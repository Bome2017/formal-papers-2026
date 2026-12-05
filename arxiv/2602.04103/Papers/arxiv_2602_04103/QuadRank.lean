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

public import Papers.arxiv_2602_04103.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QuadRank: Transposed 2-Bit DNA Rank, Listing 1 (`rank1`), Mula Popcount & 4-Way SIMD (`rank4`)

Formalization of Section 4 (`main.tex:614-705`) and Appendix A Listing 1 (`main.tex:887-918`) of
R. Groot Koerkamp, *"QuadRank: Engineering a High Throughput Rank"* (`arXiv:2602.04103`):

- `QuadRankBlock`: exact 512-bit cache-line layout (`halves : Fin 2 → Fin 4 → BitVec 64`,
  corresponding to Rust `type Block = [[u64; 4]; 2]`) storing four 16-bit inlined deltas at
  `u16` indices `c + (c & 2)` and 224 negated-transposed 2-bit characters (`main.tex:641-656,
  893-913`).
- `QuadRank16`: two-level shifted 32-bit L1 offsets (`s_{i, c} = ⌊rank(i * S_4, c) / 2^13⌋`,
  supporting `n < 2^45`, `quadRank_maxInput_bytes` = 8 TiB) and 16-bit midpoint L2 deltas
  (`b_{j, c} ≤ S_4 + 2^13 - 1 < 2^16`).
- `quadRankMask`, `QuadRankBlock.blockRank1`, and `QuadRank16.rank1`: bit-for-bit formalization
  of Listing 1 (`quadrank-code`, `main.tex:893-913`) proved exact (`QuadRank16.rank1_eq_textRank`)
  with unsigned subtraction no-underflow.
- `mulaPopcount64` and `simdSignMul`: exact formalization of Mula's 4-bit nibble lookup +
  `_mm256_sad_epu8` byte-sum popcount (`main.tex:668-673`) and `_mm_sign_epi32` conditional
  negation (`main.tex:674-676`), yielding the 4-way SIMD `QuadRank16.rank4` correctness theorem
  (`QuadRank16.rank4_eq_textRank`).
- Exact rational overheads, L3 cache capacity (14 GiB), and §4.1 variant ratios.
-/

public section

namespace Papers.arxiv_2602_04103

/-! ## QuadRank16 Arithmetic Offsets & Bit-Width Bounds (§4, `main.tex:626-635`) -/

/-- Shifted 32-bit L1 superblock offset `s_{i, c} := ⌊rank(i * S_4, c) / 2^13⌋`
(`main.tex:630`). -/
def quadRankSuperOffset {n : ℕ} (T : Fin n → Fin 4) (i : ℕ) (c : Fin 4) : ℕ :=
  twoLevelSuperOffset (padText T 0) quadBlockChars quadBlocksPerSuper quadShift i c

/-- Inlined 16-bit L2 midpoint block delta
`b_{j, c} := rank(j * B_4 + 96, c) - 2^13 * s_{⌊j/256⌋, c}` (`main.tex:626-632, 675, 901`). -/
def quadRankBlockDelta {n : ℕ} (T : Fin n → Fin 4) (j : ℕ) (c : Fin 4) : ℕ :=
  twoLevelBlockDelta (padText T 0) quadBlockChars quadBlocksPerSuper quadBlockMid quadShift j c

/-- 32-bit no-overflow for `s_{i, c}` (`main.tex:631-632`): if `n < 2^45` and `i * S_4 ≤ n`,
then `s_{i, c} < 2^32`. -/
theorem quadRank_superOffset_lt_two_pow_32 {n : ℕ} (hn : n < 2 ^ 45) (T : Fin n → Fin 4)
    {i : ℕ} (hi : i * quadSuperChars ≤ n) (c : Fin 4) :
    quadRankSuperOffset T i c < 2 ^ 32 := by
  refine twoLevelSuperOffset_lt_of_lt (padText T 0) ?_ c
  calc
    i * (quadBlocksPerSuper * quadBlockChars) ≤ n := hi
    _ < 2 ^ 45 := hn
    _ = 2 ^ 32 * 2 ^ quadShift := by decide

/-- Maximum input capacity `2^(32 + quadShift) = 2^45` 2-bit characters occupy `8 TiB`
(`8 * 2^40` bytes, `main.tex:632`). -/
theorem quadRank_maxInput_bytes : 2 ^ (32 + quadShift) * 2 / 8 = 8 * 2 ^ 40 := by decide

/-- Sharp upper bound on `quadRankBlockDelta`: `b_{j, c} ≤ 255 * 224 + 96 + (2^13 - 1) = 65407`. -/
theorem quadRank_blockDelta_le_sharp {n : ℕ} (T : Fin n → Fin 4) (j : ℕ) (c : Fin 4) :
    quadRankBlockDelta T j c ≤ 65407 := by
  have h := twoLevelBlockDelta_le (padText T 0) (B := quadBlockChars)
    (K := quadBlocksPerSuper) (M := quadBlockMid) (d := quadShift) (by decide) j c
  exact h.trans (by decide)

/-- Paper 16-bit no-overflow bound (`main.tex:631`):
`b_{j, c} ≤ S_4 + (2^13 - 1) < 2^16`. -/
theorem quadRank_blockDelta_lt_two_pow_16 {n : ℕ} (T : Fin n → Fin 4) (j : ℕ) (c : Fin 4) :
    quadRankBlockDelta T j c ≤ quadSuperChars + (2 ^ quadShift - 1) ∧
      quadSuperChars + (2 ^ quadShift - 1) < 2 ^ 16 :=
  ⟨(quadRank_blockDelta_le_sharp T j c).trans (by decide), by decide⟩

/-- Unsigned no-underflow for QuadRank16: when `q < j_q * B_4 + 96`, the suffix count in
`[q, j_q * B_4 + 96)` never exceeds `b_{j_q, c}`, so `delta - popcount` in Listing 1 line 912
never underflows unsigned arithmetic. -/
theorem quadRank_suffix_le_blockDelta {n : ℕ} (T : Fin n → Fin 4) {q : ℕ}
    (hlt : q < (q / quadBlockChars) * quadBlockChars + quadBlockMid) (c : Fin 4) :
    (∑ k ∈ Finset.Ico q ((q / quadBlockChars) * quadBlockChars + quadBlockMid),
      if padText T 0 k = c then 1 else 0) ≤
      quadRankBlockDelta T (q / quadBlockChars) c :=
  twoLevel_suffix_le_blockDelta (padText T 0) q hlt c

/-! ## Transposed 512-Bit Cache Line & Listing 1 (`quadrank-code`, `main.tex:891-918`) -/

/-- A 512-bit QuadRank16 cache line stored as `[[u64; 4]; 2]` (`main.tex:893`):
2 halves of 4 64-bit words. Each half holds two 64-character chunks `(low_word, high_word)` of
negated low/high character bits; slots `0..31` of half `0` hold the four inlined 16-bit deltas. -/
@[ext]
structure QuadRankBlock where
  /-- Two 256-bit halves, each consisting of four 64-bit words. -/
  halves : Fin 2 → Fin 4 → BitVec 64

/-- Pack four 16-bit deltas and `224` 2-bit characters into a negated-transposed `QuadRankBlock`
(`main.tex:641-656, 893-901`).
- In half `0`, words `0` and `1`, bits `0..31` store the four 16-bit deltas:
  `deltas 0` (`u16` #0), `deltas 1` (`u16` #1), `deltas 2` (`u16` #4), `deltas 3` (`u16` #5).
- At every slot `s = 128 * h + 64 * (w / 2) + p ≥ 32`, even words store `!quadLowBit char` and
  odd words store `!quadHighBit char` for character `s - 32`. -/
def QuadRankBlock.build (deltas : Fin 4 → BitVec 16)
    (chars : Fin quadBlockChars → Fin 4) : QuadRankBlock where
  halves h w := bvOfBits fun p : Fin 64 ↦
    let slot := 128 * h.val + 64 * (w.val / 2) + p.val
    if hlt : slot < 32 then
      have hw2 : w.val < 2 := by omega
      have hp32 : p.val < 32 := by omega
      let sym : Fin 4 := ⟨2 * w.val + p.val / 16, by omega⟩
      (deltas sym).getLsbD (p.val % 16)
    else
      let ch := chars ⟨slot - 32, by simp only [quadBlockChars_val]; omega⟩
      if w.val % 2 = 0 then !quadLowBit ch else !quadHighBit ch

/-- Exact little-endian `transmute::<&Block, &[u16; 32]>` view (`main.tex:899`). -/
def QuadRankBlock.getU16 (blk : QuadRankBlock) (idx : Fin 32) : BitVec 16 :=
  let h : Fin 2 := ⟨idx.val / 16, by omega⟩
  let w : Fin 4 := ⟨(idx.val / 4) % 4, by omega⟩
  let lane := idx.val % 4
  ((blk.halves h w) >>> (16 * lane)).truncate 16

/-- The `u16` index `c + (c & 2)` from Listing 1 line 900 (`0 ↦ 0, 1 ↦ 1, 2 ↦ 4, 3 ↦ 5`). -/
def QuadRankBlock.deltaU16Index (c : Fin 4) : Fin 32 :=
  ⟨c.val + (c.val &&& 2), by fin_cases c <;> decide⟩

/-- Listing 1 line 900 (`block_u16[c + (c&2)]`) recovers `deltas c` for every symbol `c : Fin 4`. -/
@[simp]
theorem QuadRankBlock.getU16_deltaU16Index_build (deltas : Fin 4 → BitVec 16)
    (chars : Fin quadBlockChars → Fin 4) (c : Fin 4) :
    (QuadRankBlock.build deltas chars).getU16 (QuadRankBlock.deltaU16Index c) = deltas c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  fin_cases c
  · dsimp only
    rw [show QuadRankBlock.deltaU16Index ⟨0, by decide⟩ = ⟨0, by decide⟩ from rfl]
    unfold QuadRankBlock.getU16 QuadRankBlock.build
    rw [BitVec.truncate, BitVec.getLsbD_setWidth]
    simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
    rw [getLsbD_bvOfBits_of_lt _ (by omega)]
    dsimp only
    split_ifs with hslot
    · have h1 : (⟨2 * 0 + (16 * 0 + i) / 16, by omega⟩ : Fin 4) = ⟨0, by decide⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (16 * 0 + i) % 16 = i := by omega
      rw [h1, h2]
    · omega
  · dsimp only
    rw [show QuadRankBlock.deltaU16Index ⟨1, by decide⟩ = ⟨1, by decide⟩ from rfl]
    unfold QuadRankBlock.getU16 QuadRankBlock.build
    rw [BitVec.truncate, BitVec.getLsbD_setWidth]
    simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
    rw [getLsbD_bvOfBits_of_lt _ (by omega)]
    dsimp only
    split_ifs with hslot
    · have h1 : (⟨2 * 0 + (16 * 1 + i) / 16, by omega⟩ : Fin 4) = ⟨1, by decide⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (16 * 1 + i) % 16 = i := by omega
      rw [h1, h2]
    · omega
  · dsimp only
    rw [show QuadRankBlock.deltaU16Index ⟨2, by decide⟩ = ⟨4, by decide⟩ from rfl]
    unfold QuadRankBlock.getU16 QuadRankBlock.build
    rw [BitVec.truncate, BitVec.getLsbD_setWidth]
    simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
    rw [getLsbD_bvOfBits_of_lt _ (by omega)]
    dsimp only
    split_ifs with hslot
    · have h1 : (⟨2 * 1 + (16 * 0 + i) / 16, by omega⟩ : Fin 4) = ⟨2, by decide⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (16 * 0 + i) % 16 = i := by omega
      rw [h1, h2]
    · norm_num at hslot; omega
    · norm_num at hslot; omega
  · dsimp only
    rw [show QuadRankBlock.deltaU16Index ⟨3, by decide⟩ = ⟨5, by decide⟩ from rfl]
    unfold QuadRankBlock.getU16 QuadRankBlock.build
    rw [BitVec.truncate, BitVec.getLsbD_setWidth]
    simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
    rw [getLsbD_bvOfBits_of_lt _ (by omega)]
    dsimp only
    split_ifs with hslot
    · have h1 : (⟨2 * 1 + (16 * 1 + i) / 16, by omega⟩ : Fin 4) = ⟨3, by decide⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (16 * 1 + i) % 16 = i := by omega
      rw [h1, h2]
    · norm_num at hslot; omega
    · norm_num at hslot; omega

/-- Two's-complement 64-bit symbol low-bit mask `-(c as u64 & 1)` (Listing 1 line 905). -/
def quadLowMask64 (c : Fin 4) : BitVec 64 :=
  -(BitVec.ofNat 64 (c.val &&& 1))

/-- Two's-complement 64-bit symbol high-bit mask `-(c as u64 >> 1)` (Listing 1 line 906). -/
def quadHighMask64 (c : Fin 4) : BitVec 64 :=
  -(BitVec.ofNat 64 (c.val >>> 1))

/-- Every bit `p < 64` of `quadLowMask64 c` equals `quadLowBit c`. -/
theorem getLsbD_quadLowMask64 (c : Fin 4) {p : ℕ} (hp : p < 64) :
    (quadLowMask64 c).getLsbD p = quadLowBit c := by
  unfold quadLowMask64
  rw [quadLowBit_eq_testBit]
  fin_cases c
  · change (0 : BitVec 64).getLsbD p = false
    simp
  · change (BitVec.allOnes 64).getLsbD p = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true hp
  · change (0 : BitVec 64).getLsbD p = false
    simp
  · change (BitVec.allOnes 64).getLsbD p = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true hp

/-- Every bit `p < 64` of `quadHighMask64 c` equals `quadHighBit c`. -/
theorem getLsbD_quadHighMask64 (c : Fin 4) {p : ℕ} (hp : p < 64) :
    (quadHighMask64 c).getLsbD p = quadHighBit c := by
  unfold quadHighMask64
  rw [quadHighBit_eq_testBit]
  fin_cases c
  · change (0 : BitVec 64).getLsbD p = false
    simp
  · change (0 : BitVec 64).getLsbD p = false
    simp
  · change (BitVec.allOnes 64).getLsbD p = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true hp
  · change (BitVec.allOnes 64).getLsbD p = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true hp

/-- Bit-parallel character matching inside a built `QuadRankBlock` (Listing 1 lines 908–910):
for any slot `s = 128 * h + 64 * i + p ≥ 32`, bit `p` of
`(half[2*i] ^^^ cl) &&& (half[2*i+1] ^^^ ch)` is `true` iff character `s - 32` equals `c`. -/
theorem quadRankBlock_match_bit (deltas : Fin 4 → BitVec 16)
    (chars : Fin quadBlockChars → Fin 4) (c : Fin 4)
    (h i : Fin 2) {p : ℕ} (hp : p < 64) (hslot : 32 ≤ 128 * h.val + 64 * i.val + p) :
    let half := (QuadRankBlock.build deltas chars).halves h
    let wLo := half ⟨2 * i.val, by omega⟩ ^^^ quadLowMask64 c
    let wHi := half ⟨2 * i.val + 1, by omega⟩ ^^^ quadHighMask64 c
    (wLo &&& wHi).getLsbD p =
      decide (chars ⟨128 * h.val + 64 * i.val + p - 32,
        by simp only [quadBlockChars_val]; omega⟩ = c) := by
  dsimp only
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    getLsbD_quadLowMask64 c hp, getLsbD_quadHighMask64 c hp]
  unfold QuadRankBlock.build
  rw [getLsbD_bvOfBits_of_lt _ hp, getLsbD_bvOfBits_of_lt _ hp]
  have hd0 : (2 * i.val) / 2 = i.val := by omega
  have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  have hm1 : (2 * i.val + 1) % 2 = 1 := by omega
  have hnot : ¬ 128 * h.val + 64 * i.val + p < 32 := by omega
  simp only [hd0, hd1, hnot, ↓reduceDIte, hm0, ↓reduceIte, hm1, one_ne_zero]
  exact quad_transposed_match _ c

/-- Precomputed 256-entry dual-`u64` mask table (`MASKS : [[u64; 2]; 256]`,
Listing 1 lines 895–897):
- for `pos < 128`, bits `k ∈ [pos, 128)` are `1` (suffix mask on half `0`, always `0` on `0..31`
  when `pos ≥ 32`);
- for `pos ≥ 128`, bits `k ∈ [0, pos - 128)` are `1` (prefix mask on half `1`). -/
def quadRankMask (pos : Fin 256) (i : Fin 2) : BitVec 64 :=
  bvOfBits fun p : Fin 64 ↦
    let k := 64 * i.val + p.val
    if pos.val < 128 then decide (pos.val ≤ k) else decide (k < pos.val - 128)

/-- At `pos = 128` (`qInBlock = 96`, midpoint), both masks in `quadRankMask` are `0`
(Listing 1 line 896). -/
@[simp]
theorem quadRankMask_mid_eq_zero (i : Fin 2) :
    quadRankMask ⟨128, by decide⟩ i = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  unfold quadRankMask
  rw [getLsbD_bvOfBits_of_lt _ hp]
  simp

/-- At `pos = 0`, both masks in `quadRankMask` are all-ones (Listing 1 line 895). -/
theorem quadRankMask_zero_eq_allOnes (i : Fin 2) :
    quadRankMask ⟨0, by decide⟩ i = BitVec.allOnes 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  unfold quadRankMask
  rw [getLsbD_bvOfBits_of_lt _ hp, BitVec.getLsbD_allOnes]
  simp [hp]

/-- For any `pos ∈ [32, 128)`, bits `0..31` of `quadRankMask pos 0` are `false`, protecting the
inlined 64-bit delta header from ever entering the popcount. -/
theorem quadRankMask_header_zero {pos : Fin 256} (hlo : 32 ≤ pos.val) (hhi : pos.val < 128)
    {p : ℕ} (hp : p < 32) :
    (quadRankMask pos 0).getLsbD p = false := by
  unfold quadRankMask
  have hp64 : p < 64 := by omega
  rw [getLsbD_bvOfBits_of_lt _ hp64]
  simp only [Fin.val_zero, mul_zero, zero_add, hhi, ↓reduceIte, decide_eq_false_iff_not]
  omega

/-- Combined 128-bit masked match popcount for one symbol `c` inside a `QuadRankBlock`
(Listing 1 lines 901–911). -/
def QuadRankBlock.halfMatchPopcount (blk : QuadRankBlock)
    (qInBlock : Fin quadBlockChars) (c : Fin 4) : ℕ :=
  let pos : Fin 256 := ⟨qInBlock.val + quadHeaderChars, by
    simp only [quadHeaderChars_val]
    have := qInBlock.isLt
    simp only [quadBlockChars_val] at this
    omega⟩
  let half := blk.halves ⟨pos.val / 128, by omega⟩
  let cl := quadLowMask64 c
  let ch := quadHighMask64 c
  bvPopcount ((half 0 ^^^ cl) &&& (half 1 ^^^ ch) &&& quadRankMask pos 0) +
    bvPopcount ((half 2 ^^^ cl) &&& (half 3 ^^^ ch) &&& quadRankMask pos 1)

private theorem bitVec64_and_zero (x : BitVec 64) : x &&& (0 : BitVec 64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

/-- At `qInBlock = 96` (the block midpoint, `pos = 128`), `halfMatchPopcount` is always `0`. -/
@[simp]
theorem QuadRankBlock.halfMatchPopcount_mid (blk : QuadRankBlock) (c : Fin 4) :
    blk.halfMatchPopcount ⟨quadBlockMid, by decide⟩ c = 0 := by
  unfold QuadRankBlock.halfMatchPopcount
  dsimp only
  change bvPopcount (_ &&& quadRankMask ⟨128, by decide⟩ 0) +
    bvPopcount (_ &&& quadRankMask ⟨128, by decide⟩ 1) = 0
  rw [quadRankMask_mid_eq_zero, quadRankMask_mid_eq_zero, bitVec64_and_zero, bitVec64_and_zero,
    bvPopcount_zero]

/-- Helper: sum over `i ∈ Fin 2` of 64-bit masked popcounts on half `h` equals the masked sum over
the 128 slots `k ∈ Finset.range 128`. -/
private theorem sum_two_chunks_eq_128 (f : ℕ → ℕ) :
    (∑ p ∈ Finset.range 64, f p) + (∑ p ∈ Finset.range 64, f (64 + p)) =
      ∑ k ∈ Finset.range 128, f k := by
  have hsplit : Finset.range 128 = Finset.range 64 ∪ Finset.Ico 64 128 := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 64) (Finset.Ico 64 128) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Ico] at hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  refine congrArg ((∑ p ∈ Finset.range 64, f p) + ·) ?_
  refine Finset.sum_bij (fun p _ ↦ 64 + p) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_range] at hp; rw [Finset.mem_Ico]; omega
  · intro _ _ _ _ h; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨k - 64, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- Left-half masked popcount for `QuadRankBlock` (`r < 96`): counts exact occurrences of `c` in
`[r, 96)`. -/
theorem QuadRankBlock.halfMatchPopcount_left (deltas : Fin 4 → BitVec 16)
    (chars : Fin quadBlockChars → Fin 4) {r : ℕ} (hr : r < quadBlockMid) (c : Fin 4) :
    (QuadRankBlock.build deltas chars).halfMatchPopcount
        ⟨r, by simp only [quadBlockChars_val, quadBlockMid_val] at hr ⊢; omega⟩ c =
      ∑ k ∈ Finset.Ico r quadBlockMid, if padText chars 0 k = c then 1 else 0 := by
  have hr96 : r < 96 := hr
  unfold QuadRankBlock.halfMatchPopcount
  dsimp only
  have hdiv : (r + 32) / 128 = 0 := by omega
  have hlt128 : r + 32 < 128 := by omega
  have h0 : (⟨(r + quadHeaderChars) / 128, by
      simp only [quadHeaderChars_val]; omega⟩ : Fin 2) = 0 := by
    apply Fin.ext; simpa [quadHeaderChars_val] using hdiv
  rw [h0, bvPopcount_eq_sum_ite, bvPopcount_eq_sum_ite]
  have hterm : ∀ (i : Fin 2) (p : ℕ), p < 64 →
      (if (((QuadRankBlock.build deltas chars).halves 0 ⟨2 * i.val, by omega⟩ ^^^
            quadLowMask64 c) &&&
           ((QuadRankBlock.build deltas chars).halves 0 ⟨2 * i.val + 1, by omega⟩ ^^^
            quadHighMask64 c) &&&
           quadRankMask ⟨r + quadHeaderChars, by
              simp only [quadHeaderChars_val]; omega⟩ i).getLsbD p =
            true then 1 else 0) =
      (if r + 32 ≤ 64 * i.val + p ∧
          padText chars 0 (64 * i.val + p - 32) = c then 1 else 0) := by
    intro i p hp
    rw [BitVec.getLsbD_and]
    have hmask : (quadRankMask ⟨r + quadHeaderChars, by
        simp only [quadHeaderChars_val]; omega⟩ i).getLsbD p =
        decide (r + 32 ≤ 64 * i.val + p) := by
      unfold quadRankMask
      rw [getLsbD_bvOfBits_of_lt _ hp]
      simp [quadHeaderChars_val, hlt128]
    rw [hmask]
    by_cases hge : r + 32 ≤ 64 * i.val + p
    · have hslot : 32 ≤ 128 * (0 : Fin 2).val + 64 * i.val + p := by simp; omega
      have hmb := quadRankBlock_match_bit deltas chars c 0 i hp hslot
      dsimp only at hmb
      simp only [Fin.val_zero, mul_zero, zero_add] at hmb
      have hk224 : 64 * i.val + p - 32 < quadBlockChars := by
        simp only [quadBlockChars_val]; omega
      rw [hmb, padText_of_lt chars 0 hk224]
      simp [hge]
    · simp [hge]
  have hs0 :
      (∑ p ∈ Finset.range 64,
        if (((QuadRankBlock.build deltas chars).halves 0 0 ^^^ quadLowMask64 c) &&&
            ((QuadRankBlock.build deltas chars).halves 0 1 ^^^ quadHighMask64 c) &&&
            quadRankMask ⟨r + quadHeaderChars, by
              simp only [quadHeaderChars_val]; omega⟩ 0).getLsbD p = true then 1 else 0) =
      ∑ p ∈ Finset.range 64,
        if r + 32 ≤ p ∧ padText chars 0 (p - 32) = c then 1 else 0 :=
    Finset.sum_congr rfl fun p hp ↦ by
      simpa using hterm 0 p (Finset.mem_range.mp hp)
  have hs1 :
      (∑ p ∈ Finset.range 64,
        if (((QuadRankBlock.build deltas chars).halves 0 2 ^^^ quadLowMask64 c) &&&
            ((QuadRankBlock.build deltas chars).halves 0 3 ^^^ quadHighMask64 c) &&&
            quadRankMask ⟨r + quadHeaderChars, by
              simp only [quadHeaderChars_val]; omega⟩ 1).getLsbD p = true then 1 else 0) =
      ∑ p ∈ Finset.range 64,
        if r + 32 ≤ 64 + p ∧ padText chars 0 (64 + p - 32) = c then 1 else 0 :=
    Finset.sum_congr rfl fun p hp ↦ by
      simpa using hterm 1 p (Finset.mem_range.mp hp)
  rw [hs0, hs1, sum_two_chunks_eq_128 (fun s ↦ if r + 32 ≤ s ∧ padText chars 0 (s - 32) = c
    then 1 else 0)]
  have hfilt :
      (∑ s ∈ Finset.range 128,
        if r + 32 ≤ s ∧ padText chars 0 (s - 32) = c then 1 else 0) =
      ∑ s ∈ Finset.Ico (r + 32) 128, if padText chars 0 (s - 32) = c then 1 else 0 := by
    have heq : (Finset.range 128).filter (fun s ↦ r + 32 ≤ s) = Finset.Ico (r + 32) 128 := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← heq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h1 : r + 32 ≤ s <;> by_cases h2 : padText chars 0 (s - 32) = c <;> simp [h1, h2]
  rw [hfilt]
  refine Finset.sum_bij (fun s _ ↦ s - 32) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_Ico] at hs ⊢; simp only [quadBlockMid_val]; omega
  · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Ico] at hs₁ hs₂; omega
  · intro k hk; rw [Finset.mem_Ico] at hk; simp only [quadBlockMid_val] at hk
    exact ⟨k + 32, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- Right-half masked popcount for `QuadRankBlock` (`96 ≤ r < 224`): counts exact occurrences of
`c` in `[96, r)`. -/
theorem QuadRankBlock.halfMatchPopcount_right (deltas : Fin 4 → BitVec 16)
    (chars : Fin quadBlockChars → Fin 4) {r : ℕ}
    (hlo : quadBlockMid ≤ r) (hhi : r < quadBlockChars) (c : Fin 4) :
    (QuadRankBlock.build deltas chars).halfMatchPopcount ⟨r, hhi⟩ c =
      ∑ k ∈ Finset.Ico quadBlockMid r, if padText chars 0 k = c then 1 else 0 := by
  have hlo96 : 96 ≤ r := hlo
  have hhi224 : r < 224 := hhi
  unfold QuadRankBlock.halfMatchPopcount
  dsimp only
  have hdiv : (r + 32) / 128 = 1 := by omega
  have hge128 : ¬ r + 32 < 128 := by omega
  have h1 : (⟨(r + quadHeaderChars) / 128, by
      simp only [quadHeaderChars_val]; omega⟩ : Fin 2) = 1 := by
    apply Fin.ext; simpa [quadHeaderChars_val] using hdiv
  rw [h1, bvPopcount_eq_sum_ite, bvPopcount_eq_sum_ite]
  have hterm : ∀ (i : Fin 2) (p : ℕ), p < 64 →
      (if (((QuadRankBlock.build deltas chars).halves 1 ⟨2 * i.val, by omega⟩ ^^^
            quadLowMask64 c) &&&
           ((QuadRankBlock.build deltas chars).halves 1 ⟨2 * i.val + 1, by omega⟩ ^^^
            quadHighMask64 c) &&&
           quadRankMask ⟨r + quadHeaderChars, by
              simp only [quadHeaderChars_val]; omega⟩ i).getLsbD p =
            true then 1 else 0) =
      (if 64 * i.val + p < r - 96 ∧
          padText chars 0 (96 + (64 * i.val + p)) = c then 1 else 0) := by
    intro i p hp
    rw [BitVec.getLsbD_and]
    have hmask : (quadRankMask ⟨r + quadHeaderChars, by
        simp only [quadHeaderChars_val]; omega⟩ i).getLsbD p =
        decide (64 * i.val + p < r - 96) := by
      unfold quadRankMask
      rw [getLsbD_bvOfBits_of_lt _ hp]
      have hsub : r + 32 - 128 = r - 96 := by omega
      simp [quadHeaderChars_val, hge128, hsub]
    rw [hmask]
    by_cases hlt : 64 * i.val + p < r - 96
    · have hslot : 32 ≤ 128 * (1 : Fin 2).val + 64 * i.val + p := by
        simp only [Fin.val_one]; omega
      have hmb := quadRankBlock_match_bit deltas chars c 1 i hp hslot
      dsimp only at hmb
      have hidx : 128 * (1 : Fin 2).val + 64 * i.val + p - 32 = 96 + (64 * i.val + p) := by
        simp only [Fin.val_one]; omega
      have hk224 : 96 + (64 * i.val + p) < quadBlockChars := by
        simp only [quadBlockChars_val]; omega
      rw [hmb, padText_of_lt chars 0 hk224]
      have hfin : (⟨128 * (1 : Fin 2).val + 64 * i.val + p - 32,
            by simp only [quadBlockChars_val]; omega⟩ : Fin quadBlockChars) =
          ⟨96 + (64 * i.val + p), hk224⟩ := Fin.ext hidx
      rw [hfin]
      simp [hlt]
    · simp [hlt]
  have hs0 :
      (∑ p ∈ Finset.range 64,
        if (((QuadRankBlock.build deltas chars).halves 1 0 ^^^ quadLowMask64 c) &&&
            ((QuadRankBlock.build deltas chars).halves 1 1 ^^^ quadHighMask64 c) &&&
            quadRankMask ⟨r + quadHeaderChars, by
              simp only [quadHeaderChars_val]; omega⟩ 0).getLsbD p = true then 1 else 0) =
      ∑ p ∈ Finset.range 64,
        if p < r - 96 ∧ padText chars 0 (96 + p) = c then 1 else 0 :=
    Finset.sum_congr rfl fun p hp ↦ by
      simpa using hterm 0 p (Finset.mem_range.mp hp)
  have hs1 :
      (∑ p ∈ Finset.range 64,
        if (((QuadRankBlock.build deltas chars).halves 1 2 ^^^ quadLowMask64 c) &&&
            ((QuadRankBlock.build deltas chars).halves 1 3 ^^^ quadHighMask64 c) &&&
            quadRankMask ⟨r + quadHeaderChars, by
              simp only [quadHeaderChars_val]; omega⟩ 1).getLsbD p = true then 1 else 0) =
      ∑ p ∈ Finset.range 64,
        if 64 + p < r - 96 ∧ padText chars 0 (96 + (64 + p)) = c then 1 else 0 :=
    Finset.sum_congr rfl fun p hp ↦ by
      simpa using hterm 1 p (Finset.mem_range.mp hp)
  rw [hs0, hs1, sum_two_chunks_eq_128 (fun s ↦ if s < r - 96 ∧ padText chars 0 (96 + s) = c
    then 1 else 0)]
  have hfilt :
      (∑ s ∈ Finset.range 128,
        if s < r - 96 ∧ padText chars 0 (96 + s) = c then 1 else 0) =
      ∑ s ∈ Finset.range (r - 96), if padText chars 0 (96 + s) = c then 1 else 0 := by
    have heq : (Finset.range 128).filter (fun s ↦ s < r - 96) = Finset.range (r - 96) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← heq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h1 : s < r - 96 <;> by_cases h2 : padText chars 0 (96 + s) = c <;> simp [h1, h2]
  rw [hfilt]
  refine Finset.sum_bij (fun s _ ↦ 96 + s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_range] at hs
    rw [Finset.mem_Ico]
    simp only [quadBlockMid_val]
    omega
  · intro _ _ _ _ h; omega
  · intro k hk; rw [Finset.mem_Ico] at hk; simp only [quadBlockMid_val] at hk
    exact ⟨k - 96, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- Exact block-local `rank1` function from Appendix A Listing 1 (`quadrank-code`,
`main.tex:898-913`). -/
def QuadRankBlock.blockRank1 (blk : QuadRankBlock)
    (qInBlock : Fin quadBlockChars) (c : Fin 4) : ℕ :=
  let delta := (blk.getU16 (QuadRankBlock.deltaU16Index c)).toNat
  let pop := blk.halfMatchPopcount qInBlock c
  if qInBlock.val + quadHeaderChars < 128 then delta - pop else delta + pop

/-- The complete QuadRank16 data structure for a 2-bit DNA text of length `n`
(`main.tex:624-663`). -/
@[ext]
structure QuadRank16 (n : ℕ) where
  /-- Shifted 32-bit L1 superblock offsets `s_{i, c}` (`⌊n / S_4⌋ + 1` superblocks × 4 symbols). -/
  superOffsets : Fin (n / quadSuperChars + 1) → Fin 4 → BitVec 32
  /-- 512-bit transposed cache-line blocks (`⌊n / B_4⌋ + 1` blocks support all `0 ≤ q ≤ n`). -/
  blocks : Fin (n / quadBlockChars + 1) → QuadRankBlock

/-- Build `QuadRank16` from a 2-bit DNA text `T : Fin n → Fin 4` (`main.tex:624-656`). -/
def QuadRank16.build {n : ℕ} (T : Fin n → Fin 4) : QuadRank16 n where
  superOffsets i c := BitVec.ofNat 32 (quadRankSuperOffset T i.val c)
  blocks j :=
    QuadRankBlock.build
      (fun c ↦ BitVec.ofNat 16 (quadRankBlockDelta T j.val c))
      (fun k : Fin quadBlockChars ↦ padText T 0 (j.val * quadBlockChars + k.val))

/-- Single-symbol query `rank1(q, c)` on `QuadRank16` (§4, Listing 1, `main.tex:658-663,
898-913`). -/
def QuadRank16.rank1 {n : ℕ} (ds : QuadRank16 n) (q : ℕ) (hq : q ≤ n) (c : Fin 4) : ℕ :=
  let iq : Fin (n / quadSuperChars + 1) :=
    ⟨q / quadSuperChars, Nat.lt_succ_of_le (Nat.div_le_div_right hq)⟩
  let jq : Fin (n / quadBlockChars + 1) :=
    ⟨q / quadBlockChars, Nat.lt_succ_of_le (Nat.div_le_div_right hq)⟩
  let qInBlock : Fin quadBlockChars := ⟨q % quadBlockChars, Nat.mod_lt q (by decide)⟩
  2 ^ quadShift * (ds.superOffsets iq c).toNat + (ds.blocks jq).blockRank1 qInBlock c

/-- Headline correctness theorem for QuadRank16 `rank1` (§4 & Appendix A Listing 1,
`main.tex:624-663, 898-913`): for every 2-bit DNA text `T : Fin n → Fin 4` of length `n < 2^45`
(8 TiB), every query `0 ≤ q ≤ n`, and every symbol `c : Fin 4`, `(QuadRank16.build T).rank1 q hq c`
equals `textRank (List.ofFn T) q c`. -/
theorem QuadRank16.rank1_eq_textRank {n : ℕ} (hn : n < 2 ^ 45) (T : Fin n → Fin 4)
    (q : ℕ) (hq : q ≤ n) (c : Fin 4) :
    (QuadRank16.build T).rank1 q hq c = textRank (List.ofFn T) q c := by
  unfold QuadRank16.rank1 QuadRank16.build QuadRankBlock.blockRank1
  dsimp only
  set j := q / quadBlockChars
  set r := q % quadBlockChars
  have hr : r < quadBlockChars := Nat.mod_lt q (by decide)
  have hdm : j * quadBlockChars + r = q := by
    simpa [j, r, Nat.mul_comm] using Nat.div_add_mod q quadBlockChars
  have hi_le : (q / quadSuperChars) * quadSuperChars ≤ n :=
    (Nat.div_mul_le_self q quadSuperChars).trans hq
  have hs_lt : quadRankSuperOffset T (q / quadSuperChars) c < 2 ^ 32 :=
    quadRank_superOffset_lt_two_pow_32 hn T hi_le c
  have hb_lt : quadRankBlockDelta T j c < 2 ^ 16 :=
    lt_of_le_of_lt (quadRank_blockDelta_lt_two_pow_16 T j c).1
      (quadRank_blockDelta_lt_two_pow_16 T j c).2
  rw [QuadRankBlock.getU16_deltaU16Index_build, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hb_lt]
  rw [textRank_ofFn_eq_seqRank T 0 hq c, ← twoLevel_query_eq_seqRank (padText T 0)
    quadBlockChars quadBlocksPerSuper quadBlockMid quadShift q c]
  change 2 ^ quadShift * quadRankSuperOffset T (q / quadSuperChars) c + _ =
    2 ^ quadShift * quadRankSuperOffset T (q / quadSuperChars) c + _
  congr 1
  by_cases hlt : r < quadBlockMid
  · have hpos : q % quadBlockChars + quadHeaderChars < 128 := by
      change r < 96 at hlt; change r + 32 < 128; omega
    have hq_lt : q < (q / quadBlockChars) * quadBlockChars + quadBlockMid := by
      change q < j * quadBlockChars + quadBlockMid; omega
    simp only [hpos, ↓reduceIte, hq_lt]
    refine congrArg (quadRankBlockDelta T j c - ·) ?_
    have hpop := QuadRankBlock.halfMatchPopcount_left
      (fun c' ↦ BitVec.ofNat 16 (quadRankBlockDelta T j c'))
      (fun k : Fin quadBlockChars ↦ padText T 0 (j * quadBlockChars + k.val)) hlt c
    rw [hpop]
    refine Finset.sum_bij (fun k _ ↦ j * quadBlockChars + k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      change q ≤ j * quadBlockChars + k ∧ j * quadBlockChars + k < j * quadBlockChars + quadBlockMid
      omega
    · intro _ _ _ _ h; omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hm' : j * quadBlockChars + r ≤ m ∧ m < j * quadBlockChars + quadBlockMid := by
        simpa [j, hdm] using hm
      refine ⟨m - j * quadBlockChars, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hk224 : k < quadBlockChars := by
        simp only [quadBlockChars_val, quadBlockMid_val] at hk ⊢; omega
      rw [padText_of_lt _ 0 hk224]
  · have hge : quadBlockMid ≤ r := Nat.le_of_not_lt hlt
    have hpos : ¬ q % quadBlockChars + quadHeaderChars < 128 := by
      change 96 ≤ r at hge; change ¬ r + 32 < 128; omega
    have hq_not_lt : ¬ q < (q / quadBlockChars) * quadBlockChars + quadBlockMid := by
      change ¬ q < j * quadBlockChars + quadBlockMid; omega
    simp only [hpos, ↓reduceIte, hq_not_lt]
    refine congrArg (quadRankBlockDelta T j c + ·) ?_
    have hpop := QuadRankBlock.halfMatchPopcount_right
      (fun c' ↦ BitVec.ofNat 16 (quadRankBlockDelta T j c'))
      (fun k : Fin quadBlockChars ↦ padText T 0 (j * quadBlockChars + k.val)) hge hr c
    rw [hpop]
    refine Finset.sum_bij (fun k _ ↦ j * quadBlockChars + k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      change j * quadBlockChars + quadBlockMid ≤ j * quadBlockChars + k ∧
        j * quadBlockChars + k < q
      omega
    · intro _ _ _ _ h; omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hm' : j * quadBlockChars + quadBlockMid ≤ m ∧ m < q := by
        simpa [j] using hm
      refine ⟨m - j * quadBlockChars, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hk224 : k < quadBlockChars := by simp only [quadBlockChars_val] at hr ⊢; omega
      rw [padText_of_lt _ 0 hk224]

/-! ## Mula's 4-Bit Nibble LUT Popcount, `_mm_sign_epi32`, & 4-Way SIMD `rank4`
(`main.tex:664-676`) -/

/-- 16-entry 4-bit nibble popcount lookup table (`_mm256_shuffle_epi8`, `main.tex:669-671`). -/
def nibblePopcountLUT (nib : BitVec 4) : ℕ :=
  match nib.toNat with
  | 0 => 0
  | 1 | 2 | 4 | 8 => 1
  | 3 | 5 | 6 | 9 | 10 | 12 => 2
  | 7 | 11 | 13 | 14 => 3
  | _ => 4

/-- `nibblePopcountLUT` agrees with `bvPopcount` on every 4-bit nibble. -/
theorem nibblePopcountLUT_eq_bvPopcount (nib : BitVec 4) :
    nibblePopcountLUT nib = bvPopcount nib := by
  have h16 : nib.toNat < 16 := nib.isLt
  have hfin : nib = BitVec.ofNat 4 nib.toNat := by simp
  rw [hfin, bvPopcount_eq_sum_ite]
  generalize nib.toNat = k at h16
  interval_cases k <;> decide

/-- Per-byte popcount in Mula's algorithm: split byte into low and high 4-bit nibbles, look up
each in `nibblePopcountLUT`, and add (`main.tex:669-672`). -/
def mulaBytePopcount (b : BitVec 8) : ℕ :=
  nibblePopcountLUT (b.truncate 4) + nibblePopcountLUT ((b >>> 4).truncate 4)

/-- Per-byte Mula popcount is bounded by `8` (hence never overflows an 8-bit SIMD lane). -/
theorem mulaBytePopcount_le_eight (b : BitVec 8) : mulaBytePopcount b ≤ 8 := by
  unfold mulaBytePopcount
  rw [nibblePopcountLUT_eq_bvPopcount, nibblePopcountLUT_eq_bvPopcount]
  have h1 := bvPopcount_le (b.truncate 4)
  have h2 := bvPopcount_le ((b >>> 4).truncate 4)
  omega

/-- Per-byte Mula popcount equals `bvPopcount b`. -/
theorem mulaBytePopcount_eq_bvPopcount (b : BitVec 8) :
    mulaBytePopcount b = bvPopcount b := by
  unfold mulaBytePopcount
  rw [nibblePopcountLUT_eq_bvPopcount, nibblePopcountLUT_eq_bvPopcount,
    bvPopcount_eq_sum_ite, bvPopcount_eq_sum_ite, bvPopcount_eq_sum_ite]
  have hsplit : Finset.range 8 = Finset.range 4 ∪ Finset.Ico 4 8 := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 8) := by
    rw [Finset.disjoint_left]
    intro i h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi4 : i < 4 := Finset.mem_range.mp hi
    rw [BitVec.truncate, BitVec.getLsbD_setWidth]
    simp [hi4]
  · refine Finset.sum_bij (fun i _ ↦ 4 + i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro _ _ _ _ h; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨k - 4, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have hi4 : i < 4 := Finset.mem_range.mp hi
      rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp [hi4]

/-- Mula's 64-bit lane popcount (`_mm256_shuffle_epi8` + `_mm256_sad_epu8`, `main.tex:668-673`):
horizontal sum of the 8 per-byte nibble-LUT popcounts in a 64-bit word. -/
def mulaPopcount64 (w : BitVec 64) : ℕ :=
  ∑ r : Fin 8, mulaBytePopcount ((w >>> (8 * r.val)).truncate 8)

/-- Exact correctness of Mula's 64-bit popcount algorithm (`main.tex:668-673`):
for every 64-bit word `w`, `mulaPopcount64 w = bvPopcount w`. -/
theorem mulaPopcount64_eq_bvPopcount (w : BitVec 64) :
    mulaPopcount64 w = bvPopcount w := by
  unfold mulaPopcount64
  have hstep : ∀ r : Fin 8,
      mulaBytePopcount ((w >>> (8 * r.val)).truncate 8) =
        ∑ j ∈ Finset.range 8, if w.getLsbD (8 * r.val + j) then 1 else 0 := by
    intro r
    rw [mulaBytePopcount_eq_bvPopcount, bvPopcount_eq_sum_ite]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj8 : j < 8 := Finset.mem_range.mp hj
    rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    simp [hj8]
  rw [Finset.sum_congr rfl fun r _ ↦ hstep r, bvPopcount_eq_sum_ite]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ 8 * p.1.val + p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    have hj : p.2 < 8 := Finset.mem_range.mp hp.2
    exact Finset.mem_range.mpr (by omega)
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product] at hp₁ hp₂
    have h1 : p₁.2 < 8 := Finset.mem_range.mp hp₁.2
    have h2 : p₂.2 < 8 := Finset.mem_range.mp hp₂.2
    exact Prod.ext (Fin.ext (by omega)) (by omega)
  · intro i hi
    have hi64 : i < 64 := Finset.mem_range.mp hi
    refine ⟨(⟨i / 8, by omega⟩, i % 8), ?_, by dsimp only; omega⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩
  · intro _ _; rfl

/-- Conditional sign multiplication `_mm_sign_epi32(counts, splat(pos - 96))` (`main.tex:675-676`):
multiplies `count` by `-1`, `0`, or `+1` according to the sign of `offset`. -/
def simdSignMul (offset : ℤ) (count : ℤ) : ℤ :=
  Int.sign offset * count

/-- Exact signed-negation identity for QuadRank's `_mm_sign_epi32` step (`main.tex:674-676`):
when `r = 96` implies `pop = 0`, `delta + simdSignMul (r - 96) pop` equals
`if r < 96 then delta - pop else delta + pop`. -/
theorem simdSignMul_eq_branch (r delta pop : ℕ) (hmid : r = 96 → pop = 0) :
    (delta : ℤ) + simdSignMul ((r : ℤ) - 96) (pop : ℤ) =
      if r < 96 then (delta : ℤ) - (pop : ℤ) else (delta : ℤ) + (pop : ℤ) := by
  unfold simdSignMul
  by_cases hlt : r < 96
  · have hneg : (r : ℤ) - 96 < 0 := by omega
    rw [Int.sign_eq_neg_one_of_neg hneg]
    simp [hlt]
    ring
  · by_cases heq : r = 96
    · have hp0 : pop = 0 := hmid heq
      subst heq; subst hp0
      simp
    · have hpos : 0 < (r : ℤ) - 96 := by omega
      rw [Int.sign_eq_one_of_pos hpos]
      simp [hlt]

/-- 4-way SIMD `rank4(q)` query (`main.tex:664-676`): computes all four symbol ranks in parallel
using Mula's 4-bit nibble popcount (`mulaPopcount64`) and `_mm_sign_epi32` conditional negation
(`simdSignMul`), returning `(Fin 4 → ℕ)`. -/
def QuadRank16.rank4 {n : ℕ} (ds : QuadRank16 n) (q : ℕ) (hq : q ≤ n) : Fin 4 → ℕ :=
  let iq : Fin (n / quadSuperChars + 1) :=
    ⟨q / quadSuperChars, Nat.lt_succ_of_le (Nat.div_le_div_right hq)⟩
  let jq : Fin (n / quadBlockChars + 1) :=
    ⟨q / quadBlockChars, Nat.lt_succ_of_le (Nat.div_le_div_right hq)⟩
  let r := q % quadBlockChars
  have hr : r < quadBlockChars := Nat.mod_lt q (by decide)
  let pos : Fin 256 := ⟨r + quadHeaderChars, by
    simp only [quadBlockChars_val, quadHeaderChars_val] at hr ⊢; omega⟩
  let blk := ds.blocks jq
  let half := blk.halves ⟨pos.val / 128, by omega⟩
  fun c : Fin 4 ↦
    let delta := (blk.getU16 (QuadRankBlock.deltaU16Index c)).toNat
    let cl := quadLowMask64 c
    let ch := quadHighMask64 c
    let pop :=
      mulaPopcount64 ((half 0 ^^^ cl) &&& (half 1 ^^^ ch) &&& quadRankMask pos 0) +
        mulaPopcount64 ((half 2 ^^^ cl) &&& (half 3 ^^^ ch) &&& quadRankMask pos 1)
    let signedBlock : ℤ := (delta : ℤ) + simdSignMul ((r : ℤ) - 96) (pop : ℤ)
    2 ^ quadShift * (ds.superOffsets iq c).toNat + signedBlock.toNat

/-- Per-block equivalence between Mula+`_mm_sign_epi32` evaluation (`rank4`) and `blockRank1`
for any `QuadRankBlock` satisfying the unsigned no-underflow invariant `pop ≤ delta` on the
left half (`r < 96`). -/
private theorem blockRank4_eq_blockRank1 (blk : QuadRankBlock) (qInBlock : Fin quadBlockChars)
    (c : Fin 4)
    (hnoUnder : qInBlock.val < 96 →
      blk.halfMatchPopcount qInBlock c ≤
        (blk.getU16 (QuadRankBlock.deltaU16Index c)).toNat) :
    let r := qInBlock.val
    let pos : Fin 256 := ⟨r + quadHeaderChars, by
      simp only [quadHeaderChars_val]; have := qInBlock.isLt
      simp only [quadBlockChars_val] at this; omega⟩
    let half := blk.halves ⟨pos.val / 128, by omega⟩
    let delta := (blk.getU16 (QuadRankBlock.deltaU16Index c)).toNat
    let pop :=
      mulaPopcount64 ((half 0 ^^^ quadLowMask64 c) &&&
          (half 1 ^^^ quadHighMask64 c) &&& quadRankMask pos 0) +
        mulaPopcount64 ((half 2 ^^^ quadLowMask64 c) &&&
          (half 3 ^^^ quadHighMask64 c) &&& quadRankMask pos 1)
    ((delta : ℤ) + simdSignMul ((r : ℤ) - 96) (pop : ℤ)).toNat =
      blk.blockRank1 qInBlock c := by
  dsimp only
  rw [mulaPopcount64_eq_bvPopcount, mulaPopcount64_eq_bvPopcount]
  have hpop_eq :
      bvPopcount ((blk.halves ⟨(qInBlock.val + quadHeaderChars) / 128, by
          simp only [quadHeaderChars_val]; have := qInBlock.isLt
          simp only [quadBlockChars_val] at this; omega⟩ 0 ^^^ quadLowMask64 c) &&&
          (blk.halves ⟨(qInBlock.val + quadHeaderChars) / 128, by
            simp only [quadHeaderChars_val]; have := qInBlock.isLt
            simp only [quadBlockChars_val] at this; omega⟩ 1 ^^^ quadHighMask64 c) &&&
          quadRankMask ⟨qInBlock.val + quadHeaderChars, by
            simp only [quadHeaderChars_val]; have := qInBlock.isLt
            simp only [quadBlockChars_val] at this; omega⟩ 0) +
        bvPopcount ((blk.halves ⟨(qInBlock.val + quadHeaderChars) / 128, by
            simp only [quadHeaderChars_val]; have := qInBlock.isLt
            simp only [quadBlockChars_val] at this; omega⟩ 2 ^^^ quadLowMask64 c) &&&
          (blk.halves ⟨(qInBlock.val + quadHeaderChars) / 128, by
            simp only [quadHeaderChars_val]; have := qInBlock.isLt
            simp only [quadBlockChars_val] at this; omega⟩ 3 ^^^ quadHighMask64 c) &&&
          quadRankMask ⟨qInBlock.val + quadHeaderChars, by
            simp only [quadHeaderChars_val]; have := qInBlock.isLt
            simp only [quadBlockChars_val] at this; omega⟩ 1) =
        blk.halfMatchPopcount qInBlock c := rfl
  rw [hpop_eq]
  have hmid0 : qInBlock.val = 96 → blk.halfMatchPopcount qInBlock c = 0 := by
    intro h96
    have hq : qInBlock = ⟨quadBlockMid, by decide⟩ := Fin.ext h96
    rw [hq]
    exact blk.halfMatchPopcount_mid c
  rw [simdSignMul_eq_branch qInBlock.val _ _ hmid0]
  unfold QuadRankBlock.blockRank1
  by_cases hlt : qInBlock.val < 96
  · have hpos : qInBlock.val + quadHeaderChars < 128 := by
      simp only [quadHeaderChars_val]; omega
    have hle := hnoUnder hlt
    simp only [hlt, hpos, ↓reduceIte]
    omega
  · have hpos : ¬ qInBlock.val + quadHeaderChars < 128 := by
      simp only [quadHeaderChars_val]; omega
    simp only [hlt, hpos, ↓reduceIte]
    omega

/-- Headline correctness theorem for 4-way SIMD `QuadRank16.rank4` (§4, `main.tex:664-676`):
for every 2-bit DNA text `T : Fin n → Fin 4` of length `n < 2^45`, every `0 ≤ q ≤ n`, and every
symbol `c : Fin 4`, `(QuadRank16.build T).rank4 q hq c = textRank (List.ofFn T) q c`, and the four
returned counts sum to `q`. -/
theorem QuadRank16.rank4_eq_textRank {n : ℕ} (hn : n < 2 ^ 45) (T : Fin n → Fin 4)
    (q : ℕ) (hq : q ≤ n) :
    (∀ c : Fin 4, (QuadRank16.build T).rank4 q hq c = textRank (List.ofFn T) q c) ∧
      ∑ c : Fin 4, (QuadRank16.build T).rank4 q hq c = q := by
  have hlane : ∀ c : Fin 4,
      (QuadRank16.build T).rank4 q hq c = (QuadRank16.build T).rank1 q hq c := by
    intro c
    unfold QuadRank16.rank4 QuadRank16.rank1
    dsimp only
    refine congrArg (2 ^ quadShift * ((QuadRank16.build T).superOffsets
      ⟨q / quadSuperChars, Nat.lt_succ_of_le (Nat.div_le_div_right hq)⟩ c).toNat + ·) ?_
    refine blockRank4_eq_blockRank1
      ((QuadRank16.build T).blocks
        ⟨q / quadBlockChars, Nat.lt_succ_of_le (Nat.div_le_div_right hq)⟩)
      ⟨q % quadBlockChars, Nat.mod_lt q (by decide)⟩ c ?_
    intro hlt
    dsimp only at hlt
    set j := q / quadBlockChars
    set r := q % quadBlockChars
    have hdm : j * quadBlockChars + r = q := by
      simpa [j, r, Nat.mul_comm] using Nat.div_add_mod q quadBlockChars
    have hlt_mid : q < j * quadBlockChars + quadBlockMid := by
      simp only [quadBlockMid_val]; omega
    have hblk :
        (QuadRank16.build T).blocks ⟨j, Nat.lt_succ_of_le (Nat.div_le_div_right hq)⟩ =
          QuadRankBlock.build
            (fun c' ↦ BitVec.ofNat 16 (quadRankBlockDelta T j c'))
            (fun k : Fin quadBlockChars ↦ padText T 0 (j * quadBlockChars + k.val)) := rfl
    rw [hblk]
    have hpop1 := QuadRankBlock.halfMatchPopcount_left
      (fun c' ↦ BitVec.ofNat 16 (quadRankBlockDelta T j c'))
      (fun k : Fin quadBlockChars ↦ padText T 0 (j * quadBlockChars + k.val)) hlt c
    have hdelta_eq :
        ((QuadRankBlock.build
          (fun c' ↦ BitVec.ofNat 16 (quadRankBlockDelta T j c'))
          (fun k : Fin quadBlockChars ↦ padText T 0 (j * quadBlockChars + k.val))).getU16
            (QuadRankBlock.deltaU16Index c)).toNat = quadRankBlockDelta T j c := by
      have hb_lt : quadRankBlockDelta T j c < 2 ^ 16 :=
        lt_of_le_of_lt (quadRank_blockDelta_lt_two_pow_16 T j c).1
          (quadRank_blockDelta_lt_two_pow_16 T j c).2
      rw [QuadRankBlock.getU16_deltaU16Index_build, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt]
    rw [hpop1, hdelta_eq]
    have hsum_eq :
        (∑ k ∈ Finset.Ico r quadBlockMid,
          if padText (fun k : Fin quadBlockChars ↦ padText T 0 (j * quadBlockChars + k.val))
            0 k = c then 1 else 0) =
        ∑ m ∈ Finset.Ico q (j * quadBlockChars + quadBlockMid),
          if padText T 0 m = c then 1 else 0 := by
      refine Finset.sum_bij (fun k _ ↦ j * quadBlockChars + k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨m - j * quadBlockChars, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hk224 : k < quadBlockChars := by
          simp only [quadBlockChars_val, quadBlockMid_val] at hk ⊢; omega
        rw [padText_of_lt _ 0 hk224]
    rw [hsum_eq]
    exact quadRank_suffix_le_blockDelta T hlt_mid c
  refine ⟨fun c ↦ ?_, ?_⟩
  · rw [hlane c]
    exact QuadRank16.rank1_eq_textRank hn T q hq c
  · calc
      ∑ c : Fin 4, (QuadRank16.build T).rank4 q hq c
          = ∑ c : Fin 4, textRank (List.ofFn T) q c := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [hlane c]
            exact QuadRank16.rank1_eq_textRank hn T q hq c
      _ = q := sum_textRank_eq (List.ofFn T) (by simpa using hq)

/-! ## QuadRank16 Space Overheads, L3 Capacity & §4.1 Variants (`main.tex:633-635, 677-705`) -/

/-- Block-delta space overhead of QuadRank16 (`main.tex:633`): `64 / 448 = 1 / 7 ≈ 14.29%`. -/
theorem quadRank16_blockOverhead :
    (4 * 16 : ℚ) / (2 * quadBlockChars) = 1 / 7 ∧
      (1428 : ℚ) / 10000 < (4 * 16 : ℚ) / (2 * quadBlockChars) ∧
      (4 * 16 : ℚ) / (2 * quadBlockChars) < 1429 / 10000 := by
  norm_num [quadBlockChars_val]

/-- Superblock-offset space overhead of QuadRank16 (`main.tex:634`):
`128 / 114688 = 1 / 896 ≈ 0.11%`. -/
theorem quadRank16_superOverhead :
    (4 * 32 : ℚ) / (2 * quadSuperChars) = 1 / 896 ∧
      (111 : ℚ) / 100000 < (4 * 32 : ℚ) / (2 * quadSuperChars) ∧
      (4 * 32 : ℚ) / (2 * quadSuperChars) < 112 / 100000 := by
  norm_num [quadSuperChars_val, quadBlocksPerSuper_val, quadBlockChars_val]

/-- Total space overhead of QuadRank16 (`main.tex:634`): `129 / 896 ≈ 14.397%` (`14.40%`). -/
theorem quadRank16_totalOverhead :
    (4 * 16 : ℚ) / (2 * quadBlockChars) + (4 * 32 : ℚ) / (2 * quadSuperChars) = 129 / 896 ∧
      (14397 : ℚ) / 100000 <
        (4 * 16 : ℚ) / (2 * quadBlockChars) + (4 * 32 : ℚ) / (2 * quadSuperChars) ∧
      (4 * 16 : ℚ) / (2 * quadBlockChars) + (4 * 32 : ℚ) / (2 * quadSuperChars) <
        14398 / 100000 := by
  norm_num [quadSuperChars_val, quadBlocksPerSuper_val, quadBlockChars_val]

/-- Exact L3 cache capacity of QuadRank16's superblock array (`main.tex:635`):
a `16 MiB` L3 cache stores `2^20` superblock entries (each `4 * 4 = 16` bytes), covering
exactly `14 GiB` (`14 * 2^30` bytes) of 2-bit DNA input = `60,129,542,144` bp (`56 * 2^30` bp). -/
theorem quadRank16_l3_capacity_exact :
    (16 * 2 ^ 20 / 16) * quadSuperChars * 2 / 8 = 14 * 2 ^ 30 ∧
      (16 * 2 ^ 20 / 16) * quadSuperChars = 60129542144 := by
  decide

/-- Exact block-header overheads for §4.1 QuadRank variants (`main.tex:689-705`):
- `QuadRank32`, `QuadRank24_8`, `QuadRank7_18_7`: `128 / 384 = 1 / 3 ≈ 33.3%`
- `QuadRank64`, `QuadRank32_8x4`, `QuadRank32x2`: `256 / 256 = 1 = 100%`. -/
theorem quadRank_variants_overheads :
    (4 * 32 : ℚ) / (512 - 4 * 32) = 1 / 3 ∧
    (4 * 64 : ℚ) / (512 - 4 * 64) = 1 := by
  norm_num

/-! ## Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate witness verifying `QuadRank16.rank1_eq_textRank` and
`QuadRank16.rank4_eq_textRank` on a `500`-character 4-ary DNA text spanning 3 cache-line blocks
at left-of-midpoint (`q = 50`), exact midpoint (`q = 96`), right-of-midpoint (`q = 400`), and
end-of-text (`q = 500`) across all four symbols. -/
theorem quadRank16_nonvacuity_witness :
    let T : Fin 500 → Fin 4 := fun i ↦ ⟨(i.val * 3 + 1) % 4, by omega⟩
    (∀ c : Fin 4, (QuadRank16.build T).rank1 50 (by decide) c = textRank (List.ofFn T) 50 c) ∧
    (∀ c : Fin 4, (QuadRank16.build T).rank4 96 (by decide) c = textRank (List.ofFn T) 96 c) ∧
    (∀ c : Fin 4, (QuadRank16.build T).rank4 400 (by decide) c = textRank (List.ofFn T) 400 c) ∧
    ∑ c : Fin 4, (QuadRank16.build T).rank4 500 (by decide) c = 500 := by
  intro T
  exact ⟨fun c ↦ QuadRank16.rank1_eq_textRank (by decide) T 50 (by decide) c,
    (QuadRank16.rank4_eq_textRank (by decide) T 96 (by decide)).1,
    (QuadRank16.rank4_eq_textRank (by decide) T 400 (by decide)).1,
    (QuadRank16.rank4_eq_textRank (by decide) T 500 (by decide)).2⟩

end Papers.arxiv_2602_04103
