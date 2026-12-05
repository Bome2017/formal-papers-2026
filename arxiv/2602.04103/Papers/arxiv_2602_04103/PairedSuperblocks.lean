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
public import Papers.arxiv_2602_04103.BiRank
public import Papers.arxiv_2602_04103.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix B: Pairing Superblocks — Literal Discrepancies & Sharp Repaired Construction

Formalization of Appendix B (`\label{pairing-math}`, `main.tex:920-953`) of R. Groot Koerkamp,
*"QuadRank: Engineering a High Throughput Rank"* (`arXiv:2602.04103`):

1. **Compiled-source discrepancies verified by concrete counterexamples under standard Lean
   axioms** (see `README.md` `## Formalization Notes`):
   - `pairedQueryLiteral_threshold_counterexample`: the literal block delta branch condition
     `j ≥ 256 * i_j + S'/2` (`main.tex:932-933`) compares block index `j` against bit offset
     `S'/2 = 63488` instead of block midpoint `128`, causing upper-half queries to overshoot by
     `S'/2 - 240 = 63248`.
   - `pairedQueryLiteral_lowerHalf_offset_counterexample`: even with the block threshold fixed to
     `256 * i_j + 128`, the literal lower-half addition `S'/2 - 240` (`main.tex:933`) mismatches
     the literal query subtraction `S'/2` (`main.tex:946`), leaving every lower-half query off by
     `-240`.
   - `pairedDelta_upperHalf_exceeds_halfSuper_counterexample` and
     `pairedDelta_lowerHalf_exceeds_halfSuper_counterexample`: the prose claim that `b'_j < S'/2`
     in both halves (`main.tex:936, 940`) omits the shift remainder `rank(i S' + S'/2) mod 2^11
     ∈ [0, 2047]`; both halves can exceed `S'/2 = 63488` (reaching `65279` and `65295`), while
     still fitting strictly inside 16 bits (`< 2^16 = 65536`).
   - `pairedSuperCount_floor_insufficient`: storing `⌊n / S'⌋` superblocks (`main.tex:926`)
     allocates `0` entries when `0 < n < S'`.

2. **Sharp repaired paired-superblock construction (`PairedBiRank16`)**:
   - Parameterized over any matching lower-half bias `bias ∈ [S'/2 - 240, S'/2]` (encompassing
     both `S'/2 - 240 = 63248` and `S'/2 = 63488`), using `⌊n / S'⌋ + 1` superblocks and block
     midpoint threshold `256 * i_j + 128`.
   - Proves 32-bit L1 no-overflow (`n < 2^43`), 16-bit L2 no-overflow and no-underflow in both
     halves, exact `PairedBiRank16.query_eq_binRank` on packed 512-bit `BiRankBlock`s, and the
     exact factor-of-2 L1 space reduction (`32 / S' = (1/2) * (32 / S)`).
-/

public section

namespace Papers.arxiv_2602_04103

open Cslib

/-! ## Helper: Zero-Padded Binary Rank Bounded by `n` Everywhere -/

/-- Because `padText T false` is `false` for all indices `≥ n`, `seqRank (padText T false) k true`
never exceeds `n` for any `k : ℕ`. -/
theorem seqRank_padText_false_le_length {n : ℕ} (T : BitString n) (k : ℕ) :
    seqRank (padText T false) k true ≤ n := by
  by_cases hkn : k ≤ n
  · exact (seqRank_le _ _ _).trans hkn
  · have hnk : n ≤ k := Nat.le_of_not_ge hkn
    rw [seqRank_eq_add_sum_Ico _ hnk true]
    have hzero :
        ∑ i ∈ Finset.Ico n k, (if padText T false i = true then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [padText_of_le T false (Finset.mem_Ico.mp hi).1]
      simp
    rw [hzero, add_zero]
    exact seqRank_le _ _ _

/-! ## Appendix B Literal Definitions (`main.tex:925-953`) -/

/-- Paired superblock shifted 32-bit L1 offset to the middle of a double-sized superblock
(`s'_i := ⌊rank(i * S' + S'/2) / 2^11⌋`, `main.tex:926-927`). -/
def pairedSuperOffset {n : ℕ} (T : BitString n) (i : ℕ) : ℕ :=
  seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true / 2 ^ biShift

/-- 32-bit no-overflow for `pairedSuperOffset`: if `n < 2^43`, then `s'_i < 2^32` for every `i`. -/
theorem pairedSuperOffset_lt_two_pow_32 {n : ℕ} (hn : n < 2 ^ 43) (T : BitString n) (i : ℕ) :
    pairedSuperOffset T i < 2 ^ 32 := by
  unfold pairedSuperOffset
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ biShift)]
  calc
    seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true
        ≤ n := seqRank_padText_false_le_length T _
    _ < 2 ^ 43 := hn
    _ = 2 ^ 32 * 2 ^ biShift := by decide

/-- Literal Appendix B block delta `b'_j` (`main.tex:931-934`), faithfully reproducing the
compiled branch test `j ≥ 256 * i_j + S'/2`. -/
def pairedDeltaLiteral {n : ℕ} (T : BitString n) (j : ℕ) : ℤ :=
  let i := j / pairedBlocksPerSuper
  (seqRank (padText T false) (j * biBlockBits + biBlockMid) true : ℤ) -
    (2 ^ biShift * pairedSuperOffset T i : ℤ) +
    if pairedBlocksPerSuper * i + pairedSuperBits / 2 ≤ j then 0
    else (pairedSuperBits / 2 - biBlockMid : ℤ)

/-- Appendix B block delta with the block-index midpoint threshold fixed to `256 * i_j + 128`,
retaining the literal lower-half correction `S'/2 - 240` (`main.tex:933`). -/
def pairedDeltaFixedThreshold {n : ℕ} (T : BitString n) (j : ℕ) : ℤ :=
  let i := j / pairedBlocksPerSuper
  (seqRank (padText T false) (j * biBlockBits + biBlockMid) true : ℤ) -
    (2 ^ biShift * pairedSuperOffset T i : ℤ) +
    if pairedBlocksPerSuper * i + biBlocksPerSuper ≤ j then 0
    else (pairedSuperBits / 2 - biBlockMid : ℤ)

/-- Literal Appendix B query formula (`main.tex:942-953`), parameterized by the delta table
`deltaFn`. -/
def pairedQueryLiteral {n : ℕ} (T : BitString n) (deltaFn : ℕ → ℤ) (q : ℕ) : ℤ :=
  let iq := q / pairedSuperBits
  let jq := q / biBlockBits
  (2 ^ biShift * pairedSuperOffset T iq : ℤ) + deltaFn jq -
    (if pairedSuperBits * iq + pairedSuperBits / 2 ≤ q then 0
     else (pairedSuperBits / 2 : ℤ)) +
    if jq * biBlockBits + biBlockMid ≤ q then
      ((∑ k ∈ Finset.Ico (jq * biBlockBits + biBlockMid) q,
        if padText T false k = true then 1 else 0 : ℕ) : ℤ)
    else
      -((∑ k ∈ Finset.Ico q (jq * biBlockBits + biBlockMid),
        if padText T false k = true then 1 else 0 : ℕ) : ℤ)

/-! ## Compiling Counterexamples to the Literal Appendix B Statements -/

/-- Counterexample 1 (`main.tex:932-933`): on a non-degenerate alternating binary text of length
`S' = 126976`, at the upper-half query `q = S'/2 = 63488` (`j_q = 128`), the literal condition
`j < 256 * i_j + S'/2` wrongly triggers the lower-half branch, causing `pairedQueryLiteral` to
overshoot `binRank T q` by `S'/2 - 240 = 63248`. -/
theorem pairedQueryLiteral_threshold_counterexample :
    let T : BitString pairedSuperBits := fun k ↦ decide (k.val % 2 = 0)
    let q := pairedSuperBits / 2
    pairedQueryLiteral T (pairedDeltaLiteral T) q = (binRank T q : ℤ) + 63248 ∧
      pairedQueryLiteral T (pairedDeltaLiteral T) q ≠ (binRank T q : ℤ) := by
  intro T q
  have hq_le : q ≤ pairedSuperBits := by decide
  rw [binRank_eq_seqRank T hq_le]
  unfold pairedQueryLiteral pairedDeltaLiteral
  have h1 : q / pairedSuperBits = 0 := by decide
  have h2 : q / biBlockBits = 128 := by decide
  have h3 : (128 : ℕ) / pairedBlocksPerSuper = 0 := by decide
  have h4 : ¬ pairedBlocksPerSuper * 0 + pairedSuperBits / 2 ≤ 128 := by decide
  have h5 : pairedSuperBits * 0 + pairedSuperBits / 2 ≤ q := by decide
  have h6 : ¬ 128 * biBlockBits + biBlockMid ≤ q := by decide
  have h7 : q ≤ 128 * biBlockBits + biBlockMid := by decide
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, sub_zero]
  have hsplit := seqRank_eq_add_sum_Ico (padText T false) h7 true
  have hval : (pairedSuperBits / 2 - biBlockMid : ℤ) = 63248 := by decide
  omega

/-- Counterexample 2 (`main.tex:933` vs `main.tex:946`): even after fixing the block threshold to
`j ≥ 256 * i_j + 128`, the mismatch between adding `S'/2 - 240` in `b'_j` (`main.tex:933`) and
subtracting `S'/2` in the query (`main.tex:946`) makes every lower-half query off by `-240`,
illustrated on a non-degenerate text at `q = 100`. -/
theorem pairedQueryLiteral_lowerHalf_offset_counterexample :
    let T : BitString pairedSuperBits := fun k ↦ decide (k.val % 2 = 0)
    pairedQueryLiteral T (pairedDeltaFixedThreshold T) 100 = (binRank T 100 : ℤ) - 240 ∧
      pairedQueryLiteral T (pairedDeltaFixedThreshold T) 100 ≠ (binRank T 100 : ℤ) := by
  intro T
  have hq_le : 100 ≤ pairedSuperBits := by decide
  rw [binRank_eq_seqRank T hq_le]
  unfold pairedQueryLiteral pairedDeltaFixedThreshold
  have h1 : (100 : ℕ) / pairedSuperBits = 0 := by decide
  have h2 : (100 : ℕ) / biBlockBits = 0 := by decide
  have h3 : (0 : ℕ) / pairedBlocksPerSuper = 0 := by decide
  have h4 : ¬ pairedBlocksPerSuper * 0 + biBlocksPerSuper ≤ 0 := by decide
  have h5 : ¬ pairedSuperBits * 0 + pairedSuperBits / 2 ≤ 100 := by decide
  have h6 : ¬ 0 * biBlockBits + biBlockMid ≤ 100 := by decide
  have h7 : 100 ≤ 0 * biBlockBits + biBlockMid := by decide
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  have hsplit := seqRank_eq_add_sum_Ico (padText T false) h7 true
  have hdiff : (pairedSuperBits / 2 - biBlockMid : ℤ) - (pairedSuperBits / 2 : ℤ) = -240 := by
    decide
  omega

/-- Counterexample 3a (`main.tex:936`): in the upper half of a paired superblock, `b'_j` can
exceed `S'/2 = 63488` due to the shift remainder `rank(S'/2) mod 2^11 = 2047` (reaching `65279`,
while still remaining `< 2^16 = 65536`). -/
theorem pairedDelta_upperHalf_exceeds_halfSuper_counterexample :
    let T : BitString pairedSuperBits := fun k ↦ decide (k.val ≠ 63487)
    pairedDeltaFixedThreshold T 255 = 65279 ∧
      (pairedSuperBits / 2 : ℤ) ≤ pairedDeltaFixedThreshold T 255 ∧
      pairedDeltaFixedThreshold T 255 < 2 ^ 16 := by
  intro T
  have hrank_mid : seqRank (padText T false) 63488 true = 63487 := by
    have hsplit := seqRank_eq_add_sum_Ico (padText T false) (a := 63487) (b := 63488)
      (by decide) true
    have hpref : seqRank (padText T false) 63487 true = 63487 := by
      rw [seqRank_eq_add_sum_Ico _ (Nat.zero_le 63487) true, seqRank_zero, zero_add]
      have hall : ∀ i ∈ Finset.Ico 0 63487,
          (if padText T false i = true then (1 : ℕ) else 0) = 1 := by
        intro i hi
        have hi' : i < 63487 := (Finset.mem_Ico.mp hi).2
        have hin : i < pairedSuperBits := by
          simp only [pairedSuperBits_val]; omega
        rw [padText_of_lt T false hin]
        have hne : i ≠ 63487 := by omega
        simp [T, hne]
      rw [Finset.sum_congr rfl hall]
      simp
    have hlast : (∑ i ∈ Finset.Ico 63487 63488, if padText T false i = true then 1 else 0) = 0 := by
      rw [show Finset.Ico 63487 63488 = {63487} by decide, Finset.sum_singleton,
        padText_of_lt T false (by decide)]
      simp [T]
    omega
  have hrank_blk : seqRank (padText T false) (255 * biBlockBits + biBlockMid) true = 126719 := by
    have hle : 63488 ≤ 255 * biBlockBits + biBlockMid := by decide
    rw [seqRank_eq_add_sum_Ico (padText T false) hle true, hrank_mid]
    have hall : ∀ i ∈ Finset.Ico 63488 (255 * biBlockBits + biBlockMid),
        (if padText T false i = true then (1 : ℕ) else 0) = 1 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hin : i < pairedSuperBits := by
        simp only [pairedSuperBits_val, biBlockBits_val, biBlockMid_val] at hi ⊢
        omega
      rw [padText_of_lt T false hin]
      have hne : i ≠ 63487 := by omega
      simp [T, hne]
    rw [Finset.sum_congr rfl hall]
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    decide
  unfold pairedDeltaFixedThreshold pairedSuperOffset
  have h1 : (255 : ℕ) / pairedBlocksPerSuper = 0 := by decide
  have h2 : pairedBlocksPerSuper * 0 + biBlocksPerSuper ≤ 255 := by decide
  have hmid_idx : 0 * pairedSuperBits + pairedSuperBits / 2 = 63488 := by decide
  simp only [h1, h2, ↓reduceIte, hmid_idx, hrank_mid, hrank_blk]
  decide

/-- Counterexample 3b (`main.tex:940`): in the lower half of a paired superblock, `b'_j` can also
exceed `S'/2 = 63488` due to the shift remainder `rank(S'/2) mod 2^11 = 2047` (reaching `65295`,
while still remaining `< 2^16 = 65536`). -/
theorem pairedDelta_lowerHalf_exceeds_halfSuper_counterexample :
    let T : BitString pairedSuperBits := fun k ↦ decide (k.val < 2047)
    pairedDeltaFixedThreshold T 127 = 65295 ∧
      (pairedSuperBits / 2 : ℤ) ≤ pairedDeltaFixedThreshold T 127 ∧
      pairedDeltaFixedThreshold T 127 < 2 ^ 16 := by
  intro T
  have hrank_2047 : seqRank (padText T false) 2047 true = 2047 := by
    rw [seqRank_eq_add_sum_Ico _ (Nat.zero_le 2047) true, seqRank_zero, zero_add]
    have hall : ∀ i ∈ Finset.Ico 0 2047,
        (if padText T false i = true then (1 : ℕ) else 0) = 1 := by
      intro i hi
      have hi' : i < 2047 := (Finset.mem_Ico.mp hi).2
      have hin : i < pairedSuperBits := by
        simp only [pairedSuperBits_val]; omega
      rw [padText_of_lt T false hin]
      simp [T, hi']
    rw [Finset.sum_congr rfl hall]
    simp
  have hrank_ge : ∀ m, 2047 ≤ m → m ≤ pairedSuperBits →
      seqRank (padText T false) m true = 2047 := by
    intro m hm1 hm2
    rw [seqRank_eq_add_sum_Ico (padText T false) hm1 true, hrank_2047]
    have hzero : ∀ i ∈ Finset.Ico 2047 m,
        (if padText T false i = true then (1 : ℕ) else 0) = 0 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hin : i < pairedSuperBits := by omega
      rw [padText_of_lt T false hin]
      have hge : ¬ i < 2047 := by omega
      simp [T, hge]
    rw [Finset.sum_eq_zero hzero, add_zero]
  have hrank_mid : seqRank (padText T false) 63488 true = 2047 :=
    hrank_ge 63488 (by decide) (by decide)
  have hrank_blk : seqRank (padText T false) (127 * biBlockBits + biBlockMid) true = 2047 :=
    hrank_ge (127 * biBlockBits + biBlockMid) (by decide) (by decide)
  unfold pairedDeltaFixedThreshold pairedSuperOffset
  have h1 : (127 : ℕ) / pairedBlocksPerSuper = 0 := by decide
  have h2 : ¬ pairedBlocksPerSuper * 0 + biBlocksPerSuper ≤ 127 := by decide
  have hmid_idx : 0 * pairedSuperBits + pairedSuperBits / 2 = 63488 := by decide
  simp only [h1, h2, ↓reduceIte, hmid_idx, hrank_mid, hrank_blk]
  decide

/-- Counterexample 4 (`main.tex:926`): storing `⌊n / S'⌋` superblock offsets allocates `0` entries
for any non-empty input with `0 < n < S'`, whereas `⌊n / S'⌋ + 1` entries support all
`0 ≤ q ≤ n`. -/
theorem pairedSuperCount_floor_insufficient :
    let n := 1000
    0 < n ∧ n < pairedSuperBits ∧ n / pairedSuperBits = 0 := by
  decide

/-! ## Sharp Repaired Paired-Superblock BiRank Construction (`PairedBiRank16`) -/

/-- Repaired 16-bit block delta for paired superblocks, parameterized by any matching lower-half
bias `bias` (`S'/2 - 240 ≤ bias ≤ S'/2`, encompassing both `63248` and `63488`). -/
def pairedDeltaRepaired {n : ℕ} (T : BitString n) (bias j : ℕ) : ℕ :=
  let i := j / pairedBlocksPerSuper
  if pairedBlocksPerSuper * i + biBlocksPerSuper ≤ j then
    seqRank (padText T false) (j * biBlockBits + biBlockMid) true -
      2 ^ biShift * pairedSuperOffset T i
  else
    seqRank (padText T false) (j * biBlockBits + biBlockMid) true + bias -
      2 ^ biShift * pairedSuperOffset T i

/-- Upper-half no-underflow: when `256 * i + 128 ≤ j`,
`2^11 * s'_i ≤ rank(j * B + 240)`. -/
theorem pairedSuper_mul_le_upper {n : ℕ} (T : BitString n) {j : ℕ}
    (hup : pairedBlocksPerSuper * (j / pairedBlocksPerSuper) + biBlocksPerSuper ≤ j) :
    2 ^ biShift * pairedSuperOffset T (j / pairedBlocksPerSuper) ≤
      seqRank (padText T false) (j * biBlockBits + biBlockMid) true := by
  unfold pairedSuperOffset
  set i := j / pairedBlocksPerSuper
  have h1 : 2 ^ biShift * (seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2)
      true / 2 ^ biShift) ≤
      seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true :=
    Nat.mul_div_le _ _
  have hpos : i * pairedSuperBits + pairedSuperBits / 2 ≤ j * biBlockBits + biBlockMid := by
    simp only [pairedSuperBits_val, pairedBlocksPerSuper_val, biBlocksPerSuper_val,
      biBlockBits_val, biBlockMid_val]
      at hup ⊢
    omega
  exact h1.trans (seqRank_mono _ hpos true)

/-- Lower-half no-underflow: whenever `S'/2 - 240 ≤ bias` and `j < 256 * i + 128`,
`2^11 * s'_i ≤ rank(j * B + 240) + bias`. -/
theorem pairedSuper_mul_le_lower {n : ℕ} (T : BitString n) {bias j : ℕ}
    (hbias : pairedSuperBits / 2 - biBlockMid ≤ bias)
    (hlo : j < pairedBlocksPerSuper * (j / pairedBlocksPerSuper) + biBlocksPerSuper) :
    2 ^ biShift * pairedSuperOffset T (j / pairedBlocksPerSuper) ≤
      seqRank (padText T false) (j * biBlockBits + biBlockMid) true + bias := by
  unfold pairedSuperOffset
  set i := j / pairedBlocksPerSuper
  have hi_le : pairedBlocksPerSuper * i ≤ j := Nat.mul_div_le j pairedBlocksPerSuper
  have h1 : 2 ^ biShift * (seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2)
      true / 2 ^ biShift) ≤
      seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true :=
    Nat.mul_div_le _ _
  have hle_mid : j * biBlockBits + biBlockMid ≤ i * pairedSuperBits + pairedSuperBits / 2 := by
    simp only [pairedSuperBits_val, pairedBlocksPerSuper_val, biBlocksPerSuper_val,
      biBlockBits_val, biBlockMid_val]
      at hlo ⊢
    omega
  have hsub := seqRank_sub_le (padText T false) hle_mid true
  have hspan : i * pairedSuperBits + pairedSuperBits / 2 - (j * biBlockBits + biBlockMid) ≤
      pairedSuperBits / 2 - biBlockMid := by
    simp only [pairedSuperBits_val, pairedBlocksPerSuper_val, biBlocksPerSuper_val,
      biBlockBits_val, biBlockMid_val]
      at hi_le hlo ⊢
    omega
  have hmono : seqRank (padText T false) (j * biBlockBits + biBlockMid) true ≤
      seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true :=
    seqRank_mono _ hle_mid true
  omega

/-- Sharp 16-bit no-overflow theorem for `pairedDeltaRepaired`:
whenever `S'/2 - 240 ≤ bias ≤ S'/2`, `pairedDeltaRepaired T bias j < 2^16` in BOTH halves
(`≤ 65279` in the upper half, `≤ bias + 2047 ≤ 65535` in the lower half). -/
theorem pairedDeltaRepaired_lt_two_pow_16 {n : ℕ} (T : BitString n) {bias : ℕ}
    (hbias_hi : bias ≤ pairedSuperBits / 2) (j : ℕ) :
    pairedDeltaRepaired T bias j < 2 ^ 16 := by
  unfold pairedDeltaRepaired pairedSuperOffset
  set i := j / pairedBlocksPerSuper
  have hdm : pairedBlocksPerSuper * i + j % pairedBlocksPerSuper = j :=
    Nat.div_add_mod j pairedBlocksPerSuper
  have hml : j % pairedBlocksPerSuper < pairedBlocksPerSuper := Nat.mod_lt j (by decide)
  have hrem :
      seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true -
        2 ^ biShift * (seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true /
          2 ^ biShift) ≤ 2 ^ biShift - 1 := by
    have hdiv := Nat.div_add_mod
      (seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true) (2 ^ biShift)
    have hlt := Nat.mod_lt
      (seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true)
      (by decide : 0 < 2 ^ biShift)
    omega
  have hmul_le :
      2 ^ biShift * (seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true /
        2 ^ biShift) ≤
      seqRank (padText T false) (i * pairedSuperBits + pairedSuperBits / 2) true :=
    Nat.mul_div_le _ _
  by_cases hup : pairedBlocksPerSuper * i + biBlocksPerSuper ≤ j
  · simp only [hup, ↓reduceIte]
    have hle : i * pairedSuperBits + pairedSuperBits / 2 ≤ j * biBlockBits + biBlockMid := by
      simp only [pairedSuperBits_val, pairedBlocksPerSuper_val, biBlocksPerSuper_val,
      biBlockBits_val, biBlockMid_val]
        at hup ⊢
      omega
    have hsub := seqRank_sub_le (padText T false) hle true
    have hspan : j * biBlockBits + biBlockMid - (i * pairedSuperBits + pairedSuperBits / 2) ≤
        63232 := by
      simp only [pairedSuperBits_val, pairedBlocksPerSuper_val, biBlocksPerSuper_val,
      biBlockBits_val, biBlockMid_val]
        at hdm hml hup ⊢
      omega
    have hmono := seqRank_mono (padText T false) hle true
    simp only [biShift_val] at hrem hmul_le ⊢
    omega
  · simp only [hup, ↓reduceIte]
    have hle : j * biBlockBits + biBlockMid ≤ i * pairedSuperBits + pairedSuperBits / 2 := by
      simp only [pairedSuperBits_val, pairedBlocksPerSuper_val, biBlocksPerSuper_val,
      biBlockBits_val, biBlockMid_val]
        at hup ⊢
      omega
    have hmono := seqRank_mono (padText T false) hle true
    simp only [pairedSuperBits_val] at hbias_hi
    simp only [biShift_val] at hrem hmul_le ⊢
    omega

/-- Repaired paired-superblock BiRank16 structure reusing `BiRankBlock` and `biRankMask` with
double-sized superblocks `S' = 256 * 496 = 126976` (halving the L1 superblock array). -/
@[ext]
structure PairedBiRank16 (n : ℕ) where
  /-- Shifted 32-bit L1 offsets to the middle of each double-sized superblock (`⌊n / S'⌋ + 1`). -/
  superOffsets : Fin (n / pairedSuperBits + 1) → BitVec 32
  /-- 512-bit cache-line blocks storing the repaired 16-bit delta `b'_j` and 496 payload bits. -/
  blocks : Fin (n / biBlockBits + 1) → BiRankBlock

/-- Construct `PairedBiRank16` with matching lower-half bias `bias` (e.g. `63248` or `63488`). -/
def PairedBiRank16.build {n : ℕ} (T : BitString n) (bias : ℕ) : PairedBiRank16 n where
  superOffsets i := BitVec.ofNat 32 (pairedSuperOffset T i.val)
  blocks j :=
    BiRankBlock.build
      (BitVec.ofNat 16 (pairedDeltaRepaired T bias j.val))
      (fun k : Fin biBlockBits ↦ padText T false (j.val * biBlockBits + k.val))

/-- Query `PairedBiRank16` with matching lower-half bias `bias`, using the exact same 256-bit
mask-lookup popcount as `BiRank16`. -/
def PairedBiRank16.query {n : ℕ} (ds : PairedBiRank16 n) (bias : ℕ)
    (q : ℕ) (hq : q ≤ n) : ℕ :=
  let iq : Fin (n / pairedSuperBits + 1) :=
    ⟨q / pairedSuperBits, Nat.lt_succ_of_le (Nat.div_le_div_right hq)⟩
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
  let base := 2 ^ biShift * (ds.superOffsets iq).toNat + delta -
    if pairedSuperBits * iq.val + pairedSuperBits / 2 ≤ q then 0 else bias
  if pos.val < 256 then base - pop else base + pop

/-- Headline correctness theorem for repaired `PairedBiRank16` (Appendix B repair):
for EVERY binary text `T : Cslib.BitString n` with `n < 2^43`, EVERY matching lower-half bias
`S'/2 - 240 ≤ bias ≤ S'/2` (covering both `63248` and `63488`), and EVERY query `0 ≤ q ≤ n`,
`(PairedBiRank16.build T bias).query bias q hq = binRank T q`. -/
theorem PairedBiRank16.query_eq_binRank {n : ℕ} (hn : n < 2 ^ 43) (T : BitString n)
    {bias : ℕ} (hbias_lo : pairedSuperBits / 2 - biBlockMid ≤ bias)
    (hbias_hi : bias ≤ pairedSuperBits / 2)
    (q : ℕ) (hq : q ≤ n) :
    (PairedBiRank16.build T bias).query bias q hq = binRank T q := by
  unfold PairedBiRank16.query PairedBiRank16.build
  dsimp only
  set i := q / pairedSuperBits
  set j := q / biBlockBits
  set r := q % biBlockBits
  have hr : r < biBlockBits := Nat.mod_lt q (by decide)
  have hdm : j * biBlockBits + r = q := by
    simpa [j, r, Nat.mul_comm] using Nat.div_add_mod q biBlockBits
  have hji : j / pairedBlocksPerSuper = i := by
    dsimp only [i, j]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hs_lt : pairedSuperOffset T i < 2 ^ 32 := pairedSuperOffset_lt_two_pow_32 hn T i
  have hb_lt : pairedDeltaRepaired T bias j < 2 ^ 16 :=
    pairedDeltaRepaired_lt_two_pow_16 T hbias_hi j
  rw [BiRankBlock.extractDelta_build, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hb_lt]
  have hhalf_iff :
      pairedSuperBits * i + pairedSuperBits / 2 ≤ q ↔
        pairedBlocksPerSuper * i + biBlocksPerSuper ≤ j := by
    have hdm_s : i * pairedSuperBits + q % pairedSuperBits = q := by
      simpa [i, Nat.mul_comm] using Nat.div_add_mod q pairedSuperBits
    simp only [pairedSuperBits_val, pairedBlocksPerSuper_val, biBlocksPerSuper_val, biBlockBits_val]
      at hr hdm hdm_s ⊢
    omega
  have hbase :
      2 ^ biShift * pairedSuperOffset T i + pairedDeltaRepaired T bias j -
        (if pairedSuperBits * i + pairedSuperBits / 2 ≤ q then 0 else bias) =
        seqRank (padText T false) (j * biBlockBits + biBlockMid) true := by
    unfold pairedDeltaRepaired
    rw [hji]
    by_cases hup : pairedBlocksPerSuper * i + biBlocksPerSuper ≤ j
    · have hq_up : pairedSuperBits * i + pairedSuperBits / 2 ≤ q := hhalf_iff.mpr hup
      have hle := pairedSuper_mul_le_upper T (hji.symm ▸ hup)
      rw [hji] at hle
      simp only [hup, hq_up, ↓reduceIte, Nat.sub_zero]
      omega
    · have hq_lo : ¬ pairedSuperBits * i + pairedSuperBits / 2 ≤ q := mt hhalf_iff.mp hup
      have hlt : j < pairedBlocksPerSuper * (j / pairedBlocksPerSuper) + biBlocksPerSuper := by
        rw [hji]; omega
      have hle := pairedSuper_mul_le_lower T hbias_lo hlt
      rw [hji] at hle
      simp only [hup, hq_lo, ↓reduceIte]
      omega
  rw [hbase, binRank_eq_seqRank T hq]
  by_cases hlt : r < biBlockMid
  · have hpos : q % biBlockBits + biHeaderBits < 256 := by
      change r < 240 at hlt; change r + 16 < 256; omega
    simp only [hpos, ↓reduceIte]
    have hpop := biRankBlock_lo_masked_popcount
      (BitVec.ofNat 16 (pairedDeltaRepaired T bias j))
      (fun k : Fin biBlockBits ↦ padText T false (j * biBlockBits + k.val)) hlt
    rw [hpop]
    have hsum_eq :
        (∑ k ∈ Finset.Ico r biBlockMid,
          if padText (fun k : Fin biBlockBits ↦ padText T false (j * biBlockBits + k.val))
            false k = true then 1 else 0) =
        ∑ m ∈ Finset.Ico q (j * biBlockBits + biBlockMid),
          if padText T false m = true then 1 else 0 := by
      refine Finset.sum_bij (fun k _ ↦ j * biBlockBits + k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨m - j * biBlockBits, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hk496 : k < biBlockBits := by
          simp only [biBlockBits_val, biBlockMid_val] at hk ⊢; omega
        rw [padText_of_lt _ false hk496]
    rw [hsum_eq]
    have hsplit := seqRank_eq_add_sum_Ico (padText T false) (a := q)
      (b := j * biBlockBits + biBlockMid) (by omega) true
    omega
  · have hge : biBlockMid ≤ r := Nat.le_of_not_lt hlt
    have hpos : ¬ q % biBlockBits + biHeaderBits < 256 := by
      change 240 ≤ r at hge; change ¬ r + 16 < 256; omega
    simp only [hpos, ↓reduceIte]
    have hpop := biRankBlock_hi_masked_popcount
      (BitVec.ofNat 16 (pairedDeltaRepaired T bias j))
      (fun k : Fin biBlockBits ↦ padText T false (j * biBlockBits + k.val)) hge hr
    rw [hpop]
    have hsum_eq :
        (∑ k ∈ Finset.Ico biBlockMid r,
          if padText (fun k : Fin biBlockBits ↦ padText T false (j * biBlockBits + k.val))
            false k = true then 1 else 0) =
        ∑ m ∈ Finset.Ico (j * biBlockBits + biBlockMid) q,
          if padText T false m = true then 1 else 0 := by
      refine Finset.sum_bij (fun k _ ↦ j * biBlockBits + k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨m - j * biBlockBits, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hk496 : k < biBlockBits := by simp only [biBlockBits_val] at hr ⊢; omega
        rw [padText_of_lt _ false hk496]
    rw [hsum_eq]
    have hsplit := seqRank_eq_add_sum_Ico (padText T false) (a := j * biBlockBits + biBlockMid)
      (b := q) (by omega) true
    omega

/-- Pairing superblocks halves the L1 superblock space overhead from `1 / 1984` to `1 / 3968`
(`main.tex:537-539, 925`). -/
theorem pairedBiRank16_superOverhead_halved :
    (32 : ℚ) / pairedSuperBits = (1 / 2) * ((32 : ℚ) / biSuperBits) ∧
      (32 : ℚ) / pairedSuperBits = 1 / 3968 := by
  norm_num [pairedSuperBits_val, biSuperBits_val]

/-- Non-degenerate witness verifying repaired `PairedBiRank16.query_eq_binRank` for BOTH bias
choices (`S'/2 - 240 = 63248` and `S'/2 = 63488`) across lower-half and upper-half queries on a
full paired superblock. -/
theorem pairedBiRank16_nonvacuity_witness :
    let T : BitString pairedSuperBits := fun k ↦ decide (k.val % 5 = 0 ∨ k.val % 11 = 3)
    (PairedBiRank16.build T 63248).query 63248 100 (by decide) = binRank T 100 ∧
    (PairedBiRank16.build T 63248).query 63248 70000 (by decide) = binRank T 70000 ∧
    (PairedBiRank16.build T 63488).query 63488 100 (by decide) = binRank T 100 ∧
    (PairedBiRank16.build T 63488).query 63488 70000 (by decide) = binRank T 70000 := by
  intro T
  exact ⟨PairedBiRank16.query_eq_binRank (by decide) T (by decide) (by decide) 100 (by decide),
    PairedBiRank16.query_eq_binRank (by decide) T (by decide) (by decide) 70000 (by decide),
    PairedBiRank16.query_eq_binRank (by decide) T (by decide) (by decide) 100 (by decide),
    PairedBiRank16.query_eq_binRank (by decide) T (by decide) (by decide) 70000 (by decide)⟩

end Papers.arxiv_2602_04103
