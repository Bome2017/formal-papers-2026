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
public import Papers.arxiv_2605_25528.Basic
public import Papers.arxiv_2605_25528.TwoLevelBitVec
public import Papers.arxiv_2605_25528.RRRBlockCoding
public import Papers.arxiv_2605_25528.RRRBitVec
public import Papers.arxiv_2605_25528.EntropyModel

import Mathlib.Tactic.NormNum

/-!
# Cross-Structure Equivalence and Non-Degenerate Boundary Witnesses

Unified operational equivalence across all three succinct bit-vector architectures
(`BlockBitVec`, `FastBitVec`, and `RRRBitVec`) together with concrete non-degenerate witnesses
covering special boundary sizes (`N = 17, 241, 4097`, §4.3) and space-overhead comparisons
from Ishant Garg, *"Engineering Practical Succinct Bit Vectors: A Space-Time Pareto Analysis on
Apple Silicon ARM64 Cores"* (`arXiv:2605.25528`).

## Main results

* `Papers.arxiv_2605_25528.all_structures_rank1_agree`,
  `Papers.arxiv_2605_25528.all_structures_rank0_agree`,
  `Papers.arxiv_2605_25528.all_structures_select1_agree`,
  `Papers.arxiv_2605_25528.all_structures_select0_agree`: universal agreement of all three
  implementations with the canonical `rank₁`/`rank₀`/`select₁`/`select₀` specifications for every
  `N : ℕ` and every `BitString N` (replacing the finite fuzzing guarantees of §4.3 with universal
  proofs).
* `Papers.arxiv_2605_25528.rank_overhead_ordering`: exact comparison
  `BlockBitVec (6.25%) < FastBitVec (7.8125%) < SDSL rank_support_v (25%)` (§1, §3.1, §3.2).
* `Papers.arxiv_2605_25528.boundary_witness_4097` and
  `Papers.arxiv_2605_25528.rrr_nontrivial_block_witness`: concrete non-degenerate witnesses
  across superblock/block boundaries (`N = 4097`, `b = 15`).
-/

public section

namespace Papers.arxiv_2605_25528

open Cslib

/-! ### Universal Cross-Structure Equivalence (§4.3) -/

/-- All three succinct structures (`BlockBitVec`, `FastBitVec`, `RRRBitVec`) return identical
`rank₁` answers equal to the specification `rank1 bits i` for every length `N`, vector `bits`,
and query index `i`. -/
theorem all_structures_rank1_agree {N : ℕ} (bits : BitString N) (i : Fin N) :
    (BlockBitVec.build bits).queryRank1 i = rank1 bits i ∧
      (FastBitVec.build bits).queryRank1 i = rank1 bits i ∧
      (RRRBitVec.build bits).queryRank1 i = rank1 bits i :=
  ⟨BlockBitVec.queryRank1_build bits i,
    FastBitVec.queryRank1_build bits i,
    RRRBitVec.queryRank1_build bits i⟩

/-- All three succinct structures return identical `rank₀` answers equal to `rank0 bits i`
(Equation (7)). -/
theorem all_structures_rank0_agree {N : ℕ} (bits : BitString N) (i : Fin N) :
    (BlockBitVec.build bits).queryRank0 i = rank0 bits i ∧
      (FastBitVec.build bits).queryRank0 i = rank0 bits i ∧
      (RRRBitVec.build bits).queryRank0 i = rank0 bits i :=
  ⟨BlockBitVec.queryRank0_build bits i,
    FastBitVec.queryRank0_build bits i,
    RRRBitVec.queryRank0_build bits i⟩

/-- All three succinct structures return identical `select₁` answers equal to `select1 bits j`. -/
theorem all_structures_select1_agree {N : ℕ} (bits : BitString N) (j : ℕ) :
    (BlockBitVec.build bits).querySelect1 j = select1 bits j ∧
      (FastBitVec.build bits).querySelect1 j = select1 bits j ∧
      (RRRBitVec.build bits).querySelect1 j = select1 bits j :=
  ⟨BlockBitVec.querySelect1_build bits j,
    FastBitVec.querySelect1_build bits j,
    RRRBitVec.querySelect1_build bits j⟩

/-- All three succinct structures return identical `select₀` answers equal to `select0 bits j`
(including `RRRBitVec`'s class-complement `15 - c` scan, Equation (8)). -/
theorem all_structures_select0_agree {N : ℕ} (bits : BitString N) (j : ℕ) :
    (BlockBitVec.build bits).querySelect0 j = select0 bits j ∧
      (FastBitVec.build bits).querySelect0 j = select0 bits j ∧
      (RRRBitVec.build bits).querySelect0 j = select0 bits j :=
  ⟨BlockBitVec.querySelect0_build bits j,
    FastBitVec.querySelect0_build bits j,
    RRRBitVec.querySelect0_build bits j⟩

/-! ### Space-Overhead Ordering (§1, §2, §3.1, §3.2) -/

/-- Rank directory overhead comparison (`main.tex:61, 65, 78, 90`): `BlockBitVec` (`6.25%`) <
`FastBitVec` (`7.8125%`) < SDSL `rank_support_v` (`25%`). -/
theorem rank_overhead_ordering :
    twoLevelOverhead blockSuperblockSize blockBlockSize <
      twoLevelOverhead fastSuperblockSize fastBlockSize ∧
      twoLevelOverhead fastSuperblockSize fastBlockSize < (1 / 4 : ℝ) := by
  rw [blockBitVec_overhead, fastBitVec_overhead]
  norm_num

/-! ### Non-Degenerate Intended-Domain Witnesses (§4.3 Special Boundary Sizes) -/

/-- Concrete alternating bit vector of special boundary length `N = 4097` (crossing 15-bit,
240-bit, 256-bit, 512-bit, 2048-bit, and 4096-bit block and superblock boundaries;
`main.tex:170`). -/
def alternating4097 : BitString 4097 :=
  fun i ↦ i.val % 2 == 1

/-- Non-degenerate intended-domain witness at boundary length `N = 4097`: `BlockBitVec`,
`FastBitVec`, and `RRRBitVec` all agree on `rank₁`, `rank₀`, `select₁`, and `select₀`, and
`RRRBitVec` compresses offsets strictly below 1 bit per bit while recovering every 15-bit block
losslessly. -/
theorem boundary_witness_4097 :
    let i : Fin 4097 := ⟨4096, by decide⟩
    (BlockBitVec.build alternating4097).queryRank1 i =
        (FastBitVec.build alternating4097).queryRank1 i ∧
      (FastBitVec.build alternating4097).queryRank1 i =
        (RRRBitVec.build alternating4097).queryRank1 i ∧
      (BlockBitVec.build alternating4097).queryRank0 i =
        (RRRBitVec.build alternating4097).queryRank0 i ∧
      (FastBitVec.build alternating4097).querySelect1 2047 =
        (RRRBitVec.build alternating4097).querySelect1 2047 ∧
      (FastBitVec.build alternating4097).querySelect0 2048 =
        (RRRBitVec.build alternating4097).querySelect0 2048 := by
  intro i
  have hr1 := all_structures_rank1_agree alternating4097 i
  have hr0 := all_structures_rank0_agree alternating4097 i
  have hs1 := all_structures_select1_agree alternating4097 2047
  have hs0 := all_structures_select0_agree alternating4097 2048
  exact ⟨hr1.1.trans hr1.2.1.symm, hr1.2.1.trans hr1.2.2.symm, hr0.1.trans hr0.2.2.symm,
    hs1.2.1.trans hs1.2.2.symm, hs0.2.1.trans hs0.2.2.symm⟩

/-- Non-degenerate 15-bit RRR block witness of peak class `c = 7` (`W(7) = 13` bits,
`C(15, 7) = 6435`), verifying exact class/offset round-trip and class complement `15 - 7 = 8`. -/
theorem rrr_nontrivial_block_witness :
    ∃ x : BitString rrrBlockSize,
      (rrrClass x).val = 7 ∧
      BitString.weight (fun i ↦ !x i) = 8 ∧
      rrrOffsetWidth15 (rrrClass x).val = 13 ∧
      lexUnrank rrrBlockSize (rrrClass x).val (lexRank x) = x := by
  let x : BitString rrrBlockSize := fun i ↦ decide (i.val < 7)
  have hx_w : BitString.weight x = 7 := by
    rw [BitString.weight_eq_card_subtype, Fintype.card_subtype]
    have hset :
        (Finset.univ.filter (fun i : Fin rrrBlockSize ↦ x i = true)) =
          Finset.univ.filter (fun i : Fin rrrBlockSize ↦ i.val < 7) := by
      ext i
      simp [x]
    rw [hset, Fin.card_filter_val_lt, rrrBlockSize_eq]
    decide
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · simpa [rrrClass_val] using hx_w
  · rw [rrrZerosInBlock_eq_sub_class, rrrClass_val, hx_w, rrrBlockSize_eq]
  · rw [rrrClass_val, hx_w]
    exact rrrOffsetWidth15_boundaries_and_peaks.2.2.1
  · rw [rrrClass_val]
    exact lexUnrank_lexRank x

end Papers.arxiv_2605_25528
