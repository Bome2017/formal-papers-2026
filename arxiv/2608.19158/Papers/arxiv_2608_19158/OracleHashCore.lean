module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.OracleGFMulEval
public import Papers.arxiv_2608_19158.HeavyHitters

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log

/-!
# Polylogarithmic-Depth Estrin Trinomial-Hash Oracle Substitution: Core Construction

This module constructs the polylogarithmic-depth oracle-substitution compiler
`substHashCircuit C r coeffs`, replacing every parallel coherent phase-oracle query layer in a
`LayeredOracleCircuit` `C` with an exact pure-quantum `LayeredCircuit` implementing a degree-`< k`
polynomial hash over `GF(2^{2r})` (`r = 3 ^ s`, `m + 1 ≤ 2r`) via **Estrin's parallel
divide-and-conquer scheme** (`O((log k)^2 + log k * log r + log m)` depth per query layer, even
when `k = poly(n)`).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.trinomialLimb`: canonical trinomial limb
  `3 ^ trinomialStepAux (m + 1)`.
* `Papers.arxiv_2608_19158.hashSlotStride`, `slotHashPreDepth`, `slotHashPreLayers`:
  per-slot Estrin hash pre-computation gadget and wire layout.
* `Papers.arxiv_2608_19158.substHashLayer`, `substHashCircuit`: full pure-`LayeredCircuit`
  oracle-substitution compiler.

## Main results

* `Papers.arxiv_2608_19158.trinomialLimb_eq`, `le_two_mul_trinomialLimb`,
  `two_mul_trinomialLimb_le`.
* `Papers.arxiv_2608_19158.length_slotHashPreLayers`, `slotHashPreDepth_le`.
* `Papers.arxiv_2608_19158.mem_gateCodeWires_slotHashPreLayers`,
  `target_mem_slotHashPreLayers`, `isClassical_slotHashPreLayers`.
* `Papers.arxiv_2608_19158.wellFormed_substHashCircuit`, `depth_substHashCircuit_le`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Probability

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Canonical Trinomial Limb Selection for Query Width `m` -/

/-- Canonical trinomial limb `r = 3 ^ s` for query width `m` (`m + 1` query bits). -/
@[expose] def trinomialLimb (m : ℕ) : ℕ :=
  3 ^ trinomialStepAux (m + 1)

lemma trinomialLimb_eq_aux (m : ℕ) : trinomialLimb m = 3 ^ trinomialStepAux (m + 1) := rfl

lemma trinomialStep_two_pow_succ (m : ℕ) :
    trinomialStep (2 ^ (m + 1)) 1 = trinomialStepAux (m + 1) := by
  unfold trinomialStep trinomialTargetBits
  have h2 : 2 ≤ 2 ^ (m + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (Nat.succ_pos m)
  rw [max_eq_left h2, Nat.clog_pow 2 (m + 1) one_lt_two, max_eq_left (by omega : max 1 1 ≤ m + 1)]

lemma trinomialLimb_eq (m : ℕ) :
    trinomialLimb m = 3 ^ trinomialStep (2 ^ (m + 1)) 1 := by
  rw [trinomialLimb, trinomialStep_two_pow_succ]

lemma trinomialLimb_pos (m : ℕ) : 1 ≤ trinomialLimb m :=
  Nat.one_le_pow _ 3 (by norm_num)

lemma le_two_mul_trinomialLimb (m : ℕ) : m + 1 ≤ 2 * trinomialLimb m :=
  le_two_mul_three_pow_trinomialStepAux (m + 1)

lemma two_mul_trinomialLimb_le (m : ℕ) : 2 * trinomialLimb m ≤ 3 * (m + 1) := by
  have h := two_mul_three_pow_trinomialStepAux_le (m + 1)
  rwa [max_eq_left (Nat.succ_pos m)] at h

lemma two_mul_trinomialLimb_eq_trinomialDeg (m : ℕ) :
    2 * trinomialLimb m = trinomialDeg (2 ^ (m + 1)) 1 := by
  rw [trinomialLimb_eq, trinomialDeg]

/-! ### Part 2: Estrin Per-Slot Ancilla Layout and Depth Helpers -/

/-- Ceiling binary log of `max k 1` (number of Estrin squaring / reduction levels). -/
@[expose] def hLk (k : ℕ) : ℕ := Nat.clog 2 (max k 1)

/-- Power-of-two padded coefficient count `2 ^ hLk k`. -/
@[expose] def hPk (k : ℕ) : ℕ := cappedPow2 (2 * max k 1 + 2) (hLk k)

/-- Ceiling binary log of `m + 1` (non-zero check AND-tree depth). -/
@[expose] def hLm (m : ℕ) : ℕ := Nat.clog 2 (m + 1)

/-- Power-of-two padded query width `2 ^ hLm m`. -/
@[expose] def hPm (m : ℕ) : ℕ := cappedPow2 (2 * (m + 1) + 2) (hLm m)

/-- Offset of the `Lk` squaring multiplier ancilla banks inside a hash slot. -/
@[expose] def hOffSqAnc (r k : ℕ) : ℕ :=
  (hLk k + 1) * (2 * r)

/-- Offset of the `(Lk + 1) × Pk` Estrin value table inside a hash slot. -/
@[expose] def hOffVal (r k : ℕ) : ℕ :=
  hOffSqAnc r k + hLk k * gfMulAncSize r

/-- Offset of the `Lk × D × Pk` power fan-out bank inside a hash slot. -/
@[expose] def hOffUFan (r k : ℕ) : ℕ :=
  hOffVal r k + (hLk k + 1) * hPk k * (2 * r)

/-- Offset of the `Lk × Pk × D` transposed power-copy bank inside a hash slot. -/
@[expose] def hOffUCopy (r k : ℕ) : ℕ :=
  hOffUFan r k + hLk k * (2 * r) * hPk k

/-- Offset of the `Lk × Pk` Estrin multiplication ancilla bank inside a hash slot. -/
@[expose] def hOffEstAnc (r k : ℕ) : ℕ :=
  hOffUCopy r k + hLk k * hPk k * (2 * r)

/-- Offset of the `Pm`-bit non-zero check input buffer inside a hash slot. -/
@[expose] def hOffNzIn (r k : ℕ) : ℕ :=
  hOffEstAnc r k + hLk k * hPk k * gfMulAncSize r

/-- Offset of the non-zero check AND-tree bank inside a hash slot. -/
@[expose] def hOffNzAnd (m r k : ℕ) : ℕ :=
  hOffNzIn r k + hPm m

/-- Size of the non-zero check AND-tree bank. -/
@[expose] def hAndSz (m : ℕ) : ℕ :=
  max (hLm m) 1 * hPm m

/-- Wire holding `decide (u ≠ 0)` inside a hash slot starting at `base`. -/
@[expose] def hNotZeroW (m r k base : ℕ) : ℕ :=
  base + hOffNzAnd m r k + hAndSz m

/-- Wire holding `s.2 ∧ (u ≠ 0)` inside a hash slot starting at `base`. -/
@[expose] def hTmpKickW (m r k base : ℕ) : ℕ :=
  hNotZeroW m r k base + 1

/-- Phase-kickback wire holding `s.2 ∧ (u ≠ 0) ∧ hashBit(u)` inside a hash slot. -/
@[expose] def hKickW (m r k base : ℕ) : ℕ :=
  hNotZeroW m r k base + 2

/-- Total ancilla wires allocated per parallel oracle slot by `substHashCircuit`. -/
@[expose] def hashSlotStride (m r k : ℕ) : ℕ :=
  hOffNzAnd m r k + hAndSz m + 3

/-- Exact layer count of one Estrin level `e` (`fanU`, `copyU`, parallel `gfMul`, `addEven`). -/
@[expose] def hEstrinLevelDepth (r k : ℕ) : ℕ :=
  (hLk k + 1) + 1 + gfMulDepth r + 1

/-- Exact layer count of `slotHashPreLayers m r coeffs s base` (`k = coeffs.length`). -/
@[expose] def slotHashPreDepth (m r k : ℕ) : ℕ :=
  1 + hLk k * gfMulDepth r + 1 + hLk k * hEstrinLevelDepth r k + 2 + max (hLm m) 1 + 4

lemma hLk_eq (k : ℕ) : hLk k = Nat.clog 2 (max k 1) := rfl

lemma hPk_eq_cappedPow2 (k : ℕ) : hPk k = cappedPow2 (2 * max k 1 + 2) (hLk k) := rfl

lemma hLm_eq (m : ℕ) : hLm m = Nat.clog 2 (m + 1) := rfl

lemma hPm_eq_cappedPow2 (m : ℕ) : hPm m = cappedPow2 (2 * (m + 1) + 2) (hLm m) := rfl

lemma hOffSqAnc_eq (r k : ℕ) : hOffSqAnc r k = (hLk k + 1) * (2 * r) := rfl

lemma hOffVal_eq (r k : ℕ) : hOffVal r k = hOffSqAnc r k + hLk k * gfMulAncSize r := rfl

lemma hOffUFan_eq (r k : ℕ) :
    hOffUFan r k = hOffVal r k + (hLk k + 1) * hPk k * (2 * r) := rfl

lemma hOffUCopy_eq (r k : ℕ) :
    hOffUCopy r k = hOffUFan r k + hLk k * (2 * r) * hPk k := rfl

lemma hOffEstAnc_eq (r k : ℕ) :
    hOffEstAnc r k = hOffUCopy r k + hLk k * hPk k * (2 * r) := rfl

lemma hOffNzIn_eq (r k : ℕ) :
    hOffNzIn r k = hOffEstAnc r k + hLk k * hPk k * gfMulAncSize r := rfl

lemma hOffNzAnd_eq (m r k : ℕ) : hOffNzAnd m r k = hOffNzIn r k + hPm m := rfl

lemma hAndSz_eq (m : ℕ) : hAndSz m = max (hLm m) 1 * hPm m := rfl

lemma hNotZeroW_eq (m r k base : ℕ) :
    hNotZeroW m r k base = base + hOffNzAnd m r k + hAndSz m := rfl

lemma hTmpKickW_eq (m r k base : ℕ) : hTmpKickW m r k base = hNotZeroW m r k base + 1 := rfl

lemma hKickW_eq (m r k base : ℕ) : hKickW m r k base = hNotZeroW m r k base + 2 := rfl

lemma hashSlotStride_eq (m r k : ℕ) : hashSlotStride m r k = hOffNzAnd m r k + hAndSz m + 3 := rfl

lemma hEstrinLevelDepth_eq (r k : ℕ) :
    hEstrinLevelDepth r k = (hLk k + 1) + 1 + gfMulDepth r + 1 := rfl

lemma slotHashPreDepth_eq (m r k : ℕ) :
    slotHashPreDepth m r k =
      1 + hLk k * gfMulDepth r + 1 + hLk k * hEstrinLevelDepth r k + 2 + max (hLm m) 1 + 4 := rfl

lemma hPk_eq (k : ℕ) : hPk k = 2 ^ hLk k := by
  unfold hPk hLk
  rw [cappedPow2_eq, min_eq_right (two_pow_clog_le_two_mul_add_two (max k 1))]

lemma le_hPk (k : ℕ) : k ≤ hPk k := by
  rw [hPk_eq]; exact le_trans (le_max_left k 1) (Nat.le_pow_clog one_lt_two (max k 1))

lemma one_le_hPk (k : ℕ) : 1 ≤ hPk k := by
  rw [hPk_eq]; exact Nat.one_le_pow _ 2 two_pos

lemma hPm_eq (m : ℕ) : hPm m = 2 ^ hLm m := by
  unfold hPm hLm
  rw [cappedPow2_eq, min_eq_right (two_pow_clog_le_two_mul_add_two (m + 1))]

lemma succ_le_hPm (m : ℕ) : m + 1 ≤ hPm m := by
  rw [hPm_eq]; exact Nat.le_pow_clog one_lt_two (m + 1)

lemma one_le_hPm (m : ℕ) : 1 ≤ hPm m := by
  have := succ_le_hPm m; omega

lemma hHalf_eq {k e : ℕ} (he : e < hLk k) :
    cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) = 2 ^ (hLk k - 1 - e) := by
  have hle : hLk k - 1 - e ≤ Nat.clog 2 (max k 1) := by unfold hLk at he ⊢; omega
  rw [cappedPow2_eq, min_eq_right
    (le_trans (Nat.pow_le_pow_right two_pos hle)
      (two_pow_clog_le_two_mul_add_two (max k 1)))]

lemma two_mul_hHalf_le_hPk {k e : ℕ} (he : e < hLk k) :
    2 * cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) ≤ hPk k := by
  rw [hHalf_eq he, hPk_eq]
  calc 2 * 2 ^ (hLk k - 1 - e) = 2 ^ (hLk k - 1 - e + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 ^ hLk k := Nat.pow_le_pow_right two_pos (by omega)

lemma slotHashPreDepth_le (m r k : ℕ) :
    slotHashPreDepth m r k ≤
      hLk k * (hLk k + 8 * Nat.clog 2 (max (2 * r) 1) + 19) + max (hLm m) 1 + 8 := by
  unfold slotHashPreDepth hEstrinLevelDepth
  have hmul : gfMulDepth r ≤ 4 * Nat.clog 2 (max (2 * r) 1) + 8 := gfMulDepth_le r
  have h1 : hLk k * gfMulDepth r ≤ hLk k * (4 * Nat.clog 2 (max (2 * r) 1) + 8) :=
    Nat.mul_le_mul_left _ hmul
  have h2 : hLk k * (hLk k + 1 + 1 + gfMulDepth r + 1) ≤
      hLk k * (hLk k + 4 * Nat.clog 2 (max (2 * r) 1) + 11) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : hLk k * (4 * Nat.clog 2 (max (2 * r) 1) + 8) +
      hLk k * (hLk k + 4 * Nat.clog 2 (max (2 * r) 1) + 11) =
      hLk k * (hLk k + 8 * Nat.clog 2 (max (2 * r) 1) + 19) := by ring
  omega

/-! ### Part 3: Per-Slot Estrin Pre-Computation Gadget `slotHashPreLayers` -/

/-- Stage 1: copy the `m + 1` query wires of `s` into `uPow[0][0..m+1)`. -/
@[expose] def hStageCopyU (m : ℕ) (s : OracleSlot) (base : ℕ) : List GateCode :=
  (List.range (m + 1)).map fun b ↦ (false, base + b, [s.1.getD b 0])

/-- Stage 2: repeated squarings `uPow[e + 1] = uPow[e]^2` for `e < hLk k`. -/
@[expose] def hStageSq (r k base : ℕ) : List (List GateCode) :=
  (List.range (hLk k)).flatMap fun e ↦
    gfMulLayers r (base + e * (2 * r)) (base + e * (2 * r)) (base + (e + 1) * (2 * r))
      (base + hOffSqAnc r k + e * gfMulAncSize r)

/-- Stage 3: load `coeffs` bits into `val[0, j]` (`j < coeffs.length`, `b < 2 * r`). -/
@[expose] def hStageInitVal (r : ℕ) (coeffs : List (List Bool)) (base : ℕ) : List GateCode :=
  ((List.range (coeffs.length * (2 * r))).filter fun idx ↦
    (coeffs.getD (idx / (2 * r)) []).getD (idx % (2 * r)) false).map fun idx ↦
      (false, base + hOffVal r coeffs.length + idx, [])

/-- Stage 4a for level `e`: fan out each bit `b < 2 * r` of `uPow[e]` into `hPk k` copies. -/
@[expose] def hStageEstrinFanU (r k base e : ℕ) : List (List GateCode) :=
  transposeBlocks (hLk k + 1)
    ((List.range (2 * r)).map fun b ↦
      fanOutTreeLayers (2 * max k 1 + 2) (base + e * (2 * r) + b)
        (base + hOffUFan r k + (e * (2 * r) + b) * hPk k) (hLk k))

/-- Stage 4b for level `e`: transpose `uFan[e, b][j]` into contiguous `uCopy[e, j][b]`. -/
@[expose] def hStageEstrinCopyU (r k base e : ℕ) : List GateCode :=
  (List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * r))).map fun idx ↦
    (false, base + hOffUCopy r k + (e * hPk k + idx / (2 * r)) * (2 * r) + idx % (2 * r),
      [base + hOffUFan r k + (e * (2 * r) + idx % (2 * r)) * hPk k + idx / (2 * r)])

/-- Stage 4c for level `e`: parallel `gfMulLayers` computing
`val[e, 2*j + 1] * uPow[e]` into `val[e + 1, j]`. -/
@[expose] def hStageEstrinMul (r k base e : ℕ) : List (List GateCode) :=
  transposeBlocks (gfMulDepth r)
    ((List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e))).map fun j ↦
      gfMulLayers r
        (base + hOffVal r k + (e * hPk k + (2 * j + 1)) * (2 * r))
        (base + hOffUCopy r k + (e * hPk k + j) * (2 * r))
        (base + hOffVal r k + ((e + 1) * hPk k + j) * (2 * r))
        (base + hOffEstAnc r k + (e * hPk k + j) * gfMulAncSize r))

/-- Stage 4d for level `e`: XOR `val[e, 2*j]` into `val[e + 1, j]`. -/
@[expose] def hStageEstrinAdd (r k base e : ℕ) : List GateCode :=
  (List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * r))).map fun idx ↦
    (false, base + hOffVal r k + ((e + 1) * hPk k + idx / (2 * r)) * (2 * r) + idx % (2 * r),
      [base + hOffVal r k + (e * hPk k + 2 * (idx / (2 * r))) * (2 * r) + idx % (2 * r)])

/-- One complete Estrin divide-and-conquer level `e`. -/
@[expose] def hStageEstrinLevel (r k base e : ℕ) : List (List GateCode) :=
  hStageEstrinFanU r k base e ++ [hStageEstrinCopyU r k base e] ++
    hStageEstrinMul r k base e ++ [hStageEstrinAdd r k base e]

/-- Stage 4: all `hLk k` sequential Estrin levels. -/
@[expose] def hStageEstrin (r k base : ℕ) : List (List GateCode) :=
  (List.range (hLk k)).flatMap fun e ↦ hStageEstrinLevel r k base e

/-- Stage 5: non-zero check (`u ≠ 0`) and phase-kickback computation into `hKickW`. -/
@[expose] def hStageNzKick (m r k : ℕ) (s : OracleSlot) (base : ℕ) : List (List GateCode) :=
  let nzCopy : List GateCode :=
    (List.range (m + 1)).map fun b ↦ (false, base + hOffNzIn r k + b, [s.1.getD b 0])
  let nzFlip : List GateCode :=
    (List.range (hPm m)).map fun b ↦ (false, base + hOffNzIn r k + b, [])
  let nzAnd := andTreeLayers (2 * (m + 1) + 2) (base + hOffNzIn r k)
    (base + hOffNzAnd m r k) (hLm m)
  let isZeroW := binTreeOutWire (base + hOffNzAnd m r k) (hPm m) (hLm m)
  [nzCopy, nzFlip] ++ nzAnd ++
    [ [(false, hNotZeroW m r k base, [isZeroW])],
      [(false, hNotZeroW m r k base, [])],
      [(false, hTmpKickW m r k base, [s.2, hNotZeroW m r k base])],
      [(false, hKickW m r k base,
          [hTmpKickW m r k base, base + hOffVal r k + hLk k * hPk k * (2 * r)])] ]

/-- Full polylogarithmic-depth pre-computation layers for one hash-substituted oracle slot. -/
@[expose] def slotHashPreLayers (m r : ℕ) (coeffs : List (List Bool)) (s : OracleSlot)
    (base : ℕ) : List (List GateCode) :=
  [hStageCopyU m s base] ++ hStageSq r coeffs.length base ++ [hStageInitVal r coeffs base] ++
    hStageEstrin r coeffs.length base ++ hStageNzKick m r coeffs.length s base

lemma hStageCopyU_eq (m : ℕ) (s : OracleSlot) (base : ℕ) :
    hStageCopyU m s base =
      (List.range (m + 1)).map fun b ↦ (false, base + b, [s.1.getD b 0]) := rfl

lemma hStageSq_eq (r k base : ℕ) :
    hStageSq r k base =
      (List.range (hLk k)).flatMap fun e ↦
        gfMulLayers r (base + e * (2 * r)) (base + e * (2 * r)) (base + (e + 1) * (2 * r))
          (base + hOffSqAnc r k + e * gfMulAncSize r) := rfl

lemma hStageInitVal_eq (r : ℕ) (coeffs : List (List Bool)) (base : ℕ) :
    hStageInitVal r coeffs base =
      ((List.range (coeffs.length * (2 * r))).filter fun idx ↦
        (coeffs.getD (idx / (2 * r)) []).getD (idx % (2 * r)) false).map fun idx ↦
          (false, base + hOffVal r coeffs.length + idx, []) := rfl

lemma hStageEstrinFanU_eq (r k base e : ℕ) :
    hStageEstrinFanU r k base e =
      transposeBlocks (hLk k + 1)
        ((List.range (2 * r)).map fun b ↦
          fanOutTreeLayers (2 * max k 1 + 2) (base + e * (2 * r) + b)
            (base + hOffUFan r k + (e * (2 * r) + b) * hPk k) (hLk k)) := rfl

lemma hStageEstrinCopyU_eq (r k base e : ℕ) :
    hStageEstrinCopyU r k base e =
      (List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * r))).map fun idx ↦
        (false, base + hOffUCopy r k + (e * hPk k + idx / (2 * r)) * (2 * r) + idx % (2 * r),
          [base + hOffUFan r k + (e * (2 * r) + idx % (2 * r)) * hPk k + idx / (2 * r)]) := rfl

lemma hStageEstrinMul_eq (r k base e : ℕ) :
    hStageEstrinMul r k base e =
      transposeBlocks (gfMulDepth r)
        ((List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e))).map fun j ↦
          gfMulLayers r
            (base + hOffVal r k + (e * hPk k + (2 * j + 1)) * (2 * r))
            (base + hOffUCopy r k + (e * hPk k + j) * (2 * r))
            (base + hOffVal r k + ((e + 1) * hPk k + j) * (2 * r))
            (base + hOffEstAnc r k + (e * hPk k + j) * gfMulAncSize r)) := rfl

lemma hStageEstrinAdd_eq (r k base e : ℕ) :
    hStageEstrinAdd r k base e =
      (List.range (cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) * (2 * r))).map fun idx ↦
        (false, base + hOffVal r k + ((e + 1) * hPk k + idx / (2 * r)) * (2 * r) + idx % (2 * r),
          [base + hOffVal r k +
            (e * hPk k + 2 * (idx / (2 * r))) * (2 * r) + idx % (2 * r)]) := rfl

lemma hStageEstrinLevel_eq (r k base e : ℕ) :
    hStageEstrinLevel r k base e =
      hStageEstrinFanU r k base e ++ [hStageEstrinCopyU r k base e] ++
        hStageEstrinMul r k base e ++ [hStageEstrinAdd r k base e] := rfl

lemma hStageEstrin_eq (r k base : ℕ) :
    hStageEstrin r k base = (List.range (hLk k)).flatMap fun e ↦ hStageEstrinLevel r k base e := rfl

lemma hStageNzKick_eq (m r k : ℕ) (s : OracleSlot) (base : ℕ) :
    hStageNzKick m r k s base =
      let nzCopy : List GateCode :=
        (List.range (m + 1)).map fun b ↦ (false, base + hOffNzIn r k + b, [s.1.getD b 0])
      let nzFlip : List GateCode :=
        (List.range (hPm m)).map fun b ↦ (false, base + hOffNzIn r k + b, [])
      let nzAnd := andTreeLayers (2 * (m + 1) + 2) (base + hOffNzIn r k)
        (base + hOffNzAnd m r k) (hLm m)
      let isZeroW := binTreeOutWire (base + hOffNzAnd m r k) (hPm m) (hLm m)
      [nzCopy, nzFlip] ++ nzAnd ++
        [ [(false, hNotZeroW m r k base, [isZeroW])],
          [(false, hNotZeroW m r k base, [])],
          [(false, hTmpKickW m r k base, [s.2, hNotZeroW m r k base])],
          [(false, hKickW m r k base,
              [hTmpKickW m r k base, base + hOffVal r k + hLk k * hPk k * (2 * r)])] ] := rfl

lemma slotHashPreLayers_eq (m r : ℕ) (coeffs : List (List Bool)) (s : OracleSlot) (base : ℕ) :
    slotHashPreLayers m r coeffs s base =
      [hStageCopyU m s base] ++ hStageSq r coeffs.length base ++ [hStageInitVal r coeffs base] ++
        hStageEstrin r coeffs.length base ++ hStageNzKick m r coeffs.length s base := rfl

lemma length_hStageSq (r k base : ℕ) :
    (hStageSq r k base).length = hLk k * gfMulDepth r := by
  unfold hStageSq
  rw [List.length_flatMap]
  simp only [length_gfMulLayers, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_range]

lemma length_hStageEstrinLevel (r k base e : ℕ) :
    (hStageEstrinLevel r k base e).length = hEstrinLevelDepth r k := by
  unfold hStageEstrinLevel hStageEstrinFanU hStageEstrinMul hEstrinLevelDepth
  simp only [List.length_append, List.length_cons, List.length_nil, length_transposeBlocks]

lemma length_hStageEstrin (r k base : ℕ) :
    (hStageEstrin r k base).length = hLk k * hEstrinLevelDepth r k := by
  unfold hStageEstrin
  rw [List.length_flatMap]
  simp only [length_hStageEstrinLevel, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_range]

lemma length_hStageNzKick (m r k : ℕ) (s : OracleSlot) (base : ℕ) :
    (hStageNzKick m r k s base).length = 2 + max (hLm m) 1 + 4 := by
  have hand : (andTreeLayers (2 * (m + 1) + 2)
      (base + hOffNzIn r k) (base + hOffNzAnd m r k) (hLm m)).length = max (hLm m) 1 := by
    simp only [andTreeLayers_eq]
    split_ifs with h0
    · simp [h0]
    · simp only [List.length_map, List.length_range]
      exact (Nat.max_eq_left (by omega)).symm
  unfold hStageNzKick
  simp only [List.length_append, List.length_cons, List.length_nil, hand]

/-- Exact depth of `slotHashPreLayers`. -/
lemma length_slotHashPreLayers (m r : ℕ) (coeffs : List (List Bool)) (s : OracleSlot) (base : ℕ) :
    (slotHashPreLayers m r coeffs s base).length = slotHashPreDepth m r coeffs.length := by
  unfold slotHashPreLayers slotHashPreDepth
  simp only [List.length_append, List.length_cons, List.length_nil, length_hStageSq,
    length_hStageEstrin, length_hStageNzKick]
  omega

/-! ### Part 4: Wire-Range, Target-Range, and Classical Well-Formedness of `slotHashPreLayers` -/

private lemma wellFormedGateLayer_single_not {W t : ℕ} (ht : t < W) :
    WellFormedGateLayer W [((false, t, []) : GateCode)] := by
  rw [wellFormedGateLayer_iff]
  refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq]⟩
  rcases List.mem_singleton.mp hg with rfl
  refine ⟨by simp, by simp, fun w hw ↦ ?_⟩
  rcases List.mem_singleton.mp hw with rfl; exact ht

private lemma wellFormedGateLayer_single_cnot {W t c : ℕ} (ht : t < W) (hc : c < W)
    (hne : t ≠ c) : WellFormedGateLayer W [((false, t, [c]) : GateCode)] := by
  rw [wellFormedGateLayer_iff]
  refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq, hne]⟩
  rcases List.mem_singleton.mp hg with rfl
  refine ⟨by simp, by simp [hne], fun w hw ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> assumption

private lemma wellFormedGateLayer_single_toffoli {W t c₁ c₂ : ℕ}
    (ht : t < W) (hc₁ : c₁ < W) (hc₂ : c₂ < W)
    (h1 : t ≠ c₁) (h2 : t ≠ c₂) (h3 : c₁ ≠ c₂) :
    WellFormedGateLayer W [((false, t, [c₁, c₂]) : GateCode)] := by
  rw [wellFormedGateLayer_iff]
  refine ⟨fun g hg ↦ ?_, by simp [gateCodeWires_eq, h1, h2, h3]⟩
  rcases List.mem_singleton.mp hg with rfl
  refine ⟨by simp, by simp [h1, h2, h3], fun w hw ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> assumption

private lemma hOff_chain (m r k : ℕ) :
    hOffSqAnc r k = (hLk k + 1) * (2 * r) ∧
    hOffVal r k = hOffSqAnc r k + hLk k * gfMulAncSize r ∧
    hOffUFan r k = hOffVal r k + (hLk k + 1) * hPk k * (2 * r) ∧
    hOffUCopy r k = hOffUFan r k + hLk k * (2 * r) * hPk k ∧
    hOffEstAnc r k = hOffUCopy r k + hLk k * hPk k * (2 * r) ∧
    hOffNzIn r k = hOffEstAnc r k + hLk k * hPk k * gfMulAncSize r ∧
    hOffNzAnd m r k = hOffNzIn r k + hPm m ∧
    hAndSz m = max (hLm m) 1 * hPm m ∧
    hashSlotStride m r k = hOffNzAnd m r k + hAndSz m + 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma mul_le_hLk_succ_hPk (k r : ℕ) :
    k * (2 * r) ≤ (hLk k + 1) * hPk k * (2 * r) := by
  have h1 : k * (2 * r) ≤ hPk k * (2 * r) := Nat.mul_le_mul_right _ (le_hPk k)
  have h2 : hPk k * (2 * r) ≤ (hLk k + 1) * (hPk k * (2 * r)) := by
    simpa [one_mul] using Nat.mul_le_mul_right (hPk k * (2 * r)) (Nat.succ_pos (hLk k))
  simpa [mul_assoc] using le_trans h1 h2

/-- Every wire touched by `slotHashPreLayers` lies either in the slot `s` or in the private
ancilla block `[base, base + hashSlotStride m r coeffs.length)`. -/
lemma mem_gateCodeWires_slotHashPreLayers {m r : ℕ} {coeffs : List (List Bool)} {s : OracleSlot}
    {base : ℕ} (hr : 1 ≤ r) (hm : m + 1 ≤ 2 * r) (hs_len : s.1.length = m + 1)
    {l : List GateCode} (hl : l ∈ slotHashPreLayers m r coeffs s base)
    {g : GateCode} (hg : g ∈ l) {w : ℕ} (hw : w ∈ gateCodeWires g) :
    w ∈ s.2 :: s.1 ∨ (base ≤ w ∧ w < base + hashSlotStride m r coeffs.length) := by
  have hPm_eq' : hPm m = 2 ^ hLm m := hPm_eq m
  have hm_le_Pm : m + 1 ≤ hPm m := succ_le_hPm m
  have hPm1 : 1 ≤ hPm m := one_le_hPm m
  have hcapM : 2 ^ hLm m ≤ 2 * (m + 1) + 2 := two_pow_clog_le_two_mul_add_two (m + 1)
  have hDpos : 0 < 2 * r := by omega
  unfold slotHashPreLayers at hl
  simp only [List.mem_append, List.mem_singleton] at hl
  rcases hl with (((rfl | hsq) | rfl) | hest) | hnz
  · -- Stage 1: `hStageCopyU`
    generalize coeffs.length = k
    obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ := hOff_chain m r k
    unfold hStageCopyU at hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    have hb' := List.mem_range.mp hb
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · right
      have : 2 * r ≤ (hLk k + 1) * (2 * r) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    · left
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.mem_cons_of_mem _ (List.getElem_mem _)
  · -- Stage 2: `hStageSq`
    generalize coeffs.length = k at hsq ⊢
    obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ := hOff_chain m r k
    unfold hStageSq at hsq
    obtain ⟨e, he, hl'⟩ := List.mem_flatMap.mp hsq
    have he' : e < hLk k := List.mem_range.mp he
    have hmul1 : (e + 1) * (2 * r) ≤ (hLk k + 1) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
    have hmul2 : (e + 2) * (2 * r) ≤ (hLk k + 1) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
    have hmul3 : (e + 1) * gfMulAncSize r ≤ hLk k * gfMulAncSize r := Nat.mul_le_mul_right _ he'
    rw [Nat.add_mul, one_mul] at hmul1 hmul3
    have hmul2' : (e + 1) * (2 * r) + 2 * r = (e + 2) * (2 * r) := by ring
    right
    rcases mem_gateCodeWires_gfMulLayers hr hl' hg hw with h | h | h | h <;> omega
  · -- Stage 3: `hStageInitVal`
    obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ :=
      hOff_chain m r coeffs.length
    unfold hStageInitVal at hg
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
    have hidx' : idx < coeffs.length * (2 * r) := List.mem_range.mp (List.mem_filter.mp hidx).1
    simp only [gateCodeWires_eq, List.mem_singleton] at hw; subst hw
    right
    have hbound := mul_le_hLk_succ_hPk coeffs.length r
    omega
  · -- Stage 4: `hStageEstrin`
    generalize coeffs.length = k at hest ⊢
    obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ := hOff_chain m r k
    have hPk_eq' : hPk k = 2 ^ hLk k := hPk_eq k
    have hcapK : 2 ^ hLk k ≤ 2 * max k 1 + 2 := two_pow_clog_le_two_mul_add_two (max k 1)
    unfold hStageEstrin at hest
    obtain ⟨e, he, hl'⟩ := List.mem_flatMap.mp hest
    have he' : e < hLk k := List.mem_range.mp he
    have h2half : 2 * cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) ≤ hPk k :=
      two_mul_hHalf_le_hPk he'
    right
    unfold hStageEstrinLevel at hl'
    simp only [List.mem_append, List.mem_singleton] at hl'
    rcases hl' with ((hfan | rfl) | hmul) | rfl
    · -- 4a: `hStageEstrinFanU`
      unfold hStageEstrinFanU at hfan
      obtain ⟨B, hB, l', hl'', hgl'⟩ := mem_gateCodeWires_of_mem_transposeBlocks hfan hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
      have hb' : b < 2 * r := List.mem_range.mp hb
      rcases mem_gateCodeWires_fanOutTreeLayers hcapK hl'' hgl' hw with rfl | hrange
      · have hm1 : (e + 1) * (2 * r) ≤ (hLk k + 1) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hm1; omega
      · rw [← hPk_eq'] at hrange
        have hm1 : (e * (2 * r) + b + 1) * hPk k ≤ (hLk k * (2 * r)) * hPk k := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * (2 * r) ≤ hLk k * (2 * r) := Nat.mul_le_mul_right _ he'
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm1; omega
    · -- 4b: `hStageEstrinCopyU`
      unfold hStageEstrinCopyU at hg
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
      have hidx' := List.mem_range.mp hidx
      have hj : idx / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')
      have hb : idx % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      generalize idx / (2 * r) = j at hj hw; generalize idx % (2 * r) = b at hb hw
      simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have hm1 : (e * hPk k + j + 1) * (2 * r) ≤ (hLk k * hPk k) * (2 * r) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he'
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm1; omega
      · have hm1 : (e * (2 * r) + b + 1) * hPk k ≤ (hLk k * (2 * r)) * hPk k := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * (2 * r) ≤ hLk k * (2 * r) := Nat.mul_le_mul_right _ he'
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm1; omega
    · -- 4c: `hStageEstrinMul`
      unfold hStageEstrinMul at hmul
      obtain ⟨B, hB, l', hl'', hgl'⟩ := mem_gateCodeWires_of_mem_transposeBlocks hmul hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
      have hj' := List.mem_range.mp hj
      have hm_odd : (e * hPk k + (2 * j + 1) + 1) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      have hm_nxt : ((e + 1) * hPk k + j + 1) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
        have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
        omega
      have hm_cp : (e * hPk k + j + 1) * (2 * r) ≤ (hLk k * hPk k) * (2 * r) := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he'
        rw [Nat.add_mul, one_mul] at this; omega
      have hm_anc : (e * hPk k + j + 1) * gfMulAncSize r ≤ (hLk k * hPk k) * gfMulAncSize r := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he'
        rw [Nat.add_mul, one_mul] at this; omega
      rw [Nat.add_mul, one_mul] at hm_odd hm_nxt hm_cp hm_anc
      rcases mem_gateCodeWires_gfMulLayers hr hl'' hgl' hw with h | h | h | h <;> omega
    · -- 4d: `hStageEstrinAdd`
      unfold hStageEstrinAdd at hg
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
      have hidx' := List.mem_range.mp hidx
      have hj : idx / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')
      have hb : idx % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      generalize idx / (2 * r) = j at hj hw; generalize idx % (2 * r) = b at hb hw
      simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have hm1 : ((e + 1) * hPk k + j + 1) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
          omega
        rw [Nat.add_mul, one_mul] at hm1; omega
      · have hm1 : (e * hPk k + 2 * j + 1) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm1; omega
  · -- Stage 5: `hStageNzKick`
    generalize coeffs.length = k at hnz ⊢
    obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ := hOff_chain m r k
    have hPk1 : 1 ≤ hPk k := one_le_hPk k
    unfold hStageNzKick at hnz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnz
    rcases hnz with ((rfl | rfl) | hand) | (rfl | rfl | rfl | rfl)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
      have hb' := List.mem_range.mp hb
      simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · right; omega
      · left; rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.mem_cons_of_mem _ (List.getElem_mem _)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
      have hb' := List.mem_range.mp hb
      simp only [gateCodeWires_eq, List.mem_singleton] at hw; subst hw
      right; omega
    · right
      rcases mem_gateCodeWires_andTreeLayers hcapM hand hg hw with h | h <;>
        (rw [← hPm_eq'] at h; omega)
    · rcases List.mem_singleton.mp hg with rfl
      simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
      right
      have hbw := binTreeOutWire_bounds (base + hOffNzAnd m r k) (hPm m) (hLm m) hPm1
      rcases hw with rfl | rfl
      · dsimp only [hNotZeroW]; omega
      · omega
    · rcases List.mem_singleton.mp hg with rfl
      simp only [gateCodeWires_eq, List.mem_singleton] at hw; subst hw
      right; dsimp only [hNotZeroW]; omega
    · rcases List.mem_singleton.mp hg with rfl
      simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · right; dsimp only [hTmpKickW, hNotZeroW]; omega
      · left; exact List.mem_cons_self ..
      · right; dsimp only [hNotZeroW]; omega
    · rcases List.mem_singleton.mp hg with rfl
      simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
      right
      rcases hw with rfl | rfl | rfl
      · dsimp only [hKickW, hNotZeroW]; omega
      · dsimp only [hTmpKickW, hNotZeroW]; omega
      · have h1 : hLk k * hPk k * (2 * r) < (hLk k + 1) * hPk k * (2 * r) := by
          have hpos : 0 < hPk k * (2 * r) := Nat.mul_pos hPk1 hDpos
          calc hLk k * hPk k * (2 * r) = hLk k * (hPk k * (2 * r)) := by ring
            _ < (hLk k + 1) * (hPk k * (2 * r)) := by rw [Nat.add_mul, one_mul]; omega
            _ = (hLk k + 1) * hPk k * (2 * r) := by ring
        omega

/-- Every target wire modified by `slotHashPreLayers` lies strictly in
`[base, base + hashSlotStride m r coeffs.length)`. -/
lemma target_mem_slotHashPreLayers {m r : ℕ} {coeffs : List (List Bool)} {s : OracleSlot}
    {base : ℕ} (hr : 1 ≤ r) (hm : m + 1 ≤ 2 * r)
    {l : List GateCode} (hl : l ∈ slotHashPreLayers m r coeffs s base)
    {g : GateCode} (hg : g ∈ l) :
    base ≤ g.2.1 ∧ g.2.1 < base + hashSlotStride m r coeffs.length := by
  have hPm_eq' : hPm m = 2 ^ hLm m := hPm_eq m
  have hm_le_Pm : m + 1 ≤ hPm m := succ_le_hPm m
  have hcapM : 2 ^ hLm m ≤ 2 * (m + 1) + 2 := two_pow_clog_le_two_mul_add_two (m + 1)
  have hDpos : 0 < 2 * r := by omega
  unfold slotHashPreLayers at hl
  simp only [List.mem_append, List.mem_singleton] at hl
  rcases hl with (((rfl | hsq) | rfl) | hest) | hnz
  · generalize coeffs.length = k
    obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ := hOff_chain m r k
    unfold hStageCopyU at hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    have hb' := List.mem_range.mp hb
    have : 2 * r ≤ (hLk k + 1) * (2 * r) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only; omega
  · generalize coeffs.length = k at hsq ⊢
    obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ := hOff_chain m r k
    unfold hStageSq at hsq
    obtain ⟨e, he, hl'⟩ := List.mem_flatMap.mp hsq
    have he' : e < hLk k := List.mem_range.mp he
    have hmul2 : (e + 2) * (2 * r) ≤ (hLk k + 1) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
    have hmul2' : (e + 1) * (2 * r) + 2 * r = (e + 2) * (2 * r) := by ring
    have hmul3 : (e + 1) * gfMulAncSize r ≤ hLk k * gfMulAncSize r := Nat.mul_le_mul_right _ he'
    rw [Nat.add_mul, one_mul] at hmul3
    rcases target_mem_gfMulLayers hr hl' hg with h | h <;> omega
  · obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ :=
      hOff_chain m r coeffs.length
    unfold hStageInitVal at hg
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
    have hidx' : idx < coeffs.length * (2 * r) := List.mem_range.mp (List.mem_filter.mp hidx).1
    have hbound := mul_le_hLk_succ_hPk coeffs.length r
    dsimp only; omega
  · generalize coeffs.length = k at hest ⊢
    obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ := hOff_chain m r k
    have hPk_eq' : hPk k = 2 ^ hLk k := hPk_eq k
    have hcapK : 2 ^ hLk k ≤ 2 * max k 1 + 2 := two_pow_clog_le_two_mul_add_two (max k 1)
    unfold hStageEstrin at hest
    obtain ⟨e, he, hl'⟩ := List.mem_flatMap.mp hest
    have he' : e < hLk k := List.mem_range.mp he
    have h2half : 2 * cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) ≤ hPk k :=
      two_mul_hHalf_le_hPk he'
    unfold hStageEstrinLevel at hl'
    simp only [List.mem_append, List.mem_singleton] at hl'
    rcases hl' with ((hfan | rfl) | hmul) | rfl
    · unfold hStageEstrinFanU at hfan
      obtain ⟨B, hB, l', hl'', hgl'⟩ := mem_gateCodeWires_of_mem_transposeBlocks hfan hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
      have hb' : b < 2 * r := List.mem_range.mp hb
      have hm1 : (e * (2 * r) + b + 1) * hPk k ≤ (hLk k * (2 * r)) * hPk k := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * (2 * r) ≤ hLk k * (2 * r) := Nat.mul_le_mul_right _ he'
        rw [Nat.add_mul, one_mul] at this; omega
      rw [Nat.add_mul, one_mul] at hm1
      simp only [fanOutTreeLayers_eq, List.mem_cons, List.mem_map, List.mem_range] at hl''
      rcases hl'' with rfl | ⟨lv, hlv, rfl⟩
      · rcases List.mem_singleton.mp hgl' with rfl; have := one_le_hPk k; dsimp only; omega
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hgl'
        have hu' := List.mem_range.mp hu
        have hpr : cappedPow2 (2 * max k 1 + 2) lv = 2 ^ lv := by
          rw [cappedPow2_eq,
            min_eq_right (le_trans (Nat.pow_le_pow_right two_pos hlv.le) hcapK)]
        rw [hpr] at hu' ⊢
        have h2 : 2 * 2 ^ lv ≤ hPk k := by
          rw [hPk_eq']
          calc 2 * 2 ^ lv = 2 ^ (lv + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ hLk k := Nat.pow_le_pow_right two_pos hlv
        dsimp only; omega
    · unfold hStageEstrinCopyU at hg
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
      have hidx' := List.mem_range.mp hidx
      have hj : idx / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')
      have hb : idx % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      dsimp only
      generalize idx / (2 * r) = j at hj ⊢; generalize idx % (2 * r) = b at hb ⊢
      have hm1 : (e * hPk k + j + 1) * (2 * r) ≤ (hLk k * hPk k) * (2 * r) := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he'
        rw [Nat.add_mul, one_mul] at this; omega
      rw [Nat.add_mul, one_mul] at hm1; omega
    · unfold hStageEstrinMul at hmul
      obtain ⟨B, hB, l', hl'', hgl'⟩ := mem_gateCodeWires_of_mem_transposeBlocks hmul hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
      have hj' := List.mem_range.mp hj
      have hm_nxt : ((e + 1) * hPk k + j + 1) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
        have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
        omega
      have hm_anc : (e * hPk k + j + 1) * gfMulAncSize r ≤ (hLk k * hPk k) * gfMulAncSize r := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he'
        rw [Nat.add_mul, one_mul] at this; omega
      rw [Nat.add_mul, one_mul] at hm_nxt hm_anc
      rcases target_mem_gfMulLayers hr hl'' hgl' with h | h <;> omega
    · unfold hStageEstrinAdd at hg
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
      have hidx' := List.mem_range.mp hidx
      have hj : idx / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')
      have hb : idx % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      dsimp only
      generalize idx / (2 * r) = j at hj ⊢; generalize idx % (2 * r) = b at hb ⊢
      have hm1 : ((e + 1) * hPk k + j + 1) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
        have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
        omega
      rw [Nat.add_mul, one_mul] at hm1; omega
  · generalize coeffs.length = k at hnz ⊢
    obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ := hOff_chain m r k
    unfold hStageNzKick at hnz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnz
    rcases hnz with ((rfl | rfl) | hand) | (rfl | rfl | rfl | rfl)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
      have hb' := List.mem_range.mp hb; dsimp only; omega
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
      have hb' := List.mem_range.mp hb; dsimp only; omega
    · have hw := mem_gateCodeWires_andTreeLayers hcapM hand hg
        (w := g.2.1) (by rw [gateCodeWires_eq]; exact List.mem_cons_self ..)
      rcases hw with h | h <;> (rw [← hPm_eq'] at h; omega)
    · rcases List.mem_singleton.mp hg with rfl; dsimp only [hNotZeroW]; omega
    · rcases List.mem_singleton.mp hg with rfl; dsimp only [hNotZeroW]; omega
    · rcases List.mem_singleton.mp hg with rfl; dsimp only [hTmpKickW, hNotZeroW]; omega
    · rcases List.mem_singleton.mp hg with rfl; dsimp only [hKickW, hNotZeroW]; omega

private lemma isClassical_hStageEstrinLevel {W m r k base e : ℕ}
    (hr : 1 ≤ r) (he : e < hLk k) (hbase_lt : base + hashSlotStride m r k ≤ W) :
    (∀ l ∈ hStageEstrinLevel r k base e, WellFormedGateLayer W l) ∧
    (∀ l ∈ hStageEstrinLevel r k base e, ∀ g ∈ l, g.1 = false) := by
  obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ := hOff_chain m r k
  have hPk_eq' : hPk k = 2 ^ hLk k := hPk_eq k
  have hPk1 : 1 ≤ hPk k := one_le_hPk k
  have hcapK : 2 ^ hLk k ≤ 2 * max k 1 + 2 := two_pow_clog_le_two_mul_add_two (max k 1)
  have hDpos : 0 < 2 * r := by omega
  have h2half : 2 * cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) ≤ hPk k :=
    two_mul_hHalf_le_hPk he
  have hdiv_mod_D : ∀ {q₁ r₁ q₂ r₂ : ℕ}, r₁ < 2 * r → r₂ < 2 * r →
      q₁ * (2 * r) + r₁ = q₂ * (2 * r) + r₂ → q₁ = q₂ ∧ r₁ = r₂ :=
    fun {q₁ r₁ q₂ r₂} hr₁ hr₂ heq ↦ by
      have heq' : r₁ + q₁ * (2 * r) = r₂ + q₂ * (2 * r) := by omega
      have hrem : r₁ = r₂ := by
        have := congrArg (· % (2 * r)) heq'
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at this
      have hquo : q₁ = q₂ := by
        have := congrArg (· / (2 * r)) heq'
        rwa [Nat.add_mul_div_right _ _ hDpos, Nat.add_mul_div_right _ _ hDpos,
          Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, zero_add, zero_add] at this
      exact ⟨hquo, hrem⟩
  have hdiv_mod_Pk : ∀ {q₁ r₁ q₂ r₂ : ℕ}, r₁ < hPk k → r₂ < hPk k →
      q₁ * hPk k + r₁ = q₂ * hPk k + r₂ → q₁ = q₂ ∧ r₁ = r₂ :=
    fun {q₁ r₁ q₂ r₂} hr₁ hr₂ heq ↦ by
      have heq' : r₁ + q₁ * hPk k = r₂ + q₂ * hPk k := by omega
      have hrem : r₁ = r₂ := by
        have := congrArg (· % hPk k) heq'
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at this
      have hquo : q₁ = q₂ := by
        have := congrArg (· / hPk k) heq'
        rwa [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, zero_add, zero_add] at this
      exact ⟨hquo, hrem⟩
  have hfan_cl : (∀ l ∈ hStageEstrinFanU r k base e, WellFormedGateLayer W l) ∧
      (∀ l ∈ hStageEstrinFanU r k base e, ∀ g ∈ l, g.1 = false) := by
    have hblock : ∀ b < 2 * r,
        (∀ l ∈ fanOutTreeLayers (2 * max k 1 + 2) (base + e * (2 * r) + b)
          (base + hOffUFan r k + (e * (2 * r) + b) * hPk k) (hLk k), WellFormedGateLayer W l) ∧
        (∀ l ∈ fanOutTreeLayers (2 * max k 1 + 2) (base + e * (2 * r) + b)
          (base + hOffUFan r k + (e * (2 * r) + b) * hPk k) (hLk k), ∀ g ∈ l, g.1 = false) :=
      fun b hb ↦ by
        have hm1 : (e + 1) * (2 * r) ≤ (hLk k + 1) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
        have hm2 : (e * (2 * r) + b + 1) * hPk k ≤ (hLk k * (2 * r)) * hPk k := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * (2 * r) ≤ hLk k * (2 * r) := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm1 hm2
        exact isClassical_fanOutTreeLayers hcapK (by omega) (by rw [← hPk_eq']; omega)
          (Or.inl (by omega))
    unfold hStageEstrinFanU
    refine ⟨wellFormed_transposeBlocks ?_ ?_, fun l hl g hg ↦ ?_⟩
    · intro B hB l hl; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
      exact (hblock b (List.mem_range.mp hb)).1 l hl
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {b₁ b₂} hb₁ hb₂ hne ↦ ?_) List.nodup_range
      have hb₁' := List.mem_range.mp hb₁; have hb₂' := List.mem_range.mp hb₂
      intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      have h1 := mem_gateCodeWires_fanOutTreeLayers hcapK hl₁ hg₁ hw₁
      have h2 := mem_gateCodeWires_fanOutTreeLayers hcapK hl₂ hg₂ hw₂
      rw [← hPk_eq'] at h1 h2
      have hme : (e + 1) * (2 * r) ≤ (hLk k + 1) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hme
      rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
      · omega
      · omega
      · omega
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (e * (2 * r) + b₁ + 1) * hPk k ≤ (e * (2 * r) + b₂) * hPk k :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (e * (2 * r) + b₂ + 1) * hPk k ≤ (e * (2 * r) + b₁) * hPk k :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
    · refine classical_transposeBlocks (fun B hB l' hl' g' hg' ↦ ?_) l hl g hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
      exact (hblock b (List.mem_range.mp hb)).2 l' hl' g' hg'
  have hcopy_wf : WellFormedGateLayer W (hStageEstrinCopyU r k base e) := by
    unfold hStageEstrinCopyU
    refine wellFormedGateLayer_cnot_list List.nodup_range ?_ ?_ ?_ ?_ ?_
    · intro idx hidx
      have hidx' := List.mem_range.mp hidx
      have hj : idx / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')
      have hb : idx % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      generalize idx / (2 * r) = j at hj ⊢; generalize idx % (2 * r) = b at hb ⊢
      have hm1 : (e * hPk k + j + 1) * (2 * r) ≤ (hLk k * hPk k) * (2 * r) := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
        rw [Nat.add_mul, one_mul] at this; omega
      rw [Nat.add_mul, one_mul] at hm1; omega
    · intro idx hidx
      have hidx' := List.mem_range.mp hidx
      have hj : idx / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')
      have hb : idx % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      generalize idx / (2 * r) = j at hj ⊢; generalize idx % (2 * r) = b at hb ⊢
      have hm1 : (e * (2 * r) + b + 1) * hPk k ≤ (hLk k * (2 * r)) * hPk k := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * (2 * r) ≤ hLk k * (2 * r) := Nat.mul_le_mul_right _ he
        rw [Nat.add_mul, one_mul] at this; omega
      rw [Nat.add_mul, one_mul] at hm1; omega
    · intro idx₁ h₁ idx₂ h₂ heq
      have hb₁ : idx₁ % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      have hb₂ : idx₂ % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      have hrec : idx₁ / (2 * r) = idx₂ / (2 * r) → idx₁ % (2 * r) = idx₂ % (2 * r) →
          idx₁ = idx₂ := fun hq hr' ↦ by
        rw [← Nat.div_add_mod idx₁ (2 * r), ← Nat.div_add_mod idx₂ (2 * r), hq, hr']
      generalize idx₁ / (2 * r) = j₁ at heq hrec; generalize idx₁ % (2 * r) = b₁ at hb₁ heq hrec
      generalize idx₂ / (2 * r) = j₂ at heq hrec; generalize idx₂ % (2 * r) = b₂ at hb₂ heq hrec
      obtain ⟨hq, hr'⟩ := hdiv_mod_D hb₁ hb₂ (by omega :
        (e * hPk k + j₁) * (2 * r) + b₁ = (e * hPk k + j₂) * (2 * r) + b₂)
      exact hrec (by omega) hr'
    · intro idx₁ h₁ idx₂ h₂ heq
      have hj₁ : idx₁ / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact List.mem_range.mp h₁)
      have hj₂ : idx₂ / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact List.mem_range.mp h₂)
      have hrec : idx₁ / (2 * r) = idx₂ / (2 * r) → idx₁ % (2 * r) = idx₂ % (2 * r) →
          idx₁ = idx₂ := fun hq hr' ↦ by
        rw [← Nat.div_add_mod idx₁ (2 * r), ← Nat.div_add_mod idx₂ (2 * r), hq, hr']
      generalize idx₁ / (2 * r) = j₁ at hj₁ heq hrec; generalize idx₁ % (2 * r) = b₁ at heq hrec
      generalize idx₂ / (2 * r) = j₂ at hj₂ heq hrec; generalize idx₂ % (2 * r) = b₂ at heq hrec
      obtain ⟨hq, hr'⟩ := hdiv_mod_Pk (by omega) (by omega) (by omega :
        (e * (2 * r) + b₁) * hPk k + j₁ = (e * (2 * r) + b₂) * hPk k + j₂)
      exact hrec hr' (by omega)
    · intro idx₁ _ idx₂ h₂
      have hj₂ : idx₂ / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact List.mem_range.mp h₂)
      have hb₂ : idx₂ % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      generalize idx₂ / (2 * r) = j₂ at hj₂ ⊢; generalize idx₂ % (2 * r) = b₂ at hb₂ ⊢
      have hm1 : (e * (2 * r) + b₂ + 1) * hPk k ≤ (hLk k * (2 * r)) * hPk k := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * (2 * r) ≤ hLk k * (2 * r) := Nat.mul_le_mul_right _ he
        rw [Nat.add_mul, one_mul] at this; omega
      rw [Nat.add_mul, one_mul] at hm1; omega
  have hmul_cl : (∀ l ∈ hStageEstrinMul r k base e, WellFormedGateLayer W l) ∧
      (∀ l ∈ hStageEstrinMul r k base e, ∀ g ∈ l, g.1 = false) := by
    have hblock : ∀ j < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e),
        (∀ l ∈ gfMulLayers r (base + hOffVal r k + (e * hPk k + (2 * j + 1)) * (2 * r))
          (base + hOffUCopy r k + (e * hPk k + j) * (2 * r))
          (base + hOffVal r k + ((e + 1) * hPk k + j) * (2 * r))
          (base + hOffEstAnc r k + (e * hPk k + j) * gfMulAncSize r), WellFormedGateLayer W l) ∧
        (∀ l ∈ gfMulLayers r (base + hOffVal r k + (e * hPk k + (2 * j + 1)) * (2 * r))
          (base + hOffUCopy r k + (e * hPk k + j) * (2 * r))
          (base + hOffVal r k + ((e + 1) * hPk k + j) * (2 * r))
          (base + hOffEstAnc r k + (e * hPk k + j) * gfMulAncSize r), ∀ g ∈ l, g.1 = false) :=
      fun j hj ↦ by
        have hm_odd : (e * hPk k + (2 * j + 1) + 1) * (2 * r) ≤
            ((hLk k + 1) * hPk k) * (2 * r) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        have hm_nxt : ((e + 1) * hPk k + j + 1) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
          have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
          omega
        have hm_cp : (e * hPk k + j + 1) * (2 * r) ≤ (hLk k * hPk k) * (2 * r) := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        have hm_anc : (e * hPk k + j + 1) * gfMulAncSize r ≤ (hLk k * hPk k) * gfMulAncSize r := by
          refine Nat.mul_le_mul_right _ ?_
          have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.add_mul, one_mul] at hm_odd hm_nxt hm_cp hm_anc
        exact isClassical_gfMulLayers hr (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    unfold hStageEstrinMul
    refine ⟨wellFormed_transposeBlocks ?_ ?_, fun l hl g hg ↦ ?_⟩
    · intro B hB l hl; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
      exact (hblock j (List.mem_range.mp hj)).1 l hl
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hne ↦ ?_) List.nodup_range
      have hj₁' := List.mem_range.mp hj₁; have hj₂' := List.mem_range.mp hj₂
      intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      have h1 := mem_gateCodeWires_gfMulLayers hr hl₁ hg₁ hw₁
      have h2 := mem_gateCodeWires_gfMulLayers hr hl₂ hg₂ hw₂
      have hodd_le : ∀ j < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e),
          (e * hPk k + (2 * j + 1) + 1) * (2 * r) ≤ ((e + 1) * hPk k) * (2 * r) := by
        intro j hj; refine Nat.mul_le_mul_right _ ?_; rw [Nat.add_mul, one_mul]; omega
      have hnxt_le : ∀ j < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e),
          ((e + 1) * hPk k + j + 1) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) := by
        intro j hj; refine Nat.mul_le_mul_right _ ?_
        have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
        have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
        omega
      have hcp_le : ∀ j < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e),
          (e * hPk k + j + 1) * (2 * r) ≤ (hLk k * hPk k) * (2 * r) := by
        intro j hj; refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * hPk k ≤ hLk k * hPk k := Nat.mul_le_mul_right _ he
        rw [Nat.add_mul, one_mul] at this; omega
      have h1o := hodd_le j₁ hj₁'; have h2o := hodd_le j₂ hj₂'
      have h1n := hnxt_le j₁ hj₁'; have h2n := hnxt_le j₂ hj₂'
      have h1c := hcp_le j₁ hj₁'; have h2c := hcp_le j₂ hj₂'
      rw [Nat.add_mul, one_mul] at h1o h2o h1n h2n h1c h2c
      have he_le : ((e + 1) * hPk k) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have hdisj_blk : ∀ (off a b s : ℕ), a ≠ b →
          ¬ (off + a * s ≤ w ∧ w < off + a * s + s ∧
             off + b * s ≤ w ∧ w < off + b * s + s) := by
        intro off a b s hab ⟨h1a, h2a, h1b, h2b⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have : (a + 1) * s ≤ b * s := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (b + 1) * s ≤ a * s := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this; omega
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
      · exact hdisj_blk (base + hOffVal r k) (e * hPk k + (2 * j₁ + 1))
          (e * hPk k + (2 * j₂ + 1)) (2 * r) (by omega) ⟨h1.1, h1.2, h2.1, h2.2⟩
      · omega
      · have : ((e + 1) * hPk k) * (2 * r) ≤ ((e + 1) * hPk k + j₂) * (2 * r) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · omega
      · omega
      · exact hdisj_blk (base + hOffUCopy r k) (e * hPk k + j₁) (e * hPk k + j₂) (2 * r)
          (by omega) ⟨h1.1, h1.2, h2.1, h2.2⟩
      · omega
      · omega
      · have : ((e + 1) * hPk k) * (2 * r) ≤ ((e + 1) * hPk k + j₁) * (2 * r) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · omega
      · exact hdisj_blk (base + hOffVal r k) ((e + 1) * hPk k + j₁) ((e + 1) * hPk k + j₂) (2 * r)
          (by omega) ⟨h1.1, h1.2, h2.1, h2.2⟩
      · omega
      · omega
      · omega
      · omega
      · exact hdisj_blk (base + hOffEstAnc r k) (e * hPk k + j₁) (e * hPk k + j₂)
          (gfMulAncSize r) (by omega) ⟨h1.1, h1.2, h2.1, h2.2⟩
    · refine classical_transposeBlocks (fun B hB l' hl' g' hg' ↦ ?_) l hl g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
      exact (hblock j (List.mem_range.mp hj)).2 l' hl' g' hg'
  have hadd_wf : WellFormedGateLayer W (hStageEstrinAdd r k base e) := by
    unfold hStageEstrinAdd
    refine wellFormedGateLayer_cnot_list List.nodup_range ?_ ?_ ?_ ?_ ?_
    · intro idx hidx
      have hj : idx / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact List.mem_range.mp hidx)
      have hb : idx % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      generalize idx / (2 * r) = j at hj ⊢; generalize idx % (2 * r) = b at hb ⊢
      have hm1 : ((e + 1) * hPk k + j + 1) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 2) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
        have h2' : (e + 1) * hPk k + hPk k = (e + 2) * hPk k := by ring
        omega
      rw [Nat.add_mul, one_mul] at hm1; omega
    · intro idx hidx
      have hj : idx / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact List.mem_range.mp hidx)
      have hb : idx % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      generalize idx / (2 * r) = j at hj ⊢; generalize idx % (2 * r) = b at hb ⊢
      have hm1 : (e * hPk k + 2 * j + 1) * (2 * r) ≤ ((hLk k + 1) * hPk k) * (2 * r) := by
        refine Nat.mul_le_mul_right _ ?_
        have : (e + 1) * hPk k ≤ (hLk k + 1) * hPk k := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      rw [Nat.add_mul, one_mul] at hm1; omega
    · intro idx₁ _ idx₂ _ heq
      have hb₁ : idx₁ % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      have hb₂ : idx₂ % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      have hrec : idx₁ / (2 * r) = idx₂ / (2 * r) → idx₁ % (2 * r) = idx₂ % (2 * r) →
          idx₁ = idx₂ := fun hq hr' ↦ by
        rw [← Nat.div_add_mod idx₁ (2 * r), ← Nat.div_add_mod idx₂ (2 * r), hq, hr']
      generalize idx₁ / (2 * r) = j₁ at heq hrec; generalize idx₁ % (2 * r) = b₁ at hb₁ heq hrec
      generalize idx₂ / (2 * r) = j₂ at heq hrec; generalize idx₂ % (2 * r) = b₂ at hb₂ heq hrec
      obtain ⟨hq, hr'⟩ := hdiv_mod_D hb₁ hb₂ (by omega :
        ((e + 1) * hPk k + j₁) * (2 * r) + b₁ = ((e + 1) * hPk k + j₂) * (2 * r) + b₂)
      exact hrec (by omega) hr'
    · intro idx₁ _ idx₂ _ heq
      have hb₁ : idx₁ % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      have hb₂ : idx₂ % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      have hrec : idx₁ / (2 * r) = idx₂ / (2 * r) → idx₁ % (2 * r) = idx₂ % (2 * r) →
          idx₁ = idx₂ := fun hq hr' ↦ by
        rw [← Nat.div_add_mod idx₁ (2 * r), ← Nat.div_add_mod idx₂ (2 * r), hq, hr']
      generalize idx₁ / (2 * r) = j₁ at heq hrec; generalize idx₁ % (2 * r) = b₁ at hb₁ heq hrec
      generalize idx₂ / (2 * r) = j₂ at heq hrec; generalize idx₂ % (2 * r) = b₂ at hb₂ heq hrec
      obtain ⟨hq, hr'⟩ := hdiv_mod_D hb₁ hb₂ (by omega :
        (e * hPk k + 2 * j₁) * (2 * r) + b₁ = (e * hPk k + 2 * j₂) * (2 * r) + b₂)
      exact hrec (by omega) hr'
    · intro idx₁ _ idx₂ h₂
      have hj₂ : idx₂ / (2 * r) < cappedPow2 (2 * max k 1 + 2) (hLk k - 1 - e) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact List.mem_range.mp h₂)
      have hb₂ : idx₂ % (2 * r) < 2 * r := Nat.mod_lt _ hDpos
      generalize idx₁ / (2 * r) = j₁; generalize idx₁ % (2 * r) = b₁
      generalize idx₂ / (2 * r) = j₂ at hj₂ ⊢; generalize idx₂ % (2 * r) = b₂ at hb₂ ⊢
      have hm1 : (e * hPk k + 2 * j₂ + 1) * (2 * r) ≤ ((e + 1) * hPk k) * (2 * r) := by
        refine Nat.mul_le_mul_right _ ?_; rw [Nat.add_mul, one_mul]; omega
      have hm2 : ((e + 1) * hPk k) * (2 * r) ≤ ((e + 1) * hPk k + j₁) * (2 * r) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm1; omega
  constructor
  · intro l hl
    unfold hStageEstrinLevel at hl
    simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with ((h | rfl) | h) | rfl
    · exact hfan_cl.1 l h
    · exact hcopy_wf
    · exact hmul_cl.1 l h
    · exact hadd_wf
  · intro l hl g hg
    unfold hStageEstrinLevel at hl
    simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with ((h | rfl) | h) | rfl
    · exact hfan_cl.2 l h g hg
    · unfold hStageEstrinCopyU at hg; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · exact hmul_cl.2 l h g hg
    · unfold hStageEstrinAdd at hg; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl

/-- Every layer of `slotHashPreLayers` is a well-formed classical gate layer on `W` qubits. -/
lemma isClassical_slotHashPreLayers {W m r : ℕ} {coeffs : List (List Bool)} {s : OracleSlot}
    {base : ℕ} (hr : 1 ≤ r) (hm : m + 1 ≤ 2 * r)
    (hs_len : s.1.length = m + 1) (hs_nd : (s.2 :: s.1).Nodup)
    (hs_lt : ∀ q ∈ s.2 :: s.1, q < base)
    (hbase_lt : base + hashSlotStride m r coeffs.length ≤ W) :
    (∀ layer ∈ slotHashPreLayers m r coeffs s base, WellFormedGateLayer W layer) ∧
    (∀ layer ∈ slotHashPreLayers m r coeffs s base, ∀ g ∈ layer, g.1 = false) := by
  have hPm_eq' : hPm m = 2 ^ hLm m := hPm_eq m
  have hm_le_Pm : m + 1 ≤ hPm m := succ_le_hPm m
  have hPm1 : 1 ≤ hPm m := one_le_hPm m
  have hcapM : 2 ^ hLm m ≤ 2 * (m + 1) + 2 := two_pow_clog_le_two_mul_add_two (m + 1)
  have hDpos : 0 < 2 * r := by omega
  have hs1_nd : s.1.Nodup := (List.nodup_cons.mp hs_nd).2
  have hs1_lt : ∀ b < m + 1, s.1.getD b 0 < base := fun b hb ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hs_lt _ (List.mem_cons_of_mem _ (List.getElem_mem _))
  have hs1_inj : ∀ b₁ < m + 1, ∀ b₂ < m + 1, s.1.getD b₁ 0 = s.1.getD b₂ 0 → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ heq
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq
    exact (List.Nodup.getElem_inj_iff hs1_nd).mp heq
  have hs2_lt : s.2 < base := hs_lt s.2 (List.mem_cons_self ..)
  obtain ⟨h_sq, h_val, h_fan, h_cp, h_est, h_nzi, h_nza, h_asz, h_str⟩ :=
    hOff_chain m r coeffs.length
  have h1_wf : WellFormedGateLayer W (hStageCopyU m s base) := by
    unfold hStageCopyU
    refine wellFormedGateLayer_cnot_list List.nodup_range ?_ ?_ ?_ ?_ ?_
    · intro b hb; have hb' := List.mem_range.mp hb
      have : 2 * r ≤ (hLk coeffs.length + 1) * (2 * r) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have : m + 1 ≤ 2 * r := hm
      omega
    · intro b hb; have := hs1_lt b (List.mem_range.mp hb); omega
    · intro _ _ _ _ h; omega
    · intro b₁ hb₁ b₂ hb₂ h; exact hs1_inj b₁ (List.mem_range.mp hb₁) b₂ (List.mem_range.mp hb₂) h
    · intro b₁ _ b₂ hb₂; have := hs1_lt b₂ (List.mem_range.mp hb₂); omega
  have h2_cl : ∀ e < hLk coeffs.length,
      (∀ l ∈ gfMulLayers r (base + e * (2 * r)) (base + e * (2 * r)) (base + (e + 1) * (2 * r))
        (base + hOffSqAnc r coeffs.length + e * gfMulAncSize r), WellFormedGateLayer W l) ∧
      (∀ l ∈ gfMulLayers r (base + e * (2 * r)) (base + e * (2 * r)) (base + (e + 1) * (2 * r))
        (base + hOffSqAnc r coeffs.length + e * gfMulAncSize r), ∀ g ∈ l, g.1 = false) :=
    fun e he ↦ by
      have hm1 : (e + 1) * (2 * r) ≤ (hLk coeffs.length + 1) * (2 * r) :=
        Nat.mul_le_mul_right _ (by omega)
      have hm2 : (e + 2) * (2 * r) ≤ (hLk coeffs.length + 1) * (2 * r) :=
        Nat.mul_le_mul_right _ (by omega)
      have hm2' : (e + 1) * (2 * r) + 2 * r = (e + 2) * (2 * r) := by ring
      have hm3 : (e + 1) * gfMulAncSize r ≤ hLk coeffs.length * gfMulAncSize r :=
        Nat.mul_le_mul_right _ he
      rw [Nat.add_mul, one_mul] at hm1 hm3
      exact isClassical_gfMulLayers hr (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have h3_wf : WellFormedGateLayer W (hStageInitVal r coeffs base) := by
    unfold hStageInitVal
    refine wellFormedGateLayer_not_list (List.nodup_range.filter _) ?_ ?_
    · intro idx hidx
      have hidx' : idx < coeffs.length * (2 * r) := List.mem_range.mp (List.mem_filter.mp hidx).1
      have hbound := mul_le_hLk_succ_hPk coeffs.length r
      omega
    · intro _ _ _ _ h; omega
  have h5_cl : (∀ l ∈ hStageNzKick m r coeffs.length s base, WellFormedGateLayer W l) ∧
      (∀ l ∈ hStageNzKick m r coeffs.length s base, ∀ g ∈ l, g.1 = false) := by
    have hPk1 : 1 ≤ hPk coeffs.length := one_le_hPk coeffs.length
    have hand_cl := isClassical_andTreeLayers (m := W) hcapM
      (inBase := base + hOffNzIn r coeffs.length) (ancBase := base + hOffNzAnd m r coeffs.length)
      (by rw [← hPm_eq']; omega) (by rw [← hPm_eq']; omega) (Or.inl (by rw [← hPm_eq']; omega))
    have hbw := binTreeOutWire_bounds (base + hOffNzAnd m r coeffs.length) (hPm m) (hLm m) hPm1
    have hval0_lt : base + hOffVal r coeffs.length +
        hLk coeffs.length * hPk coeffs.length * (2 * r) <
        hNotZeroW m r coeffs.length base := by
      have h1 : hLk coeffs.length * hPk coeffs.length * (2 * r) <
          (hLk coeffs.length + 1) * hPk coeffs.length * (2 * r) := by
        have hpos : 0 < hPk coeffs.length * (2 * r) := Nat.mul_pos hPk1 hDpos
        calc hLk coeffs.length * hPk coeffs.length * (2 * r)
            = hLk coeffs.length * (hPk coeffs.length * (2 * r)) := by ring
          _ < (hLk coeffs.length + 1) * (hPk coeffs.length * (2 * r)) := by
              rw [Nat.add_mul, one_mul]; omega
          _ = (hLk coeffs.length + 1) * hPk coeffs.length * (2 * r) := by ring
      dsimp only [hNotZeroW]; omega
    constructor
    · intro l hl
      unfold hStageNzKick at hl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with ((rfl | rfl) | hand) | (rfl | rfl | rfl | rfl)
      · refine wellFormedGateLayer_cnot_list List.nodup_range ?_ ?_ ?_ ?_ ?_
        · intro b hb; have hb' := List.mem_range.mp hb; omega
        · intro b hb; have := hs1_lt b (List.mem_range.mp hb); omega
        · intro _ _ _ _ h; omega
        · intro b₁ hb₁ b₂ hb₂ h
          exact hs1_inj b₁ (List.mem_range.mp hb₁) b₂ (List.mem_range.mp hb₂) h
        · intro b₁ _ b₂ hb₂; have := hs1_lt b₂ (List.mem_range.mp hb₂); omega
      · refine wellFormedGateLayer_not_list List.nodup_range ?_ ?_
        · intro b hb; have hb' := List.mem_range.mp hb; omega
        · intro _ _ _ _ h; omega
      · exact hand_cl.1 l hand
      · exact wellFormedGateLayer_single_cnot (by dsimp only [hNotZeroW]; omega)
          (by omega) (by dsimp only [hNotZeroW]; omega)
      · exact wellFormedGateLayer_single_not (by dsimp only [hNotZeroW]; omega)
      · exact wellFormedGateLayer_single_toffoli
          (by dsimp only [hTmpKickW, hNotZeroW]; omega) (by omega)
          (by dsimp only [hNotZeroW]; omega) (by dsimp only [hTmpKickW, hNotZeroW]; omega)
          (by dsimp only [hTmpKickW]; omega) (by dsimp only [hNotZeroW]; omega)
      · exact wellFormedGateLayer_single_toffoli
          (by dsimp only [hKickW, hNotZeroW]; omega)
          (by dsimp only [hTmpKickW, hNotZeroW]; omega)
          (by dsimp only [hNotZeroW] at hval0_lt ⊢; omega)
          (by dsimp only [hKickW, hTmpKickW]; omega)
          (by dsimp only [hKickW]; omega) (by dsimp only [hTmpKickW]; omega)
    · intro l hl g hg
      unfold hStageNzKick at hl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with ((rfl | rfl) | hand) | (rfl | rfl | rfl | rfl)
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
      · exact hand_cl.2 l hand g hg
      · rcases List.mem_singleton.mp hg with rfl; rfl
      · rcases List.mem_singleton.mp hg with rfl; rfl
      · rcases List.mem_singleton.mp hg with rfl; rfl
      · rcases List.mem_singleton.mp hg with rfl; rfl
  constructor
  · intro l hl
    unfold slotHashPreLayers at hl
    simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with (((rfl | hsq) | rfl) | hest) | hnz
    · exact h1_wf
    · unfold hStageSq at hsq; obtain ⟨e, he, hl'⟩ := List.mem_flatMap.mp hsq
      exact (h2_cl e (List.mem_range.mp he)).1 l hl'
    · exact h3_wf
    · unfold hStageEstrin at hest; obtain ⟨e, he, hl'⟩ := List.mem_flatMap.mp hest
      exact (isClassical_hStageEstrinLevel hr (List.mem_range.mp he) hbase_lt).1 l hl'
    · exact h5_cl.1 l hnz
  · intro l hl g hg
    unfold slotHashPreLayers at hl
    simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with (((rfl | hsq) | rfl) | hest) | hnz
    · unfold hStageCopyU at hg; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · unfold hStageSq at hsq; obtain ⟨e, he, hl'⟩ := List.mem_flatMap.mp hsq
      exact (h2_cl e (List.mem_range.mp he)).2 l hl' g hg
    · unfold hStageInitVal at hg; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · unfold hStageEstrin at hest; obtain ⟨e, he, hl'⟩ := List.mem_flatMap.mp hest
      exact (isClassical_hStageEstrinLevel hr (List.mem_range.mp he) hbase_lt).2 l hl' g hg
    · exact h5_cl.2 l hnz g hg

/-! ### Part 5: Pure-Circuit Oracle Substitution Compiler `substHashCircuit` -/

/-- Compile one `OracleLayer` into pure elementary gate layers implementing the trinomial
polynomial hash specified by `coeffs` over `GF(2^{2r})`. -/
@[expose] def substHashLayer (W m r : ℕ) (coeffs : List (List Bool)) :
    OracleLayer → List (List GateCode)
  | .gates gs => [gs]
  | .query slots =>
      let stride := hashSlotStride m r coeffs.length
      let preD := slotHashPreDepth m r coeffs.length
      let preGs := transposeBlocks preD
        ((List.range slots.length).map fun j ↦
          slotHashPreLayers m r coeffs (slots.getD j ([], 0)) (W + j * stride))
      let kicks := (List.range slots.length).map fun j ↦
        hKickW m r coeffs.length (W + j * stride)
      preGs ++ parallelZLayers kicks ++ preGs.reverse.map List.reverse

/-- Compile a `LayeredOracleCircuit` `C` into a pure `LayeredCircuit` with every coherent
phase-oracle query replaced by the degree-`< coeffs.length` trinomial polynomial hash over
`GF(2^{2r})`. -/
@[expose] def substHashCircuit (C : LayeredOracleCircuit) (r : ℕ) (coeffs : List (List Bool)) :
    LayeredCircuit where
  width := C.width + C.maxParallelSlots * hashSlotStride C.queryWidth r coeffs.length
  layers := C.layers.flatMap (substHashLayer C.width C.queryWidth r coeffs)

lemma substHashLayer_gates (W m r : ℕ) (coeffs : List (List Bool)) (gs : List GateCode) :
    substHashLayer W m r coeffs (.gates gs) = [gs] := rfl

lemma substHashLayer_query (W m r : ℕ) (coeffs : List (List Bool)) (slots : List OracleSlot) :
    substHashLayer W m r coeffs (.query slots) =
      let stride := hashSlotStride m r coeffs.length
      let preD := slotHashPreDepth m r coeffs.length
      let preGs := transposeBlocks preD
        ((List.range slots.length).map fun j ↦
          slotHashPreLayers m r coeffs (slots.getD j ([], 0)) (W + j * stride))
      let kicks := (List.range slots.length).map fun j ↦
        hKickW m r coeffs.length (W + j * stride)
      preGs ++ parallelZLayers kicks ++ preGs.reverse.map List.reverse := rfl

lemma substHashCircuit_eq (C : LayeredOracleCircuit) (r : ℕ) (coeffs : List (List Bool)) :
    substHashCircuit C r coeffs =
      { width := C.width + C.maxParallelSlots * hashSlotStride C.queryWidth r coeffs.length
        layers := C.layers.flatMap (substHashLayer C.width C.queryWidth r coeffs) } := rfl

lemma width_substHashCircuit (C : LayeredOracleCircuit) (r : ℕ) (coeffs : List (List Bool)) :
    (substHashCircuit C r coeffs).width =
      C.width + C.maxParallelSlots * hashSlotStride C.queryWidth r coeffs.length := by
  unfold substHashCircuit; rfl

lemma layers_substHashCircuit (C : LayeredOracleCircuit) (r : ℕ) (coeffs : List (List Bool)) :
    (substHashCircuit C r coeffs).layers =
      C.layers.flatMap (substHashLayer C.width C.queryWidth r coeffs) := by
  unfold substHashCircuit; rfl

lemma length_substHashLayer_le (W m r : ℕ) (coeffs : List (List Bool)) (L : OracleLayer) :
    (substHashLayer W m r coeffs L).length ≤ 2 * slotHashPreDepth m r coeffs.length + 3 := by
  cases L with
  | gates gs => simp [substHashLayer]
  | query slots =>
    simp only [substHashLayer, List.length_append, length_transposeBlocks,
      length_parallelZLayers, List.length_map, List.length_reverse]
    omega

/-- Depth bound of `substHashCircuit`: each layer expands by at most
`2 * slotHashPreDepth + 3 = O((log k)^2 + log k * log r + log m)`. -/
theorem depth_substHashCircuit_le (C : LayeredOracleCircuit) (r : ℕ) (coeffs : List (List Bool)) :
    (substHashCircuit C r coeffs).depth ≤
      C.depth * (2 * slotHashPreDepth C.queryWidth r coeffs.length + 3) := by
  rw [LayeredCircuit.depth_eq, LayeredOracleCircuit.depth_eq, layers_substHashCircuit]
  rw [List.length_flatMap]
  calc (C.layers.map fun L ↦ (substHashLayer C.width C.queryWidth r coeffs L).length).sum
      ≤ (C.layers.map fun _ ↦ 2 * slotHashPreDepth C.queryWidth r coeffs.length + 3).sum :=
        List.sum_le_sum fun L _ ↦ length_substHashLayer_le ..
    _ = C.layers.length * (2 * slotHashPreDepth C.queryWidth r coeffs.length + 3) := by
        simp [List.map_const', List.sum_replicate, smul_eq_mul]

/-- Well-formedness of `substHashCircuit C r coeffs` as a pure `LayeredCircuit` on `n`-bit
inputs whenever `C.WellFormed n`, `1 ≤ r`, and `C.queryWidth + 1 ≤ 2 * r`. -/
theorem wellFormed_substHashCircuit {n r : ℕ} {C : LayeredOracleCircuit} (hC : C.WellFormed n)
    (hr : 1 ≤ r) (hm : C.queryWidth + 1 ≤ 2 * r) (coeffs : List (List Bool)) :
    (substHashCircuit C r coeffs).WellFormed n := by
  rw [LayeredOracleCircuit.wellFormed_iff] at hC
  rcases hC with ⟨hn_le, hW_pos, hLayers⟩
  have hstride_pos : 0 < hashSlotStride C.queryWidth r coeffs.length := by
    unfold hashSlotStride; omega
  rw [LayeredCircuit.wellFormed_iff, width_substHashCircuit, layers_substHashCircuit]
  refine ⟨by omega, by omega, ?_⟩
  intro layer hlayer
  obtain ⟨L, hL, hlayer'⟩ := List.mem_flatMap.mp hlayer
  have hLwf := hLayers L hL
  cases L with
  | gates gs =>
    rw [substHashLayer, List.mem_singleton] at hlayer'
    subst hlayer'
    rw [OracleLayer.wellFormed_gates_iff] at hLwf
    exact wellFormedGateLayer_mono (by omega) hLwf
  | query slots =>
    rw [OracleLayer.wellFormed_query_iff] at hLwf
    rcases hLwf with ⟨hlen, hnd, hlt⟩
    have hslots_le : slots.length ≤ C.maxParallelSlots :=
      mem_query_length_le_maxParallelSlots hL
    have hpre_wf : ∀ l ∈ transposeBlocks (slotHashPreDepth C.queryWidth r coeffs.length)
        ((List.range slots.length).map fun j ↦
          slotHashPreLayers C.queryWidth r coeffs (slots.getD j ([], 0))
            (C.width + j * hashSlotStride C.queryWidth r coeffs.length)),
        WellFormedGateLayer
          (C.width + C.maxParallelSlots * hashSlotStride C.queryWidth r coeffs.length) l := by
      refine wellFormed_transposeBlocks ?_ ?_
      · intro B hB l hl
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
        have hj' := List.mem_range.mp hj
        have hmem_s : slots.getD j ([], 0) ∈ slots := by
          rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
        have hs_nd : ((slots.getD j ([], 0)).2 :: (slots.getD j ([], 0)).1).Nodup :=
          (List.nodup_flatMap.mp hnd).1 (slots.getD j ([], 0)) hmem_s
        have hmul : (j + 1) * hashSlotStride C.queryWidth r coeffs.length ≤
            C.maxParallelSlots * hashSlotStride C.queryWidth r coeffs.length :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hmul
        exact (isClassical_slotHashPreLayers hr hm (hlen _ hmem_s) hs_nd
          (fun q hq ↦ lt_of_lt_of_le (hlt _ hmem_s q hq) (Nat.le_add_right _ _))
          (by omega)).1 l hl
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hne ↦ ?_) List.nodup_range
        have hj₁' := List.mem_range.mp hj₁; have hj₂' := List.mem_range.mp hj₂
        have hmem₁ : slots.getD j₁ ([], 0) ∈ slots := by
          rw [List.getD_eq_getElem _ _ hj₁']; exact List.getElem_mem hj₁'
        have hmem₂ : slots.getD j₂ ([], 0) ∈ slots := by
          rw [List.getD_eq_getElem _ _ hj₂']; exact List.getElem_mem hj₂'
        have hdisj_s : ∀ w ∈ (slots.getD j₁ ([], 0)).2 :: (slots.getD j₁ ([], 0)).1,
            w ∉ (slots.getD j₂ ([], 0)).2 :: (slots.getD j₂ ([], 0)).1 := by
          have hpw := (List.nodup_flatMap.mp hnd).2
          rw [List.pairwise_iff_getElem] at hpw
          rw [List.getD_eq_getElem _ _ hj₁', List.getD_eq_getElem _ _ hj₂']
          rcases lt_or_gt_of_ne hne with hlt' | hgt'
          · exact fun w hw₁ hw₂ ↦ hpw j₁ j₂ hj₁' hj₂' hlt' hw₁ hw₂
          · exact fun w hw₁ hw₂ ↦ hpw j₂ j₁ hj₂' hj₁' hgt' hw₂ hw₁
        intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
        have h1 := mem_gateCodeWires_slotHashPreLayers hr hm (hlen _ hmem₁) hl₁ hg₁ hw₁
        have h2 := mem_gateCodeWires_slotHashPreLayers hr hm (hlen _ hmem₂) hl₂ hg₂ hw₂
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hdisj_s w h1 h2
        · have := hlt _ hmem₁ w h1; omega
        · have := hlt _ hmem₂ w h2; omega
        · rcases lt_or_gt_of_ne hne with hlt' | hgt'
          · have : (j₁ + 1) * hashSlotStride C.queryWidth r coeffs.length ≤
                j₂ * hashSlotStride C.queryWidth r coeffs.length :=
              Nat.mul_le_mul_right _ hlt'
            rw [Nat.add_mul, one_mul] at this; omega
          · have : (j₂ + 1) * hashSlotStride C.queryWidth r coeffs.length ≤
                j₁ * hashSlotStride C.queryWidth r coeffs.length :=
              Nat.mul_le_mul_right _ hgt'
            rw [Nat.add_mul, one_mul] at this; omega
    have hkick_nd : ((List.range slots.length).map fun j ↦
        hKickW C.queryWidth r coeffs.length
          (C.width + j * hashSlotStride C.queryWidth r coeffs.length)).Nodup := by
      refine List.nodup_range.map fun j₁ j₂ heq ↦ ?_
      dsimp only [hKickW, hNotZeroW] at heq
      exact Nat.eq_of_mul_eq_mul_right hstride_pos
        (by omega : j₁ * hashSlotStride C.queryWidth r coeffs.length =
          j₂ * hashSlotStride C.queryWidth r coeffs.length)
    have hkick_lt : ∀ w ∈ (List.range slots.length).map (fun j ↦
        hKickW C.queryWidth r coeffs.length
          (C.width + j * hashSlotStride C.queryWidth r coeffs.length)),
        w < C.width + C.maxParallelSlots * hashSlotStride C.queryWidth r coeffs.length := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj' := List.mem_range.mp hj
      have hmul : (j + 1) * hashSlotStride C.queryWidth r coeffs.length ≤
          C.maxParallelSlots * hashSlotStride C.queryWidth r coeffs.length :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      dsimp only [hKickW, hNotZeroW]
      have hstr : hashSlotStride C.queryWidth r coeffs.length =
          hOffNzAnd C.queryWidth r coeffs.length + hAndSz C.queryWidth + 3 := rfl
      omega
    unfold substHashLayer at hlayer'
    dsimp only at hlayer'
    simp only [List.mem_append, List.mem_map, List.mem_reverse] at hlayer'
    rcases hlayer' with (h | h) | ⟨l₀, hl₀, rfl⟩
    · exact hpre_wf layer h
    · exact wellFormed_parallelZLayers hkick_nd hkick_lt layer h
    · exact wellFormedGateLayer_reverse (hpre_wf l₀ hl₀)

end Papers.arxiv_2608_19158
