module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Ulgen, Hasan Ozgur Cildiroglu, Oğuz
   Yayla, "Quantum Circuit Realization and Grover Cryptanalysis of the Hybrid ARX-SPN Cipher
   GFSPX", arXiv:2605.27443, https://arxiv.org/abs/2605.27443, DOI:
   https://doi.org/10.1088/1402-4896/ae86c7. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases

/-!
# Classical Specification and Reversibility of the GFSPX Block Cipher

This module formalizes Section 2 (`sec2`, `main.tex:159-217`) of Ulgen, Cildiroglu, and Yayla
(`arXiv:2605.27443`), specifying the 64-bit block, 128-bit key, 20-round lightweight hybrid
ARX-SPN block cipher GFSPX and proving its classical invertibility.

## Main definitions

* `Papers.arxiv_2605_27443.sbox`, `sboxInv`: the 4-bit PRESENT substitution box and its inverse
  (Table 1, `main.tex:175-183`).
* `Papers.arxiv_2605_27443.pLayerIdx`, `pLayer`: the 32-bit bit-level permutation layer and its
  inverse (Table 2, `main.tex:186-204`), together with its decomposition into six disjoint 5-cycles.
* `Papers.arxiv_2605_27443.f1`, `f2`, `f2Inv`: the 16-bit ARX function `F₁` and the 32-bit SPN
  function `F₂` and its inverse (`main.tex:173, 217`).
* `Papers.arxiv_2605_27443.keyScheduleStep`, `roundKeyState`, `subkey0`, `subkey1`, `subkey2`:
  the 128-bit key schedule with 113-bit left circular rotation, parallel 4-bit `S`-boxes, and
  5-bit round counter `RC` (`main.tex:208, 296-315`).
* `Papers.arxiv_2605_27443.gfspxEncrypt`, `gfspxDecrypt`, `gfspxPerm`: full 20-round GFSPX
  encryption, decryption, and induced permutation `Equiv.Perm (BitVec 64)`
  (`main.tex:161-169, 217`).

## Main results

* `Papers.arxiv_2605_27443.sboxInv_sbox`, `sbox_sboxInv`: bijectivity of the PRESENT `S`-box.
* `Papers.arxiv_2605_27443.pLayerIdx_eq_mod31`, `pLayerCycles_spec`: algebraic closed form and
  exact six 5-cycle decomposition (24 minimal transpositions) of the 32-bit `P`-layer.
* `Papers.arxiv_2605_27443.f2Inv_f2`, `f2_f2Inv`: exact invertibility of the SPN function `F₂`.
* `Papers.arxiv_2605_27443.keyScheduleStepInv_keyScheduleStep`, `coprime_113_128`,
  `totalRoundCounterNotCount_eq_40`: reversibility of the key schedule, single 128-cycle property
  of the 113-bit rotation, and exact total of 40 round-counter `NOT` gates across rounds `1..19`.
* `Papers.arxiv_2605_27443.gfspxDecrypt_gfspxEncrypt`, `gfspxEncrypt_gfspxDecrypt`: full
  20-round GFSPX decryption inverts encryption using `F₁` directly and `F₂⁻¹` with reversed
  subkeys.
-/

public section

namespace Papers.arxiv_2605_27443

open Cslib.BitString

/-! ### 4-bit PRESENT S-box (Table 1, `main.tex:175-183`) -/

/-- The 4-bit PRESENT substitution box `S` used by GFSPX (Table 1, `main.tex:175-183`). -/
@[expose] def sbox (x : BitVec 4) : BitVec 4 :=
  match x.toNat with
  | 0 => 0xC#4
  | 1 => 0x5#4
  | 2 => 0x6#4
  | 3 => 0xB#4
  | 4 => 0x9#4
  | 5 => 0x0#4
  | 6 => 0xA#4
  | 7 => 0xD#4
  | 8 => 0x3#4
  | 9 => 0xE#4
  | 10 => 0xF#4
  | 11 => 0x8#4
  | 12 => 0x4#4
  | 13 => 0x7#4
  | 14 => 0x1#4
  | _ => 0x2#4

/-- The inverse 4-bit PRESENT substitution box `S⁻¹` (`main.tex:217, 260`). -/
@[expose] def sboxInv (y : BitVec 4) : BitVec 4 :=
  match y.toNat with
  | 0 => 0x5#4
  | 1 => 0xE#4
  | 2 => 0xF#4
  | 3 => 0x8#4
  | 4 => 0xC#4
  | 5 => 0x1#4
  | 6 => 0x2#4
  | 7 => 0xD#4
  | 8 => 0xB#4
  | 9 => 0x4#4
  | 10 => 0x6#4
  | 11 => 0x3#4
  | 12 => 0x0#4
  | 13 => 0x7#4
  | 14 => 0x9#4
  | _ => 0xA#4

/-- Left inverse law for the GFSPX `S`-box: `S⁻¹(S(x)) = x`. -/
@[simp] theorem sboxInv_sbox (x : BitVec 4) : sboxInv (sbox x) = x := by
  revert x; decide

/-- Right inverse law for the GFSPX `S`-box: `S(S⁻¹(y)) = y`. -/
@[simp] theorem sbox_sboxInv (y : BitVec 4) : sbox (sboxInv y) = y := by
  revert y; decide

/-- The GFSPX 4-bit `S`-box packaged as a permutation of `BitVec 4`. -/
@[expose] def sboxEquiv : Equiv.Perm (BitVec 4) where
  toFun := sbox
  invFun := sboxInv
  left_inv := sboxInv_sbox
  right_inv := sbox_sboxInv

/-- Parallel application of eight 4-bit `S`-boxes to a 32-bit state (`main.tex:173`). -/
@[expose] def sboxLayer32 (x : BitVec 32) : BitVec 32 :=
  equivBitVec fun i : Fin 32 =>
    (sbox (x.extractLsb' (4 * (i.val / 4)) 4)).getLsbD (i.val % 4)

/-- Parallel application of eight 4-bit inverse `S⁻¹`-boxes to a 32-bit state (`main.tex:217`). -/
@[expose] def sboxInvLayer32 (x : BitVec 32) : BitVec 32 :=
  equivBitVec fun i : Fin 32 =>
    (sboxInv (x.extractLsb' (4 * (i.val / 4)) 4)).getLsbD (i.val % 4)

private theorem extractLsb'_nibble_equivBitVec (f : Fin 8 → BitVec 4) (j : Fin 8) :
    (equivBitVec fun i : Fin 32 => (f ⟨i.val / 4, by omega⟩).getLsbD (i.val % 4)).extractLsb'
      (4 * j.val) 4 = f j := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb']
  simp only [hk, decide_true, Bool.true_and]
  have hlt : 4 * j.val + k < 32 := by omega
  have hget := getLsbD_equivBitVec
    (fun i : Fin 32 => (f ⟨i.val / 4, by omega⟩).getLsbD (i.val % 4)) ⟨4 * j.val + k, hlt⟩
  rw [hget]
  have hdiv : (4 * j.val + k) / 4 = j.val := by omega
  have hmod : (4 * j.val + k) % 4 = k := by omega
  have hfin : (⟨(4 * j.val + k) / 4, by omega⟩ : Fin 8) = j := Fin.ext hdiv
  rw [hfin, hmod]

/-- Applying `sboxInvLayer32` after `sboxLayer32` recovers the 32-bit input. -/
@[simp] theorem sboxInvLayer32_sboxLayer32 (x : BitVec 32) :
    sboxInvLayer32 (sboxLayer32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [sboxInvLayer32]
  have hget := getLsbD_equivBitVec
    (fun idx : Fin 32 =>
      (sboxInv ((sboxLayer32 x).extractLsb' (4 * (idx.val / 4)) 4)).getLsbD (idx.val % 4))
    ⟨i, hi⟩
  rw [hget]
  have hj : i / 4 < 8 := by omega
  have hsub : (sboxLayer32 x).extractLsb' (4 * (i / 4)) 4 =
      sbox (x.extractLsb' (4 * (i / 4)) 4) :=
    extractLsb'_nibble_equivBitVec
      (fun j : Fin 8 => sbox (x.extractLsb' (4 * j.val) 4)) ⟨i / 4, hj⟩
  rw [hsub, sboxInv_sbox, BitVec.getLsbD_extractLsb']
  have hmod : i % 4 < 4 := by omega
  have hre : 4 * (i / 4) + i % 4 = i := by omega
  simp only [hmod, decide_true, Bool.true_and, hre]

/-- Applying `sboxLayer32` after `sboxInvLayer32` recovers the 32-bit input. -/
@[simp] theorem sboxLayer32_sboxInvLayer32 (x : BitVec 32) :
    sboxLayer32 (sboxInvLayer32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [sboxLayer32]
  have hget := getLsbD_equivBitVec
    (fun idx : Fin 32 =>
      (sbox ((sboxInvLayer32 x).extractLsb' (4 * (idx.val / 4)) 4)).getLsbD (idx.val % 4))
    ⟨i, hi⟩
  rw [hget]
  have hj : i / 4 < 8 := by omega
  have hsub : (sboxInvLayer32 x).extractLsb' (4 * (i / 4)) 4 =
      sboxInv (x.extractLsb' (4 * (i / 4)) 4) :=
    extractLsb'_nibble_equivBitVec
      (fun j : Fin 8 => sboxInv (x.extractLsb' (4 * j.val) 4)) ⟨i / 4, hj⟩
  rw [hsub, sbox_sboxInv, BitVec.getLsbD_extractLsb']
  have hmod : i % 4 < 4 := by omega
  have hre : 4 * (i / 4) + i % 4 = i := by omega
  simp only [hmod, decide_true, Bool.true_and, hre]

/-! ### 32-bit Permutation Layer `P` (Table 2, `main.tex:186-204`) -/

/-- Bit-index permutation `P : Fin 32 → Fin 32` of GFSPX (Table 2, `main.tex:186-204`), sending
bit position `i = 4q + r` (`0 ≤ q < 8`, `0 ≤ r < 4`) to `8r + q`. -/
@[expose] def pLayerIdx (i : Fin 32) : Fin 32 :=
  ⟨8 * (i.val % 4) + i.val / 4, by omega⟩

/-- Inverse bit-index permutation `P⁻¹ : Fin 32 → Fin 32`, sending `j = 8r + q` to `4q + r`. -/
@[expose] def pLayerIdxInv (j : Fin 32) : Fin 32 :=
  ⟨4 * (j.val % 8) + j.val / 8, by omega⟩

/-- Left inverse law for the bit-index permutation `P`. -/
@[simp] theorem pLayerIdxInv_pLayerIdx (i : Fin 32) : pLayerIdxInv (pLayerIdx i) = i := by
  ext
  simp only [pLayerIdxInv, pLayerIdx]
  omega

/-- Right inverse law for the bit-index permutation `P`. -/
@[simp] theorem pLayerIdx_pLayerIdxInv (j : Fin 32) : pLayerIdx (pLayerIdxInv j) = j := by
  ext
  simp only [pLayerIdx, pLayerIdxInv]
  omega

/-- Closed-form congruence for Table 2 (`main.tex:194-201`): `P(i) = (8i) mod 31` for `i < 31` and
`P(31) = 31`. -/
theorem pLayerIdx_eq_mod31 (i : Fin 32) :
    (pLayerIdx i).val = if i.val = 31 then 31 else (8 * i.val) % 31 := by
  fin_cases i <;> decide

/-- Verification that `pLayerIdx` matches every entry of Table 2 (`main.tex:194-201`). -/
theorem pLayerIdx_table :
    List.ofFn (fun i : Fin 32 => (pLayerIdx i).val) =
      [0, 8, 16, 24, 1, 9, 17, 25, 2, 10, 18, 26, 3, 11, 19, 27,
       4, 12, 20, 28, 5, 13, 21, 29, 6, 14, 22, 30, 7, 15, 23, 31] := by
  decide

/-- The six disjoint 5-cycles decomposing `P` (with fixed points `0` and `31`), corresponding to the
six parallelizable SWAP quartets in `main.tex:285`. -/
@[expose] def pLayerCycles : List (List ℕ) :=
  [ [1, 8, 2, 16, 4],
    [3, 24, 6, 17, 12],
    [5, 9, 10, 18, 20],
    [7, 25, 14, 19, 28],
    [11, 26, 22, 21, 13],
    [15, 27, 30, 23, 29] ]

/-- The six 5-cycles of `pLayerCycles` are pairwise disjoint, have length 5 each, cover all 30
non-fixed indices in `{1, ..., 30}`, and yield `6 × (5 - 1) = 24` minimal transpositions
(`main.tex:285`). -/
theorem pLayerCycles_spec :
    pLayerCycles.length = 6 ∧
    (∀ c ∈ pLayerCycles, c.length = 5) ∧
    (pLayerCycles.flatten).Nodup ∧
    (pLayerCycles.map fun c => c.length - 1).sum = 24 ∧
    (pLayerIdx ⟨0, by omega⟩).val = 0 ∧
    (pLayerIdx ⟨31, by omega⟩).val = 31 := by
  decide

/-- Every consecutive step in each 5-cycle of `pLayerCycles` follows `pLayerIdx`. -/
theorem pLayerCycles_follow_pLayerIdx :
    ∀ c ∈ pLayerCycles, ∀ k : Fin 5,
      ∃ hi : c.getD k.val 0 < 32,
        (pLayerIdx ⟨c.getD k.val 0, hi⟩).val = c.getD ((k.val + 1) % 5) 0 := by
  decide

/-- The 32-bit permutation layer `P` acting on `BitVec 32`, routing bit `i` to position
`pLayerIdx i` (so output bit `j` reads input bit `pLayerIdxInv j`). -/
@[expose] def pLayer (x : BitVec 32) : BitVec 32 :=
  equivBitVec fun j : Fin 32 => x.getLsbD (pLayerIdxInv j).val

/-- The 32-bit inverse permutation layer `P⁻¹` acting on `BitVec 32`. -/
@[expose] def pLayerInv (y : BitVec 32) : BitVec 32 :=
  equivBitVec fun i : Fin 32 => y.getLsbD (pLayerIdx i).val

/-- Bit `pLayerIdx i` of `pLayer x` equals bit `i` of `x`. -/
theorem getLsbD_pLayer_apply (x : BitVec 32) (i : Fin 32) :
    (pLayer x).getLsbD (pLayerIdx i).val = x.getLsbD i.val := by
  rw [pLayer, getLsbD_equivBitVec, pLayerIdxInv_pLayerIdx]

/-- Bit `j` of `pLayer x` equals bit `pLayerIdxInv j` of `x`. -/
theorem getLsbD_pLayer (x : BitVec 32) (j : Fin 32) :
    (pLayer x).getLsbD j.val = x.getLsbD (pLayerIdxInv j).val := by
  rw [pLayer, getLsbD_equivBitVec]

/-- Left inverse law for the 32-bit permutation layer: `P⁻¹(P(x)) = x`. -/
@[simp] theorem pLayerInv_pLayer (x : BitVec 32) : pLayerInv (pLayer x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [pLayerInv]
  have hget := getLsbD_equivBitVec (fun k : Fin 32 => (pLayer x).getLsbD (pLayerIdx k).val) ⟨i, hi⟩
  rw [hget]
  exact getLsbD_pLayer_apply x ⟨i, hi⟩

/-- Right inverse law for the 32-bit permutation layer: `P(P⁻¹(y)) = y`. -/
@[simp] theorem pLayer_pLayerInv (y : BitVec 32) : pLayer (pLayerInv y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [pLayer]
  have h1 := getLsbD_equivBitVec
    (fun k : Fin 32 => (pLayerInv y).getLsbD (pLayerIdxInv k).val) ⟨j, hj⟩
  rw [h1, pLayerInv]
  have h2 := getLsbD_equivBitVec
    (fun k : Fin 32 => y.getLsbD (pLayerIdx k).val) (pLayerIdxInv ⟨j, hj⟩)
  rw [h2, pLayerIdx_pLayerIdxInv]

/-! ### Round Functions `F₁` (ARX) and `F₂` (SPN) (`main.tex:173, 217`) -/

/-- The 16-bit ARX round function `F₁(X) = (X ⊞ (X ⋘ 5)) ⊕ (X ⋘ 1)` (`main.tex:173`). -/
@[expose] def f1 (x : BitVec 16) : BitVec 16 :=
  (x + x.rotateLeft 5) ^^^ x.rotateLeft 1

/-- The 32-bit SPN round function `F₂(X, k₁) = P(S^{⊗8}(X ⊕ k₁))` (`main.tex:173`). -/
@[expose] def f2 (x k1 : BitVec 32) : BitVec 32 :=
  pLayer (sboxLayer32 (x ^^^ k1))

/-- The inverse 32-bit SPN function `F₂⁻¹(Y, k₁) = S⁻¹^{⊗8}(P⁻¹(Y)) ⊕ k₁` (`main.tex:217`). -/
@[expose] def f2Inv (y k1 : BitVec 32) : BitVec 32 :=
  sboxInvLayer32 (pLayerInv y) ^^^ k1

/-- Left inverse law for `F₂`: `F₂⁻¹(F₂(x, k₁), k₁) = x`. -/
@[simp] theorem f2Inv_f2 (x k1 : BitVec 32) : f2Inv (f2 x k1) k1 = x := by
  simp only [f2Inv, f2, pLayerInv_pLayer, sboxInvLayer32_sboxLayer32]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Right inverse law for `F₂`: `F₂(F₂⁻¹(y, k₁), k₁) = y`. -/
@[simp] theorem f2_f2Inv (y k1 : BitVec 32) : f2 (f2Inv y k1) k1 = y := by
  simp only [f2, f2Inv]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
    sboxLayer32_sboxInvLayer32, pLayer_pLayerInv]

/-- For every 32-bit subkey `k₁`, `F₂(·, k₁)` is a permutation of `BitVec 32`. -/
@[expose] def f2Equiv (k1 : BitVec 32) : Equiv.Perm (BitVec 32) where
  toFun x := f2 x k1
  invFun y := f2Inv y k1
  left_inv x := f2Inv_f2 x k1
  right_inv y := f2_f2Inv y k1

/-! ### 128-bit Key Schedule and Round Counter (`main.tex:208, 294-315`) -/

/-- Round subkey `key₀ⁱ = Kⁱ[127:112]` (`main.tex:208`). -/
@[expose] def subkey0 (k : BitVec 128) : BitVec 16 := k.extractLsb' 112 16

/-- Round subkey `key₁ⁱ = Kⁱ[111:80]` (`main.tex:208`). -/
@[expose] def subkey1 (k : BitVec 128) : BitVec 32 := k.extractLsb' 80 32

/-- Round subkey `key₂ⁱ = Kⁱ[79:64]` (`main.tex:208`). -/
@[expose] def subkey2 (k : BitVec 128) : BitVec 16 := k.extractLsb' 64 16

/-- Assemble a 128-bit key register from its five slices
`[127:124]`, `[123:120]`, `[119:15]`, `[14:10]`, `[9:0]`. -/
@[expose] def packKeySlices (t1 t2 : BitVec 4) (mid : BitVec 105) (t3 : BitVec 5)
    (lo : BitVec 10) : BitVec 128 :=
  equivBitVec fun i : Fin 128 =>
    if i.val < 10 then lo.getLsbD i.val
    else if i.val < 15 then t3.getLsbD (i.val - 10)
    else if i.val < 120 then mid.getLsbD (i.val - 15)
    else if i.val < 124 then t2.getLsbD (i.val - 120)
    else t1.getLsbD (i.val - 124)

/-- Single key-schedule update step `K^{i-1} ↦ Kⁱ` for round counter `rc ∈ {1, ..., 19}`
(`main.tex:208`): 113-bit left circular rotation, parallel `S`-boxes on `[127:124]` and
`[123:120]`, and 5-bit round-counter XOR on `[14:10]`. -/
@[expose] def keyScheduleStep (rc : ℕ) (k : BitVec 128) : BitVec 128 :=
  let t0 := k.rotateLeft 113
  packKeySlices
    (sbox (t0.extractLsb' 124 4))
    (sbox (t0.extractLsb' 120 4))
    (t0.extractLsb' 15 105)
    (t0.extractLsb' 10 5 ^^^ BitVec.ofNat 5 rc)
    (t0.extractLsb' 0 10)

/-- Inverse key-schedule update step `Kⁱ ↦ K^{i-1}` (`main.tex:294`). -/
@[expose] def keyScheduleStepInv (rc : ℕ) (k : BitVec 128) : BitVec 128 :=
  let t0 := packKeySlices
    (sboxInv (k.extractLsb' 124 4))
    (sboxInv (k.extractLsb' 120 4))
    (k.extractLsb' 15 105)
    (k.extractLsb' 10 5 ^^^ BitVec.ofNat 5 rc)
    (k.extractLsb' 0 10)
  t0.rotateRight 113

private theorem packKeySlices_extract (t0 : BitVec 128) :
    packKeySlices (t0.extractLsb' 124 4) (t0.extractLsb' 120 4) (t0.extractLsb' 15 105)
      (t0.extractLsb' 10 5) (t0.extractLsb' 0 10) = t0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [packKeySlices, getLsbD_equivBitVec _ ⟨i, hi⟩]
  dsimp only
  split_ifs with h1 h2 h3 h4
  · rw [BitVec.getLsbD_extractLsb']
    simp only [show i < 10 by omega, decide_true, Bool.true_and, Nat.zero_add]
  · rw [BitVec.getLsbD_extractLsb']
    simp only [show i - 10 < 5 by omega, decide_true, Bool.true_and,
      show 10 + (i - 10) = i by omega]
  · rw [BitVec.getLsbD_extractLsb']
    simp only [show i - 15 < 105 by omega, decide_true, Bool.true_and,
      show 15 + (i - 15) = i by omega]
  · rw [BitVec.getLsbD_extractLsb']
    simp only [show i - 120 < 4 by omega, decide_true, Bool.true_and,
      show 120 + (i - 120) = i by omega]
  · rw [BitVec.getLsbD_extractLsb']
    simp only [show i - 124 < 4 by omega, decide_true, Bool.true_and,
      show 124 + (i - 124) = i by omega]

private theorem extract_packKeySlices_124 (a b : BitVec 4) (c : BitVec 105) (d : BitVec 5)
    (e : BitVec 10) : (packKeySlices a b c d e).extractLsb' 124 4 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', packKeySlices]
  simp only [hi, decide_true, Bool.true_and]
  rw [getLsbD_equivBitVec _ ⟨124 + i, by omega⟩]
  have h1 : ¬ (124 + i < 10) := by omega
  have h2 : ¬ (124 + i < 15) := by omega
  have h3 : ¬ (124 + i < 120) := by omega
  have h4 : ¬ (124 + i < 124) := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_packKeySlices_120 (a b : BitVec 4) (c : BitVec 105) (d : BitVec 5)
    (e : BitVec 10) : (packKeySlices a b c d e).extractLsb' 120 4 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', packKeySlices]
  simp only [hi, decide_true, Bool.true_and]
  rw [getLsbD_equivBitVec _ ⟨120 + i, by omega⟩]
  have h1 : ¬ (120 + i < 10) := by omega
  have h2 : ¬ (120 + i < 15) := by omega
  have h3 : ¬ (120 + i < 120) := by omega
  have h4 : 120 + i < 124 := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_packKeySlices_15 (a b : BitVec 4) (c : BitVec 105) (d : BitVec 5)
    (e : BitVec 10) : (packKeySlices a b c d e).extractLsb' 15 105 = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', packKeySlices]
  simp only [hi, decide_true, Bool.true_and]
  rw [getLsbD_equivBitVec _ ⟨15 + i, by omega⟩]
  have h1 : ¬ (15 + i < 10) := by omega
  have h2 : ¬ (15 + i < 15) := by omega
  have h3 : 15 + i < 120 := by omega
  simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_packKeySlices_10 (a b : BitVec 4) (c : BitVec 105) (d : BitVec 5)
    (e : BitVec 10) : (packKeySlices a b c d e).extractLsb' 10 5 = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', packKeySlices]
  simp only [hi, decide_true, Bool.true_and]
  rw [getLsbD_equivBitVec _ ⟨10 + i, by omega⟩]
  have h1 : ¬ (10 + i < 10) := by omega
  have h2 : 10 + i < 15 := by omega
  simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_packKeySlices_0 (a b : BitVec 4) (c : BitVec 105) (d : BitVec 5)
    (e : BitVec 10) : (packKeySlices a b c d e).extractLsb' 0 10 = e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', packKeySlices]
  simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [getLsbD_equivBitVec _ ⟨i, by omega⟩]
  simp only [hi, ↓reduceIte]

private theorem rotateRight_rotateLeft_113 (k : BitVec 128) :
    (k.rotateLeft 113).rotateRight 113 = k := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_rotateRight]
  split_ifs with h1
  · rw [BitVec.getElem_rotateLeft]
    split_ifs with h2
    · omega
    · congr 1; omega
  · rw [BitVec.getElem_rotateLeft]
    split_ifs with h2
    · congr 1; omega
    · omega

private theorem rotateLeft_rotateRight_113 (k : BitVec 128) :
    (k.rotateRight 113).rotateLeft 113 = k := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_rotateLeft]
  split_ifs with h1
  · rw [BitVec.getElem_rotateRight]
    split_ifs with h2
    · omega
    · congr 1; omega
  · rw [BitVec.getElem_rotateRight]
    split_ifs with h2
    · congr 1; omega
    · omega

/-- Left inverse law for the GFSPX key-schedule step. -/
@[simp] theorem keyScheduleStepInv_keyScheduleStep (rc : ℕ) (k : BitVec 128) :
    keyScheduleStepInv rc (keyScheduleStep rc k) = k := by
  dsimp only [keyScheduleStepInv, keyScheduleStep]
  rw [extract_packKeySlices_124, extract_packKeySlices_120, extract_packKeySlices_15,
    extract_packKeySlices_10, extract_packKeySlices_0, sboxInv_sbox, sboxInv_sbox,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, packKeySlices_extract,
    rotateRight_rotateLeft_113]

/-- Right inverse law for the GFSPX key-schedule step. -/
@[simp] theorem keyScheduleStep_keyScheduleStepInv (rc : ℕ) (k : BitVec 128) :
    keyScheduleStep rc (keyScheduleStepInv rc k) = k := by
  dsimp only [keyScheduleStep, keyScheduleStepInv]
  rw [rotateLeft_rotateRight_113, extract_packKeySlices_124, extract_packKeySlices_120,
    extract_packKeySlices_15, extract_packKeySlices_10, extract_packKeySlices_0,
    sbox_sboxInv, sbox_sboxInv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
    packKeySlices_extract]

/-- Key register state `K^r` at round `r` starting from master key `K^0` (`main.tex:208`). -/
@[expose] def roundKeyState (k0 : BitVec 128) : ℕ → BitVec 128
  | 0 => k0
  | r + 1 => keyScheduleStep (r + 1) (roundKeyState k0 r)

/-- Since `gcd(113, 128) = 1`, the 113-bit left circular rotation on the 128-bit key register forms
a single 128-cycle, requiring at least `128 - 1 = 127` SWAP gates (`main.tex:294`). -/
theorem coprime_113_128 : Nat.Coprime 113 128 := by decide

/-- Number of `NOT` gates required to XOR the 5-bit round counter `rc` onto `[k₁₄:k₁₀]`
(Table `round`, `main.tex:296-315`). -/
@[expose] def roundCounterNotCount (rc : ℕ) : ℕ :=
  ((List.range 5).filter fun b => (BitVec.ofNat 5 rc).getLsbD b).length

/-- The per-round `NOT` counts for `RC = 0, ..., 19` match the binary bit pattern of Table `round`
(`main.tex:305-311`). -/
theorem roundCounterNotCount_table :
    (List.range 20).map roundCounterNotCount =
      [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3] := by
  decide

/-- The total round-counter `NOT` gate count over all rounds `1 ≤ i ≤ 19` is exactly `40`
(Table 3 footnote, `main.tex:369`). -/
theorem totalRoundCounterNotCount_eq_40 :
    ((List.range 19).map fun i => roundCounterNotCount (i + 1)).sum = 40 := by
  decide

/-! ### 4-Branch Generalized Feistel Round & Full 20-Round GFSPX (`main.tex:161-169, 217`) -/

/-- Four 16-bit branches `(D₀, D₁, U₀, U₁)` of a 64-bit GFSPX block ordered from MSB to LSB
(`main.tex:161`). -/
@[ext] structure Branches where
  /-- Most significant 16-bit branch `D₀`. -/
  d0 : BitVec 16
  /-- Second 16-bit branch `D₁`. -/
  d1 : BitVec 16
  /-- Third 16-bit branch `U₀`. -/
  u0 : BitVec 16
  /-- Least significant 16-bit branch `U₁`. -/
  u1 : BitVec 16
  deriving DecidableEq, Repr

/-- Split a 64-bit block into four 16-bit branches `(D₀, D₁, U₀, U₁)` from MSB to LSB. -/
@[expose] def unpackBranches (x : BitVec 64) : Branches where
  d0 := x.extractLsb' 48 16
  d1 := x.extractLsb' 32 16
  u0 := x.extractLsb' 16 16
  u1 := x.extractLsb' 0 16

/-- Pack four 16-bit branches `(D₀, D₁, U₀, U₁)` into a 64-bit block from MSB to LSB. -/
@[expose] def packBranches (b : Branches) : BitVec 64 :=
  equivBitVec fun i : Fin 64 =>
    if i.val < 16 then b.u1.getLsbD i.val
    else if i.val < 32 then b.u0.getLsbD (i.val - 16)
    else if i.val < 48 then b.d1.getLsbD (i.val - 32)
    else b.d0.getLsbD (i.val - 48)

/-- Packing after unpacking recovers the 64-bit block. -/
@[simp] theorem packBranches_unpackBranches (x : BitVec 64) :
    packBranches (unpackBranches x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [packBranches, getLsbD_equivBitVec _ ⟨i, hi⟩]
  dsimp only [unpackBranches]
  split_ifs with h1 h2 h3
  · rw [BitVec.getLsbD_extractLsb']
    simp only [show i < 16 by omega, decide_true, Bool.true_and, Nat.zero_add]
  · rw [BitVec.getLsbD_extractLsb']
    simp only [show i - 16 < 16 by omega, decide_true, Bool.true_and,
      show 16 + (i - 16) = i by omega]
  · rw [BitVec.getLsbD_extractLsb']
    simp only [show i - 32 < 16 by omega, decide_true, Bool.true_and,
      show 32 + (i - 32) = i by omega]
  · rw [BitVec.getLsbD_extractLsb']
    simp only [show i - 48 < 16 by omega, decide_true, Bool.true_and,
      show 48 + (i - 48) = i by omega]

/-- Unpacking after packing recovers the four 16-bit branches. -/
@[simp] theorem unpackBranches_packBranches (b : Branches) :
    unpackBranches (packBranches b) = b := by
  apply Branches.ext
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [unpackBranches, BitVec.getLsbD_extractLsb', packBranches]
    simp only [hj, decide_true, Bool.true_and]
    rw [getLsbD_equivBitVec _ ⟨48 + j, by omega⟩]
    have h1 : ¬ (48 + j < 16) := by omega
    have h2 : ¬ (48 + j < 32) := by omega
    have h3 : ¬ (48 + j < 48) := by omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [unpackBranches, BitVec.getLsbD_extractLsb', packBranches]
    simp only [hj, decide_true, Bool.true_and]
    rw [getLsbD_equivBitVec _ ⟨32 + j, by omega⟩]
    have h1 : ¬ (32 + j < 16) := by omega
    have h2 : ¬ (32 + j < 32) := by omega
    have h3 : 32 + j < 48 := by omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [unpackBranches, BitVec.getLsbD_extractLsb', packBranches]
    simp only [hj, decide_true, Bool.true_and]
    rw [getLsbD_equivBitVec _ ⟨16 + j, by omega⟩]
    have h1 : ¬ (16 + j < 16) := by omega
    have h2 : 16 + j < 32 := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [unpackBranches, BitVec.getLsbD_extractLsb', packBranches]
    simp only [hj, decide_true, Bool.true_and, Nat.zero_add]
    rw [getLsbD_equivBitVec _ ⟨j, by omega⟩]
    simp only [hj, ↓reduceIte]

/-- Core GFSPX round transformation before the inter-round branch swap (`main.tex:167, 223`). -/
@[expose] def gfspxCoreRound (k : BitVec 128) (b : Branches) : Branches :=
  let f2Out := f2 (b.d1 ++ b.u0) (subkey1 k)
  { d0 := f1 b.d1 ^^^ b.d0 ^^^ subkey0 k
    d1 := f2Out.extractLsb' 16 16
    u0 := f2Out.extractLsb' 0 16
    u1 := f1 b.u0 ^^^ b.u1 ^^^ subkey2 k }

/-- Inverse core GFSPX round transformation: applies `F₂⁻¹` to recover `(D₁, U₀)` and then applies
`F₁` directly to recover `D₀` and `U₁` (`main.tex:217`). -/
@[expose] def gfspxCoreRoundInv (k : BitVec 128) (b : Branches) : Branches :=
  let mid := f2Inv (b.d1 ++ b.u0) (subkey1 k)
  let d1Prev := mid.extractLsb' 16 16
  let u0Prev := mid.extractLsb' 0 16
  { d0 := f1 d1Prev ^^^ b.d0 ^^^ subkey0 k
    d1 := d1Prev
    u0 := u0Prev
    u1 := f1 u0Prev ^^^ b.u1 ^^^ subkey2 k }

/-- Inter-round branch permutation mapping `(D₀', D₁', U₀', U₁') ↦ (U₀', U₁', D₀', D₁')`,
realized by 32 SWAP gates (`main.tex:167, 223, 325`). -/
@[expose] def branchSwap (b : Branches) : Branches :=
  { d0 := b.u0, d1 := b.u1, u0 := b.d0, u1 := b.d1 }

/-- The inter-round branch swap is an involution. -/
@[simp] theorem branchSwap_branchSwap (b : Branches) : branchSwap (branchSwap b) = b := rfl

private theorem append_extract_32 (x : BitVec 32) :
    x.extractLsb' 16 16 ++ x.extractLsb' 0 16 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  split_ifs with h
  · rw [BitVec.getLsbD_extractLsb']
    simp only [h, decide_true, Bool.true_and, Nat.zero_add]
  · rw [BitVec.getLsbD_extractLsb']
    have hlt : i - 16 < 16 := by omega
    have hadd : 16 + (i - 16) = i := by omega
    simp only [hlt, decide_true, Bool.true_and, hadd]

private theorem extract_hi_append_16 (a b : BitVec 16) :
    (a ++ b).extractLsb' 16 16 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h1 : ¬ (16 + i < 16) := by omega
  simp only [hi, decide_true, Bool.true_and, h1, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_lo_append_16 (a b : BitVec 16) :
    (a ++ b).extractLsb' 0 16 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp only [hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

private theorem xor_cancel_outer (a b c : BitVec 16) :
    a ^^^ (a ^^^ b ^^^ c) ^^^ c = b := by
  rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
    ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Left inverse law for `gfspxCoreRound`. -/
@[simp] theorem gfspxCoreRoundInv_gfspxCoreRound (k : BitVec 128) (b : Branches) :
    gfspxCoreRoundInv k (gfspxCoreRound k b) = b := by
  dsimp only [gfspxCoreRoundInv, gfspxCoreRound]
  rw [append_extract_32, f2Inv_f2, extract_hi_append_16, extract_lo_append_16]
  apply Branches.ext <;> simp only [xor_cancel_outer]

/-- Right inverse law for `gfspxCoreRound`. -/
@[simp] theorem gfspxCoreRound_gfspxCoreRoundInv (k : BitVec 128) (b : Branches) :
    gfspxCoreRound k (gfspxCoreRoundInv k b) = b := by
  dsimp only [gfspxCoreRound, gfspxCoreRoundInv]
  rw [append_extract_32, f2_f2Inv, extract_hi_append_16, extract_lo_append_16]
  apply Branches.ext <;> simp only [xor_cancel_outer]

/-- Verification of the Fig. 1 round equations (`main.tex:167`) for non-final rounds (`i < 19`):
`D₁^{i+1} = F₁(U₀ⁱ) ⊕ U₁ⁱ ⊕ key₂ⁱ`, `U₀^{i+1} = F₁(D₁ⁱ) ⊕ D₀ⁱ ⊕ key₀ⁱ`, and
`U₁^{i+1} ‖ D₀^{i+1} = F₂(D₁ⁱ ‖ U₀ⁱ, key₁ⁱ)`. -/
theorem round_equations (k : BitVec 128) (b : Branches) :
    let next := branchSwap (gfspxCoreRound k b)
    next.d1 = f1 b.u0 ^^^ b.u1 ^^^ subkey2 k ∧
    next.u0 = f1 b.d1 ^^^ b.d0 ^^^ subkey0 k ∧
    next.u1 ++ next.d0 = f2 (b.d1 ++ b.u0) (subkey1 k) := by
  dsimp only [branchSwap, gfspxCoreRound]
  exact ⟨rfl, rfl, append_extract_32 _⟩

/-- Full 20-round GFSPX encryption on branch states (`main.tex:161-169`): rounds `0..18` apply
`gfspxCoreRound` followed by `branchSwap`, while final round `19` omits `branchSwap`. -/
@[expose] def gfspxEncryptBranches (k0 : BitVec 128) (b : Branches) : Branches :=
  let after19 := (List.range 19).foldl
    (fun st r => branchSwap (gfspxCoreRound (roundKeyState k0 r) st)) b
  gfspxCoreRound (roundKeyState k0 19) after19

/-- Full 20-round GFSPX decryption on branch states (`main.tex:217`): inverts round `19` directly
and then inverts rounds `18, ..., 0` in reverse order using `branchSwap` and `gfspxCoreRoundInv`. -/
@[expose] def gfspxDecryptBranches (k0 : BitVec 128) (b : Branches) : Branches :=
  let before19 := gfspxCoreRoundInv (roundKeyState k0 19) b
  (List.range 19).foldr
    (fun r st => gfspxCoreRoundInv (roundKeyState k0 r) (branchSwap st)) before19

private theorem foldr_inv_foldl {α β : Type*} (f : α → β → β) (g : α → β → β)
    (hfg : ∀ a b, g a (f a b) = b) (l : List α) (b : β) :
    l.foldr g (l.foldl (fun acc a => f a acc) b) = b := by
  induction l generalizing b with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih, hfg]

private theorem foldl_inv_foldr {α β : Type*} (f : α → β → β) (g : α → β → β)
    (hfg : ∀ a b, f a (g a b) = b) (l : List α) (b : β) :
    l.foldl (fun acc a => f a acc) (l.foldr g b) = b := by
  induction l generalizing b with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, List.foldl_cons]
    rw [hfg, ih]

/-- Full 20-round GFSPX encryption on 64-bit blocks under a 128-bit master key. -/
@[expose] def gfspxEncrypt (k0 : BitVec 128) (pt : BitVec 64) : BitVec 64 :=
  packBranches (gfspxEncryptBranches k0 (unpackBranches pt))

/-- Full 20-round GFSPX decryption on 64-bit blocks under a 128-bit master key. -/
@[expose] def gfspxDecrypt (k0 : BitVec 128) (ct : BitVec 64) : BitVec 64 :=
  packBranches (gfspxDecryptBranches k0 (unpackBranches ct))

/-- Full 20-round GFSPX decryption is a left inverse to encryption (`main.tex:217`). -/
theorem gfspxDecrypt_gfspxEncrypt (k0 : BitVec 128) (pt : BitVec 64) :
    gfspxDecrypt k0 (gfspxEncrypt k0 pt) = pt := by
  simp only [gfspxDecrypt, gfspxEncrypt, unpackBranches_packBranches,
    gfspxDecryptBranches, gfspxEncryptBranches, gfspxCoreRoundInv_gfspxCoreRound]
  rw [foldr_inv_foldl (fun r st => branchSwap (gfspxCoreRound (roundKeyState k0 r) st))
    (fun r st => gfspxCoreRoundInv (roundKeyState k0 r) (branchSwap st))]
  · exact packBranches_unpackBranches pt
  · intro r st
    rw [branchSwap_branchSwap, gfspxCoreRoundInv_gfspxCoreRound]

/-- Full 20-round GFSPX decryption is a right inverse to encryption (`main.tex:217`). -/
theorem gfspxEncrypt_gfspxDecrypt (k0 : BitVec 128) (ct : BitVec 64) :
    gfspxEncrypt k0 (gfspxDecrypt k0 ct) = ct := by
  simp only [gfspxEncrypt, gfspxDecrypt, unpackBranches_packBranches,
    gfspxEncryptBranches, gfspxDecryptBranches]
  rw [foldl_inv_foldr (fun r st => branchSwap (gfspxCoreRound (roundKeyState k0 r) st))
    (fun r st => gfspxCoreRoundInv (roundKeyState k0 r) (branchSwap st))]
  · rw [gfspxCoreRound_gfspxCoreRoundInv, packBranches_unpackBranches]
  · intro r st
    rw [gfspxCoreRound_gfspxCoreRoundInv, branchSwap_branchSwap]

/-- For every 128-bit master key `k0`, 20-round GFSPX defines a permutation of `BitVec 64`. -/
@[expose] def gfspxPerm (k0 : BitVec 128) : Equiv.Perm (BitVec 64) where
  toFun := gfspxEncrypt k0
  invFun := gfspxDecrypt k0
  left_inv := gfspxDecrypt_gfspxEncrypt k0
  right_inv := gfspxEncrypt_gfspxDecrypt k0

/-- Concrete non-degeneracy witnesses: `F₁` is nontrivial on `0x1234#16`, `F₂` maps zero to a
nonzero 32-bit block, and `gfspxEncrypt k0` separates distinct plaintexts for every key `k0`. -/
theorem gfspx_nondegenerate (k0 : BitVec 128) :
    f1 0x1234#16 ≠ 0#16 ∧
    f2 0#32 0#32 ≠ 0#32 ∧
    gfspxEncrypt k0 0#64 ≠ gfspxEncrypt k0 1#64 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro h
    have hbit := congrArg (fun v : BitVec 32 => v.getLsbD 16) h
    have h0 : (f2 0#32 0#32).getLsbD 16 = true := by
      rw [f2, getLsbD_pLayer _ ⟨16, by omega⟩]
      have hidx : (pLayerIdxInv ⟨16, by omega⟩).val = 2 := by decide
      rw [hidx, sboxLayer32, getLsbD_equivBitVec _ ⟨2, by omega⟩]
      decide
    rw [h0] at hbit
    exact Bool.noConfusion hbit
  · intro h
    have h01 := (gfspxPerm k0).injective h
    exact absurd h01 (by decide)

/-! ### Semantic Bit-Accessor and Structural API Lemmas -/

/-- Bit-level characterization of the 8-parallel `S`-box layer `sboxLayer32`. -/
theorem getLsbD_sboxLayer32 (x : BitVec 32) {q : ℕ} (hq : q < 32) :
    (sboxLayer32 x).getLsbD q = (sbox (x.extractLsb' (4 * (q / 4)) 4)).getLsbD (q % 4) := by
  rw [sboxLayer32, getLsbD_equivBitVec _ ⟨q, hq⟩]

/-- Expansion of `f2` into XOR, parallel `S`-box layer, and `P`-layer. -/
theorem f2_apply_eq (x k1 : BitVec 32) : f2 x k1 = pLayer (sboxLayer32 (x ^^^ k1)) := rfl

/-- Bit-level characterization of `keyScheduleStep rc k` across all five 128-bit slices. -/
theorem getLsbD_keyScheduleStep (rc : ℕ) (k : BitVec 128) {q : ℕ} (hq : q < 128) :
    (keyScheduleStep rc k).getLsbD q =
      let t := k.rotateLeft 113
      if q < 10 then (t.extractLsb' 0 10).getLsbD q
      else if q < 15 then (t.extractLsb' 10 5 ^^^ BitVec.ofNat 5 rc).getLsbD (q - 10)
      else if q < 120 then (t.extractLsb' 15 105).getLsbD (q - 15)
      else if q < 124 then (sbox (t.extractLsb' 120 4)).getLsbD (q - 120)
      else (sbox (t.extractLsb' 124 4)).getLsbD (q - 124) := by
  rw [keyScheduleStep, packKeySlices, getLsbD_equivBitVec _ ⟨q, hq⟩]

/-- Bit-level characterization of `subkey0 k` (`K[127:112]`). -/
theorem getLsbD_subkey0 (k : BitVec 128) {q : ℕ} (hq : q < 16) :
    (subkey0 k).getLsbD q = k.getLsbD (112 + q) := by
  rw [subkey0, BitVec.getLsbD_extractLsb']; simp [hq]

/-- Bit-level characterization of `subkey1 k` (`K[111:80]`). -/
theorem getLsbD_subkey1 (k : BitVec 128) {q : ℕ} (hq : q < 32) :
    (subkey1 k).getLsbD q = k.getLsbD (80 + q) := by
  rw [subkey1, BitVec.getLsbD_extractLsb']; simp [hq]

/-- Bit-level characterization of `subkey2 k` (`K[79:64]`). -/
theorem getLsbD_subkey2 (k : BitVec 128) {q : ℕ} (hq : q < 16) :
    (subkey2 k).getLsbD q = k.getLsbD (64 + q) := by
  rw [subkey2, BitVec.getLsbD_extractLsb']; simp [hq]

/-- Bit-level characterization of `packBranches b` on branch `U₁` (`[0..15]`). -/
theorem getLsbD_packBranches_u1 (b : Branches) (q : ℕ) (hq : q < 16) :
    (packBranches b).getLsbD q = b.u1.getLsbD q := by
  rw [packBranches, getLsbD_equivBitVec _ ⟨q, by omega⟩]; simp [hq]

/-- Bit-level characterization of `packBranches b` on branch `U₀` (`[16..31]`). -/
theorem getLsbD_packBranches_u0 (b : Branches) (q : ℕ) (hq1 : 16 ≤ q) (hq2 : q < 32) :
    (packBranches b).getLsbD q = b.u0.getLsbD (q - 16) := by
  rw [packBranches, getLsbD_equivBitVec _ ⟨q, by omega⟩]
  simp [show ¬ (q < 16) by omega, hq2]

/-- Bit-level characterization of `packBranches b` on branch `D₁` (`[32..47]`). -/
theorem getLsbD_packBranches_d1 (b : Branches) (q : ℕ) (hq1 : 32 ≤ q) (hq2 : q < 48) :
    (packBranches b).getLsbD q = b.d1.getLsbD (q - 32) := by
  rw [packBranches, getLsbD_equivBitVec _ ⟨q, by omega⟩]
  simp [show ¬ (q < 16) by omega, show ¬ (q < 32) by omega, hq2]

/-- Bit-level characterization of `packBranches b` on branch `D₀` (`[48..63]`). -/
theorem getLsbD_packBranches_d0 (b : Branches) (q : ℕ) (hq1 : 48 ≤ q) (hq2 : q < 64) :
    (packBranches b).getLsbD q = b.d0.getLsbD (q - 48) := by
  rw [packBranches, getLsbD_equivBitVec _ ⟨q, by omega⟩]
  simp [show ¬ (q < 16) by omega, show ¬ (q < 32) by omega, show ¬ (q < 48) by omega]

/-- Component equations for `branchSwap b`. -/
theorem branchSwap_components (b : Branches) :
    (branchSwap b).u1 = b.d1 ∧ (branchSwap b).u0 = b.d0 ∧
    (branchSwap b).d1 = b.u1 ∧ (branchSwap b).d0 = b.u0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit component formula for `gfspxCoreRound k b`. -/
theorem gfspxCoreRound_eq (k : BitVec 128) (b : Branches) :
    let f2Out := f2 (b.d1 ++ b.u0) (subkey1 k)
    gfspxCoreRound k b =
      { d0 := f1 b.d1 ^^^ b.d0 ^^^ subkey0 k
        d1 := f2Out.extractLsb' 16 16
        u0 := f2Out.extractLsb' 0 16
        u1 := f1 b.u0 ^^^ b.u1 ^^^ subkey2 k } := rfl

/-- Initial round-key state equals the master key `k0`. -/
theorem roundKeyState_zero (k0 : BitVec 128) : roundKeyState k0 0 = k0 := rfl

/-- Recurrence relating consecutive round-key states. -/
theorem roundKeyState_succ (k0 : BitVec 128) (r : ℕ) :
    roundKeyState k0 (r + 1) = keyScheduleStep (r + 1) (roundKeyState k0 r) := rfl

/-- Characterization of `gfspxEncrypt` on packed branches via the 19-round fold plus final round. -/
theorem gfspxEncrypt_packBranches (k0 : BitVec 128) (b : Branches) :
    gfspxEncrypt k0 (packBranches b) =
      packBranches (gfspxCoreRound (roundKeyState k0 19)
        ((List.range 19).foldl
          (fun acc r => branchSwap (gfspxCoreRound (roundKeyState k0 r) acc)) b)) := by
  simp only [gfspxEncrypt, gfspxEncryptBranches, unpackBranches_packBranches]

end Papers.arxiv_2605_27443
