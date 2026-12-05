module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "Symfrog-512:
   High-Capacity Sponge-Based AEAD Cipher (1024-bit State)", arXiv:2602.17900,
   https://arxiv.org/abs/2602.17900, DOI: https://doi.org/10.5281/zenodo.18705686. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.Hash.Keccak
public import Papers.arxiv_2602_17900.Defs
import Mathlib.Tactic.FinCases

/-!
# The `P1024-v2` Round Function and Bijectivity Analysis

This module formalizes the 1024-bit round function `P1024-v2` from Victor Duarte Melo,
*Symfrog-512: High-Capacity Sponge-Based AEAD Cipher (1024-bit State)* (`arXiv:2602.17900`,
Section 4 and Appendix A.1), including SHAKE256 round-constant derivation via
`Cslib.Crypto.Keccak.byteXof`.

## Main definitions

* `Papers.arxiv_2602_17900.symfrogRoundConstant`: SHAKE256-derived round constants
  `RC[r] = SHAKE256("SymFrog-rc-v1" || LE32(r))[0..63]` (Section 4.2).
* `Papers.arxiv_2602_17900.addRoundConstants`, `mixer`, `chiLayer`, `kickLayer`,
  `rotateAndShuffle`, `p1024v2Round`, `p1024v2`: the five round layers and 24-round iterate
  (Section 4.3, Appendix A.1).
* `Papers.arxiv_2602_17900.chiGroupSeq`: sequential in-place 4-word chi variant for comparison.

## Main results

* `Papers.arxiv_2602_17900.addRoundConstants_bijective`, `mixer_bijective`,
  `kickLayer_bijective`, `rotateAndShuffle_bijective`: every round layer other than parallel 4-word
  chi is a bijection on `State`.
* `Papers.arxiv_2602_17900.chiGroup_not_injective`, `p1024v2Round_not_injective`,
  `p1024v2_not_injective`: the parallel 4-word chi layer (main.tex:120–127 and Appendix A.1:486–492)
  maps `(1, 0, 1, 0)` and `(0, 0, 0, 0)` to the same output, so neither a single round nor the
  24-round `P1024-v2` iterate is injective (hence `P1024-v2` is not a permutation on `State`).
* `Papers.arxiv_2602_17900.chiGroupSeq_bijective`: by contrast, sequential in-place 4-word chi
  is bijective.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib.Crypto

/-! ### 16-word state view (Section 4.1) -/

/-- View a 1024-bit `(Rate, Capacity)` state as 16 little-endian 64-bit words `S[0..15]`. -/
def stateToVec16 (s : State) : Fin 16 → Word :=
  let rw := bytesToWordsLE s.1
  let cw := bytesToWordsLE s.2
  fun i ↦ if h : i.val < 8 then rw ⟨i.val, h⟩ else cw ⟨i.val - 8, by omega⟩

/-- View 16 little-endian 64-bit words `S[0..15]` as a `(Rate, Capacity)` state. -/
def vec16ToState (v : Fin 16 → Word) : State :=
  (wordsToBytesLE (fun i ↦ v ⟨i.val, by omega⟩),
   wordsToBytesLE (fun i ↦ v ⟨i.val + 8, by omega⟩))

/-- Canonical equivalence between `State` and `Fin 16 → Word`. -/
def stateEquivVec16 : State ≃ (Fin 16 → Word) where
  toFun := stateToVec16
  invFun := vec16ToState
  left_inv s := by
    apply Prod.ext
    · have h1 : (fun i : Fin 8 ↦ stateToVec16 s ⟨i.val, by omega⟩) = bytesToWordsLE s.1 := by
        funext i
        simp only [stateToVec16, i.isLt, dite_true]
      simp only [vec16ToState, h1, wordsToBytesLE_bytesToWordsLE]
    · have h2 : (fun i : Fin 8 ↦ stateToVec16 s ⟨i.val + 8, by omega⟩) = bytesToWordsLE s.2 := by
        funext i
        simp only [stateToVec16]
        have h : ¬ (i.val + 8 < 8) := by omega
        simp only [h, dite_false]
        congr 1
      simp only [vec16ToState, h2, wordsToBytesLE_bytesToWordsLE]
  right_inv v := by
    funext i
    simp only [stateToVec16, vec16ToState, bytesToWordsLE_wordsToBytesLE]
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      dsimp
      omega

/-- Round-trip: `vec16ToState (stateToVec16 s) = s`. -/
@[simp] theorem vec16ToState_stateToVec16 (s : State) :
    vec16ToState (stateToVec16 s) = s :=
  stateEquivVec16.left_inv s

/-- Round-trip: `stateToVec16 (vec16ToState v) = v`. -/
@[simp] theorem stateToVec16_vec16ToState (v : Fin 16 → Word) :
    stateToVec16 (vec16ToState v) = v :=
  stateEquivVec16.right_inv v

/-! ### Round constants via SHAKE256 (Section 4.2) -/

/-- ASCII bytes of `"SymFrog-rc-v1"`. -/
def rcDomainBytes : List Byte :=
  [⟨0x53, by decide⟩, ⟨0x79, by decide⟩, ⟨0x6D, by decide⟩, ⟨0x46, by decide⟩,
   ⟨0x72, by decide⟩, ⟨0x6F, by decide⟩, ⟨0x67, by decide⟩, ⟨0x2D, by decide⟩,
   ⟨0x72, by decide⟩, ⟨0x63, by decide⟩, ⟨0x2D, by decide⟩, ⟨0x76, by decide⟩,
   ⟨0x31, by decide⟩]

/-- Little-endian 32-bit encoding `LE32(r)` of a natural number `r`. -/
def encodeLE32 (r : ℕ) : List Byte :=
  [⟨r % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(r / 256) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(r / 65536) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(r / 16777216) % 256, Nat.mod_lt _ (by decide)⟩]

/-- Round constant `RC[r] = SHAKE256("SymFrog-rc-v1" || LE32(r))[0..63]` (Section 4.2,
main.tex:103–107). -/
def symfrogRoundConstant (r : ℕ) : Capacity :=
  let bytes := Keccak.byteXof Keccak.shake256Layout (rcDomainBytes ++ encodeLE32 r) 64
  FixedBytes.ofListExact bytes (Keccak.length_byteXof _ _ _)

/-- Schedule of 24 round constants for `P1024-v2`. -/
def symfrogRoundConstants : Fin numRounds → Capacity :=
  fun r ↦ symfrogRoundConstant r.val

/-! ### Round layers (Section 4.3 & Appendix A.1) -/

/-- Layer 1 (`AddRoundConstants`): XOR `rc` into capacity words `S[8..15]`. -/
def addRoundConstants (rc : Capacity) (s : State) : State :=
  (s.1, fixedBytesXor s.2 rc)

/-- `addRoundConstants rc` is an involution on `State`. -/
@[simp] theorem addRoundConstants_involutive (rc : Capacity) (s : State) :
    addRoundConstants rc (addRoundConstants rc s) = s :=
  Prod.ext rfl (fixedBytesXor_cancel_right s.2 rc)

/-- Layer 1 (`AddRoundConstants`) is bijective. -/
theorem addRoundConstants_bijective (rc : Capacity) :
    Function.Bijective (addRoundConstants rc) :=
  Function.Involutive.bijective (addRoundConstants_involutive rc)

/-- Layer 2 (`Mixer`): for `i = 0..7`, `S[i] ← S[i] ⊕ S[i+8]`. -/
def mixer (s : State) : State :=
  (fixedBytesXor s.1 s.2, s.2)

/-- `mixer` is an involution on `State`. -/
@[simp] theorem mixer_involutive (s : State) : mixer (mixer s) = s :=
  Prod.ext (fixedBytesXor_cancel_right s.1 s.2) rfl

/-- Layer 2 (`Mixer`) is bijective. -/
theorem mixer_bijective : Function.Bijective mixer :=
  Function.Involutive.bijective mixer_involutive

/-- Parallel 4-word chi nonlinear step on `(a, b, c, d)` (Section 4.3, main.tex:120–127, and
Appendix A.1, main.tex:486–492). -/
def chiGroup (x : Word × Word × Word × Word) : Word × Word × Word × Word :=
  let (a, b, c, d) := x
  (a ^^^ (~~~b &&& c), b ^^^ (~~~c &&& d), c ^^^ (~~~d &&& a), d ^^^ (~~~a &&& b))

/-- Layer 3 (`Chi`): apply `chiGroup` to each 4-word group `(S[4g], S[4g+1], S[4g+2], S[4g+3])`. -/
def chiLayerVec (v : Fin 16 → Word) : Fin 16 → Word :=
  fun i ↦
    let g := i.val / 4
    let a := v ⟨4 * g, by omega⟩
    let b := v ⟨4 * g + 1, by omega⟩
    let c := v ⟨4 * g + 2, by omega⟩
    let d := v ⟨4 * g + 3, by omega⟩
    match i.val % 4 with
    | 0 => a ^^^ (~~~b &&& c)
    | 1 => b ^^^ (~~~c &&& d)
    | 2 => c ^^^ (~~~d &&& a)
    | _ => d ^^^ (~~~a &&& b)

/-- Layer 3 (`Chi`) on `State`. -/
def chiLayer (s : State) : State :=
  vec16ToState (chiLayerVec (stateToVec16 s))

/-- Layer 4, Phase A (`Kick` phase A, main.tex:130 & 495–497): for even `i`,
`S[i+1] ← S[i+1] ⊕ (S[i] * (S[i] | 1))`. -/
def kickPhaseAVec (v : Fin 16 → Word) : Fin 16 → Word :=
  fun i ↦
    if h : i.val % 2 = 0 then
      v i
    else
      let prev := v ⟨i.val - 1, by omega⟩
      v i ^^^ (prev * (prev ||| 1#64))

/-- `kickPhaseAVec` is an involution. -/
@[simp] theorem kickPhaseAVec_involutive (v : Fin 16 → Word) :
    kickPhaseAVec (kickPhaseAVec v) = v := by
  funext i
  by_cases h : i.val % 2 = 0
  · simp only [kickPhaseAVec, h, ↓reduceDIte]
  · have heven : (i.val - 1) % 2 = 0 := by omega
    simp only [kickPhaseAVec, h, heven, ↓reduceDIte, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]

/-- Layer 4, Phase B (`Kick` phase B, main.tex:130 & 498–501): for odd `i`,
`S[(i+1) mod 16] ← S[(i+1) mod 16] ⊕ ROTL_23(S[i] * ((S[i] | 1) ⊕ C))`. -/
def kickPhaseBVec (v : Fin 16 → Word) : Fin 16 → Word :=
  fun i ↦
    if h : i.val % 2 = 0 then
      let prev := v ⟨(i.val + 15) % 16, Nat.mod_lt _ (by decide)⟩
      let m := prev ||| 1#64
      let k := prev * (m ^^^ goldenConst)
      v i ^^^ k.rotateLeft 23
    else
      v i

/-- `kickPhaseBVec` is an involution. -/
@[simp] theorem kickPhaseBVec_involutive (v : Fin 16 → Word) :
    kickPhaseBVec (kickPhaseBVec v) = v := by
  funext i
  by_cases h : i.val % 2 = 0
  · have hodd : ¬ (((i.val + 15) % 16) % 2 = 0) := by omega
    simp only [kickPhaseBVec, h, hodd, ↓reduceDIte, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]
  · simp only [kickPhaseBVec, h, ↓reduceDIte]

/-- Layer 4 (`Kick`): Phase A followed by Phase B on `State`. -/
def kickLayer (s : State) : State :=
  vec16ToState (kickPhaseBVec (kickPhaseAVec (stateToVec16 s)))

/-- Layer 4 (`Kick`) is bijective on `State`. -/
theorem kickLayer_bijective : Function.Bijective kickLayer := by
  have hA : Function.Bijective kickPhaseAVec :=
    Function.Involutive.bijective kickPhaseAVec_involutive
  have hB : Function.Bijective kickPhaseBVec :=
    Function.Involutive.bijective kickPhaseBVec_involutive
  exact (stateEquivVec16.symm.bijective.comp (hB.comp hA)).comp stateEquivVec16.bijective

/-- 16-word P-box `π = [0, 13, 10, 7, 4, 1, 14, 11, 8, 5, 2, 15, 12, 9, 6, 3]`
(Section 4.3, main.tex:135). -/
def pbox (i : Fin 16) : Fin 16 :=
  ⟨(16 - (3 * i.val) % 16) % 16, Nat.mod_lt _ (by decide)⟩

/-- Inverse of `pbox`: `i ↦ (5 * i) mod 16`. -/
def pboxInv (i : Fin 16) : Fin 16 :=
  ⟨(5 * i.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- `pbox` matches the explicit 16-element table in main.tex:135. -/
theorem pbox_table :
    List.ofFn (fun i : Fin 16 ↦ (pbox i).val) =
      [0, 13, 10, 7, 4, 1, 14, 11, 8, 5, 2, 15, 12, 9, 6, 3] := by
  decide

private theorem pboxInv_pbox (i : Fin 16) : pboxInv (pbox i) = i := by
  fin_cases i <;> decide

private theorem pbox_pboxInv (i : Fin 16) : pbox (pboxInv i) = i := by
  fin_cases i <;> decide

/-- Word rotation amounts: 19 for even indices, 61 for odd indices (main.tex:133). -/
def roundRotAmount (i : Fin 16) : ℕ :=
  if i.val % 2 = 0 then 19 else 61

/-- Layer 5 (`Rotate and shuffle`): rotate each word by 19 (even) or 61 (odd), then permute via
`pbox` (`S'[i] = rot(S[π(i)])`). -/
def rotateAndShuffleVec (v : Fin 16 → Word) : Fin 16 → Word :=
  fun i ↦ (v (pbox i)).rotateLeft (roundRotAmount (pbox i))

/-- Inverse of `rotateAndShuffleVec`. -/
def rotateAndShuffleVecInv (v : Fin 16 → Word) : Fin 16 → Word :=
  fun i ↦ (v (pboxInv i)).rotateRight (roundRotAmount i)

private theorem rotateRight_rotateLeft_word (w : Word) (n : ℕ) :
    (w.rotateLeft n).rotateRight n = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and]
  split_ifs <;> try omega
  · have hlt : n % 64 + i < 64 := by omega
    simp only [hlt, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
  · congr 1
    omega

private theorem rotateLeft_rotateRight_word (w : Word) (n : ℕ) :
    (w.rotateRight n).rotateLeft n = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split_ifs <;> try omega
  · have hlt : 64 - n % 64 + i < 64 := by omega
    simp only [hlt, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
  · congr 1
    omega

/-- Layer 5 (`Rotate and shuffle`) on `State`. -/
def rotateAndShuffle (s : State) : State :=
  vec16ToState (rotateAndShuffleVec (stateToVec16 s))

/-- Layer 5 (`Rotate and shuffle`) is bijective on `State`. -/
theorem rotateAndShuffle_bijective : Function.Bijective rotateAndShuffle := by
  have hvec : Function.Bijective rotateAndShuffleVec :=
    Function.bijective_iff_has_inverse.mpr
      ⟨rotateAndShuffleVecInv,
       fun v ↦ by
         funext i
         simp only [rotateAndShuffleVecInv, rotateAndShuffleVec, pbox_pboxInv,
           rotateRight_rotateLeft_word],
       fun v ↦ by
         funext i
         simp only [rotateAndShuffleVecInv, rotateAndShuffleVec, pboxInv_pbox,
           rotateLeft_rotateRight_word]⟩
  exact (stateEquivVec16.symm.bijective.comp hvec).comp stateEquivVec16.bijective

/-- One round of `P1024-v2` with capacity round constant `rc` (Section 4.3). -/
def p1024v2Round (rc : Capacity) (s : State) : State :=
  rotateAndShuffle (kickLayer (chiLayer (mixer (addRoundConstants rc s))))

/-- Full 24-round `P1024-v2` function parameterized by an arbitrary round-constant schedule. -/
def p1024v2WithRC (rcs : Fin numRounds → Capacity) (s : State) : State :=
  (List.finRange numRounds).foldl (fun st r ↦ p1024v2Round (rcs r) st) s

/-- The specified 24-round `P1024-v2` function with SHAKE256-derived round constants. -/
def p1024v2 (s : State) : State :=
  p1024v2WithRC symfrogRoundConstants s

/-! ### Non-injectivity of parallel 4-word chi and `P1024-v2` (Formalization Note) -/

/-- Parallel 4-word chi is not injective: `(1, 0, 1, 0)` and `(0, 0, 0, 0)` both map to
`(0, 0, 0, 0)`. -/
theorem chiGroup_not_injective : ¬ Function.Injective chiGroup := by
  intro hinj
  have heq : chiGroup (1#64, 0#64, 1#64, 0#64) = chiGroup (0#64, 0#64, 0#64, 0#64) := by decide
  have h := hinj heq
  revert h
  decide

private def chiCollisionVec : Fin 16 → Word :=
  fun i ↦ if i.val = 0 ∨ i.val = 2 then 1#64 else 0#64

private def zeroVec : Fin 16 → Word :=
  fun _ ↦ 0#64

private theorem chiLayerVec_collision :
    chiLayerVec chiCollisionVec = chiLayerVec zeroVec := by
  funext i
  fin_cases i <;> decide

private theorem chiCollisionVec_ne_zeroVec : chiCollisionVec ≠ zeroVec := by
  intro h
  have h0 := congrFun h 0
  revert h0
  decide

/-- The parallel 4-word `chiLayer` on `State` is not injective. -/
theorem chiLayer_not_injective : ¬ Function.Injective chiLayer := by
  intro hinj
  have heq : chiLayer (vec16ToState chiCollisionVec) = chiLayer (vec16ToState zeroVec) := by
    simp only [chiLayer, stateToVec16_vec16ToState, chiLayerVec_collision]
  have hst := hinj heq
  exact chiCollisionVec_ne_zeroVec (stateEquivVec16.symm.injective hst)

/-- For every round constant `rc`, one round `p1024v2Round rc` is not injective. -/
theorem p1024v2Round_not_injective (rc : Capacity) :
    ¬ Function.Injective (p1024v2Round rc) := by
  intro hinj
  let u₁ : State := vec16ToState chiCollisionVec
  let u₂ : State := vec16ToState zeroVec
  let s₁ : State := addRoundConstants rc (mixer u₁)
  let s₂ : State := addRoundConstants rc (mixer u₂)
  have hchi : chiLayer u₁ = chiLayer u₂ := by
    simp only [u₁, u₂, chiLayer, stateToVec16_vec16ToState, chiLayerVec_collision]
  have hround : p1024v2Round rc s₁ = p1024v2Round rc s₂ := by
    simp only [p1024v2Round, s₁, s₂, addRoundConstants_involutive, mixer_involutive, hchi]
  have hs : s₁ = s₂ := hinj hround
  have hu : u₁ = u₂ := by
    have h1 := congrArg (fun s ↦ mixer (addRoundConstants rc s)) hs
    simpa only [s₁, s₂, addRoundConstants_involutive, mixer_involutive] using h1
  exact chiCollisionVec_ne_zeroVec (stateEquivVec16.symm.injective hu)

/-- For every 24-round constant schedule `rcs`, the 24-round iterate `p1024v2WithRC rcs` is not
injective (hence not a permutation on `State`). -/
theorem p1024v2WithRC_not_injective (rcs : Fin numRounds → Capacity) :
    ¬ Function.Injective (p1024v2WithRC rcs) := by
  intro hinj
  apply p1024v2Round_not_injective (rcs ⟨0, by decide⟩)
  intro s₁ s₂ h0
  apply hinj
  have hrange :
      List.finRange numRounds = ⟨0, by decide⟩ :: (List.finRange numRounds).tail := by
    decide
  rw [p1024v2WithRC, p1024v2WithRC, hrange, List.foldl_cons, List.foldl_cons, h0]

/-- In particular, the specified 24-round `P1024-v2` function (`main.tex:111–137`,
Appendix A.1:478–508) is not injective, and therefore not a permutation on `State`. -/
theorem p1024v2_not_injective : ¬ Function.Injective p1024v2 :=
  p1024v2WithRC_not_injective symfrogRoundConstants

/-- Sequential in-place 4-word chi variant (updating `x_0, x_1, x_2, x_3` in order rather than
from snapshots `a, b, c, d`), included for comparison with the parallel pseudocode in Appendix A.1.
-/
def chiGroupSeq (x : Word × Word × Word × Word) : Word × Word × Word × Word :=
  let (x0, x1, x2, x3) := x
  let y0 := x0 ^^^ (~~~x1 &&& x2)
  let y1 := x1 ^^^ (~~~x2 &&& x3)
  let y2 := x2 ^^^ (~~~x3 &&& y0)
  let y3 := x3 ^^^ (~~~y0 &&& y1)
  (y0, y1, y2, y3)

/-- Explicit inverse of sequential in-place 4-word chi. -/
def chiGroupSeqInv (y : Word × Word × Word × Word) : Word × Word × Word × Word :=
  let (y0, y1, y2, y3) := y
  let x3 := y3 ^^^ (~~~y0 &&& y1)
  let x2 := y2 ^^^ (~~~x3 &&& y0)
  let x1 := y1 ^^^ (~~~x2 &&& x3)
  let x0 := y0 ^^^ (~~~x1 &&& x2)
  (x0, x1, x2, x3)

/-- By contrast with parallel 4-word chi, sequential in-place 4-word chi is bijective. -/
theorem chiGroupSeq_bijective : Function.Bijective chiGroupSeq :=
  Function.bijective_iff_has_inverse.mpr
    ⟨chiGroupSeqInv,
     fun ⟨x0, x1, x2, x3⟩ ↦ by
       simp only [chiGroupSeq, chiGroupSeqInv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero],
     fun ⟨y0, y1, y2, y3⟩ ↦ by
       simp only [chiGroupSeq, chiGroupSeqInv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]⟩

end Papers.arxiv_2602_17900
