module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "FrogBard-512: Design
   and Experimental Evaluation of a Four-Voice Permutation-Based Hash Function",
   arXiv:2606.21779, https://arxiv.org/abs/2606.21779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21779.CroackBox
import Mathlib.Tactic.FinCases

/-!
# The FrogBard-512 2048-Bit Permutation

This module formalizes Section 4 and Appendix A of Victor Duarte Melo,
*FrogBard-512: Design and Experimental Evaluation of a Four-Voice Permutation-Based Hash Function*
(`arXiv:2606.21779`, `main.tex:244-308, 651-671`).

## Main definitions

* `Papers.arxiv_2606_21779.addRoundConst`: round-constant XOR layer `K_r` (`main.tex:302`).
* `subBytesWord`, `subBytesLayer`, `subBytesLayerInv`: byte-wise CroackBox substitution layer
  `S_r` and its exact inverse, parameterized by an arbitrary CroackBox schedule
  `sched : Fin 16 → Fin 4 → Fin 4` (with canonical schedules `defaultSBoxSchedule` and
  `rotatedSBoxSchedule`).
* `quarterRound`, `quarterRoundInv`: the 256-bit ARX quarter-round `Q_{r_0,r_1,r_2,r_3}` and its
  exact inverse (`§4.1`, `main.tex:246-262`).
* `baseRotations`, `mixVoice`, `mixLayer`, `mixLayerInv`: within-voice four-call ARX mixer `M_r`
  and its inverse (`§4.2`, `main.tex:264-277`).
* `braidA`, `braidB`, `braidLayer`, `braidLayerInv`: parity-dependent sequential cross-voice
  braid `B_r` and its reverse-order inverse (`§4.3`, `main.tex:279-299`).
* `lanePerm`, `lanePermLayer`, `lanePermLayerInv`: parity-dependent lane permutations `Π_r` from
  Appendix A Table 8 (`main.tex:651-671`) and their exact inverses.
* `round`, `roundInv`, `permPrefix`, `permPrefixInv`, `perm`, `permInv`: single round
  `R_r = Π_r ∘ B_r ∘ M_r ∘ S_r ∘ K_r`, reduced-round prefix `P_k = R_{k-1} ∘ ⋯ ∘ R_0`, full
  16-round permutation `P`, and their exact inverses (`§4.4`, `§8.4`).

## Main results

* `quarterRoundInv_quarterRound`, `quarterRound_quarterRoundInv`: exact two-sided inversion of the
  ARX quarter-round for all rotation tuples (`main.tex:254-262`).
* `mixLayerInv_mixLayer`, `braidLayerInv_braidLayer`, `lanePermLayerInv_lanePermLayer`,
  `lanePerm_eq_affine`: exact layer inversions and closed-form affine structure of Table 8.
* `round_bijective`, `permPrefixInv_permPrefix`, `permPrefix_permPrefixInv`, `perm_bijective`,
  `permBitsEquiv`: every round, every reduced-round prefix `P_k` (`k ≤ 16`), and the full
  16-round permutation `P` are exact bijections on `State` and on `{0, 1}^{2048}`
  (`main.tex:308, 454-456`).
-/

public section

namespace Papers.arxiv_2606_21779

open Cslib

/-! ### BitVec rotation inverse lemmas -/

private theorem word_rotateRight_rotateLeft (x : Word) (n : ℕ) :
    (x.rotateLeft n).rotateRight n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]
  by_cases h1 : i < 64 - n % 64
  · have h2 : ¬ (n % 64 + i < n % 64) := by omega
    have hlt : n % 64 + i < 64 := by omega
    have hsub : n % 64 + i - n % 64 = i := by omega
    simp [hi, h1, h2, hlt, hsub]
  · have h2 : i - (64 - n % 64) < n % 64 := by omega
    have heq : 64 - n % 64 + (i - (64 - n % 64)) = i := by omega
    simp [hi, h1, h2, heq]

private theorem word_rotateLeft_rotateRight (x : Word) (n : ℕ) :
    (x.rotateRight n).rotateLeft n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight]
  by_cases h1 : i < n % 64
  · have h2 : ¬ (64 - n % 64 + i < 64 - n % 64) := by omega
    have hlt : 64 - n % 64 + i < 64 := by omega
    have hsub : 64 - n % 64 + i - (64 - n % 64) = i := by omega
    simp [hi, h1, h2, hlt, hsub]
  · have h2 : i - n % 64 < 64 - n % 64 := by omega
    have heq : n % 64 + (i - n % 64) = i := by omega
    simp [hi, h1, h2, heq]

/-! ### 1. Round-constant XOR layer `K_r` (`§4.4`, `main.tex:302`) -/

/-- Round-constant injection layer `K_r`: XORs `rc r v l` into each word `(v, l)`. -/
@[expose] def addRoundConst (rc : RoundConstants) (r : Fin 16) (V : State) : State :=
  fun v l ↦ V v l ^^^ rc r v l

@[simp]
theorem addRoundConst_involutive (rc : RoundConstants) (r : Fin 16) (V : State) :
    addRoundConst rc r (addRoundConst rc r V) = V := by
  funext v l
  simp [addRoundConst, BitVec.xor_assoc]

/-- `K_r` as an explicit bijection on `State`. -/
def addRoundConstEquiv (rc : RoundConstants) (r : Fin 16) : State ≃ State where
  toFun := addRoundConst rc r
  invFun := addRoundConst rc r
  left_inv := addRoundConst_involutive rc r
  right_inv := addRoundConst_involutive rc r

/-! ### 2. CroackBox substitution layer `S_r` (`§3.3, §4.4`, `main.tex:203, 302`) -/

/-- Apply a byte substitution `s : Byte → Byte` independently to each of the 8 bytes of a word. -/
@[expose] def subBytesWord (s : Byte → Byte) (w : Word) : Word :=
  le64 fun i ↦ s (toLe64Bytes w i)

/-- Canonical round-independent voice schedule `sched r v = v` (`S_v` on voice `v`). -/
@[expose] def defaultSBoxSchedule : Fin 16 → Fin 4 → Fin 4 :=
  fun _ v ↦ v

/-- Round-rotated voice schedule `sched r v = (v + r) mod 4`. -/
@[expose] def rotatedSBoxSchedule : Fin 16 → Fin 4 → Fin 4 :=
  fun r v ↦ ⟨(v.val + r.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Substitution layer `S_r`: applies `croackBox (sched r v)` to every byte of voice `v`. -/
@[expose] def subBytesLayer (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16) (V : State) : State :=
  fun v l ↦ subBytesWord (croackBox (sched r v)) (V v l)

/-- Exact inverse of `subBytesLayer`. -/
@[expose] def subBytesLayerInv (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16) (V : State) : State :=
  fun v l ↦ subBytesWord (croackBoxInv (sched r v)) (V v l)

@[simp]
theorem subBytesWord_croackBoxInv_croackBox (j : Fin 4) (w : Word) :
    subBytesWord (croackBoxInv j) (subBytesWord (croackBox j) w) = w := by
  simp [subBytesWord, toLe64Bytes_le64, croackBoxInv_croackBox, le64_toLe64Bytes]

@[simp]
theorem subBytesWord_croackBox_croackBoxInv (j : Fin 4) (w : Word) :
    subBytesWord (croackBox j) (subBytesWord (croackBoxInv j) w) = w := by
  simp [subBytesWord, toLe64Bytes_le64, croackBox_croackBoxInv, le64_toLe64Bytes]

@[simp]
theorem subBytesLayerInv_subBytesLayer (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16) (V : State) :
    subBytesLayerInv sched r (subBytesLayer sched r V) = V := by
  funext v l
  exact subBytesWord_croackBoxInv_croackBox (sched r v) (V v l)

@[simp]
theorem subBytesLayer_subBytesLayerInv (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16) (V : State) :
    subBytesLayer sched r (subBytesLayerInv sched r V) = V := by
  funext v l
  exact subBytesWord_croackBox_croackBoxInv (sched r v) (V v l)

/-- `S_r` as an explicit bijection on `State`. -/
def subBytesLayerEquiv (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16) : State ≃ State where
  toFun := subBytesLayer sched r
  invFun := subBytesLayerInv sched r
  left_inv := subBytesLayerInv_subBytesLayer sched r
  right_inv := subBytesLayer_subBytesLayerInv sched r

/-! ### 3. ARX quarter-round (`§4.1`, `main.tex:246-262`) -/

/-- The 256-bit ARX quarter-round `Q_{r₀,r₁,r₂,r₃}` (`§4.1`, `main.tex:247-253`). -/
@[expose] def quarterRound (r0 r1 r2 r3 : ℕ) (x : Word × Word × Word × Word) :
    Word × Word × Word × Word :=
  let (a, b, c, d) := x
  let a1 := a + b
  let d1 := (d ^^^ a1).rotateLeft r0
  let c1 := c + d1
  let b1 := (b ^^^ c1).rotateLeft r1
  let a2 := a1 + b1
  let d2 := (d1 ^^^ a2).rotateLeft r2
  let c2 := c1 + d2
  let b2 := (b1 ^^^ c2).rotateLeft r3
  (a2, b2, c2, d2)

/-- Exact inverse of the 256-bit ARX quarter-round (`§4.1`, `main.tex:256-262`). -/
@[expose] def quarterRoundInv (r0 r1 r2 r3 : ℕ) (x : Word × Word × Word × Word) :
    Word × Word × Word × Word :=
  let (a, b, c, d) := x
  let b1 := b.rotateRight r3 ^^^ c
  let c1 := c - d
  let d1 := d.rotateRight r2 ^^^ a
  let a1 := a - b1
  let b0 := b1.rotateRight r1 ^^^ c1
  let c0 := c1 - d1
  let d0 := d1.rotateRight r0 ^^^ a1
  let a0 := a1 - b0
  (a0, b0, c0, d0)

/-- Left inverse of the ARX quarter-round for all rotation amounts (`main.tex:254-262`). -/
@[simp]
theorem quarterRoundInv_quarterRound (r0 r1 r2 r3 : ℕ) (x : Word × Word × Word × Word) :
    quarterRoundInv r0 r1 r2 r3 (quarterRound r0 r1 r2 r3 x) = x := by
  rcases x with ⟨a, b, c, d⟩
  simp only [quarterRound, quarterRoundInv, word_rotateRight_rotateLeft, BitVec.xor_assoc,
    BitVec.xor_self, BitVec.xor_zero, BitVec.add_sub_cancel]

/-- Right inverse of the ARX quarter-round for all rotation amounts (`main.tex:254-262`). -/
@[simp]
theorem quarterRound_quarterRoundInv (r0 r1 r2 r3 : ℕ) (x : Word × Word × Word × Word) :
    quarterRound r0 r1 r2 r3 (quarterRoundInv r0 r1 r2 r3 x) = x := by
  rcases x with ⟨a, b, c, d⟩
  simp only [quarterRound, quarterRoundInv, BitVec.sub_add_cancel, BitVec.xor_assoc,
    BitVec.xor_self, BitVec.xor_zero, word_rotateLeft_rotateRight]

/-- The ARX quarter-round is a bijection on `Word⁴` for every rotation tuple (`main.tex:254`). -/
def quarterRoundEquiv (r0 r1 r2 r3 : ℕ) :
    (Word × Word × Word × Word) ≃ (Word × Word × Word × Word) where
  toFun := quarterRound r0 r1 r2 r3
  invFun := quarterRoundInv r0 r1 r2 r3
  left_inv := quarterRoundInv_quarterRound r0 r1 r2 r3
  right_inv := quarterRound_quarterRoundInv r0 r1 r2 r3

/-! ### 4. Within-voice ARX mixer `M_r` (`§4.2`, `main.tex:264-277`) -/

/-- The four base rotation tuples `R₀, R₁, R₂, R₃` (`§4.2`, `main.tex:267-268`). -/
@[expose] def baseRotations : Fin 4 → ℕ × ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (17, 29, 41, 53)
  | ⟨1, _⟩ => (23, 31, 47, 59)
  | ⟨2, _⟩ => (11, 37, 43, 57)
  | ⟨3, _⟩ => (19, 27, 45, 61)

/-- Apply a 4-word map `f` in-place to four lane positions `(i0, i1, i2, i3)` of a voice. -/
@[expose] def applyQuartet (i0 i1 i2 i3 : Fin 8)
    (f : Word × Word × Word × Word → Word × Word × Word × Word) (X : Voice) : Voice :=
  let (a, b, c, d) := f (X i0, X i1, X i2, X i3)
  fun k ↦
    if k = i0 then a
    else if k = i1 then b
    else if k = i2 then c
    else if k = i3 then d
    else X k

private theorem applyQuartet_inv {i0 i1 i2 i3 : Fin 8}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (f g : Word × Word × Word × Word → Word × Word × Word × Word)
    (hfg : ∀ x, g (f x) = x) (X : Voice) :
    applyQuartet i0 i1 i2 i3 g (applyQuartet i0 i1 i2 i3 f X) = X := by
  set Y := applyQuartet i0 i1 i2 i3 f X with hY
  have hread : (Y i0, Y i1, Y i2, Y i3) = f (X i0, X i1, X i2, X i3) := by
    rw [hY]
    simp only [applyQuartet, ↓reduceIte, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm,
      h23.symm]
  funext k
  unfold applyQuartet
  rw [hread, hfg]
  by_cases hk0 : k = i0
  · subst hk0; simp
  · by_cases hk1 : k = i1
    · subst hk1; simp [hk0]
    · by_cases hk2 : k = i2
      · subst hk2; simp [hk0, hk1]
      · by_cases hk3 : k = i3
        · subst hk3; simp [hk0, hk1, hk2]
        · simp [hk0, hk1, hk2, hk3, hY, applyQuartet]

/-- Within-voice ARX mixer for voice `v` in round `r` (`§4.2`, `main.tex:270-277`). -/
@[expose] def mixVoice (r : Fin 16) (v : Fin 4) (X : Voice) : Voice :=
  let (ρ0, ρ1, ρ2, ρ3) := baseRotations ⟨(v.val + r.val) % 4, Nat.mod_lt _ (by decide)⟩
  let X1 := applyQuartet 0 1 2 3 (quarterRound ρ0 ρ1 ρ2 ρ3) X
  let X2 := applyQuartet 4 5 6 7 (quarterRound ρ1 ρ2 ρ3 ρ0) X1
  let X3 := applyQuartet 0 5 2 7 (quarterRound ρ2 ρ3 ρ0 ρ1) X2
  applyQuartet 4 1 6 3 (quarterRound ρ3 ρ0 ρ1 ρ2) X3

/-- Exact inverse of `mixVoice r v`. -/
@[expose] def mixVoiceInv (r : Fin 16) (v : Fin 4) (X : Voice) : Voice :=
  let (ρ0, ρ1, ρ2, ρ3) := baseRotations ⟨(v.val + r.val) % 4, Nat.mod_lt _ (by decide)⟩
  let X3 := applyQuartet 4 1 6 3 (quarterRoundInv ρ3 ρ0 ρ1 ρ2) X
  let X2 := applyQuartet 0 5 2 7 (quarterRoundInv ρ2 ρ3 ρ0 ρ1) X3
  let X1 := applyQuartet 4 5 6 7 (quarterRoundInv ρ1 ρ2 ρ3 ρ0) X2
  applyQuartet 0 1 2 3 (quarterRoundInv ρ0 ρ1 ρ2 ρ3) X1

@[simp]
theorem mixVoiceInv_mixVoice (r : Fin 16) (v : Fin 4) (X : Voice) :
    mixVoiceInv r v (mixVoice r v X) = X := by
  unfold mixVoice mixVoiceInv
  set rot := baseRotations ⟨(v.val + r.val) % 4, Nat.mod_lt _ (by decide)⟩
  rcases rot with ⟨ρ0, ρ1, ρ2, ρ3⟩
  dsimp only
  rw [applyQuartet_inv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ (quarterRoundInv_quarterRound ρ3 ρ0 ρ1 ρ2)]
  rw [applyQuartet_inv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ (quarterRoundInv_quarterRound ρ2 ρ3 ρ0 ρ1)]
  rw [applyQuartet_inv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ (quarterRoundInv_quarterRound ρ1 ρ2 ρ3 ρ0)]
  exact applyQuartet_inv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ _ (quarterRoundInv_quarterRound ρ0 ρ1 ρ2 ρ3) X

@[simp]
theorem mixVoice_mixVoiceInv (r : Fin 16) (v : Fin 4) (X : Voice) :
    mixVoice r v (mixVoiceInv r v X) = X := by
  unfold mixVoice mixVoiceInv
  set rot := baseRotations ⟨(v.val + r.val) % 4, Nat.mod_lt _ (by decide)⟩
  rcases rot with ⟨ρ0, ρ1, ρ2, ρ3⟩
  dsimp only
  rw [applyQuartet_inv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ (quarterRound_quarterRoundInv ρ0 ρ1 ρ2 ρ3)]
  rw [applyQuartet_inv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ (quarterRound_quarterRoundInv ρ1 ρ2 ρ3 ρ0)]
  rw [applyQuartet_inv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ (quarterRound_quarterRoundInv ρ2 ρ3 ρ0 ρ1)]
  exact applyQuartet_inv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ _ (quarterRound_quarterRoundInv ρ3 ρ0 ρ1 ρ2) X

/-- Full within-voice ARX layer `M_r` (`§4.2, §4.4`, `main.tex:270, 302`). -/
@[expose] def mixLayer (r : Fin 16) (V : State) : State :=
  fun v ↦ mixVoice r v (V v)

/-- Exact inverse of `mixLayer r`. -/
@[expose] def mixLayerInv (r : Fin 16) (V : State) : State :=
  fun v ↦ mixVoiceInv r v (V v)

@[simp]
theorem mixLayerInv_mixLayer (r : Fin 16) (V : State) :
    mixLayerInv r (mixLayer r V) = V := by
  funext v
  exact mixVoiceInv_mixVoice r v (V v)

@[simp]
theorem mixLayer_mixLayerInv (r : Fin 16) (V : State) :
    mixLayer r (mixLayerInv r V) = V := by
  funext v
  exact mixVoice_mixVoiceInv r v (V v)

/-- `M_r` as an explicit bijection on `State`. -/
def mixLayerEquiv (r : Fin 16) : State ≃ State where
  toFun := mixLayer r
  invFun := mixLayerInv r
  left_inv := mixLayerInv_mixLayer r
  right_inv := mixLayer_mixLayerInv r

/-! ### 5. Cross-voice braid `B_r` (`§4.3`, `main.tex:279-299`) -/

/-- Cross-voice braid rotation constants `A = (7, 13, 19, 29, 37, 43, 53, 61)` (`main.tex:282`). -/
@[expose] def braidA : Fin 8 → ℕ :=
  ![7, 13, 19, 29, 37, 43, 53, 61]

/-- Cross-voice braid rotation constants `B = (11, 17, 23, 31, 41, 47, 55, 59)` (`main.tex:283`). -/
@[expose] def braidB : Fin 8 → ℕ :=
  ![11, 17, 23, 31, 41, 47, 55, 59]

/-- Lane index addition modulo 8 (`main.tex:285`). -/
@[expose] def laneShift (i : Fin 8) (k : ℕ) : Fin 8 :=
  ⟨(i.val + k) % 8, Nat.mod_lt _ (by decide)⟩

/-- Update a single word `(v, l)` of the state. -/
@[expose] def updateLane (V : State) (v : Fin 4) (l : Fin 8) (w : Word) : State :=
  fun v' l' ↦ if v' = v ∧ l' = l then w else V v' l'

/-- Lane evaluation of `updateLane`. -/
theorem updateLane_apply (V : State) (v : Fin 4) (l : Fin 8) (w : Word) (v' : Fin 4) (l' : Fin 8) :
    updateLane V v l w v' l' = if v' = v ∧ l' = l then w else V v' l' := rfl

/-- Cross-voice modular addition update `V[vd, ld] ← V[vd, ld] ⊞ ROTL_rot(V[vs, ls])`. -/
@[expose] def addLane (vd : Fin 4) (ld : Fin 8) (vs : Fin 4) (ls : Fin 8) (rot : ℕ)
    (V : State) : State :=
  updateLane V vd ld (V vd ld + (V vs ls).rotateLeft rot)

/-- Inverse cross-voice modular subtraction `V[vd, ld] ← V[vd, ld] ⊟ ROTL_rot(V[vs, ls])`. -/
@[expose] def subLane (vd : Fin 4) (ld : Fin 8) (vs : Fin 4) (ls : Fin 8) (rot : ℕ)
    (V : State) : State :=
  updateLane V vd ld (V vd ld - (V vs ls).rotateLeft rot)

/-- Cross-voice XOR update `V[vd, ld] ← V[vd, ld] ⊕ ROTL_rot(V[vs, ls])`. -/
@[expose] def xorLane (vd : Fin 4) (ld : Fin 8) (vs : Fin 4) (ls : Fin 8) (rot : ℕ)
    (V : State) : State :=
  updateLane V vd ld (V vd ld ^^^ (V vs ls).rotateLeft rot)

private theorem subLane_addLane {vd vs : Fin 4} (hne : vd ≠ vs) (ld ls : Fin 8) (rot : ℕ)
    (V : State) :
    subLane vd ld vs ls rot (addLane vd ld vs ls rot V) = V := by
  funext v' l'
  simp only [subLane, addLane, updateLane, hne.symm, false_and, ↓reduceIte, true_and]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact BitVec.add_sub_cancel _ _
  · rfl

private theorem addLane_subLane {vd vs : Fin 4} (hne : vd ≠ vs) (ld ls : Fin 8) (rot : ℕ)
    (V : State) :
    addLane vd ld vs ls rot (subLane vd ld vs ls rot V) = V := by
  funext v' l'
  simp only [subLane, addLane, updateLane, hne.symm, false_and, ↓reduceIte, true_and]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact BitVec.sub_add_cancel _ _
  · rfl

private theorem xorLane_xorLane {vd vs : Fin 4} (hne : vd ≠ vs) (ld ls : Fin 8) (rot : ℕ)
    (V : State) :
    xorLane vd ld vs ls rot (xorLane vd ld vs ls rot V) = V := by
  funext v' l'
  simp only [xorLane, updateLane, hne.symm, false_and, ↓reduceIte, true_and]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp [BitVec.xor_assoc]
  · rfl

/-- One sequential index step `i` of the even-round cross-voice braid (`main.tex:286-291`). -/
@[expose] def braidEvenStep (V : State) (i : Fin 8) : State :=
  let V1 := addLane 0 i 1 (laneShift i 1) (braidA i) V
  let V2 := xorLane 2 i 0 (laneShift i 3) (braidB i) V1
  let V3 := addLane 3 i 2 (laneShift i 5) (braidA (laneShift i 2)) V2
  xorLane 1 i 3 (laneShift i 7) (braidB (laneShift i 4)) V3

/-- Exact inverse of `braidEvenStep` (`main.tex:299`). -/
@[expose] def braidEvenStepInv (V : State) (i : Fin 8) : State :=
  let V3 := xorLane 1 i 3 (laneShift i 7) (braidB (laneShift i 4)) V
  let V2 := subLane 3 i 2 (laneShift i 5) (braidA (laneShift i 2)) V3
  let V1 := xorLane 2 i 0 (laneShift i 3) (braidB i) V2
  subLane 0 i 1 (laneShift i 1) (braidA i) V1

/-- One sequential index step `i` of the odd-round cross-voice braid (`main.tex:293-298`). -/
@[expose] def braidOddStep (V : State) (i : Fin 8) : State :=
  let V1 := addLane 3 i 2 (laneShift i 2) (braidB i) V
  let V2 := xorLane 1 i 3 (laneShift i 4) (braidA i) V1
  let V3 := addLane 0 i 1 (laneShift i 6) (braidB (laneShift i 3)) V2
  xorLane 2 i 0 (laneShift i 1) (braidA (laneShift i 5)) V3

/-- Exact inverse of `braidOddStep` (`main.tex:299`). -/
@[expose] def braidOddStepInv (V : State) (i : Fin 8) : State :=
  let V3 := xorLane 2 i 0 (laneShift i 1) (braidA (laneShift i 5)) V
  let V2 := subLane 0 i 1 (laneShift i 6) (braidB (laneShift i 3)) V3
  let V1 := xorLane 1 i 3 (laneShift i 4) (braidA i) V2
  subLane 3 i 2 (laneShift i 2) (braidB i) V1

private theorem braidEvenStepInv_braidEvenStep (V : State) (i : Fin 8) :
    braidEvenStepInv (braidEvenStep V i) i = V := by
  unfold braidEvenStep braidEvenStepInv
  dsimp only
  rw [xorLane_xorLane (by decide), subLane_addLane (by decide),
    xorLane_xorLane (by decide), subLane_addLane (by decide)]

private theorem braidEvenStep_braidEvenStepInv (V : State) (i : Fin 8) :
    braidEvenStep (braidEvenStepInv V i) i = V := by
  unfold braidEvenStep braidEvenStepInv
  dsimp only
  rw [addLane_subLane (by decide), xorLane_xorLane (by decide),
    addLane_subLane (by decide), xorLane_xorLane (by decide)]

private theorem braidOddStepInv_braidOddStep (V : State) (i : Fin 8) :
    braidOddStepInv (braidOddStep V i) i = V := by
  unfold braidOddStep braidOddStepInv
  dsimp only
  rw [xorLane_xorLane (by decide), subLane_addLane (by decide),
    xorLane_xorLane (by decide), subLane_addLane (by decide)]

private theorem braidOddStep_braidOddStepInv (V : State) (i : Fin 8) :
    braidOddStep (braidOddStepInv V i) i = V := by
  unfold braidOddStep braidOddStepInv
  dsimp only
  rw [addLane_subLane (by decide), xorLane_xorLane (by decide),
    addLane_subLane (by decide), xorLane_xorLane (by decide)]

private theorem foldl_reverse_inv {α β : Type*} (f g : β → α → β)
    (hfg : ∀ b a, g (f b a) a = b) (xs : List α) (b : β) :
    xs.reverse.foldl g (xs.foldl f b) = b := by
  induction xs generalizing b with
  | nil => rfl
  | cons a tl ih =>
    simp [List.reverse_cons, List.foldl_append, ih, hfg]

/-- Cross-voice braid layer `B_r` (`§4.3`, `main.tex:285-298`), stepping `i = 0, ..., 7`. -/
@[expose] def braidLayer (r : Fin 16) (V : State) : State :=
  if r.val % 2 = 0 then
    (List.finRange 8).foldl braidEvenStep V
  else
    (List.finRange 8).foldl braidOddStep V

/-- Exact inverse of `braidLayer r`, stepping `i = 7, ..., 0` (`main.tex:299`). -/
@[expose] def braidLayerInv (r : Fin 16) (V : State) : State :=
  if r.val % 2 = 0 then
    (List.finRange 8).reverse.foldl braidEvenStepInv V
  else
    (List.finRange 8).reverse.foldl braidOddStepInv V

@[simp]
theorem braidLayerInv_braidLayer (r : Fin 16) (V : State) :
    braidLayerInv r (braidLayer r V) = V := by
  unfold braidLayer braidLayerInv
  split_ifs
  · exact foldl_reverse_inv braidEvenStep braidEvenStepInv
      braidEvenStepInv_braidEvenStep (List.finRange 8) V
  · exact foldl_reverse_inv braidOddStep braidOddStepInv
      braidOddStepInv_braidOddStep (List.finRange 8) V

@[simp]
theorem braidLayer_braidLayerInv (r : Fin 16) (V : State) :
    braidLayer r (braidLayerInv r V) = V := by
  unfold braidLayer braidLayerInv
  split_ifs
  · have h := foldl_reverse_inv braidEvenStepInv braidEvenStep
      braidEvenStep_braidEvenStepInv (List.finRange 8).reverse V
    simpa only [List.reverse_reverse] using h
  · have h := foldl_reverse_inv braidOddStepInv braidOddStep
      braidOddStep_braidOddStepInv (List.finRange 8).reverse V
    simpa only [List.reverse_reverse] using h

/-- `B_r` as an explicit bijection on `State`. -/
def braidLayerEquiv (r : Fin 16) : State ≃ State where
  toFun := braidLayer r
  invFun := braidLayerInv r
  left_inv := braidLayerInv_braidLayer r
  right_inv := braidLayer_braidLayerInv r

/-! ### 6. Parity-dependent lane permutations `Π_r` (`§4.4, App. A`, `main.tex:651-671`) -/

/-- Exact parity-dependent lane permutations `π_{r,v}` from Appendix A Table 8
(`main.tex:655-671`), indexed by `isEven : Bool` and voice `v : Fin 4`. -/
@[expose] def lanePerm : Bool → Fin 4 → Equiv.Perm (Fin 8)
  | true, ⟨0, _⟩ => ⟨![0, 3, 6, 1, 4, 7, 2, 5], ![0, 3, 6, 1, 4, 7, 2, 5], by decide, by decide⟩
  | true, ⟨1, _⟩ => ⟨![5, 0, 3, 6, 1, 4, 7, 2], ![1, 4, 7, 2, 5, 0, 3, 6], by decide, by decide⟩
  | true, ⟨2, _⟩ => ⟨![2, 5, 0, 3, 6, 1, 4, 7], ![2, 5, 0, 3, 6, 1, 4, 7], by decide, by decide⟩
  | true, ⟨3, _⟩ => ⟨![7, 2, 5, 0, 3, 6, 1, 4], ![3, 6, 1, 4, 7, 2, 5, 0], by decide, by decide⟩
  | false, ⟨0, _⟩ => ⟨![1, 6, 3, 0, 5, 2, 7, 4], ![3, 0, 5, 2, 7, 4, 1, 6], by decide, by decide⟩
  | false, ⟨1, _⟩ => ⟨![4, 1, 6, 3, 0, 5, 2, 7], ![4, 1, 6, 3, 0, 5, 2, 7], by decide, by decide⟩
  | false, ⟨2, _⟩ => ⟨![7, 4, 1, 6, 3, 0, 5, 2], ![5, 2, 7, 4, 1, 6, 3, 0], by decide, by decide⟩
  | false, ⟨3, _⟩ => ⟨![2, 7, 4, 1, 6, 3, 0, 5], ![6, 3, 0, 5, 2, 7, 4, 1], by decide, by decide⟩

/-- Every Table 8 lane permutation has the affine closed form `j ↦ (3·j + 5·v) mod 8` (even)
or `j ↦ (5·j + 3·v + 1) mod 8` (odd). -/
theorem lanePerm_eq_affine (isEven : Bool) (v : Fin 4) (j : Fin 8) :
    (lanePerm isEven v j).val =
      if isEven then (3 * j.val + 5 * v.val) % 8 else (5 * j.val + 3 * v.val + 1) % 8 := by
  cases isEven <;> fin_cases v <;> fin_cases j <;> decide

/-- Lane permutation layer `Π_r`: output lane `j` receives input lane `π_{r,v}[j]`
(`main.tex:652`). -/
@[expose] def lanePermLayer (r : Fin 16) (V : State) : State :=
  fun v j ↦ V v (lanePerm (r.val % 2 == 0) v j)

/-- Exact inverse of `lanePermLayer r`. -/
@[expose] def lanePermLayerInv (r : Fin 16) (V : State) : State :=
  fun v j ↦ V v ((lanePerm (r.val % 2 == 0) v).symm j)

@[simp]
theorem lanePermLayerInv_lanePermLayer (r : Fin 16) (V : State) :
    lanePermLayerInv r (lanePermLayer r V) = V := by
  funext v j
  simp [lanePermLayerInv, lanePermLayer]

@[simp]
theorem lanePermLayer_lanePermLayerInv (r : Fin 16) (V : State) :
    lanePermLayer r (lanePermLayerInv r V) = V := by
  funext v j
  simp [lanePermLayerInv, lanePermLayer]

/-- `Π_r` as an explicit bijection on `State`. -/
def lanePermLayerEquiv (r : Fin 16) : State ≃ State where
  toFun := lanePermLayer r
  invFun := lanePermLayerInv r
  left_inv := lanePermLayerInv_lanePermLayer r
  right_inv := lanePermLayer_lanePermLayerInv r

/-! ### 7. Full round `R_r`, reduced-round prefix `P_k`, and 16-round permutation `P` -/

/-- One full FrogBard-512 round `R_r = Π_r ∘ B_r ∘ M_r ∘ S_r ∘ K_r` (`§4.4`, `main.tex:304`). -/
@[expose] def round (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16)
    (V : State) : State :=
  lanePermLayer r (braidLayer r (mixLayer r (subBytesLayer sched r (addRoundConst rc r V))))

/-- Exact inverse of one FrogBard-512 round `R_r⁻¹`. -/
@[expose] def roundInv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16)
    (V : State) : State :=
  addRoundConst rc r
    (subBytesLayerInv sched r (mixLayerInv r (braidLayerInv r (lanePermLayerInv r V))))

@[simp]
theorem roundInv_round (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16)
    (V : State) :
    roundInv rc sched r (round rc sched r V) = V := by
  simp [round, roundInv]

@[simp]
theorem round_roundInv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16)
    (V : State) :
    round rc sched r (roundInv rc sched r V) = V := by
  simp [round, roundInv]

/-- Every FrogBard-512 round `R_r` is an explicit bijection on `State` (`main.tex:308`). -/
def roundEquiv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16) :
    State ≃ State where
  toFun := round rc sched r
  invFun := roundInv rc sched r
  left_inv := roundInv_round rc sched r
  right_inv := round_roundInv rc sched r

/-- Every FrogBard-512 round `R_r` is bijective (`main.tex:308`). -/
theorem round_bijective (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16) :
    Function.Bijective (round rc sched r) :=
  (roundEquiv rc sched r).bijective

/-- Reduced-round prefix `P_k = R_{k-1} ∘ ⋯ ∘ R_0` for `0 ≤ k ≤ 16` (`§8.4`, `main.tex:454`). -/
@[expose] def permPrefix (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) :
    (k : ℕ) → k ≤ 16 → State → State
  | 0, _, V => V
  | k + 1, hk, V => round rc sched ⟨k, by omega⟩ (permPrefix rc sched k (by omega) V)

/-- Exact inverse `P_k⁻¹ = R_0⁻¹ ∘ ⋯ ∘ R_{k-1}⁻¹` of the reduced-round prefix (`main.tex:454`). -/
@[expose] def permPrefixInv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) :
    (k : ℕ) → k ≤ 16 → State → State
  | 0, _, V => V
  | k + 1, hk, V => permPrefixInv rc sched k (by omega) (roundInv rc sched ⟨k, by omega⟩ V)

/-- Exact reduced-round left inversion `P_k⁻¹(P_k(V)) = V` for all `k ≤ 16` and all 2048-bit
states (`§8.4`, `main.tex:454-456`). -/
@[simp]
theorem permPrefixInv_permPrefix (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4)
    (k : ℕ) (hk : k ≤ 16) (V : State) :
    permPrefixInv rc sched k hk (permPrefix rc sched k hk V) = V := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [permPrefix, permPrefixInv, roundInv_round]
    exact ih (by omega)

/-- Exact reduced-round right inversion `P_k(P_k⁻¹(V)) = V` for all `k ≤ 16`. -/
@[simp]
theorem permPrefix_permPrefixInv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4)
    (k : ℕ) (hk : k ≤ 16) (V : State) :
    permPrefix rc sched k hk (permPrefixInv rc sched k hk V) = V := by
  induction k generalizing V with
  | zero => rfl
  | succ k ih =>
    simp only [permPrefix, permPrefixInv]
    rw [ih (by omega), round_roundInv]

/-- Reduced-round prefix `P_k` as an explicit bijection on `State`. -/
def permPrefixEquiv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4)
    (k : ℕ) (hk : k ≤ 16) : State ≃ State where
  toFun := permPrefix rc sched k hk
  invFun := permPrefixInv rc sched k hk
  left_inv := permPrefixInv_permPrefix rc sched k hk
  right_inv := permPrefix_permPrefixInv rc sched k hk

/-- Every reduced-round prefix `P_k` (`k ≤ 16`) is bijective. -/
theorem permPrefix_bijective (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4)
    (k : ℕ) (hk : k ≤ 16) :
    Function.Bijective (permPrefix rc sched k hk) :=
  (permPrefixEquiv rc sched k hk).bijective

/-- The full 16-round FrogBard-512 permutation `P = R₁₅ ∘ ⋯ ∘ R₀` (`§4.4`, `main.tex:306`). -/
@[expose] def perm (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (V : State) : State :=
  permPrefix rc sched 16 le_rfl V

/-- Exact inverse `P⁻¹` of the full 16-round FrogBard-512 permutation. -/
@[expose] def permInv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (V : State) : State :=
  permPrefixInv rc sched 16 le_rfl V

@[simp]
theorem permInv_perm (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (V : State) :
    permInv rc sched (perm rc sched V) = V :=
  permPrefixInv_permPrefix rc sched 16 le_rfl V

@[simp]
theorem perm_permInv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (V : State) :
    perm rc sched (permInv rc sched V) = V :=
  permPrefix_permPrefixInv rc sched 16 le_rfl V

/-- The full 16-round permutation `P` as an explicit bijection on `State` (`main.tex:308`). -/
def permEquiv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) : State ≃ State where
  toFun := perm rc sched
  invFun := permInv rc sched
  left_inv := permInv_perm rc sched
  right_inv := perm_permInv rc sched

/-- The full 16-round permutation `P` is bijective on `State` (`main.tex:308`). -/
theorem perm_bijective (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) :
    Function.Bijective (perm rc sched) :=
  (permEquiv rc sched).bijective

/-- The full 16-round permutation `P` induces an explicit bijection on `{0, 1}^{2048}`
(`main.tex:308`). -/
def permBitsEquiv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) :
    BitString 2048 ≃ BitString 2048 :=
  stateEquivBits.symm.trans ((permEquiv rc sched).trans stateEquivBits)

/-- Every round `R_r` induces an explicit bijection on `{0, 1}^{2048}` (`main.tex:308`). -/
def roundBitsEquiv (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4) (r : Fin 16) :
    BitString 2048 ≃ BitString 2048 :=
  stateEquivBits.symm.trans ((roundEquiv rc sched r).trans stateEquivBits)

end Papers.arxiv_2606_21779
