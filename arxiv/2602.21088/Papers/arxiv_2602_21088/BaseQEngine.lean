module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Edenhofer, "A Space-space Trade-off
   for Directed st-Connectivity", arXiv:2602.21088, https://arxiv.org/abs/2602.21088. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21088.BaseQPowLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Catalytic Base-`q` Register-Read and In-Place Ripple Add/Sub Engines

Provides two reusable `O(log q + log m)`-workspace catalytic state machines operating on a
base-`q` integer `x < q ^ m` stored LSB-first in catalytic cells `0 .. B - 1` (`B = baseQBits q m`):

1. **`BaseQReadState` / `baseQReadStep`**: extracts register `r_i = (x / q ^ i) % q` without
   modifying the catalytic tape, by scanning `x % oddPrime idx` and running `CRRBitEngine` on
   `powSeriesDivNum x (q ^ i) B`.
2. **`BaseQAddState` / `baseQAddStep`**: performs in-place catalytic addition `x + c · q ^ i` or
   subtraction `x - c · q ^ i` (`c < q`, `i < m`) directly on cells `0 .. B - 1`, generating bits
   of `c · q ^ i` on demand via `CRRBitEngine`.

Both engines share a uniform polynomial field cap `baseQFieldCap q m = 2 ^ 30 * (max q m + 4) ^ 20`,
giving `O(log q + log m)` encoded workspace length on every step.

## Main definitions

* `Papers.arxiv_2602_21088.baseQFieldCap`: polynomial cap on all intermediate integer fields.
* `Papers.arxiv_2602_21088.BaseQReadState`, `encBaseQReadState`, `baseQReadInit`,
  `baseQReadStep`, `baseQReadCatIdx`, `baseQReadDone`, `baseQReadOut`.
* `Papers.arxiv_2602_21088.BaseQAddState`, `encBaseQAddState`, `baseQAddInit`,
  `baseQAddStep`, `baseQAddCatIdx`, `baseQAddCatWrite`, `baseQAddDone`.

## Main results

* `Papers.arxiv_2602_21088.baseQRead_correct`, `baseQReadStep_inSpace`.
* `Papers.arxiv_2602_21088.baseQAdd_correct`, `baseQAddStep_inSpace`.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Finset

/-! ### Part 1: Uniform Polynomial Field Cap (`O(log q + log m)` bit-length) -/

/-- Uniform polynomial cap on every integer field of `BaseQReadState` and `BaseQAddState`. -/
@[expose] def baseQFieldCap (q m : ℕ) : ℕ :=
  (max q m + 4) ^ 25

theorem baseQFieldCap_eq (q m : ℕ) : baseQFieldCap q m = (max q m + 4) ^ 25 := rfl

/-- `O(log q + log m)` bit-length bound for any natural number bounded by `baseQFieldCap q m`. -/
theorem length_encNat_le_of_le_baseQFieldCap {q m v : ℕ} (hv : v ≤ baseQFieldCap q m) :
    (encNat v).length ≤ 150 * (Nat.log2 q + Nat.log2 m + 1) + 250 := by
  set S := max q m + 4
  have hSlt : S < 2 ^ (Nat.log2 S + 1) := Nat.lt_log2_self
  have hvlt : v < 2 ^ (25 * (Nat.log2 S + 1)) := by
    calc v ≤ S ^ 25 := hv
      _ < (2 ^ (Nat.log2 S + 1)) ^ 25 := Nat.pow_lt_pow_left hSlt (by decide)
      _ = 2 ^ (25 * (Nat.log2 S + 1)) := by rw [← pow_mul, mul_comm]
  have h1 : (encNat v).length ≤ 25 * (Nat.log2 S + 1) := length_encNat_le_of_lt_two_pow hvlt
  have hSlog : Nat.log2 S ≤ Nat.log2 q + Nat.log2 m + 6 := by
    have hmax : max q m ≤ q + m := by omega
    have hle : S ≤ q + m + 4 := by dsimp only [S]; omega
    have h1' : Nat.log2 S ≤ Nat.log2 (q + m + 4) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hle
    have h2' := log2_add_le (q + m) 4
    have h3' := log2_add_le q m
    have h4 : Nat.log2 4 = 2 := by decide
    omega
  omega

/-- Arithmetic consequences of `baseQFieldCap q m` for `BaseQRead` and `BaseQAdd` parameters. -/
theorem baseQFieldCap_arith {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    let B := baseQBits q m
    let T := 2 * B + 2
    let N := B + (B + 1) * T
    let cap := baseQFieldCap q m
    q ≤ cap ∧ m ≤ cap ∧ B + 4 ≤ cap ∧ N + 4 ≤ cap ∧
    (N + 4) ^ 2 * (N + 1) + 2 ≤ cap ∧
    oddPrimeBound ((N + 4) * (N + 1)) ≤ cap ∧
    128 * (2 * N + 4) ^ 3 ≤ cap := by
  dsimp only
  set S := max q m + 4
  set B := baseQBits q m
  set T := 2 * B + 2
  set N := B + (B + 1) * T
  have hS4 : 4 ≤ S := by omega
  have hqS : q ≤ S := by omega
  have hmS : m ≤ S := by omega
  have hlogq : Nat.log2 q + 1 ≤ S := by
    have : Nat.log2 q ≤ q := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 q
    omega
  have hB_le : B ≤ S ^ 2 := by
    calc B ≤ m * (Nat.log2 q + 1) := baseQBits_le q m
      _ ≤ S * S := Nat.mul_le_mul hmS hlogq
      _ = S ^ 2 := (sq S).symm
  have h1S2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S (by omega)
  have hB1 : B + 1 ≤ 2 * S ^ 2 := by omega
  have hT_le : T ≤ 4 * S ^ 2 := by dsimp only [T]; omega
  have hN_le : N ≤ 9 * S ^ 4 := by
    have hmul : (B + 1) * T ≤ (2 * S ^ 2) * (4 * S ^ 2) := Nat.mul_le_mul hB1 hT_le
    have h1 : (2 * S ^ 2) * (4 * S ^ 2) = 8 * S ^ 4 := by ring
    have h2 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    dsimp only [N]; omega
  have hS4_1 : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S (by omega)
  have hN4 : N + 4 ≤ 13 * S ^ 4 := by omega
  have hN1 : N + 1 ≤ 10 * S ^ 4 := by omega
  have h4_6 : 4 ^ 6 ≤ S ^ 6 := Nat.pow_le_pow_left hS4 6
  have h4_8 : 4 ^ 8 ≤ S ^ 8 := Nat.pow_le_pow_left hS4 8
  have h4_11 : 4 ^ 11 ≤ S ^ 11 := Nat.pow_le_pow_left hS4 11
  have hcol : (N + 4) ^ 2 * (N + 1) + 2 ≤ S ^ 25 := by
    have hsq : (N + 4) ^ 2 ≤ (13 * S ^ 4) ^ 2 := Nat.pow_le_pow_left hN4 2
    have hmul : (N + 4) ^ 2 * (N + 1) ≤ (13 * S ^ 4) ^ 2 * (10 * S ^ 4) :=
      Nat.mul_le_mul hsq hN1
    have hring : (13 * S ^ 4) ^ 2 * (10 * S ^ 4) = 1690 * S ^ 12 := by ring
    have h1 : 1 ≤ S ^ 12 := Nat.one_le_pow 12 S (by omega)
    have h2 : 1692 * S ^ 12 ≤ S ^ 6 * S ^ 12 := Nat.mul_le_mul_right _ (by norm_num at h4_6; omega)
    have h3 : S ^ 6 * S ^ 12 = S ^ 18 := by ring
    have h4 : S ^ 18 ≤ S ^ 25 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hob : oddPrimeBound ((N + 4) * (N + 1)) ≤ S ^ 25 := by
    set A := (N + 4) * (N + 1)
    have hA : A ≤ 130 * S ^ 8 := by
      have hmul := Nat.mul_le_mul hN4 hN1
      have : (13 * S ^ 4) * (10 * S ^ 4) = 130 * S ^ 8 := by ring
      dsimp only [A]; omega
    have h1S8 : 1 ≤ S ^ 8 := Nat.one_le_pow 8 S (by omega)
    rw [oddPrimeBound_eq]
    have hlog : Nat.log 2 (A + 3) ≤ A + 3 := Nat.log_le_self 2 _
    have hA3 : A + 3 ≤ 133 * S ^ 8 := by omega
    have h2 : 2 * Nat.log 2 (A + 3) + 4 ≤ 270 * S ^ 8 := by omega
    have hmul := Nat.mul_le_mul hA3 h2
    have hring : (133 * S ^ 8) * (270 * S ^ 8) = 35910 * S ^ 16 := by ring
    have h3 : 35910 * S ^ 16 ≤ S ^ 8 * S ^ 16 :=
      Nat.mul_le_mul_right _ (by norm_num at h4_8; omega)
    have h4 : S ^ 8 * S ^ 16 = S ^ 24 := by ring
    have h5 : S ^ 24 ≤ S ^ 25 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hprec : 128 * (2 * N + 4) ^ 3 ≤ S ^ 25 := by
    have h2N4 : 2 * N + 4 ≤ 22 * S ^ 4 := by omega
    have hcb : (2 * N + 4) ^ 3 ≤ (22 * S ^ 4) ^ 3 := Nat.pow_le_pow_left h2N4 3
    have hring : 128 * (22 * S ^ 4) ^ 3 = 1362944 * S ^ 12 := by ring
    have h1 := Nat.mul_le_mul_left 128 hcb
    have h2 : 1362944 * S ^ 12 ≤ S ^ 11 * S ^ 12 :=
      Nat.mul_le_mul_right _ (by norm_num at h4_11; omega)
    have h3 : S ^ 11 * S ^ 12 = S ^ 23 := by ring
    have h4 : S ^ 23 ≤ S ^ 25 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hS_25 : S ≤ S ^ 25 := Nat.le_self_pow (by decide) S
  have hB4_le : B + 4 ≤ S ^ 25 := by
    have h1 : 5 * S ^ 2 ≤ S ^ 6 * S ^ 2 := Nat.mul_le_mul_right _ (by norm_num at h4_6; omega)
    have h2 : S ^ 6 * S ^ 2 = S ^ 8 := by ring
    have h3 : S ^ 8 ≤ S ^ 25 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hN4_le : N + 4 ≤ S ^ 25 := by
    have h1 : 13 * S ^ 4 ≤ S ^ 6 * S ^ 4 := Nat.mul_le_mul_right _ (by norm_num at h4_6; omega)
    have h2 : S ^ 6 * S ^ 4 = S ^ 10 := by ring
    have h3 : S ^ 10 ≤ S ^ 25 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  unfold baseQFieldCap
  dsimp only [S] at hqS hmS hS_25 hB4_le hN4_le hcol hob hprec ⊢
  exact ⟨by omega, by omega, hB4_le, hN4_le, hcol, hob, hprec⟩

/-- Predicate: every numeric field of a `CRRBitState` is `≤ cap`. -/
@[expose] def CRRBitBounded (cap : ℕ) (bst : CRRBitState) : Prop :=
  bst.1.1 ≤ cap ∧ bst.1.2.1 ≤ cap ∧ bst.1.2.2.1 ≤ cap ∧ bst.1.2.2.2 ≤ cap ∧
  bst.2.1.1 ≤ cap ∧ bst.2.1.2.1 ≤ cap ∧ bst.2.1.2.2.1 ≤ cap ∧ bst.2.1.2.2.2 ≤ cap ∧
  bst.2.2.1 ≤ cap ∧ bst.2.2.2.1 ≤ cap

theorem CRRBitBounded_iff (cap : ℕ) (bst : CRRBitState) :
    CRRBitBounded cap bst ↔
      bst.1.1 ≤ cap ∧ bst.1.2.1 ≤ cap ∧ bst.1.2.2.1 ≤ cap ∧ bst.1.2.2.2 ≤ cap ∧
      bst.2.1.1 ≤ cap ∧ bst.2.1.2.1 ≤ cap ∧ bst.2.1.2.2.1 ≤ cap ∧ bst.2.1.2.2.2 ≤ cap ∧
      bst.2.2.1 ≤ cap ∧ bst.2.2.2.1 ≤ cap := Iff.rfl

private theorem length_encNat4_of_le {cap a b c d : ℕ}
    (ha : a ≤ cap) (hb : b ≤ cap) (hc : c ≤ cap) (hd : d ≤ cap) :
    (encNat4 (a, b, c, d)).length ≤ 8 * (encNat cap).length + 8 := by
  have h1 := length_encNat_mono ha
  have h2 := length_encNat_mono hb
  have h3 := length_encNat_mono hc
  have h4 := length_encNat_mono hd
  enc_len [encNat4] at h1 h2 h3 h4 ⊢

theorem length_encCRRBitState_of_bounded {cap : ℕ} {bst : CRRBitState}
    (hb : CRRBitBounded cap bst) :
    (encCRRBitState bst).length ≤ 64 * (encNat cap).length + 128 := by
  rcases bst with ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩⟩
  dsimp only [CRRBitBounded] at hb
  have h1 := length_encNat4_of_le hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
  have h2 := length_encNat4_of_le hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1
  have h3 := length_encNat_mono hb.2.2.2.2.2.2.2.2.1
  have h4 := length_encNat_mono hb.2.2.2.2.2.2.2.2.2
  have hL1 := length_encPair (enc₁ := encNat4)
    (enc₂ := encPair encNat4 (encPair encNat (encPair encNat encBool)))
    ((a1, a2, a3, a4), (b1, b2, b3, b4), (c1, c2, c3))
  have hL2 := length_encPair (enc₁ := encNat4)
    (enc₂ := encPair encNat (encPair encNat encBool)) ((b1, b2, b3, b4), (c1, c2, c3))
  have hL3 := length_encPair (enc₁ := encNat) (enc₂ := encPair encNat encBool) (c1, (c2, c3))
  have hL4 := length_encPair (enc₁ := encNat) (enc₂ := encBool) (c2, c3)
  have hL5 : (encBool c3).length = 1 := by simp [encBool_apply]
  dsimp only at hL1 hL2 hL3 hL4
  change (encPair encNat4 (encPair encNat4 (encPair encNat (encPair encNat encBool)))
    ((a1, a2, a3, a4), (b1, b2, b3, b4), (c1, c2, c3))).length ≤ _
  omega

/-! ### Part 2: Read-Only Catalytic Register-Read Engine (`BaseQReadState`) -/

/-- State of the catalytic base-`q` register-read engine:
`((q, B, i, E, k, b), (xModP, acc, done), bst)`. -/
abbrev BaseQReadState := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × Bool) × CRRBitState

/-- Binary encoding of `BaseQReadState`. -/
@[expose] def encBaseQReadState : BaseQReadState ↪ List Bool :=
  encPair encNat6 (encPair (encPair encNat (encPair encNat encBool)) encCRRBitState)

/-- Boundedness predicate for `BaseQReadState`. -/
@[expose] def BaseQReadBounded (cap : ℕ) (st : BaseQReadState) : Prop :=
  st.1.1 ≤ cap ∧ st.1.2.1 ≤ cap ∧ st.1.2.2.1 ≤ cap ∧ st.1.2.2.2.1 ≤ cap ∧
  st.1.2.2.2.2.1 ≤ cap ∧ st.1.2.2.2.2.2 ≤ cap ∧
  st.2.1.1 ≤ cap ∧ st.2.1.2.1 ≤ cap ∧ CRRBitBounded cap st.2.2

theorem BaseQReadBounded_iff (cap : ℕ) (st : BaseQReadState) :
    BaseQReadBounded cap st ↔
      st.1.1 ≤ cap ∧ st.1.2.1 ≤ cap ∧ st.1.2.2.1 ≤ cap ∧ st.1.2.2.2.1 ≤ cap ∧
      st.1.2.2.2.2.1 ≤ cap ∧ st.1.2.2.2.2.2 ≤ cap ∧
      st.2.1.1 ≤ cap ∧ st.2.1.2.1 ≤ cap ∧ CRRBitBounded cap st.2.2 := Iff.rfl

theorem length_encBaseQReadState_of_bounded {cap : ℕ} {st : BaseQReadState}
    (hb : BaseQReadBounded cap st) :
    (encBaseQReadState st).length ≤ 256 * (encNat cap).length + 512 := by
  rcases st with ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3⟩, bst⟩
  dsimp only [BaseQReadBounded] at hb
  have h1 := length_encNat4_of_le hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
  have h3 := length_encCRRBitState_of_bounded hb.2.2.2.2.2.2.2.2
  have ha1 := length_encNat_mono hb.1; have ha2 := length_encNat_mono hb.2.1
  have hb1 := length_encNat_mono hb.2.2.2.2.2.2.1
  have hb2 := length_encNat_mono hb.2.2.2.2.2.2.2.1
  have hL0 := length_encPair (enc₁ := encPair encNat (encPair encNat encNat4))
    (enc₂ := encPair (encPair encNat (encPair encNat encBool)) encCRRBitState)
    ((a1, a2, a3, a4, a5, a6), (b1, b2, b3), bst)
  have hL1 := length_encPair (enc₁ := encNat) (enc₂ := encPair encNat encNat4)
    (a1, a2, a3, a4, a5, a6)
  have hL2 := length_encPair (enc₁ := encNat) (enc₂ := encNat4) (a2, a3, a4, a5, a6)
  have hL3 := length_encPair (enc₁ := encPair encNat (encPair encNat encBool))
    (enc₂ := encCRRBitState) ((b1, b2, b3), bst)
  have hL4 := length_encPair (enc₁ := encNat) (enc₂ := encPair encNat encBool) (b1, b2, b3)
  have hL5 := length_encPair (enc₁ := encNat) (enc₂ := encBool) (b2, b3)
  have hL6 : (encBool b3).length = 1 := by simp [encBool_apply]
  change (encPair (encPair encNat (encPair encNat encNat4))
    (encPair (encPair encNat (encPair encNat encBool)) encCRRBitState)
    ((a1, a2, a3, a4, a5, a6), (b1, b2, b3), bst)).length ≤ _
  dsimp only at hL0 hL1 hL2 hL3 hL4 hL5
  omega

/-- Initialize `BaseQReadState` to read register `i` from `B` catalytic bits modulo `q`. -/
@[expose] def baseQReadInit (q B i : ℕ) : BaseQReadState :=
  let E := powLog q i + 1
  let T := 2 * B + 2
  let N := B + E * T
  ((q, B, i, E, 0, 0), (0, 0, false), crrBitInit 0 N (E * T))

theorem baseQReadInit_eq (q B i : ℕ) :
    baseQReadInit q B i =
      ((q, B, i, powLog q i + 1, 0, 0), (0, 0, false),
        crrBitInit 0 (B + (powLog q i + 1) * (2 * B + 2)) ((powLog q i + 1) * (2 * B + 2))) := rfl

/-- Catalytic bit index read by `BaseQReadState`. -/
@[expose] def baseQReadCatIdx (st : BaseQReadState) : ℕ :=
  st.1.2.2.2.2.2

theorem baseQReadCatIdx_eq (st : BaseQReadState) : baseQReadCatIdx st = st.1.2.2.2.2.2 := rfl

/-- Completion flag of `BaseQReadState`. -/
@[expose] def baseQReadDone (st : BaseQReadState) : Bool :=
  st.2.1.2.2

theorem baseQReadDone_eq (st : BaseQReadState) : baseQReadDone st = st.2.1.2.2 := rfl

/-- Extracted register value `r_i = (x / q ^ i) % q` upon completion. -/
@[expose] def baseQReadOut (st : BaseQReadState) : ℕ :=
  st.2.1.2.1

theorem baseQReadOut_eq (st : BaseQReadState) : baseQReadOut st = st.2.1.2.1 := rfl

/-- One transition step of `BaseQReadState` given `cb = cat (baseQReadCatIdx st)`. -/
@[expose] def baseQReadStep (st : BaseQReadState) (cb : Bool) : BaseQReadState :=
  let (q, B, i, E, k, b) := st.1
  let (xModP, acc, done) := st.2.1
  let bst := st.2.2
  if done then st
  else
    let p := nthOddPrime bst.2.1.2.2.2
    let xModP' := (xModP + if cb then modPowSafe 2 b p else 0) % p
    if b + 1 < B then
      ((q, B, i, E, k, b + 1), (xModP', acc, false), bst)
    else
      let T := 2 * B + 2
      let N := B + E * T
      let yMod := modPowSafe q i p
      let sMod := powSeriesGeomMod E yMod T p
      let shMod := modPowSafe 2 (E * T - B - 1) p
      let numMod := (xModP' * sMod + shMod) % p
      let bst' := crrBitStep bst numMod
      if crrBitHalted bst' then
        let acc' := (acc + if crrBitOut bst' then modPowSafe 2 k q else 0) % q
        if k + 1 < B then
          ((q, B, i, E, k + 1, 0), (0, acc', false), crrBitInit 0 N (E * T + k + 1))
        else
          ((q, B, i, E, B, 0), (0, acc', true), bst')
      else
        ((q, B, i, E, k, 0), (0, acc, false), bst')

theorem baseQReadInit_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => baseQReadInit p.1 p.2.1 p.2.2)
      encNat3 encBaseQReadState fun p => (encNat3 p).length := by
  have hq := fst encNat encNat2
  have hB := fst' (snd encNat encNat2)
  have hi := snd' (snd encNat encNat2)
  have hE := budget_natSucc (budget_powLog hq hi)
  have hT := budget_natAdd (budget_natMul (bNatConst 2) hB) (bNatConst 2)
  have hET := budget_natMul hE hT
  have hN := budget_natAdd hB hET
  have hbst := budget_crrBitInit (bNatConst 0) hN hET
  exact budget_prod
    (budget_prod hq (budget_prod hB (budget_prod hi (budget_prod hE
      (budget_prod (bNatConst 0) (bNatConst 0))))))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod (bNatConst 0) (bBoolConst false))) hbst)

theorem budget_baseQReadInit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {q B i : α → ℕ} (hq : ComputableInSpace q encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs) (hi : ComputableInSpace i encIn encNat Bs) :
    ComputableInSpace (fun x => baseQReadInit (q x) (B x) (i x)) encIn encBaseQReadState Bs :=
  (budget_comp_linear (g := fun p : ℕ × ℕ × ℕ => baseQReadInit p.1 p.2.1 p.2.2)
    baseQReadInit_inSpace (budget_prod hq (budget_prod hB hi))).of_enc_eq fun _ => rfl

theorem baseQReadStep_inSpace :
    ComputableInSpace (fun p : BaseQReadState × Bool => baseQReadStep p.1 p.2)
      (encPair encBaseQReadState encBool) encBaseQReadState
      fun p => (encPair encBaseQReadState encBool p).length := by
  have hst := fst encBaseQReadState encBool
  have hcb := snd encBaseQReadState encBool
  have h1 := fst' hst; have h2 := snd' hst
  have h21 := fst' h2; have hbst := snd' h2
  have hq := fst' h1
  have hB := fst' (snd' h1)
  have hi := fst' (snd' (snd' h1))
  have hE := fst' (snd' (snd' (snd' h1)))
  have hk := fst' (snd' (snd' (snd' (snd' h1))))
  have hb := snd' (snd' (snd' (snd' (snd' h1))))
  have hxM := fst' h21; have hacc := fst' (snd' h21); have hdone := snd' (snd' h21)
  have hreq := snd' (snd' (snd' (fst' (snd' hbst))))
  have hp := budget_nthOddPrime hreq
  have hxM' := budget_natMod
    (budget_natAdd hxM (budget_ite hcb (budget_modPowSafe (bNatConst 2) hb hp) (bNatConst 0))) hp
  have hT := budget_natAdd (budget_natMul (bNatConst 2) hB) (bNatConst 2)
  have hET := budget_natMul hE hT
  have hN := budget_natAdd hB hET
  have hyM := budget_modPowSafe hq hi hp
  have hsM := budget_powSeriesGeomMod hE hyM hT hp
  have hshM :=
    budget_modPowSafe (bNatConst 2) (budget_natSub (budget_natSub hET hB) (bNatConst 1)) hp
  have hnumM := budget_natMod (budget_natAdd (budget_natMul hxM' hsM) hshM) hp
  have hbst' := budget_crrBitStep hbst hnumM
  have hhalted := budget_natLt (bNatConst 1) (fst' (fst' (snd' hbst')))
  have hout := snd' (snd' (snd' (snd' hbst')))
  have hacc' := budget_natMod
    (budget_natAdd hacc (budget_ite hout (budget_modPowSafe (bNatConst 2) hk hq) (bNatConst 0))) hq
  have hnextBst := budget_crrBitInit (bNatConst 0) hN (budget_natSucc (budget_natAdd hET hk))
  have hmk (hk' hb' hx' ha' : BaseQReadState × Bool → ℕ) (hd' : BaseQReadState × Bool → Bool)
      (hbst_f : BaseQReadState × Bool → CRRBitState)
      (ck : ComputableInSpace hk' (encPair encBaseQReadState encBool) encNat
        fun p => (encPair encBaseQReadState encBool p).length)
      (cb' : ComputableInSpace hb' (encPair encBaseQReadState encBool) encNat
        fun p => (encPair encBaseQReadState encBool p).length)
      (cx : ComputableInSpace hx' (encPair encBaseQReadState encBool) encNat
        fun p => (encPair encBaseQReadState encBool p).length)
      (ca : ComputableInSpace ha' (encPair encBaseQReadState encBool) encNat
        fun p => (encPair encBaseQReadState encBool p).length)
      (cd : ComputableInSpace hd' (encPair encBaseQReadState encBool) encBool
        fun p => (encPair encBaseQReadState encBool p).length)
      (cbst : ComputableInSpace hbst_f (encPair encBaseQReadState encBool) encCRRBitState
        fun p => (encPair encBaseQReadState encBool p).length) :=
    budget_prod (budget_prod hq (budget_prod hB (budget_prod hi (budget_prod hE
      (budget_prod ck cb'))))) (budget_prod (budget_prod cx (budget_prod ca cd)) cbst)
  have hbrScan := hmk _ _ _ _ _ _ hk (budget_natSucc hb) hxM' hacc (bBoolConst false) hbst
  have hbrNextK := hmk _ _ _ _ _ _ (budget_natSucc hk) (bNatConst 0) (bNatConst 0) hacc'
    (bBoolConst false) hnextBst
  have hbrDone := hmk _ _ _ _ _ _ hB (bNatConst 0) (bNatConst 0) hacc' (bBoolConst true) hbst'
  have hbrCont := hmk _ _ _ _ _ _ hk (bNatConst 0) (bNatConst 0) hacc (bBoolConst false) hbst'
  have hfull := budget_ite hdone hst
    (budget_ite (budget_natLt (budget_natSucc hb) hB) hbrScan
      (budget_ite hhalted (budget_ite (budget_natLt (budget_natSucc hk) hB) hbrNextK hbrDone)
        hbrCont))
  refine hfull.of_enc_eq fun p => ?_
  rcases p with ⟨⟨⟨q, B, i, E, k, b⟩, ⟨xM, acc, done⟩, bst⟩, cb⟩
  dsimp only [baseQReadStep]
  rw [crrBitHalted_eq, crrBitOut_eq]
  by_cases hd : done = true
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    by_cases hb1 : b + 1 < B
    · simp [hb1]
    · simp only [hb1, ↓reduceIte, decide_eq_true_eq]
      by_cases hh : 2 ≤ (crrBitStep bst
          (((xM + if cb = true then modPowSafe 2 b (nthOddPrime bst.2.1.2.2.2) else 0) %
              nthOddPrime bst.2.1.2.2.2 *
            powSeriesGeomMod E (modPowSafe q i (nthOddPrime bst.2.1.2.2.2)) (2 * B + 2)
              (nthOddPrime bst.2.1.2.2.2) +
            modPowSafe 2 (E * (2 * B + 2) - B - 1) (nthOddPrime bst.2.1.2.2.2)) %
            nthOddPrime bst.2.1.2.2.2)).2.1.1
      · have hh1 : 1 < (crrBitStep bst
          (((xM + if cb = true then modPowSafe 2 b (nthOddPrime bst.2.1.2.2.2) else 0) %
              nthOddPrime bst.2.1.2.2.2 *
            powSeriesGeomMod E (modPowSafe q i (nthOddPrime bst.2.1.2.2.2)) (2 * B + 2)
              (nthOddPrime bst.2.1.2.2.2) +
            modPowSafe 2 (E * (2 * B + 2) - B - 1) (nthOddPrime bst.2.1.2.2.2)) %
            nthOddPrime bst.2.1.2.2.2)).2.1.1 := by omega
        simp only [hh, hh1, ↓reduceIte]
      · have hh1 : ¬ 1 < (crrBitStep bst
          (((xM + if cb = true then modPowSafe 2 b (nthOddPrime bst.2.1.2.2.2) else 0) %
              nthOddPrime bst.2.1.2.2.2 *
            powSeriesGeomMod E (modPowSafe q i (nthOddPrime bst.2.1.2.2.2)) (2 * B + 2)
              (nthOddPrime bst.2.1.2.2.2) +
            modPowSafe 2 (E * (2 * B + 2) - B - 1) (nthOddPrime bst.2.1.2.2.2)) %
            nthOddPrime bst.2.1.2.2.2)).2.1.1 := by omega
        simp only [hh, hh1, ↓reduceIte]

theorem budget_baseQReadStep {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → BaseQReadState} {cb : α → Bool}
    (hst : ComputableInSpace st encIn encBaseQReadState Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => baseQReadStep (st x) (cb x)) encIn encBaseQReadState Bs :=
  (budget_comp_linear (g := fun p : BaseQReadState × Bool => baseQReadStep p.1 p.2)
    baseQReadStep_inSpace (budget_prod hst hcb)).of_enc_eq fun _ => rfl

/-- Step `baseQReadStep` against a fixed catalytic tape `cat`. -/
@[expose] def baseQReadRun (cat : ℤ → Bool) (st : BaseQReadState) (t : ℕ) : BaseQReadState :=
  (fun s => baseQReadStep s (cat (baseQReadCatIdx s : ℤ)))^[t] st

theorem baseQReadRun_zero (cat : ℤ → Bool) (st : BaseQReadState) :
    baseQReadRun cat st 0 = st := rfl

theorem baseQReadRun_succ (cat : ℤ → Bool) (st : BaseQReadState) (t : ℕ) :
    baseQReadRun cat st (t + 1) =
      baseQReadStep (baseQReadRun cat st t) (cat (baseQReadCatIdx (baseQReadRun cat st t) : ℤ)) :=
  Function.iterate_succ_apply' _ _ _

theorem baseQReadRun_add (cat : ℤ → Bool) (st : BaseQReadState) (a b : ℕ) :
    baseQReadRun cat st (a + b) = baseQReadRun cat (baseQReadRun cat st a) b := by
  unfold baseQReadRun; rw [add_comm, Function.iterate_add_apply]

/-- Helper: scanning `0 ≤ r < B` catalytic bits accumulates `∑ j < r, (cat j).toNat * 2 ^ j % p`. -/
private theorem baseQRead_scan_prefix (cat : ℤ → Bool) (q B i E k acc : ℕ) (bst : CRRBitState)
    (r : ℕ) (hr : r < B) :
    let p := oddPrime bst.2.1.2.2.2
    baseQReadRun cat ((q, B, i, E, k, 0), (0, acc, false), bst) r =
      ((q, B, i, E, k, r),
        ((∑ j ∈ Finset.range r, (cat (j : ℤ)).toNat * 2 ^ j) % p, acc, false), bst) := by
  dsimp only
  set p := oddPrime bst.2.1.2.2.2
  have hp : 0 < p := (oddPrime_prime _).pos
  induction r with
  | zero => simp [baseQReadRun]
  | succ r ih =>
    rw [baseQReadRun_succ, ih (by omega)]
    simp only [baseQReadStep, baseQReadCatIdx, Bool.false_eq_true, ↓reduceIte, hr, nthOddPrime_eq]
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) rfl)
    rw [Finset.sum_range_succ, show oddPrime bst.2.1.2.2.2 = p from rfl]
    cases cat (r : ℤ)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mod_mod, Bool.toNat_false, zero_mul]
    · simp only [↓reduceIte, Bool.toNat_true, one_mul, modPowSafe_eq hp]
      rw [← Nat.add_mod]

/-- **Correctness of `BaseQReadState`**: reading register `i < m` from `B = baseQBits q m`
catalytic bits encoding `x < q ^ m` halts in `T` steps with `baseQReadOut = (x / q ^ i) % q`,
accessing only indices `< B` and keeping all fields `≤ baseQFieldCap q m`. -/
theorem baseQRead_correct {q m i : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hi : i < m)
    (cat : ℤ → Bool) (hx : catReadNat cat (baseQBits q m) < q ^ m) :
    let B := baseQBits q m
    let x := catReadNat cat B
    let st0 := baseQReadInit q B i
    ∃ T,
      baseQReadDone (baseQReadRun cat st0 T) = true ∧
      (∀ t < T, baseQReadDone (baseQReadRun cat st0 t) = false ∧
        baseQReadCatIdx (baseQReadRun cat st0 t) < B) ∧
      (∀ t ≤ T, BaseQReadBounded (baseQFieldCap q m) (baseQReadRun cat st0 t)) ∧
      baseQReadOut (baseQReadRun cat st0 T) = (x / q ^ i) % q := by
  dsimp only
  set B := baseQBits q m
  set x := catReadNat cat B
  set E := Nat.log 2 (q ^ i) + 1
  set T := 2 * B + 2
  set N := B + E * T
  set cap := baseQFieldCap q m
  set num := powSeriesDivNum x (q ^ i) B
  have hBpos : 1 ≤ B := baseQBits_pos hq hm
  have hqm_le : q ^ m ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (q ^ m)
  have hx2B : x < 2 ^ B := lt_of_lt_of_le hx hqm_le
  have hqi_pos : 1 ≤ q ^ i := Nat.one_le_pow i q (by omega)
  have hqi_lt : q ^ i < 2 ^ B := lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hi) hqm_le
  have hE_eq : powLog q i + 1 = E := by rw [powLog_eq]
  have hE_le : E ≤ B := by
    have hlt := Nat.log_lt_of_lt_pow (by omega : q ^ i ≠ 0) hqi_lt
    dsimp only [E]; omega
  have hN_le_max : N ≤ B + (B + 1) * T := by
    dsimp only [N]; exact Nat.add_le_add_left (Nat.mul_le_mul_right T (by omega)) B
  have harith := baseQFieldCap_arith hq hm
  dsimp only at harith
  have hnum_div : num / 2 ^ (E * T) = x / q ^ i := powSeriesDivNum_div_eq hx2B hqi_pos hqi_lt
  have hnum_lt : num < 2 ^ N := powSeriesDivNum_lt hx2B hqi_pos hqi_lt
  have hqi_le_2E : q ^ i ≤ 2 ^ E := (Nat.lt_pow_succ_log_self one_lt_two (q ^ i)).le
  have hnum_mod : ∀ p : ℕ, 0 < p →
      ((x % p) * powSeriesGeomMod E (modPowSafe q i p) T p +
        modPowSafe 2 (E * T - B - 1) p) % p = num % p := fun p hp => by
    rw [modPowSafe_eq hp, powSeriesGeomMod_eq hqi_le_2E hp, modPowSafe_eq hp]
    dsimp only [num]
    rw [powSeriesDivNum_eq]
    dsimp only [E, T]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  -- One `B`-step scan executes one `crrBitStep` on `num % oddPrime idx`.
  have hone_crr : ∀ k acc (bst : CRRBitState),
      let p := oddPrime bst.2.1.2.2.2
      let bst' := crrBitStep bst (num % p)
      (∀ t < B,
        baseQReadDone (baseQReadRun cat ((q, B, i, E, k, 0), (0, acc, false), bst) t) = false ∧
        baseQReadCatIdx (baseQReadRun cat ((q, B, i, E, k, 0), (0, acc, false), bst) t) = t ∧
        (baseQReadRun cat ((q, B, i, E, k, 0), (0, acc, false), bst) t).1 = (q, B, i, E, k, t) ∧
        (baseQReadRun cat ((q, B, i, E, k, 0), (0, acc, false), bst) t).2.1.1 < p ∧
        (baseQReadRun cat ((q, B, i, E, k, 0), (0, acc, false), bst) t).2.1.2.1 = acc ∧
        (baseQReadRun cat ((q, B, i, E, k, 0), (0, acc, false), bst) t).2.2 = bst) ∧
      baseQReadRun cat ((q, B, i, E, k, 0), (0, acc, false), bst) B =
        if crrBitHalted bst' then
          let acc' := (acc + if crrBitOut bst' then modPowSafe 2 k q else 0) % q
          if k + 1 < B then
            ((q, B, i, E, k + 1, 0), (0, acc', false), crrBitInit 0 N (E * T + k + 1))
          else
            ((q, B, i, E, B, 0), (0, acc', true), bst')
        else
          ((q, B, i, E, k, 0), (0, acc, false), bst') := by
    intro k acc bst
    dsimp only
    set p := oddPrime bst.2.1.2.2.2
    have hp : 0 < p := (oddPrime_prime _).pos
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [baseQRead_scan_prefix cat q B i E k acc bst t ht]
      exact ⟨rfl, rfl, rfl, Nat.mod_lt _ hp, rfl, rfl⟩
    · have hstep1 := baseQReadRun_succ cat ((q, B, i, E, k, 0), (0, acc, false), bst) (B - 1)
      rw [Nat.sub_add_cancel hBpos] at hstep1
      rw [hstep1, baseQRead_scan_prefix cat q B i E k acc bst (B - 1) (by omega)]
      dsimp only [baseQReadStep, baseQReadCatIdx]
      rw [nthOddPrime_eq, ite_eq_right (by omega : ¬ (B - 1) + 1 < B)]
      have hxMod_eq : ((∑ j ∈ Finset.range (B - 1), (cat (j : ℤ)).toNat * 2 ^ j) % p +
          if cat (↑(B - 1)) = true then modPowSafe 2 (B - 1) p else 0) % p = x % p := by
        have hsplit := Finset.sum_range_succ (f := fun j => (cat (j : ℤ)).toNat * 2 ^ j) (B - 1)
        rw [Nat.sub_add_cancel hBpos] at hsplit
        change _ = (∑ j ∈ Finset.range B, (cat (j : ℤ)).toNat * 2 ^ j) % p
        rw [hsplit]
        cases cat (↑(B - 1))
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mod_mod, Bool.toNat_false,
            zero_mul]
        · simp only [↓reduceIte, Bool.toNat_true, one_mul, modPowSafe_eq hp]
          rw [← Nat.add_mod]
      change (if crrBitHalted (crrBitStep bst (((((∑ j ∈ Finset.range (B - 1), _) % p +
          if cat (↑(B - 1)) = true then modPowSafe 2 (B - 1) p else 0) % p) *
          powSeriesGeomMod E (modPowSafe q i p) T p + modPowSafe 2 (E * T - B - 1) p) % p)) then _
        else _) = _
      rw [hxMod_eq, hnum_mod p hp]
  -- Extract bit `k < B` completely (`crrBitSteps 0 N (E * T + k) * B` steps).
  let accAt : ℕ → ℕ := fun k =>
    (∑ j ∈ Finset.range k, ((x / q ^ i).testBit j).toNat * 2 ^ j) % q
  have hone_bit : ∀ k < B,
      let K := E * T + k
      let Sbit := crrBitSteps 0 N K * B
      ∃ bstEnd,
        (∀ t < Sbit,
          baseQReadDone (baseQReadRun cat ((q, B, i, E, k, 0), (0, accAt k, false),
            crrBitInit 0 N K) t) = false ∧
          baseQReadCatIdx (baseQReadRun cat ((q, B, i, E, k, 0), (0, accAt k, false),
            crrBitInit 0 N K) t) < B ∧
          BaseQReadBounded cap (baseQReadRun cat ((q, B, i, E, k, 0), (0, accAt k, false),
            crrBitInit 0 N K) t)) ∧
        CRRBitBounded cap bstEnd ∧
        baseQReadRun cat ((q, B, i, E, k, 0), (0, accAt k, false), crrBitInit 0 N K) Sbit =
          if k + 1 < B then
            ((q, B, i, E, k + 1, 0), (0, accAt (k + 1), false), crrBitInit 0 N (E * T + k + 1))
          else
            ((q, B, i, E, B, 0), (0, accAt B, true), bstEnd) := by
    intro k hk
    dsimp only
    set K := E * T + k
    set Tst := crrBitSteps 0 N K
    have hK_lt_N : K < N := by dsimp only [K, N]; omega
    let bStep : CRRBitState → CRRBitState := fun st => crrBitStep st (num % oddPrime st.2.1.2.2.2)
    obtain ⟨hpreH, hHalt, hOut, hBnd⟩ :=
      crrBitEngine_correct (base := 0) (N := N) (K := K) (x := num)
        (res := fun idx => num % oddPrime idx) hnum_lt (fun _ _ => by simp only [zero_add])
    have hTst_pos : 0 < Tst := by
      dsimp only [Tst]; rw [crrBitSteps_eq]
      have h1 : 0 < crrBitPrec 0 N K := lt_of_lt_of_le (by omega) (crrBitPrec_ge 0 N K)
      have h2 : 0 < crrBitColLen N K := by
        rw [crrBitColLen_eq]
        have h0 : 0 ∈ Finset.range (N + 4) := Finset.mem_range.mpr (by omega)
        have := Finset.single_le_sum (f := fun j => (j + 1) * (K + 1))
          (fun _ _ => Nat.zero_le _) h0
        omega
      positivity
    have hbst_cap : ∀ r ≤ Tst,
        CRRBitBounded cap (bStep^[r] (crrBitInit 0 N K)) ∧
        oddPrime (bStep^[r] (crrBitInit 0 N K)).2.1.2.2.2 ≤ cap := by
      intro r hr
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hBnd r hr
      have hN_cap : N + 4 ≤ cap := by
        have h4 := harith.2.2.2.1; dsimp only [B, T, cap] at hN_le_max ⊢; omega
      have hprec : crrBitPrec 0 N K ≤ cap := by
        have h1 : 0 + N + K + 4 ≤
            2 * (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2)) + 4 := by
          dsimp only [B, T] at hN_le_max; omega
        exact (crrBitPrec_le_poly 0 N K).trans
          ((Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h1 3)).trans harith.2.2.2.2.2.2)
      have hcol : crrBitColLen N K + 2 ≤ cap := by
        have hc := crrBitColLen_le N K
        have h1 : (N + 4) ^ 2 * (K + 1) ≤
            (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 4) ^ 2 *
            (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 1) := by
          dsimp only [B, T] at hN_le_max
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
        have h5 := harith.2.2.2.2.1
        dsimp only [cap]; omega
      have hidx_le : (bStep^[r] (crrBitInit 0 N K)).2.1.2.2.2 ≤
          (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 4) *
          (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 1) := by
        dsimp only [B, T] at hN_le_max
        exact b5.trans (Nat.mul_le_mul (by omega) (by omega))
      have hp_le : oddPrime (bStep^[r] (crrBitInit 0 N K)).2.1.2.2.2 ≤ cap := by
        have h1 := oddPrime_le_bound (bStep^[r] (crrBitInit 0 N K)).2.1.2.2.2
        have h2 : oddPrimeBound (bStep^[r] (crrBitInit 0 N K)).2.1.2.2.2 ≤
            oddPrimeBound ((baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 4) *
              (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 1)) :=
          oddPrimeBound_mono hidx_le
        exact (h1.trans h2).trans harith.2.2.2.2.2.1
      have hidx_cap : (bStep^[r] (crrBitInit 0 N K)).2.1.2.2.2 ≤ cap := by
        have := oddPrime_ge (bStep^[r] (crrBitInit 0 N K)).2.1.2.2.2; omega
      dsimp only [CRRBitBounded]
      rw [b1]; dsimp only [bStep] at b2 b3 b4 b5 b6 b7 hidx_cap hp_le ⊢
      exact ⟨⟨by omega, by omega, by omega, hprec, by omega, by omega, by omega, hidx_cap,
        by omega, by omega⟩, hp_le⟩
    have hiter : ∀ r < Tst,
        (∀ t < r * B,
          baseQReadDone (baseQReadRun cat ((q, B, i, E, k, 0), (0, accAt k, false),
            crrBitInit 0 N K) t) = false ∧
          baseQReadCatIdx (baseQReadRun cat ((q, B, i, E, k, 0), (0, accAt k, false),
            crrBitInit 0 N K) t) < B ∧
          BaseQReadBounded cap (baseQReadRun cat ((q, B, i, E, k, 0), (0, accAt k, false),
            crrBitInit 0 N K) t)) ∧
        baseQReadRun cat ((q, B, i, E, k, 0), (0, accAt k, false), crrBitInit 0 N K) (r * B) =
          ((q, B, i, E, k, 0), (0, accAt k, false), bStep^[r] (crrBitInit 0 N K)) := by
      intro r hr; induction r with
      | zero => exact ⟨fun t ht => by simp at ht, by simp [baseQReadRun]⟩
      | succ r ih =>
        obtain ⟨ihb, ihs⟩ := ih (by omega)
        obtain ⟨hsb, hse⟩ := hone_crr k (accAt k) (bStep^[r] (crrBitInit 0 N K))
        have hstepEq : crrBitStep (bStep^[r] (crrBitInit 0 N K))
            (num % oddPrime (bStep^[r] (crrBitInit 0 N K)).2.1.2.2.2) =
            bStep^[r + 1] (crrBitInit 0 N K) :=
          (Function.iterate_succ_apply' bStep r (crrBitInit 0 N K)).symm
        rw [hstepEq, hpreH (r + 1) hr] at hse
        obtain ⟨hbc, hpc⟩ := hbst_cap r (by omega)
        refine ⟨fun t ht => ?_, ?_⟩
        · rcases lt_or_ge t (r * B) with hlt | hge
          · exact ihb t hlt
          · have htB : t - r * B < B := by rw [Nat.succ_mul] at ht; omega
            rw [show t = r * B + (t - r * B) by omega, baseQReadRun_add, ihs]
            obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsb (t - r * B) htB
            refine ⟨e1, by omega, ?_⟩
            rcases hst_eq : baseQReadRun cat _ (t - r * B) with ⟨a1, ⟨xM0, acc0, d0⟩, bst0⟩
            rw [hst_eq] at e3 e4 e5 e6; dsimp only at e3 e4 e5 e6
            rcases e3 with rfl; subst e5 e6
            have hacc_lt : accAt k < q := Nat.mod_lt _ (by omega)
            dsimp only [BaseQReadBounded]
            exact ⟨harith.1, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, hbc⟩
        · rw [Nat.succ_mul, baseQReadRun_add, ihs, hse]; rfl
    obtain ⟨hb_pre, hs_pre⟩ := hiter (Tst - 1) (by omega)
    obtain ⟨hsb, hse⟩ := hone_crr k (accAt k) (bStep^[Tst - 1] (crrBitInit 0 N K))
    have hlast_step : crrBitStep (bStep^[Tst - 1] (crrBitInit 0 N K))
        (num % oddPrime (bStep^[Tst - 1] (crrBitInit 0 N K)).2.1.2.2.2) =
        bStep^[Tst] (crrBitInit 0 N K) := by
      conv_rhs => rw [show Tst = (Tst - 1) + 1 by omega, Function.iterate_succ_apply']
    rw [hlast_step, hHalt, hOut] at hse
    have hbit_eq : num.testBit K = (x / q ^ i).testBit k := by
      rw [← hnum_div, Nat.testBit_div_two_pow, Nat.add_comm]
    have hacc_succ : (accAt k + if num.testBit K = true then modPowSafe 2 k q else 0) % q =
        accAt (k + 1) := by
      rw [hbit_eq]
      dsimp only [accAt]
      rw [Finset.sum_range_succ]
      cases (x / q ^ i).testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mod_mod,
          Bool.toNat_false, zero_mul]
      · simp only [↓reduceIte, Bool.toNat_true, one_mul, modPowSafe_eq (by omega : 0 < q)]
        rw [← Nat.add_mod]
    obtain ⟨hbc_pre, hpc_pre⟩ := hbst_cap (Tst - 1) (by omega)
    obtain ⟨hbc_end, _⟩ := hbst_cap Tst le_rfl
    have hTstB : Tst * B = (Tst - 1) * B + B := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hTst_pos]
    refine ⟨bStep^[Tst] (crrBitInit 0 N K), fun t ht => ?_, hbc_end, ?_⟩
    · rcases lt_or_ge t ((Tst - 1) * B) with hlt | hge
      · exact hb_pre t hlt
      · have htB : t - (Tst - 1) * B < B := by omega
        rw [show t = (Tst - 1) * B + (t - (Tst - 1) * B) by omega, baseQReadRun_add, hs_pre]
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsb (t - (Tst - 1) * B) htB
        refine ⟨e1, by omega, ?_⟩
        rcases hst_eq : baseQReadRun cat _ (t - (Tst - 1) * B) with ⟨a1, ⟨xM0, acc0, d0⟩, bst0⟩
        rw [hst_eq] at e3 e4 e5 e6; dsimp only at e3 e4 e5 e6
        rcases e3 with rfl; subst e5 e6
        have hacc_lt : accAt k < q := Nat.mod_lt _ (by omega)
        dsimp only [BaseQReadBounded]
        exact ⟨harith.1, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, hbc_pre⟩
    · rw [hTstB, baseQReadRun_add, hs_pre, hse]
      simp only [↓reduceIte, hacc_succ]
      by_cases hk1 : k + 1 < B
      · rw [ite_eq_left hk1, ite_eq_left hk1]
      · rw [ite_eq_right hk1, ite_eq_right hk1, show k + 1 = B by omega]
  -- Chain `hone_bit` across `k = 0, 1, ..., B - 1`.
  have hchain : ∀ m' ≤ B,
      ∃ (d : ℕ) (bstEnd : CRRBitState),
        (∀ t < d,
          baseQReadDone (baseQReadRun cat (baseQReadInit q B i) t) = false ∧
          baseQReadCatIdx (baseQReadRun cat (baseQReadInit q B i) t) < B ∧
          BaseQReadBounded cap (baseQReadRun cat (baseQReadInit q B i) t)) ∧
        CRRBitBounded cap bstEnd ∧
        baseQReadRun cat (baseQReadInit q B i) d =
          if m' < B then
            ((q, B, i, E, m', 0), (0, accAt m', false), crrBitInit 0 N (E * T + m'))
          else
            ((q, B, i, E, B, 0), (0, accAt B, true), bstEnd) := by
    intro m' hm'
    induction m' with
    | zero =>
      refine ⟨0, crrBitInit 0 N (E * T), fun t ht => by omega, ?_, ?_⟩
      · have hET_le_N : E * T ≤ N := by dsimp only [N]; omega
        have hN_le_cap : N ≤ cap := by
          have := harith.2.2.2.1; dsimp only [B, T] at hN_le_max ⊢; omega
        have hprec : crrBitPrec 0 N (E * T) ≤ cap := by
          have h1 : 0 + N + E * T + 4 ≤ 2 * (B + (B + 1) * T) + 4 := by
            dsimp only [B, T] at hN_le_max hET_le_N ⊢; omega
          exact (crrBitPrec_le_poly 0 N (E * T)).trans
            ((Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h1 3)).trans harith.2.2.2.2.2.2)
        rw [crrBitInit_eq]; dsimp only [CRRBitBounded]
        exact ⟨by omega, hN_le_cap, by omega, hprec, by omega, by omega, by omega, by omega,
          by omega, by omega⟩
      · rw [ite_eq_left (show 0 < B by omega)]
        simp [baseQReadRun, baseQReadInit, accAt, hE_eq, T, N]
    | succ m' ih =>
      obtain ⟨d, _, hd_pre, _, hd_end⟩ := ih (by omega)
      have hm'lt : m' < B := by omega
      rw [ite_eq_left hm'lt] at hd_end
      obtain ⟨bstEnd, hbit_pre, hbit_bnd, hbit_end⟩ := hone_bit m' hm'lt
      set Sbit := crrBitSteps 0 N (E * T + m') * B
      refine ⟨d + Sbit, bstEnd, fun t ht => ?_, hbit_bnd, ?_⟩
      · rcases lt_or_ge t d with hlt | hge
        · exact hd_pre t hlt
        · rw [show t = d + (t - d) by omega, baseQReadRun_add, hd_end]
          exact hbit_pre (t - d) (by omega)
      · rw [baseQReadRun_add, hd_end, hbit_end]
        by_cases hm'1 : m' + 1 < B
        · rw [ite_eq_left hm'1, ite_eq_left hm'1, add_assoc]
        · rw [ite_eq_right hm'1, ite_eq_right hm'1]
  obtain ⟨Ttot, bstEnd, hpre, hbst_end, hend⟩ := hchain B le_rfl
  rw [ite_eq_right (lt_irrefl B)] at hend
  have haccB : accAt B = (x / q ^ i) % q := by
    dsimp only [accAt]
    congr 1
    have hlt : x / q ^ i < 2 ^ B := lt_of_le_of_lt (Nat.div_le_self _ _) hx2B
    have hsum := catReadNat_catWriteNat (cat := fun _ => false) (B := B) hlt
    rw [catReadNat_eq] at hsum
    simp_rw [catWriteNat_apply] at hsum
    conv_rhs => rw [← hsum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < B := Finset.mem_range.mp hj
    rw [ite_eq_left ⟨Int.natCast_nonneg j, Int.ofNat_lt.mpr hjlt⟩, Int.toNat_natCast]
  refine ⟨Ttot, by rw [hend]; rfl, fun t ht => ⟨(hpre t ht).1, (hpre t ht).2.1⟩, fun t ht => ?_, ?_⟩
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · exact (hpre t hlt).2.2
    · rw [hend]
      have hacc_lt : accAt B < q := Nat.mod_lt _ (by omega)
      dsimp only [BaseQReadBounded]
      exact ⟨harith.1, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, hbst_end⟩
  · rw [hend]; exact haccB

/-! ### Part 3: Catalytic In-Place Ripple Add/Sub Engine (`BaseQAddState`) -/

/-- State of the catalytic in-place ripple add/sub engine:
`((q, B, i, c, isSub), (b, carry, writing, yBit, done), bst)`. -/
abbrev BaseQAddState :=
  (ℕ × ℕ × ℕ × ℕ × Bool) × (ℕ × Bool × Bool × Bool × Bool) × CRRBitState

/-- Binary encoding of `BaseQAddState`. -/
@[expose] def encBaseQAddState : BaseQAddState ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encBool))))
    (encPair (encPair encNat (encPair encBool (encPair encBool (encPair encBool encBool))))
      encCRRBitState)

/-- Boundedness predicate for `BaseQAddState`. -/
@[expose] def BaseQAddBounded (cap : ℕ) (st : BaseQAddState) : Prop :=
  st.1.1 ≤ cap ∧ st.1.2.1 ≤ cap ∧ st.1.2.2.1 ≤ cap ∧ st.1.2.2.2.1 ≤ cap ∧
  st.2.1.1 ≤ cap ∧ CRRBitBounded cap st.2.2

theorem BaseQAddBounded_iff (cap : ℕ) (st : BaseQAddState) :
    BaseQAddBounded cap st ↔
      st.1.1 ≤ cap ∧ st.1.2.1 ≤ cap ∧ st.1.2.2.1 ≤ cap ∧ st.1.2.2.2.1 ≤ cap ∧
      st.2.1.1 ≤ cap ∧ CRRBitBounded cap st.2.2 := Iff.rfl

theorem length_encBaseQAddState_of_bounded {cap : ℕ} {st : BaseQAddState}
    (hb : BaseQAddBounded cap st) :
    (encBaseQAddState st).length ≤ 256 * (encNat cap).length + 512 := by
  rcases st with ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩, bst⟩
  dsimp only [BaseQAddBounded] at hb
  have h2 := length_encNat_mono hb.2.2.2.2.1
  have h3 := length_encCRRBitState_of_bounded hb.2.2.2.2.2
  have ha1 := length_encNat_mono hb.1; have ha2 := length_encNat_mono hb.2.1
  have ha3 := length_encNat_mono hb.2.2.1; have ha4 := length_encNat_mono hb.2.2.2.1
  change (encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encBool))))
    (encPair (encPair encNat (encPair encBool (encPair encBool (encPair encBool encBool))))
      encCRRBitState) ((a1, a2, a3, a4, a5), (b1, b2, b3, b4, b5), bst)).length ≤ _
  rw [length_encPair, length_encPair, length_encPair, length_encPair, length_encPair,
    length_encPair, length_encPair, length_encPair, length_encPair, length_encPair]
  simp only [encBool_apply, List.length_singleton]
  omega

/-- Initialize `BaseQAddState` to add or subtract `c * q ^ i` on `B` catalytic bits. -/
@[expose] def baseQAddInit (q B i c : ℕ) (isSub : Bool) : BaseQAddState :=
  ((q, B, i, c, isSub), (0, false, false, false, false), crrBitInit 0 B 0)

theorem baseQAddInit_eq (q B i c : ℕ) (isSub : Bool) :
    baseQAddInit q B i c isSub =
      ((q, B, i, c, isSub), (0, false, false, false, false), crrBitInit 0 B 0) := rfl

/-- Catalytic bit index accessed by `BaseQAddState`. -/
@[expose] def baseQAddCatIdx (st : BaseQAddState) : ℕ :=
  if st.2.1.2.2.1 then st.2.1.1 else 0

theorem baseQAddCatIdx_eq (st : BaseQAddState) :
    baseQAddCatIdx st = if st.2.1.2.2.1 then st.2.1.1 else 0 := rfl

/-- Completion flag of `BaseQAddState`. -/
@[expose] def baseQAddDone (st : BaseQAddState) : Bool :=
  st.2.1.2.2.2.2

theorem baseQAddDone_eq (st : BaseQAddState) : baseQAddDone st = st.2.1.2.2.2.2 := rfl

/-- Catalytic bit written by `BaseQAddState` given the current bit `cb`. -/
@[expose] def baseQAddCatWrite (st : BaseQAddState) (cb : Bool) : Bool :=
  if !st.2.1.2.2.2.2 && st.2.1.2.2.1 then
    if st.1.2.2.2.2 then (rippleSubBit cb st.2.1.2.2.2.1 st.2.1.2.1).1
    else (rippleAddBit cb st.2.1.2.2.2.1 st.2.1.2.1).1
  else cb

/-- One workspace transition step of `BaseQAddState`. -/
@[expose] def baseQAddStep (st : BaseQAddState) (cb : Bool) : BaseQAddState :=
  let (q, B, i, c, isSub) := st.1
  let (b, carry, writing, yBit, done) := st.2.1
  let bst := st.2.2
  if done then st
  else if !writing then
    let p := nthOddPrime bst.2.1.2.2.2
    let yMod := (c * modPowSafe q i p) % p
    let bst' := crrBitStep bst yMod
    if crrBitHalted bst' then
      ((q, B, i, c, isSub), (b, carry, true, crrBitOut bst', false), bst')
    else
      ((q, B, i, c, isSub), (b, carry, false, false, false), bst')
  else
    let carry' :=
      if isSub then (rippleSubBit cb yBit carry).2 else (rippleAddBit cb yBit carry).2
    if b + 1 < B then
      ((q, B, i, c, isSub), (b + 1, carry', false, false, false), crrBitInit 0 B (b + 1))
    else
      ((q, B, i, c, isSub), (B, carry', false, false, true), bst)

/-- Single joint `(state, cat)` transition step of `BaseQAddState`. -/
@[expose] def baseQAddStepCfg (cfg : BaseQAddState × (ℤ → Bool)) : BaseQAddState × (ℤ → Bool) :=
  if baseQAddDone cfg.1 then cfg
  else
    let idx := baseQAddCatIdx cfg.1
    let cb := cfg.2 (idx : ℤ)
    (baseQAddStep cfg.1 cb, Function.update cfg.2 (idx : ℤ) (baseQAddCatWrite cfg.1 cb))

theorem baseQAddStepCfg_of_not_done {cfg : BaseQAddState × (ℤ → Bool)}
    (h : baseQAddDone cfg.1 = false) :
    baseQAddStepCfg cfg =
      (baseQAddStep cfg.1 (cfg.2 (baseQAddCatIdx cfg.1 : ℤ)),
       Function.update cfg.2 (baseQAddCatIdx cfg.1 : ℤ)
         (baseQAddCatWrite cfg.1 (cfg.2 (baseQAddCatIdx cfg.1 : ℤ)))) := by
  simp [baseQAddStepCfg, h]

/-- Joint `(state, cat)` transition of `BaseQAddState` for `t` steps. -/
@[expose] def baseQAddRun (st : BaseQAddState) (cat : ℤ → Bool) (t : ℕ) :
    BaseQAddState × (ℤ → Bool) :=
  baseQAddStepCfg^[t] (st, cat)

theorem baseQAddRun_zero (st : BaseQAddState) (cat : ℤ → Bool) :
    baseQAddRun st cat 0 = (st, cat) := rfl

theorem baseQAddRun_succ (st : BaseQAddState) (cat : ℤ → Bool) (t : ℕ) :
    baseQAddRun st cat (t + 1) = baseQAddStepCfg (baseQAddRun st cat t) :=
  Function.iterate_succ_apply' _ _ _

theorem baseQAddRun_add (st : BaseQAddState) (cat : ℤ → Bool) (a b : ℕ) :
    baseQAddRun st cat (a + b) =
      baseQAddRun (baseQAddRun st cat a).1 (baseQAddRun st cat a).2 b := by
  unfold baseQAddRun; rw [add_comm, Function.iterate_add_apply]

theorem baseQAddInit_inSpace :
    ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ × ℕ) × Bool => baseQAddInit p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair encNat4 encBool) encBaseQAddState fun p => (encPair encNat4 encBool p).length := by
  have h1 := fst encNat4 encBool; have hsub := snd encNat4 encBool
  have hq := fst' h1; have hB := fst' (snd' h1)
  have hi := fst' (snd' (snd' h1)); have hc := snd' (snd' (snd' h1))
  have hbst := budget_crrBitInit (bNatConst 0) hB (bNatConst 0)
  exact budget_prod
    (budget_prod hq (budget_prod hB (budget_prod hi (budget_prod hc hsub))))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod (bBoolConst false)
      (budget_prod (bBoolConst false) (budget_prod (bBoolConst false) (bBoolConst false))))) hbst)

theorem budget_baseQAddInit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {q B i c : α → ℕ} {isSub : α → Bool} (hq : ComputableInSpace q encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs) (hi : ComputableInSpace i encIn encNat Bs)
    (hc : ComputableInSpace c encIn encNat Bs) (hsub : ComputableInSpace isSub encIn encBool Bs) :
    ComputableInSpace (fun x => baseQAddInit (q x) (B x) (i x) (c x) (isSub x))
      encIn encBaseQAddState Bs :=
  (budget_comp_linear
    (g := fun p : (ℕ × ℕ × ℕ × ℕ) × Bool => baseQAddInit p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    baseQAddInit_inSpace
    (budget_prod (budget_prod hq (budget_prod hB (budget_prod hi hc))) hsub)).of_enc_eq fun _ => rfl

theorem baseQAddCatWrite_inSpace :
    ComputableInSpace (fun p : BaseQAddState × Bool => baseQAddCatWrite p.1 p.2)
      (encPair encBaseQAddState encBool) encBool
      fun p => (encPair encBaseQAddState encBool p).length := by
  have hst := fst encBaseQAddState encBool; have hcb := snd encBaseQAddState encBool
  have hsub := snd' (snd' (snd' (snd' (fst' hst))))
  have h21 := fst' (snd' hst)
  have hcarry := fst' (snd' h21)
  have hwr := fst' (snd' (snd' h21))
  have hyb := fst' (snd' (snd' (snd' h21)))
  have hdone := snd' (snd' (snd' (snd' h21)))
  have hbit := budget_finite (encC := encBool)
    (fun t : (Bool × Bool × Bool) × (Bool × Bool × Bool) =>
      let (cb, yBit, carry) := t.1
      let (isSub, wr, done) := t.2
      if !done && wr then
        if isSub then (rippleSubBit cb yBit carry).1 else (rippleAddBit cb yBit carry).1
      else cb)
    (budget_prod (budget_prod hcb (budget_prod hyb hcarry))
      (budget_prod hsub (budget_prod hwr hdone)))
  exact hbit.of_enc_eq fun _ => rfl

theorem baseQAddStep_inSpace :
    ComputableInSpace (fun p : BaseQAddState × Bool => baseQAddStep p.1 p.2)
      (encPair encBaseQAddState encBool) encBaseQAddState
      fun p => (encPair encBaseQAddState encBool p).length := by
  have hst := fst encBaseQAddState encBool; have hcb := snd encBaseQAddState encBool
  have h1 := fst' hst; have h2 := snd' hst
  have h21 := fst' h2; have hbst := snd' h2
  have hq := fst' h1; have hB := fst' (snd' h1)
  have hi := fst' (snd' (snd' h1)); have hc := fst' (snd' (snd' (snd' h1)))
  have hsub := snd' (snd' (snd' (snd' h1)))
  have hb := fst' h21; have hcarry := fst' (snd' h21)
  have hwr := fst' (snd' (snd' h21)); have hyb := fst' (snd' (snd' (snd' h21)))
  have hdone := snd' (snd' (snd' (snd' h21)))
  have hreq := snd' (snd' (snd' (fst' (snd' hbst))))
  have hp := budget_nthOddPrime hreq
  have hyM := budget_natMod (budget_natMul hc (budget_modPowSafe hq hi hp)) hp
  have hbst' := budget_crrBitStep hbst hyM
  have hhalted := budget_natLt (bNatConst 1) (fst' (fst' (snd' hbst')))
  have hout := snd' (snd' (snd' (snd' hbst')))
  have hcarry' := budget_finite (encC := encBool)
    (fun t : Bool × Bool × Bool × Bool =>
      let (isSub, cb, yBit, carry) := t
      if isSub then (rippleSubBit cb yBit carry).2 else (rippleAddBit cb yBit carry).2)
    (budget_prod hsub (budget_prod hcb (budget_prod hyb hcarry)))
  have hnextBst := budget_crrBitInit (bNatConst 0) hB (budget_natSucc hb)
  have hmk (hb' : BaseQAddState × Bool → ℕ)
      (hc' hw' hy' hd' : BaseQAddState × Bool → Bool)
      (hbf : BaseQAddState × Bool → CRRBitState)
      (cb' : ComputableInSpace hb' (encPair encBaseQAddState encBool) encNat
        fun p => (encPair encBaseQAddState encBool p).length)
      (cc' : ComputableInSpace hc' (encPair encBaseQAddState encBool) encBool
        fun p => (encPair encBaseQAddState encBool p).length)
      (cw' : ComputableInSpace hw' (encPair encBaseQAddState encBool) encBool
        fun p => (encPair encBaseQAddState encBool p).length)
      (cy' : ComputableInSpace hy' (encPair encBaseQAddState encBool) encBool
        fun p => (encPair encBaseQAddState encBool p).length)
      (cd' : ComputableInSpace hd' (encPair encBaseQAddState encBool) encBool
        fun p => (encPair encBaseQAddState encBool p).length)
      (cbf : ComputableInSpace hbf (encPair encBaseQAddState encBool) encCRRBitState
        fun p => (encPair encBaseQAddState encBool p).length) :=
    budget_prod h1 (budget_prod (budget_prod cb' (budget_prod cc' (budget_prod cw'
      (budget_prod cy' cd')))) cbf)
  have hbrHaltCrr := hmk _ _ _ _ _ _ hb hcarry (bBoolConst true) hout (bBoolConst false) hbst'
  have hbrContCrr := hmk _ _ _ _ _ _ hb hcarry (bBoolConst false) (bBoolConst false)
    (bBoolConst false) hbst'
  have hbrNextB := hmk _ _ _ _ _ _ (budget_natSucc hb) hcarry' (bBoolConst false) (bBoolConst false)
    (bBoolConst false) hnextBst
  have hbrDone := hmk _ _ _ _ _ _ hB hcarry' (bBoolConst false) (bBoolConst false) (bBoolConst true)
    hbst
  have hfull := budget_ite hdone hst
    (budget_ite (budget_finite (encC := encBool) (fun b : Bool => !b) hwr)
      (budget_ite hhalted hbrHaltCrr hbrContCrr)
      (budget_ite (budget_natLt (budget_natSucc hb) hB) hbrNextB hbrDone))
  refine hfull.of_enc_eq fun p => ?_
  rcases p with ⟨⟨⟨q, B, i, c, isSub⟩, ⟨b, carry, wr, yb, done⟩, bst⟩, cb⟩
  dsimp only [baseQAddStep]
  rw [crrBitHalted_eq, crrBitOut_eq]
  by_cases hd : done = true
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    cases wr
    · simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq]
      by_cases hh : 2 ≤ (crrBitStep bst
          (c * modPowSafe q i (nthOddPrime bst.2.1.2.2.2) % nthOddPrime bst.2.1.2.2.2)).2.1.1
      · have hh1 : 1 < (crrBitStep bst
            (c * modPowSafe q i (nthOddPrime bst.2.1.2.2.2) % nthOddPrime bst.2.1.2.2.2)).2.1.1 :=
          by omega
        simp only [hh, hh1, ↓reduceIte]
      · have hh1 : ¬ 1 < (crrBitStep bst
            (c * modPowSafe q i (nthOddPrime bst.2.1.2.2.2) % nthOddPrime bst.2.1.2.2.2)).2.1.1 :=
          by omega
        simp only [hh, hh1, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hb1 : b + 1 < B <;> simp [hb1]

theorem budget_baseQAddStep {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → BaseQAddState} {cb : α → Bool}
    (hst : ComputableInSpace st encIn encBaseQAddState Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => baseQAddStep (st x) (cb x)) encIn encBaseQAddState Bs :=
  (budget_comp_linear (g := fun p : BaseQAddState × Bool => baseQAddStep p.1 p.2)
    baseQAddStep_inSpace (budget_prod hst hcb)).of_enc_eq fun _ => rfl

theorem budget_baseQAddCatWrite {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → BaseQAddState} {cb : α → Bool}
    (hst : ComputableInSpace st encIn encBaseQAddState Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => baseQAddCatWrite (st x) (cb x)) encIn encBool Bs :=
  (budget_comp_linear (g := fun p : BaseQAddState × Bool => baseQAddCatWrite p.1 p.2)
    baseQAddCatWrite_inSpace (budget_prod hst hcb)).of_enc_eq fun _ => rfl

/-- **Correctness of `BaseQAddState`**: executes in-place ripple addition `x + c * q ^ i`
(if `isSub = false` and `x + c * q ^ i < 2 ^ B`) or ripple subtraction `x - c * q ^ i`
(if `isSub = true` and `c * q ^ i ≤ x`) directly on catalytic cells `0 .. B - 1`, keeping all
fields `≤ baseQFieldCap q m`. -/
theorem baseQAdd_correct {q m i c : ℕ} (isSub : Bool) (hq : 2 ≤ q) (hm : 1 ≤ m) (hi : i < m)
    (hc : c < q) (cat : ℤ → Bool) (hx : catReadNat cat (baseQBits q m) < q ^ m)
    (hvalid : if isSub then c * q ^ i ≤ catReadNat cat (baseQBits q m)
      else catReadNat cat (baseQBits q m) + c * q ^ i < 2 ^ baseQBits q m) :
    let B := baseQBits q m
    let x := catReadNat cat B
    let st0 := baseQAddInit q B i c isSub
    ∃ T,
      baseQAddDone (baseQAddRun st0 cat T).1 = true ∧
      (∀ t < T, baseQAddDone (baseQAddRun st0 cat t).1 = false ∧
        baseQAddCatIdx (baseQAddRun st0 cat t).1 < B) ∧
      (∀ t ≤ T, BaseQAddBounded (baseQFieldCap q m) (baseQAddRun st0 cat t).1) ∧
      (baseQAddRun st0 cat T).2 =
        catWriteNat cat B (if isSub then x - c * q ^ i else x + c * q ^ i) := by
  dsimp only
  set B := baseQBits q m
  set x := catReadNat cat B
  set y := c * q ^ i
  set cap := baseQFieldCap q m
  have hBpos : 1 ≤ B := baseQBits_pos hq hm
  have hqm_le : q ^ m ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (q ^ m)
  have hx2B : x < 2 ^ B := lt_of_lt_of_le hx hqm_le
  have hy_lt : y < 2 ^ B := by
    have hy_qm : y < q ^ m := by
      calc c * q ^ i < q * q ^ i := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by omega))
        _ = q ^ (i + 1) := by rw [pow_succ']
        _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hi
    exact lt_of_lt_of_le hy_qm hqm_le
  have harith := baseQFieldCap_arith hq hm
  dsimp only at harith
  have hB_le_N : B ≤ B + (B + 1) * (2 * B + 2) := Nat.le_add_right _ _
  -- One bit `b < B`: `crrBitSteps 0 B b` non-writing steps + 1 writing step at cell `b`.
  have hone_bit : ∀ (b : ℕ) (hb : b < B) (carry : Bool) (catCur : ℤ → Bool),
      catCur (b : ℤ) = x.testBit b →
      let Tbit := crrBitSteps 0 B b + 1
      let stStart : BaseQAddState :=
        ((q, B, i, c, isSub), (b, carry, false, false, false), crrBitInit 0 B b)
      let resBit := if isSub then rippleSubBit (x.testBit b) (y.testBit b) carry
        else rippleAddBit (x.testBit b) (y.testBit b) carry
      ∃ bstEnd,
        (∀ t < Tbit,
          baseQAddDone (baseQAddRun stStart catCur t).1 = false ∧
          baseQAddCatIdx (baseQAddRun stStart catCur t).1 < B ∧
          BaseQAddBounded cap (baseQAddRun stStart catCur t).1) ∧
        CRRBitBounded cap bstEnd ∧
        baseQAddRun stStart catCur Tbit =
          (if b + 1 < B then
             ((q, B, i, c, isSub), (b + 1, resBit.2, false, false, false), crrBitInit 0 B (b + 1))
           else
             ((q, B, i, c, isSub), (B, resBit.2, false, false, true), bstEnd),
           Function.update catCur (b : ℤ) resBit.1) := by
    intro b hb carry catCur hcatb
    dsimp only
    set Tst := crrBitSteps 0 B b
    let bStep : CRRBitState → CRRBitState := fun st => crrBitStep st (y % oddPrime st.2.1.2.2.2)
    obtain ⟨hpreH, hHalt, hOut, hBnd⟩ :=
      crrBitEngine_correct (base := 0) (N := B) (K := b) (x := y)
        (res := fun idx => y % oddPrime idx) hy_lt (fun _ _ => by simp only [zero_add])
    have hTst_pos : 0 < Tst := by
      dsimp only [Tst]; rw [crrBitSteps_eq]
      have h1 : 0 < crrBitPrec 0 B b := lt_of_lt_of_le (by omega) (crrBitPrec_ge 0 B b)
      have h2 : 0 < crrBitColLen B b := by
        rw [crrBitColLen_eq]
        have h0 : 0 ∈ Finset.range (B + 4) := Finset.mem_range.mpr (by omega)
        have := Finset.single_le_sum (f := fun j => (j + 1) * (b + 1))
          (fun _ _ => Nat.zero_le _) h0
        omega
      positivity
    have hbst_cap : ∀ r ≤ Tst, CRRBitBounded cap (bStep^[r] (crrBitInit 0 B b)) := by
      intro r hr
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hBnd r hr
      have hprec : crrBitPrec 0 B b ≤ cap :=
        (crrBitPrec_le_poly 0 B b).trans
          ((Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (by omega) 3)).trans
            harith.2.2.2.2.2.2)
      have hcol : crrBitColLen B b + 2 ≤ cap := by
        have hc' := crrBitColLen_le B b
        have h1 : (B + 4) ^ 2 * (b + 1) ≤
            (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 4) ^ 2 *
            (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 1) := by
          dsimp only [B] at hB_le_N ⊢
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
        have h5 := harith.2.2.2.2.1; dsimp only [cap]; omega
      have hidx_cap : (bStep^[r] (crrBitInit 0 B b)).2.1.2.2.2 ≤ cap := by
        have h1 : (B + 4) * (b + 1) ≤
            (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 4) ^ 2 *
            (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 1) := by
          dsimp only [B] at hB_le_N ⊢
          have : (baseQBits q m + 4) ≤
              (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 4) ^ 2 :=
            (show baseQBits q m + 4 ≤
              baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2) + 4 by omega).trans
              (Nat.le_self_pow (by decide) _)
          exact Nat.mul_le_mul this (by omega)
        have h5 := harith.2.2.2.2.1; dsimp only [cap, bStep] at b5 ⊢; omega
      dsimp only [CRRBitBounded]
      rw [b1]; dsimp only [bStep] at b2 b3 b4 b5 b6 b7 hidx_cap ⊢
      exact ⟨by omega, by omega, by omega, hprec, by omega, by omega, by omega, hidx_cap,
        by omega, by omega⟩
    have hymod : ∀ idx, (c * modPowSafe q i (oddPrime idx)) % oddPrime idx = y % oddPrime idx := by
      intro idx
      have hp := (oddPrime_prime idx).pos
      rw [modPowSafe_eq hp, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hrunCrr : ∀ r < Tst,
        baseQAddRun ((q, B, i, c, isSub), (b, carry, false, false, false), crrBitInit 0 B b)
          catCur r =
        (((q, B, i, c, isSub), (b, carry, false, false, false), bStep^[r] (crrBitInit 0 B b)),
          catCur) := by
      intro r hr; induction r with
      | zero => rfl
      | succ r ih =>
        rw [baseQAddRun_succ, ih (by omega)]
        dsimp only [baseQAddStepCfg, baseQAddDone, baseQAddCatIdx, baseQAddCatWrite, baseQAddStep]
        simp only [Bool.false_eq_true, Bool.not_false, Bool.and_false, ↓reduceIte]
        rw [Function.update_eq_self, nthOddPrime_eq, hymod]
        have hstepEq : crrBitStep (bStep^[r] (crrBitInit 0 B b))
            (y % oddPrime (bStep^[r] (crrBitInit 0 B b)).2.1.2.2.2) =
            bStep^[r + 1] (crrBitInit 0 B b) :=
          (Function.iterate_succ_apply' bStep r (crrBitInit 0 B b)).symm
        rw [hstepEq, hpreH (r + 1) hr]; rfl
    have hready : baseQAddRun ((q, B, i, c, isSub), (b, carry, false, false, false),
        crrBitInit 0 B b) catCur Tst =
        (((q, B, i, c, isSub), (b, carry, true, y.testBit b, false),
          bStep^[Tst] (crrBitInit 0 B b)), catCur) := by
      have h := baseQAddRun_succ
        ((q, B, i, c, isSub), (b, carry, false, false, false), crrBitInit 0 B b) catCur (Tst - 1)
      rw [Nat.sub_add_cancel hTst_pos] at h
      rw [h, hrunCrr (Tst - 1) (by omega)]
      dsimp only [baseQAddStepCfg, baseQAddDone, baseQAddCatIdx, baseQAddCatWrite, baseQAddStep]
      simp only [Bool.false_eq_true, Bool.not_false, Bool.and_false, ↓reduceIte]
      rw [Function.update_eq_self, nthOddPrime_eq, hymod]
      have hlast : crrBitStep (bStep^[Tst - 1] (crrBitInit 0 B b))
          (y % oddPrime (bStep^[Tst - 1] (crrBitInit 0 B b)).2.1.2.2.2) =
          bStep^[Tst] (crrBitInit 0 B b) := by
        conv_rhs => rw [show Tst = (Tst - 1) + 1 by omega, Function.iterate_succ_apply']
      rw [hlast, hHalt, hOut]; rfl
    refine ⟨bStep^[Tst] (crrBitInit 0 B b), fun t ht => ?_, hbst_cap Tst le_rfl, ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · rw [hrunCrr t hlt]
        refine ⟨rfl, ?_, ?_⟩
        · dsimp only [baseQAddCatIdx]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · dsimp only [BaseQAddBounded]
          exact ⟨harith.1, by omega, by omega, by omega, by omega, hbst_cap t hlt.le⟩
      · rw [hready]
        refine ⟨rfl, by dsimp only [baseQAddCatIdx]; exact hb, ?_⟩
        dsimp only [BaseQAddBounded]
        exact ⟨harith.1, by omega, by omega, by omega, by omega, hbst_cap Tst le_rfl⟩
    · rw [baseQAddRun_succ, hready]
      dsimp only [baseQAddStepCfg, baseQAddDone, baseQAddCatIdx, baseQAddCatWrite, baseQAddStep]
      simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_true, ↓reduceIte]
      rw [hcatb]
      cases isSub <;> simp
  -- Chain `hone_bit` over `k = 0 .. B`, tracking `rippleAddRun` / `rippleSubRun`.
  let runAt (k : ℕ) : (ℤ → Bool) × Bool :=
    if isSub then rippleSubRun x y k cat else rippleAddRun x y k cat
  have hrunAt_out : ∀ k ≤ B, ∀ z : ℤ, ¬ (0 ≤ z ∧ z < (k : ℤ)) → (runAt k).1 z = cat z := by
    intro k _ z hz
    dsimp only [runAt]
    cases isSub
    · exact (rippleAddRun_inv x y cat k).2 z hz
    · exact (rippleSubRun_inv x y cat k).2 z hz
  have hchain : ∀ k ≤ B,
      ∃ (d : ℕ) (bstEnd : CRRBitState),
        (∀ t < d,
          baseQAddDone (baseQAddRun (baseQAddInit q B i c isSub) cat t).1 = false ∧
          baseQAddCatIdx (baseQAddRun (baseQAddInit q B i c isSub) cat t).1 < B ∧
          BaseQAddBounded cap (baseQAddRun (baseQAddInit q B i c isSub) cat t).1) ∧
        CRRBitBounded cap bstEnd ∧
        baseQAddRun (baseQAddInit q B i c isSub) cat d =
          (if k < B then
             ((q, B, i, c, isSub), (k, (runAt k).2, false, false, false), crrBitInit 0 B k)
           else
             ((q, B, i, c, isSub), (B, (runAt B).2, false, false, true), bstEnd),
           (runAt k).1) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨0, crrBitInit 0 B 0, fun t ht => by omega, ?_, ?_⟩
      · have hprec : crrBitPrec 0 B 0 ≤ cap :=
          (crrBitPrec_le_poly 0 B 0).trans
            ((Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (by omega) 3)).trans
              harith.2.2.2.2.2.2)
        rw [crrBitInit_eq]; dsimp only [CRRBitBounded]
        exact ⟨by omega, by omega, by omega, hprec, by omega, by omega, by omega, by omega,
          by omega, by omega⟩
      · rw [ite_eq_left (show 0 < B by omega)]
        cases isSub <;> rfl
    | succ k ih =>
      obtain ⟨d, _, hd_pre, _, hd_end⟩ := ih (by omega)
      have hklt : k < B := by omega
      rw [ite_eq_left hklt] at hd_end
      have hcatk : (runAt k).1 (k : ℤ) = x.testBit k := by
        rw [hrunAt_out k (by omega) (k : ℤ) (by omega), catReadNat_testBit cat hklt]
      obtain ⟨bstEnd, hbit_pre, hbit_bnd, hbit_end⟩ :=
        hone_bit k hklt (runAt k).2 (runAt k).1 hcatk
      set Tbit := crrBitSteps 0 B k + 1
      refine ⟨d + Tbit, bstEnd, fun t ht => ?_, hbit_bnd, ?_⟩
      · rcases lt_or_ge t d with hlt | hge
        · exact hd_pre t hlt
        · rw [show t = d + (t - d) by omega, baseQAddRun_add, hd_end]
          exact hbit_pre (t - d) (by omega)
      · rw [baseQAddRun_add, hd_end, hbit_end]
        have hstepRun : runAt (k + 1) =
            (Function.update (runAt k).1 (k : ℤ)
              (if isSub then (rippleSubBit (x.testBit k) (y.testBit k) (runAt k).2).1
               else (rippleAddBit (x.testBit k) (y.testBit k) (runAt k).2).1),
             if isSub then (rippleSubBit (x.testBit k) (y.testBit k) (runAt k).2).2
             else (rippleAddBit (x.testBit k) (y.testBit k) (runAt k).2).2) := by
          cases isSub <;> simp [runAt, rippleAddRun_succ, rippleSubRun_succ]
        by_cases hk1 : k + 1 < B
        · rw [ite_eq_left hk1, ite_eq_left hk1, hstepRun]; cases isSub <;> rfl
        · have hEqB : k + 1 = B := by omega
          rw [ite_eq_right hk1, ite_eq_right hk1, ← hEqB, hstepRun]; cases isSub <;> rfl
  obtain ⟨Ttot, bstEnd, hpre, hbst_end, hend⟩ := hchain B le_rfl
  rw [ite_eq_right (lt_irrefl B)] at hend
  refine ⟨Ttot, by rw [hend]; rfl, fun t ht => ⟨(hpre t ht).1, (hpre t ht).2.1⟩, fun t ht => ?_, ?_⟩
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · exact (hpre t hlt).2.2
    · rw [hend]
      dsimp only [BaseQAddBounded]
      exact ⟨harith.1, by omega, by omega, by omega, by omega, hbst_end⟩
  · rw [hend]
    dsimp only [runAt]
    cases isSub
    · simp only [Bool.false_eq_true, ↓reduceIte] at hvalid ⊢
      exact rippleAddRun_eq cat hvalid
    · simp only [↓reduceIte] at hvalid ⊢
      exact rippleSubRun_eq cat hvalid hx2B

end Papers.arxiv_2602_21088
