module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kebande, "Neural Stringology Based
   Cryptanalysis of EChaCha20", arXiv:2604.13289, https://arxiv.org/abs/2604.13289. Original
   paper copyright (c) 2026 Victor Kebande, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Defs
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
import Cslib.Crypto.Primitives.PRG.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# EChaCha20 Extended Quarter-Round Function and Keystream Generator

Formalizes the six-word Add-Rotate-XOR (ARX) extended quarter-round function (`QR-Fs`) of
EChaCha20 (`main.tex:126-141`, Section II.B of `arXiv:2604.13289`) and the deterministic keystream
generator carrier `𝒢(K, N) → S` (`main.tex:228-233, 275-280, 307-311, 398-410`) built on
`Cslib.Crypto.PRG.Generator` and `Cslib.BitString`.

## Main definitions

- `SixWordBlock`: a six-word `w`-bit internal state block `(w0, w1, w2, w3, w4, w5)`.
- `extendedQuarterRoundGen`: parameterized six-word ARX quarter-round transformation.
- `extendedQuarterRound`: the 32-bit EChaCha20 extended quarter-round function with left-rotation
  constants `(2, 4, 7, 8, 12, 16)`.
- `extendedQuarterRoundInv`: the explicit inverse of `extendedQuarterRound`.
- `KeystreamGenerator`: a deterministic stream-cipher keystream generator
  `{0,1}^κ × {0,1}^ν → {0,1}^n` modeled directly as a `Cslib.Crypto.PRG.Generator`.
- `EChaCha20Generator`: specialization to EChaCha20's 256-bit key and 128-bit nonce.

## Main results

- `extendedQuarterRoundGen_bijective`, `extendedQuarterRound_bijective`: the extended quarter-round
  function is a bijection on six-word blocks, with explicit inverse `extendedQuarterRoundInv`.
- `uniform_map_extendedQuarterRound_iter`: any `r`-round iterate of `extendedQuarterRound`
  preserves the uniform distribution over 32-bit six-word blocks.
- `echacha20_isExpanding`, `echacha20_not_secure_zero`: any deterministic EChaCha20 keystream
  generator producing more than 384 bits (in particular `n = 2 ^ 16`) is expanding and cannot be
  perfectly uniform against unbounded adversaries.

## Implementation notes

The equations in `main.tex:131-136` typeset `\ll` while the immediately following legend
(`main.tex:140-141`) explicitly defines the operator as left rotation by `r` bits (`\lll r`).
`extendedQuarterRound` follows that legend via `BitVec.rotateLeft`, while `extendedQuarterRoundGen`
establishes bijectivity uniformly for arbitrary mixing maps (covering both cyclic left rotation and
logical left shift).
-/

public section

namespace Papers.arxiv_2604_13289

open Cslib Cslib.Crypto.PRG Cslib.Probability.PMF

/-- A six-word block of `w`-bit words `(w0, w1, w2, w3, w4, w5)`, modeling the six-word input and
output tuples of the EChaCha20 extended quarter-round function (`main.tex:126-129`). -/
@[ext]
structure SixWordBlock (w : ℕ) where
  /-- Word `0` (`y_0` / `z_0`). -/
  w0 : BitVec w
  /-- Word `1` (`y_1` / `z_1`). -/
  w1 : BitVec w
  /-- Word `2` (`y_2` / `z_2`). -/
  w2 : BitVec w
  /-- Word `3` (`y_3` / `z_3`). -/
  w3 : BitVec w
  /-- Word `4` (`y_4` / `z_4`). -/
  w4 : BitVec w
  /-- Word `5` (`y_5` / `z_5`). -/
  w5 : BitVec w
deriving DecidableEq

namespace SixWordBlock

/-- Equivalence between `SixWordBlock w` and a sixfold product of `Fin (2 ^ w)`. -/
def equivFinProd (w : ℕ) :
    SixWordBlock w ≃
      Fin (2 ^ w) × Fin (2 ^ w) × Fin (2 ^ w) × Fin (2 ^ w) × Fin (2 ^ w) × Fin (2 ^ w) where
  toFun b := (b.w0.toFin, b.w1.toFin, b.w2.toFin, b.w3.toFin, b.w4.toFin, b.w5.toFin)
  invFun t :=
    ⟨BitVec.ofFin t.1, BitVec.ofFin t.2.1, BitVec.ofFin t.2.2.1,
      BitVec.ofFin t.2.2.2.1, BitVec.ofFin t.2.2.2.2.1, BitVec.ofFin t.2.2.2.2.2⟩
  left_inv b := by
    apply SixWordBlock.ext <;> simp
  right_inv t := by
    rcases t with ⟨a0, a1, a2, a3, a4, a5⟩
    simp

instance instZero (w : ℕ) : Zero (SixWordBlock w) :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

instance instInhabited (w : ℕ) : Inhabited (SixWordBlock w) :=
  ⟨0⟩

instance instFintype (w : ℕ) : Fintype (SixWordBlock w) :=
  Fintype.ofEquiv _ (equivFinProd w).symm

/-- The all-zero six-word block has zero in every coordinate. -/
@[simp]
theorem zero_w0 (w : ℕ) : (0 : SixWordBlock w).w0 = 0 := rfl

/-- The all-zero six-word block has zero in coordinate `w1`. -/
@[simp]
theorem zero_w1 (w : ℕ) : (0 : SixWordBlock w).w1 = 0 := rfl

/-- The all-zero six-word block has zero in coordinate `w2`. -/
@[simp]
theorem zero_w2 (w : ℕ) : (0 : SixWordBlock w).w2 = 0 := rfl

/-- The all-zero six-word block has zero in coordinate `w3`. -/
@[simp]
theorem zero_w3 (w : ℕ) : (0 : SixWordBlock w).w3 = 0 := rfl

/-- The all-zero six-word block has zero in coordinate `w4`. -/
@[simp]
theorem zero_w4 (w : ℕ) : (0 : SixWordBlock w).w4 = 0 := rfl

/-- The all-zero six-word block has zero in coordinate `w5`. -/
@[simp]
theorem zero_w5 (w : ℕ) : (0 : SixWordBlock w).w5 = 0 := rfl

end SixWordBlock

/-- Parameterized six-word ARX quarter-round transformation (`main.tex:131-136`) with arbitrary word
width `w` and six word-mixing functions `rot 0, ..., rot 5`. -/
def extendedQuarterRoundGen {w : ℕ} (rot : Fin 6 → BitVec w → BitVec w)
    (y : SixWordBlock w) : SixWordBlock w :=
  let z1 := y.w1 ^^^ rot 0 (y.w0 + y.w5)
  let z2 := y.w2 ^^^ rot 1 (z1 + y.w3)
  let z3 := y.w3 ^^^ rot 2 (z2 + y.w4)
  let z4 := y.w4 ^^^ rot 3 (z3 + y.w0)
  let z5 := y.w5 ^^^ rot 4 (z4 + z1)
  let z0 := y.w0 ^^^ rot 5 (z5 + z2)
  ⟨z0, z1, z2, z3, z4, z5⟩

/-- Explicit inverse of `extendedQuarterRoundGen`, unwinding the six XOR-addition equations in
reverse order `(z0, z5, z4, z3, z2, z1)`. -/
def extendedQuarterRoundInvGen {w : ℕ} (rot : Fin 6 → BitVec w → BitVec w)
    (z : SixWordBlock w) : SixWordBlock w :=
  let y0 := z.w0 ^^^ rot 5 (z.w5 + z.w2)
  let y5 := z.w5 ^^^ rot 4 (z.w4 + z.w1)
  let y4 := z.w4 ^^^ rot 3 (z.w3 + y0)
  let y3 := z.w3 ^^^ rot 2 (z.w2 + y4)
  let y2 := z.w2 ^^^ rot 1 (z.w1 + y3)
  let y1 := z.w1 ^^^ rot 0 (y0 + y5)
  ⟨y0, y1, y2, y3, y4, y5⟩

private theorem bitVec_xor_cancel_right {w : ℕ} (a b : BitVec w) :
    (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- `extendedQuarterRoundInvGen` is a left inverse to `extendedQuarterRoundGen`. -/
theorem extendedQuarterRoundGen_leftInverse {w : ℕ} (rot : Fin 6 → BitVec w → BitVec w) :
    Function.LeftInverse (extendedQuarterRoundInvGen rot) (extendedQuarterRoundGen rot) := by
  intro y
  dsimp only [extendedQuarterRoundInvGen, extendedQuarterRoundGen]
  set z1 := y.w1 ^^^ rot 0 (y.w0 + y.w5)
  set z2 := y.w2 ^^^ rot 1 (z1 + y.w3)
  set z3 := y.w3 ^^^ rot 2 (z2 + y.w4)
  set z4 := y.w4 ^^^ rot 3 (z3 + y.w0)
  set z5 := y.w5 ^^^ rot 4 (z4 + z1)
  set z0 := y.w0 ^^^ rot 5 (z5 + z2)
  have h0 : z0 ^^^ rot 5 (z5 + z2) = y.w0 := bitVec_xor_cancel_right _ _
  have h5 : z5 ^^^ rot 4 (z4 + z1) = y.w5 := bitVec_xor_cancel_right _ _
  have h4 : z4 ^^^ rot 3 (z3 + y.w0) = y.w4 := bitVec_xor_cancel_right _ _
  have h3 : z3 ^^^ rot 2 (z2 + y.w4) = y.w3 := bitVec_xor_cancel_right _ _
  have h2 : z2 ^^^ rot 1 (z1 + y.w3) = y.w2 := bitVec_xor_cancel_right _ _
  have h1 : z1 ^^^ rot 0 (y.w0 + y.w5) = y.w1 := bitVec_xor_cancel_right _ _
  apply SixWordBlock.ext <;> simp only [h0, h5, h4, h3, h2, h1]

/-- `extendedQuarterRoundInvGen` is a right inverse to `extendedQuarterRoundGen`. -/
theorem extendedQuarterRoundGen_rightInverse {w : ℕ} (rot : Fin 6 → BitVec w → BitVec w) :
    Function.RightInverse (extendedQuarterRoundInvGen rot) (extendedQuarterRoundGen rot) := by
  intro z
  dsimp only [extendedQuarterRoundInvGen, extendedQuarterRoundGen]
  set y0 := z.w0 ^^^ rot 5 (z.w5 + z.w2)
  set y5 := z.w5 ^^^ rot 4 (z.w4 + z.w1)
  set y4 := z.w4 ^^^ rot 3 (z.w3 + y0)
  set y3 := z.w3 ^^^ rot 2 (z.w2 + y4)
  set y2 := z.w2 ^^^ rot 1 (z.w1 + y3)
  set y1 := z.w1 ^^^ rot 0 (y0 + y5)
  have hz1 : y1 ^^^ rot 0 (y0 + y5) = z.w1 := bitVec_xor_cancel_right _ _
  have hz2 : y2 ^^^ rot 1 (z.w1 + y3) = z.w2 := bitVec_xor_cancel_right _ _
  have hz3 : y3 ^^^ rot 2 (z.w2 + y4) = z.w3 := bitVec_xor_cancel_right _ _
  have hz4 : y4 ^^^ rot 3 (z.w3 + y0) = z.w4 := bitVec_xor_cancel_right _ _
  have hz5 : y5 ^^^ rot 4 (z.w4 + z.w1) = z.w5 := bitVec_xor_cancel_right _ _
  have hz0 : y0 ^^^ rot 5 (z.w5 + z.w2) = z.w0 := bitVec_xor_cancel_right _ _
  apply SixWordBlock.ext <;> simp only [hz1, hz2, hz3, hz4, hz5, hz0]

/-- `extendedQuarterRoundGen` is a bijection on `SixWordBlock w`. -/
theorem extendedQuarterRoundGen_bijective {w : ℕ} (rot : Fin 6 → BitVec w → BitVec w) :
    Function.Bijective (extendedQuarterRoundGen rot) :=
  ⟨(extendedQuarterRoundGen_leftInverse rot).injective,
    (extendedQuarterRoundGen_rightInverse rot).surjective⟩

/-- `extendedQuarterRoundGen` packaged as an equivalence on `SixWordBlock w`. -/
def extendedQuarterRoundGenEquiv {w : ℕ} (rot : Fin 6 → BitVec w → BitVec w) :
    SixWordBlock w ≃ SixWordBlock w where
  toFun := extendedQuarterRoundGen rot
  invFun := extendedQuarterRoundInvGen rot
  left_inv := extendedQuarterRoundGen_leftInverse rot
  right_inv := extendedQuarterRoundGen_rightInverse rot

/-- Rotation amounts `(2, 4, 7, 8, 12, 16)` for the EChaCha20 extended quarter-round function
(`main.tex:131-141`). -/
def echacha20RotationAmounts : Fin 6 → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 7
  | 3 => 8
  | 4 => 12
  | 5 => 16

/-- The 32-bit EChaCha20 extended quarter-round function (`main.tex:131-141`), using modular
addition mod `2 ^ 32`, bitwise XOR, and left rotation by `(2, 4, 7, 8, 12, 16)` bits. -/
def extendedQuarterRound (y : SixWordBlock 32) : SixWordBlock 32 :=
  extendedQuarterRoundGen (fun i x => x.rotateLeft (echacha20RotationAmounts i)) y

/-- Explicit inverse of the 32-bit EChaCha20 extended quarter-round function. -/
def extendedQuarterRoundInv (z : SixWordBlock 32) : SixWordBlock 32 :=
  extendedQuarterRoundInvGen (fun i x => x.rotateLeft (echacha20RotationAmounts i)) z

/-- Left-inverse property for the EChaCha20 extended quarter-round function. -/
theorem extendedQuarterRound_leftInverse :
    Function.LeftInverse extendedQuarterRoundInv extendedQuarterRound :=
  extendedQuarterRoundGen_leftInverse _

/-- Right-inverse property for the EChaCha20 extended quarter-round function. -/
theorem extendedQuarterRound_rightInverse :
    Function.RightInverse extendedQuarterRoundInv extendedQuarterRound :=
  extendedQuarterRoundGen_rightInverse _

/-- The EChaCha20 extended quarter-round function is a bijection on 32-bit six-word blocks. -/
theorem extendedQuarterRound_bijective : Function.Bijective extendedQuarterRound :=
  extendedQuarterRoundGen_bijective _

/-- The EChaCha20 extended quarter-round function as a permutation of `SixWordBlock 32`. -/
def extendedQuarterRoundEquiv : SixWordBlock 32 ≃ SixWordBlock 32 :=
  extendedQuarterRoundGenEquiv (fun i x => x.rotateLeft (echacha20RotationAmounts i))

/-- Evaluating `extendedQuarterRoundEquiv` agrees with `extendedQuarterRound`. -/
@[simp]
theorem extendedQuarterRoundEquiv_apply (y : SixWordBlock 32) :
    extendedQuarterRoundEquiv y = extendedQuarterRound y := by
  rfl

/-- Evaluating `extendedQuarterRoundEquiv.symm` agrees with `extendedQuarterRoundInv`. -/
@[simp]
theorem extendedQuarterRoundEquiv_symm_apply (z : SixWordBlock 32) :
    extendedQuarterRoundEquiv.symm z = extendedQuarterRoundInv z := by
  rfl

/-- The all-zero six-word block is a fixed point of `extendedQuarterRound`. -/
theorem extendedQuarterRound_zero : extendedQuarterRound 0 = 0 := by
  decide

/-- Any `r`-round iterate of `extendedQuarterRound` is a bijection on `SixWordBlock 32`. -/
theorem extendedQuarterRound_iter_bijective (r : ℕ) :
    Function.Bijective (extendedQuarterRound^[r]) :=
  extendedQuarterRound_bijective.iterate r

/-- Any `r`-round iterate of `extendedQuarterRound` preserves the uniform distribution on
`SixWordBlock 32`. -/
theorem uniform_map_extendedQuarterRound_iter (r : ℕ) :
    (uniformOfFintype (SixWordBlock 32)).map (extendedQuarterRound^[r]) =
      uniformOfFintype (SixWordBlock 32) := by
  have heq : (extendedQuarterRound^[r]) = ⇑(extendedQuarterRoundEquiv ^ r) := by
    induction r with
    | zero => rfl
    | succ k ih =>
      funext y
      simp only [Function.iterate_succ_apply', pow_succ', Equiv.Perm.coe_mul,
        Function.comp_apply, extendedQuarterRoundEquiv_apply, ih]
  rw [heq]
  exact uniformOfFintype_map_equiv (extendedQuarterRoundEquiv ^ r)

/-- Non-degenerate concrete 32-bit witness showing `extendedQuarterRound` is not the identity and
differs from the logical left-shift reading of `\ll` in `main.tex:131-136`. -/
theorem extendedQuarterRound_non_identity_witness :
    let y : SixWordBlock 32 := ⟨0x80000000#32, 1#32, 2#32, 3#32, 4#32, 5#32⟩
    extendedQuarterRound y ≠ y ∧
      extendedQuarterRoundInv (extendedQuarterRound y) = y ∧
      extendedQuarterRound y ≠
        extendedQuarterRoundGen (fun i x => x <<< echacha20RotationAmounts i) y := by
  decide

/-- Deterministic stream-cipher keystream generator `𝒢 : {0,1}^κ × {0,1}^ν → {0,1}^n`
(`main.tex:228-233, 275-280, 307-311`), instantiated directly on `Cslib.Crypto.PRG.Generator`. -/
abbrev KeystreamGenerator (κ ν n : ℕ) : Type :=
  Generator (BitString κ × BitString ν) (BitString n)

/-- EChaCha20 keystream generator with a 256-bit key and 128-bit nonce (`main.tex:307, 406`). -/
abbrev EChaCha20Generator (n : ℕ) : Type :=
  KeystreamGenerator 256 128 n

/-- Sampling key and nonce independently and uniformly equals uniform sampling on the product seed
space `BitString κ × BitString ν`, so `G.outputDist` models `S ← 𝒢(K, N)` with independent uniform
`(K, N)` (`main.tex:398-412`). -/
theorem keystream_outputDist_eq_independent {κ ν n : ℕ} (G : KeystreamGenerator κ ν n) :
    G.outputDist =
      ((uniformOfFintype (BitString κ)).bind fun K =>
        (uniformOfFintype (BitString ν)).map fun N => (K, N)).map G := by
  rw [uniformOfFintype_prod]
  rfl

/-- Any deterministic keystream generator with `κ + ν < n` is strictly expanding. -/
theorem keystreamGenerator_isExpanding {κ ν n : ℕ} (h : κ + ν < n)
    (G : KeystreamGenerator κ ν n) : G.IsExpanding := by
  change Fintype.card (BitString κ × BitString ν) < Fintype.card (BitString n)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) h

/-- Every deterministic EChaCha20 keystream generator producing more than 384 bits (in particular
the experimental length `n = 2 ^ 16` in `main.tex:398`) is strictly expanding. -/
theorem echacha20_isExpanding {n : ℕ} (hn : 384 < n) (G : EChaCha20Generator n) :
    G.IsExpanding :=
  keystreamGenerator_isExpanding hn G

/-- No deterministic EChaCha20 keystream generator with `n > 384` (including `n = 2 ^ 16`) can have
zero distinguishing advantage against all unbounded adversaries. -/
theorem echacha20_not_secure_zero {n : ℕ} (hn : 384 < n) (G : EChaCha20Generator n) :
    ¬ G.Secure (fun _ => True) 0 :=
  G.not_secure_zero_of_isExpanding (echacha20_isExpanding hn G)

end Papers.arxiv_2604_13289
