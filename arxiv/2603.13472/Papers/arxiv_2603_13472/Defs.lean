module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhadip Rana, Sanku Paul, Mrinal Kanti
   Mandal, "An Ideal Random Number Generator Based on Quantum Fluctuations and Rotating Wheel
   for Secure Image Encryption", arXiv:2603.13472v1, https://arxiv.org/abs/2603.13472v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Quantum-Fluctuation Rotating-Wheel Image Encryption

Core data types and algorithmic definitions from Subhadip Rana, Sanku Paul, and Mrinal Kanti
Mandal, *"An Ideal Random Number Generator Based on Quantum Fluctuations and Rotating Wheel for
Secure Image Encryption"* (`arXiv:2603.13472`).

## Main definitions

- `Papers.arxiv_2603_13472.energyToByteIndex`: energy-to-byte index quantization
  $P(i) = \lfloor E_i \times 10^4 \rfloor \bmod 256$ (§2, `main.tex:75`).
- `Papers.arxiv_2603_13472.Key32` and `IsPrintableAsciiKey`: 32-byte ASCII secret keys
  (§3.2, `main.tex:102`; §6.8, `main.tex:421`).
- `Papers.arxiv_2603_13472.TapTuple`, `tapX0`, `tapY0`, `tapZ0`, `tapW0`, `keyTaps`:
  the four key-derived wheel tap positions (§3.2, `main.tex:107–116`).
- `Papers.arxiv_2603_13472.rotationDelta`: dynamic wheel speed increment
  $\delta = \lfloor (x_0 \oplus y_0) / |x_0 - y_0| \rfloor$ (§3.3, `main.tex:125`).
- `Papers.arxiv_2603_13472.Image`, `permuteImage`, `xorImage`, `encryptImage`, `decryptImage`:
  8-bit grayscale images and the permutation-XOR encryption/decryption steps (§3.4–§4,
  `main.tex:131–168`).
-/

public section

namespace Papers.arxiv_2603_13472

/-- Index quantization mapping a real energy value $E_i$ to $[0, 255]$ via
$P(i) = \lfloor E_i \times 10^4 \rfloor \bmod 256$ (§2, `main.tex:75`). -/
noncomputable def energyToByteIndex (E : ℝ) : Fin 256 :=
  ⟨(⌊E * 10000⌋ % 256).toNat, by
    have hlt : ⌊E * 10000⌋ % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

/-- The underlying natural value of `energyToByteIndex`. -/
theorem energyToByteIndex_val (E : ℝ) :
    (energyToByteIndex E).val = (⌊E * 10000⌋ % 256).toNat := by
  rfl

/-- For nonnegative energies, `energyToByteIndex` agrees with `Nat.floor (E * 10000) % 256`. -/
theorem energyToByteIndex_val_of_nonneg {E : ℝ} (hE : 0 ≤ E) :
    (energyToByteIndex E).val = ⌊E * 10000⌋₊ % 256 := by
  have hmul : 0 ≤ E * 10000 := by positivity
  rw [energyToByteIndex_val]
  have hfl : ⌊E * 10000⌋ = (⌊E * 10000⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hmul).symm
  rw [hfl]
  omega

/-- A 32-byte secret key $\mathbf{k} = (k_1, \dots, k_{32})$ represented by ASCII values
(§3.2, `main.tex:102`). -/
abbrev Key32 := Fin 32 → ℕ

/-- Printable ASCII key predicate: each key character has ASCII code in $[32, 126]$
(95 printable ASCII symbols, §6.8, `main.tex:421`). -/
def IsPrintableAsciiKey (k : Key32) : Prop :=
  ∀ i : Fin 32, 32 ≤ k i ∧ k i ≤ 126

/-- Characterization of `IsPrintableAsciiKey`. -/
theorem isPrintableAsciiKey_iff (k : Key32) :
    IsPrintableAsciiKey k ↔ ∀ i : Fin 32, 32 ≤ k i ∧ k i ≤ 126 := by rfl

/-- Subtype of valid 32-character printable ASCII keys. -/
abbrev PrintableAsciiKey := { k : Key32 // IsPrintableAsciiKey k }

/-- Helper sum of 6 consecutive key bytes starting at 0-based offset `start`. -/
def keySegmentSum (k : Key32) (start : ℕ) (h : start + 6 ≤ 32) : ℕ :=
  ∑ j : Fin 6, k ⟨start + j.val, by omega⟩

/-- Helper product of 6 consecutive key bytes starting at 0-based offset `start`. -/
def keySegmentProd (k : Key32) (start : ℕ) (h : start + 6 ≤ 32) : ℕ :=
  ∏ j : Fin 6, k ⟨start + j.val, by omega⟩

/-- First tap position $x_0 = (\sum_{i=1}^6 k_i + (\prod_{i=7}^{12} k_i \bmod 9)) \bmod 256$
(§3.2, `main.tex:107`). -/
def tapX0 (k : Key32) : Fin 256 :=
  Fin.ofNat 256 (keySegmentSum k 0 (by omega) + keySegmentProd k 6 (by omega) % 9)

/-- Second tap position $y_0 = (\sum_{i=6}^{11} k_i + (\prod_{i=12}^{17} k_i \bmod 19)) \bmod 256$
(§3.2, `main.tex:110`). -/
def tapY0 (k : Key32) : Fin 256 :=
  Fin.ofNat 256 (keySegmentSum k 5 (by omega) + keySegmentProd k 11 (by omega) % 19)

/-- Third tap position $z_0 = (\sum_{i=11}^{16} k_i + (\prod_{i=17}^{22} k_i \bmod 83)) \bmod 256$
(§3.2, `main.tex:113`). -/
def tapZ0 (k : Key32) : Fin 256 :=
  Fin.ofNat 256 (keySegmentSum k 10 (by omega) + keySegmentProd k 16 (by omega) % 83)

/-- Fourth tap position $w_0 = (\sum_{i=16}^{21} k_i + (\prod_{i=22}^{27} k_i \bmod 57)) \bmod 256$
(§3.2, `main.tex:116`). -/
def tapW0 (k : Key32) : Fin 256 :=
  Fin.ofNat 256 (keySegmentSum k 15 (by omega) + keySegmentProd k 21 (by omega) % 57)

/-- The four wheel tap positions $(x_0, y_0, z_0, w_0) \in (\mathrm{Fin}\ 256)^4$ derived from
a 32-byte key (§3.2, `main.tex:107–116`). -/
@[ext]
structure TapTuple where
  /-- First tap position $x_0$. -/
  x0 : Fin 256
  /-- Second tap position $y_0$. -/
  y0 : Fin 256
  /-- Third tap position $z_0$. -/
  z0 : Fin 256
  /-- Fourth tap position $w_0$. -/
  w0 : Fin 256
  deriving DecidableEq

/-- Canonical equivalence between `TapTuple` and four-tuples in `Fin 256`. -/
def tapTupleEquiv : TapTuple ≃ Fin 256 × Fin 256 × Fin 256 × Fin 256 where
  toFun t := (t.x0, t.y0, t.z0, t.w0)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

instance instFintypeTapTuple : Fintype TapTuple :=
  Fintype.ofEquiv _ tapTupleEquiv.symm

/-- Exact cardinality of the four-tap space: $|(\mathrm{Fin}\ 256)^4| = 2^{32}$. -/
theorem card_tapTuple : Fintype.card TapTuple = 2 ^ 32 := by
  rw [Fintype.card_congr tapTupleEquiv]
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- Map from a 32-byte key to its four wheel tap positions (§3.2, `main.tex:107–116`). -/
def keyTaps (k : Key32) : TapTuple :=
  ⟨tapX0 k, tapY0 k, tapZ0 k, tapW0 k⟩

/-- Accessing the `x0` component of `keyTaps`. -/
@[simp]
theorem keyTaps_x0 (k : Key32) : (keyTaps k).x0 = tapX0 k := by rfl

/-- Accessing the `y0` component of `keyTaps`. -/
@[simp]
theorem keyTaps_y0 (k : Key32) : (keyTaps k).y0 = tapY0 k := by rfl

/-- Accessing the `z0` component of `keyTaps`. -/
@[simp]
theorem keyTaps_z0 (k : Key32) : (keyTaps k).z0 = tapZ0 k := by rfl

/-- Accessing the `w0` component of `keyTaps`. -/
@[simp]
theorem keyTaps_w0 (k : Key32) : (keyTaps k).w0 = tapW0 k := by rfl

/-- Indexing the four taps of a `TapTuple` by `Fin 4`. -/
def TapTuple.get (t : TapTuple) : Fin 4 → Fin 256
  | ⟨0, _⟩ => t.x0
  | ⟨1, _⟩ => t.y0
  | ⟨2, _⟩ => t.z0
  | ⟨3, _⟩ => t.w0

/-- Tap 0 is `x0`. -/
@[simp]
theorem TapTuple.get_zero (t : TapTuple) : t.get 0 = t.x0 := by rfl

/-- Tap 1 is `y0`. -/
@[simp]
theorem TapTuple.get_one (t : TapTuple) : t.get 1 = t.y0 := by rfl

/-- Tap 2 is `z0`. -/
@[simp]
theorem TapTuple.get_two (t : TapTuple) : t.get 2 = t.z0 := by rfl

/-- Tap 3 is `w0`. -/
@[simp]
theorem TapTuple.get_three (t : TapTuple) : t.get 3 = t.w0 := by rfl

/-- Alternative parenthesization of the tap formulas, where the inner modulus wraps the sum
and product together: $((\sum k_i + \prod k_i) \bmod m) \bmod 256$. -/
def keyTapsAlt (k : Key32) : TapTuple :=
  ⟨Fin.ofNat 256 ((keySegmentSum k 0 (by omega) + keySegmentProd k 6 (by omega)) % 9),
   Fin.ofNat 256 ((keySegmentSum k 5 (by omega) + keySegmentProd k 11 (by omega)) % 19),
   Fin.ofNat 256 ((keySegmentSum k 10 (by omega) + keySegmentProd k 16 (by omega)) % 83),
   Fin.ofNat 256 ((keySegmentSum k 15 (by omega) + keySegmentProd k 21 (by omega)) % 57)⟩

/-- Dynamic wheel speed increment $\delta = \lfloor (x_0 \oplus y_0) / |x_0 - y_0| \rfloor$
(§3.3, `main.tex:125`). Mathematically well-defined only when $x_0 \ne y_0$. -/
def rotationDelta (x0 y0 : Fin 256) : ℕ :=
  (x0.val ^^^ y0.val) / Nat.dist x0.val y0.val

/-- Formula equation for `rotationDelta`. -/
theorem rotationDelta_eq (x0 y0 : Fin 256) :
    rotationDelta x0 y0 = (x0.val ^^^ y0.val) / Nat.dist x0.val y0.val := by rfl

/-- Explicit expansion of `keySegmentSum` over 6 consecutive bytes. -/
theorem keySegmentSum_eq (k : Key32) (start : ℕ) (h : start + 6 ≤ 32) :
    keySegmentSum k start h =
      k ⟨start, by omega⟩ + k ⟨start + 1, by omega⟩ + k ⟨start + 2, by omega⟩ +
      k ⟨start + 3, by omega⟩ + k ⟨start + 4, by omega⟩ + k ⟨start + 5, by omega⟩ := by
  simp [keySegmentSum, Fin.sum_univ_six]

/-- Explicit expansion of `keySegmentProd` over 6 consecutive bytes. -/
theorem keySegmentProd_eq (k : Key32) (start : ℕ) (h : start + 6 ≤ 32) :
    keySegmentProd k start h =
      k ⟨start, by omega⟩ * k ⟨start + 1, by omega⟩ * k ⟨start + 2, by omega⟩ *
      k ⟨start + 3, by omega⟩ * k ⟨start + 4, by omega⟩ * k ⟨start + 5, by omega⟩ := by
  simp [keySegmentProd, Fin.prod_univ_six]

/-- Value formula for `tapX0`. -/
theorem tapX0_val (k : Key32) :
    (tapX0 k).val =
      (keySegmentSum k 0 (by omega) + keySegmentProd k 6 (by omega) % 9) % 256 := by rfl

/-- Value formula for `tapY0`. -/
theorem tapY0_val (k : Key32) :
    (tapY0 k).val =
      (keySegmentSum k 5 (by omega) + keySegmentProd k 11 (by omega) % 19) % 256 := by rfl

/-- Value formula for `tapZ0`. -/
theorem tapZ0_val (k : Key32) :
    (tapZ0 k).val =
      (keySegmentSum k 10 (by omega) + keySegmentProd k 16 (by omega) % 83) % 256 := by rfl

/-- Value formula for `tapW0`. -/
theorem tapW0_val (k : Key32) :
    (tapW0 k).val =
      (keySegmentSum k 15 (by omega) + keySegmentProd k 21 (by omega) % 57) % 256 := by rfl

/-- Invariance of `keySegmentSum` when the keys agree on the first 27 bytes. -/
theorem keySegmentSum_congr_lt {k₁ k₂ : Key32} (h : ∀ i : Fin 32, i.val < 27 → k₁ i = k₂ i)
    (start : ℕ) (hs : start + 6 ≤ 27) :
    keySegmentSum k₁ start (by omega) = keySegmentSum k₂ start (by omega) := by
  simp only [keySegmentSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact h ⟨start + j.val, by omega⟩ (by dsimp only; omega)

/-- Invariance of `keySegmentProd` when the keys agree on the first 27 bytes. -/
theorem keySegmentProd_congr_lt {k₁ k₂ : Key32} (h : ∀ i : Fin 32, i.val < 27 → k₁ i = k₂ i)
    (start : ℕ) (hs : start + 6 ≤ 27) :
    keySegmentProd k₁ start (by omega) = keySegmentProd k₂ start (by omega) := by
  simp only [keySegmentProd]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact h ⟨start + j.val, by omega⟩ (by dsimp only; omega)

/-- Any two 32-byte keys agreeing on indices $0, \dots, 26$ ($k_1, \dots, k_{27}$) produce
identical tap tuples, regardless of $k_{28}, \dots, k_{32}$. -/
theorem keyTaps_eq_of_eq_lt_27 {k₁ k₂ : Key32}
    (h : ∀ i : Fin 32, i.val < 27 → k₁ i = k₂ i) :
    keyTaps k₁ = keyTaps k₂ := by
  ext
  · simp only [keyTaps_x0, tapX0_val]
    rw [keySegmentSum_congr_lt h 0 (by omega), keySegmentProd_congr_lt h 6 (by omega)]
  · simp only [keyTaps_y0, tapY0_val]
    rw [keySegmentSum_congr_lt h 5 (by omega), keySegmentProd_congr_lt h 11 (by omega)]
  · simp only [keyTaps_z0, tapZ0_val]
    rw [keySegmentSum_congr_lt h 10 (by omega), keySegmentProd_congr_lt h 16 (by omega)]
  · simp only [keyTaps_w0, tapW0_val]
    rw [keySegmentSum_congr_lt h 15 (by omega), keySegmentProd_congr_lt h 21 (by omega)]

/-- The same invariance under $k_{28}, \dots, k_{32}$ holds under the alternative parenthesization
`keyTapsAlt`. -/
theorem keyTapsAlt_eq_of_eq_lt_27 {k₁ k₂ : Key32}
    (h : ∀ i : Fin 32, i.val < 27 → k₁ i = k₂ i) :
    keyTapsAlt k₁ = keyTapsAlt k₂ := by
  have hs0 := keySegmentSum_congr_lt h 0 (by omega)
  have hp6 := keySegmentProd_congr_lt h 6 (by omega)
  have hs5 := keySegmentSum_congr_lt h 5 (by omega)
  have hp11 := keySegmentProd_congr_lt h 11 (by omega)
  have hs10 := keySegmentSum_congr_lt h 10 (by omega)
  have hp16 := keySegmentProd_congr_lt h 16 (by omega)
  have hs15 := keySegmentSum_congr_lt h 15 (by omega)
  have hp21 := keySegmentProd_congr_lt h 21 (by omega)
  simp [keyTapsAlt, hs0, hp6, hs5, hp11, hs10, hp16, hs15, hp21]

/-- An $M \times N$ 8-bit grayscale image (§4, `main.tex:144`). -/
abbrev Image (M N : ℕ) := Fin M × Fin N → BitVec 8

/-- Canonical equivalence between 8-bit bytes `BitVec 8` and `Fin 256`. -/
def byteEquivFin : BitVec 8 ≃ Fin 256 :=
  { toFun := fun b ↦ ⟨b.toNat, b.isLt⟩
    invFun := fun n ↦ BitVec.ofNat 8 n.val
    left_inv := fun b ↦ by apply BitVec.eq_of_toNat_eq; simp
    right_inv := fun n ↦ by apply Fin.ext; simp }

/-- Exact cardinality of `BitVec 8`: $256 = 2^8$. -/
theorem card_bitVec8 : Fintype.card (BitVec 8) = 256 := by
  rw [Fintype.card_congr byteEquivFin, Fintype.card_fin]

/-- Value formula for `byteEquivFin`. -/
@[simp]
theorem byteEquivFin_val (b : BitVec 8) : (byteEquivFin b).val = b.toNat := by rfl

/-- Constant all-zero (pure black) $M \times N$ grayscale image. -/
def zeroImage (M N : ℕ) : Image M N := fun _ ↦ 0#8

/-- Constant all-255 (pure white) $M \times N$ grayscale image. -/
def whiteImage (M N : ℕ) : Image M N := fun _ ↦ 255#8

/-- Evaluation of `zeroImage`. -/
@[simp]
theorem zeroImage_apply (M N : ℕ) (p : Fin M × Fin N) : zeroImage M N p = 0#8 := by rfl

/-- Evaluation of `whiteImage`. -/
@[simp]
theorem whiteImage_apply (M N : ℕ) (p : Fin M × Fin N) : whiteImage M N p = 255#8 := by rfl

/-- Pixel-coordinate permutation of an image, $I'(i,j) = I(\pi(i,j))$
(§3.4 Eq. `eq:key_permutation`, §4 Step 1 Eq. `eq:Image_permutation`, `main.tex:131,146`). -/
def permuteImage {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (I : Image M N) : Image M N :=
  fun p ↦ I (π p)

/-- Pixel-wise bitwise XOR of two grayscale images (§4 Step 5, `main.tex:163`). -/
def xorImage {M N : ℕ} (A B : Image M N) : Image M N :=
  fun p ↦ A p ^^^ B p

/-- Evaluation of `permuteImage`. -/
@[simp]
theorem permuteImage_apply {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (I : Image M N)
    (p : Fin M × Fin N) : permuteImage π I p = I (π p) := by rfl

/-- Evaluation of `xorImage`. -/
@[simp]
theorem xorImage_apply {M N : ℕ} (A B : Image M N) (p : Fin M × Fin N) :
    xorImage A B p = A p ^^^ B p := by rfl

/-- Composition of image permutations. -/
theorem permuteImage_comp {M N : ℕ} (π₁ π₂ : Equiv.Perm (Fin M × Fin N)) (I : Image M N) :
    permuteImage π₁ (permuteImage π₂ I) = permuteImage (π₁.trans π₂) I := by rfl

/-- Inverse image permutation recovers the original image. -/
@[simp]
theorem permuteImage_inv_self {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (I : Image M N) :
    permuteImage π⁻¹ (permuteImage π I) = I := by
  funext p
  simp

/-- Applying a permutation to its inverse recovers the original image. -/
@[simp]
theorem permuteImage_self_inv {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (I : Image M N) :
    permuteImage π (permuteImage π⁻¹ I) = I := by
  funext p
  simp

/-- Pixel permutation distributes over pixel-wise XOR. -/
theorem permuteImage_xorImage {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (A B : Image M N) :
    permuteImage π (xorImage A B) = xorImage (permuteImage π A) (permuteImage π B) := by rfl

/-- Pixel-wise XOR is commutative. -/
theorem xorImage_comm {M N : ℕ} (A B : Image M N) : xorImage A B = xorImage B A := by
  funext p
  exact BitVec.xor_comm (A p) (B p)

/-- Pixel-wise XOR is associative. -/
theorem xorImage_assoc {M N : ℕ} (A B C : Image M N) :
    xorImage (xorImage A B) C = xorImage A (xorImage B C) := by
  funext p
  exact BitVec.xor_assoc (A p) (B p) (C p)

/-- Self-XOR gives the zero image. -/
@[simp]
theorem xorImage_self {M N : ℕ} (A : Image M N) : xorImage A A = zeroImage M N := by
  funext p
  simp [BitVec.xor_self]

/-- Zero image is a left identity for XOR. -/
@[simp]
theorem zeroImage_xorImage {M N : ℕ} (A : Image M N) : xorImage (zeroImage M N) A = A := by
  funext p
  simp [BitVec.zero_xor]

/-- Zero image is a right identity for XOR. -/
@[simp]
theorem xorImage_zeroImage {M N : ℕ} (A : Image M N) : xorImage A (zeroImage M N) = A := by
  funext p
  simp [BitVec.xor_zero]

/-- Left cancellation of pixel-wise XOR. -/
@[simp]
theorem xorImage_cancel_right {M N : ℕ} (A B : Image M N) :
    xorImage (xorImage A B) B = A := by
  rw [xorImage_assoc, xorImage_self, xorImage_zeroImage]

/-- Encryption algorithm (§4 Steps 1, 4, 5, `main.tex:143–165`):
$C(i,j) = I(\pi(i,j)) \oplus R(\pi(i,j))$. -/
def encryptImage {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (R P : Image M N) : Image M N :=
  xorImage (permuteImage π P) (permuteImage π R)

/-- Decryption algorithm (§4 Decryption, `main.tex:167–168`):
applies the inverse operations in reverse order, $D = \pi^{-1}(C \oplus R_\pi)$. -/
def decryptImage {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (R C : Image M N) : Image M N :=
  permuteImage π⁻¹ (xorImage C (permuteImage π R))

/-- Pointwise evaluation of `encryptImage`. -/
theorem encryptImage_apply {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (R P : Image M N)
    (p : Fin M × Fin N) :
    encryptImage π R P p = P (π p) ^^^ R (π p) := by rfl

/-- Pointwise evaluation of `decryptImage`. -/
theorem decryptImage_apply {M N : ℕ} (π : Equiv.Perm (Fin M × Fin N)) (R C : Image M N)
    (p : Fin M × Fin N) :
    decryptImage π R C p = C (π⁻¹ p) ^^^ R p := by
  simp [decryptImage]

end Papers.arxiv_2603_13472
