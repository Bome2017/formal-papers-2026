module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Schrottenloher, "Optimized Point
   Addition Circuits for Elliptic Curve Discrete Logarithms", arXiv:2606.02235,
   https://arxiv.org/abs/2606.02235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Optimized Point Addition Circuits (`arXiv:2606.02235`)

Shared definitions and elementary API lemmas for André Schrottenloher, *Optimized Point Addition
Circuits for Elliptic Curve Discrete Logarithms* (`arXiv:2606.02235`).

## Main definitions

* `Papers.arxiv_2606_02235.shortWeierstrassCurve`: short Weierstrass elliptic curve
  $y^2 = x^3 + ax + b$ over a commutative ring, reusing `WeierstrassCurve.Affine`.
* `Papers.arxiv_2606_02235.secp256k1F`, `secp256k1Q`, `secp256k1Curve`, `secp256k1Gx`,
  `secp256k1Gy`: parameters and generator coordinates for the curve `secp256k1` (`main.tex:264`).
* `Papers.arxiv_2606_02235.shorToffoliCount`: total Shor Toffoli formula
  $28 \times (3 \cdot 2^{16} + Q_A)$ (`main.tex:195`, Eq. (1)).
* `Papers.arxiv_2606_02235.toffoliCount`, `cnotCount`, `notCount`: gate-count metrics on
  `Cslib.Quantum.GateCode` lists (`main.tex:272`).
* `Papers.arxiv_2606_02235.bitsToNat`, `natToBits`: little-endian unsigned integer encoding on
  `Fin n → Bool`, bridging `Cslib.BitString.equivBitVec`.
* `Papers.arxiv_2606_02235.permUnitary`: unitary operator on `Cslib.Quantum.Qubits m` induced
  by a reversible permutation of computational basis strings via `Cslib.Quantum.Gate.ofPerm`.

## Main results

* `Papers.arxiv_2606_02235.shortWeierstrassCurve_equation_iff`,
  `shortWeierstrassCurve_addX`, `shortWeierstrassCurve_addY`: explicit short Weierstrass
  equation and affine addition formulas.
* `Papers.arxiv_2606_02235.secp256k1Q_eq`, `secp256k1Q_odd`, `secp256k1_generator_equation`:
  verified arithmetic properties of `secp256k1`.
* `Papers.arxiv_2606_02235.isClassical_reverse`,
  `classicalRun_reverse_eq_classicalUnrun`: reversing a well-formed classical `GateCode` list
  computes its exact inverse permutation.
* `Papers.arxiv_2606_02235.bitsToNat_natToBits`, `natToBits_bitsToNat`: round-trip identities
  for little-endian bit registers.
* `Papers.arxiv_2606_02235.permUnitary_ket`: unitary ket-state action of reversible register
  permutations.
-/

public section

namespace Papers.arxiv_2606_02235

open Cslib.Quantum
open Cslib.Quantum.GateCode

/-! ### Short Weierstrass elliptic curves and `secp256k1` -/

/-- Short Weierstrass elliptic curve $y^2 = x^3 + ax + b$ over a commutative ring `R`,
represented as a Mathlib `WeierstrassCurve.Affine R` with $a_1 = a_2 = a_3 = 0$, $a_4 = a$,
$a_6 = b$ (`main.tex:262`). -/
def shortWeierstrassCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve.Affine R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

@[simp]
theorem shortWeierstrassCurve_a₁ {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrassCurve a b).a₁ = 0 := by rfl

@[simp]
theorem shortWeierstrassCurve_a₂ {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrassCurve a b).a₂ = 0 := by rfl

@[simp]
theorem shortWeierstrassCurve_a₃ {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrassCurve a b).a₃ = 0 := by rfl

@[simp]
theorem shortWeierstrassCurve_a₄ {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrassCurve a b).a₄ = a := by rfl

@[simp]
theorem shortWeierstrassCurve_a₆ {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrassCurve a b).a₆ = b := by rfl

/-- The affine equation of `shortWeierstrassCurve a b` is $y^2 = x^3 + ax + b$. -/
theorem shortWeierstrassCurve_equation_iff {R : Type*} [CommRing R] (a b x y : R) :
    (shortWeierstrassCurve a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp [WeierstrassCurve.Affine.equation_iff, shortWeierstrassCurve]

/-- The affine negation $Y$-coordinate on `shortWeierstrassCurve a b` is $-y$. -/
theorem shortWeierstrassCurve_negY {R : Type*} [CommRing R] (a b x y : R) :
    (shortWeierstrassCurve a b).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, shortWeierstrassCurve]

/-- The affine secant slope on `shortWeierstrassCurve a b` for distinct $X$-coordinates is
$(y_1 - y_2) / (x_1 - x_2)$. -/
theorem shortWeierstrassCurve_slope_of_X_ne {F : Type*} [Field F] [DecidableEq F]
    (a b x₁ x₂ y₁ y₂ : F) (hx : x₁ ≠ x₂) :
    (shortWeierstrassCurve a b).slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]

/-- The affine addition $X$-coordinate on `shortWeierstrassCurve a b` is
$\ell^2 - x_1 - x_2$. -/
theorem shortWeierstrassCurve_addX {R : Type*} [CommRing R] (a b x₁ x₂ ℓ : R) :
    (shortWeierstrassCurve a b).addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, shortWeierstrassCurve]

/-- The affine addition $Y$-coordinate on `shortWeierstrassCurve a b` is
$\ell(x_1 - x_3) - y_1$ where $x_3 = \text{addX } x_1\, x_2\, \ell$. -/
theorem shortWeierstrassCurve_addY {R : Type*} [CommRing R] (a b x₁ x₂ y₁ ℓ : R) :
    (shortWeierstrassCurve a b).addY x₁ x₂ y₁ ℓ =
      ℓ * (x₁ - (shortWeierstrassCurve a b).addX x₁ x₂ ℓ) - y₁ := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₃]
  ring

/-- The discriminant of `shortWeierstrassCurve a b` is $-16(4 a^3 + 27 b^2)$. -/
theorem shortWeierstrassCurve_Δ {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrassCurve a b).Δ = -(16 * (4 * a ^ 3 + 27 * b ^ 2)) := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortWeierstrassCurve]
  ring

/-- The pseudo-Mersenne offset $f = 4294968273 = 2^{32} + 977$ of `secp256k1` (`main.tex:264`). -/
@[expose] def secp256k1F : ℕ := 4294968273

/-- The prime field modulus $q = 2^{256} - 4294968273$ of `secp256k1` (`main.tex:264`). -/
@[expose] def secp256k1Q : ℕ := 2 ^ 256 - secp256k1F

/-- The `secp256k1` curve $y^2 = x^3 + 7$ over `ZMod secp256k1Q` (`main.tex:264`). -/
def secp256k1Curve : WeierstrassCurve.Affine (ZMod secp256k1Q) :=
  shortWeierstrassCurve 0 7

/-- The standard `secp256k1` generator $x$-coordinate. -/
def secp256k1Gx : ℕ :=
  0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

/-- The standard `secp256k1` generator $y$-coordinate. -/
def secp256k1Gy : ℕ :=
  0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

/-- `secp256k1F = 2^32 + 977`. -/
theorem secp256k1F_eq : secp256k1F = 2 ^ 32 + 977 := by
  norm_num [secp256k1F]

/-- `secp256k1Q` has the pseudo-Mersenne form $2^{256} - 4294968273$. -/
theorem secp256k1Q_eq : secp256k1Q = 2 ^ 256 - 4294968273 := rfl

/-- `secp256k1Q` is strictly less than $2^{256}$. -/
theorem secp256k1Q_lt : secp256k1Q < 2 ^ 256 := by
  norm_num [secp256k1Q, secp256k1F]

/-- `secp256k1Q` is odd. -/
theorem secp256k1Q_odd : Odd secp256k1Q := by
  refine ⟨(2 ^ 256 - 4294968274) / 2, ?_⟩
  norm_num [secp256k1Q, secp256k1F]

/-- `secp256k1F` fits in 33 bits (`secp256k1F < 2^33`). -/
theorem secp256k1F_lt : secp256k1F < 2 ^ 33 := by
  norm_num [secp256k1F]

/-- The standard generator `(secp256k1Gx, secp256k1Gy)` lies on `secp256k1Curve`. -/
theorem secp256k1_generator_equation :
    secp256k1Curve.Equation (secp256k1Gx : ZMod secp256k1Q) (secp256k1Gy : ZMod secp256k1Q) := by
  rw [secp256k1Curve, shortWeierstrassCurve_equation_iff]
  have hmod : secp256k1Gy ^ 2 % secp256k1Q = (secp256k1Gx ^ 3 + 7) % secp256k1Q := by
    norm_num [secp256k1Gx, secp256k1Gy, secp256k1Q, secp256k1F]
  have hcast : ((secp256k1Gy ^ 2 : ℕ) : ZMod secp256k1Q) =
      ((secp256k1Gx ^ 3 + 7 : ℕ) : ZMod secp256k1Q) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, zero_mul, add_zero] using hcast

/-- Window size $w = 16$ used for `secp256k1` (`main.tex:175,292`). -/
@[expose] def secp256k1WindowSize : ℕ := 16

/-- Explicit value of `secp256k1WindowSize`. -/
theorem secp256k1WindowSize_eq : secp256k1WindowSize = 16 := by rfl

/-- Number of windowed point additions ($28$) in Shor's algorithm for `secp256k1`
(`main.tex:195,354`). -/
@[expose] def secp256k1NumAdditions : ℕ := 28

/-- Explicit value of `secp256k1NumAdditions`. -/
theorem secp256k1NumAdditions_eq : secp256k1NumAdditions = 28 := by rfl

/-- Total Toffoli gate count formula $28 \times (3 \cdot 2^{16} + Q_A)$ for Shor's algorithm on
`secp256k1` (`main.tex:195`, Equation (1)). -/
def shorToffoliCount (qA : ℕ) : ℕ :=
  secp256k1NumAdditions * (3 * 2 ^ secp256k1WindowSize + qA)

/-- Explicit expansion of `shorToffoliCount` matching Equation (1) (`main.tex:195`). -/
theorem shorToffoliCount_eq (qA : ℕ) :
    shorToffoliCount qA = 28 * (3 * 2 ^ 16 + qA) := by rfl

/-! ### Classical `GateCode` gate counts and circuit inversion -/

/-- Number of Toffoli (2-controlled X) gates in a `Cslib.Quantum.GateCode` list. -/
def toffoliCount (gs : List GateCode) : ℕ :=
  (gs.filter fun g => !g.1 && g.2.2.length == 2).length

/-- Number of CNOT (1-controlled X) gates in a `Cslib.Quantum.GateCode` list. -/
def cnotCount (gs : List GateCode) : ℕ :=
  (gs.filter fun g => !g.1 && g.2.2.length == 1).length

/-- Number of NOT (0-controlled X) gates in a `Cslib.Quantum.GateCode` list. -/
def notCount (gs : List GateCode) : ℕ :=
  (gs.filter fun g => !g.1 && g.2.2.length == 0).length

@[simp]
theorem toffoliCount_nil : toffoliCount [] = 0 := by rfl

@[simp]
theorem toffoliCount_append (gs hs : List GateCode) :
    toffoliCount (gs ++ hs) = toffoliCount gs + toffoliCount hs := by
  simp [toffoliCount, List.filter_append]

@[simp]
theorem toffoliCount_reverse (gs : List GateCode) :
    toffoliCount gs.reverse = toffoliCount gs := by
  simp [toffoliCount, List.filter_reverse]

@[simp]
theorem toffoliCount_cons_not (t : ℕ) (gs : List GateCode) :
    toffoliCount ((false, t, []) :: gs) = toffoliCount gs := by rfl

@[simp]
theorem toffoliCount_cons_cnot (t c : ℕ) (gs : List GateCode) :
    toffoliCount ((false, t, [c]) :: gs) = toffoliCount gs := by rfl

@[simp]
theorem toffoliCount_cons_toffoli (t c₁ c₂ : ℕ) (gs : List GateCode) :
    toffoliCount ((false, t, [c₁, c₂]) :: gs) = toffoliCount gs + 1 := by
  simp [toffoliCount]

/-- Reversing a well-formed classical `GateCode` list preserves `IsClassical`. -/
theorem isClassical_reverse {m : ℕ} {gs : List GateCode} (h : IsClassical m gs) :
    IsClassical m gs.reverse := by
  intro g hg
  exact h g (List.mem_reverse.mp hg)

/-- Running a reversed classical gate list equals `classicalUnrun` of the original list. -/
theorem classicalRun_reverse_eq_classicalUnrun {m : ℕ} (gs : List GateCode)
    (x : Fin m → Bool) :
    classicalRun gs.reverse x = classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, classicalRun_append, ih, classicalRun_cons, classicalRun_nil,
      classicalUnrun_cons]

/-- Running a well-formed classical gate list followed by its reverse is the identity. -/
theorem classicalRun_append_reverse {m : ℕ} {gs : List GateCode} (h : IsClassical m gs)
    (x : Fin m → Bool) :
    classicalRun (gs ++ gs.reverse) x = x := by
  rw [classicalRun_append, classicalRun_reverse_eq_classicalUnrun,
    classicalUnrun_classicalRun h]

/-- Running the reverse of a well-formed classical gate list followed by itself is the identity. -/
theorem classicalRun_reverse_append {m : ℕ} {gs : List GateCode} (h : IsClassical m gs)
    (x : Fin m → Bool) :
    classicalRun (gs.reverse ++ gs) x = x := by
  rw [classicalRun_append, classicalRun_reverse_eq_classicalUnrun,
    classicalRun_classicalUnrun h]

/-- Swapping two wires uses zero Toffoli gates. -/
theorem toffoliCount_swapWireCodes (left right : ℕ) :
    toffoliCount (swapWireCodes left right) = 0 := by rfl

/-! ### Little-endian unsigned integer bit encoding and unitary lifting -/

/-- Little-endian natural number value of an `n`-bit string `x : Fin n → Bool`,
defined via `Cslib.BitString.equivBitVec`. -/
def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Cslib.BitString.equivBitVec x).toNat

/-- Little-endian `n`-bit encoding of a natural number `k` modulo $2^n$,
defined via `Cslib.BitString.equivBitVec.symm`. -/
def natToBits (n k : ℕ) : Fin n → Bool :=
  Cslib.BitString.equivBitVec.symm (BitVec.ofNat n k)

/-- Reading bit `i` of `natToBits n k` equals `Nat.testBit k i`. -/
theorem natToBits_apply (n k : ℕ) (i : Fin n) :
    natToBits n k i = k.testBit i.val := by
  rw [natToBits, Cslib.BitString.equivBitVec_symm_apply, BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
  simp [i.isLt]

/-- `bitsToNat x` is strictly less than $2^n$. -/
theorem bitsToNat_lt {n : ℕ} (x : Fin n → Bool) : bitsToNat x < 2 ^ n :=
  (Cslib.BitString.equivBitVec x).isLt

/-- Testing bit `i` of `bitsToNat x` recovers `x i`. -/
theorem testBit_bitsToNat {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (bitsToNat x).testBit i.val = x i := by
  rw [bitsToNat, ← BitVec.getElem_eq_testBit_toNat (Cslib.BitString.equivBitVec x) i.val i.isLt,
    Cslib.BitString.getElem_equivBitVec]

/-- Round-trip `bitsToNat (natToBits n k) = k % 2 ^ n`. -/
@[simp]
theorem bitsToNat_natToBits (n k : ℕ) : bitsToNat (natToBits n k) = k % 2 ^ n := by
  simp [bitsToNat, natToBits]

/-- Round-trip `natToBits n (bitsToNat x) = x`. -/
@[simp]
theorem natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) :
    natToBits n (bitsToNat x) = x := by
  ext i
  rw [natToBits_apply, testBit_bitsToNat]

/-- `bitsToNat` is injective on `Fin n → Bool`. -/
theorem bitsToNat_injective (n : ℕ) : Function.Injective (@bitsToNat n) := by
  intro x y h
  rw [← natToBits_bitsToNat x, ← natToBits_bitsToNat y, h]

/-- Bit `0` of `x : Fin n → Bool` (for `n > 0`) equals the parity `decide (bitsToNat x % 2 = 1)`. -/
theorem bitsToNat_mod_two {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    decide (bitsToNat x % 2 = 1) = x ⟨0, hn⟩ := by
  have h := testBit_bitsToNat x ⟨0, hn⟩
  simpa [Nat.testBit_zero] using h

/-- `bitsToNat` of the all-false string is `0`. -/
@[simp]
theorem bitsToNat_zero (n : ℕ) : bitsToNat (fun _ : Fin n => false) = 0 := by
  have h : (fun _ : Fin n => false) = natToBits n 0 := by
    ext i
    simp [natToBits_apply]
  rw [h, bitsToNat_natToBits]
  simp

/-- `natToBits n 0` is the all-false string. -/
@[simp]
theorem natToBits_zero (n : ℕ) : natToBits n 0 = fun _ : Fin n => false := by
  ext i
  simp [natToBits_apply]

/-- Unitary operator on `Cslib.Quantum.Qubits m` induced by a reversible permutation
`σ : Equiv.Perm (Fin m → Bool)`. -/
noncomputable def permUnitary {m : ℕ} (σ : Equiv.Perm (Fin m → Bool)) :
    Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  unitaryEquiv (Gate.ofPerm σ)

/-- `permUnitary σ` maps the computational basis state `ket x` to `ket (σ x)`. -/
theorem permUnitary_ket {m : ℕ} (σ : Equiv.Perm (Fin m → Bool)) (x : Fin m → Bool) :
    permUnitary σ (ket x) = ket (σ x) := by
  ext y
  rw [permUnitary, unitaryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, ket_apply, Gate.ofPerm_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Composition of `permUnitary` corresponds to composition of permutations. -/
theorem permUnitary_trans {m : ℕ} (σ τ : Equiv.Perm (Fin m → Bool)) (ψ : Qubits m) :
    permUnitary (σ.trans τ) ψ = permUnitary τ (permUnitary σ ψ) := by
  ext y
  have hmat : (Gate.ofPerm (σ.trans τ) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
      (Gate.ofPerm τ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
        (Gate.ofPerm σ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
    ext a b
    simp only [Matrix.mul_apply, Gate.ofPerm_apply, Equiv.trans_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  rw [permUnitary, permUnitary, permUnitary, unitaryEquiv_apply, unitaryEquiv_apply,
    unitaryEquiv_apply, Matrix.mulVec_mulVec, hmat]

/-- Inverse of `permUnitary σ` is `permUnitary σ.symm`. -/
theorem permUnitary_symm {m : ℕ} (σ : Equiv.Perm (Fin m → Bool)) (ψ : Qubits m) :
    (permUnitary σ).symm ψ = permUnitary σ.symm ψ := by
  apply (permUnitary σ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← permUnitary_trans]
  have h1 : σ.symm.trans σ = Equiv.refl _ := Equiv.self_trans_symm σ.symm
  rw [h1]
  ext y
  rw [permUnitary, unitaryEquiv_apply]
  have hid : (Gate.ofPerm (Equiv.refl (Fin m → Bool)) :
      Matrix (Fin m → Bool) (Fin m → Bool) ℂ) = 1 := by
    ext a b
    by_cases h : a = b <;> simp [Gate.ofPerm_apply, Matrix.one_apply, h]
  rw [hid, Matrix.one_mulVec]

/-- Unitary operator on `EuclideanSpace ℂ α` induced by a reversible permutation `σ : Equiv.Perm α`
on an arbitrary finite register state type `α`. -/
noncomputable def statePermUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  unitaryEquiv ⟨σ⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- `statePermUnitary σ` maps the basis state `ket x` to `ket (σ x)`. -/
theorem statePermUnitary_ket {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    statePermUnitary σ (ket x) = ket (σ x) := by
  ext y
  rw [statePermUnitary, unitaryEquiv_apply]
  have hmat : ∀ a b : α, (σ⁻¹.permMatrix ℂ) a b = if a = σ b then (1 : ℂ) else 0 := by
    intro a b
    by_cases h : a = σ b
    · simp [h]
    · simp [h, Equiv.symm_apply_eq]
  simp only [Matrix.mulVec, dotProduct, hmat, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `statePermUnitary σ.symm` is the exact inverse of `statePermUnitary σ`. -/
theorem statePermUnitary_symm_ket {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    (statePermUnitary σ).symm (ket x) = ket (σ.symm x) := by
  apply (statePermUnitary σ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, statePermUnitary_ket, Equiv.apply_symm_apply]

end Papers.arxiv_2606_02235
