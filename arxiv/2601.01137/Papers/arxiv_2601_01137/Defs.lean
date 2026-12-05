module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Single-Shot and Few-Shot
   Decoding via Stabilizer Redundancy in Bivariate Bicycle Codes", arXiv:2601.01137 (v1),
   https://arxiv.org/abs/2601.01137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.CSSCode.BalancedProduct
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned

/-!
# Shared Definitions for Single-Shot Decoding of Coprime Bivariate Bicycle Codes

This module defines the shared mathematical objects used across the formalization of
Mohammad Rowshan, *"Single-Shot and Few-Shot Decoding via Stabilizer Redundancy in Bivariate
Bicycle Codes"*, `arXiv:2601.01137v1`, building directly on the canonical
`QuantumCoding.CSSCode` and `TauCeti.LinearCode` carriers.

## Main declarations

* `Papers.arxiv_2601_01137.redundancyX`, `Papers.arxiv_2601_01137.redundancyZ`: numbers of
  independent redundant X- and Z-stabilizers of a `QuantumCoding.CSSCode`.
* `Papers.arxiv_2601_01137.IsLeftNullspaceBasis`, `Papers.arxiv_2601_01137.syndromeCodeX`,
  `Papers.arxiv_2601_01137.syndromeCodeZ`: left-nullspace parity-check matrices and classical
  syndrome codes (Section II-A, Definition 1).
* `Papers.arxiv_2601_01137.syndromeDistanceX`, `Papers.arxiv_2601_01137.syndromeDistanceZ`,
  `Papers.arxiv_2601_01137.oneRoundRadiusX`, `Papers.arxiv_2601_01137.oneRoundRadiusZ`:
  minimum distances and bounded-distance radii of the syndrome codes (Section III-B).
* `Papers.arxiv_2601_01137.polyCirculantVec`, `Papers.arxiv_2601_01137.polyCirculantMatrix`,
  `Papers.arxiv_2601_01137.coordRevPerm`, `Papers.arxiv_2601_01137.CoprimeBBCode`:
  coprime bivariate bicycle (BB) codes realized as `QuantumCoding.CSSCode` instances (Section III).
* `Papers.arxiv_2601_01137.IsBoundedDistanceDecoder`,
  `Papers.arxiv_2601_01137.IsCSSDataDecoderX`, `Papers.arxiv_2601_01137.IsCSSDataDecoderZ`,
  `Papers.arxiv_2601_01137.temporalRepetitionRadius`,
  `Papers.arxiv_2601_01137.majorityVoteBit`, `Papers.arxiv_2601_01137.temporalMajorityVote`,
  `Papers.arxiv_2601_01137.idealDecoderFailProb`: bounded-distance decoders, temporal
  majority-vote baseline, and Equation (10) failure probability (Sections IV and V-A).
-/

@[expose] public section

namespace Papers.arxiv_2601_01137

open Polynomial QuantumCoding TauCeti
open scoped Matrix

/-! ### Stabilizer Redundancy and Syndrome Codes (Section II-A) -/

/-- Number of independent redundant X-stabilizers `rX = |C_X| - rank(hX)` of a CSS code. -/
noncomputable def redundancyX {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X]
    (C : CSSCode Q C_X C_Z) : ℕ :=
  Fintype.card C_X - C.hX.rank

/-- Defining equation for `redundancyX`. -/
theorem redundancyX_def {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X]
    (C : CSSCode Q C_X C_Z) :
    redundancyX C = Fintype.card C_X - C.hX.rank := rfl

/-- Number of independent redundant Z-stabilizers `rZ = |C_Z| - rank(hZ)` of a CSS code. -/
noncomputable def redundancyZ {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) : ℕ :=
  Fintype.card C_Z - C.hZ.rank

/-- Defining equation for `redundancyZ`. -/
theorem redundancyZ_def {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) :
    redundancyZ C = Fintype.card C_Z - C.hZ.rank := rfl

/-- A matrix `R : Matrix (Fin r) (Fin m) (ZMod 2)` is a **left-nullspace basis matrix** for
`H : Matrix (Fin m) (Fin n) (ZMod 2)` if `R * H = 0`, the rows of `R` are linearly independent,
and the row space of `R` equals the left nullspace `LinearMap.ker H.vecMulLinear`. -/
def IsLeftNullspaceBasis {m n r : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (R : Matrix (Fin r) (Fin m) (ZMod 2)) : Prop :=
  R * H = 0 ∧ LinearIndependent (ZMod 2) R.row ∧
    LinearMap.range R.vecMulLinear = LinearMap.ker H.vecMulLinear

/-- **Definition 1 (X-syndrome code)**: given a left-nullspace matrix
`RX : Matrix (Fin rX) (Fin mX) (ZMod 2)`, the classical X-syndrome code is
`C_S^X = {s ∈ (ZMod 2)^{mX} | RX *ᵥ s = 0}`. -/
def syndromeCodeX {mX mZ n rX : ℕ} (_C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RX : Matrix (Fin rX) (Fin mX) (ZMod 2)) : LinearCode (ZMod 2) (Fin mX) :=
  RX.checkedBy

/-- **Definition 1 (Z-syndrome code)**: given a left-nullspace matrix
`RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)`, the classical Z-syndrome code is
`C_S^Z = {s ∈ (ZMod 2)^{mZ} | RZ *ᵥ s = 0}`. -/
def syndromeCodeZ {mX mZ n rZ : ℕ} (_C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)) : LinearCode (ZMod 2) (Fin mZ) :=
  RZ.checkedBy

/-- Minimum Hamming distance `d_S^X` of the classical X-syndrome code `syndromeCodeX C RX`. -/
noncomputable def syndromeDistanceX {mX mZ n rX : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RX : Matrix (Fin rX) (Fin mX) (ZMod 2)) : ℕ :=
  (syndromeCodeX C RX : Set (Fin mX → ZMod 2)).hammingMinDist

/-- Minimum Hamming distance `d_S^Z` of the classical Z-syndrome code `syndromeCodeZ C RZ`. -/
noncomputable def syndromeDistanceZ {mX mZ n rZ : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)) : ℕ :=
  (syndromeCodeZ C RZ : Set (Fin mZ → ZMod 2)).hammingMinDist

/-- One-round bounded-distance measurement error correction radius `t_S^X = ⌊(d_S^X - 1)/2⌋`. -/
noncomputable def oneRoundRadiusX {mX mZ n rX : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RX : Matrix (Fin rX) (Fin mX) (ZMod 2)) : ℕ :=
  (syndromeDistanceX C RX - 1) / 2

/-- One-round bounded-distance measurement error correction radius `t_S^Z = ⌊(d_S^Z - 1)/2⌋`. -/
noncomputable def oneRoundRadiusZ {mX mZ n rZ : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)) : ℕ :=
  (syndromeDistanceZ C RZ - 1) / 2

/-! ### Circulant Matrices and Coprime Bivariate Bicycle Codes (Section III) -/

/-- Vector in `ZMod N → ZMod 2` recording the coefficients of `f % (X ^ N - 1)`. -/
noncomputable def polyCirculantVec (N : ℕ) (f : (ZMod 2)[X]) : ZMod N → ZMod 2 :=
  fun k ↦ (f % (X ^ N - 1)).coeff k.val

/-- Defining equation for `polyCirculantVec`. -/
theorem polyCirculantVec_def (N : ℕ) (f : (ZMod 2)[X]) (k : ZMod N) :
    polyCirculantVec N f k = (f % (X ^ N - 1)).coeff k.val := rfl

/-- The `N × N` binary circulant matrix associated with a polynomial `f : (ZMod 2)[X]` modulo
`X ^ N - 1`. -/
noncomputable def polyCirculantMatrix (N : ℕ) [NeZero N] (f : (ZMod 2)[X]) :
    Matrix (Fin N) (Fin N) (ZMod 2) :=
  (Matrix.circulant (polyCirculantVec N f)).reindex (ZMod.finEquiv N).toEquiv.symm
    (ZMod.finEquiv N).toEquiv.symm

/-- Defining equation for `polyCirculantMatrix`. -/
theorem polyCirculantMatrix_def (N : ℕ) [NeZero N] (f : (ZMod 2)[X]) :
    polyCirculantMatrix N f =
      (Matrix.circulant (polyCirculantVec N f)).reindex (ZMod.finEquiv N).toEquiv.symm
        (ZMod.finEquiv N).toEquiv.symm := rfl

/-- Coordinate-reversal permutation on `Fin N` corresponding to `z ↦ z⁻¹` in `ZMod N`. -/
def coordRevPerm (N : ℕ) [NeZero N] : Equiv.Perm (Fin N) :=
  (ZMod.finEquiv N).toEquiv.trans ((Equiv.neg (ZMod N)).trans (ZMod.finEquiv N).toEquiv.symm)

/-- Defining equation for `coordRevPerm`. -/
theorem coordRevPerm_def (N : ℕ) [NeZero N] :
    coordRevPerm N =
      (ZMod.finEquiv N).toEquiv.trans
        ((Equiv.neg (ZMod N)).trans (ZMod.finEquiv N).toEquiv.symm) := rfl

/-- A **coprime bivariate bicycle (BB) code** specified by coprime positive integers `ℓ, m`
(`N = ℓ * m`) and generator polynomials `a, b : (ZMod 2)[X]`. -/
structure CoprimeBBCode (ℓ m : ℕ) where
  /-- Positivity of the first cyclic dimension `ℓ`. -/
  hℓ : 0 < ℓ
  /-- Positivity of the second cyclic dimension `m`. -/
  hm : 0 < m
  /-- Coprimality `gcd(ℓ, m) = 1`. -/
  hcop : Nat.Coprime ℓ m
  /-- First bivariate bicycle generator polynomial `a(z)`. -/
  a : (ZMod 2)[X]
  /-- Second bivariate bicycle generator polynomial `b(z)`. -/
  b : (ZMod 2)[X]

namespace CoprimeBBCode

variable {ℓ m : ℕ} (C : CoprimeBBCode ℓ m)

/-- The cyclic block size `N = ℓ * m`. -/
def N (_C : CoprimeBBCode ℓ m) : ℕ := ℓ * m

/-- Defining equation for `CoprimeBBCode.N`. -/
theorem N_def : C.N = ℓ * m := rfl

instance instNeZeroN : NeZero C.N :=
  ⟨Nat.mul_ne_zero C.hℓ.ne' C.hm.ne'⟩

/-- The physical qubit blocklength `n = 2N = N + N`. -/
def length (_C : CoprimeBBCode ℓ m) : ℕ := ℓ * m + ℓ * m

/-- Defining equation for `CoprimeBBCode.length`. -/
theorem length_def : C.length = ℓ * m + ℓ * m := rfl

/-- The `N × N` binary circulant matrix `A` corresponding to `a(z)`. -/
noncomputable def matrixA : Matrix (Fin C.N) (Fin C.N) (ZMod 2) :=
  polyCirculantMatrix C.N C.a

/-- Defining equation for `CoprimeBBCode.matrixA`. -/
theorem matrixA_def : C.matrixA = polyCirculantMatrix C.N C.a := rfl

/-- The `N × N` binary circulant matrix `B` corresponding to `b(z)`. -/
noncomputable def matrixB : Matrix (Fin C.N) (Fin C.N) (ZMod 2) :=
  polyCirculantMatrix C.N C.b

/-- Defining equation for `CoprimeBBCode.matrixB`. -/
theorem matrixB_def : C.matrixB = polyCirculantMatrix C.N C.b := rfl

/-- The X-parity-check matrix `HX = [A | B]`. -/
noncomputable def HX : Matrix (Fin C.N) (Fin (C.N + C.N)) (ZMod 2) :=
  (Matrix.fromCols C.matrixA C.matrixB).submatrix id finSumFinEquiv.symm

/-- Defining equation for `CoprimeBBCode.HX`. -/
theorem HX_def :
    C.HX = (Matrix.fromCols C.matrixA C.matrixB).submatrix id finSumFinEquiv.symm := rfl

/-- The Z-parity-check matrix `HZ = [Bᵀ | Aᵀ]`. -/
noncomputable def HZ : Matrix (Fin C.N) (Fin (C.N + C.N)) (ZMod 2) :=
  (Matrix.fromCols C.matrixBᵀ C.matrixAᵀ).submatrix id finSumFinEquiv.symm

/-- Defining equation for `CoprimeBBCode.HZ`. -/
theorem HZ_def :
    C.HZ = (Matrix.fromCols C.matrixBᵀ C.matrixAᵀ).submatrix id finSumFinEquiv.symm := rfl

/-- Realization of a coprime BB code as a canonical `QuantumCoding.CSSCode` on `n = N + N`
qubits with `N` X-checks and `N` Z-checks. -/
noncomputable def toCSSCode : CSSCode (Fin (C.N + C.N)) (Fin C.N) (Fin C.N) where
  hX := C.HX
  hZ := C.HZ

/-- Defining equation for `CoprimeBBCode.toCSSCode`. -/
theorem toCSSCode_def :
    C.toCSSCode = { hX := C.HX, hZ := C.HZ } := rfl

/-- The greatest common divisor polynomial `g(z) = gcd(a(z), b(z), z^N - 1)`. -/
noncomputable def g : (ZMod 2)[X] :=
  EuclideanDomain.gcd (EuclideanDomain.gcd C.a C.b) (X ^ C.N - 1)

/-- Defining equation for `CoprimeBBCode.g`. -/
theorem g_def : C.g = EuclideanDomain.gcd (EuclideanDomain.gcd C.a C.b) (X ^ C.N - 1) := rfl

/-- The check polynomial `h(z) = (z^N - 1) / g(z)`. -/
noncomputable def checkPoly : (ZMod 2)[X] :=
  (X ^ C.N - 1) / C.g

/-- Defining equation for `CoprimeBBCode.checkPoly`. -/
theorem checkPoly_def : C.checkPoly = (X ^ C.N - 1) / C.g := rfl

end CoprimeBBCode

/-! ### Bounded-Distance Decoders, Temporal Majority Vote, and Eq. (10) (Sections IV & V-A) -/

/-- A classical decoder `dec : (Fin m → ZMod 2) → (Fin m → ZMod 2)` for a linear code
`D : LinearCode (ZMod 2) (Fin m)` is **bounded-distance of radius `t`** if for every codeword
`c ∈ D` and every error vector `e : Fin m → ZMod 2` with `hammingNorm e ≤ t`, `dec (c + e) = c`. -/
def IsBoundedDistanceDecoder {m : ℕ} (D : LinearCode (ZMod 2) (Fin m)) (t : ℕ)
    (dec : (Fin m → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  ∀ c ∈ D, ∀ e : Fin m → ZMod 2, hammingNorm e ≤ t → dec (c + e) = c

/-- An X-sector data decoder `decX : (Fin mZ → ZMod 2) → (Fin n → ZMod 2)` for a CSS code `C` is
**bounded-distance of radius `tX` up to X-stabilizers** if for every X-error `eX` of Hamming
weight at most `tX`, `decX (C.xSyndrome eX) - eX ∈ C.xStabilizerCode`. -/
def IsCSSDataDecoderX {mX mZ n : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ)) (tX : ℕ)
    (decX : (Fin mZ → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ eX : Fin n → ZMod 2, hammingNorm eX ≤ tX →
    decX (C.xSyndrome eX) - eX ∈ C.xStabilizerCode

/-- A Z-sector data decoder `decZ : (Fin mX → ZMod 2) → (Fin n → ZMod 2)` for a CSS code `C` is
**bounded-distance of radius `tZ` up to Z-stabilizers** if for every Z-error `eZ` of Hamming
weight at most `tZ`, `decZ (C.zSyndrome eZ) - eZ ∈ C.zStabilizerCode`. -/
def IsCSSDataDecoderZ {mX mZ n : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ)) (tZ : ℕ)
    (decZ : (Fin mX → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ eZ : Fin n → ZMod 2, hammingNorm eZ ≤ tZ →
    decZ (C.zSyndrome eZ) - eZ ∈ C.zStabilizerCode

/-- Per-check measurement error correction radius `t_time = ⌊(R - 1)/2⌋` of an `R`-round
temporal majority-vote repetition baseline. -/
def temporalRepetitionRadius (R : ℕ) : ℕ :=
  (R - 1) / 2

/-- Majority vote of `R` binary measurement outcomes: outputs `1` iff strictly more than half of
the `R` bits are `1`. -/
def majorityVoteBit {R : ℕ} (y : Fin R → ZMod 2) : ZMod 2 :=
  if R < 2 * (Finset.univ.filter fun r : Fin R ↦ y r = 1).card then 1 else 0

/-- Defining equation for `majorityVoteBit`. -/
theorem majorityVoteBit_def {R : ℕ} (y : Fin R → ZMod 2) :
    majorityVoteBit y =
      if R < 2 * (Finset.univ.filter fun r : Fin R ↦ y r = 1).card then 1 else 0 := rfl

/-- Per-check `R`-round temporal majority-vote decoder on `m` checks. -/
def temporalMajorityVote {m R : ℕ} (Y : Fin m → Fin R → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ majorityVoteBit (Y i)

/-- **Equation (10)**: theoretical frame error probability
`P_fail(q) = 1 - ∑_{i=0}^{tS} \binom{N}{i} q^i (1 - q)^{N - i}` of an ideal bounded-distance
syndrome decoder of radius `tS` on length `N` under i.i.d. measurement flip rate `q`. -/
def idealDecoderFailProb (N tS : ℕ) (q : ℝ) : ℝ :=
  1 - ∑ i ∈ Finset.range (tS + 1), (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i)

end Papers.arxiv_2601_01137
