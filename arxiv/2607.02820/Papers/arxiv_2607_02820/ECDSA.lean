module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, "Git Hash Chain
   Malleability", arXiv:2607.02820, https://arxiv.org/abs/2607.02820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2607_02820.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mathematical Malleation of ECDSA Signatures

This module formalizes Section 3.1 (*Mathematical malleation (ECDSA)*, `main.tex:143-148`) and
the BIP-62 low-$s$ mitigation from Section 7 (`main.tex:316`) of Jacob Ginesin, *"Git Hash Chain
Malleability"* (`arXiv:2607.02820`), on top of Mathlib's `WeierstrassCurve` and
`WeierstrassCurve.Affine.Point` elliptic curve group law.

## Main definitions

* `Papers.arxiv_2607_02820.shortWeierstrass`: short Weierstrass elliptic curve
  $y^2 = x^3 + a x + b$ over a commutative ring.
* `Papers.arxiv_2607_02820.ECDSASignature`: an ECDSA signature pair `(r, s)` in `ZMod n`.
* `Papers.arxiv_2607_02820.malleateECDSA`: algebraic malleation `(r, s) ↦ (r, -s)` (i.e.,
  `s ↦ n - s` on `{1, …, n - 1}`, using only the public curve order `n`; `main.tex:145`).
* `Papers.arxiv_2607_02820.ecdsaVerifyPoint` and `ecdsaVerify`: standard ECDSA verification
  recovering `R = (z s⁻¹) • G + (r s⁻¹) • Q` on `WeierstrassCurve.Affine.Point`.
* `Papers.arxiv_2607_02820.encodeMPI` and `encodeECDSAMPISig`: RFC 4880 §3.2 OpenPGP
  multi-precision integer (MPI) encoding for ECDSA scalars (`main.tex:147`).
* `Papers.arxiv_2607_02820.IsLowS` and `canonicalizeLowS`: BIP-62 low-$s$ canonicalization
  (`main.tex:316`).

## Main results

* `ecdsaVerifyPoint_malleate`: malleation reflects the recovered curve point to `-R`, sharing
  its $x$-coordinate (`main.tex:145`).
* `ecdsaVerify_malleate`: `(r, n - s)` verifies if and only if `(r, s)` verifies, with
  `malleateECDSA sig ≠ sig` for odd curve order `n` and `sig.s ≠ 0` (`malleateECDSA_ne`).
* `ecdsaSign_verifies`: ECDSA signing completeness paired with valid algebraic malleation.
* `encodeMPI_injective` and `encodeECDSAMPISig_malleate_ne`: distinct scalars yield distinct
  OpenPGP MPI byte encodings (`main.tex:147`).
* `isLowS_xor_malleate` and `canonicalizeLowS_malleate`: low-$s$ canonicalization eliminates
  algebraic malleation while preserving validity (`main.tex:316`).
* `ecdsa_concrete_witness`: concrete non-degenerate witness on $E : y^2 = x^3 + 2x + 2$ over
  $\mathbb{F}_{17}$ with base point $G = (5, 1)$ of prime order $19$.
-/

public section

namespace Papers.arxiv_2607_02820

open Cslib.Crypto

/-! ### Short Weierstrass curves and ECDSA verification -/

/-- A short Weierstrass curve $y^2 = x^3 + a x + b$ (`a₁ = a₂ = a₃ = 0`) over a ring `R`. -/
def shortWeierstrass {R : Type*} [Zero R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- Extract the affine $x$-coordinate of a point on a Weierstrass curve (`none` for `0`). -/
def pointXCoord {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} : W.Point → Option R
  | .zero => none
  | .some x _ _ => some x

/-- Negating a point on any Weierstrass curve preserves its $x$-coordinate (`main.tex:145`). -/
theorem pointXCoord_neg {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R}
    (P : W.Point) : pointXCoord (-P) = pointXCoord P := by
  cases P with
  | zero =>
    change pointXCoord (-(0 : W.Point)) = pointXCoord (0 : W.Point)
    rw [WeierstrassCurve.Affine.Point.neg_zero]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl

/-- On a short Weierstrass curve $y^2 = x^3 + a x + b$, point negation is literal reflection
across the $x$-axis: `-(x, y) = (x, -y)` (`main.tex:145`). -/
theorem neg_some_shortWeierstrass {R : Type*} [CommRing R] (a b x y : R)
    (h : (shortWeierstrass a b).toAffine.Nonsingular x y) :
    -(WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x (-y)
        (by
          have hneg := (WeierstrassCurve.Affine.nonsingular_neg
            (W' := (shortWeierstrass a b).toAffine) x y).mpr h
          simpa [shortWeierstrass, WeierstrassCurve.Affine.negY] using hneg) := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  congr 1
  simp [shortWeierstrass, WeierstrassCurve.Affine.negY]

/-- An ECDSA signature `(r, s)` with scalar components modulo the subgroup order `n`. -/
@[ext]
structure ECDSASignature (n : ℕ) where
  /-- First signature component `r ∈ ZMod n`. -/
  r : ZMod n
  /-- Second signature component `s ∈ ZMod n`. -/
  s : ZMod n
  deriving DecidableEq

/-- Algebraic ECDSA malleation `(r, s) ↦ (r, -s)` (`s ↦ n - s` on `{1, …, n - 1}`), consuming
only the public curve order `n` (`main.tex:145`). -/
def malleateECDSA {n : ℕ} (sig : ECDSASignature n) : ECDSASignature n :=
  { r := sig.r, s := -sig.s }

@[simp]
theorem malleateECDSA_r {n : ℕ} (sig : ECDSASignature n) : (malleateECDSA sig).r = sig.r := by rfl

@[simp]
theorem malleateECDSA_s {n : ℕ} (sig : ECDSASignature n) : (malleateECDSA sig).s = -sig.s := by rfl

/-- Algebraic ECDSA malleation is an involution. -/
@[simp]
theorem malleateECDSA_involutive {n : ℕ} (sig : ECDSASignature n) :
    malleateECDSA (malleateECDSA sig) = sig := by
  ext <;> simp [malleateECDSA]

/-- On a nonzero scalar `s` modulo `n`, `(-s).val = n - s.val`, matching `s ↦ n - s`
(`main.tex:145`). -/
theorem malleateECDSA_s_val {n : ℕ} [NeZero n] {sig : ECDSASignature n} (hs : sig.s ≠ 0) :
    (malleateECDSA sig).s.val = n - sig.s.val := by
  have : NeZero sig.s := ⟨hs⟩
  exact ZMod.val_neg_of_ne_zero sig.s

/-- For any odd curve order `n` and nonzero scalar `sig.s ≠ 0`, `malleateECDSA sig ≠ sig`. -/
theorem malleateECDSA_ne {n : ℕ} [NeZero n] (hodd : Odd n) {sig : ECDSASignature n}
    (hs : sig.s ≠ 0) : malleateECDSA sig ≠ sig := by
  intro heq
  have hs_eq : (malleateECDSA sig).s.val = sig.s.val := congrArg (fun x => x.s.val) heq
  rw [malleateECDSA_s_val hs] at hs_eq
  have hlt : sig.s.val < n := ZMod.val_lt sig.s
  rcases hodd with ⟨k, hk⟩
  omega

/-- The elliptic curve point recovered during ECDSA verification:
`R = (z * s⁻¹) • G + (r * s⁻¹) • Q` (`main.tex:145`). -/
noncomputable def ecdsaVerifyPoint {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    {E : WeierstrassCurve (ZMod p)} (G Q : E.toAffine.Point)
    (z : ZMod n) (sig : ECDSASignature n) : E.toAffine.Point :=
  (z * sig.s⁻¹).val • G + (sig.r * sig.s⁻¹).val • Q

/-- Standard ECDSA verification predicate checking `r ≠ 0`, `s ≠ 0`, `R ≠ 0`, and
`(R.x : ZMod n) = r` (`main.tex:145`). -/
noncomputable def ecdsaVerify {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : WeierstrassCurve (ZMod p)) (G Q : E.toAffine.Point)
    (z : ZMod n) (sig : ECDSASignature n) : Bool :=
  sig.r != 0 && sig.s != 0 &&
    match pointXCoord (ecdsaVerifyPoint G Q z sig) with
    | none => false
    | some x => decide ((x.val : ZMod n) = sig.r)

/-! ### Order-`n` scalar multiplication helpers -/

private theorem mod_nsmul_eq_nsmul {M : Type*} [AddCommGroup M] {n : ℕ} {P : M}
    (hP : n • P = 0) (k : ℕ) : (k % n) • P = k • P := by
  have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
  calc (k % n) • P
      = 0 + (k % n) • P := (zero_add _).symm
    _ = (k / n) • (n • P) + (k % n) • P := by rw [hP, smul_zero]
    _ = ((k / n) * n) • P + (k % n) • P := by rw [mul_nsmul']
    _ = (n * (k / n) + k % n) • P := by rw [Nat.mul_comm, add_nsmul]
    _ = k • P := by rw [hdiv]

private theorem zmod_val_neg_smul {M : Type*} [AddCommGroup M] {n : ℕ} [NeZero n]
    {P : M} (hP : n • P = 0) (a : ZMod n) : (-a).val • P = -(a.val • P) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have : NeZero a := ⟨ha⟩
    rw [ZMod.val_neg_of_ne_zero a]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt (ZMod.val_lt a)), hP]

private theorem zmod_val_add_smul {M : Type*} [AddCommGroup M] {n : ℕ} [NeZero n]
    {P : M} (hP : n • P = 0) (a b : ZMod n) :
    (a + b).val • P = a.val • P + b.val • P := by
  rw [ZMod.val_add, mod_nsmul_eq_nsmul hP, add_nsmul]

private theorem zmod_val_mul_smul {M : Type*} [AddCommGroup M] {n : ℕ}
    {P : M} (hP : n • P = 0) (a b : ZMod n) :
    (a * b).val • P = a.val • (b.val • P) := by
  rw [ZMod.val_mul, mod_nsmul_eq_nsmul hP, mul_nsmul']

/-! ### Main ECDSA algebraic malleation theorems (§3.1) -/

/-- **ECDSA Point Reflection (`main.tex:145`)**: replacing `s` by `n - s` negates the recovered
curve point `R` to `-R` whenever `G` and `Q` have order dividing `n`. -/
theorem ecdsaVerifyPoint_malleate {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    {E : WeierstrassCurve (ZMod p)} {G Q : E.toAffine.Point}
    (hG : n • G = 0) (hQ : n • Q = 0) (z : ZMod n) (sig : ECDSASignature n) :
    ecdsaVerifyPoint G Q z (malleateECDSA sig) = -(ecdsaVerifyPoint G Q z sig) := by
  simp only [ecdsaVerifyPoint, malleateECDSA, inv_neg, mul_neg]
  rw [zmod_val_neg_smul hG, zmod_val_neg_smul hQ, neg_add]

/-- **ECDSA Algebraic Malleability (`main.tex:145`)**: `(r, n - s)` passes ECDSA verification
if and only if `(r, s)` passes ECDSA verification, without using the private key. -/
theorem ecdsaVerify_malleate {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : WeierstrassCurve (ZMod p)) {G Q : E.toAffine.Point}
    (hG : n • G = 0) (hQ : n • Q = 0) (z : ZMod n) (sig : ECDSASignature n) :
    ecdsaVerify E G Q z (malleateECDSA sig) = ecdsaVerify E G Q z sig := by
  have hsneg : ((-sig.s) != (0 : ZMod n)) = (sig.s != (0 : ZMod n)) := by
    by_cases hs : sig.s = 0
    · rw [hs, neg_zero]
    · have hns : -sig.s ≠ 0 := neg_ne_zero.mpr hs
      rw [bne_iff_ne.mpr hns, bne_iff_ne.mpr hs]
  simp only [ecdsaVerify, malleateECDSA_r, malleateECDSA_s, hsneg]
  rw [ecdsaVerifyPoint_malleate hG hQ z sig, pointXCoord_neg]

/-- **ECDSA Signing Completeness and Malleability (`main.tex:145`)**: any honest ECDSA
signature `(r, s)` generated with private key `d` and nonce `k` verifies under `Q = d • G`,
and its algebraic twin `(r, -s)` also verifies validly. -/
theorem ecdsaSign_verifies {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : WeierstrassCurve (ZMod p)) {G : E.toAffine.Point} (hG : n • G = 0)
    (d k z : ZMod n)
    {x y : ZMod p} {hxy : E.toAffine.Nonsingular x y}
    (hkG : k.val • G = WeierstrassCurve.Affine.Point.some x y hxy)
    (hr : (x.val : ZMod n) ≠ 0)
    (hs : k⁻¹ * (z + (x.val : ZMod n) * d) ≠ 0) :
    let Q := d.val • G
    let sig : ECDSASignature n := ⟨(x.val : ZMod n), k⁻¹ * (z + (x.val : ZMod n) * d)⟩
    ecdsaVerify E G Q z sig = true ∧
      ecdsaVerify E G Q z (malleateECDSA sig) = true := by
  intro Q sig
  have hQ : n • Q = 0 := by
    change n • (d.val • G) = 0
    rw [smul_comm, hG, smul_zero]
  have hzd : z + (x.val : ZMod n) * d ≠ 0 := by
    intro h0
    apply hs
    rw [h0, mul_zero]
  have hpt : ecdsaVerifyPoint G Q z sig = k.val • G := by
    simp only [ecdsaVerifyPoint, sig, Q]
    rw [← zmod_val_mul_smul hG, ← zmod_val_add_smul hG]
    congr 1
    have hEq : z * (k⁻¹ * (z + (x.val : ZMod n) * d))⁻¹ +
        (x.val : ZMod n) * (k⁻¹ * (z + (x.val : ZMod n) * d))⁻¹ * d = k := by
      have hfactor : z * (k⁻¹ * (z + (x.val : ZMod n) * d))⁻¹ +
          (x.val : ZMod n) * (k⁻¹ * (z + (x.val : ZMod n) * d))⁻¹ * d =
          (z + (x.val : ZMod n) * d) * (k⁻¹ * (z + (x.val : ZMod n) * d))⁻¹ := by ring
      rw [hfactor, mul_inv, inv_inv]
      calc (z + (x.val : ZMod n) * d) * (k * (z + (x.val : ZMod n) * d)⁻¹)
          = ((z + (x.val : ZMod n) * d) * (z + (x.val : ZMod n) * d)⁻¹) * k := by ring
        _ = 1 * k := by rw [mul_inv_cancel₀ hzd]
        _ = k := one_mul k
    rw [hEq]
  have hv : ecdsaVerify E G Q z sig = true := by
    simp only [ecdsaVerify, hpt, hkG, pointXCoord, sig, bne_iff_ne, ne_eq, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨hr, hs⟩, trivial⟩
  exact ⟨hv, by rw [ecdsaVerify_malleate E hG hQ z sig, hv]⟩

/-! ### OpenPGP MPI encoding (RFC 4880 §3.2, `main.tex:147`) -/

/-- Bit length of a natural number (`0` for `0`, else `Nat.log2 m + 1`), matching RFC 4880 §3.2
OpenPGP multi-precision integer headers. -/
def natBitLength (m : ℕ) : ℕ :=
  if m = 0 then 0 else Nat.log2 m + 1

/-- Minimal big-endian byte representation of a natural number (`0 ↦ []`, no leading `0x00`). -/
def toBigEndianBytes : ℕ → List Byte
  | 0 => []
  | m + 1 =>
    let n := m + 1
    toBigEndianBytes (n / 256) ++ [⟨n % 256, Nat.mod_lt _ (by decide)⟩]

/-- Decode a big-endian byte list into a natural number. -/
def fromBigEndianBytes (bs : List Byte) : ℕ :=
  bs.foldl (fun acc b => acc * 256 + b.val) 0

/-- `fromBigEndianBytes` on the empty byte list is `0`. -/
@[simp]
theorem fromBigEndianBytes_nil : fromBigEndianBytes [] = 0 := by rfl

/-- Appending one byte to a big-endian byte list shifts by `256` and adds the byte value. -/
theorem fromBigEndianBytes_append_singleton (bs : List Byte) (b : Byte) :
    fromBigEndianBytes (bs ++ [b]) = fromBigEndianBytes bs * 256 + b.val := by
  simp [fromBigEndianBytes, List.foldl_append]

/-- Every big-endian byte list of length `k` decodes to a value strictly less than `256^k`. -/
theorem fromBigEndianBytes_lt_pow (bs : List Byte) :
    fromBigEndianBytes bs < 256 ^ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp [fromBigEndianBytes]
  | append_singleton init last ih =>
    rw [fromBigEndianBytes_append_singleton, List.length_append, List.length_singleton]
    have hpow : (256 : ℕ) ^ (init.length + 1) = 256 ^ init.length * 256 :=
      Nat.pow_succ 256 init.length
    have hlast : last.val < 256 := last.isLt
    omega

/-- Big-endian decoding is a left inverse to minimal big-endian encoding. -/
theorem fromBigEndianBytes_toBigEndianBytes (m : ℕ) :
    fromBigEndianBytes (toBigEndianBytes m) = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [toBigEndianBytes]
    | succ k =>
      simp only [toBigEndianBytes, fromBigEndianBytes_append_singleton]
      have hlt : (k + 1) / 256 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      rw [ih _ hlt]
      exact Nat.div_add_mod' (k + 1) 256

/-- Minimal big-endian encoding of any nonzero natural number has a nonzero leading byte. -/
theorem toBigEndianBytes_head_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∃ b rest, toBigEndianBytes n = b :: rest ∧ b.val ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      simp only [toBigEndianBytes]
      by_cases hq : (m + 1) / 256 = 0
      · rw [hq]
        refine ⟨⟨(m + 1) % 256, Nat.mod_lt _ (by decide)⟩, [],
          by simp [toBigEndianBytes], ?_⟩
        have hlt : m + 1 < 256 := by omega
        simp [Nat.mod_eq_of_lt hlt]
      · have hlt : (m + 1) / 256 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        rcases ih _ hlt hq with ⟨b, rest, hbe, hbne⟩
        rw [hbe]
        exact ⟨b, rest ++ [⟨(m + 1) % 256, Nat.mod_lt _ (by decide)⟩], rfl, hbne⟩

/-- Any integer `< 256^k` has minimal big-endian representation of length `≤ k`. -/
theorem toBigEndianBytes_length_le {n k : ℕ} (hn : n < 256 ^ k) :
    (toBigEndianBytes n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at hn
    have : n = 0 := by omega
    subst this; simp [toBigEndianBytes]
  | succ k ih =>
    cases n with
    | zero => simp [toBigEndianBytes]
    | succ m =>
      simp only [toBigEndianBytes, List.length_append, List.length_singleton]
      have hdiv : (m + 1) / 256 < 256 ^ k := by
        rw [Nat.pow_succ] at hn
        exact Nat.div_lt_of_lt_mul (by omega)
      have := ih hdiv
      omega

/-- Any big-endian byte list with a nonzero leading byte round-trips through
`toBigEndianBytes ∘ fromBigEndianBytes`. -/
theorem toBigEndianBytes_fromBigEndianBytes_of_head_ne_zero :
    ∀ (bs : List Byte) (b : Byte) (rest : List Byte),
      bs = b :: rest → b.val ≠ 0 → toBigEndianBytes (fromBigEndianBytes bs) = bs := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil => intro _ _ h; cases h
  | append_singleton init last ih =>
    intro b rest hcons hbne
    rw [fromBigEndianBytes_append_singleton]
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      simp only [fromBigEndianBytes, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      cases hval : last.val with
      | zero => exact absurd hval hbne
      | succ v =>
        simp only [toBigEndianBytes]
        have hdiv : (v + 1) / 256 = 0 := by
          have : v + 1 < 256 := hval ▸ last.isLt
          omega
        have hmod : (v + 1) % 256 = v + 1 := Nat.mod_eq_of_lt (hval ▸ last.isLt)
        rw [hdiv]
        simp only [toBigEndianBytes, List.nil_append, List.cons.injEq, and_true]
        ext
        exact hmod.trans hval.symm
    | cons a t =>
      simp only [List.cons_append, List.cons.injEq] at hcons
      rcases hcons with ⟨rfl, rfl⟩
      have hpos : 0 < fromBigEndianBytes (a :: t) := by
        have hstep : ∀ (xs : List Byte) (acc : ℕ), acc > 0 →
            0 < xs.foldl (fun s x => s * 256 + x.val) acc := by
          intro xs
          induction xs with
          | nil => intro acc h; exact h
          | cons y ys ihy =>
            intro acc h
            simp only [List.foldl_cons]
            exact ihy (acc * 256 + y.val) (by omega)
        simp only [fromBigEndianBytes, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
        exact hstep t a.val (Nat.pos_of_ne_zero hbne)
      have htot_pos : 0 < fromBigEndianBytes (a :: t) * 256 + last.val := by omega
      cases htot : fromBigEndianBytes (a :: t) * 256 + last.val with
      | zero => omega
      | succ m =>
        simp only [toBigEndianBytes]
        have hdiv : (m + 1) / 256 = fromBigEndianBytes (a :: t) := by
          rw [← htot]
          have hlt := last.isLt
          omega
        have hmod : (m + 1) % 256 = last.val := by
          rw [← htot]
          have hlt := last.isLt
          omega
        rw [hdiv, ih a t rfl hbne]
        congr 1
        simp only [List.cons.injEq, and_true]
        ext
        exact hmod

/-- Minimal big-endian byte encoding is injective on `ℕ`. -/
theorem toBigEndianBytes_injective : Function.Injective toBigEndianBytes := by
  intro a b h
  have h' := congrArg fromBigEndianBytes h
  simpa only [fromBigEndianBytes_toBigEndianBytes] using h'

/-- RFC 4880 §3.2 OpenPGP Multi-Precision Integer (MPI) encoding: 2-octet big-endian bit count
followed by the minimal big-endian magnitude bytes (`main.tex:147`). -/
def encodeMPI (m : ℕ) : List Byte :=
  let bits := natBitLength m
  [⟨(bits / 256) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨bits % 256, Nat.mod_lt _ (by decide)⟩] ++ toBigEndianBytes m

/-- OpenPGP MPI encoding is injective on `ℕ`. -/
theorem encodeMPI_injective : Function.Injective encodeMPI := by
  intro a b h
  have hdrop : (encodeMPI a).drop 2 = (encodeMPI b).drop 2 := congrArg (List.drop 2) h
  simp only [encodeMPI, List.cons_append, List.nil_append, List.drop_succ_cons,
    List.drop_zero] at hdrop
  exact toBigEndianBytes_injective hdrop

/-- OpenPGP ECDSA signature material consisting of the two concatenated MPIs for `r` and `s`
(`main.tex:147`). -/
def encodeECDSAMPISig {n : ℕ} (sig : ECDSASignature n) : List Byte :=
  encodeMPI sig.r.val ++ encodeMPI sig.s.val

/-- Malleating an ECDSA signature `(r, s) ↦ (r, n - s)` on an odd-order curve produces strictly
distinct OpenPGP MPI signature bytes (`main.tex:147`). -/
theorem encodeECDSAMPISig_malleate_ne {n : ℕ} [NeZero n] (hodd : Odd n)
    {sig : ECDSASignature n} (hs : sig.s ≠ 0) :
    encodeECDSAMPISig (malleateECDSA sig) ≠ encodeECDSAMPISig sig := by
  intro h
  simp only [encodeECDSAMPISig, malleateECDSA_r] at h
  have hs_mpi := List.append_cancel_left h
  have hs_val := encodeMPI_injective hs_mpi
  have hne := malleateECDSA_ne hodd hs
  apply hne
  ext
  · rfl
  · exact (ZMod.val_injective n) hs_val

/-! ### NIST P-256, P-384, and P-521 curve orders (`main.tex:147`) -/

/-- Order $n$ of NIST P-256 (secp256r1). -/
def nistP256Order : ℕ :=
  0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551

/-- Order $n$ of NIST P-384 (secp384r1). -/
def nistP384Order : ℕ :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973

/-- Order $n$ of NIST P-521 (secp521r1). -/
def nistP521Order : ℕ :=
  0x1FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA * 2 ^ 256 +
    0x51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

/-- All three NIST curves supported by OpenPGP ECDSA have odd orders (`main.tex:147`), so
`s ↦ n - s` has no nonzero fixed points on any of P-256, P-384, or P-521. -/
theorem nistOrders_odd : Odd nistP256Order ∧ Odd nistP384Order ∧ Odd nistP521Order := by
  refine ⟨⟨nistP256Order / 2, by norm_num [nistP256Order]⟩,
    ⟨nistP384Order / 2, by norm_num [nistP384Order]⟩,
    ⟨nistP521Order / 2, by norm_num [nistP521Order]⟩⟩

private theorem natBitLength_eq_of_bounds {m k : ℕ} (hlo : 2 ^ k ≤ m) (hhi : m < 2 ^ (k + 1)) :
    natBitLength m = k + 1 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hlo)
  simp only [natBitLength, hm0, ↓reduceIte]
  have hlog : Nat.log2 m = k := (Nat.log2_eq_iff hm0).mpr ⟨hlo, hhi⟩
  rw [hlog]

/-- The three NIST curve orders have strictly separated bit lengths (`256`, `384`, `521`),
matching curve inference from scalar bit length in `main.tex:147`. -/
theorem nistOrders_bitLengths :
    natBitLength nistP256Order = 256 ∧
      natBitLength nistP384Order = 384 ∧
      natBitLength nistP521Order = 521 := by
  have h383 : (2 : ℕ) ^ 383 = 2 ^ 256 * 2 ^ 127 := by rw [← pow_add]
  have h384 : (2 : ℕ) ^ 384 = 2 ^ 256 * 2 ^ 128 := by rw [← pow_add]
  have h520 : (2 : ℕ) ^ 520 = 2 ^ 256 * 2 ^ 256 * 2 ^ 8 := by rw [← pow_add, ← pow_add]
  have h521 : (2 : ℕ) ^ 521 = 2 ^ 256 * 2 ^ 256 * 2 ^ 9 := by rw [← pow_add, ← pow_add]
  refine ⟨natBitLength_eq_of_bounds (k := 255) ?_ ?_,
    natBitLength_eq_of_bounds (k := 383) ?_ ?_,
    natBitLength_eq_of_bounds (k := 520) ?_ ?_⟩
  · norm_num [nistP256Order]
  · norm_num [nistP256Order]
  · rw [h383]; norm_num [nistP384Order]
  · rw [h384]; norm_num [nistP384Order]
  · rw [h520]; norm_num [nistP521Order]
  · rw [h521]; norm_num [nistP521Order]

/-! ### BIP-62 Low-$s$ Canonicalization Mitigation (§7, `main.tex:316`) -/

/-- BIP-62 low-$s$ canonicalization predicate: `2 * s.val ≤ n` (`main.tex:316`). -/
def IsLowS {n : ℕ} (sig : ECDSASignature n) : Prop :=
  2 * sig.s.val ≤ n

/-- Canonicalize an ECDSA signature to its low-$s$ representative (`main.tex:316`). -/
def canonicalizeLowS {n : ℕ} (sig : ECDSASignature n) : ECDSASignature n :=
  if 2 * sig.s.val ≤ n then sig else malleateECDSA sig

/-- For odd curve order `n` and `sig.s ≠ 0`, exactly one of `sig` and `malleateECDSA sig`
satisfies `IsLowS` (`main.tex:316`). -/
theorem isLowS_xor_malleate {n : ℕ} [NeZero n] (hodd : Odd n)
    {sig : ECDSASignature n} (hs : sig.s ≠ 0) :
    IsLowS sig ↔ ¬ IsLowS (malleateECDSA sig) := by
  simp only [IsLowS, malleateECDSA_s_val hs]
  have hlt : sig.s.val < n := ZMod.val_lt sig.s
  rcases hodd with ⟨k, hk⟩
  omega

/-- `canonicalizeLowS` always outputs a low-$s$ signature. -/
theorem isLowS_canonicalizeLowS {n : ℕ} [NeZero n] (sig : ECDSASignature n) :
    IsLowS (canonicalizeLowS sig) := by
  unfold canonicalizeLowS IsLowS
  split_ifs with h
  · exact h
  · by_cases hs : sig.s = 0
    · exfalso; apply h; simp [hs]
    · rw [malleateECDSA_s_val hs]
      have hlt : sig.s.val < n := ZMod.val_lt sig.s
      omega

/-- **Low-$s$ canonicalization eliminates ECDSA malleation (`main.tex:316`)**: both `(r, s)`
and `(r, n - s)` normalize to the exact same low-$s$ signature. -/
theorem canonicalizeLowS_malleate {n : ℕ} [NeZero n] (hodd : Odd n)
    {sig : ECDSASignature n} (hs : sig.s ≠ 0) :
    canonicalizeLowS (malleateECDSA sig) = canonicalizeLowS sig := by
  have hxor := isLowS_xor_malleate hodd hs
  unfold canonicalizeLowS
  by_cases h : 2 * sig.s.val ≤ n
  · have hnot : ¬ (2 * (malleateECDSA sig).s.val ≤ n) := hxor.mp h
    simp only [h, hnot, ↓reduceIte, malleateECDSA_involutive]
  · have hyes : 2 * (malleateECDSA sig).s.val ≤ n := by
      by_contra hcontra
      exact h (hxor.mpr hcontra)
    simp only [h, hyes, ↓reduceIte]

/-- Low-$s$ canonicalization preserves ECDSA signature verification. -/
theorem ecdsaVerify_canonicalizeLowS {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : WeierstrassCurve (ZMod p)) {G Q : E.toAffine.Point}
    (hG : n • G = 0) (hQ : n • Q = 0) (z : ZMod n) (sig : ECDSASignature n) :
    ecdsaVerify E G Q z (canonicalizeLowS sig) = ecdsaVerify E G Q z sig := by
  unfold canonicalizeLowS
  split_ifs
  · rfl
  · exact ecdsaVerify_malleate E hG hQ z sig

/-! ### Concrete Non-Degenerate Witness on $E : y^2 = x^3 + 2x + 2$ over $\mathbb{F}_{17}$ -/

/-- Concrete short Weierstrass elliptic curve $E : y^2 = x^3 + 2x + 2$ over $\mathbb{F}_{17}$,
which has prime group order $19$. -/
def witnessCurve : WeierstrassCurve (ZMod 17) :=
  shortWeierstrass 2 2

private theorem witnessG_nonsingular : witnessCurve.toAffine.Nonsingular 5 1 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  refine ⟨by decide, Or.inr (by decide)⟩

/-- Base point $G = (5, 1)$ on `witnessCurve` over $\mathbb{F}_{17}$. -/
def witnessG : witnessCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 5 1 witnessG_nonsingular

private theorem witness_ns_6_3 : witnessCurve.toAffine.Nonsingular 6 3 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  refine ⟨by decide, Or.inr (by decide)⟩

/-- Nonsingularity of $(3, 1)$ on `witnessCurve` over $\mathbb{F}_{17}$ (the point $4G$). -/
theorem witness_ns_3_1 : witnessCurve.toAffine.Nonsingular 3 1 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  refine ⟨by decide, Or.inr (by decide)⟩

private theorem witness_ns_13_7 : witnessCurve.toAffine.Nonsingular 13 7 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  refine ⟨by decide, Or.inr (by decide)⟩

private theorem witness_ns_7_6 : witnessCurve.toAffine.Nonsingular 7 6 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  refine ⟨by decide, Or.inr (by decide)⟩

private theorem witness_ns_7_11 : witnessCurve.toAffine.Nonsingular 7 11 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  refine ⟨by decide, Or.inr (by decide)⟩

/-- Fact instance witnessing `Nat.Prime 17` for the concrete $\mathbb{F}_{17}$ elliptic-curve
witness (scoped to this module's concrete witness section, never global). -/
local instance instFactPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Fact instance witnessing `Nat.Prime 19` for the concrete prime-order-$19$ elliptic-curve
subgroup witness (scoped to this module's concrete witness section, never global). -/
local instance instFactPrime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem witness_add_self {x y x' y' ℓ : ZMod 17}
    (h : witnessCurve.toAffine.Nonsingular x y)
    (h' : witnessCurve.toAffine.Nonsingular x' y')
    (hy : y + y ≠ 0)
    (hℓ : ℓ * (y + y) = 3 * x ^ 2 + 2)
    (hx' : ℓ ^ 2 - x - x = x')
    (hy' : -(y + ℓ * (x' - x)) = y') :
    WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some x' y' h' := by
  have hnegY : witnessCurve.toAffine.negY x y = -y := by
    simp [witnessCurve, shortWeierstrass, WeierstrassCurve.Affine.negY]
  have hsub : y - witnessCurve.toAffine.negY x y = y + y := by
    rw [hnegY, sub_neg_eq_add]
  have hne : y ≠ witnessCurve.toAffine.negY x y := sub_ne_zero.mp (hsub ▸ hy)
  have hslope : witnessCurve.toAffine.slope x x y y = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne, hsub]
    have hnum : 3 * x ^ 2 + 2 * witnessCurve.toAffine.a₂ * x + witnessCurve.toAffine.a₄ -
        witnessCurve.toAffine.a₁ * y = 3 * x ^ 2 + 2 := by
      simp only [witnessCurve, shortWeierstrass]
      ring
    rw [hnum]
    exact (div_eq_iff hy).mpr hℓ.symm
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne]
  congr 1
  · rw [hslope]
    simpa [witnessCurve, shortWeierstrass, WeierstrassCurve.Affine.addX] using hx'
  · rw [hslope]
    simp only [witnessCurve, shortWeierstrass, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.addX]
    rw [← hy', ← hx']
    ring

private theorem witness_add_ne {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : ZMod 17}
    (h₁ : witnessCurve.toAffine.Nonsingular x₁ y₁)
    (h₂ : witnessCurve.toAffine.Nonsingular x₂ y₂)
    (h₃ : witnessCurve.toAffine.Nonsingular x₃ y₃)
    (hx : x₁ - x₂ ≠ 0)
    (hℓ : ℓ * (x₁ - x₂) = y₁ - y₂)
    (hx₃ : ℓ ^ 2 - x₁ - x₂ = x₃)
    (hy₃ : -(y₁ + ℓ * (x₃ - x₁)) = y₃) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have hxne : x₁ ≠ x₂ := sub_ne_zero.mp hx
  have hslope : witnessCurve.toAffine.slope x₁ x₂ y₁ y₂ = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxne]
    exact (div_eq_iff hx).mpr hℓ.symm
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  congr 1
  · rw [hslope]
    simpa [witnessCurve, shortWeierstrass, WeierstrassCurve.Affine.addX] using hx₃
  · rw [hslope]
    simp only [witnessCurve, shortWeierstrass, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.addX]
    rw [← hy₃, ← hx₃]
    ring

/-- The base point $G = (5, 1)$ on $y^2 = x^3 + 2x + 2$ over $\mathbb{F}_{17}$ has order
dividing $19$ (in fact exact prime order $19$) and satisfies $4G = (3, 1)$. -/
theorem witnessG_order_19 :
    19 • witnessG = 0 ∧
      4 • witnessG = WeierstrassCurve.Affine.Point.some 3 1 witness_ns_3_1 := by
  have h2 : witnessG + witnessG = WeierstrassCurve.Affine.Point.some 6 3 witness_ns_6_3 :=
    witness_add_self (ℓ := 13) witnessG_nonsingular witness_ns_6_3
      (by decide) (by decide) (by decide) (by decide)
  have h2s : 2 • witnessG = WeierstrassCurve.Affine.Point.some 6 3 witness_ns_6_3 := by
    rw [two_nsmul]; exact h2
  have h4 : 4 • witnessG = WeierstrassCurve.Affine.Point.some 3 1 witness_ns_3_1 := by
    have h4eq : 4 • witnessG = (2 • witnessG) + (2 • witnessG) := by
      rw [← add_nsmul]
    rw [h4eq, h2s]
    exact witness_add_self (ℓ := 7) witness_ns_6_3 witness_ns_3_1
      (by decide) (by decide) (by decide) (by decide)
  have h8 : 8 • witnessG = WeierstrassCurve.Affine.Point.some 13 7 witness_ns_13_7 := by
    have h8eq : 8 • witnessG = (4 • witnessG) + (4 • witnessG) := by
      rw [← add_nsmul]
    rw [h8eq, h4]
    exact witness_add_self (ℓ := 6) witness_ns_3_1 witness_ns_13_7
      (by decide) (by decide) (by decide) (by decide)
  have h9 : 9 • witnessG = WeierstrassCurve.Affine.Point.some 7 6 witness_ns_7_6 := by
    have h9eq : 9 • witnessG = (8 • witnessG) + witnessG := by
      rw [succ_nsmul]
    rw [h9eq, h8]
    exact witness_add_ne (ℓ := 5) witness_ns_13_7 witnessG_nonsingular witness_ns_7_6
      (by decide) (by decide) (by decide) (by decide)
  have h10 : 10 • witnessG = WeierstrassCurve.Affine.Point.some 7 11 witness_ns_7_11 := by
    have h10eq : 10 • witnessG = (9 • witnessG) + witnessG := by
      rw [succ_nsmul]
    rw [h10eq, h9]
    exact witness_add_ne (ℓ := 11) witness_ns_7_6 witnessG_nonsingular witness_ns_7_11
      (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 • witnessG = 0 := by
    have h19eq : 19 • witnessG = (10 • witnessG) + (9 • witnessG) := by
      rw [← add_nsmul]
    rw [h19eq, h10, h9]
    apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
    simp only [witnessCurve, shortWeierstrass, WeierstrassCurve.Affine.negY]
    decide
  exact ⟨h19, h4⟩

/-- **Concrete Non-Degenerate ECDSA Malleation Witness**: on $E : y^2 = x^3 + 2x + 2$ over
$\mathbb{F}_{17}$ with base point $G = (5, 1)$ of order $19$, private key $d = 2$, digest
$z = 5$, and nonce $k = 4$, the honest signature `(r = 3, s = 17)` and its algebraic twin
`(r = 3, s' = 2)` both verify validly under `Q = 2 • G`, have distinct OpenPGP MPI byte
encodings, and collapse under BIP-62 low-$s$ canonicalization. -/
theorem ecdsa_concrete_witness :
    let Q := (2 : ZMod 19).val • witnessG
    let sig : ECDSASignature 19 := ⟨3, 17⟩
    ecdsaVerify witnessCurve witnessG Q 5 sig = true ∧
      ecdsaVerify witnessCurve witnessG Q 5 (malleateECDSA sig) = true ∧
      malleateECDSA sig = ⟨3, 2⟩ ∧
      encodeECDSAMPISig (malleateECDSA sig) ≠ encodeECDSAMPISig sig ∧
      canonicalizeLowS sig = canonicalizeLowS (malleateECDSA sig) := by
  have ⟨h19, h4⟩ := witnessG_order_19
  have h4val : ((4 : ZMod 19).val) • witnessG =
      WeierstrassCurve.Affine.Point.some 3 1 witness_ns_3_1 := by
    rw [ZMod.val_ofNat_of_lt (by decide)]
    exact h4
  have h4inv : (4 : ZMod 19)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
  have hsne : (4 : ZMod 19)⁻¹ * (5 + ((3 : ZMod 17).val : ZMod 19) * 2) ≠ 0 := by
    rw [h4inv]; decide
  have hsign := ecdsaSign_verifies witnessCurve h19 (2 : ZMod 19) (4 : ZMod 19) (5 : ZMod 19)
    h4val (by decide) hsne
  have hsig_eq : (⟨((3 : ZMod 17).val : ZMod 19),
      (4 : ZMod 19)⁻¹ * (5 + ((3 : ZMod 17).val : ZMod 19) * 2)⟩ : ECDSASignature 19) =
      ⟨3, 17⟩ := by
    rw [h4inv]; decide
  rw [hsig_eq] at hsign
  have hodd : Odd (19 : ℕ) := ⟨9, by decide⟩
  refine ⟨hsign.1, hsign.2, by decide,
    encodeECDSAMPISig_malleate_ne hodd (by decide),
    (canonicalizeLowS_malleate hodd (by decide)).symm⟩

end Papers.arxiv_2607_02820
