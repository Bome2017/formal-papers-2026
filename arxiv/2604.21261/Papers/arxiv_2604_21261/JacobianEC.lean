module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "ECCFROG522PP: An
   Enhanced 522 bit Weierstrass Elliptic Curve", arXiv:2604.21261,
   https://arxiv.org/abs/2604.21261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verified Jacobian Elliptic Curve Arithmetic and Goldwasser–Kilian ECPP Engine

This module provides a computable Jacobian projective arithmetic engine over `ℕ` modulo `n` for
short Weierstrass curves `y^2 = x^3 + a x + b`, augmented with a Montgomery batch-coprimality
accumulator, together with soundness proofs into Mathlib's `WeierstrassCurve.Affine.Point` over
`ZMod ℓ` for every prime factor `ℓ ∣ n`.

Combining the Jacobian soundness theorem with Hasse's bound (`WeierstrassCurve.hasse_bound` from
`CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse`) yields a kernel-verified
Goldwasser–Kilian ECPP primality verifier (`prime_of_ecppChain`) as well as verified large scalar
multiplication (`nsmul_eq_zero_of_jMul`) for the 522-bit ECCFROG522PP curve (`arXiv:2604.21261`).

## Main definitions

* `JPt`: Jacobian projective coordinates `(x, y, z)` over `ℕ`.
* `shortCurve`: canonical Mathlib short Weierstrass curve `y^2 = x^3 + a x + b` over `ZMod ℓ`.
* `jDblChecked`, `jAddChecked`, `jMulChecked`: batch-coprimality-checked Jacobian arithmetic.
* `EcppStep`, `ecppStepCheck`, `ecppChainCheck`: Goldwasser–Kilian ECPP certificate checkers.
* `trialDivCheck`: bounded trial-division primality checker for small base primes.

## Main results

* `nsmul_eq_zero_of_jMul`: sound verification of `k • P = 0` in `WeierstrassCurve.Affine.Point`.
* `prime_of_ecppStep`, `prime_of_ecppChain`: Goldwasser–Kilian ECPP soundness theorems.
* `prime_of_trialDivCheck`: trial-division primality soundness for small base primes.
-/

public section

namespace Papers.arxiv_2604_21261

/-- Jacobian projective coordinates `(x, y, z)` representing `(x / z^2, y / z^3)` when `z ≠ 0`
and the point at infinity when `z = 0`. -/
@[ext]
structure JPt where
  /-- Projective `X`-coordinate. -/
  x : Nat
  /-- Projective `Y`-coordinate. -/
  y : Nat
  /-- Projective `Z`-coordinate. -/
  z : Nat
  deriving DecidableEq

/-- Modular subtraction `(x - y) mod n` on natural numbers. -/
@[expose] def subMod (n x y : Nat) : Nat :=
  (x + (n - y % n)) % n

/-- Checked Jacobian point doubling modulo `n` for `y^2 = x^3 + a x + b`, multiplying all nonzero
branch guards (`z`, `y`) into the batch-coprimality accumulator `prod`. -/
@[expose] def jDblChecked (n a : Nat) (P : JPt) (prod : Nat) : JPt × Nat :=
  let z1 := P.z % n
  let y1 := P.y % n
  if z1 == 0 || y1 == 0 then
    (⟨0, 1, 0⟩, prod)
  else
    let x1 := P.x % n
    let y1sq := (y1 * y1) % n
    let s := (4 * x1 * y1sq) % n
    let z1sq := (z1 * z1) % n
    let z1q := (z1sq * z1sq) % n
    let m := (3 * ((x1 * x1) % n) + a * z1q) % n
    let x3 := subMod n ((m * m) % n) ((2 * s) % n)
    let y3 := subMod n ((m * subMod n s x3) % n) ((8 * ((y1sq * y1sq) % n)) % n)
    let z3 := (2 * y1 * z1) % n
    let prod' := (prod * ((z1 * y1) % n)) % n
    (⟨x3, y3, z3⟩, prod')

/-- Checked Jacobian point addition modulo `n` for `y^2 = x^3 + a x + b`, multiplying all nonzero
branch guards (`P.z`, `Q.z`, and `u2 - u1`) into the batch-coprimality accumulator `prod`. -/
@[expose] def jAddChecked (n a : Nat) (P Q : JPt) (prod : Nat) : JPt × Nat :=
  let pz := P.z % n
  let qz := Q.z % n
  if pz == 0 then
    (Q, prod)
  else if qz == 0 then
    (P, prod)
  else
    let z1sq := (pz * pz) % n
    let z2sq := (qz * qz) % n
    let u1 := (P.x * z2sq) % n
    let u2 := (Q.x * z1sq) % n
    let s1 := (P.y * ((qz * z2sq) % n)) % n
    let s2 := (Q.y * ((pz * z1sq) % n)) % n
    let pzqz := (pz * qz) % n
    if u1 == u2 then
      if s1 == s2 then
        jDblChecked n a P ((prod * pzqz) % n)
      else if (s1 + s2) % n == 0 then
        (⟨0, 1, 0⟩, (prod * pzqz) % n)
      else
        (⟨0, 1, 0⟩, 0)
    else
      let h := subMod n u2 u1
      let r := subMod n s2 s1
      let h2 := (h * h) % n
      let h3 := (h2 * h) % n
      let u1h2 := (u1 * h2) % n
      let x3 := subMod n (subMod n ((r * r) % n) h3) ((2 * u1h2) % n)
      let y3 := subMod n ((r * subMod n u1h2 x3) % n) ((s1 * h3) % n)
      let z3 := (h * pzqz) % n
      let prod' := (prod * ((pzqz * h) % n)) % n
      (⟨x3, y3, z3⟩, prod')

/-- Auxiliary binary double-and-add loop for checked Jacobian scalar multiplication. -/
@[expose] def jMulAux (n a : Nat) : Nat → Nat → JPt → JPt → Nat → JPt × Nat
  | 0, _, acc, _, prod => (acc, prod)
  | fuel + 1, k, acc, base, prod =>
    if k == 0 then
      (acc, prod)
    else
      let (acc', prod1) :=
        if k % 2 == 1 then jAddChecked n a acc base prod else (acc, prod)
      let (base', prod2) := jDblChecked n a base prod1
      jMulAux n a fuel (k / 2) acc' base' prod2

/-- Checked Jacobian scalar multiplication `k • P` modulo `n` with recursion fuel `fuel`. -/
@[expose] def jMulChecked (n a fuel k : Nat) (P : JPt) (prod : Nat) : JPt × Nat :=
  jMulAux n a fuel k ⟨0, 1, 0⟩ P prod

/-- Short Weierstrass elliptic curve `y^2 = x^3 + a x + b` over `ZMod ℓ`. -/
@[expose] def shortCurve (ℓ a b : Nat) : WeierstrassCurve (ZMod ℓ) :=
  WeierstrassCurve.ofCubic 0 (a : ZMod ℓ) (b : ZMod ℓ)

/-- A short Weierstrass curve `WeierstrassCurve.ofCubic 0 a' (b : ZMod ℓ)` with `(a : ZMod ℓ) = a'`
coincides with `shortCurve ℓ a b`. -/
theorem ofCubic_eq_shortCurve {ℓ a b : Nat} {a' : ZMod ℓ} (ha : (a : ZMod ℓ) = a') :
    WeierstrassCurve.ofCubic 0 a' (b : ZMod ℓ) = shortCurve ℓ a b := by
  rw [← ha, shortCurve]

/-- A Goldwasser–Kilian ECPP primality certificate step proving `n.Prime` from `q.Prime`. -/
@[ext]
structure EcppStep where
  /-- Candidate prime `n` to be certified. -/
  n : Nat
  /-- Curve coefficient `a` modulo `n`. -/
  a : Nat
  /-- Curve coefficient `b` modulo `n`. -/
  b : Nat
  /-- Base point `x`-coordinate modulo `n`. -/
  x : Nat
  /-- Base point `y`-coordinate modulo `n`. -/
  y : Nat
  /-- Claimed curve order `m`. -/
  m : Nat
  /-- Large prime divisor `q ∣ m` satisfying the Hasse threshold. -/
  q : Nat
  /-- Integer upper bound `L` with `n ≤ L^2`. -/
  L : Nat
  /-- Integer upper bound `S` with `L ≤ S^2` and `L + 1 + 2 * S < q`. -/
  S : Nat
  deriving DecidableEq

/-- Computable Boolean verifier for a single Goldwasser–Kilian ECPP certificate step. -/
@[expose] def ecppStepCheck (s : EcppStep) : Bool :=
  let n := s.n
  let a := s.a % n
  let b := s.b % n
  let disc := (4 * (((a * a) % n) * a % n) + 27 * ((b * b) % n)) % n
  let lhs := (s.y * s.y) % n
  let rhs := (((s.x * s.x) % n) * s.x + a * s.x + b) % n
  if 1 < n && Nat.gcd n 6 == 1 && Nat.gcd disc n == 1 && lhs == rhs &&
      0 < s.q && 0 < s.m && s.m % s.q == 0 && s.m < 2 ^ 530 &&
      n ≤ s.L * s.L && s.L ≤ s.S * s.S && s.L + 1 + 2 * s.S < s.q then
    let (Q, prod1) := jMulChecked n a 530 (s.m / s.q) ⟨s.x % n, s.y % n, 1⟩ 1
    let prod2 := (prod1 * (Q.z % n)) % n
    let (R, prod3) := jMulChecked n a 530 s.q Q prod2
    (R.z % n == 0) && (Nat.gcd prod3 n == 1)
  else
    false

/-- Computable Boolean verifier for a descending chain of ECPP steps from `n` down to `qBase`. -/
@[expose] def ecppChainCheck (n qBase : Nat) : List EcppStep → Bool
  | [] => n == qBase
  | s :: rest => (s.n == n) && ecppStepCheck s && ecppChainCheck s.q qBase rest

/-- Auxiliary bounded trial-division loop checking that `n` has no divisor in `[d, d + steps)`. -/
@[expose] def trialDivLoop (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, d => if n % d == 0 then false else trialDivLoop n steps (d + 1)

/-- Computable trial-division primality checker for small primes (`1 < n`, no divisor in `[2, b]`,
and `n < (b + 1)^2`). -/
@[expose] def trialDivCheck (n bound : Nat) : Bool :=
  (1 < n) && (n < (bound + 1) * (bound + 1)) && trialDivLoop n (bound - 1) 2

section Soundness

private lemma cast_mod_of_dvd {ℓ n : Nat} (hdvd : ℓ ∣ n) (x : Nat) :
    ((x % n : Nat) : ZMod ℓ) = (x : ZMod ℓ) := by
  have h1 : x = n * (x / n) + x % n := (Nat.div_add_mod x n).symm
  obtain ⟨k, rfl⟩ := hdvd
  have h2 : (x : ZMod ℓ) = (ℓ : ZMod ℓ) * (k : ZMod ℓ) * ((x / (ℓ * k) : Nat) : ZMod ℓ) +
      ((x % (ℓ * k) : Nat) : ZMod ℓ) := by
    have := congrArg (Nat.cast (R := ZMod ℓ)) h1
    push_cast at this
    simpa [mul_assoc] using this
  simpa using h2.symm

private lemma cast_subMod_of_dvd {ℓ n : Nat} (hn : n ≠ 0) (hdvd : ℓ ∣ n) (x y : Nat) :
    ((subMod n x y : Nat) : ZMod ℓ) = (x : ZMod ℓ) - (y : ZMod ℓ) := by
  unfold subMod
  rw [cast_mod_of_dvd hdvd]
  have hle : y % n ≤ n := le_of_lt (Nat.mod_lt y (Nat.pos_of_ne_zero hn))
  have hcast : ((n - y % n : Nat) : ZMod ℓ) = (n : ZMod ℓ) - ((y % n : Nat) : ZMod ℓ) :=
    Nat.cast_sub hle
  have hn0 : (n : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff n ℓ).mpr hdvd
  push_cast
  rw [hcast, hn0, cast_mod_of_dvd hdvd]
  ring

private lemma zmod_ne_zero_of_coprime {ℓ n x : Nat} [Fact ℓ.Prime]
    (hdvd : ℓ ∣ n) (hcop : Nat.gcd x n = 1) : (x : ZMod ℓ) ≠ 0 := by
  intro hx0
  have hℓx : ℓ ∣ x := (ZMod.natCast_eq_zero_iff x ℓ).mp hx0
  have hℓg : ℓ ∣ Nat.gcd x n := Nat.dvd_gcd hℓx hdvd
  rw [hcop] at hℓg
  exact (Fact.out : ℓ.Prime).not_dvd_one hℓg

private lemma two_ne_zero_zmod {ℓ n : Nat} [Fact ℓ.Prime]
    (hdvd : ℓ ∣ n) (h6 : Nat.gcd n 6 = 1) : (2 : ZMod ℓ) ≠ 0 := by
  intro h2
  have hℓ2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2
  have hℓ6 : ℓ ∣ 6 := dvd_trans hℓ2 (by decide)
  have hℓg : ℓ ∣ Nat.gcd n 6 := Nat.dvd_gcd hdvd hℓ6
  rw [h6] at hℓg
  exact (Fact.out : ℓ.Prime).not_dvd_one hℓg

private lemma shortCurve_Δ (ℓ a b : Nat) :
    (shortCurve ℓ a b).Δ = -16 * (4 * (a : ZMod ℓ) ^ 3 + 27 * (b : ZMod ℓ) ^ 2) := by
  simp only [shortCurve, WeierstrassCurve.ofCubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma shortCurve_isElliptic_of_coprime {ℓ n a b : Nat} [Fact ℓ.Prime]
    (hdvd : ℓ ∣ n) (h6 : Nat.gcd n 6 = 1)
    (hdisc : Nat.gcd ((4 * (((a * a) % n) * a % n) + 27 * ((b * b) % n)) % n) n = 1) :
    (shortCurve ℓ a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  apply isUnit_iff_ne_zero.mpr
  rw [shortCurve_Δ]
  have h2 : (2 : ZMod ℓ) ≠ 0 := two_ne_zero_zmod hdvd h6
  have h16 : (-16 : ZMod ℓ) ≠ 0 := by
    have : (-16 : ZMod ℓ) = -(2 : ZMod ℓ) ^ 4 := by ring
    rw [this, neg_ne_zero]
    exact pow_ne_zero 4 h2
  have hdne : (4 * (a : ZMod ℓ) ^ 3 + 27 * (b : ZMod ℓ) ^ 2) ≠ 0 := by
    have hnz := zmod_ne_zero_of_coprime hdvd hdisc
    have hcast :
        (((4 * (((a * a) % n) * a % n) + 27 * ((b * b) % n)) % n : Nat) : ZMod ℓ) =
          4 * (a : ZMod ℓ) ^ 3 + 27 * (b : ZMod ℓ) ^ 2 := by
      rw [cast_mod_of_dvd hdvd]
      push_cast
      rw [cast_mod_of_dvd hdvd, cast_mod_of_dvd hdvd]
      push_cast
      rw [cast_mod_of_dvd hdvd]
      push_cast
      ring
    rwa [hcast] at hnz
  exact mul_ne_zero h16 hdne

private lemma shortCurve_equation_iff {ℓ a b : Nat} (x y : ZMod ℓ) :
    (shortCurve ℓ a b).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + (a : ZMod ℓ) * x + (b : ZMod ℓ) := by
  simp only [shortCurve, WeierstrassCurve.ofCubic, WeierstrassCurve.Affine.equation_iff]
  constructor <;> intro h <;> linear_combination h

/-- Validity of a Jacobian triple `(x, y, z)` on `shortCurve ℓ a b`: either `z = 0` in `ZMod ℓ`
(point at infinity) or `y^2 = x^3 + a x z^4 + b z^6` in `ZMod ℓ`. -/
private def JPt.Valid (ℓ a b : Nat) (P : JPt) : Prop :=
  (P.z : ZMod ℓ) = 0 ∨
    (P.y : ZMod ℓ) ^ 2 =
      (P.x : ZMod ℓ) ^ 3 + (a : ZMod ℓ) * (P.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 4 +
      (b : ZMod ℓ) * (P.z : ZMod ℓ) ^ 6

private lemma JPt.valid_zero (ℓ a b : Nat) : (JPt.mk 0 1 0).Valid ℓ a b :=
  Or.inl (by simp)

private lemma JPt.affine_equation {ℓ a b : Nat} [Fact ℓ.Prime] {P : JPt}
    (hP : P.Valid ℓ a b) (hz : (P.z : ZMod ℓ) ≠ 0) :
    (shortCurve ℓ a b).toAffine.Equation
      ((P.x : ZMod ℓ) / (P.z : ZMod ℓ) ^ 2) ((P.y : ZMod ℓ) / (P.z : ZMod ℓ) ^ 3) := by
  rw [shortCurve_equation_iff]
  have heq := hP.resolve_left hz
  have hz2 : (P.z : ZMod ℓ) ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hz3 : (P.z : ZMod ℓ) ^ 3 ≠ 0 := pow_ne_zero 3 hz
  field_simp [hz2, hz3]
  linear_combination heq

/-- Interpret a valid Jacobian point as an affine point on `shortCurve ℓ a b`. -/
private noncomputable def JPt.toPoint {ℓ a b : Nat} [Fact ℓ.Prime]
    [(shortCurve ℓ a b).IsElliptic] (P : JPt) (hP : P.Valid ℓ a b) :
    (shortCurve ℓ a b).toAffine.Point :=
  if hz : (P.z : ZMod ℓ) = 0 then
    0
  else
    .some ((P.x : ZMod ℓ) / (P.z : ZMod ℓ) ^ 2) ((P.y : ZMod ℓ) / (P.z : ZMod ℓ) ^ 3)
      ((shortCurve ℓ a b).toAffine.equation_iff_nonsingular.mp (P.affine_equation hP hz))

private lemma JPt.toPoint_of_z_eq_zero {ℓ a b : Nat} [Fact ℓ.Prime]
    [(shortCurve ℓ a b).IsElliptic] {P : JPt} (hP : P.Valid ℓ a b) (hz : (P.z : ZMod ℓ) = 0) :
    P.toPoint hP = 0 := by
  simp [JPt.toPoint, hz]

private lemma JPt.toPoint_of_z_ne_zero {ℓ a b : Nat} [Fact ℓ.Prime]
    [(shortCurve ℓ a b).IsElliptic] {P : JPt} (hP : P.Valid ℓ a b) (hz : (P.z : ZMod ℓ) ≠ 0) :
    P.toPoint hP =
      .some ((P.x : ZMod ℓ) / (P.z : ZMod ℓ) ^ 2) ((P.y : ZMod ℓ) / (P.z : ZMod ℓ) ^ 3)
        ((shortCurve ℓ a b).toAffine.equation_iff_nonsingular.mp (P.affine_equation hP hz)) := by
  simp [JPt.toPoint, hz]

private lemma JPt.toPoint_ne_zero_of_z_ne_zero {ℓ a b : Nat} [Fact ℓ.Prime]
    [(shortCurve ℓ a b).IsElliptic] {P : JPt} (hP : P.Valid ℓ a b) (hz : (P.z : ZMod ℓ) ≠ 0) :
    P.toPoint hP ≠ 0 := by
  rw [P.toPoint_of_z_ne_zero hP hz]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma shortCurve_negY {ℓ a b : Nat} (x y : ZMod ℓ) :
    (shortCurve ℓ a b).toAffine.negY x y = -y := by
  simp [shortCurve, WeierstrassCurve.ofCubic, WeierstrassCurve.Affine.negY]

private lemma jDblChecked_sound {ℓ n a b : Nat} [Fact ℓ.Prime]
    (hn : n ≠ 0) (hdvd : ℓ ∣ n) (h6 : Nat.gcd n 6 = 1) [(shortCurve ℓ a b).IsElliptic]
    {P : JPt} {prod : Nat} (hP : P.Valid ℓ a b)
    (hprod' : ((jDblChecked n a P prod).2 : ZMod ℓ) ≠ 0) :
    (prod : ZMod ℓ) ≠ 0 ∧
      ∃ hP' : (jDblChecked n a P prod).1.Valid ℓ a b,
        (jDblChecked n a P prod).1.toPoint hP' = P.toPoint hP + P.toPoint hP := by
  have h2 : (2 : ZMod ℓ) ≠ 0 := two_ne_zero_zmod hdvd h6
  unfold jDblChecked at hprod' ⊢
  dsimp only at hprod' ⊢
  split_ifs at hprod' ⊢ with hzy
  · refine ⟨hprod', JPt.valid_zero ℓ a b, ?_⟩
    rw [JPt.toPoint_of_z_eq_zero _ (by simp)]
    rcases Bool.or_eq_true_iff.mp hzy with hz0 | hy0
    · have hz : (P.z : ZMod ℓ) = 0 := by
        have := beq_iff_eq.mp hz0
        rw [← cast_mod_of_dvd hdvd P.z, this]
        simp
      rw [P.toPoint_of_z_eq_zero hP hz, add_zero]
    · by_cases hz : (P.z : ZMod ℓ) = 0
      · rw [P.toPoint_of_z_eq_zero hP hz, add_zero]
      · have hy : (P.y : ZMod ℓ) = 0 := by
          have := beq_iff_eq.mp hy0
          rw [← cast_mod_of_dvd hdvd P.y, this]
          simp
        rw [P.toPoint_of_z_ne_zero hP hz]
        symm
        apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
        rw [shortCurve_negY, hy]
        simp
  · have hprod_eq :
        (((prod * ((P.z % n * (P.y % n)) % n)) % n : Nat) : ZMod ℓ) =
          (prod : ZMod ℓ) * ((P.z : ZMod ℓ) * (P.y : ZMod ℓ)) := by
      rw [cast_mod_of_dvd hdvd]
      push_cast
      rw [cast_mod_of_dvd hdvd]
      push_cast
      rw [cast_mod_of_dvd hdvd, cast_mod_of_dvd hdvd]
    rw [hprod_eq] at hprod'
    have hprod_nz : (prod : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul hprod'
    have hzy_nz : (P.z : ZMod ℓ) * (P.y : ZMod ℓ) ≠ 0 := right_ne_zero_of_mul hprod'
    have hz_nz : (P.z : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul hzy_nz
    have hy_nz : (P.y : ZMod ℓ) ≠ 0 := right_ne_zero_of_mul hzy_nz
    refine ⟨hprod_nz, ?_⟩
    set x1 : ZMod ℓ := (P.x : ZMod ℓ)
    set y1 : ZMod ℓ := (P.y : ZMod ℓ)
    set z1 : ZMod ℓ := (P.z : ZMod ℓ)
    set aF : ZMod ℓ := (a : ZMod ℓ)
    set bF : ZMod ℓ := (b : ZMod ℓ)
    set xA : ZMod ℓ := x1 / z1 ^ 2
    set yA : ZMod ℓ := y1 / z1 ^ 3
    have hyA_ne : yA ≠ (shortCurve ℓ a b).toAffine.negY xA yA := by
      rw [shortCurve_negY]
      intro hneg
      have h2y : 2 * yA = 0 := by linear_combination hneg
      have hyA0 : yA = 0 := (mul_eq_zero.mp h2y).resolve_left h2
      have : y1 = 0 := by
        have hz3 : z1 ^ 3 ≠ 0 := pow_ne_zero 3 hz_nz
        exact (div_eq_zero_iff.mp hyA0).resolve_right hz3
      exact hy_nz this
    have hadd := WeierstrassCurve.Affine.Point.add_self_of_Y_ne
      (h₁ := (shortCurve ℓ a b).toAffine.equation_iff_nonsingular.mp (P.affine_equation hP hz_nz))
      hyA_ne
    have hX3 :
        ((subMod n
          (((3 * (((P.x % n) * (P.x % n)) % n) +
            a * ((((P.z % n) * (P.z % n)) % n) * (((P.z % n) * (P.z % n)) % n) % n)) % n *
          ((3 * (((P.x % n) * (P.x % n)) % n) +
            a * ((((P.z % n) * (P.z % n)) % n) * (((P.z % n) * (P.z % n)) % n) % n)) % n)) % n)
          ((2 * ((4 * (P.x % n) * (((P.y % n) * (P.y % n)) % n)) % n)) % n) : Nat) : ZMod ℓ) =
          (3 * x1 ^ 2 + aF * z1 ^ 4) ^ 2 - 2 * (4 * x1 * y1 ^ 2) := by
      simp only [cast_subMod_of_dvd hn hdvd, cast_mod_of_dvd hdvd, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
      ring
    have hY3 :
        ((subMod n
          ((((3 * (((P.x % n) * (P.x % n)) % n) +
            a * ((((P.z % n) * (P.z % n)) % n) * (((P.z % n) * (P.z % n)) % n) % n)) % n) *
            subMod n ((4 * (P.x % n) * (((P.y % n) * (P.y % n)) % n)) % n)
              (subMod n
                (((3 * (((P.x % n) * (P.x % n)) % n) +
                  a * ((((P.z % n) * (P.z % n)) % n) * (((P.z % n) * (P.z % n)) % n) % n)) % n *
                ((3 * (((P.x % n) * (P.x % n)) % n) +
                  a * ((((P.z % n) * (P.z % n)) % n) *
                    (((P.z % n) * (P.z % n)) % n) % n)) % n)) % n)
                ((2 * ((4 * (P.x % n) * (((P.y % n) * (P.y % n)) % n)) % n)) % n))) % n)
          ((8 * ((((P.y % n) * (P.y % n)) % n * (((P.y % n) * (P.y % n)) % n)) % n)) % n)
          : Nat) : ZMod ℓ) =
          (3 * x1 ^ 2 + aF * z1 ^ 4) *
            (4 * x1 * y1 ^ 2 - ((3 * x1 ^ 2 + aF * z1 ^ 4) ^ 2 - 2 * (4 * x1 * y1 ^ 2))) -
            8 * y1 ^ 4 := by
      simp only [cast_subMod_of_dvd hn hdvd, cast_mod_of_dvd hdvd, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
      ring
    have hZ3 :
        (((2 * (P.y % n) * (P.z % n)) % n : Nat) : ZMod ℓ) = 2 * y1 * z1 := by
      simp only [cast_mod_of_dvd hdvd, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hZ3_nz : (2 * y1 * z1 : ZMod ℓ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2 hy_nz) hz_nz
    have hslope :
        (shortCurve ℓ a b).toAffine.slope xA xA yA yA =
          (3 * x1 ^ 2 + aF * z1 ^ 4) / (2 * y1 * z1) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyA_ne, shortCurve_negY]
      simp only [shortCurve, WeierstrassCurve.ofCubic]
      change (3 * (x1 / z1 ^ 2) ^ 2 + 2 * 0 * (x1 / z1 ^ 2) + aF - 0 * (y1 / z1 ^ 3)) /
        (y1 / z1 ^ 3 - -(y1 / z1 ^ 3)) = (3 * x1 ^ 2 + aF * z1 ^ 4) / (2 * y1 * z1)
      have hden : y1 / z1 ^ 3 - -(y1 / z1 ^ 3) ≠ 0 := by
        have h : y1 / z1 ^ 3 - -(y1 / z1 ^ 3) = 2 * y1 / z1 ^ 3 := by ring
        rw [h]
        exact div_ne_zero (mul_ne_zero h2 hy_nz) (pow_ne_zero 3 hz_nz)
      rw [div_eq_div_iff hden hZ3_nz]
      field_simp [hz_nz]
      ring
    have haffX :
        ((3 * x1 ^ 2 + aF * z1 ^ 4) ^ 2 - 2 * (4 * x1 * y1 ^ 2)) / (2 * y1 * z1) ^ 2 =
          (shortCurve ℓ a b).toAffine.addX xA xA
            ((shortCurve ℓ a b).toAffine.slope xA xA yA yA) := by
      rw [hslope, WeierstrassCurve.Affine.addX]
      simp only [shortCurve, WeierstrassCurve.ofCubic]
      change ((3 * x1 ^ 2 + aF * z1 ^ 4) ^ 2 - 2 * (4 * x1 * y1 ^ 2)) / (2 * y1 * z1) ^ 2 =
        ((3 * x1 ^ 2 + aF * z1 ^ 4) / (2 * y1 * z1)) ^ 2 +
          0 * ((3 * x1 ^ 2 + aF * z1 ^ 4) / (2 * y1 * z1)) - 0 - x1 / z1 ^ 2 - x1 / z1 ^ 2
      field_simp [hz_nz, hZ3_nz]
      ring
    have haffY :
        ((3 * x1 ^ 2 + aF * z1 ^ 4) *
          (4 * x1 * y1 ^ 2 - ((3 * x1 ^ 2 + aF * z1 ^ 4) ^ 2 - 2 * (4 * x1 * y1 ^ 2))) -
          8 * y1 ^ 4) / (2 * y1 * z1) ^ 3 =
          (shortCurve ℓ a b).toAffine.addY xA xA yA
            ((shortCurve ℓ a b).toAffine.slope xA xA yA yA) := by
      rw [WeierstrassCurve.Affine.addY, shortCurve_negY, WeierstrassCurve.Affine.negAddY,
        ← haffX, hslope]
      change ((3 * x1 ^ 2 + aF * z1 ^ 4) *
          (4 * x1 * y1 ^ 2 - ((3 * x1 ^ 2 + aF * z1 ^ 4) ^ 2 - 2 * (4 * x1 * y1 ^ 2))) -
          8 * y1 ^ 4) / (2 * y1 * z1) ^ 3 =
        -((3 * x1 ^ 2 + aF * z1 ^ 4) / (2 * y1 * z1) *
          (((3 * x1 ^ 2 + aF * z1 ^ 4) ^ 2 - 2 * (4 * x1 * y1 ^ 2)) / (2 * y1 * z1) ^ 2 -
            x1 / z1 ^ 2) + y1 / z1 ^ 3)
      field_simp [hz_nz, hZ3_nz]
      ring
    have heq_add :=
      ((shortCurve ℓ a b).toAffine.nonsingular_add
        ((shortCurve ℓ a b).toAffine.equation_iff_nonsingular.mp (P.affine_equation hP hz_nz))
        ((shortCurve ℓ a b).toAffine.equation_iff_nonsingular.mp (P.affine_equation hP hz_nz))
        (fun hxy ↦ hyA_ne hxy.2)).1
    rw [shortCurve_equation_iff, ← haffX, ← haffY] at heq_add
    refine ⟨?_, ?_⟩
    · right
      dsimp only
      rw [hX3, hY3, hZ3]
      field_simp [hZ3_nz] at heq_add
      linear_combination heq_add
    · rw [P.toPoint_of_z_ne_zero hP hz_nz, hadd,
        JPt.toPoint_of_z_ne_zero _ (by dsimp only; rw [hZ3]; exact hZ3_nz)]
      congr 1
      · dsimp only; rw [hX3, hZ3, haffX]
      · dsimp only; rw [hY3, hZ3, haffY]

private lemma jAdd_distinct_sound {ℓ a b : Nat} [Fact ℓ.Prime] [(shortCurve ℓ a b).IsElliptic]
    {P Q R : JPt} (hP : P.Valid ℓ a b) (hQ : Q.Valid ℓ a b)
    (hpz_nz : (P.z : ZMod ℓ) ≠ 0) (hqz_nz : (Q.z : ZMod ℓ) ≠ 0)
    (hh_nz : (Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2 ≠ 0)
    (hX3 :
      (R.x : ZMod ℓ) =
        ((Q.y : ZMod ℓ) * (P.z : ZMod ℓ) ^ 3 - (P.y : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 3) ^ 2 -
        ((Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2) ^ 3 -
        2 * ((P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2 *
          ((Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2) ^ 2))
    (hY3 :
      (R.y : ZMod ℓ) =
        ((Q.y : ZMod ℓ) * (P.z : ZMod ℓ) ^ 3 - (P.y : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 3) *
          ((P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2 *
            ((Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2) ^ 2 -
            (R.x : ZMod ℓ)) -
        (P.y : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 3 *
          ((Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2) ^ 3)
    (hZ3 :
      (R.z : ZMod ℓ) =
        ((Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2) *
          (P.z : ZMod ℓ) * (Q.z : ZMod ℓ)) :
    ∃ hR : R.Valid ℓ a b, R.toPoint hR = P.toPoint hP + Q.toPoint hQ := by
  set x1 : ZMod ℓ := (P.x : ZMod ℓ)
  set y1 : ZMod ℓ := (P.y : ZMod ℓ)
  set z1 : ZMod ℓ := (P.z : ZMod ℓ)
  set x2 : ZMod ℓ := (Q.x : ZMod ℓ)
  set y2 : ZMod ℓ := (Q.y : ZMod ℓ)
  set z2 : ZMod ℓ := (Q.z : ZMod ℓ)
  set u1F : ZMod ℓ := x1 * z2 ^ 2
  set u2F : ZMod ℓ := x2 * z1 ^ 2
  set s1F : ZMod ℓ := y1 * z2 ^ 3
  set s2F : ZMod ℓ := y2 * z1 ^ 3
  set hF : ZMod ℓ := u2F - u1F
  set rF : ZMod ℓ := s2F - s1F
  set xA : ZMod ℓ := x1 / z1 ^ 2
  set yA : ZMod ℓ := y1 / z1 ^ 3
  set xB : ZMod ℓ := x2 / z2 ^ 2
  set yB : ZMod ℓ := y2 / z2 ^ 3
  have hx_ne : xA ≠ xB := by
    intro hxeq
    apply hh_nz
    dsimp only [xA, xB] at hxeq
    have h1 : x1 * z2 ^ 2 = x2 * z1 ^ 2 := by
      field_simp [hpz_nz, hqz_nz] at hxeq
      linear_combination hxeq
    linear_combination -h1
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (h₁ := (shortCurve ℓ a b).toAffine.equation_iff_nonsingular.mp (P.affine_equation hP hpz_nz))
    (h₂ := (shortCurve ℓ a b).toAffine.equation_iff_nonsingular.mp (Q.affine_equation hQ hqz_nz))
    hx_ne
  have hZ3_nz : hF * z1 * z2 ≠ 0 := mul_ne_zero (mul_ne_zero hh_nz hpz_nz) hqz_nz
  have hslope : (shortCurve ℓ a b).toAffine.slope xA xB yA yB = rF / (hF * z1 * z2) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
    change (y1 / z1 ^ 3 - y2 / z2 ^ 3) / (x1 / z1 ^ 2 - x2 / z2 ^ 2) =
      (y2 * z1 ^ 3 - y1 * z2 ^ 3) / ((x2 * z1 ^ 2 - x1 * z2 ^ 2) * z1 * z2)
    have hxsub : x1 / z1 ^ 2 - x2 / z2 ^ 2 ≠ 0 := sub_ne_zero.mpr hx_ne
    rw [div_eq_div_iff hxsub hZ3_nz]
    field_simp [hpz_nz, hqz_nz]
    ring
  have haffX :
      (R.x : ZMod ℓ) / (R.z : ZMod ℓ) ^ 2 =
        (shortCurve ℓ a b).toAffine.addX xA xB
          ((shortCurve ℓ a b).toAffine.slope xA xB yA yB) := by
    rw [hX3, hZ3, hslope, WeierstrassCurve.Affine.addX]
    simp only [shortCurve, WeierstrassCurve.ofCubic]
    change (rF ^ 2 - hF ^ 3 - 2 * (u1F * hF ^ 2)) / (hF * z1 * z2) ^ 2 =
      (rF / (hF * z1 * z2)) ^ 2 + 0 * (rF / (hF * z1 * z2)) - 0 - x1 / z1 ^ 2 - x2 / z2 ^ 2
    field_simp [hpz_nz, hqz_nz, hh_nz, hZ3_nz]
    dsimp only [hF, u1F, u2F]
    ring
  have haffY :
      (R.y : ZMod ℓ) / (R.z : ZMod ℓ) ^ 3 =
        (shortCurve ℓ a b).toAffine.addY xA xB yA
          ((shortCurve ℓ a b).toAffine.slope xA xB yA yB) := by
    rw [WeierstrassCurve.Affine.addY, shortCurve_negY, WeierstrassCurve.Affine.negAddY,
      ← haffX, hY3, hX3, hZ3, hslope]
    change (rF * (u1F * hF ^ 2 - (rF ^ 2 - hF ^ 3 - 2 * (u1F * hF ^ 2))) - s1F * hF ^ 3) /
        (hF * z1 * z2) ^ 3 =
      -(rF / (hF * z1 * z2) *
        ((rF ^ 2 - hF ^ 3 - 2 * (u1F * hF ^ 2)) / (hF * z1 * z2) ^ 2 - x1 / z1 ^ 2) +
        y1 / z1 ^ 3)
    field_simp [hpz_nz, hqz_nz, hh_nz, hZ3_nz]
    dsimp only [hF, rF, u1F, u2F, s1F, s2F]
    ring
  have heq_add :=
    ((shortCurve ℓ a b).toAffine.nonsingular_add
      ((shortCurve ℓ a b).toAffine.equation_iff_nonsingular.mp (P.affine_equation hP hpz_nz))
      ((shortCurve ℓ a b).toAffine.equation_iff_nonsingular.mp (Q.affine_equation hQ hqz_nz))
      (fun hxy ↦ hx_ne hxy.1)).1
  rw [shortCurve_equation_iff, ← haffX, ← haffY] at heq_add
  have hRz_nz : (R.z : ZMod ℓ) ≠ 0 := by rw [hZ3]; exact hZ3_nz
  have hR : R.Valid ℓ a b := by
    right
    field_simp [hRz_nz] at heq_add
    linear_combination heq_add
  refine ⟨hR, ?_⟩
  rw [P.toPoint_of_z_ne_zero hP hpz_nz, Q.toPoint_of_z_ne_zero hQ hqz_nz, hadd,
    R.toPoint_of_z_ne_zero hR hRz_nz]
  congr 1

private lemma jAddChecked_sound {ℓ n a b : Nat} [Fact ℓ.Prime]
    (hn : n ≠ 0) (hdvd : ℓ ∣ n) (h6 : Nat.gcd n 6 = 1) [(shortCurve ℓ a b).IsElliptic]
    {P Q : JPt} {prod : Nat} (hP : P.Valid ℓ a b) (hQ : Q.Valid ℓ a b)
    (hprod' : ((jAddChecked n a P Q prod).2 : ZMod ℓ) ≠ 0) :
    (prod : ZMod ℓ) ≠ 0 ∧
      ∃ hR : (jAddChecked n a P Q prod).1.Valid ℓ a b,
        (jAddChecked n a P Q prod).1.toPoint hR = P.toPoint hP + Q.toPoint hQ := by
  unfold jAddChecked at hprod' ⊢
  dsimp only at hprod' ⊢
  split_ifs at hprod' ⊢ with hpz hqz hu hs hsum
  · have hz : (P.z : ZMod ℓ) = 0 := by
      have := beq_iff_eq.mp hpz
      rw [← cast_mod_of_dvd hdvd P.z, this]
      simp
    refine ⟨hprod', hQ, ?_⟩
    rw [P.toPoint_of_z_eq_zero hP hz, zero_add]
  · have hz : (Q.z : ZMod ℓ) = 0 := by
      have := beq_iff_eq.mp hqz
      rw [← cast_mod_of_dvd hdvd Q.z, this]
      simp
    refine ⟨hprod', hP, ?_⟩
    rw [Q.toPoint_of_z_eq_zero hQ hz, add_zero]
  · have hstep := jDblChecked_sound hn hdvd h6 hP hprod'
    obtain ⟨hprod_mid, hR, hR_eq⟩ := hstep
    have hprod_eq :
        (((prod * ((P.z % n * (Q.z % n)) % n)) % n : Nat) : ZMod ℓ) =
          (prod : ZMod ℓ) * ((P.z : ZMod ℓ) * (Q.z : ZMod ℓ)) := by
      rw [cast_mod_of_dvd hdvd]
      push_cast
      rw [cast_mod_of_dvd hdvd]
      push_cast
      rw [cast_mod_of_dvd hdvd, cast_mod_of_dvd hdvd]
    rw [hprod_eq] at hprod_mid
    have hprod_nz : (prod : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul hprod_mid
    have hpqz_nz : (P.z : ZMod ℓ) * (Q.z : ZMod ℓ) ≠ 0 := right_ne_zero_of_mul hprod_mid
    have hpz_nz : (P.z : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul hpqz_nz
    have hqz_nz : (Q.z : ZMod ℓ) ≠ 0 := right_ne_zero_of_mul hpqz_nz
    have hu_eq : (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2 = (Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 := by
      have h := congrArg (Nat.cast (R := ZMod ℓ)) (beq_iff_eq.mp hu)
      simp only [cast_mod_of_dvd hdvd, Nat.cast_mul] at h
      linear_combination h
    have hs_eq : (P.y : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 3 = (Q.y : ZMod ℓ) * (P.z : ZMod ℓ) ^ 3 := by
      have h := congrArg (Nat.cast (R := ZMod ℓ)) (beq_iff_eq.mp hs)
      simp only [cast_mod_of_dvd hdvd, Nat.cast_mul] at h
      linear_combination h
    have hPQ : P.toPoint hP = Q.toPoint hQ := by
      rw [P.toPoint_of_z_ne_zero hP hpz_nz, Q.toPoint_of_z_ne_zero hQ hqz_nz]
      congr 1
      · field_simp [hpz_nz, hqz_nz]
        linear_combination hu_eq
      · field_simp [hpz_nz, hqz_nz]
        linear_combination hs_eq
    exact ⟨hprod_nz, hR, by rw [hR_eq, hPQ]⟩
  · have hprod_eq :
        (((prod * ((P.z % n * (Q.z % n)) % n)) % n : Nat) : ZMod ℓ) =
          (prod : ZMod ℓ) * ((P.z : ZMod ℓ) * (Q.z : ZMod ℓ)) := by
      rw [cast_mod_of_dvd hdvd]
      push_cast
      rw [cast_mod_of_dvd hdvd]
      push_cast
      rw [cast_mod_of_dvd hdvd, cast_mod_of_dvd hdvd]
    rw [hprod_eq] at hprod'
    have hprod_nz : (prod : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul hprod'
    have hpqz_nz : (P.z : ZMod ℓ) * (Q.z : ZMod ℓ) ≠ 0 := right_ne_zero_of_mul hprod'
    have hpz_nz : (P.z : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul hpqz_nz
    have hqz_nz : (Q.z : ZMod ℓ) ≠ 0 := right_ne_zero_of_mul hpqz_nz
    have hu_eq : (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2 = (Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 := by
      have h := congrArg (Nat.cast (R := ZMod ℓ)) (beq_iff_eq.mp hu)
      simp only [cast_mod_of_dvd hdvd, Nat.cast_mul] at h
      linear_combination h
    have hsum_eq :
        (P.y : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 3 + (Q.y : ZMod ℓ) * (P.z : ZMod ℓ) ^ 3 = 0 := by
      have h := congrArg (Nat.cast (R := ZMod ℓ)) (beq_iff_eq.mp hsum)
      simp only [cast_mod_of_dvd hdvd, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at h
      linear_combination h
    refine ⟨hprod_nz, JPt.valid_zero ℓ a b, ?_⟩
    rw [JPt.toPoint_of_z_eq_zero _ (by simp), P.toPoint_of_z_ne_zero hP hpz_nz,
      Q.toPoint_of_z_ne_zero hQ hqz_nz]
    symm
    apply WeierstrassCurve.Affine.Point.add_of_Y_eq
    · field_simp [hpz_nz, hqz_nz]
      linear_combination hu_eq
    · rw [shortCurve_negY]
      field_simp [hpz_nz, hqz_nz]
      linear_combination hsum_eq
  · exfalso
    simp at hprod'
  · set pzN := P.z % n
    set qzN := Q.z % n
    set z1sqN := (pzN * pzN) % n
    set z2sqN := (qzN * qzN) % n
    set u1N := (P.x * z2sqN) % n
    set u2N := (Q.x * z1sqN) % n
    set s1N := (P.y * ((qzN * z2sqN) % n)) % n
    set s2N := (Q.y * ((pzN * z1sqN) % n)) % n
    set pzqzN := (pzN * qzN) % n
    set hN := subMod n u2N u1N
    set rN := subMod n s2N s1N
    set h2N := (hN * hN) % n
    set h3N := (h2N * hN) % n
    set u1h2N := (u1N * h2N) % n
    set x3N := subMod n (subMod n ((rN * rN) % n) h3N) ((2 * u1h2N) % n)
    set y3N := subMod n ((rN * subMod n u1h2N x3N) % n) ((s1N * h3N) % n)
    set z3N := (hN * pzqzN) % n
    have hpz_c : (pzN : ZMod ℓ) = (P.z : ZMod ℓ) := cast_mod_of_dvd hdvd _
    have hqz_c : (qzN : ZMod ℓ) = (Q.z : ZMod ℓ) := cast_mod_of_dvd hdvd _
    have hu1_c : (u1N : ZMod ℓ) = (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2 := by
      simp only [u1N, z2sqN, cast_mod_of_dvd hdvd, Nat.cast_mul, hqz_c]; ring
    have hu2_c : (u2N : ZMod ℓ) = (Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 := by
      simp only [u2N, z1sqN, cast_mod_of_dvd hdvd, Nat.cast_mul, hpz_c]; ring
    have hs1_c : (s1N : ZMod ℓ) = (P.y : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 3 := by
      simp only [s1N, z2sqN, cast_mod_of_dvd hdvd, Nat.cast_mul, hqz_c]; ring
    have hs2_c : (s2N : ZMod ℓ) = (Q.y : ZMod ℓ) * (P.z : ZMod ℓ) ^ 3 := by
      simp only [s2N, z1sqN, cast_mod_of_dvd hdvd, Nat.cast_mul, hpz_c]; ring
    have hpzqz_c : (pzqzN : ZMod ℓ) = (P.z : ZMod ℓ) * (Q.z : ZMod ℓ) := by
      simp only [pzqzN, cast_mod_of_dvd hdvd, Nat.cast_mul, hpz_c, hqz_c]
    have hh_c : (hN : ZMod ℓ) =
        (Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2 := by
      simp only [hN, cast_subMod_of_dvd hn hdvd, hu1_c, hu2_c]
    have hr_c : (rN : ZMod ℓ) =
        (Q.y : ZMod ℓ) * (P.z : ZMod ℓ) ^ 3 - (P.y : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 3 := by
      simp only [rN, cast_subMod_of_dvd hn hdvd, hs1_c, hs2_c]
    have hprod_eq :
        (((prod * ((pzqzN * hN) % n)) % n : Nat) : ZMod ℓ) =
          (prod : ZMod ℓ) * ((P.z : ZMod ℓ) * (Q.z : ZMod ℓ) * (hN : ZMod ℓ)) := by
      simp only [cast_mod_of_dvd hdvd, Nat.cast_mul, hpzqz_c]
    change (((prod * ((pzqzN * hN) % n)) % n : Nat) : ZMod ℓ) ≠ 0 at hprod'
    rw [hprod_eq] at hprod'
    have hprod_nz : (prod : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul hprod'
    have hrest_nz : (P.z : ZMod ℓ) * (Q.z : ZMod ℓ) * (hN : ZMod ℓ) ≠ 0 :=
      right_ne_zero_of_mul hprod'
    have hpqz_nz : (P.z : ZMod ℓ) * (Q.z : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul hrest_nz
    have hpz_nz : (P.z : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul hpqz_nz
    have hqz_nz : (Q.z : ZMod ℓ) ≠ 0 := right_ne_zero_of_mul hpqz_nz
    have hh_nz : (Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2 ≠ 0 := by
      rw [← hh_c]; exact right_ne_zero_of_mul hrest_nz
    refine ⟨hprod_nz, ?_⟩
    have hh2_c : (h2N : ZMod ℓ) = (hN : ZMod ℓ) ^ 2 := by
      simp only [h2N, cast_mod_of_dvd hdvd, Nat.cast_mul, sq]
    have hh3_c : (h3N : ZMod ℓ) = (hN : ZMod ℓ) ^ 3 := by
      simp only [h3N, cast_mod_of_dvd hdvd, Nat.cast_mul, hh2_c]; ring
    have hu1h2_c : (u1h2N : ZMod ℓ) = (u1N : ZMod ℓ) * (hN : ZMod ℓ) ^ 2 := by
      simp only [u1h2N, cast_mod_of_dvd hdvd, Nat.cast_mul, hh2_c]
    have hx3_c : (x3N : ZMod ℓ) =
        ((Q.y : ZMod ℓ) * (P.z : ZMod ℓ) ^ 3 - (P.y : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 3) ^ 2 -
        ((Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2) ^ 3 -
        2 * ((P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2 *
          ((Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2) ^ 2) := by
      simp only [x3N, cast_subMod_of_dvd hn hdvd, cast_mod_of_dvd hdvd, Nat.cast_mul,
        Nat.cast_ofNat, hh3_c, hu1h2_c, hu1_c, hh_c, hr_c]
      ring
    have hy3_c : (y3N : ZMod ℓ) =
        ((Q.y : ZMod ℓ) * (P.z : ZMod ℓ) ^ 3 - (P.y : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 3) *
          ((P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2 *
            ((Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2) ^ 2 -
            (x3N : ZMod ℓ)) -
        (P.y : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 3 *
          ((Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2) ^ 3 := by
      simp only [y3N, cast_subMod_of_dvd hn hdvd, cast_mod_of_dvd hdvd, Nat.cast_mul,
        hh3_c, hu1h2_c, hu1_c, hs1_c, hh_c, hr_c]
    have hz3_c : (z3N : ZMod ℓ) =
        ((Q.x : ZMod ℓ) * (P.z : ZMod ℓ) ^ 2 - (P.x : ZMod ℓ) * (Q.z : ZMod ℓ) ^ 2) *
          (P.z : ZMod ℓ) * (Q.z : ZMod ℓ) := by
      simp only [z3N, cast_mod_of_dvd hdvd, Nat.cast_mul, hh_c, hpzqz_c]
      ring
    exact jAdd_distinct_sound (R := ⟨x3N, y3N, z3N⟩) hP hQ hpz_nz hqz_nz hh_nz hx3_c hy3_c hz3_c

private lemma jDblChecked_prod_mono {ℓ n a : Nat} [Fact ℓ.Prime]
    (hdvd : ℓ ∣ n) (P : JPt) (prod : Nat)
    (h : ((jDblChecked n a P prod).2 : ZMod ℓ) ≠ 0) : (prod : ZMod ℓ) ≠ 0 := by
  unfold jDblChecked at h
  dsimp only at h
  split_ifs at h
  · exact h
  · rw [cast_mod_of_dvd hdvd] at h
    push_cast at h
    exact left_ne_zero_of_mul h

private lemma jAddChecked_prod_mono {ℓ n a : Nat} [Fact ℓ.Prime]
    (hdvd : ℓ ∣ n) (P Q : JPt) (prod : Nat)
    (h : ((jAddChecked n a P Q prod).2 : ZMod ℓ) ≠ 0) : (prod : ZMod ℓ) ≠ 0 := by
  unfold jAddChecked at h
  dsimp only at h
  split_ifs at h
  · exact h
  · exact h
  · have h' := jDblChecked_prod_mono hdvd P _ h
    rw [cast_mod_of_dvd hdvd] at h'
    push_cast at h'
    exact left_ne_zero_of_mul h'
  · rw [cast_mod_of_dvd hdvd] at h
    push_cast at h
    exact left_ne_zero_of_mul h
  · simp at h
  · rw [cast_mod_of_dvd hdvd] at h
    push_cast at h
    exact left_ne_zero_of_mul h

private lemma jMulAux_prod_mono {ℓ n a : Nat} [Fact ℓ.Prime] (hdvd : ℓ ∣ n) :
    ∀ (fuel k : Nat) (acc base : JPt) (prod : Nat),
      ((jMulAux n a fuel k acc base prod).2 : ZMod ℓ) ≠ 0 → (prod : ZMod ℓ) ≠ 0
  | 0, _, _, _, _, h => h
  | fuel + 1, k, acc, base, prod, h => by
    unfold jMulAux at h
    by_cases hk0 : (k == 0) = true
    · simp only [hk0, ↓reduceIte] at h
      exact h
    · simp only [hk0] at h
      have h2 := jMulAux_prod_mono hdvd fuel (k / 2) _ _ _ h
      have h1 := jDblChecked_prod_mono hdvd base _ h2
      by_cases hodd : (k % 2 == 1) = true
      · simp only [hodd, ↓reduceIte] at h1
        exact jAddChecked_prod_mono hdvd acc base prod h1
      · simp only [hodd] at h1
        exact h1

private lemma jMulAux_sound {ℓ n a b : Nat} [Fact ℓ.Prime]
    (hn : n ≠ 0) (hdvd : ℓ ∣ n) (h6 : Nat.gcd n 6 = 1) [(shortCurve ℓ a b).IsElliptic] :
    ∀ (fuel k : Nat), k < 2 ^ fuel → ∀ (acc base : JPt) (prod : Nat)
      (hacc : acc.Valid ℓ a b) (hbase : base.Valid ℓ a b),
      ((jMulAux n a fuel k acc base prod).2 : ZMod ℓ) ≠ 0 →
      (prod : ZMod ℓ) ≠ 0 ∧
        ∃ hR : (jMulAux n a fuel k acc base prod).1.Valid ℓ a b,
          (jMulAux n a fuel k acc base prod).1.toPoint hR =
            acc.toPoint hacc + k • base.toPoint hbase
  | 0, k, hk, acc, base, prod, hacc, _, hprod' => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [jMulAux] at hprod' ⊢
    exact ⟨hprod', hacc, by simp⟩
  | fuel + 1, k, hk, acc, base, prod, hacc, hbase, hprod' => by
    by_cases hk0 : (k == 0) = true
    · have hk_zero : k = 0 := beq_iff_eq.mp hk0
      subst hk_zero
      simp only [jMulAux, beq_self_eq_true, ↓reduceIte] at hprod' ⊢
      exact ⟨hprod', hacc, by simp⟩
    · have heq_aux :
          jMulAux n a (fuel + 1) k acc base prod =
            let step1 := if k % 2 == 1 then jAddChecked n a acc base prod else (acc, prod)
            let step2 := jDblChecked n a base step1.2
            jMulAux n a fuel (k / 2) step1.1 step2.1 step2.2 := by
        conv_lhs => unfold jMulAux
        simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      rw [heq_aux] at hprod' ⊢
      dsimp only at hprod' ⊢
      have hk_lt : k / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      set step1 := if k % 2 == 1 then jAddChecked n a acc base prod else (acc, prod)
      set step2 := jDblChecked n a base step1.2
      have hstep2_nz : (step2.2 : ZMod ℓ) ≠ 0 :=
        jMulAux_prod_mono hdvd fuel (k / 2) step1.1 step2.1 step2.2 hprod'
      have hdbl := jDblChecked_sound hn hdvd h6 hbase hstep2_nz
      obtain ⟨hstep1_nz, hbase2, hbase2_eq⟩ := hdbl
      have hstep1_valid :
          (prod : ZMod ℓ) ≠ 0 ∧
            ∃ h1 : step1.1.Valid ℓ a b,
              step1.1.toPoint h1 =
                if k % 2 == 1 then acc.toPoint hacc + base.toPoint hbase
                else acc.toPoint hacc := by
        dsimp only [step1] at hstep1_nz ⊢
        by_cases hodd : (k % 2 == 1) = true
        · simp only [hodd, ↓reduceIte] at hstep1_nz ⊢
          exact jAddChecked_sound hn hdvd h6 hacc hbase hstep1_nz
        · simp only [hodd] at hstep1_nz ⊢
          exact ⟨hstep1_nz, hacc, rfl⟩
      obtain ⟨hprod_nz, hacc1, hacc1_eq⟩ := hstep1_valid
      obtain ⟨_, hR, hR_eq⟩ :=
        jMulAux_sound hn hdvd h6 fuel (k / 2) hk_lt step1.1 step2.1 step2.2 hacc1 hbase2 hprod'
      refine ⟨hprod_nz, hR, ?_⟩
      rw [hR_eq, hacc1_eq, hbase2_eq]
      have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      by_cases hodd : k % 2 = 1
      · have hb : (k % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hb, ↓reduceIte]
        have hk_eq : k = (k / 2) + (k / 2) + 1 := by omega
        conv_rhs => rw [hk_eq]
        simp only [add_nsmul, one_nsmul, smul_add]
        abel
      · have hmod0 : k % 2 = 0 := by omega
        have hb : (k % 2 == 1) = false := by simp [hmod0]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have hk_eq : k = (k / 2) + (k / 2) := by omega
        conv_rhs => rw [hk_eq]
        simp only [add_nsmul, smul_add]

/-- Soundness of checked Jacobian scalar multiplication modulo `n` for every prime factor
`ℓ ∣ n`. -/
private theorem jMulChecked_sound {ℓ n a b fuel k : Nat} [Fact ℓ.Prime]
    (hn : n ≠ 0) (hdvd : ℓ ∣ n) (h6 : Nat.gcd n 6 = 1) [(shortCurve ℓ a b).IsElliptic]
    (hk : k < 2 ^ fuel) {P : JPt} {prod : Nat}
    (hP : P.Valid ℓ a b)
    (hprod' : ((jMulChecked n a fuel k P prod).2 : ZMod ℓ) ≠ 0) :
    (prod : ZMod ℓ) ≠ 0 ∧
      ∃ hR : (jMulChecked n a fuel k P prod).1.Valid ℓ a b,
        (jMulChecked n a fuel k P prod).1.toPoint hR = k • P.toPoint hP := by
  unfold jMulChecked at hprod' ⊢
  have h :=
    jMulAux_sound hn hdvd h6 fuel k hk ⟨0, 1, 0⟩ P prod (JPt.valid_zero ℓ a b) hP hprod'
  obtain ⟨hpr, hR, hReq⟩ := h
  refine ⟨hpr, hR, ?_⟩
  rw [hReq, JPt.toPoint_of_z_eq_zero _ (by simp), zero_add]

/-- Verify `k • P = 0` in Mathlib's `WeierstrassCurve.Affine.Point` over `ZMod p` via checked
Jacobian scalar multiplication. -/
theorem nsmul_eq_zero_of_jMul {p a b fuel k x y : Nat} [Fact p.Prime]
    (h6 : Nat.gcd p 6 = 1) [(shortCurve p a b).IsElliptic]
    (hk : k < 2 ^ fuel)
    (hxy : (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p))
    (hz : (jMulChecked p a fuel k ⟨x, y, 1⟩ 1).1.z % p = 0)
    (hprod : (jMulChecked p a fuel k ⟨x, y, 1⟩ 1).2 % p ≠ 0) :
    k • (WeierstrassCurve.Affine.Point.some (x : ZMod p) (y : ZMod p)
      ((shortCurve p a b).toAffine.equation_iff_nonsingular.mp hxy)) = 0 := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hP : JPt.Valid p a b ⟨x, y, 1⟩ := by
    right
    rw [shortCurve_equation_iff] at hxy
    simpa using hxy
  have hprod_nz : ((jMulChecked p a fuel k ⟨x, y, 1⟩ 1).2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ (jMulChecked p a fuel k ⟨x, y, 1⟩ 1).2 :=
      (ZMod.natCast_eq_zero_iff _ p).mp h0
    exact hprod (Nat.mod_eq_zero_of_dvd hdvd)
  obtain ⟨_, hR, hReq⟩ := jMulChecked_sound hp_ne (dvd_refl p) h6 hk hP hprod_nz
  have hRz : ((jMulChecked p a fuel k ⟨x, y, 1⟩ 1).1.z : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hz)
  have hzero : (jMulChecked p a fuel k ⟨x, y, 1⟩ 1).1.toPoint hR = 0 :=
    JPt.toPoint_of_z_eq_zero hR hRz
  have hPpt :
      (JPt.mk x y 1).toPoint hP =
        WeierstrassCurve.Affine.Point.some (x : ZMod p) (y : ZMod p)
          ((shortCurve p a b).toAffine.equation_iff_nonsingular.mp hxy) := by
    have h1 : ((1 : Nat) : ZMod p) ≠ 0 := by simp
    rw [JPt.toPoint_of_z_ne_zero hP h1]
    simp
  rw [← hPpt, ← hReq, hzero]

/-- Goldwasser–Kilian ECPP step soundness: if `ecppStepCheck s = true` and `s.q.Prime`, then
`s.n.Prime`. Proved unconditionally using `WeierstrassCurve.hasse_bound` from `CslibFrontier`. -/
theorem prime_of_ecppStep (s : EcppStep) (hcheck : ecppStepCheck s = true) (hq : s.q.Prime) :
    s.n.Prime := by
  unfold ecppStepCheck at hcheck
  dsimp only at hcheck
  split_ifs at hcheck with hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, h6⟩, hdisc⟩, heq_mod⟩, hqpos⟩, hmpos⟩, hqm⟩, hm530⟩, hL⟩, hS⟩, hq_gt⟩ :=
    hcond
  obtain ⟨hRz, hprod3_cop⟩ := hcheck
  have hn_ne : s.n ≠ 0 := by omega
  by_contra hnotp
  set ℓ := s.n.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd : ℓ ∣ s.n := Nat.minFac_dvd s.n
  have hℓ_sq : ℓ * ℓ ≤ s.n := by
    have h := Nat.minFac_sq_le_self (by omega) hnotp
    simpa [sq] using h
  have hℓ_le_L : ℓ ≤ s.L := by nlinarith
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  have hEll : (shortCurve ℓ (s.a % s.n) (s.b % s.n)).IsElliptic := by
    refine shortCurve_isElliptic_of_coprime hℓ_dvd h6 ?_
    simpa [Nat.mod_mod] using hdisc
  have hP_valid : JPt.Valid ℓ (s.a % s.n) (s.b % s.n) ⟨s.x % s.n, s.y % s.n, 1⟩ := by
    right
    have hcast := congrArg (Nat.cast (R := ZMod ℓ)) heq_mod
    simp only [cast_mod_of_dvd hℓ_dvd, Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_pow,
      mul_one] at hcast ⊢
    linear_combination hcast
  have hk1_lt : s.m / s.q < 2 ^ 530 := lt_of_le_of_lt (Nat.div_le_self _ _) hm530
  have hq_lt : s.q < 2 ^ 530 :=
    lt_of_le_of_lt (Nat.le_of_dvd hmpos (Nat.dvd_of_mod_eq_zero hqm)) hm530
  set res1 := jMulChecked s.n (s.a % s.n) 530 (s.m / s.q) ⟨s.x % s.n, s.y % s.n, 1⟩ 1
  set prod2 := (res1.2 * (res1.1.z % s.n)) % s.n
  set res2 := jMulChecked s.n (s.a % s.n) 530 s.q res1.1 prod2
  have hprod3_nz : (res2.2 : ZMod ℓ) ≠ 0 := zmod_ne_zero_of_coprime hℓ_dvd hprod3_cop
  have hprod2_nz : (prod2 : ZMod ℓ) ≠ 0 :=
    jMulAux_prod_mono hℓ_dvd 530 s.q ⟨0, 1, 0⟩ res1.1 prod2 hprod3_nz
  have hprod2_cast : (prod2 : ZMod ℓ) = (res1.2 : ZMod ℓ) * (res1.1.z : ZMod ℓ) := by
    dsimp only [prod2]
    rw [cast_mod_of_dvd hℓ_dvd]
    push_cast
    rw [cast_mod_of_dvd hℓ_dvd]
  rw [hprod2_cast] at hprod2_nz
  have hprod1_nz : (res1.2 : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul hprod2_nz
  have hQz_nz : (res1.1.z : ZMod ℓ) ≠ 0 := right_ne_zero_of_mul hprod2_nz
  obtain ⟨_, hQ_valid, _⟩ := jMulChecked_sound hn_ne hℓ_dvd h6 hk1_lt hP_valid hprod1_nz
  obtain ⟨_, hR_valid, hR_eq⟩ := jMulChecked_sound hn_ne hℓ_dvd h6 hq_lt hQ_valid hprod3_nz
  have hQ_ne_zero : res1.1.toPoint hQ_valid ≠ 0 :=
    JPt.toPoint_ne_zero_of_z_ne_zero hQ_valid hQz_nz
  have hR_z0 : (res2.1.z : ZMod ℓ) = 0 := by
    rw [← cast_mod_of_dvd hℓ_dvd res2.1.z, hRz]
    simp
  have hqQ_zero : s.q • res1.1.toPoint hQ_valid = 0 := by
    rw [← hR_eq, JPt.toPoint_of_z_eq_zero hR_valid hR_z0]
  have hord_dvd_q : addOrderOf (res1.1.toPoint hQ_valid) ∣ s.q :=
    addOrderOf_dvd_of_nsmul_eq_zero hqQ_zero
  have hord_eq_q : addOrderOf (res1.1.toPoint hQ_valid) = s.q := by
    rcases (Nat.dvd_prime hq).mp hord_dvd_q with h1 | hq'
    · exfalso
      have hzero := addOrderOf_nsmul_eq_zero (res1.1.toPoint hQ_valid)
      rw [h1, one_nsmul] at hzero
      exact hQ_ne_zero hzero
    · exact hq'
  have hcard_pos : 0 < Nat.card (shortCurve ℓ (s.a % s.n) (s.b % s.n)).toAffine.Point :=
    Nat.card_pos
  have hq_dvd_card : s.q ∣ Nat.card (shortCurve ℓ (s.a % s.n) (s.b % s.n)).toAffine.Point := by
    rw [← hord_eq_q]
    exact addOrderOf_dvd_natCard _
  have hq_le_card : s.q ≤ Nat.card (shortCurve ℓ (s.a % s.n) (s.b % s.n)).toAffine.Point :=
    Nat.le_of_dvd hcard_pos hq_dvd_card
  have hchar2 : ringChar (ZMod ℓ) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro hℓ2
    have h2dvd : 2 ∣ Nat.gcd s.n 6 := Nat.dvd_gcd (hℓ2 ▸ hℓ_dvd) (by decide)
    rw [h6] at h2dvd
    exact absurd h2dvd (by decide)
  have hhasse :=
    WeierstrassCurve.hasse_bound (F := ZMod ℓ) hchar2 (shortCurve ℓ (s.a % s.n) (s.b % s.n))
  rw [ZMod.card ℓ] at hhasse
  have hcard_le :
      (Nat.card (shortCurve ℓ (s.a % s.n) (s.b % s.n)).toAffine.Point : Int) ≤
        (ℓ : Int) + 1 + 2 * (s.S : Int) := by
    have hS0 : (0 : Int) ≤ (s.S : Int) := Int.natCast_nonneg s.S
    have h4ℓ : 4 * (ℓ : Int) ≤ (2 * (s.S : Int)) ^ 2 := by
      have hℓS : ℓ ≤ s.S * s.S := le_trans hℓ_le_L hS
      have hℓS_int : (ℓ : Int) ≤ (s.S : Int) * (s.S : Int) := by exact_mod_cast hℓS
      nlinarith only [hℓS_int]
    nlinarith only [hhasse, h4ℓ, hS0]
  have hq_le_bound : s.q ≤ s.L + 1 + 2 * s.S := by
    have : (s.q : Int) ≤ (s.L : Int) + 1 + 2 * (s.S : Int) := by
      have h1 : (s.q : Int) ≤
          (Nat.card (shortCurve ℓ (s.a % s.n) (s.b % s.n)).toAffine.Point : Int) := by
        exact_mod_cast hq_le_card
      have h2 : (ℓ : Int) ≤ (s.L : Int) := by exact_mod_cast hℓ_le_L
      linarith only [h1, h2, hcard_le]
    exact_mod_cast this
  exact Nat.not_lt.mpr hq_le_bound hq_gt

/-- Goldwasser–Kilian ECPP chain soundness: if `ecppChainCheck n qBase chain = true` and
`qBase.Prime`, then `n.Prime`. -/
theorem prime_of_ecppChain :
    ∀ (chain : List EcppStep) (n qBase : Nat),
      ecppChainCheck n qBase chain = true → qBase.Prime → n.Prime
  | [], n, qBase, hcheck, hq => by
    simp only [ecppChainCheck, beq_iff_eq] at hcheck
    rwa [hcheck]
  | s :: rest, n, qBase, hcheck, hq => by
    simp only [ecppChainCheck, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨hsn, hstep⟩, hrest⟩ := hcheck
    have hsq : s.q.Prime := prime_of_ecppChain rest s.q qBase hrest hq
    rw [← hsn]
    exact prime_of_ecppStep s hstep hsq

private lemma trialDivLoop_sound {n : Nat} :
    ∀ (steps d : Nat), trialDivLoop n steps d = true →
      ∀ k, d ≤ k → k < d + steps → ¬ (k ∣ n)
  | 0, _, _, _, hd, hlt => by omega
  | steps + 1, d, hloop, k, hd, hlt => by
    unfold trialDivLoop at hloop
    split_ifs at hloop with hmod
    by_cases hkd : k = d
    · subst hkd
      intro hdvd
      have : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
      exact hmod (beq_iff_eq.mpr this)
    · exact trialDivLoop_sound steps (d + 1) hloop k (by omega) (by omega)

/-- Trial-division primality soundness for small primes (`trialDivCheck n bound = true`). -/
theorem prime_of_trialDivCheck (n bound : Nat) (hcheck : trialDivCheck n bound = true) :
    n.Prime := by
  unfold trialDivCheck at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hn1, hbound⟩, hloop⟩ := hcheck
  by_contra hnotp
  set ℓ := n.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd : ℓ ∣ n := Nat.minFac_dvd n
  have hℓ_ge2 : 2 ≤ ℓ := hℓ_prime.two_le
  have hℓ_sq : ℓ * ℓ ≤ n := by
    have h := Nat.minFac_sq_le_self (by omega) hnotp
    simpa [sq] using h
  have hℓ_le_bound : ℓ ≤ bound := by nlinarith
  have hℓ_lt : ℓ < 2 + (bound - 1) := by omega
  exact trialDivLoop_sound (bound - 1) 2 hloop ℓ hℓ_ge2 hℓ_lt hℓ_dvd

end Soundness

end Papers.arxiv_2604_21261
