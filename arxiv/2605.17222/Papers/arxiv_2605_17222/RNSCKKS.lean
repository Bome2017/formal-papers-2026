module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang,
   "Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS Homomorphic Encryption
   and Hardware Accelerator", arXiv:2605.17222, https://arxiv.org/abs/2605.17222. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RNS-CKKS Algebraic Primitives, Galois Automorphisms, Basis Conversion, and Hoisting

This module formalizes Section II-A of Sajjad Akherati and Xinmiao Zhang,
*Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS Homomorphic Encryption
and Hardware Accelerator* (`arXiv:2605.17222`, `main.tex`):

- The negacyclic polynomial ring `R[x] / (x^N + 1)` represented canonically via Mathlib's
  `AdjoinRoot (Polynomial.X ^ N + 1)`.
- RNS Chinese Remainder Theorem ring isomorphisms `ZMod Q ≃+* ∀ j, ZMod (q j)` and
  `NegacyclicRing N (ZMod Q) ≃+* ∀ j, NegacyclicRing N (ZMod (q j))` (Section II-A, line 119).
- Exact RNS rescaling (Eq. (1), line 127) and its integer quotient identity.
- Galois rotation automorphisms `φ_r : x ↦ x^(g^r mod 2N)` (Eq. (2), lines 131–135), exact
  multiplicative order `N / 2` of `g = 5` modulo `2N` for `N = 2^e` (`e ≥ 2`), and a compiling
  counterexample to the literal `g^r mod N` modulus typo in Eq. (2).
- Basis conversion `BConv` (Eq. (3), line 151), `ModDown` (Eq. (4), line 155), exact cancellation
  `ModDown (P * c) = c`, and generalized key-switching hoisting commutation.
-/

public section

namespace Papers.arxiv_2605_17222

open Polynomial

/-! ### Negacyclic Quotient Ring `R[x] / (x^N + 1)` -/

/-- The negacyclic polynomial `X^N + 1` over a commutative ring `R`. -/
public noncomputable abbrev negacyclicPoly (N : ℕ) (R : Type*) [CommRing R] : R[X] :=
  X ^ N + 1

/-- The negacyclic ring `R[x] / (x^N + 1)`, canonical carrier for `ℛ_Q` in Sections I–II. -/
public abbrev NegacyclicRing (N : ℕ) (R : Type*) [CommRing R] :=
  AdjoinRoot (negacyclicPoly N R)

/-- The canonical generator `x` in `NegacyclicRing N R`. -/
public noncomputable abbrev negacyclicRoot (N : ℕ) (R : Type*) [CommRing R] :
    NegacyclicRing N R :=
  AdjoinRoot.root (negacyclicPoly N R)

/-- For `N ≥ 1`, `X^N + 1` is monic over any commutative ring `R`. -/
theorem negacyclicPoly_monic {N : ℕ} (hN : 0 < N) (R : Type*) [CommRing R] :
    (negacyclicPoly N R).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact (monic_X_pow N).add_of_left (by
      rw [degree_X_pow]
      exact lt_of_le_of_lt degree_one_le (WithBot.coe_lt_coe.mpr hN))

/-- For `N ≥ 1` over a nontrivial ring `R`, `natDegree (X^N + 1) = N`. -/
theorem negacyclicPoly_natDegree {N : ℕ} (hN : 0 < N) (R : Type*) [CommRing R] [Nontrivial R] :
    (negacyclicPoly N R).natDegree = N := by
  rw [negacyclicPoly, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow N
  · rw [natDegree_one, natDegree_X_pow]; exact hN

/-- Evaluation of `negacyclicPoly N R` at any `y : S` via `f : R →+* S` equals `y^N + 1`. -/
theorem eval₂_negacyclicPoly (N : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (y : S) :
    (negacyclicPoly N R).eval₂ f y = y ^ N + 1 := by
  rw [negacyclicPoly, eval₂_add, eval₂_X_pow, eval₂_one]

/-- Quotient map sends `X` to `negacyclicRoot N R`. -/
theorem mk_X_eq_negacyclicRoot (N : ℕ) (R : Type*) [CommRing R] :
    AdjoinRoot.mk (negacyclicPoly N R) X = negacyclicRoot N R :=
  AdjoinRoot.mk_X

/-- Fundamental relation `x^N = -1` in `R[x] / (x^N + 1)`. -/
theorem negacyclicRoot_pow_N (N : ℕ) (R : Type*) [CommRing R] :
    (negacyclicRoot N R) ^ N = -1 := by
  have h : (negacyclicPoly N R).eval₂ (AdjoinRoot.of (negacyclicPoly N R))
      (negacyclicRoot N R) = 0 :=
    AdjoinRoot.eval₂_root (negacyclicPoly N R)
  rw [eval₂_negacyclicPoly] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Periodicity relation `x^(2N) = 1` in `R[x] / (x^N + 1)`. -/
theorem negacyclicRoot_pow_two_mul (N : ℕ) (R : Type*) [CommRing R] :
    (negacyclicRoot N R) ^ (2 * N) = 1 := by
  rw [mul_comm, pow_mul, negacyclicRoot_pow_N]
  norm_num

/-- Odd powers of `x` satisfy `(x^k)^N = -1` in `R[x] / (x^N + 1)`. -/
theorem negacyclicRoot_pow_odd_pow_N {N k : ℕ} (hk : Odd k) (R : Type*) [CommRing R] :
    ((negacyclicRoot N R) ^ k) ^ N = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, negacyclicRoot_pow_N, hk.neg_one_pow]

/-- Powers of `x` in `R[x] / (x^N + 1)` depend only on the exponent modulo `2N`. -/
theorem negacyclicRoot_pow_eq_of_modEq {N a b : ℕ} (hab : a ≡ b [MOD 2 * N])
    (R : Type*) [CommRing R] :
    (negacyclicRoot N R) ^ a = (negacyclicRoot N R) ^ b := by
  have hmod : ∀ n : ℕ, (negacyclicRoot N R) ^ n = (negacyclicRoot N R) ^ (n % (2 * N)) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n (2 * N)]
    rw [pow_add, pow_mul, negacyclicRoot_pow_two_mul, one_pow, one_mul]
  rw [hmod a, hmod b, hab]

/-- Base-change ring homomorphism `R[x]/(x^N+1) →+* S[x]/(x^N+1)` induced by `f : R →+* S`. -/
public noncomputable def negacyclicMap (N : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : NegacyclicRing N R →+* NegacyclicRing N S :=
  AdjoinRoot.lift ((AdjoinRoot.of (negacyclicPoly N S)).comp f) (negacyclicRoot N S) (by
    rw [eval₂_negacyclicPoly, negacyclicRoot_pow_N]
    ring)

@[simp]
theorem negacyclicMap_root (N : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    negacyclicMap N f (AdjoinRoot.root (negacyclicPoly N R)) =
      AdjoinRoot.root (negacyclicPoly N S) := by
  unfold negacyclicMap
  exact AdjoinRoot.lift_root _

@[simp]
theorem negacyclicMap_of (N : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    negacyclicMap N f (AdjoinRoot.of (negacyclicPoly N R) r) =
      AdjoinRoot.of (negacyclicPoly N S) (f r) := by
  unfold negacyclicMap
  exact AdjoinRoot.lift_of _

/-- Functoriality of `negacyclicMap` on identity homomorphisms. -/
theorem negacyclicMap_id (N : ℕ) (R : Type*) [CommRing R] :
    negacyclicMap N (RingHom.id R) = RingHom.id (NegacyclicRing N R) := by
  apply AdjoinRoot.ringHom_ext
  · ext r; simp [negacyclicMap_of]
  · simp [negacyclicMap_root]

/-- Functoriality of `negacyclicMap` on composition of ring homomorphisms. -/
theorem negacyclicMap_comp (N : ℕ) {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    negacyclicMap N (g.comp f) = (negacyclicMap N g).comp (negacyclicMap N f) := by
  apply AdjoinRoot.ringHom_ext
  · ext r; simp [negacyclicMap_of]
  · simp [negacyclicMap_root]

/-! ### Galois Rotation Automorphisms `φ_r` (Eq. (2), lines 131–135) -/

/-- Ring endomorphism `f(x) ↦ f(x^k) mod (x^N + 1)` for any odd natural number `k`. -/
public noncomputable def negacyclicAutoEnd (N : ℕ) (R : Type*) [CommRing R] (k : ℕ) (hk : Odd k) :
    NegacyclicRing N R →+* NegacyclicRing N R :=
  AdjoinRoot.lift (AdjoinRoot.of (negacyclicPoly N R)) ((negacyclicRoot N R) ^ k) (by
    rw [eval₂_negacyclicPoly, negacyclicRoot_pow_odd_pow_N hk]
    ring)

@[simp]
theorem negacyclicAutoEnd_root (N : ℕ) (R : Type*) [CommRing R] (k : ℕ) (hk : Odd k) :
    negacyclicAutoEnd N R k hk (AdjoinRoot.root (negacyclicPoly N R)) =
      (AdjoinRoot.root (negacyclicPoly N R)) ^ k := by
  unfold negacyclicAutoEnd
  exact AdjoinRoot.lift_root _

@[simp]
theorem negacyclicAutoEnd_of (N : ℕ) (R : Type*) [CommRing R] (k : ℕ) (hk : Odd k) (r : R) :
    negacyclicAutoEnd N R k hk (AdjoinRoot.of (negacyclicPoly N R) r) =
      AdjoinRoot.of (negacyclicPoly N R) r := by
  unfold negacyclicAutoEnd
  exact AdjoinRoot.lift_of _

/-- `negacyclicAutoEnd` at `k = 1` is the identity. -/
theorem negacyclicAutoEnd_one (N : ℕ) (R : Type*) [CommRing R] :
    negacyclicAutoEnd N R 1 odd_one = RingHom.id (NegacyclicRing N R) := by
  apply AdjoinRoot.ringHom_ext
  · ext r; simp [negacyclicAutoEnd_of]
  · simp [negacyclicAutoEnd_root]

/-- Composition of Galois endomorphisms multiplies their exponents. -/
theorem negacyclicAutoEnd_comp (N : ℕ) (R : Type*) [CommRing R] {a b : ℕ}
    (ha : Odd a) (hb : Odd b) :
    (negacyclicAutoEnd N R a ha).comp (negacyclicAutoEnd N R b hb) =
      negacyclicAutoEnd N R (a * b) (ha.mul hb) := by
  apply AdjoinRoot.ringHom_ext
  · ext r; simp [negacyclicAutoEnd_of]
  · simp only [RingHom.comp_apply, negacyclicAutoEnd_root, map_pow, ← pow_mul]

/-- `negacyclicAutoEnd` depends only on `k` modulo `2N`. -/
theorem negacyclicAutoEnd_eq_of_modEq (N : ℕ) (R : Type*) [CommRing R] {a b : ℕ}
    (ha : Odd a) (hb : Odd b) (hab : a ≡ b [MOD 2 * N]) :
    negacyclicAutoEnd N R a ha = negacyclicAutoEnd N R b hb := by
  apply AdjoinRoot.ringHom_ext
  · ext r; simp [negacyclicAutoEnd_of]
  · simp only [negacyclicAutoEnd_root]
    exact negacyclicRoot_pow_eq_of_modEq hab R

/-- `negacyclicAutoEnd` commutes with coefficient base change `negacyclicMap`. -/
theorem negacyclicMap_comp_autoEnd (N : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : ℕ) (hk : Odd k) :
    (negacyclicMap N f).comp (negacyclicAutoEnd N R k hk) =
      (negacyclicAutoEnd N S k hk).comp (negacyclicMap N f) := by
  apply AdjoinRoot.ringHom_ext
  · ext r; simp [negacyclicMap_of, negacyclicAutoEnd_of]
  · simp only [RingHom.comp_apply, negacyclicAutoEnd_root, map_pow, negacyclicMap_root]

/-- Any integer coprime to `2N` is odd. -/
theorem odd_of_coprime_two_mul {k N : ℕ} (hk : Nat.Coprime k (2 * N)) : Odd k := by
  have h2 : Nat.Coprime k 2 := hk.coprime_dvd_right (dvd_mul_right 2 N)
  exact Nat.odd_iff.mpr (by
    have hnot : ¬ (2 ∣ k) := by
      intro hd
      have := Nat.dvd_gcd hd dvd_rfl
      rw [h2.gcd_eq_one] at this
      omega
    omega)

/-- The canonical unit in `(ZMod (2 * N))ˣ` attached to `k` coprime to `2N`. -/
private def zmodUnitOfCoprime {k N : ℕ} (hk : Nat.Coprime k (2 * N)) : (ZMod (2 * N))ˣ :=
  ZMod.unitOfCoprime k hk

private theorem coprime_of_mul_modEq_one {a b M : ℕ} (hM : 1 < M)
    (hmul : a * b ≡ 1 [MOD M]) : Nat.Coprime a M := by
  have hgcd : Nat.gcd a M ∣ 1 := by
    have h1 : (a * b) % M = 1 % M := hmul
    have h2 : Nat.gcd a M ∣ a * b := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a M) b
    have h3 : Nat.gcd a M ∣ M := Nat.gcd_dvd_right a M
    have h4 : Nat.gcd a M ∣ (a * b) % M := (Nat.dvd_mod_iff h3).mpr h2
    rw [h1, Nat.mod_eq_of_lt hM] at h4
    exact h4
  exact Nat.eq_one_of_dvd_one hgcd

private theorem val_zmodUnitOfCoprime_inv_mul {k N : ℕ} (hN : 0 < N)
    (hk : Nat.Coprime k (2 * N)) :
    k * ((zmodUnitOfCoprime hk)⁻¹ : (ZMod (2 * N))ˣ).val.val ≡ 1 [MOD 2 * N] := by
  have : NeZero (2 * N) := ⟨by omega⟩
  rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
  push_cast
  have hcoe : ((((zmodUnitOfCoprime hk)⁻¹ : (ZMod (2 * N))ˣ).val.val : ℕ) : ZMod (2 * N)) =
      (((zmodUnitOfCoprime hk)⁻¹ : (ZMod (2 * N))ˣ) : ZMod (2 * N)) := ZMod.natCast_zmod_val _
  rw [hcoe]
  have h1 : (k : ZMod (2 * N)) = ((zmodUnitOfCoprime hk : (ZMod (2 * N))ˣ) : ZMod (2 * N)) :=
    (ZMod.coe_unitOfCoprime k hk).symm
  rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Ring automorphism `φ_k : R[x]/(x^N+1) ≃+* R[x]/(x^N+1)` sending `x ↦ x^k`,
for any `k` coprime to `2N` (`N ≥ 1`). -/
public noncomputable def negacyclicAuto (N : ℕ) (R : Type*) [CommRing R] (hN : 0 < N)
    (k : ℕ) (hk : Nat.Coprime k (2 * N)) :
    NegacyclicRing N R ≃+* NegacyclicRing N R :=
  let kinv : ℕ := ((zmodUnitOfCoprime hk)⁻¹ : (ZMod (2 * N))ˣ).val.val
  have hmul : k * kinv ≡ 1 [MOD 2 * N] := val_zmodUnitOfCoprime_inv_mul hN hk
  have hmul' : kinv * k ≡ 1 [MOD 2 * N] := by rw [mul_comm kinv k]; exact hmul
  have hkinv_odd : Odd kinv :=
    odd_of_coprime_two_mul (coprime_of_mul_modEq_one (by omega) hmul')
  let fwd := negacyclicAutoEnd N R k (odd_of_coprime_two_mul hk)
  let bwd := negacyclicAutoEnd N R kinv hkinv_odd
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      have hcomp : bwd.comp fwd = RingHom.id (NegacyclicRing N R) := by
        dsimp only [fwd, bwd]
        rw [negacyclicAutoEnd_comp]
        exact (negacyclicAutoEnd_eq_of_modEq N R _ odd_one hmul').trans
          (negacyclicAutoEnd_one N R)
      exact congrArg (fun f ↦ f x) hcomp
    right_inv := fun x ↦ by
      have hcomp : fwd.comp bwd = RingHom.id (NegacyclicRing N R) := by
        dsimp only [fwd, bwd]
        rw [negacyclicAutoEnd_comp]
        exact (negacyclicAutoEnd_eq_of_modEq N R _ odd_one hmul).trans
          (negacyclicAutoEnd_one N R)
      exact congrArg (fun f ↦ f x) hcomp
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

@[simp]
theorem negacyclicAuto_root (N : ℕ) (R : Type*) [CommRing R] (hN : 0 < N)
    (k : ℕ) (hk : Nat.Coprime k (2 * N)) :
    negacyclicAuto N R hN k hk (AdjoinRoot.root (negacyclicPoly N R)) =
      (AdjoinRoot.root (negacyclicPoly N R)) ^ k := by
  unfold negacyclicAuto
  exact negacyclicAutoEnd_root N R k (odd_of_coprime_two_mul hk)

@[simp]
theorem negacyclicAuto_of (N : ℕ) (R : Type*) [CommRing R] (hN : 0 < N)
    (k : ℕ) (hk : Nat.Coprime k (2 * N)) (r : R) :
    negacyclicAuto N R hN k hk (AdjoinRoot.of (negacyclicPoly N R) r) =
      AdjoinRoot.of (negacyclicPoly N R) r := by
  unfold negacyclicAuto
  exact negacyclicAutoEnd_of N R k (odd_of_coprime_two_mul hk) r

/-- The canonical Galois rotation automorphism `φ_r` for integer shift `r : ℤ` and
generator `g` coprime to `2N`, mapping `x ↦ x^(g^r mod 2N) mod (x^N + 1)`
(repaired modulus `2N` for Eq. (2), lines 131–135). -/
public noncomputable def rotAuto (N : ℕ) (R : Type*) [CommRing R] (hN : 0 < N)
    (g : ℕ) (hg : Nat.Coprime g (2 * N)) (r : ℤ) :
    NegacyclicRing N R ≃+* NegacyclicRing N R :=
  let u : (ZMod (2 * N))ˣ := (zmodUnitOfCoprime hg) ^ r
  have hu_cop : Nat.Coprime u.val.val (2 * N) := by
    have : NeZero (2 * N) := ⟨by omega⟩
    have hmul : u.val.val * u⁻¹.val.val ≡ 1 [MOD 2 * N] := by
      rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_mul, mul_inv_cancel,
        Units.val_one]
    exact coprime_of_mul_modEq_one (by omega) hmul
  negacyclicAuto N R hN u.val.val hu_cop

@[simp]
theorem rotAuto_of (N : ℕ) (R : Type*) [CommRing R] (hN : 0 < N)
    (g : ℕ) (hg : Nat.Coprime g (2 * N)) (r : ℤ) (c : R) :
    rotAuto N R hN g hg r (AdjoinRoot.of (negacyclicPoly N R) c) =
      AdjoinRoot.of (negacyclicPoly N R) c := by
  unfold rotAuto
  exact negacyclicAuto_of N R hN _ _ c

/-- `φ_r(x) = x^(g^r mod 2N)` for nonnegative shifts `r : ℕ`. -/
theorem rotAuto_nat_root (N : ℕ) (R : Type*) [CommRing R] (hN : 0 < N)
    (g : ℕ) (hg : Nat.Coprime g (2 * N)) (r : ℕ) :
    rotAuto N R hN g hg (r : ℤ) (AdjoinRoot.root (negacyclicPoly N R)) =
      (AdjoinRoot.root (negacyclicPoly N R)) ^ (g ^ r) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  unfold rotAuto
  rw [negacyclicAuto_root]
  apply negacyclicRoot_pow_eq_of_modEq
  rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
  rw [ZMod.natCast_zmod_val]
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, zmodUnitOfCoprime, ZMod.coe_unitOfCoprime,
    Nat.cast_pow]

/-- `φ_0 = id`. -/
@[simp]
theorem rotAuto_zero (N : ℕ) (R : Type*) [CommRing R] (hN : 0 < N)
    (g : ℕ) (hg : Nat.Coprime g (2 * N)) :
    rotAuto N R hN g hg 0 = RingEquiv.refl (NegacyclicRing N R) := by
  apply RingEquiv.ext
  intro x
  have hhom : (rotAuto N R hN g hg 0).toRingHom = RingHom.id (NegacyclicRing N R) := by
    apply AdjoinRoot.ringHom_ext
    · ext c; simp [rotAuto_of]
    · change rotAuto N R hN g hg ((0 : ℕ) : ℤ) (AdjoinRoot.root (negacyclicPoly N R)) =
        AdjoinRoot.root (negacyclicPoly N R)
      rw [rotAuto_nat_root, pow_zero, pow_one]
  exact congrArg (fun f ↦ f x) hhom

/-- Group homomorphism law `φ_{r₁}(φ_{r₂}(x)) = φ_{r₁ + r₂}(x)` for all `r₁, r₂ : ℤ`. -/
theorem rotAuto_apply_comp (N : ℕ) (R : Type*) [CommRing R] (hN : 0 < N)
    (g : ℕ) (hg : Nat.Coprime g (2 * N)) (r₁ r₂ : ℤ) (x : NegacyclicRing N R) :
    rotAuto N R hN g hg r₁ (rotAuto N R hN g hg r₂ x) =
      rotAuto N R hN g hg (r₁ + r₂) x := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have hhom : (rotAuto N R hN g hg r₁).toRingHom.comp (rotAuto N R hN g hg r₂).toRingHom =
      (rotAuto N R hN g hg (r₁ + r₂)).toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · ext c
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, rotAuto_of]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      unfold rotAuto
      simp only [negacyclicAuto_root, map_pow, ← pow_mul]
      apply negacyclicRoot_pow_eq_of_modEq
      rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ← Units.val_mul, ← zpow_add, add_comm]
  exact congrArg (fun f ↦ f x) hhom

/-- Inverse of `φ_r` is `φ_{-r}`. -/
theorem rotAuto_symm (N : ℕ) (R : Type*) [CommRing R] (hN : 0 < N)
    (g : ℕ) (hg : Nat.Coprime g (2 * N)) (r : ℤ) :
    (rotAuto N R hN g hg r).symm = rotAuto N R hN g hg (-r) := by
  apply RingEquiv.ext
  intro x
  apply (rotAuto N R hN g hg r).injective
  rw [RingEquiv.apply_symm_apply, rotAuto_apply_comp, add_neg_cancel, rotAuto_zero]
  rfl

/-- `rotAuto` commutes with coefficient base change `negacyclicMap`. -/
theorem negacyclicMap_rotAuto (N : ℕ) (hN : 0 < N) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (hg : Nat.Coprime g (2 * N)) (r : ℤ) (x : NegacyclicRing N R) :
    negacyclicMap N f (rotAuto N R hN g hg r x) =
      rotAuto N S hN g hg r (negacyclicMap N f x) := by
  have hhom : (negacyclicMap N f).comp (rotAuto N R hN g hg r).toRingHom =
      (rotAuto N S hN g hg r).toRingHom.comp (negacyclicMap N f) := by
    apply AdjoinRoot.ringHom_ext
    · ext c
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        rotAuto_of, negacyclicMap_of]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        negacyclicMap_root]
      unfold rotAuto
      simp only [negacyclicAuto_root, map_pow, negacyclicMap_root]
  exact congrArg (fun h ↦ h x) hhom

/-- Lifting-the-exponent lemma: `5^(2^k) ≡ 1 + 2^(k+2) [MOD 2^(k+3)]` for all `k : ℕ`. -/
theorem five_pow_two_pow_modEq (k : ℕ) :
    5 ^ (2 ^ k) ≡ 1 + 2 ^ (k + 2) [MOD 2 ^ (k + 3)] := by
  induction k with
  | zero =>
    decide
  | succ k ih =>
    have hdiv : ((2 ^ (k + 3) : ℕ) : ℤ) ∣
        ((5 ^ (2 ^ k) : ℕ) : ℤ) - ((1 + 2 ^ (k + 2) : ℕ) : ℤ) := by
      have hint : ((1 + 2 ^ (k + 2) : ℕ) : ℤ) ≡ ((5 ^ (2 ^ k) : ℕ) : ℤ)
          [ZMOD ((2 ^ (k + 3) : ℕ) : ℤ)] := Int.natCast_modEq_iff.mpr ih.symm
      exact Int.modEq_iff_dvd.mp hint
    obtain ⟨m, hm⟩ := hdiv
    have h5 : (5 ^ (2 ^ k) : ℤ) = 1 + 2 ^ (k + 2) + 2 ^ (k + 3) * m := by
      push_cast at hm; linarith
    have hsq : (5 ^ (2 ^ (k + 1)) : ℤ) - (1 + 2 ^ (k + 3)) =
        2 ^ (k + 4) * (m + 2 ^ k + 2 ^ (k + 2) * m + 2 ^ (k + 2) * m ^ 2) := by
      rw [pow_succ, pow_mul, h5]
      ring
    have hzdvd : ((2 ^ (k + 4) : ℕ) : ℤ) ∣
        ((1 + 2 ^ (k + 3) : ℕ) : ℤ) - ((5 ^ (2 ^ (k + 1)) : ℕ) : ℤ) := by
      refine ⟨-(m + 2 ^ k + 2 ^ (k + 2) * m + 2 ^ (k + 2) * m ^ 2), ?_⟩
      push_cast
      linarith
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hzdvd)

/-- For `N = 2^e` with `e ≥ 2`, `g = 5` has exact multiplicative order `N / 2 = 2^(e - 1)`
modulo `2N = 2^(e + 1)` (Section II-A, line 131). -/
theorem orderOf_five_zmod_two_mul_pow (e : ℕ) (he : 2 ≤ e) :
    orderOf (5 : ZMod (2 * 2 ^ e)) = 2 ^ (e - 1) := by
  have heq : 2 * 2 ^ e = 2 ^ (e + 1) := by rw [pow_succ, mul_comm]
  rw [heq]
  have : NeZero (2 ^ (e + 1)) := ⟨by positivity⟩
  apply orderOf_eq_of_pow_and_pow_div_prime
  · have h := five_pow_two_pow_modEq (e - 1)
    have h1 : e - 1 + 2 = e + 1 := by omega
    have h2 : 2 ^ (e + 1) ∣ 2 ^ (e - 1 + 3) := Nat.pow_dvd_pow 2 (by omega)
    have hmod : 5 ^ (2 ^ (e - 1)) ≡ 1 + 2 ^ (e + 1) [MOD 2 ^ (e + 1)] := by
      rw [h1] at h
      exact h.of_dvd h2
    have hmod1 : 5 ^ (2 ^ (e - 1)) ≡ 1 [MOD 2 ^ (e + 1)] := by
      refine hmod.trans ?_
      rw [Nat.ModEq, Nat.add_mod_right]
    have hcast : ((5 ^ (2 ^ (e - 1)) : ℕ) : ZMod (2 ^ (e + 1))) =
        ((1 : ℕ) : ZMod (2 ^ (e + 1))) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod1
    simpa [Nat.cast_pow] using hcast
  · intro p hp hdvd
    have hp2dvd : p ∣ 2 := Nat.Prime.dvd_of_dvd_pow hp hdvd
    have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hp2dvd).resolve_left hp.ne_one
    subst hp2
    have hdiv : 2 ^ (e - 1) / 2 = 2 ^ (e - 2) := by
      have : e - 1 = (e - 2) + 1 := by omega
      rw [this, pow_succ, Nat.mul_div_cancel _ (by omega)]
    rw [hdiv]
    intro hcontra
    have hmod1 : 5 ^ (2 ^ (e - 2)) ≡ 1 [MOD 2 ^ (e + 1)] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa [Nat.cast_pow] using hcontra)
    have hlte := five_pow_two_pow_modEq (e - 2)
    have h3 : e - 2 + 3 = e + 1 := by omega
    have h2 : e - 2 + 2 = e := by omega
    rw [h3, h2] at hlte
    have hsame : 1 + 2 ^ e ≡ 1 [MOD 2 ^ (e + 1)] := hlte.symm.trans hmod1
    rw [Nat.ModEq] at hsame
    have hlt1 : 1 < 2 ^ (e + 1) := by
      have : 2 ^ 3 ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlt2 : 1 + 2 ^ e < 2 ^ (e + 1) := by
      rw [pow_succ]
      have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
      omega
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1] at hsame
    have hpos : 0 < 2 ^ e := by positivity
    omega

/-- **Formalization Note Counterexample (Eq. (2), line 133)**:
Using the literal exponent `g^r mod N` instead of `g^r mod 2N` in Eq. (2) fails to form
a group homomorphism `φ_1 ∘ φ_1 = φ_2`: at `N = 8`, `g = 5`, `Q = 17`, `5^1 mod 8 = 5`
and `5^2 mod 8 = 1`, so `φ_1^{lit}(φ_1^{lit}(x)) = x^25 = -x ≠ x = φ_2^{lit}(x)`. -/
theorem rotAuto_mod_N_counterexample :
    let h1 : Odd (5 ^ 1 % 8) := by decide
    let h2 : Odd (5 ^ 2 % 8) := by decide
    negacyclicAutoEnd 8 (ZMod 17) (5 ^ 1 % 8) h1
      (negacyclicAutoEnd 8 (ZMod 17) (5 ^ 1 % 8) h1 (negacyclicRoot 8 (ZMod 17))) ≠
    negacyclicAutoEnd 8 (ZMod 17) (5 ^ 2 % 8) h2 (negacyclicRoot 8 (ZMod 17)) := by
  intro h1 h2 heq
  have : Nontrivial (ZMod 17) := ZMod.nontrivial_iff.mpr (by decide)
  simp only [negacyclicRoot, negacyclicAutoEnd_root, map_pow] at heq
  have h51 : 5 ^ 1 % 8 = 5 := by decide
  have h52 : 5 ^ 2 % 8 = 1 := by decide
  rw [h51, h52, ← pow_mul, pow_one] at heq
  have h25 : (negacyclicRoot 8 (ZMod 17)) ^ (5 * 5) = -(negacyclicRoot 8 (ZMod 17)) := by
    have : 5 * 5 = 2 * 8 + 8 + 1 := by decide
    rw [this, pow_add, pow_add, negacyclicRoot_pow_two_mul, negacyclicRoot_pow_N]
    ring
  change (negacyclicRoot 8 (ZMod 17)) ^ (5 * 5) = negacyclicRoot 8 (ZMod 17) at heq
  rw [h25] at heq
  have htwo : (2 : ZMod 17) • (negacyclicRoot 8 (ZMod 17)) = 0 := by
    have : (negacyclicRoot 8 (ZMod 17)) + (negacyclicRoot 8 (ZMod 17)) = 0 := by
      calc (negacyclicRoot 8 (ZMod 17)) + (negacyclicRoot 8 (ZMod 17))
          = -(negacyclicRoot 8 (ZMod 17)) + (negacyclicRoot 8 (ZMod 17)) := by rw [heq]
        _ = 0 := neg_add_cancel _
    rw [two_smul]
    exact this
  have hmk : AdjoinRoot.mk (negacyclicPoly 8 (ZMod 17)) (C (2 : ZMod 17) * X) = 0 := by
    simpa [negacyclicRoot, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul, Algebra.smul_def,
      AdjoinRoot.algebraMap_eq] using htwo
  have hne : AdjoinRoot.mk (negacyclicPoly 8 (ZMod 17)) (C (2 : ZMod 17) * X) ≠ 0 := by
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (negacyclicPoly_monic (by omega) (ZMod 17))
    · intro h0
      have hc := congrArg (fun p : (ZMod 17)[X] ↦ p.coeff 1) h0
      simp only [coeff_C_mul, coeff_X_one, mul_one, coeff_zero] at hc
      exact absurd hc (by decide)
    · rw [negacyclicPoly_natDegree (by omega) (ZMod 17)]
      have hdeg : (C (2 : ZMod 17) * X).natDegree ≤ 1 := by
        calc (C (2 : ZMod 17) * X).natDegree
            ≤ (C (2 : ZMod 17)).natDegree + X.natDegree := natDegree_mul_le
          _ = 0 + 1 := by simp
          _ = 1 := by omega
      omega
  exact hne hmk

/-! ### RNS Basis, Basis Conversion (Eq. (3)), Rescaling (Eq. (1)), and ModDown (Eq. (4)) -/

/-- An RNS modulus basis `q_0, …, q_{m-1}` of pairwise coprime moduli `≥ 2`. -/
public structure RNSBasis (m : ℕ) where
  /-- The individual RNS moduli `q_j`. -/
  moduli : Fin m → ℕ
  /-- Every RNS modulus is at least `2` (hence nonzero and nontrivial). -/
  two_le : ∀ j, 2 ≤ moduli j
  /-- The RNS moduli are pairwise coprime. -/
  pairwise_coprime : Pairwise fun i j ↦ Nat.Coprime (moduli i) (moduli j)

namespace RNSBasis

variable {m : ℕ} (B : RNSBasis m)

/-- The composite modulus `Q = ∏ j, q_j`. -/
public def prod : ℕ := ∏ j : Fin m, B.moduli j

/-- Formula lemma for `RNSBasis.prod`. -/
theorem prod_eq : B.prod = ∏ j : Fin m, B.moduli j := by unfold prod; rfl

/-- The cofactor `q̂_j = Q / q_j = ∏_{k ≠ j} q_k` (Section II-A, line 153). -/
public def hat (j : Fin m) : ℕ := ∏ k ∈ Finset.univ.erase j, B.moduli k

/-- Every modulus is positive. -/
theorem moduli_pos (j : Fin m) : 0 < B.moduli j := by
  have := B.two_le j; omega

/-- Every modulus is nonzero. -/
theorem moduli_ne_zero (j : Fin m) : B.moduli j ≠ 0 := (B.moduli_pos j).ne'

/-- The composite modulus `Q` is positive. -/
theorem prod_pos : 0 < B.prod := by
  unfold prod
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ B.moduli_ne_zero j)

/-- Every cofactor `q̂_j` is positive. -/
theorem hat_pos (j : Fin m) : 0 < B.hat j := by
  unfold hat
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ B.moduli_ne_zero k)

/-- `q_j * q̂_j = Q`. -/
theorem moduli_mul_hat (j : Fin m) : B.moduli j * B.hat j = B.prod :=
  Finset.mul_prod_erase Finset.univ B.moduli (Finset.mem_univ j)

/-- `q_j ∣ Q`. -/
theorem moduli_dvd_prod (j : Fin m) : B.moduli j ∣ B.prod :=
  ⟨B.hat j, (B.moduli_mul_hat j).symm⟩

/-- `q_k ∣ q̂_j` whenever `k ≠ j`. -/
theorem moduli_dvd_hat_of_ne {j k : Fin m} (hjk : j ≠ k) : B.moduli k ∣ B.hat j :=
  Finset.dvd_prod_of_mem B.moduli (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)

/-- `q̂_j` is coprime to `q_j`. -/
theorem hat_coprime_moduli (j : Fin m) : Nat.Coprime (B.hat j) (B.moduli j) := by
  unfold hat
  refine Nat.Coprime.prod_left fun k hk ↦ ?_
  have hne : k ≠ j := (Finset.mem_erase.mp hk).1
  exact B.pairwise_coprime hne

/-- The RNS residue map `ZMod Q →+* ∀ j, ZMod (q_j)`. -/
public def toResidues : ZMod B.prod →+* ∀ j : Fin m, ZMod (B.moduli j) :=
  RingHom.pi fun j ↦ ZMod.castHom (B.moduli_dvd_prod j) (ZMod (B.moduli j))

@[simp]
theorem toResidues_apply (x : ZMod B.prod) (j : Fin m) :
    B.toResidues x j = ZMod.castHom (B.moduli_dvd_prod j) (ZMod (B.moduli j)) x := by
  unfold toResidues
  simp

/-- The explicit integer CRT lift `∑ j, [q̂_j⁻¹ a^(j)]_{q_j} * q̂_j` underlying
basis conversion `BConv` (Eq. (3), line 151). -/
public def bconvLift (a : ∀ j : Fin m, ZMod (B.moduli j)) : ℕ :=
  ∑ j : Fin m, (((B.hat j : ZMod (B.moduli j))⁻¹ * a j).val) * B.hat j

/-- Basis conversion `BConv({a^(j)}, Q, P)` into target RNS basis `P` (Eq. (3), line 151). -/
public def bconv {m' : ℕ} (P : RNSBasis m') (a : ∀ j : Fin m, ZMod (B.moduli j)) :
    ∀ i : Fin m', ZMod (P.moduli i) :=
  fun i ↦ (B.bconvLift a : ZMod (P.moduli i))

/-- Exact CRT congruence of `bconvLift`: `bconvLift a ≡ a_k [MOD q_k]` for every limb `k`. -/
theorem bconvLift_cast_eq (a : ∀ j : Fin m, ZMod (B.moduli j)) (k : Fin m) :
    (B.bconvLift a : ZMod (B.moduli k)) = a k := by
  have : NeZero (B.moduli k) := ⟨B.moduli_ne_zero k⟩
  unfold bconvLift
  push_cast
  rw [Finset.sum_eq_single k]
  · rw [ZMod.natCast_zmod_val]
    have hunit : IsUnit (B.hat k : ZMod (B.moduli k)) :=
      (ZMod.isUnit_iff_coprime (B.hat k) (B.moduli k)).mpr (B.hat_coprime_moduli k)
    rw [mul_assoc, mul_comm (a k), ← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul]
  · intro j _ hjk
    have hdvd : B.moduli k ∣ B.hat j := B.moduli_dvd_hat_of_ne hjk
    have hzero : (B.hat j : ZMod (B.moduli k)) = 0 :=
      (ZMod.natCast_eq_zero_iff (B.hat j) (B.moduli k)).mpr hdvd
    rw [hzero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Overflow bound for `bconvLift`: `bconvLift a < m * Q` (when `m ≥ 1`), so
`bconvLift a = a_Q + u * Q` with `0 ≤ u < m`. -/
theorem bconvLift_lt (hm : 0 < m) (a : ∀ j : Fin m, ZMod (B.moduli j)) :
    B.bconvLift a < m * B.prod := by
  unfold bconvLift
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (((B.hat j : ZMod (B.moduli j))⁻¹ * a j).val) * B.hat j < B.prod := by
    intro j _
    have : NeZero (B.moduli j) := ⟨B.moduli_ne_zero j⟩
    have hval : (((B.hat j : ZMod (B.moduli j))⁻¹ * a j).val) < B.moduli j := ZMod.val_lt _
    calc (((B.hat j : ZMod (B.moduli j))⁻¹ * a j).val) * B.hat j
        < B.moduli j * B.hat j := Nat.mul_lt_mul_of_pos_right hval (B.hat_pos j)
      _ = B.prod := B.moduli_mul_hat j
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  calc ∑ j : Fin m, (((B.hat j : ZMod (B.moduli j))⁻¹ * a j).val) * B.hat j
      < ∑ _j : Fin m, B.prod := Finset.sum_lt_sum_of_nonempty hne hterm
    _ = m * B.prod := by simp

private theorem prod_dvd_of_pairwise_coprime {s : Finset (Fin m)} {n : ℕ}
    (hdvd : ∀ j ∈ s, B.moduli j ∣ n) : (∏ j ∈ s, B.moduli j) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : B.moduli a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ j ∈ s, B.moduli j) ∣ n :=
      ih fun j hj ↦ hdvd j (Finset.mem_insert_of_mem hj)
    have hcop : Nat.Coprime (B.moduli a) (∏ j ∈ s, B.moduli j) :=
      Nat.Coprime.prod_right fun j hj ↦
        B.pairwise_coprime (fun h ↦ ha (h ▸ hj))
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

/-- `bconvLift` applied to the residues of `x : ZMod Q` is congruent to `x` modulo `Q`. -/
theorem bconvLift_toResidues_cast (x : ZMod B.prod) :
    (B.bconvLift (B.toResidues x) : ZMod B.prod) = x := by
  have : NeZero B.prod := ⟨B.prod_pos.ne'⟩
  have hinj : Function.Injective B.toResidues := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hdvd : ∀ j ∈ (Finset.univ : Finset (Fin m)), B.moduli j ∣ y.val := by
      intro j _
      have hj : ZMod.castHom (B.moduli_dvd_prod j) (ZMod (B.moduli j)) y = 0 := by
        simpa [toResidues_apply] using congrFun hy j
      rw [← ZMod.natCast_zmod_val y, map_natCast] at hj
      exact (ZMod.natCast_eq_zero_iff y.val (B.moduli j)).mp hj
    have hprod : B.prod ∣ y.val := B.prod_dvd_of_pairwise_coprime hdvd
    have hlt : y.val < B.prod := ZMod.val_lt y
    have hy0 : y.val = 0 := Nat.eq_zero_of_dvd_of_lt hprod hlt
    rw [← ZMod.natCast_zmod_val y, hy0, Nat.cast_zero]
  apply hinj
  ext j
  simp only [toResidues_apply, map_natCast]
  exact B.bconvLift_cast_eq (B.toResidues x) j

/-- The RNS Chinese Remainder Theorem ring isomorphism `ZMod Q ≃+* ∀ j, ZMod (q_j)`
(Section II-A, line 119). -/
public noncomputable def rnsEquiv : ZMod B.prod ≃+* ∀ j : Fin m, ZMod (B.moduli j) :=
  RingEquiv.ofBijective B.toResidues ⟨by
    intro x y hxy
    rw [← B.bconvLift_toResidues_cast x, ← B.bconvLift_toResidues_cast y, hxy], by
    intro a
    refine ⟨(B.bconvLift a : ZMod B.prod), ?_⟩
    ext j
    simp only [toResidues_apply, map_natCast]
    exact B.bconvLift_cast_eq a j⟩

@[simp]
theorem rnsEquiv_apply (x : ZMod B.prod) (j : Fin m) :
    B.rnsEquiv x j = ZMod.castHom (B.moduli_dvd_prod j) (ZMod (B.moduli j)) x := by
  unfold rnsEquiv
  exact B.toResidues_apply x j

@[simp]
theorem rnsEquiv_symm_apply (a : ∀ j : Fin m, ZMod (B.moduli j)) :
    B.rnsEquiv.symm a = (B.bconvLift a : ZMod B.prod) := by
  apply B.rnsEquiv.injective
  rw [RingEquiv.apply_symm_apply]
  ext j
  simp only [rnsEquiv_apply, map_natCast]
  exact (B.bconvLift_cast_eq a j).symm

/-- Polynomial-ring RNS homomorphism `ℛ_Q →+* ∀ j, ℛ_{q_j}`. -/
public noncomputable def polyRNSHom (N : ℕ) :
    NegacyclicRing N (ZMod B.prod) →+* ∀ j : Fin m, NegacyclicRing N (ZMod (B.moduli j)) :=
  RingHom.pi fun j ↦
    negacyclicMap N (ZMod.castHom (B.moduli_dvd_prod j) (ZMod (B.moduli j)))

@[simp]
theorem polyRNSHom_apply (N : ℕ) (x : NegacyclicRing N (ZMod B.prod)) (j : Fin m) :
    B.polyRNSHom N x j =
      negacyclicMap N (ZMod.castHom (B.moduli_dvd_prod j) (ZMod (B.moduli j))) x := by
  unfold polyRNSHom
  simp

private theorem negacyclicMap_mk (N : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : R[X]) :
    negacyclicMap N f (AdjoinRoot.mk (negacyclicPoly N R) p) =
      AdjoinRoot.mk (negacyclicPoly N S) (p.map f) := by
  unfold negacyclicMap
  rw [AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.aeval_eq]
  simp only [aeval_def, AdjoinRoot.algebraMap_eq, negacyclicRoot]

private theorem mk_modByMonicHom_eq {N : ℕ} (hN : 0 < N) {R : Type*} [CommRing R]
    (x : NegacyclicRing N R) :
    AdjoinRoot.mk (negacyclicPoly N R)
      (AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN R) x) = x := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.mk_eq_mk]
    have hdiv := Polynomial.modByMonic_add_div p (negacyclicPoly N R)
    refine ⟨-(p /ₘ negacyclicPoly N R), ?_⟩
    calc p %ₘ negacyclicPoly N R - p
        = p %ₘ negacyclicPoly N R -
            (p %ₘ negacyclicPoly N R + negacyclicPoly N R * (p /ₘ negacyclicPoly N R)) := by
            rw [hdiv]
      _ = negacyclicPoly N R * -(p /ₘ negacyclicPoly N R) := by ring

private theorem modByMonicHom_negacyclicMap {N : ℕ} (hN : 0 < N) {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (x : NegacyclicRing N R) :
    AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN S) (negacyclicMap N f x) =
      (AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN R) x).map f := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [negacyclicMap_mk, AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk,
      Polynomial.map_modByMonic f (negacyclicPoly_monic hN R)]
    have hpoly : (negacyclicPoly N R).map f = negacyclicPoly N S := by
      simp only [negacyclicPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one]
    rw [hpoly]

private theorem modByMonicHom_as_sum {N : ℕ} (hN : 0 < N) {R : Type*} [CommRing R]
    (x : NegacyclicRing N R) :
    AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN R) x =
      ∑ i ∈ Finset.range N,
        Polynomial.monomial i
          ((AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN R) x).coeff i) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [AdjoinRoot.modByMonicHom_mk]
      have hlt : (p %ₘ negacyclicPoly N R).degree < (N : WithBot ℕ) := by
        have hdeg := Polynomial.degree_modByMonic_lt p (negacyclicPoly_monic hN R)
        have hnat : (negacyclicPoly N R).degree = (N : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree (negacyclicPoly_monic hN R).ne_zero,
            negacyclicPoly_natDegree hN R]
        rwa [hnat] at hdeg
      exact (Polynomial.as_sum_range_C_mul_X_pow' (p %ₘ negacyclicPoly N R) (n := N)
        (by
          by_cases h0 : p %ₘ negacyclicPoly N R = 0
          · simp [h0, hN]
          · exact WithBot.coe_lt_coe.mp (by
              rwa [Polynomial.degree_eq_natDegree h0] at hlt))).trans (by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.C_mul_X_pow_eq_monomial])

/-- Polynomial-ring RNS isomorphism `ℛ_Q ≃+* ∀ j, ℛ_{q_j}` for `N ≥ 1` (Section II-A, line 119). -/
public noncomputable def polyRNSEquiv (N : ℕ) (hN : 0 < N) :
    NegacyclicRing N (ZMod B.prod) ≃+* ∀ j : Fin m, NegacyclicRing N (ZMod (B.moduli j)) :=
  let invFun : (∀ j : Fin m, NegacyclicRing N (ZMod (B.moduli j))) →
      NegacyclicRing N (ZMod B.prod) := fun f ↦
    AdjoinRoot.mk (negacyclicPoly N (ZMod B.prod))
      (∑ i ∈ Finset.range N, Polynomial.monomial i
        (B.rnsEquiv.symm fun j ↦
          (AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (B.moduli j))) (f j)).coeff i))
  { toFun := B.polyRNSHom N
    invFun := invFun
    map_mul' := (B.polyRNSHom N).map_mul
    map_add' := (B.polyRNSHom N).map_add
    left_inv := by
      intro x
      dsimp only [invFun]
      have hsum : (∑ i ∈ Finset.range N, Polynomial.monomial i
          (B.rnsEquiv.symm fun j ↦
            (AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (B.moduli j)))
              (B.polyRNSHom N x j)).coeff i)) =
          AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod B.prod)) x := by
        rw [modByMonicHom_as_sum hN x]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        have hfun : (fun j : Fin m ↦
            (AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (B.moduli j)))
              (B.polyRNSHom N x j)).coeff i) =
            B.rnsEquiv
              ((AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod B.prod)) x).coeff i) := by
          ext j
          rw [polyRNSHom_apply, modByMonicHom_negacyclicMap hN, Polynomial.coeff_map,
            rnsEquiv_apply]
        rw [hfun, RingEquiv.symm_apply_apply]
      rw [hsum, mk_modByMonicHom_eq hN]
    right_inv := by
      intro f
      ext j
      dsimp only [invFun]
      rw [polyRNSHom_apply, negacyclicMap_mk, Polynomial.map_sum]
      have hsum : (∑ i ∈ Finset.range N, (Polynomial.monomial i
          (B.rnsEquiv.symm fun k ↦
            (AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (B.moduli k)))
              (f k)).coeff i)).map
            (ZMod.castHom (B.moduli_dvd_prod j) (ZMod (B.moduli j)))) =
          AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (B.moduli j))) (f j) := by
        rw [modByMonicHom_as_sum hN (f j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.map_monomial]
        congr 1
        have := congrFun (B.rnsEquiv.apply_symm_apply fun k ↦
          (AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (B.moduli k)))
            (f k)).coeff i) j
        simpa [rnsEquiv_apply] using this
      rw [hsum, mk_modByMonicHom_eq hN] }

end RNSBasis

/-! ### Exact RNS Rescaling (Eq. (1), line 127) -/

/-- The RNS rescaling operation (Eq. (1), line 127):
`rescale(c^(j)) = [q_L⁻¹ (c^(j) - c^(L))]_{q_j}` for `0 ≤ j < L`. -/
public def rescaleRNS {L : ℕ} (B : RNSBasis (L + 1))
    (c : ∀ j : Fin (L + 1), ZMod (B.moduli j)) (j : Fin L) :
    ZMod (B.moduli j.castSucc) :=
  (B.moduli (Fin.last L) : ZMod (B.moduli j.castSucc))⁻¹ *
    (c j.castSucc - ((c (Fin.last L)).val : ZMod (B.moduli j.castSucc)))

/-- Formula lemma for `rescaleRNS` (Eq. (1), line 127). -/
theorem rescaleRNS_eq {L : ℕ} (B : RNSBasis (L + 1))
    (c : ∀ j : Fin (L + 1), ZMod (B.moduli j)) (j : Fin L) :
    rescaleRNS B c j =
      (B.moduli (Fin.last L) : ZMod (B.moduli j.castSucc))⁻¹ *
        (c j.castSucc - ((c (Fin.last L)).val : ZMod (B.moduli j.castSucc))) := by
  unfold rescaleRNS; rfl

/-- Exact quotient property of RNS rescaling (Eq. (1)): for any integer `a : ℕ`,
`rescaleRNS` on the RNS residues of `a` computes the exact residues of
`a / q_L = (a - (a % q_L)) / q_L` modulo each `q_j` (`0 ≤ j < L`). -/
theorem rescaleRNS_eq_div {L : ℕ} (B : RNSBasis (L + 1)) (a : ℕ) (j : Fin L) :
    rescaleRNS B (fun k ↦ (a : ZMod (B.moduli k))) j =
      ((a / B.moduli (Fin.last L) : ℕ) : ZMod (B.moduli j.castSucc)) := by
  have : NeZero (B.moduli (Fin.last L)) := ⟨B.moduli_ne_zero _⟩
  have : NeZero (B.moduli j.castSucc) := ⟨B.moduli_ne_zero _⟩
  unfold rescaleRNS
  rw [ZMod.val_natCast]
  have hcop : Nat.Coprime (B.moduli (Fin.last L)) (B.moduli j.castSucc) :=
    B.pairwise_coprime (Fin.castSucc_lt_last j).ne'
  have hunit : IsUnit (B.moduli (Fin.last L) : ZMod (B.moduli j.castSucc)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hdiv : (a : ZMod (B.moduli j.castSucc)) - ((a % B.moduli (Fin.last L) : ℕ) :
      ZMod (B.moduli j.castSucc)) =
      (B.moduli (Fin.last L) : ZMod (B.moduli j.castSucc)) *
        ((a / B.moduli (Fin.last L) : ℕ) : ZMod (B.moduli j.castSucc)) := by
    have hnat : B.moduli (Fin.last L) * (a / B.moduli (Fin.last L)) +
        a % B.moduli (Fin.last L) = a := Nat.div_add_mod a (B.moduli (Fin.last L))
    have hcast : ((B.moduli (Fin.last L) * (a / B.moduli (Fin.last L)) +
        a % B.moduli (Fin.last L) : ℕ) : ZMod (B.moduli j.castSucc)) =
        (a : ZMod (B.moduli j.castSucc)) := congrArg Nat.cast hnat
    push_cast at hcast
    exact sub_eq_of_eq_add hcast.symm
  rw [hdiv, ← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul]

/-! ### Exact `ModDown` Operation (Eq. (4), line 155) -/

/-- Scalar `ModDown` from modulus `P * Q` back to `Q` (Eq. (4), line 155):
`ModDown(ĉ)^(j) = P⁻¹ (ĉ^(j+α) - BConv({ĉ^(i)}, P, Q)_j) mod q_j`. -/
public def modDownRNS {α m : ℕ} (P : RNSBasis α) (Q : RNSBasis m)
    (cP : ∀ i : Fin α, ZMod (P.moduli i))
    (cQ : ∀ j : Fin m, ZMod (Q.moduli j)) (j : Fin m) : ZMod (Q.moduli j) :=
  (P.prod : ZMod (Q.moduli j))⁻¹ * (cQ j - P.bconv Q cP j)

/-- Combined scalar `ModDown : ZMod (P.prod * Q.prod) → ZMod Q.prod` via Eq. (4). -/
public noncomputable def modDownScalar {α m : ℕ} (P : RNSBasis α) (Q : RNSBasis m)
    (c : ZMod (P.prod * Q.prod)) : ZMod Q.prod :=
  Q.rnsEquiv.symm (modDownRNS P Q
    (P.toResidues (ZMod.castHom (dvd_mul_right P.prod Q.prod) (ZMod P.prod) c))
    (Q.toResidues (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod) c)))

/-- Exact algebraic identity for `ModDown` (Eq. (4)): when `P` and `Q` are coprime,
`P * ModDown(c) = c - bconvLift_P(c_P)` in `ZMod Q`, where `bconvLift_P(c_P) ≡ c [MOD P]`. -/
theorem mul_modDownScalar_eq_sub_bconvLift {α m : ℕ} (P : RNSBasis α) (Q : RNSBasis m)
    (hPQ : Nat.Coprime P.prod Q.prod) (c : ZMod (P.prod * Q.prod)) :
    (P.prod : ZMod Q.prod) * modDownScalar P Q c =
      ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod) c -
      (P.bconvLift (P.toResidues
        (ZMod.castHom (dvd_mul_right P.prod Q.prod) (ZMod P.prod) c)) : ZMod Q.prod) := by
  apply Q.rnsEquiv.injective
  simp only [map_mul, map_sub, modDownScalar, RingEquiv.apply_symm_apply]
  ext j
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.natCast_apply, RNSBasis.rnsEquiv_apply, map_natCast]
  unfold modDownRNS RNSBasis.bconv
  simp only [RNSBasis.toResidues_apply]
  have hcopj : Nat.Coprime P.prod (Q.moduli j) :=
    hPQ.coprime_dvd_right (Q.moduli_dvd_prod j)
  have hunit : IsUnit (P.prod : ZMod (Q.moduli j)) :=
    (ZMod.isUnit_iff_coprime P.prod (Q.moduli j)).mpr hcopj
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ hunit, one_mul]

/-- Exact cancellation of `ModDown` on multiples of `P`:
`ModDown(P * x) = x` in `ZMod Q` whenever `Nat.Coprime P.prod Q.prod`. -/
theorem modDownScalar_mul_P {α m : ℕ} (P : RNSBasis α) (Q : RNSBasis m)
    (hPQ : Nat.Coprime P.prod Q.prod) (x : ZMod Q.prod) :
    modDownScalar P Q ((P.prod : ZMod (P.prod * Q.prod)) * (x.val : ZMod (P.prod * Q.prod))) =
      x := by
  have : NeZero Q.prod := ⟨Q.prod_pos.ne'⟩
  have hP0 : ZMod.castHom (dvd_mul_right P.prod Q.prod) (ZMod P.prod)
      ((P.prod : ZMod (P.prod * Q.prod)) * (x.val : ZMod (P.prod * Q.prod))) = 0 := by
    simp only [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hbl0 : P.bconvLift (P.toResidues 0) = 0 := by
    unfold RNSBasis.bconvLift
    simp
  have hmul := mul_modDownScalar_eq_sub_bconvLift P Q hPQ
    ((P.prod : ZMod (P.prod * Q.prod)) * (x.val : ZMod (P.prod * Q.prod)))
  rw [hP0, hbl0, Nat.cast_zero, sub_zero, map_mul, map_natCast, map_natCast,
    ZMod.natCast_zmod_val] at hmul
  have hunit : IsUnit (P.prod : ZMod Q.prod) :=
    (ZMod.isUnit_iff_coprime P.prod Q.prod).mpr hPQ
  exact hunit.mul_left_cancel hmul

/-- Coefficientwise `ModDown` from `ℛ_{PQ}` back to `ℛ_Q` via Eq. (4). -/
public noncomputable def modDownPoly (N : ℕ) (hN : 0 < N) {α m : ℕ}
    (P : RNSBasis α) (Q : RNSBasis m)
    (c : NegacyclicRing N (ZMod (P.prod * Q.prod))) :
    NegacyclicRing N (ZMod Q.prod) :=
  AdjoinRoot.mk (negacyclicPoly N (ZMod Q.prod))
    (∑ i ∈ Finset.range N, Polynomial.monomial i
      (modDownScalar P Q
        ((AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (P.prod * Q.prod))) c).coeff i)))

/-- The lift of `bconvLift_P` to `ℛ_{PQ}`, capturing the exact `ModDown` rounding
remainder `r(c)` with `proj_Q(c) - r(c) = P * ModDown(c)` in `ℛ_Q`. -/
public noncomputable def modDownRemPoly (N : ℕ) (hN : 0 < N) {α m : ℕ}
    (P : RNSBasis α) (Q : RNSBasis m)
    (c : NegacyclicRing N (ZMod (P.prod * Q.prod))) :
    NegacyclicRing N (ZMod Q.prod) :=
  AdjoinRoot.mk (negacyclicPoly N (ZMod Q.prod))
    (∑ i ∈ Finset.range N, Polynomial.monomial i
      ((P.bconvLift (P.toResidues
        (ZMod.castHom (dvd_mul_right P.prod Q.prod) (ZMod P.prod)
          ((AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (P.prod * Q.prod))) c).coeff
            i))) : ZMod Q.prod)))

/-- Exact polynomial-ring `ModDown` equation modulo `Q`:
`P * modDownPoly c = proj_Q(c) - modDownRemPoly c` in `ℛ_Q`. -/
theorem mul_modDownPoly_eq_sub_rem (N : ℕ) (hN : 0 < N) {α m : ℕ}
    (P : RNSBasis α) (Q : RNSBasis m) (hPQ : Nat.Coprime P.prod Q.prod)
    (c : NegacyclicRing N (ZMod (P.prod * Q.prod))) :
    (P.prod : NegacyclicRing N (ZMod Q.prod)) * modDownPoly N hN P Q c =
      negacyclicMap N (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod)) c -
      modDownRemPoly N hN P Q c := by
  unfold modDownPoly modDownRemPoly
  have hc : negacyclicMap N (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod)) c =
      AdjoinRoot.mk (negacyclicPoly N (ZMod Q.prod))
        (∑ i ∈ Finset.range N, Polynomial.monomial i
          (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod)
            ((AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (P.prod * Q.prod))) c).coeff
              i))) := by
    conv_lhs =>
      rw [← RNSBasis.mk_modByMonicHom_eq hN c, RNSBasis.negacyclicMap_mk,
        RNSBasis.modByMonicHom_as_sum hN c, Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_monomial]
  rw [hc, ← map_sub]
  have hP : (P.prod : NegacyclicRing N (ZMod Q.prod)) =
      AdjoinRoot.mk (negacyclicPoly N (ZMod Q.prod)) (C (P.prod : ZMod Q.prod)) := by
    rw [AdjoinRoot.mk_C, map_natCast]
  rw [hP, ← map_mul]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.C_mul_monomial, mul_modDownScalar_eq_sub_bconvLift P Q hPQ,
    Polynomial.monomial_sub]

/-- If `c ∈ ℛ_{PQ}` vanishes modulo `P` (`proj_P(c) = 0`), then its `ModDown` rounding
remainder `modDownRemPoly N hN P Q c` vanishes identically. -/
theorem modDownRemPoly_eq_zero_of_projP_eq_zero {N : ℕ} (hN : 0 < N) {α m : ℕ}
    (P : RNSBasis α) (Q : RNSBasis m)
    (c : NegacyclicRing N (ZMod (P.prod * Q.prod)))
    (hP : negacyclicMap N (ZMod.castHom (dvd_mul_right P.prod Q.prod) (ZMod P.prod)) c = 0) :
    modDownRemPoly N hN P Q c = 0 := by
  unfold modDownRemPoly
  have hcoeff : ∀ i : ℕ,
      ZMod.castHom (dvd_mul_right P.prod Q.prod) (ZMod P.prod)
        ((AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (P.prod * Q.prod))) c).coeff i) =
      0 := by
    intro i
    have hmap := RNSBasis.modByMonicHom_negacyclicMap hN
      (ZMod.castHom (dvd_mul_right P.prod Q.prod) (ZMod P.prod)) c
    rw [hP, map_zero] at hmap
    have hc := congrArg (fun p : (ZMod P.prod)[X] ↦ p.coeff i) hmap.symm
    simpa [Polynomial.coeff_map] using hc
  have hbl0 : P.bconvLift (P.toResidues 0) = 0 := by
    unfold RNSBasis.bconvLift
    simp
  have hsum : (∑ i ∈ Finset.range N, Polynomial.monomial i
      ((P.bconvLift (P.toResidues
        (ZMod.castHom (dvd_mul_right P.prod Q.prod) (ZMod P.prod)
          ((AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod (P.prod * Q.prod))) c).coeff
            i))) : ZMod Q.prod))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hcoeff i, hbl0, Nat.cast_zero, Polynomial.monomial_zero_right]
  rw [hsum, map_zero]

/-- Exact `ModDown` cancellation on `P`-scaled polynomials `c ∈ ℛ_{PQ}` whose projection
modulo `P` vanishes (`modDownRemPoly = 0`): if `proj_Q(c) = P * x` and `modDownRemPoly c = 0`,
then `modDownPoly c = x` in `ℛ_Q`. -/
theorem modDownPoly_eq_of_proj {N : ℕ} (hN : 0 < N) {α m : ℕ}
    (P : RNSBasis α) (Q : RNSBasis m) (hPQ : Nat.Coprime P.prod Q.prod)
    (c : NegacyclicRing N (ZMod (P.prod * Q.prod))) (x : NegacyclicRing N (ZMod Q.prod))
    (hQ : negacyclicMap N (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod)) c =
      (P.prod : NegacyclicRing N (ZMod Q.prod)) * x)
    (hrem : modDownRemPoly N hN P Q c = 0) :
    modDownPoly N hN P Q c = x := by
  have hmul := mul_modDownPoly_eq_sub_rem N hN P Q hPQ c
  rw [hQ, hrem, sub_zero] at hmul
  have hunitZ : IsUnit (P.prod : ZMod Q.prod) :=
    (ZMod.isUnit_iff_coprime P.prod Q.prod).mpr hPQ
  have hunitR : IsUnit (P.prod : NegacyclicRing N (ZMod Q.prod)) := by
    have := hunitZ.map (AdjoinRoot.of (negacyclicPoly N (ZMod Q.prod)))
    simpa [map_natCast] using this
  exact hunitR.mul_left_cancel hmul

/-! ### Generalized Key-Switching Inner Product and Hoisting Commutation -/

/-- Inner product `⟨d, k⟩ = ∑ b, d_b * k_b` of a `β`-component digit decomposition with
a `β`-component key vector (Section II-A, line 153). -/
public def keyInnerProd {R : Type*} [CommRing R] {β : ℕ}
    (d k : Fin β → R) : R :=
  ∑ b : Fin β, d b * k b

/-- Formula lemma for `keyInnerProd`. -/
theorem keyInnerProd_eq {R : Type*} [CommRing R] {β : ℕ} (d k : Fin β → R) :
    keyInnerProd d k = ∑ b : Fin β, d b * k b := by
  unfold keyInnerProd; rfl

/-- Ring homomorphisms preserve `keyInnerProd`. -/
theorem map_keyInnerProd {R S : Type*} [CommRing R] [CommRing S] {β : ℕ}
    (f : R →+* S) (d k : Fin β → R) :
    f (keyInnerProd d k) = keyInnerProd (fun b ↦ f (d b)) (fun b ↦ f (k b)) := by
  unfold keyInnerProd
  simp only [map_sum, map_mul]

/-- Hoisted key `φ⁻¹(k)` obtained by pre-applying `φ⁻¹` to each component of `k`
(Section II-B, line 210; Algorithm 1 line 165; Algorithm 2 line 234). -/
public def hoistVec {R : Type*} [CommRing R] {β : ℕ}
    (φ : R ≃+* R) (k : Fin β → R) : Fin β → R :=
  fun b ↦ φ.symm (k b)

/-- Formula lemma for `hoistVec`. -/
@[simp]
theorem hoistVec_apply {R : Type*} [CommRing R] {β : ℕ}
    (φ : R ≃+* R) (k : Fin β → R) (b : Fin β) :
    hoistVec φ k b = φ.symm (k b) := by
  unfold hoistVec; rfl

/-- **Fundamental Hoisting Commutation Identity** (Section II-B, line 210):
for any ring automorphism `φ : R ≃+* R`, applying `φ` after the inner product with the
hoisted key `φ⁻¹(k)` equals the inner product of `φ(d)` with `k`:
`φ(⟨d, φ⁻¹(k)⟩) = ⟨φ(d), k⟩`. -/
theorem hoisting_commute {R : Type*} [CommRing R] {β : ℕ}
    (φ : R ≃+* R) (d k : Fin β → R) :
    φ (keyInnerProd d (hoistVec φ k)) = keyInnerProd (fun b ↦ φ (d b)) k := by
  unfold keyInnerProd hoistVec
  simp only [map_sum, map_mul, RingEquiv.apply_symm_apply]

/-- A ciphertext pair `(c_0, c_1) ∈ R^2` (Section I, line 98). -/
@[ext]
public structure Ciphertext (R : Type*) where
  /-- First ciphertext polynomial `c_0`. -/
  c0 : R
  /-- Second ciphertext polynomial `c_1`. -/
  c1 : R

/-- Plaintext-ciphertext multiplication `f × (c_0, c_1) = (f * c_0, f * c_1)`
(Section II-A, line 123). -/
public def Ciphertext.ptMul {R : Type*} [Mul R] (f : R) (ct : Ciphertext R) : Ciphertext R :=
  ⟨f * ct.c0, f * ct.c1⟩

@[simp]
theorem Ciphertext.ptMul_c0 {R : Type*} [Mul R] (f : R) (ct : Ciphertext R) :
    (ct.ptMul f).c0 = f * ct.c0 := by unfold ptMul; rfl

@[simp]
theorem Ciphertext.ptMul_c1 {R : Type*} [Mul R] (f : R) (ct : Ciphertext R) :
    (ct.ptMul f).c1 = f * ct.c1 := by unfold ptMul; rfl

/-- Ciphertext addition `(c_0, c_1) + (c'_0, c'_1)` componentwise. -/
public def Ciphertext.add {R : Type*} [Add R] (a b : Ciphertext R) : Ciphertext R :=
  ⟨a.c0 + b.c0, a.c1 + b.c1⟩

@[simp]
theorem Ciphertext.add_c0 {R : Type*} [Add R] (a b : Ciphertext R) :
    (a.add b).c0 = a.c0 + b.c0 := by unfold add; rfl

@[simp]
theorem Ciphertext.add_c1 {R : Type*} [Add R] (a b : Ciphertext R) :
    (a.add b).c1 = a.c1 + b.c1 := by unfold add; rfl

/-- Componentwise finite sum of ciphertexts. -/
public def Ciphertext.sum {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Ciphertext R) : Ciphertext R :=
  ⟨∑ i ∈ s, (f i).c0, ∑ i ∈ s, (f i).c1⟩

@[simp]
theorem Ciphertext.sum_c0 {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Ciphertext R) :
    (Ciphertext.sum s f).c0 = ∑ i ∈ s, (f i).c0 := by unfold sum; rfl

@[simp]
theorem Ciphertext.sum_c1 {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Ciphertext R) :
    (Ciphertext.sum s f).c1 = ∑ i ∈ s, (f i).c1 := by unfold sum; rfl

/-- Componentwise ring homomorphism image of a ciphertext. -/
public def Ciphertext.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ct : Ciphertext R) : Ciphertext S :=
  ⟨f ct.c0, f ct.c1⟩

@[simp]
theorem Ciphertext.map_c0 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ct : Ciphertext R) : (ct.map f).c0 = f ct.c0 := by unfold map; rfl

@[simp]
theorem Ciphertext.map_c1 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ct : Ciphertext R) : (ct.map f).c1 = f ct.c1 := by unfold map; rfl

/-- Phase/decryption inner product `c_0 + c_1 * s` under secret key `s`. -/
public def Ciphertext.decrypt {R : Type*} [CommRing R] (s : R) (ct : Ciphertext R) : R :=
  ct.c0 + ct.c1 * s

/-- Formula lemma for `Ciphertext.decrypt`. -/
theorem Ciphertext.decrypt_eq {R : Type*} [CommRing R] (s : R) (ct : Ciphertext R) :
    ct.decrypt s = ct.c0 + ct.c1 * s := by unfold decrypt; rfl

/-- Plaintext-ciphertext multiplication commutes with decryption:
`decrypt s (f × ct) = f * decrypt s ct`. -/
theorem Ciphertext.decrypt_ptMul {R : Type*} [CommRing R] (s f : R) (ct : Ciphertext R) :
    (ct.ptMul f).decrypt s = f * ct.decrypt s := by
  unfold ptMul decrypt
  ring

/-- Ciphertext addition commutes with decryption:
`decrypt s (a + b) = decrypt s a + decrypt s b`. -/
theorem Ciphertext.decrypt_add {R : Type*} [CommRing R] (s : R) (a b : Ciphertext R) :
    (a.add b).decrypt s = a.decrypt s + b.decrypt s := by
  unfold add decrypt
  ring

/-- Finite sum of ciphertexts commutes with decryption. -/
theorem Ciphertext.decrypt_sum {ι R : Type*} [CommRing R] (s : R) (t : Finset ι)
    (f : ι → Ciphertext R) :
    (Ciphertext.sum t f).decrypt s = ∑ i ∈ t, (f i).decrypt s := by
  unfold sum decrypt
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]

/-- Ciphertext ring-homomorphism map commutes with decryption. -/
theorem Ciphertext.decrypt_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : R) (ct : Ciphertext R) :
    (ct.map f).decrypt (f s) = f (ct.decrypt s) := by
  unfold map decrypt
  simp only [map_add, map_mul]

/-- A `β`-group switching key `(swk_{b,0}, swk_{b,1})` in `R^2` (Section II-A, line 149). -/
@[ext]
public structure SwitchKey (R : Type*) (β : ℕ) where
  /-- First switching-key component `swk_{b,0}`. -/
  swk0 : Fin β → R
  /-- Second switching-key component `swk_{b,1}`. -/
  swk1 : Fin β → R

/-- Componentwise ring-homomorphism image of a switching key. -/
public def SwitchKey.map {R S : Type*} [CommRing R] [CommRing S] {β : ℕ}
    (f : R →+* S) (swk : SwitchKey R β) : SwitchKey S β :=
  ⟨fun b ↦ f (swk.swk0 b), fun b ↦ f (swk.swk1 b)⟩

@[simp]
theorem SwitchKey.map_swk0 {R S : Type*} [CommRing R] [CommRing S] {β : ℕ}
    (f : R →+* S) (swk : SwitchKey R β) (b : Fin β) :
    (swk.map f).swk0 b = f (swk.swk0 b) := by unfold map; rfl

@[simp]
theorem SwitchKey.map_swk1 {R S : Type*} [CommRing R] [CommRing S] {β : ℕ}
    (f : R →+* S) (swk : SwitchKey R β) (b : Fin β) :
    (swk.map f).swk1 b = f (swk.swk1 b) := by unfold map; rfl

/-- Hoisted switching key `φ⁻¹(swk) = (φ⁻¹(swk_0), φ⁻¹(swk_1))` (Algorithms 1 & 2). -/
public def SwitchKey.hoist {R : Type*} [CommRing R] {β : ℕ}
    (φ : R ≃+* R) (swk : SwitchKey R β) : SwitchKey R β :=
  ⟨hoistVec φ swk.swk0, hoistVec φ swk.swk1⟩

@[simp]
theorem SwitchKey.hoist_swk0 {R : Type*} [CommRing R] {β : ℕ}
    (φ : R ≃+* R) (swk : SwitchKey R β) (b : Fin β) :
    (swk.hoist φ).swk0 b = φ.symm (swk.swk0 b) := by unfold hoist hoistVec; rfl

@[simp]
theorem SwitchKey.hoist_swk1 {R : Type*} [CommRing R] {β : ℕ}
    (φ : R ≃+* R) (swk : SwitchKey R β) (b : Fin β) :
    (swk.hoist φ).swk1 b = φ.symm (swk.swk1 b) := by unfold hoist hoistVec; rfl

/-- Hoisted rotation key-switching step at scale `P`:
given `(a_0, d)` and hoisted key `swk̃ = φ⁻¹(swk)`, computes
`(φ(a_0 + ⟨d, swk̃_0⟩), φ(⟨d, swk̃_1⟩))` (Algorithms 1 & 2 core step). -/
public def hoistedKeySwitch {R : Type*} [CommRing R] {β : ℕ}
    (φ : R ≃+* R) (a0 : R) (d : Fin β → R) (swkTilde : SwitchKey R β) : Ciphertext R :=
  ⟨φ (a0 + keyInnerProd d swkTilde.swk0), φ (keyInnerProd d swkTilde.swk1)⟩

@[simp]
theorem hoistedKeySwitch_c0 {R : Type*} [CommRing R] {β : ℕ}
    (φ : R ≃+* R) (a0 : R) (d : Fin β → R) (swkTilde : SwitchKey R β) :
    (hoistedKeySwitch φ a0 d swkTilde).c0 = φ (a0 + keyInnerProd d swkTilde.swk0) := by
  unfold hoistedKeySwitch; rfl

@[simp]
theorem hoistedKeySwitch_c1 {R : Type*} [CommRing R] {β : ℕ}
    (φ : R ≃+* R) (a0 : R) (d : Fin β → R) (swkTilde : SwitchKey R β) :
    (hoistedKeySwitch φ a0 d swkTilde).c1 = φ (keyInnerProd d swkTilde.swk1) := by
  unfold hoistedKeySwitch; rfl

/-- Ring homomorphisms commuting with `φ` commute with `hoistedKeySwitch`. -/
theorem map_hoistedKeySwitch {R S : Type*} [CommRing R] [CommRing S] {β : ℕ}
    (f : R →+* S) (φR : R ≃+* R) (φS : S ≃+* S)
    (hcomm : ∀ x, f (φR x) = φS (f x))
    (a0 : R) (d : Fin β → R) (swk : SwitchKey R β) :
    (hoistedKeySwitch φR a0 d (swk.hoist φR)).map f =
      hoistedKeySwitch φS (f a0) (fun b ↦ f (d b)) ((swk.map f).hoist φS) := by
  have hsymm : ∀ x, f (φR.symm x) = φS.symm (f x) := by
    intro x
    apply φS.injective
    rw [RingEquiv.apply_symm_apply, ← hcomm, RingEquiv.apply_symm_apply]
  apply Ciphertext.ext
  · simp only [Ciphertext.map_c0, hoistedKeySwitch_c0, hcomm, map_add, map_keyInnerProd]
    congr 2
    unfold keyInnerProd
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [SwitchKey.hoist_swk0, SwitchKey.map_swk0, hsymm]
  · simp only [Ciphertext.map_c1, hoistedKeySwitch_c1, hcomm, map_keyInnerProd]
    congr 1
    unfold keyInnerProd
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [SwitchKey.hoist_swk1, SwitchKey.map_swk1, hsymm]

/-- Exact decryption identity for a hoisted rotation key-switching step:
if the underlying switching key `swk` decrypts under `s` to `P * w_b * φ(s) + e_b`
and `∑ b, d_b * w_b = b_src`, then `hoistedKeySwitch φ a0 d (swk.hoist φ)` decrypts under `s`
to `φ(a0) + P * φ(b_src) * φ(s) + ⟨φ(d), e⟩`. -/
theorem hoistedKeySwitch_decrypt {R : Type*} [CommRing R] {β : ℕ}
    (φ : R ≃+* R) (s P a0 bSrc : R) (d w e : Fin β → R) (swk : SwitchKey R β)
    (hswk : ∀ b, swk.swk0 b + swk.swk1 b * s = P * w b * φ s + e b)
    (hdecomp : keyInnerProd d w = bSrc)
    (hw : ∀ b, φ (w b) = w b) :
    (hoistedKeySwitch φ a0 d (swk.hoist φ)).decrypt s =
      φ a0 + P * φ bSrc * φ s + keyInnerProd (fun b ↦ φ (d b)) e := by
  unfold hoistedKeySwitch Ciphertext.decrypt SwitchKey.hoist
  rw [map_add, hoisting_commute, hoisting_commute]
  have hsum : keyInnerProd (fun b ↦ φ (d b)) swk.swk0 +
      keyInnerProd (fun b ↦ φ (d b)) swk.swk1 * s =
      P * φ bSrc * φ s + keyInnerProd (fun b ↦ φ (d b)) e := by
    unfold keyInnerProd
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    have hstep : ∑ b : Fin β, (φ (d b) * swk.swk0 b + φ (d b) * swk.swk1 b * s) =
        ∑ b : Fin β, (φ (d b) * (P * w b * φ s) + φ (d b) * e b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      calc φ (d b) * swk.swk0 b + φ (d b) * swk.swk1 b * s
          = φ (d b) * (swk.swk0 b + swk.swk1 b * s) := by ring
        _ = φ (d b) * (P * w b * φ s + e b) := by rw [hswk b]
        _ = φ (d b) * (P * w b * φ s) + φ (d b) * e b := by ring
    rw [hstep, Finset.sum_add_distrib]
    congr 1
    have hre : ∑ b : Fin β, φ (d b) * (P * w b * φ s) =
        P * (∑ b : Fin β, φ (d b) * φ (w b)) * φ s := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hw b]
      ring
    rw [hre]
    have hphi : ∑ b : Fin β, φ (d b) * φ (w b) = φ bSrc := by
      rw [← hdecomp]
      unfold keyInnerProd
      simp only [map_sum, map_mul]
    rw [hphi]
  calc φ a0 + keyInnerProd (fun b ↦ φ (d b)) swk.swk0 +
        keyInnerProd (fun b ↦ φ (d b)) swk.swk1 * s
      = φ a0 + (keyInnerProd (fun b ↦ φ (d b)) swk.swk0 +
          keyInnerProd (fun b ↦ φ (d b)) swk.swk1 * s) := by ring
    _ = φ a0 + (P * φ bSrc * φ s + keyInnerProd (fun b ↦ φ (d b)) e) := by rw [hsum]
    _ = φ a0 + P * φ bSrc * φ s + keyInnerProd (fun b ↦ φ (d b)) e := by ring

end Papers.arxiv_2605_17222
