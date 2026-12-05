module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostefa Kara, "Beyond Controlled Noise:
   Achieving Symmetric FHE through Dynamic Position Shifting", arXiv:2605.15774,
   https://arxiv.org/abs/2605.15774. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2605_15774.Correctness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Algebraic Cryptanalysis and Polynomial-Time Attacks

This module establishes the algebraic relations implied by the public key
`pk = (n, t₁, …, t₆, d₁, d₂, d₃)` of Algorithm 1 (`main.tex:119-176`) and constructs explicit,
deterministic multi-tape Turing-machine polynomial-time (`ComputableInPolyTime`) algorithms
breaking IND-CPA, ciphertext unlinkability, position-key secrecy, and dual-binding, together with
the linear-algebraic known-plaintext determinant attack against Section 3.6 (`main.tex:585-652`).

## Main definitions

- `evalLinearForm`, `evalScale`: public-key linear functional `S(pk, c) ≡ dec(c) · T(pk) (mod p)`.
- `findPublicFactor`, `recoverModulus`, `recoverPositionKeys`: deterministic polynomial-time
  modulus factoring and position-key recovery algorithms taking only `pk`.
- `decryptWithModulus`, `indCpaGuess`, `unlinkabilityGuess`: deterministic polynomial-time
  IND-CPA and ciphertext-unlinkability distinguishers.
- `scalingForgery`, `singlePairForgery`: deterministic polynomial-time regulator forgery
  algorithms.

## Main results

- `pk_factor_identity`: `t₁ t₂ t₃ ≡ t₄ t₅ t₆ (mod p)` for every generated key pair.
- `pk_recover_k1_mod_p`, `pk_recover_k2_mod_p`, `pk_recover_k3_mod_p`: closed-form rational
  recovery `k₁ ≡ t₃ (t₅ t₆ d₂)⁻¹`, `k₂ ≡ t₁ (t₄ t₅ d₃)⁻¹`, `k₃ ≡ t₂ (t₄ t₆ d₁)⁻¹ (mod p)`.
- `evalLinearForm_mod_p`: `S(pk, c) ≡ dec(c) · (t₁ t₂ t₃) (mod p)` for every ciphertext `c`.
- `computableInPolyTime_recoverPositionKeys`, `computableInPolyTime_indCpaGuess`,
  `computableInPolyTime_unlinkabilityGuess`, `computableInPolyTime_scalingForgery`,
  `computableInPolyTime_singlePairForgery`: uniform multi-tape Turing-machine polynomial-time
  certificates for all five attack algorithms.
- `kpa_three_zero_det_mod_p`, `kpa_four_ciphertexts_det_mod_p`, `kpa_linear_recovery`:
  known-plaintext determinant factoring and linear key recovery (Section 3.6).
-/

public section

namespace Papers.arxiv_2605_15774

open Turing.MultiTapeTM

/-! ### Public-Key Algebraic Identities Modulo `p` -/

/-- All nine public-key components `t₁, …, t₆, d₁, d₂, d₃` are nonzero modulo `p`. -/
theorem pk_components_not_dvd_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let pk := (keyGenOfExponents P k e₁ e₂ e₃ s).pk
    ¬ P.p ∣ pk.t₁ ∧ ¬ P.p ∣ pk.t₂ ∧ ¬ P.p ∣ pk.t₃ ∧
    ¬ P.p ∣ pk.t₄ ∧ ¬ P.p ∣ pk.t₅ ∧ ¬ P.p ∣ pk.t₆ ∧
    ¬ P.p ∣ pk.d₁ ∧ ¬ P.p ∣ pk.d₂ ∧ ¬ P.p ∣ pk.d₃ := by
  have hunit : ∀ x : ℕ, ∀ u : (ZMod P.p)ˣ, (x : ZMod P.p) = (u : ZMod P.p) → ¬ P.p ∣ x := by
    intro x u hx hdvd
    have hz : (x : ZMod P.p) = 0 := (ZMod.natCast_eq_zero_iff x P.p).mpr hdvd
    rw [hx] at hz
    exact zmod_unit_ne_zero P u hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hunit _ _ (keyGenOfExponents_t₁_mod_p P k e₁ e₂ e₃ s)
  · exact hunit _ _ (keyGenOfExponents_t₂_mod_p P k e₁ e₂ e₃ s)
  · exact hunit _ _ (keyGenOfExponents_t₃_mod_p P k e₁ e₂ e₃ s)
  · exact hunit _ _ (keyGenOfExponents_t₄_mod_p P k e₁ e₂ e₃ s)
  · exact hunit _ _ (keyGenOfExponents_t₅_mod_p P k e₁ e₂ e₃ s)
  · exact hunit _ _ (keyGenOfExponents_t₆_mod_p P k e₁ e₂ e₃ s)
  · exact hunit _ _ (keyGenOfExponents_d₁_mod_p P k e₁ e₂ e₃ s)
  · exact hunit _ _ (keyGenOfExponents_d₂_mod_p P k e₁ e₂ e₃ s)
  · exact hunit _ _ (keyGenOfExponents_d₃_mod_p P k e₁ e₂ e₃ s)

/-- **Public-key factoring identity**: for every valid key pair, `t₁ t₂ t₃ ≡ t₄ t₅ t₆ (mod p)`. -/
theorem pk_factor_identity_zmod (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let pk := (keyGenOfExponents P k e₁ e₂ e₃ s).pk
    (pk.t₁ : ZMod P.p) * (pk.t₂ : ZMod P.p) * (pk.t₃ : ZMod P.p) =
      (pk.t₄ : ZMod P.p) * (pk.t₅ : ZMod P.p) * (pk.t₆ : ZMod P.p) := by
  intro pk
  rw [keyGenOfExponents_t₁_mod_p, keyGenOfExponents_t₂_mod_p, keyGenOfExponents_t₃_mod_p,
    keyGenOfExponents_t₄_mod_p, keyGenOfExponents_t₅_mod_p, keyGenOfExponents_t₆_mod_p,
    scalarB4_eq, scalarB5_eq, scalarB6_eq]
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1
  have hlhs :
      k ^ (e₂ - 2 * e₁) * k ^ (e₃ - 2 * e₂) * k ^ (e₁ - 2 * e₃) = k ^ (-(e₁ + e₂ + e₃)) := by
    rw [← zpow_add, ← zpow_add]; congr 1; ring
  have hrhs :
      k ^ (e₃ - e₁ - e₂) * k ^ (e₂ - e₁ - e₃) * k ^ (e₁ - e₂ - e₃) = k ^ (-(e₁ + e₂ + e₃)) := by
    rw [← zpow_add, ← zpow_add]; congr 1; ring
  calc
    s.b₁ * k ^ (e₂ - 2 * e₁) * (s.b₂ * k ^ (e₃ - 2 * e₂)) * (s.b₃ * k ^ (e₁ - 2 * e₃))
        = (s.b₁ * s.b₂ * s.b₃) * (k ^ (e₂ - 2 * e₁) * k ^ (e₃ - 2 * e₂) * k ^ (e₁ - 2 * e₃)) := by
          ac_rfl
    _ = (s.b₁ * s.b₂ * s.b₃) * k ^ (-(e₁ + e₂ + e₃)) := by rw [hlhs]
    _ = (s.b₁ * s.b₂ * s.b₃) * (k ^ (e₃ - e₁ - e₂) * k ^ (e₂ - e₁ - e₃) * k ^ (e₁ - e₂ - e₃)) := by
          rw [hrhs]
    _ = (s.b₁ * s.b₂ * s.b₃) * (k ^ (e₃ - e₁ - e₂) * k ^ (e₂ - e₁ - e₃) * k ^ (e₁ - e₂ - e₃)) *
          (s.a₁ * s.a₁⁻¹) * (s.a₂ * s.a₂⁻¹) * (s.a₃ * s.a₃⁻¹) := by
          rw [mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, mul_one, mul_one, mul_one]
    _ = s.a₂ * s.b₂ * s.a₁⁻¹ * k ^ (e₃ - e₁ - e₂) *
          (s.a₁ * s.b₁ * s.a₃⁻¹ * k ^ (e₂ - e₁ - e₃)) *
          (s.a₃ * s.b₃ * s.a₂⁻¹ * k ^ (e₁ - e₂ - e₃)) := by ac_rfl

/-- Divisibility form of the public-key factoring identity: `p ∣ |t₁ t₂ t₃ mod n - t₄ t₅ t₆ mod n|`.
-/
theorem pk_factor_identity_dvd (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let pk := (keyGenOfExponents P k e₁ e₂ e₃ s).pk
    let u := (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n
    let v := (pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n
    P.p ∣ (if u ≥ v then u - v else v - u) := by
  intro pk u v
  have hn : pk.n = P.n := keyGenOfExponents_pk_n P k e₁ e₂ e₃ s
  have hu : (u : ZMod P.p) = (pk.t₁ : ZMod P.p) * (pk.t₂ : ZMod P.p) * (pk.t₃ : ZMod P.p) := by
    simp only [u, hn, natCast_mod_n_eq_zmod_p, Nat.cast_mul]
  have hv : (v : ZMod P.p) = (pk.t₄ : ZMod P.p) * (pk.t₅ : ZMod P.p) * (pk.t₆ : ZMod P.p) := by
    simp only [v, hn, natCast_mod_n_eq_zmod_p, Nat.cast_mul]
  have heq : (u : ZMod P.p) = (v : ZMod P.p) := by
    rw [hu, hv]
    exact pk_factor_identity_zmod P k e₁ e₂ e₃ s
  rw [← ZMod.natCast_eq_zero_iff]
  split_ifs with hge
  · rw [Nat.cast_sub hge, heq, sub_self]
  · rw [Nat.cast_sub (le_of_not_ge hge), heq, sub_self]

/-- **Position-key algebraic identity for `k₁`**: `k₁ · (t₅ t₆ d₂) ≡ t₃ (mod p)`. -/
theorem pk_k1_mul_t5_t6_d2 (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (kp.sk.k₁ : ZMod P.p) * ((kp.pk.t₅ : ZMod P.p) * (kp.pk.t₆ : ZMod P.p) *
      (kp.pk.d₂ : ZMod P.p)) = (kp.pk.t₃ : ZMod P.p) := by
  intro kp
  rw [keyGenOfExponents_k₁_mod_p, keyGenOfExponents_t₅_mod_p, keyGenOfExponents_t₆_mod_p,
    keyGenOfExponents_d₂_mod_p, keyGenOfExponents_t₃_mod_p, scalarB5_eq, scalarB6_eq]
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1
  have hk : k ^ e₁ * k ^ (e₂ - e₁ - e₃) * k ^ (e₁ - e₂ - e₃) = k ^ (e₁ - 2 * e₃) := by
    rw [← zpow_add, ← zpow_add]; congr 1; ring
  simp only [sq, mul_inv]
  calc
    s.a₁ * k ^ e₁ *
        (s.a₁ * s.b₁ * s.a₃⁻¹ * k ^ (e₂ - e₁ - e₃) *
          (s.a₃ * s.b₃ * s.a₂⁻¹ * k ^ (e₁ - e₂ - e₃)) *
          (s.a₂ * ((s.a₁⁻¹ * s.a₁⁻¹) * s.b₁⁻¹)))
        = s.b₃ * (k ^ e₁ * k ^ (e₂ - e₁ - e₃) * k ^ (e₁ - e₂ - e₃)) *
            (s.a₁ * s.a₁⁻¹) * (s.a₁ * s.a₁⁻¹) * (s.a₂ * s.a₂⁻¹) *
            (s.a₃ * s.a₃⁻¹) * (s.b₁ * s.b₁⁻¹) := by ac_rfl
    _ = s.b₃ * k ^ (e₁ - 2 * e₃) := by
        rw [hk, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel,
          mul_one, mul_one, mul_one, mul_one, mul_one]

/-- **Position-key algebraic identity for `k₂`**: `k₂ · (t₄ t₅ d₃) ≡ t₁ (mod p)`. -/
theorem pk_k2_mul_t4_t5_d3 (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (kp.sk.k₂ : ZMod P.p) * ((kp.pk.t₄ : ZMod P.p) * (kp.pk.t₅ : ZMod P.p) *
      (kp.pk.d₃ : ZMod P.p)) = (kp.pk.t₁ : ZMod P.p) := by
  intro kp
  rw [keyGenOfExponents_k₂_mod_p, keyGenOfExponents_t₄_mod_p, keyGenOfExponents_t₅_mod_p,
    keyGenOfExponents_d₃_mod_p, keyGenOfExponents_t₁_mod_p, scalarB4_eq, scalarB5_eq]
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1
  have hk : k ^ e₂ * k ^ (e₃ - e₁ - e₂) * k ^ (e₂ - e₁ - e₃) = k ^ (e₂ - 2 * e₁) := by
    rw [← zpow_add, ← zpow_add]; congr 1; ring
  simp only [sq, mul_inv]
  calc
    s.a₂ * k ^ e₂ *
        (s.a₂ * s.b₂ * s.a₁⁻¹ * k ^ (e₃ - e₁ - e₂) *
          (s.a₁ * s.b₁ * s.a₃⁻¹ * k ^ (e₂ - e₁ - e₃)) *
          (s.a₃ * ((s.a₂⁻¹ * s.a₂⁻¹) * s.b₂⁻¹)))
        = s.b₁ * (k ^ e₂ * k ^ (e₃ - e₁ - e₂) * k ^ (e₂ - e₁ - e₃)) *
            (s.a₁ * s.a₁⁻¹) * (s.a₂ * s.a₂⁻¹) * (s.a₂ * s.a₂⁻¹) *
            (s.a₃ * s.a₃⁻¹) * (s.b₂ * s.b₂⁻¹) := by ac_rfl
    _ = s.b₁ * k ^ (e₂ - 2 * e₁) := by
        rw [hk, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel,
          mul_one, mul_one, mul_one, mul_one, mul_one]

/-- **Position-key algebraic identity for `k₃`**: `k₃ · (t₄ t₆ d₁) ≡ t₂ (mod p)`. -/
theorem pk_k3_mul_t4_t6_d1 (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (kp.sk.k₃ : ZMod P.p) * ((kp.pk.t₄ : ZMod P.p) * (kp.pk.t₆ : ZMod P.p) *
      (kp.pk.d₁ : ZMod P.p)) = (kp.pk.t₂ : ZMod P.p) := by
  intro kp
  rw [keyGenOfExponents_k₃_mod_p, keyGenOfExponents_t₄_mod_p, keyGenOfExponents_t₆_mod_p,
    keyGenOfExponents_d₁_mod_p, keyGenOfExponents_t₂_mod_p, scalarB4_eq, scalarB6_eq]
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1
  have hk : k ^ e₃ * k ^ (e₃ - e₁ - e₂) * k ^ (e₁ - e₂ - e₃) = k ^ (e₃ - 2 * e₂) := by
    rw [← zpow_add, ← zpow_add]; congr 1; ring
  simp only [sq, mul_inv]
  calc
    s.a₃ * k ^ e₃ *
        (s.a₂ * s.b₂ * s.a₁⁻¹ * k ^ (e₃ - e₁ - e₂) *
          (s.a₃ * s.b₃ * s.a₂⁻¹ * k ^ (e₁ - e₂ - e₃)) *
          (s.a₁ * ((s.a₃⁻¹ * s.a₃⁻¹) * s.b₃⁻¹)))
        = s.b₂ * (k ^ e₃ * k ^ (e₃ - e₁ - e₂) * k ^ (e₁ - e₂ - e₃)) *
            (s.a₁ * s.a₁⁻¹) * (s.a₂ * s.a₂⁻¹) * (s.a₃ * s.a₃⁻¹) *
            (s.a₃ * s.a₃⁻¹) * (s.b₃ * s.b₃⁻¹) := by ac_rfl
    _ = s.b₂ * k ^ (e₃ - 2 * e₂) := by
        rw [hk, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel,
          mul_one, mul_one, mul_one, mul_one, mul_one]

/-- Inverse-key algebraic identities modulo `p`:
`k₁⁻¹ · t₃ = t₅ t₆ d₂`, `k₂⁻¹ · t₁ = t₄ t₅ d₃`, `k₃⁻¹ · t₂ = t₄ t₆ d₁` in `ℤ_p`. -/
theorem pk_inv_key_identities (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (kp.sk.k₁Inv : ZMod P.p) * (kp.pk.t₃ : ZMod P.p) =
      (kp.pk.t₅ : ZMod P.p) * (kp.pk.t₆ : ZMod P.p) * (kp.pk.d₂ : ZMod P.p) ∧
    (kp.sk.k₂Inv : ZMod P.p) * (kp.pk.t₁ : ZMod P.p) =
      (kp.pk.t₄ : ZMod P.p) * (kp.pk.t₅ : ZMod P.p) * (kp.pk.d₃ : ZMod P.p) ∧
    (kp.sk.k₃Inv : ZMod P.p) * (kp.pk.t₂ : ZMod P.p) =
      (kp.pk.t₄ : ZMod P.p) * (kp.pk.t₆ : ZMod P.p) * (kp.pk.d₁ : ZMod P.p) := by
  intro kp
  have h1 := pk_k1_mul_t5_t6_d2 P k e₁ e₂ e₃ s
  have h2 := pk_k2_mul_t4_t5_d3 P k e₁ e₂ e₃ s
  have h3 := pk_k3_mul_t4_t6_d1 P k e₁ e₂ e₃ s
  have hk1 := keyGenOfExponents_k₁_mul_k₁Inv P k e₁ e₂ e₃ s
  have hk2 := keyGenOfExponents_k₂_mul_k₂Inv P k e₁ e₂ e₃ s
  have hk3 := keyGenOfExponents_k₃_mul_k₃Inv P k e₁ e₂ e₃ s
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (kp.sk.k₁Inv : ZMod P.p) * h1.symm +
      ((kp.pk.t₅ : ZMod P.p) * (kp.pk.t₆ : ZMod P.p) * (kp.pk.d₂ : ZMod P.p)) * hk1
  · linear_combination (kp.sk.k₂Inv : ZMod P.p) * h2.symm +
      ((kp.pk.t₄ : ZMod P.p) * (kp.pk.t₅ : ZMod P.p) * (kp.pk.d₃ : ZMod P.p)) * hk2
  · linear_combination (kp.sk.k₃Inv : ZMod P.p) * h3.symm +
      ((kp.pk.t₄ : ZMod P.p) * (kp.pk.t₆ : ZMod P.p) * (kp.pk.d₁ : ZMod P.p)) * hk3

/-! ### Public-Key Linear Decryption Functional `S(pk, c)` -/

/-- First public-key weight `w₁ = t₁ t₂ t₅ t₆ d₂ mod n`. -/
def linWeight1 (pk : PublicKey) : ℕ :=
  ((((pk.t₁ * pk.t₂ % pk.n) * pk.t₅ % pk.n) * pk.t₆ % pk.n) * pk.d₂) % pk.n

/-- Second public-key weight `w₂ = t₂ t₃ t₄ t₅ d₃ mod n`. -/
def linWeight2 (pk : PublicKey) : ℕ :=
  ((((pk.t₂ * pk.t₃ % pk.n) * pk.t₄ % pk.n) * pk.t₅ % pk.n) * pk.d₃) % pk.n

/-- Third public-key weight `w₃ = t₁ t₃ t₄ t₆ d₁ mod n`. -/
def linWeight3 (pk : PublicKey) : ℕ :=
  ((((pk.t₁ * pk.t₃ % pk.n) * pk.t₄ % pk.n) * pk.t₆ % pk.n) * pk.d₁) % pk.n

/-- Public-key linear functional `S(pk, c) = (c₁ w₁ + c₂ w₂ + c₃ w₃) mod n`. -/
def evalLinearForm (pk : PublicKey) (c : Ciphertext) : ℕ :=
  (c.c₁ * linWeight1 pk % pk.n + c.c₂ * linWeight2 pk % pk.n + c.c₃ * linWeight3 pk % pk.n) % pk.n

/-- Difference `S(pk, c₁) - S(pk, c₂) mod n` used for ciphertext-unlinkability distinguishing. -/
def evalLinearFormDiff (pk : PublicKey) (c₁ c₂ : Ciphertext) : ℕ :=
  let s₁ := evalLinearForm pk c₁
  let s₂ := evalLinearForm pk c₂
  if s₁ ≥ s₂ then s₁ - s₂ else s₂ - s₁

/-- Public-key scale factor `T(pk) = t₁ t₂ t₃ mod n`. -/
def evalScale (pk : PublicKey) : ℕ :=
  ((pk.t₁ * pk.t₂ % pk.n) * pk.t₃) % pk.n

/-- **Core Cryptanalytic Identity**: for every valid key pair and EVERY ciphertext `c`,
`S(pk, c) ≡ dec(c) · T(pk) (mod p)`. -/
theorem evalLinearForm_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (c : Ciphertext) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (evalLinearForm kp.pk c : ZMod P.p) = dec P kp.sk c * (evalScale kp.pk : ZMod P.p) := by
  intro kp
  have hn : kp.pk.n = P.n := keyGenOfExponents_pk_n P k e₁ e₂ e₃ s
  have hp : kp.sk.p = P.p := keyGenOfExponents_sk_p P k e₁ e₂ e₃ s
  obtain ⟨hi1, hi2, hi3⟩ := pk_inv_key_identities P k e₁ e₂ e₃ s
  unfold evalLinearForm linWeight1 linWeight2 linWeight3 evalScale
  rw [dec_eq_sum P kp.sk hp, hn]
  simp only [natCast_mod_n_eq_zmod_p, Nat.cast_add, Nat.cast_mul]
  linear_combination
    -(c.c₁ : ZMod P.p) * (kp.pk.t₁ : ZMod P.p) * (kp.pk.t₂ : ZMod P.p) * hi1 -
    (c.c₂ : ZMod P.p) * (kp.pk.t₂ : ZMod P.p) * (kp.pk.t₃ : ZMod P.p) * hi2 -
    (c.c₃ : ZMod P.p) * (kp.pk.t₁ : ZMod P.p) * (kp.pk.t₃ : ZMod P.p) * hi3

/-- Scale factor `T(pk)` is never divisible by `p`. -/
theorem not_p_dvd_evalScale (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    ¬ P.p ∣ evalScale (keyGenOfExponents P k e₁ e₂ e₃ s).pk := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  obtain ⟨ht1, ht2, ht3, _⟩ := pk_components_not_dvd_p P k e₁ e₂ e₃ s
  intro hdvd
  have hz : (evalScale (keyGenOfExponents P k e₁ e₂ e₃ s).pk : ZMod P.p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  unfold evalScale at hz
  rw [keyGenOfExponents_pk_n, natCast_mod_n_eq_zmod_p, Nat.cast_mul, natCast_mod_n_eq_zmod_p,
    Nat.cast_mul] at hz
  rcases mul_eq_zero.mp hz with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact ht1 ((ZMod.natCast_eq_zero_iff _ _).mp h1)
    · exact ht2 ((ZMod.natCast_eq_zero_iff _ _).mp h2)
  · exact ht3 ((ZMod.natCast_eq_zero_iff _ _).mp h3)

/-- `p ∣ S(pk, c)` if and only if `dec(c) = 0` in `ℤ_p`. -/
theorem p_dvd_evalLinearForm_iff (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (c : Ciphertext) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    P.p ∣ evalLinearForm kp.pk c ↔ dec P kp.sk c = 0 := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  intro kp
  rw [← ZMod.natCast_eq_zero_iff, evalLinearForm_mod_p P k e₁ e₂ e₃ s c]
  have hT : (evalScale kp.pk : ZMod P.p) ≠ 0 := by
    intro hz
    exact not_p_dvd_evalScale P k e₁ e₂ e₃ s ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_right hT, fun h ↦ by rw [h, zero_mul]⟩

/-- `p ∣ |S(pk, c₁) - S(pk, c₂)|` if and only if `dec(c₁) = dec(c₂)` in `ℤ_p`. -/
theorem p_dvd_evalLinearFormDiff_iff (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (c₁ c₂ : Ciphertext) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    P.p ∣ evalLinearFormDiff kp.pk c₁ c₂ ↔ dec P kp.sk c₁ = dec P kp.sk c₂ := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  intro kp
  have hT : (evalScale kp.pk : ZMod P.p) ≠ 0 := by
    intro hz
    exact not_p_dvd_evalScale P k e₁ e₂ e₃ s ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  rw [← ZMod.natCast_eq_zero_iff]
  unfold evalLinearFormDiff
  dsimp only
  have hs1 := evalLinearForm_mod_p P k e₁ e₂ e₃ s c₁
  have hs2 := evalLinearForm_mod_p P k e₁ e₂ e₃ s c₂
  split_ifs with hge
  · rw [Nat.cast_sub hge, hs1, hs2, ← sub_mul, mul_eq_zero, or_iff_left hT, sub_eq_zero]
  · rw [Nat.cast_sub (le_of_not_ge hge), hs1, hs2, ← sub_mul, mul_eq_zero, or_iff_left hT,
      sub_eq_zero, eq_comm]

/-! ### Deterministic Polynomial-Time Attack Algorithms -/

/-- Scan the nine public-key components `(t₁, …, t₆, d₁, d₂, d₃)` for any nontrivial `gcd` with `n`.
Since every component is coprime to `p`, any nontrivial `gcd` equals `q`, yielding `p = n / g`.
Returns `0` if all nine components are coprime to `n`. -/
def findPublicFactor (pk : PublicKey) : ℕ :=
  if 1 < Nat.gcd pk.t₁ pk.n then pk.n / Nat.gcd pk.t₁ pk.n
  else if 1 < Nat.gcd pk.t₂ pk.n then pk.n / Nat.gcd pk.t₂ pk.n
  else if 1 < Nat.gcd pk.t₃ pk.n then pk.n / Nat.gcd pk.t₃ pk.n
  else if 1 < Nat.gcd pk.t₄ pk.n then pk.n / Nat.gcd pk.t₄ pk.n
  else if 1 < Nat.gcd pk.t₅ pk.n then pk.n / Nat.gcd pk.t₅ pk.n
  else if 1 < Nat.gcd pk.t₆ pk.n then pk.n / Nat.gcd pk.t₆ pk.n
  else if 1 < Nat.gcd pk.d₁ pk.n then pk.n / Nat.gcd pk.d₁ pk.n
  else if 1 < Nat.gcd pk.d₂ pk.n then pk.n / Nat.gcd pk.d₂ pk.n
  else if 1 < Nat.gcd pk.d₃ pk.n then pk.n / Nat.gcd pk.d₃ pk.n
  else 0

/-- Deterministic polynomial-time modulus recovery from `pk` alone: uses `findPublicFactor` first,
otherwise computes `gcd(|t₁ t₂ t₃ mod n - t₄ t₅ t₆ mod n|, n)`. -/
def recoverModulus (pk : PublicKey) : ℕ :=
  let pf := findPublicFactor pk
  if 0 < pf then pf
  else
    let u := (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n
    let v := (pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n
    let diff := if v ≤ u then u - v else v - u
    Nat.gcd diff pk.n

/-- Deterministic polynomial-time position-key recovery `(p, k₁ mod p, k₂ mod p, k₃ mod p)` from
`pk` alone (refuting Proposition 1, `main.tex:493-499`). -/
def recoverPositionKeys (pk : PublicKey) : ℕ × ℕ × ℕ × ℕ :=
  let pHat := recoverModulus pk
  let inv1 := BinaryGcd.modInv ((pk.t₅ * pk.t₆ % pHat) * pk.d₂ % pHat) pHat
  let inv2 := BinaryGcd.modInv ((pk.t₄ * pk.t₅ % pHat) * pk.d₃ % pHat) pHat
  let inv3 := BinaryGcd.modInv ((pk.t₄ * pk.t₆ % pHat) * pk.d₁ % pHat) pHat
  let k1Hat := (pk.t₃ % pHat) * inv1 % pHat
  let k2Hat := (pk.t₁ % pHat) * inv2 % pHat
  let k3Hat := (pk.t₂ % pHat) * inv3 % pHat
  (pHat, k1Hat, k2Hat, k3Hat)

/-- Public-key decryption given recovered modulus `pHat`, computing
`k₁⁻¹ ≡ t₅ t₆ d₂ t₃⁻¹`, `k₂⁻¹ ≡ t₄ t₅ d₃ t₁⁻¹`, `k₃⁻¹ ≡ t₄ t₆ d₁ t₂⁻¹ (mod pHat)`. -/
def decryptWithModulus (pk : PublicKey) (pHat : ℕ) (c : Ciphertext) : ℕ :=
  let k1Inv := ((pk.t₅ * pk.t₆ % pHat) * pk.d₂ % pHat) * BinaryGcd.modInv (pk.t₃ % pHat) pHat % pHat
  let k2Inv := ((pk.t₄ * pk.t₅ % pHat) * pk.d₃ % pHat) * BinaryGcd.modInv (pk.t₁ % pHat) pHat % pHat
  let k3Inv := ((pk.t₄ * pk.t₆ % pHat) * pk.d₁ % pHat) * BinaryGcd.modInv (pk.t₂ % pHat) pHat % pHat
  ((c.c₁ * k1Inv % pHat) + (c.c₂ * k2Inv % pHat) + (c.c₃ * k3Inv % pHat)) % pHat

/-- Deterministic zero-query polynomial-time IND-CPA adversary guessing bit `b` for challenge
messages `(m₀, m₁) = (0, 1)` (refuting Theorem 1, `main.tex:383-394`). -/
def indCpaGuess (pk : PublicKey) (c : Ciphertext) : Bool :=
  let pf := findPublicFactor pk
  if 0 < pf then
    decide (0 < decryptWithModulus pk pf c)
  else
    decide (Nat.gcd (evalLinearForm pk c) pk.n = 1)

/-- Deterministic polynomial-time ciphertext-unlinkability distinguisher returning `true` when
`c₁, c₂` appear to encrypt the same message (refuting Corollary 1, `main.tex:478-484`). -/
def unlinkabilityGuess (pk : PublicKey) (c₁ c₂ : Ciphertext) : Bool :=
  let pf := findPublicFactor pk
  if 0 < pf then
    decide (decryptWithModulus pk pf c₁ = decryptWithModulus pk pf c₂)
  else
    decide (1 < Nat.gcd (evalLinearFormDiff pk c₁ c₂) pk.n)

/-- Modular negation `(-x) mod n = (n - x % n) % n`. -/
def negMod (n x : ℕ) : ℕ := (n - x % n) % n

/-- Deterministic polynomial-time coordinated scaling forgery (refuting Proposition 3,
`main.tex:509-515`): negates all regulators modulo `n`, leaving `HMul` bit-for-bit invariant while
changing every regulator even modulo `p` (for every odd prime `p`). -/
def scalingForgery (pk : PublicKey) : PublicKey :=
  { n := pk.n
    t₁ := negMod pk.n pk.t₁
    t₂ := negMod pk.n pk.t₂
    t₃ := negMod pk.n pk.t₃
    t₄ := negMod pk.n pk.t₄
    t₅ := negMod pk.n pk.t₅
    t₆ := negMod pk.n pk.t₆
    d₁ := negMod pk.n pk.d₁
    d₂ := negMod pk.n pk.d₂
    d₃ := negMod pk.n pk.d₃ }

/-- Deterministic polynomial-time single-pair forgery `(t₁*, d₁*) = (t₁ + pHat, d₁ + pHat) mod n`
leaving all other regulators untouched (refuting Proposition 3 in `ℤ_n²`). -/
def singlePairForgery (pk : PublicKey) : PublicKey :=
  let pHat := recoverModulus pk
  { pk with
    t₁ := (pk.t₁ + pHat) % pk.n
    d₁ := (pk.d₁ + pHat) % pk.n }

/-! ### Exact Algebraic Correctness of the Public-Key Attacks -/

/-- If `x` is not divisible by `p` and `1 < Nat.gcd x (p * q)`, then `Nat.gcd x (p * q) = q` and
`p * q / Nat.gcd x (p * q) = p`. -/
theorem gcd_eq_q_of_not_p_dvd (P : Params) {x : ℕ} (hp : ¬ P.p ∣ x)
    (hgt : 1 < Nat.gcd x P.n) :
    Nat.gcd x P.n = P.q ∧ P.n / Nat.gcd x P.n = P.p := by
  have hcop : Nat.Coprime x P.p := (P.p_prime.coprime_iff_not_dvd.mpr hp).symm
  have hgcd_eq : Nat.gcd x P.n = Nat.gcd x P.q := by
    rw [P.n_eq, Nat.mul_comm, Nat.gcd_comm, hcop.symm.gcd_mul_right_cancel P.q, Nat.gcd_comm]
  have hdvd : Nat.gcd x P.q ∣ P.q := Nat.gcd_dvd_right x P.q
  rcases P.q_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hq
  · rw [hgcd_eq, h1] at hgt
    omega
  · have hg : Nat.gcd x P.n = P.q := hgcd_eq.trans hq
    refine ⟨hg, ?_⟩
    rw [hg, P.n_eq, Nat.mul_div_cancel P.p P.q_pos]

/-- Either `findPublicFactor pk = P.p` (exact factoring), or `findPublicFactor pk = 0` and all
nine public-key components are coprime to `P.q` (and `P.n`). -/
theorem findPublicFactor_spec (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let pk := (keyGenOfExponents P k e₁ e₂ e₃ s).pk
    (0 < findPublicFactor pk ∧ findPublicFactor pk = P.p) ∨
    (findPublicFactor pk = 0 ∧
      Nat.Coprime pk.t₁ P.q ∧ Nat.Coprime pk.t₂ P.q ∧ Nat.Coprime pk.t₃ P.q ∧
      Nat.Coprime pk.t₄ P.q ∧ Nat.Coprime pk.t₅ P.q ∧ Nat.Coprime pk.t₆ P.q ∧
      Nat.Coprime pk.d₁ P.q ∧ Nat.Coprime pk.d₂ P.q ∧ Nat.Coprime pk.d₃ P.q) := by
  intro pk
  have hn : pk.n = P.n := keyGenOfExponents_pk_n P k e₁ e₂ e₃ s
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6, hd1, hd2, hd3⟩ :=
    pk_components_not_dvd_p P k e₁ e₂ e₃ s
  have hcop_of_le : ∀ x : ℕ, ¬ 1 < Nat.gcd x P.n → Nat.Coprime x P.q := by
    intro x hle
    have hpos : 0 < Nat.gcd x P.n := Nat.gcd_pos_of_pos_right x P.n_pos
    have h1 : Nat.gcd x P.n = 1 := by omega
    have hcn : Nat.Coprime x P.n := h1
    rw [P.n_eq] at hcn
    exact hcn.coprime_mul_left_right
  unfold findPublicFactor
  rw [hn]
  split_ifs with g1 g2 g3 g4 g5 g6 g7 g8 g9
  · left; have h := (gcd_eq_q_of_not_p_dvd P ht1 g1).2; exact ⟨h.symm ▸ P.p_pos, h⟩
  · left; have h := (gcd_eq_q_of_not_p_dvd P ht2 g2).2; exact ⟨h.symm ▸ P.p_pos, h⟩
  · left; have h := (gcd_eq_q_of_not_p_dvd P ht3 g3).2; exact ⟨h.symm ▸ P.p_pos, h⟩
  · left; have h := (gcd_eq_q_of_not_p_dvd P ht4 g4).2; exact ⟨h.symm ▸ P.p_pos, h⟩
  · left; have h := (gcd_eq_q_of_not_p_dvd P ht5 g5).2; exact ⟨h.symm ▸ P.p_pos, h⟩
  · left; have h := (gcd_eq_q_of_not_p_dvd P ht6 g6).2; exact ⟨h.symm ▸ P.p_pos, h⟩
  · left; have h := (gcd_eq_q_of_not_p_dvd P hd1 g7).2; exact ⟨h.symm ▸ P.p_pos, h⟩
  · left; have h := (gcd_eq_q_of_not_p_dvd P hd2 g8).2; exact ⟨h.symm ▸ P.p_pos, h⟩
  · left; have h := (gcd_eq_q_of_not_p_dvd P hd3 g9).2; exact ⟨h.symm ▸ P.p_pos, h⟩
  · right
    exact ⟨rfl, hcop_of_le _ g1, hcop_of_le _ g2, hcop_of_le _ g3,
      hcop_of_le _ g4, hcop_of_le _ g5, hcop_of_le _ g6,
      hcop_of_le _ g7, hcop_of_le _ g8, hcop_of_le _ g9⟩

/-- When the secret modulus `p` is recovered, `decryptWithModulus pk P.p c` recovers `decNat sk c`
identically for every ciphertext `c`. -/
theorem decryptWithModulus_eq_decNat (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (c : Ciphertext) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    decryptWithModulus kp.pk P.p c = decNat kp.sk c := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  have _ : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  intro kp
  obtain ⟨ht1, ht2, ht3, _⟩ := pk_components_not_dvd_p P k e₁ e₂ e₃ s
  obtain ⟨hi1, hi2, hi3⟩ := pk_inv_key_identities P k e₁ e₂ e₃ s
  have hinv_zmod : ∀ x : ℕ, ¬ P.p ∣ x →
      ((BinaryGcd.modInv (x % P.p) P.p : ℕ) : ZMod P.p) * (x : ZMod P.p) = 1 := by
    intro x hx
    have hcop : Nat.Coprime (x % P.p) P.p := by
      rw [Nat.coprime_comm]
      exact P.p_prime.coprime_iff_not_dvd.mpr (fun hd ↦ hx ((Nat.dvd_mod_iff dvd_rfl).mp hd))
    have hmul := BinaryGcd.mul_modInv_modEq_one P.p_pos hcop
    have hcast : ((x % P.p : ℕ) : ZMod P.p) * (BinaryGcd.modInv (x % P.p) P.p : ZMod P.p) = 1 := by
      simpa only [Nat.cast_mul, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ P.p).mpr hmul
    rw [ZMod.natCast_mod, mul_comm] at hcast
    exact hcast
  have h1 : (((((kp.pk.t₅ * kp.pk.t₆ % P.p) * kp.pk.d₂ % P.p) *
      BinaryGcd.modInv (kp.pk.t₃ % P.p) P.p % P.p) : ℕ) : ZMod P.p) =
      (kp.sk.k₁Inv : ZMod P.p) := by
    simp only [ZMod.natCast_mod, Nat.cast_mul]
    rw [← hi1, mul_assoc, mul_comm (kp.pk.t₃ : ZMod P.p), hinv_zmod _ ht3, mul_one]
  have h2 : (((((kp.pk.t₄ * kp.pk.t₅ % P.p) * kp.pk.d₃ % P.p) *
      BinaryGcd.modInv (kp.pk.t₁ % P.p) P.p % P.p) : ℕ) : ZMod P.p) =
      (kp.sk.k₂Inv : ZMod P.p) := by
    simp only [ZMod.natCast_mod, Nat.cast_mul]
    rw [← hi2, mul_assoc, mul_comm (kp.pk.t₁ : ZMod P.p), hinv_zmod _ ht1, mul_one]
  have h3 : (((((kp.pk.t₄ * kp.pk.t₆ % P.p) * kp.pk.d₁ % P.p) *
      BinaryGcd.modInv (kp.pk.t₂ % P.p) P.p % P.p) : ℕ) : ZMod P.p) =
      (kp.sk.k₃Inv : ZMod P.p) := by
    simp only [ZMod.natCast_mod, Nat.cast_mul]
    rw [← hi3, mul_assoc, mul_comm (kp.pk.t₂ : ZMod P.p), hinv_zmod _ ht2, mul_one]
  have hcast : (decryptWithModulus kp.pk P.p c : ZMod P.p) = (decNat kp.sk c : ZMod P.p) := by
    rw [← dec_eq_cast_decNat, dec_eq_sum P kp.sk (keyGenOfExponents_sk_p P k e₁ e₂ e₃ s)]
    unfold decryptWithModulus
    dsimp only
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
      ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h1, h2, h3]
  have hlt1 : decryptWithModulus kp.pk P.p c < P.p := by
    unfold decryptWithModulus; exact Nat.mod_lt _ P.p_pos
  have hlt2 : decNat kp.sk c < P.p := by
    have hp : kp.sk.p = P.p := keyGenOfExponents_sk_p P k e₁ e₂ e₃ s
    have hlt' := decNat_lt_p kp.sk (hp.symm ▸ P.p_pos) c
    omega
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ P.p).mp hcast
  rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod

/-- Whenever `recoverModulus pk = P.p`, `recoverPositionKeys pk` outputs the exact tuple
`(P.p, sk.k₁ % P.p, sk.k₂ % P.p, sk.k₃ % P.p)`. -/
theorem recoverPositionKeys_eq_of_modulus (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P)
    (hp : recoverModulus (keyGenOfExponents P k e₁ e₂ e₃ s).pk = P.p) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    recoverPositionKeys kp.pk = (P.p, kp.sk.k₁ % P.p, kp.sk.k₂ % P.p, kp.sk.k₃ % P.p) := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  have _ : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  intro kp
  obtain ⟨_, _, _, ht4, ht5, ht6, hd1, hd2, hd3⟩ := pk_components_not_dvd_p P k e₁ e₂ e₃ s
  have hprod_not_dvd : ∀ a b c : ℕ, ¬ P.p ∣ a → ¬ P.p ∣ b → ¬ P.p ∣ c →
      ¬ P.p ∣ ((a * b % P.p) * c % P.p) := by
    intro a b c ha hb hc hd
    have hz : (((a * b % P.p) * c % P.p : ℕ) : ZMod P.p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simp only [ZMod.natCast_mod, Nat.cast_mul] at hz
    rcases mul_eq_zero.mp hz with hab | hcz
    · rcases mul_eq_zero.mp hab with haz | hbz
      · exact ha ((ZMod.natCast_eq_zero_iff _ _).mp haz)
      · exact hb ((ZMod.natCast_eq_zero_iff _ _).mp hbz)
    · exact hc ((ZMod.natCast_eq_zero_iff _ _).mp hcz)
  have hrec : ∀ a b c t kVal : ℕ, ¬ P.p ∣ a → ¬ P.p ∣ b → ¬ P.p ∣ c →
      (kVal : ZMod P.p) * ((a : ZMod P.p) * (b : ZMod P.p) * (c : ZMod P.p)) = (t : ZMod P.p) →
      (t % P.p) * BinaryGcd.modInv ((a * b % P.p) * c % P.p) P.p % P.p = kVal % P.p := by
    intro a b c t kVal ha hb hc hrel
    set w := (a * b % P.p) * c % P.p
    have hw : ¬ P.p ∣ w := hprod_not_dvd a b c ha hb hc
    have hcop : Nat.Coprime w P.p := (P.p_prime.coprime_iff_not_dvd.mpr hw).symm
    have hmul := BinaryGcd.mul_modInv_modEq_one P.p_pos hcop
    have hwinv : (w : ZMod P.p) * (BinaryGcd.modInv w P.p : ZMod P.p) = 1 := by
      simpa only [Nat.cast_mul, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ P.p).mpr hmul
    have hwcast : (w : ZMod P.p) = (a : ZMod P.p) * (b : ZMod P.p) * (c : ZMod P.p) := by
      simp only [w, ZMod.natCast_mod, Nat.cast_mul]
    have hcast :
        (((t % P.p) * BinaryGcd.modInv w P.p % P.p : ℕ) : ZMod P.p) =
          ((kVal % P.p : ℕ) : ZMod P.p) := by
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      rw [← hrel, ← hwcast, mul_assoc, hwinv, mul_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ P.p).mp hcast
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ P.p_pos), Nat.mod_eq_of_lt (Nat.mod_lt _ P.p_pos)] at hmod
  unfold recoverPositionKeys
  rw [hp]
  dsimp only
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact hrec kp.pk.t₅ kp.pk.t₆ kp.pk.d₂ kp.pk.t₃ kp.sk.k₁ ht5 ht6 hd2
      (pk_k1_mul_t5_t6_d2 P k e₁ e₂ e₃ s)
  · exact hrec kp.pk.t₄ kp.pk.t₅ kp.pk.d₃ kp.pk.t₁ kp.sk.k₂ ht4 ht5 hd3
      (pk_k2_mul_t4_t5_d3 P k e₁ e₂ e₃ s)
  · exact hrec kp.pk.t₄ kp.pk.t₆ kp.pk.d₁ kp.pk.t₂ kp.sk.k₃ ht4 ht6 hd1
      (pk_k3_mul_t4_t6_d1 P k e₁ e₂ e₃ s)

/-- `recoverModulus pk = P.p` whenever either `findPublicFactor pk > 0` or `q` does not divide
`|t₁ t₂ t₃ mod n - t₄ t₅ t₆ mod n|`. -/
theorem recoverModulus_eq_p_of_not_q_dvd (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P)
    (hq : let pk := (keyGenOfExponents P k e₁ e₂ e₃ s).pk
      0 < findPublicFactor pk ∨
        ¬ P.q ∣ (let u := (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n
                 let v := (pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n
                 if v ≤ u then u - v else v - u)) :
    recoverModulus (keyGenOfExponents P k e₁ e₂ e₃ s).pk = P.p := by
  set pk := (keyGenOfExponents P k e₁ e₂ e₃ s).pk
  have hspec := findPublicFactor_spec P k e₁ e₂ e₃ s
  unfold recoverModulus
  dsimp only
  by_cases hpf : 0 < findPublicFactor pk
  · simp only [hpf, ↓reduceIte]
    rcases hspec with ⟨_, hp⟩ | ⟨h0, _⟩
    · exact hp
    · change findPublicFactor pk = 0 at h0
      omega
  · simp only [hpf, ↓reduceIte]
    have hq' : ¬ P.q ∣ (let u := (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n
                        let v := (pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n
                        if v ≤ u then u - v else v - u) :=
      hq.resolve_left hpf
    set u := (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n
    set v := (pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n
    set diff := if v ≤ u then u - v else v - u
    have hpdvd : P.p ∣ diff := pk_factor_identity_dvd P k e₁ e₂ e₃ s
    have hcop : Nat.Coprime diff P.q := (P.q_prime.coprime_iff_not_dvd.mpr hq').symm
    have hn : pk.n = P.p * P.q := by rw [keyGenOfExponents_pk_n, P.n_eq]
    rw [hn]
    have hcancel : Nat.gcd diff (P.p * P.q) = Nat.gcd diff P.p := by
      rw [Nat.gcd_comm, hcop.symm.gcd_mul_right_cancel P.p, Nat.gcd_comm]
    exact hcancel.trans (Nat.gcd_eq_right hpdvd)

/-! ### Multi-Tape Turing Machine Polynomial-Time Certificates (`ComputableInPolyTime`) -/

private theorem pk_proj_poly :
    ComputableInPolyTime PublicKey.n encPublicKey encNat ∧
    ComputableInPolyTime PublicKey.t₁ encPublicKey encNat ∧
    ComputableInPolyTime PublicKey.t₂ encPublicKey encNat ∧
    ComputableInPolyTime PublicKey.t₃ encPublicKey encNat ∧
    ComputableInPolyTime PublicKey.t₄ encPublicKey encNat ∧
    ComputableInPolyTime PublicKey.t₅ encPublicKey encNat ∧
    ComputableInPolyTime PublicKey.t₆ encPublicKey encNat ∧
    ComputableInPolyTime PublicKey.d₁ encPublicKey encNat ∧
    ComputableInPolyTime PublicKey.d₂ encPublicKey encNat ∧
    ComputableInPolyTime PublicKey.d₃ encPublicKey encNat := by
  have hto : ComputableInPolyTime publicKeyToTuple encPublicKey encPublicKeyTuple :=
    ComputableInPolyTime.of_eq fun pk ↦ (encPublicKey_apply pk).symm
  have h0 := hto.fst'
  have r1 := hto.snd'
  have h1 := r1.fst'
  have r2 := r1.snd'
  have h2 := r2.fst'
  have r3 := r2.snd'
  have h3 := r3.fst'
  have r4 := r3.snd'
  have h4 := r4.fst'
  have r5 := r4.snd'
  have h5 := r5.fst'
  have r6 := r5.snd'
  have h6 := r6.fst'
  have r7 := r6.snd'
  have h7 := r7.fst'
  have r8 := r7.snd'
  have h8 := r8.fst'
  have h9 := r8.snd'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert h0 using 1; funext pk; rw [publicKeyToTuple_apply]
  · convert h1 using 1; funext pk; rw [publicKeyToTuple_apply]
  · convert h2 using 1; funext pk; rw [publicKeyToTuple_apply]
  · convert h3 using 1; funext pk; rw [publicKeyToTuple_apply]
  · convert h4 using 1; funext pk; rw [publicKeyToTuple_apply]
  · convert h5 using 1; funext pk; rw [publicKeyToTuple_apply]
  · convert h6 using 1; funext pk; rw [publicKeyToTuple_apply]
  · convert h7 using 1; funext pk; rw [publicKeyToTuple_apply]
  · convert h8 using 1; funext pk; rw [publicKeyToTuple_apply]
  · convert h9 using 1; funext pk; rw [publicKeyToTuple_apply]

private theorem ct_proj_poly :
    ComputableInPolyTime Ciphertext.c₁ encCiphertext encNat ∧
    ComputableInPolyTime Ciphertext.c₂ encCiphertext encNat ∧
    ComputableInPolyTime Ciphertext.c₃ encCiphertext encNat := by
  have hto : ComputableInPolyTime ciphertextToTuple encCiphertext encNat3 :=
    ComputableInPolyTime.of_eq fun c ↦ (encCiphertext_apply c).symm
  refine ⟨?_, ?_, ?_⟩
  · convert hto.fst' using 1; funext c; rw [ciphertextToTuple_apply]
  · convert hto.snd'.fst' using 1; funext c; rw [ciphertextToTuple_apply]
  · convert hto.snd'.snd' using 1; funext c; rw [ciphertextToTuple_apply]

private theorem computableInPolyTime_findPublicFactor :
    ComputableInPolyTime findPublicFactor encPublicKey encNat := by
  obtain ⟨hn, ht1, ht2, ht3, ht4, ht5, ht6, hd1, hd2, hd3⟩ := pk_proj_poly
  have step : ∀ {f rest : PublicKey → ℕ},
      ComputableInPolyTime f encPublicKey encNat →
      ComputableInPolyTime rest encPublicKey encNat →
      ComputableInPolyTime
        (fun pk ↦ if 1 < Nat.gcd (f pk) pk.n then pk.n / Nat.gcd (f pk) pk.n else rest pk)
        encPublicKey encNat := by
    intro f rest hf hrest
    have hg := ComputableInPolyTime.binary_gcd' hf hn
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1) hg)
      (ComputableInPolyTime.binary_div' hn hg)
      hrest
  exact step ht1 (step ht2 (step ht3 (step ht4 (step ht5 (step ht6
    (step hd1 (step hd2 (step hd3 (ComputableInPolyTime.const 0)))))))))

private theorem computableInPolyTime_recoverModulus :
    ComputableInPolyTime recoverModulus encPublicKey encNat := by
  obtain ⟨hn, ht1, ht2, ht3, ht4, ht5, ht6, _, _, _⟩ := pk_proj_poly
  have hpf := computableInPolyTime_findPublicFactor
  have hu : ComputableInPolyTime (fun pk ↦ (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n)
      encPublicKey encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' ht1 ht2) hn) ht3) hn
  have hv : ComputableInPolyTime (fun pk ↦ (pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n)
      encPublicKey encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' ht4 ht5) hn) ht6) hn
  have hcond : ComputableInPolyTime (fun pk : PublicKey ↦
      decide ((pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n ≤ (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n))
      encPublicKey encBool := by
    have hlt := ComputableInPolyTime.binary_lt' hu hv
    have hnot := ComputableInPolyTime.bool_not.comp' hlt
    have heq : (fun pk : PublicKey ↦ !(decide (((pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n) <
        (pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n))) =
        (fun pk : PublicKey ↦ decide ((pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n ≤
          (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n)) := by
      funext pk
      by_cases h : (pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n ≤ (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n
      · rw [decide_eq_true h, decide_eq_false (not_lt.mpr h)]; rfl
      · rw [decide_eq_false h, decide_eq_true (lt_of_not_ge h)]; rfl
    rwa [← heq]
  have hdiff := ComputableInPolyTime.ite_decide hcond
    (ComputableInPolyTime.binary_sub' hu hv)
    (ComputableInPolyTime.binary_sub' hv hu)
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hpf)
    hpf
    (ComputableInPolyTime.binary_gcd' hdiff hn)

/-- Encoding for the 4-tuple `(p, k₁, k₂, k₃) : ℕ × ℕ × ℕ × ℕ`. -/
abbrev encNat4 : ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encNat))

/-- `recoverPositionKeys` is computable in uniform deterministic polynomial time on a multi-tape
Turing machine. -/
theorem computableInPolyTime_recoverPositionKeys :
    ComputableInPolyTime recoverPositionKeys encPublicKey encNat4 := by
  obtain ⟨_, ht1, ht2, ht3, ht4, ht5, ht6, hd1, hd2, hd3⟩ := pk_proj_poly
  have hp := computableInPolyTime_recoverModulus
  have mkK : ∀ {ta tb d tc : PublicKey → ℕ},
      ComputableInPolyTime ta encPublicKey encNat →
      ComputableInPolyTime tb encPublicKey encNat →
      ComputableInPolyTime d encPublicKey encNat →
      ComputableInPolyTime tc encPublicKey encNat →
      ComputableInPolyTime
        (fun pk ↦ (tc pk % recoverModulus pk) *
          BinaryGcd.modInv ((ta pk * tb pk % recoverModulus pk) * d pk % recoverModulus pk)
            (recoverModulus pk) % recoverModulus pk)
        encPublicKey encNat := by
    intro ta tb d tc hta htb hd htc
    have hw := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hta htb) hp) hd) hp
    have hinv := ComputableInPolyTime.binary_modInv' hw hp
    exact ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mod' htc hp) hinv) hp
  exact hp.prod ((mkK ht5 ht6 hd2 ht3).prod ((mkK ht4 ht5 hd3 ht1).prod (mkK ht4 ht6 hd1 ht2)))

private theorem computableInPolyTime_evalLinearForm :
    ComputableInPolyTime (fun p : PublicKey × Ciphertext ↦ evalLinearForm p.1 p.2)
      (encPair encPublicKey encCiphertext) encNat := by
  obtain ⟨hn0, ht10, ht20, ht30, ht40, ht50, ht60, hd10, hd20, hd30⟩ := pk_proj_poly
  obtain ⟨hc10, hc20, hc30⟩ := ct_proj_poly
  have hfst := ComputableInPolyTime.fst encPublicKey encCiphertext
  have hsnd := ComputableInPolyTime.snd encPublicKey encCiphertext
  have hn := hn0.comp' hfst
  have ht1 := ht10.comp' hfst
  have ht2 := ht20.comp' hfst
  have ht3 := ht30.comp' hfst
  have ht4 := ht40.comp' hfst
  have ht5 := ht50.comp' hfst
  have ht6 := ht60.comp' hfst
  have hd1 := hd10.comp' hfst
  have hd2 := hd20.comp' hfst
  have hd3 := hd30.comp' hfst
  have hc1 := hc10.comp' hsnd
  have hc2 := hc20.comp' hsnd
  have hc3 := hc30.comp' hsnd
  have mkW : ∀ {a b c d e : PublicKey × Ciphertext → ℕ},
      ComputableInPolyTime a (encPair encPublicKey encCiphertext) encNat →
      ComputableInPolyTime b (encPair encPublicKey encCiphertext) encNat →
      ComputableInPolyTime c (encPair encPublicKey encCiphertext) encNat →
      ComputableInPolyTime d (encPair encPublicKey encCiphertext) encNat →
      ComputableInPolyTime e (encPair encPublicKey encCiphertext) encNat →
      ComputableInPolyTime
        (fun x ↦ ((((a x * b x % x.1.n) * c x % x.1.n) * d x % x.1.n) * e x) % x.1.n)
        (encPair encPublicKey encCiphertext) encNat := by
    intro a b c d e ha hb hc hd he
    exact ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mod'
          (ComputableInPolyTime.binary_mul'
            (ComputableInPolyTime.binary_mod'
              (ComputableInPolyTime.binary_mul'
                (ComputableInPolyTime.binary_mod'
                  (ComputableInPolyTime.binary_mul' ha hb) hn) hc) hn) hd) hn) he) hn
  have hw1 := mkW ht1 ht2 ht5 ht6 hd2
  have hw2 := mkW ht2 ht3 ht4 ht5 hd3
  have hw3 := mkW ht1 ht3 ht4 ht6 hd1
  have s1 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hc1 hw1) hn
  have s2 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hc2 hw2) hn
  have s3 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hc3 hw3) hn
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' s1 s2) s3) hn

private theorem computableInPolyTime_decryptWithModulus :
    ComputableInPolyTime (fun x : (PublicKey × ℕ) × Ciphertext ↦ decryptWithModulus x.1.1 x.1.2 x.2)
      (encPair (encPair encPublicKey encNat) encCiphertext) encNat := by
  obtain ⟨_, ht10, ht20, ht30, ht40, ht50, ht60, hd10, hd20, hd30⟩ := pk_proj_poly
  obtain ⟨hc10, hc20, hc30⟩ := ct_proj_poly
  let encIn := encPair (encPair encPublicKey encNat) encCiphertext
  have h1 := ComputableInPolyTime.fst (encPair encPublicKey encNat) encCiphertext
  have hpk := h1.fst'
  have hp := h1.snd'
  have hct := ComputableInPolyTime.snd (encPair encPublicKey encNat) encCiphertext
  have ht1 := ht10.comp' hpk
  have ht2 := ht20.comp' hpk
  have ht3 := ht30.comp' hpk
  have ht4 := ht40.comp' hpk
  have ht5 := ht50.comp' hpk
  have ht6 := ht60.comp' hpk
  have hd1 := hd10.comp' hpk
  have hd2 := hd20.comp' hpk
  have hd3 := hd30.comp' hpk
  have hc1 := hc10.comp' hct
  have hc2 := hc20.comp' hct
  have hc3 := hc30.comp' hct
  have mkInv : ∀ {ta tb d tc : (PublicKey × ℕ) × Ciphertext → ℕ},
      ComputableInPolyTime ta encIn encNat →
      ComputableInPolyTime tb encIn encNat →
      ComputableInPolyTime d encIn encNat →
      ComputableInPolyTime tc encIn encNat →
      ComputableInPolyTime
        (fun x ↦ ((ta x * tb x % x.1.2) * d x % x.1.2) *
          BinaryGcd.modInv (tc x % x.1.2) x.1.2 % x.1.2) encIn encNat := by
    intro ta tb d tc hta htb hd htc
    have hw := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hta htb) hp) hd) hp
    have hinv := ComputableInPolyTime.binary_modInv' (ComputableInPolyTime.binary_mod' htc hp) hp
    exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hw hinv) hp
  have ki1 := mkInv ht5 ht6 hd2 ht3
  have ki2 := mkInv ht4 ht5 hd3 ht1
  have ki3 := mkInv ht4 ht6 hd1 ht2
  have m1 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hc1 ki1) hp
  have m2 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hc2 ki2) hp
  have m3 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hc3 ki3) hp
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' m1 m2) m3) hp

/-- `indCpaGuess` is computable in uniform deterministic polynomial time on a multi-tape Turing
machine. -/
theorem computableInPolyTime_indCpaGuess :
    ComputableInPolyTime (fun p : PublicKey × Ciphertext ↦ indCpaGuess p.1 p.2)
      (encPair encPublicKey encCiphertext) encBool := by
  obtain ⟨hn0, _⟩ := pk_proj_poly
  have hfst := ComputableInPolyTime.fst encPublicKey encCiphertext
  have hsnd := ComputableInPolyTime.snd encPublicKey encCiphertext
  have hpf := computableInPolyTime_findPublicFactor.comp' hfst
  have hn := hn0.comp' hfst
  have hdec := computableInPolyTime_decryptWithModulus.comp' ((hfst.prod hpf).prod hsnd)
  have hlin := computableInPolyTime_evalLinearForm
  have hgcd := ComputableInPolyTime.binary_gcd' hlin hn
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hpf)
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hdec)
    (ComputableInPolyTime.decide_eq' hgcd (ComputableInPolyTime.const 1))

/-- `unlinkabilityGuess` is computable in uniform deterministic polynomial time on a multi-tape
Turing machine. -/
theorem computableInPolyTime_unlinkabilityGuess :
    ComputableInPolyTime
      (fun p : PublicKey × Ciphertext × Ciphertext ↦ unlinkabilityGuess p.1 p.2.1 p.2.2)
      (encPair encPublicKey (encPair encCiphertext encCiphertext)) encBool := by
  obtain ⟨hn0, _⟩ := pk_proj_poly
  let encIn := encPair encPublicKey (encPair encCiphertext encCiphertext)
  have hpk := ComputableInPolyTime.fst encPublicKey (encPair encCiphertext encCiphertext)
  have hcs := ComputableInPolyTime.snd encPublicKey (encPair encCiphertext encCiphertext)
  have hc1 := hcs.fst'
  have hc2 := hcs.snd'
  have hpf := computableInPolyTime_findPublicFactor.comp' hpk
  have hn := hn0.comp' hpk
  have hd1 := computableInPolyTime_decryptWithModulus.comp' ((hpk.prod hpf).prod hc1)
  have hd2 := computableInPolyTime_decryptWithModulus.comp' ((hpk.prod hpf).prod hc2)
  have hs1 := computableInPolyTime_evalLinearForm.comp' (hpk.prod hc1)
  have hs2 := computableInPolyTime_evalLinearForm.comp' (hpk.prod hc2)
  have hge : ComputableInPolyTime
      (fun p : PublicKey × Ciphertext × Ciphertext ↦
        decide (evalLinearForm p.1 p.2.1 ≥ evalLinearForm p.1 p.2.2)) encIn encBool := by
    have hlt := ComputableInPolyTime.binary_lt' hs1 hs2
    have hnot := ComputableInPolyTime.bool_not.comp' hlt
    have heq : (fun p : PublicKey × Ciphertext × Ciphertext ↦
        !(decide (evalLinearForm p.1 p.2.1 < evalLinearForm p.1 p.2.2))) =
        (fun p ↦ decide (evalLinearForm p.1 p.2.1 ≥ evalLinearForm p.1 p.2.2)) := by
      funext p
      by_cases h : evalLinearForm p.1 p.2.2 ≤ evalLinearForm p.1 p.2.1
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    rwa [← heq]
  have hdiff := ComputableInPolyTime.ite_decide hge
    (ComputableInPolyTime.binary_sub' hs1 hs2)
    (ComputableInPolyTime.binary_sub' hs2 hs1)
  have hgcd := ComputableInPolyTime.binary_gcd' hdiff hn
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hpf)
    (ComputableInPolyTime.decide_eq' hd1 hd2)
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1) hgcd)

/-- `scalingForgery` is computable in uniform deterministic polynomial time on a multi-tape Turing
machine. -/
theorem computableInPolyTime_scalingForgery :
    ComputableInPolyTime scalingForgery encPublicKey encPublicKey := by
  obtain ⟨hn, ht1, ht2, ht3, ht4, ht5, ht6, hd1, hd2, hd3⟩ := pk_proj_poly
  have mkNeg : ∀ {f : PublicKey → ℕ}, ComputableInPolyTime f encPublicKey encNat →
      ComputableInPolyTime (fun pk ↦ negMod pk.n (f pk)) encPublicKey encNat := by
    intro f hf
    exact ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_sub' hn (ComputableInPolyTime.binary_mod' hf hn)) hn
  have htup0 : ComputableInPolyTime
      (fun pk : PublicKey ↦
        (pk.n, negMod pk.n pk.t₁, negMod pk.n pk.t₂, negMod pk.n pk.t₃, negMod pk.n pk.t₄,
          negMod pk.n pk.t₅, negMod pk.n pk.t₆, negMod pk.n pk.d₁, negMod pk.n pk.d₂,
          negMod pk.n pk.d₃))
      encPublicKey encPublicKeyTuple :=
    hn.prod ((mkNeg ht1).prod ((mkNeg ht2).prod ((mkNeg ht3).prod ((mkNeg ht4).prod
      ((mkNeg ht5).prod ((mkNeg ht6).prod ((mkNeg hd1).prod ((mkNeg hd2).prod (mkNeg hd3)))))))))
  have htup : ComputableInPolyTime (fun pk ↦ publicKeyToTuple (scalingForgery pk))
      encPublicKey encPublicKeyTuple := by
    convert htup0 using 1
    funext pk
    rw [publicKeyToTuple_apply]
    rfl
  exact htup.of_enc_eq fun pk ↦ encPublicKey_apply (scalingForgery pk)

/-- `singlePairForgery` is computable in uniform deterministic polynomial time on a multi-tape
Turing machine. -/
theorem computableInPolyTime_singlePairForgery :
    ComputableInPolyTime singlePairForgery encPublicKey encPublicKey := by
  obtain ⟨hn, ht1, ht2, ht3, ht4, ht5, ht6, hd1, hd2, hd3⟩ := pk_proj_poly
  have hp := computableInPolyTime_recoverModulus
  have ht1' := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' ht1 hp) hn
  have hd1' := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hd1 hp) hn
  have htup0 : ComputableInPolyTime
      (fun pk : PublicKey ↦
        (pk.n, (pk.t₁ + recoverModulus pk) % pk.n, pk.t₂, pk.t₃, pk.t₄, pk.t₅, pk.t₆,
          (pk.d₁ + recoverModulus pk) % pk.n, pk.d₂, pk.d₃))
      encPublicKey encPublicKeyTuple :=
    hn.prod (ht1'.prod (ht2.prod (ht3.prod (ht4.prod
      (ht5.prod (ht6.prod (hd1'.prod (hd2.prod hd3))))))))
  have htup : ComputableInPolyTime (fun pk ↦ publicKeyToTuple (singlePairForgery pk))
      encPublicKey encPublicKeyTuple := by
    convert htup0 using 1
    funext pk
    rw [publicKeyToTuple_apply]
    rfl
  exact htup.of_enc_eq fun pk ↦ encPublicKey_apply (singlePairForgery pk)

/-! ### Known-Plaintext and Linear-Algebraic Fragment Attacks (Section 3.6, `main.tex:585-652`) -/

/-- Any three encryptions of `0` form a `3 × 3` matrix whose determinant vanishes modulo `p`
(refuting Section 3.6.2's claim that linear fragment equations remain underdetermined for all `L`).
-/
theorem kpa_three_zero_det_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (c : Fin 3 → Ciphertext)
    (hzero : ∀ j, dec P (keyGenOfExponents P k e₁ e₂ e₃ s).sk (c j) = 0) :
    let M : Matrix (Fin 3) (Fin 3) (ZMod P.p) :=
      Matrix.of fun i j ↦ match j with
        | 0 => ((c i).c₁ : ZMod P.p)
        | 1 => ((c i).c₂ : ZMod P.p)
        | 2 => ((c i).c₃ : ZMod P.p)
    M.det = 0 := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  intro M
  set kp := keyGenOfExponents P k e₁ e₂ e₃ s
  let v : Fin 3 → ZMod P.p := fun j ↦ match j with
    | 0 => (kp.sk.k₁Inv : ZMod P.p)
    | 1 => (kp.sk.k₂Inv : ZMod P.p)
    | 2 => (kp.sk.k₃Inv : ZMod P.p)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h0' : v 0 = 0 := congrFun h0 0
    have h1 := keyGenOfExponents_k₁_mul_k₁Inv P k e₁ e₂ e₃ s
    change (kp.sk.k₁Inv : ZMod P.p) = 0 at h0'
    rw [h0', mul_zero] at h1
    exact zero_ne_one h1
  have hMv : Matrix.mulVec M v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply, v, Pi.zero_apply]
    have hi := hzero i
    rw [dec_eq_sum P kp.sk (keyGenOfExponents_sk_p P k e₁ e₂ e₃ s)] at hi
    exact hi
  by_contra hdet
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hEq : v = 0 := by
    have hmul : Matrix.mulVec M⁻¹ (Matrix.mulVec M v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
    rw [hMv, Matrix.mulVec_zero] at hmul
    exact hmul.symm
  exact hv_ne hEq

/-- Any four known-plaintext pairs `(m⁽ʲ⁾, c⁽ʲ⁾)` form a `4 × 4` augmented matrix whose determinant
vanishes modulo `p` (enabling modulus factoring via `gcd(det M, n)` without `pk`). -/
theorem kpa_four_ciphertexts_det_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (m : Fin 4 → ZMod P.p) (c : Fin 4 → Ciphertext)
    (hdec : ∀ j, dec P (keyGenOfExponents P k e₁ e₂ e₃ s).sk (c j) = m j) :
    let M : Matrix (Fin 4) (Fin 4) (ZMod P.p) :=
      Matrix.of fun i j ↦ match j with
        | 0 => ((c i).c₁ : ZMod P.p)
        | 1 => ((c i).c₂ : ZMod P.p)
        | 2 => ((c i).c₃ : ZMod P.p)
        | 3 => m i
    M.det = 0 := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  intro M
  set kp := keyGenOfExponents P k e₁ e₂ e₃ s
  let v : Fin 4 → ZMod P.p := fun j ↦ match j with
    | 0 => (kp.sk.k₁Inv : ZMod P.p)
    | 1 => (kp.sk.k₂Inv : ZMod P.p)
    | 2 => (kp.sk.k₃Inv : ZMod P.p)
    | 3 => -1
  have hv_ne : v ≠ 0 := by
    intro h0
    have h3 : v 3 = 0 := congrFun h0 3
    change (-1 : ZMod P.p) = 0 at h3
    exact one_ne_zero (neg_eq_zero.mp h3)
  have hMv : Matrix.mulVec M v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M, Matrix.of_apply, v, Pi.zero_apply]
    have hi := hdec i
    rw [dec_eq_sum P kp.sk (keyGenOfExponents_sk_p P k e₁ e₂ e₃ s)] at hi
    linear_combination hi
  by_contra hdet
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hEq : v = 0 := by
    have hmul : Matrix.mulVec M⁻¹ (Matrix.mulVec M v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
    rw [hMv, Matrix.mulVec_zero] at hmul
    exact hmul.symm
  exact hv_ne hEq

/-- **Known-plaintext linear key recovery**: any three known-plaintext pairs `(m⁽ʲ⁾, c⁽ʲ⁾)` whose
`3 × 3` ciphertext matrix `C` is invertible in `ℤ_p` uniquely determine `(k₁⁻¹, k₂⁻¹, k₃⁻¹) mod p`
via `C⁻¹ · m` (refuting Section 3.6.1–3.6.2's underdetermination claim). -/
theorem kpa_linear_recovery (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (m : Fin 3 → ZMod P.p) (c : Fin 3 → Ciphertext)
    (hdec : ∀ j, dec P (keyGenOfExponents P k e₁ e₂ e₃ s).sk (c j) = m j)
    (hdet : ((Matrix.of fun (i j : Fin 3) ↦ (match j with
        | 0 => ((c i).c₁ : ZMod P.p)
        | 1 => ((c i).c₂ : ZMod P.p)
        | 2 => ((c i).c₃ : ZMod P.p) : ZMod P.p)) : Matrix (Fin 3) (Fin 3) (ZMod P.p)).det ≠ 0) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    let C : Matrix (Fin 3) (Fin 3) (ZMod P.p) :=
      Matrix.of fun i j ↦ match j with
        | 0 => ((c i).c₁ : ZMod P.p)
        | 1 => ((c i).c₂ : ZMod P.p)
        | 2 => ((c i).c₃ : ZMod P.p)
    let kInvVec : Fin 3 → ZMod P.p := fun j ↦ match j with
      | 0 => (kp.sk.k₁Inv : ZMod P.p)
      | 1 => (kp.sk.k₂Inv : ZMod P.p)
      | 2 => (kp.sk.k₃Inv : ZMod P.p)
    Matrix.mulVec C⁻¹ m = kInvVec := by
  have _ : Fact P.p.Prime := ⟨P.p_prime⟩
  intro kp C kInvVec
  have hCm : Matrix.mulVec C kInvVec = m := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, C, Matrix.of_apply, kInvVec]
    rw [← dec_eq_sum P kp.sk (keyGenOfExponents_sk_p P k e₁ e₂ e₃ s)]
    exact hdec i
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hdet
  rw [← hCm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hunit, Matrix.one_mulVec]

/-! ### Semantic Interface Lemmas for Downstream Security Refutations -/

theorem indCpaGuess_of_pos {pk : PublicKey} {c : Ciphertext} (h : 0 < findPublicFactor pk) :
    indCpaGuess pk c = decide (0 < decryptWithModulus pk (findPublicFactor pk) c) := by
  unfold indCpaGuess; simp only [h, ↓reduceIte]

theorem indCpaGuess_of_zero {pk : PublicKey} {c : Ciphertext} (h : findPublicFactor pk = 0) :
    indCpaGuess pk c = decide (Nat.gcd (evalLinearForm pk c) pk.n = 1) := by
  unfold indCpaGuess; simp only [h, lt_self_iff_false, ↓reduceIte]

theorem unlinkabilityGuess_of_pos {pk : PublicKey} {c₁ c₂ : Ciphertext}
    (h : 0 < findPublicFactor pk) :
    unlinkabilityGuess pk c₁ c₂ =
      decide (decryptWithModulus pk (findPublicFactor pk) c₁ =
        decryptWithModulus pk (findPublicFactor pk) c₂) := by
  unfold unlinkabilityGuess; simp only [h, ↓reduceIte]

theorem unlinkabilityGuess_of_zero {pk : PublicKey} {c₁ c₂ : Ciphertext}
    (h : findPublicFactor pk = 0) :
    unlinkabilityGuess pk c₁ c₂ = decide (1 < Nat.gcd (evalLinearFormDiff pk c₁ c₂) pk.n) := by
  unfold unlinkabilityGuess; simp only [h, lt_self_iff_false, ↓reduceIte]

theorem linWeight1_coprime_q (P : Params) {pk : PublicKey} (hn : pk.n = P.n)
    (ht1 : Nat.Coprime pk.t₁ P.q) (ht2 : Nat.Coprime pk.t₂ P.q)
    (ht5 : Nat.Coprime pk.t₅ P.q) (ht6 : Nat.Coprime pk.t₆ P.q)
    (hd2 : Nat.Coprime pk.d₂ P.q) :
    Nat.Coprime (linWeight1 pk) P.q := by
  have _ : Fact P.q.Prime := ⟨P.q_prime⟩
  have hnot_dvd : ∀ x : ℕ, Nat.Coprime x P.q → (x : ZMod P.q) ≠ 0 := by
    intro x hx hz
    have hd := (ZMod.natCast_eq_zero_iff x P.q).mp hz
    have h1 := Nat.dvd_gcd hd dvd_rfl
    rw [hx.gcd_eq_one] at h1
    exact P.q_prime.not_dvd_one h1
  have hmodq : ∀ x : ℕ, ((x % P.n : ℕ) : ZMod P.q) = (x : ZMod P.q) := by
    intro x
    exact (ZMod.natCast_eq_natCast_iff _ _ P.q).mpr ((Nat.mod_modEq x P.n).of_dvd P.q_dvd_n)
  have hne : (linWeight1 pk : ZMod P.q) ≠ 0 := by
    unfold linWeight1
    rw [hn]
    simp only [hmodq, Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hnot_dvd _ ht1) (hnot_dvd _ ht2)) (hnot_dvd _ ht5)) (hnot_dvd _ ht6)) (hnot_dvd _ hd2)
  exact (P.q_prime.coprime_iff_not_dvd.mpr fun hd ↦
    hne ((ZMod.natCast_eq_zero_iff _ _).mpr hd)).symm

theorem evalLinearForm_mod_q_eq (P : Params) {pk : PublicKey} (hn : pk.n = P.n) (c : Ciphertext) :
    (evalLinearForm pk c : ZMod P.q) =
      (c.c₁ : ZMod P.q) * (linWeight1 pk : ZMod P.q) +
      (c.c₂ : ZMod P.q) * (linWeight2 pk : ZMod P.q) +
      (c.c₃ : ZMod P.q) * (linWeight3 pk : ZMod P.q) := by
  have hmodq : ∀ x : ℕ, ((x % P.n : ℕ) : ZMod P.q) = (x : ZMod P.q) := fun x ↦
    (ZMod.natCast_eq_natCast_iff _ _ P.q).mpr ((Nat.mod_modEq x P.n).of_dvd P.q_dvd_n)
  unfold evalLinearForm
  rw [hn]
  simp only [hmodq, Nat.cast_add, Nat.cast_mul]

theorem evalLinearFormDiff_q_dvd_iff (P : Params) (pk : PublicKey) (c₁ c₂ : Ciphertext) :
    P.q ∣ evalLinearFormDiff pk c₁ c₂ ↔
      (evalLinearForm pk c₁ : ZMod P.q) = (evalLinearForm pk c₂ : ZMod P.q) := by
  rw [← ZMod.natCast_eq_zero_iff]
  unfold evalLinearFormDiff
  dsimp only
  split_ifs with hge
  · rw [Nat.cast_sub hge, sub_eq_zero]
  · rw [Nat.cast_sub (le_of_not_ge hge), sub_eq_zero, eq_comm]

theorem negMod_cast_zmod_n (n x : ℕ) (hn : 0 < n) :
    ((negMod n x : ℕ) : ZMod n) = -(x : ZMod n) := by
  unfold negMod
  have hle : x % n ≤ n := le_of_lt (Nat.mod_lt x hn)
  rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

theorem negMod_cast_zmod_p (P : Params) (x : ℕ) :
    ((negMod P.n x : ℕ) : ZMod P.p) = -(x : ZMod P.p) := by
  unfold negMod
  have hle : x % P.n ≤ P.n := le_of_lt (Nat.mod_lt x P.n_pos)
  rw [natCast_mod_n_eq_zmod_p, Nat.cast_sub hle]
  have hn0 : (P.n : ZMod P.p) = 0 := (ZMod.natCast_eq_zero_iff P.n P.p).mpr P.p_dvd_n
  rw [hn0, zero_sub, natCast_mod_n_eq_zmod_p]

theorem scalingForgery_fields (pk : PublicKey) :
    (scalingForgery pk).n = pk.n ∧
    (scalingForgery pk).t₁ = negMod pk.n pk.t₁ ∧
    (scalingForgery pk).t₂ = negMod pk.n pk.t₂ ∧
    (scalingForgery pk).t₃ = negMod pk.n pk.t₃ ∧
    (scalingForgery pk).t₄ = negMod pk.n pk.t₄ ∧
    (scalingForgery pk).t₅ = negMod pk.n pk.t₅ ∧
    (scalingForgery pk).t₆ = negMod pk.n pk.t₆ ∧
    (scalingForgery pk).d₁ = negMod pk.n pk.d₁ ∧
    (scalingForgery pk).d₂ = negMod pk.n pk.d₂ ∧
    (scalingForgery pk).d₃ = negMod pk.n pk.d₃ := by
  unfold scalingForgery; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem singlePairForgery_fields (pk : PublicKey) :
    (singlePairForgery pk).n = pk.n ∧
    (singlePairForgery pk).t₁ = (pk.t₁ + recoverModulus pk) % pk.n ∧
    (singlePairForgery pk).t₂ = pk.t₂ ∧
    (singlePairForgery pk).t₃ = pk.t₃ ∧
    (singlePairForgery pk).t₄ = pk.t₄ ∧
    (singlePairForgery pk).t₅ = pk.t₅ ∧
    (singlePairForgery pk).t₆ = pk.t₆ ∧
    (singlePairForgery pk).d₁ = (pk.d₁ + recoverModulus pk) % pk.n ∧
    (singlePairForgery pk).d₂ = pk.d₂ ∧
    (singlePairForgery pk).d₃ = pk.d₃ := by
  unfold singlePairForgery; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Papers.arxiv_2605_15774
