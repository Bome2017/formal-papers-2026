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

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.NumberTheory.Bertrand

/-!
# Symmetric FHE via Dynamic Position Shifting: Scheme Definitions

This module formalizes Section 2 (Algorithms 1–5: `KeyGen`, `Enc`, `Dec`, `HAdd`, `HMul`) and
Section 3.1 (parameter and randomness spaces) of Mostefa Kara,
*"Beyond Controlled Noise: Achieving Symmetric FHE through Dynamic Position Shifting"*
(`arXiv:2605.15774`, `main.tex`).

## Main definitions

- `Params`, `PrimeFamily`: modulus parameters `(p, q, R₁, R₂)` with distinct primes `p ≠ q`,
  `n = p * q`, and sampling range `[R₁, R₂)` of width `Δ = R₂ - R₁`.
- `ScalarNoiseRandomness`, `KeyRandomness`, `EncRandomness`: finite uniform randomness spaces for
  key generation and encryption.
- `SecretKey`, `PublicKey`, `KeyPair`, `Ciphertext`: concrete integer-represented keys and
  3-fragment ciphertexts, paired with polynomial-time bitstring encodings `encPublicKey` and
  `encCiphertext`.
- `keyGenOfExponents`, `keyGen`, `keyGenPMF`, `enc`, `encPMF`, `decNat`, `dec`, `hadd`, `hmul`:
  Algorithms 1–5 of `main.tex:119-277`.

## Main results

- `PrimeFamily.exists_standard`: unconditional existence of a `λ`-bit distinct-prime family
  satisfying all Section 3.1 parameter constraints (via Bertrand's postulate).
- Modular reduction API (`keyGenOfExponents_k₁_mod_p`, ..., `keyGenOfExponents_d₃_mod_p`,
  `enc_c₁_mod_p`, ..., `enc_c₃_mod_p`) showing that masking noise `r * p` vanishes modulo `p`.
- `alg2_m3_mod_n_congr_mod_p`: verifies that Algorithm 2's `m₃ := (m - m₁ - m₂) mod n` and
  Section 3.1's `m₃ := (m - m₁ - m₂) mod p` agree modulo `p`.
-/

public section

namespace Papers.arxiv_2605_15774

open Turing.MultiTapeTM

/-- Scheme parameters `(p, q, R₁, R₂)` from Section 2 (`main.tex:123`) and Section 3.1
(`main.tex:310-313`): distinct primes `p, q` with modulus `n = p * q` and sampling range
`[R₁, R₂)` of width `Δ = R₂ - R₁ > 0`. -/
@[ext]
structure Params where
  /-- Secret plaintext prime modulus `p`. -/
  p : ℕ
  /-- Hidden second prime factor `q` of `n = p * q`. -/
  q : ℕ
  /-- Primality of `p`. -/
  p_prime : p.Prime
  /-- Primality of `q`. -/
  q_prime : q.Prime
  /-- Distinctness of `p` and `q`. -/
  p_ne_q : p ≠ q
  /-- Lower sampling bound `R₁`. -/
  R₁ : ℕ
  /-- Upper sampling bound `R₂`. -/
  R₂ : ℕ
  /-- Strict ordering `R₁ < R₂` ensuring a nonempty sampling range `[R₁, R₂)`. -/
  R₁_lt_R₂ : R₁ < R₂

namespace Params

/-- Composite public modulus `n = p * q` (Algorithm 1, line 127). -/
def n (P : Params) : ℕ := P.p * P.q

/-- Width `Δ = R₂ - R₁` of the sampling range `[R₁, R₂)` (Section 3.1, line 313). -/
def Δ (P : Params) : ℕ := P.R₂ - P.R₁

/-- Element `R₁ + j ∈ [R₁, R₂)` indexed by `j : Fin P.Δ`. -/
def sampleRange (P : Params) (j : Fin P.Δ) : ℕ := P.R₁ + j.val

theorem n_eq (P : Params) : P.n = P.p * P.q := by unfold n; rfl

theorem Δ_eq (P : Params) : P.Δ = P.R₂ - P.R₁ := by unfold Δ; rfl

theorem sampleRange_eq (P : Params) (j : Fin P.Δ) : P.sampleRange j = P.R₁ + j.val := by
  unfold sampleRange; rfl

theorem p_pos (P : Params) : 0 < P.p := P.p_prime.pos

theorem q_pos (P : Params) : 0 < P.q := P.q_prime.pos

theorem p_two_le (P : Params) : 2 ≤ P.p := P.p_prime.two_le

theorem q_two_le (P : Params) : 2 ≤ P.q := P.q_prime.two_le

theorem n_pos (P : Params) : 0 < P.n := Nat.mul_pos P.p_pos P.q_pos

theorem Δ_pos (P : Params) : 0 < P.Δ := Nat.sub_pos_of_lt P.R₁_lt_R₂

theorem p_dvd_n (P : Params) : P.p ∣ P.n := dvd_mul_right P.p P.q

theorem q_dvd_n (P : Params) : P.q ∣ P.n := dvd_mul_left P.q P.p

theorem coprime_pq (P : Params) : Nat.Coprime P.p P.q :=
  (Nat.coprime_primes P.p_prime P.q_prime).mpr P.p_ne_q

theorem p_lt_n (P : Params) : P.p < P.n := by
  rw [n_eq]
  exact lt_mul_of_one_lt_right P.p_pos P.q_prime.one_lt

theorem q_lt_n (P : Params) : P.q < P.n := by
  rw [n_eq]
  exact lt_mul_of_one_lt_left P.q_pos P.p_prime.one_lt

theorem sampleRange_mem (P : Params) (j : Fin P.Δ) :
    P.R₁ ≤ P.sampleRange j ∧ P.sampleRange j < P.R₂ := by
  refine ⟨Nat.le_add_right P.R₁ j.val, ?_⟩
  have hj : j.val < P.R₂ - P.R₁ := by simpa only [Δ_eq] using j.isLt
  have hlt := P.R₁_lt_R₂
  rw [sampleRange_eq]
  omega

/-- The multiplicative group `(ZMod P.p)ˣ` is finite. -/
@[instance_reducible]
def fintypeUnitsP (P : Params) : Fintype (ZMod P.p)ˣ := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  infer_instance

/-- The multiplicative group `(ZMod P.p)ˣ` is nonempty. -/
theorem nonemptyUnitsP (P : Params) : Nonempty (ZMod P.p)ˣ := ⟨1⟩

/-- The sampling index set `Fin P.Δ` is nonempty. -/
theorem nonemptyFinΔ (P : Params) : Nonempty (Fin P.Δ) := ⟨⟨0, P.Δ_pos⟩⟩

end Params

/-- Asymptotic family of scheme parameters indexed by security parameter `λ : ℕ`, matching
Section 3.1 (`main.tex:311-313`): distinct primes `p, q` of bit-length at least `λ`, and sampling
width `Δ = R₂ - R₁ ≥ 2 ^ λ`. -/
structure PrimeFamily where
  /-- Parameters at security parameter `λ`. -/
  params : ℕ → Params
  /-- Prime `p` has at least `λ` bits for `λ ≥ 2`. -/
  p_ge : ∀ l, 2 ≤ l → 2 ^ (l - 1) ≤ (params l).p
  /-- Prime `q` has at least `λ` bits for `λ ≥ 2`. -/
  q_ge : ∀ l, 2 ≤ l → 2 ^ (l - 1) ≤ (params l).q
  /-- Sampling range width satisfies `Δ ≥ 2 ^ λ`. -/
  Δ_ge : ∀ l, 2 ^ l ≤ (params l).Δ

/-- Unconditional existence of a `PrimeFamily` whose primes satisfy `2 ^ l < p < 2 ^ (l + 1)`,
`2 ^ (l + 1) < q < 2 ^ (l + 2)` (so both are odd `≈ l`-bit primes for `l ≥ 2`), and whose
sampling range `[0, 2 ^ (2 * l))` has width `Δ = 2 ^ (2 * l) ≥ 2 ^ l`. -/
theorem PrimeFamily.exists_standard :
    ∃ F : PrimeFamily,
      (∀ l, 2 ≤ l → 2 ^ l < (F.params l).p ∧ (F.params l).p < 2 ^ (l + 1)) ∧
      (∀ l, 2 ≤ l → 2 ^ (l + 1) < (F.params l).q ∧ (F.params l).q < 2 ^ (l + 2)) ∧
      (∀ l, (F.params l).Δ = 2 ^ (2 * l)) := by
  have hBertrand : ∀ m : ℕ, 2 ≤ m → ∃ r : ℕ, r.Prime ∧ m < r ∧ r < 2 * m := by
    intro m hm
    obtain ⟨r, hr, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hne : r ≠ 2 * m := by
      intro heq
      subst heq
      have h2 : 2 ∣ 2 * m := dvd_mul_right 2 m
      rcases hr.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    exact ⟨r, hr, hlt, lt_of_le_of_ne hle hne⟩
  have hstep : ∀ l : ℕ, ∃ P : Params,
      (2 ≤ l → 2 ^ l < P.p ∧ P.p < 2 ^ (l + 1)) ∧
      (2 ≤ l → 2 ^ (l + 1) < P.q ∧ P.q < 2 ^ (l + 2)) ∧
      (2 ≤ l → 2 ^ (l - 1) ≤ P.p) ∧
      (2 ≤ l → 2 ^ (l - 1) ≤ P.q) ∧
      P.Δ = 2 ^ (2 * l) := by
    intro l
    by_cases hl : 2 ≤ l
    · have h2l : 2 ≤ 2 ^ l := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2l1 : 2 ≤ 2 ^ (l + 1) := by
        calc 2 ≤ 2 ^ l := h2l
          _ ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      obtain ⟨p, hp, hpl, hpu⟩ := hBertrand (2 ^ l) h2l
      obtain ⟨q, hq, hql, hqu⟩ := hBertrand (2 ^ (l + 1)) h2l1
      have hpu' : p < 2 ^ (l + 1) := by rwa [pow_succ, mul_comm]
      have hqu' : q < 2 ^ (l + 2) := by
        have : 2 * 2 ^ (l + 1) = 2 ^ (l + 2) := by ring
        rwa [this] at hqu
      have hpq : p ≠ q := ne_of_lt (lt_trans hpu' hql)
      have hpos : 0 < 2 ^ (2 * l) := pow_pos (by norm_num) _
      refine ⟨⟨p, q, hp, hq, hpq, 0, 2 ^ (2 * l), hpos⟩,
        fun _ ↦ ⟨hpl, hpu'⟩, fun _ ↦ ⟨hql, hqu'⟩, ?_, ?_, ?_⟩
      · intro _
        have hle : 2 ^ (l - 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact le_trans hle (le_of_lt hpl)
      · intro _
        have hle : 2 ^ (l - 1) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact le_trans hle (le_of_lt hql)
      · simp [Params.Δ_eq]
    · have hpos : 0 < 2 ^ (2 * l) := pow_pos (by norm_num) _
      refine ⟨⟨3, 5, by decide, by decide, by decide, 0, 2 ^ (2 * l), hpos⟩,
        fun h ↦ absurd h hl, fun h ↦ absurd h hl, fun h ↦ absurd h hl, fun h ↦ absurd h hl, ?_⟩
      simp [Params.Δ_eq]
  choose params hp hq hpge hqge hΔ using hstep
  refine ⟨⟨params, hpge, hqge, fun l ↦ ?_⟩, hp, hq, hΔ⟩
  rw [hΔ l]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Scalar and masking-noise randomness for Algorithm 1 (`KeyGen`, `main.tex:130-165`), separated
from the base `k` and exponents `(e₁, e₂, e₃)` so Proposition 2's exponent-hiding theorem can fix
arbitrary exponents `(e₁, e₂, e₃)` while sampling `(a₁, a₂, a₃, b₁, b₂, b₃)` and noises uniformly.
-/
@[ext]
structure ScalarNoiseRandomness (P : Params) where
  /-- Positional scalar `a₁ ∈ ℤ_p^*`. -/
  a₁ : (ZMod P.p)ˣ
  /-- Positional scalar `a₂ ∈ ℤ_p^*`. -/
  a₂ : (ZMod P.p)ˣ
  /-- Positional scalar `a₃ ∈ ℤ_p^*`. -/
  a₃ : (ZMod P.p)ˣ
  /-- Regulator scalar `b₁ ∈ ℤ_p^*`. -/
  b₁ : (ZMod P.p)ˣ
  /-- Regulator scalar `b₂ ∈ ℤ_p^*`. -/
  b₂ : (ZMod P.p)ˣ
  /-- Regulator scalar `b₃ ∈ ℤ_p^*`. -/
  b₃ : (ZMod P.p)ˣ
  /-- Masking noise index for position key `k₁`. -/
  rk₁ : Fin P.Δ
  /-- Masking noise index for position key `k₂`. -/
  rk₂ : Fin P.Δ
  /-- Masking noise index for position key `k₃`. -/
  rk₃ : Fin P.Δ
  /-- Masking noise index for exponent regulator `t₁`. -/
  rt₁ : Fin P.Δ
  /-- Masking noise index for exponent regulator `t₂`. -/
  rt₂ : Fin P.Δ
  /-- Masking noise index for exponent regulator `t₃`. -/
  rt₃ : Fin P.Δ
  /-- Masking noise index for exponent regulator `t₄`. -/
  rt₄ : Fin P.Δ
  /-- Masking noise index for exponent regulator `t₅`. -/
  rt₅ : Fin P.Δ
  /-- Masking noise index for exponent regulator `t₆`. -/
  rt₆ : Fin P.Δ

/-- Equivalence flattening `ScalarNoiseRandomness P` to a finite product type. -/
def ScalarNoiseRandomness.equivProd (P : Params) :
    ScalarNoiseRandomness P ≃
      ((ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ × (ZMod P.p)ˣ) ×
      (Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ × Fin P.Δ)
    where
  toFun r := ((r.a₁, r.a₂, r.a₃, r.b₁, r.b₂, r.b₃),
    (r.rk₁, r.rk₂, r.rk₃, r.rt₁, r.rt₂, r.rt₃, r.rt₄, r.rt₅, r.rt₆))
  invFun x := ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2,
    x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv x := by rcases x with ⟨⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _⟩⟩; rfl

/-- `ScalarNoiseRandomness P` is finite. -/
noncomputable instance instFintypeScalarNoiseRandomness (P : Params) :
    Fintype (ScalarNoiseRandomness P) := by
  let _ := P.fintypeUnitsP
  exact Fintype.ofEquiv _ (ScalarNoiseRandomness.equivProd P).symm

/-- `ScalarNoiseRandomness P` is nonempty. -/
instance instNonemptyScalarNoiseRandomness (P : Params) : Nonempty (ScalarNoiseRandomness P) := by
  let z : Fin P.Δ := ⟨0, P.Δ_pos⟩
  exact ⟨⟨1, 1, 1, 1, 1, 1, z, z, z, z, z, z, z, z, z⟩⟩

/-- Complete randomness for Algorithm 1 (`KeyGen`, `main.tex:119-176`). -/
@[ext]
structure KeyRandomness (P : Params) where
  /-- Secret base `k ∈ ℤ_p^*`. -/
  k : (ZMod P.p)ˣ
  /-- Secret exponent index `e₁` (representing `R₁ + e₁ ∈ [R₁, R₂)`). -/
  e₁ : Fin P.Δ
  /-- Secret exponent index `e₂` (representing `R₁ + e₂ ∈ [R₁, R₂)`). -/
  e₂ : Fin P.Δ
  /-- Secret exponent index `e₃` (representing `R₁ + e₃ ∈ [R₁, R₂)`). -/
  e₃ : Fin P.Δ
  /-- Coefficient scalars and masking noises. -/
  scalarNoise : ScalarNoiseRandomness P

/-- Equivalence flattening `KeyRandomness P` to a finite product type. -/
def KeyRandomness.equivProd (P : Params) :
    KeyRandomness P ≃ ((ZMod P.p)ˣ × Fin P.Δ × Fin P.Δ × Fin P.Δ) × ScalarNoiseRandomness P where
  toFun r := ((r.k, r.e₁, r.e₂, r.e₃), r.scalarNoise)
  invFun x := ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2⟩
  left_inv r := by cases r; rfl
  right_inv x := by rcases x with ⟨⟨_, _, _, _⟩, _⟩; rfl

/-- `KeyRandomness P` is finite. -/
noncomputable instance instFintypeKeyRandomness (P : Params) : Fintype (KeyRandomness P) := by
  let _ := P.fintypeUnitsP
  exact Fintype.ofEquiv _ (KeyRandomness.equivProd P).symm

/-- `KeyRandomness P` is nonempty. -/
instance instNonemptyKeyRandomness (P : Params) : Nonempty (KeyRandomness P) := by
  let z : Fin P.Δ := ⟨0, P.Δ_pos⟩
  exact ⟨⟨1, z, z, z, Classical.arbitrary _⟩⟩

/-- Secret key output by Algorithm 1 (`main.tex:124`) together with the decryption parameters
required by Algorithm 3 (`main.tex:210-212`). -/
@[ext]
structure SecretKey where
  /-- Prime modulus `p`. -/
  p : ℕ
  /-- Position key `k₁ ∈ ℤ_n`. -/
  k₁ : ℕ
  /-- Position key `k₂ ∈ ℤ_n`. -/
  k₂ : ℕ
  /-- Position key `k₃ ∈ ℤ_n`. -/
  k₃ : ℕ
  /-- Modular inverse `k₁⁻¹ mod p`. -/
  k₁Inv : ℕ
  /-- Modular inverse `k₂⁻¹ mod p`. -/
  k₂Inv : ℕ
  /-- Modular inverse `k₃⁻¹ mod p`. -/
  k₃Inv : ℕ
  deriving DecidableEq

/-- Public key `(n, t₁, …, t₆, d₁, d₂, d₃)` output by Algorithm 1 (`main.tex:125, 174`). -/
@[ext]
structure PublicKey where
  /-- Composite modulus `n = p * q`. -/
  n : ℕ
  /-- Exponent regulator `t₁ ∈ ℤ_n` targeting `P₂` from `P₁ × P₁`. -/
  t₁ : ℕ
  /-- Exponent regulator `t₂ ∈ ℤ_n` targeting `P₃` from `P₂ × P₂`. -/
  t₂ : ℕ
  /-- Exponent regulator `t₃ ∈ ℤ_n` targeting `P₁` from `P₃ × P₃`. -/
  t₃ : ℕ
  /-- Exponent regulator `t₄ ∈ ℤ_n` targeting `P₃` from `P₁ × P₂`. -/
  t₄ : ℕ
  /-- Exponent regulator `t₅ ∈ ℤ_n` targeting `P₂` from `P₁ × P₃`. -/
  t₅ : ℕ
  /-- Exponent regulator `t₆ ∈ ℤ_n` targeting `P₁` from `P₂ × P₃`. -/
  t₆ : ℕ
  /-- Coefficient regulator `d₁ ∈ ℤ_p` normalizing position `P₁`. -/
  d₁ : ℕ
  /-- Coefficient regulator `d₂ ∈ ℤ_p` normalizing position `P₂`. -/
  d₂ : ℕ
  /-- Coefficient regulator `d₃ ∈ ℤ_p` normalizing position `P₃`. -/
  d₃ : ℕ
  deriving DecidableEq

/-- Key pair `(sk, pk)` output by Algorithm 1 (`KeyGen`). -/
@[ext]
structure KeyPair where
  /-- Secret key component. -/
  sk : SecretKey
  /-- Public key component. -/
  pk : PublicKey
  deriving DecidableEq

/-- Three-fragment ciphertext `(c₁, c₂, c₃) ∈ ℤ_n³` (Algorithms 2–5, `main.tex:187-275`). -/
@[ext]
structure Ciphertext where
  /-- Fragment at position `P₁`. -/
  c₁ : ℕ
  /-- Fragment at position `P₂`. -/
  c₂ : ℕ
  /-- Fragment at position `P₃`. -/
  c₃ : ℕ
  deriving DecidableEq

/-- Encryption randomness `(m₁, m₂, r₁, r₂, r₃)` for Algorithm 2 (`main.tex:189-197`) and
Section 3.1 (`main.tex:314`): random nonzero fragments `m₁, m₂ ∈ ℤ_p^*` and masking noises
`r₁, r₂, r₃ ∈ [R₁, R₂)`. -/
@[ext]
structure EncRandomness (P : Params) where
  /-- First plaintext fragment `m₁ ∈ ℤ_p^*`. -/
  m₁ : (ZMod P.p)ˣ
  /-- Second plaintext fragment `m₂ ∈ ℤ_p^*`. -/
  m₂ : (ZMod P.p)ˣ
  /-- Masking noise index for `c₁`. -/
  r₁ : Fin P.Δ
  /-- Masking noise index for `c₂`. -/
  r₂ : Fin P.Δ
  /-- Masking noise index for `c₃`. -/
  r₃ : Fin P.Δ

/-- Equivalence flattening `EncRandomness P` to a finite product type. -/
def EncRandomness.equivProd (P : Params) :
    EncRandomness P ≃ ((ZMod P.p)ˣ × (ZMod P.p)ˣ) × (Fin P.Δ × Fin P.Δ × Fin P.Δ) where
  toFun ρ := ((ρ.m₁, ρ.m₂), (ρ.r₁, ρ.r₂, ρ.r₃))
  invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv ρ := by cases ρ; rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; rfl

/-- `EncRandomness P` is finite. -/
noncomputable instance instFintypeEncRandomness (P : Params) : Fintype (EncRandomness P) := by
  let _ := P.fintypeUnitsP
  exact Fintype.ofEquiv _ (EncRandomness.equivProd P).symm

/-- `EncRandomness P` is nonempty. -/
instance instNonemptyEncRandomness (P : Params) : Nonempty (EncRandomness P) := by
  let z : Fin P.Δ := ⟨0, P.Δ_pos⟩
  exact ⟨⟨1, 1, z, z, z⟩⟩

/-! ### Bitstring Encodings for Multi-Tape Turing Machine Polynomial Time -/

/-- Nested 10-tuple type underlying `PublicKey`. -/
abbrev PublicKeyTuple : Type :=
  ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Tuple encoding of `PublicKeyTuple` using binary natural encodings `encNat`. -/
abbrev encPublicKeyTuple : PublicKeyTuple ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))))))

/-- Bijection between `PublicKey` and `PublicKeyTuple`. -/
def publicKeyToTuple : PublicKey ≃ PublicKeyTuple where
  toFun pk := (pk.n, pk.t₁, pk.t₂, pk.t₃, pk.t₄, pk.t₅, pk.t₆, pk.d₁, pk.d₂, pk.d₃)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2⟩
  left_inv pk := by cases pk; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _, _, _⟩; rfl

/-- Canonical binary bitstring encoding of `PublicKey`. -/
def encPublicKey : PublicKey ↪ List Bool :=
  publicKeyToTuple.toEmbedding.trans encPublicKeyTuple

/-- Bijection between `Ciphertext` and `ℕ × ℕ × ℕ`. -/
def ciphertextToTuple : Ciphertext ≃ ℕ × ℕ × ℕ where
  toFun c := (c.c₁, c.c₂, c.c₃)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

/-- Canonical binary bitstring encoding of `Ciphertext`. -/
def encCiphertext : Ciphertext ↪ List Bool :=
  ciphertextToTuple.toEmbedding.trans encNat3

/-! ### Algorithms 1–5 (`main.tex:119-277`) -/

/-- Auxiliary scalar `b₄ = a₂ · b₂ · a₁⁻¹ mod p` (Algorithm 1, line 132). -/
def scalarB4 (P : Params) (s : ScalarNoiseRandomness P) : (ZMod P.p)ˣ :=
  s.a₂ * s.b₂ * s.a₁⁻¹

/-- Auxiliary scalar `b₅ = a₁ · b₁ · a₃⁻¹ mod p` (Algorithm 1, line 134). -/
def scalarB5 (P : Params) (s : ScalarNoiseRandomness P) : (ZMod P.p)ˣ :=
  s.a₁ * s.b₁ * s.a₃⁻¹

/-- Auxiliary scalar `b₆ = a₃ · b₃ · a₂⁻¹ mod p` (Algorithm 1, line 136). -/
def scalarB6 (P : Params) (s : ScalarNoiseRandomness P) : (ZMod P.p)ˣ :=
  s.a₃ * s.b₃ * s.a₂⁻¹

/-- Embed a residue `u ∈ (ZMod P.p)ˣ` into `ℤ_n` with additive masking noise `r * p`
(Algorithm 1, lines 144, 149–164). -/
def maskModN (P : Params) (u : (ZMod P.p)ˣ) (r : Fin P.Δ) : ℕ :=
  ((u : ZMod P.p).val + P.sampleRange r * P.p) % P.n

/-- Deterministic core of Algorithm 1 (`KeyGen`, `main.tex:119-176`) given base `k ∈ ℤ_p^*`,
exponents `e₁, e₂, e₃ : ℤ`, and scalar/noise randomness `s`. -/
def keyGenOfExponents (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) : KeyPair :=
  let k₁u : (ZMod P.p)ˣ := s.a₁ * k ^ e₁
  let k₂u : (ZMod P.p)ˣ := s.a₂ * k ^ e₂
  let k₃u : (ZMod P.p)ˣ := s.a₃ * k ^ e₃
  let t₁u : (ZMod P.p)ˣ := s.b₁ * k ^ (e₂ - 2 * e₁)
  let t₂u : (ZMod P.p)ˣ := s.b₂ * k ^ (e₃ - 2 * e₂)
  let t₃u : (ZMod P.p)ˣ := s.b₃ * k ^ (e₁ - 2 * e₃)
  let t₄u : (ZMod P.p)ˣ := scalarB4 P s * k ^ (e₃ - e₁ - e₂)
  let t₅u : (ZMod P.p)ˣ := scalarB5 P s * k ^ (e₂ - e₁ - e₃)
  let t₆u : (ZMod P.p)ˣ := scalarB6 P s * k ^ (e₁ - e₂ - e₃)
  let d₁u : (ZMod P.p)ˣ := s.a₁ * (s.a₃ ^ 2 * s.b₃)⁻¹
  let d₂u : (ZMod P.p)ˣ := s.a₂ * (s.a₁ ^ 2 * s.b₁)⁻¹
  let d₃u : (ZMod P.p)ˣ := s.a₃ * (s.a₂ ^ 2 * s.b₂)⁻¹
  { sk :=
      { p := P.p
        k₁ := maskModN P k₁u s.rk₁
        k₂ := maskModN P k₂u s.rk₂
        k₃ := maskModN P k₃u s.rk₃
        k₁Inv := ((k₁u⁻¹ : (ZMod P.p)ˣ) : ZMod P.p).val
        k₂Inv := ((k₂u⁻¹ : (ZMod P.p)ˣ) : ZMod P.p).val
        k₃Inv := ((k₃u⁻¹ : (ZMod P.p)ˣ) : ZMod P.p).val }
    pk :=
      { n := P.n
        t₁ := maskModN P t₁u s.rt₁
        t₂ := maskModN P t₂u s.rt₂
        t₃ := maskModN P t₃u s.rt₃
        t₄ := maskModN P t₄u s.rt₄
        t₅ := maskModN P t₅u s.rt₅
        t₆ := maskModN P t₆u s.rt₆
        d₁ := (d₁u : ZMod P.p).val
        d₂ := (d₂u : ZMod P.p).val
        d₃ := (d₃u : ZMod P.p).val } }

/-- Algorithm 1 (`KeyGen`, `main.tex:119-176`) applied to full randomness `r : KeyRandomness P`. -/
def keyGen (P : Params) (r : KeyRandomness P) : KeyPair :=
  keyGenOfExponents P r.k (P.sampleRange r.e₁ : ℤ) (P.sampleRange r.e₂ : ℤ)
    (P.sampleRange r.e₃ : ℤ) r.scalarNoise

/-- Probabilistic Algorithm 1 (`KeyGen`) distribution over uniform `KeyRandomness P`. -/
noncomputable def keyGenPMF (P : Params) : PMF KeyPair :=
  (Cslib.Probability.PMF.uniformOfFintype (KeyRandomness P)).map (keyGen P)

/-- Probabilistic `KeyGen` distribution with fixed base `k` and exponents `(e₁, e₂, e₃)` over
uniform scalar and noise randomness `ScalarNoiseRandomness P`. -/
noncomputable def keyGenPMFOfExponents (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ) :
    PMF KeyPair :=
  (Cslib.Probability.PMF.uniformOfFintype (ScalarNoiseRandomness P)).map
    (keyGenOfExponents P k e₁ e₂ e₃)

/-- Algorithm 2 (`Enc`, `main.tex:182-201` and Section 3.1, `main.tex:314-319`): deterministic
encryption of plaintext `m ∈ ℤ_p` under secret key `sk` and randomness `ρ`. -/
def enc (P : Params) (sk : SecretKey) (m : ZMod P.p) (ρ : EncRandomness P) : Ciphertext :=
  let m₁Val : ℕ := ((ρ.m₁ : (ZMod P.p)ˣ) : ZMod P.p).val
  let m₂Val : ℕ := ((ρ.m₂ : (ZMod P.p)ˣ) : ZMod P.p).val
  let m₃Val : ℕ := (m - (ρ.m₁ : ZMod P.p) - (ρ.m₂ : ZMod P.p)).val
  { c₁ := (m₁Val * sk.k₁ + P.sampleRange ρ.r₁ * P.p) % P.n
    c₂ := (m₂Val * sk.k₂ + P.sampleRange ρ.r₂ * P.p) % P.n
    c₃ := (m₃Val * sk.k₃ + P.sampleRange ρ.r₃ * P.p) % P.n }

/-- Probabilistic Algorithm 2 (`Enc`) distribution over uniform `EncRandomness P`. -/
noncomputable def encPMF (P : Params) (sk : SecretKey) (m : ZMod P.p) : PMF Ciphertext :=
  (Cslib.Probability.PMF.uniformOfFintype (EncRandomness P)).map (enc P sk m)

/-- Algorithm 3 (`Dec`, `main.tex:207-223`) returning the canonical representative in
`{0, …, p - 1}`. -/
def decNat (sk : SecretKey) (c : Ciphertext) : ℕ :=
  ((c.c₁ * sk.k₁Inv % sk.p) + (c.c₂ * sk.k₂Inv % sk.p) + (c.c₃ * sk.k₃Inv % sk.p)) % sk.p

/-- Algorithm 3 (`Dec`, `main.tex:207-223`) returning the decrypted plaintext in `ℤ_p`. -/
def dec (P : Params) (sk : SecretKey) (c : Ciphertext) : ZMod P.p :=
  (decNat sk c : ZMod P.p)

/-- Algorithm 4 (`HAdd`, `main.tex:229-242`): cloud-side homomorphic addition modulo `n`. -/
def hadd (n : ℕ) (c c' : Ciphertext) : Ciphertext :=
  { c₁ := (c.c₁ + c'.c₁) % n
    c₂ := (c.c₂ + c'.c₂) % n
    c₃ := (c.c₃ + c'.c₃) % n }

/-- Algorithm 5 (`HMul`, `main.tex:248-277`): cloud-side homomorphic multiplication using the
public regulators `t₁, …, t₆` and `d₁, d₂, d₃` modulo `n`. -/
def hmul (pk : PublicKey) (c c' : Ciphertext) : Ciphertext :=
  { c₁ := ((c.c₃ * c'.c₃ * pk.t₃ + c.c₂ * c'.c₃ * pk.t₆ + c.c₃ * c'.c₂ * pk.t₆) * pk.d₁) % pk.n
    c₂ := ((c.c₁ * c'.c₁ * pk.t₁ + c.c₁ * c'.c₃ * pk.t₅ + c.c₃ * c'.c₁ * pk.t₅) * pk.d₂) % pk.n
    c₃ := ((c.c₂ * c'.c₂ * pk.t₂ + c.c₁ * c'.c₂ * pk.t₄ + c.c₂ * c'.c₁ * pk.t₄) * pk.d₃) % pk.n }

/-! ### Modular Reduction API -/

theorem natCast_mod_n_eq_zmod_p (P : Params) (x : ℕ) :
    ((x % P.n : ℕ) : ZMod P.p) = (x : ZMod P.p) := by
  have h : x % P.n ≡ x [MOD P.p] :=
    (Nat.mod_modEq x P.n).of_dvd P.p_dvd_n
  exact (ZMod.natCast_eq_natCast_iff _ _ P.p).mpr h

theorem maskModN_mod_p (P : Params) (u : (ZMod P.p)ˣ) (r : Fin P.Δ) :
    ((maskModN P u r : ℕ) : ZMod P.p) = (u : ZMod P.p) := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  unfold maskModN
  rw [natCast_mod_n_eq_zmod_p, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
    ZMod.natCast_zmod_val]

theorem maskModN_lt_n (P : Params) (u : (ZMod P.p)ˣ) (r : Fin P.Δ) :
    maskModN P u r < P.n :=
  Nat.mod_lt _ P.n_pos

theorem zmod_unit_ne_zero (P : Params) (u : (ZMod P.p)ˣ) : (u : ZMod P.p) ≠ 0 := by
  have : Fact P.p.Prime := ⟨P.p_prime⟩
  exact u.ne_zero

theorem not_p_dvd_maskModN (P : Params) (u : (ZMod P.p)ˣ) (r : Fin P.Δ) :
    ¬ P.p ∣ maskModN P u r := by
  intro hdvd
  have hzero : ((maskModN P u r : ℕ) : ZMod P.p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [maskModN_mod_p] at hzero
  exact zmod_unit_ne_zero P u hzero

theorem not_p_dvd_unit_val (P : Params) (u : (ZMod P.p)ˣ) :
    ¬ P.p ∣ (u : ZMod P.p).val := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  intro hdvd
  have hzero : (((u : ZMod P.p).val : ℕ) : ZMod P.p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [ZMod.natCast_zmod_val] at hzero
  exact zmod_unit_ne_zero P u hzero

theorem keyGenOfExponents_sk_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (keyGenOfExponents P k e₁ e₂ e₃ s).sk.p = P.p := by
  unfold keyGenOfExponents; rfl

theorem keyGenOfExponents_pk_n (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (keyGenOfExponents P k e₁ e₂ e₃ s).pk.n = P.n := by
  unfold keyGenOfExponents; rfl

theorem keyGenOfExponents_k₁_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₁ : ℕ) : ZMod P.p) =
      ((s.a₁ * k ^ e₁ : (ZMod P.p)ˣ) : ZMod P.p) :=
  maskModN_mod_p P _ s.rk₁

theorem keyGenOfExponents_k₂_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₂ : ℕ) : ZMod P.p) =
      ((s.a₂ * k ^ e₂ : (ZMod P.p)ˣ) : ZMod P.p) :=
  maskModN_mod_p P _ s.rk₂

theorem keyGenOfExponents_k₃_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₃ : ℕ) : ZMod P.p) =
      ((s.a₃ * k ^ e₃ : (ZMod P.p)ˣ) : ZMod P.p) :=
  maskModN_mod_p P _ s.rk₃

theorem keyGenOfExponents_k₁Inv_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₁Inv : ℕ) : ZMod P.p) =
      (((s.a₁ * k ^ e₁ : (ZMod P.p)ˣ)⁻¹ : (ZMod P.p)ˣ) : ZMod P.p) := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  exact ZMod.natCast_zmod_val _

theorem keyGenOfExponents_k₂Inv_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₂Inv : ℕ) : ZMod P.p) =
      (((s.a₂ * k ^ e₂ : (ZMod P.p)ˣ)⁻¹ : (ZMod P.p)ˣ) : ZMod P.p) := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  exact ZMod.natCast_zmod_val _

theorem keyGenOfExponents_k₃Inv_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₃Inv : ℕ) : ZMod P.p) =
      (((s.a₃ * k ^ e₃ : (ZMod P.p)ˣ)⁻¹ : (ZMod P.p)ˣ) : ZMod P.p) := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  exact ZMod.natCast_zmod_val _

theorem keyGenOfExponents_t₁_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₁ : ℕ) : ZMod P.p) =
      ((s.b₁ * k ^ (e₂ - 2 * e₁) : (ZMod P.p)ˣ) : ZMod P.p) :=
  maskModN_mod_p P _ s.rt₁

theorem keyGenOfExponents_t₂_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₂ : ℕ) : ZMod P.p) =
      ((s.b₂ * k ^ (e₃ - 2 * e₂) : (ZMod P.p)ˣ) : ZMod P.p) :=
  maskModN_mod_p P _ s.rt₂

theorem keyGenOfExponents_t₃_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₃ : ℕ) : ZMod P.p) =
      ((s.b₃ * k ^ (e₁ - 2 * e₃) : (ZMod P.p)ˣ) : ZMod P.p) :=
  maskModN_mod_p P _ s.rt₃

theorem keyGenOfExponents_t₄_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₄ : ℕ) : ZMod P.p) =
      ((scalarB4 P s * k ^ (e₃ - e₁ - e₂) : (ZMod P.p)ˣ) : ZMod P.p) :=
  maskModN_mod_p P _ s.rt₄

theorem keyGenOfExponents_t₅_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₅ : ℕ) : ZMod P.p) =
      ((scalarB5 P s * k ^ (e₂ - e₁ - e₃) : (ZMod P.p)ˣ) : ZMod P.p) :=
  maskModN_mod_p P _ s.rt₅

theorem keyGenOfExponents_t₆_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₆ : ℕ) : ZMod P.p) =
      ((scalarB6 P s * k ^ (e₁ - e₂ - e₃) : (ZMod P.p)ˣ) : ZMod P.p) :=
  maskModN_mod_p P _ s.rt₆

theorem keyGenOfExponents_d₁_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).pk.d₁ : ℕ) : ZMod P.p) =
      ((s.a₁ * (s.a₃ ^ 2 * s.b₃)⁻¹ : (ZMod P.p)ˣ) : ZMod P.p) := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  exact ZMod.natCast_zmod_val _

theorem keyGenOfExponents_d₂_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).pk.d₂ : ℕ) : ZMod P.p) =
      ((s.a₂ * (s.a₁ ^ 2 * s.b₁)⁻¹ : (ZMod P.p)ˣ) : ZMod P.p) := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  exact ZMod.natCast_zmod_val _

theorem keyGenOfExponents_d₃_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).pk.d₃ : ℕ) : ZMod P.p) =
      ((s.a₃ * (s.a₂ ^ 2 * s.b₂)⁻¹ : (ZMod P.p)ˣ) : ZMod P.p) := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  exact ZMod.natCast_zmod_val _

theorem keyGenOfExponents_k₁_mul_k₁Inv (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₁ : ℕ) : ZMod P.p) *
      (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₁Inv : ℕ) : ZMod P.p) = 1 := by
  rw [keyGenOfExponents_k₁_mod_p, keyGenOfExponents_k₁Inv_mod_p, ← Units.val_mul, mul_inv_cancel,
    Units.val_one]

theorem keyGenOfExponents_k₂_mul_k₂Inv (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₂ : ℕ) : ZMod P.p) *
      (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₂Inv : ℕ) : ZMod P.p) = 1 := by
  rw [keyGenOfExponents_k₂_mod_p, keyGenOfExponents_k₂Inv_mod_p, ← Units.val_mul, mul_inv_cancel,
    Units.val_one]

theorem keyGenOfExponents_k₃_mul_k₃Inv (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₃ : ℕ) : ZMod P.p) *
      (((keyGenOfExponents P k e₁ e₂ e₃ s).sk.k₃Inv : ℕ) : ZMod P.p) = 1 := by
  rw [keyGenOfExponents_k₃_mod_p, keyGenOfExponents_k₃Inv_mod_p, ← Units.val_mul, mul_inv_cancel,
    Units.val_one]

theorem enc_c₁_mod_p (P : Params) (sk : SecretKey) (m : ZMod P.p) (ρ : EncRandomness P) :
    (((enc P sk m ρ).c₁ : ℕ) : ZMod P.p) = (ρ.m₁ : ZMod P.p) * (sk.k₁ : ZMod P.p) := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  unfold enc
  rw [natCast_mod_n_eq_zmod_p, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, add_zero, ZMod.natCast_zmod_val]

theorem enc_c₂_mod_p (P : Params) (sk : SecretKey) (m : ZMod P.p) (ρ : EncRandomness P) :
    (((enc P sk m ρ).c₂ : ℕ) : ZMod P.p) = (ρ.m₂ : ZMod P.p) * (sk.k₂ : ZMod P.p) := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  unfold enc
  rw [natCast_mod_n_eq_zmod_p, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, add_zero, ZMod.natCast_zmod_val]

theorem enc_c₃_mod_p (P : Params) (sk : SecretKey) (m : ZMod P.p) (ρ : EncRandomness P) :
    (((enc P sk m ρ).c₃ : ℕ) : ZMod P.p) =
      (m - (ρ.m₁ : ZMod P.p) - (ρ.m₂ : ZMod P.p)) * (sk.k₃ : ZMod P.p) := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  unfold enc
  rw [natCast_mod_n_eq_zmod_p, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, add_zero, ZMod.natCast_zmod_val]

/-- Algorithm 2 (line 190) writes `m₃ ← (m - m₁ - m₂) mod n`, whereas Section 3.1 (line 314)
writes `m₃ := m - m₁ - m₂ mod p`. Since `p ∣ n`, both yield the identical residue in `ℤ_p`. -/
theorem alg2_m3_mod_n_congr_mod_p (P : Params) (m m₁ m₂ : ZMod P.p) :
    ((((m.val + 2 * P.n - m₁.val - m₂.val) % P.n : ℕ) : ZMod P.p)) = m - m₁ - m₂ := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  have hm₁ : m₁.val < P.n := lt_trans m₁.val_lt P.p_lt_n
  have hm₂ : m₂.val < P.n := lt_trans m₂.val_lt P.p_lt_n
  rw [natCast_mod_n_eq_zmod_p]
  have hsub : m₁.val + m₂.val ≤ m.val + 2 * P.n := by omega
  have hcast : ((m.val + 2 * P.n - m₁.val - m₂.val : ℕ) : ZMod P.p) =
      (m.val : ZMod P.p) + (2 * P.n : ℕ) - (m₁.val : ZMod P.p) - (m₂.val : ZMod P.p) := by
    rw [Nat.sub_sub, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_add, sub_sub]
  rw [hcast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hn0 : ((2 * P.n : ℕ) : ZMod P.p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right P.p_dvd_n 2)
  rw [hn0, add_zero]

theorem dec_eq_sum (P : Params) (sk : SecretKey) (hp : sk.p = P.p) (c : Ciphertext) :
    dec P sk c =
      (c.c₁ : ZMod P.p) * (sk.k₁Inv : ZMod P.p) +
      (c.c₂ : ZMod P.p) * (sk.k₂Inv : ZMod P.p) +
      (c.c₃ : ZMod P.p) * (sk.k₃Inv : ZMod P.p) := by
  unfold dec decNat
  rw [hp]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]

theorem decNat_lt_p (sk : SecretKey) (hp : 0 < sk.p) (c : Ciphertext) :
    decNat sk c < sk.p :=
  Nat.mod_lt _ hp

theorem keyGen_eq (P : Params) (r : KeyRandomness P) :
    keyGen P r = keyGenOfExponents P r.k (P.sampleRange r.e₁ : ℤ) (P.sampleRange r.e₂ : ℤ)
      (P.sampleRange r.e₃ : ℤ) r.scalarNoise := by
  unfold keyGen; rfl

theorem scalarB4_eq (P : Params) (s : ScalarNoiseRandomness P) :
    scalarB4 P s = s.a₂ * s.b₂ * s.a₁⁻¹ := by
  unfold scalarB4; rfl

theorem scalarB5_eq (P : Params) (s : ScalarNoiseRandomness P) :
    scalarB5 P s = s.a₁ * s.b₁ * s.a₃⁻¹ := by
  unfold scalarB5; rfl

theorem scalarB6_eq (P : Params) (s : ScalarNoiseRandomness P) :
    scalarB6 P s = s.a₃ * s.b₃ * s.a₂⁻¹ := by
  unfold scalarB6; rfl

theorem dec_eq_cast_decNat (P : Params) (sk : SecretKey) (c : Ciphertext) :
    dec P sk c = (decNat sk c : ZMod P.p) := by
  unfold dec; rfl

theorem hadd_c₁ (n : ℕ) (c c' : Ciphertext) : (hadd n c c').c₁ = (c.c₁ + c'.c₁) % n := by
  unfold hadd; rfl

theorem hadd_c₂ (n : ℕ) (c c' : Ciphertext) : (hadd n c c').c₂ = (c.c₂ + c'.c₂) % n := by
  unfold hadd; rfl

theorem hadd_c₃ (n : ℕ) (c c' : Ciphertext) : (hadd n c c').c₃ = (c.c₃ + c'.c₃) % n := by
  unfold hadd; rfl

theorem hmul_c₁ (pk : PublicKey) (c c' : Ciphertext) :
    (hmul pk c c').c₁ =
      ((c.c₃ * c'.c₃ * pk.t₃ + c.c₂ * c'.c₃ * pk.t₆ + c.c₃ * c'.c₂ * pk.t₆) * pk.d₁) % pk.n := by
  unfold hmul; rfl

theorem hmul_c₂ (pk : PublicKey) (c c' : Ciphertext) :
    (hmul pk c c').c₂ =
      ((c.c₁ * c'.c₁ * pk.t₁ + c.c₁ * c'.c₃ * pk.t₅ + c.c₃ * c'.c₁ * pk.t₅) * pk.d₂) % pk.n := by
  unfold hmul; rfl

theorem hmul_c₃ (pk : PublicKey) (c c' : Ciphertext) :
    (hmul pk c c').c₃ =
      ((c.c₂ * c'.c₂ * pk.t₂ + c.c₁ * c'.c₂ * pk.t₄ + c.c₂ * c'.c₁ * pk.t₄) * pk.d₃) % pk.n := by
  unfold hmul; rfl

theorem enc_c₁_eq (P : Params) (sk : SecretKey) (m : ZMod P.p) (ρ : EncRandomness P) :
    (enc P sk m ρ).c₁ = (((ρ.m₁ : ZMod P.p).val) * sk.k₁ + P.sampleRange ρ.r₁ * P.p) % P.n := by
  unfold enc; rfl

theorem enc_c₂_eq (P : Params) (sk : SecretKey) (m : ZMod P.p) (ρ : EncRandomness P) :
    (enc P sk m ρ).c₂ = (((ρ.m₂ : ZMod P.p).val) * sk.k₂ + P.sampleRange ρ.r₂ * P.p) % P.n := by
  unfold enc; rfl

theorem enc_c₃_eq (P : Params) (sk : SecretKey) (m : ZMod P.p) (ρ : EncRandomness P) :
    (enc P sk m ρ).c₃ =
      ((m - (ρ.m₁ : ZMod P.p) - (ρ.m₂ : ZMod P.p)).val * sk.k₃ + P.sampleRange ρ.r₃ * P.p) %
        P.n := by
  unfold enc; rfl

theorem enc_c₁_lt_n (P : Params) (sk : SecretKey) (m : ZMod P.p) (ρ : EncRandomness P) :
    (enc P sk m ρ).c₁ < P.n := by
  rw [enc_c₁_eq]; exact Nat.mod_lt _ P.n_pos

theorem enc_c₂_lt_n (P : Params) (sk : SecretKey) (m : ZMod P.p) (ρ : EncRandomness P) :
    (enc P sk m ρ).c₂ < P.n := by
  rw [enc_c₂_eq]; exact Nat.mod_lt _ P.n_pos

theorem enc_c₃_lt_n (P : Params) (sk : SecretKey) (m : ZMod P.p) (ρ : EncRandomness P) :
    (enc P sk m ρ).c₃ < P.n := by
  rw [enc_c₃_eq]; exact Nat.mod_lt _ P.n_pos

theorem keyGenOfExponents_t₁_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₁ =
      maskModN P (s.b₁ * k ^ (e₂ - 2 * e₁)) s.rt₁ := by
  unfold keyGenOfExponents; rfl

theorem keyGenOfExponents_t₂_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₂ =
      maskModN P (s.b₂ * k ^ (e₃ - 2 * e₂)) s.rt₂ := by
  unfold keyGenOfExponents; rfl

theorem keyGenOfExponents_t₃_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₃ =
      maskModN P (s.b₃ * k ^ (e₁ - 2 * e₃)) s.rt₃ := by
  unfold keyGenOfExponents; rfl

theorem keyGenOfExponents_t₄_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₄ =
      maskModN P (scalarB4 P s * k ^ (e₃ - e₁ - e₂)) s.rt₄ := by
  unfold keyGenOfExponents; rfl

theorem keyGenOfExponents_t₅_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₅ =
      maskModN P (scalarB5 P s * k ^ (e₂ - e₁ - e₃)) s.rt₅ := by
  unfold keyGenOfExponents; rfl

theorem keyGenOfExponents_t₆_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (keyGenOfExponents P k e₁ e₂ e₃ s).pk.t₆ =
      maskModN P (scalarB6 P s * k ^ (e₁ - e₂ - e₃)) s.rt₆ := by
  unfold keyGenOfExponents; rfl

theorem keyGenOfExponents_d₁_lt_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (keyGenOfExponents P k e₁ e₂ e₃ s).pk.d₁ < P.p := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  unfold keyGenOfExponents
  exact ZMod.val_lt _

theorem maskModN_eq (P : Params) (u : (ZMod P.p)ˣ) (r : Fin P.Δ) :
    maskModN P u r = ((u : ZMod P.p).val + P.sampleRange r * P.p) % P.n := by
  unfold maskModN; rfl

theorem keyGenPMF_eq (P : Params) :
    keyGenPMF P = (Cslib.Probability.PMF.uniformOfFintype (KeyRandomness P)).map (keyGen P) := by
  unfold keyGenPMF; rfl

theorem keyGenPMFOfExponents_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ) :
    keyGenPMFOfExponents P k e₁ e₂ e₃ =
      (Cslib.Probability.PMF.uniformOfFintype (ScalarNoiseRandomness P)).map
        (keyGenOfExponents P k e₁ e₂ e₃) := by
  unfold keyGenPMFOfExponents; rfl

theorem encPMF_eq (P : Params) (sk : SecretKey) (m : ZMod P.p) :
    encPMF P sk m = (Cslib.Probability.PMF.uniformOfFintype (EncRandomness P)).map
      (enc P sk m) := by
  unfold encPMF; rfl

theorem encPublicKey_apply (pk : PublicKey) :
    encPublicKey pk = encPublicKeyTuple (publicKeyToTuple pk) := by
  unfold encPublicKey; rfl

theorem encCiphertext_apply (c : Ciphertext) :
    encCiphertext c = encNat3 (ciphertextToTuple c) := by
  unfold encCiphertext; rfl

theorem publicKeyToTuple_apply (pk : PublicKey) :
    publicKeyToTuple pk =
      (pk.n, pk.t₁, pk.t₂, pk.t₃, pk.t₄, pk.t₅, pk.t₆, pk.d₁, pk.d₂, pk.d₃) := by
  unfold publicKeyToTuple; rfl

theorem ciphertextToTuple_apply (c : Ciphertext) :
    ciphertextToTuple c = (c.c₁, c.c₂, c.c₃) := by
  unfold ciphertextToTuple; rfl

/-- Two calls to `keyGenOfExponents` produce the identical `KeyPair` whenever their underlying
unit residues in `(ZMod P.p)ˣ` and noise indices coincide. -/
theorem keyGenOfExponents_eq_of_units (P : Params)
    (k k' : (ZMod P.p)ˣ) (e₁ e₂ e₃ e₁' e₂' e₃' : ℤ)
    (s s' : ScalarNoiseRandomness P)
    (hk1 : s.a₁ * k ^ e₁ = s'.a₁ * k' ^ e₁')
    (hk2 : s.a₂ * k ^ e₂ = s'.a₂ * k' ^ e₂')
    (hk3 : s.a₃ * k ^ e₃ = s'.a₃ * k' ^ e₃')
    (ht1 : s.b₁ * k ^ (e₂ - 2 * e₁) = s'.b₁ * k' ^ (e₂' - 2 * e₁'))
    (ht2 : s.b₂ * k ^ (e₃ - 2 * e₂) = s'.b₂ * k' ^ (e₃' - 2 * e₂'))
    (ht3 : s.b₃ * k ^ (e₁ - 2 * e₃) = s'.b₃ * k' ^ (e₁' - 2 * e₃'))
    (ht4 : scalarB4 P s * k ^ (e₃ - e₁ - e₂) = scalarB4 P s' * k' ^ (e₃' - e₁' - e₂'))
    (ht5 : scalarB5 P s * k ^ (e₂ - e₁ - e₃) = scalarB5 P s' * k' ^ (e₂' - e₁' - e₃'))
    (ht6 : scalarB6 P s * k ^ (e₁ - e₂ - e₃) = scalarB6 P s' * k' ^ (e₁' - e₂' - e₃'))
    (hd1 : s.a₁ * (s.a₃ ^ 2 * s.b₃)⁻¹ = s'.a₁ * (s'.a₃ ^ 2 * s'.b₃)⁻¹)
    (hd2 : s.a₂ * (s.a₁ ^ 2 * s.b₁)⁻¹ = s'.a₂ * (s'.a₁ ^ 2 * s'.b₁)⁻¹)
    (hd3 : s.a₃ * (s.a₂ ^ 2 * s.b₂)⁻¹ = s'.a₃ * (s'.a₂ ^ 2 * s'.b₂)⁻¹)
    (hrk1 : s.rk₁ = s'.rk₁) (hrk2 : s.rk₂ = s'.rk₂) (hrk3 : s.rk₃ = s'.rk₃)
    (hrt1 : s.rt₁ = s'.rt₁) (hrt2 : s.rt₂ = s'.rt₂) (hrt3 : s.rt₃ = s'.rt₃)
    (hrt4 : s.rt₄ = s'.rt₄) (hrt5 : s.rt₅ = s'.rt₅) (hrt6 : s.rt₆ = s'.rt₆) :
    keyGenOfExponents P k e₁ e₂ e₃ s = keyGenOfExponents P k' e₁' e₂' e₃' s' := by
  unfold keyGenOfExponents
  rw [hk1, hk2, hk3, ht1, ht2, ht3, ht4, ht5, ht6, hd1, hd2, hd3,
    hrk1, hrk2, hrk3, hrt1, hrt2, hrt3, hrt4, hrt5, hrt6]

end Papers.arxiv_2605_15774
