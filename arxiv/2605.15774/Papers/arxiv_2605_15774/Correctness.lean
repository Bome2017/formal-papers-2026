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

public import Papers.arxiv_2605_15774.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Homomorphic Correctness and Plaintext Capacity

This module formalizes Section 3.5 (`main.tex:539-575`) of Mostefa Kara,
*"Beyond Controlled Noise: Achieving Symmetric FHE through Dynamic Position Shifting"*
(`arXiv:2605.15774`):

- Exact decryption correctness of `Dec(Enc(m)) = m` in `ℤ_p`.
- Exact homomorphic addition correctness (`HAdd`, Section 3.5.1, `main.tex:542-544`).
- Exact per-position fragment equations and homomorphic multiplication correctness
  (`HMul`, Section 3.5.2, `main.tex:546-562`).
- Proposition (*Unbounded Multiplicative Depth up to Plaintext Capacity*, Section 3.5.3,
  `main.tex:566-575`) for arbitrary arithmetic circuits and products `∏ j, m j < p`.

## Main definitions

- `ArithCircuit`: arithmetic circuits built from input wires, addition gates, and multiplication
  gates, together with `mulDepth`, `evalZMod`, `evalNat`, and cloud-side `evalCiphertext`.
- `hmulVec`: iterated homomorphic product of a nonempty family `Fin (L + 1) → Ciphertext`.

## Main results

- `dec_enc`, `decNat_enc_of_lt`: exact decryption of freshly encrypted plaintexts.
- `dec_hadd`, `dec_hadd_enc`: exact homomorphic addition in `ℤ_p`.
- `hmul_pos1_mod_p`, `hmul_pos2_mod_p`, `hmul_pos3_mod_p`, `dec_hmul`, `dec_hmul_enc`:
  exact homomorphic multiplication in `ℤ_p`.
- `dec_evalCiphertext`, `decNat_evalCiphertext_of_lt`, `prop_unbounded_multiplicative_depth`:
  exact evaluation of arbitrary-depth arithmetic circuits and `L`-fold products whenever the
  resulting integer lies below `p`.
-/

public section

namespace Papers.arxiv_2605_15774

/-! ### Decryption and Homomorphic Addition Correctness (Section 3.5.1) -/

/-- Exact decryption of freshly encrypted plaintexts in `ℤ_p` (Algorithms 2–3). -/
theorem dec_enc (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (m : ZMod P.p) (ρ : EncRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    dec P kp.sk (enc P kp.sk m ρ) = m := by
  intro kp
  rw [dec_eq_sum P kp.sk (keyGenOfExponents_sk_p P k e₁ e₂ e₃ s)]
  rw [enc_c₁_mod_p, enc_c₂_mod_p, enc_c₃_mod_p]
  have h1 := keyGenOfExponents_k₁_mul_k₁Inv P k e₁ e₂ e₃ s
  have h2 := keyGenOfExponents_k₂_mul_k₂Inv P k e₁ e₂ e₃ s
  have h3 := keyGenOfExponents_k₃_mul_k₃Inv P k e₁ e₂ e₃ s
  rw [mul_assoc, h1, mul_one, mul_assoc, h2, mul_one, mul_assoc, h3, mul_one]
  ring

/-- Exact decryption for full `keyGen` randomness `r : KeyRandomness P`. -/
theorem dec_enc_keyGen (P : Params) (r : KeyRandomness P) (m : ZMod P.p) (ρ : EncRandomness P) :
    let kp := keyGen P r
    dec P kp.sk (enc P kp.sk m ρ) = m := by
  intro kp
  change dec P (keyGen P r).sk (enc P (keyGen P r).sk m ρ) = m
  rw [keyGen_eq]
  exact dec_enc P r.k _ _ _ r.scalarNoise m ρ

/-- Exact natural-number decryption when the plaintext satisfies `m < p`. -/
theorem decNat_enc_of_lt (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) {m : ℕ} (hm : m < P.p) (ρ : EncRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    decNat kp.sk (enc P kp.sk (m : ZMod P.p) ρ) = m := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  intro kp
  have hdec : (decNat kp.sk (enc P kp.sk (m : ZMod P.p) ρ) : ZMod P.p) = (m : ZMod P.p) := by
    rw [← dec_eq_cast_decNat]
    exact dec_enc P k e₁ e₂ e₃ s (m : ZMod P.p) ρ
  have hlt : decNat kp.sk (enc P kp.sk (m : ZMod P.p) ρ) < P.p := by
    have hp : kp.sk.p = P.p := keyGenOfExponents_sk_p P k e₁ e₂ e₃ s
    have hlt' := decNat_lt_p kp.sk (hp.symm ▸ P.p_pos) (enc P kp.sk (m : ZMod P.p) ρ)
    omega
  have hmod : decNat kp.sk (enc P kp.sk (m : ZMod P.p) ρ) % P.p = m % P.p :=
    (ZMod.natCast_eq_natCast_iff' _ _ P.p).mp hdec
  rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm] at hmod

/-- Homomorphic addition correctness for arbitrary ciphertexts (Algorithm 4 & Section 3.5.1,
`main.tex:542-544`). -/
theorem dec_hadd (P : Params) (sk : SecretKey) (hp : sk.p = P.p) (c c' : Ciphertext) :
    dec P sk (hadd P.n c c') = dec P sk c + dec P sk c' := by
  rw [dec_eq_sum P sk hp, dec_eq_sum P sk hp, dec_eq_sum P sk hp]
  rw [hadd_c₁, hadd_c₂, hadd_c₃]
  simp only [natCast_mod_n_eq_zmod_p, Nat.cast_add]
  ring

/-- Homomorphic addition correctness on freshly encrypted plaintexts. -/
theorem dec_hadd_enc (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (m m' : ZMod P.p) (ρ ρ' : EncRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    dec P kp.sk (hadd kp.pk.n (enc P kp.sk m ρ) (enc P kp.sk m' ρ')) = m + m' := by
  intro kp
  rw [keyGenOfExponents_pk_n, dec_hadd P kp.sk (keyGenOfExponents_sk_p P k e₁ e₂ e₃ s),
    dec_enc, dec_enc]

/-! ### Homomorphic Multiplication Correctness (Section 3.5.2, `main.tex:546-562`) -/

private theorem comm_unit_sq_cancel {G : Type*} [CommGroup G] (a₁ a₃ b₃ k : G) (e₁ e₃ : ℤ) :
    (b₃ * k ^ (e₁ - 2 * e₃)) * (a₁ * (a₃ ^ 2 * b₃)⁻¹) =
      (a₁ * k ^ e₁) * ((a₃ * k ^ e₃)⁻¹) ^ 2 := by
  have hk : k ^ (e₁ - 2 * e₃) = k ^ e₁ * ((k ^ e₃) ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add, zpow_neg, two_mul, zpow_add, sq]
  rw [hk]
  simp only [mul_inv, mul_pow, inv_pow]
  calc
    b₃ * (k ^ e₁ * ((k ^ e₃) ^ 2)⁻¹) * (a₁ * ((a₃ ^ 2)⁻¹ * b₃⁻¹))
        = (a₁ * k ^ e₁) * ((a₃ ^ 2)⁻¹ * ((k ^ e₃) ^ 2)⁻¹) * (b₃ * b₃⁻¹) := by ac_rfl
    _ = (a₁ * k ^ e₁) * ((a₃ ^ 2)⁻¹ * ((k ^ e₃) ^ 2)⁻¹) := by rw [mul_inv_cancel, mul_one]

private theorem comm_unit_cross_cancel {G : Type*} [CommGroup G]
    (a₁ a₂ a₃ b₃ k : G) (e₁ e₂ e₃ : ℤ) :
    (a₃ * b₃ * a₂⁻¹ * k ^ (e₁ - e₂ - e₃)) * (a₁ * (a₃ ^ 2 * b₃)⁻¹) =
      (a₁ * k ^ e₁) * (a₂ * k ^ e₂)⁻¹ * (a₃ * k ^ e₃)⁻¹ := by
  have hk : k ^ (e₁ - e₂ - e₃) = k ^ e₁ * (k ^ e₂)⁻¹ * (k ^ e₃)⁻¹ := by
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add, zpow_add, zpow_neg, zpow_neg]
  rw [hk, mul_inv, mul_inv, mul_inv, sq, mul_inv]
  calc
    a₃ * b₃ * a₂⁻¹ * (k ^ e₁ * (k ^ e₂)⁻¹ * (k ^ e₃)⁻¹) * (a₁ * (a₃⁻¹ * a₃⁻¹ * b₃⁻¹))
        = (a₁ * k ^ e₁) * (a₂⁻¹ * (k ^ e₂)⁻¹) * (a₃⁻¹ * (k ^ e₃)⁻¹) *
            (a₃ * a₃⁻¹) * (b₃ * b₃⁻¹) := by ac_rfl
    _ = (a₁ * k ^ e₁) * (a₂⁻¹ * (k ^ e₂)⁻¹) * (a₃⁻¹ * (k ^ e₃)⁻¹) := by
        rw [mul_inv_cancel, mul_one, mul_inv_cancel, mul_one]

private theorem unit_t3_d1_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (s.b₃ * k ^ (e₁ - 2 * e₃)) * (s.a₁ * (s.a₃ ^ 2 * s.b₃)⁻¹) =
      (s.a₁ * k ^ e₁) * ((s.a₃ * k ^ e₃)⁻¹) ^ 2 :=
  comm_unit_sq_cancel s.a₁ s.a₃ s.b₃ k e₁ e₃

private theorem unit_t6_d1_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (scalarB6 P s * k ^ (e₁ - e₂ - e₃)) * (s.a₁ * (s.a₃ ^ 2 * s.b₃)⁻¹) =
      (s.a₁ * k ^ e₁) * (s.a₂ * k ^ e₂)⁻¹ * (s.a₃ * k ^ e₃)⁻¹ := by
  rw [scalarB6_eq]
  exact comm_unit_cross_cancel s.a₁ s.a₂ s.a₃ s.b₃ k e₁ e₂ e₃

private theorem unit_t1_d2_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (s.b₁ * k ^ (e₂ - 2 * e₁)) * (s.a₂ * (s.a₁ ^ 2 * s.b₁)⁻¹) =
      (s.a₂ * k ^ e₂) * ((s.a₁ * k ^ e₁)⁻¹) ^ 2 :=
  comm_unit_sq_cancel s.a₂ s.a₁ s.b₁ k e₂ e₁

private theorem unit_t5_d2_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (scalarB5 P s * k ^ (e₂ - e₁ - e₃)) * (s.a₂ * (s.a₁ ^ 2 * s.b₁)⁻¹) =
      (s.a₂ * k ^ e₂) * (s.a₁ * k ^ e₁)⁻¹ * (s.a₃ * k ^ e₃)⁻¹ := by
  rw [scalarB5_eq]
  have h := comm_unit_cross_cancel s.a₂ s.a₃ s.a₁ s.b₁ k e₂ e₃ e₁
  have hexp : e₂ - e₁ - e₃ = e₂ - e₃ - e₁ := by ring
  rw [hexp]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

private theorem unit_t2_d3_eq (P : Params) (k : (ZMod P.p)ˣ) (e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (s.b₂ * k ^ (e₃ - 2 * e₂)) * (s.a₃ * (s.a₂ ^ 2 * s.b₂)⁻¹) =
      (s.a₃ * k ^ e₃) * ((s.a₂ * k ^ e₂)⁻¹) ^ 2 :=
  comm_unit_sq_cancel s.a₃ s.a₂ s.b₂ k e₃ e₂

private theorem unit_t4_d3_eq (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    (scalarB4 P s * k ^ (e₃ - e₁ - e₂)) * (s.a₃ * (s.a₂ ^ 2 * s.b₂)⁻¹) =
      (s.a₃ * k ^ e₃) * (s.a₁ * k ^ e₁)⁻¹ * (s.a₂ * k ^ e₂)⁻¹ := by
  rw [scalarB4_eq]
  exact comm_unit_cross_cancel s.a₃ s.a₁ s.a₂ s.b₂ k e₃ e₁ e₂

/-- Position `P₁` regulator product `t₃ · d₁ ≡ k₁ · (k₃⁻¹)² (mod p)`. -/
theorem pk_t3_mul_d1_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (kp.pk.t₃ : ZMod P.p) * (kp.pk.d₁ : ZMod P.p) =
      (kp.sk.k₁ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p) ^ 2 := by
  intro kp
  rw [keyGenOfExponents_t₃_mod_p, keyGenOfExponents_d₁_mod_p, keyGenOfExponents_k₁_mod_p,
    keyGenOfExponents_k₃Inv_mod_p, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    unit_t3_d1_eq]

/-- Position `P₁` cross-regulator product `t₆ · d₁ ≡ k₁ · k₂⁻¹ · k₃⁻¹ (mod p)`. -/
theorem pk_t6_mul_d1_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (kp.pk.t₆ : ZMod P.p) * (kp.pk.d₁ : ZMod P.p) =
      (kp.sk.k₁ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p) := by
  intro kp
  rw [keyGenOfExponents_t₆_mod_p, keyGenOfExponents_d₁_mod_p, keyGenOfExponents_k₁_mod_p,
    keyGenOfExponents_k₂Inv_mod_p, keyGenOfExponents_k₃Inv_mod_p, ← Units.val_mul,
    ← Units.val_mul, ← Units.val_mul, unit_t6_d1_eq]

/-- Position `P₂` regulator product `t₁ · d₂ ≡ k₂ · (k₁⁻¹)² (mod p)`. -/
theorem pk_t1_mul_d2_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (kp.pk.t₁ : ZMod P.p) * (kp.pk.d₂ : ZMod P.p) =
      (kp.sk.k₂ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p) ^ 2 := by
  intro kp
  rw [keyGenOfExponents_t₁_mod_p, keyGenOfExponents_d₂_mod_p, keyGenOfExponents_k₂_mod_p,
    keyGenOfExponents_k₁Inv_mod_p, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    unit_t1_d2_eq]

/-- Position `P₂` cross-regulator product `t₅ · d₂ ≡ k₂ · k₁⁻¹ · k₃⁻¹ (mod p)`. -/
theorem pk_t5_mul_d2_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (kp.pk.t₅ : ZMod P.p) * (kp.pk.d₂ : ZMod P.p) =
      (kp.sk.k₂ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p) := by
  intro kp
  rw [keyGenOfExponents_t₅_mod_p, keyGenOfExponents_d₂_mod_p, keyGenOfExponents_k₂_mod_p,
    keyGenOfExponents_k₁Inv_mod_p, keyGenOfExponents_k₃Inv_mod_p, ← Units.val_mul,
    ← Units.val_mul, ← Units.val_mul, unit_t5_d2_eq]

/-- Position `P₃` regulator product `t₂ · d₃ ≡ k₃ · (k₂⁻¹)² (mod p)`. -/
theorem pk_t2_mul_d3_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (kp.pk.t₂ : ZMod P.p) * (kp.pk.d₃ : ZMod P.p) =
      (kp.sk.k₃ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p) ^ 2 := by
  intro kp
  rw [keyGenOfExponents_t₂_mod_p, keyGenOfExponents_d₃_mod_p, keyGenOfExponents_k₃_mod_p,
    keyGenOfExponents_k₂Inv_mod_p, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    unit_t2_d3_eq]

/-- Position `P₃` cross-regulator product `t₄ · d₃ ≡ k₃ · k₁⁻¹ · k₂⁻¹ (mod p)`. -/
theorem pk_t4_mul_d3_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    (kp.pk.t₄ : ZMod P.p) * (kp.pk.d₃ : ZMod P.p) =
      (kp.sk.k₃ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p) := by
  intro kp
  rw [keyGenOfExponents_t₄_mod_p, keyGenOfExponents_d₃_mod_p, keyGenOfExponents_k₃_mod_p,
    keyGenOfExponents_k₁Inv_mod_p, keyGenOfExponents_k₂Inv_mod_p, ← Units.val_mul,
    ← Units.val_mul, ← Units.val_mul, unit_t4_d3_eq]

/-- Position `P₁` equation of Section 3.5.2 (`main.tex:548-561`):
`c₁'' ≡ k₁ · (m₃ m₃' + m₂ m₃' + m₃ m₂') (mod p)` where `mᵢ = cᵢ kᵢ⁻¹`, `mᵢ' = cᵢ' kᵢ⁻¹`. -/
theorem hmul_pos1_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (c c' : Ciphertext) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    let m₂ : ZMod P.p := (c.c₂ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p)
    let m₃ : ZMod P.p := (c.c₃ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p)
    let m₂' : ZMod P.p := (c'.c₂ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p)
    let m₃' : ZMod P.p := (c'.c₃ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p)
    ((hmul kp.pk c c').c₁ : ZMod P.p) =
      (kp.sk.k₁ : ZMod P.p) * (m₃ * m₃' + m₂ * m₃' + m₃ * m₂') := by
  intro kp m₂ m₃ m₂' m₃'
  rw [hmul_c₁, keyGenOfExponents_pk_n, natCast_mod_n_eq_zmod_p]
  have ht3 := pk_t3_mul_d1_mod_p P k e₁ e₂ e₃ s
  have ht6 := pk_t6_mul_d1_mod_p P k e₁ e₂ e₃ s
  simp only [Nat.cast_mul, Nat.cast_add]
  linear_combination
    (c.c₃ : ZMod P.p) * (c'.c₃ : ZMod P.p) * ht3 +
    ((c.c₂ : ZMod P.p) * (c'.c₃ : ZMod P.p) + (c.c₃ : ZMod P.p) * (c'.c₂ : ZMod P.p)) * ht6

/-- Position `P₂` equation of Section 3.5.2 (`main.tex:562`):
`c₂'' ≡ k₂ · (m₁ m₁' + m₁ m₃' + m₃ m₁') (mod p)`. -/
theorem hmul_pos2_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (c c' : Ciphertext) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    let m₁ : ZMod P.p := (c.c₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p)
    let m₃ : ZMod P.p := (c.c₃ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p)
    let m₁' : ZMod P.p := (c'.c₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p)
    let m₃' : ZMod P.p := (c'.c₃ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p)
    ((hmul kp.pk c c').c₂ : ZMod P.p) =
      (kp.sk.k₂ : ZMod P.p) * (m₁ * m₁' + m₁ * m₃' + m₃ * m₁') := by
  intro kp m₁ m₃ m₁' m₃'
  rw [hmul_c₂, keyGenOfExponents_pk_n, natCast_mod_n_eq_zmod_p]
  have ht1 := pk_t1_mul_d2_mod_p P k e₁ e₂ e₃ s
  have ht5 := pk_t5_mul_d2_mod_p P k e₁ e₂ e₃ s
  simp only [Nat.cast_mul, Nat.cast_add]
  linear_combination
    (c.c₁ : ZMod P.p) * (c'.c₁ : ZMod P.p) * ht1 +
    ((c.c₁ : ZMod P.p) * (c'.c₃ : ZMod P.p) + (c.c₃ : ZMod P.p) * (c'.c₁ : ZMod P.p)) * ht5

/-- Position `P₃` equation of Section 3.5.2 (`main.tex:562`):
`c₃'' ≡ k₃ · (m₂ m₂' + m₁ m₂' + m₂ m₁') (mod p)`. -/
theorem hmul_pos3_mod_p (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (c c' : Ciphertext) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    let m₁ : ZMod P.p := (c.c₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p)
    let m₂ : ZMod P.p := (c.c₂ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p)
    let m₁' : ZMod P.p := (c'.c₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p)
    let m₂' : ZMod P.p := (c'.c₂ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p)
    ((hmul kp.pk c c').c₃ : ZMod P.p) =
      (kp.sk.k₃ : ZMod P.p) * (m₂ * m₂' + m₁ * m₂' + m₂ * m₁') := by
  intro kp m₁ m₂ m₁' m₂'
  rw [hmul_c₃, keyGenOfExponents_pk_n, natCast_mod_n_eq_zmod_p]
  have ht2 := pk_t2_mul_d3_mod_p P k e₁ e₂ e₃ s
  have ht4 := pk_t4_mul_d3_mod_p P k e₁ e₂ e₃ s
  simp only [Nat.cast_mul, Nat.cast_add]
  linear_combination
    (c.c₂ : ZMod P.p) * (c'.c₂ : ZMod P.p) * ht2 +
    ((c.c₁ : ZMod P.p) * (c'.c₂ : ZMod P.p) + (c.c₂ : ZMod P.p) * (c'.c₁ : ZMod P.p)) * ht4

/-- Homomorphic multiplication correctness for arbitrary ciphertexts (Algorithm 5 & Section 3.5.2,
`main.tex:546-562`): `Dec(HMul(c, c')) = Dec(c) * Dec(c')` in `ℤ_p`. -/
theorem dec_hmul (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (c c' : Ciphertext) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    dec P kp.sk (hmul kp.pk c c') = dec P kp.sk c * dec P kp.sk c' := by
  intro kp
  have hp := keyGenOfExponents_sk_p P k e₁ e₂ e₃ s
  rw [dec_eq_sum P kp.sk hp, dec_eq_sum P kp.sk hp, dec_eq_sum P kp.sk hp]
  rw [hmul_pos1_mod_p, hmul_pos2_mod_p, hmul_pos3_mod_p]
  have h1 := keyGenOfExponents_k₁_mul_k₁Inv P k e₁ e₂ e₃ s
  have h2 := keyGenOfExponents_k₂_mul_k₂Inv P k e₁ e₂ e₃ s
  have h3 := keyGenOfExponents_k₃_mul_k₃Inv P k e₁ e₂ e₃ s
  linear_combination
    ((c.c₃ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p) *
        ((c'.c₃ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p)) +
      (c.c₂ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p) *
        ((c'.c₃ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p)) +
      (c.c₃ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p) *
        ((c'.c₂ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p))) * h1 +
    ((c.c₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p) *
        ((c'.c₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p)) +
      (c.c₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p) *
        ((c'.c₃ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p)) +
      (c.c₃ : ZMod P.p) * (kp.sk.k₃Inv : ZMod P.p) *
        ((c'.c₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p))) * h2 +
    ((c.c₂ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p) *
        ((c'.c₂ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p)) +
      (c.c₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p) *
        ((c'.c₂ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p)) +
      (c.c₂ : ZMod P.p) * (kp.sk.k₂Inv : ZMod P.p) *
        ((c'.c₁ : ZMod P.p) * (kp.sk.k₁Inv : ZMod P.p))) * h3

/-- Homomorphic multiplication correctness on freshly encrypted plaintexts. -/
theorem dec_hmul_enc (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (m m' : ZMod P.p) (ρ ρ' : EncRandomness P) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    dec P kp.sk (hmul kp.pk (enc P kp.sk m ρ) (enc P kp.sk m' ρ')) = m * m' := by
  intro kp
  rw [dec_hmul, dec_enc, dec_enc]

/-! ### Unbounded Multiplicative Depth up to Plaintext Capacity (Proposition, `main.tex:566-575`) -/

/-- Arithmetic circuits over input wires `ι` built from addition and multiplication gates. -/
inductive ArithCircuit (ι : Type*) where
  /-- Input wire referencing index `i : ι`. -/
  | input (i : ι) : ArithCircuit ι
  /-- Addition gate combining two subcircuits. -/
  | add (lhs rhs : ArithCircuit ι) : ArithCircuit ι
  /-- Multiplication gate combining two subcircuits. -/
  | mul (lhs rhs : ArithCircuit ι) : ArithCircuit ι

namespace ArithCircuit

/-- Multiplicative depth of an arithmetic circuit. -/
def mulDepth {ι : Type*} : ArithCircuit ι → ℕ
  | input _ => 0
  | add lhs rhs => max lhs.mulDepth rhs.mulDepth
  | mul lhs rhs => max lhs.mulDepth rhs.mulDepth + 1

/-- Evaluate an arithmetic circuit in `ℤ_p`. -/
def evalZMod {ι : Type*} {p : ℕ} (env : ι → ZMod p) : ArithCircuit ι → ZMod p
  | input i => env i
  | add lhs rhs => lhs.evalZMod env + rhs.evalZMod env
  | mul lhs rhs => lhs.evalZMod env * rhs.evalZMod env

/-- Evaluate an arithmetic circuit in `ℕ`. -/
def evalNat {ι : Type*} (env : ι → ℕ) : ArithCircuit ι → ℕ
  | input i => env i
  | add lhs rhs => lhs.evalNat env + rhs.evalNat env
  | mul lhs rhs => lhs.evalNat env * rhs.evalNat env

/-- Cloud-side homomorphic evaluation of an arithmetic circuit on encrypted inputs using only
`HAdd` and `HMul` (no secret key). -/
def evalCiphertext {ι : Type*} (pk : PublicKey) (inputs : ι → Ciphertext) :
    ArithCircuit ι → Ciphertext
  | input i => inputs i
  | add lhs rhs => hadd pk.n (lhs.evalCiphertext pk inputs) (rhs.evalCiphertext pk inputs)
  | mul lhs rhs => hmul pk (lhs.evalCiphertext pk inputs) (rhs.evalCiphertext pk inputs)

theorem evalZMod_natCast {ι : Type*} {p : ℕ} (env : ι → ℕ) (circ : ArithCircuit ι) :
    circ.evalZMod (fun i ↦ (env i : ZMod p)) = (circ.evalNat env : ZMod p) := by
  induction circ with
  | input i => rfl
  | add lhs rhs ih₁ ih₂ => simp only [evalZMod, evalNat, Nat.cast_add, ih₁, ih₂]
  | mul lhs rhs ih₁ ih₂ => simp only [evalZMod, evalNat, Nat.cast_mul, ih₁, ih₂]

/-- Relabel input wires of a circuit along `f : ι → κ`. -/
def mapInput {ι κ : Type*} (f : ι → κ) : ArithCircuit ι → ArithCircuit κ
  | input i => input (f i)
  | add lhs rhs => add (mapInput f lhs) (mapInput f rhs)
  | mul lhs rhs => mul (mapInput f lhs) (mapInput f rhs)

/-- Left-associated product circuit on `L + 1` input wires, having multiplicative depth `L`. -/
def prodCircuit : (L : ℕ) → ArithCircuit (Fin (L + 1))
  | 0 => input 0
  | L + 1 => mul (mapInput Fin.castSucc (prodCircuit L)) (input (Fin.last (L + 1)))

theorem mulDepth_mapInput {ι κ : Type*} (f : ι → κ) (c : ArithCircuit ι) :
    (mapInput f c).mulDepth = c.mulDepth := by
  induction c with
  | input _ => rfl
  | add _ _ ih₁ ih₂ => simp only [mapInput, mulDepth, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [mapInput, mulDepth, ih₁, ih₂]

theorem evalNat_mapInput {ι κ : Type*} (f : ι → κ) (env : κ → ℕ) (c : ArithCircuit ι) :
    (mapInput f c).evalNat env = c.evalNat (env ∘ f) := by
  induction c with
  | input _ => rfl
  | add _ _ ih₁ ih₂ => simp only [mapInput, evalNat, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [mapInput, evalNat, ih₁, ih₂]

theorem mulDepth_prodCircuit (L : ℕ) : (prodCircuit L).mulDepth = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [prodCircuit, mulDepth, mulDepth_mapInput, ih, Nat.max_zero]

theorem evalNat_prodCircuit (L : ℕ) (m : Fin (L + 1) → ℕ) :
    (prodCircuit L).evalNat m = ∏ j : Fin (L + 1), m j := by
  induction L with
  | zero =>
    simp [prodCircuit, evalNat]
  | succ L ih =>
    simp only [prodCircuit, evalNat, evalNat_mapInput]
    rw [ih (m ∘ Fin.castSucc), Fin.prod_univ_castSucc (f := m)]
    rfl

end ArithCircuit

/-- Exact homomorphic evaluation of any arithmetic circuit of arbitrary multiplicative depth in
`ℤ_p` (Section 3.5.3, `main.tex:566-575`). -/
theorem dec_evalCiphertext {ι : Type*} (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (inputs : ι → Ciphertext) (circ : ArithCircuit ι) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    dec P kp.sk (circ.evalCiphertext kp.pk inputs) =
      circ.evalZMod (fun i ↦ dec P kp.sk (inputs i)) := by
  intro kp
  induction circ with
  | input i => rfl
  | add lhs rhs ih₁ ih₂ =>
    simp only [ArithCircuit.evalCiphertext, ArithCircuit.evalZMod]
    rw [keyGenOfExponents_pk_n, dec_hadd P kp.sk (keyGenOfExponents_sk_p P k e₁ e₂ e₃ s), ih₁, ih₂]
  | mul lhs rhs ih₁ ih₂ =>
    simp only [ArithCircuit.evalCiphertext, ArithCircuit.evalZMod]
    rw [dec_hmul, ih₁, ih₂]

/-- Exact natural-number recovery for any arithmetic circuit whose integer output lies below `p`
(Proposition, *Unbounded Multiplicative Depth up to Plaintext Capacity*, `main.tex:566-575`). -/
theorem decNat_evalCiphertext_of_lt {ι : Type*} (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (m : ι → ℕ) (inputs : ι → Ciphertext)
    (hinputs : ∀ i, dec P (keyGenOfExponents P k e₁ e₂ e₃ s).sk (inputs i) = (m i : ZMod P.p))
    (circ : ArithCircuit ι) (hcap : circ.evalNat m < P.p) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    decNat kp.sk (circ.evalCiphertext kp.pk inputs) = circ.evalNat m := by
  have : NeZero P.p := ⟨P.p_prime.ne_zero⟩
  intro kp
  have hdec : (decNat kp.sk (circ.evalCiphertext kp.pk inputs) : ZMod P.p) =
      (circ.evalNat m : ZMod P.p) := by
    calc (decNat kp.sk (circ.evalCiphertext kp.pk inputs) : ZMod P.p)
        = dec P kp.sk (circ.evalCiphertext kp.pk inputs) := (dec_eq_cast_decNat _ _ _).symm
      _ = circ.evalZMod (fun i ↦ dec P kp.sk (inputs i)) :=
          dec_evalCiphertext P k e₁ e₂ e₃ s inputs circ
      _ = circ.evalZMod (fun i ↦ (m i : ZMod P.p)) := by
          congr 1; funext i; exact hinputs i
      _ = (circ.evalNat m : ZMod P.p) := ArithCircuit.evalZMod_natCast m circ
  have hlt : decNat kp.sk (circ.evalCiphertext kp.pk inputs) < P.p := by
    have hp : kp.sk.p = P.p := keyGenOfExponents_sk_p P k e₁ e₂ e₃ s
    have hlt' := decNat_lt_p kp.sk (hp.symm ▸ P.p_pos) (circ.evalCiphertext kp.pk inputs)
    omega
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ P.p).mp hdec
  rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hcap] at hmod

/-- **Proposition (Unbounded Multiplicative Depth up to Plaintext Capacity, `main.tex:566-575`)**:
for any `L ≥ 1` (written as `L = d + 1` with `d` multiplications, or any `L` multiplications on
`L + 1` factors) and any plaintexts `m : Fin L → ℕ` with `∏ j, m j < p`, homomorphic evaluation of
their product circuit decrypts to the exact integer product `∏ j, m j`. -/
theorem prop_unbounded_multiplicative_depth (P : Params) (k : (ZMod P.p)ˣ) (e₁ e₂ e₃ : ℤ)
    (s : ScalarNoiseRandomness P) (L : ℕ) (hL : 1 ≤ L) (m : Fin L → ℕ)
    (ρ : Fin L → EncRandomness P) (hcap : ∏ j : Fin L, m j < P.p) :
    let kp := keyGenOfExponents P k e₁ e₂ e₃ s
    ∃ circ : ArithCircuit (Fin L),
      circ.mulDepth = L - 1 ∧
      decNat kp.sk (circ.evalCiphertext kp.pk
        (fun j ↦ enc P kp.sk (m j : ZMod P.p) (ρ j))) = ∏ j : Fin L, m j := by
  cases L with
  | zero => omega
  | succ d =>
    intro kp
    refine ⟨ArithCircuit.prodCircuit d, ?_, ?_⟩
    · simp only [ArithCircuit.mulDepth_prodCircuit, Nat.add_sub_cancel]
    · have hcap' : (ArithCircuit.prodCircuit d).evalNat m < P.p := by
        rwa [ArithCircuit.evalNat_prodCircuit]
      rw [decNat_evalCiphertext_of_lt P k e₁ e₂ e₃ s m _
        (fun j ↦ dec_enc P k e₁ e₂ e₃ s (m j : ZMod P.p) (ρ j))
        (ArithCircuit.prodCircuit d) hcap',
        ArithCircuit.evalNat_prodCircuit]

end Papers.arxiv_2605_15774
