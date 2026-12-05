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

public import Papers.arxiv_2605_15774.SecurityRefutations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module constructs explicit non-degenerate ground witnesses (`p = 11`, `q = 13`, `n = 143`,
`R₁ = 1`, `R₂ = 11`, `Δ = 10`, with nontrivial units, exponents, and masking noises) exercising
the joint hypotheses of all headline positive theorems and security refutations in
`Papers.arxiv_2605_15774` on standard Lean axioms (`0` `sorry`, `0` `native_decide`).
-/

public section

namespace Papers.arxiv_2605_15774

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete Intended-Domain Parameters and Randomness (`p = 11`, `q = 13`, `n = 143`) -/

/-- Concrete intended-domain parameter instance with distinct odd primes `p = 11`, `q = 13`,
`n = 143`, `R₁ = 1`, `R₂ = 11` (`Δ = 10`). -/
def witnessParams : Params where
  p := 11
  q := 13
  R₁ := 1
  R₂ := 11
  p_prime := by decide
  q_prime := by decide
  p_ne_q := by decide
  R₁_lt_R₂ := by decide

private theorem witnessParams_p : witnessParams.p = 11 := by unfold witnessParams; rfl
private theorem witnessParams_q : witnessParams.q = 13 := by unfold witnessParams; rfl
private theorem witnessParams_R₁ : witnessParams.R₁ = 1 := by unfold witnessParams; rfl
private theorem witnessParams_R₂ : witnessParams.R₂ = 11 := by unfold witnessParams; rfl
private theorem witnessParams_n : witnessParams.n = 143 := by
  rw [Params.n_eq, witnessParams_p, witnessParams_q]
private theorem witnessParams_Δ : witnessParams.Δ = 10 := by
  rw [Params.Δ_eq, witnessParams_R₂, witnessParams_R₁]

/-- Helper constructing a unit in `(ZMod witnessParams.p)ˣ` from a residue coprime to `11`. -/
private noncomputable def mkWitnessUnit (x : ℕ) (hx : Nat.Coprime x 11) :
    (ZMod witnessParams.p)ˣ :=
  ZMod.unitOfCoprime x (by rw [witnessParams_p]; exact hx)

private theorem mkWitnessUnit_val (x : ℕ) (hx : Nat.Coprime x 11) :
    ((mkWitnessUnit x hx : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) =
      (x : ZMod witnessParams.p) := by
  unfold mkWitnessUnit
  exact ZMod.coe_unitOfCoprime x _

private theorem mkWitnessUnit_inv_val (x y : ℕ) (hx : Nat.Coprime x 11)
    (hxy : (x : ZMod 11) * (y : ZMod 11) = 1) :
    (((mkWitnessUnit x hx)⁻¹ : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) =
      (y : ZMod witnessParams.p) := by
  have hmul : ((mkWitnessUnit x hx : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) *
      (y : ZMod witnessParams.p) = 1 := by
    rw [mkWitnessUnit_val]
    exact hxy
  calc
    (((mkWitnessUnit x hx)⁻¹ : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p)
        = (((mkWitnessUnit x hx)⁻¹ : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) *
            (((mkWitnessUnit x hx : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) *
              (y : ZMod witnessParams.p)) := by rw [hmul, mul_one]
    _ = (((mkWitnessUnit x hx)⁻¹ * mkWitnessUnit x hx : (ZMod witnessParams.p)ˣ) :
            ZMod witnessParams.p) * (y : ZMod witnessParams.p) := by
          rw [Units.val_mul, mul_assoc]
    _ = (y : ZMod witnessParams.p) := by rw [inv_mul_cancel, Units.val_one, one_mul]

private theorem witness_maskModN (u : (ZMod witnessParams.p)ˣ) (r : Fin witnessParams.Δ)
    (v : ℕ) (hv : v < 11) (hu : (u : ZMod witnessParams.p) = (v : ZMod witnessParams.p)) :
    maskModN witnessParams u r = (v + (1 + r.val) * 11) % 143 := by
  rw [maskModN_eq, Params.sampleRange_eq, witnessParams_n, hu]
  have hval : ((v : ZMod witnessParams.p)).val = v := by
    change (v : ZMod 11).val = v
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]
  rw [hval, witnessParams_p, witnessParams_R₁]

/-- Helper constructing a noise/exponent index in `Fin witnessParams.Δ` (`Δ = 10`). -/
private def mkWitnessFin (x : ℕ) (hx : x < 10) : Fin witnessParams.Δ :=
  ⟨x, by rw [witnessParams_Δ]; exact hx⟩

/-- Concrete nontrivial key-generation randomness for `witnessParams`:
base `k = 2`, exponents `e₁ = 3, e₂ = 4, e₃ = 6` (`Fin` offsets `2, 3, 5` from `R₁ = 1`),
scalars `a = (3, 5, 7)`, `b = (2, 4, 6)`, and distinct nonzero masking noises
`rk = (1, 2, 3)`, `rt = (3, 3, 4, 5, 6, 7)`. -/
noncomputable def witnessKeyRandomness : KeyRandomness witnessParams where
  k := mkWitnessUnit 2 (by decide)
  e₁ := mkWitnessFin 2 (by decide)
  e₂ := mkWitnessFin 3 (by decide)
  e₃ := mkWitnessFin 5 (by decide)
  scalarNoise :=
    { a₁ := mkWitnessUnit 3 (by decide)
      a₂ := mkWitnessUnit 5 (by decide)
      a₃ := mkWitnessUnit 7 (by decide)
      b₁ := mkWitnessUnit 2 (by decide)
      b₂ := mkWitnessUnit 4 (by decide)
      b₃ := mkWitnessUnit 6 (by decide)
      rk₁ := mkWitnessFin 1 (by decide)
      rk₂ := mkWitnessFin 2 (by decide)
      rk₃ := mkWitnessFin 3 (by decide)
      rt₁ := mkWitnessFin 3 (by decide)
      rt₂ := mkWitnessFin 3 (by decide)
      rt₃ := mkWitnessFin 4 (by decide)
      rt₄ := mkWitnessFin 5 (by decide)
      rt₅ := mkWitnessFin 6 (by decide)
      rt₆ := mkWitnessFin 7 (by decide) }

/-- First concrete nontrivial encryption randomness for `witnessParams`. -/
noncomputable def witnessEncRandomness₁ : EncRandomness witnessParams where
  m₁ := mkWitnessUnit 2 (by decide)
  m₂ := mkWitnessUnit 5 (by decide)
  r₁ := mkWitnessFin 2 (by decide)
  r₂ := mkWitnessFin 4 (by decide)
  r₃ := mkWitnessFin 6 (by decide)

/-- Second concrete nontrivial encryption randomness for `witnessParams`. -/
noncomputable def witnessEncRandomness₂ : EncRandomness witnessParams where
  m₁ := mkWitnessUnit 3 (by decide)
  m₂ := mkWitnessUnit 7 (by decide)
  r₁ := mkWitnessFin 1 (by decide)
  r₂ := mkWitnessFin 5 (by decide)
  r₃ := mkWitnessFin 8 (by decide)

/-- Concrete generated key pair `keyGen witnessParams witnessKeyRandomness`. -/
noncomputable def witnessKeyPair : KeyPair :=
  keyGen witnessParams witnessKeyRandomness

/-! ### Exact Public-Key Evaluation and Modulus Recovery on `witnessKeyPair` -/

private theorem witness_t_values :
    witnessKeyPair.pk.n = 143 ∧
    witnessKeyPair.pk.t₁ = 50 ∧
    witnessKeyPair.pk.t₂ = 45 ∧
    witnessKeyPair.pk.t₃ = 56 ∧
    witnessKeyPair.pk.t₄ = 73 ∧
    witnessKeyPair.pk.t₅ = 84 ∧
    witnessKeyPair.pk.t₆ = 98 := by
  have hn : witnessKeyPair.pk.n = 143 := by
    unfold witnessKeyPair
    rw [keyGen_eq, keyGenOfExponents_pk_n, witnessParams_n]
  have he1 : witnessParams.sampleRange witnessKeyRandomness.e₁ = 3 := by
    rw [Params.sampleRange_eq, witnessParams_R₁]; rfl
  have he2 : witnessParams.sampleRange witnessKeyRandomness.e₂ = 4 := by
    rw [Params.sampleRange_eq, witnessParams_R₁]; rfl
  have he3 : witnessParams.sampleRange witnessKeyRandomness.e₃ = 6 := by
    rw [Params.sampleRange_eq, witnessParams_R₁]; rfl
  have hk_inv :
      ((witnessKeyRandomness.k⁻¹ : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) =
        (6 : ZMod witnessParams.p) :=
    mkWitnessUnit_inv_val 2 6 (by decide) (by decide)
  have ha1_inv :
      ((witnessKeyRandomness.scalarNoise.a₁⁻¹ : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) =
        (4 : ZMod witnessParams.p) :=
    mkWitnessUnit_inv_val 3 4 (by decide) (by decide)
  have ha2_inv :
      ((witnessKeyRandomness.scalarNoise.a₂⁻¹ : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) =
        (9 : ZMod witnessParams.p) :=
    mkWitnessUnit_inv_val 5 9 (by decide) (by decide)
  have ha3_inv :
      ((witnessKeyRandomness.scalarNoise.a₃⁻¹ : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) =
        (8 : ZMod witnessParams.p) :=
    mkWitnessUnit_inv_val 7 8 (by decide) (by decide)
  have hzpow_neg : ∀ (m : ℕ),
      ((witnessKeyRandomness.k ^ (-(m : ℤ)) : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) =
        (6 : ZMod witnessParams.p) ^ m := by
    intro m
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hk_inv]
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold witnessKeyPair
    rw [keyGen_eq, keyGenOfExponents_t₁_eq, he1, he2]
    rw [witness_maskModN _ _ 6 (by decide)]
    · rfl
    · rw [show ((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) = -(2 : ℕ) by norm_num,
        Units.val_mul, hzpow_neg 2]
      change ((mkWitnessUnit 2 (by decide) : (ZMod witnessParams.p)ˣ) :
          ZMod witnessParams.p) * _ = _
      rw [mkWitnessUnit_val]; decide
  · unfold witnessKeyPair
    rw [keyGen_eq, keyGenOfExponents_t₂_eq, he2, he3]
    rw [witness_maskModN _ _ 1 (by decide)]
    · rfl
    · rw [show ((6 : ℕ) : ℤ) - 2 * ((4 : ℕ) : ℤ) = -(2 : ℕ) by norm_num,
        Units.val_mul, hzpow_neg 2]
      change ((mkWitnessUnit 4 (by decide) : (ZMod witnessParams.p)ˣ) :
          ZMod witnessParams.p) * _ = _
      rw [mkWitnessUnit_val]; decide
  · unfold witnessKeyPair
    rw [keyGen_eq, keyGenOfExponents_t₃_eq, he1, he3]
    rw [witness_maskModN _ _ 1 (by decide)]
    · rfl
    · rw [show ((3 : ℕ) : ℤ) - 2 * ((6 : ℕ) : ℤ) = -(9 : ℕ) by norm_num,
        Units.val_mul, hzpow_neg 9]
      change ((mkWitnessUnit 6 (by decide) : (ZMod witnessParams.p)ˣ) :
          ZMod witnessParams.p) * _ = _
      rw [mkWitnessUnit_val]; decide
  · unfold witnessKeyPair
    rw [keyGen_eq, keyGenOfExponents_t₄_eq, scalarB4_eq, he1, he2, he3]
    rw [witness_maskModN _ _ 7 (by decide)]
    · rfl
    · rw [show ((6 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) - ((4 : ℕ) : ℤ) = -(1 : ℕ) by norm_num,
        Units.val_mul, Units.val_mul, Units.val_mul, hzpow_neg 1, ha1_inv]
      change (((mkWitnessUnit 5 (by decide) : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) *
        ((mkWitnessUnit 4 (by decide) : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) * _) *
          _ = _
      rw [mkWitnessUnit_val, mkWitnessUnit_val]; decide
  · unfold witnessKeyPair
    rw [keyGen_eq, keyGenOfExponents_t₅_eq, scalarB5_eq, he1, he2, he3]
    rw [witness_maskModN _ _ 7 (by decide)]
    · rfl
    · rw [show ((4 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) - ((6 : ℕ) : ℤ) = -(5 : ℕ) by norm_num,
        Units.val_mul, Units.val_mul, Units.val_mul, hzpow_neg 5, ha3_inv]
      change (((mkWitnessUnit 3 (by decide) : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) *
        ((mkWitnessUnit 2 (by decide) : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) * _) *
          _ = _
      rw [mkWitnessUnit_val, mkWitnessUnit_val]; decide
  · unfold witnessKeyPair
    rw [keyGen_eq, keyGenOfExponents_t₆_eq, scalarB6_eq, he1, he2, he3]
    rw [witness_maskModN _ _ 10 (by decide)]
    · rfl
    · rw [show ((3 : ℕ) : ℤ) - ((4 : ℕ) : ℤ) - ((6 : ℕ) : ℤ) = -(7 : ℕ) by norm_num,
        Units.val_mul, Units.val_mul, Units.val_mul, hzpow_neg 7, ha2_inv]
      change (((mkWitnessUnit 7 (by decide) : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) *
        ((mkWitnessUnit 6 (by decide) : (ZMod witnessParams.p)ˣ) : ZMod witnessParams.p) * _) *
          _ = _
      rw [mkWitnessUnit_val, mkWitnessUnit_val]; decide

/-- On the concrete witness key pair (`p = 11, q = 13, n = 143`), the public-key polynomial-time
recovery algorithm `recoverModulus` recovers `p = 11` via the generic `gcd(t₁ t₂ t₃ - t₄ t₅ t₆, n)`
branch (`u = 17, v = 50, |u - v| = 33, gcd(33, 143) = 11`). -/
theorem witness_recoverModulus_eq_11 :
    recoverModulus witnessKeyPair.pk = 11 := by
  obtain ⟨hn, ht1, ht2, ht3, ht4, ht5, ht6⟩ := witness_t_values
  unfold witnessKeyPair
  rw [keyGen_eq]
  have hnotq : ¬ witnessParams.q ∣
      (let pk := witnessKeyPair.pk
       let u := (pk.t₁ * pk.t₂ % pk.n) * pk.t₃ % pk.n
       let v := (pk.t₄ * pk.t₅ % pk.n) * pk.t₆ % pk.n
       if v ≤ u then u - v else v - u) := by
    simp only [hn, ht1, ht2, ht3, ht4, ht5, ht6, witnessParams_q]
    decide
  have hrec := recoverModulus_eq_p_of_not_q_dvd witnessParams witnessKeyRandomness.k
    (witnessParams.sampleRange witnessKeyRandomness.e₁ : ℤ)
    (witnessParams.sampleRange witnessKeyRandomness.e₂ : ℤ)
    (witnessParams.sampleRange witnessKeyRandomness.e₃ : ℤ)
    witnessKeyRandomness.scalarNoise
    (Or.inr (by simpa only [witnessKeyPair, keyGen_eq] using hnotq))
  simpa only [witnessParams_p] using hrec

/-! ### Joint Intended-Domain Witnesses for All Headline Theorems -/

/-- Joint non-degenerate witness verifying encryption, decryption, homomorphic addition,
homomorphic multiplication, and exact depth-2 product circuit evaluation (`2 * 2 * 2 = 8 < 11`) on
`witnessParams` (`p = 11, q = 13, n = 143`). -/
theorem witness_correctness_and_fhe :
    let P := witnessParams
    let kp := witnessKeyPair
    let c₁ := enc P kp.sk (3 : ZMod P.p) witnessEncRandomness₁
    let c₂ := enc P kp.sk (4 : ZMod P.p) witnessEncRandomness₂
    P.p = 11 ∧ P.q = 13 ∧ P.n = 143 ∧
    decNat kp.sk c₁ = 3 ∧
    decNat kp.sk c₂ = 4 ∧
    dec P kp.sk (hadd kp.pk.n c₁ c₂) = (7 : ZMod P.p) ∧
    dec P kp.sk (hmul kp.pk c₁ c₂) = (1 : ZMod P.p) ∧
    (∃ circ : ArithCircuit (Fin 3),
      circ.mulDepth = 2 ∧
      decNat kp.sk (circ.evalCiphertext kp.pk
        (fun j ↦ enc P kp.sk ((![2, 2, 2] j : ℕ) : ZMod P.p) witnessEncRandomness₁)) = 8) := by
  intro P kp c₁ c₂
  have hkp : kp = keyGenOfExponents P witnessKeyRandomness.k
      (P.sampleRange witnessKeyRandomness.e₁ : ℤ)
      (P.sampleRange witnessKeyRandomness.e₂ : ℤ)
      (P.sampleRange witnessKeyRandomness.e₃ : ℤ)
      witnessKeyRandomness.scalarNoise := by
    change witnessKeyPair = _; unfold witnessKeyPair; exact keyGen_eq P witnessKeyRandomness
  have h3lt : 3 < P.p := by rw [show P.p = 11 from witnessParams_p]; decide
  have h4lt : 4 < P.p := by rw [show P.p = 11 from witnessParams_p]; decide
  refine ⟨witnessParams_p, witnessParams_q, witnessParams_n, ?_, ?_, ?_, ?_, ?_⟩
  · change decNat kp.sk (enc P kp.sk ((3 : ℕ) : ZMod P.p) witnessEncRandomness₁) = 3
    rw [hkp]
    exact decNat_enc_of_lt P _ _ _ _ _ h3lt witnessEncRandomness₁
  · change decNat kp.sk (enc P kp.sk ((4 : ℕ) : ZMod P.p) witnessEncRandomness₂) = 4
    rw [hkp]
    exact decNat_enc_of_lt P _ _ _ _ _ h4lt witnessEncRandomness₂
  · simp only [c₁, c₂]
    rw [hkp, keyGenOfExponents_pk_n, dec_hadd P _ (keyGenOfExponents_sk_p P _ _ _ _ _),
      dec_enc, dec_enc]
    norm_num
  · simp only [c₁, c₂]
    rw [hkp, dec_hmul, dec_enc, dec_enc]
    change (3 : ZMod 11) * (4 : ZMod 11) = (1 : ZMod 11)
    decide
  · have hprod : (∏ j : Fin 3, ![2, 2, 2] j) = 8 := by decide
    have hcap : (∏ j : Fin 3, ![2, 2, 2] j) < P.p := by
      rw [hprod, show P.p = 11 from witnessParams_p]; decide
    rw [hkp]
    obtain ⟨circ, hdepth, heval⟩ := prop_unbounded_multiplicative_depth P
      witnessKeyRandomness.k
      (P.sampleRange witnessKeyRandomness.e₁ : ℤ)
      (P.sampleRange witnessKeyRandomness.e₂ : ℤ)
      (P.sampleRange witnessKeyRandomness.e₃ : ℤ)
      witnessKeyRandomness.scalarNoise 3 (by decide) ![2, 2, 2]
      (fun _ ↦ witnessEncRandomness₁) hcap
    exact ⟨circ, hdepth, by rwa [hprod] at heval⟩

/-- Joint non-degenerate witness verifying concrete position-key recovery (`recoverPositionKeys`)
and both dual-binding forgeries (`scalingForgery` distinct mod `11` and `singlePairForgery`
altering only `(t₁, d₁)` mod `143`) on `witnessKeyPair`, proving joint satisfiability of all
hypotheses of `refute_prop_dual_binding_scaling` and `refute_prop_dual_binding_single_pair`. -/
theorem witness_cryptanalysis_and_forgeries :
    let P := witnessParams
    let kp := witnessKeyPair
    recoverPositionKeys kp.pk = (11, kp.sk.k₁ % 11, kp.sk.k₂ % 11, kp.sk.k₃ % 11) ∧
    ((scalingForgery kp.pk).t₁ : ZMod P.p) ≠ (kp.pk.t₁ : ZMod P.p) ∧
    (∀ c c' : Ciphertext,
      dec P kp.sk (hmul (scalingForgery kp.pk) c c') = dec P kp.sk c * dec P kp.sk c') ∧
    (singlePairForgery kp.pk).t₁ ≠ kp.pk.t₁ ∧
    (singlePairForgery kp.pk).d₁ ≠ kp.pk.d₁ ∧
    (∀ c c' : Ciphertext,
      dec P kp.sk (hmul (singlePairForgery kp.pk) c c') = dec P kp.sk c * dec P kp.sk c') := by
  intro P kp
  have hkp : kp = keyGenOfExponents P witnessKeyRandomness.k
      (P.sampleRange witnessKeyRandomness.e₁ : ℤ)
      (P.sampleRange witnessKeyRandomness.e₂ : ℤ)
      (P.sampleRange witnessKeyRandomness.e₃ : ℤ)
      witnessKeyRandomness.scalarNoise := by
    change witnessKeyPair = _; unfold witnessKeyPair; exact keyGen_eq P witnessKeyRandomness
  have hrec : recoverModulus kp.pk = P.p := by
    rw [show P.p = 11 from witnessParams_p]
    exact witness_recoverModulus_eq_11
  have hp_odd : P.p ≠ 2 := by rw [show P.p = 11 from witnessParams_p]; decide
  have hrec_exp :
      recoverModulus (keyGenOfExponents P witnessKeyRandomness.k
        (P.sampleRange witnessKeyRandomness.e₁ : ℤ)
        (P.sampleRange witnessKeyRandomness.e₂ : ℤ)
        (P.sampleRange witnessKeyRandomness.e₃ : ℤ)
        witnessKeyRandomness.scalarNoise).pk = P.p := by
    rwa [← hkp]
  have hkeys := recoverPositionKeys_eq_of_modulus P witnessKeyRandomness.k
    (P.sampleRange witnessKeyRandomness.e₁ : ℤ)
    (P.sampleRange witnessKeyRandomness.e₂ : ℤ)
    (P.sampleRange witnessKeyRandomness.e₃ : ℤ)
    witnessKeyRandomness.scalarNoise hrec_exp
  have hsc := refute_prop_dual_binding_scaling P hp_odd witnessKeyRandomness.k
    (P.sampleRange witnessKeyRandomness.e₁ : ℤ)
    (P.sampleRange witnessKeyRandomness.e₂ : ℤ)
    (P.sampleRange witnessKeyRandomness.e₃ : ℤ)
    witnessKeyRandomness.scalarNoise
  have hsp := refute_prop_dual_binding_single_pair P witnessKeyRandomness.k
    (P.sampleRange witnessKeyRandomness.e₁ : ℤ)
    (P.sampleRange witnessKeyRandomness.e₂ : ℤ)
    (P.sampleRange witnessKeyRandomness.e₃ : ℤ)
    witnessKeyRandomness.scalarNoise hrec_exp
  rw [hkp]
  refine ⟨?_, hsc.2.1.1, hsc.2.2, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2⟩
  simpa only [show P.p = 11 from witnessParams_p] using hkeys

/-- Joint asymptotic witness instantiating a standard `PrimeFamily` `F` on which `MMA_p` and
`HMP_n` hold unconditionally while Theorem 1 (IND-CPA), Corollary 1 (Unlinkability),
Proposition 1 (Position Key Recovery), and Corollary 2 (IND-CCA2) all exhibit concrete
non-negligible attacks, including strict violation of `3 · Adv^MMA + Adv^HMP < Adv^{IND-CPA}` at
`λ = 5`. -/
theorem witness_asymptotic_family :
    ∃ F : PrimeFamily,
      (∀ (kᵢ : ∀ l, (ZMod (F.params l).p)ˣ) (A' : ∀ l, (ZMod (F.params l).p)ˣ → PMF Bool),
        Negligible (fun l ↦ mmaAdvantage (F.params l) (kᵢ l) (A' l))) ∧
      (∀ (A'' : ∀ l, ZMod (F.params l).n → PMF Bool),
        Negligible (fun l ↦ hmpAdvantage (F.params l) (A'' l))) ∧
      ¬ Negligible (fun l ↦ indCpaAdvantage (F.params l) (indCpaAttack (F.params l))) ∧
      ¬ Negligible (fun l ↦ unlinkabilityAdvantage (F.params l) 0 1 unlinkabilityGuess) ∧
      ¬ Negligible (fun l ↦
        Game.succProbability
          ((keyGenPMF (F.params l)).map fun kp ↦
            decide (recoverPositionKeys kp.pk =
              ((F.params l).p, kp.sk.k₁ % (F.params l).p, kp.sk.k₂ % (F.params l).p,
                kp.sk.k₃ % (F.params l).p)))) ∧
      ¬ Negligible (fun l ↦ Game.guessingAdvantage (indCca2MalleabilityGame (F.params l))) ∧
      (∀ (kᵢ : (ZMod (F.params 5).p)ˣ)
        (A' : (ZMod (F.params 5).p)ˣ → PMF Bool) (A'' : ZMod (F.params 5).n → PMF Bool),
        3 * mmaAdvantage (F.params 5) kᵢ A' + hmpAdvantage (F.params 5) A'' <
          indCpaAdvantage (F.params 5) (indCpaAttack (F.params 5))) := by
  obtain ⟨F, hmma, hhmp, _, hnotind, hstrict⟩ := refute_thm_indcpa
  have hunlink := (refute_cor_unlinkability F (fun _ ↦ 0) (fun _ ↦ 1) (fun l ↦ by
    have _ : Fact (F.params l).p.Prime := ⟨(F.params l).p_prime⟩
    exact zero_ne_one)).2
  have hrec := (refute_prop_key_recovery F).2.2
  exact ⟨F, hmma, hhmp, hnotind, hunlink, hrec, cor_not_ind_cca2 F, hstrict 5 (le_refl 5)⟩

end Papers.arxiv_2605_15774
