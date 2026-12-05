module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaobin Shen, "A Note on the Influence of a
   Zero Length Nonce on GCM and GMAC", arXiv:2608.06061, https://arxiv.org/abs/2608.06061.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2608_06061.Attack
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith

/-!
# NIST vs. ISO/IEC Nonce-Length Separation and Intended-Domain `GF(2^128)` Witness

Formalizes the structural separation noted in Yaobin Shen, *A Note on the Influence of a Zero
Length Nonce on GCM and GMAC* (`arXiv:2608.06061`, Abstract `main.tex:1054–1058`, Section 1
`main.tex:1112–1114`, and Section 2 `main.tex:1221–1231`): ISO/IEC 19772 / ISO/IEC 9797-3
permit a zero-length nonce (`|N| = 0`), for which `Y_0 = 0^128` identically for every hash
subkey `H`, whereas NIST SP 800-38D requires `1 ≤ |N| ≤ 2^64 - 1`, under which `Y_0` never
vanishes for `|N| = 96` and vanishes for at most `⌈|N|/128⌉ + 1` hash keys when `|N| ≠ 96`.

This module also constructs an explicit additive isomorphism
`galoisField128EquivBitString : GaloisField 2 128 ≃+ BitString 128` and certifies unconditional
intended-domain non-vacuity of the key-recovery, GCM/GMAC forgery, and counter-collision
plaintext-recovery theorems on `GaloisField 2 128` with a concrete keyed permutation.

## Main definitions

* `Papers.arxiv_2608_06061.zmodTwoAddEquivBool`: canonical additive isomorphism `ZMod 2 ≃+ Bool`.
* `Papers.arxiv_2608_06061.galoisField128EquivBitString`: additive isomorphism between Mathlib's
  `GaloisField 2 128` (`GF(2^128)`) and `Cslib.BitString 128`.
* `Papers.arxiv_2608_06061.sampleBlockCipher`: concrete keyed permutation on `BitString 128`
  used in the intended-domain non-vacuity witness.

## Main results

* `Papers.arxiv_2608_06061.gcmJ0_ne_zero_of_length_96`: for any 96-bit nonce, `Y_0 ≠ 0^128`
  for every hash subkey `H`.
* `Papers.arxiv_2608_06061.ghashPoly_nil_ne_zero_of_nist_nonce`: for any NIST-compliant nonce
  `1 ≤ |N| < 2^64`, the `GHASH(X, {}, N)` polynomial is nonzero.
* `Papers.arxiv_2608_06061.card_gcmJ0_eq_zero_le_of_nist_nonce`,
  `Papers.arxiv_2608_06061.forall_gcmJ0_eq_zero_iff`: `N = {}` is the unique nonce of length
  `< 2^64` for which `Y_0 = 0^128` holds for all `H`.
* `Papers.arxiv_2608_06061.prob_gcmJ0_eq_zero_nil`,
  `Papers.arxiv_2608_06061.prob_gcmJ0_eq_zero_of_length_96`,
  `Papers.arxiv_2608_06061.prob_gcmJ0_eq_zero_le_of_nist_nonce`: uniform-key probability `1`
  for `N = {}` vs. at most `(⌈|N|/128⌉ + 1) / 2^128` (and `0` for `|N| = 96`) under NIST.
* `Papers.arxiv_2608_06061.zeroLengthNonceAttack_intended_domain_witness`: unconditional
  non-degenerate intended-domain witness over `GaloisField 2 128`.
-/

public section

namespace Papers.arxiv_2608_06061

open Cslib Cslib.Crypto Cslib.Probability Polynomial
open scoped ENNReal

/-! ### NIST vs. ISO/IEC minimal nonce-length separation (`main.tex:1054–1058, 1221–1231`) -/

/-- For any 96-bit nonce `N`, the initial counter `Y_0 = N ‖ 0^31 ‖ 1` is never `0^128`,
because its least significant bit (index `127`) is `true`. -/
theorem gcmJ0_ne_zero_of_length_96 {F : Type*} [Field F] (e : F ≃+ BitString 128)
    (H : BitString 128) {nonce : List Bool} (hN : nonce.length = 96) :
    gcmJ0 e H nonce ≠ 0 := by
  intro h0
  rw [gcmJ0_of_length_eq_96 e H hN] at h0
  have hbit := congrFun h0 (Fin.natAdd 96 ⟨31, by decide⟩)
  rw [Fin.append_right] at hbit
  change intToStr 32 1 ⟨31, by decide⟩ = false at hbit
  rw [intToStr_apply] at hbit
  exact Bool.noConfusion hbit

/-- For any NIST-compliant nonce length (`1 ≤ |N| < 2^64`), `gcmLengthBlock 0 |N| ≠ 0`. -/
theorem gcmLengthBlock_zero_ne_zero {n : ℕ} (hpos : 1 ≤ n) (hlt : n < 2 ^ 64) :
    gcmLengthBlock 0 n ≠ 0 := by
  intro h0
  rw [← gcmLengthBlock_zero_zero] at h0
  have hinj := gcmLengthBlock_inj (by decide) hlt (by decide) (by decide) h0
  omega

/-- For any NIST-compliant nonce (`1 ≤ |N| < 2^64`), the univariate polynomial `ghashPoly e [] N`
is nonzero because its linear coefficient `e.symm (gcmLengthBlock 0 |N|)` is nonzero. -/
theorem ghashPoly_nil_ne_zero_of_nist_nonce {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {nonce : List Bool} (hpos : 1 ≤ nonce.length) (hlt : nonce.length < 2 ^ 64) :
    ghashPoly e [] nonce ≠ 0 := by
  intro h0
  have hc : (ghashPoly e [] nonce).coeff 1 = 0 := by rw [h0, coeff_zero]
  rw [coeff_one_ghashPoly, List.length_nil] at hc
  exact gcmLengthBlock_zero_ne_zero hpos hlt (e.symm.injective (by rw [hc, map_zero]))

/-- For any 96-bit nonce, no hash subkey `H` produces `Y_0 = 0^128`. -/
theorem card_gcmJ0_eq_zero_of_length_96 {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {nonce : List Bool} (hN : nonce.length = 96) :
    (Finset.univ.filter fun H : BitString 128 => gcmJ0 e H nonce = 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro H _
  exact gcmJ0_ne_zero_of_length_96 e H hN

/-- Under the NIST nonce-length restriction (`1 ≤ |N| < 2^64`), at most `⌈|N|/128⌉ + 1` hash
subkeys `H ∈ {0,1}^128` yield `Y_0 = 0^128`. -/
theorem card_gcmJ0_eq_zero_le_of_nist_nonce {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {nonce : List Bool} (hpos : 1 ≤ nonce.length) (hlt : nonce.length < 2 ^ 64) :
    (Finset.univ.filter fun H : BitString 128 => gcmJ0 e H nonce = 0).card ≤
      (nonce.length + 127) / 128 + 1 := by
  by_cases h96 : nonce.length = 96
  · exact (card_gcmJ0_eq_zero_of_length_96 e h96).le.trans (Nat.zero_le _)
  · generalize (Finset.univ : Finset (BitString 128)) = U
    have hmem : ∀ H ∈ U.filter (fun H : BitString 128 => gcmJ0 e H nonce = 0),
        gcmJ0 e H nonce = 0 := fun H hH => (Finset.mem_filter.mp hH).2
    classical
    have hne : ghashPoly e [] nonce ≠ 0 := ghashPoly_nil_ne_zero_of_nist_nonce e hpos hlt
    have hcard :
        (U.filter fun H : BitString 128 => gcmJ0 e H nonce = 0).card ≤
          (ghashPoly e [] nonce).roots.toFinset.card :=
      Finset.card_le_card_of_injOn e.symm
        (fun H hH => by
          have hJ0 : gcmJ0 e H nonce = 0 := hmem H hH
          rw [gcmJ0_of_length_ne_96 e H h96] at hJ0
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def,
            eval_ghashPoly_symm, hJ0, map_zero])
        (fun _ _ _ _ h => e.symm.injective h)
    calc (U.filter fun H : BitString 128 => gcmJ0 e H nonce = 0).card
        ≤ (ghashPoly e [] nonce).roots.toFinset.card := hcard
      _ ≤ (ghashPoly e [] nonce).roots.card := Multiset.toFinset_card_le _
      _ ≤ (ghashPoly e [] nonce).natDegree := card_roots' _
      _ ≤ (gcmHashInput [] nonce).length := natDegree_ghashPoly_le e [] nonce
      _ = (nonce.length + 127) / 128 + 1 := by
          rw [length_gcmHashInput, List.length_nil]
          omega

/-- Uniqueness characterization of the zero-length nonce (`main.tex:1054–1058, 1221–1231`):
among all nonces with `|N| < 2^64`, the initial counter `Y_0` collapses identically to `0^128`
across all hash subkeys `H` if and only if `N = {}`. -/
theorem forall_gcmJ0_eq_zero_iff {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {nonce : List Bool} (hlt : nonce.length < 2 ^ 64) :
    (∀ H : BitString 128, gcmJ0 e H nonce = 0) ↔ nonce = [] := by
  constructor
  · intro hall
    by_contra hne
    have hpos : 1 ≤ nonce.length := List.length_pos_of_ne_nil hne
    have hle := card_gcmJ0_eq_zero_le_of_nist_nonce e hpos hlt
    have hfull :
        (Finset.univ.filter fun H : BitString 128 => gcmJ0 e H nonce = 0).card = 2 ^ 128 := by
      have hfilt : (Finset.univ.filter fun H : BitString 128 => gcmJ0 e H nonce = 0) =
          Finset.univ := Finset.filter_eq_self.mpr fun H _ => hall H
      rw [hfilt, Finset.card_univ, BitString.card]
    rw [hfull] at hle
    have hsmall : (nonce.length + 127) / 128 + 1 < 2 ^ 128 := by omega
    omega
  · rintro rfl H
    exact gcmJ0_nil e H

/-- For the ISO/IEC zero-length nonce `N = {}`, `Y_0 = 0^128` occurs with probability `1` over a
uniform hash subkey `H`. -/
theorem prob_gcmJ0_eq_zero_nil {F : Type*} [Field F] (e : F ≃+ BitString 128) :
    (PMF.uniformOfFintype (BitString 128)).toOuterMeasure
      {H : BitString 128 | gcmJ0 e H [] = 0} = 1 := by
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have hfilt : (Finset.univ.filter fun H : BitString 128 => gcmJ0 e H [] = 0) = Finset.univ :=
    Finset.filter_eq_self.mpr fun H _ => gcmJ0_nil e H
  change ((Finset.univ.filter fun H : BitString 128 => gcmJ0 e H [] = 0).card : ℝ≥0∞) * _ = 1
  rw [hfilt, Finset.card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.mul_inv_cancel (by positivity) (by simp)

/-- For any 96-bit NIST nonce, `Y_0 = 0^128` occurs with probability `0` over a uniform `H`. -/
theorem prob_gcmJ0_eq_zero_of_length_96 {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {nonce : List Bool} (hN : nonce.length = 96) :
    (PMF.uniformOfFintype (BitString 128)).toOuterMeasure
      {H : BitString 128 | gcmJ0 e H nonce = 0} = 0 := by
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have hcard :
      (Finset.univ.filter fun H : BitString 128 => gcmJ0 e H nonce = 0).card = 0 :=
    card_gcmJ0_eq_zero_of_length_96 e hN
  change ((Finset.univ.filter fun H : BitString 128 => gcmJ0 e H nonce = 0).card : ℝ≥0∞) * _ = 0
  rw [hcard, Nat.cast_zero, zero_mul]

/-- Under NIST's minimal-length requirement (`1 ≤ |N| < 2^64`), the probability over a uniform
hash subkey `H ∈ {0,1}^128` that `Y_0 = 0^128` is at most `(⌈|N|/128⌉ + 1) / 2^128`. -/
theorem prob_gcmJ0_eq_zero_le_of_nist_nonce {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {nonce : List Bool} (hpos : 1 ≤ nonce.length) (hlt : nonce.length < 2 ^ 64) :
    (PMF.uniformOfFintype (BitString 128)).toOuterMeasure
      {H : BitString 128 | gcmJ0 e H nonce = 0} ≤
        (((nonce.length + 127) / 128 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128 := by
  rw [PMF.toOuterMeasure_uniformOfFintype, BitString.card, div_eq_mul_inv, Nat.cast_pow,
    Nat.cast_ofNat]
  have hcard :
      ((Finset.univ.filter fun H : BitString 128 => gcmJ0 e H nonce = 0).card : ℝ≥0∞) ≤
        (((nonce.length + 127) / 128 + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast card_gcmJ0_eq_zero_le_of_nist_nonce e hpos hlt
  exact mul_le_mul_left hcard _

/-! ### Genuine `GF(2^128)` instantiation and intended-domain non-vacuity witnesses -/

/-- Canonical additive isomorphism `ZMod 2 ≃+ Bool` (where `Bool` has the `BooleanRing`
XOR addition). -/
def zmodTwoAddEquivBool : ZMod 2 ≃+ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl
  map_add' x y := by fin_cases x <;> fin_cases y <;> rfl

/-- Canonical additive isomorphism between Mathlib's `GaloisField 2 128` (`GF(2^128)`) and
`Cslib.BitString 128`, obtained from a `ZMod 2`-basis of `GaloisField 2 128`. -/
noncomputable def galoisField128EquivBitString : GaloisField 2 128 ≃+ BitString 128 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b : Module.Basis (Fin 128) (ZMod 2) (GaloisField 2 128) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 128)
      (GaloisField.finrank 2 (by decide))
  b.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => zmodTwoAddEquivBool)

/-- Concrete keyed permutation on `BitString 128` (cyclic bit rotation followed by key XOR),
used to certify intended-domain non-vacuity of the GCM/GMAC attack theorems. -/
def sampleBlockCipher (key : BitString 128) : Equiv.Perm (BitString 128) :=
  (Equiv.piCongrLeft (fun _ : Fin 128 => Bool) (Equiv.addRight (1 : Fin 128))).trans
    (Equiv.addRight key)

/-- Evaluating `sampleBlockCipher key` on `0^128` produces `key`. -/
theorem sampleBlockCipher_zero (key : BitString 128) : sampleBlockCipher key 0 = key := by
  funext i
  rw [sampleBlockCipher, Equiv.trans_apply, Equiv.coe_addRight]
  dsimp only
  rw [Pi.add_apply]
  have hrot : (Equiv.piCongrLeft (fun _ : Fin 128 => Bool) (Equiv.addRight (1 : Fin 128))) 0 i =
      0 := by
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  rw [hrot, zero_add]

/-- Unconditional intended-domain non-vacuity witness on `GaloisField 2 128` (`GF(2^128)`) with
a concrete keyed permutation `E : BitString 128 → Equiv.Perm (BitString 128)`, nonzero hash key
`H`, nonzero one-block `A` and `M`, fresh nontrivial forgery pair `(A', C')`, and standard 96-bit
NIST nonce `N₁ = 0^96`. Simultaneously certifies:
1. `H ≠ 0`, `Y_0({}) = 0^128`, and `Y_0(N₁) ≠ 0^128`;
2. exact cubic key-recovery polynomial of degree `3` containing `e.symm H` among `≤ 3` roots;
3. Forgery 1 (reusing `N = {}`) and Forgery 2 (reusing observed `N₁`) both pass `gcmDecrypt`;
4. GMAC Forgery 1 and Forgery 2 both pass `gmacVerify`;
5. deterministic counter-collision recovery of the nonzero first plaintext block `M_1`. -/
theorem zeroLengthNonceAttack_intended_domain_witness :
    ∃ (e : GaloisField 2 128 ≃+ BitString 128)
      (E : BitString 128 → Equiv.Perm (BitString 128))
      (key : BitString 128) (A M N₁ A' ct' : List Bool),
      let f : BitString 128 → BitString 128 → BitString 128 := fun k x => E k x
      let H := gcmHashKey f key
      let ct := (gcmEncrypt f e key [] A M).1
      let T := (gcmEncrypt f e key [] A M).2
      let P := zeroNonceKeyPoly e A ct T
      let ct₁ := (gcmEncrypt f e key N₁ A M).1
      let T₁ := (gcmEncrypt f e key N₁ A M).2
      A.length = 128 ∧
      M.length = 128 ∧
      N₁.length = 96 ∧
      H ≠ 0 ∧
      gcmJ0 e H [] = 0 ∧
      gcmJ0 e H N₁ ≠ 0 ∧
      P.natDegree = 3 ∧
      e.symm H ∈ P.roots ∧
      P.roots.card ≤ 3 ∧
      gcmDecrypt f e key [] A' ct' (gcmForgeNilTag e H A' ct') ≠ none ∧
      gcmDecrypt f e key N₁ A' ct' (gcmForgeObservedTag e H A ct₁ T₁ A' ct') ≠ none ∧
      gmacVerify f e key [] A' (gcmForgeNilTag e H A' []) = true ∧
      gmacVerify f e key N₁ A'
        (gcmForgeObservedTag e H A [] (gmacTag f e key N₁ A) A' []) = true ∧
      ∃ (hM0 : 0 < (gcmBlocks M).length) (hC0 : 0 < (gcmBlocks ct).length),
        (gcmBlocks M)[0]'hM0 ≠ 0 ∧
        (gcmBlocks M)[0]'hM0 = (gcmBlocks ct)[0]'hC0 + T₁ + gcmGhash e H A ct₁ := by
  refine ⟨galoisField128EquivBitString, sampleBlockCipher, fun i => decide (i.val = 0),
    List.replicate 128 true, List.replicate 128 true, List.replicate 96 false,
    List.replicate 64 true, List.replicate 64 true, ?_⟩
  set e := galoisField128EquivBitString
  set f : BitString 128 → BitString 128 → BitString 128 := fun k x => sampleBlockCipher k x
  set key : BitString 128 := fun i => decide (i.val = 0)
  set H := gcmHashKey f key
  set A := List.replicate 128 true
  set M := List.replicate 128 true
  set N₁ := List.replicate 96 false
  set A' := List.replicate 64 true
  set ct' := List.replicate 64 true
  have hH_eq : H = key := by
    change gcmHashKey f key = key
    rw [gcmHashKey_eq]
    exact sampleBlockCipher_zero key
  have hH_ne : H ≠ 0 := by
    intro h0
    have hbit := congrFun (hH_eq.symm.trans h0) ⟨0, by omega⟩
    change true = false at hbit
    exact Bool.noConfusion hbit
  have hA_len : A.length = 128 := List.length_replicate
  have hM_len : M.length = 128 := List.length_replicate
  have hN₁_len : N₁.length = 96 := List.length_replicate
  have hA_ne : A ≠ List.replicate 128 false := by
    intro heq
    have hbit : A[0]'(by rw [hA_len]; omega) =
        (List.replicate 128 false)[0]'(by rw [List.length_replicate]; omega) :=
      List.getElem_of_eq heq _
    rw [List.getElem_replicate, List.getElem_replicate] at hbit
    exact Bool.noConfusion hbit
  obtain ⟨hdeg, _, hmem, hcard⟩ :=
    zeroNonceKeyPoly_one_block_cubic f e key hA_len hM_len hA_ne
  have hM0 : 0 < (gcmBlocks M).length := by rw [length_gcmBlocks, hM_len]; omega
  have hC0 : 0 < (gcmBlocks (gcmEncrypt f e key [] A M).1).length := by
    rw [length_gcmBlocks, length_gcmEncrypt_fst, hM_len]; omega
  have hM0_ne : (gcmBlocks M)[0]'hM0 ≠ 0 := by
    intro h0
    have hget := BitString.padBlocks_getElem_apply 128
      ((M.length + 127) / 128 * 128) M 0 (by rw [hM_len]; omega) ⟨0, by omega⟩
    have hbit : ((gcmBlocks M)[0]'hM0) ⟨0, by omega⟩ = false := congrFun h0 ⟨0, by omega⟩
    have heq : M.getD (0 * 128 + 0) false = false := hget.symm.trans hbit
    rw [zero_mul, zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hM_len]; omega), Option.getD_some,
      List.getElem_replicate] at heq
    exact Bool.noConfusion heq
  exact ⟨hA_len, hM_len, hN₁_len, hH_ne,
    gcmJ0_nil e H,
    gcmJ0_ne_zero_of_length_96 e H hN₁_len,
    hdeg, hmem, hcard,
    by rw [gcmForgeNil_passes_decrypt]; exact Option.some_ne_none _,
    by rw [gcmForgeObservedTag_passes_decrypt]; exact Option.some_ne_none _,
    gmacForgeNil_passes_verify f e key A',
    gmacForgeObservedTag_passes_verify f e key N₁ A A',
    hM0, hC0, hM0_ne,
    gcmPlaintextBlock_recovery_nil_zero96 f e key A M A M (by rw [hM_len])⟩

end Papers.arxiv_2608_06061
