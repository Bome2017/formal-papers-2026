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

public import Papers.arxiv_2608_06061.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Zero-Length Nonce Key-Recovery, Forgery, and Confidentiality Attacks on GCM and GMAC

Formalization of Section 3 ("A Zero Length Nonce Attack against GCM and GMAC") of Yaobin Shen,
*A Note on the Influence of a Zero Length Nonce on GCM and GMAC* (`arXiv:2608.06061`,
`main.tex:1241–1298`), verified strictly under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2608_06061.zeroNonceKeyPoly`: the polynomial equation
  `GHASH(X, A, C) + X + T = 0` over `GF(2^128)` satisfied by `H` (`main.tex:1274–1277`).
* `Papers.arxiv_2608_06061.gcmForgeNilTag`: forged authentication tag for an arbitrary `(A', C')`
  reusing the zero-length nonce (`main.tex:1280–1284`).
* `Papers.arxiv_2608_06061.gcmForgeObservedTag`: forged authentication tag for an arbitrary
  `(A', C')` using any observed valid tuple `(N₁, A₁, C₁, T₁)` (`main.tex:1285–1291`).

## Main results

* `Papers.arxiv_2608_06061.gcmJ0_nil`, `Papers.arxiv_2608_06061.gcmMask_nil`: Step 1(a)
  (`main.tex:1270`), showing `Y_0 = 0^128` and `E_K(Y_0) = H` for the zero-length nonce.
* `Papers.arxiv_2608_06061.gcmEncrypt_nil_tag`,
  `Papers.arxiv_2608_06061.gcmEncrypt_nil_tag_one_block`,
  `Papers.arxiv_2608_06061.gmacTag_nil`,
  `Papers.arxiv_2608_06061.gcmEncrypt_nil_empty_tag`: Step 1(b) (`main.tex:1274–1276`), the
  general, one-block cubic, GMAC, and direct-recovery tag equations.
* `Papers.arxiv_2608_06061.eval_zeroNonceKeyPoly_eq_zero`,
  `Papers.arxiv_2608_06061.zeroNonceKeyPoly_mem_roots_and_card_le`,
  `Papers.arxiv_2608_06061.zeroNonceKeyPoly_one_block_cubic`,
  `Papers.arxiv_2608_06061.zeroNonceKeyPoly_nil_nil_unique`: Step 2 (`main.tex:1277`),
  polynomial root recovery of `H` with exact degree-3 cubic bound in the one-block case and
  unique recovery for empty `(A, M)`.
* `Papers.arxiv_2608_06061.gcmForgeNil_passes_decrypt`,
  `Papers.arxiv_2608_06061.gmacForgeNil_passes_verify`,
  `Papers.arxiv_2608_06061.gcmForgeObserved_passes_decrypt`,
  `Papers.arxiv_2608_06061.gmacForgeObserved_passes_verify`: Step 3 (`main.tex:1280–1291`),
  universal forgery attacks against GCM and GMAC.
* `Papers.arxiv_2608_06061.gcmMask_recovery_of_encrypt`,
  `Papers.arxiv_2608_06061.gcmPlaintextBlock_recovery_of_counter_collision`,
  `Papers.arxiv_2608_06061.gcmPlaintextBit_recovery_of_counter_collision`,
  `Papers.arxiv_2608_06061.gcmPlaintextBlock_recovery_nil_zero96`: confidentiality loss via
  counter collision (`main.tex:1294–1297`).
-/

public section

namespace Papers.arxiv_2608_06061

open Cslib Cslib.Crypto Polynomial

variable {K F : Type*} [Field F]

/-! ### Step 1(a): Zero-length nonce forces `Y_0 = 0^128` and `E_K(Y_0) = H` (`main.tex:1270`) -/

/-- Step 1(a) (`main.tex:1270`): for the zero-length nonce `N = {}`, the initial counter block
collapses to `Y_0 = GHASH(H, {}, {}) = 0^128`. -/
@[simp]
theorem gcmJ0_nil (e : F ≃+ BitString 128) (H : BitString 128) :
    gcmJ0 e H [] = 0 := by
  rw [gcmJ0_of_length_ne_96 e H (by decide), gcmGhash_nil_nil]

/-- Consequence of Step 1(a) (`main.tex:1270, 1274`): for `N = {}`, the tag mask `E_K(Y_0)` equals
the hash subkey `H = E_K(0^128)`. -/
theorem gcmMask_nil (E : K → BitString 128 → BitString 128) (e : F ≃+ BitString 128) (key : K) :
    E key (gcmJ0 e (gcmHashKey E key) []) = gcmHashKey E key := by
  rw [gcmJ0_nil, gcmHashKey_eq]

/-! ### Step 1(b): Zero-length nonce tag equations (`main.tex:1274–1276`) -/

/-- Step 1(b) general form (`main.tex:1267–1274`): for arbitrary associated data `A` and plaintext
`M`, encrypting under the zero-length nonce produces tag `T = GHASH(H, A, C) ⊕ H`. -/
theorem gcmEncrypt_nil_tag (E : K → BitString 128 → BitString 128) (e : F ≃+ BitString 128)
    (key : K) (A M : List Bool) :
    (gcmEncrypt E e key [] A M).2 =
      gcmGhash e (gcmHashKey E key) A (gcmEncrypt E e key [] A M).1 + gcmHashKey E key := by
  rw [gcmEncrypt_snd, gcmTag_eq, gcmMask_nil E e key]

/-- GMAC specialization of Step 1(b): for arbitrary associated data `A`, the GMAC tag under the
zero-length nonce satisfies `T = GHASH(H, A, {}) ⊕ H`. -/
theorem gmacTag_nil (E : K → BitString 128 → BitString 128) (e : F ≃+ BitString 128)
    (key : K) (A : List Bool) :
    gmacTag E e key [] A = gcmGhash e (gcmHashKey E key) A [] + gcmHashKey E key := by
  rw [gmacTag_eq, gcmMask_nil E e key]

/-- Step 1(b) one-block cubic equation (`main.tex:1274–1276`): when `|A| = 128` and `|M| = 128`,
the zero-length nonce tag satisfies
`T = A · H^3 ⊕ C · H^2 ⊕ (str_64(128) ‖ str_64(128)) · H ⊕ H`. -/
theorem gcmEncrypt_nil_tag_one_block (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) {A M : List Bool}
    (hA : A.length = 128) (hM : M.length = 128) :
    let ct := (gcmEncrypt E e key [] A M).1
    let hC : ct.length = 128 := by simp [ct, hM]
    let h := e.symm (gcmHashKey E key)
    (gcmEncrypt E e key [] A M).2 =
      e (e.symm (fun j : Fin 128 => A[j.val]'(hA.symm ▸ j.isLt)) * h ^ 3 +
         e.symm (fun j : Fin 128 => ct[j.val]'(hC.symm ▸ j.isLt)) * h ^ 2 +
         e.symm (gcmLengthBlock 128 128) * h + h) := by
  dsimp only
  have hC : (gcmEncrypt E e key [] A M).1.length = 128 := by simp [hM]
  rw [gcmEncrypt_nil_tag, gcmGhash_one_block e (gcmHashKey E key) hA hC]
  conv_lhs => rw [← e.apply_symm_apply (gcmHashKey E key)]
  rw [← map_add, e.symm_apply_apply]

/-- GMAC one-block quadratic equation under the zero-length nonce (`|A| = 128`, `M = {}`). -/
theorem gmacTag_nil_one_block (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) {A : List Bool} (hA : A.length = 128) :
    let h := e.symm (gcmHashKey E key)
    gmacTag E e key [] A =
      e (e.symm (fun j : Fin 128 => A[j.val]'(hA.symm ▸ j.isLt)) * h ^ 2 +
         e.symm (gcmLengthBlock 128 0) * h + h) := by
  dsimp only
  rw [gmacTag_nil, gcmGhash_one_block_aad_nil e (gcmHashKey E key) hA]
  conv_lhs => rw [← e.apply_symm_apply (gcmHashKey E key)]
  rw [← map_add, e.symm_apply_apply]

/-- Direct single-query key recovery in the chosen-plaintext setting: querying GCM with
`N = {}`, `A = {}`, `M = {}` outputs the hash subkey `H` directly as the tag `T`. -/
theorem gcmEncrypt_nil_empty_tag (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) :
    (gcmEncrypt E e key [] [] []).2 = gcmHashKey E key := by
  rw [gcmEncrypt_nil_tag, gcmEncrypt_fst, gcmCtrCrypt_nil, gcmGhash_nil_nil, zero_add]

/-- Direct single-query GMAC key recovery: querying GMAC with `N = {}`, `A = {}` outputs `H`. -/
theorem gmacTag_nil_empty (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) :
    gmacTag E e key [] [] = gcmHashKey E key := by
  rw [gmacTag_nil, gcmGhash_nil_nil, zero_add]

/-! ### Step 2: Polynomial root recovery of `H` (`main.tex:1277`) -/

/-- The univariate polynomial `GHASH(X, A, C) + X + T` over `F` whose roots contain the encoded
hash subkey `e.symm H` (`main.tex:1274–1277`). -/
noncomputable def zeroNonceKeyPoly (e : F ≃+ BitString 128) (A ct : List Bool)
    (T : BitString 128) : F[X] :=
  ghashPoly e A ct + X + Polynomial.C (e.symm T)

/-- Evaluating `zeroNonceKeyPoly e A C T` at `h` equals
`e.symm (GHASH(e h, A, C) ⊕ e h ⊕ T)`. -/
theorem eval_zeroNonceKeyPoly (e : F ≃+ BitString 128) (A ct : List Bool) (T : BitString 128)
    (h : F) :
    (zeroNonceKeyPoly e A ct T).eval h =
      e.symm (gcmGhash e (e h) A ct + e h + T) := by
  simp only [zeroNonceKeyPoly, eval_add, eval_ghashPoly, eval_X, eval_C, map_add,
    e.symm_apply_apply]

/-- Step 2 root property (`main.tex:1274–1277`): for arbitrary `A` and `M`, the encoded hash key
`e.symm H` is always a root of `zeroNonceKeyPoly e A C T` where `(C, T) = gcmEncrypt ... [] A M`. -/
theorem eval_zeroNonceKeyPoly_eq_zero (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (A M : List Bool) :
    let ct := (gcmEncrypt E e key [] A M).1
    let T := (gcmEncrypt E e key [] A M).2
    (zeroNonceKeyPoly e A ct T).eval (e.symm (gcmHashKey E key)) = 0 := by
  dsimp only
  rw [eval_zeroNonceKeyPoly, e.apply_symm_apply, gcmEncrypt_nil_tag, BitString.add_self, map_zero]

/-- GMAC specialization of Step 2: `e.symm H` is a root of `zeroNonceKeyPoly e A [] T`. -/
theorem eval_zeroNonceKeyPoly_gmac_eq_zero (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (A : List Bool) :
    (zeroNonceKeyPoly e A [] (gmacTag E e key [] A)).eval (e.symm (gcmHashKey E key)) = 0 := by
  rw [eval_zeroNonceKeyPoly, e.apply_symm_apply, gmacTag_nil, BitString.add_self, map_zero]

/-- The degree of `zeroNonceKeyPoly e A C T` is at most `(gcmHashInput A C).length`
(`= ⌈|A|/128⌉ + ⌈|C|/128⌉ + 1`). -/
theorem natDegree_zeroNonceKeyPoly_le (e : F ≃+ BitString 128) (A ct : List Bool)
    (T : BitString 128) :
    (zeroNonceKeyPoly e A ct T).natDegree ≤ (gcmHashInput A ct).length := by
  have hlen : 1 ≤ (gcmHashInput A ct).length := by
    rw [length_gcmHashInput]
    omega
  rw [zeroNonceKeyPoly]
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C _).trans_le (Nat.zero_le _)))
  exact (natDegree_add_le _ _).trans
    (max_le (natDegree_ghashPoly_le e A ct) (natDegree_X_le.trans hlen))

/-- The linear coefficient of `zeroNonceKeyPoly e A C T` is
`e.symm (gcmLengthBlock |A| |C|) + 1`. -/
theorem coeff_one_zeroNonceKeyPoly (e : F ≃+ BitString 128) (A ct : List Bool)
    (T : BitString 128) :
    (zeroNonceKeyPoly e A ct T).coeff 1 =
      e.symm (gcmLengthBlock A.length ct.length) + 1 := by
  simp only [zeroNonceKeyPoly, coeff_add, coeff_one_ghashPoly, coeff_X_one, coeff_C_succ, add_zero]

/-- `zeroNonceKeyPoly e A C T` is nonzero whenever `e.symm (gcmLengthBlock |A| |C|) ≠ 1`. -/
theorem zeroNonceKeyPoly_ne_zero_of_lengthBlock_ne_one (e : F ≃+ BitString 128)
    (A ct : List Bool) (T : BitString 128)
    (hl : e.symm (gcmLengthBlock A.length ct.length) ≠ 1) :
    zeroNonceKeyPoly e A ct T ≠ 0 := by
  intro h0
  have h1 : (zeroNonceKeyPoly e A ct T).coeff 1 = 0 := by rw [h0, coeff_zero]
  rw [coeff_one_zeroNonceKeyPoly] at h1
  apply hl
  have hadd := congrArg (· + (1 : F)) h1
  rw [add_assoc, add_self_of_addEquiv_bitString e 1, add_zero, zero_add] at hadd
  exact hadd

/-- `zeroNonceKeyPoly e A C T` is nonzero whenever any data block of `A` or `C` (i.e., any block
before the final length block in `gcmHashInput A C`) is nonzero. -/
theorem zeroNonceKeyPoly_ne_zero_of_data_block_ne_zero (e : F ≃+ BitString 128)
    (A ct : List Bool) (T : BitString 128)
    (i : ℕ) (hi : i < (gcmBlocks A ++ gcmBlocks ct).length)
    (hblock : (gcmBlocks A ++ gcmBlocks ct)[i] ≠ 0) :
    zeroNonceKeyPoly e A ct T ≠ 0 := by
  have hi_in : i < (gcmHashInput A ct).length := by
    rw [gcmHashInput, List.length_append, List.length_singleton]
    omega
  have hk : 2 ≤ (gcmHashInput A ct).length - i := by
    rw [gcmHashInput, List.length_append, List.length_singleton]
    omega
  intro h0
  have hc : (zeroNonceKeyPoly e A ct T).coeff ((gcmHashInput A ct).length - i) = 0 := by
    rw [h0, coeff_zero]
  rw [zeroNonceKeyPoly, coeff_add, coeff_add, coeff_ghashPoly e A ct ⟨i, hi_in⟩,
    coeff_X, ite_eq_right (fun h => by omega), coeff_C, ite_eq_right (fun h => by omega),
    add_zero, add_zero] at hc
  have hget : (gcmHashInput A ct)[i] = (gcmBlocks A ++ gcmBlocks ct)[i] := by
    simp only [gcmHashInput]
    exact List.getElem_append_left hi
  rw [hget] at hc
  exact hblock (e.symm.injective (by rw [hc, map_zero]))

/-- Step 2 general finite-candidate recovery (`main.tex:1267–1277`): whenever
`zeroNonceKeyPoly e A C T ≠ 0`, the encoded hash key `e.symm H` belongs to its root multiset,
which has cardinality at most `⌈|A|/128⌉ + ⌈|C|/128⌉ + 1`. -/
theorem zeroNonceKeyPoly_mem_roots_and_card_le (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (A M : List Bool)
    (hne : zeroNonceKeyPoly e A (gcmEncrypt E e key [] A M).1
      (gcmEncrypt E e key [] A M).2 ≠ 0) :
    let ct := (gcmEncrypt E e key [] A M).1
    let T := (gcmEncrypt E e key [] A M).2
    e.symm (gcmHashKey E key) ∈ (zeroNonceKeyPoly e A ct T).roots ∧
      (zeroNonceKeyPoly e A ct T).roots.card ≤
        (A.length + 127) / 128 + (M.length + 127) / 128 + 1 := by
  dsimp only
  refine ⟨(mem_roots hne).mpr (eval_zeroNonceKeyPoly_eq_zero E e key A M), ?_⟩
  calc (zeroNonceKeyPoly e A (gcmEncrypt E e key [] A M).1
        (gcmEncrypt E e key [] A M).2).roots.card
      ≤ (zeroNonceKeyPoly e A (gcmEncrypt E e key [] A M).1
          (gcmEncrypt E e key [] A M).2).natDegree := card_roots' _
    _ ≤ (gcmHashInput A (gcmEncrypt E e key [] A M).1).length :=
        natDegree_zeroNonceKeyPoly_le e A _ _
    _ = (A.length + 127) / 128 + (M.length + 127) / 128 + 1 := by
        rw [length_gcmHashInput, length_gcmEncrypt_fst]

/-- Explicit cubic expansion of `zeroNonceKeyPoly e A C T` for one-block `A` and `C`
(`main.tex:1274–1277`). -/
theorem zeroNonceKeyPoly_one_block_eq (e : F ≃+ BitString 128)
    {A ct : List Bool} (hA : A.length = 128) (hC : ct.length = 128) (T : BitString 128) :
    zeroNonceKeyPoly e A ct T =
      Polynomial.C (e.symm (fun j : Fin 128 => A[j.val]'(hA.symm ▸ j.isLt))) * X ^ 3 +
      Polynomial.C (e.symm (fun j : Fin 128 => ct[j.val]'(hC.symm ▸ j.isLt))) * X ^ 2 +
      Polynomial.C (e.symm (gcmLengthBlock 128 128) + 1) * X +
      Polynomial.C (e.symm T) := by
  rw [zeroNonceKeyPoly, ghashPoly_one_block e hA hC, map_add, map_one]
  ring

/-- Step 2 one-block cubic key recovery (`main.tex:1266–1277`): when `|A| = 128`, `|M| = 128`,
and `A` is not the all-zero block, `zeroNonceKeyPoly e A C T` is a cubic polynomial of exact
degree `3`, `e.symm H` is one of its roots, and it has at most `3` roots in `F`. -/
theorem zeroNonceKeyPoly_one_block_cubic (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) {A M : List Bool}
    (hA : A.length = 128) (hM : M.length = 128) (hAnz : A ≠ List.replicate 128 false) :
    let ct := (gcmEncrypt E e key [] A M).1
    let T := (gcmEncrypt E e key [] A M).2
    (zeroNonceKeyPoly e A ct T).natDegree = 3 ∧
      zeroNonceKeyPoly e A ct T ≠ 0 ∧
      e.symm (gcmHashKey E key) ∈ (zeroNonceKeyPoly e A ct T).roots ∧
      (zeroNonceKeyPoly e A ct T).roots.card ≤ 3 := by
  dsimp only
  set ct := (gcmEncrypt E e key [] A M).1
  set T := (gcmEncrypt E e key [] A M).2
  have hC : ct.length = 128 := by simp [ct, hM]
  set a : BitString 128 := fun j : Fin 128 => A[j.val]'(hA.symm ▸ j.isLt)
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hAnz
    refine List.ext_getElem (by rw [hA, List.length_replicate]) fun i hi _ => ?_
    rw [List.getElem_replicate]
    have hbit := congrFun ha0 ⟨i, hA ▸ hi⟩
    exact hbit
  have hea_ne : e.symm a ≠ 0 := fun h0 => ha_ne (e.symm.injective (by rw [h0, map_zero]))
  have hdeg_le : (zeroNonceKeyPoly e A ct T).natDegree ≤ 3 := by
    have h1 := natDegree_zeroNonceKeyPoly_le e A ct T
    rw [length_gcmHashInput, hA, hC] at h1
    exact h1
  have hcoeff3 : (zeroNonceKeyPoly e A ct T).coeff 3 = e.symm a := by
    rw [zeroNonceKeyPoly_one_block_eq e hA hC T, coeff_add, coeff_add, coeff_add,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C_succ]
    simp [a]
  have hne : zeroNonceKeyPoly e A ct T ≠ 0 := fun h0 => by
    rw [h0, coeff_zero] at hcoeff3
    exact hea_ne hcoeff3.symm
  have hdeg_ge : 3 ≤ (zeroNonceKeyPoly e A ct T).natDegree :=
    le_natDegree_of_ne_zero (by rw [hcoeff3]; exact hea_ne)
  have hdeg : (zeroNonceKeyPoly e A ct T).natDegree = 3 := le_antisymm hdeg_le hdeg_ge
  have hmem : e.symm (gcmHashKey E key) ∈ (zeroNonceKeyPoly e A ct T).roots :=
    (mem_roots hne).mpr (eval_zeroNonceKeyPoly_eq_zero E e key A M)
  have hcard : (zeroNonceKeyPoly e A ct T).roots.card ≤ 3 :=
    (card_roots' _).trans_eq hdeg
  exact ⟨hdeg, hne, hmem, hcard⟩

/-- When `A = {}` and `M = {}`, `zeroNonceKeyPoly e [] [] T = X + C (e.symm T)` has degree `1`
and `e.symm H` is its unique root (`H = T`). -/
theorem zeroNonceKeyPoly_nil_nil_unique (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) :
    let T := (gcmEncrypt E e key [] [] []).2
    zeroNonceKeyPoly e [] [] T = X + Polynomial.C (e.symm T) ∧
      ∀ h : F, (zeroNonceKeyPoly e [] [] T).eval h = 0 ↔ e h = gcmHashKey E key := by
  dsimp only
  set T := (gcmEncrypt E e key [] [] []).2
  have hpoly : zeroNonceKeyPoly e [] [] T = X + Polynomial.C (e.symm T) := by
    rw [zeroNonceKeyPoly, ghashPoly_nil_nil, zero_add]
  refine ⟨hpoly, fun h => ?_⟩
  rw [hpoly, eval_add, eval_X, eval_C]
  have hT : T = gcmHashKey E key := gcmEncrypt_nil_empty_tag E e key
  constructor
  · intro hev
    have h1 := congrArg (· + e.symm T) hev
    rw [add_assoc, add_self_of_addEquiv_bitString e (e.symm T), add_zero, zero_add] at h1
    rw [h1, e.apply_symm_apply, hT]
  · intro heq
    rw [hT, ← heq, e.symm_apply_apply, add_self_of_addEquiv_bitString e h]

/-! ### Step 3, Bullet 1: Forgery by reusing the zero-length nonce (`main.tex:1280–1284`) -/

/-- Forged tag `T' = GHASH(H, A', C') ⊕ H` for reusing the zero-length nonce (`main.tex:1282`). -/
def gcmForgeNilTag (e : F ≃+ BitString 128) (H : BitString 128) (A' ct' : List Bool) :
    BitString 128 :=
  gcmGhash e H A' ct' + H

/-- Exact validity characterization for the zero-length nonce (`main.tex:1280–1284`):
`({}, A', C', T')` passes GCM authenticated decryption iff `T' = GHASH(H, A', C') ⊕ H`. -/
theorem gcmDecrypt_nil_ne_none_iff (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (A' ct' : List Bool) (T' : BitString 128) :
    gcmDecrypt E e key [] A' ct' T' ≠ none ↔
      T' = gcmForgeNilTag e (gcmHashKey E key) A' ct' := by
  rw [gcmDecrypt_ne_none_iff, gcmTag_eq, gcmMask_nil E e key, gcmForgeNilTag, eq_comm]

/-- Step 3, Bullet 1 for GCM (`main.tex:1280–1284`): with the recovered hash key `H`, the forged
tuple `({}, A', C', GHASH(H, A', C') ⊕ H)` passes GCM authenticated decryption for every
`(A', C')`. -/
theorem gcmForgeNil_passes_decrypt (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (A' ct' : List Bool) :
    gcmDecrypt E e key [] A' ct' (gcmForgeNilTag e (gcmHashKey E key) A' ct') =
      some (gcmCtrCrypt (E key) 0 ct') := by
  have htag : gcmTag E e key [] A' ct' = gcmForgeNilTag e (gcmHashKey E key) A' ct' := by
    rw [gcmTag_eq, gcmMask_nil E e key, gcmForgeNilTag]
  rw [gcmDecrypt_of_tag_eq E e key [] A' ct' htag, gcmJ0_nil]

/-- Step 3, Bullet 1 for GMAC (`main.tex:1280–1284`): with the recovered hash key `H`, the forged
tuple `({}, A', GHASH(H, A', {}) ⊕ H)` passes GMAC verification for every `A'`. -/
theorem gmacForgeNil_passes_verify (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (A' : List Bool) :
    gmacVerify E e key [] A' (gcmForgeNilTag e (gcmHashKey E key) A' []) = true := by
  rw [gmacVerify_eq_true_iff, gmacTag_nil, gcmForgeNilTag]

/-! ### Step 3, Bullet 2: Forgery using any observed valid tuple (`main.tex:1285–1291`) -/

/-- Forged tag `T' = GHASH(H, A', C') ⊕ GHASH(H, A₁, C₁) ⊕ T₁` built from any observed valid
tuple `(N₁, A₁, C₁, T₁)` (`main.tex:1288`). -/
def gcmForgeObservedTag (e : F ≃+ BitString 128) (H : BitString 128)
    (A₁ ct₁ : List Bool) (T₁ : BitString 128) (A' ct' : List Bool) : BitString 128 :=
  gcmGhash e H A' ct' + gcmGhash e H A₁ ct₁ + T₁

/-- Step 3, Bullet 2 exact validity criterion (`main.tex:1285–1291`): given any valid tuple
`(N₁, A₁, C₁, T₁)`, a new tuple `(N₁, A', C', T')` passes GCM authenticated decryption iff
`GHASH(H, A', C') ⊕ T' = GHASH(H, A₁, C₁) ⊕ T₁`. -/
theorem gcmDecrypt_observed_forge_iff (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (N₁ A₁ ct₁ : List Bool) (T₁ : BitString 128)
    (hvalid : gcmDecrypt E e key N₁ A₁ ct₁ T₁ ≠ none)
    (A' ct' : List Bool) (T' : BitString 128) :
    gcmDecrypt E e key N₁ A' ct' T' ≠ none ↔
      gcmGhash e (gcmHashKey E key) A' ct' + T' =
        gcmGhash e (gcmHashKey E key) A₁ ct₁ + T₁ := by
  rw [gcmDecrypt_ne_none_iff, gcmTag_eq] at hvalid ⊢
  rw [← hvalid, BitString.add_cancel_left]
  constructor
  · intro h
    rw [← h, BitString.add_cancel_left]
  · intro h
    rw [← h, BitString.add_cancel_left]

/-- Step 3, Bullet 2 for GCM (`main.tex:1285–1291`): given an encryption output
`(C₁, T₁) = gcmEncrypt E e key N₁ A₁ M₁` and any `(A', C', T')` satisfying
`GHASH(H, A', C') ⊕ T' = GHASH(H, A₁, C₁) ⊕ T₁`, the forged tuple `(N₁, A', C', T')` passes GCM
authenticated decryption. -/
theorem gcmForgeObserved_passes_decrypt (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (N₁ A₁ M₁ A' ct' : List Bool) (T' : BitString 128)
    (hforge : gcmGhash e (gcmHashKey E key) A' ct' + T' =
      gcmGhash e (gcmHashKey E key) A₁ (gcmEncrypt E e key N₁ A₁ M₁).1 +
        (gcmEncrypt E e key N₁ A₁ M₁).2) :
    gcmDecrypt E e key N₁ A' ct' T' =
      some (gcmCtrCrypt (E key) (gcmJ0 e (gcmHashKey E key) N₁) ct') := by
  have htag : gcmTag E e key N₁ A' ct' = T' := by
    rw [gcmEncrypt_snd, gcmTag_eq, BitString.add_cancel_left] at hforge
    rw [gcmTag_eq, ← hforge, BitString.add_cancel_left]
  exact gcmDecrypt_of_tag_eq E e key N₁ A' ct' htag

/-- Constructive form of Step 3, Bullet 2 for GCM: for any `(A', C')`, `gcmForgeObservedTag`
produces a tag passing decryption under `N₁`. -/
theorem gcmForgeObservedTag_passes_decrypt (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (N₁ A₁ M₁ A' ct' : List Bool) :
    let ct₁ := (gcmEncrypt E e key N₁ A₁ M₁).1
    let T₁ := (gcmEncrypt E e key N₁ A₁ M₁).2
    gcmDecrypt E e key N₁ A' ct'
      (gcmForgeObservedTag e (gcmHashKey E key) A₁ ct₁ T₁ A' ct') =
      some (gcmCtrCrypt (E key) (gcmJ0 e (gcmHashKey E key) N₁) ct') := by
  dsimp only
  refine gcmForgeObserved_passes_decrypt E e key N₁ A₁ M₁ A' ct' _ ?_
  rw [gcmForgeObservedTag, ← add_assoc, ← add_assoc, BitString.add_self, zero_add]

/-- Step 3, Bullet 2 for GMAC (`main.tex:1285–1291`): given an observed GMAC tuple `(N₁, A₁, T₁)`
with `T₁ = gmacTag E e key N₁ A₁`, any `(A', T')` satisfying
`GHASH(H, A', {}) ⊕ T' = GHASH(H, A₁, {}) ⊕ T₁` passes GMAC verification. -/
theorem gmacForgeObserved_passes_verify (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (N₁ A₁ A' : List Bool) (T' : BitString 128)
    (hforge : gcmGhash e (gcmHashKey E key) A' [] + T' =
      gcmGhash e (gcmHashKey E key) A₁ [] + gmacTag E e key N₁ A₁) :
    gmacVerify E e key N₁ A' T' = true := by
  rw [gmacTag_eq, BitString.add_cancel_left] at hforge
  rw [gmacVerify_eq_true_iff, gmacTag_eq, ← hforge, BitString.add_cancel_left]

/-- Constructive form of Step 3, Bullet 2 for GMAC: for any `A'`, `gcmForgeObservedTag` produces
a valid GMAC tag under `N₁`. -/
theorem gmacForgeObservedTag_passes_verify (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (N₁ A₁ A' : List Bool) :
    gmacVerify E e key N₁ A'
      (gcmForgeObservedTag e (gcmHashKey E key) A₁ [] (gmacTag E e key N₁ A₁) A' []) = true := by
  refine gmacForgeObserved_passes_verify E e key N₁ A₁ A' _ ?_
  rw [gcmForgeObservedTag, ← add_assoc, ← add_assoc, BitString.add_self, zero_add]

/-! ### Confidentiality loss via counter collision (`main.tex:1294–1297`) -/

/-- Mask extraction (`main.tex:1294`): knowing `H` and observing `(C', T') = gcmEncrypt ...`,
the adversary recovers `E_K(Y_0') = T' ⊕ GHASH(H, A', C')`. -/
theorem gcmMask_recovery_of_encrypt (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (N' A' M' : List Bool) :
    let ct' := (gcmEncrypt E e key N' A' M').1
    let T' := (gcmEncrypt E e key N' A' M').2
    E key (gcmJ0 e (gcmHashKey E key) N') =
      T' + gcmGhash e (gcmHashKey E key) A' ct' := by
  dsimp only
  rw [gcmEncrypt_snd, gcmTag_eq, add_comm (gcmGhash _ _ _ _), BitString.add_cancel_right]

/-- Confidentiality loss on a full block (`main.tex:1295–1297`): if counter `Y_{i+1}` of query
`(N, A, M)` collides with `Y_0'` of query `(N', A', M')`, then the adversary recovers the `i`-th
full plaintext block via `M_i = C_i ⊕ T' ⊕ GHASH(H, A', C')`. -/
theorem gcmPlaintextBlock_recovery_of_counter_collision
    (E : K → BitString 128 → BitString 128) (e : F ≃+ BitString 128) (key : K)
    (N A M N' A' M' : List Bool) (i : ℕ) (hi : (i + 1) * 128 ≤ M.length)
    (hcoll : gcmInc32^[i + 1] (gcmJ0 e (gcmHashKey E key) N) =
      gcmJ0 e (gcmHashKey E key) N') :
    let ct := (gcmEncrypt E e key N A M).1
    let ct' := (gcmEncrypt E e key N' A' M').1
    let T' := (gcmEncrypt E e key N' A' M').2
    (gcmBlocks M)[i]'(by rw [length_gcmBlocks]; omega) =
      (gcmBlocks ct)[i]'(by rw [length_gcmBlocks, length_gcmEncrypt_fst]; omega) +
        T' + gcmGhash e (gcmHashKey E key) A' ct' := by
  dsimp only
  have hblk :
      (gcmBlocks (gcmEncrypt E e key N A M).1)[i]'(by
          rw [length_gcmBlocks, length_gcmEncrypt_fst]; omega) =
        (gcmBlocks (gcmCtrCrypt (E key) (gcmJ0 e (gcmHashKey E key) N) M))[i]'(by
          rw [length_gcmBlocks, length_gcmCtrCrypt]; omega) :=
    List.getElem_of_eq (congrArg gcmBlocks (gcmEncrypt_fst E e key N A M)) _
  rw [hblk, gcmBlocks_gcmCtrCrypt_getElem (E key) _ M i hi, hcoll,
    gcmMask_recovery_of_encrypt E e key N' A' M', add_assoc, add_assoc,
    BitString.add_self, add_zero]

/-- Bit-level confidentiality loss (`main.tex:1295–1297`), covering both full blocks and partial
final blocks `M_m^*`: if counter `Y_{i+1}` of `(N, A, M)` collides with `Y_0'` of `(N', A', M')`,
then every bit `i * 128 + j < |M|` is recovered from `C`, `T'`, and `GHASH(H, A', C')`. -/
theorem gcmPlaintextBit_recovery_of_counter_collision
    (E : K → BitString 128 → BitString 128) (e : F ≃+ BitString 128) (key : K)
    (N A M N' A' M' : List Bool) (i : ℕ) (j : Fin 128)
    (hlt : i * 128 + (j : ℕ) < M.length)
    (hcoll : gcmInc32^[i + 1] (gcmJ0 e (gcmHashKey E key) N) =
      gcmJ0 e (gcmHashKey E key) N') :
    let ct := (gcmEncrypt E e key N A M).1
    let ct' := (gcmEncrypt E e key N' A' M').1
    let T' := (gcmEncrypt E e key N' A' M').2
    M[i * 128 + (j : ℕ)] =
      Bool.xor (ct[i * 128 + (j : ℕ)]'(by rw [length_gcmEncrypt_fst]; exact hlt))
        ((T' + gcmGhash e (gcmHashKey E key) A' ct') j) := by
  dsimp only
  have hdiv : (i * 128 + (j : ℕ)) / 128 = i := by omega
  have hmod : (⟨(i * 128 + (j : ℕ)) % 128, Nat.mod_lt _ (by decide)⟩ : Fin 128) = j := by
    ext; simp only; omega
  have hbit :
      (gcmEncrypt E e key N A M).1[i * 128 + (j : ℕ)]'(by
          rw [length_gcmEncrypt_fst]; exact hlt) =
        (gcmCtrCrypt (E key) (gcmJ0 e (gcmHashKey E key) N) M)[i * 128 + (j : ℕ)]'(by
          rw [length_gcmCtrCrypt]; exact hlt) :=
    List.getElem_of_eq (gcmEncrypt_fst E e key N A M) _
  rw [hbit, gcmCtrCrypt_getElem _ _ _ _ hlt, hdiv, hmod, hcoll,
    gcmMask_recovery_of_encrypt E e key N' A' M', Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Deterministic counter collision induced by the zero-length nonce: the first counter block
`Y_1 = inc(Y_0)` for `N = {}` coincides with the initial counter `Y_0'` of the standard 96-bit
all-zero nonce `N' = 0^96`. -/
theorem gcmCounter_collision_nil_zero96 (e : F ≃+ BitString 128) (H : BitString 128) :
    gcmInc32^[1] (gcmJ0 e H []) = gcmJ0 e H (List.replicate 96 false) := by
  rw [Function.iterate_one, gcmJ0_nil, gcmInc32_zero,
    gcmJ0_of_length_eq_96 e H (List.length_replicate)]
  congr 1
  funext i
  exact (List.getElem_replicate (n := 96) (a := false) (i := i.val) (h := by simp [i.isLt])).symm

/-- Deterministic first-block plaintext recovery when a zero-length nonce query `(N = {}, A, M)`
and a standard 96-bit zero-nonce query `(N' = 0^96, A', M')` are both observed under key `K`. -/
theorem gcmPlaintextBlock_recovery_nil_zero96
    (E : K → BitString 128 → BitString 128) (e : F ≃+ BitString 128) (key : K)
    (A M A' M' : List Bool) (hM : 128 ≤ M.length) :
    let ct := (gcmEncrypt E e key [] A M).1
    let ct' := (gcmEncrypt E e key (List.replicate 96 false) A' M').1
    let T' := (gcmEncrypt E e key (List.replicate 96 false) A' M').2
    (gcmBlocks M)[0]'(by rw [length_gcmBlocks]; omega) =
      (gcmBlocks ct)[0]'(by rw [length_gcmBlocks, length_gcmEncrypt_fst]; omega) +
        T' + gcmGhash e (gcmHashKey E key) A' ct' :=
  gcmPlaintextBlock_recovery_of_counter_collision E e key [] A M (List.replicate 96 false) A' M'
    0 (by simpa using hM) (gcmCounter_collision_nil_zero96 e (gcmHashKey E key))

end Papers.arxiv_2608_06061
