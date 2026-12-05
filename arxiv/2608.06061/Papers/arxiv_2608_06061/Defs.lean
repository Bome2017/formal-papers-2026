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

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
public import CslibFrontier.Crypto.Protocols.MAC.GHASH
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# GCM and GMAC Specification

Formalization of Section 2 ("Description of GCM and GMAC") of Yaobin Shen, *A Note on the
Influence of a Zero Length Nonce on GCM and GMAC* (`arXiv:2608.06061`, `main.tex:1127–1217`),
built directly on the canonical `Cslib.BitString`, `Cslib.Crypto.ghashBits`,
`Cslib.Crypto.gcmBlocks`, `Cslib.Crypto.gcmLengthBlock`, `Cslib.Crypto.gcmHashInput`, and
`Cslib.Crypto.NonceCipher` definitions from `Cslib` and `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2608_06061.intToStr`, `Papers.arxiv_2608_06061.strToInt`: big-endian
  conversions between natural numbers and fixed-width bit strings (`main.tex:1145–1147`).
* `Papers.arxiv_2608_06061.gcmInc32`: 32-bit counter increment modulo `2 ^ 32` on the
  rightmost 32 bits of a 128-bit block (`main.tex:1191–1195`).
* `Papers.arxiv_2608_06061.gcmGhash`, `Papers.arxiv_2608_06061.ghashListPoly`,
  `Papers.arxiv_2608_06061.ghashPoly`: GCM's `GHASH` function and its univariate
  polynomial over `GF(2^128)` (`main.tex:1156–1169`).
* `Papers.arxiv_2608_06061.gcmHashKey`, `Papers.arxiv_2608_06061.gcmJ0`,
  `Papers.arxiv_2608_06061.gcmCtrCrypt`, `Papers.arxiv_2608_06061.gcmTag`,
  `Papers.arxiv_2608_06061.gcmEncrypt`, `Papers.arxiv_2608_06061.gcmDecrypt`,
  `Papers.arxiv_2608_06061.gcmNonceCipher`: GCM authenticated encryption and decryption
  (`main.tex:1171–1214`).
* `Papers.arxiv_2608_06061.gmacTag`, `Papers.arxiv_2608_06061.gmacVerify`: GMAC as the
  empty-plaintext specialization of GCM (`main.tex:1130–1134, 1216–1217`).

## Main results

* `Papers.arxiv_2608_06061.strToInt_intToStr`,
  `Papers.arxiv_2608_06061.intToStr_strToInt`: round-trip identities for big-endian
  bit-string encoding.
* `Papers.arxiv_2608_06061.eval_ghashPoly`, `Papers.arxiv_2608_06061.coeff_ghashListPoly`,
  `Papers.arxiv_2608_06061.natDegree_ghashPoly_le`: polynomial characterization of `GHASH`.
* `Papers.arxiv_2608_06061.gcmDecrypt_gcmEncrypt`,
  `Papers.arxiv_2608_06061.gcmNonceCipher_correct`,
  `Papers.arxiv_2608_06061.gmacVerify_gmacTag`: decryption and verification correctness of
  GCM and GMAC under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_06061

open Cslib Cslib.Crypto Polynomial

/-! ### Characteristic-2 helpers from an additive bit-string encoding -/

/-- Any additive group additively isomorphic to `BitString w` has exponent 2 (`x + x = 0`). -/
theorem add_self_of_addEquiv_bitString {F : Type*} [AddCommGroup F] {w : ℕ}
    (e : F ≃+ BitString w) (x : F) : x + x = 0 :=
  e.injective (by rw [map_add, map_zero, BitString.add_self])

/-! ### Big-endian integer/bit-string conversions and `inc` (`main.tex:1143–1147, 1191–1195`) -/

/-- Big-endian `r`-bit binary representation `\inttostr{r}(m)` of a non-negative integer `m`
(`main.tex:1145–1146`): bit `0` is the most significant bit (`2 ^ (r - 1)`) and bit `r - 1`
is the least significant bit (`2 ^ 0`). -/
def intToStr (r : ℕ) (m : ℕ) : BitString r :=
  fun i => m.testBit (r - 1 - (i : ℕ))

/-- Bit `i` of `intToStr r m` is bit `r - 1 - i` of `m`. -/
@[simp]
theorem intToStr_apply (r m : ℕ) (i : Fin r) :
    intToStr r m i = m.testBit (r - 1 - (i : ℕ)) := by
  rfl

/-- `intToStr r 0` is the all-zero `r`-bit string `0^r`. -/
@[simp]
theorem intToStr_zero (r : ℕ) : intToStr r 0 = 0 := by
  funext i
  exact Nat.zero_testBit (r - 1 - (i : ℕ))

/-- `intToStr r` depends only on `m % 2 ^ r`. -/
theorem intToStr_mod (r m : ℕ) : intToStr r (m % 2 ^ r) = intToStr r m := by
  funext i
  simp only [intToStr_apply, Nat.testBit_mod_two_pow]
  have hi : r - 1 - (i : ℕ) < r := by omega
  simp [hi]

/-- Big-endian unsigned integer value `\strtoint(x)` of an `r`-bit string `x`
(`main.tex:1147`). -/
def strToInt {r : ℕ} (x : BitString r) : ℕ :=
  ∑ i : Fin r, (x i).toNat * 2 ^ (r - 1 - (i : ℕ))

/-- The all-zero `r`-bit string has integer value `0`. -/
@[simp]
theorem strToInt_zero (r : ℕ) : strToInt (0 : BitString r) = 0 := by
  unfold strToInt
  refine Finset.sum_eq_zero fun i _ => ?_
  change false.toNat * 2 ^ (r - 1 - (i : ℕ)) = 0
  simp

/-- The big-endian integer value of an `r`-bit string is strictly below `2 ^ r`. -/
theorem strToInt_lt {r : ℕ} (x : BitString r) : strToInt x < 2 ^ r := by
  have hbound : ∑ i : Fin r, (x i).toNat * 2 ^ (r - 1 - (i : ℕ)) ≤
      ∑ i : Fin r, 2 ^ (r - 1 - (i : ℕ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hb : (x i).toNat ≤ 1 := Bool.toNat_le (x i)
    simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ (r - 1 - (i : ℕ))) hb
  have hgeom : ∑ i : Fin r, 2 ^ (r - 1 - (i : ℕ)) = 2 ^ r - 1 := by
    have hrev : ∑ i : Fin r, 2 ^ (r - 1 - (i : ℕ)) = ∑ i : Fin r, 2 ^ (i : ℕ) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
      congr 1
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hrev]
    clear hrev hbound x
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      omega
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  unfold strToInt
  omega

/-- Bit `j` of `strToInt x` is `x ⟨r - 1 - j, _⟩` for `j < r`, and `false` for `j ≥ r`. -/
theorem testBit_strToInt {r : ℕ} (x : BitString r) (j : ℕ) :
    (strToInt x).testBit j = if h : j < r then x ⟨r - 1 - j, by omega⟩ else false := by
  have hrev : strToInt x = (BitString.equivFin r (fun i : Fin r => x (Fin.rev i)) : ℕ) := by
    rw [BitString.val_equivFin_eq_sum]
    unfold strToInt
    refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).symm
    have hidx : r - 1 - (Fin.rev i : ℕ) = (i : ℕ) := by
      simp only [Fin.val_rev]; omega
    simp only [Fin.revPerm_apply, hidx]
  have hlsb : BitString.lsbValue (List.ofFn (fun k : Fin r => x (Fin.rev k))) =
      (BitString.equivFin r (fun k : Fin r => x (Fin.rev k)) : ℕ) := by
    clear hrev
    induction r with
    | zero => simp [BitString.lsbValue]
    | succ r ih =>
      have hcons :
          (fun i : Fin (r + 1) => x (Fin.rev i)) =
            Fin.cons (x (Fin.rev 0)) (fun i : Fin r => x (Fin.rev i.succ)) := by
        funext i
        refine Fin.cases rfl (fun k => rfl) i
      have hstep :
          (fun i : Fin r => x (Fin.rev i.succ)) =
            (fun i : Fin r => (fun k : Fin r => x k.castSucc) (Fin.rev i)) := by
        funext i
        congr 1
        ext
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [List.ofFn_succ, BitString.lsbValue]
      conv_rhs => rw [hcons, BitString.val_equivFin_cons]
      rw [hstep, ih (fun k : Fin r => x k.castSucc)]
  rw [hrev, ← hlsb, BitString.testBit_lsbValue]
  by_cases hj : j < r
  · have hlen : j < (List.ofFn fun k : Fin r => x (Fin.rev k)).length := by
      rw [List.length_ofFn]; exact hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      List.getElem_ofFn]
    simp only [hj, ↓reduceDIte]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  · have hlen : (List.ofFn fun k : Fin r => x (Fin.rev k)).length ≤ j := by
      rw [List.length_ofFn]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    simp only [hj, ↓reduceDIte]

/-- Round-trip identity: `intToStr r (strToInt x) = x`. -/
@[simp]
theorem intToStr_strToInt {r : ℕ} (x : BitString r) : intToStr r (strToInt x) = x := by
  funext i
  have hi : r - 1 - (i : ℕ) < r := by omega
  simp only [intToStr_apply, testBit_strToInt, hi, ↓reduceDIte]
  congr 1
  ext
  simp only
  omega

/-- Round-trip identity: `strToInt (intToStr r m) = m % 2 ^ r`. -/
@[simp]
theorem strToInt_intToStr_mod (r m : ℕ) : strToInt (intToStr r m) = m % 2 ^ r := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_strToInt, Nat.testBit_mod_two_pow]
  by_cases hj : j < r
  · simp only [hj, ↓reduceDIte, decide_true, Bool.true_and, intToStr_apply]
    congr 1
    omega
  · simp [hj]

/-- Round-trip identity below `2 ^ r`: `strToInt (intToStr r m) = m`. -/
theorem strToInt_intToStr {r m : ℕ} (hm : m < 2 ^ r) : strToInt (intToStr r m) = m := by
  rw [strToInt_intToStr_mod, Nat.mod_eq_of_lt hm]

/-- `Cslib.Crypto.gcmLengthBlock a b` is the concatenation of the two 64-bit big-endian
representations `intToStr 64 a` and `intToStr 64 b` (`main.tex:1168`). -/
theorem gcmLengthBlock_eq_append (a b : ℕ) :
    gcmLengthBlock a b = Fin.append (intToStr 64 a) (intToStr 64 b) := by
  funext j
  by_cases hj : (j : ℕ) < 64
  · have hcast : j = Fin.castAdd 64 ⟨(j : ℕ), hj⟩ := by ext; rfl
    rw [hcast, Fin.append_left]
    simp [gcmLengthBlock, hj, intToStr]
  · have hsub : (j : ℕ) - 64 < 64 := by omega
    have hnat : j = Fin.natAdd 64 ⟨(j : ℕ) - 64, hsub⟩ := by
      ext; simp only [Fin.val_natAdd]; omega
    rw [hnat, Fin.append_right]
    have hnot : ¬ (64 + ((j : ℕ) - 64) < 64) := by omega
    simp only [gcmLengthBlock, Fin.val_natAdd, hnot, ↓reduceIte, intToStr_apply]
    congr 1
    omega

/-- `gcmLengthBlock 0 0` is the all-zero 128-bit block `0^128`. -/
@[simp]
theorem gcmLengthBlock_zero_zero : gcmLengthBlock 0 0 = 0 := by
  funext j
  change (if (j : ℕ) < 64 then (0 : ℕ).testBit (63 - (j : ℕ))
    else (0 : ℕ).testBit (127 - (j : ℕ))) = false
  split_ifs <;> exact Nat.zero_testBit _

/-- The 32-bit counter increment function `\mathrm{inc}(X)` of GCM (`main.tex:1191–1195`):
preserves the leftmost 96 bits and increments the rightmost 32 bits modulo `2 ^ 32`. -/
def gcmInc32 (x : BitString 128) : BitString 128 :=
  Fin.append (BitString.fstBits (a := 96) (b := 32) x)
    (intToStr 32 ((strToInt (BitString.sndBits (a := 96) (b := 32) x) + 1) % 2 ^ 32))

/-- `gcmInc32` preserves the leftmost 96 bits of its input. -/
@[simp]
theorem fstBits_gcmInc32 (x : BitString 128) :
    BitString.fstBits (a := 96) (b := 32) (gcmInc32 x) =
      BitString.fstBits (a := 96) (b := 32) x := by
  simp [gcmInc32]

/-- `gcmInc32` increments the rightmost 32 bits modulo `2 ^ 32`. -/
@[simp]
theorem sndBits_gcmInc32 (x : BitString 128) :
    BitString.sndBits (a := 96) (b := 32) (gcmInc32 x) =
      intToStr 32 ((strToInt (BitString.sndBits (a := 96) (b := 32) x) + 1) % 2 ^ 32) := by
  simp [gcmInc32]

/-- Incrementing the all-zero 128-bit block yields `0^96 ‖ 0^31 ‖ 1`. -/
theorem gcmInc32_zero :
    gcmInc32 0 = Fin.append (0 : BitString 96) (intToStr 32 1) := by
  have hfst : BitString.fstBits (a := 96) (b := 32) (0 : BitString 128) = 0 := rfl
  have hsnd : BitString.sndBits (a := 96) (b := 32) (0 : BitString 128) = 0 := rfl
  rw [gcmInc32, hfst, hsnd, strToInt_zero, zero_add, Nat.mod_eq_of_lt (by decide)]

/-! ### `GHASH` and its univariate polynomial (`main.tex:1156–1169`) -/

/-- `GHASH(H, A, C)` on 128-bit blocks via `Cslib.Crypto.ghashBits` and
`Cslib.Crypto.gcmHashInput` (`main.tex:1156–1169`). -/
def gcmGhash {F : Type*} [Field F] (e : F ≃+ BitString 128) (H : BitString 128)
    (A C : List Bool) : BitString 128 :=
  ghashBits e H (gcmHashInput A C)

/-- `gcmGhash` evaluates `Cslib.Crypto.ghash` over `F` on the blocks of `gcmHashInput A C`. -/
theorem gcmGhash_eq_ghash {F : Type*} [Field F] (e : F ≃+ BitString 128) (H : BitString 128)
    (A C : List Bool) :
    gcmGhash e H A C = e (ghash (e.symm H) ((gcmHashInput A C).map e.symm)) :=
  ghashBits_def e H (gcmHashInput A C)

/-- `gcmGhash` matches the left-to-right Horner recurrence `X_0 = 0^128`,
`X_i = (X_{i-1} ⊕ Z_i) · H` over the blocks `Z = gcmHashInput A C` (`main.tex:1162–1169`). -/
theorem gcmGhash_eq_foldl {F : Type*} [Field F] (e : F ≃+ BitString 128) (H : BitString 128)
    (A C : List Bool) :
    gcmGhash e H A C =
      (gcmHashInput A C).foldl
        (fun acc blk => e ((e.symm acc + e.symm blk) * e.symm H)) 0 := by
  rw [gcmGhash_eq_ghash]
  suffices ∀ z : List (BitString 128),
      e (ghash (e.symm H) (z.map e.symm)) =
        z.foldl (fun acc blk => e ((e.symm acc + e.symm blk) * e.symm H)) 0 from
    this (gcmHashInput A C)
  intro z
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z blk ih =>
    rw [List.map_append, List.map_singleton, ghash_concat, List.foldl_concat, ← ih,
      e.symm_apply_apply]

/-- `gcmGhash` on empty associated data and empty ciphertext is `0^128` (`main.tex:1270`). -/
@[simp]
theorem gcmGhash_nil_nil {F : Type*} [Field F] (e : F ≃+ BitString 128) (H : BitString 128) :
    gcmGhash e H [] [] = 0 := by
  rw [gcmGhash_eq_ghash]
  have hblocks : gcmBlocks [] = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_gcmBlocks]
    rfl
  have hin : gcmHashInput [] [] = [0] := by
    rw [gcmHashInput, hblocks, List.append_nil, List.nil_append, List.length_nil,
      gcmLengthBlock_zero_zero]
  rw [hin, List.map_singleton, map_zero, show [0] = ([] : List F) ++ [0] from rfl,
    ghash_concat, ghash_nil, add_zero, zero_mul, map_zero]

/-- `gcmBlocks` of a single 128-bit list `List.ofFn b` is the singleton `[b]`. -/
theorem gcmBlocks_ofFn (b : BitString 128) : gcmBlocks (List.ofFn b) = [b] := by
  have hlen : (gcmBlocks (List.ofFn b)).length = 1 := by
    rw [length_gcmBlocks, List.length_ofFn]
  refine List.ext_getElem (by rw [hlen, List.length_singleton]) fun i hi _ => ?_
  have hi0 : i = 0 := by omega
  subst hi0
  funext j
  have h0 : 0 < (((List.ofFn b).length + 127) / 128 * 128) / 128 := by
    rw [List.length_ofFn]; decide
  have hget := BitString.padBlocks_getElem_apply 128
    (((List.ofFn b).length + 127) / 128 * 128) (List.ofFn b) 0 h0 j
  rw [List.getElem_singleton]
  have heq : ((gcmBlocks (List.ofFn b))[0]'hi) j =
      ((BitString.padBlocks 128 (((List.ofFn b).length + 127) / 128 * 128)
        (List.ofFn b))[0]'(by rw [BitString.length_padBlocks]; exact h0)) j := rfl
  rw [heq, hget, zero_mul, zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt), Option.getD_some,
    List.getElem_ofFn]

/-- Every 128-bit list `s` satisfies `gcmBlocks s = [fun j => s[j]]`. -/
theorem gcmBlocks_of_length_128 {s : List Bool} (hs : s.length = 128) :
    gcmBlocks s = [fun j : Fin 128 => s[j.val]'(hs.symm ▸ j.isLt)] := by
  have hof : s = List.ofFn (fun j : Fin 128 => s[j.val]'(hs.symm ▸ j.isLt)) := by
    refine List.ext_getElem (by rw [List.length_ofFn]; exact hs) fun i hi _ => ?_
    rw [List.getElem_ofFn]
  conv_lhs => rw [hof]
  exact gcmBlocks_ofFn _

/-- Explicit one-block expansion of `gcmGhash` when `|A| = 128` and `|C| = 128`
(`main.tex:1274–1276`). -/
theorem gcmGhash_one_block {F : Type*} [Field F] (e : F ≃+ BitString 128) (H : BitString 128)
    {A ct : List Bool} (hA : A.length = 128) (hC : ct.length = 128) :
    gcmGhash e H A ct =
      e (e.symm (fun j : Fin 128 => A[j.val]'(hA.symm ▸ j.isLt)) * e.symm H ^ 3 +
         e.symm (fun j : Fin 128 => ct[j.val]'(hC.symm ▸ j.isLt)) * e.symm H ^ 2 +
         e.symm (gcmLengthBlock 128 128) * e.symm H) := by
  have hlen : gcmLengthBlock A.length ct.length = gcmLengthBlock 128 128 := by rw [hA, hC]
  rw [gcmGhash_eq_ghash, gcmHashInput, gcmBlocks_of_length_128 hA, gcmBlocks_of_length_128 hC,
    hlen]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, ghash_cons,
    ghash_nil, List.length_cons, List.length_nil, add_zero]
  congr 1
  ring

/-- Explicit one-block expansion of `gcmGhash` for GMAC (`|A| = 128`, `C = []`). -/
theorem gcmGhash_one_block_aad_nil {F : Type*} [Field F] (e : F ≃+ BitString 128)
    (H : BitString 128) {A : List Bool} (hA : A.length = 128) :
    gcmGhash e H A [] =
      e (e.symm (fun j : Fin 128 => A[j.val]'(hA.symm ▸ j.isLt)) * e.symm H ^ 2 +
         e.symm (gcmLengthBlock 128 0) * e.symm H) := by
  have hnil : gcmBlocks [] = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_gcmBlocks]
    rfl
  have hlen : gcmLengthBlock A.length ([] : List Bool).length = gcmLengthBlock 128 0 := by
    rw [hA, List.length_nil]
  rw [gcmGhash_eq_ghash, gcmHashInput, gcmBlocks_of_length_128 hA, hnil, hlen]
  simp only [List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    ghash_cons, ghash_nil, List.length_cons, List.length_nil, add_zero]
  congr 1
  ring

/-- Univariate polynomial `z[0] X ^ v + z[1] X ^ (v - 1) + ⋯ + z[v - 1] X` over `F`
associated to a block list `z : List F`. -/
noncomputable def ghashListPoly {F : Type*} [Field F] : List F → F[X]
  | [] => 0
  | a :: z => Polynomial.C a * X ^ (z.length + 1) + ghashListPoly z

/-- `ghashListPoly [] = 0`. -/
@[simp]
theorem ghashListPoly_nil {F : Type*} [Field F] : ghashListPoly ([] : List F) = 0 := by
  rfl

/-- Recursion equation for `ghashListPoly` on a cons list. -/
@[simp]
theorem ghashListPoly_cons {F : Type*} [Field F] (a : F) (z : List F) :
    ghashListPoly (a :: z) = Polynomial.C a * X ^ (z.length + 1) + ghashListPoly z := by
  rfl

/-- Evaluating `ghashListPoly z` at `h` equals `Cslib.Crypto.ghash h z`. -/
theorem eval_ghashListPoly {F : Type*} [Field F] (h : F) (z : List F) :
    (ghashListPoly z).eval h = ghash h z := by
  induction z with
  | nil => simp
  | cons a z ih =>
    rw [ghashListPoly_cons, eval_add, eval_mul, eval_C, eval_pow, eval_X, ih, ghash_cons]

/-- The degree of `ghashListPoly z` is at most `z.length`. -/
theorem natDegree_ghashListPoly_le {F : Type*} [Field F] (z : List F) :
    (ghashListPoly z).natDegree ≤ z.length := by
  induction z with
  | nil => simp
  | cons a z ih =>
    rw [ghashListPoly_cons, List.length_cons]
    exact (natDegree_add_le _ _).trans
      (max_le (natDegree_C_mul_X_pow_le _ _) (ih.trans (Nat.le_succ _)))

/-- `ghashListPoly z` has zero constant term. -/
@[simp]
theorem coeff_zero_ghashListPoly {F : Type*} [Field F] (z : List F) :
    (ghashListPoly z).coeff 0 = 0 := by
  induction z with
  | nil => simp
  | cons a z ih =>
    have hne : (0 : ℕ) ≠ z.length + 1 := by omega
    simp only [ghashListPoly_cons, coeff_add, coeff_C_mul_X_pow, hne, ↓reduceIte, zero_add, ih]

/-- Coefficient `z.length - i` of `ghashListPoly z` is `z[i]`. -/
theorem coeff_ghashListPoly {F : Type*} [Field F] (z : List F) (i : Fin z.length) :
    (ghashListPoly z).coeff (z.length - (i : ℕ)) = z[i] := by
  induction z with
  | nil => exact Fin.elim0 i
  | cons a z ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [List.length_cons, Fin.val_zero, Nat.sub_zero, ghashListPoly_cons, coeff_add,
        coeff_C_mul_X_pow, ↓reduceIte]
      have hgt : (ghashListPoly z).natDegree < z.length + 1 :=
        Nat.lt_succ_of_le (natDegree_ghashListPoly_le z)
      rw [coeff_eq_zero_of_natDegree_lt hgt, add_zero]
      rfl
    · intro j
      have hne : z.length - (j : ℕ) ≠ z.length + 1 := by omega
      simp only [List.length_cons, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ghashListPoly_cons,
        coeff_add, coeff_C_mul_X_pow, hne, ↓reduceIte, zero_add]
      exact ih j

/-- The coefficient of `X ^ 1` in `ghashListPoly z` is the last block `z.getLastD 0`. -/
theorem coeff_one_ghashListPoly {F : Type*} [Field F] (z : List F) :
    (ghashListPoly z).coeff 1 = z.getLastD 0 := by
  induction z with
  | nil => simp
  | cons a z ih =>
    cases z with
    | nil =>
      simp [ghashListPoly_cons]
    | cons b z =>
      have hne : (1 : ℕ) ≠ (b :: z).length + 1 := by simp
      rw [ghashListPoly_cons, coeff_add, coeff_C_mul_X_pow]
      simp only [hne, ↓reduceIte, zero_add]
      exact ih

/-- The univariate `GHASH` polynomial over `F` for associated data `A` and ciphertext `C`. -/
noncomputable def ghashPoly {F : Type*} [Field F] (e : F ≃+ BitString 128)
    (A ct : List Bool) : F[X] :=
  ghashListPoly ((gcmHashInput A ct).map e.symm)

/-- Evaluating `ghashPoly e A C` at `h` recovers `e.symm (gcmGhash e (e h) A C)`. -/
theorem eval_ghashPoly {F : Type*} [Field F] (e : F ≃+ BitString 128) (h : F)
    (A ct : List Bool) :
    (ghashPoly e A ct).eval h = e.symm (gcmGhash e (e h) A ct) := by
  rw [ghashPoly, eval_ghashListPoly, gcmGhash_eq_ghash, e.symm_apply_apply, e.symm_apply_apply]

/-- Evaluating `ghashPoly e A C` at `e.symm H` recovers `e.symm (gcmGhash e H A C)`. -/
theorem eval_ghashPoly_symm {F : Type*} [Field F] (e : F ≃+ BitString 128) (H : BitString 128)
    (A ct : List Bool) :
    (ghashPoly e A ct).eval (e.symm H) = e.symm (gcmGhash e H A ct) := by
  simpa only [e.apply_symm_apply] using eval_ghashPoly e (e.symm H) A ct

/-- The degree of `ghashPoly e A C` is at most `(gcmHashInput A C).length`. -/
theorem natDegree_ghashPoly_le {F : Type*} [Field F] (e : F ≃+ BitString 128)
    (A ct : List Bool) :
    (ghashPoly e A ct).natDegree ≤ (gcmHashInput A ct).length := by
  rw [ghashPoly]
  simpa only [List.length_map] using natDegree_ghashListPoly_le ((gcmHashInput A ct).map e.symm)

/-- `ghashPoly e A C` has constant term `0`. -/
@[simp]
theorem coeff_zero_ghashPoly {F : Type*} [Field F] (e : F ≃+ BitString 128)
    (A ct : List Bool) :
    (ghashPoly e A ct).coeff 0 = 0 :=
  coeff_zero_ghashListPoly _

/-- The linear coefficient of `ghashPoly e A C` is the encoded length block
`e.symm (gcmLengthBlock A.length C.length)`. -/
theorem coeff_one_ghashPoly {F : Type*} [Field F] (e : F ≃+ BitString 128)
    (A ct : List Bool) :
    (ghashPoly e A ct).coeff 1 = e.symm (gcmLengthBlock A.length ct.length) := by
  rw [ghashPoly, coeff_one_ghashListPoly, gcmHashInput, List.map_append, List.map_singleton,
    List.getLastD_concat]

/-- Coefficient `(gcmHashInput A C).length - i` of `ghashPoly e A C` is the `i`-th input block. -/
theorem coeff_ghashPoly {F : Type*} [Field F] (e : F ≃+ BitString 128) (A ct : List Bool)
    (i : Fin (gcmHashInput A ct).length) :
    (ghashPoly e A ct).coeff ((gcmHashInput A ct).length - (i : ℕ)) =
      e.symm (gcmHashInput A ct)[i.val] := by
  have h : (ghashListPoly ((gcmHashInput A ct).map e.symm)).coeff
      (((gcmHashInput A ct).map e.symm).length - i.val) =
      ((gcmHashInput A ct).map e.symm)[i.val]'(by rw [List.length_map]; exact i.isLt) :=
    coeff_ghashListPoly ((gcmHashInput A ct).map e.symm)
      ⟨i.val, by rw [List.length_map]; exact i.isLt⟩
  rw [List.getElem_map] at h
  simpa only [ghashPoly, List.length_map] using h

/-- `ghashPoly e [] [] = 0`. -/
@[simp]
theorem ghashPoly_nil_nil {F : Type*} [Field F] (e : F ≃+ BitString 128) :
    ghashPoly e [] [] = 0 := by
  have hblocks : gcmBlocks [] = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_gcmBlocks]
    rfl
  rw [ghashPoly, gcmHashInput, hblocks, List.append_nil, List.nil_append, List.length_nil,
    gcmLengthBlock_zero_zero, List.map_singleton, map_zero, ghashListPoly_cons,
    ghashListPoly_nil, map_zero, zero_mul, add_zero]

/-- Explicit cubic form of `ghashPoly e A C` for one-block `A` and `C` (`main.tex:1274–1276`). -/
theorem ghashPoly_one_block {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {A ct : List Bool} (hA : A.length = 128) (hC : ct.length = 128) :
    ghashPoly e A ct =
      Polynomial.C (e.symm (fun j : Fin 128 => A[j.val]'(hA.symm ▸ j.isLt))) * X ^ 3 +
      Polynomial.C (e.symm (fun j : Fin 128 => ct[j.val]'(hC.symm ▸ j.isLt))) * X ^ 2 +
      Polynomial.C (e.symm (gcmLengthBlock 128 128)) * X := by
  have hlen : gcmLengthBlock A.length ct.length = gcmLengthBlock 128 128 := by rw [hA, hC]
  rw [ghashPoly, gcmHashInput, gcmBlocks_of_length_128 hA, gcmBlocks_of_length_128 hC, hlen]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    ghashListPoly_cons, ghashListPoly_nil, List.length_cons, List.length_nil, add_zero]
  ring

/-! ### GCM authenticated encryption, decryption, and GMAC (`main.tex:1171–1217`) -/

/-- The GCM hash subkey `H = E_K(0^128)` (`main.tex:1179, 1202`). -/
def gcmHashKey {K : Type*} (E : K → BitString 128 → BitString 128) (key : K) : BitString 128 :=
  E key 0

/-- The hash subkey equals the block-cipher encryption of the all-zero block `0^128`. -/
theorem gcmHashKey_eq {K : Type*} (E : K → BitString 128 → BitString 128) (key : K) :
    gcmHashKey E key = E key 0 := by
  rfl

/-- Initial counter block `Y_0` of GCM (`main.tex:1180, 1203`): `N ‖ 0^31 ‖ 1` when `|N| = 96`,
and `GHASH(H, {}, N)` otherwise. -/
def gcmJ0 {F : Type*} [Field F] (e : F ≃+ BitString 128) (H : BitString 128)
    (nonce : List Bool) : BitString 128 :=
  if hN : nonce.length = 96 then
    Fin.append (fun i : Fin 96 => nonce[i.val]'(hN.symm ▸ i.isLt)) (intToStr 32 1)
  else
    gcmGhash e H [] nonce

/-- For a 96-bit nonce, `gcmJ0 e H N = N ‖ 0^31 ‖ 1`. -/
theorem gcmJ0_of_length_eq_96 {F : Type*} [Field F] (e : F ≃+ BitString 128)
    (H : BitString 128) {nonce : List Bool} (hN : nonce.length = 96) :
    gcmJ0 e H nonce =
      Fin.append (fun i : Fin 96 => nonce[i.val]'(hN.symm ▸ i.isLt)) (intToStr 32 1) := by
  simp [gcmJ0, hN]

/-- For a nonce whose length is not 96, `gcmJ0 e H N = GHASH(H, {}, N)`. -/
theorem gcmJ0_of_length_ne_96 {F : Type*} [Field F] (e : F ≃+ BitString 128)
    (H : BitString 128) {nonce : List Bool} (hN : nonce.length ≠ 96) :
    gcmJ0 e H nonce = gcmGhash e H [] nonce := by
  simp [gcmJ0, hN]

/-- Counter-mode stream encryption/decryption `GCTR` of GCM (`main.tex:1181–1188, 1206–1213`):
block `i` (1-indexed, `i = t / 128 + 1`) XORs the corresponding message bits with
`f (inc^[i] y0)`, truncating the final block to its leftmost `|M_m^*|` bits. -/
def gcmCtrCrypt (f : BitString 128 → BitString 128) (y0 : BitString 128)
    (msg : List Bool) : List Bool :=
  List.ofFn fun t : Fin msg.length =>
    Bool.xor msg[t.val] (f (gcmInc32^[t.val / 128 + 1] y0) ⟨t.val % 128, Nat.mod_lt _ (by decide)⟩)

/-- `gcmCtrCrypt` preserves message length. -/
@[simp]
theorem length_gcmCtrCrypt (f : BitString 128 → BitString 128) (y0 : BitString 128)
    (msg : List Bool) : (gcmCtrCrypt f y0 msg).length = msg.length := by
  simp [gcmCtrCrypt]

/-- `gcmCtrCrypt` maps the empty string to the empty string. -/
@[simp]
theorem gcmCtrCrypt_nil (f : BitString 128 → BitString 128) (y0 : BitString 128) :
    gcmCtrCrypt f y0 [] = [] := by
  simp [gcmCtrCrypt]

/-- Bit `t` of `gcmCtrCrypt f y0 msg` is
`Bool.xor msg[t] (f (gcmInc32^[t / 128 + 1] y0) (t % 128))`. -/
theorem gcmCtrCrypt_getElem (f : BitString 128 → BitString 128) (y0 : BitString 128)
    (msg : List Bool) (t : ℕ) (ht : t < msg.length) :
    (gcmCtrCrypt f y0 msg)[t]'(by simpa using ht) =
      Bool.xor msg[t] (f (gcmInc32^[t / 128 + 1] y0) ⟨t % 128, Nat.mod_lt _ (by decide)⟩) := by
  simp only [gcmCtrCrypt, List.getElem_ofFn]

/-- `gcmCtrCrypt f y0` is an involution. -/
@[simp]
theorem gcmCtrCrypt_involutive (f : BitString 128 → BitString 128) (y0 : BitString 128)
    (msg : List Bool) :
    gcmCtrCrypt f y0 (gcmCtrCrypt f y0 msg) = msg := by
  refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
  rw [gcmCtrCrypt_getElem _ _ _ t (by simpa using ht2), gcmCtrCrypt_getElem _ _ _ t ht2,
    Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- For every full 128-bit block `i` (`(i + 1) * 128 ≤ msg.length`), block `i` of
`gcmCtrCrypt f y0 msg` is the XOR of block `i` of `msg` with `f (gcmInc32^[i + 1] y0)`. -/
theorem gcmBlocks_gcmCtrCrypt_getElem (f : BitString 128 → BitString 128) (y0 : BitString 128)
    (msg : List Bool) (i : ℕ) (hi : (i + 1) * 128 ≤ msg.length) :
    (gcmBlocks (gcmCtrCrypt f y0 msg))[i]'(by rw [length_gcmBlocks, length_gcmCtrCrypt]; omega) =
      (gcmBlocks msg)[i]'(by rw [length_gcmBlocks]; omega) + f (gcmInc32^[i + 1] y0) := by
  funext j
  have hlt : i * 128 + (j : ℕ) < msg.length := by omega
  have hdiv : (i * 128 + (j : ℕ)) / 128 = i := by omega
  have hmod : (i * 128 + (j : ℕ)) % 128 = (j : ℕ) := by omega
  have hi1 : i < (((gcmCtrCrypt f y0 msg).length + 127) / 128 * 128) / 128 := by
    rw [length_gcmCtrCrypt]; omega
  have hi2 : i < ((msg.length + 127) / 128 * 128) / 128 := by omega
  have hget1 := BitString.padBlocks_getElem_apply 128
    (((gcmCtrCrypt f y0 msg).length + 127) / 128 * 128) (gcmCtrCrypt f y0 msg) i hi1 j
  have hget2 := BitString.padBlocks_getElem_apply 128
    ((msg.length + 127) / 128 * 128) msg i hi2 j
  have hlhs : ((gcmBlocks (gcmCtrCrypt f y0 msg))[i]'(by
      rw [length_gcmBlocks, length_gcmCtrCrypt]; omega)) j =
      (gcmCtrCrypt f y0 msg).getD (i * 128 + (j : ℕ)) false := hget1
  have hrhs : ((gcmBlocks msg)[i]'(by rw [length_gcmBlocks]; omega)) j =
      msg.getD (i * 128 + (j : ℕ)) false := hget2
  change ((gcmBlocks (gcmCtrCrypt f y0 msg))[i]'(by
      rw [length_gcmBlocks, length_gcmCtrCrypt]; omega)) j =
    Bool.xor (((gcmBlocks msg)[i]'(by rw [length_gcmBlocks]; omega)) j) (f (gcmInc32^[i + 1] y0) j)
  rw [hlhs, hrhs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_gcmCtrCrypt]; exact hlt),
    List.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some,
    gcmCtrCrypt_getElem _ _ _ _ hlt, hdiv]
  congr 2
  ext
  exact hmod

/-- The GCM authentication tag `GHASH(H, A, C) ⊕ E_K(Y_0)` (`main.tex:1189, 1204`). -/
def gcmTag {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad ciphertext : List Bool) : BitString 128 :=
  let H := gcmHashKey E key
  let y0 := gcmJ0 e H nonce
  gcmGhash e H aad ciphertext + E key y0

/-- Explicit formula for `gcmTag` as `GHASH(H, A, C) ⊕ E_K(Y_0)`. -/
theorem gcmTag_eq {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad ciphertext : List Bool) :
    gcmTag E e key nonce aad ciphertext =
      gcmGhash e (gcmHashKey E key) aad ciphertext +
        E key (gcmJ0 e (gcmHashKey E key) nonce) := by
  rfl

/-- GCM authenticated encryption (`main.tex:1178–1190`): returns `(C, T)`. -/
def gcmEncrypt {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad plaintext : List Bool) :
    List Bool × BitString 128 :=
  let H := gcmHashKey E key
  let y0 := gcmJ0 e H nonce
  let ciphertext := gcmCtrCrypt (E key) y0 plaintext
  (ciphertext, gcmGhash e H aad ciphertext + E key y0)

/-- The ciphertext output of `gcmEncrypt` is `gcmCtrCrypt (E key) (gcmJ0 e H nonce) plaintext`. -/
theorem gcmEncrypt_fst {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad plaintext : List Bool) :
    (gcmEncrypt E e key nonce aad plaintext).1 =
      gcmCtrCrypt (E key) (gcmJ0 e (gcmHashKey E key) nonce) plaintext := by
  rfl

/-- The tag output of `gcmEncrypt` is `gcmTag E e key nonce aad C`. -/
theorem gcmEncrypt_snd {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad plaintext : List Bool) :
    (gcmEncrypt E e key nonce aad plaintext).2 =
      gcmTag E e key nonce aad (gcmEncrypt E e key nonce aad plaintext).1 := by
  rfl

/-- GCM ciphertext has the same bit length as the plaintext. -/
@[simp]
theorem length_gcmEncrypt_fst {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad plaintext : List Bool) :
    (gcmEncrypt E e key nonce aad plaintext).1.length = plaintext.length :=
  length_gcmCtrCrypt _ _ _

/-- GCM authenticated decryption (`main.tex:1201–1214`): returns `some M` if `T' = T`, and
`none` (`\abort`) otherwise. -/
def gcmDecrypt {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad ciphertext : List Bool)
    (tag : BitString 128) : Option (List Bool) :=
  let H := gcmHashKey E key
  let y0 := gcmJ0 e H nonce
  if gcmGhash e H aad ciphertext + E key y0 = tag then
    some (gcmCtrCrypt (E key) y0 ciphertext)
  else
    none

/-- When `tag` matches `gcmTag`, `gcmDecrypt` returns `some (gcmCtrCrypt (E key) y0 ciphertext)`. -/
theorem gcmDecrypt_of_tag_eq {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad ciphertext : List Bool)
    {tag : BitString 128} (htag : gcmTag E e key nonce aad ciphertext = tag) :
    gcmDecrypt E e key nonce aad ciphertext tag =
      some (gcmCtrCrypt (E key) (gcmJ0 e (gcmHashKey E key) nonce) ciphertext) := by
  simp only [gcmDecrypt, gcmTag] at htag ⊢
  simp only [htag, ↓reduceIte]

/-- When `tag` differs from `gcmTag`, `gcmDecrypt` rejects (`none`). -/
theorem gcmDecrypt_of_tag_ne {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad ciphertext : List Bool)
    {tag : BitString 128} (htag : gcmTag E e key nonce aad ciphertext ≠ tag) :
    gcmDecrypt E e key nonce aad ciphertext tag = none := by
  simp only [gcmDecrypt, gcmTag] at htag ⊢
  simp only [htag, ↓reduceIte]

/-- `gcmDecrypt` accepts a tuple `(nonce, aad, ciphertext, tag)` if and only if
`gcmTag E e key nonce aad ciphertext = tag`. -/
theorem gcmDecrypt_ne_none_iff {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad ciphertext : List Bool)
    (tag : BitString 128) :
    gcmDecrypt E e key nonce aad ciphertext tag ≠ none ↔
      gcmTag E e key nonce aad ciphertext = tag := by
  by_cases h : gcmTag E e key nonce aad ciphertext = tag
  · simp [gcmDecrypt_of_tag_eq E e key nonce aad ciphertext h, h]
  · simp [gcmDecrypt_of_tag_ne E e key nonce aad ciphertext h, h]

/-- Decryption correctness of GCM: decrypting `(C, T) = gcmEncrypt E e key nonce aad M`
recovers `some M`. -/
theorem gcmDecrypt_gcmEncrypt {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad plaintext : List Bool) :
    let ct := gcmEncrypt E e key nonce aad plaintext
    gcmDecrypt E e key nonce aad ct.1 ct.2 = some plaintext := by
  dsimp only
  rw [gcmDecrypt_of_tag_eq E e key nonce aad _ (gcmEncrypt_snd E e key nonce aad plaintext).symm,
    gcmEncrypt_fst, gcmCtrCrypt_involutive]

/-- Packaging GCM as a `Cslib.Crypto.NonceCipher` with associated data (`main.tex:1171–1214`). -/
def gcmNonceCipher {K : Type} {F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) :
    NonceCipher K (List Bool) (List Bool) (List Bool × BitString 128) (List Bool) where
  encrypt key plaintext aad nonce := gcmEncrypt E e key nonce aad plaintext
  decrypt key ct aad nonce := gcmDecrypt E e key nonce aad ct.1 ct.2

/-- GCM satisfies `Cslib.Crypto.NonceCipher.Correct`. -/
theorem gcmNonceCipher_correct {K : Type} {F : Type*} [Field F]
    (E : K → BitString 128 → BitString 128) (e : F ≃+ BitString 128) :
    (gcmNonceCipher E e).Correct := fun key plaintext aad nonce =>
  gcmDecrypt_gcmEncrypt E e key nonce aad plaintext

/-- GMAC tag generation (`main.tex:1130–1134, 1216–1217`): GCM encryption with empty plaintext. -/
def gmacTag {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad : List Bool) : BitString 128 :=
  (gcmEncrypt E e key nonce aad []).2

/-- GMAC verification (`main.tex:1216–1217`): GCM decryption with empty ciphertext succeeds. -/
def gmacVerify {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad : List Bool) (tag : BitString 128) : Bool :=
  (gcmDecrypt E e key nonce aad [] tag).isSome

/-- `gmacTag` equals `gcmGhash e H aad [] + E key (gcmJ0 e H nonce)`. -/
theorem gmacTag_eq {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad : List Bool) :
    gmacTag E e key nonce aad =
      gcmGhash e (gcmHashKey E key) aad [] + E key (gcmJ0 e (gcmHashKey E key) nonce) := by
  simp [gmacTag, gcmEncrypt]

/-- `gmacVerify` returns `true` if and only if `tag = gmacTag E e key nonce aad`. -/
theorem gmacVerify_eq_true_iff {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad : List Bool) (tag : BitString 128) :
    gmacVerify E e key nonce aad tag = true ↔ gmacTag E e key nonce aad = tag := by
  rw [gmacVerify, Option.isSome_iff_ne_none, gcmDecrypt_ne_none_iff, gcmTag, gmacTag_eq]

/-- Correctness of GMAC verification: any tag produced by `gmacTag` verifies. -/
theorem gmacVerify_gmacTag {K F : Type*} [Field F] (E : K → BitString 128 → BitString 128)
    (e : F ≃+ BitString 128) (key : K) (nonce aad : List Bool) :
    gmacVerify E e key nonce aad (gmacTag E e key nonce aad) = true :=
  (gmacVerify_eq_true_iff E e key nonce aad _).mpr rfl

end Papers.arxiv_2608_06061
