module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "Symfrog-512:
   High-Capacity Sponge-Based AEAD Cipher (1024-bit State)", arXiv:2602.17900,
   https://arxiv.org/abs/2602.17900, DOI: https://doi.org/10.5281/zenodo.18705686. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
public import Papers.arxiv_2602_17900.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# SymFrog-512 AEAD Mode, Header Tag, FrogHash-512, and Transcript Structure

This module formalizes the SymFrog-512 duplex sponge AEAD mode, encrypted file format overhead,
keyed header authentication tag, FrogHash-512 utility mode, and structural transcript properties
from Victor Duarte Melo, *Symfrog-512: High-Capacity Sponge-Based AEAD Cipher (1024-bit State)*
(`arXiv:2602.17900`, Sections 5, 6, 8.4, 8.5, 9.3, and Appendices A.2, B, E).

## Main definitions

* `Papers.arxiv_2602_17900.dsAD`, `dsCT`, `dsTAG`, `dsHDR`, `dsHDRTAG`: domain separation
  bytes (Section 5.1).
* `Papers.arxiv_2602_17900.initInput`, `initState`, `absorbStep`, `absorbBytes`,
  `encryptStream`, `decryptStream`, `finalizeState`, `finalizeTag`: duplex sponge phases
  (Sections 5.2–5.6).
* `Papers.arxiv_2602_17900.symfrogEncrypt`, `symfrogTag`, `symfrogDecrypt`,
  `symfrogNonceCipher`: SymFrog-512 AEAD instantiated as a `Cslib.Crypto.NonceCipher`.
* `Papers.arxiv_2602_17900.headerTag`, `frogHash512`: header authentication tag (Section 6.3)
  and FrogHash-512 mode (Appendix E).
* `Papers.arxiv_2602_17900.aeadTranscript`, `headerTranscript`, `symfrogPermCalls`: block-domain
  transcript encoding and exact permutation-call count.

## Main results

* `Papers.arxiv_2602_17900.symfrogNonceCipher_correct`: exact decryption round-trip for every
  underlying state map `P`, IV, key, nonce, associated data, and plaintext.
* `Papers.arxiv_2602_17900.length_symfrogEncrypt_ct`, `encryptedFileSize_eq`: ciphertext length
  preservation and constant 184-byte file-format overhead (Sections 6.1, 9.3).
* `Papers.arxiv_2602_17900.aeadTranscript_injective`, `aeadTranscript_not_prefix`,
  `aeadTranscript_exists_diff`, `aeadTranscript_ne_headerTranscript`: injectivity,
  prefix-freeness, first-divergence characterization, and AEAD/header domain separation.
* `Papers.arxiv_2602_17900.nonceReuse_first_block_xor`: nonce reuse leaks plaintext XOR on the
  first block (Section 8.5).
* `Papers.arxiv_2602_17900.cycle_forgery_tag_eq`: if forgery verification calls were not bounded
  by the query budget `q`, appending `(2^1024)!` zero ciphertext blocks produces a distinct valid
  ciphertext with the exact same tag for every permutation `π : Equiv.Perm State`.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib.Crypto

/-! ### Domain separation constants (Section 5.1) -/

/-- Domain separation byte for associated-data absorption (`0xA0`). -/
@[expose] def dsAD : Byte := ⟨0xA0, by decide⟩

/-- Domain separation byte for ciphertext absorption (`0xC0`). -/
@[expose] def dsCT : Byte := ⟨0xC0, by decide⟩

/-- Domain separation byte for AEAD final tag generation (`0xF0`). -/
@[expose] def dsTAG : Byte := ⟨0xF0, by decide⟩

/-- Domain separation byte for header-tag absorption (`0xB0`). -/
@[expose] def dsHDR : Byte := ⟨0xB0, by decide⟩

/-- Domain separation byte for header-tag finalization (`0xB1`). -/
@[expose] def dsHDRTAG : Byte := ⟨0xB1, by decide⟩

/-- XOR a one-byte domain separator into the least significant byte of `S[15]` (byte index `56`
of the little-endian 64-byte capacity `S[8..15]`, Section 5.1, main.tex:149). -/
def applyDS (ds : Byte) (cap : Capacity) : Capacity :=
  fun i ↦ if i = ⟨56, by decide⟩ then byteXor (cap i) ds else cap i

/-- Applying the same domain separator twice cancels out. -/
@[simp] theorem applyDS_involutive (ds : Byte) (cap : Capacity) :
    applyDS ds (applyDS ds cap) = cap := by
  funext i
  simp only [applyDS]
  split_ifs with h
  · exact byteXor_cancel_right (cap i) ds
  · rfl

/-- Distinct domain separators produce distinct capacities from any base capacity. -/
theorem applyDS_injective_ds (cap : Capacity) {ds₁ ds₂ : Byte}
    (h : applyDS ds₁ cap = applyDS ds₂ cap) : ds₁ = ds₂ := by
  have h56 := congrFun h ⟨56, by decide⟩
  simp only [applyDS, ↓reduceIte] at h56
  have hcancel := congrArg (byteXor (cap ⟨56, by decide⟩)) h56
  simpa only [byteXor_cancel_left] using hcancel

/-- `applyDS ds` is an equivalence on `Capacity`. -/
def applyDSEquiv (ds : Byte) : Capacity ≃ Capacity where
  toFun := applyDS ds
  invFun := applyDS ds
  left_inv := applyDS_involutive ds
  right_inv := applyDS_involutive ds

/-- Evaluation of `applyDSEquiv`. -/
@[simp] theorem applyDSEquiv_apply (ds : Byte) (cap : Capacity) :
    applyDSEquiv ds cap = applyDS ds cap := by
  simp only [applyDSEquiv, Equiv.coe_fn_mk]

/-! ### Initialization (Section 5.2) -/

/-- Pack the 32-byte IV (`S[8..11]`, bytes `0..31`) and 32-byte nonce (`S[12..15]`, bytes `32..63`)
into a 64-byte capacity mask. -/
def ivNonceCap (iv : IV) (n : Nonce) : Capacity :=
  fun i ↦ if h : i.val < 32 then iv ⟨i.val, h⟩ else n ⟨i.val - 32, by omega⟩

/-- Pre-permutation initialization state `InitInput(K, N)` (Section 5.2, steps 1–3). -/
def initInput (iv : IV) (k : Key) (n : Nonce) : State :=
  (k.1, fixedBytesXor k.2 (ivNonceCap iv n))

/-- `initInput iv k n` equals `stateXor k (zeroBytes 64, ivNonceCap iv n)`. -/
theorem initInput_eq_stateXor (iv : IV) (k : Key) (n : Nonce) :
    initInput iv k n = stateXor k (zeroBytes 64, ivNonceCap iv n) :=
  Prod.ext (fixedBytesXor_zero k.1).symm rfl

/-- Distinct nonces yield distinct initialization capacities (and hence distinct inputs). -/
theorem initInput_snd_injective_nonce (iv : IV) (k : Key) {n₁ n₂ : Nonce}
    (h : (initInput iv k n₁).2 = (initInput iv k n₂).2) : n₁ = n₂ := by
  funext j
  have h32 := congrFun h ⟨j.val + 32, by omega⟩
  simp only [initInput, fixedBytesXor_apply, ivNonceCap] at h32
  have hge : ¬ (j.val + 32 < 32) := by omega
  simp only [hge, dite_false] at h32
  have hcancel := congrArg (byteXor (k.2 ⟨j.val + 32, by omega⟩)) h32
  simp only [byteXor_cancel_left] at hcancel
  have hidx : (⟨j.val + 32 - 32, by omega⟩ : Fin 32) = j := by
    apply Fin.ext
    dsimp
    omega
  simpa only [hidx] using hcancel

/-- Distinct nonces yield distinct initialization inputs. -/
theorem initInput_injective_nonce (iv : IV) (k : Key) :
    Function.Injective (initInput iv k) := fun _ _ h ↦
  initInput_snd_injective_nonce iv k (congrArg Prod.snd h)

/-- For fixed `iv` and `n`, `k ↦ initInput iv k n` is a bijection on `State`. -/
theorem initInput_bijective_key (iv : IV) (n : Nonce) :
    Function.Bijective (fun k : Key ↦ initInput iv k n) := by
  have heq : (fun k : Key ↦ initInput iv k n) = stateXorEquiv (zeroBytes 64, ivNonceCap iv n) := by
    funext k
    rw [stateXorEquiv_apply]
    exact initInput_eq_stateXor iv k n
  rw [heq]
  exact (stateXorEquiv _).bijective

/-- Initialization `Init(K, N) = P(InitInput(K, N))` (Section 5.2, step 4). -/
def initState (P : State → State) (iv : IV) (k : Key) (n : Nonce) : State :=
  P (initInput iv k n)

/-- Evaluation of `initState`. -/
theorem initState_eq (P : State → State) (iv : IV) (k : Key) (n : Nonce) :
    initState P iv k n = P (initInput iv k n) := by rfl

/-! ### Sponge absorption, duplex encryption/decryption, and finalization (Sections 5.3–5.6) -/

/-- One domain-separated absorption step: XOR `blk` into rate, XOR `ds` into `S[15]`, apply `P`. -/
def absorbStep (P : State → State) (ds : Byte) (s : State) (blk : Rate) : State :=
  P (fixedBytesXor s.1 blk, applyDS ds s.2)

/-- Evaluation of `absorbStep`. -/
theorem absorbStep_eq (P : State → State) (ds : Byte) (s : State) (blk : Rate) :
    absorbStep P ds s blk = P (fixedBytesXor s.1 blk, applyDS ds s.2) := by rfl

/-- Absorb a list of 64-byte rate blocks with domain separator `ds`. -/
def absorbBlocks (P : State → State) (ds : Byte) (s : State) (blks : List Rate) : State :=
  blks.foldl (absorbStep P ds) s

/-- Absorbing zero blocks leaves the state unchanged. -/
@[simp] theorem absorbBlocks_nil (P : State → State) (ds : Byte) (s : State) :
    absorbBlocks P ds s [] = s := by rfl

/-- Absorbing a cons list of blocks steps once then absorbs the tail. -/
@[simp] theorem absorbBlocks_cons (P : State → State) (ds : Byte) (s : State)
    (b : Rate) (bs : List Rate) :
    absorbBlocks P ds s (b :: bs) = absorbBlocks P ds (absorbStep P ds s b) bs := by rfl

/-- Absorb an arbitrary byte string using `10*1` padding and domain separator `ds` (Section 5.3). -/
def absorbBytes (P : State → State) (ds : Byte) (s : State) (X : List Byte) : State :=
  absorbBlocks P ds s (splitPadBlocks X)

/-- Evaluation of `absorbBytes` in terms of `absorbBlocks` and `splitPadBlocks`. -/
theorem absorbBytes_eq (P : State → State) (ds : Byte) (s : State) (X : List Byte) :
    absorbBytes P ds s X = absorbBlocks P ds s (splitPadBlocks X) := by rfl

/-- Duplex encryption stream processing full 64-byte blocks and one final partial block
(Section 5.5, main.tex:204–211). -/
def encryptStream (P : State → State) (s : State) (pt : List Byte) : List Byte × State :=
  let ks := outputTransform s
  if h : pt.length < 64 then
    let ctTail : List Byte :=
      List.ofFn fun i : Fin pt.length ↦ byteXor pt[i.val] (ks ⟨i.val, by omega⟩)
    (ctTail, absorbStep P dsCT s (padRateBlock ctTail))
  else
    let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (ks i)
    let s' := absorbStep P dsCT s ctBlk
    let (rest, sFin) := encryptStream P s' (pt.drop 64)
    (ctBlk.toList ++ rest, sFin)
termination_by pt.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Unfolding equation for `encryptStream` on short plaintexts (`pt.length < 64`). -/
theorem encryptStream_of_lt (P : State → State) (s : State) {pt : List Byte} (h : pt.length < 64) :
    encryptStream P s pt =
      let ctTail : List Byte :=
        List.ofFn fun i : Fin pt.length ↦
          byteXor pt[i.val] (outputTransform s ⟨i.val, by omega⟩)
      (ctTail, absorbStep P dsCT s (padRateBlock ctTail)) := by
  unfold encryptStream
  simp only [h, ↓reduceDIte]

/-- Unfolding equation for `encryptStream` on plaintexts of length `≥ 64`. -/
theorem encryptStream_of_not_lt (P : State → State) (s : State) {pt : List Byte}
    (h : ¬ pt.length < 64) :
    encryptStream P s pt =
      let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (outputTransform s i)
      let s' := absorbStep P dsCT s ctBlk
      let res := encryptStream P s' (pt.drop 64)
      (ctBlk.toList ++ res.1, res.2) := by
  conv_lhs => unfold encryptStream
  simp only [h, ↓reduceDIte]

/-- Duplex decryption stream recovering plaintext bytes while always absorbing ciphertext bytes
into the sponge state (Section 5.5, main.tex:213). -/
def decryptStream (P : State → State) (s : State) (ct : List Byte) : List Byte × State :=
  let ks := outputTransform s
  if h : ct.length < 64 then
    let ptTail : List Byte :=
      List.ofFn fun i : Fin ct.length ↦ byteXor ct[i.val] (ks ⟨i.val, by omega⟩)
    (ptTail, absorbStep P dsCT s (padRateBlock ct))
  else
    let ctBlk : Rate := fun i ↦ ct[i.val]'(by omega)
    let ptBlk : Rate := fun i ↦ byteXor (ctBlk i) (ks i)
    let s' := absorbStep P dsCT s ctBlk
    let (rest, sFin) := decryptStream P s' (ct.drop 64)
    (ptBlk.toList ++ rest, sFin)
termination_by ct.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- `encryptStream` preserves byte length. -/
theorem length_encryptStream_fst (P : State → State) (s : State) (pt : List Byte) :
    (encryptStream P s pt).1.length = pt.length := by
  induction hn : pt.length using Nat.strong_induction_on generalizing s pt with
  | ind n ih =>
    unfold encryptStream
    split_ifs with hlt
    · simp only [List.length_ofFn, hn]
    · dsimp only
      have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      rw [List.length_append, FixedBytes.length_toList, ih _ hdrop _ _ rfl, List.length_drop]
      omega

/-- `decryptStream` preserves byte length. -/
theorem length_decryptStream_fst (P : State → State) (s : State) (ct : List Byte) :
    (decryptStream P s ct).1.length = ct.length := by
  induction hn : ct.length using Nat.strong_induction_on generalizing s ct with
  | ind n ih =>
    unfold decryptStream
    split_ifs with hlt
    · simp only [List.length_ofFn, hn]
    · dsimp only
      have hdrop : (ct.drop 64).length < n := by
        rw [List.length_drop]
        omega
      rw [List.length_append, FixedBytes.length_toList, ih _ hdrop _ _ rfl, List.length_drop]
      omega

/-- Two `FixedBytes` values with the same underlying byte list coincide. -/
theorem ofListExact_eq_of_toList {n : ℕ} {l : List Byte} (hl : l.length = n)
    {b : FixedBytes n} (h : l = b.toList) : FixedBytes.ofListExact l hl = b := by
  have hlist : (FixedBytes.ofListExact l hl).toList = b.toList := by
    rw [FixedBytes.toList_ofListExact, h]
  funext i
  have hget := congrArg (fun xs : List Byte ↦ xs[i.val]?) hlist
  simp only [FixedBytes.toList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

private theorem fixedBytes_getElem_toList {n : ℕ} (b : FixedBytes n) (i : ℕ) (hi : i < n) :
    b.toList[i]'(by rw [FixedBytes.length_toList]; exact hi) = b ⟨i, hi⟩ := by
  simp [FixedBytes.toList]

/-- Indexing `FixedBytes.ofListExact l hl` at `i` returns `l[i.val]`. -/
@[simp] theorem ofListExact_apply {n : ℕ} (l : List Byte) (hl : l.length = n) (i : Fin n) :
    FixedBytes.ofListExact l hl i = l[i.val]'(by omega) := by
  have hget := congrArg (fun xs : List Byte ↦ xs[i.val]?) (FixedBytes.toList_ofListExact l hl)
  simp only [FixedBytes.toList, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    List.getElem?_eq_getElem (by omega : i.val < l.length), Option.some.injEq] at hget
  exact hget

/-- The final sponge state of `encryptStream` equals absorbing its produced ciphertext via
`absorbBytes P dsCT`. -/
theorem encryptStream_snd_eq_absorbBytes (P : State → State) (s : State) (pt : List Byte) :
    (encryptStream P s pt).2 = absorbBytes P dsCT s (encryptStream P s pt).1 := by
  induction hn : pt.length using Nat.strong_induction_on generalizing s pt with
  | ind n ih =>
    unfold encryptStream
    split_ifs with hlt
    · dsimp only
      set ctTail : List Byte :=
        List.ofFn fun i : Fin pt.length ↦
          byteXor pt[i.val] (outputTransform s ⟨i.val, by omega⟩)
      have hctlen : ctTail.length < 64 := by
        simp only [ctTail, List.length_ofFn]
        exact hlt
      simp only [absorbBytes, absorbBlocks, splitPadBlocks_of_lt hctlen, List.foldl_cons,
        List.foldl_nil]
    · dsimp only
      set ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (outputTransform s i)
      set s' := absorbStep P dsCT s ctBlk
      have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      have hih := ih _ hdrop s' (pt.drop 64) rfl
      have hnotlt : ¬ ((ctBlk.toList ++ (encryptStream P s' (pt.drop 64)).1).length < 64) := by
        rw [List.length_append, FixedBytes.length_toList]
        omega
      have htake : (ctBlk.toList ++ (encryptStream P s' (pt.drop 64)).1).take 64 =
          ctBlk.toList := by
        rw [List.take_append_of_le_length (by rw [FixedBytes.length_toList]),
          List.take_of_length_le (by rw [FixedBytes.length_toList])]
      have hdrop_eq : (ctBlk.toList ++ (encryptStream P s' (pt.drop 64)).1).drop 64 =
          (encryptStream P s' (pt.drop 64)).1 := by
        rw [List.drop_append_of_le_length (by rw [FixedBytes.length_toList]),
          List.drop_of_length_le (by rw [FixedBytes.length_toList]), List.nil_append]
      have hofList :
          FixedBytes.ofListExact
            ((ctBlk.toList ++ (encryptStream P s' (pt.drop 64)).1).take 64)
            (by rw [List.length_take]; omega) = ctBlk :=
        ofListExact_eq_of_toList _ htake
      rw [hih]
      simp only [absorbBytes, absorbBlocks, splitPadBlocks_of_not_lt hnotlt, hofList, hdrop_eq,
        List.foldl_cons]
      rfl

/-- The final sponge state of `decryptStream` equals absorbing its input ciphertext via
`absorbBytes P dsCT`. -/
theorem decryptStream_snd_eq_absorbBytes (P : State → State) (s : State) (ct : List Byte) :
    (decryptStream P s ct).2 = absorbBytes P dsCT s ct := by
  induction hn : ct.length using Nat.strong_induction_on generalizing s ct with
  | ind n ih =>
    unfold decryptStream
    split_ifs with hlt
    · simp only [absorbBytes, absorbBlocks, splitPadBlocks_of_lt hlt, List.foldl_cons,
        List.foldl_nil]
    · dsimp only
      set ctBlk : Rate := fun i ↦ ct[i.val]'(by omega)
      set s' := absorbStep P dsCT s ctBlk
      have hdrop : (ct.drop 64).length < n := by
        rw [List.length_drop]
        omega
      have hih := ih _ hdrop s' (ct.drop 64) rfl
      have htake_eq : ct.take 64 = ctBlk.toList := by
        apply List.ext_getElem
        · rw [List.length_take, FixedBytes.length_toList]
          omega
        · intro i hi₁ hi₂
          simp only [List.getElem_take, FixedBytes.toList, List.getElem_ofFn, ctBlk]
      have hofList :
          FixedBytes.ofListExact (ct.take 64) (by rw [List.length_take]; omega) = ctBlk :=
        ofListExact_eq_of_toList _ htake_eq
      rw [hih]
      simp only [absorbBytes, absorbBlocks, splitPadBlocks_of_not_lt hlt, hofList, List.foldl_cons]
      rfl

/-- `decryptStream` is an exact left inverse of `encryptStream`, recovering both plaintext and
final sponge state. -/
theorem decryptStream_encryptStream (P : State → State) (s : State) (pt : List Byte) :
    decryptStream P s (encryptStream P s pt).1 = (pt, (encryptStream P s pt).2) := by
  induction hn : pt.length using Nat.strong_induction_on generalizing s pt with
  | ind n ih =>
    unfold encryptStream
    split_ifs with hlt
    · dsimp only
      set ctTail : List Byte :=
        List.ofFn fun i : Fin pt.length ↦
          byteXor pt[i.val] (outputTransform s ⟨i.val, by omega⟩)
      have hctlen : ctTail.length < 64 := by
        simp only [ctTail, List.length_ofFn]
        exact hlt
      unfold decryptStream
      simp only [hctlen, ↓reduceDIte, Prod.mk.injEq, and_true]
      apply List.ext_getElem
      · simp only [ctTail, List.length_ofFn]
      · intro i hi₁ hi₂
        simp only [ctTail, List.getElem_ofFn, byteXor_cancel_right]
    · dsimp only
      set ks := outputTransform s
      set ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (ks i)
      set s' := absorbStep P dsCT s ctBlk
      have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      have hih := ih _ hdrop s' (pt.drop 64) rfl
      have hnotlt : ¬ ((ctBlk.toList ++ (encryptStream P s' (pt.drop 64)).1).length < 64) := by
        rw [List.length_append, FixedBytes.length_toList]
        omega
      have hdrop_eq : (ctBlk.toList ++ (encryptStream P s' (pt.drop 64)).1).drop 64 =
          (encryptStream P s' (pt.drop 64)).1 := by
        rw [List.drop_append_of_le_length (by rw [FixedBytes.length_toList]),
          List.drop_of_length_le (by rw [FixedBytes.length_toList]), List.nil_append]
      have hblk_eq :
          (fun i : Fin 64 ↦ (ctBlk.toList ++ (encryptStream P s' (pt.drop 64)).1)[i.val]'(by
            rw [List.length_append, FixedBytes.length_toList]; omega)) = ctBlk := by
        funext i
        have hi : i.val < ctBlk.toList.length := by
          rw [FixedBytes.length_toList]
          exact i.isLt
        rw [List.getElem_append_left hi]
        simp only [FixedBytes.toList, List.getElem_ofFn]
      unfold decryptStream
      simp only [hnotlt, ↓reduceDIte, hblk_eq, hdrop_eq]
      change ((FixedBytes.toList fun i ↦ byteXor (ctBlk i) (ks i)) ++
          (decryptStream P s' (encryptStream P s' (pt.drop 64)).1).1,
          (decryptStream P s' (encryptStream P s' (pt.drop 64)).1).2) =
        (pt, (encryptStream P s' (pt.drop 64)).2)
      rw [hih]
      refine Prod.ext ?_ rfl
      have hptBlk : (FixedBytes.toList fun i ↦ byteXor (ctBlk i) (ks i)) = pt.take 64 := by
        apply List.ext_getElem
        · rw [FixedBytes.length_toList, List.length_take]
          omega
        · intro i hi₁ hi₂
          simp only [FixedBytes.toList, List.getElem_ofFn, ctBlk, byteXor_cancel_right,
            List.getElem_take]
      rw [hptBlk, List.take_append_drop]

/-- Finalization state transition: XOR `ds` into `S[15]` and apply `P` (Section 5.6). -/
def finalizeState (P : State → State) (ds : Byte) (s : State) : State :=
  P (s.1, applyDS ds s.2)

/-- Evaluation of `finalizeState`. -/
theorem finalizeState_eq (P : State → State) (ds : Byte) (s : State) :
    finalizeState P ds s = P (s.1, applyDS ds s.2) := by rfl

/-- Extract the 32-byte tag from `finalizeState P ds s` (Section 5.6). -/
def finalizeTag (P : State → State) (ds : Byte) (s : State) : Tag :=
  tagFromRate (outputTransform (finalizeState P ds s))

/-- Evaluation of `finalizeTag`. -/
theorem finalizeTag_eq (P : State → State) (ds : Byte) (s : State) :
    finalizeTag P ds s = tagFromRate (outputTransform (finalizeState P ds s)) := by rfl

/-- SymFrog-512 AEAD encryption `(ct, tag)` parameterized by `P` and `iv` (Section 5). -/
def symfrogEncrypt (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) : List Byte × Tag :=
  let s1 := initState P iv k n
  let s2 := absorbBytes P dsAD s1 ad
  let (ct, s3) := encryptStream P s2 pt
  (ct, finalizeTag P dsTAG s3)

/-- Evaluation of `symfrogEncrypt`. -/
theorem symfrogEncrypt_eq (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) :
    symfrogEncrypt P iv k n ad pt =
      let s1 := initState P iv k n
      let s2 := absorbBytes P dsAD s1 ad
      let res := encryptStream P s2 pt
      (res.1, finalizeTag P dsTAG res.2) := by rfl

/-- SymFrog-512 tag computation directly from `(ad, ct)`. -/
def symfrogTag (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad ct : List Byte) : Tag :=
  let s1 := initState P iv k n
  let s2 := absorbBytes P dsAD s1 ad
  let s3 := absorbBytes P dsCT s2 ct
  finalizeTag P dsTAG s3

/-- SymFrog-512 AEAD decryption returning `some pt` on valid tag and `none` on reject
(Section 5). -/
def symfrogDecrypt (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad : List Byte) (ctTag : List Byte × Tag) : Option (List Byte) :=
  let s1 := initState P iv k n
  let s2 := absorbBytes P dsAD s1 ad
  let (pt, s3) := decryptStream P s2 ctTag.1
  if finalizeTag P dsTAG s3 = ctTag.2 then some pt else none

/-- The tag produced by `symfrogEncrypt` equals `symfrogTag` applied to the produced ciphertext. -/
theorem symfrogEncrypt_snd_eq_symfrogTag (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) :
    (symfrogEncrypt P iv k n ad pt).2 =
      symfrogTag P iv k n ad (symfrogEncrypt P iv k n ad pt).1 := by
  simp only [symfrogEncrypt, symfrogTag]
  rw [encryptStream_snd_eq_absorbBytes]

/-- `symfrogDecrypt` succeeds if and only if `symfrogTag` matches the candidate tag. -/
theorem symfrogDecrypt_isSome_iff (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad ct : List Byte) (t : Tag) :
    (symfrogDecrypt P iv k n ad (ct, t)).isSome ↔ symfrogTag P iv k n ad ct = t := by
  simp only [symfrogDecrypt, symfrogTag, decryptStream_snd_eq_absorbBytes]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- SymFrog-512 encryption preserves message length. -/
theorem length_symfrogEncrypt_ct (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad pt : List Byte) : (symfrogEncrypt P iv k n ad pt).1.length = pt.length :=
  length_encryptStream_fst P _ pt

/-- SymFrog-512 instantiated as a `Cslib.Crypto.NonceCipher` with associated data. -/
def symfrogNonceCipher (P : State → State) (iv : IV) :
    NonceCipher Key (List Byte) (List Byte) (List Byte × Tag) Nonce where
  encrypt k m ad n := symfrogEncrypt P iv k n ad m
  decrypt k ctTag ad n := symfrogDecrypt P iv k n ad ctTag

/-- Exact decryption correctness of SymFrog-512 (`Cslib.Crypto.NonceCipher.Correct`), holding for
every underlying map `P`, IV, key, nonce, associated data, and plaintext (Sections 5.5, 9.3). -/
theorem symfrogNonceCipher_correct (P : State → State) (iv : IV) :
    (symfrogNonceCipher P iv).Correct := by
  intro k m ad n
  simp only [symfrogNonceCipher, symfrogDecrypt, symfrogEncrypt, decryptStream_encryptStream,
    ↓reduceIte]

/-! ### Encrypted file format, header tag, and FrogHash-512 (Section 6 & Appendix E) -/

/-- Encrypted file header size in bytes (`152 = 8 + 4 + 4 + 32 + 32 + 8 + 32 + 32`, Section 6.1). -/
@[expose] def headerBytes : ℕ := 152

/-- Total encrypted file size for plaintext `pt` (Section 6.1, main.tex:227). -/
@[expose] def encryptedFileSize (pt : List Byte) : ℕ :=
  headerBytes + pt.length + tagBytes

/-- Constant 184-byte encrypted file size overhead (Sections 6.1 and 9.3, Table 1). -/
theorem encryptedFileSize_eq (pt : List Byte) : encryptedFileSize pt = pt.length + 184 := by
  simp only [encryptedFileSize, headerBytes, tagBytes_eq]
  omega

/-- ASCII bytes of `"SYMFROG-HDRTAG-v1"` (Section 6.3, Appendix B). -/
def hdrDomainBytes : List Byte :=
  [⟨0x53, by decide⟩, ⟨0x59, by decide⟩, ⟨0x4D, by decide⟩, ⟨0x46, by decide⟩,
   ⟨0x52, by decide⟩, ⟨0x4F, by decide⟩, ⟨0x47, by decide⟩, ⟨0x2D, by decide⟩,
   ⟨0x48, by decide⟩, ⟨0x44, by decide⟩, ⟨0x52, by decide⟩, ⟨0x54, by decide⟩,
   ⟨0x41, by decide⟩, ⟨0x47, by decide⟩, ⟨0x2D, by decide⟩, ⟨0x76, by decide⟩,
   ⟨0x31, by decide⟩]

/-- Byte length of `hdrDomainBytes` (`17` ASCII bytes). -/
@[simp] theorem length_hdrDomainBytes : hdrDomainBytes.length = 17 := by decide

/-- Keyed header authentication tag (Section 6.3, main.tex:257; Appendix B, main.tex:548–553). -/
def headerTag (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (h0 ad : List Byte) : Tag :=
  let s1 := initState P iv k n
  let s2 := absorbBytes P dsHDR s1 (hdrDomainBytes ++ h0 ++ ad)
  finalizeTag P dsHDRTAG s2

/-- FrogHash-512 utility mode squeezing a 64-byte digest (Appendix E, main.tex:594–605). -/
def frogHash512 (P : State → State) (domainCap : Capacity) (msg : List Byte) : Rate :=
  let s0 : State := P (zeroBytes 64, domainCap)
  let s1 := absorbBytes P 0 s0 msg
  outputTransform s1

/-! ### Block-domain transcripts, prefix-freeness, and call counts -/

/-- A single sponge absorption step `(rateBlock, domainSep)`. -/
abbrev TranscriptStep := Rate × Byte

/-- Execute a sequence of block-domain steps starting from post-`Init` state `s`. -/
def runTranscript (P : State → State) (s : State) (steps : List TranscriptStep) : State :=
  steps.foldl (fun st step ↦ absorbStep P step.2 st step.1) s

/-- Running an empty transcript leaves the state unchanged. -/
@[simp] theorem runTranscript_nil (P : State → State) (s : State) :
    runTranscript P s [] = s := by rfl

/-- Running a cons transcript steps once then runs the tail. -/
@[simp] theorem runTranscript_cons (P : State → State) (s : State)
    (step : TranscriptStep) (rest : List TranscriptStep) :
    runTranscript P s (step :: rest) =
      runTranscript P (absorbStep P step.2 s step.1) rest := by rfl

/-- Full AEAD transcript `(AD, dsAD) ++ (CT, dsCT) ++ [(0, dsTAG)]`. -/
@[expose] def aeadTranscript (ad ct : List Byte) : List TranscriptStep :=
  (splitPadBlocks ad).map (fun b ↦ (b, dsAD)) ++
    (splitPadBlocks ct).map (fun b ↦ (b, dsCT)) ++
    [(zeroBytes 64, dsTAG)]

/-- Expansion of `aeadTranscript` into its AD, ciphertext, and tag segments. -/
theorem aeadTranscript_eq_append (ad ct : List Byte) :
    aeadTranscript ad ct =
      (splitPadBlocks ad).map (fun b ↦ (b, dsAD)) ++
        (splitPadBlocks ct).map (fun b ↦ (b, dsCT)) ++
        [(zeroBytes 64, dsTAG)] := rfl

/-- Every AEAD transcript is non-empty. -/
theorem aeadTranscript_ne_nil (ad ct : List Byte) : aeadTranscript ad ct ≠ [] := by
  simp [aeadTranscript]

/-- Full header-tag transcript `("SYMFROG-HDRTAG-v1" || H0 || AD, dsHDR) ++ [(0, dsHDRTAG)]`. -/
@[expose] def headerTranscript (h0 ad : List Byte) : List TranscriptStep :=
  (splitPadBlocks (hdrDomainBytes ++ h0 ++ ad)).map (fun b ↦ (b, dsHDR)) ++
    [(zeroBytes 64, dsHDRTAG)]

/-- Expansion of `headerTranscript` into its header/AD and final-tag segments. -/
theorem headerTranscript_eq_append (h0 ad : List Byte) :
    headerTranscript h0 ad =
      (splitPadBlocks (hdrDomainBytes ++ h0 ++ ad)).map (fun b ↦ (b, dsHDR)) ++
        [(zeroBytes 64, dsHDRTAG)] := rfl

/-- Every header-tag transcript is non-empty. -/
theorem headerTranscript_ne_nil (h0 ad : List Byte) : headerTranscript h0 ad ≠ [] := by
  simp [headerTranscript]

/-- `symfrogTag` computes `tagFromRate ∘ outputTransform` on `runTranscript` of `aeadTranscript`. -/
theorem symfrogTag_eq_runTranscript (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad ct : List Byte) :
    symfrogTag P iv k n ad ct =
      tagFromRate
        (outputTransform (runTranscript P (initState P iv k n) (aeadTranscript ad ct))) := by
  dsimp only [symfrogTag, finalizeTag, finalizeState, absorbBytes, absorbBlocks, runTranscript,
    aeadTranscript]
  rw [List.foldl_append, List.foldl_append, List.foldl_map, List.foldl_map, List.foldl_cons,
    List.foldl_nil]
  have hfn : ∀ ds, (fun st b ↦ absorbStep P ds st b) = absorbStep P ds := fun _ ↦ rfl
  rw [hfn, hfn, absorbStep, fixedBytesXor_zero]

/-- `headerTag` computes `tagFromRate ∘ outputTransform` on `runTranscript` of
`headerTranscript`. -/
theorem headerTag_eq_runTranscript (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (h0 ad : List Byte) :
    headerTag P iv k n h0 ad =
      tagFromRate
        (outputTransform (runTranscript P (initState P iv k n) (headerTranscript h0 ad))) := by
  dsimp only [headerTag, finalizeTag, finalizeState, absorbBytes, absorbBlocks, runTranscript,
    headerTranscript]
  rw [List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
  have hfn : (fun st b ↦ absorbStep P dsHDR st b) = absorbStep P dsHDR := rfl
  rw [hfn, absorbStep, fixedBytesXor_zero]

/-- Total number of permutation calls performed by `symfrogEncrypt` / `symfrogTag` on `(ad, m)`:
`1 (Init) + (|ad|/64 + 1) + (|m|/64 + 1) + 1 (Finalize) = |ad|/64 + |m|/64 + 4`. -/
@[expose] def symfrogPermCalls (ad m : List Byte) : ℕ :=
  1 + (aeadTranscript ad m).length

/-- Relation between `symfrogPermCalls` and the transcript length. -/
theorem symfrogPermCalls_eq_one_add_length (ad m : List Byte) :
    symfrogPermCalls ad m = 1 + (aeadTranscript ad m).length := rfl

/-- Explicit formula for `symfrogPermCalls`. -/
theorem symfrogPermCalls_eq (ad m : List Byte) :
    symfrogPermCalls ad m = ad.length / 64 + m.length / 64 + 4 := by
  simp only [symfrogPermCalls, aeadTranscript, List.length_append, List.length_map,
    length_splitPadBlocks, List.length_singleton]
  omega

/-- Every AEAD encryption or verification makes at least 4 permutation calls. -/
theorem four_le_symfrogPermCalls (ad m : List Byte) : 4 ≤ symfrogPermCalls ad m := by
  rw [symfrogPermCalls_eq]
  omega

/-- Total number of permutation calls performed by `headerTag` on `(h0, ad)`. -/
@[expose] def headerTagPermCalls (h0 ad : List Byte) : ℕ :=
  1 + (headerTranscript h0 ad).length

/-- Relation between `headerTagPermCalls` and the header-transcript length. -/
theorem headerTagPermCalls_eq_one_add_length (h0 ad : List Byte) :
    headerTagPermCalls h0 ad = 1 + (headerTranscript h0 ad).length := rfl

/-- Explicit formula for `headerTagPermCalls`. -/
theorem headerTagPermCalls_eq (h0 ad : List Byte) :
    headerTagPermCalls h0 ad = (17 + h0.length + ad.length) / 64 + 3 := by
  simp only [headerTagPermCalls, headerTranscript, List.length_append, List.length_map,
    length_splitPadBlocks, List.length_singleton, length_hdrDomainBytes]
  omega

/-- Every header-tag evaluation makes at least 3 permutation calls. -/
theorem three_le_headerTagPermCalls (h0 ad : List Byte) : 3 ≤ headerTagPermCalls h0 ad := by
  simp only [headerTagPermCalls, headerTranscript, List.length_append, List.length_map,
    length_splitPadBlocks, List.length_singleton]
  omega

private theorem dsAD_ne_dsCT : dsAD ≠ dsCT := by decide
private theorem dsAD_ne_dsTAG : dsAD ≠ dsTAG := by decide
private theorem dsCT_ne_dsTAG : dsCT ≠ dsTAG := by decide
private theorem dsHDR_ne_dsHDRTAG : dsHDR ≠ dsHDRTAG := by decide
private theorem dsTAG_ne_dsHDRTAG : dsTAG ≠ dsHDRTAG := by decide

private theorem filter_aeadTranscript_dsAD (ad ct : List Byte) :
    (aeadTranscript ad ct).filter (fun step ↦ decide (step.2 = dsAD)) =
      (splitPadBlocks ad).map (fun b ↦ (b, dsAD)) := by
  simp [aeadTranscript, List.filter_append, List.filter_map, Function.comp_def,
    dsAD_ne_dsCT.symm, dsAD_ne_dsTAG.symm]

private theorem filter_aeadTranscript_dsCT (ad ct : List Byte) :
    (aeadTranscript ad ct).filter (fun step ↦ decide (step.2 = dsCT)) =
      (splitPadBlocks ct).map (fun b ↦ (b, dsCT)) := by
  simp [aeadTranscript, List.filter_append, List.filter_map, Function.comp_def,
    dsAD_ne_dsCT, dsCT_ne_dsTAG.symm]

/-- The AEAD block-domain transcript `(ad, ct) ↦ aeadTranscript ad ct` is injective. -/
theorem aeadTranscript_injective {ad₁ ct₁ ad₂ ct₂ : List Byte}
    (h : aeadTranscript ad₁ ct₁ = aeadTranscript ad₂ ct₂) :
    ad₁ = ad₂ ∧ ct₁ = ct₂ := by
  have had := congrArg (List.filter fun step : TranscriptStep ↦ decide (step.2 = dsAD)) h
  rw [filter_aeadTranscript_dsAD, filter_aeadTranscript_dsAD] at had
  have had_blks : splitPadBlocks ad₁ = splitPadBlocks ad₂ := by
    have := congrArg (List.map Prod.fst) had
    simpa only [List.map_map, Function.comp_def, List.map_id'] using this
  have hct := congrArg (List.filter fun step : TranscriptStep ↦ decide (step.2 = dsCT)) h
  rw [filter_aeadTranscript_dsCT, filter_aeadTranscript_dsCT] at hct
  have hct_blks : splitPadBlocks ct₁ = splitPadBlocks ct₂ := by
    have := congrArg (List.map Prod.fst) hct
    simpa only [List.map_map, Function.comp_def, List.map_id'] using this
  exact ⟨splitPadBlocks_injective had_blks, splitPadBlocks_injective hct_blks⟩

/-- No AEAD transcript is a proper prefix of another AEAD transcript (prefix-freeness). -/
theorem aeadTranscript_not_prefix {ad₁ ct₁ ad₂ ct₂ : List Byte}
    (hpref : aeadTranscript ad₁ ct₁ <+: aeadTranscript ad₂ ct₂) :
    ad₁ = ad₂ ∧ ct₁ = ct₂ := by
  rcases hpref with ⟨suffix, hsuf⟩
  cases suffix with
  | nil =>
    rw [List.append_nil] at hsuf
    exact aeadTranscript_injective hsuf
  | cons x xs =>
    exfalso
    have hcount := congrArg (fun l : List TranscriptStep ↦
      (l.filter fun s ↦ decide (s.2 = dsTAG)).length) hsuf
    have hcnt : ∀ ad ct,
        ((aeadTranscript ad ct).filter fun s ↦ decide (s.2 = dsTAG)).length = 1 := by
      intro ad ct
      simp only [aeadTranscript, List.filter_append, List.filter_map, Function.comp_def]
      have h1 :
          (splitPadBlocks ad).filter (fun b ↦ decide ((b, dsAD).2 = dsTAG)) = [] := by
        simp [dsAD_ne_dsTAG]
      have h2 :
          (splitPadBlocks ct).filter (fun b ↦ decide ((b, dsCT).2 = dsTAG)) = [] := by
        simp [dsCT_ne_dsTAG]
      rw [h1, h2]
      simp
    have hlast2 : (aeadTranscript ad₂ ct₂).getLast? = some (zeroBytes 64, dsTAG) := by
      simp [aeadTranscript]
    have hlast_eq : (aeadTranscript ad₁ ct₁ ++ x :: xs).getLast? = (x :: xs).getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x xs)
    have hmem : (zeroBytes 64, dsTAG) ∈ x :: xs :=
      List.mem_of_getLast? (by rw [← hlast_eq, hsuf, hlast2])
    have hpos : 1 ≤ ((x :: xs).filter fun s ↦ decide (s.2 = dsTAG)).length := by
      have hmem' : (zeroBytes 64, dsTAG) ∈ (x :: xs).filter (fun s ↦ decide (s.2 = dsTAG)) := by
        simp [hmem]
      exact List.length_pos_of_mem hmem'
    rw [List.filter_append, List.length_append, hcnt, hcnt] at hcount
    omega

/-- Any two distinct AEAD transcripts `(ad₁, ct₁) ≠ (ad₂, ct₂)` have a first index `idx` within
their common length where they agree on all earlier steps and differ at `idx`. -/
theorem aeadTranscript_exists_diff {ad₁ ct₁ ad₂ ct₂ : List Byte}
    (hne : (ad₁, ct₁) ≠ (ad₂, ct₂)) :
    ∃ idx : ℕ, ∃ h₁ : idx < (aeadTranscript ad₁ ct₁).length,
      ∃ h₂ : idx < (aeadTranscript ad₂ ct₂).length,
        (∀ j, (hj : j < idx) →
          (aeadTranscript ad₁ ct₁)[j]'(lt_trans hj h₁) =
            (aeadTranscript ad₂ ct₂)[j]'(lt_trans hj h₂)) ∧
        (aeadTranscript ad₁ ct₁)[idx]'h₁ ≠ (aeadTranscript ad₂ ct₂)[idx]'h₂ := by
  classical
  have hex : ∃ idx : ℕ, ∃ h₁ : idx < (aeadTranscript ad₁ ct₁).length,
      ∃ h₂ : idx < (aeadTranscript ad₂ ct₂).length,
        (aeadTranscript ad₁ ct₁)[idx]'h₁ ≠ (aeadTranscript ad₂ ct₂)[idx]'h₂ := by
    by_contra hno
    push Not at hno
    by_cases hle : (aeadTranscript ad₁ ct₁).length ≤ (aeadTranscript ad₂ ct₂).length
    · have hpref : aeadTranscript ad₁ ct₁ <+: aeadTranscript ad₂ ct₂ := by
        refine List.prefix_iff_getElem?.mpr fun i hi ↦ ?_
        have hi2 : i < (aeadTranscript ad₂ ct₂).length := lt_of_lt_of_le hi hle
        rw [List.getElem?_eq_getElem hi2, hno i hi hi2]
      obtain ⟨had, hct⟩ := aeadTranscript_not_prefix hpref
      exact hne (Prod.ext had hct)
    · have hle' : (aeadTranscript ad₂ ct₂).length ≤ (aeadTranscript ad₁ ct₁).length := by omega
      have hpref : aeadTranscript ad₂ ct₂ <+: aeadTranscript ad₁ ct₁ := by
        refine List.prefix_iff_getElem?.mpr fun i hi ↦ ?_
        have hi1 : i < (aeadTranscript ad₁ ct₁).length := lt_of_lt_of_le hi hle'
        rw [List.getElem?_eq_getElem hi1, hno i hi1 hi]
      obtain ⟨had, hct⟩ := aeadTranscript_not_prefix hpref
      exact hne (Prod.ext had.symm hct.symm)
  let idx := Nat.find hex
  obtain ⟨h₁, h₂, hdiff⟩ := Nat.find_spec hex
  refine ⟨idx, h₁, h₂, ?_, hdiff⟩
  intro j hj
  by_contra hne_j
  exact Nat.find_min hex hj ⟨lt_trans hj h₁, lt_trans hj h₂, hne_j⟩

/-- AEAD transcripts and header-tag transcripts are disjoint (Section 8.4). -/
theorem aeadTranscript_ne_headerTranscript (ad ct h0 ad' : List Byte) :
    aeadTranscript ad ct ≠ headerTranscript h0 ad' := by
  intro h
  have hlast := congrArg (fun l : List TranscriptStep ↦ l.getLast?) h
  simp only [aeadTranscript, headerTranscript,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
  exact dsTAG_ne_dsHDRTAG hlast.2

/-- Header-tag transcripts are injective on `(h0, ad)` for fixed header length `h0.length`. -/
theorem headerTranscript_injective {h0₁ ad₁ h0₂ ad₂ : List Byte}
    (hlen : h0₁.length = h0₂.length)
    (h : headerTranscript h0₁ ad₁ = headerTranscript h0₂ ad₂) :
    h0₁ = h0₂ ∧ ad₁ = ad₂ := by
  have hfilt := congrArg (List.filter fun step : TranscriptStep ↦ decide (step.2 = dsHDR)) h
  have hhdr : ∀ h0 ad,
      (headerTranscript h0 ad).filter (fun step ↦ decide (step.2 = dsHDR)) =
        (splitPadBlocks (hdrDomainBytes ++ h0 ++ ad)).map (fun b ↦ (b, dsHDR)) := by
    intro h0 ad
    simp [headerTranscript, List.filter_append, List.filter_map, Function.comp_def,
      dsHDR_ne_dsHDRTAG.symm]
  rw [hhdr, hhdr] at hfilt
  have hblks : splitPadBlocks (hdrDomainBytes ++ h0₁ ++ ad₁) =
      splitPadBlocks (hdrDomainBytes ++ h0₂ ++ ad₂) := by
    have := congrArg (List.map Prod.fst) hfilt
    simpa only [List.map_map, Function.comp_def, List.map_id'] using this
  have hcat := splitPadBlocks_injective hblks
  simp only [List.append_assoc] at hcat
  have htail := List.append_cancel_left hcat
  exact List.append_inj htail hlen

/-! ### Nonce reuse vulnerability (Section 8.5) -/

/-- Reusing the same `(k, n, ad)` on two plaintexts `p₁, p₂` exposes `p₁[i] ⊕ p₂[i]` directly as
`ct₁[i] ⊕ ct₂[i]` on every byte of the first block (Section 8.5, main.tex:337–339). -/
theorem nonceReuse_first_block_xor (P : State → State) (iv : IV) (k : Key) (n : Nonce)
    (ad p₁ p₂ : List Byte) (i : ℕ) (h64 : i < 64) (h₁ : i < p₁.length) (h₂ : i < p₂.length) :
    byteXor
      ((symfrogEncrypt P iv k n ad p₁).1[i]'(by rw [length_symfrogEncrypt_ct]; exact h₁))
      ((symfrogEncrypt P iv k n ad p₂).1[i]'(by rw [length_symfrogEncrypt_ct]; exact h₂)) =
    byteXor (p₁[i]'h₁) (p₂[i]'h₂) := by
  have hbyte : ∀ (s : State) (p : List Byte) (hi : i < p.length),
      (encryptStream P s p).1[i]'(by rw [length_encryptStream_fst]; exact hi) =
        byteXor (p[i]'hi) (outputTransform s ⟨i, h64⟩) := by
    intro s p hi
    unfold encryptStream
    split_ifs with hlt
    · simp only [List.getElem_ofFn]
    · have hi' : i < (FixedBytes.toList fun j : Fin 64 ↦
          byteXor (p[j.val]'(by omega)) (outputTransform s j)).length := by
        rw [FixedBytes.length_toList]
        exact h64
      rw [List.getElem_append_left hi']
      simp only [FixedBytes.toList, List.getElem_ofFn]
  simp only [symfrogEncrypt]
  rw [hbyte _ p₁ h₁, hbyte _ p₂ h₂]
  set z := outputTransform (absorbBytes P dsAD (initState P iv k n) ad) ⟨i, h64⟩
  rw [byteXor_assoc, byteXor_comm z, byteXor_cancel_right]

/-! ### Unbounded-forgery-length cycle attack (Formalization Note on Theorem 2) -/

private theorem splitPadBlocks_replicate_zero_blocks (m : ℕ) :
    splitPadBlocks (List.replicate (64 * m) (0 : Byte)) =
      List.replicate m (zeroBytes 64) ++ [padRateBlock []] := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, List.replicate_zero, splitPadBlocks_of_lt (by decide)]
    simp
  | succ m ih =>
    have hlen : ¬ ((List.replicate (64 * (m + 1)) (0 : Byte)).length < 64) := by
      rw [List.length_replicate]
      omega
    rw [splitPadBlocks_of_not_lt hlen]
    have htake_list : (List.replicate (64 * (m + 1)) (0 : Byte)).take 64 =
        (zeroBytes 64).toList := by
      apply List.ext_getElem
      · rw [List.length_take, List.length_replicate, FixedBytes.length_toList]
        omega
      · intro i hi₁ hi₂
        simp [FixedBytes.toList, zeroBytes_apply]
    have htake : FixedBytes.ofListExact ((List.replicate (64 * (m + 1)) (0 : Byte)).take 64)
        (by rw [List.length_take, List.length_replicate]; omega) = zeroBytes 64 :=
      ofListExact_eq_of_toList _ htake_list
    have hdrop : (List.replicate (64 * (m + 1)) (0 : Byte)).drop 64 =
        List.replicate (64 * m) (0 : Byte) := by
      rw [List.drop_replicate, show 64 * (m + 1) - 64 = 64 * m by omega]
    rw [htake, hdrop, ih, List.replicate_succ, List.cons_append]

/-- For every permutation `π : Equiv.Perm State`, the single-block zero-ciphertext transition
`s ↦ π (s.1, applyDS dsCT s.2)` is a permutation of `State`, so iterating it `(2^1024)!` times is
the identity. Consequently, `List.replicate (64 * (Fintype.card State)!) 0` is a non-empty
ciphertext whose tag under `(π, iv, k, n, ad)` equals the tag of the empty ciphertext `[]` with
probability `1`. This shows formally why Theorem 2 (`main.tex:321–327`) requires the query budget
`q` to include permutation calls made during forgery verification. -/
theorem cycle_forgery_tag_eq (π : Equiv.Perm State) (iv : IV) (k : Key) (n : Nonce)
    (ad : List Byte) :
    let ctCycle : List Byte := List.replicate (64 * (Fintype.card State).factorial) (0 : Byte)
    ctCycle ≠ [] ∧ symfrogTag π iv k n ad ctCycle = symfrogTag π iv k n ad [] := by
  intro ctCycle
  refine ⟨?_, ?_⟩
  · intro h
    have hlen := congrArg List.length h
    rw [List.length_replicate, List.length_nil] at hlen
    have hpos : 0 < 64 * (Fintype.card State).factorial :=
      Nat.mul_pos (by decide) (Nat.factorial_pos _)
    omega
  · set stepPerm : Equiv.Perm State :=
      (Equiv.prodCongr (Equiv.refl Rate) (applyDSEquiv dsCT)).trans π
    have hstep : ∀ s : State, absorbStep π dsCT s (zeroBytes 64) = stepPerm s := fun s ↦ by
      simp [absorbStep, stepPerm, Prod.map]
    have hpow : ∀ (m : ℕ) (s : State),
        (List.replicate m (zeroBytes 64)).foldl (absorbStep π dsCT) s =
          (stepPerm ^ m) s := by
      intro m
      induction m with
      | zero =>
        intro s
        simp
      | succ m ih =>
        intro s
        rw [List.replicate_succ, List.foldl_cons, ih, hstep, pow_succ, Equiv.Perm.mul_apply]
    have hcard : Fintype.card (Equiv.Perm State) = (Fintype.card State).factorial :=
      Fintype.card_perm
    have hid : stepPerm ^ (Fintype.card State).factorial = 1 := by
      rw [← hcard]
      exact pow_card_eq_one
    have habsorb : ∀ s : State, absorbBytes π dsCT s ctCycle = absorbBytes π dsCT s [] := by
      intro s
      simp only [absorbBytes, absorbBlocks, ctCycle,
        splitPadBlocks_replicate_zero_blocks, List.foldl_append, hpow, hid, Equiv.Perm.one_apply,
        splitPadBlocks_of_lt (by decide : ([] : List Byte).length < 64)]
    simp only [symfrogTag, habsorb]

end Papers.arxiv_2602_17900
