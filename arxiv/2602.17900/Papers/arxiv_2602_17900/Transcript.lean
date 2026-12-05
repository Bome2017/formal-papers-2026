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


public import Papers.arxiv_2602_17900.LoggedCompile
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith

/-!
# Decoupled Ideal Transcript Oracle for SymFrog-512

This module defines `idealTranscriptOracle` and `idealTranscriptRun`, which simulate the ideal
SymFrog-512 AEAD oracle (`idealForgetfulOracle`) while recording every direct permutation query
and every internal sponge call specification (`shadowSymfrogEncrypt`) without sampling secret
capacities or unobserved states.

## Main definitions

* `Papers.arxiv_2602_17900.TranscriptState`, `shadowAbsorbAD`, `shadowEncryptStream`,
  `shadowSymfrogEncrypt`: decoupled ideal encryption transcript generator.
* `Papers.arxiv_2602_17900.idealTranscriptOracle`, `idealTranscriptRun`: decoupled ideal oracle
  and runner.
* `Papers.arxiv_2602_17900.TransStateInv`: structural validity and slice-tracking invariant.

## Main results

* `Papers.arxiv_2602_17900.shadowSymfrogEncrypt_map_fst`,
  `Papers.arxiv_2602_17900.idealTranscriptRun_map_fst`: exact marginal equivalence with
  `idealForgetfulDetRun`.
* `Papers.arxiv_2602_17900.mem_support_idealTranscriptRun_inv`,
  `Papers.arxiv_2602_17900.transStateInv_validCallSchedule`: every supported ideal transcript
  yields a valid call schedule within the permutation-call budget `q`.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.RandomPermutation
open scoped ENNReal

/-! ### Decoupled ideal transcript oracle and `shadowSymfrogEncrypt` -/

/-- Record of an accepted encryption query paired with its starting index (`Init` call) in
`rawCalls`. -/
abbrev EncStartEntry := EncLogEntry × ℕ

/-- State maintained by the decoupled ideal transcript oracle. -/
@[ext] structure TranscriptState where
  /-- Logged direct permutation queries (most recent first). -/
  directs : List DirectLogEntry
  /-- Direct-query forgetful cache. -/
  dirCache : Cache State
  /-- Chronological list of internal sponge call specifications. -/
  rawCalls : List RawCallSpec
  /-- Accepted encryption queries paired with their `Init` call indices in `rawCalls`. -/
  encStarts : List EncStartEntry

/-- Empty initial transcript state. -/
@[expose] def emptyTranscriptState : TranscriptState := ⟨[], [], [], []⟩

/-- `directs` field of `emptyTranscriptState`. -/
@[simp] theorem emptyTranscriptState_directs : emptyTranscriptState.directs = [] := rfl

/-- `dirCache` field of `emptyTranscriptState`. -/
@[simp] theorem emptyTranscriptState_dirCache : emptyTranscriptState.dirCache = [] := rfl

/-- `rawCalls` field of `emptyTranscriptState`. -/
@[simp] theorem emptyTranscriptState_rawCalls : emptyTranscriptState.rawCalls = [] := rfl

/-- `encStarts` field of `emptyTranscriptState`. -/
@[simp] theorem emptyTranscriptState_encStarts : emptyTranscriptState.encStarts = [] := rfl

/-- Append a single raw internal call to `TranscriptState`. -/
@[expose] def TranscriptState.appendRaw (st : TranscriptState) (spec : RawCallSpec) :
    TranscriptState :=
  ⟨st.directs, st.dirCache, st.rawCalls ++ [spec], st.encStarts⟩

/-- `directs` field of `TranscriptState.appendRaw`. -/
@[simp] theorem TranscriptState.appendRaw_directs (st : TranscriptState) (spec : RawCallSpec) :
    (st.appendRaw spec).directs = st.directs := rfl

/-- `dirCache` field of `TranscriptState.appendRaw`. -/
@[simp] theorem TranscriptState.appendRaw_dirCache (st : TranscriptState) (spec : RawCallSpec) :
    (st.appendRaw spec).dirCache = st.dirCache := rfl

/-- `rawCalls` field of `TranscriptState.appendRaw`. -/
@[simp] theorem TranscriptState.appendRaw_rawCalls (st : TranscriptState) (spec : RawCallSpec) :
    (st.appendRaw spec).rawCalls = st.rawCalls ++ [spec] := rfl

/-- `encStarts` field of `TranscriptState.appendRaw`. -/
@[simp] theorem TranscriptState.appendRaw_encStarts (st : TranscriptState) (spec : RawCallSpec) :
    (st.appendRaw spec).encStarts = st.encStarts := rfl

/-- Append a list of raw internal calls to `TranscriptState`. -/
@[expose] def TranscriptState.appendRaws (st : TranscriptState) (specs : List RawCallSpec) :
    TranscriptState :=
  ⟨st.directs, st.dirCache, st.rawCalls ++ specs, st.encStarts⟩

/-- `directs` field of `TranscriptState.appendRaws`. -/
@[simp] theorem TranscriptState.appendRaws_directs (st : TranscriptState)
    (specs : List RawCallSpec) :
    (st.appendRaws specs).directs = st.directs := rfl

/-- `dirCache` field of `TranscriptState.appendRaws`. -/
@[simp] theorem TranscriptState.appendRaws_dirCache (st : TranscriptState)
    (specs : List RawCallSpec) :
    (st.appendRaws specs).dirCache = st.dirCache := rfl

/-- `rawCalls` field of `TranscriptState.appendRaws`. -/
@[simp] theorem TranscriptState.appendRaws_rawCalls (st : TranscriptState)
    (specs : List RawCallSpec) :
    (st.appendRaws specs).rawCalls = st.rawCalls ++ specs := rfl

/-- `encStarts` field of `TranscriptState.appendRaws`. -/
@[simp] theorem TranscriptState.appendRaws_encStarts (st : TranscriptState)
    (specs : List RawCallSpec) :
    (st.appendRaws specs).encStarts = st.encStarts := rfl

/-- Appending an empty call list leaves `TranscriptState` unchanged. -/
@[simp] theorem TranscriptState.appendRaws_nil (st : TranscriptState) :
    st.appendRaws [] = st := by
  ext <;> simp [TranscriptState.appendRaws]

/-- Appending a single call followed by a list equals appending the cons list. -/
@[simp] theorem TranscriptState.appendRaw_appendRaws (st : TranscriptState) (spec : RawCallSpec)
    (specs : List RawCallSpec) :
    (st.appendRaw spec).appendRaws specs = st.appendRaws (spec :: specs) := by
  ext <;> simp [TranscriptState.appendRaw, TranscriptState.appendRaws]

/-- Appending two call lists sequentially equals appending their concatenation. -/
@[simp] theorem TranscriptState.appendRaws_append (st : TranscriptState)
    (s₁ s₂ : List RawCallSpec) :
    (st.appendRaws s₁).appendRaws s₂ = st.appendRaws (s₁ ++ s₂) := by
  ext <;> simp [TranscriptState.appendRaws, List.append_assoc]

/-- Appending a call list followed by a single call equals appending `s₁ ++ [s₂]`. -/
@[simp] theorem TranscriptState.appendRaws_appendRaw (st : TranscriptState)
    (s₁ : List RawCallSpec) (s₂ : RawCallSpec) :
    (st.appendRaws s₁).appendRaw s₂ = st.appendRaws (s₁ ++ [s₂]) := by
  ext <;> simp [TranscriptState.appendRaw, TranscriptState.appendRaws, List.append_assoc]

/-- Shadow AD-absorption phase: emits `none` for all non-final AD blocks and observes `ks0` on the
final AD block. -/
@[expose] noncomputable def shadowAbsorbAD (prevIdx : ℕ) : List Rate → PMF (Rate × List RawCallSpec)
  | [] => (PMF.uniformOfFintype Rate).map fun ks0 ↦ (ks0, [])
  | [b] =>
    (PMF.uniformOfFintype Rate).map fun ks0 ↦ (ks0, [⟨.chain prevIdx b dsAD, some ks0⟩])
  | b :: b' :: bs =>
    (shadowAbsorbAD (prevIdx + 1) (b' :: bs)).map fun (ks0, rest) ↦
      (ks0, ⟨.chain prevIdx b dsAD, none⟩ :: rest)

/-- Empty-block case of `shadowAbsorbAD`. -/
theorem shadowAbsorbAD_nil (prevIdx : ℕ) :
    shadowAbsorbAD prevIdx [] = (PMF.uniformOfFintype Rate).map fun ks0 ↦ (ks0, []) := rfl

/-- Single-block case of `shadowAbsorbAD`. -/
theorem shadowAbsorbAD_singleton (prevIdx : ℕ) (b : Rate) :
    shadowAbsorbAD prevIdx [b] =
      (PMF.uniformOfFintype Rate).map fun ks0 ↦ (ks0, [⟨.chain prevIdx b dsAD, some ks0⟩]) := rfl

/-- Multi-block step of `shadowAbsorbAD`. -/
theorem shadowAbsorbAD_cons_cons (prevIdx : ℕ) (b b' : Rate) (bs : List Rate) :
    shadowAbsorbAD prevIdx (b :: b' :: bs) =
      (shadowAbsorbAD (prevIdx + 1) (b' :: bs)).map fun (ks0, rest) ↦
        (ks0, ⟨.chain prevIdx b dsAD, none⟩ :: rest) := rfl

/-- Shadow duplex encryption stream starting from keystream block `ks0` at predecessor index
`prevIdx`. -/
@[expose] noncomputable def shadowEncryptStream (prevIdx : ℕ) (pt : List Byte) (ks0 : Rate) :
    PMF ({ ct : List Byte // ct.length = pt.length } × List RawCallSpec) :=
  if h : pt.length < 64 then
    let ctTail : List Byte :=
      List.ofFn fun i : Fin pt.length ↦ byteXor pt[i.val] (ks0 ⟨i.val, by omega⟩)
    PMF.pure (⟨ctTail, List.length_ofFn⟩, [⟨.chain prevIdx (padRateBlock ctTail) dsCT, none⟩])
  else
    let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (ks0 i)
    (PMF.uniformOfFintype Rate).bind fun ks1 ↦
      (shadowEncryptStream (prevIdx + 1) (pt.drop 64) ks1).map fun (rest, specs) ↦
        (⟨ctBlk.toList ++ rest.1, by
          rw [List.length_append, FixedBytes.length_toList, rest.2, List.length_drop]
          omega⟩, ⟨.chain prevIdx ctBlk dsCT, some ks1⟩ :: specs)
termination_by pt.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Unfolding equation for `shadowEncryptStream` on short plaintexts (`pt.length < 64`). -/
theorem shadowEncryptStream_of_lt (prevIdx : ℕ) {pt : List Byte} (ks0 : Rate) (h : pt.length < 64) :
    shadowEncryptStream prevIdx pt ks0 =
      let ctTail : List Byte :=
        List.ofFn fun i : Fin pt.length ↦ byteXor pt[i.val] (ks0 ⟨i.val, by omega⟩)
      PMF.pure (⟨ctTail, List.length_ofFn⟩, [⟨.chain prevIdx (padRateBlock ctTail) dsCT,
        none⟩]) := by
  unfold shadowEncryptStream
  simp only [h, ↓reduceDIte]

/-- Unfolding equation for `shadowEncryptStream` on plaintexts of length `≥ 64`. -/
theorem shadowEncryptStream_of_not_lt (prevIdx : ℕ) {pt : List Byte} (ks0 : Rate)
    (h : ¬ pt.length < 64) :
    shadowEncryptStream prevIdx pt ks0 =
      let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (ks0 i)
      (PMF.uniformOfFintype Rate).bind fun ks1 ↦
        (shadowEncryptStream (prevIdx + 1) (pt.drop 64) ks1).map fun (rest, specs) ↦
          (⟨ctBlk.toList ++ rest.1, by
            rw [List.length_append, FixedBytes.length_toList, rest.2, List.length_drop]
            omega⟩, ⟨.chain prevIdx ctBlk dsCT, some ks1⟩ :: specs) := by
  conv_lhs => unfold shadowEncryptStream
  simp only [h, ↓reduceDIte]

/-- Shadow SymFrog-512 encryption producing `(ctFixed, tag)` and the exact `symfrogPermCalls ad pt`
internal call specs starting at index `baseIdx`. -/
@[expose] noncomputable def shadowSymfrogEncrypt (baseIdx : ℕ) (n : Nonce) (ad pt : List Byte) :
    PMF ((FixedBytes pt.length × Tag) × List RawCallSpec) :=
  (shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind fun (ks0, adSpecs) ↦
    (shadowEncryptStream (baseIdx + adSpecs.length) pt ks0).bind fun (ct, ctSpecs) ↦
      (PMF.uniformOfFintype Rate).map fun ksTag ↦
        ((FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag),
          ⟨.init n, none⟩ :: adSpecs ++ ctSpecs ++
            [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length) (zeroBytes 64) dsTAG,
              some ksTag⟩])

/-- Expansion of `shadowSymfrogEncrypt`. -/
theorem shadowSymfrogEncrypt_eq (baseIdx : ℕ) (n : Nonce) (ad pt : List Byte) :
    shadowSymfrogEncrypt baseIdx n ad pt =
      (shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind fun (ks0, adSpecs) ↦
        (shadowEncryptStream (baseIdx + adSpecs.length) pt ks0).bind fun (ct, ctSpecs) ↦
          (PMF.uniformOfFintype Rate).map fun ksTag ↦
            ((FixedBytes.ofListExact ct.1 ct.2, tagFromRate ksTag),
              ⟨.init n, none⟩ :: adSpecs ++ ctSpecs ++
                [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length) (zeroBytes 64) dsTAG,
                  some ksTag⟩]) := rfl

private theorem shadowAbsorbAD_map_fst (prevIdx : ℕ) (blks : List Rate) :
    (shadowAbsorbAD prevIdx blks).map Prod.fst = PMF.uniformOfFintype Rate := by
  induction blks generalizing prevIdx with
  | nil =>
    simp only [shadowAbsorbAD, PMF.map_comp, Function.comp_def]
    exact PMF.map_id _
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [shadowAbsorbAD, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _
    | cons b' bs' =>
      simpa only [shadowAbsorbAD, PMF.map_comp, Function.comp_def] using ih (prevIdx + 1)

private def rateSplitEquiv {n : ℕ} (hn : n < 64) :
    Rate ≃ FixedBytes n × FixedBytes (64 - n) where
  toFun r := (fun i ↦ r ⟨i.val, by omega⟩, fun j ↦ r ⟨n + j.val, by omega⟩)
  invFun p i :=
    if hi : i.val < n then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - n, by omega⟩
  left_inv r := by
    funext i
    dsimp only
    split_ifs with hi
    · rfl
    · congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (n + i.val < n) := by omega
      simp [hnot]

private def fixedBytesAppendEquiv {m : ℕ} (hm : 64 ≤ m) :
    Rate × FixedBytes (m - 64) ≃ FixedBytes m where
  toFun p i :=
    if hi : i.val < 64 then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - 64, by omega⟩
  invFun f := (fun i ↦ f ⟨i.val, by omega⟩, fun j ↦ f ⟨64 + j.val, by omega⟩)
  left_inv p := by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (64 + i.val < 64) := by omega
      simp [hnot]
  right_inv f := by
    funext i
    dsimp only
    split_ifs with hi
    · rfl
    · congr 1
      ext
      dsimp only
      omega

private theorem uniform_shadowEncryptStream_map_ct_aux :
    ∀ n prevIdx (pt : List Byte), pt.length = n →
      ((PMF.uniformOfFintype Rate).bind fun ks0 ↦
        (shadowEncryptStream prevIdx pt ks0).map fun r ↦
          FixedBytes.ofListExact r.1.1 r.1.2) =
      PMF.uniformOfFintype (FixedBytes pt.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro prevIdx pt hn
    by_cases hlt : pt.length < 64
    · have hstep : ∀ ks0 : Rate,
          (shadowEncryptStream prevIdx pt ks0).map (fun r ↦ FixedBytes.ofListExact r.1.1 r.1.2) =
            PMF.pure (fixedBytesXor (fun i : Fin pt.length ↦ pt[i.val])
              ((rateSplitEquiv hlt ks0).1)) := fun ks0 ↦ by
        unfold shadowEncryptStream
        simp only [hlt, ↓reduceDIte, PMF.pure_map]
        congr 1
        funext i
        simp [ofListExact_apply, fixedBytesXor_apply, rateSplitEquiv]
      simp_rw [hstep]
      have hbp :
          ((PMF.uniformOfFintype Rate).bind fun ks0 ↦
            PMF.pure (fixedBytesXor (fun i : Fin pt.length ↦ pt[i.val])
              (rateSplitEquiv hlt ks0).1)) =
          (PMF.uniformOfFintype Rate).map fun ks0 ↦
            fixedBytesXor (fun i : Fin pt.length ↦ pt[i.val]) (rateSplitEquiv hlt ks0).1 :=
        PMF.bind_pure_comp _ _
      rw [hbp]
      have hcomp :
          (fun ks0 : Rate ↦
            fixedBytesXor (fun i : Fin pt.length ↦ pt[i.val]) (rateSplitEquiv hlt ks0).1) =
          (fixedBytesXorEquiv (fun i : Fin pt.length ↦ pt[i.val])) ∘
            Prod.fst ∘ (rateSplitEquiv hlt) := by
        funext ks0
        simp [fixedBytesXor_comm]
      rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, uniformOfFintype_map_equiv (rateSplitEquiv hlt),
        uniformOfFintype_prod_map_fst, uniformOfFintype_map_equiv]
    · have hge : 64 ≤ pt.length := by omega
      have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      let ptHead : Rate := fun i ↦ pt[i.val]'(by omega)
      have hstep : ∀ ks0 : Rate,
          (shadowEncryptStream prevIdx pt ks0).map (fun r ↦ FixedBytes.ofListExact r.1.1 r.1.2) =
            ((PMF.uniformOfFintype Rate).bind fun ks1 ↦
              (shadowEncryptStream (prevIdx + 1) (pt.drop 64) ks1).map fun r ↦
                FixedBytes.ofListExact r.1.1 r.1.2).map fun rest ↦
              fixedBytesAppendEquiv hge (fixedBytesXor ptHead ks0,
                rest ∘ Fin.cast (List.length_drop.symm)) := fun ks0 ↦ by
        conv_lhs => unfold shadowEncryptStream
        simp only [hlt, ↓reduceDIte, PMF.map_bind, PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun ks1 ↦ ?_)
        refine congrArg (fun f ↦ (shadowEncryptStream (prevIdx + 1) (pt.drop 64) ks1).map f) ?_
        funext r
        funext i
        simp only [ofListExact_apply, fixedBytesAppendEquiv, Equiv.coe_fn_mk,
          fixedBytesXor_apply, ptHead, Fin.cast_mk]
        by_cases hi : i.val < 64
        · simp only [hi, ↓reduceDIte]
          rw [List.getElem_append_left (by rw [FixedBytes.length_toList]; exact hi)]
          simp only [FixedBytes.toList, List.getElem_ofFn]
        · simp only [hi, ↓reduceDIte]
          rw [List.getElem_append_right (by rw [FixedBytes.length_toList]; omega)]
          simp [FixedBytes.length_toList]
      simp_rw [hstep, ih _ hdrop (prevIdx + 1) (pt.drop 64) rfl]
      let eLen : FixedBytes (pt.drop 64).length ≃ FixedBytes (pt.length - 64) :=
        Equiv.arrowCongr (finCongr List.length_drop) (Equiv.refl Byte)
      have hcast :
          (PMF.uniformOfFintype (FixedBytes (pt.drop 64).length)).map
              (fun rest ↦ rest ∘ Fin.cast (List.length_drop.symm)) =
            PMF.uniformOfFintype (FixedBytes (pt.length - 64)) := by
        have hf : (fun rest : FixedBytes (pt.drop 64).length ↦
            rest ∘ Fin.cast (List.length_drop.symm)) = eLen := by
          funext rest i
          rfl
        rw [hf]
        exact uniformOfFintype_map_equiv eLen
      have hrewrite :
          (PMF.uniformOfFintype Rate).bind (fun ks0 ↦
            (PMF.uniformOfFintype (FixedBytes (pt.drop 64).length)).map fun rest ↦
              fixedBytesAppendEquiv hge (fixedBytesXor ptHead ks0,
                rest ∘ Fin.cast (List.length_drop.symm))) =
          ((PMF.uniformOfFintype Rate).map (fixedBytesXorEquiv ptHead)).bind fun blk ↦
            ((PMF.uniformOfFintype (FixedBytes (pt.drop 64).length)).map
                (fun rest ↦ rest ∘ Fin.cast (List.length_drop.symm))).map fun tail ↦
              fixedBytesAppendEquiv hge (blk, tail) := by
        rw [PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun ks0 ↦ ?_)
        simp only [Function.comp_apply, PMF.map_comp]
        refine congrArg (fun f ↦ (PMF.uniformOfFintype _).map f) ?_
        funext rest
        simp [fixedBytesXor_comm]
      rw [hrewrite, uniformOfFintype_map_equiv (fixedBytesXorEquiv ptHead), hcast,
        uniformOfFintype_bind_map, uniformOfFintype_map_equiv (fixedBytesAppendEquiv hge)]

/-- The `(ct, tag)` marginal of `shadowSymfrogEncrypt` is exact uniform on
`FixedBytes pt.length × Tag`. -/
theorem shadowSymfrogEncrypt_map_fst (baseIdx : ℕ) (n : Nonce) (ad pt : List Byte) :
    (shadowSymfrogEncrypt baseIdx n ad pt).map Prod.fst =
      PMF.uniformOfFintype (FixedBytes pt.length × Tag) := by
  simp only [shadowSymfrogEncrypt, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have h1 :
      (shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind (fun x ↦
        (shadowEncryptStream (baseIdx + x.2.length) pt x.1).bind fun y ↦
          (PMF.uniformOfFintype Rate).map fun ksTag ↦
            (FixedBytes.ofListExact y.1.1 y.1.2, tagFromRate ksTag)) =
      (shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind (fun x ↦
        ((shadowEncryptStream (baseIdx + x.2.length) pt x.1).map fun y ↦
          FixedBytes.ofListExact y.1.1 y.1.2).bind fun ct ↦
          (PMF.uniformOfFintype Tag).map fun t ↦ (ct, t)) := by
    refine congrArg (PMF.bind _) (funext fun x ↦ ?_)
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun y ↦ ?_)
    simp only [Function.comp_apply]
    rw [← uniform_tagFromRate_map, PMF.map_comp]
    rfl
  rw [h1]
  have hlen_ad : ∀ x ∈ (shadowAbsorbAD baseIdx (splitPadBlocks ad)).support,
      x.2.length = (splitPadBlocks ad).length := by
    have haux : ∀ p blks (x : Rate × List RawCallSpec),
        x ∈ (shadowAbsorbAD p blks).support → x.2.length = blks.length := by
      intro p blks
      induction blks generalizing p with
      | nil =>
        intro x hx
        simp only [shadowAbsorbAD, PMF.mem_support_map_iff] at hx
        rcases hx with ⟨_, _, rfl⟩
        rfl
      | cons b bs ih =>
        cases bs with
        | nil =>
          intro x hx
          simp only [shadowAbsorbAD, PMF.mem_support_map_iff] at hx
          rcases hx with ⟨_, _, rfl⟩
          rfl
        | cons b' bs' =>
          intro x hx
          simp only [shadowAbsorbAD, PMF.mem_support_map_iff] at hx
          rcases hx with ⟨y, hy, rfl⟩
          simpa using ih (p + 1) y hy
    exact haux baseIdx (splitPadBlocks ad)
  have hfix :
      (shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind (fun x ↦
        ((shadowEncryptStream (baseIdx + x.2.length) pt x.1).map fun y ↦
          FixedBytes.ofListExact y.1.1 y.1.2).bind fun ct ↦
          (PMF.uniformOfFintype Tag).map fun t ↦ (ct, t)) =
      (shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind (fun x ↦
        ((shadowEncryptStream (baseIdx + (splitPadBlocks ad).length) pt x.1).map fun y ↦
          FixedBytes.ofListExact y.1.1 y.1.2).bind fun ct ↦
          (PMF.uniformOfFintype Tag).map fun t ↦ (ct, t)) := by
    ext r
    simp only [PMF.bind_apply]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ (shadowAbsorbAD baseIdx (splitPadBlocks ad)).support
    · rw [hlen_ad x hx]
    · have hz : shadowAbsorbAD baseIdx (splitPadBlocks ad) x = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hx
      simp [hz]
  rw [hfix]
  have hcomp :
      (shadowAbsorbAD baseIdx (splitPadBlocks ad)).bind (fun x ↦
        ((shadowEncryptStream (baseIdx + (splitPadBlocks ad).length) pt x.1).map fun y ↦
          FixedBytes.ofListExact y.1.1 y.1.2).bind fun ct ↦
          (PMF.uniformOfFintype Tag).map fun t ↦ (ct, t)) =
      ((shadowAbsorbAD baseIdx (splitPadBlocks ad)).map Prod.fst).bind fun ks0 ↦
        ((shadowEncryptStream (baseIdx + (splitPadBlocks ad).length) pt ks0).map fun y ↦
          FixedBytes.ofListExact y.1.1 y.1.2).bind fun ct ↦
          (PMF.uniformOfFintype Tag).map fun t ↦ (ct, t) := by
    rw [PMF.bind_map]
    rfl
  rw [hcomp, shadowAbsorbAD_map_fst, ← PMF.bind_bind,
    uniform_shadowEncryptStream_map_ct_aux pt.length _ pt rfl, uniformOfFintype_bind_map]
  exact PMF.map_id _

private theorem shadowAbsorbAD_specs (prevIdx : ℕ) (blks : List Rate) (ks0 : Rate)
    (specs : List RawCallSpec) (hmem : (ks0, specs) ∈ (shadowAbsorbAD prevIdx blks).support) :
    ∃ hlen : specs.length = blks.length,
      ∀ j (hj : j < blks.length),
        (specs[j]'(by omega)).input = .chain (prevIdx + j) (blks[j]'hj) dsAD := by
  induction blks generalizing prevIdx specs with
  | nil =>
    simp only [shadowAbsorbAD, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, _, _, rfl⟩
    exact ⟨rfl, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [shadowAbsorbAD, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, _, _, rfl⟩
      refine ⟨rfl, fun j hj ↦ ?_⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp
    | cons b' bs' =>
      simp only [shadowAbsorbAD, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨⟨ks0', rest⟩, hrest, rfl, rfl⟩
      obtain ⟨hlen, hget⟩ := ih (prevIdx + 1) rest hrest
      refine ⟨by simp [hlen], fun j hj ↦ ?_⟩
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hj' : j' < (b' :: bs').length := by simp at hj ⊢; omega
        have := hget j' hj'
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this

private theorem shadowEncryptStream_specs_aux :
    ∀ n prevIdx (pt : List Byte) (ks0 : Rate)
      (ct : { l : List Byte // l.length = pt.length }) (specs : List RawCallSpec),
      pt.length = n →
      (ct, specs) ∈ (shadowEncryptStream prevIdx pt ks0).support →
      ∃ hlen : specs.length = (splitPadBlocks ct.1).length,
        ∀ j (hj : j < (splitPadBlocks ct.1).length),
          (specs[j]'(by omega)).input =
            .chain (prevIdx + j) ((splitPadBlocks ct.1)[j]'hj) dsCT := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro prevIdx pt ks0 ct specs hn hmem
    by_cases hlt : pt.length < 64
    · unfold shadowEncryptStream at hmem
      simp only [hlt, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      have hct_lt : (List.ofFn fun i : Fin pt.length ↦
          byteXor pt[i.val] (ks0 ⟨i.val, by omega⟩)).length < 64 := by
        simpa using hlt
      refine ⟨by simp [splitPadBlocks_of_lt hct_lt], fun j hj ↦ ?_⟩
      simp only [splitPadBlocks_of_lt hct_lt] at hj ⊢
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp
    · have hdrop : (pt.drop 64).length < n := by
        rw [List.length_drop]
        omega
      unfold shadowEncryptStream at hmem
      simp only [hlt, ↓reduceDIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨ks1, _, ⟨rest, restSpecs⟩, hrest, rfl, rfl⟩
      obtain ⟨hlen, hget⟩ := ih _ hdrop (prevIdx + 1) (pt.drop 64) ks1 rest restSpecs rfl hrest
      let ctBlk : Rate := fun i ↦ byteXor (pt[i.val]'(by omega)) (ks0 i)
      have hnotlt : ¬ (ctBlk.toList ++ rest.1).length < 64 := by
        rw [List.length_append, FixedBytes.length_toList]
        omega
      have hsplit : splitPadBlocks
            ((FixedBytes.toList fun i : Fin 64 ↦
              byteXor (pt[i.val]'(by omega)) (ks0 i)) ++ rest.1) =
          ctBlk :: splitPadBlocks rest.1 := by
        change splitPadBlocks (ctBlk.toList ++ rest.1) = _
        rw [splitPadBlocks_of_not_lt hnotlt]
        have htake : (ctBlk.toList ++ rest.1).take 64 = ctBlk.toList :=
          List.take_left' (FixedBytes.length_toList ctBlk)
        have hdrop' : (ctBlk.toList ++ rest.1).drop 64 = rest.1 :=
          List.drop_left' (FixedBytes.length_toList ctBlk)
        have hblk : FixedBytes.ofListExact ((ctBlk.toList ++ rest.1).take 64)
            (by rw [List.length_take]; omega) = ctBlk :=
          ofListExact_eq_of_toList _ htake
        rw [hblk, hdrop']
      have hlen_sp : (splitPadBlocks (ctBlk.toList ++ rest.1)).length =
          (splitPadBlocks rest.1).length + 1 := by
        simpa only [List.length_cons] using congrArg List.length hsplit
      refine ⟨by
          dsimp only
          change restSpecs.length + 1 = (splitPadBlocks (ctBlk.toList ++ rest.1)).length
          omega,
        fun j hj ↦ ?_⟩
      dsimp only at hj ⊢
      have hj_le : j < (splitPadBlocks (ctBlk.toList ++ rest.1)).length := hj
      have hsp' : splitPadBlocks (ctBlk.toList ++ rest.1) = ctBlk :: splitPadBlocks rest.1 := hsplit
      have hget_sp : (splitPadBlocks (ctBlk.toList ++ rest.1))[j]'hj_le =
          (ctBlk :: splitPadBlocks rest.1)[j]'(by
            simpa only [List.length_cons] using by omega) := by
        simp only [hsp']
      change ((RawCallSpec.mk (.chain prevIdx ctBlk dsCT) (some ks1) :: restSpecs)[j]'(by
            simp only [List.length_cons, hlen]; omega)).input =
        .chain (prevIdx + j) ((splitPadBlocks (ctBlk.toList ++ rest.1))[j]'hj_le) dsCT
      rw [hget_sp]
      cases j with
      | zero => simp [ctBlk]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hj' : j' < (splitPadBlocks rest.1).length := by omega
        have := hget j' hj'
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this

/-- Structural characterization of every call list emitted by `shadowSymfrogEncrypt`. -/
theorem shadowSymfrogEncrypt_specs {baseIdx : ℕ} {n : Nonce} {ad pt : List Byte}
    {res : FixedBytes pt.length × Tag} {specs : List RawCallSpec}
    (hmem : (res, specs) ∈ (shadowSymfrogEncrypt baseIdx n ad pt).support) :
    ∃ hlen : specs.length = symfrogPermCalls ad pt,
      specs[0]'(by have := four_le_symfrogPermCalls ad pt; omega) = ⟨.init n, none⟩ ∧
      ∀ j (hj : j < (aeadTranscript ad res.1.toList).length),
        (specs[j + 1]'(by
          simp only [symfrogPermCalls_eq, aeadTranscript, List.length_append, List.length_map,
            length_splitPadBlocks, FixedBytes.length_toList, List.length_singleton] at hj hlen ⊢
          omega)).input =
          .chain (baseIdx + j) ((aeadTranscript ad res.1.toList)[j]'hj).1
            ((aeadTranscript ad res.1.toList)[j]'hj).2 := by
  simp only [shadowSymfrogEncrypt, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    Prod.mk.injEq] at hmem
  rcases hmem with ⟨⟨ks0, adSpecs⟩, had, ⟨ct, ctSpecs⟩, hct, ksTag, _, rfl, rfl⟩
  obtain ⟨hlen_ad, hget_ad⟩ := shadowAbsorbAD_specs baseIdx (splitPadBlocks ad) ks0 adSpecs had
  obtain ⟨hlen_ct, hget_ct⟩ := shadowEncryptStream_specs_aux pt.length (baseIdx + adSpecs.length)
    pt ks0 ct ctSpecs rfl hct
  have htoList : (FixedBytes.ofListExact ct.1 ct.2).toList = ct.1 :=
    FixedBytes.toList_ofListExact ct.1 ct.2
  have hlen_tot :
      ((RawCallSpec.mk (.init n) none :: adSpecs ++ ctSpecs ++
        [RawCallSpec.mk (.chain (baseIdx + adSpecs.length + ctSpecs.length) (zeroBytes 64) dsTAG)
          (some ksTag)]) : List RawCallSpec).length = symfrogPermCalls ad pt := by
    simp only [List.length_append, List.length_cons, List.length_nil, hlen_ad, hlen_ct,
      length_splitPadBlocks, ct.2, symfrogPermCalls_eq]
    omega
  refine ⟨hlen_tot, rfl, fun j hj ↦ ?_⟩
  dsimp only at hj ⊢
  simp only [htoList] at hj ⊢
  let nAd := (splitPadBlocks ad).length
  let nCt := (splitPadBlocks ct.1).length
  have hj_bound : j < nAd + nCt + 1 := by
    simp only [aeadTranscript_eq_append, List.length_append, List.length_map,
      List.length_singleton] at hj
    exact hj
  have hlen_specs :
      ((RawCallSpec.mk (.init n) none :: adSpecs ++ ctSpecs ++
        [RawCallSpec.mk (.chain (baseIdx + adSpecs.length + ctSpecs.length) (zeroBytes 64) dsTAG)
          (some ksTag)]) : List RawCallSpec).length = nAd + nCt + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hlen_ad, hlen_ct, nAd, nCt]
    omega
  by_cases hj1 : j < nAd
  · have h1 : (⟨.init n, none⟩ :: adSpecs ++ ctSpecs ++
        [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length) (zeroBytes 64) dsTAG,
          some ksTag⟩])[j + 1]'(by omega) = adSpecs[j]'(by omega) := by
      simp only [List.cons_append, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp only [List.length_append, hlen_ad, hlen_ct]; omega),
        List.getElem_append_left (by omega)]
    rw [h1, hget_ad j hj1]
    simp only [aeadTranscript_eq_append]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem_append_left (by simp only [List.length_map]; exact hj1), List.getElem_map]
  · by_cases hj2 : j < nAd + nCt
    · have h2 : (⟨.init n, none⟩ :: adSpecs ++ ctSpecs ++
          [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length) (zeroBytes 64) dsTAG,
            some ksTag⟩])[j + 1]'(by omega) = ctSpecs[j - nAd]'(by omega) := by
        simp only [List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp only [List.length_append, hlen_ad, hlen_ct]; omega),
          List.getElem_append_right (by omega)]
        simp only [hlen_ad, nAd]
      rw [h2, hget_ct (j - nAd) (by omega)]
      simp only [aeadTranscript_eq_append]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; exact hj2),
        List.getElem_append_right (by simp only [List.length_map]; omega), List.getElem_map]
      simp only [List.length_map, hlen_ad, nAd]
      congr 1
      omega
    · have hjeq : j = nAd + nCt := by omega
      subst hjeq
      have h3 : (⟨.init n, none⟩ :: adSpecs ++ ctSpecs ++
          [⟨.chain (baseIdx + adSpecs.length + ctSpecs.length) (zeroBytes 64) dsTAG,
            some ksTag⟩])[nAd + nCt + 1]'(by omega) =
          ⟨.chain (baseIdx + adSpecs.length + ctSpecs.length) (zeroBytes 64) dsTAG,
            some ksTag⟩ := by
        simp only [List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp only [List.length_append, hlen_ad, hlen_ct]; omega)]
        simp only [List.length_append, hlen_ad, hlen_ct, nAd, nCt, Nat.sub_self,
          List.getElem_cons_zero]
      rw [h3]
      simp only [aeadTranscript_eq_append]
      rw [List.getElem_append_right (by simp only [List.length_append, List.length_map]; omega)]
      simp only [List.length_append, List.length_map, hlen_ad, hlen_ct, nAd, nCt, Nat.sub_self,
        List.getElem_cons_zero, Nat.add_assoc]

/-- Decoupled ideal transcript oracle: answers `.perm` via `forgetfulAnswer` on `dirCache` and
fresh `.enc` via `shadowSymfrogEncrypt`. -/
@[expose] noncomputable def idealTranscriptOracle :
    (q : IdealAEADQuery) → StateT (List EncLogEntry × TranscriptState) PMF (IdealAEADSpec q)
  | .perm pq, (log, st) =>
    (forgetfulAnswer pq st.dirCache).map fun (ans, dirCache') ↦
      let d : DirectLogEntry := ⟨st.rawCalls.length, pq, PermQuery.toCacheEntry ⟨pq, ans⟩⟩
      (ans, (log, ⟨d :: st.directs, dirCache', st.rawCalls, st.encStarts⟩))
  | .enc n ad pt, (log, st) =>
    if n ∈ log.map Prod.fst then
      PMF.pure (none, (log, st))
    else
      (shadowSymfrogEncrypt st.rawCalls.length n ad pt).map fun (res, specs) ↦
        let entry : EncLogEntry := (n, ad, res.1.toList, res.2)
        (some res, (entry :: log,
          ⟨st.directs, st.dirCache, st.rawCalls ++ specs,
            (entry, st.rawCalls.length) :: st.encStarts⟩))

/-- `idealTranscriptOracle` response to a direct permutation query. -/
theorem idealTranscriptOracle_perm (pq : PermQuery State) (log : List EncLogEntry)
    (st : TranscriptState) :
    idealTranscriptOracle (.perm pq) (log, st) =
      (forgetfulAnswer pq st.dirCache).map fun (ans, dirCache') ↦
        let d : DirectLogEntry := ⟨st.rawCalls.length, pq, PermQuery.toCacheEntry ⟨pq, ans⟩⟩
        (ans, (log, ⟨d :: st.directs, dirCache', st.rawCalls, st.encStarts⟩)) := rfl

/-- `idealTranscriptOracle` response to an encryption query on a repeated nonce. -/
theorem idealTranscriptOracle_enc_of_mem (n : Nonce) (ad pt : List Byte)
    {log : List EncLogEntry} (st : TranscriptState) (h : n ∈ log.map Prod.fst) :
    idealTranscriptOracle (.enc n ad pt) (log, st) = PMF.pure (none, (log, st)) := by
  simp [idealTranscriptOracle, h]

/-- `idealTranscriptOracle` response to an encryption query on a fresh nonce. -/
theorem idealTranscriptOracle_enc_of_not_mem (n : Nonce) (ad pt : List Byte)
    {log : List EncLogEntry} (st : TranscriptState) (h : n ∉ log.map Prod.fst) :
    idealTranscriptOracle (.enc n ad pt) (log, st) =
      (shadowSymfrogEncrypt st.rawCalls.length n ad pt).map fun (res, specs) ↦
        let entry : EncLogEntry := (n, ad, res.1.toList, res.2)
        (some res, (entry :: log,
          ⟨st.directs, st.dirCache, st.rawCalls ++ specs,
            (entry, st.rawCalls.length) :: st.encStarts⟩)) := by
  simp [idealTranscriptOracle, h]

/-- Run a deterministic adversary `D` against `idealTranscriptOracle`. -/
@[expose] noncomputable def idealTranscriptRun {α : Type} (D : OracleComp IdealAEADSpec α) :
    PMF ((α × List EncLogEntry) × TranscriptState) :=
  (OracleComp.runWith idealTranscriptOracle D ([], emptyTranscriptState)).map
    fun (a, (log, st)) ↦ ((a, log), st)

/-- Expansion of `idealTranscriptRun`. -/
theorem idealTranscriptRun_eq_map {α : Type} (D : OracleComp IdealAEADSpec α) :
    idealTranscriptRun D =
      (OracleComp.runWith idealTranscriptOracle D ([], emptyTranscriptState)).map
        fun (a, (log, st)) ↦ ((a, log), st) := rfl

private theorem runWith_idealTranscriptOracle_map {α : Type} (D : OracleComp IdealAEADSpec α)
    (log : List EncLogEntry) (st : TranscriptState) :
    (OracleComp.runWith idealTranscriptOracle D (log, st)).map
        (fun (a, (log', st')) ↦ (a, (log', st'.dirCache))) =
      OracleComp.runWith idealForgetfulOracle D (log, st.dirCache) := by
  induction D generalizing log st with
  | pure a => simp [OracleComp.runWith]
  | liftBind qu cont ih =>
    have hbind : PFunctor.FreeM.liftBind qu cont = (OracleComp.query qu >>= cont) := rfl
    conv_lhs => rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
    conv_rhs => rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
    cases qu with
    | perm pq =>
      simp only [idealTranscriptOracle, idealForgetfulOracle_perm, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun (ans, c') ↦ ?_)
      exact ih ans log ⟨_, c', st.rawCalls, st.encStarts⟩
    | enc n ad pt =>
      by_cases hseen : n ∈ log.map Prod.fst
      · rw [idealTranscriptOracle_enc_of_mem _ _ _ _ hseen,
          idealForgetfulOracle_enc_of_mem _ _ _ _ hseen]
        simp only [PMF.pure_bind]
        exact ih none log st
      · rw [idealTranscriptOracle_enc_of_not_mem _ _ _ _ hseen,
          idealForgetfulOracle_enc_of_not_mem _ _ _ _ hseen]
        simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
        have hstep :
            (shadowSymfrogEncrypt st.rawCalls.length n ad pt).bind (fun r ↦
              (OracleComp.runWith idealTranscriptOracle (cont (some r.1))
                ((n, ad, r.1.1.toList, r.1.2) :: log,
                  ⟨st.directs, st.dirCache, st.rawCalls ++ r.2,
                    ((n, ad, r.1.1.toList, r.1.2), st.rawCalls.length) :: st.encStarts⟩)).map
                fun (a, (log', st')) ↦ (a, (log', st'.dirCache))) =
            (shadowSymfrogEncrypt st.rawCalls.length n ad pt).bind (fun r ↦
              OracleComp.runWith idealForgetfulOracle (cont (some r.1))
                ((n, ad, r.1.1.toList, r.1.2) :: log, st.dirCache)) := by
          refine congrArg (PMF.bind _) (funext fun r ↦ ?_)
          exact ih (some r.1) _ _
        rw [hstep, ← shadowSymfrogEncrypt_map_fst st.rawCalls.length n ad pt, PMF.bind_map]
        rfl

/-- Projecting `idealTranscriptRun D` onto `(α × List EncLogEntry)` recovers
`idealForgetfulDetRun D`. -/
theorem idealTranscriptRun_map_fst {α : Type} (D : OracleComp IdealAEADSpec α) :
    (idealTranscriptRun D).map Prod.fst = idealForgetfulDetRun D := by
  have h := congrArg (PMF.map fun (a, (log', _)) ↦ (a, log'))
    (runWith_idealTranscriptOracle_map D [] emptyTranscriptState)
  simpa only [idealTranscriptRun, idealForgetfulDetRun_eq, PMF.map_comp, Function.comp_def,
    emptyTranscriptState_dirCache] using h

/-! ### Structural invariants of `idealTranscriptRun` -/

/-- Structural invariant maintained by `idealTranscriptOracle` throughout execution of `D`. -/
structure TransStateInv (log : List EncLogEntry) (st : TranscriptState) : Prop where
  /-- Every chained internal call points strictly backwards. -/
  closed : CallsClosed st.rawCalls
  /-- Every logged direct query occurred at or before `st.rawCalls.length`. -/
  dirBounded : DirectsBounded st.directs st.rawCalls.length
  /-- `encStarts` tracks `log` 1-for-1. -/
  encStarts_log : st.encStarts.map Prod.fst = log
  /-- Every `Init` call is unobserved and its nonce is recorded in `log`. -/
  init_props : ∀ a (ha : a < st.rawCalls.length) n,
    (st.rawCalls[a]'ha).input = .init n →
    (st.rawCalls[a]'ha).observedOut = none ∧ n ∈ log.map Prod.fst
  /-- Distinct `Init` calls have distinct nonces. -/
  init_distinct : ∀ a b (ha : a < st.rawCalls.length) (hb : b < st.rawCalls.length),
    a ≠ b → ∀ n₁ n₂,
    (st.rawCalls[a]'ha).input = .init n₁ → (st.rawCalls[b]'hb).input = .init n₂ → n₁ ≠ n₂
  /-- During `D`, no two distinct chained calls share a predecessor. -/
  chain_pred_unique : ∀ a b (ha : a < st.rawCalls.length) (hb : b < st.rawCalls.length),
    a ≠ b → ∀ p blk₁ ds₁ blk₂ ds₂,
    (st.rawCalls[a]'ha).input = .chain p blk₁ ds₁ →
    (st.rawCalls[b]'hb).input = .chain p blk₂ ds₂ → False
  /-- Every recorded accepted encryption in `encStarts` sits at its exact contiguous slice in
  `st.rawCalls`. -/
  enc_slices : ∀ e ∈ st.encStarts,
    ∃ hlen : e.2 + symfrogPermCalls e.1.2.1 e.1.2.2.1 ≤ st.rawCalls.length,
      (st.rawCalls[e.2]'(by have := four_le_symfrogPermCalls e.1.2.1 e.1.2.2.1; omega)).input =
        .init e.1.1 ∧
      ∀ j (hj : j < (aeadTranscript e.1.2.1 e.1.2.2.1).length),
        (st.rawCalls[e.2 + j + 1]'(by simp only [symfrogPermCalls] at hlen; omega)).input =
          .chain (e.2 + j) ((aeadTranscript e.1.2.1 e.1.2.2.1)[j]'hj).1
            ((aeadTranscript e.1.2.1 e.1.2.2.1)[j]'hj).2
  /-- Whenever `st.rawCalls` is nonempty, call `0` is an `Init` call. -/
  head_init : ∀ hpos : 0 < st.rawCalls.length, ∃ n, (st.rawCalls[0]'hpos).input = .init n

/-- `TransStateInv` holds initially on `([], emptyTranscriptState)`. -/
theorem transStateInv_empty : TransStateInv [] emptyTranscriptState where
  closed _ hi _ _ _ _ := (Nat.not_lt_zero _ hi).elim
  dirBounded _ hd := (List.not_mem_nil hd).elim
  encStarts_log := rfl
  init_props _ ha _ _ := (Nat.not_lt_zero _ ha).elim
  init_distinct _ _ ha _ _ _ _ _ _ := (Nat.not_lt_zero _ ha).elim
  chain_pred_unique _ _ ha _ _ _ _ _ _ _ _ _ := (Nat.not_lt_zero _ ha).elim
  enc_slices _ he := (List.not_mem_nil he).elim
  head_init hpos := (Nat.not_lt_zero _ hpos).elim

/-- `TransStateInv` implies `ValidCallSchedule` on `toCallSchedule`. -/
theorem transStateInv_validCallSchedule {log : List EncLogEntry} {st : TranscriptState}
    (hinv : TransStateInv log st) :
    ValidCallSchedule (toCallSchedule st.rawCalls hinv.closed) where
  init_unobserved a n ha := by
    rw [toCallSchedule_observedOut]
    rw [toCallSchedule_input_eq_init_iff] at ha
    exact (hinv.init_props a.val a.isLt n ha).1
  init_nonce_distinct a b n₁ n₂ hab ha hb := by
    rw [toCallSchedule_input_eq_init_iff] at ha hb
    exact hinv.init_distinct a.val b.val a.isLt b.isLt (Fin.val_ne_of_ne hab) n₁ n₂ ha hb
  chain_same_pred_distinct a b p blk₁ ds₁ blk₂ ds₂ hab ha hb := by
    rw [toCallSchedule_input_eq_chain_iff] at ha hb
    exact (hinv.chain_pred_unique a.val b.val a.isLt b.isLt (Fin.val_ne_of_ne hab)
      p.val blk₁ ds₁ blk₂ ds₂ ha hb).elim

/-- `TransStateInv` is preserved when stepping an accepted encryption query. -/
theorem transStateInv_step_enc {log : List EncLogEntry} {st : TranscriptState}
    (hinv : TransStateInv log st) {n : Nonce} {ad pt : List Byte}
    (hfresh : n ∉ log.map Prod.fst) {res : FixedBytes pt.length × Tag} {specs : List RawCallSpec}
    (hmem : (res, specs) ∈ (shadowSymfrogEncrypt st.rawCalls.length n ad pt).support) :
    TransStateInv ((n, ad, res.1.toList, res.2) :: log)
      ⟨st.directs, st.dirCache, st.rawCalls ++ specs,
        ((n, ad, res.1.toList, res.2), st.rawCalls.length) :: st.encStarts⟩ := by
  obtain ⟨hlen, hspec0, hspec_rest⟩ := shadowSymfrogEncrypt_specs hmem
  have hlen_ct : res.1.toList.length = pt.length := FixedBytes.length_toList res.1
  have hlen_tr : (aeadTranscript ad res.1.toList).length = symfrogPermCalls ad pt - 1 := by
    simp only [symfrogPermCalls_eq_one_add_length, aeadTranscript_eq_append, List.length_append,
      List.length_map, length_splitPadBlocks, hlen_ct, List.length_singleton]
    omega
  have hfour : 4 ≤ symfrogPermCalls ad pt := four_le_symfrogPermCalls ad pt
  have hspec_at : ∀ k (hk : k < specs.length),
      (k = 0 ∧ specs[k]'hk = ⟨.init n, none⟩) ∨
        ∃ j, ∃ hj : j < (aeadTranscript ad res.1.toList).length,
          k = j + 1 ∧
          (specs[k]'hk).input = .chain (st.rawCalls.length + j)
            ((aeadTranscript ad res.1.toList)[j]'hj).1
            ((aeadTranscript ad res.1.toList)[j]'hj).2 := fun k hk ↦ by
    cases k with
    | zero => exact Or.inl ⟨rfl, hspec0⟩
    | succ j =>
      have hj : j < (aeadTranscript ad res.1.toList).length := by omega
      exact Or.inr ⟨j, hj, rfl, hspec_rest j hj⟩
  refine
    { closed := fun i hi p blk ds h ↦ ?_
      dirBounded := fun d hd ↦ (hinv.dirBounded d hd).trans (by simp)
      encStarts_log := by simp [hinv.encStarts_log]
      init_props := fun a ha n' h ↦ ?_
      init_distinct := fun a b ha hb hab n₁ n₂ h₁ h₂ ↦ ?_
      chain_pred_unique := fun a b ha hb hab p blk₁ ds₁ blk₂ ds₂ h₁ h₂ ↦ ?_
      enc_slices := fun e he ↦ ?_
      head_init := fun hpos ↦ ?_ }
  · by_cases hilt : i < st.rawCalls.length
    · rw [List.getElem_append_left hilt] at h
      exact hinv.closed i hilt p blk ds h
    · rw [List.getElem_append_right (by omega)] at h
      rcases hspec_at (i - st.rawCalls.length) (by simp at hi; omega) with
        ⟨hk0, hspec⟩ | ⟨j, _, hkj, hch⟩
      · rw [hspec] at h
        simp at h
      · rw [hch] at h
        injection h with hp _ _
        omega
  · by_cases halt : a < st.rawCalls.length
    · rw [List.getElem_append_left halt] at h ⊢
      obtain ⟨hobs, hmem_n⟩ := hinv.init_props a halt n' h
      exact ⟨hobs, List.mem_cons_of_mem _ hmem_n⟩
    · rw [List.getElem_append_right (by omega)] at h ⊢
      rcases hspec_at (a - st.rawCalls.length) (by simp at ha; omega) with
        ⟨_, hspec⟩ | ⟨j, _, _, hch⟩
      · rw [hspec] at h ⊢
        simp only [RawInputSpec.init.injEq] at h
        subst h
        exact ⟨rfl, List.mem_cons_self⟩
      · rw [hch] at h
        simp at h
  · by_cases halt : a < st.rawCalls.length <;> by_cases hblt : b < st.rawCalls.length
    · rw [List.getElem_append_left halt] at h₁
      rw [List.getElem_append_left hblt] at h₂
      exact hinv.init_distinct a b halt hblt hab n₁ n₂ h₁ h₂
    · rw [List.getElem_append_left halt] at h₁
      rw [List.getElem_append_right (by omega)] at h₂
      rcases hspec_at (b - st.rawCalls.length) (by simp at hb; omega) with
        ⟨_, hspec⟩ | ⟨_, _, _, hch⟩
      · rw [hspec] at h₂
        simp only [RawInputSpec.init.injEq] at h₂
        subst h₂
        intro heq
        subst heq
        exact hfresh (hinv.init_props a halt n₁ h₁).2
      · rw [hch] at h₂; simp at h₂
    · rw [List.getElem_append_right (by omega)] at h₁
      rw [List.getElem_append_left hblt] at h₂
      rcases hspec_at (a - st.rawCalls.length) (by simp at ha; omega) with
        ⟨_, hspec⟩ | ⟨_, _, _, hch⟩
      · rw [hspec] at h₁
        simp only [RawInputSpec.init.injEq] at h₁
        subst h₁
        intro heq
        exact hfresh (heq ▸ (hinv.init_props b hblt n₂ h₂).2)
      · rw [hch] at h₁; simp at h₁
    · rw [List.getElem_append_right (by omega)] at h₁ h₂
      rcases hspec_at (a - st.rawCalls.length) (by simp at ha; omega) with
        ⟨ha0, _⟩ | ⟨_, _, _, hch⟩
      · rcases hspec_at (b - st.rawCalls.length) (by simp at hb; omega) with
          ⟨hb0, _⟩ | ⟨_, _, _, hch⟩
        · exact (hab (by omega)).elim
        · rw [hch] at h₂; simp at h₂
      · rw [hch] at h₁; simp at h₁
  · by_cases halt : a < st.rawCalls.length <;> by_cases hblt : b < st.rawCalls.length
    · rw [List.getElem_append_left halt] at h₁
      rw [List.getElem_append_left hblt] at h₂
      exact hinv.chain_pred_unique a b halt hblt hab p blk₁ ds₁ blk₂ ds₂ h₁ h₂
    · rw [List.getElem_append_left halt] at h₁
      rw [List.getElem_append_right (by omega)] at h₂
      have hp1 : p < a := hinv.closed a halt p blk₁ ds₁ h₁
      rcases hspec_at (b - st.rawCalls.length) (by simp at hb; omega) with
        ⟨_, hspec⟩ | ⟨j, _, _, hch⟩
      · rw [hspec] at h₂; simp at h₂
      · rw [hch] at h₂
        injection h₂ with hp2 _ _
        omega
    · rw [List.getElem_append_right (by omega)] at h₁
      rw [List.getElem_append_left hblt] at h₂
      have hp2 : p < b := hinv.closed b hblt p blk₂ ds₂ h₂
      rcases hspec_at (a - st.rawCalls.length) (by simp at ha; omega) with
        ⟨_, hspec⟩ | ⟨j, _, _, hch⟩
      · rw [hspec] at h₁; simp at h₁
      · rw [hch] at h₁
        injection h₁ with hp1 _ _
        omega
    · rw [List.getElem_append_right (by omega)] at h₁ h₂
      rcases hspec_at (a - st.rawCalls.length) (by simp at ha; omega) with
        ⟨_, hspec⟩ | ⟨j₁, _, hj1, hch1⟩
      · rw [hspec] at h₁; simp at h₁
      · rcases hspec_at (b - st.rawCalls.length) (by simp at hb; omega) with
          ⟨_, hspec⟩ | ⟨j₂, _, hj2, hch2⟩
        · rw [hspec] at h₂; simp at h₂
        · rw [hch1] at h₁
          rw [hch2] at h₂
          injection h₁ with hp1 _ _
          injection h₂ with hp2 _ _
          exact hab (by omega)
  · simp only [List.mem_cons] at he
    rcases he with rfl | he_old
    · have hcalls_eq : symfrogPermCalls ad res.1.toList = symfrogPermCalls ad pt := by
        simp [symfrogPermCalls_eq, hlen_ct]
      refine ⟨by simp [hlen, hcalls_eq], ?_, fun j hj ↦ ?_⟩
      · rw [List.getElem_append_right le_rfl]
        simp [hspec0]
      · rw [List.getElem_append_right (by omega)]
        have hsub : st.rawCalls.length + j + 1 - st.rawCalls.length = j + 1 := by omega
        simp only [hsub]
        exact hspec_rest j hj
    · obtain ⟨hlen_e, hinit_e, hslice_e⟩ := hinv.enc_slices e he_old
      refine ⟨hlen_e.trans (by simp), ?_, fun j hj ↦ ?_⟩
      · rw [List.getElem_append_left (by have := four_le_symfrogPermCalls e.1.2.1 e.1.2.2.1; omega)]
        exact hinit_e
      · rw [List.getElem_append_left
          (by simp only [symfrogPermCalls_eq_one_add_length] at hlen_e; omega)]
        exact hslice_e j hj
  · by_cases h0 : 0 < st.rawCalls.length
    · rw [List.getElem_append_left h0]
      exact hinv.head_init h0
    · have hemp : st.rawCalls.length = 0 := by omega
      rw [List.getElem_append_right (by omega)]
      exact ⟨n, by simp [hemp, hspec0]⟩

private theorem mem_support_runWith_idealTranscriptOracle_inv {α : Type}
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : OracleComp.IsCostBounded aeadPermCost D q)
    {log log' : List EncLogEntry} {st st' : TranscriptState} {a : α}
    (hinv : TransStateInv log st)
    (hmem : (a, (log', st')) ∈ (OracleComp.runWith idealTranscriptOracle D (log, st)).support) :
    TransStateInv log' st' ∧
      st'.directs.length + st'.rawCalls.length ≤ st.directs.length + st.rawCalls.length + q := by
  induction D generalizing q log st with
  | pure b =>
    rw [show PFunctor.FreeM.pure b = pure b from rfl, OracleComp.runWith_pure] at hmem
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, rfl⟩
    exact ⟨hinv, by omega⟩
  | liftBind qu cont ih =>
    rw [OracleComp.IsCostBounded.liftBind_iff] at hcost
    rcases hcost with ⟨hle, hcont⟩
    have hbind : PFunctor.FreeM.liftBind qu cont = (OracleComp.query qu >>= cont) := rfl
    rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨ans, log₁, st₁⟩, hstep, hrest⟩
    cases qu with
    | perm pq =>
      simp only [idealTranscriptOracle, PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
      rcases hstep with ⟨⟨ans', c'⟩, _, rfl, rfl, rfl⟩
      have hinv₁ : TransStateInv log ⟨⟨st.rawCalls.length, pq,
          PermQuery.toCacheEntry ⟨pq, ans'⟩⟩ :: st.directs, c', st.rawCalls, st.encStarts⟩ :=
        { closed := hinv.closed
          dirBounded := fun d hd ↦ by
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd'
            · exact le_rfl
            · exact hinv.dirBounded d hd'
          encStarts_log := hinv.encStarts_log
          init_props := hinv.init_props
          init_distinct := hinv.init_distinct
          chain_pred_unique := hinv.chain_pred_unique
          enc_slices := hinv.enc_slices
          head_init := hinv.head_init }
      obtain ⟨hinv', hq'⟩ := ih ans' (hcont ans') hinv₁ hrest
      simp only [aeadPermCost_perm, List.length_cons] at hle hq' ⊢
      exact ⟨hinv', by omega⟩
    | enc n ad pt =>
      simp only [idealTranscriptOracle] at hstep
      split_ifs at hstep with hseen
      · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        obtain ⟨hinv', hq'⟩ := ih none (hcont none) hinv hrest
        exact ⟨hinv', by omega⟩
      · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
        rcases hstep with ⟨⟨res, specs⟩, hsh, rfl, rfl, rfl⟩
        have hinv₁ := transStateInv_step_enc hinv hseen hsh
        obtain ⟨hlen, _, _⟩ := shadowSymfrogEncrypt_specs hsh
        obtain ⟨hinv', hq'⟩ := ih (some res) (hcont (some res)) hinv₁ hrest
        simp only [aeadPermCost_enc, List.length_append, hlen] at hle hq' ⊢
        exact ⟨hinv', by omega⟩

/-- Every supported output of `idealTranscriptRun D` satisfies `TransStateInv` and the budget bound
`directs.length + rawCalls.length ≤ q`. -/
theorem mem_support_idealTranscriptRun_inv {α : Type} {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : OracleComp.IsCostBounded aeadPermCost D q)
    {res : α × List EncLogEntry} {st : TranscriptState}
    (hmem : (res, st) ∈ (idealTranscriptRun D).support) :
    TransStateInv res.2 st ∧ st.directs.length + st.rawCalls.length ≤ q := by
  simp only [idealTranscriptRun, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨⟨a, log', st'⟩, hrun, rfl, rfl⟩
  have ⟨hinv, hle⟩ := mem_support_runWith_idealTranscriptOracle_inv hcost transStateInv_empty hrun
  exact ⟨hinv, by simpa [emptyTranscriptState] using hle⟩


/-- Every supported execution of `idealTranscriptOracle` preserves `st.directs` (monotonically),
appends to `st.rawCalls`, and preserves `TransStateInv`. -/
theorem runWith_idealTranscriptOracle_extends {α : Type} (D : OracleComp IdealAEADSpec α)
    {log log' : List EncLogEntry} {st st' : TranscriptState} {a : α}
    (hinv : TransStateInv log st)
    (hmem : (a, (log', st')) ∈ (OracleComp.runWith idealTranscriptOracle D (log, st)).support) :
    (∀ d ∈ st.directs, d ∈ st'.directs) ∧
      (∃ extraSpecs, st'.rawCalls = st.rawCalls ++ extraSpecs) ∧
      TransStateInv log' st' := by
  induction D generalizing log st with
  | pure b =>
    rw [show PFunctor.FreeM.pure b = pure b from rfl, OracleComp.runWith_pure] at hmem
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, rfl⟩
    exact ⟨fun _ hd ↦ hd, ⟨[], by simp⟩, hinv⟩
  | liftBind qu cont ih =>
    have hbind : PFunctor.FreeM.liftBind qu cont = (OracleComp.query qu >>= cont) := rfl
    rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨ans, log₁, st₁⟩, hstep, hrest⟩
    cases qu with
    | perm pq =>
      simp only [idealTranscriptOracle, PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
      rcases hstep with ⟨⟨ans', c'⟩, _, rfl, rfl, rfl⟩
      have hinv₁ : TransStateInv log ⟨⟨st.rawCalls.length, pq,
          PermQuery.toCacheEntry ⟨pq, ans'⟩⟩ :: st.directs, c', st.rawCalls, st.encStarts⟩ :=
        { closed := hinv.closed
          dirBounded := fun d hd ↦ by
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd'
            · exact le_rfl
            · exact hinv.dirBounded d hd'
          encStarts_log := hinv.encStarts_log
          init_props := hinv.init_props
          init_distinct := hinv.init_distinct
          chain_pred_unique := hinv.chain_pred_unique
          enc_slices := hinv.enc_slices
          head_init := hinv.head_init }
      obtain ⟨hdir', ⟨extra, hraw'⟩, hinv'⟩ := ih ans' hinv₁ hrest
      exact ⟨fun d hd ↦ hdir' d (List.mem_cons_of_mem _ hd), ⟨extra, hraw'⟩, hinv'⟩
    | enc n ad pt =>
      simp only [idealTranscriptOracle] at hstep
      split_ifs at hstep with hseen
      · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        exact ih none hinv hrest
      · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
        rcases hstep with ⟨⟨res, specs⟩, hsh, rfl, rfl, rfl⟩
        have hinv₁ := transStateInv_step_enc hinv hseen hsh
        obtain ⟨hdir', ⟨extra, hraw'⟩, hinv'⟩ := ih (some res) hinv₁ hrest
        exact ⟨hdir', ⟨specs ++ extra, by simpa [List.append_assoc] using hraw'⟩, hinv'⟩

/-- `HasRawCollision` is preserved along any supported extension `(directs ⊆ directs',
raws' = raws ++ extraSpecs, vals' = vals ++ extraVals)`. -/
theorem hasRawCollision_of_extends (iv : IV) (k : Key)
    {directs directs' : List DirectLogEntry} {raws extraSpecs : List RawCallSpec}
    {vals extraVals : List State}
    (hclosed : CallsClosed raws) (hlen : vals.length = raws.length)
    (hdir : ∀ d ∈ directs, d ∈ directs')
    (h : HasRawCollision iv k directs raws vals) :
    HasRawCollision iv k directs' (raws ++ extraSpecs) (vals ++ extraVals) := by
  have h1 := hasRawCollision_append_raw iv k directs raws extraSpecs vals extraVals hclosed hlen h
  rcases h1 with ⟨d, hd, a, ha, hpair⟩ | h2
  · exact Or.inl ⟨d, hdir d hd, a, ha, hpair⟩
  · exact Or.inr h2

/-- Appending a supported `shadowAbsorbAD` call list preserves `CallsClosed`. -/
theorem callsClosed_append_shadowAbsorbAD {raws adSpecs : List RawCallSpec} {prevIdx : ℕ}
    {blks : List Rate} {ks0 : Rate} (hclosed : CallsClosed raws)
    (hprev : raws.length = prevIdx + 1)
    (hmem : (ks0, adSpecs) ∈ (shadowAbsorbAD prevIdx blks).support) :
    CallsClosed (raws ++ adSpecs) := by
  obtain ⟨hlen, hget⟩ := shadowAbsorbAD_specs prevIdx blks ks0 adSpecs hmem
  intro i hi p blk ds h
  by_cases hilt : i < raws.length
  · rw [List.getElem_append_left hilt] at h
    exact hclosed i hilt p blk ds h
  · rw [List.getElem_append_right (by omega)] at h
    have hj : i - raws.length < blks.length := by simp at hi; omega
    rw [hget (i - raws.length) hj] at h
    injection h with hp _ _
    omega

/-- Appending a supported `shadowEncryptStream` call list preserves `CallsClosed`. -/
theorem callsClosed_append_shadowEncryptStream {raws ctSpecs : List RawCallSpec} {prevIdx : ℕ}
    {pt : List Byte} {ks0 : Rate} {ct : { l : List Byte // l.length = pt.length }}
    (hclosed : CallsClosed raws) (hprev : raws.length = prevIdx + 1)
    (hmem : (ct, ctSpecs) ∈ (shadowEncryptStream prevIdx pt ks0).support) :
    CallsClosed (raws ++ ctSpecs) := by
  obtain ⟨hlen, hget⟩ := shadowEncryptStream_specs_aux pt.length prevIdx pt ks0 ct ctSpecs rfl hmem
  intro i hi p blk ds h
  by_cases hilt : i < raws.length
  · rw [List.getElem_append_left hilt] at h
    exact hclosed i hilt p blk ds h
  · rw [List.getElem_append_right (by omega)] at h
    have hj : i - raws.length < (splitPadBlocks ct.1).length := by simp at hi; omega
    rw [hget (i - raws.length) hj] at h
    injection h with hp _ _
    omega

end Papers.arxiv_2602_17900
