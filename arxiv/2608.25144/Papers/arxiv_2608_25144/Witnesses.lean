module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Diikun, "CA-less Mutual Co-Signing
   of Documents over a Unidirectional Visual Channel with Transported Hardware Attestation",
   arXiv:2608.25144, https://arxiv.org/abs/2608.25144. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25144.AnchorBinding
public import Papers.arxiv_2608_25144.Inseparability
public import Papers.arxiv_2608_25144.Provenance
public import Papers.arxiv_2608_25144.TamperEvidence
import CslibFrontier.Crypto.Primitives.ByteString

/-!
# Concrete Non-Degenerate Joint Non-Vacuity Witnesses

This module constructs concrete, non-degenerate, intended-domain instances of all protocol
structures and predicates (`FieldSchema`, `FieldVector`, `Admissible`, `CompositeRecord`,
`ColonFreeBytes`, `Signature.Scheme`, `AttestationScheme`, `CoSignedRecord`, and adversaries)
and proves unconditional joint non-vacuity theorems instantiating every headline result of
`arXiv:2608.25144`:

* Lemma 1 (`lemma1_encoding_injectivity`), Remark 2 (`encodeTLV_injective`), and Appendix B
  (`encodeCompositeRecord_injective`) on multi-slot mixed `.simple`/`.compound` schemas and
  31/39-field composite records.
* Two-turn protocol completeness (`vrfyStar_honest`) and `msgB_injective` with 32-byte digests
  and public keys serialized in `B64(X):B64(Y)` form containing `:`.
* Theorem 1 (`theorem1_anchor_binding_escaped`, `theorem1_anchor_binding_tlv`).
* Theorem 2 (`theorem2_inseparability`) and Remark 3 (`remark3_chaining_load_bearing`).
* Proposition 1 (`proposition1_provenance`).
* Theorem 3 (`theorem3_tamper_evidence_escaped`) and Remark 5
  (`remark5_composite_finalHash_binding`).
-/

public section

namespace Papers.arxiv_2608_25144

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Non-degenerate 32-byte hash, multi-key signature, and hardware attestation instances -/

/-- A concrete, non-constant 32-byte digest function mapping byte strings to `FixedBytes 32`
(recording length mod 256, byte sum mod 256, weighted sum mod 256, and the first 29 bytes). -/
private def witnessHash32 (bs : List Byte) : FixedBytes 32 :=
  fun i =>
    if i.val = 0 then ⟨bs.length % 256, Nat.mod_lt _ (by decide)⟩
    else if i.val = 1 then
      bs.foldl (fun acc b => ⟨(acc.val + b.val) % 256, Nat.mod_lt _ (by decide)⟩)
        ⟨0, by decide⟩
    else if i.val = 2 then
      bs.foldl (fun acc b => ⟨(acc.val + 3 * b.val + 1) % 256, Nat.mod_lt _ (by decide)⟩)
        ⟨0, by decide⟩
    else bs.getD (i.val - 3) ⟨0, by decide⟩

/-- Concrete ASCII version prefix `"v2"` (`0x76 0x32`, matching Section 5.2). -/
private def witnessVer : List Byte := [⟨118, by decide⟩, ⟨50, by decide⟩]

/-- Concrete colon-free document identifier `"doc-01"`. -/
private def witnessDocId : ColonFreeBytes :=
  ⟨[⟨100, by decide⟩, ⟨111, by decide⟩, ⟨99, by decide⟩,
    ⟨45, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩], by decide⟩

/-- First initiator public key `"X1:Y1"` in Section 7's `B64(X):B64(Y)` format (contains `:`). -/
private def witnessPkA1 : List Byte :=
  [⟨88, by decide⟩, ⟨49, by decide⟩, colonByte, ⟨89, by decide⟩, ⟨49, by decide⟩]

/-- Second distinct initiator public key `"X2:Y2"` in `B64(X):B64(Y)` format (contains `:`). -/
private def witnessPkA2 : List Byte :=
  [⟨88, by decide⟩, ⟨50, by decide⟩, colonByte, ⟨89, by decide⟩, ⟨50, by decide⟩]

/-- First responder public key `"B0:Y0"` in `B64(X):B64(Y)` format (contains `:`). -/
private def witnessPkB0 : List Byte :=
  [⟨66, by decide⟩, ⟨48, by decide⟩, colonByte, ⟨89, by decide⟩, ⟨48, by decide⟩]

/-- Second distinct responder public key `"B1:Y1"` in `B64(X):B64(Y)` format (contains `:`). -/
private def witnessPkB1 : List Byte :=
  [⟨66, by decide⟩, ⟨49, by decide⟩, colonByte, ⟨89, by decide⟩, ⟨49, by decide⟩]

/-- Concrete non-degenerate signature scheme on `PK = SK = Msg = Sig = List Byte` whose key
generator samples uniformly from two distinct `B64(X):B64(Y)` keys (`witnessPkB0`, `witnessPkB1`)
and produces colon-free hex-encoded signatures. -/
private def witnessSigScheme :
    Signature.Scheme (List Byte) (List Byte) (List Byte) (List Byte) where
  keyGen := do
    let b ← ProbComp.unifFin 2
    if b.val = 0 then return (witnessPkB0, witnessPkB0)
    else return (witnessPkB1, witnessPkB1)
  sign sk msg := pure (hexEncode (sk ++ msg))
  verify pk msg sig := decide (sig = hexEncode (pk ++ msg))

private theorem witnessSigScheme_correct : witnessSigScheme.Correct := by
  intro ⟨pk, sk⟩ hkeys msg sig hsig
  simp only [witnessSigScheme, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hsig
  obtain ⟨b, -, hb⟩ := hkeys
  subst hsig
  split_ifs at hb with h0
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    simp [witnessSigScheme]
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    simp [witnessSigScheme]

/-- Concrete 32-byte hardware attestation scheme generating uniformly from two distinct hardware
keys (`witnessPkA1`, `witnessPkA2`) and binding `(pk, cdh)` into a hex-encoded attestation token. -/
private def witnessAttScheme : AttestationScheme 32 (List Byte) (List Byte) where
  genKey := do
    let b ← ProbComp.unifFin 2
    if b.val = 0 then return witnessPkA1 else return witnessPkA2
  genAttest pk cdh := pure (hexEncode (pk ++ cdh.toList))
  verifyRaw pk cdh tok := decide (tok = hexEncode (pk ++ cdh.toList))

/-- Helper prepending `n` identical admissible simple fields onto a schema suffix. -/
private def mkSimplePrefix : (n : ℕ) → List Byte → {s : FieldSchema} → FieldVector s →
    FieldVector (List.replicate n .simple ++ s)
  | 0, _, _, tail => tail
  | n + 1, val, _, tail => .consSimple val (mkSimplePrefix n val tail)

private theorem admissible_mkSimplePrefix (n : ℕ) {val : List Byte} (hval : rsByte ∉ val)
    {s : FieldSchema} {tail : FieldVector s} (htail : Admissible tail) :
    Admissible (mkSimplePrefix n val tail) := by
  induction n with
  | zero => exact htail
  | succ k ih => exact Admissible.consSimple hval ih

/-! ### Joint non-vacuity witnesses for all main results -/

/-- Joint non-vacuity witness for **Lemma 1 (`lem:inj`)** and **Remark 2 (`rem:domain`)**:
a mixed multi-slot schema `[.simple, .simple, .compound]` admits distinct admissible document
vectors that round-trip via `decodeEscaped`, produce distinct `encodeEscaped` byte strings, and
likewise separate unconditionally under `encodeTLV`. -/
theorem witness_lemma1_and_tlv :
    ∃ (schema : FieldSchema) (v₁ v₂ : FieldVector schema) (l₁ l₂ : List (List Byte)),
      schema = [.simple, .simple, .compound] ∧
      Admissible v₁ ∧ Admissible v₂ ∧ v₁ ≠ v₂ ∧
      decodeEscaped schema (encodeEscaped v₁) = some v₁ ∧
      encodeEscaped v₁ ≠ encodeEscaped v₂ ∧
      l₁ ≠ l₂ ∧ encodeTLV l₁ ≠ encodeTLV l₂ := by
  let schema : FieldSchema := [.simple, .simple, .compound]
  let docBytes : List Byte := [⟨68, by decide⟩, ⟨49, by decide⟩]
  let titleBytes : List Byte := [⟨76, by decide⟩, ⟨101, by decide⟩, ⟨97, by decide⟩]
  let aliceBytes : List Byte := [⟨65, by decide⟩, ⟨108, by decide⟩]
  let bobBytes : List Byte := [⟨66, by decide⟩, ⟨111, by decide⟩]
  let role1 : List Byte := [⟨84, by decide⟩, ⟨49, by decide⟩]
  let role2 : List Byte := [⟨76, by decide⟩, ⟨50, by decide⟩]
  let v₁ : FieldVector schema :=
    .consSimple docBytes (.consSimple titleBytes (.consCompound aliceBytes role1 .nil))
  let v₂ : FieldVector schema :=
    .consSimple docBytes (.consSimple titleBytes (.consCompound aliceBytes role2 .nil))
  let l₁ : List (List Byte) := [docBytes, aliceBytes]
  let l₂ : List (List Byte) := [docBytes, bobBytes]
  have hv₁ : Admissible v₁ :=
    Admissible.consSimple (by decide)
      (Admissible.consSimple (by decide)
        (Admissible.consCompound (by decide) (by decide) (by decide) (by decide) Admissible.nil))
  have hv₂ : Admissible v₂ :=
    Admissible.consSimple (by decide)
      (Admissible.consSimple (by decide)
        (Admissible.consCompound (by decide) (by decide) (by decide) (by decide) Admissible.nil))
  have hne : v₁ ≠ v₂ := by
    intro h
    injection h with _ _ h1
    injection h1 with _ _ h2
    injection h2 with _ _ hb _
    exact absurd hb (by decide)
  have hlne : l₁ ≠ l₂ := by decide
  exact ⟨schema, v₁, v₂, l₁, l₂, rfl, hv₁, hv₂, hne,
    decodeEscaped_encodeEscaped v₁ hv₁,
    lemma1_encoding_injectivity hv₁ hv₂ hne,
    hlne, fun heq => hlne (encodeTLV_injective heq)⟩

/-- Joint non-vacuity witness for **Section 5.2–5.3 and Section 6 (`vrfyStar_honest`)**:
there exist a 32-byte digest function `H`, version bytes `ver`, a correct multi-key signature
scheme `S`, and an honest two-turn co-signed record `R` whose `pk_A` contains `:` (matching
`B64(X):B64(Y)` in Section 7), with `pk_A ≠ pk_B`, `m_A ≠ m_B`, and `vrfyStar = true`. -/
theorem witness_honest_cosign_completeness :
    ∃ (H : List Byte → FixedBytes 32) (ver : List Byte)
      (S : Signature.Scheme (List Byte) (List Byte) (List Byte) (List Byte))
      (R : CoSignedRecord (List Byte) (List Byte) (List Byte)),
      S.Correct ∧
      colonByte ∈ R.pkA ∧
      R.pkA ≠ R.pkB ∧
      msgA R.id (anchor1Raw H ver R.content) ≠
        msgB id hexEncode R.id
          (anchor2 H ver id (anchor1Raw H ver R.content) R.idB)
          R.pkA R.sigA ∧
      vrfyStar H ver id id hexEncode S R = true := by
  let content : List Byte := [⟨67, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩]
  let idB : List Byte := [⟨66, by decide⟩, ⟨111, by decide⟩, ⟨98, by decide⟩]
  let h1 := anchor1Raw witnessHash32 witnessVer content
  let mA := msgA witnessDocId h1
  let sigA := hexEncode (witnessPkB1 ++ mA)
  let h2 := anchor2 witnessHash32 witnessVer id h1 idB
  let mB := msgB id hexEncode witnessDocId h2 witnessPkB1 sigA
  let sigB := hexEncode (witnessPkB0 ++ mB)
  let R : CoSignedRecord (List Byte) (List Byte) (List Byte) :=
    ⟨witnessDocId, content, idB, witnessPkB1, sigA, witnessPkB0, sigB⟩
  have hkeyA : (witnessPkB1, witnessPkB1) ∈ (ProbComp.eval witnessSigScheme.keyGen).support := by
    simp only [witnessSigScheme, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨⟨1, by decide⟩, ?_, ?_⟩
    · simp [ProbComp.eval_unifFin]
    · simp [ProbComp.eval_pure]
  have hkeyB : (witnessPkB0, witnessPkB0) ∈ (ProbComp.eval witnessSigScheme.keyGen).support := by
    simp only [witnessSigScheme, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · simp [ProbComp.eval_unifFin]
    · simp [ProbComp.eval_pure]
  refine ⟨witnessHash32, witnessVer, witnessSigScheme, R,
    witnessSigScheme_correct, by decide, by decide,
    msgA_ne_msgB id hexEncode R.id R.id _ _ R.pkA R.sigA, ?_⟩
  exact vrfyStar_honest witnessHash32 witnessVer id id hexEncode witnessSigScheme_correct
    hkeyA hkeyB witnessDocId content idB
    (by simp [witnessSigScheme, sigA, mA, h1, ProbComp.eval_pure])
    (by simp [witnessSigScheme, sigB, mB, h2, h1, ProbComp.eval_pure])

/-- Joint non-vacuity witness for **Theorem 1 (`thm:bind`)**: instantiates both
`theorem1_anchor_binding_escaped` (Lemma 1 schema) and `theorem1_anchor_binding_tlv` (Remark 2)
with 32-byte digests and non-trivial multi-slot document vectors. -/
theorem witness_theorem1_anchor_binding :
    ∃ (H : List Byte → FixedBytes 32) (ver : List Byte)
      (schemaC schemaB : FieldSchema)
      (advEsc : ProbComp (BindOutput 32 (FieldVector schemaC) (FieldVector schemaB)))
      (advTLV : ProbComp (BindOutput 32 (List (List Byte)) (List (List Byte)))),
      schemaC = [.simple, .compound] ∧
      schemaB = [.simple, .simple] ∧
      advBind H ver encodeEscaped admissibleBool encodeEscaped admissibleBool advEsc ≤
        (byteCollisionExperiment H
          (bindToCR ver encodeEscaped encodeEscaped advEsc)).succProbability ∧
      advBind H ver encodeTLV (fun _ => true) encodeTLV (fun _ => true) advTLV ≤
        (byteCollisionExperiment H
          (bindToCR ver encodeTLV encodeTLV advTLV)).succProbability := by
  let schemaC : FieldSchema := [.simple, .compound]
  let schemaB : FieldSchema := [.simple, .simple]
  let t1 : List Byte := [⟨84, by decide⟩, ⟨49, by decide⟩]
  let t2 : List Byte := [⟨84, by decide⟩, ⟨50, by decide⟩]
  let aBytes : List Byte := [⟨65, by decide⟩]
  let rBytes : List Byte := [⟨82, by decide⟩]
  let c₁ : FieldVector schemaC := .consSimple t1 (.consCompound aBytes rBytes .nil)
  let c₂ : FieldVector schemaC := .consSimple t2 (.consCompound aBytes rBytes .nil)
  let advEsc : ProbComp (BindOutput 32 (FieldVector schemaC) (FieldVector schemaB)) :=
    pure (.stage1 c₁ c₂)
  let advTLV : ProbComp (BindOutput 32 (List (List Byte)) (List (List Byte))) :=
    pure (.stage1 [t1] [t2])
  exact ⟨witnessHash32, witnessVer, schemaC, schemaB, advEsc, advTLV, rfl, rfl,
    theorem1_anchor_binding_escaped witnessHash32 witnessVer schemaC schemaB advEsc,
    theorem1_anchor_binding_tlv witnessHash32 witnessVer advTLV⟩

/-- Joint non-vacuity witness for **Theorem 2 (`thm:insep`)** and **Remark 3 (`rem:chain`)**:
there exist a 32-byte digest function, a correct multi-key signature scheme whose public keys
contain `:` (`B64(X):B64(Y)` format), an injective colon-free signature serialization `encSig`,
and an inseparability adversary satisfying all hypotheses of `theorem2_inseparability`, together
with a 1-query re-pasting attack achieving advantage `1` when chaining is dropped
(`remark3_chaining_load_bearing`). -/
theorem witness_theorem2_inseparability_and_remark3 :
    ∃ (H : List Byte → FixedBytes 32) (ver : List Byte)
      (S : Signature.Scheme (List Byte) (List Byte) (List Byte) (List Byte))
      (A : InsepAdversary (List Byte) (List Byte) (List Byte))
      (pkA₁ pkA₂ : List Byte),
      S.Correct ∧
      colonByte ∈ pkA₁ ∧
      colonByte ∈ pkA₂ ∧
      pkA₁ ≠ pkA₂ ∧
      advInsep H ver id id hexEncode S A ≤
        (S.eufCmaExperiment (insepToEufCma H ver id id hexEncode S A)).succProbability ∧
      (∃ A_attack : InsepAdversary (List Byte) (List Byte) (List Byte),
        (∀ pkB, (A_attack pkB).IsQueryBounded 1) ∧
        (insepExperimentNoChain H ver id S A_attack).succProbability = 1) := by
  let content : List Byte := [⟨78, by decide⟩, ⟨68, by decide⟩, ⟨65, by decide⟩]
  let idB : List Byte := [⟨66, by decide⟩, ⟨111, by decide⟩, ⟨98, by decide⟩]
  let h1 := anchor1Raw witnessHash32 witnessVer content
  let mA := msgA witnessDocId h1
  let sigA₁ := hexEncode (witnessPkA1 ++ mA)
  let sigA₂ := hexEncode (witnessPkA2 ++ mA)
  let A : InsepAdversary (List Byte) (List Byte) (List Byte) := fun pkB =>
    pure ⟨witnessDocId, content, idB, witnessPkA1, sigA₁, pkB, []⟩
  have hne : (witnessPkA1, sigA₁) ≠ (witnessPkA2, sigA₂) := by
    intro h
    exact absurd (Prod.mk.inj h).1 (by decide)
  exact ⟨witnessHash32, witnessVer, witnessSigScheme, A, witnessPkA1, witnessPkA2,
    witnessSigScheme_correct, by decide, by decide, by decide,
    theorem2_inseparability witnessHash32 witnessVer id id hexEncode
      Function.injective_id hexEncode_injective colonByte_not_mem_hexEncode
      witnessSigScheme A,
    remark3_chaining_load_bearing witnessHash32 witnessVer id witnessSigScheme_correct
      witnessDocId content idB witnessPkA1 witnessPkA2 sigA₁ sigA₂
      (by simp [witnessSigScheme, sigA₁, mA, h1])
      (by simp [witnessSigScheme, sigA₂, mA, h1])
      hne⟩

/-- Joint non-vacuity witness for **Proposition 1 (`prop:prov`)**: there exist a 32-byte digest
function, a non-degenerate hardware attestation scheme generating uniformly from two distinct keys,
a verified honest attestation (`attVer = true`), and a 3-query provenance adversary instantiating
`proposition1_provenance`. -/
theorem witness_proposition1_provenance :
    ∃ (H : List Byte → FixedBytes 32)
      (Att : AttestationScheme 32 (List Byte) (List Byte))
      (pk c tok : List Byte)
      (A : ProvAdversary (List Byte) (List Byte)),
      attVer H id Att pk c tok = true ∧
      advProv H id Att A ≤
        advAttSound Att (provToAttSound H id A) +
        (byteCollisionExperiment H (provToCR H id Att A)).succProbability := by
  let c : List Byte := [⟨99, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩]
  let cdh := clientDataHash witnessHash32 c witnessPkA1
  let tok := hexEncode (witnessPkA1 ++ cdh.toList)
  let A : ProbOracleComp (ProvSpec (List Byte) (List Byte))
      (List Byte × List Byte × List Byte) := do
    let pk ← ProbOracleComp.query (spec := ProvSpec (List Byte) (List Byte)) ProvOp.genKey
    let _ ← ProbOracleComp.query (spec := ProvSpec (List Byte) (List Byte))
      (ProvOp.issueChallenge c)
    let otok ← ProbOracleComp.query (spec := ProvSpec (List Byte) (List Byte))
      (ProvOp.attest pk c)
    return (pk, c, otok.getD [])
  exact ⟨witnessHash32, witnessAttScheme, witnessPkA1, c, tok, A,
    (attVer_eq_true_iff ..).mpr (by simp [witnessAttScheme, tok, cdh]),
    proposition1_provenance witnessHash32 id Function.injective_id witnessAttScheme A⟩

/-- Joint non-vacuity witness for **Theorem 3 (`thm:tamper`)** and **Remark 5 (`rem:cover`)**:
instantiates `theorem3_tamper_evidence_escaped` on a multi-slot schema and constructs concrete
admissible 31-field (single-signed) and 39-field (mutually co-signed) `CompositeRecord`s
witnessing `encodeCompositeRecord_injective` and `remark5_composite_finalHash_binding`. -/
theorem witness_theorem3_tamper_evidence_and_remark5 :
    ∃ (H : List Byte → FixedBytes 32) (ver : List Byte)
      (schema : FieldSchema)
      (S : Signature.Scheme (List Byte) (List Byte) (List Byte) (List Byte))
      (A : TamperAdversary (FieldVector schema) (List Byte) (List Byte))
      (rSingle rMutual : CompositeRecord),
      schema = [.simple, .compound] ∧
      rSingle.Admissible ∧ rMutual.Admissible ∧
      rSingle ≠ rMutual ∧
      encodeCompositeRecord rSingle ≠ encodeCompositeRecord rMutual ∧
      advTamper H ver encodeEscaped admissibleBool S A ≤
        (S.eufCmaExperiment
          (tamperToEufCma H ver encodeEscaped admissibleBool A)).succProbability +
        (byteCollisionExperiment H
          (tamperToCR H ver encodeEscaped admissibleBool S A)).succProbability ∧
      (compositeBindingExperiment H (pure (rSingle, rMutual))).succProbability ≤
        (byteCollisionExperiment H
          ((fun p => (encodeCompositeRecord p.1, encodeCompositeRecord p.2)) <$>
            pure (rSingle, rMutual))).succProbability := by
  let schema : FieldSchema := [.simple, .compound]
  let origBody : List Byte := [⟨79, by decide⟩, ⟨49, by decide⟩]
  let tampBody : List Byte := [⟨84, by decide⟩, ⟨50, by decide⟩]
  let alice : List Byte := [⟨65, by decide⟩]
  let bob : List Byte := [⟨66, by decide⟩]
  let role : List Byte := [⟨83, by decide⟩]
  let c₁ : FieldVector schema := .consSimple origBody (.consCompound alice role .nil)
  let c₂ : FieldVector schema := .consSimple tampBody (.consCompound alice role .nil)
  let A : TamperAdversary (FieldVector schema) (List Byte) (List Byte) := fun _ => do
    let σ ← ProbOracleComp.query (spec := fun _ : TamperQuery (FieldVector schema) => List Byte)
      ⟨witnessDocId, c₁⟩
    return ⟨witnessDocId, c₂, σ⟩
  let profTail : FieldVector [.compound, .compound] :=
    .consCompound alice role (.consCompound bob role .nil)
  let rSingle : CompositeRecord :=
    .single (mkSimplePrefix 29 origBody profTail)
  let rMutual : CompositeRecord :=
    .cosigned (mkSimplePrefix 37 tampBody profTail)
  have hprof : Admissible profTail :=
    Admissible.consCompound (by decide) (by decide) (by decide) (by decide)
      (Admissible.consCompound (by decide) (by decide) (by decide) (by decide) Admissible.nil)
  have hrSingle : rSingle.Admissible :=
    admissible_mkSimplePrefix 29 (by decide) hprof
  have hrMutual : rMutual.Admissible :=
    admissible_mkSimplePrefix 37 (by decide) hprof
  have hne : rSingle ≠ rMutual := by
    intro h
    dsimp only [rSingle, rMutual] at h
    cases h
  exact ⟨witnessHash32, witnessVer, schema, witnessSigScheme, A, rSingle, rMutual,
    rfl, hrSingle, hrMutual, hne,
    fun heq => hne (encodeCompositeRecord_injective hrSingle hrMutual heq),
    theorem3_tamper_evidence_escaped witnessHash32 witnessVer schema witnessSigScheme A,
    remark5_composite_finalHash_binding witnessHash32 (pure (rSingle, rMutual))⟩

end Papers.arxiv_2608_25144
