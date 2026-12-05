module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, "Git Hash Chain
   Malleability", arXiv:2607.02820, https://arxiv.org/abs/2607.02820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2607_02820.Defs
public import Papers.arxiv_2607_02820.ECDSA
public import Papers.arxiv_2607_02820.OpenPGP
public import Papers.arxiv_2607_02820.SMIME

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Hash Chain Malleability, Commit DAG Cascade, Table 1 Synthesis, Impact, and Mitigations

This module formalizes Sections 4–7 and Table 1 of Jacob Ginesin, *"Git Hash Chain
Malleability"* (`arXiv:2607.02820`, `main.tex:164-325`):

* **Table 1 & Section 4 (`main.tex:164-191`)**: Unified local-vs-forge verdict matrix across
  ECDSA, RSA, EdDSA, and S/MIME, persistent hash-keyed verification record duplication, and
  refutation of Git's hash-uniqueness invariant.
* **Section 5 & Section 6 (`main.tex:192-313`)**: Arbitrary finite Git commit DAGs (`CommitDAG`),
  graph-consistent descendant rewriting, the hash-chain malleability cascade theorem, limits on
  propagation through signed history (preserving validity iff no strict descendant is signed,
  and invalidating signed descendants), hash-only blocklist bypass, full-SHA and Nix-style
  content-hash pinning integrity, and release-immutability alias creation.
* **Section 7 (`main.tex:314-325`)**: Downstream canonicalize-before-hash mitigation restoring
  unique content addressing.

## Main definitions

* `Papers.arxiv_2607_02820.VerificationRecordStore`: hash-keyed persistent forge verification
  record store (`main.tex:188`).
* `Papers.arxiv_2607_02820.DAGNodeTemplate` and `CommitDAG`: topologically indexed arbitrary
  Git commit DAG supporting merge commits and graph-consistent descendant rewriting
  (`main.tex:125, 308`).
* `Papers.arxiv_2607_02820.dagCommit`, `dagHash`, `malleateDAGNode`: recursive commit
  materialization and node-level malleation with automatic descendant rewriting.
* `Papers.arxiv_2607_02820.IsDescendant` and `IsStrictDescendant`: directed reachability in a
  `CommitDAG`.
* `Papers.arxiv_2607_02820.hexSha256`: newline-free ASCII hex-encoded SHA-256 commit hash
  built directly on `Cslib.Crypto.SHA2.sha256Bytes`.
* `Papers.arxiv_2607_02820.canonicalPayloadHash`: downstream mitigation keying on the signed
  payload rather than raw signature bytes (`main.tex:320`).

## Main results

* `forge_record_duplication` and `refute_hash_uniqueness_invariant`: refutation of Git's
  hash-uniqueness invariant and duplication of persistent forge `"Verified"` records
  (`main.tex:64-69, 109, 188-190`).
* `table1_all_schemes_malleable`: unified synthesis across ECDSA, RSA, EdDSA, and S/MIME
  reproducing Table 1's exact local/forge verdicts (`main.tex:164-183`).
* `malleateDAG_nonDescendant_unchanged` and `malleateDAG_cascade`: malleating node `k` leaves
  all non-descendants untouched and cascades distinct commit hashes through every descendant of
  `k` (`main.tex:70, 115, 308`).
* `most_recent_signed_rewrite_valid` and `downstream_signed_invalidated`: exact characterization
  of propagation through signed history (`main.tex:206-213, 222`).
* `hash_blocklist_bypass`, `finite_hash_blocklist_bypass`, `full_sha_pin_integrity`,
  `content_hash_pin_integrity`, and `canonicalPayloadHash_invariant`: impact and mitigation
  theorems (`main.tex:215-320`).
-/

public section

namespace Papers.arxiv_2607_02820

open Cslib.Crypto

/-! ### Hex-encoded SHA-256 commit hashes (`main.tex:136`) -/

/-- Lowercase ASCII hex digit for a 4-bit nibble `n < 16`. -/
def hexNibbleByte (n : ℕ) : Byte :=
  if n % 16 < 10 then ⟨48 + n % 16, by omega⟩
  else ⟨87 + n % 16, by omega⟩

/-- Lowercase ASCII hexadecimal encoding of a byte list (2 ASCII hex bytes per input byte). -/
def hexEncodeBytes (bs : List Byte) : List Byte :=
  bs.flatMap fun b => [hexNibbleByte (b.val / 16), hexNibbleByte (b.val % 16)]

/-- Lowercase ASCII hex-encoded SHA-256 hash built directly on `Cslib.Crypto.SHA2.sha256Bytes`
(matching Git's SHA-256 object IDs; `main.tex:136`). -/
def hexSha256 (bs : List Byte) : List Byte :=
  hexEncodeBytes (SHA2.sha256Bytes bs)

private theorem hexNibbleByte_ne_lf (n : ℕ) : hexNibbleByte n ≠ lfByte := by
  intro h
  have hv := congrArg Fin.val h
  rw [lfByte_val] at hv
  unfold hexNibbleByte at hv
  split_ifs at hv <;> simp at hv <;> omega

/-- Hex-encoded byte strings never contain a newline byte `0x0A`, so they are always valid
Git `parent` header values. -/
theorem lfByte_not_mem_hexEncodeBytes (bs : List Byte) : lfByte ∉ hexEncodeBytes bs := by
  intro hmem
  simp only [hexEncodeBytes, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hmem
  rcases hmem with ⟨_, _, h | h⟩
  · exact hexNibbleByte_ne_lf _ h.symm
  · exact hexNibbleByte_ne_lf _ h.symm

/-- `hexSha256` digests never contain newline bytes. -/
theorem lfByte_not_mem_hexSha256 (bs : List Byte) : lfByte ∉ hexSha256 bs :=
  lfByte_not_mem_hexEncodeBytes _

/-! ### Persistent Forge Verification Records & Table 1 Synthesis (§4, `main.tex:164-191`) -/

/-- Persistent hash-keyed forge verification record store (`main.tex:188`), recording the set
of commit hashes durably marked `"Verified"`. -/
@[ext]
structure VerificationRecordStore (Digest : Type*) where
  /-- Set of commit hashes durably marked `"Verified"`. -/
  verified : Set Digest

/-- Empty verification record store. -/
def VerificationRecordStore.empty (Digest : Type*) : VerificationRecordStore Digest where
  verified := ∅

/-- Persist a `"Verified"` record keyed on `commitHash H c` if `forgeVerify` accepts `c`
(`main.tex:188`). -/
def VerificationRecordStore.ingest {PK Digest : Type*}
    (H : List Byte → Digest)
    (forgeVerify : PK → List Byte → List Byte → Bool)
    (pk : PK) (c : GitCommit)
    (store : VerificationRecordStore Digest) : VerificationRecordStore Digest where
  verified :=
    {d | d ∈ store.verified ∨
      (d = commitHash H c ∧
        match c.gpgsig with
        | none => False
        | some σ => forgeVerify pk (serializePayload c.payload) σ = true)}

/-- **Forge Persistent Verification Record Duplication (`main.tex:188-190`)**: ingesting a
validly signed commit `c` and its forge-accepted malleated twin `c' = c.withSig σ'` produces
two distinct `"Verified"` keys `h₁ ≠ h₂` in the persistent record store for identical logical
commit content (`tree`, `parents`, `author`, `committer`, `message`). -/
theorem forge_record_duplication {PK Digest : Type*}
    (H : List Byte → Digest)
    (forgeVerify : PK → List Byte → List Byte → Bool)
    (pk : PK) (p : CommitPayload) (σ σ' : List Byte)
    (hvalid : forgeVerify pk (serializePayload p) σ = true)
    (hvalid' : forgeVerify pk (serializePayload p) σ' = true)
    (hne : σ' ≠ σ)
    (hnc : NoCollisionAt H
      (serializeGitObject (GitCommit.signed p σ'))
      (serializeGitObject (GitCommit.signed p σ))) :
    let c := GitCommit.signed p σ
    let c' := GitCommit.signed p σ'
    let store := (VerificationRecordStore.empty Digest).ingest H forgeVerify pk c
      |>.ingest H forgeVerify pk c'
    c'.payload = c.payload ∧
      commitHash H c' ≠ commitHash H c ∧
      commitHash H c ∈ store.verified ∧
      commitHash H c' ∈ store.verified := by
  have hser : serializeGitObject (GitCommit.signed p σ') ≠
      serializeGitObject (GitCommit.signed p σ) :=
    fun h => hne (serializeGitObject_signed_inj_sig h)
  refine ⟨by simp only [GitCommit.signed_payload], commitHash_ne_of_noCollisionAt hnc hser, ?_, ?_⟩
  · left; right
    exact ⟨rfl, by simp only [GitCommit.signed_gpgsig, GitCommit.signed_payload]; exact hvalid⟩
  · right
    exact ⟨rfl, by simp only [GitCommit.signed_gpgsig, GitCommit.signed_payload]; exact hvalid'⟩

/-- **Refutation of Git's Hash-Uniqueness Invariant (`main.tex:64-69, 109, 190`)**: the claim
that any two forge-verified signed commits sharing the same logical payload must share the same
commit hash is false whenever a distinct valid signature encoding exists and `H` does not
collide on the pair. -/
theorem refute_hash_uniqueness_invariant {PK Digest : Type*}
    (H : List Byte → Digest)
    (forgeVerify : PK → List Byte → List Byte → Bool)
    (pk : PK) (p : CommitPayload) (σ σ' : List Byte)
    (hvalid : forgeVerify pk (serializePayload p) σ = true)
    (hvalid' : forgeVerify pk (serializePayload p) σ' = true)
    (hne : σ' ≠ σ)
    (hnc : NoCollisionAt H
      (serializeGitObject (GitCommit.signed p σ'))
      (serializeGitObject (GitCommit.signed p σ))) :
    ¬ (∀ c₁ c₂ : GitCommit, ∀ s₁ s₂ : List Byte,
        c₁.gpgsig = some s₁ → c₂.gpgsig = some s₂ →
        c₁.payload = c₂.payload →
        forgeVerify pk (serializePayload c₁.payload) s₁ = true →
        forgeVerify pk (serializePayload c₂.payload) s₂ = true →
        commitHash H c₁ = commitHash H c₂) := by
  intro hinv
  have hdup := forge_record_duplication H forgeVerify pk p σ σ' hvalid hvalid' hne hnc
  have heq := hinv (GitCommit.signed p σ') (GitCommit.signed p σ) σ' σ
    (GitCommit.signed_gpgsig _ _) (GitCommit.signed_gpgsig _ _)
    (by simp only [GitCommit.signed_payload])
    (by simpa only [GitCommit.signed_payload] using hvalid')
    (by simpa only [GitCommit.signed_payload] using hvalid)
  exact hdup.2.1 heq

/-- Local `Fact (Nat.Prime 17)` witness for the concrete Table 1 ECDSA row (never global). -/
local instance instFactPrime17HashChain : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Local `Fact (Nat.Prime 19)` witness for the concrete Table 1 ECDSA row (never global). -/
local instance instFactPrime19HashChain : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- **Table 1 Unified Synthesis (`main.tex:164-183`)**: concrete end-to-end verification of all
four rows of Table 1 — ECDSA (mathematical `s ↦ n - s`: local accept, forge accept), RSA
(structural unhashed subpacket: local accept, forge accept), EdDSA (structural unhashed
subpacket: local accept, forge accept), and S/MIME (encoding BER/DER length: local reject,
forge accept) — each preserving commit payload and yielding strictly distinct serialized Git
objects. -/
theorem table1_all_schemes_malleable :
    let p : CommitPayload := {
      tree := asciiBytes "4b825dc642cb6eb9a060e54bf8d69288fbee4904"
      parents := []
      author := asciiBytes "Alice <alice@example.org> 1767225600 +0000"
      committer := asciiBytes "Alice <alice@example.org> 1767225600 +0000"
      message := asciiBytes "Initial commit\n"
    }
    -- Row 1: ECDSA (mathematical s ↦ n - s) — local accept, forge accept
    (∃ (sig sig' : ECDSASignature 19),
      let Q := (2 : ZMod 19).val • witnessG
      ecdsaVerify witnessCurve witnessG Q 5 sig = true ∧
      ecdsaVerify witnessCurve witnessG Q 5 sig' = true ∧
      serializeGitObject (GitCommit.signed p (encodeECDSAMPISig sig')) ≠
        serializeGitObject (GitCommit.signed p (encodeECDSAMPISig sig))) ∧
    -- Row 2: RSA (structural unhashed subpacket) — local accept, forge accept
    (∃ (pkt pkt' : OpenPGPV4SigPacket) (verify : Unit → List Byte → List Byte → Bool),
      pkt.pubKeyAlg = openPGPAlgRSA ∧
      openPGPBytesVerify verify (fun _ => false) () (serializePayload p)
        (serializeV4Packet pkt) = true ∧
      openPGPBytesVerify verify (fun _ => false) () (serializePayload p)
        (serializeV4Packet pkt') = true ∧
      serializeGitObject (GitCommit.signed p (serializeV4Packet pkt')) ≠
        serializeGitObject (GitCommit.signed p (serializeV4Packet pkt))) ∧
    -- Row 3: EdDSA (structural unhashed subpacket) — local accept, forge accept
    (∃ (pkt pkt' : OpenPGPV4SigPacket) (verify : Unit → List Byte → List Byte → Bool),
      pkt.pubKeyAlg = openPGPAlgEdDSA ∧
      openPGPBytesVerify verify (fun _ => false) () (serializePayload p)
        (serializeV4Packet pkt) = true ∧
      openPGPBytesVerify verify (fun _ => false) () (serializePayload p)
        (serializeV4Packet pkt') = true ∧
      serializeGitObject (GitCommit.signed p (serializeV4Packet pkt')) ≠
        serializeGitObject (GitCommit.signed p (serializeV4Packet pkt))) ∧
    -- Row 4: S/MIME (encoding DER/BER length) — local reject, forge accept
    (∃ (origSig malSig : List Byte) (verify : Unit → List Byte → ASN1Value → Bool),
      smimeLocalVerify verify () (serializePayload p) origSig = true ∧
      smimeForgeVerify verify () (serializePayload p) origSig = true ∧
      smimeLocalVerify verify () (serializePayload p) malSig = false ∧
      smimeForgeVerify verify () (serializePayload p) malSig = true ∧
      serializeGitObject (GitCommit.signed p malSig) ≠
        serializeGitObject (GitCommit.signed p origSig)) := by
  intro p
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Row 1: ECDSA
    have hw := ecdsa_concrete_witness
    refine ⟨⟨3, 17⟩, malleateECDSA ⟨3, 17⟩, hw.1, hw.2.1, ?_⟩
    intro heq
    exact hw.2.2.2.1 (serializeGitObject_signed_inj_sig heq)
  · -- Row 2: RSA (OpenPGP structural)
    have hrsa := witnessRSAPacket_malleable_for_payload (serializePayload p)
    refine ⟨witnessRSAPacket, appendUnhashedSubpacket witnessRSAPacket [⟨1, by decide⟩],
      fun _ msg sig =>
        decide (msg = v4SignedInput (serializePayload p) witnessRSAPacket ∧
          sig = witnessRSAPacket.sigMaterial),
      hrsa.1, hrsa.2.1, hrsa.2.2.1, ?_⟩
    intro heq
    exact hrsa.2.2.2 (serializeGitObject_signed_inj_sig heq)
  · -- Row 3: EdDSA (OpenPGP structural)
    have hed := witnessEdDSAPacket_malleable_for_payload (serializePayload p)
    refine ⟨witnessEdDSAPacket, appendUnhashedSubpacket witnessEdDSAPacket [⟨1, by decide⟩],
      fun _ msg sig =>
        decide (msg = v4SignedInput (serializePayload p) witnessEdDSAPacket ∧
          sig = witnessEdDSAPacket.sigMaterial),
      hed.1, hed.2.1, hed.2.2.1, ?_⟩
    intro heq
    exact hed.2.2.2 (serializeGitObject_signed_inj_sig heq)
  · -- Row 4: S/MIME (encoding DER/BER)
    have hsm := smime_concrete_witness
    let before := [ASN1Value.primitive asn1OctetStringTag [⟨0x01, by decide⟩, ⟨0x02, by decide⟩]]
    let after := [ASN1Value.primitive asn1OctetStringTag (List.replicate 64 ⟨0x99, by decide⟩)]
    let origSig := encodeDER witnessCMSEnvelope
    let malSig := malleateCMSInterior before witnessCMSInterior after 1
    let cmsV : Unit → List Byte → ASN1Value → Bool := fun _ msg env =>
      decide (msg = serializePayload p ∧ env = witnessCMSEnvelope)
    refine ⟨origSig, malSig, cmsV, ?_, ?_, ?_, ?_, ?_⟩
    · rw [smimeLocalVerify_of_decodeDER_some cmsV () (serializePayload p) origSig hsm.1]
      simp [cmsV]
    · rw [smimeForgeVerify_of_decodeBER_some cmsV () (serializePayload p) origSig hsm.2.1]
      simp [cmsV]
    · exact smimeLocalVerify_of_decodeDER_none cmsV () (serializePayload p) malSig hsm.2.2.1
    · rw [smimeForgeVerify_of_decodeBER_some cmsV () (serializePayload p) malSig hsm.2.2.2.1]
      simp [cmsV]
    · intro heq
      exact hsm.2.2.2.2 (serializeGitObject_signed_inj_sig heq)

/-! ### Arbitrary Git Commit DAGs and Graph-Consistent Rewriting (§5–§6, `main.tex:125, 206-227,
  308`) -/

/-- Template for commit node `i` in a topologically ordered Git commit DAG: all parents have
indices strictly smaller than `i`, guaranteeing acyclicity and well-defined recursive hashing
for arbitrary commit graphs including merge commits (`main.tex:125, 308`). -/
@[ext]
structure DAGNodeTemplate (i : ℕ) where
  /-- Tree object identifier bytes (newline-free). -/
  tree : List Byte
  /-- Ordered parent indices strictly preceding node `i` in topological order. -/
  parentIndices : List (Fin i)
  /-- Author header line bytes (newline-free). -/
  author : List Byte
  /-- Committer header line bytes (newline-free). -/
  committer : List Byte
  /-- Commit message bytes. -/
  message : List Byte
  /-- Optional embedded `gpgsig` signature bytes. -/
  gpgsig : Option (List Byte)
  deriving DecidableEq

/-- A finite Git commit DAG of `m` commits in topological order. -/
abbrev CommitDAG (m : ℕ) := (i : Fin m) → DAGNodeTemplate i.val

/-- Header well-formedness of a `CommitDAG`: every node's `tree`, `author`, and `committer`
header lines are newline-free. -/
def CommitDAG.WellFormed {m : ℕ} (dag : CommitDAG m) : Prop :=
  ∀ i : Fin m, lfByte ∉ (dag i).tree ∧ lfByte ∉ (dag i).author ∧ lfByte ∉ (dag i).committer

/-- Materialize the `GitCommit` at node `i` of `dag` by recursively substituting each parent
index `j < i` with its computed commit hash under `H`. -/
def dagCommit {m : ℕ} (H : List Byte → List Byte) (dag : CommitDAG m) (i : Fin m) : GitCommit :=
  let node := dag i
  { payload := {
      tree := node.tree
      parents := node.parentIndices.map fun j =>
        commitHash H (dagCommit H dag ⟨j.val, lt_trans j.isLt i.isLt⟩)
      author := node.author
      committer := node.committer
      message := node.message
    }
    gpgsig := node.gpgsig }
termination_by i.val

/-- The Git object hash of commit node `i` in `dag` under hash function `H`. -/
def dagHash {m : ℕ} (H : List Byte → List Byte) (dag : CommitDAG m) (i : Fin m) : List Byte :=
  commitHash H (dagCommit H dag i)

/-- Graph-consistent malleation of commit node `k` in `dag` (`main.tex:125, 308`): replaces
node `k`'s `gpgsig` with `some σ'` while preserving every tree, parent edge, author, committer,
message, and every other node's signature; materializing `dagCommit` automatically rewrites
all descendant parent pointers. -/
def malleateDAGNode {m : ℕ} (dag : CommitDAG m) (k : Fin m) (σ' : List Byte) : CommitDAG m :=
  fun i => if h : i = k then h ▸ { dag k with gpgsig := some σ' } else dag i

/-- Directed reachability in a commit DAG: `IsDescendant dag k u` holds iff `u = k` or `u` has
a parent reachable from `k`. -/
inductive IsDescendant {m : ℕ} (dag : CommitDAG m) (k : Fin m) : Fin m → Prop where
  /-- Every commit is a (reflexive) descendant of itself. -/
  | self : IsDescendant dag k k
  /-- If `u` is a descendant of `k` and `u` is a parent of `v`, then `v` is a descendant of `k`. -/
  | step {u v : Fin m} (hu : IsDescendant dag k u)
      (hpar : ∃ j ∈ (dag v).parentIndices, j.val = u.val) : IsDescendant dag k v

/-- Strict descendant relation (`u` is reachable from `k` and `u ≠ k`). -/
def IsStrictDescendant {m : ℕ} (dag : CommitDAG m) (k u : Fin m) : Prop :=
  IsDescendant dag k u ∧ u ≠ k

private theorem dagCommit_eq {m : ℕ} (H : List Byte → List Byte) (dag : CommitDAG m) (i : Fin m) :
    dagCommit H dag i =
      { payload := {
          tree := (dag i).tree
          parents := (dag i).parentIndices.map fun j =>
            dagHash H dag ⟨j.val, lt_trans j.isLt i.isLt⟩
          author := (dag i).author
          committer := (dag i).committer
          message := (dag i).message
        }
        gpgsig := (dag i).gpgsig } := by
  rw [dagCommit]
  rfl

/-- Every materialized commit in a well-formed `CommitDAG` is header-well-formed whenever `H`
outputs newline-free digests (such as `hexSha256`). -/
theorem dagCommit_wellFormed {m : ℕ} (H : List Byte → List Byte)
    (hHlf : ∀ bs, lfByte ∉ H bs) {dag : CommitDAG m} (hwf : dag.WellFormed) (i : Fin m) :
    (dagCommit H dag i).WellFormed := by
  rw [dagCommit_eq]
  rcases hwf i with ⟨htr, hau, hcm⟩
  refine (GitCommit.wellFormed_iff _).mpr (CommitPayload.wellFormed_mk htr ?_ hau hcm)
  intro par hpar
  simp only [List.mem_map] at hpar
  rcases hpar with ⟨j, _, rfl⟩
  rw [dagHash, commitHash_eq]
  exact hHlf _

/-- Graph-consistent DAG malleation preserves well-formedness. -/
theorem malleateDAGNode_wellFormed {m : ℕ} {dag : CommitDAG m} (hwf : dag.WellFormed)
    (k : Fin m) (σ' : List Byte) :
    (malleateDAGNode dag k σ').WellFormed := by
  intro i
  simp only [malleateDAGNode]
  split_ifs with h
  · subst h; exact hwf i
  · exact hwf i

/-- **Content preservation across the entire rewritten DAG (`main.tex:198-199, 308`)**:
malleating node `k` leaves the `tree`, `author`, `committer`, and `message` of every commit in
the DAG completely unchanged. -/
theorem malleateDAG_preserves_content {m : ℕ} (H : List Byte → List Byte)
    (dag : CommitDAG m) (k : Fin m) (σ' : List Byte) (i : Fin m) :
    (dagCommit H (malleateDAGNode dag k σ') i).payload.tree = (dagCommit H dag i).payload.tree ∧
      (dagCommit H (malleateDAGNode dag k σ') i).payload.author =
        (dagCommit H dag i).payload.author ∧
      (dagCommit H (malleateDAGNode dag k σ') i).payload.committer =
        (dagCommit H dag i).payload.committer ∧
      (dagCommit H (malleateDAGNode dag k σ') i).payload.message =
        (dagCommit H dag i).payload.message := by
  rw [dagCommit_eq, dagCommit_eq]
  simp only [malleateDAGNode]
  split_ifs with h
  · subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Non-descendants remain untouched (`main.tex:206-225`)**: every commit `i` that is not a
descendant of `k` (including all ancestors of `k`) has identical materialized commit object and
identical hash in the rewritten DAG. -/
theorem malleateDAG_nonDescendant_unchanged {m : ℕ} (H : List Byte → List Byte)
    (dag : CommitDAG m) (k : Fin m) (σ' : List Byte) :
    ∀ i : Fin m, ¬ IsDescendant dag k i →
      dagCommit H (malleateDAGNode dag k σ') i = dagCommit H dag i ∧
        dagHash H (malleateDAGNode dag k σ') i = dagHash H dag i := by
  intro i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    intro hnot
    have hne : i ≠ k := fun h => hnot (h ▸ IsDescendant.self)
    have hparents : (dag i).parentIndices.map
        (fun j => dagHash H (malleateDAGNode dag k σ') ⟨j.val, lt_trans j.isLt i.isLt⟩) =
      (dag i).parentIndices.map
        (fun j => dagHash H dag ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
      apply List.map_congr_left
      intro j hj
      have hjNot : ¬ IsDescendant dag k ⟨j.val, lt_trans j.isLt i.isLt⟩ := by
        intro hjDesc
        exact hnot (IsDescendant.step hjDesc ⟨j, hj, rfl⟩)
      exact (ih j.val (hi ▸ j.isLt) ⟨j.val, lt_trans j.isLt i.isLt⟩ rfl hjNot).2
    have hcomm : dagCommit H (malleateDAGNode dag k σ') i = dagCommit H dag i := by
      rw [dagCommit_eq, dagCommit_eq]
      simp only [malleateDAGNode, hne, ↓reduceDIte]
      rw [hparents]
    exact ⟨hcomm, congrArg (commitHash H) hcomm⟩

/-- Node `k`'s own signed payload is strictly unchanged by malleating `k` (since all parents of
`k` have strictly smaller topological index and therefore are non-descendants of `k`). -/
theorem malleateDAG_target_payload_eq {m : ℕ} (H : List Byte → List Byte)
    (dag : CommitDAG m) (k : Fin m) (σ' : List Byte) :
    (dagCommit H (malleateDAGNode dag k σ') k).payload = (dagCommit H dag k).payload := by
  have hdesc_ge : ∀ {u : Fin m}, IsDescendant dag k u → k.val ≤ u.val := by
    intro u hu
    induction hu with
    | self => exact le_refl _
    | step _ hpar ihu =>
      rcases hpar with ⟨j, _, hj⟩
      have : j.val < _ := j.isLt
      omega
  rw [dagCommit_eq, dagCommit_eq]
  simp only [malleateDAGNode, ↓reduceDIte]
  congr 1
  apply List.map_congr_left
  intro j _
  have hjNot : ¬ IsDescendant dag k ⟨j.val, lt_trans j.isLt k.isLt⟩ := by
    intro hdesc
    have hle := hdesc_ge hdesc
    dsimp only at hle
    have hlt : j.val < k.val := j.isLt
    omega
  exact (malleateDAG_nonDescendant_unchanged H dag k σ' _ hjNot).2

/-- **Hash Chain Malleability Cascade Theorem (`main.tex:70, 115, 209-210, 308`)**:
malleating commit `k` (`some σ' ≠ (dag k).gpgsig`) in a well-formed commit DAG under a
newline-free, collision-free hash function `H` strictly alters the commit object and commit
hash of `k` and of **every** reachable descendant `u` of `k`. -/
theorem malleateDAG_cascade {m : ℕ} (H : List Byte → List Byte)
    (hHlf : ∀ bs, lfByte ∉ H bs)
    (hHinj : Function.Injective H)
    {dag : CommitDAG m} (hwf : dag.WellFormed)
    (k : Fin m) (σ' : List Byte) (hne : some σ' ≠ (dag k).gpgsig) :
    ∀ u : Fin m, IsDescendant dag k u →
      dagCommit H (malleateDAGNode dag k σ') u ≠ dagCommit H dag u ∧
        dagHash H (malleateDAGNode dag k σ') u ≠ dagHash H dag u := by
  intro u
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    intro hdesc
    have hcomm_ne : dagCommit H (malleateDAGNode dag k σ') u ≠ dagCommit H dag u := by
      cases hdesc with
      | self =>
        intro heq
        have hsig := congrArg GitCommit.gpgsig heq
        rw [dagCommit_eq, dagCommit_eq] at hsig
        simp only [malleateDAGNode, ↓reduceDIte] at hsig
        exact hne hsig
      | @step p _ hp hpar =>
        rcases hpar with ⟨j, hjmem, hjeq⟩
        have hne_u : u ≠ k := by
          intro huk
          subst huk
          have hdesc_ge : ∀ {w : Fin m}, IsDescendant dag u w → u.val ≤ w.val := by
            intro w hw
            induction hw with
            | self => exact le_refl _
            | step _ hp' ihw =>
              rcases hp' with ⟨j', _, hj'⟩
              have := j'.isLt
              omega
          have hle := hdesc_ge hp
          have hlt := j.isLt
          omega
        have hp_fin : (⟨j.val, lt_trans j.isLt u.isLt⟩ : Fin m) = p := Fin.ext hjeq
        have hp_hash_ne :
            dagHash H (malleateDAGNode dag k σ') ⟨j.val, lt_trans j.isLt u.isLt⟩ ≠
              dagHash H dag ⟨j.val, lt_trans j.isLt u.isLt⟩ := by
          rw [hp_fin]
          exact (ih p.val (hu ▸ hjeq ▸ j.isLt) p rfl hp).2
        intro heq
        have hpars := congrArg (fun c => c.payload.parents) heq
        rw [dagCommit_eq, dagCommit_eq] at hpars
        simp only [malleateDAGNode, hne_u, ↓reduceDIte] at hpars
        -- Compare the two mapped parent lists at index of `j`.
        have hmem_idx : ∀ {f g : Fin u.val → List Byte} {l : List (Fin u.val)} {x : Fin u.val},
            x ∈ l → l.map f = l.map g → f x = g x := by
          intro f g l
          induction l with
          | nil => intro _ hx; cases hx
          | cons a t ihl =>
            intro x hx hmap
            simp only [List.map_cons, List.cons.injEq] at hmap
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact hmap.1
            · exact ihl hxt hmap.2
        exact hp_hash_ne (hmem_idx hjmem hpars)
    have hwf1 := dagCommit_wellFormed H hHlf (malleateDAGNode_wellFormed hwf k σ') u
    have hwf2 := dagCommit_wellFormed H hHlf hwf u
    have hser_ne : serializeGitObject (dagCommit H (malleateDAGNode dag k σ') u) ≠
        serializeGitObject (dagCommit H dag u) :=
      fun hs => hcomm_ne (serializeGitObject_injective_of_wellFormed hwf1 hwf2 hs)
    refine ⟨hcomm_ne, fun hh => ?_⟩
    rw [dagHash, dagHash, commitHash_eq, commitHash_eq] at hh
    exact hser_ne (hHinj hh)

/-- **Positive Propagation Theorem — Most Recent Signed Commit (`main.tex:208, 222`)**:
if node `k` is malleated validly and **no strict descendant of `k` is signed**, then in the
rewritten DAG every signed commit retains valid verification, every tree and metadata field is
preserved, and every descendant of `k` receives a distinct commit hash. -/
theorem most_recent_signed_rewrite_valid {PK : Type*} {m : ℕ}
    (H : List Byte → List Byte)
    (hHlf : ∀ bs, lfByte ∉ H bs)
    (hHinj : Function.Injective H)
    (verify : PK → List Byte → List Byte → Bool) (pk : PK)
    {dag : CommitDAG m} (hwf : dag.WellFormed)
    (k : Fin m) (σ' : List Byte)
    (hne : some σ' ≠ (dag k).gpgsig)
    (hvalidAll : ∀ i : Fin m, ∀ σ : List Byte, (dag i).gpgsig = some σ →
      verify pk (serializePayload (dagCommit H dag i).payload) σ = true)
    (hvalidK' : verify pk (serializePayload (dagCommit H dag k).payload) σ' = true)
    (hnoSignedDesc : ∀ u : Fin m, IsStrictDescendant dag k u → (dag u).gpgsig = none) :
    let dag' := malleateDAGNode dag k σ'
    (∀ i : Fin m, ∀ σ : List Byte, (dag' i).gpgsig = some σ →
      verify pk (serializePayload (dagCommit H dag' i).payload) σ = true) ∧
    (∀ u : Fin m, IsDescendant dag k u → dagHash H dag' u ≠ dagHash H dag u) := by
  intro dag'
  refine ⟨?_, fun u hu => (malleateDAG_cascade H hHlf hHinj hwf k σ' hne u hu).2⟩
  intro i σ hsig
  by_cases hik : i = k
  · subst hik
    simp only [dag', malleateDAGNode, ↓reduceDIte, Option.some.injEq] at hsig
    subst hsig
    rw [malleateDAG_target_payload_eq]
    exact hvalidK'
  · have hsig_orig : (dag i).gpgsig = some σ := by
      simpa [dag', malleateDAGNode, hik] using hsig
    have hnotDesc : ¬ IsDescendant dag k i := by
      intro hd
      have hnone := hnoSignedDesc i ⟨hd, hik⟩
      rw [hnone] at hsig_orig
      cases hsig_orig
    have hcomm := (malleateDAG_nonDescendant_unchanged H dag k σ' i hnotDesc).1
    rw [hcomm]
    exact hvalidAll i σ hsig_orig

/-- **Negative Propagation Theorem — Downstream Signed Commits Invalidated (`main.tex:208-213`)**:
if a strict descendant `u` of malleated commit `k` is signed with `σ_u`, then rewriting `u`'s
parent pointer changes `u`'s signed payload; consequently, under any payload-binding signature
verifier (a single signature cannot verify two distinct serialized payloads), `σ_u` fails
verification on the rewritten commit `u`. -/
theorem downstream_signed_invalidated {PK : Type*} {m : ℕ}
    (H : List Byte → List Byte)
    (hHlf : ∀ bs, lfByte ∉ H bs)
    (hHinj : Function.Injective H)
    (verify : PK → List Byte → List Byte → Bool) (pk : PK)
    (hbind : ∀ m₁ m₂ σ, verify pk m₁ σ = true → verify pk m₂ σ = true → m₁ = m₂)
    {dag : CommitDAG m} (hwf : dag.WellFormed)
    (k u : Fin m) (σ' σu : List Byte)
    (hne : some σ' ≠ (dag k).gpgsig)
    (hstrict : IsStrictDescendant dag k u)
    (hsigu : (dag u).gpgsig = some σu)
    (hvalidu : verify pk (serializePayload (dagCommit H dag u).payload) σu = true) :
    let dag' := malleateDAGNode dag k σ'
    (dagCommit H dag' u).gpgsig = some σu ∧
      (dagCommit H dag' u).payload ≠ (dagCommit H dag u).payload ∧
      verify pk (serializePayload (dagCommit H dag' u).payload) σu = false := by
  intro dag'
  have hcommNe := (malleateDAG_cascade H hHlf hHinj hwf k σ' hne u hstrict.1).1
  have hsigEq : (dagCommit H dag' u).gpgsig = (dagCommit H dag u).gpgsig := by
    rw [dagCommit_eq, dagCommit_eq]
    simp [dag', malleateDAGNode, hstrict.2]
  have hsigVal : (dagCommit H dag' u).gpgsig = some σu := by
    rw [hsigEq, dagCommit_eq]
    exact hsigu
  have hpayNe : (dagCommit H dag' u).payload ≠ (dagCommit H dag u).payload := by
    intro hpay
    apply hcommNe
    exact GitCommit.ext hpay hsigEq
  have hwf1 := dagCommit_wellFormed H hHlf (malleateDAGNode_wellFormed hwf k σ') u
  have hwf2 := dagCommit_wellFormed H hHlf hwf u
  have hserPayNe : serializePayload (dagCommit H dag' u).payload ≠
      serializePayload (dagCommit H dag u).payload :=
    fun hser => hpayNe (serializePayload_injective_of_wellFormed
      ((GitCommit.wellFormed_iff _).mp hwf1) ((GitCommit.wellFormed_iff _).mp hwf2) hser)
  refine ⟨hsigVal, hpayNe, ?_⟩
  cases hv : verify pk (serializePayload (dagCommit H dag' u).payload) σu with
  | false => rfl
  | true => exact absurd (hbind _ _ _ hv hvalidu) hserPayNe

/-! ### Security Impacts & Mitigations (§5 & §7, `main.tex:215-320`) -/

/-- **Bypass of Hash-Only Blocklists (`main.tex:215-216`)**: a blocklist containing only the
original commit hash `{commitHash H c}` is bypassed by any valid malleated twin `c'` (absent a
collision of `H`), with zero tree or metadata change. -/
theorem hash_blocklist_bypass {PK Digest : Type*}
    (H : List Byte → Digest)
    (verify : PK → List Byte → List Byte → Bool)
    (pk : PK) (p : CommitPayload) (σ σ' : List Byte)
    (hvalid' : verify pk (serializePayload p) σ' = true)
    (hne : σ' ≠ σ)
    (hnc : NoCollisionAt H
      (serializeGitObject (GitCommit.signed p σ'))
      (serializeGitObject (GitCommit.signed p σ))) :
    let c := GitCommit.signed p σ
    let c' := GitCommit.signed p σ'
    let blocklist : Set Digest := {commitHash H c}
    commitHash H c' ∉ blocklist ∧
      c'.payload = c.payload ∧
      verify pk (serializePayload c'.payload) σ' = true := by
  have hser : serializeGitObject (GitCommit.signed p σ') ≠
      serializeGitObject (GitCommit.signed p σ) :=
    fun h => hne (serializeGitObject_signed_inj_sig h)
  exact ⟨commitHash_ne_of_noCollisionAt hnc hser, by simp only [GitCommit.signed_payload],
    by simpa only [GitCommit.signed_payload] using hvalid'⟩

/-- **Bypass of Arbitrary Finite Hash-Only Blocklists (`main.tex:190, 215-216`)**: given an
infinite injective family `f : ℕ → List Byte` of valid signature encodings and a collision-free
hash function `H`, every finite hash-only blocklist `B : Finset Digest` is bypassed by a valid
malleated twin sharing identical content. -/
theorem finite_hash_blocklist_bypass {PK Digest : Type*}
    (H : List Byte → Digest) (hHinj : Function.Injective H)
    (verify : PK → List Byte → List Byte → Bool)
    (pk : PK) (p : CommitPayload) (f : ℕ → List Byte)
    (hvalid : ∀ n, verify pk (serializePayload p) (f n) = true)
    (hinj : Function.Injective f)
    (B : Finset Digest) :
    ∃ n : ℕ,
      let c := GitCommit.signed p (f n)
      commitHash H c ∉ B ∧
        c.payload = p ∧
        verify pk (serializePayload c.payload) (f n) = true := by
  have hhashInj : Function.Injective (fun n => commitHash H (GitCommit.signed p (f n))) := by
    intro i j hij
    dsimp only at hij
    rw [commitHash_eq, commitHash_eq] at hij
    exact hinj (serializeGitObject_signed_inj_sig (hHinj hij))
  have hinf : (Set.range (fun n => commitHash H (GitCommit.signed p (f n)))).Infinite :=
    Set.infinite_range_of_injective hhashInj
  have hdiff :
      (Set.range (fun n => commitHash H (GitCommit.signed p (f n))) \ (B : Set Digest)).Nonempty :=
    (hinf.sdiff B.finite_toSet).nonempty
  rcases hdiff with ⟨d, ⟨n, rfl⟩, hnotmem⟩
  exact ⟨n, hnotmem, GitCommit.signed_payload p (f n),
    by simpa only [GitCommit.signed_payload] using hvalid n⟩

/-- **Full-SHA Pinning Integrity (`main.tex:236-243`)**: a consumer pinned to
`target = commitHash H c` cannot be served any well-formed commit `c'` carrying a different
source tree under `target` without producing an explicit collision of `H`. -/
theorem full_sha_pin_integrity {Digest : Type*} (H : List Byte → Digest)
    {c c' : GitCommit} (hc : c.WellFormed) (hc' : c'.WellFormed)
    (hpin : commitHash H c' = commitHash H c)
    (htree : c'.payload.tree ≠ c.payload.tree) :
    IsHashCollision H (serializeGitObject c') (serializeGitObject c) := by
  refine IsHashCollision.mk ?_ (by simpa only [commitHash_eq] using hpin)
  intro hser
  have heq := serializeGitObject_injective_of_wellFormed hc' hc hser
  exact htree (congrArg (fun x => x.payload.tree) heq)

/-- **Nix-Style Content-Hash Pinning Integrity (`main.tex:250-252, 293-295`)**: pairing a commit
with an independent tree content hash `treeHash : List Byte → ContentDigest` preserves the
content hash across all malleated twins, and detects any tree modification absent a collision
of `treeHash`. -/
theorem content_hash_pin_integrity {ContentDigest : Type*}
    (treeHash : List Byte → ContentDigest)
    (p : CommitPayload) (σ σ' : List Byte) :
    treeHash (GitCommit.signed p σ').payload.tree =
      treeHash (GitCommit.signed p σ).payload.tree ∧
    ∀ c' : GitCommit, c'.payload.tree ≠ p.tree →
      treeHash c'.payload.tree = treeHash p.tree →
      IsHashCollision treeHash c'.payload.tree p.tree :=
  ⟨by simp only [GitCommit.signed_payload], fun _ hne heq => IsHashCollision.mk hne heq⟩

/-- **Release Immutability Alias Creation (`main.tex:299-303`)**: an injective family of valid
signature encodings `f : ι → List Byte` allows publishing `|ι|` distinct tagged releases pointing
to distinct verified commit hashes all representing the exact same source tree and metadata. -/
theorem release_immutability_bypass {PK Digest ι : Type*}
    (H : List Byte → Digest) (hHinj : Function.Injective H)
    (verify : PK → List Byte → List Byte → Bool)
    (pk : PK) (p : CommitPayload) (f : ι → List Byte)
    (hvalid : ∀ i, verify pk (serializePayload p) (f i) = true)
    (hinj : Function.Injective f) :
    let releaseHash : ι → Digest := fun i => commitHash H (GitCommit.signed p (f i))
    Function.Injective releaseHash ∧
      ∀ i, (GitCommit.signed p (f i)).payload = p ∧
        verify pk (serializePayload p) (f i) = true := by
  refine ⟨fun i j hij => ?_, fun i => ⟨GitCommit.signed_payload p (f i), hvalid i⟩⟩
  dsimp only at hij
  rw [commitHash_eq, commitHash_eq] at hij
  exact hinj (serializeGitObject_signed_inj_sig (hHinj hij))

/-- **Downstream Canonicalize-Before-Hash Mitigation (`main.tex:316-320`)**: deriving
deduplication, blocking, and verification identity keys from `H (serializePayload c.payload)`
after signature verification makes the key completely invariant under signature malleation. -/
def canonicalPayloadHash {Digest : Type*} (H : List Byte → Digest) (c : GitCommit) : Digest :=
  H (serializePayload c.payload)

/-- Every malleated twin of a signed commit maps to the exact same `canonicalPayloadHash`
(`main.tex:320`). -/
@[simp]
theorem canonicalPayloadHash_withSig {Digest : Type*} (H : List Byte → Digest)
    (c : GitCommit) (σ' : List Byte) :
    canonicalPayloadHash H (c.withSig σ') = canonicalPayloadHash H c := by
  simp only [canonicalPayloadHash, GitCommit.withSig_payload]

/-- Under `canonicalPayloadHash`, any two commits sharing the same logical payload receive the
identical identity key regardless of signature encoding (`main.tex:320`). -/
theorem canonicalPayloadHash_eq_of_payload_eq {Digest : Type*} (H : List Byte → Digest)
    {c₁ c₂ : GitCommit} (h : c₁.payload = c₂.payload) :
    canonicalPayloadHash H c₁ = canonicalPayloadHash H c₂ := by
  simp [canonicalPayloadHash, h]

/-! ### Concrete Non-Degenerate 3-Commit Hash Chain Witness (`main.tex:115, 208, 308`) -/

/-- Concrete 3-commit chain `0 (genesis) → 1 (signed commit) → 2 (unsigned descendant)`
demonstrating graph-consistent descendant rewriting. -/
def witnessThreeCommitDAG : CommitDAG 3
  | ⟨0, _⟩ => {
      tree := asciiBytes "tree0000"
      parentIndices := []
      author := asciiBytes "Alice <alice@example.org> 1767225600 +0000"
      committer := asciiBytes "Alice <alice@example.org> 1767225600 +0000"
      message := asciiBytes "genesis\n"
      gpgsig := none
    }
  | ⟨1, _⟩ => {
      tree := asciiBytes "tree1111"
      parentIndices := [⟨0, Nat.zero_lt_one⟩]
      author := asciiBytes "Alice <alice@example.org> 1767225601 +0000"
      committer := asciiBytes "Alice <alice@example.org> 1767225601 +0000"
      message := asciiBytes "signed release\n"
      gpgsig := some (serializeV4Packet witnessEdDSAPacket)
    }
  | ⟨2, _⟩ => {
      tree := asciiBytes "tree2222"
      parentIndices := [⟨1, Nat.lt_succ_self 1⟩]
      author := asciiBytes "Alice <alice@example.org> 1767225602 +0000"
      committer := asciiBytes "Alice <alice@example.org> 1767225602 +0000"
      message := asciiBytes "unsigned follow-up\n"
      gpgsig := none
    }

private theorem lfByte_not_mem_asciiBytes_of_all {s : String}
    (h : s.toList.all (fun c => decide (c.toNat % 256 ≠ 10)) = true) :
    lfByte ∉ asciiBytes s :=
  lfByte_not_mem_asciiBytes fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)

/-- **Concrete 3-Commit Hash Chain Malleability Witness**: malleating commit `1` of
`witnessThreeCommitDAG` with a type-100 OpenPGP unhashed subpacket leaves genesis commit `0`
unchanged, preserves all trees and metadata, preserves signature validity across the chain, and
cascades distinct hashes to both commit `1` and its unsigned descendant commit `2` under any
collision-free newline-free hash function `H`. -/
theorem witnessThreeCommitDAG_cascade (H : List Byte → List Byte)
    (hHlf : ∀ bs, lfByte ∉ H bs) (hHinj : Function.Injective H) :
    let σ' := serializeV4Packet (appendUnhashedSubpacket witnessEdDSAPacket [⟨1, by decide⟩])
    let dag' := malleateDAGNode witnessThreeCommitDAG ⟨1, by decide⟩ σ'
    dagHash H dag' ⟨0, by decide⟩ = dagHash H witnessThreeCommitDAG ⟨0, by decide⟩ ∧
      dagHash H dag' ⟨1, by decide⟩ ≠ dagHash H witnessThreeCommitDAG ⟨1, by decide⟩ ∧
      dagHash H dag' ⟨2, by decide⟩ ≠ dagHash H witnessThreeCommitDAG ⟨2, by decide⟩ ∧
      (dagCommit H dag' ⟨2, by decide⟩).payload.tree =
        (dagCommit H witnessThreeCommitDAG ⟨2, by decide⟩).payload.tree := by
  intro σ' dag'
  have hwf : witnessThreeCommitDAG.WellFormed := by
    intro i
    fin_cases i <;>
      exact ⟨lfByte_not_mem_asciiBytes_of_all (by decide),
        lfByte_not_mem_asciiBytes_of_all (by decide),
        lfByte_not_mem_asciiBytes_of_all (by decide)⟩
  have hne : some σ' ≠ (witnessThreeCommitDAG ⟨1, by decide⟩).gpgsig := by
    intro h
    exact serializeV4Packet_appendUnhashed_ne _ _ (Option.some.inj h)
  have hnot0 : ¬ IsDescendant witnessThreeCommitDAG ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    intro hd
    have hge : ∀ {u : Fin 3}, IsDescendant witnessThreeCommitDAG ⟨1, by decide⟩ u → 1 ≤ u.val := by
      intro u hu
      induction hu with
      | self => exact le_refl _
      | step _ hpar ihu =>
        rcases hpar with ⟨j, _, hj⟩
        have := j.isLt
        omega
    have h1 := hge hd
    dsimp only at h1
    omega
  have hd1 : IsDescendant witnessThreeCommitDAG ⟨1, by decide⟩ ⟨1, by decide⟩ := IsDescendant.self
  have hd2 : IsDescendant witnessThreeCommitDAG ⟨1, by decide⟩ ⟨2, by decide⟩ :=
    IsDescendant.step hd1 ⟨⟨1, by decide⟩, by decide, rfl⟩
  exact ⟨(malleateDAG_nonDescendant_unchanged H witnessThreeCommitDAG ⟨1, by decide⟩ σ'
      ⟨0, by decide⟩ hnot0).2,
    (malleateDAG_cascade H hHlf hHinj hwf ⟨1, by decide⟩ σ' hne ⟨1, by decide⟩ hd1).2,
    (malleateDAG_cascade H hHlf hHinj hwf ⟨1, by decide⟩ σ' hne ⟨2, by decide⟩ hd2).2,
    (malleateDAG_preserves_content H witnessThreeCommitDAG ⟨1, by decide⟩ σ' ⟨2, by decide⟩).1⟩

end Papers.arxiv_2607_02820
