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

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.SHA2

import CslibFrontier.Crypto.Game.Forgery
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Bind

/-!
# Core Git Commit Model and Abstract Signature Malleability

This module formalizes the core Git commit serialization, content-addressing, and abstract
signature-malleability framework from Jacob Ginesin, *"Git Hash Chain Malleability"*
(`arXiv:2607.02820`, Sections 1, 2, 4, and 7).

## Main definitions

* `Papers.arxiv_2607_02820.CommitPayload`: logical content of a Git commit (tree, ordered
  parent list, author, committer, and commit message; `main.tex:132`).
* `Papers.arxiv_2607_02820.GitCommit`: a Git commit carrying a `CommitPayload` and an optional
  embedded `gpgsig` byte payload (`main.tex:132`).
* `Papers.arxiv_2607_02820.serializeGitObject`: faithful Git commit object serialization
  (`"commit <len>\0"` header, `tree`/`parent`/`author`/`committer` lines, space-escaped `gpgsig`
  continuation lines, and commit message; `main.tex:132-134`).
* `Papers.arxiv_2607_02820.commitHash` and `sha256CommitHash`: commit object IDs computed over
  the full serialized object, instantiated concretely with `Cslib.Crypto.SHA2.sha256`
  (`main.tex:91-94, 136`).
* `Papers.arxiv_2607_02820.malleatingForger`: 1-query public-key SUF-CMA attacker in
  `Cslib.Crypto.Signature.Scheme` derived from any signature malleator (`main.tex:66-69, 107`).
* `Papers.arxiv_2607_02820.IsRoundTripNonMalleable`: Vest-style round-trip non-malleable parser
  property (`main.tex:318`).

## Main results

* `serializeGitObject_injective_of_wellFormed` and `serializeGitObject_signed_inj_sig`: distinct
  signatures (and distinct well-formed commits) produce strictly distinct serialized Git objects.
* `malleated_commit_hash_ne_or_collision`: changing `gpgsig` bytes while preserving all logical
  commit content yields a distinct commit hash unless the underlying hash function collides
  (`main.tex:134-136`).
* `signedCommit_malleability` and `signedCommit_unbounded_family`: abstract malleation theorems
  producing a twin commit or an infinite family of distinct hashes for one signed payload
  (`main.tex:134, 190`).
* `succProbability_sufCma_malleatingForger` and `sufCma_eq_eufCma_of_unique_canonical`: any
  correct signature scheme admitting a public-key malleator is broken in
  `Cslib.Crypto.Signature.Scheme.sufCmaExperiment` with probability `1`, whereas unique canonical
  signatures collapse `sufCmaExperiment` to `eufCmaExperiment`.
* `parse_injective_of_isRoundTripNonMalleable`: round-trip non-malleable parsers preclude
  encoding malleation (`main.tex:318`).
-/

public section

namespace Papers.arxiv_2607_02820

open Cslib.Crypto

/-- The ASCII newline byte (`0x0A`). -/
def lfByte : Byte := ⟨10, by decide⟩

/-- Numeric byte value of `lfByte` (`0x0A = 10`). -/
theorem lfByte_val : lfByte.val = 10 := by rfl

/-- The ASCII space byte (`0x20`). -/
def spaceByte : Byte := ⟨32, by decide⟩

/-- The ASCII NUL byte (`0x00`), terminating a Git object header. -/
def nulByte : Byte := ⟨0, by decide⟩

/-- Convert an ASCII string into a list of `Cslib.Crypto.Byte` values. -/
def asciiBytes (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- An ASCII string with no newline code points maps to a byte list free of `lfByte` (`0x0A`). -/
theorem lfByte_not_mem_asciiBytes {s : String} (h : ∀ c ∈ s.toList, c.toNat % 256 ≠ 10) :
    lfByte ∉ asciiBytes s := by
  intro hmem
  simp only [asciiBytes, List.mem_map] at hmem
  rcases hmem with ⟨c, hc, hceq⟩
  exact h c hc (by simpa [lfByte_val] using congrArg Fin.val hceq)

private def decimalBytesPos : ℕ → List Byte
  | 0 => []
  | n + 1 =>
    let k := n + 1
    decimalBytesPos (k / 10) ++ [⟨48 + k % 10, by omega⟩]

/-- Decimal ASCII encoding of a natural number (used in Git's `"commit <len>\0"` header). -/
def decimalBytes : ℕ → List Byte
  | 0 => [⟨48, by decide⟩]
  | n + 1 => decimalBytesPos (n + 1)

/-- Git's multi-line header escaping for `gpgsig`: every newline byte `0x0A` inside the embedded
signature is followed by a single continuation space `0x20`. -/
def escapeGpgsig : List Byte → List Byte
  | [] => []
  | b :: rest =>
    if b = lfByte then lfByte :: spaceByte :: escapeGpgsig rest
    else b :: escapeGpgsig rest

/-- Logical content of a Git commit object (`main.tex:132`): tree identifier, ordered parent
commit identifiers, author line, committer line, and commit message. -/
@[ext]
structure CommitPayload where
  /-- Tree object identifier bytes (excluding trailing newline). -/
  tree : List Byte
  /-- Ordered list of parent commit identifier bytes. -/
  parents : List (List Byte)
  /-- Author header line bytes (excluding `"author "` prefix and trailing newline). -/
  author : List Byte
  /-- Committer header line bytes (excluding `"committer "` prefix and trailing newline). -/
  committer : List Byte
  /-- Commit message bytes (arbitrary byte sequence). -/
  message : List Byte
  deriving DecidableEq

/-- A Git commit payload is header-well-formed when its single-line header fields (`tree`,
`parents`, `author`, `committer`) contain no newline byte `0x0A`. -/
def CommitPayload.WellFormed (p : CommitPayload) : Prop :=
  lfByte ∉ p.tree ∧ (∀ par ∈ p.parents, lfByte ∉ par) ∧
    lfByte ∉ p.author ∧ lfByte ∉ p.committer

/-- A Git commit object consisting of its logical `CommitPayload` and an optional `gpgsig`
header byte payload (`main.tex:132`). -/
@[ext]
structure GitCommit where
  /-- The logical signed payload of the commit (everything except `gpgsig`). -/
  payload : CommitPayload
  /-- Optional raw signature bytes embedded in the `gpgsig` header. -/
  gpgsig : Option (List Byte)
  deriving DecidableEq

/-- Construct a signed `GitCommit` from a logical payload and signature byte string. -/
def GitCommit.signed (p : CommitPayload) (sig : List Byte) : GitCommit :=
  { payload := p, gpgsig := some sig }

/-- Construct an unsigned `GitCommit` from a logical payload. -/
def GitCommit.unsigned (p : CommitPayload) : GitCommit :=
  { payload := p, gpgsig := none }

/-- Replace the `gpgsig` field of a commit while leaving its logical payload unchanged. -/
def GitCommit.withSig (c : GitCommit) (sig : List Byte) : GitCommit :=
  { payload := c.payload, gpgsig := some sig }

/-- A `GitCommit` is well-formed when its underlying `CommitPayload` is header-well-formed. -/
def GitCommit.WellFormed (c : GitCommit) : Prop :=
  c.payload.WellFormed

/-- Serialize the header lines common to every Git commit (`tree`, `parent*`, `author`,
`committer`), each terminated by `0x0A`. -/
def serializeHeaderPrefix (p : CommitPayload) : List Byte :=
  asciiBytes "tree " ++ p.tree ++ [lfByte] ++
    (p.parents.flatMap fun par => asciiBytes "parent " ++ par ++ [lfByte]) ++
    asciiBytes "author " ++ p.author ++ [lfByte] ++
    asciiBytes "committer " ++ p.committer ++ [lfByte]

/-- Serialize the signed payload of a Git commit (the commit object with `gpgsig` removed;
`main.tex:132`). -/
def serializePayload (p : CommitPayload) : List Byte :=
  serializeHeaderPrefix p ++ [lfByte] ++ p.message

/-- Serialize the body of a Git commit object (headers, optional `gpgsig`, blank line, message). -/
def serializeCommitBody (c : GitCommit) : List Byte :=
  match c.gpgsig with
  | none => serializeHeaderPrefix c.payload ++ [lfByte] ++ c.payload.message
  | some sig =>
    serializeHeaderPrefix c.payload ++ asciiBytes "gpgsig " ++
      escapeGpgsig sig ++ [lfByte, lfByte] ++ c.payload.message

/-- Serialize a complete Git commit object including Git's `"commit <byte-length>\0"` object
header (`main.tex:91-93, 132`). -/
def serializeGitObject (c : GitCommit) : List Byte :=
  let body := serializeCommitBody c
  asciiBytes "commit " ++ decimalBytes body.length ++ [nulByte] ++ body

/-- Compute the Git object identifier (commit hash) of `c` under hash function `H`. -/
def commitHash {Digest : Type*} (H : List Byte → Digest) (c : GitCommit) : Digest :=
  H (serializeGitObject c)

/-- Concrete SHA-256 Git commit hash using `Cslib.Crypto.SHA2.sha256` (`main.tex:136`). -/
def sha256CommitHash (c : GitCommit) : FixedBytes 32 :=
  commitHash SHA2.sha256 c

/-- Two distinct byte strings form a hash collision for `H` when `H` maps them to the same
digest. -/
def IsHashCollision {Digest : Type*} (H : List Byte → Digest) (x y : List Byte) : Prop :=
  x ≠ y ∧ H x = H y

/-- `H` is collision-free on a pair of byte strings `(x, y)` if distinctness of inputs implies
distinctness of digests. -/
def NoCollisionAt {Digest : Type*} (H : List Byte → Digest) (x y : List Byte) : Prop :=
  x ≠ y → H x ≠ H y

/-- Apply a `NoCollisionAt` hypothesis to distinct inputs to deduce distinct digests. -/
theorem NoCollisionAt.ne {Digest : Type*} {H : List Byte → Digest} {x y : List Byte}
    (h : NoCollisionAt H x y) (hne : x ≠ y) : H x ≠ H y :=
  h hne

/-- Evaluation of `commitHash` on a `GitCommit`. -/
theorem commitHash_eq {Digest : Type*} (H : List Byte → Digest) (c : GitCommit) :
    commitHash H c = H (serializeGitObject c) := by rfl

/-- Distinct serialized Git objects yield distinct `commitHash` values under `NoCollisionAt`. -/
theorem commitHash_ne_of_noCollisionAt {Digest : Type*} {H : List Byte → Digest}
    {c₁ c₂ : GitCommit}
    (hnc : NoCollisionAt H (serializeGitObject c₁) (serializeGitObject c₂))
    (hne : serializeGitObject c₁ ≠ serializeGitObject c₂) :
    commitHash H c₁ ≠ commitHash H c₂ :=
  hnc hne

/-- Construct `IsHashCollision` from distinct inputs with equal hashes. -/
theorem IsHashCollision.mk {Digest : Type*} {H : List Byte → Digest} {x y : List Byte}
    (hne : x ≠ y) (heq : H x = H y) : IsHashCollision H x y :=
  ⟨hne, heq⟩

/-- Construct `CommitPayload.WellFormed` from newline-free header fields. -/
theorem CommitPayload.wellFormed_mk {p : CommitPayload}
    (htr : lfByte ∉ p.tree) (hps : ∀ par ∈ p.parents, lfByte ∉ par)
    (hau : lfByte ∉ p.author) (hcm : lfByte ∉ p.committer) : p.WellFormed :=
  ⟨htr, hps, hau, hcm⟩

/-- A `GitCommit` is well-formed iff its `payload` is well-formed. -/
theorem GitCommit.wellFormed_iff (c : GitCommit) : c.WellFormed ↔ c.payload.WellFormed := by rfl

/-- A parser/serializer pair is round-trip non-malleable (Vest-style; `main.tex:318`) when every
accepted byte string equals the canonical serialization of its parsed value. -/
def IsRoundTripNonMalleable {α : Type*} (parse : List Byte → Option α)
    (serialize : α → List Byte) : Prop :=
  ∀ b a, parse b = some a → serialize a = b

/-- Construct `IsRoundTripNonMalleable` from the round-trip property. -/
theorem IsRoundTripNonMalleable.mk {α : Type*} {parse : List Byte → Option α}
    {serialize : α → List Byte} (h : ∀ b a, parse b = some a → serialize a = b) :
    IsRoundTripNonMalleable parse serialize := h

/-! ### Basic projection and framing lemmas -/

@[simp]
theorem GitCommit.signed_payload (p : CommitPayload) (sig : List Byte) :
    (GitCommit.signed p sig).payload = p := by rfl

@[simp]
theorem GitCommit.signed_gpgsig (p : CommitPayload) (sig : List Byte) :
    (GitCommit.signed p sig).gpgsig = some sig := by rfl

@[simp]
theorem GitCommit.unsigned_payload (p : CommitPayload) :
    (GitCommit.unsigned p).payload = p := by rfl

@[simp]
theorem GitCommit.unsigned_gpgsig (p : CommitPayload) :
    (GitCommit.unsigned p).gpgsig = none := by rfl

@[simp]
theorem GitCommit.withSig_payload (c : GitCommit) (sig : List Byte) :
    (c.withSig sig).payload = c.payload := by rfl

@[simp]
theorem GitCommit.withSig_gpgsig (c : GitCommit) (sig : List Byte) :
    (c.withSig sig).gpgsig = some sig := by rfl

theorem serializeCommitBody_unsigned (p : CommitPayload) :
    serializeCommitBody (GitCommit.unsigned p) = serializePayload p := by rfl

private theorem append_sep_inj {α : Type*} {sep : α} :
    ∀ {l₁ l₂ r₁ r₂ : List α}, sep ∉ l₁ → sep ∉ l₂ →
      l₁ ++ sep :: r₁ = l₂ ++ sep :: r₂ → l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, h => by
    simp only [List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], b :: l₂, _, _, _, h₂, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact False.elim (h₂ (h.1 ▸ List.mem_cons_self))
  | a :: l₁, [], _, _, h₁, _, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact False.elim (h₁ (h.1.symm ▸ List.mem_cons_self))
  | a :: l₁, b :: l₂, _, _, h₁, h₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have h1' : sep ∉ l₁ := fun hm => h₁ (List.mem_cons_of_mem _ hm)
    have h2' : sep ∉ l₂ := fun hm => h₂ (List.mem_cons_of_mem _ hm)
    have ⟨hl, hr⟩ := append_sep_inj h1' h2' h.2
    exact ⟨congrArg₂ List.cons h.1 hl, hr⟩

private theorem escapeGpgsig_tail_inj :
    ∀ {σ₁ σ₂ m₁ m₂ : List Byte},
      escapeGpgsig σ₁ ++ [lfByte, lfByte] ++ m₁ =
        escapeGpgsig σ₂ ++ [lfByte, lfByte] ++ m₂ →
      σ₁ = σ₂ ∧ m₁ = m₂
  | [], [], _, _, h => by
    simp only [escapeGpgsig, List.nil_append, List.cons_append, List.cons.injEq,
      true_and] at h
    exact ⟨rfl, h⟩
  | [], b :: t₂, _, _, h => by
    simp only [escapeGpgsig, List.nil_append] at h
    split at h
    · simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.2.1 (by decide)
    · rename_i hb
      simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm hb
  | a :: t₁, [], _, _, h => by
    simp only [escapeGpgsig, List.nil_append] at h
    split at h
    · simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.2.1 (by decide)
    · rename_i ha
      simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.1 ha
  | a :: t₁, b :: t₂, _, _, h => by
    simp only [escapeGpgsig] at h
    split at h <;> split at h
    · rename_i ha hb
      simp only [List.cons_append, List.cons.injEq] at h
      have ⟨ht, hm⟩ := escapeGpgsig_tail_inj h.2.2
      exact ⟨congrArg₂ List.cons (ha.trans hb.symm) ht, hm⟩
    · rename_i ha hb
      simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm hb
    · rename_i ha hb
      simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.1 ha
    · simp only [List.cons_append, List.cons.injEq] at h
      have ⟨ht, hm⟩ := escapeGpgsig_tail_inj h.2
      exact ⟨congrArg₂ List.cons h.1 ht, hm⟩

/-- Git's `gpgsig` newline-escaping function is injective on arbitrary byte strings. -/
theorem escapeGpgsig_injective : Function.Injective escapeGpgsig := by
  intro σ₁ σ₂ h
  have h' : escapeGpgsig σ₁ ++ [lfByte, lfByte] ++ [] =
      escapeGpgsig σ₂ ++ [lfByte, lfByte] ++ [] := by
    simp [h]
  exact (escapeGpgsig_tail_inj h').1

private theorem nulByte_not_mem_decimalBytesPos (n : ℕ) : nulByte ∉ decimalBytesPos n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [decimalBytesPos]
    | succ k =>
      simp only [decimalBytesPos, List.mem_append, List.mem_singleton, not_or]
      refine ⟨ih ((k + 1) / 10) (Nat.div_lt_self (Nat.succ_pos k) (by decide)), ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only [nulByte] at hv
      omega

private theorem nulByte_not_mem_decimalBytes (n : ℕ) : nulByte ∉ decimalBytes n := by
  cases n with
  | zero => decide
  | succ k => exact nulByte_not_mem_decimalBytesPos (k + 1)

/-- The Git `"commit <len>\0"` object framing is injective on commit bodies. -/
theorem serializeGitObject_inj_body {c₁ c₂ : GitCommit}
    (h : serializeGitObject c₁ = serializeGitObject c₂) :
    serializeCommitBody c₁ = serializeCommitBody c₂ := by
  simp only [serializeGitObject, List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := append_sep_inj (nulByte_not_mem_decimalBytes _) (nulByte_not_mem_decimalBytes _) h1
  exact h2.2

/-- Fixing the logical commit payload, Git object serialization is unconditionally injective in
the `gpgsig` byte string (`main.tex:134`). -/
theorem serializeGitObject_signed_inj_sig {p : CommitPayload} {σ₁ σ₂ : List Byte}
    (h : serializeGitObject (GitCommit.signed p σ₁) =
      serializeGitObject (GitCommit.signed p σ₂)) :
    σ₁ = σ₂ := by
  have hbody := serializeGitObject_inj_body h
  simp only [serializeCommitBody, GitCommit.signed, List.append_assoc] at hbody
  have h1 := List.append_cancel_left (List.append_cancel_left hbody)
  rw [← List.append_assoc, ← List.append_assoc] at h1
  exact (escapeGpgsig_tail_inj h1).1

private theorem serializeParents_inj :
    ∀ {ps₁ ps₂ : List (List Byte)} {t₁ t₂ : List Byte},
      (∀ par ∈ ps₁, lfByte ∉ par) → (∀ par ∈ ps₂, lfByte ∉ par) →
      (t₁.head? = some ⟨97, by decide⟩) → (t₂.head? = some ⟨97, by decide⟩) →
      (ps₁.flatMap fun par => asciiBytes "parent " ++ par ++ [lfByte]) ++ t₁ =
        (ps₂.flatMap fun par => asciiBytes "parent " ++ par ++ [lfByte]) ++ t₂ →
      ps₁ = ps₂ ∧ t₁ = t₂
  | [], [], _, _, _, _, _, _, h => by
    simp only [List.flatMap_nil, List.nil_append] at h
    exact ⟨rfl, h⟩
  | [], p :: ps₂, t₁, _, _, _, ht₁, _, h => by
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc] at h
    have hhead : t₁.head? = some ⟨112, by decide⟩ := by
      rw [h]; rfl
    rw [ht₁] at hhead
    exact absurd hhead (by decide)
  | p :: ps₁, [], _, t₂, _, _, _, ht₂, h => by
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc] at h
    have hhead : t₂.head? = some ⟨112, by decide⟩ := by
      rw [← h]; rfl
    rw [ht₂] at hhead
    exact absurd hhead (by decide)
  | p₁ :: ps₁, p₂ :: ps₂, t₁, t₂, hps₁, hps₂, ht₁, ht₂, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    have h1 := List.append_cancel_left h
    have hsep := append_sep_inj (hps₁ p₁ List.mem_cons_self) (hps₂ p₂ List.mem_cons_self) h1
    have hrec := serializeParents_inj
      (fun q hq => hps₁ q (List.mem_cons_of_mem _ hq))
      (fun q hq => hps₂ q (List.mem_cons_of_mem _ hq))
      ht₁ ht₂ hsep.2
    exact ⟨congrArg₂ List.cons hsep.1 hrec.1, hrec.2⟩

/-- Full injectivity of `serializeGitObject` on well-formed Git commits (signed or unsigned,
arbitrary trees, parent lists, metadata, messages, and signatures). -/
theorem serializeGitObject_injective_of_wellFormed {c₁ c₂ : GitCommit}
    (h₁ : c₁.WellFormed) (h₂ : c₂.WellFormed)
    (heq : serializeGitObject c₁ = serializeGitObject c₂) :
    c₁ = c₂ := by
  rcases c₁ with ⟨⟨tr₁, ps₁, au₁, cm₁, msg₁⟩, sig₁⟩
  rcases c₂ with ⟨⟨tr₂, ps₂, au₂, cm₂, msg₂⟩, sig₂⟩
  rcases h₁ with ⟨htr₁, hps₁, hau₁, hcm₁⟩
  rcases h₂ with ⟨htr₂, hps₂, hau₂, hcm₂⟩
  have hbody := serializeGitObject_inj_body heq
  have hsplit : serializeHeaderPrefix ⟨tr₁, ps₁, au₁, cm₁, msg₁⟩ ++
      (match sig₁ with
        | none => [lfByte] ++ msg₁
        | some s => asciiBytes "gpgsig " ++ escapeGpgsig s ++ [lfByte, lfByte] ++ msg₁) =
      serializeHeaderPrefix ⟨tr₂, ps₂, au₂, cm₂, msg₂⟩ ++
      (match sig₂ with
        | none => [lfByte] ++ msg₂
        | some s => asciiBytes "gpgsig " ++ escapeGpgsig s ++ [lfByte, lfByte] ++ msg₂) := by
    cases sig₁ <;> cases sig₂ <;> simpa [serializeCommitBody, List.append_assoc] using hbody
  simp only [serializeHeaderPrefix, List.append_assoc] at hsplit
  rcases append_sep_inj htr₁ htr₂ (List.append_cancel_left hsplit) with ⟨rfl, h1⟩
  rcases serializeParents_inj hps₁ hps₂ (by rfl) (by rfl) h1 with ⟨rfl, h2⟩
  rcases append_sep_inj hau₁ hau₂ (List.append_cancel_left h2) with ⟨rfl, h3⟩
  rcases append_sep_inj hcm₁ hcm₂ (List.append_cancel_left h3) with ⟨rfl, htail⟩
  cases sig₁ with
  | none =>
    cases sig₂ with
    | none =>
      simp only [List.cons_append, List.nil_append] at htail
      have hmsg := (List.cons.inj htail).2
      subst hmsg
      rfl
    | some s₂ =>
      have hhd : (some lfByte : Option Byte) = some ⟨103, by decide⟩ := congrArg List.head? htail
      exact absurd hhd (by decide)
  | some s₁ =>
    cases sig₂ with
    | none =>
      have hhd : (some ⟨103, by decide⟩ : Option Byte) = some lfByte := congrArg List.head? htail
      exact absurd hhd (by decide)
    | some s₂ =>
      have hsig := List.append_cancel_left htail
      rcases escapeGpgsig_tail_inj (by simpa [List.append_assoc] using hsig) with ⟨rfl, rfl⟩
      rfl

/-- `serializePayload` is injective on header-well-formed `CommitPayload` values. -/
theorem serializePayload_injective_of_wellFormed {p₁ p₂ : CommitPayload}
    (h₁ : p₁.WellFormed) (h₂ : p₂.WellFormed)
    (heq : serializePayload p₁ = serializePayload p₂) :
    p₁ = p₂ := by
  have hobj : serializeGitObject (GitCommit.unsigned p₁) =
      serializeGitObject (GitCommit.unsigned p₂) := by
    simp only [serializeGitObject, serializeCommitBody_unsigned, heq]
  have hcu := serializeGitObject_injective_of_wellFormed
    (c₁ := GitCommit.unsigned p₁) (c₂ := GitCommit.unsigned p₂) h₁ h₂ hobj
  exact congrArg GitCommit.payload hcu

/-! ### Core malleability theorems (§2, §4, §7) -/

/-- **Orthogonality to hash collision resistance (`main.tex:134-136`)**: for any commit hash
function `H` (including SHA-1 or SHA-256) and any two byte-distinct signatures `σ₁ ≠ σ₂` over
the same commit payload `p`, either the resulting commit hashes are distinct, or the two
serialized commits constitute an explicit collision of `H`. -/
theorem malleated_commit_hash_ne_or_collision {Digest : Type*} (H : List Byte → Digest)
    (p : CommitPayload) {σ₁ σ₂ : List Byte} (hne : σ₁ ≠ σ₂) :
    commitHash H (GitCommit.signed p σ₁) ≠ commitHash H (GitCommit.signed p σ₂) ∨
      IsHashCollision H (serializeGitObject (GitCommit.signed p σ₁))
        (serializeGitObject (GitCommit.signed p σ₂)) := by
  have hser : serializeGitObject (GitCommit.signed p σ₁) ≠
      serializeGitObject (GitCommit.signed p σ₂) :=
    fun h => hne (serializeGitObject_signed_inj_sig h)
  by_cases hh : commitHash H (GitCommit.signed p σ₁) = commitHash H (GitCommit.signed p σ₂)
  · exact Or.inr ⟨hser, hh⟩
  · exact Or.inl hh

/-- **Abstract Git Commit Malleability (`main.tex:66-69, 134-136`)**: given a public-key-only
malleator `malleate` preserving signature verification with `malleate pk σ ≠ σ`, any validly
signed commit yields a second commit with identical payload (`tree`, `parents`, `author`,
`committer`, `message`), a valid signature, a distinct Git object serialization, and a distinct
commit hash whenever `H` does not collide on the pair. -/
theorem signedCommit_malleability {PK Digest : Type*}
    (H : List Byte → Digest)
    (verify : PK → List Byte → List Byte → Bool)
    (malleate : PK → List Byte → List Byte)
    (pk : PK) (p : CommitPayload) (σ : List Byte)
    (hvalid : verify pk (serializePayload p) σ = true)
    (hpres : verify pk (serializePayload p) σ = true →
      verify pk (serializePayload p) (malleate pk σ) = true)
    (hne : malleate pk σ ≠ σ)
    (hnc : NoCollisionAt H (serializeGitObject (GitCommit.signed p (malleate pk σ)))
      (serializeGitObject (GitCommit.signed p σ))) :
    let c := GitCommit.signed p σ
    let c' := c.withSig (malleate pk σ)
    c'.payload = c.payload ∧
      verify pk (serializePayload c'.payload) (malleate pk σ) = true ∧
      serializeGitObject c' ≠ serializeGitObject c ∧
      commitHash H c' ≠ commitHash H c := by
  have hser : serializeGitObject (GitCommit.signed p (malleate pk σ)) ≠
      serializeGitObject (GitCommit.signed p σ) :=
    fun h => hne (serializeGitObject_signed_inj_sig h)
  exact ⟨rfl, hpres hvalid, hser, hnc hser⟩

/-- **Unbounded family of verified hashes (`main.tex:190`)**: an injective family of valid
signature encodings `f : ι → List Byte` for a single logical commit payload `p` produces a
family of validly signed commits with identical content and pairwise-distinct serializations
(and pairwise-distinct commit hashes whenever `H` is injective on those serializations). -/
theorem signedCommit_unbounded_family {PK Digest ι : Type*}
    (H : List Byte → Digest)
    (verify : PK → List Byte → List Byte → Bool)
    (pk : PK) (p : CommitPayload) (f : ι → List Byte)
    (hvalid : ∀ i, verify pk (serializePayload p) (f i) = true)
    (hinj : Function.Injective f)
    (hnc : ∀ i j, i ≠ j →
      NoCollisionAt H (serializeGitObject (GitCommit.signed p (f i)))
        (serializeGitObject (GitCommit.signed p (f j)))) :
    (∀ i, (GitCommit.signed p (f i)).payload = p ∧
      verify pk (serializePayload p) (f i) = true) ∧
    (∀ i j, i ≠ j →
      serializeGitObject (GitCommit.signed p (f i)) ≠
        serializeGitObject (GitCommit.signed p (f j)) ∧
      commitHash H (GitCommit.signed p (f i)) ≠
        commitHash H (GitCommit.signed p (f j))) := by
  refine ⟨fun i => ⟨rfl, hvalid i⟩, fun i j hij => ?_⟩
  have hser : serializeGitObject (GitCommit.signed p (f i)) ≠
      serializeGitObject (GitCommit.signed p (f j)) :=
    fun h => hij (hinj (serializeGitObject_signed_inj_sig h))
  exact ⟨hser, hnc i j hij hser⟩

/-! ### Bridge to `Cslib.Crypto.Signature.Scheme` SUF-CMA security -/

/-- A 1-query public-key SUF-CMA attacker (`Cslib.Crypto.Signature.Forger`) constructed from any
deterministic signature malleator `malleate : PK → M → Sig → Sig`. It queries the signing oracle
once on `m₀` and returns `(m₀, malleate pk m₀ σ)` without using the secret key. -/
def malleatingForger {PK M Sig : Type} (m₀ : M) (malleate : PK → M → Sig → Sig) :
    Cslib.Crypto.Signature.Forger PK M Sig := fun pk => do
  let σ ← Cslib.ProbOracleComp.query m₀
  return (m₀, malleate pk m₀ σ)

/-- **Signature malleability breaks SUF-CMA with probability `1` (`main.tex:66-69, 107`)**:
for any correct `Cslib.Crypto.Signature.Scheme` admitting a public-key malleator `malleate`
producing a distinct valid signature on `m₀`, `malleatingForger` wins `sufCmaExperiment` with
probability `1`. -/
theorem succProbability_sufCma_malleatingForger {PK SK M Sig : Type}
    [Inhabited Sig] [DecidableEq M] [DecidableEq Sig]
    (S : Cslib.Crypto.Signature.Scheme PK SK M Sig)
    (hS : S.Correct) (m₀ : M) (malleate : PK → M → Sig → Sig)
    (hpres : ∀ keys ∈ (Cslib.ProbComp.eval S.keyGen).support,
      ∀ σ, S.verify keys.1 m₀ σ = true → S.verify keys.1 m₀ (malleate keys.1 m₀ σ) = true)
    (hne : ∀ keys ∈ (Cslib.ProbComp.eval S.keyGen).support,
      ∀ σ, S.verify keys.1 m₀ σ = true → malleate keys.1 m₀ σ ≠ σ) :
    (S.sufCmaExperiment (malleatingForger m₀ malleate)).succProbability = 1 := by
  have heval : Cslib.ProbComp.eval (S.sufCmaExperiment (malleatingForger m₀ malleate)) =
      PMF.pure true := by
    simp only [Cslib.Crypto.Signature.Scheme.sufCmaExperiment, forgeExperiment,
      malleatingForger, Cslib.ProbOracleComp.runLogWith, Cslib.ProbOracleComp.runState_bind,
      Cslib.ProbOracleComp.runState_query, Cslib.ProbOracleComp.runState_pure,
      Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure]
    have hinner : ∀ keys ∈ (Cslib.ProbComp.eval S.keyGen).support,
        ((do
            let a_1 ← Cslib.ProbOracleComp.logOracle (Signer.ofSign S.sign keys.2) m₀
            pure (m₀, malleate keys.1 m₀ a_1)).run []).eval.bind
          (fun a_1 => PMF.pure (S.verify keys.1 a_1.1.1 a_1.1.2 &&
            freshPair a_1.1.1 a_1.1.2 a_1.2)) = PMF.pure true := by
      intro keys hkeys
      simp only [StateT.run_bind, Cslib.ProbOracleComp.logOracle_run, Signer.ofSign_apply,
        StateT.run_pure, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure,
        Cslib.ProbComp.eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind,
        List.nil_append]
      have hbody : ∀ σ ∈ (Cslib.ProbComp.eval (S.sign keys.2 m₀)).support,
          PMF.pure (S.verify keys.1 m₀ (malleate keys.1 m₀ σ) &&
            freshPair m₀ (malleate keys.1 m₀ σ) [(m₀, σ)]) = PMF.pure true := by
        intro σ hσ
        have hv : S.verify keys.1 m₀ σ = true := hS keys hkeys m₀ σ hσ
        have hv' : S.verify keys.1 m₀ (malleate keys.1 m₀ σ) = true := hpres keys hkeys σ hv
        have hne' : malleate keys.1 m₀ σ ≠ σ := hne keys hkeys σ hv
        have hfr : freshPair m₀ (malleate keys.1 m₀ σ) [(m₀, σ)] = true := by
          simp [freshPair, hne']
        simp [hv', hfr]
      rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) hbody]
      simp
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) hinner]
    simp
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- **Unique canonical signatures close SUF-CMA malleability (`main.tex:316-320`)**: if every
message admits at most one valid signature encoding under supported keys, then no malleator
exists and `Cslib.Crypto.Signature.Scheme.sufCmaExperiment` collapses to `eufCmaExperiment`. -/
theorem sufCma_eq_eufCma_of_unique_canonical {PK SK M Sig : Type}
    [Inhabited Sig] [DecidableEq M] [DecidableEq Sig]
    (S : Cslib.Crypto.Signature.Scheme PK SK M Sig)
    (hS : S.Correct)
    (hunique : ∀ keys ∈ (Cslib.ProbComp.eval S.keyGen).support, ∀ m σ₁ σ₂,
      S.verify keys.1 m σ₁ = true → S.verify keys.1 m σ₂ = true → σ₁ = σ₂)
    (A : Cslib.Crypto.Signature.Forger PK M Sig) :
    Cslib.ProbComp.eval (S.sufCmaExperiment A) = Cslib.ProbComp.eval (S.eufCmaExperiment A) :=
  S.sufCmaExperiment_eq_eufCmaExperiment hS hunique A

/-- **Round-trip non-malleable parsing eliminates encoding malleation (`main.tex:318`)**: if a
parser/serializer pair satisfies `IsRoundTripNonMalleable`, then no two distinct byte strings
can parse to the same logical object. -/
theorem parse_injective_of_isRoundTripNonMalleable {α : Type*}
    {parse : List Byte → Option α} {serialize : α → List Byte}
    (hrt : IsRoundTripNonMalleable parse serialize)
    {b₁ b₂ : List Byte} {a : α}
    (h₁ : parse b₁ = some a) (h₂ : parse b₂ = some a) :
    b₁ = b₂ :=
  (hrt b₁ a h₁).symm.trans (hrt b₂ a h₂)

end Papers.arxiv_2607_02820
