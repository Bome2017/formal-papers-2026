module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marmsoler, "Isabelle/STARK: A
   Formalization of zk-STARK in Isabelle/HOL", arXiv:2608.01965,
   https://arxiv.org/abs/2608.01965. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01965.OracleChannel
import Mathlib.Data.Finset.Card

/-!
# Merkle Commitments, Authenticated Partial Openings, and Prefix Extraction

Formalizes executable binary Merkle tree creation, path opening, verification, honest completeness
for created trees, partial-opening binding reduced to `Cslib.RandomOracle.HasOutputCollision`,
prefix-fixed table extraction under `¬ FreshHitsKnownLog`, and WP oracle-query bounds for
`merkleCheck`, corresponding to `Core/Merkle_Tree.thy`, `Soundness/Soundness_Merkle.thy`,
`Soundness/Soundness_Partial_Merkle.thy`, and `Soundness/Soundness_Oracle_Merkle.thy` of
`arXiv:2608.01965` (Sections 2.4, 3.4, 7.4, 8.1, and Appendix E.5).

## Main definitions

* `Papers.arxiv_2608_01965.MerkleTree`, `merkleCreateRec`, `merkleOpen`, `merkleVerifyHash`,
  `merkleCheck`: executable Merkle tree construction and path verification.
* `Papers.arxiv_2608_01965.TreeConsistent`, `AuthenticatedOpening`, `extractTable`:
  honest-tree consistency, authenticated partial openings, and prefix-fixed table extraction.

## Main results

* `merkleCreateRec_support`, `merkleCheck_of_treeConsistent`: honest Merkle completeness.
* `merkleCheck_support`, `hasOutputCollision_of_inconsistent_openings`: partial-opening extraction
  and collision reduction.
* `authenticatedOpening_of_prefix_not_freshHitsKnown`, `extractTable_eq_of_authenticatedOpening`:
  prefix-fixed extraction under `¬ FreshHitsKnownLog`.
* `wpSuccess_merkleCheck_freshHitsKnown_le`, `wpSuccess_merkleCheck_prefixTarget_le`:
  WP oracle bounds across `merkleCheck`.
-/

public section

namespace Papers.arxiv_2608_01965

open scoped ENNReal
open Finset Cslib.RandomOracle

/-- Binary Merkle tree over field elements (`Core/Merkle_Tree.thy`). -/
inductive MerkleTree (F : Type*) where
  /-- Leaf storing a table value and its leaf digest. -/
  | leaf (val hash : F)
  /-- Internal node storing its digest and left/right subtrees. -/
  | node (hash : F) (left right : MerkleTree F)

namespace MerkleTree

/-- Root hash digest of a Merkle tree. -/
@[expose] def rootHash {F : Type*} : MerkleTree F → F
  | .leaf _ h => h
  | .node h _ _ => h

end MerkleTree

section MerkleOps

variable {F : Type*} {numQueries : ℕ}

/-- Helper arithmetic lemma for right-subtree indexing in a binary Merkle tree. -/
theorem sub_pow_lt_pow {d idx : ℕ} (hge : ¬ idx < 2 ^ d) (hlt : idx < 2 ^ (d + 1)) :
    idx - 2 ^ d < 2 ^ d := by
  rw [Nat.pow_succ'] at hlt
  omega

/-- Build a binary Merkle tree of depth `d` over a table `Fin (2 ^ d) → F` using `hashOracle`
(`Core/Merkle_Tree.thy: create`). -/
@[expose] noncomputable def merkleCreateRec [Fintype F] [Nonempty F] [DecidableEq F] :
    (d : ℕ) → (Fin (2 ^ d) → F) → ProbStateM (ChannelState F numQueries) (MerkleTree F)
  | 0, tbl =>
      let v := tbl ⟨0, by omega⟩
      ProbStateM.bind (hashOracle (.leaf v)) fun h ↦ ProbStateM.ret (.leaf v h)
  | d + 1, tbl =>
      let tblL : Fin (2 ^ d) → F := fun i ↦
        tbl ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))⟩
      let tblR : Fin (2 ^ d) → F := fun i ↦
        tbl ⟨i.val + 2 ^ d, by rw [Nat.pow_succ']; omega⟩
      ProbStateM.bind (merkleCreateRec d tblL) fun left ↦
        ProbStateM.bind (merkleCreateRec d tblR) fun right ↦
          ProbStateM.bind (hashOracle (.node left.rootHash right.rootHash)) fun h ↦
            ProbStateM.ret (.node h left right)

/-- Extract the top-down authentication path of length `d` for index `idx` from a Merkle tree. -/
@[expose] def merkleOpen : (d : ℕ) → MerkleTree F → Fin (2 ^ d) → List F
  | 0, _, _ => []
  | d + 1, .node _ left right, idx =>
      if h : idx.val < 2 ^ d then
        right.rootHash :: merkleOpen d left ⟨idx.val, h⟩
      else
        left.rootHash :: merkleOpen d right ⟨idx.val - 2 ^ d, sub_pow_lt_pow h idx.isLt⟩
  | _ + 1, .leaf _ _, _ => []

/-- Recompute the Merkle root digest along a top-down authentication path using `hashOracle`. -/
@[expose] noncomputable def merkleVerifyHash [Fintype F] [Nonempty F] [DecidableEq F] :
    (d : ℕ) → ℕ → F → List F → ProbStateM (ChannelState F numQueries) F
  | 0, _, val, [] => hashOracle (.leaf val)
  | d + 1, idx, val, sib :: rest =>
      if idx < 2 ^ d then
        ProbStateM.bind (merkleVerifyHash d idx val rest) fun hL ↦
          hashOracle (.node hL sib)
      else
        ProbStateM.bind (merkleVerifyHash d (idx - 2 ^ d) val rest) fun hR ↦
          hashOracle (.node sib hR)
  | _, _, _, _ => ProbStateM.fail

/-- Verify an authentication path for `(idx, val)` against claimed Merkle root `root` at depth
`d` (`Core/Merkle_Tree.thy`). -/
@[expose] noncomputable def merkleCheck [Fintype F] [Nonempty F] [DecidableEq F]
    (root : F) (d idx : ℕ) (val : F) (path : List F) :
    ProbStateM (ChannelState F numQueries) Unit :=
  ProbStateM.bind (ProbStateM.assert (idx < 2 ^ d ∧ path.length = d)) fun _ ↦
    ProbStateM.bind (merkleVerifyHash d idx val path) fun h ↦
      ProbStateM.assert (h = root)

/-- Consistency of a created Merkle tree with table `tbl` and oracle log `log`. -/
inductive TreeConsistent [DecidableEq F] (log : OracleLog F numQueries) :
    (d : ℕ) → (Fin (2 ^ d) → F) → MerkleTree F → Prop where
  /-- Leaf consistency. -/
  | leaf {tbl : Fin (2 ^ 0) → F} {h : F} :
      fieldLookup log (.leaf (tbl ⟨0, by omega⟩)) = some h →
      TreeConsistent log 0 tbl (.leaf (tbl ⟨0, by omega⟩) h)
  /-- Internal node consistency. -/
  | node {d : ℕ} {tbl : Fin (2 ^ (d + 1)) → F} {h : F} {left right : MerkleTree F} :
      TreeConsistent log d (fun i ↦
        tbl ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))⟩)
        left →
      TreeConsistent log d (fun i ↦
        tbl ⟨i.val + 2 ^ d, by rw [Nat.pow_succ']; omega⟩) right →
      fieldLookup log (.node left.rootHash right.rootHash) = some h →
      TreeConsistent log (d + 1) tbl (.node h left right)

theorem treeConsistent_mono [DecidableEq F] {l₁ l₂ : OracleLog F numQueries}
    (hwf : OracleLogWellFormed l₂) (hext : OracleLogExtends l₁ l₂)
    {d : ℕ} {tbl : Fin (2 ^ d) → F} {t : MerkleTree F}
    (ht : TreeConsistent l₁ d tbl t) :
    TreeConsistent l₂ d tbl t := by
  induction ht with
  | leaf h => exact .leaf (fieldLookup_mono hwf hext h)
  | node _ _ h ihL ihR => exact .node ihL ihR (fieldLookup_mono hwf hext h)

theorem length_merkleOpen_of_treeConsistent [DecidableEq F] {log : OracleLog F numQueries}
    {d : ℕ} {tbl : Fin (2 ^ d) → F} {t : MerkleTree F}
    (ht : TreeConsistent log d tbl t) (idx : Fin (2 ^ d)) :
    (merkleOpen d t idx).length = d := by
  induction ht with
  | leaf _ => rfl
  | @node d' _ _ left right _ _ _ ihL ihR =>
      unfold merkleOpen
      split_ifs with h
      · simp [ihL ⟨idx.val, h⟩]
      · simp [ihR ⟨idx.val - 2 ^ d', sub_pow_lt_pow h idx.isLt⟩]

theorem merkleCreateRec_support [Fintype F] [Nonempty F] [DecidableEq F] :
    ∀ (d : ℕ) (tbl : Fin (2 ^ d) → F) (s : ChannelState F numQueries),
      OracleLogWellFormed s.oracleLog →
      none ∉ (merkleCreateRec d tbl s).support ∧
        ∀ t s', some (t, s') ∈ (merkleCreateRec d tbl s).support →
          OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
            TreeConsistent s'.oracleLog d tbl t ∧
            s'.transcript = s.transcript ∧ s'.readPos = s.readPos ∧
            s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter
  | 0, tbl, s, hwf => by
      refine ⟨?_, ?_⟩
      · exact ProbStateM.none_not_mem_support_bind (none_not_mem_support_hashOracle _ _)
          fun _ _ _ ↦ by simp [ProbStateM.ret]
      · intro t s' hmem
        rw [merkleCreateRec, ProbStateM.mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨h, s₁, hh, hret⟩
        simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
        rcases hret with ⟨rfl, rfl⟩
        obtain ⟨hwf₁, hext₁, hlu₁, htr, hrp, hfs, hcc, -, -⟩ := hashOracle_preserves_wf hwf hh
        exact ⟨hwf₁, hext₁, .leaf hlu₁, htr, hrp, hfs, hcc⟩
  | d + 1, tbl, s, hwf => by
      let tblL : Fin (2 ^ d) → F := fun i ↦
        tbl ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))⟩
      let tblR : Fin (2 ^ d) → F := fun i ↦
        tbl ⟨i.val + 2 ^ d, by rw [Nat.pow_succ']; omega⟩
      have hL := merkleCreateRec_support d tblL s hwf
      refine ⟨?_, ?_⟩
      · refine ProbStateM.none_not_mem_support_bind hL.1 fun left s₁ hs₁ ↦ ?_
        have hwf₁ := (hL.2 left s₁ hs₁).1
        have hR := merkleCreateRec_support d tblR s₁ hwf₁
        refine ProbStateM.none_not_mem_support_bind hR.1 fun right s₂ hs₂ ↦ ?_
        exact ProbStateM.none_not_mem_support_bind (none_not_mem_support_hashOracle _ _)
          fun _ _ _ ↦ by simp [ProbStateM.ret_apply]
      · intro t s' hmem
        rw [merkleCreateRec, ProbStateM.mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨left, s₁, hs₁, hmem₂⟩
        rw [ProbStateM.mem_support_bind_some_iff] at hmem₂
        rcases hmem₂ with ⟨right, s₂, hs₂, hmem₃⟩
        rw [ProbStateM.mem_support_bind_some_iff] at hmem₃
        rcases hmem₃ with ⟨h, s₃, hh, hret⟩
        simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
        rcases hret with ⟨rfl, rfl⟩
        obtain ⟨hwf₁, hext₁, htcL, htr₁, hrp₁, hfs₁, hcc₁⟩ := hL.2 left s₁ hs₁
        obtain ⟨hwf₂, hext₂, htcR, htr₂, hrp₂, hfs₂, hcc₂⟩ :=
          (merkleCreateRec_support d tblR s₁ hwf₁).2 right s₂ hs₂
        obtain ⟨hwf₃, hext₃, hlu₃, htr₃, hrp₃, hfs₃, hcc₃, -, -⟩ :=
          hashOracle_preserves_wf hwf₂ hh
        refine ⟨hwf₃, oracleLogExtends_trans hext₁ (oracleLogExtends_trans hext₂ hext₃),
          .node (treeConsistent_mono hwf₃ (oracleLogExtends_trans hext₂ hext₃) htcL)
            (treeConsistent_mono hwf₃ hext₃ htcR) hlu₃,
          htr₃.trans (htr₂.trans htr₁), hrp₃.trans (hrp₂.trans hrp₁),
          hfs₃.trans (hfs₂.trans hfs₁), hcc₃.trans (hcc₂.trans hcc₁)⟩

/-- Deterministic verification of an authentication path opened from a created Merkle tree
(`Completeness/Completeness_Query.thy`). -/
theorem merkleVerifyHash_of_treeConsistent [Fintype F] [Nonempty F] [DecidableEq F]
    {s : ChannelState F numQueries} {d : ℕ} {tbl : Fin (2 ^ d) → F} {t : MerkleTree F}
    (ht : TreeConsistent s.oracleLog d tbl t) (idx : Fin (2 ^ d)) :
    merkleVerifyHash d idx.val (tbl idx) (merkleOpen d t idx) s =
      PMF.pure (some (t.rootHash, s)) := by
  induction ht with
  | @leaf tbl₀ h hlu =>
      have hidx : idx = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hidx
      simp only [merkleOpen, merkleVerifyHash, MerkleTree.rootHash]
      exact hashOracle_of_lookup hlu
  | @node d' tbl' h left right htL htR hlu ihL ihR =>
      unfold merkleOpen
      split_ifs with hlt
      · simp only [merkleVerifyHash, hlt, ↓reduceIte, ProbStateM.bind_apply]
        have hsub : tbl' idx =
            tbl' ⟨(⟨idx.val, hlt⟩ : Fin (2 ^ d')).val,
              lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_succ d'))⟩ := rfl
        rw [hsub, ihL ⟨idx.val, hlt⟩, PMF.pure_bind]
        exact hashOracle_of_lookup hlu
      · simp only [merkleVerifyHash, hlt, ↓reduceIte, ProbStateM.bind_apply]
        have hltR : idx.val - 2 ^ d' < 2 ^ d' := sub_pow_lt_pow hlt idx.isLt
        have hltR_add : (⟨idx.val - 2 ^ d', hltR⟩ : Fin (2 ^ d')).val + 2 ^ d' < 2 ^ (d' + 1) := by
          have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [Nat.pow_succ', two_mul]
          dsimp
          omega
        have hsub : tbl' idx =
            tbl' ⟨(⟨idx.val - 2 ^ d', hltR⟩ : Fin (2 ^ d')).val + 2 ^ d', hltR_add⟩ := by
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [hsub, ihR ⟨idx.val - 2 ^ d', hltR⟩, PMF.pure_bind]
        exact hashOracle_of_lookup hlu

/-- Honest Merkle openings always pass `merkleCheck` deterministically without altering state. -/
theorem merkleCheck_of_treeConsistent [Fintype F] [Nonempty F] [DecidableEq F]
    {s : ChannelState F numQueries} {d : ℕ} {tbl : Fin (2 ^ d) → F} {t : MerkleTree F}
    (ht : TreeConsistent s.oracleLog d tbl t) (idx : Fin (2 ^ d)) :
    merkleCheck t.rootHash d idx.val (tbl idx) (merkleOpen d t idx) s =
      PMF.pure (some ((), s)) := by
  have hlen := length_merkleOpen_of_treeConsistent ht idx
  have hcond : idx.val < 2 ^ d ∧ (merkleOpen d t idx).length = d := ⟨idx.isLt, hlen⟩
  unfold merkleCheck
  simp only [ProbStateM.bind_apply, ProbStateM.assert_of_true hcond, PMF.pure_bind,
    merkleVerifyHash_of_treeConsistent ht idx]
  exact ProbStateM.assert_of_true trivial s

/-- Authenticated partial opening predicate under a fixed oracle log
(`Soundness/Soundness_Partial_Merkle.thy`). -/
inductive AuthenticatedOpening [DecidableEq F] (log : OracleLog F numQueries) :
    F → (d : ℕ) → ℕ → F → List F → Prop where
  /-- Depth-0 leaf authentication. -/
  | leaf {root val : F} {idx : ℕ} :
      idx < 1 → fieldLookup log (.leaf val) = some root →
      AuthenticatedOpening log root 0 idx val []
  /-- Internal left-branch authentication (`idx < 2 ^ d`). -/
  | nodeLeft {root hL sib val : F} {d idx : ℕ} {rest : List F} :
      idx < 2 ^ d →
      AuthenticatedOpening log hL d idx val rest →
      fieldLookup log (.node hL sib) = some root →
      AuthenticatedOpening log root (d + 1) idx val (sib :: rest)
  /-- Internal right-branch authentication (`2 ^ d ≤ idx < 2 ^ (d + 1)`). -/
  | nodeRight {root hR sib val : F} {d idx : ℕ} {rest : List F} :
      2 ^ d ≤ idx → idx < 2 ^ (d + 1) →
      AuthenticatedOpening log hR d (idx - 2 ^ d) val rest →
      fieldLookup log (.node sib hR) = some root →
      AuthenticatedOpening log root (d + 1) idx val (sib :: rest)

theorem authenticatedOpening_mono [DecidableEq F] {l₁ l₂ : OracleLog F numQueries}
    (hwf : OracleLogWellFormed l₂) (hext : OracleLogExtends l₁ l₂)
    {root : F} {d idx : ℕ} {val : F} {path : List F}
    (ho : AuthenticatedOpening l₁ root d idx val path) :
    AuthenticatedOpening l₂ root d idx val path := by
  induction ho with
  | leaf hlt hlu => exact .leaf hlt (fieldLookup_mono hwf hext hlu)
  | nodeLeft hlt _ hlu ih => exact .nodeLeft hlt ih (fieldLookup_mono hwf hext hlu)
  | nodeRight hge hlt _ hlu ih => exact .nodeRight hge hlt ih (fieldLookup_mono hwf hext hlu)

/-- Extracting an `AuthenticatedOpening` from any accepting `merkleVerifyHash` execution, together
with oracle well-formedness, log extension, and field-query count bound `≤ d + 1`. -/
theorem merkleVerifyHash_support [Fintype F] [Nonempty F] [DecidableEq F] :
    ∀ (d idx : ℕ) (val : F) (path : List F) (s s' : ChannelState F numQueries) (root : F),
      OracleLogWellFormed s.oracleLog →
      idx < 2 ^ d → path.length = d →
      some (root, s') ∈ (merkleVerifyHash d idx val path s).support →
      OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
        AuthenticatedOpening s'.oracleLog root d idx val path ∧
        s'.transcript = s.transcript ∧ s'.readPos = s.readPos ∧
        s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter ∧
        fieldQueryCount s'.oracleLog ≤ fieldQueryCount s.oracleLog + (d + 1) ∧
        batchQueryCount s'.oracleLog = batchQueryCount s.oracleLog
  | 0, idx, val, path, s, s', root, hwf, hidx, hlen, hmem => by
      cases path with
      | nil =>
          obtain ⟨hwf', hext', hlu', htr, hrp, hfs, hcc, hfq, hbq⟩ :=
            hashOracle_preserves_wf hwf hmem
          exact ⟨hwf', hext', .leaf (by simpa using hidx) hlu', htr, hrp, hfs, hcc, hfq, hbq⟩
      | cons _ _ => simp at hlen
  | d + 1, idx, val, path, s, s', root, hwf, hidx, hlen, hmem => by
      cases path with
      | nil => simp at hlen
      | cons sib rest =>
          have hrest_len : rest.length = d := by simpa using hlen
          simp only [merkleVerifyHash] at hmem
          split_ifs at hmem with hlt
          · rw [ProbStateM.mem_support_bind_some_iff] at hmem
            rcases hmem with ⟨hL, s₁, hs₁, hh⟩
            obtain ⟨hwf₁, hext₁, hoL, htr₁, hrp₁, hfs₁, hcc₁, hfq₁, hbq₁⟩ :=
              merkleVerifyHash_support d idx val rest s s₁ hL hwf hlt hrest_len hs₁
            obtain ⟨hwf', hext', hlu', htr', hrp', hfs', hcc', hfq', hbq'⟩ :=
              hashOracle_preserves_wf hwf₁ hh
            exact ⟨hwf', oracleLogExtends_trans hext₁ hext',
              .nodeLeft hlt (authenticatedOpening_mono hwf' hext' hoL) hlu',
              htr'.trans htr₁, hrp'.trans hrp₁, hfs'.trans hfs₁, hcc'.trans hcc₁,
              by omega, hbq'.trans hbq₁⟩
          · rw [ProbStateM.mem_support_bind_some_iff] at hmem
            rcases hmem with ⟨hR, s₁, hs₁, hh⟩
            have hge : 2 ^ d ≤ idx := Nat.le_of_not_lt hlt
            have hsub : idx - 2 ^ d < 2 ^ d := sub_pow_lt_pow hlt hidx
            obtain ⟨hwf₁, hext₁, hoR, htr₁, hrp₁, hfs₁, hcc₁, hfq₁, hbq₁⟩ :=
              merkleVerifyHash_support d (idx - 2 ^ d) val rest s s₁ hR hwf hsub hrest_len hs₁
            obtain ⟨hwf', hext', hlu', htr', hrp', hfs', hcc', hfq', hbq'⟩ :=
              hashOracle_preserves_wf hwf₁ hh
            exact ⟨hwf', oracleLogExtends_trans hext₁ hext',
              .nodeRight hge hidx (authenticatedOpening_mono hwf' hext' hoR) hlu',
              htr'.trans htr₁, hrp'.trans hrp₁, hfs'.trans hfs₁, hcc'.trans hcc₁,
              by omega, hbq'.trans hbq₁⟩

/-- Extracting an `AuthenticatedOpening` from any accepting `merkleCheck` execution. -/
theorem merkleCheck_support [Fintype F] [Nonempty F] [DecidableEq F]
    {root : F} {d idx : ℕ} {val : F} {path : List F} {s s' : ChannelState F numQueries}
    (hwf : OracleLogWellFormed s.oracleLog)
    (hmem : some ((), s') ∈ (merkleCheck root d idx val path s).support) :
    OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
      idx < 2 ^ d ∧ path.length = d ∧
      AuthenticatedOpening s'.oracleLog root d idx val path ∧
      s'.transcript = s.transcript ∧ s'.readPos = s.readPos ∧
      s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter ∧
      fieldQueryCount s'.oracleLog ≤ fieldQueryCount s.oracleLog + (d + 1) ∧
      batchQueryCount s'.oracleLog = batchQueryCount s.oracleLog := by
  rw [merkleCheck, ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨_, s₁, hassert₁, hmem₂⟩
  rw [ProbStateM.mem_support_assert_iff] at hassert₁
  rcases hassert₁ with ⟨⟨hidx, hlen⟩, heq₁⟩ | ⟨_, hnone⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq₁
    rcases heq₁ with ⟨-, rfl⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hmem₂
    rcases hmem₂ with ⟨h, s₂, hh, hassert₂⟩
    rw [ProbStateM.mem_support_assert_iff] at hassert₂
    rcases hassert₂ with ⟨rfl, heq₂⟩ | ⟨_, hnone⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at heq₂
      rcases heq₂ with ⟨-, rfl⟩
      obtain ⟨hwf', hext', ho, htr, hrp, hfs, hcc, hfq, hbq⟩ :=
        merkleVerifyHash_support d idx val path s₁ s' h hwf hidx hlen hh
      exact ⟨hwf', hext', hidx, hlen, ho, htr, hrp, hfs, hcc, hfq, hbq⟩
    · cases hnone
  · cases hnone

/-- **Merkle Partial-Opening Binding / Collision Reduction** (`Soundness/Soundness_Merkle.thy`,
`Soundness/Soundness_Partial_Merkle.thy`): two authenticated partial openings of the same root,
depth, and position to distinct leaf values imply `Cslib.RandomOracle.HasOutputCollision`. -/
theorem hasOutputCollision_of_inconsistent_openings [DecidableEq F]
    {log : OracleLog F numQueries} {root : F} {d idx : ℕ} {v₁ v₂ : F} {p₁ p₂ : List F}
    (ho₁ : AuthenticatedOpening log root d idx v₁ p₁)
    (ho₂ : AuthenticatedOpening log root d idx v₂ p₂)
    (hne : v₁ ≠ v₂) :
    HasOutputCollision (fieldPairs log) := by
  induction ho₁ generalizing p₂ with
  | @leaf root₀ v₁' idx₀ _ hlu₁ =>
      cases ho₂ with
      | leaf _ hlu₂ =>
          exact ⟨(.leaf v₁', root₀), mem_fieldPairs_iff.mpr (mem_of_fieldLookup_eq_some hlu₁),
            (.leaf v₂, root₀), mem_fieldPairs_iff.mpr (mem_of_fieldLookup_eq_some hlu₂),
            fun h ↦ hne (HashKey.leaf.inj h), rfl⟩
  | @nodeLeft root₀ hL₁ sib₁ v₁' d' idx' rest₁ hlt _ hlu₁ ih =>
      cases ho₂ with
      | @nodeLeft _ hL₂ sib₂ _ _ _ rest₂ _ hoL₂ hlu₂ =>
          by_cases heq : hL₁ = hL₂
          · subst heq
            exact ih hoL₂ hne
          · exact ⟨(.node hL₁ sib₁, root₀),
              mem_fieldPairs_iff.mpr (mem_of_fieldLookup_eq_some hlu₁),
              (.node hL₂ sib₂, root₀),
              mem_fieldPairs_iff.mpr (mem_of_fieldLookup_eq_some hlu₂),
              fun h ↦ heq (HashKey.node.inj h).1, rfl⟩
      | nodeRight hge _ _ _ => omega
  | @nodeRight root₀ hR₁ sib₁ v₁' d' idx' rest₁ hge _ _ hlu₁ ih =>
      cases ho₂ with
      | nodeLeft hlt _ _ => omega
      | @nodeRight _ hR₂ sib₂ _ _ _ rest₂ _ _ hoR₂ hlu₂ =>
          by_cases heq : hR₁ = hR₂
          · subst heq
            exact ih hoR₂ hne
          · exact ⟨(.node sib₁ hR₁, root₀),
              mem_fieldPairs_iff.mpr (mem_of_fieldLookup_eq_some hlu₁),
              (.node sib₂ hR₂, root₀),
              mem_fieldPairs_iff.mpr (mem_of_fieldLookup_eq_some hlu₂),
              fun h ↦ heq (HashKey.node.inj h).2, rfl⟩

/-- **Prefix Merkle Extraction Theorem**: under `¬ FreshHitsKnownLog`, every authenticated partial
opening of a root `root` already known in `rest` (or referenced by `ev`) at the split
`log = newer ++ ev :: rest` was already authenticated strictly inside `rest`. -/
theorem authenticatedOpening_of_prefix_not_freshHitsKnown [Zero F] [DecidableEq F]
    {newer rest : OracleLog F numQueries} {ev : OracleEvent F numQueries}
    (hwf : OracleLogWellFormed (newer ++ ev :: rest))
    (hclean : ¬ FreshHitsKnownLog (newer ++ ev :: rest))
    {root : F} {d idx : ℕ} {val : F} {path : List F}
    (ho : AuthenticatedOpening (newer ++ ev :: rest) root d idx val path)
    (hdep : root ∈ eventInputDigests ev ∨ root ∈ knownDigestsLog rest) :
    AuthenticatedOpening rest root d idx val path := by
  have hwf_rest : OracleLogWellFormed rest :=
    oracleLogWellFormed_of_append (newer := newer ++ [ev]) (by simpa [List.append_assoc] using hwf)
  induction ho with
  | @leaf root₀ val₀ idx₀ hlt hlu =>
      have hmem_rest :=
        causal_precedence_of_not_freshHitsKnown hclean (mem_of_fieldLookup_eq_some hlu) hdep
      exact .leaf hlt (fieldLookup_eq_some_of_mem hwf_rest hmem_rest)
  | @nodeLeft root₀ hL sib val₀ d' idx' pRest hlt _ hlu ih =>
      have hmem_rest :=
        causal_precedence_of_not_freshHitsKnown hclean (mem_of_fieldLookup_eq_some hlu) hdep
      have hL_known : hL ∈ knownDigestsLog rest :=
        eventDigests_subset_knownDigestsLog hmem_rest
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      exact .nodeLeft hlt (ih (Or.inr hL_known)) (fieldLookup_eq_some_of_mem hwf_rest hmem_rest)
  | @nodeRight root₀ hR sib val₀ d' idx' pRest hge hlt _ hlu ih =>
      have hmem_rest :=
        causal_precedence_of_not_freshHitsKnown hclean (mem_of_fieldLookup_eq_some hlu) hdep
      have hR_known : hR ∈ knownDigestsLog rest :=
        eventDigests_subset_knownDigestsLog hmem_rest
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      exact .nodeRight hge hlt (ih (Or.inr hR_known))
        (fieldLookup_eq_some_of_mem hwf_rest hmem_rest)

/-- Deterministic partial-opening table extraction from `(log, root, d)`: maps each index `i` to
an authenticated value under `(log, root, d)` when one exists, and `0` otherwise. -/
noncomputable def extractTable [Zero F] [DecidableEq F]
    (log : OracleLog F numQueries) (root : F) (d : ℕ) (i : Fin (2 ^ d)) : F := by
  classical
  exact if h : ∃ v path, AuthenticatedOpening log root d i.val v path then h.choose else 0

/-- Under `¬ FreshHitsKnownLog`, `extractTable log root d` agrees with every authenticated partial
opening of `(root, d)` in `log`. -/
theorem extractTable_eq_of_authenticatedOpening [Zero F] [DecidableEq F]
    {log : OracleLog F numQueries} (hwf : OracleLogWellFormed log)
    (hclean : ¬ FreshHitsKnownLog log)
    {root : F} {d : ℕ} {i : Fin (2 ^ d)} {val : F} {path : List F}
    (ho : AuthenticatedOpening log root d i.val val path) :
    extractTable log root d i = val := by
  classical
  have hex : ∃ v p, AuthenticatedOpening log root d i.val v p := ⟨val, path, ho⟩
  unfold extractTable
  simp only [hex, ↓reduceDIte]
  obtain ⟨p', ho'⟩ := hex.choose_spec
  by_contra hne
  exact not_hasOutputCollision_of_not_freshHitsKnown hwf hclean
    (hasOutputCollision_of_inconsistent_openings ho' ho hne)

/-- When no authenticated opening exists for `(root, d, i)` in `log`, `extractTable` returns `0`. -/
theorem extractTable_eq_zero_of_not_exists [Zero F] [DecidableEq F]
    {log : OracleLog F numQueries} {root : F} {d : ℕ} {i : Fin (2 ^ d)}
    (hno : ¬ ∃ v path, AuthenticatedOpening log root d i.val v path) :
    extractTable log root d i = 0 := by
  classical
  unfold extractTable
  simp only [hno, ↓reduceDIte]

private theorem merkleVerifyHash_log_len_le [Fintype F] [Nonempty F] [DecidableEq F]
    (val : F) :
    ∀ (m j : ℕ) (q : List F) (u v : ChannelState F numQueries) (r : F),
      some (r, v) ∈ (merkleVerifyHash m j val q u).support →
      v.oracleLog.length ≤ u.oracleLog.length + (m + 1)
  | 0, _, q, u, v, r, hsup => by
      cases q with
      | nil =>
          rw [merkleVerifyHash, mem_support_hashOracle_iff] at hsup
          rcases hsup with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rw [heq.2]; omega
          · simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rw [heq.2]; simp
      | cons _ _ => simp [merkleVerifyHash, ProbStateM.fail] at hsup
  | m' + 1, j, q, u, v, r, hsup => by
      cases q with
      | nil => simp [merkleVerifyHash, ProbStateM.fail] at hsup
      | cons sb rst =>
          simp only [merkleVerifyHash] at hsup
          split_ifs at hsup with hlt
          · rw [ProbStateM.mem_support_bind_some_iff] at hsup
            rcases hsup with ⟨h1, u1, hu1, hh⟩
            have hlen1 := merkleVerifyHash_log_len_le val m' j rst u u1 h1 hu1
            rw [mem_support_hashOracle_iff] at hh
            rcases hh with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
            · simp only [Option.some.injEq, Prod.mk.injEq] at heq
              rw [heq.2]; omega
            · simp only [Option.some.injEq, Prod.mk.injEq] at heq
              rw [heq.2]; simp; omega
          · rw [ProbStateM.mem_support_bind_some_iff] at hsup
            rcases hsup with ⟨h1, u1, hu1, hh⟩
            have hlen1 := merkleVerifyHash_log_len_le val m' (j - 2 ^ m') rst u u1 h1 hu1
            rw [mem_support_hashOracle_iff] at hh
            rcases hh with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
            · simp only [Option.some.injEq, Prod.mk.injEq] at heq
              rw [heq.2]; omega
            · simp only [Option.some.injEq, Prod.mk.injEq] at heq
              rw [heq.2]; simp; omega

/-- `merkleCheck` adds at most `d + 1` entries to `oracleLog`. -/
theorem merkleCheck_log_len_le [Fintype F] [Nonempty F] [DecidableEq F]
    {root : F} {d idx : ℕ} {val : F} {path : List F} {s s' : ChannelState F numQueries}
    (hmem : some ((), s') ∈ (merkleCheck root d idx val path s).support) :
    s'.oracleLog.length ≤ s.oracleLog.length + (d + 1) := by
  rw [merkleCheck, ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨_, s₁, hassert₁, hmem₂⟩
  rw [ProbStateM.mem_support_assert_iff] at hassert₁
  rcases hassert₁ with ⟨_, heq₁⟩ | ⟨_, hnone⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq₁
    rcases heq₁ with ⟨-, rfl⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hmem₂
    rcases hmem₂ with ⟨h, s₂, hh, hassert₂⟩
    rw [ProbStateM.mem_support_assert_iff] at hassert₂
    rcases hassert₂ with ⟨_, heq₂⟩ | ⟨_, hnone⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at heq₂
      rcases heq₂ with ⟨-, rfl⟩
      exact merkleVerifyHash_log_len_le val d idx path s₁ s' h hh
    · cases hnone
  · cases hnone

private theorem wpSuccess_merkleVerifyHash_freshHitsKnown_le
    [Zero F] [Fintype F] [Nonempty F] [DecidableEq F] (val : F) :
    ∀ (k idx' : ℕ) (p : List F) (st : ChannelState F numQueries),
      ¬ FreshHitsKnownLog st.oracleLog →
      wpSuccess (merkleVerifyHash k idx' val p) (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) st ≤
        ((k + 1 : ℕ) : ℝ≥0∞) *
          (((3 * (st.oracleLog.length + k) + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
  | 0, _, p, st, hcl => by
      cases p with
      | nil =>
          simpa [merkleVerifyHash] using wpSuccess_hashOracle_freshHitsKnown_le (.leaf val) st hcl
      | cons _ _ =>
          simp [merkleVerifyHash, wpSuccess, wpEvent_fail]
  | k' + 1, idx', p, st, hcl => by
      cases p with
      | nil => simp [merkleVerifyHash, wpSuccess, wpEvent_fail]
      | cons sib rest =>
          have hstep_comb : ∀ (subIdx : ℕ) (mkKey : F → HashKey F),
              wpSuccess (ProbStateM.bind (merkleVerifyHash k' subIdx val rest)
                (fun h ↦ hashOracle (mkKey h)))
                (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) st ≤
                ((k' + 1 + 1 : ℕ) : ℝ≥0∞) *
                  (((3 * (st.oracleLog.length + (k' + 1)) + 3 : ℕ) : ℝ≥0∞) /
                    (Fintype.card F : ℝ≥0∞)) := by
            intro subIdx mkKey
            refine (wpSuccess_bind_split_le _ _ (fun _ s₁ ↦ ¬ FreshHitsKnownLog s₁.oracleLog)
              (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) st
              (ε := ((3 * (st.oracleLog.length + (k' + 1)) + 3 : ℕ) : ℝ≥0∞) /
                (Fintype.card F : ℝ≥0∞)) ?_).trans ?_
            · intro h1 s₁ hs₁ hcl₁
              refine (wpSuccess_hashOracle_freshHitsKnown_le (mkKey h1) s₁ hcl₁).trans ?_
              have hl := merkleVerifyHash_log_len_le val k' subIdx rest st s₁ h1 hs₁
              exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
            · simp only [not_not]
              have hrec := wpSuccess_merkleVerifyHash_freshHitsKnown_le val k' subIdx rest st hcl
              have hmono :
                  ((3 * (st.oracleLog.length + k') + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
                    ((3 * (st.oracleLog.length + (k' + 1)) + 3 : ℕ) : ℝ≥0∞) /
                      (Fintype.card F : ℝ≥0∞) :=
                ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
              calc _ ≤ ((k' + 1 : ℕ) : ℝ≥0∞) *
                        (((3 * (st.oracleLog.length + k') + 3 : ℕ) : ℝ≥0∞) /
                          (Fintype.card F : ℝ≥0∞)) +
                        ((3 * (st.oracleLog.length + (k' + 1)) + 3 : ℕ) : ℝ≥0∞) /
                          (Fintype.card F : ℝ≥0∞) := add_le_add hrec le_rfl
                _ ≤ ((k' + 1 : ℕ) : ℝ≥0∞) *
                        (((3 * (st.oracleLog.length + (k' + 1)) + 3 : ℕ) : ℝ≥0∞) /
                          (Fintype.card F : ℝ≥0∞)) +
                        1 * (((3 * (st.oracleLog.length + (k' + 1)) + 3 : ℕ) : ℝ≥0∞) /
                          (Fintype.card F : ℝ≥0∞)) := by
                    rw [one_mul]; gcongr
                _ = ((k' + 1 + 1 : ℕ) : ℝ≥0∞) *
                        (((3 * (st.oracleLog.length + (k' + 1)) + 3 : ℕ) : ℝ≥0∞) /
                          (Fintype.card F : ℝ≥0∞)) := by
                    rw [← add_mul]; congr 1; push_cast; rfl
          simp only [merkleVerifyHash]
          split_ifs
          · exact hstep_comb idx' (fun hL ↦ .node hL sib)
          · exact hstep_comb (idx' - 2 ^ k') (fun hR ↦ .node sib hR)

/-- WP bound for `FreshHitsKnownLog` across `merkleCheck`. -/
theorem wpSuccess_merkleCheck_freshHitsKnown_le [Zero F] [Fintype F] [Nonempty F] [DecidableEq F]
    (root : F) (d idx : ℕ) (val : F) (path : List F) (s : ChannelState F numQueries)
    (hclean : ¬ FreshHitsKnownLog s.oracleLog) :
    wpSuccess (merkleCheck root d idx val path) (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
      ((d + 1 : ℕ) : ℝ≥0∞) *
        (((3 * (s.oracleLog.length + d) + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  unfold merkleCheck
  exact (wpSuccess_assert_bind_le _ _ _ s).trans <|
    (wpSuccess_bind_assert_le (merkleVerifyHash d idx val path) (fun h ↦ h = root)
      (fun s' ↦ FreshHitsKnownLog s'.oracleLog) s).trans
      (wpSuccess_merkleVerifyHash_freshHitsKnown_le val d idx path s hclean)

private theorem wpSuccess_merkleVerifyHash_prefixTarget_le [Fintype F] [Nonempty F] [DecidableEq F]
    (Pred : OracleLog F numQueries → HashKey F → F → Prop) [∀ l k, DecidablePred (Pred l k)]
    {B : ℕ} (hB : ∀ l k, (Finset.univ.filter (Pred l k)).card ≤ B) (val : F) :
    ∀ (k idx' : ℕ) (p : List F) (st : ChannelState F numQueries),
      ¬ PrefixTargetHitField Pred st.oracleLog →
      wpSuccess (merkleVerifyHash k idx' val p)
        (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) st ≤
        ((k + 1 : ℕ) : ℝ≥0∞) * ((B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
  | 0, _, p, st, hcl => by
      cases p with
      | nil =>
          simpa [merkleVerifyHash] using
            wpSuccess_hashOracle_prefixTarget_le Pred hB (.leaf val) st hcl
      | cons _ _ => simp [merkleVerifyHash, wpSuccess_fail]
  | k' + 1, idx', p, st, hcl => by
      cases p with
      | nil => simp [merkleVerifyHash, wpSuccess_fail]
      | cons sib rest =>
          have hcomb : ∀ (subIdx : ℕ) (mkKey : F → HashKey F),
              wpSuccess (ProbStateM.bind (merkleVerifyHash k' subIdx val rest)
                (fun h ↦ hashOracle (mkKey h)))
                (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) st ≤
                ((k' + 1 + 1 : ℕ) : ℝ≥0∞) * ((B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
            intro subIdx mkKey
            refine (wpSuccess_bind_split_le _ _
              (fun _ s₁ ↦ ¬ PrefixTargetHitField Pred s₁.oracleLog)
              (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) st
              (ε := (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
              (fun h1 s₁ _ hcl₁ ↦
                wpSuccess_hashOracle_prefixTarget_le Pred hB (mkKey h1) s₁ hcl₁)).trans ?_
            simp only [not_not]
            calc _ ≤ ((k' + 1 : ℕ) : ℝ≥0∞) * ((B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
                      1 * ((B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
                  rw [one_mul]
                  exact add_le_add
                    (wpSuccess_merkleVerifyHash_prefixTarget_le Pred hB val k' subIdx rest st hcl)
                    le_rfl
              _ = ((k' + 1 + 1 : ℕ) : ℝ≥0∞) * ((B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
                  rw [← add_mul]; congr 1; push_cast; rfl
          simp only [merkleVerifyHash]
          split_ifs
          · exact hcomb idx' (fun hL ↦ .node hL sib)
          · exact hcomb (idx' - 2 ^ k') (fun hR ↦ .node sib hR)

/-- WP bound for `PrefixTargetHitField` across `merkleCheck`. -/
theorem wpSuccess_merkleCheck_prefixTarget_le [Fintype F] [Nonempty F] [DecidableEq F]
    (Pred : OracleLog F numQueries → HashKey F → F → Prop) [∀ l k, DecidablePred (Pred l k)]
    {B : ℕ} (hB : ∀ l k, (Finset.univ.filter (Pred l k)).card ≤ B)
    (root : F) (d idx : ℕ) (val : F) (path : List F) (s : ChannelState F numQueries)
    (hclean : ¬ PrefixTargetHitField Pred s.oracleLog) :
    wpSuccess (merkleCheck root d idx val path)
      (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) s ≤
      ((d + 1 : ℕ) : ℝ≥0∞) * ((B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  unfold merkleCheck
  exact (wpSuccess_assert_bind_le _ _ _ s).trans <|
    (wpSuccess_bind_assert_le (merkleVerifyHash d idx val path) (fun h ↦ h = root)
      (fun s' ↦ PrefixTargetHitField Pred s'.oracleLog) s).trans
      (wpSuccess_merkleVerifyHash_prefixTarget_le Pred hB val d idx path s hclean)

/-- Zero-WP lifting across `merkleCheck` for any oracle-log event never triggered by leaf/node
`hashOracle` calls. -/
theorem wpSuccess_merkleCheck_zero_of_hash_zero [Fintype F] [Nonempty F] [DecidableEq F]
    {P : OracleLog F numQueries → Prop}
    (hleaf : ∀ x (u : ChannelState F numQueries), ¬ P u.oracleLog →
      wpSuccess (hashOracle (.leaf x)) (fun _ s' ↦ P s'.oracleLog) u = 0)
    (hnode : ∀ x y (u : ChannelState F numQueries), ¬ P u.oracleLog →
      wpSuccess (hashOracle (.node x y)) (fun _ s' ↦ P s'.oracleLog) u = 0)
    (root : F) (d idx : ℕ) (val : F) (path : List F) (s : ChannelState F numQueries)
    (hcl : ¬ P s.oracleLog) :
    wpSuccess (merkleCheck root d idx val path) (fun _ s' ↦ P s'.oracleLog) s = 0 := by
  have hmv : ∀ (k i : ℕ) (p : List F) (u : ChannelState F numQueries), ¬ P u.oracleLog →
      wpSuccess (merkleVerifyHash k i val p) (fun _ s' ↦ P s'.oracleLog) u = 0 := by
    intro k
    induction k with
    | zero =>
        intro _ p u hu
        cases p with
        | nil => simpa [merkleVerifyHash] using hleaf val u hu
        | cons _ _ => simp [merkleVerifyHash, wpSuccess_fail]
    | succ k ih =>
        intro i p u hu
        cases p with
        | nil => simp [merkleVerifyHash, wpSuccess_fail]
        | cons sib rest =>
            have hstep : ∀ (subIdx : ℕ) (mk : F → HashKey F),
                (∀ h (v : ChannelState F numQueries), ¬ P v.oracleLog →
                  wpSuccess (hashOracle (mk h)) (fun _ s' ↦ P s'.oracleLog) v = 0) →
                wpSuccess (ProbStateM.bind (merkleVerifyHash k subIdx val rest)
                  (fun h ↦ hashOracle (mk h))) (fun _ s' ↦ P s'.oracleLog) u = 0 := by
              intro subIdx mk hmk
              refine le_antisymm ?_ zero_le
              refine (wpSuccess_bind_split_le _ _ (fun _ u₁ ↦ ¬ P u₁.oracleLog)
                (fun _ s' ↦ P s'.oracleLog) u (ε := 0)
                (fun h u₁ _ hu₁ ↦ le_of_eq (hmk h u₁ hu₁))).trans ?_
              simp only [not_not, add_zero, ih subIdx rest u hu, le_refl]
            simp only [merkleVerifyHash]
            split_ifs
            · exact hstep i (fun hL ↦ .node hL sib) (fun hL v hv ↦ hnode hL sib v hv)
            · exact hstep (i - 2 ^ k) (fun hR ↦ .node sib hR) (fun hR v hv ↦ hnode sib hR v hv)
  refine le_antisymm ?_ zero_le
  unfold merkleCheck
  exact (wpSuccess_assert_bind_le _ _ _ s).trans <|
    (wpSuccess_bind_assert_le (merkleVerifyHash d idx val path) (fun h ↦ h = root)
      (fun s' ↦ P s'.oracleLog) s).trans (le_of_eq (hmv d idx path s hcl))

end MerkleOps

end Papers.arxiv_2608_01965
