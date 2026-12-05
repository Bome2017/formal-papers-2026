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

public import Papers.arxiv_2608_01965.AlgebraicSpec
public import Papers.arxiv_2608_01965.Merkle

/-!
# Executable STARK Prover, Verifier, and Staged Security Experiment

Formalizes the executable FRI commit/query subroutines, the complete STARK prover (`proverMonad`),
the single-source-of-truth STARK verifier (`verifyMonad`), the honest prover/verifier combined
execution (`starkExec`), and the staged adversarial security experiment
(`checkedStagedSecurityExperiment`, `checkedStagedAdversaryAcceptanceProbability`) corresponding
to `Core/Stark.thy`, `Soundness/Security_Experiment.thy`, and
`Soundness/Staged_Security_Experiment_Core.thy` of `arXiv:2608.01965` (Sections 3.5, 5, 6, and
Appendix D).

## Main definitions

* `Papers.arxiv_2608_01965.FRICommitState`, `FRIVerifierHeader`, `friCommitProver`,
  `friCommitVerifier`, `friQueryProver`, `friQueryVerifier`: executable 2-to-1 FRI phases built
  directly on `Cslib.Crypto.Protocols.FRI.fold2`, `fold2Fiber`, and `cosetEval`.
* `Papers.arxiv_2608_01965.proverMonad`, `verifyMonad`, `starkExec`: executable STARK prover,
  verifier, and honest combined execution (`prover_monad`, `verify_monad`, `exec`).
* `Papers.arxiv_2608_01965.adversaryInitialState`, `checkedStagedSecurityExperiment`,
  `checkedStagedAdversaryAcceptanceProbability`: staged soundness security experiment.
* `Papers.arxiv_2608_01965.verifierFieldQueryBudget`: explicit deterministic upper bound on the
  number of field-oracle queries performed by `verifyMonad`.

## Main results

* `verifyMonad_query_bounds`: every accepting run of `verifyMonad` preserves `OracleLogWellFormed`,
  extends the oracle log monotonically, adds at most `verifierFieldQueryBudget` field-oracle
  queries, and adds at most `1` query-batch oracle call.
-/

public section

namespace Papers.arxiv_2608_01965

open scoped BigOperators ENNReal
open Cslib.Crypto.Protocols.FRI

/-! ### Executable 2-to-1 FRI commit and query subroutines -/

section FRISubroutines

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

/-- Reindex a `2 ^ (d - j)`-element table as `Fin (2 * 2 ^ (d - (j + 1))) → F` for `j < d`. -/
@[expose] def reindexFriHalf {d j : ℕ} (hj : j < d) (tbl : Fin (2 ^ (d - j)) → F) :
    Fin (2 * 2 ^ (d - (j + 1))) → F :=
  fun i ↦ tbl ⟨i.val, by
    have hpow : 2 * 2 ^ (d - (j + 1)) = 2 ^ (d - j) := by
      rw [← pow_succ', show d - (j + 1) + 1 = d - j by omega]
    omega⟩

omit [Field F] [Fintype F] [DecidableEq F] in
theorem reindexFriHalf_apply {d j : ℕ} (hj : j < d) (tbl : Fin (2 ^ (d - j)) → F)
    (i : Fin (2 * 2 ^ (d - (j + 1)))) (hlt : i.val < 2 ^ (d - j)) :
    reindexFriHalf hj tbl i = tbl ⟨i.val, hlt⟩ := rfl

/-- One 2-to-1 FRI folding step from layer `j` (coset `cosetEval shift h d j`) to layer `j + 1`
(coset `cosetEval shift h d (j + 1)`) using `Cslib.Crypto.Protocols.FRI.fold2`. -/
@[expose] def friFoldLayer (shift h : F) {d j : ℕ} (hj : j < d)
    (tbl : Fin (2 ^ (d - j)) → F) (β : F) : Fin (2 ^ (d - (j + 1))) → F :=
  fold2 (shift ^ (2 ^ j)) (h ^ (2 ^ j)) (reindexFriHalf hj tbl) β

omit [Fintype F] [DecidableEq F] in
theorem friFoldLayer_apply (shift h : F) {d j : ℕ} (hj : j < d)
    (tbl : Fin (2 ^ (d - j)) → F) (β : F) (i : Fin (2 ^ (d - (j + 1)))) :
    friFoldLayer shift h hj tbl β i =
      fold2 (shift ^ (2 ^ j)) (h ^ (2 ^ j)) (reindexFriHalf hj tbl) β i := rfl

/-- Prover-side FRI commitment state after `k` folding rounds (`k ≤ d`). -/
structure FRICommitState (F : Type) (d k : ℕ) where
  /-- Committed evaluation tables for rounds `0, ..., k`. -/
  layers : ∀ j : Fin (k + 1), Fin (2 ^ (d - j.val)) → F
  /-- Created Merkle trees for rounds `0, ..., k`. -/
  trees : Fin (k + 1) → MerkleTree F
  /-- Fiat–Shamir folding challenges for rounds `0, ..., k - 1`. -/
  challenges : Fin k → F

/-- Verifier-side FRI commitment header read after `k` folding rounds. -/
structure FRIVerifierHeader (F : Type) (k : ℕ) where
  /-- Committed Merkle roots for rounds `0, ..., k`. -/
  roots : Fin (k + 1) → F
  /-- Fiat–Shamir folding challenges for rounds `0, ..., k - 1`. -/
  challenges : Fin k → F

/-- Extend a `Fin (k + 1)`-indexed dependent family by appending a value at `Fin.last (k + 1)`. -/
@[expose] def snocDep {k : ℕ} {α : Fin (k + 2) → Type*}
    (f : ∀ j : Fin (k + 1), α j.castSucc) (x : α (Fin.last (k + 1))) :
    ∀ j : Fin (k + 2), α j :=
  Fin.lastCases x f

theorem snocDep_last {k : ℕ} {α : Fin (k + 2) → Type*}
    (f : ∀ j : Fin (k + 1), α j.castSucc) (x : α (Fin.last (k + 1))) :
    snocDep f x (Fin.last (k + 1)) = x :=
  Fin.lastCases_last

theorem snocDep_castSucc {k : ℕ} {α : Fin (k + 2) → Type*}
    (f : ∀ j : Fin (k + 1), α j.castSucc) (x : α (Fin.last (k + 1))) (j : Fin (k + 1)) :
    snocDep f x j.castSucc = f j :=
  Fin.lastCases_castSucc j

/-- Extend a `Fin k → α` family by appending `x` at `Fin.last k`. -/
@[expose] def snocFin {k : ℕ} {α : Type*} (f : Fin k → α) (x : α) : Fin (k + 1) → α :=
  Fin.lastCases x f

theorem snocFin_last {k : ℕ} {α : Type*} (f : Fin k → α) (x : α) :
    snocFin f x (Fin.last k) = x :=
  Fin.lastCases_last

theorem snocFin_castSucc {k : ℕ} {α : Type*} (f : Fin k → α) (x : α) (j : Fin k) :
    snocFin f x j.castSucc = f j :=
  Fin.lastCases_castSucc j

/-- Prover FRI commit loop for `k ≤ d` folding rounds starting from committed layer-0 table
`(tbl0, tree0)`. -/
@[expose] noncomputable def friCommitLoopProver (shift h : F) {d : ℕ}
    (tbl0 : Fin (2 ^ d) → F) (tree0 : MerkleTree F) :
    (k : ℕ) → k ≤ d → ProbStateM (ChannelState F numQueries) (FRICommitState F d k)
  | 0, _ =>
      ProbStateM.ret
        { layers := fun j ↦
            have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
            fun i ↦ tbl0 ⟨i.val, by simpa [hj] using i.isLt⟩
          trees := fun _ ↦ tree0
          challenges := Fin.elim0 }
  | k + 1, hk =>
      ProbStateM.bind (friCommitLoopProver shift h tbl0 tree0 k (Nat.le_of_succ_le hk)) fun st ↦
        ProbStateM.bind challenge fun β ↦
          ProbStateM.bind (absorb β) fun _ ↦
            let nextTbl := friFoldLayer shift h (Nat.lt_of_succ_le hk)
              (st.layers (Fin.last k)) β
            ProbStateM.bind (merkleCreateRec (d - (k + 1)) nextTbl) fun nextTree ↦
              ProbStateM.bind (send nextTree.rootHash) fun _ ↦
                ProbStateM.bind (absorb nextTree.rootHash) fun _ ↦
                  ProbStateM.ret
                    { layers := snocDep (α := fun j : Fin (k + 2) ↦ Fin (2 ^ (d - j.val)) → F)
                        st.layers nextTbl
                      trees := snocFin st.trees nextTree
                      challenges := snocFin st.challenges β }

/-- Full prover FRI commitment phase (`r` folding rounds followed by sending and absorbing the
final constant value). -/
@[expose] noncomputable def friCommitProver (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (tbl0 : Fin (2 ^ d) → F) (tree0 : MerkleTree F) :
    ProbStateM (ChannelState F numQueries) (FRICommitState F d r × F) :=
  ProbStateM.bind (friCommitLoopProver shift h tbl0 tree0 r hr) fun st ↦
    let finalVal := st.layers (Fin.last r) ⟨0, Nat.pow_pos (by omega)⟩
    ProbStateM.bind (send finalVal) fun _ ↦
      ProbStateM.bind (absorb finalVal) fun _ ↦
        ProbStateM.ret (st, finalVal)

/-- Verifier FRI commit loop reading `k` layer roots and deriving the `k` folding challenges. -/
@[expose] noncomputable def friCommitLoopVerifier (root0 : F) :
    (k : ℕ) → ProbStateM (ChannelState F numQueries) (FRIVerifierHeader F k)
  | 0 =>
      ProbStateM.ret
        { roots := fun _ ↦ root0
          challenges := Fin.elim0 }
  | k + 1 =>
      ProbStateM.bind (friCommitLoopVerifier root0 k) fun hdr ↦
        ProbStateM.bind challenge fun β ↦
          ProbStateM.bind (absorb β) fun _ ↦
            ProbStateM.bind read fun nextRoot ↦
              ProbStateM.bind (absorb nextRoot) fun _ ↦
                ProbStateM.ret
                  { roots := snocFin hdr.roots nextRoot
                    challenges := snocFin hdr.challenges β }

/-- Full verifier FRI commitment phase reading `r` layer roots and the final constant value. -/
@[expose] noncomputable def friCommitVerifier (root0 : F) (r : ℕ) :
    ProbStateM (ChannelState F numQueries) (FRIVerifierHeader F r × F) :=
  ProbStateM.bind (friCommitLoopVerifier root0 r) fun hdr ↦
    ProbStateM.bind read fun finalVal ↦
      ProbStateM.bind (absorb finalVal) fun _ ↦
        ProbStateM.ret (hdr, finalVal)

/-- Send one Merkle opening `(val, path)` to the transcript. -/
@[expose] noncomputable def sendOpening (val : F) (path : List F) :
    ProbStateM (ChannelState F numQueries) Unit :=
  ProbStateM.bind (send val) fun _ ↦ sendList path

/-- Read one Merkle opening `(val, path)` of depth `d` from the transcript and check it against
`root` at index `idx`. -/
@[expose] noncomputable def readAndCheckOpening (root : F) (d idx : ℕ) :
    ProbStateM (ChannelState F numQueries) F :=
  ProbStateM.bind read fun val ↦
    ProbStateM.bind (readList d) fun path ↦
      ProbStateM.bind (merkleCheck root d idx val path) fun _ ↦
        ProbStateM.ret val

/-- Prover FRI query-opening loop for rounds `0, ..., k - 1` along the powering chain of starting
index `q : Fin (2 ^ d)`. -/
@[expose] noncomputable def friQueryLoopProver {d r : ℕ} (hr : r ≤ d)
    (st : FRICommitState F d r) (q : Fin (2 ^ d)) :
    (k : ℕ) → k ≤ r → ProbStateM (ChannelState F numQueries) Unit
  | 0, _ => ProbStateM.ret ()
  | k + 1, hk =>
      ProbStateM.bind (friQueryLoopProver hr st q k (Nat.le_of_succ_le hk)) fun _ ↦
        let halfSize : ℕ := 2 ^ (d - (k + 1))
        let hHalfPos : 0 < halfSize := Nat.pow_pos (by omega)
        let halfIdx : ℕ := q.val % halfSize
        have hHalfLt : halfIdx < halfSize := Nat.mod_lt _ hHalfPos
        have hPowEq : 2 * halfSize = 2 ^ (d - k) := by
          change 2 * 2 ^ (d - (k + 1)) = 2 ^ (d - k)
          rw [← pow_succ', show d - (k + 1) + 1 = d - k by omega]
        let posFin : Fin (2 ^ (d - k)) := ⟨halfIdx, by omega⟩
        let negFin : Fin (2 ^ (d - k)) := ⟨halfIdx + halfSize, by omega⟩
        let nextFin : Fin (2 ^ (d - (k + 1))) := ⟨halfIdx, hHalfLt⟩
        let jCur : Fin (r + 1) := ⟨k, by omega⟩
        let jNext : Fin (r + 1) := ⟨k + 1, by omega⟩
        let vPos := st.layers jCur posFin
        let pPos := merkleOpen (d - k) (st.trees jCur) posFin
        let vNeg := st.layers jCur negFin
        let pNeg := merkleOpen (d - k) (st.trees jCur) negFin
        let vNext := st.layers jNext nextFin
        let pNext := merkleOpen (d - (k + 1)) (st.trees jNext) nextFin
        ProbStateM.bind (sendOpening vPos pPos) fun _ ↦
          ProbStateM.bind (sendOpening vNeg pNeg) fun _ ↦
            sendOpening vNext pNext

/-- Full prover FRI query-opening phase for starting index `q`: opens all `r` folding rounds plus
the final layer entry at `q % 2 ^ (d - r)`. -/
@[expose] noncomputable def friQueryProver {d r : ℕ} (hr : r ≤ d)
    (st : FRICommitState F d r) (q : Fin (2 ^ d)) :
    ProbStateM (ChannelState F numQueries) Unit :=
  ProbStateM.bind (friQueryLoopProver hr st q r le_rfl) fun _ ↦
    let finalIdx : Fin (2 ^ (d - r)) := ⟨q.val % 2 ^ (d - r), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
    sendOpening (st.layers (Fin.last r) finalIdx)
      (merkleOpen (d - r) (st.trees (Fin.last r)) finalIdx)

/-- Verifier FRI query-check loop for rounds `0, ..., k - 1` along the powering chain of starting
index `q : Fin (2 ^ d)`. -/
@[expose] noncomputable def friQueryLoopVerifier (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (hdr : FRIVerifierHeader F r) (q : Fin (2 ^ d)) :
    (k : ℕ) → k ≤ r → ProbStateM (ChannelState F numQueries) Unit
  | 0, _ => ProbStateM.ret ()
  | k + 1, hk =>
      ProbStateM.bind (friQueryLoopVerifier shift h hr hdr q k (Nat.le_of_succ_le hk)) fun _ ↦
        let halfSize : ℕ := 2 ^ (d - (k + 1))
        let hHalfPos : 0 < halfSize := Nat.pow_pos (by omega)
        let halfIdx : ℕ := q.val % halfSize
        have hHalfLt : halfIdx < halfSize := Nat.mod_lt _ hHalfPos
        have hPowEq : 2 * halfSize = 2 ^ (d - k) := by
          change 2 * 2 ^ (d - (k + 1)) = 2 ^ (d - k)
          rw [← pow_succ', show d - (k + 1) + 1 = d - k by omega]
        let posIdx : ℕ := halfIdx
        let negIdx : ℕ := halfIdx + halfSize
        let jCur : Fin (r + 1) := ⟨k, by omega⟩
        let jNext : Fin (r + 1) := ⟨k + 1, by omega⟩
        let jChal : Fin r := ⟨k, hk⟩
        let xPos : F := cosetEval shift h d k ⟨posIdx, by omega⟩
        ProbStateM.bind (readAndCheckOpening (hdr.roots jCur) (d - k) posIdx) fun vPos ↦
          ProbStateM.bind (readAndCheckOpening (hdr.roots jCur) (d - k) negIdx) fun vNeg ↦
            ProbStateM.bind (readAndCheckOpening (hdr.roots jNext) (d - (k + 1)) halfIdx)
              fun vNext ↦
                ProbStateM.assert (vNext = fold2Fiber vPos vNeg xPos (hdr.challenges jChal))

/-- Full verifier FRI query-check phase for starting index `q`: verifies all `r` local 2-to-1
folding equations and checks the final layer opening equals `finalVal`. -/
@[expose] noncomputable def friQueryVerifier (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (hdr : FRIVerifierHeader F r) (finalVal : F) (q : Fin (2 ^ d)) :
    ProbStateM (ChannelState F numQueries) Unit :=
  ProbStateM.bind (friQueryLoopVerifier shift h hr hdr q r le_rfl) fun _ ↦
    let finalIdx : ℕ := q.val % 2 ^ (d - r)
    ProbStateM.bind (readAndCheckOpening (hdr.roots (Fin.last r)) (d - r) finalIdx) fun vFinal ↦
      ProbStateM.assert (vFinal = finalVal)

theorem friCommitLoopProver_zero (shift h : F) {d : ℕ} (tbl0 : Fin (2 ^ d) → F)
    (tree0 : MerkleTree F) (hk : 0 ≤ d) :
    friCommitLoopProver (numQueries := numQueries) shift h tbl0 tree0 0 hk =
      ProbStateM.ret
        { layers := fun j ↦
            have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
            fun i ↦ tbl0 ⟨i.val, by simpa [hj] using i.isLt⟩
          trees := fun _ ↦ tree0
          challenges := Fin.elim0 } := rfl

theorem friCommitLoopProver_succ (shift h : F) {d k : ℕ} (tbl0 : Fin (2 ^ d) → F)
    (tree0 : MerkleTree F) (hk : k + 1 ≤ d) :
    friCommitLoopProver (numQueries := numQueries) shift h tbl0 tree0 (k + 1) hk =
      ProbStateM.bind (friCommitLoopProver shift h tbl0 tree0 k (Nat.le_of_succ_le hk)) fun st ↦
        ProbStateM.bind challenge fun β ↦
          ProbStateM.bind (absorb β) fun _ ↦
            let nextTbl := friFoldLayer shift h (Nat.lt_of_succ_le hk)
              (st.layers (Fin.last k)) β
            ProbStateM.bind (merkleCreateRec (d - (k + 1)) nextTbl) fun nextTree ↦
              ProbStateM.bind (send nextTree.rootHash) fun _ ↦
                ProbStateM.bind (absorb nextTree.rootHash) fun _ ↦
                  ProbStateM.ret
                    { layers := snocDep (α := fun j : Fin (k + 2) ↦ Fin (2 ^ (d - j.val)) → F)
                        st.layers nextTbl
                      trees := snocFin st.trees nextTree
                      challenges := snocFin st.challenges β } := rfl

theorem friCommitProver_eq (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (tbl0 : Fin (2 ^ d) → F) (tree0 : MerkleTree F) :
    friCommitProver (numQueries := numQueries) shift h hr tbl0 tree0 =
      ProbStateM.bind (friCommitLoopProver shift h tbl0 tree0 r hr) fun st ↦
        let finalVal := st.layers (Fin.last r) ⟨0, Nat.pow_pos (by omega)⟩
        ProbStateM.bind (send finalVal) fun _ ↦
          ProbStateM.bind (absorb finalVal) fun _ ↦
            ProbStateM.ret (st, finalVal) := rfl

theorem friCommitLoopVerifier_zero (root0 : F) :
    friCommitLoopVerifier (numQueries := numQueries) root0 0 =
      ProbStateM.ret
        { roots := fun _ ↦ root0
          challenges := Fin.elim0 } := rfl

theorem friCommitLoopVerifier_succ (root0 : F) (k : ℕ) :
    friCommitLoopVerifier (numQueries := numQueries) root0 (k + 1) =
      ProbStateM.bind (friCommitLoopVerifier root0 k) fun hdr ↦
        ProbStateM.bind challenge fun β ↦
          ProbStateM.bind (absorb β) fun _ ↦
            ProbStateM.bind read fun nextRoot ↦
              ProbStateM.bind (absorb nextRoot) fun _ ↦
                ProbStateM.ret
                  { roots := snocFin hdr.roots nextRoot
                    challenges := snocFin hdr.challenges β } := rfl

theorem friCommitVerifier_eq (root0 : F) (r : ℕ) :
    friCommitVerifier (numQueries := numQueries) root0 r =
      ProbStateM.bind (friCommitLoopVerifier root0 r) fun hdr ↦
        ProbStateM.bind read fun finalVal ↦
          ProbStateM.bind (absorb finalVal) fun _ ↦
            ProbStateM.ret (hdr, finalVal) := rfl

omit [Field F] [Fintype F] [DecidableEq F] in
theorem sendOpening_apply (val : F) (path : List F) (s : ChannelState F numQueries) :
    sendOpening val path s =
      PMF.pure (some ((), { s with transcript := s.transcript ++ val :: path })) := by
  simp [sendOpening, ProbStateM.bind_apply, send_apply, sendList_apply, List.append_assoc]

theorem readAndCheckOpening_eq (root : F) (d idx : ℕ) :
    readAndCheckOpening (numQueries := numQueries) root d idx =
      ProbStateM.bind read fun val ↦
        ProbStateM.bind (readList d) fun path ↦
          ProbStateM.bind (merkleCheck root d idx val path) fun _ ↦
            ProbStateM.ret val := rfl

omit [Field F] [Fintype F] [DecidableEq F] in
theorem friQueryLoopProver_zero {d r : ℕ} (hr : r ≤ d)
    (st : FRICommitState F d r) (q : Fin (2 ^ d)) (hk : 0 ≤ r) :
    friQueryLoopProver (numQueries := numQueries) hr st q 0 hk = ProbStateM.ret () := rfl

omit [Field F] [Fintype F] [DecidableEq F] in
theorem friQueryLoopProver_succ {d r k : ℕ} (hr : r ≤ d)
    (st : FRICommitState F d r) (q : Fin (2 ^ d)) (hk : k + 1 ≤ r) :
    friQueryLoopProver (numQueries := numQueries) hr st q (k + 1) hk =
      ProbStateM.bind (friQueryLoopProver hr st q k (Nat.le_of_succ_le hk)) fun _ ↦
        let halfSize : ℕ := 2 ^ (d - (k + 1))
        let hHalfPos : 0 < halfSize := Nat.pow_pos (by omega)
        let halfIdx : ℕ := q.val % halfSize
        have hHalfLt : halfIdx < halfSize := Nat.mod_lt _ hHalfPos
        have hPowEq : 2 * halfSize = 2 ^ (d - k) := by
          change 2 * 2 ^ (d - (k + 1)) = 2 ^ (d - k)
          rw [← pow_succ', show d - (k + 1) + 1 = d - k by omega]
        let posFin : Fin (2 ^ (d - k)) := ⟨halfIdx, by omega⟩
        let negFin : Fin (2 ^ (d - k)) := ⟨halfIdx + halfSize, by omega⟩
        let nextFin : Fin (2 ^ (d - (k + 1))) := ⟨halfIdx, hHalfLt⟩
        let jCur : Fin (r + 1) := ⟨k, by omega⟩
        let jNext : Fin (r + 1) := ⟨k + 1, by omega⟩
        let vPos := st.layers jCur posFin
        let pPos := merkleOpen (d - k) (st.trees jCur) posFin
        let vNeg := st.layers jCur negFin
        let pNeg := merkleOpen (d - k) (st.trees jCur) negFin
        let vNext := st.layers jNext nextFin
        let pNext := merkleOpen (d - (k + 1)) (st.trees jNext) nextFin
        ProbStateM.bind (sendOpening vPos pPos) fun _ ↦
          ProbStateM.bind (sendOpening vNeg pNeg) fun _ ↦
            sendOpening vNext pNext := rfl

omit [Field F] [Fintype F] [DecidableEq F] in
theorem friQueryProver_eq {d r : ℕ} (hr : r ≤ d)
    (st : FRICommitState F d r) (q : Fin (2 ^ d)) :
    friQueryProver (numQueries := numQueries) hr st q =
      ProbStateM.bind (friQueryLoopProver hr st q r le_rfl) fun _ ↦
        let finalIdx : Fin (2 ^ (d - r)) :=
          ⟨q.val % 2 ^ (d - r), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
        sendOpening (st.layers (Fin.last r) finalIdx)
          (merkleOpen (d - r) (st.trees (Fin.last r)) finalIdx) := rfl

theorem friQueryLoopVerifier_zero (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (hdr : FRIVerifierHeader F r) (q : Fin (2 ^ d)) (hk : 0 ≤ r) :
    friQueryLoopVerifier (numQueries := numQueries) shift h hr hdr q 0 hk =
      ProbStateM.ret () := rfl

theorem friQueryLoopVerifier_succ (shift h : F) {d r k : ℕ} (hr : r ≤ d)
    (hdr : FRIVerifierHeader F r) (q : Fin (2 ^ d)) (hk : k + 1 ≤ r) :
    friQueryLoopVerifier (numQueries := numQueries) shift h hr hdr q (k + 1) hk =
      ProbStateM.bind (friQueryLoopVerifier shift h hr hdr q k (Nat.le_of_succ_le hk)) fun _ ↦
        let halfSize : ℕ := 2 ^ (d - (k + 1))
        let hHalfPos : 0 < halfSize := Nat.pow_pos (by omega)
        let halfIdx : ℕ := q.val % halfSize
        have hHalfLt : halfIdx < halfSize := Nat.mod_lt _ hHalfPos
        have hPowEq : 2 * halfSize = 2 ^ (d - k) := by
          change 2 * 2 ^ (d - (k + 1)) = 2 ^ (d - k)
          rw [← pow_succ', show d - (k + 1) + 1 = d - k by omega]
        let posIdx : ℕ := halfIdx
        let negIdx : ℕ := halfIdx + halfSize
        let jCur : Fin (r + 1) := ⟨k, by omega⟩
        let jNext : Fin (r + 1) := ⟨k + 1, by omega⟩
        let jChal : Fin r := ⟨k, hk⟩
        let xPos : F := cosetEval shift h d k ⟨posIdx, by omega⟩
        ProbStateM.bind (readAndCheckOpening (hdr.roots jCur) (d - k) posIdx) fun vPos ↦
          ProbStateM.bind (readAndCheckOpening (hdr.roots jCur) (d - k) negIdx) fun vNeg ↦
            ProbStateM.bind (readAndCheckOpening (hdr.roots jNext) (d - (k + 1)) halfIdx)
              fun vNext ↦
                ProbStateM.assert (vNext = fold2Fiber vPos vNeg xPos (hdr.challenges jChal)) := rfl

theorem friQueryVerifier_eq (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (hdr : FRIVerifierHeader F r) (finalVal : F) (q : Fin (2 ^ d)) :
    friQueryVerifier (numQueries := numQueries) shift h hr hdr finalVal q =
      ProbStateM.bind (friQueryLoopVerifier shift h hr hdr q r le_rfl) fun _ ↦
        let finalIdx : ℕ := q.val % 2 ^ (d - r)
        ProbStateM.bind (readAndCheckOpening (hdr.roots (Fin.last r)) (d - r) finalIdx)
          fun vFinal ↦ ProbStateM.assert (vFinal = finalVal) := rfl

end FRISubroutines

/-! ### Complete executable STARK prover, verifier, and security experiment -/

section StarkProtocol

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  (dom : StarkDomain F) {numSteps : ℕ} (spec : StarkSpec F dom numSteps)
  (sampler : QuerySampler F) (numQueries : ℕ)

/-- Open `numSteps` shifted trace values at query position `q` (`(q + s * scaleFactor) % evalLen`)
and send them to the transcript. -/
@[expose] noncomputable def openTraceStepsProver
    (traceTbl : Fin dom.evalLen → F) (traceTree : MerkleTree F) (q : Fin dom.evalLen) :
    (k : ℕ) → ProbStateM (ChannelState F numQueries) Unit
  | 0 => ProbStateM.ret ()
  | k + 1 =>
      ProbStateM.bind (openTraceStepsProver traceTbl traceTree q k) fun _ ↦
        let idx := dom.shiftedIdx q k
        sendOpening (traceTbl idx) (merkleOpen dom.logEvalLen traceTree idx)

/-- Read and Merkle-verify `k` shifted trace values at query position `q`, returning them as a
`Fin k → F` vector. -/
@[expose] noncomputable def readTraceStepsVerifier (traceRoot : F) (q : Fin dom.evalLen) :
    (k : ℕ) → ProbStateM (ChannelState F numQueries) (Fin k → F)
  | 0 => ProbStateM.ret Fin.elim0
  | k + 1 =>
      ProbStateM.bind (readTraceStepsVerifier traceRoot q k) fun prev ↦
        let idx := dom.shiftedIdx q k
        ProbStateM.bind (readAndCheckOpening traceRoot dom.logEvalLen idx.val) fun v ↦
          ProbStateM.ret (snocFin prev v)

/-- Execute prover query-opening steps for the first `k ≤ numQueries` sampled queries. -/
@[expose] noncomputable def proverQueryLoop
    (traceTbl compTbl : Fin dom.evalLen → F) (traceTree compTree : MerkleTree F)
    (tFri : FRICommitState F dom.logEvalLen dom.logTraceLen)
    (cFri : FRICommitState F dom.logEvalLen spec.compDegLog)
    (rawQs : Fin numQueries → F) :
    (k : ℕ) → k ≤ numQueries → ProbStateM (ChannelState F numQueries) Unit
  | 0, _ => ProbStateM.ret ()
  | k + 1, hk =>
      ProbStateM.bind (proverQueryLoop traceTbl compTbl traceTree compTree tFri cFri rawQs k
          (Nat.le_of_succ_le hk)) fun _ ↦
        let q := sampler.projectQuery dom.evalLen_pos (rawQs ⟨k, hk⟩)
        ProbStateM.bind (openTraceStepsProver dom numQueries traceTbl traceTree q numSteps) fun _ ↦
          ProbStateM.bind (sendOpening (compTbl q) (merkleOpen dom.logEvalLen compTree q)) fun _ ↦
            ProbStateM.bind (friQueryProver dom.hLogLe tFri q) fun _ ↦
              friQueryProver spec.hCompLogLe cFri q

/-- Execute verifier query-check steps for the first `k ≤ numQueries` sampled queries. -/
@[expose] noncomputable def verifierQueryLoop
    (traceRoot compRoot α : F)
    (tHdr : FRIVerifierHeader F dom.logTraceLen) (tFinal : F)
    (cHdr : FRIVerifierHeader F spec.compDegLog) (cFinal : F)
    (rawQs : Fin numQueries → F) :
    (k : ℕ) → k ≤ numQueries → ProbStateM (ChannelState F numQueries) Unit
  | 0, _ => ProbStateM.ret ()
  | k + 1, hk =>
      ProbStateM.bind (verifierQueryLoop traceRoot compRoot α tHdr tFinal cHdr cFinal rawQs k
          (Nat.le_of_succ_le hk)) fun _ ↦
        let q := sampler.projectQuery dom.evalLen_pos (rawQs ⟨k, hk⟩)
        ProbStateM.bind (readTraceStepsVerifier dom numQueries traceRoot q numSteps) fun tVals ↦
          ProbStateM.bind (readAndCheckOpening compRoot dom.logEvalLen q.val) fun cVal ↦
            ProbStateM.bind (ProbStateM.assert (cVal = verifierAirRhs spec α q tVals)) fun _ ↦
              ProbStateM.bind (friQueryVerifier dom.shift dom.h dom.hLogLe tHdr tFinal q) fun _ ↦
                friQueryVerifier dom.shift dom.h spec.hCompLogLe cHdr cFinal q

/-- **Executable STARK prover** (`Core/Stark.thy: prover_monad`, Appendix D). -/
@[expose] noncomputable def proverMonad (T : Polynomial F) :
    ProbStateM (ChannelState F numQueries) Unit :=
  let traceTbl : Fin dom.evalLen → F := dom.evalTable T
  ProbStateM.bind (merkleCreateRec dom.logEvalLen traceTbl) fun traceTree ↦
    ProbStateM.bind (send traceTree.rootHash) fun _ ↦
      ProbStateM.bind (absorb traceTree.rootHash) fun _ ↦
        ProbStateM.bind challenge fun α ↦
          ProbStateM.bind (absorb α) fun _ ↦
            let compTbl : Fin dom.evalLen → F := dom.evalTable (compositionPoly spec T α)
            ProbStateM.bind (merkleCreateRec dom.logEvalLen compTbl) fun compTree ↦
              ProbStateM.bind (send compTree.rootHash) fun _ ↦
                ProbStateM.bind (absorb compTree.rootHash) fun _ ↦
                  ProbStateM.bind (friCommitProver dom.shift dom.h dom.hLogLe traceTbl traceTree)
                    fun tPair ↦
                      ProbStateM.bind
                        (friCommitProver dom.shift dom.h spec.hCompLogLe compTbl compTree)
                        fun cPair ↦
                          ProbStateM.bind getQueryBatch fun rawQs ↦
                            proverQueryLoop dom spec sampler numQueries traceTbl compTbl
                              traceTree compTree tPair.1 cPair.1 rawQs numQueries le_rfl

/-- **Executable STARK verifier** (`Core/Stark.thy: verify_monad`, Appendix D), used as the single
source of truth for both completeness and soundness. -/
@[expose] noncomputable def verifyMonad : ProbStateM (ChannelState F numQueries) Unit :=
  ProbStateM.bind read fun traceRoot ↦
    ProbStateM.bind (absorb traceRoot) fun _ ↦
      ProbStateM.bind challenge fun α ↦
        ProbStateM.bind (absorb α) fun _ ↦
          ProbStateM.bind read fun compRoot ↦
            ProbStateM.bind (absorb compRoot) fun _ ↦
              ProbStateM.bind (friCommitVerifier traceRoot dom.logTraceLen) fun tPair ↦
                ProbStateM.bind (friCommitVerifier compRoot spec.compDegLog) fun cPair ↦
                  ProbStateM.bind getQueryBatch fun rawQs ↦
                    verifierQueryLoop dom spec sampler numQueries traceRoot compRoot α
                      tPair.1 tPair.2 cPair.1 cPair.2 rawQs numQueries le_rfl

/-- Combined honest prover-then-verifier execution (`Completeness/Completeness_Verifier.thy: exec`):
runs `proverMonad`, resets verifier-local counters while keeping transcript and oracle log, then
runs `verifyMonad`. -/
@[expose] noncomputable def starkExec (T : Polynomial F) :
    ProbStateM (ChannelState F numQueries) Unit :=
  ProbStateM.bind (proverMonad dom spec sampler numQueries T) fun _ ↦
    ProbStateM.bind (ProbStateM.modify resetVerifierState) fun _ ↦
      verifyMonad dom spec sampler numQueries

/-- Initial attacker state (`Soundness/Security_Experiment.thy: adversary_initial_state`). -/
@[expose] def adversaryInitialState : ChannelState F numQueries :=
  initChannelState

/-- Checked staged security experiment (`Soundness/Staged_Security_Experiment_Core.thy:
checked_staged_security_experiment_with_data_state`): runs adversary `A` from
`adversaryInitialState`, resets verifier-local state, and runs `verifyMonad`. -/
@[expose] noncomputable def checkedStagedSecurityExperiment
    (A : ProbStateM (ChannelState F numQueries) Unit) :
    ProbStateM (ChannelState F numQueries) Unit :=
  ProbStateM.bind A fun _ ↦
    ProbStateM.bind (ProbStateM.modify resetVerifierState) fun _ ↦
      verifyMonad dom spec sampler numQueries

/-- Acceptance probability of a staged adversary `A`
(`Soundness/Staged_Security_Experiment_Core.thy:
checked_staged_adversary_acceptance_probability`). -/
@[expose] noncomputable def checkedStagedAdversaryAcceptanceProbability
    (A : ProbStateM (ChannelState F numQueries) Unit) : ℝ≥0∞ :=
  wpSuccess (checkedStagedSecurityExperiment dom spec sampler numQueries A)
    (fun _ _ ↦ True) (adversaryInitialState numQueries)

/-! ### Explicit verifier field-oracle query count budget -/

/-- Field-oracle query budget for one `friQueryLoopVerifier` call over `k` rounds at initial
depth `d`. -/
@[expose] def friQueryLoopFieldQueries (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      friQueryLoopFieldQueries d k +
        (d - k + 1) + (d - k + 1) + (d - (k + 1) + 1)

/-- Field-oracle query budget for one full `friQueryVerifier` call with `r` folding rounds. -/
@[expose] def friQueryFieldQueries (d r : ℕ) : ℕ :=
  friQueryLoopFieldQueries d r + (d - r + 1)

/-- Field-oracle query budget for one `verifyMonad` execution. -/
@[expose] def verifierFieldQueryBudget : ℕ :=
  4 + (3 * dom.logTraceLen + 1) + (3 * spec.compDegLog + 1) +
    numQueries *
      ((numSteps + 1) * (dom.logEvalLen + 1) +
        friQueryFieldQueries dom.logEvalLen dom.logTraceLen +
        friQueryFieldQueries dom.logEvalLen spec.compDegLog)

omit [Fintype F] [DecidableEq F] in
theorem openTraceStepsProver_zero (traceTbl : Fin dom.evalLen → F) (traceTree : MerkleTree F)
    (q : Fin dom.evalLen) :
    openTraceStepsProver dom numQueries traceTbl traceTree q 0 = ProbStateM.ret () := rfl

omit [Fintype F] [DecidableEq F] in
theorem openTraceStepsProver_succ (traceTbl : Fin dom.evalLen → F) (traceTree : MerkleTree F)
    (q : Fin dom.evalLen) (k : ℕ) :
    openTraceStepsProver dom numQueries traceTbl traceTree q (k + 1) =
      ProbStateM.bind (openTraceStepsProver dom numQueries traceTbl traceTree q k) fun _ ↦
        let idx := dom.shiftedIdx q k
        sendOpening (traceTbl idx) (merkleOpen dom.logEvalLen traceTree idx) := rfl

theorem readTraceStepsVerifier_zero (traceRoot : F) (q : Fin dom.evalLen) :
    readTraceStepsVerifier dom numQueries traceRoot q 0 = ProbStateM.ret Fin.elim0 := rfl

theorem readTraceStepsVerifier_succ (traceRoot : F) (q : Fin dom.evalLen) (k : ℕ) :
    readTraceStepsVerifier dom numQueries traceRoot q (k + 1) =
      ProbStateM.bind (readTraceStepsVerifier dom numQueries traceRoot q k) fun prev ↦
        let idx := dom.shiftedIdx q k
        ProbStateM.bind (readAndCheckOpening traceRoot dom.logEvalLen idx.val) fun v ↦
          ProbStateM.ret (snocFin prev v) := rfl

omit [DecidableEq F] in
theorem proverQueryLoop_zero
    (traceTbl compTbl : Fin dom.evalLen → F) (traceTree compTree : MerkleTree F)
    (tFri : FRICommitState F dom.logEvalLen dom.logTraceLen)
    (cFri : FRICommitState F dom.logEvalLen spec.compDegLog)
    (rawQs : Fin numQueries → F) (hk : 0 ≤ numQueries) :
    proverQueryLoop dom spec sampler numQueries traceTbl compTbl traceTree compTree tFri cFri
        rawQs 0 hk =
      ProbStateM.ret () := rfl

omit [DecidableEq F] in
theorem proverQueryLoop_succ
    (traceTbl compTbl : Fin dom.evalLen → F) (traceTree compTree : MerkleTree F)
    (tFri : FRICommitState F dom.logEvalLen dom.logTraceLen)
    (cFri : FRICommitState F dom.logEvalLen spec.compDegLog)
    (rawQs : Fin numQueries → F) {k : ℕ} (hk : k + 1 ≤ numQueries) :
    proverQueryLoop dom spec sampler numQueries traceTbl compTbl traceTree compTree tFri cFri
        rawQs (k + 1) hk =
      ProbStateM.bind (proverQueryLoop dom spec sampler numQueries traceTbl compTbl traceTree
          compTree tFri cFri rawQs k (Nat.le_of_succ_le hk)) fun _ ↦
        let q := sampler.projectQuery dom.evalLen_pos (rawQs ⟨k, hk⟩)
        ProbStateM.bind (openTraceStepsProver dom numQueries traceTbl traceTree q numSteps) fun _ ↦
          ProbStateM.bind (sendOpening (compTbl q) (merkleOpen dom.logEvalLen compTree q)) fun _ ↦
            ProbStateM.bind (friQueryProver dom.hLogLe tFri q) fun _ ↦
              friQueryProver spec.hCompLogLe cFri q := rfl

theorem verifierQueryLoop_zero
    (traceRoot compRoot α : F)
    (tHdr : FRIVerifierHeader F dom.logTraceLen) (tFinal : F)
    (cHdr : FRIVerifierHeader F spec.compDegLog) (cFinal : F)
    (rawQs : Fin numQueries → F) (hk : 0 ≤ numQueries) :
    verifierQueryLoop dom spec sampler numQueries traceRoot compRoot α tHdr tFinal cHdr cFinal
        rawQs 0 hk =
      ProbStateM.ret () := rfl

theorem verifierQueryLoop_succ
    (traceRoot compRoot α : F)
    (tHdr : FRIVerifierHeader F dom.logTraceLen) (tFinal : F)
    (cHdr : FRIVerifierHeader F spec.compDegLog) (cFinal : F)
    (rawQs : Fin numQueries → F) {k : ℕ} (hk : k + 1 ≤ numQueries) :
    verifierQueryLoop dom spec sampler numQueries traceRoot compRoot α tHdr tFinal cHdr cFinal
        rawQs (k + 1) hk =
      ProbStateM.bind (verifierQueryLoop dom spec sampler numQueries traceRoot compRoot α tHdr
          tFinal cHdr cFinal rawQs k (Nat.le_of_succ_le hk)) fun _ ↦
        let q := sampler.projectQuery dom.evalLen_pos (rawQs ⟨k, hk⟩)
        ProbStateM.bind (readTraceStepsVerifier dom numQueries traceRoot q numSteps) fun tVals ↦
          ProbStateM.bind (readAndCheckOpening compRoot dom.logEvalLen q.val) fun cVal ↦
            ProbStateM.bind (ProbStateM.assert (cVal = verifierAirRhs spec α q tVals)) fun _ ↦
              ProbStateM.bind (friQueryVerifier dom.shift dom.h dom.hLogLe tHdr tFinal q) fun _ ↦
                friQueryVerifier dom.shift dom.h spec.hCompLogLe cHdr cFinal q := rfl

theorem proverMonad_eq (T : Polynomial F) :
    proverMonad dom spec sampler numQueries T =
      let traceTbl : Fin dom.evalLen → F := dom.evalTable T
      ProbStateM.bind (merkleCreateRec dom.logEvalLen traceTbl) fun traceTree ↦
        ProbStateM.bind (send traceTree.rootHash) fun _ ↦
          ProbStateM.bind (absorb traceTree.rootHash) fun _ ↦
            ProbStateM.bind challenge fun α ↦
              ProbStateM.bind (absorb α) fun _ ↦
                let compTbl : Fin dom.evalLen → F := dom.evalTable (compositionPoly spec T α)
                ProbStateM.bind (merkleCreateRec dom.logEvalLen compTbl) fun compTree ↦
                  ProbStateM.bind (send compTree.rootHash) fun _ ↦
                    ProbStateM.bind (absorb compTree.rootHash) fun _ ↦
                      ProbStateM.bind
                        (friCommitProver dom.shift dom.h dom.hLogLe traceTbl traceTree)
                        fun tPair ↦
                          ProbStateM.bind
                            (friCommitProver dom.shift dom.h spec.hCompLogLe compTbl compTree)
                            fun cPair ↦
                              ProbStateM.bind getQueryBatch fun rawQs ↦
                                proverQueryLoop dom spec sampler numQueries traceTbl compTbl
                                  traceTree compTree tPair.1 cPair.1 rawQs numQueries le_rfl := rfl

theorem verifyMonad_eq :
    verifyMonad dom spec sampler numQueries =
      ProbStateM.bind read fun traceRoot ↦
        ProbStateM.bind (absorb traceRoot) fun _ ↦
          ProbStateM.bind challenge fun α ↦
            ProbStateM.bind (absorb α) fun _ ↦
              ProbStateM.bind read fun compRoot ↦
                ProbStateM.bind (absorb compRoot) fun _ ↦
                  ProbStateM.bind (friCommitVerifier traceRoot dom.logTraceLen) fun tPair ↦
                    ProbStateM.bind (friCommitVerifier compRoot spec.compDegLog) fun cPair ↦
                      ProbStateM.bind getQueryBatch fun rawQs ↦
                        verifierQueryLoop dom spec sampler numQueries traceRoot compRoot α
                          tPair.1 tPair.2 cPair.1 cPair.2 rawQs numQueries le_rfl := rfl

omit [Fintype F] [DecidableEq F] in
theorem adversaryInitialState_eq :
    (adversaryInitialState (F := F) numQueries) = initChannelState := rfl

theorem checkedStagedSecurityExperiment_eq
    (A : ProbStateM (ChannelState F numQueries) Unit) :
    checkedStagedSecurityExperiment dom spec sampler numQueries A =
      ProbStateM.bind A fun _ ↦
        ProbStateM.bind (ProbStateM.modify resetVerifierState) fun _ ↦
          verifyMonad dom spec sampler numQueries := rfl

theorem friQueryLoopFieldQueries_zero (d : ℕ) : friQueryLoopFieldQueries d 0 = 0 := rfl

theorem friQueryLoopFieldQueries_succ (d k : ℕ) :
    friQueryLoopFieldQueries d (k + 1) =
      friQueryLoopFieldQueries d k + (d - k + 1) + (d - k + 1) + (d - (k + 1) + 1) := rfl

theorem friQueryFieldQueries_eq (d r : ℕ) :
    friQueryFieldQueries d r = friQueryLoopFieldQueries d r + (d - r + 1) := rfl

end StarkProtocol

end Papers.arxiv_2608_01965
