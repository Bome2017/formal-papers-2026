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

public import Papers.arxiv_2608_01965.Protocol
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Zero-Failure Honest Completeness

Proves transcript replay, Merkle and query consistency, honest 2-to-1 FRI folding preservation
and final-layer constancy, and the public honest-completeness theorems
(`completeness_wp_reduction`, `completeness`, and `completeness_accept_prob_one`) corresponding to
`Completeness/Completeness_Replay.thy`, `Completeness/Completeness_Query.thy`,
`Completeness/Completeness_FRI.thy`, and `Completeness/Completeness_Verifier.thy` of
`arXiv:2608.01965` (Section 5 and Appendix B).

## Main results

* `friFoldLayer_mem_reedSolomon`: honest 2-to-1 FRI folding preserves Reed–Solomon membership via
  `Cslib.Crypto.Protocols.FRI.fold2_mem_reedSolomon`.
* `completeness_wp_reduction`: under `honestTraceValid spec T`,
  `wpError (starkExec dom spec sampler numQueries T) initChannelState = 0`.
* `completeness`: under `honestTraceValid spec T`,
  `wpError (starkExec dom spec sampler numQueries T) initChannelState ≤ 0`.
* `completeness_accept_prob_one`: under `honestTraceValid spec T`, the honest acceptance
  probability equals `1`.
-/

public section

namespace Papers.arxiv_2608_01965

open scoped BigOperators ENNReal
open Polynomial Cslib.Code Cslib.Crypto.Protocols.FRI

section ReplayPrimitives

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

private theorem absorb_support (msg : F) (s : ChannelState F numQueries)
    (hwf : OracleLogWellFormed s.oracleLog) :
    none ∉ (absorb msg s).support ∧
      ∀ s', some ((), s') ∈ (absorb msg s).support →
        OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
          fieldLookup s'.oracleLog (.absorb s.fsState msg) = some s'.fsState ∧
          s'.transcript = s.transcript ∧ s'.readPos = s.readPos ∧
          s'.challengeCounter = s.challengeCounter := by
  refine ⟨?_, ?_⟩
  · refine ProbStateM.none_not_mem_support_bind (by simp [ProbStateM.get_apply]) fun st s₁ h₁ ↦ ?_
    simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl, rfl⟩
    exact ProbStateM.none_not_mem_support_bind (none_not_mem_support_hashOracle _ _)
      fun _ _ _ ↦ by simp [ProbStateM.modify_apply]
  · intro s' hmem
    rw [absorb_eq_bind, ProbStateM.mem_support_bind_some_iff] at hmem
    rcases hmem with ⟨st, s₁, hget, hmem₂⟩
    simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at hget
    rcases hget with ⟨rfl, rfl⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hmem₂
    rcases hmem₂ with ⟨st', s₂, hh, hmod⟩
    simp only [ProbStateM.mem_support_modify_iff, Option.some.injEq, Prod.mk.injEq] at hmod
    rcases hmod with ⟨-, rfl⟩
    obtain ⟨hwf₂, hext₂, hlu₂, htr₂, hrp₂, _, hcc₂, -, -⟩ := hashOracle_preserves_wf hwf hh
    exact ⟨hwf₂, hext₂, hlu₂, htr₂, hrp₂, hcc₂⟩

private theorem challenge_support (s : ChannelState F numQueries)
    (hwf : OracleLogWellFormed s.oracleLog) :
    none ∉ (challenge s).support ∧
      ∀ c s', some (c, s') ∈ (challenge s).support →
        OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
          fieldLookup s'.oracleLog (.challenge s.challengeCounter s.fsState) = some c ∧
          s'.transcript = s.transcript ∧ s'.readPos = s.readPos ∧
          s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter + 1 := by
  refine ⟨?_, ?_⟩
  · refine ProbStateM.none_not_mem_support_bind (by simp [ProbStateM.get_apply]) fun st s₁ h₁ ↦ ?_
    simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl, rfl⟩
    refine ProbStateM.none_not_mem_support_bind (none_not_mem_support_hashOracle _ _)
      fun c s₂ _ ↦ ?_
    exact ProbStateM.none_not_mem_support_bind (by simp [ProbStateM.modify_apply])
      fun _ _ _ ↦ by simp [ProbStateM.ret_apply]
  · intro c s' hmem
    rw [challenge_eq_bind, ProbStateM.mem_support_bind_some_iff] at hmem
    rcases hmem with ⟨st, s₁, hget, hmem₂⟩
    simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at hget
    rcases hget with ⟨rfl, rfl⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hmem₂
    rcases hmem₂ with ⟨c', s₂, hh, hmem₃⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hmem₃
    rcases hmem₃ with ⟨_, s₃, hmod, hret⟩
    simp only [ProbStateM.mem_support_modify_iff, Option.some.injEq, Prod.mk.injEq] at hmod
    rcases hmod with ⟨-, rfl⟩
    simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
    rcases hret with ⟨rfl, rfl⟩
    obtain ⟨hwf₂, hext₂, hlu₂, htr₂, hrp₂, hfs₂, hcc₂, -, -⟩ := hashOracle_preserves_wf hwf hh
    exact ⟨hwf₂, hext₂, hlu₂, htr₂, hrp₂, hfs₂, by simp [hcc₂]⟩

private theorem getQueryBatch_support (s : ChannelState F numQueries)
    (hwf : OracleLogWellFormed s.oracleLog) :
    none ∉ (getQueryBatch s).support ∧
      ∀ vs s', some (vs, s') ∈ (getQueryBatch s).support →
        OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
          queryLookup s'.oracleLog s.fsState = some vs ∧
          s'.transcript = s.transcript ∧ s'.readPos = s.readPos ∧
          s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter := by
  refine ⟨?_, ?_⟩
  · refine ProbStateM.none_not_mem_support_bind (by simp [ProbStateM.get_apply]) fun st s₁ h₁ ↦ ?_
    simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl, rfl⟩
    exact none_not_mem_support_queryBatchOracle _ _
  · intro vs s' hmem
    rw [getQueryBatch_eq_bind, ProbStateM.mem_support_bind_some_iff] at hmem
    rcases hmem with ⟨st, s₁, hget, hq⟩
    simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at hget
    rcases hget with ⟨rfl, rfl⟩
    obtain ⟨hwf', hext', hlu', htr', hrp', hfs', hcc', -, -⟩ := queryBatchOracle_preserves_wf hwf hq
    exact ⟨hwf', hext', hlu', htr', hrp', hfs', hcc'⟩

private theorem drop_add_of_drop_eq {α : Type*} {tr xs rest : List α} {pos : ℕ}
    (h : tr.drop pos = xs ++ rest) :
    tr.drop (pos + xs.length) = rest := by
  have h1 : tr.drop (pos + xs.length) = (tr.drop pos).drop xs.length := by
    rw [List.drop_drop, Nat.add_comm]
  rw [h1, h, List.drop_left]

private theorem readAndCheckOpening_of_treeConsistent {s : ChannelState F numQueries}
    {d : ℕ} {tbl : Fin (2 ^ d) → F} {t : MerkleTree F} {rest : List F}
    (ht : TreeConsistent s.oracleLog d tbl t) (idx : Fin (2 ^ d))
    (htr : s.transcript.drop s.readPos = (tbl idx :: merkleOpen d t idx) ++ rest) :
    readAndCheckOpening t.rootHash d idx.val s =
      PMF.pure (some (tbl idx, { s with readPos := s.readPos + (d + 1) })) := by
  have hlen := length_merkleOpen_of_treeConsistent ht idx
  have hread := read_of_prefix (s := s) (x := tbl idx) (rest := merkleOpen d t idx ++ rest)
    (by simpa using htr)
  have hdrop1 : s.transcript.drop (s.readPos + 1) = merkleOpen d t idx ++ rest := by
    have := drop_add_of_drop_eq (xs := [tbl idx]) (rest := merkleOpen d t idx ++ rest)
      (by simpa using htr)
    simpa using this
  have hreadL := readList_of_prefix (merkleOpen d t idx) rest
    { s with readPos := s.readPos + 1 } hdrop1
  rw [hlen] at hreadL
  have hcheck := merkleCheck_of_treeConsistent (s := { s with readPos := s.readPos + 1 + d })
    ht idx
  rw [readAndCheckOpening_eq]
  change (read s).bind _ = _
  rw [hread, PMF.pure_bind]
  change (readList d { s with readPos := s.readPos + 1 }).bind _ = _
  rw [hreadL, PMF.pure_bind]
  change (merkleCheck t.rootHash d idx.val (tbl idx) (merkleOpen d t idx)
      { s with readPos := s.readPos + 1 + d }).bind _ = _
  rw [hcheck, PMF.pure_bind]
  simp only [ProbStateM.ret_apply]
  congr 2
  ext <;> simp
  omega

end ReplayPrimitives

/-! ### Honest FRI algebraic preservation and constant final layer -/

section HonestFRIAlgebra

variable {F : Type} [Field F]

/-- Honest 2-to-1 FRI folding preserves Reed–Solomon membership (`Completeness_FRI`). -/
theorem friFoldLayer_mem_reedSolomon {shift h : F} {d r j : ℕ}
    (hshift : shift ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot h (2 ^ d))
    (hr : r ≤ d) (hj : j < r) {tbl : Fin (2 ^ (d - j)) → F}
    (htbl : tbl ∈ reedSolomon (cosetEval shift h d j) (2 ^ (r - j))) (β : F) :
    friFoldLayer shift h (lt_of_lt_of_le hj hr) tbl β ∈
      reedSolomon (cosetEval shift h d (j + 1)) (2 ^ (r - (j + 1))) := by
  have hjd : j < d := lt_of_lt_of_le hj hr
  have hpow_d : 2 * 2 ^ (d - (j + 1)) = 2 ^ (d - j) := by
    rw [← pow_succ', show d - (j + 1) + 1 = d - j by omega]
  have hpow_r : 2 * 2 ^ (r - (j + 1)) = 2 ^ (r - j) := by
    rw [← pow_succ', show r - (j + 1) + 1 = r - j by omega]
  have hωj : IsPrimitiveRoot (h ^ (2 ^ j)) (2 * 2 ^ (d - (j + 1))) := by
    rw [hpow_d]
    exact isPrimitiveRoot_pow_two_pow hω (le_of_lt hjd)
  have hreidx : reindexFriHalf hjd tbl ∈
      reedSolomon (cosetPoint (shift ^ (2 ^ j)) (h ^ (2 ^ j)) (2 * 2 ^ (d - (j + 1))))
        (2 * 2 ^ (r - (j + 1))) := by
    rw [mem_reedSolomon] at htbl ⊢
    rcases htbl with ⟨p, hpdeg, hpeval⟩
    refine ⟨p, by rwa [hpow_r], funext fun i ↦ ?_⟩
    have hpt := congrFun hpeval ⟨i.val, by omega⟩
    rw [reindexFriHalf_apply hjd tbl i (by omega)]
    simpa [cosetEval, cosetPoint] using hpt
  have hfolded := fold2_mem_reedSolomon (pow_ne_zero (2 ^ j) hshift) h2
    (Nat.pow_pos (by omega)) hωj hreidx β
  have hpow_shift : (shift ^ (2 ^ j)) ^ 2 = shift ^ (2 ^ (j + 1)) := by
    rw [← pow_mul, mul_comm, ← pow_succ']
  have hpow_h : (h ^ (2 ^ j)) ^ 2 = h ^ (2 ^ (j + 1)) := by
    rw [← pow_mul, mul_comm, ← pow_succ']
  have hfeq : friFoldLayer shift h hjd tbl β =
      fold2 (shift ^ (2 ^ j)) (h ^ (2 ^ j)) (reindexFriHalf hjd tbl) β :=
    funext (friFoldLayer_apply shift h hjd tbl β)
  rw [hfeq]
  simpa [cosetEval, hpow_shift, hpow_h] using hfolded

/-- Any Reed–Solomon codeword of dimension `1` is constant. -/
theorem eq_of_mem_reedSolomon_one {ι : Type*} {pts : ι → F} {w : ι → F}
    (hw : w ∈ reedSolomon pts 1) (i j : ι) :
    w i = w j := by
  rw [mem_reedSolomon] at hw
  rcases hw with ⟨p, hpdeg, rfl⟩
  have hpC : p = Polynomial.C (p.coeff 0) := by
    refine Polynomial.eq_C_of_degree_le_zero ?_
    cases hdeg : p.degree with
    | bot => exact bot_le
    | coe n =>
        rw [hdeg] at hpdeg
        have hn : n < 1 := WithBot.coe_lt_coe.mp (by simpa using hpdeg)
        have hn0 : n = 0 := by omega
        subst hn0
        exact le_rfl
  rw [hpC]
  simp

/-- Pointwise fold equation for `friFoldLayer` matching `friQueryLoopVerifier`. -/
theorem friFoldLayer_eq_fold2Fiber (shift h : F) {d j : ℕ} (hj : j < d)
    (tbl : Fin (2 ^ (d - j)) → F) (β : F) (halfIdx : ℕ) (hh : halfIdx < 2 ^ (d - (j + 1))) :
    have hpow : 2 * 2 ^ (d - (j + 1)) = 2 ^ (d - j) := by
      rw [← pow_succ', show d - (j + 1) + 1 = d - j by omega]
    friFoldLayer shift h hj tbl β ⟨halfIdx, hh⟩ =
      fold2Fiber (tbl ⟨halfIdx, by omega⟩) (tbl ⟨halfIdx + 2 ^ (d - (j + 1)), by omega⟩)
        (cosetEval shift h d j ⟨halfIdx, by omega⟩) β := by
  rfl

end HonestFRIAlgebra

/-! ### Prover-to-verifier coupled replay for FRI and full STARK execution -/

section CoupledReplay

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

/-- Invariant holding on honest prover FRI commit state `st` after `k ≤ r ≤ d` folding rounds. -/
private def HonestFRICommitInv (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (log : OracleLog F numQueries) (k : ℕ) (hk : k ≤ r) (st : FRICommitState F d k) : Prop :=
  (∀ j : Fin (k + 1), TreeConsistent log (d - j.val) (st.layers j) (st.trees j)) ∧
  (∀ j : Fin (k + 1), st.layers j ∈ reedSolomon (cosetEval shift h d j.val) (2 ^ (r - j.val))) ∧
  (∀ j : Fin k,
    st.layers j.succ =
      friFoldLayer shift h (lt_of_lt_of_le (lt_of_lt_of_le j.isLt hk) hr)
        (st.layers j.castSucc) (st.challenges j))

private theorem friCommitLoop_replay (shift h : F) {d r : ℕ}
    (hshift : shift ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot h (2 ^ d))
    (hr : r ≤ d) (tbl0 : Fin (2 ^ d) → F) (tree0 : MerkleTree F)
    (htbl0 : tbl0 ∈ reedSolomon (cosetEval shift h d 0) (2 ^ r)) :
    ∀ (k : ℕ) (hk : k ≤ r) (s : ChannelState F numQueries),
      OracleLogWellFormed s.oracleLog → TreeConsistent s.oracleLog d tbl0 tree0 →
      none ∉ (friCommitLoopProver shift h tbl0 tree0 k (le_trans hk hr) s).support ∧
      ∀ st sP,
        some (st, sP) ∈ (friCommitLoopProver shift h tbl0 tree0 k (le_trans hk hr) s).support →
        OracleLogWellFormed sP.oracleLog ∧ OracleLogExtends s.oracleLog sP.oracleLog ∧
        HonestFRICommitInv shift h hr sP.oracleLog k hk st ∧
        (st.trees ⟨0, Nat.zero_lt_succ k⟩).rootHash = tree0.rootHash ∧
        ∃ emitted : List F,
          sP.transcript = s.transcript ++ emitted ∧
          ∀ (sV : ChannelState F numQueries) (rest : List F),
            OracleLogWellFormed sV.oracleLog →
            OracleLogExtends sP.oracleLog sV.oracleLog →
            sV.fsState = s.fsState → sV.challengeCounter = s.challengeCounter →
            sV.transcript.drop sV.readPos = emitted ++ rest →
            friCommitLoopVerifier tree0.rootHash k sV =
              PMF.pure (some ({ roots := fun j ↦ (st.trees j).rootHash
                                challenges := st.challenges },
                { sV with
                  readPos := sV.readPos + emitted.length
                  fsState := sP.fsState
                  challengeCounter := sP.challengeCounter }))
  | 0, hk, s, hwf, htc0 => by
      refine ⟨by simp [friCommitLoopProver_zero, ProbStateM.ret_apply], fun st sP hmem ↦ ?_⟩
      simp only [friCommitLoopProver_zero, ProbStateM.mem_support_ret_iff, Option.some.injEq,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      refine ⟨hwf, oracleLogExtends_refl _, ⟨?_, ?_, fun j ↦ Fin.elim0 j⟩, rfl, [],
        by simp, fun sV rest _ _ hfs hcc _ ↦ ?_⟩
      · intro j
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hj
        simpa using htc0
      · intro j
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hj
        simpa using htbl0
      · simp only [friCommitLoopVerifier_zero, ProbStateM.ret_apply, List.length_nil, add_zero]
        refine congrArg PMF.pure (congrArg some (Prod.ext rfl ?_))
        ext <;> simp [hfs, hcc]
  | k + 1, hk, s, hwf, htc0 => by
      have hk' : k ≤ r := Nat.le_of_succ_le hk
      have hkd : k < d := lt_of_lt_of_le hk hr
      have hih := friCommitLoop_replay shift h hshift h2 hω hr tbl0 tree0 htbl0 k hk' s hwf htc0
      refine ⟨?_, ?_⟩
      · refine ProbStateM.none_not_mem_support_bind hih.1 fun st s₁ hs₁ ↦ ?_
        have hwf₁ := (hih.2 st s₁ hs₁).1
        have hch := challenge_support s₁ hwf₁
        refine ProbStateM.none_not_mem_support_bind hch.1 fun β s₂ hs₂ ↦ ?_
        have hwf₂ := (hch.2 β s₂ hs₂).1
        have hab₁ := absorb_support β s₂ hwf₂
        refine ProbStateM.none_not_mem_support_bind hab₁.1 fun _ s₃ hs₃ ↦ ?_
        have hwf₃ := (hab₁.2 s₃ hs₃).1
        have hmc := merkleCreateRec_support (d - (k + 1))
          (friFoldLayer shift h hkd (st.layers (Fin.last k)) β) s₃ hwf₃
        refine ProbStateM.none_not_mem_support_bind hmc.1 fun nextTree s₄ hs₄ ↦ ?_
        have hwf₄ := (hmc.2 nextTree s₄ hs₄).1
        refine ProbStateM.none_not_mem_support_bind (by simp [send_apply])
          fun _ s₅ hs₅ ↦ ?_
        simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hs₅
        rcases hs₅ with ⟨-, rfl⟩
        have hab₂ := absorb_support nextTree.rootHash
          { s₄ with transcript := s₄.transcript ++ [nextTree.rootHash] } hwf₄
        exact ProbStateM.none_not_mem_support_bind hab₂.1 fun _ _ _ ↦ by
          simp [ProbStateM.ret_apply]
      · intro st' sP hmem
        rw [friCommitLoopProver_succ, ProbStateM.mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨st, s₁, hs₁, hmem⟩
        rw [ProbStateM.mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨β, s₂, hs₂, hmem⟩
        rw [ProbStateM.mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨_, s₃, hs₃, hmem⟩
        rw [ProbStateM.mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨nextTree, s₄, hs₄, hmem⟩
        rw [ProbStateM.mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨_, s₅, hs₅, hmem⟩
        rw [ProbStateM.mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨_, s₆, hs₆, hret⟩
        simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
        rcases hret with ⟨rfl, rfl⟩
        obtain ⟨hwf₁, hext₁, ⟨htc_st, hrs_st, hfold_st⟩, hroot0, em₁, htr₁, hrep₁⟩ :=
          hih.2 st s₁ hs₁
        obtain ⟨hwf₂, hext₂, hlu_β, htr₂, _, hfs₂, hcc₂⟩ := (challenge_support s₁ hwf₁).2 β s₂ hs₂
        obtain ⟨hwf₃, hext₃, hlu_ab₁, htr₃, _, hcc₃⟩ := (absorb_support β s₂ hwf₂).2 s₃ hs₃
        obtain ⟨hwf₄, hext₄, htc_next, htr₄, _, hfs₄, hcc₄⟩ :=
          (merkleCreateRec_support _ _ s₃ hwf₃).2 nextTree s₄ hs₄
        simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hs₅
        rcases hs₅ with ⟨-, rfl⟩
        obtain ⟨hwfP, hextP, hlu_ab₂, htrP, _, hccP⟩ :=
          (absorb_support nextTree.rootHash
            { s₄ with transcript := s₄.transcript ++ [nextTree.rootHash] } hwf₄).2 sP hs₆
        have hext₁P : OracleLogExtends s₁.oracleLog sP.oracleLog :=
          oracleLogExtends_trans hext₂ (oracleLogExtends_trans hext₃
            (oracleLogExtends_trans hext₄ hextP))
        have hext₂P : OracleLogExtends s₂.oracleLog sP.oracleLog :=
          oracleLogExtends_trans hext₃ (oracleLogExtends_trans hext₄ hextP)
        have hext₃P : OracleLogExtends s₃.oracleLog sP.oracleLog :=
          oracleLogExtends_trans hext₄ hextP
        have hnext_rs := friFoldLayer_mem_reedSolomon hshift h2 hω hr (Nat.lt_of_succ_le hk)
          (hrs_st (Fin.last k)) β
        refine ⟨hwfP, oracleLogExtends_trans hext₁ hext₁P, ⟨?_, ?_, ?_⟩, ?_,
          em₁ ++ [nextTree.rootHash], ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simpa [snocDep_last, snocFin_last] using treeConsistent_mono hwfP hextP htc_next
          · simpa [snocDep_castSucc, snocFin_castSucc] using
              treeConsistent_mono hwfP hext₁P (htc_st j')
        · intro j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simpa [snocDep_last] using hnext_rs
          · simpa [snocDep_castSucc] using hrs_st j'
        · intro j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simp [snocDep_last, snocDep_castSucc, snocFin_last]
          · have hL : snocDep (α := fun i : Fin (k + 2) ↦ Fin (2 ^ (d - i.val)) → F)
                st.layers (friFoldLayer shift h hkd (st.layers (Fin.last k)) β) j'.castSucc.succ =
                st.layers j'.succ :=
              snocDep_castSucc (α := fun i : Fin (k + 2) ↦ Fin (2 ^ (d - i.val)) → F)
                st.layers _ j'.succ
            have hR : snocDep (α := fun i : Fin (k + 2) ↦ Fin (2 ^ (d - i.val)) → F)
                st.layers (friFoldLayer shift h hkd (st.layers (Fin.last k)) β)
                j'.castSucc.castSucc = st.layers j'.castSucc :=
              snocDep_castSucc (α := fun i : Fin (k + 2) ↦ Fin (2 ^ (d - i.val)) → F)
                st.layers _ j'.castSucc
            dsimp only
            rw [hL, hR, snocFin_castSucc]
            exact hfold_st j'
        · have hR0 : snocFin st.trees nextTree ⟨0, Nat.zero_lt_succ (k + 1)⟩ =
              st.trees ⟨0, Nat.zero_lt_succ k⟩ :=
            snocFin_castSucc st.trees nextTree ⟨0, Nat.zero_lt_succ k⟩
          dsimp only
          rw [hR0]
          exact hroot0
        · rw [htrP, htr₄, htr₃, htr₂, htr₁, List.append_assoc]
        · intro sV rest hwfV hextV hfsV hccV htrV
          have hrep_step := hrep₁ sV ([nextTree.rootHash] ++ rest) hwfV
            (oracleLogExtends_trans hext₁P hextV) hfsV hccV
            (by simpa [List.append_assoc] using htrV)
          have hdrop_next : sV.transcript.drop (sV.readPos + em₁.length) =
              nextTree.rootHash :: rest := by
            simpa using drop_add_of_drop_eq (xs := em₁) (rest := nextTree.rootHash :: rest)
              (by simpa [List.append_assoc] using htrV)
          have hlu_βV : fieldLookup sV.oracleLog (.challenge s₁.challengeCounter s₁.fsState) =
              some β :=
            fieldLookup_mono hwfV (oracleLogExtends_trans hext₂P hextV) hlu_β
          have hlu_ab₁V : fieldLookup sV.oracleLog (.absorb s₁.fsState β) = some s₃.fsState :=
            hfs₂ ▸ fieldLookup_mono hwfV (oracleLogExtends_trans hext₃P hextV) hlu_ab₁
          have hlu_ab₂V : fieldLookup sV.oracleLog (.absorb s₃.fsState nextTree.rootHash) =
              some sP.fsState :=
            hfs₄ ▸ fieldLookup_mono hwfV hextV hlu_ab₂
          rw [friCommitLoopVerifier_succ]
          change (friCommitLoopVerifier tree0.rootHash k sV).bind _ = _
          rw [hrep_step, PMF.pure_bind]
          change (challenge _).bind _ = _
          rw [challenge_of_lookup hlu_βV, PMF.pure_bind]
          change (absorb β _).bind _ = _
          rw [absorb_of_lookup hlu_ab₁V, PMF.pure_bind]
          change (read _).bind _ = _
          rw [read_of_prefix hdrop_next, PMF.pure_bind]
          change (absorb nextTree.rootHash _).bind _ = _
          rw [absorb_of_lookup hlu_ab₂V, PMF.pure_bind]
          simp only [ProbStateM.ret_apply]
          refine congrArg PMF.pure (congrArg some (Prod.ext ?_ ?_))
          · dsimp only
            congr 1
            funext j
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simp only [snocFin_last]
            · simp only [snocFin_castSucc]
          · dsimp only
            ext
            · rfl
            · simp [Nat.add_assoc]
            · rfl
            · simp [hccP, hcc₄, hcc₃, hcc₂]
            · rfl

private theorem friCommit_replay (shift h : F) {d r : ℕ}
    (hshift : shift ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot h (2 ^ d))
    (hr : r ≤ d) (tbl0 : Fin (2 ^ d) → F) (tree0 : MerkleTree F)
    (htbl0 : tbl0 ∈ reedSolomon (cosetEval shift h d 0) (2 ^ r))
    (s : ChannelState F numQueries)
    (hwf : OracleLogWellFormed s.oracleLog) (htc0 : TreeConsistent s.oracleLog d tbl0 tree0) :
    none ∉ (friCommitProver shift h hr tbl0 tree0 s).support ∧
      ∀ st finalVal sP,
        some ((st, finalVal), sP) ∈ (friCommitProver shift h hr tbl0 tree0 s).support →
        OracleLogWellFormed sP.oracleLog ∧ OracleLogExtends s.oracleLog sP.oracleLog ∧
        HonestFRICommitInv shift h hr sP.oracleLog r le_rfl st ∧
        (∀ idx : Fin (2 ^ (d - r)), st.layers (Fin.last r) idx = finalVal) ∧
        ∃ emitted : List F,
          sP.transcript = s.transcript ++ emitted ∧
          ∀ (sV : ChannelState F numQueries) (rest : List F),
            OracleLogWellFormed sV.oracleLog →
            OracleLogExtends sP.oracleLog sV.oracleLog →
            sV.fsState = s.fsState → sV.challengeCounter = s.challengeCounter →
            sV.transcript.drop sV.readPos = emitted ++ rest →
            friCommitVerifier tree0.rootHash r sV =
              PMF.pure (some (({ roots := fun j ↦ (st.trees j).rootHash
                                 challenges := st.challenges }, finalVal),
                { sV with
                  readPos := sV.readPos + emitted.length
                  fsState := sP.fsState
                  challengeCounter := sP.challengeCounter })) := by
  have hloop := friCommitLoop_replay shift h hshift h2 hω hr tbl0 tree0 htbl0 r le_rfl s hwf htc0
  refine ⟨?_, ?_⟩
  · refine ProbStateM.none_not_mem_support_bind hloop.1 fun st s₁ hs₁ ↦ ?_
    have hwf₁ := (hloop.2 st s₁ hs₁).1
    refine ProbStateM.none_not_mem_support_bind (by simp [send_apply])
      fun _ s₂ hs₂ ↦ ?_
    simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hs₂
    rcases hs₂ with ⟨-, rfl⟩
    let vFin := st.layers (Fin.last r) ⟨0, Nat.pow_pos (by omega)⟩
    exact ProbStateM.none_not_mem_support_bind
      (absorb_support vFin { s₁ with transcript := s₁.transcript ++ [vFin] } hwf₁).1
      fun _ _ _ ↦ by simp [ProbStateM.ret_apply]
  · intro st finalVal sP hmem
    rw [friCommitProver_eq, ProbStateM.mem_support_bind_some_iff] at hmem
    rcases hmem with ⟨st', s₁, hs₁, hmem⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hmem
    rcases hmem with ⟨_, s₂, hs₂, hmem⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hmem
    rcases hmem with ⟨_, s₃, hs₃, hret⟩
    simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
    rcases hret with ⟨⟨rfl, rfl⟩, rfl⟩
    obtain ⟨hwf₁, hext₁, ⟨htc_st, hrs_st, hfold_st⟩, _, em₁, htr₁, hrep₁⟩ := hloop.2 st s₁ hs₁
    simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hs₂
    rcases hs₂ with ⟨-, rfl⟩
    let vFin := st.layers (Fin.last r) ⟨0, Nat.pow_pos (by omega)⟩
    obtain ⟨hwfP, hextP, hlu_ab, htrP, _, hccP⟩ :=
      (absorb_support vFin { s₁ with transcript := s₁.transcript ++ [vFin] } hwf₁).2 sP hs₃
    have hconst : ∀ idx : Fin (2 ^ (d - r)),
        st.layers (Fin.last r) idx = st.layers (Fin.last r) ⟨0, Nat.pow_pos (by omega)⟩ := by
      intro idx
      have hrs_r := hrs_st (Fin.last r)
      simp only [Fin.val_last, Nat.sub_self, pow_zero] at hrs_r
      exact eq_of_mem_reedSolomon_one hrs_r idx ⟨0, Nat.pow_pos (by omega)⟩
    refine ⟨hwfP, oracleLogExtends_trans hext₁ hextP,
      ⟨fun j ↦ treeConsistent_mono hwfP hextP (htc_st j), hrs_st, hfold_st⟩,
      hconst, em₁ ++ [st.layers (Fin.last r) ⟨0, Nat.pow_pos (by omega)⟩],
      by rw [htrP, htr₁, List.append_assoc], ?_⟩
    intro sV rest hwfV hextV hfsV hccV htrV
    have hrep_step := hrep₁ sV ([st.layers (Fin.last r) ⟨0, Nat.pow_pos (by omega)⟩] ++ rest) hwfV
      (oracleLogExtends_trans hextP hextV) hfsV hccV (by simpa [List.append_assoc] using htrV)
    have hdrop_fin : sV.transcript.drop (sV.readPos + em₁.length) =
        st.layers (Fin.last r) ⟨0, Nat.pow_pos (by omega)⟩ :: rest := by
      simpa using drop_add_of_drop_eq (xs := em₁)
        (rest := st.layers (Fin.last r) ⟨0, Nat.pow_pos (by omega)⟩ :: rest)
        (by simpa [List.append_assoc] using htrV)
    have hlu_abV := fieldLookup_mono hwfV hextV hlu_ab
    rw [friCommitVerifier_eq]
    change (friCommitLoopVerifier tree0.rootHash r sV).bind _ = _
    rw [hrep_step, PMF.pure_bind]
    change (read _).bind _ = _
    rw [read_of_prefix hdrop_fin, PMF.pure_bind]
    change (absorb _ _).bind _ = _
    rw [absorb_of_lookup hlu_abV, PMF.pure_bind]
    simp only [ProbStateM.ret_apply]
    refine congrArg PMF.pure (congrArg some (Prod.ext rfl ?_))
    ext
    · rfl
    · simp [Nat.add_assoc]
    · rfl
    · simp [hccP]
    · rfl

private theorem friQueryLoop_replay (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (st : FRICommitState F d r) (q : Fin (2 ^ d)) :
    ∀ (k : ℕ) (hk : k ≤ r) (s : ChannelState F numQueries),
      ∃ emitted : List F,
        friQueryLoopProver hr st q k hk s =
          PMF.pure (some ((), { s with transcript := s.transcript ++ emitted })) ∧
        ∀ (sV : ChannelState F numQueries) (rest : List F),
          (∀ j : Fin (r + 1), TreeConsistent sV.oracleLog (d - j.val) (st.layers j) (st.trees j)) →
          (∀ j : Fin r,
            st.layers j.succ =
              friFoldLayer shift h (lt_of_lt_of_le j.isLt hr)
                (st.layers j.castSucc) (st.challenges j)) →
          sV.transcript.drop sV.readPos = emitted ++ rest →
          friQueryLoopVerifier shift h hr
            { roots := fun j ↦ (st.trees j).rootHash, challenges := st.challenges } q k hk sV =
            PMF.pure (some ((), { sV with readPos := sV.readPos + emitted.length }))
  | 0, _, s =>
      ⟨[], by simp [friQueryLoopProver_zero, ProbStateM.ret_apply], fun sV _ _ _ _ ↦ by
        simp [friQueryLoopVerifier_zero, ProbStateM.ret_apply]⟩
  | k + 1, hk, s => by
      obtain ⟨em₁, hp₁, hv₁⟩ := friQueryLoop_replay shift h hr st q k (Nat.le_of_succ_le hk) s
      let halfSize : ℕ := 2 ^ (d - (k + 1))
      have hHalfPos : 0 < halfSize := Nat.pow_pos (by omega)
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
      let emStep := (vPos :: pPos) ++ (vNeg :: pNeg) ++ (vNext :: pNext)
      refine ⟨em₁ ++ emStep, ?_, ?_⟩
      · rw [friQueryLoopProver_succ]
        change (friQueryLoopProver hr st q k (Nat.le_of_succ_le hk) s).bind _ = _
        rw [hp₁, PMF.pure_bind]
        simp only [ProbStateM.bind_apply, sendOpening_apply, PMF.pure_bind, emStep,
          List.append_assoc]
        rfl
      · intro sV rest htc hfold htrV
        have hstep1 := hv₁ sV (emStep ++ rest) htc hfold (by simpa [List.append_assoc] using htrV)
        have hdrop1 : sV.transcript.drop (sV.readPos + em₁.length) =
            (vPos :: pPos) ++ ((vNeg :: pNeg) ++ (vNext :: pNext) ++ rest) := by
          simpa [emStep, List.append_assoc] using drop_add_of_drop_eq (xs := em₁)
            (rest := emStep ++ rest) (by simpa [List.append_assoc] using htrV)
        have hopen1 := readAndCheckOpening_of_treeConsistent
          (s := { sV with readPos := sV.readPos + em₁.length }) (htc jCur) posFin hdrop1
        have hlenPos : pPos.length = d - k :=
          length_merkleOpen_of_treeConsistent (htc jCur) posFin
        have hdrop2 : sV.transcript.drop (sV.readPos + em₁.length + (d - k + 1)) =
            (vNeg :: pNeg) ++ ((vNext :: pNext) ++ rest) := by
          have := drop_add_of_drop_eq (xs := vPos :: pPos)
            (rest := (vNeg :: pNeg) ++ (vNext :: pNext) ++ rest) hdrop1
          simpa [hlenPos] using this
        have hopen2 := readAndCheckOpening_of_treeConsistent
          (s := { sV with readPos := sV.readPos + em₁.length + (d - k + 1) })
          (htc jCur) negFin hdrop2
        have hlenNeg : pNeg.length = d - k :=
          length_merkleOpen_of_treeConsistent (htc jCur) negFin
        have hdrop3 : sV.transcript.drop (sV.readPos + em₁.length + (d - k + 1) + (d - k + 1)) =
            (vNext :: pNext) ++ rest := by
          have := drop_add_of_drop_eq (xs := vNeg :: pNeg)
            (rest := (vNext :: pNext) ++ rest) hdrop2
          simpa [hlenNeg] using this
        have hopen3 := readAndCheckOpening_of_treeConsistent
          (s := { sV with readPos := sV.readPos + em₁.length + (d - k + 1) + (d - k + 1) })
          (htc jNext) nextFin hdrop3
        have hlenNext : pNext.length = d - (k + 1) :=
          length_merkleOpen_of_treeConsistent (htc jNext) nextFin
        have hfold_eq : vNext = fold2Fiber vPos vNeg
            (cosetEval shift h d k posFin) (st.challenges ⟨k, hk⟩) := by
          have hf := congrFun (hfold ⟨k, hk⟩) nextFin
          simpa [vNext, vPos, vNeg, jCur, jNext, nextFin, posFin, negFin, halfIdx, halfSize,
            friFoldLayer_eq_fold2Fiber] using hf
        rw [friQueryLoopVerifier_succ]
        change (friQueryLoopVerifier shift h hr _ q k (Nat.le_of_succ_le hk) sV).bind _ = _
        rw [hstep1, PMF.pure_bind]
        change (readAndCheckOpening _ _ _ _).bind _ = _
        rw [hopen1, PMF.pure_bind]
        change (readAndCheckOpening _ _ _ _).bind _ = _
        rw [hopen2, PMF.pure_bind]
        change (readAndCheckOpening _ _ _ _).bind _ = _
        rw [hopen3, PMF.pure_bind]
        change ProbStateM.assert (vNext = fold2Fiber vPos vNeg
          (cosetEval shift h d k posFin) (st.challenges ⟨k, hk⟩)) _ = _
        rw [ProbStateM.assert_of_true hfold_eq]
        refine congrArg PMF.pure (congrArg some (Prod.ext rfl ?_))
        ext
        · rfl
        · simp only [List.length_append, List.length_cons, emStep, hlenPos, hlenNeg, hlenNext]
          dsimp only [jNext]
          omega
        · rfl
        · rfl
        · rfl

private theorem friQuery_replay (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (st : FRICommitState F d r) (finalVal : F) (q : Fin (2 ^ d)) (s : ChannelState F numQueries) :
    ∃ emitted : List F,
      friQueryProver hr st q s =
        PMF.pure (some ((), { s with transcript := s.transcript ++ emitted })) ∧
      ∀ (sV : ChannelState F numQueries) (rest : List F),
        (∀ j : Fin (r + 1), TreeConsistent sV.oracleLog (d - j.val) (st.layers j) (st.trees j)) →
        (∀ j : Fin r,
          st.layers j.succ =
            friFoldLayer shift h (lt_of_lt_of_le j.isLt hr)
              (st.layers j.castSucc) (st.challenges j)) →
        (∀ idx : Fin (2 ^ (d - r)), st.layers (Fin.last r) idx = finalVal) →
        sV.transcript.drop sV.readPos = emitted ++ rest →
        friQueryVerifier shift h hr
          { roots := fun j ↦ (st.trees j).rootHash, challenges := st.challenges } finalVal q sV =
          PMF.pure (some ((), { sV with readPos := sV.readPos + emitted.length })) := by
  obtain ⟨em₁, hp₁, hv₁⟩ := friQueryLoop_replay shift h hr st q r le_rfl s
  let finalIdx : Fin (2 ^ (d - r)) :=
    ⟨q.val % 2 ^ (d - r), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  let vF := st.layers (Fin.last r) finalIdx
  let pF := merkleOpen (d - r) (st.trees (Fin.last r)) finalIdx
  refine ⟨em₁ ++ (vF :: pF), ?_, ?_⟩
  · rw [friQueryProver_eq]
    change (friQueryLoopProver hr st q r le_rfl s).bind _ = _
    rw [hp₁, PMF.pure_bind]
    simp only [sendOpening_apply, List.append_assoc]
    rfl
  · intro sV rest htc hfold hconst htrV
    have hstep1 := hv₁ sV ((vF :: pF) ++ rest) htc hfold (by simpa [List.append_assoc] using htrV)
    have hdrop1 : sV.transcript.drop (sV.readPos + em₁.length) = (vF :: pF) ++ rest := by
      simpa [List.append_assoc] using drop_add_of_drop_eq (xs := em₁)
        (rest := (vF :: pF) ++ rest) (by simpa [List.append_assoc] using htrV)
    have hopenF : readAndCheckOpening (st.trees (Fin.last r)).rootHash (d - r)
        (q.val % 2 ^ (d - r)) { sV with readPos := sV.readPos + em₁.length } =
        PMF.pure (some (vF, { sV with readPos := sV.readPos + em₁.length + (d - r + 1) })) :=
      readAndCheckOpening_of_treeConsistent
        (s := { sV with readPos := sV.readPos + em₁.length }) (htc (Fin.last r)) finalIdx hdrop1
    have hlenF : pF.length = d - r :=
      length_merkleOpen_of_treeConsistent (htc (Fin.last r)) finalIdx
    have hvFeq : vF = finalVal := hconst finalIdx
    rw [friQueryVerifier_eq]
    change (friQueryLoopVerifier shift h hr _ q r le_rfl sV).bind _ = _
    rw [hstep1, PMF.pure_bind]
    change (readAndCheckOpening (st.trees (Fin.last r)).rootHash (d - r) (q.val % 2 ^ (d - r))
      { sV with readPos := sV.readPos + em₁.length }).bind _ = _
    rw [hopenF, PMF.pure_bind]
    change ProbStateM.assert (vF = finalVal) _ = _
    rw [ProbStateM.assert_of_true hvFeq]
    congr 2
    ext
    · rfl
    · simp only [List.length_append, List.length_cons, hlenF]
      omega
    · rfl
    · rfl
    · rfl

private theorem openTraceSteps_replay (dom : StarkDomain F)
    (traceTbl : Fin dom.evalLen → F) (traceTree : MerkleTree F) (q : Fin dom.evalLen) :
    ∀ (k : ℕ) (s : ChannelState F numQueries),
      ∃ emitted : List F,
        openTraceStepsProver dom numQueries traceTbl traceTree q k s =
          PMF.pure (some ((), { s with transcript := s.transcript ++ emitted })) ∧
        ∀ (sV : ChannelState F numQueries) (rest : List F),
          TreeConsistent sV.oracleLog dom.logEvalLen traceTbl traceTree →
          sV.transcript.drop sV.readPos = emitted ++ rest →
          readTraceStepsVerifier dom numQueries traceTree.rootHash q k sV =
            PMF.pure (some (fun i : Fin k ↦ traceTbl (dom.shiftedIdx q i.val),
              { sV with readPos := sV.readPos + emitted.length }))
  | 0, s =>
      ⟨[], by simp [openTraceStepsProver_zero, ProbStateM.ret_apply], fun sV _ _ _ ↦ by
        simp only [readTraceStepsVerifier_zero, ProbStateM.ret_apply, List.length_nil, add_zero]
        congr 2
        refine Prod.ext (funext fun i ↦ Fin.elim0 i) rfl⟩
  | k + 1, s => by
      obtain ⟨em₁, hp₁, hv₁⟩ := openTraceSteps_replay dom traceTbl traceTree q k s
      let idx := dom.shiftedIdx q k
      let v := traceTbl idx
      let p := merkleOpen dom.logEvalLen traceTree idx
      refine ⟨em₁ ++ (v :: p), ?_, ?_⟩
      · rw [openTraceStepsProver_succ]
        change (openTraceStepsProver dom numQueries traceTbl traceTree q k s).bind _ = _
        rw [hp₁, PMF.pure_bind]
        simp only [sendOpening_apply, List.append_assoc]
        rfl
      · intro sV rest htc htrV
        have hstep1 := hv₁ sV ((v :: p) ++ rest) htc (by simpa [List.append_assoc] using htrV)
        have hdrop1 : sV.transcript.drop (sV.readPos + em₁.length) = (v :: p) ++ rest := by
          simpa [List.append_assoc] using drop_add_of_drop_eq (xs := em₁)
            (rest := (v :: p) ++ rest) (by simpa [List.append_assoc] using htrV)
        have hopen := readAndCheckOpening_of_treeConsistent
          (s := { sV with readPos := sV.readPos + em₁.length }) htc idx hdrop1
        have hlen : p.length = dom.logEvalLen := length_merkleOpen_of_treeConsistent htc idx
        rw [readTraceStepsVerifier_succ]
        change (readTraceStepsVerifier dom numQueries traceTree.rootHash q k sV).bind _ = _
        rw [hstep1, PMF.pure_bind]
        change (readAndCheckOpening _ _ _ _).bind _ = _
        rw [hopen, PMF.pure_bind]
        simp only [ProbStateM.ret_apply]
        congr 2
        refine Prod.ext ?_ ?_
        · funext i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp only [snocFin_last, Fin.val_last, idx]
          · simp only [snocFin_castSucc, Fin.val_castSucc]
        · ext
          · rfl
          · simp only [List.length_append, List.length_cons, hlen]
            omega
          · rfl
          · rfl
          · rfl

private theorem queryLoop_replay (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F)
    {T : F[X]} (hvalid : honestTraceValid spec T) (α : F)
    (traceTree compTree : MerkleTree F)
    (tFri : FRICommitState F dom.logEvalLen dom.logTraceLen)
    (tFinal : F)
    (cFri : FRICommitState F dom.logEvalLen spec.compDegLog)
    (cFinal : F)
    (rawQs : Fin numQueries → F) :
    ∀ (k : ℕ) (hk : k ≤ numQueries) (s : ChannelState F numQueries),
      ∃ emitted : List F,
        proverQueryLoop dom spec sampler numQueries
          (dom.evalTable T) (dom.evalTable (compositionPoly spec T α))
          traceTree compTree tFri cFri rawQs k hk s =
          PMF.pure (some ((), { s with transcript := s.transcript ++ emitted })) ∧
        ∀ (sV : ChannelState F numQueries) (rest : List F),
          TreeConsistent sV.oracleLog dom.logEvalLen (dom.evalTable T) traceTree →
          TreeConsistent sV.oracleLog dom.logEvalLen
            (dom.evalTable (compositionPoly spec T α)) compTree →
          HonestFRICommitInv dom.shift dom.h dom.hLogLe sV.oracleLog dom.logTraceLen le_rfl tFri →
          (∀ idx, tFri.layers (Fin.last dom.logTraceLen) idx = tFinal) →
          HonestFRICommitInv dom.shift dom.h spec.hCompLogLe sV.oracleLog spec.compDegLog le_rfl
            cFri →
          (∀ idx, cFri.layers (Fin.last spec.compDegLog) idx = cFinal) →
          sV.transcript.drop sV.readPos = emitted ++ rest →
          verifierQueryLoop dom spec sampler numQueries
            traceTree.rootHash compTree.rootHash α
            { roots := fun j ↦ (tFri.trees j).rootHash, challenges := tFri.challenges } tFinal
            { roots := fun j ↦ (cFri.trees j).rootHash, challenges := cFri.challenges } cFinal
            rawQs k hk sV =
            PMF.pure (some ((), { sV with readPos := sV.readPos + emitted.length }))
  | 0, _, s =>
      ⟨[], by simp [proverQueryLoop_zero, ProbStateM.ret_apply], fun sV _ _ _ _ _ _ _ _ ↦ by
        simp [verifierQueryLoop_zero, ProbStateM.ret_apply]⟩
  | k + 1, hk, s => by
      obtain ⟨em₁, hp₁, hv₁⟩ := queryLoop_replay dom spec sampler hvalid α traceTree compTree
        tFri tFinal cFri cFinal rawQs k (Nat.le_of_succ_le hk) s
      let q := sampler.projectQuery dom.evalLen_pos (rawQs ⟨k, hk⟩)
      let s₁ : ChannelState F numQueries := { s with transcript := s.transcript ++ em₁ }
      obtain ⟨emT, hpT, hvT⟩ :=
        openTraceSteps_replay dom (dom.evalTable T) traceTree q numSteps s₁
      let vC := dom.evalTable (compositionPoly spec T α) q
      let pC := merkleOpen dom.logEvalLen compTree q
      let s₂ : ChannelState F numQueries :=
        { s₁ with transcript := s₁.transcript ++ emT ++ (vC :: pC) }
      obtain ⟨emTF, hpTF, hvTF⟩ := friQuery_replay dom.shift dom.h dom.hLogLe tFri tFinal q s₂
      let s₃ : ChannelState F numQueries := { s₂ with transcript := s₂.transcript ++ emTF }
      obtain ⟨emCF, hpCF, hvCF⟩ := friQuery_replay dom.shift dom.h spec.hCompLogLe cFri cFinal q s₃
      let emStep := emT ++ (vC :: pC) ++ emTF ++ emCF
      refine ⟨em₁ ++ emStep, ?_, ?_⟩
      · rw [proverQueryLoop_succ]
        change (proverQueryLoop dom spec sampler numQueries _ _ _ _ _ _ _ k _ s).bind _ = _
        rw [hp₁, PMF.pure_bind]
        change (openTraceStepsProver dom numQueries _ _ q numSteps s₁).bind _ = _
        rw [hpT, PMF.pure_bind]
        change (sendOpening vC pC _).bind _ = _
        rw [sendOpening_apply, PMF.pure_bind]
        change (friQueryProver dom.hLogLe tFri q s₂).bind _ = _
        rw [hpTF, PMF.pure_bind]
        simpa [s₁, s₂, s₃, emStep, List.append_assoc] using hpCF
      · intro sV rest htcT htcC htInv htConst hcInv hcConst htrV
        have hstep1 := hv₁ sV (emStep ++ rest) htcT htcC htInv htConst hcInv hcConst
          (by simpa [List.append_assoc] using htrV)
        have hdrop1 : sV.transcript.drop (sV.readPos + em₁.length) =
            emT ++ ((vC :: pC) ++ emTF ++ emCF ++ rest) := by
          simpa [emStep, List.append_assoc] using drop_add_of_drop_eq (xs := em₁)
            (rest := emStep ++ rest) (by simpa [List.append_assoc] using htrV)
        have hstepT := hvT { sV with readPos := sV.readPos + em₁.length }
          ((vC :: pC) ++ emTF ++ emCF ++ rest) htcT hdrop1
        have hdrop2 : sV.transcript.drop (sV.readPos + em₁.length + emT.length) =
            (vC :: pC) ++ (emTF ++ emCF ++ rest) := by
          simpa [List.append_assoc] using drop_add_of_drop_eq (xs := emT)
            (rest := (vC :: pC) ++ emTF ++ emCF ++ rest) hdrop1
        have hstepC := readAndCheckOpening_of_treeConsistent
          (s := { sV with readPos := sV.readPos + em₁.length + emT.length }) htcC q hdrop2
        have hlenC : pC.length = dom.logEvalLen := length_merkleOpen_of_treeConsistent htcC q
        have hair : vC = verifierAirRhs spec α q
            (fun i : Fin numSteps ↦ dom.evalTable T (dom.shiftedIdx q i.val)) :=
          eval_compositionPoly_eq_verifierAirRhs spec hvalid α q
        have hdrop3 : sV.transcript.drop
            (sV.readPos + em₁.length + emT.length + (dom.logEvalLen + 1)) =
            emTF ++ (emCF ++ rest) := by
          have := drop_add_of_drop_eq (xs := vC :: pC) (rest := emTF ++ emCF ++ rest) hdrop2
          simpa [hlenC] using this
        have hstepTF := hvTF
          { sV with readPos := sV.readPos + em₁.length + emT.length + (dom.logEvalLen + 1) }
          (emCF ++ rest) htInv.1 htInv.2.2 htConst hdrop3
        have hdrop4 : sV.transcript.drop
            (sV.readPos + em₁.length + emT.length + (dom.logEvalLen + 1) + emTF.length) =
            emCF ++ rest := by
          simpa [List.append_assoc] using drop_add_of_drop_eq (xs := emTF)
            (rest := emCF ++ rest) hdrop3
        have hstepCF := hvCF
          { sV with readPos := sV.readPos + em₁.length + emT.length + (dom.logEvalLen + 1) +
              emTF.length }
          rest hcInv.1 hcInv.2.2 hcConst hdrop4
        rw [verifierQueryLoop_succ]
        change (verifierQueryLoop dom spec sampler numQueries _ _ _ _ _ _ _ _ k _ sV).bind _ = _
        rw [hstep1, PMF.pure_bind]
        change (readTraceStepsVerifier dom numQueries _ q numSteps _).bind _ = _
        rw [hstepT, PMF.pure_bind]
        change (readAndCheckOpening _ _ _ _).bind _ = _
        rw [hstepC, PMF.pure_bind]
        change ((ProbStateM.assert (vC = verifierAirRhs spec α q
          (fun i : Fin numSteps ↦ dom.evalTable T (dom.shiftedIdx q i.val)))).bind _) _ = _
        rw [ProbStateM.assert_eq_ret_of_true hair, ProbStateM.ret_bind]
        change (friQueryVerifier dom.shift dom.h dom.hLogLe _ tFinal q _).bind _ = _
        rw [hstepTF, PMF.pure_bind]
        change friQueryVerifier dom.shift dom.h spec.hCompLogLe _ cFinal q _ = _
        rw [hstepCF]
        refine congrArg PMF.pure (congrArg some (Prod.ext rfl ?_))
        ext
        · rfl
        · simp only [List.length_append, List.length_cons, emStep, hlenC]
          omega
        · rfl
        · rfl
        · rfl

end CoupledReplay

/-! ### Main Honest Completeness Theorems (`Completeness/Completeness_Verifier.thy`) -/

section MainCompleteness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  (dom : StarkDomain F) {numSteps : ℕ} (spec : StarkSpec F dom numSteps)
  (sampler : QuerySampler F) (numQueries : ℕ)

/-- Deterministic no-failure support theorem for honest `starkExec`. -/
theorem none_not_mem_support_starkExec {T : F[X]} (hvalid : honestTraceValid spec T) :
    none ∉ (starkExec dom spec sampler numQueries T initChannelState).support := by
  have hwf0 :
      OracleLogWellFormed (initChannelState (F := F) (numQueries := numQueries)).oracleLog := .nil
  have hdomEq : dom.evalDomain = cosetEval dom.shift dom.h dom.logEvalLen 0 :=
    dom.evalDomain_eq_cosetEval_zero
  have hT_rs : dom.evalTable T ∈ reedSolomon (cosetEval dom.shift dom.h dom.logEvalLen 0)
      (2 ^ dom.logTraceLen) := by
    rw [← hdomEq]
    exact dom.evalTable_mem_reedSolomon hvalid.1
  have hprover_no_fail :
      none ∉ (proverMonad dom spec sampler numQueries T initChannelState).support := by
    rw [proverMonad_eq]
    have hmcT := merkleCreateRec_support dom.logEvalLen (dom.evalTable T)
      (initChannelState (F := F) (numQueries := numQueries)) hwf0
    refine ProbStateM.none_not_mem_support_bind hmcT.1 fun traceTree s₁ hs₁ ↦ ?_
    obtain ⟨hwf₁, -, htcT₁, -, -, -, -⟩ := hmcT.2 traceTree s₁ hs₁
    refine ProbStateM.none_not_mem_support_bind (by simp [send_apply])
      fun _ s₂ hs₂ ↦ ?_
    simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hs₂
    rcases hs₂ with ⟨-, rfl⟩
    have hab₁ := absorb_support traceTree.rootHash
      { s₁ with transcript := s₁.transcript ++ [traceTree.rootHash] } hwf₁
    refine ProbStateM.none_not_mem_support_bind hab₁.1 fun _ s₃ hs₃ ↦ ?_
    obtain ⟨hwf₃, hext₁₃, -, -, -, -⟩ := hab₁.2 s₃ hs₃
    have hchα := challenge_support s₃ hwf₃
    refine ProbStateM.none_not_mem_support_bind hchα.1 fun α s₄ hs₄ ↦ ?_
    obtain ⟨hwf₄, hext₃₄, -, -, -, -, -⟩ := hchα.2 α s₄ hs₄
    have habα := absorb_support α s₄ hwf₄
    refine ProbStateM.none_not_mem_support_bind habα.1 fun _ s₅ hs₅ ↦ ?_
    obtain ⟨hwf₅, hext₄₅, -, -, -, -⟩ := habα.2 s₅ hs₅
    have hmcC := merkleCreateRec_support dom.logEvalLen (dom.evalTable (compositionPoly spec T α))
      s₅ hwf₅
    refine ProbStateM.none_not_mem_support_bind hmcC.1 fun compTree s₆ hs₆ ↦ ?_
    obtain ⟨hwf₆, hext₅₆, htcC₆, -, -, -, -⟩ := hmcC.2 compTree s₆ hs₆
    refine ProbStateM.none_not_mem_support_bind (by simp [send_apply])
      fun _ s₇ hs₇ ↦ ?_
    simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hs₇
    rcases hs₇ with ⟨-, rfl⟩
    have habC := absorb_support compTree.rootHash
      { s₆ with transcript := s₆.transcript ++ [compTree.rootHash] } hwf₆
    refine ProbStateM.none_not_mem_support_bind habC.1 fun _ s₈ hs₈ ↦ ?_
    obtain ⟨hwf₈, hext₆₈, -, -, -, -⟩ := habC.2 s₈ hs₈
    have hext₁₈ : OracleLogExtends s₁.oracleLog s₈.oracleLog :=
      oracleLogExtends_trans hext₁₃ (oracleLogExtends_trans hext₃₄
        (oracleLogExtends_trans hext₄₅ (oracleLogExtends_trans hext₅₆ hext₆₈)))
    have hfriT := friCommit_replay dom.shift dom.h dom.hShiftNe dom.h2 dom.isPrimitiveRoot_h
      dom.hLogLe (dom.evalTable T) traceTree hT_rs s₈ hwf₈
      (treeConsistent_mono hwf₈ hext₁₈ htcT₁)
    refine ProbStateM.none_not_mem_support_bind hfriT.1 fun tPair s₉ hs₉ ↦ ?_
    obtain ⟨hwf₉, hext₈₉, -, -, -⟩ := hfriT.2 tPair.1 tPair.2 s₉ hs₉
    have hC_rs : dom.evalTable (compositionPoly spec T α) ∈
        reedSolomon (cosetEval dom.shift dom.h dom.logEvalLen 0) (2 ^ spec.compDegLog) := by
      rw [← hdomEq]
      exact dom.evalTable_mem_reedSolomon (degree_compositionPoly_lt_compDim spec hvalid α)
    have hfriC := friCommit_replay dom.shift dom.h dom.hShiftNe dom.h2 dom.isPrimitiveRoot_h
      spec.hCompLogLe (dom.evalTable (compositionPoly spec T α)) compTree hC_rs s₉ hwf₉
      (treeConsistent_mono hwf₉ (oracleLogExtends_trans hext₆₈ hext₈₉) htcC₆)
    refine ProbStateM.none_not_mem_support_bind hfriC.1 fun cPair s₁₀ hs₁₀ ↦ ?_
    obtain ⟨hwf₁₀, -, -, -, -⟩ := hfriC.2 cPair.1 cPair.2 s₁₀ hs₁₀
    have hqb := getQueryBatch_support s₁₀ hwf₁₀
    refine ProbStateM.none_not_mem_support_bind hqb.1 fun rawQs s₁₁ _ ↦ ?_
    obtain ⟨_, hpq, _⟩ := queryLoop_replay dom spec sampler hvalid α traceTree compTree
      tPair.1 tPair.2 cPair.1 cPair.2 rawQs numQueries le_rfl s₁₁
    rw [hpq]
    simp
  refine ProbStateM.none_not_mem_support_bind hprover_no_fail fun _ sP hsP ↦ ?_
  refine ProbStateM.none_not_mem_support_bind (by simp [ProbStateM.modify_apply]) fun _ sR hsR ↦ ?_
  simp only [ProbStateM.mem_support_modify_iff, Option.some.injEq, Prod.mk.injEq] at hsR
  rcases hsR with ⟨-, rfl⟩
  -- Extract the honest prover execution trace from `hsP`
  rw [proverMonad_eq, ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨traceTree, s₁, hs₁, hsP⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨_, s₂, hs₂, hsP⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨_, s₃, hs₃, hsP⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨α, s₄, hs₄, hsP⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨_, s₅, hs₅, hsP⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨compTree, s₆, hs₆, hsP⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨_, s₇, hs₇, hsP⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨_, s₈, hs₈, hsP⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨⟨tFri, tFinal⟩, s₉, hs₉, hsP⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨⟨cFri, cFinal⟩, s₁₀, hs₁₀, hsP⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hsP
  rcases hsP with ⟨rawQs, s₁₁, hs₁₁, hsQ⟩
  obtain ⟨hwf₁, _, htcT₁, htr₁, _, hfs₁, hcc₁⟩ :=
    (merkleCreateRec_support dom.logEvalLen (dom.evalTable T) initChannelState hwf0).2
      traceTree s₁ hs₁
  simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hs₂
  rcases hs₂ with ⟨-, rfl⟩
  obtain ⟨hwf₃, hext₁₃, hlu_abT, htr₃, _, hcc₃⟩ :=
    (absorb_support traceTree.rootHash
      { s₁ with transcript := s₁.transcript ++ [traceTree.rootHash] } hwf₁).2 s₃ hs₃
  obtain ⟨hwf₄, hext₃₄, hlu_α, htr₄, _, hfs₄, hcc₄⟩ := (challenge_support s₃ hwf₃).2 α s₄ hs₄
  obtain ⟨hwf₅, hext₄₅, hlu_abα, htr₅, _, hcc₅⟩ := (absorb_support α s₄ hwf₄).2 s₅ hs₅
  obtain ⟨hwf₆, hext₅₆, htcC₆, htr₆, _, hfs₆, hcc₆⟩ :=
    (merkleCreateRec_support dom.logEvalLen (dom.evalTable (compositionPoly spec T α)) s₅ hwf₅).2
      compTree s₆ hs₆
  simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hs₇
  rcases hs₇ with ⟨-, rfl⟩
  obtain ⟨hwf₈, hext₆₈, hlu_abC, htr₈, _, hcc₈⟩ :=
    (absorb_support compTree.rootHash
      { s₆ with transcript := s₆.transcript ++ [compTree.rootHash] } hwf₆).2 s₈ hs₈
  have hext₁₈ : OracleLogExtends s₁.oracleLog s₈.oracleLog :=
    oracleLogExtends_trans hext₁₃ (oracleLogExtends_trans hext₃₄
      (oracleLogExtends_trans hext₄₅ (oracleLogExtends_trans hext₅₆ hext₆₈)))
  obtain ⟨hwf₉, hext₈₉, htInv₉, htConst, emTF, htr₉, hrepTF⟩ :=
    (friCommit_replay dom.shift dom.h dom.hShiftNe dom.h2 dom.isPrimitiveRoot_h
      dom.hLogLe (dom.evalTable T) traceTree hT_rs s₈ hwf₈
      (treeConsistent_mono hwf₈ hext₁₈ htcT₁)).2 tFri tFinal s₉ hs₉
  have hC_rs : dom.evalTable (compositionPoly spec T α) ∈
      reedSolomon (cosetEval dom.shift dom.h dom.logEvalLen 0) (2 ^ spec.compDegLog) := by
    rw [← hdomEq]
    exact dom.evalTable_mem_reedSolomon (degree_compositionPoly_lt_compDim spec hvalid α)
  obtain ⟨hwf₁₀, hext₉₁₀, hcInv₁₀, hcConst, emCF, htr₁₀, hrepCF⟩ :=
    (friCommit_replay dom.shift dom.h dom.hShiftNe dom.h2 dom.isPrimitiveRoot_h
      spec.hCompLogLe (dom.evalTable (compositionPoly spec T α)) compTree hC_rs s₉ hwf₉
      (treeConsistent_mono hwf₉ (oracleLogExtends_trans hext₆₈ hext₈₉) htcC₆)).2
      cFri cFinal s₁₀ hs₁₀
  obtain ⟨hwf₁₁, hext₁₀₁₁, hlu_qb, htr₁₁, _, hfs₁₁, _⟩ :=
    (getQueryBatch_support s₁₀ hwf₁₀).2 rawQs s₁₁ hs₁₁
  obtain ⟨emQ, hpQ, hvQ⟩ := queryLoop_replay dom spec sampler hvalid α traceTree compTree
    tFri tFinal cFri cFinal rawQs numQueries le_rfl s₁₁
  rw [hpQ, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hsQ
  rcases hsQ with ⟨-, rfl⟩
  -- Now replay `verifyMonad` deterministically on `resetVerifierState sFinal`!
  let sV0 : ChannelState F numQueries :=
    resetVerifierState { s₁₁ with transcript := s₁₁.transcript ++ emQ }
  have htrFinal : sV0.transcript =
      [traceTree.rootHash] ++ [compTree.rootHash] ++ emTF ++ emCF ++ emQ := by
    change s₁₁.transcript ++ emQ = _
    rw [htr₁₁, htr₁₀, htr₉, htr₈, htr₆, htr₅, htr₄, htr₃, htr₁]
    simp [initChannelState_transcript, List.append_assoc]
  have hext₃P : OracleLogExtends s₃.oracleLog sV0.oracleLog :=
    oracleLogExtends_trans hext₃₄ (oracleLogExtends_trans hext₄₅
      (oracleLogExtends_trans hext₅₆ (oracleLogExtends_trans hext₆₈
        (oracleLogExtends_trans hext₈₉ (oracleLogExtends_trans hext₉₁₀ hext₁₀₁₁)))))
  have hext₄P : OracleLogExtends s₄.oracleLog sV0.oracleLog :=
    oracleLogExtends_trans hext₄₅ (oracleLogExtends_trans hext₅₆ (oracleLogExtends_trans hext₆₈
      (oracleLogExtends_trans hext₈₉ (oracleLogExtends_trans hext₉₁₀ hext₁₀₁₁))))
  have hext₅P : OracleLogExtends s₅.oracleLog sV0.oracleLog :=
    oracleLogExtends_trans hext₅₆ (oracleLogExtends_trans hext₆₈
      (oracleLogExtends_trans hext₈₉ (oracleLogExtends_trans hext₉₁₀ hext₁₀₁₁)))
  have hext₈P : OracleLogExtends s₈.oracleLog sV0.oracleLog :=
    oracleLogExtends_trans hext₈₉ (oracleLogExtends_trans hext₉₁₀ hext₁₀₁₁)
  have hext₉P : OracleLogExtends s₉.oracleLog sV0.oracleLog :=
    oracleLogExtends_trans hext₉₁₀ hext₁₀₁₁
  have hwfP : OracleLogWellFormed sV0.oracleLog := hwf₁₁
  have hlu_abTV : fieldLookup sV0.oracleLog (.absorb 0 traceTree.rootHash) = some s₃.fsState := by
    have h0 : s₁.fsState = 0 := hfs₁
    exact h0 ▸ fieldLookup_mono hwfP hext₃P hlu_abT
  have hlu_αV : fieldLookup sV0.oracleLog (.challenge 0 s₃.fsState) = some α := by
    have h0 : s₃.challengeCounter = 0 := hcc₃.trans hcc₁
    exact h0 ▸ fieldLookup_mono hwfP hext₄P hlu_α
  have hlu_abαV : fieldLookup sV0.oracleLog (.absorb s₃.fsState α) = some s₅.fsState :=
    hfs₄ ▸ fieldLookup_mono hwfP hext₅P hlu_abα
  have hlu_abCV : fieldLookup sV0.oracleLog (.absorb s₅.fsState compTree.rootHash) =
      some s₈.fsState :=
    hfs₆ ▸ fieldLookup_mono hwfP hext₈P hlu_abC
  have hlu_qbV : queryLookup sV0.oracleLog s₁₀.fsState = some rawQs := hlu_qb
  have hread1 := read_of_prefix (s := sV0) (x := traceTree.rootHash)
    (rest := compTree.rootHash :: (emTF ++ emCF ++ emQ))
    (by
      change sV0.transcript.drop 0 = _
      rw [htrFinal]
      simp [List.append_assoc])
  have hread2 := read_of_prefix
    (s := { sV0 with readPos := 1, fsState := s₅.fsState, challengeCounter := 1 })
    (x := compTree.rootHash) (rest := emTF ++ emCF ++ emQ)
    (by
      change sV0.transcript.drop 1 = _
      rw [htrFinal]
      simp [List.append_assoc])
  have hTF_rep := hrepTF { sV0 with readPos := 2, fsState := s₈.fsState, challengeCounter := 1 }
    (emCF ++ emQ) hwfP hext₉P rfl
    (by rw [hcc₈, hcc₆, hcc₅, hcc₄, hcc₃, hcc₁]; rfl)
    (by
      change sV0.transcript.drop 2 = _
      rw [htrFinal]
      simp [List.append_assoc])
  have hCF_rep := hrepCF
    { sV0 with
      readPos := 2 + emTF.length
      fsState := s₉.fsState
      challengeCounter := s₉.challengeCounter }
    emQ hwfP hext₁₀₁₁ rfl rfl
    (by
      have h2 : sV0.transcript.drop 2 = emTF ++ (emCF ++ emQ) := by
        rw [htrFinal]
        simp [List.append_assoc]
      exact drop_add_of_drop_eq h2)
  have hQ_rep := hvQ
    { sV0 with
      readPos := 2 + emTF.length + emCF.length
      fsState := s₁₀.fsState
      challengeCounter := s₁₀.challengeCounter }
    [] (treeConsistent_mono hwfP (oracleLogExtends_trans hext₁₈ hext₈P) htcT₁)
    (treeConsistent_mono hwfP (oracleLogExtends_trans hext₆₈ hext₈P) htcC₆)
    ⟨fun j ↦ treeConsistent_mono hwfP hext₉P (htInv₉.1 j), htInv₉.2.1, htInv₉.2.2⟩ htConst
    ⟨fun j ↦ treeConsistent_mono hwfP hext₁₀₁₁ (hcInv₁₀.1 j), hcInv₁₀.2.1, hcInv₁₀.2.2⟩ hcConst
    (by
      have h2 : sV0.transcript.drop 2 = emTF ++ (emCF ++ emQ) := by
        rw [htrFinal]
        simp [List.append_assoc]
      have h1 := drop_add_of_drop_eq h2
      have h3 := drop_add_of_drop_eq h1
      simpa using h3)
  have hverify_pure : verifyMonad dom spec sampler numQueries sV0 =
      PMF.pure (some ((), { sV0 with
        readPos := 2 + emTF.length + emCF.length + emQ.length
        fsState := s₁₀.fsState
        challengeCounter := s₁₀.challengeCounter })) := by
    rw [verifyMonad_eq]
    change (read sV0).bind _ = _
    rw [hread1, PMF.pure_bind]
    change (absorb traceTree.rootHash { sV0 with readPos := 1 }).bind _ = _
    rw [absorb_of_lookup (s := { sV0 with readPos := 1 }) hlu_abTV, PMF.pure_bind]
    change (challenge { sV0 with readPos := 1, fsState := s₃.fsState }).bind _ = _
    rw [challenge_of_lookup (s := { sV0 with readPos := 1, fsState := s₃.fsState }) hlu_αV,
      PMF.pure_bind]
    change (absorb α { sV0 with readPos := 1, fsState := s₃.fsState, challengeCounter := 1 }).bind _
      = _
    rw [absorb_of_lookup (s := { sV0 with
        readPos := 1
        fsState := s₃.fsState
        challengeCounter := 1 }) hlu_abαV, PMF.pure_bind]
    change (read { sV0 with readPos := 1, fsState := s₅.fsState, challengeCounter := 1 }).bind _ = _
    rw [hread2, PMF.pure_bind]
    change (absorb compTree.rootHash
        { sV0 with readPos := 2, fsState := s₅.fsState, challengeCounter := 1 }).bind _ = _
    rw [absorb_of_lookup (s := { sV0 with
        readPos := 2
        fsState := s₅.fsState
        challengeCounter := 1 }) hlu_abCV, PMF.pure_bind]
    change (friCommitVerifier traceTree.rootHash dom.logTraceLen
        { sV0 with readPos := 2, fsState := s₈.fsState, challengeCounter := 1 }).bind _ = _
    rw [hTF_rep, PMF.pure_bind]
    change (friCommitVerifier compTree.rootHash spec.compDegLog
        { sV0 with
          readPos := 2 + emTF.length
          fsState := s₉.fsState
          challengeCounter := s₉.challengeCounter }).bind _ = _
    rw [hCF_rep, PMF.pure_bind]
    change (getQueryBatch
        { sV0 with
          readPos := 2 + emTF.length + emCF.length
          fsState := s₁₀.fsState
          challengeCounter := s₁₀.challengeCounter }).bind _ = _
    rw [getQueryBatch_of_lookup (s := { sV0 with
        readPos := 2 + emTF.length + emCF.length
        fsState := s₁₀.fsState
        challengeCounter := s₁₀.challengeCounter }) hlu_qbV, PMF.pure_bind]
    exact hQ_rep
  change none ∉ (verifyMonad dom spec sampler numQueries sV0).support
  rw [hverify_pure]
  simp

/-- **WP Completeness Reduction** (`Completeness/Completeness_Verifier.thy:
completeness_wp_reduction`, Section 5): an honest valid trace has exact verifier rejection
probability `0`. -/
theorem completeness_wp_reduction {T : F[X]} (hvalid : honestTraceValid spec T) :
    wpError (starkExec dom spec sampler numQueries T) initChannelState = 0 :=
  wpError_eq_zero_of_support (none_not_mem_support_starkExec dom spec sampler numQueries hvalid)

/-- **Honest Completeness Theorem** (`Completeness/Completeness_Verifier.thy: completeness`,
Section 5 and Appendix B): under `honestTraceValid spec T`, the probability that the verifier
rejects (`none`) is at most `0`. -/
theorem completeness {T : F[X]} (hvalid : honestTraceValid spec T) :
    wpError (starkExec dom spec sampler numQueries T) initChannelState ≤ 0 :=
  le_of_eq (completeness_wp_reduction dom spec sampler numQueries hvalid)

/-- **Honest Acceptance Probability One**: under `honestTraceValid spec T`, the verifier accepts
with exact probability `1`. -/
theorem completeness_accept_prob_one {T : F[X]} (hvalid : honestTraceValid spec T) :
    wpSuccess (starkExec dom spec sampler numQueries T) (fun _ _ ↦ True) initChannelState = 1 :=
  wpSuccess_true_eq_one_of_wpError_zero
    (completeness_wp_reduction dom spec sampler numQueries hvalid)

end MainCompleteness

end Papers.arxiv_2608_01965
