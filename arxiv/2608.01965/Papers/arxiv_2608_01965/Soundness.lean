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

public import Papers.arxiv_2608_01965.VerifierWP
import CslibFrontier.Foundations.Data.Hamming

/-!
# Staged STARK Soundness Theorem and Random-Oracle Adversary Instantiation

Formalizes the staged adversary security experiment, semantic random-oracle budget interface
(`StagedBudgets`, `stagedBudgetWellformed`, `stagedAdversaryControlled`), explicit concrete
soundness bound (`concreteRestrictedTraceStarkSoundnessBoundFor`), deterministic bad-event
decomposition (`verifyMonad_accept_implies_bad_event`), the headline public soundness theorem
`stark_soundness`, and a concrete syntactic random-oracle adversary language (`OracleAdversary`,
`stagedAdversaryControlled_of_oracleAdversary`, `stark_soundness_rom`) discharging all semantic
budget predicates unconditionally under standard Lean axioms, corresponding to Sections 6–8 and
Appendices B–C of `arXiv:2608.01965`.

## Main definitions

* `SoundnessParams`: unique-decoding proximity radii `(eT, eC)` for Trace FRI and Composition FRI.
* `StagedBudgets`, `stagedBudgetWellformed`, `stagedAdversaryControlled`: generic random-oracle
  adversary budget interface (`Soundness/Staged_Security_Experiment_Core.thy`).
* `concreteRestrictedTraceStarkSoundnessBoundFor`: explicit concrete soundness bound decomposing
  into freshness/collision, composition randomization, Trace FRI commit/query, Composition FRI
  commit/query, and AIR query-consistency terms.
* `OracleAdversary`: syntactic query-bounded adaptive random-oracle adversary language grounding
  `stagedAdversaryControlled`.

## Main results

* `verifyMonad_accept_implies_bad_event`: 7-way deterministic bad-event decomposition of any
  accepting verifier run.
* `stark_soundness`: headline staged STARK soundness theorem
  (`Soundness/Soundness_FRI_Trace_Restricted_Query_Endpoint.thy`, Section 6 and Appendix B).
* `stagedAdversaryControlled_of_oracleAdversary` and `stark_soundness_rom`: unconditional
  discharge of the semantic adversary interface for any query-bounded ROM adversary program.
-/

public section

namespace Papers.arxiv_2608_01965

open scoped BigOperators ENNReal
open Polynomial Cslib.Code Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.FRI Cslib.Probability
open QuerySampler

/-! ### Soundness parameters and unique-decoding polynomial recovery -/

/-- Unique-decoding proximity radii `(eT, eC)` for Trace FRI and Composition FRI. -/
structure SoundnessParams (F : Type) [Field F] (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) where
  /-- Trace FRI proximity radius `eT`. -/
  eT : ℕ
  /-- Composition FRI proximity radius `eC`. -/
  eC : ℕ
  /-- Unique-decoding radius condition `2 * eT + traceLen ≤ evalLen` for Trace FRI. -/
  hUniqueT : 2 * eT + dom.traceLen ≤ dom.evalLen
  /-- Unique-decoding radius condition `2 * eC + 2 ^ compDegLog ≤ evalLen` for Composition FRI. -/
  hUniqueC : 2 * eC + 2 ^ spec.compDegLog ≤ dom.evalLen

section UniqueDecodingAndBadPreds

variable {F : Type} [Field F] {numQueries : ℕ}

/-- Uniqueness of low-degree trace polynomial within unique-decoding radius `e` of a word `f`. -/
theorem eq_of_hammingDist_evalTable_le [DecidableEq F] {dom : StarkDomain F} {k e : ℕ}
    (huniq : 2 * e + k ≤ dom.evalLen) {f : Fin dom.evalLen → F} {p₁ p₂ : F[X]}
    (hp₁ : p₁.degree < (k : ℕ)) (hp₂ : p₂.degree < (k : ℕ))
    (h₁ : hammingDist f (dom.evalTable p₁) ≤ e)
    (h₂ : hammingDist f (dom.evalTable p₂) ≤ e) :
    p₁ = p₂ := by
  have heval : dom.evalTable p₁ = dom.evalTable p₂ :=
    eq_of_hammingDist_le_reedSolomon dom.evalDomain_injective (by simpa using huniq)
      (dom.evalTable_mem_reedSolomon hp₁) (dom.evalTable_mem_reedSolomon hp₂) h₁ h₂
  by_contra hne
  have hk_le : k ≤ dom.evalLen := by omega
  have h1 : p₁.natDegree ≤ k - 1 := by
    by_cases h0 : p₁ = 0
    · simp [h0]
    · have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hp₁; omega
  have h2 : p₂.natDegree ≤ k - 1 := by
    by_cases h0 : p₂ = 0
    · simp [h0]
    · have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hp₂; omega
  have hcard := card_filter_eval_eq_eval_le dom.evalDomain_injective h1 h2 hne
  have hall : (Finset.univ.filter fun i : Fin dom.evalLen ↦
      p₁.eval (dom.evalDomain i) = p₂.eval (dom.evalDomain i)) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact congrFun heval i
  rw [hall, Finset.card_univ, Fintype.card_fin] at hcard
  have hkPos : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    subst hkeq
    simp only [Nat.cast_zero] at hp₁ hp₂
    have hp10 : p₁ = 0 := by
      by_contra h0
      rw [Polynomial.degree_eq_natDegree h0] at hp₁
      exact absurd hp₁ (by simp)
    have hp20 : p₂ = 0 := by
      by_contra h0
      rw [Polynomial.degree_eq_natDegree h0] at hp₂
      exact absurd hp₂ (by simp)
    exact hne (hp10.trans hp20.symm)
  omega

/-- Total number of sponge messages absorbed before `getQueryBatch` in `verifyMonad`. -/
@[expose] def starkQueryMsgsLen (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) : ℕ :=
  5 + 2 * dom.logTraceLen + 2 * spec.compDegLog

/-- Prefix-local field-oracle bad event for composition randomization `α`
(`Soundness/Soundness_Bad_Events.thy: composition_randomization_bad`, Section 7.2). -/
def BadCompositionAlphaPred [Fintype F] [DecidableEq F] (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sp : SoundnessParams F dom spec)
    (rest : OracleLog F numQueries) (k : HashKey F) (α : F) : Prop :=
  OracleLogWellFormed rest ∧ ¬ FreshHitsKnownLog rest ∧
    match k with
    | .challenge ctr st₁ =>
        ctr = 0 ∧
        ∃ traceRoot : F, AbsorbChain rest [traceRoot] st₁ ∧
          ∃ T : F[X], T.degree < dom.traceLen ∧
            hammingDist (extractTable rest traceRoot dom.logEvalLen) (dom.evalTable T) ≤ sp.eT ∧
            α ∈ badAlphaSet spec T
    | _ => False

/-- **Unconditional cardinality bound on `BadCompositionAlphaPred`** when `¬ existsValidTrace spec`:
for EVERY prefix log `rest` and key `k`, at most `spec.constraints.length - 1` challenges hit
`BadCompositionAlphaPred`. -/
theorem card_badCompositionAlphaPred_le [Fintype F] [DecidableEq F]
    (dom : StarkDomain F) {numSteps : ℕ} (spec : StarkSpec F dom numSteps)
    (sp : SoundnessParams F dom spec) (hfalse : ¬ existsValidTrace spec)
    (rest : OracleLog F numQueries) (k : HashKey F)
    [DecidablePred (BadCompositionAlphaPred dom spec sp rest k)] :
    (Finset.univ.filter (BadCompositionAlphaPred dom spec sp rest k)).card ≤
      spec.constraints.length - 1 := by
  classical
  by_cases hclean : OracleLogWellFormed rest ∧ ¬ FreshHitsKnownLog rest
  · cases k with
    | leaf x =>
        have he :
            Finset.univ.filter (BadCompositionAlphaPred dom spec sp rest (.leaf x)) = ∅ := by
          ext α; simp [BadCompositionAlphaPred]
        rw [he]; simp
    | node x y =>
        have he :
            Finset.univ.filter (BadCompositionAlphaPred dom spec sp rest (.node x y)) = ∅ := by
          ext α; simp [BadCompositionAlphaPred]
        rw [he]; simp
    | absorb x y =>
        have he :
            Finset.univ.filter (BadCompositionAlphaPred dom spec sp rest (.absorb x y)) = ∅ := by
          ext α; simp [BadCompositionAlphaPred]
        rw [he]; simp
    | challenge ctr st₁ =>
        by_cases hex : ∃ (traceRoot : F) (T : F[X]),
            AbsorbChain rest [traceRoot] st₁ ∧ T.degree < dom.traceLen ∧
              hammingDist (extractTable rest traceRoot dom.logEvalLen) (dom.evalTable T) ≤ sp.eT
        · rcases hex with ⟨r₀, T₀, hch₀, hdeg₀, hdist₀⟩
          have hsub : Finset.univ.filter
                (BadCompositionAlphaPred dom spec sp rest (.challenge ctr st₁)) ⊆
              badAlphaSet spec T₀ := by
            intro α hα
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              BadCompositionAlphaPred] at hα
            rcases hα with ⟨-, -, -, r, hch, T, hdeg, hdist, hbad⟩
            have hreq : [r] = [r₀] := absorbChain_unique hclean.1 hclean.2 hch hch₀
            have hr : r = r₀ := (List.cons.inj hreq).1
            subst hr
            have hTeq : T = T₀ :=
              eq_of_hammingDist_evalTable_le sp.hUniqueT hdeg hdeg₀ hdist hdist₀
            subst hTeq
            exact hbad
          have hinv : ¬ honestTraceValid spec T₀ := fun hv ↦ hfalse ⟨T₀, hv⟩
          exact (Finset.card_le_card hsub).trans (card_badAlphaSet_le spec hdeg₀ hinv)
        · have he : Finset.univ.filter
              (BadCompositionAlphaPred dom spec sp rest (.challenge ctr st₁)) = ∅ := by
            ext α
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, BadCompositionAlphaPred]
            rintro ⟨-, -, -, r, hch, T, hdeg, hdist, -⟩
            exact hex ⟨r, T, hch, hdeg, hdist⟩
          rw [he]; simp
  · have he : Finset.univ.filter (BadCompositionAlphaPred dom spec sp rest k) = ∅ := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        BadCompositionAlphaPred]
      rintro ⟨hwf, hcl, -⟩
      exact hclean ⟨hwf, hcl⟩
    rw [he]; simp

/-- Prefix-local query-batch bad event for AIR query consistency
(`Soundness/Soundness_Core_Base.thy: query_error_bound`, Section 7.3). -/
def BadQueryConsistencyPred [Fintype F] [DecidableEq F] (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F)
    (sp : SoundnessParams F dom spec)
    (rest : OracleLog F numQueries) (stQ : F) (rawQs : Fin numQueries → F) : Prop :=
  OracleLogWellFormed rest ∧ ¬ FreshHitsKnownLog rest ∧
    ∃ msgsQ : List F, msgsQ.length = starkQueryMsgsLen dom spec ∧ AbsorbChain rest msgsQ stQ ∧
      let rev := msgsQ.reverse
      let fT := extractTable rest (rev.getD 0 0) dom.logEvalLen
      let α := rev.getD 1 0
      let fC := extractTable rest (rev.getD 2 0) dom.logEvalLen
      (∃ T : F[X], T.degree < dom.traceLen ∧ hammingDist fT (dom.evalTable T) ≤ sp.eT ∧
        α ∉ badAlphaSet spec T) ∧
      (∃ Q : F[X], Q.degree < (2 ^ spec.compDegLog : ℕ) ∧
        hammingDist fC (dom.evalTable Q) ≤ sp.eC) ∧
      ∀ a : Fin numQueries,
        let q := sampler.projectQuery dom.evalLen_pos (rawQs a)
        fC q = verifierAirRhs spec α q (fun s ↦ fT (dom.shiftedIdx q s.val))

/-- **Unconditional probability bound on `BadQueryConsistencyPred`**: for EVERY prefix log `rest`
and sponge state `stQ`, a uniformly sampled query batch hits `BadQueryConsistencyPred` with
probability at most
`(rawPreimageUpper |F| evalLen (numSteps * eT + eC + (2 ^ compDegLog - 1) + traceLen) / |F|) ^
numQueries`. -/
theorem toOuterMeasure_badQueryConsistencyPred_le [Fintype F] [DecidableEq F]
    (dom : StarkDomain F) {numSteps : ℕ} (spec : StarkSpec F dom numSteps)
    (sampler : QuerySampler F) (sp : SoundnessParams F dom spec)
    (rest : OracleLog F numQueries) (stQ : F) :
    (PMF.uniformOfFintype (Fin numQueries → F)).toOuterMeasure
        {rawQs | BadQueryConsistencyPred dom spec sampler sp rest stQ rawQs} ≤
      ((rawPreimageUpper (Fintype.card F) dom.evalLen
          (numSteps * sp.eT + sp.eC + (2 ^ spec.compDegLog - 1) + dom.traceLen) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞)) ^ numQueries := by
  classical
  by_cases hcond : OracleLogWellFormed rest ∧ ¬ FreshHitsKnownLog rest ∧
      ∃ msgsQ : List F, msgsQ.length = starkQueryMsgsLen dom spec ∧ AbsorbChain rest msgsQ stQ ∧
        let rev := msgsQ.reverse
        let fT := extractTable rest (rev.getD 0 0) dom.logEvalLen
        let α := rev.getD 1 0
        let fC := extractTable rest (rev.getD 2 0) dom.logEvalLen
        (∃ T : F[X], T.degree < dom.traceLen ∧ hammingDist fT (dom.evalTable T) ≤ sp.eT ∧
          α ∉ badAlphaSet spec T) ∧
        (∃ Q : F[X], Q.degree < (2 ^ spec.compDegLog : ℕ) ∧
          hammingDist fC (dom.evalTable Q) ≤ sp.eC)
  · rcases hcond with
      ⟨hwf, hcl, msgs₀, hlen₀, hch₀, ⟨T₀, hTdeg, hTdist, hα⟩, ⟨Q₀, hQdeg, hQdist⟩⟩
    let rev₀ := msgs₀.reverse
    let fT₀ := extractTable rest (rev₀.getD 0 0) dom.logEvalLen
    let α₀ := rev₀.getD 1 0
    let fC₀ := extractTable rest (rev₀.getD 2 0) dom.logEvalLen
    let S : Finset (Fin dom.evalLen) :=
      Finset.univ.filter fun q ↦
        fC₀ q = verifierAirRhs spec α₀ q (fun s ↦ fT₀ (dom.shiftedIdx q s.val))
    have hScard : S.card ≤
        numSteps * sp.eT + sp.eC + (2 ^ spec.compDegLog - 1) + dom.traceLen := by
      convert card_airPassingIndices_le spec hTdeg hα hQdeg hTdist hQdist
    have hsub : {rawQs : Fin numQueries → F |
          BadQueryConsistencyPred dom spec sampler sp rest stQ rawQs} ⊆
        {rawQs : Fin numQueries → F |
          ∀ a : Fin numQueries, sampler.projectQuery dom.evalLen_pos (rawQs a) ∈ S} := by
      intro rawQs hraw
      rcases hraw with ⟨-, -, msgsQ, -, hch, -, -, hpass⟩
      have hmeq : msgsQ = msgs₀ := absorbChain_unique hwf hcl hch hch₀
      subst hmeq
      intro a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass a⟩
    exact ((PMF.uniformOfFintype (Fin numQueries → F)).toOuterMeasure.mono hsub).trans <|
      (sampler.toOuterMeasure_batch_projectQuery_le dom.evalLen_pos S).trans <| by
        gcongr
        exact Nat.mul_le_mul_right _ hScard
  · have hempty : {rawQs : Fin numQueries → F |
        BadQueryConsistencyPred dom spec sampler sp rest stQ rawQs} = ∅ := by
      ext rawQs
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hwf, hcl, msgsQ, hlen, hch, hT, hQ, -⟩
      exact hcond ⟨hwf, hcl, msgsQ, hlen, hch, hT, hQ⟩
    rw [hempty]
    simp

end UniqueDecodingAndBadPreds

/-! ### Deterministic bad-event decomposition of accepting verifier runs -/

section DeterministicDecomposition

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

omit [Fintype F] [DecidableEq F] in
private theorem getD_append_right_of_eq {xs ys : List F} {idx : ℕ} (h : xs.length ≤ idx) :
    (xs ++ ys).getD idx 0 = ys.getD (idx - xs.length) 0 := by
  simp [List.getD, List.getElem?_append_right h]

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem take_append_of_length_eq {xs ys : List F} {n : ℕ} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  subst h
  exact List.take_left

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem friCommitMsgs_reverse_split {r : ℕ} (init : List F)
    (hdr : FRIVerifierHeader F r) (j : Fin r) :
    ∃ suf, (friCommitMsgs init hdr r le_rfl).reverse =
      (friCommitMsgs init hdr j.val j.isLt.le).reverse ++ suf := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ r), j.val ≤ m →
      ∃ suf, (friCommitMsgs init hdr m hm).reverse =
        (friCommitMsgs init hdr j.val j.isLt.le).reverse ++ suf := by
    intro m hm hjle
    induction m with
    | zero =>
        have hj0 : j.val = 0 := by omega
        refine ⟨[], ?_⟩
        cases j; dsimp only at hj0; subst hj0; simp
    | succ m' ih =>
        by_cases hjm : j.val ≤ m'
        · obtain ⟨suf', hsuf'⟩ := ih (Nat.le_of_succ_le hm) hjm
          refine ⟨suf' ++ [hdr.challenges ⟨m', hm⟩, hdr.roots ⟨m' + 1, Nat.succ_lt_succ hm⟩], ?_⟩
          simp [friCommitMsgs_succ, hsuf', List.append_assoc]
        · have hjeq : j.val = m' + 1 := by omega
          refine ⟨[], ?_⟩
          cases j; dsimp only at hjeq; subst hjeq; simp
  exact hgen r le_rfl j.isLt.le

/-- **Deterministic Bad-Event Decomposition** (`Soundness/Soundness_Execution_Extraction.thy`,
Section 7.1): every accepting run of `verifyMonad` from a clean reset state (`fsState = 0`,
`challengeCounter = 0`) triggers at least one of the 7 prefix-local bad events. -/
theorem verifyMonad_accept_implies_bad_event (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F)
    (sp : SoundnessParams F dom spec) {s0 sFinal : ChannelState F numQueries}
    (hwf0 : OracleLogWellFormed s0.oracleLog)
    (hfs0 : s0.fsState = 0) (hcc0 : s0.challengeCounter = 0)
    (hacc : some ((), sFinal) ∈ (verifyMonad dom spec sampler numQueries s0).support) :
    FreshHitsKnownLog sFinal.oracleLog ∨
      PrefixTargetHitField (BadCompositionAlphaPred dom spec sp) sFinal.oracleLog ∨
      (∃ j : Fin dom.logTraceLen,
        PrefixTargetHitField
          (BadFRICommitRoundPred (traceFRIParams dom numQueries) sp.eT 0 3 1 j)
          sFinal.oracleLog) ∨
      PrefixTargetHitQuery
        (BadFRIQueryPred (traceFRIParams dom numQueries) sampler sp.eT 0 3
          (starkQueryMsgsLen dom spec))
        sFinal.oracleLog ∨
      (∃ j : Fin spec.compDegLog,
        PrefixTargetHitField
          (BadFRICommitRoundPred (compFRIParams spec numQueries) sp.eC 2
            (4 + 2 * dom.logTraceLen) (1 + dom.logTraceLen) j)
          sFinal.oracleLog) ∨
      PrefixTargetHitQuery
        (BadFRIQueryPred (compFRIParams spec numQueries) sampler sp.eC 2
          (4 + 2 * dom.logTraceLen) (starkQueryMsgsLen dom spec))
        sFinal.oracleLog ∨
      PrefixTargetHitQuery (BadQueryConsistencyPred dom spec sampler sp) sFinal.oracleLog := by
  by_cases hfresh : FreshHitsKnownLog sFinal.oracleLog
  · exact Or.inl hfresh
  · right
    rw [verifyMonad_eq, ProbStateM.mem_support_bind_some_iff] at hacc
    rcases hacc with ⟨traceRoot, s₁, hr1, hacc⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hacc
    rcases hacc with ⟨_, s₂, habT, hacc⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hacc
    rcases hacc with ⟨α, s₃, hchα, hacc⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hacc
    rcases hacc with ⟨_, s₄, habα, hacc⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hacc
    rcases hacc with ⟨compRoot, s₅, hr2, hacc⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hacc
    rcases hacc with ⟨_, s₆, habC, hacc⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hacc
    rcases hacc with ⟨⟨tHdr, tFinal⟩, s₇, hfriTC, hacc⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hacc
    rcases hacc with ⟨⟨cHdr, cFinal⟩, s₈, hfriCC, hacc⟩
    rw [ProbStateM.mem_support_bind_some_iff] at hacc
    rcases hacc with ⟨rawQs, s₉, hqb, hqloop⟩
    have hs1 := read_support hr1
    have hwf₁ : OracleLogWellFormed s₁.oracleLog := hs1.2.2.2 ▸ hwf0
    obtain ⟨hwf₂, hext₂, hlu_abT, -, -, hcc₂, -⟩ := absorb_support_extract traceRoot hwf₁ habT
    obtain ⟨hwf₃, hext₃, hlu_α, -, -, hfs₃, hcc₃, -⟩ := challenge_support_extract hwf₂ hchα
    obtain ⟨hwf₄, hext₄, hlu_abα, -, -, hcc₄, -⟩ := absorb_support_extract α hwf₃ habα
    have hs5 := read_support hr2
    have hwf₅ : OracleLogWellFormed s₅.oracleLog := hs5.2.2.2 ▸ hwf₄
    obtain ⟨hwf₆, hext₆, hlu_abC, -, -, hcc₆, -⟩ := absorb_support_extract compRoot hwf₅ habC
    obtain ⟨hwf₇, hext₇, htRoot0, hcc₇, -, htChains⟩ :=
      friCommitVerifier_support traceRoot dom.logTraceLen s₆ s₇ tHdr tFinal hwf₆ hfriTC
    obtain ⟨hwf₈, hext₈, hcRoot0, -, -, hcChains⟩ :=
      friCommitVerifier_support compRoot spec.compDegLog s₇ s₈ cHdr cFinal hwf₇ hfriCC
    obtain ⟨hwf₉, hext₉, hlu_qb, -, -, -⟩ := getQueryBatch_support_extract hwf₈ hqb
    obtain ⟨hwfF, hextF, -, hqEv⟩ := verifierQueryLoop_support dom spec sampler traceRoot compRoot α
      tHdr tFinal cHdr cFinal rawQs numQueries le_rfl s₉ sFinal hwf₉ hqloop
    have hext₈F : OracleLogExtends s₈.oracleLog sFinal.oracleLog :=
      oracleLogExtends_trans hext₉ hextF
    have hext₇F : OracleLogExtends s₇.oracleLog sFinal.oracleLog :=
      oracleLogExtends_trans hext₈ hext₈F
    have hext₆F : OracleLogExtends s₆.oracleLog sFinal.oracleLog :=
      oracleLogExtends_trans hext₇ hext₇F
    have hext₄F : OracleLogExtends s₄.oracleLog sFinal.oracleLog :=
      oracleLogExtends_trans (hs5.2.2.2 ▸ hext₆) hext₆F
    have hext₃F : OracleLogExtends s₃.oracleLog sFinal.oracleLog :=
      oracleLogExtends_trans hext₄ hext₄F
    have hext₂F : OracleLogExtends s₂.oracleLog sFinal.oracleLog :=
      oracleLogExtends_trans hext₃ hext₃F
    have hch₂ : AbsorbChain s₂.oracleLog [traceRoot] s₂.fsState := by
      have h0 : s₁.fsState = 0 := hs1.2.1.trans hfs0
      exact .cons .nil (h0 ▸ hlu_abT)
    have hch₄ : AbsorbChain s₄.oracleLog [α, traceRoot] s₄.fsState :=
      .cons (absorbChain_mono hwf₄ (oracleLogExtends_trans hext₃ hext₄) hch₂) (hfs₃ ▸ hlu_abα)
    have hch₆ : AbsorbChain s₆.oracleLog [compRoot, α, traceRoot] s₆.fsState :=
      .cons (absorbChain_mono hwf₆ (hs5.2.2.2 ▸ hext₆) hch₄) (hs5.2.1 ▸ hlu_abC)
    have hcc₆_eq : s₆.challengeCounter = 1 := by
      rw [hcc₆, hs5.2.2.1, hcc₄, hcc₃, hcc₂, hs1.2.2.1, hcc0]
    have hcc₇_eq : s₇.challengeCounter = 1 + dom.logTraceLen := by
      rw [hcc₇, hcc₆_eq]
    obtain ⟨hch₇, htRoundCh⟩ := htChains [compRoot, α, traceRoot] hch₆
    let msgsT : List F :=
      tFinal :: friCommitMsgs [compRoot, α, traceRoot] tHdr dom.logTraceLen le_rfl
    obtain ⟨hch₈, hcRoundCh⟩ := hcChains msgsT hch₇
    let msgsQ : List F := cFinal :: friCommitMsgs msgsT cHdr spec.compDegLog le_rfl
    have hlenT : msgsT.length = 4 + 2 * dom.logTraceLen := by
      simp [msgsT, length_friCommitMsgs]; omega
    have hlenQ : msgsQ.length = starkQueryMsgsLen dom spec := by
      simp [msgsQ, length_friCommitMsgs, hlenT, starkQueryMsgsLen]; omega
    have hchQ_F : AbsorbChain sFinal.oracleLog msgsQ s₈.fsState :=
      absorbChain_mono hwfF hext₈F hch₈
    have hluQ_F : queryLookup sFinal.oracleLog s₈.fsState = some rawQs :=
      queryLookup_mono hwfF hextF hlu_qb
    obtain ⟨tailT, hrevT_eq, hrevT_idx⟩ :=
      reverse_friCommitMsgs_prefix [compRoot, α, traceRoot] tHdr dom.logTraceLen le_rfl
    obtain ⟨tailC, hrevC_eq, hrevC_idx⟩ :=
      reverse_friCommitMsgs_prefix msgsT cHdr spec.compDegLog le_rfl
    have hrevMsgsT : msgsT.reverse =
        (friCommitMsgs [compRoot, α, traceRoot] tHdr dom.logTraceLen le_rfl).reverse ++
          [tFinal] := by
      simp [msgsT]
    have hrevMsgsQ : msgsQ.reverse =
        (friCommitMsgs msgsT cHdr spec.compDegLog le_rfl).reverse ++ [cFinal] := by
      simp [msgsQ]
    have hrevQ_from_T : msgsQ.reverse =
        (friCommitMsgs [compRoot, α, traceRoot] tHdr dom.logTraceLen le_rfl).reverse ++
          ([tFinal] ++ tailC ++ [cFinal]) := by
      rw [hrevMsgsQ, hrevC_eq, hrevMsgsT]
      simp [List.append_assoc]
    have hrevQ_from_init : msgsQ.reverse =
        [traceRoot, α, compRoot] ++ (tailT ++ [tFinal] ++ tailC ++ [cFinal]) := by
      rw [hrevQ_from_T, hrevT_eq]
      simp [List.append_assoc]
    have hrevQ_0 : msgsQ.reverse.getD 0 0 = traceRoot := by rw [hrevQ_from_init]; rfl
    have hrevQ_1 : msgsQ.reverse.getD 1 0 = α := by rw [hrevQ_from_init]; rfl
    have hrevQ_2 : msgsQ.reverse.getD 2 0 = compRoot := by rw [hrevQ_from_init]; rfl
    have htraceFRI := fri_extracted_close_or_bad_event (traceFRIParams dom numQueries) sampler
      sp.eT 0 3 1 (starkQueryMsgsLen dom spec) (by omega)
      (by rw [traceFRIParams_m]; simp [starkQueryMsgsLen]; omega)
      hwfF hfresh tHdr tFinal msgsQ s₈.fsState rawQs hlenQ hchQ_F hluQ_F
      (hrevQ_0.trans htRoot0.symm)
      (by
        rw [traceFRIParams_m, hrevQ_from_T]
        have hlenL :
            (friCommitMsgs [compRoot, α, traceRoot] tHdr dom.logTraceLen le_rfl).reverse.length =
              3 + 2 * dom.logTraceLen := by
          rw [List.length_reverse, length_friCommitMsgs]; rfl
        rw [getD_append_right_of_eq (by omega), hlenL]
        simp)
      (fun (j : Fin dom.logTraceLen) ↦ by
        have hlenL :
            (friCommitMsgs [compRoot, α, traceRoot] tHdr dom.logTraceLen le_rfl).reverse.length =
              3 + 2 * dom.logTraceLen := by
          rw [List.length_reverse, length_friCommitMsgs]; rfl
        have h1 : 3 + 2 * j.val <
            (friCommitMsgs [compRoot, α, traceRoot] tHdr dom.logTraceLen le_rfl).reverse.length :=
          by omega
        have h2 : 3 + 2 * j.val + 1 <
            (friCommitMsgs [compRoot, α, traceRoot] tHdr dom.logTraceLen le_rfl).reverse.length :=
          by omega
        rw [hrevQ_from_T]
        simp only [List.getD, List.getElem?_append_left h1, List.getElem?_append_left h2]
        exact hrevT_idx j.val j.isLt)
      (fun (j : Fin dom.logTraceLen) ↦ by
        obtain ⟨stPre, hstPre, hluPre⟩ := htRoundCh j
        refine ⟨friCommitMsgs [compRoot, α, traceRoot] tHdr j.val j.isLt.le, stPre,
          by rw [length_friCommitMsgs]; rfl, ?_, absorbChain_mono hwfF hext₇F hstPre,
          by simpa only [hcc₆_eq] using fieldLookup_mono hwfF hext₇F hluPre⟩
        obtain ⟨suf, hsuf⟩ := friCommitMsgs_reverse_split [compRoot, α, traceRoot] tHdr j
        rw [hrevQ_from_T, hsuf, List.append_assoc,
          take_append_of_length_eq (by rw [List.length_reverse, length_friCommitMsgs]; rfl)])
      (fun a ↦ (hqEv a a.isLt).2.1)
    rcases htraceFRI with hT_close | hT_commit | hT_query
    · have hcompFRI := fri_extracted_close_or_bad_event (compFRIParams spec numQueries) sampler
        sp.eC 2 (4 + 2 * dom.logTraceLen) (1 + dom.logTraceLen) (starkQueryMsgsLen dom spec)
        (by omega) (by rw [compFRIParams_m]; simp [starkQueryMsgsLen])
        hwfF hfresh cHdr cFinal msgsQ s₈.fsState rawQs hlenQ hchQ_F hluQ_F
        (hrevQ_2.trans hcRoot0.symm)
        (by
          rw [compFRIParams_m, hrevMsgsQ]
          have hlenL : (friCommitMsgs msgsT cHdr spec.compDegLog le_rfl).reverse.length =
              4 + 2 * dom.logTraceLen + 2 * spec.compDegLog := by
            rw [List.length_reverse, length_friCommitMsgs, hlenT]
          rw [getD_append_right_of_eq (by omega), hlenL]
          simp)
        (fun (j : Fin spec.compDegLog) ↦ by
          have hlenL : (friCommitMsgs msgsT cHdr spec.compDegLog le_rfl).reverse.length =
              4 + 2 * dom.logTraceLen + 2 * spec.compDegLog := by
            rw [List.length_reverse, length_friCommitMsgs, hlenT]
          have h1 : 4 + 2 * dom.logTraceLen + 2 * j.val <
              (friCommitMsgs msgsT cHdr spec.compDegLog le_rfl).reverse.length := by omega
          have h2 : 4 + 2 * dom.logTraceLen + 2 * j.val + 1 <
              (friCommitMsgs msgsT cHdr spec.compDegLog le_rfl).reverse.length := by omega
          rw [hrevMsgsQ]
          simp only [List.getD, List.getElem?_append_left h1, List.getElem?_append_left h2]
          rcases hrevC_idx j.val j.isLt with ⟨hA, hB⟩
          refine ⟨?_, ?_⟩
          · simpa only [hlenT, List.getD, Fin.eta] using hA
          · rw [hlenT, List.getD] at hB
            exact hB.trans (congrArg cHdr.roots (Fin.ext rfl)))
        (fun (j : Fin spec.compDegLog) ↦ by
          obtain ⟨stPre, hstPre, hluPre⟩ := hcRoundCh j
          refine ⟨friCommitMsgs msgsT cHdr j.val j.isLt.le, stPre,
            by rw [length_friCommitMsgs, hlenT], ?_, absorbChain_mono hwfF hext₈F hstPre,
            by simpa only [hcc₇_eq] using fieldLookup_mono hwfF hext₈F hluPre⟩
          obtain ⟨suf, hsuf⟩ := friCommitMsgs_reverse_split msgsT cHdr j
          rw [hrevMsgsQ, hsuf, List.append_assoc,
            take_append_of_length_eq (by rw [List.length_reverse, length_friCommitMsgs, hlenT])])
        (fun a ↦ (hqEv a a.isLt).2.2)
      rcases hcompFRI with hC_close | hC_commit | hC_query
      · have hT_close' :
            ∃ w ∈ reedSolomon ((traceFRIParams dom numQueries).eval 0) dom.traceLen,
              hammingDist (extractTable sFinal.oracleLog traceRoot dom.logEvalLen) w ≤ sp.eT := by
          rcases hT_close with ⟨w, hw, hd⟩
          refine ⟨w, ?_, ?_⟩
          · change w ∈ reedSolomon ((traceFRIParams dom numQueries).eval 0)
              ((traceFRIParams dom numQueries).dim 0) at hw
            rwa [traceFRIParams_friDim_zero] at hw
          · exact htRoot0 ▸ hd
        have hC_close' :
            ∃ w ∈ reedSolomon ((compFRIParams spec numQueries).eval 0) (2 ^ spec.compDegLog),
              hammingDist (extractTable sFinal.oracleLog compRoot dom.logEvalLen) w ≤ sp.eC := by
          rcases hC_close with ⟨w, hw, hd⟩
          refine ⟨w, ?_, ?_⟩
          · change w ∈ reedSolomon ((compFRIParams spec numQueries).eval 0)
              ((compFRIParams spec numQueries).dim 0) at hw
            rwa [compFRIParams_friDim_zero] at hw
          · exact hcRoot0 ▸ hd
        rcases hT_close' with ⟨wT, hwT_rs, hT_dist⟩
        rcases mem_reedSolomon.mp hwT_rs with ⟨T, hTdeg', rfl⟩
        have hT_dist' : hammingDist (extractTable sFinal.oracleLog traceRoot dom.logEvalLen)
            (dom.evalTable T) ≤ sp.eT := by
          have hwEq : (fun i : Fin (2 ^ dom.logEvalLen) ↦
              T.eval ((traceFRIParams dom numQueries).eval 0 i)) = dom.evalTable T :=
            funext fun i ↦ congrArg T.eval (traceFRIParams_eval_zero dom numQueries i)
          exact (congrArg (hammingDist _) hwEq) ▸ hT_dist
        rcases hC_close' with ⟨wC, hwC_rs, hC_dist⟩
        rcases mem_reedSolomon.mp hwC_rs with ⟨Q, hQdeg', rfl⟩
        have hC_dist' : hammingDist (extractTable sFinal.oracleLog compRoot dom.logEvalLen)
            (dom.evalTable Q) ≤ sp.eC := by
          have hwEq : (fun i : Fin (2 ^ dom.logEvalLen) ↦
              Q.eval ((compFRIParams spec numQueries).eval 0 i)) = dom.evalTable Q :=
            funext fun i ↦ congrArg Q.eval (compFRIParams_eval_zero spec numQueries i)
          exact (congrArg (hammingDist _) hwEq) ▸ hC_dist
        by_cases hαBad : α ∈ badAlphaSet spec T
        · left
          have hlu_αF : fieldLookup sFinal.oracleLog (.challenge 0 s₂.fsState) = some α := by
            have h0 : s₂.challengeCounter = 0 := hcc₂.trans (hs1.2.2.1.trans hcc0)
            exact h0 ▸ fieldLookup_mono hwfF hext₃F hlu_α
          obtain ⟨newer, rest, hsplit⟩ := List.append_of_mem (mem_of_fieldLookup_eq_some hlu_αF)
          refine ⟨newer, .challenge 0 s₂.fsState, α, rest, hsplit, ?_⟩
          have hwf_split := hsplit ▸ hwfF
          have hclean_split := hsplit ▸ hfresh
          have hwf_rest : OracleLogWellFormed rest :=
            oracleLogWellFormed_of_append
              (newer := newer ++ [OracleEvent.field (.challenge 0 s₂.fsState) α])
              (by simpa [List.append_assoc] using hwf_split)
          have hclean_rest : ¬ FreshHitsKnownLog rest :=
            not_freshHitsKnownLog_of_extends
              ⟨newer ++ [OracleEvent.field (.challenge 0 s₂.fsState) α],
                by simp [List.append_assoc]⟩ hclean_split
          have hch₂_F : AbsorbChain sFinal.oracleLog [traceRoot] s₂.fsState :=
            absorbChain_mono hwfF hext₂F hch₂
          obtain ⟨hch₂_rest, hknown₂⟩ := absorbChain_of_prefix hwf_split hclean_split
            (hsplit ▸ hch₂_F) (Or.inl (Finset.mem_singleton_self s₂.fsState))
          have htbl_rest : extractTable rest traceRoot dom.logEvalLen =
              extractTable sFinal.oracleLog traceRoot dom.logEvalLen := by
            rw [hsplit]
            exact (extractTable_eq_of_prefix hwf_split hclean_split
              (Or.inr (hknown₂ traceRoot List.mem_cons_self)) dom.logEvalLen).symm
          exact ⟨hwf_rest, hclean_rest, rfl, traceRoot, hch₂_rest, T, hTdeg',
            htbl_rest ▸ hT_dist', hαBad⟩
        · right; right; right; right; right
          obtain ⟨newer, rest, hsplit⟩ := List.append_of_mem (mem_of_queryLookup_eq_some hluQ_F)
          refine ⟨newer, s₈.fsState, rawQs, rest, hsplit, ?_⟩
          have hwf_split := hsplit ▸ hwfF
          have hclean_split := hsplit ▸ hfresh
          have hwf_rest : OracleLogWellFormed rest :=
            oracleLogWellFormed_of_append
              (newer := newer ++ [OracleEvent.queryBatch s₈.fsState rawQs])
              (by simpa [List.append_assoc] using hwf_split)
          have hclean_rest : ¬ FreshHitsKnownLog rest :=
            not_freshHitsKnownLog_of_extends
              ⟨newer ++ [OracleEvent.queryBatch s₈.fsState rawQs],
                by simp [List.append_assoc]⟩ hclean_split
          obtain ⟨hchQ_rest, hknownQ⟩ := absorbChain_of_prefix hwf_split hclean_split
            (hsplit ▸ hchQ_F) (Or.inl (Finset.mem_singleton_self s₈.fsState))
          have htrMem : traceRoot ∈ msgsQ := by
            rw [← List.mem_reverse, hrevQ_from_init]; simp
          have hcpMem : compRoot ∈ msgsQ := by
            rw [← List.mem_reverse, hrevQ_from_init]; simp
          have hfT_eq : extractTable rest (msgsQ.reverse.getD 0 0) dom.logEvalLen =
              extractTable sFinal.oracleLog traceRoot dom.logEvalLen := by
            rw [hrevQ_0, hsplit]
            exact (extractTable_eq_of_prefix hwf_split hclean_split
              (Or.inr (hknownQ traceRoot htrMem)) dom.logEvalLen).symm
          have hfC_eq : extractTable rest (msgsQ.reverse.getD 2 0) dom.logEvalLen =
              extractTable sFinal.oracleLog compRoot dom.logEvalLen := by
            rw [hrevQ_2, hsplit]
            exact (extractTable_eq_of_prefix hwf_split hclean_split
              (Or.inr (hknownQ compRoot hcpMem)) dom.logEvalLen).symm
          refine ⟨hwf_rest, hclean_rest, msgsQ, hlenQ, hchQ_rest,
            ⟨T, hTdeg', hfT_eq ▸ hT_dist', hrevQ_1.symm ▸ hαBad⟩,
            ⟨Q, hQdeg', hfC_eq ▸ hC_dist'⟩, fun a ↦ ?_⟩
          dsimp only
          rw [hfT_eq, hfC_eq, hrevQ_1]
          rcases (hqEv a a.isLt).1 with ⟨tVals, cVal, htOpen, ⟨pC, hcOpen⟩, hair⟩
          have hcEq : extractTable sFinal.oracleLog compRoot dom.logEvalLen
              (sampler.projectQuery dom.evalLen_pos (rawQs a)) = cVal :=
            extractTable_eq_of_authenticatedOpening hwfF hfresh hcOpen
          have htEq : (fun s : Fin numSteps ↦
              extractTable sFinal.oracleLog traceRoot dom.logEvalLen
                (dom.shiftedIdx (sampler.projectQuery dom.evalLen_pos (rawQs a)) s.val)) =
              tVals := by
            funext s
            obtain ⟨pT, hpT⟩ := htOpen s
            exact extractTable_eq_of_authenticatedOpening hwfF hfresh hpT
          exact hcEq.trans (hair.trans (congrArg _ htEq.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hC_commit)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC_query))))
    · exact Or.inr (Or.inl hT_commit)
    · exact Or.inr (Or.inr (Or.inl hT_query))

end DeterministicDecomposition

/-! ### Staged adversary budgets, concrete soundness bound, and headline `stark_soundness` -/

section StagedSoundness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

/-- Semantic random-oracle budget record for a staged adversary
(`Soundness/Staged_Security_Experiment_Core.thy`, Section 6 and Appendix C.1). -/
structure StagedBudgets where
  /-- Upper bound on the total number of oracle-log entries produced by the adversary. -/
  advLogLen : ℕ
  /-- Upper bound on field-oracle calls made by the adversary. -/
  advFieldQueries : ℕ
  /-- Upper bound on query-batch oracle calls made by the adversary. -/
  advBatchQueries : ℕ
  /-- Upper bound on the probability that the adversary triggers `FreshHitsKnownLog`. -/
  advFreshBudget : ℝ≥0∞

/-- Well-formedness predicate for a staged budget record (`staged_budget_wellformed`, Section 6):
the declared log-length cap does not exceed the sum of field and batch oracle queries. -/
@[expose] def stagedBudgetWellformed (b : StagedBudgets) : Prop :=
  b.advLogLen ≤ b.advFieldQueries + b.advBatchQueries

/-- Semantic random-oracle control predicate for a staged adversary `A`
(`Soundness/Staged_Security_Experiment_Core.thy: staged_adversary_controlled`, Section 6.1).
Mentions only generic lazy random-oracle well-formedness, freshness, and prefix-target bounds —
never STARK algebra, FRI, or the soundness bound. -/
@[expose] def stagedAdversaryControlled (b : StagedBudgets)
    (A : ProbStateM (ChannelState F numQueries) Unit) : Prop :=
  (∀ s', some ((), s') ∈ (A initChannelState).support →
    OracleLogWellFormed s'.oracleLog ∧ s'.oracleLog.length ≤ b.advLogLen) ∧
  wpSuccess A (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) initChannelState ≤ b.advFreshBudget ∧
  (∀ (Pred : OracleLog F numQueries → HashKey F → F → Prop) [∀ l k, DecidablePred (Pred l k)]
    (B : ℕ), (∀ l k, (Finset.univ.filter (Pred l k)).card ≤ B) →
    wpSuccess A (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) initChannelState ≤
      (b.advFieldQueries : ℝ≥0∞) * ((B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))) ∧
  (∀ (QPred : OracleLog F numQueries → F → (Fin numQueries → F) → Prop) (ε : ℝ≥0∞),
    (∀ l st, (PMF.uniformOfFintype (Fin numQueries → F)).toOuterMeasure
      {vs | QPred l st vs} ≤ ε) →
    wpSuccess A (fun _ s' ↦ PrefixTargetHitQuery QPred s'.oracleLog) initChannelState ≤
      (b.advBatchQueries : ℝ≥0∞) * ε)

/-- Explicit concrete staged STARK soundness bound
(`Soundness/Soundness_FRI_Trace_Restricted_Query_Endpoint.thy:
concrete_restricted_trace_stark_soundness_bound_for`, Section 6.3 and Appendix C). -/
@[expose] noncomputable def concreteRestrictedTraceStarkSoundnessBoundFor
    (dom : StarkDomain F) {numSteps : ℕ} (spec : StarkSpec F dom numSteps)
    (numQueries : ℕ) (sp : SoundnessParams F dom spec) (b : StagedBudgets) : ℝ≥0∞ :=
  let vQ := verifierFieldQueryBudget dom spec numQueries
  let cardF : ℝ≥0∞ := (Fintype.card F : ℝ≥0∞)
  (b.advFreshBudget +
    (vQ : ℝ≥0∞) *
      (((3 * (b.advFieldQueries + b.advBatchQueries + vQ + 1) + 3 : ℕ) : ℝ≥0∞) / cardF)) +
  ((b.advFieldQueries + 1 : ℕ) : ℝ≥0∞) *
    (((spec.constraints.length - 1 : ℕ) : ℝ≥0∞) / cardF) +
  (∑ j : Fin dom.logTraceLen,
    ((b.advFieldQueries + 1 : ℕ) : ℝ≥0∞) *
      (((2 ^ (dom.logEvalLen - (j.val + 1)) : ℕ) : ℝ≥0∞) / cardF)) +
  ((b.advBatchQueries + 1 : ℕ) : ℝ≥0∞) *
    (((rawPreimageUpper (Fintype.card F) dom.evalLen (dom.evalLen - sp.eT - 1) : ℕ) : ℝ≥0∞) /
      cardF) ^ numQueries +
  (∑ j : Fin spec.compDegLog,
    ((b.advFieldQueries + 1 : ℕ) : ℝ≥0∞) *
      (((2 ^ (dom.logEvalLen - (j.val + 1)) : ℕ) : ℝ≥0∞) / cardF)) +
  ((b.advBatchQueries + 1 : ℕ) : ℝ≥0∞) *
    (((rawPreimageUpper (Fintype.card F) dom.evalLen (dom.evalLen - sp.eC - 1) : ℕ) : ℝ≥0∞) /
      cardF) ^ numQueries +
  ((b.advBatchQueries + 1 : ℕ) : ℝ≥0∞) *
    (((rawPreimageUpper (Fintype.card F) dom.evalLen
        (numSteps * sp.eT + sp.eC + (2 ^ spec.compDegLog - 1) + dom.traceLen) : ℕ) : ℝ≥0∞) /
      cardF) ^ numQueries

private theorem wpSuccess_staged_event_le (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F)
    {b : StagedBudgets} {A : ProbStateM (ChannelState F numQueries) Unit}
    (hWf : ∀ s', some ((), s') ∈ (A initChannelState).support →
      OracleLogWellFormed s'.oracleLog ∧ s'.oracleLog.length ≤ b.advLogLen)
    {Bad : OracleLog F numQueries → Prop} {εA εV : ℝ≥0∞}
    (hA : wpSuccess A (fun _ s' ↦ Bad s'.oracleLog) initChannelState ≤ εA)
    (hV : ∀ s₁, OracleLogWellFormed s₁.oracleLog → s₁.oracleLog.length ≤ b.advLogLen →
      ¬ Bad s₁.oracleLog →
      wpSuccess (verifyMonad dom spec sampler numQueries) (fun _ s' ↦ Bad s'.oracleLog)
        (resetVerifierState s₁) ≤ εV) :
    wpSuccess (checkedStagedSecurityExperiment dom spec sampler numQueries A)
      (fun _ s' ↦ Bad s'.oracleLog) (adversaryInitialState numQueries) ≤ εA + εV := by
  rw [checkedStagedSecurityExperiment_eq, adversaryInitialState_eq]
  refine wpSuccess_bind_bad_le A _ initChannelState hA fun _ s₁ hs₁ hcl₁ ↦ ?_
  obtain ⟨hwf₁, hlen₁⟩ := hWf s₁ hs₁
  refine wpSuccess_bind_zero_left (ProbStateM.modify resetVerifierState) _ s₁
    (wpSuccess_of_oracleLog_eq (fun _ _ ho ↦ by
      simp only [ProbStateM.mem_support_modify_iff, Option.some.injEq, Prod.mk.injEq] at ho
      rw [ho.2]; rfl) hcl₁)
    fun _ s₂ hmod _ ↦ ?_
  simp only [ProbStateM.mem_support_modify_iff, Option.some.injEq, Prod.mk.injEq] at hmod
  rcases hmod with ⟨-, rfl⟩
  exact hV s₁ hwf₁ hlen₁ hcl₁

/-- **Headline Public STARK Soundness Theorem**
(`Soundness/Soundness_FRI_Trace_Restricted_Query_Endpoint.thy: stark_soundness`, Section 6 and
Appendix B): whenever no valid trace exists for `spec`, every staged adversary `A` controlled by a
well-formed random-oracle budget record `budgets` is accepted by `verifyMonad` with probability at
most `concreteRestrictedTraceStarkSoundnessBoundFor dom spec numQueries sp budgets`. -/
theorem stark_soundness (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F)
    (numQueries : ℕ) (sp : SoundnessParams F dom spec)
    (budgets : StagedBudgets) (A : ProbStateM (ChannelState F numQueries) Unit)
    (hfalse : ¬ existsValidTrace spec)
    (hwfB : stagedBudgetWellformed budgets)
    (hctrl : stagedAdversaryControlled budgets A) :
    checkedStagedAdversaryAcceptanceProbability dom spec sampler numQueries A ≤
      concreteRestrictedTraceStarkSoundnessBoundFor dom spec numQueries sp budgets := by
  classical
  rcases hctrl with ⟨hWfA, hFreshA, hFieldA, hQueryA⟩
  let exp := checkedStagedSecurityExperiment dom spec sampler numQueries A
  let sInit : ChannelState F numQueries := adversaryInitialState numQueries
  let E_fresh : OracleLog F numQueries → Prop := FreshHitsKnownLog
  let E_alpha : OracleLog F numQueries → Prop :=
    PrefixTargetHitField (BadCompositionAlphaPred dom spec sp)
  let E_tCommit : Fin dom.logTraceLen → OracleLog F numQueries → Prop := fun j ↦
    PrefixTargetHitField (BadFRICommitRoundPred (traceFRIParams dom numQueries) sp.eT 0 3 1 j)
  let E_tQuery : OracleLog F numQueries → Prop :=
    PrefixTargetHitQuery
      (BadFRIQueryPred (traceFRIParams dom numQueries) sampler sp.eT 0 3
        (starkQueryMsgsLen dom spec))
  let E_cCommit : Fin spec.compDegLog → OracleLog F numQueries → Prop := fun j ↦
    PrefixTargetHitField
      (BadFRICommitRoundPred (compFRIParams spec numQueries) sp.eC 2
        (4 + 2 * dom.logTraceLen) (1 + dom.logTraceLen) j)
  let E_cQuery : OracleLog F numQueries → Prop :=
    PrefixTargetHitQuery
      (BadFRIQueryPred (compFRIParams spec numQueries) sampler sp.eC 2
        (4 + 2 * dom.logTraceLen) (starkQueryMsgsLen dom spec))
  let E_air : OracleLog F numQueries → Prop :=
    PrefixTargetHitQuery (BadQueryConsistencyPred dom spec sampler sp)
  have hcover : wpSuccess exp (fun _ _ ↦ True) sInit ≤
      wpSuccess exp (fun _ s' ↦
        E_fresh s'.oracleLog ∨ E_alpha s'.oracleLog ∨
          (∃ j, E_tCommit j s'.oracleLog) ∨ E_tQuery s'.oracleLog ∨
          (∃ j, E_cCommit j s'.oracleLog) ∨ E_cQuery s'.oracleLog ∨ E_air s'.oracleLog) sInit := by
    refine wpEvent_mono fun o ho htrue ↦ ?_
    cases o with
    | none => exact htrue
    | some p =>
        rcases p with ⟨⟨⟩, sFinal⟩
        dsimp only [exp] at ho
        rw [checkedStagedSecurityExperiment_eq, ProbStateM.mem_support_bind_some_iff] at ho
        rcases ho with ⟨_, s₁, hs₁, ho⟩
        rw [ProbStateM.mem_support_bind_some_iff] at ho
        rcases ho with ⟨_, s₂, hmod, hacc⟩
        simp only [ProbStateM.mem_support_modify_iff, Option.some.injEq, Prod.mk.injEq] at hmod
        rcases hmod with ⟨-, rfl⟩
        exact verifyMonad_accept_implies_bad_event dom spec sampler sp
          (s0 := resetVerifierState s₁) (hWfA s₁ hs₁).1 rfl rfl hacc
  have hunion :
      wpSuccess exp (fun _ s' ↦
        E_fresh s'.oracleLog ∨ E_alpha s'.oracleLog ∨
          (∃ j, E_tCommit j s'.oracleLog) ∨ E_tQuery s'.oracleLog ∨
          (∃ j, E_cCommit j s'.oracleLog) ∨ E_cQuery s'.oracleLog ∨ E_air s'.oracleLog) sInit ≤
      wpSuccess exp (fun _ s' ↦ E_fresh s'.oracleLog) sInit +
      wpSuccess exp (fun _ s' ↦ E_alpha s'.oracleLog) sInit +
      (∑ j : Fin dom.logTraceLen, wpSuccess exp (fun _ s' ↦ E_tCommit j s'.oracleLog) sInit) +
      wpSuccess exp (fun _ s' ↦ E_tQuery s'.oracleLog) sInit +
      (∑ j : Fin spec.compDegLog, wpSuccess exp (fun _ s' ↦ E_cCommit j s'.oracleLog) sInit) +
      wpSuccess exp (fun _ s' ↦ E_cQuery s'.oracleLog) sInit +
      wpSuccess exp (fun _ s' ↦ E_air s'.oracleLog) sInit := by
    have hsplit : ∀ (P Q : Unit → ChannelState F numQueries → Prop),
        wpSuccess exp (fun a s ↦ P a s ∨ Q a s) sInit ≤
          wpSuccess exp P sInit + wpSuccess exp Q sInit := fun P Q ↦ by
      refine (wpEvent_mono fun o _ h ↦ ?_).trans (wpEvent_union_le exp _ _ sInit)
      cases o with
      | none => exact h.elim
      | some p => exact h
    have hfin : ∀ {ι : Type} [Fintype ι] (P : ι → Unit → ChannelState F numQueries → Prop),
        wpSuccess exp (fun a s ↦ ∃ i : ι, P i a s) sInit ≤
          ∑ i : ι, wpSuccess exp (P i) sInit := fun P ↦ by
      refine (wpEvent_mono fun o _ h ↦ ?_).trans (wpEvent_finset_biUnion_le exp Finset.univ _ sInit)
      cases o with
      | none => exact h.elim
      | some p =>
          rcases h with ⟨i, hi⟩
          exact ⟨i, Finset.mem_univ i, hi⟩
    calc _ ≤ wpSuccess exp (fun _ s' ↦ E_fresh s'.oracleLog) sInit +
              wpSuccess exp (fun _ s' ↦ E_alpha s'.oracleLog ∨
                (∃ j, E_tCommit j s'.oracleLog) ∨ E_tQuery s'.oracleLog ∨
                (∃ j, E_cCommit j s'.oracleLog) ∨ E_cQuery s'.oracleLog ∨
                E_air s'.oracleLog) sInit := hsplit _ _
      _ ≤ wpSuccess exp (fun _ s' ↦ E_fresh s'.oracleLog) sInit +
          (wpSuccess exp (fun _ s' ↦ E_alpha s'.oracleLog) sInit +
            wpSuccess exp (fun _ s' ↦ (∃ j, E_tCommit j s'.oracleLog) ∨ E_tQuery s'.oracleLog ∨
              (∃ j, E_cCommit j s'.oracleLog) ∨ E_cQuery s'.oracleLog ∨
              E_air s'.oracleLog) sInit) := add_le_add le_rfl (hsplit _ _)
      _ ≤ wpSuccess exp (fun _ s' ↦ E_fresh s'.oracleLog) sInit +
          (wpSuccess exp (fun _ s' ↦ E_alpha s'.oracleLog) sInit +
            ((∑ j, wpSuccess exp (fun _ s' ↦ E_tCommit j s'.oracleLog) sInit) +
              wpSuccess exp (fun _ s' ↦ E_tQuery s'.oracleLog ∨
                (∃ j, E_cCommit j s'.oracleLog) ∨ E_cQuery s'.oracleLog ∨
                E_air s'.oracleLog) sInit)) :=
            add_le_add le_rfl (add_le_add le_rfl ((hsplit _ _).trans (add_le_add (hfin _) le_rfl)))
      _ ≤ wpSuccess exp (fun _ s' ↦ E_fresh s'.oracleLog) sInit +
          (wpSuccess exp (fun _ s' ↦ E_alpha s'.oracleLog) sInit +
            ((∑ j, wpSuccess exp (fun _ s' ↦ E_tCommit j s'.oracleLog) sInit) +
              (wpSuccess exp (fun _ s' ↦ E_tQuery s'.oracleLog) sInit +
                wpSuccess exp (fun _ s' ↦ (∃ j, E_cCommit j s'.oracleLog) ∨ E_cQuery s'.oracleLog ∨
                  E_air s'.oracleLog) sInit))) :=
            add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (hsplit _ _)))
      _ ≤ wpSuccess exp (fun _ s' ↦ E_fresh s'.oracleLog) sInit +
          (wpSuccess exp (fun _ s' ↦ E_alpha s'.oracleLog) sInit +
            ((∑ j, wpSuccess exp (fun _ s' ↦ E_tCommit j s'.oracleLog) sInit) +
              (wpSuccess exp (fun _ s' ↦ E_tQuery s'.oracleLog) sInit +
                ((∑ j, wpSuccess exp (fun _ s' ↦ E_cCommit j s'.oracleLog) sInit) +
                  wpSuccess exp (fun _ s' ↦ E_cQuery s'.oracleLog ∨ E_air s'.oracleLog) sInit)))) :=
            add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
              (add_le_add le_rfl ((hsplit _ _).trans (add_le_add (hfin _) le_rfl)))))
      _ ≤ wpSuccess exp (fun _ s' ↦ E_fresh s'.oracleLog) sInit +
          (wpSuccess exp (fun _ s' ↦ E_alpha s'.oracleLog) sInit +
            ((∑ j, wpSuccess exp (fun _ s' ↦ E_tCommit j s'.oracleLog) sInit) +
              (wpSuccess exp (fun _ s' ↦ E_tQuery s'.oracleLog) sInit +
                ((∑ j, wpSuccess exp (fun _ s' ↦ E_cCommit j s'.oracleLog) sInit) +
                  (wpSuccess exp (fun _ s' ↦ E_cQuery s'.oracleLog) sInit +
                    wpSuccess exp (fun _ s' ↦ E_air s'.oracleLog) sInit))))) :=
            add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
              (add_le_add le_rfl (add_le_add le_rfl (hsplit _ _)))))
      _ = _ := by ac_rfl
  let cardF : ℝ≥0∞ := (Fintype.card F : ℝ≥0∞)
  have hB1 : wpSuccess exp (fun _ s' ↦ E_fresh s'.oracleLog) sInit ≤
      budgets.advFreshBudget + (verifierFieldQueryBudget dom spec numQueries : ℝ≥0∞) *
        (((3 * (budgets.advFieldQueries + budgets.advBatchQueries +
          verifierFieldQueryBudget dom spec numQueries + 1) + 3 : ℕ) : ℝ≥0∞) / cardF) :=
    wpSuccess_staged_event_le dom spec sampler hWfA hFreshA fun s₁ hwf₁ hlen₁ hcl₁ ↦
      wpSuccess_verifyMonad_freshHitsKnown_le dom spec sampler
        (qA := budgets.advFieldQueries + budgets.advBatchQueries)
        (resetVerifierState s₁) hwf₁ (hlen₁.trans hwfB) hcl₁
  have hB2 : wpSuccess exp (fun _ s' ↦ E_alpha s'.oracleLog) sInit ≤
      ((budgets.advFieldQueries + 1 : ℕ) : ℝ≥0∞) *
        (((spec.constraints.length - 1 : ℕ) : ℝ≥0∞) / cardF) := by
    have hcard : ∀ l k, (Finset.univ.filter (BadCompositionAlphaPred dom spec sp l k)).card ≤
        spec.constraints.length - 1 := fun l k ↦
      card_badCompositionAlphaPred_le (numQueries := numQueries) dom spec sp hfalse l k
    have hcomb := wpSuccess_staged_event_le dom spec sampler hWfA
      (hFieldA (BadCompositionAlphaPred dom spec sp) (spec.constraints.length - 1) hcard)
      fun s₁ hwf₁ _ hcl₁ ↦ wpSuccess_verifyMonad_challenge_pred_le dom spec sampler
        (targetCtr := 0) (B := spec.constraints.length - 1)
        (fun l k v hp ↦ by
          cases k with
          | leaf _ | node _ _ | absorb _ _ => exact hp.2.2.elim
          | challenge ctr st => exact ⟨st, by rw [hp.2.2.1]⟩)
        hcard (resetVerifierState s₁) hwf₁ rfl hcl₁
    refine hcomb.trans_eq ?_
    push_cast; ring
  have hB3 :
      (∑ j : Fin dom.logTraceLen, wpSuccess exp (fun _ s' ↦ E_tCommit j s'.oracleLog) sInit) ≤
      ∑ j : Fin dom.logTraceLen,
        ((budgets.advFieldQueries + 1 : ℕ) : ℝ≥0∞) *
          (((2 ^ (dom.logEvalLen - (j.val + 1)) : ℕ) : ℝ≥0∞) / cardF) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have huniqT : 2 * sp.eT + (traceFRIParams dom numQueries).dim 0 ≤
        2 ^ (traceFRIParams dom numQueries).d := by
      rw [traceFRIParams_friDim_zero, traceFRIParams_d, ← dom.evalLen_eq]
      exact sp.hUniqueT
    let PredT := BadFRICommitRoundPred (numQueries := numQueries)
      (traceFRIParams dom numQueries) sp.eT 0 3 1 j
    have hcard : ∀ l k, (Finset.univ.filter (PredT l k)).card ≤
        2 ^ (dom.logEvalLen - (j.val + 1)) := fun l k ↦
      card_badFRICommitRoundPred_le (numQueries := numQueries)
        (traceFRIParams dom numQueries) huniqT 0 3 1 j l k
    have hcomb := wpSuccess_staged_event_le dom spec sampler hWfA
      (hFieldA PredT (2 ^ (dom.logEvalLen - (j.val + 1))) hcard)
      fun s₁ hwf₁ _ hcl₁ ↦ wpSuccess_verifyMonad_challenge_pred_le dom spec sampler
        (Pred := PredT) (targetCtr := 1 + j.val) (B := 2 ^ (dom.logEvalLen - (j.val + 1)))
        (fun _ _ _ hp ↦
          badFRICommitRoundPred_key_eq (traceFRIParams dom numQueries) sp.eT 0 3 1 j hp)
        hcard (resetVerifierState s₁) hwf₁ rfl hcl₁
    refine hcomb.trans_eq ?_
    push_cast; ring
  have hB4 : wpSuccess exp (fun _ s' ↦ E_tQuery s'.oracleLog) sInit ≤
      ((budgets.advBatchQueries + 1 : ℕ) : ℝ≥0∞) *
        (((rawPreimageUpper (Fintype.card F) dom.evalLen (dom.evalLen - sp.eT - 1) : ℕ) : ℝ≥0∞) /
          cardF) ^ numQueries := by
    have hε := toOuterMeasure_badFRIQueryPred_le (numQueries := numQueries)
      (traceFRIParams dom numQueries) rfl sampler sp.eT 0 3 (starkQueryMsgsLen dom spec)
    have hcomb := wpSuccess_staged_event_le dom spec sampler hWfA
      (hQueryA _ _ hε)
      fun s₁ _ _ hcl₁ ↦ wpSuccess_verifyMonad_prefixTargetQuery_le dom spec sampler hε
        (resetVerifierState s₁) hcl₁
    refine hcomb.trans_eq ?_
    rw [traceFRIParams_d, ← dom.evalLen_eq]
    push_cast; ring
  have hB5 :
      (∑ j : Fin spec.compDegLog, wpSuccess exp (fun _ s' ↦ E_cCommit j s'.oracleLog) sInit) ≤
      ∑ j : Fin spec.compDegLog,
        ((budgets.advFieldQueries + 1 : ℕ) : ℝ≥0∞) *
          (((2 ^ (dom.logEvalLen - (j.val + 1)) : ℕ) : ℝ≥0∞) / cardF) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have huniqC : 2 * sp.eC + (compFRIParams spec numQueries).dim 0 ≤
        2 ^ (compFRIParams spec numQueries).d := by
      rw [compFRIParams_friDim_zero, compFRIParams_d, ← dom.evalLen_eq]
      exact sp.hUniqueC
    let PredC := BadFRICommitRoundPred (numQueries := numQueries)
      (compFRIParams spec numQueries) sp.eC 2 (4 + 2 * dom.logTraceLen) (1 + dom.logTraceLen) j
    have hcard : ∀ l k, (Finset.univ.filter (PredC l k)).card ≤
        2 ^ (dom.logEvalLen - (j.val + 1)) := fun l k ↦
      card_badFRICommitRoundPred_le (numQueries := numQueries)
        (compFRIParams spec numQueries) huniqC 2 (4 + 2 * dom.logTraceLen) (1 + dom.logTraceLen) j
        l k
    have hcomb := wpSuccess_staged_event_le dom spec sampler hWfA
      (hFieldA PredC (2 ^ (dom.logEvalLen - (j.val + 1))) hcard)
      fun s₁ hwf₁ _ hcl₁ ↦ wpSuccess_verifyMonad_challenge_pred_le dom spec sampler
        (Pred := PredC) (targetCtr := 1 + dom.logTraceLen + j.val)
        (B := 2 ^ (dom.logEvalLen - (j.val + 1)))
        (fun _ _ _ hp ↦ badFRICommitRoundPred_key_eq (compFRIParams spec numQueries) sp.eC 2
          (4 + 2 * dom.logTraceLen) (1 + dom.logTraceLen) j hp)
        hcard (resetVerifierState s₁) hwf₁ rfl hcl₁
    refine hcomb.trans_eq ?_
    push_cast; ring
  have hB6 : wpSuccess exp (fun _ s' ↦ E_cQuery s'.oracleLog) sInit ≤
      ((budgets.advBatchQueries + 1 : ℕ) : ℝ≥0∞) *
        (((rawPreimageUpper (Fintype.card F) dom.evalLen (dom.evalLen - sp.eC - 1) : ℕ) : ℝ≥0∞) /
          cardF) ^ numQueries := by
    have hε := toOuterMeasure_badFRIQueryPred_le (numQueries := numQueries)
      (compFRIParams spec numQueries) rfl sampler sp.eC 2 (4 + 2 * dom.logTraceLen)
      (starkQueryMsgsLen dom spec)
    have hcomb := wpSuccess_staged_event_le dom spec sampler hWfA
      (hQueryA _ _ hε)
      fun s₁ _ _ hcl₁ ↦ wpSuccess_verifyMonad_prefixTargetQuery_le dom spec sampler hε
        (resetVerifierState s₁) hcl₁
    refine hcomb.trans_eq ?_
    rw [compFRIParams_d, ← dom.evalLen_eq]
    push_cast; ring
  have hB7 : wpSuccess exp (fun _ s' ↦ E_air s'.oracleLog) sInit ≤
      ((budgets.advBatchQueries + 1 : ℕ) : ℝ≥0∞) *
        (((rawPreimageUpper (Fintype.card F) dom.evalLen
            (numSteps * sp.eT + sp.eC + (2 ^ spec.compDegLog - 1) + dom.traceLen) : ℕ) : ℝ≥0∞) /
          cardF) ^ numQueries := by
    have hε := toOuterMeasure_badQueryConsistencyPred_le (numQueries := numQueries)
      dom spec sampler sp
    have hcomb := wpSuccess_staged_event_le dom spec sampler hWfA
      (hQueryA _ _ hε)
      fun s₁ _ _ hcl₁ ↦ wpSuccess_verifyMonad_prefixTargetQuery_le dom spec sampler hε
        (resetVerifierState s₁) hcl₁
    refine hcomb.trans_eq ?_
    push_cast; ring
  change wpSuccess exp (fun _ _ ↦ True) sInit ≤ _
  refine hcover.trans (hunion.trans ?_)
  unfold concreteRestrictedTraceStarkSoundnessBoundFor
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4)
    hB5) hB6) hB7

end StagedSoundness

/-! ### Concrete syntactic ROM adversary language grounding `stagedAdversaryControlled` -/

section SyntacticROMAdversary

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

/-- Syntactic adaptive random-oracle adversary program interacting solely via pure computation,
transcript output (`send`), field random-oracle queries (`hashOracle`), and query-batch oracle
queries (`queryBatchOracle`). -/
inductive OracleAdversary (F : Type) (numQueries : ℕ) (α : Type) : Type 1 where
  /-- Pure deterministic return. -/
  | pure (a : α) : OracleAdversary F numQueries α
  /-- Append a message to the transcript. -/
  | sendMsg (x : F) (k : OracleAdversary F numQueries α) : OracleAdversary F numQueries α
  /-- Adaptive field-oracle query. -/
  | queryField (key : HashKey F) (k : F → OracleAdversary F numQueries α) :
      OracleAdversary F numQueries α
  /-- Adaptive query-batch oracle query. -/
  | queryBatch (st : F) (k : (Fin numQueries → F) → OracleAdversary F numQueries α) :
      OracleAdversary F numQueries α

/-- Interpret a syntactic `OracleAdversary` inside `ProbStateM (ChannelState F numQueries)`. -/
@[expose] noncomputable def OracleAdversary.eval {α : Type} :
    OracleAdversary F numQueries α → ProbStateM (ChannelState F numQueries) α
  | .pure a => ProbStateM.ret a
  | .sendMsg x k => ProbStateM.bind (send x) fun _ ↦ k.eval
  | .queryField key k => ProbStateM.bind (hashOracle key) fun v ↦ (k v).eval
  | .queryBatch st k => ProbStateM.bind (queryBatchOracle st) fun vs ↦ (k vs).eval

/-- Worst-case field-oracle query depth of an `OracleAdversary`. -/
@[expose] def OracleAdversary.fieldDepth {α : Type} : OracleAdversary F numQueries α → ℕ
  | .pure _ => 0
  | .sendMsg _ k => k.fieldDepth
  | .queryField _ k => 1 + Finset.univ.sup fun v ↦ (k v).fieldDepth
  | .queryBatch _ k => Finset.univ.sup fun vs ↦ (k vs).fieldDepth

/-- Worst-case query-batch oracle depth of an `OracleAdversary`. -/
@[expose] def OracleAdversary.batchDepth {α : Type} : OracleAdversary F numQueries α → ℕ
  | .pure _ => 0
  | .sendMsg _ k => k.batchDepth
  | .queryField _ k => Finset.univ.sup fun v ↦ (k v).batchDepth
  | .queryBatch _ k => 1 + Finset.univ.sup fun vs ↦ (k vs).batchDepth

/-- Canonical `StagedBudgets` derived mechanically from a syntactic `OracleAdversary`. -/
@[expose] noncomputable def OracleAdversary.budgets (A : OracleAdversary F numQueries Unit) :
    StagedBudgets where
  advLogLen := A.fieldDepth + A.batchDepth
  advFieldQueries := A.fieldDepth
  advBatchQueries := A.batchDepth
  advFreshBudget :=
    (A.fieldDepth : ℝ≥0∞) *
      (((3 * (A.fieldDepth + A.batchDepth) + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))

private theorem oracleAdversary_eval_support {α : Type} :
    ∀ (A : OracleAdversary F numQueries α) (s s' : ChannelState F numQueries) (a : α),
      OracleLogWellFormed s.oracleLog → some (a, s') ∈ (A.eval s).support →
      OracleLogWellFormed s'.oracleLog ∧
        s'.oracleLog.length ≤ s.oracleLog.length + A.fieldDepth + A.batchDepth
  | .pure _, s, s', _, hwf, hmem => by
      simp only [OracleAdversary.eval, ProbStateM.mem_support_ret_iff, Option.some.injEq,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨-, rfl⟩
      exact ⟨hwf, by simp [OracleAdversary.fieldDepth, OracleAdversary.batchDepth]⟩
  | .sendMsg x k, s, s', a, hwf, hmem => by
      rw [OracleAdversary.eval, ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨_, s₁, hsend, hmem⟩
      simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hsend
      rcases hsend with ⟨-, rfl⟩
      simpa [OracleAdversary.fieldDepth, OracleAdversary.batchDepth] using
        oracleAdversary_eval_support k { s with transcript := s.transcript ++ [x] } s' a hwf hmem
  | .queryField key k, s, s', a, hwf, hmem => by
      rw [OracleAdversary.eval, ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨v, s₁, hh, hmem⟩
      have hwf₁ := (hashOracle_preserves_wf hwf hh).1
      have hlen₁ := hashOracle_log_len_le hh
      obtain ⟨hwf', hlen'⟩ := oracleAdversary_eval_support (k v) s₁ s' a hwf₁ hmem
      have hfLe : (k v).fieldDepth ≤ Finset.univ.sup fun w ↦ (k w).fieldDepth :=
        Finset.le_sup (f := fun w ↦ (k w).fieldDepth) (Finset.mem_univ v)
      have hbLe : (k v).batchDepth ≤ Finset.univ.sup fun w ↦ (k w).batchDepth :=
        Finset.le_sup (f := fun w ↦ (k w).batchDepth) (Finset.mem_univ v)
      exact ⟨hwf', by simp only [OracleAdversary.fieldDepth, OracleAdversary.batchDepth]; omega⟩
  | .queryBatch st k, s, s', a, hwf, hmem => by
      rw [OracleAdversary.eval, ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨vs, s₁, hq, hmem⟩
      have hwf₁ := (queryBatchOracle_preserves_wf hwf hq).1
      have hlen₁ : s₁.oracleLog.length ≤ s.oracleLog.length + 1 := by
        rw [mem_support_queryBatchOracle_iff] at hq
        rcases hq with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq; rw [heq.2]; omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq; rw [heq.2]; simp
      obtain ⟨hwf', hlen'⟩ := oracleAdversary_eval_support (k vs) s₁ s' a hwf₁ hmem
      have hfLe : (k vs).fieldDepth ≤ Finset.univ.sup fun w ↦ (k w).fieldDepth :=
        Finset.le_sup (f := fun w ↦ (k w).fieldDepth) (Finset.mem_univ vs)
      have hbLe : (k vs).batchDepth ≤ Finset.univ.sup fun w ↦ (k w).batchDepth :=
        Finset.le_sup (f := fun w ↦ (k w).batchDepth) (Finset.mem_univ vs)
      exact ⟨hwf', by simp only [OracleAdversary.fieldDepth, OracleAdversary.batchDepth]; omega⟩

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem wpSuccess_send_zero {P : OracleLog F numQueries → Prop} (x : F)
    (s : ChannelState F numQueries) (hnot : ¬ P s.oracleLog) :
    wpSuccess (send x) (fun _ s' ↦ P s'.oracleLog) s = 0 :=
  wpSuccess_of_oracleLog_eq (fun _ _ ho ↦ by
    simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at ho
    rw [ho.2]) hnot

private theorem oracleAdversary_wp_fresh {α : Type} (L : ℕ) :
    ∀ (A : OracleAdversary F numQueries α) (s : ChannelState F numQueries),
      s.oracleLog.length + A.fieldDepth + A.batchDepth ≤ L →
      ¬ FreshHitsKnownLog s.oracleLog →
      wpSuccess A.eval (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
        (A.fieldDepth : ℝ≥0∞) * (((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
  | .pure _, s, _, hcl => by
      simp only [OracleAdversary.eval, OracleAdversary.fieldDepth, Nat.cast_zero, zero_mul]
      exact le_of_eq (wpSuccess_of_oracleLog_eq (fun _ _ ho ↦ by
        simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at ho
        rw [ho.2]) hcl)
  | .sendMsg x k, s, hL, hcl => by
      rw [OracleAdversary.eval]
      refine wpSuccess_bind_zero_left (send x) _ s (wpSuccess_send_zero x s hcl)
        fun _ s₁ hsend hcl₁ ↦ ?_
      simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hsend
      rcases hsend with ⟨-, rfl⟩
      exact oracleAdversary_wp_fresh L k _ hL hcl₁
  | .queryField key k, s, hL, hcl => by
      let δ : ℝ≥0∞ := ((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      let supF : ℕ := Finset.univ.sup fun w ↦ (k w).fieldDepth
      simp only [OracleAdversary.fieldDepth, OracleAdversary.batchDepth] at hL ⊢
      rw [OracleAdversary.eval]
      have hstep : wpSuccess (hashOracle key) (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤ δ :=
        (wpSuccess_hashOracle_freshHitsKnown_le key s hcl).trans
          (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
      refine (wpSuccess_bind_bad_le (ε₂ := (supF : ℝ≥0∞) * δ) (hashOracle key) _ s hstep
        fun v s₁ hh hcl₁ ↦ ?_).trans ?_
      · have hlen₁ := hashOracle_log_len_le hh
        have hfLe : (k v).fieldDepth ≤ supF :=
          Finset.le_sup (f := fun w ↦ (k w).fieldDepth) (Finset.mem_univ v)
        have hbLe : (k v).batchDepth ≤ Finset.univ.sup fun w ↦ (k w).batchDepth :=
          Finset.le_sup (f := fun w ↦ (k w).batchDepth) (Finset.mem_univ v)
        exact (oracleAdversary_wp_fresh L (k v) s₁ (by omega) hcl₁).trans (by gcongr)
      · change δ + (supF : ℝ≥0∞) * δ ≤ ((1 + supF : ℕ) : ℝ≥0∞) * δ
        push_cast; ring_nf; exact le_rfl
  | .queryBatch st k, s, hL, hcl => by
      simp only [OracleAdversary.fieldDepth, OracleAdversary.batchDepth] at hL ⊢
      rw [OracleAdversary.eval]
      refine wpSuccess_bind_zero_left (queryBatchOracle st) _ s
        (wpEvent_eq_zero_of_support fun o ho hbad ↦ by
          cases o with
          | none => exact hbad
          | some p =>
              rcases p with ⟨vs', s'⟩
              rw [mem_support_queryBatchOracle_iff] at ho
              rcases ho with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
              · simp only [Option.some.injEq, Prod.mk.injEq] at heq; exact hcl (heq.2 ▸ hbad)
              · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                rw [heq.2] at hbad
                exact hcl ((freshHitsKnownLog_cons_batch_iff _ _ _).mp hbad))
        fun vs s₁ hq hcl₁ ↦ ?_
      have hlen₁ : s₁.oracleLog.length ≤ s.oracleLog.length + 1 := by
        rw [mem_support_queryBatchOracle_iff] at hq
        rcases hq with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq; rw [heq.2]; omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq; rw [heq.2]; simp
      have hfLe : (k vs).fieldDepth ≤ Finset.univ.sup fun w ↦ (k w).fieldDepth :=
        Finset.le_sup (f := fun w ↦ (k w).fieldDepth) (Finset.mem_univ vs)
      have hbLe : (k vs).batchDepth ≤ Finset.univ.sup fun w ↦ (k w).batchDepth :=
        Finset.le_sup (f := fun w ↦ (k w).batchDepth) (Finset.mem_univ vs)
      exact (oracleAdversary_wp_fresh L (k vs) s₁ (by omega) hcl₁).trans (by gcongr)

private theorem oracleAdversary_wp_fieldTarget {α : Type}
    (Pred : OracleLog F numQueries → HashKey F → F → Prop) [∀ l k, DecidablePred (Pred l k)]
    {B : ℕ} (hB : ∀ l k, (Finset.univ.filter (Pred l k)).card ≤ B) :
    ∀ (A : OracleAdversary F numQueries α) (s : ChannelState F numQueries),
      ¬ PrefixTargetHitField Pred s.oracleLog →
      wpSuccess A.eval (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) s ≤
        (A.fieldDepth : ℝ≥0∞) * ((B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
  | .pure _, s, hcl => by
      simp only [OracleAdversary.eval, OracleAdversary.fieldDepth, Nat.cast_zero, zero_mul]
      exact le_of_eq (wpSuccess_of_oracleLog_eq (fun _ _ ho ↦ by
        simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at ho
        rw [ho.2]) hcl)
  | .sendMsg x k, s, hcl => by
      rw [OracleAdversary.eval]
      refine wpSuccess_bind_zero_left (send x) _ s (wpSuccess_send_zero x s hcl)
        fun _ s₁ hsend hcl₁ ↦ ?_
      simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hsend
      rcases hsend with ⟨-, rfl⟩
      exact oracleAdversary_wp_fieldTarget Pred hB k _ hcl₁
  | .queryField key k, s, hcl => by
      let δ : ℝ≥0∞ := (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      let supF : ℕ := Finset.univ.sup fun w ↦ (k w).fieldDepth
      simp only [OracleAdversary.fieldDepth]
      rw [OracleAdversary.eval]
      refine (wpSuccess_bind_bad_le (ε₂ := (supF : ℝ≥0∞) * δ) (hashOracle key) _ s
        (wpSuccess_hashOracle_prefixTarget_le Pred hB key s hcl)
        fun v s₁ _ hcl₁ ↦ ?_).trans ?_
      · have hfLe : (k v).fieldDepth ≤ supF :=
          Finset.le_sup (f := fun w ↦ (k w).fieldDepth) (Finset.mem_univ v)
        exact (oracleAdversary_wp_fieldTarget Pred hB (k v) s₁ hcl₁).trans (by gcongr)
      · change δ + (supF : ℝ≥0∞) * δ ≤ ((1 + supF : ℕ) : ℝ≥0∞) * δ
        push_cast; ring_nf; exact le_rfl
  | .queryBatch st k, s, hcl => by
      simp only [OracleAdversary.fieldDepth]
      rw [OracleAdversary.eval]
      refine wpSuccess_bind_zero_left (queryBatchOracle st) _ s
        (wpEvent_eq_zero_of_support fun o ho hbad ↦ by
          cases o with
          | none => exact hbad
          | some p =>
              rcases p with ⟨vs', s'⟩
              rw [mem_support_queryBatchOracle_iff] at ho
              rcases ho with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
              · simp only [Option.some.injEq, Prod.mk.injEq] at heq; exact hcl (heq.2 ▸ hbad)
              · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                rw [heq.2] at hbad
                exact hcl ((prefixTargetHitField_cons_batch_iff Pred _ _ _).mp hbad))
        fun vs s₁ _ hcl₁ ↦ ?_
      have hfLe : (k vs).fieldDepth ≤ Finset.univ.sup fun w ↦ (k w).fieldDepth :=
        Finset.le_sup (f := fun w ↦ (k w).fieldDepth) (Finset.mem_univ vs)
      exact (oracleAdversary_wp_fieldTarget Pred hB (k vs) s₁ hcl₁).trans (by gcongr)

private theorem oracleAdversary_wp_queryTarget {α : Type}
    (QPred : OracleLog F numQueries → F → (Fin numQueries → F) → Prop) {ε : ℝ≥0∞}
    (hε : ∀ l st, (PMF.uniformOfFintype (Fin numQueries → F)).toOuterMeasure
      {vs | QPred l st vs} ≤ ε) :
    ∀ (A : OracleAdversary F numQueries α) (s : ChannelState F numQueries),
      ¬ PrefixTargetHitQuery QPred s.oracleLog →
      wpSuccess A.eval (fun _ s' ↦ PrefixTargetHitQuery QPred s'.oracleLog) s ≤
        (A.batchDepth : ℝ≥0∞) * ε
  | .pure _, s, hcl => by
      simp only [OracleAdversary.eval, OracleAdversary.batchDepth, Nat.cast_zero, zero_mul]
      exact le_of_eq (wpSuccess_of_oracleLog_eq (fun _ _ ho ↦ by
        simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at ho
        rw [ho.2]) hcl)
  | .sendMsg x k, s, hcl => by
      rw [OracleAdversary.eval]
      refine wpSuccess_bind_zero_left (send x) _ s (wpSuccess_send_zero x s hcl)
        fun _ s₁ hsend hcl₁ ↦ ?_
      simp only [mem_support_send_iff, Option.some.injEq, Prod.mk.injEq] at hsend
      rcases hsend with ⟨-, rfl⟩
      exact oracleAdversary_wp_queryTarget QPred hε k _ hcl₁
  | .queryField key k, s, hcl => by
      simp only [OracleAdversary.batchDepth]
      rw [OracleAdversary.eval]
      refine wpSuccess_bind_zero_left (hashOracle key) _ s
        (wpSuccess_hashOracle_prefixTargetQuery_zero key s hcl)
        fun v s₁ _ hcl₁ ↦ ?_
      have hbLe : (k v).batchDepth ≤ Finset.univ.sup fun w ↦ (k w).batchDepth :=
        Finset.le_sup (f := fun w ↦ (k w).batchDepth) (Finset.mem_univ v)
      exact (oracleAdversary_wp_queryTarget QPred hε (k v) s₁ hcl₁).trans (by gcongr)
  | .queryBatch st k, s, hcl => by
      let supB : ℕ := Finset.univ.sup fun w ↦ (k w).batchDepth
      simp only [OracleAdversary.batchDepth]
      rw [OracleAdversary.eval]
      refine (wpSuccess_bind_bad_le (ε₂ := (supB : ℝ≥0∞) * ε) (queryBatchOracle st) _ s
        (wpSuccess_queryBatchOracle_prefixTarget_le QPred hε st s hcl)
        fun vs s₁ _ hcl₁ ↦ ?_).trans ?_
      · have hbLe : (k vs).batchDepth ≤ supB :=
          Finset.le_sup (f := fun w ↦ (k w).batchDepth) (Finset.mem_univ vs)
        exact (oracleAdversary_wp_queryTarget QPred hε (k vs) s₁ hcl₁).trans (by gcongr)
      · change ε + (supB : ℝ≥0∞) * ε ≤ ((1 + supB : ℕ) : ℝ≥0∞) * ε
        push_cast; ring_nf; exact le_rfl

/-- Every syntactic `OracleAdversary` satisfies `stagedBudgetWellformed` and
`stagedAdversaryControlled` automatically under standard Lean axioms. -/
theorem stagedAdversaryControlled_of_oracleAdversary (A : OracleAdversary F numQueries Unit) :
    stagedBudgetWellformed A.budgets ∧ stagedAdversaryControlled A.budgets A.eval := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · intro s' hmem
    obtain ⟨hwf, hlen⟩ := oracleAdversary_eval_support A initChannelState s' () .nil hmem
    exact ⟨hwf, by simpa [OracleAdversary.budgets, initChannelState_oracleLog] using hlen⟩
  · exact oracleAdversary_wp_fresh (A.fieldDepth + A.batchDepth) A initChannelState
      (by simp [initChannelState_oracleLog])
      (by rintro ⟨newer, k, v, rest, h, -⟩; cases newer <;> cases h)
  · intro Pred _ B hB
    exact oracleAdversary_wp_fieldTarget Pred hB A initChannelState
      (by rintro ⟨newer, k, v, rest, h, -⟩; cases newer <;> cases h)
  · intro QPred ε hε
    exact oracleAdversary_wp_queryTarget QPred hε A initChannelState
      (by rintro ⟨newer, st, vs, rest, h, -⟩; cases newer <;> cases h)

/-- **Syntactic Random-Oracle STARK Soundness Corollary**: every query-bounded adaptive ROM
adversary `A : OracleAdversary F numQueries Unit` against an unsatisfiable STARK instance is
accepted with probability at most `concreteRestrictedTraceStarkSoundnessBoundFor ... A.budgets`. -/
theorem stark_soundness_rom (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F)
    (numQueries : ℕ) (sp : SoundnessParams F dom spec)
    (A : OracleAdversary F numQueries Unit) (hfalse : ¬ existsValidTrace spec) :
    checkedStagedAdversaryAcceptanceProbability dom spec sampler numQueries A.eval ≤
      concreteRestrictedTraceStarkSoundnessBoundFor dom spec numQueries sp A.budgets :=
  let ⟨hwf, hctrl⟩ := stagedAdversaryControlled_of_oracleAdversary A
  stark_soundness dom spec sampler numQueries sp A.budgets A.eval hfalse hwf hctrl

end SyntacticROMAdversary

end Papers.arxiv_2608_01965
