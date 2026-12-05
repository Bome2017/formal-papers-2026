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


public import Papers.arxiv_2602_17900.Coupling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith

/-!
# Smart Verification Compilation and Deferred-Schedule Validity

This module defines the path-wise total permutation-call budget (`IsTotalCostBounded`), the
computable log-index and first-difference utilities (`logStartIdx`, `firstDiffIdx`), the smart
forgery verifier (`verifySmart`, `compileForgeSmart`), and the deferred-sampling schedule
extension (`extSpecs`, `forgePred`, `shadowForgeRun`) together with its exact `evalPerm π`
semantics, query-budget bound, and `ValidCallSchedule` proof.

## Main definitions

* `Papers.arxiv_2602_17900.IsTotalCostBounded`: path-wise total permutation-call budget counting
  both oracle queries and post-adversary forgery verification calls.
* `Papers.arxiv_2602_17900.logStartIdx`, `firstDiffIdx`: computable lookup of an accepted
  encryption's start index in the flat internal-call trace and the first transcript-divergence
  index.
* `Papers.arxiv_2602_17900.verifySmart`, `compileForgeSmart`: smart permutation-oracle forgery
  verifier that reuses any shared prefix with an earlier encryption on the same nonce and queries
  only the fresh diverging suffix.
* `Papers.arxiv_2602_17900.extSpecs`, `forgePred`, `shadowForgeRun`, `EncStartsSumInv`:
  deferred-sampling shadow extension and trace-sum invariant.

## Main results

* `Papers.arxiv_2602_17900.isQueryBounded_compileForgeSmart`: `compileForgeSmart` respects the
  total query budget `q`.
* `Papers.arxiv_2602_17900.interpret_evalPerm_compileForgeSmart`: under `evalPerm π`,
  `compileForgeSmart` computes the exact real-world forgery outcome.
* `Papers.arxiv_2602_17900.validCallSchedule_extSpecs`: extending a valid transcript schedule by
  `extSpecs` preserves `CallsClosed` and `ValidCallSchedule`.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.RandomPermutation
open scoped ENNReal

/-! ### Path-wise total permutation-call budget (adversary queries + forgery verification) -/

/-- Path-wise total cost bound: along every execution path of `prog`, the sum of query costs
`qCost` plus the terminal output verification cost `outCost a` is at most `q`. -/
inductive IsTotalCostBounded {Query : Type} {spec : OracleSpec Query}
    (qCost : Query → ℕ) {α : Type} (outCost : α → ℕ) :
    OracleComp spec α → ℕ → Prop where
  | pure (a : α) {q : ℕ} (h : outCost a ≤ q) :
      IsTotalCostBounded qCost outCost (.pure a) q
  | liftBind (qu : Query) (cont : spec qu → OracleComp spec α) {q : ℕ}
      (hle : qCost qu ≤ q)
      (hcont : ∀ y, IsTotalCostBounded qCost outCost (cont y) (q - qCost qu)) :
      IsTotalCostBounded qCost outCost (.liftBind qu cont) q

/-- Monotonicity of `IsTotalCostBounded` in the budget `q`. -/
theorem IsTotalCostBounded.mono {Query : Type} {spec : OracleSpec Query}
    {qCost : Query → ℕ} {α : Type} {outCost : α → ℕ} {prog : OracleComp spec α} {q₁ q₂ : ℕ}
    (h : IsTotalCostBounded qCost outCost prog q₁) (hle : q₁ ≤ q₂) :
    IsTotalCostBounded qCost outCost prog q₂ := by
  induction h generalizing q₂ with
  | pure a ha => exact .pure a (ha.trans hle)
  | liftBind qu cont hq _ ih =>
    exact .liftBind qu cont (hq.trans hle) fun y ↦ ih y (Nat.sub_le_sub_right hle _)

/-- Coin-fixing preserves `IsTotalCostBounded`. -/
theorem isTotalCostBounded_fixCoins {Query : Type} {spec : OracleSpec Query}
    {qCost : Query → ℕ} {α : Type} {outCost : α → ℕ} {A : ProbOracleComp spec α} {q : ℕ}
    (h : IsTotalCostBounded (Sum.elim (fun _ ↦ 0) qCost) outCost A q)
    (ω : ProbOracleComp.Coins A) :
    IsTotalCostBounded qCost outCost (ProbOracleComp.fixCoins A ω) q := by
  induction h with
  | pure a ha => exact .pure a ha
  | liftBind qu cont hle _ ih =>
    cases qu with
    | inl k =>
      rcases ω with ⟨c, ω'⟩
      simpa only [ProbOracleComp.fixCoins, Sum.elim_inl, Nat.sub_zero] using ih c ω'
    | inr qu' =>
      exact .liftBind qu' _ hle fun y ↦ ih y (ω y)

/-! ### Log start-index lookup and computable first-difference index -/

/-- Find the encryption entry for nonce `n` in `log` (stored newest-first) together with its
starting index in the flat internal-call trace (`vals` / `st.rawCalls`). -/
@[expose] def logStartIdx : List EncLogEntry → Nonce → Option (EncLogEntry × ℕ)
  | [], _ => none
  | e :: rest, n =>
    if e.1 = n then
      some (e, (rest.map fun r ↦ symfrogPermCalls r.2.1 r.2.2.1).sum)
    else
      logStartIdx rest n

/-- Base case of `logStartIdx` on the empty log. -/
@[simp] theorem logStartIdx_nil (n : Nonce) : logStartIdx [] n = none := rfl

/-- `logStartIdx log n = none` iff `n` does not appear as a logged encryption nonce. -/
theorem logStartIdx_eq_none_iff (log : List EncLogEntry) (n : Nonce) :
    logStartIdx log n = none ↔ n ∉ log.map Prod.fst := by
  induction log with
  | nil => simp [logStartIdx]
  | cons e rest ih =>
    by_cases h : e.1 = n
    · simp [logStartIdx, h]
    · simp [logStartIdx, h, ih, Ne.symm h]

/-- If `logStartIdx log n = some (e, baseIdx)`, then `e ∈ log` and `e.1 = n`. -/
theorem logStartIdx_some_mem {log : List EncLogEntry} {n : Nonce} {e : EncLogEntry} {baseIdx : ℕ}
    (h : logStartIdx log n = some (e, baseIdx)) : e ∈ log ∧ e.1 = n := by
  induction log with
  | nil => simp [logStartIdx] at h
  | cons hd rest ih =>
    simp only [logStartIdx] at h
    split_ifs at h with heq
    · cases h
      exact ⟨List.mem_cons_self, heq⟩
    · obtain ⟨hmem, h1⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hmem, h1⟩

/-- Computable first index where two transcript step lists differ (if any within their common
length). -/
@[expose] def firstDiffIdx : List TranscriptStep → List TranscriptStep → Option ℕ
  | [], _ => none
  | _, [] => none
  | x :: xs, y :: ys =>
    if x = y then (firstDiffIdx xs ys).map (· + 1) else some 0

/-- Specification of `firstDiffIdx l₁ l₂ = some idx`: `idx` lies in both lists, all earlier steps
agree, and step `idx` differs. -/
theorem firstDiffIdx_eq_some {l₁ l₂ : List TranscriptStep} {idx : ℕ}
    (h : firstDiffIdx l₁ l₂ = some idx) :
    ∃ h₁ : idx < l₁.length, ∃ h₂ : idx < l₂.length,
      (∀ j (hj : j < idx), l₁[j]'(lt_trans hj h₁) = l₂[j]'(lt_trans hj h₂)) ∧
      l₁[idx]'h₁ ≠ l₂[idx]'h₂ := by
  induction l₁ generalizing l₂ idx with
  | nil => simp [firstDiffIdx] at h
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [firstDiffIdx] at h
    | cons y ys =>
      simp only [firstDiffIdx] at h
      split_ifs at h with hxy
      · simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨idx', h', rfl⟩
        obtain ⟨h₁, h₂, hagree, hdiff⟩ := ih h'
        refine ⟨by simp; omega, by simp; omega, fun j hj ↦ ?_, ?_⟩
        · cases j with
          | zero => simpa using hxy
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact hagree j' (by omega)
        · simpa using hdiff
      · cases h
        exact ⟨by simp, by simp, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, by simpa using hxy⟩

/-- Whenever two transcript step lists differ at some common index, `firstDiffIdx` returns
`some idx`. -/
theorem firstDiffIdx_isSome_of_exists_diff {l₁ l₂ : List TranscriptStep}
    (hex : ∃ i, ∃ h₁ : i < l₁.length, ∃ h₂ : i < l₂.length, l₁[i]'h₁ ≠ l₂[i]'h₂) :
    ∃ idx, firstDiffIdx l₁ l₂ = some idx := by
  induction l₁ generalizing l₂ with
  | nil =>
    rcases hex with ⟨i, h₁, _, _⟩
    exact (Nat.not_lt_zero i h₁).elim
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      rcases hex with ⟨i, _, h₂, _⟩
      exact (Nat.not_lt_zero i h₂).elim
    | cons y ys =>
      by_cases hxy : x = y
      · rcases hex with ⟨i, h₁, h₂, hne⟩
        cases i with
        | zero => exact (hne (by simpa using hxy)).elim
        | succ i' =>
          obtain ⟨idx', hidx'⟩ :=
            ih (l₂ := ys) ⟨i', by simpa using h₁, by simpa using h₂, by simpa using hne⟩
          exact ⟨idx' + 1, by simp [firstDiffIdx, hxy, hidx']⟩
      · exact ⟨0, by simp [firstDiffIdx, hxy]⟩

/-- For any `(ad₁, ct₁) ≠ (ad₂, ct₂)`, `firstDiffIdx` finds a divergence index between their AEAD
transcripts. -/
theorem firstDiffIdx_aead_of_ne {ad₁ ct₁ ad₂ ct₂ : List Byte}
    (hne : (ad₁, ct₁) ≠ (ad₂, ct₂)) :
    ∃ idx, firstDiffIdx (aeadTranscript ad₁ ct₁) (aeadTranscript ad₂ ct₂) = some idx := by
  obtain ⟨i, h₁, h₂, _, hdiff⟩ := aeadTranscript_exists_diff hne
  exact firstDiffIdx_isSome_of_exists_diff ⟨i, h₁, h₂, hdiff⟩

/-- Every header-tag transcript diverges from every AEAD transcript at index `0` because
`dsHDR ≠ dsAD`. -/
theorem firstDiffIdx_header_aead (h0 ad₁ ad₂ ct₂ : List Byte) :
    firstDiffIdx (headerTranscript h0 ad₁) (aeadTranscript ad₂ ct₂) = some 0 := by
  have h1 : splitPadBlocks (hdrDomainBytes ++ h0 ++ ad₁) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [length_splitPadBlocks] at this
  have h2 : splitPadBlocks ad₂ ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [length_splitPadBlocks] at this
  rcases List.exists_cons_of_ne_nil h1 with ⟨b₁, bs₁, hb₁⟩
  rcases List.exists_cons_of_ne_nil h2 with ⟨b₂, bs₂, hb₂⟩
  have hds : dsHDR ≠ dsAD := by decide
  rw [headerTranscript_eq_append, aeadTranscript_eq_append, hb₁, hb₂]
  simp [firstDiffIdx, hds]

/-! ### Smart forgery verification compiler -/

/-- Smart post-adversary forgery verification: reuses any shared prefix with an earlier encryption
on the same nonce and queries only the fresh diverging transcript suffix. -/
@[expose] def verifySmart {α : Type} (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    (a : α) (log : List EncLogEntry) (vals : List State) :
    OracleComp (PermOracleSpec State) Bool :=
  if !isFresh a log then
    pure false
  else
    match logStartIdx log (getNonce a) with
    | none => do
      let s₁ ← queryPerm (initInput iv k (getNonce a))
      let sFin ← queryTranscript s₁ (getSteps a)
      pure (decide (tagFromRate (outputTransform sFin) = getTag a))
    | some (e, baseIdx) =>
      match firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) with
      | none => pure false
      | some idx => do
        let sFin ← queryTranscript
          (vals.getD (baseIdx + idx) (zeroBytes 64, zeroBytes 64))
          ((getSteps a).drop idx)
        pure (decide (tagFromRate (outputTransform sFin) = getTag a))

/-- `verifySmart` rejects non-fresh forgery attempts immediately. -/
theorem verifySmart_of_not_fresh {α : Type} (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool) {a : α} {log : List EncLogEntry} (vals : List State)
    (h : isFresh a log = false) :
    verifySmart iv k getNonce getSteps getTag isFresh a log vals = pure false := by
  simp [verifySmart, h]

/-- `verifySmart` on a fresh forgery with an unseen nonce queries the full transcript. -/
theorem verifySmart_of_fresh_none {α : Type} (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool) {a : α} {log : List EncLogEntry} (vals : List State)
    (hfr : isFresh a log = true) (hlook : logStartIdx log (getNonce a) = none) :
    verifySmart iv k getNonce getSteps getTag isFresh a log vals =
      (queryPerm (initInput iv k (getNonce a)) >>= fun s₁ ↦
        queryTranscript s₁ (getSteps a) >>= fun sFin ↦
          pure (decide (tagFromRate (outputTransform sFin) = getTag a))) := by
  simp [verifySmart, hfr, hlook]

/-- `verifySmart` returns `pure false` when a same-nonce transcript has no divergence index. -/
theorem verifySmart_of_fresh_some_none {α : Type} (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool) {a : α} {log : List EncLogEntry} (vals : List State)
    {e : EncLogEntry} {baseIdx : ℕ}
    (hfr : isFresh a log = true) (hlook : logStartIdx log (getNonce a) = some (e, baseIdx))
    (hdiff : firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) = none) :
    verifySmart iv k getNonce getSteps getTag isFresh a log vals = pure false := by
  simp [verifySmart, hfr, hlook, hdiff]

/-- `verifySmart` on a fresh same-nonce forgery diverging at `idx` queries only the suffix. -/
theorem verifySmart_of_fresh_some_some {α : Type} (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool) {a : α} {log : List EncLogEntry} (vals : List State)
    {e : EncLogEntry} {baseIdx idx : ℕ}
    (hfr : isFresh a log = true) (hlook : logStartIdx log (getNonce a) = some (e, baseIdx))
    (hdiff : firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) = some idx) :
    verifySmart iv k getNonce getSteps getTag isFresh a log vals =
      (queryTranscript (vals.getD (baseIdx + idx) (zeroBytes 64, zeroBytes 64))
          ((getSteps a).drop idx) >>= fun sFin ↦
        pure (decide (tagFromRate (outputTransform sFin) = getTag a))) := by
  simp [verifySmart, hfr, hlook, hdiff]

/-- Full smart forgery game compiled into a `PermOracleSpec State` program. -/
@[expose] def compileForgeSmart {α : Type} (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    (D : OracleComp IdealAEADSpec α) : OracleComp (PermOracleSpec State) Bool := do
  let res ← compileRealLogged iv k D [] []
  verifySmart iv k getNonce getSteps getTag isFresh res.1 res.2.1 res.2.2

/-- Expansion of `compileForgeSmart`. -/
theorem compileForgeSmart_eq {α : Type} (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool) (D : OracleComp IdealAEADSpec α) :
    compileForgeSmart iv k getNonce getSteps getTag isFresh D =
      (compileRealLogged iv k D [] [] >>= fun res ↦
        verifySmart iv k getNonce getSteps getTag isFresh res.1 res.2.1 res.2.2) := rfl

private theorem isQueryBounded_queryTranscript_local (s : State) (steps : List TranscriptStep) :
    OracleComp.IsQueryBounded (queryTranscript s steps) steps.length := by
  induction steps generalizing s with
  | nil => exact OracleComp.IsCostBounded.pure s 0
  | cons step rest ih =>
    have h1 : OracleComp.IsQueryBounded (queryAbsorbStep step.2 s step.1) 1 :=
      OracleComp.IsCostBounded.query (spec := PermOracleSpec State) (PermQuery.forward _)
    exact (h1.bind fun s' ↦ ih s').mono (by simp; omega)

private theorem isQueryBounded_verifySmart {α : Type} (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    (a : α) (log : List EncLogEntry) (vals : List State) :
    OracleComp.IsQueryBounded
      (verifySmart iv k getNonce getSteps getTag isFresh a log vals)
      (1 + (getSteps a).length) := by
  unfold verifySmart
  split_ifs
  · exact (OracleComp.IsCostBounded.pure (cost := fun _ ↦ 1) false 0).mono (by omega)
  · cases logStartIdx log (getNonce a) with
    | none =>
      have h1 : OracleComp.IsQueryBounded (queryPerm (initInput iv k (getNonce a))) 1 :=
        OracleComp.IsCostBounded.query (spec := PermOracleSpec State) (PermQuery.forward _)
      exact (h1.bind fun s₁ ↦
        (isQueryBounded_queryTranscript_local s₁ (getSteps a)).bind fun sFin ↦
          OracleComp.IsCostBounded.pure (cost := fun _ ↦ 1)
            (decide (tagFromRate (outputTransform sFin) = getTag a)) 0).mono (by omega)
    | some p =>
      rcases p with ⟨e, baseIdx⟩
      dsimp only
      cases hdiff : firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) with
      | none =>
        exact (OracleComp.IsCostBounded.pure (cost := fun _ ↦ 1) false 0).mono (by omega)
      | some idx =>
        have hlen_drop : ((getSteps a).drop idx).length + 0 ≤ 1 + (getSteps a).length := by
          simp only [List.length_drop, add_zero]
          omega
        exact ((isQueryBounded_queryTranscript_local _ ((getSteps a).drop idx)).bind fun sFin ↦
          OracleComp.IsCostBounded.pure (cost := fun _ ↦ 1)
            (decide (tagFromRate (outputTransform sFin) = getTag a)) 0).mono hlen_drop

private theorem isQueryBounded_compileForgeSmart_aux {α : Type} (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : IsTotalCostBounded aeadPermCost (fun a ↦ 1 + (getSteps a).length) D q)
    (log : List EncLogEntry) (vals : List State) :
    OracleComp.IsQueryBounded
      (compileRealLogged iv k D log vals >>= fun res ↦
        verifySmart iv k getNonce getSteps getTag isFresh res.1 res.2.1 res.2.2) q := by
  induction hcost generalizing log vals with
  | pure a ha =>
    simp only [compileRealLogged_pure, pure_bind]
    exact (isQueryBounded_verifySmart iv k getNonce getSteps getTag isFresh a log vals).mono ha
  | liftBind qu cont hle _ ih =>
    cases qu with
    | perm pq =>
      have h1 : OracleComp.IsQueryBounded
          (OracleComp.query (spec := PermOracleSpec State) pq) 1 :=
        OracleComp.IsCostBounded.query pq
      have htot := h1.bind fun y ↦ ih y log vals
      have hEq :
          (compileRealLogged iv k (.liftBind (.perm pq) cont) log vals >>= fun res ↦
            verifySmart iv k getNonce getSteps getTag isFresh res.1 res.2.1 res.2.2) =
          (OracleComp.query pq >>= fun y ↦
            compileRealLogged iv k (cont y) log vals >>= fun res ↦
              verifySmart iv k getNonce getSteps getTag isFresh res.1 res.2.1 res.2.2) := by
        simp only [compileRealLogged_perm, bind_assoc]
      rw [hEq]
      refine htot.mono ?_
      simp only [aeadPermCost_perm] at hle ⊢
      omega
    | enc n ad pt =>
      by_cases hseen : n ∈ log.map Prod.fst
      · have hsub : compileRealLogged iv k (.liftBind (.enc n ad pt) cont) log vals =
            compileRealLogged iv k (cont none) log vals :=
          compileRealLogged_enc_of_mem iv k n ad pt cont vals hseen
        rw [hsub]
        exact (ih none log vals).mono (Nat.sub_le _ _)
      · have hq : OracleComp.IsQueryBounded (querySymfrogEncryptLogged iv k n ad pt)
            (symfrogPermCalls ad pt) := by
          let D₁ : OracleComp IdealAEADSpec (Option (FixedBytes pt.length × Tag)) :=
            PFunctor.FreeM.liftBind (IdealAEADQuery.enc n ad pt) fun r ↦ PFunctor.FreeM.pure r
          have hcost₁ : OracleComp.IsCostBounded aeadPermCost D₁ (symfrogPermCalls ad pt) := by
            rw [OracleComp.IsCostBounded.liftBind_iff]
            exact ⟨le_rfl, fun r ↦ OracleComp.IsCostBounded.pure r _⟩
          have h := isQueryBounded_compileRealLogged iv k hcost₁ [] []
          have hcomp :
              compileRealLogged iv k D₁ [] [] =
                (querySymfrogEncryptLogged iv k n ad pt >>= fun r ↦
                  pure (some r.1, [(n, ad, r.1.1.toList, r.1.2)], r.2)) := by
            have hnot : n ∉ ([] : List EncLogEntry).map Prod.fst := by simp
            rw [show D₁ = .liftBind (.enc n ad pt) (fun r ↦ .pure r) from rfl,
              compileRealLogged_enc_of_not_mem _ _ _ _ _ _ _ hnot]
            simp only [compileRealLogged_pure, List.nil_append]
          rw [hcomp] at h
          have hback :
              querySymfrogEncryptLogged iv k n ad pt =
                ((querySymfrogEncryptLogged iv k n ad pt >>= fun r ↦
                  pure (some r.1, [(n, ad, r.1.1.toList, r.1.2)], r.2)) >>= fun x ↦
                    match x.1 with
                    | some p => pure (p, x.2.2)
                    | none => pure (symfrogEncryptFixed id iv k n ad pt, x.2.2)) := by
            simp only [bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
          rw [hback]
          have hb :
              OracleComp.IsQueryBounded
                ((querySymfrogEncryptLogged iv k n ad pt >>= fun r ↦
                  pure (some r.1, [(n, ad, r.1.1.toList, r.1.2)], r.2)) >>= fun x ↦
                    match x.1 with
                    | some p => pure (p, x.2.2)
                    | none => pure (symfrogEncryptFixed id iv k n ad pt, x.2.2))
                (symfrogPermCalls ad pt + 0) := by
            refine h.bind fun x ↦ ?_
            cases x.1 with
            | some p => exact OracleComp.IsCostBounded.pure (p, x.2.2) 0
            | none => exact OracleComp.IsCostBounded.pure _ 0
          exact hb.mono (by omega)
        have htot := hq.bind fun r ↦
          ih (some r.1) ((n, ad, r.1.1.toList, r.1.2) :: log) (vals ++ r.2)
        have hEq :
            (compileRealLogged iv k (.liftBind (.enc n ad pt) cont) log vals >>= fun res ↦
              verifySmart iv k getNonce getSteps getTag isFresh res.1 res.2.1 res.2.2) =
            (querySymfrogEncryptLogged iv k n ad pt >>= fun r ↦
              compileRealLogged iv k (cont (some r.1))
                ((n, ad, r.1.1.toList, r.1.2) :: log) (vals ++ r.2) >>= fun res ↦
                verifySmart iv k getNonce getSteps getTag isFresh res.1 res.2.1 res.2.2) := by
          rw [compileRealLogged_enc_of_not_mem _ _ _ _ _ _ _ hseen, bind_assoc]
        rw [hEq]
        refine htot.mono ?_
        simp only [aeadPermCost_enc] at hle ⊢
        omega

/-- `compileForgeSmart` respects the total permutation-query budget `q`. -/
theorem isQueryBounded_compileForgeSmart {α : Type} (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : IsTotalCostBounded aeadPermCost (fun a ↦ 1 + (getSteps a).length) D q) :
    OracleComp.IsQueryBounded
      (compileForgeSmart iv k getNonce getSteps getTag isFresh D) q :=
  isQueryBounded_compileForgeSmart_aux iv k getNonce getSteps getTag isFresh hcost [] []

/-! ### Exact `evalPerm π` semantics of `compileForgeSmart` -/

private structure RealLogInv (π : Equiv.Perm State) (iv : IV) (k : Key)
    (log : List EncLogEntry) (vals : List State) : Prop where
  len_eq : vals.length = (log.map fun r ↦ symfrogPermCalls r.2.1 r.2.2.1).sum
  entries : ∀ n e baseIdx, logStartIdx log n = some (e, baseIdx) →
    e.1 = n ∧ e.2.2.2 = symfrogTag π iv k e.1 e.2.1 e.2.2.1 ∧
    ∃ hlen : baseIdx + symfrogPermCalls e.2.1 e.2.2.1 ≤ vals.length,
      ∀ j (hj : j ≤ (aeadTranscript e.2.1 e.2.2.1).length),
        vals[baseIdx + j]'(by simp only [symfrogPermCalls] at hlen; omega) =
          runTranscript π (initState π iv k e.1) ((aeadTranscript e.2.1 e.2.2.1).take j)

private theorem realLogInv_nil (π : Equiv.Perm State) (iv : IV) (k : Key) :
    RealLogInv π iv k [] [] where
  len_eq := rfl
  entries _ _ _ h := by simp [logStartIdx] at h

private theorem realLogInv_cons {π : Equiv.Perm State} {iv : IV} {k : Key}
    {log : List EncLogEntry} {vals : List State} (hinv : RealLogInv π iv k log vals)
    (n : Nonce) (ad pt : List Byte) :
    let res := symfrogEncryptFixed π iv k n ad pt
    let entry : EncLogEntry := (n, ad, res.1.toList, res.2)
    let vs := runTranscriptStates π (initState π iv k n) (aeadTranscript ad res.1.toList)
    RealLogInv π iv k (entry :: log) (vals ++ vs) := by
  intro res entry vs
  have hlen_vs : vs.length = symfrogPermCalls ad res.1.toList := by
    simp only [vs, length_runTranscriptStates, symfrogPermCalls_eq_one_add_length]
    omega
  refine
    { len_eq := by
        simp only [List.length_append, hinv.len_eq, hlen_vs, List.map_cons, List.sum_cons, entry]
        omega
      entries := fun n' e baseIdx hlook ↦ ?_ }
  simp only [logStartIdx, entry] at hlook
  split_ifs at hlook with hn
  · cases hlook
    refine ⟨hn, ?_, ⟨by rw [List.length_append, hinv.len_eq, hlen_vs], fun j hj ↦ ?_⟩⟩
    · have htag := symfrogEncrypt_snd_eq_symfrogTag π iv k n ad pt
      simpa only [res, symfrogEncryptFixed_snd, symfrogEncryptFixed_fst_toList] using htag
    · rw [List.getElem_append_right (by rw [hinv.len_eq]; omega)]
      have hsub : (log.map fun r ↦ symfrogPermCalls r.2.1 r.2.2.1).sum + j - vals.length = j := by
        rw [hinv.len_eq]
        omega
      simp only [hsub]
      exact getElem_runTranscriptStates π (initState π iv k n) (aeadTranscript ad res.1.toList) j hj
  · obtain ⟨h1, htag, hlen, hget⟩ := hinv.entries n' e baseIdx hlook
    refine ⟨h1, htag, ⟨by rw [List.length_append]; omega, fun j hj ↦ ?_⟩⟩
    have hlt : baseIdx + j < vals.length := by
      simp only [symfrogPermCalls_eq_one_add_length] at hlen
      omega
    rw [List.getElem_append_left hlt]
    exact hget j hj

private theorem interpret_evalPerm_queryPerm_local (π : Equiv.Perm State) (x : State) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (queryPerm x) = PMF.pure (π x) := by
  simp [queryPerm_eq, OracleComp.interpret_query, evalPerm_forward]

private theorem interpret_evalPerm_queryTranscript_local (π : Equiv.Perm State)
    (s : State) (steps : List TranscriptStep) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q)) (queryTranscript s steps) =
      PMF.pure (runTranscript π s steps) := by
  induction steps generalizing s with
  | nil => simp [queryTranscript_nil, runTranscript_nil]
  | cons step rest ih =>
    simp only [queryTranscript_cons, runTranscript_cons, queryAbsorbStep_eq,
      OracleComp.interpret_bind, interpret_evalPerm_queryPerm_local, monad_bind_eq_bind,
      PMF.pure_bind, absorbStep_eq]
    exact ih _

private theorem runTranscript_append (P : State → State) (s : State)
    (l₁ l₂ : List TranscriptStep) :
    runTranscript P s (l₁ ++ l₂) = runTranscript P (runTranscript P s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [runTranscript_nil]
  | cons step rest ih => simp [runTranscript_cons, ih]

private theorem interpret_evalPerm_verifySmart {α : Type} (π : Equiv.Perm State)
    (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    (hnone_false : ∀ a log e baseIdx,
      isFresh a log = true →
      logStartIdx log (getNonce a) = some (e, baseIdx) →
      firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) = none →
      e.2.2.2 = symfrogTag π iv k e.1 e.2.1 e.2.2.1 →
      tagFromRate (outputTransform (runTranscript π (initState π iv k (getNonce a)) (getSteps a))) ≠
        getTag a)
    {a : α} {log : List EncLogEntry} {vals : List State}
    (hinv : RealLogInv π iv k log vals) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q))
      (verifySmart iv k getNonce getSteps getTag isFresh a log vals) =
    PMF.pure (isFresh a log &&
      decide (tagFromRate
        (outputTransform (runTranscript π (initState π iv k (getNonce a)) (getSteps a))) =
        getTag a)) := by
  unfold verifySmart
  by_cases hfr : isFresh a log = true
  · simp only [hfr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases hlook : logStartIdx log (getNonce a) with
    | none =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
        interpret_evalPerm_queryPerm_local, interpret_evalPerm_queryTranscript_local,
        monad_bind_eq_bind, PMF.pure_bind, initState_eq]
      rfl
    | some p =>
      rcases p with ⟨e, baseIdx⟩
      obtain ⟨h1, htag, hlen, hget⟩ := hinv.entries (getNonce a) e baseIdx hlook
      dsimp only
      cases hdiff : firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) with
      | none =>
        have hne := hnone_false a log e baseIdx hfr hlook hdiff htag
        simp [OracleComp.interpret_pure, hne]
      | some idx =>
        obtain ⟨hidx1, hidx2, hagree, _⟩ := firstDiffIdx_eq_some hdiff
        simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
          interpret_evalPerm_queryTranscript_local, monad_bind_eq_bind, PMF.pure_bind]
        have hlt : baseIdx + idx < vals.length := by
          simp only [symfrogPermCalls_eq_one_add_length] at hlen
          omega
        have hval : vals.getD (baseIdx + idx) (zeroBytes 64, zeroBytes 64) =
            runTranscript π (initState π iv k (getNonce a)) ((getSteps a).take idx) := by
          rw [list_getD_eq_getElem _ _ _ hlt, hget idx (le_of_lt hidx2), h1]
          have htake : (aeadTranscript e.2.1 e.2.2.1).take idx = (getSteps a).take idx := by
            apply List.ext_getElem
            · rw [List.length_take, List.length_take]
              omega
            · intro j hj₁ hj₂
              rw [List.length_take] at hj₁
              simp only [List.getElem_take]
              exact (hagree j (by omega)).symm
          rw [htake]
        rw [hval, ← runTranscript_append, List.take_append_drop]
        rfl
  · have hfr' : isFresh a log = false := Bool.eq_false_iff.mpr hfr
    simp [hfr']

private theorem interpret_evalPerm_compileForgeSmart_aux {α : Type} (π : Equiv.Perm State)
    (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    (hnone_false : ∀ a log e baseIdx,
      isFresh a log = true →
      logStartIdx log (getNonce a) = some (e, baseIdx) →
      firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) = none →
      e.2.2.2 = symfrogTag π iv k e.1 e.2.1 e.2.2.1 →
      tagFromRate (outputTransform (runTranscript π (initState π iv k (getNonce a)) (getSteps a))) ≠
        getTag a)
    (D : OracleComp IdealAEADSpec α) (log : List EncLogEntry) (vals : List State)
    (hinv : RealLogInv π iv k log vals) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q))
      (compileRealLogged iv k D log vals >>= fun res ↦
        verifySmart iv k getNonce getSteps getTag isFresh res.1 res.2.1 res.2.2) =
    (OracleComp.runWith (realAEADOracle iv k π) D log).map fun (a, log') ↦
      isFresh a log' &&
        decide (tagFromRate
          (outputTransform (runTranscript π (initState π iv k (getNonce a)) (getSteps a))) =
          getTag a) := by
  induction D generalizing log vals with
  | pure a =>
    have hrun : OracleComp.runWith (realAEADOracle iv k π) (.pure a) log = PMF.pure (a, log) :=
      OracleComp.runWith_pure _ _ _
    rw [hrun, PMF.pure_map]
    simp only [compileRealLogged_pure, pure_bind]
    exact interpret_evalPerm_verifySmart π iv k getNonce getSteps getTag isFresh hnone_false hinv
  | liftBind qu cont ih =>
    have hbind : PFunctor.FreeM.liftBind qu cont = (OracleComp.query qu >>= cont) := rfl
    conv_rhs => rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
    cases qu with
    | perm pq =>
      simp only [realAEADOracle_perm, PMF.pure_bind]
      rw [compileRealLogged_perm, bind_assoc, OracleComp.interpret_bind,
        OracleComp.interpret_query, monad_bind_eq_bind, PMF.pure_bind]
      exact ih (evalPerm π pq) log vals hinv
    | enc n ad pt =>
      by_cases hseen : n ∈ log.map Prod.fst
      · rw [compileRealLogged_enc_of_mem _ _ _ _ _ _ _ hseen,
          realAEADOracle_enc_of_mem _ _ _ _ _ _ hseen, PMF.pure_bind]
        exact ih none log vals hinv
      · rw [realAEADOracle_enc_of_not_mem _ _ _ _ _ _ hseen, PMF.pure_bind,
          compileRealLogged_enc_of_not_mem _ _ _ _ _ _ _ hseen, bind_assoc,
          OracleComp.interpret_bind, interpret_evalPerm_querySymfrogEncryptLogged,
          monad_bind_eq_bind, PMF.pure_bind]
        exact ih (some (symfrogEncryptFixed π iv k n ad pt)) _ _ (realLogInv_cons hinv n ad pt)

/-- Under `evalPerm π`, `compileForgeSmart` computes the exact real-world forgery outcome. -/
theorem interpret_evalPerm_compileForgeSmart {α : Type} (π : Equiv.Perm State)
    (iv : IV) (k : Key)
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    (hnone_false : ∀ a log e baseIdx,
      isFresh a log = true →
      logStartIdx log (getNonce a) = some (e, baseIdx) →
      firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) = none →
      e.2.2.2 = symfrogTag π iv k e.1 e.2.1 e.2.2.1 →
      tagFromRate (outputTransform (runTranscript π (initState π iv k (getNonce a)) (getSteps a))) ≠
        getTag a)
    (D : OracleComp IdealAEADSpec α) :
    OracleComp.interpret (fun q ↦ PMF.pure (evalPerm π q))
      (compileForgeSmart iv k getNonce getSteps getTag isFresh D) =
    (OracleComp.runWith (realAEADOracle iv k π) D []).map fun (a, log) ↦
      isFresh a log &&
        decide (tagFromRate
          (outputTransform (runTranscript π (initState π iv k (getNonce a)) (getSteps a))) =
          getTag a) :=
  interpret_evalPerm_compileForgeSmart_aux π iv k getNonce getSteps getTag isFresh hnone_false
    D [] [] (realLogInv_nil π iv k)

/-! ### Shadow verification extension and schedule validity -/

/-- Extra internal call specs appended during smart forgery verification. -/
@[expose] def extSpecs {α : Type} (getNonce : α → Nonce) (getSteps : α → List TranscriptStep)
    (isFresh : α → List EncLogEntry → Bool)
    (a : α) (log : List EncLogEntry) (st : TranscriptState) : List RawCallSpec :=
  if !isFresh a log then []
  else
    match logStartIdx log (getNonce a) with
    | none =>
      ⟨.init (getNonce a), none⟩ ::
        chainTranscriptSpecs st.rawCalls.length (st.rawCalls.length + 1) (getSteps a)
    | some (e, baseIdx) =>
      match firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) with
      | none => []
      | some idx =>
        chainTranscriptSpecs (baseIdx + idx) st.rawCalls.length ((getSteps a).drop idx)

/-- `extSpecs` is empty when the attempt is not fresh. -/
theorem extSpecs_of_not_fresh {α : Type} (getNonce : α → Nonce)
    (getSteps : α → List TranscriptStep) (isFresh : α → List EncLogEntry → Bool)
    {a : α} {log : List EncLogEntry} (st : TranscriptState) (h : isFresh a log = false) :
    extSpecs getNonce getSteps isFresh a log st = [] := by
  simp [extSpecs, h]

/-- `extSpecs` for a fresh attempt on an unseen nonce. -/
theorem extSpecs_of_fresh_none {α : Type} (getNonce : α → Nonce)
    (getSteps : α → List TranscriptStep) (isFresh : α → List EncLogEntry → Bool)
    {a : α} {log : List EncLogEntry} (st : TranscriptState)
    (hfr : isFresh a log = true) (hlook : logStartIdx log (getNonce a) = none) :
    extSpecs getNonce getSteps isFresh a log st =
      ⟨.init (getNonce a), none⟩ ::
        chainTranscriptSpecs st.rawCalls.length (st.rawCalls.length + 1) (getSteps a) := by
  simp [extSpecs, hfr, hlook]

/-- `extSpecs` for a fresh same-nonce attempt with no divergence index. -/
theorem extSpecs_of_fresh_some_none {α : Type} (getNonce : α → Nonce)
    (getSteps : α → List TranscriptStep) (isFresh : α → List EncLogEntry → Bool)
    {a : α} {log : List EncLogEntry} (st : TranscriptState) {e : EncLogEntry} {baseIdx : ℕ}
    (hfr : isFresh a log = true) (hlook : logStartIdx log (getNonce a) = some (e, baseIdx))
    (hdiff : firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) = none) :
    extSpecs getNonce getSteps isFresh a log st = [] := by
  simp [extSpecs, hfr, hlook, hdiff]

/-- `extSpecs` for a fresh same-nonce attempt diverging at `idx`. -/
theorem extSpecs_of_fresh_some_some {α : Type} (getNonce : α → Nonce)
    (getSteps : α → List TranscriptStep) (isFresh : α → List EncLogEntry → Bool)
    {a : α} {log : List EncLogEntry} (st : TranscriptState) {e : EncLogEntry} {baseIdx idx : ℕ}
    (hfr : isFresh a log = true) (hlook : logStartIdx log (getNonce a) = some (e, baseIdx))
    (hdiff : firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) = some idx) :
    extSpecs getNonce getSteps isFresh a log st =
      chainTranscriptSpecs (baseIdx + idx) st.rawCalls.length ((getSteps a).drop idx) := by
  simp [extSpecs, hfr, hlook, hdiff]

/-- Shadow forgery outcome computed from the final unobserved verification call output. -/
@[expose] def forgePred {α : Type} (getNonce : α → Nonce) (getSteps : α → List TranscriptStep)
    (getTag : α → Tag) (isFresh : α → List EncLogEntry → Bool)
    (a : α) (log : List EncLogEntry) (st : TranscriptState) (allVals : List State) : Bool :=
  let ext := extSpecs getNonce getSteps isFresh a log st
  if ext.isEmpty then false
  else
    let lastIdx := st.rawCalls.length + ext.length - 1
    decide (tagFromRate (outputTransform (allVals.getD lastIdx (zeroBytes 64, zeroBytes 64))) =
      getTag a)

/-- `forgePred` returns `false` whenever `extSpecs` is empty. -/
theorem forgePred_of_isEmpty {α : Type} (getNonce : α → Nonce)
    (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    {a : α} {log : List EncLogEntry} {st : TranscriptState} (allVals : List State)
    (h : (extSpecs getNonce getSteps isFresh a log st).isEmpty = true) :
    forgePred getNonce getSteps getTag isFresh a log st allVals = false := by
  simp [forgePred, h]

/-- `forgePred` checks the tag at the final verification index when `extSpecs` is non-empty. -/
theorem forgePred_of_not_isEmpty {α : Type} (getNonce : α → Nonce)
    (getSteps : α → List TranscriptStep) (getTag : α → Tag)
    (isFresh : α → List EncLogEntry → Bool)
    {a : α} {log : List EncLogEntry} {st : TranscriptState} (allVals : List State)
    (h : (extSpecs getNonce getSteps isFresh a log st).isEmpty = false) :
    forgePred getNonce getSteps getTag isFresh a log st allVals =
      decide (tagFromRate
        (outputTransform
          (allVals.getD
            (st.rawCalls.length + (extSpecs getNonce getSteps isFresh a log st).length - 1)
            (zeroBytes 64, zeroBytes 64))) =
        getTag a) := by
  simp [forgePred, h]

/-- Joint shadow distribution for smart forgery verification. -/
@[expose] noncomputable def shadowForgeRun {α : Type}
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep)
    (isFresh : α → List EncLogEntry → Bool)
    (D : OracleComp IdealAEADSpec α) :
    PMF (Key × (α × List EncLogEntry) × TranscriptState × List State) :=
  (PMF.uniformOfFintype Key).bind fun k ↦
    (idealTranscriptRun D).bind fun ((a, log), st) ↦
      (sampleVals (st.rawCalls ++ extSpecs getNonce getSteps isFresh a log st)).map fun allVals ↦
        (k, (a, log), st, allVals)

/-- Expansion of `shadowForgeRun`. -/
theorem shadowForgeRun_eq {α : Type}
    (getNonce : α → Nonce) (getSteps : α → List TranscriptStep)
    (isFresh : α → List EncLogEntry → Bool) (D : OracleComp IdealAEADSpec α) :
    shadowForgeRun getNonce getSteps isFresh D =
      (PMF.uniformOfFintype Key).bind fun k ↦
        (idealTranscriptRun D).bind fun ((a, log), st) ↦
          (sampleVals (st.rawCalls ++ extSpecs getNonce getSteps isFresh a log st)).map
            fun allVals ↦ (k, (a, log), st, allVals) := rfl

/-- Trace-sum invariant tying `logStartIdx` directly to `st.encStarts` and `st.rawCalls.length`. -/
structure EncStartsSumInv (log : List EncLogEntry) (st : TranscriptState) : Prop where
  /-- Flat internal call count equals the sum of `symfrogPermCalls` over logged encryptions. -/
  len_eq : st.rawCalls.length = (log.map fun r ↦ symfrogPermCalls r.2.1 r.2.2.1).sum
  /-- Every entry found by `logStartIdx` is present in `st.encStarts` with the exact same index. -/
  lookup_mem : ∀ n e baseIdx, logStartIdx log n = some (e, baseIdx) → (e, baseIdx) ∈ st.encStarts

/-- Support invariant for `idealTranscriptOracle` under a total-cost-bounded adversary `D`. -/
theorem runWith_idealTranscriptOracle_total {α : Type} {outCost : α → ℕ}
    {D : OracleComp IdealAEADSpec α} {q : ℕ}
    (hcost : IsTotalCostBounded aeadPermCost outCost D q) :
    ∀ (log : List EncLogEntry) (st : TranscriptState) (a : α) (log' : List EncLogEntry)
      (st' : TranscriptState),
      TransStateInv log st →
      EncStartsSumInv log st →
      (a, (log', st')) ∈ (OracleComp.runWith idealTranscriptOracle D (log, st)).support →
      TransStateInv log' st' ∧ EncStartsSumInv log' st' ∧
        (st'.directs.length - st.directs.length) + (st'.rawCalls.length - st.rawCalls.length) +
          outCost a ≤ q := by
  induction hcost with
  | pure a ha =>
    intro log st a' log' st' hinv hsum hmem
    have hrun : OracleComp.runWith idealTranscriptOracle (.pure a) (log, st) =
        PMF.pure (a, (log, st)) := OracleComp.runWith_pure _ _ _
    rw [hrun, PMF.mem_support_pure_iff] at hmem
    cases hmem
    exact ⟨hinv, hsum, by omega⟩
  | liftBind qu cont hle _ ih =>
    intro log st a' log' st' hinv hsum hmem
    have hbind : PFunctor.FreeM.liftBind qu cont = (OracleComp.query qu >>= cont) := rfl
    rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨y, log₁, st₁⟩, hq, hcont⟩
    cases qu with
    | perm pq =>
      simp only [idealTranscriptOracle_perm, PMF.mem_support_map_iff] at hq
      rcases hq with ⟨⟨ans, dirCache'⟩, _, hEq⟩
      cases hEq
      have hinv₁ : TransStateInv log
          ⟨⟨st.rawCalls.length, pq, PermQuery.toCacheEntry ⟨pq, ans⟩⟩ :: st.directs,
            dirCache', st.rawCalls, st.encStarts⟩ :=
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
      have hsum₁ : EncStartsSumInv log
          ⟨⟨st.rawCalls.length, pq, PermQuery.toCacheEntry ⟨pq, ans⟩⟩ :: st.directs,
            dirCache', st.rawCalls, st.encStarts⟩ :=
        { len_eq := hsum.len_eq
          lookup_mem := hsum.lookup_mem }
      obtain ⟨hinv', hsum', hbud⟩ := ih ans log _ a' log' st' hinv₁ hsum₁ hcont
      obtain ⟨_, ⟨extra, hraw'⟩, hdir_le⟩ :=
        runWith_idealTranscriptOracle_extends (cont ans) hinv₁ hcont
      simp only [List.length_cons] at hbud hdir_le
      have hraw_le : st.rawCalls.length ≤ st'.rawCalls.length := by rw [hraw']; simp
      simp only [aeadPermCost_perm] at hle hbud
      exact ⟨hinv', hsum', by omega⟩
    | enc n ad pt =>
      by_cases hseen : n ∈ log.map Prod.fst
      · rw [idealTranscriptOracle_enc_of_mem _ _ _ _ hseen] at hq
        simp only [PMF.mem_support_pure_iff] at hq
        cases hq
        obtain ⟨hinv', hsum', hbud⟩ := ih none log st a' log' st' hinv hsum hcont
        exact ⟨hinv', hsum', by omega⟩
      · rw [idealTranscriptOracle_enc_of_not_mem _ _ _ _ hseen] at hq
        simp only [PMF.mem_support_map_iff] at hq
        rcases hq with ⟨⟨res, specs⟩, hsh, hEq⟩
        cases hEq
        let entry : EncLogEntry := (n, ad, res.1.toList, res.2)
        let st₁ : TranscriptState :=
          ⟨st.directs, st.dirCache, st.rawCalls ++ specs,
            (entry, st.rawCalls.length) :: st.encStarts⟩
        have hinv₁ := transStateInv_step_enc hinv hseen hsh
        obtain ⟨hlen_specs, _, _⟩ := shadowSymfrogEncrypt_specs hsh
        have hlen_res : res.1.toList.length = pt.length := FixedBytes.length_toList res.1
        have hcalls_eq : symfrogPermCalls ad res.1.toList = symfrogPermCalls ad pt := by
          simp only [symfrogPermCalls_eq, hlen_res]
        have hsum₁ : EncStartsSumInv (entry :: log) st₁ :=
          { len_eq := by
              simp only [st₁, List.length_append, hsum.len_eq, hlen_specs, List.map_cons,
                List.sum_cons, entry, hcalls_eq]
              omega
            lookup_mem := fun n' e baseIdx hlook ↦ by
              simp only [logStartIdx, entry] at hlook
              split_ifs at hlook with hn
              · cases hlook
                rw [← hsum.len_eq]
                exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hsum.lookup_mem n' e baseIdx hlook) }
        obtain ⟨hinv', hsum', hbud⟩ :=
          ih (some res) (entry :: log) st₁ a' log' st' hinv₁ hsum₁ hcont
        obtain ⟨_, ⟨extra, hraw'⟩, hdir_le⟩ :=
          runWith_idealTranscriptOracle_extends (cont (some res)) hinv₁ hcont
        have hraw_le : st.rawCalls.length + specs.length ≤ st'.rawCalls.length := by
          rw [hraw']
          simp
        simp only [st₁, List.length_append, hlen_specs] at hbud hdir_le hraw_le
        simp only [aeadPermCost_enc] at hle hbud
        exact ⟨hinv', hsum', by omega⟩

private theorem chainTranscriptSpecs_getElem (predIdx baseIdx : ℕ) (steps : List TranscriptStep)
    (k : ℕ) (hk : k < steps.length) :
    (chainTranscriptSpecs predIdx baseIdx steps)[k]'(by
        rw [length_chainTranscriptSpecs]; exact hk) =
      ⟨.chain (if k = 0 then predIdx else baseIdx + k - 1) (steps[k]'hk).1 (steps[k]'hk).2,
        none⟩ := by
  induction steps generalizing predIdx baseIdx k with
  | nil => exact (Nat.not_lt_zero k hk).elim
  | cons step rest ih =>
    cases k with
    | zero => simp [chainTranscriptSpecs_cons]
    | succ k' =>
      simp only [chainTranscriptSpecs_cons, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
      rw [ih baseIdx (baseIdx + 1) k' (by simpa using hk)]
      cases k' with
      | zero => simp
      | succ k'' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        congr 2
        omega

private theorem callsClosed_append_chainTranscriptSpecs {raws : List RawCallSpec}
    (hclosed : CallsClosed raws) {predIdx : ℕ} (hpred : predIdx < raws.length)
    (steps : List TranscriptStep) :
    CallsClosed (raws ++ chainTranscriptSpecs predIdx raws.length steps) := by
  intro i hi p blk ds hinp
  by_cases hlt : i < raws.length
  · rw [List.getElem_append_left hlt] at hinp
    exact hclosed i hlt p blk ds hinp
  · rw [List.getElem_append_right (by omega)] at hinp
    have hk : i - raws.length < steps.length := by
      simp only [List.length_append, length_chainTranscriptSpecs] at hi
      omega
    rw [chainTranscriptSpecs_getElem predIdx raws.length steps (i - raws.length) hk] at hinp
    injection hinp with hp _ _
    split_ifs at hp <;> omega

private theorem validCallSchedule_append_nil {raws : List RawCallSpec}
    (hclosed : CallsClosed raws) (hvalid : ValidCallSchedule (toCallSchedule raws hclosed))
    (hclosed' : CallsClosed (raws ++ [])) :
    ValidCallSchedule (toCallSchedule (raws ++ []) hclosed') := by
  revert hclosed'
  rw [List.append_nil]
  intro _
  exact hvalid

/-- Extending a transcript satisfying `TransStateInv` and `EncStartsSumInv` by `extSpecs`
preserves `CallsClosed` and `ValidCallSchedule`, keeps all new calls unobserved, stays within
`1 + (getSteps a).length` new calls, and ensures an `Init` call exists whenever nonempty. -/
theorem validCallSchedule_extSpecs {α : Type} (getNonce : α → Nonce)
    (getSteps : α → List TranscriptStep) (isFresh : α → List EncLogEntry → Bool)
    {a : α} {log : List EncLogEntry} {st : TranscriptState}
    (hinv : TransStateInv log st) (hsum : EncStartsSumInv log st) :
    let ext := extSpecs getNonce getSteps isFresh a log st
    ∃ hclosed : CallsClosed (st.rawCalls ++ ext),
      ValidCallSchedule (toCallSchedule (st.rawCalls ++ ext) hclosed) ∧
      ext.length ≤ 1 + (getSteps a).length ∧
      (∀ i (hi : i < ext.length), (ext[i]'hi).observedOut = none) ∧
      ((st.rawCalls ++ ext).length = 0 ∨
        ∃ j : Fin (st.rawCalls ++ ext).length,
          ((toCallSchedule (st.rawCalls ++ ext) hclosed j).input).isInit = true) := by
  intro ext
  have hhead_pos : ∀ (extra : List RawCallSpec), 0 < st.rawCalls.length →
      ∀ (hclosed : CallsClosed (st.rawCalls ++ extra)),
        ∃ j : Fin (st.rawCalls ++ extra).length,
          ((toCallSchedule (st.rawCalls ++ extra) hclosed j).input).isInit = true := by
    intro extra hpos hclosed
    obtain ⟨n₀, hn₀⟩ := hinv.head_init hpos
    refine ⟨⟨0, by simp; omega⟩, ?_⟩
    have h0 : ((st.rawCalls ++ extra)[0]'(by simp; omega)).input = .init n₀ := by
      rw [List.getElem_append_left hpos]
      exact hn₀
    rw [(toCallSchedule_input_eq_init_iff (st.rawCalls ++ extra) hclosed ⟨0, by simp; omega⟩
      n₀).mpr h0]
    rfl
  dsimp only [ext]
  by_cases hfr : isFresh a log = true
  · cases hlook : logStartIdx log (getNonce a) with
    | none =>
      have hnotmem : getNonce a ∉ log.map Prod.fst :=
        (logStartIdx_eq_none_iff log (getNonce a)).mp hlook
      let specInit : RawCallSpec := ⟨.init (getNonce a), none⟩
      let restSpecs := chainTranscriptSpecs st.rawCalls.length (st.rawCalls.length + 1) (getSteps a)
      have hext_eq : extSpecs getNonce getSteps isFresh a log st = specInit :: restSpecs := by
        simp [extSpecs, hfr, hlook, specInit, restSpecs]
      rw [hext_eq]
      have hclosed1 : CallsClosed (st.rawCalls ++ [specInit]) :=
        callsClosed_append_singleton hinv.closed (fun _ _ _ h ↦ by cases h)
      have hclosed_all : CallsClosed (st.rawCalls ++ specInit :: restSpecs) := by
        have h2 := callsClosed_append_chainTranscriptSpecs hclosed1
          (by simp : st.rawCalls.length < (st.rawCalls ++ [specInit]).length) (getSteps a)
        simpa only [List.append_assoc, List.singleton_append, List.length_append,
          List.length_singleton, restSpecs] using h2
      have hobs : ∀ i (hi : i < (specInit :: restSpecs).length),
          ((specInit :: restSpecs)[i]'hi).observedOut = none := by
        intro i hi
        cases i with
        | zero => rfl
        | succ k =>
          have hk : k < (getSteps a).length := by simpa [restSpecs] using hi
          simp [restSpecs, chainTranscriptSpecs_getElem _ _ _ k hk]
      have hget_new : ∀ i (hi : i < (st.rawCalls ++ specInit :: restSpecs).length),
          st.rawCalls.length ≤ i →
          if i = st.rawCalls.length then
            ((st.rawCalls ++ specInit :: restSpecs)[i]'hi) = specInit
          else
            ∃ (k : ℕ) (hk : k < (getSteps a).length),
              i = st.rawCalls.length + 1 + k ∧
              ((st.rawCalls ++ specInit :: restSpecs)[i]'hi) =
                ⟨.chain (st.rawCalls.length + k) ((getSteps a)[k]'hk).1 ((getSteps a)[k]'hk).2,
                  none⟩ := by
        intro i hi hge
        split_ifs with heq
        · subst heq
          rw [List.getElem_append_right le_rfl]
          simp
        · let k := i - st.rawCalls.length - 1
          have hk : k < (getSteps a).length := by
            simp only [List.length_append, List.length_cons, length_chainTranscriptSpecs,
              restSpecs] at hi
            omega
          refine ⟨k, hk, by omega, ?_⟩
          rw [List.getElem_append_right hge]
          have hsub : i - st.rawCalls.length = k + 1 := by omega
          simp only [hsub, List.getElem_cons_succ, restSpecs,
            chainTranscriptSpecs_getElem st.rawCalls.length (st.rawCalls.length + 1) _ k hk]
          by_cases hk0 : k = 0
          · simp [hk0]
          · simp only [hk0, ↓reduceIte]
            congr 2
            omega
      refine ⟨hclosed_all, ?_, by simp [restSpecs], hobs, ?_⟩
      · refine
          { init_unobserved := fun idx n h ↦ ?_
            init_nonce_distinct := fun idx₁ idx₂ n₁ n₂ hne h₁ h₂ ↦ ?_
            chain_same_pred_distinct := fun idx₁ idx₂ p blk₁ ds₁ blk₂ ds₂ hne h₁ h₂ ↦ ?_ }
        · rw [toCallSchedule_observedOut]
          rw [toCallSchedule_input_eq_init_iff] at h
          by_cases hlt : idx.val < st.rawCalls.length
          · rw [List.getElem_append_left hlt] at h ⊢
            exact (hinv.init_props idx.val hlt n h).1
          · rw [List.getElem_append_right (by omega)]
            exact hobs (idx.val - st.rawCalls.length) (by
              have := idx.isLt; simp only [List.length_append] at this; omega)
        · rw [toCallSchedule_input_eq_init_iff] at h₁ h₂
          by_cases hlt1 : idx₁.val < st.rawCalls.length <;>
            by_cases hlt2 : idx₂.val < st.rawCalls.length
          · rw [List.getElem_append_left hlt1] at h₁
            rw [List.getElem_append_left hlt2] at h₂
            exact hinv.init_distinct idx₁.val idx₂.val hlt1 hlt2 (Fin.val_ne_of_ne hne) _ _ h₁ h₂
          · rw [List.getElem_append_left hlt1] at h₁
            have hnew := hget_new idx₂.val idx₂.isLt (by omega)
            split_ifs at hnew with heq2
            · rw [hnew] at h₂
              cases h₂
              intro hEq
              exact hnotmem (hEq ▸ (hinv.init_props idx₁.val hlt1 n₁ h₁).2)
            · rcases hnew with ⟨k, hk, _, hspec⟩
              rw [hspec] at h₂
              cases h₂
          · rw [List.getElem_append_left hlt2] at h₂
            have hnew := hget_new idx₁.val idx₁.isLt (by omega)
            split_ifs at hnew with heq1
            · rw [hnew] at h₁
              cases h₁
              intro hEq
              exact hnotmem (hEq.symm ▸ (hinv.init_props idx₂.val hlt2 n₂ h₂).2)
            · rcases hnew with ⟨k, hk, _, hspec⟩
              rw [hspec] at h₁
              cases h₁
          · have hnew1 := hget_new idx₁.val idx₁.isLt (by omega)
            have hnew2 := hget_new idx₂.val idx₂.isLt (by omega)
            split_ifs at hnew1 with heq1
            · split_ifs at hnew2 with heq2
              · exact absurd (Fin.ext (heq1.trans heq2.symm)) hne
              · rcases hnew2 with ⟨_, _, _, hspec⟩; rw [hspec] at h₂; cases h₂
            · rcases hnew1 with ⟨_, _, _, hspec⟩; rw [hspec] at h₁; cases h₁
        · rw [toCallSchedule_input_eq_chain_iff] at h₁ h₂
          by_cases hlt1 : idx₁.val < st.rawCalls.length <;>
            by_cases hlt2 : idx₂.val < st.rawCalls.length
          · rw [List.getElem_append_left hlt1] at h₁
            rw [List.getElem_append_left hlt2] at h₂
            exact (hinv.chain_pred_unique idx₁.val idx₂.val hlt1 hlt2 (Fin.val_ne_of_ne hne)
              p.val blk₁ ds₁ blk₂ ds₂ h₁ h₂).elim
          · rw [List.getElem_append_left hlt1] at h₁
            have hp_lt := hinv.closed idx₁.val hlt1 p.val blk₁ ds₁ h₁
            have hnew := hget_new idx₂.val idx₂.isLt (by omega)
            split_ifs at hnew with heq2
            · rw [hnew] at h₂; cases h₂
            · rcases hnew with ⟨k, hk, _, hspec⟩
              rw [hspec] at h₂
              injection h₂ with hpeq' _ _
              omega
          · rw [List.getElem_append_left hlt2] at h₂
            have hp_lt := hinv.closed idx₂.val hlt2 p.val blk₂ ds₂ h₂
            have hnew := hget_new idx₁.val idx₁.isLt (by omega)
            split_ifs at hnew with heq1
            · rw [hnew] at h₁; cases h₁
            · rcases hnew with ⟨k, hk, _, hspec⟩
              rw [hspec] at h₁
              injection h₁ with hpeq' _ _
              omega
          · have hnew1 := hget_new idx₁.val idx₁.isLt (by omega)
            have hnew2 := hget_new idx₂.val idx₂.isLt (by omega)
            split_ifs at hnew1 with heq1
            · rw [hnew1] at h₁; cases h₁
            · split_ifs at hnew2 with heq2
              · rw [hnew2] at h₂; cases h₂
              · rcases hnew1 with ⟨k₁, _, hik₁, hspec1⟩
                rcases hnew2 with ⟨k₂, _, hik₂, hspec2⟩
                rw [hspec1] at h₁; rw [hspec2] at h₂
                injection h₁ with h1' _ _
                injection h₂ with h2' _ _
                exact absurd (Fin.ext (by omega)) hne
      · refine Or.inr ⟨⟨st.rawCalls.length, by simp⟩, ?_⟩
        have hinit : ((st.rawCalls ++ specInit :: restSpecs)[st.rawCalls.length]'(by simp)).input =
            .init (getNonce a) := by
          rw [List.getElem_append_right le_rfl]
          simp [specInit]
        rw [(toCallSchedule_input_eq_init_iff (st.rawCalls ++ specInit :: restSpecs) hclosed_all
          ⟨st.rawCalls.length, by simp⟩ (getNonce a)).mpr hinit]
        rfl
    | some p =>
      rcases p with ⟨e, baseIdx⟩
      have hmem_es : (e, baseIdx) ∈ st.encStarts := hsum.lookup_mem (getNonce a) e baseIdx hlook
      obtain ⟨hlen_sl, _, hstep_sl⟩ := hinv.enc_slices (e, baseIdx) hmem_es
      cases hdiff : firstDiffIdx (getSteps a) (aeadTranscript e.2.1 e.2.2.1) with
      | none =>
        have hext_eq : extSpecs getNonce getSteps isFresh a log st = [] := by
          simp [extSpecs, hfr, hlook, hdiff]
        rw [hext_eq]
        have hclosed_all : CallsClosed (st.rawCalls ++ []) := by simpa using hinv.closed
        refine ⟨hclosed_all,
          validCallSchedule_append_nil hinv.closed (transStateInv_validCallSchedule hinv)
            hclosed_all,
          by simp, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩
        by_cases hpos : 0 < st.rawCalls.length
        · exact Or.inr (hhead_pos [] hpos hclosed_all)
        · exact Or.inl (by simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hpos)])
      | some idx =>
        obtain ⟨hidx1, hidx2, _, hdiff_ne⟩ := firstDiffIdx_eq_some hdiff
        have hpred_lt : baseIdx + idx < st.rawCalls.length := by
          simp only [symfrogPermCalls_eq_one_add_length] at hlen_sl
          omega
        let suf := (getSteps a).drop idx
        let ext' := chainTranscriptSpecs (baseIdx + idx) st.rawCalls.length suf
        have hext_eq : extSpecs getNonce getSteps isFresh a log st = ext' := by
          simp [extSpecs, hfr, hlook, hdiff, ext', suf]
        rw [hext_eq]
        have hclosed_all : CallsClosed (st.rawCalls ++ ext') :=
          callsClosed_append_chainTranscriptSpecs hinv.closed hpred_lt suf
        have hobs : ∀ i (hi : i < ext'.length), (ext'[i]'hi).observedOut = none := by
          intro i hi
          have hk : i < suf.length := by simpa [ext'] using hi
          simp [ext', chainTranscriptSpecs_getElem _ _ _ i hk]
        refine ⟨hclosed_all, ?_, by simp [ext', suf]; omega, hobs, ?_⟩
        · refine
            { init_unobserved := fun idx' n h ↦ ?_
              init_nonce_distinct := fun idx₁ idx₂ n₁ n₂ hne h₁ h₂ ↦ ?_
              chain_same_pred_distinct := fun idx₁ idx₂ p blk₁ ds₁ blk₂ ds₂ hne h₁ h₂ ↦ ?_ }
          · rw [toCallSchedule_observedOut]
            rw [toCallSchedule_input_eq_init_iff] at h
            by_cases hlt : idx'.val < st.rawCalls.length
            · rw [List.getElem_append_left hlt] at h ⊢
              exact (hinv.init_props idx'.val hlt n h).1
            · rw [List.getElem_append_right (by omega)] at h
              have hk : idx'.val - st.rawCalls.length < suf.length := by
                have := idx'.isLt
                simp only [List.length_append, ext', length_chainTranscriptSpecs] at this
                omega
              rw [chainTranscriptSpecs_getElem _ _ _ _ hk] at h
              cases h
          · rw [toCallSchedule_input_eq_init_iff] at h₁ h₂
            have hlt1 : idx₁.val < st.rawCalls.length := by
              by_contra hge
              rw [List.getElem_append_right (by omega)] at h₁
              have hk : idx₁.val - st.rawCalls.length < suf.length := by
                have := idx₁.isLt
                simp only [List.length_append, ext', length_chainTranscriptSpecs] at this
                omega
              rw [chainTranscriptSpecs_getElem _ _ _ _ hk] at h₁
              cases h₁
            have hlt2 : idx₂.val < st.rawCalls.length := by
              by_contra hge
              rw [List.getElem_append_right (by omega)] at h₂
              have hk : idx₂.val - st.rawCalls.length < suf.length := by
                have := idx₂.isLt
                simp only [List.length_append, ext', length_chainTranscriptSpecs] at this
                omega
              rw [chainTranscriptSpecs_getElem _ _ _ _ hk] at h₂
              cases h₂
            rw [List.getElem_append_left hlt1] at h₁
            rw [List.getElem_append_left hlt2] at h₂
            exact hinv.init_distinct idx₁.val idx₂.val hlt1 hlt2 (Fin.val_ne_of_ne hne) _ _ h₁ h₂
          · rw [toCallSchedule_input_eq_chain_iff] at h₁ h₂
            have hcheck_cross : ∀ (oldIdx newIdx : ℕ) (hold : oldIdx < st.rawCalls.length)
                (hnew : st.rawCalls.length ≤ newIdx)
                (hnew_lt : newIdx < (st.rawCalls ++ ext').length)
                (bo do_ bn dn : _),
                (st.rawCalls[oldIdx]'hold).input = .chain p.val bo do_ →
                ((st.rawCalls ++ ext')[newIdx]'hnew_lt).input = .chain p.val bn dn →
                (bo, do_) ≠ (bn, dn) := by
              intro oldIdx newIdx hold hnew hnew_lt bo do_ bn dn hpo hpn
              have hp_lt := hinv.closed oldIdx hold p.val bo do_ hpo
              rw [List.getElem_append_right hnew] at hpn
              have hk : newIdx - st.rawCalls.length < suf.length := by
                simp only [List.length_append, ext', length_chainTranscriptSpecs] at hnew_lt
                omega
              rw [chainTranscriptSpecs_getElem _ _ _ _ hk] at hpn
              injection hpn with hpp hbn hdn
              split_ifs at hpp with hk0
              · have hstep_old := hstep_sl idx hidx2
                have hold_eq : oldIdx = baseIdx + idx + 1 := by
                  by_contra hne_old
                  exact hinv.chain_pred_unique oldIdx (baseIdx + idx + 1) hold
                    (by simp only [symfrogPermCalls_eq_one_add_length] at hlen_sl; omega) hne_old
                    (baseIdx + idx) bo do_ _ _ (hpp ▸ hpo) hstep_old
                subst hold_eq
                rw [hstep_old] at hpo
                injection hpo with _ hbo hdo
                have hsuf0 : suf[newIdx - st.rawCalls.length]'hk = (getSteps a)[idx]'hidx1 := by
                  simp [suf, hk0]
                rw [hsuf0] at hbn hdn
                intro hpair
                injection hpair with h1' h2'
                apply hdiff_ne
                exact Prod.ext (hbn.trans h1'.symm |>.trans hbo.symm)
                  (hdn.trans h2'.symm |>.trans hdo.symm)
              · omega
            by_cases hlt1 : idx₁.val < st.rawCalls.length <;>
              by_cases hlt2 : idx₂.val < st.rawCalls.length
            · rw [List.getElem_append_left hlt1] at h₁
              rw [List.getElem_append_left hlt2] at h₂
              exact (hinv.chain_pred_unique idx₁.val idx₂.val hlt1 hlt2 (Fin.val_ne_of_ne hne)
                p.val blk₁ ds₁ blk₂ ds₂ h₁ h₂).elim
            · rw [List.getElem_append_left hlt1] at h₁
              exact hcheck_cross idx₁.val idx₂.val hlt1 (by omega) idx₂.isLt blk₁ ds₁ blk₂ ds₂ h₁ h₂
            · rw [List.getElem_append_left hlt2] at h₂
              exact (hcheck_cross idx₂.val idx₁.val hlt2 (by omega) idx₁.isLt blk₂ ds₂ blk₁ ds₁
                h₂ h₁).symm
            · rw [List.getElem_append_right (by omega)] at h₁
              rw [List.getElem_append_right (by omega)] at h₂
              have hk1 : idx₁.val - st.rawCalls.length < suf.length := by
                have := idx₁.isLt
                simp only [List.length_append, ext', length_chainTranscriptSpecs] at this
                omega
              have hk2 : idx₂.val - st.rawCalls.length < suf.length := by
                have := idx₂.isLt
                simp only [List.length_append, ext', length_chainTranscriptSpecs] at this
                omega
              rw [chainTranscriptSpecs_getElem _ _ _ _ hk1] at h₁
              rw [chainTranscriptSpecs_getElem _ _ _ _ hk2] at h₂
              injection h₁ with h1' _ _
              injection h₂ with h2' _ _
              split_ifs at h1' with c1 <;> split_ifs at h2' with c2
              · exact absurd (Fin.ext (by omega)) hne
              · omega
              · omega
              · exact absurd (Fin.ext (by omega)) hne
        · exact Or.inr (hhead_pos ext' (by omega) hclosed_all)
  · have hfr' : isFresh a log = false := Bool.eq_false_iff.mpr hfr
    have hext_eq : extSpecs getNonce getSteps isFresh a log st = [] := by
      simp [extSpecs, hfr']
    rw [hext_eq]
    have hclosed_all : CallsClosed (st.rawCalls ++ []) := by simpa using hinv.closed
    refine ⟨hclosed_all,
      validCallSchedule_append_nil hinv.closed (transStateInv_validCallSchedule hinv) hclosed_all,
      by simp, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩
    by_cases hpos : 0 < st.rawCalls.length
    · exact Or.inr (hhead_pos [] hpos hclosed_all)
    · exact Or.inl (by simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hpos)])

end Papers.arxiv_2602_17900
