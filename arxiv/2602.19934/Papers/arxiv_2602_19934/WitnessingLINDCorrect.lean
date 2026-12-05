module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.WitnessingLINDModel
import Mathlib.Tactic.FinCases

/-!
# Correctness and History-Prefix Provenance of the Sequential Student Interpreter

This module proves trace monotonicity, soundness relative to `pvSeqNatStructure`, and
history-prefix query provenance for the dynamic-cursor interpreter `evalStageFunc` / `evalSeqTerm`
(`WitnessingLINDModel.lean`).
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity FirstOrder FirstOrder.Language

theorem traceStep_refl {i : ℕ} (tBound : PVFunc i 2) (x₀ : ℕ)
    (hist : List (List (List Bool))) (st : SeqEvalState) :
    TraceStep tBound x₀ hist st st :=
  ⟨le_rfl, ⟨[], by simp, Nat.zero_le _, fun _ h => by simp at h, fun _ _ => by simp⟩,
    fun _ => rfl, fun _ => by omega⟩

theorem traceStep_trans {i : ℕ} {tBound : PVFunc i 2} {x₀ : ℕ}
    {hist : List (List (List Bool))} {s₁ s₂ s₃ : SeqEvalState}
    (h12 : TraceStep tBound x₀ hist s₁ s₂) (h23 : TraceStep tBound x₀ hist s₂ s₃) :
    TraceStep tBound x₀ hist s₁ s₃ := by
  rcases h12 with ⟨hle12, ⟨suf1, hc1, hl1, hb1, hr1⟩, hno12, hcap12⟩
  rcases h23 with ⟨hle23, ⟨suf2, hc2, hl2, hb2, hr2⟩, hno23, hcap23⟩
  refine ⟨hle12.trans hle23, ⟨suf1 ++ suf2, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hc2, hc1, List.append_assoc]
  · rw [List.length_append]
    cases hs2 : s₂.2.2 with
    | none =>
      cases hs1 : s₁.2.2 with
      | none => have := hr1 hs1 hs2; omega
      | some q => have heq := hno12 (by simp [hs1]); rw [heq] at hs2; simp [hs1] at hs2
    | some q =>
      have heq := hno23 (by simp [hs2])
      rw [heq, hc1] at hc2
      have hnil : suf2 = [] := by simpa using congrArg List.length hc2
      rw [hnil, List.length_nil]; omega
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hb1 p h
    · exact hb2 p h
  · intro hs1 hs3
    cases hs2 : s₂.2.2 with
    | none => rw [hr2 hs2 hs3, hr1 hs1 hs2, List.length_append, Nat.add_assoc]
    | some q => have heq := hno23 (by simp [hs2]); rw [heq] at hs3; simp [hs2] at hs3
  · intro h1
    have h12' := hno12 h1
    rw [h12'] at hno23
    exact hno23 h1
  · intro hs1
    cases hs2 : s₂.2.2 with
    | none => have := hcap23 hs2; have := hr1 hs1 hs2; omega
    | some q => rw [hno23 (by simp [hs2])]; exact hcap12 hs1

private theorem prefixResult_ext_cache {i : ℕ} {β γ : Type} {tBound : PVFunc i 2} {x₀ : ℕ}
    {hist fullHist : List (List (List Bool))} {rS : β × SeqEvalState} {rF : β × SeqEvalState}
    {rS' : γ × SeqEvalState} {rF' : γ × SeqEvalState} {q : List Bool}
    (hq : rS.2.2.2 = some q) (hsEq : rS'.2 = rS.2)
    (hpref : PrefixResult tBound x₀ hist fullHist rS rF)
    (hLen : rF.2.2.1.length = rF.2.1)
    (hTr : TraceStep tBound x₀ fullHist rF.2 rF'.2) :
    PrefixResult tBound x₀ hist fullHist rS' rF' := by
  rw [PrefixResult_of_some hq] at hpref
  rcases hpref with ⟨hlt, hqEq, he2⟩
  rcases hTr with ⟨hle, ⟨suf, hc, _, _, _⟩, _, _⟩
  rw [PrefixResult_of_some (by rw [hsEq, hq])]
  have hget : rF'.2.2.1.getD hist.length (0, 0) = rF.2.2.1.getD hist.length (0, 0) := by
    have h1 : hist.length < rF.2.2.1.length := by omega
    have h2 : hist.length < rF'.2.2.1.length := by rw [hc, List.length_append]; omega
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
    simp only [hc, List.getElem_append_left h1]
  exact ⟨lt_of_lt_of_le hlt hle, by rw [hget]; exact hqEq, by rw [hget]; exact he2⟩

/-- Reusable sequential-composition helper for soundness of two dynamic-cursor steps at fixed
`(x₀, hist, fullCache)`. -/
private theorem seqComp_sound {i : ℕ} {β₁ β₂ γ : Type} {tBound : PVFunc i 2}
    {x₀ : ℕ} {hist : List (List (List Bool))} {fullCache : List (ℕ × ℕ)}
    (f₁ : SeqEvalState → β₁ × SeqEvalState) (f₂ : SeqEvalState → β₂ × SeqEvalState)
    (comb : β₁ → β₂ → γ) (v₁ : β₁) (v₂ : β₂)
    (h2tr : ∀ st, TraceStep tBound x₀ hist st (f₂ st).2)
    (h1snd : ∀ st, st.2.2 = none → (f₁ st).2.2.2 = none →
      (∃ sf, fullCache = (f₁ st).2.2.1 ++ sf) → (f₁ st).1 = v₁)
    (h2snd : ∀ st, st.2.2 = none → (f₂ st).2.2.2 = none →
      (∃ sf, fullCache = (f₂ st).2.2.1 ++ sf) → (f₂ st).1 = v₂)
    (st : SeqEvalState) (hs : st.2.2 = none) (he : (f₂ (f₁ st).2).2.2.2 = none)
    (hfc : ∃ sf, fullCache = (f₂ (f₁ st).2).2.2.1 ++ sf) :
    comb (f₁ st).1 (f₂ (f₁ st).2).1 = comb v₁ v₂ := by
  have htr2 := h2tr (f₁ st).2
  have h1none : (f₁ st).2.2.2 = none := by
    cases hq : (f₁ st).2.2.2 with
    | none => rfl
    | some q => have hno := htr2.2.2.1 (by simp [hq]); rw [hno] at he; simp [hq] at he
  rcases htr2.2.1 with ⟨suf2, hc2, _, _, _⟩
  rcases hfc with ⟨sf, hsf⟩
  rw [h1snd st hs h1none ⟨suf2 ++ sf, by rw [hsf, hc2, List.append_assoc]⟩,
    h2snd (f₁ st).2 h1none he ⟨sf, hsf⟩]

/-- Reusable sequential-composition helper for history-prefix provenance of two dynamic-cursor
steps. -/
private theorem seqComp_prefix {i : ℕ} {β₁ β₂ γ : Type} {tBound : PVFunc i 2}
    {x₀ : ℕ} {hist fullHist : List (List (List Bool))}
    (f₁ : List (List (List Bool)) → SeqEvalState → β₁ × SeqEvalState)
    (f₂ : List (List (List Bool)) → SeqEvalState → β₂ × SeqEvalState)
    (comb : β₁ → β₂ → γ)
    (h1tr : ∀ h st, TraceStep tBound x₀ h st (f₁ h st).2)
    (h2tr : ∀ h st, TraceStep tBound x₀ h st (f₂ h st).2)
    (h1pr : ∀ st, st.2.2 = none → st.2.1.length = st.1 → st.1 ≤ hist.length →
      (f₁ fullHist st).2.2.2 = none →
      PrefixResult tBound x₀ hist fullHist (f₁ hist st) (f₁ fullHist st))
    (h2pr : ∀ st, st.2.2 = none → st.2.1.length = st.1 → st.1 ≤ hist.length →
      (f₂ fullHist st).2.2.2 = none →
      PrefixResult tBound x₀ hist fullHist (f₂ hist st) (f₂ fullHist st))
    (st : SeqEvalState) (hs : st.2.2 = none) (hlen : st.2.1.length = st.1)
    (hle : st.1 ≤ hist.length) (hf : (f₂ fullHist (f₁ fullHist st).2).2.2.2 = none) :
    PrefixResult tBound x₀ hist fullHist
      (comb (f₁ hist st).1 (f₂ hist (f₁ hist st).2).1, (f₂ hist (f₁ hist st).2).2)
      (comb (f₁ fullHist st).1 (f₂ fullHist (f₁ fullHist st).2).1,
        (f₂ fullHist (f₁ fullHist st).2).2) := by
  have htr2F := h2tr fullHist (f₁ fullHist st).2
  have h1Fnone : (f₁ fullHist st).2.2.2 = none := by
    cases hq : (f₁ fullHist st).2.2.2 with
    | none => rfl
    | some q => have hno := htr2F.2.2.1 (by simp [hq]); rw [hno] at hf; simp [hq] at hf
  have hp1 := h1pr st hs hlen hle h1Fnone
  rcases (h1tr fullHist st).2.1 with ⟨suf1, hc1, _, _, hr1⟩
  have hlen1 : (f₁ fullHist st).2.2.1.length = (f₁ fullHist st).2.1 := by
    rw [hc1, List.length_append, hlen, hr1 hs h1Fnone]
  cases h1S : (f₁ hist st).2.2.2 with
  | some q =>
    have hno2S := (h2tr hist (f₁ hist st).2).2.2.1 (by simp [h1S])
    exact prefixResult_ext_cache h1S hno2S hp1 hlen1 htr2F
  | none =>
    rw [PrefixResult_of_none h1S] at hp1
    rcases hp1 with ⟨h1eq, h1le⟩
    rw [h1eq]
    have hp2 := h2pr (f₁ fullHist st).2 h1Fnone hlen1 h1le hf
    cases h2S : (f₂ hist (f₁ fullHist st).2).2.2.2 with
    | none =>
      rw [PrefixResult_of_none h2S] at hp2; rw [PrefixResult_mk_of_none h2S]
      exact ⟨by rw [hp2.1], hp2.2⟩
    | some q =>
      rw [PrefixResult_of_some h2S] at hp2; rw [PrefixResult_mk_of_some h2S]; exact hp2

/-- Combined structural properties of a stage-`k` function evaluator. -/
private structure StageCorrect {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2) (k : ℕ) : Prop where
  trace : ∀ {m : ℕ} (f : PVSeqFuncStage i k m) (x₀ : ℕ) (hist : List (List (List Bool)))
      (st : SeqEvalState) (args : Fin m → ℕ),
    TraceStep tBound x₀ hist st (evalStageFunc b tBound k f x₀ hist st args).2
  sound : ∀ {m : ℕ} (f : PVSeqFuncStage i k m) (x₀ : ℕ) (hist : List (List (List Bool)))
      (st : SeqEvalState) (args : Fin m → ℕ) (fullCache : List (ℕ × ℕ)) (αFn : ℕ → ℕ → ℕ),
    st.2.2 = none → (evalStageFunc b tBound k f x₀ hist st args).2.2.2 = none →
    (∃ sf, fullCache = (evalStageFunc b tBound k f x₀ hist st args).2.2.1 ++ sf) →
    (∀ p ∈ fullCache, p.2 ≤ tBound.fn ![x₀, p.1]) →
    (∀ u v, αFn u v = if u = x₀ then (cacheLookup fullCache v).getD 0 else 0) →
    (evalStageFunc b tBound k f x₀ hist st args).1 = pvSeqStageFunMap i b αFn k m f args
  prefixOk : ∀ {m : ℕ} (f : PVSeqFuncStage i k m) (x₀ : ℕ)
      (hist fullHist : List (List (List Bool))) (st : SeqEvalState) (args : Fin m → ℕ),
    HistPrefix hist fullHist → st.2.2 = none → st.2.1.length = st.1 → st.1 ≤ hist.length →
    (evalStageFunc b tBound k f x₀ fullHist st args).2.2.2 = none →
    PrefixResult tBound x₀ hist fullHist
      (evalStageFunc b tBound k f x₀ hist st args)
      (evalStageFunc b tBound k f x₀ fullHist st args)

private theorem evalSeqVecAux_trace {i k : ℕ} {tBound : PVFunc i 2}
    {es : Fin k → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState}
    (htr : ∀ j x₀ hist st, TraceStep tBound x₀ hist st (es j x₀ hist st).2)
    (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    TraceStep tBound x₀ hist st (evalSeqVecAux es x₀ hist st).2 := by
  induction k generalizing st with
  | zero => exact traceStep_refl tBound x₀ hist st
  | succ k ih =>
    simp only [evalSeqVecAux_succ]
    split_ifs
    · exact traceStep_refl tBound x₀ hist st
    · exact traceStep_trans (htr 0 x₀ hist st)
        (ih (es := fun j => es j.succ) (fun j => htr j.succ) _)

private theorem findFirstNat_eq_find?_getD (n : ℕ) (p : ℕ → Bool) :
    findFirstNat n p = ((List.range n).find? p).getD n := by
  induction n with
  | zero => rw [findFirstNat_zero]; rfl
  | succ n ih =>
    rw [findFirstNat_succ, List.range_succ, List.find?_append, ih]
    cases hf : (List.range n).find? p with
    | none =>
      simp only [Option.getD_none, lt_self_iff_false, ↓reduceIte, Option.none_or,
        List.find?_cons, List.find?_nil]
      cases p n <;> rfl
    | some k =>
      have hk : k < n := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp [hk]

theorem evalSeqVecAux_trace_fixed {i k : ℕ} {tBound : PVFunc i 2}
    {x₀ : ℕ} {hist : List (List (List Bool))}
    {es : Fin k → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState}
    (htr : ∀ j st, TraceStep tBound x₀ hist st (es j x₀ hist st).2) (st : SeqEvalState) :
    TraceStep tBound x₀ hist st (evalSeqVecAux es x₀ hist st).2 := by
  induction k generalizing st with
  | zero => exact traceStep_refl tBound x₀ hist st
  | succ k ih =>
    simp only [evalSeqVecAux_succ]
    split_ifs
    · exact traceStep_refl tBound x₀ hist st
    · exact traceStep_trans (htr 0 st)
        (ih (es := fun j => es j.succ) (fun j => htr j.succ) _)

private theorem evalSeqVecAux_sound {i k : ℕ} {tBound : PVFunc i 2}
    {x₀ : ℕ} {hist : List (List (List Bool))} {fullCache : List (ℕ × ℕ)}
    {es : Fin k → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState}
    {vals : Fin k → ℕ}
    (htr : ∀ j st, TraceStep tBound x₀ hist st (es j x₀ hist st).2)
    (hsnd : ∀ j st, st.2.2 = none → (es j x₀ hist st).2.2.2 = none →
      (∃ sf, fullCache = (es j x₀ hist st).2.2.1 ++ sf) → (es j x₀ hist st).1 = vals j)
    (st : SeqEvalState) (hs : st.2.2 = none) (he : (evalSeqVecAux es x₀ hist st).2.2.2 = none)
    (hfc : ∃ sf, fullCache = (evalSeqVecAux es x₀ hist st).2.2.1 ++ sf) :
    (evalSeqVecAux es x₀ hist st).1 = vals := by
  induction k generalizing st with
  | zero => funext j; exact j.elim0
  | succ k ih =>
    simp only [evalSeqVecAux_succ, hs, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] at he hfc ⊢
    have htrRest : TraceStep tBound x₀ hist (es 0 x₀ hist st).2
        (evalSeqVecAux (fun j => es j.succ) x₀ hist (es 0 x₀ hist st).2).2 :=
      evalSeqVecAux_trace_fixed (fun j => htr j.succ) _
    have h0none : (es 0 x₀ hist st).2.2.2 = none := by
      cases h0 : (es 0 x₀ hist st).2.2.2 with
      | none => rfl
      | some q => have hno := htrRest.2.2.1 (by simp [h0]); rw [hno] at he; simp [h0] at he
    rcases htrRest.2.1 with ⟨sufR, hcR, _, _, _⟩
    rcases hfc with ⟨sf, hsf⟩
    have h0eq := hsnd 0 st hs h0none ⟨sufR ++ sf, by rw [hsf, hcR, List.append_assoc]⟩
    have hreq := ih (es := fun j => es j.succ) (vals := fun j => vals j.succ)
      (fun j => htr j.succ) (fun j => hsnd j.succ) _ h0none he ⟨sf, hsf⟩
    funext j
    cases j using Fin.cases with
    | zero => exact h0eq
    | succ j => exact congrFun hreq j

private theorem evalSeqVecAux_prefix {i k : ℕ} {tBound : PVFunc i 2}
    {es : Fin k → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState}
    (htr : ∀ j x₀ hist st, TraceStep tBound x₀ hist st (es j x₀ hist st).2)
    (hpr : ∀ j x₀ hist fullHist st,
      HistPrefix hist fullHist → st.2.2 = none → st.2.1.length = st.1 → st.1 ≤ hist.length →
      (es j x₀ fullHist st).2.2.2 = none →
      PrefixResult tBound x₀ hist fullHist (es j x₀ hist st) (es j x₀ fullHist st))
    (x₀ : ℕ) (hist fullHist : List (List (List Bool))) (st : SeqEvalState)
    (hp : HistPrefix hist fullHist) (hs : st.2.2 = none) (hlen : st.2.1.length = st.1)
    (hle : st.1 ≤ hist.length) (hf : (evalSeqVecAux es x₀ fullHist st).2.2.2 = none) :
    PrefixResult tBound x₀ hist fullHist
      (evalSeqVecAux es x₀ hist st) (evalSeqVecAux es x₀ fullHist st) := by
  induction k generalizing st with
  | zero => simp [evalSeqVecAux_zero, PrefixResult_mk_of_none hs, hle]
  | succ k ih =>
    simp only [evalSeqVecAux_succ, hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    have htrRestF := evalSeqVecAux_trace (tBound := tBound) (es := fun j => es j.succ)
      (fun j => htr j.succ) x₀ fullHist (es 0 x₀ fullHist st).2
    have h0Fnone : (es 0 x₀ fullHist st).2.2.2 = none := by
      cases h0 : (es 0 x₀ fullHist st).2.2.2 with
      | none => rfl
      | some q => have hno := htrRestF.2.2.1 (by simp [h0]); rw [hno] at hf; simp [h0] at hf
    have hp0 := hpr 0 x₀ hist fullHist st hp hs hlen hle h0Fnone
    rcases (htr 0 x₀ fullHist st).2.1 with ⟨suf0, hc0, _, _, hr0⟩
    have hlen0 : (es 0 x₀ fullHist st).2.2.1.length = (es 0 x₀ fullHist st).2.1 := by
      rw [hc0, List.length_append, hlen, hr0 hs h0Fnone]
    cases h0S : (es 0 x₀ hist st).2.2.2 with
    | none =>
      rw [PrefixResult_of_none h0S] at hp0
      rcases hp0 with ⟨h0eq, h0le⟩
      have hrest := ih (es := fun j => es j.succ) (fun j => htr j.succ) (fun j => hpr j.succ)
        (es 0 x₀ fullHist st).2 h0Fnone hlen0 h0le hf
      rw [h0eq]
      cases hRS : (evalSeqVecAux (fun j => es j.succ) x₀ hist (es 0 x₀ fullHist st).2).2.2.2 with
      | none =>
        rw [PrefixResult_of_none hRS] at hrest; rw [PrefixResult_mk_of_none hRS]
        exact ⟨by rw [hrest.1], hrest.2⟩
      | some q =>
        rw [PrefixResult_of_some hRS] at hrest; rw [PrefixResult_mk_of_some hRS]; exact hrest
    | some q =>
      have hnoopS := (evalSeqVecAux_trace (tBound := tBound) (es := fun j => es j.succ)
        (fun j => htr j.succ) x₀ hist (es 0 x₀ hist st).2).2.2.1 (by simp [h0S])
      exact prefixResult_ext_cache h0S hnoopS hp0 hlen0 htrRestF

private theorem evalStageTermAux_correct {i k : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    (hk : StageCorrect b tBound k) {α : Type} (v : α → ℕ) (t : (PVSeqLangStage i k).Term α) :
    (∀ x₀ hist st, TraceStep tBound x₀ hist st
      (evalStageTermAux (evalStageFunc b tBound k) v t x₀ hist st).2) ∧
    (∀ x₀ hist st fullCache αFn,
      st.2.2 = none → (evalStageTermAux (evalStageFunc b tBound k) v t x₀ hist st).2.2.2 = none →
      (∃ sf, fullCache =
        (evalStageTermAux (evalStageFunc b tBound k) v t x₀ hist st).2.2.1 ++ sf) →
      (∀ p ∈ fullCache, p.2 ≤ tBound.fn ![x₀, p.1]) →
      (∀ u w, αFn u w = if u = x₀ then (cacheLookup fullCache w).getD 0 else 0) →
      (evalStageTermAux (evalStageFunc b tBound k) v t x₀ hist st).1 =
        @Term.realize (PVSeqLangStage i k) ℕ (pvSeqStageNatStructure i b αFn k) α v t) ∧
    (∀ x₀ hist fullHist st,
      HistPrefix hist fullHist → st.2.2 = none → st.2.1.length = st.1 → st.1 ≤ hist.length →
      (evalStageTermAux (evalStageFunc b tBound k) v t x₀ fullHist st).2.2.2 = none →
      PrefixResult tBound x₀ hist fullHist
        (evalStageTermAux (evalStageFunc b tBound k) v t x₀ hist st)
        (evalStageTermAux (evalStageFunc b tBound k) v t x₀ fullHist st)) := by
  induction t with
  | var a =>
    refine ⟨fun x₀ hist st => by
        simp only [evalStageTermAux_var]; split_ifs <;> exact traceStep_refl _ _ _ _,
      fun _ _ _ _ _ hs _ _ _ _ => by simp [evalStageTermAux_var, hs],
      fun _ _ _ _ _ hs _ hle _ => by
        simp [evalStageTermAux_var, hs, PrefixResult_mk_of_none hs, hle]⟩
  | func f ts ih =>
    let f' : PVSeqFuncStage i k _ := f
    let evalArgs := fun x₀ h st =>
      evalSeqVecAux (fun j => evalStageTermAux (evalStageFunc b tBound k) v (ts j)) x₀ h st
    refine ⟨fun x₀ hist st => ?_, fun x₀ hist st fullCache αFn hs he hfc hcb hα => ?_,
      fun x₀ hist fullHist st hp hs hlen hle hf => ?_⟩
    · change TraceStep tBound x₀ hist st (if st.2.2.isSome then (0, st) else
        if (evalArgs x₀ hist st).2.2.2.isSome then (0, (evalArgs x₀ hist st).2)
        else evalStageFunc b tBound k f' x₀ hist (evalArgs x₀ hist st).2
          (evalArgs x₀ hist st).1).2
      by_cases h1 : st.2.2.isSome
      · simp only [h1, ↓reduceIte]; exact traceStep_refl tBound x₀ hist st
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (evalArgs x₀ hist st).2.2.2.isSome
        · simp only [h2, ↓reduceIte]
          exact evalSeqVecAux_trace (fun j => (ih j).1) x₀ hist st
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          exact traceStep_trans (evalSeqVecAux_trace (fun j => (ih j).1) x₀ hist st)
            (hk.trace f' x₀ hist _ _)
    · have hEqDef : evalStageTermAux (evalStageFunc b tBound k) v (Term.func f ts) x₀ hist st =
          if (evalArgs x₀ hist st).2.2.2.isSome then (0, (evalArgs x₀ hist st).2)
          else evalStageFunc b tBound k f' x₀ hist (evalArgs x₀ hist st).2
            (evalArgs x₀ hist st).1 := by
        simpa only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
          evalStageTermAux_func (evalStageFunc b tBound k) v f' ts x₀ hist st
      rw [hEqDef] at he hfc ⊢
      by_cases hargs : (evalArgs x₀ hist st).2.2.2.isSome
      · simp only [hargs, ↓reduceIte] at he
        cases hq : (evalArgs x₀ hist st).2.2.2 with
        | none => simp [hq] at hargs
        | some q => simp [hq] at he
      · simp only [hargs, Bool.false_eq_true, ↓reduceIte] at he hfc ⊢
        have hargsNone : (evalArgs x₀ hist st).2.2.2 = none :=
          Option.not_isSome_iff_eq_none.mp (by simpa using hargs)
        have htrF := hk.trace f' x₀ hist (evalArgs x₀ hist st).2 (evalArgs x₀ hist st).1
        rcases htrF.2.1 with ⟨sufF, hcF, _, _, _⟩
        rcases hfc with ⟨sf, hsf⟩
        have hargsEq : (evalArgs x₀ hist st).1 = fun j =>
            @Term.realize (PVSeqLangStage i k) ℕ (pvSeqStageNatStructure i b αFn k) α v (ts j) :=
          evalSeqVecAux_sound (fun j st' => (ih j).1 x₀ hist st')
            (fun j st' hs' he' hfc' => (ih j).2.1 x₀ hist st' fullCache αFn hs' he' hfc' hcb hα)
            st hs hargsNone ⟨sufF ++ sf, by rw [hsf, hcF, List.append_assoc]⟩
        rw [hk.sound f' x₀ hist _ _ fullCache αFn hargsNone he ⟨sf, hsf⟩ hcb hα, hargsEq]; rfl
    · have hEqDef : ∀ h, evalStageTermAux (evalStageFunc b tBound k) v (Term.func f ts) x₀ h st =
          if (evalArgs x₀ h st).2.2.2.isSome then (0, (evalArgs x₀ h st).2)
          else evalStageFunc b tBound k f' x₀ h (evalArgs x₀ h st).2
            (evalArgs x₀ h st).1 := fun h => by
        simpa only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
          evalStageTermAux_func (evalStageFunc b tBound k) v f' ts x₀ h st
      rw [hEqDef fullHist] at hf
      rw [hEqDef hist, hEqDef fullHist]
      by_cases hargsF : (evalArgs x₀ fullHist st).2.2.2.isSome
      · simp only [hargsF, ↓reduceIte] at hf
        cases hq : (evalArgs x₀ fullHist st).2.2.2 with
        | none => simp [hq] at hargsF
        | some q => simp [hq] at hf
      · simp only [hargsF, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        have hargsFnone : (evalArgs x₀ fullHist st).2.2.2 = none :=
          Option.not_isSome_iff_eq_none.mp (by simpa using hargsF)
        have hprArgs := evalSeqVecAux_prefix (fun j => (ih j).1) (fun j => (ih j).2.2)
          x₀ hist fullHist st hp hs hlen hle hargsFnone
        rcases (evalSeqVecAux_trace (tBound := tBound) (fun j => (ih j).1) x₀ fullHist st).2.1
          with ⟨sufA, hcA, _, _, hrA⟩
        have hlenA : (evalArgs x₀ fullHist st).2.2.1.length = (evalArgs x₀ fullHist st).2.1 := by
          rw [hcA, List.length_append, hlen, hrA hs hargsFnone]
        by_cases hargsS : (evalArgs x₀ hist st).2.2.2.isSome
        · simp only [hargsS, ↓reduceIte]
          cases hq : (evalArgs x₀ hist st).2.2.2 with
          | none => simp [hq] at hargsS
          | some q =>
            exact prefixResult_ext_cache hq rfl hprArgs hlenA (hk.trace f' x₀ fullHist _ _)
        · simp only [hargsS, Bool.false_eq_true, ↓reduceIte]
          have hargsSnone : (evalArgs x₀ hist st).2.2.2 = none :=
            Option.not_isSome_iff_eq_none.mp (by simpa using hargsS)
          dsimp only [evalArgs] at hargsSnone
          rw [PrefixResult_of_none hargsSnone] at hprArgs
          rcases hprArgs with ⟨hArgsEq, hArgsLe⟩
          rw [show evalArgs x₀ hist st = evalArgs x₀ fullHist st from hArgsEq]
          exact hk.prefixOk f' x₀ hist fullHist _ _ hp hargsFnone hlenA hArgsLe hf

private theorem evalStageQFAux_correct {i k : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    (hk : StageCorrect b tBound k) {α : Type} (v : α → ℕ)
    {r : ℕ} (φ : (PVSeqLangStage i k).BoundedFormula α r) (hφ : φ.IsQF) (xs : Fin r → ℕ) :
    (∀ x₀ hist st, TraceStep tBound x₀ hist st
      (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ hist st).2) ∧
    (∀ x₀ hist st fullCache αFn,
      st.2.2 = none →
      (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ hist st).2.2.2 = none →
      (∃ sf, fullCache =
        (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ hist st).2.2.1 ++ sf) →
      (∀ p ∈ fullCache, p.2 ≤ tBound.fn ![x₀, p.1]) →
      (∀ u w, αFn u w = if u = x₀ then (cacheLookup fullCache w).getD 0 else 0) →
      (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ hist st).1 =
        evalPVRelQF (pvSeqStageNatStructure i b αFn k) φ v xs) ∧
    (∀ x₀ hist fullHist st,
      HistPrefix hist fullHist → st.2.2 = none → st.2.1.length = st.1 → st.1 ≤ hist.length →
      (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ fullHist st).2.2.2 = none →
      PrefixResult tBound x₀ hist fullHist
        (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ hist st)
        (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ fullHist st)) := by
  induction hφ with
  | falsum =>
    refine ⟨fun x₀ hist st => traceStep_refl tBound x₀ hist st,
      fun _ _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ hs _ hle _ => by
        simp [evalStageQFAux_falsum, PrefixResult_mk_of_none hs, hle]⟩
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      have h1 := evalStageTermAux_correct hk (Sum.elim v xs) t₁
      have h2 := evalStageTermAux_correct hk (Sum.elim v xs) t₂
      have hEqDef : ∀ x₀ h st, evalStageQFAux (evalStageFunc b tBound k) v (t₁ =' t₂) xs x₀ h st =
          if st.2.2.isSome then (false, st) else
            let r1 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) t₁ x₀ h st
            let r2 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) t₂ x₀ h r1.2
            (decide (r1.1 = r2.1), r2.2) := fun _ _ _ => rfl
      refine ⟨fun x₀ hist st => ?_, fun x₀ hist st fullCache αFn hs he hfc hcb hα => ?_,
        fun x₀ hist fullHist st hp hs hlen hle hf => ?_⟩
      · rw [hEqDef]; split_ifs
        · exact traceStep_refl tBound x₀ hist st
        · exact traceStep_trans (h1.1 x₀ hist st) (h2.1 x₀ hist _)
      · rw [hEqDef] at he hfc ⊢
        simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at he hfc ⊢
        exact seqComp_sound (tBound := tBound) (x₀ := x₀) (hist := hist) (fullCache := fullCache)
          (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) t₁ x₀ hist)
          (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) t₂ x₀ hist)
          (fun a c => decide (a = c)) _ _
          (h2.1 x₀ hist)
          (fun st' hs' he' hfc' => h1.2.1 x₀ hist st' fullCache αFn hs' he' hfc' hcb hα)
          (fun st' hs' he' hfc' => h2.2.1 x₀ hist st' fullCache αFn hs' he' hfc' hcb hα)
          st hs he hfc
      · rw [hEqDef x₀ fullHist st] at hf
        rw [hEqDef x₀ hist st, hEqDef x₀ fullHist st]
        simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        exact seqComp_prefix (tBound := tBound) (x₀ := x₀) (hist := hist) (fullHist := fullHist)
          (fun h => evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) t₁ x₀ h)
          (fun h => evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) t₂ x₀ h)
          (fun a c => decide (a = c))
          (fun h => h1.1 x₀ h) (fun h => h2.1 x₀ h)
          (fun st' => h1.2.2 x₀ hist fullHist st' hp)
          (fun st' => h2.2.2 x₀ hist fullHist st' hp)
          st hs hlen hle hf
    | rel R ts =>
      cases R
      have h1 := evalStageTermAux_correct hk (Sum.elim v xs) (ts 0)
      have h2 := evalStageTermAux_correct hk (Sum.elim v xs) (ts 1)
      have hEqDef : ∀ x₀ h st, evalStageQFAux (evalStageFunc b tBound k) v
          (Relations.boundedFormula PVRel.le ts) xs x₀ h st =
          if st.2.2.isSome then (false, st) else
            let r1 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) (ts 0) x₀ h st
            let r2 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) (ts 1) x₀ h r1.2
            (decide (r1.1 ≤ r2.1), r2.2) := fun _ _ _ => rfl
      refine ⟨fun x₀ hist st => ?_, fun x₀ hist st fullCache αFn hs he hfc hcb hα => ?_,
        fun x₀ hist fullHist st hp hs hlen hle hf => ?_⟩
      · rw [hEqDef]; split_ifs
        · exact traceStep_refl tBound x₀ hist st
        · exact traceStep_trans (h1.1 x₀ hist st) (h2.1 x₀ hist _)
      · rw [hEqDef] at he hfc ⊢
        simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at he hfc ⊢
        exact seqComp_sound (tBound := tBound) (x₀ := x₀) (hist := hist) (fullCache := fullCache)
          (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) (ts 0) x₀ hist)
          (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) (ts 1) x₀ hist)
          (fun a c => decide (a ≤ c)) _ _
          (h2.1 x₀ hist)
          (fun st' hs' he' hfc' => h1.2.1 x₀ hist st' fullCache αFn hs' he' hfc' hcb hα)
          (fun st' hs' he' hfc' => h2.2.1 x₀ hist st' fullCache αFn hs' he' hfc' hcb hα)
          st hs he hfc
      · rw [hEqDef x₀ fullHist st] at hf
        rw [hEqDef x₀ hist st, hEqDef x₀ fullHist st]
        simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        exact seqComp_prefix (tBound := tBound) (x₀ := x₀) (hist := hist) (fullHist := fullHist)
          (fun h => evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) (ts 0) x₀ h)
          (fun h => evalStageTermAux (evalStageFunc b tBound k) (Sum.elim v xs) (ts 1) x₀ h)
          (fun a c => decide (a ≤ c))
          (fun h => h1.1 x₀ h) (fun h => h2.1 x₀ h)
          (fun st' => h1.2.2 x₀ hist fullHist st' hp)
          (fun st' => h2.2.2 x₀ hist fullHist st' hp)
          st hs hlen hle hf
  | imp h1 h2 ih1 ih2 =>
    rename_i φ₁ φ₂
    have hEqDef : ∀ x₀ h st, evalStageQFAux (evalStageFunc b tBound k) v (φ₁ ⟹ φ₂) xs x₀ h st =
        if st.2.2.isSome then (false, st) else
          let r1 := evalStageQFAux (evalStageFunc b tBound k) v φ₁ xs x₀ h st
          let r2 := evalStageQFAux (evalStageFunc b tBound k) v φ₂ xs x₀ h r1.2
          (!r1.1 || r2.1, r2.2) := fun _ _ _ => rfl
    refine ⟨fun x₀ hist st => ?_, fun x₀ hist st fullCache αFn hs he hfc hcb hα => ?_,
      fun x₀ hist fullHist st hp hs hlen hle hf => ?_⟩
    · rw [hEqDef]; split_ifs
      · exact traceStep_refl tBound x₀ hist st
      · exact traceStep_trans (ih1.1 x₀ hist st) (ih2.1 x₀ hist _)
    · rw [hEqDef] at he hfc ⊢
      simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at he hfc ⊢
      exact seqComp_sound (tBound := tBound) (x₀ := x₀) (hist := hist) (fullCache := fullCache)
        (evalStageQFAux (evalStageFunc b tBound k) v φ₁ xs x₀ hist)
        (evalStageQFAux (evalStageFunc b tBound k) v φ₂ xs x₀ hist)
        (fun a c => !a || c) _ _
        (ih2.1 x₀ hist)
        (fun st' hs' he' hfc' => ih1.2.1 x₀ hist st' fullCache αFn hs' he' hfc' hcb hα)
        (fun st' hs' he' hfc' => ih2.2.1 x₀ hist st' fullCache αFn hs' he' hfc' hcb hα)
        st hs he hfc
    · rw [hEqDef x₀ fullHist st] at hf
      rw [hEqDef x₀ hist st, hEqDef x₀ fullHist st]
      simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact seqComp_prefix (tBound := tBound) (x₀ := x₀) (hist := hist) (fullHist := fullHist)
        (fun h => evalStageQFAux (evalStageFunc b tBound k) v φ₁ xs x₀ h)
        (fun h => evalStageQFAux (evalStageFunc b tBound k) v φ₂ xs x₀ h)
        (fun a c => !a || c)
        (fun h => ih1.1 x₀ h) (fun h => ih2.1 x₀ h)
        (fun st' => ih1.2.2 x₀ hist fullHist st' hp)
        (fun st' => ih2.2.2 x₀ hist fullHist st' hp)
        st hs hlen hle hf

private theorem stageCorrect_all {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (tBound : PVFunc i 2) : ∀ k : ℕ, StageCorrect b tBound k := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro m f x₀ hist st args
      cases f with
      | pv g => simp only [evalStageFunc_pv]; split_ifs <;> exact traceStep_refl tBound x₀ hist st
      | alpha =>
        simp only [evalStageFunc_alpha]
        by_cases h1 : st.2.2.isSome
        · simp only [h1, ↓reduceIte]; exact traceStep_refl tBound x₀ hist st
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : args 0 = x₀
          · simp only [h2, ↓reduceIte]
            by_cases h3 : st.1 < hist.length
            · simp only [h3, ↓reduceIte]
              refine ⟨Nat.le_succ _, ⟨[(args 1, min _ _)], rfl, by simp; omega,
                fun p hp => by
                  simp only [List.mem_singleton] at hp; rw [hp]; exact Nat.min_le_right _ _,
                fun _ _ => by simp⟩, fun h => by simp [h1] at h, fun _ => by omega⟩
            · simp only [h3, ↓reduceIte]
              refine ⟨Nat.le_succ _, ⟨[], by simp, Nat.zero_le _, fun _ h => by simp at h,
                fun _ h => by simp at h⟩, fun h => by simp [h1] at h, fun _ => by omega⟩
          · simp only [h2, ↓reduceIte]; exact traceStep_refl tBound x₀ hist st
    · intro m f x₀ hist st args fullCache αFn hs he hfc hcb hα
      cases f with
      | pv g => simp [evalStageFunc_pv, pvSeqStageFunMap_pv, hs]
      | alpha =>
        simp only [evalStageFunc_alpha, hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          at he hfc ⊢
        by_cases harg : args 0 = x₀
        · simp only [harg, ↓reduceIte] at he hfc ⊢
          by_cases hlt : st.1 < hist.length
          · simp only [hlt, ↓reduceIte] at he hfc ⊢
            set zVal := min (bitsToCode0 ((hist.getD st.1 []).getD 0 [])) (tBound.fn ![x₀, args 1])
            set c' := st.2.1 ++ [(args 1, zVal)]
            rcases hfc with ⟨sf, hsf⟩
            obtain ⟨r', hr'⟩ := cacheLookup_isSome_of_mem (c := c') (v := args 1) (r := zVal)
              (by simp [c'])
            have hmem : (args 1, r') ∈ fullCache := by
              rw [hsf]; exact List.mem_append_left _ (cacheLookup_some_mem hr')
            have hrLe : r' ≤ tBound.fn ![x₀, args 1] := hcb (args 1, r') hmem
            have hfull : cacheLookup fullCache (args 1) = some r' := by
              rw [hsf]; exact cacheLookup_append_of_some hr'
            simp only [pvSeqStageFunMap_alpha, hα, harg, ↓reduceIte, hr', hfull, Option.getD_some]
            exact Nat.min_eq_left hrLe
          · simp only [hlt, ↓reduceIte] at he; cases he
        · simp only [harg, ↓reduceIte, pvSeqStageFunMap_alpha, hα]
    · intro m f x₀ hist fullHist st args hp hs hlen hle hf
      cases f with
      | pv g => simp [evalStageFunc_pv, hs, PrefixResult_mk_of_none hs, hle]
      | alpha =>
        simp only [evalStageFunc_alpha, hs, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] at hf ⊢
        by_cases harg : args 0 = x₀
        · simp only [harg, ↓reduceIte] at hf ⊢
          by_cases hltF : st.1 < fullHist.length
          · simp only [hltF, ↓reduceIte] at hf ⊢
            by_cases hltS : st.1 < hist.length
            · simp only [hltS, ↓reduceIte]; rw [PrefixResult_mk_of_none rfl]
              rw [hp.2 st.1 hltS]; exact ⟨rfl, hltS⟩
            · have heq : st.1 = hist.length := by omega
              simp only [hltS, ↓reduceIte]; rw [PrefixResult_mk_of_some rfl]; dsimp only
              set zV := min (bitsToCode0 ((fullHist.getD st.1 []).getD 0 []))
                (tBound.fn ![x₀, args 1])
              have hget : (st.2.1 ++ [(args 1, zV)]).getD hist.length (0, 0) = (args 1, zV) := by
                have hidx : hist.length = st.2.1.length := by omega
                rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hidx]
              refine ⟨by omega, by rw [hget], by rw [hget]; dsimp only [zV]; rw [heq]⟩
          · simp only [hltF, ↓reduceIte] at hf; cases hf
        · simp [harg, PrefixResult_mk_of_none hs, hle]
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro m f x₀ hist st args
      cases f with
      | lift f' => exact ih.trace f' x₀ hist st args
      | @iter m' stepT bndT =>
        refine (congrArg (fun r => TraceStep tBound x₀ hist st r.2)
          (evalStageFunc_iter b tBound stepT bndT x₀ hist st args)).mpr ?_
        by_cases h1 : st.2.2.isSome
        · simp only [h1, ↓reduceIte]; exact traceStep_refl tBound x₀ hist st
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          set a : Fin m' → ℕ := fun j => args j.castSucc.castSucc.castSucc
          set x := args (Fin.last m').castSucc.castSucc
          set w₀ := args (Fin.last (m' + 1)).castSucc
          set n := args (Fin.last (m' + 2))
          by_cases h2 : n ≤ b.fn ![x.size]
          · simp only [h2, ↓reduceIte]
            let stepF : ℕ × ℕ × SeqEvalState → ℕ × ℕ × SeqEvalState := fun s =>
              if s.2.2.2.2.isSome then (s.1 + 1, 0, s.2.2)
              else
                let r1 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1, s.2.1])
                  stepT x₀ hist s.2.2
                let r2 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1 + 1])
                  bndT x₀ hist r1.2
                (s.1 + 1, min r1.1 r2.1, r2.2)
            have hiterTr : ∀ c : ℕ,
                TraceStep tBound x₀ hist st (iterFun c stepF (0, w₀, st)).2.2 := fun c => by
              induction c with
              | zero => rw [iterFun_zero]; exact traceStep_refl tBound x₀ hist st
              | succ c ihc =>
                rw [iterFun_succ]
                refine traceStep_trans ihc ?_
                dsimp only [stepF]
                split_ifs
                · exact traceStep_refl tBound x₀ hist _
                · exact traceStep_trans ((evalStageTermAux_correct ih _ stepT).1 x₀ hist _)
                    ((evalStageTermAux_correct ih _ bndT).1 x₀ hist _)
            have ht := hiterTr (boundedNatToUnary x.size n)
            split_ifs <;> exact ht
          · simp only [h2, ↓reduceIte]; exact traceStep_refl tBound x₀ hist st
      | @search m' ψ hψ =>
        let ψ' : (PVSeqLangStage i k).BoundedFormula (Fin m') 1 := ψ
        have hψ' : ψ'.IsQF := hψ
        refine (congrArg (fun r => TraceStep tBound x₀ hist st r.2)
          (evalStageFunc_search b tBound ψ' hψ' x₀ hist st args)).mpr ?_
        by_cases h1 : st.2.2.isSome
        · simp only [h1, ↓reduceIte]; exact traceStep_refl tBound x₀ hist st
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          set a : Fin m' → ℕ := fun j => args j.castSucc
          set x := args (Fin.last m')
          let stepF : ℕ × Option ℕ × SeqEvalState → ℕ × Option ℕ × SeqEvalState := fun s =>
            if s.2.2.2.2.isSome then (s.1 + 1, s.2.1, s.2.2)
            else if s.2.1.isSome then (s.1 + 1, s.2.1, s.2.2)
            else
              let r0 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1] x₀ hist s.2.2
              let r1 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1 + 1] x₀ hist r0.2
              if r1.2.2.2.isSome then (s.1 + 1, none, r1.2)
              else (s.1 + 1, if r0.1 && !r1.1 then some s.1 else none, r1.2)
          have hiterTr : ∀ c : ℕ,
              TraceStep tBound x₀ hist st (iterFun c stepF (0, none, st)).2.2 := fun c => by
            induction c with
            | zero => rw [iterFun_zero]; exact traceStep_refl tBound x₀ hist st
            | succ c ihc =>
              rw [iterFun_succ]
              refine traceStep_trans ihc ?_
              dsimp only [stepF]
              split_ifs <;>
                first
                | exact traceStep_refl tBound x₀ hist _
                | exact traceStep_trans ((evalStageQFAux_correct ih a ψ' hψ' _).1 x₀ hist _)
                    ((evalStageQFAux_correct ih a ψ' hψ' _).1 x₀ hist _)
          have ht := hiterTr (boundedNatToUnary x.size (b.fn ![x.size]))
          split_ifs <;> exact ht
    · intro m f x₀ hist st args fullCache αFn hs he hfc hcb hα
      cases f with
      | lift f' => exact ih.sound f' x₀ hist st args fullCache αFn hs he hfc hcb hα
      | @iter m' stepT bndT =>
        have hEv := evalStageFunc_iter b tBound stepT bndT x₀ hist st args
        have hFn := pvSeqStageFunMap_iter i b αFn stepT bndT args
        replace he := (congrArg (fun r => r.2.2.2 = none) hEv).mp he
        replace hfc := (congrArg (fun r => ∃ sf, fullCache = r.2.2.1 ++ sf) hEv).mp hfc
        refine Eq.trans (congrArg Prod.fst hEv) (Eq.trans ?_ hFn.symm)
        simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at he hfc ⊢
        set a : Fin m' → ℕ := fun j => args j.castSucc.castSucc.castSucc
        set x := args (Fin.last m').castSucc.castSucc
        set w₀ := args (Fin.last (m' + 1)).castSucc
        set n := args (Fin.last (m' + 2))
        by_cases hn : n ≤ b.fn ![x.size]
        · simp only [hn, ↓reduceIte] at he hfc ⊢
          have hcnt : boundedNatToUnary x.size n = n :=
            boundedNatToUnary_eq (hn.trans (hb.le_id x.size))
          rw [hcnt] at he hfc ⊢
          let stepRun : ℕ × ℕ × SeqEvalState → ℕ × ℕ × SeqEvalState := fun s =>
            if s.2.2.2.2.isSome then (s.1 + 1, 0, s.2.2)
            else
              let r1 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1, s.2.1])
                stepT x₀ hist s.2.2
              let r2 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1 + 1])
                bndT x₀ hist r1.2
              (s.1 + 1, min r1.1 r2.1, r2.2)
          let S : (PVSeqLangStage i k).Structure ℕ := pvSeqStageNatStructure i b αFn k
          let stepNat : ℕ × ℕ → ℕ × ℕ := fun p =>
            let sv := @Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![p.1, p.2]) stepT
            let bv := @Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![p.1 + 1]) bndT
            (p.1 + 1, min sv bv)
          have hfinNone : (iterFun n stepRun (0, w₀, st)).2.2.2.2 = none := by
            split_ifs at he with hfin
            · exact he
            · exact Option.not_isSome_iff_eq_none.mp (by simpa using hfin)
          have hfinIf : (if (iterFun n stepRun (0, w₀, st)).2.2.2.2.isSome = true then
              (0, (iterFun n stepRun (0, w₀, st)).2.2)
              else ((iterFun n stepRun (0, w₀, st)).2.1, (iterFun n stepRun (0, w₀, st)).2.2)) =
              ((iterFun n stepRun (0, w₀, st)).2.1, (iterFun n stepRun (0, w₀, st)).2.2) := by
            simp [hfinNone]
          rw [hfinIf] at hfc ⊢
          have hind : ∀ c : ℕ,
              (iterFun c stepRun (0, w₀, st)).2.2.2.2 = none →
              (∃ sf, fullCache = (iterFun c stepRun (0, w₀, st)).2.2.2.1 ++ sf) →
              (iterFun c stepRun (0, w₀, st)).1 = (iterFun c stepNat (0, w₀)).1 ∧
              (iterFun c stepRun (0, w₀, st)).2.1 = (iterFun c stepNat (0, w₀)).2 := by
            intro c
            induction c with
            | zero => intro _ _; rw [iterFun_zero, iterFun_zero]; exact ⟨rfl, rfl⟩
            | succ c ihc =>
              intro hcn hcfc
              rw [iterFun_succ] at hcn hcfc
              rw [iterFun_succ, iterFun_succ]
              set prev := iterFun c stepRun (0, w₀, st)
              have hprevNone : prev.2.2.2.2 = none := by
                cases hp : prev.2.2.2.2 with
                | none => rfl
                | some q => simp [stepRun, hp] at hcn
              simp only [stepRun, hprevNone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                at hcn hcfc ⊢
              have h1c := evalStageTermAux_correct ih (Sum.elim a ![prev.1, prev.2.1]) stepT
              have h2c := evalStageTermAux_correct ih (Sum.elim a ![prev.1 + 1]) bndT
              have htrC := traceStep_trans (h1c.1 x₀ hist prev.2.2) (h2c.1 x₀ hist _)
              rcases htrC.2.1 with ⟨sufC, hcC, _, _, _⟩
              rcases hcfc with ⟨sf, hsf⟩
              have hprevEq := ihc hprevNone ⟨sufC ++ sf, by rw [hsf, hcC, List.append_assoc]⟩
              have hminEq := seqComp_sound (tBound := tBound) (x₀ := x₀) (hist := hist)
                (fullCache := fullCache)
                (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![prev.1, prev.2.1])
                  stepT x₀ hist)
                (evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![prev.1 + 1])
                  bndT x₀ hist)
                min
                (@Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![prev.1, prev.2.1]) stepT)
                (@Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![prev.1 + 1]) bndT)
                (h2c.1 x₀ hist)
                (fun s' a1 a2 a3 => h1c.2.1 x₀ hist s' fullCache αFn a1 a2 a3 hcb hα)
                (fun s' a1 a2 a3 => h2c.2.1 x₀ hist s' fullCache αFn a1 a2 a3 hcb hα)
                prev.2.2 hprevNone hcn ⟨sf, hsf⟩
              refine ⟨by rw [hprevEq.1], ?_⟩
              dsimp only [stepNat]
              rw [hminEq, hprevEq.1, hprevEq.2]
          exact (hind n hfinNone hfc).2
        · simp [hn]
      | @search m' ψ hψ =>
        let ψ' : (PVSeqLangStage i k).BoundedFormula (Fin m') 1 := ψ
        have hψ' : ψ'.IsQF := hψ
        have hEv := evalStageFunc_search b tBound ψ' hψ' x₀ hist st args
        have hFn := pvSeqStageFunMap_search i b αFn ψ' hψ' args
        replace he := (congrArg (fun r => r.2.2.2 = none) hEv).mp he
        replace hfc := (congrArg (fun r => ∃ sf, fullCache = r.2.2.1 ++ sf) hEv).mp hfc
        refine Eq.trans (congrArg Prod.fst hEv) (Eq.trans ?_ hFn.symm)
        simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at he hfc ⊢
        set a : Fin m' → ℕ := fun j => args j.castSucc
        set x := args (Fin.last m')
        set B := b.fn ![x.size]
        have hB : boundedNatToUnary x.size B = B := boundedNatToUnary_eq (hb.le_id x.size)
        rw [hB] at he hfc ⊢
        let S : (PVSeqLangStage i k).Structure ℕ := pvSeqStageNatStructure i b αFn k
        let predNat : ℕ → Bool := fun j =>
          evalPVRelQF S ψ' a ![j] && !evalPVRelQF S ψ' a ![j + 1]
        let stepRun : ℕ × Option ℕ × SeqEvalState → ℕ × Option ℕ × SeqEvalState := fun s =>
          if s.2.2.2.2.isSome then (s.1 + 1, s.2.1, s.2.2)
          else if s.2.1.isSome then (s.1 + 1, s.2.1, s.2.2)
          else
            let r0 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1] x₀ hist s.2.2
            let r1 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1 + 1] x₀ hist r0.2
            if r1.2.2.2.isSome then (s.1 + 1, none, r1.2)
            else (s.1 + 1, if r0.1 && !r1.1 then some s.1 else none, r1.2)
        have hfinNone : (iterFun B stepRun (0, none, st)).2.2.2.2 = none := by
          cases hfin : (iterFun B stepRun (0, none, st)).2.2.2.2 with
          | none => rfl
          | some q =>
            change (if (iterFun B stepRun (0, none, st)).2.2.2.2.isSome then
              (0, (iterFun B stepRun (0, none, st)).2.2)
              else ((iterFun B stepRun (0, none, st)).2.1.getD B,
                (iterFun B stepRun (0, none, st)).2.2)).2.2.2 = none at he
            simp [hfin] at he
        have hfinIf : (if (iterFun B stepRun (0, none, st)).2.2.2.2.isSome = true then
            (0, (iterFun B stepRun (0, none, st)).2.2)
            else ((iterFun B stepRun (0, none, st)).2.1.getD B,
              (iterFun B stepRun (0, none, st)).2.2)) =
            ((iterFun B stepRun (0, none, st)).2.1.getD B,
              (iterFun B stepRun (0, none, st)).2.2) := by
          simp [hfinNone]
        rw [hfinIf] at hfc ⊢
        have hind : ∀ c : ℕ,
            (iterFun c stepRun (0, none, st)).2.2.2.2 = none →
            (∃ sf, fullCache = (iterFun c stepRun (0, none, st)).2.2.2.1 ++ sf) →
            (iterFun c stepRun (0, none, st)).1 = c ∧
            (iterFun c stepRun (0, none, st)).2.1 = (List.range c).find? predNat := by
          intro c
          induction c with
          | zero => intro _ _; rw [iterFun_zero]; exact ⟨rfl, rfl⟩
          | succ c ihc =>
            intro hcn hcfc
            rw [iterFun_succ] at hcn hcfc ⊢
            set prev := iterFun c stepRun (0, none, st)
            have hprevNone : prev.2.2.2.2 = none := by
              cases hp : prev.2.2.2.2 with
              | none => rfl
              | some q => simp [stepRun, hp] at hcn
            simp only [stepRun, hprevNone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              at hcn hcfc ⊢
            cases hfound : prev.2.1 with
            | some idx =>
              simp only [hfound, Option.isSome_some, ↓reduceIte] at hcn hcfc ⊢
              have hprevEq := ihc hprevNone hcfc
              rw [hfound] at hprevEq
              refine ⟨by rw [hprevEq.1], ?_⟩
              rw [List.range_succ, List.find?_append, ← hprevEq.2, Option.some_or]
            | none =>
              simp only [hfound, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hcn hcfc ⊢
              have h0c := evalStageQFAux_correct ih a ψ' hψ' ![prev.1]
              have h1c := evalStageQFAux_correct ih a ψ' hψ' ![prev.1 + 1]
              have hr1None : (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1 + 1] x₀ hist
                  (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1] x₀ hist
                    prev.2.2).2).2.2.2 = none := by
                cases hq : (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1 + 1] x₀ hist
                    (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1] x₀ hist
                      prev.2.2).2).2.2.2 with
                | none => rfl
                | some q => simp [hq] at hcn
              simp only [hr1None, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hcfc ⊢
              have htrC := traceStep_trans (h0c.1 x₀ hist prev.2.2) (h1c.1 x₀ hist _)
              rcases htrC.2.1 with ⟨sufC, hcC, _, _, _⟩
              rcases hcfc with ⟨sf, hsf⟩
              have hprevEq := ihc hprevNone ⟨sufC ++ sf, by rw [hsf, hcC, List.append_assoc]⟩
              rw [hfound] at hprevEq
              have hpredEq := seqComp_sound (tBound := tBound) (x₀ := x₀) (hist := hist)
                (fullCache := fullCache)
                (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1] x₀ hist)
                (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![prev.1 + 1] x₀ hist)
                (fun b0 b1 => b0 && !b1)
                (evalPVRelQF S ψ' a ![prev.1]) (evalPVRelQF S ψ' a ![prev.1 + 1])
                (h1c.1 x₀ hist)
                (fun s' a1 a2 a3 => h0c.2.1 x₀ hist s' fullCache αFn a1 a2 a3 hcb hα)
                (fun s' a1 a2 a3 => h1c.2.1 x₀ hist s' fullCache αFn a1 a2 a3 hcb hα)
                prev.2.2 hprevNone hr1None ⟨sf, hsf⟩
              refine ⟨by rw [hprevEq.1], ?_⟩
              rw [List.range_succ, List.find?_append, ← hprevEq.2, Option.none_or,
                List.find?_cons, hpredEq, hprevEq.1]
              change (if predNat c = true then some c else none) = _
              cases predNat c <;> rfl
        have hres := (hind B hfinNone hfc).2
        change (iterFun B stepRun (0, none, st)).2.1.getD B = findFirstNat B predNat
        rw [findFirstNat_eq_find?_getD, hres]
    · intro m f x₀ hist fullHist st args hp hs hlen hle hf
      cases f with
      | lift f' => exact ih.prefixOk f' x₀ hist fullHist st args hp hs hlen hle hf
      | @iter m' stepT bndT =>
        have hEvS := evalStageFunc_iter b tBound stepT bndT x₀ hist st args
        have hEvF := evalStageFunc_iter b tBound stepT bndT x₀ fullHist st args
        replace hf := (congrArg (fun r => r.2.2.2 = none) hEvF).mp hf
        refine (congrArg₂ (PrefixResult tBound x₀ hist fullHist) hEvS hEvF).mpr ?_
        simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        set a : Fin m' → ℕ := fun j => args j.castSucc.castSucc.castSucc
        set x := args (Fin.last m').castSucc.castSucc
        set w₀ := args (Fin.last (m' + 1)).castSucc
        set n := args (Fin.last (m' + 2))
        by_cases hn : n ≤ b.fn ![x.size]
        · simp only [hn, ↓reduceIte] at hf ⊢
          set cnt := boundedNatToUnary x.size n
          let mkStep (h : List (List (List Bool))) :
              ℕ × ℕ × SeqEvalState → ℕ × ℕ × SeqEvalState := fun s =>
            if s.2.2.2.2.isSome then (s.1 + 1, 0, s.2.2)
            else
              let r1 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1, s.2.1])
                stepT x₀ h s.2.2
              let r2 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1 + 1])
                bndT x₀ h r1.2
              (s.1 + 1, min r1.1 r2.1, r2.2)
          have hstepTr : ∀ h s, TraceStep tBound x₀ h s.2.2 (mkStep h s).2.2 := fun h s => by
            dsimp only [mkStep]; by_cases hA : s.2.2.2.2.isSome
            · simp only [hA, ↓reduceIte]; exact traceStep_refl tBound x₀ h _
            · simp only [hA, Bool.false_eq_true, ↓reduceIte]
              exact traceStep_trans ((evalStageTermAux_correct ih _ stepT).1 x₀ h _)
                ((evalStageTermAux_correct ih _ bndT).1 x₀ h _)
          have hiterTrF : ∀ c' : ℕ,
              TraceStep tBound x₀ fullHist st (iterFun c' (mkStep fullHist) (0, w₀, st)).2.2 := by
            intro c'
            induction c' with
            | zero => rw [iterFun_zero]; exact traceStep_refl tBound x₀ fullHist st
            | succ c' ih' => rw [iterFun_succ]; exact traceStep_trans ih' (hstepTr fullHist _)
          have hfinFnone : (iterFun cnt (mkStep fullHist) (0, w₀, st)).2.2.2.2 = none := by
            cases hq : (iterFun cnt (mkStep fullHist) (0, w₀, st)).2.2.2.2 with
            | none => rfl
            | some q =>
              change (if (iterFun cnt (mkStep fullHist) (0, w₀, st)).2.2.2.2.isSome then
                (0, (iterFun cnt (mkStep fullHist) (0, w₀, st)).2.2)
                else ((iterFun cnt (mkStep fullHist) (0, w₀, st)).2.1,
                  (iterFun cnt (mkStep fullHist) (0, w₀, st)).2.2)).2.2.2 = none at hf
              simp [hq] at hf
          have hind : ∀ c : ℕ,
              (iterFun c (mkStep fullHist) (0, w₀, st)).2.2.2.2 = none →
              PrefixResult tBound x₀ hist fullHist
                (((iterFun c (mkStep hist) (0, w₀, st)).1,
                  (iterFun c (mkStep hist) (0, w₀, st)).2.1),
                  (iterFun c (mkStep hist) (0, w₀, st)).2.2)
                (((iterFun c (mkStep fullHist) (0, w₀, st)).1,
                  (iterFun c (mkStep fullHist) (0, w₀, st)).2.1),
                  (iterFun c (mkStep fullHist) (0, w₀, st)).2.2) := by
            intro c
            induction c with
            | zero =>
              intro _; rw [iterFun_zero, iterFun_zero]; simp [PrefixResult_mk_of_none hs, hle]
            | succ c ihc =>
              intro hcf
              rw [iterFun_succ] at hcf
              rw [iterFun_succ, iterFun_succ]
              set pS := iterFun c (mkStep hist) (0, w₀, st)
              set pF := iterFun c (mkStep fullHist) (0, w₀, st)
              have hpFnone : pF.2.2.2.2 = none := by
                cases hq : pF.2.2.2.2 with
                | none => rfl
                | some q => simp [mkStep, hq] at hcf
              have htrPreF : TraceStep tBound x₀ fullHist st pF.2.2 := hiterTrF c
              rcases htrPreF.2.1 with ⟨sufP, hcP, _, _, hrP⟩
              have hlenPF : pF.2.2.2.1.length = pF.2.2.1 := by
                rw [hcP, List.length_append, hlen, hrP hs hpFnone]
              have hprev := ihc hpFnone
              cases hpS : pS.2.2.2.2 with
              | some q =>
                have hnoS : (mkStep hist pS).2.2 = pS.2.2 := by simp [mkStep, hpS]
                exact prefixResult_ext_cache (rS := ((pS.1, pS.2.1), pS.2.2))
                  (rF := ((pF.1, pF.2.1), pF.2.2)) hpS hnoS hprev hlenPF (hstepTr fullHist pF)
              | none =>
                rw [PrefixResult_mk_of_none hpS] at hprev
                rcases hprev with ⟨hpEq, hpLe⟩
                have hpEq' : pS = pF := by
                  rcases pS with ⟨a1, b1, c1⟩; rcases pF with ⟨a2, b2, c2⟩
                  simp only [Prod.mk.injEq] at hpEq ⊢; exact ⟨hpEq.1.1, hpEq.1.2, hpEq.2⟩
                rw [hpEq']
                simp only [mkStep, hpFnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                  at hcf ⊢
                have h1c := evalStageTermAux_correct ih (Sum.elim a ![pF.1, pF.2.1]) stepT
                have h2c := evalStageTermAux_correct ih (Sum.elim a ![pF.1 + 1]) bndT
                exact seqComp_prefix (tBound := tBound) (x₀ := x₀) (hist := hist)
                  (fullHist := fullHist)
                  (fun h => evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![pF.1, pF.2.1])
                    stepT x₀ h)
                  (fun h => evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![pF.1 + 1])
                    bndT x₀ h)
                  (fun u w => (pF.1 + 1, min u w))
                  (fun h => h1c.1 x₀ h) (fun h => h2c.1 x₀ h)
                  (fun s' => h1c.2.2 x₀ hist fullHist s' hp)
                  (fun s' => h2c.2.2 x₀ hist fullHist s' hp)
                  pF.2.2 hpFnone hlenPF hpLe hcf
          have hfinal := hind cnt hfinFnone
          change PrefixResult tBound x₀ hist fullHist
            (if (iterFun cnt (mkStep hist) (0, w₀, st)).2.2.2.2.isSome then
              (0, (iterFun cnt (mkStep hist) (0, w₀, st)).2.2)
              else ((iterFun cnt (mkStep hist) (0, w₀, st)).2.1,
                (iterFun cnt (mkStep hist) (0, w₀, st)).2.2))
            (if (iterFun cnt (mkStep fullHist) (0, w₀, st)).2.2.2.2.isSome then
              (0, (iterFun cnt (mkStep fullHist) (0, w₀, st)).2.2)
              else ((iterFun cnt (mkStep fullHist) (0, w₀, st)).2.1,
                (iterFun cnt (mkStep fullHist) (0, w₀, st)).2.2))
          simp only [hfinFnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          cases hfinS : (iterFun cnt (mkStep hist) (0, w₀, st)).2.2.2.2 with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hfinal ⊢
            rw [PrefixResult_mk_of_none hfinS] at hfinal; rw [PrefixResult_mk_of_none hfinS]
            rcases hfinal with ⟨hEq, hLe⟩
            exact ⟨by simp only [Prod.mk.injEq] at hEq ⊢; exact ⟨hEq.1.2, hEq.2⟩, hLe⟩
          | some q =>
            simp only [Option.isSome_some, ↓reduceIte] at hfinal ⊢
            rw [PrefixResult_mk_of_some hfinS] at hfinal; rw [PrefixResult_mk_of_some hfinS]
            exact hfinal
        · simp [hn, PrefixResult_mk_of_none hs, hle]
      | @search m' ψ hψ =>
        let ψ' : (PVSeqLangStage i k).BoundedFormula (Fin m') 1 := ψ
        have hψ' : ψ'.IsQF := hψ
        have hEvS := evalStageFunc_search b tBound ψ' hψ' x₀ hist st args
        have hEvF := evalStageFunc_search b tBound ψ' hψ' x₀ fullHist st args
        replace hf := (congrArg (fun r => r.2.2.2 = none) hEvF).mp hf
        refine (congrArg₂ (PrefixResult tBound x₀ hist fullHist) hEvS hEvF).mpr ?_
        simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        set a : Fin m' → ℕ := fun j => args j.castSucc
        set x := args (Fin.last m')
        set B := boundedNatToUnary x.size (b.fn ![x.size])
        let mkStep (h : List (List (List Bool))) :
            ℕ × Option ℕ × SeqEvalState → ℕ × Option ℕ × SeqEvalState := fun s =>
          if s.2.2.2.2.isSome then (s.1 + 1, s.2.1, s.2.2)
          else if s.2.1.isSome then (s.1 + 1, s.2.1, s.2.2)
          else
            let r0 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1] x₀ h s.2.2
            let r1 := evalStageQFAux (evalStageFunc b tBound k) a ψ' ![s.1 + 1] x₀ h r0.2
            if r1.2.2.2.isSome then (s.1 + 1, none, r1.2)
            else (s.1 + 1, if r0.1 && !r1.1 then some s.1 else none, r1.2)
        have hstepTr : ∀ h s, TraceStep tBound x₀ h s.2.2 (mkStep h s).2.2 := fun h s => by
          dsimp only [mkStep]
          by_cases hA : s.2.2.2.2.isSome
          · simp only [hA, ↓reduceIte]; exact traceStep_refl tBound x₀ h _
          · simp only [hA, Bool.false_eq_true, ↓reduceIte]
            by_cases hB : s.2.1.isSome
            · simp only [hB, ↓reduceIte]; exact traceStep_refl tBound x₀ h _
            · simp only [hB, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;>
                exact traceStep_trans ((evalStageQFAux_correct ih a ψ' hψ' ![s.1]).1 x₀ h s.2.2)
                  ((evalStageQFAux_correct ih a ψ' hψ' ![s.1 + 1]).1 x₀ h _)
        have hiterTrF : ∀ c' : ℕ,
            TraceStep tBound x₀ fullHist st (iterFun c' (mkStep fullHist) (0, none, st)).2.2 := by
          intro c'
          induction c' with
          | zero => rw [iterFun_zero]; exact traceStep_refl tBound x₀ fullHist st
          | succ c' ih' => rw [iterFun_succ]; exact traceStep_trans ih' (hstepTr fullHist _)
        have hfinFnone : (iterFun B (mkStep fullHist) (0, none, st)).2.2.2.2 = none := by
          cases hq : (iterFun B (mkStep fullHist) (0, none, st)).2.2.2.2 with
          | none => rfl
          | some q =>
            change (if (iterFun B (mkStep fullHist) (0, none, st)).2.2.2.2.isSome then
              (0, (iterFun B (mkStep fullHist) (0, none, st)).2.2)
              else ((iterFun B (mkStep fullHist) (0, none, st)).2.1.getD B,
                (iterFun B (mkStep fullHist) (0, none, st)).2.2)).2.2.2 = none at hf
            simp [hq] at hf
        have hind : ∀ c : ℕ,
            (iterFun c (mkStep fullHist) (0, none, st)).2.2.2.2 = none →
            PrefixResult tBound x₀ hist fullHist
              (((iterFun c (mkStep hist) (0, none, st)).1,
                (iterFun c (mkStep hist) (0, none, st)).2.1),
                (iterFun c (mkStep hist) (0, none, st)).2.2)
              (((iterFun c (mkStep fullHist) (0, none, st)).1,
                (iterFun c (mkStep fullHist) (0, none, st)).2.1),
                (iterFun c (mkStep fullHist) (0, none, st)).2.2) := by
          intro c
          induction c with
          | zero =>
            intro _; rw [iterFun_zero, iterFun_zero]; simp [PrefixResult_mk_of_none hs, hle]
          | succ c ihc =>
            intro hcf
            rw [iterFun_succ] at hcf
            rw [iterFun_succ, iterFun_succ]
            set pS := iterFun c (mkStep hist) (0, none, st)
            set pF := iterFun c (mkStep fullHist) (0, none, st)
            have hpFnone : pF.2.2.2.2 = none := by
              cases hq : pF.2.2.2.2 with
              | none => rfl
              | some q => simp [mkStep, hq] at hcf
            have htrPreF : TraceStep tBound x₀ fullHist st pF.2.2 := hiterTrF c
            rcases htrPreF.2.1 with ⟨sufP, hcP, _, _, hrP⟩
            have hlenPF : pF.2.2.2.1.length = pF.2.2.1 := by
              rw [hcP, List.length_append, hlen, hrP hs hpFnone]
            have hprev := ihc hpFnone
            cases hpS : pS.2.2.2.2 with
            | some q =>
              have hnoS : (mkStep hist pS).2.2 = pS.2.2 := by simp [mkStep, hpS]
              exact prefixResult_ext_cache (rS := ((pS.1, pS.2.1), pS.2.2))
                (rF := ((pF.1, pF.2.1), pF.2.2)) hpS hnoS hprev hlenPF (hstepTr fullHist pF)
            | none =>
              rw [PrefixResult_mk_of_none hpS] at hprev
              rcases hprev with ⟨hpEq, hpLe⟩
              have hpEq' : pS = pF := by
                rcases pS with ⟨a1, b1, c1⟩; rcases pF with ⟨a2, b2, c2⟩
                simp only [Prod.mk.injEq] at hpEq ⊢; exact ⟨hpEq.1.1, hpEq.1.2, hpEq.2⟩
              rw [hpEq']
              simp only [mkStep, hpFnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                at hcf ⊢
              cases hfd : pF.2.1 with
              | some idx =>
                simp [PrefixResult_mk_of_none hpFnone, hpLe]
              | none =>
                simp only [hfd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hcf ⊢
                have h0c := evalStageQFAux_correct ih a ψ' hψ' ![pF.1]
                have h1c := evalStageQFAux_correct ih a ψ' hψ' ![pF.1 + 1]
                have hr1Fnone : (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![pF.1 + 1]
                    x₀ fullHist (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![pF.1]
                      x₀ fullHist pF.2.2).2).2.2.2 = none := by
                  cases hq : (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![pF.1 + 1]
                      x₀ fullHist (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![pF.1]
                        x₀ fullHist pF.2.2).2).2.2.2 with
                  | none => rfl
                  | some q => simp [hq] at hcf
                have hpr := seqComp_prefix (tBound := tBound) (x₀ := x₀) (hist := hist)
                  (fullHist := fullHist)
                  (fun h => evalStageQFAux (evalStageFunc b tBound k) a ψ' ![pF.1] x₀ h)
                  (fun h => evalStageQFAux (evalStageFunc b tBound k) a ψ' ![pF.1 + 1] x₀ h)
                  (fun b0 b1 => (pF.1 + 1, if b0 && !b1 then some pF.1 else none))
                  (fun h => h0c.1 x₀ h) (fun h => h1c.1 x₀ h)
                  (fun s' => h0c.2.2 x₀ hist fullHist s' hp)
                  (fun s' => h1c.2.2 x₀ hist fullHist s' hp)
                  pF.2.2 hpFnone hlenPF hpLe hr1Fnone
                simp only [hr1Fnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                cases hr1S : (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![pF.1 + 1] x₀ hist
                    (evalStageQFAux (evalStageFunc b tBound k) a ψ' ![pF.1]
                      x₀ hist pF.2.2).2).2.2.2 with
                | none =>
                  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hpr ⊢
                  rw [PrefixResult_mk_of_none hr1S] at hpr; rw [PrefixResult_mk_of_none hr1S]
                  exact hpr
                | some q =>
                  simp only [Option.isSome_some, ↓reduceIte] at hpr ⊢
                  rw [PrefixResult_mk_of_some hr1S] at hpr; rw [PrefixResult_mk_of_some hr1S]
                  exact hpr
        have hfinal := hind B hfinFnone
        change PrefixResult tBound x₀ hist fullHist
          (if (iterFun B (mkStep hist) (0, none, st)).2.2.2.2.isSome then
            (0, (iterFun B (mkStep hist) (0, none, st)).2.2)
            else ((iterFun B (mkStep hist) (0, none, st)).2.1.getD B,
              (iterFun B (mkStep hist) (0, none, st)).2.2))
          (if (iterFun B (mkStep fullHist) (0, none, st)).2.2.2.2.isSome then
            (0, (iterFun B (mkStep fullHist) (0, none, st)).2.2)
            else ((iterFun B (mkStep fullHist) (0, none, st)).2.1.getD B,
              (iterFun B (mkStep fullHist) (0, none, st)).2.2))
        simp only [hfinFnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        cases hfinS : (iterFun B (mkStep hist) (0, none, st)).2.2.2.2 with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hfinal ⊢
          rw [PrefixResult_mk_of_none hfinS] at hfinal; rw [PrefixResult_mk_of_none hfinS]
          rcases hfinal with ⟨hEq, hLe⟩
          exact ⟨by simp only [Prod.mk.injEq] at hEq ⊢; exact ⟨by rw [hEq.1.2], hEq.2⟩, hLe⟩
        | some q =>
          simp only [Option.isSome_some, ↓reduceIte] at hfinal ⊢
          rw [PrefixResult_mk_of_some hfinS] at hfinal; rw [PrefixResult_mk_of_some hfinS]
          exact hfinal

theorem evalSeqTerm_correct {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b) (tBound : PVFunc i 2)
    (s : (PVSeqLang i).Term (Fin 1)) :
    (∀ x₀ hist st, TraceStep tBound x₀ hist st (evalSeqTerm b tBound s x₀ hist st).2) ∧
    (∀ x₀ hist st fullCache αFn,
      st.2.2 = none → (evalSeqTerm b tBound s x₀ hist st).2.2.2 = none →
      (∃ sf, fullCache = (evalSeqTerm b tBound s x₀ hist st).2.2.1 ++ sf) →
      (∀ p ∈ fullCache, p.2 ≤ tBound.fn ![x₀, p.1]) →
      (∀ u w, αFn u w = if u = x₀ then (cacheLookup fullCache w).getD 0 else 0) →
      (evalSeqTerm b tBound s x₀ hist st).1 =
        @Term.realize (PVSeqLang i) ℕ (pvSeqNatStructure i b αFn) (Fin 1) ![x₀] s) ∧
    (∀ x₀ hist fullHist st,
      HistPrefix hist fullHist → st.2.2 = none → st.2.1.length = st.1 → st.1 ≤ hist.length →
      (evalSeqTerm b tBound s x₀ fullHist st).2.2.2 = none →
      PrefixResult tBound x₀ hist fullHist
        (evalSeqTerm b tBound s x₀ hist st) (evalSeqTerm b tBound s x₀ fullHist st)) := by
  induction s with
  | var a =>
    refine ⟨fun x₀ hist st => by
        simp only [evalSeqTerm_var]; split_ifs <;> exact traceStep_refl _ _ _ _,
      fun _ _ _ _ _ hs _ _ _ _ => by fin_cases a; simp [evalSeqTerm_var, hs],
      fun _ _ _ _ _ hs _ hle _ => by
        simp [evalSeqTerm_var, hs, PrefixResult_mk_of_none hs, hle]⟩
  | func f ts ih =>
    cases f with
    | mk k g =>
      have hk := stageCorrect_all hb tBound k
      let evalArgs := fun x₀ h st => evalSeqVecAux (fun j => evalSeqTerm b tBound (ts j)) x₀ h st
      refine ⟨fun x₀ hist st => ?_, fun x₀ hist st fullCache αFn hs he hfc hcb hα => ?_,
        fun x₀ hist fullHist st hp hs hlen hle hf => ?_⟩
      · change TraceStep tBound x₀ hist st (if st.2.2.isSome then (0, st) else
          if (evalArgs x₀ hist st).2.2.2.isSome then (0, (evalArgs x₀ hist st).2)
          else evalStageFunc b tBound k g x₀ hist (evalArgs x₀ hist st).2
            (evalArgs x₀ hist st).1).2
        by_cases h1 : st.2.2.isSome
        · simp only [h1, ↓reduceIte]; exact traceStep_refl tBound x₀ hist st
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (evalArgs x₀ hist st).2.2.2.isSome
          · simp only [h2, ↓reduceIte]; exact evalSeqVecAux_trace (fun j => (ih j).1) x₀ hist st
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            exact traceStep_trans (evalSeqVecAux_trace (fun j => (ih j).1) x₀ hist st)
              (hk.trace g x₀ hist _ _)
      · have hEqDef : evalSeqTerm b tBound (Term.func (.mk k g) ts) x₀ hist st =
            if (evalArgs x₀ hist st).2.2.2.isSome then (0, (evalArgs x₀ hist st).2)
            else evalStageFunc b tBound k g x₀ hist (evalArgs x₀ hist st).2
              (evalArgs x₀ hist st).1 := by
          simp only [evalSeqTerm_func, hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hEqDef] at he hfc ⊢
        by_cases hargs : (evalArgs x₀ hist st).2.2.2.isSome
        · simp only [hargs, ↓reduceIte] at he
          cases hq : (evalArgs x₀ hist st).2.2.2 with
          | none => simp [hq] at hargs
          | some q => simp [hq] at he
        · simp only [hargs, Bool.false_eq_true, ↓reduceIte] at he hfc ⊢
          have hargsNone : (evalArgs x₀ hist st).2.2.2 = none :=
            Option.not_isSome_iff_eq_none.mp (by simpa using hargs)
          have htrF := hk.trace g x₀ hist (evalArgs x₀ hist st).2 (evalArgs x₀ hist st).1
          rcases htrF.2.1 with ⟨sufF, hcF, _, _, _⟩
          rcases hfc with ⟨sf, hsf⟩
          have hargsEq : (evalArgs x₀ hist st).1 = fun j =>
              @Term.realize (PVSeqLang i) ℕ (pvSeqNatStructure i b αFn) (Fin 1) ![x₀] (ts j) :=
            evalSeqVecAux_sound (fun j st' => (ih j).1 x₀ hist st')
              (fun j st' hs' he' hfc' => (ih j).2.1 x₀ hist st' fullCache αFn hs' he' hfc' hcb hα)
              st hs hargsNone ⟨sufF ++ sf, by rw [hsf, hcF, List.append_assoc]⟩
          rw [hk.sound g x₀ hist _ _ fullCache αFn hargsNone he ⟨sf, hsf⟩ hcb hα, hargsEq]; rfl
      · have hEqDef : ∀ h, evalSeqTerm b tBound (Term.func (.mk k g) ts) x₀ h st =
            if (evalArgs x₀ h st).2.2.2.isSome then (0, (evalArgs x₀ h st).2)
            else evalStageFunc b tBound k g x₀ h (evalArgs x₀ h st).2
              (evalArgs x₀ h st).1 := fun h => by
          simp only [evalSeqTerm_func, hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hEqDef fullHist] at hf
        rw [hEqDef hist, hEqDef fullHist]
        by_cases hargsF : (evalArgs x₀ fullHist st).2.2.2.isSome
        · simp only [hargsF, ↓reduceIte] at hf
          cases hq : (evalArgs x₀ fullHist st).2.2.2 with
          | none => simp [hq] at hargsF
          | some q => simp [hq] at hf
        · simp only [hargsF, Bool.false_eq_true, ↓reduceIte] at hf ⊢
          have hargsFnone : (evalArgs x₀ fullHist st).2.2.2 = none :=
            Option.not_isSome_iff_eq_none.mp (by simpa using hargsF)
          have hprArgs := evalSeqVecAux_prefix (fun j => (ih j).1) (fun j => (ih j).2.2)
            x₀ hist fullHist st hp hs hlen hle hargsFnone
          rcases (evalSeqVecAux_trace (tBound := tBound) (fun j => (ih j).1) x₀ fullHist st).2.1
            with ⟨sufA, hcA, _, _, hrA⟩
          have hlenA : (evalArgs x₀ fullHist st).2.2.1.length = (evalArgs x₀ fullHist st).2.1 := by
            rw [hcA, List.length_append, hlen, hrA hs hargsFnone]
          by_cases hargsS : (evalArgs x₀ hist st).2.2.2.isSome
          · simp only [hargsS, ↓reduceIte]
            cases hq : (evalArgs x₀ hist st).2.2.2 with
            | none => simp [hq] at hargsS
            | some q =>
              exact prefixResult_ext_cache hq rfl hprArgs hlenA (hk.trace g x₀ fullHist _ _)
          · simp only [hargsS, Bool.false_eq_true, ↓reduceIte]
            have hargsSnone : (evalArgs x₀ hist st).2.2.2 = none :=
              Option.not_isSome_iff_eq_none.mp (by simpa using hargsS)
            dsimp only [evalArgs] at hargsSnone
            rw [PrefixResult_of_none hargsSnone] at hprArgs
            rcases hprArgs with ⟨hArgsEq, hArgsLe⟩
            rw [show evalArgs x₀ hist st = evalArgs x₀ fullHist st from hArgsEq]
            exact hk.prefixOk g x₀ hist fullHist _ _ hp hargsFnone hlenA hArgsLe hf

theorem evalStageFunc_trace {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b) (tBound : PVFunc i 2)
    (k : ℕ) {m : ℕ} (f : PVSeqFuncStage i k m) (x₀ : ℕ) (hist : List (List (List Bool)))
    (st : SeqEvalState) (args : Fin m → ℕ) :
    TraceStep tBound x₀ hist st (evalStageFunc b tBound k f x₀ hist st args).2 :=
  (stageCorrect_all hb tBound k).trace f x₀ hist st args

theorem evalStageTermAux_trace {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b) (tBound : PVFunc i 2)
    (k : ℕ) {α : Type} (v : α → ℕ) (t : (PVSeqLangStage i k).Term α) (x₀ : ℕ)
    (hist : List (List (List Bool))) (st : SeqEvalState) :
    TraceStep tBound x₀ hist st (evalStageTermAux (evalStageFunc b tBound k) v t x₀ hist st).2 :=
  (evalStageTermAux_correct (stageCorrect_all hb tBound k) v t).1 x₀ hist st

theorem evalStageQFAux_trace {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b) (tBound : PVFunc i 2)
    (k : ℕ) {α : Type} {r : ℕ} (v : α → ℕ) (φ : (PVSeqLangStage i k).BoundedFormula α r)
    (xs : Fin r → ℕ) (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    TraceStep tBound x₀ hist st
      (evalStageQFAux (evalStageFunc b tBound k) v φ xs x₀ hist st).2 := by
  induction φ generalizing st with
  | falsum => exact traceStep_refl tBound x₀ hist st
  | equal t₁ t₂ =>
    simp only [evalStageQFAux_equal]; split_ifs
    · exact traceStep_refl tBound x₀ hist st
    · exact traceStep_trans (evalStageTermAux_trace hb tBound k _ t₁ x₀ hist st)
        (evalStageTermAux_trace hb tBound k _ t₂ x₀ hist _)
  | rel R ts =>
    cases R; simp only [evalStageQFAux_rel]; split_ifs
    · exact traceStep_refl tBound x₀ hist st
    · exact traceStep_trans (evalStageTermAux_trace hb tBound k _ (ts 0) x₀ hist st)
        (evalStageTermAux_trace hb tBound k _ (ts 1) x₀ hist _)
  | imp φ₁ φ₂ ih1 ih2 =>
    simp only [evalStageQFAux_imp]; split_ifs
    · exact traceStep_refl tBound x₀ hist st
    · exact traceStep_trans (ih1 xs st) (ih2 xs _)
  | all _ _ => exact traceStep_refl tBound x₀ hist st

end Papers.arxiv_2602_19934
