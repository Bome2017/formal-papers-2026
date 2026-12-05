module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26684.BasicProperties
public import Papers.arxiv_2606_26684.Defs

import Mathlib.Data.Set.Subsingleton

/-!
# Fundamental Inclusions: Theorems 1 and 2

Formalization of Theorem 1 (`\label{Th-PCFAinnfPCFA}`, `main.tex:363-371`) and Theorem 2
(`\label{Th-nfPCFAkinkFA}`, `main.tex:384-393`) of Jana Schulz, *"Parallel Communicating Finite
Automata: The Non-Forgetting Model"* (`arXiv:2606.26684`), together with the corresponding
multi-head inclusions for classical `PCFA(k)` and degree-1 equalities.

## Main results

* `pcfaFamily_centralized_subset_nfPCFAFamily` (Theorem 1):
  `ℒ(X(k)) ⊆ ℒ(nfX(k))` and `ℒ(DX(k)) ⊆ ℒ(nfDX(k))` for `X ∈ {CPCFA, RCPCFA}`.
* `nfPCFAFamily_subset_kNFALang`, `nfPCFAFamily_det_subset_kDFALang` (Theorem 2):
  `ℒ(nfX(k)) ⊆ ℒ(k-NFA)` and `ℒ(nfDX(k)) ⊆ ℒ(k-DFA)` for all variants `X`.
* `pcfaFamily_subset_kNFALang`, `pcfaFamily_det_subset_kDFALang`: classical `PCFA(k)`
  inclusions into `k-NFA` / `k-DFA`.
* `nfDCPCFA_one_eq_oneDFA`, `nfPCFA_one_eq_oneNFA`, `nfPCFA_one_eq_regular`: degree-1
  characterization linking `nfPCFA(1)` to `1-NFA`, `1-DFA`, and regular languages.
-/

public section

namespace Papers.arxiv_2606_26684

universe u v

/-! ### Theorem 1: Centralized `PCFA(k)` are simulated by `nfPCFA(k)` (`main.tex:363-371`) -/

section Theorem1

variable {k : ℕ} {α : Type u} {S : Type v}

/-- Simulate a centralized classical `PCFA(k)` `A` by an `nfPCFA(k)` with projection aggregation
`κ_i'(s_i, s_j) = {s_j}` and stationary-move encoding of `λ`-transitions (Theorem 1,
`\label{Th-PCFAinnfPCFA}`, `main.tex:363-371`). -/
def PCFA.toNfPCFA (A : PCFA k α S) : NfPCFA k α (fun _ => S) where
  δ i s a :=
    { x | (∃ st, st ∈ A.δ i s .eps ∧
            x = (match st with
              | .state p => .innate p
              | .query j hne => .query s j hne, .stay)) ∨
          (∃ st, st ∈ A.δ i s (.sym a) ∧
            x = (match st with
              | .state p => .innate p
              | .query j hne => .query s j hne, .right)) }
  κ _ _ _ sj := {sj}
  init := A.init
  accept := A.accept

theorem PCFA.isDeterministic_toNfPCFA {A : PCFA k α S} (hdet : A.IsDeterministic) :
    A.toNfPCFA.IsDeterministic := by
  rw [PCFA.isDeterministic_iff] at hdet
  rw [NfPCFA.isDeterministic_iff, NfPCFA.isSingleValuedKappa_iff]
  refine ⟨fun i s a x₁ hx₁ x₂ hx₂ => ?_, fun _ _ _ _ => Set.subsingleton_singleton⟩
  rcases hdet i s with ⟨heps, hsym, hdisj⟩
  rcases hx₁ with ⟨st₁, h1, rfl⟩ | ⟨st₁, h1, rfl⟩
  · rcases hx₂ with ⟨st₂, h2, rfl⟩ | ⟨st₂, h2, rfl⟩
    · rw [heps h1 h2]
    · rw [hdisj a ⟨st₁, h1⟩] at h2; exact False.elim h2
  · rcases hx₂ with ⟨st₂, h2, rfl⟩ | ⟨st₂, h2, rfl⟩
    · rw [hdisj a ⟨st₂, h2⟩] at h1; exact False.elim h1
    · rw [hsym a h1 h2]

theorem PCFA.isCentralized_toNfPCFA {A : PCFA k α S} {c₀ : Fin k}
    (hcent : A.IsCentralizedAt c₀) : A.toNfPCFA.IsCentralizedAt c₀ := by
  rw [PCFA.isCentralizedAt_iff] at hcent
  rw [NfPCFA.isCentralizedAt_iff]
  intro i hne s a st' d hmem
  rcases hmem with ⟨st, hst, hpair⟩ | ⟨st, hst, hpair⟩ <;>
  · have hq := hcent i hne s _ st hst
    cases st with
    | state p =>
      rcases Prod.mk.inj hpair with ⟨rfl, _⟩; rfl
    | query j hne' => exact False.elim (Bool.noConfusion hq)

private def pcfaCfgOfNf (c : NfPCFAConfig k α (fun _ => S)) : PCFAConfig k α S where
  state i := match c.state i with | .innate s => .state s | .query _ j hne => .query j hne
  tape := c.tape

private noncomputable def nfCfgOfPCFAInnate (c : PCFAConfig k α S)
    (hinn : ∀ i, ∃ s : S, c.state i = .state s) : NfPCFAConfig k α (fun _ => S) where
  state i := .innate (match c.state i with | .state s => s | .query _ _ => (hinn i).choose)
  tape := c.tape

private def CenteredOnlyAt (c₀ : Fin k) (c : NfPCFAConfig k α (fun _ => S)) : Prop :=
  ∀ i, i ≠ c₀ → (c.state i).isQuery = false

private theorem pcfaCfgOfNf_state_of_isQuery_false {c : NfPCFAConfig k α (fun _ => S)} {i : Fin k}
    (h : (c.state i).isQuery = false) :
    (pcfaCfgOfNf c).state i = .state (c.state i).innateState := by
  cases hci : c.state i with
  | innate s => simp [pcfaCfgOfNf, hci]
  | query _ _ _ => rw [hci] at h; exact Bool.noConfusion h

private theorem pcfaCfgOfNf_isAnsweredTarget {c₀ : Fin k}
    {c : NfPCFAConfig k α (fun _ => S)} (hc : CenteredOnlyAt c₀ c) (j : Fin k) :
    (pcfaCfgOfNf c).IsAnsweredTarget j ↔ c.IsQueried j := by
  rw [PCFAConfig.isAnsweredTarget_iff, NfPCFAConfig.isQueried_iff]
  constructor
  · rintro ⟨_, i, hne, hi⟩
    cases hci : c.state i with
    | innate _ => simp [pcfaCfgOfNf, hci] at hi
    | query s jt hjt =>
      simp only [pcfaCfgOfNf, hci, PCFAState.query.injEq] at hi
      subst hi
      exact ⟨i, s, hne, hci⟩
  · rintro ⟨i, s, hne, hi⟩
    have hic0 : i = c₀ := by
      by_contra hne0
      have := hc i hne0
      rw [hi] at this
      exact Bool.noConfusion this
    have hjinn := hc j (hic0 ▸ hne)
    exact ⟨⟨(c.state j).innateState, pcfaCfgOfNf_state_of_isQuery_false hjinn⟩,
      i, hne, by simp [pcfaCfgOfNf, hi]⟩

private theorem pcfa_toNf_step_backward {A : PCFA k α S} {c₀ : Fin k}
    (hcent : A.IsCentralizedAt c₀) (ret : Bool)
    {c₁ c₂ : NfPCFAConfig k α (fun _ => S)} (hc1 : CenteredOnlyAt c₀ c₁)
    (hstep : A.toNfPCFA.Step ret c₁ c₂) :
    CenteredOnlyAt c₀ c₂ ∧ A.Step ret (pcfaCfgOfNf c₁) (pcfaCfgOfNf c₂) := by
  have hcent' := (NfPCFA.isCentralizedAt_iff _ c₀).1 (PCFA.isCentralized_toNfPCFA hcent)
  cases hstep with
  | ordinary hinn hord =>
    rw [NfPCFAConfig.allInnate_iff] at hinn
    have hc2 : CenteredOnlyAt c₀ c₂ := by
      intro i hne
      rcases hord i with ⟨d, hmem, _⟩
      exact hcent' i hne _ _ _ d hmem
    refine ⟨hc2, PCFA.Step.ordinary ?_ ?_⟩
    · intro i
      exact ⟨(c₁.state i).innateState, pcfaCfgOfNf_state_of_isQuery_false (hinn i)⟩
    · intro i
      rcases hord i with ⟨d, hmem, htp⟩
      refine ⟨(c₁.state i).innateState, pcfaCfgOfNf_state_of_isQuery_false (hinn i), ?_⟩
      rcases hmem with ⟨st, hst, hpair⟩ | ⟨st, hst, hpair⟩
      · rcases Prod.mk.inj hpair with ⟨hs2, rfl⟩
        left
        refine ⟨?_, htp⟩
        have : (pcfaCfgOfNf c₂).state i = st := by
          cases st <;> simp [pcfaCfgOfNf, hs2]
        rw [this]; exact hst
      · rcases Prod.mk.inj hpair with ⟨hs2, rfl⟩
        right
        refine ⟨?_, htp⟩
        have : (pcfaCfgOfNf c₂).state i = st := by
          cases st <;> simp [pcfaCfgOfNf, hs2]
        rw [this]; exact hst
  | comm hq htape hstate =>
    have hc2 : CenteredOnlyAt c₀ c₂ := by
      intro i _
      rcases hstate i with ⟨p, hp, _, _⟩
      rw [hp]; rfl
    refine ⟨hc2, PCFA.Step.comm ?_ htape ?_⟩
    · rcases hq with ⟨i, hi⟩
      cases hci : c₁.state i with
      | innate _ => rw [hci] at hi; exact Bool.noConfusion hi
      | query s j hne =>
        exact ⟨j, (pcfaCfgOfNf_isAnsweredTarget hc1 j).2
          ((NfPCFAConfig.isQueried_iff _ _).2 ⟨i, s, hne, hci⟩)⟩
    · intro i
      rcases hstate i with ⟨p, hp, hy, hn⟩
      constructor
      · rintro ⟨h1, h2⟩
        have hp' := hy ⟨h1, (pcfaCfgOfNf_isAnsweredTarget hc1 i).1 h2⟩
        simp [pcfaCfgOfNf, hp, hp', PCFA.toNfPCFA]
      · intro hnot
        have hnot' : ¬ (ret = true ∧ c₁.IsQueried i) := fun ⟨h1, h2⟩ =>
          hnot ⟨h1, (pcfaCfgOfNf_isAnsweredTarget hc1 i).2 h2⟩
        have hni := hn hnot'
        simp only [pcfaCfgOfNf, hp]
        cases hci : c₁.state i with
        | innate s =>
          simp only [hci] at hni
          rw [hni]
        | query t j hne =>
          simp only [hci, PCFA.toNfPCFA, Set.mem_singleton_iff] at hni
          have hic0 : i = c₀ := by
            by_contra hne0
            have := hc1 i hne0; rw [hci] at this; exact Bool.noConfusion this
          have hjinn := hc1 j (hic0 ▸ hne)
          cases hcj : c₁.state j with
          | innate sj =>
            simp only [hcj, CompState.innateState_innate] at hni
            simp [hcj, hni]
          | query _ _ _ => rw [hcj] at hjinn; exact Bool.noConfusion hjinn

private theorem pcfa_toNf_step_forward {A : PCFA k α S} {c₀ : Fin k}
    (hcent : A.IsCentralizedAt c₀) (ret : Bool)
    {c₁ c₂ : PCFAConfig k α S}
    (honly1 : ∀ i, i ≠ c₀ → (c₁.state i).isQuery = false)
    (hstep : A.Step ret c₁ c₂) :
    (∀ i, i ≠ c₀ → (c₂.state i).isQuery = false) ∧
    ∀ c₁' : NfPCFAConfig k α (fun _ => S), pcfaCfgOfNf c₁' = c₁ →
      ∃ c₂' : NfPCFAConfig k α (fun _ => S),
        pcfaCfgOfNf c₂' = c₂ ∧ A.toNfPCFA.Step ret c₁' c₂' := by
  have hcent' := (PCFA.isCentralizedAt_iff _ c₀).1 hcent
  cases hstep with
  | ordinary hinn hord =>
    have honly2 : ∀ i, i ≠ c₀ → (c₂.state i).isQuery = false := by
      intro i hne
      rcases hord i with ⟨s, _, ⟨hmem, _⟩ | ⟨hmem, _⟩⟩
      · exact hcent' i hne s .eps _ hmem
      · exact hcent' i hne s _ _ hmem
    refine ⟨honly2, fun c₁' hproj => ?_⟩
    have hc1_inn : c₁'.AllInnate :=
      (NfPCFAConfig.allInnate_iff _).2 fun i => by
        rcases hinn i with ⟨s, hsi⟩
        have heq := congrFun (congrArg PCFAConfig.state hproj) i
        rw [hsi] at heq
        cases h : c₁'.state i with
        | innate _ => rfl
        | query _ _ _ => simp [pcfaCfgOfNf, h] at heq
    let c₂' : NfPCFAConfig k α (fun _ => S) :=
      { state := fun i =>
          match c₂.state i with
          | .state p => .innate p
          | .query j hne => .query (c₁'.state i).innateState j hne
        tape := c₂.tape }
    refine ⟨c₂', ?_, ?_⟩
    · apply PCFAConfig.ext
      · funext i
        simp only [pcfaCfgOfNf, c₂']
        cases c₂.state i <;> rfl
      · rfl
    · apply NfPCFA.Step.ordinary hc1_inn
      intro i
      rcases hord i with ⟨s, hsi, hmv⟩
      have hs_eq : (c₁'.state i).innateState = s := by
        have heq := congrFun (congrArg PCFAConfig.state hproj) i
        rw [hsi] at heq
        cases h : c₁'.state i with
        | innate t => simp only [pcfaCfgOfNf, h, PCFAState.state.injEq] at heq; exact heq
        | query _ _ _ => simp [pcfaCfgOfNf, h] at heq
      have htp_eq : c₁'.tape i = c₁.tape i := congrFun (congrArg PCFAConfig.tape hproj) i
      rw [hs_eq, htp_eq]
      rcases hmv with ⟨hmem, htp⟩ | ⟨hmem, htp⟩
      · refine ⟨.stay, Or.inl ⟨c₂.state i, hmem, ?_⟩, htp⟩
        simp only [c₂', hs_eq]
      · refine ⟨.right, Or.inr ⟨c₂.state i, hmem, ?_⟩, htp⟩
        simp only [c₂', hs_eq]
  | comm hres htape hstate =>
    have honly2 : ∀ i, i ≠ c₀ → (c₂.state i).isQuery = false := by
      intro i hne
      rcases hstate i with ⟨hy, hn⟩
      by_cases hr : ret = true ∧ c₁.IsAnsweredTarget i
      · rw [hy hr]; rfl
      · have hni := hn hr
        have hqi := honly1 i hne
        cases hci : c₁.state i with
        | state s => simp only [hci] at hni; rw [hni]; rfl
        | query _ _ => rw [hci] at hqi; exact Bool.noConfusion hqi
    refine ⟨honly2, fun c₁' hproj => ?_⟩
    have hc1'_only : CenteredOnlyAt c₀ c₁' := by
      intro i hne
      have heq := congrFun (congrArg PCFAConfig.state hproj) i
      have hqi := honly1 i hne
      cases h : c₁'.state i with
      | innate _ => rfl
      | query _ _ _ =>
        simp only [pcfaCfgOfNf, h] at heq
        rw [← heq] at hqi
        exact Bool.noConfusion hqi
    have hc2_inn : ∀ i, ∃ s : S, c₂.state i = .state s := by
      intro i
      rcases hstate i with ⟨hy, hn⟩
      by_cases hr : ret = true ∧ c₁.IsAnsweredTarget i
      · exact ⟨A.init i, hy hr⟩
      · have hni := hn hr
        cases hci : c₁.state i with
        | state s => simp only [hci] at hni; exact ⟨s, hni⟩
        | query j hne =>
          simp only [hci] at hni
          have hic0 : i = c₀ := by
            by_contra hne0
            have := honly1 i hne0; rw [hci] at this; exact Bool.noConfusion this
          have hjq := honly1 j (hic0 ▸ hne)
          cases hcj : c₁.state j with
          | state sj => simp only [hcj] at hni; exact ⟨sj, hni⟩
          | query _ _ => rw [hcj] at hjq; exact Bool.noConfusion hjq
    let c₂' : NfPCFAConfig k α (fun _ => S) := nfCfgOfPCFAInnate c₂ hc2_inn
    refine ⟨c₂', ?_, ?_⟩
    · apply PCFAConfig.ext
      · funext i
        rcases hc2_inn i with ⟨s, hs⟩
        simp [pcfaCfgOfNf, c₂', nfCfgOfPCFAInnate, hs]
      · rfl
    · apply NfPCFA.Step.comm
      · rcases hres with ⟨j, hj⟩
        rw [PCFAConfig.isAnsweredTarget_iff] at hj
        rcases hj with ⟨_, i, hne, hi⟩
        have heq := congrFun (congrArg PCFAConfig.state hproj) i
        rw [hi] at heq
        cases h : c₁'.state i with
        | innate _ => simp [pcfaCfgOfNf, h] at heq
        | query _ _ _ => exact ⟨i, by rw [h]; rfl⟩
      · have htp := congrArg PCFAConfig.tape hproj
        exact htape.trans htp.symm
      · intro i
        rcases hc2_inn i with ⟨p, hp⟩
        refine ⟨p, by simp [c₂', nfCfgOfPCFAInnate, hp], ?_, ?_⟩
        · rintro ⟨h1, h2⟩
          have htar : c₁.IsAnsweredTarget i := by
            rw [← hproj]
            exact (pcfaCfgOfNf_isAnsweredTarget hc1'_only i).2 h2
          have := (hstate i).1 ⟨h1, htar⟩
          rw [hp] at this
          exact PCFAState.state.inj this
        · intro hnot
          have hnot1 : ¬ (ret = true ∧ c₁.IsAnsweredTarget i) := by
            rintro ⟨h1, h2⟩
            rw [← hproj] at h2
            exact hnot ⟨h1, (pcfaCfgOfNf_isAnsweredTarget hc1'_only i).1 h2⟩
          have hni := (hstate i).2 hnot1
          have heqi := congrFun (congrArg PCFAConfig.state hproj) i
          cases hci' : c₁'.state i with
          | innate s =>
            simp only [pcfaCfgOfNf, hci'] at heqi
            simp only [← heqi, hp, PCFAState.state.injEq] at hni
            exact hni
          | query t j hne =>
            simp only [pcfaCfgOfNf, hci'] at heqi
            have heqj := congrFun (congrArg PCFAConfig.state hproj) j
            have hic0 : i = c₀ := by
              by_contra hne0
              have := hc1'_only i hne0; rw [hci'] at this; exact Bool.noConfusion this
            have hjinn := hc1'_only j (hic0 ▸ hne)
            have heqj' := pcfaCfgOfNf_state_of_isQuery_false hjinn
            rw [heqj'] at heqj
            simp only [← heqi, ← heqj, hp, PCFAState.state.injEq] at hni
            exact hni

/-- Every centralized classical `PCFA(k)` accepts the exact same language as `A.toNfPCFA`. -/
theorem PCFA.language_toNfPCFA {A : PCFA k α S} (hcent : A.IsCentralized) (ret : Bool) :
    A.toNfPCFA.language ret = A.language ret := by
  rw [PCFA.isCentralized_iff] at hcent
  rcases hcent with ⟨c₀, hc₀⟩
  ext w
  rw [NfPCFA.mem_language_iff, PCFA.mem_language_iff, NfPCFA.accepts_iff, PCFA.accepts_iff]
  have hinit : pcfaCfgOfNf (A.toNfPCFA.initConfig w) = A.initConfig w := by
    apply PCFAConfig.ext <;> funext i <;> rfl
  constructor
  · rintro ⟨c', hreach, hacc⟩
    rw [NfPCFA.isAcceptingConfig_iff] at hacc
    have hback : ∀ c1 c2, Relation.ReflTransGen (A.toNfPCFA.Step ret) c1 c2 →
        CenteredOnlyAt c₀ c1 →
        CenteredOnlyAt c₀ c2 ∧
          Relation.ReflTransGen (A.Step ret) (pcfaCfgOfNf c1) (pcfaCfgOfNf c2) := by
      intro c1 c2 hr
      induction hr with
      | refl => intro hc1; exact ⟨hc1, .refl⟩
      | tail _ hstep ih =>
        intro hc1
        rcases ih hc1 with ⟨hcm, hrm⟩
        rcases pcfa_toNf_step_backward hc₀ ret hcm hstep with ⟨hcn, hsn⟩
        exact ⟨hcn, .tail hrm hsn⟩
    rcases hback _ _ hreach (fun _ _ => rfl) with ⟨_, hrc⟩
    rw [hinit] at hrc
    refine ⟨pcfaCfgOfNf c', hrc, (PCFA.isAcceptingConfig_iff _ _).2 ⟨?_, ?_⟩⟩
    · intro j
      exact ⟨(c'.state j).innateState,
        pcfaCfgOfNf_state_of_isQuery_false ((NfPCFAConfig.allInnate_iff _).1 hacc.1 j)⟩
    · rcases hacc.2 with ⟨i, hiacc, hiδ⟩
      refine ⟨i, (c'.state i).innateState,
        pcfaCfgOfNf_state_of_isQuery_false ((NfPCFAConfig.allInnate_iff _).1 hacc.1 i),
        hiacc, ?_, ?_⟩
      · ext st
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hmem
        cases st with
        | state p =>
          have : (CompState.innate p, Move.stay) ∈
              A.toNfPCFA.δ i (c'.state i).innateState (headSym (c'.tape i)) :=
            Or.inl ⟨.state p, hmem, rfl⟩
          rw [hiδ] at this; exact this
        | query j hne =>
          have : (CompState.query (c'.state i).innateState j hne, Move.stay) ∈
              A.toNfPCFA.δ i (c'.state i).innateState (headSym (c'.tape i)) :=
            Or.inl ⟨.query j hne, hmem, rfl⟩
          rw [hiδ] at this; exact this
      · ext st
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hmem
        cases st with
        | state p =>
          have : (CompState.innate p, Move.right) ∈
              A.toNfPCFA.δ i (c'.state i).innateState (headSym (c'.tape i)) :=
            Or.inr ⟨.state p, hmem, rfl⟩
          rw [hiδ] at this; exact this
        | query j hne =>
          have : (CompState.query (c'.state i).innateState j hne, Move.right) ∈
              A.toNfPCFA.δ i (c'.state i).innateState (headSym (c'.tape i)) :=
            Or.inr ⟨.query j hne, hmem, rfl⟩
          rw [hiδ] at this; exact this
  · rintro ⟨c, hreach, hacc⟩
    rw [PCFA.isAcceptingConfig_iff] at hacc
    have hfwd : ∀ c1 c2, Relation.ReflTransGen (A.Step ret) c1 c2 →
        (∀ i, i ≠ c₀ → (c1.state i).isQuery = false) →
        ∀ c1', pcfaCfgOfNf c1' = c1 →
        ∃ c2', pcfaCfgOfNf c2' = c2 ∧
          Relation.ReflTransGen (A.toNfPCFA.Step ret) c1' c2' := by
      intro c1 c2 hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ c1' h1; exact ⟨c1', h1, .refl⟩
      | head hstep _ ih =>
        intro honly1 c1' h1
        rcases pcfa_toNf_step_forward hc₀ ret honly1 hstep with ⟨honly2, hlift⟩
        rcases hlift c1' h1 with ⟨c2', h2, hs'⟩
        rcases ih honly2 c2' h2 with ⟨c3', h3, hr'⟩
        exact ⟨c3', h3, .head hs' hr'⟩
    rcases hfwd _ _ hreach (fun _ _ => rfl) (A.toNfPCFA.initConfig w) hinit with ⟨c', hc', hrc'⟩
    have hc'_inn : c'.AllInnate :=
      (NfPCFAConfig.allInnate_iff _).2 fun i => by
        rcases hacc.1 i with ⟨s, hs⟩
        have heq := congrFun (congrArg PCFAConfig.state hc') i
        rw [hs] at heq
        cases h : c'.state i with
        | innate _ => rfl
        | query _ _ _ => simp [pcfaCfgOfNf, h] at heq
    refine ⟨c', hrc', (NfPCFA.isAcceptingConfig_iff _ _).2 ⟨hc'_inn, ?_⟩⟩
    rcases hacc.2 with ⟨i, s, hsi, hsacc, heps, hsym⟩
    have hs_eq : (c'.state i).innateState = s := by
      have heq := congrFun (congrArg PCFAConfig.state hc') i
      rw [hsi] at heq
      cases h : c'.state i with
      | innate t => simp only [pcfaCfgOfNf, h, PCFAState.state.injEq] at heq; exact heq
      | query _ _ _ => simp [pcfaCfgOfNf, h] at heq
    have htp_eq : c'.tape i = c.tape i := congrFun (congrArg PCFAConfig.tape hc') i
    refine ⟨i, by rw [hs_eq]; exact hsacc, ?_⟩
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, hs_eq, htp_eq, PCFA.toNfPCFA]
    rintro (⟨st, hst, _⟩ | ⟨st, hst, _⟩)
    · rw [heps] at hst; exact hst
    · rw [hsym] at hst; exact hst

/-- **Theorem 1** (`\label{Th-PCFAinnfPCFA}`, `main.tex:363-371`): for every `k ≥ 1` and
centralized mode (`CPCFA`, `RCPCFA`, deterministic or nondeterministic),
`ℒ(X(k)) ⊆ ℒ(nfX(k))` and `ℒ(DX(k)) ⊆ ℒ(nfDX(k))`. -/
theorem pcfaFamily_centralized_subset_nfPCFAFamily (det ret : Bool) (k : ℕ) (α : Type u) :
    pcfaFamily det true ret k α ⊆ nfPCFAFamily det true ret k α := by
  intro L hL
  rw [mem_pcfaFamily_iff] at hL
  rw [mem_nfPCFAFamily_iff]
  rcases hL with ⟨S, hfin, A, hdet, hcent, hlang⟩
  have hc := hcent rfl
  refine ⟨fun _ => S, fun _ => hfin, A.toNfPCFA,
    fun hd => A.isDeterministic_toNfPCFA (hdet hd),
    fun _ => by
      rw [PCFA.isCentralized_iff] at hc
      rw [NfPCFA.isCentralized_iff]
      exact let ⟨c₀, hc₀⟩ := hc; ⟨c₀, A.isCentralized_toNfPCFA hc₀⟩,
    by rw [A.language_toNfPCFA hc ret, hlang]⟩

theorem cpcfaLang_subset_nfCPCFALang (k : ℕ) (α : Type u) :
    cpcfaLang k α ⊆ nfCPCFALang k α :=
  pcfaFamily_centralized_subset_nfPCFAFamily false false k α

theorem rcpcfaLang_subset_nfRCPCFALang (k : ℕ) (α : Type u) :
    rcpcfaLang k α ⊆ nfRCPCFALang k α :=
  pcfaFamily_centralized_subset_nfPCFAFamily false true k α

theorem dcpcfaLang_subset_nfDCPCFALang (k : ℕ) (α : Type u) :
    dcpcfaLang k α ⊆ nfDCPCFALang k α :=
  pcfaFamily_centralized_subset_nfPCFAFamily true false k α

theorem drcpcfaLang_subset_nfDRCPCFALang (k : ℕ) (α : Type u) :
    drcpcfaLang k α ⊆ nfDRCPCFALang k α :=
  pcfaFamily_centralized_subset_nfPCFAFamily true true k α

end Theorem1

/-! ### Theorem 2: Simulation of `nfPCFA(k)` and `PCFA(k)` by `k`-head FA (`main.tex:384-393`) -/

section Theorem2

variable {k : ℕ} {α : Type u}

/-- Simulate any `nfPCFA(k)` (in non-returning or returning mode `ret`) by a `k`-head finite
automaton storing the tuple of all component states, with `none` as a dedicated halting
accepting sink state (Theorem 2, `\label{Th-nfPCFAkinkFA}`, `main.tex:384-393`). -/
def NfPCFA.toMultiHeadFA {S : Fin k → Type v} (A : NfPCFA k α S) (ret : Bool) :
    MultiHeadFA k α (Option ((i : Fin k) → CompState k (S i) i)) where
  δ st a :=
    match st with
    | none => ∅
    | some s =>
      { p | ((∀ i, (s i).isQuery = false) ∧
             (∃ i, (s i).innateState ∈ A.accept i ∧ A.δ i (s i).innateState (a i) = ∅) ∧
             p = (none, fun _ => .stay)) ∨
            ((∀ i, (s i).isQuery = false) ∧
             (¬ ∃ i, (s i).innateState ∈ A.accept i ∧ A.δ i (s i).innateState (a i) = ∅) ∧
             ∃ (s' : (i : Fin k) → CompState k (S i) i) (d : Fin k → Move),
               p = (some s', d) ∧ ∀ i, (s' i, d i) ∈ A.δ i (s i).innateState (a i)) ∨
            ((∃ i, (s i).isQuery = true) ∧
             ∃ (s' : (i : Fin k) → CompState k (S i) i),
               p = (some s', fun _ => .stay) ∧
               ∀ i, ∃ q : S i, s' i = .innate q ∧
                 (ret = true ∧
                   (∃ (m : Fin k) (t : S m) (hne : i ≠ m), s m = .query t i hne) →
                   q = A.init i) ∧
                 (¬ (ret = true ∧
                   (∃ (m : Fin k) (t : S m) (hne : i ≠ m), s m = .query t i hne)) →
                   match s i with
                   | .innate u => q = u
                   | .query t j _ => q ∈ A.κ i t j (s j).innateState)) }
  init := some (fun i => .innate (A.init i))
  accept := {none}

theorem NfPCFA.isDeterministic_toMultiHeadFA {S : Fin k → Type v}
    {A : NfPCFA k α S} (hdet : A.IsDeterministic) (ret : Bool) :
    (A.toMultiHeadFA ret).IsDeterministic := by
  rw [NfPCFA.isDeterministic_iff, NfPCFA.isSingleValuedKappa_iff] at hdet
  rw [MultiHeadFA.isDeterministic_iff]
  intro st a
  cases st with
  | none => exact Set.subsingleton_empty
  | some s =>
    rintro p₁ hp₁ p₂ hp₂
    rcases hp₁ with ⟨hinn₁, hacc₁, rfl⟩ | ⟨hinn₁, hnacc₁, s₁, d₁, rfl, h1⟩ |
        ⟨⟨iq₁, hiq₁⟩, s₁, rfl, h1⟩
    · rcases hp₂ with ⟨_, _, rfl⟩ | ⟨_, hnacc₂, _⟩ | ⟨⟨iq₂, hiq₂⟩, _⟩
      · rfl
      · exact False.elim (hnacc₂ hacc₁)
      · have := hinn₁ iq₂; rw [hiq₂] at this; exact Bool.noConfusion this
    · rcases hp₂ with ⟨_, hacc₂, _⟩ | ⟨_, _, s₂, d₂, rfl, h2⟩ | ⟨⟨iq₂, hiq₂⟩, _⟩
      · exact False.elim (hnacc₁ hacc₂)
      · have hs : s₁ = s₂ := funext fun i => congrArg Prod.fst (hdet.1 i _ _ (h1 i) (h2 i))
        have hd : d₁ = d₂ := funext fun i => congrArg Prod.snd (hdet.1 i _ _ (h1 i) (h2 i))
        rw [hs, hd]
      · have := hinn₁ iq₂; rw [hiq₂] at this; exact Bool.noConfusion this
    · rcases hp₂ with ⟨hinn₂, _, _⟩ | ⟨hinn₂, _, _⟩ | ⟨_, s₂, rfl, h2⟩
      · have := hinn₂ iq₁; rw [hiq₁] at this; exact Bool.noConfusion this
      · have := hinn₂ iq₁; rw [hiq₁] at this; exact Bool.noConfusion this
      · have hs : s₁ = s₂ := by
          funext i
          rcases h1 i with ⟨q₁, hq₁, hy₁, hn₁⟩
          rcases h2 i with ⟨q₂, hq₂, hy₂, hn₂⟩
          rw [hq₁, hq₂]
          congr 1
          by_cases hr : ret = true ∧
              ∃ (m : Fin k) (t : S m) (hne : i ≠ m), s m = .query t i hne
          · exact (hy₁ hr).trans (hy₂ hr).symm
          · have r1 := hn₁ hr
            have r2 := hn₂ hr
            cases hsi : s i with
            | innate u => simp only [hsi] at r1 r2; exact r1.trans r2.symm
            | query t j hne => simp only [hsi] at r1 r2; exact hdet.2 i t j _ r1 r2
        rw [hs]

theorem NfPCFA.language_toMultiHeadFA {S : Fin k → Type v} (A : NfPCFA k α S) (ret : Bool) :
    (A.toMultiHeadFA ret).language = A.language ret := by
  ext w
  rw [MultiHeadFA.mem_language_iff, NfPCFA.mem_language_iff,
    MultiHeadFA.accepts_iff, NfPCFA.accepts_iff]
  let emb : NfPCFAConfig k α S →
      MultiHeadFAConfig k α (Option ((i : Fin k) → CompState k (S i) i)) := fun c =>
    { state := some c.state, tape := c.tape }
  constructor
  · rintro ⟨cM, hreach, haccM⟩
    rw [MultiHeadFA.isAcceptingConfig_iff] at haccM
    have hnone : cM.state = none := haccM.1
    have hprev : ∀ c1 c2, Relation.ReflTransGen (A.toMultiHeadFA ret).Step c1 c2 →
        ∀ c0, c1 = emb c0 →
        (∃ c, c2 = emb c ∧ Relation.ReflTransGen (A.Step ret) c0 c) ∨
        (∃ c, Relation.ReflTransGen (A.Step ret) c0 c ∧
          A.IsAcceptingConfig c ∧ c2.state = none) := by
      intro c1 c2 hr
      induction hr with
      | refl => intro c0 h0; exact Or.inl ⟨c0, h0, .refl⟩
      | @tail cm cn _ hstep ih =>
        intro c0 h0
        rcases ih c0 h0 with ⟨c, rfl, hrc⟩ | ⟨c, hrc, hacc, hmn⟩
        · rw [MultiHeadFA.step_iff] at hstep
          rcases hstep with ⟨d, hmem, htp⟩
          rcases hmem with ⟨hinn, hacc, hpair⟩ | ⟨hinn, _, s', d', hpair, hδ⟩ |
              ⟨hq, s', hpair, hcomm⟩
          · rcases Prod.mk.inj hpair with ⟨hsn, _⟩
            exact Or.inr ⟨c, hrc,
              (NfPCFA.isAcceptingConfig_iff _ _).2 ⟨(NfPCFAConfig.allInnate_iff _).2 hinn, hacc⟩,
              hsn⟩
          · rcases Prod.mk.inj hpair with ⟨hsn, rfl⟩
            let c' : NfPCFAConfig k α S := { state := s', tape := cn.tape }
            have hcn : cn = emb c' := MultiHeadFAConfig.ext hsn rfl
            have hst : A.Step ret c c' :=
              NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 hinn)
                (fun i => ⟨d i, hδ i, htp i⟩)
            exact Or.inl ⟨c', hcn, .tail hrc hst⟩
          · rcases Prod.mk.inj hpair with ⟨hsn, rfl⟩
            let c' : NfPCFAConfig k α S := { state := s', tape := cn.tape }
            have hcn : cn = emb c' := MultiHeadFAConfig.ext hsn rfl
            have htape : c'.tape = c.tape := funext fun i => by simpa [c'] using htp i
            have hst : A.Step ret c c' := NfPCFA.Step.comm hq htape (fun i => by
              rcases hcomm i with ⟨q, hq_eq, hy, hn⟩
              exact ⟨q, hq_eq, fun ⟨h1, h2⟩ => hy ⟨h1, (NfPCFAConfig.isQueried_iff _ _).1 h2⟩,
                fun hnot => hn (fun ⟨h1, h2⟩ => hnot ⟨h1, (NfPCFAConfig.isQueried_iff _ _).2 h2⟩)⟩)
            exact Or.inl ⟨c', hcn, .tail hrc hst⟩
        · rw [MultiHeadFA.step_iff] at hstep
          rcases hstep with ⟨d, hmem, _⟩
          rw [hmn] at hmem
          exact False.elim hmem
    rcases hprev _ _ hreach (A.initConfig w) rfl with ⟨c, hc, _⟩ | ⟨c, hrc, hacc, _⟩
    · rw [hc] at hnone; cases hnone
    · exact ⟨c, hrc, hacc⟩
  · rintro ⟨c, hreach, hacc⟩
    rw [NfPCFA.isAcceptingConfig_iff] at hacc
    have hfwd : ∀ c1 c2, Relation.ReflTransGen (A.Step ret) c1 c2 →
        Relation.ReflTransGen (A.toMultiHeadFA ret).Step (emb c1) (emb c2) := by
      intro c1 c2 hr
      induction hr with
      | refl => exact .refl
      | @tail cm cn _ hstep ih =>
        refine .tail ih ?_
        rw [MultiHeadFA.step_iff]
        cases hstep with
        | ordinary hinn hord =>
          have hna : ¬ ∃ i, (cm.state i).innateState ∈ A.accept i ∧
              A.δ i (cm.state i).innateState (headSym (cm.tape i)) = ∅ := by
            rintro ⟨i, _, hδ⟩
            rcases hord i with ⟨d, hmem, _⟩
            rw [hδ] at hmem; exact hmem
          choose d hd htp using hord
          refine ⟨d, Or.inr (Or.inl ⟨(NfPCFAConfig.allInnate_iff _).1 hinn, hna,
            cn.state, d, rfl, hd⟩), htp⟩
        | comm hq htape hcomm =>
          refine ⟨fun _ => .stay, Or.inr (Or.inr ⟨hq, cn.state, rfl, fun i => by
            rcases hcomm i with ⟨q, hq_eq, hy, hn⟩
            exact ⟨q, hq_eq, fun ⟨h1, h2⟩ => hy ⟨h1, (NfPCFAConfig.isQueried_iff _ _).2 h2⟩,
              fun hnot => hn (fun ⟨h1, h2⟩ => hnot ⟨h1, (NfPCFAConfig.isQueried_iff _ _).1 h2⟩)⟩⟩),
            fun i => by simp [emb, htape]⟩
    let cFinal : MultiHeadFAConfig k α (Option ((i : Fin k) → CompState k (S i) i)) :=
      { state := none, tape := c.tape }
    have hlast : (A.toMultiHeadFA ret).Step (emb c) cFinal :=
      (MultiHeadFA.step_iff _ _ _).2 ⟨fun _ => .stay,
        Or.inl ⟨(NfPCFAConfig.allInnate_iff _).1 hacc.1, hacc.2, rfl⟩, fun _ => rfl⟩
    exact ⟨cFinal, .tail (hfwd _ _ hreach) hlast,
      (MultiHeadFA.isAcceptingConfig_iff _ _).2 ⟨rfl, rfl⟩⟩

/-- **Theorem 2 (nondeterministic)** (`\label{Th-nfPCFAkinkFA}`, `main.tex:384-393`):
`ℒ(nfX(k)) ⊆ ℒ(k-NFA)` for all `X ∈ {PCFA, CPCFA, RPCFA, RCPCFA}` and `k ≥ 1`. -/
theorem nfPCFAFamily_subset_kNFALang (det cent ret : Bool) (k : ℕ) (α : Type u) :
    nfPCFAFamily det cent ret k α ⊆ kNFALang k α := by
  intro L hL
  rw [mem_nfPCFAFamily_iff] at hL
  rw [mem_kNFALang_iff]
  rcases hL with ⟨S, hfin, A, _, _, hlang⟩
  refine ⟨Option ((i : Fin k) → CompState k (S i) i), ?_, A.toMultiHeadFA ret,
    by rw [A.language_toMultiHeadFA ret, hlang]⟩
  have : ∀ i, Finite (CompState k (S i) i) := fun i => by have := hfin i; infer_instance
  infer_instance

/-- **Theorem 2 (deterministic)** (`\label{Th-nfPCFAkinkFA}`, `main.tex:384-393`):
`ℒ(nfDX(k)) ⊆ ℒ(k-DFA)` for all `X ∈ {PCFA, CPCFA, RPCFA, RCPCFA}` and `k ≥ 1`. -/
theorem nfPCFAFamily_det_subset_kDFALang (cent ret : Bool) (k : ℕ) (α : Type u) :
    nfPCFAFamily true cent ret k α ⊆ kDFALang k α := by
  intro L hL
  rw [mem_nfPCFAFamily_iff] at hL
  rw [mem_kDFALang_iff]
  rcases hL with ⟨S, hfin, A, hdet, _, hlang⟩
  refine ⟨Option ((i : Fin k) → CompState k (S i) i), ?_, A.toMultiHeadFA ret,
    A.isDeterministic_toMultiHeadFA (hdet rfl) ret,
    by rw [A.language_toMultiHeadFA ret, hlang]⟩
  have : ∀ i, Finite (CompState k (S i) i) := fun i => by have := hfin i; infer_instance
  infer_instance

/-- Simulate any classical (forgetting) `PCFA(k)` (in non-returning or returning mode `ret`)
by a `k`-head finite automaton. -/
def PCFA.toMultiHeadFA {S : Type v} (A : PCFA k α S) (ret : Bool) :
    MultiHeadFA k α (Option ((i : Fin k) → PCFAState k S i)) where
  δ st a :=
    match st with
    | none => ∅
    | some s =>
      { p | ((∀ i, ∃ u : S, s i = .state u) ∧
             (∃ (i : Fin k) (u : S), s i = .state u ∧ u ∈ A.accept i ∧
               A.δ i u .eps = ∅ ∧ A.δ i u (.sym (a i)) = ∅) ∧
             p = (none, fun _ => .stay)) ∨
            ((∀ i, ∃ u : S, s i = .state u) ∧
             (¬ ∃ (i : Fin k) (u : S), s i = .state u ∧ u ∈ A.accept i ∧
               A.δ i u .eps = ∅ ∧ A.δ i u (.sym (a i)) = ∅) ∧
             ∃ (s' : (i : Fin k) → PCFAState k S i) (d : Fin k → Move),
               p = (some s', d) ∧ ∀ i, ∃ u : S, s i = .state u ∧
                 ((d i = .stay ∧ s' i ∈ A.δ i u .eps) ∨
                  (d i = .right ∧ s' i ∈ A.δ i u (.sym (a i))))) ∨
            ((∃ j : Fin k, (∃ u : S, s j = .state u) ∧
               ∃ (i : Fin k) (hne : j ≠ i), s i = .query j hne) ∧
             ∃ (s' : (i : Fin k) → PCFAState k S i),
               p = (some s', fun _ => .stay) ∧
               ∀ i,
                 (ret = true ∧ (∃ u : S, s i = .state u) ∧
                   (∃ (l : Fin k) (hne : i ≠ l), s l = .query i hne) →
                   s' i = .state (A.init i)) ∧
                 (¬ (ret = true ∧ (∃ u : S, s i = .state u) ∧
                   (∃ (l : Fin k) (hne : i ≠ l), s l = .query i hne)) →
                   match s i with
                   | .state u => s' i = .state u
                   | .query j hne =>
                     match s j with
                     | .state sj => s' i = .state sj
                     | .query _ _ => s' i = .query j hne)) }
  init := some (fun i => .state (A.init i))
  accept := {none}

theorem PCFA.isDeterministic_toMultiHeadFA {S : Type v}
    {A : PCFA k α S} (hdet : A.IsDeterministic) (ret : Bool) :
    (A.toMultiHeadFA ret).IsDeterministic := by
  rw [PCFA.isDeterministic_iff] at hdet
  rw [MultiHeadFA.isDeterministic_iff]
  intro st a
  cases st with
  | none => exact Set.subsingleton_empty
  | some s =>
    rintro p₁ hp₁ p₂ hp₂
    have hdisj : ∀ (hinn : ∀ i, ∃ u : S, s i = .state u)
        (hres : ∃ j : Fin k, (∃ u : S, s j = .state u) ∧
          ∃ (i : Fin k) (hne : j ≠ i), s i = .query j hne), False := by
      rintro hinn ⟨_, _, i, _, hi⟩
      rcases hinn i with ⟨u, hu⟩
      rw [hi] at hu; cases hu
    rcases hp₁ with ⟨hinn₁, hacc₁, rfl⟩ | ⟨hinn₁, hnacc₁, s₁, d₁, rfl, h1⟩ |
        ⟨hres₁, s₁, rfl, h1⟩
    · rcases hp₂ with ⟨_, _, rfl⟩ | ⟨_, hnacc₂, _⟩ | ⟨hres₂, _⟩
      · rfl
      · exact False.elim (hnacc₂ hacc₁)
      · exact False.elim (hdisj hinn₁ hres₂)
    · rcases hp₂ with ⟨_, hacc₂, _⟩ | ⟨_, _, s₂, d₂, rfl, h2⟩ | ⟨hres₂, _⟩
      · exact False.elim (hnacc₁ hacc₂)
      · have hpair : ∀ i, s₁ i = s₂ i ∧ d₁ i = d₂ i := by
          intro i
          rcases h1 i with ⟨u₁, hu₁, hm₁⟩
          rcases h2 i with ⟨u₂, hu₂, hm₂⟩
          rw [hu₁] at hu₂
          have hu : u₁ = u₂ := PCFAState.state.inj hu₂
          subst hu
          rcases hdet i u₁ with ⟨heps, hsym, hdj⟩
          rcases hm₁ with ⟨hd₁, hs₁⟩ | ⟨hd₁, hs₁⟩
          · rcases hm₂ with ⟨hd₂, hs₂⟩ | ⟨hd₂, hs₂⟩
            · exact ⟨heps hs₁ hs₂, hd₁.trans hd₂.symm⟩
            · rw [hdj (a i) ⟨s₁ i, hs₁⟩] at hs₂; exact False.elim hs₂
          · rcases hm₂ with ⟨hd₂, hs₂⟩ | ⟨hd₂, hs₂⟩
            · rw [hdj (a i) ⟨s₂ i, hs₂⟩] at hs₁; exact False.elim hs₁
            · exact ⟨hsym (a i) hs₁ hs₂, hd₁.trans hd₂.symm⟩
        have hs : s₁ = s₂ := funext fun i => (hpair i).1
        have hd : d₁ = d₂ := funext fun i => (hpair i).2
        rw [hs, hd]
      · exact False.elim (hdisj hinn₁ hres₂)
    · rcases hp₂ with ⟨hinn₂, _, _⟩ | ⟨hinn₂, _, _⟩ | ⟨_, s₂, rfl, h2⟩
      · exact False.elim (hdisj hinn₂ hres₁)
      · exact False.elim (hdisj hinn₂ hres₁)
      · have hs : s₁ = s₂ := by
          funext i
          rcases h1 i with ⟨hy₁, hn₁⟩
          rcases h2 i with ⟨hy₂, hn₂⟩
          by_cases hr : ret = true ∧ (∃ u : S, s i = .state u) ∧
              (∃ (l : Fin k) (hne : i ≠ l), s l = .query i hne)
          · exact (hy₁ hr).trans (hy₂ hr).symm
          · have r1 := hn₁ hr
            have r2 := hn₂ hr
            cases hsi : s i with
            | state u => simp only [hsi] at r1 r2; exact r1.trans r2.symm
            | query j hne =>
              simp only [hsi] at r1 r2
              cases hsj : s j with
              | state sj => simp only [hsj] at r1 r2; exact r1.trans r2.symm
              | query _ _ => simp only [hsj] at r1 r2; exact r1.trans r2.symm
        rw [hs]

theorem PCFA.language_toMultiHeadFA {S : Type v} (A : PCFA k α S) (ret : Bool) :
    (A.toMultiHeadFA ret).language = A.language ret := by
  ext w
  rw [MultiHeadFA.mem_language_iff, PCFA.mem_language_iff,
    MultiHeadFA.accepts_iff, PCFA.accepts_iff]
  let emb : PCFAConfig k α S →
      MultiHeadFAConfig k α (Option ((i : Fin k) → PCFAState k S i)) := fun c =>
    { state := some c.state, tape := c.tape }
  constructor
  · rintro ⟨cM, hreach, haccM⟩
    rw [MultiHeadFA.isAcceptingConfig_iff] at haccM
    have hnone : cM.state = none := haccM.1
    have hprev : ∀ c1 c2, Relation.ReflTransGen (A.toMultiHeadFA ret).Step c1 c2 →
        ∀ c0, c1 = emb c0 →
        (∃ c, c2 = emb c ∧ Relation.ReflTransGen (A.Step ret) c0 c) ∨
        (∃ c, Relation.ReflTransGen (A.Step ret) c0 c ∧
          A.IsAcceptingConfig c ∧ c2.state = none) := by
      intro c1 c2 hr
      induction hr with
      | refl => intro c0 h0; exact Or.inl ⟨c0, h0, .refl⟩
      | @tail cm cn _ hstep ih =>
        intro c0 h0
        rcases ih c0 h0 with ⟨c, rfl, hrc⟩ | ⟨c, hrc, hacc, hmn⟩
        · rw [MultiHeadFA.step_iff] at hstep
          rcases hstep with ⟨d, hmem, htp⟩
          rcases hmem with ⟨hinn, hacc, hpair⟩ | ⟨hinn, _, s', d', hpair, hδ⟩ |
              ⟨hres, s', hpair, hcomm⟩
          · rcases Prod.mk.inj hpair with ⟨hsn, _⟩
            exact Or.inr ⟨c, hrc, (PCFA.isAcceptingConfig_iff _ _).2 ⟨hinn, hacc⟩, hsn⟩
          · rcases Prod.mk.inj hpair with ⟨hsn, rfl⟩
            let c' : PCFAConfig k α S := { state := s', tape := cn.tape }
            have hcn : cn = emb c' := MultiHeadFAConfig.ext hsn rfl
            have hst : A.Step ret c c' := by
              apply PCFA.Step.ordinary hinn
              intro i
              rcases hδ i with ⟨u, hu, ⟨hd, hm⟩ | ⟨hd, hm⟩⟩
              · exact ⟨u, hu, Or.inl ⟨hm, by simpa [c', hd] using htp i⟩⟩
              · exact ⟨u, hu, Or.inr ⟨hm, by simpa [c', hd] using htp i⟩⟩
            exact Or.inl ⟨c', hcn, .tail hrc hst⟩
          · rcases Prod.mk.inj hpair with ⟨hsn, rfl⟩
            let c' : PCFAConfig k α S := { state := s', tape := cn.tape }
            have hcn : cn = emb c' := MultiHeadFAConfig.ext hsn rfl
            have htape : c'.tape = c.tape := funext fun i => by simpa [c'] using htp i
            have hst : A.Step ret c c' := PCFA.Step.comm
              (let ⟨j, hj⟩ := hres; ⟨j, (PCFAConfig.isAnsweredTarget_iff _ _).2 hj⟩) htape
              (fun i => by
                rcases hcomm i with ⟨hy, hn⟩
                exact ⟨fun ⟨h1, h2⟩ =>
                  let ⟨h2a, h2b⟩ := (PCFAConfig.isAnsweredTarget_iff _ _).1 h2
                  hy ⟨h1, h2a, h2b⟩,
                  fun hnot => hn (fun ⟨h1, h2, h3⟩ =>
                    hnot ⟨h1, (PCFAConfig.isAnsweredTarget_iff _ _).2 ⟨h2, h3⟩⟩)⟩)
            exact Or.inl ⟨c', hcn, .tail hrc hst⟩
        · rw [MultiHeadFA.step_iff] at hstep
          rcases hstep with ⟨d, hmem, _⟩
          rw [hmn] at hmem
          exact False.elim hmem
    rcases hprev _ _ hreach (A.initConfig w) rfl with ⟨c, hc, _⟩ | ⟨c, hrc, hacc, _⟩
    · rw [hc] at hnone; cases hnone
    · exact ⟨c, hrc, hacc⟩
  · rintro ⟨c, hreach, hacc⟩
    rw [PCFA.isAcceptingConfig_iff] at hacc
    have hfwd : ∀ c1 c2, Relation.ReflTransGen (A.Step ret) c1 c2 →
        Relation.ReflTransGen (A.toMultiHeadFA ret).Step (emb c1) (emb c2) := by
      intro c1 c2 hr
      induction hr with
      | refl => exact .refl
      | @tail cm cn _ hstep ih =>
        refine .tail ih ?_
        rw [MultiHeadFA.step_iff]
        cases hstep with
        | ordinary hinn hord =>
          have hna : ¬ ∃ (i : Fin k) (u : S), cm.state i = .state u ∧ u ∈ A.accept i ∧
              A.δ i u .eps = ∅ ∧ A.δ i u (.sym (headSym (cm.tape i))) = ∅ := by
            rintro ⟨i, u, hui, _, heps, hsym⟩
            rcases hord i with ⟨u', hu', ⟨hm, _⟩ | ⟨hm, _⟩⟩
            · rw [hui] at hu'
              have : u = u' := PCFAState.state.inj hu'
              subst this; rw [heps] at hm; exact hm
            · rw [hui] at hu'
              have : u = u' := PCFAState.state.inj hu'
              subst this; rw [hsym] at hm; exact hm
          have hmove : ∀ i, ∃ (d : Move) (u : S), cm.state i = .state u ∧
              ((d = .stay ∧ cn.state i ∈ A.δ i u .eps) ∨
               (d = .right ∧ cn.state i ∈ A.δ i u (.sym (headSym (cm.tape i))))) ∧
              cn.tape i = advanceTape (cm.tape i) d := by
            intro i
            rcases hord i with ⟨u, hu, ⟨hm, htp⟩ | ⟨hm, htp⟩⟩
            · exact ⟨.stay, u, hu, Or.inl ⟨rfl, hm⟩, htp⟩
            · exact ⟨.right, u, hu, Or.inr ⟨rfl, hm⟩, htp⟩
          choose d hd using hmove
          refine ⟨d, Or.inr (Or.inl ⟨hinn, hna, cn.state, d, rfl,
            fun i => ⟨(hd i).choose, (hd i).choose_spec.1, (hd i).choose_spec.2.1⟩⟩),
            fun i => (hd i).choose_spec.2.2⟩
        | comm hres htape hcomm =>
          refine ⟨fun _ => .stay, Or.inr (Or.inr
            ⟨let ⟨j, hj⟩ := hres; ⟨j, (PCFAConfig.isAnsweredTarget_iff _ _).1 hj⟩,
             cn.state, rfl, fun i => by
              rcases hcomm i with ⟨hy, hn⟩
              exact ⟨fun ⟨h1, h2, h3⟩ =>
                hy ⟨h1, (PCFAConfig.isAnsweredTarget_iff _ _).2 ⟨h2, h3⟩⟩,
                fun hnot => hn (fun ⟨h1, h2⟩ =>
                  let ⟨h2a, h2b⟩ := (PCFAConfig.isAnsweredTarget_iff _ _).1 h2
                  hnot ⟨h1, h2a, h2b⟩)⟩⟩),
            fun i => by simp [emb, htape]⟩
    let cFinal : MultiHeadFAConfig k α (Option ((i : Fin k) → PCFAState k S i)) :=
      { state := none, tape := c.tape }
    have hlast : (A.toMultiHeadFA ret).Step (emb c) cFinal :=
      (MultiHeadFA.step_iff _ _ _).2 ⟨fun _ => .stay, Or.inl ⟨hacc.1, hacc.2, rfl⟩, fun _ => rfl⟩
    exact ⟨cFinal, .tail (hfwd _ _ hreach) hlast,
      (MultiHeadFA.isAcceptingConfig_iff _ _).2 ⟨rfl, rfl⟩⟩

/-- Classical `PCFA(k)` languages are contained in `ℒ(k-NFA)`. -/
theorem pcfaFamily_subset_kNFALang (det cent ret : Bool) (k : ℕ) (α : Type u) :
    pcfaFamily det cent ret k α ⊆ kNFALang k α := by
  intro L hL
  rw [mem_pcfaFamily_iff] at hL
  rw [mem_kNFALang_iff]
  rcases hL with ⟨S, hfin, A, _, _, hlang⟩
  refine ⟨Option ((i : Fin k) → PCFAState k S i), ?_, A.toMultiHeadFA ret,
    by rw [A.language_toMultiHeadFA ret, hlang]⟩
  have : ∀ i, Finite (PCFAState k S i) := fun _ => inferInstance
  infer_instance

/-- Classical deterministic `D*PCFA(k)` languages are contained in `ℒ(k-DFA)`. -/
theorem pcfaFamily_det_subset_kDFALang (cent ret : Bool) (k : ℕ) (α : Type u) :
    pcfaFamily true cent ret k α ⊆ kDFALang k α := by
  intro L hL
  rw [mem_pcfaFamily_iff] at hL
  rw [mem_kDFALang_iff]
  rcases hL with ⟨S, hfin, A, hdet, _, hlang⟩
  refine ⟨Option ((i : Fin k) → PCFAState k S i), ?_, A.toMultiHeadFA ret,
    A.isDeterministic_toMultiHeadFA (hdet rfl) ret,
    by rw [A.language_toMultiHeadFA ret, hlang]⟩
  have : ∀ i, Finite (PCFAState k S i) := fun _ => inferInstance
  infer_instance

/-! ### Degree-1 equalities (`main.tex:208-209`) -/

/-- For degree `k = 1`, deterministic centralized non-returning `nfDCPCFA(1)` has the exact
same computational power as `1-DFA`. -/
theorem nfDCPCFA_one_eq_oneDFA (α : Type u) :
    nfDCPCFALang 1 α = kDFALang 1 α := by
  apply Set.Subset.antisymm (nfPCFAFamily_det_subset_kDFALang true false 1 α)
  intro L hL
  rw [mem_kDFALang_iff] at hL
  rw [mem_nfPCFAFamily_iff]
  rcases hL with ⟨S, hfin, M, hdet, hlang⟩
  exact ⟨fun _ => S, fun _ => hfin, M.toNfPCFAOne,
    fun _ => M.isDeterministic_toNfPCFAOne hdet,
    fun _ => M.isCentralized_toNfPCFAOne,
    by rw [M.language_toNfPCFAOne false, hlang]⟩

/-- For degree `k = 1`, `nfPCFA(1)` has the exact same computational power as `1-NFA`. -/
theorem nfPCFA_one_eq_oneNFA (α : Type u) :
    nfPCFALang 1 α = kNFALang 1 α := by
  apply Set.Subset.antisymm (nfPCFAFamily_subset_kNFALang false false false 1 α)
  intro L hL
  rw [mem_kNFALang_iff] at hL
  rw [mem_nfPCFAFamily_iff]
  rcases hL with ⟨S, hfin, M, hlang⟩
  exact ⟨fun _ => S, fun _ => hfin, M.toNfPCFAOne,
    fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    by rw [M.language_toNfPCFAOne false, hlang]⟩

/-- Every `nfPCFA(1)` is equivalent to a Mathlib `NFA` (`main.tex:208-209`). -/
theorem nfPCFA_one_eq_regular (α : Type u) :
    nfPCFALang 1 α = { L : Language α | L.IsRegular } := by
  rw [nfPCFA_one_eq_oneNFA, oneNFALang_eq_regular]

end Theorem2

end Papers.arxiv_2606_26684
