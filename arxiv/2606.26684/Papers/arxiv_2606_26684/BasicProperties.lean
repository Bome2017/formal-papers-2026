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

public import Mathlib.Computability.NFA
public import Papers.arxiv_2606_26684.Defs

import Mathlib.Data.Set.Subsingleton
import Mathlib.Tactic.FinCases

/-!
# Basic Properties, Lemma 1, Example 1, and Degree-1 Regularity

Formalization of Lemma 1 (`main.tex:265-290`), Remark 1 (`main.tex:292-295`), Example 1
(`\label{ExBasics}`, `main.tex:311-356`), and the degree-1 equivalence with finite automata
(`main.tex:208-209`) of Jana Schulz, *"Parallel Communicating Finite Automata: The
Non-Forgetting Model"* (`arXiv:2606.26684`).

## Main results

* `NfPCFA.exists_equiv_singleValuedKappa` (Lemma 1): every `nfPCFA(k)` has an equivalent
  `nfPCFA(k)` with single-valued aggregation functions (`|κ_i'(p, s)| ≤ 1`).
* `exBasicsAutomaton`, `exBasics_nonReturning_trace`, `exBasics_returning_trace`,
  `exBasics_language_eq_zero` (Example 1): explicit deterministic `nfPCFA(3)` showing cyclic
  query resolution in non-returning mode and state reset in returning mode.
* `nfDCPCFA_one_eq_oneDFA`, `nfPCFA_one_eq_oneNFA`, `oneNFALang_eq_regular`,
  `oneDFALang_eq_regular`, `nfPCFA_one_eq_regular`: degree-1 characterization via Mathlib
  `Language.IsRegular`.
-/

public section

namespace Papers.arxiv_2606_26684

universe u v

/-! ### Helper: `n`-step relation power for strong induction -/

private inductive StepN {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | zero (a : α) : StepN R 0 a a
  | succ {n : ℕ} {a b c : α} : R a b → StepN R n b c → StepN R (n + 1) a c

private theorem reflTransGen_iff_exists_stepN {α : Type*} {R : α → α → Prop} {a b : α} :
    Relation.ReflTransGen R a b ↔ ∃ n, StepN R n a b := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .zero _⟩
    | head hstep _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .succ hstep hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero _ => exact .refl
    | succ hstep _ ih => exact .head hstep ih

/-! ### Lemma 1: Single-valued aggregation functions (`main.tex:265-290`) -/

section Lemma1

variable {k : ℕ} {α : Type u} {S : Fin k → Type v}

private def svBase {i : Fin k} : S i ⊕ (S i × S i) → S i
  | .inl s => s
  | .inr (s, _) => s

/-- Construct an equivalent `nfPCFA(k)` with `|κ_i'(p, s)| ≤ 1` from an arbitrary `nfPCFA(k)`
by shifting nondeterminism of `κ_i` into `δ_i` (Lemma 1, `main.tex:265-290`). -/
def NfPCFA.toSingleValuedKappa (A : NfPCFA k α S) :
    NfPCFA k α (fun i => S i ⊕ (S i × S i)) where
  δ i st a :=
    match st with
    | .inr _ => ∅
    | .inl p =>
      { x | (∃ p' d, x = (.innate (.inl p'), d) ∧ (.innate p', d) ∈ A.δ i p a) ∨
            (∃ p' p'' j hne d, x = (.query (.inr (p', p'')) j hne, d) ∧
              (.query p' j hne, d) ∈ A.δ i p a) }
  κ i st j s :=
    match st with
    | .inl _ => ∅
    | .inr (p', p'') => { q | p'' ∈ A.κ i p' j (svBase s) ∧ q = .inl p'' }
  init i := .inl (A.init i)
  accept i := Sum.inl '' A.accept i

theorem NfPCFA.isSingleValuedKappa_toSingleValuedKappa (A : NfPCFA k α S) :
    A.toSingleValuedKappa.IsSingleValuedKappa := by
  rw [NfPCFA.isSingleValuedKappa_iff]
  intro i st j s
  cases st with
  | inl _ => exact Set.subsingleton_empty
  | inr pp =>
    rintro q₁ ⟨_, rfl⟩ q₂ ⟨_, rfl⟩
    rfl

theorem NfPCFA.isCentralized_toSingleValuedKappa {A : NfPCFA k α S} (hcent : A.IsCentralized) :
    A.toSingleValuedKappa.IsCentralized := by
  rw [NfPCFA.isCentralized_iff] at hcent ⊢
  rcases hcent with ⟨c₀, hc₀⟩
  rw [NfPCFA.isCentralizedAt_iff] at hc₀
  refine ⟨c₀, (NfPCFA.isCentralizedAt_iff _ c₀).2 fun i hne st a st' d hmem => ?_⟩
  cases st with
  | inr _ => exact False.elim hmem
  | inl p =>
    rcases hmem with ⟨p', d', hpair, _⟩ | ⟨p', p'', j, hne', d', hpair, horig⟩
    · rcases Prod.mk.inj hpair with ⟨rfl, _⟩; rfl
    · have hq := hc₀ i hne p a (.query p' j hne') d' horig
      exact False.elim (Bool.noConfusion hq)

private def projSVConfig (c' : NfPCFAConfig k α (fun i => S i ⊕ (S i × S i))) :
    NfPCFAConfig k α S where
  state i :=
    match c'.state i with
    | .innate st => .innate (svBase st)
    | .query st j hne => .query (svBase st) j hne
  tape := c'.tape

private def liftSVInnateConfig (c : NfPCFAConfig k α S) :
    NfPCFAConfig k α (fun i => S i ⊕ (S i × S i)) where
  state i := .innate (.inl (c.state i).innateState)
  tape := c.tape

private def SVValidConfig (c' : NfPCFAConfig k α (fun i => S i ⊕ (S i × S i))) : Prop :=
  ∀ i, match c'.state i with
    | .innate st => ∃ s, st = .inl s
    | .query st _ _ => ∃ p' p'', st = .inr (p', p'')

private theorem projSVConfig_isQuery (c' : NfPCFAConfig k α (fun i => S i ⊕ (S i × S i)))
    (i : Fin k) : ((projSVConfig c').state i).isQuery = (c'.state i).isQuery := by
  cases h : c'.state i <;> simp [projSVConfig, h]

private theorem projSVConfig_innateState (c' : NfPCFAConfig k α (fun i => S i ⊕ (S i × S i)))
    (i : Fin k) : ((projSVConfig c').state i).innateState = svBase (c'.state i).innateState := by
  cases h : c'.state i <;> simp [projSVConfig, h]

private theorem projSVConfig_isQueried (c' : NfPCFAConfig k α (fun i => S i ⊕ (S i × S i)))
    (j : Fin k) : (projSVConfig c').IsQueried j ↔ c'.IsQueried j := by
  rw [NfPCFAConfig.isQueried_iff, NfPCFAConfig.isQueried_iff]
  constructor
  · rintro ⟨i, s, hne, hi⟩
    cases h : c'.state i with
    | innate _ => simp [projSVConfig, h] at hi
    | query st jt hjt =>
      simp only [projSVConfig, h, CompState.query.injEq] at hi
      rcases hi with ⟨_, rfl⟩
      exact ⟨i, st, hne, h⟩
  · rintro ⟨i, st, hne, hi⟩
    exact ⟨i, svBase st, hne, by simp [projSVConfig, hi]⟩

private theorem sv_step_backward (A : NfPCFA k α S) (ret : Bool)
    {c₁' c₂' : NfPCFAConfig k α (fun i => S i ⊕ (S i × S i))}
    (hv : SVValidConfig c₁') (hstep : A.toSingleValuedKappa.Step ret c₁' c₂') :
    SVValidConfig c₂' ∧ A.Step ret (projSVConfig c₁') (projSVConfig c₂') := by
  cases hstep with
  | ordinary hinn hs =>
    rw [NfPCFAConfig.allInnate_iff] at hinn
    have hv2 : SVValidConfig c₂' := by
      intro i
      rcases hs i with ⟨d, hmem, _⟩
      have hvi := hv i
      cases h1 : c₁'.state i with
      | query _ _ _ => have := hinn i; rw [h1] at this; exact Bool.noConfusion this
      | innate st =>
        rw [h1] at hvi
        rcases hvi with ⟨p, rfl⟩
        simp only [h1, CompState.innateState_innate, NfPCFA.toSingleValuedKappa] at hmem
        rcases hmem with ⟨p', d', hpair, _⟩ | ⟨p', p'', j, hne, d', hpair, _⟩
        · rcases Prod.mk.inj hpair with ⟨hs2, _⟩
          rw [hs2]; exact ⟨p', rfl⟩
        · rcases Prod.mk.inj hpair with ⟨hs2, _⟩
          rw [hs2]; exact ⟨p', p'', rfl⟩
    refine ⟨hv2, NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun i => by
      rw [projSVConfig_isQuery]; exact hinn i) ?_⟩
    intro i
    rcases hs i with ⟨d, hmem, htp⟩
    have hvi := hv i
    cases h1 : c₁'.state i with
    | query _ _ _ => have := hinn i; rw [h1] at this; exact Bool.noConfusion this
    | innate st =>
      rw [h1] at hvi
      rcases hvi with ⟨p, rfl⟩
      simp only [h1, CompState.innateState_innate, NfPCFA.toSingleValuedKappa] at hmem
      rcases hmem with ⟨p', d', hpair, horig⟩ | ⟨p', p'', j, hne, d', hpair, horig⟩
      · rcases Prod.mk.inj hpair with ⟨hs2, rfl⟩
        refine ⟨d, ?_, htp⟩
        simpa [projSVConfig, h1, hs2, svBase] using horig
      · rcases Prod.mk.inj hpair with ⟨hs2, rfl⟩
        refine ⟨d, ?_, htp⟩
        simpa [projSVConfig, h1, hs2, svBase] using horig
  | comm hq htape hstate =>
    have hv2 : SVValidConfig c₂' := by
      intro i
      rcases hstate i with ⟨p, hp, hy, hn⟩
      rw [hp]
      by_cases hr : ret = true ∧ c₁'.IsQueried i
      · exact ⟨A.init i, hy hr⟩
      · have hni := hn hr
        have hvi := hv i
        cases h1 : c₁'.state i with
        | innate st =>
          rw [h1] at hvi hni
          rcases hvi with ⟨s, rfl⟩
          exact ⟨s, hni⟩
        | query st j hne =>
          rw [h1] at hvi hni
          rcases hvi with ⟨p', p'', rfl⟩
          rcases hni with ⟨_, hp_eq⟩
          exact ⟨p'', hp_eq⟩
    refine ⟨hv2, NfPCFA.Step.comm ?_ htape ?_⟩
    · rcases hq with ⟨i, hi⟩
      exact ⟨i, by rw [projSVConfig_isQuery]; exact hi⟩
    · intro i
      rcases hstate i with ⟨p, hp, hy, hn⟩
      refine ⟨svBase p, by simp [projSVConfig, hp], ?_, ?_⟩
      · rintro ⟨h1, h2⟩
        rw [hy ⟨h1, (projSVConfig_isQueried c₁' i).1 h2⟩]
        rfl
      · intro hnot
        have hnot' : ¬ (ret = true ∧ c₁'.IsQueried i) := fun ⟨h1, h2⟩ =>
          hnot ⟨h1, (projSVConfig_isQueried c₁' i).2 h2⟩
        have hni := hn hnot'
        have hvi := hv i
        cases h1 : c₁'.state i with
        | innate st =>
          rw [h1] at hvi hni
          simp [projSVConfig, h1, hni]
        | query st j hne =>
          rw [h1] at hvi hni
          rcases hvi with ⟨p', p'', rfl⟩
          rcases hni with ⟨hcond, hp_eq⟩
          simp only [projSVConfig, h1, hp_eq, svBase]
          have hjb : ((projSVConfig c₁').state j).innateState = svBase (c₁'.state j).innateState :=
            projSVConfig_innateState c₁' j
          simpa [projSVConfig] using (hjb ▸ hcond)

private theorem sv_reach_forward_aux (A : NfPCFA k α S) (ret : Bool) :
    ∀ n c₁ c₂, StepN (A.Step ret) n c₁ c₂ → c₁.AllInnate → c₂.AllInnate →
      Relation.ReflTransGen (A.toSingleValuedKappa.Step ret)
        (liftSVInnateConfig c₁) (liftSVInnateConfig c₂) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c₁ c₂ hsteps ha hc2
    cases hsteps with
    | zero _ => exact .refl
    | @succ m _ b _ hstep hrest =>
      cases hstep with
      | comm hq _ _ =>
        rcases hq with ⟨i, hi⟩
        have := (NfPCFAConfig.allInnate_iff c₁).1 ha i
        rw [hi] at this; exact Bool.noConfusion this
      | ordinary _ hord =>
        by_cases hb : b.AllInnate
        · have h1 : A.toSingleValuedKappa.Step ret
              (liftSVInnateConfig c₁) (liftSVInnateConfig b) := by
            apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun _ => rfl)
            intro i
            rcases hord i with ⟨d, hmem, htp⟩
            refine ⟨d, ?_, htp⟩
            left
            refine ⟨(b.state i).innateState, d, rfl, ?_⟩
            rwa [← CompState.eq_innate_of_isQuery_false ((NfPCFAConfig.allInnate_iff b).1 hb i)]
          exact .head h1 (ih m (Nat.lt_succ_self m) b c₂ hrest hb hc2)
        · cases hrest with
          | zero _ => exact False.elim (hb hc2)
          | @succ m' _ c3 _ hcomm hrest2 =>
            cases hcomm with
            | ordinary hb' _ => exact False.elim (hb hb')
            | comm hq htape hstate =>
              have hc3_inn : c3.AllInnate :=
                (NfPCFAConfig.allInnate_iff c3).2 fun i => by
                  rcases hstate i with ⟨p, hp, _, _⟩
                  rw [hp]; rfl
              let bMid : NfPCFAConfig k α (fun i => S i ⊕ (S i × S i)) :=
                { state := fun i =>
                    match b.state i with
                    | .innate s => .innate (.inl s)
                    | .query t j hne => .query (.inr (t, (c3.state i).innateState)) j hne
                  tape := b.tape }
              have hstep1 : A.toSingleValuedKappa.Step ret (liftSVInnateConfig c₁) bMid := by
                apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun _ => rfl)
                intro i
                rcases hord i with ⟨d, hmem, htp⟩
                refine ⟨d, ?_, htp⟩
                simp only [liftSVInnateConfig, CompState.innateState_innate,
                  NfPCFA.toSingleValuedKappa, bMid]
                cases hbi : b.state i with
                | innate s =>
                  left
                  refine ⟨s, d, rfl, ?_⟩
                  simpa [hbi] using hmem
                | query t j hne =>
                  right
                  refine ⟨t, (c3.state i).innateState, j, hne, d, rfl, ?_⟩
                  simpa [hbi] using hmem
              have hstep2 : A.toSingleValuedKappa.Step ret bMid (liftSVInnateConfig c3) := by
                apply NfPCFA.Step.comm
                · rcases hq with ⟨i, hi⟩
                  refine ⟨i, ?_⟩
                  simp only [bMid]
                  cases hbi : b.state i with
                  | innate _ => rw [hbi] at hi; exact Bool.noConfusion hi
                  | query _ _ _ => rfl
                · exact htape
                · intro i
                  rcases hstate i with ⟨p, hp, hy, hn⟩
                  refine ⟨.inl p, ?_, ?_, ?_⟩
                  · simp [liftSVInnateConfig, hp]
                  · rintro ⟨h1, h2⟩
                    have hqb : b.IsQueried i := by
                      rw [NfPCFAConfig.isQueried_iff] at h2 ⊢
                      rcases h2 with ⟨l, st, hne, hl⟩
                      simp only [bMid] at hl
                      cases hbl : b.state l with
                      | innate _ => simp [hbl] at hl
                      | query tl jl hjl =>
                        simp only [hbl, CompState.query.injEq] at hl
                        rcases hl with ⟨_, rfl⟩
                        exact ⟨l, tl, hne, hbl⟩
                    rw [hy ⟨h1, hqb⟩]; rfl
                  · intro hnot
                    have hnotb : ¬ (ret = true ∧ b.IsQueried i) := by
                      rintro ⟨h1, h2⟩
                      rw [NfPCFAConfig.isQueried_iff] at h2
                      rcases h2 with ⟨l, tl, hne, hbl⟩
                      refine hnot ⟨h1, (NfPCFAConfig.isQueried_iff _ _).2
                        ⟨l, .inr (tl, (c3.state l).innateState), hne, ?_⟩⟩
                      simp [bMid, hbl]
                    have hni := hn hnotb
                    simp only [bMid]
                    cases hbi : b.state i with
                    | innate s =>
                      rw [hbi] at hni; rw [hni]
                    | query t j hne =>
                      rw [hbi] at hni
                      have hbase : svBase (bMid.state j).innateState = (b.state j).innateState := by
                        simp only [bMid]
                        cases b.state j <;> rfl
                      have hp_eq : (c3.state i).innateState = p := by rw [hp]; rfl
                      refine ⟨?_, by rw [hp_eq]⟩
                      change (c3.state i).innateState ∈
                        A.κ i t j (svBase (bMid.state j).innateState)
                      rw [hbase, hp_eq]
                      exact hni
              have hlt : m' < m' + 1 + 1 := Nat.lt_trans (Nat.lt_succ_self m') (Nat.lt_succ_self _)
              exact .head hstep1 (.head hstep2 (ih m' hlt c3 c₂ hrest2 hc3_inn hc2))

theorem NfPCFA.language_toSingleValuedKappa (A : NfPCFA k α S) (ret : Bool) :
    A.toSingleValuedKappa.language ret = A.language ret := by
  ext w
  rw [NfPCFA.mem_language_iff, NfPCFA.mem_language_iff, NfPCFA.accepts_iff, NfPCFA.accepts_iff]
  have hinit_proj : projSVConfig (A.toSingleValuedKappa.initConfig w) = A.initConfig w := by
    apply NfPCFAConfig.ext <;> funext i <;> rfl
  have hinit_valid : SVValidConfig (A.toSingleValuedKappa.initConfig w) :=
    fun i => ⟨A.init i, rfl⟩
  have hinit_lift : liftSVInnateConfig (A.initConfig w) = A.toSingleValuedKappa.initConfig w := by
    apply NfPCFAConfig.ext <;> funext i <;> rfl
  constructor
  · rintro ⟨c', hreach, hacc⟩
    rw [NfPCFA.isAcceptingConfig_iff] at hacc
    have hback : ∀ c1' c2', Relation.ReflTransGen (A.toSingleValuedKappa.Step ret) c1' c2' →
        SVValidConfig c1' →
        SVValidConfig c2' ∧ Relation.ReflTransGen (A.Step ret) (projSVConfig c1')
          (projSVConfig c2') := by
      intro c1' c2' hr
      induction hr with
      | refl => intro hv; exact ⟨hv, .refl⟩
      | tail _ hstep ih =>
        intro hv
        rcases ih hv with ⟨hvm, hrm⟩
        rcases sv_step_backward A ret hvm hstep with ⟨hvn, hsn⟩
        exact ⟨hvn, .tail hrm hsn⟩
    rcases hback _ _ hreach hinit_valid with ⟨hvc, hrc⟩
    rw [hinit_proj] at hrc
    refine ⟨projSVConfig c', hrc, (NfPCFA.isAcceptingConfig_iff _ _).2 ⟨
      (NfPCFAConfig.allInnate_iff _).2 fun i => by
        rw [projSVConfig_isQuery]; exact (NfPCFAConfig.allInnate_iff _).1 hacc.1 i, ?_⟩⟩
    rcases hacc.2 with ⟨i, hiacc, hiδ⟩
    have hvi := hvc i
    cases hci : c'.state i with
    | query _ _ _ =>
      have := (NfPCFAConfig.allInnate_iff _).1 hacc.1 i
      rw [hci] at this; exact Bool.noConfusion this
    | innate st =>
      rw [hci] at hvi hiacc hiδ
      rcases hvi with ⟨p, rfl⟩
      simp only [CompState.innateState_innate, NfPCFA.toSingleValuedKappa, Set.mem_image] at hiacc
      rcases hiacc with ⟨p₀, hp₀, hp_eq⟩
      have hp_eq' : p₀ = p := Sum.inl.inj hp_eq
      subst hp_eq'
      refine ⟨i, by simp [projSVConfig, hci, svBase, hp₀], ?_⟩
      ext ⟨st₀, d⟩
      simp only [Set.mem_empty_iff_false, iff_false, projSVConfig, hci,
        CompState.innateState_innate, svBase]
      intro hmem
      simp only [CompState.innateState_innate] at hiδ
      cases st₀ with
      | innate p' =>
        have : (CompState.innate (.inl p'), d) ∈
            A.toSingleValuedKappa.δ i (.inl p₀) (headSym (c'.tape i)) :=
          Or.inl ⟨p', d, rfl, hmem⟩
        rw [hiδ] at this; exact this
      | query p' j hne =>
        have : (CompState.query (.inr (p', A.init i)) j hne, d) ∈
            A.toSingleValuedKappa.δ i (.inl p₀) (headSym (c'.tape i)) :=
          Or.inr ⟨p', A.init i, j, hne, d, rfl, hmem⟩
        rw [hiδ] at this; exact this
  · rintro ⟨c, hreach, hacc⟩
    rw [NfPCFA.isAcceptingConfig_iff] at hacc
    rcases reflTransGen_iff_exists_stepN.1 hreach with ⟨n, hn⟩
    have hfwd := sv_reach_forward_aux A ret n (A.initConfig w) c hn
      (A.initConfig_allInnate w) hacc.1
    rw [hinit_lift] at hfwd
    refine ⟨liftSVInnateConfig c, hfwd, (NfPCFA.isAcceptingConfig_iff _ _).2
      ⟨(NfPCFAConfig.allInnate_iff _).2 fun _ => rfl, ?_⟩⟩
    rcases hacc.2 with ⟨i, hiacc, hiδ⟩
    refine ⟨i, ⟨(c.state i).innateState, hiacc, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, liftSVInnateConfig,
      CompState.innateState_innate, NfPCFA.toSingleValuedKappa]
    rintro (⟨p', d, _, hmem⟩ | ⟨p', p'', j, hne, d, _, hmem⟩)
    · rw [hiδ] at hmem; exact hmem
    · rw [hiδ] at hmem; exact hmem

/-- **Lemma 1** (`main.tex:265-290`): for every `nfPCFA(k)` `A`, there is an equivalent
`nfPCFA(k)` `A'` whose aggregation functions satisfy `|κ_i'(p, s)| ≤ 1` (preserving
finiteness, centralization, and returning mode). -/
theorem NfPCFA.exists_equiv_singleValuedKappa {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (hfin : ∀ i, Finite (S i)) (A : NfPCFA k α S) :
    ∃ (S' : Fin k → Type v) (_ : ∀ i, Finite (S' i)) (A' : NfPCFA k α S'),
      A'.IsSingleValuedKappa ∧
      (A.IsCentralized → A'.IsCentralized) ∧
      ∀ ret : Bool, A'.language ret = A.language ret :=
  ⟨fun i => S i ⊕ (S i × S i), fun i => by have := hfin i; infer_instance,
    A.toSingleValuedKappa, A.isSingleValuedKappa_toSingleValuedKappa,
    fun hc => A.isCentralized_toSingleValuedKappa hc,
    fun ret => A.language_toSingleValuedKappa ret⟩

end Lemma1

/-! ### Example 1 (`\label{ExBasics}`, `main.tex:311-356`) -/

section Example1

/-- Binary input alphabet `{a, b}` used in Example 1 (`main.tex:313`). -/
inductive ExSym : Type
  | a
  | b
  deriving DecidableEq, Repr

/-- Component state set `{s_{0,i}, s_a, s_b}` used in Example 1 (`main.tex:313`). -/
inductive ExState : Type
  | s0
  | sa
  | sb
  deriving DecidableEq, Repr

instance instFintypeExSym : Fintype ExSym :=
  Fintype.ofEquiv Bool
    { toFun := fun b => if b then .a else .b
      invFun := fun x => match x with | .a => true | .b => false
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun x => by cases x <;> rfl }

instance instFintypeExState : Fintype ExState :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i.val with | 0 => .s0 | 1 => .sa | _ => .sb
      invFun := fun s => match s with | .s0 => 0 | .sa => 1 | .sb => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def exSymToState : ExSym → ExState
  | .a => .sa
  | .b => .sb

private def exNextComp (i : Fin 3) : Fin 3 :=
  ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

private theorem exNextComp_ne (i : Fin 3) : exNextComp i ≠ i := by
  fin_cases i <;> decide

/-- The explicit deterministic 3-component `nfPCFA(3)` from Example 1 (`\label{ExBasics}`,
`main.tex:311-356`). -/
def exBasicsAutomaton : NfPCFA 3 ExSym (fun _ => ExState) where
  δ i s a :=
    match a with
    | .eoi => ∅
    | .sym x =>
      match s with
      | .s0 =>
        match i with
        | ⟨0, _⟩ => {(.query (exSymToState x) 2 (fun h => by cases h), .right)}
        | ⟨1, _⟩ => {(.innate (exSymToState x), .right)}
        | ⟨2, _⟩ => {(.innate (exSymToState x), .stay)}
      | .sa => {(.query (exSymToState x) (exNextComp i) (exNextComp_ne i), .right)}
      | .sb => {(.innate .sb, .right)}
  κ _ s _ t :=
    match s, t with
    | .sa, .sa => {.sa}
    | .sb, .sa => {.sb}
    | .sa, .sb => {.sb}
    | .sb, .sb => {.sb}
    | _, _ => ∅
  init _ := .s0
  accept _ := ∅

theorem exBasicsAutomaton_isDeterministic : exBasicsAutomaton.IsDeterministic := by
  rw [NfPCFA.isDeterministic_iff, NfPCFA.isSingleValuedKappa_iff]
  refine ⟨fun i s a => ?_, fun i p j s => ?_⟩
  · cases a with
    | eoi => exact Set.subsingleton_empty
    | sym x =>
      cases s with
      | s0 => fin_cases i <;> exact Set.subsingleton_singleton
      | sa => exact Set.subsingleton_singleton
      | sb => exact Set.subsingleton_singleton
  · cases p <;> cases s <;>
      first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty

/-- Non-returning computation of `exBasicsAutomaton` on `aba` (`main.tex:337-342`),
resolving the cyclic communication `((s_b, q_2), (s_b, q_3), (s_a, q_1)) ⊢ (s_b, s_b, s_b)`. -/
theorem exBasics_nonReturning_trace :
    let w : List ExSym := [.a, .b, .a]
    let cEnd : NfPCFAConfig 3 ExSym (fun _ => ExState) :=
      { state := fun _ => .innate .sb
        tape := fun i => match i.val with | 0 => [] | 1 => [] | _ => [.a] }
    Relation.ReflTransGen (exBasicsAutomaton.Step false) (exBasicsAutomaton.initConfig w) cEnd ∧
      ∀ c', ¬ exBasicsAutomaton.Step false cEnd c' := by
  intro w cEnd
  let c1 : NfPCFAConfig 3 ExSym (fun _ => ExState) :=
    { state := fun i => match i with
        | ⟨0, _⟩ => .query .sa 2 (fun h => by cases h)
        | ⟨1, _⟩ => .innate .sa
        | ⟨2, _⟩ => .innate .sa
      tape := fun i => match i.val with | 0 => [.b, .a] | 1 => [.b, .a] | _ => [.a, .b, .a] }
  let c2 : NfPCFAConfig 3 ExSym (fun _ => ExState) :=
    { state := fun _ => .innate .sa
      tape := c1.tape }
  let c3 : NfPCFAConfig 3 ExSym (fun _ => ExState) :=
    { state := fun i => match i with
        | ⟨0, _⟩ => .query .sb 1 (fun h => by cases h)
        | ⟨1, _⟩ => .query .sb 2 (fun h => by cases h)
        | ⟨2, _⟩ => .query .sa 0 (fun h => by cases h)
      tape := fun i => match i.val with | 0 => [.a] | 1 => [.a] | _ => [.b, .a] }
  let c4 : NfPCFAConfig 3 ExSym (fun _ => ExState) :=
    { state := fun _ => .innate .sb
      tape := c3.tape }
  have s01 : exBasicsAutomaton.Step false (exBasicsAutomaton.initConfig w) c1 := by
    apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun _ => rfl)
    intro i; fin_cases i
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.stay, rfl, rfl⟩
  have s12 : exBasicsAutomaton.Step false c1 c2 := by
    refine NfPCFA.Step.comm ⟨0, rfl⟩ rfl ?_
    intro i; fin_cases i
    · exact ⟨.sa, rfl, fun h => Bool.noConfusion h.1, fun _ => rfl⟩
    · exact ⟨.sa, rfl, fun h => Bool.noConfusion h.1, fun _ => rfl⟩
    · exact ⟨.sa, rfl, fun h => Bool.noConfusion h.1, fun _ => rfl⟩
  have s23 : exBasicsAutomaton.Step false c2 c3 := by
    apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun _ => rfl)
    intro i; fin_cases i
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.right, rfl, rfl⟩
  have s34 : exBasicsAutomaton.Step false c3 c4 := by
    refine NfPCFA.Step.comm ⟨0, rfl⟩ rfl ?_
    intro i; fin_cases i
    · exact ⟨.sb, rfl, fun h => Bool.noConfusion h.1, fun _ => rfl⟩
    · exact ⟨.sb, rfl, fun h => Bool.noConfusion h.1, fun _ => rfl⟩
    · exact ⟨.sb, rfl, fun h => Bool.noConfusion h.1, fun _ => rfl⟩
  have s45 : exBasicsAutomaton.Step false c4 cEnd := by
    apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun _ => rfl)
    intro i; fin_cases i
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.right, rfl, rfl⟩
  refine ⟨.head s01 (.head s12 (.head s23 (.head s34 (.head s45 .refl)))), ?_⟩
  rintro c' (⟨_, hstep⟩ | ⟨⟨i, hi⟩, _, _⟩)
  · rcases hstep 0 with ⟨d, hmem, _⟩
    exact hmem
  · fin_cases i <;> exact Bool.noConfusion hi

/-- Returning computation of `exBasicsAutomaton` on `aba` (`main.tex:348-353`), demonstrating
that queried components reset to `s_{0,i}` even when simultaneously querying another component. -/
theorem exBasics_returning_trace :
    let w : List ExSym := [.a, .b, .a]
    let cEnd : NfPCFAConfig 3 ExSym (fun _ => ExState) :=
      { state := fun i => match i.val with | 0 => .innate .sb | 1 => .innate .sa | _ => .innate .sa
        tape := fun i => match i.val with | 0 => [] | 1 => [] | _ => [.a, .b, .a] }
    Relation.ReflTransGen (exBasicsAutomaton.Step true) (exBasicsAutomaton.initConfig w) cEnd ∧
      ∀ c', ¬ exBasicsAutomaton.Step true cEnd c' := by
  intro w cEnd
  let c1 : NfPCFAConfig 3 ExSym (fun _ => ExState) :=
    { state := fun i => match i with
        | ⟨0, _⟩ => .query .sa 2 (fun h => by cases h)
        | ⟨1, _⟩ => .innate .sa
        | ⟨2, _⟩ => .innate .sa
      tape := fun i => match i.val with | 0 => [.b, .a] | 1 => [.b, .a] | _ => [.a, .b, .a] }
  let c2 : NfPCFAConfig 3 ExSym (fun _ => ExState) :=
    { state := fun i => match i.val with | 0 => .innate .sa | 1 => .innate .sa | _ => .innate .s0
      tape := c1.tape }
  let c3 : NfPCFAConfig 3 ExSym (fun _ => ExState) :=
    { state := fun i => match i with
        | ⟨0, _⟩ => .query .sb 1 (fun h => by cases h)
        | ⟨1, _⟩ => .query .sb 2 (fun h => by cases h)
        | ⟨2, _⟩ => .innate .sa
      tape := fun i => match i.val with | 0 => [.a] | 1 => [.a] | _ => [.a, .b, .a] }
  let c4 : NfPCFAConfig 3 ExSym (fun _ => ExState) :=
    { state := fun i => match i.val with | 0 => .innate .sb | 1 => .innate .s0 | _ => .innate .s0
      tape := c3.tape }
  have s01 : exBasicsAutomaton.Step true (exBasicsAutomaton.initConfig w) c1 := by
    apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun _ => rfl)
    intro i; fin_cases i
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.stay, rfl, rfl⟩
  have s12 : exBasicsAutomaton.Step true c1 c2 := by
    refine NfPCFA.Step.comm ⟨0, rfl⟩ rfl ?_
    intro i; fin_cases i
    · refine ⟨.sa, rfl, ?_, fun _ => rfl⟩
      rintro ⟨_, hq⟩
      rw [NfPCFAConfig.isQueried_iff] at hq
      rcases hq with ⟨l, _, _, hl⟩
      fin_cases l <;> cases hl
    · refine ⟨.sa, rfl, ?_, fun _ => rfl⟩
      rintro ⟨_, hq⟩
      rw [NfPCFAConfig.isQueried_iff] at hq
      rcases hq with ⟨l, _, _, hl⟩
      fin_cases l <;> cases hl
    · refine ⟨.s0, rfl, fun _ => rfl, fun hn => False.elim
        (hn ⟨rfl, (NfPCFAConfig.isQueried_iff _ _).2 ⟨0, .sa, by decide, rfl⟩⟩)⟩
  have s23 : exBasicsAutomaton.Step true c2 c3 := by
    apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun i => by fin_cases i <;> rfl)
    intro i; fin_cases i
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.stay, rfl, rfl⟩
  have s34 : exBasicsAutomaton.Step true c3 c4 := by
    refine NfPCFA.Step.comm ⟨0, rfl⟩ rfl ?_
    intro i; fin_cases i
    · refine ⟨.sb, rfl, ?_, fun _ => rfl⟩
      rintro ⟨_, hq⟩
      rw [NfPCFAConfig.isQueried_iff] at hq
      rcases hq with ⟨l, _, _, hl⟩
      fin_cases l <;> cases hl
    · refine ⟨.s0, rfl, fun _ => rfl, fun hn => False.elim
        (hn ⟨rfl, (NfPCFAConfig.isQueried_iff _ _).2 ⟨0, .sb, by decide, rfl⟩⟩)⟩
    · refine ⟨.s0, rfl, fun _ => rfl, fun hn => False.elim
        (hn ⟨rfl, (NfPCFAConfig.isQueried_iff _ _).2 ⟨1, .sb, by decide, rfl⟩⟩)⟩
  have s45 : exBasicsAutomaton.Step true c4 cEnd := by
    apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun i => by fin_cases i <;> rfl)
    intro i; fin_cases i
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.right, rfl, rfl⟩
    · exact ⟨.stay, rfl, rfl⟩
  refine ⟨.head s01 (.head s12 (.head s23 (.head s34 (.head s45 .refl)))), ?_⟩
  rintro c' (⟨_, hstep⟩ | ⟨⟨i, hi⟩, _, _⟩)
  · rcases hstep 0 with ⟨d, hmem, _⟩
    exact hmem
  · fin_cases i <;> exact Bool.noConfusion hi

/-- Since all accepting state sets of `exBasicsAutomaton` are empty, its accepted language is
empty in both non-returning and returning modes (`main.tex:312, 355`). -/
theorem exBasics_language_eq_zero (ret : Bool) : exBasicsAutomaton.language ret = 0 := by
  ext w
  rw [NfPCFA.mem_language_iff, NfPCFA.accepts_iff]
  constructor
  · rintro ⟨_, _, hacc⟩
    rw [NfPCFA.isAcceptingConfig_iff] at hacc
    rcases hacc.2 with ⟨_, hi, _⟩
    exact hi
  · intro h
    exact False.elim h

end Example1

/-! ### Degree-1 characterization: `nfPCFA(1)` = `1-NFA` = `1-DFA` = `REG` (`main.tex:208-209`) -/

section DegreeOne

variable {α : Type u}

/-- Embed a `1`-head FA directly into an `nfPCFA(1)` (for `k = 1`, no queries exist since
`j ≠ 0` is impossible in `Fin 1`). -/
def MultiHeadFA.toNfPCFAOne {S : Type v} (M : MultiHeadFA 1 α S) :
    NfPCFA 1 α (fun _ => S) where
  δ _ s a := (fun p : S × (Fin 1 → Move) => (.innate p.1, p.2 0)) '' M.δ s (fun _ => a)
  κ _ _ _ _ := ∅
  init _ := M.init
  accept _ := M.accept

theorem MultiHeadFA.isDeterministic_toNfPCFAOne {S : Type v} {M : MultiHeadFA 1 α S}
    (hdet : M.IsDeterministic) : M.toNfPCFAOne.IsDeterministic := by
  rw [MultiHeadFA.isDeterministic_iff] at hdet
  rw [NfPCFA.isDeterministic_iff, NfPCFA.isSingleValuedKappa_iff]
  exact ⟨fun _ s a => (hdet s _).image _, fun _ _ _ _ => Set.subsingleton_empty⟩

theorem MultiHeadFA.isCentralized_toNfPCFAOne {S : Type v} (M : MultiHeadFA 1 α S) :
    M.toNfPCFAOne.IsCentralized :=
  (NfPCFA.isCentralized_iff _).2 ⟨0,
    (NfPCFA.isCentralizedAt_iff _ 0).2 fun i hne => False.elim (hne (Subsingleton.elim i 0))⟩

theorem MultiHeadFA.language_toNfPCFAOne {S : Type v} (M : MultiHeadFA 1 α S) (ret : Bool) :
    M.toNfPCFAOne.language ret = M.language := by
  ext w
  rw [NfPCFA.mem_language_iff, MultiHeadFA.mem_language_iff,
    NfPCFA.accepts_iff, MultiHeadFA.accepts_iff]
  let toNf : MultiHeadFAConfig 1 α S → NfPCFAConfig 1 α (fun _ => S) := fun c =>
    { state := fun _ => .innate c.state, tape := c.tape }
  let toMH : NfPCFAConfig 1 α (fun _ => S) → MultiHeadFAConfig 1 α S := fun c =>
    { state := (c.state 0).innateState, tape := c.tape }
  have hall : ∀ c : NfPCFAConfig 1 α (fun _ => S), c.AllInnate := by
    intro c
    rw [NfPCFAConfig.allInnate_iff]
    intro i
    cases h : c.state i with
    | innate _ => rfl
    | query _ j hne => exact False.elim (hne (Subsingleton.elim j i))
  constructor
  · rintro ⟨c, hreach, hacc⟩
    rw [NfPCFA.isAcceptingConfig_iff] at hacc
    have hback : ∀ c1 c2, Relation.ReflTransGen (M.toNfPCFAOne.Step ret) c1 c2 →
        Relation.ReflTransGen M.Step (toMH c1) (toMH c2) := by
      intro c1 c2 hr
      induction hr with
      | refl => exact .refl
      | @tail bm bn _ hstep ih =>
        refine .tail ih ?_
        cases hstep with
        | comm hq _ _ =>
          rcases hq with ⟨i, hi⟩
          have := (NfPCFAConfig.allInnate_iff bm).1 (hall bm) i
          rw [hi] at this; exact Bool.noConfusion this
        | ordinary _ hord =>
          rcases hord 0 with ⟨d, hmem, htp⟩
          rcases hmem with ⟨⟨s', d'⟩, hd', hpair⟩
          rcases Prod.mk.inj hpair with ⟨hs', hd_eq⟩
          rw [MultiHeadFA.step_iff]
          refine ⟨d', ?_, fun i => ?_⟩
          · have : (toMH bn).state = s' := by simp [toMH, ← hs']
            rw [this]
            have hsym : (fun i : Fin 1 => headSym (bm.tape i)) =
                (fun _ : Fin 1 => headSym (bm.tape 0)) := by
              funext i; rw [Subsingleton.elim i 0]
            simpa [toMH, hsym] using hd'
          · rw [Subsingleton.elim i 0]
            simpa [toMH, ← hd_eq] using htp
    refine ⟨toMH c, hback _ _ hreach, (MultiHeadFA.isAcceptingConfig_iff _ _).2 ⟨?_, ?_⟩⟩
    · rcases hacc.2 with ⟨i, hiacc, _⟩
      rw [Subsingleton.elim i 0] at hiacc
      exact hiacc
    · rcases hacc.2 with ⟨i, _, hiδ⟩
      rw [Subsingleton.elim i 0] at hiδ
      have hsym : (fun j : Fin 1 => headSym (c.tape j)) =
          (fun _ : Fin 1 => headSym (c.tape 0)) := by
        funext j; rw [Subsingleton.elim j 0]
      change M.δ (c.state 0).innateState (fun j => headSym (c.tape j)) = ∅
      rw [hsym]
      exact Set.image_eq_empty.mp hiδ
  · rintro ⟨c, hreach, hacc⟩
    rw [MultiHeadFA.isAcceptingConfig_iff] at hacc
    have hfwd : ∀ c1 c2, Relation.ReflTransGen M.Step c1 c2 →
        Relation.ReflTransGen (M.toNfPCFAOne.Step ret) (toNf c1) (toNf c2) := by
      intro c1 c2 hr
      induction hr with
      | refl => exact .refl
      | @tail bm bn _ hstep ih =>
        refine .tail ih ?_
        rw [MultiHeadFA.step_iff] at hstep
        rcases hstep with ⟨d, hm, htp⟩
        apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun _ => rfl)
        intro i
        rw [Subsingleton.elim i 0]
        refine ⟨d 0, ?_, htp 0⟩
        refine ⟨(bn.state, d), ?_, rfl⟩
        have hsym : (fun j : Fin 1 => headSym (bm.tape j)) =
            (fun _ : Fin 1 => headSym (bm.tape 0)) := by
          funext j; rw [Subsingleton.elim j 0]
        rw [← hsym]
        exact hm
    refine ⟨toNf c, hfwd _ _ hreach, (NfPCFA.isAcceptingConfig_iff _ _).2
      ⟨(NfPCFAConfig.allInnate_iff _).2 fun _ => rfl, 0, hacc.1, ?_⟩⟩
    have hsym : (fun j : Fin 1 => headSym (c.tape j)) =
        (fun _ : Fin 1 => headSym (c.tape 0)) := by
      funext j; rw [Subsingleton.elim j 0]
    simp only [toNf, CompState.innateState_innate, MultiHeadFA.toNfPCFAOne]
    rw [← hsym, hacc.2, Set.image_empty]

/-- Convert a Mathlib `DFA α σ` into an equivalent `1-DFA`. -/
def dfaToOneDFA {σ : Type v} (D : DFA α σ) : MultiHeadFA 1 α (Option σ) where
  δ st a :=
    match st with
    | none => ∅
    | some s =>
      match a 0 with
      | .sym x => {(some (D.step s x), fun _ => .right)}
      | .eoi => { p | s ∈ D.accept ∧ p = (none, fun _ => .stay) }
  init := some D.start
  accept := {none}

theorem isDeterministic_dfaToOneDFA {σ : Type v} (D : DFA α σ) :
    (dfaToOneDFA D).IsDeterministic := by
  rw [MultiHeadFA.isDeterministic_iff]
  intro st a
  cases st with
  | none => exact Set.subsingleton_empty
  | some s =>
    simp only [dfaToOneDFA]
    cases a 0 with
    | sym x => exact Set.subsingleton_singleton
    | eoi =>
      rintro p₁ ⟨_, rfl⟩ p₂ ⟨_, rfl⟩
      rfl

theorem language_dfaToOneDFA {σ : Type v} (D : DFA α σ) :
    (dfaToOneDFA D).language = D.accepts := by
  ext w
  rw [MultiHeadFA.mem_language_iff, MultiHeadFA.accepts_iff, DFA.mem_accepts]
  have hrun : ∀ s (xs : List α),
      Relation.ReflTransGen (dfaToOneDFA D).Step
        { state := some s, tape := fun _ => xs }
        { state := some (D.evalFrom s xs), tape := fun _ => [] } := by
    intro s xs
    induction xs generalizing s with
    | nil => exact .refl
    | cons a rest ih =>
      refine .head ((MultiHeadFA.step_iff _ _ _).2 ⟨fun _ => .right, ?_, fun _ => rfl⟩)
        (ih (D.step s a))
      simp [dfaToOneDFA]
  have hback : ∀ s (xs : List α) c,
      Relation.ReflTransGen (dfaToOneDFA D).Step
        { state := some s, tape := fun _ => xs } c →
      (dfaToOneDFA D).IsAcceptingConfig c →
      D.evalFrom s xs ∈ D.accept := by
    intro s xs
    induction xs generalizing s with
    | nil =>
      intro c hr hacc
      rw [MultiHeadFA.isAcceptingConfig_iff] at hacc
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => cases hacc.1
      | head hstep hrest =>
        rw [MultiHeadFA.step_iff] at hstep
        rcases hstep with ⟨d, hmem, _⟩
        exact hmem.1
    | cons a rest ih =>
      intro c hr hacc
      rw [MultiHeadFA.isAcceptingConfig_iff] at hacc
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => cases hacc.1
      | head hstep hrest =>
        rw [MultiHeadFA.step_iff] at hstep
        rcases hstep with ⟨d, hmem, htp⟩
        simp only [dfaToOneDFA, headSym_cons, Set.mem_singleton_iff] at hmem
        rcases Prod.mk.inj hmem with ⟨hs', rfl⟩
        have hcfg : _ = ({ state := some (D.step s a), tape := fun _ => rest } :
            MultiHeadFAConfig 1 α (Option σ)) :=
          MultiHeadFAConfig.ext hs' (funext fun i => by simpa using htp i)
        rw [hcfg] at hrest
        exact ih (D.step s a) c hrest ((MultiHeadFA.isAcceptingConfig_iff _ _).2 hacc)
  constructor
  · rintro ⟨c, hreach, hacc⟩
    exact hback D.start w c hreach hacc
  · intro hacc
    refine ⟨{ state := none, tape := fun _ => [] },
      .tail (hrun D.start w)
        ((MultiHeadFA.step_iff _ _ _).2 ⟨fun _ => .stay, ⟨hacc, rfl⟩, fun _ => rfl⟩),
      (MultiHeadFA.isAcceptingConfig_iff _ _).2 ⟨rfl, rfl⟩⟩

/-- Convert any `1`-head NFA into an equivalent Mathlib `NFA α (Option S)`. -/
def oneNFAToMathlibNFA {S : Type v} (M : MultiHeadFA 1 α S) : NFA α (Option S) where
  step st a :=
    match st with
    | none => {none}
    | some s =>
      let stayRel : S → S → Prop := fun u v => (v, fun _ => .stay) ∈ M.δ u (fun _ => .sym a)
      { x | (∃ s' u, x = some s' ∧ Relation.ReflTransGen stayRel s u ∧
              (s', fun _ => .right) ∈ M.δ u (fun _ => .sym a)) ∨
            (x = none ∧ ∃ u, Relation.ReflTransGen stayRel s u ∧
              u ∈ M.accept ∧ M.δ u (fun _ => .sym a) = ∅) }
  start := {some M.init}
  accept :=
    { x | x = none ∨
      ∃ s u, x = some s ∧
        Relation.ReflTransGen (fun u v => ∃ d, (v, d) ∈ M.δ u (fun _ => .eoi)) s u ∧
        u ∈ M.accept ∧ M.δ u (fun _ => .eoi) = ∅ }

private theorem mem_evalFrom_none {S : Type v} (M : MultiHeadFA 1 α S) (xs : List α) :
    none ∈ (oneNFAToMathlibNFA M).evalFrom {none} xs := by
  induction xs with
  | nil => simp [NFA.evalFrom_nil]
  | cons a rest ih =>
    rw [NFA.evalFrom_cons]
    have hstep : (oneNFAToMathlibNFA M).stepSet {none} a = {none} := by
      rw [NFA.stepSet_singleton]; rfl
    rw [hstep]
    exact ih

theorem language_oneNFAToMathlibNFA {S : Type v} (M : MultiHeadFA 1 α S) :
    (oneNFAToMathlibNFA M).accepts = M.language := by
  ext w
  rw [NFA.accepts_eq_acceptsFrom_start, MultiHeadFA.mem_language_iff, MultiHeadFA.accepts_iff]
  suffices hgen : ∀ (xs : List α) (s : S),
      xs ∈ (oneNFAToMathlibNFA M).acceptsFrom {some s} ↔
      ∃ c, Relation.ReflTransGen M.Step { state := s, tape := fun _ => xs } c ∧
        M.IsAcceptingConfig c by
    exact hgen w M.init
  intro xs
  induction xs with
  | nil =>
    intro s
    rw [NFA.nil_mem_acceptsFrom]
    constructor
    · rintro ⟨st, hst, hacc⟩
      rw [Set.mem_singleton_iff] at hst
      subst hst
      rcases hacc with hnone | ⟨s₀, u, hso, hstay, huacc, huδ⟩
      · cases hnone
      · have : s = s₀ := Option.some.inj hso
        subst this
        have hrun : ∀ a b, Relation.ReflTransGen
            (fun u v => ∃ d, (v, d) ∈ M.δ u (fun _ => .eoi)) a b →
            Relation.ReflTransGen M.Step
              { state := a, tape := fun _ => [] } { state := b, tape := fun _ => [] } := by
          intro a b hr
          induction hr with
          | refl => exact .refl
          | tail _ hs ih =>
            rcases hs with ⟨d, hd⟩
            exact .tail ih ((MultiHeadFA.step_iff _ _ _).2 ⟨d, hd, fun _ => by simp⟩)
        exact ⟨{ state := u, tape := fun _ => [] }, hrun s u hstay,
          (MultiHeadFA.isAcceptingConfig_iff _ _).2 ⟨huacc, huδ⟩⟩
    · rintro ⟨c, hreach, hacc⟩
      rw [MultiHeadFA.isAcceptingConfig_iff] at hacc
      have hnil : ∀ c1 c2, Relation.ReflTransGen M.Step c1 c2 →
          c1.tape = (fun _ => []) →
          c2.tape = (fun _ => []) ∧
          Relation.ReflTransGen
            (fun u v => ∃ d, (v, d) ∈ M.δ u (fun _ => .eoi)) c1.state c2.state := by
        intro c1 c2 hr
        induction hr with
        | refl => intro h1; exact ⟨h1, .refl⟩
        | @tail bm bn _ hstep ih =>
          intro h1
          rcases ih h1 with ⟨hm, hrm⟩
          rw [MultiHeadFA.step_iff] at hstep
          rcases hstep with ⟨d, hd, htp⟩
          have htp' : bn.tape = (fun _ : Fin 1 => ([] : List α)) :=
            funext fun i => by rw [htp i, hm]; simp
          refine ⟨htp', .tail hrm ⟨d, ?_⟩⟩
          simpa [hm] using hd
      rcases hnil _ _ hreach rfl with ⟨hctape, hstay⟩
      refine ⟨some s, rfl, Or.inr ⟨s, c.state, rfl, hstay, hacc.1, ?_⟩⟩
      simpa [hctape] using hacc.2
  | cons a rest ih =>
    intro s
    rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, NFA.mem_acceptsFrom]
    have hstayRun : ∀ x y, Relation.ReflTransGen
        (fun u v => (v, fun _ => .stay) ∈ M.δ u (fun _ => .sym a)) x y →
        Relation.ReflTransGen M.Step
          { state := x, tape := fun _ => a :: rest }
          { state := y, tape := fun _ => a :: rest } := by
      intro x y hr
      induction hr with
      | refl => exact .refl
      | tail _ hs ihs =>
        exact .tail ihs ((MultiHeadFA.step_iff _ _ _).2 ⟨fun _ => .stay, hs, fun _ => rfl⟩)
    constructor
    · rintro ⟨t, htacc, hteval⟩
      rw [NFA.mem_evalFrom_iff_exists] at hteval
      rcases hteval with ⟨st, hst, hte⟩
      rcases hst with ⟨s', u, rfl, hstay, hright⟩ | ⟨rfl, u, hstay, huacc, huδ⟩
      · have hrest_acc : rest ∈ (oneNFAToMathlibNFA M).acceptsFrom {some s'} :=
          NFA.mem_acceptsFrom.2 ⟨t, htacc, hte⟩
        rcases (ih s').1 hrest_acc with ⟨c, hrc, hacc⟩
        have hstepR : M.Step { state := u, tape := fun _ => a :: rest }
            { state := s', tape := fun _ => rest } :=
          (MultiHeadFA.step_iff _ _ _).2 ⟨fun _ => .right, hright, fun _ => rfl⟩
        exact ⟨c, (hstayRun s u hstay).trans (.head hstepR hrc), hacc⟩
      · exact ⟨{ state := u, tape := fun _ => a :: rest }, hstayRun s u hstay,
          (MultiHeadFA.isAcceptingConfig_iff _ _).2 ⟨huacc, huδ⟩⟩
    · rintro ⟨c, hreach, hacc⟩
      have hdecomp : ∀ c1 c2, Relation.ReflTransGen M.Step c1 c2 →
          ∀ u, c1 = { state := u, tape := fun _ => a :: rest } →
          M.IsAcceptingConfig c2 →
          (∃ v, Relation.ReflTransGen
              (fun x y => (y, fun _ => .stay) ∈ M.δ x (fun _ => .sym a)) u v ∧
              v ∈ M.accept ∧ M.δ v (fun _ => .sym a) = ∅) ∨
          (∃ v s', Relation.ReflTransGen
              (fun x y => (y, fun _ => .stay) ∈ M.δ x (fun _ => .sym a)) u v ∧
              (s', fun _ => .right) ∈ M.δ v (fun _ => .sym a) ∧
              Relation.ReflTransGen M.Step { state := s', tape := fun _ => rest } c2) := by
        intro c1 c2 hr
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro u h1 hacc2
          subst h1
          rw [MultiHeadFA.isAcceptingConfig_iff] at hacc2
          exact Or.inl ⟨u, .refl, hacc2.1, hacc2.2⟩
        | @head b1 b2 hstep hrest ih' =>
          intro u h1 hacc2
          subst h1
          rw [MultiHeadFA.step_iff] at hstep
          rcases hstep with ⟨d, hd, htp⟩
          cases hd0 : d 0 with
          | stay =>
            have hdeq : d = fun _ => .stay := funext fun i => by rw [Subsingleton.elim i 0, hd0]
            subst hdeq
            have hb2 : b2 = { state := b2.state, tape := fun _ => a :: rest } :=
              MultiHeadFAConfig.ext rfl (funext fun i => by simpa using htp i)
            rcases ih' b2.state hb2 hacc2 with ⟨v, hst, hv1, hv2⟩ | ⟨v, s', hst, hrv, hrc⟩
            · exact Or.inl ⟨v, .head hd hst, hv1, hv2⟩
            · exact Or.inr ⟨v, s', .head hd hst, hrv, hrc⟩
          | right =>
            have hdeq : d = fun _ => .right := funext fun i => by rw [Subsingleton.elim i 0, hd0]
            subst hdeq
            have hb2 : b2 = { state := b2.state, tape := fun _ => rest } :=
              MultiHeadFAConfig.ext rfl (funext fun i => by simpa using htp i)
            rw [hb2] at hrest
            exact Or.inr ⟨u, b2.state, .refl, hd, hrest⟩
      rcases hdecomp _ _ hreach s rfl hacc with ⟨v, hstay, hvacc, hvδ⟩ | ⟨v, s', hstay, hrv, hrc⟩
      · refine ⟨none, Or.inl rfl, ?_⟩
        rw [NFA.mem_evalFrom_iff_exists]
        exact ⟨none, Or.inr ⟨rfl, v, hstay, hvacc, hvδ⟩, mem_evalFrom_none M rest⟩
      · have hrest_acc : rest ∈ (oneNFAToMathlibNFA M).acceptsFrom {some s'} :=
          (ih s').2 ⟨c, hrc, hacc⟩
        rw [NFA.mem_acceptsFrom] at hrest_acc
        rcases hrest_acc with ⟨t, htacc, hteval⟩
        refine ⟨t, htacc, ?_⟩
        rw [NFA.mem_evalFrom_iff_exists]
        exact ⟨some s', Or.inl ⟨s', v, rfl, hstay, hrv⟩, hteval⟩

/-- One-head NFAs recognize exactly the regular languages (`Mathlib.Language.IsRegular`). -/
theorem oneNFALang_eq_regular (α : Type u) :
    kNFALang 1 α = { L : Language α | L.IsRegular } := by
  classical
  ext L
  rw [mem_kNFALang_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hfin, M, rfl⟩
    have := Fintype.ofFinite S
    rw [← language_oneNFAToMathlibNFA M, ← NFA.toDFA_correct]
    exact Language.isRegular_iff.2
      ⟨Set (Option S), inferInstance, (oneNFAToMathlibNFA M).toDFA, rfl⟩
  · intro hreg
    rcases Language.isRegular_iff.{u, u}.1 hreg with ⟨σ, _, D, rfl⟩
    exact ⟨Option σ, inferInstance, dfaToOneDFA D, language_dfaToOneDFA D⟩

/-- One-head DFAs recognize exactly the regular languages (`Mathlib.Language.IsRegular`). -/
theorem oneDFALang_eq_regular (α : Type u) :
    kDFALang 1 α = { L : Language α | L.IsRegular } := by
  apply Set.Subset.antisymm
  · rw [← oneNFALang_eq_regular]
    exact kDFALang_subset_kNFALang 1 α
  · intro L hreg
    rw [mem_kDFALang_iff]
    rcases Language.isRegular_iff.{u, u}.1 hreg with ⟨σ, _, D, rfl⟩
    exact ⟨Option σ, inferInstance, dfaToOneDFA D, isDeterministic_dfaToOneDFA D,
      language_dfaToOneDFA D⟩

end DegreeOne

end Papers.arxiv_2606_26684
