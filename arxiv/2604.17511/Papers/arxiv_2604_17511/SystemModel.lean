module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Fernandez, "Atomic Decision
   Boundaries: A Structural Requirement for Guaranteeing Execution-Time Admissibility in
   Autonomous Systems", arXiv:2604.17511, https://arxiv.org/abs/2604.17511, DOI:
   https://doi.org/10.5281/zenodo.19670649. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Execution

/-!
# System Model for Atomic Decision Boundaries (`arXiv:2604.17511`, §2 & §3.1)

This module formalizes the labeled transition system (LTS) execution model, finite execution traces,
admissibility predicates, admissibility preservation, the three-valued decision domain, decision
consistency, and the non-triviality assumptions from Sections 2 and 3.1 of Marcelo Fernandez,
*Atomic Decision Boundaries: A Structural Requirement for Guaranteeing Execution-Time Admissibility
in Autonomous Systems* (`arXiv:2604.17511`).

## Main definitions

- `ActionLabel`: partitioned action labels `Act = A ⊔ A_env` (`def:lts`).
- `GovernanceLTS`: labeled transition system `Cslib.LTS S (ActionLabel A E)` (`def:lts`).
- `ExecutionTrace`: finite alternating execution trace wrapping `Cslib.LTS.Execution` (`def:trace`).
- `PreservesAdmissibilityOn` / `PreservesAdmissibility`: admissibility preservation across all
  finite execution traces (`def:admpres`).
- `Disposition`: three-valued decision domain `D = {Allow, Refuse, Escalate}` (Definition 3.1).
- `DecisionConsistent`: consistency of a decision function `D` with admissibility `adm`
  (`def:decfun`).
- `LiteralNonTrivial` & `CoupledNonTrivial`: literal (decoupled) and coupled forms of
  Assumption 2.1 (`asm:nontrivial`).

## Main results

- `preservesAdmissibilityOn_iff_forall_tr` & `preservesAdmissibility_iff_forall_tr`: trace-level
  admissibility preservation is equivalent to step-level admissibility preservation.
- `DecisionConsistent.allow_iff_adm_of_ne_escalate`: for non-escalated pairs, `D s a = .allow`
  holds if and only if `adm s a = true` (`def:decfun`).
- `CoupledNonTrivial.toLiteral`: coupled non-triviality implies literal non-triviality.
-/

public section

namespace Papers.arxiv_2604_17511

universe u v w u' v'

/-- Partitioned action label set `Act = A ⊔ A_env` with disjoint agent actions `A` and
environment actions `E` (`def:lts`). -/
inductive ActionLabel (A : Type u) (E : Type v) : Type (max u v) where
  /-- An agent action `a ∈ A` subject to governance. -/
  | agent (a : A)
  /-- An environment action `e ∈ A_env` representing an external state modification. -/
  | env (e : E)
  deriving DecidableEq, Repr

/-- A governed labeled transition system `M = (S, A ⊔ A_env, →)` built directly on `Cslib.LTS`
(`def:lts`). -/
abbrev GovernanceLTS (S : Type u) (A : Type v) (E : Type w) :=
  Cslib.LTS S (ActionLabel A E)

/-- A finite alternating execution trace `s₀ a₁ s₁ ⋯ aₙ sₙ` in an LTS `lts`, wrapping
`Cslib.LTS.Execution` (`def:trace`). -/
@[ext]
structure ExecutionTrace {Q : Type u} {L : Type v} (lts : Cslib.LTS Q L) : Type (max u v) where
  /-- The starting state `s₀`. -/
  start : Q
  /-- The ending state `sₙ`. -/
  finish : Q
  /-- The finite sequence of transition labels `[a₁, ..., aₙ]`. -/
  labels : List L
  /-- The finite sequence of visited states `[s₀, s₁, ..., sₙ]`. -/
  states : List Q
  /-- The witness that every consecutive triple `(sᵢ, aᵢ₊₁, sᵢ₊₁)` is a transition in `lts`. -/
  exec : lts.Execution start labels finish states

namespace ExecutionTrace

variable {Q : Type u} {L : Type v} {lts : Cslib.LTS Q L}

/-- The zero-step execution trace starting and ending at `q`. -/
def refl (lts : Cslib.LTS Q L) (q : Q) : ExecutionTrace lts where
  start := q
  finish := q
  labels := []
  states := [q]
  exec := Cslib.LTS.Execution.refl q

/-- The one-step execution trace associated to a single transition `q —μ→ q'`. -/
@[expose]
def ofTr {q q' : Q} {μ : L} (htr : lts.Tr q μ q') : ExecutionTrace lts where
  start := q
  finish := q'
  labels := [μ]
  states := [q, q']
  exec := Cslib.LTS.Execution.of_tr htr

/-- Prepending a single transition `q₀ —μ→ σ.start` to an execution trace `σ`. -/
@[expose]
def cons {q₀ : Q} {μ : L} (σ : ExecutionTrace lts) (htr : lts.Tr q₀ μ σ.start) :
    ExecutionTrace lts where
  start := q₀
  finish := σ.finish
  labels := μ :: σ.labels
  states := q₀ :: σ.states
  exec := Cslib.LTS.Execution.stepL htr σ.exec

/-- Concatenating two composable execution traces whose shared endpoint coincides. -/
@[expose]
def comp (σ₁ σ₂ : ExecutionTrace lts) (h : σ₁.finish = σ₂.start) : ExecutionTrace lts where
  start := σ₁.start
  finish := σ₂.finish
  labels := σ₁.labels ++ σ₂.labels
  states := σ₁.states ++ σ₂.states.tail
  exec := Cslib.LTS.Execution.comp σ₁.exec (h ▸ σ₂.exec)

/-- Length relation between `states` and `labels`: `σ.states.length = σ.labels.length + 1`. -/
theorem states_length (σ : ExecutionTrace lts) : σ.states.length = σ.labels.length + 1 :=
  σ.exec.length

/-- The `k`-th step of an execution trace is a valid transition of `lts`. -/
theorem step_tr (σ : ExecutionTrace lts) (k : ℕ) (hk : k < σ.labels.length) :
    lts.Tr (σ.states[k]'(by have := σ.states_length; omega)) σ.labels[k]
      (σ.states[k + 1]'(by have := σ.states_length; omega)) :=
  σ.exec.trans k hk

/-- A transition `q —μ→ q'` occurs in execution trace `σ` if it appears at some index `k`. -/
def OccursIn (σ : ExecutionTrace lts) (q : Q) (μ : L) (q' : Q) : Prop :=
  ∃ (k : ℕ) (hk : k < σ.labels.length),
    σ.states[k]'(by have := σ.states_length; omega) = q ∧
    σ.labels[k] = μ ∧
    σ.states[k + 1]'(by have := σ.states_length; omega) = q'

/-- Every transition occurring in an execution trace is a transition of `lts`. -/
theorem tr_of_occursIn {σ : ExecutionTrace lts} {q q' : Q} {μ : L}
    (h : σ.OccursIn q μ q') : lts.Tr q μ q' := by
  rcases h with ⟨k, hk, hq, hμ, hq'⟩
  simpa [hq, hμ, hq'] using σ.step_tr k hk

/-- A single transition `htr : lts.Tr q μ q'` occurs in its one-step trace `ofTr htr`. -/
theorem occursIn_ofTr {q q' : Q} {μ : L} (htr : lts.Tr q μ q') :
    (ExecutionTrace.ofTr htr).OccursIn q μ q' :=
  ⟨0, by simp [ofTr], rfl, rfl, rfl⟩

/-- A transition occurring in `σ` also occurs in `σ.cons htr`. -/
theorem occursIn_cons_of_occursIn {q₀ q q' : Q} {μ₀ μ : L} {σ : ExecutionTrace lts}
    (htr : lts.Tr q₀ μ₀ σ.start) (h : σ.OccursIn q μ q') :
    (σ.cons htr).OccursIn q μ q' := by
  rcases h with ⟨k, hk, hq, hμ, hq'⟩
  exact ⟨k + 1, by simpa [cons] using Nat.succ_lt_succ hk,
    by simpa [cons] using hq, by simpa [cons] using hμ, by simpa [cons] using hq'⟩

/-- The head transition `htr` occurs in `σ.cons htr`. -/
theorem occursIn_cons_head {q₀ : Q} {μ₀ : L} {σ : ExecutionTrace lts}
    (htr : lts.Tr q₀ μ₀ σ.start) :
    (σ.cons htr).OccursIn q₀ μ₀ σ.start :=
  ⟨0, by simp [cons], rfl, rfl, by simpa [cons] using σ.exec.start⟩

/-- A transition occurring in `σ₁` occurs in `comp σ₁ σ₂ h`. -/
theorem occursIn_comp_left {σ₁ σ₂ : ExecutionTrace lts} {q q' : Q} {μ : L}
    (h : σ₁.finish = σ₂.start) (hocc : σ₁.OccursIn q μ q') :
    (σ₁.comp σ₂ h).OccursIn q μ q' := by
  rcases hocc with ⟨k, hk, hq, hμ, hq'⟩
  have hlen₁ : σ₁.states.length = σ₁.labels.length + 1 := σ₁.states_length
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · simp [comp]; omega
  · simp only [comp]
    rw [List.getElem_append_left (by omega)]
    exact hq
  · simp only [comp]
    rw [List.getElem_append_left hk]
    exact hμ
  · simp only [comp]
    rw [List.getElem_append_left (by omega)]
    exact hq'

/-- A transition occurring in `σ₂` occurs in `comp σ₁ σ₂ h`. -/
theorem occursIn_comp_right {σ₁ σ₂ : ExecutionTrace lts} {q q' : Q} {μ : L}
    (h : σ₁.finish = σ₂.start) (hocc : σ₂.OccursIn q μ q') :
    (σ₁.comp σ₂ h).OccursIn q μ q' := by
  rcases hocc with ⟨k, hk, hq, hμ, hq'⟩
  have hlen₁ : σ₁.states.length = σ₁.labels.length + 1 := σ₁.states_length
  have hlen₂ : σ₂.states.length = σ₂.labels.length + 1 := σ₂.states_length
  refine ⟨σ₁.labels.length + k, ?_, ?_, ?_, ?_⟩
  · simp [comp]; omega
  · simp only [comp]
    cases k with
    | zero =>
      rw [List.getElem_append_left (by omega)]
      have hlast : σ₁.states[σ₁.labels.length]'(by omega) = σ₁.finish := σ₁.exec.last'
      have hstart : σ₂.states[0]'(by omega) = σ₂.start := σ₂.exec.start
      simpa [hlast, h, ← hstart] using hq
    | succ k' =>
      rw [List.getElem_append_right (by omega)]
      have hidx : σ₁.labels.length + (k' + 1) - σ₁.states.length = k' := by omega
      simp only [hidx, List.getElem_tail]
      exact hq
  · simp only [comp]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using hμ
  · simp only [comp]
    rw [List.getElem_append_right (by omega)]
    have hidx : σ₁.labels.length + k + 1 - σ₁.states.length = k := by omega
    simp only [hidx, List.getElem_tail]
    exact hq'

/-- A transition occurs in some finite execution trace of `lts` if and only if it belongs to
`lts.Tr`. -/
theorem exists_occursIn_iff_tr {q q' : Q} {μ : L} :
    (∃ σ : ExecutionTrace lts, σ.OccursIn q μ q') ↔ lts.Tr q μ q' :=
  ⟨fun ⟨_, h⟩ ↦ tr_of_occursIn h, fun htr ↦ ⟨ofTr htr, occursIn_ofTr htr⟩⟩

/-- Every multistep transition `lts.MTr q μs q'` lifts to a finite `ExecutionTrace`. -/
theorem exists_of_mTr {q q' : Q} {μs : List L} (hmtr : lts.MTr q μs q') :
    ∃ σ : ExecutionTrace lts, σ.start = q ∧ σ.finish = q' ∧ σ.labels = μs := by
  obtain ⟨ss, hex⟩ := Cslib.LTS.Execution.of_mTr hmtr
  exact ⟨⟨q, q', μs, ss, hex⟩, rfl, rfl, rfl⟩

end ExecutionTrace

/-- An LTS `lts` with underlying-state projection `sysState` and committed-action extractor
`committedAction` preserves admissibility (`adm`) if every committed agent action `a` occurring
in every finite execution trace originates from an admissible underlying state (`def:admpres`). -/
def PreservesAdmissibilityOn {Q : Type u'} {L : Type v'} {S : Type u} {A : Type v}
    (lts : Cslib.LTS Q L) (sysState : Q → S) (committedAction : L → Option A)
    (adm : S → A → Bool) : Prop :=
  ∀ (σ : ExecutionTrace lts) (q q' : Q) (μ : L) (a : A),
    σ.OccursIn q μ q' → committedAction μ = some a → adm (sysState q) a = true

/-- Applying `PreservesAdmissibilityOn` to a transition occurring in an execution trace. -/
theorem PreservesAdmissibilityOn.apply {Q : Type u'} {L : Type v'} {S : Type u} {A : Type v}
    {lts : Cslib.LTS Q L} {sysState : Q → S} {committedAction : L → Option A}
    {adm : S → A → Bool}
    (h : PreservesAdmissibilityOn lts sysState committedAction adm)
    {σ : ExecutionTrace lts} {q q' : Q} {μ : L} {a : A}
    (hocc : σ.OccursIn q μ q') (hact : committedAction μ = some a) :
    adm (sysState q) a = true :=
  h σ q q' μ a hocc hact

/-- Trace-level admissibility preservation is equivalent to step-level admissibility preservation
over all transitions of `lts`. -/
theorem preservesAdmissibilityOn_iff_forall_tr {Q : Type u'} {L : Type v'} {S : Type u} {A : Type v}
    (lts : Cslib.LTS Q L) (sysState : Q → S) (committedAction : L → Option A)
    (adm : S → A → Bool) :
    PreservesAdmissibilityOn lts sysState committedAction adm ↔
      ∀ q q' μ a, lts.Tr q μ q' → committedAction μ = some a → adm (sysState q) a = true := by
  constructor
  · intro hpres q q' μ a htr hact
    exact hpres (ExecutionTrace.ofTr htr) q q' μ a (ExecutionTrace.occursIn_ofTr htr) hact
  · intro hstep σ q q' μ a hocc hact
    exact hstep q q' μ a (ExecutionTrace.tr_of_occursIn hocc) hact

/-- A governed LTS `M = (S, A ⊔ A_env, →)` preserves admissibility if every agent transition
`s —a→ s'` occurring in any trace `σ ∈ Traces(M)` satisfies `adm s a = true` (`def:admpres`). -/
def PreservesAdmissibility {S : Type u} {A : Type v} {E : Type w}
    (M : GovernanceLTS S A E) (adm : S → A → Bool) : Prop :=
  PreservesAdmissibilityOn M id
    (fun | .agent a => some a | .env _ => none) adm

/-- Characterization of `PreservesAdmissibility` for a `GovernanceLTS` in terms of single
agent transitions. -/
theorem preservesAdmissibility_iff_forall_tr {S : Type u} {A : Type v} {E : Type w}
    (M : GovernanceLTS S A E) (adm : S → A → Bool) :
    PreservesAdmissibility M adm ↔
      ∀ s s' a, M.Tr s (.agent a) s' → adm s a = true := by
  rw [PreservesAdmissibility, preservesAdmissibilityOn_iff_forall_tr]
  constructor
  · intro h s s' a htr
    exact h s s' (.agent a) a htr rfl
  · intro h s s' μ a htr hact
    cases μ with
    | agent a' =>
      simp only [Option.some.injEq] at hact
      subst hact
      exact h s s' a' htr
    | env _ =>
      simp at hact

/-- The three-valued decision domain `D = {Allow, Refuse, Escalate}` (Section 3.1). -/
inductive Disposition : Type where
  /-- The action is permitted to execute. -/
  | allow
  /-- The action is rejected without executing. -/
  | refuse
  /-- The action is suspended pending external supervisor resolution. -/
  | escalate
  deriving DecidableEq, Repr

/-- A decision function `D : S → A → Disposition` is consistent with admissibility predicate
`adm : S → A → Bool` if conditions (i)–(iv) of Definition 3.2 (`def:decfun`) hold for all
`(s, a) ∈ S × A`. -/
structure DecisionConsistent {S : Type u} {A : Type v}
    (adm : S → A → Bool) (D : S → A → Disposition) : Prop where
  /-- Condition (i): `D(s, a) = Allow → Adm(s, a) = true`. -/
  allow_imp_adm : ∀ s a, D s a = .allow → adm s a = true
  /-- Condition (ii): `D(s, a) = Refuse → Adm(s, a) = false`. -/
  refuse_imp_not_adm : ∀ s a, D s a = .refuse → adm s a = false
  /-- Condition (iii): `Adm(s, a) = true → D(s, a) ≠ Refuse`. -/
  adm_imp_ne_refuse : ∀ s a, adm s a = true → D s a ≠ .refuse
  /-- Condition (iv): `Adm(s, a) = false → D(s, a) ≠ Allow`. -/
  not_adm_imp_ne_allow : ∀ s a, adm s a = false → D s a ≠ .allow

namespace DecisionConsistent

variable {S : Type u} {A : Type v} {adm : S → A → Bool} {D : S → A → Disposition}

/-- Conditions (i) and (ii) of Definition 3.2 automatically entail their contrapositives (iii)
and (iv). -/
theorem of_allow_refuse
    (hallow : ∀ s a, D s a = .allow → adm s a = true)
    (hrefuse : ∀ s a, D s a = .refuse → adm s a = false) :
    DecisionConsistent adm D where
  allow_imp_adm := hallow
  refuse_imp_not_adm := hrefuse
  adm_imp_ne_refuse := fun s a hadm hEq ↦ by
    have hfalse := hrefuse s a hEq
    rw [hadm] at hfalse
    exact Bool.noConfusion hfalse
  not_adm_imp_ne_allow := fun s a hnot hEq ↦ by
    have htrue := hallow s a hEq
    rw [hnot] at htrue
    exact Bool.noConfusion htrue

/-- Consequence of Definition 3.2 (`main.tex:393-394`): whenever `D(s, a) ≠ Escalate`, we have
`D(s, a) = Allow ↔ Adm(s, a) = true`. -/
theorem allow_iff_adm_of_ne_escalate (h : DecisionConsistent adm D) {s : S} {a : A}
    (hne : D s a ≠ .escalate) :
    D s a = .allow ↔ adm s a = true := by
  constructor
  · exact h.allow_imp_adm s a
  · intro hadm
    cases hD : D s a with
    | allow => rfl
    | refuse => exact absurd hD (h.adm_imp_ne_refuse s a hadm)
    | escalate => exact absurd hD hne

/-- When `adm s a = false`, a consistent decision function outputs either `Refuse` or `Escalate`
(`main.tex:768-769`). -/
theorem refuse_or_escalate_of_not_adm (h : DecisionConsistent adm D) {s : S} {a : A}
    (hnot : adm s a = false) :
    D s a = .refuse ∨ D s a = .escalate := by
  cases hD : D s a with
  | allow => exact absurd hD (h.not_adm_imp_ne_allow s a hnot)
  | refuse => exact Or.inl rfl
  | escalate => exact Or.inr rfl

end DecisionConsistent

/-- The literal (decoupled-quantifier) form of Assumption 2.1 (`asm:nontrivial`,
`main.tex:304-314`), where clauses (i) and (ii) bind separate existential states and actions.
See `literal_nontrivial_counterexample_two_actions` and
`literal_nontrivial_counterexample_single_action` in `Examples.lean` for counterexamples showing
that Theorem 5.1 requires the coupled form `CoupledNonTrivial`. -/
def LiteralNonTrivial {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (adm : S → A → Bool) (D : S → A → Disposition) : Prop :=
  (∃ s a, adm s a = true ∧ D s a = .allow) ∧
  (∃ s a e sStar, envLTS.Tr s e sStar ∧ adm sStar a = false)

/-- Characterization of `LiteralNonTrivial`. -/
theorem literalNonTrivial_iff {S : Type u} {A : Type v} {E : Type w}
    {envLTS : Cslib.LTS S E} {adm : S → A → Bool} {D : S → A → Disposition} :
    LiteralNonTrivial envLTS adm D ↔
      (∃ s a, adm s a = true ∧ D s a = .allow) ∧
      (∃ s a e sStar, envLTS.Tr s e sStar ∧ adm sStar a = false) := Iff.rfl

/-- The coupled form of Assumption 2.1 (`asm:nontrivial`) actually used in the proof of
Theorem 5.1 (`main.tex:725-728`): there exist `s ∈ S`, `a ∈ A`, `e ∈ A_env`, and `s* ∈ S` such
that `Adm(s, a) = true`, `D(s, a) = Allow`, `s —e→ s*`, and `Adm(s*, a) = false`. -/
def CoupledNonTrivial {S : Type u} {A : Type v} {E : Type w}
    (envLTS : Cslib.LTS S E) (adm : S → A → Bool) (D : S → A → Disposition) : Prop :=
  ∃ s a e sStar,
    adm s a = true ∧ D s a = .allow ∧ envLTS.Tr s e sStar ∧ adm sStar a = false

/-- Characterization of `CoupledNonTrivial`. -/
theorem coupledNonTrivial_iff {S : Type u} {A : Type v} {E : Type w}
    {envLTS : Cslib.LTS S E} {adm : S → A → Bool} {D : S → A → Disposition} :
    CoupledNonTrivial envLTS adm D ↔
      ∃ s a e sStar,
        adm s a = true ∧ D s a = .allow ∧ envLTS.Tr s e sStar ∧ adm sStar a = false := Iff.rfl

/-- Coupled non-triviality implies literal non-triviality. -/
theorem CoupledNonTrivial.toLiteral {S : Type u} {A : Type v} {E : Type w}
    {envLTS : Cslib.LTS S E} {adm : S → A → Bool} {D : S → A → Disposition}
    (h : CoupledNonTrivial envLTS adm D) :
    LiteralNonTrivial envLTS adm D := by
  rcases h with ⟨s, a, e, sStar, hadm, hallow, htr, hnot⟩
  exact ⟨⟨s, a, hadm, hallow⟩, ⟨s, a, e, sStar, htr, hnot⟩⟩

end Papers.arxiv_2604_17511
