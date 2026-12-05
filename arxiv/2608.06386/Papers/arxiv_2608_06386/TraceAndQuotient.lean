module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Carr, "Endpoint Sufficiency
   Behavioral Quotients", arXiv:2608.06386, https://arxiv.org/abs/2608.06386. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_06386/README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2608_06386.Defs

import Mathlib.Tactic.TFAE

/-!
# Trace Sufficiency, Exact Quotient Criterion, and Strictness of the Hierarchy

Formalization of Sections 4, 5, and 6 of *When Is Forgetting Provenance Lawful? Endpoint
Sufficiency and Behavioral Quotients of Generative Systems* (`arXiv:2608.06386`).

## Main definitions

- `LawfulGenerativeSystem.canonicalTraceRefinement`: `E^{tr}_U = ≡_U ∩ ≡_tr` (Definition 4.2).
- `LawfulGenerativeSystem.IsStrongBisimulation`: strong bisimulation via
  `Cslib.LTS.IsHomBisimulation` (Definition 5.1).
- `LawfulGenerativeSystem.quotientLTS`, `LawfulGenerativeSystem.endpointQuotientLTS`:
  the quotient transition system `T / E` and canonical endpoint quotient `T / ≡_U` (Definition 5.3).
- `enabledNotTraceSystem` and `traceNotQuotientSystem`: separating systems for Examples 6.1 and 6.2.

## Main results

- `LawfulGenerativeSystem.isTraceSufficient_iff_le_traceEquiv`: Trace criterion (Proposition 4.1).
- `LawfulGenerativeSystem.canonicalTraceRefinement_isGreatest`: Coarsest endpoint-respecting
  trace-safe refinement (Proposition 4.3).
- `LawfulGenerativeSystem.exact_quotient_criterion_tfae`: Exact quotient criterion (Theorem 5.2).
- `LawfulGenerativeSystem.endpointQuotient_traces_eq`: Exact trace preservation by a
  quotient-sufficient endpoint (Corollary 5.4).
- `LawfulGenerativeSystem.sufficiency_hierarchy`: Strict hierarchy of implications (Corollary 5.5).
- `exists_enabledSufficient_not_traceSufficient` and
  `exists_traceSufficient_not_quotientSufficient`: strictness separations (Examples 6.1 and 6.2).
-/

public section

namespace Papers.arxiv_2608_06386

universe u v w

namespace LawfulGenerativeSystem

variable {State : Type u} {Label : Type v} {Endpoint : Type w}
variable (T : LawfulGenerativeSystem State Label Endpoint)

/-! ## Section 4: Trace Sufficiency and Its Canonical Repair -/

/-- Proposition 4.1 (Trace criterion) of `arXiv:2608.06386`: the endpoint projection is
trace-sufficient iff endpoint equivalence is contained in finite-trace equivalence (`≡_U ⊆ ≡_tr`).
-/
theorem isTraceSufficient_iff_le_traceEquiv :
    T.IsTraceSufficient ↔ T.endpointEquiv ≤ T.traceEquiv := by
  rw [T.isTraceSufficient_iff, Setoid.le_def]
  exact ⟨fun h _ _ hst ↦ T.traceEquiv_iff.mpr (h hst),
    fun h _ _ hst ↦ T.traceEquiv_iff.mp (h hst)⟩

/-- Definition 4.2 (Canonical trace-safe refinement) of `arXiv:2608.06386`:
`E^{tr}_U = ≡_U ∩ ≡_tr`. -/
def canonicalTraceRefinement : Setoid State :=
  T.endpointEquiv ⊓ T.traceEquiv

/-- Two occurrences are related by `E^{tr}_U` iff they are both endpoint-equivalent and
finite-trace equivalent. -/
theorem canonicalTraceRefinement_iff {s t : State} :
    T.canonicalTraceRefinement s t ↔
      T.endpointEquiv s t ∧ T.lts.traces s = T.lts.traces t := by
  change (T.endpointEquiv ⊓ T.traceEquiv) s t ↔ _
  rw [Setoid.inf_iff_and, T.traceEquiv_iff]

/-- Proposition 4.3 (Coarsest endpoint-respecting trace-safe refinement) of `arXiv:2608.06386`:
`E^{tr}_U` is the greatest equivalence relation `R` refining `≡_U` that preserves finite trace
languages. -/
theorem canonicalTraceRefinement_isGreatest :
    IsGreatest
      {R : Setoid State |
        R ≤ T.endpointEquiv ∧ ∀ ⦃s t : State⦄, R s t → T.lts.traces s = T.lts.traces t}
      T.canonicalTraceRefinement := by
  refine ⟨⟨inf_le_left, fun s t h ↦ (T.canonicalTraceRefinement_iff.mp h).2⟩, ?_⟩
  rintro R ⟨hR_ep, hR_tr⟩ s t hst
  exact T.canonicalTraceRefinement_iff.mpr ⟨hR_ep hst, hR_tr hst⟩

/-! ## Section 5: The Exact Quotient Criterion -/

/-- Definition 5.1 (Strong bisimulation) of `arXiv:2608.06386`, reusing
`Cslib.LTS.IsHomBisimulation` directly. -/
abbrev IsStrongBisimulation (R : State → State → Prop) : Prop :=
  Cslib.LTS.IsHomBisimulation T.lts R

/-- For any equivalence relation `E` on `State`, representative-independence of successor
`E`-classes `Post_{E,a}` is equivalent to `E` being a strong bisimulation. -/
theorem postClasses_eq_iff_isStrongBisimulation (E : Setoid State) :
    (∀ ⦃s t : State⦄, E s t → ∀ a : Label, T.postClasses E a s = T.postClasses E a t) ↔
      T.IsStrongBisimulation E := by
  constructor
  · intro hpost s t hst a
    constructor
    · intro s' hs'
      have hmem : Quotient.mk E s' ∈ T.postClasses E a t := by
        rw [← hpost hst a]
        exact T.mk_mem_postClasses_of_tr hs'
      obtain ⟨t', ht', hqt⟩ := T.mem_postClasses_iff.mp hmem
      exact ⟨t', ht', Quotient.exact hqt.symm⟩
    · intro t' ht'
      have hmem : Quotient.mk E t' ∈ T.postClasses E a s := by
        rw [hpost hst a]
        exact T.mk_mem_postClasses_of_tr ht'
      obtain ⟨s', hs', hqs⟩ := T.mem_postClasses_iff.mp hmem
      exact ⟨s', hs', Quotient.exact hqs⟩
  · intro hbisim s t hst a
    ext B
    constructor
    · intro hB
      obtain ⟨s', hs', rfl⟩ := T.mem_postClasses_iff.mp hB
      obtain ⟨t', ht', hs't'⟩ := (hbisim hst a).1 s' hs'
      exact T.mem_postClasses_iff.mpr ⟨t', ht', Quotient.sound (E.symm' hs't')⟩
    · intro hB
      obtain ⟨t', ht', rfl⟩ := T.mem_postClasses_iff.mp hB
      obtain ⟨s', hs', hs't'⟩ := (hbisim hst a).2 t' ht'
      exact T.mem_postClasses_iff.mpr ⟨s', hs', Quotient.sound hs't'⟩

/-- Theorem 5.2 (Exact quotient criterion) of `arXiv:2608.06386`: for endpoint equivalence `≡_U`,
(i) quotient sufficiency, (ii) `≡_U` being a strong bisimulation equivalence, and
(iii) representative-independence of successor endpoint-class sets on every class `A ∈ S / ≡_U`
are all equivalent. -/
theorem exact_quotient_criterion_tfae :
    [T.IsQuotientSufficient,
      T.IsStrongBisimulation T.endpointEquiv,
      ∀ (A : Quotient T.endpointEquiv) (a : Label) (s₁ s₂ : State),
        Quotient.mk T.endpointEquiv s₁ = A →
        Quotient.mk T.endpointEquiv s₂ = A →
        {B : Quotient T.endpointEquiv |
          ∃ t : State, Quotient.mk T.endpointEquiv t = B ∧ T.lts.Tr s₁ a t} =
        {B : Quotient T.endpointEquiv |
          ∃ t : State, Quotient.mk T.endpointEquiv t = B ∧ T.lts.Tr s₂ a t}].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [T.isQuotientSufficient_iff]
    exact T.postClasses_eq_iff_isStrongBisimulation T.endpointEquiv
  tfae_have 1 ↔ 3 := by
    rw [T.isQuotientSufficient_iff]
    constructor
    · intro hq A a s₁ s₂ hs₁ hs₂
      have h12 : T.endpointEquiv s₁ s₂ := Quotient.exact (hs₁.trans hs₂.symm)
      ext B
      have hmem := Set.ext_iff.mp (hq h12 a) B
      simpa only [T.mem_postClasses_iff, Set.mem_ofPred_eq, and_comm] using hmem
    · intro hrep s₁ s₂ h12 a
      ext B
      have hset := hrep (Quotient.mk T.endpointEquiv s₁) a s₁ s₂ rfl
        (Quotient.sound (T.endpointEquiv.symm' h12))
      have hmem := Set.ext_iff.mp hset B
      simpa only [T.mem_postClasses_iff, Set.mem_ofPred_eq, and_comm] using hmem
  tfae_finish

/-- Equivalence between quotient sufficiency and `≡_U` being a strong bisimulation
(Theorem 5.2(i) ↔ (ii)). -/
theorem isQuotientSufficient_iff_isStrongBisimulation :
    T.IsQuotientSufficient ↔ T.IsStrongBisimulation T.endpointEquiv :=
  T.exact_quotient_criterion_tfae.out 1 2

/-- The quotient labeled transition system `T / E = (S / E, Σ, ⟶_E)` for any equivalence relation
`E` on `State`, where `A ⟶_E[a] B` iff some `s ∈ A` transitions to some `t ∈ B` under `a`. -/
def quotientLTS (E : Setoid State) : Cslib.LTS (Quotient E) Label where
  Tr A a B := ∃ s t : State, Quotient.mk E s = A ∧ Quotient.mk E t = B ∧ T.lts.Tr s a t

/-- Transition characterization for `quotientLTS`. -/
theorem quotientLTS_tr_iff {E : Setoid State} {A B : Quotient E} {a : Label} :
    (T.quotientLTS E).Tr A a B ↔
      ∃ s t : State, Quotient.mk E s = A ∧ Quotient.mk E t = B ∧ T.lts.Tr s a t :=
  Iff.rfl

/-- The canonical projection `s ↦ [s]_E` preserves labeled transitions into `T / E`. -/
theorem quotientMk_isSimulationMap (E : Setoid State) :
    Cslib.LTS.IsSimulationMap T.lts (T.quotientLTS E) (Quotient.mk E) :=
  fun s _ t htr ↦ ⟨s, t, rfl, rfl, htr⟩

/-- When `E` is a strong bisimulation equivalence, a quotient transition `A ⟶_E[a] B` holds iff
every representative `s ∈ A` has an `a`-successor in `B`. -/
theorem quotientLTS_tr_iff_forall_rep {E : Setoid State} (hE : T.IsStrongBisimulation E)
    {A B : Quotient E} {a : Label} :
    (T.quotientLTS E).Tr A a B ↔
      ∀ s : State, Quotient.mk E s = A → ∃ t : State, Quotient.mk E t = B ∧ T.lts.Tr s a t := by
  constructor
  · rintro ⟨s₀, t₀, hs₀, ht₀, htr₀⟩ s hs
    have hs₀s : E s₀ s := Quotient.exact (hs₀.trans hs.symm)
    obtain ⟨t, htr, ht₀t⟩ := (hE hs₀s a).1 t₀ htr₀
    exact ⟨t, (Quotient.sound ht₀t).symm.trans ht₀, htr⟩
  · intro hall
    obtain ⟨s, hs⟩ := Quotient.exists_rep A
    obtain ⟨t, ht, htr⟩ := hall s hs
    exact ⟨s, t, hs, ht, htr⟩

/-- When `E` is a strong bisimulation equivalence, the graph of the quotient projection
`s ↦ [s]_E` is a strong bisimulation between `T` and `T / E`. -/
theorem quotientMk_graph_isBisimulation {E : Setoid State} (hE : T.IsStrongBisimulation E) :
    Cslib.LTS.IsBisimulation T.lts (T.quotientLTS E) (fun s A ↦ Quotient.mk E s = A) := by
  intro s A hA a
  constructor
  · intro s' hs'
    exact ⟨Quotient.mk E s', ⟨s, s', hA, rfl, hs'⟩, rfl⟩
  · intro B hAB
    obtain ⟨t, ht, htr⟩ := (T.quotientLTS_tr_iff_forall_rep hE).mp hAB s hA
    exact ⟨t, htr, ht⟩

/-- When `E` is a strong bisimulation equivalence, every occurrence has the same finite trace
language as its equivalence class in `T / E`. -/
theorem quotientLTS_traces_eq {E : Setoid State} (hE : T.IsStrongBisimulation E) (s : State) :
    T.lts.traces s = (T.quotientLTS E).traces (Quotient.mk E s) :=
  (T.quotientMk_graph_isBisimulation hE).traceEq rfl

/-- Definition 5.3 (Canonical endpoint quotient) of `arXiv:2608.06386`: the endpoint quotient
transition system `T / ≡_U = (S / ≡_U, Σ, ⟶_{≡_U})`. -/
def endpointQuotientLTS : Cslib.LTS (Quotient T.endpointEquiv) Label :=
  T.quotientLTS T.endpointEquiv

/-- Under quotient sufficiency, a transition `A ⟶_{≡_U}[a] B` in `T / ≡_U` holds iff every
representative `s ∈ A` has an `a`-successor in `B` (Definition 5.3 of `arXiv:2608.06386`). -/
theorem endpointQuotientLTS_tr_iff_forall_rep (hq : T.IsQuotientSufficient)
    {A B : Quotient T.endpointEquiv} {a : Label} :
    T.endpointQuotientLTS.Tr A a B ↔
      ∀ s : State, Quotient.mk T.endpointEquiv s = A →
        ∃ t : State, Quotient.mk T.endpointEquiv t = B ∧ T.lts.Tr s a t :=
  T.quotientLTS_tr_iff_forall_rep (T.isQuotientSufficient_iff_isStrongBisimulation.mp hq)

/-- Corollary 5.4 (Exact trace preservation by a quotient-sufficient endpoint) of
`arXiv:2608.06386`: if `U` is quotient-sufficient, then `Tr_T(s) = Tr_{T/≡_U}([s]_{≡_U})` for
every `s ∈ S`. -/
theorem endpointQuotient_traces_eq (hq : T.IsQuotientSufficient) (s : State) :
    T.lts.traces s = T.endpointQuotientLTS.traces (Quotient.mk T.endpointEquiv s) :=
  T.quotientLTS_traces_eq (T.isQuotientSufficient_iff_isStrongBisimulation.mp hq) s

/-- Second part of Corollary 5.4 and first implication of Corollary 5.5 of `arXiv:2608.06386`:
quotient sufficiency implies trace sufficiency. -/
theorem isTraceSufficient_of_isQuotientSufficient (hq : T.IsQuotientSufficient) :
    T.IsTraceSufficient := by
  rw [T.isTraceSufficient_iff]
  intro s t hst
  rw [T.endpointQuotient_traces_eq hq s, T.endpointQuotient_traces_eq hq t, Quotient.sound hst]

/-- Second implication of Corollary 5.5 of `arXiv:2608.06386`: trace sufficiency implies
enabled sufficiency. -/
theorem isEnabledSufficient_of_isTraceSufficient (htr : T.IsTraceSufficient) :
    T.IsEnabledSufficient := by
  rw [T.isEnabledSufficient_iff]
  intro s t hst
  ext a
  rw [T.mem_enabledSet_iff_mem_traces_singleton, T.mem_enabledSet_iff_mem_traces_singleton,
    T.isTraceSufficient_iff.mp htr hst]

/-- Corollary 5.5 (Hierarchy) of `arXiv:2608.06386`: for every lawful generative transition
system, quotient sufficiency implies trace sufficiency, and trace sufficiency implies enabled
sufficiency. -/
theorem sufficiency_hierarchy :
    (T.IsQuotientSufficient → T.IsTraceSufficient) ∧
      (T.IsTraceSufficient → T.IsEnabledSufficient) :=
  ⟨T.isTraceSufficient_of_isQuotientSufficient, T.isEnabledSufficient_of_isTraceSufficient⟩

end LawfulGenerativeSystem

/-! ## Section 6: The Implications Are Strict -/

/-- States for Example 6.1 (enabled-sufficient but not trace-sufficient). -/
inductive EnabledNotTraceState : Type
  /-- First state in the nontrivial endpoint class `{x, y}`. -/
  | x
  /-- Second state in the nontrivial endpoint class `{x, y}`. -/
  | y
  /-- `a`-successor of `x` with an outgoing `b`-transition. -/
  | p
  /-- Terminal `a`-successor of `y`. -/
  | q
  /-- Terminal `b`-successor of `p`. -/
  | r
  deriving DecidableEq

/-- Labels for Example 6.1. -/
inductive EnabledNotTraceLabel : Type
  /-- First label `a`. -/
  | a
  /-- Second label `b`. -/
  | b
  deriving DecidableEq

/-- Visible endpoints for Example 6.1: `{x, y}` share endpoint `xy`; `p`, `q`, `r` have distinct
endpoints. -/
inductive EnabledNotTraceEndpoint : Type
  /-- Shared visible endpoint of `x` and `y`. -/
  | xy
  /-- Distinct visible endpoint of `p`. -/
  | ep
  /-- Distinct visible endpoint of `q`. -/
  | eq
  /-- Distinct visible endpoint of `r`. -/
  | er
  deriving DecidableEq

/-- Transition relation for Example 6.1: `x ⟶[a] p`, `y ⟶[a] q`, `p ⟶[b] r`. -/
inductive EnabledNotTraceTr :
    EnabledNotTraceState → EnabledNotTraceLabel → EnabledNotTraceState → Prop
  /-- Transition `x ⟶[a] p`. -/
  | x_a_p : EnabledNotTraceTr .x .a .p
  /-- Transition `y ⟶[a] q`. -/
  | y_a_q : EnabledNotTraceTr .y .a .q
  /-- Transition `p ⟶[b] r`. -/
  | p_b_r : EnabledNotTraceTr .p .b .r

/-- The lawful generative transition system of Example 6.1 of `arXiv:2608.06386`. -/
def enabledNotTraceSystem :
    LawfulGenerativeSystem EnabledNotTraceState EnabledNotTraceLabel EnabledNotTraceEndpoint where
  lts := ⟨EnabledNotTraceTr⟩
  endpointProj
    | .x => .xy
    | .y => .xy
    | .p => .ep
    | .q => .eq
    | .r => .er
  endpointIso := ⊥

/-- In Example 6.1, `En(x) = {a}`. -/
theorem enabledNotTraceSystem_enabledSet_x :
    enabledNotTraceSystem.enabledSet .x = {.a} := by
  ext l
  rw [enabledNotTraceSystem.mem_enabledSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, htr⟩
    cases htr
    rfl
  · rintro rfl
    exact ⟨.p, .x_a_p⟩

/-- In Example 6.1, `En(y) = {a}`. -/
theorem enabledNotTraceSystem_enabledSet_y :
    enabledNotTraceSystem.enabledSet .y = {.a} := by
  ext l
  rw [enabledNotTraceSystem.mem_enabledSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, htr⟩
    cases htr
    rfl
  · rintro rfl
    exact ⟨.q, .y_a_q⟩

/-- In Example 6.1, `[a, b] ∈ Tr(x)`. -/
theorem enabledNotTraceSystem_ab_mem_traces_x :
    [.a, .b] ∈ enabledNotTraceSystem.lts.traces .x :=
  ⟨.r, Cslib.LTS.MTr.stepL .x_a_p (Cslib.LTS.MTr.single _ .p_b_r)⟩

/-- In Example 6.1, `[a, b] ∉ Tr(y)`. -/
theorem enabledNotTraceSystem_ab_notMem_traces_y :
    [.a, .b] ∉ enabledNotTraceSystem.lts.traces .y := by
  rintro ⟨t, hmtr⟩
  cases hmtr with
  | stepL htr₁ hmtr₁ =>
    cases htr₁
    cases hmtr₁ with
    | stepL htr₂ _ => cases htr₂

/-- Example 6.1 (enabled sufficiency holds): `enabledNotTraceSystem` is enabled-sufficient. -/
theorem enabledNotTraceSystem_isEnabledSufficient :
    enabledNotTraceSystem.IsEnabledSufficient := by
  rw [enabledNotTraceSystem.isEnabledSufficient_iff]
  intro s t hst
  have heq : enabledNotTraceSystem.endpointProj s = enabledNotTraceSystem.endpointProj t :=
    enabledNotTraceSystem.endpointEquiv_iff.mp hst
  cases s <;> cases t <;> simp only [enabledNotTraceSystem] at heq
  · rfl
  · exact enabledNotTraceSystem_enabledSet_x.trans enabledNotTraceSystem_enabledSet_y.symm
  · cases heq
  · cases heq
  · cases heq
  · exact enabledNotTraceSystem_enabledSet_y.trans enabledNotTraceSystem_enabledSet_x.symm
  · rfl
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · rfl
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · rfl
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · rfl

/-- Example 6.1 (trace sufficiency fails): `enabledNotTraceSystem` is not trace-sufficient. -/
theorem enabledNotTraceSystem_not_isTraceSufficient :
    ¬ enabledNotTraceSystem.IsTraceSufficient := by
  intro htr
  have hxy : enabledNotTraceSystem.endpointEquiv .x .y :=
    enabledNotTraceSystem.endpointEquiv_iff.mpr rfl
  have hmem : [.a, .b] ∈ enabledNotTraceSystem.lts.traces .y :=
    (enabledNotTraceSystem.isTraceSufficient_iff.mp htr hxy) ▸
      enabledNotTraceSystem_ab_mem_traces_x
  exact enabledNotTraceSystem_ab_notMem_traces_y hmem

/-- Example 6.1 of `arXiv:2608.06386`: enabled sufficiency does not imply trace sufficiency. -/
theorem exists_enabledSufficient_not_traceSufficient :
    ∃ (State Label Endpoint : Type) (T : LawfulGenerativeSystem State Label Endpoint),
      T.IsEnabledSufficient ∧ ¬ T.IsTraceSufficient :=
  ⟨EnabledNotTraceState, EnabledNotTraceLabel, EnabledNotTraceEndpoint, enabledNotTraceSystem,
    enabledNotTraceSystem_isEnabledSufficient, enabledNotTraceSystem_not_isTraceSufficient⟩

/-- States for Example 6.2 (trace-sufficient but not quotient-sufficient). -/
inductive TraceNotQuotientState : Type
  /-- First state in the nontrivial endpoint class `{x, y}`. -/
  | x
  /-- Second state in the nontrivial endpoint class `{x, y}`. -/
  | y
  /-- Terminal `a`-successor of `x` with endpoint `ep`. -/
  | p
  /-- Terminal `a`-successor of `y` with endpoint `eq`. -/
  | q
  deriving DecidableEq

/-- Label alphabet `{a}` for Example 6.2. -/
inductive TraceNotQuotientLabel : Type
  /-- Sole rule label `a`. -/
  | a
  deriving DecidableEq

/-- Visible endpoints for Example 6.2: `{x, y}` share endpoint `xy`; `p` and `q` have distinct
visible endpoints `ep` and `eq`. -/
inductive TraceNotQuotientEndpoint : Type
  /-- Shared visible endpoint of `x` and `y`. -/
  | xy
  /-- Distinct visible endpoint of `p`. -/
  | ep
  /-- Distinct visible endpoint of `q`. -/
  | eq
  deriving DecidableEq

/-- Transition relation for Example 6.2: `x ⟶[a] p` and `y ⟶[a] q`. -/
inductive TraceNotQuotientTr :
    TraceNotQuotientState → TraceNotQuotientLabel → TraceNotQuotientState → Prop
  /-- Transition `x ⟶[a] p`. -/
  | x_a_p : TraceNotQuotientTr .x .a .p
  /-- Transition `y ⟶[a] q`. -/
  | y_a_q : TraceNotQuotientTr .y .a .q

/-- The lawful generative transition system of Example 6.2 of `arXiv:2608.06386`. -/
def traceNotQuotientSystem :
    LawfulGenerativeSystem TraceNotQuotientState TraceNotQuotientLabel
      TraceNotQuotientEndpoint where
  lts := ⟨TraceNotQuotientTr⟩
  endpointProj
    | .x => .xy
    | .y => .xy
    | .p => .ep
    | .q => .eq
  endpointIso := ⊥

/-- In Example 6.2, `Tr(x) = {[], [a]}`. -/
theorem traceNotQuotientSystem_traces_x :
    traceNotQuotientSystem.lts.traces .x = {[], [.a]} := by
  ext w
  constructor
  · rintro ⟨t, hmtr⟩
    cases hmtr with
    | refl => exact Set.mem_insert _ _
    | stepL htr₁ hmtr₁ =>
      cases htr₁
      cases hmtr₁ with
      | refl => exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      | stepL htr₂ _ => cases htr₂
  · rintro (rfl | rfl)
    · exact ⟨.x, .refl⟩
    · exact ⟨.p, Cslib.LTS.MTr.single _ .x_a_p⟩

/-- In Example 6.2, `Tr(y) = {[], [a]}`. -/
theorem traceNotQuotientSystem_traces_y :
    traceNotQuotientSystem.lts.traces .y = {[], [.a]} := by
  ext w
  constructor
  · rintro ⟨t, hmtr⟩
    cases hmtr with
    | refl => exact Set.mem_insert _ _
    | stepL htr₁ hmtr₁ =>
      cases htr₁
      cases hmtr₁ with
      | refl => exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      | stepL htr₂ _ => cases htr₂
  · rintro (rfl | rfl)
    · exact ⟨.y, .refl⟩
    · exact ⟨.q, Cslib.LTS.MTr.single _ .y_a_q⟩

/-- Example 6.2 (trace sufficiency holds): `traceNotQuotientSystem` is trace-sufficient. -/
theorem traceNotQuotientSystem_isTraceSufficient :
    traceNotQuotientSystem.IsTraceSufficient := by
  rw [traceNotQuotientSystem.isTraceSufficient_iff]
  intro s t hst
  have heq : traceNotQuotientSystem.endpointProj s = traceNotQuotientSystem.endpointProj t :=
    traceNotQuotientSystem.endpointEquiv_iff.mp hst
  cases s <;> cases t <;> simp only [traceNotQuotientSystem] at heq
  · rfl
  · exact traceNotQuotientSystem_traces_x.trans traceNotQuotientSystem_traces_y.symm
  · cases heq
  · cases heq
  · exact traceNotQuotientSystem_traces_y.trans traceNotQuotientSystem_traces_x.symm
  · rfl
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · rfl
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · rfl

/-- In Example 6.2, `Post_{≡_U,a}(x) = {[p]}`. -/
theorem traceNotQuotientSystem_postClasses_x :
    traceNotQuotientSystem.postClasses traceNotQuotientSystem.endpointEquiv .a .x =
      {Quotient.mk traceNotQuotientSystem.endpointEquiv .p} := by
  ext B
  rw [traceNotQuotientSystem.mem_postClasses_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, htr, rfl⟩
    cases htr
    rfl
  · rintro rfl
    exact ⟨.p, .x_a_p, rfl⟩

/-- In Example 6.2, `Post_{≡_U,a}(y) = {[q]}`. -/
theorem traceNotQuotientSystem_postClasses_y :
    traceNotQuotientSystem.postClasses traceNotQuotientSystem.endpointEquiv .a .y =
      {Quotient.mk traceNotQuotientSystem.endpointEquiv .q} := by
  ext B
  rw [traceNotQuotientSystem.mem_postClasses_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, htr, rfl⟩
    cases htr
    rfl
  · rintro rfl
    exact ⟨.q, .y_a_q, rfl⟩

/-- Example 6.2 (quotient sufficiency fails): `traceNotQuotientSystem` is not quotient-sufficient.
-/
theorem traceNotQuotientSystem_not_isQuotientSufficient :
    ¬ traceNotQuotientSystem.IsQuotientSufficient := by
  intro hq
  have hxy : traceNotQuotientSystem.endpointEquiv .x .y :=
    traceNotQuotientSystem.endpointEquiv_iff.mpr rfl
  have hpost := traceNotQuotientSystem.isQuotientSufficient_iff.mp hq hxy .a
  rw [traceNotQuotientSystem_postClasses_x, traceNotQuotientSystem_postClasses_y] at hpost
  have hpq : Quotient.mk traceNotQuotientSystem.endpointEquiv .p =
      Quotient.mk traceNotQuotientSystem.endpointEquiv .q := by
    have hmem : Quotient.mk traceNotQuotientSystem.endpointEquiv .p ∈
        ({Quotient.mk traceNotQuotientSystem.endpointEquiv .q} : Set _) := by
      rw [← hpost]
      exact Set.mem_singleton _
    exact Set.mem_singleton_iff.mp hmem
  have hep : traceNotQuotientSystem.endpointProj .p = traceNotQuotientSystem.endpointProj .q :=
    traceNotQuotientSystem.endpointEquiv_iff.mp (Quotient.exact hpq)
  cases hep

/-- Example 6.2 of `arXiv:2608.06386`: trace sufficiency does not imply quotient sufficiency. -/
theorem exists_traceSufficient_not_quotientSufficient :
    ∃ (State Label Endpoint : Type) (T : LawfulGenerativeSystem State Label Endpoint),
      T.IsTraceSufficient ∧ ¬ T.IsQuotientSufficient :=
  ⟨TraceNotQuotientState, TraceNotQuotientLabel, TraceNotQuotientEndpoint, traceNotQuotientSystem,
    traceNotQuotientSystem_isTraceSufficient, traceNotQuotientSystem_not_isQuotientSufficient⟩

end Papers.arxiv_2608_06386
