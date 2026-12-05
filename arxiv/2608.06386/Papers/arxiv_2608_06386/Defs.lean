module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Carr, "Endpoint Sufficiency
   Behavioral Quotients", arXiv:2608.06386, https://arxiv.org/abs/2608.06386. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_06386/README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.TraceEq
public import Mathlib.Order.Setoid.Basic

/-!
# Lawful Generative Transition Systems and Levels of Endpoint Sufficiency

Core definitions for the formalization of *When Is Forgetting Provenance Lawful? Endpoint
Sufficiency and Behavioral Quotients of Generative Systems* (`arXiv:2608.06386`, Sections 2–3).

## Main definitions

- `LawfulGenerativeSystem`: a lawful generative transition system
  `T = (S, Σ, ⟶, U, X, ≅_X)` built directly over `Cslib.LTS` and `Setoid` (Definition 2.1).
- `LawfulGenerativeSystem.endpointEquiv`: endpoint equivalence `s ≡_U t ↔ U(s) ≅_X U(t)`
  (Definition 2.4).
- `LawfulGenerativeSystem.enabledSet`: immediately enabled rule labels `En(s)` (Definition 2.5).
- `LawfulGenerativeSystem.traceEquiv`: finite-trace equivalence `≡_tr` reusing
  `Cslib.LTS.HomTraceEq` (Definition 2.5).
- `LawfulGenerativeSystem.postClasses`: successor `E`-equivalence classes `Post_{E,a}(s)`
  (Section 3).
- `LawfulGenerativeSystem.IsEnabledSufficient`, `LawfulGenerativeSystem.IsTraceSufficient`,
  `LawfulGenerativeSystem.IsQuotientSufficient`: the three levels of endpoint sufficiency
  (Definitions 3.1, 3.2, and 3.3).
-/

public section

namespace Papers.arxiv_2608_06386

universe u v w

/-- A lawful generative transition system `T = (S, Σ, ⟶, U, X, ≅_X)` (Definition 2.1 of
`arXiv:2608.06386`): a labeled transition system `lts` on provenance-decorated occurrences `State`
with rule labels `Label`, together with an endpoint projection `endpointProj` into visible objects
`Endpoint` equipped with a visible endpoint isomorphism equivalence relation `endpointIso`. -/
@[ext]
structure LawfulGenerativeSystem (State : Type u) (Label : Type v) (Endpoint : Type w) where
  /-- The lawful labeled transition relation `⟶ ⊆ S × Σ × S`. -/
  lts : Cslib.LTS State Label
  /-- The endpoint projection `U : S → X` from occurrences to visible objects. -/
  endpointProj : State → Endpoint
  /-- The equivalence relation `≅_X` representing visible endpoint isomorphism. -/
  endpointIso : Setoid Endpoint

namespace LawfulGenerativeSystem

variable {State : Type u} {Label : Type v} {Endpoint : Type w}
variable (T : LawfulGenerativeSystem State Label Endpoint)

/-- Endpoint equivalence `≡_U` induced by `endpointProj` and `endpointIso` (Definition 2.4 of
`arXiv:2608.06386`): `s ≡_U t` iff `U(s) ≅_X U(t)`. -/
def endpointEquiv : Setoid State :=
  Setoid.comap T.endpointProj T.endpointIso

/-- Endpoint equivalence relates two occurrences iff their visible endpoints are isomorphic. -/
theorem endpointEquiv_iff {s t : State} :
    T.endpointEquiv s t ↔ T.endpointIso (T.endpointProj s) (T.endpointProj t) :=
  Iff.rfl

/-- The enabled label set `En(s) = {a ∈ Σ | ∃ t ∈ S, s ⟶[a] t}` of an occurrence `s`
(Definition 2.5 of `arXiv:2608.06386`). -/
def enabledSet (s : State) : Set Label :=
  {a : Label | ∃ t : State, T.lts.Tr s a t}

/-- Membership characterization for the enabled label set `En(s)`. -/
theorem mem_enabledSet_iff {s : State} {a : Label} :
    a ∈ T.enabledSet s ↔ ∃ t : State, T.lts.Tr s a t :=
  Iff.rfl

/-- A label `a` is enabled at `s` iff the one-letter word `[a]` belongs to `Tr(s)`. -/
theorem mem_enabledSet_iff_mem_traces_singleton {s : State} {a : Label} :
    a ∈ T.enabledSet s ↔ [a] ∈ T.lts.traces s :=
  (Cslib.LTS.mem_traces_singleton_iff (lts := T.lts) a).symm

/-- Finite-trace equivalence `≡_tr` as a `Setoid` on `State`, built directly from
`Cslib.LTS.HomTraceEq` (Definition 2.5 of `arXiv:2608.06386`). -/
def traceEquiv : Setoid State where
  r := Cslib.LTS.HomTraceEq T.lts
  iseqv := Cslib.LTS.HomTraceEq.eqv

/-- Two occurrences are finite-trace equivalent iff their finite trace languages coincide. -/
theorem traceEquiv_iff {s t : State} :
    T.traceEquiv s t ↔ T.lts.traces s = T.lts.traces t :=
  Iff.rfl

/-- The set `Post_{E,a}(s) = {[t]_E | s ⟶[a] t}` of successor `E`-classes available from `s`
under label `a` (Section 3 of `arXiv:2608.06386`). -/
def postClasses (E : Setoid State) (a : Label) (s : State) : Set (Quotient E) :=
  Quotient.mk E '' T.lts.image s a

/-- Membership characterization for `Post_{E,a}(s)`. -/
theorem mem_postClasses_iff {E : Setoid State} {a : Label} {s : State} {B : Quotient E} :
    B ∈ T.postClasses E a s ↔ ∃ t : State, T.lts.Tr s a t ∧ Quotient.mk E t = B :=
  Iff.rfl

/-- Every `a`-successor `t` of `s` contributes its equivalence class `[t]_E` to `Post_{E,a}(s)`. -/
theorem mk_mem_postClasses_of_tr {E : Setoid State} {a : Label} {s t : State}
    (htr : T.lts.Tr s a t) : Quotient.mk E t ∈ T.postClasses E a s :=
  ⟨t, htr, rfl⟩

/-- Enabled sufficiency (Definition 3.1 of `arXiv:2608.06386`): endpoint-equivalent occurrences
have identical sets of immediately enabled labels. -/
def IsEnabledSufficient : Prop :=
  ∀ ⦃s t : State⦄, T.endpointEquiv s t → T.enabledSet s = T.enabledSet t

/-- Characterization of enabled sufficiency. -/
theorem isEnabledSufficient_iff :
    T.IsEnabledSufficient ↔ ∀ ⦃s t : State⦄, T.endpointEquiv s t →
      T.enabledSet s = T.enabledSet t :=
  Iff.rfl

/-- Trace sufficiency (Definition 3.2 of `arXiv:2608.06386`): endpoint-equivalent occurrences
have identical finite trace languages. -/
def IsTraceSufficient : Prop :=
  ∀ ⦃s t : State⦄, T.endpointEquiv s t → T.lts.traces s = T.lts.traces t

/-- Characterization of trace sufficiency. -/
theorem isTraceSufficient_iff :
    T.IsTraceSufficient ↔ ∀ ⦃s t : State⦄, T.endpointEquiv s t →
      T.lts.traces s = T.lts.traces t :=
  Iff.rfl

/-- Quotient sufficiency (Definition 3.3 of `arXiv:2608.06386`): endpoint-equivalent occurrences
induce the same set of successor endpoint classes under every label. -/
def IsQuotientSufficient : Prop :=
  ∀ ⦃s t : State⦄, T.endpointEquiv s t → ∀ a : Label,
    T.postClasses T.endpointEquiv a s = T.postClasses T.endpointEquiv a t

/-- Characterization of quotient sufficiency. -/
theorem isQuotientSufficient_iff :
    T.IsQuotientSufficient ↔ ∀ ⦃s t : State⦄, T.endpointEquiv s t → ∀ a : Label,
      T.postClasses T.endpointEquiv a s = T.postClasses T.endpointEquiv a t :=
  Iff.rfl

end LawfulGenerativeSystem

end Papers.arxiv_2608_06386
