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
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2608_06386.TraceAndQuotient

/-!
# The Greatest Endpoint-Respecting Bisimulation

Formalization of Section 7 (including Subsection 7.1) of *When Is Forgetting Provenance Lawful?
Endpoint Sufficiency and Behavioral Quotients of Generative Systems* (`arXiv:2608.06386`).

## Main definitions

- `LawfulGenerativeSystem.IsEndpointRespectingBisimulation`: strong bisimulation contained in
  endpoint equivalence (Definition 7.1).
- `LawfulGenerativeSystem.greatestEndpointBisimRel`,
  `LawfulGenerativeSystem.greatestEndpointBisim`: the union `≈_U` of all endpoint-respecting
  strong bisimulations, packaged as a `Setoid`.
- `LawfulGenerativeSystem.quotientFactor`: the canonical factor map `q_E : S / E → S / ≈_U`.
- `LawfulGenerativeSystem.endpointBisimStep`: the monotone operator `Φ_U` built directly from
  `Cslib.LTS.bisimulationStep` (Subsection 7.1).

## Main results

- `LawfulGenerativeSystem.canonical_maximal_safe_forgetting`: Canonical maximal safe forgetting
  (Theorem 7.2(i)–(v)).
- `LawfulGenerativeSystem.maximal_lawful_forgetting_universal_property`: Universal property of
  maximal lawful forgetting (Corollary 7.3).
- `LawfulGenerativeSystem.greatestEndpointBisim_le_canonicalTraceRefinement`: Branching
  refinement is trace-safe (Corollary 7.4).
- `LawfulGenerativeSystem.greatestEndpointBisimRel_eq_gfp`: Coinductive characterization
  `≈_U = gfp Φ_U` (Proposition 7.5).
-/

public section

namespace Papers.arxiv_2608_06386

universe u v w

namespace LawfulGenerativeSystem

variable {State : Type u} {Label : Type v} {Endpoint : Type w}
variable (T : LawfulGenerativeSystem State Label Endpoint)

/-- Definition 7.1 (Endpoint-respecting bisimulation) of `arXiv:2608.06386`: a strong bisimulation
`R` contained in endpoint equivalence `≡_U`. -/
def IsEndpointRespectingBisimulation (R : State → State → Prop) : Prop :=
  T.IsStrongBisimulation R ∧ ∀ ⦃s t : State⦄, R s t → T.endpointEquiv s t

/-- Characterization of endpoint-respecting strong bisimulations. -/
theorem isEndpointRespectingBisimulation_iff {R : State → State → Prop} :
    T.IsEndpointRespectingBisimulation R ↔
      T.IsStrongBisimulation R ∧ ∀ ⦃s t : State⦄, R s t → T.endpointEquiv s t :=
  Iff.rfl

/-- The union `≈_U = ⋃_{R ∈ B_U} R` of all endpoint-respecting strong bisimulations
(Section 7 of `arXiv:2608.06386`). -/
def greatestEndpointBisimRel (s t : State) : Prop :=
  ∃ R : State → State → Prop, T.IsEndpointRespectingBisimulation R ∧ R s t

/-- Membership characterization for `≈_U`. -/
theorem greatestEndpointBisimRel_iff {s t : State} :
    T.greatestEndpointBisimRel s t ↔
      ∃ R : State → State → Prop, T.IsEndpointRespectingBisimulation R ∧ R s t :=
  Iff.rfl

/-- Theorem 7.2(i): `≈_U` is a strong bisimulation. -/
theorem greatestEndpointBisimRel_isStrongBisimulation :
    T.IsStrongBisimulation T.greatestEndpointBisimRel := by
  intro s t hst a
  obtain ⟨R, hR, hRst⟩ := T.greatestEndpointBisimRel_iff.mp hst
  have hRb := (T.isEndpointRespectingBisimulation_iff.mp hR).1
  constructor
  · intro s' hs'
    obtain ⟨t', ht', hRs't'⟩ := (hRb hRst a).1 s' hs'
    exact ⟨t', ht', T.greatestEndpointBisimRel_iff.mpr ⟨R, hR, hRs't'⟩⟩
  · intro t' ht'
    obtain ⟨s', hs', hRs't'⟩ := (hRb hRst a).2 t' ht'
    exact ⟨s', hs', T.greatestEndpointBisimRel_iff.mpr ⟨R, hR, hRs't'⟩⟩

/-- Theorem 7.2(iii): `≈_U` is contained in endpoint equivalence `≡_U`. -/
theorem greatestEndpointBisimRel_le_endpointEquiv ⦃s t : State⦄
    (hst : T.greatestEndpointBisimRel s t) : T.endpointEquiv s t := by
  obtain ⟨R, hR, hRst⟩ := T.greatestEndpointBisimRel_iff.mp hst
  exact (T.isEndpointRespectingBisimulation_iff.mp hR).2 hRst

/-- `≈_U` is itself an endpoint-respecting strong bisimulation. -/
theorem greatestEndpointBisimRel_isEndpointRespectingBisimulation :
    T.IsEndpointRespectingBisimulation T.greatestEndpointBisimRel :=
  T.isEndpointRespectingBisimulation_iff.mpr
    ⟨T.greatestEndpointBisimRel_isStrongBisimulation, T.greatestEndpointBisimRel_le_endpointEquiv⟩

/-- The equality relation is an endpoint-respecting strong bisimulation. -/
private theorem eq_isEndpointRespectingBisimulation :
    T.IsEndpointRespectingBisimulation (Eq : State → State → Prop) := by
  refine T.isEndpointRespectingBisimulation_iff.mpr ⟨?_, ?_⟩
  · intro s t hst a
    subst hst
    exact ⟨fun s' hs' ↦ ⟨s', hs', rfl⟩, fun t' ht' ↦ ⟨t', ht', rfl⟩⟩
  · rintro s _ rfl
    exact T.endpointEquiv.refl' s

/-- The inverse of an endpoint-respecting strong bisimulation is endpoint-respecting. -/
private theorem flip_isEndpointRespectingBisimulation {R : State → State → Prop}
    (hR : T.IsEndpointRespectingBisimulation R) :
    T.IsEndpointRespectingBisimulation (flip R) := by
  obtain ⟨hRb, hRep⟩ := T.isEndpointRespectingBisimulation_iff.mp hR
  exact T.isEndpointRespectingBisimulation_iff.mpr
    ⟨hRb.inv, fun _ _ h ↦ T.endpointEquiv.symm' (hRep h)⟩

/-- Relational composition preserves endpoint-respecting strong bisimulations. -/
private theorem comp_isEndpointRespectingBisimulation {R Q : State → State → Prop}
    (hR : T.IsEndpointRespectingBisimulation R) (hQ : T.IsEndpointRespectingBisimulation Q) :
    T.IsEndpointRespectingBisimulation (Relation.Comp R Q) := by
  obtain ⟨hRb, hRep⟩ := T.isEndpointRespectingBisimulation_iff.mp hR
  obtain ⟨hQb, hQep⟩ := T.isEndpointRespectingBisimulation_iff.mp hQ
  refine T.isEndpointRespectingBisimulation_iff.mpr ⟨hRb.comp hQb, ?_⟩
  rintro s u ⟨t, hst, htu⟩
  exact T.endpointEquiv.trans' (hRep hst) (hQep htu)

/-- Theorem 7.2(ii): `≈_U` is an equivalence relation. -/
theorem greatestEndpointBisimRel_equivalence :
    Equivalence T.greatestEndpointBisimRel where
  refl s := T.greatestEndpointBisimRel_iff.mpr ⟨Eq, T.eq_isEndpointRespectingBisimulation, rfl⟩
  symm := by
    intro s t hst
    obtain ⟨R, hR, hRst⟩ := T.greatestEndpointBisimRel_iff.mp hst
    exact T.greatestEndpointBisimRel_iff.mpr
      ⟨flip R, T.flip_isEndpointRespectingBisimulation hR, hRst⟩
  trans := by
    intro s t u hst htu
    obtain ⟨R, hR, hRst⟩ := T.greatestEndpointBisimRel_iff.mp hst
    obtain ⟨Q, hQ, hQtu⟩ := T.greatestEndpointBisimRel_iff.mp htu
    exact T.greatestEndpointBisimRel_iff.mpr
      ⟨Relation.Comp R Q, T.comp_isEndpointRespectingBisimulation hR hQ, ⟨t, hRst, hQtu⟩⟩

/-- `≈_U` packaged as a `Setoid State`. -/
def greatestEndpointBisim : Setoid State where
  r := T.greatestEndpointBisimRel
  iseqv := T.greatestEndpointBisimRel_equivalence

/-- Relation characterization for the `Setoid` `greatestEndpointBisim`. -/
theorem greatestEndpointBisim_iff {s t : State} :
    T.greatestEndpointBisim s t ↔ T.greatestEndpointBisimRel s t :=
  Iff.rfl

/-- `≈_U` refines endpoint equivalence `≡_U` in `Setoid State`. -/
theorem greatestEndpointBisim_le_endpointEquiv :
    T.greatestEndpointBisim ≤ T.endpointEquiv :=
  fun _ _ h ↦ T.greatestEndpointBisimRel_le_endpointEquiv h

/-- Every endpoint-respecting strong bisimulation is contained in `≈_U`. -/
theorem le_greatestEndpointBisimRel {R : State → State → Prop}
    (hR : T.IsEndpointRespectingBisimulation R) :
    R ≤ T.greatestEndpointBisimRel :=
  fun _ _ hst ↦ T.greatestEndpointBisimRel_iff.mpr ⟨R, hR, hst⟩

/-- Every endpoint-respecting strong bisimulation equivalence refines `≈_U`. -/
theorem le_greatestEndpointBisim {E : Setoid State}
    (hE_le : E ≤ T.endpointEquiv) (hE_bisim : T.IsStrongBisimulation E) :
    E ≤ T.greatestEndpointBisim :=
  T.le_greatestEndpointBisimRel (T.isEndpointRespectingBisimulation_iff.mpr ⟨hE_bisim, hE_le⟩)

/-- Theorem 7.2(iv): `≈_U` is the greatest endpoint-respecting strong bisimulation. -/
theorem greatestEndpointBisimRel_isGreatest :
    IsGreatest {R : State → State → Prop | T.IsEndpointRespectingBisimulation R}
      T.greatestEndpointBisimRel :=
  ⟨T.greatestEndpointBisimRel_isEndpointRespectingBisimulation,
    fun _ hR ↦ T.le_greatestEndpointBisimRel hR⟩

/-- Theorem 7.2(v): `T / ≈_U` is the maximally coarse exact branching quotient preserving visible
endpoint distinctions. -/
theorem greatestEndpointBisim_isGreatest_exactQuotient :
    IsGreatest
      {E : Setoid State |
        E ≤ T.endpointEquiv ∧
          ∀ ⦃s t : State⦄, E s t → ∀ a : Label, T.postClasses E a s = T.postClasses E a t}
      T.greatestEndpointBisim := by
  refine ⟨⟨T.greatestEndpointBisim_le_endpointEquiv, ?_⟩, ?_⟩
  · exact (T.postClasses_eq_iff_isStrongBisimulation T.greatestEndpointBisim).mpr
      T.greatestEndpointBisimRel_isStrongBisimulation
  · rintro E ⟨hE_le, hE_exact⟩
    exact T.le_greatestEndpointBisim hE_le
      ((T.postClasses_eq_iff_isStrongBisimulation E).mp hE_exact)

/-- Theorem 7.2 (Canonical maximal safe forgetting) of `arXiv:2608.06386`: combines all five
properties (i)–(v) of `≈_U`. -/
theorem canonical_maximal_safe_forgetting :
    T.IsStrongBisimulation T.greatestEndpointBisimRel ∧
      Equivalence T.greatestEndpointBisimRel ∧
      (∀ ⦃s t : State⦄, T.greatestEndpointBisimRel s t → T.endpointEquiv s t) ∧
      IsGreatest {R : State → State → Prop | T.IsEndpointRespectingBisimulation R}
        T.greatestEndpointBisimRel ∧
      IsGreatest
        {E : Setoid State |
          E ≤ T.endpointEquiv ∧
            ∀ ⦃s t : State⦄, E s t → ∀ a : Label, T.postClasses E a s = T.postClasses E a t}
        T.greatestEndpointBisim :=
  ⟨T.greatestEndpointBisimRel_isStrongBisimulation,
    T.greatestEndpointBisimRel_equivalence,
    T.greatestEndpointBisimRel_le_endpointEquiv,
    T.greatestEndpointBisimRel_isGreatest,
    T.greatestEndpointBisim_isGreatest_exactQuotient⟩

/-- The canonical quotient factor map `q_E : S / E → S / ≈_U` for any endpoint-respecting strong
bisimulation equivalence `E`. -/
def quotientFactor {E : Setoid State}
    (hE_le : E ≤ T.endpointEquiv) (hE_bisim : T.IsStrongBisimulation E) :
    Quotient E → Quotient T.greatestEndpointBisim :=
  Setoid.map_of_le (T.le_greatestEndpointBisim hE_le hE_bisim)

/-- Action of `quotientFactor` on quotient representatives: `q_E([s]_E) = [s]_{≈_U}`. -/
@[simp]
theorem quotientFactor_mk {E : Setoid State}
    (hE_le : E ≤ T.endpointEquiv) (hE_bisim : T.IsStrongBisimulation E) (s : State) :
    T.quotientFactor hE_le hE_bisim (Quotient.mk E s) =
      Quotient.mk T.greatestEndpointBisim s := by
  rfl

/-- `q_E : S / E → S / ≈_U` is surjective. -/
theorem quotientFactor_surjective {E : Setoid State}
    (hE_le : E ≤ T.endpointEquiv) (hE_bisim : T.IsStrongBisimulation E) :
    Function.Surjective (T.quotientFactor hE_le hE_bisim) := by
  intro q
  obtain ⟨s, rfl⟩ := Quotient.exists_rep q
  exact ⟨Quotient.mk E s, rfl⟩

/-- `q_E : S / E → S / ≈_U` preserves labeled transitions (is a simulation map from `T / E` to
`T / ≈_U`). -/
theorem quotientFactor_isSimulationMap {E : Setoid State}
    (hE_le : E ≤ T.endpointEquiv) (hE_bisim : T.IsStrongBisimulation E) :
    Cslib.LTS.IsSimulationMap (T.quotientLTS E) (T.quotientLTS T.greatestEndpointBisim)
      (T.quotientFactor hE_le hE_bisim) := by
  intro A a B hAB
  obtain ⟨s, t, hs, ht, htr⟩ := T.quotientLTS_tr_iff.mp hAB
  refine T.quotientLTS_tr_iff.mpr ⟨s, t, ?_, ?_, htr⟩
  · rw [← hs, T.quotientFactor_mk]
  · rw [← ht, T.quotientFactor_mk]

/-- Corollary 7.3 (Universal property of maximal lawful forgetting) of `arXiv:2608.06386`:
for any strong bisimulation equivalence `E ⊆ ≡_U`, there is a unique surjective labeled-transition
morphism `q_E : S / E → S / ≈_U` satisfying `q_E ∘ π_E = π_U`. -/
theorem maximal_lawful_forgetting_universal_property {E : Setoid State}
    (hE_le : E ≤ T.endpointEquiv) (hE_bisim : T.IsStrongBisimulation E) :
    ∃! q : Quotient E → Quotient T.greatestEndpointBisim,
      Function.Surjective q ∧
        Cslib.LTS.IsSimulationMap (T.quotientLTS E) (T.quotientLTS T.greatestEndpointBisim) q ∧
        q ∘ Quotient.mk E = Quotient.mk T.greatestEndpointBisim := by
  refine ⟨T.quotientFactor hE_le hE_bisim,
    ⟨T.quotientFactor_surjective hE_le hE_bisim,
      T.quotientFactor_isSimulationMap hE_le hE_bisim, rfl⟩, ?_⟩
  rintro q ⟨_, _, hcomp⟩
  funext A
  obtain ⟨s, rfl⟩ := Quotient.exists_rep A
  exact congrFun hcomp s

/-- Corollary 7.4 (Branching refinement is trace-safe) of `arXiv:2608.06386`:
`≈_U ⊆ E^{tr}_U = ≡_U ∩ ≡_tr`. -/
theorem greatestEndpointBisim_le_canonicalTraceRefinement :
    T.greatestEndpointBisim ≤ T.canonicalTraceRefinement := by
  intro s t hst
  exact T.canonicalTraceRefinement_iff.mpr
    ⟨T.greatestEndpointBisimRel_le_endpointEquiv hst,
      T.greatestEndpointBisimRel_isStrongBisimulation.traceEq hst⟩

/-! ## Subsection 7.1: Greatest-fixed-point form -/

/-- The monotone endpoint-respecting bisimulation step operator `Φ_U` on binary relations
(Subsection 7.1 of `arXiv:2608.06386`), built directly from `Cslib.LTS.bisimulationStep`. -/
def endpointBisimStep : (State → State → Prop) →o (State → State → Prop) where
  toFun R := ⇑T.endpointEquiv ⊓ Cslib.LTS.bisimulationStep T.lts T.lts R
  monotone' _ _ h := inf_le_inf_left _ ((Cslib.LTS.bisimulationStep T.lts T.lts).monotone h)

/-- Explicit pointwise characterization of `Φ_U(R)` matching Subsection 7.1 of
`arXiv:2608.06386`. -/
theorem endpointBisimStep_apply (R : State → State → Prop) (s t : State) :
    T.endpointBisimStep R s t ↔
      T.endpointEquiv s t ∧
        ∀ a : Label,
          (∀ s' : State, T.lts.Tr s a s' → ∃ t' : State, T.lts.Tr t a t' ∧ R s' t') ∧
          (∀ t' : State, T.lts.Tr t a t' → ∃ s' : State, T.lts.Tr s a s' ∧ R s' t') :=
  Iff.rfl

/-- A relation `R` is an endpoint-respecting strong bisimulation iff it is a post-fixed point of
`Φ_U` (`R ≤ Φ_U(R)`). -/
theorem isEndpointRespectingBisimulation_iff_le_endpointBisimStep {R : State → State → Prop} :
    T.IsEndpointRespectingBisimulation R ↔ R ≤ T.endpointBisimStep R := by
  rw [T.isEndpointRespectingBisimulation_iff]
  constructor
  · rintro ⟨hRb, hRep⟩ s t hst
    exact (T.endpointBisimStep_apply R s t).mpr ⟨hRep hst, hRb hst⟩
  · intro hpost
    refine ⟨fun s t hst ↦ ((T.endpointBisimStep_apply R s t).mp (hpost s t hst)).2,
      fun s t hst ↦ ((T.endpointBisimStep_apply R s t).mp (hpost s t hst)).1⟩

/-- Proposition 7.5 (Coinductive characterization) of `arXiv:2608.06386`: `≈_U` is the greatest
fixed point of `Φ_U`. -/
theorem greatestEndpointBisimRel_eq_gfp :
    T.greatestEndpointBisimRel = T.endpointBisimStep.gfp := by
  apply le_antisymm
  · exact T.endpointBisimStep.le_gfp
      (T.isEndpointRespectingBisimulation_iff_le_endpointBisimStep.mp
        T.greatestEndpointBisimRel_isEndpointRespectingBisimulation)
  · exact T.le_greatestEndpointBisimRel
      (T.isEndpointRespectingBisimulation_iff_le_endpointBisimStep.mpr
        (T.endpointBisimStep.gfp_le_map le_rfl))

end LawfulGenerativeSystem

end Papers.arxiv_2608_06386
