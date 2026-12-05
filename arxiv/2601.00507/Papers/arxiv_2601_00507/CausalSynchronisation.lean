module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Fanny Yang, Thomas Icard,
   "Counterfactual Spaces", arXiv:2601.00507 (v1), https://arxiv.org/abs/2601.00507. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00507.CounterfactualCausal

import Mathlib.Probability.Independence.Integration

/-!
# Causal Synchronisation, Independence of Worlds, Sources, and Preservation Under Interventions

Formalizes Section 4.2, Appendix B, and the Appendix C proofs of Propositions 4.11 and 4.12
(`Sections/Proofs.tex`, lines 12–47) of Junhyung Park, Fanny Yang,
and Thomas Icard, *Counterfactual Spaces*, `arXiv:2601.00507v1`, under standard Lean axioms.

## Main declarations

- `CausallyEqual`, `equivalence_causallyEqual`, `CausallyDeterminedBy`, `CausallySynchronised`,
  `equivalence_causallySynchronised`.
- `CounterfactualCausalSpace.WorldsCausallyIndep`, `WorldsCausallySynchronised`,
  `kernel_inter_intervened_coords`, `causallyIndepSet_of_intervened_coords`,
  `exists_kernel_inter_ne_of_intervened_coords`,
  `not_worldsCausallySynchronised_of_nontrivial_factual`,
  `not_worldsCausallySynchronised_of_nontrivial_counterfactual`.
- `isLocalSource_iff_condProbSigma`, `isSourceOn_iff_condProbSigma`,
  `isGlobalSource_iff_condProbSigma`, `thm_fundamental`,
  `CounterfactualCausalSpace.intervene_kernel_self`,
  `CounterfactualCausalSpace.isGlobalSource_intervene`,
  `CounterfactualCausalSpace.thm_fundamental`.
- `prop_independence_preserved_event`, `prop_independence_preserved_subsigma`,
  `prop_independence_preserved_condIndep`, `prop_independence_preserved_worlds`,
  `prop_synchronisation_preserved_event`, `prop_synchronisation_preserved_subsigma`,
  `prop_synchronisation_preserved_worlds`, `coinIndepCausalSpace_nonvacuity`,
  `coinSyncCausalSpace_nonvacuity`.

## Source correspondence

- , ,
  , `Counterfactual_Causal_Spaces.tex` (ll. 156–191): Sections 1–2.
- , , : Section 3
  (`thm_fundamental`, `CounterfactualCausalSpace.thm_fundamental`).
- , ,
  `Sections/Proofs.tex` (ll. 12–47): Sections 4–5 (`prop_independence_preserved_condIndep`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2601_00507

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
universe u₁ u₂ u v

/-! ### 1. Causal Equality, Determination, and Synchronisation -/
section CausalEqualityAndSynchronisation
variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- Events `A` and `B` are **causally equal** on $\mathscr{H}_U$ ($A \stackrel{K_U}{=} B$) if
`C.kernel U ω (symmDiff A B) = 0` for every configuration `ω`. -/
def CausallyEqual (C : CausalSpace E) (U : Set T) (A B : Set (∀ t, E t)) : Prop :=
  ∀ ω : ∀ t, E t, C.kernel U ω (symmDiff A B) = 0
/-- Definitional equation for `CausallyEqual`. -/
theorem causallyEqual_def (C : CausalSpace E) (U : Set T) (A B : Set (∀ t, E t)) :
    CausallyEqual C U A B = (∀ ω : ∀ t, E t, C.kernel U ω (symmDiff A B) = 0) := by rfl
/-- Characterization of `CausallyEqual`. -/
@[simp, grind =] theorem causallyEqual_iff {C : CausalSpace E} {U : Set T} {A B : Set (∀ t, E t)} :
    CausallyEqual C U A B ↔ ∀ ω : ∀ t, E t, C.kernel U ω (symmDiff A B) = 0 := by rfl
/-- `CausallyEqual C U A B` holds iff `AlmostSureEq (C.kernel U ω) A B` holds for every `ω`. -/
theorem causallyEqual_iff_forall_almostSureEq {C : CausalSpace E} {U : Set T}
    {A B : Set (∀ t, E t)} :
    CausallyEqual C U A B ↔ ∀ ω : ∀ t, E t, AlmostSureEq (C.kernel U ω) A B := by
  simp only [causallyEqual_iff, almostSureEq_iff]
/-- Reflexivity of `CausallyEqual`. -/
@[refl] theorem CausallyEqual.refl (C : CausalSpace E) (U : Set T) (A : Set (∀ t, E t)) :
    CausallyEqual C U A A :=
  causallyEqual_iff_forall_almostSureEq.mpr fun ω ↦ AlmostSureEq.refl (C.kernel U ω) A
/-- Symmetry of `CausallyEqual`. -/
@[symm] theorem CausallyEqual.symm {C : CausalSpace E} {U : Set T} {A B : Set (∀ t, E t)}
    (h : CausallyEqual C U A B) : CausallyEqual C U B A :=
  causallyEqual_iff_forall_almostSureEq.mpr fun ω ↦
    (causallyEqual_iff_forall_almostSureEq.mp h ω).symm
/-- Transitivity of `CausallyEqual`. -/
theorem CausallyEqual.trans {C : CausalSpace E} {U : Set T} {A B D : Set (∀ t, E t)}
    (hAB : CausallyEqual C U A B) (hBD : CausallyEqual C U B D) : CausallyEqual C U A D :=
  causallyEqual_iff_forall_almostSureEq.mpr fun ω ↦
    (causallyEqual_iff_forall_almostSureEq.mp hAB ω).trans
      (causallyEqual_iff_forall_almostSureEq.mp hBD ω)
/-- `CausallyEqual C U` is an equivalence relation on events. -/
theorem equivalence_causallyEqual (C : CausalSpace E) (U : Set T) :
    Equivalence (CausallyEqual C U) :=
  ⟨CausallyEqual.refl C U, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Causally equal events have identical causal kernel probabilities at every `ω`. -/
theorem CausallyEqual.kernel_apply_eq {C : CausalSpace E} {U : Set T} {A B : Set (∀ t, E t)}
    (h : CausallyEqual C U A B) (ω : ∀ t, E t) : C.kernel U ω A = C.kernel U ω B :=
  (causallyEqual_iff_forall_almostSureEq.mp h ω).measure_eq
/-- On `∅`, causal equality reduces to observational almost-sure equality. -/
theorem causallyEqual_empty_iff {C : CausalSpace E} {A B : Set (∀ t, E t)} :
    CausallyEqual C ∅ A B ↔ AlmostSureEq C.obs A B := by
  rw [causallyEqual_iff_forall_almostSureEq]
  refine ⟨fun h ↦ ?_, fun h ω ↦ by rwa [C.kernel_empty_apply]⟩
  obtain ⟨ω₀⟩ := C.nonempty_space; have h₀ := h ω₀; rwa [C.kernel_empty_apply] at h₀

/-- Sub-$\sigma$-algebra `mF₁` is **causally determined by** `mF₂` on $\mathscr{H}_U$ if every
`mF₁`-measurable event is causally equal on $\mathscr{H}_U$ to some `mF₂`-measurable event. -/
def CausallyDeterminedBy (C : CausalSpace E) (U : Set T)
    (mF₁ mF₂ : MeasurableSpace (∀ t, E t)) : Prop :=
  ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF₁] A →
    ∃ B : Set (∀ t, E t), MeasurableSet[mF₂] B ∧ CausallyEqual C U A B
/-- Definitional equation for `CausallyDeterminedBy`. -/
theorem causallyDeterminedBy_def (C : CausalSpace E) (U : Set T)
    (mF₁ mF₂ : MeasurableSpace (∀ t, E t)) :
    CausallyDeterminedBy C U mF₁ mF₂ = (∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF₁] A →
      ∃ B : Set (∀ t, E t), MeasurableSet[mF₂] B ∧ CausallyEqual C U A B) := by rfl
/-- Characterization of `CausallyDeterminedBy`. -/
@[simp, grind =] theorem causallyDeterminedBy_iff {C : CausalSpace E} {U : Set T}
    {mF₁ mF₂ : MeasurableSpace (∀ t, E t)} :
    CausallyDeterminedBy C U mF₁ mF₂ ↔ ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF₁] A →
      ∃ B : Set (∀ t, E t), MeasurableSet[mF₂] B ∧ CausallyEqual C U A B := by rfl

/-- Sub-$\sigma$-algebras `mF₁` and `mF₂` are **causally synchronised** on $\mathscr{H}_U$
($\mathscr{F}_1 \stackrel{K_U}{=} \mathscr{F}_2$) if each is causally determined by the other. -/
def CausallySynchronised (C : CausalSpace E) (U : Set T)
    (mF₁ mF₂ : MeasurableSpace (∀ t, E t)) : Prop :=
  CausallyDeterminedBy C U mF₁ mF₂ ∧ CausallyDeterminedBy C U mF₂ mF₁
/-- Definitional equation for `CausallySynchronised`. -/
theorem causallySynchronised_def (C : CausalSpace E) (U : Set T)
    (mF₁ mF₂ : MeasurableSpace (∀ t, E t)) :
    CausallySynchronised C U mF₁ mF₂ =
      (CausallyDeterminedBy C U mF₁ mF₂ ∧ CausallyDeterminedBy C U mF₂ mF₁) := by rfl
/-- Characterization of `CausallySynchronised`. -/
@[simp, grind =] theorem causallySynchronised_iff {C : CausalSpace E} {U : Set T}
    {mF₁ mF₂ : MeasurableSpace (∀ t, E t)} :
    CausallySynchronised C U mF₁ mF₂ ↔
      CausallyDeterminedBy C U mF₁ mF₂ ∧ CausallyDeterminedBy C U mF₂ mF₁ := by rfl
/-- Reflexivity of `CausallySynchronised`. -/
@[refl] theorem CausallySynchronised.refl (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) : CausallySynchronised C U mF mF :=
  ⟨fun A hA ↦ ⟨A, hA, CausallyEqual.refl C U A⟩, fun A hA ↦ ⟨A, hA, CausallyEqual.refl C U A⟩⟩
/-- Symmetry of `CausallySynchronised`. -/
@[symm] theorem CausallySynchronised.symm {C : CausalSpace E} {U : Set T}
    {mF₁ mF₂ : MeasurableSpace (∀ t, E t)} (h : CausallySynchronised C U mF₁ mF₂) :
    CausallySynchronised C U mF₂ mF₁ := ⟨h.2, h.1⟩
/-- Transitivity of `CausallySynchronised`. -/
theorem CausallySynchronised.trans {C : CausalSpace E} {U : Set T}
    {mF₁ mF₂ mF₃ : MeasurableSpace (∀ t, E t)}
    (h₁₂ : CausallySynchronised C U mF₁ mF₂) (h₂₃ : CausallySynchronised C U mF₂ mF₃) :
    CausallySynchronised C U mF₁ mF₃ := by
  rw [causallySynchronised_iff, causallyDeterminedBy_iff, causallyDeterminedBy_iff] at *
  refine ⟨fun A hA ↦ ?_, fun D hD ↦ ?_⟩
  · obtain ⟨B, hB, hAB⟩ := h₁₂.1 hA; obtain ⟨D, hD, hBD⟩ := h₂₃.1 hB; exact ⟨D, hD, hAB.trans hBD⟩
  · obtain ⟨B, hB, hDB⟩ := h₂₃.2 hD; obtain ⟨A, hA, hBA⟩ := h₁₂.2 hB; exact ⟨A, hA, hDB.trans hBA⟩
/-- `CausallySynchronised C U` is an equivalence relation on sub-$\sigma$-algebras. -/
theorem equivalence_causallySynchronised (C : CausalSpace E) (U : Set T) :
    Equivalence (CausallySynchronised C U) :=
  ⟨CausallySynchronised.refl C U, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- On `∅`, causal synchronisation reduces to observational synchronisation `SigmaSynchronised`. -/
theorem causallySynchronised_empty_iff {C : CausalSpace E} {mF₁ mF₂ : MeasurableSpace (∀ t, E t)} :
    CausallySynchronised C ∅ mF₁ mF₂ ↔ SigmaSynchronised mF₁ mF₂ C.obs := by
  simp only [causallySynchronised_iff, causallyDeterminedBy_iff, sigmaSynchronised_iff,
    sigmaDeterminedBy_iff, causallyEqual_empty_iff]

end CausalEqualityAndSynchronisation

/-! ### 2. World-Level Post-Intervention Shared Information and Intervention Asymmetry -/

section WorldSharedInformation
variable {TF : Type u₁} {TCF : Type u₂} {EF : TF → Type v} {ECF : TCF → Type v}
  [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]

private lemma comap_sigmaSynchronised_iff {Ω₁ Ω₂ : Type*} [mΩ₁ : MeasurableSpace Ω₁]
    [mΩ₂ : MeasurableSpace Ω₂] (e : Ω₁ ≃ᵐ Ω₂) (μ : @Measure Ω₁ mΩ₁) (mA mB : MeasurableSpace Ω₂) :
    SigmaSynchronised mA mB (@Measure.map Ω₁ Ω₂ mΩ₁ mΩ₂ e μ) ↔
      SigmaSynchronised (MeasurableSpace.comap e mA) (MeasurableSpace.comap e mB) μ := by
  have hae : ∀ {S T : Set Ω₂}, (@AlmostSureEq Ω₂ mΩ₂ (@Measure.map Ω₁ Ω₂ mΩ₁ mΩ₂ e μ) S T ↔
      @AlmostSureEq Ω₁ mΩ₁ μ (e ⁻¹' S) (e ⁻¹' T)) := fun {S T} ↦ by
    rw [@almostSureEq_iff Ω₂ mΩ₂, @almostSureEq_iff Ω₁ mΩ₁,
      @MeasurableEquiv.map_apply Ω₁ Ω₂ mΩ₁ mΩ₂ μ e (symmDiff S T), Set.preimage_symmDiff]
  rw [sigmaSynchronised_iff, sigmaSynchronised_iff, sigmaDeterminedBy_iff, sigmaDeterminedBy_iff,
    sigmaDeterminedBy_iff, sigmaDeterminedBy_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨S, hS, rfl⟩; obtain ⟨T, hT, hST⟩ := h₁ hS; exact ⟨e ⁻¹' T, ⟨T, hT, rfl⟩, hae.mp hST⟩
  · rintro _ ⟨T, hT, rfl⟩; obtain ⟨S, hS, hTS⟩ := h₂ hT; exact ⟨e ⁻¹' S, ⟨S, hS, rfl⟩, hae.mp hTS⟩
  · intro S hS; obtain ⟨_, ⟨T, hT, rfl⟩, hST⟩ := h₁ ⟨S, hS, rfl⟩; exact ⟨T, hT, hae.mpr hST⟩
  · intro T hT; obtain ⟨_, ⟨S, hS, rfl⟩, hTS⟩ := h₂ ⟨T, hT, rfl⟩; exact ⟨S, hS, hae.mpr hTS⟩

namespace CounterfactualCausalSpace

/-- Full-world **causal independence** on $\mathscr{H}_U$
($\mathscr{H}^{\mathrm{F}} \perp\!\!\!\perp_{K_U} \mathscr{H}^{\mathrm{CF}}$). -/
def WorldsCausallyIndep (C : CounterfactualCausalSpace EF ECF) (U : Set (TF ⊕ TCF)) : Prop :=
  C.toCausalSpace.CausallyIndep U (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF)
/-- Definitional equation for `CounterfactualCausalSpace.WorldsCausallyIndep`. -/
theorem worldsCausallyIndep_def (C : CounterfactualCausalSpace EF ECF) (U : Set (TF ⊕ TCF)) :
    C.WorldsCausallyIndep U = C.toCausalSpace.CausallyIndep U
      (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF) := by rfl
/-- Characterization of `CounterfactualCausalSpace.WorldsCausallyIndep`. -/
@[simp, grind =] theorem worldsCausallyIndep_iff {C : CounterfactualCausalSpace EF ECF}
    {U : Set (TF ⊕ TCF)} : C.WorldsCausallyIndep U ↔ C.toCausalSpace.CausallyIndep U
      (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF) := by rfl

/-- Full-world **causal synchronisation** on $\mathscr{H}_U$
($\mathscr{H}^{\mathrm{F}} \stackrel{K_U}{=} \mathscr{H}^{\mathrm{CF}}$). -/
def WorldsCausallySynchronised (C : CounterfactualCausalSpace EF ECF) (U : Set (TF ⊕ TCF)) : Prop :=
  CausallySynchronised C.toCausalSpace U
    (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF)
/-- Definitional equation for `CounterfactualCausalSpace.WorldsCausallySynchronised`. -/
theorem worldsCausallySynchronised_def (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) : C.WorldsCausallySynchronised U = CausallySynchronised C.toCausalSpace U
      (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF) := by rfl
/-- Characterization of `CounterfactualCausalSpace.WorldsCausallySynchronised`. -/
@[simp, grind =] theorem worldsCausallySynchronised_iff {C : CounterfactualCausalSpace EF ECF}
    {U : Set (TF ⊕ TCF)} : C.WorldsCausallySynchronised U ↔ CausallySynchronised C.toCausalSpace U
      (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF) := by rfl

/-- Observational world independence on `C.toCounterfactualProbSpace` is equivalent to independence
of `causalFactualSigma EF ECF` and `causalCounterfactualSigma EF ECF` under `C.obs`. -/
theorem toCounterfactualProbSpace_worldsIndep_iff (C : CounterfactualCausalSpace EF ECF) :
    C.toCounterfactualProbSpace.WorldsIndep ↔
      @Indep _ (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF)
        MeasurableSpace.pi C.obs := by
  let e := sumPiEquivProdPi EF ECF
  rw [CounterfactualProbSpace.worldsIndep_iff, toCounterfactualProbSpace_obs, Indep_iff, Indep_iff]
  refine ⟨fun h A B hA hB ↦ ?_, fun h S T hS hT ↦ ?_⟩
  · rw [causalFactualSigma_eq_comap_factualSigma] at hA
    rw [causalCounterfactualSigma_eq_comap_counterfactualSigma] at hB
    rcases hA with ⟨S, hS, rfl⟩; rcases hB with ⟨T, hT, rfl⟩
    have hSm := factualSigma_le_prod S hS; have hTm := counterfactualSigma_le_prod T hT
    have hST := h S T hS hT
    rwa [Measure.map_apply e.measurable (hSm.inter hTm), Measure.map_apply e.measurable hSm,
      Measure.map_apply e.measurable hTm, Set.preimage_inter] at hST
  · have hSm := factualSigma_le_prod S hS; have hTm := counterfactualSigma_le_prod T hT
    rw [Measure.map_apply e.measurable (hSm.inter hTm), Measure.map_apply e.measurable hSm,
      Measure.map_apply e.measurable hTm, Set.preimage_inter]
    exact h _ _ (by rw [causalFactualSigma_eq_comap_factualSigma]; exact ⟨S, hS, rfl⟩)
      (by rw [causalCounterfactualSigma_eq_comap_counterfactualSigma]; exact ⟨T, hT, rfl⟩)

/-- Observational world synchronisation on `C.toCounterfactualProbSpace` is equivalent to
`SigmaSynchronised (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF) C.obs`. -/
theorem toCounterfactualProbSpace_worldsSynchronised_iff (C : CounterfactualCausalSpace EF ECF) :
    C.toCounterfactualProbSpace.WorldsSynchronised ↔
      SigmaSynchronised (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF) C.obs := by
  rw [CounterfactualProbSpace.worldsSynchronised_iff, toCounterfactualProbSpace_obs,
    causalFactualSigma_eq_comap_factualSigma,
    causalCounterfactualSigma_eq_comap_counterfactualSigma]
  exact @comap_sigmaSynchronised_iff _ _ MeasurableSpace.pi Prod.instMeasurableSpace
    (sumPiEquivProdPi EF ECF) C.obs _ _

end CounterfactualCausalSpace

/-- Interventional determinism evaluates `C.kernel U ω` on any `A ∈ cylinderEvents (U ∩ T^F)`,
`B ∈ cylinderEvents (U ∩ T^{CF})`, and `A ∩ B` directly to `{0, 1}` indicators at `ω`. -/
theorem kernel_inter_intervened_coords (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) (ω : ∀ s : TF ⊕ TCF, Sum.elim EF ECF s)
    {A B : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)}
    (hA : MeasurableSet[cylinderEvents (U ∩ factualCoords TF TCF)] A)
    (hB : MeasurableSet[cylinderEvents (U ∩ counterfactualCoords TF TCF)] B) :
    C.kernel U ω (A ∩ B) = (A ∩ B).indicator 1 ω ∧
      C.kernel U ω A = A.indicator 1 ω ∧ C.kernel U ω B = B.indicator 1 ω := by
  have hAU := cylinderEvents_mono Set.inter_subset_left A hA
  have hBU := cylinderEvents_mono Set.inter_subset_left B hB
  exact ⟨C.toCausalSpace.kernel_apply_self U ω (hAU.inter hBU),
    C.toCausalSpace.kernel_apply_self U ω hAU, C.toCausalSpace.kernel_apply_self U ω hBU⟩

/-- Every `A ∈ cylinderEvents (U ∩ factualCoords TF TCF)` and
`B ∈ cylinderEvents (U ∩ counterfactualCoords TF TCF)` are causally independent on
$\mathscr{H}_U$. -/
theorem causallyIndepSet_of_intervened_coords (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) {A B : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)}
    (hA : MeasurableSet[cylinderEvents (U ∩ factualCoords TF TCF)] A)
    (hB : MeasurableSet[cylinderEvents (U ∩ counterfactualCoords TF TCF)] B) :
    C.toCausalSpace.CausallyIndepSet U A B :=
  C.toCausalSpace.causallyIndepSet_of_measurableSet_cylinderEvents U
    (cylinderEvents_mono Set.inter_subset_left A hA) (cylinderEvents_le_pi B hB)

/-- For non-empty proper intervened events `A ∈ cylinderEvents (U ∩ T^F)` and
`B ∈ cylinderEvents (U ∩ T^{CF})`, `C.kernel U ω (A ∩ B)` differs from `C.kernel U ω A` at some
configuration and differs from `C.kernel U ω B` at some configuration. -/
theorem exists_kernel_inter_ne_of_intervened_coords (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) {A B : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)}
    (hA : MeasurableSet[cylinderEvents (U ∩ factualCoords TF TCF)] A)
    (hB : MeasurableSet[cylinderEvents (U ∩ counterfactualCoords TF TCF)] B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hAu : A ≠ Set.univ) (hBu : B ≠ Set.univ) :
    (∃ ω, C.kernel U ω (A ∩ B) ≠ C.kernel U ω A) ∧
      (∃ ω, C.kernel U ω (A ∩ B) ≠ C.kernel U ω B) := by
  obtain ⟨ωA, hωA⟩ := hAne; obtain ⟨ωB, hωB⟩ := hBne
  obtain ⟨ωA', hωA'⟩ := Set.nonempty_compl.mpr hAu; obtain ⟨ωB', hωB'⟩ := Set.nonempty_compl.mpr hBu
  have hdisj := Set.disjoint_left.mp (disjoint_factualCoords_counterfactualCoords TF TCF)
  refine ⟨?_, ?_⟩
  · let ω₁ := patchConfig (factualCoords TF TCF) ωA ωB'
    have h₁A : ω₁ ∈ A := (mem_of_measurableSet_cylinderEvents hA
      fun _ hs ↦ patchConfig_of_mem ωA ωB' hs.2).mpr hωA
    have h₁B : ω₁ ∉ B := fun h ↦ hωB' ((mem_of_measurableSet_cylinderEvents hB
      fun _ hs ↦ patchConfig_of_notMem ωA ωB' (fun hF ↦ hdisj hF hs.2)).mp h)
    obtain ⟨hAB_eq, hA_eq, -⟩ := kernel_inter_intervened_coords C U ω₁ hA hB
    refine ⟨ω₁, ?_⟩; rw [hAB_eq, hA_eq, Set.indicator_of_notMem (fun h : ω₁ ∈ A ∩ B ↦ h₁B h.2),
      Set.indicator_of_mem h₁A]; simp
  · let ω₂ := patchConfig (factualCoords TF TCF) ωA' ωB
    have h₂A : ω₂ ∉ A := fun h ↦ hωA' ((mem_of_measurableSet_cylinderEvents hA
      fun _ hs ↦ patchConfig_of_mem ωA' ωB hs.2).mp h)
    have h₂B : ω₂ ∈ B := (mem_of_measurableSet_cylinderEvents hB
      fun _ hs ↦ patchConfig_of_notMem ωA' ωB (fun hF ↦ hdisj hF hs.2)).mpr hωB
    obtain ⟨hAB_eq, -, hB_eq⟩ := kernel_inter_intervened_coords C U ω₂ hA hB
    refine ⟨ω₂, ?_⟩; rw [hAB_eq, hB_eq, Set.indicator_of_notMem (fun h : ω₂ ∈ A ∩ B ↦ h₂A h.1),
      Set.indicator_of_mem h₂B]; simp

/-- **Impossibility of full-world causal synchronisation under a non-trivial factual
intervention**: if `cylinderEvents (U ∩ factualCoords TF TCF)` contains an event `A` separating two
configurations (`ω₁ ∈ A` and `ω₀ ∉ A`), then `¬ C.WorldsCausallySynchronised U`. -/
theorem not_worldsCausallySynchronised_of_nontrivial_factual
    (C : CounterfactualCausalSpace EF ECF) (U : Set (TF ⊕ TCF))
    {A : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)}
    (hA : MeasurableSet[cylinderEvents (U ∩ factualCoords TF TCF)] A)
    {ω₁ ω₀ : ∀ s : TF ⊕ TCF, Sum.elim EF ECF s} (hω₁ : ω₁ ∈ A) (hω₀ : ω₀ ∉ A) :
    ¬ C.WorldsCausallySynchronised U := by
  intro hsync
  rw [CounterfactualCausalSpace.worldsCausallySynchronised_iff, causallySynchronised_iff,
    causallyDeterminedBy_iff] at hsync
  have hAU := cylinderEvents_mono Set.inter_subset_left A hA
  obtain ⟨B, hB, hAB⟩ := hsync.1 (cylinderEvents_mono Set.inter_subset_right A hA)
  let ωStar := patchConfig (factualCoords TF TCF) ω₁ ω₀
  have hmemA : ωStar ∈ A := (mem_of_measurableSet_cylinderEvents hA
    fun _ hs ↦ patchConfig_of_mem ω₁ ω₀ hs.2).mpr hω₁
  have hKA₁ : C.kernel U ωStar A = 1 := by
    rw [C.toCausalSpace.kernel_apply_self U ωStar hAU, Set.indicator_of_mem hmemA, Pi.one_apply]
  have hKA₀ : C.kernel U ω₀ A = 0 := by
    rw [C.toCausalSpace.kernel_apply_self U ω₀ hAU, Set.indicator_of_notMem hω₀]
  have hdisj := Set.disjoint_left.mp (disjoint_factualCoords_counterfactualCoords TF TCF)
  have hKB : C.kernel U ωStar B = C.kernel U ω₀ B := by
    rw [C.kernel_counterfactual ωStar U hB, C.kernel_counterfactual ω₀ U hB]
    exact congrArg (· B) (C.toCausalSpace.kernel_congr
      fun s (hs : s ∈ U ∩ counterfactualCoords TF TCF) ↦
        patchConfig_of_notMem ω₁ ω₀ (fun hF ↦ hdisj hF hs.2))
  exact one_ne_zero (by rw [← hKA₁, hAB.kernel_apply_eq ωStar, hKB, ← hAB.kernel_apply_eq ω₀, hKA₀])

/-- **Impossibility of full-world causal synchronisation under a non-trivial counterfactual
intervention**: if `cylinderEvents (U ∩ counterfactualCoords TF TCF)` contains an event `B`
separating two configurations (`ω₁ ∈ B` and `ω₀ ∉ B`), then `¬ C.WorldsCausallySynchronised U`. -/
theorem not_worldsCausallySynchronised_of_nontrivial_counterfactual
    (C : CounterfactualCausalSpace EF ECF) (U : Set (TF ⊕ TCF))
    {B : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)}
    (hB : MeasurableSet[cylinderEvents (U ∩ counterfactualCoords TF TCF)] B)
    {ω₁ ω₀ : ∀ s : TF ⊕ TCF, Sum.elim EF ECF s} (hω₁ : ω₁ ∈ B) (hω₀ : ω₀ ∉ B) :
    ¬ C.WorldsCausallySynchronised U := by
  intro hsync
  rw [CounterfactualCausalSpace.worldsCausallySynchronised_iff, causallySynchronised_iff,
    causallyDeterminedBy_iff, causallyDeterminedBy_iff] at hsync
  have hBU := cylinderEvents_mono Set.inter_subset_left B hB
  obtain ⟨A, hA, hBA⟩ := hsync.2 (cylinderEvents_mono Set.inter_subset_right B hB)
  let ωStar := patchConfig (counterfactualCoords TF TCF) ω₁ ω₀
  have hmemB : ωStar ∈ B := (mem_of_measurableSet_cylinderEvents hB
    fun _ hs ↦ patchConfig_of_mem ω₁ ω₀ hs.2).mpr hω₁
  have hKB₁ : C.kernel U ωStar B = 1 := by
    rw [C.toCausalSpace.kernel_apply_self U ωStar hBU, Set.indicator_of_mem hmemB, Pi.one_apply]
  have hKB₀ : C.kernel U ω₀ B = 0 := by
    rw [C.toCausalSpace.kernel_apply_self U ω₀ hBU, Set.indicator_of_notMem hω₀]
  have hdisj := Set.disjoint_right.mp (disjoint_factualCoords_counterfactualCoords TF TCF)
  have hKA : C.kernel U ωStar A = C.kernel U ω₀ A := by
    rw [C.kernel_factual ωStar U hA, C.kernel_factual ω₀ U hA]
    exact congrArg (· A) (C.toCausalSpace.kernel_congr
      fun s (hs : s ∈ U ∩ factualCoords TF TCF) ↦
        patchConfig_of_notMem ω₁ ω₀ (fun hCF ↦ hdisj hCF hs.2))
  exact one_ne_zero (by rw [← hKB₁, hBA.kernel_apply_eq ωStar, hKA, ← hBA.kernel_apply_eq ω₀, hKB₀])

end WorldSharedInformation

/-! ### 3. Sources and the Fundamental Theorem for Counterfactual Causal Spaces -/

section SourcesBridges
variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- Characterization of `CausalSpace.IsLocalSource` in terms of `condProbSigma`. -/
theorem isLocalSource_iff_condProbSigma {C : CausalSpace E} {U : Set T} {A : Set (∀ t, E t)} :
    C.IsLocalSource U A ↔
      (fun ω ↦ (C.kernel U ω).real A) =ᵐ[C.obs] condProbSigma (cylinderEvents U) C.obs A := by
  rw [CausalSpace.isLocalSource_iff, condProbSigma_def]
/-- Characterization of `CausalSpace.IsSourceOn` in terms of `condProbSigma`. -/
theorem isSourceOn_iff_condProbSigma {C : CausalSpace E} {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} :
    C.IsSourceOn U mF ↔ ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet[mF] A →
      (fun ω ↦ (C.kernel U ω).real A) =ᵐ[C.obs] condProbSigma (cylinderEvents U) C.obs A := by
  simp only [CausalSpace.isSourceOn_iff, isLocalSource_iff_condProbSigma]
/-- Characterization of `CausalSpace.IsGlobalSource` in terms of `condProbSigma`. -/
theorem isGlobalSource_iff_condProbSigma {C : CausalSpace E} {U : Set T} :
    C.IsGlobalSource U ↔ ∀ ⦃A : Set (∀ t, E t)⦄, MeasurableSet A →
      (fun ω ↦ (C.kernel U ω).real A) =ᵐ[C.obs] condProbSigma (cylinderEvents U) C.obs A := by
  simp only [CausalSpace.isGlobalSource_iff, isLocalSource_iff_condProbSigma]
/-- **Fundamental theorem of causal spaces (Theorem B.2)**: intervening on $\mathscr{H}_U$ via
`Q` leaves the causal kernel `kernel U` unchanged and makes $\mathscr{H}_U$ a global source of
`C.intervene U Q`. -/
theorem thm_fundamental (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (C.intervene U Q).kernel U = C.kernel U ∧ (C.intervene U Q).IsGlobalSource U :=
  ⟨C.intervene_kernel_self U Q, C.isGlobalSource_intervene U Q⟩

end SourcesBridges

namespace CounterfactualCausalSpace
section FundamentalLifts
variable {TF : Type u₁} {TCF : Type u₂} {EF : TF → Type v} {ECF : TCF → Type v}
  [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]

/-- Intervening on `cylinderEvents U` via `Q` leaves `(C.intervene U Q).kernel U = C.kernel U`. -/
theorem intervene_kernel_self (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] : (C.intervene U Q).kernel U = C.kernel U :=
  C.toCausalSpace.intervene_kernel_self U Q
/-- After intervening on `cylinderEvents U` via `Q`, `cylinderEvents U` is a global source of
`C.intervene U Q`. -/
theorem isGlobalSource_intervene (C : CounterfactualCausalSpace EF ECF) (U : Set (TF ⊕ TCF))
    (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (C.intervene U Q).toCausalSpace.IsGlobalSource U :=
  C.toCausalSpace.isGlobalSource_intervene U Q
/-- After intervening on `cylinderEvents U` via `Q`, `condProbSigma (cylinderEvents U)` of any
measurable event `A` agrees almost everywhere with `ω ↦ (C.kernel U ω).real A`. -/
theorem condProbSigma_intervene_ae_eq_kernel_real (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {A : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)} (hA : MeasurableSet A) :
    condProbSigma (cylinderEvents U) (C.intervene U Q).obs A =ᵐ[(C.intervene U Q).obs]
      fun ω ↦ (C.kernel U ω).real A := by
  have hsrc := isLocalSource_iff_condProbSigma.mp (C.isGlobalSource_intervene U Q hA)
  rw [C.intervene_kernel_self U Q] at hsrc; exact hsrc.symm
/-- **Fundamental theorem for counterfactual causal spaces (Theorem B.2)**: intervening on
$\mathscr{H}_U$ via `Q` leaves `(C.intervene U Q).kernel U = C.kernel U` and makes $\mathscr{H}_U$
a global source of `(C.intervene U Q).toCausalSpace`. -/
theorem thm_fundamental (C : CounterfactualCausalSpace EF ECF) (U : Set (TF ⊕ TCF))
    (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (C.intervene U Q).kernel U = C.kernel U ∧ (C.intervene U Q).toCausalSpace.IsGlobalSource U :=
  ⟨C.intervene_kernel_self U Q, C.isGlobalSource_intervene U Q⟩

end FundamentalLifts
end CounterfactualCausalSpace

/-! ### 4. Preservation of Causal Independence and Synchronisation Under Interventions -/

section PreservationTheorems
variable {TF : Type u₁} {TCF : Type u₂} {EF : TF → Type v} {ECF : TCF → Type v}
  [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]

private lemma lintegral_mul_of_indep {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {μ : @Measure Ω mΩ} (hind : @Indep Ω m₁ m₂ mΩ μ)
    {f g : Ω → ℝ≥0∞} (hf : @Measurable Ω ℝ≥0∞ m₁ _ f) (hg : @Measurable Ω ℝ≥0∞ m₂ _ g) :
    ∫⁻ ω, f ω * g ω ∂μ = (∫⁻ ω, f ω ∂μ) * ∫⁻ ω, g ω ∂μ := by
  have hfg : IndepFun f g μ := by
    rw [IndepFun_iff f g μ]; rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
    exact (Indep_iff m₁ m₂ μ).mp hind _ _ (hf hs₁) (hg hs₂)
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    ((hf.mono hm₁ le_rfl).aemeasurable (μ := μ)) ((hg.mono hm₂ le_rfl).aemeasurable (μ := μ)) hfg

/-- **Preservation of causal independence (event level)**: if measurable events `A` and `B` are
causally independent on $\mathscr{H}_U$ in `C`, then they are conditionally independent given
$\mathscr{H}_U$ under `(C.intervene U Q).obs`. -/
theorem prop_independence_preserved_event (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {A B : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hind : C.toCausalSpace.CausallyIndepSet U A B) :
    CondIndepSetGivenSigma (cylinderEvents U) A B (C.intervene U Q).obs := by
  rw [condIndepSetGivenSigma_iff]
  have hker_mul : (fun ω ↦ (C.kernel U ω).real (A ∩ B)) =
      (fun ω ↦ (C.kernel U ω).real A) * (fun ω ↦ (C.kernel U ω).real B) := by
    ext ω; simp only [Pi.mul_apply, Measure.real, hind ω, ENNReal.toReal_mul]
  exact ((C.condProbSigma_intervene_ae_eq_kernel_real U Q (hA.inter hB)).trans
    (EventuallyEq.of_eq hker_mul)).trans
    ((C.condProbSigma_intervene_ae_eq_kernel_real U Q hA).symm.mul
      (C.condProbSigma_intervene_ae_eq_kernel_real U Q hB).symm)

/-- **Preservation of causal independence (sub-$\sigma$-algebra corollary)**: if
`mF₁, mF₂ ≤ MeasurableSpace.pi` are causally independent on $\mathscr{H}_U$ in `C`, then they are
conditionally independent given $\mathscr{H}_U$ under `(C.intervene U Q).obs`. -/
theorem prop_independence_preserved_subsigma (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {mF₁ mF₂ : MeasurableSpace (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)}
    (hmF₁ : mF₁ ≤ MeasurableSpace.pi) (hmF₂ : mF₂ ≤ MeasurableSpace.pi)
    (hind : C.toCausalSpace.CausallyIndep U mF₁ mF₂) :
    SubsigmaCondIndep (cylinderEvents U) mF₁ mF₂ (C.intervene U Q).obs := by
  rw [subsigmaCondIndep_iff_forall_condIndepSetGivenSigma]
  exact fun _ hA _ hB ↦ prop_independence_preserved_event C U Q (hmF₁ _ hA) (hmF₂ _ hB) (hind hA hB)

/-- **Preservation of causal independence (`ProbabilityTheory.CondIndep` form)**: on a standard
Borel configuration space, if `mF₁, mF₂ ≤ MeasurableSpace.pi` are causally independent on
$\mathscr{H}_U$ in `C`, then `CondIndep (cylinderEvents U) mF₁ mF₂ cylinderEvents_le_pi
(C.intervene U Q).obs` holds. -/
theorem prop_independence_preserved_condIndep
    [StandardBorelSpace (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)]
    (C : CounterfactualCausalSpace EF ECF) (U : Set (TF ⊕ TCF))
    (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {mF₁ mF₂ : MeasurableSpace (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)}
    (hmF₁ : mF₁ ≤ MeasurableSpace.pi) (hmF₂ : mF₂ ≤ MeasurableSpace.pi)
    (hind : C.toCausalSpace.CausallyIndep U mF₁ mF₂) :
    CondIndep (cylinderEvents U) mF₁ mF₂ cylinderEvents_le_pi (C.intervene U Q).obs :=
  (subsigmaCondIndep_iff_condIndep cylinderEvents_le_pi hmF₁ hmF₂).mp
    (prop_independence_preserved_subsigma C U Q hmF₁ hmF₂ hind)

/-- **Preservation of world independence under independent cross-world interventions**: if
`cylinderEvents (U ∩ factualCoords TF TCF)` and `cylinderEvents (U ∩ counterfactualCoords TF TCF)`
are independent under `Q` and `C.WorldsCausallyIndep U` holds, then the factual and counterfactual
worlds are unconditionally independent after intervening on $\mathscr{H}_U$ via `Q`. -/
theorem prop_independence_preserved_worlds (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (hQind : @Indep _ (cylinderEvents (U ∩ factualCoords TF TCF))
      (cylinderEvents (U ∩ counterfactualCoords TF TCF)) (cylinderEvents U) Q)
    (hcind : C.WorldsCausallyIndep U) :
    @Indep _ (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF)
        MeasurableSpace.pi (C.intervene U Q).obs ∧
      (C.intervene U Q).toCounterfactualProbSpace.WorldsIndep := by
  rw [CounterfactualCausalSpace.worldsCausallyIndep_iff] at hcind
  have hind_obs : @Indep _ (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF)
      MeasurableSpace.pi (C.intervene U Q).obs := by
    rw [Indep_iff]; intro A B hA hB
    have hAm := causalFactualSigma_le_pi EF ECF A hA
    have hBm := causalCounterfactualSigma_le_pi EF ECF B hB
    rw [C.intervene_obs, C.toCausalSpace.interveneObs_apply U Q (hAm.inter hBm),
      C.toCausalSpace.interveneObs_apply U Q hAm, C.toCausalSpace.interveneObs_apply U Q hBm]
    have hf_eq : ∀ ω, C.kernel U ω A = C.kernel (U ∩ factualCoords TF TCF) ω A :=
      fun ω ↦ C.kernel_factual ω U hA
    have hg_eq : ∀ ω, C.kernel U ω B = C.kernel (U ∩ counterfactualCoords TF TCF) ω B :=
      fun ω ↦ C.kernel_counterfactual ω U hB
    have hfg_eq : ∀ ω, C.kernel U ω (A ∩ B) =
        C.kernel (U ∩ factualCoords TF TCF) ω A * C.kernel (U ∩ counterfactualCoords TF TCF) ω B :=
      fun ω ↦ by rw [hcind hA hB ω, hf_eq ω, hg_eq ω]
    simp_rw [hfg_eq, hf_eq, hg_eq]
    exact lintegral_mul_of_indep (cylinderEvents_mono Set.inter_subset_left)
      (cylinderEvents_mono Set.inter_subset_left) hQind
      ((C.kernel (U ∩ factualCoords TF TCF)).measurable_coe hAm)
      ((C.kernel (U ∩ counterfactualCoords TF TCF)).measurable_coe hBm)
  exact ⟨hind_obs, ((C.intervene U Q).toCounterfactualProbSpace_worldsIndep_iff).mpr hind_obs⟩

/-- **Preservation of causal equality (event level)**: if measurable events `A` and `B` are
causally equal on $\mathscr{H}_U$ in `C`, then after intervening on $\mathscr{H}_U$ via `Q` their
symmetric difference has conditional probability zero given $\mathscr{H}_U$ almost everywhere and
`AlmostSureEq (C.intervene U Q).obs A B` holds. -/
theorem prop_synchronisation_preserved_event (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {A B : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hCE : CausallyEqual C.toCausalSpace U A B) :
    condProbSigma (cylinderEvents U) (C.intervene U Q).obs (symmDiff A B)
        =ᵐ[(C.intervene U Q).obs] 0 ∧
      AlmostSureEq (C.intervene U Q).obs A B := by
  rw [causallyEqual_iff] at hCE; have hSD := hA.symmDiff hB
  refine ⟨(C.condProbSigma_intervene_ae_eq_kernel_real U Q hSD).trans
    (EventuallyEq.of_eq (by ext ω; simp [Measure.real, hCE ω])), ?_⟩
  rw [almostSureEq_iff, C.intervene_obs, C.toCausalSpace.interveneObs_apply U Q hSD]; simp [hCE _]

/-- **Preservation of causal synchronisation (sub-$\sigma$-algebra corollary)**: if
`mF₁, mF₂ ≤ MeasurableSpace.pi` are causally synchronised on $\mathscr{H}_U$ in `C`, then they are
synchronised (`SigmaSynchronised`) under `(C.intervene U Q).obs`. -/
theorem prop_synchronisation_preserved_subsigma (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {mF₁ mF₂ : MeasurableSpace (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)}
    (hmF₁ : mF₁ ≤ MeasurableSpace.pi) (hmF₂ : mF₂ ≤ MeasurableSpace.pi)
    (hsync : CausallySynchronised C.toCausalSpace U mF₁ mF₂) :
    SigmaSynchronised mF₁ mF₂ (C.intervene U Q).obs := by
  rw [causallySynchronised_iff, causallyDeterminedBy_iff, causallyDeterminedBy_iff] at hsync
  refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨B, hB, hAB⟩ := hsync.1 hA
    exact ⟨B, hB, (prop_synchronisation_preserved_event C U Q (hmF₁ A hA) (hmF₂ B hB) hAB).2⟩
  · obtain ⟨A, hA, hBA⟩ := hsync.2 hB
    exact ⟨A, hA, (prop_synchronisation_preserved_event C U Q (hmF₂ B hB) (hmF₁ A hA) hBA).2⟩

/-- **Preservation of world synchronisation**: if `C.WorldsCausallySynchronised U` holds, then the
factual and counterfactual worlds are synchronised after intervening on $\mathscr{H}_U$ via `Q`. -/
theorem prop_synchronisation_preserved_worlds (C : CounterfactualCausalSpace EF ECF)
    (U : Set (TF ⊕ TCF)) (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] (hsync : C.WorldsCausallySynchronised U) :
    SigmaSynchronised (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF)
        (C.intervene U Q).obs ∧
      (C.intervene U Q).toCounterfactualProbSpace.WorldsSynchronised := by
  rw [CounterfactualCausalSpace.worldsCausallySynchronised_iff] at hsync
  have h := prop_synchronisation_preserved_subsigma C U Q
    (causalFactualSigma_le_pi EF ECF) (causalCounterfactualSigma_le_pi EF ECF) hsync
  exact ⟨h, ((C.intervene U Q).toCounterfactualProbSpace_worldsSynchronised_iff).mpr h⟩

end PreservationTheorems

/-! ### 5. Clamp-and-Resample Causal Independence and Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma measurable_patchConfig_world {TF : Type u₁} {TCF : Type u₂}
    {EF : TF → Type v} {ECF : TCF → Type v} [∀ t, MeasurableSpace (EF t)]
    [∀ t, MeasurableSpace (ECF t)] (W U : Set (TF ⊕ TCF))
    (ω : ∀ s : TF ⊕ TCF, Sum.elim EF ECF s) :
    @Measurable _ _ (cylinderEvents W) (cylinderEvents W) (patchConfig U ω) := by
  rw [measurable_cylinderEvents_iff]; intro s hsW; by_cases hsU : s ∈ U
  · rw [show (fun ω' : ∀ r, Sum.elim EF ECF r ↦ patchConfig U ω ω' s) = fun _ ↦ ω s from
      funext fun ω' ↦ patchConfig_of_mem ω ω' hsU]
    exact @measurable_const _ _ _ (cylinderEvents W) (ω s)
  · rw [show (fun ω' : ∀ r, Sum.elim EF ECF r ↦ patchConfig U ω ω' s) = fun ω' ↦ ω' s from
      funext fun ω' ↦ patchConfig_of_notMem ω ω' hsU]
    exact measurable_cylinderEvent_apply hsW

/-- In `P.toCounterfactualCausalSpace`, observational world independence `P.WorldsIndep` implies
`WorldsCausallyIndep U` on every intervention set `U`. -/
theorem CounterfactualProbSpace.WorldsIndep.worldsCausallyIndep_toCounterfactualCausalSpace
    {TF : Type u₁} {TCF : Type u₂} {EF : TF → Type v} {ECF : TCF → Type v}
    [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]
    {P : CounterfactualProbSpace (∀ t : TF, EF t) (∀ t : TCF, ECF t)}
    (hP : P.WorldsIndep) (U : Set (TF ⊕ TCF)) :
    P.toCounterfactualCausalSpace.WorldsCausallyIndep U := by
  let C := P.toCounterfactualCausalSpace
  have hP₀ : @Indep _ (causalFactualSigma EF ECF) (causalCounterfactualSigma EF ECF)
      MeasurableSpace.pi C.obs := by
    rw [← C.toCounterfactualProbSpace_worldsIndep_iff,
      CounterfactualProbSpace.toCounterfactualCausalSpace_toCounterfactualProbSpace]; exact hP
  rw [CounterfactualCausalSpace.worldsCausallyIndep_iff, CausalSpace.causallyIndep_iff]
  intro A hA B hB ω
  have hAm := causalFactualSigma_le_pi EF ECF A hA
  have hBm := causalCounterfactualSigma_le_pi EF ECF B hB
  have hmp := CounterfactualCausalSpace.measurable_patchConfig_pi U ω
  change (CausalSpace.ofObs C.obs).kernel U ω (A ∩ B) =
    (CausalSpace.ofObs C.obs).kernel U ω A * (CausalSpace.ofObs C.obs).kernel U ω B
  rw [CausalSpace.ofObs_kernel_apply, Measure.map_apply hmp (hAm.inter hBm),
    Measure.map_apply hmp hAm, Measure.map_apply hmp hBm, Set.preimage_inter]
  exact (Indep_iff _ _ C.obs).mp hP₀ _ _
    (measurable_patchConfig_world (factualCoords TF TCF) U ω hA)
    (measurable_patchConfig_world (counterfactualCoords TF TCF) U ω hB)

private noncomputable def liftUnitProbSpace {ΩF ΩCF : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace ΩCF] (P : CounterfactualProbSpace ΩF ΩCF) :
    CounterfactualProbSpace (Unit → ΩF) (Unit → ΩCF) :=
  let e :=
    (MeasurableEquiv.funUnique Unit ΩF).symm.prodCongr (MeasurableEquiv.funUnique Unit ΩCF).symm
  ⟨P.obs.map e, ⟨by rw [Measure.map_apply e.measurable .univ, Set.preimage_univ, measure_univ]⟩⟩
private lemma liftUnitProbSpace_worldsIndep_iff {ΩF ΩCF : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace ΩCF] (P : CounterfactualProbSpace ΩF ΩCF) :
    (liftUnitProbSpace P).WorldsIndep ↔ P.WorldsIndep := by
  let eF := (MeasurableEquiv.funUnique Unit ΩF).symm
  let eCF := (MeasurableEquiv.funUnique Unit ΩCF).symm
  let e := eF.prodCongr eCF
  have hrect : ∀ (A : Set (Unit → ΩF)) (B : Set (Unit → ΩCF)), MeasurableSet A → MeasurableSet B →
      (liftUnitProbSpace P).obs (A ×ˢ B) = P.obs ((eF ⁻¹' A) ×ˢ (eCF ⁻¹' B)) := fun A B hA hB ↦ by
    change (P.obs.map e) (A ×ˢ B) = _; rw [Measure.map_apply e.measurable (hA.prod hB)]; rfl
  rw [CounterfactualProbSpace.worldsIndep_iff_forall_prod,
    CounterfactualProbSpace.worldsIndep_iff_forall_prod]
  refine ⟨fun h s hs t ht ↦ ?_, fun h A hA B hB ↦ ?_⟩
  · have hA := eF.symm.measurable hs; have hB := eCF.symm.measurable ht; have hAB := h hA hB
    rw [← (liftUnitProbSpace P).obs_prod_univ hA, ← (liftUnitProbSpace P).obs_univ_prod hB,
      hrect _ _ hA hB, hrect _ _ hA .univ, hrect _ _ .univ hB,
      show eF ⁻¹' (eF.symm ⁻¹' s) = s by ext x; simp,
      show eCF ⁻¹' (eCF.symm ⁻¹' t) = t by ext y; simp, Set.preimage_univ, Set.preimage_univ,
      P.obs_prod_univ hs, P.obs_univ_prod ht] at hAB; exact hAB
  · rw [← (liftUnitProbSpace P).obs_prod_univ hA, ← (liftUnitProbSpace P).obs_univ_prod hB,
      hrect _ _ hA hB, hrect _ _ hA .univ, hrect _ _ .univ hB, Set.preimage_univ,
      Set.preimage_univ, P.obs_prod_univ (eF.measurable hA), P.obs_univ_prod (eCF.measurable hB)]
    exact h (eF.measurable hA) (eCF.measurable hB)
private lemma isProbabilityMeasure_trim_cyl {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : @Measure Ω m₀) [@IsProbabilityMeasure Ω m₀ μ] :
    @IsProbabilityMeasure Ω m (μ.trim hm) :=
  ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ Ω m), measure_univ]⟩

/-- Concrete clamp-and-resample counterfactual causal space for two independent unbiased coins. -/
noncomputable def coinIndepCausalSpace :
    CounterfactualCausalSpace (fun _ : Unit ↦ CoinSide) (fun _ : Unit ↦ CoinSide) :=
  (liftUnitProbSpace coinIndepSpace).toCounterfactualCausalSpace
/-- Concrete clamp-and-resample counterfactual causal space for two synchronised unbiased coins. -/
noncomputable def coinSyncCausalSpace :
    CounterfactualCausalSpace (fun _ : Unit ↦ CoinSide) (fun _ : Unit ↦ CoinSide) :=
  (liftUnitProbSpace coinSyncSpace).toCounterfactualCausalSpace

private abbrev CoinUnit := fun _ : Unit ↦ CoinSide
private abbrev CoinCfg := ∀ s : Unit ⊕ Unit, Sum.elim CoinUnit CoinUnit s
private lemma not_worldsCausallySynchronised_coin_univ
    (C : CounterfactualCausalSpace CoinUnit CoinUnit) :
    ¬ C.WorldsCausallySynchronised Set.univ := by
  have hm : @Measurable CoinCfg CoinSide (cylinderEvents (Set.univ ∩ factualCoords Unit Unit)) _
      (fun ω ↦ ω (.inl ())) :=
    measurable_cylinderEvent_apply (i := (Sum.inl () : Unit ⊕ Unit)) ⟨trivial, (), rfl⟩
  let ω₁ : CoinCfg | .inl _ => .heads | .inr _ => .heads
  let ω₀ : CoinCfg | .inl _ => .tails | .inr _ => .tails
  exact not_worldsCausallySynchronised_of_nontrivial_factual C Set.univ
    (hm (MeasurableSet.of_discrete (s := ({CoinSide.heads} : Set CoinSide))))
    (ω₁ := ω₁) (ω₀ := ω₀) rfl (fun h ↦ CoinSide.noConfusion h)

/-- Non-degenerate intended-domain witness for `WorldsCausallyIndep`,
`prop_independence_preserved_worlds`, and `not_worldsCausallySynchronised_of_nontrivial_factual` on
`coinIndepCausalSpace` under a full cross-world stochastic intervention `Set.univ`. -/
theorem coinIndepCausalSpace_nonvacuity :
    coinIndepCausalSpace.WorldsCausallyIndep Set.univ ∧
      ¬ coinIndepCausalSpace.WorldsCausallySynchronised Set.univ ∧
      ∃ Q : @Measure
          (∀ s : Unit ⊕ Unit, Sum.elim (fun _ : Unit ↦ CoinSide) (fun _ : Unit ↦ CoinSide) s)
          (cylinderEvents Set.univ),
        ∃ _ : @IsProbabilityMeasure _ (cylinderEvents Set.univ) Q,
          @Indep _ (cylinderEvents (Set.univ ∩ factualCoords Unit Unit))
            (cylinderEvents (Set.univ ∩ counterfactualCoords Unit Unit))
            (cylinderEvents Set.univ) Q ∧
          (coinIndepCausalSpace.intervene Set.univ Q).toCounterfactualProbSpace.WorldsIndep := by
  have hindP := (liftUnitProbSpace_worldsIndep_iff coinIndepSpace).mpr coinIndepSpace_properties.1
  have hci := hindP.worldsCausallyIndep_toCounterfactualCausalSpace Set.univ
  let Q := coinIndepCausalSpace.obs.trim (cylinderEvents_le_pi (Δ := Set.univ))
  have hQprob : @IsProbabilityMeasure _ (cylinderEvents Set.univ) Q :=
    isProbabilityMeasure_trim_cyl cylinderEvents_le_pi coinIndepCausalSpace.obs
  have hQind : @Indep _ (cylinderEvents (Set.univ ∩ factualCoords Unit Unit))
      (cylinderEvents (Set.univ ∩ counterfactualCoords Unit Unit)) (cylinderEvents Set.univ) Q := by
    have hobs_ind : @Indep _ (causalFactualSigma CoinUnit CoinUnit)
        (causalCounterfactualSigma CoinUnit CoinUnit)
        MeasurableSpace.pi coinIndepCausalSpace.obs := by
      rw [← coinIndepCausalSpace.toCounterfactualProbSpace_worldsIndep_iff]
      dsimp only [coinIndepCausalSpace]
      rwa [CounterfactualProbSpace.toCounterfactualCausalSpace_toCounterfactualProbSpace]
    rw [Set.univ_inter, Set.univ_inter, Indep_iff]; intro A B hA hB; dsimp only [Q]
    have hAm := cylinderEvents_mono (Set.subset_univ _) A hA
    have hBm := cylinderEvents_mono (Set.subset_univ _) B hB
    rw [trim_measurableSet_eq cylinderEvents_le_pi (hAm.inter hBm),
      trim_measurableSet_eq cylinderEvents_le_pi hAm,
      trim_measurableSet_eq cylinderEvents_le_pi hBm]
    exact (Indep_iff _ _ _).mp hobs_ind A B hA hB
  exact ⟨hci, not_worldsCausallySynchronised_coin_univ coinIndepCausalSpace, Q, hQprob, hQind,
    (prop_independence_preserved_worlds coinIndepCausalSpace Set.univ Q hQind hci).2⟩

/-- Non-degenerate intended-domain witness for `WorldsCausallySynchronised` (on `∅`, while
non-independent), `prop_synchronisation_preserved_worlds`, and loss of full-world causal
synchronisation on `Set.univ` for `coinSyncCausalSpace`. -/
theorem coinSyncCausalSpace_nonvacuity :
    coinSyncCausalSpace.WorldsCausallySynchronised ∅ ∧
      ¬ coinSyncCausalSpace.WorldsCausallyIndep ∅ ∧
      ¬ coinSyncCausalSpace.WorldsCausallySynchronised Set.univ ∧
      ∃ Q₀ : @Measure
          (∀ s : Unit ⊕ Unit, Sum.elim (fun _ : Unit ↦ CoinSide) (fun _ : Unit ↦ CoinSide) s)
          (cylinderEvents ∅),
        ∃ _ : @IsProbabilityMeasure _ (cylinderEvents ∅) Q₀,
          (coinSyncCausalSpace.intervene ∅ Q₀).toCounterfactualProbSpace.WorldsSynchronised := by
  have hcsync : coinSyncCausalSpace.WorldsCausallySynchronised ∅ := by
    rw [CounterfactualCausalSpace.worldsCausallySynchronised_iff, causallySynchronised_empty_iff,
      ← coinSyncCausalSpace.toCounterfactualProbSpace_worldsSynchronised_iff]
    dsimp only [coinSyncCausalSpace]
    rw [CounterfactualProbSpace.toCounterfactualCausalSpace_toCounterfactualProbSpace]
    let e := (MeasurableEquiv.funUnique Unit CoinSide).symm.prodCongr
      (MeasurableEquiv.funUnique Unit CoinSide).symm
    refine CounterfactualProbSpace.worldsSynchronised_of_offDiag_eq_zero ?_
    have heq : {ω : (Unit → CoinSide) × (Unit → CoinSide) | ω.1 ≠ ω.2} =
        e.symm ⁻¹' {p : CoinSide × CoinSide | p.1 ≠ p.2} := by
      ext ⟨f, g⟩; change f ≠ g ↔ f () ≠ g (); rw [ne_eq, funext_iff]
      exact ⟨fun h h0 ↦ h fun ⟨⟩ ↦ h0, fun h hall ↦ h (hall ())⟩
    change (coinSyncSpace.obs.map e) {ω | ω.1 ≠ ω.2} = 0
    rw [heq, Measure.map_apply e.measurable (e.symm.measurable .of_discrete), Set.preimage_preimage]
    have hsub : {p : CoinSide × CoinSide | p.1 ≠ p.2} ⊆
        ({(.heads, .tails), (.tails, .heads)} : Set (CoinSide × CoinSide)) := by
      rintro ⟨u, v⟩ huv; cases u <;> cases v <;> simp at huv ⊢
    refine measure_mono_null hsub ?_; rw [Set.insert_eq, measure_union_null_iff]
    refine ⟨?_, ?_⟩ <;>
      · rw [coinSyncSpace_obs_singleton, show coinSyncGrid _ _ = 0 from rfl]; norm_num
  have hncind : ¬ coinSyncCausalSpace.WorldsCausallyIndep ∅ := by
    rw [CounterfactualCausalSpace.worldsCausallyIndep_iff, CausalSpace.causallyIndep_iff]; intro h
    have hobs : @Indep _ (causalFactualSigma CoinUnit CoinUnit)
        (causalCounterfactualSigma CoinUnit CoinUnit)
        MeasurableSpace.pi coinSyncCausalSpace.obs := by
      rw [Indep_iff]; intro A B hA hB
      obtain ⟨ω₀⟩ := coinSyncCausalSpace.toCausalSpace.nonempty_space
      have h₀ := h hA hB ω₀; rwa [coinSyncCausalSpace.toCausalSpace.kernel_empty_apply] at h₀
    rw [← coinSyncCausalSpace.toCounterfactualProbSpace_worldsIndep_iff] at hobs
    dsimp only [coinSyncCausalSpace] at hobs
    rw [CounterfactualProbSpace.toCounterfactualCausalSpace_toCounterfactualProbSpace,
      liftUnitProbSpace_worldsIndep_iff] at hobs; exact coinSyncSpace_properties.2.1 hobs
  let Q₀ := coinSyncCausalSpace.obs.trim (cylinderEvents_le_pi (Δ := (∅ : Set (Unit ⊕ Unit))))
  have hQ₀prob : @IsProbabilityMeasure _ (cylinderEvents ∅) Q₀ :=
    isProbabilityMeasure_trim_cyl cylinderEvents_le_pi coinSyncCausalSpace.obs
  exact ⟨hcsync, hncind, not_worldsCausallySynchronised_coin_univ coinSyncCausalSpace, Q₀,
    hQ₀prob, (prop_synchronisation_preserved_worlds coinSyncCausalSpace ∅ Q₀ hcsync).2⟩

end NonVacuityWitnesses
end Papers.arxiv_2601_00507
