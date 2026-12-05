module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, João Marcos, Rodrigo
   Stefanes, "Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic
   First-Order Logic", arXiv:2606.31879 (arXiv:2606.31879v1),
   https://arxiv.org/abs/2606.31879v1, DOI: https://doi.org/10.4204/EPTCS.447.26. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31879.Bisimulation
public import Papers.arxiv_2606_31879.Saturation

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Van Benthem-Style Characterization Theorem for Intuitionistic Modal Logic `IK`

This module formalizes Section 7 (`\label{sec:vbtheorem}`, `AiML.tex:1256-1374`) of Jim de Groot,
João Marcos, and Rodrigo Stefanes, *"Intuitionistic K is a Bisimulation-Invariant Fragment of
Intuitionistic First-Order Logic"* (`arXiv:2606.31879v1`, EPTCS 447, 2026, pp. 464–483), under
standard Lean axioms:

- `IK`-bisimulation invariance (`IsIKBisimulationInvariant`, `AiML.tex:1263-1274`) for formulas in
  `IFOLFormula (kripkeLanguage K) Var`, together with world-local one-variable equivalence across
  arbitrary assignments evaluating `x` in the local world domain (`DomainLocalEquivalent`).
- Modal consequence sets `modalConsequences` ($\mathrm{MOC}(\alpha)$, `AiML.tex:1302-1304`),
  entailment $\mathrm{MOC}(\alpha) \models_{\mathrm{loc}} \alpha(x)$ via compactness, elementary
  ultrapower embeddings into $\omega$-saturated structures, induced modal saturation, and the
  Hennessy–Milner theorem (`locEntails1_modalConsequences`, `AiML.tex:1311-1372`), culminating in
  the Van Benthem characterization theorems `van_benthem_ik_locEquivalent1` and `van_benthem_ik`
  (`AiML.tex:1276-1373`).
- A compiling counterexample on genuine expanding-domain `ILStructure`s over countable `K` and `Var`
  (`expandingDomainCounterexampleFormula`,
  `not_exists_logicallyEquivalent_standardTranslation_expandingDomain`,
  `exists_ikBisimulationInvariant_not_logicallyEquivalent_st`) showing why
  equivalence in Section 7 must be evaluated world-locally on `d ∈ M.dom u` (`DomainLocalEquivalent`
  / `LocEquivalent1`) rather than across arbitrary global assignments `ρ : Var → D` outside
  `M.dom u` (`LogicallyEquivalent`), together with non-degenerate positive and negative
  intended-domain witnesses for `van_benthem_ik`.

## Main declarations

- `Papers.arxiv_2606_31879.IsIKBisimulationInvariant`,
  `Papers.arxiv_2606_31879.DomainLocalEquivalent`,
  `Papers.arxiv_2606_31879.domainLocalEquivalent_iff_locEquivalent1`
- `Papers.arxiv_2606_31879.isIKBisimulationInvariant_of_locEquivalent1_standardTranslation`,
  `Papers.arxiv_2606_31879.isIKBisimulationInvariant_of_domainLocalEquivalent_standardTranslation`
- `Papers.arxiv_2606_31879.isIKBisimulationInvariant_of_logicallyEquivalent_standardTranslation`,
  `Papers.arxiv_2606_31879.modalConsequences`,
  `Papers.arxiv_2606_31879.locEntails1_modalConsequences`,
  `Papers.arxiv_2606_31879.van_benthem_ik_locEquivalent1`,
  `Papers.arxiv_2606_31879.van_benthem_ik`
- `Papers.arxiv_2606_31879.expandingDomainCounterexampleFormula`,
  `Papers.arxiv_2606_31879.isIKBisimulationInvariant_expandingDomainCounterexampleFormula`,
  `Papers.arxiv_2606_31879.not_exists_logicallyEquivalent_standardTranslation_expandingDomain`,
  `Papers.arxiv_2606_31879.exists_ikBisimulationInvariant_not_logicallyEquivalent_st`

## Source correspondence

- `AiML.tex` (`arXiv:2606.31879v1`):
  - Definition (`AiML.tex:1263-1274`): `IsIKBisimulationInvariant`,
    `isIKBisimulationInvariant_iff_forall_bisimulation`,
    `isIKBisimulationInvariant_iff_forall_assign`.
  - Theorem (`AiML.tex:1276-1373`): `DomainLocalEquivalent`, `modalConsequences`,
    `locEntails1_modalConsequences`,
    `exists_locEquivalent1_standardTranslation_of_isIKBisimulationInvariant`,
    `van_benthem_ik_locEquivalent1`, `van_benthem_ik`.

## Formalization Notes

Section 5 (`AiML.tex:909-917`) defines $\Gamma \models \Delta$ and logical equivalence across all
assignments $\rho : \mathrm{Var} \to D_{\mathfrak{M}}$, whereas Section 7 (`AiML.tex:1276-1280,
1335-1338`) implicitly restricts one-variable consequence and equivalence to local individuals
$d \in D_w$ (deducing $e \in D_v$ from $\Gamma(x) \cup \{\alpha(x)\} \not\models \Delta(x)$ at
`AiML.tex:1337`). On expanding-domain `\IL`-structures, the formula
$\alpha(x) \coloneqq (\forall y\, P(y)) \to P(x)$ has free variable $x$, is `IK`-bisimulation
invariant, and is world-locally equivalent (`DomainLocalEquivalent` / `LocEquivalent1`) to
$\mathrm{st}(x, \top)$, yet is not globally `LogicallyEquivalent` to $\mathrm{st}(x, \psi)$ for any
$\psi \in \mathcal{L}_{\Box\Diamond}$
(`not_exists_logicallyEquivalent_standardTranslation_expandingDomain`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_31879

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language

attribute [local instance] BirelationalStructure.isBirelationalFrame
universe u v z w

/-! ### `IK`-Bisimulation Invariance and World-Local One-Variable Equivalence -/

/-- A formula `φ : IFOLFormula (kripkeLanguage K) Var` is *invariant under `IK`-bisimulations*
in variable `x` (`AiML.tex:1263-1274`) if for every pair of `\IL`-structures `M` and `M'`, worlds
`u` and `u'`, and local individuals `d ∈ M.dom u` and `d' ∈ M'.dom u'`, whenever `(u, d)` and
`(u', d')` are linked by an `IK`-bisimulation between `M.inducedBirel` and `M'.inducedBirel`,
`M.ForcesAt1 u x d φ ↔ M'.ForcesAt1 u' x d' φ`. -/
def IsIKBisimulationInvariant {K : Type u} {Var : Type z} (x : Var)
    (φ : IFOLFormula (kripkeLanguage K) Var) : Prop :=
  ∀ ⦃W D W' D' : Type (max u z w)⦄ [PartialOrder W] [PartialOrder W']
    (M : ILStructure (kripkeLanguage K) W D) (M' : ILStructure (kripkeLanguage K) W' D')
    (u : W) (u' : W') (d : D) (hd : d ∈ M.dom u) (d' : D') (hd' : d' ∈ M'.dom u'),
    ILIKBisimilar M ⟨u, d, hd⟩ M' ⟨u', d', hd'⟩ →
      (M.ForcesAt1 u x d φ ↔ M'.ForcesAt1 u' x d' φ)

lemma isIKBisimulationInvariant_def {K : Type u} {Var : Type z} (x : Var)
    (φ : IFOLFormula (kripkeLanguage K) Var) :
    IsIKBisimulationInvariant.{u, z, w} x φ =
      ∀ ⦃W D W' D' : Type (max u z w)⦄ [PartialOrder W] [PartialOrder W']
        (M : ILStructure (kripkeLanguage K) W D) (M' : ILStructure (kripkeLanguage K) W' D')
        (u : W) (u' : W') (d : D) (hd : d ∈ M.dom u) (d' : D') (hd' : d' ∈ M'.dom u'),
        ILIKBisimilar M ⟨u, d, hd⟩ M' ⟨u', d', hd'⟩ →
          (M.ForcesAt1 u x d φ ↔ M'.ForcesAt1 u' x d' φ) := by rfl

theorem isIKBisimulationInvariant_iff {K : Type u} {Var : Type z} {x : Var}
    {φ : IFOLFormula (kripkeLanguage K) Var} :
    IsIKBisimulationInvariant.{u, z, w} x φ ↔
      ∀ ⦃W D W' D' : Type (max u z w)⦄ [PartialOrder W] [PartialOrder W']
        (M : ILStructure (kripkeLanguage K) W D) (M' : ILStructure (kripkeLanguage K) W' D')
        (u : W) (u' : W') (d : D) (hd : d ∈ M.dom u) (d' : D') (hd' : d' ∈ M'.dom u'),
        ILIKBisimilar M ⟨u, d, hd⟩ M' ⟨u', d', hd'⟩ →
          (M.ForcesAt1 u x d φ ↔ M'.ForcesAt1 u' x d' φ) := by rfl

/-- Characterization of `IsIKBisimulationInvariant` quantifying directly over explicit relations
`Z : SetRel (InducedWorld M) (InducedWorld M')` satisfying `IsIKBisimulation`. -/
theorem isIKBisimulationInvariant_iff_forall_bisimulation {K : Type u} {Var : Type z} {x : Var}
    {φ : IFOLFormula (kripkeLanguage K) Var} :
    IsIKBisimulationInvariant.{u, z, w} x φ ↔
      ∀ ⦃W D W' D' : Type (max u z w)⦄ [PartialOrder W] [PartialOrder W']
        (M : ILStructure (kripkeLanguage K) W D) (M' : ILStructure (kripkeLanguage K) W' D')
        (u : W) (u' : W') (d : D) (hd : d ∈ M.dom u) (d' : D') (hd' : d' ∈ M'.dom u')
        (Z : SetRel (InducedWorld M) (InducedWorld M')),
        IsIKBisimulation M.inducedBirel M'.inducedBirel Z →
        (⟨u, d, hd⟩, ⟨u', d', hd'⟩) ∈ Z →
          (M.ForcesAt1 u x d φ ↔ M'.ForcesAt1 u' x d' φ) := by
  rw [isIKBisimulationInvariant_iff]
  refine ⟨fun h W D W' D' _ _ M M' u u' d hd d' hd' Z hZ hmem ↦
    h M M' u u' d hd d' hd' (ilIKBisimilar_iff.mpr (ikBisimilar_iff.mpr ⟨Z, hZ, hmem⟩)),
    fun h W D W' D' _ _ M M' u u' d hd d' hd' hbisim ↦ ?_⟩
  obtain ⟨Z, hZ, hmem⟩ := ikBisimilar_iff.mp (ilIKBisimilar_iff.mp hbisim)
  exact h M M' u u' d hd d' hd' Z hZ hmem

/-- When `φ.freeVars ⊆ {x}`, `IsIKBisimulationInvariant x φ` is equivalent to invariance across
arbitrary assignments `ρ, ρ'` mapping `x` to `IK`-bisimilar local individuals. -/
theorem isIKBisimulationInvariant_iff_forall_assign {K : Type u} {Var : Type z} {x : Var}
    {φ : IFOLFormula (kripkeLanguage K) Var} (hφ : φ.freeVars ⊆ {x}) :
    IsIKBisimulationInvariant.{u, z, w} x φ ↔
      ∀ ⦃W D W' D' : Type (max u z w)⦄ [PartialOrder W] [PartialOrder W']
        (M : ILStructure (kripkeLanguage K) W D) (M' : ILStructure (kripkeLanguage K) W' D')
        (u : W) (u' : W') (ρ : Var → D) (hρ : ρ x ∈ M.dom u)
        (ρ' : Var → D') (hρ' : ρ' x ∈ M'.dom u'),
        ILIKBisimilar M ⟨u, ρ x, hρ⟩ M' ⟨u', ρ' x, hρ'⟩ →
          (M.Forces u ρ φ ↔ M'.Forces u' ρ' φ) := by
  rw [isIKBisimulationInvariant_iff]
  refine ⟨fun h W D W' D' _ _ M M' u u' ρ hρ ρ' hρ' hbisim ↦ ?_,
    fun h W D W' D' _ _ M M' u u' d hd d' hd' hbisim ↦ ?_⟩
  · rw [ILStructure.forces_eq_forcesAt1_of_freeVars_subset hφ rfl,
      ILStructure.forces_eq_forcesAt1_of_freeVars_subset hφ rfl]
    exact h M M' u u' (ρ x) hρ (ρ' x) hρ' hbisim
  · rw [ILStructure.forcesAt1_eq_forces_const, ILStructure.forcesAt1_eq_forces_const]
    exact h M M' u u' (fun _ ↦ d) hd (fun _ ↦ d') hd' hbisim

/-- World-local logical equivalence of `φ` and `ψ` in variable `x`: across all `\IL`-structures
`M`, worlds `u`, and assignments `ρ : Var → D` with `ρ x ∈ M.dom u`,
`M.Forces u ρ φ ↔ M.Forces u ρ ψ`. -/
def DomainLocalEquivalent {L : Language.{u, v}} {Var : Type z} (x : Var)
    (φ ψ : IFOLFormula L Var) : Prop :=
  ∀ ⦃W D : Type (max u v z w)⦄ [PartialOrder W]
    (M : ILStructure L W D) (u : W) (ρ : Var → D),
    ρ x ∈ M.dom u → (M.Forces u ρ φ ↔ M.Forces u ρ ψ)

lemma domainLocalEquivalent_def {L : Language.{u, v}} {Var : Type z} (x : Var)
    (φ ψ : IFOLFormula L Var) :
    DomainLocalEquivalent.{u, v, z, w} x φ ψ =
      ∀ ⦃W D : Type (max u v z w)⦄ [PartialOrder W]
        (M : ILStructure L W D) (u : W) (ρ : Var → D),
        ρ x ∈ M.dom u → (M.Forces u ρ φ ↔ M.Forces u ρ ψ) := by rfl

theorem domainLocalEquivalent_iff {L : Language.{u, v}} {Var : Type z} {x : Var}
    {φ ψ : IFOLFormula L Var} :
    DomainLocalEquivalent.{u, v, z, w} x φ ψ ↔
      ∀ ⦃W D : Type (max u v z w)⦄ [PartialOrder W]
        (M : ILStructure L W D) (u : W) (ρ : Var → D),
        ρ x ∈ M.dom u → (M.Forces u ρ φ ↔ M.Forces u ρ ψ) := by rfl

/-- Global logical equivalence implies `DomainLocalEquivalent` for every variable `x`. -/
theorem LogicallyEquivalent.domainLocalEquivalent {L : Language.{u, v}} {Var : Type z} (x : Var)
    {φ ψ : IFOLFormula L Var} (h : LogicallyEquivalent.{u, v, z, w} φ ψ) :
    DomainLocalEquivalent.{u, v, z, w} x φ ψ :=
  fun _ _ _ M u ρ _ ↦ (logicallyEquivalent_iff.mp h) M u ρ

/-- `DomainLocalEquivalent` implies `LocEquivalent1` by evaluating on constant assignments. -/
theorem DomainLocalEquivalent.locEquivalent1 {L : Language.{u, v}} {Var : Type z} {x : Var}
    {φ ψ : IFOLFormula L Var} (h : DomainLocalEquivalent.{u, v, z, w} x φ ψ) :
    LocEquivalent1.{u, v, z, w} x φ ψ := by
  rw [locEquivalent1_iff]
  intro W D _ M u d hd
  rw [ILStructure.forcesAt1_eq_forces_const, ILStructure.forcesAt1_eq_forces_const]
  exact h M u (fun _ ↦ d) hd

/-- For formulas whose free variables lie in `{x}`, `DomainLocalEquivalent x φ ψ` coincides with
`LocEquivalent1 x φ ψ`. -/
theorem domainLocalEquivalent_iff_locEquivalent1 {L : Language.{u, v}} {Var : Type z} {x : Var}
    {φ ψ : IFOLFormula L Var} (hφ : φ.freeVars ⊆ {x}) (hψ : ψ.freeVars ⊆ {x}) :
    DomainLocalEquivalent.{u, v, z, w} x φ ψ ↔ LocEquivalent1.{u, v, z, w} x φ ψ := by
  refine ⟨DomainLocalEquivalent.locEquivalent1, fun h W D _ M u ρ hρ ↦ ?_⟩
  rw [ILStructure.forces_eq_forcesAt1_of_freeVars_subset hφ rfl,
    ILStructure.forces_eq_forcesAt1_of_freeVars_subset hψ rfl]
  exact (locEquivalent1_iff.mp h) M u (ρ x) hρ

/-! ### Modal Consequences $\mathrm{MOC}(\alpha)$ and the Van Benthem Characterization Theorem -/

/-- Easy direction of the Van Benthem theorem (`AiML.tex:1282-1297`): any formula world-locally
equivalent (`LocEquivalent1`) to `standardTranslation x ψ` is invariant under `IK`-bisimulations. -/
theorem isIKBisimulationInvariant_of_locEquivalent1_standardTranslation
    {K : Type u} {Var : Type z} [Nontrivial Var] {x : Var}
    {α : IFOLFormula (kripkeLanguage K) Var} {ψ : IntModalFormula K}
    (heq : LocEquivalent1.{0, u, z, w} x α (standardTranslation x ψ)) :
    IsIKBisimulationInvariant.{u, z, w} x α := by
  intro W D W' D' _ _ M M' u u' d hd d' hd' hbisim
  have hM := (locEquivalent1_iff.mp heq) M u d hd
  have hM' := (locEquivalent1_iff.mp heq) M' u' d' hd'
  rw [hM, hM', M.forcesAt1_standardTranslation_iff_inducedBirel hd x ψ,
    M'.forcesAt1_standardTranslation_iff_inducedBirel hd' x ψ]
  exact IKBisimilar.forces_iff (ilIKBisimilar_iff.mp hbisim) ψ

/-- Any formula satisfying `DomainLocalEquivalent x α (standardTranslation x ψ)` is invariant
under `IK`-bisimulations. -/
theorem isIKBisimulationInvariant_of_domainLocalEquivalent_standardTranslation
    {K : Type u} {Var : Type z} [Nontrivial Var] {x : Var}
    {α : IFOLFormula (kripkeLanguage K) Var} {ψ : IntModalFormula K}
    (heq : DomainLocalEquivalent.{0, u, z, w} x α (standardTranslation x ψ)) :
    IsIKBisimulationInvariant.{u, z, w} x α :=
  isIKBisimulationInvariant_of_locEquivalent1_standardTranslation heq.locEquivalent1

/-- Any formula globally `LogicallyEquivalent` to `standardTranslation x ψ` is invariant under
`IK`-bisimulations. -/
theorem isIKBisimulationInvariant_of_logicallyEquivalent_standardTranslation
    {K : Type u} {Var : Type z} [Nontrivial Var] {x : Var}
    {α : IFOLFormula (kripkeLanguage K) Var} {ψ : IntModalFormula K}
    (heq : LogicallyEquivalent.{0, u, z, w} α (standardTranslation x ψ)) :
    IsIKBisimulationInvariant.{u, z, w} x α :=
  isIKBisimulationInvariant_of_locEquivalent1_standardTranslation heq.locEquivalent1

/-- Modal consequence set $\mathrm{MOC}(\alpha) = \{\mathrm{st}(x, \varphi) \mid \varphi \in
\mathcal{L}_{\Box\Diamond} \text{ and } \alpha(x) \models_{\mathrm{loc}} \mathrm{st}(x, \varphi)\}$
(`AiML.tex:1302-1304`). -/
def modalConsequences {K : Type u} {Var : Type z} [Nontrivial Var] (x : Var)
    (α : IFOLFormula (kripkeLanguage K) Var) : Set (IFOLFormula (kripkeLanguage K) Var) :=
  {γ | ∃ φ : IntModalFormula K,
    LocEntails1.{0, u, z, w} x {α} {standardTranslation x φ} ∧ standardTranslation x φ = γ}

lemma modalConsequences_def {K : Type u} {Var : Type z} [Nontrivial Var] (x : Var)
    (α : IFOLFormula (kripkeLanguage K) Var) :
    modalConsequences.{u, z, w} x α =
      {γ | ∃ φ : IntModalFormula K,
        LocEntails1.{0, u, z, w} x {α} {standardTranslation x φ} ∧
          standardTranslation x φ = γ} := by rfl

@[simp, grind =]
theorem mem_modalConsequences_iff {K : Type u} {Var : Type z} [Nontrivial Var] {x : Var}
    {α γ : IFOLFormula (kripkeLanguage K) Var} :
    γ ∈ modalConsequences.{u, z, w} x α ↔
      ∃ φ : IntModalFormula K,
        LocEntails1.{0, u, z, w} x {α} {standardTranslation x φ} ∧
          standardTranslation x φ = γ := by rfl

private lemma exists_modal_list_of_finite_image {K : Type u} {Var : Type z} [Nontrivial Var]
    {x : Var} {S : Set (IFOLFormula (kripkeLanguage K) Var)} (hfin : S.Finite)
    {P : IntModalFormula K → Prop}
    (hS : ∀ γ ∈ S, ∃ φ : IntModalFormula K, P φ ∧ standardTranslation x φ = γ) :
    ∃ l : List (IntModalFormula K),
      (∀ φ ∈ l, P φ) ∧ ∀ γ ∈ S, ∃ φ ∈ l, standardTranslation x φ = γ := by
  classical
  refine Set.Finite.induction_on S hfin (fun _ ↦ ⟨[], by simp, by simp⟩) ?_ hS
  intro γ T _ _ ih hT
  obtain ⟨φ₀, hP₀, hφ₀⟩ := hT γ (Set.mem_insert γ T)
  obtain ⟨l, hlP, hlT⟩ := ih (fun δ hδ ↦ hT δ (Set.mem_insert_of_mem γ hδ))
  refine ⟨φ₀ :: l, fun φ hφ ↦ ?_, fun δ hδ ↦ ?_⟩
  · rcases List.mem_cons.mp hφ with rfl | hφ
    · exact hP₀
    · exact hlP φ hφ
  · rcases Set.mem_insert_iff.mp hδ with rfl | hδ
    · exact ⟨φ₀, List.mem_cons_self, hφ₀⟩
    · obtain ⟨φ, hφl, hφ⟩ := hlT δ hδ
      exact ⟨φ, List.mem_cons_of_mem φ₀ hφl, hφ⟩

/-- Core compactness-and-saturation step (`AiML.tex:1311-1372`): if `α` is invariant under
`IK`-bisimulations over countable `K` and `Var`, then `modalConsequences x α` world-locally
entails `{α}`. -/
theorem locEntails1_modalConsequences {K : Type u} {Var : Type z}
    [Countable K] [Countable Var] [Nontrivial Var] {x : Var}
    {α : IFOLFormula (kripkeLanguage K) Var}
    (hInv : IsIKBisimulationInvariant.{u, z, w} x α) :
    LocEntails1.{0, u, z, w} x (modalConsequences.{u, z, w} x α) {α} := by
  classical
  rw [locEntails1_def]
  intro W D _ M u d hsep_init
  obtain ⟨hd, hMOC, hnotα⟩ := ILStructure.separatesAt1_iff.mp hsep_init
  let Γ : Set (IFOLFormula (kripkeLanguage K) Var) :=
    {γ | ∃ φ : IntModalFormula K,
      M.ForcesAt1 u x d (standardTranslation x φ) ∧ standardTranslation x φ = γ}
  let Δ : Set (IFOLFormula (kripkeLanguage K) Var) :=
    {δ | ∃ ψ : IntModalFormula K,
      ¬ M.ForcesAt1 u x d (standardTranslation x ψ) ∧ standardTranslation x ψ = δ}
  have hNotEnt : ¬ LocEntails1.{0, u, z, w} x (Γ ∪ {α}) Δ := by
    intro hEnt
    obtain ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hΓ₀fin, hΔ₀fin, hEnt₀⟩ := locEntails1_compactness hEnt
    let Γ₁ : Set (IFOLFormula (kripkeLanguage K) Var) := Γ₀ \ {α}
    have hΓ₁_sub : Γ₁ ⊆ Γ := fun γ ⟨hγ₀, hne⟩ ↦
      (hΓ₀ hγ₀).resolve_right (Set.mem_singleton_iff.not.mp hne)
    have hΓ₀_sub : Γ₀ ⊆ Γ₁ ∪ {α} := fun γ hγ₀ ↦
      if h : γ = α then Or.inr (Set.mem_singleton_iff.mpr h) else Or.inl ⟨hγ₀, h⟩
    obtain ⟨lΦ, hlΦ_true, hlΦ_cov⟩ := exists_modal_list_of_finite_image hΓ₀fin.sdiff hΓ₁_sub
    obtain ⟨lΨ, hlΨ_false, hlΨ_cov⟩ := exists_modal_list_of_finite_image hΔ₀fin hΔ₀
    let χ : IntModalFormula K := (IntModalFormula.conjList lΦ).imp (.disjList lΨ)
    have hχ_ent : LocEntails1.{0, u, z, w} x {α} {standardTranslation x χ} := by
      rw [locEntails1_def]
      intro W₁ D₁ _ M₁ u₁ d₁ hsep₁
      obtain ⟨hd₁, hα₁, hnotχ₁⟩ := ILStructure.separatesAt1_iff.mp hsep₁
      have hα₁_f : M₁.ForcesAt1 u₁ x d₁ α := hα₁ α (Set.mem_singleton α)
      have hχ₁_f : ¬ M₁.ForcesAt1 u₁ x d₁ (standardTranslation x χ) :=
        hnotχ₁ _ (Set.mem_singleton _)
      rw [ILStructure.forcesAt1_eq_forces_const, standardTranslation_imp,
        standardTranslation_conjList, standardTranslation_disjList, ILStructure.forces_imp] at hχ₁_f
      push Not at hχ₁_f
      rcases hχ₁_f with ⟨u₂, hu₁u₂, hconj₂, hnotdisj₂⟩
      have hd₂ : d₁ ∈ M₁.dom u₂ := M₁.dom_mono hu₁u₂ hd₁
      have hα₂ : M₁.ForcesAt1 u₂ x d₁ α := hα₁_f.mono hu₁u₂
      have hsep₂ : M₁.SeparatesAt1 u₂ x d₁ Γ₀ Δ₀ := by
        rw [ILStructure.separatesAt1_iff]
        refine ⟨hd₂, fun γ hγ₀ ↦ ?_, fun δ hδ₀ hδf ↦ ?_⟩
        · rcases hΓ₀_sub hγ₀ with hγ₁ | rfl
          · obtain ⟨φ, hφl, rfl⟩ := hlΦ_cov γ hγ₁
            rw [ILStructure.forcesAt1_eq_forces_const]
            exact (ILStructure.forces_conjList M₁ u₂ _ _).mp hconj₂ _
              (List.mem_map_of_mem hφl)
          · exact hα₂
        · obtain ⟨ψ, hψl, rfl⟩ := hlΨ_cov δ hδ₀
          rw [ILStructure.forcesAt1_eq_forces_const] at hδf
          exact hnotdisj₂ ((ILStructure.forces_disjList M₁ u₂ _ _).mpr
            ⟨_, List.mem_map_of_mem hψl, hδf⟩)
      rw [locEntails1_def] at hEnt₀
      exact hEnt₀ M₁ u₂ d₁ hsep₂
    have hχ_mem : standardTranslation x χ ∈ modalConsequences.{u, z, w} x α :=
      ⟨χ, hχ_ent, rfl⟩
    have hχ_M : M.ForcesAt1 u x d (standardTranslation x χ) := hMOC _ hχ_mem
    rw [ILStructure.forcesAt1_eq_forces_const, standardTranslation_imp,
      standardTranslation_conjList, standardTranslation_disjList, ILStructure.forces_imp] at hχ_M
    have hconj_M : M.Forces u (fun _ ↦ d) (.conjList (lΦ.map (standardTranslation x))) := by
      rw [ILStructure.forces_conjList]
      intro γ hγ
      rcases List.mem_map.mp hγ with ⟨φ, hφl, rfl⟩
      exact (ILStructure.forcesAt1_eq_forces_const M u x d _).mp (hlΦ_true φ hφl)
    have hdisj_M := hχ_M le_rfl hconj_M
    rw [ILStructure.forces_disjList] at hdisj_M
    rcases hdisj_M with ⟨δ, hδ, hδ_M⟩
    rcases List.mem_map.mp hδ with ⟨ψ, hψl, rfl⟩
    exact hlΨ_false ψ hψl ((ILStructure.forcesAt1_eq_forces_const M u x d _).mpr hδ_M)
  rw [locEntails1_def] at hNotEnt
  push Not at hNotEnt
  rcases hNotEnt with ⟨W', D', instW', N, v, e, hsepN⟩
  obtain ⟨he, hΓα_N, hΔ_N⟩ := ILStructure.separatesAt1_iff.mp hsepN
  have hmod_eq : ∀ φ : IntModalFormula K,
      M.ForcesAt1 u x d (standardTranslation x φ) ↔
        N.ForcesAt1 v x e (standardTranslation x φ) := fun φ ↦ by
    refine ⟨fun hMφ ↦ hΓα_N _ (Or.inl ⟨φ, hMφ, rfl⟩), fun hNφ ↦ ?_⟩
    by_contra hnotMφ
    exact hΔ_N _ ⟨φ, hnotMφ, rfl⟩ hNφ
  obtain ⟨WM, instWM, DM, MStar, eM, _, hSatM, hdomM⟩ :=
    exists_elementaryEmbedding_modallySaturated_inducedBirel (Var := Var) M
  obtain ⟨WN, instWN, DN, NStar, eN, _, hSatN, hdomN⟩ :=
    exists_elementaryEmbedding_modallySaturated_inducedBirel (Var := Var) N
  have hdStar : eM.domMap d ∈ MStar.dom (eM.worldMap u) := (hdomM u d).mpr hd
  have heStar : eN.domMap e ∈ NStar.dom (eN.worldMap v) := (hdomN v e).mpr he
  have hModalEquiv :
      MStar.inducedBirel.ModalEquiv ⟨eM.worldMap u, eM.domMap d, hdStar⟩
        NStar.inducedBirel ⟨eN.worldMap v, eN.domMap e, heStar⟩ :=
    BirelationalStructure.modalEquiv_iff.mpr fun φ ↦ by
      rw [← MStar.forcesAt1_standardTranslation_iff_inducedBirel hdStar x φ,
        ← NStar.forcesAt1_standardTranslation_iff_inducedBirel heStar x φ,
        ← eM.forcesAt1_iff u x d, ← eN.forcesAt1_iff v x e]
      exact hmod_eq φ
  have hBisim : ILIKBisimilar MStar ⟨eM.worldMap u, eM.domMap d, hdStar⟩
      NStar ⟨eN.worldMap v, eN.domMap e, heStar⟩ :=
    ilIKBisimilar_iff.mpr ((ikBisimilar_iff_modalEquiv hSatM hSatN).mpr hModalEquiv)
  have hα_N : N.ForcesAt1 v x e α := hΓα_N α (Or.inr (Set.mem_singleton α))
  have hα_NStar : NStar.ForcesAt1 (eN.worldMap v) x (eN.domMap e) α :=
    (eN.forcesAt1_iff v x e α).mp hα_N
  have hα_MStar : MStar.ForcesAt1 (eM.worldMap u) x (eM.domMap d) α :=
    (hInv MStar NStar (eM.worldMap u) (eN.worldMap v) (eM.domMap d) hdStar
      (eN.domMap e) heStar hBisim).mpr hα_NStar
  exact hnotα α (Set.mem_singleton α) ((eM.forcesAt1_iff u x d α).mpr hα_MStar)

/-- Hard direction of the Van Benthem theorem (`AiML.tex:1299-1373`): over countable `K` and `Var`,
every `IK`-bisimulation-invariant formula `α` is world-locally equivalent (`LocEquivalent1`) to
the standard translation of some `ψ : IntModalFormula K`. -/
theorem exists_locEquivalent1_standardTranslation_of_isIKBisimulationInvariant
    {K : Type u} {Var : Type z} [Countable K] [Countable Var] [Nontrivial Var]
    {x : Var} {α : IFOLFormula (kripkeLanguage K) Var}
    (hInv : IsIKBisimulationInvariant.{u, z, w} x α) :
    ∃ ψ : IntModalFormula K, LocEquivalent1.{0, u, z, w} x α (standardTranslation x ψ) := by
  have hMOC := locEntails1_modalConsequences hInv
  obtain ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hΓ₀fin, _, hEnt₀⟩ := locEntails1_compactness hMOC
  obtain ⟨lΨ, hlΨ_ent, hlΨ_cov⟩ := exists_modal_list_of_finite_image hΓ₀fin hΓ₀
  refine ⟨.conjList lΨ, locEquivalent1_iff.mpr fun W D _ M u d hd ↦ ⟨fun hα ↦ ?_, fun hψ ↦ ?_⟩⟩
  · rw [ILStructure.forcesAt1_eq_forces_const, standardTranslation_conjList,
      ILStructure.forces_conjList]
    intro γ hγ
    rcases List.mem_map.mp hγ with ⟨χ, hχl, rfl⟩
    by_contra hnotχ
    have hχ_ent := hlΨ_ent χ hχl
    rw [locEntails1_def] at hχ_ent
    refine hχ_ent M u d (ILStructure.separatesAt1_iff.mpr ⟨hd, ?_, ?_⟩)
    · intro _ h
      exact (Set.mem_singleton_iff.mp h) ▸ hα
    · intro _ h
      exact (Set.mem_singleton_iff.mp h) ▸
        (mt (ILStructure.forcesAt1_eq_forces_const M u x d _).mp hnotχ)
  · by_contra hnotα
    rw [ILStructure.forcesAt1_eq_forces_const, standardTranslation_conjList,
      ILStructure.forces_conjList] at hψ
    rw [locEntails1_def] at hEnt₀
    refine hEnt₀ M u d (ILStructure.separatesAt1_iff.mpr ⟨hd, fun γ hγ₀ ↦ ?_, ?_⟩)
    · obtain ⟨χ, hχl, rfl⟩ := hlΨ_cov γ hγ₀
      exact (ILStructure.forcesAt1_eq_forces_const M u x d _).mpr (hψ _ (List.mem_map_of_mem hχl))
    · intro δ hδ₀
      exact (Set.mem_singleton_iff.mp (hΔ₀ hδ₀)) ▸ hnotα

/-- **Van Benthem Characterization Theorem for `IK` via `LocEquivalent1`** (`AiML.tex:1276-1280`):
over countable `K` and countable nontrivial `Var`, `α` is world-locally equivalent
(`LocEquivalent1`) to the standard translation of a modal formula in `IntModalFormula K` if and
only if `α` is invariant under `IK`-bisimulations. -/
theorem van_benthem_ik_locEquivalent1 {K : Type u} {Var : Type z}
    [Countable K] [Countable Var] [Nontrivial Var]
    (x : Var) (α : IFOLFormula (kripkeLanguage K) Var) :
    (∃ ψ : IntModalFormula K, LocEquivalent1.{0, u, z, w} x α (standardTranslation x ψ)) ↔
      IsIKBisimulationInvariant.{u, z, w} x α :=
  ⟨fun ⟨_, hψ⟩ ↦ isIKBisimulationInvariant_of_locEquivalent1_standardTranslation hψ,
    exists_locEquivalent1_standardTranslation_of_isIKBisimulationInvariant⟩

/-- **Van Benthem Characterization Theorem for `IK`** (`AiML.tex:1276-1280`): over countable `K` and
countable nontrivial `Var`, a formula `α` with free variables contained in `{x}` is world-locally
equivalent (`DomainLocalEquivalent`) to the standard translation of an `IntModalFormula K` formula
if and only if `α` is invariant under `IK`-bisimulations. -/
theorem van_benthem_ik {K : Type u} {Var : Type z}
    [Countable K] [Countable Var] [Nontrivial Var]
    (x : Var) (α : IFOLFormula (kripkeLanguage K) Var) (hα : α.freeVars ⊆ {x}) :
    (∃ ψ : IntModalFormula K, DomainLocalEquivalent.{0, u, z, w} x α (standardTranslation x ψ)) ↔
      IsIKBisimulationInvariant.{u, z, w} x α := by
  rw [← van_benthem_ik_locEquivalent1.{u, z, w} x α]
  exact exists_congr fun ψ ↦
    domainLocalEquivalent_iff_locEquivalent1 hα (freeVars_standardTranslation_subset x ψ)

/-! ### Expanding-Domain Counterexample to Global `LogicallyEquivalent` & Non-Vacuity Witnesses -/

section CounterexampleAndNonVacuity

private inductive TwoElem : Type v
  | e0 : TwoElem
  | e1 : TwoElem
  deriving DecidableEq

namespace TwoElem

private instance instPartialOrder : PartialOrder TwoElem.{v} where
  le a b := a = .e0 ∨ b = .e1
  le_refl a := by cases a <;> simp
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all

@[simp]
private theorem le_iff {a b : TwoElem.{v}} : a ≤ b ↔ a = .e0 ∨ b = .e1 := by rfl

end TwoElem

private def mkKripkeILStructure {K : Type u} {W : Type w} [PartialOrder W] {D : Type v}
    (hneW : Nonempty W) (dom : W → Set D) (hdom_ne : ∀ u, (dom u).Nonempty)
    (hdom_mono : ∀ {u u' : W}, u ≤ u' → dom u ⊆ dom u') (hcov : ∀ d : D, ∃ u : W, d ∈ dom u)
    (propSet : W → K → Set D) (hprop_dom : ∀ u P, propSet u P ⊆ dom u)
    (hprop_mono : ∀ {u u' : W}, u ≤ u' → ∀ P, propSet u P ⊆ propSet u' P)
    (accSet : W → SetRel D D) (hacc_dom : ∀ u (p : D × D), p ∈ accSet u → p.1 ∈ dom u ∧ p.2 ∈ dom u)
    (hacc_mono : ∀ {u u' : W}, u ≤ u' → accSet u ⊆ accSet u') :
    ILStructure (kripkeLanguage K) W D where
  nonempty_worlds := hneW
  dom := dom
  dom_nonempty := hdom_ne
  dom_mono {_ _} h := hdom_mono h
  exists_mem_dom := hcov
  constMap c := PEmpty.elim c
  relMap u {n} :=
    match n with
    | 0 => fun R ↦ PEmpty.elim R
    | 1 => fun (P : K) ↦ {xs | xs 0 ∈ propSet u P}
    | 2 => fun _ ↦ {xs | (xs 0, xs 1) ∈ accSet u}
    | _ + 3 => fun R ↦ PEmpty.elim R
  relMap_subset_dom u {n} :=
    match n with
    | 0 => fun R ↦ PEmpty.elim R
    | 1 => fun (P : K) _ hxs j ↦ Fin.eq_zero j ▸ hprop_dom u P hxs
    | 2 => fun _ xs hxs ↦ Fin.forall_fin_two.mpr (hacc_dom u (xs 0, xs 1) hxs)
    | _ + 3 => fun R ↦ PEmpty.elim R
  relMap_mono {_ _} huu' {n} :=
    match n with
    | 0 => fun R ↦ PEmpty.elim R
    | 1 => fun (P : K) _ hxs ↦ hprop_mono huu' P hxs
    | 2 => fun _ _ hxs ↦ hacc_mono huu' hxs
    | _ + 3 => fun R ↦ PEmpty.elim R

@[simp]
private lemma mkKripkeILStructure_dom {K : Type u} {W : Type w} [PartialOrder W] {D : Type v}
    {hneW : Nonempty W} {dom : W → Set D} {hdom_ne} {hdom_mono} {hcov}
    {propSet : W → K → Set D} {hprop_dom} {hprop_mono}
    {accSet : W → SetRel D D} {hacc_dom} {hacc_mono} (u : W) :
    (mkKripkeILStructure hneW dom hdom_ne hdom_mono hcov propSet hprop_dom hprop_mono
      accSet hacc_dom hacc_mono).dom u = dom u := rfl

@[simp]
private lemma mkKripkeILStructure_relMap_prop {K : Type u} {W : Type w} [PartialOrder W]
    {D : Type v} {hneW : Nonempty W} {dom : W → Set D} {hdom_ne} {hdom_mono} {hcov}
    {propSet : W → K → Set D} {hprop_dom} {hprop_mono}
    {accSet : W → SetRel D D} {hacc_dom} {hacc_mono}
    (u : W) (P : K) (xs : Fin 1 → D) :
    xs ∈ (mkKripkeILStructure hneW dom hdom_ne hdom_mono hcov propSet hprop_dom hprop_mono
      accSet hacc_dom hacc_mono).relMap u (kripkePropRel P) ↔ xs 0 ∈ propSet u P := Iff.rfl

@[simp]
private lemma mkKripkeILStructure_relMap_acc {K : Type u} {W : Type w} [PartialOrder W]
    {D : Type v} {hneW : Nonempty W} {dom : W → Set D} {hdom_ne} {hdom_mono} {hcov}
    {propSet : W → K → Set D} {hprop_dom} {hprop_mono}
    {accSet : W → SetRel D D} {hacc_dom} {hacc_mono}
    (u : W) (xs : Fin 2 → D) :
    xs ∈ (mkKripkeILStructure hneW dom hdom_ne hdom_mono hcov propSet hprop_dom hprop_mono
      accSet hacc_dom hacc_mono).relMap u (kripkeAccRel K) ↔
        (xs 0, xs 1) ∈ accSet u := Iff.rfl

/-- One-variable formula $\alpha(x) \coloneqq (\forall y\, P(y)) \to P(x)$ (`y = freshVar x`),
which holds at every local individual `d ∈ M.dom u` of every `\IL`-structure `M` yet can fail at
non-local individuals `d ∈ D \ M.dom u` when domains expand strictly along `u ≤ u'`. -/
noncomputable def expandingDomainCounterexampleFormula {K : Type u} {Var : Type z}
    [Nontrivial Var] (P : K) (x : Var) : IFOLFormula (kripkeLanguage K) Var :=
  .imp (.all (freshVar x) (propAtom P (.inl (freshVar x)))) (propAtom P (.inl x))

lemma expandingDomainCounterexampleFormula_def {K : Type u} {Var : Type z} [Nontrivial Var]
    (P : K) (x : Var) :
    expandingDomainCounterexampleFormula P x =
      .imp (.all (freshVar x) (propAtom P (.inl (freshVar x)))) (propAtom P (.inl x)) := by rfl

/-- `expandingDomainCounterexampleFormula P x` has `{x}` as its exact set of free variables. -/
@[simp, grind =]
theorem freeVars_expandingDomainCounterexampleFormula {K : Type u} {Var : Type z}
    [Nontrivial Var] (P : K) (x : Var) :
    (expandingDomainCounterexampleFormula P x).freeVars = {x} := by
  ext y
  rw [expandingDomainCounterexampleFormula_def, IFOLFormula.freeVars_imp,
    IFOLFormula.freeVars_all, freeVars_propAtom, freeVars_propAtom,
    IFOLFormula.termVars_inl, IFOLFormula.termVars_inl]
  simp

/-- At every world `u` and local individual `d ∈ M.dom u` of any `\IL`-structure `M`,
`expandingDomainCounterexampleFormula P x` is forced under `[x := d]`. -/
theorem forcesAt1_expandingDomainCounterexampleFormula {K : Type u} {Var : Type z}
    [Nontrivial Var] (P : K) (x : Var) {W : Type w} [PartialOrder W] {D : Type v}
    (M : ILStructure (kripkeLanguage K) W D) {u : W} {d : D} (hd : d ∈ M.dom u) :
    M.ForcesAt1 u x d (expandingDomainCounterexampleFormula P x) := by
  rw [ILStructure.forcesAt1_eq_forces_const, expandingDomainCounterexampleFormula_def,
    ILStructure.forces_imp]
  intro u' huu' hall
  have hd' : d ∈ M.dom u' := M.dom_mono huu' hd
  have hinst := (ILStructure.forces_all M u' _ (freshVar x) _).mp hall le_rfl d hd'
  rw [forces_propAtom, ILStructure.evalTerm_inl, ILStructure.updateAssign_self] at hinst
  rwa [forces_propAtom, ILStructure.evalTerm_inl]

/-- `expandingDomainCounterexampleFormula P x` is invariant under `IK`-bisimulations at every
universe level. -/
theorem isIKBisimulationInvariant_expandingDomainCounterexampleFormula
    {K : Type u} {Var : Type z} [Nontrivial Var] (P : K) (x : Var) :
    IsIKBisimulationInvariant.{u, z, w} x (expandingDomainCounterexampleFormula P x) :=
  fun _ _ _ _ _ _ M M' _ _ _ hd _ hd' _ ↦
    ⟨fun _ ↦ forcesAt1_expandingDomainCounterexampleFormula P x M' hd',
      fun _ ↦ forcesAt1_expandingDomainCounterexampleFormula P x M hd⟩

/-- `expandingDomainCounterexampleFormula P x` is world-locally equivalent (`DomainLocalEquivalent`)
to `standardTranslation x .top`. -/
theorem domainLocalEquivalent_expandingDomainCounterexampleFormula_top
    {K : Type u} {Var : Type z} [Nontrivial Var] (P : K) (x : Var) :
    DomainLocalEquivalent.{0, u, z, w} x (expandingDomainCounterexampleFormula P x)
      (standardTranslation x .top) := by
  rw [domainLocalEquivalent_iff_locEquivalent1
    (by simp) (freeVars_standardTranslation_subset x .top), locEquivalent1_iff]
  intro W D _ M u d hd
  refine ⟨fun _ ↦ ?_, fun _ ↦ forcesAt1_expandingDomainCounterexampleFormula P x M hd⟩
  rw [ILStructure.forcesAt1_eq_forces_const, standardTranslation_top]
  exact ILStructure.forces_top M u _

private def expDom : TwoElem.{v} → Set TwoElem.{v}
  | .e0 => {TwoElem.e0}
  | .e1 => Set.univ

private noncomputable def expandingCounterexampleModel {K : Type u} (P : K) :
    ILStructure (kripkeLanguage K) TwoElem.{v} TwoElem.{v} :=
  mkKripkeILStructure ⟨TwoElem.e0⟩ expDom
    (fun | .e0 => Set.singleton_nonempty _ | .e1 => ⟨TwoElem.e0, Set.mem_univ _⟩)
    (fun {u u'} huu' ↦ by cases u <;> cases u' <;> simp_all [expDom, TwoElem.le_iff])
    (fun _ ↦ ⟨TwoElem.e1, Set.mem_univ _⟩)
    (fun u Q ↦ @ite _ (Q = P) (Classical.propDecidable _) (expDom u) ∅)
    (fun u Q ↦ by classical by_cases h : Q = P <;> simp [h])
    (fun {u u'} huu' Q ↦ by
      classical by_cases h : Q = P <;> cases u <;> cases u' <;> simp_all [expDom, TwoElem.le_iff])
    (fun _ ↦ ∅) (fun _ _ h ↦ False.elim h) (fun _ ↦ Set.Subset.rfl)

@[simp]
private lemma expandingCounterexampleModel_dom {K : Type u} (P : K) (u : TwoElem.{v}) :
    (expandingCounterexampleModel.{u, v} P).dom u = expDom u := rfl

@[simp]
private lemma expandingCounterexampleModel_relMap_prop {K : Type u} (P Q : K) (u : TwoElem.{v})
    (xs : Fin 1 → TwoElem.{v}) :
    xs ∈ (expandingCounterexampleModel.{u, v} P).relMap u (kripkePropRel Q) ↔
      xs 0 ∈ @ite _ (Q = P) (Classical.propDecidable _) (expDom u) ∅ := Iff.rfl

@[simp]
private lemma expandingCounterexampleModel_relMap_acc {K : Type u} (P : K) (u : TwoElem.{v})
    (xs : Fin 2 → TwoElem.{v}) :
    xs ∈ (expandingCounterexampleModel.{u, v} P).relMap u (kripkeAccRel K) ↔ False := Iff.rfl

private noncomputable def constantSingletonCounterexampleModel {K : Type u} (P : K) :
    ILStructure (kripkeLanguage K) TwoElem.{v} PUnit.{v + 1} :=
  mkKripkeILStructure ⟨TwoElem.e0⟩ (fun _ ↦ Set.univ)
    (fun _ ↦ Set.univ_nonempty) (fun _ ↦ Set.Subset.rfl)
    (fun _ ↦ ⟨TwoElem.e0, Set.mem_univ _⟩)
    (fun u Q ↦ @ite _ (Q = P ∧ u = TwoElem.e1) (Classical.propDecidable _) Set.univ ∅)
    (fun _ _ ↦ Set.subset_univ _)
    (fun {u u'} huu' Q ↦ by
      classical by_cases hQ : Q = P <;> cases u <;> cases u' <;> simp_all [TwoElem.le_iff])
    (fun _ ↦ ∅) (fun _ _ h ↦ False.elim h) (fun _ ↦ Set.Subset.rfl)

@[simp]
private lemma constantSingletonCounterexampleModel_relMap_prop {K : Type u} (P Q : K)
    (u : TwoElem.{v}) (xs : Fin 1 → PUnit.{v + 1}) :
    xs ∈ (constantSingletonCounterexampleModel.{u, v} P).relMap u (kripkePropRel Q) ↔
      xs 0 ∈ @ite _ (Q = P ∧ u = TwoElem.e1) (Classical.propDecidable _) Set.univ ∅ := Iff.rfl

@[simp]
private lemma constantSingletonCounterexampleModel_relMap_acc {K : Type u} (P : K)
    (u : TwoElem.{v}) (xs : Fin 2 → PUnit.{v + 1}) :
    xs ∈ (constantSingletonCounterexampleModel.{u, v} P).relMap u (kripkeAccRel K) ↔ False :=
  Iff.rfl

private lemma expanding_vs_constant_standardTranslation_iff {K : Type u} {Var : Type z}
    [Nontrivial Var] (P : K) (x : Var) (ψ : IntModalFormula K) (u : TwoElem.{v}) :
    (expandingCounterexampleModel.{u, v} P).Forces u (fun _ ↦ TwoElem.e1)
        (standardTranslation x ψ) ↔
      (constantSingletonCounterexampleModel.{u, v} P).Forces u (fun _ ↦ PUnit.unit)
        (standardTranslation x ψ) := by
  classical
  induction ψ generalizing u x with
  | var Q =>
    rw [standardTranslation_var, forces_propAtom, forces_propAtom,
      expandingCounterexampleModel_relMap_prop, constantSingletonCounterexampleModel_relMap_prop,
      ILStructure.evalTerm_inl, ILStructure.evalTerm_inl]
    by_cases hQP : Q = P <;> cases u <;> simp [expDom, hQP]
  | bot => simp
  | and _ _ ih₁ ih₂ =>
    simp only [standardTranslation_and, ILStructure.forces_and]
    exact and_congr (ih₁ x u) (ih₂ x u)
  | or _ _ ih₁ ih₂ =>
    simp only [standardTranslation_or, ILStructure.forces_or]
    exact or_congr (ih₁ x u) (ih₂ x u)
  | imp _ _ ih₁ ih₂ =>
    simp only [standardTranslation_imp, ILStructure.forces_imp]
    exact forall_congr' fun u' ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ x u') (ih₂ x u')
  | box χ _ =>
    have hL : (expandingCounterexampleModel.{u, v} P).Forces u (fun _ ↦ TwoElem.e1)
        (standardTranslation x χ.box) := by
      rw [standardTranslation_box, ILStructure.forces_all]
      intro u' _ d _
      rw [ILStructure.forces_imp]
      intro u'' _ hacc
      rw [forces_accAtom, expandingCounterexampleModel_relMap_acc] at hacc
      exact False.elim hacc
    have hR : (constantSingletonCounterexampleModel.{u, v} P).Forces u (fun _ ↦ PUnit.unit)
        (standardTranslation x χ.box) := by
      rw [standardTranslation_box, ILStructure.forces_all]
      intro u' _ d _
      rw [ILStructure.forces_imp]
      intro u'' _ hacc
      rw [forces_accAtom, constantSingletonCounterexampleModel_relMap_acc] at hacc
      exact False.elim hacc
    exact iff_of_true hL hR
  | dia χ _ =>
    have hL : ¬ (expandingCounterexampleModel.{u, v} P).Forces u (fun _ ↦ TwoElem.e1)
        (standardTranslation x χ.dia) := by
      rw [standardTranslation_dia, ILStructure.forces_ex]
      rintro ⟨d, _, hboth⟩
      obtain ⟨hacc, _⟩ := (ILStructure.forces_and _ _ _ _ _).mp hboth
      rwa [forces_accAtom, expandingCounterexampleModel_relMap_acc] at hacc
    have hR : ¬ (constantSingletonCounterexampleModel.{u, v} P).Forces u (fun _ ↦ PUnit.unit)
        (standardTranslation x χ.dia) := by
      rw [standardTranslation_dia, ILStructure.forces_ex]
      rintro ⟨d, _, hboth⟩
      obtain ⟨hacc, _⟩ := (ILStructure.forces_and _ _ _ _ _).mp hboth
      rwa [forces_accAtom, constantSingletonCounterexampleModel_relMap_acc] at hacc
    exact iff_of_false hL hR

private lemma not_forces_expandingCounterexampleModel_e0 {K : Type u} {Var : Type z}
    [Nontrivial Var] (P : K) (x : Var) :
    ¬ (expandingCounterexampleModel.{u, v} P).Forces TwoElem.e0 (fun _ ↦ TwoElem.e1)
        (expandingDomainCounterexampleFormula P x) := by
  classical
  rw [expandingDomainCounterexampleFormula_def, ILStructure.forces_imp]
  intro himp
  have hall : (expandingCounterexampleModel.{u, v} P).Forces TwoElem.e0 (fun _ ↦ TwoElem.e1)
      (.all (freshVar x) (propAtom P (.inl (freshVar x)))) := by
    rw [ILStructure.forces_all]
    intro u' _ d hd
    rw [forces_propAtom, expandingCounterexampleModel_relMap_prop,
      ILStructure.evalTerm_inl, ILStructure.updateAssign_self]
    rw [expandingCounterexampleModel_dom] at hd
    simpa using hd
  have hPx := himp le_rfl hall
  rw [forces_propAtom, expandingCounterexampleModel_relMap_prop,
    ILStructure.evalTerm_inl] at hPx
  simp [expDom] at hPx

/-- **Counterexample to global `LogicallyEquivalent` in Section 7**: for any `P : K` and variable
`x : Var` (`[Nontrivial Var]`), `expandingDomainCounterexampleFormula P x` has free variable `x`
and is invariant under `IK`-bisimulations, yet is **not** globally `LogicallyEquivalent` to
`standardTranslation x ψ` for any modal formula `ψ : IntModalFormula K`. -/
theorem not_exists_logicallyEquivalent_standardTranslation_expandingDomain
    {K : Type u} {Var : Type z} [Nontrivial Var] (P : K) (x : Var) :
    ¬ ∃ ψ : IntModalFormula K,
      LogicallyEquivalent.{0, u, z, w}
        (expandingDomainCounterexampleFormula P x) (standardTranslation x ψ) := by
  rintro ⟨ψ, hEq⟩
  have h₁ := (logicallyEquivalent_iff.mp hEq)
    (expandingCounterexampleModel.{u, max u z w} P) TwoElem.e0 (fun _ ↦ TwoElem.e1)
  have h₂ := (logicallyEquivalent_iff.mp hEq)
    (constantSingletonCounterexampleModel.{u, max u z w} P) TwoElem.e0 (fun _ ↦ PUnit.unit)
  have hconst_true :
      (constantSingletonCounterexampleModel.{u, max u z w} P).Forces TwoElem.e0
        (fun _ ↦ PUnit.unit) (expandingDomainCounterexampleFormula P x) :=
    (ILStructure.forcesAt1_eq_forces_const _ TwoElem.e0 x PUnit.unit _).mp
      (forcesAt1_expandingDomainCounterexampleFormula P x _ (Set.mem_univ _))
  have hexp_true :
      (expandingCounterexampleModel.{u, max u z w} P).Forces TwoElem.e0 (fun _ ↦ TwoElem.e1)
        (expandingDomainCounterexampleFormula P x) :=
    h₁.mpr ((expanding_vs_constant_standardTranslation_iff.{u, max u z w, z} P x ψ TwoElem.e0).mpr
      (h₂.mp hconst_true))
  exact not_forces_expandingCounterexampleModel_e0 P x hexp_true

/-- Concrete specialization on the paper's standing denumerable carriers `K = ℕ` and `Var = ℕ`:
there exists a formula `α` with exact free variable `{0}` that is `IK`-bisimulation invariant and
`DomainLocalEquivalent` to a modal translation, yet not globally `LogicallyEquivalent` to any
modal translation. -/
theorem exists_ikBisimulationInvariant_not_logicallyEquivalent_st :
    ∃ α : IFOLFormula (kripkeLanguage ℕ) ℕ,
      α.freeVars = {0} ∧
      IsIKBisimulationInvariant.{0, 0, 0} 0 α ∧
      (∃ ψ : IntModalFormula ℕ, DomainLocalEquivalent.{0, 0, 0, 0} 0 α (standardTranslation 0 ψ)) ∧
      ¬ ∃ ψ : IntModalFormula ℕ, LogicallyEquivalent.{0, 0, 0, 0} α (standardTranslation 0 ψ) :=
  ⟨expandingDomainCounterexampleFormula 0 0,
    freeVars_expandingDomainCounterexampleFormula 0 0,
    isIKBisimulationInvariant_expandingDomainCounterexampleFormula 0 0,
    ⟨.top, domainLocalEquivalent_expandingDomainCounterexampleFormula_top 0 0⟩,
    not_exists_logicallyEquivalent_standardTranslation_expandingDomain 0 0⟩

/-- Positive intended-domain non-vacuity witness for `van_benthem_ik` on denumerable `K = ℕ` and
`Var = ℕ`: the genuinely contingent modal-depth-1 formula $\exists y\, (R(x, y) \land P_0(y))$
satisfies all hypotheses of `van_benthem_ik`, is neither tautological nor contradictory on
local individuals, and is `IK`-bisimulation invariant. -/
theorem exists_nontrivial_ikBisimulationInvariant_formula :
    ∃ α : IFOLFormula (kripkeLanguage ℕ) ℕ,
      α.freeVars = {0} ∧
      IsIKBisimulationInvariant.{0, 0, 0} 0 α ∧
      (∃ (M : ILStructure (kripkeLanguage ℕ) Bool Bool) (u : Bool) (d : Bool),
        d ∈ M.dom u ∧ M.ForcesAt1 u 0 d α) ∧
      (∃ (M : ILStructure (kripkeLanguage ℕ) Bool Bool) (u : Bool) (d : Bool),
        d ∈ M.dom u ∧ ¬ M.ForcesAt1 u 0 d α) := by
  let α : IFOLFormula (kripkeLanguage ℕ) ℕ := standardTranslation 0 (.dia (.var 0))
  have hfree : α.freeVars = {0} := by
    ext z
    simp only [α, standardTranslation_dia, standardTranslation_var, IFOLFormula.freeVars_ex,
      IFOLFormula.freeVars_and, freeVars_accAtom, freeVars_propAtom, IFOLFormula.termVars_inl,
      Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨(rfl | hz) | hz, hne⟩
      · rfl
      · exact False.elim (hne hz)
      · exact False.elim (hne hz)
    · intro hz
      subst hz
      exact ⟨Or.inl (Or.inl rfl), ne_freshVar 0⟩
  have hInv : IsIKBisimulationInvariant.{0, 0, 0} 0 α :=
    (van_benthem_ik.{0, 0, 0} 0 α hfree.subset).mp ⟨.dia (.var 0),
      domainLocalEquivalent_iff.mpr fun _ _ _ _ _ _ _ ↦ Iff.rfl⟩
  let M_true : ILStructure (kripkeLanguage ℕ) Bool Bool :=
    mkKripkeILStructure ⟨false⟩ (fun _ ↦ Set.univ) (fun _ ↦ Set.univ_nonempty)
      (fun _ ↦ Set.Subset.rfl) (fun _ ↦ ⟨false, Set.mem_univ _⟩)
      (fun _ _ ↦ Set.univ) (fun _ _ ↦ Set.subset_univ _) (fun _ _ ↦ Set.Subset.rfl)
      (fun _ ↦ Set.univ) (fun _ p _ ↦ ⟨Set.mem_univ p.1, Set.mem_univ p.2⟩)
      (fun _ ↦ Set.Subset.rfl)
  let M_false : ILStructure (kripkeLanguage ℕ) Bool Bool :=
    mkKripkeILStructure ⟨false⟩ (fun _ ↦ Set.univ) (fun _ ↦ Set.univ_nonempty)
      (fun _ ↦ Set.Subset.rfl) (fun _ ↦ ⟨false, Set.mem_univ _⟩)
      (fun _ _ ↦ ∅) (fun _ _ ↦ Set.empty_subset _) (fun _ _ ↦ Set.Subset.rfl)
      (fun _ ↦ ∅) (fun _ _ h ↦ False.elim h) (fun _ ↦ Set.Subset.rfl)
  refine ⟨α, hfree, hInv, ⟨M_true, false, false, Set.mem_univ _, ?_⟩,
    ⟨M_false, false, false, Set.mem_univ _, ?_⟩⟩
  · rw [M_true.forcesAt1_standardTranslation_iff_inducedBirel (Set.mem_univ _) 0 (.dia (.var 0)),
      BirelationalStructure.forces_dia]
    refine ⟨⟨false, false, Set.mem_univ _⟩, ?_, ?_⟩
    · rw [M_true.inducedBirel_rel, ILStructure.mem_inducedRel_iff]
      exact ⟨rfl, by simp [M_true]⟩
    · rw [BirelationalStructure.forces_var, M_true.inducedBirel_val,
        ILStructure.mem_inducedVal_iff]
      simp [M_true]
  · rw [M_false.forcesAt1_standardTranslation_iff_inducedBirel (Set.mem_univ _) 0 (.dia (.var 0)),
      BirelationalStructure.forces_dia]
    rintro ⟨q, hrel, _⟩
    rw [M_false.inducedBirel_rel, ILStructure.mem_inducedRel_iff] at hrel
    have hacc := hrel.2
    simp [M_false] at hacc

/-- Negative intended-domain witness for `van_benthem_ik` on denumerable `K = ℕ` and `Var = ℕ`:
the formula $P_0(x) \land \exists y\, P_1(y)$ has exact free variable `{0}`, fails
`IsIKBisimulationInvariant 0`, and is not `DomainLocalEquivalent` to any modal translation. -/
theorem exists_oneVar_not_ikBisimulationInvariant :
    ∃ β : IFOLFormula (kripkeLanguage ℕ) ℕ,
      β.freeVars = {0} ∧
      ¬ IsIKBisimulationInvariant.{0, 0, 0} 0 β ∧
      ¬ ∃ ψ : IntModalFormula ℕ, DomainLocalEquivalent.{0, 0, 0, 0} 0 β (standardTranslation 0 ψ) :=
by
  let β : IFOLFormula (kripkeLanguage ℕ) ℕ :=
    .and (propAtom 0 (.inl 0)) (.ex 1 (propAtom 1 (.inl 1)))
  have hfree : β.freeVars = {0} := by
    ext z
    simp only [β, IFOLFormula.freeVars_and, IFOLFormula.freeVars_ex, freeVars_propAtom,
      IFOLFormula.termVars_inl, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    omega
  have hNotInv : ¬ IsIKBisimulationInvariant.{0, 0, 0} 0 β := by
    intro hInv
    let M₁ : ILStructure (kripkeLanguage ℕ) Unit Unit :=
      mkKripkeILStructure ⟨()⟩ (fun _ ↦ Set.univ) (fun _ ↦ Set.univ_nonempty)
        (fun _ ↦ Set.Subset.rfl) (fun _ ↦ ⟨(), Set.mem_univ _⟩)
        (fun _ k ↦ if k = 0 then Set.univ else ∅)
        (fun _ _ ↦ Set.subset_univ _) (fun _ _ ↦ Set.Subset.rfl)
        (fun _ ↦ ∅) (fun _ _ h ↦ False.elim h) (fun _ ↦ Set.Subset.rfl)
    let M₂ : ILStructure (kripkeLanguage ℕ) Unit Bool :=
      mkKripkeILStructure ⟨()⟩ (fun _ ↦ Set.univ) (fun _ ↦ Set.univ_nonempty)
        (fun _ ↦ Set.Subset.rfl) (fun _ ↦ ⟨(), Set.mem_univ _⟩)
        (fun _ k ↦ if k = 0 then {false} else if k = 1 then {true} else ∅)
        (fun _ _ ↦ Set.subset_univ _) (fun _ _ ↦ Set.Subset.rfl)
        (fun _ ↦ ∅) (fun _ _ h ↦ False.elim h) (fun _ ↦ Set.Subset.rfl)
    let p₁ : InducedWorld M₁ := ⟨(), (), Set.mem_univ _⟩
    let p₂ : InducedWorld M₂ := ⟨(), false, Set.mem_univ _⟩
    have hZ : IsIKBisimulation M₁.inducedBirel M₂.inducedBirel {(p₁, p₂)} := by
      rw [isIKBisimulation_iff]
      intro q₁ q₂ hq
      rcases Set.mem_singleton_iff.mp hq with ⟨rfl, rfl⟩
      refine ⟨fun k ↦ ?_, fun v _ ↦ ?_, fun v' hv' ↦ ?_,
        fun v hv ↦ ?_, fun v' hv' ↦ ?_, fun v hv ↦ ?_, fun v' hv' ↦ ?_⟩
      · rw [M₁.inducedBirel_val, M₂.inducedBirel_val, ILStructure.mem_inducedVal_iff,
          ILStructure.mem_inducedVal_iff]
        dsimp [M₁, M₂, p₁, p₂]
        rw [mkKripkeILStructure_relMap_prop, mkKripkeILStructure_relMap_prop]
        by_cases hk0 : k = 0
        · simp [hk0]
        · by_cases hk1 : k = 1 <;> simp [hk0, hk1]
      · have hveq : v = p₁ := InducedWorld.ext rfl rfl
        exact ⟨p₂, by simp [hveq], le_rfl⟩
      · rcases InducedWorld.le_iff.mp hv' with ⟨_, hd'⟩
        have hveq : v' = p₂ := InducedWorld.ext rfl hd'.symm
        exact ⟨p₁, by simp [hveq], le_rfl⟩
      · rw [M₁.inducedBirel_rel, ILStructure.mem_inducedRel_iff] at hv
        have hacc := hv.2; simp [M₁] at hacc
      · rw [M₂.inducedBirel_rel, ILStructure.mem_inducedRel_iff] at hv'
        have hacc := hv'.2; simp [M₂] at hacc
      · rw [M₁.inducedBirel_rel, ILStructure.mem_inducedRel_iff] at hv
        have hacc := hv.2; simp [M₁] at hacc
      · rw [M₂.inducedBirel_rel, ILStructure.mem_inducedRel_iff] at hv'
        have hacc := hv'.2; simp [M₂] at hacc
    have hbisim : ILIKBisimilar M₁ p₁ M₂ p₂ :=
      ilIKBisimilar_iff.mpr (ikBisimilar_iff.mpr ⟨{(p₁, p₂)}, hZ, Set.mem_singleton _⟩)
    have hiff :=
      (isIKBisimulationInvariant_iff.mp hInv) M₁ M₂ () () () (Set.mem_univ _) false
        (Set.mem_univ _) hbisim
    have h₁ : ¬ M₁.ForcesAt1 () 0 () β := by
      rw [ILStructure.forcesAt1_eq_forces_const, ILStructure.forces_and]
      rintro ⟨_, hex⟩
      obtain ⟨_, _, hP1⟩ := (ILStructure.forces_ex M₁ () _ 1 _).mp hex
      rw [forces_propAtom, ILStructure.evalTerm_inl] at hP1
      simp [M₁] at hP1
    have h₂ : M₂.ForcesAt1 () 0 false β := by
      rw [ILStructure.forcesAt1_eq_forces_const, ILStructure.forces_and]
      refine ⟨?_, (ILStructure.forces_ex M₂ () _ 1 _).mpr ⟨true, Set.mem_univ _, ?_⟩⟩
      · rw [forces_propAtom, ILStructure.evalTerm_inl]; simp [M₂]
      · rw [forces_propAtom, ILStructure.evalTerm_inl, ILStructure.updateAssign_self]; simp [M₂]
    exact h₁ (hiff.mpr h₂)
  exact ⟨β, hfree, hNotInv, mt (van_benthem_ik.{0, 0, 0} 0 β hfree.subset).mp hNotInv⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2606_31879
