module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Kubyshkina and Mattia Petrolo,
   "Ignorance with(out) Grasping", arXiv:2603.09569 (arXiv:2603.09569v1,
   Ignorance_without_grasping.tex), https://arxiv.org/abs/2603.09569v1. Original paper copyright
   (c) 2026 Ekaterina Kubyshkina and Mattia Petrolo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2603_09569.KripkeIW
public import Papers.arxiv_2603_09569.KripkeIU
public import Papers.arxiv_2603_09569.KripkeDI
public import Papers.arxiv_2603_09569.HIWDefs
public import Papers.arxiv_2603_09569.HIUDefs
public import Papers.arxiv_2603_09569.HDIDefs

/-!
# Ignorance and Logical Omniscience Across Kripke and Topic-Sensitive Logics

This module formalizes the three logical omniscience principles rephrased in terms of ignorance—
closure under valid implication (`LOImp`), omniscience necessitation (`LONec`), and closure under
valid equivalence (`LORE`)—together with their validity and countermodel separation theorems across
the standard Kripke logics (`IW`, `IU`, `DI`) and the hyperintensional topic-sensitive logics
(`HIW`, `HIU`, `HDI`), from Section 4 of Ekaterina Kubyshkina and Mattia Petrolo, *Ignorance
with(out) Grasping* (`arXiv:2603.09569v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_09569.LOImp`, `Papers.arxiv_2603_09569.LONec`,
  `Papers.arxiv_2603_09569.LORE`: logical omniscience principles $(LO^\to_I)$, $(LO^{NEC}_I)$,
  and $(LO^{RE}_I)$ parameterized over validity and connectives.
- `Papers.arxiv_2603_09569.not_iw_loImp`, `Papers.arxiv_2603_09569.not_iu_loImp`,
  `Papers.arxiv_2603_09569.not_di_loImp`: failure of $(LO^\to_I)$ in `IW`, `IU`, and `DI`.
- `Papers.arxiv_2603_09569.iw_loNec`, `Papers.arxiv_2603_09569.iu_loNec`,
  `Papers.arxiv_2603_09569.not_di_loNec`: validity of $(LO^{NEC}_I)$ in `IW` and `IU`, and
  failure in `DI`.
- `Papers.arxiv_2603_09569.iw_loRE`, `Papers.arxiv_2603_09569.iu_loRE`,
  `Papers.arxiv_2603_09569.di_loRE`: validity of $(LO^{RE}_I)$ in `IW`, `IU`, and `DI`.
- `Papers.arxiv_2603_09569.not_hiw_loImp`, `Papers.arxiv_2603_09569.not_hiu_loImp`,
  `Papers.arxiv_2603_09569.not_hdi_loImp`, `Papers.arxiv_2603_09569.not_hiw_loNec`,
  `Papers.arxiv_2603_09569.not_hiu_loNec`, `Papers.arxiv_2603_09569.not_hdi_loNec`,
  `Papers.arxiv_2603_09569.not_hiw_loRE`, `Papers.arxiv_2603_09569.not_hiu_loRE`,
  `Papers.arxiv_2603_09569.not_hdi_loRE`: failure of all three logical omniscience principles
  across `HIW`, `HIU`, and `HDI`.

## Source correspondence

- `Ignorance_without_grasping.tex` (Section 4, lines 659–776): definitions of $(LO^\to_I)$,
  $(LO^{NEC}_I)$, and
  $(LO^{RE}_I)$, and the five propositions analyzing them in `IW`, `IU`, `DI`, `HIW`, `HIU`, and
  `HDI`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_09569

section Principles

universe u

/-- Logical omniscience as closure under valid implication (`LO^→_I`): whenever $\varphi \to \psi$
is valid, $\neg I\varphi \to \neg I\psi$ is valid. -/
def LOImp {F : Type u} (Valid : F → Prop) (imp : F → F → F) (neg ig : F → F) : Prop :=
  ∀ φ ψ : F, Valid (imp φ ψ) → Valid (imp (neg (ig φ)) (neg (ig ψ)))

lemma loImp_def {F : Type u} (Valid : F → Prop) (imp : F → F → F) (neg ig : F → F) :
    LOImp Valid imp neg ig =
      ∀ φ ψ : F, Valid (imp φ ψ) → Valid (imp (neg (ig φ)) (neg (ig ψ))) := by rfl

@[simp, grind =] theorem loImp_iff {F : Type u} {Valid : F → Prop} {imp : F → F → F}
    {neg ig : F → F} :
    LOImp Valid imp neg ig ↔
      ∀ φ ψ : F, Valid (imp φ ψ) → Valid (imp (neg (ig φ)) (neg (ig ψ))) := by rfl

/-- Logical omniscience as the omniscience necessitation rule (`LO^{NEC}_I`): whenever $\varphi$ is
valid, $\neg I\varphi$ is valid. -/
def LONec {F : Type u} (Valid : F → Prop) (neg ig : F → F) : Prop :=
  ∀ φ : F, Valid φ → Valid (neg (ig φ))

lemma loNec_def {F : Type u} (Valid : F → Prop) (neg ig : F → F) :
    LONec Valid neg ig = ∀ φ : F, Valid φ → Valid (neg (ig φ)) := by rfl

@[simp, grind =] theorem loNec_iff {F : Type u} {Valid : F → Prop} {neg ig : F → F} :
    LONec Valid neg ig ↔ ∀ φ : F, Valid φ → Valid (neg (ig φ)) := by rfl

/-- Logical omniscience as closure under valid equivalence (`LO^{RE}_I`): whenever
$\varphi \leftrightarrow \psi$ is valid, $\neg I\varphi \leftrightarrow \neg I\psi$ is valid. -/
def LORE {F : Type u} (Valid : F → Prop) (iff : F → F → F) (neg ig : F → F) : Prop :=
  ∀ φ ψ : F, Valid (iff φ ψ) → Valid (iff (neg (ig φ)) (neg (ig ψ)))

lemma loRE_def {F : Type u} (Valid : F → Prop) (iff : F → F → F) (neg ig : F → F) :
    LORE Valid iff neg ig =
      ∀ φ ψ : F, Valid (iff φ ψ) → Valid (iff (neg (ig φ)) (neg (ig ψ))) := by rfl

@[simp, grind =] theorem loRE_iff {F : Type u} {Valid : F → Prop} {iff : F → F → F}
    {neg ig : F → F} :
    LORE Valid iff neg ig ↔
      ∀ φ ψ : F, Valid (iff φ ψ) → Valid (iff (neg (ig φ)) (neg (ig ψ))) := by rfl

end Principles

section StandardKripkeOmniscience

universe u

private def twoWorldRel : SetRel (ULift.{u} Bool) (ULift.{u} Bool) :=
  {(ULift.up true, ULift.up false), (ULift.up true, ULift.up true)}

private def twoWorldVal {K : Type u} : K → Set (ULift.{u} Bool) :=
  fun _ ↦ {ULift.up true}

/-- Closure under valid implication $(LO^\to_I)$ fails in `IW` over any nonempty atom type `K`. -/
theorem not_iw_loImp {K : Type u} [Nonempty K] :
    ¬ LOImp (contingencyIsKripkeValid (K := K)) ContingencyFormula.imp
      ContingencyFormula.neg ContingencyFormula.cont := by
  obtain ⟨p⟩ := ‹Nonempty K›
  intro hlo
  let φ : ContingencyFormula K := (ContingencyFormula.var p).and (ContingencyFormula.var p).neg
  let ψ : ContingencyFormula K := ContingencyFormula.var p
  have hvalid : contingencyIsKripkeValid (φ.imp ψ) :=
    contingencyIsKripkeValid_iff.mpr fun _ _ _ _ ↦
      ContingencyFormula.validInModel_iff.mpr fun _ ↦ by simp [φ]
  have hcm := ContingencyFormula.validInModel_iff.mp
    (contingencyIsKripkeValid_iff.mp (hlo φ ψ hvalid) (twoWorldRel.{u}) (twoWorldVal (K := K)))
    (ULift.up true)
  rw [ContingencyFormula.satisfies_imp, ContingencyFormula.satisfies_neg,
    ContingencyFormula.satisfies_neg] at hcm
  apply hcm
  · simp [φ, ContingencyFormula.satisfies_cont]
  · refine ⟨⟨ULift.up true, Or.inr rfl, ?_⟩, ⟨ULift.up false, Or.inl rfl, ?_⟩⟩ <;>
      simp [ψ, twoWorldRel, twoWorldVal]

/-- Closure under valid implication $(LO^\to_I)$ fails in `IU` over any nonempty atom type `K`. -/
theorem not_iu_loImp {K : Type u} [Nonempty K] :
    ¬ LOImp (IUFormula.IsKripkeValid (K := K)) IUFormula.imp IUFormula.neg IUFormula.iu := by
  obtain ⟨p⟩ := ‹Nonempty K›
  intro hlo
  let φ : IUFormula K := (IUFormula.var p).and (IUFormula.var p).neg
  let ψ : IUFormula K := IUFormula.var p
  have hvalid : (φ.imp ψ).IsKripkeValid :=
    IUFormula.isKripkeValid_iff.mpr fun _ _ _ _ ↦
      IUFormula.validInModel_iff.mpr fun _ ↦ by simp [φ]
  have hcm := IUFormula.validInModel_iff.mp
    (IUFormula.isKripkeValid_iff.mp (hlo φ ψ hvalid) (twoWorldRel.{u}) (twoWorldVal (K := K)))
    (ULift.up true)
  rw [IUFormula.satisfies_imp, IUFormula.satisfies_neg, IUFormula.satisfies_neg] at hcm
  apply hcm
  · simp [φ]
  · rw [IUFormula.satisfies_iu]
    refine ⟨?_, ⟨ULift.up false, Or.inl rfl, ?_⟩⟩ <;> simp [ψ, twoWorldVal]

/-- Closure under valid implication $(LO^\to_I)$ fails in `DI` over any nonempty atom type `K`. -/
theorem not_di_loImp {K : Type u} [Nonempty K] :
    ¬ LOImp (DIFormula.IsKripkeValid (K := K)) DIFormula.imp DIFormula.neg DIFormula.ignd := by
  obtain ⟨p⟩ := ‹Nonempty K›
  intro hlo
  let φ : DIFormula K := (DIFormula.var p).and (DIFormula.var p).neg
  let ψ : DIFormula K := DIFormula.var p
  have hvalid : (φ.imp ψ).IsKripkeValid :=
    DIFormula.isKripkeValid_iff.mpr fun _ _ _ _ ↦
      DIFormula.validInModel_iff.mpr fun _ ↦ by simp [φ]
  have hcm := DIFormula.validInModel_iff.mp
    (DIFormula.isKripkeValid_iff.mp (hlo φ ψ hvalid) (twoWorldRel.{u}) (twoWorldVal (K := K)))
    (ULift.up true)
  rw [DIFormula.satisfies_imp, DIFormula.satisfies_neg, DIFormula.satisfies_neg] at hcm
  apply hcm
  · simp [φ]
  · rw [DIFormula.satisfies_ignd]
    refine ⟨by simp [ψ, twoWorldVal], fun w' hne hw' hsat ↦ ?_⟩
    rcases hw' with h1 | h2
    · rw [Prod.mk.injEq] at h1; rw [h1.2] at hsat; simp [ψ, twoWorldVal] at hsat
    · rw [Set.mem_singleton_iff, Prod.mk.injEq] at h2; exact hne h2.2

/-- Omniscience necessitation $(LO^{NEC}_I)$ is valid in `IW` for every atom type `K`. -/
theorem iw_loNec (K : Type u) :
    LONec (contingencyIsKripkeValid (K := K))
      ContingencyFormula.neg ContingencyFormula.cont := by
  intro φ hφ
  refine contingencyIsKripkeValid_iff.mpr fun W _ R v ↦
    ContingencyFormula.validInModel_iff.mpr fun w ↦ ?_
  rw [ContingencyFormula.satisfies_neg, ContingencyFormula.satisfies_cont]
  rintro ⟨_, ⟨u, _, hu⟩⟩
  exact hu (ContingencyFormula.validInModel_iff.mp (contingencyIsKripkeValid_iff.mp hφ R v) u)

/-- Omniscience necessitation $(LO^{NEC}_I)$ is valid in `IU` for every atom type `K`. -/
theorem iu_loNec (K : Type u) :
    LONec (IUFormula.IsKripkeValid (K := K)) IUFormula.neg IUFormula.iu := by
  intro φ hφ
  refine IUFormula.isKripkeValid_iff.mpr fun W _ R v ↦
    IUFormula.validInModel_iff.mpr fun w ↦ ?_
  rw [IUFormula.satisfies_neg, IUFormula.satisfies_iu]
  rintro ⟨_, ⟨u, _, hu⟩⟩
  exact hu (IUFormula.validInModel_iff.mp (IUFormula.isKripkeValid_iff.mp hφ R v) u)

/-- Omniscience necessitation $(LO^{NEC}_I)$ fails in `DI` over any nonempty atom type `K`. -/
theorem not_di_loNec {K : Type u} [Nonempty K] :
    ¬ LONec (DIFormula.IsKripkeValid (K := K)) DIFormula.neg DIFormula.ignd := by
  obtain ⟨p⟩ := ‹Nonempty K›
  intro hnec
  let φ : DIFormula K := (DIFormula.var p).or (DIFormula.var p).neg
  have hvalid : φ.IsKripkeValid :=
    DIFormula.isKripkeValid_iff.mpr fun _ _ _ _ ↦
      DIFormula.validInModel_iff.mpr fun _ ↦ by
        simp only [φ, DIFormula.satisfies_or, DIFormula.satisfies_neg]; exact Classical.em _
  have hcm := DIFormula.validInModel_iff.mp
    (DIFormula.isKripkeValid_iff.mp (hnec φ hvalid)
      (∅ : SetRel (ULift.{u} Unit) (ULift.{u} Unit)) (fun _ ↦ {ULift.up ()}))
    (ULift.up ())
  rw [DIFormula.satisfies_neg, DIFormula.satisfies_ignd] at hcm
  exact hcm ⟨by simp [φ], fun _ _ hmem _ ↦ hmem⟩

/-- Closure under valid equivalence $(LO^{RE}_I)$ holds in `IW` for every atom type `K`. -/
theorem iw_loRE (K : Type u) :
    LORE (contingencyIsKripkeValid (K := K))
      ContingencyFormula.iff ContingencyFormula.neg ContingencyFormula.cont := by
  intro φ ψ hiff
  refine contingencyIsKripkeValid_iff.mpr fun W _ R v ↦
    ContingencyFormula.validInModel_iff.mpr fun w ↦ ?_
  have heq : φ.truthSet R v = ψ.truthSet R v := by
    ext u
    exact ContingencyFormula.satisfies_iff.mp
      (ContingencyFormula.validInModel_iff.mp (contingencyIsKripkeValid_iff.mp hiff R v) u)
  rw [ContingencyFormula.satisfies_iff, ContingencyFormula.satisfies_neg,
    ContingencyFormula.satisfies_neg, ContingencyFormula.satisfies_iff_mem_truthSet,
    ContingencyFormula.satisfies_iff_mem_truthSet, ContingencyFormula.truthSet_cont,
    ContingencyFormula.truthSet_cont, heq]

/-- Closure under valid equivalence $(LO^{RE}_I)$ holds in `IU` for every atom type `K`. -/
theorem iu_loRE (K : Type u) :
    LORE (IUFormula.IsKripkeValid (K := K)) IUFormula.iff IUFormula.neg IUFormula.iu := by
  intro φ ψ hiff
  refine IUFormula.isKripkeValid_iff.mpr fun W _ R v ↦
    IUFormula.validInModel_iff.mpr fun w ↦ ?_
  have hequiv : ∀ u : W, φ.Satisfies R v u ↔ ψ.Satisfies R v u := fun u ↦
    IUFormula.satisfies_iff.mp
      (IUFormula.validInModel_iff.mp (IUFormula.isKripkeValid_iff.mp hiff R v) u)
  simp only [IUFormula.satisfies_iff, IUFormula.satisfies_neg, IUFormula.satisfies_iu, hequiv]

/-- Closure under valid equivalence $(LO^{RE}_I)$ holds in `DI` for every atom type `K`. -/
theorem di_loRE (K : Type u) :
    LORE (DIFormula.IsKripkeValid (K := K)) DIFormula.iff DIFormula.neg DIFormula.ignd := by
  intro φ ψ hiff
  refine DIFormula.isKripkeValid_iff.mpr fun W _ R v ↦
    DIFormula.validInModel_iff.mpr fun w ↦ ?_
  have hequiv : ∀ u : W, φ.Satisfies R v u ↔ ψ.Satisfies R v u := fun u ↦
    DIFormula.satisfies_iff.mp
      (DIFormula.validInModel_iff.mp (DIFormula.isKripkeValid_iff.mp hiff R v) u)
  simp only [DIFormula.satisfies_iff, DIFormula.satisfies_neg, DIFormula.satisfies_ignd, hequiv]

end StandardKripkeOmniscience

section HyperintensionalOmniscience

universe u

private noncomputable def twoWorldGraspedModel (K : Type u) :
    TopicSensitiveModel K (ULift.{u} Bool) (TwoSetTopic K Set.univ) where
  rel := twoWorldRel.{u}
  val := twoWorldVal
  topic := TwoSetTopic.topicModel Set.univ

private noncomputable def oneWorldTopicModel {K : Type u} (S : Set K) :
    TopicSensitiveModel K (ULift.{u} Unit) (TwoSetTopic K S) where
  rel := ∅
  val _ := Set.univ
  topic := TwoSetTopic.topicModel S

/-- Closure under valid implication $(LO^\to_I)$ fails in `HIW` over any nonempty atom type `K`. -/
theorem not_hiw_loImp {K : Type u} [Nonempty K] :
    ¬ LOImp (HIWFormula.IsValid (K := K)) HIWFormula.imp HIWFormula.neg HIWFormula.iw := by
  obtain ⟨p⟩ := ‹Nonempty K›
  intro hlo
  let φ : HIWFormula K := (HIWFormula.var p).and (HIWFormula.var p).neg
  let ψ : HIWFormula K := HIWFormula.var p
  have hvalid : (φ.imp ψ).IsValid :=
    HIWFormula.isValid_iff.mpr fun _ _ _ _ _ ↦ HIWFormula.validInModel_iff.mpr fun _ ↦ by simp [φ]
  have hcm := HIWFormula.validInModel_iff.mp
    (HIWFormula.isValid_iff.mp (hlo φ ψ hvalid) (twoWorldGraspedModel K)) (ULift.up true)
  rw [HIWFormula.satisfies_imp, HIWFormula.satisfies_neg, HIWFormula.satisfies_neg] at hcm
  apply hcm
  · simp [φ, twoWorldGraspedModel]
  · rw [HIWFormula.satisfies_iw]
    refine Or.inr ⟨⟨ULift.up true, Or.inr rfl, ?_⟩, ⟨ULift.up false, Or.inl rfl, ?_⟩⟩ <;>
      simp [ψ, twoWorldGraspedModel, twoWorldVal]

/-- Closure under valid implication $(LO^\to_I)$ fails in `HIU` over any nonempty atom type `K`. -/
theorem not_hiu_loImp {K : Type u} [Nonempty K] :
    ¬ LOImp (HIUFormula.IsValid (K := K)) HIUFormula.imp HIUFormula.neg HIUFormula.iu := by
  obtain ⟨p⟩ := ‹Nonempty K›
  intro hlo
  let φ : HIUFormula K := (HIUFormula.var p).and (HIUFormula.var p).neg
  let ψ : HIUFormula K := HIUFormula.var p
  have hvalid : (φ.imp ψ).IsValid :=
    HIUFormula.isValid_iff.mpr fun _ _ _ _ _ ↦ HIUFormula.validInModel_iff.mpr fun _ ↦ by simp [φ]
  have hcm := HIUFormula.validInModel_iff.mp
    (HIUFormula.isValid_iff.mp (hlo φ ψ hvalid) (twoWorldGraspedModel K)) (ULift.up true)
  rw [HIUFormula.satisfies_imp, HIUFormula.satisfies_neg, HIUFormula.satisfies_neg] at hcm
  apply hcm
  · simp [φ, twoWorldGraspedModel]
  · rw [HIUFormula.satisfies_iu]
    refine Or.inr ⟨?_, ⟨ULift.up false, Or.inl rfl, ?_⟩⟩ <;>
      simp [ψ, twoWorldGraspedModel, twoWorldVal]

/-- Closure under valid implication $(LO^\to_I)$ fails in `HDI` over any nonempty atom type `K`. -/
theorem not_hdi_loImp {K : Type u} [Nonempty K] :
    ¬ LOImp (HDIFormula.IsValid (K := K)) HDIFormula.imp HDIFormula.neg HDIFormula.ignd := by
  obtain ⟨p⟩ := ‹Nonempty K›
  intro hlo
  let φ : HDIFormula K := (HDIFormula.var p).and (HDIFormula.var p).neg
  let ψ : HDIFormula K := HDIFormula.var p
  have hvalid : (φ.imp ψ).IsValid :=
    HDIFormula.isValid_iff.mpr fun _ _ _ _ _ ↦ HDIFormula.validInModel_iff.mpr fun _ ↦ by simp [φ]
  have hcm := HDIFormula.validInModel_iff.mp
    (HDIFormula.isValid_iff.mp (hlo φ ψ hvalid) (twoWorldGraspedModel K)) (ULift.up true)
  rw [HDIFormula.satisfies_imp, HDIFormula.satisfies_neg, HDIFormula.satisfies_neg] at hcm
  apply hcm
  · simp [φ, twoWorldGraspedModel]
  · rw [HDIFormula.satisfies_ignd]
    refine ⟨by simp [ψ, twoWorldGraspedModel], by simp [ψ, twoWorldGraspedModel, twoWorldVal],
      fun w' hne hw' hsat ↦ ?_⟩
    rcases hw' with h1 | h2
    · rw [Prod.mk.injEq] at h1; rw [h1.2] at hsat
      simp [ψ, twoWorldGraspedModel, twoWorldVal] at hsat
    · rw [Set.mem_singleton_iff, Prod.mk.injEq] at h2; exact hne h2.2

/-- Omniscience necessitation $(LO^{NEC}_I)$ fails in `HIW` over any nonempty atom type `K`. -/
theorem not_hiw_loNec {K : Type u} [Nonempty K] :
    ¬ LONec (HIWFormula.IsValid (K := K)) HIWFormula.neg HIWFormula.iw := by
  obtain ⟨p⟩ := ‹Nonempty K›
  intro hnec
  let φ : HIWFormula K := (HIWFormula.var p).or (HIWFormula.var p).neg
  have hvalid : φ.IsValid :=
    HIWFormula.isValid_iff.mpr fun _ _ _ _ _ ↦ HIWFormula.validInModel_iff.mpr fun _ ↦ by
      simp [φ, Classical.em]
  have hcm := HIWFormula.validInModel_iff.mp
    (HIWFormula.isValid_iff.mp (hnec φ hvalid) (oneWorldTopicModel (∅ : Set K))) (ULift.up ())
  rw [HIWFormula.satisfies_neg, HIWFormula.satisfies_iw] at hcm
  exact hcm (Or.inl (by simp [φ, oneWorldTopicModel]))

/-- Omniscience necessitation $(LO^{NEC}_I)$ fails in `HIU` over any nonempty atom type `K`. -/
theorem not_hiu_loNec {K : Type u} [Nonempty K] :
    ¬ LONec (HIUFormula.IsValid (K := K)) HIUFormula.neg HIUFormula.iu := by
  obtain ⟨p⟩ := ‹Nonempty K›
  intro hnec
  let φ : HIUFormula K := (HIUFormula.var p).or (HIUFormula.var p).neg
  have hvalid : φ.IsValid :=
    HIUFormula.isValid_iff.mpr fun _ _ _ _ _ ↦ HIUFormula.validInModel_iff.mpr fun _ ↦ by
      simp [φ, Classical.em]
  have hcm := HIUFormula.validInModel_iff.mp
    (HIUFormula.isValid_iff.mp (hnec φ hvalid) (oneWorldTopicModel (∅ : Set K))) (ULift.up ())
  rw [HIUFormula.satisfies_neg, HIUFormula.satisfies_iu] at hcm
  exact hcm (Or.inl (by simp [φ, oneWorldTopicModel]))

/-- Omniscience necessitation $(LO^{NEC}_I)$ fails in `HDI` over any nonempty atom type `K`. -/
theorem not_hdi_loNec {K : Type u} [Nonempty K] :
    ¬ LONec (HDIFormula.IsValid (K := K)) HDIFormula.neg HDIFormula.ignd := by
  obtain ⟨p⟩ := ‹Nonempty K›
  intro hnec
  let φ : HDIFormula K := (HDIFormula.var p).or (HDIFormula.var p).neg
  have hvalid : φ.IsValid :=
    HDIFormula.isValid_iff.mpr fun _ _ _ _ _ ↦ HDIFormula.validInModel_iff.mpr fun _ ↦ by
      simp [φ, Classical.em]
  have hcm := HDIFormula.validInModel_iff.mp
    (HDIFormula.isValid_iff.mp (hnec φ hvalid) (oneWorldTopicModel (Set.univ : Set K)))
    (ULift.up ())
  rw [HDIFormula.satisfies_neg, HDIFormula.satisfies_ignd] at hcm
  exact hcm ⟨by simp [φ, oneWorldTopicModel], by simp [φ, oneWorldTopicModel], fun _ _ h _ ↦ h⟩

/-- Closure under valid equivalence $(LO^{RE}_I)$ fails in `HIW` over any nontrivial atom type
`K`. -/
theorem not_hiw_loRE {K : Type u} [Nontrivial K] :
    ¬ LORE (HIWFormula.IsValid (K := K)) HIWFormula.iff HIWFormula.neg HIWFormula.iw := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne K
  intro hre
  let φ : HIWFormula K := (HIWFormula.var p).or (HIWFormula.var p).neg
  let ψ : HIWFormula K := (HIWFormula.var q).or (HIWFormula.var q).neg
  have hvalid : (φ.iff ψ).IsValid :=
    HIWFormula.isValid_iff.mpr fun _ _ _ _ _ ↦ HIWFormula.validInModel_iff.mpr fun _ ↦ by
      simp [φ, ψ, Classical.em]
  have hcm := HIWFormula.validInModel_iff.mp
    (HIWFormula.isValid_iff.mp (hre φ ψ hvalid) (oneWorldTopicModel ({p} : Set K))) (ULift.up ())
  rw [HIWFormula.satisfies_iff, HIWFormula.satisfies_neg, HIWFormula.satisfies_neg] at hcm
  have hφ_not_iw : ¬ φ.iw.Satisfies (oneWorldTopicModel ({p} : Set K)) (ULift.up ()) := by
    simp [φ, oneWorldTopicModel]
  have hψ_iw : ψ.iw.Satisfies (oneWorldTopicModel ({p} : Set K)) (ULift.up ()) :=
    HIWFormula.satisfies_iw.mpr (Or.inl (by simp [ψ, oneWorldTopicModel, hpq.symm]))
  exact hcm.mp hφ_not_iw hψ_iw

/-- Closure under valid equivalence $(LO^{RE}_I)$ fails in `HIU` over any nontrivial atom type
`K`. -/
theorem not_hiu_loRE {K : Type u} [Nontrivial K] :
    ¬ LORE (HIUFormula.IsValid (K := K)) HIUFormula.iff HIUFormula.neg HIUFormula.iu := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne K
  intro hre
  let φ : HIUFormula K := (HIUFormula.var p).or (HIUFormula.var p).neg
  let ψ : HIUFormula K := (HIUFormula.var q).or (HIUFormula.var q).neg
  have hvalid : (φ.iff ψ).IsValid :=
    HIUFormula.isValid_iff.mpr fun _ _ _ _ _ ↦ HIUFormula.validInModel_iff.mpr fun _ ↦ by
      simp [φ, ψ, Classical.em]
  have hcm := HIUFormula.validInModel_iff.mp
    (HIUFormula.isValid_iff.mp (hre φ ψ hvalid) (oneWorldTopicModel ({p} : Set K))) (ULift.up ())
  rw [HIUFormula.satisfies_iff, HIUFormula.satisfies_neg, HIUFormula.satisfies_neg] at hcm
  have hφ_not_iu : ¬ φ.iu.Satisfies (oneWorldTopicModel ({p} : Set K)) (ULift.up ()) := by
    simp [φ, oneWorldTopicModel]
  have hψ_iu : ψ.iu.Satisfies (oneWorldTopicModel ({p} : Set K)) (ULift.up ()) :=
    HIUFormula.satisfies_iu.mpr (Or.inl (by simp [ψ, oneWorldTopicModel, hpq.symm]))
  exact hcm.mp hφ_not_iu hψ_iu

/-- Closure under valid equivalence $(LO^{RE}_I)$ fails in `HDI` over any nontrivial atom type
`K`. -/
theorem not_hdi_loRE {K : Type u} [Nontrivial K] :
    ¬ LORE (HDIFormula.IsValid (K := K)) HDIFormula.iff HDIFormula.neg HDIFormula.ignd := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne K
  intro hre
  let φ : HDIFormula K := (HDIFormula.var p).or (HDIFormula.var p).neg
  let ψ : HDIFormula K := (HDIFormula.var q).or (HDIFormula.var q).neg
  have hvalid : (φ.iff ψ).IsValid :=
    HDIFormula.isValid_iff.mpr fun _ _ _ _ _ ↦ HDIFormula.validInModel_iff.mpr fun _ ↦ by
      simp [φ, ψ, Classical.em]
  have hcm := HDIFormula.validInModel_iff.mp
    (HDIFormula.isValid_iff.mp (hre φ ψ hvalid) (oneWorldTopicModel ({p} : Set K))) (ULift.up ())
  rw [HDIFormula.satisfies_iff, HDIFormula.satisfies_neg, HDIFormula.satisfies_neg] at hcm
  have hφ_ignd : φ.ignd.Satisfies (oneWorldTopicModel ({p} : Set K)) (ULift.up ()) :=
    HDIFormula.satisfies_ignd.mpr
      ⟨by simp [φ, oneWorldTopicModel], by simp [φ, oneWorldTopicModel], fun _ _ h _ ↦ h⟩
  have hψ_not_ignd : ¬ ψ.ignd.Satisfies (oneWorldTopicModel ({p} : Set K)) (ULift.up ()) := by
    simp [ψ, oneWorldTopicModel, hpq.symm]
  exact hcm.mpr hψ_not_ignd hφ_ignd

end HyperintensionalOmniscience

end Papers.arxiv_2603_09569
