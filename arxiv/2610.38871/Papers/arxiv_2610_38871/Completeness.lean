module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Joaquim T.
Waddington, Elaine Pimentel, "Connecting Base-Extension Semantics, Beth Semantics, and Ecumenical
Logic", arXiv:2610.38871 (v1), https://arxiv.org/abs/2610.38871. Original paper copyright (c)
2026 Victor Barroso-Nascimento, Joaquim T. Waddington, Elaine Pimentel, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/,
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs were translated and formalized in
Lean 4; no endorsement by or affiliation with the original authors or copyright holders is
implied. See README.md. -/

public import «Papers».arxiv_2610_38871.Semantics

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Completeness of Prawitz's System $\mathsf{NEp}$ via the Simulation Base

Extended subformulas, atomic mappings $\alpha : \Gamma^* \to \mathsf{At}$, Sandqvist-style
simulation bases $\mathcal{N}$, consistency of $\mathcal{N}$, the atomic lemma, the main
simulation lemma ($\forall S \supseteq \mathcal{N},\ \Vdash_S D \iff \vdash_S p^D$), backward
translation of $\mathcal{N}$-derivations to $\mathsf{NEp}$-derivations, and strong completeness
for finite contexts ($\Gamma \Vdash A \implies \Gamma \vdash_{\mathsf{NEp}} A$) in
`arXiv:2610.38871v1`.

## Main declarations

- `EcumenicalBeS.EcuFormula.IsSubformula`, `EcumenicalBeS.EcuFormula.IsSubformulaClosed`,
  `EcumenicalBeS.EcuFormula.subformulaClosure`: extended ecumenical subformula relation and
  finite subformula closure.
- `EcumenicalBeS.AtomicMapping`, `EcumenicalBeS.AtomicMapping.exists_of_finite`: injective
  atomic mappings preserving $\bot$ and intuitionistic atoms $p_i$.
- `EcumenicalBeS.IsSimulationRule`, `EcumenicalBeS.simulationBaseRules`,
  `EcumenicalBeS.simulationBase_consistent`, `EcumenicalBeS.simulationBase`: construction and
  consistency of the simulation base $\mathcal{N}$.
- `EcumenicalBeS.atomic_lemma`, `EcumenicalBeS.completeness_main`,
  `EcumenicalBeS.nep_completeness`: atomic context equivalence in extensions of $\mathcal{N}$,
  structural equivalence between support and derivability of simulated atoms, and completeness of
  $\mathsf{NEp}$ over infinite atomic carriers.
-/

@[expose] public section

universe u

namespace EcumenicalBeS

open PaperLib

namespace EcuFormula

/-- Extended subformula relation `IsSubformula B A` ($B$ is a subformula of $A$), including $p_i$
and $\neg p_i$ under $p_c$, $\neg A$ and $\neg B$ under $A \lor_c B$, and $\neg B$ under
$A \to_c B$. -/
inductive IsSubformula {At : Type u} : EcuFormula At → EcuFormula At → Prop
  /-- Reflexivity: every formula is a subformula of itself. -/
  | refl (A : EcuFormula At) : IsSubformula A A
  /-- $p_i$ is a subformula of $p_c$. -/
  | atomC_atomI (p : At) : IsSubformula (.atomI p) (.atomC p)
  /-- $\neg p_i$ is a subformula of $p_c$. -/
  | atomC_neg (p : At) : IsSubformula (.neg (.atomI p)) (.atomC p)
  /-- Subformulas of $A$ are subformulas of $\neg A$. -/
  | neg {B A : EcuFormula At} : IsSubformula B A → IsSubformula B (.neg A)
  /-- Subformulas of $A$ are subformulas of $A \land B$. -/
  | and_left {C A B : EcuFormula At} : IsSubformula C A → IsSubformula C (.and A B)
  /-- Subformulas of $B$ are subformulas of $A \land B$. -/
  | and_right {C A B : EcuFormula At} : IsSubformula C B → IsSubformula C (.and A B)
  /-- Subformulas of $A$ are subformulas of $A \lor_i B$. -/
  | orI_left {C A B : EcuFormula At} : IsSubformula C A → IsSubformula C (.orI A B)
  /-- Subformulas of $B$ are subformulas of $A \lor_i B$. -/
  | orI_right {C A B : EcuFormula At} : IsSubformula C B → IsSubformula C (.orI A B)
  /-- Subformulas of $A$ are subformulas of $A \to_i B$. -/
  | impI_left {C A B : EcuFormula At} : IsSubformula C A → IsSubformula C (.impI A B)
  /-- Subformulas of $B$ are subformulas of $A \to_i B$. -/
  | impI_right {C A B : EcuFormula At} : IsSubformula C B → IsSubformula C (.impI A B)
  /-- Subformulas of $A$ are subformulas of $A \lor_c B$. -/
  | orC_left {C A B : EcuFormula At} : IsSubformula C A → IsSubformula C (.orC A B)
  /-- Subformulas of $B$ are subformulas of $A \lor_c B$. -/
  | orC_right {C A B : EcuFormula At} : IsSubformula C B → IsSubformula C (.orC A B)
  /-- Subformulas of $\neg A$ are subformulas of $A \lor_c B$. -/
  | orC_neg_left {C A B : EcuFormula At} : IsSubformula C (.neg A) → IsSubformula C (.orC A B)
  /-- Subformulas of $\neg B$ are subformulas of $A \lor_c B$. -/
  | orC_neg_right {C A B : EcuFormula At} : IsSubformula C (.neg B) → IsSubformula C (.orC A B)
  /-- Subformulas of $A$ are subformulas of $A \to_c B$. -/
  | impC_left {C A B : EcuFormula At} : IsSubformula C A → IsSubformula C (.impC A B)
  /-- Subformulas of $B$ are subformulas of $A \to_c B$. -/
  | impC_right {C A B : EcuFormula At} : IsSubformula C B → IsSubformula C (.impC A B)
  /-- Subformulas of $\neg B$ are subformulas of $A \to_c B$. -/
  | impC_neg_right {C A B : EcuFormula At} : IsSubformula C (.neg B) → IsSubformula C (.impC A B)

/-- Transitivity of `IsSubformula`. -/
theorem IsSubformula.trans {At : Type u} {A B C : EcuFormula At}
    (hAB : IsSubformula A B) (hBC : IsSubformula B C) : IsSubformula A C := by
  induction hBC with
  | refl => exact hAB
  | atomC_atomI p =>
    cases hAB with
    | refl => exact atomC_atomI p
  | atomC_neg p =>
    cases hAB with
    | refl => exact atomC_neg p
    | neg h =>
      cases h with
      | refl => exact atomC_atomI p
  | neg _ ih => exact neg (ih hAB)
  | and_left _ ih => exact and_left (ih hAB)
  | and_right _ ih => exact and_right (ih hAB)
  | orI_left _ ih => exact orI_left (ih hAB)
  | orI_right _ ih => exact orI_right (ih hAB)
  | impI_left _ ih => exact impI_left (ih hAB)
  | impI_right _ ih => exact impI_right (ih hAB)
  | orC_left _ ih => exact orC_left (ih hAB)
  | orC_right _ ih => exact orC_right (ih hAB)
  | orC_neg_left _ ih => exact orC_neg_left (ih hAB)
  | orC_neg_right _ ih => exact orC_neg_right (ih hAB)
  | impC_left _ ih => exact impC_left (ih hAB)
  | impC_right _ ih => exact impC_right (ih hAB)
  | impC_neg_right _ ih => exact impC_neg_right (ih hAB)

/-- Every formula has finitely many subformulas. -/
theorem IsSubformula.finite_setOf {At : Type u} (A : EcuFormula At) :
    {B : EcuFormula At | IsSubformula B A}.Finite := by
  induction A with
  | bot =>
    refine (Set.finite_singleton .bot).subset (fun B h ↦ ?_)
    cases h
    rfl
  | atomI p =>
    refine (Set.finite_singleton (.atomI p)).subset (fun B h ↦ ?_)
    cases h
    rfl
  | atomC p =>
    refine (((Set.finite_singleton (.atomC p)).insert (.atomI p)).insert
      (.neg (.atomI p))).subset (fun B h ↦ ?_)
    cases h <;> simp
  | neg A ih =>
    refine (ih.insert (.neg A)).subset (fun B h ↦ ?_)
    cases h with
    | refl => exact Set.mem_insert _ _
    | neg h' => exact Set.mem_insert_of_mem _ h'
  | and A B ihA ihB =>
    refine ((ihA.union ihB).insert (.and A B)).subset (fun C h ↦ ?_)
    cases h with
    | refl => exact Set.mem_insert _ _
    | and_left h' => exact Set.mem_insert_of_mem _ (Or.inl h')
    | and_right h' => exact Set.mem_insert_of_mem _ (Or.inr h')
  | orI A B ihA ihB =>
    refine ((ihA.union ihB).insert (.orI A B)).subset (fun C h ↦ ?_)
    cases h with
    | refl => exact Set.mem_insert _ _
    | orI_left h' => exact Set.mem_insert_of_mem _ (Or.inl h')
    | orI_right h' => exact Set.mem_insert_of_mem _ (Or.inr h')
  | orC A B ihA ihB =>
    have hnegA : {C : EcuFormula At | IsSubformula C (.neg A)}.Finite := by
      refine (ihA.insert (.neg A)).subset (fun C h ↦ ?_)
      cases h with
      | refl => exact Set.mem_insert _ _
      | neg h' => exact Set.mem_insert_of_mem _ h'
    have hnegB : {C : EcuFormula At | IsSubformula C (.neg B)}.Finite := by
      refine (ihB.insert (.neg B)).subset (fun C h ↦ ?_)
      cases h with
      | refl => exact Set.mem_insert _ _
      | neg h' => exact Set.mem_insert_of_mem _ h'
    refine ((((ihA.union ihB).union (hnegA.union hnegB)).insert (.orC A B))).subset
      (fun C h ↦ ?_)
    cases h with
    | refl => exact Set.mem_insert _ _
    | orC_left h' => exact Set.mem_insert_of_mem _ (Or.inl (Or.inl h'))
    | orC_right h' => exact Set.mem_insert_of_mem _ (Or.inl (Or.inr h'))
    | orC_neg_left h' => exact Set.mem_insert_of_mem _ (Or.inr (Or.inl h'))
    | orC_neg_right h' => exact Set.mem_insert_of_mem _ (Or.inr (Or.inr h'))
  | impI A B ihA ihB =>
    refine ((ihA.union ihB).insert (.impI A B)).subset (fun C h ↦ ?_)
    cases h with
    | refl => exact Set.mem_insert _ _
    | impI_left h' => exact Set.mem_insert_of_mem _ (Or.inl h')
    | impI_right h' => exact Set.mem_insert_of_mem _ (Or.inr h')
  | impC A B ihA ihB =>
    have hnegB : {C : EcuFormula At | IsSubformula C (.neg B)}.Finite := by
      refine (ihB.insert (.neg B)).subset (fun C h ↦ ?_)
      cases h with
      | refl => exact Set.mem_insert _ _
      | neg h' => exact Set.mem_insert_of_mem _ h'
    refine (((ihA.union ihB).union hnegB).insert (.impC A B)).subset (fun C h ↦ ?_)
    cases h with
    | refl => exact Set.mem_insert _ _
    | impC_left h' => exact Set.mem_insert_of_mem _ (Or.inl (Or.inl h'))
    | impC_right h' => exact Set.mem_insert_of_mem _ (Or.inl (Or.inr h'))
    | impC_neg_right h' => exact Set.mem_insert_of_mem _ (Or.inr h')

/-- Closure of a formula set `U` under `IsSubformula`. -/
def IsSubformulaClosed {At : Type u} (U : Set (EcuFormula At)) : Prop :=
  ∀ ⦃A B : EcuFormula At⦄, B ∈ U → IsSubformula A B → A ∈ U

/-- Subformula closure $\Delta^*$ of a formula set $\Delta$. -/
def subformulaClosure {At : Type u} (Δ : Set (EcuFormula At)) : Set (EcuFormula At) :=
  {A | ∃ B ∈ Δ, IsSubformula A B}

theorem subset_subformulaClosure {At : Type u} (Δ : Set (EcuFormula At)) :
    Δ ⊆ subformulaClosure Δ :=
  fun A hA ↦ ⟨A, hA, IsSubformula.refl A⟩

theorem isSubformulaClosed_subformulaClosure {At : Type u} (Δ : Set (EcuFormula At)) :
    IsSubformulaClosed (subformulaClosure Δ) := by
  rintro A B ⟨C, hC, hBC⟩ hAB
  exact ⟨C, hC, hAB.trans hBC⟩

theorem subformulaClosure_finite {At : Type u} {Δ : Set (EcuFormula At)} (hΔ : Δ.Finite) :
    (subformulaClosure Δ).Finite :=
  (hΔ.biUnion fun B _ ↦ IsSubformula.finite_setOf B).subset
    (fun _ ⟨_, hB, hAB⟩ ↦ Set.mem_biUnion hB hAB)

private def weight {At : Type u} : EcuFormula At → ℕ
  | .bot => 1
  | .atomI _ => 1
  | .atomC _ => 3
  | .neg A => A.weight + 1
  | .and A B => A.weight + B.weight + 1
  | .orI A B => A.weight + B.weight + 1
  | .orC A B => A.weight + B.weight + 4
  | .impI A B => A.weight + B.weight + 1
  | .impC A B => A.weight + B.weight + 3

end EcuFormula

/-- An atomic mapping $\alpha : \Gamma^* \to \mathsf{At}$ sending $\bot$ to $\bot$, each $p_i$ to
$p$, and injecting a subformula-closed set `U` into `BasicSentence At`. -/
structure AtomicMapping (At : Type u) (U : Set (EcuFormula At)) where
  /-- Underlying function assigning a basic sentence to each formula. -/
  toFun : EcuFormula At → BasicSentence At
  /-- Preservation of $\bot$. -/
  map_bot' : toFun .bot = .bot
  /-- Preservation of intuitionistic atomic propositions $p_i$. -/
  map_atomI' : ∀ p : At, toFun (.atomI p) = .atom p
  /-- Only $\bot$ maps to $\bot$ among elements of `U`. -/
  map_ne_bot' : ∀ ⦃D : EcuFormula At⦄, D ∈ U → toFun D = .bot → D = .bot
  /-- Injectivity on `U`. -/
  injOn' : Set.InjOn toFun U

namespace AtomicMapping

variable {At : Type u} {U : Set (EcuFormula At)}

instance : CoeFun (AtomicMapping At U) (fun _ ↦ EcuFormula At → BasicSentence At) :=
  ⟨AtomicMapping.toFun⟩

@[simp]
theorem map_bot (α : AtomicMapping At U) : α .bot = .bot := α.map_bot'

@[simp]
theorem map_atomI (α : AtomicMapping At U) (p : At) : α (.atomI p) = .atom p := α.map_atomI' p

theorem eq_bot_of_map_eq_bot (α : AtomicMapping At U) {D : EcuFormula At}
    (hD : D ∈ U) (h : α D = .bot) : D = .bot :=
  α.map_ne_bot' hD h

theorem injOn (α : AtomicMapping At U) : Set.InjOn α U := α.injOn'

theorem eq_of_mem (α : AtomicMapping At U) {A B : EcuFormula At}
    (hA : A ∈ U) (hB : B ∈ U) (h : α A = α B) : A = B :=
  α.injOn' hA hB h

/-- Existence of an atomic mapping on any finite formula set `U` when `At` is infinite. -/
theorem exists_of_finite [Infinite At] {U : Set (EcuFormula At)} (hU : U.Finite) :
    Nonempty (AtomicMapping At U) := by
  classical
  let used : Set At := {p | EcuFormula.atomI p ∈ U}
  have hused : used.Finite := Set.Finite.preimage (fun _ _ _ _ h ↦ by cases h; rfl) hU
  have havail : Set.Infinite (usedᶜ : Set At) := hused.infinite_compl
  let U_nb : Set (EcuFormula At) := {D ∈ U | D ≠ .bot ∧ ∀ p : At, D ≠ .atomI p}
  have hU_nb : U_nb.Finite := hU.subset (fun _ h ↦ h.1)
  let F : Finset (EcuFormula At) := hU_nb.toFinset
  let eF : F ≃ Fin F.card := F.equivFin
  let embN : ℕ ↪ {a : At // a ∉ used} := havail.natEmbedding
  let freshAtom : EcuFormula At → At := fun D ↦
    if hD : D ∈ F then (embN (eF ⟨D, hD⟩ : ℕ)).1 else Classical.arbitrary At
  have hfresh_not_used : ∀ D ∈ F, freshAtom D ∉ used := by
    intro D hD
    simp only [freshAtom, dite_eq_left hD]
    exact (embN (eF ⟨D, hD⟩ : ℕ)).2
  have hfresh_inj : Set.InjOn freshAtom (F : Set (EcuFormula At)) := by
    intro D₁ hD₁ D₂ hD₂ heq
    have h₁ : D₁ ∈ F := Finset.mem_coe.mp hD₁
    have h₂ : D₂ ∈ F := Finset.mem_coe.mp hD₂
    dsimp only [freshAtom] at heq
    rw [dite_eq_left h₁, dite_eq_left h₂] at heq
    have hsub : embN (eF ⟨D₁, h₁⟩ : ℕ) = embN (eF ⟨D₂, h₂⟩ : ℕ) := Subtype.ext heq
    have hfin : (eF ⟨D₁, h₁⟩ : ℕ) = (eF ⟨D₂, h₂⟩ : ℕ) := embN.injective hsub
    have heqF : (⟨D₁, h₁⟩ : F) = ⟨D₂, h₂⟩ := eF.injective (Fin.ext hfin)
    exact congrArg Subtype.val heqF
  let g : EcuFormula At → BasicSentence At := fun D ↦ match D with
    | .bot => .bot
    | .atomI p => .atom p
    | D => .atom (freshAtom D)
  refine ⟨⟨g, rfl, fun _ ↦ rfl, ?_, ?_⟩⟩
  · intro D _ hbot
    cases D <;> simp [g] at hbot ⊢
  · intro D₁ hD₁ D₂ hD₂ heq
    cases D₁ with
    | bot =>
      cases D₂ with
      | bot => rfl
      | atomI q => simp [g] at heq
      | atomC _ | neg _ | and _ _ | orI _ _ | orC _ _ | impI _ _ | impC _ _ => simp [g] at heq
    | atomI p =>
      cases D₂ with
      | bot => simp [g] at heq
      | atomI q =>
        simp only [g, BasicSentence.atom_inj] at heq
        rw [heq]
      | atomC _ | neg _ | and _ _ | orI _ _ | orC _ _ | impI _ _ | impC _ _ =>
        simp only [g, BasicSentence.atom_inj] at heq
        have hmemF : _ ∈ F := hU_nb.mem_toFinset.mpr ⟨hD₂, by simp, fun _ h ↦ by cases h⟩
        exact False.elim (hfresh_not_used _ hmemF (by simpa [used, ← heq] using hD₁))
    | atomC _ | neg _ | and _ _ | orI _ _ | orC _ _ | impI _ _ | impC _ _ =>
      have hmemF₁ : _ ∈ F := hU_nb.mem_toFinset.mpr ⟨hD₁, by simp, fun _ h ↦ by cases h⟩
      cases D₂ with
      | bot => simp [g] at heq
      | atomI q =>
        simp only [g, BasicSentence.atom_inj] at heq
        exact False.elim (hfresh_not_used _ hmemF₁ (by simpa [used, heq] using hD₂))
      | atomC _ | neg _ | and _ _ | orI _ _ | orC _ _ | impI _ _ | impC _ _ =>
        have hmemF₂ : _ ∈ F := hU_nb.mem_toFinset.mpr ⟨hD₂, by simp, fun _ h ↦ by cases h⟩
        simp only [g, BasicSentence.atom_inj] at heq
        exact hfresh_inj hmemF₁ hmemF₂ heq

end AtomicMapping

section SimulationBase

/-- One-premise atomic rule constructor for simulation bases. -/
@[reducible]
def simRule1 {At : Type u} (Δ : Set (BasicSentence At)) (hΔ : Δ.Finite)
    (p q : BasicSentence At) : BaseExtension.AtomicRule (BasicSentence At) where
  premises := [⟨Δ, hΔ, p⟩]
  conclusion := q

/-- Two-premise atomic rule constructor for simulation bases. -/
@[reducible]
def simRule2 {At : Type u} (p₁ p₂ q : BasicSentence At) :
    BaseExtension.AtomicRule (BasicSentence At) where
  premises := [⟨∅, Set.finite_empty, p₁⟩, ⟨∅, Set.finite_empty, p₂⟩]
  conclusion := q

/-- Three-premise atomic rule constructor for simulation bases. -/
@[reducible]
def simRule3 {At : Type u} (p₁ : BasicSentence At)
    (Δ₂ : Set (BasicSentence At)) (hΔ₂ : Δ₂.Finite) (p₂ : BasicSentence At)
    (Δ₃ : Set (BasicSentence At)) (hΔ₃ : Δ₃.Finite) (p₃ q : BasicSentence At) :
    BaseExtension.AtomicRule (BasicSentence At) where
  premises := [⟨∅, Set.finite_empty, p₁⟩, ⟨Δ₂, hΔ₂, p₂⟩, ⟨Δ₃, hΔ₃, p₃⟩]
  conclusion := q

private lemma derives_simRule1 {At : Type u} {S : Set (BaseExtension.AtomicRule (BasicSentence At))}
    {Δ Γ : Set (BasicSentence At)} {hΔ : Δ.Finite} {p q : BasicSentence At}
    (hr : simRule1 Δ hΔ p q ∈ S)
    (hp : BaseExtension.AtomicDerives S (Γ ∪ Δ) p) :
    BaseExtension.AtomicDerives S Γ q := by
  refine BaseExtension.AtomicDerives.rule hr (fun prem hmem ↦ ?_)
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hp

private lemma derives_simRule2 {At : Type u} {S : Set (BaseExtension.AtomicRule (BasicSentence At))}
    {Γ : Set (BasicSentence At)} {p₁ p₂ q : BasicSentence At}
    (hr : simRule2 p₁ p₂ q ∈ S)
    (hp₁ : BaseExtension.AtomicDerives S Γ p₁)
    (hp₂ : BaseExtension.AtomicDerives S Γ p₂) :
    BaseExtension.AtomicDerives S Γ q := by
  refine BaseExtension.AtomicDerives.rule hr (fun prem hmem ↦ ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simpa using hp₁
  · simpa using hp₂

private lemma derives_simRule3 {At : Type u} {S : Set (BaseExtension.AtomicRule (BasicSentence At))}
    {Γ : Set (BasicSentence At)} {p₁ : BasicSentence At}
    {Δ₂ : Set (BasicSentence At)} {hΔ₂ : Δ₂.Finite} {p₂ : BasicSentence At}
    {Δ₃ : Set (BasicSentence At)} {hΔ₃ : Δ₃.Finite} {p₃ q : BasicSentence At}
    (hr : simRule3 p₁ Δ₂ hΔ₂ p₂ Δ₃ hΔ₃ p₃ q ∈ S)
    (hp₁ : BaseExtension.AtomicDerives S Γ p₁)
    (hp₂ : BaseExtension.AtomicDerives S (Γ ∪ Δ₂) p₂)
    (hp₃ : BaseExtension.AtomicDerives S (Γ ∪ Δ₃) p₃) :
    BaseExtension.AtomicDerives S Γ q := by
  refine BaseExtension.AtomicDerives.rule hr (fun prem hmem ↦ ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · simpa using hp₁
  · exact hp₂
  · exact hp₃

/-- Rules of the Sandqvist-style simulation base $\mathcal{N}$ over `U` and `α`. -/
inductive IsSimulationRule {At : Type u} (U : Set (EcuFormula At)) (α : AtomicMapping At U) :
    BaseExtension.AtomicRule (BasicSentence At) → Prop
  /-- Simulated $\to_i$-introduction rule. -/
  | impI_intro {A B : EcuFormula At} : .impI A B ∈ U →
      IsSimulationRule U α (simRule1 {α A} (Set.finite_singleton _) (α B) (α (.impI A B)))
  /-- Simulated $\to_i$-elimination rule. -/
  | impI_elim {A B : EcuFormula At} : .impI A B ∈ U →
      IsSimulationRule U α (simRule2 (α (.impI A B)) (α A) (α B))
  /-- Simulated left $\lor_i$-introduction rule. -/
  | orI_intro_left {A B : EcuFormula At} : .orI A B ∈ U →
      IsSimulationRule U α (simRule1 ∅ Set.finite_empty (α A) (α (.orI A B)))
  /-- Simulated right $\lor_i$-introduction rule. -/
  | orI_intro_right {A B : EcuFormula At} : .orI A B ∈ U →
      IsSimulationRule U α (simRule1 ∅ Set.finite_empty (α B) (α (.orI A B)))
  /-- Simulated $\lor_i$-elimination rule for an arbitrary basic sentence `q`. -/
  | orI_elim {A B : EcuFormula At} (q : BasicSentence At) : .orI A B ∈ U →
      IsSimulationRule U α
        (simRule3 (α (.orI A B)) {α A} (Set.finite_singleton _) q
          {α B} (Set.finite_singleton _) q q)
  /-- Simulated $\land$-introduction rule. -/
  | and_intro {A B : EcuFormula At} : .and A B ∈ U →
      IsSimulationRule U α (simRule2 (α A) (α B) (α (.and A B)))
  /-- Simulated left $\land$-elimination rule. -/
  | and_elim_left {A B : EcuFormula At} : .and A B ∈ U →
      IsSimulationRule U α (simRule1 ∅ Set.finite_empty (α (.and A B)) (α A))
  /-- Simulated right $\land$-elimination rule. -/
  | and_elim_right {A B : EcuFormula At} : .and A B ∈ U →
      IsSimulationRule U α (simRule1 ∅ Set.finite_empty (α (.and A B)) (α B))
  /-- Simulated $\bot$-elimination rule for an arbitrary basic sentence `q`. -/
  | bot_elim (q : BasicSentence At) :
      IsSimulationRule U α (simRule1 ∅ Set.finite_empty .bot q)
  /-- Simulated $\neg$-introduction rule. -/
  | neg_intro {A : EcuFormula At} : .neg A ∈ U →
      IsSimulationRule U α (simRule1 {α A} (Set.finite_singleton _) .bot (α (.neg A)))
  /-- Simulated $\neg$-elimination rule. -/
  | neg_elim {A : EcuFormula At} : .neg A ∈ U →
      IsSimulationRule U α (simRule2 (α A) (α (.neg A)) .bot)
  /-- Simulated $p_c$-introduction rule. -/
  | atomC_intro {p : At} : .atomC p ∈ U →
      IsSimulationRule U α
        (simRule1 {α (.neg (.atomI p))} (Set.finite_singleton _) .bot (α (.atomC p)))
  /-- Simulated $p_c$-elimination rule. -/
  | atomC_elim {p : At} : .atomC p ∈ U →
      IsSimulationRule U α (simRule2 (α (.atomC p)) (α (.neg (.atomI p))) .bot)
  /-- Simulated $\lor_c$-introduction rule. -/
  | orC_intro {A B : EcuFormula At} : .orC A B ∈ U →
      IsSimulationRule U α
        (simRule1 {α (.neg A), α (.neg B)} ((Set.finite_singleton _).insert _) .bot
          (α (.orC A B)))
  /-- Simulated $\lor_c$-elimination rule. -/
  | orC_elim {A B : EcuFormula At} : .orC A B ∈ U →
      IsSimulationRule U α
        (simRule3 (α (.orC A B)) ∅ Set.finite_empty (α (.neg A))
          ∅ Set.finite_empty (α (.neg B)) .bot)
  /-- Simulated $\to_c$-introduction rule. -/
  | impC_intro {A B : EcuFormula At} : .impC A B ∈ U →
      IsSimulationRule U α
        (simRule1 {α A, α (.neg B)} ((Set.finite_singleton _).insert _) .bot (α (.impC A B)))
  /-- Simulated $\to_c$-elimination rule. -/
  | impC_elim {A B : EcuFormula At} : .impC A B ∈ U →
      IsSimulationRule U α
        (simRule3 (α (.impC A B)) ∅ Set.finite_empty (α A) ∅ Set.finite_empty (α (.neg B)) .bot)

/-- The rule set of the simulation base $\mathcal{N}$ for `U` and `α`. -/
def simulationBaseRules {At : Type u} (U : Set (EcuFormula At)) (α : AtomicMapping At U) :
    Set (BaseExtension.AtomicRule (BasicSentence At)) :=
  {r | IsSimulationRule U α r}

private def classicalTruth {At : Type u} : EcuFormula At → Prop
  | .bot => False
  | .atomI _ => False
  | .atomC _ => False
  | .neg A => ¬ classicalTruth A
  | .and A B => classicalTruth A ∧ classicalTruth B
  | .orI A B => classicalTruth A ∨ classicalTruth B
  | .orC A B => classicalTruth A ∨ classicalTruth B
  | .impI A B => classicalTruth A → classicalTruth B
  | .impC A B => classicalTruth A → classicalTruth B

private noncomputable def simAtomVal {At : Type u} (U : Set (EcuFormula At))
    (α : AtomicMapping At U) (q : BasicSentence At) : Prop := by
  classical
  exact if h : ∃ D ∈ U, α D = q then classicalTruth h.choose else False

private lemma simAtomVal_map {At : Type u} (U : Set (EcuFormula At)) (α : AtomicMapping At U)
    {D : EcuFormula At} (hD : D ∈ U) :
    simAtomVal U α (α D) = classicalTruth D := by
  classical
  have hex : ∃ C ∈ U, α C = α D := ⟨D, hD, rfl⟩
  rw [simAtomVal, dite_eq_left hex]
  have heq : hex.choose = D := α.eq_of_mem hex.choose_spec.1 hD hex.choose_spec.2
  rw [heq]

private lemma simAtomVal_bot {At : Type u} (U : Set (EcuFormula At)) (α : AtomicMapping At U) :
    simAtomVal U α .bot = False := by
  classical
  by_cases hex : ∃ D ∈ U, α D = .bot
  · rw [simAtomVal, dite_eq_left hex]
    have hbot : hex.choose = .bot :=
      α.eq_bot_of_map_eq_bot hex.choose_spec.1 hex.choose_spec.2
    rw [hbot]
    rfl
  · rw [simAtomVal, dite_eq_right hex]

private lemma simAtomVal_sound {At : Type u} (U : Set (EcuFormula At))
    (hU : EcuFormula.IsSubformulaClosed U) (α : AtomicMapping At U)
    {Γ : Set (BasicSentence At)} {q : BasicSentence At}
    (hd : BaseExtension.AtomicDerives (simulationBaseRules U α) Γ q) :
    (∀ x ∈ Γ, simAtomVal U α x) → simAtomVal U α q := by
  induction hd with
  | hyp hx => exact fun hΓ ↦ hΓ _ hx
  | @rule Γ r hr _ ih =>
    intro hΓ
    cases hr with
    | @impI_intro A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impI_left (EcuFormula.IsSubformula.refl A))
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impI_right (EcuFormula.IsSubformula.refl B))
      rw [simAtomVal_map U α hmem]
      intro hvalA
      rw [← simAtomVal_map U α hB]
      refine ih _ List.mem_cons_self (fun x hx ↦ ?_)
      rcases hx with hxΓ | rfl
      · exact hΓ x hxΓ
      · rwa [simAtomVal_map U α hA]
    | @impI_elim A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impI_left (EcuFormula.IsSubformula.refl A))
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impI_right (EcuFormula.IsSubformula.refl B))
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hmem] at h1
      rw [simAtomVal_map U α hA] at h2
      rw [simAtomVal_map U α hB]
      exact h1 h2
    | @orI_intro_left A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orI_left (EcuFormula.IsSubformula.refl A))
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hA] at h1
      rw [simAtomVal_map U α hmem]
      exact Or.inl h1
    | @orI_intro_right A B hmem =>
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orI_right (EcuFormula.IsSubformula.refl B))
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hB] at h1
      rw [simAtomVal_map U α hmem]
      exact Or.inr h1
    | @orI_elim A B q hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orI_left (EcuFormula.IsSubformula.refl A))
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orI_right (EcuFormula.IsSubformula.refl B))
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hmem] at h1
      rcases h1 with hvalA | hvalB
      · refine ih _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun x hx ↦ ?_)
        rcases hx with hxΓ | rfl
        · exact hΓ x hxΓ
        · rwa [simAtomVal_map U α hA]
      · refine ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (fun x hx ↦ ?_)
        rcases hx with hxΓ | rfl
        · exact hΓ x hxΓ
        · rwa [simAtomVal_map U α hB]
    | @and_intro A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.and_left (EcuFormula.IsSubformula.refl A))
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.and_right (EcuFormula.IsSubformula.refl B))
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hA] at h1
      rw [simAtomVal_map U α hB] at h2
      rw [simAtomVal_map U α hmem]
      exact ⟨h1, h2⟩
    | @and_elim_left A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.and_left (EcuFormula.IsSubformula.refl A))
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hmem] at h1
      rw [simAtomVal_map U α hA]
      exact h1.1
    | @and_elim_right A B hmem =>
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.and_right (EcuFormula.IsSubformula.refl B))
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hmem] at h1
      rw [simAtomVal_map U α hB]
      exact h1.2
    | bot_elim q =>
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_bot] at h1
      exact False.elim h1
    | @neg_intro A hmem =>
      have hA : A ∈ U := hU hmem (EcuFormula.IsSubformula.neg (EcuFormula.IsSubformula.refl A))
      rw [simAtomVal_map U α hmem]
      intro hvalA
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by
        rcases hx with hxΓ | rfl
        · exact hΓ x hxΓ
        · rwa [simAtomVal_map U α hA])
      rwa [simAtomVal_bot] at h1
    | @neg_elim A hmem =>
      have hA : A ∈ U := hU hmem (EcuFormula.IsSubformula.neg (EcuFormula.IsSubformula.refl A))
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hA] at h1
      rw [simAtomVal_map U α hmem] at h2
      rw [simAtomVal_bot]
      exact h2 h1
    | @atomC_intro p hmem =>
      have hneg : .neg (.atomI p) ∈ U := hU hmem (EcuFormula.IsSubformula.atomC_neg p)
      rw [simAtomVal_map U α hmem]
      by_contra hnot
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by
        rcases hx with hxΓ | rfl
        · exact hΓ x hxΓ
        · rw [simAtomVal_map U α hneg]
          exact hnot)
      rwa [simAtomVal_bot] at h1
    | @atomC_elim p hmem =>
      have hneg : .neg (.atomI p) ∈ U := hU hmem (EcuFormula.IsSubformula.atomC_neg p)
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hmem] at h1
      rw [simAtomVal_map U α hneg] at h2
      rw [simAtomVal_bot]
      exact h2 h1
    | @orC_intro A B hmem =>
      have hnegA : .neg A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orC_neg_left (EcuFormula.IsSubformula.refl _))
      have hnegB : .neg B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orC_neg_right (EcuFormula.IsSubformula.refl _))
      rw [simAtomVal_map U α hmem]
      by_contra hnot
      dsimp only [classicalTruth] at hnot
      rw [not_or] at hnot
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by
        rcases hx with hxΓ | rfl | rfl
        · exact hΓ x hxΓ
        · rw [simAtomVal_map U α hnegA]; exact hnot.1
        · rw [simAtomVal_map U α hnegB]; exact hnot.2)
      rwa [simAtomVal_bot] at h1
    | @orC_elim A B hmem =>
      have hnegA : .neg A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orC_neg_left (EcuFormula.IsSubformula.refl _))
      have hnegB : .neg B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orC_neg_right (EcuFormula.IsSubformula.refl _))
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      have h3 := ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hmem] at h1
      rw [simAtomVal_map U α hnegA] at h2
      rw [simAtomVal_map U α hnegB] at h3
      rw [simAtomVal_bot]
      exact h1.elim h2 h3
    | @impC_intro A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impC_left (EcuFormula.IsSubformula.refl A))
      have hnegB : .neg B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impC_neg_right (EcuFormula.IsSubformula.refl _))
      rw [simAtomVal_map U α hmem]
      intro hvalA
      by_contra hnotB
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by
        rcases hx with hxΓ | rfl | rfl
        · exact hΓ x hxΓ
        · rwa [simAtomVal_map U α hA]
        · rw [simAtomVal_map U α hnegB]; exact hnotB)
      rwa [simAtomVal_bot] at h1
    | @impC_elim A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impC_left (EcuFormula.IsSubformula.refl A))
      have hnegB : .neg B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impC_neg_right (EcuFormula.IsSubformula.refl _))
      have h1 := ih _ List.mem_cons_self (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      have h3 := ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun x hx ↦ by simpa using hΓ x (by simpa using hx))
      rw [simAtomVal_map U α hmem] at h1
      rw [simAtomVal_map U α hA] at h2
      rw [simAtomVal_map U α hnegB] at h3
      rw [simAtomVal_bot]
      exact h3 (h1 h2)

/-- Consistency of the simulation base $\mathcal{N}$: $\bot$ is not derivable in $\mathcal{N}$. -/
theorem simulationBase_consistent {At : Type u} (U : Set (EcuFormula At))
    (hU : EcuFormula.IsSubformulaClosed U) (α : AtomicMapping At U) :
    BaseExtension.IsConsistent BasicSentence.bot (simulationBaseRules U α) := by
  intro hd
  have hbot : simAtomVal U α .bot :=
    simAtomVal_sound U hU α hd (fun _ hx ↦ False.elim hx)
  rw [simAtomVal_bot] at hbot
  exact hbot

/-- The consistent simulation base $\mathcal{N}$ associated with a subformula-closed set `U` and
atomic mapping `α`. -/
noncomputable def simulationBase {At : Type u} (U : Set (EcuFormula At))
    (hU : EcuFormula.IsSubformulaClosed U) (α : AtomicMapping At U) : EcuBase At :=
  ⟨simulationBaseRules U α, simulationBase_consistent U hU α⟩

end SimulationBase

section CompletenessProofs

private lemma singleton_mem_ecu {At : Type u} {P : EcuFormula At → Prop} {A : EcuFormula At}
    (hA : P A) : ∀ B ∈ ({A} : Set (EcuFormula At)), P B :=
  fun _ h ↦ h ▸ hA

/-- Atomic Lemma: in any consistent extension `S` of the simulation base $\mathcal{N}$,
$\Gamma_{\mathsf{At}} \Vdash_S q$ iff $\Gamma_{\mathsf{At}} \vdash_S q$. -/
theorem atomic_lemma {At : Type u} (U : Set (EcuFormula At))
    (hU : EcuFormula.IsSubformulaClosed U) (α : AtomicMapping At U)
    (S : EcuBase At) (hSN : simulationBase U hU α ≤ S)
    (Γ : Set (BasicSentence At)) (q : BasicSentence At) :
    ecuEntailsIn S (BasicSentence.toEcuFormula '' Γ) q.toEcuFormula ↔
      BaseExtension.AtomicDerives S.rules Γ q := by
  rw [lemma_one_basic]
  constructor
  · rintro (hq | hbot)
    · exact hq
    · refine derives_simRule1 (hSN (IsSimulationRule.bot_elim q)) ?_
      simpa using hbot
  · exact Or.inl

/-- Main Simulation Lemma: for every formula $D \in \Gamma^*$ and every consistent extension
$S \supseteq \mathcal{N}$, $\Vdash_S D$ iff $\vdash_S p^D$. -/
theorem completeness_main {At : Type u} (U : Set (EcuFormula At))
    (hU : EcuFormula.IsSubformulaClosed U) (α : AtomicMapping At U)
    (S : EcuBase At) (hSN : simulationBase U hU α ≤ S)
    {D : EcuFormula At} (hDU : D ∈ U) :
    ecuSupports S D ↔ BaseExtension.AtomicDerives S.rules ∅ (α D) :=
  match D with
  | .bot => by
    rw [α.map_bot, ecuSupports_bot_iff]
  | .atomI p => by
    rw [α.map_atomI, ecuSupports_atomI_iff]
  | .atomC p => by
    have hneg_mem : .neg (.atomI p) ∈ U := hU hDU (EcuFormula.IsSubformula.atomC_neg p)
    constructor
    · intro hpc
      by_cases hbot : BaseExtension.AtomicDerives S.rules {α (.neg (.atomI p))} .bot
      · refine derives_simRule1 (hSN (IsSimulationRule.atomC_intro hDU)) ?_
        simpa using hbot
      · exfalso
        have hcons : BaseExtension.IsConsistent BasicSentence.bot
            (insert (BaseExtension.AtomicRule.ofAtom (α (.neg (.atomI p)))) S.rules) :=
          (BaseExtension.isConsistent_insert_axiom_iff BasicSentence.bot S.rules _).mpr hbot
        let S' : EcuBase At :=
          ⟨insert (BaseExtension.AtomicRule.ofAtom (α (.neg (.atomI p)))) S.rules, hcons⟩
        have hSS' : S ≤ S' := Set.subset_insert _ _
        have hder_neg : BaseExtension.AtomicDerives S'.rules ∅ (α (.neg (.atomI p))) :=
          BaseExtension.AtomicDerives.rule (Set.mem_insert _ _)
            (fun _ hp ↦ absurd hp List.not_mem_nil)
        have hsup_neg : ecuSupports S' (.neg (.atomI p)) :=
          (completeness_main U hU α S' (hSN.trans hSS') hneg_mem).mpr hder_neg
        have hent_bot : ecuEntailsIn S' {.atomI p} .bot :=
          (ecuSupports_neg_iff S' (.atomI p)).mp hsup_neg
        have hsub : ({.atomI p} : Set (EcuFormula At)) =
            BasicSentence.toEcuFormula '' {.atom p} := by simp
        have hbot_eq : (.bot : EcuFormula At) =
            (BasicSentence.bot : BasicSentence At).toEcuFormula := rfl
        rw [hsub, hbot_eq, lemma_one_basic] at hent_bot
        rcases hent_bot with hp_bot | hbot'
        · exact (ecuSupports_atomC_iff S p).mp hpc S' hSS' hp_bot
        · exact (ecuSupports_atomC_iff S p).mp hpc S' hSS' hbot'
    · intro hd S' hSS' hp_bot
      have hsub : ({.atomI p} : Set (EcuFormula At)) =
          BasicSentence.toEcuFormula '' {.atom p} := by simp
      have hbot_eq : (.bot : EcuFormula At) =
          (BasicSentence.bot : BasicSentence At).toEcuFormula := rfl
      have hsup_neg : ecuSupports S' (.neg (.atomI p)) := by
        rw [ecuSupports_neg_iff, hsub, hbot_eq, lemma_one_basic]
        exact Or.inl hp_bot
      have hder_neg : BaseExtension.AtomicDerives S'.rules ∅ (α (.neg (.atomI p))) :=
        (completeness_main U hU α S' (hSN.trans hSS') hneg_mem).mp hsup_neg
      exact S'.consistent
        (derives_simRule2 (hSS' (hSN (IsSimulationRule.atomC_elim hDU)))
          (hd.mono_base hSS') hder_neg)
  | .neg A => by
    have hA_mem : A ∈ U := hU hDU (EcuFormula.IsSubformula.neg (EcuFormula.IsSubformula.refl A))
    constructor
    · intro hneg
      by_cases hbot : BaseExtension.AtomicDerives S.rules {α A} .bot
      · refine derives_simRule1 (hSN (IsSimulationRule.neg_intro hDU)) ?_
        simpa using hbot
      · exfalso
        have hcons : BaseExtension.IsConsistent BasicSentence.bot
            (insert (BaseExtension.AtomicRule.ofAtom (α A)) S.rules) :=
          (BaseExtension.isConsistent_insert_axiom_iff BasicSentence.bot S.rules _).mpr hbot
        let S' : EcuBase At := ⟨insert (BaseExtension.AtomicRule.ofAtom (α A)) S.rules, hcons⟩
        have hSS' : S ≤ S' := Set.subset_insert _ _
        have hderA : BaseExtension.AtomicDerives S'.rules ∅ (α A) :=
          BaseExtension.AtomicDerives.rule (Set.mem_insert _ _)
            (fun _ hp ↦ absurd hp List.not_mem_nil)
        have hsupA : ecuSupports S' A :=
          (completeness_main U hU α S' (hSN.trans hSS') hA_mem).mpr hderA
        exact S'.consistent ((ecuSupports_neg_iff S A).mp hneg S' hSS' (singleton_mem_ecu hsupA))
    · intro hd S' hSS' hA
      have hderA : BaseExtension.AtomicDerives S'.rules ∅ (α A) :=
        (completeness_main U hU α S' (hSN.trans hSS') hA_mem).mp hA
      exact derives_simRule2 (hSS' (hSN (IsSimulationRule.neg_elim hDU)))
        hderA (hd.mono_base hSS')
  | .and A B => by
    have hA_mem : A ∈ U :=
      hU hDU (EcuFormula.IsSubformula.and_left (EcuFormula.IsSubformula.refl A))
    have hB_mem : B ∈ U :=
      hU hDU (EcuFormula.IsSubformula.and_right (EcuFormula.IsSubformula.refl B))
    rw [ecuSupports_and_iff, completeness_main U hU α S hSN hA_mem,
      completeness_main U hU α S hSN hB_mem]
    constructor
    · rintro ⟨hA, hB⟩
      exact derives_simRule2 (hSN (IsSimulationRule.and_intro hDU)) hA hB
    · intro hd
      refine ⟨derives_simRule1 (hSN (IsSimulationRule.and_elim_left hDU)) ?_,
        derives_simRule1 (hSN (IsSimulationRule.and_elim_right hDU)) ?_⟩ <;> simpa using hd
  | .orI A B => by
    have hA_mem : A ∈ U :=
      hU hDU (EcuFormula.IsSubformula.orI_left (EcuFormula.IsSubformula.refl A))
    have hB_mem : B ∈ U :=
      hU hDU (EcuFormula.IsSubformula.orI_right (EcuFormula.IsSubformula.refl B))
    constructor
    · intro hor
      rw [← ecuSupports_toEcuFormula]
      refine (ecuSupports_orI_iff S A B).mp hor S le_rfl (α (.orI A B)) ?_ ?_
      · intro S' hSS' hA
        rw [ecuSupports_toEcuFormula]
        have hderA : BaseExtension.AtomicDerives S'.rules ∅ (α A) :=
          (completeness_main U hU α S' (hSN.trans hSS') hA_mem).mp (hA _ rfl)
        refine derives_simRule1 (hSS' (hSN (IsSimulationRule.orI_intro_left hDU))) ?_
        simpa using hderA
      · intro S' hSS' hB
        rw [ecuSupports_toEcuFormula]
        have hderB : BaseExtension.AtomicDerives S'.rules ∅ (α B) :=
          (completeness_main U hU α S' (hSN.trans hSS') hB_mem).mp (hB _ rfl)
        refine derives_simRule1 (hSS' (hSN (IsSimulationRule.orI_intro_right hDU))) ?_
        simpa using hderB
    · intro hd S' hSS' s hA hB
      have hderA : BaseExtension.AtomicDerives S'.rules {α A} s := by
        rw [← atomic_lemma U hU α S' (hSN.trans hSS') {α A} s]
        intro S'' hS'S'' hΓ
        have hderA'' : BaseExtension.AtomicDerives S''.rules ∅ (α A) :=
          (ecuSupports_toEcuFormula S'' (α A)).mp (hΓ _ ⟨α A, rfl, rfl⟩)
        have hsupA'' : ecuSupports S'' A :=
          (completeness_main U hU α S'' (hSN.trans (hSS'.trans hS'S'')) hA_mem).mpr hderA''
        rw [ecuSupports_toEcuFormula]
        exact hA S'' hS'S'' hsupA''
      have hderB : BaseExtension.AtomicDerives S'.rules {α B} s := by
        rw [← atomic_lemma U hU α S' (hSN.trans hSS') {α B} s]
        intro S'' hS'S'' hΓ
        have hderB'' : BaseExtension.AtomicDerives S''.rules ∅ (α B) :=
          (ecuSupports_toEcuFormula S'' (α B)).mp (hΓ _ ⟨α B, rfl, rfl⟩)
        have hsupB'' : ecuSupports S'' B :=
          (completeness_main U hU α S'' (hSN.trans (hSS'.trans hS'S'')) hB_mem).mpr hderB''
        rw [ecuSupports_toEcuFormula]
        exact hB S'' hS'S'' hsupB''
      refine derives_simRule3 (hSS' (hSN (IsSimulationRule.orI_elim s hDU)))
        (hd.mono_base hSS') ?_ ?_
      · simpa using hderA
      · simpa using hderB
  | .orC A B => by
    have hnegA_mem : .neg A ∈ U :=
      hU hDU (EcuFormula.IsSubformula.orC_neg_left (EcuFormula.IsSubformula.refl _))
    have hnegB_mem : .neg B ∈ U :=
      hU hDU (EcuFormula.IsSubformula.orC_neg_right (EcuFormula.IsSubformula.refl _))
    constructor
    · intro horC
      have hder : BaseExtension.AtomicDerives S.rules {α (.neg A), α (.neg B)} .bot := by
        rw [← atomic_lemma U hU α S hSN {α (.neg A), α (.neg B)} .bot]
        intro S' hSS' hΓ
        have hderA : BaseExtension.AtomicDerives S'.rules ∅ (α (.neg A)) :=
          (ecuSupports_toEcuFormula S' (α (.neg A))).mp (hΓ _ ⟨α (.neg A), by simp, rfl⟩)
        have hderB : BaseExtension.AtomicDerives S'.rules ∅ (α (.neg B)) :=
          (ecuSupports_toEcuFormula S' (α (.neg B))).mp (hΓ _ ⟨α (.neg B), by simp, rfl⟩)
        have hsupA := (completeness_main U hU α S' (hSN.trans hSS') hnegA_mem).mpr hderA
        have hsupB := (completeness_main U hU α S' (hSN.trans hSS') hnegB_mem).mpr hderB
        exact (ecuSupports_orC_iff S A B).mp horC S' hSS'
          ((ecuSupports_neg_iff S' A).mp hsupA) ((ecuSupports_neg_iff S' B).mp hsupB)
      refine derives_simRule1 (hSN (IsSimulationRule.orC_intro hDU)) ?_
      simpa using hder
    · intro hd S' hSS' hA hB
      have hderA : BaseExtension.AtomicDerives S'.rules ∅ (α (.neg A)) :=
        (completeness_main U hU α S' (hSN.trans hSS') hnegA_mem).mp
          ((ecuSupports_neg_iff S' A).mpr (fun S'' h hA'' ↦ hA S'' h (hA'' _ rfl)))
      have hderB : BaseExtension.AtomicDerives S'.rules ∅ (α (.neg B)) :=
        (completeness_main U hU α S' (hSN.trans hSS') hnegB_mem).mp
          ((ecuSupports_neg_iff S' B).mpr (fun S'' h hB'' ↦ hB S'' h (hB'' _ rfl)))
      refine derives_simRule3 (hSS' (hSN (IsSimulationRule.orC_elim hDU)))
        (hd.mono_base hSS') ?_ ?_ <;> simpa using ‹_›
  | .impI A B => by
    have hA_mem : A ∈ U :=
      hU hDU (EcuFormula.IsSubformula.impI_left (EcuFormula.IsSubformula.refl A))
    have hB_mem : B ∈ U :=
      hU hDU (EcuFormula.IsSubformula.impI_right (EcuFormula.IsSubformula.refl B))
    constructor
    · intro himp
      have hder : BaseExtension.AtomicDerives S.rules {α A} (α B) := by
        rw [← atomic_lemma U hU α S hSN {α A} (α B)]
        intro S' hSS' hΓ
        rw [ecuSupports_toEcuFormula]
        have hderA : BaseExtension.AtomicDerives S'.rules ∅ (α A) :=
          (ecuSupports_toEcuFormula S' (α A)).mp (hΓ _ ⟨α A, rfl, rfl⟩)
        have hsupA : ecuSupports S' A :=
          (completeness_main U hU α S' (hSN.trans hSS') hA_mem).mpr hderA
        have hsupB : ecuSupports S' B :=
          (ecuSupports_impI_iff S A B).mp himp S' hSS' (singleton_mem_ecu hsupA)
        exact (completeness_main U hU α S' (hSN.trans hSS') hB_mem).mp hsupB
      refine derives_simRule1 (hSN (IsSimulationRule.impI_intro hDU)) ?_
      simpa using hder
    · intro hd S' hSS' hA
      have hderA : BaseExtension.AtomicDerives S'.rules ∅ (α A) :=
        (completeness_main U hU α S' (hSN.trans hSS') hA_mem).mp hA
      have hderB : BaseExtension.AtomicDerives S'.rules ∅ (α B) :=
        derives_simRule2 (hSS' (hSN (IsSimulationRule.impI_elim hDU))) (hd.mono_base hSS') hderA
      exact (completeness_main U hU α S' (hSN.trans hSS') hB_mem).mpr hderB
  | .impC A B => by
    have hA_mem : A ∈ U :=
      hU hDU (EcuFormula.IsSubformula.impC_left (EcuFormula.IsSubformula.refl A))
    have hnegB_mem : .neg B ∈ U :=
      hU hDU (EcuFormula.IsSubformula.impC_neg_right (EcuFormula.IsSubformula.refl _))
    constructor
    · intro himpC
      have hder : BaseExtension.AtomicDerives S.rules {α A, α (.neg B)} .bot := by
        rw [← atomic_lemma U hU α S hSN {α A, α (.neg B)} .bot]
        intro S' hSS' hΓ
        have hderA : BaseExtension.AtomicDerives S'.rules ∅ (α A) :=
          (ecuSupports_toEcuFormula S' (α A)).mp (hΓ _ ⟨α A, by simp, rfl⟩)
        have hderB : BaseExtension.AtomicDerives S'.rules ∅ (α (.neg B)) :=
          (ecuSupports_toEcuFormula S' (α (.neg B))).mp (hΓ _ ⟨α (.neg B), by simp, rfl⟩)
        have hsupA : ecuSupports S' A :=
          (completeness_main U hU α S' (hSN.trans hSS') hA_mem).mpr hderA
        have hsupB := (completeness_main U hU α S' (hSN.trans hSS') hnegB_mem).mpr hderB
        exact (ecuSupports_impC_iff S A B).mp himpC S' hSS' hsupA
          ((ecuSupports_neg_iff S' B).mp hsupB)
      refine derives_simRule1 (hSN (IsSimulationRule.impC_intro hDU)) ?_
      simpa using hder
    · intro hd S' hSS' hA hB
      have hderA : BaseExtension.AtomicDerives S'.rules ∅ (α A) :=
        (completeness_main U hU α S' (hSN.trans hSS') hA_mem).mp hA
      have hderB : BaseExtension.AtomicDerives S'.rules ∅ (α (.neg B)) :=
        (completeness_main U hU α S' (hSN.trans hSS') hnegB_mem).mp
          ((ecuSupports_neg_iff S' B).mpr (fun S'' h hB'' ↦ hB S'' h (hB'' _ rfl)))
      refine derives_simRule3 (hSS' (hSN (IsSimulationRule.impC_elim hDU)))
        (hd.mono_base hSS') ?_ ?_ <;> simpa using ‹_›
termination_by D.weight
decreasing_by
  all_goals
    simp only [EcuFormula.weight]
    omega

private noncomputable def decodeSentence {At : Type u} (U : Set (EcuFormula At))
    (α : AtomicMapping At U) (q : BasicSentence At) : EcuFormula At := by
  classical
  exact if h : ∃ D ∈ U, α D = q then h.choose else q.toEcuFormula

private lemma decodeSentence_map {At : Type u} (U : Set (EcuFormula At))
    (α : AtomicMapping At U) {D : EcuFormula At} (hD : D ∈ U) :
    decodeSentence U α (α D) = D := by
  classical
  have hex : ∃ C ∈ U, α C = α D := ⟨D, hD, rfl⟩
  rw [decodeSentence, dite_eq_left hex]
  exact α.eq_of_mem hex.choose_spec.1 hD hex.choose_spec.2

private lemma decodeSentence_bot {At : Type u} (U : Set (EcuFormula At))
    (α : AtomicMapping At U) :
    decodeSentence U α .bot = .bot := by
  classical
  by_cases hex : ∃ D ∈ U, α D = .bot
  · rw [decodeSentence, dite_eq_left hex]
    exact α.eq_bot_of_map_eq_bot hex.choose_spec.1 hex.choose_spec.2
  · rw [decodeSentence, dite_eq_right hex]
    rfl

private lemma nepDerives_of_simulationBase {At : Type u} (U : Set (EcuFormula At))
    (hU : EcuFormula.IsSubformulaClosed U) (α : AtomicMapping At U)
    {Δ : Set (BasicSentence At)} {q : BasicSentence At}
    (hd : BaseExtension.AtomicDerives (simulationBaseRules U α) Δ q) :
    NEpDerives (decodeSentence U α '' Δ) (decodeSentence U α q) := by
  induction hd with
  | hyp hx =>
    exact NEpDerives.hyp (Set.mem_image_of_mem _ hx)
  | @rule Δ r hr _ ih =>
    cases hr with
    | @impI_intro A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impI_left (EcuFormula.IsSubformula.refl A))
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impI_right (EcuFormula.IsSubformula.refl B))
      rw [decodeSentence_map U α hmem]
      refine NEpDerives.impI_intro ?_
      have h1 := ih _ List.mem_cons_self
      simpa [Set.image_union, decodeSentence_map U α hA, decodeSentence_map U α hB,
        Set.union_comm] using h1
    | @impI_elim A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impI_left (EcuFormula.IsSubformula.refl A))
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impI_right (EcuFormula.IsSubformula.refl B))
      have h1 := ih _ List.mem_cons_self
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [Set.union_empty, decodeSentence_map U α hmem] at h1
      rw [Set.union_empty, decodeSentence_map U α hA] at h2
      rw [decodeSentence_map U α hB]
      exact NEpDerives.impI_elim h1 h2
    | @orI_intro_left A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orI_left (EcuFormula.IsSubformula.refl A))
      have h1 := ih _ List.mem_cons_self
      rw [Set.union_empty, decodeSentence_map U α hA] at h1
      rw [decodeSentence_map U α hmem]
      exact NEpDerives.orI_intro_left h1
    | @orI_intro_right A B hmem =>
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orI_right (EcuFormula.IsSubformula.refl B))
      have h1 := ih _ List.mem_cons_self
      rw [Set.union_empty, decodeSentence_map U α hB] at h1
      rw [decodeSentence_map U α hmem]
      exact NEpDerives.orI_intro_right h1
    | @orI_elim A B q hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orI_left (EcuFormula.IsSubformula.refl A))
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orI_right (EcuFormula.IsSubformula.refl B))
      have h1 := ih _ List.mem_cons_self
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h3 := ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [Set.union_empty, decodeSentence_map U α hmem] at h1
      rw [Set.image_union, Set.image_singleton, decodeSentence_map U α hA, Set.union_comm] at h2
      rw [Set.image_union, Set.image_singleton, decodeSentence_map U α hB, Set.union_comm] at h3
      exact NEpDerives.orI_elim h1 (by simpa using h2) (by simpa using h3)
    | @and_intro A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.and_left (EcuFormula.IsSubformula.refl A))
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.and_right (EcuFormula.IsSubformula.refl B))
      have h1 := ih _ List.mem_cons_self
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [Set.union_empty, decodeSentence_map U α hA] at h1
      rw [Set.union_empty, decodeSentence_map U α hB] at h2
      rw [decodeSentence_map U α hmem]
      exact NEpDerives.and_intro h1 h2
    | @and_elim_left A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.and_left (EcuFormula.IsSubformula.refl A))
      have h1 := ih _ List.mem_cons_self
      rw [Set.union_empty, decodeSentence_map U α hmem] at h1
      rw [decodeSentence_map U α hA]
      exact NEpDerives.and_elim_left h1
    | @and_elim_right A B hmem =>
      have hB : B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.and_right (EcuFormula.IsSubformula.refl B))
      have h1 := ih _ List.mem_cons_self
      rw [Set.union_empty, decodeSentence_map U α hmem] at h1
      rw [decodeSentence_map U α hB]
      exact NEpDerives.and_elim_right h1
    | bot_elim q =>
      have h1 := ih _ List.mem_cons_self
      rw [Set.union_empty, decodeSentence_bot] at h1
      exact NEpDerives.bot_elim h1
    | @neg_intro A hmem =>
      have hA : A ∈ U := hU hmem (EcuFormula.IsSubformula.neg (EcuFormula.IsSubformula.refl A))
      have h1 := ih _ List.mem_cons_self
      rw [decodeSentence_bot] at h1
      rw [decodeSentence_map U α hmem]
      exact NEpDerives.neg_intro (by simpa [Set.image_union, decodeSentence_map U α hA,
        Set.union_comm] using h1)
    | @neg_elim A hmem =>
      have hA : A ∈ U := hU hmem (EcuFormula.IsSubformula.neg (EcuFormula.IsSubformula.refl A))
      have h1 := ih _ List.mem_cons_self
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [Set.union_empty, decodeSentence_map U α hA] at h1
      rw [Set.union_empty, decodeSentence_map U α hmem] at h2
      rw [decodeSentence_bot]
      exact NEpDerives.neg_elim h1 h2
    | @atomC_intro p hmem =>
      have hneg : .neg (.atomI p) ∈ U := hU hmem (EcuFormula.IsSubformula.atomC_neg p)
      have h1 := ih _ List.mem_cons_self
      rw [decodeSentence_bot] at h1
      rw [decodeSentence_map U α hmem]
      exact NEpDerives.atomC_intro (by simpa [Set.image_union, decodeSentence_map U α hneg,
        Set.union_comm] using h1)
    | @atomC_elim p hmem =>
      have hneg : .neg (.atomI p) ∈ U := hU hmem (EcuFormula.IsSubformula.atomC_neg p)
      have h1 := ih _ List.mem_cons_self
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [Set.union_empty, decodeSentence_map U α hmem] at h1
      rw [Set.union_empty, decodeSentence_map U α hneg] at h2
      rw [decodeSentence_bot]
      exact NEpDerives.atomC_elim h1 h2
    | @orC_intro A B hmem =>
      have hnegA : .neg A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orC_neg_left (EcuFormula.IsSubformula.refl _))
      have hnegB : .neg B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orC_neg_right (EcuFormula.IsSubformula.refl _))
      have h1 := ih _ List.mem_cons_self
      rw [decodeSentence_bot] at h1
      rw [decodeSentence_map U α hmem]
      rw [Set.image_union, Set.image_insert_eq, Set.image_singleton,
        decodeSentence_map U α hnegA, decodeSentence_map U α hnegB,
        Set.union_comm, Set.insert_union, Set.singleton_union] at h1
      exact NEpDerives.orC_intro h1
    | @orC_elim A B hmem =>
      have hnegA : .neg A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orC_neg_left (EcuFormula.IsSubformula.refl _))
      have hnegB : .neg B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.orC_neg_right (EcuFormula.IsSubformula.refl _))
      have h1 := ih _ List.mem_cons_self
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h3 := ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [Set.union_empty, decodeSentence_map U α hmem] at h1
      rw [Set.union_empty, decodeSentence_map U α hnegA] at h2
      rw [Set.union_empty, decodeSentence_map U α hnegB] at h3
      rw [decodeSentence_bot]
      exact NEpDerives.orC_elim h1 h2 h3
    | @impC_intro A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impC_left (EcuFormula.IsSubformula.refl A))
      have hnegB : .neg B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impC_neg_right (EcuFormula.IsSubformula.refl _))
      have h1 := ih _ List.mem_cons_self
      rw [decodeSentence_bot] at h1
      rw [decodeSentence_map U α hmem]
      rw [Set.image_union, Set.image_insert_eq, Set.image_singleton,
        decodeSentence_map U α hA, decodeSentence_map U α hnegB,
        Set.union_comm, Set.insert_union, Set.singleton_union] at h1
      exact NEpDerives.impC_intro h1
    | @impC_elim A B hmem =>
      have hA : A ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impC_left (EcuFormula.IsSubformula.refl A))
      have hnegB : .neg B ∈ U :=
        hU hmem (EcuFormula.IsSubformula.impC_neg_right (EcuFormula.IsSubformula.refl _))
      have h1 := ih _ List.mem_cons_self
      have h2 := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h3 := ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [Set.union_empty, decodeSentence_map U α hmem] at h1
      rw [Set.union_empty, decodeSentence_map U α hA] at h2
      rw [Set.union_empty, decodeSentence_map U α hnegB] at h3
      rw [decodeSentence_bot]
      exact NEpDerives.impC_elim h1 h2 h3

/-- Completeness of Prawitz's ecumenical natural deduction system $\mathsf{NEp}$ with respect to
base-extension semantics: for any finite assumption set $\Gamma$, if $\Gamma \Vdash A$, then
$\Gamma \vdash_{\mathsf{NEp}} A$. -/
theorem nep_completeness {At : Type u} [Infinite At]
    {Γ : Set (EcuFormula At)} (hΓ : Γ.Finite) (A : EcuFormula At)
    (hent : ecuEntails Γ A) : NEpDerives Γ A := by
  let U : Set (EcuFormula At) := EcuFormula.subformulaClosure (insert A Γ)
  have hU_fin : U.Finite := EcuFormula.subformulaClosure_finite (hΓ.insert A)
  have hU_closed : EcuFormula.IsSubformulaClosed U :=
    EcuFormula.isSubformulaClosed_subformulaClosure (insert A Γ)
  obtain ⟨α⟩ := AtomicMapping.exists_of_finite hU_fin
  let N : EcuBase At := simulationBase U hU_closed α
  let Γ_at : Set (BasicSentence At) := α '' Γ
  let R_S : Set (BaseExtension.AtomicRule (BasicSentence At)) :=
    N.rules ∪ BaseExtension.AtomicRule.ofAtom '' Γ_at
  have hdecode_Γ : decodeSentence U α '' Γ_at = Γ := by
    ext C
    simp only [Γ_at, Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨D, hDΓ, rfl⟩
      have hDU : D ∈ U :=
        EcuFormula.subset_subformulaClosure (insert A Γ) (Set.mem_insert_of_mem A hDΓ)
      rwa [decodeSentence_map U α hDU]
    · intro hCΓ
      have hCU : C ∈ U :=
        EcuFormula.subset_subformulaClosure (insert A Γ) (Set.mem_insert_of_mem A hCΓ)
      exact ⟨C, hCΓ, decodeSentence_map U α hCU⟩
  by_cases hcons : BaseExtension.IsConsistent BasicSentence.bot R_S
  · let S : EcuBase At := ⟨R_S, hcons⟩
    have hNS : N ≤ S := Set.subset_union_left
    have hΓS : ∀ C ∈ Γ, ecuSupports S C := by
      intro C hCΓ
      have hCU : C ∈ U :=
        EcuFormula.subset_subformulaClosure (insert A Γ) (Set.mem_insert_of_mem A hCΓ)
      rw [completeness_main U hU_closed α S hNS hCU]
      exact BaseExtension.AtomicDerives.rule (r := BaseExtension.AtomicRule.ofAtom (α C))
        (Set.mem_union_right _ ⟨α C, ⟨C, hCΓ, rfl⟩, rfl⟩)
        (fun _ hp ↦ absurd hp List.not_mem_nil)
    have hsupA : ecuSupports S A := hent S S le_rfl hΓS
    have hAU : A ∈ U :=
      EcuFormula.subset_subformulaClosure (insert A Γ) (Set.mem_insert A Γ)
    have hderA_S : BaseExtension.AtomicDerives R_S ∅ (α A) :=
      (completeness_main U hU_closed α S hNS hAU).mp hsupA
    have hderA_N : BaseExtension.AtomicDerives N.rules Γ_at (α A) := by
      simpa using BaseExtension.AtomicDerives.of_union_axioms hderA_S
    have hnep := nepDerives_of_simulationBase U hU_closed α hderA_N
    rwa [hdecode_Γ, decodeSentence_map U α hAU] at hnep
  · have hder_bot : BaseExtension.AtomicDerives N.rules Γ_at .bot :=
      not_not.mp
        ((BaseExtension.isConsistent_union_axioms_iff BasicSentence.bot N.rules Γ_at).not.mp hcons)
    have hnep_bot := nepDerives_of_simulationBase U hU_closed α hder_bot
    rw [hdecode_Γ, decodeSentence_bot] at hnep_bot
    exact NEpDerives.bot_elim hnep_bot

end CompletenessProofs

end EcumenicalBeS
