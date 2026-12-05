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

/-!
# Soundness and Consistency of Prawitz's System $\mathsf{NEp}$

Soundness of Prawitz's ecumenical natural deduction calculus $\mathsf{NEp}$ with respect to
base-extension semantics ($\Gamma \vdash_{\mathsf{NEp}} A \implies \Gamma \Vdash A$), together
with syntactic consistency of $\mathsf{NEp}$ ($\nvdash_{\mathsf{NEp}} \bot$) for
`arXiv:2610.38871v1`.

## Main declarations

- `EcumenicalBeS.nep_soundness`: every derivation `NEpDerives Γ A` validates `ecuEntails Γ A`.
- `EcumenicalBeS.nep_consistent`: falsum $\bot$ is not derivable from empty assumptions in
  $\mathsf{NEp}$.
- `EcumenicalBeS.not_nepDerives_empty_atomI`: no intuitionistic atomic proposition $p_i$ is
  derivable from empty assumptions in $\mathsf{NEp}$.
-/

@[expose] public section

namespace EcumenicalBeS

open PaperLib

private lemma entailsIn_insert_self {At : Type*} {S : EcuBase At}
    {Γ : Set (EcuFormula At)} {A : EcuFormula At}
    (hΓ : ∀ C ∈ Γ, ecuSupports S C) (hA : ecuSupports S A) :
    ∀ C ∈ insert A Γ, ecuSupports S C := by
  intro C hC
  rcases hC with rfl | hC
  · exact hA
  · exact hΓ C hC

private lemma entailsIn_insert_two {At : Type*} {S : EcuBase At}
    {Γ : Set (EcuFormula At)} {A B : EcuFormula At}
    (hΓ : ∀ C ∈ Γ, ecuSupports S C) (hA : ecuSupports S A) (hB : ecuSupports S B) :
    ∀ C ∈ insert A (insert B Γ), ecuSupports S C :=
  entailsIn_insert_self (entailsIn_insert_self hΓ hB) hA

private lemma singleton_ecu {At : Type*} {P : EcuFormula At → Prop} {A : EcuFormula At}
    (hA : P A) : ∀ B ∈ ({A} : Set (EcuFormula At)), P B :=
  fun _ h ↦ h ▸ hA

/-- Soundness of Prawitz's ecumenical natural deduction system $\mathsf{NEp}$ with respect to
base-extension semantics: if $\Gamma \vdash_{\mathsf{NEp}} A$, then $\Gamma \Vdash A$. -/
theorem nep_soundness {At : Type*} {Γ : Set (EcuFormula At)} {A : EcuFormula At}
    (hd : NEpDerives Γ A) : ecuEntails Γ A := by
  induction hd with
  | hyp hmem =>
    intro S S' _ hΓ
    exact hΓ _ hmem
  | impI_intro _ ih =>
    intro S S' hSS' hΓ
    rw [ecuSupports_impI_iff]
    intro S'' hS'S'' hA'
    exact ih S'' S'' le_rfl
      (entailsIn_insert_self (fun C hC ↦ (hΓ C hC).mono hS'S'') (hA' _ rfl))
  | impI_elim _ _ ih₁ ih₂ =>
    intro S S' hSS' hΓ
    exact (ecuSupports_impI_iff S' _ _).mp (ih₁ S S' hSS' hΓ) S' le_rfl
      (singleton_ecu (ih₂ S S' hSS' hΓ))
  | orI_intro_left _ ih =>
    intro S S' hSS' hΓ
    rw [ecuSupports_orI_iff]
    intro S'' hS'S'' s hA' _
    exact hA' S'' le_rfl (singleton_ecu ((ih S S' hSS' hΓ).mono hS'S''))
  | orI_intro_right _ ih =>
    intro S S' hSS' hΓ
    rw [ecuSupports_orI_iff]
    intro S'' hS'S'' s _ hB'
    exact hB' S'' le_rfl (singleton_ecu ((ih S S' hSS' hΓ).mono hS'S''))
  | orI_elim _ _ _ ih₁ ih₂ ih₃ =>
    intro S S' hSS' hΓ
    refine disjunction_lemma S' _ _ _ (ih₁ S S' hSS' hΓ) ?_ ?_
    · intro S'' hS'S'' hA'
      exact ih₂ S'' S'' le_rfl
        (entailsIn_insert_self (fun D hD ↦ (hΓ D hD).mono hS'S'') (hA' _ rfl))
    · intro S'' hS'S'' hB'
      exact ih₃ S'' S'' le_rfl
        (entailsIn_insert_self (fun D hD ↦ (hΓ D hD).mono hS'S'') (hB' _ rfl))
  | and_intro _ _ ih₁ ih₂ =>
    intro S S' hSS' hΓ
    exact ⟨ih₁ S S' hSS' hΓ, ih₂ S S' hSS' hΓ⟩
  | and_elim_left _ ih =>
    intro S S' hSS' hΓ
    exact (ih S S' hSS' hΓ).1
  | and_elim_right _ ih =>
    intro S S' hSS' hΓ
    exact (ih S S' hSS' hΓ).2
  | bot_elim _ ih =>
    intro S S' hSS' hΓ
    exact False.elim (S'.consistent (ih S S' hSS' hΓ))
  | neg_intro _ ih =>
    intro S S' hSS' hΓ
    rw [ecuSupports_neg_iff]
    intro S'' hS'S'' hA'
    exact ih S'' S'' le_rfl
      (entailsIn_insert_self (fun C hC ↦ (hΓ C hC).mono hS'S'') (hA' _ rfl))
  | neg_elim _ _ ih₁ ih₂ =>
    intro S S' hSS' hΓ
    exact (ecuSupports_neg_iff S' _).mp (ih₂ S S' hSS' hΓ) S' le_rfl
      (singleton_ecu (ih₁ S S' hSS' hΓ))
  | @atomC_intro _ p _ ih =>
    intro S S' hSS' hΓ
    rw [ecuSupports_atomC_iff]
    intro S'' hS'S'' hp
    have hneg : ecuSupports S'' (.neg (.atomI p)) := by
      rw [ecuSupports_neg_iff]
      have hsub : ({.atomI p} : Set (EcuFormula At)) =
          BasicSentence.toEcuFormula '' {.atom p} := by simp
      have hbot_eq : (.bot : EcuFormula At) =
          (BasicSentence.bot : BasicSentence At).toEcuFormula := rfl
      rw [hsub, hbot_eq, lemma_one_basic]
      exact Or.inl hp
    exact S''.consistent
      (ih S'' S'' le_rfl (entailsIn_insert_self (fun C hC ↦ (hΓ C hC).mono hS'S'') hneg))
  | @atomC_elim _ p _ _ ih₁ ih₂ =>
    intro S S' hSS' hΓ
    have hpc : ecuSupports S' (.atomC p) := ih₁ S S' hSS' hΓ
    have hneg : ecuSupports S' (.neg (.atomI p)) := ih₂ S S' hSS' hΓ
    rw [ecuSupports_neg_iff] at hneg
    have hsub : ({.atomI p} : Set (EcuFormula At)) =
        BasicSentence.toEcuFormula '' {.atom p} := by simp
    have hbot_eq : (.bot : EcuFormula At) =
        (BasicSentence.bot : BasicSentence At).toEcuFormula := rfl
    rw [hsub, hbot_eq, lemma_one_basic] at hneg
    rcases hneg with hp | hbot
    · exact False.elim ((ecuSupports_atomC_iff S' p).mp hpc S' le_rfl hp)
    · exact False.elim ((ecuSupports_atomC_iff S' p).mp hpc S' le_rfl hbot)
  | orC_intro _ ih =>
    intro S S' hSS' hΓ
    rw [ecuSupports_orC_iff]
    intro S'' hS'S'' hA' hB'
    have hnegA : ecuSupports S'' (.neg _) := (ecuSupports_neg_iff S'' _).mpr hA'
    have hnegB : ecuSupports S'' (.neg _) := (ecuSupports_neg_iff S'' _).mpr hB'
    exact ih S'' S'' le_rfl
      (entailsIn_insert_two (fun C hC ↦ (hΓ C hC).mono hS'S'') hnegA hnegB)
  | orC_elim _ _ _ ih₁ ih₂ ih₃ =>
    intro S S' hSS' hΓ
    exact (ecuSupports_orC_iff S' _ _).mp (ih₁ S S' hSS' hΓ) S' le_rfl
      ((ecuSupports_neg_iff S' _).mp (ih₂ S S' hSS' hΓ))
      ((ecuSupports_neg_iff S' _).mp (ih₃ S S' hSS' hΓ))
  | impC_intro _ ih =>
    intro S S' hSS' hΓ
    rw [ecuSupports_impC_iff]
    intro S'' hS'S'' hA' hB'
    have hnegB : ecuSupports S'' (.neg _) := (ecuSupports_neg_iff S'' _).mpr hB'
    exact ih S'' S'' le_rfl
      (entailsIn_insert_two (fun C hC ↦ (hΓ C hC).mono hS'S'') hA' hnegB)
  | impC_elim _ _ _ ih₁ ih₂ ih₃ =>
    intro S S' hSS' hΓ
    exact (ecuSupports_impC_iff S' _ _).mp (ih₁ S S' hSS' hΓ) S' le_rfl
      (ih₂ S S' hSS' hΓ) ((ecuSupports_neg_iff S' _).mp (ih₃ S S' hSS' hΓ))

/-- Syntactic consistency of $\mathsf{NEp}$: $\bot$ is not derivable from empty assumptions. -/
theorem nep_consistent (At : Type*) : ¬ NEpDerives (∅ : Set (EcuFormula At)) .bot := by
  intro hd
  have hbot : ecuSupports (⊥ : EcuBase At) .bot :=
    nep_soundness hd (⊥ : EcuBase At) (⊥ : EcuBase At) le_rfl (fun _ hmem ↦ False.elim hmem)
  exact (⊥ : EcuBase At).consistent hbot

/-- Non-triviality witness for $\mathsf{NEp}$: no intuitionistic atom $p_i$ is derivable from
empty assumptions. -/
theorem not_nepDerives_empty_atomI {At : Type*} (p : At) :
    ¬ NEpDerives (∅ : Set (EcuFormula At)) (.atomI p) := by
  intro hd
  have hp : ecuSupports (⊥ : EcuBase At) (.atomI p) :=
    nep_soundness hd (⊥ : EcuBase At) (⊥ : EcuBase At) le_rfl (fun _ hmem ↦ False.elim hmem)
  exact BaseExtension.not_atomicDerives_empty_empty (BasicSentence.atom p) hp

end EcumenicalBeS
