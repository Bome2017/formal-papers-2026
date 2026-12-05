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

public import «Papers».arxiv_2610_38871.Syntax

/-!
# Base-Extension Semantics for Prawitz's Ecumenical Logic

Proof-theoretic base-extension semantics (`ecuSupports`, `ecuEntailsIn`, `ecuEntails`) over
consistent atomic bases `EcuBase At`, negation collapse, consistency preservation under non-refuted
atomic axioms, atomic context equivalence, monotonicity, and the disjunction lemma for
`arXiv:2610.38871v1`.

## Main declarations

- `EcumenicalBeS.EcuBase`: consistent atomic bases over `BasicSentence At` with designated falsum
  `BasicSentence.bot`.
- `EcumenicalBeS.ecuSupports`, `EcumenicalBeS.ecuEntailsIn`, `EcumenicalBeS.ecuEntails`:
  ecumenical support $\Vdash_S$, local consequence $\Gamma \Vdash_S A$, and global validity
  $\Gamma \Vdash A$.
- `EcumenicalBeS.ecuSupports_neg_iff_impI_bot`, `EcumenicalBeS.ecuSupports_neg_iff_impC_bot`:
  semantic collapse of intuitionistic and classical negation.
- `EcumenicalBeS.pc_lemma`: consistency preservation when adjoining a non-contradictory atomic
  axiom.
- `EcumenicalBeS.lemma_one_basic`, `EcumenicalBeS.lemma_one`: equivalence between atomic context
  support $\Gamma_{\mathsf{At}} \Vdash_S p_i$ and atomic derivability
  $\Gamma_{\mathsf{At}} \vdash_S p \lor \Gamma_{\mathsf{At}} \vdash_S \bot$.
- `EcumenicalBeS.ecuSupports.mono`, `EcumenicalBeS.ecuEntailsIn.mono`: persistence under base
  extensions.
- `EcumenicalBeS.disjunction_lemma`: generalized elimination of intuitionistic disjunction in
  base-extension semantics.
-/

@[expose] public section

universe u

namespace EcumenicalBeS

open PaperLib

/-- Consistent atomic bases over `BasicSentence At` relative to `BasicSentence.bot`. -/
abbrev EcuBase (At : Type u) := BaseExtension.ConsistentBase (BasicSentence.bot (At := At))

/-- Ecumenical $S$-support $\Vdash_S A$ over a consistent base `S : EcuBase At`. -/
def ecuSupports {At : Type u} (S : EcuBase At) : EcuFormula At → Prop
  | .bot => BaseExtension.AtomicDerives S.rules ∅ .bot
  | .atomI p => BaseExtension.AtomicDerives S.rules ∅ (.atom p)
  | .atomC p =>
      ∀ S' : EcuBase At, S ≤ S' → ¬ BaseExtension.AtomicDerives S'.rules {.atom p} .bot
  | .neg A =>
      ∀ S' : EcuBase At, S ≤ S' → ecuSupports S' A → BaseExtension.AtomicDerives S'.rules ∅ .bot
  | .and A B => ecuSupports S A ∧ ecuSupports S B
  | .orI A B =>
      ∀ S' : EcuBase At, S ≤ S' → ∀ s : BasicSentence At,
        (∀ S'' : EcuBase At, S' ≤ S'' → ecuSupports S'' A →
          BaseExtension.AtomicDerives S''.rules ∅ s) →
        (∀ S'' : EcuBase At, S' ≤ S'' → ecuSupports S'' B →
          BaseExtension.AtomicDerives S''.rules ∅ s) →
        BaseExtension.AtomicDerives S'.rules ∅ s
  | .orC A B =>
      ∀ S' : EcuBase At, S ≤ S' →
        (∀ S'' : EcuBase At, S' ≤ S'' → ecuSupports S'' A →
          BaseExtension.AtomicDerives S''.rules ∅ .bot) →
        (∀ S'' : EcuBase At, S' ≤ S'' → ecuSupports S'' B →
          BaseExtension.AtomicDerives S''.rules ∅ .bot) →
        BaseExtension.AtomicDerives S'.rules ∅ .bot
  | .impI A B => ∀ S' : EcuBase At, S ≤ S' → ecuSupports S' A → ecuSupports S' B
  | .impC A B =>
      ∀ S' : EcuBase At, S ≤ S' → ecuSupports S' A →
        (∀ S'' : EcuBase At, S' ≤ S'' → ecuSupports S'' B →
          BaseExtension.AtomicDerives S''.rules ∅ .bot) →
        BaseExtension.AtomicDerives S'.rules ∅ .bot

/-- Local semantic consequence $\Gamma \Vdash_S A$ at a consistent base `S`. -/
def ecuEntailsIn {At : Type u} (S : EcuBase At) (Γ : Set (EcuFormula At))
    (A : EcuFormula At) : Prop :=
  ∀ S' : EcuBase At, S ≤ S' → (∀ B ∈ Γ, ecuSupports S' B) → ecuSupports S' A

/-- Global semantic validity $\Gamma \Vdash A$ across all consistent bases `S`. -/
def ecuEntails {At : Type u} (Γ : Set (EcuFormula At)) (A : EcuFormula At) : Prop :=
  ∀ S : EcuBase At, ecuEntailsIn S Γ A

section SupportAPI

variable {At : Type u}

@[simp]
theorem not_ecuSupports_bot (S : EcuBase At) : ¬ ecuSupports S .bot :=
  S.consistent

theorem ecuSupports_bot_iff (S : EcuBase At) :
    ecuSupports S .bot ↔ BaseExtension.AtomicDerives S.rules ∅ .bot := Iff.rfl

theorem ecuSupports_atomI_iff (S : EcuBase At) (p : At) :
    ecuSupports S (.atomI p) ↔ BaseExtension.AtomicDerives S.rules ∅ (.atom p) := Iff.rfl

@[simp, grind =]
theorem ecuSupports_toEcuFormula (S : EcuBase At) (s : BasicSentence At) :
    ecuSupports S s.toEcuFormula ↔ BaseExtension.AtomicDerives S.rules ∅ s := by
  cases s <;> rfl

theorem ecuSupports_atomC_iff (S : EcuBase At) (p : At) :
    ecuSupports S (.atomC p) ↔
      ∀ S' : EcuBase At, S ≤ S' → ¬ BaseExtension.AtomicDerives S'.rules {.atom p} .bot :=
  Iff.rfl

theorem ecuSupports_neg_iff (S : EcuBase At) (A : EcuFormula At) :
    ecuSupports S (.neg A) ↔ ecuEntailsIn S {A} .bot := by
  simp [ecuSupports, ecuEntailsIn]

@[simp, grind =]
theorem ecuSupports_and_iff (S : EcuBase At) (A B : EcuFormula At) :
    ecuSupports S (.and A B) ↔ ecuSupports S A ∧ ecuSupports S B := Iff.rfl

theorem ecuSupports_orI_iff (S : EcuBase At) (A B : EcuFormula At) :
    ecuSupports S (.orI A B) ↔
      ∀ S' : EcuBase At, S ≤ S' → ∀ s : BasicSentence At,
        ecuEntailsIn S' {A} s.toEcuFormula → ecuEntailsIn S' {B} s.toEcuFormula →
        ecuSupports S' s.toEcuFormula := by
  simp [ecuSupports, ecuEntailsIn]

theorem ecuSupports_orC_iff (S : EcuBase At) (A B : EcuFormula At) :
    ecuSupports S (.orC A B) ↔
      ∀ S' : EcuBase At, S ≤ S' →
        ecuEntailsIn S' {A} .bot → ecuEntailsIn S' {B} .bot → ecuSupports S' .bot := by
  simp [ecuSupports, ecuEntailsIn]

theorem ecuSupports_impI_iff (S : EcuBase At) (A B : EcuFormula At) :
    ecuSupports S (.impI A B) ↔ ecuEntailsIn S {A} B := by
  simp [ecuSupports, ecuEntailsIn]

theorem ecuSupports_impC_iff (S : EcuBase At) (A B : EcuFormula At) :
    ecuSupports S (.impC A B) ↔
      ∀ S' : EcuBase At, S ≤ S' →
        ecuSupports S' A → ecuEntailsIn S' {B} .bot → ecuSupports S' .bot := by
  simp [ecuSupports, ecuEntailsIn]

/-- Equivalence of $\Vdash_S \neg A$ and $\Vdash_S A \to_i \bot$. -/
theorem ecuSupports_neg_iff_impI_bot (S : EcuBase At) (A : EcuFormula At) :
    ecuSupports S (.neg A) ↔ ecuSupports S (.impI A .bot) := Iff.rfl

/-- Equivalence of $\Vdash_S \neg A$ and $\Vdash_S A \to_c \bot$, establishing the semantic
collapse of classical and intuitionistic negation. -/
theorem ecuSupports_neg_iff_impC_bot (S : EcuBase At) (A : EcuFormula At) :
    ecuSupports S (.neg A) ↔ ecuSupports S (.impC A .bot) := by
  rw [ecuSupports_neg_iff, ecuSupports_impC_iff]
  constructor
  · intro h S' hSS' hA _
    exact h S' hSS' (by simp [hA])
  · intro h S' hSS' hA
    exact h S' hSS' (by simpa using hA) (fun S'' _ hbot ↦ by simp at hbot)

end SupportAPI

section BasicLemmata

variable {At : Type u}

/-- Consistency preservation under adjoining a non-contradictory atomic axiom. -/
theorem pc_lemma (S : EcuBase At) (p : At) :
    ¬ BaseExtension.AtomicDerives S.rules {.atom p} .bot ↔
      BaseExtension.IsConsistent BasicSentence.bot
        (insert (BaseExtension.AtomicRule.ofAtom (.atom p)) S.rules) :=
  (BaseExtension.isConsistent_insert_axiom_iff BasicSentence.bot S.rules (.atom p)).symm

/-- Generalized context equivalence for any basic sentence `s : BasicSentence At`. -/
theorem lemma_one_basic (S : EcuBase At) (Γ : Set (BasicSentence At)) (s : BasicSentence At) :
    ecuEntailsIn S (BasicSentence.toEcuFormula '' Γ) s.toEcuFormula ↔
      BaseExtension.AtomicDerives S.rules Γ s ∨ BaseExtension.AtomicDerives S.rules Γ .bot := by
  constructor
  · intro h
    let R' : Set (BaseExtension.AtomicRule (BasicSentence At)) :=
      S.rules ∪ BaseExtension.AtomicRule.ofAtom '' Γ
    by_cases hcons : BaseExtension.IsConsistent BasicSentence.bot R'
    · left
      let S' : EcuBase At := ⟨R', hcons⟩
      have hSS' : S ≤ S' := Set.subset_union_left
      have hΓ : ∀ B ∈ BasicSentence.toEcuFormula '' Γ, ecuSupports S' B := by
        rintro _ ⟨q, hq, rfl⟩
        rw [ecuSupports_toEcuFormula]
        exact BaseExtension.AtomicDerives.rule (r := BaseExtension.AtomicRule.ofAtom q)
          (Set.mem_union_right _ ⟨q, hq, rfl⟩) (fun _ hp ↦ absurd hp List.not_mem_nil)
      have hs : BaseExtension.AtomicDerives R' ∅ s :=
        (ecuSupports_toEcuFormula S' s).mp (h S' hSS' hΓ)
      simpa using BaseExtension.AtomicDerives.of_union_axioms hs
    · right
      exact not_not.mp
        ((BaseExtension.isConsistent_union_axioms_iff BasicSentence.bot S.rules Γ).not.mp hcons)
  · rintro (hd | hbot) S' hSS' hΓ
    · rw [ecuSupports_toEcuFormula]
      refine (hd.mono_base hSS').cut (fun q hq ↦ ?_)
      exact (ecuSupports_toEcuFormula S' q).mp (hΓ q.toEcuFormula ⟨q, hq, rfl⟩)
    · exfalso
      apply S'.consistent
      refine (hbot.mono_base hSS').cut (fun q hq ↦ ?_)
      exact (ecuSupports_toEcuFormula S' q).mp (hΓ q.toEcuFormula ⟨q, hq, rfl⟩)

/-- Exact match between atomic context support $\Gamma_{\mathsf{At}} \Vdash_S p_i$ and atomic
derivability $\Gamma_{\mathsf{At}} \vdash_S p \lor \Gamma_{\mathsf{At}} \vdash_S \bot$. -/
theorem lemma_one (S : EcuBase At) (Γ : Set (BasicSentence At)) (p : At) :
    ecuEntailsIn S (BasicSentence.toEcuFormula '' Γ) (.atomI p) ↔
      BaseExtension.AtomicDerives S.rules Γ (.atom p) ∨
        BaseExtension.AtomicDerives S.rules Γ .bot :=
  lemma_one_basic S Γ (.atom p)

/-- Monotonicity of ecumenical support $\Vdash_S D$ over base extensions. -/
theorem ecuSupports.mono {S S' : EcuBase At} (hSS' : S ≤ S') {D : EcuFormula At}
    (hD : ecuSupports S D) : ecuSupports S' D := by
  induction D generalizing S S' with
  | bot => exact BaseExtension.AtomicDerives.mono_base hD hSS'
  | atomI p => exact BaseExtension.AtomicDerives.mono_base hD hSS'
  | atomC p => exact fun S'' hS'S'' ↦ hD S'' (hSS'.trans hS'S'')
  | neg A => exact fun S'' hS'S'' ↦ hD S'' (hSS'.trans hS'S'')
  | and A B ihA ihB => exact ⟨ihA hSS' hD.1, ihB hSS' hD.2⟩
  | orI A B => exact fun S'' hS'S'' ↦ hD S'' (hSS'.trans hS'S'')
  | orC A B => exact fun S'' hS'S'' ↦ hD S'' (hSS'.trans hS'S'')
  | impI A B => exact fun S'' hS'S'' ↦ hD S'' (hSS'.trans hS'S'')
  | impC A B => exact fun S'' hS'S'' ↦ hD S'' (hSS'.trans hS'S'')

/-- Monotonicity of local semantic consequence $\Gamma \Vdash_S D$ over base extensions. -/
theorem ecuEntailsIn.mono {S S' : EcuBase At} (hSS' : S ≤ S')
    {Γ : Set (EcuFormula At)} {D : EcuFormula At} (h : ecuEntailsIn S Γ D) :
    ecuEntailsIn S' Γ D :=
  fun S'' hS'S'' ↦ h S'' (hSS'.trans hS'S'')

/-- Local consequence from an empty premise set reduces to support at the base. -/
theorem ecuEntailsIn_empty_iff (S : EcuBase At) (D : EcuFormula At) :
    ecuEntailsIn S ∅ D ↔ ecuSupports S D := by
  refine ⟨fun h ↦ h S le_rfl (fun _ hmem ↦ False.elim hmem), fun h S' hSS' _ ↦ h.mono hSS'⟩

private lemma singleton_mem {P : EcuFormula At → Prop} {A : EcuFormula At} (hA : P A) :
    ∀ B ∈ ({A} : Set (EcuFormula At)), P B :=
  fun _ h ↦ h ▸ hA

private lemma not_of_orI_entailsIn {S : EcuBase At} {A B E : EcuFormula At}
    (hAB : ecuSupports S (.orI A B)) (hA : ecuEntailsIn S {A} E) (hB : ecuEntailsIn S {B} E)
    (hcontra : ∀ S' : EcuBase At, S ≤ S' → ecuSupports S' E → ecuSupports S' .bot) :
    ecuSupports S .bot := by
  refine (ecuSupports_orI_iff S A B).mp hAB S le_rfl .bot ?_ ?_
  · exact fun S' hSS' hA' ↦ hcontra S' hSS' (hA S' hSS' (singleton_mem (hA' A rfl)))
  · exact fun S' hSS' hB' ↦ hcontra S' hSS' (hB S' hSS' (singleton_mem (hB' B rfl)))

/-- Generalized Disjunction Lemma: if $\Vdash_S A \lor_i B$, $A \Vdash_S E$, and $B \Vdash_S E$,
then $\Vdash_S E$ for any formula $E \in \mathcal{L}$. -/
theorem disjunction_lemma (S : EcuBase At) (A B E : EcuFormula At)
    (hAB : ecuSupports S (.orI A B)) (hA : ecuEntailsIn S {A} E)
    (hB : ecuEntailsIn S {B} E) : ecuSupports S E := by
  induction E generalizing S with
  | bot =>
    exact (ecuSupports_orI_iff S A B).mp hAB S le_rfl .bot hA hB
  | atomI p =>
    exact (ecuSupports_orI_iff S A B).mp hAB S le_rfl (.atom p) hA hB
  | atomC p =>
    intro S' hSS' hp
    refine S'.consistent (not_of_orI_entailsIn (hAB.mono hSS') (hA.mono hSS') (hB.mono hSS') ?_)
    exact fun S'' hS'S'' hE ↦ False.elim (hE S'' le_rfl (hp.mono_base hS'S''))
  | neg C =>
    intro S' hSS' hC
    refine not_of_orI_entailsIn (hAB.mono hSS') (hA.mono hSS') (hB.mono hSS') ?_
    exact fun S'' hS'S'' hE ↦ hE S'' le_rfl (hC.mono hS'S'')
  | and C D ihC ihD =>
    refine ⟨ihC S hAB (fun S' h hA' ↦ (hA S' h hA').1) (fun S' h hB' ↦ (hB S' h hB').1),
      ihD S hAB (fun S' h hA' ↦ (hA S' h hA').2) (fun S' h hB' ↦ (hB S' h hB').2)⟩
  | orI C D =>
    intro S' hSS' s hC hD
    rw [← ecuSupports_toEcuFormula]
    refine (ecuSupports_orI_iff S' A B).mp (hAB.mono hSS') S' le_rfl s ?_ ?_
    · exact fun S'' hS'S'' hA'' ↦ (ecuSupports_toEcuFormula S'' s).mpr
        (hA S'' (hSS'.trans hS'S'') (singleton_mem (hA'' A rfl)) S'' le_rfl s
          (fun S''' h hC' ↦ hC S''' (hS'S''.trans h) hC')
          (fun S''' h hD' ↦ hD S''' (hS'S''.trans h) hD'))
    · exact fun S'' hS'S'' hB'' ↦ (ecuSupports_toEcuFormula S'' s).mpr
        (hB S'' (hSS'.trans hS'S'') (singleton_mem (hB'' B rfl)) S'' le_rfl s
          (fun S''' h hC' ↦ hC S''' (hS'S''.trans h) hC')
          (fun S''' h hD' ↦ hD S''' (hS'S''.trans h) hD'))
  | impI C D _ ihD =>
    intro S' hSS' hC
    refine ihD S' (hAB.mono hSS') ?_ ?_
    · exact fun S'' hS'S'' hA'' ↦
        hA S'' (hSS'.trans hS'S'') (singleton_mem (hA'' A rfl)) S'' le_rfl (hC.mono hS'S'')
    · exact fun S'' hS'S'' hB'' ↦
        hB S'' (hSS'.trans hS'S'') (singleton_mem (hB'' B rfl)) S'' le_rfl (hC.mono hS'S'')
  | orC C D =>
    intro S' hSS' hC hD
    refine not_of_orI_entailsIn (hAB.mono hSS') (hA.mono hSS') (hB.mono hSS') ?_
    exact fun S'' hS'S'' hE ↦
      hE S'' le_rfl (fun S''' h ↦ hC S''' (hS'S''.trans h))
        (fun S''' h ↦ hD S''' (hS'S''.trans h))
  | impC C D =>
    intro S' hSS' hC hD
    refine not_of_orI_entailsIn (hAB.mono hSS') (hA.mono hSS') (hB.mono hSS') ?_
    exact fun S'' hS'S'' hE ↦
      hE S'' le_rfl (hC.mono hS'S'') (fun S''' h ↦ hD S''' (hS'S''.trans h))

end BasicLemmata

end EcumenicalBeS
