module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jun Suzuki, Charles Grellois, Katsuhiko Sano, "Phase Semantic Cut-elimination for Intuitionistic
Linear Logic with Fixed Points", arXiv:2607.20187 (v1), https://arxiv.org/abs/2607.20187,
EPTCS 449, 2026, pp. 221-238, DOI: 10.4204/EPTCS.449.14. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Logic.LinearLogic.PhaseSpace
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# IMALL and Phase Semantic Cut-Elimination

This module formalizes Section 2 of Suzuki, Grellois, and Sano (2026), covering the syntax
`IMALLFormula`, two-sided multiset sequent calculus `IMALLDeriv` (with and without `Cut`),
cut-free inversion lemmas, Okada's intuitionistic phase models (`IMALLPhaseModel`), soundness,
the syntactic intuitionistic phase model (`imallSyntacticModel`), Okada's simultaneous-induction
lemma, cut-free completeness, and semantic cut-elimination for both single-formula and general
sequents.

## Main declarations

- `Papers.arxiv_2607_20187.IMALLFormula`: propositional formulas of IMALL over an arbitrary type
  `P` of propositional variables, together with list tensor
  `Papers.arxiv_2607_20187.IMALLFormula.listTensor`.
- `Papers.arxiv_2607_20187.IMALLDeriv`, `Papers.arxiv_2607_20187.IMALLProves`: sequent derivations
  and provability for `IMALL` (`allowCut = true`) and cut-free `IMALL⁻` (`allowCut = false`).
- `Papers.arxiv_2607_20187.IMALLProves.inv_lolliR`,
  `Papers.arxiv_2607_20187.IMALLProves.inv_tensorL`: cut-free inversion lemmas for `⊸` on the
  right and `⊗` on the left.
- `Papers.arxiv_2607_20187.IMALLPhaseModel`, `Papers.arxiv_2607_20187.IMALLPhaseModel.interp`,
  `Papers.arxiv_2607_20187.IMALLPhaseModel.interp_mem_closedSets`,
  `Papers.arxiv_2607_20187.IMALLPhaseModel.IsTrue`: intuitionistic phase models and formula
  interpretation.
- `Papers.arxiv_2607_20187.IMALLProves.soundness`,
  `Papers.arxiv_2607_20187.IMALLProves.soundness_empty`: soundness of `IMALL` for intuitionistic
  phase models.
- `Papers.arxiv_2607_20187.imallPrCf`, `Papers.arxiv_2607_20187.imallSyntacticSpace`,
  `Papers.arxiv_2607_20187.imallSyntacticModel`,
  `Papers.arxiv_2607_20187.imallSyntacticModel_singleton_mem_and_subset`: syntactic phase model
  and Okada's simultaneous induction lemma.
- `Papers.arxiv_2607_20187.imall_cutFree_completeness`,
  `Papers.arxiv_2607_20187.imall_cut_elimination_empty`,
  `Papers.arxiv_2607_20187.imall_cut_elimination`: cut-free completeness and semantic
  cut-elimination for `IMALL`.

## Source correspondence

Corresponds to `example.tex` (`arXiv:2607.20187v1`), Section 2:

- Table 1 (`\label{table:IMALL}`): `Papers.arxiv_2607_20187.IMALLFormula`,
  `Papers.arxiv_2607_20187.IMALLDeriv`, `Papers.arxiv_2607_20187.IMALLProves`.
- Lemma 2.1 (`\label{inversionForIMALL}`): `Papers.arxiv_2607_20187.IMALLProves.inv_lolliR`,
  `Papers.arxiv_2607_20187.IMALLProves.inv_tensorL`.
- Definition 2.2 (`\label{theSetOfClosedSets}`), Proposition 2.3 (`\label{closureProposition}`),
  Proposition 2.4: re-exported via `LinearLogic.IntuitionisticPhaseSpace` from
  `PaperLib.Logic.LinearLogic.PhaseSpace`.
- Proposition 2.5: `Papers.arxiv_2607_20187.IMALLPhaseModel.interp_mem_closedSets`.
- Proposition 2.6 (`\label{SoundnessForIMALL}`): `Papers.arxiv_2607_20187.IMALLProves.soundness`,
  `Papers.arxiv_2607_20187.IMALLProves.soundness_empty`.
- Definition 2.7: `Papers.arxiv_2607_20187.imallPrCf`,
  `Papers.arxiv_2607_20187.imallSyntacticSpace`, `Papers.arxiv_2607_20187.imallSyntacticModel`.
- Proposition 2.8 (`\label{OkadaIMALL}`):
  `Papers.arxiv_2607_20187.imallSyntacticModel_singleton_mem_and_subset`.
- Proposition 2.9 (`\label{CutFreeCompletenessForIMALL}`; note that the remark following
  Proposition 2.8 in `example.tex` is wrapped in `\if0...\fi` and omitted when compiled):
  `Papers.arxiv_2607_20187.imall_cutFree_completeness`.
- Proposition 2.10, Corollary 2.11: `Papers.arxiv_2607_20187.imall_cut_elimination_empty`,
  `Papers.arxiv_2607_20187.imall_cut_elimination`.
-/

@[expose] public section

open scoped Pointwise
open LinearLogic

namespace Papers.arxiv_2607_20187

/-! ### IMALL syntax and list tensor -/

/-- Formulas of propositional intuitionistic multiplicative-additive linear logic `IMALL` over
a type `P` of propositional variables. -/
inductive IMALLFormula (P : Type*) : Type _
  | prop : P → IMALLFormula P
  | one : IMALLFormula P
  | top : IMALLFormula P
  | zero : IMALLFormula P
  | tensor : IMALLFormula P → IMALLFormula P → IMALLFormula P
  | with_ : IMALLFormula P → IMALLFormula P → IMALLFormula P
  | oplus : IMALLFormula P → IMALLFormula P → IMALLFormula P
  | lolli : IMALLFormula P → IMALLFormula P → IMALLFormula P
  deriving DecidableEq

namespace IMALLFormula

variable {P : Type*}

/-- Right-associated tensor product of a list of IMALL formulas, with empty product `one`. -/
def listTensor : List (IMALLFormula P) → IMALLFormula P
  | [] => .one
  | A :: l => .tensor A (listTensor l)

/-- Unfolding of `listTensor` on `[]`. -/
@[simp, grind =]
theorem listTensor_nil : listTensor ([] : List (IMALLFormula P)) = .one := rfl

/-- Unfolding of `listTensor` on `A :: l`. -/
@[simp, grind =]
theorem listTensor_cons (A : IMALLFormula P) (l : List (IMALLFormula P)) :
    listTensor (A :: l) = .tensor A (listTensor l) := rfl

end IMALLFormula

/-! ### Sequent calculus for IMALL and IMALL⁻ -/

/-- Sequent calculus derivations for `IMALL` (`allowCut = true`) and cut-free `IMALL⁻`
(`allowCut = false`). Antecedents are finite multisets `Multiset (IMALLFormula P)`. -/
inductive IMALLDeriv {P : Type*} (allowCut : Bool) :
    Multiset (IMALLFormula P) → IMALLFormula P → Type _
  | id (A : IMALLFormula P) : IMALLDeriv allowCut {A} A
  | cut {Γ Δ : Multiset (IMALLFormula P)} {A B : IMALLFormula P}
      (hcut : allowCut = true) :
      IMALLDeriv allowCut Γ A → IMALLDeriv allowCut (A ::ₘ Δ) B →
      IMALLDeriv allowCut (Γ + Δ) B
  | oneR : IMALLDeriv allowCut 0 .one
  | oneL {Γ : Multiset (IMALLFormula P)} {C : IMALLFormula P} :
      IMALLDeriv allowCut Γ C → IMALLDeriv allowCut (.one ::ₘ Γ) C
  | topR (Γ : Multiset (IMALLFormula P)) : IMALLDeriv allowCut Γ .top
  | zeroL (Γ : Multiset (IMALLFormula P)) (C : IMALLFormula P) :
      IMALLDeriv allowCut (.zero ::ₘ Γ) C
  | tensorR {Γ Δ : Multiset (IMALLFormula P)} {A B : IMALLFormula P} :
      IMALLDeriv allowCut Γ A → IMALLDeriv allowCut Δ B →
      IMALLDeriv allowCut (Γ + Δ) (.tensor A B)
  | tensorL {Γ : Multiset (IMALLFormula P)} {A B C : IMALLFormula P} :
      IMALLDeriv allowCut (A ::ₘ B ::ₘ Γ) C →
      IMALLDeriv allowCut (.tensor A B ::ₘ Γ) C
  | withR {Γ : Multiset (IMALLFormula P)} {A B : IMALLFormula P} :
      IMALLDeriv allowCut Γ A → IMALLDeriv allowCut Γ B →
      IMALLDeriv allowCut Γ (.with_ A B)
  | withL₁ {Γ : Multiset (IMALLFormula P)} {A B C : IMALLFormula P} :
      IMALLDeriv allowCut (A ::ₘ Γ) C → IMALLDeriv allowCut (.with_ A B ::ₘ Γ) C
  | withL₂ {Γ : Multiset (IMALLFormula P)} {A B C : IMALLFormula P} :
      IMALLDeriv allowCut (B ::ₘ Γ) C → IMALLDeriv allowCut (.with_ A B ::ₘ Γ) C
  | oplusR₁ {Γ : Multiset (IMALLFormula P)} {A B : IMALLFormula P} :
      IMALLDeriv allowCut Γ A → IMALLDeriv allowCut Γ (.oplus A B)
  | oplusR₂ {Γ : Multiset (IMALLFormula P)} {A B : IMALLFormula P} :
      IMALLDeriv allowCut Γ B → IMALLDeriv allowCut Γ (.oplus A B)
  | oplusL {Γ : Multiset (IMALLFormula P)} {A B C : IMALLFormula P} :
      IMALLDeriv allowCut (A ::ₘ Γ) C → IMALLDeriv allowCut (B ::ₘ Γ) C →
      IMALLDeriv allowCut (.oplus A B ::ₘ Γ) C
  | lolliR {Γ : Multiset (IMALLFormula P)} {A B : IMALLFormula P} :
      IMALLDeriv allowCut (A ::ₘ Γ) B → IMALLDeriv allowCut Γ (.lolli A B)
  | lolliL {Γ Δ : Multiset (IMALLFormula P)} {A B C : IMALLFormula P} :
      IMALLDeriv allowCut Γ A → IMALLDeriv allowCut (B ::ₘ Δ) C →
      IMALLDeriv allowCut (.lolli A B ::ₘ (Γ + Δ)) C

/-- Provability of a sequent `Γ ⊢ C` in `IMALL` (`allowCut = true`) or `IMALL⁻`
(`allowCut = false`). -/
def IMALLProves {P : Type*} (allowCut : Bool)
    (Γ : Multiset (IMALLFormula P)) (C : IMALLFormula P) : Prop :=
  Nonempty (IMALLDeriv allowCut Γ C)

/-- Definitional unfolding of `IMALLProves`. -/
theorem imallProves_iff {P : Type*} {allowCut : Bool}
    {Γ : Multiset (IMALLFormula P)} {C : IMALLFormula P} :
    IMALLProves allowCut Γ C ↔ Nonempty (IMALLDeriv allowCut Γ C) := Iff.rfl

private theorem multiset_cons_eq_cons_cases {α : Type*} {a b : α} {s t : Multiset α}
    (h : a ::ₘ s = b ::ₘ t) :
    (a = b ∧ s = t) ∨ ∃ u : Multiset α, s = b ::ₘ u ∧ t = a ::ₘ u := by
  classical
  by_cases hab : a = b
  · subst hab
    exact Or.inl ⟨rfl, (Multiset.cons_inj_right a).mp h⟩
  · right
    have hb : b ∈ s := by
      have : b ∈ a ::ₘ s := h ▸ Multiset.mem_cons_self b t
      exact (Multiset.mem_cons.mp this).resolve_left (Ne.symm hab)
    rcases Multiset.exists_cons_of_mem hb with ⟨u, rfl⟩
    refine ⟨u, rfl, ?_⟩
    rw [Multiset.cons_swap] at h
    exact ((Multiset.cons_inj_right b).mp h).symm

private theorem multiset_cons_eq_add_cases {α : Type*} {a : α} {s t₁ t₂ : Multiset α}
    (h : a ::ₘ s = t₁ + t₂) :
    (∃ u, t₁ = a ::ₘ u ∧ s = u + t₂) ∨ (∃ u, t₂ = a ::ₘ u ∧ s = t₁ + u) := by
  classical
  have ha : a ∈ t₁ + t₂ := h ▸ Multiset.mem_cons_self a s
  rcases Multiset.mem_add.mp ha with ha₁ | ha₂
  · left
    rcases Multiset.exists_cons_of_mem ha₁ with ⟨u, rfl⟩
    refine ⟨u, rfl, ?_⟩
    rw [Multiset.cons_add] at h
    exact (Multiset.cons_inj_right a).mp h
  · right
    rcases Multiset.exists_cons_of_mem ha₂ with ⟨u, rfl⟩
    refine ⟨u, rfl, ?_⟩
    rw [Multiset.add_cons] at h
    exact (Multiset.cons_inj_right a).mp h

namespace IMALLProves

variable {P : Type*}

/-- Every cut-free proof in `IMALL⁻` is also a proof in `IMALL`. -/
theorem to_withCut {Γ : Multiset (IMALLFormula P)} {C : IMALLFormula P}
    (h : IMALLProves false Γ C) : IMALLProves true Γ C := by
  rcases h with ⟨d⟩
  induction d with
  | id A => exact ⟨.id A⟩
  | cut hcut _ _ => exact absurd hcut (by decide)
  | oneR => exact ⟨.oneR⟩
  | oneL _ ih => rcases ih with ⟨d⟩; exact ⟨.oneL d⟩
  | topR Γ => exact ⟨.topR Γ⟩
  | zeroL Γ C => exact ⟨.zeroL Γ C⟩
  | tensorR _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.tensorR d₁ d₂⟩
  | tensorL _ ih => rcases ih with ⟨d⟩; exact ⟨.tensorL d⟩
  | withR _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.withR d₁ d₂⟩
  | withL₁ _ ih => rcases ih with ⟨d⟩; exact ⟨.withL₁ d⟩
  | withL₂ _ ih => rcases ih with ⟨d⟩; exact ⟨.withL₂ d⟩
  | oplusR₁ _ ih => rcases ih with ⟨d⟩; exact ⟨.oplusR₁ d⟩
  | oplusR₂ _ ih => rcases ih with ⟨d⟩; exact ⟨.oplusR₂ d⟩
  | oplusL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.oplusL d₁ d₂⟩
  | lolliR _ ih => rcases ih with ⟨d⟩; exact ⟨.lolliR d⟩
  | lolliL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.lolliL d₁ d₂⟩

private theorem inv_lolliR_aux {Γ : Multiset (IMALLFormula P)} {F : IMALLFormula P}
    (d : IMALLDeriv false Γ F) :
    ∀ {A B : IMALLFormula P}, F = .lolli A B → IMALLProves false (A ::ₘ Γ) B := by
  induction d with
  | id X =>
    intro A B hF
    subst hF
    have d := IMALLDeriv.lolliL (allowCut := false) (IMALLDeriv.id A) (IMALLDeriv.id B)
    have heq : (IMALLFormula.lolli A B ::ₘ ({A} + (0 : Multiset (IMALLFormula P)))) =
        A ::ₘ {.lolli A B} := by
      change IMALLFormula.lolli A B ::ₘ ((A ::ₘ 0) + 0) = A ::ₘ (IMALLFormula.lolli A B ::ₘ 0)
      rw [add_zero, Multiset.cons_swap]
    exact ⟨heq ▸ d⟩
  | cut h _ _ => exact absurd h (by decide)
  | oneR => intro _ _ h; cases h
  | oneL _ ih =>
    intro A B hF
    rcases ih hF with ⟨d⟩
    rw [Multiset.cons_swap]
    exact ⟨.oneL d⟩
  | topR _ => intro _ _ h; cases h
  | zeroL Γ C =>
    intro A B hF
    subst hF
    rw [Multiset.cons_swap]
    exact ⟨.zeroL (A ::ₘ Γ) B⟩
  | tensorR _ _ => intro _ _ h; cases h
  | @tensorL Γ₁ A₁ B₁ C₁ _ ih =>
    intro A B hF
    rcases ih hF with ⟨d⟩
    rw [Multiset.cons_swap]
    have heq : A ::ₘ A₁ ::ₘ B₁ ::ₘ Γ₁ = A₁ ::ₘ B₁ ::ₘ A ::ₘ Γ₁ := by
      rw [Multiset.cons_swap A A₁, Multiset.cons_swap A B₁]
    exact ⟨.tensorL (heq ▸ d)⟩
  | withR _ _ => intro _ _ h; cases h
  | withL₁ _ ih =>
    intro A B hF
    rcases ih hF with ⟨d⟩
    rw [Multiset.cons_swap]
    exact ⟨.withL₁ (Multiset.cons_swap _ _ _ ▸ d)⟩
  | withL₂ _ ih =>
    intro A B hF
    rcases ih hF with ⟨d⟩
    rw [Multiset.cons_swap]
    exact ⟨.withL₂ (Multiset.cons_swap _ _ _ ▸ d)⟩
  | oplusR₁ _ => intro _ _ h; cases h
  | oplusR₂ _ => intro _ _ h; cases h
  | oplusL _ _ ih₁ ih₂ =>
    intro A B hF
    rcases ih₁ hF with ⟨d₁⟩
    rcases ih₂ hF with ⟨d₂⟩
    rw [Multiset.cons_swap]
    exact ⟨.oplusL (Multiset.cons_swap _ _ _ ▸ d₁) (Multiset.cons_swap _ _ _ ▸ d₂)⟩
  | lolliR d _ =>
    intro A B hF
    cases hF
    exact ⟨d⟩
  | @lolliL Γ₁ Δ₁ A₁ B₁ C₁ d₁ _ _ ih₂ =>
    intro A B hF
    rcases ih₂ hF with ⟨d₂⟩
    rw [Multiset.cons_swap]
    have d₂' : IMALLDeriv false (B₁ ::ₘ (A ::ₘ Δ₁)) B := Multiset.cons_swap A B₁ Δ₁ ▸ d₂
    have d := IMALLDeriv.lolliL d₁ d₂'
    have heq : (IMALLFormula.lolli A₁ B₁ ::ₘ (Γ₁ + (A ::ₘ Δ₁))) =
        (IMALLFormula.lolli A₁ B₁ ::ₘ (A ::ₘ (Γ₁ + Δ₁))) := by
      rw [Multiset.add_cons]
    exact ⟨heq ▸ d⟩

/-- Lemma 2.1(1) (`inversionForIMALL`): if `Γ ⊢ A ⊸ B` is provable in `IMALL⁻`, then
`A, Γ ⊢ B` is provable in `IMALL⁻`. -/
theorem inv_lolliR {Γ : Multiset (IMALLFormula P)} {A B : IMALLFormula P}
    (h : IMALLProves false Γ (.lolli A B)) : IMALLProves false (A ::ₘ Γ) B := by
  rcases h with ⟨d⟩
  exact inv_lolliR_aux d rfl

private theorem inv_tensorL_aux {Ω : Multiset (IMALLFormula P)} {C : IMALLFormula P}
    (d : IMALLDeriv false Ω C) :
    ∀ {A B : IMALLFormula P} {Γ : Multiset (IMALLFormula P)},
      Ω = .tensor A B ::ₘ Γ → IMALLProves false (A ::ₘ B ::ₘ Γ) C := by
  induction d with
  | id X =>
    intro A B Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨rfl, h0⟩ | ⟨u, hu, _⟩
    · subst h0
      have d := IMALLDeriv.tensorR (allowCut := false) (IMALLDeriv.id A) (IMALLDeriv.id B)
      have heq : ({A} + {B} : Multiset (IMALLFormula P)) = A ::ₘ B ::ₘ 0 := by simp
      exact ⟨heq ▸ d⟩
    · exact absurd hu Multiset.zero_ne_cons
  | cut h _ _ => exact absurd h (by decide)
  | oneR => intro _ _ _ hΩ; exact absurd hΩ Multiset.zero_ne_cons
  | oneL _ ih =>
    intro A B Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h1, _⟩ | ⟨u, rfl, rfl⟩
    · cases h1
    · rcases ih rfl with ⟨d⟩
      have heq : A ::ₘ B ::ₘ .one ::ₘ u = .one ::ₘ A ::ₘ B ::ₘ u := by
        rw [Multiset.cons_swap B .one u, Multiset.cons_swap A .one]
      exact ⟨heq ▸ IMALLDeriv.oneL d⟩
  | topR _ => intro A B Γ _; exact ⟨.topR (A ::ₘ B ::ₘ Γ)⟩
  | zeroL _ C =>
    intro A B Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h0, _⟩ | ⟨u, _, rfl⟩
    · cases h0
    · have heq : A ::ₘ B ::ₘ .zero ::ₘ u = .zero ::ₘ A ::ₘ B ::ₘ u := by
        rw [Multiset.cons_swap B .zero u, Multiset.cons_swap A .zero]
      exact ⟨heq ▸ IMALLDeriv.zeroL (A ::ₘ B ::ₘ u) C⟩
  | @tensorR Γ₁ Γ₂ A₁ B₁ d₁ d₂ ih₁ ih₂ =>
    intro A B Γ hΩ
    rcases multiset_cons_eq_add_cases hΩ.symm with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
    · rcases ih₁ rfl with ⟨h₁⟩
      have heq : (A ::ₘ B ::ₘ u) + Γ₂ = A ::ₘ B ::ₘ (u + Γ₂) := by simp [Multiset.cons_add]
      exact ⟨heq ▸ IMALLDeriv.tensorR h₁ d₂⟩
    · rcases ih₂ rfl with ⟨h₂⟩
      have heq : Γ₁ + (A ::ₘ B ::ₘ u) = A ::ₘ B ::ₘ (Γ₁ + u) := by simp [Multiset.add_cons]
      exact ⟨heq ▸ IMALLDeriv.tensorR d₁ h₂⟩
  | @tensorL Γ₁ A₁ B₁ C₁ d ih =>
    intro A B Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨ht, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases ht
      exact ⟨d⟩
    · have hswap : A₁ ::ₘ B₁ ::ₘ (.tensor A B ::ₘ u) = .tensor A B ::ₘ (A₁ ::ₘ B₁ ::ₘ u) := by
        rw [Multiset.cons_swap B₁ (.tensor A B) u, Multiset.cons_swap A₁ (.tensor A B)]
      rcases ih hswap with ⟨h⟩
      have heq : A ::ₘ B ::ₘ (.tensor A₁ B₁ ::ₘ u) = .tensor A₁ B₁ ::ₘ A ::ₘ B ::ₘ u := by
        rw [Multiset.cons_swap B, Multiset.cons_swap A]
      rw [heq]
      have heq2 : A₁ ::ₘ B₁ ::ₘ A ::ₘ B ::ₘ u = A ::ₘ B ::ₘ A₁ ::ₘ B₁ ::ₘ u := by
        rw [Multiset.cons_swap B₁ A, Multiset.cons_swap B₁ B, Multiset.cons_swap A₁ A,
          Multiset.cons_swap A₁ B]
      exact ⟨.tensorL (heq2 ▸ h)⟩
  | withR _ _ ih₁ ih₂ =>
    intro A B Γ hΩ
    rcases ih₁ hΩ with ⟨h₁⟩
    rcases ih₂ hΩ with ⟨h₂⟩
    exact ⟨.withR h₁ h₂⟩
  | @withL₁ Γ₁ A₁ B₁ C₁ _ ih =>
    intro A B Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · cases h
    · rcases ih (Multiset.cons_swap A₁ (.tensor A B) u) with ⟨h⟩
      have heq : A ::ₘ B ::ₘ (.with_ A₁ B₁ ::ₘ u) = .with_ A₁ B₁ ::ₘ A ::ₘ B ::ₘ u := by
        rw [Multiset.cons_swap B, Multiset.cons_swap A]
      rw [heq]
      have heq2 : A₁ ::ₘ A ::ₘ B ::ₘ u = A ::ₘ B ::ₘ A₁ ::ₘ u := by
        rw [Multiset.cons_swap A₁ A, Multiset.cons_swap A₁ B]
      exact ⟨.withL₁ (heq2 ▸ h)⟩
  | @withL₂ Γ₁ A₁ B₁ C₁ _ ih =>
    intro A B Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · cases h
    · rcases ih (Multiset.cons_swap B₁ (.tensor A B) u) with ⟨h⟩
      have heq : A ::ₘ B ::ₘ (.with_ A₁ B₁ ::ₘ u) = .with_ A₁ B₁ ::ₘ A ::ₘ B ::ₘ u := by
        rw [Multiset.cons_swap B, Multiset.cons_swap A]
      rw [heq]
      have heq2 : B₁ ::ₘ A ::ₘ B ::ₘ u = A ::ₘ B ::ₘ B₁ ::ₘ u := by
        rw [Multiset.cons_swap B₁ A, Multiset.cons_swap B₁ B]
      exact ⟨.withL₂ (heq2 ▸ h)⟩
  | oplusR₁ _ ih =>
    intro A B Γ hΩ
    rcases ih hΩ with ⟨h⟩
    exact ⟨.oplusR₁ h⟩
  | oplusR₂ _ ih =>
    intro A B Γ hΩ
    rcases ih hΩ with ⟨h⟩
    exact ⟨.oplusR₂ h⟩
  | @oplusL Γ₁ A₁ B₁ C₁ _ _ ih₁ ih₂ =>
    intro A B Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · cases h
    · rcases ih₁ (Multiset.cons_swap A₁ (.tensor A B) u) with ⟨h₁⟩
      rcases ih₂ (Multiset.cons_swap B₁ (.tensor A B) u) with ⟨h₂⟩
      have heq : A ::ₘ B ::ₘ (.oplus A₁ B₁ ::ₘ u) = .oplus A₁ B₁ ::ₘ A ::ₘ B ::ₘ u := by
        rw [Multiset.cons_swap B, Multiset.cons_swap A]
      rw [heq]
      have heq1 : A₁ ::ₘ A ::ₘ B ::ₘ u = A ::ₘ B ::ₘ A₁ ::ₘ u := by
        rw [Multiset.cons_swap A₁ A, Multiset.cons_swap A₁ B]
      have heq2 : B₁ ::ₘ A ::ₘ B ::ₘ u = A ::ₘ B ::ₘ B₁ ::ₘ u := by
        rw [Multiset.cons_swap B₁ A, Multiset.cons_swap B₁ B]
      exact ⟨.oplusL (heq1 ▸ h₁) (heq2 ▸ h₂)⟩
  | @lolliR Γ₁ A₁ B₁ _ ih =>
    intro A B Γ hΩ
    rcases ih (by rw [hΩ, Multiset.cons_swap]) with ⟨h⟩
    have heq : A₁ ::ₘ A ::ₘ B ::ₘ Γ = A ::ₘ B ::ₘ A₁ ::ₘ Γ := by
      rw [Multiset.cons_swap A₁ A, Multiset.cons_swap A₁ B]
    exact ⟨.lolliR (heq ▸ h)⟩
  | @lolliL Γ₁ Δ₁ A₁ B₁ C₁ d₁ d₂ ih₁ ih₂ =>
    intro A B Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, hu, rfl⟩
    · cases h
    · rcases multiset_cons_eq_add_cases hu.symm with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
      · rcases ih₁ rfl with ⟨h₁⟩
        have heq : (.lolli A₁ B₁ ::ₘ ((A ::ₘ B ::ₘ v) + Δ₁)) =
            A ::ₘ B ::ₘ (.lolli A₁ B₁ ::ₘ (v + Δ₁)) := by
          simp only [Multiset.cons_add]
          rw [Multiset.cons_swap _ A, Multiset.cons_swap _ B]
        exact ⟨heq ▸ IMALLDeriv.lolliL h₁ d₂⟩
      · rcases ih₂ (Multiset.cons_swap B₁ (.tensor A B) v) with ⟨h₂⟩
        have h₂' : IMALLDeriv false (B₁ ::ₘ A ::ₘ B ::ₘ v) C₁ := by
          have heq : B₁ ::ₘ A ::ₘ B ::ₘ v = A ::ₘ B ::ₘ B₁ ::ₘ v := by
            rw [Multiset.cons_swap B₁ A, Multiset.cons_swap B₁ B]
          exact heq ▸ h₂
        have heq : (.lolli A₁ B₁ ::ₘ (Γ₁ + (A ::ₘ B ::ₘ v))) =
            A ::ₘ B ::ₘ (.lolli A₁ B₁ ::ₘ (Γ₁ + v)) := by
          simp only [Multiset.add_cons]
          rw [Multiset.cons_swap _ A, Multiset.cons_swap _ B]
        exact ⟨heq ▸ IMALLDeriv.lolliL d₁ h₂'⟩

/-- Lemma 2.1(2) (`inversionForIMALL`): if `A ⊗ B, Γ ⊢ C` is provable in `IMALL⁻`, then
`A, B, Γ ⊢ C` is provable in `IMALL⁻`. -/
theorem inv_tensorL {Γ : Multiset (IMALLFormula P)} {A B C : IMALLFormula P}
    (h : IMALLProves false (.tensor A B ::ₘ Γ) C) : IMALLProves false (A ::ₘ B ::ₘ Γ) C := by
  rcases h with ⟨d⟩
  exact inv_tensorL_aux d rfl

private theorem inv_oneL_aux {Ω : Multiset (IMALLFormula P)} {C : IMALLFormula P}
    (d : IMALLDeriv false Ω C) :
    ∀ {Γ : Multiset (IMALLFormula P)}, Ω = .one ::ₘ Γ → IMALLProves false Γ C := by
  induction d with
  | id X =>
    intro Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨rfl, h0⟩ | ⟨u, hu, _⟩
    · subst h0; exact ⟨.oneR⟩
    · exact absurd hu Multiset.zero_ne_cons
  | cut h _ _ => exact absurd h (by decide)
  | oneR => intro _ hΩ; exact absurd hΩ Multiset.zero_ne_cons
  | oneL d ih =>
    intro Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨_, rfl⟩ | ⟨u, rfl, rfl⟩
    · exact ⟨d⟩
    · rcases ih rfl with ⟨h⟩; exact ⟨.oneL h⟩
  | topR _ => intro Γ _; exact ⟨.topR Γ⟩
  | zeroL _ C =>
    intro Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, _, rfl⟩
    · cases h
    · exact ⟨.zeroL u C⟩
  | tensorR d₁ d₂ ih₁ ih₂ =>
    intro Γ hΩ
    rcases multiset_cons_eq_add_cases hΩ.symm with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
    · rcases ih₁ rfl with ⟨h₁⟩; exact ⟨.tensorR h₁ d₂⟩
    · rcases ih₂ rfl with ⟨h₂⟩; exact ⟨.tensorR d₁ h₂⟩
  | @tensorL Γ₁ A₁ B₁ C₁ _ ih =>
    intro Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · cases h
    · have hswap : A₁ ::ₘ B₁ ::ₘ (.one ::ₘ u) = .one ::ₘ (A₁ ::ₘ B₁ ::ₘ u) := by
        rw [Multiset.cons_swap B₁ .one u, Multiset.cons_swap A₁ .one]
      rcases ih hswap with ⟨h⟩
      exact ⟨.tensorL h⟩
  | withR _ _ ih₁ ih₂ =>
    intro Γ hΩ
    rcases ih₁ hΩ with ⟨h₁⟩; rcases ih₂ hΩ with ⟨h₂⟩
    exact ⟨.withR h₁ h₂⟩
  | withL₁ _ ih =>
    intro Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · cases h
    · rcases ih (Multiset.cons_swap _ .one u) with ⟨h⟩; exact ⟨.withL₁ h⟩
  | withL₂ _ ih =>
    intro Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · cases h
    · rcases ih (Multiset.cons_swap _ .one u) with ⟨h⟩; exact ⟨.withL₂ h⟩
  | oplusR₁ _ ih => intro Γ hΩ; rcases ih hΩ with ⟨h⟩; exact ⟨.oplusR₁ h⟩
  | oplusR₂ _ ih => intro Γ hΩ; rcases ih hΩ with ⟨h⟩; exact ⟨.oplusR₂ h⟩
  | oplusL _ _ ih₁ ih₂ =>
    intro Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · cases h
    · rcases ih₁ (Multiset.cons_swap _ .one u) with ⟨h₁⟩
      rcases ih₂ (Multiset.cons_swap _ .one u) with ⟨h₂⟩
      exact ⟨.oplusL h₁ h₂⟩
  | lolliR _ ih =>
    intro Γ hΩ
    rcases ih (by rw [hΩ, Multiset.cons_swap]) with ⟨h⟩
    exact ⟨.lolliR h⟩
  | lolliL d₁ d₂ ih₁ ih₂ =>
    intro Γ hΩ
    rcases multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, hu, rfl⟩
    · cases h
    · rcases multiset_cons_eq_add_cases hu.symm with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
      · rcases ih₁ rfl with ⟨h₁⟩; exact ⟨.lolliL h₁ d₂⟩
      · rcases ih₂ (Multiset.cons_swap _ .one v) with ⟨h₂⟩; exact ⟨.lolliL d₁ h₂⟩

/-- Cut-free inversion for `1` on the left: if `1, Γ ⊢ C` in `IMALL⁻`, then `Γ ⊢ C` in `IMALL⁻`. -/
theorem inv_oneL {Γ : Multiset (IMALLFormula P)} {C : IMALLFormula P}
    (h : IMALLProves false (.one ::ₘ Γ) C) : IMALLProves false Γ C := by
  rcases h with ⟨d⟩
  exact inv_oneL_aux d rfl

/-- Pack a list of formulas on the left into `listTensor l` in `IMALL` or `IMALL⁻`. -/
theorem listTensorL {allowCut : Bool} :
    ∀ (l : List (IMALLFormula P)) {Γ : Multiset (IMALLFormula P)} {C : IMALLFormula P},
      IMALLProves allowCut (Multiset.ofList l + Γ) C →
      IMALLProves allowCut (IMALLFormula.listTensor l ::ₘ Γ) C
  | [], _, _, ⟨d⟩ => ⟨.oneL (by simpa using d)⟩
  | A :: l, Γ, C, h => by
    have h' : IMALLProves allowCut (Multiset.ofList l + (A ::ₘ Γ)) C := by
      have heq : Multiset.ofList l + (A ::ₘ Γ) = Multiset.ofList (A :: l) + Γ := by
        rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_coe]
      exact heq ▸ h
    rcases listTensorL l h' with ⟨d''⟩
    exact ⟨.tensorL (Multiset.cons_swap A (IMALLFormula.listTensor l) Γ ▸ d'')⟩

/-- Unpack `listTensor l` on the left in cut-free `IMALL⁻`. -/
theorem inv_listTensorL :
    ∀ (l : List (IMALLFormula P)) {Γ : Multiset (IMALLFormula P)} {C : IMALLFormula P},
      IMALLProves false (IMALLFormula.listTensor l ::ₘ Γ) C →
      IMALLProves false (Multiset.ofList l + Γ) C
  | [], Γ, C, h => by
    simpa using inv_oneL h
  | A :: l, Γ, C, h => by
    have h₁ : IMALLProves false (IMALLFormula.listTensor l ::ₘ A ::ₘ Γ) C :=
      Multiset.cons_swap A (IMALLFormula.listTensor l) Γ ▸ inv_tensorL h
    have h₂ := inv_listTensorL l h₁
    have heq : Multiset.ofList l + (A ::ₘ Γ) = Multiset.ofList (A :: l) + Γ := by
      rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_coe]
    exact heq ▸ h₂

end IMALLProves

/-! ### Intuitionistic phase models and soundness for IMALL -/

/-- An intuitionistic phase model `(M, D_M, V)` for `IMALL` consists of an intuitionistic phase
space on a commutative monoid `M` together with a valuation `val : P → Set M` landing in
`closedSets`. -/
structure IMALLPhaseModel (P : Type*) (M : Type*) [CommMonoid M] where
  /-- The underlying intuitionistic phase space `(M, D_M)`. -/
  space : IntuitionisticPhaseSpace M
  /-- Valuation assigning a closed set to each propositional variable. -/
  val : P → Set M
  /-- Every variable valuation is closed. -/
  val_mem : ∀ p : P, val p ∈ space.closedSets

namespace IMALLPhaseModel

section Interp

variable {P M : Type*} [CommMonoid M]

/-- Phase-semantic interpretation `⟦A⟧^V` of an `IMALL` formula in `ℳ`. -/
def interp (ℳ : IMALLPhaseModel P M) : IMALLFormula P → Set M
  | .prop p => ℳ.val p
  | .one => ℳ.space.closure {1}
  | .top => Set.univ
  | .zero => ℳ.space.closure ∅
  | .tensor A B => ℳ.space.closure (interp ℳ A * interp ℳ B)
  | .with_ A B => interp ℳ A ∩ interp ℳ B
  | .oplus A B => ℳ.space.closure (interp ℳ A ∪ interp ℳ B)
  | .lolli A B => setLolli (interp ℳ A) (interp ℳ B)

/-- `interp` on propositional variables. -/
@[simp, grind =] theorem interp_prop (ℳ : IMALLPhaseModel P M) (p : P) :
    ℳ.interp (.prop p) = ℳ.val p := rfl
/-- `interp` on `1`. -/
@[simp, grind =] theorem interp_one (ℳ : IMALLPhaseModel P M) :
    ℳ.interp .one = ℳ.space.closure {1} := rfl
/-- `interp` on `⊤`. -/
@[simp, grind =] theorem interp_top (ℳ : IMALLPhaseModel P M) :
    ℳ.interp .top = Set.univ := rfl
/-- `interp` on `0`. -/
@[simp, grind =] theorem interp_zero (ℳ : IMALLPhaseModel P M) :
    ℳ.interp .zero = ℳ.space.closure ∅ := rfl
/-- `interp` on `⊗`. -/
@[simp, grind =] theorem interp_tensor (ℳ : IMALLPhaseModel P M) (A B : IMALLFormula P) :
    ℳ.interp (.tensor A B) = ℳ.space.closure (ℳ.interp A * ℳ.interp B) := rfl
/-- `interp` on `&`. -/
@[simp, grind =] theorem interp_with (ℳ : IMALLPhaseModel P M) (A B : IMALLFormula P) :
    ℳ.interp (.with_ A B) = ℳ.interp A ∩ ℳ.interp B := rfl
/-- `interp` on `⊕`. -/
@[simp, grind =] theorem interp_oplus (ℳ : IMALLPhaseModel P M) (A B : IMALLFormula P) :
    ℳ.interp (.oplus A B) = ℳ.space.closure (ℳ.interp A ∪ ℳ.interp B) := rfl
/-- `interp` on `⊸`. -/
@[simp, grind =] theorem interp_lolli (ℳ : IMALLPhaseModel P M) (A B : IMALLFormula P) :
    ℳ.interp (.lolli A B) = setLolli (ℳ.interp A) (ℳ.interp B) := rfl

/-- Proposition 2.5: the interpretation of every `IMALL` formula is a closed set. -/
theorem interp_mem_closedSets (ℳ : IMALLPhaseModel P M) :
    ∀ A : IMALLFormula P, ℳ.interp A ∈ ℳ.space.closedSets
  | .prop p => ℳ.val_mem p
  | .one => ℳ.space.closure_mem _
  | .top => ℳ.space.univ_mem
  | .zero => ℳ.space.closure_mem _
  | .tensor _ _ => ℳ.space.closure_mem _
  | .with_ A B => ℳ.space.inter_mem (interp_mem_closedSets ℳ A) (interp_mem_closedSets ℳ B)
  | .oplus _ _ => ℳ.space.closure_mem _
  | .lolli A B => ℳ.space.setLolli_mem (ℳ.interp A) (interp_mem_closedSets ℳ B)

/-- Pointwise product of interpretations of a finite multiset `Γ` of formulas, with empty
product `{1}`. -/
def interpCtx (ℳ : IMALLPhaseModel P M) (Γ : Multiset (IMALLFormula P)) : Set M :=
  (Γ.map ℳ.interp).prod

/-- `interpCtx` on the empty multiset is `{1}`. -/
@[simp, grind =]
theorem interpCtx_zero (ℳ : IMALLPhaseModel P M) : ℳ.interpCtx 0 = ({1} : Set M) := by
  simp only [interpCtx, Multiset.map_zero, Multiset.prod_zero]
  rfl

/-- `interpCtx` on a cons multiset `A ::ₘ Γ`. -/
@[simp, grind =]
theorem interpCtx_cons (ℳ : IMALLPhaseModel P M) (A : IMALLFormula P)
    (Γ : Multiset (IMALLFormula P)) :
    ℳ.interpCtx (A ::ₘ Γ) = ℳ.interp A * ℳ.interpCtx Γ := by
  simp [interpCtx]

/-- `interpCtx` on a sum of multisets `Γ + Δ`. -/
@[simp, grind =]
theorem interpCtx_add (ℳ : IMALLPhaseModel P M) (Γ Δ : Multiset (IMALLFormula P)) :
    ℳ.interpCtx (Γ + Δ) = ℳ.interpCtx Γ * ℳ.interpCtx Δ := by
  simp [interpCtx]

/-- `interpCtx` on a singleton multiset `{A}`. -/
@[simp, grind =]
theorem interpCtx_singleton (ℳ : IMALLPhaseModel P M) (A : IMALLFormula P) :
    ℳ.interpCtx {A} = ℳ.interp A := by
  simp [interpCtx]

/-- A formula `A` is true in an intuitionistic phase model `ℳ` if `1 ∈ ℳ.interp A`. -/
def IsTrue (ℳ : IMALLPhaseModel P M) (A : IMALLFormula P) : Prop :=
  (1 : M) ∈ ℳ.interp A

/-- Definitional characterization of `IMALLPhaseModel.IsTrue`. -/
@[simp, grind =]
theorem isTrue_iff (ℳ : IMALLPhaseModel P M) (A : IMALLFormula P) :
    ℳ.IsTrue A ↔ (1 : M) ∈ ℳ.interp A := Iff.rfl

end Interp

end IMALLPhaseModel

/-- Proposition 2.6 (`SoundnessForIMALL`): if `Γ ⊢ C` is provable in `IMALL`, then
`ℳ.interpCtx Γ ⊆ ℳ.interp C` in every intuitionistic phase model `ℳ`. -/
theorem IMALLProves.soundness {P M : Type*} [CommMonoid M] {allowCut : Bool}
    {Γ : Multiset (IMALLFormula P)} {C : IMALLFormula P}
    (h : IMALLProves allowCut Γ C) (ℳ : IMALLPhaseModel P M) :
    ℳ.interpCtx Γ ⊆ ℳ.interp C := by
  rcases h with ⟨d⟩
  induction d with
  | id A => simp
  | cut _ _ _ ih₁ ih₂ =>
    rw [IMALLPhaseModel.interpCtx_add]
    exact (Set.mul_subset_mul ih₁ Set.Subset.rfl).trans (by simpa using ih₂)
  | oneR =>
    simp only [IMALLPhaseModel.interpCtx_zero, IMALLPhaseModel.interp_one]
    exact ℳ.space.subset_closure ({1} : Set M)
  | @oneL Γ₁ C₁ _ ih =>
    rw [IMALLPhaseModel.interpCtx_cons, IMALLPhaseModel.interp_one]
    have h₁ : ({1} : Set M) * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁ := by simpa using ih
    exact (ℳ.space.closure_mul_subset {1} (ℳ.interpCtx Γ₁)).trans
      (ℳ.space.closure_minimal h₁ (ℳ.interp_mem_closedSets C₁))
  | topR _ => simp
  | zeroL Γ₁ C₁ =>
    rw [IMALLPhaseModel.interpCtx_cons, IMALLPhaseModel.interp_zero]
    have h₁ : (∅ : Set M) * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁ := by simp
    exact (ℳ.space.closure_mul_subset ∅ (ℳ.interpCtx Γ₁)).trans
      (ℳ.space.closure_minimal h₁ (ℳ.interp_mem_closedSets C₁))
  | tensorR _ _ ih₁ ih₂ =>
    rw [IMALLPhaseModel.interpCtx_add, IMALLPhaseModel.interp_tensor]
    exact (Set.mul_subset_mul ih₁ ih₂).trans (ℳ.space.subset_closure _)
  | @tensorL Γ₁ A₁ B₁ C₁ _ ih =>
    rw [IMALLPhaseModel.interpCtx_cons, IMALLPhaseModel.interp_tensor]
    have h₁ : (ℳ.interp A₁ * ℳ.interp B₁) * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁ := by
      simpa [mul_assoc] using ih
    exact (ℳ.space.closure_mul_subset (ℳ.interp A₁ * ℳ.interp B₁) (ℳ.interpCtx Γ₁)).trans
      (ℳ.space.closure_minimal h₁ (ℳ.interp_mem_closedSets C₁))
  | withR _ _ ih₁ ih₂ =>
    exact Set.subset_inter ih₁ ih₂
  | withL₁ _ ih =>
    rw [IMALLPhaseModel.interpCtx_cons, IMALLPhaseModel.interp_with]
    exact (Set.mul_subset_mul Set.inter_subset_left Set.Subset.rfl).trans (by simpa using ih)
  | withL₂ _ ih =>
    rw [IMALLPhaseModel.interpCtx_cons, IMALLPhaseModel.interp_with]
    exact (Set.mul_subset_mul Set.inter_subset_right Set.Subset.rfl).trans (by simpa using ih)
  | oplusR₁ _ ih =>
    rw [IMALLPhaseModel.interp_oplus]
    exact ih.trans (Set.subset_union_left.trans (ℳ.space.subset_closure _))
  | oplusR₂ _ ih =>
    rw [IMALLPhaseModel.interp_oplus]
    exact ih.trans (Set.subset_union_right.trans (ℳ.space.subset_closure _))
  | @oplusL Γ₁ A₁ B₁ C₁ _ _ ih₁ ih₂ =>
    rw [IMALLPhaseModel.interpCtx_cons, IMALLPhaseModel.interp_oplus]
    have h₁ : (ℳ.interp A₁ ∪ ℳ.interp B₁) * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁ := by
      intro z hz
      rcases Set.mem_mul.mp hz with ⟨x, hx | hx, y, hy, rfl⟩
      · exact (IMALLPhaseModel.interpCtx_cons ℳ A₁ Γ₁ ▸ ih₁) (Set.mul_mem_mul hx hy)
      · exact (IMALLPhaseModel.interpCtx_cons ℳ B₁ Γ₁ ▸ ih₂) (Set.mul_mem_mul hx hy)
    exact (ℳ.space.closure_mul_subset (ℳ.interp A₁ ∪ ℳ.interp B₁) (ℳ.interpCtx Γ₁)).trans
      (ℳ.space.closure_minimal h₁ (ℳ.interp_mem_closedSets C₁))
  | lolliR _ ih =>
    rw [IMALLPhaseModel.interp_lolli, ← mul_subset_iff_subset_setLolli]
    simpa using ih
  | @lolliL Γ₁ Δ₁ A₁ B₁ C₁ _ _ ih₁ ih₂ =>
    rw [IMALLPhaseModel.interpCtx_cons, IMALLPhaseModel.interpCtx_add,
      IMALLPhaseModel.interp_lolli]
    intro z hz
    rcases Set.mem_mul.mp hz with ⟨f, hf, xy, hxy, rfl⟩
    rcases Set.mem_mul.mp hxy with ⟨x, hx, y, hy, rfl⟩
    have hfx : x * f ∈ ℳ.interp B₁ := hf x (ih₁ hx)
    have hmul : (x * f) * y ∈ ℳ.interp B₁ * ℳ.interpCtx Δ₁ := Set.mul_mem_mul hfx hy
    have hres : (x * f) * y ∈ ℳ.interp C₁ :=
      (IMALLPhaseModel.interpCtx_cons ℳ B₁ Δ₁ ▸ ih₂) hmul
    simpa [mul_assoc, mul_comm, mul_left_comm] using hres

/-- Corollary of Proposition 2.6: if `⊢ A` is provable in `IMALL`, then `A` is true in every
intuitionistic phase model. -/
theorem IMALLProves.soundness_empty {P M : Type*} [CommMonoid M] {allowCut : Bool}
    {A : IMALLFormula P} (h : IMALLProves allowCut 0 A) (ℳ : IMALLPhaseModel P M) :
    ℳ.IsTrue A := by
  have hsub := h.soundness ℳ
  exact hsub (by simp)

/-! ### Syntactic intuitionistic phase model and cut-free completeness for IMALL -/

/-- The commutative monoid of finite multisets of `IMALL` formulas under multiset union (viewed
multiplicatively via `Multiplicative`). -/
abbrev IMALLCtxMonoid (P : Type*) := Multiplicative (Multiset (IMALLFormula P))

/-- The set `Pr_cf(C)` of finite multisets `Γ` such that `Γ ⊢ C` is provable in `IMALL⁻`, viewed
as a subset of `IMALLCtxMonoid P`. -/
def imallPrCf {P : Type*} (C : IMALLFormula P) : Set (IMALLCtxMonoid P) :=
  {Γ | IMALLProves false (Multiplicative.toAdd Γ) C}

/-- Membership characterization for `imallPrCf`. -/
@[simp, grind =]
theorem mem_imallPrCf {P : Type*} {C : IMALLFormula P} {Γ : IMALLCtxMonoid P} :
    Γ ∈ imallPrCf C ↔ IMALLProves false (Multiplicative.toAdd Γ) C := Iff.rfl

/-- Singleton linear implication on `imallPrCf` is represented by `listTensor` implication. -/
theorem imall_setLolli_singleton_prCf {P : Type*} (Γ : IMALLCtxMonoid P)
    (C : IMALLFormula P) :
    ∃ S : Set (IMALLFormula P),
      setLolli {Γ} (imallPrCf C) = ⋂ F ∈ S, imallPrCf F := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Multiplicative.toAdd Γ)
  have hΓ : Multiplicative.toAdd Γ = Multiset.ofList l := hl.symm
  refine ⟨{.lolli (IMALLFormula.listTensor l) C}, ?_⟩
  ext Δ
  simp only [mem_setLolli, Set.mem_singleton_iff, forall_eq, mem_imallPrCf,
    Set.mem_iInter, toAdd_mul, hΓ]
  constructor
  · intro h
    rcases IMALLProves.listTensorL l h with ⟨d⟩
    exact ⟨.lolliR d⟩
  · intro h
    exact IMALLProves.inv_listTensorL l (IMALLProves.inv_lolliR h)

/-- Definition 2.7: the syntactic intuitionistic phase space for `IMALL`, generated by the sets
`imallPrCf C` (`C : IMALLFormula P`). -/
def imallSyntacticSpace (P : Type*) : IntuitionisticPhaseSpace (IMALLCtxMonoid P) :=
  IntuitionisticPhaseSpace.ofGenerator imallPrCf imall_setLolli_singleton_prCf

/-- Membership in `closedSets` of `imallSyntacticSpace P`. -/
theorem mem_closedSets_imallSyntacticSpace {P : Type*} {X : Set (IMALLCtxMonoid P)} :
    X ∈ (imallSyntacticSpace P).closedSets ↔ ∃ F : Set (IMALLFormula P), X = ⋂ C ∈ F, imallPrCf C :=
  Iff.rfl

/-- Every `imallPrCf C` is closed in `imallSyntacticSpace P`. -/
theorem imallPrCf_mem_closedSets {P : Type*} (C : IMALLFormula P) :
    imallPrCf C ∈ (imallSyntacticSpace P).closedSets :=
  IntuitionisticPhaseSpace.mem_closedSets_ofGenerator_base imallPrCf
    imall_setLolli_singleton_prCf C

/-- Definition 2.7: the syntactic intuitionistic phase model for `IMALL`. -/
def imallSyntacticModel (P : Type*) : IMALLPhaseModel P (IMALLCtxMonoid P) where
  space := imallSyntacticSpace P
  val p := imallPrCf (.prop p)
  val_mem p := imallPrCf_mem_closedSets (.prop p)

/-- Proposition 2.8 (`OkadaIMALL`): in the syntactic intuitionistic phase model, every formula `A`
satisfies `[A] ∈ ⟦A⟧^V ⊆ Pr_cf(A)`. -/
theorem imallSyntacticModel_singleton_mem_and_subset {P : Type*} :
    ∀ A : IMALLFormula P,
      Multiplicative.ofAdd ({A} : Multiset (IMALLFormula P)) ∈ (imallSyntacticModel P).interp A ∧
      (imallSyntacticModel P).interp A ⊆ imallPrCf A
  | .prop p =>
    ⟨⟨.id (.prop p)⟩, Set.Subset.rfl⟩
  | .one => by
    constructor
    · rw [IMALLPhaseModel.interp_one, IntuitionisticPhaseSpace.mem_closure_iff]
      intro Y hY h1
      rcases mem_closedSets_imallSyntacticSpace.mp hY with ⟨F, rfl⟩
      simp only [Set.mem_iInter]
      intro C hC
      have h0 : (1 : IMALLCtxMonoid P) ∈ ⋂ C ∈ F, imallPrCf C := h1 (Set.mem_singleton 1)
      simp only [Set.mem_iInter] at h0
      rcases h0 C hC with ⟨d⟩
      exact ⟨IMALLDeriv.oneL d⟩
    · rw [IMALLPhaseModel.interp_one]
      refine (imallSyntacticSpace P).closure_minimal ?_ (imallPrCf_mem_closedSets .one)
      intro Γ hΓ
      rcases Set.mem_singleton_iff.mp hΓ with rfl
      exact ⟨IMALLDeriv.oneR⟩
  | .top => ⟨trivial, fun _ _ ↦ ⟨IMALLDeriv.topR _⟩⟩
  | .zero => by
    constructor
    · rw [IMALLPhaseModel.interp_zero, IntuitionisticPhaseSpace.mem_closure_iff]
      intro Y hY _
      rcases mem_closedSets_imallSyntacticSpace.mp hY with ⟨F, rfl⟩
      simp only [Set.mem_iInter]
      exact fun C _ ↦ ⟨IMALLDeriv.zeroL 0 C⟩
    · rw [IMALLPhaseModel.interp_zero]
      exact (imallSyntacticSpace P).closure_minimal (Set.empty_subset _)
        (imallPrCf_mem_closedSets .zero)
  | .tensor A B => by
    obtain ⟨hA₁, hA₂⟩ := imallSyntacticModel_singleton_mem_and_subset A
    obtain ⟨hB₁, hB₂⟩ := imallSyntacticModel_singleton_mem_and_subset B
    constructor
    · rw [IMALLPhaseModel.interp_tensor, IntuitionisticPhaseSpace.mem_closure_iff]
      intro Y hY hAB
      rcases mem_closedSets_imallSyntacticSpace.mp hY with ⟨F, rfl⟩
      simp only [Set.mem_iInter]
      intro C hC
      have hpair : Multiplicative.ofAdd ({A} : Multiset (IMALLFormula P)) *
          Multiplicative.ofAdd ({B} : Multiset (IMALLFormula P)) ∈ ⋂ C ∈ F, imallPrCf C :=
        hAB (Set.mul_mem_mul hA₁ hB₁)
      simp only [Set.mem_iInter] at hpair
      rcases hpair C hC with ⟨d⟩
      have d' : IMALLDeriv false (A ::ₘ B ::ₘ 0) C := by simpa using d
      exact ⟨IMALLDeriv.tensorL d'⟩
    · rw [IMALLPhaseModel.interp_tensor]
      refine (imallSyntacticSpace P).closure_minimal ?_ (imallPrCf_mem_closedSets (.tensor A B))
      intro Ω hΩ
      rcases Set.mem_mul.mp hΩ with ⟨Γ, hΓ, Δ, hΔ, rfl⟩
      rcases hA₂ hΓ with ⟨d₁⟩
      rcases hB₂ hΔ with ⟨d₂⟩
      exact ⟨IMALLDeriv.tensorR d₁ d₂⟩
  | .with_ A B => by
    obtain ⟨hA₁, hA₂⟩ := imallSyntacticModel_singleton_mem_and_subset A
    obtain ⟨hB₁, hB₂⟩ := imallSyntacticModel_singleton_mem_and_subset B
    constructor
    · refine ⟨?_, ?_⟩
      · have hcl := (imallSyntacticModel P).interp_mem_closedSets A
        rcases mem_closedSets_imallSyntacticSpace.mp hcl with ⟨F, hF⟩
        rw [hF] at hA₁ ⊢
        simp only [Set.mem_iInter] at hA₁ ⊢
        intro C hC
        rcases hA₁ C hC with ⟨d⟩
        have d' : IMALLDeriv false (A ::ₘ 0) C := by simpa using d
        exact ⟨IMALLDeriv.withL₁ d'⟩
      · have hcl := (imallSyntacticModel P).interp_mem_closedSets B
        rcases mem_closedSets_imallSyntacticSpace.mp hcl with ⟨F, hF⟩
        rw [hF] at hB₁ ⊢
        simp only [Set.mem_iInter] at hB₁ ⊢
        intro C hC
        rcases hB₁ C hC with ⟨d⟩
        have d' : IMALLDeriv false (B ::ₘ 0) C := by simpa using d
        exact ⟨IMALLDeriv.withL₂ d'⟩
    · intro Γ ⟨hΓA, hΓB⟩
      rcases hA₂ hΓA with ⟨d₁⟩
      rcases hB₂ hΓB with ⟨d₂⟩
      exact ⟨IMALLDeriv.withR d₁ d₂⟩
  | .oplus A B => by
    obtain ⟨hA₁, hA₂⟩ := imallSyntacticModel_singleton_mem_and_subset A
    obtain ⟨hB₁, hB₂⟩ := imallSyntacticModel_singleton_mem_and_subset B
    constructor
    · rw [IMALLPhaseModel.interp_oplus, IntuitionisticPhaseSpace.mem_closure_iff]
      intro Y hY hAB
      rcases mem_closedSets_imallSyntacticSpace.mp hY with ⟨F, rfl⟩
      simp only [Set.mem_iInter]
      intro C hC
      have h1 := hAB (Or.inl hA₁)
      have h2 := hAB (Or.inr hB₁)
      simp only [Set.mem_iInter] at h1 h2
      rcases h1 C hC with ⟨d₁⟩
      rcases h2 C hC with ⟨d₂⟩
      have d₁' : IMALLDeriv false (A ::ₘ 0) C := by simpa using d₁
      have d₂' : IMALLDeriv false (B ::ₘ 0) C := by simpa using d₂
      exact ⟨IMALLDeriv.oplusL d₁' d₂'⟩
    · rw [IMALLPhaseModel.interp_oplus]
      refine (imallSyntacticSpace P).closure_minimal ?_ (imallPrCf_mem_closedSets (.oplus A B))
      intro Γ hΓ
      rcases hΓ with hΓA | hΓB
      · rcases hA₂ hΓA with ⟨d⟩
        exact ⟨IMALLDeriv.oplusR₁ d⟩
      · rcases hB₂ hΓB with ⟨d⟩
        exact ⟨IMALLDeriv.oplusR₂ d⟩
  | .lolli A B => by
    obtain ⟨hA₁, hA₂⟩ := imallSyntacticModel_singleton_mem_and_subset A
    obtain ⟨hB₁, hB₂⟩ := imallSyntacticModel_singleton_mem_and_subset B
    constructor
    · intro Γ hΓ
      have hcl := (imallSyntacticModel P).interp_mem_closedSets B
      rcases mem_closedSets_imallSyntacticSpace.mp hcl with ⟨F, hF⟩
      rw [hF] at hB₁ ⊢
      simp only [Set.mem_iInter] at hB₁ ⊢
      intro C hC
      rcases hA₂ hΓ with ⟨d₁⟩
      rcases hB₁ C hC with ⟨d₂⟩
      have d₂' : IMALLDeriv false (B ::ₘ 0) C := by simpa using d₂
      have d := IMALLDeriv.lolliL d₁ d₂'
      have heq : (IMALLFormula.lolli A B ::ₘ (Multiplicative.toAdd Γ + 0)) =
          Multiplicative.toAdd (Γ * Multiplicative.ofAdd {IMALLFormula.lolli A B}) := by
        simp [add_comm]
      exact ⟨heq ▸ d⟩
    · intro Δ hΔ
      have hBmem : Multiplicative.ofAdd ({A} : Multiset (IMALLFormula P)) * Δ ∈
          (imallSyntacticModel P).interp B := hΔ _ hA₁
      rcases hB₂ hBmem with ⟨d⟩
      have d' : IMALLDeriv false (A ::ₘ Multiplicative.toAdd Δ) B := by simpa using d
      exact ⟨IMALLDeriv.lolliR d'⟩

section Completeness

universe u

/-- Proposition 2.9 (`CutFreeCompletenessForIMALL`): if a formula `A` is true in every
intuitionistic phase model, then `⊢ A` is provable in cut-free `IMALL⁻`. -/
theorem imall_cutFree_completeness {P : Type u} {A : IMALLFormula P}
    (hvalid : ∀ (M : Type u) [CommMonoid M] (ℳ : IMALLPhaseModel P M), ℳ.IsTrue A) :
    IMALLProves false 0 A := by
  have htrue : (imallSyntacticModel P).IsTrue A :=
    hvalid (IMALLCtxMonoid P) (imallSyntacticModel P)
  exact (imallSyntacticModel_singleton_mem_and_subset A).2 htrue

/-- Proposition 2.10: cut-elimination for `IMALL` on empty-antecedent sequents `⊢ A`. -/
theorem imall_cut_elimination_empty {P : Type u} {A : IMALLFormula P}
    (h : IMALLProves true 0 A) : IMALLProves false 0 A :=
  imall_cutFree_completeness fun _ _ ℳ ↦ h.soundness_empty ℳ

/-- Corollary 2.11: cut-elimination for `IMALL` on arbitrary sequents `Γ ⊢ C`. -/
theorem imall_cut_elimination {P : Type u} {Γ : Multiset (IMALLFormula P)} {C : IMALLFormula P}
    (h : IMALLProves true Γ C) : IMALLProves false Γ C := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep Γ
  have hΓ : Γ = Multiset.ofList l := hl.symm
  rw [hΓ] at h ⊢
  have hpack : IMALLProves true (IMALLFormula.listTensor l ::ₘ 0) C :=
    IMALLProves.listTensorL l (by simpa using h)
  rcases hpack with ⟨d⟩
  have hcf := imall_cut_elimination_empty ⟨.lolliR d⟩
  simpa using IMALLProves.inv_listTensorL l (IMALLProves.inv_lolliR hcf)

end Completeness

end Papers.arxiv_2607_20187
