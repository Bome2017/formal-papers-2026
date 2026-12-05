module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jun Suzuki, Charles Grellois, Katsuhiko Sano, "Phase Semantic Cut-elimination for Intuitionistic
Linear Logic with Fixed Points", arXiv:2607.20187 (v1), https://arxiv.org/abs/2607.20187,
EPTCS 449, 2026, pp. 221-238, DOI: 10.4204/EPTCS.449.14. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Multiset.AddSub
public import Papers.arxiv_2607_20187.Syntax

/-!
# Sequent Calculus, Inversion, and Functoriality for `μIMALL`

This module formalizes Subsections 3.2 and 3.3 of Suzuki, Grellois, and Sano (2026):
- The two-sided multiset sequent calculus `MuIMALLDeriv` and provability predicate
  `MuIMALLProves` for `μIMALL` (`allowCut = true`) and cut-free `μIMALL⁻` (`allowCut = false`),
  extending `IMALL` with least and greatest fixpoint rules `(⊢μ)`, `(μ⊢)`, `(⊢ν)`, `(ν⊢)`.
- Cut-free inversion for `⊸` on the right and `⊗` on the left (Lemma 3.3, `\label{inversion}`),
  as well as `1` on the left and `listTensor`.
- Admissibility of the functoriality rule `(func)` in both `μIMALL` and `μIMALL⁻` (Lemma 3.4,
  `\label{Functoriality}`), proved via simultaneous positive and negative parallel and `n`-tuple
  substitutions on formulas of arbitrary complexity (including nested `μ` and `ν` binders).

## Main declarations

- `Papers.arxiv_2607_20187.MuIMALLDeriv`, `Papers.arxiv_2607_20187.MuIMALLProves`: sequent
  derivations and provability for `μIMALL` (`allowCut = true`) and cut-free `μIMALL⁻`
  (`allowCut = false`).
- `Papers.arxiv_2607_20187.MuIMALLProves.inv_lolliR`,
  `Papers.arxiv_2607_20187.MuIMALLProves.inv_tensorL`: Lemma 3.3 (cut-free inversion in
  `μIMALL⁻`).
- `Papers.arxiv_2607_20187.MuIMALLProves.functoriality_psubst`: general simultaneous
  positive/negative parallel-substitution functoriality in both `μIMALL` and `μIMALL⁻`.
- `Papers.arxiv_2607_20187.MuIMALLProves.functoriality_tuple`: simultaneous `n`-tuple
  functoriality `A(F⃗, G⃗ / x⃗, y⃗) ⊢ A(F⃗, G⃗ / y⃗, x⃗)` from the proof of Lemma 3.4.
- `Papers.arxiv_2607_20187.MuIMALLProves.functoriality`: Lemma 3.4 (`F ⊢ G` and `x` positive in
  `A` imply `A(F/x) ⊢ A(G/x)`).

## Source correspondence

Corresponds to `example.tex` (`arXiv:2607.20187v1`),
Subsections 3.2–3.3:

- Subsection 3.2 (`\label{subsec:SequentCalculus}`): `Papers.arxiv_2607_20187.MuIMALLDeriv`,
  `Papers.arxiv_2607_20187.MuIMALLProves`.
- Lemma 3.3 (`\label{inversion}`): `Papers.arxiv_2607_20187.MuIMALLProves.inv_lolliR`,
  `Papers.arxiv_2607_20187.MuIMALLProves.inv_tensorL`.
- Subsection 3.3 (`\label{subsec:Functoriality}`), Lemma 3.4 (`\label{Functoriality}`):
  `Papers.arxiv_2607_20187.MuIMALLProves.functoriality_psubst`,
  `Papers.arxiv_2607_20187.MuIMALLProves.functoriality_tuple`,
  `Papers.arxiv_2607_20187.MuIMALLProves.functoriality`.
-/

@[expose] public section

namespace Papers.arxiv_2607_20187

/-! ### Sequent calculus for `μIMALL` and `μIMALL⁻` -/

/-- Sequent calculus derivations for `μIMALL` (`allowCut = true`) and cut-free `μIMALL⁻`
(`allowCut = false`), over variable type `V` and atom type `A`. -/
inductive MuIMALLDeriv {V A : Type*} [DecidableEq V] (allowCut : Bool) :
    Multiset (MuIMALLFormula V A) → MuIMALLFormula V A → Type _
  | id (F : MuIMALLFormula V A) : MuIMALLDeriv allowCut {F} F
  | cut {Γ Δ : Multiset (MuIMALLFormula V A)} {F G : MuIMALLFormula V A}
      (hcut : allowCut = true) :
      MuIMALLDeriv allowCut Γ F → MuIMALLDeriv allowCut (F ::ₘ Δ) G →
      MuIMALLDeriv allowCut (Γ + Δ) G
  | oneR : MuIMALLDeriv allowCut 0 .one
  | oneL {Γ : Multiset (MuIMALLFormula V A)} {C : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut Γ C → MuIMALLDeriv allowCut (.one ::ₘ Γ) C
  | topR (Γ : Multiset (MuIMALLFormula V A)) : MuIMALLDeriv allowCut Γ .top
  | zeroL (Γ : Multiset (MuIMALLFormula V A)) (C : MuIMALLFormula V A) :
      MuIMALLDeriv allowCut (.zero ::ₘ Γ) C
  | tensorR {Γ Δ : Multiset (MuIMALLFormula V A)} {F G : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut Γ F → MuIMALLDeriv allowCut Δ G →
      MuIMALLDeriv allowCut (Γ + Δ) (F.tensor G)
  | tensorL {Γ : Multiset (MuIMALLFormula V A)} {F G C : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut (F ::ₘ G ::ₘ Γ) C →
      MuIMALLDeriv allowCut (F.tensor G ::ₘ Γ) C
  | withR {Γ : Multiset (MuIMALLFormula V A)} {F G : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut Γ F → MuIMALLDeriv allowCut Γ G →
      MuIMALLDeriv allowCut Γ (F.with_ G)
  | withL₁ {Γ : Multiset (MuIMALLFormula V A)} {F G C : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut (F ::ₘ Γ) C → MuIMALLDeriv allowCut (F.with_ G ::ₘ Γ) C
  | withL₂ {Γ : Multiset (MuIMALLFormula V A)} {F G C : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut (G ::ₘ Γ) C → MuIMALLDeriv allowCut (F.with_ G ::ₘ Γ) C
  | oplusR₁ {Γ : Multiset (MuIMALLFormula V A)} {F G : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut Γ F → MuIMALLDeriv allowCut Γ (F.oplus G)
  | oplusR₂ {Γ : Multiset (MuIMALLFormula V A)} {F G : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut Γ G → MuIMALLDeriv allowCut Γ (F.oplus G)
  | oplusL {Γ : Multiset (MuIMALLFormula V A)} {F G C : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut (F ::ₘ Γ) C → MuIMALLDeriv allowCut (G ::ₘ Γ) C →
      MuIMALLDeriv allowCut (F.oplus G ::ₘ Γ) C
  | lolliR {Γ : Multiset (MuIMALLFormula V A)} {F G : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut (F ::ₘ Γ) G → MuIMALLDeriv allowCut Γ (F.lolli G)
  | lolliL {Γ Δ : Multiset (MuIMALLFormula V A)} {F G C : MuIMALLFormula V A} :
      MuIMALLDeriv allowCut Γ F → MuIMALLDeriv allowCut (G ::ₘ Δ) C →
      MuIMALLDeriv allowCut (F.lolli G ::ₘ (Γ + Δ)) C
  | muR {Γ : Multiset (MuIMALLFormula V A)} {x : V} {F : MuIMALLFormula V A}
      (hpos : F.IsPosVar x) :
      MuIMALLDeriv allowCut Γ (F.subst x (.mu x F hpos)) →
      MuIMALLDeriv allowCut Γ (.mu x F hpos)
  | muL {Γ : Multiset (MuIMALLFormula V A)} {x : V} {F S C : MuIMALLFormula V A}
      (hpos : F.IsPosVar x) :
      MuIMALLDeriv allowCut {F.subst x S} S →
      MuIMALLDeriv allowCut (S ::ₘ Γ) C →
      MuIMALLDeriv allowCut (.mu x F hpos ::ₘ Γ) C
  | nuR {Γ : Multiset (MuIMALLFormula V A)} {x : V} {F S : MuIMALLFormula V A}
      (hpos : F.IsPosVar x) :
      MuIMALLDeriv allowCut Γ S →
      MuIMALLDeriv allowCut {S} (F.subst x S) →
      MuIMALLDeriv allowCut Γ (.nu x F hpos)
  | nuL {Γ : Multiset (MuIMALLFormula V A)} {x : V} {F C : MuIMALLFormula V A}
      (hpos : F.IsPosVar x) :
      MuIMALLDeriv allowCut (F.subst x (.nu x F hpos) ::ₘ Γ) C →
      MuIMALLDeriv allowCut (.nu x F hpos ::ₘ Γ) C

/-- Provability of a sequent `Γ ⊢ C` in `μIMALL` (`allowCut = true`) or `μIMALL⁻`
(`allowCut = false`). -/
def MuIMALLProves {V A : Type*} [DecidableEq V] (allowCut : Bool)
    (Γ : Multiset (MuIMALLFormula V A)) (C : MuIMALLFormula V A) : Prop :=
  Nonempty (MuIMALLDeriv allowCut Γ C)

/-- Definitional characterization of `MuIMALLProves`. -/
theorem muIMALLProves_iff {V A : Type*} [DecidableEq V] {allowCut : Bool}
    {Γ : Multiset (MuIMALLFormula V A)} {C : MuIMALLFormula V A} :
    MuIMALLProves allowCut Γ C ↔ Nonempty (MuIMALLDeriv allowCut Γ C) := Iff.rfl

private theorem mu_multiset_cons_eq_cons_cases {α : Type*} {a b : α} {s t : Multiset α}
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

private theorem mu_multiset_cons_eq_add_cases {α : Type*} {a : α} {s t₁ t₂ : Multiset α}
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

namespace MuIMALLProves

section Inversion

variable {V A : Type*} [DecidableEq V]

/-- Every cut-free proof in `μIMALL⁻` is also a proof in `μIMALL`. -/
theorem to_withCut {Γ : Multiset (MuIMALLFormula V A)} {C : MuIMALLFormula V A}
    (h : MuIMALLProves false Γ C) : MuIMALLProves true Γ C := by
  rcases h with ⟨d⟩
  induction d with
  | id F => exact ⟨.id F⟩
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
  | muR hpos _ ih => rcases ih with ⟨d⟩; exact ⟨.muR hpos d⟩
  | muL hpos _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.muL hpos d₁ d₂⟩
  | nuR hpos _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.nuR hpos d₁ d₂⟩
  | nuL hpos _ ih => rcases ih with ⟨d⟩; exact ⟨.nuL hpos d⟩

private theorem inv_lolliR_aux {Γ : Multiset (MuIMALLFormula V A)} {H : MuIMALLFormula V A}
    (d : MuIMALLDeriv false Γ H) :
    ∀ {F G : MuIMALLFormula V A}, H = F.lolli G → MuIMALLProves false (F ::ₘ Γ) G := by
  induction d with
  | id X =>
    intro F G hH
    subst hH
    have d := MuIMALLDeriv.lolliL (allowCut := false) (MuIMALLDeriv.id F) (MuIMALLDeriv.id G)
    have heq :
        (F.lolli G ::ₘ ({F} + (0 : Multiset (MuIMALLFormula V A)))) = F ::ₘ {F.lolli G} := by
      change F.lolli G ::ₘ ((F ::ₘ 0) + 0) = F ::ₘ (F.lolli G ::ₘ 0)
      rw [add_zero, Multiset.cons_swap]
    exact ⟨heq ▸ d⟩
  | cut h _ _ => exact absurd h (by decide)
  | oneR =>
    intro _ _ h
    exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
  | oneL _ ih =>
    intro F G hH
    rcases ih hH with ⟨d⟩
    rw [Multiset.cons_swap]
    exact ⟨.oneL d⟩
  | topR _ =>
    intro _ _ h
    exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
  | zeroL Γ C =>
    intro F G hH
    subst hH
    rw [Multiset.cons_swap]
    exact ⟨.zeroL (F ::ₘ Γ) G⟩
  | tensorR _ _ =>
    intro _ _ h
    exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
  | @tensorL Γ₁ A₁ B₁ C₁ _ ih =>
    intro F G hH
    rcases ih hH with ⟨d⟩
    rw [Multiset.cons_swap]
    have heq : F ::ₘ A₁ ::ₘ B₁ ::ₘ Γ₁ = A₁ ::ₘ B₁ ::ₘ F ::ₘ Γ₁ := by
      rw [Multiset.cons_swap F A₁, Multiset.cons_swap F B₁]
    exact ⟨.tensorL (heq ▸ d)⟩
  | withR _ _ =>
    intro _ _ h
    exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
  | withL₁ _ ih =>
    intro F G hH
    rcases ih hH with ⟨d⟩
    rw [Multiset.cons_swap]
    exact ⟨.withL₁ (Multiset.cons_swap _ _ _ ▸ d)⟩
  | withL₂ _ ih =>
    intro F G hH
    rcases ih hH with ⟨d⟩
    rw [Multiset.cons_swap]
    exact ⟨.withL₂ (Multiset.cons_swap _ _ _ ▸ d)⟩
  | oplusR₁ _ =>
    intro _ _ h
    exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
  | oplusR₂ _ =>
    intro _ _ h
    exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
  | oplusL _ _ ih₁ ih₂ =>
    intro F G hH
    rcases ih₁ hH with ⟨d₁⟩
    rcases ih₂ hH with ⟨d₂⟩
    rw [Multiset.cons_swap]
    exact ⟨.oplusL (Multiset.cons_swap _ _ _ ▸ d₁) (Multiset.cons_swap _ _ _ ▸ d₂)⟩
  | @lolliR Γ₁ A₁ B₁ d _ =>
    intro F G hH
    rcases MuIMALLFormula.lolli_inj.mp hH with ⟨rfl, rfl⟩
    exact ⟨d⟩
  | @lolliL Γ₁ Δ₁ A₁ B₁ C₁ d₁ _ _ ih₂ =>
    intro F G hH
    rcases ih₂ hH with ⟨d₂⟩
    rw [Multiset.cons_swap]
    have d₂' : MuIMALLDeriv false (B₁ ::ₘ (F ::ₘ Δ₁)) G := Multiset.cons_swap F B₁ Δ₁ ▸ d₂
    have d := MuIMALLDeriv.lolliL d₁ d₂'
    have heq : (A₁.lolli B₁ ::ₘ (Γ₁ + (F ::ₘ Δ₁))) = (A₁.lolli B₁ ::ₘ (F ::ₘ (Γ₁ + Δ₁))) := by
      rw [Multiset.add_cons]
    exact ⟨heq ▸ d⟩
  | muR _ _ =>
    intro _ _ h
    exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
  | muL hpos d₁ _ _ ih₂ =>
    intro F G hH
    rcases ih₂ hH with ⟨d₂⟩
    rw [Multiset.cons_swap]
    exact ⟨.muL hpos d₁ (Multiset.cons_swap _ _ _ ▸ d₂)⟩
  | nuR _ _ _ =>
    intro _ _ h
    exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
  | nuL hpos _ ih =>
    intro F G hH
    rcases ih hH with ⟨d⟩
    rw [Multiset.cons_swap]
    exact ⟨.nuL hpos (Multiset.cons_swap _ _ _ ▸ d)⟩

/-- Lemma 3.3(1) (`inversion`): if `Γ ⊢ A ⊸ B` is provable in `μIMALL⁻`, then `A, Γ ⊢ B` is
provable in `μIMALL⁻`. -/
theorem inv_lolliR {Γ : Multiset (MuIMALLFormula V A)} {F G : MuIMALLFormula V A}
    (h : MuIMALLProves false Γ (F.lolli G)) : MuIMALLProves false (F ::ₘ Γ) G := by
  rcases h with ⟨d⟩
  exact inv_lolliR_aux d rfl

private theorem inv_tensorL_aux {Ω : Multiset (MuIMALLFormula V A)} {C : MuIMALLFormula V A}
    (d : MuIMALLDeriv false Ω C) :
    ∀ {F G : MuIMALLFormula V A} {Γ : Multiset (MuIMALLFormula V A)},
      Ω = F.tensor G ::ₘ Γ → MuIMALLProves false (F ::ₘ G ::ₘ Γ) C := by
  induction d with
  | id X =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨rfl, h0⟩ | ⟨u, hu, _⟩
    · subst h0
      have d := MuIMALLDeriv.tensorR (allowCut := false) (MuIMALLDeriv.id F) (MuIMALLDeriv.id G)
      have heq : ({F} + {G} : Multiset (MuIMALLFormula V A)) = F ::ₘ G ::ₘ 0 := by simp
      exact ⟨heq ▸ d⟩
    · exact absurd hu Multiset.zero_ne_cons
  | cut h _ _ => exact absurd h (by decide)
  | oneR => intro _ _ _ hΩ; exact absurd hΩ Multiset.zero_ne_cons
  | oneL _ ih =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h1, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h1) (by simp)
    · rcases ih rfl with ⟨d⟩
      have heq : F ::ₘ G ::ₘ .one ::ₘ u = .one ::ₘ F ::ₘ G ::ₘ u := by
        rw [Multiset.cons_swap G .one u, Multiset.cons_swap F .one]
      exact ⟨heq ▸ MuIMALLDeriv.oneL d⟩
  | topR _ => intro F G Γ _; exact ⟨.topR (F ::ₘ G ::ₘ Γ)⟩
  | zeroL _ C =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h0, _⟩ | ⟨u, _, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h0) (by simp)
    · have heq : F ::ₘ G ::ₘ .zero ::ₘ u = .zero ::ₘ F ::ₘ G ::ₘ u := by
        rw [Multiset.cons_swap G .zero u, Multiset.cons_swap F .zero]
      exact ⟨heq ▸ MuIMALLDeriv.zeroL (F ::ₘ G ::ₘ u) C⟩
  | @tensorR Γ₁ Γ₂ A₁ B₁ d₁ d₂ ih₁ ih₂ =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_add_cases hΩ.symm with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
    · rcases ih₁ rfl with ⟨h₁⟩
      have heq : (F ::ₘ G ::ₘ u) + Γ₂ = F ::ₘ G ::ₘ (u + Γ₂) := by simp [Multiset.cons_add]
      exact ⟨heq ▸ MuIMALLDeriv.tensorR h₁ d₂⟩
    · rcases ih₂ rfl with ⟨h₂⟩
      have heq : Γ₁ + (F ::ₘ G ::ₘ u) = F ::ₘ G ::ₘ (Γ₁ + u) := by simp [Multiset.add_cons]
      exact ⟨heq ▸ MuIMALLDeriv.tensorR d₁ h₂⟩
  | @tensorL Γ₁ A₁ B₁ C₁ d ih =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨ht, rfl⟩ | ⟨u, rfl, rfl⟩
    · rcases MuIMALLFormula.tensor_inj.mp ht with ⟨rfl, rfl⟩
      exact ⟨d⟩
    · have hswap : A₁ ::ₘ B₁ ::ₘ (F.tensor G ::ₘ u) = F.tensor G ::ₘ (A₁ ::ₘ B₁ ::ₘ u) := by
        rw [Multiset.cons_swap B₁ (F.tensor G) u, Multiset.cons_swap A₁ (F.tensor G)]
      rcases ih hswap with ⟨h⟩
      have heq : F ::ₘ G ::ₘ (A₁.tensor B₁ ::ₘ u) = A₁.tensor B₁ ::ₘ F ::ₘ G ::ₘ u := by
        rw [Multiset.cons_swap G, Multiset.cons_swap F]
      rw [heq]
      have heq2 : A₁ ::ₘ B₁ ::ₘ F ::ₘ G ::ₘ u = F ::ₘ G ::ₘ A₁ ::ₘ B₁ ::ₘ u := by
        rw [Multiset.cons_swap B₁ F, Multiset.cons_swap B₁ G, Multiset.cons_swap A₁ F,
          Multiset.cons_swap A₁ G]
      exact ⟨.tensorL (heq2 ▸ h)⟩
  | withR _ _ ih₁ ih₂ =>
    intro F G Γ hΩ
    rcases ih₁ hΩ with ⟨h₁⟩; rcases ih₂ hΩ with ⟨h₂⟩
    exact ⟨.withR h₁ h₂⟩
  | @withL₁ Γ₁ A₁ B₁ C₁ _ ih =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases ih (Multiset.cons_swap A₁ (F.tensor G) u) with ⟨h⟩
      have heq : F ::ₘ G ::ₘ (A₁.with_ B₁ ::ₘ u) = A₁.with_ B₁ ::ₘ F ::ₘ G ::ₘ u := by
        rw [Multiset.cons_swap G, Multiset.cons_swap F]
      rw [heq]
      have heq2 : A₁ ::ₘ F ::ₘ G ::ₘ u = F ::ₘ G ::ₘ A₁ ::ₘ u := by
        rw [Multiset.cons_swap A₁ F, Multiset.cons_swap A₁ G]
      exact ⟨.withL₁ (heq2 ▸ h)⟩
  | @withL₂ Γ₁ A₁ B₁ C₁ _ ih =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases ih (Multiset.cons_swap B₁ (F.tensor G) u) with ⟨h⟩
      have heq : F ::ₘ G ::ₘ (A₁.with_ B₁ ::ₘ u) = A₁.with_ B₁ ::ₘ F ::ₘ G ::ₘ u := by
        rw [Multiset.cons_swap G, Multiset.cons_swap F]
      rw [heq]
      have heq2 : B₁ ::ₘ F ::ₘ G ::ₘ u = F ::ₘ G ::ₘ B₁ ::ₘ u := by
        rw [Multiset.cons_swap B₁ F, Multiset.cons_swap B₁ G]
      exact ⟨.withL₂ (heq2 ▸ h)⟩
  | oplusR₁ _ ih => intro F G Γ hΩ; rcases ih hΩ with ⟨h⟩; exact ⟨.oplusR₁ h⟩
  | oplusR₂ _ ih => intro F G Γ hΩ; rcases ih hΩ with ⟨h⟩; exact ⟨.oplusR₂ h⟩
  | @oplusL Γ₁ A₁ B₁ C₁ _ _ ih₁ ih₂ =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases ih₁ (Multiset.cons_swap A₁ (F.tensor G) u) with ⟨h₁⟩
      rcases ih₂ (Multiset.cons_swap B₁ (F.tensor G) u) with ⟨h₂⟩
      have heq : F ::ₘ G ::ₘ (A₁.oplus B₁ ::ₘ u) = A₁.oplus B₁ ::ₘ F ::ₘ G ::ₘ u := by
        rw [Multiset.cons_swap G, Multiset.cons_swap F]
      rw [heq]
      have heq1 : A₁ ::ₘ F ::ₘ G ::ₘ u = F ::ₘ G ::ₘ A₁ ::ₘ u := by
        rw [Multiset.cons_swap A₁ F, Multiset.cons_swap A₁ G]
      have heq2 : B₁ ::ₘ F ::ₘ G ::ₘ u = F ::ₘ G ::ₘ B₁ ::ₘ u := by
        rw [Multiset.cons_swap B₁ F, Multiset.cons_swap B₁ G]
      exact ⟨.oplusL (heq1 ▸ h₁) (heq2 ▸ h₂)⟩
  | @lolliR Γ₁ A₁ B₁ _ ih =>
    intro F G Γ hΩ
    rcases ih (by rw [hΩ, Multiset.cons_swap]) with ⟨h⟩
    have heq : A₁ ::ₘ F ::ₘ G ::ₘ Γ = F ::ₘ G ::ₘ A₁ ::ₘ Γ := by
      rw [Multiset.cons_swap A₁ F, Multiset.cons_swap A₁ G]
    exact ⟨.lolliR (heq ▸ h)⟩
  | @lolliL Γ₁ Δ₁ A₁ B₁ C₁ d₁ d₂ ih₁ ih₂ =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, hu, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases mu_multiset_cons_eq_add_cases hu.symm with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
      · rcases ih₁ rfl with ⟨h₁⟩
        have heq : (A₁.lolli B₁ ::ₘ ((F ::ₘ G ::ₘ v) + Δ₁)) =
            F ::ₘ G ::ₘ (A₁.lolli B₁ ::ₘ (v + Δ₁)) := by
          simp only [Multiset.cons_add]
          rw [Multiset.cons_swap _ F, Multiset.cons_swap _ G]
        exact ⟨heq ▸ MuIMALLDeriv.lolliL h₁ d₂⟩
      · rcases ih₂ (Multiset.cons_swap B₁ (F.tensor G) v) with ⟨h₂⟩
        have h₂' : MuIMALLDeriv false (B₁ ::ₘ F ::ₘ G ::ₘ v) C₁ := by
          have heq : B₁ ::ₘ F ::ₘ G ::ₘ v = F ::ₘ G ::ₘ B₁ ::ₘ v := by
            rw [Multiset.cons_swap B₁ F, Multiset.cons_swap B₁ G]
          exact heq ▸ h₂
        have heq : (A₁.lolli B₁ ::ₘ (Γ₁ + (F ::ₘ G ::ₘ v))) =
            F ::ₘ G ::ₘ (A₁.lolli B₁ ::ₘ (Γ₁ + v)) := by
          simp only [Multiset.add_cons]
          rw [Multiset.cons_swap _ F, Multiset.cons_swap _ G]
        exact ⟨heq ▸ MuIMALLDeriv.lolliL d₁ h₂'⟩
  | muR hpos _ ih =>
    intro F G Γ hΩ
    rcases ih hΩ with ⟨h⟩
    exact ⟨.muR hpos h⟩
  | @muL Γ₁ x A₁ S C₁ hpos d₁ _ _ ih₂ =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases ih₂ (Multiset.cons_swap S (F.tensor G) u) with ⟨h₂⟩
      have heq : F ::ₘ G ::ₘ (.mu x A₁ hpos ::ₘ u) = .mu x A₁ hpos ::ₘ F ::ₘ G ::ₘ u := by
        rw [Multiset.cons_swap G, Multiset.cons_swap F]
      rw [heq]
      have heq2 : S ::ₘ F ::ₘ G ::ₘ u = F ::ₘ G ::ₘ S ::ₘ u := by
        rw [Multiset.cons_swap S F, Multiset.cons_swap S G]
      exact ⟨.muL hpos d₁ (heq2 ▸ h₂)⟩
  | nuR hpos _ d₂ ih₁ _ =>
    intro F G Γ hΩ
    rcases ih₁ hΩ with ⟨h₁⟩
    exact ⟨.nuR hpos h₁ d₂⟩
  | @nuL Γ₁ x A₁ C₁ hpos _ ih =>
    intro F G Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases ih (Multiset.cons_swap (A₁.subst x (.nu x A₁ hpos)) (F.tensor G) u) with ⟨h⟩
      have heq : F ::ₘ G ::ₘ (.nu x A₁ hpos ::ₘ u) = .nu x A₁ hpos ::ₘ F ::ₘ G ::ₘ u := by
        rw [Multiset.cons_swap G, Multiset.cons_swap F]
      rw [heq]
      have heq2 : A₁.subst x (.nu x A₁ hpos) ::ₘ F ::ₘ G ::ₘ u =
          F ::ₘ G ::ₘ A₁.subst x (.nu x A₁ hpos) ::ₘ u := by
        rw [Multiset.cons_swap _ F, Multiset.cons_swap _ G]
      exact ⟨.nuL hpos (heq2 ▸ h)⟩

/-- Lemma 3.3(2) (`inversion`): if `A ⊗ B, Γ ⊢ C` is provable in `μIMALL⁻`, then `A, B, Γ ⊢ C`
is provable in `μIMALL⁻`. -/
theorem inv_tensorL {Γ : Multiset (MuIMALLFormula V A)} {F G C : MuIMALLFormula V A}
    (h : MuIMALLProves false (F.tensor G ::ₘ Γ) C) : MuIMALLProves false (F ::ₘ G ::ₘ Γ) C := by
  rcases h with ⟨d⟩
  exact inv_tensorL_aux d rfl

private theorem inv_oneL_aux {Ω : Multiset (MuIMALLFormula V A)} {C : MuIMALLFormula V A}
    (d : MuIMALLDeriv false Ω C) :
    ∀ {Γ : Multiset (MuIMALLFormula V A)}, Ω = .one ::ₘ Γ → MuIMALLProves false Γ C := by
  induction d with
  | id X =>
    intro Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨rfl, h0⟩ | ⟨u, hu, _⟩
    · subst h0; exact ⟨.oneR⟩
    · exact absurd hu Multiset.zero_ne_cons
  | cut h _ _ => exact absurd h (by decide)
  | oneR => intro _ hΩ; exact absurd hΩ Multiset.zero_ne_cons
  | oneL d ih =>
    intro Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨_, rfl⟩ | ⟨u, rfl, rfl⟩
    · exact ⟨d⟩
    · rcases ih rfl with ⟨h⟩; exact ⟨.oneL h⟩
  | topR _ => intro Γ _; exact ⟨.topR Γ⟩
  | zeroL _ C =>
    intro Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, _, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · exact ⟨.zeroL u C⟩
  | tensorR d₁ d₂ ih₁ ih₂ =>
    intro Γ hΩ
    rcases mu_multiset_cons_eq_add_cases hΩ.symm with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
    · rcases ih₁ rfl with ⟨h₁⟩; exact ⟨.tensorR h₁ d₂⟩
    · rcases ih₂ rfl with ⟨h₂⟩; exact ⟨.tensorR d₁ h₂⟩
  | @tensorL Γ₁ A₁ B₁ C₁ _ ih =>
    intro Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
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
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases ih (Multiset.cons_swap _ .one u) with ⟨h⟩; exact ⟨.withL₁ h⟩
  | withL₂ _ ih =>
    intro Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases ih (Multiset.cons_swap _ .one u) with ⟨h⟩; exact ⟨.withL₂ h⟩
  | oplusR₁ _ ih => intro Γ hΩ; rcases ih hΩ with ⟨h⟩; exact ⟨.oplusR₁ h⟩
  | oplusR₂ _ ih => intro Γ hΩ; rcases ih hΩ with ⟨h⟩; exact ⟨.oplusR₂ h⟩
  | oplusL _ _ ih₁ ih₂ =>
    intro Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases ih₁ (Multiset.cons_swap _ .one u) with ⟨h₁⟩
      rcases ih₂ (Multiset.cons_swap _ .one u) with ⟨h₂⟩
      exact ⟨.oplusL h₁ h₂⟩
  | lolliR _ ih =>
    intro Γ hΩ
    rcases ih (by rw [hΩ, Multiset.cons_swap]) with ⟨h⟩
    exact ⟨.lolliR h⟩
  | lolliL d₁ d₂ ih₁ ih₂ =>
    intro Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, hu, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases mu_multiset_cons_eq_add_cases hu.symm with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
      · rcases ih₁ rfl with ⟨h₁⟩; exact ⟨.lolliL h₁ d₂⟩
      · rcases ih₂ (Multiset.cons_swap _ .one v) with ⟨h₂⟩; exact ⟨.lolliL d₁ h₂⟩
  | muR hpos _ ih => intro Γ hΩ; rcases ih hΩ with ⟨h⟩; exact ⟨.muR hpos h⟩
  | muL hpos d₁ _ _ ih₂ =>
    intro Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases ih₂ (Multiset.cons_swap _ .one u) with ⟨h₂⟩
      exact ⟨.muL hpos d₁ h₂⟩
  | nuR hpos _ d₂ ih₁ _ => intro Γ hΩ; rcases ih₁ hΩ with ⟨h₁⟩; exact ⟨.nuR hpos h₁ d₂⟩
  | nuL hpos _ ih =>
    intro Γ hΩ
    rcases mu_multiset_cons_eq_cons_cases hΩ with ⟨h, _⟩ | ⟨u, rfl, rfl⟩
    · exact absurd (congrArg MuIMALLFormula.raw h) (by simp)
    · rcases ih (Multiset.cons_swap _ .one u) with ⟨h⟩
      exact ⟨.nuL hpos h⟩

/-- Cut-free inversion for `1` on the left: if `1, Γ ⊢ C` in `μIMALL⁻`, then `Γ ⊢ C` in
`μIMALL⁻`. -/
theorem inv_oneL {Γ : Multiset (MuIMALLFormula V A)} {C : MuIMALLFormula V A}
    (h : MuIMALLProves false (.one ::ₘ Γ) C) : MuIMALLProves false Γ C := by
  rcases h with ⟨d⟩
  exact inv_oneL_aux d rfl

/-- Pack a list of formulas on the left into `listTensor l` in `μIMALL` or `μIMALL⁻`. -/
theorem listTensorL {allowCut : Bool} :
    ∀ (l : List (MuIMALLFormula V A)) {Γ : Multiset (MuIMALLFormula V A)}
      {C : MuIMALLFormula V A},
      MuIMALLProves allowCut (Multiset.ofList l + Γ) C →
      MuIMALLProves allowCut (MuIMALLFormula.listTensor l ::ₘ Γ) C
  | [], _, _, ⟨d⟩ => ⟨.oneL (by simpa using d)⟩
  | F :: l, Γ, C, h => by
    have h' : MuIMALLProves allowCut (Multiset.ofList l + (F ::ₘ Γ)) C := by
      have heq : Multiset.ofList l + (F ::ₘ Γ) = Multiset.ofList (F :: l) + Γ := by
        rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_coe]
      exact heq ▸ h
    rcases listTensorL l h' with ⟨d''⟩
    exact ⟨.tensorL (Multiset.cons_swap F (MuIMALLFormula.listTensor l) Γ ▸ d'')⟩

/-- Unpack `listTensor l` on the left in cut-free `μIMALL⁻`. -/
theorem inv_listTensorL :
    ∀ (l : List (MuIMALLFormula V A)) {Γ : Multiset (MuIMALLFormula V A)}
      {C : MuIMALLFormula V A},
      MuIMALLProves false (MuIMALLFormula.listTensor l ::ₘ Γ) C →
      MuIMALLProves false (Multiset.ofList l + Γ) C
  | [], _, _, h => by simpa using inv_oneL h
  | F :: l, Γ, C, h => by
    have h₁ : MuIMALLProves false (MuIMALLFormula.listTensor l ::ₘ F ::ₘ Γ) C :=
      Multiset.cons_swap F (MuIMALLFormula.listTensor l) Γ ▸ inv_tensorL h
    have h₂ := inv_listTensorL l h₁
    have heq : Multiset.ofList l + (F ::ₘ Γ) = Multiset.ofList (F :: l) + Γ := by
      rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_coe]
    exact heq ▸ h₂

end Inversion

/-! ### Functoriality in `μIMALL` and `μIMALL⁻` (Subsection 3.3) -/

section Functoriality

variable {V A : Type*} [DecidableEq V] [Infinite V]

private theorem functoriality_mu_case {allowCut : Bool} {sz : ℕ}
    (ih : ∀ (H : MuIMALLFormula V A), H.size ≤ sz →
      ∀ (S : Finset V) (σ τ : V → MuIMALLFormula V A),
        (∀ x ∉ S, σ x = .var x ∧ τ x = .var x) →
        (∀ x ∈ S, (H.IsPosVar x ∧ MuIMALLProves allowCut {σ x} (τ x)) ∨
          (H.IsNegVar x ∧ MuIMALLProves allowCut {τ x} (σ x))) →
        MuIMALLProves allowCut {H.psubst σ} (H.psubst τ))
    (B : MuRawFormula V A) (hwfH : (MuRawFormula.mu B).IsWF)
    (hsz : (⟨.mu B, hwfH⟩ : MuIMALLFormula V A).size ≤ sz + 1)
    (S : Finset V) (σ τ : V → MuIMALLFormula V A)
    (hsupp : ∀ x ∉ S, σ x = .var x ∧ τ x = .var x)
    (hpol : ∀ x ∈ S,
      ((⟨.mu B, hwfH⟩ : MuIMALLFormula V A).IsPosVar x ∧ MuIMALLProves allowCut {σ x} (τ x)) ∨
      ((⟨.mu B, hwfH⟩ : MuIMALLFormula V A).IsNegVar x ∧ MuIMALLProves allowCut {τ x} (σ x))) :
    MuIMALLProves allowCut {(⟨.mu B, hwfH⟩ : MuIMALLFormula V A).psubst σ}
      ((⟨.mu B, hwfH⟩ : MuIMALLFormula V A).psubst τ) := by
  let avoid : Finset V :=
    B.freeVars ∪ S ∪ S.biUnion (fun w ↦ (σ w).freeVars ∪ (τ w).freeVars)
  obtain ⟨z, hz_avoid⟩ := Infinite.exists_notMem_finset avoid
  have hzB : z ∉ B.freeVars := fun h ↦ hz_avoid (by simp [avoid, h])
  have hzS : z ∉ S := fun h ↦ hz_avoid (by simp [avoid, h])
  have hzσ : ∀ y, y ≠ z → z ∉ (σ y).freeVars := by
    intro y hyz hmem
    by_cases hyS : y ∈ S
    · exact hz_avoid (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, hyS, Finset.mem_union_left _ hmem⟩))
    · rw [(hsupp y hyS).1] at hmem
      simp [hyz.symm] at hmem
  have hzτ : ∀ y, y ≠ z → z ∉ (τ y).freeVars := by
    intro y hyz hmem
    by_cases hyS : y ∈ S
    · exact hz_avoid (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, hyS, Finset.mem_union_right _ hmem⟩))
    · rw [(hsupp y hyS).2] at hmem
      simp [hyz.symm] at hmem
  obtain ⟨F, hposF, hFdef, hmuEq, hszF, _⟩ := MuIMALLFormula.exists_mu_rep_fresh B hwfH z hzB
  rw [hmuEq,
    MuIMALLFormula.psubst_mu hposF (hsupp z hzS).1 hzσ,
    MuIMALLFormula.psubst_mu hposF (hsupp z hzS).2 hzτ]
  let hposFτ := MuIMALLFormula.isPosVar_psubst_of_fixed (hsupp z hzS).2 hzτ hposF
  let E : MuIMALLFormula V A := .mu z (F.psubst τ) hposFτ
  let σ' : V → MuIMALLFormula V A := fun w ↦ if w = z then E else σ w
  let τ' : V → MuIMALLFormula V A := fun w ↦ if w = z then E else τ w
  have hszF' : F.size ≤ sz := by
    rw [hszF]; simp only [MuIMALLFormula.size_mk, MuRawFormula.size_mu] at hsz; omega
  have hsupp' : ∀ w ∉ insert z S, σ' w = .var w ∧ τ' w = .var w := by
    intro w hw
    have hwz : w ≠ z := fun h ↦ by subst h; exact hw (Finset.mem_insert_self _ _)
    have hwS : w ∉ S := fun h ↦ hw (Finset.mem_insert_of_mem h)
    simp [σ', τ', hwz, (hsupp w hwS).1, (hsupp w hwS).2]
  have hpolF : ∀ w ∈ insert z S,
      (F.IsPosVar w ∧ MuIMALLProves allowCut {σ' w} (τ' w)) ∨
      (F.IsNegVar w ∧ MuIMALLProves allowCut {τ' w} (σ' w)) := by
    intro w hw
    by_cases hwz : w = z
    · subst hwz
      exact Or.inl ⟨hposF, ⟨by simpa [σ', τ'] using MuIMALLDeriv.id E⟩⟩
    · have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left hwz
      rcases hpol w hwS with ⟨hp, hpr⟩ | ⟨hn, hpr⟩
      · have hp' : F.IsPosVar w := by
          rw [hFdef]
          exact (MuIMALLFormula.polarityVar_openBody_var_ne B hwfH.1 hwfH.2.2 hwz true).mpr hp
        exact Or.inl ⟨hp', by simpa [σ', τ', hwz] using hpr⟩
      · have hn' : F.IsNegVar w := by
          rw [hFdef]
          exact (MuIMALLFormula.polarityVar_openBody_var_ne B hwfH.1 hwfH.2.2 hwz false).mpr hn
        exact Or.inr ⟨hn', by simpa [σ', τ', hwz] using hpr⟩
  have hsubσ : (F.psubst σ).subst z E = F.psubst σ' := by
    rw [MuIMALLFormula.subst_def, MuIMALLFormula.psubst_psubst]
    refine MuIMALLFormula.psubst_congr fun w _ ↦ ?_
    by_cases hwz : w = z
    · subst hwz
      rw [(hsupp w hzS).1, MuIMALLFormula.psubst_var]
      simp [σ']
    · simpa [σ', hwz, MuIMALLFormula.subst_def] using
        MuIMALLFormula.subst_of_notMem_freeVars (hzσ w hwz) E
  have hsubτ : (F.psubst τ).subst z E = F.psubst τ' := by
    rw [MuIMALLFormula.subst_def, MuIMALLFormula.psubst_psubst]
    refine MuIMALLFormula.psubst_congr fun w _ ↦ ?_
    by_cases hwz : w = z
    · subst hwz
      rw [(hsupp w hzS).2, MuIMALLFormula.psubst_var]
      simp [τ']
    · simpa [τ', hwz, MuIMALLFormula.subst_def] using
        MuIMALLFormula.subst_of_notMem_freeVars (hzτ w hwz) E
  rcases ih F hszF' (insert z S) σ' τ' hsupp' hpolF with ⟨dIH⟩
  rw [← hsubσ, ← hsubτ] at dIH
  have d1 : MuIMALLDeriv allowCut {(F.psubst σ).subst z E} E := .muR hposFτ dIH
  have d2 : MuIMALLDeriv allowCut (E ::ₘ 0) E := by simpa using MuIMALLDeriv.id E
  exact ⟨.muL (MuIMALLFormula.isPosVar_psubst_of_fixed (hsupp z hzS).1 hzσ hposF) d1 d2⟩

private theorem functoriality_nu_case {allowCut : Bool} {sz : ℕ}
    (ih : ∀ (H : MuIMALLFormula V A), H.size ≤ sz →
      ∀ (S : Finset V) (σ τ : V → MuIMALLFormula V A),
        (∀ x ∉ S, σ x = .var x ∧ τ x = .var x) →
        (∀ x ∈ S, (H.IsPosVar x ∧ MuIMALLProves allowCut {σ x} (τ x)) ∨
          (H.IsNegVar x ∧ MuIMALLProves allowCut {τ x} (σ x))) →
        MuIMALLProves allowCut {H.psubst σ} (H.psubst τ))
    (B : MuRawFormula V A) (hwfH : (MuRawFormula.nu B).IsWF)
    (hsz : (⟨.nu B, hwfH⟩ : MuIMALLFormula V A).size ≤ sz + 1)
    (S : Finset V) (σ τ : V → MuIMALLFormula V A)
    (hsupp : ∀ x ∉ S, σ x = .var x ∧ τ x = .var x)
    (hpol : ∀ x ∈ S,
      ((⟨.nu B, hwfH⟩ : MuIMALLFormula V A).IsPosVar x ∧ MuIMALLProves allowCut {σ x} (τ x)) ∨
      ((⟨.nu B, hwfH⟩ : MuIMALLFormula V A).IsNegVar x ∧ MuIMALLProves allowCut {τ x} (σ x))) :
    MuIMALLProves allowCut {(⟨.nu B, hwfH⟩ : MuIMALLFormula V A).psubst σ}
      ((⟨.nu B, hwfH⟩ : MuIMALLFormula V A).psubst τ) := by
  let avoid : Finset V :=
    B.freeVars ∪ S ∪ S.biUnion (fun w ↦ (σ w).freeVars ∪ (τ w).freeVars)
  obtain ⟨z, hz_avoid⟩ := Infinite.exists_notMem_finset avoid
  have hzB : z ∉ B.freeVars := fun h ↦ hz_avoid (by simp [avoid, h])
  have hzS : z ∉ S := fun h ↦ hz_avoid (by simp [avoid, h])
  have hzσ : ∀ y, y ≠ z → z ∉ (σ y).freeVars := by
    intro y hyz hmem
    by_cases hyS : y ∈ S
    · exact hz_avoid (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, hyS, Finset.mem_union_left _ hmem⟩))
    · rw [(hsupp y hyS).1] at hmem
      simp [hyz.symm] at hmem
  have hzτ : ∀ y, y ≠ z → z ∉ (τ y).freeVars := by
    intro y hyz hmem
    by_cases hyS : y ∈ S
    · exact hz_avoid (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, hyS, Finset.mem_union_right _ hmem⟩))
    · rw [(hsupp y hyS).2] at hmem
      simp [hyz.symm] at hmem
  obtain ⟨F, hposF, hFdef, hnuEq, hszF, _⟩ := MuIMALLFormula.exists_nu_rep_fresh B hwfH z hzB
  rw [hnuEq,
    MuIMALLFormula.psubst_nu hposF (hsupp z hzS).1 hzσ,
    MuIMALLFormula.psubst_nu hposF (hsupp z hzS).2 hzτ]
  let hposFσ := MuIMALLFormula.isPosVar_psubst_of_fixed (hsupp z hzS).1 hzσ hposF
  let E : MuIMALLFormula V A := .nu z (F.psubst σ) hposFσ
  let σ' : V → MuIMALLFormula V A := fun w ↦ if w = z then E else σ w
  let τ' : V → MuIMALLFormula V A := fun w ↦ if w = z then E else τ w
  have hszF' : F.size ≤ sz := by
    rw [hszF]; simp only [MuIMALLFormula.size_mk, MuRawFormula.size_nu] at hsz; omega
  have hsupp' : ∀ w ∉ insert z S, σ' w = .var w ∧ τ' w = .var w := by
    intro w hw
    have hwz : w ≠ z := fun h ↦ by subst h; exact hw (Finset.mem_insert_self _ _)
    have hwS : w ∉ S := fun h ↦ hw (Finset.mem_insert_of_mem h)
    simp [σ', τ', hwz, (hsupp w hwS).1, (hsupp w hwS).2]
  have hpolF : ∀ w ∈ insert z S,
      (F.IsPosVar w ∧ MuIMALLProves allowCut {σ' w} (τ' w)) ∨
      (F.IsNegVar w ∧ MuIMALLProves allowCut {τ' w} (σ' w)) := by
    intro w hw
    by_cases hwz : w = z
    · subst hwz
      exact Or.inl ⟨hposF, ⟨by simpa [σ', τ'] using MuIMALLDeriv.id E⟩⟩
    · have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left hwz
      rcases hpol w hwS with ⟨hp, hpr⟩ | ⟨hn, hpr⟩
      · have hp' : F.IsPosVar w := by
          rw [hFdef]
          exact (MuIMALLFormula.polarityVar_openBody_var_ne B hwfH.1 hwfH.2.2 hwz true).mpr hp
        exact Or.inl ⟨hp', by simpa [σ', τ', hwz] using hpr⟩
      · have hn' : F.IsNegVar w := by
          rw [hFdef]
          exact (MuIMALLFormula.polarityVar_openBody_var_ne B hwfH.1 hwfH.2.2 hwz false).mpr hn
        exact Or.inr ⟨hn', by simpa [σ', τ', hwz] using hpr⟩
  have hsubσ : (F.psubst σ).subst z E = F.psubst σ' := by
    rw [MuIMALLFormula.subst_def, MuIMALLFormula.psubst_psubst]
    refine MuIMALLFormula.psubst_congr fun w _ ↦ ?_
    by_cases hwz : w = z
    · subst hwz
      rw [(hsupp w hzS).1, MuIMALLFormula.psubst_var]
      simp [σ']
    · simpa [σ', hwz, MuIMALLFormula.subst_def] using
        MuIMALLFormula.subst_of_notMem_freeVars (hzσ w hwz) E
  have hsubτ : (F.psubst τ).subst z E = F.psubst τ' := by
    rw [MuIMALLFormula.subst_def, MuIMALLFormula.psubst_psubst]
    refine MuIMALLFormula.psubst_congr fun w _ ↦ ?_
    by_cases hwz : w = z
    · subst hwz
      rw [(hsupp w hzS).2, MuIMALLFormula.psubst_var]
      simp [τ']
    · simpa [τ', hwz, MuIMALLFormula.subst_def] using
        MuIMALLFormula.subst_of_notMem_freeVars (hzτ w hwz) E
  rcases ih F hszF' (insert z S) σ' τ' hsupp' hpolF with ⟨dIH⟩
  rw [← hsubσ, ← hsubτ] at dIH
  have d1 : MuIMALLDeriv allowCut (((F.psubst σ).subst z E) ::ₘ 0) ((F.psubst τ).subst z E) :=
    by simpa using dIH
  have d2 : MuIMALLDeriv allowCut {E} ((F.psubst τ).subst z E) := .nuL hposFσ d1
  exact ⟨.nuR (MuIMALLFormula.isPosVar_psubst_of_fixed (hsupp z hzS).2 hzτ hposF) (.id E) d2⟩

private theorem functoriality_size_aux {allowCut : Bool} :
    ∀ (sz : ℕ) (H : MuIMALLFormula V A),
      H.size ≤ sz →
      ∀ (S : Finset V) (σ τ : V → MuIMALLFormula V A),
        (∀ x ∉ S, σ x = .var x ∧ τ x = .var x) →
        (∀ x ∈ S,
          (H.IsPosVar x ∧ MuIMALLProves allowCut {σ x} (τ x)) ∨
          (H.IsNegVar x ∧ MuIMALLProves allowCut {τ x} (σ x))) →
        MuIMALLProves allowCut {H.psubst σ} (H.psubst τ) := by
  intro sz
  induction sz with
  | zero =>
    intro H hsz
    exact absurd hsz (Nat.not_le_of_gt H.size_pos)
  | succ sz ih =>
    intro H hsz S σ τ hsupp hpol
    rcases H with ⟨rawH, hwfH⟩
    cases rawH with
    | fvar z =>
      by_cases hzS : z ∈ S
      · rcases hpol z hzS with ⟨_, hprov⟩ | ⟨hneg, _⟩
        · exact hprov
        · exact absurd hneg (MuIMALLFormula.not_isNegVar_fvar hwfH)
      · obtain ⟨hσz, hτz⟩ := hsupp z hzS
        change MuIMALLProves allowCut {σ z} (τ z)
        rw [hσz, hτz]
        exact ⟨.id (.var z)⟩
    | bvar i => exact absurd hwfH.1 (Nat.not_lt_zero i)
    | atom a => exact ⟨.id (.atom a)⟩
    | one => exact ⟨.id .one⟩
    | top => exact ⟨.id .top⟩
    | zero => exact ⟨.id .zero⟩
    | tensor B C =>
      let FB : MuIMALLFormula V A := ⟨B, hwfH.1.1, hwfH.2.1⟩
      let FC : MuIMALLFormula V A := ⟨C, hwfH.1.2, hwfH.2.2⟩
      have hszB : FB.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_tensor] at hsz
        change B.size ≤ sz; omega
      have hszC : FC.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_tensor] at hsz
        change C.size ≤ sz; omega
      rcases ih FB hszB S σ τ hsupp
        (fun x hx ↦ (hpol x hx).imp (fun h ↦ ⟨h.1.1, h.2⟩) (fun h ↦ ⟨h.1.1, h.2⟩)) with ⟨dB⟩
      rcases ih FC hszC S σ τ hsupp
        (fun x hx ↦ (hpol x hx).imp (fun h ↦ ⟨h.1.2, h.2⟩) (fun h ↦ ⟨h.1.2, h.2⟩)) with ⟨dC⟩
      have heq : ({FB.psubst σ} + {FC.psubst σ} : Multiset (MuIMALLFormula V A)) =
          FB.psubst σ ::ₘ FC.psubst σ ::ₘ 0 := by simp
      exact ⟨.tensorL (heq ▸ MuIMALLDeriv.tensorR dB dC)⟩
    | with_ B C =>
      let FB : MuIMALLFormula V A := ⟨B, hwfH.1.1, hwfH.2.1⟩
      let FC : MuIMALLFormula V A := ⟨C, hwfH.1.2, hwfH.2.2⟩
      have hszB : FB.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_with] at hsz
        change B.size ≤ sz; omega
      have hszC : FC.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_with] at hsz
        change C.size ≤ sz; omega
      rcases ih FB hszB S σ τ hsupp
        (fun x hx ↦ (hpol x hx).imp (fun h ↦ ⟨h.1.1, h.2⟩) (fun h ↦ ⟨h.1.1, h.2⟩)) with ⟨dB⟩
      rcases ih FC hszC S σ τ hsupp
        (fun x hx ↦ (hpol x hx).imp (fun h ↦ ⟨h.1.2, h.2⟩) (fun h ↦ ⟨h.1.2, h.2⟩)) with ⟨dC⟩
      have dB' : MuIMALLDeriv allowCut (FB.psubst σ ::ₘ 0) (FB.psubst τ) := by simpa using dB
      have dC' : MuIMALLDeriv allowCut (FC.psubst σ ::ₘ 0) (FC.psubst τ) := by simpa using dC
      exact ⟨.withR (.withL₁ dB') (.withL₂ dC')⟩
    | oplus B C =>
      let FB : MuIMALLFormula V A := ⟨B, hwfH.1.1, hwfH.2.1⟩
      let FC : MuIMALLFormula V A := ⟨C, hwfH.1.2, hwfH.2.2⟩
      have hszB : FB.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_oplus] at hsz
        change B.size ≤ sz; omega
      have hszC : FC.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_oplus] at hsz
        change C.size ≤ sz; omega
      rcases ih FB hszB S σ τ hsupp
        (fun x hx ↦ (hpol x hx).imp (fun h ↦ ⟨h.1.1, h.2⟩) (fun h ↦ ⟨h.1.1, h.2⟩)) with ⟨dB⟩
      rcases ih FC hszC S σ τ hsupp
        (fun x hx ↦ (hpol x hx).imp (fun h ↦ ⟨h.1.2, h.2⟩) (fun h ↦ ⟨h.1.2, h.2⟩)) with ⟨dC⟩
      have dB' : MuIMALLDeriv allowCut (FB.psubst σ ::ₘ 0) (FB.psubst τ) := by simpa using dB
      have dC' : MuIMALLDeriv allowCut (FC.psubst σ ::ₘ 0) (FC.psubst τ) := by simpa using dC
      exact ⟨.oplusL (.oplusR₁ dB') (.oplusR₂ dC')⟩
    | lolli B C =>
      let FB : MuIMALLFormula V A := ⟨B, hwfH.1.1, hwfH.2.1⟩
      let FC : MuIMALLFormula V A := ⟨C, hwfH.1.2, hwfH.2.2⟩
      have hszB : FB.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_lolli] at hsz
        change B.size ≤ sz; omega
      have hszC : FC.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_lolli] at hsz
        change C.size ≤ sz; omega
      rcases ih FB hszB S τ σ (fun x hx ↦ (hsupp x hx).symm)
        (fun x hx ↦ (hpol x hx).symm.imp (fun h ↦ ⟨h.1.1, h.2⟩) (fun h ↦ ⟨h.1.1, h.2⟩)) with ⟨dB⟩
      rcases ih FC hszC S σ τ hsupp
        (fun x hx ↦ (hpol x hx).imp (fun h ↦ ⟨h.1.2, h.2⟩) (fun h ↦ ⟨h.1.2, h.2⟩)) with ⟨dC⟩
      have dC' : MuIMALLDeriv allowCut (FC.psubst σ ::ₘ 0) (FC.psubst τ) := by simpa using dC
      have d := MuIMALLDeriv.lolliL dB dC'
      have heq : ((FB.psubst σ).lolli (FC.psubst σ) ::ₘ ({FB.psubst τ} + 0)) =
          FB.psubst τ ::ₘ {(FB.psubst σ).lolli (FC.psubst σ)} := by
        change _ ::ₘ ((_ ::ₘ 0) + 0) = _ ::ₘ (_ ::ₘ 0)
        rw [add_zero, Multiset.cons_swap]
      exact ⟨.lolliR (heq ▸ d)⟩
    | mu B => exact functoriality_mu_case ih B hwfH hsz S σ τ hsupp hpol
    | nu B => exact functoriality_nu_case ih B hwfH hsz S σ τ hsupp hpol

/-- Simultaneous positive/negative parallel-substitution functoriality in both `μIMALL`
(`allowCut = true`) and cut-free `μIMALL⁻` (`allowCut = false`): if `σ` and `τ` have finite
support `S` and for every `x ∈ S` either `x` is positive in `H` with `σ(x) ⊢ τ(x)` or `x` is
negative in `H` with `τ(x) ⊢ σ(x)`, then `H[σ] ⊢ H[τ]`. -/
theorem functoriality_psubst {allowCut : Bool} (H : MuIMALLFormula V A)
    (S : Finset V) (σ τ : V → MuIMALLFormula V A)
    (hsupp : ∀ x ∉ S, σ x = .var x ∧ τ x = .var x)
    (hpol : ∀ x ∈ S,
      (H.IsPosVar x ∧ MuIMALLProves allowCut {σ x} (τ x)) ∨
      (H.IsNegVar x ∧ MuIMALLProves allowCut {τ x} (σ x))) :
    MuIMALLProves allowCut {H.psubst σ} (H.psubst τ) :=
  functoriality_size_aux H.size H le_rfl S σ τ hsupp hpol

/-- Simultaneous `n`-tuple functoriality from the proof of Lemma 3.4: for `2n` distinct variables
`(x₁, …, xₙ, y₁, …, yₙ)` where each `xᵢ` is positive in `H`, each `yᵢ` is negative in `H`, and
each `Fᵢ ⊢ Gᵢ` is provable, `H(F⃗, G⃗ / x⃗, y⃗) ⊢ H(F⃗, G⃗ / y⃗, x⃗)` is provable. -/
theorem functoriality_tuple {allowCut : Bool} {n : ℕ} (H : MuIMALLFormula V A)
    (xs ys : Fin n → V) (Fs Gs : Fin n → MuIMALLFormula V A)
    (hdist : Function.Injective (Sum.elim xs ys))
    (hFG : ∀ i : Fin n, MuIMALLProves allowCut {Fs i} (Gs i))
    (hpos : ∀ i : Fin n, H.IsPosVar (xs i))
    (hneg : ∀ i : Fin n, H.IsNegVar (ys i)) :
    MuIMALLProves allowCut
      {H.substTuple (Fin.append xs ys) (Fin.append Fs Gs)}
      (H.substTuple (Fin.append ys xs) (Fin.append Fs Gs)) := by
  let S : Finset V := Finset.univ.image xs ∪ Finset.univ.image ys
  have hinj_xs : Function.Injective xs :=
    fun i j hij ↦ Sum.inl.inj (hdist (by simpa using hij))
  have hinj_ys : Function.Injective ys :=
    fun i j hij ↦ Sum.inr.inj (hdist (by simpa using hij))
  have hdisj : ∀ i j, xs i ≠ ys j :=
    fun i j hij ↦ Sum.inl_ne_inr (hdist (show Sum.elim xs ys (.inl i) = Sum.elim xs ys (.inr j)
      from hij))
  have hinj₁ : Function.Injective (Fin.append xs ys) :=
    Fin.append_injective_iff.mpr ⟨hinj_xs, hinj_ys, hdisj⟩
  have hinj₂ : Function.Injective (Fin.append ys xs) :=
    Fin.append_injective_iff.mpr ⟨hinj_ys, hinj_xs, fun i j h ↦ hdisj j i h.symm⟩
  let σ : V → MuIMALLFormula V A := fun z ↦ (MuIMALLFormula.var z).substTuple
    (Fin.append xs ys) (Fin.append Fs Gs)
  let τ : V → MuIMALLFormula V A := fun z ↦ (MuIMALLFormula.var z).substTuple
    (Fin.append ys xs) (Fin.append Fs Gs)
  have hpsubstσ : H.substTuple (Fin.append xs ys) (Fin.append Fs Gs) = H.psubst σ := rfl
  have hpsubstτ : H.substTuple (Fin.append ys xs) (Fin.append Fs Gs) = H.psubst τ := rfl
  rw [hpsubstσ, hpsubstτ]
  refine functoriality_psubst H S σ τ ?_ ?_
  · intro z hz
    have hzx : ∀ i, xs i ≠ z := fun i h ↦ hz (by simp [S, ← h])
    have hzy : ∀ i, ys i ≠ z := fun i h ↦ hz (by simp [S, ← h])
    have hz1 : ∀ k : Fin (n + n), Fin.append xs ys k ≠ z := by
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [Fin.append_left]; exact hzx i
      · rw [Fin.append_right]; exact hzy i
    have hz2 : ∀ k : Fin (n + n), Fin.append ys xs k ≠ z := by
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [Fin.append_left]; exact hzy i
      · rw [Fin.append_right]; exact hzx i
    exact ⟨MuIMALLFormula.substTuple_var_of_notMem hz1 _,
      MuIMALLFormula.substTuple_var_of_notMem hz2 _⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hzx | hzy
    · rcases Finset.mem_image.mp hzx with ⟨i, _, rfl⟩
      left
      refine ⟨hpos i, ?_⟩
      have h1 : σ (xs i) = Fs i := by
        have h := MuIMALLFormula.substTuple_var_of_injective hinj₁
          (Fin.append Fs Gs) (Fin.castAdd n i)
        rw [Fin.append_left, Fin.append_left] at h
        exact h
      have h2 : τ (xs i) = Gs i := by
        have h := MuIMALLFormula.substTuple_var_of_injective hinj₂
          (Fin.append Fs Gs) (Fin.natAdd n i)
        rw [Fin.append_right, Fin.append_right] at h
        exact h
      rw [h1, h2]
      exact hFG i
    · rcases Finset.mem_image.mp hzy with ⟨i, _, rfl⟩
      right
      refine ⟨hneg i, ?_⟩
      have h1 : τ (ys i) = Fs i := by
        have h := MuIMALLFormula.substTuple_var_of_injective hinj₂
          (Fin.append Fs Gs) (Fin.castAdd n i)
        rw [Fin.append_left, Fin.append_left] at h
        exact h
      have h2 : σ (ys i) = Gs i := by
        have h := MuIMALLFormula.substTuple_var_of_injective hinj₁
          (Fin.append Fs Gs) (Fin.natAdd n i)
        rw [Fin.append_right, Fin.append_right] at h
        exact h
      rw [h1, h2]
      exact hFG i

/-- Lemma 3.4 (`Functoriality`): if `F ⊢ G` is provable in `μIMALL` (`allowCut = true`) or
cut-free `μIMALL⁻` (`allowCut = false`) and `x` is positive in `H`, then `H(F/x) ⊢ H(G/x)` is
provable in the same system. -/
theorem functoriality {allowCut : Bool} {H F G : MuIMALLFormula V A} {x : V}
    (hFG : MuIMALLProves allowCut {F} G) (hpos : H.IsPosVar x) :
    MuIMALLProves allowCut {H.subst x F} (H.subst x G) := by
  refine functoriality_psubst H {x}
    (fun y ↦ if y = x then F else .var y)
    (fun y ↦ if y = x then G else .var y) ?_ ?_
  · intro y hy
    have hyx : y ≠ x := by simpa using hy
    simp [hyx]
  · intro y hy
    rcases Finset.mem_singleton.mp hy with rfl
    exact Or.inl ⟨hpos, by simpa using hFG⟩

end Functoriality

end MuIMALLProves

end Papers.arxiv_2607_20187
