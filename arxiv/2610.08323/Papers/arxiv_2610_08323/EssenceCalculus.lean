module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Petrukhin, "Essence and accident
   modalities meet Belnapian truth values", arXiv:2610.08323 (v1),
   https://arxiv.org/abs/2610.08323v1, DOI: https://doi.org/10.1007/s11225-026-10250-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08323.ModalProperties

/-!
# Hypersequent Calculus for Belnapian Essence and Accident Logic

This module formalizes Definition 3.4 of Yaroslav Petrukhin's paper "Essence and accident
modalities meet Belnapian truth values" (`arXiv:2610.08323v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Sequent-placement helpers (`EssenceSequent.addSigned`, `EssenceSequent.addVal`)**: signed
  formula and truth-value indicator placement on `RestallS5.Sequent (EssenceFormula P)` with
  exact local semantic characterizations `holdsAt_addSigned`, `holdsAt_addVal`, and
  `holdsAt_addSigned_opp`.
- **Hypersequent calculus $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ (`FdeEssenceDeriv`,
  `FdeEssenceProves`)**: all 25 propositional, structural, and negated-propositional rules,
  all 32 Group-1 rules for $\star_I$ ($I \in \{T, F\}$) via 16 `(I : SupportIndex)`-indexed
  constructors, all 64 Group-2 rules for $\star_i$ ($i \in \{t, b, n, f\}$) via 16
  `(i : BelnapFour)`-indexed constructors, and representative named wrappers for the Section 4
  embedding showcase rules.
- **Derived structural rules, generalized axiom, and additive rules**: `FdeEssenceDeriv.cast`,
  `ewL`, `ewR`, `iwL`, `iwR`, `ec`, `axGen`, `weakenCut`, and `FdeEssenceProves` lemmas
  (`weakenCut`, `ec_mem`, `icL_mem`, `icR_mem`, `iwLMultiset`, `iwRMultiset`, `icL_add`,
  `icR_add`, `ecAdd`, `of_subHyper`, `andR_add`, `orL_add`, `impL_add`, `negAndL_add`,
  `negOrR_add`, `negImpR_add`).

## Main declarations

- `Papers.arxiv_2610_08323.EssenceSequent.addSigned`,
  `Papers.arxiv_2610_08323.EssenceSequent.addVal`, `holdsAt_addSigned`, `holdsAt_addVal`,
  `holdsAt_addSigned_opp`.
- `Papers.arxiv_2610_08323.FdeEssenceDeriv`, `Papers.arxiv_2610_08323.FdeEssenceProves`.
- `Papers.arxiv_2610_08323.FdeEssenceDeriv.iwL`, `iwR`, `ec`, `axGen`, `weakenCut`.
- `Papers.arxiv_2610_08323.FdeEssenceProves.of_subHyper`, `andR_add`, `orL_add`, `impL_add`,
  `negAndL_add`, `negOrR_add`, `negImpR_add`.

## Source correspondence

- `Essense.tex` (Def 3.4, L471–754):
  `FdeEssenceDeriv`, `FdeEssenceProves`, Group-1 constructors `essIL`..`negNonAccIR` (32 rules
  across `SupportIndex.pos`/`.neg`), Group-2 constructors `essFourL`..`negNonAccFourR` (64 rules
  across `BelnapFour.t`/`.b`/`.n`/`.f`), and named wrappers `essTL`..`essFourFL`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08323

universe u w

/-! ### Sequent-Placement Helpers and Local Semantic Characterizations -/

namespace EssenceSequent

section Placement

variable {P : Type u}

/-- Place `A` in the antecedent (`onAnt = true`) or succedent (`onAnt = false`) of `S`. -/
@[expose] def addSigned (onAnt : Bool) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) : RestallS5.Sequent (EssenceFormula P) :=
  if onAnt then ⟨A ::ₘ S.ant, S.suc⟩ else ⟨S.ant, A ::ₘ S.suc⟩

/-- Place `A` and `¬A` into `S` according to the Boolean support pair of `i : BelnapFour`,
matching the Group-2 sequent templates `A, S, ¬A`, `A, ¬A, S`, `S, A, ¬A`, and `¬A, S, A`. -/
@[expose] def addVal (i : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) : RestallS5.Sequent (EssenceFormula P) :=
  addSigned i.toBoolPair.1 A (addSigned i.toBoolPair.2 (.neg A) S)

/-- Definitional unfolding of `EssenceSequent.addSigned`. -/
theorem addSigned_def (onAnt : Bool) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addSigned onAnt A S = if onAnt then ⟨A ::ₘ S.ant, S.suc⟩ else ⟨S.ant, A ::ₘ S.suc⟩ :=
  rfl

/-- `addSigned true A S` prepends `A` to `S.ant`. -/
@[simp, grind =] theorem addSigned_true (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addSigned true A S = ⟨A ::ₘ S.ant, S.suc⟩ := rfl

/-- `addSigned false A S` prepends `A` to `S.suc`. -/
@[simp, grind =] theorem addSigned_false (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addSigned false A S = ⟨S.ant, A ::ₘ S.suc⟩ := rfl

/-- Antecedent of `addSigned onAnt A S`. -/
@[simp, grind =] theorem addSigned_ant (onAnt : Bool) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    (addSigned onAnt A S).ant = if onAnt then A ::ₘ S.ant else S.ant := by
  cases onAnt <;> rfl

/-- Succedent of `addSigned onAnt A S`. -/
@[simp, grind =] theorem addSigned_suc (onAnt : Bool) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    (addSigned onAnt A S).suc = if onAnt then S.suc else A ::ₘ S.suc := by
  cases onAnt <;> rfl

/-- Definitional unfolding of `EssenceSequent.addVal`. -/
theorem addVal_def (i : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addVal i A S = addSigned i.toBoolPair.1 A (addSigned i.toBoolPair.2 (.neg A) S) := rfl

/-- `addVal .t A S` yields `A, S, ¬A`. -/
@[simp, grind =] theorem addVal_t (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addVal .t A S = ⟨A ::ₘ S.ant, .neg A ::ₘ S.suc⟩ := rfl

/-- `addVal .b A S` yields `A, ¬A, S`. -/
@[simp, grind =] theorem addVal_b (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addVal .b A S = ⟨A ::ₘ .neg A ::ₘ S.ant, S.suc⟩ := rfl

/-- `addVal .n A S` yields `S, A, ¬A`. -/
@[simp, grind =] theorem addVal_n (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addVal .n A S = ⟨S.ant, A ::ₘ .neg A ::ₘ S.suc⟩ := rfl

/-- `addVal .f A S` yields `¬A, S, A`. -/
@[simp, grind =] theorem addVal_f (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addVal .f A S = ⟨.neg A ::ₘ S.ant, A ::ₘ S.suc⟩ := rfl

theorem addSigned_cons_ant (b : Bool) (A F : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addSigned b A ⟨F ::ₘ S.ant, S.suc⟩ =
      ⟨F ::ₘ (addSigned b A S).ant, (addSigned b A S).suc⟩ := by
  cases b <;> simp [Multiset.cons_swap]

theorem addSigned_cons_suc (b : Bool) (A F : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addSigned b A ⟨S.ant, F ::ₘ S.suc⟩ =
      ⟨(addSigned b A S).ant, F ::ₘ (addSigned b A S).suc⟩ := by
  cases b <;> simp [Multiset.cons_swap]

theorem addVal_cons_ant (i : BelnapFour) (A F : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addVal i A ⟨F ::ₘ S.ant, S.suc⟩ = ⟨F ::ₘ (addVal i A S).ant, (addVal i A S).suc⟩ := by
  cases i <;> simp [Multiset.cons_swap]

theorem addVal_cons_suc (i : BelnapFour) (A F : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    addVal i A ⟨S.ant, F ::ₘ S.suc⟩ = ⟨(addVal i A S).ant, F ::ₘ (addVal i A S).suc⟩ := by
  cases i <;> simp [Multiset.cons_swap]

end Placement

section LocalSemantics

variable {P : Type u} {W : Type w} (val : P → W → BelnapFour) (w : W)

/-- Local satisfaction of `addSigned onAnt A S` in terms of `onAnt` and designation of `A`. -/
@[grind =]
theorem holdsAt_addSigned (onAnt : Bool) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    EssenceFormula.Sequent.HoldsAt val w (addSigned onAnt A S) ↔
      (((A.eval val w).IsDesignated ↔ onAnt = true) →
        EssenceFormula.Sequent.HoldsAt val w S) := by
  cases onAnt
  · simp only [addSigned_false, EssenceFormula.Sequent.holdsAt_iff, Multiset.mem_cons,
      exists_eq_or_imp, Bool.false_eq_true, iff_false]
    constructor
    · intro h hnd hant
      rcases h hant with hd | ⟨B, hB, hb⟩
      · exact False.elim (hnd hd)
      · exact ⟨B, hB, hb⟩
    · intro h hant
      classical by_cases hd : (A.eval val w).IsDesignated
      · exact Or.inl hd
      · exact Or.inr (h hd hant)
  · simp only [addSigned_true, EssenceFormula.Sequent.holdsAt_iff, Multiset.mem_cons,
      forall_eq_or_imp, iff_true]
    exact ⟨fun h hd hant ↦ h ⟨hd, hant⟩, fun h ⟨hd, hant⟩ ↦ h hd hant⟩

/-- Falsifying `addSigned onAnt A S` at `w` is equivalent to falsifying `S` and matching the
designation polarity `onAnt` on `A`. -/
theorem not_holdsAt_addSigned (onAnt : Bool) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    ¬EssenceFormula.Sequent.HoldsAt val w (addSigned onAnt A S) ↔
      ¬EssenceFormula.Sequent.HoldsAt val w S ∧
        ((A.eval val w).IsDesignated ↔ onAnt = true) := by
  rw [holdsAt_addSigned]
  simp only [Classical.not_imp, and_comm]

private lemma designated_iff_boolPair_fst (A : EssenceFormula P) (b : Bool) :
    ((A.eval val w).IsDesignated ↔ b = true) ↔ (A.eval val w).toBoolPair.1 = b := by
  rw [BelnapFour.isDesignated_iff_toBoolPair_fst]
  cases b <;> cases (A.eval val w).toBoolPair.1 <;> simp

private lemma designated_neg_iff_boolPair_snd (A : EssenceFormula P) (b : Bool) :
    ((A.neg.eval val w).IsDesignated ↔ b = true) ↔ (A.eval val w).toBoolPair.2 = b := by
  rw [EssenceFormula.isDesignated_neg_iff, BelnapFour.isFalsified_iff_toBoolPair_snd]
  cases b <;> cases (A.eval val w).toBoolPair.2 <;> simp

/-- Local satisfaction of `addVal i A S` at `w`: it holds iff `A.eval val w = i` implies `S`
holds at `w`. -/
@[grind =]
theorem holdsAt_addVal (i : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    EssenceFormula.Sequent.HoldsAt val w (addVal i A S) ↔
      (A.eval val w = i → EssenceFormula.Sequent.HoldsAt val w S) := by
  rw [addVal_def, holdsAt_addSigned, holdsAt_addSigned, designated_iff_boolPair_fst,
    designated_neg_iff_boolPair_snd]
  have heq : (A.eval val w).toBoolPair.1 = i.toBoolPair.1 ∧
      (A.eval val w).toBoolPair.2 = i.toBoolPair.2 ↔ A.eval val w = i := by
    rw [← Prod.ext_iff]
    exact BelnapFour.equivBoolProd.apply_eq_iff_eq
  rw [← heq, and_imp]

/-- Falsifying `addVal i A S` at `w` is equivalent to falsifying `S` and having
`A.eval val w = i`. -/
theorem not_holdsAt_addVal (i : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    ¬EssenceFormula.Sequent.HoldsAt val w (addVal i A S) ↔
      ¬EssenceFormula.Sequent.HoldsAt val w S ∧ A.eval val w = i := by
  rw [holdsAt_addVal]
  simp only [Classical.not_imp, and_comm]

/-- Joint local satisfaction of the two opposite-signed additions for `i : BelnapFour` is
equivalent to `A.eval val w ≠ i → HoldsAt val w S`. -/
@[grind =]
theorem holdsAt_addSigned_opp (i : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    (EssenceFormula.Sequent.HoldsAt val w (addSigned (!i.toBoolPair.1) A S) ∧
      EssenceFormula.Sequent.HoldsAt val w (addSigned (!i.toBoolPair.2) (.neg A) S)) ↔
      (A.eval val w ≠ i → EssenceFormula.Sequent.HoldsAt val w S) := by
  rw [holdsAt_addSigned, holdsAt_addSigned, designated_iff_boolPair_fst,
    designated_neg_iff_boolPair_snd]
  have hneq : ((A.eval val w).toBoolPair.1 = !i.toBoolPair.1 ∨
      (A.eval val w).toBoolPair.2 = !i.toBoolPair.2) ↔ A.eval val w ≠ i := by
    rw [ne_eq, ← BelnapFour.equivBoolProd.apply_eq_iff_eq, BelnapFour.equivBoolProd_apply,
      BelnapFour.equivBoolProd_apply, Prod.ext_iff, not_and_or]
    have h1 : (A.eval val w).toBoolPair.1 = !i.toBoolPair.1 ↔
        (A.eval val w).toBoolPair.1 ≠ i.toBoolPair.1 := by
      cases (A.eval val w).toBoolPair.1 <;> cases i.toBoolPair.1 <;> decide
    have h2 : (A.eval val w).toBoolPair.2 = !i.toBoolPair.2 ↔
        (A.eval val w).toBoolPair.2 ≠ i.toBoolPair.2 := by
      cases (A.eval val w).toBoolPair.2 <;> cases i.toBoolPair.2 <;> decide
    rw [h1, h2]
  rw [← hneq, or_imp]

/-- Falsifying either opposite-signed addition for `i : BelnapFour` is equivalent to falsifying
`S` and having `A.eval val w ≠ i`. -/
theorem not_holdsAt_addSigned_opp (i : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    (¬EssenceFormula.Sequent.HoldsAt val w (addSigned (!i.toBoolPair.1) A S) ∨
      ¬EssenceFormula.Sequent.HoldsAt val w (addSigned (!i.toBoolPair.2) (.neg A) S)) ↔
      ¬EssenceFormula.Sequent.HoldsAt val w S ∧ A.eval val w ≠ i := by
  rw [← not_and_or, holdsAt_addSigned_opp]
  simp only [Classical.not_imp, and_comm]

end LocalSemantics

end EssenceSequent

/-! ### Hypersequent Calculus $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ -/

/-- Derivation trees in Petrukhin's hypersequent calculus
$\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$, combining the 25 propositional/structural rules of
$\mathbf{FDE}_{\Box\Diamond}^{\mathbf{S5}}$ with 16 `(I : SupportIndex)`-indexed Group-1
modal rule families (32 rules) and 16 `(i : BelnapFour)`-indexed Group-2 modal rule families
(64 rules), parametrized by `withCut : Bool`. -/
inductive FdeEssenceDeriv {P : Type u} (withCut : Bool) :
    RestallS5.Hypersequent (EssenceFormula P) → Type u
  /-- Atomic identity axiom `(Ax)`: `p ⇒ p`. -/
  | ax (p : P) : FdeEssenceDeriv withCut {⟨{.var p}, {.var p}⟩}
  /-- Negated atomic identity axiom `(Ax_¬)`: `¬p ⇒ ¬p`. -/
  | axNeg (p : P) : FdeEssenceDeriv withCut {⟨{.neg (.var p)}, {.neg (.var p)}⟩}
  /-- External weakening `(EW)`: `H₁ ⊢ H₁ | H₂`. -/
  | ew {H₁ : RestallS5.Hypersequent (EssenceFormula P)}
      (H₂ : RestallS5.Hypersequent (EssenceFormula P)) :
      FdeEssenceDeriv withCut H₁ → FdeEssenceDeriv withCut (H₁ + H₂)
  /-- Internal left contraction `(IC⇒)`. -/
  | icL (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A ::ₘ A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Internal right contraction `(⇒IC)`. -/
  | icR (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A ::ₘ A ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H)
  /-- Multiplicative cut `(Cut)` (enabled when `withCut = true`). -/
  | cut (hcut : withCut = true) (A : EssenceFormula P)
      {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨A ::ₘ Θ, Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨Γ + Θ, Δ + Λ⟩ ::ₘ (H + G))
  /-- Sequent merging `(Merge)`: `⟨Γ, Δ⟩ | ⟨Θ, Λ⟩ | H ⊢ ⟨Γ + Θ, Δ + Λ⟩ | H`. -/
  | merge {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ + Θ, Δ + Λ⟩ ::ₘ H)
  /-- Left Boolean negation `(~⇒)`. -/
  | nonL (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.non A ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Right Boolean negation `(⇒~)`. -/
  | nonR (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, .non A ::ₘ Δ⟩ ::ₘ H)
  /-- Left conjunction `(∧⇒)`. -/
  | andL (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A ::ₘ B ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.and A B ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Multiplicative right conjunction `(⇒∧)`. -/
  | andR (A B : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Θ, B ::ₘ Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨Γ + Θ, .and A B ::ₘ (Δ + Λ)⟩ ::ₘ (H + G))
  /-- Multiplicative left disjunction `(∨⇒)`. -/
  | orL (A B : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨B ::ₘ Θ, Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨.or A B ::ₘ (Γ + Θ), Δ + Λ⟩ ::ₘ (H + G))
  /-- Right disjunction `(⇒∨)`. -/
  | orR (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A ::ₘ B ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, .or A B ::ₘ Δ⟩ ::ₘ H)
  /-- Multiplicative left implication `(→⇒)`. -/
  | impL (A B : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨B ::ₘ Θ, Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨.imp A B ::ₘ (Γ + Θ), Δ + Λ⟩ ::ₘ (H + G))
  /-- Right implication `(⇒→)`. -/
  | impR (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A ::ₘ Γ, B ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, .imp A B ::ₘ Δ⟩ ::ₘ H)
  /-- Multiplicative negated left conjunction `(¬∧⇒)`. -/
  | negAndL (A B : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨.neg A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.neg B ::ₘ Θ, Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨.neg (.and A B) ::ₘ (Γ + Θ), Δ + Λ⟩ ::ₘ (H + G))
  /-- Negated right conjunction `(⇒¬∧)`. -/
  | negAndR (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, .neg A ::ₘ .neg B ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, .neg (.and A B) ::ₘ Δ⟩ ::ₘ H)
  /-- Negated left disjunction `(¬∨⇒)`. -/
  | negOrL (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨.neg A ::ₘ .neg B ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.neg (.or A B) ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Multiplicative negated right disjunction `(⇒¬∨)`. -/
  | negOrR (A B : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, .neg A ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Θ, .neg B ::ₘ Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨Γ + Θ, .neg (.or A B) ::ₘ (Δ + Λ)⟩ ::ₘ (H + G))
  /-- Negated left implication `(¬→⇒)`. -/
  | negImpL (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A ::ₘ .neg B ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.neg (.imp A B) ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Multiplicative negated right implication `(⇒¬→)`. -/
  | negImpR (A B : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Θ, .neg B ::ₘ Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨Γ + Θ, .neg (.imp A B) ::ₘ (Δ + Λ)⟩ ::ₘ (H + G))
  /-- Double negation left `(¬¬⇒)`. -/
  | negNegL (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.neg (.neg A) ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Double negation right `(⇒¬¬)`. -/
  | negNegR (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, .neg (.neg A) ::ₘ Δ⟩ ::ₘ H)
  /-- Negated Boolean negation left `(¬~⇒)`. -/
  | negNonL (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, .neg A ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.neg (.non A) ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Negated Boolean negation right `(⇒¬~)`. -/
  | negNonR (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨.neg A ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, .neg (.non A) ::ₘ Δ⟩ ::ₘ H)
  /-- Group-1 left essential support $(\circ_I\Rightarrow)$. -/
  | essIL (I : SupportIndex) (A : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A.atSupport I ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Θ, A.atSupport I ::ₘ Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨.modalI .ess I A ::ₘ Θ, Λ⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ (H + G))
  /-- Group-1 right essential support $(\Rightarrow\circ_I)$. -/
  | essIR (I : SupportIndex) (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨0, {A.atSupport I}⟩ ::ₘ ⟨A.atSupport I ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, .modalI .ess I A ::ₘ Δ⟩ ::ₘ H)
  /-- Group-1 negated left essential support $(\neg\circ_I\Rightarrow)$. -/
  | negEssIL (I : SupportIndex) (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut
          (⟨{A.atSupport I.dual}, 0⟩ ::ₘ ⟨A.atSupport I ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.neg (.modalI .ess I A) ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Group-1 negated right essential support $(\Rightarrow\neg\circ_I)$. -/
  | negEssIR (I : SupportIndex) (A : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A.atSupport I.dual ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Θ, A.atSupport I ::ₘ Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut
        (⟨Θ, .neg (.modalI .ess I A) ::ₘ Λ⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ (H + G))
  /-- Group-1 left essential non-support $(\widetilde{\circ}_I\Rightarrow)$. -/
  | nonEssIL (I : SupportIndex) (A : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A.atSupport I ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Θ, A.atSupport I ::ₘ Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨.modalI .nonEss I A ::ₘ Γ, Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ (H + G))
  /-- Group-1 right essential non-support $(\Rightarrow\widetilde{\circ}_I)$. -/
  | nonEssIR (I : SupportIndex) (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A.atSupport I ::ₘ Δ⟩ ::ₘ ⟨{A.atSupport I}, 0⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, .modalI .nonEss I A ::ₘ Δ⟩ ::ₘ H)
  /-- Group-1 negated left essential non-support $(\neg\widetilde{\circ}_I\Rightarrow)$. -/
  | negNonEssIL (I : SupportIndex) (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut
          (⟨0, {A.atSupport I.dual}⟩ ::ₘ ⟨Γ, A.atSupport I ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.neg (.modalI .nonEss I A) ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Group-1 negated right essential non-support $(\Rightarrow\neg\widetilde{\circ}_I)$. -/
  | negNonEssIR (I : SupportIndex) (A : EssenceFormula P)
      {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A.atSupport I ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨A.atSupport I.dual ::ₘ Θ, Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut
        (⟨Γ, .neg (.modalI .nonEss I A) ::ₘ Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ (H + G))
  /-- Group-1 left accidental support $(\bullet_I\Rightarrow)$. -/
  | accIL (I : SupportIndex) (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨0, {A.atSupport I}⟩ ::ₘ ⟨A.atSupport I ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.modalI .acc I A ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Group-1 right accidental support $(\Rightarrow\bullet_I)$. -/
  | accIR (I : SupportIndex) (A : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A.atSupport I ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Θ, A.atSupport I ::ₘ Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨Θ, .modalI .acc I A ::ₘ Λ⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ (H + G))
  /-- Group-1 negated left accidental support $(\neg\bullet_I\Rightarrow)$. -/
  | negAccIL (I : SupportIndex) (A : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A.atSupport I.dual ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Θ, A.atSupport I.dual ::ₘ Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut
        (⟨.neg (.modalI .acc I A) ::ₘ Γ, Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ (H + G))
  /-- Group-1 negated right accidental support $(\Rightarrow\neg\bullet_I)$. -/
  | negAccIR (I : SupportIndex) (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut
          (⟨{A.atSupport I.dual}, 0⟩ ::ₘ ⟨Γ, A.atSupport I.dual ::ₘ Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, .neg (.modalI .acc I A) ::ₘ Δ⟩ ::ₘ H)
  /-- Group-1 left accidental non-support $(\widetilde{\bullet}_I\Rightarrow)$. -/
  | nonAccIL (I : SupportIndex) (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨Γ, A.atSupport I ::ₘ Δ⟩ ::ₘ ⟨{A.atSupport I}, 0⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨.modalI .nonAcc I A ::ₘ Γ, Δ⟩ ::ₘ H)
  /-- Group-1 right accidental non-support $(\Rightarrow\widetilde{\bullet}_I)$. -/
  | nonAccIR (I : SupportIndex) (A : EssenceFormula P) {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A.atSupport I ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Θ, A.atSupport I ::ₘ Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨Γ, .modalI .nonAcc I A ::ₘ Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ (H + G))
  /-- Group-1 negated left accidental non-support $(\neg\widetilde{\bullet}_I\Rightarrow)$. -/
  | negNonAccIL (I : SupportIndex) (A : EssenceFormula P)
      {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (⟨A.atSupport I.dual ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Θ, A.atSupport I.dual ::ₘ Λ⟩ ::ₘ G) →
      FdeEssenceDeriv withCut
        (⟨.neg (.modalI .nonAcc I A) ::ₘ Θ, Λ⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ (H + G))
  /-- Group-1 negated right accidental non-support $(\Rightarrow\neg\widetilde{\bullet}_I)$. -/
  | negNonAccIR (I : SupportIndex) (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
      {H : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut
          (⟨0, {A.atSupport I.dual}⟩ ::ₘ ⟨A.atSupport I.dual ::ₘ Γ, Δ⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (⟨Γ, .neg (.modalI .nonAcc I A) ::ₘ Δ⟩ ::ₘ H)
  /-- Group-2 left essential value $(\circ_i\Rightarrow)$. -/
  | essFourL (i : BelnapFour) (A : EssenceFormula P)
      {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addVal i A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.1) A S₂ ::ₘ G) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) S₂ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨.modalFour .ess i A ::ₘ S₂.ant, S₂.suc⟩ ::ₘ S₁ ::ₘ (H + G))
  /-- Group-2 right essential value $(\Rightarrow\circ_i)$. -/
  | essFourR (i : BelnapFour) (A : EssenceFormula P)
      {S₁ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.1) A ⟨0, 0⟩ ::ₘ
          EssenceSequent.addVal i A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) ⟨0, 0⟩ ::ₘ
          EssenceSequent.addVal i A S₁ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨S₁.ant, .modalFour .ess i A ::ₘ S₁.suc⟩ ::ₘ (H + G))
  /-- Group-2 negated left essential value $(\neg\circ_i\Rightarrow)$. -/
  | negEssFourL (i : BelnapFour) (A : EssenceFormula P)
      {S₁ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.confl.toBoolPair.1) A ⟨0, 0⟩ ::ₘ
          EssenceSequent.addVal i A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut
          (EssenceSequent.addSigned (!i.confl.toBoolPair.2) (.neg A) ⟨0, 0⟩ ::ₘ
            EssenceSequent.addVal i A S₁ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨.neg (.modalFour .ess i A) ::ₘ S₁.ant, S₁.suc⟩ ::ₘ (H + G))
  /-- Group-2 negated right essential value $(\Rightarrow\neg\circ_i)$. -/
  | negEssFourR (i : BelnapFour) (A : EssenceFormula P)
      {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addVal i.confl A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.1) A S₂ ::ₘ G) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) S₂ ::ₘ G) →
      FdeEssenceDeriv withCut
        (⟨S₂.ant, .neg (.modalFour .ess i A) ::ₘ S₂.suc⟩ ::ₘ S₁ ::ₘ (H + G))
  /-- Group-2 left essential non-value $(\widetilde{\circ}_i\Rightarrow)$. -/
  | nonEssFourL (i : BelnapFour) (A : EssenceFormula P)
      {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addVal i A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.1) A S₂ ::ₘ G) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) S₂ ::ₘ G) →
      FdeEssenceDeriv withCut
        (⟨.modalFour .nonEss i A ::ₘ S₁.ant, S₁.suc⟩ ::ₘ S₂ ::ₘ (H + G))
  /-- Group-2 right essential non-value $(\Rightarrow\widetilde{\circ}_i)$. -/
  | nonEssFourR (i : BelnapFour) (A : EssenceFormula P)
      {S₁ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.1) A S₁ ::ₘ
          EssenceSequent.addVal i A ⟨0, 0⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) S₁ ::ₘ
          EssenceSequent.addVal i A ⟨0, 0⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨S₁.ant, .modalFour .nonEss i A ::ₘ S₁.suc⟩ ::ₘ (H + G))
  /-- Group-2 negated left essential non-value $(\neg\widetilde{\circ}_i\Rightarrow)$. -/
  | negNonEssFourL (i : BelnapFour) (A : EssenceFormula P)
      {S₁ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.1) A S₁ ::ₘ
          EssenceSequent.addVal i.confl A ⟨0, 0⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) S₁ ::ₘ
          EssenceSequent.addVal i.confl A ⟨0, 0⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨.neg (.modalFour .nonEss i A) ::ₘ S₁.ant, S₁.suc⟩ ::ₘ (H + G))
  /-- Group-2 negated right essential non-value $(\Rightarrow\neg\widetilde{\circ}_i)$. -/
  | negNonEssFourR (i : BelnapFour) (A : EssenceFormula P)
      {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addVal i A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.confl.toBoolPair.1) A S₂ ::ₘ G) →
      FdeEssenceDeriv withCut
          (EssenceSequent.addSigned (!i.confl.toBoolPair.2) (.neg A) S₂ ::ₘ G) →
      FdeEssenceDeriv withCut
        (⟨S₁.ant, .neg (.modalFour .nonEss i A) ::ₘ S₁.suc⟩ ::ₘ S₂ ::ₘ (H + G))
  /-- Group-2 left accidental value $(\bullet_i\Rightarrow)$. -/
  | accFourL (i : BelnapFour) (A : EssenceFormula P)
      {S₁ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.1) A ⟨0, 0⟩ ::ₘ
          EssenceSequent.addVal i A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) ⟨0, 0⟩ ::ₘ
          EssenceSequent.addVal i A S₁ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨.modalFour .acc i A ::ₘ S₁.ant, S₁.suc⟩ ::ₘ (H + G))
  /-- Group-2 right accidental value $(\Rightarrow\bullet_i)$. -/
  | accFourR (i : BelnapFour) (A : EssenceFormula P)
      {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addVal i A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.1) A S₂ ::ₘ G) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) S₂ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨S₂.ant, .modalFour .acc i A ::ₘ S₂.suc⟩ ::ₘ S₁ ::ₘ (H + G))
  /-- Group-2 negated left accidental value $(\neg\bullet_i\Rightarrow)$. -/
  | negAccFourL (i : BelnapFour) (A : EssenceFormula P)
      {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addVal i.confl A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.confl.toBoolPair.1) A S₂ ::ₘ G) →
      FdeEssenceDeriv withCut
          (EssenceSequent.addSigned (!i.confl.toBoolPair.2) (.neg A) S₂ ::ₘ G) →
      FdeEssenceDeriv withCut
        (⟨.neg (.modalFour .acc i A) ::ₘ S₂.ant, S₂.suc⟩ ::ₘ S₁ ::ₘ (H + G))
  /-- Group-2 negated right accidental value $(\Rightarrow\neg\bullet_i)$. -/
  | negAccFourR (i : BelnapFour) (A : EssenceFormula P)
      {S₁ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.confl.toBoolPair.1) A ⟨0, 0⟩ ::ₘ
          EssenceSequent.addVal i.confl A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut
          (EssenceSequent.addSigned (!i.confl.toBoolPair.2) (.neg A) ⟨0, 0⟩ ::ₘ
            EssenceSequent.addVal i.confl A S₁ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨S₁.ant, .neg (.modalFour .acc i A) ::ₘ S₁.suc⟩ ::ₘ (H + G))
  /-- Group-2 left accidental non-value $(\widetilde{\bullet}_i\Rightarrow)$. -/
  | nonAccFourL (i : BelnapFour) (A : EssenceFormula P)
      {S₁ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.1) A S₁ ::ₘ
          EssenceSequent.addVal i A ⟨0, 0⟩ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) S₁ ::ₘ
          EssenceSequent.addVal i A ⟨0, 0⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨.modalFour .nonAcc i A ::ₘ S₁.ant, S₁.suc⟩ ::ₘ (H + G))
  /-- Group-2 right accidental non-value $(\Rightarrow\widetilde{\bullet}_i)$. -/
  | nonAccFourR (i : BelnapFour) (A : EssenceFormula P)
      {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addVal i A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.1) A S₂ ::ₘ G) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.toBoolPair.2) (.neg A) S₂ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨S₁.ant, .modalFour .nonAcc i A ::ₘ S₁.suc⟩ ::ₘ S₂ ::ₘ (H + G))
  /-- Group-2 negated left accidental non-value $(\neg\widetilde{\bullet}_i\Rightarrow)$. -/
  | negNonAccFourL (i : BelnapFour) (A : EssenceFormula P)
      {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addVal i.confl A S₁ ::ₘ H) →
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.confl.toBoolPair.1) A S₂ ::ₘ G) →
      FdeEssenceDeriv withCut
          (EssenceSequent.addSigned (!i.confl.toBoolPair.2) (.neg A) S₂ ::ₘ G) →
      FdeEssenceDeriv withCut
        (⟨.neg (.modalFour .nonAcc i A) ::ₘ S₁.ant, S₁.suc⟩ ::ₘ S₂ ::ₘ (H + G))
  /-- Group-2 negated right accidental non-value $(\Rightarrow\neg\widetilde{\bullet}_i)$. -/
  | negNonAccFourR (i : BelnapFour) (A : EssenceFormula P)
      {S₁ : RestallS5.Sequent (EssenceFormula P)}
      {H G : RestallS5.Hypersequent (EssenceFormula P)} :
      FdeEssenceDeriv withCut (EssenceSequent.addSigned (!i.confl.toBoolPair.1) A S₁ ::ₘ
          EssenceSequent.addVal i.confl A ⟨0, 0⟩ ::ₘ H) →
      FdeEssenceDeriv withCut
          (EssenceSequent.addSigned (!i.confl.toBoolPair.2) (.neg A) S₁ ::ₘ
            EssenceSequent.addVal i.confl A ⟨0, 0⟩ ::ₘ G) →
      FdeEssenceDeriv withCut (⟨S₁.ant, .neg (.modalFour .nonAcc i A) ::ₘ S₁.suc⟩ ::ₘ (H + G))

/-- Provability of a hypersequent `H` in $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ with cut
parameter `withCut`. -/
def FdeEssenceProves {P : Type u} (withCut : Bool)
    (H : RestallS5.Hypersequent (EssenceFormula P)) : Prop :=
  Nonempty (FdeEssenceDeriv withCut H)

/-- Definitional equation for `FdeEssenceProves`. -/
theorem fdeEssenceProves_def {P : Type u} (withCut : Bool)
    (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves withCut H = Nonempty (FdeEssenceDeriv withCut H) := by rfl

/-- Characterization of `FdeEssenceProves` by existence of a derivation tree. -/
@[simp, grind =]
theorem fdeEssenceProves_iff {P : Type u} {withCut : Bool}
    {H : RestallS5.Hypersequent (EssenceFormula P)} :
    FdeEssenceProves withCut H ↔ Nonempty (FdeEssenceDeriv withCut H) := by rfl

/-! ### Derived Structural Rules, Generalized Axiom, and Cut Weakening -/

namespace FdeEssenceDeriv

variable {P : Type u} {w : Bool}

/-- Transport a derivation along a hypersequent equality. -/
def cast {H₁ H₂ : RestallS5.Hypersequent (EssenceFormula P)} (h : H₁ = H₂)
    (d : FdeEssenceDeriv w H₁) : FdeEssenceDeriv w H₂ := h ▸ d

/-- Derived Restall-style left external weakening `(EW⇒)`: `H ⊢ A ⇒ | H`. -/
def ewL (A : EssenceFormula P) {H : RestallS5.Hypersequent (EssenceFormula P)}
    (d : FdeEssenceDeriv w H) : FdeEssenceDeriv w (⟨{A}, 0⟩ ::ₘ H) :=
  cast (by rw [Multiset.add_comm, Multiset.singleton_add]) (d.ew {⟨{A}, 0⟩})

/-- Derived Restall-style right external weakening `(⇒EW)`: `H ⊢ ⇒ A | H`. -/
def ewR (A : EssenceFormula P) {H : RestallS5.Hypersequent (EssenceFormula P)}
    (d : FdeEssenceDeriv w H) : FdeEssenceDeriv w (⟨0, {A}⟩ ::ₘ H) :=
  cast (by rw [Multiset.add_comm, Multiset.singleton_add]) (d.ew {⟨0, {A}⟩})

/-- Derived cut-free internal left weakening `(IW⇒)`. -/
def iwL (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (d : FdeEssenceDeriv w (⟨Γ, Δ⟩ ::ₘ H)) : FdeEssenceDeriv w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) :=
  cast (by rw [Multiset.singleton_add, Multiset.zero_add]) (ewL A d).merge

/-- Derived cut-free internal right weakening `(⇒IW)`. -/
def iwR (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (d : FdeEssenceDeriv w (⟨Γ, Δ⟩ ::ₘ H)) : FdeEssenceDeriv w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) :=
  cast (by rw [Multiset.zero_add, Multiset.singleton_add]) (ewR A d).merge

private lemma coe_cons_eq (a : EssenceFormula P) (l : List (EssenceFormula P)) :
    (↑(a :: l) : Multiset (EssenceFormula P)) = a ::ₘ ↑l := rfl

private lemma cons_singleton_swap (a b : EssenceFormula P) :
    (a ::ₘ {b} : Multiset (EssenceFormula P)) = b ::ₘ {a} := Multiset.cons_swap a b 0

private def icLList : ∀ (l : List (EssenceFormula P)) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)},
    FdeEssenceDeriv w (⟨(l : Multiset _) + (l : Multiset _) + Γ, Δ⟩ ::ₘ H) →
    FdeEssenceDeriv w (⟨(l : Multiset _) + Γ, Δ⟩ ::ₘ H)
  | [], _, _, _, d => cast (by simp) d
  | a :: l, Γ, Δ, H, d => by
    have d₁ : FdeEssenceDeriv w
        (⟨a ::ₘ a ::ₘ ((l : Multiset _) + (l : Multiset _) + Γ), Δ⟩ ::ₘ H) :=
      cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons,
        Multiset.cons_add, Multiset.cons_add]) d
    have d₂ : FdeEssenceDeriv w
        (⟨(l : Multiset _) + (l : Multiset _) + (a ::ₘ Γ), Δ⟩ ::ₘ H) :=
      cast (by rw [Multiset.add_cons]) (d₁.icL a)
    exact cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons]) (icLList l d₂)

private def icRList : ∀ (l : List (EssenceFormula P)) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)},
    FdeEssenceDeriv w (⟨Γ, (l : Multiset _) + (l : Multiset _) + Δ⟩ ::ₘ H) →
    FdeEssenceDeriv w (⟨Γ, (l : Multiset _) + Δ⟩ ::ₘ H)
  | [], _, _, _, d => cast (by simp) d
  | a :: l, Γ, Δ, H, d => by
    have d₁ : FdeEssenceDeriv w
        (⟨Γ, a ::ₘ a ::ₘ ((l : Multiset _) + (l : Multiset _) + Δ)⟩ ::ₘ H) :=
      cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons,
        Multiset.cons_add, Multiset.cons_add]) d
    have d₂ : FdeEssenceDeriv w
        (⟨Γ, (l : Multiset _) + (l : Multiset _) + (a ::ₘ Δ)⟩ ::ₘ H) :=
      cast (by rw [Multiset.add_cons]) (d₁.icR a)
    exact cast (by rw [coe_cons_eq, Multiset.cons_add, Multiset.add_cons]) (icRList l d₂)

/-- Derived cut-free external contraction `(EC)`: `S | S | H ⊢ S | H`. -/
noncomputable def ec {S : RestallS5.Sequent (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (d : FdeEssenceDeriv w (S ::ₘ S ::ₘ H)) : FdeEssenceDeriv w (S ::ₘ H) := by
  rcases S with ⟨Γ, Δ⟩
  have d₁ : FdeEssenceDeriv w (⟨(Γ.toList : Multiset _) + (Γ.toList : Multiset _) + 0,
      (Δ.toList : Multiset _) + (Δ.toList : Multiset _) + 0⟩ ::ₘ H) :=
    cast (by simp [Multiset.coe_toList]) d.merge
  exact cast (by simp [Multiset.coe_toList]) (icRList Δ.toList (icLList Γ.toList d₁))

private def derivAtSupport {A : EssenceFormula P}
    (dA : FdeEssenceDeriv w {⟨{A}, {A}⟩}) (dNegA : FdeEssenceDeriv w {⟨{.neg A}, {.neg A}⟩}) :
    ∀ I : SupportIndex, FdeEssenceDeriv w {⟨{A.atSupport I}, {A.atSupport I}⟩}
  | .pos => cast (by simp) dA
  | .neg => cast (by simp) dNegA

private def axGenModalI (k : ModalKind) (I : SupportIndex) {A : EssenceFormula P}
    (dA : FdeEssenceDeriv w {⟨{A}, {A}⟩})
    (dNegA : FdeEssenceDeriv w {⟨{.neg A}, {.neg A}⟩}) :
    FdeEssenceDeriv w {⟨{.modalI k I A}, {.modalI k I A}⟩} ×
      FdeEssenceDeriv w {⟨{.neg (.modalI k I A)}, {.neg (.modalI k I A)}⟩} :=
  let dX := derivAtSupport dA dNegA I
  let dX' := derivAtSupport dA dNegA I.dual
  match k with
  | .ess =>
    let p₁ : FdeEssenceDeriv w
        (⟨0, {A.atSupport I}⟩ ::ₘ ⟨A.atSupport I ::ₘ {.modalI .ess I A}, 0⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap, cons_singleton_swap, Multiset.add_zero])
        (dX.essIL I A dX)
    let p₂ : FdeEssenceDeriv w (⟨{A.atSupport I.dual}, 0⟩ ::ₘ
        ⟨A.atSupport I ::ₘ 0, {.neg (.modalI .ess I A)}⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap]; simp) (dX'.negEssIR I A dX)
    (p₁.essIR I A, p₂.negEssIL I A)
  | .nonEss =>
    let p₁ : FdeEssenceDeriv w
        (⟨{.modalI .nonEss I A}, A.atSupport I ::ₘ 0⟩ ::ₘ ⟨{A.atSupport I}, 0⟩ ::ₘ 0) :=
      cast (by simp) (dX.nonEssIL I A dX)
    let p₂ : FdeEssenceDeriv w (⟨0, {A.atSupport I.dual}⟩ ::ₘ
        ⟨0, A.atSupport I ::ₘ {.neg (.modalI .nonEss I A)}⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap, cons_singleton_swap, Multiset.add_zero])
        (dX.negNonEssIR I A dX')
    (p₁.nonEssIR I A, p₂.negNonEssIL I A)
  | .acc =>
    let p₁ : FdeEssenceDeriv w
        (⟨0, {A.atSupport I}⟩ ::ₘ ⟨A.atSupport I ::ₘ 0, {.modalI .acc I A}⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap]; simp) (dX.accIR I A dX)
    let p₂ : FdeEssenceDeriv w
        (⟨{A.atSupport I.dual}, 0⟩ ::ₘ ⟨{.neg (.modalI .acc I A)}, {A.atSupport I.dual}⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap]; simp) (dX'.negAccIL I A dX')
    (p₁.accIL I A, p₂.negAccIR I A)
  | .nonAcc =>
    let p₁ : FdeEssenceDeriv w
        (⟨0, A.atSupport I ::ₘ {.modalI .nonAcc I A}⟩ ::ₘ ⟨{A.atSupport I}, 0⟩ ::ₘ 0) :=
      cast (by simp [cons_singleton_swap]) (dX.nonAccIR I A dX)
    let p₂ : FdeEssenceDeriv w (⟨0, {A.atSupport I.dual}⟩ ::ₘ
        ⟨A.atSupport I.dual ::ₘ {.neg (.modalI .nonAcc I A)}, 0⟩ ::ₘ 0) :=
      cast (by rw [Multiset.cons_swap, cons_singleton_swap, Multiset.add_zero])
        (dX'.negNonAccIL I A dX')
    (p₁.nonAccIL I A, p₂.negNonAccIR I A)

private def derivValOpp1 {A : EssenceFormula P} (dA : FdeEssenceDeriv w {⟨{A}, {A}⟩}) :
    ∀ j : BelnapFour, FdeEssenceDeriv w
      {EssenceSequent.addVal j A (EssenceSequent.addSigned (!j.toBoolPair.1) A ⟨0, 0⟩)}
  | .t => cast (by simp) (dA.iwR (.neg A))
  | .b => cast (by simp [cons_singleton_swap]) (dA.iwL (.neg A))
  | .n => cast (by simp [cons_singleton_swap]) (dA.iwR (.neg A))
  | .f => cast (by simp) (dA.iwL (.neg A))

private def derivValOpp2 {A : EssenceFormula P}
    (dNegA : FdeEssenceDeriv w {⟨{.neg A}, {.neg A}⟩}) :
    ∀ j : BelnapFour, FdeEssenceDeriv w
      {EssenceSequent.addVal j A (EssenceSequent.addSigned (!j.toBoolPair.2) (.neg A) ⟨0, 0⟩)}
  | .t | .b => cast (by simp) (dNegA.iwL A)
  | .n | .f => cast (by simp) (dNegA.iwR A)

private def derivOpp1Val {A : EssenceFormula P} (dA : FdeEssenceDeriv w {⟨{A}, {A}⟩}) :
    ∀ j : BelnapFour, FdeEssenceDeriv w
      {EssenceSequent.addSigned (!j.toBoolPair.1) A (EssenceSequent.addVal j A ⟨0, 0⟩)}
  | .t => cast (by simp [cons_singleton_swap]) (dA.iwR (.neg A))
  | .b => cast (by simp [cons_singleton_swap]) (dA.iwL (.neg A))
  | .n => cast (by simp [cons_singleton_swap]) (dA.iwR (.neg A))
  | .f => cast (by simp [cons_singleton_swap]) (dA.iwL (.neg A))

private def derivOpp2Val {A : EssenceFormula P}
    (dNegA : FdeEssenceDeriv w {⟨{.neg A}, {.neg A}⟩}) :
    ∀ j : BelnapFour, FdeEssenceDeriv w
      {EssenceSequent.addSigned (!j.toBoolPair.2) (.neg A) (EssenceSequent.addVal j A ⟨0, 0⟩)}
  | .t | .b => cast (by simp [cons_singleton_swap]) (dNegA.iwL A)
  | .n | .f => cast (by simp [cons_singleton_swap]) (dNegA.iwR A)

private def axGenModalFour (k : ModalKind) (i : BelnapFour) {A : EssenceFormula P}
    (dA : FdeEssenceDeriv w {⟨{A}, {A}⟩})
    (dNegA : FdeEssenceDeriv w {⟨{.neg A}, {.neg A}⟩}) :
    FdeEssenceDeriv w {⟨{.modalFour k i A}, {.modalFour k i A}⟩} ×
      FdeEssenceDeriv w {⟨{.neg (.modalFour k i A)}, {.neg (.modalFour k i A)}⟩} :=
  match k with
  | .ess =>
    let F := EssenceFormula.modalFour .ess i A
    let p₁ := cast (by rw [Multiset.add_zero, Multiset.cons_swap,
        ← EssenceSequent.addVal_cons_ant])
      ((derivValOpp1 dA i).essFourL i A (derivOpp1Val dA i) (derivOpp2Val dNegA i))
    let p₂ := cast (by rw [Multiset.add_zero, Multiset.cons_swap,
        ← EssenceSequent.addVal_cons_ant])
      ((derivValOpp2 dNegA i).essFourL i A (derivOpp1Val dA i) (derivOpp2Val dNegA i))
    let q₁ := cast (by rw [Multiset.add_zero, Multiset.cons_swap,
        ← EssenceSequent.addVal_cons_suc])
      ((derivValOpp1 dA i.confl).negEssFourR i A (derivOpp1Val dA i) (derivOpp2Val dNegA i))
    let q₂ := cast (by rw [Multiset.add_zero, Multiset.cons_swap,
        ← EssenceSequent.addVal_cons_suc])
      ((derivValOpp2 dNegA i.confl).negEssFourR i A (derivOpp1Val dA i) (derivOpp2Val dNegA i))
    (cast (by simp) (p₁.essFourR i A p₂), cast (by simp) (q₁.negEssFourL i A q₂))
  | .nonEss =>
    let F := EssenceFormula.modalFour .nonEss i A
    let p₁ := cast (by rw [Multiset.add_zero, ← EssenceSequent.addSigned_cons_ant])
      ((derivValOpp1 dA i).nonEssFourL i A (derivOpp1Val dA i) (derivOpp2Val dNegA i))
    let p₂ := cast (by rw [Multiset.add_zero, ← EssenceSequent.addSigned_cons_ant])
      ((derivValOpp2 dNegA i).nonEssFourL i A (derivOpp1Val dA i) (derivOpp2Val dNegA i))
    let q₁ := cast (by rw [Multiset.add_zero, ← EssenceSequent.addSigned_cons_suc])
      ((derivValOpp1 dA i).negNonEssFourR i A
        (derivOpp1Val dA i.confl) (derivOpp2Val dNegA i.confl))
    let q₂ := cast (by rw [Multiset.add_zero, ← EssenceSequent.addSigned_cons_suc])
      ((derivValOpp2 dNegA i).negNonEssFourR i A
        (derivOpp1Val dA i.confl) (derivOpp2Val dNegA i.confl))
    (cast (by simp) (p₁.nonEssFourR i A p₂), cast (by simp) (q₁.negNonEssFourL i A q₂))
  | .acc =>
    let F := EssenceFormula.modalFour .acc i A
    let p₁ := cast (by rw [Multiset.add_zero, Multiset.cons_swap,
        ← EssenceSequent.addVal_cons_suc])
      ((derivValOpp1 dA i).accFourR i A (derivOpp1Val dA i) (derivOpp2Val dNegA i))
    let p₂ := cast (by rw [Multiset.add_zero, Multiset.cons_swap,
        ← EssenceSequent.addVal_cons_suc])
      ((derivValOpp2 dNegA i).accFourR i A (derivOpp1Val dA i) (derivOpp2Val dNegA i))
    let q₁ := cast (by rw [Multiset.add_zero, Multiset.cons_swap,
        ← EssenceSequent.addVal_cons_ant])
      ((derivValOpp1 dA i.confl).negAccFourL i A
        (derivOpp1Val dA i.confl) (derivOpp2Val dNegA i.confl))
    let q₂ := cast (by rw [Multiset.add_zero, Multiset.cons_swap,
        ← EssenceSequent.addVal_cons_ant])
      ((derivValOpp2 dNegA i.confl).negAccFourL i A
        (derivOpp1Val dA i.confl) (derivOpp2Val dNegA i.confl))
    (cast (by simp) (p₁.accFourL i A p₂), cast (by simp) (q₁.negAccFourR i A q₂))
  | .nonAcc =>
    let F := EssenceFormula.modalFour .nonAcc i A
    let p₁ := cast (by rw [Multiset.add_zero, ← EssenceSequent.addSigned_cons_suc])
      ((derivValOpp1 dA i).nonAccFourR i A (derivOpp1Val dA i) (derivOpp2Val dNegA i))
    let p₂ := cast (by rw [Multiset.add_zero, ← EssenceSequent.addSigned_cons_suc])
      ((derivValOpp2 dNegA i).nonAccFourR i A (derivOpp1Val dA i) (derivOpp2Val dNegA i))
    let q₁ := cast (by rw [Multiset.add_zero, ← EssenceSequent.addSigned_cons_ant])
      ((derivValOpp1 dA i.confl).negNonAccFourL i A
        (derivOpp1Val dA i.confl) (derivOpp2Val dNegA i.confl))
    let q₂ := cast (by rw [Multiset.add_zero, ← EssenceSequent.addSigned_cons_ant])
      ((derivValOpp2 dNegA i.confl).negNonAccFourL i A
        (derivOpp1Val dA i.confl) (derivOpp2Val dNegA i.confl))
    (cast (by simp) (p₁.nonAccFourL i A p₂), cast (by simp) (q₁.negNonAccFourR i A q₂))

private def axGenPair : ∀ (A : EssenceFormula P),
    FdeEssenceDeriv w {⟨{A}, {A}⟩} × FdeEssenceDeriv w {⟨{.neg A}, {.neg A}⟩}
  | .var p => (.ax p, .axNeg p)
  | .neg A =>
    let (dA, dNegA) := axGenPair A
    (dNegA, (dA.negNegL A).negNegR A)
  | .non A =>
    let (dA, dNegA) := axGenPair A
    let d₁ : FdeEssenceDeriv w (⟨A ::ₘ {.non A}, 0⟩ ::ₘ 0) :=
      cast (by rw [cons_singleton_swap]) (dA.nonL A)
    let d₂ : FdeEssenceDeriv w (⟨.neg A ::ₘ {.neg (.non A)}, 0⟩ ::ₘ 0) :=
      cast (by rw [cons_singleton_swap]) (dNegA.negNonL A)
    (d₁.nonR A, d₂.negNonR A)
  | .and A B =>
    let (dA, dNegA) := axGenPair A
    let (dB, dNegB) := axGenPair B
    let d₁ : FdeEssenceDeriv w (⟨A ::ₘ B ::ₘ 0, {.and A B}⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) (dA.andR A B dB)
    let d₂ : FdeEssenceDeriv w (⟨{.neg (.and A B)}, .neg A ::ₘ .neg B ::ₘ 0⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) (dNegA.negAndL A B dNegB)
    (d₁.andL A B, d₂.negAndR A B)
  | .or A B =>
    let (dA, dNegA) := axGenPair A
    let (dB, dNegB) := axGenPair B
    let d₁ : FdeEssenceDeriv w (⟨{.or A B}, A ::ₘ B ::ₘ 0⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) (dA.orL A B dB)
    let d₂ : FdeEssenceDeriv w (⟨.neg A ::ₘ .neg B ::ₘ 0, {.neg (.or A B)}⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) (dNegA.negOrR A B dNegB)
    (d₁.orR A B, d₂.negOrL A B)
  | .imp A B =>
    let (dA, dNegA) := axGenPair A
    let (dB, dNegB) := axGenPair B
    let d₁ : FdeEssenceDeriv w (⟨A ::ₘ {.imp A B}, B ::ₘ 0⟩ ::ₘ 0) :=
      cast (by simp [cons_singleton_swap]) (dA.impL A B dB)
    let d₂ : FdeEssenceDeriv w (⟨A ::ₘ .neg B ::ₘ 0, {.neg (.imp A B)}⟩ ::ₘ 0) :=
      cast (by simp [Multiset.singleton_add]) (dA.negImpR A B dNegB)
    (d₁.impR A B, d₂.negImpL A B)
  | .modalI k I A =>
    let (dA, dNegA) := axGenPair A
    axGenModalI k I dA dNegA
  | .modalFour k i A =>
    let (dA, dNegA) := axGenPair A
    axGenModalFour k i dA dNegA

/-- Derived cut-free generalized identity axiom `{A ⇒ A}` for arbitrary formulas
`A : EssenceFormula P`, covering propositional connectives and all 24 essence/accident
modalities (positive and negated). -/
def axGen (A : EssenceFormula P) : FdeEssenceDeriv w {⟨{A}, {A}⟩} :=
  (axGenPair A).1

/-- Any cut-free derivation embeds into the calculus with cut. -/
def weakenCut {H : RestallS5.Hypersequent (EssenceFormula P)} :
    FdeEssenceDeriv false H → FdeEssenceDeriv true H
  | .ax p => .ax p
  | .axNeg p => .axNeg p
  | .ew H₂ d => .ew H₂ d.weakenCut
  | .icL A d => .icL A d.weakenCut
  | .icR A d => .icR A d.weakenCut
  | .cut h _ _ _ => Bool.noConfusion h
  | .merge d => .merge d.weakenCut
  | .nonL A d => .nonL A d.weakenCut
  | .nonR A d => .nonR A d.weakenCut
  | .andL A B d => .andL A B d.weakenCut
  | .andR A B d₁ d₂ => .andR A B d₁.weakenCut d₂.weakenCut
  | .orL A B d₁ d₂ => .orL A B d₁.weakenCut d₂.weakenCut
  | .orR A B d => .orR A B d.weakenCut
  | .impL A B d₁ d₂ => .impL A B d₁.weakenCut d₂.weakenCut
  | .impR A B d => .impR A B d.weakenCut
  | .negAndL A B d₁ d₂ => .negAndL A B d₁.weakenCut d₂.weakenCut
  | .negAndR A B d => .negAndR A B d.weakenCut
  | .negOrL A B d => .negOrL A B d.weakenCut
  | .negOrR A B d₁ d₂ => .negOrR A B d₁.weakenCut d₂.weakenCut
  | .negImpL A B d => .negImpL A B d.weakenCut
  | .negImpR A B d₁ d₂ => .negImpR A B d₁.weakenCut d₂.weakenCut
  | .negNegL A d => .negNegL A d.weakenCut
  | .negNegR A d => .negNegR A d.weakenCut
  | .negNonL A d => .negNonL A d.weakenCut
  | .negNonR A d => .negNonR A d.weakenCut
  | .essIL I A d₁ d₂ => .essIL I A d₁.weakenCut d₂.weakenCut
  | .essIR I A d => .essIR I A d.weakenCut
  | .negEssIL I A d => .negEssIL I A d.weakenCut
  | .negEssIR I A d₁ d₂ => .negEssIR I A d₁.weakenCut d₂.weakenCut
  | .nonEssIL I A d₁ d₂ => .nonEssIL I A d₁.weakenCut d₂.weakenCut
  | .nonEssIR I A d => .nonEssIR I A d.weakenCut
  | .negNonEssIL I A d => .negNonEssIL I A d.weakenCut
  | .negNonEssIR I A d₁ d₂ => .negNonEssIR I A d₁.weakenCut d₂.weakenCut
  | .accIL I A d => .accIL I A d.weakenCut
  | .accIR I A d₁ d₂ => .accIR I A d₁.weakenCut d₂.weakenCut
  | .negAccIL I A d₁ d₂ => .negAccIL I A d₁.weakenCut d₂.weakenCut
  | .negAccIR I A d => .negAccIR I A d.weakenCut
  | .nonAccIL I A d => .nonAccIL I A d.weakenCut
  | .nonAccIR I A d₁ d₂ => .nonAccIR I A d₁.weakenCut d₂.weakenCut
  | .negNonAccIL I A d₁ d₂ => .negNonAccIL I A d₁.weakenCut d₂.weakenCut
  | .negNonAccIR I A d => .negNonAccIR I A d.weakenCut
  | .essFourL i A d₁ d₂ d₃ => .essFourL i A d₁.weakenCut d₂.weakenCut d₃.weakenCut
  | .essFourR i A d₁ d₂ => .essFourR i A d₁.weakenCut d₂.weakenCut
  | .negEssFourL i A d₁ d₂ => .negEssFourL i A d₁.weakenCut d₂.weakenCut
  | .negEssFourR i A d₁ d₂ d₃ => .negEssFourR i A d₁.weakenCut d₂.weakenCut d₃.weakenCut
  | .nonEssFourL i A d₁ d₂ d₃ => .nonEssFourL i A d₁.weakenCut d₂.weakenCut d₃.weakenCut
  | .nonEssFourR i A d₁ d₂ => .nonEssFourR i A d₁.weakenCut d₂.weakenCut
  | .negNonEssFourL i A d₁ d₂ => .negNonEssFourL i A d₁.weakenCut d₂.weakenCut
  | .negNonEssFourR i A d₁ d₂ d₃ => .negNonEssFourR i A d₁.weakenCut d₂.weakenCut d₃.weakenCut
  | .accFourL i A d₁ d₂ => .accFourL i A d₁.weakenCut d₂.weakenCut
  | .accFourR i A d₁ d₂ d₃ => .accFourR i A d₁.weakenCut d₂.weakenCut d₃.weakenCut
  | .negAccFourL i A d₁ d₂ d₃ => .negAccFourL i A d₁.weakenCut d₂.weakenCut d₃.weakenCut
  | .negAccFourR i A d₁ d₂ => .negAccFourR i A d₁.weakenCut d₂.weakenCut
  | .nonAccFourL i A d₁ d₂ => .nonAccFourL i A d₁.weakenCut d₂.weakenCut
  | .nonAccFourR i A d₁ d₂ d₃ => .nonAccFourR i A d₁.weakenCut d₂.weakenCut d₃.weakenCut
  | .negNonAccFourL i A d₁ d₂ d₃ => .negNonAccFourL i A d₁.weakenCut d₂.weakenCut d₃.weakenCut
  | .negNonAccFourR i A d₁ d₂ => .negNonAccFourR i A d₁.weakenCut d₂.weakenCut

end FdeEssenceDeriv

/-! ### Admissible Structural and Additive Provability Rules -/

namespace FdeEssenceProves

variable {P : Type u}

/-- Cut-free provability implies provability with cut. -/
theorem weakenCut {H : RestallS5.Hypersequent (EssenceFormula P)} :
    FdeEssenceProves false H → FdeEssenceProves true H :=
  fun ⟨d⟩ ↦ ⟨d.weakenCut⟩

/-- Transport provability along a hypersequent equality. -/
theorem cast {w : Bool} {H₁ H₂ : RestallS5.Hypersequent (EssenceFormula P)} (h : H₁ = H₂)
    (hp : FdeEssenceProves w H₁) : FdeEssenceProves w H₂ :=
  h ▸ hp

/-- External weakening `(EW)` in `FdeEssenceProves`. -/
theorem ew {w : Bool} {H₁ : RestallS5.Hypersequent (EssenceFormula P)}
    (H₂ : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves w H₁ → FdeEssenceProves w (H₁ + H₂) :=
  fun ⟨d⟩ ↦ ⟨d.ew H₂⟩

/-- Derived internal left weakening `(IW⇒)` in `FdeEssenceProves`. -/
theorem iwL {w : Bool} (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)} :
    FdeEssenceProves w (⟨Γ, Δ⟩ ::ₘ H) → FdeEssenceProves w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) :=
  fun ⟨d⟩ ↦ ⟨d.iwL A⟩

/-- Derived internal right weakening `(⇒IW)` in `FdeEssenceProves`. -/
theorem iwR {w : Bool} (A : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)} :
    FdeEssenceProves w (⟨Γ, Δ⟩ ::ₘ H) → FdeEssenceProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) :=
  fun ⟨d⟩ ↦ ⟨d.iwR A⟩

/-- Derived external contraction `(EC)` in `FdeEssenceProves`. -/
theorem ec {w : Bool} {S : RestallS5.Sequent (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)} :
    FdeEssenceProves w (S ::ₘ S ::ₘ H) → FdeEssenceProves w (S ::ₘ H) :=
  fun ⟨d⟩ ↦ ⟨d.ec⟩

/-- Derived generalized identity axiom `{A ⇒ A}` in `FdeEssenceProves`. -/
theorem axGen (w : Bool) (A : EssenceFormula P) :
    FdeEssenceProves w {⟨{A}, {A}⟩} :=
  ⟨FdeEssenceDeriv.axGen A⟩

/-- External contraction when `S` already occurs in `H`. -/
theorem ec_mem {w : Bool} {S : RestallS5.Sequent (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)} (hS : S ∈ H)
    (h : FdeEssenceProves w (S ::ₘ H)) : FdeEssenceProves w H := by
  obtain ⟨H', rfl⟩ := Multiset.exists_cons_of_mem hS
  obtain ⟨d⟩ := h
  exact ⟨d.ec⟩

/-- Internal left contraction when `A` already occurs in `Γ`. -/
theorem icL_mem {w : Bool} {A : EssenceFormula P} {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)} (hA : A ∈ Γ) :
    FdeEssenceProves w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H) → FdeEssenceProves w (⟨Γ, Δ⟩ ::ₘ H) := by
  rintro ⟨d⟩
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hA
  exact ⟨d.icL A⟩

/-- Internal right contraction when `A` already occurs in `Δ`. -/
theorem icR_mem {w : Bool} {A : EssenceFormula P} {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)} (hA : A ∈ Δ) :
    FdeEssenceProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H) → FdeEssenceProves w (⟨Γ, Δ⟩ ::ₘ H) := by
  rintro ⟨d⟩
  obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hA
  exact ⟨d.icR A⟩

/-- Multiset internal left weakening. -/
theorem iwLMultiset {w : Bool} (L : Multiset (EssenceFormula P))
    {Γ Δ : Multiset (EssenceFormula P)} {H : RestallS5.Hypersequent (EssenceFormula P)} :
    FdeEssenceProves w (⟨Γ, Δ⟩ ::ₘ H) → FdeEssenceProves w (⟨L + Γ, Δ⟩ ::ₘ H) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    intro h
    obtain ⟨d⟩ := ih h
    exact ⟨FdeEssenceDeriv.cast (by simp [Multiset.cons_add]) (d.iwL a)⟩

/-- Multiset internal right weakening. -/
theorem iwRMultiset {w : Bool} (L : Multiset (EssenceFormula P))
    {Γ Δ : Multiset (EssenceFormula P)} {H : RestallS5.Hypersequent (EssenceFormula P)} :
    FdeEssenceProves w (⟨Γ, Δ⟩ ::ₘ H) → FdeEssenceProves w (⟨Γ, L + Δ⟩ ::ₘ H) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    intro h
    obtain ⟨d⟩ := ih h
    exact ⟨FdeEssenceDeriv.cast (by simp [Multiset.cons_add]) (d.iwR a)⟩

/-- Multiset internal left contraction. -/
theorem icL_add {w : Bool} (L : Multiset (EssenceFormula P))
    {Γ Δ : Multiset (EssenceFormula P)} {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h : FdeEssenceProves w (⟨L + L + Γ, Δ⟩ ::ₘ H)) :
    FdeEssenceProves w (⟨L + Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d⟩ := h
  have d₁ : FdeEssenceDeriv w
      (⟨(L.toList : Multiset _) + (L.toList : Multiset _) + Γ, Δ⟩ ::ₘ H) :=
    FdeEssenceDeriv.cast (by simp [Multiset.coe_toList]) d
  exact ⟨FdeEssenceDeriv.cast (by simp [Multiset.coe_toList])
    (FdeEssenceDeriv.icLList L.toList d₁)⟩

/-- Multiset internal right contraction. -/
theorem icR_add {w : Bool} (L : Multiset (EssenceFormula P))
    {Γ Δ : Multiset (EssenceFormula P)} {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h : FdeEssenceProves w (⟨Γ, L + L + Δ⟩ ::ₘ H)) :
    FdeEssenceProves w (⟨Γ, L + Δ⟩ ::ₘ H) := by
  obtain ⟨d⟩ := h
  have d₁ : FdeEssenceDeriv w
      (⟨Γ, (L.toList : Multiset _) + (L.toList : Multiset _) + Δ⟩ ::ₘ H) :=
    FdeEssenceDeriv.cast (by simp [Multiset.coe_toList]) d
  exact ⟨FdeEssenceDeriv.cast (by simp [Multiset.coe_toList])
    (FdeEssenceDeriv.icRList L.toList d₁)⟩

/-- Multiset external contraction for hypersequent summands contained in `H`. -/
theorem ecAdd {w : Bool} {L H : RestallS5.Hypersequent (EssenceFormula P)}
    (hsub : ∀ S ∈ L, S ∈ H) : FdeEssenceProves w (L + H) → FdeEssenceProves w H := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons S L ih =>
    intro h
    exact ih (fun T hT ↦ hsub T (Multiset.mem_cons_of_mem hT))
      (ec_mem (Multiset.mem_add.mpr (Or.inr (hsub S (Multiset.mem_cons_self S L))))
        (by rwa [← Multiset.cons_add]))

/-- Generalized weakening/sub-hypersequent monotonicity: if every component sequent of `H₁` is
included componentwise in some sequent of `H₂`, provability transfers from `H₁` to `H₂`. -/
theorem of_subHyper {w : Bool} {H₁ H₂ : RestallS5.Hypersequent (EssenceFormula P)}
    (hsub : ∀ S₁ ∈ H₁, ∃ S₂ ∈ H₂, S₁.ant ≤ S₂.ant ∧ S₁.suc ≤ S₂.suc)
    (hp : FdeEssenceProves w H₁) : FdeEssenceProves w H₂ := by
  classical
  let f : RestallS5.Sequent (EssenceFormula P) → RestallS5.Sequent (EssenceFormula P) :=
    fun S ↦
      if h : ∃ S₂ ∈ H₂, S.ant ≤ S₂.ant ∧ S.suc ≤ S₂.suc then Classical.choose h else S
  have hstep : ∀ (L G : RestallS5.Hypersequent (EssenceFormula P)),
      (∀ S ∈ L, S.ant ≤ (f S).ant ∧ S.suc ≤ (f S).suc) →
      FdeEssenceProves w (L + G) → FdeEssenceProves w (L.map f + G) := by
    intro L
    induction L using Multiset.induction_on with
    | empty => intro G _ h; simpa using h
    | cons S L ih =>
      intro G hle h
      obtain ⟨L₁, hL₁⟩ := Multiset.le_iff_exists_add.mp (hle S (Multiset.mem_cons_self S L)).1
      obtain ⟨L₂, hL₂⟩ := Multiset.le_iff_exists_add.mp (hle S (Multiset.mem_cons_self S L)).2
      rw [Multiset.cons_add] at h
      have h₁ := iwRMultiset L₂ (iwLMultiset L₁ h)
      rw [add_comm L₁, ← hL₁, add_comm L₂, ← hL₂, ← Multiset.add_cons] at h₁
      simpa [Multiset.add_cons, Multiset.cons_add] using
        ih (f S ::ₘ G) (fun T hT ↦ hle T (Multiset.mem_cons_of_mem hT)) h₁
  have hf : ∀ S ∈ H₁, f S ∈ H₂ ∧ S.ant ≤ (f S).ant ∧ S.suc ≤ (f S).suc := fun S hS ↦ by
    dsimp [f]
    split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd (hsub S hS) h
  obtain ⟨dmap⟩ := (by
    simpa using hstep H₁ 0 (fun S hS ↦ (hf S hS).2) (by simpa using hp) :
      FdeEssenceProves w (H₁.map f))
  refine ecAdd (L := H₁.map f) (fun S hS ↦ ?_) ⟨dmap.ew H₂⟩
  obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.mp hS
  exact (hf T hT).1

private lemma bin_contract {w : Bool} {H : RestallS5.Hypersequent (EssenceFormula P)}
    {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (EssenceFormula P)}
    (h : FdeEssenceProves w (⟨Γ₁ + Γ₁ + Γ₂, Δ₁ + Δ₁ + Δ₂⟩ ::ₘ (H + H))) :
    FdeEssenceProves w (⟨Γ₁ + Γ₂, Δ₁ + Δ₂⟩ ::ₘ H) := by
  rw [← Multiset.cons_add, Multiset.add_comm _ H] at h
  exact icR_add Δ₁ (icL_add Γ₁ (ecAdd (L := H) (fun _ ↦ Multiset.mem_cons_of_mem) h))

/-- Additive/contracted right conjunction rule `(⇒∧)` in `FdeEssenceProves`. -/
theorem andR_add {w : Bool} (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : FdeEssenceProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : FdeEssenceProves w (⟨Γ, B ::ₘ Δ⟩ ::ₘ H)) :
    FdeEssenceProves w (⟨Γ, .and A B ::ₘ Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeEssenceProves w (⟨Γ + Γ + 0, Δ + Δ + {.and A B}⟩ ::ₘ (H + H)) := by
    have h' : FdeEssenceProves w _ := ⟨d₁.andR A B d₂⟩
    rwa [Multiset.add_zero (Γ + Γ), Multiset.add_comm (Δ + Δ), Multiset.singleton_add]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_zero Γ, Multiset.add_comm Δ, Multiset.singleton_add] at h₄

/-- Additive/contracted left disjunction rule `(∨⇒)` in `FdeEssenceProves`. -/
theorem orL_add {w : Bool} (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : FdeEssenceProves w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeEssenceProves w (⟨B ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeEssenceProves w (⟨.or A B ::ₘ Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeEssenceProves w (⟨Γ + Γ + {.or A B}, Δ + Δ + 0⟩ ::ₘ (H + H)) := by
    have h' : FdeEssenceProves w _ := ⟨d₁.orL A B d₂⟩
    rwa [Multiset.add_comm (Γ + Γ), Multiset.singleton_add, Multiset.add_zero (Δ + Δ)]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_comm Γ, Multiset.singleton_add, Multiset.add_zero Δ] at h₄

/-- Additive/contracted left implication rule `(→⇒)` in `FdeEssenceProves`. -/
theorem impL_add {w : Bool} (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : FdeEssenceProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : FdeEssenceProves w (⟨B ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeEssenceProves w (⟨.imp A B ::ₘ Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeEssenceProves w (⟨Γ + Γ + {.imp A B}, Δ + Δ + 0⟩ ::ₘ (H + H)) := by
    have h' : FdeEssenceProves w _ := ⟨d₁.impL A B d₂⟩
    rwa [Multiset.add_comm (Γ + Γ), Multiset.singleton_add, Multiset.add_zero (Δ + Δ)]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_comm Γ, Multiset.singleton_add, Multiset.add_zero Δ] at h₄

/-- Additive/contracted negated left conjunction rule `(¬∧⇒)` in `FdeEssenceProves`. -/
theorem negAndL_add {w : Bool} (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : FdeEssenceProves w (⟨.neg A ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : FdeEssenceProves w (⟨.neg B ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeEssenceProves w (⟨.neg (.and A B) ::ₘ Γ, Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeEssenceProves w (⟨Γ + Γ + {.neg (.and A B)}, Δ + Δ + 0⟩ ::ₘ (H + H)) := by
    have h' : FdeEssenceProves w _ := ⟨d₁.negAndL A B d₂⟩
    rwa [Multiset.add_comm (Γ + Γ), Multiset.singleton_add, Multiset.add_zero (Δ + Δ)]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_comm Γ, Multiset.singleton_add, Multiset.add_zero Δ] at h₄

/-- Additive/contracted negated right disjunction rule `(⇒¬∨)` in `FdeEssenceProves`. -/
theorem negOrR_add {w : Bool} (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : FdeEssenceProves w (⟨Γ, .neg A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : FdeEssenceProves w (⟨Γ, .neg B ::ₘ Δ⟩ ::ₘ H)) :
    FdeEssenceProves w (⟨Γ, .neg (.or A B) ::ₘ Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeEssenceProves w (⟨Γ + Γ + 0, Δ + Δ + {.neg (.or A B)}⟩ ::ₘ (H + H)) := by
    have h' : FdeEssenceProves w _ := ⟨d₁.negOrR A B d₂⟩
    rwa [Multiset.add_zero (Γ + Γ), Multiset.add_comm (Δ + Δ), Multiset.singleton_add]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_zero Γ, Multiset.add_comm Δ, Multiset.singleton_add] at h₄

/-- Additive/contracted negated right implication rule `(⇒¬→)` in `FdeEssenceProves`. -/
theorem negImpR_add {w : Bool} (A B : EssenceFormula P) {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : FdeEssenceProves w (⟨Γ, A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : FdeEssenceProves w (⟨Γ, .neg B ::ₘ Δ⟩ ::ₘ H)) :
    FdeEssenceProves w (⟨Γ, .neg (.imp A B) ::ₘ Δ⟩ ::ₘ H) := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  have h₃ : FdeEssenceProves w (⟨Γ + Γ + 0, Δ + Δ + {.neg (.imp A B)}⟩ ::ₘ (H + H)) := by
    have h' : FdeEssenceProves w _ := ⟨d₁.negImpR A B d₂⟩
    rwa [Multiset.add_zero (Γ + Γ), Multiset.add_comm (Δ + Δ), Multiset.singleton_add]
  have h₄ := bin_contract h₃
  rwa [Multiset.add_zero Γ, Multiset.add_comm Δ, Multiset.singleton_add] at h₄

end FdeEssenceProves

/-! ### Representative Named Modal Rules and Template Verification -/

namespace FdeEssenceDeriv

section NamedModalRules

variable {P : Type u} {w : Bool} {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
  {H G : RestallS5.Hypersequent (EssenceFormula P)}
  {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}

/-- Named Group-1 rule $(\circ_T\Rightarrow)$. -/
def essTL (A : EssenceFormula P) (d₁ : FdeEssenceDeriv w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H))
    (d₂ : FdeEssenceDeriv w (⟨Θ, A ::ₘ Λ⟩ ::ₘ G)) :
    FdeEssenceDeriv w (⟨.modalI .ess .pos A ::ₘ Θ, Λ⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ (H + G)) :=
  (cast (by simp) d₁).essIL .pos A (cast (by simp) d₂)

/-- Named Group-1 rule $(\Rightarrow\circ_T)$. -/
def essTR (A : EssenceFormula P)
    (d : FdeEssenceDeriv w (⟨0, {A}⟩ ::ₘ ⟨A ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeEssenceDeriv w (⟨Γ, .modalI .ess .pos A ::ₘ Δ⟩ ::ₘ H) :=
  (cast (by simp) d).essIR .pos A

private lemma supportIndex_dual_pos : SupportIndex.pos.dual = .neg := rfl
private lemma supportIndex_dual_neg : SupportIndex.neg.dual = .pos := rfl

/-- Named Group-1 rule $(\neg\circ_T\Rightarrow)$. -/
def negEssTL (A : EssenceFormula P)
    (d : FdeEssenceDeriv w (⟨{.neg A}, 0⟩ ::ₘ ⟨A ::ₘ Γ, Δ⟩ ::ₘ H)) :
    FdeEssenceDeriv w (⟨.neg (.modalI .ess .pos A) ::ₘ Γ, Δ⟩ ::ₘ H) :=
  (cast (by simp [supportIndex_dual_pos]) d).negEssIL .pos A

/-- Named Group-1 rule $(\widetilde{\circ}_T\Rightarrow)$. -/
def nonEssTL (A : EssenceFormula P) (d₁ : FdeEssenceDeriv w (⟨A ::ₘ Γ, Δ⟩ ::ₘ H))
    (d₂ : FdeEssenceDeriv w (⟨Θ, A ::ₘ Λ⟩ ::ₘ G)) :
    FdeEssenceDeriv w (⟨.modalI .nonEss .pos A ::ₘ Γ, Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ (H + G)) :=
  (cast (by simp) d₁).nonEssIL .pos A (cast (by simp) d₂)

/-- Named Group-1 rule $(\Rightarrow\widetilde{\circ}_T)$. -/
def nonEssTR (A : EssenceFormula P)
    (d : FdeEssenceDeriv w (⟨Γ, A ::ₘ Δ⟩ ::ₘ ⟨{A}, 0⟩ ::ₘ H)) :
    FdeEssenceDeriv w (⟨Γ, .modalI .nonEss .pos A ::ₘ Δ⟩ ::ₘ H) :=
  (cast (by simp) d).nonEssIR .pos A

/-- Named Group-1 rule $(\Rightarrow\neg\widetilde{\circ}_F)$. -/
def negNonEssFR (A : EssenceFormula P) (d₁ : FdeEssenceDeriv w (⟨.neg A ::ₘ Γ, Δ⟩ ::ₘ H))
    (d₂ : FdeEssenceDeriv w (⟨A ::ₘ Θ, Λ⟩ ::ₘ G)) :
    FdeEssenceDeriv w (⟨Γ, .neg (.modalI .nonEss .neg A) ::ₘ Δ⟩ ::ₘ ⟨Θ, Λ⟩ ::ₘ (H + G)) :=
  (cast (by simp) d₁).negNonEssIR .neg A (cast (by simp [supportIndex_dual_neg]) d₂)

/-- Named Group-2 rule $(\circ_t\Rightarrow)$. -/
def essFourTL (A : EssenceFormula P)
    (d₁ : FdeEssenceDeriv w (⟨A ::ₘ S₁.ant, .neg A ::ₘ S₁.suc⟩ ::ₘ H))
    (d₂ : FdeEssenceDeriv w (⟨S₂.ant, A ::ₘ S₂.suc⟩ ::ₘ G))
    (d₃ : FdeEssenceDeriv w (⟨.neg A ::ₘ S₂.ant, S₂.suc⟩ ::ₘ G)) :
    FdeEssenceDeriv w (⟨.modalFour .ess .t A ::ₘ S₂.ant, S₂.suc⟩ ::ₘ S₁ ::ₘ (H + G)) :=
  d₁.essFourL .t A d₂ d₃

/-- Named Group-2 rule $(\Rightarrow\circ_t)$. -/
def essFourTR (A : EssenceFormula P)
    (d₁ : FdeEssenceDeriv w (⟨0, {A}⟩ ::ₘ ⟨A ::ₘ S₁.ant, .neg A ::ₘ S₁.suc⟩ ::ₘ H))
    (d₂ : FdeEssenceDeriv w (⟨{.neg A}, 0⟩ ::ₘ ⟨A ::ₘ S₁.ant, .neg A ::ₘ S₁.suc⟩ ::ₘ G)) :
    FdeEssenceDeriv w (⟨S₁.ant, .modalFour .ess .t A ::ₘ S₁.suc⟩ ::ₘ (H + G)) :=
  d₁.essFourR .t A d₂

/-- Named Group-2 rule $(\neg\circ_b\Rightarrow)$. -/
def negEssFourBL (A : EssenceFormula P)
    (d₁ : FdeEssenceDeriv w (⟨{A}, 0⟩ ::ₘ ⟨A ::ₘ .neg A ::ₘ S₁.ant, S₁.suc⟩ ::ₘ H))
    (d₂ : FdeEssenceDeriv w (⟨{.neg A}, 0⟩ ::ₘ ⟨A ::ₘ .neg A ::ₘ S₁.ant, S₁.suc⟩ ::ₘ G)) :
    FdeEssenceDeriv w (⟨.neg (.modalFour .ess .b A) ::ₘ S₁.ant, S₁.suc⟩ ::ₘ (H + G)) :=
  d₁.negEssFourL .b A d₂

/-- Named Group-2 rule $(\Rightarrow\neg\circ_b)$. -/
def negEssFourBR (A : EssenceFormula P)
    (d₁ : FdeEssenceDeriv w (⟨S₁.ant, A ::ₘ .neg A ::ₘ S₁.suc⟩ ::ₘ H))
    (d₂ : FdeEssenceDeriv w (⟨S₂.ant, A ::ₘ S₂.suc⟩ ::ₘ G))
    (d₃ : FdeEssenceDeriv w (⟨S₂.ant, .neg A ::ₘ S₂.suc⟩ ::ₘ G)) :
    FdeEssenceDeriv w (⟨S₂.ant, .neg (.modalFour .ess .b A) ::ₘ S₂.suc⟩ ::ₘ S₁ ::ₘ (H + G)) :=
  d₁.negEssFourR .b A d₂ d₃

/-- Named Group-2 rule $(\circ_f\Rightarrow)$ matching the TeX premise order `(S₂, ¬A)` before
`(A, S₂)`. -/
def essFourFL (A : EssenceFormula P)
    (d₁ : FdeEssenceDeriv w (⟨.neg A ::ₘ S₁.ant, A ::ₘ S₁.suc⟩ ::ₘ H))
    (d₂ : FdeEssenceDeriv w (⟨S₂.ant, .neg A ::ₘ S₂.suc⟩ ::ₘ G))
    (d₃ : FdeEssenceDeriv w (⟨A ::ₘ S₂.ant, S₂.suc⟩ ::ₘ G)) :
    FdeEssenceDeriv w (⟨.modalFour .ess .f A ::ₘ S₂.ant, S₂.suc⟩ ::ₘ S₁ ::ₘ (H + G)) :=
  d₁.essFourL .f A d₃ d₂

end NamedModalRules

end FdeEssenceDeriv

/-- Verification of the concrete Group-1 support instantiations and Group-2 `addVal` /
opposite-signed `addSigned` sequent templates across all four values `{t, b, n, f}` and
conflation `{t, n, b, f}`. -/
theorem group1_group2_sequent_templates {P : Type u} (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    (A.atSupport .pos = A ∧ A.atSupport SupportIndex.pos.dual = .neg A ∧
      A.atSupport .neg = .neg A ∧ A.atSupport SupportIndex.neg.dual = A) ∧
    (EssenceSequent.addVal .t A S = ⟨A ::ₘ S.ant, .neg A ::ₘ S.suc⟩ ∧
      EssenceSequent.addVal .b A S = ⟨A ::ₘ .neg A ::ₘ S.ant, S.suc⟩ ∧
      EssenceSequent.addVal .n A S = ⟨S.ant, A ::ₘ .neg A ::ₘ S.suc⟩ ∧
      EssenceSequent.addVal .f A S = ⟨.neg A ::ₘ S.ant, A ::ₘ S.suc⟩) ∧
    (EssenceSequent.addSigned (!BelnapFour.t.toBoolPair.1) A S = ⟨S.ant, A ::ₘ S.suc⟩ ∧
      EssenceSequent.addSigned (!BelnapFour.t.toBoolPair.2) (.neg A) S =
        ⟨.neg A ::ₘ S.ant, S.suc⟩ ∧
      EssenceSequent.addSigned (!BelnapFour.b.toBoolPair.1) A S = ⟨S.ant, A ::ₘ S.suc⟩ ∧
      EssenceSequent.addSigned (!BelnapFour.b.toBoolPair.2) (.neg A) S =
        ⟨S.ant, .neg A ::ₘ S.suc⟩ ∧
      EssenceSequent.addSigned (!BelnapFour.n.toBoolPair.1) A S = ⟨A ::ₘ S.ant, S.suc⟩ ∧
      EssenceSequent.addSigned (!BelnapFour.n.toBoolPair.2) (.neg A) S =
        ⟨.neg A ::ₘ S.ant, S.suc⟩ ∧
      EssenceSequent.addSigned (!BelnapFour.f.toBoolPair.1) A S = ⟨A ::ₘ S.ant, S.suc⟩ ∧
      EssenceSequent.addSigned (!BelnapFour.f.toBoolPair.2) (.neg A) S =
        ⟨S.ant, .neg A ::ₘ S.suc⟩) ∧
    (BelnapFour.t.confl = .t ∧ BelnapFour.b.confl = .n ∧
      BelnapFour.n.confl = .b ∧ BelnapFour.f.confl = .f) := by
  simp [FdeEssenceDeriv.supportIndex_dual_pos, FdeEssenceDeriv.supportIndex_dual_neg]

end Papers.arxiv_2610_08323

