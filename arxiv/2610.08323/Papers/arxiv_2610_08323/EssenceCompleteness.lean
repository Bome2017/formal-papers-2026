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

public import Papers.arxiv_2610_08323.EssenceCalculus

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-!
# Soundness, Completeness, and Cut Admissibility of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$

This module proves direct soundness, syntactic subformula closure, cut-free completeness via
finite subset-maximal unprovable hypersequents, semantic cut admissibility (`CutAdm2`), and
direct soundness/completeness for Petrukhin's hypersequent calculus
$\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Direct Soundness**: `FdeEssenceDeriv.sound_in`, `FdeEssenceDeriv.sound`,
  `FdeEssenceProves.sound`, and `FdeEssenceProves.not_proves_empty`, covering all 25
  propositional/structural rules, 32 Group-1 rules ($\star_I$), and 64 Group-2 rules ($\star_i$).
- **Subformula Closure**: `EssenceFormula.subformulas` and `EssenceFormula.Hyper.subformulas`,
  closing over both `X` and `.neg X` at every non-`.neg` constructor (and child `.neg A`) so that
  both `A` and `.neg A` remain available for every modal and negated connective.
- **Cut-Free Completeness & Cut Admissibility**: `EssenceFormula.Hyper.Valid.cutFreeProves`,
  `EssenceFormula.Valid.cutFreeProves`, `FdeEssenceProves.cut_admissible` (Theorem 6),
  `fdeEssence_proves_iff_valid`, and `fdeEssence_sound_and_complete` (Theorem 8).

## Main declarations

- `Papers.arxiv_2610_08323.FdeEssenceDeriv.sound_in`, `FdeEssenceDeriv.sound`,
  `FdeEssenceProves.sound`, `FdeEssenceProves.not_proves_empty`.
- `Papers.arxiv_2610_08323.EssenceFormula.subformulas`,
  `Papers.arxiv_2610_08323.EssenceFormula.Hyper.subformulas`.
- `Papers.arxiv_2610_08323.EssenceFormula.Hyper.Valid.cutFreeProves`,
  `Papers.arxiv_2610_08323.EssenceFormula.Valid.cutFreeProves`.
- `Papers.arxiv_2610_08323.FdeEssenceProves.cut_admissible`,
  `Papers.arxiv_2610_08323.fdeEssence_proves_iff_valid`,
  `Papers.arxiv_2610_08323.fdeEssence_sound_and_complete`.

## Source correspondence

- `Essense.tex` (Def 3.4, L471–754): `FdeEssenceDeriv.sound_in`,
  `FdeEssenceDeriv.sound`, `FdeEssenceProves.sound`, `FdeEssenceProves.not_proves_empty`.
- `Essense.tex` (Theorem 6 `Cut admissibility`, L1253–1258):
  `FdeEssenceProves.cut_admissible`.
- `Essense.tex` (Theorem 8 `\label{FDES5EASoundCompl}`,
  L1340–1345): `fdeEssence_proves_iff_valid`, `fdeEssence_sound_and_complete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08323

universe u w

/-! ### Direct Soundness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ -/

section Soundness

variable {P : Type u}

private lemma sequent_holdsIn_iff {W : Type w} (val : P → W → BelnapFour)
    (S : RestallS5.Sequent (EssenceFormula P)) : EssenceFormula.Sequent.HoldsIn val S ↔
      ∀ w : W, (∀ A ∈ S.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S.suc, (B.eval val w).IsDesignated := by
  simp [EssenceFormula.Sequent.holdsIn_iff, EssenceFormula.Sequent.holdsAt_iff]

private lemma holdsIn_cons {W : Type w} (val : P → W → BelnapFour)
    (S : RestallS5.Sequent (EssenceFormula P)) (H : RestallS5.Hypersequent (EssenceFormula P)) :
    EssenceFormula.Hyper.HoldsIn val (S ::ₘ H) ↔
      EssenceFormula.Sequent.HoldsIn val S ∨ EssenceFormula.Hyper.HoldsIn val H := by
  simp [EssenceFormula.Hyper.holdsIn_iff]

private lemma holdsIn_add {W : Type w} (val : P → W → BelnapFour)
    (H₁ H₂ : RestallS5.Hypersequent (EssenceFormula P)) :
    EssenceFormula.Hyper.HoldsIn val (H₁ + H₂) ↔
      EssenceFormula.Hyper.HoldsIn val H₁ ∨ EssenceFormula.Hyper.HoldsIn val H₂ := by
  simp [EssenceFormula.Hyper.holdsIn_iff, Multiset.mem_add, or_and_right, exists_or]

private lemma sound_step1 {W : Type w} {val : P → W → BelnapFour}
    {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)} {H : RestallS5.Hypersequent (EssenceFormula P)}
    (ih : EssenceFormula.Hyper.HoldsIn val (S₁ ::ₘ H))
    (f : (∀ w : W, (∀ A ∈ S₁.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S₁.suc, (B.eval val w).IsDesignated) →
      ∀ w : W, (∀ A ∈ S₂.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S₂.suc, (B.eval val w).IsDesignated) :
    EssenceFormula.Hyper.HoldsIn val (S₂ ::ₘ H) := by
  rw [holdsIn_cons, sequent_holdsIn_iff] at ih ⊢; exact ih.imp_left f

private lemma sound_split2 {W : Type w} {val : P → W → BelnapFour}
    {S₁ S₂ S : RestallS5.Sequent (EssenceFormula P)}
    {H G : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : EssenceFormula.Hyper.HoldsIn val (S₁ ::ₘ H))
    (h₂ : EssenceFormula.Hyper.HoldsIn val (S₂ ::ₘ G))
    (f : (∀ w : W, (∀ A ∈ S₁.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S₁.suc, (B.eval val w).IsDesignated) →
      (∀ w : W, (∀ A ∈ S₂.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S₂.suc, (B.eval val w).IsDesignated) →
      ∀ w : W, (∀ A ∈ S.ant, (A.eval val w).IsDesignated) →
        ∃ B ∈ S.suc, (B.eval val w).IsDesignated) :
    EssenceFormula.Hyper.HoldsIn val (S ::ₘ (H + G)) := by
  rw [holdsIn_cons, sequent_holdsIn_iff] at h₁ h₂
  rw [holdsIn_cons, holdsIn_add, sequent_holdsIn_iff]
  exact h₁.elim (fun h₁ ↦ h₂.elim (fun h₂ ↦ Or.inl (f h₁ h₂)) (fun hG ↦ Or.inr (Or.inr hG)))
    fun hH ↦ Or.inr (Or.inl hH)

private lemma sound_split_suc {W : Type w} {val : P → W → BelnapFour}
    {A B C : EssenceFormula P} {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
    {H G : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : EssenceFormula.Hyper.HoldsIn val (⟨Γ, A ::ₘ Δ⟩ ::ₘ H))
    (h₂ : EssenceFormula.Hyper.HoldsIn val (⟨Θ, B ::ₘ Λ⟩ ::ₘ G))
    (hf : ∀ w : W, (A.eval val w).IsDesignated → (B.eval val w).IsDesignated →
      (C.eval val w).IsDesignated) :
    EssenceFormula.Hyper.HoldsIn val (⟨Γ + Θ, C ::ₘ (Δ + Λ)⟩ ::ₘ (H + G)) := by
  refine sound_split2 h₁ h₂ fun h₁' h₂' w hw ↦ ?_
  obtain ⟨X, hX, hx⟩ := h₁' w fun Z hZ ↦ hw Z (Multiset.mem_add.mpr (Or.inl hZ))
  obtain ⟨Y, hY, hy⟩ := h₂' w fun Z hZ ↦ hw Z (Multiset.mem_add.mpr (Or.inr hZ))
  rcases Multiset.mem_cons.mp hX with rfl | hX
  · exact (Multiset.mem_cons.mp hY).elim
      (fun e ↦ ⟨C, Multiset.mem_cons_self _ _, hf w hx (e ▸ hy)⟩)
      fun hY ↦ ⟨Y, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hY)), hy⟩
  · exact ⟨X, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hX)), hx⟩

private lemma sound_split_ant {W : Type w} {val : P → W → BelnapFour}
    {A B C : EssenceFormula P} {Γ Δ Θ Λ : Multiset (EssenceFormula P)}
    {H G : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : EssenceFormula.Hyper.HoldsIn val (⟨A ::ₘ Γ, Δ⟩ ::ₘ H))
    (h₂ : EssenceFormula.Hyper.HoldsIn val (⟨B ::ₘ Θ, Λ⟩ ::ₘ G))
    (hf : ∀ w : W, (C.eval val w).IsDesignated →
      (A.eval val w).IsDesignated ∨ (B.eval val w).IsDesignated) :
    EssenceFormula.Hyper.HoldsIn val (⟨C ::ₘ (Γ + Θ), Δ + Λ⟩ ::ₘ (H + G)) := by
  refine sound_split2 h₁ h₂ fun h₁' h₂' w hw ↦ ?_
  rcases hf w (hw C (Multiset.mem_cons_self _ _)) with hA | hB
  · obtain ⟨X, hX, hx⟩ := h₁' w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hA)
      fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h)))
    exact ⟨X, Multiset.mem_add.mpr (Or.inl hX), hx⟩
  · obtain ⟨Y, hY, hy⟩ := h₂' w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hB)
      fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
    exact ⟨Y, Multiset.mem_add.mpr (Or.inr hY), hy⟩

private lemma not_holdsAt_zero {W : Type w} (val : P → W → BelnapFour) (w : W) :
    ¬EssenceFormula.Sequent.HoldsAt val w (⟨0, 0⟩ : RestallS5.Sequent (EssenceFormula P)) := by
  intro h
  obtain ⟨B, hB, _⟩ := EssenceFormula.Sequent.holdsAt_iff.mp h
    fun A hA ↦ False.elim (Multiset.notMem_zero A hA)
  exact Multiset.notMem_zero B hB

private lemma holdsAt_addSigned_atSupport {W : Type w} (val : P → W → BelnapFour) (w : W)
    (b : Bool) (J : SupportIndex) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    EssenceFormula.Sequent.HoldsAt val w (EssenceSequent.addSigned b (A.atSupport J) S) ↔
      ((J.holds (A.eval val w) ↔ b = true) → EssenceFormula.Sequent.HoldsAt val w S) := by
  rw [EssenceSequent.holdsAt_addSigned, EssenceFormula.isDesignated_atSupport_iff]

private abbrev polProp (b : Bool) (P : Prop) : Prop :=
  match b with | true => P | false => ¬P

private abbrev notPolProp (b : Bool) (P : Prop) : Prop :=
  match b with | true => ¬P | false => P

private lemma pol_iff_match (P : Prop) (b : Bool) : (P ↔ b = true) ↔ polProp b P := by
  cases b <;> simp

private lemma not_pol_iff_match (P : Prop) (b : Bool) : ¬(P ↔ b = true) ↔ notPolProp b P := by
  cases b <;> simp

private lemma not_imp_forall {W : Type w} {P : Prop} {Q : W → Prop} (h : ¬(P → ∀ y, Q y)) :
    P ∧ ∃ y, ¬Q y := by rwa [Classical.not_imp, not_forall] at h

private lemma not_imp_forall_not {W : Type w} {P : Prop} {Q : W → Prop} (h : ¬(P → ∀ y, ¬Q y)) :
    P ∧ ∃ y, Q y := by
  rw [Classical.not_imp, not_forall] at h; exact ⟨h.1, h.2.imp fun _ ↦ not_not.mp⟩

private lemma not_imp_forall_not_mpr {W : Type w} {P : Prop} {Q : W → Prop} (h : P ∧ ∃ y, Q y) :
    ¬(P → ∀ y, ¬Q y) := fun hp ↦ let ⟨y, hy⟩ := h.2; hp h.1 y hy

private lemma sound_g1_split {W : Type w} {val : P → W → BelnapFour}
    (b₁ b₂ bF : Bool) (J₁ J₂ : SupportIndex) {A F : EssenceFormula P}
    {Γ Δ Θ Λ : Multiset (EssenceFormula P)} {H G : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned b₁ (A.atSupport J₁) ⟨Γ, Δ⟩ ::ₘ H))
    (h₂ : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned b₂ (A.atSupport J₂) ⟨Θ, Λ⟩ ::ₘ G))
    (hf : ∀ w : W, (∃ y : W, notPolProp b₁ (J₁.holds (A.eval val y))) →
      polProp bF (F.eval val w).IsDesignated → notPolProp b₂ (J₂.holds (A.eval val w)) →
      False) :
    EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned bF F ⟨Θ, Λ⟩ ::ₘ ⟨Γ, Δ⟩ ::ₘ (H + G)) := by
  rw [holdsIn_cons] at h₁ h₂; rw [holdsIn_cons, holdsIn_cons, holdsIn_add]
  rcases h₁ with h₁ | hH; swap; · exact Or.inr (Or.inr (Or.inl hH))
  rcases h₂ with h₂ | hG; swap; · exact Or.inr (Or.inr (Or.inr hG))
  classical by_cases hS₁ : EssenceFormula.Sequent.HoldsIn val ⟨Γ, Δ⟩
  · exact Or.inr (Or.inl hS₁)
  · simp only [EssenceFormula.Sequent.holdsIn_iff, not_forall] at h₁ h₂ hS₁
    obtain ⟨y₀, hy₀⟩ := hS₁
    have hy_neg : notPolProp b₁ (J₁.holds (A.eval val y₀)) := (not_pol_iff_match _ b₁).mp
      fun hy ↦ hy₀ ((holdsAt_addSigned_atSupport val y₀ b₁ J₁ A ⟨Γ, Δ⟩).mp (h₁ y₀) hy)
    refine Or.inl (EssenceFormula.Sequent.holdsIn_iff.mpr fun w ↦
      (EssenceSequent.holdsAt_addSigned val w bF F ⟨Θ, Λ⟩).mpr fun hw ↦
        (holdsAt_addSigned_atSupport val w b₂ J₂ A ⟨Θ, Λ⟩).mp (h₂ w) ((pol_iff_match _ b₂).mpr
          (Classical.byContradiction fun hn ↦ hf w ⟨y₀, hy_neg⟩ ((pol_iff_match _ bF).mp hw)
            (by cases b₂ <;> simpa using hn))))

private lemma sound_g1_one {W : Type w} {val : P → W → BelnapFour}
    (b₁ b₂ bF : Bool) (J₁ J₂ : SupportIndex) {A F : EssenceFormula P}
    {Γ Δ : Multiset (EssenceFormula P)} {H : RestallS5.Hypersequent (EssenceFormula P)}
    (h : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned b₁ (A.atSupport J₁) ⟨0, 0⟩ ::ₘ
        EssenceSequent.addSigned b₂ (A.atSupport J₂) ⟨Γ, Δ⟩ ::ₘ H))
    (hf : ∀ w : W, polProp bF (F.eval val w).IsDesignated →
      polProp b₂ (J₂.holds (A.eval val w)) ∧ ∃ y : W, polProp b₁ (J₁.holds (A.eval val y))) :
    EssenceFormula.Hyper.HoldsIn val (EssenceSequent.addSigned bF F ⟨Γ, Δ⟩ ::ₘ H) := by
  rw [holdsIn_cons, holdsIn_cons] at h; rw [holdsIn_cons]
  rcases h with h₁ | h₂ | hH
  · simp only [EssenceFormula.Sequent.holdsIn_iff] at h₁ ⊢
    refine Or.inl fun w ↦ (EssenceSequent.holdsAt_addSigned val w bF F ⟨Γ, Δ⟩).mpr fun hw ↦ ?_
    obtain ⟨_, y, hy⟩ := hf w ((pol_iff_match _ bF).mp hw)
    exact False.elim (not_holdsAt_zero val y
      ((holdsAt_addSigned_atSupport val y b₁ J₁ A ⟨0, 0⟩).mp (h₁ y) ((pol_iff_match _ b₁).mpr hy)))
  · simp only [EssenceFormula.Sequent.holdsIn_iff] at h₂ ⊢
    exact Or.inl fun w ↦ (EssenceSequent.holdsAt_addSigned val w bF F ⟨Γ, Δ⟩).mpr fun hw ↦
      (holdsAt_addSigned_atSupport val w b₂ J₂ A ⟨Γ, Δ⟩).mp (h₂ w)
        ((pol_iff_match _ b₂).mpr (hf w ((pol_iff_match _ bF).mp hw)).1)
  · exact Or.inr hH

private lemma sound_g2_split {W : Type w} {val : P → W → BelnapFour}
    (j k : BelnapFour) (bF : Bool) {A F : EssenceFormula P}
    {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}
    {H G : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : EssenceFormula.Hyper.HoldsIn val (EssenceSequent.addVal j A S₁ ::ₘ H))
    (h₂ : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned (!k.toBoolPair.1) A S₂ ::ₘ G))
    (h₃ : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned (!k.toBoolPair.2) (.neg A) S₂ ::ₘ G))
    (hf : ∀ w : W, (∃ y : W, A.eval val y ≠ j) →
      polProp bF (F.eval val w).IsDesignated → A.eval val w ≠ k) :
    EssenceFormula.Hyper.HoldsIn val (EssenceSequent.addSigned bF F S₂ ::ₘ S₁ ::ₘ (H + G)) := by
  rw [holdsIn_cons] at h₁ h₂ h₃; rw [holdsIn_cons, holdsIn_cons, holdsIn_add]
  rcases h₁ with h₁ | hH; swap; · exact Or.inr (Or.inr (Or.inl hH))
  rcases h₂ with h₂ | hG; swap; · exact Or.inr (Or.inr (Or.inr hG))
  rcases h₃ with h₃ | hG; swap; · exact Or.inr (Or.inr (Or.inr hG))
  classical by_cases hS₁ : EssenceFormula.Sequent.HoldsIn val S₁
  · exact Or.inr (Or.inl hS₁)
  · simp only [EssenceFormula.Sequent.holdsIn_iff, not_forall] at h₁ h₂ h₃ hS₁
    obtain ⟨y₀, hy₀⟩ := hS₁
    have hy_neq : A.eval val y₀ ≠ j :=
      fun hy ↦ hy₀ ((EssenceSequent.holdsAt_addVal val y₀ j A S₁).mp (h₁ y₀) hy)
    refine Or.inl (EssenceFormula.Sequent.holdsIn_iff.mpr fun w ↦
      (EssenceSequent.holdsAt_addSigned val w bF F S₂).mpr fun hw ↦
        (EssenceSequent.holdsAt_addSigned_opp val w k A S₂).mp ⟨h₂ w, h₃ w⟩
          (hf w ⟨y₀, hy_neq⟩ ((pol_iff_match _ bF).mp hw)))

private lemma sound_g2_split_non {W : Type w} {val : P → W → BelnapFour}
    (j k : BelnapFour) (bF : Bool) {A F : EssenceFormula P}
    {S₁ S₂ : RestallS5.Sequent (EssenceFormula P)}
    {H G : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : EssenceFormula.Hyper.HoldsIn val (EssenceSequent.addVal j A S₁ ::ₘ H))
    (h₂ : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned (!k.toBoolPair.1) A S₂ ::ₘ G))
    (h₃ : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned (!k.toBoolPair.2) (.neg A) S₂ ::ₘ G))
    (hf : ∀ w : W, (∃ y : W, A.eval val y = k) →
      polProp bF (F.eval val w).IsDesignated → A.eval val w ≠ j → False) :
    EssenceFormula.Hyper.HoldsIn val (EssenceSequent.addSigned bF F S₁ ::ₘ S₂ ::ₘ (H + G)) := by
  rw [holdsIn_cons] at h₁ h₂ h₃; rw [holdsIn_cons, holdsIn_cons, holdsIn_add]
  rcases h₁ with h₁ | hH; swap; · exact Or.inr (Or.inr (Or.inl hH))
  rcases h₂ with h₂ | hG; swap; · exact Or.inr (Or.inr (Or.inr hG))
  rcases h₃ with h₃ | hG; swap; · exact Or.inr (Or.inr (Or.inr hG))
  classical by_cases hS₂ : EssenceFormula.Sequent.HoldsIn val S₂
  · exact Or.inr (Or.inl hS₂)
  · simp only [EssenceFormula.Sequent.holdsIn_iff, not_forall] at h₁ h₂ h₃ hS₂
    obtain ⟨y₀, hy₀⟩ := hS₂
    have hy_eq : A.eval val y₀ = k := Classical.byContradiction fun hne ↦
      hy₀ ((EssenceSequent.holdsAt_addSigned_opp val y₀ k A S₂).mp ⟨h₂ y₀, h₃ y₀⟩ hne)
    refine Or.inl (EssenceFormula.Sequent.holdsIn_iff.mpr fun w ↦
      (EssenceSequent.holdsAt_addSigned val w bF F S₁).mpr fun hw ↦
        (EssenceSequent.holdsAt_addVal val w j A S₁).mp (h₁ w)
          (Classical.byContradiction (hf w ⟨y₀, hy_eq⟩ ((pol_iff_match _ bF).mp hw))))

private lemma sound_g2_oneA {W : Type w} {val : P → W → BelnapFour}
    (j k : BelnapFour) (bF : Bool) {A F : EssenceFormula P}
    {S : RestallS5.Sequent (EssenceFormula P)} {H G : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned (!k.toBoolPair.1) A ⟨0, 0⟩ ::ₘ EssenceSequent.addVal j A S ::ₘ H))
    (h₂ : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned (!k.toBoolPair.2) (.neg A) ⟨0, 0⟩ ::ₘ
        EssenceSequent.addVal j A S ::ₘ G))
    (hf : ∀ w : W, polProp bF (F.eval val w).IsDesignated →
      A.eval val w = j ∧ ∃ y : W, A.eval val y ≠ k) :
    EssenceFormula.Hyper.HoldsIn val (EssenceSequent.addSigned bF F S ::ₘ (H + G)) := by
  rw [holdsIn_cons, holdsIn_cons] at h₁ h₂; rw [holdsIn_cons, holdsIn_add]
  have fromVal (hV : EssenceFormula.Sequent.HoldsIn val (EssenceSequent.addVal j A S)) :
      EssenceFormula.Sequent.HoldsIn val (EssenceSequent.addSigned bF F S) ∨
        EssenceFormula.Hyper.HoldsIn val H ∨ EssenceFormula.Hyper.HoldsIn val G :=
    Or.inl (EssenceFormula.Sequent.holdsIn_iff.mpr fun w ↦
      (EssenceSequent.holdsAt_addSigned val w bF F S).mpr fun hw ↦
        (EssenceSequent.holdsAt_addVal val w j A S).mp
          (EssenceFormula.Sequent.holdsIn_iff.mp hV w) (hf w ((pol_iff_match _ bF).mp hw)).1)
  rcases h₁ with h₁ | hV | hH
  · rcases h₂ with h₂ | hV | hG
    · refine Or.inl (EssenceFormula.Sequent.holdsIn_iff.mpr fun w ↦
        (EssenceSequent.holdsAt_addSigned val w bF F S).mpr fun hw ↦ ?_)
      obtain ⟨_, y, hne⟩ := hf w ((pol_iff_match _ bF).mp hw)
      exact False.elim (not_holdsAt_zero val y ((EssenceSequent.holdsAt_addSigned_opp val y k A
        ⟨0, 0⟩).mp ⟨EssenceFormula.Sequent.holdsIn_iff.mp h₁ y,
          EssenceFormula.Sequent.holdsIn_iff.mp h₂ y⟩ hne))
    exacts [fromVal hV, Or.inr (Or.inr hG)]
  exacts [fromVal hV, Or.inr (Or.inl hH)]

private lemma sound_g2_oneB {W : Type w} {val : P → W → BelnapFour}
    (j k : BelnapFour) (bF : Bool) {A F : EssenceFormula P}
    {S : RestallS5.Sequent (EssenceFormula P)} {H G : RestallS5.Hypersequent (EssenceFormula P)}
    (h₁ : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned (!k.toBoolPair.1) A S ::ₘ EssenceSequent.addVal j A ⟨0, 0⟩ ::ₘ H))
    (h₂ : EssenceFormula.Hyper.HoldsIn val
      (EssenceSequent.addSigned (!k.toBoolPair.2) (.neg A) S ::ₘ
        EssenceSequent.addVal j A ⟨0, 0⟩ ::ₘ G))
    (hf : ∀ w : W, polProp bF (F.eval val w).IsDesignated →
      A.eval val w ≠ k ∧ ∃ y : W, A.eval val y = j) :
    EssenceFormula.Hyper.HoldsIn val (EssenceSequent.addSigned bF F S ::ₘ (H + G)) := by
  rw [holdsIn_cons, holdsIn_cons] at h₁ h₂; rw [holdsIn_cons, holdsIn_add]
  have fromVal (hV : EssenceFormula.Sequent.HoldsIn val (EssenceSequent.addVal j A ⟨0, 0⟩)) :
      EssenceFormula.Sequent.HoldsIn val (EssenceSequent.addSigned bF F S) ∨
        EssenceFormula.Hyper.HoldsIn val H ∨ EssenceFormula.Hyper.HoldsIn val G :=
    Or.inl (EssenceFormula.Sequent.holdsIn_iff.mpr fun w ↦
      (EssenceSequent.holdsAt_addSigned val w bF F S).mpr fun hw ↦
        let ⟨_, y, hy⟩ := hf w ((pol_iff_match _ bF).mp hw)
        False.elim (not_holdsAt_zero val y ((EssenceSequent.holdsAt_addVal val y j A ⟨0, 0⟩).mp
          (EssenceFormula.Sequent.holdsIn_iff.mp hV y) hy)))
  rcases h₁ with h₁ | hV | hH
  · rcases h₂ with h₂ | hV | hG
    · exact Or.inl (EssenceFormula.Sequent.holdsIn_iff.mpr fun w ↦
        (EssenceSequent.holdsAt_addSigned val w bF F S).mpr fun hw ↦
          (EssenceSequent.holdsAt_addSigned_opp val w k A S).mp
            ⟨EssenceFormula.Sequent.holdsIn_iff.mp h₁ w,
             EssenceFormula.Sequent.holdsIn_iff.mp h₂ w⟩ (hf w ((pol_iff_match _ bF).mp hw)).1)
    exacts [fromVal hV, Or.inr (Or.inr hG)]
  exacts [fromVal hV, Or.inr (Or.inl hH)]

private lemma sound_ant2 {W : Type w} {val : P → W → BelnapFour}
    {A B C : EssenceFormula P} {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (ih : EssenceFormula.Hyper.HoldsIn val (⟨A ::ₘ B ::ₘ Γ, Δ⟩ ::ₘ H))
    (hf : ∀ w : W, (C.eval val w).IsDesignated →
      (A.eval val w).IsDesignated ∧ (B.eval val w).IsDesignated) :
    EssenceFormula.Hyper.HoldsIn val (⟨C ::ₘ Γ, Δ⟩ ::ₘ H) :=
  sound_step1 ih fun h w hw ↦ h w fun X hX ↦
    have hab := hf w (hw C (Multiset.mem_cons_self _ _))
    (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ hab.1) fun hX' ↦
      (Multiset.mem_cons.mp hX').elim (fun e ↦ e ▸ hab.2)
        fun h' ↦ hw X (Multiset.mem_cons_of_mem h')

private lemma sound_suc2 {W : Type w} {val : P → W → BelnapFour}
    {A B C : EssenceFormula P} {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (ih : EssenceFormula.Hyper.HoldsIn val (⟨Γ, A ::ₘ B ::ₘ Δ⟩ ::ₘ H))
    (hf : ∀ w : W, (A.eval val w).IsDesignated ∨ (B.eval val w).IsDesignated →
      (C.eval val w).IsDesignated) :
    EssenceFormula.Hyper.HoldsIn val (⟨Γ, C ::ₘ Δ⟩ ::ₘ H) := by
  refine sound_step1 ih fun h w hw ↦ ?_
  obtain ⟨X, hX, hx⟩ := h w hw
  rcases Multiset.mem_cons.mp hX with rfl | hX
  · exact ⟨C, Multiset.mem_cons_self _ _, hf w (Or.inl hx)⟩
  · exact (Multiset.mem_cons.mp hX).elim (fun e ↦ ⟨C, Multiset.mem_cons_self _ _,
      hf w (Or.inr (e ▸ hx))⟩) fun hX ↦ ⟨X, Multiset.mem_cons_of_mem hX, hx⟩

private lemma sound_ant_to_suc {W : Type w} {val : P → W → BelnapFour}
    {A C : EssenceFormula P} {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (ih : EssenceFormula.Hyper.HoldsIn val (⟨Γ, A ::ₘ Δ⟩ ::ₘ H))
    (hf : ∀ w : W, (C.eval val w).IsDesignated → ¬(A.eval val w).IsDesignated) :
    EssenceFormula.Hyper.HoldsIn val (⟨C ::ₘ Γ, Δ⟩ ::ₘ H) := by
  refine sound_step1 ih fun h w hw ↦ ?_
  obtain ⟨B, hB, hb⟩ := h w fun X hX ↦ hw X (Multiset.mem_cons_of_mem hX)
  exact (Multiset.mem_cons.mp hB).elim (fun e ↦ False.elim (hf w (hw C (Multiset.mem_cons_self _ _))
    (e ▸ hb))) fun hB ↦ ⟨B, hB, hb⟩

private lemma sound_suc_to_ant {W : Type w} {val : P → W → BelnapFour}
    {A C : EssenceFormula P} {Γ Δ : Multiset (EssenceFormula P)}
    {H : RestallS5.Hypersequent (EssenceFormula P)}
    (ih : EssenceFormula.Hyper.HoldsIn val (⟨A ::ₘ Γ, Δ⟩ ::ₘ H))
    (hf : ∀ w : W, ¬(A.eval val w).IsDesignated → (C.eval val w).IsDesignated) :
    EssenceFormula.Hyper.HoldsIn val (⟨Γ, C ::ₘ Δ⟩ ::ₘ H) := by
  refine sound_step1 ih fun h w hw ↦ ?_
  classical by_cases hA : (A.eval val w).IsDesignated
  · obtain ⟨B, hB, hb⟩ := h w fun X hX ↦ (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ hA) (hw X)
    exact ⟨B, Multiset.mem_cons_of_mem hB, hb⟩
  · exact ⟨C, Multiset.mem_cons_self _ _, hf w hA⟩

/-- Direct soundness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ in an arbitrary model
`(W, val)` across any world universe `Type w`. -/
theorem FdeEssenceDeriv.sound_in {W : Type w} (val : P → W → BelnapFour) {withCut : Bool}
    {H : RestallS5.Hypersequent (EssenceFormula P)} (d : FdeEssenceDeriv withCut H) :
    EssenceFormula.Hyper.HoldsIn val H := by
  induction d with
  | ax p => exact EssenceFormula.Hyper.holdsIn_iff.mpr ⟨_, Multiset.mem_singleton_self _,
      (sequent_holdsIn_iff val _).mpr fun _ h ↦
        ⟨.var p, Multiset.mem_singleton_self _, h _ (Multiset.mem_singleton_self _)⟩⟩
  | axNeg p => exact EssenceFormula.Hyper.holdsIn_iff.mpr ⟨_, Multiset.mem_singleton_self _,
      (sequent_holdsIn_iff val _).mpr fun _ h ↦
        ⟨.neg (.var p), Multiset.mem_singleton_self _, h _ (Multiset.mem_singleton_self _)⟩⟩
  | ew H₂ _ ih => exact (holdsIn_add val _ H₂).mpr (Or.inl ih)
  | icL A _ ih =>
    exact sound_step1 ih fun h w hw ↦ h w fun X hX ↦
      (Multiset.mem_cons.mp hX).elim (fun e ↦ e ▸ hw _ (Multiset.mem_cons_self _ _)) (hw X)
  | icR A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨B, hB, hb⟩ := h w hw
    exact ⟨B, (Multiset.mem_cons.mp hB).elim (fun e ↦ e ▸ Multiset.mem_cons_self _ _) id, hb⟩
  | cut _ A _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    obtain ⟨B, hB, hb⟩ := h₁ w fun X hX ↦ hw X (Multiset.mem_add.mpr (Or.inl hX))
    rcases Multiset.mem_cons.mp hB with rfl | hB
    · obtain ⟨C, hC, hc⟩ := h₂ w fun X hX ↦ (Multiset.mem_cons.mp hX).elim
        (fun e ↦ e ▸ hb) (fun h ↦ hw X (Multiset.mem_add.mpr (Or.inr h)))
      exact ⟨C, Multiset.mem_add.mpr (Or.inr hC), hc⟩
    · exact ⟨B, Multiset.mem_add.mpr (Or.inl hB), hb⟩
  | merge _ ih =>
    rw [holdsIn_cons, holdsIn_cons, sequent_holdsIn_iff, sequent_holdsIn_iff] at ih
    rw [holdsIn_cons, sequent_holdsIn_iff]
    rcases ih with h₁ | h₂ | hH
    · exact Or.inl fun w hw ↦
        let ⟨B, hB, hb⟩ := h₁ w fun X hX ↦ hw X (Multiset.mem_add.mpr (Or.inl hX))
        ⟨B, Multiset.mem_add.mpr (Or.inl hB), hb⟩
    · exact Or.inl fun w hw ↦
        let ⟨B, hB, hb⟩ := h₂ w fun X hX ↦ hw X (Multiset.mem_add.mpr (Or.inr hX))
        ⟨B, Multiset.mem_add.mpr (Or.inr hB), hb⟩
    · exact Or.inr hH
  | nonL A _ ih =>
    exact sound_ant_to_suc ih fun w h ↦ (EssenceFormula.isDesignated_non_iff val w A).mp h
  | nonR A _ ih =>
    exact sound_suc_to_ant ih fun w h ↦ (EssenceFormula.isDesignated_non_iff val w A).mpr h
  | andL A B _ ih =>
    exact sound_ant2 ih fun w h ↦ (EssenceFormula.isDesignated_and_iff val w A B).mp h
  | andR A B _ _ ih₁ ih₂ =>
    exact sound_split_suc ih₁ ih₂ fun w ha hb ↦
      (EssenceFormula.isDesignated_and_iff val w A B).mpr ⟨ha, hb⟩
  | orL A B _ _ ih₁ ih₂ =>
    exact sound_split_ant ih₁ ih₂ fun w ho ↦ (EssenceFormula.isDesignated_or_iff val w A B).mp ho
  | orR A B _ ih =>
    exact sound_suc2 ih fun w h ↦ (EssenceFormula.isDesignated_or_iff val w A B).mpr h
  | impL A B _ _ ih₁ ih₂ =>
    refine sound_split2 ih₁ ih₂ fun h₁ h₂ w hw ↦ ?_
    have hi := (EssenceFormula.isDesignated_imp_iff val w A B).mp
      (hw (.imp A B) (Multiset.mem_cons_self _ _))
    obtain ⟨X, hX, hx⟩ := h₁ w fun Z hZ ↦
      hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hZ)))
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · obtain ⟨Y, hY, hy⟩ := h₂ w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim
        (fun e ↦ e ▸ hi hx)
        fun h ↦ hw Z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h)))
      exact ⟨Y, Multiset.mem_add.mpr (Or.inr hY), hy⟩
    · exact ⟨X, Multiset.mem_add.mpr (Or.inl hX), hx⟩
  | impR A B _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    classical by_cases hA : (A.eval val w).IsDesignated
    · obtain ⟨C, hC, hc⟩ := h w fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim (fun e ↦ e ▸ hA) (hw Z)
      rcases Multiset.mem_cons.mp hC with rfl | hC
      · exact ⟨.imp A C, Multiset.mem_cons_self _ _,
          (EssenceFormula.isDesignated_imp_iff val w A C).mpr fun _ ↦ hc⟩
      · exact ⟨C, Multiset.mem_cons_of_mem hC, hc⟩
    · exact ⟨.imp A B, Multiset.mem_cons_self _ _,
        (EssenceFormula.isDesignated_imp_iff val w A B).mpr fun h' ↦ False.elim (hA h')⟩
  | negAndL A B _ _ ih₁ ih₂ =>
    exact sound_split_ant ih₁ ih₂ fun w ha ↦ (EssenceFormula.isFalsified_and_iff val w A B).mp
      ((EssenceFormula.isDesignated_neg_iff val w (.and A B)).mp ha) |>.imp
      ((EssenceFormula.isDesignated_neg_iff val w A).mpr)
      ((EssenceFormula.isDesignated_neg_iff val w B).mpr)
  | negAndR A B _ ih =>
    exact sound_suc2 ih fun w h ↦ (EssenceFormula.isDesignated_neg_iff val w (.and A B)).mpr
      ((EssenceFormula.isFalsified_and_iff val w A B).mpr
        (h.imp (EssenceFormula.isDesignated_neg_iff _ _ _).mp
          (EssenceFormula.isDesignated_neg_iff _ _ _).mp))
  | negOrL A B _ ih =>
    exact sound_ant2 ih fun w h ↦
      let ho := (EssenceFormula.isFalsified_or_iff val w A B).mp
        ((EssenceFormula.isDesignated_neg_iff val w (.or A B)).mp h)
      ⟨(EssenceFormula.isDesignated_neg_iff _ _ _).mpr ho.1,
        (EssenceFormula.isDesignated_neg_iff _ _ _).mpr ho.2⟩
  | negOrR A B _ _ ih₁ ih₂ =>
    exact sound_split_suc ih₁ ih₂ fun w ha hb ↦
      (EssenceFormula.isDesignated_neg_iff val w (.or A B)).mpr
        ((EssenceFormula.isFalsified_or_iff val w A B).mpr
          ⟨(EssenceFormula.isDesignated_neg_iff val w A).mp ha,
           (EssenceFormula.isDesignated_neg_iff val w B).mp hb⟩)
  | negImpL A B _ ih =>
    exact sound_ant2 ih fun w h ↦
      let hi := (EssenceFormula.isFalsified_imp_iff val w A B).mp
        ((EssenceFormula.isDesignated_neg_iff val w (.imp A B)).mp h)
      ⟨hi.1, (EssenceFormula.isDesignated_neg_iff _ _ _).mpr hi.2⟩
  | negImpR A B _ _ ih₁ ih₂ =>
    exact sound_split_suc ih₁ ih₂ fun w ha hb ↦
      (EssenceFormula.isDesignated_neg_iff val w (.imp A B)).mpr
        ((EssenceFormula.isFalsified_imp_iff val w A B).mpr
          ⟨ha, (EssenceFormula.isDesignated_neg_iff val w B).mp hb⟩)
  | negNegL A _ ih =>
    exact sound_step1 ih fun h w hw ↦ h w fun X hX ↦ (Multiset.mem_cons.mp hX).elim
      (fun e ↦ e ▸ (EssenceFormula.isFalsified_neg_iff val w A).mp
        ((EssenceFormula.isDesignated_neg_iff val w (.neg A)).mp
          (hw (.neg (.neg A)) (Multiset.mem_cons_self _ _))))
      fun h' ↦ hw X (Multiset.mem_cons_of_mem h')
  | negNegR A _ ih =>
    refine sound_step1 ih fun h w hw ↦ ?_
    obtain ⟨C, hC, hc⟩ := h w hw
    exact (Multiset.mem_cons.mp hC).elim (fun e ↦ e ▸ ⟨.neg (.neg C), Multiset.mem_cons_self _ _,
      (EssenceFormula.isDesignated_neg_iff _ _ _).mpr
        ((EssenceFormula.isFalsified_neg_iff _ _ _).mpr hc)⟩)
      fun hC ↦ ⟨C, Multiset.mem_cons_of_mem hC, hc⟩
  | negNonL A _ ih =>
    exact sound_ant_to_suc ih fun w h₁ h₂ ↦ (EssenceFormula.isFalsified_non_iff val w A).mp
      ((EssenceFormula.isDesignated_neg_iff val w (.non A)).mp h₁)
      ((EssenceFormula.isDesignated_neg_iff val w A).mp h₂)
  | negNonR A _ ih =>
    exact sound_suc_to_ant ih fun w h ↦ (EssenceFormula.isDesignated_neg_iff val w (.non A)).mpr
      ((EssenceFormula.isFalsified_non_iff val w A).mpr
        ((EssenceFormula.isDesignated_neg_iff val w A).not.mp h))
  | essIL I A _ _ ih₁ ih₂ =>
    exact sound_g1_split true false true I I ih₁ ih₂ fun w ⟨y, hy⟩ hw h ↦
      hy ((EssenceFormula.isDesignated_modalI_ess_iff _ _ _ _).mp hw h y)
  | essIR I A _ ih =>
    exact sound_g1_one false true false I I ih fun w hw ↦
      not_imp_forall ((EssenceFormula.isDesignated_modalI_ess_iff _ _ _ _).not.mp hw)
  | negEssIL I A _ ih =>
    exact sound_g1_one true true true I.dual I ih fun w hw ↦
      (EssenceFormula.isFalsified_modalI_ess_iff _ _ _ _).mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).mp hw)
  | negEssIR I A _ _ ih₁ ih₂ =>
    exact sound_g1_split false false false I.dual I ih₁ ih₂ fun w ⟨y, hy⟩ hw h ↦
      hw ((EssenceFormula.isDesignated_neg_iff _ _ _).mpr
        ((EssenceFormula.isFalsified_modalI_ess_iff _ _ _ _).mpr ⟨h, y, hy⟩))
  | nonEssIL I A _ _ ih₁ ih₂ =>
    rw [Multiset.add_comm _ _]
    exact sound_g1_split false true true I I ih₂ ih₁ fun w ⟨y, hy⟩ hw h ↦
      (EssenceFormula.isDesignated_modalI_nonEss_iff _ _ _ _).mp hw h y hy
  | nonEssIR I A _ ih =>
    rw [Multiset.cons_swap] at ih
    exact sound_g1_one true false false I I ih fun w hw ↦
      not_imp_forall_not ((EssenceFormula.isDesignated_modalI_nonEss_iff _ _ _ _).not.mp hw)
  | negNonEssIL I A _ ih =>
    exact sound_g1_one false false true I.dual I ih fun w hw ↦
      (EssenceFormula.isFalsified_modalI_nonEss_iff _ _ _ _).mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).mp hw)
  | negNonEssIR I A _ _ ih₁ ih₂ =>
    rw [Multiset.add_comm _ _]
    exact sound_g1_split true true false I.dual I ih₂ ih₁ fun w ⟨y, hy⟩ hw h ↦
      hw ((EssenceFormula.isDesignated_neg_iff _ _ _).mpr
        ((EssenceFormula.isFalsified_modalI_nonEss_iff _ _ _ _).mpr ⟨h, y, hy⟩))
  | accIL I A _ ih =>
    exact sound_g1_one false true true I I ih fun w hw ↦
      (EssenceFormula.isDesignated_modalI_acc_iff _ _ _ _).mp hw
  | accIR I A _ _ ih₁ ih₂ =>
    exact sound_g1_split true false false I I ih₁ ih₂ fun w ⟨y, hy⟩ hw h ↦
      hw ((EssenceFormula.isDesignated_modalI_acc_iff _ _ _ _).mpr ⟨h, y, hy⟩)
  | negAccIL I A _ _ ih₁ ih₂ =>
    rw [Multiset.add_comm _ _]
    exact sound_g1_split false true true I.dual I.dual ih₂ ih₁ fun w ⟨y, hy⟩ hw h ↦
      (EssenceFormula.isFalsified_modalI_acc_iff _ _ _ _).mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).mp hw) h y hy
  | negAccIR I A _ ih =>
    exact sound_g1_one true false false I.dual I.dual ih fun w hw ↦
      not_imp_forall_not ((EssenceFormula.isFalsified_modalI_acc_iff _ _ _ _).not.mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).not.mp hw))
  | nonAccIL I A _ ih =>
    rw [Multiset.cons_swap] at ih
    exact sound_g1_one true false true I I ih fun w hw ↦
      (EssenceFormula.isDesignated_modalI_nonAcc_iff _ _ _ _).mp hw
  | nonAccIR I A _ _ ih₁ ih₂ =>
    rw [Multiset.add_comm _ _]
    exact sound_g1_split false true false I I ih₂ ih₁ fun w ⟨y, hy⟩ hw h ↦
      hw ((EssenceFormula.isDesignated_modalI_nonAcc_iff _ _ _ _).mpr ⟨h, y, hy⟩)
  | negNonAccIL I A _ _ ih₁ ih₂ =>
    exact sound_g1_split true false true I.dual I.dual ih₁ ih₂ fun w ⟨y, hy⟩ hw h ↦
      hy ((EssenceFormula.isFalsified_modalI_nonAcc_iff _ _ _ _).mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).mp hw) h y)
  | negNonAccIR I A _ ih =>
    exact sound_g1_one false true false I.dual I.dual ih fun w hw ↦
      not_imp_forall ((EssenceFormula.isFalsified_modalI_nonAcc_iff _ _ _ _).not.mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).not.mp hw))
  | essFourL i A _ _ _ ih₁ ih₂ ih₃ =>
    exact sound_g2_split i i true ih₁ ih₂ ih₃ fun w ⟨y, hy⟩ hw h ↦
      hy ((EssenceFormula.isDesignated_modalFour_ess_iff _ _ _ _).mp hw h y)
  | essFourR i A _ _ ih₁ ih₂ =>
    exact sound_g2_oneA i i false ih₁ ih₂ fun w hw ↦
      not_imp_forall ((EssenceFormula.isDesignated_modalFour_ess_iff _ _ _ _).not.mp hw)
  | negEssFourL i A _ _ ih₁ ih₂ =>
    exact sound_g2_oneA i i.confl true ih₁ ih₂ fun w hw ↦
      (EssenceFormula.isFalsified_modalFour_ess_iff _ _ _ _).mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).mp hw)
  | negEssFourR i A _ _ _ ih₁ ih₂ ih₃ =>
    exact sound_g2_split i.confl i false ih₁ ih₂ ih₃ fun w ⟨y, hy⟩ hw h ↦
      hw ((EssenceFormula.isDesignated_neg_iff _ _ _).mpr
        ((EssenceFormula.isFalsified_modalFour_ess_iff _ _ _ _).mpr ⟨h, y, hy⟩))
  | nonEssFourL i A _ _ _ ih₁ ih₂ ih₃ =>
    exact sound_g2_split_non i i true ih₁ ih₂ ih₃ fun w ⟨y, hy⟩ hw hne ↦
      (EssenceFormula.isDesignated_modalFour_nonEss_iff _ _ _ _).mp hw hne y hy
  | nonEssFourR i A _ _ ih₁ ih₂ =>
    exact sound_g2_oneB i i false ih₁ ih₂ fun w hw ↦
      not_imp_forall_not ((EssenceFormula.isDesignated_modalFour_nonEss_iff _ _ _ _).not.mp hw)
  | negNonEssFourL i A _ _ ih₁ ih₂ =>
    exact sound_g2_oneB i.confl i true ih₁ ih₂ fun w hw ↦
      (EssenceFormula.isFalsified_modalFour_nonEss_iff _ _ _ _).mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).mp hw)
  | negNonEssFourR i A _ _ _ ih₁ ih₂ ih₃ =>
    exact sound_g2_split_non i i.confl false ih₁ ih₂ ih₃ fun w ⟨y, hy⟩ hw hne ↦
      hw ((EssenceFormula.isDesignated_neg_iff _ _ _).mpr
        ((EssenceFormula.isFalsified_modalFour_nonEss_iff _ _ _ _).mpr ⟨hne, y, hy⟩))
  | accFourL i A _ _ ih₁ ih₂ =>
    exact sound_g2_oneA i i true ih₁ ih₂ fun w hw ↦
      (EssenceFormula.isDesignated_modalFour_acc_iff _ _ _ _).mp hw
  | accFourR i A _ _ _ ih₁ ih₂ ih₃ =>
    exact sound_g2_split i i false ih₁ ih₂ ih₃ fun w ⟨y, hy⟩ hw h ↦
      hw ((EssenceFormula.isDesignated_modalFour_acc_iff _ _ _ _).mpr ⟨h, y, hy⟩)
  | negAccFourL i A _ _ _ ih₁ ih₂ ih₃ =>
    exact sound_g2_split i.confl i.confl true ih₁ ih₂ ih₃ fun w ⟨y, hy⟩ hw h ↦
      hy ((EssenceFormula.isFalsified_modalFour_acc_iff _ _ _ _).mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).mp hw) h y)
  | negAccFourR i A _ _ ih₁ ih₂ =>
    exact sound_g2_oneA i.confl i.confl false ih₁ ih₂ fun w hw ↦
      not_imp_forall ((EssenceFormula.isFalsified_modalFour_acc_iff _ _ _ _).not.mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).not.mp hw))
  | nonAccFourL i A _ _ ih₁ ih₂ =>
    exact sound_g2_oneB i i true ih₁ ih₂ fun w hw ↦
      (EssenceFormula.isDesignated_modalFour_nonAcc_iff _ _ _ _).mp hw
  | nonAccFourR i A _ _ _ ih₁ ih₂ ih₃ =>
    exact sound_g2_split_non i i false ih₁ ih₂ ih₃ fun w ⟨y, hy⟩ hw hne ↦
      hw ((EssenceFormula.isDesignated_modalFour_nonAcc_iff _ _ _ _).mpr ⟨hne, y, hy⟩)
  | negNonAccFourL i A _ _ _ ih₁ ih₂ ih₃ =>
    exact sound_g2_split_non i.confl i.confl true ih₁ ih₂ ih₃ fun w ⟨y, hy⟩ hw hne ↦
      (EssenceFormula.isFalsified_modalFour_nonAcc_iff _ _ _ _).mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).mp hw) hne y hy
  | negNonAccFourR i A _ _ ih₁ ih₂ =>
    exact sound_g2_oneB i.confl i.confl false ih₁ ih₂ fun w hw ↦
      not_imp_forall_not ((EssenceFormula.isFalsified_modalFour_nonAcc_iff _ _ _ _).not.mp
        ((EssenceFormula.isDesignated_neg_iff _ _ _).not.mp hw))

/-- Direct soundness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ derivations with respect to
universal $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$-validity. -/
theorem FdeEssenceDeriv.sound {withCut : Bool}
    {H : RestallS5.Hypersequent (EssenceFormula P)} (d : FdeEssenceDeriv withCut H) :
    EssenceFormula.Hyper.Valid H :=
  EssenceFormula.Hyper.valid_iff.mpr fun _ _ val ↦ d.sound_in val

/-- Direct soundness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$-provability (both with and
without cut). -/
theorem FdeEssenceProves.sound {withCut : Bool}
    {H : RestallS5.Hypersequent (EssenceFormula P)} (h : FdeEssenceProves withCut H) :
    EssenceFormula.Hyper.Valid H := by
  obtain ⟨d⟩ := fdeEssenceProves_iff.mp h
  exact d.sound

/-- The empty hypersequent is not derivable in $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$
(with or without cut). -/
theorem FdeEssenceProves.not_proves_empty (w : Bool) :
    ¬ FdeEssenceProves w (0 : RestallS5.Hypersequent (EssenceFormula P)) :=
  fun h ↦ EssenceFormula.Hyper.ne_zero_of_valid h.sound rfl

end Soundness

/-! ### Subformula Closure for $\mathscr{L}_{\circ\bullet}^\neg$ -/

namespace EssenceFormula

section Subformulas

variable {P : Type u} [DecidableEq P]

/-- Syntactic subformula closure of an $\mathscr{L}_{\circ\bullet}^\neg$-formula `A`, inserting
both `X` and `.neg X` at every non-`.neg` constructor (together with `.neg` of direct children)
and `insert (.neg A) A.subformulas` at `.neg A`. -/
def subformulas : EssenceFormula P → Finset (EssenceFormula P)
  | .var p => {.var p, .neg (.var p)}
  | .neg A => insert (.neg A) A.subformulas
  | .non A => insert (.non A) (insert (.neg (.non A)) (insert (.neg A) A.subformulas))
  | .and A B =>
      insert (.and A B) (insert (.neg (.and A B))
        (insert (.neg A) (insert (.neg B) (A.subformulas ∪ B.subformulas))))
  | .or A B =>
      insert (.or A B) (insert (.neg (.or A B))
        (insert (.neg A) (insert (.neg B) (A.subformulas ∪ B.subformulas))))
  | .imp A B =>
      insert (.imp A B) (insert (.neg (.imp A B))
        (insert (.neg A) (insert (.neg B) (A.subformulas ∪ B.subformulas))))
  | .modalI k I A =>
      insert (.modalI k I A) (insert (.neg (.modalI k I A)) (insert (.neg A) A.subformulas))
  | .modalFour k i A =>
      insert (.modalFour k i A) (insert (.neg (.modalFour k i A)) (insert (.neg A) A.subformulas))

@[simp] theorem subformulas_var (p : P) :
    (var p).subformulas = {.var p, .neg (.var p)} := by rfl
@[simp] theorem subformulas_neg (A : EssenceFormula P) :
    (neg A).subformulas = insert (.neg A) A.subformulas := by rfl
@[simp] theorem subformulas_non (A : EssenceFormula P) :
    (non A).subformulas =
      insert (.non A) (insert (.neg (.non A)) (insert (.neg A) A.subformulas)) := by rfl
@[simp] theorem subformulas_and (A B : EssenceFormula P) :
    (and A B).subformulas = insert (.and A B) (insert (.neg (.and A B))
      (insert (.neg A) (insert (.neg B) (A.subformulas ∪ B.subformulas)))) := by rfl
@[simp] theorem subformulas_or (A B : EssenceFormula P) :
    (or A B).subformulas = insert (.or A B) (insert (.neg (.or A B))
      (insert (.neg A) (insert (.neg B) (A.subformulas ∪ B.subformulas)))) := by rfl
@[simp] theorem subformulas_imp (A B : EssenceFormula P) :
    (imp A B).subformulas = insert (.imp A B) (insert (.neg (.imp A B))
      (insert (.neg A) (insert (.neg B) (A.subformulas ∪ B.subformulas)))) := by rfl
@[simp] theorem subformulas_modalI (k : ModalKind) (I : SupportIndex) (A : EssenceFormula P) :
    (modalI k I A).subformulas = insert (.modalI k I A)
      (insert (.neg (.modalI k I A)) (insert (.neg A) A.subformulas)) := by rfl
@[simp] theorem subformulas_modalFour (k : ModalKind) (i : BelnapFour) (A : EssenceFormula P) :
    (modalFour k i A).subformulas = insert (.modalFour k i A)
      (insert (.neg (.modalFour k i A)) (insert (.neg A) A.subformulas)) := by rfl

/-- Every formula lies in its own subformula closure. -/
@[simp] theorem self_mem_subformulas (A : EssenceFormula P) : A ∈ A.subformulas := by
  cases A <;> simp

/-- Every non-`.neg` formula `A` has `.neg A ∈ A.subformulas`. -/
theorem neg_mem_subformulas {A : EssenceFormula P} (h : ∀ B, A ≠ .neg B) :
    .neg A ∈ A.subformulas := by
  cases A with | neg B => exact absurd rfl (h B) | _ => simp

private lemma subset_insert3 {α : Type*} [DecidableEq α] (a b c : α) (s : Finset α) :
    s ⊆ insert a (insert b (insert c s)) :=
  (Finset.subset_insert c s).trans ((Finset.subset_insert b _).trans (Finset.subset_insert a _))

private lemma subset_unary {A X B : EssenceFormula P}
    (hX : X.subformulas = insert X (insert X.neg (insert B.neg B.subformulas)))
    (ih : ∀ {C}, C ∈ B.subformulas → C.subformulas ⊆ B.subformulas)
    (h : A ∈ X.subformulas) : A.subformulas ⊆ X.subformulas := by
  rw [hX] at h; simp only [Finset.mem_insert] at h
  rcases h with rfl | rfl | rfl | h
  · exact Finset.Subset.rfl
  · rw [subformulas_neg, Finset.insert_subset_iff, hX]; exact ⟨by simp, Finset.Subset.rfl⟩
  · rw [subformulas_neg, Finset.insert_subset_iff, hX]; exact ⟨by simp, subset_insert3 _ _ _ _⟩
  · rw [hX]; exact (ih h).trans (subset_insert3 _ _ _ _)

private lemma subset_bin {A X B C : EssenceFormula P}
    (hX : X.subformulas =
      insert X (insert X.neg (insert B.neg (insert C.neg (B.subformulas ∪ C.subformulas)))))
    (ihB : ∀ {D}, D ∈ B.subformulas → D.subformulas ⊆ B.subformulas)
    (ihC : ∀ {D}, D ∈ C.subformulas → D.subformulas ⊆ C.subformulas)
    (h : A ∈ X.subformulas) : A.subformulas ⊆ X.subformulas := by
  have subL : B.subformulas ⊆ X.subformulas := hX ▸ Finset.subset_union_left.trans
    ((Finset.subset_insert _ _).trans (subset_insert3 _ _ _ _))
  have subR : C.subformulas ⊆ X.subformulas := hX ▸ Finset.subset_union_right.trans
    ((Finset.subset_insert _ _).trans (subset_insert3 _ _ _ _))
  rw [hX] at h; simp only [Finset.mem_insert, Finset.mem_union] at h
  rcases h with rfl | rfl | rfl | rfl | h | h
  · exact Finset.Subset.rfl
  · rw [subformulas_neg, Finset.insert_subset_iff, hX]; exact ⟨by simp, Finset.Subset.rfl⟩
  · rw [subformulas_neg, Finset.insert_subset_iff]; exact ⟨by rw [hX]; simp, subL⟩
  · rw [subformulas_neg, Finset.insert_subset_iff]; exact ⟨by rw [hX]; simp, subR⟩
  · exact (ihB h).trans subL
  · exact (ihC h).trans subR

/-- Subformula closure is transitive across subformulas. -/
theorem subformulas_subset_of_mem {A B : EssenceFormula P} (h : A ∈ B.subformulas) :
    A.subformulas ⊆ B.subformulas := by
  induction B generalizing A with
  | var p =>
    rcases (by simpa using h : A = .var p ∨ A = .neg (.var p)) with rfl | rfl
    exacts [Finset.Subset.rfl, Finset.insert_subset_iff.mpr ⟨by simp, Finset.Subset.rfl⟩]
  | neg B ih =>
    rcases (by simpa using h : A = .neg B ∨ A ∈ B.subformulas) with rfl | h
    exacts [Finset.Subset.rfl, (ih h).trans (Finset.subset_insert _ _)]
  | non B ih => exact subset_unary (subformulas_non B) (fun h ↦ ih h) h
  | modalI k I B ih => exact subset_unary (subformulas_modalI k I B) (fun h ↦ ih h) h
  | modalFour k i B ih => exact subset_unary (subformulas_modalFour k i B) (fun h ↦ ih h) h
  | and B C ihB ihC => exact subset_bin (subformulas_and B C) (fun h ↦ ihB h) (fun h ↦ ihC h) h
  | or B C ihB ihC => exact subset_bin (subformulas_or B C) (fun h ↦ ihB h) (fun h ↦ ihC h) h
  | imp B C ihB ihC => exact subset_bin (subformulas_imp B C) (fun h ↦ ihB h) (fun h ↦ ihC h) h

/-- Support indicator formulas `A.atSupport J` (`A` and `.neg A`) belong to
`(modalI k I A).subformulas` for all `k, I, J`. -/
theorem atSupport_mem_subformulas_modalI (k : ModalKind) (I J : SupportIndex)
    (A : EssenceFormula P) : A.atSupport J ∈ (modalI k I A).subformulas := by
  cases J <;> simp

/-- Support indicator formulas `A.atSupport J` (`A` and `.neg A`) belong to
`(.neg (modalI k I A)).subformulas` for all `k, I, J`. -/
theorem atSupport_mem_subformulas_neg_modalI (k : ModalKind) (I J : SupportIndex)
    (A : EssenceFormula P) : A.atSupport J ∈ (neg (modalI k I A)).subformulas :=
  Finset.mem_insert_of_mem (atSupport_mem_subformulas_modalI k I J A)

/-- Support indicator formulas `A.atSupport J` (`A` and `.neg A`) belong to
`(modalFour k i A).subformulas` for all `k, i, J`. -/
theorem atSupport_mem_subformulas_modalFour (k : ModalKind) (i : BelnapFour) (J : SupportIndex)
    (A : EssenceFormula P) : A.atSupport J ∈ (modalFour k i A).subformulas := by
  cases J <;> simp

/-- Support indicator formulas `A.atSupport J` (`A` and `.neg A`) belong to
`(.neg (modalFour k i A)).subformulas` for all `k, i, J`. -/
theorem atSupport_mem_subformulas_neg_modalFour (k : ModalKind) (i : BelnapFour) (J : SupportIndex)
    (A : EssenceFormula P) : A.atSupport J ∈ (neg (modalFour k i A)).subformulas :=
  Finset.mem_insert_of_mem (atSupport_mem_subformulas_modalFour k i J A)

/-- Finite set of all subformulas occurring in a hypersequent `H` over `EssenceFormula P`. -/
def Hyper.subformulas (H : RestallS5.Hypersequent (EssenceFormula P)) :
    Finset (EssenceFormula P) :=
  H.toFinset.biUnion fun S ↦
    S.ant.toFinset.biUnion EssenceFormula.subformulas ∪
      S.suc.toFinset.biUnion EssenceFormula.subformulas

/-- Every antecedent formula of a sequent in `H` lies in `Hyper.subformulas H`. -/
theorem Hyper.mem_subformulas_of_ant {H : RestallS5.Hypersequent (EssenceFormula P)}
    {S : RestallS5.Sequent (EssenceFormula P)} {A : EssenceFormula P}
    (hS : S ∈ H) (hA : A ∈ S.ant) : A ∈ Hyper.subformulas H :=
  Finset.mem_biUnion.mpr ⟨S, Multiset.mem_toFinset.mpr hS, Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨A, Multiset.mem_toFinset.mpr hA, A.self_mem_subformulas⟩)⟩

/-- Every succedent formula of a sequent in `H` lies in `Hyper.subformulas H`. -/
theorem Hyper.mem_subformulas_of_suc {H : RestallS5.Hypersequent (EssenceFormula P)}
    {S : RestallS5.Sequent (EssenceFormula P)} {A : EssenceFormula P}
    (hS : S ∈ H) (hA : A ∈ S.suc) : A ∈ Hyper.subformulas H :=
  Finset.mem_biUnion.mpr ⟨S, Multiset.mem_toFinset.mpr hS, Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨A, Multiset.mem_toFinset.mpr hA, A.self_mem_subformulas⟩)⟩

/-- Transitivity of membership in `Hyper.subformulas H` across `EssenceFormula.subformulas`. -/
theorem Hyper.mem_subformulas_of_mem {H : RestallS5.Hypersequent (EssenceFormula P)}
    {A C : EssenceFormula P} (hC : C ∈ Hyper.subformulas H) (hAC : A ∈ C.subformulas) :
    A ∈ Hyper.subformulas H := by
  simp only [Hyper.subformulas, Finset.mem_biUnion, Finset.mem_union,
    Multiset.mem_toFinset] at hC ⊢
  obtain ⟨S, hS, ⟨X, hX, hCX⟩ | ⟨X, hX, hCX⟩⟩ := hC
  · exact ⟨S, hS, Or.inl ⟨X, hX, subformulas_subset_of_mem hCX hAC⟩⟩
  · exact ⟨S, hS, Or.inr ⟨X, hX, subformulas_subset_of_mem hCX hAC⟩⟩

end Subformulas

end EssenceFormula

/-! ### Cut-Free Completeness, Cut Admissibility (`CutAdm2`), and Direct Equivalence -/

section Completeness

variable {P : Type u}

private lemma ne_neg_self : ∀ A : EssenceFormula P, A ≠ .neg A
  | .neg A, h => ne_neg_self A (EssenceFormula.neg.inj h)
  | .var _, h | .non _, h | .and _ _, h | .or _ _, h | .imp _ _, h
  | .modalI _ _ _, h | .modalFour _ _ _, h => by cases h

private lemma pol_not_pol_absurd {b : Bool} {Q : Prop} :
    notPolProp b Q → polProp b Q → False := by
  cases b <;> [exact fun h1 h2 ↦ h2 h1; exact fun h1 h2 ↦ h1 h2]

private lemma proves_insert_second {w : Bool} (S₁ S₂ : RestallS5.Sequent (EssenceFormula P))
    {H : RestallS5.Hypersequent (EssenceFormula P)} :
    FdeEssenceProves w (S₁ ::ₘ H) → FdeEssenceProves w (S₁ ::ₘ S₂ ::ₘ H) :=
  FdeEssenceProves.of_subHyper fun S hS ↦ (Multiset.mem_cons.mp hS).elim
    (fun e ↦ ⟨S₁, Multiset.mem_cons_self _ _, e ▸ le_rfl, e ▸ le_rfl⟩)
    fun h ↦ ⟨S, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h), le_rfl, le_rfl⟩

private lemma proves_insert_first {w : Bool} (S₁ S₂ : RestallS5.Sequent (EssenceFormula P))
    {H : RestallS5.Hypersequent (EssenceFormula P)} :
    FdeEssenceProves w (S₂ ::ₘ H) → FdeEssenceProves w (S₁ ::ₘ S₂ ::ₘ H) :=
  FdeEssenceProves.of_subHyper fun S hS ↦ (Multiset.mem_cons.mp hS).elim
    (fun e ↦ ⟨S₂, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), e ▸ le_rfl, e ▸ le_rfl⟩)
    fun h ↦ ⟨S, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h), le_rfl, le_rfl⟩

private lemma proves_addSigned_of_addVal {w : Bool} {j : BelnapFour} {A : EssenceFormula P}
    {S : RestallS5.Sequent (EssenceFormula P)} {H : RestallS5.Hypersequent (EssenceFormula P)}
    (b : Bool) (X : EssenceFormula P)
    (hle : (EssenceSequent.addSigned b X S).ant ≤ (EssenceSequent.addVal j A S).ant ∧
      (EssenceSequent.addSigned b X S).suc ≤ (EssenceSequent.addVal j A S).suc)
    (hp : FdeEssenceProves w (EssenceSequent.addSigned b X S ::ₘ H)) :
    FdeEssenceProves w (EssenceSequent.addVal j A S ::ₘ H) :=
  FdeEssenceProves.of_subHyper (fun T hT ↦ (Multiset.mem_cons.mp hT).elim
    (fun e ↦ ⟨_, Multiset.mem_cons_self _ _, e ▸ hle.1, e ▸ hle.2⟩)
    fun h ↦ ⟨T, Multiset.mem_cons_of_mem h, le_rfl, le_rfl⟩) hp

private lemma addSigned_fst_le_addVal (j : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    (EssenceSequent.addSigned j.toBoolPair.1 A S).ant ≤ (EssenceSequent.addVal j A S).ant ∧
      (EssenceSequent.addSigned j.toBoolPair.1 A S).suc ≤
        (EssenceSequent.addVal j A S).suc := by cases j <;> simp [Multiset.le_cons_self]

private lemma addSigned_snd_le_addVal (j : BelnapFour) (A : EssenceFormula P)
    (S : RestallS5.Sequent (EssenceFormula P)) :
    (EssenceSequent.addSigned j.toBoolPair.2 (.neg A) S).ant ≤ (EssenceSequent.addVal j A S).ant ∧
      (EssenceSequent.addSigned j.toBoolPair.2 (.neg A) S).suc ≤
        (EssenceSequent.addVal j A S).suc := by cases j <;> simp [Multiset.le_cons_self]

/-- Cut-free completeness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ via finite
subset-maximal saturation over `EssenceFormula.Hyper.subformulas H`. -/
theorem EssenceFormula.Hyper.Valid.cutFreeProves
    {H : RestallS5.Hypersequent (EssenceFormula P)} (hvalid : EssenceFormula.Hyper.Valid H) :
    FdeEssenceProves false H := by
  classical
  have : DecidableEq P := Classical.decEq P; by_contra hunp
  have hHne : H ≠ 0 := EssenceFormula.Hyper.ne_zero_of_valid hvalid
  let SF : Finset (EssenceFormula P) := EssenceFormula.Hyper.subformulas H
  let Pairs := SF.powerset ×ˢ SF.powerset
  let seqOf : Finset (EssenceFormula P) × Finset (EssenceFormula P) →
      RestallS5.Sequent (EssenceFormula P) := fun q ↦ ⟨q.1.val, q.2.val⟩
  let hypOf : Finset (Finset (EssenceFormula P) × Finset (EssenceFormula P)) →
      RestallS5.Hypersequent (EssenceFormula P) := fun M ↦ M.val.map seqOf
  let M₀ := H.toFinset.image fun S ↦ (S.ant.toFinset, S.suc.toFinset)
  have hM₀_sub : M₀ ⊆ Pairs := fun q hq ↦ by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq; have hS' := Multiset.mem_toFinset.mp hS
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr fun A hA ↦
          EssenceFormula.Hyper.mem_subformulas_of_ant hS' (Multiset.mem_toFinset.mp hA),
       Finset.mem_powerset.mpr fun B hB ↦
          EssenceFormula.Hyper.mem_subformulas_of_suc hS' (Multiset.mem_toFinset.mp hB)⟩
  have hM₀_ne : M₀.Nonempty :=
    let ⟨S, hS⟩ := Multiset.exists_mem_of_ne_zero hHne
    ⟨_, Finset.mem_image.mpr ⟨S, Multiset.mem_toFinset.mpr hS, rfl⟩⟩
  have hM₀_unp : ¬ FdeEssenceProves false (hypOf M₀) := fun hp ↦ hunp <|
    FdeEssenceProves.of_subHyper (fun S₁ hS₁ ↦ by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hS₁
      obtain ⟨S, hS, hqeq⟩ := Finset.mem_image.mp (Finset.mem_def.mp hq)
      exact ⟨S, Multiset.mem_toFinset.mp hS,
        hqeq ▸ Multiset.dedup_le S.ant, hqeq ▸ Multiset.dedup_le S.suc⟩) hp
  let cands := Pairs.powerset.filter fun M ↦ M₀ ⊆ M ∧ ¬ FdeEssenceProves false (hypOf M)
  obtain ⟨M, hMcands, hMcard⟩ := Finset.exists_max_image cands Finset.card
    ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM₀_sub, Finset.Subset.rfl, hM₀_unp⟩⟩
  rcases Finset.mem_filter.mp hMcands with ⟨hMsub, hM₀M, hMunp⟩
  rw [Finset.mem_powerset] at hMsub
  have hmem_of : ∀ q ∈ Pairs, ¬ FdeEssenceProves false (seqOf q ::ₘ hypOf M) → q ∈ M :=
    fun q hq hnp ↦ by
      by_contra hqM
      have hins : insert q M ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hq, hMsub⟩),
         hM₀M.trans (Finset.subset_insert q M), fun hp ↦ hnp (by
          rwa [show hypOf (insert q M) = seqOf q ::ₘ hypOf M from by
            simp [hypOf, Finset.insert_val_of_notMem hqM]] at hp)⟩
      have hle := hMcard _ hins; rw [Finset.card_insert_of_notMem hqM] at hle; omega
  have seqOf_mem : ∀ {q}, q ∈ M → seqOf q ∈ hypOf M :=
    fun {q} hq ↦ Multiset.mem_map.mpr ⟨q, hq, rfl⟩
  have hsub_pair : ∀ {q}, q ∈ M → q.1 ⊆ SF ∧ q.2 ⊆ SF := fun hq ↦
    ⟨Finset.mem_powerset.mp (Finset.mem_product.mp (hMsub hq)).1,
     Finset.mem_powerset.mp (Finset.mem_product.mp (hMsub hq)).2⟩
  let W : Type u := {q : Finset (EssenceFormula P) × Finset (EssenceFormula P) //
    q ∈ M ∧ ∀ r ∈ M, q.1 ⊆ r.1 → q.2 ⊆ r.2 → r = q}
  have hextend : ∀ q ∈ M, ∃ w : W, q.1 ⊆ w.1.1 ∧ q.2 ⊆ w.1.2 := fun q hq ↦ by
    obtain ⟨w, hw, hwmax⟩ := Finset.exists_max_image (M.filter fun r ↦ q.1 ⊆ r.1 ∧ q.2 ⊆ r.2)
      (fun r ↦ r.1.card + r.2.card)
      ⟨q, Finset.mem_filter.mpr ⟨hq, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    rw [Finset.mem_filter] at hw; refine ⟨⟨w, hw.1, fun r hr h₁ h₂ ↦ ?_⟩, hw.2⟩
    have hcard := hwmax r (Finset.mem_filter.mpr ⟨hr, hw.2.1.trans h₁, hw.2.2.trans h₂⟩)
    exact Prod.ext
      (Finset.eq_of_subset_of_card_le h₁ (by have := Finset.card_le_card h₂; omega)).symm
      (Finset.eq_of_subset_of_card_le h₂ (by have := Finset.card_le_card h₁; omega)).symm
  have hdisj : ∀ (w : W) (A : EssenceFormula P), A ∈ w.1.1 → A ∈ w.1.2 → False :=
    fun w A h₁ h₂ ↦ hMunp <| FdeEssenceProves.of_subHyper (fun S₁ hS₁ ↦ by
      rw [Multiset.mem_singleton] at hS₁; subst hS₁
      exact ⟨seqOf w.1, seqOf_mem w.2.1, Multiset.singleton_le.mpr h₁,
        Multiset.singleton_le.mpr h₂⟩) (FdeEssenceProves.axGen false A)
  have hcloseSigned : ∀ (w : W) (b : Bool) {A : EssenceFormula P}, A ∈ SF →
      (FdeEssenceProves false (EssenceSequent.addSigned b A (seqOf w.1) ::ₘ hypOf M) → False) →
      A ∈ (if b then w.1.1 else w.1.2) := by
    intro w b A hASF hnp
    cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> by_contra hAn
    · have hins := hmem_of (w.1.1, insert A w.1.2) (Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (hsub_pair w.2.1).1, Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨hASF, (hsub_pair w.2.1).2⟩)⟩) fun hp ↦ hnp (by
        rwa [show seqOf (w.1.1, insert A w.1.2) = EssenceSequent.addSigned false A (seqOf w.1)
          from by simp [seqOf, Multiset.ndinsert_of_notMem hAn]] at hp)
      exact hAn (congrArg Prod.snd (w.2.2 _ hins Finset.Subset.rfl
        (Finset.subset_insert _ _)) ▸ Finset.mem_insert_self _ _)
    · have hins := hmem_of (insert A w.1.1, w.1.2) (Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hASF, (hsub_pair w.2.1).1⟩),
         Finset.mem_powerset.mpr (hsub_pair w.2.1).2⟩) fun hp ↦ hnp (by
        rwa [show seqOf (insert A w.1.1, w.1.2) = EssenceSequent.addSigned true A (seqOf w.1)
          from by simp [seqOf, Multiset.ndinsert_of_notMem hAn]] at hp)
      exact hAn (congrArg Prod.fst (w.2.2 _ hins (Finset.subset_insert _ _)
        Finset.Subset.rfl) ▸ Finset.mem_insert_self _ _)
  have hwitSigned : ∀ (b : Bool) {A : EssenceFormula P}, A ∈ SF →
      (FdeEssenceProves false (EssenceSequent.addSigned b A ⟨0, 0⟩ ::ₘ hypOf M) → False) →
      ∃ y : W, A ∈ (if b then y.1.1 else y.1.2) := by
    intro b A hASF hnp
    let q : Finset (EssenceFormula P) × Finset (EssenceFormula P) :=
      if b then ({A}, ∅) else (∅, {A})
    have hq : q ∈ Pairs := Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (by cases b <;> simp [q, hASF]),
       Finset.mem_powerset.mpr (by cases b <;> simp [q, hASF])⟩
    obtain ⟨y, hy₁, hy₂⟩ := hextend _ (hmem_of q hq fun hp ↦ hnp (by
      cases b <;> simpa [q, seqOf] using hp))
    exact ⟨y, by cases b; exacts [hy₂ (by simp [q]), hy₁ (by simp [q])]⟩
  have hSF_of : ∀ {w : W} {bF : Bool} {F : EssenceFormula P},
      F ∈ (if bF then w.1.1 else w.1.2) → F ∈ SF := fun {w bF _} hF ↦ by
    cases bF; exacts [(hsub_pair w.2.1).2 hF, (hsub_pair w.2.1).1 hF]
  have hSFC : ∀ {w : W} {bF : Bool} {C A : EssenceFormula P},
      C ∈ (if bF then w.1.1 else w.1.2) → A ∈ C.subformulas → A ∈ SF :=
    fun hc ha ↦ EssenceFormula.Hyper.mem_subformulas_of_mem (hSF_of hc) ha
  have contract_hyp : ∀ (w : W) (bF : Bool) {F : EssenceFormula P}
      {H' : RestallS5.Hypersequent (EssenceFormula P)},
      (∀ S ∈ H', S ∈ hypOf M) → F ∈ (if bF then w.1.1 else w.1.2) →
      FdeEssenceProves false (EssenceSequent.addSigned bF F (seqOf w.1) ::ₘ H') → False := by
    intro w bF F H' hH' hF hp
    have hp₁ : FdeEssenceProves false (seqOf w.1 ::ₘ H') := by
      cases bF; exacts [FdeEssenceProves.icR_mem hF hp, FdeEssenceProves.icL_mem hF hp]
    refine hMunp (FdeEssenceProves.of_subHyper (fun S hS ↦ ?_) hp₁)
    exact (Multiset.mem_cons.mp hS).elim (fun e ↦ ⟨_, seqOf_mem w.2.1, e ▸ le_rfl, e ▸ le_rfl⟩)
      fun hS ↦ ⟨S, hH' S hS, le_rfl, le_rfl⟩
  have hadd : ∀ S : RestallS5.Sequent (EssenceFormula P), S ∈ hypOf M + hypOf M → S ∈ hypOf M :=
    fun _ h ↦ (Multiset.mem_add.mp h).elim id id
  have hcons_add : ∀ (y : W) (S : RestallS5.Sequent (EssenceFormula P)),
      S ∈ seqOf y.1 ::ₘ (hypOf M + hypOf M) → S ∈ hypOf M := fun y S hS ↦ by
    simp only [Multiset.mem_cons, Multiset.mem_add] at hS
    rcases hS with rfl | hS | hS <;> [exact seqOf_mem y.2.1; exact hS; exact hS]
  have stepSigned : ∀ {w : W} (bF b : Bool) {C A : EssenceFormula P},
      C ∈ (if bF then w.1.1 else w.1.2) → A ∈ C.subformulas →
      (FdeEssenceDeriv false (EssenceSequent.addSigned b A (seqOf w.1) ::ₘ hypOf M) →
        FdeEssenceDeriv false (EssenceSequent.addSigned bF C (seqOf w.1) ::ₘ hypOf M)) →
      A ∈ (if b then w.1.1 else w.1.2) := fun {w} bF b {_ _} hc ha f ↦
    hcloseSigned w b (hSFC hc ha) fun hp ↦
      let ⟨d⟩ := fdeEssenceProves_iff.mp hp
      contract_hyp w bF (fun _ h ↦ h) hc (fdeEssenceProves_iff.mpr ⟨f d⟩)
  have splitSigned : ∀ {w : W} (bF b₁ b₂ : Bool) {C A B : EssenceFormula P},
      C ∈ (if bF then w.1.1 else w.1.2) → A ∈ C.subformulas → B ∈ C.subformulas →
      (FdeEssenceProves false (EssenceSequent.addSigned b₁ A (seqOf w.1) ::ₘ hypOf M) →
        FdeEssenceProves false (EssenceSequent.addSigned b₂ B (seqOf w.1) ::ₘ hypOf M) →
        FdeEssenceProves false (EssenceSequent.addSigned bF C (seqOf w.1) ::ₘ hypOf M)) →
      A ∈ (if b₁ then w.1.1 else w.1.2) ∨ B ∈ (if b₂ then w.1.1 else w.1.2) := by
    intro w bF b₁ b₂ C A B hc ha hb comb; by_contra hnot; rw [not_or] at hnot
    exact contract_hyp w bF (fun _ h ↦ h) hc
      (comb (Classical.byContradiction fun np ↦ hnot.1 (hcloseSigned w b₁ (hSFC hc ha) np))
        (Classical.byContradiction fun np ↦ hnot.2 (hcloseSigned w b₂ (hSFC hc hb) np)))
  let val : P → W → BelnapFour := fun p w ↦
    BelnapFour.ofBool (decide (.var p ∈ w.1.1)) (decide (.neg (.var p) ∈ w.1.1))
  have htruth : ∀ (C : EssenceFormula P) (w : W),
      (C ∈ w.1.1 → (C.eval val w).IsDesignated) ∧
      (C ∈ w.1.2 → ¬(C.eval val w).IsDesignated) ∧
      (.neg C ∈ w.1.1 → (C.eval val w).IsFalsified) ∧
      (.neg C ∈ w.1.2 → ¬(C.eval val w).IsFalsified) := by
    intro C
    induction C with
    | var p =>
      intro w
      have hd : ((EssenceFormula.var p).eval val w).IsDesignated ↔ .var p ∈ w.1.1 := by
        simp [val]
      have hf : ((EssenceFormula.var p).eval val w).IsFalsified ↔ .neg (.var p) ∈ w.1.1 := by
        simp [val]
      exact ⟨hd.mpr, fun h h₁ ↦ hdisj w _ (hd.mp h₁) h, hf.mpr, fun h h₁ ↦ hdisj w _ (hf.mp h₁) h⟩
    | neg A ih =>
      intro w; exact ⟨fun h ↦ (EssenceFormula.isDesignated_neg_iff _ _ _).mpr ((ih w).2.2.1 h),
        fun h ↦ (EssenceFormula.isDesignated_neg_iff _ _ _).not.mpr ((ih w).2.2.2 h),
        fun h ↦ (EssenceFormula.isFalsified_neg_iff _ _ _).mpr
          ((ih w).1 (stepSigned true true h (by simp) fun d ↦ d.negNegL A)),
        fun h ↦ (EssenceFormula.isFalsified_neg_iff _ _ _).not.mpr
          ((ih w).2.1 (stepSigned false false h (by simp) fun d ↦ d.negNegR A))⟩
    | non A ih =>
      intro w; exact ⟨fun h ↦ (EssenceFormula.isDesignated_non_iff _ _ _).mpr
          ((ih w).2.1 (stepSigned true false h (by simp) fun d ↦ d.nonL A)),
        fun h ↦ (EssenceFormula.isDesignated_non_iff _ _ _).not.mpr
          (not_not.mpr ((ih w).1 (stepSigned false true h (by simp) fun d ↦ d.nonR A))),
        fun h ↦ (EssenceFormula.isFalsified_non_iff _ _ _).mpr
          ((ih w).2.2.2 (stepSigned true false h (by simp) fun d ↦ d.negNonL A)),
        fun h ↦ (EssenceFormula.isFalsified_non_iff _ _ _).not.mpr
          (not_not.mpr ((ih w).2.2.1 (stepSigned false true h (by simp) fun d ↦ d.negNonR A)))⟩
    | and A B ihA ihB =>
      intro w; refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · exact (EssenceFormula.isDesignated_and_iff _ _ _ _).mpr
          ⟨(ihA w).1 (stepSigned true true h (by simp) fun d ↦
            FdeEssenceDeriv.andL A B (FdeEssenceDeriv.cast (by rw [Multiset.cons_swap]) (d.iwL B))),
           (ihB w).1 (stepSigned true true h (by simp) fun d ↦ (d.iwL A).andL A B)⟩
      · rw [EssenceFormula.isDesignated_and_iff, not_and]
        exact (splitSigned false false false h (by simp) (by simp)
          (FdeEssenceProves.andR_add A B)).elim
          (fun hA ha _ ↦ (ihA w).2.1 hA ha) (fun hB _ hb ↦ (ihB w).2.1 hB hb)
      · rw [EssenceFormula.isFalsified_and_iff]
        exact (splitSigned true true true h (by simp) (by simp)
          (FdeEssenceProves.negAndL_add A B)).elim
          (fun hA ↦ Or.inl ((ihA w).2.2.1 hA)) (fun hB ↦ Or.inr ((ihB w).2.2.1 hB))
      · rw [EssenceFormula.isFalsified_and_iff, not_or]
        exact ⟨(ihA w).2.2.2 (stepSigned false false h (by simp) fun d ↦ FdeEssenceDeriv.negAndR A B
            (FdeEssenceDeriv.cast (by rw [Multiset.cons_swap]) (d.iwR (.neg B)))),
          (ihB w).2.2.2 (stepSigned false false h (by simp) fun d ↦ (d.iwR (.neg A)).negAndR A B)⟩
    | or A B ihA ihB =>
      intro w; refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [EssenceFormula.isDesignated_or_iff]
        exact (splitSigned true true true h (by simp) (by simp) (FdeEssenceProves.orL_add A B)).elim
          (fun hA ↦ Or.inl ((ihA w).1 hA)) (fun hB ↦ Or.inr ((ihB w).1 hB))
      · rw [EssenceFormula.isDesignated_or_iff, not_or]
        exact ⟨(ihA w).2.1 (stepSigned false false h (by simp) fun d ↦ FdeEssenceDeriv.orR A B
            (FdeEssenceDeriv.cast (by rw [Multiset.cons_swap]) (d.iwR B))),
          (ihB w).2.1 (stepSigned false false h (by simp) fun d ↦ (d.iwR A).orR A B)⟩
      · exact (EssenceFormula.isFalsified_or_iff _ _ _ _).mpr
          ⟨(ihA w).2.2.1 (stepSigned true true h (by simp) fun d ↦ FdeEssenceDeriv.negOrL A B
            (FdeEssenceDeriv.cast (by rw [Multiset.cons_swap]) (d.iwL (.neg B)))),
           (ihB w).2.2.1 (stepSigned true true h (by simp) fun d ↦ (d.iwL (.neg A)).negOrL A B)⟩
      · rw [EssenceFormula.isFalsified_or_iff, not_and]
        exact (splitSigned false false false h (by simp) (by simp)
          (FdeEssenceProves.negOrR_add A B)).elim
          (fun hA ha _ ↦ (ihA w).2.2.2 hA ha) (fun hB _ hb ↦ (ihB w).2.2.2 hB hb)
    | imp A B ihA ihB =>
      intro w; refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [EssenceFormula.isDesignated_imp_iff]
        exact (splitSigned true false true h (by simp) (by simp)
          (FdeEssenceProves.impL_add A B)).elim
          (fun hA ha ↦ False.elim ((ihA w).2.1 hA ha)) (fun hB _ ↦ (ihB w).1 hB)
      · rw [EssenceFormula.isDesignated_imp_iff, Classical.not_imp]
        exact ⟨(ihA w).1 (stepSigned false true h (by simp) fun d ↦ (d.iwR B).impR A B),
          (ihB w).2.1 (stepSigned false false h (by simp) fun d ↦ (d.iwL A).impR A B)⟩
      · exact (EssenceFormula.isFalsified_imp_iff _ _ _ _).mpr
          ⟨(ihA w).1 (stepSigned true true h (by simp) fun d ↦ FdeEssenceDeriv.negImpL A B
            (FdeEssenceDeriv.cast (by rw [Multiset.cons_swap]) (d.iwL (.neg B)))),
           (ihB w).2.2.1 (stepSigned true true h (by simp) fun d ↦ (d.iwL A).negImpL A B)⟩
      · rw [EssenceFormula.isFalsified_imp_iff, not_and]
        exact (splitSigned false false false h (by simp) (by simp)
          (FdeEssenceProves.negImpR_add A B)).elim
          (fun hA ha _ ↦ (ihA w).2.1 hA ha) (fun hB _ hb ↦ (ihB w).2.2.2 hB hb)
    | modalI k I A ihA =>
      let sgn (b : Bool) (J : SupportIndex) (S : RestallS5.Sequent (EssenceFormula P)) :=
        EssenceSequent.addSigned b (A.atSupport J) S
      let addF (b : Bool) (F : EssenceFormula P) (S : RestallS5.Sequent (EssenceFormula P)) :=
        EssenceSequent.addSigned b F S
      have ih_support : ∀ (J : SupportIndex) (b : Bool) (y : W),
          A.atSupport J ∈ (if b then y.1.1 else y.1.2) → polProp b (J.holds (A.eval val y)) := by
        intro J b y hy; cases J <;> cases b <;>
          simp only [EssenceFormula.atSupport_pos, EssenceFormula.atSupport_neg,
            ite_true, ite_false, Bool.false_eq_true, SupportIndex.holds_pos,
            SupportIndex.holds_neg] at hy ⊢ <;> dsimp only [polProp]
        exacts [(ihA y).2.1 hy, (ihA y).1 hy, (ihA y).2.2.2 hy, (ihA y).2.2.1 hy]
      have g1_one_aux : ∀ (b₁ b₂ bF : Bool) {w : W} {J₁ J₂ : SupportIndex} {F : EssenceFormula P},
          F ∈ (if bF then w.1.1 else w.1.2) → (∀ J, A.atSupport J ∈ F.subformulas) →
          (FdeEssenceDeriv false (sgn b₁ J₁ ⟨0, 0⟩ ::ₘ sgn b₂ J₂ (seqOf w.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (addF bF F (seqOf w.1) ::ₘ hypOf M)) →
          polProp b₂ (J₂.holds (A.eval val w)) ∧ ∃ y : W, polProp b₁ (J₁.holds (A.eval val y)) := by
        intro b₁ b₂ bF w J₁ J₂ F hF hFSF rule
        have hctr (hp : FdeEssenceProves false
            (sgn b₁ J₁ ⟨0, 0⟩ ::ₘ sgn b₂ J₂ (seqOf w.1) ::ₘ hypOf M)) : False :=
          let ⟨d⟩ := fdeEssenceProves_iff.mp hp
          contract_hyp w bF (fun _ h ↦ h) hF (fdeEssenceProves_iff.mpr ⟨rule d⟩)
        obtain ⟨y, hy⟩ := hwitSigned b₁ (hSFC hF (hFSF J₁)) fun hp ↦
          hctr (proves_insert_second _ _ hp)
        exact ⟨ih_support J₂ b₂ w (hcloseSigned w b₂ (hSFC hF (hFSF J₂)) fun hp ↦
          hctr (proves_insert_first _ _ hp)), y, ih_support J₁ b₁ y hy⟩
      have g1_split_aux : ∀ (b₁ b₂ bF : Bool) {w : W} {J₁ J₂ : SupportIndex}
          {F : EssenceFormula P}, F ∈ (if bF then w.1.1 else w.1.2) →
          (∀ J, A.atSupport J ∈ F.subformulas) →
          (∀ y : W, FdeEssenceDeriv false (sgn b₁ J₁ (seqOf y.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (sgn b₂ J₂ (seqOf w.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (addF bF F (seqOf w.1) ::ₘ seqOf y.1 ::ₘ
              (hypOf M + hypOf M))) →
          notPolProp b₂ (J₂.holds (A.eval val w)) →
          ∀ y : W, polProp b₁ (J₁.holds (A.eval val y)) := by
        intro b₁ b₂ bF w J₁ J₂ F hF hFSF rule hw_neg y
        obtain ⟨d₂⟩ := fdeEssenceProves_iff.mp (Classical.byContradiction fun hnp₂ ↦
          pol_not_pol_absurd hw_neg
            (ih_support J₂ b₂ w (hcloseSigned w b₂ (hSFC hF (hFSF J₂)) hnp₂)))
        exact ih_support J₁ b₁ y (hcloseSigned y b₁ (hSFC hF (hFSF J₁)) fun hp₁ ↦
          let ⟨d₁⟩ := fdeEssenceProves_iff.mp hp₁
          contract_hyp w bF (hcons_add y) hF (fdeEssenceProves_iff.mpr ⟨rule y d₁ d₂⟩))
      have hsubM : ∀ J, A.atSupport J ∈ (EssenceFormula.modalI k I A).subformulas :=
        fun J ↦ EssenceFormula.atSupport_mem_subformulas_modalI k I J A
      have hsubNM : ∀ J,
          A.atSupport J ∈ (EssenceFormula.neg (EssenceFormula.modalI k I A)).subformulas :=
        fun J ↦ EssenceFormula.atSupport_mem_subformulas_neg_modalI k I J A
      intro w; cases k <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [EssenceFormula.isDesignated_modalI_ess_iff]
        exact g1_split_aux true false true h hsubM fun _ d₁ d₂ ↦ d₁.essIL I A d₂
      · rw [EssenceFormula.isDesignated_modalI_ess_iff, Classical.not_imp, not_forall]
        exact g1_one_aux false true false h hsubM fun d ↦ d.essIR I A
      · rw [EssenceFormula.isFalsified_modalI_ess_iff]
        exact g1_one_aux true true true h hsubNM fun d ↦ d.negEssIL I A
      · rw [EssenceFormula.isFalsified_modalI_ess_iff]; exact fun ⟨hw, y, hy⟩ ↦
          g1_split_aux false false false h hsubNM (fun _ d₁ d₂ ↦ d₁.negEssIR I A d₂) hw y hy
      · rw [EssenceFormula.isDesignated_modalI_acc_iff]
        exact g1_one_aux false true true h hsubM fun d ↦ d.accIL I A
      · rw [EssenceFormula.isDesignated_modalI_acc_iff]; exact fun ⟨hw, y, hy⟩ ↦
          hy (g1_split_aux true false false h hsubM (fun _ d₁ d₂ ↦ d₁.accIR I A d₂) hw y)
      · rw [EssenceFormula.isFalsified_modalI_acc_iff]
        exact g1_split_aux false true true h hsubNM fun _ d₁ d₂ ↦ d₂.negAccIL I A d₁
      · rw [EssenceFormula.isFalsified_modalI_acc_iff]
        exact not_imp_forall_not_mpr (g1_one_aux true false false h hsubNM fun d ↦ d.negAccIR I A)
      · rw [EssenceFormula.isDesignated_modalI_nonEss_iff]
        exact g1_split_aux false true true h hsubM fun _ d₁ d₂ ↦ d₂.nonEssIL I A d₁
      · rw [EssenceFormula.isDesignated_modalI_nonEss_iff]; exact not_imp_forall_not_mpr
          (g1_one_aux true false false h hsubM fun d ↦
            (FdeEssenceDeriv.cast (Multiset.cons_swap _ _ _) d).nonEssIR I A)
      · rw [EssenceFormula.isFalsified_modalI_nonEss_iff]
        exact g1_one_aux false false true h hsubNM fun d ↦ d.negNonEssIL I A
      · rw [EssenceFormula.isFalsified_modalI_nonEss_iff]; exact fun ⟨hw, y, hy⟩ ↦
          hy (g1_split_aux true true false h hsubNM (fun _ d₁ d₂ ↦ d₂.negNonEssIR I A d₁) hw y)
      · rw [EssenceFormula.isDesignated_modalI_nonAcc_iff]
        exact g1_one_aux true false true h hsubM fun d ↦
          (FdeEssenceDeriv.cast (Multiset.cons_swap _ _ _) d).nonAccIL I A
      · rw [EssenceFormula.isDesignated_modalI_nonAcc_iff]; exact fun ⟨hw, y, hy⟩ ↦
          g1_split_aux false true false h hsubM (fun _ d₁ d₂ ↦ d₂.nonAccIR I A d₁) hw y hy
      · rw [EssenceFormula.isFalsified_modalI_nonAcc_iff]
        exact g1_split_aux true false true h hsubNM fun _ d₁ d₂ ↦ d₁.negNonAccIL I A d₂
      · rw [EssenceFormula.isFalsified_modalI_nonAcc_iff, Classical.not_imp, not_forall]
        exact g1_one_aux false true false h hsubNM fun d ↦ d.negNonAccIR I A
    | modalFour k i A ihA =>
      let opp₁ (k : BelnapFour) S := EssenceSequent.addSigned (!k.toBoolPair.1) A S
      let opp₂ (k : BelnapFour) S := EssenceSequent.addSigned (!k.toBoolPair.2) (.neg A) S
      let addV (j : BelnapFour) S := EssenceSequent.addVal j A S
      let addF (b : Bool) (F : EssenceFormula P) S := EssenceSequent.addSigned b F S
      have eval_eq_of_mem : ∀ (j : BelnapFour) (y : W),
          A ∈ (if j.toBoolPair.1 then y.1.1 else y.1.2) →
          .neg A ∈ (if j.toBoolPair.2 then y.1.1 else y.1.2) → A.eval val y = j := by
        intro j y h1 h2
        rw [BelnapFour.eq_iff_designated_falsified, BelnapFour.isDesignated_iff_toBoolPair_fst j,
          BelnapFour.isFalsified_iff_toBoolPair_snd j]
        refine ⟨?_, ?_⟩
        · cases hj1 : j.toBoolPair.1 <;>
            simp only [hj1, ite_false, ite_true, Bool.false_eq_true] at h1 ⊢
          exacts [iff_of_false ((ihA y).2.1 h1) not_false, iff_of_true ((ihA y).1 h1) trivial]
        · cases hj2 : j.toBoolPair.2 <;>
            simp only [hj2, ite_false, ite_true, Bool.false_eq_true] at h2 ⊢
          exacts [iff_of_false ((ihA y).2.2.2 h2) not_false, iff_of_true ((ihA y).2.2.1 h2) trivial]
      have not_proves_addVal_mem : ∀ (j : BelnapFour) (y : W), A ∈ SF → .neg A ∈ SF →
          (FdeEssenceProves false (addV j (seqOf y.1) ::ₘ hypOf M) → False) →
          A.eval val y = j := fun j y hA hnegA hnp ↦ eval_eq_of_mem j y
        (hcloseSigned y j.toBoolPair.1 hA fun hp ↦
          hnp (proves_addSigned_of_addVal _ A (addSigned_fst_le_addVal j A (seqOf y.1)) hp))
        (hcloseSigned y j.toBoolPair.2 hnegA fun hp ↦
          hnp (proves_addSigned_of_addVal _ (.neg A) (addSigned_snd_le_addVal j A (seqOf y.1)) hp))
      have not_proves_addVal_zero : ∀ (j : BelnapFour), A ∈ SF → .neg A ∈ SF →
          (FdeEssenceProves false (addV j ⟨0, 0⟩ ::ₘ hypOf M) → False) →
          ∃ y : W, A.eval val y = j := by
        intro j hA hnegA hnp
        let q : Finset (EssenceFormula P) × Finset (EssenceFormula P) := match j with
          | .t => ({A}, {.neg A}) | .b => ({A, .neg A}, ∅)
          | .n => (∅, {A, .neg A}) | .f => ({.neg A}, {A})
        have hqPairs : q ∈ Pairs := Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (by cases j <;> simp [q, Finset.insert_subset_iff, hA, hnegA]),
           Finset.mem_powerset.mpr (by cases j <;> simp [q, Finset.insert_subset_iff, hA, hnegA])⟩
        have hseq : seqOf q = addV j ⟨0, 0⟩ := by
          have hne : A ∉ ({.neg A} : Finset (EssenceFormula P)) := by simp [ne_neg_self A]
          cases j <;> simp [q, seqOf, addV, Finset.insert_val_of_notMem hne]
        obtain ⟨y, hy₁, hy₂⟩ := hextend q (hmem_of q hqPairs fun hp ↦ hnp (by rwa [← hseq]))
        refine ⟨y, eval_eq_of_mem j y ?_ ?_⟩ <;> cases j <;>
          first | exact hy₁ (by simp [q]) | exact hy₂ (by simp [q])
      have opp_absurd : ∀ (k : BelnapFour) (y : W), A.eval val y = k →
          (A ∈ (if !k.toBoolPair.1 then y.1.1 else y.1.2) → False) ∧
          (.neg A ∈ (if !k.toBoolPair.2 then y.1.1 else y.1.2) → False) := by
        intro k y heq; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
        · cases hk : k.toBoolPair.1 <;> simp only [hk, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ite_true, ite_false] at hy
          · exact Bool.false_ne_true (hk.symm.trans
              ((BelnapFour.isDesignated_iff_toBoolPair_fst k).mp (heq ▸ (ihA y).1 hy)))
          · exact (ihA y).2.1 hy (heq.symm ▸ (BelnapFour.isDesignated_iff_toBoolPair_fst k).mpr hk)
        · cases hk : k.toBoolPair.2 <;> simp only [hk, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ite_true, ite_false] at hy
          · exact Bool.false_ne_true (hk.symm.trans
              ((BelnapFour.isFalsified_iff_toBoolPair_snd k).mp (heq ▸ (ihA y).2.2.1 hy)))
          · exact (ihA y).2.2.2 hy
              (heq.symm ▸ (BelnapFour.isFalsified_iff_toBoolPair_snd k).mpr hk)
      have proves_opp_of_eq : ∀ (k : BelnapFour) (y : W), A ∈ SF → .neg A ∈ SF →
          A.eval val y = k → FdeEssenceProves false (opp₁ k (seqOf y.1) ::ₘ hypOf M) ∧
            FdeEssenceProves false (opp₂ k (seqOf y.1) ::ₘ hypOf M) :=
        fun k y hA hnegA heq ↦
          ⟨Classical.byContradiction fun np ↦ (opp_absurd k y heq).1 (hcloseSigned y _ hA np),
           Classical.byContradiction fun np ↦ (opp_absurd k y heq).2 (hcloseSigned y _ hnegA np)⟩
      have proves_opp_zero : ∀ (k : BelnapFour), A ∈ SF → .neg A ∈ SF →
          (∀ y : W, A.eval val y = k) →
          FdeEssenceProves false (opp₁ k ⟨0, 0⟩ ::ₘ hypOf M) ∧
            FdeEssenceProves false (opp₂ k ⟨0, 0⟩ ::ₘ hypOf M) :=
        fun k hA hnegA hall ↦
          ⟨Classical.byContradiction fun np ↦
            let ⟨y, hy⟩ := hwitSigned _ hA np; (opp_absurd k y (hall y)).1 hy,
           Classical.byContradiction fun np ↦
            let ⟨y, hy⟩ := hwitSigned _ hnegA np; (opp_absurd k y (hall y)).2 hy⟩
      have ctr₂ : ∀ (w : W) (bF : Bool) {F : EssenceFormula P}
          {S₁ S₂ H' : RestallS5.Hypersequent (EssenceFormula P)},
          (∀ S ∈ H', S ∈ hypOf M) → F ∈ (if bF then w.1.1 else w.1.2) →
          (FdeEssenceDeriv false S₁ → FdeEssenceDeriv false S₂ →
            FdeEssenceDeriv false (addF bF F (seqOf w.1) ::ₘ H')) →
          FdeEssenceProves false S₁ → FdeEssenceProves false S₂ → False := by
        intro w bF F S₁ S₂ H' hH' hF r hp₁ hp₂
        obtain ⟨d₁⟩ := fdeEssenceProves_iff.mp hp₁; obtain ⟨d₂⟩ := fdeEssenceProves_iff.mp hp₂
        exact contract_hyp w bF hH' hF (fdeEssenceProves_iff.mpr ⟨r d₁ d₂⟩)
      have g2_oneA_aux : ∀ (bF : Bool) (j k : BelnapFour) {w : W} {F : EssenceFormula P},
          F ∈ (if bF then w.1.1 else w.1.2) → A ∈ F.subformulas ∧ .neg A ∈ F.subformulas →
          (FdeEssenceDeriv false (opp₁ k ⟨0, 0⟩ ::ₘ addV j (seqOf w.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (opp₂ k ⟨0, 0⟩ ::ₘ addV j (seqOf w.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (addF bF F (seqOf w.1) ::ₘ (hypOf M + hypOf M))) →
          A.eval val w = j ∧ ∃ y : W, A.eval val y ≠ k := by
        intro bF j k w F hF hFSF rule
        have ⟨hA, hnegA⟩ := And.intro (hSFC hF hFSF.1) (hSFC hF hFSF.2)
        refine ⟨not_proves_addVal_mem j w hA hnegA fun hp ↦
          ctr₂ w bF hadd hF rule (proves_insert_first _ _ hp) (proves_insert_first _ _ hp),
          Classical.byContradiction fun hex ↦ ?_⟩
        push Not at hex; obtain ⟨hp₁, hp₂⟩ := proves_opp_zero k hA hnegA hex
        exact ctr₂ w bF hadd hF rule (proves_insert_second _ _ hp₁) (proves_insert_second _ _ hp₂)
      have g2_oneB_aux : ∀ (bF : Bool) (j k : BelnapFour) {w : W} {F : EssenceFormula P},
          F ∈ (if bF then w.1.1 else w.1.2) → A ∈ F.subformulas ∧ .neg A ∈ F.subformulas →
          (FdeEssenceDeriv false (opp₁ k (seqOf w.1) ::ₘ addV j ⟨0, 0⟩ ::ₘ hypOf M) →
            FdeEssenceDeriv false (opp₂ k (seqOf w.1) ::ₘ addV j ⟨0, 0⟩ ::ₘ hypOf M) →
            FdeEssenceDeriv false (addF bF F (seqOf w.1) ::ₘ (hypOf M + hypOf M))) →
          A.eval val w ≠ k ∧ ∃ y : W, A.eval val y = j := by
        intro bF j k w F hF hFSF rule
        have ⟨hA, hnegA⟩ := And.intro (hSFC hF hFSF.1) (hSFC hF hFSF.2)
        refine ⟨fun heq ↦ ?_, not_proves_addVal_zero j hA hnegA fun hp ↦
          ctr₂ w bF hadd hF rule (proves_insert_first _ _ hp) (proves_insert_first _ _ hp)⟩
        obtain ⟨hp₁, hp₂⟩ := proves_opp_of_eq k w hA hnegA heq
        exact ctr₂ w bF hadd hF rule (proves_insert_second _ _ hp₁) (proves_insert_second _ _ hp₂)
      have g2_split_aux : ∀ (bF : Bool) (j k : BelnapFour) {w : W} {F : EssenceFormula P},
          F ∈ (if bF then w.1.1 else w.1.2) → A ∈ F.subformulas ∧ .neg A ∈ F.subformulas →
          (∀ y : W, FdeEssenceDeriv false (addV j (seqOf y.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (opp₁ k (seqOf w.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (opp₂ k (seqOf w.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (addF bF F (seqOf w.1) ::ₘ seqOf y.1 ::ₘ
              (hypOf M + hypOf M))) →
          A.eval val w = k → ∀ y : W, A.eval val y = j := by
        intro bF j k w F hF hFSF rule hw y
        have ⟨hA, hnegA⟩ := And.intro (hSFC hF hFSF.1) (hSFC hF hFSF.2)
        obtain ⟨hp₂, hp₃⟩ := proves_opp_of_eq k w hA hnegA hw
        exact not_proves_addVal_mem j y hA hnegA fun hp₁ ↦
          let ⟨d₁⟩ := fdeEssenceProves_iff.mp hp₁
          ctr₂ w bF (hcons_add y) hF (rule y d₁) hp₂ hp₃
      have g2_split_non_aux : ∀ (bF : Bool) (j k : BelnapFour) {w : W} {F : EssenceFormula P},
          F ∈ (if bF then w.1.1 else w.1.2) → A ∈ F.subformulas ∧ .neg A ∈ F.subformulas →
          (∀ y : W, FdeEssenceDeriv false (addV j (seqOf w.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (opp₁ k (seqOf y.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (opp₂ k (seqOf y.1) ::ₘ hypOf M) →
            FdeEssenceDeriv false (addF bF F (seqOf w.1) ::ₘ seqOf y.1 ::ₘ
              (hypOf M + hypOf M))) →
          A.eval val w ≠ j → ∀ y : W, A.eval val y ≠ k := by
        intro bF j k w F hF hFSF rule hw y hy
        have ⟨hA, hnegA⟩ := And.intro (hSFC hF hFSF.1) (hSFC hF hFSF.2)
        obtain ⟨d₁⟩ := fdeEssenceProves_iff.mp
          (Classical.byContradiction fun hnp ↦ hw (not_proves_addVal_mem j w hA hnegA hnp))
        obtain ⟨hp₂, hp₃⟩ := proves_opp_of_eq k y hA hnegA hy
        exact ctr₂ w bF (hcons_add y) hF (rule y d₁) hp₂ hp₃
      have hsubF : A ∈ (EssenceFormula.modalFour k i A).subformulas ∧
          .neg A ∈ (EssenceFormula.modalFour k i A).subformulas := by simp
      have hsubNF : A ∈ (EssenceFormula.neg (EssenceFormula.modalFour k i A)).subformulas ∧
          .neg A ∈ (EssenceFormula.neg (EssenceFormula.modalFour k i A)).subformulas := by simp
      intro w; cases k <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [EssenceFormula.isDesignated_modalFour_ess_iff]
        exact g2_split_aux true i i h hsubF fun _ d₁ d₂ d₃ ↦ d₁.essFourL i A d₂ d₃
      · rw [EssenceFormula.isDesignated_modalFour_ess_iff, Classical.not_imp, not_forall]
        exact g2_oneA_aux false i i h hsubF fun d₁ d₂ ↦ d₁.essFourR i A d₂
      · rw [EssenceFormula.isFalsified_modalFour_ess_iff]
        exact g2_oneA_aux true i i.confl h hsubNF fun d₁ d₂ ↦ d₁.negEssFourL i A d₂
      · rw [EssenceFormula.isFalsified_modalFour_ess_iff]; exact fun ⟨hw, y, hy⟩ ↦
          hy (g2_split_aux false i.confl i h hsubNF
            (fun _ d₁ d₂ d₃ ↦ d₁.negEssFourR i A d₂ d₃) hw y)
      · rw [EssenceFormula.isDesignated_modalFour_acc_iff]
        exact g2_oneA_aux true i i h hsubF fun d₁ d₂ ↦ d₁.accFourL i A d₂
      · rw [EssenceFormula.isDesignated_modalFour_acc_iff]; exact fun ⟨hw, y, hy⟩ ↦
          hy (g2_split_aux false i i h hsubF (fun _ d₁ d₂ d₃ ↦ d₁.accFourR i A d₂ d₃) hw y)
      · rw [EssenceFormula.isFalsified_modalFour_acc_iff]
        exact g2_split_aux true i.confl i.confl h hsubNF fun _ d₁ d₂ d₃ ↦ d₁.negAccFourL i A d₂ d₃
      · rw [EssenceFormula.isFalsified_modalFour_acc_iff, Classical.not_imp, not_forall]
        exact g2_oneA_aux false i.confl i.confl h hsubNF fun d₁ d₂ ↦ d₁.negAccFourR i A d₂
      · rw [EssenceFormula.isDesignated_modalFour_nonEss_iff]
        exact g2_split_non_aux true i i h hsubF fun _ d₁ d₂ d₃ ↦ d₁.nonEssFourL i A d₂ d₃
      · rw [EssenceFormula.isDesignated_modalFour_nonEss_iff]; exact not_imp_forall_not_mpr
          (g2_oneB_aux false i i h hsubF fun d₁ d₂ ↦ d₁.nonEssFourR i A d₂)
      · rw [EssenceFormula.isFalsified_modalFour_nonEss_iff]
        exact g2_oneB_aux true i.confl i h hsubNF fun d₁ d₂ ↦ d₁.negNonEssFourL i A d₂
      · rw [EssenceFormula.isFalsified_modalFour_nonEss_iff]; exact fun ⟨hw, y, hy⟩ ↦
          g2_split_non_aux false i i.confl h hsubNF
            (fun _ d₁ d₂ d₃ ↦ d₁.negNonEssFourR i A d₂ d₃) hw y hy
      · rw [EssenceFormula.isDesignated_modalFour_nonAcc_iff]
        exact g2_oneB_aux true i i h hsubF fun d₁ d₂ ↦ d₁.nonAccFourL i A d₂
      · rw [EssenceFormula.isDesignated_modalFour_nonAcc_iff]; exact fun ⟨hw, y, hy⟩ ↦
          g2_split_non_aux false i i h hsubF (fun _ d₁ d₂ d₃ ↦ d₁.nonAccFourR i A d₂ d₃) hw y hy
      · rw [EssenceFormula.isFalsified_modalFour_nonAcc_iff]
        exact g2_split_non_aux true i.confl i.confl h hsubNF
          fun _ d₁ d₂ d₃ ↦ d₁.negNonAccFourL i A d₂ d₃
      · rw [EssenceFormula.isFalsified_modalFour_nonAcc_iff]; exact not_imp_forall_not_mpr
          (g2_oneB_aux false i.confl i.confl h hsubNF fun d₁ d₂ ↦ d₁.negNonAccFourR i A d₂)
  have : Nonempty W :=
    let ⟨q₀, hq₀⟩ := hM₀_ne; let ⟨w, _⟩ := hextend q₀ (hM₀M hq₀); ⟨w⟩
  obtain ⟨S, hS, hholds⟩ :=
    EssenceFormula.Hyper.holdsIn_iff.mp ((EssenceFormula.Hyper.valid_iff.mp hvalid) W val)
  obtain ⟨w, hw₁, hw₂⟩ :=
    hextend _ (hM₀M (Finset.mem_image.mpr ⟨S, Multiset.mem_toFinset.mpr hS, rfl⟩))
  obtain ⟨B, hB, hBdes⟩ :=
    (EssenceFormula.Sequent.holdsAt_iff.mp ((EssenceFormula.Sequent.holdsIn_iff.mp hholds) w))
      (fun A hA ↦ (htruth A w).1 (hw₁ (Multiset.mem_toFinset.mpr hA)))
  exact (htruth B w).2.1 (hw₂ (Multiset.mem_toFinset.mpr hB)) hBdes

/-- Cut-free completeness for valid single formulas in $\mathscr{L}_{\circ\bullet}^\neg$. -/
theorem EssenceFormula.Valid.cutFreeProves {A : EssenceFormula P}
    (hvalid : A.Valid) :
    FdeEssenceProves false ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P)) :=
  EssenceFormula.Hyper.Valid.cutFreeProves
    ((EssenceFormula.valid_iff_hyper_valid A).mp hvalid)

/-- Semantic cut admissibility (`CutAdm2`): every derivation with cut can be
replaced by a cut-free derivation of the same hypersequent. -/
theorem FdeEssenceProves.cut_admissible
    {H : RestallS5.Hypersequent (EssenceFormula P)} (h : FdeEssenceProves true H) :
    FdeEssenceProves false H :=
  h.sound.cutFreeProves

/-- Direct soundness and completeness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$
for hypersequents (both with and without cut). -/
theorem fdeEssence_proves_iff_valid (withCut : Bool)
    (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves withCut H ↔ EssenceFormula.Hyper.Valid H :=
  ⟨FdeEssenceProves.sound, fun hv ↦ match withCut with
    | false => hv.cutFreeProves
    | true => hv.cutFreeProves.weakenCut⟩

/-- Direct soundness and completeness of cut-free $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$
for hypersequents. -/
theorem fdeEssence_cutFree_proves_iff_valid
    (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves false H ↔ EssenceFormula.Hyper.Valid H :=
  fdeEssence_proves_iff_valid false H

/-- Direct soundness and completeness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ with cut
for hypersequents. -/
theorem fdeEssence_withCut_proves_iff_valid
    (H : RestallS5.Hypersequent (EssenceFormula P)) :
    FdeEssenceProves true H ↔ EssenceFormula.Hyper.Valid H :=
  fdeEssence_proves_iff_valid true H

/-- Direct soundness and completeness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$
for single formulas (direct completeness route). -/
theorem fdeEssence_sound_and_complete (withCut : Bool) (A : EssenceFormula P) :
    FdeEssenceProves withCut ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P)) ↔
      A.Valid :=
  (fdeEssence_proves_iff_valid withCut {⟨0, {A}⟩}).trans
    (EssenceFormula.valid_iff_hyper_valid A).symm

/-- Direct soundness and completeness of cut-free $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$
for single formulas. -/
theorem fdeEssence_cutFree_sound_and_complete (A : EssenceFormula P) :
    FdeEssenceProves false ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P)) ↔
      A.Valid :=
  fdeEssence_sound_and_complete false A

/-- Direct soundness and completeness of $\mathbf{FDE}_{\circ\bullet}^{\mathbf{S5}}$ with cut
for single formulas. -/
theorem fdeEssence_withCut_sound_and_complete (A : EssenceFormula P) :
    FdeEssenceProves true ({⟨0, {A}⟩} : RestallS5.Hypersequent (EssenceFormula P)) ↔
      A.Valid :=
  fdeEssence_sound_and_complete true A

end Completeness

end Papers.arxiv_2610_08323
