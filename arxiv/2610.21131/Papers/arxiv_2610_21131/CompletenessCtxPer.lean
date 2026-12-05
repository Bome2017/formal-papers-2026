module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.CompletenessUnivPer

/-!
# Context PER, Context Subtyping, and Initial Environments (`sec_comp.tex:1195–1614`)

This module formalizes Section 6.8 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `CtxExtPer`, `CtxPer`, `CtxSubty`: context extension PER, context PER `Γ ≈ Γ' ↘ R`, and
  semantic context subtyping `Γ <: Γ'`.
* `CtxPer.functional`, `CtxPer.symm`, `CtxPer.trans`, `CtxPer.isPer`: functionality, symmetry,
  transitivity, and PER structure for context PERs.
* `CtxSubty.respects`: semantic context subtyping preserves environment relatedness.
* `CtxPer.exists_initEnv`, `CtxPer.init_in_per`: initial environment `↑^Γ` inhabits `R`.

## Source correspondence

* Context PER and subtyping: `\label{def:ctx-per}` (`CtxExtPer`, `CtxPer`), `\label{def:ctx-subty}`
  (`CtxSubty`), `\label{lem:ctx-functional}` (`CtxPer.functional`), `\label{lem:ctx-sym}`
  (`CtxPer.symm`), `\label{lem:ctx-trans}` (`CtxPer.trans`), `\label{lem:ctx-subty-trans}`
  (`CtxSubty.respects`), `\label{lem:init-in-per}` (`CtxPer.exists_initEnv`,
  `CtxPer.init_in_per`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Context PER and Properties (`\label{sec:comp:ctx-per}`, `sec_comp.tex:1195–1614`) -/

/-- Canonical environment PER on `(Γ, x : S)` given tail environment PER `R_T` and head
PER family `R_H`. -/
def CtxExtPer (R_T : Env → Env → Prop)
    (R_H : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D → D → Prop)
    (ρ ρ' : Env) : Prop :=
  ∃ (h : R_T (envDrop ρ) (envDrop ρ')), R_H h (ρ 0) (ρ' 0)

/-- Equivalence unfolding `CtxExtPer R_T R_H ρ ρ'`. -/
theorem ctxExtPer_iff {R_T : Env → Env → Prop}
    {R_H : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D → D → Prop} {ρ ρ' : Env} :
    CtxExtPer R_T R_H ρ ρ' ↔
      ∃ (h : R_T (envDrop ρ) (envDrop ρ')), R_H h (ρ 0) (ρ' 0) :=
  Iff.rfl

/-- Context PER `Γ ≈ Γ' ↘ R`. -/
inductive CtxPer : Ctx → Ctx → (Env → Env → Prop) → Prop where
  /-- Rule `Ctx-Emp`: `· ≈ · ↘ ⊤` (up to `RelEquiv`). -/
  | emp {R : Env → Env → Prop} :
      RelEquiv R (fun _ _ => True) →
      CtxPer [] [] R
  /-- Rule `Ctx-Ext`: `Γ, x : S ≈ Γ', x : S' ↘ R`. -/
  | ext {Γ Γ' : Ctx} {S S' : Exp} {i : ℕ}
      {R_T : Env → Env → Prop}
      {A A' : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D}
      {R_H : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D → D → Prop}
      {R : Env → Env → Prop} :
      CtxPer Γ Γ' R_T →
      IsPer R_T →
      (∀ {ρ ρ' : Env} (h : R_T ρ ρ'), Eval S ρ (A h)) →
      (∀ {ρ ρ' : Env} (h : R_T ρ ρ'), Eval S' ρ' (A' h)) →
      (∀ {ρ ρ' : Env} (h : R_T ρ ρ'), UnivPer i (A h) (A' h) (R_H h)) →
      RelEquiv R (CtxExtPer R_T R_H) →
      CtxPer (S :: Γ) (S' :: Γ') R

/-- Empty context PER with the exact top relation `fun _ _ => True`. -/
theorem CtxPer.emp_top : CtxPer [] [] (fun _ _ => True) :=
  CtxPer.emp (RelEquiv.refl _)

/-- Right-equivalence invariance of `CtxPer`. -/
theorem CtxPer.relEquiv_right {Γ Γ' : Ctx} {R R' : Env → Env → Prop}
    (h : CtxPer Γ Γ' R) (hEq : RelEquiv R R') : CtxPer Γ Γ' R' := by
  cases h with
  | emp hR => exact CtxPer.emp (hEq.symm.trans hR)
  | ext hT hPerT hAS hAS' hHead hR =>
    exact CtxPer.ext hT hPerT hAS hAS' hHead (hEq.symm.trans hR)

/-- Semantic subtyping for contexts `Γ <: Γ'`. -/
inductive CtxSubty : Ctx → Ctx → Prop where
  /-- Rule `Ctx-<:-Emp`: `· <: ·`. -/
  | emp : CtxSubty [] []
  /-- Rule `Ctx-<:-Ext`: `Γ, x : S <: Γ', x : S'`. -/
  | ext {Γ Γ' : Ctx} {S S' : Exp} {i : ℕ}
      {R_T R₁ R₂ : Env → Env → Prop}
      {A A' : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D} :
      CtxSubty Γ Γ' →
      CtxPer Γ Γ R_T →
      (∀ {ρ ρ' : Env} (h : R_T ρ ρ'), Eval S ρ (A h)) →
      (∀ {ρ ρ' : Env} (h : R_T ρ ρ'), Eval S' ρ' (A' h)) →
      (∀ {ρ ρ' : Env} (h : R_T ρ ρ'), SemSubty i (A h) (A' h)) →
      CtxPer (S :: Γ) (S :: Γ) R₁ →
      CtxPer (S' :: Γ') (S' :: Γ') R₂ →
      CtxSubty (S :: Γ) (S' :: Γ')

/-- Right irrelevance of the context PER:
if `Γ ≈ Γ' ↘ R` and `Γ ≈ Γ'' ↘ R'`, then `R ⇔ R'`. -/
theorem CtxPer.functional {Γ Γ' Γ'' : Ctx} {R R' : Env → Env → Prop}
    (h1 : CtxPer Γ Γ' R) (h2 : CtxPer Γ Γ'' R') : RelEquiv R R' := by
  induction h1 generalizing Γ'' R' with
  | emp hR =>
    cases h2 with
    | emp hR' => exact hR.trans hR'.symm
  | @ext Γ₁ Γ₂ S₁ S₂ i R_T A₁ A₂ R_H R₀ _ _ hAS1 _ hHead hR ih =>
    cases h2 with
    | @ext _ Γ₃ _ S₃ j R_T' A₁' A₃ R_H' R₀' hT' _ hAS1' _ hHead' hR' =>
      have hEqT : RelEquiv R_T R_T' := ih hT'
      have hEqExt : RelEquiv (CtxExtPer R_T R_H) (CtxExtPer R_T' R_H') := by
        refine relEquiv_iff.mpr (fun ρ ρ' => ?_)
        constructor
        · rintro ⟨h_drop, h0⟩
          have h_drop' : R_T' (envDrop ρ) (envDrop ρ') := (hEqT.iff _ _).mp h_drop
          have hEqA : A₁ h_drop = A₁' h_drop' := (hAS1 h_drop).det (hAS1' h_drop')
          have hU₂ : UnivPer j (A₁ h_drop) (A₃ h_drop') (R_H' h_drop') :=
            hEqA ▸ hHead' h_drop'
          have hEqH : RelEquiv (R_H h_drop) (R_H' h_drop') :=
            UnivPer.functional (hHead h_drop) hU₂
          exact ⟨h_drop', (hEqH.iff _ _).mp h0⟩
        · rintro ⟨h_drop', h0'⟩
          have h_drop : R_T (envDrop ρ) (envDrop ρ') := (hEqT.iff _ _).mpr h_drop'
          have hEqA : A₁ h_drop = A₁' h_drop' := (hAS1 h_drop).det (hAS1' h_drop')
          have hU₂ : UnivPer j (A₁ h_drop) (A₃ h_drop') (R_H' h_drop') :=
            hEqA ▸ hHead' h_drop'
          have hEqH : RelEquiv (R_H h_drop) (R_H' h_drop') :=
            UnivPer.functional (hHead h_drop) hU₂
          exact ⟨h_drop, (hEqH.iff _ _).mpr h0'⟩
      exact hR.trans (hEqExt.trans hR'.symm)

/-- Symmetry of the context PER `Γ ≈ Γ' ↘ R` and of `R`. -/
theorem CtxPer.symm_both {Γ Γ' : Ctx} {R : Env → Env → Prop}
    (h : CtxPer Γ Γ' R) :
    CtxPer Γ' Γ R ∧ (∀ {ρ ρ' : Env}, R ρ ρ' → R ρ' ρ) := by
  induction h with
  | emp hR =>
    refine ⟨CtxPer.emp hR, fun _ => (hR.iff _ _).mpr trivial⟩
  | @ext Γ₁ Γ₂ S₁ S₂ i R_T A₁ A₂ R_H R₀ _ hPerT hAS1 hAS2 hHead hR ih =>
    let A₂' : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D := fun h => A₂ (hPerT.symm h)
    let A₁' : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D := fun h => A₁ (hPerT.symm h)
    let R_H' : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D → D → Prop := fun h => R_H (hPerT.symm h)
    have hAS2' : ∀ {ρ ρ' : Env} (h : R_T ρ ρ'), Eval S₂ ρ (A₂' h) :=
      fun h => hAS2 (hPerT.symm h)
    have hAS1' : ∀ {ρ ρ' : Env} (h : R_T ρ ρ'), Eval S₁ ρ' (A₁' h) :=
      fun h => hAS1 (hPerT.symm h)
    have hHead' : ∀ {ρ ρ' : Env} (h : R_T ρ ρ'), UnivPer i (A₂' h) (A₁' h) (R_H' h) :=
      fun h => (hHead (hPerT.symm h)).symm
    have hEqH_all : ∀ {ρ ρ' : Env} (h : R_T ρ ρ'), RelEquiv (R_H h) (R_H' h) := by
      intro ρ ρ' h
      have h_rev : R_T ρ' ρ := hPerT.symm h
      have h_self : R_T ρ ρ := hPerT.self_left h
      have hEqA1 : A₁ h = A₁ h_self := (hAS1 h).det (hAS1 h_self)
      have hU_self1 : UnivPer i (A₁ h) (A₂ h_self) (R_H h_self) := hEqA1 ▸ hHead h_self
      have hEq1 : RelEquiv (R_H h) (R_H h_self) := UnivPer.functional (hHead h) hU_self1
      have hEqA2 : A₂ h_self = A₂ h_rev := (hAS2 h_self).det (hAS2 h_rev)
      have hU_rev_sym : UnivPer i (A₂ h_self) (A₁ h_rev) (R_H h_rev) :=
        hEqA2 ▸ (hHead h_rev).symm
      have hEq2 : RelEquiv (R_H h_self) (R_H h_rev) :=
        UnivPer.functional (hHead h_self).symm hU_rev_sym
      exact hEq1.trans hEq2
    have hEqExt : RelEquiv R₀ (CtxExtPer R_T R_H') := by
      refine relEquiv_iff.mpr (fun ρ ρ' => (hR.iff ρ ρ').trans ?_)
      constructor
      · rintro ⟨h_drop, h0⟩
        exact ⟨h_drop, ((hEqH_all h_drop).iff _ _).mp h0⟩
      · rintro ⟨h_drop, h0'⟩
        exact ⟨h_drop, ((hEqH_all h_drop).iff _ _).mpr h0'⟩
    refine ⟨CtxPer.ext ih.1 hPerT hAS2' hAS1' hHead' hEqExt, fun {ρ ρ'} hρρ' => ?_⟩
    rcases (hR.iff ρ ρ').mp hρρ' with ⟨h_drop, h0⟩
    have h_drop_rev : R_T (envDrop ρ') (envDrop ρ) := hPerT.symm h_drop
    have h0_sym : R_H h_drop (ρ' 0) (ρ 0) := (hHead h_drop).rel_symm h0
    have h0_rev : R_H h_drop_rev (ρ' 0) (ρ 0) :=
      ((hEqH_all h_drop_rev).iff _ _).mpr h0_sym
    exact (hR.iff ρ' ρ).mpr ⟨h_drop_rev, h0_rev⟩

/-- Symmetry of the context PER `Γ ≈ Γ' ↘ R` in its context arguments. -/
@[symm]
theorem CtxPer.symm {Γ Γ' : Ctx} {R : Env → Env → Prop}
    (h : CtxPer Γ Γ' R) : CtxPer Γ' Γ R :=
  h.symm_both.1

/-- Symmetry of any environment relation `R` returned by `Γ ≈ Γ' ↘ R`. -/
theorem CtxPer.rel_symm {Γ Γ' : Ctx} {R : Env → Env → Prop}
    (h : CtxPer Γ Γ' R) {ρ ρ' : Env} (hρ : R ρ ρ') : R ρ' ρ :=
  h.symm_both.2 hρ

/-- Transitivity of the context PER `Γ₁ ≈ Γ₂ ↘ R`
and of `R`. -/
theorem CtxPer.trans_both {Γ₁ Γ₂ : Ctx} {R : Env → Env → Prop}
    (h1 : CtxPer Γ₁ Γ₂ R) :
    (∀ {Γ₃ : Ctx} {R' : Env → Env → Prop}, CtxPer Γ₂ Γ₃ R' → CtxPer Γ₁ Γ₃ R) ∧
    (∀ {ρ₁ ρ₂ ρ₃ : Env}, R ρ₁ ρ₂ → R ρ₂ ρ₃ → R ρ₁ ρ₃) := by
  induction h1 with
  | emp hR1 =>
    refine ⟨fun h2 => ?_, fun _ _ => (hR1.iff _ _).mpr trivial⟩
    cases h2 with
    | emp _ => exact CtxPer.emp hR1
  | @ext Γ₁ Γ₂ S₁ S₂ i R_T A₁ A₂ R_H R₀ hT1 hPerT hAS1 hAS2 hHead1 hR1 ih =>
    refine ⟨fun h2 => ?_, fun {ρ₁ ρ₂ ρ₃} h12 h23 => ?_⟩
    · cases h2 with
      | @ext _ Γ₃ _ S₃ j R_T' A₂' A₃ R_H' R₀' hT2 _ hAS2' hAS3 hHead2 _ =>
        have hEqT : RelEquiv R_T R_T' := CtxPer.functional hT1.symm hT2
        let A₁'' : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D := fun h => A₁ (hPerT.self_left h)
        let A₃'' : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D := fun h => A₃ ((hEqT.iff _ _).mp h)
        let R_H'' : ∀ {ρ ρ' : Env}, R_T ρ ρ' → D → D → Prop :=
          fun h => R_H (hPerT.self_left h)
        have hAS1'' : ∀ {ρ ρ' : Env} (h : R_T ρ ρ'), Eval S₁ ρ (A₁'' h) :=
          fun h => hAS1 (hPerT.self_left h)
        have hAS3'' : ∀ {ρ ρ' : Env} (h : R_T ρ ρ'), Eval S₃ ρ' (A₃'' h) :=
          fun h => hAS3 ((hEqT.iff _ _).mp h)
        have hHead'' : ∀ {ρ ρ' : Env} (h : R_T ρ ρ'),
            UnivPer i (A₁'' h) (A₃'' h) (R_H'' h) := by
          intro ρ ρ' h
          have h_self : R_T ρ ρ := hPerT.self_left h
          have h' : R_T' ρ ρ' := (hEqT.iff ρ ρ').mp h
          have hEqA2 : A₂ h_self = A₂' h' := (hAS2 h_self).det (hAS2' h')
          have hU2 : UnivPer j (A₂ h_self) (A₃ h') (R_H' h') := hEqA2 ▸ hHead2 h'
          exact (hHead1 h_self).trans hU2
        have hEqExt : RelEquiv R₀ (CtxExtPer R_T R_H'') := by
          refine relEquiv_iff.mpr (fun ρ ρ' => (hR1.iff ρ ρ').trans ?_)
          constructor
          · rintro ⟨h_drop, h0⟩
            have h_self : R_T (envDrop ρ) (envDrop ρ) := hPerT.self_left h_drop
            have hEqA1 : A₁ h_drop = A₁ h_self := (hAS1 h_drop).det (hAS1 h_self)
            have hU_self : UnivPer i (A₁ h_drop) (A₂ h_self) (R_H h_self) :=
              hEqA1 ▸ hHead1 h_self
            have hEqH : RelEquiv (R_H h_drop) (R_H h_self) :=
              UnivPer.functional (hHead1 h_drop) hU_self
            exact ⟨h_drop, (hEqH.iff _ _).mp h0⟩
          · rintro ⟨h_drop, h0'⟩
            have h_self : R_T (envDrop ρ) (envDrop ρ) := hPerT.self_left h_drop
            have hEqA1 : A₁ h_drop = A₁ h_self := (hAS1 h_drop).det (hAS1 h_self)
            have hU_self : UnivPer i (A₁ h_drop) (A₂ h_self) (R_H h_self) :=
              hEqA1 ▸ hHead1 h_self
            have hEqH : RelEquiv (R_H h_drop) (R_H h_self) :=
              UnivPer.functional (hHead1 h_drop) hU_self
            exact ⟨h_drop, (hEqH.iff _ _).mpr h0'⟩
        exact CtxPer.ext (ih.1 hT2) hPerT hAS1'' hAS3'' hHead'' hEqExt
    · rcases (hR1.iff ρ₁ ρ₂).mp h12 with ⟨hd12, h0_12⟩
      rcases (hR1.iff ρ₂ ρ₃).mp h23 with ⟨hd23, h0_23⟩
      have hd13 : R_T (envDrop ρ₁) (envDrop ρ₃) := hPerT.trans hd12 hd23
      have hEqA1 : A₁ hd12 = A₁ hd13 := (hAS1 hd12).det (hAS1 hd13)
      have hU13 : UnivPer i (A₁ hd12) (A₂ hd13) (R_H hd13) := hEqA1 ▸ hHead1 hd13
      have hEq1 : RelEquiv (R_H hd12) (R_H hd13) := UnivPer.functional (hHead1 hd12) hU13
      have hEqA2 : A₂ hd23 = A₂ hd13 := (hAS2 hd23).det (hAS2 hd13)
      have hU13_sym : UnivPer i (A₂ hd23) (A₁ hd13) (R_H hd13) :=
        hEqA2.symm ▸ (hHead1 hd13).symm
      have hEq2 : RelEquiv (R_H hd23) (R_H hd13) :=
        UnivPer.functional (hHead1 hd23).symm hU13_sym
      have h0_12' : R_H hd13 (ρ₁ 0) (ρ₂ 0) := (hEq1.iff _ _).mp h0_12
      have h0_23' : R_H hd13 (ρ₂ 0) (ρ₃ 0) := (hEq2.iff _ _).mp h0_23
      have h0_13 : R_H hd13 (ρ₁ 0) (ρ₃ 0) := (hHead1 hd13).rel_trans h0_12' h0_23'
      exact (hR1.iff ρ₁ ρ₃).mpr ⟨hd13, h0_13⟩

/-- Transitivity of the context PER `Γ₁ ≈ Γ₂ ↘ R` across `Γ₂ ≈ Γ₃ ↘ R'`. -/
theorem CtxPer.trans {Γ₁ Γ₂ Γ₃ : Ctx} {R R' : Env → Env → Prop}
    (h1 : CtxPer Γ₁ Γ₂ R) (h2 : CtxPer Γ₂ Γ₃ R') : CtxPer Γ₁ Γ₃ R :=
  h1.trans_both.1 h2

/-- Transitivity of any environment relation `R` returned by `Γ₁ ≈ Γ₂ ↘ R`. -/
theorem CtxPer.rel_trans {Γ₁ Γ₂ : Ctx} {R : Env → Env → Prop}
    (h : CtxPer Γ₁ Γ₂ R) {ρ₁ ρ₂ ρ₃ : Env} (h12 : R ρ₁ ρ₂) (h23 : R ρ₂ ρ₃) :
    R ρ₁ ρ₃ :=
  h.trans_both.2 h12 h23

/-- Every environment relation `R` returned by `Γ ≈ Γ' ↘ R` is a PER (`IsPer R`). -/
theorem CtxPer.isPer {Γ Γ' : Ctx} {R : Env → Env → Prop}
    (h : CtxPer Γ Γ' R) : IsPer R :=
  isPer_iff.mpr ⟨h.rel_symm, h.rel_trans⟩

/-- Left self-relatedness `Γ ≈ Γ ↘ R` from `Γ ≈ Γ' ↘ R`. -/
theorem CtxPer.self_left {Γ Γ' : Ctx} {R : Env → Env → Prop}
    (h : CtxPer Γ Γ' R) : CtxPer Γ Γ R :=
  h.trans h.symm

/-- Right self-relatedness `Γ' ≈ Γ' ↘ R` from `Γ ≈ Γ' ↘ R`. -/
theorem CtxPer.self_right {Γ Γ' : Ctx} {R : Env → Env → Prop}
    (h : CtxPer Γ Γ' R) : CtxPer Γ' Γ' R :=
  h.symm.trans h

/-- If `Γ <: Γ'`, `Γ ≈ Γ ↘ R`, and
`Γ' ≈ Γ' ↘ R'`, then `ρ ≈ ρ' ∈ R` implies `ρ ≈ ρ' ∈ R'`. -/
theorem CtxSubty.respects {Γ Γ' : Ctx} {R R' : Env → Env → Prop}
    (hsub : CtxSubty Γ Γ') (hΓ : CtxPer Γ Γ R) (hΓ' : CtxPer Γ' Γ' R')
    {ρ ρ' : Env} (hρ : R ρ ρ') : R' ρ ρ' := by
  induction hsub generalizing R R' ρ ρ' with
  | emp =>
    cases hΓ' with
    | emp hR' => exact (hR'.iff ρ ρ').mpr trivial
  | @ext Γ₁ Γ₂ S₁ S₂ i R_T R₁ R₂ A A' _ hT hAS hAS' hSubHead hExt1 hExt2 ih =>
    have hEq1 : RelEquiv R R₁ := CtxPer.functional hΓ hExt1
    have hEq2 : RelEquiv R' R₂ := CtxPer.functional hΓ' hExt2
    have hρ1 : R₁ ρ ρ' := (hEq1.iff ρ ρ').mp hρ
    apply (hEq2.iff ρ ρ').mpr
    cases hExt1 with
    | @ext _ _ _ _ i1 R_T1 A₁ B₁ R_H1 _ hT1 _ hAS1 _ hHead1 hR1 =>
      cases hExt2 with
      | @ext _ _ _ _ i2 R_T2 A₂ B₂ R_H2 _ hT2 _ hAS2 _ hHead2 hR2 =>
        rcases (hR1.iff ρ ρ').mp hρ1 with ⟨hd1, h0_1⟩
        have hEqT : RelEquiv R_T1 R_T := CtxPer.functional hT1 hT
        have hd_T : R_T (envDrop ρ) (envDrop ρ') := (hEqT.iff _ _).mp hd1
        have hd_T_self : R_T (envDrop ρ) (envDrop ρ) := hT.isPer.self_left hd_T
        have hd2 : R_T2 (envDrop ρ) (envDrop ρ') := ih hT1 hT2 hd1
        have hEqA1 : A hd_T_self = A₁ hd1 := (hAS hd_T_self).det (hAS1 hd1)
        have hEqA2 : A' hd_T_self = A₂ hd2 := (hAS' hd_T_self).det (hAS2 hd2)
        have hSubA : SemSubty i (A₁ hd1) (A₂ hd2) :=
          hEqA1 ▸ hEqA2 ▸ hSubHead hd_T_self
        let k := max i (max i1 i2)
        have hSubA_k : SemSubty k (A₁ hd1) (A₂ hd2) :=
          hSubA.cumul (Nat.le_max_left i (max i1 i2))
        have hUA1_k : UnivPer k (A₁ hd1) (B₁ hd1) (R_H1 hd1) :=
          (hHead1 hd1).cumul
            (Nat.le_trans (Nat.le_max_left i1 i2) (Nat.le_max_right i (max i1 i2)))
        have hUA2_k : UnivPer k (A₂ hd2) (B₂ hd2) (R_H2 hd2) :=
          (hHead2 hd2).cumul
            (Nat.le_trans (Nat.le_max_right i1 i2) (Nat.le_max_right i (max i1 i2)))
        have h0_2 : R_H2 hd2 (ρ 0) (ρ' 0) :=
          hSubA_k.respects hUA1_k hUA2_k h0_1
        exact (hR2.iff ρ ρ').mpr ⟨hd2, h0_2⟩

private theorem CtxPer.exists_initEnv_aux {Γ Γ' : Ctx} {R : Env → Env → Prop}
    (h : CtxPer Γ Γ' R) (hEq : Γ = Γ') : ∃ ρ : Env, InitEnv Γ ρ ∧ R ρ ρ := by
  induction h with
  | emp hR =>
    exact ⟨fun _ => .ze, InitEnv.nil, (hR.iff _ _).mpr trivial⟩
  | @ext Γ₁ Γ₂ S₁ S₂ i R_T A₁ A₂ R_H R₀ _ _ hAS1 hAS2 hHead hR ih =>
    injection hEq with hS hΓ12
    subst hS hΓ12
    rcases ih rfl with ⟨ρ₀, hInit₀, hρ₀⟩
    let ρ₁ : Env := envExt ρ₀ (.up (A₁ hρ₀) (.var Γ₁.length))
    have hInit₁ : InitEnv (S₁ :: Γ₁) ρ₁ := InitEnv.cons hInit₀ (hAS1 hρ₀)
    have hEqA : A₁ hρ₀ = A₂ hρ₀ := (hAS1 hρ₀).det (hAS2 hρ₀)
    have hUA : UnivPer i (A₁ hρ₀) (A₁ hρ₀) (R_H hρ₀) := hEqA ▸ hHead hρ₀
    have hInH : R_H hρ₀ (.up (A₁ hρ₀) (.var Γ₁.length)) (.up (A₁ hρ₀) (.var Γ₁.length)) :=
      hUA.ne_in_rel (PerNe.var Γ₁.length)
    have hρ₁ : R₀ ρ₁ ρ₁ := by
      apply (hR.iff ρ₁ ρ₁).mpr
      dsimp only [CtxExtPer, ρ₁]
      rw [envDrop_envExt]
      exact ⟨hρ₀, hInH⟩
    exact ⟨ρ₁, hInit₁, hρ₁⟩

/-- Every valid context PER `Γ ≈ Γ ↘ R` admits an initial environment `↑^Γ` that is
self-related in `R`. -/
theorem CtxPer.exists_initEnv {Γ : Ctx} {R : Env → Env → Prop}
    (h : CtxPer Γ Γ R) : ∃ ρ : Env, InitEnv Γ ρ ∧ R ρ ρ :=
  h.exists_initEnv_aux rfl

/-- If `Γ ≈ Γ ↘ R` and `↑^Γ ↘ ρ`, then
`ρ ≈ ρ ∈ R`. -/
theorem CtxPer.init_in_per {Γ : Ctx} {R : Env → Env → Prop} {ρ : Env}
    (h : CtxPer Γ Γ R) (hρ : InitEnv Γ ρ) : R ρ ρ := by
  rcases h.exists_initEnv with ⟨ρ', hρ', hIn⟩
  cases hρ.det hρ'
  exact hIn

end Papers.arxiv_2610_21131
