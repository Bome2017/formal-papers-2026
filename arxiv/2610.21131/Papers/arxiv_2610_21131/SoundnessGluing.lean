module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.CompletenessSubst

/-!
# Kripke Gluing Model Definitions (`sec_sound.tex:1–293`)

This module formalizes Kripke weakenings, concrete syntactic-semantic gluing predicates, the
stratified Kripke type gluing relation `𝒰_i^*`, and the wrapped realizability predicates `⊥_i^a`
and `⊤_i^a` (Sections 7.1–7.3) of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `KripkeWk`, `KripkeWk.wkTyping`, `KripkeWk.comp`, `KripkeWk.length_gt_and_zero`: Kripke
  weakenings (compositions of `⇑`) and their typing, composition, and de Bruijn level-to-index
  laws.
* `TyPred`, `TmPred`, `TyPredEquiv`, `TmPredEquiv`: syntactic-semantic gluing predicate types and
  pointwise equivalences.
* `NeuTypePred`, `NePred`, `NeuTermPred`, `NatTypePred`, `NatValPred`, `NatTermPred`,
  `PiTypePred`, `PiTermPred`, `UnivTypePred`, `UnivTermPredAt`, `UnivTermPred`, `NfPred`:
  concrete type, term, neutral, and normal-form gluing predicates.
* `UnivGluingAt`, `UnivGluing`, `GluBotTm`, `GluTopTy`, `GluTopTm`: stratified Kripke type
  gluing relation `a ∈ 𝒰_i^* ↘ P ↘ El` and wrapped realizability predicates `⊥_i^a`, `⊤_i^a`.

## Source correspondence

* Kripke weakenings: `\label{def:kripke-wk}` (`KripkeWk`), `\label{lem:kweak-is-wk}`
  (`KripkeWk.wkTyping`), `\label{lem:kweak-comp}` (`KripkeWk.comp`).
* Concrete and wrapped gluing predicates: `\label{def:gluing-univ}` (`UnivGluingAt`,
  `UnivGluing`), `\label{def:neu-type-pred}` (`NeuTypePred`), `\label{def:neu-term-pred}`
  (`NeuTermPred`), `\label{def:nat-type-pred}` (`NatTypePred`), `\label{def:nat-term-pred}`
  (`NatValPred`, `NatTermPred`), `\label{def:pi-type-pred}` (`PiTypePred`),
  `\label{def:pi-term-pred}` (`PiTermPred`), `\label{def:univ-type-pred}` (`UnivTypePred`),
  `\label{def:univ-term-pred}` (`UnivTermPredAt`, `UnivTermPred`), `\label{def:nf-pred}`
  (`NfPred`), `\label{def:ne-pred}` (`NePred`), `\label{def:glu-wrapped}` (`GluBotTm`,
  `GluTopTy`, `GluTopTm`).

## Formalization Notes

* `UnivGluing.gNe` includes the neutral self-relatedness premise `PerNe e e` required for
  `UnivGluing.implies_per` (`sec_sound.tex:104–108, 792–793`; necessity witnessed by
  `gNeWithoutPerNe_not_implies_per` in `SoundnessGluingProps.lean`).
* `NatValPred.ne` uses `NePred` (`sec_sound.tex:183–185`, rule `GN-Ne`; necessity witnessed by
  `gnNe_neuTermPred_counterexample` in `SoundnessNbe.lean`).
* See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Auxiliary Substitution and Weakening Identities -/

/-- Substituting `(ι(φ), s/x)` into a binder-weakened expression `T[q(ψ)]` equals substituting
`(ι(ψ ∘ φ), s/x)` into `T`. -/
theorem Exp.wk_wkQ_subst_ext_wkToSubst (T : Exp) (ψ φ : Wk) (s : Exp) :
    (T.wk (wkQ ψ)).subst (substExt (wkToSubst φ) s) =
      T.subst (substExt (wkToSubst (wkComp ψ φ)) s) := by
  rw [T.wk_eq_subst_wkToSubst (wkQ ψ), wkToSubst_q, T.subst_substQ_ext_wk,
    substWk_eq_substComp, ← wkToSubst_comp]

/-- Single substitution `[s/x]` after lifted weakening `q(φ)` equals `(ι(φ), s/x)`. -/
theorem Exp.wk_wkQ_substSingle (T : Exp) (φ : Wk) (s : Exp) :
    (T.wk (wkQ φ)).subst (substSingle s) = T.subst (substExt (wkToSubst φ) s) := by
  rw [T.wk_eq_subst_wkToSubst (wkQ φ), wkToSubst_q, T.subst_substQ_substSingle]

/-- Substituting `(ι(φ ∘ ⇑), x_0/x)` into `T` simplifies to `T[q(φ)]`. -/
theorem Exp.subst_ext_wkToSubst_shift_var_zero (T : Exp) (φ : Wk) :
    T.subst (substExt (wkToSubst (wkComp φ wkShift)) (.var 0)) = T.wk (wkQ φ) := by
  rw [wkToSubst_comp, ← substWk_eq_substComp, ← substQ_eq_substExt, ← wkToSubst_q,
    ← T.wk_eq_subst_wkToSubst]

/-- Pointwise weakening of a composed substitution `τ ∘ σ` associates into the right factor. -/
theorem substWk_substComp_right (τ σ : Subst) (ψ : Wk) :
    substWk (substComp τ σ) ψ = substComp τ (substWk σ ψ) := by
  rw [substWk_eq_substComp, substComp_assoc, ← substWk_eq_substComp]

/-! ## Section 7.1: Kripke Weakenings (`\label{sec:sound:wk}`, `sec_sound.tex:19–83`) -/

/-- Kripke weakenings `Γ ⊢_k φ : Δ`, consisting of finite compositions of shifts `⇑` extending
`Δ` on the left to a well-formed context `Γ`. -/
inductive KripkeWk : Ctx → Wk → Ctx → Prop where
  /-- Identity Kripke weakening `Γ ⊢_k id : Γ` on a well-formed context. -/
  | id {Γ : Ctx} : CtxWf Γ → KripkeWk Γ wkId Γ
  /-- Extended Kripke weakening `Γ, x : S ⊢_k φ ∘ ⇑ : Δ` appending a well-typed binding. -/
  | shift {Γ Δ : Ctx} {φ : Wk} {S : Exp} {i : ℕ} :
      KripkeWk Γ φ Δ → Typing Γ S (.ty i) → KripkeWk (S :: Γ) (wkComp φ wkShift) Δ

/-- The target context `Γ` of a Kripke weakening `Γ ⊢_k φ : Δ` is well-formed. -/
theorem KripkeWk.ctxWf_left {Γ Δ : Ctx} {φ : Wk} (h : KripkeWk Γ φ Δ) : CtxWf Γ := by
  induction h with
  | id hΓ => exact hΓ
  | shift _ hS ih => exact CtxWf.ext ih hS

/-- The source context `Δ` of a Kripke weakening `Γ ⊢_k φ : Δ` is well-formed. -/
theorem KripkeWk.ctxWf_right {Γ Δ : Ctx} {φ : Wk} (h : KripkeWk Γ φ Δ) : CtxWf Δ := by
  induction h with
  | id hΓ => exact hΓ
  | shift _ _ ih => exact ih

/-- Every Kripke weakening `Γ ⊢_k φ : Δ` is a well-typed syntactic weakening `Γ ⊢_w φ : Δ`. -/
theorem KripkeWk.wkTyping {Γ Δ : Ctx} {φ : Wk} (h : KripkeWk Γ φ Δ) : WkTyping Γ φ Δ := by
  induction h with
  | id hΓ => exact wkTyping_id hΓ
  | shift hφ hS ih => exact wkTyping_comp (wkTyping_shift hφ.ctxWf_left hS) ih

/-- Single shift `⇑` from `Γ` to `S :: Γ` is a Kripke weakening when `⊢ Γ` and `Γ ⊢ S : Ty_i`. -/
theorem KripkeWk.single_shift {Γ : Ctx} {S : Exp} {i : ℕ}
    (hΓ : CtxWf Γ) (hS : Typing Γ S (.ty i)) :
    KripkeWk (S :: Γ) wkShift Γ := by
  simpa only [wkComp_id_left] using KripkeWk.shift (KripkeWk.id hΓ) hS

/-- Diagrammatic composition of Kripke weakenings: if `Γ ⊢_k ψ : Δ` and `Δ' ⊢_k φ : Γ`, then
`Δ' ⊢_k ψ ∘ φ : Δ`. -/
theorem KripkeWk.comp {Γ Δ Δ' : Ctx} {ψ φ : Wk}
    (hψ : KripkeWk Γ ψ Δ) (hφ : KripkeWk Δ' φ Γ) :
    KripkeWk Δ' (wkComp ψ φ) Δ := by
  induction hφ with
  | id _ =>
    rw [wkComp_id_right]
    exact hψ
  | shift _ hS ih =>
    rw [← wkComp_assoc]
    exact KripkeWk.shift (ih hψ) hS

/-- Any Kripke weakening `Δ' ⊢_k φ : (S :: Γ)` strictly increases context length over `Γ` and
maps index `0` to the de Bruijn index `|Δ'| - |Γ| - 1` corresponding to level `|Γ|`. -/
theorem KripkeWk.length_gt_and_zero {Δ' Γ : Ctx} {φ : Wk} {S : Exp}
    (h : KripkeWk Δ' φ (S :: Γ)) :
    Γ.length < Δ'.length ∧ φ 0 = Δ'.length - Γ.length - 1 := by
  generalize hΔ : S :: Γ = Δ at h
  induction h with
  | id _ =>
    subst hΔ
    simp
  | shift _ _ ih =>
    rcases ih hΔ with ⟨hlt, h0⟩
    simp only [List.length_cons, wkComp_apply, wkShift_apply, h0]
    omega

/-! ## Sections 7.2 & 7.3: Concrete Predicates and Stratified Type Gluing `𝒰_i^*`
(`\label{sec:sound:gluing}`, `sec_sound.tex:85–292`) -/

/-- Unary syntactic type gluing predicates over `(Γ, S)`. -/
abbrev TyPred : Type := Ctx → Exp → Prop

/-- Syntactic-semantic term gluing predicates over `(Γ, t, S, b)`. -/
abbrev TmPred : Type := Ctx → Exp → Exp → D → Prop

/-- Pointwise logical equivalence of type gluing predicates. -/
def TyPredEquiv (P₁ P₂ : TyPred) : Prop := ∀ Γ S, P₁ Γ S ↔ P₂ Γ S

@[simp] theorem tyPredEquiv_iff {P₁ P₂ : TyPred} :
    TyPredEquiv P₁ P₂ ↔ ∀ Γ S, P₁ Γ S ↔ P₂ Γ S := Iff.rfl

/-- Pointwise elimination of `TyPredEquiv`. -/
theorem TyPredEquiv.iff {P₁ P₂ : TyPred} (h : TyPredEquiv P₁ P₂) (Γ : Ctx) (S : Exp) :
    P₁ Γ S ↔ P₂ Γ S :=
  h Γ S

/-- Forward implication of `TyPredEquiv`. -/
theorem TyPredEquiv.mp {P₁ P₂ : TyPred} (h : TyPredEquiv P₁ P₂) {Γ : Ctx} {S : Exp} :
    P₁ Γ S → P₂ Γ S :=
  (h Γ S).mp

/-- Backward implication of `TyPredEquiv`. -/
theorem TyPredEquiv.mpr {P₁ P₂ : TyPred} (h : TyPredEquiv P₁ P₂) {Γ : Ctx} {S : Exp} :
    P₂ Γ S → P₁ Γ S :=
  (h Γ S).mpr

/-- Reflexivity of `TyPredEquiv`. -/
@[refl] theorem TyPredEquiv.refl (P : TyPred) : TyPredEquiv P P := fun _ _ => Iff.rfl

/-- Symmetry of `TyPredEquiv`. -/
@[symm] theorem TyPredEquiv.symm {P₁ P₂ : TyPred} (h : TyPredEquiv P₁ P₂) : TyPredEquiv P₂ P₁ :=
  fun Γ S => (h Γ S).symm

/-- Transitivity of `TyPredEquiv`. -/
@[trans] theorem TyPredEquiv.trans {P₁ P₂ P₃ : TyPred}
    (h1 : TyPredEquiv P₁ P₂) (h2 : TyPredEquiv P₂ P₃) : TyPredEquiv P₁ P₃ :=
  fun Γ S => (h1 Γ S).trans (h2 Γ S)

/-- Pointwise logical equivalence of term gluing predicates. -/
def TmPredEquiv (El₁ El₂ : TmPred) : Prop := ∀ Γ t S b, El₁ Γ t S b ↔ El₂ Γ t S b

@[simp] theorem tmPredEquiv_iff {El₁ El₂ : TmPred} :
    TmPredEquiv El₁ El₂ ↔ ∀ Γ t S b, El₁ Γ t S b ↔ El₂ Γ t S b := Iff.rfl

/-- Pointwise elimination of `TmPredEquiv`. -/
theorem TmPredEquiv.iff {El₁ El₂ : TmPred} (h : TmPredEquiv El₁ El₂)
    (Γ : Ctx) (t S : Exp) (b : D) : El₁ Γ t S b ↔ El₂ Γ t S b :=
  h Γ t S b

/-- Forward implication of `TmPredEquiv`. -/
theorem TmPredEquiv.mp {El₁ El₂ : TmPred} (h : TmPredEquiv El₁ El₂)
    {Γ : Ctx} {t S : Exp} {b : D} : El₁ Γ t S b → El₂ Γ t S b :=
  (h Γ t S b).mp

/-- Backward implication of `TmPredEquiv`. -/
theorem TmPredEquiv.mpr {El₁ El₂ : TmPred} (h : TmPredEquiv El₁ El₂)
    {Γ : Ctx} {t S : Exp} {b : D} : El₂ Γ t S b → El₁ Γ t S b :=
  (h Γ t S b).mpr

/-- Reflexivity of `TmPredEquiv`. -/
@[refl] theorem TmPredEquiv.refl (El : TmPred) : TmPredEquiv El El := fun _ _ _ _ => Iff.rfl

/-- Symmetry of `TmPredEquiv`. -/
@[symm] theorem TmPredEquiv.symm {El₁ El₂ : TmPred} (h : TmPredEquiv El₁ El₂) :
    TmPredEquiv El₂ El₁ := fun Γ t S b => (h Γ t S b).symm

/-- Transitivity of `TmPredEquiv`. -/
@[trans] theorem TmPredEquiv.trans {El₁ El₂ El₃ : TmPred}
    (h1 : TmPredEquiv El₁ El₂) (h2 : TmPredEquiv El₂ El₃) : TmPredEquiv El₁ El₃ :=
  fun Γ t S b => (h1 Γ t S b).trans (h2 Γ t S b)

/-- Concrete gluing predicate for a neutral semantic type `e ∈ Dn` at universe level `i`. -/
def NeuTypePred (i : ℕ) (e : Dn) : TyPred :=
  fun Γ S =>
    Typing Γ S (.ty i) ∧
    ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
      ∃ u : Exp, ReadNe Δ.length e u ∧ TermEq Δ (S.wk φ) u (.ty i)

@[simp]
theorem neuTypePred_iff {i : ℕ} {e : Dn} {Γ : Ctx} {S : Exp} :
    NeuTypePred i e Γ S ↔
      (Typing Γ S (.ty i) ∧
        ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
          ∃ u : Exp, ReadNe Δ.length e u ∧ TermEq Δ (S.wk φ) u (.ty i)) :=
  Iff.rfl

/-- Concrete neutral gluing predicate relating a well-typed term `Γ ⊢ t : S` to a semantic
neutral `w ∈ Dn` across all Kripke weakenings. -/
def NePred (Γ : Ctx) (t S : Exp) (w : Dn) : Prop :=
  Typing Γ t S ∧
  PerNe w w ∧
  ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
    ∃ u : Exp, ReadNe Δ.length w u ∧ TermEq Δ (t.wk φ) u (S.wk φ)

@[simp]
theorem nePred_iff {Γ : Ctx} {t S : Exp} {w : Dn} :
    NePred Γ t S w ↔
      (Typing Γ t S ∧
        PerNe w w ∧
        ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
          ∃ u : Exp, ReadNe Δ.length w u ∧ TermEq Δ (t.wk φ) u (S.wk φ)) :=
  Iff.rfl

/-- Concrete term gluing predicate for a neutral semantic type `e ∈ Dn` at universe level `i`. -/
def NeuTermPred (i : ℕ) (e : Dn) : TmPred :=
  fun Γ t S b =>
    NeuTypePred i e Γ S ∧ ∃ (A : D) (w : Dn), b = .up A w ∧ NePred Γ t S w

@[simp]
theorem neuTermPred_iff {i : ℕ} {e : Dn} {Γ : Ctx} {t S : Exp} {b : D} :
    NeuTermPred i e Γ t S b ↔
      (NeuTypePred i e Γ S ∧ ∃ (A : D) (w : Dn), b = .up A w ∧ NePred Γ t S w) :=
  Iff.rfl

/-- Concrete type gluing predicate for the natural number type `Nat` at universe level `i`. -/
def NatTypePred (i : ℕ) : TyPred :=
  fun Γ S => TermEq Γ S .nat (.ty i)

@[simp]
theorem natTypePred_iff {i : ℕ} {Γ : Ctx} {S : Exp} :
    NatTypePred i Γ S ↔ TermEq Γ S .nat (.ty i) :=
  Iff.rfl

/-- Inductive value gluing predicate relating syntactic terms of type `S` in `Γ` to semantic
`Nat` values (`ze`, `su`, or reflected neutrals `↑^N(w)`). -/
inductive NatValPred (Γ : Ctx) (S : Exp) : Exp → D → Prop where
  /-- Zero value gluing: `Γ ⊢ t ≈ ze : S`. -/
  | ze {t : Exp} :
      TermEq Γ t .ze S → NatValPred Γ S t .ze
  /-- Successor value gluing: `NatValPred Γ S t' b'` and `Γ ⊢ t ≈ su(t') : S`. -/
  | su {t t' : Exp} {b' : D} :
      NatValPred Γ S t' b' → TermEq Γ t (.su t') S → NatValPred Γ S t (.su b')
  /-- Neutral `Nat` value gluing from `NePred Γ t S w`. -/
  | ne {t : Exp} {w : Dn} :
      NePred Γ t S w → NatValPred Γ S t (.up .n w)

/-- Concrete term gluing predicate for the natural number type at universe level `i`. -/
def NatTermPred (i : ℕ) : TmPred :=
  fun Γ t S b => NatTypePred i Γ S ∧ NatValPred Γ S t b

@[simp]
theorem natTermPred_iff {i : ℕ} {Γ : Ctx} {t S : Exp} {b : D} :
    NatTermPred i Γ t S b ↔ NatTypePred i Γ S ∧ NatValPred Γ S t b :=
  Iff.rfl

/-- Concrete type gluing predicate for dependent product types at universe level `i`. -/
def PiTypePred (i : ℕ) (R_I : D → D → Prop) (P_I : TyPred) (El_I : TmPred)
    (P_O : ∀ {b : D}, R_I b b → TyPred) : TyPred :=
  fun Γ S =>
    ∃ S₁ S₂ : Exp,
      TermEq Γ S (.pi S₁ S₂) (.ty i) ∧
      (∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ → P_I Δ (S₁.wk φ)) ∧
      (∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ → ∀ {s : Exp} {b : D} (hb : R_I b b),
        El_I Δ s (S₁.wk φ) b → P_O hb Δ (S₂.subst (substExt (wkToSubst φ) s)))

@[simp]
theorem piTypePred_iff {i : ℕ} {R_I : D → D → Prop} {P_I : TyPred} {El_I : TmPred}
    {P_O : ∀ {b : D}, R_I b b → TyPred} {Γ : Ctx} {S : Exp} :
    PiTypePred i R_I P_I El_I P_O Γ S ↔
      ∃ S₁ S₂ : Exp,
        TermEq Γ S (.pi S₁ S₂) (.ty i) ∧
        (∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ → P_I Δ (S₁.wk φ)) ∧
        (∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ → ∀ {s : Exp} {b : D} (hb : R_I b b),
          El_I Δ s (S₁.wk φ) b → P_O hb Δ (S₂.subst (substExt (wkToSubst φ) s))) :=
  Iff.rfl

/-- Concrete term gluing predicate for dependent functions at universe level `i`. -/
def PiTermPred (i : ℕ) (R R_I : D → D → Prop) (P_I : TyPred) (El_I : TmPred)
    (P_O : ∀ {b : D}, R_I b b → TyPred) (El_O : ∀ {b : D}, R_I b b → TmPred) : TmPred :=
  fun Γ t S f =>
    Typing Γ t S ∧
    R f f ∧
    ∃ S₁ S₂ : Exp,
      TermEq Γ S (.pi S₁ S₂) (.ty i) ∧
      (∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ → P_I Δ (S₁.wk φ)) ∧
      (∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ → ∀ {s : Exp} {b : D} (hb : R_I b b),
        El_I Δ s (S₁.wk φ) b → P_O hb Δ (S₂.subst (substExt (wkToSubst φ) s))) ∧
      (∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ → ∀ {s : Exp} {b : D} (hb : R_I b b),
        El_I Δ s (S₁.wk φ) b →
        ∃ c : D, EvalApp f b c ∧
          El_O hb Δ (.app (t.wk φ) s) (S₂.subst (substExt (wkToSubst φ) s)) c)

@[simp]
theorem piTermPred_iff {i : ℕ} {R R_I : D → D → Prop} {P_I : TyPred} {El_I : TmPred}
    {P_O : ∀ {b : D}, R_I b b → TyPred} {El_O : ∀ {b : D}, R_I b b → TmPred}
    {Γ : Ctx} {t S : Exp} {f : D} :
    PiTermPred i R R_I P_I El_I P_O El_O Γ t S f ↔
      (Typing Γ t S ∧
        R f f ∧
        ∃ S₁ S₂ : Exp,
          TermEq Γ S (.pi S₁ S₂) (.ty i) ∧
          (∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ → P_I Δ (S₁.wk φ)) ∧
          (∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ → ∀ {s : Exp} {b : D} (hb : R_I b b),
            El_I Δ s (S₁.wk φ) b → P_O hb Δ (S₂.subst (substExt (wkToSubst φ) s))) ∧
          (∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ → ∀ {s : Exp} {b : D} (hb : R_I b b),
            El_I Δ s (S₁.wk φ) b →
            ∃ c : D, EvalApp f b c ∧
              El_O hb Δ (.app (t.wk φ) s) (S₂.subst (substExt (wkToSubst φ) s)) c)) :=
  Iff.rfl

/-- Concrete type gluing predicate for a lower universe code `U_j` at outer level `i`. -/
def UnivTypePred (i j : ℕ) : TyPred :=
  fun Γ S => TermEq Γ S (.ty j) (.ty i)

@[simp]
theorem univTypePred_iff {i j : ℕ} {Γ : Ctx} {S : Exp} :
    UnivTypePred i j Γ S ↔ TermEq Γ S (.ty j) (.ty i) :=
  Iff.rfl

/-- Concrete term gluing predicate for elements of a lower universe `U_j` at outer level `i`,
parameterized by the level-`j` gluing relation `G_j`. -/
def UnivTermPredAt (i j : ℕ) (G_j : D → TyPred → TmPred → Prop) : TmPred :=
  fun Γ t S b =>
    Typing Γ t S ∧
    TermEq Γ S (.ty j) (.ty i) ∧
    ∃ (P_b : TyPred) (El_b : TmPred), G_j b P_b El_b ∧ P_b Γ t

@[simp]
theorem univTermPredAt_iff {i j : ℕ} {G_j : D → TyPred → TmPred → Prop}
    {Γ : Ctx} {t S : Exp} {b : D} :
    UnivTermPredAt i j G_j Γ t S b ↔
      (Typing Γ t S ∧
        TermEq Γ S (.ty j) (.ty i) ∧
        ∃ (P_b : TyPred) (El_b : TmPred), G_j b P_b El_b ∧ P_b Γ t) :=
  Iff.rfl

/-- Concrete normal-form gluing predicate relating `Γ ⊢ t : S` to `↓^a(b)` via `ReadNf` across
all Kripke weakenings. -/
def NfPred (a : D) (Γ : Ctx) (t S : Exp) (b : D) : Prop :=
  Typing Γ t S ∧
  PerNf (.down a b) (.down a b) ∧
  ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
    ∃ w : Exp, ReadNf Δ.length (.down a b) w ∧ TermEq Δ (t.wk φ) w (S.wk φ)

@[simp]
theorem nfPred_iff {a : D} {Γ : Ctx} {t S : Exp} {b : D} :
    NfPred a Γ t S b ↔
      (Typing Γ t S ∧
        PerNf (.down a b) (.down a b) ∧
        ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
          ∃ w : Exp, ReadNf Δ.length (.down a b) w ∧ TermEq Δ (t.wk φ) w (S.wk φ)) :=
  Iff.rfl

/-- Single-level inductive definition of the type gluing model `a ∈ 𝒰_i^* ↘ P ↘ El`,
parameterized by the lower-level gluing relations `G_lt : ∀ j < i, D → TyPred → TmPred → Prop`. -/
inductive UnivGluingAt (i : ℕ) (G_lt : ∀ j < i, D → TyPred → TmPred → Prop) :
    D → TyPred → TmPred → Prop where
  /-- Neutral type gluing `↑^A(e) ∈ 𝒰_i^*` for a self-related neutral `e ≈ e ∈ Ne`. -/
  | gNe (A : D) {e : Dn} {P : TyPred} {El : TmPred} :
      PerNe e e →
      TyPredEquiv P (NeuTypePred i e) →
      TmPredEquiv El (NeuTermPred i e) →
      UnivGluingAt i G_lt (.up A e) P El
  /-- Natural number type gluing `N ∈ 𝒰_i^*`. -/
  | gNat {P : TyPred} {El : TmPred} :
      TyPredEquiv P (NatTypePred i) →
      TmPredEquiv El (NatTermPred i) →
      UnivGluingAt i G_lt .n P El
  /-- Universe code gluing `U_j ∈ 𝒰_i^*` for `j < i`. -/
  | gUniv {j : ℕ} {P : TyPred} {El : TmPred} (hj : j < i) :
      TyPredEquiv P (UnivTypePred i j) →
      TmPredEquiv El (UnivTermPredAt i j (G_lt j hj)) →
      UnivGluingAt i G_lt (.u j) P El
  /-- Dependent product type gluing `Π(a, T, ρ) ∈ 𝒰_i^*`. -/
  | gPi {a : D} {T : Exp} {ρ : Env}
      {R_I R : D → D → Prop}
      {P_I : TyPred} {El_I : TmPred}
      {P_O : ∀ {b : D}, R_I b b → TyPred}
      {El_O : ∀ {b : D}, R_I b b → TmPred}
      {P : TyPred} {El : TmPred} :
      UnivGluingAt i G_lt a P_I El_I →
      UnivPer i a a R_I →
      (∀ {b : D} (hb : R_I b b) {c : D},
        Eval T (envExt ρ b) c → UnivGluingAt i G_lt c (P_O hb) (El_O hb)) →
      UnivPer i (.pi a T ρ) (.pi a T ρ) R →
      TyPredEquiv P (PiTypePred i R_I P_I El_I P_O) →
      TmPredEquiv El (PiTermPred i R R_I P_I El_I P_O El_O) →
      UnivGluingAt i G_lt (.pi a T ρ) P El

/-- Stratified Kripke type gluing relation `a ∈ 𝒰_i^* ↘ P ↘ El`, defined by strong recursion on
the universe level `i : ℕ`. -/
def UnivGluing (i : ℕ) : D → TyPred → TmPred → Prop :=
  fun a P El => UnivGluingAt i (fun j _ => UnivGluing j) a P El
termination_by i

/-- Unfolding characterization of `UnivGluing` in terms of `UnivGluingAt`. -/
theorem univGluing_iff {i : ℕ} {a : D} {P : TyPred} {El : TmPred} :
    UnivGluing i a P El ↔ UnivGluingAt i (fun j _ => UnivGluing j) a P El := by
  conv_lhs => rw [UnivGluing]

/-- Concrete term gluing predicate for elements of `U_j` at outer level `i`. -/
def UnivTermPred (i j : ℕ) : TmPred :=
  UnivTermPredAt i j (UnivGluing j)

@[simp]
theorem univTermPred_iff {i j : ℕ} {Γ : Ctx} {t S : Exp} {b : D} :
    UnivTermPred i j Γ t S b ↔
      (Typing Γ t S ∧
        TermEq Γ S (.ty j) (.ty i) ∧
        ∃ (P_b : TyPred) (El_b : TmPred), UnivGluing j b P_b El_b ∧ P_b Γ t) :=
  Iff.rfl

/-- Constructor for neutral types `↑^A(e) ∈ 𝒰_i^* ↘ P ↘ El`. -/
theorem UnivGluing.gNe {i : ℕ} (A : D) {e : Dn} {P : TyPred} {El : TmPred}
    (he : PerNe e e) (hP : TyPredEquiv P (NeuTypePred i e))
    (hEl : TmPredEquiv El (NeuTermPred i e)) :
    UnivGluing i (.up A e) P El :=
  univGluing_iff.mpr (UnivGluingAt.gNe A he hP hEl)

/-- Constructor for the natural number type `N ∈ 𝒰_i^* ↘ P ↘ El`. -/
theorem UnivGluing.gNat {i : ℕ} {P : TyPred} {El : TmPred}
    (hP : TyPredEquiv P (NatTypePred i)) (hEl : TmPredEquiv El (NatTermPred i)) :
    UnivGluing i .n P El :=
  univGluing_iff.mpr (UnivGluingAt.gNat hP hEl)

/-- Constructor for universe codes `U_j ∈ 𝒰_i^* ↘ P ↘ El` with `j < i`. -/
theorem UnivGluing.gUniv {i j : ℕ} {P : TyPred} {El : TmPred} (hj : j < i)
    (hP : TyPredEquiv P (UnivTypePred i j)) (hEl : TmPredEquiv El (UnivTermPred i j)) :
    UnivGluing i (.u j) P El :=
  univGluing_iff.mpr (UnivGluingAt.gUniv hj hP hEl)

/-- Constructor for dependent product types `Π(a, T, ρ) ∈ 𝒰_i^* ↘ P ↘ El`. -/
theorem UnivGluing.gPi {i : ℕ} {a : D} {T : Exp} {ρ : Env} {R_I R : D → D → Prop}
    {P_I : TyPred} {El_I : TmPred} {P_O : ∀ {b : D}, R_I b b → TyPred}
    {El_O : ∀ {b : D}, R_I b b → TmPred} {P : TyPred} {El : TmPred}
    (hA : UnivGluing i a P_I El_I) (hRI : UnivPer i a a R_I)
    (hCod : ∀ {b : D} (hb : R_I b b) {c : D},
      Eval T (envExt ρ b) c → UnivGluing i c (P_O hb) (El_O hb))
    (hR : UnivPer i (.pi a T ρ) (.pi a T ρ) R)
    (hP : TyPredEquiv P (PiTypePred i R_I P_I El_I P_O))
    (hEl : TmPredEquiv El (PiTermPred i R R_I P_I El_I P_O El_O)) :
    UnivGluing i (.pi a T ρ) P El :=
  univGluing_iff.mpr (UnivGluingAt.gPi (univGluing_iff.mp hA) hRI
    (fun {_} hb {_} hc => univGluing_iff.mp (hCod hb hc)) hR hP hEl)

/-- Structural induction principle on `UnivGluing i a P El` at a fixed universe level `i`. -/
theorem UnivGluing.ind {i : ℕ}
    {motive : (a : D) → (P : TyPred) → (El : TmPred) → UnivGluing i a P El → Prop}
    (gNe : ∀ (A : D) (e : Dn) {P : TyPred} {El : TmPred}
      (he : PerNe e e) (hP : TyPredEquiv P (NeuTypePred i e))
      (hEl : TmPredEquiv El (NeuTermPred i e)),
      motive (.up A e) P El (UnivGluing.gNe A he hP hEl))
    (gNat : ∀ {P : TyPred} {El : TmPred}
      (hP : TyPredEquiv P (NatTypePred i)) (hEl : TmPredEquiv El (NatTermPred i)),
      motive .n P El (UnivGluing.gNat hP hEl))
    (gUniv : ∀ {j : ℕ} {P : TyPred} {El : TmPred} (hj : j < i)
      (hP : TyPredEquiv P (UnivTypePred i j))
      (hEl : TmPredEquiv El (UnivTermPred i j)),
      motive (.u j) P El (UnivGluing.gUniv hj hP hEl))
    (gPi : ∀ {a : D} {T : Exp} {ρ : Env} {R_I R : D → D → Prop}
      {P_I : TyPred} {El_I : TmPred} {P_O : ∀ {b : D}, R_I b b → TyPred}
      {El_O : ∀ {b : D}, R_I b b → TmPred} {P : TyPred} {El : TmPred}
      (hA : UnivGluing i a P_I El_I) (hRI : UnivPer i a a R_I)
      (hCod : ∀ {b : D} (hb : R_I b b) {c : D},
        Eval T (envExt ρ b) c → UnivGluing i c (P_O hb) (El_O hb))
      (hR : UnivPer i (.pi a T ρ) (.pi a T ρ) R)
      (hP : TyPredEquiv P (PiTypePred i R_I P_I El_I P_O))
      (hEl : TmPredEquiv El (PiTermPred i R R_I P_I El_I P_O El_O)),
      motive a P_I El_I hA →
      (∀ {b : D} (hb : R_I b b) {c : D} (hc : Eval T (envExt ρ b) c),
        motive c (P_O hb) (El_O hb) (hCod hb hc)) →
      motive (.pi a T ρ) P El (UnivGluing.gPi hA hRI hCod hR hP hEl))
    {a : D} {P : TyPred} {El : TmPred} (h : UnivGluing i a P El) :
    motive a P El h :=
  @UnivGluingAt.rec i (fun j _ => UnivGluing j)
    (fun a P El hAt => motive a P El (univGluing_iff.mpr hAt))
    (fun A e _ _ he hP hEl => gNe A e he hP hEl)
    (fun hP hEl => gNat hP hEl)
    (fun hj hP hEl => gUniv hj hP hEl)
    (fun hA hRI hCod hR hP hEl ihA ihCod =>
      gPi (univGluing_iff.mpr hA) hRI
        (fun {_} hb {_} hc => univGluing_iff.mpr (hCod hb hc)) hR hP hEl ihA ihCod)
    a P El (univGluing_iff.mp h)

/-- Right-equivalence invariance of `UnivGluing` under `TyPredEquiv` and `TmPredEquiv`. -/
theorem UnivGluing.predEquiv {i : ℕ} {a : D} {P₁ P₂ : TyPred} {El₁ El₂ : TmPred}
    (h : UnivGluing i a P₁ El₁) (hP : TyPredEquiv P₁ P₂) (hEl : TmPredEquiv El₁ El₂) :
    UnivGluing i a P₂ El₂ := by
  cases univGluing_iff.mp h with
  | gNe A he hP0 hEl0 =>
    exact UnivGluing.gNe A he (hP.symm.trans hP0) (hEl.symm.trans hEl0)
  | gNat hP0 hEl0 =>
    exact UnivGluing.gNat (hP.symm.trans hP0) (hEl.symm.trans hEl0)
  | gUniv hj hP0 hEl0 =>
    exact UnivGluing.gUniv hj (hP.symm.trans hP0) (hEl.symm.trans hEl0)
  | gPi hA hRI hCod hR hP0 hEl0 =>
    exact UnivGluing.gPi (univGluing_iff.mpr hA) hRI
      (fun {_} hb {_} hc => univGluing_iff.mpr (hCod hb hc)) hR
      (hP.symm.trans hP0) (hEl.symm.trans hEl0)

@[simp]
theorem univGluing_up_iff {i : ℕ} {A : D} {e : Dn} {P : TyPred} {El : TmPred} :
    UnivGluing i (.up A e) P El ↔
      (PerNe e e ∧ TyPredEquiv P (NeuTypePred i e) ∧ TmPredEquiv El (NeuTermPred i e)) := by
  rw [univGluing_iff]
  refine ⟨fun h => ?_, fun ⟨he, hP, hEl⟩ => UnivGluingAt.gNe A he hP hEl⟩
  cases h with
  | gNe _ he hP hEl => exact ⟨he, hP, hEl⟩

@[simp]
theorem univGluing_nat_iff {i : ℕ} {P : TyPred} {El : TmPred} :
    UnivGluing i .n P El ↔
      (TyPredEquiv P (NatTypePred i) ∧ TmPredEquiv El (NatTermPred i)) := by
  rw [univGluing_iff]
  refine ⟨fun h => ?_, fun ⟨hP, hEl⟩ => UnivGluingAt.gNat hP hEl⟩
  cases h with
  | gNat hP hEl => exact ⟨hP, hEl⟩

@[simp]
theorem univGluing_univ_iff {i j : ℕ} {P : TyPred} {El : TmPred} :
    UnivGluing i (.u j) P El ↔
      (j < i ∧ TyPredEquiv P (UnivTypePred i j) ∧ TmPredEquiv El (UnivTermPred i j)) := by
  rw [univGluing_iff]
  refine ⟨fun h => ?_, fun ⟨hj, hP, hEl⟩ => UnivGluingAt.gUniv hj hP hEl⟩
  cases h with
  | gUniv hj hP hEl => exact ⟨hj, hP, hEl⟩

/-- Inversion of `UnivGluing` on dependent product closures `Π(a, T, ρ)`. -/
theorem UnivGluing.pi_inv {i : ℕ} {a : D} {T : Exp} {ρ : Env} {P : TyPred} {El : TmPred}
    (h : UnivGluing i (.pi a T ρ) P El) :
    ∃ (R_I R : D → D → Prop) (P_I : TyPred) (El_I : TmPred)
      (P_O : ∀ {b : D}, R_I b b → TyPred) (El_O : ∀ {b : D}, R_I b b → TmPred),
      UnivGluing i a P_I El_I ∧ UnivPer i a a R_I ∧
      (∀ {b : D} (hb : R_I b b) {c : D},
        Eval T (envExt ρ b) c → UnivGluing i c (P_O hb) (El_O hb)) ∧
      UnivPer i (.pi a T ρ) (.pi a T ρ) R ∧
      TyPredEquiv P (PiTypePred i R_I P_I El_I P_O) ∧
      TmPredEquiv El (PiTermPred i R R_I P_I El_I P_O El_O) := by
  cases univGluing_iff.mp h with
  | @gPi _ _ _ R_I R P_I El_I P_O El_O _ _ hA hRI hCod hR hP hEl =>
    exact ⟨R_I, R, P_I, El_I, P_O, El_O, univGluing_iff.mpr hA, hRI,
      fun {_} hb {_} hc => univGluing_iff.mpr (hCod hb hc), hR, hP, hEl⟩

@[simp]
theorem not_univGluing_ze {i : ℕ} {P : TyPred} {El : TmPred} : ¬ UnivGluing i .ze P El := by
  rw [univGluing_iff]; rintro ⟨⟩

@[simp]
theorem not_univGluing_su {i : ℕ} {a : D} {P : TyPred} {El : TmPred} :
    ¬ UnivGluing i (.su a) P El := by
  rw [univGluing_iff]; rintro ⟨⟩

@[simp]
theorem not_univGluing_lam {i : ℕ} {t : Exp} {ρ : Env} {P : TyPred} {El : TmPred} :
    ¬ UnivGluing i (.lam t ρ) P El := by
  rw [univGluing_iff]; rintro ⟨⟩

/-- Wrapped bottom term gluing predicate `⊥_i^a` packaging neutral realizability inputs. -/
def GluBotTm (i : ℕ) (a : D) (Γ : Ctx) (t S : Exp) (w : Dn) : Prop :=
  ∃ (P : TyPred) (El : TmPred),
    UnivGluing i a P El ∧ Typing Γ t S ∧ P Γ S ∧ NePred Γ t S w

@[simp]
theorem gluBotTm_iff {i : ℕ} {a : D} {Γ : Ctx} {t S : Exp} {w : Dn} :
    GluBotTm i a Γ t S w ↔
      ∃ (P : TyPred) (El : TmPred),
        UnivGluing i a P El ∧ Typing Γ t S ∧ P Γ S ∧ NePred Γ t S w :=
  Iff.rfl

/-- Wrapped top type gluing predicate `⊤_i^a` packaging type readback outputs. -/
def GluTopTy (i : ℕ) (a : D) (Γ : Ctx) (S : Exp) : Prop :=
  Typing Γ S (.ty i) ∧
  (∃ R : D → D → Prop, UnivPer i a a R) ∧
  ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
    ∃ W : Exp, ReadTy Δ.length a W ∧ TermEq Δ (S.wk φ) W (.ty i)

@[simp]
theorem gluTopTy_iff {i : ℕ} {a : D} {Γ : Ctx} {S : Exp} :
    GluTopTy i a Γ S ↔
      (Typing Γ S (.ty i) ∧
        (∃ R : D → D → Prop, UnivPer i a a R) ∧
        ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
          ∃ W : Exp, ReadTy Δ.length a W ∧ TermEq Δ (S.wk φ) W (.ty i)) :=
  Iff.rfl

/-- Wrapped top term gluing predicate `⊤_i^a` packaging normal-form readback outputs. -/
def GluTopTm (i : ℕ) (a : D) (Γ : Ctx) (t S : Exp) (b : D) : Prop :=
  ∃ (P : TyPred) (El : TmPred),
    UnivGluing i a P El ∧ Typing Γ t S ∧ P Γ S ∧ NfPred a Γ t S b

@[simp]
theorem gluTopTm_iff {i : ℕ} {a : D} {Γ : Ctx} {t S : Exp} {b : D} :
    GluTopTm i a Γ t S b ↔
      ∃ (P : TyPred) (El : TmPred),
        UnivGluing i a P El ∧ Typing Γ t S ∧ P Γ S ∧ NfPred a Γ t S b :=
  Iff.rfl

end Papers.arxiv_2610_21131
