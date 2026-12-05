module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073 (v1),
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04073.SelectionSemantics

/-!
# Quasi-Selection Semantics

Formalizes formula-indexed quasi-selection frames and models from Section 2.1 of Kocurek, Walsh,
and Weiss (`arXiv:2602.04073v1`), together with Stalnakerian conditions, coincidence and
capture-avoiding substitution lemmas, and the embedding from full set selection models under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_04073.QuasiSelectionFrame`,
  `Papers.arxiv_2602_04073.QuasiSelectionModel`: formula-indexed quasi-selection frames and
  models.
* `Papers.arxiv_2602_04073.QuasiSelectionModel.IsStalnakerianLiteral`,
  `Papers.arxiv_2602_04073.QuasiSelectionModel.IsStalnakerian`: literal five Stalnakerian
  quasi-selection conditions (Success, Weak Centering, LA, Uniformity, Uniqueness) and the
  repaired bundle adding free-variable coincidence `sel_congr` (from which `sel_subst` follows).
* `Papers.arxiv_2602_04073.SelectionModel.toQuasiSelectionModel`: truth-equivalent embedding of
  full selection models into quasi-selection models.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 479–488.
* `arXiv:2602.04073v1`, `main.tex` lines 631–636.
* `arXiv:2602.04073v1`, `main.tex` lines 680–686.
* `arXiv:2602.04073v1`, `main.tex` lines 719–723.
-/

public section

namespace Papers.arxiv_2602_04073

universe u v

/-- A quasi-selection frame $\langle W, R, f, D, d \rangle$ for signature `s`, in which the
quasi-selection function $f : \mathcal{L}_s \times W \times \mathcal{VA}_D \to \mathcal{P}(W)$
takes formulas, worlds, and variable assignments as arguments. -/
structure QuasiSelectionFrame (s : LangSig) : Type (max (u + 1) (v + 1)) where
  /-- Type of possible worlds $W$. -/
  World : Type u
  /-- Global domain of quantification $D$. -/
  Domain : Type v
  /-- Non-emptiness of $W$. -/
  nonempty_world : Nonempty World
  /-- Non-emptiness of $D$. -/
  nonempty_domain : Nonempty Domain
  /-- Accessibility relation $R \subseteq W \times W$. -/
  rel : World → World → Prop
  /-- Formula-indexed quasi-selection function. -/
  sel : Formula s → World → VarAssignment Domain → Set World
  /-- Local domain assignment $d : W \to \mathcal{P}(D)$. -/
  localDomain : World → Set Domain
  /-- Every selected world is accessible: $f(\phi, w, g) \subseteq R(w)$. -/
  sel_subset_rel : ∀ φ w g, sel φ w g ⊆ {x | rel w x}

/-- Worlds of a quasi-selection frame are inhabited (`Nonempty`). -/
instance instNonemptyQuasiSelectionFrameWorld {s : LangSig} (F : QuasiSelectionFrame.{u, v} s) :
    Nonempty F.World := F.nonempty_world

/-- Global domain of a quasi-selection frame is inhabited (`Nonempty`). -/
instance instNonemptyQuasiSelectionFrameDomain {s : LangSig} (F : QuasiSelectionFrame.{u, v} s) :
    Nonempty F.Domain := F.nonempty_domain

/-- Globally constant domain constraint on a quasi-selection frame. -/
def QuasiSelectionFrame.IsGloballyConstant {s : LangSig} (F : QuasiSelectionFrame.{u, v} s) :
    Prop :=
  ∀ w : F.World, F.localDomain w = Set.univ

theorem QuasiSelectionFrame.isGloballyConstant_def {s : LangSig}
    (F : QuasiSelectionFrame.{u, v} s) :
    F.IsGloballyConstant = ∀ w : F.World, F.localDomain w = Set.univ := by rfl

/-- Locally non-decreasing domain constraint on a quasi-selection frame. -/
def QuasiSelectionFrame.IsLocallyNonDecreasing {s : LangSig}
    (F : QuasiSelectionFrame.{u, v} s) : Prop :=
  ∀ w v : F.World, F.rel w v → F.localDomain w ⊆ F.localDomain v

/-- Locally non-increasing domain constraint on a quasi-selection frame. -/
def QuasiSelectionFrame.IsLocallyNonIncreasing {s : LangSig}
    (F : QuasiSelectionFrame.{u, v} s) : Prop :=
  ∀ w v : F.World, F.rel w v → F.localDomain v ⊆ F.localDomain w

/-- Locally constant domain constraint on a quasi-selection frame. -/
def QuasiSelectionFrame.IsLocallyConstant {s : LangSig} (F : QuasiSelectionFrame.{u, v} s) :
    Prop :=
  ∀ w v : F.World, F.rel w v → F.localDomain w = F.localDomain v

theorem QuasiSelectionFrame.isLocallyConstant_def {s : LangSig}
    (F : QuasiSelectionFrame.{u, v} s) :
    F.IsLocallyConstant =
      ∀ w v : F.World, F.rel w v → F.localDomain w = F.localDomain v := by rfl

/-- A quasi-selection model $\mathcal{M} = \langle W, R, f, D, d, I \rangle$. -/
structure QuasiSelectionModel (s : LangSig) : Type (max (u + 1) (v + 1)) where
  /-- Underlying quasi-selection frame. -/
  frame : QuasiSelectionFrame.{u, v} s
  /-- World-indexed predicate interpretation. -/
  interp : PredicateInterp frame.World frame.Domain

/-- Truth set $[\phi]^g_{\mathcal{M}}$ in a quasi-selection model. -/
def QuasiSelectionModel.truthSet {s : LangSig} (M : QuasiSelectionModel.{u, v} s) :
    Formula s → VarAssignment M.frame.Domain → Set M.frame.World
  | .pred n i xs, g => {w | (fun k ↦ g (xs k)) ∈ M.interp n i w}
  | .extra a, g => a.evalTruthSet M.frame.localDomain g
  | .neg φ, g => (M.truthSet φ g)ᶜ
  | .imp φ ψ, g => {w | w ∉ M.truthSet φ g ∨ w ∈ M.truthSet ψ g}
  | .would φ ψ, g => {w | M.frame.sel φ w g ⊆ M.truthSet ψ g}
  | .all x φ, g =>
      {w | ∀ a ∈ M.frame.localDomain w, w ∈ M.truthSet φ (Function.update g x a)}

/-- Pointwise satisfaction $\mathcal{M}, w, g \Vdash \phi$ in a quasi-selection model. -/
def QuasiSelectionModel.Satisfies {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ : Formula s) : Prop :=
  w ∈ M.truthSet φ g

theorem QuasiSelectionModel.satisfies_def {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    M.Satisfies w g φ = (w ∈ M.truthSet φ g) := by rfl

@[simp]
theorem QuasiSelectionModel.satisfies_pred {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (n i : ℕ) (xs : Fin n → ℕ) :
    M.Satisfies w g (.pred n i xs : Formula s) ↔ (fun k ↦ g (xs k)) ∈ M.interp n i w := by
  rfl

@[simp]
theorem QuasiSelectionModel.satisfies_extra_exAtom (M : QuasiSelectionModel.{u, v} .withE)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x : ℕ) :
    M.Satisfies w g (.extra (.exAtom x)) ↔ g x ∈ M.frame.localDomain w := by
  exact ExtraAtom.mem_evalTruthSet_exAtom M.frame.localDomain x g w

@[simp]
theorem QuasiSelectionModel.satisfies_extra_eqAtom (M : QuasiSelectionModel.{u, v} .withEq)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x y : ℕ) :
    M.Satisfies w g (.extra (.eqAtom x y)) ↔ g x = g y := by
  exact ExtraAtom.mem_evalTruthSet_eqAtom M.frame.localDomain x y g w

@[simp]
theorem QuasiSelectionModel.satisfies_exPred (M : QuasiSelectionModel.{u, v} .withE)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x : ℕ) :
    M.Satisfies w g (.exPred x) ↔ g x ∈ M.frame.localDomain w := by
  rw [Formula.exPred_def]
  exact ExtraAtom.mem_evalTruthSet_exAtom M.frame.localDomain x g w

@[simp]
theorem QuasiSelectionModel.satisfies_eqPred (M : QuasiSelectionModel.{u, v} .withEq)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x y : ℕ) :
    M.Satisfies w g (.eqPred x y) ↔ g x = g y := by
  rw [Formula.eqPred_def]
  exact ExtraAtom.mem_evalTruthSet_eqAtom M.frame.localDomain x y g w

@[simp]
theorem QuasiSelectionModel.satisfies_neg {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    M.Satisfies w g (.neg φ) ↔ ¬ M.Satisfies w g φ := by
  rfl

@[simp]
theorem QuasiSelectionModel.satisfies_imp {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (.imp φ ψ) ↔ (M.Satisfies w g φ → M.Satisfies w g ψ) := by
  change (¬ M.Satisfies w g φ ∨ M.Satisfies w g ψ) ↔ _
  tauto

@[simp]
theorem QuasiSelectionModel.satisfies_would {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (.would φ ψ) ↔ M.frame.sel φ w g ⊆ M.truthSet ψ g := by
  rfl

@[simp]
theorem QuasiSelectionModel.satisfies_all {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x : ℕ) (φ : Formula s) :
    M.Satisfies w g (.all x φ) ↔
      ∀ a ∈ M.frame.localDomain w, M.Satisfies w (Function.update g x a) φ := by
  rfl

@[simp]
theorem QuasiSelectionModel.mem_truthSet_iff {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    {w : M.frame.World} {g : VarAssignment M.frame.Domain} {φ : Formula s} :
    w ∈ M.truthSet φ g ↔ M.Satisfies w g φ := by rfl

@[simp]
theorem QuasiSelectionModel.satisfies_top {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) :
    M.Satisfies w g (.top : Formula s) := by
  rw [Formula.top_def, satisfies_imp]
  exact id

@[simp]
theorem QuasiSelectionModel.not_satisfies_bot {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) :
    ¬ M.Satisfies w g (.bot : Formula s) := by
  rw [Formula.bot_def, satisfies_neg]
  exact not_not.mpr (M.satisfies_top w g)

@[simp]
theorem QuasiSelectionModel.truthSet_bot {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (g : VarAssignment M.frame.Domain) :
    M.truthSet (.bot : Formula s) g = ∅ := by
  ext w; simp

@[simp]
theorem QuasiSelectionModel.satisfies_and {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (φ.and ψ) ↔ M.Satisfies w g φ ∧ M.Satisfies w g ψ := by
  rw [Formula.and_def, satisfies_neg, satisfies_imp, satisfies_neg]
  tauto

@[simp]
theorem QuasiSelectionModel.satisfies_or {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (φ.or ψ) ↔ M.Satisfies w g φ ∨ M.Satisfies w g ψ := by
  rw [Formula.or_def, satisfies_imp, satisfies_neg]
  tauto

@[simp]
theorem QuasiSelectionModel.satisfies_iff {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (φ.iff ψ) ↔ (M.Satisfies w g φ ↔ M.Satisfies w g ψ) := by
  rw [Formula.iff_def, satisfies_and, satisfies_imp, satisfies_imp]
  tauto

@[simp]
theorem QuasiSelectionModel.satisfies_ex {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x : ℕ) (φ : Formula s) :
    M.Satisfies w g (.ex x φ) ↔
      ∃ a ∈ M.frame.localDomain w, M.Satisfies w (Function.update g x a) φ := by
  rw [Formula.ex_def, satisfies_neg, satisfies_all]
  push Not
  simp

@[simp]
theorem QuasiSelectionModel.satisfies_exEqAbbrev (M : QuasiSelectionModel.{u, v} .withEq)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x : ℕ) :
    M.Satisfies w g (.exEqAbbrev x) ↔ g x ∈ M.frame.localDomain w := by
  rw [Formula.exEqAbbrev_def, satisfies_ex]
  constructor
  · rintro ⟨a, ha, heq⟩
    rw [satisfies_eqPred] at heq
    have hx : Function.update g (x + 1) a x = g x := by simp
    have hx1 : Function.update g (x + 1) a (x + 1) = a := by simp
    rw [hx, hx1] at heq
    exact heq ▸ ha
  · intro hgx
    refine ⟨g x, hgx, ?_⟩
    rw [satisfies_eqPred]
    simp

@[simp]
theorem QuasiSelectionModel.satisfies_exForm {vs : VarDomSig}
    (M : QuasiSelectionModel.{u, v} vs.toLangSig) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (x : ℕ) :
    M.Satisfies w g (vs.exForm x) ↔ g x ∈ M.frame.localDomain w := by
  cases vs
  · rw [VarDomSig.exForm_withE]; exact M.satisfies_exPred w g x
  · rw [VarDomSig.exForm_withEq]; exact M.satisfies_exEqAbbrev w g x

/-- Every substitution instance of a classical propositional tautology is valid in any
quasi-selection model. -/
theorem QuasiSelectionModel.satisfies_of_isTautologyInstance {s : LangSig}
    (M : QuasiSelectionModel.{u, v} s) (w : M.frame.World) (g : VarAssignment M.frame.Domain)
    {φ : Formula s} (hφ : φ.IsTautologyInstance) : M.Satisfies w g φ := by
  classical
  rw [Formula.isTautologyInstance_iff] at hφ
  rcases hφ with ⟨p, σ, hp, rfl⟩
  rw [PForm.isTautology_iff] at hp
  let val : ℕ → Bool := fun k ↦ decide (M.Satisfies w g (σ k))
  have heval : ∀ q : PForm, q.eval val = true ↔ M.Satisfies w g (q.substFormula σ) := by
    intro q
    induction q with
    | var k => simp [val]
    | neg q ih =>
        simp only [PForm.eval_neg, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih,
          PForm.substFormula_neg, satisfies_neg]
    | imp q₁ q₂ ih₁ ih₂ =>
        simp only [PForm.eval_imp, Bool.or_eq_true, Bool.not_eq_true',
          Bool.eq_false_iff, ne_eq, ih₁, ih₂, PForm.substFormula_imp, satisfies_imp]
        tauto
  exact (heval p).mp (hp val)

/-- Validity of `φ` in a quasi-selection model. -/
def QuasiSelectionModel.ValidInModel {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (φ : Formula s) : Prop :=
  ∀ (w : M.frame.World) (g : VarAssignment M.frame.Domain), M.Satisfies w g φ

theorem QuasiSelectionModel.validInModel_def {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (φ : Formula s) :
    M.ValidInModel φ =
      ∀ (w : M.frame.World) (g : VarAssignment M.frame.Domain), M.Satisfies w g φ := by rfl

/-- Literal five Stalnakerian conditions on a quasi-selection model: Success, Weak Centering,
Limit Assumption, Uniformity, and Uniqueness, without free-variable coincidence `sel_congr`. -/
structure QuasiSelectionModel.IsStalnakerianLiteral {s : LangSig}
    (M : QuasiSelectionModel.{u, v} s) : Prop where
  /-- Success: $f(\phi, w, g) \subseteq [\phi]^g$. -/
  success : ∀ φ w g, M.frame.sel φ w g ⊆ M.truthSet φ g
  /-- Weak Centering: $w \in [\phi]^g \implies w \in f(\phi, w, g)$. -/
  weakCentering : ∀ φ w g, w ∈ M.truthSet φ g → w ∈ M.frame.sel φ w g
  /-- Limit Assumption: $f(\phi, w, g) = \varnothing \implies [\phi]^g \cap R(w) = \varnothing$. -/
  limitAssumption : ∀ φ w g,
    M.frame.sel φ w g = ∅ → M.truthSet φ g ∩ {x | M.frame.rel w x} = ∅
  /-- Uniformity: if $f(\phi, w, g) \subseteq [\psi]^g$ and $f(\psi, w, g) \subseteq [\phi]^g$,
  then $f(\phi, w, g) = f(\psi, w, g)$. -/
  uniformity : ∀ φ ψ w g,
    M.frame.sel φ w g ⊆ M.truthSet ψ g →
      M.frame.sel ψ w g ⊆ M.truthSet φ g →
      M.frame.sel φ w g = M.frame.sel ψ w g
  /-- Uniqueness: $|f(\phi, w, g)| \le 1$. -/
  uniqueness : ∀ φ w g, (M.frame.sel φ w g).Subsingleton

/-- Stalnakerian conditions on a quasi-selection model: Success, Weak Centering, LA, Uniformity,
Uniqueness, plus free-variable coincidence `sel_congr` of the quasi-selection function (required
for first-order quantifier soundness).
Variable-substitution compatibility `sel_subst` is derived as a theorem from `success`,
`uniformity`, and `sel_congr`. -/
structure QuasiSelectionModel.IsStalnakerian {s : LangSig}
    (M : QuasiSelectionModel.{u, v} s) : Prop where
  /-- Success: $f(\phi, w, g) \subseteq [\phi]^g$. -/
  success : ∀ φ w g, M.frame.sel φ w g ⊆ M.truthSet φ g
  /-- Weak Centering: $w \in [\phi]^g \implies w \in f(\phi, w, g)$. -/
  weakCentering : ∀ φ w g, w ∈ M.truthSet φ g → w ∈ M.frame.sel φ w g
  /-- Limit Assumption: $f(\phi, w, g) = \varnothing \implies [\phi]^g \cap R(w) = \varnothing$. -/
  limitAssumption : ∀ φ w g,
    M.frame.sel φ w g = ∅ → M.truthSet φ g ∩ {x | M.frame.rel w x} = ∅
  /-- Uniformity: if $f(\phi, w, g) \subseteq [\psi]^g$ and $f(\psi, w, g) \subseteq [\phi]^g$,
  then $f(\phi, w, g) = f(\psi, w, g)$. -/
  uniformity : ∀ φ ψ w g,
    M.frame.sel φ w g ⊆ M.truthSet ψ g →
      M.frame.sel ψ w g ⊆ M.truthSet φ g →
      M.frame.sel φ w g = M.frame.sel ψ w g
  /-- Uniqueness: $|f(\phi, w, g)| \le 1$. -/
  uniqueness : ∀ φ w g, (M.frame.sel φ w g).Subsingleton
  /-- Free-variable coincidence of $f(\phi, w, g)$. -/
  sel_congr : ∀ {φ : Formula s} (w : M.frame.World) {g₁ g₂ : VarAssignment M.frame.Domain},
    (∀ x ∈ φ.freeVars, g₁ x = g₂ x) → M.frame.sel φ w g₁ = M.frame.sel φ w g₂

/-- Every `QuasiSelectionModel.IsStalnakerian` satisfies
`QuasiSelectionModel.IsStalnakerianLiteral`. -/
theorem QuasiSelectionModel.IsStalnakerian.toLiteral {s : LangSig}
    {M : QuasiSelectionModel.{u, v} s} (hS : M.IsStalnakerian) :
    M.IsStalnakerianLiteral where
  success := hS.success
  weakCentering := hS.weakCentering
  limitAssumption := hS.limitAssumption
  uniformity := hS.uniformity
  uniqueness := hS.uniqueness

/-- Coincidence lemma for a Stalnakerian quasi-selection model. -/
theorem QuasiSelectionModel.truthSet_congr {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) {φ : Formula s} {g₁ g₂ : VarAssignment M.frame.Domain}
    (h : ∀ x ∈ φ.freeVars, g₁ x = g₂ x) : M.truthSet φ g₁ = M.truthSet φ g₂ := by
  induction φ generalizing g₁ g₂ with
  | pred n i xs =>
      rw [Formula.freeVars_pred] at h
      ext w
      have hxs : (fun k ↦ g₁ (xs k)) = (fun k ↦ g₂ (xs k)) := by
        funext k
        exact h (xs k) (Finset.mem_image_of_mem xs (Finset.mem_univ k))
      simp [hxs]
  | extra a =>
      cases a with
      | exAtom x =>
          rw [Formula.freeVars_extra, ExtraAtom.freeVars_exAtom] at h
          ext w
          simp [h x (Finset.mem_singleton_self x)]
      | eqAtom x y =>
          rw [Formula.freeVars_extra, ExtraAtom.freeVars_eqAtom] at h
          ext w
          simp [h x (by simp), h y (by simp)]
  | neg φ ih =>
      rw [Formula.freeVars_neg] at h
      ext w
      rw [mem_truthSet_iff, satisfies_neg, ← mem_truthSet_iff, ih h,
        mem_truthSet_iff, ← satisfies_neg, ← mem_truthSet_iff]
  | imp φ ψ ih₁ ih₂ =>
      rw [Formula.freeVars_imp] at h
      ext w
      have h₁ := ih₁ (g₁ := g₁) (g₂ := g₂) fun x hx ↦ h x (Finset.mem_union_left _ hx)
      have h₂ := ih₂ (g₁ := g₁) (g₂ := g₂) fun x hx ↦ h x (Finset.mem_union_right _ hx)
      rw [mem_truthSet_iff, satisfies_imp, ← mem_truthSet_iff, ← mem_truthSet_iff, h₁, h₂,
        mem_truthSet_iff, mem_truthSet_iff, ← satisfies_imp, ← mem_truthSet_iff]
  | would φ ψ _ ih₂ =>
      rw [Formula.freeVars_would] at h
      ext w
      have h₁ := hS.sel_congr (φ := φ) w (g₁ := g₁) (g₂ := g₂)
        fun x hx ↦ h x (Finset.mem_union_left _ hx)
      have h₂ := ih₂ (g₁ := g₁) (g₂ := g₂) fun x hx ↦ h x (Finset.mem_union_right _ hx)
      simp [h₁, h₂]
  | all x φ ih =>
      rw [Formula.freeVars_all] at h
      ext w
      simp only [mem_truthSet_iff, satisfies_all]
      refine forall₂_congr fun a _ ↦ ?_
      rw [← mem_truthSet_iff, ← mem_truthSet_iff, ih]
      intro u hu
      by_cases hux : u = x
      · subst hux; simp
      · simp [Function.update_of_ne hux, h u (Finset.mem_erase.mpr ⟨hux, hu⟩)]

/-- Coincidence lemma for `QuasiSelectionModel.Satisfies` on free variables. -/
theorem QuasiSelectionModel.satisfies_congr {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) {w : M.frame.World} {φ : Formula s}
    {g₁ g₂ : VarAssignment M.frame.Domain} (h : ∀ x ∈ φ.freeVars, g₁ x = g₂ x) :
    M.Satisfies w g₁ φ ↔ M.Satisfies w g₂ φ := by
  rw [satisfies_def, M.truthSet_congr hS h, ← satisfies_def]

private theorem sel_subst_of_truthSet_subst {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) (φ : Formula s)
    (htruth : ∀ (σ : ℕ → ℕ) (g : VarAssignment M.frame.Domain),
      M.truthSet (φ.subst σ) g = M.truthSet φ (g ∘ σ))
    (σ : ℕ → ℕ) (w : M.frame.World) (g : VarAssignment M.frame.Domain) :
    M.frame.sel (φ.subst σ) w g = M.frame.sel φ w (g ∘ σ) := by
  let S : Finset ℕ := φ.freeVars ∪ (φ.subst σ).freeVars
  let B : ℕ := (insert 0 S).max' (Finset.insert_nonempty _ _) + 1
  have hlt : ∀ u ∈ S, u < B := fun u hu ↦
    Nat.lt_succ_of_le (Finset.le_max' (insert 0 S) u (Finset.mem_insert_of_mem hu))
  let τ : ℕ → ℕ := fun n ↦ B + n
  let gStar : VarAssignment M.frame.Domain := fun n ↦ if n < B then g n else g (σ (n - B))
  let h : VarAssignment M.frame.Domain := fun n ↦ if n < B then g (σ n) else g (σ (n - B))
  have h1 : M.frame.sel (φ.subst σ) w g = M.frame.sel (φ.subst σ) w gStar :=
    hS.sel_congr w fun u hu ↦ by
      simp [gStar, hlt u (Finset.mem_union_right _ hu)]
  have h2 : M.frame.sel (φ.subst σ) w gStar = M.frame.sel (φ.subst τ) w gStar := by
    have heq : M.truthSet (φ.subst σ) gStar = M.truthSet (φ.subst τ) gStar := by
      rw [htruth σ gStar, htruth τ gStar]
      apply M.truthSet_congr hS
      intro x hx
      have hxσ : σ x < B := hlt (σ x) (Finset.mem_union_right _
        (by rw [Formula.freeVars_subst]; exact Finset.mem_image_of_mem σ hx))
      have hτ : ¬ (τ x < B) := by simp [τ]
      simp [gStar, hxσ, hτ, τ]
    exact hS.uniformity (φ.subst σ) (φ.subst τ) w gStar
      (heq ▸ hS.success _ w gStar) (heq.symm ▸ hS.success _ w gStar)
  have h3 : M.frame.sel (φ.subst τ) w gStar = M.frame.sel (φ.subst τ) w h :=
    hS.sel_congr w fun u hu ↦ by
      rw [Formula.freeVars_subst] at hu
      rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
      have hτ : ¬ (τ x < B) := by simp [τ]
      simp [gStar, h, hτ, τ]
  have h4 : M.frame.sel (φ.subst τ) w h = M.frame.sel φ w h := by
    have heq : M.truthSet (φ.subst τ) h = M.truthSet φ h := by
      rw [htruth τ h]
      apply M.truthSet_congr hS
      intro x hx
      have hxB : x < B := hlt x (Finset.mem_union_left _ hx)
      have hτ : ¬ (τ x < B) := by simp [τ]
      simp [h, hxB, hτ, τ]
    exact hS.uniformity (φ.subst τ) φ w h
      (heq ▸ hS.success _ w h) (heq.symm ▸ hS.success _ w h)
  have h5 : M.frame.sel φ w h = M.frame.sel φ w (g ∘ σ) :=
    hS.sel_congr w fun x hx ↦ by
      simp [h, hlt x (Finset.mem_union_left _ hx)]
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private theorem truthSet_subst_and_sel_subst {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) (φ : Formula s) :
    (∀ (σ : ℕ → ℕ) (g : VarAssignment M.frame.Domain),
      M.truthSet (φ.subst σ) g = M.truthSet φ (g ∘ σ)) ∧
    (∀ (σ : ℕ → ℕ) (w : M.frame.World) (g : VarAssignment M.frame.Domain),
      M.frame.sel (φ.subst σ) w g = M.frame.sel φ w (g ∘ σ)) := by
  induction φ with
  | pred n i xs =>
      have htruth : ∀ σ g, M.truthSet ((Formula.pred n i xs).subst σ) g =
          M.truthSet (.pred n i xs) (g ∘ σ) := fun σ g ↦ by ext w; simp
      exact ⟨htruth, sel_subst_of_truthSet_subst hS _ htruth⟩
  | extra a =>
      have htruth : ∀ σ g, M.truthSet ((Formula.extra a).subst σ) g =
          M.truthSet (.extra a) (g ∘ σ) := fun σ g ↦ by cases a <;> { ext w; simp }
      exact ⟨htruth, sel_subst_of_truthSet_subst hS _ htruth⟩
  | neg φ₀ ih =>
      have htruth : ∀ σ g, M.truthSet ((Formula.neg φ₀).subst σ) g =
          M.truthSet (.neg φ₀) (g ∘ σ) := fun σ g ↦ by
        ext w
        rw [Formula.subst_neg, QuasiSelectionModel.mem_truthSet_iff,
          QuasiSelectionModel.satisfies_neg, ← QuasiSelectionModel.mem_truthSet_iff, ih.1,
          QuasiSelectionModel.mem_truthSet_iff, ← QuasiSelectionModel.satisfies_neg,
          ← QuasiSelectionModel.mem_truthSet_iff]
      exact ⟨htruth, sel_subst_of_truthSet_subst hS _ htruth⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
      have htruth : ∀ σ g, M.truthSet ((Formula.imp φ₁ φ₂).subst σ) g =
          M.truthSet (.imp φ₁ φ₂) (g ∘ σ) := fun σ g ↦ by
        ext w
        rw [Formula.subst_imp, QuasiSelectionModel.mem_truthSet_iff,
          QuasiSelectionModel.satisfies_imp, ← QuasiSelectionModel.mem_truthSet_iff,
          ← QuasiSelectionModel.mem_truthSet_iff, ih₁.1, ih₂.1,
          QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.mem_truthSet_iff,
          ← QuasiSelectionModel.satisfies_imp, ← QuasiSelectionModel.mem_truthSet_iff]
      exact ⟨htruth, sel_subst_of_truthSet_subst hS _ htruth⟩
  | would φ ψ ih₁ ih₂ =>
      have htruth : ∀ σ g, M.truthSet ((Formula.would φ ψ).subst σ) g =
          M.truthSet (Formula.would φ ψ) (g ∘ σ) := fun σ g ↦ by
        ext w
        simp [ih₁.2, ih₂.1]
      exact ⟨htruth, sel_subst_of_truthSet_subst hS _ htruth⟩
  | all x φ ih =>
      have htruth : ∀ σ g, M.truthSet ((Formula.all x φ).subst σ) g =
          M.truthSet (Formula.all x φ) (g ∘ σ) := fun σ g ↦ by
        rw [Formula.subst_all]
        set x' := Formula.freshBoundVar σ x φ
        have hx' : x' ∉ (φ.freeVars.erase x).image σ := Formula.freshBoundVar_notMem_image σ x φ
        ext w
        simp only [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_all]
        refine forall₂_congr fun a _ ↦ ?_
        rw [← QuasiSelectionModel.mem_truthSet_iff, ih.1]
        have hcongr : M.truthSet φ (Function.update g x' a ∘ Function.update σ x x') =
            M.truthSet φ (Function.update (g ∘ σ) x a) := by
          apply M.truthSet_congr hS
          intro u hu
          by_cases hux : u = x
          · subst hux; simp
          · have hne : σ u ≠ x' := fun heq ↦
              hx' (heq ▸ Finset.mem_image_of_mem σ (Finset.mem_erase.mpr ⟨hux, hu⟩))
            simp [Function.comp_apply, Function.update_of_ne hux, Function.update_of_ne hne]
        rw [hcongr, QuasiSelectionModel.mem_truthSet_iff]
      exact ⟨htruth, sel_subst_of_truthSet_subst hS _ htruth⟩

/-- Variable-substitution compatibility derived from `success`, `uniformity`, and `sel_congr`. -/
theorem QuasiSelectionModel.IsStalnakerian.sel_subst {s : LangSig}
    {M : QuasiSelectionModel.{u, v} s} (hS : M.IsStalnakerian) (σ : ℕ → ℕ) (φ : Formula s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) :
    M.frame.sel (φ.subst σ) w g = M.frame.sel φ w (g ∘ σ) :=
  (truthSet_subst_and_sel_subst hS φ).2 σ w g

/-- Substitution lemma for a Stalnakerian quasi-selection model. -/
theorem QuasiSelectionModel.truthSet_subst {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) (σ : ℕ → ℕ) (φ : Formula s)
    (g : VarAssignment M.frame.Domain) :
    M.truthSet (φ.subst σ) g = M.truthSet φ (g ∘ σ) :=
  (truthSet_subst_and_sel_subst hS φ).1 σ g

/-- Single-variable substitution lemma for `QuasiSelectionModel.Satisfies`. -/
theorem QuasiSelectionModel.satisfies_substSingle {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) (w : M.frame.World) (g : VarAssignment M.frame.Domain)
    (φ : Formula s) (x y : ℕ) :
    M.Satisfies w g (φ.substSingle x y) ↔ M.Satisfies w (Function.update g x (g y)) φ := by
  rw [Formula.substSingle_def, satisfies_def, M.truthSet_subst hS, ← satisfies_def]
  apply M.satisfies_congr hS
  intro u _
  by_cases hux : u = x
  · subst hux; simp
  · simp [Function.update_of_ne hux]

/-- Every full selection model induces a truth-equivalent quasi-selection model via
$f_{\mathrm{quasi}}(\phi, w, g) \coloneqq f([\phi]^g, w)$. -/
abbrev SelectionModel.toQuasiSelectionModel (s : LangSig)
    (M : ConditionalLogic.SelectionStructure.{u, v}) : QuasiSelectionModel.{u, v} s where
  frame :=
    { World := M.frame.World
      Domain := M.frame.Domain
      nonempty_world := M.frame.nonemptyWorld
      nonempty_domain := M.frame.nonemptyDomain
      rel := M.frame.acc
      sel := fun φ w g ↦ M.frame.sel (SelectionModel.truthSet M φ g) w
      localDomain := M.frame.localDomain
      sel_subset_rel := fun φ w g ↦
        M.frame.sel_subset_acc (SelectionModel.truthSet M φ g) w }
  interp := M.interp

@[simp]
theorem SelectionModel.toQuasiSelectionModel_truthSet {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (φ : Formula s)
    (g : VarAssignment M.frame.Domain) :
    (SelectionModel.toQuasiSelectionModel s M).truthSet φ g = SelectionModel.truthSet M φ g := by
  induction φ generalizing g with
  | pred n i xs =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_pred,
        SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_pred]
  | extra a =>
      cases a with
      | exAtom x =>
          ext w
          rw [← Formula.exPred_def, QuasiSelectionModel.mem_truthSet_iff,
            QuasiSelectionModel.satisfies_exPred, SelectionModel.mem_truthSet_iff,
            SelectionModel.satisfies_exPred]
      | eqAtom x y =>
          ext w
          rw [← Formula.eqPred_def, QuasiSelectionModel.mem_truthSet_iff,
            QuasiSelectionModel.satisfies_eqPred, SelectionModel.mem_truthSet_iff,
            SelectionModel.satisfies_eqPred]
  | neg _ ih =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_neg,
        ← QuasiSelectionModel.mem_truthSet_iff, ih, SelectionModel.mem_truthSet_iff,
        ← SelectionModel.satisfies_neg, ← SelectionModel.mem_truthSet_iff]
  | imp _ _ ih₁ ih₂ =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_imp,
        ← QuasiSelectionModel.mem_truthSet_iff, ← QuasiSelectionModel.mem_truthSet_iff, ih₁, ih₂,
        SelectionModel.mem_truthSet_iff, SelectionModel.mem_truthSet_iff,
        ← SelectionModel.satisfies_imp, ← SelectionModel.mem_truthSet_iff]
  | would _ _ _ ih₂ =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_would, ih₂,
        SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_would]
  | all _ _ ih =>
      ext w
      rw [QuasiSelectionModel.mem_truthSet_iff, QuasiSelectionModel.satisfies_all,
        SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_all]
      refine forall₂_congr fun a _ ↦ ?_
      rw [← QuasiSelectionModel.mem_truthSet_iff, ih, SelectionModel.mem_truthSet_iff]

/-- If `M.frame` is a Stalnakerian selection frame, then `SelectionModel.toQuasiSelectionModel s M`
is a Stalnakerian quasi-selection model. -/
theorem SelectionModel.toQuasiSelectionModel_isStalnakerian {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (hS : M.frame.IsStalnakerian) :
    (SelectionModel.toQuasiSelectionModel s M).IsStalnakerian := by
  have hS' := hS
  rw [ConditionalLogic.SelectionFrame.isStalnakerian_iff,
    ConditionalLogic.SelectionFrame.hasSuccess_iff,
    ConditionalLogic.SelectionFrame.hasWeakCentering_iff,
    ConditionalLogic.SelectionFrame.hasLimitAssumption_iff,
    ConditionalLogic.SelectionFrame.hasUniformity_iff,
    ConditionalLogic.SelectionFrame.hasUniqueness_iff] at hS'
  refine
    { success := fun φ w g ↦ by
        rw [SelectionModel.toQuasiSelectionModel_truthSet]
        exact hS'.1 _ w
      weakCentering := fun φ w g hw ↦ by
        rw [SelectionModel.toQuasiSelectionModel_truthSet] at hw
        exact hS'.2.1 _ w hw
      limitAssumption := fun φ w g h ↦ by
        rw [SelectionModel.toQuasiSelectionModel_truthSet]
        simpa [ConditionalLogic.SelectionFrame.accSet_def] using hS'.2.2.1 _ w h
      uniformity := fun φ ψ w g h₁ h₂ ↦ by
        rw [SelectionModel.toQuasiSelectionModel_truthSet] at h₁ h₂
        exact hS'.2.2.2.1 _ _ w h₁ h₂
      uniqueness := fun φ w g _ hu _ hv ↦ hS'.2.2.2.2 _ w hu hv
      sel_congr := fun {_} w {_ _} h ↦ by
        dsimp [SelectionModel.toQuasiSelectionModel]
        rw [SelectionModel.truthSet_congr M h] }

end Papers.arxiv_2602_04073
