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
# Ordering Semantics and Stalnakerian Equivalence

Formalizes Section 2.2 of Kocurek, Walsh, and Weiss (`arXiv:2602.04073v1`), covering comparative
similarity (ordering) frames and models, Lewisian and Stalnakerian ordering conditions, the
minimal-world reduction of conditional truth, and the bidirectional truth-preserving equivalence
between Stalnakerian ordering models and Stalnakerian selection models under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_04073.OrderFrame`, `Papers.arxiv_2602_04073.OrderModel`: comparative
  similarity frames $\langle W, R, \preceq, D, d \rangle$ and models.
* `Papers.arxiv_2602_04073.OrderFrame.IsLewisian`,
  `Papers.arxiv_2602_04073.OrderFrame.StrongLimitAssumption`,
  `Papers.arxiv_2602_04073.OrderFrame.IsStalnakerian`: Lewisian and Stalnakerian ordering
  frame conditions.
* `Papers.arxiv_2602_04073.OrderModel.Satisfies`,
  `Papers.arxiv_2602_04073.OrderModel.satisfies_would_iff_minWorlds_subset_of_nonempty`,
  `Papers.arxiv_2602_04073.OrderModel.satisfies_would_iff_minWorlds_subset_of_isStalnakerian`:
  semantic truth in ordering models and minimal-world reductions.
* `Papers.arxiv_2602_04073.OrderModel.toSelectionModel`,
  `Papers.arxiv_2602_04073.SelectionModel.toOrderModel`: truth-equivalent conversions between
  Stalnakerian ordering models and Stalnakerian selection models.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 504–518.
* `arXiv:2602.04073v1`, `main.tex` lines 522–544 (`\label{Definition:Stalnakerian Order}`,
  minimal-world reduction, and equivalence of Stalnakerian selection and ordering models).
-/

public section

namespace Papers.arxiv_2602_04073

universe u v

/-- An ordering (comparative similarity) frame $\langle W, R, \preceq, D, d \rangle$, where for
every $w \in W$, $\preceq_w \subseteq R(w) \times R(w)$. -/
structure OrderFrame : Type (max (u + 1) (v + 1)) where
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
  /-- World-relative comparative similarity relation $\preceq_w$. -/
  leWorld : World → World → World → Prop
  /-- Local domain assignment $d : W \to \mathcal{P}(D)$. -/
  localDomain : World → Set Domain
  /-- $\preceq_w \subseteq R(w) \times R(w)$. -/
  leWorld_sub_rel : ∀ w x y : World, leWorld w x y → rel w x ∧ rel w y

instance instNonemptyOrderFrameWorld (F : OrderFrame.{u, v}) : Nonempty F.World :=
  F.nonempty_world

instance instNonemptyOrderFrameDomain (F : OrderFrame.{u, v}) : Nonempty F.Domain :=
  F.nonempty_domain

/-- Accessible world set $R(w)$ in an ordering frame. -/
def OrderFrame.relSet (F : OrderFrame.{u, v}) (w : F.World) : Set F.World :=
  {x | F.rel w x}

@[simp]
theorem OrderFrame.mem_relSet_iff (F : OrderFrame.{u, v}) {w x : F.World} :
    x ∈ F.relSet w ↔ F.rel w x := by rfl

/-- Globally constant domain constraint on an ordering frame. -/
def OrderFrame.IsGloballyConstant (F : OrderFrame.{u, v}) : Prop :=
  ∀ w : F.World, F.localDomain w = Set.univ

theorem OrderFrame.isGloballyConstant_def (F : OrderFrame.{u, v}) :
    F.IsGloballyConstant = ∀ w : F.World, F.localDomain w = Set.univ := by rfl

/-- Locally non-decreasing domain constraint on an ordering frame. -/
def OrderFrame.IsLocallyNonDecreasing (F : OrderFrame.{u, v}) : Prop :=
  ∀ w v : F.World, F.rel w v → F.localDomain w ⊆ F.localDomain v

/-- Locally non-increasing domain constraint on an ordering frame. -/
def OrderFrame.IsLocallyNonIncreasing (F : OrderFrame.{u, v}) : Prop :=
  ∀ w v : F.World, F.rel w v → F.localDomain v ⊆ F.localDomain w

/-- Locally constant domain constraint on an ordering frame. -/
def OrderFrame.IsLocallyConstant (F : OrderFrame.{u, v}) : Prop :=
  F.IsLocallyNonDecreasing ∧ F.IsLocallyNonIncreasing

/-- Set of $\preceq_w$-minimal accessible worlds of $S$:
$\min_{\preceq_w}(S) \coloneqq \{x \in S \cap R(w) \mid \forall y \in S \cap R(w), x \preceq_w y\}$.
-/
def OrderFrame.minWorlds (F : OrderFrame.{u, v}) (w : F.World) (S : Set F.World) :
    Set F.World :=
  {x | x ∈ S ∧ F.rel w x ∧ ∀ y ∈ S, F.rel w y → F.leWorld w x y}

@[simp]
theorem OrderFrame.mem_minWorlds_iff (F : OrderFrame.{u, v}) {w x : F.World}
    {S : Set F.World} :
    x ∈ F.minWorlds w S ↔
      x ∈ S ∧ F.rel w x ∧ ∀ y ∈ S, F.rel w y → F.leWorld w x y := by rfl

/-- Lewisian ordering frame conditions (Reflexivity, Transitivity on $R(w)$, Strong
Connectedness on $R(w)$, Weak Centering, Strong Centering). -/
structure OrderFrame.IsLewisian (F : OrderFrame.{u, v}) : Prop where
  /-- Reflexivity: $w \in R(w)$. -/
  refl : ∀ w : F.World, F.rel w w
  /-- Transitivity on $R(w)$. -/
  trans : ∀ {w x y z : F.World},
    F.rel w x → F.rel w y → F.rel w z → F.leWorld w x y → F.leWorld w y z → F.leWorld w x z
  /-- Strong connectedness on $R(w)$:
  $x, y \in R(w) \implies x \preceq_w y \lor y \preceq_w x$. -/
  stronglyConnected : ∀ {w x y : F.World},
    F.rel w x → F.rel w y → F.leWorld w x y ∨ F.leWorld w y x
  /-- Weak Centering: $x \in R(w) \implies w \preceq_w x$. -/
  weakCentering : ∀ {w x : F.World}, F.rel w x → F.leWorld w w x
  /-- Strong Centering: $x \preceq_w w \implies x = w$. -/
  strongCentering : ∀ {w x : F.World}, F.leWorld w x w → x = w

/-- Strong Limit Assumption (SLA) on an ordering frame: for all $S \subseteq W$ and $w \in W$,
$S \cap R(w) = \varnothing$ or $\exists x \in S \cap R(w), \forall y \in S
(y \preceq_w x \implies x = y)$. -/
def OrderFrame.StrongLimitAssumption (F : OrderFrame.{u, v}) : Prop :=
  ∀ (S : Set F.World) (w : F.World),
    S ∩ F.relSet w = ∅ ∨
      ∃ x ∈ S ∩ F.relSet w, ∀ y ∈ S, F.leWorld w y x → x = y

theorem OrderFrame.strongLimitAssumption_def (F : OrderFrame.{u, v}) :
    F.StrongLimitAssumption = ∀ (S : Set F.World) (w : F.World),
      S ∩ F.relSet w = ∅ ∨
        ∃ x ∈ S ∩ F.relSet w, ∀ y ∈ S, F.leWorld w y x → x = y := by rfl

/-- Stalnakerian ordering frame: Lewisian ordering frame satisfying SLA. -/
def OrderFrame.IsStalnakerian (F : OrderFrame.{u, v}) : Prop :=
  F.IsLewisian ∧ F.StrongLimitAssumption

theorem OrderFrame.isStalnakerian_def (F : OrderFrame.{u, v}) :
    F.IsStalnakerian = (F.IsLewisian ∧ F.StrongLimitAssumption) := by rfl

theorem OrderFrame.IsLewisian.leWorld_refl {F : OrderFrame.{u, v}} (hL : F.IsLewisian)
    {w x : F.World} (hx : F.rel w x) : F.leWorld w x x := by
  rcases hL.stronglyConnected hx hx with h | h <;> exact h

/-- SLA implies antisymmetry of $\preceq_w$ ($x \preceq_w y \land y \preceq_w x \implies x = y$).
-/
theorem OrderFrame.antisymm_of_strongLimitAssumption {F : OrderFrame.{u, v}}
    (hsla : F.StrongLimitAssumption) {w x y : F.World}
    (hxy : F.leWorld w x y) (hyx : F.leWorld w y x) : x = y := by
  have hxR : F.rel w x := (F.leWorld_sub_rel w x y hxy).1
  rcases hsla {x, y} w with hempty | ⟨z, ⟨hz_mem, _⟩, hz_min⟩
  · exfalso
    have hmem : x ∈ ({x, y} : Set F.World) ∩ F.relSet w := ⟨Or.inl rfl, hxR⟩
    rw [hempty] at hmem
    exact hmem
  · rcases hz_mem with rfl | rfl
    · exact hz_min y (Or.inr rfl) hyx
    · exact (hz_min x (Or.inl rfl) hxy).symm

/-- An ordering model $\mathcal{M} = \langle W, R, \preceq, D, d, I \rangle$. -/
structure OrderModel : Type (max (u + 1) (v + 1)) where
  /-- Underlying ordering frame. -/
  frame : OrderFrame.{u, v}
  /-- World-indexed predicate interpretation. -/
  interp : PredicateInterp frame.World frame.Domain

/-- Truth set $[\phi]^g_{\mathcal{M}}$ in an ordering model. -/
def OrderModel.truthSet {s : LangSig} (M : OrderModel.{u, v}) :
    Formula s → VarAssignment M.frame.Domain → Set M.frame.World
  | .pred n i xs, g => {w | (fun k ↦ g (xs k)) ∈ M.interp n i w}
  | .extra a, g => a.evalTruthSet M.frame.localDomain g
  | .neg φ, g => (M.truthSet φ g)ᶜ
  | .imp φ ψ, g => {w | w ∉ M.truthSet φ g ∨ w ∈ M.truthSet ψ g}
  | .would φ ψ, g =>
      {w | M.truthSet φ g ∩ M.frame.relSet w = ∅ ∨
        ∃ x ∈ M.truthSet φ g ∩ M.frame.relSet w,
          ∀ y ∈ M.truthSet φ g, M.frame.leWorld w y x → y ∈ M.truthSet ψ g}
  | .all x φ, g =>
      {w | ∀ a ∈ M.frame.localDomain w, w ∈ M.truthSet φ (Function.update g x a)}

/-- Pointwise satisfaction $\mathcal{M}, w, g \Vdash \phi$ in an ordering model. -/
def OrderModel.Satisfies {s : LangSig} (M : OrderModel.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula s) : Prop :=
  w ∈ M.truthSet φ g

theorem OrderModel.satisfies_def {s : LangSig} (M : OrderModel.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    M.Satisfies w g φ = (w ∈ M.truthSet φ g) := by rfl

@[simp]
theorem OrderModel.satisfies_pred {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (n i : ℕ) (xs : Fin n → ℕ) :
    M.Satisfies w g (.pred n i xs : Formula s) ↔ (fun k ↦ g (xs k)) ∈ M.interp n i w := by
  rfl

@[simp]
theorem OrderModel.satisfies_extra_exAtom (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x : ℕ) :
    M.Satisfies w g (.extra (.exAtom x)) ↔ g x ∈ M.frame.localDomain w := by
  exact ExtraAtom.mem_evalTruthSet_exAtom M.frame.localDomain x g w

@[simp]
theorem OrderModel.satisfies_extra_eqAtom (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x y : ℕ) :
    M.Satisfies w g (.extra (.eqAtom x y)) ↔ g x = g y := by
  exact ExtraAtom.mem_evalTruthSet_eqAtom M.frame.localDomain x y g w

@[simp]
theorem OrderModel.satisfies_exPred (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x : ℕ) :
    M.Satisfies w g (.exPred x) ↔ g x ∈ M.frame.localDomain w := by
  rw [Formula.exPred_def]
  exact ExtraAtom.mem_evalTruthSet_exAtom M.frame.localDomain x g w

@[simp]
theorem OrderModel.satisfies_eqPred (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x y : ℕ) :
    M.Satisfies w g (.eqPred x y) ↔ g x = g y := by
  rw [Formula.eqPred_def]
  exact ExtraAtom.mem_evalTruthSet_eqAtom M.frame.localDomain x y g w

@[simp]
theorem OrderModel.satisfies_neg {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    M.Satisfies w g (.neg φ) ↔ ¬ M.Satisfies w g φ := by
  rfl

@[simp]
theorem OrderModel.satisfies_imp {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (.imp φ ψ) ↔ (M.Satisfies w g φ → M.Satisfies w g ψ) := by
  change (¬ M.Satisfies w g φ ∨ M.Satisfies w g ψ) ↔ _
  tauto

@[simp]
theorem OrderModel.satisfies_would {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (.would φ ψ) ↔
      (M.truthSet φ g ∩ M.frame.relSet w = ∅ ∨
        ∃ x ∈ M.truthSet φ g ∩ M.frame.relSet w,
          ∀ y ∈ M.truthSet φ g, M.frame.leWorld w y x → y ∈ M.truthSet ψ g) := by
  rfl

@[simp]
theorem OrderModel.satisfies_all {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x : ℕ) (φ : Formula s) :
    M.Satisfies w g (.all x φ) ↔
      ∀ a ∈ M.frame.localDomain w, M.Satisfies w (Function.update g x a) φ := by
  rfl

@[simp]
theorem OrderModel.mem_truthSet_iff {s : LangSig} (M : OrderModel.{u, v})
    {w : M.frame.World} {g : VarAssignment M.frame.Domain} {φ : Formula s} :
    w ∈ M.truthSet φ g ↔ M.Satisfies w g φ := by rfl

@[simp]
theorem OrderModel.satisfies_top {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) :
    M.Satisfies w g (.top : Formula s) := by
  rw [Formula.top_def, satisfies_imp]
  exact id

@[simp]
theorem OrderModel.not_satisfies_bot {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) :
    ¬ M.Satisfies w g (.bot : Formula s) := by
  rw [Formula.bot_def, satisfies_neg]
  exact not_not.mpr (M.satisfies_top w g)

@[simp]
theorem OrderModel.truthSet_bot {s : LangSig} (M : OrderModel.{u, v})
    (g : VarAssignment M.frame.Domain) :
    M.truthSet (.bot : Formula s) g = ∅ := by
  ext w; simp

@[simp]
theorem OrderModel.satisfies_and {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (φ.and ψ) ↔ M.Satisfies w g φ ∧ M.Satisfies w g ψ := by
  rw [Formula.and_def, satisfies_neg, satisfies_imp, satisfies_neg]
  tauto

@[simp]
theorem OrderModel.satisfies_or {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (φ.or ψ) ↔ M.Satisfies w g φ ∨ M.Satisfies w g ψ := by
  rw [Formula.or_def, satisfies_imp, satisfies_neg]
  tauto

@[simp]
theorem OrderModel.satisfies_iff {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (φ.iff ψ) ↔ (M.Satisfies w g φ ↔ M.Satisfies w g ψ) := by
  rw [Formula.iff_def, satisfies_and, satisfies_imp, satisfies_imp]
  tauto

@[simp]
theorem OrderModel.satisfies_ex {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x : ℕ) (φ : Formula s) :
    M.Satisfies w g (.ex x φ) ↔
      ∃ a ∈ M.frame.localDomain w, M.Satisfies w (Function.update g x a) φ := by
  rw [Formula.ex_def, satisfies_neg, satisfies_all]
  push Not
  simp

@[simp]
theorem OrderModel.satisfies_exEqAbbrev (M : OrderModel.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (x : ℕ) :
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
theorem OrderModel.satisfies_exForm (M : OrderModel.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (vs : VarDomSig) (x : ℕ) :
    M.Satisfies w g (vs.exForm x) ↔ g x ∈ M.frame.localDomain w := by
  cases vs
  · rw [VarDomSig.exForm_withE]; exact M.satisfies_exPred w g x
  · rw [VarDomSig.exForm_withEq]; exact M.satisfies_exEqAbbrev w g x

/-- Satisfaction at a world $\mathcal{M}, w \Vdash \phi$ in an ordering model. -/
def OrderModel.SatisfiesAtWorld {s : LangSig} (M : OrderModel.{u, v}) (w : M.frame.World)
    (φ : Formula s) : Prop :=
  ∀ g : VarAssignment M.frame.Domain, M.Satisfies w g φ

theorem OrderModel.satisfiesAtWorld_def {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (φ : Formula s) :
    M.SatisfiesAtWorld w φ =
      ∀ g : VarAssignment M.frame.Domain, M.Satisfies w g φ := by rfl

/-- Validity of `φ` in an ordering model ($\mathcal{M} \Vdash \phi$). -/
def OrderModel.ValidInModel {s : LangSig} (M : OrderModel.{u, v}) (φ : Formula s) : Prop :=
  ∀ (w : M.frame.World) (g : VarAssignment M.frame.Domain), M.Satisfies w g φ

theorem OrderModel.validInModel_def {s : LangSig} (M : OrderModel.{u, v}) (φ : Formula s) :
    M.ValidInModel φ =
      ∀ (w : M.frame.World) (g : VarAssignment M.frame.Domain), M.Satisfies w g φ := by rfl

/-- Every substitution instance of a classical propositional tautology is valid in any ordering
model. -/
theorem OrderModel.satisfies_of_isTautologyInstance {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) {φ : Formula s}
    (hφ : φ.IsTautologyInstance) : M.Satisfies w g φ := by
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

/-- Coincidence lemma for `OrderModel.truthSet`. -/
theorem OrderModel.truthSet_congr {s : LangSig} (M : OrderModel.{u, v}) {φ : Formula s}
    {g₁ g₂ : VarAssignment M.frame.Domain} (h : ∀ x ∈ φ.freeVars, g₁ x = g₂ x) :
    M.truthSet φ g₁ = M.truthSet φ g₂ := by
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
  | would φ ψ ih₁ ih₂ =>
      rw [Formula.freeVars_would] at h
      ext w
      have h₁ := ih₁ (g₁ := g₁) (g₂ := g₂) fun x hx ↦ h x (Finset.mem_union_left _ hx)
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

theorem OrderModel.satisfies_congr {s : LangSig} (M : OrderModel.{u, v}) {w : M.frame.World}
    {φ : Formula s} {g₁ g₂ : VarAssignment M.frame.Domain}
    (h : ∀ x ∈ φ.freeVars, g₁ x = g₂ x) :
    M.Satisfies w g₁ φ ↔ M.Satisfies w g₂ φ := by
  rw [satisfies_def, M.truthSet_congr h, ← satisfies_def]

/-- Substitution lemma for `OrderModel.truthSet`. -/
theorem OrderModel.truthSet_subst {s : LangSig} (M : OrderModel.{u, v})
    (σ : ℕ → ℕ) (φ : Formula s) (g : VarAssignment M.frame.Domain) :
    M.truthSet (φ.subst σ) g = M.truthSet φ (g ∘ σ) := by
  induction φ generalizing σ g with
  | pred _ _ _ => ext w; simp
  | extra a => cases a <;> { ext w; simp }
  | neg _ ih =>
      ext w
      rw [Formula.subst_neg, mem_truthSet_iff, satisfies_neg, ← mem_truthSet_iff, ih,
        mem_truthSet_iff, ← satisfies_neg, ← mem_truthSet_iff]
  | imp _ _ ih₁ ih₂ =>
      ext w
      rw [Formula.subst_imp, mem_truthSet_iff, satisfies_imp, ← mem_truthSet_iff,
        ← mem_truthSet_iff, ih₁, ih₂, mem_truthSet_iff, mem_truthSet_iff, ← satisfies_imp,
        ← mem_truthSet_iff]
  | would _ _ ih₁ ih₂ => ext w; simp [ih₁, ih₂]
  | all x φ ih =>
      rw [Formula.subst_all]
      set x' := Formula.freshBoundVar σ x φ
      have hx' : x' ∉ (φ.freeVars.erase x).image σ := Formula.freshBoundVar_notMem_image σ x φ
      ext w
      simp only [mem_truthSet_iff, satisfies_all]
      refine forall₂_congr fun a _ ↦ ?_
      rw [← mem_truthSet_iff, ih]
      have hcongr : M.truthSet φ (Function.update g x' a ∘ Function.update σ x x') =
          M.truthSet φ (Function.update (g ∘ σ) x a) := by
        apply M.truthSet_congr
        intro u hu
        by_cases hux : u = x
        · subst hux; simp
        · have hne : σ u ≠ x' := fun heq ↦
            hx' (heq ▸ Finset.mem_image_of_mem σ (Finset.mem_erase.mpr ⟨hux, hu⟩))
          simp [Function.comp_apply, Function.update_of_ne hux, Function.update_of_ne hne]
      rw [hcongr, mem_truthSet_iff]

@[simp]
theorem OrderModel.satisfies_subst {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (σ : ℕ → ℕ) (φ : Formula s) :
    M.Satisfies w g (φ.subst σ) ↔ M.Satisfies w (g ∘ σ) φ := by
  rw [satisfies_def, M.truthSet_subst, ← satisfies_def]

@[simp]
theorem OrderModel.satisfies_substSingle {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ : Formula s) (x y : ℕ) :
    M.Satisfies w g (φ.substSingle x y) ↔ M.Satisfies w (Function.update g x (g y)) φ := by
  rw [Formula.substSingle_def, satisfies_subst]
  apply M.satisfies_congr
  intro u _
  by_cases hux : u = x
  · subst hux; simp
  · simp [Function.update_of_ne hux]

@[simp]
theorem OrderModel.satisfies_embedBase {s : LangSig} (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ : Formula .base) :
    M.Satisfies w g (φ.embedBase (s := s)) ↔ M.Satisfies w g φ := by
  have hts : M.truthSet (φ.embedBase (s := s)) g = M.truthSet φ g := by
    induction φ generalizing g with
    | pred _ _ _ => ext u; simp
    | extra a => nomatch a
    | neg _ ih =>
        ext u
        rw [Formula.embedBase_neg, mem_truthSet_iff, satisfies_neg, ← mem_truthSet_iff, ih,
          mem_truthSet_iff, ← satisfies_neg, ← mem_truthSet_iff]
    | imp _ _ ih₁ ih₂ =>
        ext u
        rw [Formula.embedBase_imp, mem_truthSet_iff, satisfies_imp, ← mem_truthSet_iff,
          ← mem_truthSet_iff, ih₁, ih₂, mem_truthSet_iff, mem_truthSet_iff, ← satisfies_imp,
          ← mem_truthSet_iff]
    | would _ _ ih₁ ih₂ => ext u; simp [ih₁, ih₂]
    | all _ _ ih =>
        ext u
        simp only [Formula.embedBase_all, mem_truthSet_iff, satisfies_all]
        refine forall₂_congr fun a _ ↦ ?_
        rw [← mem_truthSet_iff, ih, mem_truthSet_iff]
  rw [satisfies_def, hts, ← satisfies_def]

@[simp]
theorem OrderModel.satisfies_translateEToEq (M : OrderModel.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ : Formula .withE) :
    M.Satisfies w g φ.translateEToEq ↔ M.Satisfies w g φ := by
  have hts : M.truthSet φ.translateEToEq g = M.truthSet φ g := by
    induction φ generalizing g with
    | pred _ _ _ => ext u; simp
    | extra a =>
        cases a with
        | exAtom x =>
            ext u
            rw [← Formula.exPred_def, Formula.translateEToEq_exPred]
            simp
    | neg _ ih =>
        ext u
        rw [Formula.translateEToEq_neg, mem_truthSet_iff, satisfies_neg, ← mem_truthSet_iff, ih,
          mem_truthSet_iff, ← satisfies_neg, ← mem_truthSet_iff]
    | imp _ _ ih₁ ih₂ =>
        ext u
        rw [Formula.translateEToEq_imp, mem_truthSet_iff, satisfies_imp, ← mem_truthSet_iff,
          ← mem_truthSet_iff, ih₁, ih₂, mem_truthSet_iff, mem_truthSet_iff, ← satisfies_imp,
          ← mem_truthSet_iff]
    | would _ _ ih₁ ih₂ => ext u; simp [ih₁, ih₂]
    | all _ _ ih =>
        ext u
        simp only [Formula.translateEToEq_all, mem_truthSet_iff, satisfies_all]
        refine forall₂_congr fun a _ ↦ ?_
        rw [← mem_truthSet_iff, ih, mem_truthSet_iff]
  rw [satisfies_def, hts, ← satisfies_def]

/-- In an ordering model where $\preceq_w$ is antisymmetric on $R(w)$ and
$\min_{\preceq_w}([\phi]^g)$ is non-empty, $\mathcal{M}, w, g \Vdash \phi > \psi \iff
\min_{\preceq_w}([\phi]^g) \subseteq [\psi]^g$. -/
theorem OrderModel.satisfies_would_iff_minWorlds_subset_of_nonempty {s : LangSig}
    (M : OrderModel.{u, v}) {w : M.frame.World} {g : VarAssignment M.frame.Domain}
    {φ ψ : Formula s}
    (hanti : ∀ {x y}, M.frame.leWorld w x y → M.frame.leWorld w y x → x = y)
    (hmin : (M.frame.minWorlds w (M.truthSet φ g)).Nonempty) :
    M.Satisfies w g (.would φ ψ) ↔
      M.frame.minWorlds w (M.truthSet φ g) ⊆ M.truthSet ψ g := by
  rcases hmin with ⟨m, hm⟩
  rw [OrderFrame.mem_minWorlds_iff] at hm
  rcases hm with ⟨hmφ, hmR, hm_le⟩
  rw [satisfies_would]
  constructor
  · rintro (hempty | ⟨x, ⟨hxφ, hxR⟩, hxψ⟩)
    · exfalso
      have hmem : m ∈ M.truthSet φ g ∩ M.frame.relSet w := ⟨hmφ, hmR⟩
      rw [hempty] at hmem
      exact hmem
    · intro u hu
      rw [OrderFrame.mem_minWorlds_iff] at hu
      exact hxψ u hu.1 (hu.2.2 x hxφ hxR)
  · intro hsub
    refine Or.inr ⟨m, ⟨hmφ, hmR⟩, fun y hyφ hy_le ↦ ?_⟩
    have hyR : M.frame.rel w y := (M.frame.leWorld_sub_rel w y m hy_le).1
    have hmy : M.frame.leWorld w m y := hm_le y hyφ hyR
    have hym_eq : y = m := hanti hy_le hmy
    exact hym_eq ▸ hsub (OrderFrame.mem_minWorlds_iff _ |>.mpr ⟨hmφ, hmR, hm_le⟩)

/-- Given SLA on a Lewisian ordering model, $\mathcal{M}, w, g \Vdash \phi > \psi \iff
\min_{\preceq_w}([\phi]^g) \subseteq [\psi]^g$. -/
theorem OrderModel.satisfies_would_iff_minWorlds_subset_of_isStalnakerian {s : LangSig}
    (M : OrderModel.{u, v}) (hS : M.frame.IsStalnakerian) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ ψ : Formula s) :
    M.Satisfies w g (.would φ ψ) ↔
      M.frame.minWorlds w (M.truthSet φ g) ⊆ M.truthSet ψ g := by
  rw [OrderFrame.isStalnakerian_def] at hS
  rcases hS.2 (M.truthSet φ g) w with hempty | ⟨m, ⟨hmφ, hmR⟩, hm_min⟩
  · have hmin_empty : M.frame.minWorlds w (M.truthSet φ g) = ∅ := by
      ext u
      simp only [OrderFrame.mem_minWorlds_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro huφ huR _
      have hmem : u ∈ M.truthSet φ g ∩ M.frame.relSet w := ⟨huφ, huR⟩
      rw [hempty] at hmem
      exact hmem
    simp [satisfies_would, hempty, hmin_empty]
  · refine M.satisfies_would_iff_minWorlds_subset_of_nonempty
      (fun h₁ h₂ ↦ OrderFrame.antisymm_of_strongLimitAssumption hS.2 h₁ h₂) ⟨m, ?_⟩
    rw [OrderFrame.mem_minWorlds_iff]
    refine ⟨hmφ, hmR, fun y hyφ hyR ↦ ?_⟩
    rcases hS.1.stronglyConnected hmR hyR with hmy | hym
    · exact hmy
    · exact hm_min y hyφ hym ▸ hS.1.leWorld_refl hmR

/-- Selection frame induced by an ordering frame via $f(P, w) \coloneqq \min_{\preceq_w}(P)$. -/
abbrev OrderFrame.toSelectionFrame (F : OrderFrame.{u, v}) :
    ConditionalLogic.SelectionFrame.{u, v} where
  World := F.World
  Domain := F.Domain
  nonemptyWorld := F.nonempty_world
  nonemptyDomain := F.nonempty_domain
  acc := F.rel
  sel P w := F.minWorlds w P
  localDomain := F.localDomain
  sel_subset_acc _ _ _ hx := (F.mem_minWorlds_iff.mp hx).2.1

/-- Selection model induced by an ordering model via $f(P, w) \coloneqq \min_{\preceq_w}(P)$. -/
abbrev OrderModel.toSelectionModel (M : OrderModel.{u, v}) :
    ConditionalLogic.SelectionStructure.{u, v} where
  frame := M.frame.toSelectionFrame
  interp := M.interp

/-- Every Stalnakerian ordering frame induces a Stalnakerian selection frame. -/
theorem OrderFrame.IsStalnakerian.toSelectionFrame_isStalnakerian {F : OrderFrame.{u, v}}
    (hS : F.IsStalnakerian) : F.toSelectionFrame.IsStalnakerian := by
  rw [OrderFrame.isStalnakerian_def] at hS
  rw [ConditionalLogic.SelectionFrame.isStalnakerian_iff,
    ConditionalLogic.SelectionFrame.hasSuccess_iff,
    ConditionalLogic.SelectionFrame.hasWeakCentering_iff,
    ConditionalLogic.SelectionFrame.hasLimitAssumption_iff,
    ConditionalLogic.SelectionFrame.hasUniformity_iff,
    ConditionalLogic.SelectionFrame.hasUniqueness_iff]
  refine ⟨fun P w x hx ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact (OrderFrame.mem_minWorlds_iff F |>.mp hx).1
  · intro P w hw
    exact OrderFrame.mem_minWorlds_iff F |>.mpr
      ⟨hw, hS.1.refl w, fun y _ hyR ↦ hS.1.weakCentering hyR⟩
  · intro P w hempty
    rcases hS.2 P w with hcap | ⟨m, ⟨hmP, hmR⟩, hm_min⟩
    · ext t
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro htP htR
      have hmem : t ∈ P ∩ F.relSet w :=
        ⟨htP, F.mem_relSet_iff.mpr ((F.toSelectionFrame.mem_accSet_iff w t).mp htR)⟩
      rw [hcap] at hmem
      exact hmem
    · exfalso
      have hm_in : m ∈ F.minWorlds w P := by
        rw [OrderFrame.mem_minWorlds_iff]
        refine ⟨hmP, hmR, fun y hyP hyR ↦ ?_⟩
        rcases hS.1.stronglyConnected hmR hyR with hmy | hym
        · exact hmy
        · exact hm_min y hyP hym ▸ hS.1.leWorld_refl hmR
      rw [show F.minWorlds w P = ∅ from hempty] at hm_in
      exact hm_in
  · intro P Q w hPQ hQP
    ext x
    dsimp [OrderFrame.toSelectionFrame]
    simp only [OrderFrame.mem_minWorlds_iff]
    constructor
    · rintro ⟨hxP, hxR, hxmin⟩
      have hxQ : x ∈ Q := hPQ (OrderFrame.mem_minWorlds_iff F |>.mpr ⟨hxP, hxR, hxmin⟩)
      refine ⟨hxQ, hxR, fun y hyQ hyR ↦ ?_⟩
      rcases hS.2 Q w with hQempty | ⟨m, ⟨hmQ, hmR⟩, hm_min⟩
      · exfalso
        have hmem : y ∈ Q ∩ F.relSet w := ⟨hyQ, hyR⟩
        rw [hQempty] at hmem
        exact hmem
      · have hm_inQ : m ∈ F.minWorlds w Q := by
          rw [OrderFrame.mem_minWorlds_iff]
          refine ⟨hmQ, hmR, fun z hzQ hzR ↦ ?_⟩
          rcases hS.1.stronglyConnected hmR hzR with hmz | hzm
          · exact hmz
          · exact hm_min z hzQ hzm ▸ hS.1.leWorld_refl hmR
        have hmP : m ∈ P := hQP hm_inQ
        have hm_minQ := (OrderFrame.mem_minWorlds_iff F |>.mp hm_inQ).2.2
        exact hS.1.trans hxR hmR hyR (hxmin m hmP hmR) (hm_minQ y hyQ hyR)
    · rintro ⟨hxQ, hxR, hxmin⟩
      have hxP : x ∈ P := hQP (OrderFrame.mem_minWorlds_iff F |>.mpr ⟨hxQ, hxR, hxmin⟩)
      refine ⟨hxP, hxR, fun y hyP hyR ↦ ?_⟩
      rcases hS.2 P w with hPempty | ⟨m, ⟨hmP, hmR⟩, hm_min⟩
      · exfalso
        have hmem : y ∈ P ∩ F.relSet w := ⟨hyP, hyR⟩
        rw [hPempty] at hmem
        exact hmem
      · have hm_inP : m ∈ F.minWorlds w P := by
          rw [OrderFrame.mem_minWorlds_iff]
          refine ⟨hmP, hmR, fun z hzP hzR ↦ ?_⟩
          rcases hS.1.stronglyConnected hmR hzR with hmz | hzm
          · exact hmz
          · exact hm_min z hzP hzm ▸ hS.1.leWorld_refl hmR
        have hmQ : m ∈ Q := hPQ hm_inP
        have hm_minP := (OrderFrame.mem_minWorlds_iff F |>.mp hm_inP).2.2
        exact hS.1.trans hxR hmR hyR (hxmin m hmQ hmR) (hm_minP y hyP hyR)
  · intro P w x y hx hy
    have hx' := OrderFrame.mem_minWorlds_iff F |>.mp hx
    have hy' := OrderFrame.mem_minWorlds_iff F |>.mp hy
    exact OrderFrame.antisymm_of_strongLimitAssumption hS.2
      (hx'.2.2 y hy'.1 hy'.2.1) (hy'.2.2 x hx'.1 hx'.2.1)

/-- Every Stalnakerian ordering model is pointwise truth-equivalent to its induced Stalnakerian
selection model. -/
theorem OrderModel.toSelectionModel_truthSet_of_isStalnakerian {s : LangSig}
    (M : OrderModel.{u, v}) (hS : M.frame.IsStalnakerian) (φ : Formula s)
    (g : VarAssignment M.frame.Domain) :
    SelectionModel.truthSet M.toSelectionModel φ g = M.truthSet φ g := by
  induction φ generalizing g with
  | pred _ _ _ =>
      ext w
      rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_pred,
        OrderModel.mem_truthSet_iff, OrderModel.satisfies_pred]
  | extra a =>
      cases a with
      | exAtom x =>
          ext w
          rw [← Formula.exPred_def, SelectionModel.mem_truthSet_iff,
            SelectionModel.satisfies_exPred, OrderModel.mem_truthSet_iff,
            OrderModel.satisfies_exPred]
      | eqAtom x y =>
          ext w
          rw [← Formula.eqPred_def, SelectionModel.mem_truthSet_iff,
            SelectionModel.satisfies_eqPred, OrderModel.mem_truthSet_iff,
            OrderModel.satisfies_eqPred]
  | neg _ ih =>
      ext w
      rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_neg,
        ← SelectionModel.mem_truthSet_iff, ih, OrderModel.mem_truthSet_iff,
        ← OrderModel.satisfies_neg, ← OrderModel.mem_truthSet_iff]
  | imp _ _ ih₁ ih₂ =>
      ext w
      rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_imp,
        ← SelectionModel.mem_truthSet_iff, ← SelectionModel.mem_truthSet_iff, ih₁, ih₂,
        OrderModel.mem_truthSet_iff, OrderModel.mem_truthSet_iff,
        ← OrderModel.satisfies_imp, ← OrderModel.mem_truthSet_iff]
  | would φ ψ ih₁ ih₂ =>
      ext w
      rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_would,
        OrderModel.mem_truthSet_iff,
        M.satisfies_would_iff_minWorlds_subset_of_isStalnakerian hS w g φ ψ, ih₁, ih₂]
  | all _ _ ih =>
      ext w
      rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_all,
        OrderModel.mem_truthSet_iff, OrderModel.satisfies_all]
      refine forall₂_congr fun a _ ↦ ?_
      rw [← SelectionModel.mem_truthSet_iff, ih, OrderModel.mem_truthSet_iff]

/-- Ordering frame induced by a selection frame via
$v \preceq_w u \iff v \in f(\{v, u\}, w)$. -/
abbrev SelectionFrame.toOrderFrame (F : ConditionalLogic.SelectionFrame.{u, v}) :
    OrderFrame.{u, v} where
  World := F.World
  Domain := F.Domain
  nonempty_world := F.nonemptyWorld
  nonempty_domain := F.nonemptyDomain
  rel := F.acc
  leWorld w v u := F.acc w v ∧ F.acc w u ∧ v ∈ F.sel {v, u} w
  localDomain := F.localDomain
  leWorld_sub_rel _ _ _ h := ⟨h.1, h.2.1⟩

/-- Ordering model induced by a selection model via
$v \preceq_w u \iff v \in f(\{v, u\}, w)$. -/
abbrev SelectionModel.toOrderModel (M : ConditionalLogic.SelectionStructure.{u, v}) :
    OrderModel.{u, v} where
  frame := SelectionFrame.toOrderFrame M.frame
  interp := M.interp

/-- Every Stalnakerian selection frame induces a Stalnakerian ordering frame. -/
theorem SelectionFrame.IsStalnakerian.toOrderFrame_isStalnakerian
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hS : F.IsStalnakerian) :
    (SelectionFrame.toOrderFrame F).IsStalnakerian := by
  have hS' := hS
  rw [F.isStalnakerian_iff, F.hasSuccess_iff, F.hasWeakCentering_iff,
    F.hasLimitAssumption_iff, F.hasUniformity_iff, F.hasUniqueness_iff] at hS'
  rw [OrderFrame.isStalnakerian_def, OrderFrame.strongLimitAssumption_def]
  have hwc : F.HasWeakCentering := (F.isStalnakerian_iff.mp hS).2.1
  have hpair_nonempty : ∀ {w x y : F.World}, F.acc w x → (F.sel {x, y} w).Nonempty := by
    intro w x y hxR
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcap := hS'.2.2.1 {x, y} w hempty
    have hmem : x ∈ ({x, y} : Set F.World) ∩ F.accSet w :=
      ⟨Or.inl rfl, (F.mem_accSet_iff w x).mpr hxR⟩
    rw [hcap] at hmem
    exact hmem
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w
    exact SelectionFrame.acc_refl_of_hasWeakCentering hwc w
  · intro w x y z hxR hyR hzR ⟨_, _, hxy⟩ ⟨_, _, hyz⟩
    refine ⟨hxR, hzR, ?_⟩
    have hm3 : (F.sel {x, y, z} w).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcap := hS'.2.2.1 {x, y, z} w hempty
      have hmem : x ∈ ({x, y, z} : Set F.World) ∩ F.accSet w :=
        ⟨Or.inl rfl, (F.mem_accSet_iff w x).mpr hxR⟩
      rw [hcap] at hmem
      exact hmem
    rcases hm3 with ⟨u, hu⟩
    have hu_mem : u ∈ ({x, y, z} : Set F.World) := hS'.1 {x, y, z} w hu
    have hsel3 : F.sel {x, y, z} w = {u} := by
      ext t; exact ⟨fun ht ↦ hS'.2.2.2.2 _ w ht hu, fun ht ↦ ht.symm ▸ hu⟩
    rcases hu_mem with rfl | rfl | rfl
    · have h1 : F.sel {u, y, z} w ⊆ {u, z} := by rw [hsel3]; simp
      have h2 : F.sel {u, z} w ⊆ {u, y, z} :=
        (hS'.1 {u, z} w).trans fun t ht ↦ by rcases ht with rfl | rfl <;> simp
      rw [← hS'.2.2.2.1 _ _ w h1 h2, hsel3]; simp
    · have h1 : F.sel {x, u, z} w ⊆ {x, u} := by rw [hsel3]; simp
      have h2 : F.sel {x, u} w ⊆ {x, u, z} :=
        (hS'.1 {x, u} w).trans fun t ht ↦ by rcases ht with rfl | rfl <;> simp
      have hxu : u ∈ F.sel {x, u} w := by
        rw [← hS'.2.2.2.1 _ _ w h1 h2, hsel3]; simp
      have hxeq : x = u := hS'.2.2.2.2 {x, u} w hxy hxu
      subst hxeq
      have h3 : F.sel {x, x, z} w ⊆ {x, z} := by rw [hsel3]; simp
      have h4 : F.sel {x, z} w ⊆ {x, x, z} :=
        (hS'.1 {x, z} w).trans fun t ht ↦ by rcases ht with rfl | rfl <;> simp
      rw [← hS'.2.2.2.1 _ _ w h3 h4, hsel3]; simp
    · have h1 : F.sel {x, y, u} w ⊆ {y, u} := by rw [hsel3]; simp
      have h2 : F.sel {y, u} w ⊆ {x, y, u} :=
        (hS'.1 {y, u} w).trans fun t ht ↦ by rcases ht with rfl | rfl <;> simp
      have hyu : u ∈ F.sel {y, u} w := by
        rw [← hS'.2.2.2.1 _ _ w h1 h2, hsel3]; simp
      have hyeq : y = u := hS'.2.2.2.2 {y, u} w hyz hyu
      subst hyeq
      have h3 : F.sel {x, y, y} w ⊆ {x, y} := by rw [hsel3]; simp
      have h4 : F.sel {x, y} w ⊆ {x, y, y} :=
        (hS'.1 {x, y} w).trans fun t ht ↦ by rcases ht with rfl | rfl <;> simp
      rw [← hS'.2.2.2.1 _ _ w h3 h4, hsel3] at hxy
      rcases Set.mem_singleton_iff.mp hxy with rfl
      exact hyz
  · intro w x y hxR hyR
    rcases hpair_nonempty hxR with ⟨u, hu⟩
    rcases hS'.1 {x, y} w hu with rfl | rfl
    · exact Or.inl ⟨hxR, hyR, hu⟩
    · refine Or.inr ⟨hyR, hxR, ?_⟩
      rwa [Set.pair_comm]
  · intro w x hxR
    exact ⟨SelectionFrame.acc_refl_of_hasWeakCentering hwc w, hxR,
      hS'.2.1 {w, x} w (Or.inl rfl)⟩
  · intro w x ⟨_, _, hxw⟩
    exact hS'.2.2.2.2 {x, w} w hxw (hS'.2.1 {x, w} w (Or.inr rfl))
  · intro S w
    by_cases hempty : F.sel S w = ∅
    · refine Or.inl ?_
      ext t
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro htS htR
      have hmem : t ∈ S ∩ F.accSet w :=
        ⟨htS, (F.mem_accSet_iff w t).mpr (OrderFrame.mem_relSet_iff _ |>.mp htR)⟩
      rw [hS'.2.2.1 S w hempty] at hmem
      exact hmem
    · rcases Set.nonempty_iff_ne_empty.mpr hempty with ⟨m, hm⟩
      have hmS : m ∈ S := hS'.1 S w hm
      have hmR : F.acc w m := F.sel_subset_acc S w hm
      have hselS : F.sel S w = {m} := by
        ext t; exact ⟨fun ht ↦ hS'.2.2.2.2 S w ht hm, fun ht ↦ ht.symm ▸ hm⟩
      refine Or.inr ⟨m, ⟨hmS, hmR⟩, fun y hyS ⟨_, _, hym⟩ ↦ ?_⟩
      have h1 : F.sel S w ⊆ {y, m} := by rw [hselS]; simp
      have h2 : F.sel {y, m} w ⊆ S :=
        (hS'.1 {y, m} w).trans fun t ht ↦ by rcases ht with rfl | rfl <;> assumption
      have hm_pair : m ∈ F.sel {y, m} w := by
        rw [← hS'.2.2.2.1 S {y, m} w h1 h2, hselS]; simp
      exact hS'.2.2.2.2 {y, m} w hm_pair hym

/-- Every Stalnakerian selection model is pointwise truth-equivalent to its induced Stalnakerian
ordering model. -/
theorem SelectionModel.toOrderModel_truthSet_of_isStalnakerian {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (hS : M.frame.IsStalnakerian)
    (φ : Formula s) (g : VarAssignment M.frame.Domain) :
    (SelectionModel.toOrderModel M).truthSet φ g = SelectionModel.truthSet M φ g := by
  have hOrdS : (SelectionModel.toOrderModel M).frame.IsStalnakerian :=
    SelectionFrame.IsStalnakerian.toOrderFrame_isStalnakerian hS
  rw [M.frame.isStalnakerian_iff, M.frame.hasSuccess_iff, M.frame.hasWeakCentering_iff,
    M.frame.hasLimitAssumption_iff, M.frame.hasUniformity_iff, M.frame.hasUniqueness_iff] at hS
  have hmin_eq : ∀ (S : Set M.frame.World) (w : M.frame.World),
      (SelectionModel.toOrderModel M).frame.minWorlds w S = M.frame.sel S w := by
    intro S w
    ext m
    rw [OrderFrame.mem_minWorlds_iff]
    dsimp [SelectionModel.toOrderModel, SelectionFrame.toOrderFrame]
    constructor
    · rintro ⟨hmS, hmR, hmin⟩
      have hne : (M.frame.sel S w).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hcap := hS.2.2.1 S w hempty
        have hmem : m ∈ S ∩ M.frame.accSet w :=
          ⟨hmS, (M.frame.mem_accSet_iff w m).mpr hmR⟩
        rw [hcap] at hmem
        exact hmem
      rcases hne with ⟨u, hu⟩
      have huS : u ∈ S := hS.1 S w hu
      have huR : M.frame.acc w u := M.frame.sel_subset_acc S w hu
      have hselS : M.frame.sel S w = {u} := by
        ext t; exact ⟨fun ht ↦ hS.2.2.2.2 S w ht hu, fun ht ↦ ht.symm ▸ hu⟩
      have hmu := (hmin u huS huR).2.2
      have h1 : M.frame.sel S w ⊆ {m, u} := by rw [hselS]; simp
      have h2 : M.frame.sel {m, u} w ⊆ S :=
        (hS.1 {m, u} w).trans fun t ht ↦ by rcases ht with rfl | rfl <;> assumption
      have hu_pair : u ∈ M.frame.sel {m, u} w := by
        rw [← hS.2.2.2.1 S {m, u} w h1 h2, hselS]; simp
      exact (hS.2.2.2.2 {m, u} w hmu hu_pair) ▸ hu
    · intro hm
      have hmS : m ∈ S := hS.1 S w hm
      have hmR : M.frame.acc w m := M.frame.sel_subset_acc S w hm
      have hselS : M.frame.sel S w = {m} := by
        ext t; exact ⟨fun ht ↦ hS.2.2.2.2 S w ht hm, fun ht ↦ ht.symm ▸ hm⟩
      refine ⟨hmS, hmR, fun y hyS hyR ↦ ⟨hmR, hyR, ?_⟩⟩
      have h1 : M.frame.sel S w ⊆ {m, y} := by rw [hselS]; simp
      have h2 : M.frame.sel {m, y} w ⊆ S :=
        (hS.1 {m, y} w).trans fun t ht ↦ by rcases ht with rfl | rfl <;> assumption
      rw [← hS.2.2.2.1 S {m, y} w h1 h2, hselS]; simp
  induction φ generalizing g with
  | pred _ _ _ =>
      ext w
      rw [OrderModel.mem_truthSet_iff, OrderModel.satisfies_pred,
        SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_pred]
  | extra a =>
      cases a with
      | exAtom x =>
          ext w
          rw [← Formula.exPred_def, OrderModel.mem_truthSet_iff, OrderModel.satisfies_exPred,
            SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_exPred]
      | eqAtom x y =>
          ext w
          rw [← Formula.eqPred_def, OrderModel.mem_truthSet_iff, OrderModel.satisfies_eqPred,
            SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_eqPred]
  | neg _ ih =>
      ext w
      rw [OrderModel.mem_truthSet_iff, OrderModel.satisfies_neg,
        ← OrderModel.mem_truthSet_iff, ih, SelectionModel.mem_truthSet_iff,
        ← SelectionModel.satisfies_neg, ← SelectionModel.mem_truthSet_iff]
  | imp _ _ ih₁ ih₂ =>
      ext w
      rw [OrderModel.mem_truthSet_iff, OrderModel.satisfies_imp,
        ← OrderModel.mem_truthSet_iff, ← OrderModel.mem_truthSet_iff, ih₁, ih₂,
        SelectionModel.mem_truthSet_iff, SelectionModel.mem_truthSet_iff,
        ← SelectionModel.satisfies_imp, ← SelectionModel.mem_truthSet_iff]
  | would φ ψ ih₁ ih₂ =>
      ext w
      rw [OrderModel.mem_truthSet_iff,
        OrderModel.satisfies_would_iff_minWorlds_subset_of_isStalnakerian
          (SelectionModel.toOrderModel M) hOrdS w g φ ψ,
        ih₁, ih₂, hmin_eq, SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_would]
  | all _ _ ih =>
      ext w
      rw [OrderModel.mem_truthSet_iff, OrderModel.satisfies_all,
        SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_all]
      refine forall₂_congr fun a _ ↦ ?_
      rw [← OrderModel.mem_truthSet_iff, ih, SelectionModel.mem_truthSet_iff]

end Papers.arxiv_2602_04073
