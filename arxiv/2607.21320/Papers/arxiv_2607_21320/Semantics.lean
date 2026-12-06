module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Rosella, Yale Weiss, "Post
   Completeness in Conditional Logic", arXiv:2607.21320, https://arxiv.org/abs/2607.21320v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21320.Syntax

/-!
# Conditional Logic Semantics: Neighborhood, Formula Selection, and Proposition Selection

This module formalizes Section 2.2 (`main.tex:181-258`) of Giuliano Rosella and Yale Weiss,
*Post Completeness in Conditional Logic* (`arXiv:2607.21320v1`), developing the three semantic
frameworks for conditional logics used throughout the paper — neighborhood frames/models, formula
selection frames/models, and proposition selection frames/models — together with frame/class
validity, substitution pullbacks, soundness of `CR`, `Ck`, and `CK`, and unconditional
consistency of `logicV`, `logicCK`, `logicCR`, `logicCk`, and `logicCr`.

## Source correspondence

* Definition 2 (`main.tex:188-215`): `CondNeighborhoodFrame`, `CondNeighborhoodFrame.SatisfiesCM`,
  `CondNeighborhoodFrame.SatisfiesCC`, `CondNeighborhoodFrame.IsRegular`,
  `CondNeighborhoodFrame.SatisfiesCN`, `CondNeighborhoodFrame.IsNormal`.
* Definition 3 (`main.tex:217-231`): `CondNeighborhoodModel`, `CondNeighborhoodModel.satisfies`,
  `CondNeighborhoodModel.truthSet`, `CondNeighborhoodModel.substModel`.
* Definition 4 (`main.tex:232-238`): `CondNeighborhoodModel.Validates`,
  `CondNeighborhoodFrame.Validates`, `CondNeighborhoodFrame.logic`, `nbhdClassValidates`,
  `nbhdClassLogic`, `regularNeighborhoodClass`, soundness of `logicCR`.
* Definition 5 (`main.tex:241-258`): `FormulaSelectionFrame`, `FormulaSelectionModel`,
  `FormulaSelectionFrame.pullbackSubst`, `FormulaSelectionModel.pullbackSubst`,
  `formulaClassValidates`, `formulaClassLogic`, `formulaSelectionClass`, soundness of `logicCk`.
* Definition 6 (`main.tex:246-258`): `PropSelectionFrame`, `PropSelectionModel`,
  `PropSelectionFrame.toNeighborhoodFrame`, `propClassValidates`, `propClassLogic`,
  `propSelectionClass`, soundness of `logicCK`, and consistency of `logicV`, `logicCK`, `logicCR`,
  `logicCk`, `logicCr`.

## Axioms and Formalization Notes

Source discrepancies: None. All statements and proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_21320

universe u

open Set

/-! ### Neighborhood frames and regularity/normality conditions -/

/-- A conditional neighborhood frame `⟨W, N⟩` consisting of a nonempty type of worlds and a
neighborhood function `N : W → Set W → Set (Set W)` indexed by worlds and propositions. -/
structure CondNeighborhoodFrame : Type (u + 1) where
  /-- Underlying type of worlds. -/
  World : Type u
  /-- Nonemptiness of the set of worlds. -/
  nonempty_world : Nonempty World
  /-- Neighborhood function assigning a family of propositions to each world and antecedent
  proposition. -/
  nbhd : World → Set World → Set (Set World)

instance CondNeighborhoodFrame.instNonemptyWorld (F : CondNeighborhoodFrame.{u}) :
    Nonempty F.World :=
  F.nonempty_world

/-- Frame condition `(cm)`: upward closure of `N(w, Z)` under binary intersection
decomposition. -/
def CondNeighborhoodFrame.SatisfiesCM (F : CondNeighborhoodFrame.{u}) : Prop :=
  ∀ (w : F.World) (X Y Z : Set F.World), X ∩ Y ∈ F.nbhd w Z → X ∈ F.nbhd w Z ∧ Y ∈ F.nbhd w Z

theorem CondNeighborhoodFrame.satisfiesCM_def (F : CondNeighborhoodFrame.{u}) :
    F.SatisfiesCM =
      ∀ (w : F.World) (X Y Z : Set F.World),
        X ∩ Y ∈ F.nbhd w Z → X ∈ F.nbhd w Z ∧ Y ∈ F.nbhd w Z := by rfl

@[simp] theorem CondNeighborhoodFrame.satisfiesCM_iff {F : CondNeighborhoodFrame.{u}} :
    F.SatisfiesCM ↔
      ∀ (w : F.World) (X Y Z : Set F.World),
        X ∩ Y ∈ F.nbhd w Z → X ∈ F.nbhd w Z ∧ Y ∈ F.nbhd w Z := by rfl

/-- Frame condition `(cc)`: closure of `N(w, Z)` under binary intersection. -/
def CondNeighborhoodFrame.SatisfiesCC (F : CondNeighborhoodFrame.{u}) : Prop :=
  ∀ (w : F.World) (X Y Z : Set F.World),
    X ∈ F.nbhd w Z → Y ∈ F.nbhd w Z → X ∩ Y ∈ F.nbhd w Z

theorem CondNeighborhoodFrame.satisfiesCC_def (F : CondNeighborhoodFrame.{u}) :
    F.SatisfiesCC =
      ∀ (w : F.World) (X Y Z : Set F.World),
        X ∈ F.nbhd w Z → Y ∈ F.nbhd w Z → X ∩ Y ∈ F.nbhd w Z := by rfl

@[simp] theorem CondNeighborhoodFrame.satisfiesCC_iff {F : CondNeighborhoodFrame.{u}} :
    F.SatisfiesCC ↔
      ∀ (w : F.World) (X Y Z : Set F.World),
        X ∈ F.nbhd w Z → Y ∈ F.nbhd w Z → X ∩ Y ∈ F.nbhd w Z := by rfl

/-- A neighborhood frame is regular if it satisfies both `(cm)` and `(cc)`. -/
def CondNeighborhoodFrame.IsRegular (F : CondNeighborhoodFrame.{u}) : Prop :=
  F.SatisfiesCM ∧ F.SatisfiesCC

theorem CondNeighborhoodFrame.isRegular_def (F : CondNeighborhoodFrame.{u}) :
    F.IsRegular = (F.SatisfiesCM ∧ F.SatisfiesCC) := by rfl

@[simp] theorem CondNeighborhoodFrame.isRegular_iff {F : CondNeighborhoodFrame.{u}} :
    F.IsRegular ↔ F.SatisfiesCM ∧ F.SatisfiesCC := by rfl

/-- Frame condition `(cn)`: `W ∈ N(w, X)` for all worlds `w` and propositions `X`. -/
def CondNeighborhoodFrame.SatisfiesCN (F : CondNeighborhoodFrame.{u}) : Prop :=
  ∀ (w : F.World) (X : Set F.World), Set.univ ∈ F.nbhd w X

theorem CondNeighborhoodFrame.satisfiesCN_def (F : CondNeighborhoodFrame.{u}) :
    F.SatisfiesCN = ∀ (w : F.World) (X : Set F.World), Set.univ ∈ F.nbhd w X := by rfl

@[simp] theorem CondNeighborhoodFrame.satisfiesCN_iff {F : CondNeighborhoodFrame.{u}} :
    F.SatisfiesCN ↔ ∀ (w : F.World) (X : Set F.World), Set.univ ∈ F.nbhd w X := by rfl

/-- A neighborhood frame is normal if it is regular and satisfies `(cn)`. -/
def CondNeighborhoodFrame.IsNormal (F : CondNeighborhoodFrame.{u}) : Prop :=
  F.IsRegular ∧ F.SatisfiesCN

theorem CondNeighborhoodFrame.isNormal_def (F : CondNeighborhoodFrame.{u}) :
    F.IsNormal = (F.IsRegular ∧ F.SatisfiesCN) := by rfl

@[simp] theorem CondNeighborhoodFrame.isNormal_iff {F : CondNeighborhoodFrame.{u}} :
    F.IsNormal ↔ F.IsRegular ∧ F.SatisfiesCN := by rfl

/-! ### Neighborhood models, satisfaction, truth sets, validity, and soundness of `CR` -/

/-- A neighborhood model `⟨W, N, V⟩` over a neighborhood frame `F`, equipped with a valuation
`V : PropVar → Set F.World`. -/
structure CondNeighborhoodModel (F : CondNeighborhoodFrame.{u}) : Type u where
  /-- Valuation assigning a set of worlds to each propositional variable. -/
  val : PropVar → Set F.World

/-- Pointwise satisfaction `⊨^M_w φ` of a conditional formula `φ` at world `w` in a neighborhood
model `M`. -/
def CondNeighborhoodModel.satisfies {F : CondNeighborhoodFrame.{u}}
    (M : CondNeighborhoodModel F) : F.World → Fm → Prop
  | w, .var p => w ∈ M.val p
  | _, .bot => False
  | w, .neg φ => ¬ M.satisfies w φ
  | w, .or φ ψ => M.satisfies w φ ∨ M.satisfies w ψ
  | w, .boxright φ ψ =>
      {x : F.World | M.satisfies x ψ} ∈ F.nbhd w {x : F.World | M.satisfies x φ}

/-- The truth set `[φ]^M = {w ∈ W | ⊨^M_w φ}` of a formula `φ` in a neighborhood model `M`. -/
def CondNeighborhoodModel.truthSet {F : CondNeighborhoodFrame.{u}}
    (M : CondNeighborhoodModel F) (φ : Fm) : Set F.World :=
  {w : F.World | M.satisfies w φ}

namespace CondNeighborhoodModel

variable {F : CondNeighborhoodFrame.{u}}

theorem truthSet_def (M : CondNeighborhoodModel F) (φ : Fm) :
    M.truthSet φ = {w : F.World | M.satisfies w φ} := by rfl

@[simp] theorem mem_truthSet_iff {M : CondNeighborhoodModel F} {φ : Fm} {w : F.World} :
    w ∈ M.truthSet φ ↔ M.satisfies w φ := by rfl

section
variable (M : CondNeighborhoodModel F)

@[simp] theorem satisfies_var (w : F.World) (p : PropVar) :
    M.satisfies w (.var p) ↔ w ∈ M.val p := by rfl
@[simp] theorem satisfies_bot (w : F.World) : ¬ M.satisfies w .bot := by exact id
@[simp] theorem satisfies_neg (w : F.World) (φ : Fm) :
    M.satisfies w φ.neg ↔ ¬ M.satisfies w φ := by rfl
@[simp] theorem satisfies_or (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.or ψ) ↔ M.satisfies w φ ∨ M.satisfies w ψ := by rfl
@[simp] theorem satisfies_boxright (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.boxright ψ) ↔ M.truthSet ψ ∈ F.nbhd w (M.truthSet φ) := by rfl
@[simp] theorem satisfies_top (w : F.World) : M.satisfies w .top := by
  rw [CondFormula.top_def]; simp
@[simp] theorem satisfies_imp (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.imp ψ) ↔ (M.satisfies w φ → M.satisfies w ψ) := by
  by_cases h : M.satisfies w φ <;> simp [CondFormula.imp_def, h]
@[simp] theorem satisfies_and (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.and ψ) ↔ M.satisfies w φ ∧ M.satisfies w ψ := by
  by_cases h₁ : M.satisfies w φ <;> by_cases h₂ : M.satisfies w ψ <;>
    simp [CondFormula.and_def, h₁, h₂]
@[simp] theorem satisfies_iff (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.iff ψ) ↔ (M.satisfies w φ ↔ M.satisfies w ψ) := by
  by_cases h₁ : M.satisfies w φ <;> by_cases h₂ : M.satisfies w ψ <;>
    simp [CondFormula.iff_def, h₁, h₂]
@[simp] theorem satisfies_box (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.box ψ) ↔ M.truthSet ψ ∈ F.nbhd w (M.truthSet φ) := by
  rw [CondFormula.box_def, satisfies_boxright]
@[simp] theorem truthSet_var (p : PropVar) : M.truthSet (.var p) = M.val p := by ext w; simp
@[simp] theorem truthSet_bot : M.truthSet .bot = ∅ := by ext w; simp
@[simp] theorem truthSet_neg (φ : Fm) : M.truthSet φ.neg = (M.truthSet φ)ᶜ := by ext w; simp
@[simp] theorem truthSet_or (φ ψ : Fm) :
    M.truthSet (φ.or ψ) = M.truthSet φ ∪ M.truthSet ψ := by ext w; simp
@[simp] theorem truthSet_boxright (φ ψ : Fm) :
    M.truthSet (φ.boxright ψ) = {w : F.World | M.truthSet ψ ∈ F.nbhd w (M.truthSet φ)} := by
  ext w; simp
@[simp] theorem truthSet_top : M.truthSet .top = Set.univ := by ext w; simp
@[simp] theorem truthSet_imp (φ ψ : Fm) :
    M.truthSet (φ.imp ψ) = (M.truthSet φ)ᶜ ∪ M.truthSet ψ := by
  ext w; by_cases h : M.satisfies w φ <;> simp [h]
@[simp] theorem truthSet_and (φ ψ : Fm) :
    M.truthSet (φ.and ψ) = M.truthSet φ ∩ M.truthSet ψ := by ext w; simp
@[simp] theorem truthSet_iff (φ ψ : Fm) :
    M.truthSet (φ.iff ψ) =
      ((M.truthSet φ)ᶜ ∪ M.truthSet ψ) ∩ ((M.truthSet ψ)ᶜ ∪ M.truthSet φ) := by
  ext w; by_cases h₁ : M.satisfies w φ <;> by_cases h₂ : M.satisfies w ψ <;> simp [h₁, h₂]
@[simp] theorem truthSet_box (φ ψ : Fm) :
    M.truthSet (φ.box ψ) = {w : F.World | M.truthSet ψ ∈ F.nbhd w (M.truthSet φ)} := by
  ext w; simp
@[simp] theorem satisfies_dia (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.dia ψ) ↔ (M.truthSet ψ)ᶜ ∉ F.nbhd w (M.truthSet φ) := by
  rw [CondFormula.dia_def]; simp
@[simp] theorem truthSet_dia (φ ψ : Fm) :
    M.truthSet (φ.dia ψ) = {w : F.World | (M.truthSet ψ)ᶜ ∉ F.nbhd w (M.truthSet φ)} := by
  ext w; simp
@[simp] theorem satisfies_conjList (w : F.World) (l : List Fm) :
    M.satisfies w (CondFormula.conjList l) ↔ ∀ φ ∈ l, M.satisfies w φ := by
  induction l <;> simp [*]
@[simp] theorem satisfies_disjList (w : F.World) (l : List Fm) :
    M.satisfies w (CondFormula.disjList l) ↔ ∃ φ ∈ l, M.satisfies w φ := by
  induction l <;> simp [*]
@[simp] theorem truthSet_conjList (l : List Fm) :
    M.truthSet (CondFormula.conjList l) = ⋂ φ ∈ l, M.truthSet φ := by ext w; simp
@[simp] theorem truthSet_disjList (l : List Fm) :
    M.truthSet (CondFormula.disjList l) = ⋃ φ ∈ l, M.truthSet φ := by ext w; simp

end
end CondNeighborhoodModel

private theorem holds_of_isTautology (P : Fm → Prop)
    (hbot : ¬ P .bot) (hneg : ∀ χ, P χ.neg ↔ ¬ P χ)
    (hor : ∀ χ₁ χ₂, P (χ₁.or χ₂) ↔ P χ₁ ∨ P χ₂)
    {φ : Fm} (hφ : φ.IsTautology) : P φ := by
  classical
  let v : PropVar → Bool := fun p ↦ decide (P (.var p))
  let c : Fm → Fm → Bool := fun α β ↦ decide (P (α.boxright β))
  have heval : ∀ ψ : Fm, ψ.boolEval v c = decide (P ψ) := by
    intro ψ
    induction ψ with
    | var p => simp [v]
    | bot => simp [hbot]
    | neg χ ih => simp [hneg, ih]
    | or χ₁ χ₂ ih₁ ih₂ => simp [hor, ih₁, ih₂]
    | boxright α β => simp [c]
  have htrue : decide (P φ) = true := by
    rw [← heval φ]
    exact CondFormula.isTautology_iff.mp hφ v c
  exact of_decide_eq_true htrue

/-- Every classical tautology holds at every world of every neighborhood model. -/
theorem CondNeighborhoodModel.satisfies_of_isTautology {F : CondNeighborhoodFrame.{u}}
    {M : CondNeighborhoodModel F} (w : F.World) {φ : Fm} (hφ : φ.IsTautology) :
    M.satisfies w φ :=
  holds_of_isTautology (M.satisfies w) (M.satisfies_bot w)
    (M.satisfies_neg w) (M.satisfies_or w) hφ

/-- Substituted neighborhood model `M^σ` assigning `[σ p]^M` to each variable `p`. -/
def CondNeighborhoodModel.substModel {F : CondNeighborhoodFrame.{u}}
    (M : CondNeighborhoodModel F) (σ : PropVar → Fm) : CondNeighborhoodModel F :=
  ⟨fun p ↦ M.truthSet (σ p)⟩

@[simp] theorem CondNeighborhoodModel.substModel_val {F : CondNeighborhoodFrame.{u}}
    (M : CondNeighborhoodModel F) (σ : PropVar → Fm) (p : PropVar) :
    (M.substModel σ).val p = M.truthSet (σ p) := by rfl

/-- Truth-set substitution lemma for neighborhood models: `[φ^σ]^M = [φ]^{M^σ}`. -/
theorem CondNeighborhoodModel.truthSet_subst {F : CondNeighborhoodFrame.{u}}
    (M : CondNeighborhoodModel F) (σ : PropVar → Fm) (φ : Fm) :
    M.truthSet (φ.subst σ) = (M.substModel σ).truthSet φ := by
  induction φ with
  | var p => simp
  | bot => simp
  | neg ψ ih => simp [ih]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | boxright ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Pointwise substitution lemma for neighborhood models: `⊨^M_w φ^σ` iff `⊨^{M^σ}_w φ`. -/
theorem CondNeighborhoodModel.satisfies_subst {F : CondNeighborhoodFrame.{u}}
    (M : CondNeighborhoodModel F) (σ : PropVar → Fm) (w : F.World) (φ : Fm) :
    M.satisfies w (φ.subst σ) ↔ (M.substModel σ).satisfies w φ := by
  rw [← mem_truthSet_iff, ← mem_truthSet_iff, truthSet_subst]

@[simp] theorem CondNeighborhoodModel.truthSet_substModel {F : CondNeighborhoodFrame.{u}}
    (M : CondNeighborhoodModel F) (σ : PropVar → Fm) (φ : Fm) :
    (M.substModel σ).truthSet φ = M.truthSet (φ.subst σ) :=
  (M.truthSet_subst σ φ).symm

@[simp] theorem CondNeighborhoodModel.satisfies_substModel {F : CondNeighborhoodFrame.{u}}
    (M : CondNeighborhoodModel F) (σ : PropVar → Fm) (w : F.World) (φ : Fm) :
    (M.substModel σ).satisfies w φ ↔ M.satisfies w (φ.subst σ) :=
  (M.satisfies_subst σ w φ).symm

private theorem closedFormula_ind {P : Fm → Prop}
    (hbot : P .bot)
    (hneg : ∀ ψ, P ψ → P ψ.neg)
    (hor : ∀ ψ₁ ψ₂, P ψ₁ → P ψ₂ → P (ψ₁.or ψ₂))
    (hbox : ∀ ψ₁ ψ₂, P ψ₁ → P ψ₂ → P (ψ₁.boxright ψ₂))
    {φ : Fm} (hφ : φ.IsClosed) : P φ := by
  induction φ with
  | var p => exact False.elim (CondFormula.isClosed_var p hφ)
  | bot => exact hbot
  | neg ψ ih =>
      rw [CondFormula.isClosed_neg] at hφ
      exact hneg ψ (ih hφ)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      rw [CondFormula.isClosed_or] at hφ
      exact hor ψ₁ ψ₂ (ih₁ hφ.1) (ih₂ hφ.2)
  | boxright ψ₁ ψ₂ ih₁ ih₂ =>
      rw [CondFormula.isClosed_boxright] at hφ
      exact hbox ψ₁ ψ₂ (ih₁ hφ.1) (ih₂ hφ.2)

/-- Two neighborhood models over the same frame assign the same truth set to every closed
formula. -/
theorem CondNeighborhoodModel.truthSet_eq_of_isClosed {F : CondNeighborhoodFrame.{u}}
    (M₁ M₂ : CondNeighborhoodModel F) {φ : Fm} (hφ : φ.IsClosed) :
    M₁.truthSet φ = M₂.truthSet φ :=
  closedFormula_ind (P := fun ψ ↦ M₁.truthSet ψ = M₂.truthSet ψ)
    (by simp) (fun _ h ↦ by simp [h]) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) hφ

/-- Two neighborhood models over the same frame agree pointwise on every closed formula. -/
theorem CondNeighborhoodModel.satisfies_iff_of_isClosed {F : CondNeighborhoodFrame.{u}}
    (M₁ M₂ : CondNeighborhoodModel F) (w : F.World) {φ : Fm} (hφ : φ.IsClosed) :
    M₁.satisfies w φ ↔ M₂.satisfies w φ := by
  rw [← mem_truthSet_iff, ← mem_truthSet_iff, truthSet_eq_of_isClosed M₁ M₂ hφ]

/-- Validity `⊨^M φ` of a formula `φ` in a neighborhood model `M`. -/
def CondNeighborhoodModel.Validates {F : CondNeighborhoodFrame.{u}}
    (M : CondNeighborhoodModel F) (φ : Fm) : Prop :=
  ∀ w : F.World, M.satisfies w φ

theorem CondNeighborhoodModel.validates_def {F : CondNeighborhoodFrame.{u}}
    (M : CondNeighborhoodModel F) (φ : Fm) :
    M.Validates φ = ∀ w : F.World, M.satisfies w φ := by rfl

@[simp] theorem CondNeighborhoodModel.validates_iff {F : CondNeighborhoodFrame.{u}}
    {M : CondNeighborhoodModel F} {φ : Fm} :
    M.Validates φ ↔ ∀ w : F.World, M.satisfies w φ := by rfl

/-- A neighborhood model validates `φ` iff `[φ]^M = W`. -/
theorem CondNeighborhoodModel.validates_iff_truthSet_eq_univ {F : CondNeighborhoodFrame.{u}}
    {M : CondNeighborhoodModel F} {φ : Fm} :
    M.Validates φ ↔ M.truthSet φ = Set.univ := by
  rw [validates_iff, Set.eq_univ_iff_forall]; simp

/-- Validity `⊨^F φ` of a formula `φ` in a neighborhood frame `F`. -/
def CondNeighborhoodFrame.Validates (F : CondNeighborhoodFrame.{u}) (φ : Fm) : Prop :=
  ∀ M : CondNeighborhoodModel F, M.Validates φ

theorem CondNeighborhoodFrame.validates_def (F : CondNeighborhoodFrame.{u}) (φ : Fm) :
    F.Validates φ = ∀ M : CondNeighborhoodModel F, M.Validates φ := by rfl

@[simp] theorem CondNeighborhoodFrame.validates_iff {F : CondNeighborhoodFrame.{u}} {φ : Fm} :
    F.Validates φ ↔ ∀ M : CondNeighborhoodModel F, M.Validates φ := by rfl

/-- The logic `L(F) = {φ ∈ Fm | ⊨^F φ}` of a neighborhood frame `F`. -/
def CondNeighborhoodFrame.logic (F : CondNeighborhoodFrame.{u}) : Set Fm :=
  {φ : Fm | F.Validates φ}

theorem CondNeighborhoodFrame.logic_def (F : CondNeighborhoodFrame.{u}) :
    F.logic = {φ : Fm | F.Validates φ} := by rfl

@[simp] theorem CondNeighborhoodFrame.mem_logic_iff {F : CondNeighborhoodFrame.{u}} {φ : Fm} :
    φ ∈ F.logic ↔ F.Validates φ := by rfl

/-- Validity of a formula `φ` across a class `C` of neighborhood frames. -/
def nbhdClassValidates (C : Set CondNeighborhoodFrame.{u}) (φ : Fm) : Prop :=
  ∀ F ∈ C, F.Validates φ

theorem nbhdClassValidates_def (C : Set CondNeighborhoodFrame.{u}) (φ : Fm) :
    nbhdClassValidates C φ = ∀ F ∈ C, F.Validates φ := by rfl

@[simp] theorem nbhdClassValidates_iff {C : Set CondNeighborhoodFrame.{u}} {φ : Fm} :
    nbhdClassValidates C φ ↔ ∀ F ∈ C, F.Validates φ := by rfl

/-- The logic `L(C) = ⋂_{F ∈ C} L(F)` of a class `C` of neighborhood frames. -/
def nbhdClassLogic (C : Set CondNeighborhoodFrame.{u}) : Set Fm :=
  ⋂ F ∈ C, F.logic

theorem nbhdClassLogic_def (C : Set CondNeighborhoodFrame.{u}) :
    nbhdClassLogic C = ⋂ F ∈ C, F.logic := by rfl

@[simp] theorem mem_nbhdClassLogic_iff {C : Set CondNeighborhoodFrame.{u}} {φ : Fm} :
    φ ∈ nbhdClassLogic C ↔ nbhdClassValidates C φ := by
  simp [nbhdClassLogic_def]

/-- The class `NR` of all regular neighborhood frames in universe `u`. -/
def regularNeighborhoodClass : Set CondNeighborhoodFrame.{u} :=
  {F : CondNeighborhoodFrame.{u} | F.IsRegular}

theorem regularNeighborhoodClass_def :
    regularNeighborhoodClass.{u} = {F : CondNeighborhoodFrame.{u} | F.IsRegular} := by rfl

@[simp] theorem mem_regularNeighborhoodClass_iff {F : CondNeighborhoodFrame.{u}} :
    F ∈ regularNeighborhoodClass.{u} ↔ F.IsRegular := by rfl

/-- The logic `L(F)` of every neighborhood frame `F` is a conditional logic. -/
theorem CondNeighborhoodFrame.isCondLogic_logic (F : CondNeighborhoodFrame.{u}) :
    IsCondLogic F.logic := by
  rw [isCondLogic_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ M w
    exact M.satisfies_of_isTautology w hφ
  · intro φ ψ hφ himp M w
    exact (M.satisfies_imp w φ ψ).mp (himp M w) (hφ M w)
  · intro φ σ hφ M w
    exact (M.satisfies_subst σ w φ).mpr (hφ (M.substModel σ) w)

/-- The logic `L(F)` of every neighborhood frame `F` is closed under `RCEA`. -/
theorem CondNeighborhoodFrame.closedRCEA_logic (F : CondNeighborhoodFrame.{u}) :
    ClosedRCEA F.logic := by
  rw [closedRCEA_iff]
  intro φ ψ θ hiff (M : CondNeighborhoodModel F) w
  have hset : M.truthSet φ = M.truthSet ψ := by
    ext x
    simpa using hiff M x
  simp [hset]

/-- The logic `L(F)` of every neighborhood frame `F` is closed under `RCEC`. -/
theorem CondNeighborhoodFrame.closedRCEC_logic (F : CondNeighborhoodFrame.{u}) :
    ClosedRCEC F.logic := by
  rw [closedRCEC_iff]
  intro φ ψ θ hiff (M : CondNeighborhoodModel F) w
  have hset : M.truthSet φ = M.truthSet ψ := by
    ext x
    simpa using hiff M x
  simp [hset]

/-- The logic `L(F)` of every neighborhood frame `F` is consistent. -/
theorem CondNeighborhoodFrame.isConsistentLogic_logic (F : CondNeighborhoodFrame.{u}) :
    IsConsistentLogic F.logic := by
  rw [isConsistentLogic_iff]
  obtain ⟨w₀⟩ := F.nonempty_world
  intro hbot
  exact hbot ⟨fun _ ↦ ∅⟩ w₀

/-- Every neighborhood frame satisfying `(cm)` validates `axiomCM`. -/
theorem CondNeighborhoodFrame.axiomCM_mem_logic {F : CondNeighborhoodFrame.{u}}
    (hCM : F.SatisfiesCM) (φ ψ θ : Fm) :
    axiomCM φ ψ θ ∈ F.logic := by
  intro M w
  rw [axiomCM_def]
  simp only [CondNeighborhoodModel.satisfies_imp, CondNeighborhoodModel.satisfies_boxright,
    CondNeighborhoodModel.satisfies_and, CondNeighborhoodModel.truthSet_and]
  exact hCM w (M.truthSet ψ) (M.truthSet θ) (M.truthSet φ)

/-- Every neighborhood frame satisfying `(cc)` validates `axiomCC`. -/
theorem CondNeighborhoodFrame.axiomCC_mem_logic {F : CondNeighborhoodFrame.{u}}
    (hCC : F.SatisfiesCC) (φ ψ θ : Fm) :
    axiomCC φ ψ θ ∈ F.logic := by
  intro M w
  rw [axiomCC_def]
  simp only [CondNeighborhoodModel.satisfies_imp, CondNeighborhoodModel.satisfies_boxright,
    CondNeighborhoodModel.satisfies_and, CondNeighborhoodModel.truthSet_and, and_imp]
  exact hCC w (M.truthSet ψ) (M.truthSet θ) (M.truthSet φ)

/-- Every neighborhood frame satisfying `(cn)` validates `axiomCN`. -/
theorem CondNeighborhoodFrame.axiomCN_mem_logic {F : CondNeighborhoodFrame.{u}}
    (hCN : F.SatisfiesCN) (φ : Fm) :
    axiomCN φ ∈ F.logic := by
  intro M w
  rw [axiomCN_def]
  simp [hCN w (M.truthSet φ)]

/-- If `F` is a regular neighborhood frame, then `L(F)` is a regular conditional logic. -/
theorem CondNeighborhoodFrame.isRegular_logic {F : CondNeighborhoodFrame.{u}}
    (hF : F.IsRegular) :
    Papers.arxiv_2607_21320.IsRegular F.logic := by
  rw [Papers.arxiv_2607_21320.isRegular_iff, isSemiregular_iff]
  exact ⟨⟨F.isCondLogic_logic, F.axiomCM_mem_logic hF.1, F.axiomCC_mem_logic hF.2,
    F.closedRCEC_logic⟩, F.closedRCEA_logic⟩

/-- Soundness of `CR` for individual regular neighborhood frames: `CR ⊆ L(F)`. -/
theorem CondNeighborhoodFrame.logicCR_subset_logic {F : CondNeighborhoodFrame.{u}}
    (hF : F.IsRegular) :
    logicCR ⊆ F.logic :=
  logicCR_subset (F.isRegular_logic hF)

/-- The logic `L(NR)` of the class of all regular neighborhood frames is a regular conditional
logic. -/
theorem isRegular_nbhdClassLogic_regularNeighborhoodClass :
    IsRegular (nbhdClassLogic regularNeighborhoodClass.{u}) := by
  rw [isRegular_iff, isSemiregular_iff, isCondLogic_iff, closedRCEC_iff, closedRCEA_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro φ hφ
    rw [mem_nbhdClassLogic_iff, nbhdClassValidates_iff]
    intro F _
    exact F.isCondLogic_logic.tautology hφ
  · intro φ ψ hφ himp
    rw [mem_nbhdClassLogic_iff, nbhdClassValidates_iff] at hφ himp ⊢
    intro F hF
    exact F.isCondLogic_logic.mp (hφ F hF) (himp F hF)
  · intro φ σ hφ
    rw [mem_nbhdClassLogic_iff, nbhdClassValidates_iff] at hφ ⊢
    intro F hF
    exact F.isCondLogic_logic.subst σ (hφ F hF)
  · intro φ ψ θ
    rw [mem_nbhdClassLogic_iff, nbhdClassValidates_iff]
    intro F hF
    exact F.axiomCM_mem_logic hF.1 φ ψ θ
  · intro φ ψ θ
    rw [mem_nbhdClassLogic_iff, nbhdClassValidates_iff]
    intro F hF
    exact F.axiomCC_mem_logic hF.2 φ ψ θ
  · intro φ ψ θ hiff
    rw [mem_nbhdClassLogic_iff, nbhdClassValidates_iff] at hiff ⊢
    intro F hF
    exact closedRCEC_iff.mp F.closedRCEC_logic θ (hiff F hF)
  · intro φ ψ θ hiff
    rw [mem_nbhdClassLogic_iff, nbhdClassValidates_iff] at hiff ⊢
    intro F hF
    exact closedRCEA_iff.mp F.closedRCEA_logic θ (hiff F hF)

/-- Soundness of `CR` with respect to the class `NR` of regular neighborhood frames. -/
theorem logicCR_subset_nbhdClassLogic_regularNeighborhoodClass :
    logicCR ⊆ nbhdClassLogic regularNeighborhoodClass.{u} :=
  logicCR_subset isRegular_nbhdClassLogic_regularNeighborhoodClass

/-- If `F` is a normal neighborhood frame, then `L(F)` is a normal conditional logic. -/
theorem CondNeighborhoodFrame.isNormal_logic {F : CondNeighborhoodFrame.{u}}
    (hF : F.IsNormal) :
    Papers.arxiv_2607_21320.IsNormal F.logic := by
  rw [Papers.arxiv_2607_21320.isNormal_iff]
  exact ⟨F.isRegular_logic hF.1, F.axiomCN_mem_logic hF.2⟩

/-! ### Formula selection frames, models, substitution pullbacks, and soundness of `Ck` -/

/-- A formula selection frame `⟨W, f⟩` consisting of a nonempty type of worlds and a selection
function `f : W → Fm → Set W` indexed by worlds and formulas. -/
structure FormulaSelectionFrame : Type (u + 1) where
  /-- Underlying type of worlds. -/
  World : Type u
  /-- Nonemptiness of the set of worlds. -/
  nonempty_world : Nonempty World
  /-- Selection function indexed by worlds and conditional antecedent formulas. -/
  select : World → Fm → Set World

instance FormulaSelectionFrame.instNonemptyWorld (F : FormulaSelectionFrame.{u}) :
    Nonempty F.World :=
  F.nonempty_world

/-- A formula selection model `⟨W, f, V⟩` over a formula selection frame `F`. -/
structure FormulaSelectionModel (F : FormulaSelectionFrame.{u}) : Type u where
  /-- Valuation assigning a set of worlds to each propositional variable. -/
  val : PropVar → Set F.World

/-- Pointwise satisfaction `⊨^M_w φ` in a formula selection model `M`. -/
def FormulaSelectionModel.satisfies {F : FormulaSelectionFrame.{u}}
    (M : FormulaSelectionModel F) : F.World → Fm → Prop
  | w, .var p => w ∈ M.val p
  | _, .bot => False
  | w, .neg φ => ¬ M.satisfies w φ
  | w, .or φ ψ => M.satisfies w φ ∨ M.satisfies w ψ
  | w, .boxright φ ψ => F.select w φ ⊆ {x : F.World | M.satisfies x ψ}

/-- The truth set `[φ]^M = {w ∈ W | ⊨^M_w φ}` in a formula selection model `M`. -/
def FormulaSelectionModel.truthSet {F : FormulaSelectionFrame.{u}}
    (M : FormulaSelectionModel F) (φ : Fm) : Set F.World :=
  {w : F.World | M.satisfies w φ}

namespace FormulaSelectionModel

variable {F : FormulaSelectionFrame.{u}}

theorem truthSet_def (M : FormulaSelectionModel F) (φ : Fm) :
    M.truthSet φ = {w : F.World | M.satisfies w φ} := by rfl

@[simp] theorem mem_truthSet_iff {M : FormulaSelectionModel F} {φ : Fm} {w : F.World} :
    w ∈ M.truthSet φ ↔ M.satisfies w φ := by rfl

section
variable (M : FormulaSelectionModel F)

@[simp] theorem satisfies_var (w : F.World) (p : PropVar) :
    M.satisfies w (.var p) ↔ w ∈ M.val p := by rfl
@[simp] theorem satisfies_bot (w : F.World) : ¬ M.satisfies w .bot := by exact id
@[simp] theorem satisfies_neg (w : F.World) (φ : Fm) :
    M.satisfies w φ.neg ↔ ¬ M.satisfies w φ := by rfl
@[simp] theorem satisfies_or (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.or ψ) ↔ M.satisfies w φ ∨ M.satisfies w ψ := by rfl
@[simp] theorem satisfies_boxright (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.boxright ψ) ↔ F.select w φ ⊆ M.truthSet ψ := by rfl
@[simp] theorem satisfies_top (w : F.World) : M.satisfies w .top := by
  rw [CondFormula.top_def]; simp
@[simp] theorem satisfies_imp (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.imp ψ) ↔ (M.satisfies w φ → M.satisfies w ψ) := by
  by_cases h : M.satisfies w φ <;> simp [CondFormula.imp_def, h]
@[simp] theorem satisfies_and (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.and ψ) ↔ M.satisfies w φ ∧ M.satisfies w ψ := by
  by_cases h₁ : M.satisfies w φ <;> by_cases h₂ : M.satisfies w ψ <;>
    simp [CondFormula.and_def, h₁, h₂]
@[simp] theorem satisfies_iff (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.iff ψ) ↔ (M.satisfies w φ ↔ M.satisfies w ψ) := by
  by_cases h₁ : M.satisfies w φ <;> by_cases h₂ : M.satisfies w ψ <;>
    simp [CondFormula.iff_def, h₁, h₂]
@[simp] theorem satisfies_box (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.box ψ) ↔ F.select w φ ⊆ M.truthSet ψ := by
  rw [CondFormula.box_def, satisfies_boxright]
@[simp] theorem satisfies_dia (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.dia ψ) ↔ ∃ x ∈ F.select w φ, M.satisfies x ψ := by
  classical rw [CondFormula.dia_def, satisfies_neg, satisfies_boxright]; simp [Set.subset_def]
@[simp] theorem satisfies_conjList (w : F.World) (l : List Fm) :
    M.satisfies w (CondFormula.conjList l) ↔ ∀ φ ∈ l, M.satisfies w φ := by
  induction l <;> simp [*]
@[simp] theorem satisfies_disjList (w : F.World) (l : List Fm) :
    M.satisfies w (CondFormula.disjList l) ↔ ∃ φ ∈ l, M.satisfies w φ := by
  induction l <;> simp [*]
@[simp] theorem truthSet_var (p : PropVar) : M.truthSet (.var p) = M.val p := by ext w; simp
@[simp] theorem truthSet_bot : M.truthSet .bot = ∅ := by ext w; simp
@[simp] theorem truthSet_neg (φ : Fm) : M.truthSet φ.neg = (M.truthSet φ)ᶜ := by ext w; simp
@[simp] theorem truthSet_or (φ ψ : Fm) :
    M.truthSet (φ.or ψ) = M.truthSet φ ∪ M.truthSet ψ := by ext w; simp
@[simp] theorem truthSet_boxright (φ ψ : Fm) :
    M.truthSet (φ.boxright ψ) = {w : F.World | F.select w φ ⊆ M.truthSet ψ} := by ext w; simp
@[simp] theorem truthSet_top : M.truthSet .top = Set.univ := by ext w; simp
@[simp] theorem truthSet_imp (φ ψ : Fm) :
    M.truthSet (φ.imp ψ) = (M.truthSet φ)ᶜ ∪ M.truthSet ψ := by
  ext w; by_cases h : M.satisfies w φ <;> simp [h]
@[simp] theorem truthSet_and (φ ψ : Fm) :
    M.truthSet (φ.and ψ) = M.truthSet φ ∩ M.truthSet ψ := by ext w; simp
@[simp] theorem truthSet_iff (φ ψ : Fm) :
    M.truthSet (φ.iff ψ) =
      ((M.truthSet φ)ᶜ ∪ M.truthSet ψ) ∩ ((M.truthSet ψ)ᶜ ∪ M.truthSet φ) := by
  ext w; by_cases h₁ : M.satisfies w φ <;> by_cases h₂ : M.satisfies w ψ <;> simp [h₁, h₂]
@[simp] theorem truthSet_box (φ ψ : Fm) :
    M.truthSet (φ.box ψ) = {w : F.World | F.select w φ ⊆ M.truthSet ψ} := by ext w; simp
@[simp] theorem truthSet_dia (φ ψ : Fm) :
    M.truthSet (φ.dia ψ) = {w : F.World | ∃ x ∈ F.select w φ, M.satisfies x ψ} := by ext w; simp
@[simp] theorem truthSet_conjList (l : List Fm) :
    M.truthSet (CondFormula.conjList l) = ⋂ φ ∈ l, M.truthSet φ := by ext w; simp
@[simp] theorem truthSet_disjList (l : List Fm) :
    M.truthSet (CondFormula.disjList l) = ⋃ φ ∈ l, M.truthSet φ := by ext w; simp

end
end FormulaSelectionModel

/-- Every classical tautology holds at every world of every formula selection model. -/
theorem FormulaSelectionModel.satisfies_of_isTautology {F : FormulaSelectionFrame.{u}}
    {M : FormulaSelectionModel F} (w : F.World) {φ : Fm} (hφ : φ.IsTautology) :
    M.satisfies w φ :=
  holds_of_isTautology (M.satisfies w) (M.satisfies_bot w)
    (M.satisfies_neg w) (M.satisfies_or w) hφ

/-- Two formula selection models over the same frame assign the same truth set to every closed
formula. -/
theorem FormulaSelectionModel.truthSet_eq_of_isClosed {F : FormulaSelectionFrame.{u}}
    (M₁ M₂ : FormulaSelectionModel F) {φ : Fm} (hφ : φ.IsClosed) :
    M₁.truthSet φ = M₂.truthSet φ :=
  closedFormula_ind (P := fun ψ ↦ M₁.truthSet ψ = M₂.truthSet ψ)
    (by simp) (fun _ h ↦ by simp [h]) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun _ _ _ h₂ ↦ by simp [h₂]) hφ

/-- Two formula selection models over the same frame agree pointwise on every closed formula. -/
theorem FormulaSelectionModel.satisfies_iff_of_isClosed {F : FormulaSelectionFrame.{u}}
    (M₁ M₂ : FormulaSelectionModel F) (w : F.World) {φ : Fm} (hφ : φ.IsClosed) :
    M₁.satisfies w φ ↔ M₂.satisfies w φ := by
  rw [← mem_truthSet_iff, ← mem_truthSet_iff, truthSet_eq_of_isClosed M₁ M₂ hφ]

/-- Validity `⊨^M φ` in a formula selection model `M`. -/
def FormulaSelectionModel.Validates {F : FormulaSelectionFrame.{u}}
    (M : FormulaSelectionModel F) (φ : Fm) : Prop :=
  ∀ w : F.World, M.satisfies w φ

theorem FormulaSelectionModel.validates_def {F : FormulaSelectionFrame.{u}}
    (M : FormulaSelectionModel F) (φ : Fm) :
    M.Validates φ = ∀ w : F.World, M.satisfies w φ := by rfl

@[simp] theorem FormulaSelectionModel.validates_iff {F : FormulaSelectionFrame.{u}}
    {M : FormulaSelectionModel F} {φ : Fm} :
    M.Validates φ ↔ ∀ w : F.World, M.satisfies w φ := by rfl

/-- A formula selection model validates `φ` iff `[φ]^M = W`. -/
theorem FormulaSelectionModel.validates_iff_truthSet_eq_univ {F : FormulaSelectionFrame.{u}}
    {M : FormulaSelectionModel F} {φ : Fm} :
    M.Validates φ ↔ M.truthSet φ = Set.univ := by
  rw [validates_iff, Set.eq_univ_iff_forall]; simp

/-- Validity `⊨^F φ` in a formula selection frame `F`. -/
def FormulaSelectionFrame.Validates (F : FormulaSelectionFrame.{u}) (φ : Fm) : Prop :=
  ∀ M : FormulaSelectionModel F, M.Validates φ

theorem FormulaSelectionFrame.validates_def (F : FormulaSelectionFrame.{u}) (φ : Fm) :
    F.Validates φ = ∀ M : FormulaSelectionModel F, M.Validates φ := by rfl

@[simp] theorem FormulaSelectionFrame.validates_iff {F : FormulaSelectionFrame.{u}} {φ : Fm} :
    F.Validates φ ↔ ∀ M : FormulaSelectionModel F, M.Validates φ := by rfl

/-- The set `L(F) = {φ ∈ Fm | ⊨^F φ}` of formulas valid on a formula selection frame `F`. -/
def FormulaSelectionFrame.logic (F : FormulaSelectionFrame.{u}) : Set Fm :=
  {φ : Fm | F.Validates φ}

theorem FormulaSelectionFrame.logic_def (F : FormulaSelectionFrame.{u}) :
    F.logic = {φ : Fm | F.Validates φ} := by rfl

@[simp] theorem FormulaSelectionFrame.mem_logic_iff {F : FormulaSelectionFrame.{u}} {φ : Fm} :
    φ ∈ F.logic ↔ F.Validates φ := by rfl

/-- Validity of `φ` across a class `C` of formula selection frames. -/
def formulaClassValidates (C : Set FormulaSelectionFrame.{u}) (φ : Fm) : Prop :=
  ∀ F ∈ C, F.Validates φ

theorem formulaClassValidates_def (C : Set FormulaSelectionFrame.{u}) (φ : Fm) :
    formulaClassValidates C φ = ∀ F ∈ C, F.Validates φ := by rfl

@[simp] theorem formulaClassValidates_iff {C : Set FormulaSelectionFrame.{u}} {φ : Fm} :
    formulaClassValidates C φ ↔ ∀ F ∈ C, F.Validates φ := by rfl

/-- The logic `L(C) = ⋂_{F ∈ C} L(F)` of a class `C` of formula selection frames. -/
def formulaClassLogic (C : Set FormulaSelectionFrame.{u}) : Set Fm :=
  ⋂ F ∈ C, F.logic

theorem formulaClassLogic_def (C : Set FormulaSelectionFrame.{u}) :
    formulaClassLogic C = ⋂ F ∈ C, F.logic := by rfl

@[simp] theorem mem_formulaClassLogic_iff {C : Set FormulaSelectionFrame.{u}} {φ : Fm} :
    φ ∈ formulaClassLogic C ↔ formulaClassValidates C φ := by
  simp [formulaClassLogic_def]

/-- The class of all formula selection frames in universe `u`. -/
def formulaSelectionClass : Set FormulaSelectionFrame.{u} :=
  Set.univ

theorem formulaSelectionClass_def :
    formulaSelectionClass.{u} = (Set.univ : Set FormulaSelectionFrame.{u}) := by rfl

@[simp] theorem mem_formulaSelectionClass_iff {F : FormulaSelectionFrame.{u}} :
    F ∈ formulaSelectionClass.{u} := by
  rw [formulaSelectionClass_def]; exact mem_univ F

/-- Every formula selection frame validates all classical tautologies. -/
theorem FormulaSelectionFrame.tautology_mem_logic (F : FormulaSelectionFrame.{u})
    {φ : Fm} (hφ : φ.IsTautology) : φ ∈ F.logic :=
  fun (_ : FormulaSelectionModel F) w ↦ FormulaSelectionModel.satisfies_of_isTautology w hφ

/-- `L(F)` is closed under modus ponens for every formula selection frame `F`. -/
theorem FormulaSelectionFrame.mp_logic (F : FormulaSelectionFrame.{u})
    {φ ψ : Fm} (hφ : φ ∈ F.logic) (himp : φ.imp ψ ∈ F.logic) : ψ ∈ F.logic :=
  fun (M : FormulaSelectionModel F) w ↦ (M.satisfies_imp w φ ψ).mp (himp M w) (hφ M w)

/-- Every formula selection frame validates `axiomCM`. -/
theorem FormulaSelectionFrame.axiomCM_mem_logic (F : FormulaSelectionFrame.{u})
    (φ ψ θ : Fm) : axiomCM φ ψ θ ∈ F.logic := by
  intro (M : FormulaSelectionModel F) w; rw [axiomCM_def]; simp [Set.subset_inter_iff]

/-- Every formula selection frame validates `axiomCC`. -/
theorem FormulaSelectionFrame.axiomCC_mem_logic (F : FormulaSelectionFrame.{u})
    (φ ψ θ : Fm) : axiomCC φ ψ θ ∈ F.logic := by
  intro (M : FormulaSelectionModel F) w; rw [axiomCC_def]; simp [Set.subset_inter_iff]

/-- Every formula selection frame validates `axiomCN`. -/
theorem FormulaSelectionFrame.axiomCN_mem_logic (F : FormulaSelectionFrame.{u})
    (φ : Fm) : axiomCN φ ∈ F.logic := by
  intro (M : FormulaSelectionModel F) w; rw [axiomCN_def]; simp

/-- `L(F)` is closed under `RCEC` for every formula selection frame `F`. -/
theorem FormulaSelectionFrame.closedRCEC_logic (F : FormulaSelectionFrame.{u}) :
    ClosedRCEC F.logic := by
  rw [closedRCEC_iff]
  intro φ ψ θ hiff (M : FormulaSelectionModel F) w
  have hset : M.truthSet φ = M.truthSet ψ := by
    ext x; simpa using hiff M x
  simp [hset]

/-- `L(F)` is consistent for every formula selection frame `F`. -/
theorem FormulaSelectionFrame.isConsistentLogic_logic (F : FormulaSelectionFrame.{u}) :
    IsConsistentLogic F.logic := by
  rw [isConsistentLogic_iff]
  obtain ⟨w₀⟩ := F.nonempty_world
  intro hbot
  exact hbot ⟨fun _ ↦ ∅⟩ w₀

/-- Pullback of a formula selection frame `F` along a uniform substitution `σ`, with
`f^σ(w, ψ) = f(w, ψ^σ)`. -/
@[expose]
def FormulaSelectionFrame.pullbackSubst (F : FormulaSelectionFrame.{u})
    (σ : PropVar → Fm) : FormulaSelectionFrame.{u} where
  World := F.World
  nonempty_world := F.nonempty_world
  select w ψ := F.select w (ψ.subst σ)

/-- The world type of `F.pullbackSubst σ` coincides with `F.World`. -/
theorem FormulaSelectionFrame.pullbackSubst_world (F : FormulaSelectionFrame.{u})
    (σ : PropVar → Fm) : (F.pullbackSubst σ).World = F.World := rfl

@[simp] theorem FormulaSelectionFrame.pullbackSubst_select (F : FormulaSelectionFrame.{u})
    (σ : PropVar → Fm) (w : F.World) (ψ : Fm) :
    (F.pullbackSubst σ).select w ψ = F.select w (ψ.subst σ) := rfl

/-- Pullback of a formula selection model `M` over `F` to `F.pullbackSubst σ` assigning
`V^σ(p) = [σ p]^M`. -/
def FormulaSelectionModel.pullbackSubst {F : FormulaSelectionFrame.{u}}
    (M : FormulaSelectionModel F) (σ : PropVar → Fm) :
    FormulaSelectionModel (F.pullbackSubst σ) where
  val p := M.truthSet (σ p)

@[simp] theorem FormulaSelectionModel.pullbackSubst_val {F : FormulaSelectionFrame.{u}}
    (M : FormulaSelectionModel F) (σ : PropVar → Fm) (p : PropVar) :
    (M.pullbackSubst σ).val p = M.truthSet (σ p) := by rfl

/-- Truth-set substitution lemma for formula selection models: `[ψ]^{M^σ} = [ψ^σ]^M`. -/
@[simp]
theorem FormulaSelectionModel.truthSet_pullbackSubst {F : FormulaSelectionFrame.{u}}
    (M : FormulaSelectionModel F) (σ : PropVar → Fm) (ψ : Fm) :
    (M.pullbackSubst σ).truthSet ψ = M.truthSet (ψ.subst σ) := by
  induction ψ with
  | var p =>
      rw [CondFormula.subst_var, FormulaSelectionModel.truthSet_var,
        FormulaSelectionModel.pullbackSubst_val]
  | bot =>
      rw [FormulaSelectionModel.truthSet_bot, CondFormula.subst_bot,
        FormulaSelectionModel.truthSet_bot]
      rfl
  | neg χ ih =>
      rw [FormulaSelectionModel.truthSet_neg, CondFormula.subst_neg,
        FormulaSelectionModel.truthSet_neg, ih]
      rfl
  | or χ₁ χ₂ ih₁ ih₂ =>
      rw [FormulaSelectionModel.truthSet_or, CondFormula.subst_or,
        FormulaSelectionModel.truthSet_or, ih₁, ih₂]
      rfl
  | boxright χ₁ χ₂ _ ih₂ =>
      ext w
      rw [CondFormula.subst_boxright, FormulaSelectionModel.mem_truthSet_iff,
        FormulaSelectionModel.satisfies_boxright, ih₂]
      exact Iff.rfl

/-- Substitution lemma for formula selection models: `⊨^{M^σ}_w ψ` iff `⊨^M_w ψ^σ`. -/
@[simp]
theorem FormulaSelectionModel.satisfies_pullbackSubst {F : FormulaSelectionFrame.{u}}
    (M : FormulaSelectionModel F) (σ : PropVar → Fm) (w : F.World) (ψ : Fm) :
    (M.pullbackSubst σ).satisfies w ψ ↔ M.satisfies w (ψ.subst σ) := by
  change w ∈ (M.pullbackSubst σ).truthSet ψ ↔ w ∈ M.truthSet (ψ.subst σ)
  rw [M.truthSet_pullbackSubst σ ψ]
  exact Iff.rfl

/-- For any class `C` of formula selection frames closed under `pullbackSubst`, `L(C)` is a
seminormal conditional logic. -/
theorem isSeminormal_formulaClassLogic_of_pullbackClosed
    {C : Set FormulaSelectionFrame.{u}}
    (hPull : ∀ F ∈ C, ∀ σ : PropVar → Fm, F.pullbackSubst σ ∈ C) :
    IsSeminormal (formulaClassLogic C) := by
  rw [isSeminormal_iff, isSemiregular_iff, isCondLogic_iff, closedRCEC_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro φ hφ
    rw [mem_formulaClassLogic_iff, formulaClassValidates_iff]
    intro F _; exact F.tautology_mem_logic hφ
  · intro φ ψ hφ himp
    rw [mem_formulaClassLogic_iff, formulaClassValidates_iff] at hφ himp ⊢
    intro F hF; exact F.mp_logic (hφ F hF) (himp F hF)
  · intro φ σ hφ
    rw [mem_formulaClassLogic_iff, formulaClassValidates_iff] at hφ ⊢
    intro F hF M w
    exact (M.satisfies_pullbackSubst σ w φ).mp
      (hφ (F.pullbackSubst σ) (hPull F hF σ) (M.pullbackSubst σ) w)
  · intro φ ψ θ
    rw [mem_formulaClassLogic_iff, formulaClassValidates_iff]
    intro F _; exact F.axiomCM_mem_logic φ ψ θ
  · intro φ ψ θ
    rw [mem_formulaClassLogic_iff, formulaClassValidates_iff]
    intro F _; exact F.axiomCC_mem_logic φ ψ θ
  · intro φ ψ θ hiff
    rw [mem_formulaClassLogic_iff, formulaClassValidates_iff] at hiff ⊢
    intro F hF; exact closedRCEC_iff.mp F.closedRCEC_logic θ (hiff F hF)
  · intro φ
    rw [mem_formulaClassLogic_iff, formulaClassValidates_iff]
    intro F _; exact F.axiomCN_mem_logic φ

/-- For any nonempty class `C` of formula selection frames, `L(C)` is consistent. -/
theorem isConsistentLogic_formulaClassLogic_of_nonempty
    {C : Set FormulaSelectionFrame.{u}} (hC : C.Nonempty) :
    IsConsistentLogic (formulaClassLogic C) := by
  obtain ⟨F, hF⟩ := hC
  rw [isConsistentLogic_iff]
  intro hbot
  exact isConsistentLogic_iff.mp F.isConsistentLogic_logic
    ((mem_formulaClassLogic_iff.mp hbot) F hF)

/-- The logic of the class of all formula selection frames is a seminormal conditional logic. -/
theorem isSeminormal_formulaClassLogic_formulaSelectionClass :
    IsSeminormal (formulaClassLogic formulaSelectionClass.{u}) :=
  isSeminormal_formulaClassLogic_of_pullbackClosed (fun _ _ _ ↦ by simp)

/-- Soundness of `Ck` with respect to the class of all formula selection frames. -/
theorem logicCk_subset_formulaClassLogic_formulaSelectionClass :
    logicCk ⊆ formulaClassLogic formulaSelectionClass.{u} :=
  logicCk_subset isSeminormal_formulaClassLogic_formulaSelectionClass

/-! ### Proposition selection frames, models, soundness of `CK`, and consistency of `V` -/

/-- A proposition selection frame `⟨W, π⟩` consisting of a nonempty type of worlds and a
selection function `π : W → Set W → Set W` indexed by worlds and propositions. -/
structure PropSelectionFrame : Type (u + 1) where
  /-- Underlying type of worlds. -/
  World : Type u
  /-- Nonemptiness of the set of worlds. -/
  nonempty_world : Nonempty World
  /-- Selection function indexed by worlds and antecedent propositions. -/
  select : World → Set World → Set World

instance PropSelectionFrame.instNonemptyWorld (F : PropSelectionFrame.{u}) :
    Nonempty F.World :=
  F.nonempty_world

/-- A proposition selection model `⟨W, π, V⟩` over a proposition selection frame `F`. -/
structure PropSelectionModel (F : PropSelectionFrame.{u}) : Type u where
  /-- Valuation assigning a set of worlds to each propositional variable. -/
  val : PropVar → Set F.World

/-- Pointwise satisfaction `⊨^M_w φ` in a proposition selection model `M`. -/
def PropSelectionModel.satisfies {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) : F.World → Fm → Prop
  | w, .var p => w ∈ M.val p
  | _, .bot => False
  | w, .neg φ => ¬ M.satisfies w φ
  | w, .or φ ψ => M.satisfies w φ ∨ M.satisfies w ψ
  | w, .boxright φ ψ =>
      F.select w {x : F.World | M.satisfies x φ} ⊆ {x : F.World | M.satisfies x ψ}

/-- The truth set `[φ]^M = {w ∈ W | ⊨^M_w φ}` in a proposition selection model `M`. -/
def PropSelectionModel.truthSet {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) (φ : Fm) : Set F.World :=
  {w : F.World | M.satisfies w φ}

namespace PropSelectionModel

variable {F : PropSelectionFrame.{u}}

theorem truthSet_def (M : PropSelectionModel F) (φ : Fm) :
    M.truthSet φ = {w : F.World | M.satisfies w φ} := by rfl

@[simp] theorem mem_truthSet_iff {M : PropSelectionModel F} {φ : Fm} {w : F.World} :
    w ∈ M.truthSet φ ↔ M.satisfies w φ := by rfl

section
variable (M : PropSelectionModel F)

@[simp] theorem satisfies_var (w : F.World) (p : PropVar) :
    M.satisfies w (.var p) ↔ w ∈ M.val p := by rfl
@[simp] theorem satisfies_bot (w : F.World) : ¬ M.satisfies w .bot := by exact id
@[simp] theorem satisfies_neg (w : F.World) (φ : Fm) :
    M.satisfies w φ.neg ↔ ¬ M.satisfies w φ := by rfl
@[simp] theorem satisfies_or (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.or ψ) ↔ M.satisfies w φ ∨ M.satisfies w ψ := by rfl
@[simp] theorem satisfies_boxright (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.boxright ψ) ↔ F.select w (M.truthSet φ) ⊆ M.truthSet ψ := by rfl
@[simp] theorem satisfies_top (w : F.World) : M.satisfies w .top := by
  rw [CondFormula.top_def]; simp
@[simp] theorem satisfies_imp (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.imp ψ) ↔ (M.satisfies w φ → M.satisfies w ψ) := by
  by_cases h : M.satisfies w φ <;> simp [CondFormula.imp_def, h]
@[simp] theorem satisfies_and (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.and ψ) ↔ M.satisfies w φ ∧ M.satisfies w ψ := by
  by_cases h₁ : M.satisfies w φ <;> by_cases h₂ : M.satisfies w ψ <;>
    simp [CondFormula.and_def, h₁, h₂]
@[simp] theorem satisfies_iff (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.iff ψ) ↔ (M.satisfies w φ ↔ M.satisfies w ψ) := by
  by_cases h₁ : M.satisfies w φ <;> by_cases h₂ : M.satisfies w ψ <;>
    simp [CondFormula.iff_def, h₁, h₂]
@[simp] theorem satisfies_box (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.box ψ) ↔ F.select w (M.truthSet φ) ⊆ M.truthSet ψ := by
  rw [CondFormula.box_def, satisfies_boxright]
@[simp] theorem satisfies_dia (w : F.World) (φ ψ : Fm) :
    M.satisfies w (φ.dia ψ) ↔ ∃ x ∈ F.select w (M.truthSet φ), M.satisfies x ψ := by
  classical rw [CondFormula.dia_def, satisfies_neg, satisfies_boxright]; simp [Set.subset_def]
@[simp] theorem satisfies_conjList (w : F.World) (l : List Fm) :
    M.satisfies w (CondFormula.conjList l) ↔ ∀ φ ∈ l, M.satisfies w φ := by
  induction l <;> simp [*]
@[simp] theorem satisfies_disjList (w : F.World) (l : List Fm) :
    M.satisfies w (CondFormula.disjList l) ↔ ∃ φ ∈ l, M.satisfies w φ := by
  induction l <;> simp [*]
@[simp] theorem truthSet_var (p : PropVar) : M.truthSet (.var p) = M.val p := by ext w; simp
@[simp] theorem truthSet_bot : M.truthSet .bot = ∅ := by ext w; simp
@[simp] theorem truthSet_neg (φ : Fm) : M.truthSet φ.neg = (M.truthSet φ)ᶜ := by ext w; simp
@[simp] theorem truthSet_or (φ ψ : Fm) :
    M.truthSet (φ.or ψ) = M.truthSet φ ∪ M.truthSet ψ := by ext w; simp
@[simp] theorem truthSet_boxright (φ ψ : Fm) :
    M.truthSet (φ.boxright ψ) = {w : F.World | F.select w (M.truthSet φ) ⊆ M.truthSet ψ} := by
  ext w; simp
@[simp] theorem truthSet_top : M.truthSet .top = Set.univ := by ext w; simp
@[simp] theorem truthSet_imp (φ ψ : Fm) :
    M.truthSet (φ.imp ψ) = (M.truthSet φ)ᶜ ∪ M.truthSet ψ := by
  ext w; by_cases h : M.satisfies w φ <;> simp [h]
@[simp] theorem truthSet_and (φ ψ : Fm) :
    M.truthSet (φ.and ψ) = M.truthSet φ ∩ M.truthSet ψ := by ext w; simp
@[simp] theorem truthSet_iff (φ ψ : Fm) :
    M.truthSet (φ.iff ψ) =
      ((M.truthSet φ)ᶜ ∪ M.truthSet ψ) ∩ ((M.truthSet ψ)ᶜ ∪ M.truthSet φ) := by
  ext w; by_cases h₁ : M.satisfies w φ <;> by_cases h₂ : M.satisfies w ψ <;> simp [h₁, h₂]
@[simp] theorem truthSet_box (φ ψ : Fm) :
    M.truthSet (φ.box ψ) = {w : F.World | F.select w (M.truthSet φ) ⊆ M.truthSet ψ} := by
  ext w; simp
@[simp] theorem truthSet_dia (φ ψ : Fm) :
    M.truthSet (φ.dia ψ) =
      {w : F.World | ∃ x ∈ F.select w (M.truthSet φ), M.satisfies x ψ} := by ext w; simp
@[simp] theorem truthSet_conjList (l : List Fm) :
    M.truthSet (CondFormula.conjList l) = ⋂ φ ∈ l, M.truthSet φ := by ext w; simp
@[simp] theorem truthSet_disjList (l : List Fm) :
    M.truthSet (CondFormula.disjList l) = ⋃ φ ∈ l, M.truthSet φ := by ext w; simp

end
end PropSelectionModel

/-- Every classical tautology holds at every world of every proposition selection model. -/
theorem PropSelectionModel.satisfies_of_isTautology {F : PropSelectionFrame.{u}}
    {M : PropSelectionModel F} (w : F.World) {φ : Fm} (hφ : φ.IsTautology) :
    M.satisfies w φ :=
  holds_of_isTautology (M.satisfies w) (M.satisfies_bot w)
    (M.satisfies_neg w) (M.satisfies_or w) hφ

/-- Substituted proposition selection model `M^σ` assigning `[σ p]^M` to each variable `p`. -/
def PropSelectionModel.substModel {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) (σ : PropVar → Fm) : PropSelectionModel F :=
  ⟨fun p ↦ M.truthSet (σ p)⟩

@[simp] theorem PropSelectionModel.substModel_val {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) (σ : PropVar → Fm) (p : PropVar) :
    (M.substModel σ).val p = M.truthSet (σ p) := by rfl

/-- Truth-set substitution lemma for proposition selection models: `[φ^σ]^M = [φ]^{M^σ}`. -/
theorem PropSelectionModel.truthSet_subst {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) (σ : PropVar → Fm) (φ : Fm) :
    M.truthSet (φ.subst σ) = (M.substModel σ).truthSet φ := by
  induction φ with
  | var p => simp
  | bot => simp
  | neg ψ ih => simp [ih]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | boxright ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Pointwise substitution lemma for proposition selection models: `⊨^M_w φ^σ` iff
`⊨^{M^σ}_w φ`. -/
theorem PropSelectionModel.satisfies_subst {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) (σ : PropVar → Fm) (w : F.World) (φ : Fm) :
    M.satisfies w (φ.subst σ) ↔ (M.substModel σ).satisfies w φ := by
  rw [← mem_truthSet_iff, ← mem_truthSet_iff, truthSet_subst]

@[simp] theorem PropSelectionModel.truthSet_substModel {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) (σ : PropVar → Fm) (φ : Fm) :
    (M.substModel σ).truthSet φ = M.truthSet (φ.subst σ) :=
  (M.truthSet_subst σ φ).symm

@[simp] theorem PropSelectionModel.satisfies_substModel {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) (σ : PropVar → Fm) (w : F.World) (φ : Fm) :
    (M.substModel σ).satisfies w φ ↔ M.satisfies w (φ.subst σ) :=
  (M.satisfies_subst σ w φ).symm

/-- Two proposition selection models over the same frame assign the same truth set to every
closed formula. -/
theorem PropSelectionModel.truthSet_eq_of_isClosed {F : PropSelectionFrame.{u}}
    (M₁ M₂ : PropSelectionModel F) {φ : Fm} (hφ : φ.IsClosed) :
    M₁.truthSet φ = M₂.truthSet φ :=
  closedFormula_ind (P := fun ψ ↦ M₁.truthSet ψ = M₂.truthSet ψ)
    (by simp) (fun _ h ↦ by simp [h]) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) hφ

/-- Two proposition selection models over the same frame agree pointwise on every closed
formula. -/
theorem PropSelectionModel.satisfies_iff_of_isClosed {F : PropSelectionFrame.{u}}
    (M₁ M₂ : PropSelectionModel F) (w : F.World) {φ : Fm} (hφ : φ.IsClosed) :
    M₁.satisfies w φ ↔ M₂.satisfies w φ := by
  rw [← mem_truthSet_iff, ← mem_truthSet_iff, truthSet_eq_of_isClosed M₁ M₂ hφ]

/-- Validity `⊨^M φ` in a proposition selection model `M`. -/
def PropSelectionModel.Validates {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) (φ : Fm) : Prop :=
  ∀ w : F.World, M.satisfies w φ

theorem PropSelectionModel.validates_def {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) (φ : Fm) :
    M.Validates φ = ∀ w : F.World, M.satisfies w φ := by rfl

@[simp] theorem PropSelectionModel.validates_iff {F : PropSelectionFrame.{u}}
    {M : PropSelectionModel F} {φ : Fm} :
    M.Validates φ ↔ ∀ w : F.World, M.satisfies w φ := by rfl

/-- A proposition selection model validates `φ` iff `[φ]^M = W`. -/
theorem PropSelectionModel.validates_iff_truthSet_eq_univ {F : PropSelectionFrame.{u}}
    {M : PropSelectionModel F} {φ : Fm} :
    M.Validates φ ↔ M.truthSet φ = Set.univ := by
  rw [validates_iff, Set.eq_univ_iff_forall]; simp

/-- Validity `⊨^F φ` in a proposition selection frame `F`. -/
def PropSelectionFrame.Validates (F : PropSelectionFrame.{u}) (φ : Fm) : Prop :=
  ∀ M : PropSelectionModel F, M.Validates φ

theorem PropSelectionFrame.validates_def (F : PropSelectionFrame.{u}) (φ : Fm) :
    F.Validates φ = ∀ M : PropSelectionModel F, M.Validates φ := by rfl

@[simp] theorem PropSelectionFrame.validates_iff {F : PropSelectionFrame.{u}} {φ : Fm} :
    F.Validates φ ↔ ∀ M : PropSelectionModel F, M.Validates φ := by rfl

/-- The logic `L(F) = {φ ∈ Fm | ⊨^F φ}` of a proposition selection frame `F`. -/
def PropSelectionFrame.logic (F : PropSelectionFrame.{u}) : Set Fm :=
  {φ : Fm | F.Validates φ}

theorem PropSelectionFrame.logic_def (F : PropSelectionFrame.{u}) :
    F.logic = {φ : Fm | F.Validates φ} := by rfl

@[simp] theorem PropSelectionFrame.mem_logic_iff {F : PropSelectionFrame.{u}} {φ : Fm} :
    φ ∈ F.logic ↔ F.Validates φ := by rfl

/-- Validity of `φ` across a class `C` of proposition selection frames. -/
def propClassValidates (C : Set PropSelectionFrame.{u}) (φ : Fm) : Prop :=
  ∀ F ∈ C, F.Validates φ

theorem propClassValidates_def (C : Set PropSelectionFrame.{u}) (φ : Fm) :
    propClassValidates C φ = ∀ F ∈ C, F.Validates φ := by rfl

@[simp] theorem propClassValidates_iff {C : Set PropSelectionFrame.{u}} {φ : Fm} :
    propClassValidates C φ ↔ ∀ F ∈ C, F.Validates φ := by rfl

/-- The logic `L(C) = ⋂_{F ∈ C} L(F)` of a class `C` of proposition selection frames. -/
def propClassLogic (C : Set PropSelectionFrame.{u}) : Set Fm :=
  ⋂ F ∈ C, F.logic

theorem propClassLogic_def (C : Set PropSelectionFrame.{u}) :
    propClassLogic C = ⋂ F ∈ C, F.logic := by rfl

@[simp] theorem mem_propClassLogic_iff {C : Set PropSelectionFrame.{u}} {φ : Fm} :
    φ ∈ propClassLogic C ↔ propClassValidates C φ := by
  simp [propClassLogic_def]

/-- The class `PS` of all proposition selection frames in universe `u`. -/
def propSelectionClass : Set PropSelectionFrame.{u} :=
  Set.univ

theorem propSelectionClass_def :
    propSelectionClass.{u} = (Set.univ : Set PropSelectionFrame.{u}) := by rfl

@[simp] theorem mem_propSelectionClass_iff {F : PropSelectionFrame.{u}} :
    F ∈ propSelectionClass.{u} := by
  rw [propSelectionClass_def]; exact mem_univ F

/-- Canonical normal neighborhood frame `⟨W, N_π⟩` associated to a proposition selection frame
`⟨W, π⟩`, defined by `X ∈ N_π(w, Z) ↔ π(w, Z) ⊆ X`. -/
@[expose]
def PropSelectionFrame.toNeighborhoodFrame (F : PropSelectionFrame.{u}) :
    CondNeighborhoodFrame.{u} where
  World := F.World
  nonempty_world := F.nonempty_world
  nbhd w Z := {X : Set F.World | F.select w Z ⊆ X}

/-- Membership in `F.toNeighborhoodFrame.nbhd w Z` reduces to `F.select w Z ⊆ X`. -/
theorem PropSelectionFrame.mem_toNeighborhoodFrame_nbhd (F : PropSelectionFrame.{u})
    (w : F.World) (Z X : Set F.World) :
    X ∈ F.toNeighborhoodFrame.nbhd w Z ↔ F.select w Z ⊆ X := by rfl

/-- Every proposition selection frame induces a normal neighborhood frame. -/
theorem PropSelectionFrame.isNormal_toNeighborhoodFrame (F : PropSelectionFrame.{u}) :
    F.toNeighborhoodFrame.IsNormal := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro w X Y Z hXY; exact Set.subset_inter_iff.mp hXY
  · intro w X Y Z hX hY; exact Set.subset_inter hX hY
  · intro w X; exact Set.subset_univ _

private theorem toNeighborhoodModel_truthSet {F : PropSelectionFrame.{u}}
    (M : PropSelectionModel F) (φ : Fm) :
    (⟨M.val⟩ : CondNeighborhoodModel F.toNeighborhoodFrame).truthSet φ = M.truthSet φ := by
  induction φ with
  | var p => rfl
  | bot =>
      rw [CondNeighborhoodModel.truthSet_bot, PropSelectionModel.truthSet_bot]
      rfl
  | neg ψ ih =>
      rw [CondNeighborhoodModel.truthSet_neg, PropSelectionModel.truthSet_neg, ih]
      rfl
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      rw [CondNeighborhoodModel.truthSet_or, PropSelectionModel.truthSet_or, ih₁, ih₂]
      rfl
  | boxright ψ₁ ψ₂ ih₁ ih₂ =>
      ext w
      rw [CondNeighborhoodModel.mem_truthSet_iff, CondNeighborhoodModel.satisfies_boxright,
        ih₁, ih₂]
      exact Iff.rfl

/-- The frame logic of `F.toNeighborhoodFrame` coincides with `F.logic`. -/
@[simp]
theorem PropSelectionFrame.logic_toNeighborhoodFrame (F : PropSelectionFrame.{u}) :
    F.toNeighborhoodFrame.logic = F.logic := by
  ext φ
  constructor
  · intro h M w
    have hsat : w ∈ (⟨M.val⟩ : CondNeighborhoodModel F.toNeighborhoodFrame).truthSet φ :=
      h ⟨M.val⟩ w
    rw [toNeighborhoodModel_truthSet] at hsat
    exact hsat
  · intro h M w
    let M' : PropSelectionModel F := ⟨M.val⟩
    have hsat : w ∈ M'.truthSet φ := h M' w
    rw [← toNeighborhoodModel_truthSet M'] at hsat
    exact hsat

/-- The logic `L(F)` of every proposition selection frame `F` is a normal conditional logic. -/
theorem PropSelectionFrame.isNormal_logic (F : PropSelectionFrame.{u}) :
    IsNormal F.logic := by
  rw [← F.logic_toNeighborhoodFrame]
  exact F.toNeighborhoodFrame.isNormal_logic F.isNormal_toNeighborhoodFrame

/-- The logic `L(F)` of every proposition selection frame `F` is consistent. -/
theorem PropSelectionFrame.isConsistentLogic_logic (F : PropSelectionFrame.{u}) :
    IsConsistentLogic F.logic := by
  rw [← F.logic_toNeighborhoodFrame]
  exact F.toNeighborhoodFrame.isConsistentLogic_logic

/-- Soundness of `CK` for individual proposition selection frames: `CK ⊆ L(F)`. -/
theorem PropSelectionFrame.logicCK_subset_logic (F : PropSelectionFrame.{u}) :
    logicCK ⊆ F.logic :=
  logicCK_subset F.isNormal_logic

/-- The logic `L(PS)` of the class of all proposition selection frames is a normal conditional
logic. -/
theorem isNormal_propClassLogic_propSelectionClass :
    IsNormal (propClassLogic propSelectionClass.{u}) := by
  rw [isNormal_iff, isRegular_iff, isSemiregular_iff, isCondLogic_iff, closedRCEC_iff,
    closedRCEA_iff]
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro φ hφ
    rw [mem_propClassLogic_iff, propClassValidates_iff]
    intro F _; exact F.isNormal_logic.isCondLogic.tautology hφ
  · intro φ ψ hφ himp
    rw [mem_propClassLogic_iff, propClassValidates_iff] at hφ himp ⊢
    intro F hF; exact F.isNormal_logic.isCondLogic.mp (hφ F hF) (himp F hF)
  · intro φ σ hφ
    rw [mem_propClassLogic_iff, propClassValidates_iff] at hφ ⊢
    intro F hF; exact F.isNormal_logic.isCondLogic.subst σ (hφ F hF)
  · intro φ ψ θ
    rw [mem_propClassLogic_iff, propClassValidates_iff]
    intro F _; exact F.isNormal_logic.isSemiregular.cm φ ψ θ
  · intro φ ψ θ
    rw [mem_propClassLogic_iff, propClassValidates_iff]
    intro F _; exact F.isNormal_logic.isSemiregular.cc φ ψ θ
  · intro φ ψ θ hiff
    rw [mem_propClassLogic_iff, propClassValidates_iff] at hiff ⊢
    intro F hF; exact F.isNormal_logic.isSemiregular.rcec θ (hiff F hF)
  · intro φ ψ θ hiff
    rw [mem_propClassLogic_iff, propClassValidates_iff] at hiff ⊢
    intro F hF; exact F.isNormal_logic.isRegular.rcea θ (hiff F hF)
  · intro φ
    rw [mem_propClassLogic_iff, propClassValidates_iff]
    intro F _; exact F.isNormal_logic.cn φ

/-- Soundness of `CK` with respect to the class `PS` of all proposition selection frames. -/
theorem logicCK_subset_propClassLogic_propSelectionClass :
    logicCK ⊆ propClassLogic propSelectionClass.{u} :=
  logicCK_subset isNormal_propClassLogic_propSelectionClass

private def emptyPropSelectionFrame : PropSelectionFrame.{0} where
  World := PUnit
  nonempty_world := ⟨PUnit.unit⟩
  select _ _ := ∅

private theorem emptyPropSelectionFrame_boxright
    (M : PropSelectionModel emptyPropSelectionFrame)
    (w : emptyPropSelectionFrame.World) (α β : Fm) :
    M.satisfies w (α.boxright β) := by
  rw [PropSelectionModel.satisfies_boxright]
  exact Set.empty_subset _

private theorem isVariablyStrict_emptyPropSelectionFrame :
    IsVariablyStrict emptyPropSelectionFrame.logic := by
  rw [isVariablyStrict_iff]
  refine ⟨emptyPropSelectionFrame.isNormal_logic, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ M w
    rw [axiomID_def]
    exact emptyPropSelectionFrame_boxright M w φ φ
  · intro φ ψ M w
    rw [axiomMOD_def, PropSelectionModel.satisfies_imp]
    intro _
    exact emptyPropSelectionFrame_boxright M w φ ψ
  · intro φ ψ θ M w
    rw [axiomSE_def, PropSelectionModel.satisfies_imp]
    intro _
    exact emptyPropSelectionFrame_boxright M w φ (ψ.imp θ)
  · intro φ ψ θ M w
    rw [axiomSI_def, PropSelectionModel.satisfies_imp]
    intro _
    rw [PropSelectionModel.satisfies_imp]
    intro _
    exact emptyPropSelectionFrame_boxright M w (φ.and ψ) θ
  · intro φ ψ θ M w
    rw [axiomRM_def, PropSelectionModel.satisfies_imp]
    intro _
    exact emptyPropSelectionFrame_boxright M w (φ.and ψ) θ

/-- Lewis's variably strict conditional logic `V` is consistent. -/
theorem isConsistentLogic_logicV : IsConsistentLogic logicV := by
  rw [isConsistentLogic_iff]
  intro hbot
  exact isConsistentLogic_iff.mp emptyPropSelectionFrame.isConsistentLogic_logic
    (logicV_subset isVariablyStrict_emptyPropSelectionFrame hbot)

/-- The minimal normal conditional logic `CK` is consistent. -/
theorem isConsistentLogic_logicCK : IsConsistentLogic logicCK := by
  rw [isConsistentLogic_iff]
  intro hbot
  exact isConsistentLogic_iff.mp isConsistentLogic_logicV
    (logicCK_subset isNormal_logicV hbot)

/-- The minimal regular conditional logic `CR` is consistent. -/
theorem isConsistentLogic_logicCR : IsConsistentLogic logicCR := by
  rw [isConsistentLogic_iff]
  intro hbot
  exact isConsistentLogic_iff.mp isConsistentLogic_logicCK
    (logicCR_subset isRegular_logicCK hbot)

/-- The minimal seminormal conditional logic `Ck` is consistent. -/
theorem isConsistentLogic_logicCk : IsConsistentLogic logicCk := by
  rw [isConsistentLogic_iff]
  intro hbot
  exact isConsistentLogic_iff.mp isConsistentLogic_logicCK
    (logicCk_subset isSeminormal_logicCK hbot)

/-- The minimal semiregular conditional logic `Cr` is consistent. -/
theorem isConsistentLogic_logicCr : IsConsistentLogic logicCr := by
  rw [isConsistentLogic_iff]
  intro hbot
  exact isConsistentLogic_iff.mp isConsistentLogic_logicCk
    (logicCr_subset isSemiregular_logicCk hbot)

end Papers.arxiv_2607_21320
