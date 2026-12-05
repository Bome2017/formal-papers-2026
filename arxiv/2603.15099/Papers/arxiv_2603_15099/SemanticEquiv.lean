module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Laštovička, "Completeness of Relational
   Algebra via Cylindric Algebra", arXiv:2603.15099 (v1), https://arxiv.org/abs/2603.15099.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2603_15099.SyntaxSemantics
import all Papers.arxiv_2603_15099.SyntaxSemantics

/-!
# Semantic Equivalence, Normalized Formulas, and Domain Independence

Formalizes Section 4 (`\label{sec:sem_eq}`) of Jan Laštovička, *Completeness of Relational
Algebra via Cylindric Algebra* (`arXiv:2603.15099v1`), under standard Lean axioms: semantic
equivalence (`Formula.SemEquiv`, `RelExpr.SemEquiv`, `RelExpr.SemEquivFormula`), expression-to-
formula translation (`RelExpr.toFormula`), normalized formulas (`Formula.IsNormalized`) and
`normToRelExpr` (`expr(φ)`), two-stage fresh-variable renaming (`Formula.relSubstFresh`,
`DBScheme.renameAtom`), domain independence (`Formula.IsDomainIndependent`), and active-domain
completeness (`Formula.exists_semEquivFormula_of_isDomainIndependent`).
-/

public section

namespace Papers.arxiv_2603_15099

private theorem erase_union_pair_eq {X : Type*} [DecidableEq X] (S : Finset X) (x y : X)
    (hyx : y ≠ x) : (S ∪ {x, y}).erase x = S.erase x ∪ {y} := by
  ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hzx, h⟩ ↦ h.elim (fun hzS ↦ Or.inl ⟨hzx, hzS⟩)
      (fun h' ↦ h'.elim (fun hzx' ↦ (hzx hzx').elim) Or.inr),
    fun h ↦ h.elim (fun ⟨hzx, hzS⟩ ↦ ⟨hzx, Or.inl hzS⟩)
      (fun hzy ↦ ⟨hzy ▸ hyx, Or.inr (Or.inr hzy)⟩)⟩

private theorem sdiff_erase_singleton {X : Type*} [DecidableEq X] {S : Finset X} {x : X}
    (hx : x ∈ S) : S \ S.erase x = {x} := by
  ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  exact ⟨fun ⟨hz, hne⟩ ↦ Classical.byContradiction fun hzx ↦ hne ⟨hzx, hz⟩,
    fun hzx ↦ ⟨hzx ▸ hx, fun h ↦ h.1 hzx⟩⟩

/-! ### Semantic equivalence of formulas and relational expressions -/

namespace Formula
variable {R : Type*} {δ : R → ℕ} {X : Type*}

/-- Two formulas `φ₁` and `φ₂` are semantically equivalent if `‖φ₁‖_M = ‖φ₂‖_M` in every
finite-domain database `M`. -/
def SemEquiv (φ₁ φ₂ : Formula R δ X) : Prop :=
  ∀ (U : Type) (db : Database R δ U),
    Formula.eval db.toStructure φ₁ = Formula.eval db.toStructure φ₂

@[simp] theorem semEquiv_iff {φ₁ φ₂ : Formula R δ X} :
    SemEquiv φ₁ φ₂ ↔ ∀ (U : Type) (db : Database R δ U),
      Formula.eval db.toStructure φ₁ = Formula.eval db.toStructure φ₂ := by rfl

/-- Reflexivity of formula semantic equivalence. -/
@[refl] theorem SemEquiv.refl (φ : Formula R δ X) : SemEquiv φ φ := fun _ _ ↦ rfl

/-- Symmetry of formula semantic equivalence. -/
@[symm] theorem SemEquiv.symm {φ₁ φ₂ : Formula R δ X} (h : SemEquiv φ₁ φ₂) : SemEquiv φ₂ φ₁ :=
  fun U db ↦ (h U db).symm

/-- Transitivity of formula semantic equivalence. -/
theorem SemEquiv.trans {φ₁ φ₂ φ₃ : Formula R δ X}
    (h₁₂ : SemEquiv φ₁ φ₂) (h₂₃ : SemEquiv φ₂ φ₃) : SemEquiv φ₁ φ₃ :=
  fun U db ↦ (h₁₂ U db).trans (h₂₃ U db)

end Formula

namespace RelExpr
section SemEquivDefs
variable {R : Type*} {δ : R → ℕ} {X : Type*} [DecidableEq X] {sch : DBScheme R δ X}

/-- Two relational expressions `E₁` and `E₂` are semantically equivalent if they share the same
scheme and evaluate to identical relations in every finite-domain database. -/
def SemEquiv (E₁ E₂ : RelExpr sch) : Prop :=
  ∃ h : E₁.scheme = E₂.scheme, ∀ (U : Type) (db : Database R δ U),
    db.liftRel (RelExpr.eval db.toStructure E₁) = h ▸ db.liftRel (RelExpr.eval db.toStructure E₂)

@[simp] theorem semEquiv_iff {E₁ E₂ : RelExpr sch} :
    SemEquiv E₁ E₂ ↔ ∃ h : E₁.scheme = E₂.scheme, ∀ (U : Type) (db : Database R δ U),
      db.liftRel (RelExpr.eval db.toStructure E₁) =
        h ▸ db.liftRel (RelExpr.eval db.toStructure E₂) := by rfl

/-- Semantically equivalent relational expressions have identical schemes. -/
theorem SemEquiv.scheme_eq {E₁ E₂ : RelExpr sch} (h : SemEquiv E₁ E₂) : E₁.scheme = E₂.scheme :=
  h.1

omit [DecidableEq X] in
private theorem eq_rec_symm_set {U : Type*} {S₁ S₂ : Finset X} (h : S₁ = S₂)
    {A : Set (S₁ → U)} {B : Set (S₂ → U)} (hab : A = h ▸ B) : B = h.symm ▸ A := by
  cases h; exact hab.symm

omit [DecidableEq X] in
private theorem eq_rec_trans_set {U : Type*} {S₁ S₂ S₃ : Finset X} (h₁₂ : S₁ = S₂) (h₂₃ : S₂ = S₃)
    {A : Set (S₁ → U)} {B : Set (S₂ → U)} {C : Set (S₃ → U)}
    (h₁ : A = h₁₂ ▸ B) (h₂ : B = h₂₃ ▸ C) : A = h₁₂.trans h₂₃ ▸ C := by
  cases h₁₂; cases h₂₃; exact h₁.trans h₂

/-- Reflexivity of relational expression semantic equivalence. -/
@[refl] theorem SemEquiv.refl (E : RelExpr sch) : SemEquiv E E := ⟨rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of relational expression semantic equivalence. -/
@[symm] theorem SemEquiv.symm {E₁ E₂ : RelExpr sch} (h : SemEquiv E₁ E₂) : SemEquiv E₂ E₁ :=
  let ⟨hsch, heq⟩ := h; ⟨hsch.symm, fun U db ↦ eq_rec_symm_set hsch (heq U db)⟩

/-- Transitivity of relational expression semantic equivalence. -/
theorem SemEquiv.trans {E₁ E₂ E₃ : RelExpr sch}
    (h₁₂ : SemEquiv E₁ E₂) (h₂₃ : SemEquiv E₂ E₃) : SemEquiv E₁ E₃ :=
  let ⟨h₁, heq₁⟩ := h₁₂; let ⟨h₂, heq₂⟩ := h₂₃
  ⟨h₁.trans h₂, fun U db ↦ eq_rec_trans_set h₁ h₂ (heq₁ U db) (heq₂ U db)⟩

/-- A relational expression `E` is semantically equivalent to a formula `φ` if
`ε(‖E‖_M) = ‖φ‖_M` for every finite-domain database `M`. -/
def SemEquivFormula (E : RelExpr sch) (φ : Formula R δ X) : Prop :=
  ∀ (U : Type) (db : Database R δ U),
    imliEmbed (RelExpr.eval db.toStructure E) = Formula.eval db.toStructure φ

@[simp] theorem semEquivFormula_iff {E : RelExpr sch} {φ : Formula R δ X} :
    SemEquivFormula E φ ↔ ∀ (U : Type) (db : Database R δ U),
      imliEmbed (RelExpr.eval db.toStructure E) = Formula.eval db.toStructure φ := by rfl

end SemEquivDefs

section ImliEvalHelpers
variable {R : Type*} {δ : R → ℕ} {X M : Type*} [DecidableEq X] {sch : DBScheme R δ X}
omit [DecidableEq X] in
private theorem imliEmbed_subst {S₁ S₂ : Finset X} (h : S₁ = S₂) (T : Set (S₂ → M)) :
    imliEmbed (h ▸ T : Set (S₁ → M)) = imliEmbed T := by cases h; rfl
private theorem imliEmbed_eval_union (st : DBStructure R δ M) {E₁ E₂ : RelExpr sch}
    (h : E₁.scheme = E₂.scheme) :
    imliEmbed (RelExpr.eval st (.union E₁ E₂)) =
      imliEmbed (RelExpr.eval st E₁) ∪ imliEmbed (RelExpr.eval st E₂) := by
  dsimp only [RelExpr.scheme_union]
  rw [RelExpr.eval_union_of_eq st h, imliEmbed_union, imliEmbed_subst h]
private theorem imliEmbed_eval_diff (st : DBStructure R δ M) {E₁ E₂ : RelExpr sch}
    (h : E₁.scheme = E₂.scheme) :
    imliEmbed (RelExpr.eval st (.diff E₁ E₂)) =
      imliEmbed (RelExpr.eval st E₁) ∩ (imliEmbed (RelExpr.eval st E₂))ᶜ := by
  dsimp only [RelExpr.scheme_diff]
  rw [RelExpr.eval_diff_of_eq st h, imliEmbed_sdiff, imliEmbed_subst h]
private theorem imliEmbed_eval_join (st : DBStructure R δ M) (E₁ E₂ : RelExpr sch) :
    imliEmbed (RelExpr.eval st (.join E₁ E₂)) =
      imliEmbed (RelExpr.eval st E₁) ∩ imliEmbed (RelExpr.eval st E₂) := by
  dsimp only [RelExpr.scheme_join]; rw [RelExpr.eval_join, imliEmbed_relJoin]
private theorem imliEmbed_eval_selectEq (st : DBStructure R δ M) {x₁ x₂ : X} {E : RelExpr sch}
    (hx₁ : x₁ ∈ E.scheme) (hx₂ : x₂ ∈ E.scheme) :
    imliEmbed (RelExpr.eval st (.selectEq x₁ x₂ E)) =
      imliEmbed (RelExpr.eval st E) ∩ diagSet x₁ x₂ := by
  dsimp only [RelExpr.scheme_selectEq]
  rw [RelExpr.eval_selectEq_of_mem st hx₁ hx₂, imliEmbed_relSelectEq]
private theorem imliEmbed_eval_rename (st : DBStructure R δ M) {x y : X} {E : RelExpr sch}
    (hx : x ∈ E.scheme) (hy : y ∉ E.scheme) :
    imliEmbed (RelExpr.eval st (.rename x y E)) =
      cylOp x (imliEmbed (RelExpr.eval st E) ∩ diagSet x y) := by
  dsimp only [RelExpr.scheme_rename]; rw [RelExpr.eval_rename_of_mem st hx hy, imliEmbed_relRename]
end ImliEvalHelpers

private theorem imliEmbed_eval_proj {R : Type*} {δ : R → ℕ} {X M : Type*} [LinearOrder X]
    {sch : DBScheme R δ X} (st : DBStructure R δ M) {S' : Finset X} {E : RelExpr sch}
    (h : S' ⊆ E.scheme) :
    imliEmbed (RelExpr.eval st (.proj S' E)) =
      cylOpSet (E.scheme \ S') (imliEmbed (RelExpr.eval st E)) := by
  dsimp only [RelExpr.scheme_proj]; rw [RelExpr.eval_proj_of_subset st h, imliEmbed_relProj h]

/-! ### Translation from relational expressions to first-order formulas -/

section ToFormula
variable {R : Type*} {δ : R → ℕ} {X M : Type*} [LinearOrder X] {sch : DBScheme R δ X}

/-- Canonical first-order formula corresponding to a relational expression `E`. -/
def toFormula : RelExpr sch → Formula R δ X
  | dee => .verum
  | rel r => .rel r (sch.vars r)
  | union E₁ E₂ => .or E₁.toFormula E₂.toFormula
  | diff E₁ E₂ => .and E₁.toFormula (.not E₂.toFormula)
  | join E₁ E₂ => .and E₁.toFormula E₂.toFormula
  | proj S' E => Formula.existsSet (E.scheme \ S') E.toFormula
  | selectEq x₁ x₂ E => .and E.toFormula (.eq x₁ x₂)
  | rename x y E => Formula.substVar E.toFormula x y

@[simp] theorem toFormula_dee : (dee : RelExpr sch).toFormula = .verum := by rfl
@[simp] theorem toFormula_rel (r : R) :
    (rel (sch := sch) r).toFormula = .rel r (sch.vars r) := by rfl
@[simp] theorem toFormula_union (E₁ E₂ : RelExpr sch) :
    (union E₁ E₂).toFormula = .or E₁.toFormula E₂.toFormula := by rfl
@[simp] theorem toFormula_diff (E₁ E₂ : RelExpr sch) :
    (diff E₁ E₂).toFormula = .and E₁.toFormula (.not E₂.toFormula) := by rfl
@[simp] theorem toFormula_join (E₁ E₂ : RelExpr sch) :
    (join E₁ E₂).toFormula = .and E₁.toFormula E₂.toFormula := by rfl
@[simp] theorem toFormula_proj (S' : Finset X) (E : RelExpr sch) :
    (proj S' E).toFormula = Formula.existsSet (E.scheme \ S') E.toFormula := by rfl
@[simp] theorem toFormula_selectEq (x₁ x₂ : X) (E : RelExpr sch) :
    (selectEq x₁ x₂ E).toFormula = .and E.toFormula (.eq x₁ x₂) := by rfl
@[simp] theorem toFormula_rename (x y : X) (E : RelExpr sch) :
    (rename x y E).toFormula = Formula.substVar E.toFormula x y := by rfl

/-- For a well-formed relational expression `E`, `FV(E.toFormula) = E.scheme`. -/
theorem fv_toFormula {E : RelExpr sch} (hE : E.IsWellFormed) : E.toFormula.fv = E.scheme := by
  induction E with
  | dee | rel _ => simp
  | union E₁ E₂ ih₁ ih₂ =>
    rcases isWellFormed_union_iff.mp hE with ⟨h₁, h₂, hsch⟩; simp [ih₁ h₁, ih₂ h₂, hsch]
  | diff E₁ E₂ ih₁ ih₂ =>
    rcases isWellFormed_diff_iff.mp hE with ⟨h₁, h₂, hsch⟩; simp [ih₁ h₁, ih₂ h₂, hsch]
  | join E₁ E₂ ih₁ ih₂ =>
    rcases isWellFormed_join_iff.mp hE with ⟨h₁, h₂⟩; simp [ih₁ h₁, ih₂ h₂]
  | proj S' E ih =>
    rcases isWellFormed_proj_iff.mp hE with ⟨h₁, hsub⟩
    simp [ih h₁, Finset.sdiff_sdiff_eq_self hsub]
  | selectEq x₁ x₂ E ih =>
    rcases isWellFormed_selectEq_iff.mp hE with ⟨h₁, hx₁, hx₂⟩
    ext z; simp only [toFormula_selectEq, Formula.fv_and, ih h₁, Formula.fv_eq, scheme_selectEq,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim (· ▸ hx₁) (· ▸ hx₂), Or.inl⟩
  | rename x y E ih =>
    rcases isWellFormed_rename_iff.mp hE with ⟨h₁, hx, hy⟩
    rw [toFormula_rename, Formula.fv_substVar, ih h₁, scheme_rename,
      erase_union_pair_eq _ x y (fun h ↦ hy (h ▸ hx))]

/-- Valuation semantics of `E.toFormula` agrees with `ε(‖E‖_M)` for well-formed `E`. -/
theorem eval_toFormula (st : DBStructure R δ M) {E : RelExpr sch} (hE : E.IsWellFormed) :
    Formula.eval st E.toFormula = imliEmbed (RelExpr.eval st E) := by
  induction E with
  | dee => ext v; simp
  | rel r => exact (imliEmbed_eval_rel st r).symm
  | union E₁ E₂ ih₁ ih₂ =>
    rcases isWellFormed_union_iff.mp hE with ⟨h₁, h₂, hsch⟩
    rw [toFormula_union, Formula.eval_or, ih₁ h₁, ih₂ h₂, imliEmbed_eval_union st hsch]
  | diff E₁ E₂ ih₁ ih₂ =>
    rcases isWellFormed_diff_iff.mp hE with ⟨h₁, h₂, hsch⟩
    rw [toFormula_diff, Formula.eval_and, Formula.eval_not, ih₁ h₁, ih₂ h₂,
      imliEmbed_eval_diff st hsch]
  | join E₁ E₂ ih₁ ih₂ =>
    rcases isWellFormed_join_iff.mp hE with ⟨h₁, h₂⟩
    rw [toFormula_join, Formula.eval_and, ih₁ h₁, ih₂ h₂, imliEmbed_eval_join]
  | proj S' E ih =>
    rcases isWellFormed_proj_iff.mp hE with ⟨h₁, hsub⟩
    rw [toFormula_proj, Formula.eval_existsSet, ih h₁, imliEmbed_eval_proj st hsub]
  | selectEq x₁ x₂ E ih =>
    rcases isWellFormed_selectEq_iff.mp hE with ⟨h₁, hx₁, hx₂⟩
    rw [toFormula_selectEq, Formula.eval_and, Formula.eval_eq, ih h₁,
      imliEmbed_eval_selectEq st hx₁ hx₂]
  | rename x y E ih =>
    rcases isWellFormed_rename_iff.mp hE with ⟨h₁, hx, hy⟩
    rw [toFormula_rename, Formula.eval_substVar, ih h₁, imliEmbed_eval_rename st hx hy]

/-- Every well-formed relational expression `E` is semantically equivalent to `E.toFormula`. -/
theorem semEquivFormula_toFormula {E : RelExpr sch} (hE : E.IsWellFormed) :
    E.SemEquivFormula E.toFormula := fun _ db ↦ (eval_toFormula db.toStructure hE).symm

/-- Every well-formed relational expression is semantically equivalent to a formula with matching
free variables. -/
theorem exists_semEquivFormula {E : RelExpr sch} (hE : E.IsWellFormed) :
    ∃ φ : Formula R δ X, φ.fv = E.scheme ∧ E.SemEquivFormula φ :=
  ⟨E.toFormula, fv_toFormula hE, semEquivFormula_toFormula hE⟩

end ToFormula
end RelExpr

/-! ### Normalized formulas and translation to relational expressions -/

namespace Formula
variable {R : Type*} {δ : R → ℕ} {X : Type*}

/-- Inductive predicate characterizing normalized first-order formulas relative to `sch`. -/
inductive IsNormalized [DecidableEq X] (sch : DBScheme R δ X) : Formula R δ X → Prop where
  /-- Tautology `1` is normalized. -/
  | verum : IsNormalized sch .verum
  /-- Scheme relation atoms `r(x₁, …, xₙ) ∈ F` are normalized. -/
  | rel (r : R) : IsNormalized sch (.rel r (sch.vars r))
  /-- Equality restriction `φ ∧ (x ≈ y)` is normalized when `φ` is normalized and `x ∈ FV(φ)`. -/
  | and_eq {φ : Formula R δ X} {x y : X} :
      IsNormalized sch φ → x ∈ φ.fv → IsNormalized sch (.and φ (.eq x y))
  /-- Difference `φ ∧ ¬ψ` is normalized when `φ, ψ` are normalized with `FV(φ) = FV(ψ)`. -/
  | and_not {φ ψ : Formula R δ X} :
      IsNormalized sch φ → IsNormalized sch ψ → φ.fv = ψ.fv → IsNormalized sch (.and φ (.not ψ))
  /-- Disjunction `φ ∨ ψ` is normalized when `φ, ψ` are normalized with `FV(φ) = FV(ψ)`. -/
  | or {φ ψ : Formula R δ X} :
      IsNormalized sch φ → IsNormalized sch ψ → φ.fv = ψ.fv → IsNormalized sch (.or φ ψ)
  /-- Conjunction `φ ∧ ψ` of normalized formulas is normalized. -/
  | and {φ ψ : Formula R δ X} :
      IsNormalized sch φ → IsNormalized sch ψ → IsNormalized sch (.and φ ψ)
  /-- Existential quantification `(∃x)φ` of a normalized formula is normalized. -/
  | exists_ (x : X) {φ : Formula R δ X} :
      IsNormalized sch φ → IsNormalized sch (.exists_ x φ)

/-- Bare equality atoms `x ≈ y` are never normalized. -/
theorem not_isNormalized_eq [DecidableEq X] {sch : DBScheme R δ X} {x y : X} :
    ¬ Formula.IsNormalized sch (.eq x y) := by rintro ⟨⟩

/-- Bare negated formulas `¬φ` are never normalized. -/
theorem not_isNormalized_not [DecidableEq X] {sch : DBScheme R δ X} {φ : Formula R δ X} :
    ¬ Formula.IsNormalized sch (.not φ) := by rintro ⟨⟩

end Formula

/-- Translation `expr(φ)` mapping a normalized formula `φ` to a semantically equivalent
relational expression over `sch`, guarding the renaming shortcut on `(∃x)(φ₁ ∧ (x ≈ y))` by
`x ∈ FV(φ₁)`, `y ∉ FV(φ₁)`, and normalization of `φ₁` so that `ρ_{y ← x}` is well-formed. -/
noncomputable def normToRelExpr {R : Type*} {δ : R → ℕ} {X : Type*} [DecidableEq X]
    (sch : DBScheme R δ X) : Formula R δ X → RelExpr sch
  | .verum => .dee
  | .rel r _ => .rel r
  | .and φ₁ (.eq x y) =>
    let E₁ := normToRelExpr sch φ₁
    if y ∈ φ₁.fv then .selectEq x y E₁
    else .selectEq x y (.join E₁ (.rename x y (.proj {x} E₁)))
  | .and φ₁ (.not φ₂) => .diff (normToRelExpr sch φ₁) (normToRelExpr sch φ₂)
  | .or φ₁ φ₂ => .union (normToRelExpr sch φ₁) (normToRelExpr sch φ₂)
  | .and φ₁ φ₂ => .join (normToRelExpr sch φ₁) (normToRelExpr sch φ₂)
  | .exists_ x (.and φ₁ (.eq x' y)) =>
    let d : Decidable (x' = x ∧ x ∈ φ₁.fv ∧ y ∉ φ₁.fv ∧ Formula.IsNormalized sch φ₁) :=
      Classical.propDecidable _
    @ite _ (x' = x ∧ x ∈ φ₁.fv ∧ y ∉ φ₁.fv ∧ Formula.IsNormalized sch φ₁) d
      (.rename x y (normToRelExpr sch φ₁))
      (.proj ((Formula.and φ₁ (.eq x' y)).fv.erase x) (normToRelExpr sch (.and φ₁ (.eq x' y))))
  | .exists_ x φ₁ => .proj (φ₁.fv.erase x) (normToRelExpr sch φ₁)
  | .eq _ _ | .not _ => .dee

section NormToRelExprProps
variable {R : Type*} {δ : R → ℕ} {X M : Type*} [DecidableEq X] {sch : DBScheme R δ X}

private theorem normToRelExpr_and_of_isNormalized {φ₁ φ₂ : Formula R δ X}
    (h₂ : Formula.IsNormalized sch φ₂) :
    normToRelExpr sch (.and φ₁ φ₂) = .join (normToRelExpr sch φ₁) (normToRelExpr sch φ₂) := by
  cases h₂ <;> rfl
private theorem normToRelExpr_and_eq_pos {φ₁ : Formula R δ X} {x y : X} (hy : y ∈ φ₁.fv) :
    normToRelExpr sch (.and φ₁ (.eq x y)) = .selectEq x y (normToRelExpr sch φ₁) :=
  ite_eq_left_iff.mpr fun h ↦ (h hy).elim
private theorem normToRelExpr_and_eq_neg {φ₁ : Formula R δ X} {x y : X} (hy : y ∉ φ₁.fv) :
    normToRelExpr sch (.and φ₁ (.eq x y)) =
      .selectEq x y (.join (normToRelExpr sch φ₁)
        (.rename x y (.proj {x} (normToRelExpr sch φ₁)))) :=
  ite_eq_right_iff.mpr fun h ↦ (hy h).elim

private theorem normToRelExpr_exists_cases (sch : DBScheme R δ X) (x : X) (ψ : Formula R δ X) :
    (∃ φ₁ y, ψ = .and φ₁ (.eq x y) ∧ x ∈ φ₁.fv ∧ y ∉ φ₁.fv ∧ Formula.IsNormalized sch φ₁ ∧
      normToRelExpr sch (.exists_ x ψ) = .rename x y (normToRelExpr sch φ₁)) ∨
    normToRelExpr sch (.exists_ x ψ) = .proj (ψ.fv.erase x) (normToRelExpr sch ψ) := by
  match ψ with
  | .verum | .rel _ _ | .eq _ _ | .not _ | .or _ _ | .exists_ _ _ => exact Or.inr rfl
  | .and _ .verum | .and _ (.rel _ _) | .and _ (.not _)
  | .and _ (.and _ _) | .and _ (.or _ _) | .and _ (.exists_ _ _) => exact Or.inr rfl
  | .and φ₁ (.eq x' y) =>
    by_cases hcond : x' = x ∧ x ∈ φ₁.fv ∧ y ∉ φ₁.fv ∧ Formula.IsNormalized sch φ₁
    · rcases hcond with ⟨hx', hx, hy, hφ₁⟩; cases hx'
      exact Or.inl ⟨φ₁, y, rfl, hx, hy, hφ₁,
        @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
          fun h ↦ (h ⟨rfl, hx, hy, hφ₁⟩).elim⟩
    · exact Or.inr <| @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
        fun h ↦ (hcond h).elim

private theorem normToRelExpr_wf_scheme_aux :
    ∀ (n : ℕ) (φ : Formula R δ X), sizeOf φ ≤ n → Formula.IsNormalized sch φ →
      (normToRelExpr sch φ).IsWellFormed ∧ (normToRelExpr sch φ).scheme = φ.fv
  | 0, φ, hn, _ => by cases φ <;> simp at hn
  | n + 1, φ, hn, h => by
    cases h with
    | verum => exact ⟨RelExpr.isWellFormed_dee, by simp [normToRelExpr]⟩
    | rel r => exact ⟨RelExpr.isWellFormed_rel r, by simp [normToRelExpr]⟩
    | @and_eq φ₁ x y h₁ hx =>
      rcases normToRelExpr_wf_scheme_aux n φ₁ (by simp at hn; omega) h₁ with ⟨hwf₁, hsch₁⟩
      by_cases hy : y ∈ φ₁.fv
      · rw [normToRelExpr_and_eq_pos hy]
        refine ⟨RelExpr.isWellFormed_selectEq_iff.mpr ⟨hwf₁, hsch₁ ▸ hx, hsch₁ ▸ hy⟩, ?_⟩
        ext z; simp only [RelExpr.scheme_selectEq, hsch₁, Formula.fv_and, Formula.fv_eq,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨Or.inl, fun hz ↦ hz.elim id fun h' ↦ h'.elim (· ▸ hx) (· ▸ hy)⟩
      · rw [normToRelExpr_and_eq_neg hy]
        have hyx : y ≠ x := fun hxy ↦ hy (hxy ▸ hx)
        have hwf_p := RelExpr.isWellFormed_proj_iff.mpr
          ⟨hwf₁, (by simpa [hsch₁] using hx : ({x} : Finset X) ⊆ _)⟩
        have hwf_r := RelExpr.isWellFormed_rename_iff.mpr
          ⟨hwf_p, (by simp : x ∈ _), (by simp [hyx] : y ∉ _)⟩
        refine ⟨RelExpr.isWellFormed_selectEq_iff.mpr
          ⟨RelExpr.isWellFormed_join_iff.mpr ⟨hwf₁, hwf_r⟩, by simp [hsch₁, hx], by simp⟩, ?_⟩
        ext z; simp only [RelExpr.scheme_selectEq, RelExpr.scheme_join, RelExpr.scheme_rename,
          RelExpr.scheme_proj, hsch₁, Formula.fv_and, Formula.fv_eq, Finset.mem_union,
          Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hz ↦ hz.elim Or.inl fun h' ↦ h'.elim (fun h'' ↦ (h''.1 h''.2).elim)
            (Or.inr ∘ Or.inr),
          fun hz ↦ hz.elim Or.inl fun h' ↦ h'.elim (fun hzx ↦ Or.inl (hzx ▸ hx))
            (Or.inr ∘ Or.inr)⟩
    | @and_not φ₁ φ₂ h₁ h₂ hfv =>
      rcases normToRelExpr_wf_scheme_aux n φ₁ (by simp at hn; omega) h₁ with ⟨hwf₁, hsch₁⟩
      rcases normToRelExpr_wf_scheme_aux n φ₂ (by simp at hn; omega) h₂ with ⟨hwf₂, hsch₂⟩
      exact ⟨RelExpr.isWellFormed_diff_iff.mpr ⟨hwf₁, hwf₂, by rw [hsch₁, hsch₂, hfv]⟩,
        by simp [normToRelExpr, hsch₁, hfv]⟩
    | @or φ₁ φ₂ h₁ h₂ hfv =>
      rcases normToRelExpr_wf_scheme_aux n φ₁ (by simp at hn; omega) h₁ with ⟨hwf₁, hsch₁⟩
      rcases normToRelExpr_wf_scheme_aux n φ₂ (by simp at hn; omega) h₂ with ⟨hwf₂, hsch₂⟩
      exact ⟨RelExpr.isWellFormed_union_iff.mpr ⟨hwf₁, hwf₂, by rw [hsch₁, hsch₂, hfv]⟩,
        by simp [normToRelExpr, hsch₁, hfv]⟩
    | @and φ₁ φ₂ h₁ h₂ =>
      rcases normToRelExpr_wf_scheme_aux n φ₁ (by simp at hn; omega) h₁ with ⟨hwf₁, hsch₁⟩
      rcases normToRelExpr_wf_scheme_aux n φ₂ (by simp at hn; omega) h₂ with ⟨hwf₂, hsch₂⟩
      rw [normToRelExpr_and_of_isNormalized h₂]
      exact ⟨RelExpr.isWellFormed_join_iff.mpr ⟨hwf₁, hwf₂⟩, by simp [hsch₁, hsch₂]⟩
    | @exists_ x ψ hψ =>
      rcases normToRelExpr_exists_cases sch x ψ with ⟨φ₁, y, rfl, hx, hy, hφ₁, heq⟩ | heq
      · rcases normToRelExpr_wf_scheme_aux n φ₁ (by simp at hn; omega) hφ₁ with ⟨hwf₁, hsch₁⟩
        rw [heq]; exact ⟨RelExpr.isWellFormed_rename_iff.mpr ⟨hwf₁, hsch₁ ▸ hx, hsch₁ ▸ hy⟩, by
          rw [RelExpr.scheme_rename, hsch₁, Formula.fv_exists_, Formula.fv_and, Formula.fv_eq,
            erase_union_pair_eq _ x y (fun hxy ↦ hy (hxy ▸ hx))]⟩
      · rcases normToRelExpr_wf_scheme_aux n ψ (by simp at hn; omega) hψ with ⟨hwfψ, hschψ⟩
        rw [heq]; exact ⟨RelExpr.isWellFormed_proj_iff.mpr
          ⟨hwfψ, hschψ ▸ Finset.erase_subset x _⟩, by simp⟩

/-- For every normalized formula `φ`, `normToRelExpr sch φ` is well-formed. -/
theorem isWellFormed_normToRelExpr {φ : Formula R δ X} (hφ : Formula.IsNormalized sch φ) :
    (normToRelExpr sch φ).IsWellFormed :=
  (normToRelExpr_wf_scheme_aux (sizeOf φ) φ le_rfl hφ).1

/-- For every normalized formula `φ`, `(normToRelExpr sch φ).scheme = FV(φ)`. -/
theorem scheme_normToRelExpr {φ : Formula R δ X} (hφ : Formula.IsNormalized sch φ) :
    (normToRelExpr sch φ).scheme = φ.fv :=
  (normToRelExpr_wf_scheme_aux (sizeOf φ) φ le_rfl hφ).2

end NormToRelExprProps

section NormToRelExprEval
variable {R : Type*} {δ : R → ℕ} {X M : Type*} [LinearOrder X] {sch : DBScheme R δ X}

private theorem imliEmbed_eval_congr (st : DBStructure R δ M) {E₁ E₂ : RelExpr sch}
    (h : E₁ = E₂) : imliEmbed (RelExpr.eval st E₁) = imliEmbed (RelExpr.eval st E₂) := by
  cases h; rfl
private theorem cylOpSet_sdiff_erase_eval (st : DBStructure R δ M)
    (ψ : Formula R δ X) (x : X) :
    cylOpSet (ψ.fv \ ψ.fv.erase x) (Formula.eval st ψ) = Formula.eval st (.exists_ x ψ) := by
  by_cases hx : x ∈ ψ.fv
  · rw [sdiff_erase_singleton hx, Formula.eval_exists_]; ext v; simp [mem_cylOpSet_iff]
  · rw [Finset.erase_eq_of_notMem hx, Finset.sdiff_self, cylOpSet_empty_vars,
      Formula.eval_exists_, Formula.cylOp_eval_of_not_mem_fv st hx]

private theorem imliEmbed_eval_normToRelExpr_aux (st : DBStructure R δ M) :
    ∀ (n : ℕ) (φ : Formula R δ X), sizeOf φ ≤ n → Formula.IsNormalized sch φ →
      imliEmbed (RelExpr.eval st (normToRelExpr sch φ)) = Formula.eval st φ
  | 0, φ, hn, _ => by cases φ <;> simp at hn
  | n + 1, φ, hn, h => by
    cases h with
    | verum => ext v; simp [normToRelExpr]
    | rel r => exact RelExpr.imliEmbed_eval_rel (sch := sch) st r
    | @and_eq φ₁ x y h₁ hx =>
      have ih₁ := imliEmbed_eval_normToRelExpr_aux st n φ₁ (by simp at hn; omega) h₁
      have hsch₁ := scheme_normToRelExpr h₁
      by_cases hy : y ∈ φ₁.fv
      · rw [imliEmbed_eval_congr st (normToRelExpr_and_eq_pos hy),
          RelExpr.imliEmbed_eval_selectEq st (hsch₁ ▸ hx) (hsch₁ ▸ hy),
          ih₁, Formula.eval_and, Formula.eval_eq]
      · have hyx : y ≠ x := fun hxy ↦ hy (hxy ▸ hx)
        have hsub_x : ({x} : Finset X) ⊆ (normToRelExpr sch φ₁).scheme := by simpa [hsch₁] using hx
        have hx_j : x ∈ (RelExpr.join (normToRelExpr sch φ₁)
            (.rename x y (.proj {x} (normToRelExpr sch φ₁)))).scheme := by simp [hsch₁, hx]
        rw [imliEmbed_eval_congr st (normToRelExpr_and_eq_neg hy),
          RelExpr.imliEmbed_eval_selectEq st hx_j (by simp), RelExpr.imliEmbed_eval_join,
          RelExpr.imliEmbed_eval_rename st (by simp) (by simp [hyx]),
          RelExpr.imliEmbed_eval_proj st hsub_x, ih₁, Formula.eval_and, Formula.eval_eq]
        exact Set.Subset.antisymm (fun _ hv ↦ ⟨hv.1.1, hv.2⟩) fun _ ⟨hv₁, hvxy⟩ ↦
          ⟨⟨hv₁, subset_cylOp x _ ⟨subset_cylOpSet _ _ hv₁, hvxy⟩⟩, hvxy⟩
    | @and_not φ₁ φ₂ h₁ h₂ hfv =>
      have hsch := (scheme_normToRelExpr h₁).trans (hfv.trans (scheme_normToRelExpr h₂).symm)
      change imliEmbed (RelExpr.eval st (.diff (normToRelExpr sch φ₁) (normToRelExpr sch φ₂))) = _
      rw [RelExpr.imliEmbed_eval_diff st hsch,
        imliEmbed_eval_normToRelExpr_aux st n φ₁ (by simp at hn; omega) h₁,
        imliEmbed_eval_normToRelExpr_aux st n φ₂ (by simp at hn; omega) h₂,
        Formula.eval_and, Formula.eval_not]
    | @or φ₁ φ₂ h₁ h₂ hfv =>
      have hsch := (scheme_normToRelExpr h₁).trans (hfv.trans (scheme_normToRelExpr h₂).symm)
      change imliEmbed (RelExpr.eval st (.union (normToRelExpr sch φ₁) (normToRelExpr sch φ₂))) = _
      rw [RelExpr.imliEmbed_eval_union st hsch,
        imliEmbed_eval_normToRelExpr_aux st n φ₁ (by simp at hn; omega) h₁,
        imliEmbed_eval_normToRelExpr_aux st n φ₂ (by simp at hn; omega) h₂, Formula.eval_or]
    | @and φ₁ φ₂ h₁ h₂ =>
      rw [imliEmbed_eval_congr st (normToRelExpr_and_of_isNormalized h₂),
        RelExpr.imliEmbed_eval_join,
        imliEmbed_eval_normToRelExpr_aux st n φ₁ (by simp at hn; omega) h₁,
        imliEmbed_eval_normToRelExpr_aux st n φ₂ (by simp at hn; omega) h₂, Formula.eval_and]
    | @exists_ x ψ hψ =>
      rcases normToRelExpr_exists_cases sch x ψ with ⟨φ₁, y, rfl, hx, hy, hφ₁, heq⟩ | heq
      · have hsch₁ := scheme_normToRelExpr hφ₁
        rw [imliEmbed_eval_congr st heq,
          RelExpr.imliEmbed_eval_rename st (hsch₁ ▸ hx) (hsch₁ ▸ hy),
          imliEmbed_eval_normToRelExpr_aux st n φ₁ (by simp at hn; omega) hφ₁,
          Formula.eval_exists_, Formula.eval_and, Formula.eval_eq]
      · have hschψ := scheme_normToRelExpr hψ
        rw [imliEmbed_eval_congr st heq,
          RelExpr.imliEmbed_eval_proj st (hschψ ▸ Finset.erase_subset x _),
          imliEmbed_eval_normToRelExpr_aux st n ψ (by simp at hn; omega) hψ,
          hschψ, cylOpSet_sdiff_erase_eval]

/-- For every normalized formula `φ` and structure `M`, `ε(‖normToRelExpr sch φ‖_M) = ‖φ‖_M`. -/
theorem imliEmbed_eval_normToRelExpr (st : DBStructure R δ M)
    {φ : Formula R δ X} (hφ : Formula.IsNormalized sch φ) :
    imliEmbed (RelExpr.eval st (normToRelExpr sch φ)) = Formula.eval st φ :=
  imliEmbed_eval_normToRelExpr_aux st (sizeOf φ) φ le_rfl hφ

/-- Each normalized formula `φ` is semantically equivalent to `normToRelExpr sch φ`. -/
theorem semEquivFormula_normToRelExpr {φ : Formula R δ X}
    (hφ : Formula.IsNormalized sch φ) : (normToRelExpr sch φ).SemEquivFormula φ :=
  fun _ db ↦ imliEmbed_eval_normToRelExpr db.toStructure hφ
end NormToRelExprEval

/-! ### Renaming relation atoms via fresh variables -/

namespace Formula
variable {R : Type*} {δ : R → ℕ} {X M : Type*}

/-- Two-stage renaming `r(x₁/y₁, …, xₙ/yₙ)` of `r(x₁, …, xₙ)` through fresh `z₁, …, zₙ`. -/
def relSubstFresh (r : R) (xs : Fin (δ r) ↪ X) (ys : Fin (δ r) → X)
    (zs : Fin (δ r) ↪ X) : Formula R δ X :=
  Formula.substVars (Formula.substVars (.rel r xs) xs zs) zs ys

/-- Definitional expansion of `relSubstFresh`. -/
theorem relSubstFresh_def (r : R) (xs : Fin (δ r) ↪ X) (ys : Fin (δ r) → X) (zs : Fin (δ r) ↪ X) :
    relSubstFresh r xs ys zs =
      Formula.substVars (Formula.substVars (.rel r xs) xs zs) zs ys := by rfl

private def substPairs : Formula R δ X → List (X × X) → Formula R δ X
  | ψ, [] => ψ | ψ, p :: L' => substPairs (substVar ψ p.1 p.2) L'
private theorem foldl_substVar_eq_substPairs : ∀ (L : List (X × X)) (ψ : Formula R δ X),
    L.foldl (fun acc p ↦ substVar acc p.1 p.2) ψ = substPairs ψ L
  | [], _ => rfl | p :: L', ψ => foldl_substVar_eq_substPairs L' (substVar ψ p.1 p.2)
private def updatePairs [DecidableEq X] (v : Valuation X M) : List (X × X) → Valuation X M
  | [] => v | (u, w) :: L' => Function.update (updatePairs v L') u ((updatePairs v L') w)
private theorem eval_substVar_eq_of_ne [DecidableEq X] (st : DBStructure R δ M)
    (ψ : Formula R δ X) {u w : X} (huw : u ≠ w) (v : Valuation X M) :
    v ∈ eval st (substVar ψ u w) ↔ Function.update v u (v w) ∈ eval st ψ := by
  simp only [eval_substVar, mem_cylOp, Set.mem_inter_iff, mem_diagSet]
  refine ⟨fun ⟨v', ⟨hv', hv'uw⟩, hv'v⟩ ↦ ?_,
    fun hupd ↦ ⟨Function.update v u (v w), ⟨hupd, by simp [huw.symm]⟩, fun z hzu ↦ by simp [hzu]⟩⟩
  have heq : v' = Function.update v u (v w) := funext fun z ↦ by
    by_cases hzu : z = u; · subst hzu; simp [hv'uw, hv'v w huw.symm]
    · simp [hzu, hv'v z hzu]
  exact heq ▸ hv'
private theorem eval_substPairs_iff [DecidableEq X] (st : DBStructure R δ M) :
    ∀ (L : List (X × X)) (ψ : Formula R δ X), (∀ p ∈ L, p.1 ≠ p.2) → ∀ v : Valuation X M,
      v ∈ eval st (substPairs ψ L) ↔ updatePairs v L ∈ eval st ψ
  | [], _, _, _ => Iff.rfl
  | (u, w) :: L', ψ, hne, v => by
    dsimp only [substPairs]; rw [eval_substPairs_iff st L' (substVar ψ u w)
      (fun p hp ↦ hne p (List.mem_cons_of_mem _ hp)) v,
      eval_substVar_eq_of_ne st ψ (hne (u, w) List.mem_cons_self), updatePairs]
private theorem updatePairs_of_not_mem [DecidableEq X] (v : Valuation X M) :
    ∀ (L : List (X × X)) {z : X}, z ∉ L.map Prod.fst → updatePairs v L z = v z
  | [], _, _ => rfl
  | (_, _) :: L', _, hz => by
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    simp [updatePairs, hz.1, updatePairs_of_not_mem v L' hz.2]
private theorem updatePairs_apply_mem [DecidableEq X] (v : Valuation X M) :
    ∀ (L : List (X × X)), (L.map Prod.fst).Nodup → (∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2) →
      ∀ {u w : X}, (u, w) ∈ L → updatePairs v L u = v w
  | [], _, _, _, _, h => (List.not_mem_nil h).elim
  | (u₀, w₀) :: L', hnodup, hdisj, u, w, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hw₀_val : updatePairs v L' w₀ = v w₀ := updatePairs_of_not_mem v L' (by
      simp only [List.mem_map, not_exists, not_and]
      exact fun p hp hp1 ↦ hdisj p (List.mem_cons_of_mem _ hp) (u₀, w₀) List.mem_cons_self hp1)
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; simp [updatePairs, hw₀_val]
    · have hu_ne : u ≠ u₀ := fun h ↦ hnodup.1 (h ▸ List.mem_map.mpr ⟨(u, w), htail, rfl⟩)
      simp only [updatePairs, Function.update_of_ne hu_ne]
      exact updatePairs_apply_mem v L' hnodup.2
        (fun p hp q hq ↦ hdisj p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)) htail
private theorem substVars_eq_substPairs {n : ℕ} (ψ : Formula R δ X) (us ws : Fin n → X) :
    substVars ψ us ws = substPairs ψ ((List.finRange n).map fun i ↦ (us i, ws i)) := by
  change (List.finRange n).foldl (fun acc i ↦ substVar acc (us i) (ws i)) ψ = _
  rw [← foldl_substVar_eq_substPairs, List.foldl_map]
private theorem eval_substVars_iff_of_disjoint (st : DBStructure R δ M) {n : ℕ}
    (ψ : Formula R δ X) (us : Fin n ↪ X) (ws : Fin n → X) (hdisj : ∀ i j, us i ≠ ws j)
    (v : Valuation X M) : ∃ v' : Valuation X M, (∀ i, v' (us i) = v (ws i)) ∧
      (v ∈ eval st (substVars ψ us ws) ↔ v' ∈ eval st ψ) := by
  classical
  let L := (List.finRange n).map fun i ↦ (us i, ws i)
  have hnodup : (L.map Prod.fst).Nodup := by
    simpa [L, Function.comp_def] using (List.nodup_finRange n).map us.injective
  have hne_all : ∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2 := fun p hp q hq ↦ by
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
    exact hdisj i j
  refine ⟨updatePairs v L, fun i ↦ updatePairs_apply_mem v L hnodup hne_all
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩), ?_⟩
  rw [substVars_eq_substPairs]; exact eval_substPairs_iff st L ψ (fun p hp ↦ hne_all p hp p hp) v

private theorem fv_and_isNormalized_substPairs [DecidableEq X] :
    ∀ (L : List (X × X)) (ψ : Formula R δ X), (L.map Prod.fst).Nodup →
      (∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2) → (∀ p ∈ L, p.1 ∈ ψ.fv) →
      (substPairs ψ L).fv = (ψ.fv \ (L.map Prod.fst).toFinset) ∪ (L.map Prod.snd).toFinset ∧
      ∀ (sch : DBScheme R δ X), IsNormalized sch ψ → IsNormalized sch (substPairs ψ L)
  | [], ψ, _, _, _ => by simp [substPairs]
  | (u, w) :: L', ψ, hnodup, hdisj, hmem_fv => by
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hu_fv : u ∈ ψ.fv := hmem_fv (u, w) List.mem_cons_self
    have huw : u ≠ w := hdisj (u, w) List.mem_cons_self (u, w) List.mem_cons_self
    let ψ₁ := substVar ψ u w
    have hψ₁_fv : ψ₁.fv = ψ.fv.erase u ∪ {w} := by
      rw [fv_substVar, erase_union_pair_eq _ u w huw.symm]
    have hmem_L' : ∀ p ∈ L', p.1 ∈ ψ₁.fv := fun p hp ↦ by
      rw [hψ₁_fv]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨fun h ↦ hnodup.1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩),
          hmem_fv p (List.mem_cons_of_mem _ hp)⟩)
    rcases fv_and_isNormalized_substPairs L' ψ₁ hnodup.2
        (fun p hp q hq ↦ hdisj p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
        hmem_L' with ⟨hfv_tail, hnorm_tail⟩
    have hw_not_fst : w ∉ (L'.map Prod.fst).toFinset := by
      simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      exact fun p hp hp1 ↦ hdisj p (List.mem_cons_of_mem _ hp) (u, w) List.mem_cons_self hp1
    refine ⟨?_, fun sch hψ ↦ ?_⟩
    · dsimp only [substPairs]; rw [hfv_tail, hψ₁_fv]; ext z
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_erase, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim (fun ⟨hz, hz_not⟩ ↦ hz.elim
            (fun h1 ↦ Or.inl ⟨h1.2, fun h' ↦ h'.elim h1.1 hz_not⟩) (Or.inr ∘ Or.inl))
          (Or.inr ∘ Or.inr),
        fun h ↦ h.elim (fun ⟨hz, hz_not⟩ ↦ Or.inl ⟨Or.inl ⟨fun h' ↦ hz_not (Or.inl h'), hz⟩,
            fun h' ↦ hz_not (Or.inr h')⟩)
          (fun h' ↦ h'.elim (fun hzw ↦ Or.inl ⟨Or.inr hzw, hzw ▸ hw_not_fst⟩) Or.inr)⟩
    · dsimp only [substPairs]; refine hnorm_tail sch ?_
      change IsNormalized sch (substVar ψ u w); rw [substVar_def]
      exact .exists_ u (.and_eq hψ hu_fv)
private theorem fv_and_isNormalized_substVars [DecidableEq X] {n : ℕ} (ψ : Formula R δ X)
    (us : Fin n ↪ X) (ws : Fin n → X) (hdisj : ∀ i j, us i ≠ ws j)
    (hmem : ∀ i, us i ∈ ψ.fv) :
    (substVars ψ us ws).fv = (ψ.fv \ Finset.univ.image us) ∪ Finset.univ.image ws ∧
      ∀ (sch : DBScheme R δ X), IsNormalized sch ψ → IsNormalized sch (substVars ψ us ws) := by
  let L := (List.finRange n).map fun i ↦ (us i, ws i)
  have hnodup : (L.map Prod.fst).Nodup := by
    simpa [L, Function.comp_def] using (List.nodup_finRange n).map us.injective
  have hne : ∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2 := fun p hp q hq ↦ by
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
    exact hdisj i j
  have hmemL : ∀ p ∈ L, p.1 ∈ ψ.fv := fun p hp ↦ by
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hmem i
  rcases fv_and_isNormalized_substPairs L ψ hnodup hne hmemL with ⟨hfv, hnorm⟩
  rw [substVars_eq_substPairs]; refine ⟨?_, hnorm⟩
  rw [hfv, show (L.map Prod.fst).toFinset = Finset.univ.image us by ext; simp [L],
    show (L.map Prod.snd).toFinset = Finset.univ.image ws by ext; simp [L]]
private theorem disjoint_image_to_ne [DecidableEq X] {n : ℕ}
    {xs : Fin n ↪ X} {ys : Fin n → X} {zs : Fin n ↪ X}
    (hdisj : Disjoint (Finset.univ.image zs) (Finset.univ.image xs ∪ Finset.univ.image ys)) :
    ∀ i j, zs i ≠ xs j ∧ zs i ≠ ys j := fun i j ↦
  ⟨fun h ↦ Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem zs (Finset.mem_univ i))
      (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem xs (Finset.mem_univ j))),
    fun h ↦ Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem zs (Finset.mem_univ i))
      (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem ys (Finset.mem_univ j)))⟩

/-- When `z₁, …, zₙ` are disjoint from `{x₁, …, xₙ} ∪ {y₁, …, yₙ}`, the renamed formula
`r(x₁/y₁, …, xₙ/yₙ)` evaluates to `‖r(y₁, …, yₙ)‖_M` in every structure `M`. -/
theorem eval_relSubstFresh (st : DBStructure R δ M) (r : R)
    (xs : Fin (δ r) ↪ X) (ys : Fin (δ r) → X) (zs : Fin (δ r) ↪ X)
    (hdisj : ∀ i j, zs i ≠ xs j ∧ zs i ≠ ys j) :
    Formula.eval st (Formula.relSubstFresh r xs ys zs) = Formula.eval st (.rel r ys) := by
  ext v
  obtain ⟨v₁, hv₁, hiff₁⟩ := eval_substVars_iff_of_disjoint st
    (substVars (.rel r xs) xs zs) zs ys (fun i j ↦ (hdisj i j).2) v
  obtain ⟨v₂, hv₂, hiff₂⟩ := eval_substVars_iff_of_disjoint st
    (.rel r xs) xs zs (fun i j ↦ (hdisj j i).1.symm) v₁
  rw [relSubstFresh, hiff₁, hiff₂]; simp only [eval_rel, Set.mem_ofPred_eq]
  rw [show (fun i ↦ v₂ (xs i)) = fun i ↦ v (ys i) from funext fun i ↦ (hv₂ i).trans (hv₁ i)]

/-- Semantic equivalence between `r(x₁/y₁, …, xₙ/yₙ)` and `r(y₁, …, yₙ)` under `Finset`
disjointness of the fresh variables `zs`. -/
theorem semEquiv_relSubstFresh [DecidableEq X] (r : R)
    (xs : Fin (δ r) ↪ X) (ys : Fin (δ r) → X) (zs : Fin (δ r) ↪ X)
    (hdisj : Disjoint (Finset.univ.image zs) (Finset.univ.image xs ∪ Finset.univ.image ys)) :
    Formula.SemEquiv (Formula.relSubstFresh r xs ys zs) (.rel r ys) :=
  fun _ db ↦ eval_relSubstFresh db.toStructure r xs ys zs (disjoint_image_to_ne hdisj)

private theorem fv_and_isNormalized_relSubstFresh_aux [DecidableEq X] (r : R)
    (xs : Fin (δ r) ↪ X) (ys : Fin (δ r) → X) (zs : Fin (δ r) ↪ X)
    (hdisj : ∀ i j, zs i ≠ xs j ∧ zs i ≠ ys j) :
    (Formula.relSubstFresh r xs ys zs).fv = Finset.univ.image ys ∧
      ∀ (sch : DBScheme R δ X), xs = sch.vars r →
        Formula.IsNormalized sch (Formula.relSubstFresh r xs ys zs) := by
  rcases fv_and_isNormalized_substVars (.rel r xs) xs zs (fun i j ↦ (hdisj j i).1.symm)
    (fun i ↦ Finset.mem_image_of_mem xs (Finset.mem_univ i)) with ⟨hfv₁, hnorm₁⟩
  rw [fv_rel, Finset.sdiff_self, Finset.empty_union] at hfv₁
  rcases fv_and_isNormalized_substVars (substVars (.rel r xs) xs zs) zs ys
    (fun i j ↦ (hdisj i j).2) (fun i ↦ hfv₁ ▸ Finset.mem_image_of_mem zs (Finset.mem_univ i))
    with ⟨hfv₂, hnorm₂⟩
  rw [hfv₁, Finset.sdiff_self, Finset.empty_union] at hfv₂
  exact ⟨by simpa [relSubstFresh] using hfv₂,
    fun sch hxs ↦ by subst hxs; exact hnorm₂ sch (hnorm₁ sch (.rel r))⟩

/-- Free variables of `r(x₁/y₁, …, xₙ/yₙ)` equal `{y₁, …, yₙ}`. -/
theorem fv_relSubstFresh [DecidableEq X] (r : R)
    (xs : Fin (δ r) ↪ X) (ys : Fin (δ r) → X) (zs : Fin (δ r) ↪ X)
    (hdisj : Disjoint (Finset.univ.image zs) (Finset.univ.image xs ∪ Finset.univ.image ys)) :
    (Formula.relSubstFresh r xs ys zs).fv = Finset.univ.image ys :=
  (fv_and_isNormalized_relSubstFresh_aux r xs ys zs (disjoint_image_to_ne hdisj)).1

/-- Starting from `r(sch.vars r)`, `r(x₁/y₁, …, xₙ/yₙ)` is normalized when `zs` is fresh. -/
theorem isNormalized_relSubstFresh [DecidableEq X] (sch : DBScheme R δ X) (r : R)
    (ys : Fin (δ r) → X) (zs : Fin (δ r) ↪ X)
    (hdisj : Disjoint (Finset.univ.image zs)
      (Finset.univ.image (sch.vars r) ∪ Finset.univ.image ys)) :
    Formula.IsNormalized sch (Formula.relSubstFresh r (sch.vars r) ys zs) :=
  (fv_and_isNormalized_relSubstFresh_aux r (sch.vars r) ys zs
    (disjoint_image_to_ne hdisj)).2 sch rfl
end Formula

namespace DBScheme
variable {R : Type*} {δ : R → ℕ} {X M : Type*}
private def freshVars [Fintype X] [LinearOrder X] (sch : DBScheme R δ X) (r : R)
    (ys : Fin (δ r) → X) (hcard : 3 * δ r ≤ Fintype.card X) : Fin (δ r) ↪ X := by
  let used : Finset X := Finset.univ.image (sch.vars r) ∪ Finset.univ.image ys
  let avail : Finset X := Finset.univ \ used
  have hused : used.card ≤ 2 * δ r := calc
    used.card ≤ (Finset.univ.image (sch.vars r)).card + (Finset.univ.image ys).card :=
      Finset.card_union_le _ _
    _ ≤ δ r + δ r := Nat.add_le_add (Finset.card_image_le.trans (by simp))
      (Finset.card_image_le.trans (by simp))
    _ = 2 * δ r := (Nat.two_mul (δ r)).symm
  have havail : δ r ≤ avail.card := by
    have hc : avail.card = Fintype.card X - used.card := by
      dsimp only [avail]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  let L := avail.sort (· ≤ ·)
  have hlen : δ r ≤ L.length := by simpa [L, Finset.length_sort] using havail
  exact ⟨fun i ↦ L[i.1]'(Nat.lt_of_lt_of_le i.2 hlen),
    fun _ _ hij ↦ Fin.ext (((avail.sort_nodup (· ≤ ·)).getElem_inj_iff).mp hij)⟩
private theorem freshVars_disjoint [Fintype X] [LinearOrder X] (sch : DBScheme R δ X) (r : R)
    (ys : Fin (δ r) → X) (hcard : 3 * δ r ≤ Fintype.card X) :
    ∀ i j, sch.freshVars r ys hcard i ≠ sch.vars r j ∧ sch.freshVars r ys hcard i ≠ ys j := by
  intro i j
  let used : Finset X := Finset.univ.image (sch.vars r) ∪ Finset.univ.image ys
  have hmem : sch.freshVars r ys hcard i ∈ Finset.univ \ used :=
    (Finset.mem_sort (· ≤ ·)).mp (by simp only [freshVars]; exact List.getElem_mem _)
  have hnot := (Finset.mem_sdiff.mp hmem).2
  exact ⟨fun h ↦ hnot (Finset.mem_union_left _
      (h ▸ Finset.mem_image_of_mem (sch.vars r) (Finset.mem_univ j))),
    fun h ↦ hnot (Finset.mem_union_right _
      (h ▸ Finset.mem_image_of_mem ys (Finset.mem_univ j)))⟩

/-- Canonical deterministic normalization of `r(y₁, …, yₙ)` using the first `δ r` fresh
variables of `X` in increasing linear order when `3 * δ r ≤ card X` (else `.rel r ys`). -/
def renameAtom [Fintype X] [LinearOrder X] (sch : DBScheme R δ X) (r : R)
    (ys : Fin (δ r) → X) : Formula R δ X :=
  if hcard : 3 * δ r ≤ Fintype.card X then
    Formula.relSubstFresh r (sch.vars r) ys (sch.freshVars r ys hcard)
  else .rel r ys

/-- When `X` has at least `3 * δ r` variables, `sch.renameAtom r ys` is normalized. -/
theorem isNormalized_renameAtom [Fintype X] [LinearOrder X]
    (sch : DBScheme R δ X) {r : R} (ys : Fin (δ r) → X) (hcard : 3 * δ r ≤ Fintype.card X) :
    Formula.IsNormalized sch (sch.renameAtom r ys) := by
  simp only [renameAtom, hcard, ↓reduceDIte]
  exact (Formula.fv_and_isNormalized_relSubstFresh_aux r (sch.vars r) ys
    (sch.freshVars r ys hcard) (sch.freshVars_disjoint r ys hcard)).2 sch rfl

/-- When `X` has at least `3 * δ r` variables, `FV(sch.renameAtom r ys) = {y₁, …, yₙ}`. -/
theorem fv_renameAtom [Fintype X] [LinearOrder X]
    (sch : DBScheme R δ X) {r : R} (ys : Fin (δ r) → X) (hcard : 3 * δ r ≤ Fintype.card X) :
    (sch.renameAtom r ys).fv = Finset.univ.image ys := by
  simp only [renameAtom, hcard, ↓reduceDIte]
  exact (Formula.fv_and_isNormalized_relSubstFresh_aux r (sch.vars r) ys
    (sch.freshVars r ys hcard) (sch.freshVars_disjoint r ys hcard)).1

/-- Valuation semantics of `sch.renameAtom r ys` agrees with `r(y₁, …, yₙ)` in every structure. -/
theorem eval_renameAtom [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (st : DBStructure R δ M) (r : R) (ys : Fin (δ r) → X) :
    Formula.eval st (sch.renameAtom r ys) = Formula.eval st (.rel r ys) := by
  simp only [renameAtom]; split_ifs with hcard
  · exact Formula.eval_relSubstFresh st r (sch.vars r) ys (sch.freshVars r ys hcard)
      (sch.freshVars_disjoint r ys hcard)
  · rfl

/-- `sch.renameAtom r ys` is semantically equivalent to `.rel r ys`. -/
theorem semEquiv_renameAtom [Fintype X] [LinearOrder X] (sch : DBScheme R δ X)
    (r : R) (ys : Fin (δ r) → X) : Formula.SemEquiv (sch.renameAtom r ys) (.rel r ys) :=
  fun _ db ↦ sch.eval_renameAtom db.toStructure r ys
end DBScheme

/-! ### Domain independence and active-domain completeness -/

namespace Formula
variable {R : Type*} {δ : R → ℕ} {X : Type*}

/-- A formula `φ` is domain independent if `π_{FV(φ)}(‖φ‖_{M₁}) = π_{FV(φ)}(‖φ‖_{M₂})` for
every two finite-domain databases `M₁, M₂` differing only in domains. -/
def IsDomainIndependent [DecidableEq X] (φ : Formula R δ X) : Prop :=
  ∀ (U : Type) (M₁ M₂ : Database R δ U), Database.DifferOnlyInDomains M₁ M₂ →
    M₁.liftRel (Database.valProj φ.fv (Formula.eval M₁.toStructure φ)) =
      M₂.liftRel (Database.valProj φ.fv (Formula.eval M₂.toStructure φ))

@[simp] theorem isDomainIndependent_iff [DecidableEq X] {φ : Formula R δ X} :
    IsDomainIndependent φ ↔
      ∀ (U : Type) (M₁ M₂ : Database R δ U), Database.DifferOnlyInDomains M₁ M₂ →
        M₁.liftRel (Database.valProj φ.fv (Formula.eval M₁.toStructure φ)) =
          M₂.liftRel (Database.valProj φ.fv (Formula.eval M₂.toStructure φ)) := by rfl
end Formula

section LiftRelLemmas
variable {R : Type*} {δ : R → ℕ} {X U : Type*}
private theorem liftTuple_injective (db : Database R δ U) {S : Finset X} :
    Function.Injective (fun (t : S → db.dom) (x : S) ↦ (t x).1) :=
  fun _ _ h ↦ funext fun x ↦ Subtype.ext (congrFun h x)
private theorem liftRel_inj (db : Database R δ U) {S : Finset X}
    {T₁ T₂ : Set (S → db.dom)} : db.liftRel T₁ = db.liftRel T₂ ↔ T₁ = T₂ := by
  refine ⟨fun h ↦ Set.ext fun t₀ ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem : (fun x ↦ (t₀ x).1) ∈ db.liftRel T₁ ↔ (fun x ↦ (t₀ x).1) ∈ db.liftRel T₂ := by
    rw [h]
  simp only [Database.mem_liftRel] at hmem
  exact ⟨fun ht₁ ↦ let ⟨_, ht₂, heq⟩ := hmem.mp ⟨t₀, ht₁, rfl⟩; liftTuple_injective db heq ▸ ht₂,
    fun ht₂ ↦ let ⟨_, ht₁, heq⟩ := hmem.mpr ⟨t₀, ht₂, rfl⟩; liftTuple_injective db heq ▸ ht₁⟩
private theorem liftRel_empty (db : Database R δ U) {S : Finset X} :
    db.liftRel (∅ : Set (S → db.dom)) = ∅ := by ext; simp
private theorem liftRel_subst (db : Database R δ U) {S₁ S₂ : Finset X} (h : S₁ = S₂)
    (T : Set (S₂ → db.dom)) :
    db.liftRel (h ▸ T : Set (S₁ → db.dom)) = (h ▸ db.liftRel T : Set (S₁ → U)) := by
  cases h; rfl
private theorem liftRel_union (db : Database R δ U) {S : Finset X} (T₁ T₂ : Set (S → db.dom)) :
    db.liftRel (T₁ ∪ T₂) = db.liftRel T₁ ∪ db.liftRel T₂ := by
  ext t; simp only [Database.mem_liftRel, Set.mem_union]
  exact ⟨fun ⟨t₀, ht₀, heq⟩ ↦ ht₀.elim (fun h₁ ↦ Or.inl ⟨t₀, h₁, heq⟩)
      (fun h₂ ↦ Or.inr ⟨t₀, h₂, heq⟩),
    fun h ↦ h.elim (fun ⟨t₀, h₁, heq⟩ ↦ ⟨t₀, Or.inl h₁, heq⟩)
      (fun ⟨t₀, h₂, heq⟩ ↦ ⟨t₀, Or.inr h₂, heq⟩)⟩
private theorem liftRel_sdiff (db : Database R δ U) {S : Finset X} (T₁ T₂ : Set (S → db.dom)) :
    db.liftRel (T₁ \ T₂) = db.liftRel T₁ \ db.liftRel T₂ := by
  ext t; simp only [Database.mem_liftRel, Set.mem_sdiff]
  exact ⟨fun ⟨t₀, ⟨h₁, h₂⟩, heq⟩ ↦ ⟨⟨t₀, h₁, heq⟩,
      fun ⟨_, ht₁, heq₁⟩ ↦ h₂ (liftTuple_injective db (heq.trans heq₁.symm) ▸ ht₁)⟩,
    fun ⟨⟨t₀, h₁, heq⟩, hnot⟩ ↦ ⟨t₀, ⟨h₁, fun h₂ ↦ hnot ⟨t₀, h₂, heq⟩⟩, heq⟩⟩
private theorem liftRel_relJoin [DecidableEq X] (db : Database R δ U) {S₁ S₂ : Finset X}
    (T₁ : Set (S₁ → db.dom)) (T₂ : Set (S₂ → db.dom)) :
    db.liftRel (relJoin T₁ T₂) = relJoin (db.liftRel T₁) (db.liftRel T₂) := by
  ext t; simp only [Database.mem_liftRel, mem_relJoin]; constructor
  · rintro ⟨t₀, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨tupleRestrict Finset.subset_union_left t₀, h₁, by ext x; simp⟩,
      ⟨tupleRestrict Finset.subset_union_right t₀, h₂, by ext x; simp⟩⟩
  · rintro ⟨⟨t₁, ht₁, heq₁⟩, ⟨t₂, ht₂, heq₂⟩⟩
    have hdom : ∀ x : (S₁ ∪ S₂ : Finset X), t x ∈ db.dom := fun x ↦ by
      rcases Finset.mem_union.mp x.2 with hx₁ | hx₂
      · have h1 := congrFun heq₁ ⟨x.1, hx₁⟩; rw [tupleRestrict_apply] at h1
        exact h1 ▸ (t₁ ⟨x.1, hx₁⟩).2
      · have h2 := congrFun heq₂ ⟨x.1, hx₂⟩; rw [tupleRestrict_apply] at h2
        exact h2 ▸ (t₂ ⟨x.1, hx₂⟩).2
    let t₀ : (S₁ ∪ S₂ : Finset X) → db.dom := fun x ↦ ⟨t x, hdom x⟩
    have heq_l : tupleRestrict Finset.subset_union_left t₀ = t₁ :=
      funext fun x ↦ Subtype.ext (by simpa [t₀] using (congrFun heq₁ x).symm)
    have heq_r : tupleRestrict Finset.subset_union_right t₀ = t₂ :=
      funext fun x ↦ Subtype.ext (by simpa [t₀] using (congrFun heq₂ x).symm)
    exact ⟨t₀, ⟨heq_l ▸ ht₁, heq_r ▸ ht₂⟩, rfl⟩
private theorem liftRel_relProj (db : Database R δ U) {S S' : Finset X} (h : S' ⊆ S)
    (T : Set (S → db.dom)) : db.liftRel (relProj h T) = relProj h (db.liftRel T) := by
  ext t'; simp only [Database.mem_liftRel, mem_relProj]; constructor
  · rintro ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩; exact ⟨fun x ↦ (t₀ x).1, ⟨t₀, ht₀, rfl⟩, by ext x; simp⟩
  · rintro ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩; exact ⟨tupleRestrict h t₀, ⟨t₀, ht₀, rfl⟩, by ext x; simp⟩
private theorem liftRel_relSelectEq (db : Database R δ U) {S : Finset X} (x₁ x₂ : X)
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (T : Set (S → db.dom)) :
    db.liftRel (relSelectEq x₁ x₂ hx₁ hx₂ T) = relSelectEq x₁ x₂ hx₁ hx₂ (db.liftRel T) := by
  ext t; simp only [Database.mem_liftRel, mem_relSelectEq]; constructor
  · rintro ⟨t₀, ⟨ht₀, heq⟩, rfl⟩; exact ⟨⟨t₀, ht₀, rfl⟩, congrArg Subtype.val heq⟩
  · rintro ⟨⟨t₀, ht₀, rfl⟩, heq⟩; exact ⟨t₀, ⟨ht₀, Subtype.ext heq⟩, rfl⟩
private theorem tupleRename_lift [DecidableEq X] (db : Database R δ U) {S : Finset X}
    (x y : X) (hx : x ∈ S) (hy : y ∉ S) (t₀ : S → db.dom) :
    (fun z ↦ (tupleRename x y hx hy t₀ z).1) =
      tupleRename x y hx hy (fun w ↦ (t₀ w).1) := funext fun z ↦ by
  by_cases hzy : z.1 = y
  · have hz_eq : z = ⟨y, Finset.mem_union_right _ (Finset.mem_singleton_self y)⟩ :=
      Subtype.ext hzy
    subst hz_eq; rw [tupleRename_apply_eq, tupleRename_apply_eq]
  · rw [tupleRename_apply_of_ne x y hx hy t₀ z hzy,
      tupleRename_apply_of_ne x y hx hy (fun w ↦ (t₀ w).1) z hzy]
private theorem liftRel_relRename [DecidableEq X] (db : Database R δ U) {S : Finset X}
    (x y : X) (hx : x ∈ S) (hy : y ∉ S) (T : Set (S → db.dom)) :
    db.liftRel (relRename x y hx hy T) = relRename x y hx hy (db.liftRel T) := by
  ext t'; simp only [Database.mem_liftRel, mem_relRename]; constructor
  · rintro ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩
    exact ⟨fun w ↦ (t₀ w).1, ⟨t₀, ht₀, rfl⟩, (tupleRename_lift db x y hx hy t₀).symm⟩
  · rintro ⟨_, ⟨t₀, ht₀, rfl⟩, rfl⟩
    exact ⟨tupleRename x y hx hy t₀, ⟨t₀, ht₀, rfl⟩, tupleRename_lift db x y hx hy t₀⟩
private theorem valProj_imliEmbed {M : Type*} [Nonempty M] {S S' : Finset X} (h : S' ⊆ S)
    (T : Set (S → M)) : Database.valProj S' (imliEmbed T) = relProj h T := by
  classical
  ext t'; simp only [Database.mem_valProj, mem_imliEmbed, mem_relProj]; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨tupleRestrictUniv v, hv, by ext x; simp⟩
  · rintro ⟨t, ht, rfl⟩
    let v : Valuation X M := fun x ↦ if hx : x ∈ S then t ⟨x, hx⟩ else Classical.arbitrary M
    have hv : tupleRestrictUniv v = t := by ext ⟨x, hx⟩; simp [v, hx]
    exact ⟨v, hv.symm ▸ ht, by ext ⟨x, hx'⟩; simp [v, h hx']⟩
end LiftRelLemmas

namespace RelExpr
section DomainIndependence
variable {R : Type*} {δ : R → ℕ} {X U : Type*} [DecidableEq X] {sch : DBScheme R δ X}

/-- Relational expressions are invariant under changes to the ambient database domain: if
`M₁` and `M₂` differ only in domains, then `‖E‖_{M₁} = ‖E‖_{M₂}`. -/
theorem liftRel_eval_eq_of_differOnlyInDomains (E : RelExpr sch)
    {M₁ M₂ : Database R δ U} (hdiff : Database.DifferOnlyInDomains M₁ M₂) :
    M₁.liftRel (RelExpr.eval M₁.toStructure E) =
      M₂.liftRel (RelExpr.eval M₂.toStructure E) := by
  induction E with
  | dee =>
    rw [eval_dee, eval_dee]; ext t; simp only [Database.mem_liftRel, Set.mem_univ, true_and]
    have hemp : ∀ x : (dee : RelExpr sch).scheme, False := fun x ↦ by simpa [scheme_dee] using x.2
    exact ⟨fun _ ↦ ⟨fun x ↦ (hemp x).elim, funext fun x ↦ (hemp x).elim⟩,
      fun _ ↦ ⟨fun x ↦ (hemp x).elim, funext fun x ↦ (hemp x).elim⟩⟩
  | rel r =>
    have hr := Database.differOnlyInDomains_iff.mp hdiff r
    ext t; simp only [Database.mem_liftRel, eval_rel, Set.mem_ofPred_eq,
      Database.mem_toStructure_interp]
    refine ⟨fun ⟨t₀, ht₀, heq⟩ ↦ heq ▸ ⟨fun x ↦ ⟨(t₀ x).1, ?_⟩, hr ▸ ht₀, rfl⟩,
      fun ⟨t₀, ht₀, heq⟩ ↦ heq ▸ ⟨fun x ↦ ⟨(t₀ x).1, ?_⟩, hr.symm ▸ ht₀, rfl⟩⟩
    · obtain ⟨i, hix⟩ : ∃ i, sch.vars r i = x.1 := by simpa [scheme_rel] using x.2
      exact (Subtype.ext hix : ⟨sch.vars r i, _⟩ = x) ▸ M₂.interp_dom r _ (hr ▸ ht₀) i
    · obtain ⟨i, hix⟩ : ∃ i, sch.vars r i = x.1 := by simpa [scheme_rel] using x.2
      exact (Subtype.ext hix : ⟨sch.vars r i, _⟩ = x) ▸ M₁.interp_dom r _ (hr.symm ▸ ht₀) i
  | union E₁ E₂ ih₁ ih₂ =>
    dsimp only [scheme_union]; by_cases h : E₁.scheme = E₂.scheme
    · rw [eval_union_of_eq M₁.toStructure h, eval_union_of_eq M₂.toStructure h,
        liftRel_union, liftRel_union, liftRel_subst M₁ h, liftRel_subst M₂ h, ih₁, ih₂]
    · rw [eval_union_of_ne M₁.toStructure h, eval_union_of_ne M₂.toStructure h]
      exact Set.ext fun _ ↦ ⟨fun ⟨_, hm, _⟩ ↦ hm.elim, fun ⟨_, hm, _⟩ ↦ hm.elim⟩
  | diff E₁ E₂ ih₁ ih₂ =>
    dsimp only [scheme_diff]; by_cases h : E₁.scheme = E₂.scheme
    · rw [eval_diff_of_eq M₁.toStructure h, eval_diff_of_eq M₂.toStructure h,
        liftRel_sdiff, liftRel_sdiff, liftRel_subst M₁ h, liftRel_subst M₂ h, ih₁, ih₂]
    · rw [eval_diff_of_ne M₁.toStructure h, eval_diff_of_ne M₂.toStructure h]
      exact Set.ext fun _ ↦ ⟨fun ⟨_, hm, _⟩ ↦ hm.elim, fun ⟨_, hm, _⟩ ↦ hm.elim⟩
  | join E₁ E₂ ih₁ ih₂ =>
    dsimp only [scheme_join]; rw [eval_join, eval_join, liftRel_relJoin, liftRel_relJoin, ih₁, ih₂]
  | proj S' E ih =>
    dsimp only [scheme_proj]; by_cases h : S' ⊆ E.scheme
    · rw [eval_proj_of_subset M₁.toStructure h, eval_proj_of_subset M₂.toStructure h,
        liftRel_relProj, liftRel_relProj, ih]
    · rw [eval_proj_of_not_subset M₁.toStructure h, eval_proj_of_not_subset M₂.toStructure h]
      exact Set.ext fun _ ↦ ⟨fun ⟨_, hm, _⟩ ↦ hm.elim, fun ⟨_, hm, _⟩ ↦ hm.elim⟩
  | selectEq x₁ x₂ E ih =>
    dsimp only [scheme_selectEq]; by_cases h : x₁ ∈ E.scheme ∧ x₂ ∈ E.scheme
    · rw [eval_selectEq_of_mem M₁.toStructure h.1 h.2,
        eval_selectEq_of_mem M₂.toStructure h.1 h.2, liftRel_relSelectEq, liftRel_relSelectEq, ih]
    · rw [eval_selectEq_of_not_mem M₁.toStructure h, eval_selectEq_of_not_mem M₂.toStructure h]
      exact Set.ext fun _ ↦ ⟨fun ⟨_, hm, _⟩ ↦ hm.elim, fun ⟨_, hm, _⟩ ↦ hm.elim⟩
  | rename x y E ih =>
    dsimp only [scheme_rename]; by_cases h : x ∈ E.scheme ∧ y ∉ E.scheme
    · rw [eval_rename_of_mem M₁.toStructure h.1 h.2,
        eval_rename_of_mem M₂.toStructure h.1 h.2, liftRel_relRename, liftRel_relRename, ih]
    · rw [eval_rename_of_not_mem M₁.toStructure h, eval_rename_of_not_mem M₂.toStructure h]
      exact Set.ext fun _ ↦ ⟨fun ⟨_, hm, _⟩ ↦ hm.elim, fun ⟨_, hm, _⟩ ↦ hm.elim⟩

/-- No relational expression is semantically equivalent to the negation `¬r(x₁, …, xₙ)` of a
positive-arity relation atom. -/
theorem not_semEquivFormula_not_rel {r : R} (hr : 0 < δ r) (args : Fin (δ r) → X)
    (E : RelExpr sch) : ¬ E.SemEquivFormula (.not (.rel r args)) := by
  classical
  intro hEq
  let interp₀ : ∀ r' : R, Set (Fin (δ r') → Bool) :=
    fun r' ↦ if r' = r then {fun _ ↦ false} else ∅
  let M₁ : Database R δ Bool :=
    { dom := {false}, dom_nonempty := Finset.singleton_nonempty false, interp := interp₀,
      interp_dom := fun _ t ht _ ↦ by
        simp only [interp₀] at ht; split_ifs at ht
        · simp [Set.mem_singleton_iff.mp ht]
        · exact ht.elim }
  let M₂ : Database R δ Bool :=
    { dom := {false, true}, dom_nonempty := ⟨false, by simp⟩, interp := interp₀,
      interp_dom := fun _ t _ i ↦ by cases t i <;> simp }
  have heval₁ : Formula.eval M₁.toStructure (.not (.rel r args)) = ∅ := by
    ext v; simp only [Formula.eval_not, Formula.eval_rel, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Database.mem_toStructure_interp, Set.mem_empty_iff_false, iff_false, not_not]
    have hv : (fun i ↦ (v (args i)).1) = fun _ ↦ false :=
      funext fun i ↦ Finset.mem_singleton.mp (v (args i)).2
    simp [M₁, interp₀, hv]
  have hE₁ : RelExpr.eval M₁.toStructure E = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ by
    let v : Valuation X M₁.dom :=
      fun x ↦ if hx : x ∈ E.scheme then t ⟨x, hx⟩ else ⟨false, by simp [M₁]⟩
    have hv : v ∈ imliEmbed (RelExpr.eval M₁.toStructure E) :=
      mem_imliEmbed.mpr ((show tupleRestrictUniv v = t by ext ⟨x, hx⟩; simp [v, hx]).symm ▸ ht)
    rw [hEq Bool M₁, heval₁] at hv; exact hv
  have hlift := liftRel_eval_eq_of_differOnlyInDomains E (M₁ := M₁) (M₂ := M₂)
    (Database.differOnlyInDomains_iff.mpr fun _ ↦ rfl)
  rw [hE₁, liftRel_empty, ← liftRel_empty M₂] at hlift
  have hE₂ : RelExpr.eval M₂.toStructure E = ∅ := (liftRel_inj M₂).mp hlift.symm
  let v₂ : Valuation X M₂.dom := fun _ ↦ ⟨true, by simp [M₂]⟩
  have hv₂ : v₂ ∈ Formula.eval M₂.toStructure (.not (.rel r args)) := by
    simp only [Formula.eval_not, Formula.eval_rel, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Database.mem_toStructure_interp, M₂, interp₀, ↓reduceIte, Set.mem_singleton_iff]
    exact fun hfun ↦ by have := congrFun hfun ⟨0, hr⟩; simp [v₂] at this
  rw [← hEq Bool M₂, hE₂] at hv₂; exact hv₂

/-- If a formula `φ` is semantically equivalent to a relational expression `E` whose scheme
covers `FV(φ)`, then `φ` is domain independent. -/
theorem isDomainIndependent_of_semEquivFormula {E : RelExpr sch} {φ : Formula R δ X}
    (hEq : E.SemEquivFormula φ) (hfv : φ.fv ⊆ E.scheme) : φ.IsDomainIndependent := by
  intro U M₁ M₂ hdiff
  rw [← hEq U M₁, ← hEq U M₂, valProj_imliEmbed hfv, valProj_imliEmbed hfv,
    liftRel_relProj, liftRel_relProj, liftRel_eval_eq_of_differOnlyInDomains E hdiff]

/-- Genuine-carrier counterexample showing that the guard `φ.fv ⊆ E.scheme` in
`isDomainIndependent_of_semEquivFormula` cannot be omitted: `DEE` (`scheme = ∅`) is
semantically equivalent to `x ≈ x` (`FV = {x}`), yet `x ≈ x` is not domain independent. -/
theorem not_isDomainIndependent_eq_self (x : X) :
    (dee : RelExpr sch).IsWellFormed ∧ (dee : RelExpr sch).SemEquivFormula (.eq x x) ∧
      ¬ (Formula.eq (R := R) (δ := δ) x x).IsDomainIndependent := by
  refine ⟨isWellFormed_dee, fun _ _ ↦ by ext v; simp, fun hdi ↦ ?_⟩
  let M₁ : Database R δ Bool :=
    { dom := {false}, dom_nonempty := Finset.singleton_nonempty false,
      interp := fun _ ↦ ∅, interp_dom := fun _ _ ht ↦ ht.elim }
  let M₂ : Database R δ Bool :=
    { dom := {false, true}, dom_nonempty := ⟨false, by simp⟩,
      interp := fun _ ↦ ∅, interp_dom := fun _ _ ht ↦ ht.elim }
  have heq := hdi Bool M₁ M₂ (Database.differOnlyInDomains_iff.mpr fun _ ↦ rfl)
  let φ : Formula R δ X := .eq x x
  have ht₂ : (fun _ : φ.fv ↦ true) ∈
      M₂.liftRel (Database.valProj φ.fv (Formula.eval M₂.toStructure φ)) :=
    (Database.mem_liftRel M₂).mpr ⟨fun _ ↦ ⟨true, by simp [M₂]⟩,
      Database.mem_valProj.mpr ⟨fun _ ↦ ⟨true, by simp [M₂]⟩, by simp [φ], rfl⟩, rfl⟩
  rw [← heq] at ht₂
  rcases (Database.mem_liftRel M₁).mp ht₂ with ⟨t₀, _, ht₀⟩
  have hx : x ∈ φ.fv := by simp [φ]
  have hval := congrFun ht₀ ⟨x, hx⟩
  simp [Finset.mem_singleton.mp (t₀ ⟨x, hx⟩).2] at hval

end DomainIndependence
end RelExpr

section ActiveDomainCompleteness
variable {R : Type*} {δ : R → ℕ} {X : Type*}

private theorem eval_equiv {M₁ M₂ : Type*} (st₁ : DBStructure R δ M₁)
    (st₂ : DBStructure R δ M₂) (e : M₁ ≃ M₂)
    (he : ∀ (r : R) (t : Fin (δ r) → M₁),
      (fun i ↦ e (t i)) ∈ st₂.interp r ↔ t ∈ st₁.interp r) :
    ∀ (φ : Formula R δ X) (v : Valuation X M₁),
      (fun x ↦ e (v x)) ∈ Formula.eval st₂ φ ↔ v ∈ Formula.eval st₁ φ
  | .verum, _ => by simp
  | .rel r args, v => by simp [he r (fun i ↦ v (args i))]
  | .eq x₁ x₂, v => by simp [e.injective.eq_iff]
  | .not φ, v => by simp [eval_equiv st₁ st₂ e he φ v]
  | .and φ ψ, v => by simp [eval_equiv st₁ st₂ e he φ v, eval_equiv st₁ st₂ e he ψ v]
  | .or φ ψ, v => by simp [eval_equiv st₁ st₂ e he φ v, eval_equiv st₁ st₂ e he ψ v]
  | .exists_ x φ, v => by
    simp only [Formula.eval_exists_, mem_cylOp]
    refine ⟨fun ⟨u₂, hu₂, hu₂v⟩ ↦ ⟨fun y ↦ e.symm (u₂ y), ?_, fun y hy ↦ by simp [hu₂v y hy]⟩,
      fun ⟨u₁, hu₁, hu₁v⟩ ↦ ⟨fun y ↦ e (u₁ y), (eval_equiv st₁ st₂ e he φ u₁).mpr hu₁,
        fun y hy ↦ congrArg e (hu₁v y hy)⟩⟩
    exact (eval_equiv st₁ st₂ e he φ _).mp
      ((funext fun _ ↦ e.apply_symm_apply _ : (fun y ↦ e (e.symm (u₂ y))) = u₂).symm ▸ hu₂)

private def mapEmbedDB {U₁ U₂ : Type*} (db : Database R δ U₁) (f : U₁ ↪ U₂) : Database R δ U₂ where
  dom := db.dom.map f
  dom_nonempty := let ⟨u, hu⟩ := db.dom_nonempty; ⟨f u, Finset.mem_map_of_mem f hu⟩
  interp r := (fun t i ↦ f (t i)) '' db.interp r
  interp_dom := by rintro r _ ⟨t, ht, rfl⟩ i; exact Finset.mem_map_of_mem f (db.interp_dom r t ht i)
private noncomputable def mapEmbedEquiv {U₁ U₂ : Type*} (db : Database R δ U₁) (f : U₁ ↪ U₂) :
    db.dom ≃ (mapEmbedDB db f).dom where
  toFun u := ⟨f u.1, Finset.mem_map_of_mem f u.2⟩
  invFun w :=
    ⟨Classical.choose (Finset.mem_map.mp w.2), (Classical.choose_spec (Finset.mem_map.mp w.2)).1⟩
  left_inv u := Subtype.ext <| f.injective <|
    (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem f u.2))).2
  right_inv w := Subtype.ext <| (Classical.choose_spec (Finset.mem_map.mp w.2)).2
private theorem eval_mapEmbedDB_iff {U₁ U₂ : Type*} (db : Database R δ U₁) (f : U₁ ↪ U₂)
    (φ : Formula R δ X) (v : Valuation X db.dom) :
    (fun x ↦ mapEmbedEquiv db f (v x)) ∈ Formula.eval (mapEmbedDB db f).toStructure φ ↔
      v ∈ Formula.eval db.toStructure φ := by
  refine eval_equiv db.toStructure (mapEmbedDB db f).toStructure (mapEmbedEquiv db f)
    (fun r t ↦ ?_) φ v
  simp only [Database.mem_toStructure_interp, mapEmbedDB]
  exact ⟨fun ⟨s, hs, hsf⟩ ↦ (funext fun i ↦ f.injective (congrFun hsf i)) ▸ hs,
    fun ht ↦ ⟨fun i ↦ (t i).1, ht, rfl⟩⟩
private theorem eval_mapEmbedDB_nonempty_iff {U₁ U₂ : Type*} (db : Database R δ U₁)
    (f : U₁ ↪ U₂) (φ : Formula R δ X) :
    (Formula.eval (mapEmbedDB db f).toStructure φ).Nonempty ↔
      (Formula.eval db.toStructure φ).Nonempty :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨fun x ↦ (mapEmbedEquiv db f).symm (w x),
      (eval_mapEmbedDB_iff db f φ _).mp (by simpa using hw)⟩,
    fun ⟨v, hv⟩ ↦ ⟨_, (eval_mapEmbedDB_iff db f φ v).mpr hv⟩⟩
private theorem interp_eq_empty_of_activeDomain_empty [Fintype R] {U : Type*}
    (db : Database R δ U) (hact : db.activeDomain = ∅) {r : R} (hr : 0 < δ r) :
    db.interp r = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ by
  have hmem := (Database.mem_activeDomain_iff db).mpr ⟨r, t, ht, ⟨0, hr⟩, rfl⟩
  rw [hact] at hmem; exact Finset.notMem_empty _ hmem
private theorem eval_eq_empty_of_activeDomain_empty_of_fv_nonempty [Fintype R] [DecidableEq X]
    {U : Type} (db : Database R δ U) {φ : Formula R δ X} (hφ : φ.IsDomainIndependent)
    (hne : φ.fv.Nonempty) (hact : db.activeDomain = ∅) :
    Formula.eval db.toStructure φ = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ by
  let f : U ↪ Option U := ⟨Option.some, Option.some_injective U⟩
  let M₁ := mapEmbedDB db f
  let M₂ : Database R δ (Option U) :=
    { dom := {none}, dom_nonempty := Finset.singleton_nonempty none, interp := M₁.interp,
      interp_dom := by
        rintro r _ ⟨t, ht, rfl⟩ i
        rw [interp_eq_empty_of_activeDomain_empty db hact (Nat.zero_lt_of_lt i.2)] at ht
        exact ht.elim }
  have hdi := hφ (Option U) M₁ M₂ (Database.differOnlyInDomains_iff.mpr fun _ ↦ rfl)
  let v₁ : Valuation X M₁.dom := fun x ↦ mapEmbedEquiv db f (v x)
  have ht₁ : (fun x : φ.fv ↦ (v₁ x.1).1) ∈
      M₁.liftRel (Database.valProj φ.fv (Formula.eval M₁.toStructure φ)) :=
    (Database.mem_liftRel M₁).mpr ⟨tupleRestrictUniv v₁,
      Database.mem_valProj.mpr ⟨v₁, (eval_mapEmbedDB_iff db f φ v).mpr hv, rfl⟩, rfl⟩
  rw [hdi] at ht₁; rcases (Database.mem_liftRel M₂).mp ht₁ with ⟨t₂, _, ht₂⟩
  obtain ⟨x₀, hx₀⟩ := hne; have hval := congrFun ht₂ ⟨x₀, hx₀⟩
  simp [v₁, mapEmbedEquiv, f, Finset.mem_singleton.mp (t₂ ⟨x₀, hx₀⟩).2] at hval

private def zeroAryDB [DecidableEq R] (P : Finset R) : Database R δ Unit where
  dom := {()}
  dom_nonempty := Finset.singleton_nonempty ()
  interp r := if δ r = 0 ∧ r ∈ P then Set.univ else ∅
  interp_dom := fun _ _ _ _ ↦ Finset.mem_singleton_self ()
private def zeroAryMintermFormula [DecidableEq R] (sch : DBScheme R δ X) (P : Finset R) :
    List R → Formula R δ X
  | [] => .verum
  | r :: rs =>
    .and (if r ∈ P then .rel r (sch.vars r) else .and .verum (.not (.rel r (sch.vars r))))
      (zeroAryMintermFormula sch P rs)
private theorem zeroAryMintermFormula_spec [DecidableEq R] [DecidableEq X]
    (sch : DBScheme R δ X) (P : Finset R) :
    ∀ (L : List R), (∀ r ∈ L, δ r = 0) →
      Formula.IsNormalized sch (zeroAryMintermFormula sch P L) ∧
        (zeroAryMintermFormula sch P L).fv = ∅ ∧
        ∀ {U : Type} (db : Database R δ U) (v : Valuation X db.dom),
          v ∈ Formula.eval db.toStructure (zeroAryMintermFormula sch P L) ↔
            ∀ r ∈ L, (r ∈ P ↔ (db.interp r).Nonempty)
  | [], _ => ⟨.verum, by simp [zeroAryMintermFormula], fun _ _ ↦ by simp [zeroAryMintermFormula]⟩
  | r :: rs, hL => by
    have hr : δ r = 0 := hL r List.mem_cons_self
    rcases zeroAryMintermFormula_spec sch P rs
      (fun r' hr' ↦ hL r' (List.mem_cons_of_mem _ hr')) with ⟨hnormT, hfvT, hevalT⟩
    have hfv_rel : (Formula.rel r (sch.vars r)).fv = ∅ := by
      ext z; simp only [Formula.fv_rel, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists]
      exact fun i ↦ (Nat.not_lt_zero i.1 (hr ▸ i.2)).elim
    have hrel_eval : ∀ {U : Type} (db : Database R δ U) (v : Valuation X db.dom),
        (fun i ↦ (v (sch.vars r i)).1) ∈ db.interp r ↔ (db.interp r).Nonempty :=
      fun db v ↦ ⟨fun ht ↦ ⟨_, ht⟩, fun ⟨t₀, ht₀⟩ ↦
        (funext fun i ↦ (Nat.not_lt_zero i.1 (hr ▸ i.2)).elim :
          (fun i ↦ (v (sch.vars r i)).1) = t₀) ▸ ht₀⟩
    dsimp only [zeroAryMintermFormula]; split_ifs with hrP
    · exact ⟨.and (.rel r) hnormT, by simp [hfv_rel, hfvT],
        fun db v ↦ by simp [hrel_eval db v, hevalT db v, hrP]⟩
    · exact ⟨.and (.and_not .verum (.rel r) (by simp [hfv_rel])) hnormT, by simp [hfv_rel, hfvT],
        fun db v ↦ by simp [hrel_eval db v, hevalT db v, hrP]⟩
private def orFormulaList (α₀ : Formula R δ X) : List (Formula R δ X) → Formula R δ X
  | [] => α₀
  | α :: αs => .or α (orFormulaList α₀ αs)
private theorem orFormulaList_spec [DecidableEq X] (sch : DBScheme R δ X) (S : Finset X)
    {α₀ : Formula R δ X} (hnorm₀ : Formula.IsNormalized sch α₀) (hfv₀ : α₀.fv = S) :
    ∀ (αs : List (Formula R δ X)), (∀ α ∈ αs, Formula.IsNormalized sch α ∧ α.fv = S) →
      Formula.IsNormalized sch (orFormulaList α₀ αs) ∧ (orFormulaList α₀ αs).fv = S ∧
        ∀ {M : Type*} (st : DBStructure R δ M) (v : Valuation X M),
          v ∈ Formula.eval st (orFormulaList α₀ αs) ↔
            v ∈ Formula.eval st α₀ ∨ ∃ α ∈ αs, v ∈ Formula.eval st α
  | [], _ => ⟨hnorm₀, hfv₀, fun _ _ ↦ by simp [orFormulaList]⟩
  | α :: αs, hαs => by
    rcases hαs α List.mem_cons_self with ⟨hnormα, hfvα⟩
    rcases orFormulaList_spec sch S hnorm₀ hfv₀ αs
      (fun α' hα' ↦ hαs α' (List.mem_cons_of_mem _ hα')) with ⟨hnormT, hfvT, hevalT⟩
    exact ⟨.or hnormα hnormT (hfvα.trans hfvT.symm), by simp [orFormulaList, hfvα, hfvT],
      fun st v ↦ by simp [orFormulaList, hevalT st v]; tauto⟩

private theorem exists_zeroArySentenceFormula [Fintype R] [DecidableEq X]
    (sch : DBScheme R δ X) {φ : Formula R δ X} (hφ : φ.IsDomainIndependent) (hfv : φ.fv = ∅) :
    ∃ ψ : Formula R δ X, Formula.IsNormalized sch ψ ∧ ψ.fv = ∅ ∧
      ∀ (U : Type) (db : Database R δ U), db.activeDomain = ∅ →
        Formula.eval db.toStructure ψ = Formula.eval db.toStructure φ := by
  classical
  let R₀ : Finset R := Finset.univ.filter fun r ↦ δ r = 0
  let good : Finset (Finset R) :=
    R₀.powerset.filter fun P ↦ (Formula.eval (zeroAryDB (δ := δ) P).toStructure φ).Nonempty
  have hR₀_zero : ∀ r ∈ R₀.toList, δ r = 0 := fun r hr ↦
    (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).2
  let αs := good.toList.map fun P ↦ zeroAryMintermFormula sch P R₀.toList
  have hαs : ∀ α ∈ αs, Formula.IsNormalized sch α ∧ α.fv = ∅ := fun α hα ↦ by
    rcases List.mem_map.mp hα with ⟨P, _, rfl⟩
    exact ⟨(zeroAryMintermFormula_spec sch P R₀.toList hR₀_zero).1,
      (zeroAryMintermFormula_spec sch P R₀.toList hR₀_zero).2.1⟩
  rcases orFormulaList_spec sch ∅ (.and_not .verum .verum rfl) (by simp) αs hαs with
    ⟨hnorm, hfv_out, heval_out⟩
  refine ⟨orFormulaList (.and .verum (.not .verum)) αs, hnorm, hfv_out, fun U db hact ↦ ?_⟩
  let P_db : Finset R := R₀.filter fun r ↦ (db.interp r).Nonempty
  let f₁ : U ↪ U ⊕ Unit := ⟨Sum.inl, Sum.inl_injective⟩
  let f₂ : Unit ↪ U ⊕ Unit := ⟨Sum.inr, Sum.inr_injective⟩
  have hdiff : Database.DifferOnlyInDomains (mapEmbedDB db f₁)
      (mapEmbedDB (zeroAryDB (δ := δ) P_db) f₂) := by
    refine Database.differOnlyInDomains_iff.mpr fun r ↦ ?_
    by_cases hr : δ r = 0
    · have hrR₀ : r ∈ R₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
      have hsubsing : ∀ a b : Fin (δ r) → U ⊕ Unit, a = b :=
        fun _ _ ↦ funext fun i ↦ (Nat.not_lt_zero i.1 (hr ▸ i.2)).elim
      by_cases hne : (db.interp r).Nonempty
      · have hrP : r ∈ P_db := Finset.mem_filter.mpr ⟨hrR₀, hne⟩
        obtain ⟨t₁, ht₁⟩ := hne
        have h₁ : (mapEmbedDB db f₁).interp r = Set.univ :=
          Set.eq_univ_of_forall fun _ ↦ ⟨t₁, ht₁, hsubsing _ _⟩
        have h₂ : (mapEmbedDB (zeroAryDB P_db) f₂).interp r = Set.univ :=
          Set.eq_univ_of_forall fun _ ↦ ⟨fun _ ↦ (), by simp [zeroAryDB, hr, hrP], hsubsing _ _⟩
        exact h₁.trans h₂.symm
      · have hrP : r ∉ P_db := fun hm ↦ hne (Finset.mem_filter.mp hm).2
        ext t; simp [mapEmbedDB, Set.not_nonempty_iff_eq_empty.mp hne, zeroAryDB, hrP]
    · ext t; simp [mapEmbedDB,
        interp_eq_empty_of_activeDomain_empty db hact (Nat.pos_of_ne_zero hr), zeroAryDB, hr]
  have hsat_iff : (Formula.eval db.toStructure φ).Nonempty ↔
      (Formula.eval (zeroAryDB (δ := δ) P_db).toStructure φ).Nonempty := by
    have hchar : ∀ {V : Type} (d : Database R δ V),
        (d.liftRel (Database.valProj φ.fv (Formula.eval d.toStructure φ))).Nonempty ↔
          (Formula.eval d.toStructure φ).Nonempty := fun d ↦
      ⟨fun ⟨_, _, ⟨v, hv, _⟩, _⟩ ↦ ⟨v, hv⟩,
        fun ⟨v, hv⟩ ↦ ⟨fun x ↦ (v x.1).1, tupleRestrictUniv v, ⟨v, hv, rfl⟩, rfl⟩⟩
    have hmid : (Formula.eval (mapEmbedDB db f₁).toStructure φ).Nonempty ↔
        (Formula.eval (mapEmbedDB (zeroAryDB P_db) f₂).toStructure φ).Nonempty := by
      rw [← hchar, hφ (U ⊕ Unit) _ _ hdiff, hchar]
    exact (eval_mapEmbedDB_nonempty_iff db f₁ φ).symm.trans
      (hmid.trans (eval_mapEmbedDB_nonempty_iff (zeroAryDB P_db) f₂ φ))
  ext v; rw [heval_out db.toStructure v]; simp only [Formula.eval_and, Formula.eval_verum,
    Formula.eval_not, Set.compl_univ, Set.inter_empty, Set.mem_empty_iff_false, false_or]
  by_cases hsat : (Formula.eval db.toStructure φ).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hsat
    have hv_φ : v ∈ Formula.eval db.toStructure φ :=
      (Formula.eval_mem_congr db.toStructure φ fun y hy ↦ by
        rw [hfv] at hy; exact (Finset.notMem_empty y hy).elim).mp hu₀
    simp only [hv_φ, iff_true]
    have hP_good : P_db ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hsat_iff.mp ⟨u₀, hu₀⟩⟩
    refine ⟨zeroAryMintermFormula sch P_db R₀.toList,
      List.mem_map.mpr ⟨P_db, Finset.mem_toList.mpr hP_good, rfl⟩, ?_⟩
    rw [(zeroAryMintermFormula_spec sch P_db R₀.toList hR₀_zero).2.2 db v]
    exact fun r hr ↦ by simp [P_db, Finset.mem_toList.mp hr]
  · simp only [Set.not_nonempty_iff_eq_empty.mp hsat, Set.mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro α hα hvα; rcases List.mem_map.mp hα with ⟨P, hP_list, rfl⟩
    have hP_good : P ∈ good := Finset.mem_toList.mp hP_list
    have hP_sub : P ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hP_good).1
    have hall := ((zeroAryMintermFormula_spec sch P R₀.toList hR₀_zero).2.2 db v).mp hvα
    have hPP : P = P_db := Finset.ext fun r ↦ by
      by_cases hr : r ∈ R₀
      · simpa [P_db, hr] using hall r (Finset.mem_toList.mpr hr)
      · exact ⟨fun hrP ↦ (hr (hP_sub hrP)).elim, fun hm ↦ (hr (Finset.mem_filter.mp hm).1).elim⟩
    subst hPP; exact hsat (hsat_iff.mpr (Finset.mem_filter.mp hP_good).2)

private theorem isNormalized_existsSet [LinearOrder X] {sch : DBScheme R δ X}
    (S : Finset X) {ψ : Formula R δ X} (hψ : Formula.IsNormalized sch ψ) :
    Formula.IsNormalized sch (Formula.existsSet S ψ) := by
  have hfold : ∀ L : List X, Formula.IsNormalized sch (L.foldr Formula.exists_ ψ) := fun L ↦ by
    induction L with
    | nil => exact hψ
    | cons a L ih => exact .exists_ a ih
  exact hfold (S.sort (· ≤ ·))
private theorem exists_colFormula [LinearOrder X] (sch : DBScheme R δ X) (r : R)
    (i : Fin (δ r)) (z : X) :
    ∃ α : Formula R δ X, Formula.IsNormalized sch α ∧ α.fv = {z} ∧
      ∀ {U : Type} (db : Database R δ U) (v : Valuation X db.dom),
        v ∈ Formula.eval db.toStructure α ↔ ∃ s ∈ db.interp r, s i = (v z).1 := by
  let x_i := sch.vars r i
  let F := (Formula.rel (δ := δ) r (sch.vars r)).fv
  have hx_F : x_i ∈ F := by simp [F, x_i, Finset.mem_image_of_mem (sch.vars r) (Finset.mem_univ i)]
  let φ₁ := Formula.existsSet (F.erase x_i) (.rel r (sch.vars r))
  have hnorm₁ : Formula.IsNormalized sch φ₁ := isNormalized_existsSet _ (.rel r)
  have hfv₁_eq : φ₁.fv = {x_i} := by
    change (Formula.existsSet (F.erase x_i) (.rel r (sch.vars r))).fv = {x_i}
    rw [Formula.fv_existsSet]; exact sdiff_erase_singleton hx_F
  have heval₁_iff : ∀ {U : Type} (db : Database R δ U) (v : Valuation X db.dom),
      v ∈ Formula.eval db.toStructure φ₁ ↔ ∃ s ∈ db.interp r, s i = (v x_i).1 := by
    intro U db v
    simp only [φ₁, Formula.eval_existsSet, mem_cylOpSet_iff, agreeOutsideSet_iff]
    refine ⟨fun ⟨u, hu, huv⟩ ↦ ⟨fun j ↦ (u (sch.vars r j)).1, hu,
        congrArg Subtype.val (huv x_i (by simp))⟩, ?_⟩
    rintro ⟨s, hs, hsi⟩; classical
    let u : Valuation X db.dom := fun w ↦
      if hw : ∃ j, sch.vars r j = w then ⟨s (Classical.choose hw), db.interp_dom r s hs _⟩
      else v w
    have hu_var : ∀ j, (u (sch.vars r j)).1 = s j := fun j ↦ by
      dsimp only [u]; split_ifs with hw
      · exact congrArg s ((sch.vars r).injective (Classical.choose_spec hw))
      · exact (hw ⟨j, rfl⟩).elim
    refine ⟨u, ?_, fun w hw ↦ ?_⟩
    · simp only [Formula.eval_rel, Set.mem_ofPred_eq, Database.mem_toStructure_interp]
      exact (funext hu_var).symm ▸ hs
    · by_cases hwx : w = x_i
      · subst hwx; exact Subtype.ext ((hu_var i).trans hsi)
      · have hnot : ¬ ∃ j, sch.vars r j = w := fun ⟨j, hj⟩ ↦ hw (Finset.mem_erase.mpr
          ⟨hwx, hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
        dsimp only [u]; exact dite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  by_cases hzx : z = x_i
  · subst hzx; exact ⟨φ₁, hnorm₁, hfv₁_eq, fun db v ↦ heval₁_iff db v⟩
  · refine ⟨Formula.substVar φ₁ x_i z,
      Formula.substVar_def φ₁ x_i z ▸ .exists_ x_i (.and_eq hnorm₁ (by simp [hfv₁_eq])),
      by rw [Formula.fv_substVar, erase_union_pair_eq _ x_i z hzx, hfv₁_eq]; simp, fun db v ↦ ?_⟩
    rw [Formula.eval_substVar_eq_of_ne db.toStructure _ (Ne.symm hzx), heval₁_iff db,
      Function.update_self]
private theorem exists_activeDomVarFormula [Fintype R] [LinearOrder X]
    (sch : DBScheme R δ X) (r₀ : R) (hr₀ : 0 < δ r₀) (z : X) :
    ∃ α : Formula R δ X, Formula.IsNormalized sch α ∧ α.fv = {z} ∧
      ∀ {U : Type} (db : Database R δ U) (v : Valuation X db.dom),
        v ∈ Formula.eval db.toStructure α ↔ (v z).1 ∈ db.activeDomain := by
  choose col hcol using fun (p : Σ r : R, Fin (δ r)) ↦ exists_colFormula sch p.1 p.2 z
  let αs := (Finset.univ : Finset (Σ r : R, Fin (δ r))).toList.map col
  have hαs : ∀ α ∈ αs, Formula.IsNormalized sch α ∧ α.fv = {z} := fun α hα ↦ by
    rcases List.mem_map.mp hα with ⟨p, _, rfl⟩; exact ⟨(hcol p).1, (hcol p).2.1⟩
  rcases orFormulaList_spec sch {z} (hcol ⟨r₀, ⟨0, hr₀⟩⟩).1 (hcol ⟨r₀, ⟨0, hr₀⟩⟩).2.1 αs hαs with
    ⟨hnorm, hfv, heval⟩
  refine ⟨orFormulaList (col ⟨r₀, ⟨0, hr₀⟩⟩) αs, hnorm, hfv, fun db v ↦ ?_⟩
  rw [heval db.toStructure v, (hcol ⟨r₀, ⟨0, hr₀⟩⟩).2.2 db v, Database.mem_activeDomain_iff]
  refine ⟨?_, fun ⟨r, s, hs, i, hsi⟩ ↦ Or.inr ⟨col ⟨r, i⟩,
    List.mem_map.mpr ⟨⟨r, i⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
    ((hcol ⟨r, i⟩).2.2 db v).mpr ⟨s, hs, hsi⟩⟩⟩
  rintro (⟨s, hs, hsi⟩ | ⟨α, hα, hvα⟩)
  · exact ⟨r₀, s, hs, ⟨0, hr₀⟩, hsi⟩
  · rcases List.mem_map.mp hα with ⟨p, _, rfl⟩
    rcases ((hcol p).2.2 db v).mp hvα with ⟨s, hs, hsi⟩
    exact ⟨p.1, s, hs, p.2, hsi⟩
private theorem exists_activeDomSetFormula [Fintype R] [LinearOrder X]
    (sch : DBScheme R δ X) (r₀ : R) (hr₀ : 0 < δ r₀) (S : Finset X) :
    ∃ α : Formula R δ X, Formula.IsNormalized sch α ∧ α.fv = S ∧
      ∀ {U : Type} (db : Database R δ U),
        Formula.eval db.toStructure α = {v | ∀ z ∈ S, (v z).1 ∈ db.activeDomain} := by
  choose varF hvarF using exists_activeDomVarFormula sch r₀ hr₀
  let step := fun z (acc : Formula R δ X) ↦ Formula.and (varF z) acc
  have hlist : ∀ L : List X, Formula.IsNormalized sch (L.foldr step .verum) ∧
      (L.foldr step .verum).fv = L.toFinset ∧
      ∀ {U : Type} (db : Database R δ U),
        Formula.eval db.toStructure (L.foldr step .verum) =
          {v | ∀ z ∈ L, (v z).1 ∈ db.activeDomain} := fun L ↦ by
    induction L with
    | nil => exact ⟨.verum, by simp, fun _ ↦ by ext v; simp⟩
    | cons z zs ih =>
      exact ⟨.and (hvarF z).1 ih.1, by simp [step, (hvarF z).2.1, ih.2.1],
        fun db ↦ by ext v; simp [step, (hvarF z).2.2 db v, ih.2.2 db]⟩
  rcases hlist (S.sort (· ≤ ·)) with ⟨hnorm, hfv, heval⟩
  exact ⟨_, hnorm, by simpa using hfv, fun db ↦ by rw [heval db]; ext v; simp⟩
private theorem exists_normalized_of_activeDomain_eq_dom
    [Fintype R] [Fintype X] [LinearOrder X]
    (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    (r₀ : R) (hr₀ : 0 < δ r₀) (φ : Formula R δ X) :
    ∃ ψ : Formula R δ X, Formula.IsNormalized sch ψ ∧ ψ.fv = φ.fv ∧
      ∀ {U : Type} (db : Database R δ U), db.activeDomain = db.dom →
        Formula.eval db.toStructure ψ = Formula.eval db.toStructure φ := by
  induction φ with
  | verum => exact ⟨.verum, .verum, rfl, fun _ _ ↦ rfl⟩
  | rel r args =>
    exact ⟨sch.renameAtom r args, sch.isNormalized_renameAtom args (hvars r),
      (sch.fv_renameAtom args (hvars r)).trans (Formula.fv_rel r args).symm,
      fun db _ ↦ sch.eval_renameAtom db.toStructure r args⟩
  | eq x₁ x₂ =>
    rcases exists_activeDomSetFormula sch r₀ hr₀ {x₁, x₂} with ⟨α, hnormA, hfvA, hevalA⟩
    exact ⟨.and α (.eq x₁ x₂), .and_eq hnormA (by simp [hfvA]), by simp [hfvA],
      fun db hact ↦ by ext v; simp [hevalA db, hact]⟩
  | not φ ih =>
    rcases ih with ⟨ψ, hnorm, hfv, heval⟩
    rcases exists_activeDomSetFormula sch r₀ hr₀ φ.fv with ⟨α, hnormA, hfvA, hevalA⟩
    exact ⟨.and α (.not ψ), .and_not hnormA hnorm (hfvA.trans hfv.symm), by simp [hfvA, hfv],
      fun db hact ↦ by ext v; simp [hevalA db, heval db hact, hact]⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨ψ₁, hnorm₁, hfv₁, heval₁⟩; rcases ih₂ with ⟨ψ₂, hnorm₂, hfv₂, heval₂⟩
    exact ⟨.and ψ₁ ψ₂, .and hnorm₁ hnorm₂, by simp [hfv₁, hfv₂],
      fun db hact ↦ by simp [heval₁ db hact, heval₂ db hact]⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨ψ₁, hnorm₁, hfv₁, heval₁⟩; rcases ih₂ with ⟨ψ₂, hnorm₂, hfv₂, heval₂⟩
    rcases exists_activeDomSetFormula sch r₀ hr₀ φ₂.fv with ⟨α₂, hnormA₂, hfvA₂, hevalA₂⟩
    rcases exists_activeDomSetFormula sch r₀ hr₀ φ₁.fv with ⟨α₁, hnormA₁, hfvA₁, hevalA₁⟩
    exact ⟨.or (.and ψ₁ α₂) (.and α₁ ψ₂),
      .or (.and hnorm₁ hnormA₂) (.and hnormA₁ hnorm₂) (by simp [hfv₁, hfv₂, hfvA₁, hfvA₂]),
      by simp [hfv₁, hfv₂, hfvA₁, hfvA₂],
      fun db hact ↦ by ext v; simp [heval₁ db hact, heval₂ db hact, hevalA₁ db, hevalA₂ db, hact]⟩
  | exists_ x φ ih =>
    rcases ih with ⟨ψ, hnorm, hfv, heval⟩
    exact ⟨.exists_ x ψ, .exists_ x hnorm, by simp [hfv], fun db hact ↦ by simp [heval db hact]⟩
private theorem eval_eq_of_activeDomain_nonempty [Fintype R] [LinearOrder X]
    {sch : DBScheme R δ X} {φ ψ : Formula R δ X} (hφ : φ.IsDomainIndependent)
    (hnorm : Formula.IsNormalized sch ψ) (hfv : ψ.fv = φ.fv)
    (heval : ∀ {U : Type} (db : Database R δ U), db.activeDomain = db.dom →
      Formula.eval db.toStructure ψ = Formula.eval db.toStructure φ)
    {U : Type} (db : Database R δ U) (hne : db.activeDomain.Nonempty) :
    Formula.eval db.toStructure ψ = Formula.eval db.toStructure φ := by
  let dbA : Database R δ U :=
    { dom := db.activeDomain, dom_nonempty := hne, interp := db.interp,
      interp_dom := fun r t ht i ↦ (Database.mem_activeDomain_iff db).mpr ⟨r, t, ht, i, rfl⟩ }
  have : Nonempty dbA.dom := hne.to_subtype
  have hdiff : Database.DifferOnlyInDomains dbA db :=
    Database.differOnlyInDomains_iff.mpr fun _ ↦ rfl
  have hactA : dbA.activeDomain = dbA.dom :=
    Finset.Subset.antisymm (Database.activeDomain_subset_dom dbA) fun u hu ↦ by
      obtain ⟨r, t, ht, i, rfl⟩ := (Database.mem_activeDomain_iff db).mp hu
      exact (Database.mem_activeDomain_iff dbA).mpr ⟨r, t, ht, i, rfl⟩
  let E := normToRelExpr sch ψ
  have hsub : φ.fv ⊆ E.scheme := ((scheme_normToRelExpr hnorm).trans hfv).symm.subset
  have hE_db := imliEmbed_eval_normToRelExpr db.toStructure hnorm
  have hE_dbA := (imliEmbed_eval_normToRelExpr dbA.toStructure hnorm).trans (heval dbA hactA)
  have hproj_lift : db.liftRel (Database.valProj φ.fv (Formula.eval db.toStructure ψ)) =
      db.liftRel (Database.valProj φ.fv (Formula.eval db.toStructure φ)) := by
    rw [← hE_db, valProj_imliEmbed hsub, liftRel_relProj,
      ← RelExpr.liftRel_eval_eq_of_differOnlyInDomains E hdiff,
      ← liftRel_relProj, ← valProj_imliEmbed hsub, hE_dbA, hφ U dbA db hdiff]
  have hproj_eq := (liftRel_inj db).mp hproj_lift
  ext v
  have hcongr : ∀ χ : Formula R δ X, χ.fv = φ.fv →
      (v ∈ Formula.eval db.toStructure χ ↔
        tupleRestrictUniv v ∈ Database.valProj φ.fv (Formula.eval db.toStructure χ)) :=
    fun χ hχ ↦ ⟨fun hv ↦ Database.mem_valProj.mpr ⟨v, hv, rfl⟩, fun hm ↦ by
      rcases Database.mem_valProj.mp hm with ⟨u, hu, huv⟩
      exact (Formula.eval_mem_congr db.toStructure χ
        fun z hz ↦ congrFun huv ⟨z, hχ ▸ hz⟩).mp hu⟩
  rw [hcongr ψ hfv, hproj_eq, ← hcongr φ rfl]
end ActiveDomainCompleteness

namespace Formula
variable {R : Type*} {δ : R → ℕ} {X : Type*}

/-- Every domain-independent formula `φ` over `(R, δ, X)` (when `X` has at least `3 * δ r`
variables for each `r : R`) is semantically equivalent to a well-formed relational expression. -/
theorem exists_semEquivFormula_of_isDomainIndependent
    [Finite R] [Fintype X] [LinearOrder X]
    (sch : DBScheme R δ X) (hvars : ∀ r : R, 3 * δ r ≤ Fintype.card X)
    {φ : Formula R δ X} (hφ : φ.IsDomainIndependent) :
    ∃ E : RelExpr sch, E.IsWellFormed ∧ E.SemEquivFormula φ := by
  cases nonempty_fintype R
  by_cases hpos : ∃ r₀ : R, 0 < δ r₀
  · obtain ⟨r₀, hr₀⟩ := hpos
    rcases exists_normalized_of_activeDomain_eq_dom sch hvars r₀ hr₀ φ with
      ⟨ψ₀, hnorm₀, hfv₀, heval₀⟩
    by_cases hfv : φ.fv.Nonempty
    · rcases exists_activeDomSetFormula sch r₀ hr₀ φ.fv with ⟨αA, hnormA, _, hevalA⟩
      have hnormψ : IsNormalized sch (.and αA ψ₀) := .and hnormA hnorm₀
      refine ⟨normToRelExpr sch (.and αA ψ₀), isWellFormed_normToRelExpr hnormψ, fun U db ↦ ?_⟩
      rw [imliEmbed_eval_normToRelExpr db.toStructure hnormψ, eval_and, hevalA db]
      by_cases hact : db.activeDomain.Nonempty
      · rw [eval_eq_of_activeDomain_nonempty hφ hnorm₀ hfv₀ heval₀ db hact]
        let dbA : Database R δ U :=
          { dom := db.activeDomain, dom_nonempty := hact, interp := db.interp,
            interp_dom := fun r t ht i ↦
              (Database.mem_activeDomain_iff db).mpr ⟨r, t, ht, i, rfl⟩ }
        refine Set.Subset.antisymm Set.inter_subset_right fun v hv ↦ ⟨fun z hz ↦ ?_, hv⟩
        have hdi := hφ U db dbA (Database.differOnlyInDomains_iff.mpr fun _ ↦ rfl)
        have ht : (fun x : φ.fv ↦ (v x.1).1) ∈
            db.liftRel (Database.valProj φ.fv (Formula.eval db.toStructure φ)) :=
          (Database.mem_liftRel db).mpr
            ⟨tupleRestrictUniv v, Database.mem_valProj.mpr ⟨v, hv, rfl⟩, rfl⟩
        rw [hdi] at ht; rcases (Database.mem_liftRel dbA).mp ht with ⟨t₀, _, ht₀⟩
        exact (congrFun ht₀ ⟨z, hz⟩) ▸ (t₀ ⟨z, hz⟩).2
      · have hact_emp : db.activeDomain = ∅ := Finset.not_nonempty_iff_eq_empty.mp hact
        rw [eval_eq_empty_of_activeDomain_empty_of_fv_nonempty db hφ hfv hact_emp]
        obtain ⟨z₀, hz₀⟩ := hfv
        ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hact_emp, Finset.notMem_empty,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hall _ ↦ hall z₀ hz₀
    · have hfv_emp : φ.fv = ∅ := Finset.not_nonempty_iff_eq_empty.mp hfv
      let x₀ := sch.vars r₀ ⟨0, hr₀⟩
      rcases exists_activeDomVarFormula sch r₀ hr₀ x₀ with ⟨αV, hnormV, hfvV, hevalV⟩
      rcases exists_zeroArySentenceFormula sch hφ hfv_emp with ⟨ψZ, hnormZ, hfvZ, hevalZ⟩
      let α_ne : Formula R δ X := .exists_ x₀ αV
      have hnorm_ne : IsNormalized sch α_ne := .exists_ x₀ hnormV
      have hfv_ne : α_ne.fv = ∅ := by simp [α_ne, hfvV]
      let ψ : Formula R δ X := .or (.and α_ne ψ₀) (.and (.and .verum (.not α_ne)) ψZ)
      have hnormψ : IsNormalized sch ψ :=
        .or (.and hnorm_ne hnorm₀) (.and (.and_not .verum hnorm_ne (by simp [hfv_ne])) hnormZ)
          (by simp [hfv_ne, hfv₀, hfv_emp, hfvZ])
      refine ⟨normToRelExpr sch ψ, isWellFormed_normToRelExpr hnormψ, fun U db ↦ ?_⟩
      rw [imliEmbed_eval_normToRelExpr db.toStructure hnormψ]
      by_cases hact : db.activeDomain.Nonempty
      · have hne_univ : Formula.eval db.toStructure α_ne = Set.univ := by
          obtain ⟨u, hu⟩ := hact
          refine Set.eq_univ_of_forall fun v ↦ ?_
          simp only [α_ne, eval_exists_, mem_cylOp]
          exact ⟨Function.update v x₀ ⟨u, Database.activeDomain_subset_dom db hu⟩,
            (hevalV db _).mpr (by simp [hu]), fun y hy ↦ by simp [hy]⟩
        simp [ψ, hne_univ, eval_eq_of_activeDomain_nonempty hφ hnorm₀ hfv₀ heval₀ db hact]
      · have hact_emp : db.activeDomain = ∅ := Finset.not_nonempty_iff_eq_empty.mp hact
        have hne_emp : Formula.eval db.toStructure α_ne = ∅ := by
          ext v; simp [α_ne, mem_cylOp, hevalV db, hact_emp]
        simp [ψ, hne_emp, hevalZ U db hact_emp]
  · have hall_zero : ∀ r : R, δ r = 0 := fun r ↦
      Nat.eq_zero_of_not_pos fun hr ↦ hpos ⟨r, hr⟩
    have hact_all : ∀ (U : Type) (db : Database R δ U), db.activeDomain = ∅ := fun U db ↦ by
      ext u; simp only [Database.mem_activeDomain_iff, Finset.notMem_empty, iff_false,
        not_exists, not_and]
      exact fun r _ _ i ↦ (Nat.not_lt_zero i.1 (hall_zero r ▸ i.2)).elim
    by_cases hfv : φ.fv.Nonempty
    · refine ⟨.diff .dee .dee, RelExpr.isWellFormed_diff_iff.mpr
          ⟨RelExpr.isWellFormed_dee, RelExpr.isWellFormed_dee, rfl⟩, fun U db ↦ ?_⟩
      rw [RelExpr.imliEmbed_eval_diff db.toStructure rfl,
        eval_eq_empty_of_activeDomain_empty_of_fv_nonempty db hφ hfv (hact_all U db)]
      simp
    · rcases exists_zeroArySentenceFormula sch hφ (Finset.not_nonempty_iff_eq_empty.mp hfv) with
        ⟨ψZ, hnormZ, _, hevalZ⟩
      exact ⟨normToRelExpr sch ψZ, isWellFormed_normToRelExpr hnormZ, fun U db ↦
        (imliEmbed_eval_normToRelExpr db.toStructure hnormZ).trans
          (hevalZ U db (hact_all U db))⟩

end Formula
end Papers.arxiv_2603_15099
