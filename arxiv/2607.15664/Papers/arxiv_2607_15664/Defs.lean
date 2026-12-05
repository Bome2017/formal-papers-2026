module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Gorbunov, Mikhail Rybakov, "Semantics
   for the minimal well-determined logic", arXiv:2607.15664, https://arxiv.org/abs/2607.15664v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_15664/README.md.
-/

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Minimal Well-Determined Logic: Syntax, Conjunctive Trees, and Hilbert Calculi

This module defines the conjunctive-implicative formula syntax `WFormula`, propositional
substitutions, classical two-valued truth evaluations and tautologies, elementary conjuncts
$K(\varphi)$ and $K(\Gamma)$, tree-shaped multiple conjunctions $\Gamma^\ast_\wedge$, canonical
finite conjunctions $\bigwedge \Gamma$, and the inductive derivability relations `DerivesW`,
`DerivesW'`, and `DerivesWPlusMP`.

## Main declarations

- `Papers.arxiv_2607_15664.WFormula`: conjunctive-implicative propositional formulas over
  variables `α`, with `WFormula.size`, `WFormula.varList`, `WFormula.varSet`, and
  `WFormula.varFinset`.
- `Papers.arxiv_2607_15664.WSubst`, `Papers.arxiv_2607_15664.WFormula.subst`,
  `Papers.arxiv_2607_15664.IsInvariant`: substitutions and substitution invariance.
- `Papers.arxiv_2607_15664.WFormula.evalBool`,
  `Papers.arxiv_2607_15664.ClassicalTautologies`: classical Boolean evaluations and tautologies.
- `Papers.arxiv_2607_15664.WFormula.elemConj`, `Papers.arxiv_2607_15664.elemConjSet`,
  `Papers.arxiv_2607_15664.BuildsConj`, `Papers.arxiv_2607_15664.impConjSet`,
  `Papers.arxiv_2607_15664.bigConjList`, `Papers.arxiv_2607_15664.bigConj`: elementary
  conjuncts, multiple conjunctions $\Gamma^\ast_\wedge$, $[\Gamma \to \alpha_0]^\wedge$, and
  canonical conjunctions without repeated conjuncts.
- `Papers.arxiv_2607_15664.DerivesW`, `Papers.arxiv_2607_15664.DerivesW'`,
  `Papers.arxiv_2607_15664.logicW`, `Papers.arxiv_2607_15664.logicW'`,
  `Papers.arxiv_2607_15664.DerivesWPlusMP`: Hilbert calculi over $\mathcal{R}$,
  $\mathcal{R}' = \mathcal{R} \setminus \{(\mathit{MP})\}$, and $W + (\mathit{MP})$.

## Source correspondence

- `main-v9-eng-arXiv.tex`, `sec:2`: propositional formulas
  (`WFormula`), substitutions (`WSubst`, `WFormula.subst`), invariant sets (`IsInvariant`),
  multiple conjunctions (`BuildsConj`), and $[\Gamma \to \alpha_0]^\wedge$ (`impConjSet`).
- `sec:3`, `sec:4`: Hilbert calculi `DerivesW` / `logicW` and `DerivesW'` / `logicW'`, elementary
  conjuncts $K(\varphi)$ (`WFormula.elemConj`) and $K(\Gamma)$ (`elemConjSet`), and canonical
  conjunctions (`bigConj`).
- `sec:8` (lines 1505–1511): extension calculus `DerivesWPlusMP` for $W + (\mathit{MP})$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

universe u

/-! ### 1. Conjunctive-implicative syntax, substitutions, and classical tautologies -/

/-- Propositional formulas in the conjunctive-implicative signature `{∧, →}` over variable type
`α`. -/
inductive WFormula (α : Type u) : Type u
  /-- Atomic propositional variable. -/
  | var (a : α) : WFormula α
  /-- Binary conjunction `φ ∧ ψ`. -/
  | and (φ ψ : WFormula α) : WFormula α
  /-- Binary implication `φ → ψ`. -/
  | imp (φ ψ : WFormula α) : WFormula α
  deriving DecidableEq

namespace WFormula

section Syntax

variable {α : Type u}

/-- Syntactic node count of a conjunctive-implicative formula, always at least `1`. -/
def size : WFormula α → ℕ
  | var _ => 1
  | and φ ψ => φ.size + ψ.size + 1
  | imp φ ψ => φ.size + ψ.size + 1

lemma size_def (φ : WFormula α) :
    φ.size = match φ with
      | var _ => 1
      | and ψ χ => ψ.size + χ.size + 1
      | imp ψ χ => ψ.size + χ.size + 1 := by
  cases φ <;> rfl

@[simp, grind =] lemma size_var (a : α) : (var a).size = 1 := rfl
@[simp, grind =] lemma size_and (φ ψ : WFormula α) : (φ.and ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] lemma size_imp (φ ψ : WFormula α) : (φ.imp ψ).size = φ.size + ψ.size + 1 := rfl

/-- Every formula has strictly positive syntactic size. -/
theorem size_pos (φ : WFormula α) : 0 < φ.size := by induction φ <;> simp

/-- Left-to-right list of variable occurrences in a formula. -/
def varList : WFormula α → List α
  | var a => [a]
  | and φ ψ => φ.varList ++ ψ.varList
  | imp φ ψ => φ.varList ++ ψ.varList

lemma varList_def (φ : WFormula α) :
    φ.varList = match φ with
      | var a => [a]
      | and ψ χ => ψ.varList ++ χ.varList
      | imp ψ χ => ψ.varList ++ χ.varList := by
  cases φ <;> rfl

@[simp, grind =] lemma varList_var (a : α) : (var a).varList = [a] := rfl

@[simp, grind =]
lemma varList_and (φ ψ : WFormula α) : (φ.and ψ).varList = φ.varList ++ ψ.varList := rfl

@[simp, grind =]
lemma varList_imp (φ ψ : WFormula α) : (φ.imp ψ).varList = φ.varList ++ ψ.varList := rfl

/-- Set of propositional variables occurring in a formula. -/
def varSet : WFormula α → Set α
  | var a => {a}
  | and φ ψ => φ.varSet ∪ ψ.varSet
  | imp φ ψ => φ.varSet ∪ ψ.varSet

lemma varSet_def (φ : WFormula α) :
    φ.varSet = match φ with
      | var a => {a}
      | and ψ χ => ψ.varSet ∪ χ.varSet
      | imp ψ χ => ψ.varSet ∪ χ.varSet := by
  cases φ <;> rfl

@[simp, grind =] lemma varSet_var (a : α) : (var a).varSet = {a} := rfl
@[simp, grind =] lemma varSet_and (φ ψ : WFormula α) : (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
@[simp, grind =] lemma varSet_imp (φ ψ : WFormula α) : (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

@[simp, grind =]
lemma mem_varList_iff {a : α} {φ : WFormula α} : a ∈ φ.varList ↔ a ∈ φ.varSet := by
  induction φ <;> simp [*]

/-- Every conjunctive-implicative formula contains at least one variable occurrence. -/
theorem varList_nonempty (φ : WFormula α) : φ.varList ≠ [] := by
  induction φ <;> simp [*]

/-- The set of variables occurring in any formula is nonempty. -/
theorem varSet_nonempty (φ : WFormula α) : φ.varSet.Nonempty := by
  rcases List.exists_mem_of_ne_nil φ.varList (varList_nonempty φ) with ⟨a, ha⟩
  exact ⟨a, mem_varList_iff.mp ha⟩

end Syntax

section VarFinset

variable {α : Type u} [DecidableEq α]

/-- Finite set of propositional variables occurring in a formula. -/
def varFinset : WFormula α → Finset α
  | var a => {a}
  | and φ ψ => φ.varFinset ∪ ψ.varFinset
  | imp φ ψ => φ.varFinset ∪ ψ.varFinset

lemma varFinset_def (φ : WFormula α) :
    φ.varFinset = match φ with
      | var a => {a}
      | and ψ χ => ψ.varFinset ∪ χ.varFinset
      | imp ψ χ => ψ.varFinset ∪ χ.varFinset := by
  cases φ <;> rfl

@[simp, grind =] lemma varFinset_var (a : α) : (var a).varFinset = {a} := rfl

@[simp, grind =]
lemma varFinset_and (φ ψ : WFormula α) : (φ.and ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl

@[simp, grind =]
lemma varFinset_imp (φ ψ : WFormula α) : (φ.imp ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl

@[simp, grind =]
lemma coe_varFinset (φ : WFormula α) : (φ.varFinset : Set α) = φ.varSet := by
  induction φ <;> simp [*]

@[simp, grind =]
lemma mem_varFinset_iff {a : α} {φ : WFormula α} : a ∈ φ.varFinset ↔ a ∈ φ.varSet := by
  rw [← Finset.mem_coe, coe_varFinset]

end VarFinset

end WFormula

/-- A propositional substitution mapping variables to formulas. -/
abbrev WSubst (α : Type u) : Type u := α → WFormula α

namespace WFormula

section SubstAndEval

variable {α : Type u}

/-- Homomorphic extension of a substitution `ε` to all formulas. -/
def subst (ε : WSubst α) : WFormula α → WFormula α
  | var a => ε a
  | and φ ψ => (φ.subst ε).and (ψ.subst ε)
  | imp φ ψ => (φ.subst ε).imp (ψ.subst ε)

lemma subst_def (ε : WSubst α) (φ : WFormula α) :
    φ.subst ε = match φ with
      | var a => ε a
      | and ψ χ => (ψ.subst ε).and (χ.subst ε)
      | imp ψ χ => (ψ.subst ε).imp (χ.subst ε) := by
  cases φ <;> rfl

@[simp, grind =] lemma subst_var (ε : WSubst α) (a : α) : (var a).subst ε = ε a := rfl

@[simp, grind =]
lemma subst_and (ε : WSubst α) (φ ψ : WFormula α) :
    (φ.and ψ).subst ε = (φ.subst ε).and (ψ.subst ε) := rfl

@[simp, grind =]
lemma subst_imp (ε : WSubst α) (φ ψ : WFormula α) :
    (φ.imp ψ).subst ε = (φ.subst ε).imp (ψ.subst ε) := rfl

/-- Substituting `var` acts as the identity on formulas. -/
@[simp, grind =]
theorem subst_id (φ : WFormula α) : φ.subst var = φ := by induction φ <;> simp [*]

/-- Sequential substitution corresponds to substituting into the first substitution's images. -/
theorem subst_comp (ε₁ ε₂ : WSubst α) (φ : WFormula α) :
    (φ.subst ε₁).subst ε₂ = φ.subst (fun a ↦ (ε₁ a).subst ε₂) := by
  induction φ <;> simp [*]

/-- Substitution depends only on the values assigned to variables occurring in the formula. -/
theorem subst_eq_of_eqOn {ε₁ ε₂ : WSubst α} {φ : WFormula α} (h : Set.EqOn ε₁ ε₂ φ.varSet) :
    φ.subst ε₁ = φ.subst ε₂ := by
  induction φ with
  | var a => exact h (by simp)
  | and ψ χ ihψ ihχ =>
    simp [ihψ (h.mono Set.subset_union_left), ihχ (h.mono Set.subset_union_right)]
  | imp ψ χ ihψ ihχ =>
    simp [ihψ (h.mono Set.subset_union_left), ihχ (h.mono Set.subset_union_right)]

/-- Classical two-valued Boolean truth evaluation of a formula under valuation `v`. -/
def evalBool (v : α → Bool) : WFormula α → Bool
  | var a => v a
  | and φ ψ => φ.evalBool v && ψ.evalBool v
  | imp φ ψ => !φ.evalBool v || ψ.evalBool v

lemma evalBool_def (v : α → Bool) (φ : WFormula α) :
    φ.evalBool v = match φ with
      | var a => v a
      | and ψ χ => ψ.evalBool v && χ.evalBool v
      | imp ψ χ => !ψ.evalBool v || χ.evalBool v := by
  cases φ <;> rfl

@[simp, grind =] lemma evalBool_var (v : α → Bool) (a : α) : (var a).evalBool v = v a := rfl

@[simp, grind =]
lemma evalBool_and (v : α → Bool) (φ ψ : WFormula α) :
    (φ.and ψ).evalBool v = (φ.evalBool v && ψ.evalBool v) := rfl

@[simp, grind =]
lemma evalBool_imp (v : α → Bool) (φ ψ : WFormula α) :
    (φ.imp ψ).evalBool v = (!φ.evalBool v || ψ.evalBool v) := rfl

/-- Evaluating a substituted formula equals evaluating with the pulled-back Boolean valuation. -/
@[simp, grind =]
theorem evalBool_subst (v : α → Bool) (ε : WSubst α) (φ : WFormula α) :
    (φ.subst ε).evalBool v = φ.evalBool (fun a ↦ (ε a).evalBool v) := by
  induction φ <;> simp [*]

end SubstAndEval

end WFormula

section InvariantAndClassical

variable {α : Type u}

/-- A set of formulas is substitution-invariant if it is closed under all substitutions. -/
def IsInvariant (L : Set (WFormula α)) : Prop :=
  ∀ ε : WSubst α, WFormula.subst ε '' L ⊆ L

lemma isInvariant_def (L : Set (WFormula α)) :
    IsInvariant L = (∀ ε : WSubst α, WFormula.subst ε '' L ⊆ L) := rfl

@[simp, grind =]
lemma isInvariant_iff {L : Set (WFormula α)} :
    IsInvariant L ↔ ∀ (ε : WSubst α) {φ : WFormula α}, φ ∈ L → φ.subst ε ∈ L :=
  ⟨fun h ε _ hφ ↦ h ε ⟨_, hφ, rfl⟩, by rintro h ε _ ⟨φ, hφ, rfl⟩; exact h ε hφ⟩

/-- The set of classical conjunctive-implicative tautologies over variable type `α`. -/
def ClassicalTautologies (α : Type u) : Set (WFormula α) :=
  {φ | ∀ v : α → Bool, φ.evalBool v = true}

lemma classicalTautologies_def (α : Type u) :
    ClassicalTautologies α = {φ | ∀ v : α → Bool, φ.evalBool v = true} := rfl

@[simp, grind =]
lemma mem_classicalTautologies_iff {φ : WFormula α} :
    φ ∈ ClassicalTautologies α ↔ ∀ v : α → Bool, φ.evalBool v = true := Iff.rfl

/-- Classical tautologies form a substitution-invariant set of formulas. -/
theorem classicalTautologies_isInvariant : IsInvariant (ClassicalTautologies α) :=
  isInvariant_iff.mpr fun ε _ hφ v ↦ by rw [WFormula.evalBool_subst]; exact hφ _

/-- Every formula `φ → φ ∧ φ` (`Ax1`) is a classical tautology. -/
theorem classicalTautologies_ax1 (φ : WFormula α) :
    φ.imp (φ.and φ) ∈ ClassicalTautologies α := fun v ↦ by
  simp only [WFormula.evalBool_imp, WFormula.evalBool_and]; cases φ.evalBool v <;> rfl

/-- Every formula `φ ∧ ψ → ψ` (`Ax2`) is a classical tautology. -/
theorem classicalTautologies_ax2 (φ ψ : WFormula α) :
    (φ.and ψ).imp ψ ∈ ClassicalTautologies α := fun v ↦ by
  simp only [WFormula.evalBool_imp, WFormula.evalBool_and]
  cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl

/-- Classical tautologies are closed under transitivity of implication (`TR`). -/
theorem classicalTautologies_tr {φ ψ χ : WFormula α}
    (h₁ : φ.imp ψ ∈ ClassicalTautologies α) (h₂ : ψ.imp χ ∈ ClassicalTautologies α) :
    φ.imp χ ∈ ClassicalTautologies α := fun v ↦ by
  have hv₁ := h₁ v; have hv₂ := h₂ v
  simp only [WFormula.evalBool_imp] at hv₁ hv₂ ⊢
  revert hv₁ hv₂; cases φ.evalBool v <;> cases ψ.evalBool v <;> cases χ.evalBool v <;> decide

/-- Classical tautologies are closed under conjunction composition (`CM`). -/
theorem classicalTautologies_cm {φ₁ ψ₁ φ₂ ψ₂ : WFormula α}
    (h₁ : φ₁.imp ψ₁ ∈ ClassicalTautologies α) (h₂ : φ₂.imp ψ₂ ∈ ClassicalTautologies α) :
    (φ₁.and φ₂).imp (ψ₁.and ψ₂) ∈ ClassicalTautologies α := fun v ↦ by
  have hv₁ := h₁ v; have hv₂ := h₂ v
  simp only [WFormula.evalBool_imp, WFormula.evalBool_and] at hv₁ hv₂ ⊢
  revert hv₁ hv₂
  cases φ₁.evalBool v <;> cases ψ₁.evalBool v <;>
    cases φ₂.evalBool v <;> cases ψ₂.evalBool v <;> decide

/-- Classical tautologies are closed under adjunction (`AD`). -/
theorem classicalTautologies_ad {φ ψ : WFormula α}
    (h₁ : φ ∈ ClassicalTautologies α) (h₂ : ψ ∈ ClassicalTautologies α) :
    φ.and ψ ∈ ClassicalTautologies α :=
  fun v ↦ by simp [h₁ v, h₂ v]

/-- Classical tautologies are closed under conversion (`CV`). -/
theorem classicalTautologies_cv {φ ψ χ : WFormula α}
    (h₁ : φ ∈ ClassicalTautologies α) (h₂ : (φ.and ψ).imp χ ∈ ClassicalTautologies α) :
    ψ.imp χ ∈ ClassicalTautologies α := fun v ↦ by
  have hv₂ := h₂ v
  simpa only [WFormula.evalBool_imp, WFormula.evalBool_and, h₁ v, Bool.true_and] using hv₂

/-- Classical tautologies are closed under modus ponens (`MP`). -/
theorem classicalTautologies_mp {φ ψ : WFormula α}
    (h₁ : φ ∈ ClassicalTautologies α) (h₂ : φ.imp ψ ∈ ClassicalTautologies α) :
    ψ ∈ ClassicalTautologies α := fun v ↦ by
  have hv₂ := h₂ v
  simpa only [WFormula.evalBool_imp, h₁ v, Bool.not_true, Bool.false_or] using hv₂

/-- Classical tautologies are closed under extension of the antecedent (`EA`). -/
theorem classicalTautologies_ea {φ ψ χ : WFormula α}
    (h : φ.imp ψ ∈ ClassicalTautologies α) :
    (φ.and χ).imp ψ ∈ ClassicalTautologies α := fun v ↦ by
  have hv := h v
  simp only [WFormula.evalBool_imp, WFormula.evalBool_and] at hv ⊢
  revert hv; cases φ.evalBool v <;> cases ψ.evalBool v <;> cases χ.evalBool v <;> decide

/-- No atomic propositional variable is a classical tautology. -/
theorem var_notMem_classicalTautologies (a : α) :
    WFormula.var a ∉ ClassicalTautologies α := fun h ↦ by
  have hf := h (fun _ ↦ false); simp at hf

end InvariantAndClassical

/-! ### 2. Elementary conjuncts and multiple conjunctions -/

namespace WFormula

section ElemConj

variable {α : Type u} [DecidableEq α]

/-- The finite set $K(\varphi)$ of elementary (non-conjunctive) conjuncts of $\varphi$. -/
def elemConj : WFormula α → Finset (WFormula α)
  | var a => {var a}
  | imp α₀ β₀ => {imp α₀ β₀}
  | and α₀ β₀ => elemConj α₀ ∪ elemConj β₀

lemma elemConj_def (φ : WFormula α) :
    φ.elemConj = match φ with
      | var a => {var a}
      | imp α₀ β₀ => {imp α₀ β₀}
      | and α₀ β₀ => α₀.elemConj ∪ β₀.elemConj := by
  cases φ <;> rfl

@[simp, grind =] lemma elemConj_var (a : α) : (var a).elemConj = {var a} := rfl
@[simp, grind =] lemma elemConj_imp (α₀ β₀ : WFormula α) : (imp α₀ β₀).elemConj = {imp α₀ β₀} := rfl

@[simp, grind =]
lemma elemConj_and (α₀ β₀ : WFormula α) : (and α₀ β₀).elemConj = α₀.elemConj ∪ β₀.elemConj := rfl

/-- The set of elementary conjuncts of any formula is nonempty. -/
theorem elemConj_nonempty (φ : WFormula α) : φ.elemConj.Nonempty := by
  induction φ with
  | var _ => simp
  | imp _ _ => simp
  | and _ _ ih₁ _ => exact ih₁.mono Finset.subset_union_left

/-- No elementary conjunct of a formula is itself a conjunction. -/
theorem mem_elemConj_not_and {φ ψ : WFormula α} (h : ψ ∈ φ.elemConj) :
    ∀ α₀ β₀ : WFormula α, ψ ≠ α₀.and β₀ := by
  induction φ with
  | var a =>
    simp only [elemConj_var, Finset.mem_singleton] at h
    subst h
    intro _ _ hEq; cases hEq
  | imp γ δ =>
    simp only [elemConj_imp, Finset.mem_singleton] at h
    subst h
    intro _ _ hEq; cases hEq
  | and _ _ ih₁ ih₂ =>
    simp only [elemConj_and, Finset.mem_union] at h
    exact h.elim ih₁ ih₂

end ElemConj

end WFormula

section BigConj

variable {α : Type u}

/-- Right-associated conjunction of a nonempty list of formulas. -/
def bigConjList : (l : List (WFormula α)) → l ≠ [] → WFormula α
  | [φ], _ => φ
  | φ :: ψ :: tl, _ => φ.and (bigConjList (ψ :: tl) (List.cons_ne_nil ψ tl))

lemma bigConjList_def (l : List (WFormula α)) (hl : l ≠ []) :
    bigConjList l hl = match l with
      | [φ] => φ
      | φ :: ψ :: tl => φ.and (bigConjList (ψ :: tl) (List.cons_ne_nil ψ tl)) := by
  cases l with
  | nil => contradiction
  | cons φ rest => cases rest <;> rfl

@[simp, grind =]
lemma bigConjList_singleton (φ : WFormula α) :
    bigConjList [φ] (List.cons_ne_nil φ []) = φ := rfl

@[simp, grind =]
lemma bigConjList_cons_cons (φ ψ : WFormula α) (tl : List (WFormula α)) :
    bigConjList (φ :: ψ :: tl) (List.cons_ne_nil φ (ψ :: tl)) =
      φ.and (bigConjList (ψ :: tl) (List.cons_ne_nil ψ tl)) := rfl

/-- Canonical conjunction $\bigwedge \Gamma$ of a nonempty finite set of formulas without repeated
conjuncts, formed by folding `.and` along `Γ.toList`. -/
noncomputable def bigConj (Γ : Finset (WFormula α)) (hΓ : Γ.Nonempty) : WFormula α :=
  bigConjList Γ.toList hΓ.toList_ne_nil

lemma bigConj_def (Γ : Finset (WFormula α)) (hΓ : Γ.Nonempty) :
    bigConj Γ hΓ = bigConjList Γ.toList hΓ.toList_ne_nil := rfl

end BigConj

section ElemConjSetAndBuildsConj

variable {α : Type u} [DecidableEq α]

/-- Elementary conjuncts $K(\Gamma) = \bigcup_{\varphi \in \Gamma} K(\varphi)$ of a finite set of
formulas. -/
def elemConjSet (Γ : Finset (WFormula α)) : Finset (WFormula α) :=
  Γ.biUnion WFormula.elemConj

lemma elemConjSet_def (Γ : Finset (WFormula α)) :
    elemConjSet Γ = Γ.biUnion WFormula.elemConj := rfl

@[simp, grind =]
lemma mem_elemConjSet_iff {Γ : Finset (WFormula α)} {ψ : WFormula α} :
    ψ ∈ elemConjSet Γ ↔ ∃ φ ∈ Γ, ψ ∈ φ.elemConj := by simp [elemConjSet_def]

@[simp, grind =]
lemma elemConjSet_empty : elemConjSet (∅ : Finset (WFormula α)) = ∅ := by simp [elemConjSet_def]

@[simp, grind =]
lemma elemConjSet_singleton (φ : WFormula α) : elemConjSet {φ} = φ.elemConj := by
  simp [elemConjSet_def]

@[simp, grind =]
lemma elemConjSet_union (Γ₁ Γ₂ : Finset (WFormula α)) :
    elemConjSet (Γ₁ ∪ Γ₂) = elemConjSet Γ₁ ∪ elemConjSet Γ₂ := by
  ext ψ
  simp [elemConjSet_def, or_and_right, exists_or]

/-- Inductive relation `BuildsConj Γ φ` expressing $\varphi \in \Gamma^\ast_\wedge$: `φ` is a
conjunction tree whose leaves are exactly all formulas in `Γ` (allowing repetitions and arbitrary
order/parenthesization). -/
inductive BuildsConj : Finset (WFormula α) → WFormula α → Prop
  /-- A single formula `φ` builds the singleton set `{φ}`. -/
  | single (φ : WFormula α) : BuildsConj {φ} φ
  /-- Combining conjunction trees for `Γ₁` and `Γ₂` yields a conjunction tree for `Γ₁ ∪ Γ₂`. -/
  | and {Γ₁ Γ₂ : Finset (WFormula α)} {φ₁ φ₂ : WFormula α} :
      BuildsConj Γ₁ φ₁ → BuildsConj Γ₂ φ₂ → BuildsConj (Γ₁ ∪ Γ₂) (φ₁.and φ₂)

/-- Every finite set `Γ` admitting a multiple conjunction `φ ∈ Γ*_∧` is nonempty. -/
theorem buildsConj_nonempty {Γ : Finset (WFormula α)} {φ : WFormula α} (h : BuildsConj Γ φ) :
    Γ.Nonempty := by
  induction h with
  | single _ => simp
  | and _ _ ih₁ _ => exact ih₁.mono Finset.subset_union_left

/-- Every formula `φ` is a multiple conjunction of its elementary conjuncts `K(φ)`. -/
theorem buildsConj_elemConj (φ : WFormula α) : BuildsConj φ.elemConj φ := by
  induction φ with
  | var a => exact BuildsConj.single (WFormula.var a)
  | imp α₀ β₀ => exact BuildsConj.single (WFormula.imp α₀ β₀)
  | and _ _ ih₁ ih₂ => exact BuildsConj.and ih₁ ih₂

/-- Multiple conjunctions are preserved under substitutions: if `φ ∈ Γ*_∧`, then
`ε(φ) ∈ (ε(Γ))*_∧`. -/
theorem buildsConj_subst (ε : WSubst α) {Γ : Finset (WFormula α)} {φ : WFormula α}
    (h : BuildsConj Γ φ) : BuildsConj (Γ.image (WFormula.subst ε)) (φ.subst ε) := by
  induction h with
  | single ψ => simpa using BuildsConj.single (ψ.subst ε)
  | and _ _ ih₁ ih₂ =>
    rw [Finset.image_union]
    exact BuildsConj.and ih₁ ih₂

/-- If `BuildsConj Γ φ`, then `K(φ) = K(Γ)`. -/
theorem elemConj_eq_elemConjSet_of_buildsConj {Γ : Finset (WFormula α)} {φ : WFormula α}
    (h : BuildsConj Γ φ) : φ.elemConj = elemConjSet Γ := by
  induction h with
  | single _ => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Set of implications $[\Gamma \to \alpha_0]^\wedge = \{\varphi \to \alpha_0 :
\varphi \in \Gamma^\ast_\wedge\}$. -/
def impConjSet (Γ : Finset (WFormula α)) (α₀ : WFormula α) : Set (WFormula α) :=
  {ψ | ∃ φ : WFormula α, BuildsConj Γ φ ∧ ψ = φ.imp α₀}

lemma impConjSet_def (Γ : Finset (WFormula α)) (α₀ : WFormula α) :
    impConjSet Γ α₀ = {ψ | ∃ φ : WFormula α, BuildsConj Γ φ ∧ ψ = φ.imp α₀} := rfl

@[simp, grind =]
lemma mem_impConjSet_iff {Γ : Finset (WFormula α)} {α₀ ψ : WFormula α} :
    ψ ∈ impConjSet Γ α₀ ↔ ∃ φ : WFormula α, BuildsConj Γ φ ∧ ψ = φ.imp α₀ := Iff.rfl

lemma imp_mem_impConjSet {Γ : Finset (WFormula α)} {φ : WFormula α} (h : BuildsConj Γ φ)
    (α₀ : WFormula α) : φ.imp α₀ ∈ impConjSet Γ α₀ :=
  ⟨φ, h, rfl⟩

/-- `bigConjList l hl` builds `l.toFinset`. -/
theorem buildsConj_bigConjList :
    ∀ (l : List (WFormula α)) (hl : l ≠ []), BuildsConj l.toFinset (bigConjList l hl)
  | [φ], _ => by simpa using BuildsConj.single φ
  | φ :: ψ :: tl, _ => by
    have ih := buildsConj_bigConjList (ψ :: tl) (List.cons_ne_nil ψ tl)
    have hEq : (φ :: ψ :: tl).toFinset = {φ} ∪ (ψ :: tl).toFinset := by
      ext χ
      simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    rw [hEq, bigConjList_cons_cons]
    exact BuildsConj.and (BuildsConj.single φ) ih

/-- The canonical conjunction `bigConj Γ hΓ` belongs to $\Gamma^\ast_\wedge$. -/
theorem buildsConj_bigConj (Γ : Finset (WFormula α)) (hΓ : Γ.Nonempty) :
    BuildsConj Γ (bigConj Γ hΓ) := by
  have h := buildsConj_bigConjList Γ.toList hΓ.toList_ne_nil
  rwa [Finset.toList_toFinset] at h

/-- Elementary conjuncts of `bigConj Γ hΓ` coincide with `elemConjSet Γ`. -/
@[simp, grind =]
theorem elemConj_bigConj (Γ : Finset (WFormula α)) (hΓ : Γ.Nonempty) :
    (bigConj Γ hΓ).elemConj = elemConjSet Γ :=
  elemConj_eq_elemConjSet_of_buildsConj (buildsConj_bigConj Γ hΓ)

end ElemConjSetAndBuildsConj

/-! ### 3. Inductive proof calculi `DerivesW`, `DerivesW'`, and `DerivesWPlusMP` -/

section CalculiDefs

variable {α : Type u}

/-- Derivability `DerivesW X φ` in the calculus with axiom schemata `Ax1` (`φ → φ ∧ φ`) and
`Ax2` (`φ ∧ ψ → ψ`), premises `X`, and inference rules `R = {TR, CM, AD, CV, MP, EA}`. -/
inductive DerivesW (X : Set (WFormula α)) : WFormula α → Prop
  /-- Axiom schema `Ax1`: `φ → φ ∧ φ`. -/
  | ax1 (φ : WFormula α) : DerivesW X (φ.imp (φ.and φ))
  /-- Axiom schema `Ax2`: `φ ∧ ψ → ψ`. -/
  | ax2 (φ ψ : WFormula α) : DerivesW X ((φ.and ψ).imp ψ)
  /-- Assumption from `X`. -/
  | hyp {φ : WFormula α} : φ ∈ X → DerivesW X φ
  /-- Transitivity `(TR)`. -/
  | tr {φ ψ χ : WFormula α} : DerivesW X (φ.imp ψ) → DerivesW X (ψ.imp χ) → DerivesW X (φ.imp χ)
  /-- Conjunction composition `(CM)`. -/
  | cm {φ₁ ψ₁ φ₂ ψ₂ : WFormula α} :
      DerivesW X (φ₁.imp ψ₁) → DerivesW X (φ₂.imp ψ₂) →
      DerivesW X ((φ₁.and φ₂).imp (ψ₁.and ψ₂))
  /-- Adjunction `(AD)`. -/
  | ad {φ ψ : WFormula α} : DerivesW X φ → DerivesW X ψ → DerivesW X (φ.and ψ)
  /-- Conversion `(CV)`. -/
  | cv {φ ψ χ : WFormula α} :
      DerivesW X φ → DerivesW X ((φ.and ψ).imp χ) → DerivesW X (ψ.imp χ)
  /-- Modus ponens `(MP)`. -/
  | mp {φ ψ : WFormula α} : DerivesW X φ → DerivesW X (φ.imp ψ) → DerivesW X ψ
  /-- Extension of the antecedent `(EA)`. -/
  | ea {φ ψ χ : WFormula α} : DerivesW X (φ.imp ψ) → DerivesW X ((φ.and χ).imp ψ)

/-- Derivability `DerivesW' X φ` in the calculus with axiom schemata `Ax1`, `Ax2`, premises `X`,
and the modus-ponens-free rule set `R' = {TR, CM, AD, CV, EA}`. -/
inductive DerivesW' (X : Set (WFormula α)) : WFormula α → Prop
  /-- Axiom schema `Ax1`: `φ → φ ∧ φ`. -/
  | ax1 (φ : WFormula α) : DerivesW' X (φ.imp (φ.and φ))
  /-- Axiom schema `Ax2`: `φ ∧ ψ → ψ`. -/
  | ax2 (φ ψ : WFormula α) : DerivesW' X ((φ.and ψ).imp ψ)
  /-- Assumption from `X`. -/
  | hyp {φ : WFormula α} : φ ∈ X → DerivesW' X φ
  /-- Transitivity `(TR)`. -/
  | tr {φ ψ χ : WFormula α} :
      DerivesW' X (φ.imp ψ) → DerivesW' X (ψ.imp χ) → DerivesW' X (φ.imp χ)
  /-- Conjunction composition `(CM)`. -/
  | cm {φ₁ ψ₁ φ₂ ψ₂ : WFormula α} :
      DerivesW' X (φ₁.imp ψ₁) → DerivesW' X (φ₂.imp ψ₂) →
      DerivesW' X ((φ₁.and φ₂).imp (ψ₁.and ψ₂))
  /-- Adjunction `(AD)`. -/
  | ad {φ ψ : WFormula α} : DerivesW' X φ → DerivesW' X ψ → DerivesW' X (φ.and ψ)
  /-- Conversion `(CV)`. -/
  | cv {φ ψ χ : WFormula α} :
      DerivesW' X φ → DerivesW' X ((φ.and ψ).imp χ) → DerivesW' X (ψ.imp χ)
  /-- Extension of the antecedent `(EA)`. -/
  | ea {φ ψ χ : WFormula α} : DerivesW' X (φ.imp ψ) → DerivesW' X ((φ.and χ).imp ψ)

/-- The set `W` (`\logic{W}`) of formulas derivable from `∅` in `DerivesW`. -/
def logicW : Set (WFormula α) := {φ | DerivesW ∅ φ}

lemma logicW_def : (logicW : Set (WFormula α)) = {φ | DerivesW ∅ φ} := rfl

@[simp, grind =]
lemma mem_logicW_iff {φ : WFormula α} : φ ∈ logicW ↔ DerivesW ∅ φ := Iff.rfl

/-- The set `W'` (`\logic{W}'`) of formulas derivable from `∅` in `DerivesW'`. -/
def logicW' : Set (WFormula α) := {φ | DerivesW' ∅ φ}

lemma logicW'_def : (logicW' : Set (WFormula α)) = {φ | DerivesW' ∅ φ} := rfl

@[simp, grind =]
lemma mem_logicW'_iff {φ : WFormula α} : φ ∈ logicW' ↔ DerivesW' ∅ φ := Iff.rfl

/-- Inductive derivability relation for $W + (\mathit{MP})$, closing `X ∪ logicW` under
adjunction `AD`, left/right simplification `SL`/`SR`, and modus ponens `MP`. -/
inductive DerivesWPlusMP (X : Set (WFormula α)) : WFormula α → Prop
  /-- Assumption from `X`. -/
  | hyp {φ : WFormula α} : φ ∈ X → DerivesWPlusMP X φ
  /-- Tautology from `logicW`. -/
  | logicW {φ : WFormula α} : φ ∈ (logicW : Set (WFormula α)) → DerivesWPlusMP X φ
  /-- Adjunction `(AD)`. -/
  | ad {φ ψ : WFormula α} : DerivesWPlusMP X φ → DerivesWPlusMP X ψ → DerivesWPlusMP X (φ.and ψ)
  /-- Left simplification `(SL)`. -/
  | sl {φ ψ : WFormula α} : DerivesWPlusMP X (φ.and ψ) → DerivesWPlusMP X ψ
  /-- Right simplification `(SR)`. -/
  | sr {φ ψ : WFormula α} : DerivesWPlusMP X (φ.and ψ) → DerivesWPlusMP X φ
  /-- Modus ponens `(MP)`. -/
  | mp {φ ψ : WFormula α} :
      DerivesWPlusMP X φ → DerivesWPlusMP X (φ.imp ψ) → DerivesWPlusMP X ψ

end CalculiDefs

end Papers.arxiv_2607_15664
