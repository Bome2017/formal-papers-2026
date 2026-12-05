module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, Karolina Rożko, Tomasz Skura,
   "A Non-Binary Method for Finding Interpolants: Theory and Practice", arXiv:2603.15876,
   https://arxiv.org/abs/2603.15876. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15876.Defs
import Mathlib.Data.Finset.Prod

/-!
# Conjunctive and Disjunctive Normal-Form Conversion

This module formalizes the normal-form conversion recalled in Section 2 (`main.tex:120`) and used
in the proof of the Extended Interpolation Theorem (`main.tex:213, 226`) of Adam Trybus, Karolina
Rożko, and Tomasz Skura, *A Non-Binary Method for Finding Interpolants: Theory and Practice*
(`arXiv:2603.15876`).

## Main definitions

* `Papers.arxiv_2603_15876.disjClauseSet`: clause-level distribution of disjunction over two CNFs.
* `Papers.arxiv_2603_15876.toCNF`, `toDNF`: variable-preserving conversions of any
  `Cslib.Logic.PL.Proposition V` to an equivalent CNF / DNF `ClauseSet V`.
* `Papers.arxiv_2603_15876.toNormalForm`: normal form `toCNF X ⟶ toDNF Y` of `X → Y`.
* `Papers.arxiv_2603_15876.cnfToProp`, `dnfToProp`, `toCNFProp`, `toDNFProp`: propositional
  formula renderings of CNF and DNF representations.

## Main results

* `sat_toCNF_iff`, `sat_toDNF_iff`: classical equivalence of `toCNF A` and `toDNF A` with `A`.
* `clauseSetVars_toCNF_subset`, `clauseSetVars_toDNF_subset`: no fresh variables are introduced.
* `valid_toNormalForm_iff`: `(toNormalForm X Y).Valid ↔ PropValid (Proposition.imp X Y)`.
* `propValid_iff_toCNFProp`, `propValid_iff_toDNFProp`: every formula `A` is classically
  equivalent to a CNF formula and to a DNF formula (`main.tex:120`).
-/

public section

namespace Papers.arxiv_2603_15876

open Cslib.Logic.PL

section Conversion

variable {V : Type*} [DecidableEq V]

/-- Distribute disjunction over two CNFs: `{C₁ ∪ C₂ | C₁ ∈ X₁, C₂ ∈ X₂}`. -/
def disjClauseSet (X₁ X₂ : ClauseSet V) : ClauseSet V :=
  (X₁ ×ˢ X₂).image fun p => p.1 ∪ p.2

/-- Membership in `disjClauseSet X₁ X₂`. -/
theorem mem_disjClauseSet {X₁ X₂ : ClauseSet V} {C : Finset (Literal V)} :
    C ∈ disjClauseSet X₁ X₂ ↔ ∃ C₁ ∈ X₁, ∃ C₂ ∈ X₂, C₁ ∪ C₂ = C := by
  simp only [disjClauseSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨C₁, C₂, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨C₁, h₁, C₂, h₂, rfl⟩
  · rintro ⟨C₁, h₁, C₂, h₂, rfl⟩
    exact ⟨C₁, C₂, ⟨h₁, h₂⟩, rfl⟩

/-- Semantics of `disjClauseSet`: `(disjClauseSet X₁ X₂).Sat v ↔ X₁.Sat v ∨ X₂.Sat v`. -/
theorem sat_disjClauseSet_iff (X₁ X₂ : ClauseSet V) (v : V → Bool) :
    (disjClauseSet X₁ X₂).Sat v ↔ X₁.Sat v ∨ X₂.Sat v := by
  constructor
  · intro h
    by_cases h₁ : X₁.Sat v
    · exact Or.inl h₁
    · right
      simp only [ClauseSet.Sat] at h₁
      push Not at h₁
      obtain ⟨C₁, hC₁, hC₁f⟩ := h₁
      intro C₂ hC₂
      obtain ⟨l, hl, hvl⟩ := h (C₁ ∪ C₂) (mem_disjClauseSet.2 ⟨C₁, hC₁, C₂, hC₂, rfl⟩)
      rcases Finset.mem_union.1 hl with hl₁ | hl₂
      · exact (hC₁f l hl₁ hvl).elim
      · exact ⟨l, hl₂, hvl⟩
  · rintro (h₁ | h₂) C hC
    · obtain ⟨C₁, hC₁, C₂, _, rfl⟩ := mem_disjClauseSet.1 hC
      obtain ⟨l, hl, hvl⟩ := h₁ C₁ hC₁
      exact ⟨l, Finset.mem_union_left C₂ hl, hvl⟩
    · obtain ⟨C₁, _, C₂, hC₂, rfl⟩ := mem_disjClauseSet.1 hC
      obtain ⟨l, hl, hvl⟩ := h₂ C₂ hC₂
      exact ⟨l, Finset.mem_union_right C₁ hl, hvl⟩

/-- `disjClauseSet` introduces no new variables. -/
theorem clauseSetVars_disjClauseSet_subset (X₁ X₂ : ClauseSet V) :
    clauseSetVars (disjClauseSet X₁ X₂) ⊆ clauseSetVars X₁ ∪ clauseSetVars X₂ := by
  intro x hx
  obtain ⟨C, hC, b, hb⟩ := mem_clauseSetVars.1 hx
  obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := mem_disjClauseSet.1 hC
  rcases Finset.mem_union.1 hb with hb₁ | hb₂
  · exact Finset.mem_union_left _ (mem_clauseSetVars.2 ⟨C₁, hC₁, b, hb₁⟩)
  · exact Finset.mem_union_right _ (mem_clauseSetVars.2 ⟨C₂, hC₂, b, hb₂⟩)

/-- Simultaneous conversion of a proposition `A` into a pair `(pos, neg)` of CNFs representing `A`
and `¬A`, respectively. -/
def toCNFPair : Proposition V → ClauseSet V × ClauseSet V
  | .atom x => ({{(x, true)}}, {{(x, false)}})
  | .falsum => ({∅}, ∅)
  | .and A B =>
    let pA := toCNFPair A
    let pB := toCNFPair B
    (pA.1 ∪ pB.1, disjClauseSet pA.2 pB.2)
  | .or A B =>
    let pA := toCNFPair A
    let pB := toCNFPair B
    (disjClauseSet pA.1 pB.1, pA.2 ∪ pB.2)
  | .imp A B =>
    let pA := toCNFPair A
    let pB := toCNFPair B
    (disjClauseSet pA.2 pB.1, pA.1 ∪ pB.2)

/-- Semantic soundness of `toCNFPair`: the first component is equivalent to `A` and the second to
`¬A`. -/
theorem sat_toCNFPair_iff (A : Proposition V) (v : V → Bool) :
    ((toCNFPair A).1.Sat v ↔ A.eval v = true) ∧
      ((toCNFPair A).2.Sat v ↔ A.eval v = false) := by
  induction A with
  | atom x =>
    simp [toCNFPair, ClauseSet.Sat]
  | falsum =>
    simp [toCNFPair, ClauseSet.Sat]
  | and A B ihA ihB =>
    constructor
    · simp [toCNFPair, clauseSet_sat_union_iff, ihA.1, ihB.1]
    · simp only [toCNFPair, sat_disjClauseSet_iff, ihA.2, ihB.2, Proposition.eval_and_bool,
        Bool.and_eq_false_iff]
  | or A B ihA ihB =>
    constructor
    · simp [toCNFPair, sat_disjClauseSet_iff, ihA.1, ihB.1]
    · simp [toCNFPair, clauseSet_sat_union_iff, ihA.2, ihB.2]
  | imp A B ihA ihB =>
    constructor
    · simp only [toCNFPair, sat_disjClauseSet_iff, ihA.2, ihB.1, Proposition.eval_imp_bool,
        Bool.or_eq_true, Bool.not_eq_true']
    · simp only [toCNFPair, clauseSet_sat_union_iff, ihA.1, ihB.2, Proposition.eval_imp_bool,
        Bool.or_eq_false_iff, Bool.not_eq_false']

/-- Variable preservation of `toCNFPair`: neither CNF introduces variables outside `propVars A`. -/
theorem clauseSetVars_toCNFPair_subset (A : Proposition V) :
    clauseSetVars (toCNFPair A).1 ⊆ propVars A ∧
      clauseSetVars (toCNFPair A).2 ⊆ propVars A := by
  induction A with
  | atom x =>
    constructor <;>
    · intro y hy
      simp only [toCNFPair, mem_clauseSetVars, Finset.mem_singleton, exists_eq_left,
        Prod.mk.injEq] at hy
      obtain ⟨_, rfl, _⟩ := hy
      simp
  | falsum =>
    constructor <;>
    · intro y hy
      simp [toCNFPair, mem_clauseSetVars] at hy
  | and A B ihA ihB =>
    constructor
    · simp only [toCNFPair, clauseSetVars_union, propVars_and]
      exact Finset.union_subset_union ihA.1 ihB.1
    · simp only [toCNFPair, propVars_and]
      exact (clauseSetVars_disjClauseSet_subset _ _).trans
        (Finset.union_subset_union ihA.2 ihB.2)
  | or A B ihA ihB =>
    constructor
    · simp only [toCNFPair, propVars_or]
      exact (clauseSetVars_disjClauseSet_subset _ _).trans
        (Finset.union_subset_union ihA.1 ihB.1)
    · simp only [toCNFPair, clauseSetVars_union, propVars_or]
      exact Finset.union_subset_union ihA.2 ihB.2
  | imp A B ihA ihB =>
    constructor
    · simp only [toCNFPair, propVars_imp]
      exact (clauseSetVars_disjClauseSet_subset _ _).trans
        (Finset.union_subset_union ihA.2 ihB.1)
    · simp only [toCNFPair, clauseSetVars_union, propVars_imp]
      exact Finset.union_subset_union ihA.1 ihB.2

/-- Conjunctive normal form of a propositional formula `A`. -/
def toCNF (A : Proposition V) : ClauseSet V :=
  (toCNFPair A).1

/-- Disjunctive normal form of a propositional formula `A` (obtained by complementing the CNF of
`¬A`). -/
def toDNF (A : Proposition V) : ClauseSet V :=
  complementSet (toCNFPair A).2

/-- `toCNF A` is classically equivalent to `A`. -/
theorem sat_toCNF_iff (A : Proposition V) (v : V → Bool) :
    (toCNF A).Sat v ↔ A.eval v = true :=
  (sat_toCNFPair_iff A v).1

/-- `toDNF A` is classically equivalent to `A`. -/
theorem sat_toDNF_iff (A : Proposition V) (v : V → Bool) :
    DNFSetSat (toDNF A) v ↔ A.eval v = true := by
  have h : (toCNFPair A).2.Sat v ↔ ¬ DNFSetSat (toDNF A) v := by
    simpa [toDNF, complementSet_involutive] using sat_complementSet_iff (toDNF A) v
  rw [← not_iff_not, ← h, (sat_toCNFPair_iff A v).2]
  cases A.eval v <;> simp

/-- `toCNF A` introduces no variables outside `propVars A`. -/
theorem clauseSetVars_toCNF_subset (A : Proposition V) :
    clauseSetVars (toCNF A) ⊆ propVars A :=
  (clauseSetVars_toCNFPair_subset A).1

/-- `toDNF A` introduces no variables outside `propVars A`. -/
theorem clauseSetVars_toDNF_subset (A : Proposition V) :
    clauseSetVars (toDNF A) ⊆ propVars A := by
  simpa [toDNF] using (clauseSetVars_toCNFPair_subset A).2

/-- Normal form `toCNF X ⟶ toDNF Y` associated with `X → Y` (`main.tex:213, 226`). -/
def toNormalForm (X Y : Proposition V) : NormalForm V where
  lhs := toCNF X
  rhs := toDNF Y

@[simp]
theorem toNormalForm_lhs (X Y : Proposition V) :
    (toNormalForm X Y).lhs = toCNF X := by rfl

@[simp]
theorem toNormalForm_rhs (X Y : Proposition V) :
    (toNormalForm X Y).rhs = toDNF Y := by rfl

/-- `(toNormalForm X Y).Valid` holds iff `X → Y` is classically valid (`main.tex:226`). -/
theorem valid_toNormalForm_iff (X Y : Proposition V) :
    (toNormalForm X Y).Valid ↔ PropValid (Proposition.imp X Y) := by
  rw [NormalForm.valid_iff, propValid_imp_iff]
  simp only [toNormalForm, sat_toCNF_iff, sat_toDNF_iff]

end Conversion

section PropRendering

variable {V : Type*}

/-- Convert a list-based clause `c : Clause V` to a propositional formula `⋁ c`. -/
def clauseToProp : Clause V → Proposition V
  | [] => Proposition.falsum
  | l :: c => Proposition.or (literalToProp l) (clauseToProp c)

/-- Evaluating `clauseToProp c` agrees with `Clause.eval`. -/
@[simp]
theorem eval_clauseToProp (v : V → Bool) (c : Clause V) :
    (clauseToProp c).eval v = c.eval v := by
  induction c with
  | nil => rfl
  | cons l c ih => simp [clauseToProp, ih]

/-- Convert a list-based CNF `φ : CNF V` to a propositional formula `⋀ φ`. -/
def cnfToProp : CNF V → Proposition V
  | [] => Proposition.verum
  | c :: φ => Proposition.and (clauseToProp c) (cnfToProp φ)

/-- Evaluating `cnfToProp φ` agrees with `CNF.eval`. -/
@[simp]
theorem eval_cnfToProp (v : V → Bool) (φ : CNF V) :
    (cnfToProp φ).eval v = φ.eval v := by
  induction φ with
  | nil => simp [cnfToProp]
  | cons c φ ih => simp [cnfToProp, ih]

/-- Convert a list-based term `t : Term V` to a propositional formula `⋀ t`. -/
def termToProp : Term V → Proposition V
  | [] => Proposition.verum
  | l :: t => Proposition.and (literalToProp l) (termToProp t)

/-- Evaluating `termToProp t` agrees with `Term.eval`. -/
@[simp]
theorem eval_termToProp (v : V → Bool) (t : Term V) :
    (termToProp t).eval v = t.eval v := by
  induction t with
  | nil => simp [termToProp]
  | cons l t ih => simp [termToProp, ih]

/-- Convert a list-based DNF `φ : DNF V` to a propositional formula `⋁ φ`. -/
def dnfToProp : DNF V → Proposition V
  | [] => Proposition.falsum
  | t :: φ => Proposition.or (termToProp t) (dnfToProp φ)

/-- Evaluating `dnfToProp φ` agrees with `DNF.eval`. -/
@[simp]
theorem eval_dnfToProp (v : V → Bool) (φ : DNF V) :
    (dnfToProp φ).eval v = φ.eval v := by
  induction φ with
  | nil => rfl
  | cons t φ ih => simp [dnfToProp, ih]

/-- Convert a clause set viewed as a DNF to a list-based `Cslib.Logic.PL.DNF`. -/
noncomputable def dnfSetToDNF (Y : ClauseSet V) : DNF V :=
  Y.toList.map Finset.toList

/-- Evaluation of `dnfSetToDNF Y` matches `DNFSetSat Y`. -/
theorem eval_dnfSetToDNF_eq_true_iff (Y : ClauseSet V) (v : V → Bool) :
    (dnfSetToDNF Y).eval v = true ↔ DNFSetSat Y v := by
  simp only [dnfSetToDNF, DNF.eval_eq_true_iff, List.mem_map, Finset.mem_toList,
    Term.eval_eq_true_iff, dnfSetSat_iff, termSetSat_iff]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, hv⟩
    exact ⟨T, hT, fun l hl => hv l (Finset.mem_toList.2 hl)⟩
  · rintro ⟨T, hT, hv⟩
    exact ⟨T.toList, ⟨T, hT, rfl⟩, fun l hl => hv l (Finset.mem_toList.1 hl)⟩

/-- A propositional formula in CNF classically equivalent to `A` (`main.tex:120`). -/
noncomputable def toCNFProp [DecidableEq V] (A : Proposition V) : Proposition V :=
  cnfToProp (toCNF A).toCNF

/-- A propositional formula in DNF classically equivalent to `A` (`main.tex:120`). -/
noncomputable def toDNFProp [DecidableEq V] (A : Proposition V) : Proposition V :=
  dnfToProp (dnfSetToDNF (toDNF A))

/-- Every formula `A` is classically equivalent to its CNF formula `toCNFProp A`
(`main.tex:120`). -/
theorem propValid_iff_toCNFProp [DecidableEq V] (A : Proposition V) :
    PropValid (propIff A (toCNFProp A)) := by
  rw [propValid_iff]
  intro v
  simp only [eval_propIff, toCNFProp, eval_cnfToProp, beq_iff_eq]
  rw [Bool.eq_iff_iff, ClauseSet.eval_toCNF_eq_true_iff, sat_toCNF_iff]

/-- Every formula `A` is classically equivalent to its DNF formula `toDNFProp A`
(`main.tex:120`). -/
theorem propValid_iff_toDNFProp [DecidableEq V] (A : Proposition V) :
    PropValid (propIff A (toDNFProp A)) := by
  rw [propValid_iff]
  intro v
  simp only [eval_propIff, toDNFProp, eval_dnfToProp, beq_iff_eq]
  rw [Bool.eq_iff_iff, eval_dnfSetToDNF_eq_true_iff, sat_toDNF_iff]

end PropRendering

end Papers.arxiv_2603_15876
