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

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Logics.Propositional.Semantics
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Function.Basic

/-!
# Core Definitions, Normal Forms, Rank, and Literal-Splitting Properties

This module formalizes the propositional syntax, semantics, clause/DNF normal forms, rank,
and literal-elimination splitting operations from Sections 2, 4, and 5 of Adam Trybus,
Karolina Rożko, and Tomasz Skura, *A Non-Binary Method for Finding Interpolants: Theory and
Practice* (`arXiv:2603.15876`), built directly on `Cslib.Logic.PL.Proposition`,
`Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.ClauseSet`, `Cslib.Logic.PL.CNF`, and
`Cslib.Logic.PL.DNF`.

## Main definitions

* `Papers.arxiv_2603_15876.PropValid`: classical validity ($\models A$) of a proposition.
* `Papers.arxiv_2603_15876.propVarSet`, `propVars`: variables occurring in a proposition.
* `Papers.arxiv_2603_15876.complementClause`, `complementSet`: literal-wise complementation
  $\mathcal{S}^*$ and $\mathcal{X}^*$.
* `Papers.arxiv_2603_15876.DNFSetSat`, `DNFSetValid`: semantics of a finite set of terms
  (complements of clauses) read disjunctively.
* `Papers.arxiv_2603_15876.NormalForm`: a normal-form sequent $\mathcal{X} \longrightarrow
  \mathcal{Y}$ with $\bigwedge \mathcal{X}$ in CNF and $\bigvee \mathcal{Y}$ in DNF.
* `Papers.arxiv_2603_15876.splitVars`, `rank`: complementary literal pairs occurring in
  distinct clauses of a clausal normal form.
* `Papers.arxiv_2603_15876.clausalSplitLeft`, `clausalSplitRight`, `NormalForm.splitLeft`,
  `NormalForm.splitRight`: non-binary literal-pair elimination rules.

## Main results

* `clausalValid_iff_split`: Property ($\dagger$) from Section 4 (`main.tex:168`).
* `normalFormValid_iff_split`: Property ($\ddag$) from Section 5 (`main.tex:208`).
* `exists_sat_of_rank_zero`: rank-`0` clausal normal forms without the empty clause are
  satisfiable (soundness of refutation axioms, `main.tex:142, 170`).
* `rank_splitLeft_lt`, `rank_splitRight_lt`: strict rank decrease under literal elimination.
-/

public section

namespace Papers.arxiv_2603_15876

open Cslib.Logic.PL

section Formulas

variable {V : Type*}

/-- Classical bi-implication (equivalence) `A ≡ B`, encoded as `(A → B) ∧ (B → A)`. -/
def propIff (A B : Proposition V) : Proposition V :=
  Proposition.and (Proposition.imp A B) (Proposition.imp B A)

/-- Evaluation of `propIff` under a Boolean valuation. -/
@[simp]
theorem eval_propIff (v : V → Bool) (A B : Proposition V) :
    (propIff A B).eval v = (A.eval v == B.eval v) := by
  simp only [propIff, Proposition.eval_and_bool, Proposition.eval_imp_bool]
  cases A.eval v <;> cases B.eval v <;> rfl

/-- Evaluation of `Proposition.neg` under a Boolean valuation. -/
theorem eval_propNeg (v : V → Bool) (A : Proposition V) :
    (Proposition.neg A).eval v = !A.eval v := by
  simp only [Proposition.eval_imp_bool, Proposition.eval_bot_bool, Bool.or_false]

/-- Evaluation of `Proposition.verum` under a Boolean valuation. -/
theorem eval_propVerum (v : V → Bool) :
    (Proposition.verum : Proposition V).eval v = true := by
  simp only [Proposition.eval_imp_bool, Proposition.eval_bot_bool, Bool.not_false, Bool.or_false]

/-- Classical validity (`⊨ A`, membership in `CL`): `A` evaluates to `true` under every
Boolean valuation of its propositional variables. -/
def PropValid (A : Proposition V) : Prop :=
  ∀ v : V → Bool, A.eval v = true

/-- Semantic characterization of `PropValid`. -/
theorem propValid_iff (A : Proposition V) :
    PropValid A ↔ ∀ v : V → Bool, A.eval v = true :=
  Iff.rfl

/-- An implication `A → B` is classically valid iff every valuation satisfying `A` also
satisfies `B`. -/
theorem propValid_imp_iff (A B : Proposition V) :
    PropValid (Proposition.imp A B) ↔ ∀ v : V → Bool, A.eval v = true → B.eval v = true := by
  constructor
  · intro h v hA
    have hv := h v
    simp only [Proposition.eval_imp_bool, hA, Bool.not_true, Bool.false_or] at hv
    exact hv
  · intro h v
    simp only [Proposition.eval_imp_bool]
    cases hA : A.eval v
    · rfl
    · simp [h v hA]

/-- The set of propositional variables occurring in a formula `A`. -/
def propVarSet : Proposition V → Set V
  | .atom x => {x}
  | .falsum => ∅
  | .and A B => propVarSet A ∪ propVarSet B
  | .or A B => propVarSet A ∪ propVarSet B
  | .imp A B => propVarSet A ∪ propVarSet B

@[simp]
theorem propVarSet_atom (x : V) : propVarSet (Proposition.atom x) = {x} := by rfl

@[simp]
theorem propVarSet_falsum : propVarSet (Proposition.falsum : Proposition V) = ∅ := by rfl

@[simp]
theorem propVarSet_bot : propVarSet (⊥ : Proposition V) = ∅ := by rfl

@[simp]
theorem propVarSet_and (A B : Proposition V) :
    propVarSet (Proposition.and A B) = propVarSet A ∪ propVarSet B := by rfl

@[simp]
theorem propVarSet_or (A B : Proposition V) :
    propVarSet (Proposition.or A B) = propVarSet A ∪ propVarSet B := by rfl

@[simp]
theorem propVarSet_imp (A B : Proposition V) :
    propVarSet (Proposition.imp A B) = propVarSet A ∪ propVarSet B := by rfl

/-- Variables of `Proposition.neg A` equal those of `A`. -/
theorem propVarSet_neg (A : Proposition V) :
    propVarSet (Proposition.neg A) = propVarSet A := by
  simp only [propVarSet_imp, propVarSet_bot, Set.union_empty]

/-- `Proposition.verum` has no propositional variables. -/
theorem propVarSet_verum : propVarSet (Proposition.verum : Proposition V) = ∅ := by
  simp only [propVarSet_imp, propVarSet_bot, Set.union_self]

@[simp]
theorem propVarSet_propIff (A B : Proposition V) :
    propVarSet (propIff A B) = propVarSet A ∪ propVarSet B := by
  simp [propIff, Set.union_comm]

/-- The finite set of propositional variables occurring in a formula `A`. -/
def propVars [DecidableEq V] : Proposition V → Finset V
  | .atom x => {x}
  | .falsum => ∅
  | .and A B => propVars A ∪ propVars B
  | .or A B => propVars A ∪ propVars B
  | .imp A B => propVars A ∪ propVars B

@[simp]
theorem propVars_atom [DecidableEq V] (x : V) : propVars (Proposition.atom x) = {x} := by rfl

@[simp]
theorem propVars_falsum [DecidableEq V] : propVars (Proposition.falsum : Proposition V) = ∅ := by
  rfl

@[simp]
theorem propVars_bot [DecidableEq V] : propVars (⊥ : Proposition V) = ∅ := by rfl

@[simp]
theorem propVars_and [DecidableEq V] (A B : Proposition V) :
    propVars (Proposition.and A B) = propVars A ∪ propVars B := by rfl

@[simp]
theorem propVars_or [DecidableEq V] (A B : Proposition V) :
    propVars (Proposition.or A B) = propVars A ∪ propVars B := by rfl

@[simp]
theorem propVars_imp [DecidableEq V] (A B : Proposition V) :
    propVars (Proposition.imp A B) = propVars A ∪ propVars B := by rfl

/-- Finite variable set of `Proposition.neg A` equals that of `A`. -/
theorem propVars_neg [DecidableEq V] (A : Proposition V) :
    propVars (Proposition.neg A) = propVars A := by
  simp only [propVars_imp, propVars_bot, Finset.union_empty]

/-- `Proposition.verum` has empty finite variable set. -/
theorem propVars_verum [DecidableEq V] :
    propVars (Proposition.verum : Proposition V) = ∅ := by
  simp only [propVars_imp, propVars_bot, Finset.union_idempotent]

/-- Coercion of `propVars` to `Set V` equals `propVarSet`. -/
@[simp]
theorem coe_propVars [DecidableEq V] (A : Proposition V) :
    (propVars A : Set V) = propVarSet A := by
  induction A with
  | atom x => simp
  | falsum => simp
  | and A B ihA ihB => simp [ihA, ihB]
  | or A B ihA ihB => simp [ihA, ihB]
  | imp A B ihA ihB => simp [ihA, ihB]

/-- Evaluation of a proposition depends only on its occurring variables. -/
theorem eval_congr_propVarSet {v w : V → Bool} {A : Proposition V}
    (h : ∀ x ∈ propVarSet A, v x = w x) : A.eval v = A.eval w := by
  induction A with
  | atom x => exact h x (Set.mem_singleton x)
  | falsum => rfl
  | and A B ihA ihB =>
    simp only [Proposition.eval_and_bool]
    rw [ihA (fun x hx => h x (Or.inl hx)), ihB (fun x hx => h x (Or.inr hx))]
  | or A B ihA ihB =>
    simp only [Proposition.eval_or_bool]
    rw [ihA (fun x hx => h x (Or.inl hx)), ihB (fun x hx => h x (Or.inr hx))]
  | imp A B ihA ihB =>
    simp only [Proposition.eval_imp_bool]
    rw [ihA (fun x hx => h x (Or.inl hx)), ihB (fun x hx => h x (Or.inr hx))]

/-- A literal evaluates to `false` under `v` iff its variable has the opposite truth value. -/
theorem literal_eval_eq_false_iff (v : V → Bool) (l : Literal V) :
    Literal.eval v l = false ↔ v l.1 = !l.2 := by
  rcases l with ⟨x, b⟩
  simp only [Literal.eval_mk]
  cases v x <;> cases b <;> decide

/-- Embed a literal `(v, b)` as a propositional formula: `v` if `b = true`, `¬v` if `b = false`. -/
def literalToProp (l : Literal V) : Proposition V :=
  if l.2 then Proposition.atom l.1 else Proposition.neg (Proposition.atom l.1)

/-- Positive literal embedding is `Proposition.atom`. -/
@[simp]
theorem literalToProp_pos (x : V) :
    literalToProp (x, true) = Proposition.atom x := by rfl

/-- Negative literal embedding is `Proposition.neg (Proposition.atom x)`. -/
@[simp]
theorem literalToProp_neg (x : V) :
    literalToProp (x, false) = Proposition.neg (Proposition.atom x) := by rfl

/-- Evaluating `literalToProp l` agrees with `Literal.eval`. -/
@[simp]
theorem eval_literalToProp (v : V → Bool) (l : Literal V) :
    (literalToProp l).eval v = Literal.eval v l := by
  rcases l with ⟨x, b⟩
  cases b <;> simp [literalToProp, Literal.eval]

/-- The variable set of `literalToProp l` is the singleton `{l.1}`. -/
@[simp]
theorem propVarSet_literalToProp (l : Literal V) :
    propVarSet (literalToProp l) = {l.1} := by
  rcases l with ⟨x, b⟩
  cases b <;> simp [literalToProp]

/-- The finite variable set of `literalToProp l` is `{l.1}`. -/
@[simp]
theorem propVars_literalToProp [DecidableEq V] (l : Literal V) :
    propVars (literalToProp l) = {l.1} := by
  rcases l with ⟨x, b⟩
  cases b <;> simp [literalToProp]

end Formulas

section ClauseAndNormalForms

variable {V : Type*}

/-- Complement `S*` of a finite set of literals `S`, replacing every literal by its complement. -/
def complementClause [DecidableEq V] (S : Finset (Literal V)) : Finset (Literal V) :=
  S.image Std.Sat.Literal.negate

/-- Complement `X*` of a finite set of clauses/terms, replacing each element by its complement. -/
def complementSet [DecidableEq V] (X : ClauseSet V) : ClauseSet V :=
  X.image complementClause

/-- Membership in `complementClause S`. -/
theorem mem_complementClause [DecidableEq V] {S : Finset (Literal V)} {l : Literal V} :
    l ∈ complementClause S ↔ l.negate ∈ S := by
  simp only [complementClause, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa [negate_negate] using hk
  · intro h
    exact ⟨l.negate, h, negate_negate l⟩

/-- Complementing a finite set of literals twice is the identity. -/
@[simp]
theorem complementClause_involutive [DecidableEq V] (S : Finset (Literal V)) :
    complementClause (complementClause S) = S := by
  ext l
  simp [mem_complementClause, negate_negate]

/-- The complement of the empty literal set is empty. -/
@[simp]
theorem complementClause_empty [DecidableEq V] :
    complementClause (∅ : Finset (Literal V)) = ∅ := by
  simp [complementClause]

/-- Complementing an inserted literal set inserts the negated literal. -/
@[simp]
theorem complementClause_insert [DecidableEq V] (l : Literal V) (S : Finset (Literal V)) :
    complementClause (insert l S) = insert l.negate (complementClause S) := by
  simp [complementClause]

/-- Complementing a singleton literal set yields the negated singleton. -/
@[simp]
theorem complementClause_singleton [DecidableEq V] (l : Literal V) :
    complementClause ({l} : Finset (Literal V)) = {l.negate} := by
  simp [complementClause]

/-- `complementClause S = ∅` iff `S = ∅`. -/
@[simp]
theorem complementClause_eq_empty_iff [DecidableEq V] {S : Finset (Literal V)} :
    complementClause S = ∅ ↔ S = ∅ := by
  simp [complementClause]

/-- Membership in `complementSet X`. -/
theorem mem_complementSet [DecidableEq V] {X : ClauseSet V} {C : Finset (Literal V)} :
    C ∈ complementSet X ↔ complementClause C ∈ X := by
  simp only [complementSet, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    simpa using hT
  · intro h
    exact ⟨complementClause C, h, complementClause_involutive C⟩

/-- Complementing a clause set twice is the identity. -/
@[simp]
theorem complementSet_involutive [DecidableEq V] (X : ClauseSet V) :
    complementSet (complementSet X) = X := by
  ext C
  simp [mem_complementSet]

/-- The complement of the empty clause set is empty. -/
@[simp]
theorem complementSet_empty [DecidableEq V] :
    complementSet (∅ : ClauseSet V) = ∅ := by
  simp [complementSet]

/-- `complementSet X = ∅` iff `X = ∅`. -/
@[simp]
theorem complementSet_eq_empty_iff [DecidableEq V] {X : ClauseSet V} :
    complementSet X = ∅ ↔ X = ∅ := by
  simp [complementSet]

/-- `∅ ∈ complementSet X` iff `∅ ∈ X`. -/
@[simp]
theorem empty_mem_complementSet_iff [DecidableEq V] {X : ClauseSet V} :
    ∅ ∈ complementSet X ↔ ∅ ∈ X := by
  simp [mem_complementSet]

/-- A finite set of literals read conjunctively (a term / complement of a clause) holds under
valuation `v` iff every literal in it evaluates to `true`. -/
def TermSetSat (T : Finset (Literal V)) (v : V → Bool) : Prop :=
  ∀ l ∈ T, v l.1 = l.2

/-- Semantic characterization of `TermSetSat`. -/
theorem termSetSat_iff (T : Finset (Literal V)) (v : V → Bool) :
    TermSetSat T v ↔ ∀ l ∈ T, v l.1 = l.2 :=
  Iff.rfl

/-- A finite set of terms (DNF) holds under valuation `v` iff at least one term in it holds. -/
def DNFSetSat (Y : ClauseSet V) (v : V → Bool) : Prop :=
  ∃ T ∈ Y, TermSetSat T v

/-- Semantic characterization of `DNFSetSat`. -/
theorem dnfSetSat_iff (Y : ClauseSet V) (v : V → Bool) :
    DNFSetSat Y v ↔ ∃ T ∈ Y, TermSetSat T v :=
  Iff.rfl

/-- A DNF `Y` is classically valid (`⊨ ⋁ Y`) iff every valuation satisfies `Y`. -/
def DNFSetValid (Y : ClauseSet V) : Prop :=
  ∀ v : V → Bool, DNFSetSat Y v

/-- Semantic characterization of `DNFSetValid`. -/
theorem dnfSetValid_iff (Y : ClauseSet V) :
    DNFSetValid Y ↔ ∀ v : V → Bool, DNFSetSat Y v :=
  Iff.rfl

/-- A clausal normal form `Z ⟶ ⊥` is classically valid (`⊨ Z ⟶ ⊥`) iff `Z` is unsatisfiable. -/
def ClausalValid (Z : ClauseSet V) : Prop :=
  ∀ v : V → Bool, ¬ Z.Sat v

/-- Semantic characterization of `ClausalValid`. -/
theorem clausalValid_iff (Z : ClauseSet V) :
    ClausalValid Z ↔ ∀ v : V → Bool, ¬ Z.Sat v :=
  Iff.rfl

/-- De Morgan duality for a finite set of literals: a valuation satisfies `complementClause T`
as a clause iff it falsifies `T` as a term. -/
theorem exists_mem_complementClause_iff [DecidableEq V] (T : Finset (Literal V)) (v : V → Bool) :
    (∃ l ∈ complementClause T, v l.1 = l.2) ↔ ¬ TermSetSat T v := by
  simp only [mem_complementClause, TermSetSat]
  constructor
  · rintro ⟨⟨x, b⟩, hmem, hv⟩ hT
    have hneg := hT (x, !b) hmem
    simp [hv] at hneg
  · intro h
    classical
    push Not at h
    obtain ⟨⟨x, b⟩, hmem, hne⟩ := h
    refine ⟨(x, !b), by simpa [Std.Sat.Literal.negate] using hmem, ?_⟩
    cases hv : v x <;> cases b <;> simp_all

/-- De Morgan duality for a DNF set: `v` satisfies the CNF `(complementSet Y)` iff `v` falsifies
the DNF `Y`. -/
theorem sat_complementSet_iff [DecidableEq V] (Y : ClauseSet V) (v : V → Bool) :
    (complementSet Y).Sat v ↔ ¬ DNFSetSat Y v := by
  simp only [ClauseSet.Sat, DNFSetSat, mem_complementSet]
  constructor
  · rintro h ⟨T, hT, hvT⟩
    have hC := h (complementClause T) (by simpa using hT)
    exact (exists_mem_complementClause_iff T v).mp hC hvT
  · intro h C hC
    have hnot : ¬ TermSetSat (complementClause C) v := fun hT => h ⟨complementClause C, hC, hT⟩
    have hex := (exists_mem_complementClause_iff (complementClause C) v).mpr hnot
    simpa using hex

/-- `ClauseSet.Sat` distributes over union. -/
theorem clauseSet_sat_union_iff [DecidableEq V] (X₁ X₂ : ClauseSet V) (v : V → Bool) :
    (X₁ ∪ X₂).Sat v ↔ X₁.Sat v ∧ X₂.Sat v := by
  simp only [ClauseSet.Sat, Finset.mem_union]
  exact ⟨fun h => ⟨fun C hC => h C (Or.inl hC), fun C hC => h C (Or.inr hC)⟩,
    fun ⟨h₁, h₂⟩ C hC => hC.elim (h₁ C) (h₂ C)⟩

/-- `ClauseSet.Sat` on the empty clause set is always true. -/
@[simp]
theorem clauseSet_sat_empty (v : V → Bool) :
    (∅ : ClauseSet V).Sat v := by
  intro C hC
  simp at hC

/-- If the empty clause belongs to `Z`, then `Z` is unsatisfiable. -/
theorem not_sat_of_empty_mem {Z : ClauseSet V} (h : ∅ ∈ Z) (v : V → Bool) :
    ¬ Z.Sat v := by
  intro hsat
  obtain ⟨l, hl, _⟩ := hsat ∅ h
  simp at hl

/-- If the empty clause belongs to `Z`, then `Z ⟶ ⊥` is valid. -/
theorem clausalValid_of_empty_mem {Z : ClauseSet V} (h : ∅ ∈ Z) : ClausalValid Z :=
  fun v => not_sat_of_empty_mem h v

/-- `DNFSetSat` on the empty DNF is always false. -/
@[simp]
theorem not_dnfSetSat_empty (v : V → Bool) :
    ¬ DNFSetSat (∅ : ClauseSet V) v := by
  rintro ⟨T, hT, _⟩
  simp at hT

/-- If the empty term belongs to `Y`, then `Y` is satisfied by every valuation. -/
theorem dnfSetSat_of_empty_mem {Y : ClauseSet V} (h : ∅ ∈ Y) (v : V → Bool) :
    DNFSetSat Y v :=
  ⟨∅, h, fun l hl => by simp at hl⟩

/-- If the empty term belongs to `Y`, then `Y` is valid. -/
theorem dnfSetValid_of_empty_mem {Y : ClauseSet V} (h : ∅ ∈ Y) : DNFSetValid Y :=
  fun v => dnfSetSat_of_empty_mem h v

/-- Variables occurring in a clause or term. -/
def clauseVars [DecidableEq V] (C : Finset (Literal V)) : Finset V :=
  C.image Prod.fst

/-- Variables occurring in a clause set (or DNF set). -/
def clauseSetVars [DecidableEq V] (X : ClauseSet V) : Finset V :=
  X.biUnion clauseVars

/-- Membership in `clauseSetVars X`. -/
theorem mem_clauseSetVars [DecidableEq V] {X : ClauseSet V} {x : V} :
    x ∈ clauseSetVars X ↔ ∃ C ∈ X, ∃ b : Bool, (x, b) ∈ C := by
  simp only [clauseSetVars, clauseVars, Finset.mem_biUnion, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨C, hC, _, b, hl, rfl⟩
    exact ⟨C, hC, b, hl⟩
  · rintro ⟨C, hC, b, hl⟩
    exact ⟨C, hC, x, b, hl, rfl⟩

/-- Set-valued version of the variables occurring in a clause set (requiring no `DecidableEq`). -/
def clauseSetVarSet (X : ClauseSet V) : Set V :=
  {x | ∃ C ∈ X, ∃ b : Bool, (x, b) ∈ C}

/-- Membership in `clauseSetVarSet X`. -/
theorem mem_clauseSetVarSet {X : ClauseSet V} {x : V} :
    x ∈ clauseSetVarSet X ↔ ∃ C ∈ X, ∃ b : Bool, (x, b) ∈ C :=
  Iff.rfl

/-- Coercion of `clauseSetVars` to `Set V` equals `clauseSetVarSet`. -/
@[simp]
theorem coe_clauseSetVars [DecidableEq V] (X : ClauseSet V) :
    (clauseSetVars X : Set V) = clauseSetVarSet X := by
  ext x
  simp [mem_clauseSetVars, clauseSetVarSet]

/-- Complementation preserves the variables of a clause set. -/
@[simp]
theorem clauseSetVars_complementSet [DecidableEq V] (X : ClauseSet V) :
    clauseSetVars (complementSet X) = clauseSetVars X := by
  ext x
  simp only [mem_clauseSetVars, mem_complementSet]
  constructor
  · rintro ⟨C, hC, b, hb⟩
    refine ⟨complementClause C, hC, !b, ?_⟩
    exact mem_complementClause.2 (by simpa [Std.Sat.Literal.negate] using hb)
  · rintro ⟨C, hC, b, hb⟩
    refine ⟨complementClause C, by simpa using hC, !b, ?_⟩
    exact mem_complementClause.2 (by simpa [Std.Sat.Literal.negate] using hb)

/-- Clause set variables distribute over union. -/
@[simp]
theorem clauseSetVars_union [DecidableEq V] (X₁ X₂ : ClauseSet V) :
    clauseSetVars (X₁ ∪ X₂) = clauseSetVars X₁ ∪ clauseSetVars X₂ := by
  ext x
  simp only [mem_clauseSetVars, Finset.mem_union]
  constructor
  · rintro ⟨C, hC | hC, b, hb⟩
    · exact Or.inl ⟨C, hC, b, hb⟩
    · exact Or.inr ⟨C, hC, b, hb⟩
  · rintro (⟨C, hC, b, hb⟩ | ⟨C, hC, b, hb⟩)
    · exact ⟨C, Or.inl hC, b, hb⟩
    · exact ⟨C, Or.inr hC, b, hb⟩

/-- Satisfaction of a clause set depends only on its variables. -/
theorem clauseSet_sat_congr {X : ClauseSet V} {v w : V → Bool}
    (h : ∀ x ∈ clauseSetVarSet X, v x = w x) : X.Sat v ↔ X.Sat w := by
  refine forall₂_congr fun C hC => exists_congr fun l => and_congr_right fun hl => ?_
  rw [h l.1 ⟨C, hC, l.2, hl⟩]

/-- Satisfaction of a DNF set depends only on its variables. -/
theorem dnfSetSat_congr {Y : ClauseSet V} {v w : V → Bool}
    (h : ∀ x ∈ clauseSetVarSet Y, v x = w x) : DNFSetSat Y v ↔ DNFSetSat Y w := by
  refine exists_congr fun T => and_congr_right fun hT =>
    forall₂_congr fun l hl => ?_
  rw [h l.1 ⟨T, hT, l.2, hl⟩]

/-- A formula in normal form `X ⟶ Y` (`main.tex:116`), where `lhs` represents the CNF `⋀ X`
and `rhs` represents the DNF `⋁ Y` (each element of `rhs` being a term / complement of a
clause). -/
@[ext]
structure NormalForm (V : Type*) where
  /-- The CNF antecedent `X` (a finite set of clauses). -/
  lhs : ClauseSet V
  /-- The DNF succedent `Y` (a finite set of terms / clause complements). -/
  rhs : ClauseSet V

/-- The associated clausal normal form `Z = X ∪ Y*` (`main.tex:116`). -/
def NormalForm.toClausal [DecidableEq V] (G : NormalForm V) : ClauseSet V :=
  G.lhs ∪ complementSet G.rhs

/-- Characterization of `NormalForm.toClausal` as `G.lhs ∪ complementSet G.rhs`. -/
theorem NormalForm.toClausal_eq [DecidableEq V] (G : NormalForm V) :
    G.toClausal = G.lhs ∪ complementSet G.rhs := by rfl

/-- Classical validity of a normal form `X ⟶ Y`: every valuation satisfying `⋀ X` also
satisfies `⋁ Y`. -/
def NormalForm.Valid (G : NormalForm V) : Prop :=
  ∀ v : V → Bool, G.lhs.Sat v → DNFSetSat G.rhs v

/-- Semantic characterization of `NormalForm.Valid`. -/
theorem NormalForm.valid_iff (G : NormalForm V) :
    G.Valid ↔ ∀ v : V → Bool, G.lhs.Sat v → DNFSetSat G.rhs v :=
  Iff.rfl

/-- If `⊥ ∈ G.lhs`, then `G` is valid. -/
theorem NormalForm.valid_of_empty_mem_lhs {G : NormalForm V} (h : ∅ ∈ G.lhs) : G.Valid :=
  fun v hsat => (not_sat_of_empty_mem h v hsat).elim

/-- If `⊤ ∈ G.rhs`, then `G` is valid. -/
theorem NormalForm.valid_of_empty_mem_rhs {G : NormalForm V} (h : ∅ ∈ G.rhs) : G.Valid :=
  fun v _ => dnfSetSat_of_empty_mem h v

/-- A normal form `X ⟶ Y` is valid iff its clausal normal form `X ∪ Y* ⟶ ⊥` is valid
(`main.tex:226`). -/
theorem NormalForm.valid_iff_clausalValid [DecidableEq V] (G : NormalForm V) :
    G.Valid ↔ ClausalValid G.toClausal := by
  simp only [NormalForm.Valid, ClausalValid, NormalForm.toClausal, clauseSet_sat_union_iff,
    sat_complementSet_iff]
  constructor
  · intro h v ⟨hL, hR⟩
    exact hR (h v hL)
  · intro h v hL
    by_contra hR
    exact h v ⟨hL, hR⟩

/-- Bridge from `Cslib.Logic.PL.CNF` and `Cslib.Logic.PL.DNF` to `NormalForm`. -/
def normalFormOfCNFDNF [DecidableEq V] (X : CNF V) (Y : DNF V) : NormalForm V where
  lhs := X.toClauseSet
  rhs := (Y.map List.toFinset).toFinset

@[simp]
theorem normalFormOfCNFDNF_lhs [DecidableEq V] (X : CNF V) (Y : DNF V) :
    (normalFormOfCNFDNF X Y).lhs = X.toClauseSet := by rfl

@[simp]
theorem normalFormOfCNFDNF_rhs [DecidableEq V] (X : CNF V) (Y : DNF V) :
    (normalFormOfCNFDNF X Y).rhs = (Y.map List.toFinset).toFinset := by rfl

/-- Semantic equivalence of `DNF.eval` and `DNFSetSat` for `normalFormOfCNFDNF`. -/
theorem dnfSetSat_of_dnf [DecidableEq V] (Y : DNF V) (v : V → Bool) :
    DNFSetSat (Y.map List.toFinset).toFinset v ↔ Y.eval v = true := by
  simp only [DNFSetSat, TermSetSat, List.mem_toFinset, List.mem_map, DNF.eval_eq_true_iff,
    Term.eval_eq_true_iff]
  constructor
  · rintro ⟨T, ⟨t, ht, rfl⟩, hv⟩
    exact ⟨t, ht, fun l hl => hv l (List.mem_toFinset.2 hl)⟩
  · rintro ⟨t, ht, hv⟩
    exact ⟨t.toFinset, ⟨t, ht, rfl⟩, fun l hl => hv l (List.mem_toFinset.1 hl)⟩

/-- Validity of `normalFormOfCNFDNF X Y` matches `X.eval v = true → Y.eval v = true`. -/
theorem normalFormOfCNFDNF_valid_iff [DecidableEq V] (X : CNF V) (Y : DNF V) :
    (normalFormOfCNFDNF X Y).Valid ↔ ∀ v : V → Bool, X.eval v = true → Y.eval v = true := by
  simp only [NormalForm.Valid, normalFormOfCNFDNF, CNF.sat_toClauseSet_iff, dnfSetSat_of_dnf]

/-! ### Rank and literal-pair splitting -/

/-- The finite set of variables `v` such that `(v, true)` and `(v, false)` occur in distinct
clauses of `Z`. -/
def splitVars [DecidableEq V] (Z : ClauseSet V) : Finset V :=
  (clauseSetVars Z).filter fun v =>
    ∃ C₁ ∈ Z, ∃ C₂ ∈ Z, C₁ ≠ C₂ ∧ (v, true) ∈ C₁ ∧ (v, false) ∈ C₂

/-- Membership in `splitVars Z`. -/
theorem mem_splitVars [DecidableEq V] {Z : ClauseSet V} {v : V} :
    v ∈ splitVars Z ↔ ∃ C₁ ∈ Z, ∃ C₂ ∈ Z, C₁ ≠ C₂ ∧ (v, true) ∈ C₁ ∧ (v, false) ∈ C₂ := by
  simp only [splitVars, Finset.mem_filter, mem_clauseSetVars, and_iff_right_iff_imp]
  rintro ⟨C₁, hC₁, _, _, _, hpos, _⟩
  exact ⟨C₁, hC₁, true, hpos⟩

/-- A variable lies in `splitVars Z` iff some literal `l` on that variable and its complement
`l.negate` occur in distinct clauses of `Z`. -/
theorem mem_splitVars_iff_literal [DecidableEq V] {Z : ClauseSet V} {l : Literal V} :
    l.1 ∈ splitVars Z ↔ ∃ C₁ ∈ Z, ∃ C₂ ∈ Z, C₁ ≠ C₂ ∧ l ∈ C₁ ∧ l.negate ∈ C₂ := by
  rcases l with ⟨v, b⟩
  rw [mem_splitVars]
  cases b
  · constructor
    · rintro ⟨C₁, hC₁, C₂, hC₂, hne, hpos, hneg⟩
      exact ⟨C₂, hC₂, C₁, hC₁, hne.symm, hneg, hpos⟩
    · rintro ⟨C₁, hC₁, C₂, hC₂, hne, hneg, hpos⟩
      exact ⟨C₂, hC₂, C₁, hC₁, hne.symm, hpos, hneg⟩
  · rfl

/-- The **rank** of a clausal normal form `Z` (`main.tex:116, 329`): the number of complementary
literal pairs `{v, ¬v}` occurring in distinct clauses of `Z`. -/
def rank [DecidableEq V] (Z : ClauseSet V) : ℕ :=
  (splitVars Z).card

/-- `rank Z` equals `(splitVars Z).card`. -/
theorem rank_eq_card_splitVars [DecidableEq V] (Z : ClauseSet V) :
    rank Z = (splitVars Z).card := by rfl

/-- `rank Z = 0` iff no literal and its complement occur in distinct clauses of `Z`. -/
theorem rank_eq_zero_iff [DecidableEq V] {Z : ClauseSet V} :
    rank Z = 0 ↔ ∀ C₁ ∈ Z, ∀ C₂ ∈ Z, C₁ ≠ C₂ → ∀ l : Literal V, l ∈ C₁ → l.negate ∉ C₂ := by
  rw [rank, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h C₁ hC₁ C₂ hC₂ hne l hl₁ hl₂
    exact h l.1 (mem_splitVars_iff_literal.2 ⟨C₁, hC₁, C₂, hC₂, hne, hl₁, hl₂⟩)
  · intro h v hv
    obtain ⟨C₁, hC₁, C₂, hC₂, hne, hpos, hneg⟩ := mem_splitVars.1 hv
    exact h C₁ hC₁ C₂ hC₂ hne (v, true) hpos hneg

/-- `0 < rank Z` iff there exists a literal `l` such that `l` and `l.negate` occur in distinct
clauses of `Z`. -/
theorem rank_pos_iff [DecidableEq V] {Z : ClauseSet V} :
    0 < rank Z ↔ ∃ l : Literal V, ∃ C₁ ∈ Z, ∃ C₂ ∈ Z, C₁ ≠ C₂ ∧ l ∈ C₁ ∧ l.negate ∈ C₂ := by
  rw [rank, Finset.card_pos]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨C₁, hC₁, C₂, hC₂, hne, hpos, hneg⟩ := mem_splitVars.1 hv
    exact ⟨(v, true), C₁, hC₁, C₂, hC₂, hne, hpos, hneg⟩
  · rintro ⟨l, C₁, hC₁, C₂, hC₂, hne, hl₁, hl₂⟩
    exact ⟨l.1, mem_splitVars_iff_literal.2 ⟨C₁, hC₁, C₂, hC₂, hne, hl₁, hl₂⟩⟩

/-- **Soundness of refutation axioms** (`main.tex:142, 170`): every clausal normal form `Z` of
rank `0` not containing the empty clause is satisfiable. -/
theorem exists_sat_of_rank_zero [DecidableEq V] {Z : ClauseSet V}
    (hrank : rank Z = 0) (hne : ∅ ∉ Z) : ∃ v : V → Bool, Z.Sat v := by
  classical
  have h0 := rank_eq_zero_iff.1 hrank
  refine ⟨fun x => decide (∃ C ∈ Z, (x, true) ∈ C), ?_⟩
  intro C hC
  have hCn : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hne (h ▸ hC)
  obtain ⟨⟨x, b⟩, hxb⟩ := hCn
  cases b
  · by_cases hpos : ∃ C' ∈ Z, (x, true) ∈ C'
    · obtain ⟨C', hC', hx'⟩ := hpos
      have heq : C' = C := by
        by_contra hneq
        exact h0 C' hC' C hC hneq (x, true) hx' hxb
      exact ⟨(x, true), heq ▸ hx', by simp only [decide_eq_true_eq]; exact ⟨C', hC', hx'⟩⟩
    · exact ⟨(x, false), hxb, by simp [hpos]⟩
  · exact ⟨(x, true), hxb, by simp only [decide_eq_true_eq]; exact ⟨C, hC, hxb⟩⟩

/-- A valid clausal normal form of rank `0` must contain the empty clause. -/
theorem empty_mem_of_rank_zero_of_clausalValid [DecidableEq V] {Z : ClauseSet V}
    (hrank : rank Z = 0) (hval : ClausalValid Z) : ∅ ∈ Z := by
  by_contra hne
  obtain ⟨v, hv⟩ := exists_sat_of_rank_zero hrank hne
  exact hval v hv

/-- A valid normal form of rank `0` has either `∅ ∈ G.lhs` ($\bot \in \mathcal{X}$) or
`∅ ∈ G.rhs` ($\top \in \mathcal{Y}$, equivalently $\bot \in \mathcal{Y}^*$) (`main.tex:230`). -/
theorem empty_mem_lhs_or_rhs_of_rank_zero [DecidableEq V] {G : NormalForm V}
    (hrank : rank G.toClausal = 0) (hval : G.Valid) : ∅ ∈ G.lhs ∨ ∅ ∈ G.rhs := by
  have hmem := empty_mem_of_rank_zero_of_clausalValid hrank
    ((NormalForm.valid_iff_clausalValid G).1 hval)
  simp only [NormalForm.toClausal, Finset.mem_union, empty_mem_complementSet_iff] at hmem
  exact hmem

/-- Left clausal splitting `F₁` eliminating literal `l` from `Z` (`main.tex:150`):
drop clauses containing `l.negate` and erase `l` from the remaining clauses. -/
def clausalSplitLeft [DecidableEq V] (Z : ClauseSet V) (l : Literal V) : ClauseSet V :=
  (Z.filter fun C => l.negate ∉ C).image (·.erase l)

/-- Right clausal splitting `F₂` eliminating literal `l.negate` from `Z` (`main.tex:154`):
drop clauses containing `l` and erase `l.negate` from the remaining clauses. -/
def clausalSplitRight [DecidableEq V] (Z : ClauseSet V) (l : Literal V) : ClauseSet V :=
  clausalSplitLeft Z l.negate

/-- Membership in `clausalSplitLeft Z l`. -/
theorem mem_clausalSplitLeft [DecidableEq V] {Z : ClauseSet V} {l : Literal V}
    {C : Finset (Literal V)} :
    C ∈ clausalSplitLeft Z l ↔ ∃ D ∈ Z, l.negate ∉ D ∧ D.erase l = C := by
  simp [clausalSplitLeft, and_assoc]

/-- Membership in `clausalSplitRight Z l`. -/
theorem mem_clausalSplitRight [DecidableEq V] {Z : ClauseSet V} {l : Literal V}
    {C : Finset (Literal V)} :
    C ∈ clausalSplitRight Z l ↔ ∃ D ∈ Z, l ∉ D ∧ D.erase l.negate = C := by
  simp [clausalSplitRight, mem_clausalSplitLeft, negate_negate]

/-- `clausalSplitLeft` distributes over union. -/
theorem clausalSplitLeft_union [DecidableEq V] (Z₁ Z₂ : ClauseSet V) (l : Literal V) :
    clausalSplitLeft (Z₁ ∪ Z₂) l = clausalSplitLeft Z₁ l ∪ clausalSplitLeft Z₂ l := by
  simp [clausalSplitLeft, Finset.filter_union, Finset.image_union]

/-- `clausalSplitRight` distributes over union. -/
theorem clausalSplitRight_union [DecidableEq V] (Z₁ Z₂ : ClauseSet V) (l : Literal V) :
    clausalSplitRight (Z₁ ∪ Z₂) l = clausalSplitRight Z₁ l ∪ clausalSplitRight Z₂ l :=
  clausalSplitLeft_union Z₁ Z₂ l.negate

/-- Neither `l` nor `l.negate` occurs in any clause of `clausalSplitLeft Z l`. -/
theorem var_not_mem_clauseSetVars_splitLeft [DecidableEq V] (Z : ClauseSet V) (l : Literal V) :
    l.1 ∉ clauseSetVars (clausalSplitLeft Z l) := by
  intro h
  obtain ⟨C, hC, b, hb⟩ := mem_clauseSetVars.1 h
  obtain ⟨D, _, hneg, rfl⟩ := mem_clausalSplitLeft.1 hC
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hb
  rcases l with ⟨v, a⟩
  cases a <;> cases b
  · exact hne rfl
  · exact hneg hmem
  · exact hneg hmem
  · exact hne rfl

/-- Variables of `clausalSplitLeft Z l` are a subset of the variables of `Z`. -/
theorem clauseSetVars_splitLeft_subset [DecidableEq V] (Z : ClauseSet V) (l : Literal V) :
    clauseSetVars (clausalSplitLeft Z l) ⊆ clauseSetVars Z := by
  intro x hx
  obtain ⟨C, hC, b, hb⟩ := mem_clauseSetVars.1 hx
  obtain ⟨D, hD, _, rfl⟩ := mem_clausalSplitLeft.1 hC
  exact mem_clauseSetVars.2 ⟨D, hD, b, Finset.mem_of_mem_erase hb⟩

/-- Variables of `clausalSplitRight Z l` are a subset of the variables of `Z`. -/
theorem clauseSetVars_splitRight_subset [DecidableEq V] (Z : ClauseSet V) (l : Literal V) :
    clauseSetVars (clausalSplitRight Z l) ⊆ clauseSetVars Z :=
  clauseSetVars_splitLeft_subset Z l.negate

/-- Every split variable of `clausalSplitLeft Z l` is a split variable of `Z` other than `l.1`. -/
theorem splitVars_splitLeft_subset_erase [DecidableEq V] (Z : ClauseSet V) (l : Literal V) :
    splitVars (clausalSplitLeft Z l) ⊆ (splitVars Z).erase l.1 := by
  intro x hx
  have hne_x : x ≠ l.1 := by
    intro heq
    have hmem : l.1 ∈ clauseSetVars (clausalSplitLeft Z l) :=
      heq ▸ (Finset.mem_filter.1 hx).1
    exact var_not_mem_clauseSetVars_splitLeft Z l hmem
  refine Finset.mem_erase.2 ⟨hne_x, ?_⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hCne, hpos, hneg⟩ := mem_splitVars.1 hx
  obtain ⟨D₁, hD₁, _, rfl⟩ := mem_clausalSplitLeft.1 hC₁
  obtain ⟨D₂, hD₂, _, rfl⟩ := mem_clausalSplitLeft.1 hC₂
  have hDne : D₁ ≠ D₂ := fun h => hCne (h ▸ rfl)
  exact mem_splitVars.2
    ⟨D₁, hD₁, D₂, hD₂, hDne, Finset.mem_of_mem_erase hpos, Finset.mem_of_mem_erase hneg⟩

/-- Eliminating a split literal strictly decreases the rank of `F₁`. -/
theorem rank_splitLeft_lt [DecidableEq V] {Z : ClauseSet V} {l : Literal V}
    (hl : l.1 ∈ splitVars Z) : rank (clausalSplitLeft Z l) < rank Z :=
  (Finset.card_le_card (splitVars_splitLeft_subset_erase Z l)).trans_lt
    (Finset.card_erase_lt_of_mem hl)

/-- Eliminating a split literal strictly decreases the rank of `F₂`. -/
theorem rank_splitRight_lt [DecidableEq V] {Z : ClauseSet V} {l : Literal V}
    (hl : l.1 ∈ splitVars Z) : rank (clausalSplitRight Z l) < rank Z :=
  rank_splitLeft_lt (l := l.negate) hl

/-- If a valuation `v` satisfies `Z` and falsifies `l`, then `v` satisfies
`clausalSplitLeft Z l`. -/
theorem sat_splitLeft_of_sat [DecidableEq V] {Z : ClauseSet V} {l : Literal V} {v : V → Bool}
    (hZ : Z.Sat v) (hl : v l.1 = !l.2) : (clausalSplitLeft Z l).Sat v := by
  intro C hC
  obtain ⟨D, hD, _, rfl⟩ := mem_clausalSplitLeft.1 hC
  obtain ⟨k, hkD, hvk⟩ := hZ D hD
  refine ⟨k, Finset.mem_erase.2 ⟨?_, hkD⟩, hvk⟩
  intro hkl
  subst hkl
  simp [hl] at hvk

/-- If a valuation `v` satisfies `clausalSplitLeft Z l`, then updating `v` at `l.1` to `!l.2`
satisfies `Z`. -/
theorem sat_of_sat_splitLeft [DecidableEq V] {Z : ClauseSet V} {l : Literal V} {v : V → Bool}
    (h : (clausalSplitLeft Z l).Sat v) : Z.Sat (Function.update v l.1 (!l.2)) := by
  intro D hD
  by_cases hneg : l.negate ∈ D
  · exact ⟨l.negate, hneg, by simp [Std.Sat.Literal.negate]⟩
  · have hmem : D.erase l ∈ clausalSplitLeft Z l :=
      mem_clausalSplitLeft.2 ⟨D, hD, hneg, rfl⟩
    obtain ⟨k, hk, hvk⟩ := h (D.erase l) hmem
    have hkne : k.1 ≠ l.1 := fun heq =>
      var_not_mem_clauseSetVars_splitLeft Z l
        (heq ▸ mem_clauseSetVars.2 ⟨D.erase l, hmem, k.2, hk⟩)
    exact ⟨k, Finset.mem_of_mem_erase hk, by simpa [Function.update_of_ne hkne] using hvk⟩

/-- **Property ($\dagger$)** (`main.tex:168`): a clausal normal form `F` is valid iff both
`F₁ = clausalSplitLeft F l` and `F₂ = clausalSplitRight F l` are valid. -/
theorem clausalValid_iff_split [DecidableEq V] (Z : ClauseSet V) (l : Literal V) :
    ClausalValid Z ↔
      ClausalValid (clausalSplitLeft Z l) ∧ ClausalValid (clausalSplitRight Z l) := by
  constructor
  · intro hZ
    constructor
    · intro v hv
      exact hZ _ (sat_of_sat_splitLeft hv)
    · intro v hv
      exact hZ _ (sat_of_sat_splitLeft hv)
  · rintro ⟨h₁, h₂⟩ v hv
    cases hval : v l.1 == l.2
    · have hne : v l.1 = !l.2 := by
        cases h1 : v l.1 <;> cases h2 : l.2 <;> simp_all
      exact h₁ v (sat_splitLeft_of_sat hv hne)
    · have heq : v l.1 = l.2 := by
        cases h1 : v l.1 <;> cases h2 : l.2 <;> simp_all
      have hne : v l.negate.1 = !l.negate.2 := by
        simpa [Std.Sat.Literal.negate] using heq
      exact h₂ v (sat_splitLeft_of_sat (l := l.negate) hv hne)

/-- Left normal-form splitting `G₁` (`main.tex:186, 256`):
in `lhs`, drop clauses with `l.negate` and erase `l`;
in `rhs`, drop terms with `l` and erase `l.negate`. -/
def NormalForm.splitLeft [DecidableEq V] (G : NormalForm V) (l : Literal V) : NormalForm V where
  lhs := clausalSplitLeft G.lhs l
  rhs := (G.rhs.filter fun T => l ∉ T).image (·.erase l.negate)

/-- Right normal-form splitting `G₂` (`main.tex:191, 260`):
in `lhs`, drop clauses with `l` and erase `l.negate`;
in `rhs`, drop terms with `l.negate` and erase `l`. -/
def NormalForm.splitRight [DecidableEq V] (G : NormalForm V) (l : Literal V) : NormalForm V :=
  G.splitLeft l.negate

/-- Left component of `G.splitLeft l`. -/
@[simp]
theorem NormalForm.lhs_splitLeft [DecidableEq V] (G : NormalForm V) (l : Literal V) :
    (G.splitLeft l).lhs = clausalSplitLeft G.lhs l := by rfl

/-- Left component of `G.splitRight l`. -/
@[simp]
theorem NormalForm.lhs_splitRight [DecidableEq V] (G : NormalForm V) (l : Literal V) :
    (G.splitRight l).lhs = clausalSplitLeft G.lhs l.negate := by rfl

/-- Membership in `(G.splitLeft l).rhs`. -/
theorem NormalForm.mem_rhs_splitLeft [DecidableEq V] {G : NormalForm V} {l : Literal V}
    {T : Finset (Literal V)} :
    T ∈ (G.splitLeft l).rhs ↔ ∃ S ∈ G.rhs, l ∉ S ∧ S.erase l.negate = T := by
  simp [NormalForm.splitLeft, and_assoc]

/-- Membership in `(G.splitRight l).rhs`. -/
theorem NormalForm.mem_rhs_splitRight [DecidableEq V] {G : NormalForm V} {l : Literal V}
    {T : Finset (Literal V)} :
    T ∈ (G.splitRight l).rhs ↔ ∃ S ∈ G.rhs, l.negate ∉ S ∧ S.erase l = T := by
  simp [NormalForm.splitRight, NormalForm.mem_rhs_splitLeft, negate_negate]

/-- Complementation commutes with erasing a literal. -/
theorem complementClause_erase [DecidableEq V] (S : Finset (Literal V)) (l : Literal V) :
    complementClause (S.erase l) = (complementClause S).erase l.negate := by
  ext k
  simp only [mem_complementClause, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hk⟩
    refine ⟨fun h => hne ?_, hk⟩
    rw [h, negate_negate]
  · rintro ⟨hne, hk⟩
    refine ⟨fun h => hne ?_, hk⟩
    rw [← negate_negate k, h]

/-- Normal-form left splitting corresponds directly to clausal left splitting (`main.tex:211`). -/
theorem NormalForm.toClausal_splitLeft [DecidableEq V] (G : NormalForm V) (l : Literal V) :
    (G.splitLeft l).toClausal = clausalSplitLeft G.toClausal l := by
  simp only [NormalForm.toClausal, NormalForm.splitLeft, clausalSplitLeft_union]
  congr 1
  ext C
  simp only [mem_complementSet, mem_clausalSplitLeft, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨S, ⟨hS, hlS⟩, hC⟩
    refine ⟨complementClause S, by simpa using hS, ?_, ?_⟩
    · simpa [mem_complementClause, negate_negate] using hlS
    · rw [← complementClause_involutive C, ← hC, complementClause_erase, negate_negate]
  · rintro ⟨D, hD, hlD, rfl⟩
    refine ⟨complementClause D, ⟨hD, ?_⟩, ?_⟩
    · simpa [mem_complementClause] using hlD
    · rw [complementClause_erase]

/-- Normal-form right splitting corresponds directly to clausal right splitting (`main.tex:211`). -/
theorem NormalForm.toClausal_splitRight [DecidableEq V] (G : NormalForm V) (l : Literal V) :
    (G.splitRight l).toClausal = clausalSplitRight G.toClausal l :=
  G.toClausal_splitLeft l.negate

/-- **Property ($\ddag$)** (`main.tex:208`): a normal form `G` is valid iff both
`G₁ = G.splitLeft l` and `G₂ = G.splitRight l` are valid. -/
theorem normalFormValid_iff_split [DecidableEq V] (G : NormalForm V) (l : Literal V) :
    G.Valid ↔ (G.splitLeft l).Valid ∧ (G.splitRight l).Valid := by
  rw [NormalForm.valid_iff_clausalValid, NormalForm.valid_iff_clausalValid,
    NormalForm.valid_iff_clausalValid, NormalForm.toClausal_splitLeft,
    NormalForm.toClausal_splitRight]
  exact clausalValid_iff_split G.toClausal l

/-- Variables of `(G.splitLeft l).lhs` are contained in those of `G.lhs`. -/
theorem NormalForm.lhs_vars_splitLeft_subset [DecidableEq V] (G : NormalForm V) (l : Literal V) :
    clauseSetVars (G.splitLeft l).lhs ⊆ clauseSetVars G.lhs :=
  clauseSetVars_splitLeft_subset G.lhs l

/-- Variables of `(G.splitRight l).lhs` are contained in those of `G.lhs`. -/
theorem NormalForm.lhs_vars_splitRight_subset [DecidableEq V] (G : NormalForm V) (l : Literal V) :
    clauseSetVars (G.splitRight l).lhs ⊆ clauseSetVars G.lhs :=
  clauseSetVars_splitRight_subset G.lhs l

/-- Variables of `(G.splitLeft l).rhs` are contained in those of `G.rhs`. -/
theorem NormalForm.rhs_vars_splitLeft_subset [DecidableEq V] (G : NormalForm V) (l : Literal V) :
    clauseSetVars (G.splitLeft l).rhs ⊆ clauseSetVars G.rhs := by
  intro x hx
  obtain ⟨T, hT, b, hb⟩ := mem_clauseSetVars.1 hx
  obtain ⟨S, hS, _, rfl⟩ := NormalForm.mem_rhs_splitLeft.1 hT
  exact mem_clauseSetVars.2 ⟨S, hS, b, Finset.mem_of_mem_erase hb⟩

/-- Variables of `(G.splitRight l).rhs` are contained in those of `G.rhs`. -/
theorem NormalForm.rhs_vars_splitRight_subset [DecidableEq V] (G : NormalForm V) (l : Literal V) :
    clauseSetVars (G.splitRight l).rhs ⊆ clauseSetVars G.rhs :=
  G.rhs_vars_splitLeft_subset l.negate

/-- If `l.1` does not occur in `G.lhs`, then `(G.splitLeft l).lhs = G.lhs`. -/
theorem NormalForm.lhs_splitLeft_eq_of_not_mem [DecidableEq V] {G : NormalForm V} {l : Literal V}
    (h : l.1 ∉ clauseSetVars G.lhs) : (G.splitLeft l).lhs = G.lhs := by
  ext C
  simp only [NormalForm.splitLeft, mem_clausalSplitLeft]
  constructor
  · rintro ⟨D, hD, _, rfl⟩
    have hlD : l ∉ D := fun hl => h (mem_clauseSetVars.2 ⟨D, hD, l.2, hl⟩)
    simpa [Finset.erase_eq_of_notMem hlD] using hD
  · intro hC
    have hlC : l ∉ C := fun hl => h (mem_clauseSetVars.2 ⟨C, hC, l.2, hl⟩)
    have hnegC : l.negate ∉ C := fun hl =>
      h (mem_clauseSetVars.2 ⟨C, hC, l.negate.2, hl⟩)
    exact ⟨C, hC, hnegC, Finset.erase_eq_of_notMem hlC⟩

/-- If `l.1` does not occur in `G.lhs`, then `(G.splitRight l).lhs = G.lhs`. -/
theorem NormalForm.lhs_splitRight_eq_of_not_mem [DecidableEq V] {G : NormalForm V} {l : Literal V}
    (h : l.1 ∉ clauseSetVars G.lhs) : (G.splitRight l).lhs = G.lhs :=
  NormalForm.lhs_splitLeft_eq_of_not_mem (l := l.negate) h

/-- If `l.1` does not occur in `G.rhs`, then `(G.splitLeft l).rhs = G.rhs`. -/
theorem NormalForm.rhs_splitLeft_eq_of_not_mem [DecidableEq V] {G : NormalForm V} {l : Literal V}
    (h : l.1 ∉ clauseSetVars G.rhs) : (G.splitLeft l).rhs = G.rhs := by
  ext T
  simp only [NormalForm.mem_rhs_splitLeft]
  constructor
  · rintro ⟨S, hS, _, rfl⟩
    have hnegS : l.negate ∉ S := fun hl =>
      h (mem_clauseSetVars.2 ⟨S, hS, l.negate.2, hl⟩)
    simpa [Finset.erase_eq_of_notMem hnegS] using hS
  · intro hT
    have hlT : l ∉ T := fun hl => h (mem_clauseSetVars.2 ⟨T, hT, l.2, hl⟩)
    have hnegT : l.negate ∉ T := fun hl =>
      h (mem_clauseSetVars.2 ⟨T, hT, l.negate.2, hl⟩)
    exact ⟨T, hT, hlT, Finset.erase_eq_of_notMem hnegT⟩

/-- If `l.1` does not occur in `G.rhs`, then `(G.splitRight l).rhs = G.rhs`. -/
theorem NormalForm.rhs_splitRight_eq_of_not_mem [DecidableEq V] {G : NormalForm V} {l : Literal V}
    (h : l.1 ∉ clauseSetVars G.rhs) : (G.splitRight l).rhs = G.rhs :=
  NormalForm.rhs_splitLeft_eq_of_not_mem (l := l.negate) h

/-- If a valuation satisfies `(G.splitLeft l).rhs` and makes `l` false (`l.negate` true), then it
satisfies `G.rhs`. -/
theorem NormalForm.dnfSetSat_of_splitLeft [DecidableEq V] {G : NormalForm V} {l : Literal V}
    {v : V → Bool} (h : DNFSetSat (G.splitLeft l).rhs v) (hl : v l.1 = !l.2) :
    DNFSetSat G.rhs v := by
  obtain ⟨T, hT, hvT⟩ := h
  obtain ⟨S, hS, _, rfl⟩ := NormalForm.mem_rhs_splitLeft.1 hT
  refine ⟨S, hS, fun k hkS => ?_⟩
  by_cases hk : k = l.negate
  · subst hk
    simpa [Std.Sat.Literal.negate] using hl
  · exact hvT k (Finset.mem_erase.2 ⟨hk, hkS⟩)

/-- If a valuation satisfies `(G.splitRight l).rhs` and makes `l` true, then it satisfies
`G.rhs`. -/
theorem NormalForm.dnfSetSat_of_splitRight [DecidableEq V] {G : NormalForm V} {l : Literal V}
    {v : V → Bool} (h : DNFSetSat (G.splitRight l).rhs v) (hl : v l.1 = l.2) :
    DNFSetSat G.rhs v :=
  NormalForm.dnfSetSat_of_splitLeft (l := l.negate) h (by simpa [Std.Sat.Literal.negate] using hl)

end ClauseAndNormalForms

end Papers.arxiv_2603_15876
