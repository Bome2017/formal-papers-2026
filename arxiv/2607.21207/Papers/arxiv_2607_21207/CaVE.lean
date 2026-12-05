module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Guo, Ajay Bansal, "CaVE: A
   Constraint Storage Approach to Handling Integrity Constraints", arXiv:2607.21207,
   https://arxiv.org/abs/2607.21207, DOI: https://doi.org/10.4204/EPTCS.450.32. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21207.LogicPrograms
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Constraints as Verifiers and Emitters (CaVE): Syntax, Linearization, and Grounding

Formalization of Section 4 (Definitions 4.1–4.5 and 4.7–4.9, unique-variable normalization,
propositional/constant CaVE reductions, and finite-domain Grounded CaVE) of Xiangyu Guo and Ajay
Bansal, *"CaVE: A Constraint Storage Approach to Handling Integrity Constraints"*
(`arXiv:2607.21207`, `main.tex`).

## Main definitions

- `Term`, `GroundAtom`, `PredAtom`: Herbrand terms, ground atoms, and predicate atoms over
  predicates `Pred`, arities `arity : Pred → ℕ`, domain constants `Dom`, and variables `Var`.
- `IsEmitter` (Definition 4.2, `main.tex:339–341`), `PredAtom.IsConstantEmitter` (Definition 4.3,
  `def:constant-emitter`, `main.tex:345–348`), and `PredAtom.IsVariableEmitter` (Definition 4.4,
  `def:variable-emitter`, `main.tex:349–352`).
- `Verifier` (Definition 4.5, `main.tex:355–357`): computable boolean verifier expressions over an
  explicit variable list, with equality verifiers `Verifier.eq` and renaming `Verifier.rename`.
- `ConstraintHandler` (Definition 4.1, `def:constraint-handler`, `main.tex:327–338`): integrity
  constraints partitioned into positive/negative emitters and positive/negative verifiers.
- `ConstraintHandler.linearize` (`main.tex:415–418`): suffix-indexing transformation converting
  repeated emitter variables into unique variables coupled by equality verifiers.
- `ConstraintHandler.groundAll` (Definition 4.9, `corollary:grounded-CaVE`, `main.tex:420–435`):
  finite grounding of a predicate constraint handler over per-variable finite domains.

## Main results

- `ConstraintHandler.linearize_uniqueEmitterVars`, `ConstraintHandler.linearize_isSafe`, and
  `ConstraintHandler.linearize_violated_iff`: the unique-variable normalization yields pairwise
  distinct emitter variables, preserves safety, and is semantically equivalent (`main.tex:415–418`).
- `propositional_cave_equiv` (Definition 4.7, `lemma:CaVE`, `main.tex:375–390`): propositional
  constraint handlers behave identically to propositional integrity constraints.
- `constant_cave_equiv` and `constant_cave_with_closed_verifiers` (Definition 4.8,
  `corollary:constant-CaVE`, `main.tex:394–406`): constant-emitter handlers reduce to ground
  propositional integrity constraints.
- `grounding_card_eq_prod` and `grounded_cave_satisfied_iff` (Definition 4.9,
  `corollary:grounded-CaVE`, `main.tex:420–435`): grounding yields the Cartesian-product number
  of groundings and is equivalent to the predicate constraint handler.
-/

public section

namespace Papers.arxiv_2607_21207

universe u v w

/-! ### Herbrand terms, atoms, emitters, and verifiers (Definitions 4.2–4.5) -/

/-- A Herbrand term over domain constants `Dom` and variables `Var`. -/
inductive Term (Dom : Type v) (Var : Type w) : Type (max v w) where
  /-- A constant symbol from `Dom`. -/
  | const (c : Dom)
  /-- A logical variable from `Var`. -/
  | var (x : Var)
  deriving DecidableEq

/-- Evaluate a term under a variable assignment `σ : Var → Dom`. -/
def Term.eval {Dom : Type v} {Var : Type w} (σ : Var → Dom) : Term Dom Var → Dom
  | .const c => c
  | .var x => σ x

/-- Evaluating a constant term returns the constant. -/
@[simp]
theorem Term.eval_const {Dom : Type v} {Var : Type w} (σ : Var → Dom) (c : Dom) :
    (Term.const (Var := Var) c).eval σ = c := by rfl

/-- Evaluating a variable term applies the assignment. -/
@[simp]
theorem Term.eval_var {Dom : Type v} {Var : Type w} (σ : Var → Dom) (x : Var) :
    (Term.var (Dom := Dom) x).eval σ = σ x := by rfl

/-- The list of variable occurrences in a term (`[]` for a constant, `[x]` for a variable). -/
def Term.vars {Dom : Type v} {Var : Type w} : Term Dom Var → List Var
  | .const _ => []
  | .var x => [x]

/-- A constant term has no variables. -/
@[simp]
theorem Term.vars_const {Dom : Type v} {Var : Type w} (c : Dom) :
    (Term.const (Var := Var) c).vars = [] := by rfl

/-- A variable term has singleton variable list `[x]`. -/
@[simp]
theorem Term.vars_var {Dom : Type v} {Var : Type w} (x : Var) :
    (Term.var (Dom := Dom) x).vars = [x] := by rfl

/-- Rename variables inside a term via `r : Var → Var'`. -/
def Term.rename {Dom : Type v} {Var : Type w} {Var' : Type*} (r : Var → Var') :
    Term Dom Var → Term Dom Var'
  | .const c => .const c
  | .var x => .var (r x)

/-- Evaluation of a renamed term composes the assignment with the renaming. -/
theorem Term.eval_rename {Dom : Type v} {Var : Type w} {Var' : Type*}
    (r : Var → Var') (σ : Var' → Dom) (t : Term Dom Var) :
    (t.rename r).eval σ = t.eval (σ ∘ r) := by
  cases t <;> rfl

/-- A ground predicate atom `p(d₁, …, d_k)` over predicates `Pred`, arity `arity`, and domain
`Dom`. -/
@[ext]
structure GroundAtom (Pred : Type u) (arity : Pred → ℕ) (Dom : Type v) : Type (max u v) where
  /-- Predicate symbol. -/
  pred : Pred
  /-- Ground arguments from `Dom`. -/
  args : Fin (arity pred) → Dom

instance instDecidableEqGroundAtom {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v}
    [DecidableEq Pred] [DecidableEq Dom] :
    DecidableEq (GroundAtom Pred arity Dom) := fun a b ↦
  if h : a.pred = b.pred then
    match a, b, h with
    | ⟨p, fa⟩, ⟨_, fb⟩, rfl =>
      if hf : ∀ i : Fin (arity p), fa i = fb i then
        isTrue (by congr; funext i; exact hf i)
      else
        isFalse (fun heq ↦ hf (fun i ↦ by cases heq; rfl))
  else
    isFalse (fun heq ↦ h (congrArg GroundAtom.pred heq))

/-- A predicate atom `p(t₁, …, t_k)` with term arguments over `Dom` and `Var`. -/
@[ext]
structure PredAtom (Pred : Type u) (arity : Pred → ℕ) (Dom : Type v) (Var : Type w) :
    Type (max u v w) where
  /-- Predicate symbol. -/
  pred : Pred
  /-- Term arguments of the predicate. -/
  args : Fin (arity pred) → Term Dom Var

/-- Ground a predicate atom under an assignment `σ : Var → Dom`. -/
@[expose]
def PredAtom.ground {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred arity Dom Var) (σ : Var → Dom) : GroundAtom Pred arity Dom where
  pred := a.pred
  args i := (a.args i).eval σ

/-- The predicate of `a.ground σ` is `a.pred`. -/
@[simp]
theorem PredAtom.ground_pred {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred arity Dom Var) (σ : Var → Dom) :
    (a.ground σ).pred = a.pred := rfl

/-- The arguments of `a.ground σ` are obtained by evaluating `a.args` at `σ`. -/
theorem PredAtom.ground_args {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred arity Dom Var) (σ : Var → Dom) (i : Fin (arity a.pred)) :
    (a.ground σ).args i = (a.args i).eval σ := rfl

/-- The ordered list of all variable occurrences appearing in a predicate atom. -/
def PredAtom.vars {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred arity Dom Var) : List Var :=
  (List.finRange (arity a.pred)).flatMap (fun i ↦ (a.args i).vars)

/-- Membership in `a.vars`. -/
theorem PredAtom.mem_vars_iff {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred arity Dom Var) (x : Var) :
    x ∈ a.vars ↔ ∃ i : Fin (arity a.pred), x ∈ (a.args i).vars := by
  unfold PredAtom.vars
  simp [List.mem_flatMap]

/-- A predicate atom is an emitter relative to a ground normal program `P` iff its predicate symbol
appears as the head predicate of a clause in `P` (Definition 4.2, `main.tex:339–341`). -/
def IsEmitter {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    (P : NormalProgram (GroundAtom Pred arity Dom))
    (a : PredAtom Pred arity Dom Var) : Prop :=
  ∃ c ∈ P, c.head.pred = a.pred

/-- A constant emitter has only constant term arguments and thus emits only a truth value
(Definition 4.3, `def:constant-emitter`, `main.tex:345–348`). -/
def PredAtom.IsConstantEmitter {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred arity Dom Var) : Prop :=
  ∀ i, ∃ c, a.args i = .const c

/-- A variable emitter contains at least one variable argument and thus emits both a truth value
and symbol bindings (Definition 4.4, `def:variable-emitter`, `main.tex:349–352`). -/
def PredAtom.IsVariableEmitter {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred arity Dom Var) : Prop :=
  ∃ i x, a.args i = .var x

/-- Every emitter is either a constant emitter or a variable emitter (exclusively). -/
theorem PredAtom.isVariableEmitter_iff_not_isConstantEmitter {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} (a : PredAtom Pred arity Dom Var) :
    a.IsVariableEmitter ↔ ¬ a.IsConstantEmitter := by
  constructor
  · rintro ⟨i, x, hx⟩ hconst
    rcases hconst i with ⟨c, hc⟩
    rw [hx] at hc
    cases hc
  · intro hnot
    unfold IsConstantEmitter at hnot
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    cases harg : a.args i with
    | const c => exact absurd harg (hi c)
    | var x => exact ⟨i, x, harg⟩

/-- A predicate atom is a constant emitter iff its variable list is empty. -/
theorem PredAtom.isConstantEmitter_iff_vars_nil {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} (a : PredAtom Pred arity Dom Var) :
    a.IsConstantEmitter ↔ a.vars = [] := by
  constructor
  · intro h
    unfold PredAtom.vars
    rw [List.flatMap_eq_nil_iff]
    intro i _
    rcases h i with ⟨c, hc⟩
    simp [hc]
  · intro h i
    unfold PredAtom.vars at h
    rw [List.flatMap_eq_nil_iff] at h
    have hi := h i (List.mem_finRange i)
    cases harg : a.args i with
    | const c => exact ⟨c, rfl⟩
    | var x =>
      rw [harg] at hi
      simp at hi

/-- Grounding a constant emitter does not depend on the variable assignment. -/
theorem PredAtom.ground_eq_of_isConstantEmitter {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} {a : PredAtom Pred arity Dom Var}
    (h : a.IsConstantEmitter) (σ τ : Var → Dom) :
    a.ground σ = a.ground τ := by
  cases a with
  | mk p args =>
    change GroundAtom.mk p _ = GroundAtom.mk p _
    congr 1
    funext i
    rcases h i with ⟨c, hc⟩
    dsimp only at hc
    change (args i).eval σ = (args i).eval τ
    rw [hc]
    rfl

/-- Grounding a predicate atom depends only on the values of variables in `a.vars`. -/
theorem PredAtom.ground_congr {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} {a : PredAtom Pred arity Dom Var}
    {σ τ : Var → Dom} (h : ∀ x ∈ a.vars, σ x = τ x) :
    a.ground σ = a.ground τ := by
  cases a with
  | mk p args =>
    ext1
    · rfl
    · refine heq_of_eq (funext fun i ↦ ?_)
      dsimp only [PredAtom.ground]
      cases harg : args i with
      | const c => rfl
      | var x =>
        apply h x
        rw [PredAtom.mem_vars_iff]
        exact ⟨i, by simp [harg]⟩

/-- Every atom over a propositional signature (`arity = fun _ ↦ 0`) is a constant emitter. -/
theorem PredAtom.isConstantEmitter_of_arity_zero {Pred : Type u} {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred (fun _ ↦ 0) Dom Var) :
    a.IsConstantEmitter :=
  fun i ↦ Fin.elim0 i

/-- A verifier is a computable boolean expression over an explicit list of variables that receives
and verifies symbols emitted during resolution (Definition 4.5, `main.tex:355–357`). -/
structure Verifier (Dom : Type v) (Var : Type w) : Type (max v w) where
  /-- Variables read by this verifier. -/
  vars : List Var
  /-- Boolean decision procedure on the tuple of bound values. -/
  check : (Fin vars.length → Dom) → Bool

/-- Evaluate a verifier under a total variable assignment `σ : Var → Dom`. -/
def Verifier.eval {Dom : Type v} {Var : Type w} (v : Verifier Dom Var) (σ : Var → Dom) : Bool :=
  v.check (fun i ↦ σ (v.vars.get i))

/-- Characterization of `Verifier.eval`. -/
theorem Verifier.eval_eq_check {Dom : Type v} {Var : Type w}
    (v : Verifier Dom Var) (σ : Var → Dom) :
    v.eval σ = v.check (fun i ↦ σ (v.vars.get i)) := by rfl

/-- Evaluation of a verifier depends only on the variables in `v.vars`. -/
theorem Verifier.eval_congr {Dom : Type v} {Var : Type w} {v : Verifier Dom Var}
    {σ τ : Var → Dom} (h : ∀ x ∈ v.vars, σ x = τ x) :
    v.eval σ = v.eval τ := by
  unfold Verifier.eval
  congr 1
  funext i
  exact h (v.vars.get i) (List.get_mem v.vars i)

/-- A closed verifier has no free variables (`vars = []`) and evaluates to a constant boolean. -/
theorem Verifier.eval_eq_of_vars_nil {Dom : Type v} {Var : Type w} {v : Verifier Dom Var}
    (h : v.vars = []) (σ τ : Var → Dom) :
    v.eval σ = v.eval τ :=
  v.eval_congr (fun _ hx ↦ by rw [h] at hx; cases hx)

/-- Equality verifier `x = y` between two variables (`main.tex:417`). -/
def Verifier.eq {Dom : Type v} {Var : Type w} [DecidableEq Dom] (x y : Var) : Verifier Dom Var where
  vars := [x, y]
  check f := decide (f ⟨0, Nat.zero_lt_succ 1⟩ = f ⟨1, Nat.lt_succ_self 1⟩)

/-- `Verifier.eq x y` evaluates to `true` iff `σ x = σ y`. -/
theorem Verifier.eval_eq_iff {Dom : Type v} {Var : Type w} [DecidableEq Dom]
    (x y : Var) (σ : Var → Dom) :
    (Verifier.eq (Dom := Dom) x y).eval σ = true ↔ σ x = σ y := by
  simp [Verifier.eq, Verifier.eval]

/-- The variable list of `Verifier.eq x y` is `[x, y]`. -/
@[simp]
theorem Verifier.eq_vars {Dom : Type v} {Var : Type w} [DecidableEq Dom] (x y : Var) :
    (Verifier.eq (Dom := Dom) x y).vars = [x, y] := by rfl

/-- Rename variables inside a verifier via `r : Var → Var'`. -/
def Verifier.rename {Dom : Type v} {Var : Type w} {Var' : Type*}
    (r : Var → Var') (v : Verifier Dom Var) : Verifier Dom Var' where
  vars := v.vars.map r
  check f := v.check (fun i ↦ f ⟨i.1, by simp [i.2]⟩)

/-- Evaluation of a renamed verifier composes the assignment with the renaming. -/
theorem Verifier.eval_rename {Dom : Type v} {Var : Type w} {Var' : Type*}
    (r : Var → Var') (v : Verifier Dom Var) (σ : Var' → Dom) :
    (v.rename r).eval σ = v.eval (σ ∘ r) := by
  simp [Verifier.rename, Verifier.eval]

/-! ### Constraint handlers (Definition 4.1) -/

/-- A CaVE constraint handler splitting an integrity constraint into positive/negative emitters and
positive/negative verifiers (Definition 4.1, `def:constraint-handler`, `main.tex:327–338`). -/
@[ext]
structure ConstraintHandler (Pred : Type u) (arity : Pred → ℕ)
    (Dom : Type v) (Var : Type w) : Type (max u v w) where
  /-- Positive emitter atoms `E₁, …, Eₙ`. -/
  posEmitters : List (PredAtom Pred arity Dom Var)
  /-- Negated emitter atoms `Eₙ₊₁, …, Eₘ`. -/
  negEmitters : List (PredAtom Pred arity Dom Var)
  /-- Positive verifiers `V₁, …, Vᵢ`. -/
  posVerifiers : List (Verifier Dom Var)
  /-- Negated verifiers `Vᵢ₊₁, …, Vⱼ`. -/
  negVerifiers : List (Verifier Dom Var)

/-- Evaluate the conjunction of all positive and negated verifiers under `σ`. -/
def ConstraintHandler.verifiersHold {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) (σ : Var → Dom) : Bool :=
  (h.posVerifiers.all fun v ↦ v.eval σ) && (h.negVerifiers.all fun v ↦ !(v.eval σ))

/-- Characterization of `verifiersHold h σ = true`. -/
theorem ConstraintHandler.verifiersHold_eq_true_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) (σ : Var → Dom) :
    h.verifiersHold σ = true ↔
      (∀ v ∈ h.posVerifiers, v.eval σ = true) ∧
      (∀ v ∈ h.negVerifiers, v.eval σ = false) := by
  simp [ConstraintHandler.verifiersHold, Bool.and_eq_true, List.all_eq_true]

/-- The emitters of `h` match interpretation `M` under substitution `σ`. -/
def ConstraintHandler.EmittersMatch {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (M : Set (GroundAtom Pred arity Dom)) (σ : Var → Dom) : Prop :=
  (∀ e ∈ h.posEmitters, e.ground σ ∈ M) ∧ (∀ e ∈ h.negEmitters, e.ground σ ∉ M)

/-- Characterization of `ConstraintHandler.EmittersMatch`. -/
theorem ConstraintHandler.emittersMatch_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (M : Set (GroundAtom Pred arity Dom)) (σ : Var → Dom) :
    h.EmittersMatch M σ ↔
      (∀ e ∈ h.posEmitters, e.ground σ ∈ M) ∧ (∀ e ∈ h.negEmitters, e.ground σ ∉ M) :=
  Iff.rfl

/-- A constraint handler is violated at assignment `σ` in interpretation `M` iff all emitter
literals hold in `M` and all verifiers evaluate to true (`main.tex:359`). -/
def ConstraintHandler.ViolatedAt {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (M : Set (GroundAtom Pred arity Dom)) (σ : Var → Dom) : Prop :=
  h.EmittersMatch M σ ∧ h.verifiersHold σ = true

/-- Characterization of `ConstraintHandler.ViolatedAt`. -/
theorem ConstraintHandler.violatedAt_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (M : Set (GroundAtom Pred arity Dom)) (σ : Var → Dom) :
    h.ViolatedAt M σ ↔ h.EmittersMatch M σ ∧ h.verifiersHold σ = true :=
  Iff.rfl

/-- A constraint handler is violated by `M` if some assignment `σ` violates it. -/
def ConstraintHandler.Violated {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (M : Set (GroundAtom Pred arity Dom)) : Prop :=
  ∃ σ : Var → Dom, h.ViolatedAt M σ

/-- Characterization of `ConstraintHandler.Violated`. -/
theorem ConstraintHandler.violated_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) (M : Set (GroundAtom Pred arity Dom)) :
    h.Violated M ↔ ∃ σ : Var → Dom, h.ViolatedAt M σ :=
  Iff.rfl

/-- A constraint handler is satisfied by `M` iff no assignment violates it. -/
def ConstraintHandler.Satisfied {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (M : Set (GroundAtom Pred arity Dom)) : Prop :=
  ¬ h.Violated M

/-- Characterization of `ConstraintHandler.Satisfied`. -/
theorem ConstraintHandler.satisfied_iff_not_violated {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) (M : Set (GroundAtom Pred arity Dom)) :
    h.Satisfied M ↔ ¬ h.Violated M :=
  Iff.rfl

/-- Ordered list of all variable occurrences across all emitters of `h`. -/
def ConstraintHandler.emitterVars {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) : List Var :=
  (h.posEmitters ++ h.negEmitters).flatMap PredAtom.vars

/-- Membership in `h.emitterVars`. -/
theorem ConstraintHandler.mem_emitterVars_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) (x : Var) :
    x ∈ h.emitterVars ↔ ∃ e ∈ h.posEmitters ++ h.negEmitters, x ∈ e.vars := by
  unfold ConstraintHandler.emitterVars
  exact List.mem_flatMap

/-- Ordered list of all variable occurrences in emitters and verifiers of `h`. -/
def ConstraintHandler.allVars {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) : List Var :=
  h.emitterVars ++ (h.posVerifiers ++ h.negVerifiers).flatMap Verifier.vars

/-- Membership in `h.allVars`. -/
theorem ConstraintHandler.mem_allVars_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) (x : Var) :
    x ∈ h.allVars ↔
      x ∈ h.emitterVars ∨ ∃ v ∈ h.posVerifiers ++ h.negVerifiers, x ∈ v.vars := by
  unfold ConstraintHandler.allVars
  rw [List.mem_append, List.mem_flatMap]

/-- Violation restricted to per-variable domains `dom : Var → Set Dom`. -/
def ConstraintHandler.ViolatedIn {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (dom : Var → Set Dom) (M : Set (GroundAtom Pred arity Dom)) : Prop :=
  ∃ σ : Var → Dom, (∀ x ∈ h.allVars, σ x ∈ dom x) ∧ h.ViolatedAt M σ

/-- Characterization of `ConstraintHandler.ViolatedIn`. -/
theorem ConstraintHandler.violatedIn_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (dom : Var → Set Dom) (M : Set (GroundAtom Pred arity Dom)) :
    h.ViolatedIn dom M ↔
      ∃ σ : Var → Dom, (∀ x ∈ h.allVars, σ x ∈ dom x) ∧ h.ViolatedAt M σ :=
  Iff.rfl

/-- Satisfaction restricted to per-variable domains `dom : Var → Set Dom`. -/
def ConstraintHandler.SatisfiedIn {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (dom : Var → Set Dom) (M : Set (GroundAtom Pred arity Dom)) : Prop :=
  ¬ h.ViolatedIn dom M

/-- Characterization of `ConstraintHandler.SatisfiedIn`. -/
theorem ConstraintHandler.satisfiedIn_iff_not_violatedIn {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (dom : Var → Set Dom) (M : Set (GroundAtom Pred arity Dom)) :
    h.SatisfiedIn dom M ↔ ¬ h.ViolatedIn dom M :=
  Iff.rfl

/-- When every variable domain is `Set.univ`, `SatisfiedIn` coincides with `Satisfied`. -/
theorem ConstraintHandler.satisfiedIn_univ_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) (M : Set (GroundAtom Pred arity Dom)) :
    h.SatisfiedIn (fun _ ↦ Set.univ) M ↔ h.Satisfied M := by
  simp [ConstraintHandler.SatisfiedIn, ConstraintHandler.ViolatedIn,
    ConstraintHandler.Satisfied, ConstraintHandler.Violated]

private lemma list_all_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x (by simp), ih (fun y hy ↦ h y (by simp [hy]))]

/-- Violation at `σ` depends only on the values of variables in `h.allVars`. -/
theorem ConstraintHandler.violatedAt_congr {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    {h : ConstraintHandler Pred arity Dom Var} {M : Set (GroundAtom Pred arity Dom)}
    {σ τ : Var → Dom} (heq : ∀ x ∈ h.allVars, σ x = τ x) :
    h.ViolatedAt M σ ↔ h.ViolatedAt M τ := by
  have hmem_pos : ∀ e ∈ h.posEmitters, ∀ x ∈ e.vars, x ∈ h.allVars := fun e he x hx ↦ by
    unfold ConstraintHandler.allVars ConstraintHandler.emitterVars
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, List.mem_append_left _ he, hx⟩)
  have hmem_neg : ∀ e ∈ h.negEmitters, ∀ x ∈ e.vars, x ∈ h.allVars := fun e he x hx ↦ by
    unfold ConstraintHandler.allVars ConstraintHandler.emitterVars
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, List.mem_append_right _ he, hx⟩)
  have hmem_pv : ∀ v ∈ h.posVerifiers, ∀ x ∈ v.vars, x ∈ h.allVars := fun v hv x hx ↦ by
    unfold ConstraintHandler.allVars
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_append_left _ hv, hx⟩)
  have hmem_nv : ∀ v ∈ h.negVerifiers, ∀ x ∈ v.vars, x ∈ h.allVars := fun v hv x hx ↦ by
    unfold ConstraintHandler.allVars
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_append_right _ hv, hx⟩)
  have hvhold : h.verifiersHold σ = h.verifiersHold τ := by
    unfold ConstraintHandler.verifiersHold
    congr 1
    · exact list_all_congr fun v hv ↦ v.eval_congr fun x hx ↦ heq x (hmem_pv v hv x hx)
    · exact list_all_congr fun v hv ↦
        congrArg (!·) (v.eval_congr fun x hx ↦ heq x (hmem_nv v hv x hx))
  unfold ConstraintHandler.ViolatedAt ConstraintHandler.EmittersMatch
  rw [hvhold]
  refine and_congr (and_congr ?_ ?_) Iff.rfl
  · refine forall₂_congr fun e he ↦ ?_
    rw [PredAtom.ground_congr (fun x hx ↦ heq x (hmem_pos e he x hx))]
  · refine forall₂_congr fun e he ↦ ?_
    rw [PredAtom.ground_congr (fun x hx ↦ heq x (hmem_neg e he x hx))]

/-- All emitter variable occurrences are pairwise distinct (`main.tex:411–418`). -/
def ConstraintHandler.UniqueEmitterVars {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) : Prop :=
  h.emitterVars.Nodup

/-- Characterization of `ConstraintHandler.UniqueEmitterVars`. -/
theorem ConstraintHandler.uniqueEmitterVars_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} (h : ConstraintHandler Pred arity Dom Var) :
    h.UniqueEmitterVars ↔ h.emitterVars.Nodup :=
  Iff.rfl

/-- A constraint handler is safe (range-restricted) iff every variable read by a verifier is
emitted by at least one emitter (`main.tex:354, 411, 804`). -/
def ConstraintHandler.IsSafe {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) : Prop :=
  ∀ x ∈ (h.posVerifiers ++ h.negVerifiers).flatMap Verifier.vars, x ∈ h.emitterVars

/-- Characterization of `ConstraintHandler.IsSafe`. -/
theorem ConstraintHandler.isSafe_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} (h : ConstraintHandler Pred arity Dom Var) :
    h.IsSafe ↔ ∀ x ∈ (h.posVerifiers ++ h.negVerifiers).flatMap Verifier.vars, x ∈ h.emitterVars :=
  Iff.rfl

/-- Ground the emitter part of a constraint handler under `σ` into a propositional integrity
constraint over `GroundAtom`. -/
def ConstraintHandler.toGroundConstraint {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) (σ : Var → Dom) :
    IntegrityConstraint (GroundAtom Pred arity Dom) where
  posBody := h.posEmitters.map (·.ground σ)
  negBody := h.negEmitters.map (·.ground σ)

/-- The emitter part of `h` matches `M` at `σ` iff the ground integrity constraint
`h.toGroundConstraint σ` is violated by `M`. -/
theorem ConstraintHandler.emittersMatch_iff_toGroundConstraint_violated
    {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (M : Set (GroundAtom Pred arity Dom)) (σ : Var → Dom) :
    h.EmittersMatch M σ ↔ (h.toGroundConstraint σ).Violated M := by
  rw [ConstraintHandler.emittersMatch_iff, IntegrityConstraint.violated_iff]
  simp [ConstraintHandler.toGroundConstraint]

/-! ### Unique-variable normalization (`main.tex:415–418`) -/

private def freshenAtom {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred arity Dom Var) (next : ℕ) :
    PredAtom Pred arity Dom (Var × ℕ) × ℕ :=
  let countBefore (i : Fin (arity a.pred)) : ℕ :=
    ((List.finRange (arity a.pred)).take i.1).foldl
      (fun acc j ↦ acc + (a.args j).vars.length) 0
  let total : ℕ :=
    (List.finRange (arity a.pred)).foldl (fun acc j ↦ acc + (a.args j).vars.length) 0
  (⟨a.pred, fun i ↦
    match a.args i with
    | .const c => .const c
    | .var x => .var (x, next + countBefore i)⟩, next + total)

private lemma foldl_add_length_eq_sum {α : Type*} {β : Type*}
    (l : List α) (f : α → List β) (acc : ℕ) :
    l.foldl (fun a j ↦ a + (f j).length) acc = acc + (l.flatMap f).length := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.length_append, ih]
    omega

private lemma range'_append_one (s m n : ℕ) :
    List.range' s m ++ List.range' (s + m) n = List.range' s (m + n) := by
  have h := List.range'_append (s := s) (m := m) (n := n) (step := 1)
  simp only [Nat.one_mul] at h
  exact h

private lemma freshenAtom_vars_snd {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred arity Dom Var) (next : ℕ) :
    ((freshenAtom a next).1.vars.map Prod.snd) =
      List.range' next a.vars.length ∧
    ((freshenAtom a next).1.vars.map Prod.fst) = a.vars ∧
    (freshenAtom a next).2 = next + a.vars.length := by
  have htotal :
      (List.finRange (arity a.pred)).foldl (fun acc j ↦ acc + (a.args j).vars.length) 0 =
        a.vars.length := by
    rw [foldl_add_length_eq_sum, Nat.zero_add]
    rfl
  let f1 (i : Fin (arity a.pred)) : List (Var × ℕ) := ((freshenAtom a next).1.args i).vars
  let f0 (i : Fin (arity a.pred)) : List Var := (a.args i).vars
  have hstep : ∀ k ≤ arity a.pred,
      let l := (List.finRange (arity a.pred)).take k
      (l.flatMap f1).map Prod.snd = List.range' next (l.flatMap f0).length ∧
      (l.flatMap f1).map Prod.fst = l.flatMap f0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < arity a.pred := Nat.lt_of_succ_le hk
      have htake : (List.finRange (arity a.pred)).take (k + 1) =
          (List.finRange (arity a.pred)).take k ++ [⟨k, hk'⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk'])]
        simp [List.getElem_finRange]
      rcases ih (Nat.le_of_lt hk') with ⟨ih1, ih2⟩
      have hcb :
          ((List.finRange (arity a.pred)).take k).foldl
            (fun acc j ↦ acc + (a.args j).vars.length) 0 =
          (((List.finRange (arity a.pred)).take k).flatMap f0).length := by
        rw [foldl_add_length_eq_sum, Nat.zero_add]
      dsimp only
      rw [htake, List.flatMap_append, List.flatMap_append, List.map_append, List.map_append,
        List.length_append]
      cases harg : a.args ⟨k, hk'⟩ with
      | const c =>
        have hf1 : f1 ⟨k, hk'⟩ = [] := by simp [f1, freshenAtom, harg]
        have hf0 : f0 ⟨k, hk'⟩ = [] := by simp [f0, harg]
        simp only [List.flatMap_cons, List.flatMap_nil, hf1, hf0, List.append_nil,
          List.map_nil, List.length_nil, Nat.add_zero]
        exact ⟨ih1, ih2⟩
      | var x =>
        have hf1 : f1 ⟨k, hk'⟩ =
            [(x, next + (((List.finRange (arity a.pred)).take k).flatMap f0).length)] := by
          simp [f1, freshenAtom, harg, hcb]
        have hf0 : f0 ⟨k, hk'⟩ = [x] := by simp [f0, harg]
        simp only [List.flatMap_cons, List.flatMap_nil, hf1, hf0, List.append_nil,
          List.map_cons, List.map_nil, List.length_singleton]
        refine ⟨?_, ?_⟩
        · rw [ih1]
          exact range'_append_one next _ 1
        · rw [ih2]
  have hfull := hstep (arity a.pred) le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  exact ⟨hfull.1, hfull.2, by simp [freshenAtom, htotal]⟩

private def freshenAtomList {Pred : Type u} {arity : Pred → ℕ} {Dom : Type v} {Var : Type w} :
    List (PredAtom Pred arity Dom Var) → ℕ →
    List (PredAtom Pred arity Dom (Var × ℕ)) × ℕ
  | [], next => ([], next)
  | a :: as, next =>
    let (a', next1) := freshenAtom a next
    let (as', next2) := freshenAtomList as next1
    (a' :: as', next2)

private lemma freshenAtomList_spec {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (as : List (PredAtom Pred arity Dom Var)) (next : ℕ) :
    (((freshenAtomList as next).1.flatMap PredAtom.vars).map Prod.snd) =
      List.range' next (as.flatMap PredAtom.vars).length ∧
    (((freshenAtomList as next).1.flatMap PredAtom.vars).map Prod.fst) =
      as.flatMap PredAtom.vars ∧
    (freshenAtomList as next).2 = next + (as.flatMap PredAtom.vars).length := by
  induction as generalizing next with
  | nil => simp [freshenAtomList]
  | cons a as ih =>
    simp only [freshenAtomList, List.flatMap_cons, List.map_append, List.length_append]
    rcases freshenAtom_vars_snd a next with ⟨h1, h2, h3⟩
    rcases ih (freshenAtom a next).2 with ⟨ih1, ih2, ih3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, ih1, h3]
      exact range'_append_one next _ _
    · rw [h2, ih2]
    · rw [ih3, h3, Nat.add_assoc]

private lemma freshenAtom_ground_eq {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (a : PredAtom Pred arity Dom Var) (next : ℕ)
    (σ : Var → Dom) (σ' : Var × ℕ → Dom)
    (hagree : ∀ p ∈ (freshenAtom a next).1.vars, σ' p = σ p.1) :
    (freshenAtom a next).1.ground σ' = a.ground σ := by
  ext1
  · rfl
  · refine heq_of_eq (funext fun i ↦ ?_)
    dsimp only [PredAtom.ground, freshenAtom]
    cases harg : a.args i with
    | const c => rfl
    | var x =>
      simp only [Term.eval_var]
      apply hagree (x, next + ((List.finRange (arity a.pred)).take i.1).foldl
        (fun acc j ↦ acc + (a.args j).vars.length) 0)
      rw [PredAtom.mem_vars_iff]
      exact ⟨i, by simp [freshenAtom, harg]⟩

private lemma freshenAtomList_ground_eq {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (as : List (PredAtom Pred arity Dom Var)) (next : ℕ)
    (σ : Var → Dom) (σ' : Var × ℕ → Dom)
    (hagree : ∀ p ∈ (freshenAtomList as next).1.flatMap PredAtom.vars, σ' p = σ p.1) :
    (freshenAtomList as next).1.map (·.ground σ') = as.map (·.ground σ) := by
  induction as generalizing next with
  | nil => rfl
  | cons a as ih =>
    simp only [freshenAtomList, List.map_cons]
    congr 1
    · exact freshenAtom_ground_eq a next σ σ' fun p hp ↦
        hagree p (by simp [freshenAtomList, hp])
    · exact ih (freshenAtom a next).2 fun p hp ↦
        hagree p (by simp [freshenAtomList, hp])

/-- Canonical representative `(x, s)` for variable `x` inside the linearized emitter list:
picks the first suffixed occurrence of `x` in `emVars`, or `(x, 0)` if `x` never occurs in any
emitter. -/
def canonicalSuffixVar {Var : Type w} [DecidableEq Var]
    (emVars : List (Var × ℕ)) (x : Var) : Var × ℕ :=
  match emVars.find? (fun p ↦ decide (p.1 = x)) with
  | some p => p
  | none => (x, 0)

private lemma canonicalSuffixVar_fst {Var : Type w} [DecidableEq Var]
    (emVars : List (Var × ℕ)) (x : Var) :
    (canonicalSuffixVar emVars x).1 = x := by
  unfold canonicalSuffixVar
  cases h : emVars.find? (fun p ↦ decide (p.1 = x)) with
  | none => rfl
  | some p =>
    have hp := List.find?_some h
    exact of_decide_eq_true hp

private lemma canonicalSuffixVar_mem_of_mem_map_fst {Var : Type w} [DecidableEq Var]
    {emVars : List (Var × ℕ)} {x : Var} (hx : x ∈ emVars.map Prod.fst) :
    canonicalSuffixVar emVars x ∈ emVars := by
  unfold canonicalSuffixVar
  cases h : emVars.find? (fun p ↦ decide (p.1 = x)) with
  | some p => exact List.mem_of_find?_eq_some h
  | none =>
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hnone := List.find?_eq_none.mp h p hp
    simp at hnone

/-- Unique-variable normalization of a constraint handler (`main.tex:415–418`):
every variable occurrence in emitters receives a fresh suffix index `(x, k)` (`k ≥ 1`), verifier
occurrences of `x` refer to `x`'s canonical emitter occurrence, and equality verifiers enforce that
all suffixed occurrences of the same variable take equal values. -/
def ConstraintHandler.linearize {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Dom] [DecidableEq Var]
    (h : ConstraintHandler Pred arity Dom Var) :
    ConstraintHandler Pred arity Dom (Var × ℕ) :=
  let (pos', next1) := freshenAtomList h.posEmitters 1
  let (neg', _) := freshenAtomList h.negEmitters next1
  let emVars := (pos' ++ neg').flatMap PredAtom.vars
  let canon := canonicalSuffixVar emVars
  let eqVerifiers := emVars.map fun p ↦ Verifier.eq (Dom := Dom) (canon p.1) p
  { posEmitters := pos'
    negEmitters := neg'
    posVerifiers := h.posVerifiers.map (Verifier.rename canon) ++ eqVerifiers
    negVerifiers := h.negVerifiers.map (Verifier.rename canon) }

/-- After `linearize`, all variable occurrences across all emitters are pairwise distinct
(`main.tex:417–418`). -/
theorem ConstraintHandler.linearize_uniqueEmitterVars {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Dom] [DecidableEq Var]
    (h : ConstraintHandler Pred arity Dom Var) :
    h.linearize.UniqueEmitterVars := by
  unfold UniqueEmitterVars ConstraintHandler.emitterVars ConstraintHandler.linearize
  simp only [List.flatMap_append]
  rcases freshenAtomList_spec h.posEmitters 1 with ⟨hp1, _, hp3⟩
  rcases freshenAtomList_spec h.negEmitters (freshenAtomList h.posEmitters 1).2 with ⟨hn1, _, _⟩
  apply List.Nodup.of_map Prod.snd
  rw [List.map_append, hp1, hn1, hp3]
  have happ := List.range'_append (s := 1)
    (m := (h.posEmitters.flatMap PredAtom.vars).length)
    (n := (h.negEmitters.flatMap PredAtom.vars).length) (step := 1)
  simp only [Nat.one_mul] at happ
  rw [happ]
  exact List.nodup_range'

/-- `linearize` preserves safety (range-restriction) of a constraint handler. -/
theorem ConstraintHandler.linearize_isSafe {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Dom] [DecidableEq Var]
    {h : ConstraintHandler Pred arity Dom Var} (hsafe : h.IsSafe) :
    h.linearize.IsSafe := by
  intro q hq
  unfold ConstraintHandler.linearize at hq ⊢
  simp only [ConstraintHandler.emitterVars] at hq ⊢
  set pos' := (freshenAtomList h.posEmitters 1).1
  set neg' := (freshenAtomList h.negEmitters (freshenAtomList h.posEmitters 1).2).1
  set emVars := (pos' ++ neg').flatMap PredAtom.vars
  have hmap_fst : emVars.map Prod.fst = h.emitterVars := by
    rcases freshenAtomList_spec h.posEmitters 1 with ⟨_, hp2, _⟩
    rcases freshenAtomList_spec h.negEmitters (freshenAtomList h.posEmitters 1).2 with
      ⟨_, hn2, _⟩
    simp [emVars, pos', neg', ConstraintHandler.emitterVars, List.flatMap_append,
      List.map_append, hp2, hn2]
  simp only [List.append_assoc, List.flatMap_append, List.mem_append] at hq
  rcases hq with hpos | heq | hneg
  · rcases List.mem_flatMap.mp hpos with ⟨v', hv', hqv'⟩
    rcases List.mem_map.mp hv' with ⟨v, hv, rfl⟩
    rcases List.mem_map.mp hqv' with ⟨x, hx, rfl⟩
    have hxem : x ∈ emVars.map Prod.fst := by
      rw [hmap_fst]
      exact hsafe x (List.mem_flatMap.mpr ⟨v, List.mem_append_left _ hv, hx⟩)
    exact canonicalSuffixVar_mem_of_mem_map_fst hxem
  · rcases List.mem_flatMap.mp heq with ⟨v', hv', hqv'⟩
    rcases List.mem_map.mp hv' with ⟨p, hp, rfl⟩
    simp only [Verifier.eq_vars, List.mem_cons, List.not_mem_nil, or_false] at hqv'
    rcases hqv' with rfl | rfl
    · exact canonicalSuffixVar_mem_of_mem_map_fst (List.mem_map_of_mem hp)
    · exact hp
  · rcases List.mem_flatMap.mp hneg with ⟨v', hv', hqv'⟩
    rcases List.mem_map.mp hv' with ⟨v, hv, rfl⟩
    rcases List.mem_map.mp hqv' with ⟨x, hx, rfl⟩
    have hxem : x ∈ emVars.map Prod.fst := by
      rw [hmap_fst]
      exact hsafe x (List.mem_flatMap.mpr ⟨v, List.mem_append_right _ hv, hx⟩)
    exact canonicalSuffixVar_mem_of_mem_map_fst hxem

/-- Semantic equivalence of unique-variable normalization (`main.tex:415–418`): `h.linearize` is
violated by `M` iff `h` is violated by `M`. -/
theorem ConstraintHandler.linearize_violated_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Dom] [DecidableEq Var]
    (h : ConstraintHandler Pred arity Dom Var) (M : Set (GroundAtom Pred arity Dom)) :
    h.linearize.Violated M ↔ h.Violated M := by
  set pos' := (freshenAtomList h.posEmitters 1).1
  set neg' := (freshenAtomList h.negEmitters (freshenAtomList h.posEmitters 1).2).1
  set emVars := (pos' ++ neg').flatMap PredAtom.vars
  set canon := canonicalSuffixVar emVars
  constructor
  · rintro ⟨σ', hmatch', hv'⟩
    rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv'
    let σ : Var → Dom := fun x ↦ σ' (canon x)
    have hagree : ∀ p ∈ emVars, σ' p = σ p.1 := by
      intro p hp
      have heq_mem : Verifier.eq (Dom := Dom) (canon p.1) p ∈ h.linearize.posVerifiers := by
        simp only [ConstraintHandler.linearize, List.mem_append, List.mem_map]
        exact Or.inr ⟨p, hp, rfl⟩
      have htrue := hv'.1 _ heq_mem
      exact ((Verifier.eval_eq_iff (canon p.1) p σ').mp htrue).symm
    have hpos_eq : pos'.map (·.ground σ') = h.posEmitters.map (·.ground σ) :=
      freshenAtomList_ground_eq h.posEmitters 1 σ σ' fun p hp ↦
        hagree p (by simp [emVars, pos', hp])
    have hneg_eq : neg'.map (·.ground σ') = h.negEmitters.map (·.ground σ) :=
      freshenAtomList_ground_eq h.negEmitters (freshenAtomList h.posEmitters 1).2 σ σ'
        fun p hp ↦ hagree p (by simp [emVars, neg', hp])
    refine ⟨σ, ?_, ?_⟩
    · rw [emittersMatch_iff_toGroundConstraint_violated] at hmatch' ⊢
      simpa [ConstraintHandler.toGroundConstraint, ConstraintHandler.linearize, pos', neg',
        hpos_eq, hneg_eq] using hmatch'
    · rw [ConstraintHandler.verifiersHold_eq_true_iff]
      refine ⟨?_, ?_⟩
      · intro v hv
        have hv1 := hv'.1 (v.rename canon) (by
          simp only [ConstraintHandler.linearize, List.mem_append, List.mem_map]
          exact Or.inl ⟨v, hv, rfl⟩)
        rwa [Verifier.eval_rename] at hv1
      · intro v hv
        have hv2 := hv'.2 (v.rename canon) (by
          simp only [ConstraintHandler.linearize, List.mem_map]
          exact ⟨v, hv, rfl⟩)
        rwa [Verifier.eval_rename] at hv2
  · rintro ⟨σ, hmatch, hv⟩
    rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
    let σ' : Var × ℕ → Dom := fun p ↦ σ p.1
    have hcomp : σ' ∘ canon = σ := funext fun x ↦ by
      change σ (canonicalSuffixVar emVars x).1 = σ x
      rw [canonicalSuffixVar_fst]
    have hpos_eq : pos'.map (·.ground σ') = h.posEmitters.map (·.ground σ) :=
      freshenAtomList_ground_eq h.posEmitters 1 σ σ' (fun _ _ ↦ rfl)
    have hneg_eq : neg'.map (·.ground σ') = h.negEmitters.map (·.ground σ) :=
      freshenAtomList_ground_eq h.negEmitters (freshenAtomList h.posEmitters 1).2 σ σ'
        (fun _ _ ↦ rfl)
    refine ⟨σ', ?_, ?_⟩
    · rw [emittersMatch_iff_toGroundConstraint_violated] at hmatch ⊢
      simpa [ConstraintHandler.toGroundConstraint, ConstraintHandler.linearize, pos', neg',
        hpos_eq, hneg_eq] using hmatch
    · rw [ConstraintHandler.verifiersHold_eq_true_iff]
      refine ⟨?_, ?_⟩
      · intro v' hv'
        simp only [ConstraintHandler.linearize, List.mem_append, List.mem_map] at hv'
        rcases hv' with ⟨v, hv_mem, rfl⟩ | ⟨p, _, rfl⟩
        · rw [Verifier.eval_rename, hcomp]
          exact hv.1 v hv_mem
        · rw [Verifier.eval_eq_iff]
          change σ (canonicalSuffixVar emVars p.1).1 = σ p.1
          rw [canonicalSuffixVar_fst]
      · intro v' hv'
        simp only [ConstraintHandler.linearize, List.mem_map] at hv'
        rcases hv' with ⟨v, hv_mem, rfl⟩
        rw [Verifier.eval_rename, hcomp]
        exact hv.2 v hv_mem

/-- Satisfaction equivalence of unique-variable normalization (`main.tex:415–418`). -/
theorem ConstraintHandler.linearize_satisfied_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Dom] [DecidableEq Var]
    (h : ConstraintHandler Pred arity Dom Var) (M : Set (GroundAtom Pred arity Dom)) :
    h.linearize.Satisfied M ↔ h.Satisfied M :=
  not_congr (h.linearize_violated_iff M)

/-! ### Propositional CaVE (Definition 4.7, `lemma:CaVE`, `main.tex:375–390`) -/

/-- Extract the underlying propositional integrity constraint from a propositional (`arity = 0`)
constraint handler. -/
def ConstraintHandler.toPropConstraint {Pred : Type u} {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred (fun _ ↦ 0) Dom Var) : IntegrityConstraint Pred where
  posBody := h.posEmitters.map PredAtom.pred
  negBody := h.negEmitters.map PredAtom.pred

/-- Propositional CaVE (Definition 4.7, `lemma:CaVE`, `main.tex:375–390`): for a propositional
signature (`arity = 0`) with no verifiers, the CaVE constraint handler behaves identically to the
propositional integrity constraint (eliminating the exact same models). -/
theorem propositional_cave_equiv {Pred : Type u} {Dom : Type v} {Var : Type w}
    [Nonempty Dom]
    (h : ConstraintHandler Pred (fun _ ↦ 0) Dom Var)
    (hposV : h.posVerifiers = []) (hnegV : h.negVerifiers = [])
    (M : Set Pred) :
    h.Satisfied (GroundAtom.pred ⁻¹' M) ↔ h.toPropConstraint.Satisfied M := by
  rw [ConstraintHandler.satisfied_iff_not_violated, IntegrityConstraint.satisfied_iff_not_violated]
  apply not_congr
  rw [IntegrityConstraint.violated_iff]
  constructor
  · rintro ⟨σ, ⟨hpos, hneg⟩, _⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      exact hpos e he
    · intro p hp
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      exact hneg e he
  · rintro ⟨hpos, hneg⟩
    obtain ⟨d₀⟩ := ‹Nonempty Dom›
    refine ⟨fun _ ↦ d₀, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      exact hpos e.pred (List.mem_map_of_mem he)
    · intro e he
      exact hneg e.pred (List.mem_map_of_mem he)
    · simp [ConstraintHandler.verifiersHold, hposV, hnegV]

/-! ### Constant CaVE (Definition 4.8, `corollary:constant-CaVE`, `main.tex:394–406`) -/

/-- A constraint handler is a constant handler iff all its emitters are constant emitters
(Definition 4.8, `corollary:constant-CaVE`, `main.tex:394–397`). -/
def ConstraintHandler.IsConstantHandler {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var) : Prop :=
  (∀ e ∈ h.posEmitters, e.IsConstantEmitter) ∧ (∀ e ∈ h.negEmitters, e.IsConstantEmitter)

/-- For a constant handler, `toGroundConstraint` is independent of the substitution `σ`. -/
theorem ConstraintHandler.toGroundConstraint_eq_of_isConstant {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} {h : ConstraintHandler Pred arity Dom Var}
    (hc : h.IsConstantHandler) (σ τ : Var → Dom) :
    h.toGroundConstraint σ = h.toGroundConstraint τ := by
  ext1
  · exact List.map_congr_left fun e he ↦ PredAtom.ground_eq_of_isConstantEmitter (hc.1 e he) σ τ
  · exact List.map_congr_left fun e he ↦ PredAtom.ground_eq_of_isConstantEmitter (hc.2 e he) σ τ

/-- Constant CaVE (Definition 4.8, `corollary:constant-CaVE`, `main.tex:394–406`): an integrity
constraint with only constant emitters and no verifiers is equivalent to a ground propositional
integrity constraint over `GroundAtom`. -/
theorem constant_cave_equiv {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (hc : h.IsConstantHandler)
    (hposV : h.posVerifiers = []) (hnegV : h.negVerifiers = [])
    (σ₀ : Var → Dom) (M : Set (GroundAtom Pred arity Dom)) :
    h.Satisfied M ↔ (h.toGroundConstraint σ₀).Satisfied M := by
  rw [ConstraintHandler.satisfied_iff_not_violated, IntegrityConstraint.satisfied_iff_not_violated]
  apply not_congr
  constructor
  · rintro ⟨σ, hmatch, _⟩
    rw [h.emittersMatch_iff_toGroundConstraint_violated,
      h.toGroundConstraint_eq_of_isConstant hc σ σ₀] at hmatch
    exact hmatch
  · intro hv
    refine ⟨σ₀, ?_, by simp [ConstraintHandler.verifiersHold, hposV, hnegV]⟩
    rwa [h.emittersMatch_iff_toGroundConstraint_violated]

/-- Constant CaVE with closed verifiers (`main.tex:430–433`): if all verifiers are closed (0-var),
then either they evaluate to `false` (and the constraint is trivially satisfied) or they evaluate
to `true` (and the handler reduces to the ground propositional constraint). -/
theorem constant_cave_with_closed_verifiers {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    (h : ConstraintHandler Pred arity Dom Var)
    (hc : h.IsConstantHandler)
    (hclosed : ∀ v ∈ h.posVerifiers ++ h.negVerifiers, v.vars = [])
    (σ₀ : Var → Dom) (M : Set (GroundAtom Pred arity Dom)) :
    (h.verifiersHold σ₀ = false → h.Satisfied M) ∧
    (h.verifiersHold σ₀ = true → (h.Satisfied M ↔ (h.toGroundConstraint σ₀).Satisfied M)) := by
  have hv_const : ∀ σ, h.verifiersHold σ = h.verifiersHold σ₀ := by
    intro σ
    rw [Bool.eq_iff_iff]
    simp only [ConstraintHandler.verifiersHold_eq_true_iff]
    refine and_congr ?_ ?_
    · refine forall₂_congr fun v hv ↦ ?_
      rw [v.eval_eq_of_vars_nil (hclosed v (List.mem_append_left _ hv)) σ σ₀]
    · refine forall₂_congr fun v hv ↦ ?_
      rw [v.eval_eq_of_vars_nil (hclosed v (List.mem_append_right _ hv)) σ σ₀]
  refine ⟨?_, ?_⟩
  · intro hfalse ⟨σ, _, hv⟩
    rw [hv_const σ, hfalse] at hv
    cases hv
  · intro htrue
    rw [ConstraintHandler.satisfied_iff_not_violated,
      IntegrityConstraint.satisfied_iff_not_violated]
    apply not_congr
    constructor
    · rintro ⟨σ, hmatch, _⟩
      rw [h.emittersMatch_iff_toGroundConstraint_violated,
        h.toGroundConstraint_eq_of_isConstant hc σ σ₀] at hmatch
      exact hmatch
    · intro hv
      refine ⟨σ₀, ?_, htrue⟩
      rwa [h.emittersMatch_iff_toGroundConstraint_violated]

/-! ### Grounded CaVE (Definition 4.9, `corollary:grounded-CaVE`, `main.tex:420–435`) -/

/-- Extend a partial assignment on a finite variable set `V` to a total assignment `Var → Dom`
using a default element `d₀ : Dom` outside `V`. -/
def extendAssignment {Dom : Type v} {Var : Type w} [DecidableEq Var]
    {V : Finset Var} {dom : Var → Finset Dom}
    (σ : ∀ x : V, {d : Dom // d ∈ dom x.1}) (d₀ : Dom) (x : Var) : Dom :=
  if hx : x ∈ V then (σ ⟨x, hx⟩).1 else d₀

/-- The total number of variable groundings over finite per-variable domains `dom` is the Cartesian
product of the domain sizes (`main.tex:428`). -/
theorem grounding_card_eq_prod {Dom : Type v} {Var : Type w} [DecidableEq Var]
    (V : Finset Var) (dom : Var → Finset Dom) :
    Fintype.card (∀ x : V, {d : Dom // d ∈ dom x.1}) = ∏ x ∈ V, (dom x).card := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]
  exact Finset.prod_coe_sort V (fun x ↦ (dom x).card)

/-- Finite grounding of a predicate constraint handler `h` over per-variable finite domains `dom`,
retaining only those groundings whose verifiers evaluate to `true` (Definition 4.9,
`corollary:grounded-CaVE`, `main.tex:420–435`). -/
def ConstraintHandler.groundAll {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    (h : ConstraintHandler Pred arity Dom Var)
    (dom : Var → Finset Dom) (d₀ : Dom) :
    Finset (IntegrityConstraint (GroundAtom Pred arity Dom)) :=
  let V := h.allVars.toFinset
  (Finset.univ.filter fun σ : ∀ x : V, {d : Dom // d ∈ dom x.1} ↦
      h.verifiersHold (extendAssignment σ d₀) = true).image
    (fun σ ↦ h.toGroundConstraint (extendAssignment σ d₀))

/-- Grounded CaVE equivalence (Definition 4.9, `corollary:grounded-CaVE`, `main.tex:420–435`):
a model `M` satisfies the predicate constraint handler `h` over finite per-variable domains `dom`
iff `M` satisfies every propositional integrity constraint in `h.groundAll dom d₀`. -/
theorem grounded_cave_satisfied_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w} [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var]
    (h : ConstraintHandler Pred arity Dom Var)
    (dom : Var → Finset Dom) (d₀ : Dom)
    (M : Set (GroundAtom Pred arity Dom)) :
    h.SatisfiedIn (fun x ↦ (dom x : Set Dom)) M ↔
      ∀ c ∈ h.groundAll dom d₀, c.Satisfied M := by
  set V := h.allVars.toFinset
  have hviol : h.ViolatedIn (fun x ↦ (dom x : Set Dom)) M ↔
      ∃ c ∈ h.groundAll dom d₀, c.Violated M := by
    constructor
    · rintro ⟨σ, hdom, hmatch, hv⟩
      let σfin : ∀ x : V, {d : Dom // d ∈ dom x.1} :=
        fun x ↦ ⟨σ x.1, hdom x.1 (List.mem_toFinset.mp x.2)⟩
      have hagree : ∀ x ∈ h.allVars, extendAssignment σfin d₀ x = σ x := fun x hx ↦ by
        simp [extendAssignment, σfin, V, hx]
      have hvat : h.ViolatedAt M (extendAssignment σfin d₀) :=
        (h.violatedAt_congr hagree).mpr ⟨hmatch, hv⟩
      refine ⟨h.toGroundConstraint (extendAssignment σfin d₀), ?_, ?_⟩
      · unfold ConstraintHandler.groundAll
        rw [Finset.mem_image]
        exact ⟨σfin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvat.2⟩, rfl⟩
      · exact (h.emittersMatch_iff_toGroundConstraint_violated M _).mp hvat.1
    · rintro ⟨c, hc, hvc⟩
      unfold ConstraintHandler.groundAll at hc
      rcases Finset.mem_image.mp hc with ⟨σfin, hfilt, rfl⟩
      have hv : h.verifiersHold (extendAssignment σfin d₀) = true :=
        (Finset.mem_filter.mp hfilt).2
      refine ⟨extendAssignment σfin d₀, ?_, ?_, hv⟩
      · intro x hx
        have hxV : x ∈ h.allVars.toFinset := List.mem_toFinset.mpr hx
        change extendAssignment σfin d₀ x ∈ dom x
        simp only [extendAssignment, hxV, ↓reduceDIte]
        exact (σfin ⟨x, hxV⟩).2
      · exact (h.emittersMatch_iff_toGroundConstraint_violated M _).mpr hvc
  constructor
  · intro hsat c hc
    rw [IntegrityConstraint.satisfied_iff_not_violated]
    intro hvc
    exact hsat (hviol.mpr ⟨c, hc, hvc⟩)
  · intro hall hvi
    rcases hviol.mp hvi with ⟨c, hc, hvc⟩
    exact (IntegrityConstraint.satisfied_iff_not_violated c M).mp (hall c hc) hvc

/-- Uniform-domain specialization of Grounded CaVE when `[Fintype Dom]` is finite. -/
theorem grounded_cave_satisfied_univ_iff {Pred : Type u} {arity : Pred → ℕ}
    {Dom : Type v} {Var : Type w}
    [DecidableEq Pred] [DecidableEq Dom] [DecidableEq Var] [Fintype Dom]
    (h : ConstraintHandler Pred arity Dom Var) (d₀ : Dom)
    (M : Set (GroundAtom Pred arity Dom)) :
    h.Satisfied M ↔ ∀ c ∈ h.groundAll (fun _ ↦ Finset.univ) d₀, c.Satisfied M := by
  have h1 := grounded_cave_satisfied_iff h (fun _ ↦ Finset.univ) d₀ M
  simpa [ConstraintHandler.satisfiedIn_univ_iff] using h1

end Papers.arxiv_2607_21207

end
