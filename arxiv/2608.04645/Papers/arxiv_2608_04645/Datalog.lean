module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Rucy Carneiro Alves de Lima, Victor
   Henrique Cabral Pinheiro, Evgenii Dolzhkov, Joseph Haske, "Towards Datalog on Quantum
   Annealers: Compiling Recursive Logic Programs with Bottom-up Semantics to 2-local Ising
   Models", arXiv:2608.04645, https://arxiv.org/abs/2608.04645. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.FixedPoints
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card

/-!
# Datalog Syntax, Bottom-Up Semantics, and EDB Absorption

Formalizes the Datalog syntax and model-theoretic semantics from Section 2 and Appendix A of
`arXiv:2608.04645`.

## Main definitions

* `Signature`, `Term`, `Atom`, `GroundAtom`: Datalog signatures, terms, atoms, and ground atoms.
* `HerbrandBase`, `Interpretation`, `Valuation`, `Grounding`: semantic domains and substitutions.
* `Safe`, `Rule`, `Program`: range-restricted definite Datalog rules and programs.
* `Rule.Satisfies`, `IsModel`, `minimalModel`: Herbrand satisfaction and least Herbrand model.
* `immediateConsequence`, `immediateConsequenceSet`: immediate-consequence operator $T_P$.
* `GroundAtom.toFact`, `edbRules`: encoding of EDB facts as bodiless ground rules.

## Main results

* `isModel_minimalModel`, `minimalModel_subset_of_isModel`: least-model characterization.
* `minimalModel_coe_eq_lfp`, `minimalModel_eq_iterate`: equivalence with Knaster--Tarski least
  fixpoint and finite bottom-up iteration of $T_P$.
* `Rule.satisfies_iff_forall_grounding`: equivalence of rule-scoped and full groundings when the
  Herbrand universe is nonempty.
* `minimalModel_edb_absorb`: losslessness of absorbing EDB facts as bodiless rules.
-/

public section

namespace Papers.arxiv_2608_04645

universe u v w

/-- A finite Datalog signature consisting of finite predicate symbols with arities,
variable symbols with decidable equality, and a finite Herbrand universe of constants. -/
structure Signature where
  /-- Predicate symbols. -/
  Pred : Type u
  /-- Variable symbols. -/
  Var : Type v
  /-- Constant symbols (the Herbrand universe). -/
  Const : Type w
  /-- Arity of each predicate symbol. -/
  arity : Pred → ℕ
  /-- Decidable equality on predicate symbols. -/
  [decPred : DecidableEq Pred]
  /-- Decidable equality on variable symbols. -/
  [decVar : DecidableEq Var]
  /-- Decidable equality on constant symbols. -/
  [decConst : DecidableEq Const]
  /-- Finiteness of predicate symbols. -/
  [fintypePred : Fintype Pred]
  /-- Finiteness of constant symbols (the Herbrand universe). -/
  [fintypeConst : Fintype Const]

/-- Decidable equality on predicate symbols of a signature. -/
instance Signature.instDecidableEqPred {S : Signature.{u, v, w}} :
    DecidableEq S.Pred := S.decPred

/-- Decidable equality on variable symbols of a signature. -/
instance Signature.instDecidableEqVar {S : Signature.{u, v, w}} :
    DecidableEq S.Var := S.decVar

/-- Decidable equality on constant symbols of a signature. -/
instance Signature.instDecidableEqConst {S : Signature.{u, v, w}} :
    DecidableEq S.Const := S.decConst

/-- Finiteness of predicate symbols of a signature. -/
instance Signature.instFintypePred {S : Signature.{u, v, w}} :
    Fintype S.Pred := S.fintypePred

/-- Finiteness of constant symbols of a signature. -/
instance Signature.instFintypeConst {S : Signature.{u, v, w}} :
    Fintype S.Const := S.fintypeConst

/-- A Datalog term: either a variable or a constant. -/
inductive Term (S : Signature.{u, v, w}) where
  /-- A variable term. -/
  | var (v : S.Var)
  /-- A constant term. -/
  | const (c : S.Const)

/-- Decidable equality on Datalog terms. -/
instance instDecidableEqTerm {S : Signature.{u, v, w}}
 : DecidableEq (Term S)
  | .var v₁, .var v₂ =>
      match decEq v₁ v₂ with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .const c₁, .const c₂ =>
      match decEq c₁ c₂ with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .var _, .const _ => isFalse (by intro h; cases h)
  | .const _, .var _ => isFalse (by intro h; cases h)

/-- An atomic formula: a predicate symbol applied to a tuple of terms matching its arity. -/
structure Atom (S : Signature.{u, v, w}) where
  /-- Predicate symbol of the atom. -/
  pred : S.Pred
  /-- Argument tuple of length `S.arity pred`. -/
  terms : Fin (S.arity pred) → Term S

/-- Equivalence between `Atom S` and the dependent pair of predicate symbol and term tuple. -/
@[expose] def Atom.equivSigma (S : Signature.{u, v, w}) :
    Atom S ≃ (p : S.Pred) × (Fin (S.arity p) → Term S) where
  toFun a := ⟨a.pred, a.terms⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extensionality for atoms with equal predicates and argument tuples. -/
@[ext]
theorem Atom.ext {S : Signature.{u, v, w}} {a b : Atom S}
    (hp : a.pred = b.pred) (ht : HEq a.terms b.terms) : a = b := by
  cases a
  cases b
  cases hp
  cases ht
  rfl

/-- Decidable equality on atoms. -/
instance instDecidableEqAtom {S : Signature.{u, v, w}}
 : DecidableEq (Atom S) :=
  (Atom.equivSigma S).decidableEq

/-- An atom is ground when every argument term is a constant. -/
def Atom.IsGround {S : Signature.{u, v, w}} (a : Atom S) : Prop :=
  ∀ i, ∃ c : S.Const, a.terms i = .const c

/-- A variable `v` occurs in an atom `a`. -/
def Atom.HasVar {S : Signature.{u, v, w}} (a : Atom S) (v : S.Var) : Prop :=
  ∃ i, a.terms i = .var v

/-- Characterization of variable occurrence in an atom. -/
theorem Atom.hasVar_iff {S : Signature.{u, v, w}} (a : Atom S) (v : S.Var) :
    a.HasVar v ↔ ∃ i, a.terms i = .var v :=
  Iff.rfl

/-- The finite set of variables occurring in an atom. -/
def Atom.vars {S : Signature.{u, v, w}} (a : Atom S) : Finset S.Var :=
  Finset.univ.biUnion fun i ↦
    match a.terms i with
    | .var v => {v}
    | .const _ => ∅

/-- Membership in `Atom.vars` characterizes `Atom.HasVar`. -/
theorem Atom.mem_vars_iff {S : Signature.{u, v, w}}
    (a : Atom S) (v : S.Var) : v ∈ a.vars ↔ a.HasVar v := by
  simp only [Atom.vars, Atom.HasVar, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    cases h : a.terms i with
    | var w =>
        rw [h, Finset.mem_singleton] at hi
        exact ⟨i, by rw [h, hi]⟩
    | const c =>
        rw [h] at hi
        exact False.elim (Finset.notMem_empty v hi)
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi, Finset.mem_singleton]⟩

/-- If `a.terms i = .var v`, then `v ∈ a.vars`. -/
theorem Atom.mem_vars_of_eq_var {S : Signature.{u, v, w}}
    (a : Atom S) {i : Fin (S.arity a.pred)} {v : S.Var} (hv : a.terms i = .var v) :
    v ∈ a.vars :=
  (Atom.mem_vars_iff a v).2 ((Atom.hasVar_iff a v).2 ⟨i, hv⟩)

/-- An atom is ground if and only if no variable occurs in it. -/
theorem Atom.isGround_iff_not_hasVar {S : Signature.{u, v, w}} (a : Atom S) :
    a.IsGround ↔ ∀ v, ¬ a.HasVar v := by
  constructor
  · intro hg v ⟨i, hi⟩
    obtain ⟨c, hc⟩ := hg i
    rw [hc] at hi
    cases hi
  · intro h i
    cases ht : a.terms i with
    | const c => exact ⟨c, rfl⟩
    | var v => exact False.elim (h v ⟨i, ht⟩)

/-- A ground atomic formula: a predicate symbol applied to constants from the Herbrand
universe. -/
structure GroundAtom (S : Signature.{u, v, w}) where
  /-- Predicate symbol of the ground atom. -/
  pred : S.Pred
  /-- Constant arguments matching the arity of `pred`. -/
  args : Fin (S.arity pred) → S.Const

/-- Extensionality for ground atoms. -/
@[ext]
theorem GroundAtom.ext {S : Signature.{u, v, w}} {a b : GroundAtom S}
    (hp : a.pred = b.pred) (ha : HEq a.args b.args) : a = b := by
  cases a
  cases b
  cases hp
  cases ha
  rfl

/-- Equivalence between `GroundAtom S` and the dependent pair of predicate symbol and
constant tuple. -/
@[expose] def GroundAtom.equivSigma (S : Signature.{u, v, w}) :
    GroundAtom S ≃ (p : S.Pred) × (Fin (S.arity p) → S.Const) where
  toFun g := ⟨g.pred, g.args⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on ground atoms. -/
instance instDecidableEqGroundAtom {S : Signature.{u, v, w}}
 : DecidableEq (GroundAtom S) :=
  (GroundAtom.equivSigma S).decidableEq

/-- Finiteness of the Herbrand base when predicates and constants are finite. -/
instance instFintypeGroundAtom {S : Signature.{u, v, w}}
 : Fintype (GroundAtom S) :=
  Fintype.ofEquiv _ (GroundAtom.equivSigma S).symm

/-- Embed a ground atom as an atom whose terms are all constants. -/
@[expose] def GroundAtom.toAtom {S : Signature.{u, v, w}} (g : GroundAtom S) : Atom S where
  pred := g.pred
  terms i := .const (g.args i)

/-- The predicate of `g.toAtom` is `g.pred`. -/
@[simp]
theorem GroundAtom.toAtom_pred {S : Signature.{u, v, w}} (g : GroundAtom S) :
    g.toAtom.pred = g.pred := rfl

/-- The `i`-th term of `g.toAtom` is `.const (g.args i)`. -/
@[simp]
theorem GroundAtom.toAtom_terms {S : Signature.{u, v, w}} (g : GroundAtom S)
    (i : Fin (S.arity g.pred)) : g.toAtom.terms i = .const (g.args i) := rfl

/-- Embedding ground atoms into atoms is injective. -/
theorem GroundAtom.toAtom_injective {S : Signature.{u, v, w}} :
    Function.Injective (@GroundAtom.toAtom S) := by
  intro a b h
  cases a with
  | mk p₁ args₁ =>
    cases b with
    | mk p₂ args₂ =>
      have hp : p₁ = p₂ := congrArg Atom.pred h
      subst hp
      have ht : (fun i ↦ Term.const (args₁ i)) = (fun i ↦ Term.const (args₂ i)) := by
        simpa [GroundAtom.toAtom] using h
      congr 1
      funext i
      exact Term.const.inj (congrFun ht i)

/-- Every embedded ground atom is ground. -/
theorem GroundAtom.isGround_toAtom {S : Signature.{u, v, w}} (g : GroundAtom S) :
    g.toAtom.IsGround :=
  fun i ↦ ⟨g.args i, rfl⟩

/-- An embedded ground atom contains no variables. -/
@[simp]
theorem GroundAtom.not_hasVar_toAtom {S : Signature.{u, v, w}} (g : GroundAtom S) (v : S.Var) :
    ¬ g.toAtom.HasVar v :=
  (Atom.isGround_iff_not_hasVar g.toAtom).1 g.isGround_toAtom v

/-- The variable set of an embedded ground atom is empty. -/
@[simp]
theorem GroundAtom.vars_toAtom {S : Signature.{u, v, w}} (g : GroundAtom S) :
    g.toAtom.vars = ∅ := by
  ext v
  simp [Atom.mem_vars_iff]

/-- Extract the constant from a term known to be constant. -/
private def Term.getConst {S : Signature.{u, v, w}} :
    (t : Term S) → (∃ c : S.Const, t = .const c) → S.Const
  | .const c, _ => c
  | .var _, h => False.elim (by obtain ⟨_, hc⟩ := h; cases hc)

private theorem Term.const_getConst {S : Signature.{u, v, w}}
    (t : Term S) (h : ∃ c : S.Const, t = .const c) :
    Term.const (Term.getConst t h) = t := by
  cases t with
  | const c => rfl
  | var v => exfalso; obtain ⟨_, hc⟩ := h; cases hc

/-- Equivalence between `GroundAtom S` and the subtype `{ a : Atom S // a.IsGround }`. -/
def GroundAtom.equivSubtype (S : Signature.{u, v, w}) :
    GroundAtom S ≃ { a : Atom S // a.IsGround } where
  toFun g := ⟨g.toAtom, g.isGround_toAtom⟩
  invFun a := ⟨a.1.pred, fun i ↦ Term.getConst (a.1.terms i) (a.2 i)⟩
  left_inv g := by
    refine GroundAtom.ext rfl ?_
    simp [GroundAtom.toAtom, Term.getConst]
  right_inv a := by
    apply Subtype.ext
    cases a with
    | mk a ha =>
      cases a with
      | mk p ts =>
        refine Atom.ext rfl ?_
        apply heq_of_eq
        funext i
        exact Term.const_getConst (ts i) (ha i)

/-- Every ground atom in `Atom S` is the image of some `GroundAtom S`. -/
theorem GroundAtom.exists_toAtom_of_isGround {S : Signature.{u, v, w}} {a : Atom S}
    (ha : a.IsGround) : ∃ g : GroundAtom S, g.toAtom = a :=
  ⟨(GroundAtom.equivSubtype S).symm ⟨a, ha⟩,
    congrArg Subtype.val ((GroundAtom.equivSubtype S).apply_symm_apply ⟨a, ha⟩)⟩

/-- The Herbrand base consists of all ground atoms over the signature. -/
abbrev HerbrandBase (S : Signature.{u, v, w}) := GroundAtom S

/-- A Herbrand interpretation is a finite set of ground atoms. -/
abbrev Interpretation (S : Signature.{u, v, w}) := Finset (HerbrandBase S)

/-- Range-restriction (safety): every head variable occurs in at least one body atom. -/
def Safe {S : Signature.{u, v, w}} (head : Atom S) (body : Finset (Atom S)) : Prop :=
  ∀ v, head.HasVar v → ∃ b ∈ body, b.HasVar v

/-- Characterization of safety. -/
theorem safe_iff {S : Signature.{u, v, w}} (head : Atom S) (body : Finset (Atom S)) :
    Safe head body ↔ ∀ v, head.HasVar v → ∃ b ∈ body, b.HasVar v :=
  Iff.rfl

/-- Every ground atom is safe with an empty body. -/
theorem GroundAtom.safe_toAtom_empty {S : Signature.{u, v, w}} (g : GroundAtom S) :
    Safe g.toAtom ∅ :=
  fun v hv ↦ False.elim (g.not_hasVar_toAtom v hv)

/-- Characterization of safety via finite variable sets. -/
theorem safe_iff_vars_subset {S : Signature.{u, v, w}}
    (head : Atom S) (body : Finset (Atom S)) :
    Safe head body ↔ head.vars ⊆ body.biUnion Atom.vars := by
  simp only [Safe, Finset.subset_iff, Finset.mem_biUnion, Atom.mem_vars_iff]

/-- A safe definite Datalog rule `head ← body`. -/
@[ext]
structure Rule (S : Signature.{u, v, w}) where
  /-- Head atom derived by the rule. -/
  head : Atom S
  /-- Finite set of positive body atoms. -/
  body : Finset (Atom S)
  /-- Range-restriction: every head variable occurs in the body. -/
  safe : Safe head body

/-- Decidable equality on safe Datalog rules. -/
instance instDecidableEqRule {S : Signature.{u, v, w}}
 : DecidableEq (Rule S) := by
  intro r₁ r₂
  refine decidable_of_iff (r₁.head = r₂.head ∧ r₁.body = r₂.body) ?_
  constructor
  · rintro ⟨h₁, h₂⟩
    exact Rule.ext h₁ h₂
  · intro h
    subst h
    exact ⟨rfl, rfl⟩

/-- A Datalog program is a finite set of safe rules. -/
abbrev Program (S : Signature.{u, v, w}) := Finset (Rule S)

/-- The finite set of variables occurring in a rule. -/
def Rule.vars {S : Signature.{u, v, w}} (r : Rule S) : Finset S.Var :=
  r.head.vars ∪ r.body.biUnion Atom.vars

/-- By safety, the variables of a rule are precisely the variables of its body. -/
theorem Rule.vars_eq_body_vars {S : Signature.{u, v, w}} (r : Rule S) :
    r.vars = r.body.biUnion Atom.vars :=
  Finset.union_eq_right.2 ((safe_iff_vars_subset r.head r.body).1 r.safe)

/-- The head variables of a rule are contained in `r.vars`. -/
theorem Rule.head_vars_subset {S : Signature.{u, v, w}} (r : Rule S) :
    r.head.vars ⊆ r.vars :=
  Finset.subset_union_left

/-- The variables of each body atom are contained in `r.vars`. -/
theorem Rule.body_vars_subset {S : Signature.{u, v, w}}
    (r : Rule S) {a : Atom S} (ha : a ∈ r.body) : a.vars ⊆ r.vars :=
  (Finset.subset_biUnion_of_mem Atom.vars ha).trans Finset.subset_union_right

/-- A substitution mapping a finite set of variables `V` to constants in the Herbrand universe. -/
abbrev Valuation (S : Signature.{u, v, w}) (V : Finset S.Var) :=
  {v : S.Var // v ∈ V} → S.Const

/-- A total substitution mapping every variable of the signature to a constant. -/
abbrev Grounding (S : Signature.{u, v, w}) :=
  S.Var → S.Const

/-- Evaluate a term under a valuation defined on a set `V` containing any variable in the term. -/
def Term.evalOn {S : Signature.{u, v, w}} {V : Finset S.Var} (θ : Valuation S V) :
    (t : Term S) → (∀ v, t = .var v → v ∈ V) → S.Const
  | .var v, hv => θ ⟨v, hv v rfl⟩
  | .const c, _ => c

/-- Apply a valuation `θ` on `V` to an atom whose variables lie in `V`. -/
def Atom.applyOn {S : Signature.{u, v, w}}
    (a : Atom S) {V : Finset S.Var} (ha : a.vars ⊆ V) (θ : Valuation S V) : GroundAtom S where
  pred := a.pred
  args i := Term.evalOn θ (a.terms i) fun v hv ↦ ha ((Atom.mem_vars_iff a v).2 ⟨i, hv⟩)

/-- The predicate of `a.applyOn ha θ` is `a.pred`. -/
@[simp]
theorem Atom.applyOn_pred {S : Signature.{u, v, w}}
    (a : Atom S) {V : Finset S.Var} (ha : a.vars ⊆ V) (θ : Valuation S V) :
    (a.applyOn ha θ).pred = a.pred := by
  rfl

/-- Evaluating a term depends only on the valuation's value at any variable in the term. -/
theorem Term.evalOn_congr {S : Signature.{u, v, w}} {V₁ V₂ : Finset S.Var}
    (θ₁ : Valuation S V₁) (θ₂ : Valuation S V₂)
    (t : Term S) (h₁ : ∀ v, t = .var v → v ∈ V₁) (h₂ : ∀ v, t = .var v → v ∈ V₂)
    (heq : ∀ v (hv : t = .var v), θ₁ ⟨v, h₁ v hv⟩ = θ₂ ⟨v, h₂ v hv⟩) :
    Term.evalOn θ₁ t h₁ = Term.evalOn θ₂ t h₂ := by
  cases t with
  | var v => exact heq v rfl
  | const c => rfl

/-- Applying a valuation to an atom depends only on the valuation's values on `a.vars`. -/
theorem Atom.applyOn_congr {S : Signature.{u, v, w}}
    {a : Atom S} {V₁ V₂ : Finset S.Var}
    (h₁ : a.vars ⊆ V₁) (h₂ : a.vars ⊆ V₂)
    (θ₁ : Valuation S V₁) (θ₂ : Valuation S V₂)
    (heq : ∀ v (hv : v ∈ a.vars), θ₁ ⟨v, h₁ hv⟩ = θ₂ ⟨v, h₂ hv⟩) :
    a.applyOn h₁ θ₁ = a.applyOn h₂ θ₂ := by
  refine GroundAtom.ext rfl ?_
  apply heq_of_eq
  funext i
  exact Term.evalOn_congr θ₁ θ₂ (a.terms i) _ _ fun v hv ↦
    heq v ((Atom.mem_vars_iff a v).2 ⟨i, hv⟩)

private theorem Term.evalOn_of_eq_var {S : Signature.{u, v, w}} {V : Finset S.Var}
    (θ : Valuation S V) {t : Term S} {v : S.Var}
    (ht : ∀ w, t = .var w → w ∈ V) (hv : t = .var v) :
    Term.evalOn θ t ht = θ ⟨v, ht v hv⟩ := by
  subst hv
  rfl

private theorem Term.evalOn_of_eq_const {S : Signature.{u, v, w}} {V : Finset S.Var}
    (θ : Valuation S V) {t : Term S} {c : S.Const}
    (ht : ∀ w, t = .var w → w ∈ V) (hc : t = .const c) :
    Term.evalOn θ t ht = c := by
  subst hc
  rfl

/-- Equal atoms evaluate identically under `Atom.applyOn`. -/
theorem Atom.applyOn_eq_of_eq {S : Signature.{u, v, w}}
    {a b : Atom S} (hab : a = b) {V : Finset S.Var}
    (ha : a.vars ⊆ V) (hb : b.vars ⊆ V) (θ : Valuation S V) :
    a.applyOn ha θ = b.applyOn hb θ := by
  subst hab
  rfl

/-- Extensionality criterion for evaluating `a.applyOn ha θ` to a concrete ground atom
`⟨a.pred, f⟩`. -/
theorem Atom.applyOn_eq_mk {S : Signature.{u, v, w}}
    (a : Atom S) {V : Finset S.Var} (ha : a.vars ⊆ V) (θ : Valuation S V)
    (f : Fin (S.arity a.pred) → S.Const)
    (hvar : ∀ i v (hv : a.terms i = .var v),
      θ ⟨v, ha (a.mem_vars_of_eq_var hv)⟩ = f i)
    (hconst : ∀ i c, a.terms i = .const c → c = f i) :
    a.applyOn ha θ = ⟨a.pred, f⟩ := by
  refine GroundAtom.ext rfl (heq_of_eq ?_)
  funext i
  cases ht : a.terms i with
  | var v =>
    change Term.evalOn θ (a.terms i) _ = f i
    rw [Term.evalOn_of_eq_var θ _ ht]
    exact hvar i v ht
  | const c =>
    change Term.evalOn θ (a.terms i) _ = f i
    rw [Term.evalOn_of_eq_const θ _ ht]
    exact hconst i c ht

/-- Equal ground atoms with the same predicate have equal argument tuples. -/
theorem GroundAtom.args_eq_of_eq {S : Signature.{u, v, w}} {p : S.Pred}
    {f g : Fin (S.arity p) → S.Const}
    (h : (⟨p, f⟩ : GroundAtom S) = ⟨p, g⟩) : f = g := by
  cases h
  rfl

/-- If two valuations yield the same ground atom on `a`, they agree on every variable of `a`. -/
theorem Atom.applyOn_eq_imp_val_eq {S : Signature.{u, v, w}}
    {a : Atom S} {V₁ V₂ : Finset S.Var}
    (h₁ : a.vars ⊆ V₁) (h₂ : a.vars ⊆ V₂)
    (θ₁ : Valuation S V₁) (θ₂ : Valuation S V₂)
    (heq : a.applyOn h₁ θ₁ = a.applyOn h₂ θ₂) :
    ∀ v (hv : v ∈ a.vars), θ₁ ⟨v, h₁ hv⟩ = θ₂ ⟨v, h₂ hv⟩ := by
  intro v hv
  obtain ⟨i, hi⟩ := (Atom.mem_vars_iff a v).1 hv
  have hargs : (a.applyOn h₁ θ₁).args = (a.applyOn h₂ θ₂).args :=
    GroundAtom.args_eq_of_eq heq
  have hi' := congrFun hargs i
  dsimp [Atom.applyOn] at hi'
  rw [Term.evalOn_of_eq_var θ₁ _ hi, Term.evalOn_of_eq_var θ₂ _ hi] at hi'
  exact hi'

/-- Applying any valuation to an embedded ground atom returns the ground atom unchanged. -/
@[simp]
theorem Atom.applyOn_toAtom {S : Signature.{u, v, w}}
    (g : GroundAtom S) {V : Finset S.Var} (ha : g.toAtom.vars ⊆ V) (θ : Valuation S V) :
    g.toAtom.applyOn ha θ = g := by
  refine GroundAtom.ext rfl ?_
  apply heq_of_eq
  funext i
  rfl

/-- Evaluate a term under a total grounding. -/
def Term.evalGrounding {S : Signature.{u, v, w}} (θ : Grounding S) : Term S → S.Const
  | .var v => θ v
  | .const c => c

/-- Apply a total grounding to an atom. -/
def Atom.applyGrounding {S : Signature.{u, v, w}} (θ : Grounding S) (a : Atom S) :
    GroundAtom S where
  pred := a.pred
  args i := Term.evalGrounding θ (a.terms i)

private theorem Term.evalOn_restrict {S : Signature.{u, v, w}} {V : Finset S.Var}
    (θ : Grounding S) (t : Term S) (ht : ∀ v, t = .var v → v ∈ V) :
    Term.evalOn (fun v ↦ θ v.1) t ht = Term.evalGrounding θ t := by
  cases t <;> rfl

/-- Restricting a total grounding agrees with `Atom.applyOn`. -/
theorem Atom.applyOn_restrict {S : Signature.{u, v, w}}
    (a : Atom S) {V : Finset S.Var} (ha : a.vars ⊆ V) (θ : Grounding S) :
    a.applyOn ha (fun v ↦ θ v.1) = a.applyGrounding θ := by
  refine GroundAtom.ext rfl ?_
  apply heq_of_eq
  funext i
  exact Term.evalOn_restrict θ (a.terms i) _

/-- An interpretation `I` satisfies a rule `r` when every substitution of `r`'s variables
making all body atoms true in `I` also makes the head atom true in `I`. -/
def Rule.Satisfies {S : Signature.{u, v, w}}
    (I : Interpretation S) (r : Rule S) : Prop :=
  ∀ θ : Valuation S r.vars,
    (∀ a (ha : a ∈ r.body), a.applyOn (r.body_vars_subset ha) θ ∈ I) →
      r.head.applyOn r.head_vars_subset θ ∈ I

/-- Characterization of rule satisfaction. -/
theorem Rule.satisfies_iff {S : Signature.{u, v, w}}
    (I : Interpretation S) (r : Rule S) :
    r.Satisfies I ↔
      ∀ θ : Valuation S r.vars,
        (∀ a (ha : a ∈ r.body), a.applyOn (r.body_vars_subset ha) θ ∈ I) →
          r.head.applyOn r.head_vars_subset θ ∈ I :=
  Iff.rfl

/-- Satisfaction of a rule is decidable when the signature's predicates and constants are
finite with decidable equality. -/
instance instDecidableSatisfies {S : Signature.{u, v, w}}
    (I : Interpretation S) (r : Rule S) : Decidable (r.Satisfies I) :=
  decidable_of_iff' _ (Rule.satisfies_iff I r)

/-- When the Herbrand universe is nonempty, rule-scoped satisfaction is equivalent to
quantifying over all total groundings `Grounding S`. -/
theorem Rule.satisfies_iff_forall_grounding {S : Signature.{u, v, w}}
    (I : Interpretation S) (r : Rule S) [Nonempty S.Const] :
    r.Satisfies I ↔
      ∀ θ : Grounding S,
        (∀ a ∈ r.body, a.applyGrounding θ ∈ I) → r.head.applyGrounding θ ∈ I := by
  constructor
  · intro h θ hbody
    rw [← Atom.applyOn_restrict r.head r.head_vars_subset θ]
    apply h (fun v ↦ θ v.1)
    intro a ha
    rw [Atom.applyOn_restrict]
    exact hbody a ha
  · intro h θ hbody
    obtain ⟨c₀⟩ := ‹Nonempty S.Const›
    let θ' : Grounding S := fun v ↦ if hv : v ∈ r.vars then θ ⟨v, hv⟩ else c₀
    have hhead : r.head.applyOn r.head_vars_subset θ = r.head.applyGrounding θ' := by
      rw [← Atom.applyOn_restrict r.head r.head_vars_subset θ']
      apply Atom.applyOn_congr
      intro v hv
      simp [θ', r.head_vars_subset hv]
    rw [hhead]
    apply h θ'
    intro a ha
    rw [← Atom.applyOn_restrict a (r.body_vars_subset ha) θ']
    have haeq : a.applyOn (r.body_vars_subset ha) (fun v ↦ θ' v.1) =
        a.applyOn (r.body_vars_subset ha) θ := by
      apply Atom.applyOn_congr
      intro v hv
      simp [θ', r.body_vars_subset ha hv]
    rw [haeq]
    exact hbody a ha

/-- An interpretation `I` is a model of `(P, E)` if `E ⊆ I` and `I` satisfies every rule of `P`. -/
def IsModel {S : Signature.{u, v, w}}
    (P : Program S) (E I : Interpretation S) : Prop :=
  E ⊆ I ∧ ∀ r ∈ P, r.Satisfies I

/-- Characterization of `IsModel`. -/
theorem isModel_iff {S : Signature.{u, v, w}}
    (P : Program S) (E I : Interpretation S) :
    IsModel P E I ↔ E ⊆ I ∧ ∀ r ∈ P, r.Satisfies I :=
  Iff.rfl

/-- Model membership is decidable over finite signatures. -/
instance instDecidableIsModel {S : Signature.{u, v, w}}
    (P : Program S) (E I : Interpretation S) : Decidable (IsModel P E I) :=
  decidable_of_iff' _ (isModel_iff P E I)

/-- The full Herbrand base is a model of every program and EDB. -/
theorem isModel_univ {S : Signature.{u, v, w}}
    (P : Program S) (E : Interpretation S) :
    IsModel P E Finset.univ :=
  ⟨Finset.subset_univ E, fun _ _ _ _ ↦ Finset.mem_univ _⟩

/-- The intersection of all models of `(P, E)`: the minimal (least) Herbrand model
`\Mod_P(E)`. -/
def minimalModel {S : Signature.{u, v, w}}
    (P : Program S) (E : Interpretation S) : Interpretation S :=
  Finset.univ.filter fun g ↦ ∀ I : Interpretation S, IsModel P E I → g ∈ I

/-- Membership in `minimalModel P E` holds iff the atom belongs to every model of `(P, E)`. -/
theorem mem_minimalModel_iff {S : Signature.{u, v, w}}
    {P : Program S} {E : Interpretation S} {g : GroundAtom S} :
    g ∈ minimalModel P E ↔ ∀ I : Interpretation S, IsModel P E I → g ∈ I := by
  simp [minimalModel]

/-- `minimalModel P E` is itself a model of `(P, E)`. -/
theorem isModel_minimalModel {S : Signature.{u, v, w}}
    (P : Program S) (E : Interpretation S) :
    IsModel P E (minimalModel P E) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    exact mem_minimalModel_iff.2 fun I hI ↦ hI.1 hg
  · intro r hr θ hbody
    refine mem_minimalModel_iff.2 fun I hI ↦ hI.2 r hr θ fun a ha ↦ ?_
    exact (mem_minimalModel_iff.1 (hbody a ha)) I hI

/-- `minimalModel P E` is contained in every model of `(P, E)`. -/
theorem minimalModel_subset_of_isModel {S : Signature.{u, v, w}}
    {P : Program S} {E I : Interpretation S} (hI : IsModel P E I) :
    minimalModel P E ⊆ I :=
  fun _ hg ↦ mem_minimalModel_iff.1 hg I hI

/-- Unique characterization of `minimalModel P E` as the least model. -/
theorem minimalModel_eq_iff {S : Signature.{u, v, w}}
    {P : Program S} {E M : Interpretation S} :
    minimalModel P E = M ↔ IsModel P E M ∧ ∀ I : Interpretation S, IsModel P E I → M ⊆ I := by
  constructor
  · rintro rfl
    exact ⟨isModel_minimalModel P E, fun _ hI ↦ minimalModel_subset_of_isModel hI⟩
  · rintro ⟨hM, hleast⟩
    exact Finset.Subset.antisymm (minimalModel_subset_of_isModel hM)
      (hleast (minimalModel P E) (isModel_minimalModel P E))

/-- The one-step rule consequences derived from `I` by rules of `P`. -/
def stepConsequence {S : Signature.{u, v, w}}
    (P : Program S) (I : Interpretation S) : Interpretation S :=
  P.biUnion fun r ↦
    (Finset.univ.filter fun θ : Valuation S r.vars ↦
      ∀ a (ha : a ∈ r.body), a.applyOn (r.body_vars_subset ha) θ ∈ I).image
        (fun θ ↦ r.head.applyOn r.head_vars_subset θ)

/-- Membership in `stepConsequence P I`. -/
theorem mem_stepConsequence_iff {S : Signature.{u, v, w}}
    {P : Program S} {I : Interpretation S} {g : GroundAtom S} :
    g ∈ stepConsequence P I ↔
      ∃ r ∈ P, ∃ θ : Valuation S r.vars,
        (∀ a (ha : a ∈ r.body), a.applyOn (r.body_vars_subset ha) θ ∈ I) ∧
          r.head.applyOn r.head_vars_subset θ = g := by
  simp [stepConsequence]

/-- The immediate-consequence operator `T_P(I) = E ∪ stepConsequence P I` as a monotone map on
interpretations. -/
def immediateConsequence {S : Signature.{u, v, w}}
    (P : Program S) (E : Interpretation S) : Interpretation S →o Interpretation S where
  toFun I := E ∪ stepConsequence P I
  monotone' I J hIJ := by
    intro g hg
    rcases Finset.mem_union.1 hg with hE | hstep
    · exact Finset.mem_union_left _ hE
    · obtain ⟨r, hr, θ, hbody, rfl⟩ := mem_stepConsequence_iff.1 hstep
      exact Finset.mem_union_right _
        (mem_stepConsequence_iff.2 ⟨r, hr, θ, fun a ha ↦ hIJ (hbody a ha), rfl⟩)

/-- An interpretation `I` is a model of `(P, E)` iff it is a pre-fixpoint of
`immediateConsequence P E`. -/
theorem isModel_iff_immediateConsequence_subset {S : Signature.{u, v, w}}
    (P : Program S) (E I : Interpretation S) :
    IsModel P E I ↔ immediateConsequence P E I ⊆ I := by
  constructor
  · rintro ⟨hE, hP⟩ g hg
    rcases Finset.mem_union.1 hg with h | h
    · exact hE h
    · obtain ⟨r, hr, θ, hbody, rfl⟩ := mem_stepConsequence_iff.1 h
      exact hP r hr θ hbody
  · intro h
    refine ⟨Finset.subset_union_left.trans h, fun r hr θ hbody ↦ h ?_⟩
    exact Finset.mem_union_right _ (mem_stepConsequence_iff.2 ⟨r, hr, θ, hbody, rfl⟩)

/-- The immediate-consequence operator on `Set (GroundAtom S)` for Knaster--Tarski least
fixpoint characterization (`OrderHom.lfp`). -/
def immediateConsequenceSet {S : Signature.{u, v, w}}
 (P : Program S) (E : Interpretation S) :
    Set (GroundAtom S) →o Set (GroundAtom S) where
  toFun A :=
    (E : Set (GroundAtom S)) ∪
      {g | ∃ r ∈ P, ∃ θ : Valuation S r.vars,
        (∀ a (ha : a ∈ r.body), a.applyOn (r.body_vars_subset ha) θ ∈ A) ∧
          r.head.applyOn r.head_vars_subset θ = g}
  monotone' A B hAB g hg := by
    rcases hg with hE | ⟨r, hr, θ, hbody, rfl⟩
    · exact Or.inl hE
    · exact Or.inr ⟨r, hr, θ, fun a ha ↦ hAB (hbody a ha), rfl⟩

/-- `immediateConsequenceSet` agrees with `immediateConsequence` on finite interpretations. -/
theorem immediateConsequenceSet_coe {S : Signature.{u, v, w}}
    (P : Program S) (E I : Interpretation S) :
    immediateConsequenceSet P E (I : Set (GroundAtom S)) =
      (immediateConsequence P E I : Set (GroundAtom S)) := by
  ext g
  change g ∈ (E : Set (GroundAtom S)) ∪ _ ↔ g ∈ (E ∪ stepConsequence P I : Interpretation S)
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union,
    mem_stepConsequence_iff]

/-- The minimal Herbrand model coincides with the Knaster--Tarski least fixpoint of the
immediate-consequence operator `T_P`. -/
theorem minimalModel_coe_eq_lfp {S : Signature.{u, v, w}}
    (P : Program S) (E : Interpretation S) :
    (minimalModel P E : Set (GroundAtom S)) = (immediateConsequenceSet P E).lfp := by
  apply Set.Subset.antisymm
  · intro g hg
    have hpre : immediateConsequenceSet P E (immediateConsequenceSet P E).lfp ≤
        (immediateConsequenceSet P E).lfp :=
      (OrderHom.map_lfp _).le
    classical
    let L : Interpretation S := (immediateConsequenceSet P E).lfp.toFinset
    have hLcoe : (L : Set (GroundAtom S)) = (immediateConsequenceSet P E).lfp := by
      simp [L]
    have hmod : IsModel P E L := by
      rw [isModel_iff_immediateConsequence_subset, ← Finset.coe_subset,
        ← immediateConsequenceSet_coe, hLcoe]
      exact hpre
    have hgL : g ∈ L := minimalModel_subset_of_isModel hmod hg
    simpa [L] using hgL
  · apply OrderHom.lfp_le
    rw [immediateConsequenceSet_coe, Finset.coe_subset,
      ← isModel_iff_immediateConsequence_subset]
    exact isModel_minimalModel P E

/-- Iterating the finite immediate-consequence operator `|HerbrandBase|` times from `∅`
computes the minimal Herbrand model (bottom-up evaluation to fixpoint). -/
theorem minimalModel_eq_iterate {S : Signature.{u, v, w}}
    (P : Program S) (E : Interpretation S) :
    minimalModel P E =
      (immediateConsequence P E)^[Fintype.card (GroundAtom S)] ∅ := by
  have hiter : ∀ n : ℕ,
      (((immediateConsequence P E)^[n] ∅ : Interpretation S) : Set (GroundAtom S)) =
        ((immediateConsequenceSet P E)^[n] ⊥) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← immediateConsequenceSet_coe, ih]
  apply Finset.coe_injective
  rw [minimalModel_coe_eq_lfp, hiter, OrderHom.iterate_card_bot_eq_lfp]

/-- Turn a ground atom into a bodiless ground fact rule `g ←`. -/
def GroundAtom.toFact {S : Signature.{u, v, w}} (g : GroundAtom S) : Rule S where
  head := g.toAtom
  body := ∅
  safe := fun v hv ↦ False.elim (g.not_hasVar_toAtom v hv)

/-- An interpretation satisfies the fact rule `g.toFact` iff `g ∈ I`. -/
theorem Rule.satisfies_toFact_iff {S : Signature.{u, v, w}}
    (I : Interpretation S) (g : GroundAtom S) :
    g.toFact.Satisfies I ↔ g ∈ I := by
  constructor
  · intro h
    have hvars : g.toFact.vars = ∅ := by
      simp [Rule.vars, GroundAtom.toFact]
    let θ : Valuation S g.toFact.vars := fun v ↦
      False.elim (by rw [hvars] at v; exact Finset.notMem_empty v.1 v.2)
    have hsat := h θ (fun _ ha ↦ False.elim (Finset.notMem_empty _ ha))
    have heq : g.toFact.head.applyOn g.toFact.head_vars_subset θ = g :=
      Atom.applyOn_toAtom g _ θ
    rwa [heq] at hsat
  · intro hg θ _
    have heq : g.toFact.head.applyOn g.toFact.head_vars_subset θ = g :=
      Atom.applyOn_toAtom g _ θ
    rwa [heq]

/-- Encode an extensional database `D` as a set of bodiless ground fact rules. -/
def edbRules {S : Signature.{u, v, w}}
    (D : Interpretation S) : Program S :=
  D.image GroundAtom.toFact

/-- Membership in `edbRules D`. -/
theorem mem_edbRules_iff {S : Signature.{u, v, w}}
    {D : Interpretation S} {r : Rule S} :
    r ∈ edbRules D ↔ ∃ g ∈ D, g.toFact = r :=
  Finset.mem_image

/-- The head of `g.toFact` is `g.toAtom`. -/
@[simp]
theorem GroundAtom.toFact_head {S : Signature.{u, v, w}} (g : GroundAtom S) :
    g.toFact.head = g.toAtom := by
  rfl

/-- The body of `g.toFact` is empty. -/
@[simp]
theorem GroundAtom.toFact_body {S : Signature.{u, v, w}} (g : GroundAtom S) :
    g.toFact.body = ∅ := by
  rfl

/-- Absorbing EDB facts as bodiless rules preserves models identically. -/
theorem isModel_union_edbRules_iff {S : Signature.{u, v, w}}
    (P : Program S) (D I : Interpretation S) :
    IsModel (P ∪ edbRules D) ∅ I ↔ IsModel P D I := by
  constructor
  · rintro ⟨_, hrules⟩
    refine ⟨?_, fun r hr ↦ hrules r (Finset.mem_union_left _ hr)⟩
    intro g hg
    exact (Rule.satisfies_toFact_iff I g).1
      (hrules g.toFact (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
  · rintro ⟨hD, hP⟩
    refine ⟨Finset.empty_subset I, fun r hr ↦ ?_⟩
    rcases Finset.mem_union.1 hr with hrP | hrD
    · exact hP r hrP
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hrD
      exact (Rule.satisfies_toFact_iff I g).2 (hD hg)

/-- EDB absorption: encoding the EDB `D` as
bodiless ground rules leaves the minimal Herbrand model unchanged. -/
theorem minimalModel_edb_absorb {S : Signature.{u, v, w}}
    (P : Program S) (D : Interpretation S) :
    minimalModel (P ∪ edbRules D) ∅ = minimalModel P D := by
  ext g
  simp only [mem_minimalModel_iff, isModel_union_edbRules_iff]

end Papers.arxiv_2608_04645
