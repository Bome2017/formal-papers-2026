module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoláš Janota, Michael Rawson, Stephan
   Schulz, "Case Study: Saturations as Explicit Models in Equational Theories",
   arXiv:2602.16324, https://arxiv.org/abs/2602.16324. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Mathlib.ModelTheory.Semantics

import Cslib.Foundations.Relation.Basic

/-!
# Ground Term Rewriting and Equational Signatures

This module formalizes the syntactic preliminaries and ground rewriting relations from
Sections 2 and 3 of Mikoláš Janota, Michael Rawson, and Stephan Schulz, *Case Study: Saturations
as Explicit Models in Equational Theories* (`arXiv:2602.16324`).

## Main definitions

- `GroundTerm`: the Herbrand universe `L.Term Empty` over a first-order signature `L`.
- `herbrandStructure`: the canonical term algebra `L.Structure (GroundTerm L)`.
- `Equation` and `GroundDisequation`: universally quantified unit equations and ground
  disequations, with semantics in any `L.Structure M` and bridges to `FirstOrder.Language.Sentence`.
- `GroundContext`: single-hole contexts on ground terms for subterm replacement `t[u]`.
- `GroundTermOrdering`: a total, well-founded, context-compatible strict ordering `≺` on ground
  terms.
- `OrderedRewrite`: ground rewriting by oriented instances of equations (Definition `rewrite`,
  Section 3, `main.tex:227-231`).
- `DirectedRewrite`: ground rewriting by pre-ordered directed rewrite rules (Sections 4–5).
- `GroundEqStep` and `EqDerivable`: unoriented ground equational steps and Birkhoff equational
  derivability.

## Main results

- `orderedRewrite_terminating`: ordered ground rewriting terminates for any `GroundTermOrdering`.
- `orderedRewrite_eq_directedRewrite_of_preordered`: pre-ordered equations induce the same rewrite
  relation as directed rules.
- `eqvGen_orderedRewrite_eq_groundEqStep`: totality of the term ordering implies that the
  equivalence closure of ordered rewriting coincides with the ground equational congruence.
- `EqDerivable.sound_groundEqStep`: every equation derivable from `E` has all ground instances in
  the ground equational congruence of `E`.
-/

public section

namespace Papers.arxiv_2602_16324

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Herbrand universe, equations, and ground disequations -/

/-- The Herbrand universe of a first-order signature `L`: ground terms with no variables. -/
public abbrev GroundTerm (L : Language.{u, v}) : Type u :=
  L.Term Empty

/-- The canonical Herbrand term structure on `GroundTerm L` (interpreting each function symbol as
itself, and every relation as `False`). -/
@[expose, instance_reducible]
public def herbrandStructure (L : Language.{u, v}) : L.Structure (GroundTerm L) where
  funMap f ts := Term.func f ts
  RelMap _ _ := False

@[simp]
theorem herbrandStructure_funMap (L : Language.{u, v}) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → GroundTerm L) :
    @Structure.funMap L (GroundTerm L) (herbrandStructure L) n f ts = Term.func f ts :=
  rfl

/-- Substituting along `Empty.elim` into a ground term leaves the term unchanged. -/
@[simp]
theorem groundTerm_subst_empty {L : Language.{u, v}} (t : GroundTerm L) :
    t.subst (Empty.elim : Empty → GroundTerm L) = t := by
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i

/-- Evaluating any ground term in `herbrandStructure L` returns the term itself. -/
theorem groundTerm_realize_herbrand (L : Language.{u, v}) (t : GroundTerm L) :
    @Term.realize L (GroundTerm L) (herbrandStructure L) Empty Empty.elim t = t := by
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    change Term.func f (fun i ↦ @Term.realize L _ (herbrandStructure L) _ Empty.elim (ts i)) = _
    congr 1
    funext i
    exact ih i

/-- Evaluating a term `t` under a ground substitution `σ` in `herbrandStructure L` equals
`t.subst σ`. -/
@[simp]
theorem subst_eq_realize_herbrand {L : Language.{u, v}} {V : Type w} (t : L.Term V)
    (σ : V → GroundTerm L) :
    @Term.realize L (GroundTerm L) (herbrandStructure L) V σ t = t.subst σ := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    change Term.func f (fun i ↦ @Term.realize L _ (herbrandStructure L) _ σ (ts i)) = _
    congr 1
    funext i
    exact ih i

/-- A universally quantified unit equation `lhs ≈ rhs` over variables `V`. -/
@[ext]
public structure Equation (L : Language.{u, v}) (V : Type w) where
  /-- The left-hand side term. -/
  lhs : L.Term V
  /-- The right-hand side term. -/
  rhs : L.Term V

/-- Satisfaction of a universally quantified unit equation in an `L`-structure `M`. -/
@[expose] public def Equation.Satisfied {L : Language.{u, v}} {V : Type w}
    (eq : Equation L V) (M : Type*) [L.Structure M] : Prop :=
  ∀ ρ : V → M, eq.lhs.realize ρ = eq.rhs.realize ρ

/-- Satisfaction of a set of universally quantified equations in an `L`-structure `M`. -/
@[expose] public def EquationSetSatisfied {L : Language.{u, v}} {V : Type w}
    (E : Set (Equation L V)) (M : Type*) [L.Structure M] : Prop :=
  ∀ eq ∈ E, eq.Satisfied M

/-- A finite-variable unit equation `∀ x₀ … x_{n-1}, lhs ≈ rhs` encoded as a first-order sentence
in `Mathlib.ModelTheory`. -/
@[expose] public def Equation.toSentence {L : Language.{u, v}} {n : ℕ}
    (eq : Equation L (Fin n)) : L.Sentence :=
  let liftTerm : L.Term (Fin n) → L.Term (Empty ⊕ Fin n) := Term.relabel Sum.inr
  ((liftTerm eq.lhs).bdEqual (liftTerm eq.rhs)).alls

/-- A first-order structure `M` models `eq.toSentence` iff it satisfies `eq`. -/
theorem Equation.realize_toSentence_iff {L : Language.{u, v}} {n : ℕ}
    (eq : Equation L (Fin n)) (M : Type*) [L.Structure M] :
    M ⊨ eq.toSentence ↔ eq.Satisfied M := by
  simp only [Sentence.Realize, Equation.toSentence, BoundedFormula.realize_alls,
    BoundedFormula.realize_bdEqual, Equation.Satisfied, Term.realize_relabel,
    Sum.elim_comp_inr]

/-- A ground disequation `lhs ≉ rhs` over signature `L`. -/
@[ext]
public structure GroundDisequation (L : Language.{u, v}) where
  /-- The left-hand side ground term. -/
  lhs : GroundTerm L
  /-- The right-hand side ground term. -/
  rhs : GroundTerm L

/-- Satisfaction of a ground disequation in an `L`-structure `M`. -/
@[expose] public def GroundDisequation.Satisfied {L : Language.{u, v}}
    (d : GroundDisequation L) (M : Type*) [L.Structure M] : Prop :=
  d.lhs.realize (Empty.elim : Empty → M) ≠ d.rhs.realize (Empty.elim : Empty → M)

/-- Encoding of a ground disequation as a negated equality `L.Sentence`. -/
@[expose] public def GroundDisequation.toSentence {L : Language.{u, v}}
    (d : GroundDisequation L) : L.Sentence :=
  (d.lhs.equal d.rhs).not

/-- A first-order structure `M` models `d.toSentence` iff it satisfies `d`. -/
theorem GroundDisequation.realize_toSentence_iff {L : Language.{u, v}}
    (d : GroundDisequation L) (M : Type*) [L.Structure M] :
    M ⊨ d.toSentence ↔ d.Satisfied M := by
  have hdef : (default : Empty → M) = Empty.elim := funext fun e ↦ Empty.elim e
  simp only [Sentence.Realize, GroundDisequation.toSentence, Formula.realize_not,
    Formula.realize_equal, GroundDisequation.Satisfied, hdef]

/-! ### Single-hole contexts on ground terms -/

/-- A single-hole context on ground terms, representing `t[□]` where a subterm can be replaced. -/
public inductive GroundContext (L : Language.{u, v}) : Type u where
  | hole : GroundContext L
  | func {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → GroundTerm L)
      (ctx : GroundContext L) : GroundContext L

/-- Fill the hole in a context `C` with a ground term `u`, producing `C[u]`. -/
@[expose] public def GroundContext.fill {L : Language.{u, v}} :
    GroundContext L → GroundTerm L → GroundTerm L
  | .hole, u => u
  | .func f i args ctx, u => Term.func f (Function.update args i (ctx.fill u))

@[simp]
theorem GroundContext.fill_hole {L : Language.{u, v}} (u : GroundTerm L) :
    GroundContext.hole.fill u = u :=
  rfl

@[simp]
theorem GroundContext.fill_func {L : Language.{u, v}} {n : ℕ} (f : L.Functions n) (i : Fin n)
    (args : Fin n → GroundTerm L) (ctx : GroundContext L) (u : GroundTerm L) :
    (GroundContext.func f i args ctx).fill u =
      Term.func f (Function.update args i (ctx.fill u)) :=
  rfl

/-- Composition of single-hole contexts: `(C₁.comp C₂).fill u = C₁.fill (C₂.fill u)`. -/
@[expose] public def GroundContext.comp {L : Language.{u, v}} :
    GroundContext L → GroundContext L → GroundContext L
  | .hole, C₂ => C₂
  | .func f i args ctx, C₂ => .func f i args (ctx.comp C₂)

@[simp]
theorem GroundContext.fill_comp {L : Language.{u, v}} (C₁ C₂ : GroundContext L)
    (u : GroundTerm L) :
    (C₁.comp C₂).fill u = C₁.fill (C₂.fill u) := by
  induction C₁ with
  | hole => rfl
  | func f i args ctx ih =>
    simp only [GroundContext.comp, GroundContext.fill, ih]

/-- Single-step context wrapper replacing argument `i` of `Term.func f args`. -/
@[expose] public def GroundContext.arg {L : Language.{u, v}} {n : ℕ} (f : L.Functions n)
    (i : Fin n) (args : Fin n → GroundTerm L) : GroundContext L :=
  .func f i args .hole

@[simp]
theorem GroundContext.fill_arg {L : Language.{u, v}} {n : ℕ} (f : L.Functions n)
    (i : Fin n) (args : Fin n → GroundTerm L) (u : GroundTerm L) :
    (GroundContext.arg f i args).fill u = Term.func f (Function.update args i u) :=
  rfl

/-! ### Context-closed relations and congruence lemmas -/

/-- A binary relation on ground terms is context-closed if it is preserved under replacing one
argument of any function symbol. -/
@[expose] public def ContextClosed {L : Language.{u, v}}
    (r : GroundTerm L → GroundTerm L → Prop) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (args : Fin n → GroundTerm L) (i : Fin n) {u v : GroundTerm L},
    r u v → r (Term.func f (Function.update args i u)) (Term.func f (Function.update args i v))

/-- A context-closed relation is preserved under filling any single-hole context `C`. -/
theorem ContextClosed.fill {L : Language.{u, v}} {r : GroundTerm L → GroundTerm L → Prop}
    (hr : ContextClosed r) (C : GroundContext L) {u v : GroundTerm L} (huv : r u v) :
    r (C.fill u) (C.fill v) := by
  induction C with
  | hole => exact huv
  | func f i args ctx ih =>
    exact hr f args i ih

/-- If `r` is context-closed, then `Relation.ReflTransGen r` is preserved under replacing one
argument of a function symbol. -/
theorem ContextClosed.reflTransGen_update {L : Language.{u, v}}
    {r : GroundTerm L → GroundTerm L → Prop} (hr : ContextClosed r) {n : ℕ}
    (f : L.Functions n) (args : Fin n → GroundTerm L) (i : Fin n) {u v : GroundTerm L}
    (huv : Relation.ReflTransGen r u v) :
    Relation.ReflTransGen r
      (Term.func f (Function.update args i u))
      (Term.func f (Function.update args i v)) := by
  induction huv with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hr f args i hbc)

/-- If `r` is context-closed, then `Relation.ReflTransGen r` is preserved by all contexts. -/
theorem ContextClosed.reflTransGen_fill {L : Language.{u, v}}
    {r : GroundTerm L → GroundTerm L → Prop} (hr : ContextClosed r) (C : GroundContext L)
    {u v : GroundTerm L} (huv : Relation.ReflTransGen r u v) :
    Relation.ReflTransGen r (C.fill u) (C.fill v) := by
  induction huv with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hr.fill C hbc)

/-- If `r` is context-closed, then `Relation.ReflTransGen r` is compatible with simultaneous
rewriting of all arguments of a function symbol. -/
theorem ContextClosed.reflTransGen_func {L : Language.{u, v}}
    {r : GroundTerm L → GroundTerm L → Prop} (hr : ContextClosed r) {n : ℕ}
    (f : L.Functions n) {xs ys : Fin n → GroundTerm L}
    (h : ∀ i, Relation.ReflTransGen r (xs i) (ys i)) :
    Relation.ReflTransGen r (Term.func f xs) (Term.func f ys) := by
  have aux : ∀ k : ℕ, (hk : k ≤ n) →
      Relation.ReflTransGen r (Term.func f xs)
        (Term.func f (fun i : Fin n ↦ if i.val < k then ys i else xs i)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact .refl
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hk_lt⟩
      let cur : Fin n → GroundTerm L := fun i ↦ if i.val < k then ys i else xs i
      have hprev := ih (Nat.le_of_lt hk_lt)
      have hupd :
          Function.update cur idx (xs idx) = cur := by
        funext i
        by_cases hi : i = idx
        · subst hi
          simp [cur, idx]
        · simp [Function.update_of_ne hi]
      have hnext :
          Function.update cur idx (ys idx) =
            fun i : Fin n ↦ if i.val < k + 1 then ys i else xs i := by
        funext i
        by_cases hi : i = idx
        · subst hi
          simp [idx]
        · have hne : i.val ≠ k := fun heq ↦ hi (Fin.ext heq)
          simp only [Function.update_of_ne hi, cur, Nat.lt_succ_iff]
          by_cases hlt : i.val < k
          · simp [hlt, Nat.le_of_lt hlt]
          · have hnotle : ¬ i.val ≤ k := fun hle ↦ hlt (Nat.lt_of_le_of_ne hle hne)
            simp [hlt, hnotle]
      have hstep :
          Relation.ReflTransGen r
            (Term.func f (Function.update cur idx (xs idx)))
            (Term.func f (Function.update cur idx (ys idx))) :=
        hr.reflTransGen_update f cur idx (h idx)
      rw [hupd, hnext] at hstep
      exact hprev.trans hstep
  have hfull := aux n le_rfl
  convert hfull using 2
  funext i
  simp [i.isLt]

/-- If `r` is context-closed, rewriting ground substitutions componentwise lifts to any term. -/
theorem ContextClosed.reflTransGen_subst {L : Language.{u, v}} {V : Type w}
    {r : GroundTerm L → GroundTerm L → Prop} (hr : ContextClosed r) (t : L.Term V)
    {σ τ : V → GroundTerm L} (h : ∀ x, Relation.ReflTransGen r (σ x) (τ x)) :
    Relation.ReflTransGen r (t.subst σ) (t.subst τ) := by
  induction t with
  | var x => exact h x
  | func f ts ih =>
    exact hr.reflTransGen_func f (fun i ↦ ih i)

/-- If `r` is context-closed, then `Relation.EqvGen r` is preserved by contexts. -/
theorem ContextClosed.eqvGen_fill {L : Language.{u, v}}
    {r : GroundTerm L → GroundTerm L → Prop} (hr : ContextClosed r) (C : GroundContext L)
    {u v : GroundTerm L} (huv : Relation.EqvGen r u v) :
    Relation.EqvGen r (C.fill u) (C.fill v) := by
  induction huv with
  | rel _ _ h => exact .rel _ _ (hr.fill C h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- If `r` is context-closed, then `Relation.EqvGen r` is a congruence on function symbols. -/
theorem ContextClosed.eqvGen_func {L : Language.{u, v}}
    {r : GroundTerm L → GroundTerm L → Prop} (hr : ContextClosed r) {n : ℕ}
    (f : L.Functions n) {xs ys : Fin n → GroundTerm L}
    (h : ∀ i, Relation.EqvGen r (xs i) (ys i)) :
    Relation.EqvGen r (Term.func f xs) (Term.func f ys) := by
  have aux : ∀ k : ℕ, (hk : k ≤ n) →
      Relation.EqvGen r (Term.func f xs)
        (Term.func f (fun i : Fin n ↦ if i.val < k then ys i else xs i)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact .refl _
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hk_lt⟩
      let cur : Fin n → GroundTerm L := fun i ↦ if i.val < k then ys i else xs i
      have hprev := ih (Nat.le_of_lt hk_lt)
      have hupd : Function.update cur idx (xs idx) = cur := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [cur, idx]
        · simp [Function.update_of_ne hi]
      have hnext : Function.update cur idx (ys idx) =
          fun i : Fin n ↦ if i.val < k + 1 then ys i else xs i := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [idx]
        · have hne : i.val ≠ k := fun heq ↦ hi (Fin.ext heq)
          simp only [Function.update_of_ne hi, cur, Nat.lt_succ_iff]
          by_cases hlt : i.val < k
          · simp [hlt, Nat.le_of_lt hlt]
          · have hnotle : ¬ i.val ≤ k := fun hle ↦ hlt (Nat.lt_of_le_of_ne hle hne)
            simp [hlt, hnotle]
      have hstep : Relation.EqvGen r
          (Term.func f (Function.update cur idx (xs idx)))
          (Term.func f (Function.update cur idx (ys idx))) :=
        hr.eqvGen_fill (.arg f idx cur) (h idx)
      rw [hupd, hnext] at hstep
      exact .trans _ _ _ hprev hstep
  have hfull := aux n le_rfl
  convert hfull using 2
  funext i
  simp [i.isLt]

/-! ### Ground term orderings and ground rewrite relations -/

/-- A total, well-founded, context-compatible strict ordering `≺` on ground terms (Section 3,
`main.tex:215-216`), i.e., a ground reduction ordering used by unfailing completion / superposition.
-/
public structure GroundTermOrdering (L : Language.{u, v}) where
  /-- The strict ordering `s ≺ t` on ground terms. -/
  lt : GroundTerm L → GroundTerm L → Prop
  /-- Irreflexivity of `≺`. -/
  irrefl : ∀ t, ¬ lt t t
  /-- Transitivity of `≺`. -/
  trans : ∀ {s t u}, lt s t → lt t u → lt s u
  /-- Totality on ground terms: distinct ground terms are comparable. -/
  total : ∀ {s t}, s ≠ t → lt s t ∨ lt t s
  /-- Well-foundedness of `≺` (no infinite strictly descending chains). -/
  wf : WellFounded lt
  /-- Compatibility with contexts (monotonicity under function application). -/
  contextCompat : ContextClosed lt

/-- `GroundTermOrdering.lt` is preserved under arbitrary single-hole contexts. -/
theorem GroundTermOrdering.lt_fill {L : Language.{u, v}} (ord : GroundTermOrdering L)
    (C : GroundContext L) {u v : GroundTerm L} (h : ord.lt u v) :
    ord.lt (C.fill u) (C.fill v) :=
  ContextClosed.fill ord.contextCompat C h

/-- Asymmetry of `GroundTermOrdering.lt`. -/
theorem GroundTermOrdering.asymm {L : Language.{u, v}} (ord : GroundTermOrdering L)
    {s t : GroundTerm L} (h : ord.lt s t) : ¬ ord.lt t s :=
  fun h' ↦ ord.irrefl s (ord.trans h h')

/-- Definition `rewrite` (Section 3, `main.tex:227-231`):
a ground term `C[σ(l)]` can be rewritten to `C[σ(r)]` when there is a ground instance
`σ(l) ≈ σ(r)` of an (implicitly symmetric) equation in `E` with `σ(l) ≻ σ(r)`, i.e.,
`lt (σ(r)) (σ(l))`. -/
public inductive OrderedRewrite {L : Language.{u, v}} {V : Type w}
    (E : Set (Equation L V)) (lt : GroundTerm L → GroundTerm L → Prop) :
    GroundTerm L → GroundTerm L → Prop where
  | step_lr (C : GroundContext L) {eq : Equation L V} (heq : eq ∈ E)
      (σ : V → GroundTerm L) (hlt : lt (eq.rhs.subst σ) (eq.lhs.subst σ)) :
      OrderedRewrite E lt (C.fill (eq.lhs.subst σ)) (C.fill (eq.rhs.subst σ))
  | step_rl (C : GroundContext L) {eq : Equation L V} (heq : eq ∈ E)
      (σ : V → GroundTerm L) (hlt : lt (eq.lhs.subst σ) (eq.rhs.subst σ)) :
      OrderedRewrite E lt (C.fill (eq.rhs.subst σ)) (C.fill (eq.lhs.subst σ))

/-- Directed ground rewriting by a set of oriented rewrite rules `R` (Sections 4–5). -/
public inductive DirectedRewrite {L : Language.{u, v}} {V : Type w}
    (R : Set (Equation L V)) : GroundTerm L → GroundTerm L → Prop where
  | step (C : GroundContext L) {rule : Equation L V} (hrule : rule ∈ R)
      (σ : V → GroundTerm L) :
      DirectedRewrite R (C.fill (rule.lhs.subst σ)) (C.fill (rule.rhs.subst σ))

/-- Unoriented symmetric ground equational step induced by a set of equations `E`. -/
public inductive GroundEqStep {L : Language.{u, v}} {V : Type w}
    (E : Set (Equation L V)) : GroundTerm L → GroundTerm L → Prop where
  | step_lr (C : GroundContext L) {eq : Equation L V} (heq : eq ∈ E)
      (σ : V → GroundTerm L) :
      GroundEqStep E (C.fill (eq.lhs.subst σ)) (C.fill (eq.rhs.subst σ))
  | step_rl (C : GroundContext L) {eq : Equation L V} (heq : eq ∈ E)
      (σ : V → GroundTerm L) :
      GroundEqStep E (C.fill (eq.rhs.subst σ)) (C.fill (eq.lhs.subst σ))

/-- `OrderedRewrite` is closed under contexts. -/
theorem orderedRewrite_contextClosed {L : Language.{u, v}} {V : Type w}
    (E : Set (Equation L V)) (lt : GroundTerm L → GroundTerm L → Prop) :
    ContextClosed (OrderedRewrite E lt) := by
  intro n f args i u v huv
  cases huv with
  | step_lr C heq σ hlt =>
    simpa [GroundContext.fill_comp] using
      OrderedRewrite.step_lr ((GroundContext.arg f i args).comp C) heq σ hlt
  | step_rl C heq σ hlt =>
    simpa [GroundContext.fill_comp] using
      OrderedRewrite.step_rl ((GroundContext.arg f i args).comp C) heq σ hlt

/-- `DirectedRewrite` is closed under contexts. -/
theorem directedRewrite_contextClosed {L : Language.{u, v}} {V : Type w}
    (R : Set (Equation L V)) :
    ContextClosed (DirectedRewrite R) := by
  intro n f args i u v huv
  cases huv with
  | step C hrule σ =>
    simpa [GroundContext.fill_comp] using
      DirectedRewrite.step ((GroundContext.arg f i args).comp C) hrule σ

/-- `GroundEqStep` is closed under contexts. -/
theorem groundEqStep_contextClosed {L : Language.{u, v}} {V : Type w}
    (E : Set (Equation L V)) :
    ContextClosed (GroundEqStep E) := by
  intro n f args i u v huv
  cases huv with
  | step_lr C heq σ =>
    simpa [GroundContext.fill_comp] using
      GroundEqStep.step_lr ((GroundContext.arg f i args).comp C) heq σ
  | step_rl C heq σ =>
    simpa [GroundContext.fill_comp] using
      GroundEqStep.step_rl ((GroundContext.arg f i args).comp C) heq σ

/-- Every `OrderedRewrite` step strictly decreases the ground term ordering `ord.lt`. -/
theorem orderedRewrite_lt {L : Language.{u, v}} {V : Type w}
    (E : Set (Equation L V)) (ord : GroundTermOrdering L) {s t : GroundTerm L}
    (h : OrderedRewrite E ord.lt s t) : ord.lt t s := by
  cases h with
  | step_lr C _ _ hlt => exact ord.lt_fill C hlt
  | step_rl C _ _ hlt => exact ord.lt_fill C hlt

/-- Termination of ordered ground rewriting (Section 3, `main.tex:244`): since `ord.lt` is
well-founded and context-compatible, `OrderedRewrite E ord.lt` is terminating
(`Relation.Terminating` from `Cslib`). -/
theorem orderedRewrite_terminating {L : Language.{u, v}} {V : Type w}
    (E : Set (Equation L V)) (ord : GroundTermOrdering L) :
    Relation.Terminating (OrderedRewrite E ord.lt) :=
  Relation.Terminating.of_le (r := fun a b ↦ ord.lt b a) ord.wf
    (fun _ _ h ↦ orderedRewrite_lt E ord h)

/-- A set of equations `R` is pre-ordered with respect to `lt` (Section 5, `main.tex:448-449`)
when every ground instance satisfies `σ(l) ≻ σ(r)`. -/
@[expose] public def IsPreordered {L : Language.{u, v}} {V : Type w}
    (R : Set (Equation L V)) (lt : GroundTerm L → GroundTerm L → Prop) : Prop :=
  ∀ eq ∈ R, ∀ σ : V → GroundTerm L, lt (eq.rhs.subst σ) (eq.lhs.subst σ)

/-- For a pre-ordered system `R` under a strict ground term ordering `ord`, ordered rewriting and
directed rewriting coincide identically (Section 5, `main.tex:448-449`). -/
theorem orderedRewrite_eq_directedRewrite_of_preordered {L : Language.{u, v}} {V : Type w}
    {R : Set (Equation L V)} {ord : GroundTermOrdering L}
    (hpre : IsPreordered R ord.lt) :
    OrderedRewrite R ord.lt = DirectedRewrite R := by
  funext s t
  apply propext
  constructor
  · intro h
    cases h with
    | step_lr C heq σ _ => exact .step C heq σ
    | step_rl C heq σ hlt => exact False.elim (ord.asymm (hpre _ heq σ) hlt)
  · intro h
    cases h with
    | step C hrule σ => exact .step_lr C hrule σ (hpre _ hrule σ)

/-- Every pre-ordered directed rewrite system terminates. -/
theorem directedRewrite_terminating_of_preordered {L : Language.{u, v}} {V : Type w}
    {R : Set (Equation L V)} {ord : GroundTermOrdering L}
    (hpre : IsPreordered R ord.lt) :
    Relation.Terminating (DirectedRewrite R) := by
  rw [← orderedRewrite_eq_directedRewrite_of_preordered hpre]
  exact orderedRewrite_terminating R ord

/-- Totality of `ord.lt` ensures that the equivalence closure of `OrderedRewrite E ord.lt` equals
the equivalence closure of all unoriented ground equational steps `GroundEqStep E`. -/
theorem eqvGen_orderedRewrite_eq_groundEqStep {L : Language.{u, v}} {V : Type w}
    (E : Set (Equation L V)) (ord : GroundTermOrdering L) :
    Relation.EqvGen (OrderedRewrite E ord.lt) = Relation.EqvGen (GroundEqStep E) := by
  funext s t
  apply propext
  constructor
  · intro h
    induction h with
    | rel _ _ hstep =>
      cases hstep with
      | step_lr C heq σ _ => exact .rel _ _ (.step_lr C heq σ)
      | step_rl C heq σ _ => exact .rel _ _ (.step_rl C heq σ)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel _ _ hstep =>
      cases hstep with
      | @step_lr C eq heq σ =>
        by_cases he : eq.lhs.subst σ = eq.rhs.subst σ
        · rw [he]
          exact .refl _
        · rcases ord.total he with hlt | hgt
          · exact .symm _ _ (.rel _ _ (.step_rl C heq σ hlt))
          · exact .rel _ _ (.step_lr C heq σ hgt)
      | @step_rl C eq heq σ =>
        by_cases he : eq.lhs.subst σ = eq.rhs.subst σ
        · rw [he]
          exact .refl _
        · rcases ord.total he with hlt | hgt
          · exact .rel _ _ (.step_rl C heq σ hlt)
          · exact .symm _ _ (.rel _ _ (.step_lr C heq σ hgt))
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The equivalence closure of `DirectedRewrite R` coincides with the equivalence closure of
`GroundEqStep R`. -/
theorem eqvGen_directedRewrite_eq_groundEqStep {L : Language.{u, v}} {V : Type w}
    (R : Set (Equation L V)) :
    Relation.EqvGen (DirectedRewrite R) = Relation.EqvGen (GroundEqStep R) := by
  funext s t
  apply propext
  constructor
  · intro h
    induction h with
    | rel _ _ hstep =>
      cases hstep with
      | step C hrule σ => exact .rel _ _ (.step_lr C hrule σ)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel _ _ hstep =>
      cases hstep with
      | step_lr C hrule σ => exact .rel _ _ (.step C hrule σ)
      | step_rl C hrule σ => exact .symm _ _ (.rel _ _ (.step C hrule σ))
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-! ### Birkhoff equational derivability -/

/-- Birkhoff equational derivability `E ⊢ s ≈ t` on open terms over `V`: closure of `E` under
reflexivity, symmetry, transitivity, substitution, and congruence. -/
public inductive EqDerivable {L : Language.{u, v}} {V : Type w}
    (E : Set (Equation L V)) : L.Term V → L.Term V → Prop where
  | ax {eq : Equation L V} (heq : eq ∈ E) : EqDerivable E eq.lhs eq.rhs
  | refl (t : L.Term V) : EqDerivable E t t
  | symm {s t : L.Term V} (h : EqDerivable E s t) : EqDerivable E t s
  | trans {s t u : L.Term V} (h₁ : EqDerivable E s t) (h₂ : EqDerivable E t u) :
      EqDerivable E s u
  | subst {s t : L.Term V} (h : EqDerivable E s t) (σ : V → L.Term V) :
      EqDerivable E (s.subst σ) (t.subst σ)
  | func {n : ℕ} (f : L.Functions n) {xs ys : Fin n → L.Term V}
      (h : ∀ i, EqDerivable E (xs i) (ys i)) :
      EqDerivable E (Term.func f xs) (Term.func f ys)

private theorem subst_subst {L : Language.{u, v}} {α β γ : Type*} (t : L.Term α)
    (σ : α → L.Term β) (τ : β → L.Term γ) :
    (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i

/-- Soundness of Birkhoff equational derivability for ground instances: if `E ⊢ s ≈ t`, then
every ground instance `σ(s) ≈ σ(t)` lies in `Relation.EqvGen (GroundEqStep E)`. -/
theorem EqDerivable.sound_groundEqStep {L : Language.{u, v}} {V : Type w}
    {E : Set (Equation L V)} {s t : L.Term V} (h : EqDerivable E s t)
    (σ : V → GroundTerm L) :
    Relation.EqvGen (GroundEqStep E) (s.subst σ) (t.subst σ) := by
  induction h generalizing σ with
  | ax heq =>
    exact .rel _ _ (GroundEqStep.step_lr .hole heq σ)
  | refl _ =>
    exact .refl _
  | symm _ ih =>
    exact .symm _ _ (ih σ)
  | trans _ _ ih₁ ih₂ =>
    exact .trans _ _ _ (ih₁ σ) (ih₂ σ)
  | subst _ τ ih =>
    rw [subst_subst, subst_subst]
    exact ih (fun x ↦ (τ x).subst σ)
  | func f _ ih =>
    exact ContextClosed.eqvGen_func (groundEqStep_contextClosed E) f (fun i ↦ ih i σ)

/-- Every equation in `E` has all its ground instances in `Relation.EqvGen (GroundEqStep E)`. -/
theorem groundEqStep_of_mem {L : Language.{u, v}} {V : Type w}
    {E : Set (Equation L V)} {eq : Equation L V} (heq : eq ∈ E) (σ : V → GroundTerm L) :
    Relation.EqvGen (GroundEqStep E) (eq.lhs.subst σ) (eq.rhs.subst σ) :=
  (EqDerivable.ax heq).sound_groundEqStep σ

end Papers.arxiv_2602_16324
