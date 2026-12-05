module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Ferreira, Kevin Batz, Alexandra
   Silva, "SMT-Based Active Learning of Weighted Automata", arXiv:2605.07758,
   https://arxiv.org/abs/2605.07758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Partrec
public import Papers.arxiv_2605_07758.Learning
public import TauCeti.Computability.Primrec.List
public import TauCeti.ModelTheory.Encoding.Term
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix

/-!
# Semiring Equation Systems, Decidable Semirings, and `getAutomaton` Encodings

This module formalizes Section 4 (`sec:getaut`) of Ferreira, Batz, and Silva,
"SMT-Based Active Learning of Weighted Automata" (`arXiv:2605.07758`):

* `SemiringTerm` and `EquationSystem`: finite equation systems over a semiring `S` matching
  the exact grammar `Φ → t = t | Φ ∧ Φ`, `t → s | x | t ⊕ t | t ⊙ t` (lines 645–658).
* `Primcodable` instances for `SemiringTerm S ℕ` and `EquationSystem S ℕ`, built via
  `TauCeti.ModelTheory.Encoding.Term`.
* `DecidableSemiring` (`def:decidable`, lines 662–671), requiring genuine Turing/μ-recursive
  computability (`Computable sat`) together with computable semiring operations.
* `decidableSemiring_of_small_model` and `decidableSemiring_of_finite`: master small-model
  computability theorem and decidability of all finite semirings (line 673).
* `naiveEqSys` and `getAutomatonNaive` (Section 4.1, lines 682–696), yielding the first proof
  of Theorem `thm:getaut_for_decidable`.
* `swalEqSys` and `getAutomatonSWAL` (Section 4.2 & Figure `fig:eqsys`, lines 844–861),
  yielding the second proof of Theorem `thm:getaut_for_decidable`.
* Verified encoding examples `ex:enc-naive`, `ex:enc-swal`, and the incremental suffix-sharing
  example (lines 698–720, 863–920).
-/

public section

namespace Papers.arxiv_2605_07758

universe u v w

/-! ### Finite Equation Systems over a Semiring (Section 4, lines 645–660) -/

/-- Semiring terms `t → s ∈ S | x | t ⊕ t | t ⊙ t` (Section 4, lines 651–658). -/
inductive SemiringTerm (S : Type u) (V : Type v) where
  /-- Constant weight `s ∈ S`. -/
  | const (s : S)
  /-- Variable `x ∈ V`. -/
  | var (x : V)
  /-- Semiring sum `t₁ ⊕ t₂`. -/
  | add (t₁ t₂ : SemiringTerm S V)
  /-- Semiring product `t₁ ⊙ t₂`. -/
  | mul (t₁ t₂ : SemiringTerm S V)
  deriving DecidableEq, Repr

namespace SemiringTerm

/-- Evaluate a semiring term under a variable assignment `ρ : V → S`. -/
def eval {S : Type u} {V : Type v} [Semiring S] (ρ : V → S) : SemiringTerm S V → S
  | const s => s
  | var x => ρ x
  | add t₁ t₂ => t₁.eval ρ + t₂.eval ρ
  | mul t₁ t₂ => t₁.eval ρ * t₂.eval ρ

@[simp] theorem eval_const {S : Type u} {V : Type v} [Semiring S] (ρ : V → S) (s : S) :
    (const s).eval ρ = s := by rfl

@[simp] theorem eval_var {S : Type u} {V : Type v} [Semiring S] (ρ : V → S) (x : V) :
    (var x : SemiringTerm S V).eval ρ = ρ x := by rfl

@[simp] theorem eval_add {S : Type u} {V : Type v} [Semiring S] (ρ : V → S)
    (t₁ t₂ : SemiringTerm S V) :
    (add t₁ t₂).eval ρ = t₁.eval ρ + t₂.eval ρ := by rfl

@[simp] theorem eval_mul {S : Type u} {V : Type v} [Semiring S] (ρ : V → S)
    (t₁ t₂ : SemiringTerm S V) :
    (mul t₁ t₂).eval ρ = t₁.eval ρ * t₂.eval ρ := by rfl

/-- Rename variables in a `SemiringTerm` along `f : V → W`. -/
def mapVars {S : Type u} {V : Type v} {W : Type w} (f : V → W) :
    SemiringTerm S V → SemiringTerm S W
  | const s => const s
  | var x => var (f x)
  | add t₁ t₂ => add (t₁.mapVars f) (t₂.mapVars f)
  | mul t₁ t₂ => mul (t₁.mapVars f) (t₂.mapVars f)

theorem eval_mapVars {S : Type u} {V : Type v} {W : Type w} [Semiring S]
    (f : V → W) (ρ : W → S) (t : SemiringTerm S V) :
    (t.mapVars f).eval ρ = t.eval (ρ ∘ f) := by
  induction t with
  | const s => rfl
  | var x => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [mapVars, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [mapVars, ih₁, ih₂]

/-- List of all variables occurring in a term. -/
def vars {S : Type u} {V : Type v} : SemiringTerm S V → List V
  | const _ => []
  | var x => [x]
  | add t₁ t₂ => t₁.vars ++ t₂.vars
  | mul t₁ t₂ => t₁.vars ++ t₂.vars

@[simp] theorem vars_const {S : Type u} {V : Type v} (s : S) :
    (const s : SemiringTerm S V).vars = [] := by rfl

@[simp] theorem vars_var {S : Type u} {V : Type v} (x : V) :
    (var x : SemiringTerm S V).vars = [x] := by rfl

@[simp] theorem vars_add {S : Type u} {V : Type v} (t₁ t₂ : SemiringTerm S V) :
    (add t₁ t₂).vars = t₁.vars ++ t₂.vars := by rfl

@[simp] theorem vars_mul {S : Type u} {V : Type v} (t₁ t₂ : SemiringTerm S V) :
    (mul t₁ t₂).vars = t₁.vars ++ t₂.vars := by rfl

/-- Evaluation of a term depends only on the assignment's values on `t.vars`. -/
theorem eval_congr {S : Type u} {V : Type v} [Semiring S] {ρ₁ ρ₂ : V → S}
    (t : SemiringTerm S V) (h : ∀ x ∈ t.vars, ρ₁ x = ρ₂ x) :
    t.eval ρ₁ = t.eval ρ₂ := by
  induction t with
  | const s => rfl
  | var x => exact h x (List.mem_singleton_self x)
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [eval_add]
    rw [ih₁ fun x hx ↦ h x (List.mem_append_left _ hx),
        ih₂ fun x hx ↦ h x (List.mem_append_right _ hx)]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [eval_mul]
    rw [ih₁ fun x hx ↦ h x (List.mem_append_left _ hx),
        ih₂ fun x hx ↦ h x (List.mem_append_right _ hx)]

/-- Finite sum of a list of semiring terms. -/
def sumList {S : Type u} {V : Type v} [Zero S] : List (SemiringTerm S V) → SemiringTerm S V
  | [] => const 0
  | [t] => t
  | t :: t' :: ts => add t (sumList (t' :: ts))

theorem eval_sumList {S : Type u} {V : Type v} [Semiring S] (ρ : V → S)
    (ts : List (SemiringTerm S V)) :
    (sumList ts).eval ρ = (ts.map (eval ρ)).sum := by
  match ts with
  | [] => simp [sumList]
  | [t] => simp [sumList]
  | t :: t' :: ts =>
    simp only [sumList, eval_add, List.map_cons, List.sum_cons]
    congr 1
    exact eval_sumList ρ (t' :: ts)

/-- Finite sum over `Fin n` of semiring terms. -/
def sumFin {S : Type u} {V : Type v} [Zero S] {n : ℕ}
    (f : Fin n → SemiringTerm S V) : SemiringTerm S V :=
  sumList (List.ofFn f)

theorem eval_sumFin {S : Type u} {V : Type v} [Semiring S] (ρ : V → S) {n : ℕ}
    (f : Fin n → SemiringTerm S V) :
    (sumFin f).eval ρ = ∑ i : Fin n, (f i).eval ρ := by
  rw [sumFin, eval_sumList, List.map_ofFn, ← Fin.sum_ofFn]
  rfl

/-- AST node count of a `SemiringTerm`. -/
def size {S : Type u} {V : Type v} : SemiringTerm S V → ℕ
  | const _ => 1
  | var _ => 1
  | add t₁ t₂ => t₁.size + t₂.size + 1
  | mul t₁ t₂ => t₁.size + t₂.size + 1

@[simp] theorem size_const {S : Type u} {V : Type v} (s : S) :
    (const s : SemiringTerm S V).size = 1 := by rfl

@[simp] theorem size_var {S : Type u} {V : Type v} (x : V) :
    (var x : SemiringTerm S V).size = 1 := by rfl

@[simp] theorem size_add {S : Type u} {V : Type v} (t₁ t₂ : SemiringTerm S V) :
    (add t₁ t₂).size = t₁.size + t₂.size + 1 := by rfl

@[simp] theorem size_mul {S : Type u} {V : Type v} (t₁ t₂ : SemiringTerm S V) :
    (mul t₁ t₂).size = t₁.size + t₂.size + 1 := by rfl

end SemiringTerm

/-- Finite equation systems `Φ → t = t | Φ ∧ Φ` over a semiring `S` (Section 4, line 646). -/
inductive EquationSystem (S : Type u) (V : Type v) where
  /-- Single equation `lhs = rhs`. -/
  | eq (lhs rhs : SemiringTerm S V)
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : EquationSystem S V)
  deriving DecidableEq, Repr

namespace EquationSystem

/-- Satisfaction of an equation system `φ` by an assignment `ρ : V → S`. -/
def Satisfies {S : Type u} {V : Type v} [Semiring S] (ρ : V → S) :
    EquationSystem S V → Prop
  | eq lhs rhs => lhs.eval ρ = rhs.eval ρ
  | and φ₁ φ₂ => φ₁.Satisfies ρ ∧ φ₂.Satisfies ρ

@[simp] theorem satisfies_eq {S : Type u} {V : Type v} [Semiring S] (ρ : V → S)
    (lhs rhs : SemiringTerm S V) :
    (eq lhs rhs).Satisfies ρ ↔ lhs.eval ρ = rhs.eval ρ := by rfl

@[simp] theorem satisfies_and {S : Type u} {V : Type v} [Semiring S] (ρ : V → S)
    (φ₁ φ₂ : EquationSystem S V) :
    (and φ₁ φ₂).Satisfies ρ ↔ φ₁.Satisfies ρ ∧ φ₂.Satisfies ρ := by rfl

/-- An equation system is satisfiable iff some assignment `ρ : V → S` satisfies it. -/
def IsSatisfiable {S : Type u} {V : Type v} [Semiring S] (φ : EquationSystem S V) : Prop :=
  ∃ ρ : V → S, φ.Satisfies ρ

theorem isSatisfiable_iff {S : Type u} {V : Type v} [Semiring S] (φ : EquationSystem S V) :
    φ.IsSatisfiable ↔ ∃ ρ : V → S, φ.Satisfies ρ := by rfl

/-- Rename variables in an `EquationSystem` along `f : V → W`. -/
def mapVars {S : Type u} {V : Type v} {W : Type w} (f : V → W) :
    EquationSystem S V → EquationSystem S W
  | eq l r => eq (l.mapVars f) (r.mapVars f)
  | and φ₁ φ₂ => and (φ₁.mapVars f) (φ₂.mapVars f)

theorem satisfies_mapVars {S : Type u} {V : Type v} {W : Type w} [Semiring S]
    (f : V → W) (ρ : W → S) (φ : EquationSystem S V) :
    (φ.mapVars f).Satisfies ρ ↔ φ.Satisfies (ρ ∘ f) := by
  induction φ with
  | eq l r => simp [mapVars, SemiringTerm.eval_mapVars]
  | and φ₁ φ₂ ih₁ ih₂ => simp [mapVars, ih₁, ih₂]

theorem isSatisfiable_mapVars_of_injective {S : Type u} {V : Type v} {W : Type w} [Semiring S]
    {f : V → W} (hf : Function.Injective f) (φ : EquationSystem S V) :
    (φ.mapVars f).IsSatisfiable ↔ φ.IsSatisfiable := by
  classical
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ ∘ f, (satisfies_mapVars f ρ φ).mp hρ⟩
  · rintro ⟨ρ, hρ⟩
    let ρ' : W → S := fun w ↦ if h : ∃ v, f v = w then ρ h.choose else 0
    refine ⟨ρ', (satisfies_mapVars f ρ' φ).mpr ?_⟩
    have hcomp : ρ' ∘ f = ρ := by
      funext v
      have hex : ∃ v', f v' = f v := ⟨v, rfl⟩
      simp only [Function.comp_apply, ρ', dite_eq_left hex]
      exact congrArg ρ (hf hex.choose_spec)
    rwa [hcomp]

/-- List of all variables occurring in an equation system. -/
def vars {S : Type u} {V : Type v} : EquationSystem S V → List V
  | eq l r => l.vars ++ r.vars
  | and φ₁ φ₂ => φ₁.vars ++ φ₂.vars

@[simp] theorem vars_eq {S : Type u} {V : Type v} (l r : SemiringTerm S V) :
    (eq l r).vars = l.vars ++ r.vars := by rfl

@[simp] theorem vars_and {S : Type u} {V : Type v} (φ₁ φ₂ : EquationSystem S V) :
    (and φ₁ φ₂).vars = φ₁.vars ++ φ₂.vars := by rfl

/-- Satisfaction of an equation system depends only on `φ.vars`. -/
theorem satisfies_congr {S : Type u} {V : Type v} [Semiring S] {ρ₁ ρ₂ : V → S}
    (φ : EquationSystem S V) (h : ∀ x ∈ φ.vars, ρ₁ x = ρ₂ x) :
    φ.Satisfies ρ₁ ↔ φ.Satisfies ρ₂ := by
  induction φ with
  | eq l r =>
    simp only [satisfies_eq]
    rw [l.eval_congr fun x hx ↦ h x (List.mem_append_left _ hx),
        r.eval_congr fun x hx ↦ h x (List.mem_append_right _ hx)]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [satisfies_and]
    rw [ih₁ fun x hx ↦ h x (List.mem_append_left _ hx),
        ih₂ fun x hx ↦ h x (List.mem_append_right _ hx)]

/-- Flatten an equation system into its list of equations. -/
def toList {S : Type u} {V : Type v} :
    EquationSystem S V → List (SemiringTerm S V × SemiringTerm S V)
  | eq l r => [(l, r)]
  | and φ₁ φ₂ => φ₁.toList ++ φ₂.toList

@[simp] theorem toList_eq {S : Type u} {V : Type v} (l r : SemiringTerm S V) :
    (eq l r).toList = [(l, r)] := by rfl

@[simp] theorem toList_and {S : Type u} {V : Type v} (φ₁ φ₂ : EquationSystem S V) :
    (and φ₁ φ₂).toList = φ₁.toList ++ φ₂.toList := by rfl

theorem satisfies_iff_forall_toList {S : Type u} {V : Type v} [Semiring S]
    (ρ : V → S) (φ : EquationSystem S V) :
    φ.Satisfies ρ ↔ ∀ p ∈ φ.toList, p.1.eval ρ = p.2.eval ρ := by
  induction φ with
  | eq l r => simp [toList]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [satisfies_and, toList, List.mem_append, ih₁, ih₂]
    constructor
    · rintro ⟨h1, h2⟩ p (hp | hp)
      · exact h1 p hp
      · exact h2 p hp
    · intro h
      exact ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩

/-- Conjoin a nonempty list of equation pairs into an `EquationSystem`. -/
def ofNonemptyList {S : Type u} {V : Type v} :
    (l : List (SemiringTerm S V × SemiringTerm S V)) → l ≠ [] → EquationSystem S V
  | [(t₁, t₂)], _ => eq t₁ t₂
  | (t₁, t₂) :: p :: ps, _ => and (eq t₁ t₂) (ofNonemptyList (p :: ps) (List.cons_ne_nil _ _))

theorem satisfies_ofNonemptyList {S : Type u} {V : Type v} [Semiring S] (ρ : V → S)
    (l : List (SemiringTerm S V × SemiringTerm S V)) (hl : l ≠ []) :
    (ofNonemptyList l hl).Satisfies ρ ↔ ∀ p ∈ l, p.1.eval ρ = p.2.eval ρ := by
  match l with
  | [(t₁, t₂)] => simp [ofNonemptyList]
  | (t₁, t₂) :: p :: ps =>
    simp only [ofNonemptyList, satisfies_and, satisfies_eq]
    rw [satisfies_ofNonemptyList ρ (p :: ps) (List.cons_ne_nil _ _)]
    constructor
    · rintro ⟨h1, h2⟩ q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h1
      · exact h2 q hq'
    · intro h
      exact ⟨h (t₁, t₂) List.mem_cons_self, fun q hq ↦ h q (List.mem_cons_of_mem _ hq)⟩

/-- Prepend a possibly empty list of equation pairs onto an existing `EquationSystem`. -/
def prependList {S : Type u} {V : Type v} :
    List (SemiringTerm S V × SemiringTerm S V) → EquationSystem S V → EquationSystem S V
  | [], φ => φ
  | (t₁, t₂) :: ps, φ => and (eq t₁ t₂) (prependList ps φ)

theorem satisfies_prependList {S : Type u} {V : Type v} [Semiring S] (ρ : V → S)
    (l : List (SemiringTerm S V × SemiringTerm S V)) (φ : EquationSystem S V) :
    (prependList l φ).Satisfies ρ ↔ (∀ p ∈ l, p.1.eval ρ = p.2.eval ρ) ∧ φ.Satisfies ρ := by
  induction l with
  | nil => simp [prependList]
  | cons p ps ih =>
    rcases p with ⟨t₁, t₂⟩
    simp only [prependList, satisfies_and, satisfies_eq, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h3⟩
      rintro q (rfl | hq)
      · exact h1
      · exact h2 q hq
    · rintro ⟨h1, h2⟩
      exact ⟨h1 (t₁, t₂) (Or.inl rfl), fun q hq ↦ h1 q (Or.inr hq), h2⟩

/-- Decidable evaluation of an equation system under an assignment. -/
def evalBool {S : Type u} {V : Type v} [Semiring S] [DecidableEq S]
    (ρ : V → S) : EquationSystem S V → Bool
  | eq l r => decide (l.eval ρ = r.eval ρ)
  | and φ₁ φ₂ => φ₁.evalBool ρ && φ₂.evalBool ρ

theorem evalBool_eq_true_iff {S : Type u} {V : Type v} [Semiring S] [DecidableEq S]
    (ρ : V → S) (φ : EquationSystem S V) :
    φ.evalBool ρ = true ↔ φ.Satisfies ρ := by
  induction φ with
  | eq l r => simp [evalBool]
  | and φ₁ φ₂ ih₁ ih₂ => simp [evalBool, ih₁, ih₂]

/-- Number of equations plus AST nodes in an `EquationSystem`. -/
def size {S : Type u} {V : Type v} : EquationSystem S V → ℕ
  | eq l r => l.size + r.size + 1
  | and φ₁ φ₂ => φ₁.size + φ₂.size + 1

@[simp] theorem size_eq {S : Type u} {V : Type v} (l r : SemiringTerm S V) :
    (eq l r).size = l.size + r.size + 1 := by rfl

@[simp] theorem size_and {S : Type u} {V : Type v} (φ₁ φ₂ : EquationSystem S V) :
    (and φ₁ φ₂).size = φ₁.size + φ₂.size + 1 := by rfl

end EquationSystem

/-! ### `Primcodable` and `Primrec` Infrastructure via `TauCeti.ModelTheory.Encoding.Term` -/

section PrimcodableInfra

/-- First-order language with constants in `S` (arity 0) and two binary operations
(`false = add`, `true = mul`, arity 2) for encoding `SemiringTerm S V` via
`TauCeti.ModelTheory.Encoding.Term`. -/
private def semiringLang (S : Type u) : FirstOrder.Language.{u, 0} where
  Functions
    | 0 => S
    | 2 => ULift Bool
    | _ => PEmpty
  Relations _ := PEmpty

private def sigmaSemiringLangEquiv (S : Type u) :
    (Σ n, (semiringLang S).Functions n) ≃ S ⊕ Bool where
  toFun
    | ⟨0, s⟩ => Sum.inl s
    | ⟨2, b⟩ => Sum.inr b.down
    | ⟨1, e⟩ => nomatch e
    | ⟨_ + 3, e⟩ => nomatch e
  invFun
    | Sum.inl s => ⟨0, s⟩
    | Sum.inr b => ⟨2, ULift.up b⟩
  left_inv x := by
    rcases x with ⟨n, f⟩
    match n with
    | 0 => rfl
    | 2 => cases f; rfl
    | 1 => nomatch f
    | _ + 3 => nomatch f
  right_inv x := by cases x <;> rfl

private local instance instPrimcodableSigmaSemiringLang (S : Type u) [Primcodable S] :
    Primcodable (Σ n, (semiringLang S).Functions n) :=
  Primcodable.ofEquiv (S ⊕ Bool) (sigmaSemiringLangEquiv S)

private local instance instPrimrecAritySemiringLang (S : Type u) [Primcodable S] :
    (semiringLang S).PrimrecFunctionArity where
  primrec_fst := by
    have h : Primrec (β := ℕ) fun x : S ⊕ Bool ↦ Sum.casesOn x (fun _ ↦ 0) (fun _ ↦ 2) :=
      Primrec.sumCasesOn Primrec.id (Primrec.to₂ (Primrec.const 0)) (Primrec.to₂ (Primrec.const 2))
    refine (h.comp (Primrec.of_equiv (e := sigmaSemiringLangEquiv S))).of_eq fun x ↦ ?_
    rcases x with ⟨n, f⟩
    match n with
    | 0 => rfl
    | 2 => rfl
    | 1 => nomatch f
    | _ + 3 => nomatch f

private def semiringTermToFOL {S : Type u} {V : Type v} :
    SemiringTerm S V → (semiringLang S).Term V
  | .const s => FirstOrder.Language.Term.func (l := 0) s Fin.elim0
  | .var x => FirstOrder.Language.Term.var x
  | .add t₁ t₂ =>
    FirstOrder.Language.Term.func (l := 2) (ULift.up false)
      ![semiringTermToFOL t₁, semiringTermToFOL t₂]
  | .mul t₁ t₂ =>
    FirstOrder.Language.Term.func (l := 2) (ULift.up true)
      ![semiringTermToFOL t₁, semiringTermToFOL t₂]

private def semiringTermOfFOL {S : Type u} {V : Type v} :
    (semiringLang S).Term V → SemiringTerm S V
  | .var x => .var x
  | .func (l := 0) s _ => .const s
  | .func (l := 2) ⟨false⟩ ts => .add (semiringTermOfFOL (ts 0)) (semiringTermOfFOL (ts 1))
  | .func (l := 2) ⟨true⟩ ts => .mul (semiringTermOfFOL (ts 0)) (semiringTermOfFOL (ts 1))
  | .func (l := 1) e _ => nomatch e
  | .func (l := _ + 3) e _ => nomatch e

private def semiringTermFOLEquiv (S : Type u) (V : Type v) :
    SemiringTerm S V ≃ (semiringLang S).Term V where
  toFun := semiringTermToFOL
  invFun := semiringTermOfFOL
  left_inv t := by
    induction t with
    | const s => rfl
    | var x => rfl
    | add t₁ t₂ ih₁ ih₂ => simp [semiringTermToFOL, semiringTermOfFOL, ih₁, ih₂]
    | mul t₁ t₂ ih₁ ih₂ => simp [semiringTermToFOL, semiringTermOfFOL, ih₁, ih₂]
  right_inv t := by
    induction t with
    | var x => rfl
    | func f ts ih =>
      rename_i l
      match l, f with
      | 0, s =>
        simp only [semiringTermOfFOL, semiringTermToFOL]
        congr 1; funext i; exact Fin.elim0 i
      | 1, e => nomatch e
      | _ + 3, e => nomatch e
      | 2, ⟨false⟩ =>
        simp only [semiringTermOfFOL, semiringTermToFOL]
        congr 1; funext i; fin_cases i
        · exact ih 0
        · exact ih 1
      | 2, ⟨true⟩ =>
        simp only [semiringTermOfFOL, semiringTermToFOL]
        congr 1; funext i; fin_cases i
        · exact ih 0
        · exact ih 1

/-- Canonical `Primcodable` instance on `SemiringTerm S V` via
`TauCeti.ModelTheory.Encoding.Term`. -/
@[instance_reducible]
def instPrimcodableSemiringTerm {S : Type u} {V : Type v}
    [Primcodable S] [Primcodable V] : Primcodable (SemiringTerm S V) :=
  Primcodable.ofEquiv ((semiringLang S).Term V) (semiringTermFOLEquiv S V)

/-- Structural recursion principle proving `Primrec₂` for functions defined by recursion on
`SemiringTerm S V`. -/
theorem SemiringTerm.primrec₂_rec {S : Type u} {V : Type v} {γ σ : Type*}
    [Primcodable S] [Primcodable V] [Primcodable γ] [Primcodable σ] [Inhabited σ]
    {f : γ → SemiringTerm S V → σ}
    {fc : γ → S → σ} {fv : γ → V → σ} {fa : γ → σ × σ → σ} {fm : γ → σ × σ → σ}
    (hfc : Primrec₂ fc) (hfv : Primrec₂ fv) (hfa : Primrec₂ fa) (hfm : Primrec₂ fm)
    (hc : ∀ c s, f c (.const s) = fc c s)
    (hv : ∀ c x, f c (.var x) = fv c x)
    (ha : ∀ c t₁ t₂, f c (.add t₁ t₂) = fa c (f c t₁, f c t₂))
    (hm : ∀ c t₁ t₂, f c (.mul t₁ t₂) = fm c (f c t₁, f c t₂)) :
    @Primrec₂ γ (SemiringTerm S V) σ _ instPrimcodableSemiringTerm _ f := by
  let _ : Primcodable (SemiringTerm S V) := instPrimcodableSemiringTerm
  let step : γ → (Σ i, (semiringLang S).Functions i) × List σ → σ := fun c p ↦
    match sigmaSemiringLangEquiv S p.1 with
    | Sum.inl s => fc c s
    | Sum.inr b =>
      let v₀ := (p.2[0]?).getD default
      let v₁ := (p.2[1]?).getD default
      if b then fm c (v₀, v₁) else fa c (v₀, v₁)
  have hv0 : Primrec (fun l : List σ ↦ (l[0]?).getD default) :=
    Primrec.option_getD_default.comp
      (Primrec₂.comp Primrec.list_getElem? Primrec.id (Primrec.const 0))
  have hv1 : Primrec (fun l : List σ ↦ (l[1]?).getD default) :=
    Primrec.option_getD_default.comp
      (Primrec₂.comp Primrec.list_getElem? Primrec.id (Primrec.const 1))
  have hstep_inr : Primrec fun q : (γ × ((Σ i, (semiringLang S).Functions i) × List σ)) × Bool ↦
      if q.2 = true then fm q.1.1 ((q.1.2.2[0]?).getD default, (q.1.2.2[1]?).getD default)
      else fa q.1.1 ((q.1.2.2[0]?).getD default, (q.1.2.2[1]?).getD default) := by
    have hp : Primrec fun q : (γ × ((Σ i, (semiringLang S).Functions i) × List σ)) × Bool ↦
        ((q.1.2.2[0]?).getD default, (q.1.2.2[1]?).getD default) :=
      Primrec.pair
        (hv0.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (hv1.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (hfm.comp (Primrec.fst.comp Primrec.fst) hp)
      (hfa.comp (Primrec.fst.comp Primrec.fst) hp)
  have hstep : Primrec₂ step := by
    have heq : Primrec fun q : γ × ((Σ i, (semiringLang S).Functions i) × List σ) ↦
        sigmaSemiringLangEquiv S q.2.1 :=
      (Primrec.of_equiv (e := sigmaSemiringLangEquiv S)).comp (Primrec.fst.comp Primrec.snd)
    have hcases : Primrec (β := σ) fun q : γ × ((Σ i, (semiringLang S).Functions i) × List σ) ↦
        Sum.casesOn (sigmaSemiringLangEquiv S q.2.1)
          (fun s ↦ fc q.1 s)
          (fun b ↦
            if b = true then fm q.1 ((q.2.2[0]?).getD default, (q.2.2[1]?).getD default)
            else fa q.1 ((q.2.2[0]?).getD default, (q.2.2[1]?).getD default)) :=
      Primrec.sumCasesOn heq
        (Primrec.to₂ <| hfc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        hstep_inr.to₂
    refine hcases.of_eq fun ⟨c, ⟨sym, l⟩⟩ ↦ ?_
    dsimp only [step]
    cases h : sigmaSemiringLangEquiv S sym with
    | inl s => rfl
    | inr b => cases b <;> rfl
  have hfol : Primrec₂ (fun c (t : (semiringLang S).Term V) ↦ f c (semiringTermOfFOL t)) := by
    refine FirstOrder.Language.Term.primrec₂_of_rec hfv hstep (fun c x ↦ hv c x) ?_
    intro c l F ts
    match l, F with
    | 0, s => exact hc c s
    | 1, e => nomatch e
    | _ + 3, e => nomatch e
    | 2, ⟨false⟩ =>
      simp [semiringTermOfFOL, ha, step, sigmaSemiringLangEquiv]
    | 2, ⟨true⟩ =>
      simp [semiringTermOfFOL, hm, step, sigmaSemiringLangEquiv]
  have hcomp : Primrec fun p : γ × SemiringTerm S V ↦
      f p.1 (semiringTermOfFOL (semiringTermToFOL p.2)) :=
    hfol.comp Primrec.fst ((Primrec.of_equiv (e := semiringTermFOLEquiv S V)).comp Primrec.snd)
  exact hcomp.of_eq fun ⟨c, t⟩ ↦ congrArg (f c) ((semiringTermFOLEquiv S V).left_inv t)

/-- Binary-tree first-order language (`Functions 0 := A`, `Functions 2 := PUnit`) for encoding
`EquationSystem S V`. -/
private def andLang (A : Type u) : FirstOrder.Language.{u, 0} where
  Functions
    | 0 => A
    | 2 => PUnit.{u + 1}
    | _ => PEmpty.{u + 1}
  Relations _ := PEmpty

private def sigmaAndLangEquiv (A : Type u) :
    (Σ n, (andLang A).Functions n) ≃ A ⊕ Unit where
  toFun
    | ⟨0, a⟩ => Sum.inl a
    | ⟨2, PUnit.unit⟩ => Sum.inr ()
    | ⟨1, e⟩ => nomatch e
    | ⟨_ + 3, e⟩ => nomatch e
  invFun
    | Sum.inl a => ⟨0, a⟩
    | Sum.inr () => ⟨2, PUnit.unit⟩
  left_inv x := by
    rcases x with ⟨n, f⟩
    match n with
    | 0 => rfl
    | 2 => cases f; rfl
    | 1 => nomatch f
    | _ + 3 => nomatch f
  right_inv x := by
    rcases x with a | u
    · rfl
    · cases u; rfl

private local instance instPrimcodableSigmaAndLang (A : Type u) [Primcodable A] :
    Primcodable (Σ n, (andLang A).Functions n) :=
  Primcodable.ofEquiv (A ⊕ Unit) (sigmaAndLangEquiv A)

private local instance instPrimrecArityAndLang (A : Type u) [Primcodable A] :
    (andLang A).PrimrecFunctionArity where
  primrec_fst := by
    have h : Primrec (β := ℕ) fun x : A ⊕ Unit ↦ Sum.casesOn x (fun _ ↦ 0) (fun _ ↦ 2) :=
      Primrec.sumCasesOn Primrec.id (Primrec.to₂ (Primrec.const 0)) (Primrec.to₂ (Primrec.const 2))
    refine (h.comp (Primrec.of_equiv (e := sigmaAndLangEquiv A))).of_eq fun x ↦ ?_
    rcases x with ⟨n, f⟩
    match n with
    | 0 => rfl
    | 2 => rfl
    | 1 => nomatch f
    | _ + 3 => nomatch f

private def eqSysToFOL {S : Type u} {V : Type v} :
    EquationSystem S V → (andLang (SemiringTerm S V × SemiringTerm S V)).Term Empty
  | .eq l r => FirstOrder.Language.Term.func (l := 0) (l, r) Fin.elim0
  | .and φ₁ φ₂ =>
    FirstOrder.Language.Term.func (l := 2) PUnit.unit ![eqSysToFOL φ₁, eqSysToFOL φ₂]

private def eqSysOfFOL {S : Type u} {V : Type v} :
    (andLang (SemiringTerm S V × SemiringTerm S V)).Term Empty → EquationSystem S V
  | .var e => nomatch e
  | .func (l := 0) p _ => .eq p.1 p.2
  | .func (l := 2) PUnit.unit ts => .and (eqSysOfFOL (ts 0)) (eqSysOfFOL (ts 1))
  | .func (l := 1) e _ => nomatch e
  | .func (l := _ + 3) e _ => nomatch e

private def eqSysFOLEquiv (S : Type u) (V : Type v) :
    EquationSystem S V ≃ (andLang (SemiringTerm S V × SemiringTerm S V)).Term Empty where
  toFun := eqSysToFOL
  invFun := eqSysOfFOL
  left_inv φ := by
    induction φ with
    | eq l r => rfl
    | and φ₁ φ₂ ih₁ ih₂ => simp [eqSysToFOL, eqSysOfFOL, ih₁, ih₂]
  right_inv t := by
    induction t with
    | var e => nomatch e
    | func f ts ih =>
      rename_i l
      match l, f with
      | 0, p =>
        simp only [eqSysOfFOL, eqSysToFOL]
        congr 1; funext i; exact Fin.elim0 i
      | 1, e => nomatch e
      | _ + 3, e => nomatch e
      | 2, PUnit.unit =>
        simp only [eqSysOfFOL, eqSysToFOL]
        congr 1; funext i; fin_cases i
        · exact ih 0
        · exact ih 1

/-- Canonical `Primcodable` instance on `EquationSystem S V` via
`TauCeti.ModelTheory.Encoding.Term`. -/
@[instance_reducible]
def instPrimcodableEquationSystem {S : Type u} {V : Type v}
    [Primcodable S] [Primcodable V] : Primcodable (EquationSystem S V) :=
  let _ : Primcodable (SemiringTerm S V) := instPrimcodableSemiringTerm
  Primcodable.ofEquiv ((andLang (SemiringTerm S V × SemiringTerm S V)).Term Empty)
    (eqSysFOLEquiv S V)

/-- Structural recursion principle proving `Primrec₂` for functions defined by recursion on
`EquationSystem S V`. -/
theorem EquationSystem.primrec₂_rec {S : Type u} {V : Type v} {γ σ : Type*}
    [Primcodable S] [Primcodable V] [Primcodable γ] [Primcodable σ] [Inhabited σ]
    {f : γ → EquationSystem S V → σ}
    {feq : γ → SemiringTerm S V × SemiringTerm S V → σ} {fand : γ → σ × σ → σ}
    (hfeq : @Primrec₂ γ (SemiringTerm S V × SemiringTerm S V) σ _
      (@Primcodable.prod _ _ instPrimcodableSemiringTerm instPrimcodableSemiringTerm) _ feq)
    (hfand : Primrec₂ fand)
    (heq : ∀ c l r, f c (.eq l r) = feq c (l, r))
    (hand : ∀ c φ₁ φ₂, f c (.and φ₁ φ₂) = fand c (f c φ₁, f c φ₂)) :
    @Primrec₂ γ (EquationSystem S V) σ _ instPrimcodableEquationSystem _ f := by
  let _ : Primcodable (SemiringTerm S V) := instPrimcodableSemiringTerm
  let _ : Primcodable (EquationSystem S V) := instPrimcodableEquationSystem
  let A := SemiringTerm S V × SemiringTerm S V
  let step : γ → (Σ i, (andLang A).Functions i) × List σ → σ := fun c p ↦
    match sigmaAndLangEquiv A p.1 with
    | Sum.inl eqp => feq c eqp
    | Sum.inr _ => fand c ((p.2[0]?).getD default, (p.2[1]?).getD default)
  have hv0 : Primrec (fun l : List σ ↦ (l[0]?).getD default) :=
    Primrec.option_getD_default.comp
      (Primrec₂.comp Primrec.list_getElem? Primrec.id (Primrec.const 0))
  have hv1 : Primrec (fun l : List σ ↦ (l[1]?).getD default) :=
    Primrec.option_getD_default.comp
      (Primrec₂.comp Primrec.list_getElem? Primrec.id (Primrec.const 1))
  have hstep : Primrec₂ step := by
    have heq' : Primrec fun q : γ × ((Σ i, (andLang A).Functions i) × List σ) ↦
        sigmaAndLangEquiv A q.2.1 :=
      (Primrec.of_equiv (e := sigmaAndLangEquiv A)).comp (Primrec.fst.comp Primrec.snd)
    have hcases : Primrec (β := σ) fun q : γ × ((Σ i, (andLang A).Functions i) × List σ) ↦
        Sum.casesOn (sigmaAndLangEquiv A q.2.1)
          (fun eqp ↦ feq q.1 eqp)
          (fun _ ↦ fand q.1 ((q.2.2[0]?).getD default, (q.2.2[1]?).getD default)) :=
      Primrec.sumCasesOn heq'
        (Primrec.to₂ <| hfeq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.to₂ <| hfand.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (hv0.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (hv1.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
    refine hcases.of_eq fun ⟨c, ⟨sym, l⟩⟩ ↦ ?_
    dsimp only [step]
    cases sigmaAndLangEquiv A sym <;> rfl
  have hfol : Primrec₂ (fun c (t : (andLang A).Term Empty) ↦ f c (eqSysOfFOL t)) := by
    refine FirstOrder.Language.Term.primrec₂_of_rec
      (g := fun (_ : γ) (_ : Empty) ↦ (default : σ))
      (Primrec.to₂ (Primrec.const (default : σ)))
      hstep (fun _ e ↦ e.elim) ?_
    intro c l F ts
    match l, F with
    | 0, p => exact heq c p.1 p.2
    | 1, e => nomatch e
    | _ + 3, e => nomatch e
    | 2, PUnit.unit =>
      simp [eqSysOfFOL, hand, step, sigmaAndLangEquiv]
  have hcomp : Primrec fun p : γ × EquationSystem S V ↦
      f p.1 (eqSysOfFOL (eqSysToFOL p.2)) :=
    hfol.comp Primrec.fst ((Primrec.of_equiv (e := eqSysFOLEquiv S V)).comp Primrec.snd)
  exact hcomp.of_eq fun ⟨c, φ⟩ ↦ congrArg (f c) ((eqSysFOLEquiv S V).left_inv φ)

end PrimcodableInfra

/-! ### Decidable Semirings (`def:decidable`, lines 662–671) -/

/-- Interpret a finite association list `m : List (ℕ × S)` as a total assignment `ℕ → S`,
defaulting to `0` on unlisted variables. -/
def lookupModel {S : Type u} [Zero S] (m : List (ℕ × S)) (v : ℕ) : S :=
  ((m.find? fun p ↦ decide (p.1 = v)).map Prod.snd).getD 0

/-- **Definition (`def:decidable`, Decidable Semiring, lines 662–671)**:
A semiring `S` is decidable if (under a computable presentation `primcodable` making `⊕` and `⊙`
computable) there exists a computable function `sat : EquationSystem S ℕ → Option (List (ℕ × S))`
returning `none` (`false`) iff `Φ` has no solution, and otherwise returning a finite model
representing a satisfying assignment for `Φ`. -/
class DecidableSemiring (S : Type u) [Semiring S] where
  /-- Primitive-recursive coding of `S`. -/
  primcodable : Primcodable S
  /-- Semiring addition is computable. -/
  add_computable : @Computable₂ S S S primcodable primcodable primcodable (· + ·)
  /-- Semiring multiplication is computable. -/
  mul_computable : @Computable₂ S S S primcodable primcodable primcodable (· * ·)
  /-- Decision and model-finding procedure `SAT(Φ)`. -/
  sat : EquationSystem S ℕ → Option (List (ℕ × S))
  /-- `SAT` is genuinely computable (`Mathlib.Computability.Partrec.Computable`). -/
  sat_computable :
    @Computable (EquationSystem S ℕ) (Option (List (ℕ × S)))
      (@instPrimcodableEquationSystem S ℕ primcodable _)
      (@Primcodable.option _ (@Primcodable.list _ (@Primcodable.prod ℕ S _ primcodable)))
      sat
  /-- Completeness/unsatisfiability: `SAT(Φ) = false ↔ ¬ ∃ ρ, ρ ⊨ Φ`. -/
  sat_eq_none_iff : ∀ φ : EquationSystem S ℕ, sat φ = none ↔ ¬ φ.IsSatisfiable
  /-- Soundness: `SAT(Φ) = some m → lookupModel m ⊨ Φ`. -/
  sat_eq_some : ∀ (φ : EquationSystem S ℕ) (m : List (ℕ × S)),
    sat φ = some m → φ.Satisfies (lookupModel m)

/-! ### Master Small-Model Computability Theorem -/

/-- Enumerate all assignments mapping each variable in `vs` to a value in `dom`. -/
def allAssignments {S : Type u} (vs : List ℕ) (dom : List S) : List (List (ℕ × S)) :=
  vs.foldr (fun v acc ↦ dom.flatMap fun s ↦ acc.map fun m ↦ (v, s) :: m) [[]]

theorem exists_mem_allAssignments {S : Type u} [Zero S]
    (vs : List ℕ) (dom : List S) (ρ : ℕ → S) (hρ : ∀ v ∈ vs, ρ v ∈ dom) :
    ∃ m ∈ allAssignments vs dom, ∀ v ∈ vs, lookupModel m v = ρ v := by
  induction vs with
  | nil =>
    exact ⟨[], List.mem_singleton_self _, fun _ h ↦ nomatch h⟩
  | cons v vs ih =>
    obtain ⟨m', hm'mem, hm'eq⟩ := ih fun x hx ↦ hρ x (List.mem_cons_of_mem v hx)
    refine ⟨(v, ρ v) :: m', ?_, ?_⟩
    · simp only [allAssignments, List.foldr_cons, List.mem_flatMap, List.mem_map]
      exact ⟨ρ v, hρ v (List.mem_cons_self), m', hm'mem, rfl⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · simp [lookupModel]
      · by_cases hxv : v = x
        · subst hxv; simp [lookupModel]
        · have hfind : ((v, ρ v) :: m').find? (fun p ↦ decide (p.1 = x)) =
              m'.find? (fun p ↦ decide (p.1 = x)) := by
            simp [hxv]
          simpa [lookupModel, hfind] using hm'eq x hxs

/-- **Master Small-Model Computability Theorem**:
Any `[Semiring S]` with `[DecidableEq S]`, `[Primcodable S]`, primitive-recursive `(· + ·)` and
`(· * ·)`, and a primitive-recursive finite candidate domain `cand : EquationSystem S ℕ → List S`
capturing at least one solution whenever `φ` is satisfiable is a `DecidableSemiring`. -/
@[instance_reducible]
def decidableSemiringOfSmallModel {S : Type u} [Semiring S] [DecidableEq S]
    (pc : Primcodable S)
    (hadd : @Primrec₂ S S S pc pc pc (· + ·))
    (hmul : @Primrec₂ S S S pc pc pc (· * ·))
    (cand : EquationSystem S ℕ → List S)
    (hcand : @Primrec (EquationSystem S ℕ) (List S)
      (@instPrimcodableEquationSystem S ℕ pc _) (@Primcodable.list S pc) cand)
    (hsmall : ∀ φ : EquationSystem S ℕ, φ.IsSatisfiable →
      ∃ ρ : ℕ → S, φ.Satisfies ρ ∧ ∀ v ∈ φ.vars, ρ v ∈ cand φ) :
    DecidableSemiring S := by
  let _ : Primcodable S := pc
  let _ : Primcodable (SemiringTerm S ℕ) := instPrimcodableSemiringTerm
  let _ : Primcodable (EquationSystem S ℕ) := instPrimcodableEquationSystem
  have _ : Inhabited S := ⟨0⟩
  have hlookup : Primrec₂ (lookupModel : List (ℕ × S) → ℕ → S) := by
    have hfind : Primrec₂ fun (m : List (ℕ × S)) (v : ℕ) ↦
        m.find? (fun p ↦ decide (p.1 = v)) :=
      Primrec.list_find? Primrec.fst
        (Primrec.to₂ <| PrimrecPred.decide <|
          Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
    exact Primrec.to₂ <| Primrec.option_getD.comp
      ((Primrec.option_map₁ Primrec.snd).comp hfind)
      (Primrec.const 0)
  have hevalTerm : Primrec₂ fun (m : List (ℕ × S)) (t : SemiringTerm S ℕ) ↦
      t.eval (lookupModel m) :=
    SemiringTerm.primrec₂_rec
      (Primrec.to₂ Primrec.snd)
      hlookup
      (Primrec.to₂ <| hadd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.to₂ <| hmul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hevalSys : Primrec₂ fun (m : List (ℕ × S)) (φ : EquationSystem S ℕ) ↦
      φ.evalBool (lookupModel m) :=
    EquationSystem.primrec₂_rec
      (Primrec.to₂ <| PrimrecPred.decide <| Primrec.eq.comp
        (hevalTerm.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (hevalTerm.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
      (Primrec.to₂ <| Primrec.and.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have htermVars : Primrec (SemiringTerm.vars : SemiringTerm S ℕ → List ℕ) := by
    have h2 : Primrec₂ fun (_ : Unit) (t : SemiringTerm S ℕ) ↦ t.vars :=
      SemiringTerm.primrec₂_rec
        (Primrec.to₂ <| Primrec.const [])
        (Primrec.to₂ <| Primrec.list_cons.comp Primrec.snd (Primrec.const []))
        (Primrec.to₂ <| Primrec.list_append.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.to₂ <| Primrec.list_append.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    exact h2.comp (Primrec.const ()) Primrec.id
  have hsysVars : Primrec (EquationSystem.vars : EquationSystem S ℕ → List ℕ) := by
    have h2 : Primrec₂ fun (_ : Unit) (φ : EquationSystem S ℕ) ↦ φ.vars :=
      EquationSystem.primrec₂_rec
        (Primrec.to₂ <| Primrec.list_append.comp
          (htermVars.comp (Primrec.fst.comp Primrec.snd))
          (htermVars.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.to₂ <| Primrec.list_append.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    exact h2.comp (Primrec.const ()) Primrec.id
  have hall : Primrec₂ (allAssignments : List ℕ → List S → List (List (ℕ × S))) := by
    have hstep : Primrec₂ fun (p : List ℕ × List S) (q : ℕ × List (List (ℕ × S))) ↦
        p.2.flatMap fun s ↦ q.2.map fun m ↦ (q.1, s) :: m := by
      have hinner : Primrec₂ fun (r : (List ℕ × List S) × (ℕ × List (List (ℕ × S)))) (s : S) ↦
          r.2.2.map fun m ↦ (r.2.1, s) :: m :=
        Primrec.to₂ <| Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.to₂ <| Primrec.list_cons.comp
            (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp Primrec.fst))
            Primrec.snd)
      exact Primrec.to₂ <| Primrec.list_flatMap (Primrec.snd.comp Primrec.fst) hinner
    exact Primrec.to₂ <| Primrec.list_foldr Primrec.fst (Primrec.const [[]]) hstep
  let satFn : EquationSystem S ℕ → Option (List (ℕ × S)) := fun φ ↦
    (allAssignments φ.vars (cand φ)).find? fun m ↦ φ.evalBool (lookupModel m)
  have hsat_prim : Primrec satFn :=
    Primrec.list_find? (hall.comp hsysVars hcand)
      (Primrec.to₂ <| hevalSys.comp Primrec.snd Primrec.fst)
  refine
    { primcodable := pc
      add_computable := hadd.to_comp
      mul_computable := hmul.to_comp
      sat := satFn
      sat_computable := hsat_prim.to_comp
      sat_eq_none_iff := ?_
      sat_eq_some := ?_ }
  · intro φ
    constructor
    · intro hnone hsat
      obtain ⟨ρ, hρsat, hρcand⟩ := hsmall φ hsat
      obtain ⟨m, hmmem, hmeq⟩ := exists_mem_allAssignments φ.vars (cand φ) ρ hρcand
      have hmsat : φ.Satisfies (lookupModel m) :=
        (φ.satisfies_congr hmeq).mpr hρsat
      have hmbool : φ.evalBool (lookupModel m) = true :=
        (φ.evalBool_eq_true_iff _).mpr hmsat
      have hfalse := List.find?_eq_none.mp hnone m hmmem
      exact hfalse hmbool
    · intro hnsat
      refine List.find?_eq_none.mpr fun m _ hmbool ↦ ?_
      exact hnsat ⟨lookupModel m, (φ.evalBool_eq_true_iff _).mp hmbool⟩
  · intro φ m hsome
    exact (φ.evalBool_eq_true_iff _).mp
      (List.find?_some (p := fun m ↦ φ.evalBool (lookupModel m)) hsome)

/-- Every finite semiring (`[Fintype S] [DecidableEq S]`) is a `DecidableSemiring` (Section 4,
line 673). -/
@[instance_reducible]
noncomputable def decidableSemiringOfFinite (S : Type u) [Semiring S] [Fintype S] [DecidableEq S] :
    DecidableSemiring S := by
  classical
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let pc : Primcodable S := Primcodable.ofEquiv (Fin (Fintype.card S)) e
  let _ : Primcodable S := pc
  let _ : Primcodable (EquationSystem S ℕ) := instPrimcodableEquationSystem
  let enumList : List S := List.ofFn e.symm
  refine decidableSemiringOfSmallModel pc (Primrec.dom_finite _) (Primrec.dom_finite _)
    (fun _ ↦ enumList) (Primrec.const enumList) ?_
  intro φ ⟨ρ, hρ⟩
  refine ⟨ρ, hρ, fun v _ ↦ ?_⟩
  rw [List.mem_ofFn]
  exact ⟨e (ρ v), e.symm_apply_apply (ρ v)⟩

/-! ### Section 4.1: Naive Baseline Encoding (`sec:getaut:naive`, lines 682–696) -/

/-- Variable space for the naive equation system `Φ_naive(n, O)` (Section 4.1, lines 686–694). -/
inductive NaiveVar (α : Type v) (n : ℕ) where
  /-- Initial weight variable `ι_i`. -/
  | init (i : Fin n)
  /-- Transition weight variable `δ^a_{i, j}`. -/
  | trans (a : α) (i j : Fin n)
  /-- Final weight variable `λ_i`. -/
  | final (i : Fin n)
  deriving DecidableEq, Repr

/-- Symbolic row-vector term `ι × δ^{a₁} × ... × δ^{a_k}` evaluated at column `j`
(Section 4.1, lines 689–694). -/
def naiveRunTerm {S : Type u} {α : Type v} [Zero S] {n : ℕ} :
    (Fin n → SemiringTerm S (NaiveVar α n)) → List α → Fin n → SemiringTerm S (NaiveVar α n)
  | v, [], j => v j
  | v, a :: w, j =>
    naiveRunTerm (fun k ↦ SemiringTerm.sumFin fun i ↦ SemiringTerm.mul (v i) (.var (.trans a i k)))
      w j

/-- Symbolic weight term `ι × δ^{a₁} × ... × δ^{a_k} × λ` for a word `w` in the naive encoding. -/
def naiveWordTerm {S : Type u} {α : Type v} [Zero S] (n : ℕ) (w : List α) :
    SemiringTerm S (NaiveVar α n) :=
  SemiringTerm.sumFin fun j : Fin n ↦
    SemiringTerm.mul (naiveRunTerm (fun i ↦ .var (.init i)) w j) (.var (.final j))

/-- Decode a variable assignment `ρ : NaiveVar α n → S` into an `n`-state WFA. -/
def decodeNaive {S : Type u} {α : Type v} {n : ℕ} (ρ : NaiveVar α n → S) : WFA S α (Fin n) where
  init := Matrix.of fun _ i ↦ ρ (.init i)
  trans a := Matrix.of fun i j ↦ ρ (.trans a i j)
  final := Matrix.of fun i _ ↦ ρ (.final i)

/-- Encode an `n`-state WFA into a variable assignment `NaiveVar α n → S`. -/
def encodeNaive {S : Type u} {α : Type v} {n : ℕ} (A : WFA S α (Fin n)) : NaiveVar α n → S
  | .init i => A.init () i
  | .trans a i j => A.trans a i j
  | .final i => A.final i ()

private theorem eval_naiveRunTerm {S : Type u} {α : Type v} [Semiring S] {n : ℕ}
    (ρ : NaiveVar α n → S) (v : Fin n → SemiringTerm S (NaiveVar α n)) (w : List α) (j : Fin n) :
    (naiveRunTerm v w j).eval ρ =
      (decodeNaive ρ).runInit (Matrix.of fun _ i ↦ (v i).eval ρ) w () j := by
  induction w generalizing v with
  | nil => simp [naiveRunTerm]
  | cons a w ih =>
    rw [naiveRunTerm, ih, WFA.runInit_cons]
    congr 2
    ext u k
    simp [Matrix.mul_apply, decodeNaive, SemiringTerm.eval_sumFin]

theorem eval_naiveWordTerm {S : Type u} {α : Type v} [Semiring S] {n : ℕ}
    (ρ : NaiveVar α n → S) (w : List α) :
    (naiveWordTerm n w).eval ρ = (decodeNaive ρ).semantics w := by
  rw [naiveWordTerm, SemiringTerm.eval_sumFin, WFA.semantics_eq_runInit_mul_final,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SemiringTerm.eval_mul, eval_naiveRunTerm]
  rfl

/-- The naive finite equation system `Φ_naive(n, O)` for a nonempty list of observed words `O`
(Section 4.1, lines 689–694). -/
def naiveEqSys {S : Type u} {α : Type v} [Zero S]
    (out : List α → S) (n : ℕ) (O : List (List α)) (hO : O ≠ []) :
    EquationSystem S (NaiveVar α n) :=
  EquationSystem.ofNonemptyList (O.map fun w ↦ (.const (out w), naiveWordTerm n w))
    (by simp [hO])

/-- Exact satisfaction characterization of `naiveEqSys` (Section 4.1, line 696). -/
theorem naiveEqSys_satisfies_iff {S : Type u} {α : Type v} [Semiring S]
    (out : List α → S) (n : ℕ) (O : List (List α)) (hO : O ≠ []) (ρ : NaiveVar α n → S) :
    (naiveEqSys out n O hO).Satisfies ρ ↔
      ∀ w ∈ O, (decodeNaive ρ).semantics w = out w := by
  rw [naiveEqSys, EquationSystem.satisfies_ofNonemptyList]
  constructor
  · intro h w hw
    have hp := h (.const (out w), naiveWordTerm n w) (List.mem_map.mpr ⟨w, hw, rfl⟩)
    simpa [eval_naiveWordTerm] using hp.symm
  · intro h p hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    simpa [eval_naiveWordTerm] using (h w hw).symm

/-- Exact satisfiability characterization of `naiveEqSys`: satisfiable iff an `n`-state
`O`-correct WFA exists. -/
theorem naiveEqSys_isSatisfiable_iff {S : Type u} {α : Type v} [Semiring S]
    {L : List α → S} {out : List α → S} (hout : ∀ w, out w = L w)
    (n : ℕ) (O : List (List α)) (hO : O ≠ []) :
    (naiveEqSys out n O hO).IsSatisfiable ↔
      ∃ A : WFA S α (Fin n), IsOCorrect L { w | w ∈ O } A := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨decodeNaive ρ, isOCorrect_iff.mpr fun w hw ↦ ?_⟩
    rw [← hout w]
    exact (naiveEqSys_satisfies_iff out n O hO ρ).mp hρ w hw
  · rintro ⟨A, hA⟩
    refine ⟨encodeNaive A, (naiveEqSys_satisfies_iff out n O hO (encodeNaive A)).mpr fun w hw ↦ ?_⟩
    have hdec : decodeNaive (encodeNaive A) = A := by ext <;> rfl
    rw [hdec, hout w]
    exact hA.apply hw

private noncomputable def naiveVarEncode {α : Type v} [Finite α] (n : ℕ) :
    NaiveVar α n ↪ ℕ := by
  classical
  let hex := Finite.exists_equiv_fin α
  let m := hex.choose
  let eα : α ≃ Fin m := Classical.choice hex.choose_spec
  let e : NaiveVar α n ≃ Fin n ⊕ (Fin m × Fin n × Fin n) ⊕ Fin n :=
    { toFun
        | .init i => Sum.inl i
        | .trans a i j => Sum.inr (Sum.inl (eα a, i, j))
        | .final i => Sum.inr (Sum.inr i)
      invFun
        | Sum.inl i => .init i
        | Sum.inr (Sum.inl (k, i, j)) => .trans (eα.symm k) i j
        | Sum.inr (Sum.inr i) => .final i
      left_inv x := by cases x <;> simp
      right_inv x := by rcases x with i | (⟨k, i, j⟩ | i) <;> simp }
  exact ⟨fun v ↦ Encodable.encode (e v),
    fun _ _ h ↦ e.injective (Encodable.encode_injective h)⟩

/-- Naive baseline implementation of `getAutomaton` via a `DecidableSemiring` solver
(Section 4.1, lines 682–696). -/
noncomputable def getAutomatonNaive (S : Type u) (α : Type v)
    [Semiring S] [DecidableSemiring S] [Finite α] : GetAutomaton S α :=
  fun out O n ↦ by
    classical
    by_cases hO : O.Nonempty
    · let l : List (List α) := O.toList
      have hl : l ≠ [] := by
        intro hemp
        obtain ⟨w, hw⟩ := hO
        have hmem : w ∈ l := Finset.mem_toList.mpr hw
        rw [hemp] at hmem
        exact List.not_mem_nil hmem
      let enc := naiveVarEncode (α := α) n
      let φ : EquationSystem S ℕ := (naiveEqSys out n l hl).mapVars enc
      exact Part.some <|
        match DecidableSemiring.sat φ with
        | none => none
        | some m => some (decodeNaive (lookupModel m ∘ enc))
    · exact Part.some none

/-- **Theorem (`thm:getaut_for_decidable`, Proof 1 — Naive Encoding, lines 675–696)**:
`getAutomatonNaive` is sound and complete for every decidable semiring. -/
theorem getAutomatonNaive_sound {S : Type u} {α : Type v}
    [Semiring S] [DecidableSemiring S] [Finite α] (L : List α → S) :
    (getAutomatonNaive S α).IsSound L := by
  classical
  rw [GetAutomaton.isSound_iff]
  intro out hout O hO n _ r hr
  simp only [getAutomatonNaive, dite_eq_left hO, Part.mem_some_iff] at hr
  set l : List (List α) := O.toList
  have hl : l ≠ [] := by
    intro hemp; obtain ⟨w, hw⟩ := hO
    have hmem : w ∈ l := Finset.mem_toList.mpr hw
    rw [hemp] at hmem; exact List.not_mem_nil hmem
  set enc := naiveVarEncode (α := α) n
  set φ : EquationSystem S ℕ := (naiveEqSys out n l hl).mapVars enc
  have hset : { w | w ∈ l } = (O : Set (List α)) := by
    ext w; simp [l]
  cases hsat : DecidableSemiring.sat φ with
  | none =>
    rw [hsat] at hr; subst hr
    refine ⟨⟨fun _ ↦ ?_, fun _ ↦ rfl⟩, fun H hH ↦ by cases hH⟩
    have hunsat : ¬ φ.IsSatisfiable := (DecidableSemiring.sat_eq_none_iff φ).mp hsat
    rw [EquationSystem.isSatisfiable_mapVars_of_injective enc.injective,
      naiveEqSys_isSatisfiable_iff hout n l hl, hset] at hunsat
    exact hunsat
  | some m =>
    rw [hsat] at hr; subst hr
    have hmsat : (naiveEqSys out n l hl).Satisfies (lookupModel m ∘ enc) :=
      (EquationSystem.satisfies_mapVars enc (lookupModel m) _).mp
        (DecidableSemiring.sat_eq_some φ m hsat)
    have hcorr : IsOCorrect L (O : Set (List α)) (decodeNaive (lookupModel m ∘ enc)) := by
      refine isOCorrect_iff.mpr fun w hw ↦ ?_
      rw [← hout w]
      exact (naiveEqSys_satisfies_iff out n l hl _).mp hmsat w (Finset.mem_toList.mpr hw)
    refine ⟨⟨(fun h ↦ by cases h), fun hnot ↦ absurd ⟨_, hcorr⟩ hnot⟩, ?_⟩
    intro H hH; injection hH with hHA; subst hHA; exact hcorr

theorem getAutomatonNaive_complete {S : Type u} {α : Type v}
    [Semiring S] [DecidableSemiring S] [Finite α] (out : List α → S) :
    (getAutomatonNaive S α).IsComplete out := by
  rw [GetAutomaton.isComplete_iff]
  intro O hO n _
  simp [getAutomatonNaive, hO]

/-! ### Section 4.2: State-Language Encoding (`fig:eqsys`, lines 844–861) -/

/-- Variable space for the state-language equation system `Φ_SWAL(n, O)` (`fig:eqsys`, line 857). -/
inductive SwalVar (α : Type v) (n : ℕ) where
  /-- State-language generator variable `f_i^w` for `i : Fin n` and `w ∈ suffixes(O)`. -/
  | gen (i : Fin n) (w : List α)
  /-- Transition weight variable `δ^a_{i, j}`. -/
  | trans (a : α) (i j : Fin n)
  /-- Initial weight variable `ι_i`. -/
  | init (i : Fin n)
  deriving DecidableEq, Repr

/-- Stabilization equations `∧_{i=1}^n ∧_{a w ∈ suffixes(O)} f_i^{a w} = ∑_j δ^a_{i, j} ⊙ f_j^w`
(`fig:eqsys`, line 849). -/
def swalStabEqs {S : Type u} {α : Type v} [Zero S]
    (n : ℕ) (sufs : List (List α)) :
    List (SemiringTerm S (SwalVar α n) × SemiringTerm S (SwalVar α n)) :=
  (List.finRange n).flatMap fun i ↦
    sufs.filterMap fun u ↦
      match u with
      | [] => none
      | a :: w =>
        some (.var (.gen i (a :: w)),
          SemiringTerm.sumFin fun j : Fin n ↦
            SemiringTerm.mul (.var (.trans a i j)) (.var (.gen j w)))

/-- Spanning equations `∧_{w ∈ O} out(w) = ∑_i ι_i ⊙ f_i^w` (`fig:eqsys`, line 855). -/
def swalSpanEqs {S : Type u} {α : Type v} [Zero S]
    (out : List α → S) (n : ℕ) (O : List (List α)) :
    List (SemiringTerm S (SwalVar α n) × SemiringTerm S (SwalVar α n)) :=
  O.map fun w ↦
    (.const (out w),
     SemiringTerm.sumFin fun i : Fin n ↦
       SemiringTerm.mul (.var (.init i)) (.var (.gen i w)))

private theorem swalSpanEqs_ne_nil {S : Type u} {α : Type v} [Zero S]
    (out : List α → S) (n : ℕ) {O : List (List α)} (hO : O ≠ []) :
    swalSpanEqs out n O ≠ [] := by
  simp [swalSpanEqs, hO]

/-- **Figure `fig:eqsys` (lines 844–859)**: the optimized state-language equation system
`Φ(n, O)` characterizing the existence of `n`-dimensional `O`-witnesses (and hence `n`-state
`O`-correct WFAs). -/
def swalEqSys {S : Type u} {α : Type v} [Zero S] [DecidableEq α]
    (out : List α → S) (n : ℕ) (O : List (List α)) (hO : O ≠ []) :
    EquationSystem S (SwalVar α n) :=
  let sufs : List (List α) := (O.flatMap List.tails).dedup
  EquationSystem.prependList (swalStabEqs n sufs)
    (EquationSystem.ofNonemptyList (swalSpanEqs out n O) (swalSpanEqs_ne_nil out n hO))

/-- Decode a satisfying assignment of `swalEqSys` into an `n`-dimensional `O`-witness. -/
def decodeSwalWitness {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} {out : List α → S} (hout : ∀ w, out w = L w)
    (n : ℕ) (O : List (List α)) (hO : O ≠ []) (ρ : SwalVar α n → S)
    (hρ : (swalEqSys out n O hO).Satisfies ρ) :
    OWitness L { w | w ∈ O } n where
  gen i w := ρ (.gen i w.1)
  init := Matrix.of fun _ i ↦ ρ (.init i)
  trans a := Matrix.of fun i j ↦ ρ (.trans a i j)
  stabilizes := by
    intro i a w haw
    rw [swalEqSys, EquationSystem.satisfies_prependList] at hρ
    obtain ⟨u, hu, hsuf⟩ := mem_suffixesSet_iff.mp haw
    have hmem_sufs : a :: w ∈ (O.flatMap List.tails).dedup := by
      rw [List.mem_dedup, List.mem_flatMap]
      exact ⟨u, hu, by simpa [List.mem_tails] using hsuf⟩
    have hmem_eq : (.var (.gen i (a :: w)),
        SemiringTerm.sumFin fun j : Fin n ↦
          SemiringTerm.mul (.var (.trans a i j)) (.var (.gen j w))) ∈
        swalStabEqs (S := S) n (O.flatMap List.tails).dedup := by
      simp only [swalStabEqs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
      exact ⟨i, a :: w, hmem_sufs, rfl⟩
    have heq := hρ.1 _ hmem_eq
    simpa [SemiringTerm.eval_sumFin] using heq
  spans := by
    intro w hw
    rw [swalEqSys, EquationSystem.satisfies_prependList,
      EquationSystem.satisfies_ofNonemptyList] at hρ
    have hmem_eq : (.const (out w),
        SemiringTerm.sumFin fun i : Fin n ↦
          SemiringTerm.mul (.var (.init i)) (.var (.gen i w))) ∈ swalSpanEqs out n O :=
      List.mem_map.mpr ⟨w, hw, rfl⟩
    have heq := hρ.2 _ hmem_eq
    rw [← hout w]
    simpa [SemiringTerm.eval_sumFin] using heq

/-- Encode an `n`-dimensional `O`-witness as a variable assignment `SwalVar α n → S`. -/
noncomputable def encodeSwalWitness {S : Type u} {α : Type v} [Semiring S]
    {L : List α → S} {O : Set (List α)} {n : ℕ} (W : OWitness L O n) : SwalVar α n → S := by
  classical
  exact fun
    | .gen i w => if h : w ∈ suffixesSet O then W.gen i ⟨w, h⟩ else 0
    | .trans a i j => W.trans a i j
    | .init i => W.init () i

/-- Every `n`-dimensional `O`-witness yields a satisfying assignment to `swalEqSys`
(Section 4.2, line 861). -/
theorem encodeSwalWitness_satisfies {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} {out : List α → S} (hout : ∀ w, out w = L w)
    {n : ℕ} {O : List (List α)} (hO : O ≠ []) (W : OWitness L { w | w ∈ O } n) :
    (swalEqSys out n O hO).Satisfies (encodeSwalWitness W) := by
  classical
  rw [swalEqSys, EquationSystem.satisfies_prependList, EquationSystem.satisfies_ofNonemptyList]
  constructor
  · intro p hp
    simp only [swalStabEqs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hp
    obtain ⟨i, u, hu, hmatch⟩ := hp
    cases u with
    | nil => simp at hmatch
    | cons a w =>
      simp only [Option.some.injEq] at hmatch
      subst hmatch
      rw [List.mem_dedup, List.mem_flatMap] at hu
      obtain ⟨v, hv, hsuf⟩ := hu
      have haw : a :: w ∈ suffixesSet { w | w ∈ O } :=
        mem_suffixesSet_iff.mpr ⟨v, hv, by simpa [List.mem_tails] using hsuf⟩
      have hw : w ∈ suffixesSet { w | w ∈ O } := tail_mem_suffixesSet haw
      simp only [SemiringTerm.eval_var, SemiringTerm.eval_sumFin, SemiringTerm.eval_mul,
        encodeSwalWitness, dite_eq_left haw, dite_eq_left hw]
      exact W.stabilizes i a w haw
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    have hwsuf : w ∈ suffixesSet { w | w ∈ O } := subset_suffixesSet _ hw
    simp only [SemiringTerm.eval_const, SemiringTerm.eval_sumFin, SemiringTerm.eval_mul,
      SemiringTerm.eval_var, encodeSwalWitness, dite_eq_left hwsuf, hout w]
    exact W.spans w hw

/-- **Section 4.2 (line 861)**: `swalEqSys` is satisfiable iff there exists an `n`-dimensional
`O`-witness (and hence iff there exists an `n`-state `O`-correct WFA). -/
theorem swalEqSys_isSatisfiable_iff {S : Type u} {α : Type v} [Semiring S] [DecidableEq α]
    {L : List α → S} {out : List α → S} (hout : ∀ w, out w = L w)
    (n : ℕ) (O : List (List α)) (hO : O ≠ []) :
    (swalEqSys out n O hO).IsSatisfiable ↔
      Nonempty (OWitness L { w | w ∈ O } n) :=
  ⟨fun ⟨ρ, hρ⟩ ↦ ⟨decodeSwalWitness hout n O hO ρ hρ⟩,
   fun ⟨W⟩ ↦ ⟨encodeSwalWitness W, encodeSwalWitness_satisfies hout hO W⟩⟩

private noncomputable def swalVarEncode {α : Type v} [Finite α] (n : ℕ) :
    SwalVar α n ↪ ℕ := by
  classical
  let hex := Finite.exists_equiv_fin α
  let m := hex.choose
  let eα : α ≃ Fin m := Classical.choice hex.choose_spec
  let e : SwalVar α n ≃ (Fin n × List (Fin m)) ⊕ (Fin m × Fin n × Fin n) ⊕ Fin n :=
    { toFun
        | .gen i w => Sum.inl (i, w.map eα)
        | .trans a i j => Sum.inr (Sum.inl (eα a, i, j))
        | .init i => Sum.inr (Sum.inr i)
      invFun
        | Sum.inl (i, w) => .gen i (w.map eα.symm)
        | Sum.inr (Sum.inl (k, i, j)) => .trans (eα.symm k) i j
        | Sum.inr (Sum.inr i) => .init i
      left_inv x := by
        cases x with
        | gen i w => simp [List.map_map]
        | trans a i j => simp
        | init i => simp
      right_inv x := by
        rcases x with ⟨i, w⟩ | (⟨k, i, j⟩ | i)
        · simp [List.map_map]
        · simp
        · simp }
  exact ⟨fun v ↦ Encodable.encode (e v),
    fun _ _ h ↦ e.injective (Encodable.encode_injective h)⟩

/-- Decode a variable assignment `ρ : SwalVar α n → S` directly into the `n`-state WFA
`𝒜_𝒲 = ⟨Fin n, ι, δ, λ⟩` with `λ(i) = ρ(f_i^ε)` (Section 4.2, line 861). -/
def decodeSwalWFA {S : Type u} {α : Type v} {n : ℕ} (ρ : SwalVar α n → S) : WFA S α (Fin n) where
  init := Matrix.of fun _ i ↦ ρ (.init i)
  trans a := Matrix.of fun i j ↦ ρ (.trans a i j)
  final := Matrix.of fun i _ ↦ ρ (.gen i [])

/-- Optimized state-language implementation (`SWAL`) of `getAutomaton` via a `DecidableSemiring`
solver (Section 4.2 & Figure `fig:eqsys`, lines 844–861). -/
noncomputable def getAutomatonSWAL (S : Type u) (α : Type v)
    [Semiring S] [DecidableSemiring S] [Finite α] [DecidableEq α] : GetAutomaton S α :=
  fun out O n ↦ by
    classical
    by_cases hO : O.Nonempty
    · let l : List (List α) := O.toList
      have hl : l ≠ [] := by
        intro hemp; obtain ⟨w, hw⟩ := hO
        have hmem : w ∈ l := Finset.mem_toList.mpr hw
        rw [hemp] at hmem; exact List.not_mem_nil hmem
      let enc := swalVarEncode (α := α) n
      let φ : EquationSystem S ℕ := (swalEqSys out n l hl).mapVars enc
      exact Part.some <|
        match DecidableSemiring.sat φ with
        | none => none
        | some m => some (decodeSwalWFA (lookupModel m ∘ enc))
    · exact Part.some none

/-- **Theorem (`thm:getaut_for_decidable`, Proof 2 — Optimized State-Language Encoding `SWAL`,
lines 675–678 & 844–861)**: `getAutomatonSWAL` is sound and complete for every decidable
semiring. -/
theorem getAutomatonSWAL_sound {S : Type u} {α : Type v}
    [Semiring S] [DecidableSemiring S] [Finite α] [DecidableEq α] (L : List α → S) :
    (getAutomatonSWAL S α).IsSound L := by
  classical
  rw [GetAutomaton.isSound_iff]
  intro out hout O hO n _ r hr
  simp only [getAutomatonSWAL, dite_eq_left hO, Part.mem_some_iff] at hr
  set l : List (List α) := O.toList
  have hl : l ≠ [] := by
    intro hemp; obtain ⟨w, hw⟩ := hO
    have hmem : w ∈ l := Finset.mem_toList.mpr hw
    rw [hemp] at hmem; exact List.not_mem_nil hmem
  set enc := swalVarEncode (α := α) n
  set φ : EquationSystem S ℕ := (swalEqSys out n l hl).mapVars enc
  have hset : { w | w ∈ l } = (O : Set (List α)) := by
    ext w; simp [l]
  have hOne : ({ w | w ∈ l } : Set (List α)).Nonempty := by
    rw [hset]; exact hO
  cases hsat : DecidableSemiring.sat φ with
  | none =>
    rw [hsat] at hr; subst hr
    refine ⟨⟨fun _ ↦ ?_, fun _ ↦ rfl⟩, fun H hH ↦ by cases hH⟩
    have hunsat : ¬ φ.IsSatisfiable := (DecidableSemiring.sat_eq_none_iff φ).mp hsat
    rw [EquationSystem.isSatisfiable_mapVars_of_injective enc.injective,
      swalEqSys_isSatisfiable_iff hout n l hl,
      nonempty_oWitness_iff_exists_oCorrect_wfa L hOne n, hset] at hunsat
    exact hunsat
  | some m =>
    rw [hsat] at hr; subst hr
    have hmsat : (swalEqSys out n l hl).Satisfies (lookupModel m ∘ enc) :=
      (EquationSystem.satisfies_mapVars enc (lookupModel m) _).mp
        (DecidableSemiring.sat_eq_some φ m hsat)
    let W := decodeSwalWitness hout n l hl (lookupModel m ∘ enc) hmsat
    have hW_eq : W.toWFA hOne = decodeSwalWFA (lookupModel m ∘ enc) := by
      ext i j <;> simp [W, decodeSwalWitness, decodeSwalWFA]
    have hcorr : IsOCorrect L (O : Set (List α)) (decodeSwalWFA (lookupModel m ∘ enc)) := by
      rw [← hW_eq, ← hset]
      exact W.toWFA_isOCorrect hOne
    refine ⟨⟨(fun h ↦ by cases h), fun hnot ↦ absurd ⟨_, hcorr⟩ hnot⟩, ?_⟩
    intro H hH; injection hH with hHA; subst hHA; exact hcorr

theorem getAutomatonSWAL_complete {S : Type u} {α : Type v}
    [Semiring S] [DecidableSemiring S] [Finite α] [DecidableEq α] (out : List α → S) :
    (getAutomatonSWAL S α).IsComplete out := by
  rw [GetAutomaton.isComplete_iff]
  intro O hO n _
  simp [getAutomatonSWAL, hO]

/-- **Theorem (`thm:getaut_for_decidable`, lines 675–678)**:
For every decidable semiring (and finite alphabet `α`), there exists a sound and complete
implementation of `getAutomaton` (realized by both `getAutomatonNaive` and `getAutomatonSWAL`). -/
theorem exists_sound_complete_getAutomaton_of_decidable {S : Type u} {α : Type v}
    [Semiring S] [DecidableSemiring S] [Finite α] (L : List α → S) :
    ∃ getAut : GetAutomaton S α,
      getAut.IsSound L ∧ ∀ out : List α → S, getAut.IsComplete out := by
  classical
  exact ⟨getAutomatonSWAL S α, getAutomatonSWAL_sound L, getAutomatonSWAL_complete⟩

/-! ### Encoding Examples (`ex:enc-naive`, `ex:enc-swal`, and Incremental Suffix Sharing) -/

/-- **Example `ex:enc-naive` (lines 698–720)**: `encodeNaive exampleAut1` satisfies the naive
equation system `Φ_naive(2, {ab})` with target output `21`. -/
theorem example_enc_naive_satisfies :
    (naiveEqSys exampleAut1.semantics 2 [[.a, .b]] (List.cons_ne_nil _ _)).Satisfies
      (encodeNaive exampleAut1) := by
  rw [naiveEqSys_satisfies_iff]
  intro w hw
  have hdec : decodeNaive (encodeNaive exampleAut1) = exampleAut1 := by ext <;> rfl
  rw [hdec]

/-- **Example `ex:enc-swal` (lines 863–873)**: the state languages of `exampleAut1` satisfy the
optimized equation system `Φ_SWAL(2, {ab})`. -/
theorem example_enc_swal_satisfies :
    (swalEqSys exampleAut1.semantics 2 [[.a, .b]] (List.cons_ne_nil _ _)).Satisfies
      (encodeSwalWitness
        (OWitness.ofWFA (O := { w | w ∈ ([[ExAlpha.a, ExAlpha.b]] : List (List ExAlpha)) })
          exampleAut1 (isOCorrect_of_semantics_eq rfl _))) :=
  encodeSwalWitness_satisfies (fun _ ↦ rfl) (List.cons_ne_nil _ _) _

private theorem mem_toList_ofNonemptyList {S : Type u} {V : Type v}
    (l : List (SemiringTerm S V × SemiringTerm S V)) (hl : l ≠ [])
    (p : SemiringTerm S V × SemiringTerm S V) :
    p ∈ (EquationSystem.ofNonemptyList l hl).toList ↔ p ∈ l := by
  match l with
  | [(t₁, t₂)] => simp [EquationSystem.ofNonemptyList]
  | (t₁, t₂) :: q :: qs =>
    simp only [EquationSystem.ofNonemptyList, EquationSystem.toList, List.mem_append,
      mem_toList_ofNonemptyList (q :: qs) (List.cons_ne_nil _ _), List.mem_cons,
      List.not_mem_nil, or_false]

private theorem mem_toList_prependList {S : Type u} {V : Type v}
    (l : List (SemiringTerm S V × SemiringTerm S V)) (φ : EquationSystem S V)
    (p : SemiringTerm S V × SemiringTerm S V) :
    p ∈ (EquationSystem.prependList l φ).toList ↔ p ∈ l ∨ p ∈ φ.toList := by
  induction l with
  | nil => simp [EquationSystem.prependList]
  | cons q qs ih =>
    rcases q with ⟨t₁, t₂⟩
    simp only [EquationSystem.prependList, EquationSystem.toList, List.mem_append, ih,
      List.mem_cons, List.not_mem_nil, or_false, or_assoc]

/-- Monotonicity of `swalEqSys` under observation-set growth (enabling incremental SMT solving,
Section 4.2, lines 880–920 and Section 6.1, line 1015): every equation in `Φ_SWAL(n, O₁)` already
appears in `Φ_SWAL(n, O₂)` whenever `O₁ ⊆ O₂`. -/
theorem swalEqSys_toList_subset {S : Type u} {α : Type v} [Zero S] [DecidableEq α]
    (out : List α → S) (n : ℕ) {O₁ O₂ : List (List α)} (h₁ : O₁ ≠ []) (h₂ : O₂ ≠ [])
    (hsub : ∀ w ∈ O₁, w ∈ O₂) :
    ∀ p ∈ (swalEqSys out n O₁ h₁).toList, p ∈ (swalEqSys out n O₂ h₂).toList := by
  intro p hp
  rw [swalEqSys, mem_toList_prependList, mem_toList_ofNonemptyList] at hp ⊢
  rcases hp with hstab | hspan
  · left
    simp only [swalStabEqs, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_filterMap] at hstab ⊢
    obtain ⟨i, u, hu, hmatch⟩ := hstab
    refine ⟨i, u, ?_, hmatch⟩
    rw [List.mem_dedup, List.mem_flatMap] at hu ⊢
    obtain ⟨v, hv, htv⟩ := hu
    exact ⟨v, hsub v hv, htv⟩
  · right
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hspan
    exact List.mem_map.mpr ⟨w, hsub w hw, rfl⟩

/-- **Incremental Suffix-Sharing Example (lines 880–920)**: when `O` grows from `{ab}` to
`{ab, aab}`, the suffix `ab` is shared between both words, and every equation of `Φ_SWAL(2, {ab})`
already appears in `Φ_SWAL(2, {ab, aab})`. -/
theorem example_incremental_shared_suffix :
    let O₁ : List (List ExAlpha) := [[.a, .b]]
    let O₂ : List (List ExAlpha) := [[.a, .b], [.a, .a, .b]]
    ([.a, .b] ∈ (O₁.flatMap List.tails).dedup) ∧
    ([.a, .b] ∈ (O₂.flatMap List.tails).dedup) ∧
    (∀ p ∈ (swalEqSys exampleAut1.semantics 2 O₁ (List.cons_ne_nil _ _)).toList,
      p ∈ (swalEqSys exampleAut1.semantics 2 O₂ (List.cons_ne_nil _ _)).toList) := by
  refine ⟨by decide, by decide, ?_⟩
  exact swalEqSys_toList_subset exampleAut1.semantics 2 _ _ fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp [hw]

end Papers.arxiv_2605_07758
