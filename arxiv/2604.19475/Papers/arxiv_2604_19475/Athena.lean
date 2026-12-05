module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateo Sanabria, Carlos Varela, Camilo
   Rocha, Nicolas Cardozo, "Equational and Inductive Reasoning for Maude in Athena",
   arXiv:2604.19475, https://arxiv.org/abs/2604.19475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic

/-!
# Many-Sorted Equational Logic for Athena

This module formalizes Athena's many-sorted equational core used in Sanabria, Varela, Rocha, and
Cardozo, *Equational and Inductive Reasoning for Maude in Athena* (`arXiv:2604.19475`,
Sections 2.2, 3.2, and 4). The many-sorted first-order deduction calculus and primitive induction
method evaluator live in `Papers.arxiv_2604_19475.AthenaFOL`.

## Main definitions

- `SortKind`, `MSSig`: many-sorted signatures `γ` classifying sorts as Athena `domain`s or
  `datatype`s together with uniquely typed function symbols and predicate symbols.
- `MSTerm`, `MSTerm.subst`, `MSTerm.rename`: intrinsically typed many-sorted terms and
  sort-preserving substitutions.
- `MSEquation`, `MSEqProvable`: many-sorted equational theories and equational deduction `=_β`.
- `MSAlgebra`, `MSTerm.eval`, `MSAlgebra.SatisfiesEqs`, `quotientAlgebra`: many-sorted
  algebras (Tarski semantics) and the quotient term algebra `T_{γ/β}(X)`.

## Main results

- `MSEqProvable.sound`, `MSEqProvable.complete`: soundness and completeness of many-sorted
  equational provability relative to `MSAlgebra` models (via `quotientAlgebra`).
-/

namespace Papers.arxiv_2604_19475

public section

universe u v p w w' w''

/-! ### Many-sorted signatures and intrinsically typed terms -/

/-- Classification of an Athena sort as a plain `domain` or an inductively generated `datatype`
with its constructor symbol set (`main.tex`, Section 2.2 and Definition `def:translation`(i)). -/
public inductive SortKind (Sym : Type v) : Type v where
  /-- An Athena `domain` sort. -/
  | domain
  /-- An Athena `datatype` sort together with its constructor symbols. -/
  | datatype (ctors : Set Sym)

/-- A many-sorted Athena signature `γ` over sort type `S`, function symbols `Sym`, and
predicate symbols `Pred`. -/
public structure MSSig (S : Type u) (Sym : Type v) (Pred : Type p) where
  /-- Whether each sort is declared as an Athena `domain` or `datatype`. -/
  sortKind : S → SortKind Sym
  /-- Argument sort list of each function symbol. -/
  dom : Sym → List S
  /-- Result sort of each function symbol. -/
  cod : Sym → S
  /-- Argument sort list of each predicate symbol. -/
  predDom : Pred → List S

/-- Intrinsically typed many-sorted terms over signature `sig` and sorted variables `varSort`. -/
public inductive MSTerm {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w}
    (sig : MSSig S Sym Pred) (varSort : V → S) : S → Type (max u v p w) where
  /-- A variable `x : varSort x`. -/
  | var (x : V) : MSTerm sig varSort (varSort x)
  /-- Application of a function symbol `f` to well-sorted arguments. -/
  | app (f : Sym)
      (args : ∀ i : Fin (sig.dom f).length, MSTerm sig varSort ((sig.dom f)[i])) :
      MSTerm sig varSort (sig.cod f)

/-- Simultaneous sort-preserving substitution on many-sorted terms. -/
@[expose]
public def MSTerm.subst {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    (θ : ∀ x : V, MSTerm sig varSortW (varSortV x)) :
    {s : S} → MSTerm sig varSortV s → MSTerm sig varSortW s
  | _, .var x => θ x
  | _, .app f args => .app f (fun i ↦ (args i).subst θ)

/-- Substitution on a variable term. -/
@[simp]
public theorem MSTerm.subst_var_apply {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    (θ : ∀ x : V, MSTerm sig varSortW (varSortV x)) (x : V) :
    (MSTerm.var x).subst θ = θ x := by rfl

/-- Substitution on a function application term. -/
@[simp]
public theorem MSTerm.subst_app_apply {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    (θ : ∀ x : V, MSTerm sig varSortW (varSortV x)) (f : Sym)
    (args : ∀ i : Fin (sig.dom f).length, MSTerm sig varSortV ((sig.dom f)[i])) :
    (MSTerm.app f args).subst θ = .app f (fun i ↦ (args i).subst θ) := by rfl

/-- Substituting `.var` into an `MSTerm` is the identity. -/
@[simp]
public theorem MSTerm.subst_var {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w}
    {sig : MSSig S Sym Pred} {varSort : V → S} {s : S}
    (t : MSTerm sig varSort s) :
    t.subst MSTerm.var = t := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [MSTerm.subst]
    congr 1
    funext i
    exact ih i

/-- Composition of sort-preserving substitutions on `MSTerm`. -/
public theorem MSTerm.subst_comp {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'} {U : Type w''}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    {varSortU : U → S}
    (θ₁ : ∀ x : V, MSTerm sig varSortW (varSortV x))
    (θ₂ : ∀ y : W, MSTerm sig varSortU (varSortW y))
    {s : S} (t : MSTerm sig varSortV s) :
    (t.subst θ₁).subst θ₂ = t.subst (fun x ↦ (θ₁ x).subst θ₂) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [MSTerm.subst]
    congr 1
    funext i
    exact ih i

/-- Lift a closed (ground) many-sorted term (`V = Empty`) into any variable context. -/
public def MSTerm.liftEmpty {S : Type u} {Sym : Type v} {Pred : Type p} {W : Type w}
    {sig : MSSig S Sym Pred} {varSortW : W → S} {s : S} :
    MSTerm sig Empty.elim s → MSTerm sig varSortW s :=
  MSTerm.subst (fun x ↦ x.elim)

/-- `MSTerm.liftEmpty` acts as empty-context substitution. -/
public theorem MSTerm.liftEmpty_eq_subst {S : Type u} {Sym : Type v} {Pred : Type p} {W : Type w}
    {sig : MSSig S Sym Pred} {varSortW : W → S} {s : S} (t : MSTerm sig Empty.elim s) :
    t.liftEmpty (varSortW := varSortW) = t.subst (fun x ↦ x.elim) := by rfl

/-- Substituting into a lifted ground term leaves it unchanged. -/
@[simp]
public theorem MSTerm.subst_liftEmpty {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    (θ : ∀ x : V, MSTerm sig varSortW (varSortV x))
    {s : S} (t : MSTerm sig Empty.elim s) :
    (t.liftEmpty (varSortW := varSortV)).subst θ = t.liftEmpty := by
  rw [MSTerm.liftEmpty, MSTerm.subst_comp]
  congr 1
  funext x
  exact x.elim

/-! ### Many-sorted equational logic (`=_β`) and algebraic semantics -/

/-- A universally quantified many-sorted equation `lhs = rhs` at sort `sort`. -/
public structure MSEquation {S : Type u} {Sym : Type v} {Pred : Type p}
    (sig : MSSig S Sym Pred) (Var : Type w) where
  /-- S assignment for the free variables of the equation. -/
  varSort : Var → S
  /-- Common sort of both sides of the equation. -/
  sort : S
  /-- Left-hand side term. -/
  lhs : MSTerm sig varSort sort
  /-- Right-hand side term. -/
  rhs : MSTerm sig varSort sort

/-- Many-sorted equational provability `t =_β u` under the inference rules of many-sorted
equational logic (`main.tex`, Theorem `theo:correquality`). -/
public inductive MSEqProvable {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'}
    {sig : MSSig S Sym Pred} (eqs : Set (MSEquation sig Var)) (varSort : W → S) :
    {s : S} → MSTerm sig varSort s → MSTerm sig varSort s → Prop where
  | refl {s : S} (t : MSTerm sig varSort s) : MSEqProvable eqs varSort t t
  | symm {s : S} {t u : MSTerm sig varSort s} (h : MSEqProvable eqs varSort t u) :
      MSEqProvable eqs varSort u t
  | trans {s : S} {t u v : MSTerm sig varSort s}
      (h₁ : MSEqProvable eqs varSort t u) (h₂ : MSEqProvable eqs varSort u v) :
      MSEqProvable eqs varSort t v
  | cong (f : Sym)
      {args₁ args₂ : ∀ i : Fin (sig.dom f).length, MSTerm sig varSort ((sig.dom f)[i])}
      (h : ∀ i, MSEqProvable eqs varSort (args₁ i) (args₂ i)) :
      MSEqProvable eqs varSort (.app f args₁) (.app f args₂)
  | inst {eq : MSEquation sig Var} (heq : eq ∈ eqs)
      (θ : ∀ x : Var, MSTerm sig varSort (eq.varSort x)) :
      MSEqProvable eqs varSort (eq.lhs.subst θ) (eq.rhs.subst θ)

/-- Monotonicity of `MSEqProvable` under inclusion of equation sets. -/
public theorem MSEqProvable.mono {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {sig : MSSig S Sym Pred}
    {eqs₁ eqs₂ : Set (MSEquation sig Var)} (hsub : eqs₁ ⊆ eqs₂) {varSort : W → S}
    {s : S} {t u : MSTerm sig varSort s} (h : MSEqProvable eqs₁ varSort t u) :
    MSEqProvable eqs₂ varSort t u := by
  induction h with
  | refl t => exact .refl t
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cong f _ ih => exact .cong f ih
  | inst heq θ => exact .inst (hsub heq) θ

/-- Many-sorted equational provability is closed under sort-preserving substitution. -/
public theorem MSEqProvable.subst {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {U : Type w''} {sig : MSSig S Sym Pred}
    {eqs : Set (MSEquation sig Var)} {varSortW : W → S} {varSortU : U → S}
    (σ : ∀ x : W, MSTerm sig varSortU (varSortW x))
    {s : S} {t u : MSTerm sig varSortW s} (h : MSEqProvable eqs varSortW t u) :
    MSEqProvable eqs varSortU (t.subst σ) (u.subst σ) := by
  induction h with
  | refl t => exact .refl (t.subst σ)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cong f _ ih => exact .cong f ih
  | inst heq θ =>
    rw [MSTerm.subst_comp, MSTerm.subst_comp]
    exact .inst heq (fun x ↦ (θ x).subst σ)

/-- A many-sorted algebra (first-order structure) interpreting signature `sig`. -/
public structure MSAlgebra {S : Type u} {Sym : Type v} {Pred : Type p}
    (sig : MSSig S Sym Pred) : Type (max u v p (w + 1)) where
  /-- Carrier set for each sort. -/
  carrier : S → Type w
  /-- Interpretation of each function symbol. -/
  evalFunc : (f : Sym) →
    (∀ i : Fin (sig.dom f).length, carrier ((sig.dom f)[i])) → carrier (sig.cod f)
  /-- Interpretation of each predicate symbol. -/
  evalPred : (r : Pred) →
    (∀ i : Fin (sig.predDom r).length, carrier ((sig.predDom r)[i])) → Prop

/-- Evaluation of a many-sorted term in an algebra `M` under variable assignment `ρ`. -/
@[expose]
public def MSTerm.eval {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w'}
    {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x)) :
    {s : S} → MSTerm sig varSort s → M.carrier s
  | _, .var x => ρ x
  | _, .app f args => M.evalFunc f (fun i ↦ (args i).eval M ρ)

/-- Evaluation on a variable term. -/
@[simp]
public theorem MSTerm.eval_var {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w'}
    {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x)) (x : V) :
    (MSTerm.var x).eval M ρ = ρ x := by rfl

/-- Evaluation on an application term. -/
@[simp]
public theorem MSTerm.eval_app {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w'}
    {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x)) (f : Sym)
    (args : ∀ i : Fin (sig.dom f).length, MSTerm sig varSort ((sig.dom f)[i])) :
    (MSTerm.app f args).eval M ρ = M.evalFunc f (fun i ↦ (args i).eval M ρ) := by rfl

/-- Evaluation commutes with simultaneous substitution. -/
public theorem MSTerm.eval_subst {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {W : Type w''}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ y : W, M.carrier (varSortW y))
    (θ : ∀ x : V, MSTerm sig varSortW (varSortV x))
    {s : S} (t : MSTerm sig varSortV s) :
    (t.subst θ).eval M ρ = t.eval M (fun x ↦ (θ x).eval M ρ) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [MSTerm.subst, MSTerm.eval]
    congr 1
    funext i
    exact ih i

/-- Evaluation of a lifted ground term does not depend on the variable assignment. -/
public theorem MSTerm.eval_liftEmpty {S : Type u} {Sym : Type v} {Pred : Type p}
    {W : Type w'} {sig : MSSig S Sym Pred} {varSortW : W → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ y : W, M.carrier (varSortW y))
    {s : S} (t : MSTerm sig Empty.elim s) :
    (t.liftEmpty (varSortW := varSortW)).eval M ρ = t.eval M (fun x : Empty ↦ x.elim) := by
  rw [MSTerm.liftEmpty, MSTerm.eval_subst]
  congr 1
  funext x
  exact x.elim

/-- An algebra `M` satisfies a set of many-sorted equations `eqs` iff every equation holds
under every variable assignment. -/
@[expose]
public def MSAlgebra.SatisfiesEqs {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w'} {sig : MSSig S Sym Pred}
    (M : MSAlgebra.{u, v, p, w} sig) (eqs : Set (MSEquation sig Var)) : Prop :=
  ∀ eq ∈ eqs, ∀ ρ : ∀ x : Var, M.carrier (eq.varSort x),
    eq.lhs.eval M ρ = eq.rhs.eval M ρ

/-- Soundness of many-sorted equational deduction with respect to `MSAlgebra` models. -/
public theorem MSEqProvable.sound {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w'} {W : Type w''} {sig : MSSig S Sym Pred}
    {eqs : Set (MSEquation sig Var)} {varSort : W → S}
    {s : S} {t u : MSTerm sig varSort s} (h : MSEqProvable eqs varSort t u)
    (M : MSAlgebra.{u, v, p, w} sig) (hM : M.SatisfiesEqs eqs)
    (ρ : ∀ y : W, M.carrier (varSort y)) :
    t.eval M ρ = u.eval M ρ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong f _ ih =>
    simp only [MSTerm.eval]
    congr 1
    funext i
    exact ih i
  | inst heq θ =>
    rw [MSTerm.eval_subst, MSTerm.eval_subst]
    exact hM _ heq (fun x ↦ (θ x).eval M ρ)

/-- Setoid on `MSTerm sig varSort s` induced by `MSEqProvable eqs varSort`. -/
@[expose]
public def termSetoid {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {sig : MSSig S Sym Pred}
    (eqs : Set (MSEquation sig Var)) (varSort : W → S) (s : S) :
    Setoid (MSTerm sig varSort s) where
  r := MSEqProvable eqs varSort
  iseqv := ⟨MSEqProvable.refl, MSEqProvable.symm, MSEqProvable.trans⟩

/-- The quotient term algebra `T_{γ/β}(X)` with arbitrary predicate interpretation `predInterp`.
Taking `W = Empty` yields the initial algebra `T_{γ/β}`; taking `predInterp := fun _ _ ↦ True`
proves conservativity of membership predicates. -/
@[expose]
public noncomputable def quotientAlgebra {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {sig : MSSig S Sym Pred}
    (eqs : Set (MSEquation sig Var)) (varSort : W → S)
    (predInterp : (r : Pred) →
      (∀ i : Fin (sig.predDom r).length,
        Quotient (termSetoid eqs varSort ((sig.predDom r)[i]))) → Prop) :
    MSAlgebra sig where
  carrier s := Quotient (termSetoid eqs varSort s)
  evalFunc f args :=
    Quotient.mk (termSetoid eqs varSort (sig.cod f))
      (.app f (fun i ↦ Quotient.out (args i)))
  evalPred := predInterp

/-- Evaluation in `quotientAlgebra` under the canonical assignment `x ↦ [x]` is the quotient
class `[t]`. -/
public theorem eval_quotientAlgebra {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {sig : MSSig S Sym Pred}
    (eqs : Set (MSEquation sig Var)) (varSort : W → S)
    (predInterp : (r : Pred) →
      (∀ i : Fin (sig.predDom r).length,
        Quotient (termSetoid eqs varSort ((sig.predDom r)[i]))) → Prop)
    {s : S} (t : MSTerm sig varSort s) :
    t.eval (quotientAlgebra eqs varSort predInterp)
      (fun x ↦ Quotient.mk (termSetoid eqs varSort (varSort x)) (.var x)) =
      Quotient.mk (termSetoid eqs varSort s) t := by
  induction t with
  | var x => rfl
  | app f args ih =>
    change Quotient.mk (termSetoid eqs varSort (sig.cod f))
      (.app f (fun i ↦ Quotient.out
        ((args i).eval (quotientAlgebra eqs varSort predInterp)
          (fun x ↦ Quotient.mk (termSetoid eqs varSort (varSort x)) (.var x))))) = _
    apply Quotient.sound
    apply MSEqProvable.cong
    intro i
    rw [ih i]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (termSetoid eqs varSort _) (args i)))

/-- Evaluation in `quotientAlgebra` under an arbitrary assignment `ρ` equals `[t[out ∘ ρ]]`. -/
public theorem eval_quotientAlgebra_gen {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {U : Type w''} {sig : MSSig S Sym Pred}
    (eqs : Set (MSEquation sig Var)) (varSortW : W → S) (varSortU : U → S)
    (predInterp : (r : Pred) →
      (∀ i : Fin (sig.predDom r).length,
        Quotient (termSetoid eqs varSortW ((sig.predDom r)[i]))) → Prop)
    (ρ : ∀ x : U, Quotient (termSetoid eqs varSortW (varSortU x)))
    {s : S} (t : MSTerm sig varSortU s) :
    t.eval (quotientAlgebra eqs varSortW predInterp) ρ =
      Quotient.mk (termSetoid eqs varSortW s) (t.subst (fun x ↦ Quotient.out (ρ x))) := by
  induction t with
  | var x =>
    simp only [MSTerm.eval, MSTerm.subst]
    exact (Quotient.out_eq (ρ x)).symm
  | app f args ih =>
    change Quotient.mk (termSetoid eqs varSortW (sig.cod f))
      (.app f (fun i ↦ Quotient.out
        ((args i).eval (quotientAlgebra eqs varSortW predInterp) ρ))) = _
    apply Quotient.sound
    apply MSEqProvable.cong
    intro i
    rw [ih i]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (termSetoid eqs varSortW _) _))

/-- `quotientAlgebra` satisfies every equation in `eqs`. -/
public theorem quotientAlgebra_satisfiesEqs {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {sig : MSSig S Sym Pred}
    (eqs : Set (MSEquation sig Var)) (varSort : W → S)
    (predInterp : (r : Pred) →
      (∀ i : Fin (sig.predDom r).length,
        Quotient (termSetoid eqs varSort ((sig.predDom r)[i]))) → Prop) :
    (quotientAlgebra eqs varSort predInterp).SatisfiesEqs eqs := by
  intro eq heq ρ
  rw [eval_quotientAlgebra_gen eqs varSort eq.varSort predInterp ρ eq.lhs,
    eval_quotientAlgebra_gen eqs varSort eq.varSort predInterp ρ eq.rhs]
  exact Quotient.sound (.inst heq (fun x ↦ Quotient.out (ρ x)))

/-- Completeness of many-sorted equational deduction relative to `MSAlgebra` models. -/
public theorem MSEqProvable.complete {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {sig : MSSig S Sym Pred}
    {eqs : Set (MSEquation sig Var)} {varSort : W → S}
    {s : S} {t u : MSTerm sig varSort s}
    (hsem : ∀ (M : MSAlgebra.{u, v, p, max u v p w'} sig), M.SatisfiesEqs eqs →
      ∀ ρ : ∀ x : W, M.carrier (varSort x), t.eval M ρ = u.eval M ρ) :
    MSEqProvable eqs varSort t u := by
  let M := quotientAlgebra eqs varSort (fun _ _ ↦ True)
  have hM : M.SatisfiesEqs eqs := quotientAlgebra_satisfiesEqs eqs varSort _
  have heq := hsem M hM (fun x ↦ Quotient.mk (termSetoid eqs varSort (varSort x)) (.var x))
  rw [eval_quotientAlgebra, eval_quotientAlgebra] at heq
  exact Quotient.exact heq


end

end Papers.arxiv_2604_19475
