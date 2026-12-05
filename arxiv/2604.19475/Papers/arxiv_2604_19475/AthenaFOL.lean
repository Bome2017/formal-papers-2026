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

public import Papers.arxiv_2604_19475.Athena

/-!
# Many-Sorted First-Order Logic and Primitive Induction Methods in Athena

This module extends `Papers.arxiv_2604_19475.Athena` with many-sorted first-order formulas
(`MSBoundedFormula`, `MSSentence`, `MSUnaryPred`, `MSOpenAxiom`), Tarski realization (`Realize`),
the sound syntactic first-order proof system (`MSFOLProvable`, `MSFOLProvable.sound`,
`MSFOLProvable.ofMSEqProvable`, `MSFOLProvable.allListElim`), and sequential evaluation of
Athena primitive induction methods (`PrimMethodResult`, `evalPrimMethod`).
-/

namespace Papers.arxiv_2604_19475

public section

universe u v p w w' w''

/-! ### Many-sorted first-order formulas and Tarski semantics -/

/-- Combined sort assignment for free variables `V` and bound de Bruijn context `ctx`. -/
public abbrev ctxSort {S : Type u} {V : Type w} (varSort : V → S) (ctx : List S) :
    V ⊕ Fin ctx.length → S
  | .inl v => varSort v
  | .inr i => ctx[i]

/-- Many-sorted first-order formulas with free variables `V` and bound variable context `ctx`. -/
public inductive MSBoundedFormula {S : Type u} {Sym : Type v} {Pred : Type p}
    (sig : MSSig S Sym Pred) {V : Type w} (varSort : V → S) :
    List S → Type (max u v p w) where
  | verum {ctx} : MSBoundedFormula sig varSort ctx
  | falsum {ctx} : MSBoundedFormula sig varSort ctx
  | equal {ctx} {s : S}
      (t₁ t₂ : MSTerm sig (ctxSort varSort ctx) s) : MSBoundedFormula sig varSort ctx
  | pred {ctx} (r : Pred)
      (args : ∀ i : Fin (sig.predDom r).length,
        MSTerm sig (ctxSort varSort ctx) ((sig.predDom r)[i])) :
      MSBoundedFormula sig varSort ctx
  | imp {ctx} (φ ψ : MSBoundedFormula sig varSort ctx) : MSBoundedFormula sig varSort ctx
  | and {ctx} (φ ψ : MSBoundedFormula sig varSort ctx) : MSBoundedFormula sig varSort ctx
  | all {ctx} (s : S) (φ : MSBoundedFormula sig varSort (s :: ctx)) :
      MSBoundedFormula sig varSort ctx

/-- Closed many-sorted first-order sentences (no free or bound variables). -/
public abbrev MSSentence {S : Type u} {Sym : Type v} {Pred : Type p}
    (sig : MSSig S Sym Pred) : Type (max u v p) :=
  MSBoundedFormula sig Empty.elim []

/-- A unary many-sorted predicate `P : tr_S(k) → Boolean` represented as a first-order formula
with one bound variable of sort `k` (`main.tex`, Definition `def:induction_translation` and
Theorem `theo:soundness_induction`). -/
public abbrev MSUnaryPred {S : Type u} {Sym : Type v} {Pred : Type p}
    (sig : MSSig S Sym Pred) (k : S) : Type (max u v p) :=
  MSBoundedFormula sig Empty.elim [k]

/-- An open first-order axiom (implicitly universally closed over `Var`, matching Athena's
`assert*` at `main.tex:725-727`). -/
public structure MSOpenAxiom {S : Type u} {Sym : Type v} {Pred : Type p}
    (sig : MSSig S Sym Pred) (Var : Type w) where
  /-- S assignment for the implicitly universally quantified free variables. -/
  varSort : Var → S
  /-- Body formula over `varSort`. -/
  body : MSBoundedFormula sig varSort []

/-- Embed a term over `varSort` into the combined context `ctxSort varSort ctx`. -/
public def MSTerm.liftToCtx {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w}
    {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S} {s : S} :
    MSTerm sig varSort s → MSTerm sig (ctxSort varSort ctx) s :=
  MSTerm.subst (fun x ↦ MSTerm.var (varSort := ctxSort varSort ctx) (Sum.inl x))

/-- Embed a term over `varSort` into an empty bound context `ctx = []`. -/
public abbrev MSTerm.toNilCtx {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w}
    {sig : MSSig S Sym Pred} {varSort : V → S} {s : S} :
    MSTerm sig varSort s → MSTerm sig (ctxSort varSort []) s :=
  MSTerm.liftToCtx

/-- Convert a many-sorted equation into an open first-order axiom. -/
@[expose]
public def MSEquation.toOpenAxiom {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {sig : MSSig S Sym Pred} (eq : MSEquation sig Var) :
    MSOpenAxiom sig Var where
  varSort := eq.varSort
  body := .equal eq.lhs.toNilCtx eq.rhs.toNilCtx

/-- `toOpenAxiom` preserves `varSort`. -/
@[simp]
public theorem MSEquation.toOpenAxiom_varSort {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {sig : MSSig S Sym Pred} (eq : MSEquation sig Var) :
    eq.toOpenAxiom.varSort = eq.varSort := by rfl

/-- `toOpenAxiom` body is equality of the lifted terms. -/
@[simp]
public theorem MSEquation.toOpenAxiom_body {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {sig : MSSig S Sym Pred} (eq : MSEquation sig Var) :
    eq.toOpenAxiom.body = .equal eq.lhs.toNilCtx eq.rhs.toNilCtx := by rfl

/-- `liftToCtx` on a variable term. -/
@[simp]
public theorem MSTerm.liftToCtx_var {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w}
    {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S} (x : V) :
    (MSTerm.var (sig := sig) (varSort := varSort) x).liftToCtx (ctx := ctx) =
      MSTerm.var (varSort := ctxSort varSort ctx) (Sum.inl x) := by rfl

/-- `liftToCtx` on an application term. -/
@[simp]
public theorem MSTerm.liftToCtx_app {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w}
    {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S} (f : Sym)
    (args : ∀ i : Fin (sig.dom f).length, MSTerm sig varSort ((sig.dom f)[i])) :
    (MSTerm.app f args).liftToCtx (ctx := ctx) =
      MSTerm.app f (fun i ↦ (args i).liftToCtx (ctx := ctx)) := by rfl

/-- `toNilCtx` on a variable term. -/
public theorem MSTerm.toNilCtx_var {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w}
    {sig : MSSig S Sym Pred} {varSort : V → S} (x : V) :
    (MSTerm.var (sig := sig) (varSort := varSort) x).toNilCtx =
      MSTerm.var (varSort := ctxSort varSort []) (Sum.inl x) := by rfl

/-- `toNilCtx` on an application term. -/
public theorem MSTerm.toNilCtx_app {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w}
    {sig : MSSig S Sym Pred} {varSort : V → S} (f : Sym)
    (args : ∀ i : Fin (sig.dom f).length, MSTerm sig varSort ((sig.dom f)[i])) :
    (MSTerm.app f args).toNilCtx =
      MSTerm.app f (fun i ↦ (args i).toNilCtx) := by rfl

/-- Prepend a value `a : M.carrier s` to a bound-variable environment `env`. -/
@[expose]
public def envCons {S : Type u} {Sym : Type v} {Pred : Type p}
    {sig : MSSig S Sym Pred} {M : MSAlgebra.{u, v, p, w} sig}
    {s : S} {ctx : List S}
    (a : M.carrier s) (env : ∀ i : Fin ctx.length, M.carrier (ctx[i])) :
    ∀ i : Fin (s :: ctx).length, M.carrier ((s :: ctx)[i])
  | ⟨0, _⟩ => a
  | ⟨i + 1, h⟩ => env ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Combine a free-variable assignment `ρ` and a bound-variable environment `env`. -/
@[expose]
public def envCombined {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w'}
    {sig : MSSig S Sym Pred} {varSort : V → S}
    {M : MSAlgebra.{u, v, p, w} sig} {ctx : List S}
    (ρ : ∀ x : V, M.carrier (varSort x))
    (env : ∀ i : Fin ctx.length, M.carrier (ctx[i])) :
    ∀ y : V ⊕ Fin ctx.length, M.carrier (ctxSort varSort ctx y)
  | .inl x => ρ x
  | .inr i => env i

/-- Tarski realization of a many-sorted first-order formula in algebra `M`. -/
public def MSBoundedFormula.Realize {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w'}
    {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x)) :
    {ctx : List S} → (∀ i : Fin ctx.length, M.carrier (ctx[i])) →
    MSBoundedFormula sig varSort ctx → Prop
  | _, _, .verum => True
  | _, _, .falsum => False
  | _, env, .equal t₁ t₂ => t₁.eval M (envCombined ρ env) = t₂.eval M (envCombined ρ env)
  | _, env, .pred r args => M.evalPred r (fun i ↦ (args i).eval M (envCombined ρ env))
  | _, env, .imp φ ψ => φ.Realize M ρ env → ψ.Realize M ρ env
  | _, env, .and φ ψ => φ.Realize M ρ env ∧ ψ.Realize M ρ env
  | _, env, .all s φ => ∀ a : M.carrier s, φ.Realize M ρ (envCons a env)

/-- Realization of `.verum`. -/
@[simp]
public theorem MSBoundedFormula.realize_verum {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x))
    {ctx : List S} (env : ∀ i : Fin ctx.length, M.carrier (ctx[i])) :
    (MSBoundedFormula.verum (sig := sig) (varSort := varSort) (ctx := ctx)).Realize M ρ env ↔
      True := by rfl

/-- Realization of `.falsum`. -/
@[simp]
public theorem MSBoundedFormula.realize_falsum {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x))
    {ctx : List S} (env : ∀ i : Fin ctx.length, M.carrier (ctx[i])) :
    (MSBoundedFormula.falsum (sig := sig) (varSort := varSort) (ctx := ctx)).Realize M ρ env ↔
      False := by rfl

/-- Realization of `.equal`. -/
@[simp]
public theorem MSBoundedFormula.realize_equal {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x))
    {ctx : List S} (env : ∀ i : Fin ctx.length, M.carrier (ctx[i]))
    {s : S} (t₁ t₂ : MSTerm sig (ctxSort varSort ctx) s) :
    (MSBoundedFormula.equal t₁ t₂).Realize M ρ env ↔
      t₁.eval M (envCombined ρ env) = t₂.eval M (envCombined ρ env) := by rfl

/-- Realization of `.pred`. -/
@[simp]
public theorem MSBoundedFormula.realize_pred {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x))
    {ctx : List S} (env : ∀ i : Fin ctx.length, M.carrier (ctx[i]))
    (r : Pred) (args : ∀ i : Fin (sig.predDom r).length,
      MSTerm sig (ctxSort varSort ctx) ((sig.predDom r)[i])) :
    (MSBoundedFormula.pred r args).Realize M ρ env ↔
      M.evalPred r (fun i ↦ (args i).eval M (envCombined ρ env)) := by rfl

/-- Realization of `.imp`. -/
@[simp]
public theorem MSBoundedFormula.realize_imp {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x))
    {ctx : List S} (env : ∀ i : Fin ctx.length, M.carrier (ctx[i]))
    (φ ψ : MSBoundedFormula sig varSort ctx) :
    (MSBoundedFormula.imp φ ψ).Realize M ρ env ↔
      (φ.Realize M ρ env → ψ.Realize M ρ env) := by rfl

/-- Realization of `.and`. -/
@[simp]
public theorem MSBoundedFormula.realize_and {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x))
    {ctx : List S} (env : ∀ i : Fin ctx.length, M.carrier (ctx[i]))
    (φ ψ : MSBoundedFormula sig varSort ctx) :
    (MSBoundedFormula.and φ ψ).Realize M ρ env ↔
      (φ.Realize M ρ env ∧ ψ.Realize M ρ env) := by rfl

/-- Realization of `.all`. -/
@[simp]
public theorem MSBoundedFormula.realize_all {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x))
    {ctx : List S} (env : ∀ i : Fin ctx.length, M.carrier (ctx[i]))
    (s : S) (φ : MSBoundedFormula sig varSort (s :: ctx)) :
    (MSBoundedFormula.all s φ).Realize M ρ env ↔
      ∀ a : M.carrier s, φ.Realize M ρ (envCons a env) := by rfl

/-- Empty bound-variable environment. -/
public def envNil {S : Type u} {Sym : Type v} {Pred : Type p}
    {sig : MSSig S Sym Pred} {M : MSAlgebra.{u, v, p, w} sig} :
    ∀ i : Fin ([] : List S).length, M.carrier (([] : List S)[i]) :=
  fun i ↦ Fin.elim0 i

/-- An algebra `M` satisfies an open first-order theory `Γ` iff every axiom in `Γ` is realized
under every assignment to its free variables. -/
@[expose]
public def MSAlgebra.SatisfiesTheory {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w'} {sig : MSSig S Sym Pred}
    (M : MSAlgebra.{u, v, p, w} sig) (Γ : Set (MSOpenAxiom sig Var)) : Prop :=
  ∀ ax ∈ Γ, ∀ ρ : ∀ x : Var, M.carrier (ax.varSort x), ax.body.Realize M ρ envNil

/-- Evaluation of `t.liftToCtx` ignores the bound environment `env`. -/
public theorem MSTerm.eval_liftToCtx {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w'}
    {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x))
    (env : ∀ i : Fin ctx.length, M.carrier (ctx[i]))
    {s : S} (t : MSTerm sig varSort s) :
    (t.liftToCtx (ctx := ctx)).eval M (envCombined ρ env) = t.eval M ρ := by
  induction t with
  | var x => rfl
  | app f args ih =>
    rw [MSTerm.liftToCtx_app, MSTerm.eval_app, MSTerm.eval_app]
    congr 1
    funext i
    exact ih i

/-- Realization of an equational open axiom `eq.toOpenAxiom` reduces to semantic equality. -/
public theorem MSEquation.realize_toOpenAxiom {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w'} {sig : MSSig S Sym Pred} (M : MSAlgebra.{u, v, p, w} sig)
    (eq : MSEquation sig Var) (ρ : ∀ x : Var, M.carrier (eq.varSort x)) :
    eq.toOpenAxiom.body.Realize M ρ envNil ↔ eq.lhs.eval M ρ = eq.rhs.eval M ρ := by
  dsimp only [MSEquation.toOpenAxiom]
  rw [MSBoundedFormula.realize_equal, MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx]

/-- Establish realization of `eq.toOpenAxiom` from semantic equality over `eq.varSort`. -/
public theorem MSEquation.realize_toOpenAxiom_of_eq {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w'} {sig : MSSig S Sym Pred} (M : MSAlgebra.{u, v, p, w} sig)
    (eq : MSEquation sig Var)
    (h : ∀ ρ : ∀ x : Var, M.carrier (eq.varSort x), eq.lhs.eval M ρ = eq.rhs.eval M ρ) :
    ∀ ρ : ∀ x : Var, M.carrier (eq.toOpenAxiom.varSort x),
      eq.toOpenAxiom.body.Realize M ρ envNil :=
  fun ρ ↦ (MSEquation.realize_toOpenAxiom M eq ρ).mpr (h ρ)

/-- Lift a term substitution `σ` across an additional bound variable `s₀ :: ctx`. -/
public def liftSub {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w} {W : Type w'}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    {ctx₁ ctx₂ : List S}
    (σ : ∀ y : V ⊕ Fin ctx₁.length, MSTerm sig (ctxSort varSortW ctx₂) (ctxSort varSortV ctx₁ y))
    (s₀ : S) :
    ∀ y : V ⊕ Fin (s₀ :: ctx₁).length,
      MSTerm sig (ctxSort varSortW (s₀ :: ctx₂)) (ctxSort varSortV (s₀ :: ctx₁) y)
  | .inl v => (σ (.inl v)).subst (fun z ↦ match z with
      | .inl w => MSTerm.var (varSort := ctxSort varSortW (s₀ :: ctx₂)) (Sum.inl w)
      | .inr j => MSTerm.var (varSort := ctxSort varSortW (s₀ :: ctx₂)) (Sum.inr j.succ))
  | .inr ⟨0, _⟩ =>
    MSTerm.var (varSort := ctxSort varSortW (s₀ :: ctx₂)) (Sum.inr ⟨0, Nat.zero_lt_succ _⟩)
  | .inr ⟨i + 1, h⟩ =>
    (σ (.inr ⟨i, Nat.lt_of_succ_lt_succ h⟩)).subst (fun z ↦ match z with
      | .inl w => MSTerm.var (varSort := ctxSort varSortW (s₀ :: ctx₂)) (Sum.inl w)
      | .inr j => MSTerm.var (varSort := ctxSort varSortW (s₀ :: ctx₂)) (Sum.inr j.succ))

/-- General simultaneous substitution on bounded formulas (acting on both free and bound
variables). -/
public def MSBoundedFormula.mapSubst {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S} :
    {ctx₁ ctx₂ : List S} →
    (∀ y : V ⊕ Fin ctx₁.length, MSTerm sig (ctxSort varSortW ctx₂) (ctxSort varSortV ctx₁ y)) →
    MSBoundedFormula sig varSortV ctx₁ → MSBoundedFormula sig varSortW ctx₂
  | _, _, _, .verum => .verum
  | _, _, _, .falsum => .falsum
  | _, _, σ, .equal t₁ t₂ => .equal (t₁.subst σ) (t₂.subst σ)
  | _, _, σ, .pred r args => .pred r (fun i ↦ (args i).subst σ)
  | _, _, σ, .imp φ ψ => .imp (φ.mapSubst σ) (ψ.mapSubst σ)
  | _, _, σ, .and φ ψ => .and (φ.mapSubst σ) (ψ.mapSubst σ)
  | _, _, σ, .all s φ => .all s (φ.mapSubst (liftSub σ s))

private theorem eval_shiftTerm {S : Type u} {Sym : Type v} {Pred : Type p} {W : Type w'}
    {sig : MSSig S Sym Pred} {varSortW : W → S} {ctx : List S} {s₀ s : S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ y : W, M.carrier (varSortW y))
    (env : ∀ i : Fin ctx.length, M.carrier (ctx[i])) (a : M.carrier s₀)
    (t : MSTerm sig (ctxSort varSortW ctx) s) :
    (t.subst (fun z ↦ match z with
        | .inl w => MSTerm.var (varSort := ctxSort varSortW (s₀ :: ctx)) (Sum.inl w)
        | .inr j => MSTerm.var (varSort := ctxSort varSortW (s₀ :: ctx)) (Sum.inr j.succ))).eval
      M (envCombined ρ (envCons a env)) =
      t.eval M (envCombined ρ env) := by
  rw [MSTerm.eval_subst]
  congr 1
  funext z
  cases z with
  | inl w => rfl
  | inr j => rfl

/-- Realization commutes with `MSBoundedFormula.mapSubst`. -/
public theorem MSBoundedFormula.realize_mapSubst {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {W : Type w''}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ y : W, M.carrier (varSortW y))
    {ctx₁ ctx₂ : List S}
    (σ : ∀ y : V ⊕ Fin ctx₁.length, MSTerm sig (ctxSort varSortW ctx₂) (ctxSort varSortV ctx₁ y))
    (env : ∀ i : Fin ctx₂.length, M.carrier (ctx₂[i]))
    (φ : MSBoundedFormula sig varSortV ctx₁) :
    (φ.mapSubst σ).Realize M ρ env ↔
      φ.Realize M (fun v ↦ (σ (.inl v)).eval M (envCombined ρ env))
        (fun i ↦ (σ (.inr i)).eval M (envCombined ρ env)) := by
  induction φ generalizing ctx₂ with
  | verum => rfl
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [MSBoundedFormula.mapSubst, MSBoundedFormula.Realize, MSTerm.eval_subst]
    have hfun : (fun x ↦ (σ x).eval M (envCombined ρ env)) =
        envCombined (fun v ↦ (σ (.inl v)).eval M (envCombined ρ env))
          (fun i ↦ (σ (.inr i)).eval M (envCombined ρ env)) := by
      funext x; cases x <;> rfl
    rw [hfun]
  | pred r args =>
    simp only [MSBoundedFormula.mapSubst, MSBoundedFormula.Realize]
    have hfun : (fun i ↦ ((args i).subst σ).eval M (envCombined ρ env)) =
        (fun i ↦ (args i).eval M (envCombined
          (fun v ↦ (σ (.inl v)).eval M (envCombined ρ env))
          (fun j ↦ (σ (.inr j)).eval M (envCombined ρ env)))) := by
      funext i
      rw [MSTerm.eval_subst]
      congr 1
      funext x
      cases x <;> rfl
    rw [hfun]
  | imp φ ψ ihφ ihψ =>
    simp only [MSBoundedFormula.mapSubst, MSBoundedFormula.Realize]
    rw [ihφ, ihψ]
  | and φ ψ ihφ ihψ =>
    simp only [MSBoundedFormula.mapSubst, MSBoundedFormula.Realize]
    rw [ihφ, ihψ]
  | all s φ ih =>
    simp only [MSBoundedFormula.mapSubst, MSBoundedFormula.Realize]
    have hEqA : ∀ a : M.carrier s,
        (φ.mapSubst (liftSub σ s)).Realize M ρ (envCons a env) ↔
          φ.Realize M (fun v ↦ (σ (.inl v)).eval M (envCombined ρ env))
            (envCons a (fun i ↦ (σ (.inr i)).eval M (envCombined ρ env))) := by
      intro a
      have hρ : (fun v ↦ (liftSub σ s (.inl v)).eval M (envCombined ρ (envCons a env))) =
          (fun v ↦ (σ (.inl v)).eval M (envCombined ρ env)) := by
        funext v; exact eval_shiftTerm M ρ env a (σ (.inl v))
      have henv : (fun i ↦ (liftSub σ s (.inr i)).eval M (envCombined ρ (envCons a env))) =
          envCons a (fun i ↦ (σ (.inr i)).eval M (envCombined ρ env)) := by
        funext ⟨i, hi⟩
        cases i with
        | zero => rfl
        | succ i => exact eval_shiftTerm M ρ env a (σ (.inr ⟨i, Nat.lt_of_succ_lt_succ hi⟩))
      simpa only [hρ, henv] using ih (liftSub σ s) (envCons a env)
    exact forall_congr' hEqA

/-- Substitute free variables `V` by terms over `W` in a formula with empty bound context. -/
public def MSBoundedFormula.substFree {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    (θ : ∀ x : V, MSTerm sig varSortW (varSortV x))
    (φ : MSBoundedFormula sig varSortV []) : MSBoundedFormula sig varSortW [] :=
  φ.mapSubst fun y ↦ match y with
    | .inl v => (θ v).toNilCtx
    | .inr i => Fin.elim0 i

/-- `substFree` on an equality formula of lifted terms. -/
@[simp]
public theorem MSBoundedFormula.substFree_equal {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    (θ : ∀ x : V, MSTerm sig varSortW (varSortV x))
    {s : S} (t₁ t₂ : MSTerm sig varSortV s) :
    (MSBoundedFormula.equal t₁.toNilCtx t₂.toNilCtx).substFree θ =
      .equal (t₁.subst θ).toNilCtx (t₂.subst θ).toNilCtx := by
  have haux : ∀ {s' : S} (t : MSTerm sig varSortV s'),
      t.toNilCtx.subst (fun y ↦ match y with
        | .inl v => (θ v).toNilCtx
        | .inr i => Fin.elim0 i) = (t.subst θ).toNilCtx := by
    intro s' t
    induction t with
    | var x => rfl
    | app f args ih =>
      simp only [MSTerm.toNilCtx, MSTerm.liftToCtx_app, MSTerm.subst_app_apply]
      congr 1; funext i; exact ih i
  simp only [MSBoundedFormula.substFree, MSBoundedFormula.mapSubst, haux]

/-- `substFree` on an implication. -/
@[simp]
public theorem MSBoundedFormula.substFree_imp {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    (θ : ∀ x : V, MSTerm sig varSortW (varSortV x))
    (φ ψ : MSBoundedFormula sig varSortV []) :
    (MSBoundedFormula.imp φ ψ).substFree θ = .imp (φ.substFree θ) (ψ.substFree θ) := by rfl

/-- Realization of `substFree`. -/
public theorem MSBoundedFormula.realize_substFree {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {W : Type w''}
    {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ y : W, M.carrier (varSortW y))
    (θ : ∀ x : V, MSTerm sig varSortW (varSortV x))
    (φ : MSBoundedFormula sig varSortV []) :
    (φ.substFree θ).Realize M ρ envNil ↔
      φ.Realize M (fun v ↦ (θ v).eval M ρ) envNil := by
  rw [MSBoundedFormula.substFree, MSBoundedFormula.realize_mapSubst]
  dsimp only
  have hρ : (fun v ↦ ((θ v).toNilCtx).eval M (envCombined ρ envNil)) =
      (fun v ↦ (θ v).eval M ρ) := by
    funext v; exact MSTerm.eval_liftToCtx M ρ envNil (θ v)
  have henv : (fun i : Fin ([] : List S).length ↦
      (Fin.elim0 i : MSTerm sig (ctxSort varSortW []) (([] : List S)[i])).eval M
        (envCombined ρ envNil)) = envNil := by
    funext i; exact Fin.elim0 i
  exact Eq.to_iff (congrArg₂ (fun r e ↦ φ.Realize M r e) hρ henv)

/-- Instantiate the outermost bound variable `0 : s` of
`φ : MSBoundedFormula sig varSort (s :: ctx)` with `t : MSTerm sig (ctxSort varSort ctx) s`. -/
public def MSBoundedFormula.instantiate1 {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S} {s : S}
    (φ : MSBoundedFormula sig varSort (s :: ctx))
    (t : MSTerm sig (ctxSort varSort ctx) s) :
    MSBoundedFormula sig varSort ctx :=
  φ.mapSubst (ctx₁ := s :: ctx) (ctx₂ := ctx) fun y ↦ match y with
    | .inl v => MSTerm.var (varSort := ctxSort varSort ctx) (Sum.inl v)
    | .inr ⟨0, _⟩ => t
    | .inr ⟨i + 1, h⟩ =>
      MSTerm.var (varSort := ctxSort varSort ctx) (Sum.inr ⟨i, Nat.lt_of_succ_lt_succ h⟩)

/-- `instantiate1` on an implication. -/
@[simp]
public theorem MSBoundedFormula.instantiate1_imp {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S} {s : S}
    (φ ψ : MSBoundedFormula sig varSort (s :: ctx))
    (t : MSTerm sig (ctxSort varSort ctx) s) :
    (MSBoundedFormula.imp φ ψ).instantiate1 t = .imp (φ.instantiate1 t) (ψ.instantiate1 t) := by
  rfl

/-- `instantiate1` on a conjunction. -/
@[simp]
public theorem MSBoundedFormula.instantiate1_and {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S} {s : S}
    (φ ψ : MSBoundedFormula sig varSort (s :: ctx))
    (t : MSTerm sig (ctxSort varSort ctx) s) :
    (MSBoundedFormula.and φ ψ).instantiate1 t = .and (φ.instantiate1 t) (ψ.instantiate1 t) := by
  rfl

/-- `instantiate1` on `.verum`. -/
@[simp]
public theorem MSBoundedFormula.instantiate1_verum {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S} {s : S}
    (t : MSTerm sig (ctxSort varSort ctx) s) :
    (MSBoundedFormula.verum (sig := sig) (varSort := varSort) (ctx := s :: ctx)).instantiate1 t =
      .verum := by
  rfl

/-- `instantiate1` on `.equal` in singleton bound context `[s]`. -/
public theorem MSBoundedFormula.instantiate1_equal {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {sig : MSSig S Sym Pred} {varSort : V → S} {s s' : S}
    (t₁ t₂ : MSTerm sig (ctxSort varSort [s]) s') (u : MSTerm sig varSort s) :
    (MSBoundedFormula.equal t₁ t₂).instantiate1 u.toNilCtx =
      .equal
        (t₁.subst fun y ↦ match y with
          | .inl v => MSTerm.var (varSort := ctxSort varSort []) (Sum.inl v)
          | .inr ⟨0, _⟩ => u.toNilCtx)
        (t₂.subst fun y ↦ match y with
          | .inl v => MSTerm.var (varSort := ctxSort varSort []) (Sum.inl v)
          | .inr ⟨0, _⟩ => u.toNilCtx) := by
  simp only [MSBoundedFormula.instantiate1, MSBoundedFormula.mapSubst]
  congr 1 <;> congr 1 <;> (funext y; rcases y with v | ⟨i, hi⟩)
  all_goals first
    | rfl
    | cases i with
      | zero => rfl
      | succ j => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero j)

/-- Realization of `instantiate1`. -/
public theorem MSBoundedFormula.realize_instantiate1 {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S} {s : S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x))
    (env : ∀ i : Fin ctx.length, M.carrier (ctx[i]))
    (φ : MSBoundedFormula sig varSort (s :: ctx))
    (t : MSTerm sig (ctxSort varSort ctx) s) :
    (φ.instantiate1 t).Realize M ρ env ↔
      φ.Realize M ρ (envCons (t.eval M (envCombined ρ env)) env) := by
  let σ : ∀ y : V ⊕ Fin (s :: ctx).length,
      MSTerm sig (ctxSort varSort ctx) (ctxSort varSort (s :: ctx) y) := fun y ↦ match y with
    | .inl v => MSTerm.var (varSort := ctxSort varSort ctx) (Sum.inl v)
    | .inr ⟨0, _⟩ => t
    | .inr ⟨j + 1, h⟩ =>
      MSTerm.var (varSort := ctxSort varSort ctx) (Sum.inr ⟨j, Nat.lt_of_succ_lt_succ h⟩)
  change (φ.mapSubst σ).Realize M ρ env ↔ _
  rw [MSBoundedFormula.realize_mapSubst]
  have henv : (fun i : Fin (s :: ctx).length ↦ (σ (.inr i)).eval M (envCombined ρ env)) =
      envCons (t.eval M (envCombined ρ env)) env := by
    funext ⟨i, hi⟩; cases i <;> rfl
  exact Eq.to_iff (congrArg (fun e ↦ φ.Realize M ρ e) henv)

/-- Lift a formula in empty free-variable context (`Empty.elim`) into any free-variable context. -/
public def MSBoundedFormula.liftEmpty {S : Type u} {Sym : Type v} {Pred : Type p} {W : Type w}
    {sig : MSSig S Sym Pred} {varSortW : W → S} {ctx : List S}
    (φ : MSBoundedFormula sig Empty.elim ctx) : MSBoundedFormula sig varSortW ctx :=
  φ.mapSubst (varSortV := Empty.elim) (varSortW := varSortW) fun y ↦ match y with
    | .inl v => v.elim
    | .inr i => MSTerm.var (varSort := ctxSort varSortW ctx) (Sum.inr i)

/-- Realization of `liftEmpty`. -/
public theorem MSBoundedFormula.realize_liftEmpty {S : Type u} {Sym : Type v} {Pred : Type p}
    {W : Type w'} {sig : MSSig S Sym Pred} {varSortW : W → S} {ctx : List S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : W, M.carrier (varSortW x))
    (env : ∀ i : Fin ctx.length, M.carrier (ctx[i]))
    (φ : MSBoundedFormula sig Empty.elim ctx) :
    (φ.liftEmpty (varSortW := varSortW)).Realize M ρ env ↔
      φ.Realize M (fun v : Empty ↦ v.elim) env := by
  rw [MSBoundedFormula.liftEmpty, MSBoundedFormula.realize_mapSubst]
  dsimp only
  have hρ : (fun v : Empty ↦
      (v.elim : MSTerm sig (ctxSort varSortW ctx) (Empty.elim v)).eval M (envCombined ρ env)) =
      (fun v : Empty ↦ v.elim) := by
    funext v; exact v.elim
  exact Eq.to_iff (congrArg (fun r ↦ φ.Realize M r env) hρ)

/-- Apply a unary predicate `P : MSUnaryPred sig k` to a term `t : MSTerm sig varSort k`
(producing a formula in empty bound context over `varSort`). -/
public def MSUnaryPred.applyTerm {S : Type u} {Sym : Type v} {Pred : Type p} {W : Type w}
    {sig : MSSig S Sym Pred} {varSort : W → S} {k : S}
    (P : MSUnaryPred sig k) (t : MSTerm sig varSort k) :
    MSBoundedFormula sig varSort [] :=
  (P.liftEmpty (varSortW := varSort)).instantiate1 t.toNilCtx

/-- Apply a unary predicate `P : MSUnaryPred sig k` to a term in a bound context `ctx`. -/
public def MSUnaryPred.applyCtxTerm {S : Type u} {Sym : Type v} {Pred : Type p}
    {sig : MSSig S Sym Pred} {ctx : List S} {k : S}
    (P : MSUnaryPred sig k) (t : MSTerm sig (ctxSort Empty.elim ctx) k) :
    MSBoundedFormula sig Empty.elim ctx :=
  P.mapSubst fun y ↦ match y with
    | .inl v => v.elim
    | .inr ⟨0, _⟩ => t

/-- Realization of `MSUnaryPred.applyTerm`. -/
public theorem MSUnaryPred.realize_applyTerm {S : Type u} {Sym : Type v} {Pred : Type p}
    {W : Type w'} {sig : MSSig S Sym Pred} {varSort : W → S} {k : S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : W, M.carrier (varSort x))
    (P : MSUnaryPred sig k) (t : MSTerm sig varSort k) :
    (P.applyTerm t).Realize M ρ envNil ↔
      P.Realize M (fun v : Empty ↦ v.elim) (envCons (t.eval M ρ) envNil) := by
  rw [MSUnaryPred.applyTerm, MSBoundedFormula.realize_instantiate1,
    MSBoundedFormula.realize_liftEmpty, MSTerm.eval_liftToCtx]

private theorem mapSubst_comp_empty {S : Type u} {Sym : Type v} {Pred : Type p}
    {W₂ : Type w} {W₃ : Type w'} {sig : MSSig S Sym Pred}
    {varSort₂ : W₂ → S} {varSort₃ : W₃ → S} {ctx₁ ctx₂ ctx₃ : List S}
    (σ₁ : ∀ y : Empty ⊕ Fin ctx₁.length,
      MSTerm sig (ctxSort varSort₂ ctx₂) (ctxSort Empty.elim ctx₁ y))
    (σ₂ : ∀ y : W₂ ⊕ Fin ctx₂.length,
      MSTerm sig (ctxSort varSort₃ ctx₃) (ctxSort varSort₂ ctx₂ y))
    (φ : MSBoundedFormula sig Empty.elim ctx₁) :
    (φ.mapSubst σ₁).mapSubst σ₂ = φ.mapSubst (fun y ↦ (σ₁ y).subst σ₂) := by
  induction φ generalizing ctx₂ ctx₃ with
  | verum => rfl
  | falsum => rfl
  | equal _ _ => simp only [MSBoundedFormula.mapSubst, MSTerm.subst_comp]
  | pred _ _ =>
    simp only [MSBoundedFormula.mapSubst]
    congr 1; funext i; exact MSTerm.subst_comp _ _ _
  | imp _ _ ihφ ihψ => simp only [MSBoundedFormula.mapSubst]; rw [ihφ, ihψ]
  | and _ _ ihφ ihψ => simp only [MSBoundedFormula.mapSubst]; rw [ihφ, ihψ]
  | all s' _ ih =>
    simp only [MSBoundedFormula.mapSubst]
    congr 1; rw [ih]; congr 1; funext y
    rcases y with v | ⟨i, hi⟩
    · exact v.elim
    · cases i with
      | zero => rfl
      | succ i =>
        simp only [liftSub]
        refine Eq.trans (MSTerm.subst_comp _ _ _) (Eq.trans ?_ (MSTerm.subst_comp _ _ _).symm)
        congr 1; funext z
        rcases z with w | ⟨j, hj⟩ <;> rfl

/-- `instantiate1` commutes with `applyCtxTerm` on the outermost bound variable. -/
public theorem MSUnaryPred.instantiate1_applyCtxTerm {S : Type u} {Sym : Type v}
    {Pred : Type p} {sig : MSSig S Sym Pred} {ctx : List S} {s k : S}
    (P : MSUnaryPred sig k)
    (t : MSTerm sig (ctxSort Empty.elim (s :: ctx)) k)
    (u : MSTerm sig (ctxSort Empty.elim ctx) s) :
    (P.applyCtxTerm t).instantiate1 u =
      P.applyCtxTerm (t.subst fun y ↦ match y with
        | .inl v => v.elim
        | .inr ⟨0, _⟩ => u
        | .inr ⟨i + 1, h⟩ =>
          MSTerm.var (varSort := ctxSort Empty.elim ctx)
            (Sum.inr ⟨i, Nat.lt_of_succ_lt_succ h⟩)) := by
  simp only [MSUnaryPred.applyCtxTerm, MSBoundedFormula.instantiate1]
  rw [mapSubst_comp_empty]
  congr 1
  funext y
  rcases y with v | ⟨i, hi⟩
  · exact v.elim
  · cases i with
    | zero =>
      dsimp only
      congr 1
      funext z
      rcases z with v | ⟨j, hj⟩
      · exact v.elim
      · cases j <;> rfl
    | succ i => simp at hi

/-- For `ctx = []`, `applyCtxTerm` on `t.toNilCtx` equals `applyTerm`. -/
public theorem MSUnaryPred.applyCtxTerm_nil_eq_applyTerm {S : Type u} {Sym : Type v}
    {Pred : Type p} {sig : MSSig S Sym Pred} {k : S}
    (P : MSUnaryPred sig k) (t : MSTerm sig Empty.elim k) :
    P.applyCtxTerm t.toNilCtx = P.applyTerm t := by
  simp only [MSUnaryPred.applyTerm, MSUnaryPred.applyCtxTerm, MSBoundedFormula.liftEmpty,
    MSBoundedFormula.instantiate1]
  rw [mapSubst_comp_empty]
  congr 1
  funext y
  rcases y with v | ⟨i, hi⟩
  · exact v.elim
  · cases i with
    | zero => rfl
    | succ i => simp at hi

/-- Applying a unary equality predicate `t₁ = t₂` to `u` substitutes `u` for bound variable `0`. -/
public theorem MSUnaryPred.applyTerm_equal {S : Type u} {Sym : Type v} {Pred : Type p}
    {W : Type w} {sig : MSSig S Sym Pred} {varSort : W → S} {k s : S}
    (t₁ t₂ : MSTerm sig (ctxSort Empty.elim [k]) s) (u : MSTerm sig varSort k) :
    MSUnaryPred.applyTerm (sig := sig) (k := k) (MSBoundedFormula.equal t₁ t₂) u =
      .equal
        (t₁.subst fun y ↦ match y with | .inl v => v.elim | .inr ⟨0, _⟩ => u.toNilCtx)
        (t₂.subst fun y ↦ match y with | .inl v => v.elim | .inr ⟨0, _⟩ => u.toNilCtx) := by
  simp only [MSUnaryPred.applyTerm, MSBoundedFormula.liftEmpty, MSBoundedFormula.instantiate1]
  rw [mapSubst_comp_empty]
  simp only [MSBoundedFormula.mapSubst]
  congr 1 <;> congr 1 <;> (funext y; rcases y with v | ⟨i, hi⟩)
  all_goals first
    | exact v.elim
    | cases i with
      | zero => rfl
      | succ j => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero j)

/-- Applying the unary equality predicate `(fun y ↦ y = u)` to `t` yields `t = u`. -/
public theorem MSUnaryPred.applyTerm_equal_var_lift {S : Type u} {Sym : Type v} {Pred : Type p}
    {sig : MSSig S Sym Pred} {k : S} (t u : MSTerm sig Empty.elim k) :
    MSUnaryPred.applyTerm (sig := sig) (k := k)
      (MSBoundedFormula.equal
        (MSTerm.var (varSort := ctxSort Empty.elim [k]) (Sum.inr ⟨0, Nat.zero_lt_succ 0⟩))
        (u.liftToCtx (ctx := [k])))
      t = .equal t.toNilCtx u.toNilCtx := by
  rw [MSUnaryPred.applyTerm_equal, MSTerm.subst_var_apply]
  congr 1
  have hLift : ∀ {s' : S} (m : MSTerm sig Empty.elim s')
      (σ : ∀ y : Empty ⊕ Fin [k].length,
        MSTerm sig (ctxSort Empty.elim []) (ctxSort Empty.elim [k] y)),
      (m.liftToCtx (ctx := [k])).subst σ = m.toNilCtx := by
    intro s' m σ
    induction m with
    | var x => exact x.elim
    | app f args ih =>
      simp only [MSTerm.toNilCtx, MSTerm.liftToCtx_app, MSTerm.subst_app_apply] at ih ⊢
      congr 1; funext i; exact ih i
  exact hLift u _

/-- Wrap a list of universal quantifiers around a formula: `allList ds φ` binds `ds` from the
head of the context outward. -/
public def MSBoundedFormula.allList {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w}
    {sig : MSSig S Sym Pred} {varSort : V → S} :
    (ds : List S) → {ctx : List S} →
    MSBoundedFormula sig varSort (ds ++ ctx) → MSBoundedFormula sig varSort ctx
  | [], _, φ => φ
  | s :: ds, _, φ => MSBoundedFormula.allList ds (.all s φ)

/-- `allList` on a singleton sort list is a single universal quantifier. -/
@[simp]
public theorem MSBoundedFormula.allList_singleton {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S} (s : S)
    (φ : MSBoundedFormula sig varSort (s :: ctx)) :
    MSBoundedFormula.allList [s] φ = .all s φ := by rfl

/-- Conjunction of a list of formulas (empty list is `verum`). -/
public def MSBoundedFormula.andList {S : Type u} {Sym : Type v} {Pred : Type p} {V : Type w}
    {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S} :
    List (MSBoundedFormula sig varSort ctx) → MSBoundedFormula sig varSort ctx
  | [] => .verum
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (MSBoundedFormula.andList (ψ :: rest))

/-- `andList` on a singleton formula list is the formula itself. -/
@[simp]
public theorem MSBoundedFormula.andList_singleton {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {sig : MSSig S Sym Pred} {varSort : V → S} {ctx : List S}
    (φ : MSBoundedFormula sig varSort ctx) : MSBoundedFormula.andList [φ] = φ := by rfl

/-- `andList` distributes across `mapSubst`. -/
public theorem MSBoundedFormula.mapSubst_andList {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'} {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    {ctx₁ ctx₂ : List S}
    (σ : ∀ y : V ⊕ Fin ctx₁.length, MSTerm sig (ctxSort varSortW ctx₂) (ctxSort varSortV ctx₁ y))
    (fs : List (MSBoundedFormula sig varSortV ctx₁)) :
    (MSBoundedFormula.andList fs).mapSubst σ =
      MSBoundedFormula.andList (fs.map (fun φ ↦ φ.mapSubst σ)) := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
    cases rest with
    | nil => rfl
    | cons ψ tail =>
      simp only [MSBoundedFormula.andList, List.map_cons, MSBoundedFormula.mapSubst] at ih ⊢
      congr 1

/-- `mapSubst` on an implication. -/
@[simp]
public theorem MSBoundedFormula.mapSubst_imp {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w} {W : Type w'} {sig : MSSig S Sym Pred} {varSortV : V → S} {varSortW : W → S}
    {ctx₁ ctx₂ : List S}
    (σ : ∀ y : V ⊕ Fin ctx₁.length, MSTerm sig (ctxSort varSortW ctx₂) (ctxSort varSortV ctx₁ y))
    (φ ψ : MSBoundedFormula sig varSortV ctx₁) :
    (MSBoundedFormula.imp φ ψ).mapSubst σ = .imp (φ.mapSubst σ) (ψ.mapSubst σ) := by rfl

/-- `mapSubst` on a `applyCtxTerm` unary predicate application over `Empty`. -/
public theorem MSUnaryPred.mapSubst_applyCtxTerm {S : Type u} {Sym : Type v} {Pred : Type p}
    {sig : MSSig S Sym Pred} {ctx₁ ctx₂ : List S} {k : S} (P : MSUnaryPred sig k)
    (σ : ∀ y : Empty ⊕ Fin ctx₁.length,
      MSTerm sig (ctxSort Empty.elim ctx₂) (ctxSort Empty.elim ctx₁ y))
    (t : MSTerm sig (ctxSort Empty.elim ctx₁) k) :
    (P.applyCtxTerm t).mapSubst σ = P.applyCtxTerm (t.subst σ) := by
  simp only [MSUnaryPred.applyCtxTerm]
  rw [mapSubst_comp_empty]
  congr 1
  funext y
  rcases y with v | ⟨i, hi⟩
  · exact v.elim
  · cases i with
    | zero => rfl
    | succ i => simp at hi

/-- Realization of `andList`: holds iff every formula in the list is realized. -/
public theorem MSBoundedFormula.realize_andList {S : Type u} {Sym : Type v} {Pred : Type p}
    {V : Type w'} {sig : MSSig S Sym Pred} {varSort : V → S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ x : V, M.carrier (varSort x))
    {ctx : List S} (env : ∀ i : Fin ctx.length, M.carrier (ctx[i]))
    (fs : List (MSBoundedFormula sig varSort ctx)) :
    (MSBoundedFormula.andList fs).Realize M ρ env ↔
      ∀ φ ∈ fs, φ.Realize M ρ env := by
  induction fs with
  | nil => simp [MSBoundedFormula.andList]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [MSBoundedFormula.andList]
    | cons ψ tail =>
      simp only [MSBoundedFormula.andList, MSBoundedFormula.realize_and, List.mem_cons,
        forall_eq_or_imp]
      rw [ih]
      simp

/-- `andList` distributes across `instantiate1`. -/
public theorem MSBoundedFormula.instantiate1_andList {S : Type u} {Sym : Type v}
    {Pred : Type p} {V : Type w} {sig : MSSig S Sym Pred} {varSort : V → S}
    {ctx : List S} {s : S}
    (fs : List (MSBoundedFormula sig varSort (s :: ctx)))
    (t : MSTerm sig (ctxSort varSort ctx) s) :
    (MSBoundedFormula.andList fs).instantiate1 t =
      MSBoundedFormula.andList (fs.map (fun φ ↦ φ.instantiate1 t)) := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
    cases rest with
    | nil => rfl
    | cons ψ tail =>
      simp only [MSBoundedFormula.andList, List.map_cons, MSBoundedFormula.instantiate1,
        MSBoundedFormula.mapSubst] at ih ⊢
      congr 1

/-! ### Syntactic many-sorted first-order provability (`MSFOLProvable`) -/

/-- Extend a variable sort assignment `varSort : W → S` with one fresh variable `none : s`. -/
public abbrev extendVarSort {S : Type u} {W : Type w} (s : S) (varSort : W → S) : Option W → S
  | none => s
  | some w => varSort w

/-- Open the outermost bound variable `0 : s` of a formula in context `[s]` into the fresh free
variable `none : Option W`. -/
public def MSBoundedFormula.openVar0 {S : Type u} {Sym : Type v} {Pred : Type p} {W : Type w}
    {sig : MSSig S Sym Pred} {varSort : W → S} {s : S}
    (φ : MSBoundedFormula sig varSort [s]) : MSBoundedFormula sig (extendVarSort s varSort) [] :=
  φ.mapSubst (ctx₁ := [s]) (ctx₂ := []) fun y ↦ match y with
    | .inl w => MSTerm.var (varSort := ctxSort (extendVarSort s varSort) []) (Sum.inl (some w))
    | .inr ⟨0, _⟩ => MSTerm.var (varSort := ctxSort (extendVarSort s varSort) []) (Sum.inl none)

/-- `openVar0` distributes over implication. -/
@[simp]
public theorem MSBoundedFormula.openVar0_imp {S : Type u} {Sym : Type v} {Pred : Type p}
    {W : Type w} {sig : MSSig S Sym Pred} {varSort : W → S} {s : S}
    (φ ψ : MSBoundedFormula sig varSort [s]) :
    (MSBoundedFormula.imp φ ψ).openVar0 = .imp φ.openVar0 ψ.openVar0 := by rfl

/-- Opening the sole bound variable of `P.applyCtxTerm t` yields `P.applyTerm u`. -/
public theorem MSUnaryPred.openVar0_applyCtxTerm {S : Type u} {Sym : Type v} {Pred : Type p}
    {sig : MSSig S Sym Pred} {s₀ k : S} (P : MSUnaryPred sig k)
    (t : MSTerm sig (ctxSort Empty.elim [s₀]) k) (u : MSTerm sig (extendVarSort s₀ Empty.elim) k)
    (htu : t.subst (fun y ↦ match y with
        | .inl v => v.elim
        | .inr ⟨0, _⟩ => MSTerm.var (varSort := ctxSort (extendVarSort s₀ Empty.elim) [])
            (Sum.inl none)) = u.toNilCtx) :
    (P.applyCtxTerm t).openVar0 = P.applyTerm u := by
  simp only [MSBoundedFormula.openVar0, MSUnaryPred.applyCtxTerm, MSUnaryPred.applyTerm,
    MSBoundedFormula.liftEmpty, MSBoundedFormula.instantiate1]
  rw [mapSubst_comp_empty, mapSubst_comp_empty]
  congr 1; funext y; rcases y with v | ⟨i, hi⟩
  · exact v.elim
  · cases i with
    | zero =>
      dsimp only [MSTerm.subst_var_apply]
      rw [← htu]
      congr 1; funext z; rcases z with v | ⟨j, hj⟩
      · exact v.elim
      · cases j with
        | zero => rfl
        | succ m => exact absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero m)
    | succ i => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)

/-- Realization of `openVar0` corresponds to extending the bound environment with `a`. -/
public theorem MSBoundedFormula.realize_openVar0 {S : Type u} {Sym : Type v} {Pred : Type p}
    {W : Type w'} {sig : MSSig S Sym Pred} {varSort : W → S} {s : S}
    (M : MSAlgebra.{u, v, p, w} sig) (ρ : ∀ y : W, M.carrier (varSort y)) (a : M.carrier s)
    (φ : MSBoundedFormula sig varSort [s]) :
    φ.openVar0.Realize M (fun y : Option W ↦ match y with | none => a | some w => ρ w) envNil ↔
      φ.Realize M ρ (envCons a envNil) := by
  rw [MSBoundedFormula.openVar0, MSBoundedFormula.realize_mapSubst]
  apply Eq.to_iff
  congr 1
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ i => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero i)

/-- Syntactic many-sorted first-order deduction `Γ ⊢ φ` over open assumption base `Γ` in free
variable context `varSort : W → S`. Every rule is sound with respect to Tarski semantics
(`MSFOLProvable.sound`). -/
public inductive MSFOLProvable {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {sig : MSSig S Sym Pred} (Γ : Set (MSOpenAxiom sig Var)) :
    {W : Type w'} → (varSort : W → S) → MSBoundedFormula sig varSort [] → Prop where
  | instAxiom {W : Type w'} {varSort : W → S} {ax : MSOpenAxiom sig Var} (hax : ax ∈ Γ)
      (θ : ∀ x : Var, MSTerm sig varSort (ax.varSort x)) :
      MSFOLProvable Γ varSort (ax.body.substFree θ)
  | verumIntro {W : Type w'} {varSort : W → S} : MSFOLProvable Γ varSort .verum
  | impK {W : Type w'} {varSort : W → S} {φ ψ : MSBoundedFormula sig varSort []} :
      MSFOLProvable Γ varSort (.imp φ (.imp ψ φ))
  | impS {W : Type w'} {varSort : W → S} {φ ψ χ : MSBoundedFormula sig varSort []} :
      MSFOLProvable Γ varSort (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | mp {W : Type w'} {varSort : W → S} {φ ψ : MSBoundedFormula sig varSort []}
      (himp : MSFOLProvable Γ varSort (.imp φ ψ)) (hφ : MSFOLProvable Γ varSort φ) :
      MSFOLProvable Γ varSort ψ
  | andIntro {W : Type w'} {varSort : W → S} {φ ψ : MSBoundedFormula sig varSort []}
      (hφ : MSFOLProvable Γ varSort φ) (hψ : MSFOLProvable Γ varSort ψ) :
      MSFOLProvable Γ varSort (.and φ ψ)
  | andLeft {W : Type w'} {varSort : W → S} {φ ψ : MSBoundedFormula sig varSort []}
      (h : MSFOLProvable Γ varSort (.and φ ψ)) : MSFOLProvable Γ varSort φ
  | andRight {W : Type w'} {varSort : W → S} {φ ψ : MSBoundedFormula sig varSort []}
      (h : MSFOLProvable Γ varSort (.and φ ψ)) : MSFOLProvable Γ varSort ψ
  | allGen {W : Type w'} {varSort : W → S} {s : S} {φ : MSBoundedFormula sig varSort [s]}
      (h : MSFOLProvable Γ (extendVarSort s varSort) φ.openVar0) :
      MSFOLProvable Γ varSort (.all s φ)
  | allElim {W : Type w'} {varSort : W → S} {s : S} {φ : MSBoundedFormula sig varSort [s]}
      (hall : MSFOLProvable Γ varSort (.all s φ)) (t : MSTerm sig varSort s) :
      MSFOLProvable Γ varSort (φ.instantiate1 t.toNilCtx)
  | eqRefl {W : Type w'} {varSort : W → S} {s : S} (t : MSTerm sig varSort s) :
      MSFOLProvable Γ varSort (.equal t.toNilCtx t.toNilCtx)
  | eqSymm {W : Type w'} {varSort : W → S} {s : S} {t₁ t₂ : MSTerm sig varSort s}
      (h : MSFOLProvable Γ varSort (.equal t₁.toNilCtx t₂.toNilCtx)) :
      MSFOLProvable Γ varSort (.equal t₂.toNilCtx t₁.toNilCtx)
  | eqTrans {W : Type w'} {varSort : W → S} {s : S} {t₁ t₂ t₃ : MSTerm sig varSort s}
      (h₁ : MSFOLProvable Γ varSort (.equal t₁.toNilCtx t₂.toNilCtx))
      (h₂ : MSFOLProvable Γ varSort (.equal t₂.toNilCtx t₃.toNilCtx)) :
      MSFOLProvable Γ varSort (.equal t₁.toNilCtx t₃.toNilCtx)
  | eqCongFunc {W : Type w'} {varSort : W → S} (f : Sym)
      {args₁ args₂ : ∀ i : Fin (sig.dom f).length, MSTerm sig varSort ((sig.dom f)[i])}
      (h : ∀ i, MSFOLProvable Γ varSort (.equal (args₁ i).toNilCtx (args₂ i).toNilCtx)) :
      MSFOLProvable Γ varSort (.equal (MSTerm.app f args₁).toNilCtx (MSTerm.app f args₂).toNilCtx)
  | eqSubst {W : Type w'} {varSort : W → S} {k : S} (P : MSUnaryPred sig k)
      {t₁ t₂ : MSTerm sig varSort k}
      (heq : MSFOLProvable Γ varSort (.equal t₁.toNilCtx t₂.toNilCtx))
      (hP : MSFOLProvable Γ varSort (P.applyTerm t₁)) :
      MSFOLProvable Γ varSort (P.applyTerm t₂)
  | eqSubstImp {W : Type w'} {varSort : W → S} {k : S}
      (φ : MSBoundedFormula sig varSort [k]) (t₁ t₂ : MSTerm sig varSort k) :
      MSFOLProvable Γ varSort (.imp (.equal t₁.toNilCtx t₂.toNilCtx)
        (.imp (φ.instantiate1 t₁.toNilCtx) (φ.instantiate1 t₂.toNilCtx)))

/-- Derived implication swap: from `Γ ⊢ φ → ψ → χ` and `Γ ⊢ ψ`, derive `Γ ⊢ φ → χ`. -/
public theorem MSFOLProvable.impSwap {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {sig : MSSig S Sym Pred}
    {Γ : Set (MSOpenAxiom sig Var)} {varSort : W → S}
    {φ ψ χ : MSBoundedFormula sig varSort []}
    (h₁ : MSFOLProvable Γ varSort (.imp φ (.imp ψ χ))) (h₂ : MSFOLProvable Γ varSort ψ) :
    MSFOLProvable Γ varSort (.imp φ χ) :=
  .mp (.mp .impS h₁) (.mp .impK h₂)

/-- Monotonicity of `MSFOLProvable` under inclusion of assumption bases. -/
public theorem MSFOLProvable.mono {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {sig : MSSig S Sym Pred}
    {Γ₁ Γ₂ : Set (MSOpenAxiom sig Var)} (hsub : Γ₁ ⊆ Γ₂) {varSort : W → S}
    {φ : MSBoundedFormula sig varSort []} (h : MSFOLProvable Γ₁ varSort φ) :
    MSFOLProvable Γ₂ varSort φ := by
  induction h with
  | instAxiom hax θ => exact .instAxiom (hsub hax) θ
  | verumIntro => exact .verumIntro
  | impK => exact .impK
  | impS => exact .impS
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | allGen _ ih => exact .allGen ih
  | allElim _ t ih => exact .allElim ih t
  | eqRefl t => exact .eqRefl t
  | eqSymm _ ih => exact .eqSymm ih
  | eqTrans _ _ ih₁ ih₂ => exact .eqTrans ih₁ ih₂
  | eqCongFunc f _ ih => exact .eqCongFunc f ih
  | eqSubst P _ _ ih₁ ih₂ => exact .eqSubst P ih₁ ih₂
  | eqSubstImp φ t₁ t₂ => exact .eqSubstImp φ t₁ t₂

/-- Soundness of syntactic many-sorted FOL deduction with respect to Tarski models. -/
public theorem MSFOLProvable.sound {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w'} {W : Type w''} {sig : MSSig S Sym Pred}
    {Γ : Set (MSOpenAxiom sig Var)} {varSort : W → S}
    {φ : MSBoundedFormula sig varSort []} (h : MSFOLProvable Γ varSort φ)
    (M : MSAlgebra.{u, v, p, w} sig) (hM : M.SatisfiesTheory Γ)
    (ρ : ∀ y : W, M.carrier (varSort y)) :
    φ.Realize M ρ envNil := by
  revert ρ
  induction h with
  | instAxiom hax θ =>
    intro ρ; rw [MSBoundedFormula.realize_substFree]; exact hM _ hax (fun x ↦ (θ x).eval M ρ)
  | verumIntro => intro _; trivial
  | impK => intro _ h _; exact h
  | impS => intro _ h₁ h₂ h₃; exact h₁ h₃ (h₂ h₃)
  | mp _ _ ih₁ ih₂ => intro ρ; exact ih₁ ρ (ih₂ ρ)
  | andIntro _ _ ih₁ ih₂ => intro ρ; exact ⟨ih₁ ρ, ih₂ ρ⟩
  | andLeft _ ih => intro ρ; exact (ih ρ).1
  | andRight _ ih => intro ρ; exact (ih ρ).2
  | allGen _ ih =>
    intro ρ a; exact (MSBoundedFormula.realize_openVar0 M ρ a _).mp (ih _)
  | allElim _ t ih =>
    intro ρ; rw [MSBoundedFormula.realize_instantiate1]
    exact ih ρ (t.toNilCtx.eval M (envCombined ρ envNil))
  | eqRefl _ => intro _; rfl
  | eqSymm _ ih => intro ρ; exact (ih ρ).symm
  | eqTrans _ _ ih₁ ih₂ => intro ρ; exact (ih₁ ρ).trans (ih₂ ρ)
  | eqCongFunc f _ ih =>
    intro ρ
    simp only [MSBoundedFormula.Realize] at ih ⊢
    rw [MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx, MSTerm.eval_app, MSTerm.eval_app]
    congr 1; funext i
    have hi := ih i ρ; rw [MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx] at hi; exact hi
  | eqSubst P _ _ ih₁ ih₂ =>
    intro ρ
    have h1 := ih₁ ρ; simp only [MSBoundedFormula.Realize] at h1
    rw [MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx] at h1
    have h2 := ih₂ ρ; rw [MSUnaryPred.realize_applyTerm] at h2 ⊢; rwa [← h1]
  | eqSubstImp φ t₁ t₂ =>
    intro ρ heq hφ
    rw [MSBoundedFormula.realize_equal, MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx] at heq
    rw [MSBoundedFormula.realize_instantiate1, MSTerm.eval_liftToCtx] at hφ ⊢
    rwa [← heq]

/-- Prove a conjunction list in `MSFOLProvable` from proofs of its elements. -/
public theorem MSFOLProvable.andListIntro {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {sig : MSSig S Sym Pred}
    {Γ : Set (MSOpenAxiom sig Var)} {varSort : W → S}
    {fs : List (MSBoundedFormula sig varSort [])}
    (h : ∀ φ ∈ fs, MSFOLProvable Γ varSort φ) :
    MSFOLProvable Γ varSort (MSBoundedFormula.andList fs) := by
  induction fs with
  | nil => exact .verumIntro
  | cons φ rest ih =>
    cases rest with
    | nil => exact h φ (by simp)
    | cons ψ tail =>
      exact .andIntro (h φ (by simp)) (ih fun χ hχ ↦ h χ (by simp [hχ]))

/-- Substitution mapping bound variables `0, ..., n - 1` of context `ds` to closed terms `ts`. -/
@[expose]
public def substClosedArgs {S : Type u} {Sym : Type v} {Pred : Type p}
    {sig : MSSig S Sym Pred} {ds : List S}
    (ts : ∀ i : Fin ds.length, MSTerm sig Empty.elim (ds[i])) :
    ∀ y : Empty ⊕ Fin ds.length, MSTerm sig (ctxSort Empty.elim []) (ctxSort Empty.elim ds y)
  | .inl v => v.elim
  | .inr i => (ts i).toNilCtx

/-- Eliminate a block of universal quantifiers `allList ds φ` using closed terms `ts`. -/
public theorem MSFOLProvable.allListElim {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {sig : MSSig S Sym Pred} {Γ : Set (MSOpenAxiom sig Var)} :
    ∀ {ds : List S} {φ : MSBoundedFormula sig Empty.elim (ds ++ [])}
      (_ : MSFOLProvable Γ Empty.elim (MSBoundedFormula.allList ds φ))
      (ts : ∀ i : Fin (ds ++ []).length, MSTerm sig Empty.elim ((ds ++ [])[i])),
      MSFOLProvable Γ Empty.elim (φ.mapSubst (substClosedArgs ts))
  | [], φ, h, ts => by
    have hid : ∀ {ctx : List S} (ψ : MSBoundedFormula sig Empty.elim ctx),
        ψ.mapSubst (fun y ↦ MSTerm.var y) = ψ := by
      intro ctx ψ
      induction ψ with
      | verum => rfl
      | falsum => rfl
      | equal t₁ t₂ => simp [MSBoundedFormula.mapSubst]
      | pred r args =>
        simp only [MSBoundedFormula.mapSubst]
        congr 1; funext i; exact MSTerm.subst_var _
      | imp _ _ ih₁ ih₂ => simp [MSBoundedFormula.mapSubst, ih₁, ih₂]
      | and _ _ ih₁ ih₂ => simp [MSBoundedFormula.mapSubst, ih₁, ih₂]
      | @all ctx' s' _ ih =>
        simp only [MSBoundedFormula.mapSubst]
        congr 1
        have hlift : liftSub (sig := sig) (varSortV := Empty.elim) (varSortW := Empty.elim)
            (ctx₁ := ctx') (ctx₂ := ctx') (fun y ↦ MSTerm.var y) s' = fun y ↦ MSTerm.var y := by
          funext y
          rcases y with v | ⟨i, hi⟩
          · exact v.elim
          · cases i <;> rfl
        rw [hlift, ih]
    have hfun : substClosedArgs ts =
        (fun y : Empty ⊕ Fin (([] : List S) ++ []).length ↦
          MSTerm.var (sig := sig) (varSort := ctxSort Empty.elim []) y) := by
      funext y
      rcases y with v | i
      · exact v.elim
      · exact Fin.elim0 i
    rw [hfun, hid]
    exact h
  | s :: ds, φ, h, ts => by
    let ts' : ∀ i : Fin (ds ++ []).length, MSTerm sig Empty.elim ((ds ++ [])[i]) :=
      fun i ↦ ts ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hstep : MSFOLProvable Γ Empty.elim
        ((MSBoundedFormula.all s φ).mapSubst (substClosedArgs ts')) :=
      MSFOLProvable.allListElim (ds := ds) (φ := .all s φ) h ts'
    have helim := MSFOLProvable.allElim hstep (ts ⟨0, Nat.zero_lt_succ _⟩)
    have hcomp : ((φ.mapSubst (liftSub (substClosedArgs ts') s)).instantiate1
        (ts ⟨0, Nat.zero_lt_succ _⟩).toNilCtx) = φ.mapSubst (substClosedArgs ts) := by
      simp only [MSBoundedFormula.instantiate1]
      rw [mapSubst_comp_empty]
      congr 1
      funext y
      rcases y with v | ⟨i, hi⟩
      · exact v.elim
      · cases i with
        | zero => rfl
        | succ j =>
          simp only [liftSub, substClosedArgs, MSTerm.toNilCtx, MSTerm.liftToCtx]
          rw [MSTerm.subst_comp, MSTerm.subst_comp]
          rfl
    rwa [hcomp] at helim

/-- Every many-sorted equational derivation `MSEqProvable eqs varSort t u` embeds into
`MSFOLProvable Γ varSort (t = u)` whenever `Γ` contains the open axioms of `eqs`. -/
public theorem MSFOLProvable.ofMSEqProvable {S : Type u} {Sym : Type v} {Pred : Type p}
    {Var : Type w} {W : Type w'} {sig : MSSig S Sym Pred}
    {eqs : Set (MSEquation sig Var)} {Γ : Set (MSOpenAxiom sig Var)}
    (hsub : ∀ eq ∈ eqs, eq.toOpenAxiom ∈ Γ)
    {varSort : W → S} {s : S} {t u : MSTerm sig varSort s}
    (h : MSEqProvable eqs varSort t u) :
    MSFOLProvable Γ varSort (.equal t.toNilCtx u.toNilCtx) := by
  induction h with
  | refl t => exact .eqRefl t
  | symm _ ih => exact .eqSymm ih
  | trans _ _ ih₁ ih₂ => exact .eqTrans ih₁ ih₂
  | cong f _ ih => exact .eqCongFunc f ih
  | @inst eq heq θ =>
    simpa only [MSEquation.toOpenAxiom, MSBoundedFormula.substFree_equal] using
      MSFOLProvable.instAxiom (Γ := Γ) (hsub eq heq) θ

/-! ### Primitive method evaluation in Athena's execution environment `ρ` -/

/-- Result of evaluating an Athena primitive induction method (`main.tex`, Section 2.2 and
Definition `def:induction_translation`(vi)(c)). -/
public inductive PrimMethodResult (Formula : Type u) : Type u where
  /-- All obligations held, returning the concluded universal sentence. -/
  | concluded (goal : Formula) : PrimMethodResult Formula
  /-- At least one obligation failed its `holds?` check. -/
  | error (failed : Formula) : PrimMethodResult Formula

/-- Sequential `check_1 ... check_m` evaluation of a primitive induction method on an ordered
list of obligation sentences (`main.tex`, Definition `def:induction_translation`(vi)(c)). -/
public noncomputable def evalPrimMethod {Formula : Type u}
    (holds : Formula → Prop) (obligations : List Formula) (goal : Formula) :
    PrimMethodResult Formula := by
  classical
  exact match obligations with
    | [] => .concluded goal
    | o :: rest => if holds o then evalPrimMethod holds rest goal else .error o

/-- A primitive induction method concludes `goal` iff every obligation in its checklist satisfies
`holds`. -/
public theorem evalPrimMethod_eq_concluded_iff {Formula : Type u}
    (holds : Formula → Prop) (obligations : List Formula) (goal : Formula) :
    evalPrimMethod holds obligations goal = .concluded goal ↔
      ∀ o ∈ obligations, holds o := by
  induction obligations with
  | nil =>
    simp [evalPrimMethod]
  | cons o rest ih =>
    classical
    unfold evalPrimMethod
    by_cases ho : holds o
    · simp only [ho, ↓reduceIte]
      rw [ih]
      simp [ho]
    · simp only [ho, ↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      exact ho (hall o (by simp))

end

end Papers.arxiv_2604_19475
