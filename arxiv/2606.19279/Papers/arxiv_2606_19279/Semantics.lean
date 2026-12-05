module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Romero Schellhorn, Till Mossakowski,
   Björn Gehrke, "NeSyCat Torch: A Differentiable Tensor Implementation of Categorical Semantics
   for Neurosymbolic Learning", arXiv:2606.19279 (v1), https://arxiv.org/abs/2606.19279.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19279.Syntax

/-!
# Inductive Semantics, Monadic Lifting, and Monad-Morphism Transfer of NeSyCat Torch

This module formalizes Definition 4 (`\label{def:Semantics}`, lines 274–321) of Daniel Romero
Schellhorn, Till Mossakowski, and Björn Gehrke, *NeSyCat Torch: A Differentiable Tensor
Implementation of Categorical Semantics for Neurosymbolic Learning* (`arXiv:2606.19279v1`),
together with commutativity of independent binds and monad-morphism transfer for `sem`.

## Main declarations

- **Inductive semantics (`\label{def:Semantics}`, lines 282–314)**:
  `Papers.arxiv_2606_19279.sem`, `Papers.arxiv_2606_19279.semTarskiList`,
  `Papers.arxiv_2606_19279.semMonadicList`, `Papers.arxiv_2606_19279.semMonadicBindList`, and
  unfolding equations (`sem_var`, `sem_constFunTarski`, `sem_constFunKleisli`, `sem_appFunTarski`,
  `sem_appFunKleisli`, `sem_appFunNesy`, `sem_appRelTarski`, `sem_appRelKleisli`, `sem_appRelNesy`,
  `sem_appConn`, `sem_ret`, `sem_doBlock`, `sem_doSingle`, `sem_doTwo`, `sem_quant`).
- **Lifted connectives, ULLER computation, and argument lifting (lines 192–194, 265–280)**:
  `sem_doUnaryConn`, `sem_doBinaryConn`, `sem_ullerCompute`, `sem_ullerComputeNesy`,
  `sem_liftFunTarski`, `sem_liftFunKleisli`, `sem_liftRelTarski`, `sem_liftRelKleisli`.
- **Commutativity of independent binds (lines 317–320)**:
  `sem_doTwo_independent_comm`, `sem_doBinaryConn_comm`.
- **Tarskian invariance and monad-morphism transfer (Appendix A, Proposition 7 support)**:
  `sem_tarski_eq`, `TypeMonadHom.map_bindHList`, `sem_map_monadHom`.

## Source correspondence

- `nesy2026-paper.tex`:
  - Section 3.1 (ii) (lines 192–194) and Section 3.2 (lines 250–321, Definition 4
    `\label{def:Semantics}`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open CategoryTheory

namespace Papers.arxiv_2606_19279

universe v v₁ v₂

/-! ### 1. Inductive Denotational Semantics (Section 3.2, Definition 4) -/

section SemanticsDef

mutual

private def semAux {sig : DomainSignature} {M : Type → Type v} [Monad M]
    (I : DomainInterpretation sig M) :
    {Γ : List (TarskiType sig.Dom)} → {ty : ExprType sig.Dom} →
      Term sig Γ ty → I.Valuation Γ → I.interpExprType ty
  | _, _, .var x, ν => ULift.up (x.lookup ν)
  | _, _, .appFunTarski f ts, ν => ULift.up (I.funTarski f (semTarskiListAux I ts ν).down)
  | _, _, .appFunKleisli f ts, ν => I.funKleisli f (semTarskiListAux I ts ν).down
  | _, _, .appFunNesy f ts, ν => I.funNesy f (semMonadicListAux I ts ν)
  | _, _, .appRelTarski R ts, ν => ULift.up (I.relTarski R (semTarskiListAux I ts ν).down)
  | _, _, .appRelKleisli R ts, ν => I.relKleisli R (semTarskiListAux I ts ν).down
  | _, _, .appRelNesy R ts, ν => I.relNesy R (semMonadicListAux I ts ν)
  | _, _, .appConn c ts, ν => ULift.up (I.conn c (fun i ↦ (semAux I (ts i) ν).down))
  | _, _, .ret t, ν => pure (semAux I t ν).down
  | _, _, .doBlock ts body, ν =>
      bindHList (semMonadicBindListAux I ts ν) (fun as ↦ semAux I body (as.append ν))
  | _, _, .quant Q S body, ν =>
      I.quan Q S (fun a ↦ semAux I body (.cons a ν))

private def semTarskiListAux {sig : DomainSignature} {M : Type → Type v} [Monad M]
    (I : DomainInterpretation sig M) :
    {Γ : List (TarskiType sig.Dom)} → {args : List sig.Dom} →
      TarskiTermList sig Γ args → I.Valuation Γ → ULift.{v} (HList I.dom args)
  | _, [], .nil, _ => ULift.up .nil
  | _, _ :: _, .cons t ts, ν =>
      ULift.up (.cons (semAux I t ν).down (semTarskiListAux I ts ν).down)

private def semMonadicListAux {sig : DomainSignature} {M : Type → Type v} [Monad M]
    (I : DomainInterpretation sig M) :
    {Γ : List (TarskiType sig.Dom)} → {args : List sig.Dom} →
      MonadicTermList sig Γ args → I.Valuation Γ → HList (fun s ↦ M (I.dom s)) args
  | _, [], .nil, _ => .nil
  | _, _ :: _, .cons t ts, ν => .cons (semAux I t ν) (semMonadicListAux I ts ν)

private def semMonadicBindListAux {sig : DomainSignature} {M : Type → Type v} [Monad M]
    (I : DomainInterpretation sig M) :
    {Γ : List (TarskiType sig.Dom)} → {binds : List (TarskiType sig.Dom)} →
      MonadicBindList sig Γ binds → I.Valuation Γ →
      HList (fun T ↦ M (I.interpTarskiType T)) binds
  | _, [], .nil, _ => .nil
  | _, _ :: _, .cons t ts, ν => .cons (semAux I t ν) (semMonadicBindListAux I ts ν)

end

/-- Inductive denotational semantics
$\llbracket t \rrbracket : \mathcal{I}(\mathrm{in}(t)) \to \mathcal{I}(\mathrm{out}(t))$
of terms and formulas over a domain interpretation $\mathcal{I}$ and monad
$\mathcal{M} : \mathrm{Type} \to \mathrm{Type}\,v$
(Section 3.2, Definition 4 `\label{def:Semantics}`, lines 282–314). -/
def sem {sig : DomainSignature} {M : Type → Type v} [Monad M]
    (I : DomainInterpretation sig M) {Γ : List (TarskiType sig.Dom)}
    {ty : ExprType sig.Dom} (t : Term sig Γ ty) (ν : I.Valuation Γ) : I.interpExprType ty :=
  semAux I t ν

/-- Evaluation of a list of Tarskian domain argument terms $(t_1,\dots,t_n)$ at valuation
$\nu$, producing $(\llbracket t_1 \rrbracket(\nu), \dots, \llbracket t_n \rrbracket(\nu))$. -/
def semTarskiList {sig : DomainSignature} {M : Type → Type v} [Monad M]
    (I : DomainInterpretation sig M) {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom}
    (ts : TarskiTermList sig Γ args) (ν : I.Valuation Γ) : HList I.dom args :=
  (semTarskiListAux I ts ν).down

/-- Evaluation of a list of monadic domain argument terms $(t_1,\dots,t_n)$ at valuation
$\nu$, producing $(\llbracket t_1 \rrbracket(\nu), \dots, \llbracket t_n \rrbracket(\nu))$. -/
def semMonadicList {sig : DomainSignature} {M : Type → Type v} [Monad M]
    (I : DomainInterpretation sig M) {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom}
    (ts : MonadicTermList sig Γ args) (ν : I.Valuation Γ) :
    HList (fun s ↦ M (I.dom s)) args :=
  semMonadicListAux I ts ν

/-- Evaluation of a list of monadic binding terms $(t_1,\dots,t_n)$ at valuation $\nu$. -/
def semMonadicBindList {sig : DomainSignature} {M : Type → Type v} [Monad M]
    (I : DomainInterpretation sig M) {Γ binds : List (TarskiType sig.Dom)}
    (ts : MonadicBindList sig Γ binds) (ν : I.Valuation Γ) :
    HList (fun T ↦ M (I.interpTarskiType T)) binds :=
  semMonadicBindListAux I ts ν

end SemanticsDef

/-! ### 2. Unfolding Equations for `sem` and Syntactic Sugar -/

section SemanticsEquations

variable {sig : DomainSignature} {M : Type → Type v} [Monad M]
  (I : DomainInterpretation sig M) {Γ : List (TarskiType sig.Dom)}

/-- Variable clause of Definition 4 (`\label{def:Semantics}`, line 293):
$\llbracket x \rrbracket(\nu) = \nu(x)$. -/
@[simp, grind =]
theorem sem_var {T : TarskiType sig.Dom} (x : Var Γ T) (ν : I.Valuation Γ) :
    sem I (.var x) ν = ULift.up (x.lookup ν) := (rfl)

/-- Zero-ary Tarski constant clause of Definition 4 (line 298). -/
@[simp, grind =]
theorem sem_constFunTarski {out : sig.Dom} (c : sig.FunTarski [] out) (ν : I.Valuation Γ) :
    sem I (Term.constFunTarski c) ν = ULift.up (I.funTarski c .nil) := by
  rw [Term.constFunTarski_def]
  rfl

/-- Zero-ary Kleisli constant clause of Definition 4 (line 298). -/
@[simp, grind =]
theorem sem_constFunKleisli {out : sig.Dom} (c : sig.FunKleisli [] out) (ν : I.Valuation Γ) :
    sem I (Term.constFunKleisli c) ν = I.funKleisli c .nil := by
  rw [Term.constFunKleisli_def]
  rfl

/-- Tarski function application clause of Definition 4 (line 295). -/
@[simp, grind =]
theorem sem_appFunTarski {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunTarski args out) (ts : TarskiTermList sig Γ args) (ν : I.Valuation Γ) :
    sem I (.appFunTarski f ts) ν = ULift.up (I.funTarski f (semTarskiList I ts ν)) := (rfl)

/-- Kleisli function application clause of Definition 4 (line 295). -/
@[simp, grind =]
theorem sem_appFunKleisli {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunKleisli args out) (ts : TarskiTermList sig Γ args) (ν : I.Valuation Γ) :
    sem I (.appFunKleisli f ts) ν = I.funKleisli f (semTarskiList I ts ν) := (rfl)

/-- Nesy function application clause of Definition 4 (line 295). -/
@[simp, grind =]
theorem sem_appFunNesy {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunNesy args out) (ts : MonadicTermList sig Γ args) (ν : I.Valuation Γ) :
    sem I (.appFunNesy f ts) ν = I.funNesy f (semMonadicList I ts ν) := (rfl)

/-- Tarski relation application clause of Definition 4 (line 295). -/
@[simp, grind =]
theorem sem_appRelTarski {args : List sig.Dom}
    (R : sig.RelTarski args) (ts : TarskiTermList sig Γ args) (ν : I.Valuation Γ) :
    sem I (.appRelTarski R ts) ν = ULift.up (I.relTarski R (semTarskiList I ts ν)) := (rfl)

/-- Kleisli relation application clause of Definition 4 (line 295). -/
@[simp, grind =]
theorem sem_appRelKleisli {args : List sig.Dom}
    (R : sig.RelKleisli args) (ts : TarskiTermList sig Γ args) (ν : I.Valuation Γ) :
    sem I (.appRelKleisli R ts) ν = I.relKleisli R (semTarskiList I ts ν) := (rfl)

/-- Nesy relation application clause of Definition 4 (line 295). -/
@[simp, grind =]
theorem sem_appRelNesy {args : List sig.Dom}
    (R : sig.RelNesy args) (ts : MonadicTermList sig Γ args) (ν : I.Valuation Γ) :
    sem I (.appRelNesy R ts) ν = I.relNesy R (semMonadicList I ts ν) := (rfl)

/-- Connective application clause of Definition 4 (line 295). -/
@[simp, grind =]
theorem sem_appConn (c : sig.Conn) (ts : Fin (sig.connAri c) → Term sig Γ (.tarski .truv))
    (ν : I.Valuation Γ) :
    sem I (.appConn c ts) ν = ULift.up (I.conn c (fun i ↦ (sem I (ts i) ν).down)) := (rfl)

/-- Return clause of Definition 4 (line 300):
$\llbracket \mathbf{return}\ t \rrbracket(\nu) = \mathbf{return}\ \llbracket t \rrbracket(\nu)$. -/
@[simp, grind =]
theorem sem_ret {T : TarskiType sig.Dom} (t : Term sig Γ (.tarski T)) (ν : I.Valuation Γ) :
    sem I (.ret t) ν = pure (sem I t ν).down := (rfl)

/-- Multi-binding $\mathbf{do}$-clause of Definition 4 (`\label{def:Semantics}`, lines 304–307). -/
@[simp, grind =]
theorem sem_doBlock {binds : List (TarskiType sig.Dom)} {U : TarskiType sig.Dom}
    (ts : MonadicBindList sig Γ binds)
    (body : Term sig (binds ++ Γ) (.monadic U)) (ν : I.Valuation Γ) :
    sem I (.doBlock ts body) ν =
      bindHList (semMonadicBindList I ts ν) (fun as ↦ sem I body (as.append ν)) := (rfl)

@[simp, grind =]
lemma semTarskiList_nil (ν : I.Valuation Γ) :
    semTarskiList I (.nil : TarskiTermList sig Γ []) ν = .nil := (rfl)

@[simp, grind =]
lemma semTarskiList_cons {S : sig.Dom} {SS : List sig.Dom}
    (t : Term sig Γ (.tarski (.dom S))) (ts : TarskiTermList sig Γ SS) (ν : I.Valuation Γ) :
    semTarskiList I (.cons t ts) ν = .cons (sem I t ν).down (semTarskiList I ts ν) := (rfl)

@[simp, grind =]
lemma semMonadicList_nil (ν : I.Valuation Γ) :
    semMonadicList I (.nil : MonadicTermList sig Γ []) ν = .nil := (rfl)

@[simp, grind =]
lemma semMonadicList_cons {S : sig.Dom} {SS : List sig.Dom}
    (t : Term sig Γ (.monadic (.dom S))) (ts : MonadicTermList sig Γ SS) (ν : I.Valuation Γ) :
    semMonadicList I (.cons t ts) ν = .cons (sem I t ν) (semMonadicList I ts ν) := (rfl)

@[simp, grind =]
lemma semMonadicBindList_nil (ν : I.Valuation Γ) :
    semMonadicBindList I (.nil : MonadicBindList sig Γ []) ν = .nil := (rfl)

@[simp, grind =]
lemma semMonadicBindList_cons {T : TarskiType sig.Dom} {TT : List (TarskiType sig.Dom)}
    (t : Term sig Γ (.monadic T)) (ts : MonadicBindList sig Γ TT) (ν : I.Valuation Γ) :
    semMonadicBindList I (.cons t ts) ν = .cons (sem I t ν) (semMonadicBindList I ts ν) := (rfl)

/-- Single-binding $\mathbf{do}$-clause unfolding to monadic bind `>>=`. -/
@[simp, grind =]
theorem sem_doSingle {T U : TarskiType sig.Dom}
    (t₁ : Term sig Γ (.monadic T))
    (body : Term sig (T :: Γ) (.monadic U)) (ν : I.Valuation Γ) :
    sem I (Term.doSingle t₁ body) ν =
      (sem I t₁ ν >>= fun a ↦ sem I body (.cons a ν)) := by
  rw [Term.doSingle_def, sem_doBlock, semMonadicBindList_cons, semMonadicBindList_nil,
    bindHList_cons]
  congr 1
  funext a
  rw [bindHList_nil, HList.cons_append, HList.nil_append]

/-- Two-binding $\mathbf{do}$-clause unfolding to nested monadic binds `>>=`. -/
@[simp, grind =]
theorem sem_doTwo {T₁ T₂ U : TarskiType sig.Dom}
    (t₁ : Term sig Γ (.monadic T₁)) (t₂ : Term sig Γ (.monadic T₂))
    (body : Term sig (T₁ :: T₂ :: Γ) (.monadic U)) (ν : I.Valuation Γ) :
    sem I (Term.doTwo t₁ t₂ body) ν =
      (sem I t₁ ν >>= fun a₁ ↦ sem I t₂ ν >>= fun a₂ ↦
        sem I body (.cons a₁ (.cons a₂ ν))) := by
  rw [Term.doTwo_def, sem_doBlock, semMonadicBindList_cons, semMonadicBindList_cons,
    semMonadicBindList_nil, bindHList_cons]
  congr 1
  funext a₁
  rw [bindHList_cons]
  congr 1
  funext a₂
  rw [bindHList_nil, HList.cons_append, HList.cons_append, HList.nil_append]

/-- Quantifier clause of Definition 4 (`\label{def:Semantics}`, line 310):
$\llbracket Qx(t) \rrbracket(\nu) =
\mathcal{I}(Q)_{\mathcal{I}(S)}(\lambda a.\,\llbracket t \rrbracket(\nu, x \mapsto a))$. -/
@[simp, grind =]
theorem sem_quant (Q : sig.Quan) (S : sig.Dom)
    (body : Term sig (.dom S :: Γ) (.monadic .truv)) (ν : I.Valuation Γ) :
    sem I (.quant Q S body) ν =
      I.quan Q S (fun a ↦ sem I body (.cons a ν)) := (rfl)

/-- Semantics of a lifted unary connective `Term.doUnaryConn` evaluates to `liftUnaryConn`
(Section 3.1 (ii), lines 192–194 and Section 3.2, line 265). -/
@[simp, grind =]
theorem sem_doUnaryConn (c : sig.Conn) (t : Term sig Γ (.monadic .truv))
    (hc : sig.connAri c = 1) (ν : I.Valuation Γ) :
    sem I (Term.doUnaryConn c t hc) ν =
      liftUnaryConn (fun b ↦ I.conn c (fun _ ↦ b)) (sem I t ν) := by
  rw [Term.doUnaryConn_def, sem_doSingle, liftUnaryConn_apply]
  congr 1
  funext b
  rw [sem_ret, sem_appConn]
  refine congrArg (Pure.pure ∘ I.conn c) (funext fun i ↦ ?_)
  have hi0 : i.cast hc = 0 := Fin.eq_zero _
  rw [hi0]
  simp [sem_var, Var.lookup_here]

/-- Semantics of a lifted binary connective `Term.doBinaryConn` evaluates to `liftBinaryConn`
(Section 3.1 (ii), lines 192–194 and Section 3.2, line 265). -/
@[simp, grind =]
theorem sem_doBinaryConn (c : sig.Conn) (t₁ t₂ : Term sig Γ (.monadic .truv))
    (hc : sig.connAri c = 2) (ν : I.Valuation Γ) :
    sem I (Term.doBinaryConn c t₁ t₂ hc) ν =
      liftBinaryConn (fun b₁ b₂ ↦ I.conn c (fun i ↦ ![b₁, b₂] (i.cast hc)))
        (sem I t₁ ν) (sem I t₂ ν) := by
  rw [Term.doBinaryConn_def, sem_doTwo, liftBinaryConn_apply]
  congr 1
  funext b₁
  congr 1
  funext b₂
  rw [sem_ret, sem_appConn]
  refine congrArg (Pure.pure ∘ I.conn c) (funext fun i ↦ ?_)
  have hcast : i.cast hc = 0 ∨ i.cast hc = 1 := by
    rcases Nat.eq_zero_or_pos (i.cast hc).1 with h0 | hpos
    · exact Or.inl (Fin.ext h0)
    · have hlt : (i.cast hc).1 < 2 := (i.cast hc).2
      exact Or.inr (Fin.ext (by omega))
  rcases hcast with hi | hi
  · rw [hi]
    simp [sem_var, Var.lookup_here]
  · rw [hi]
    simp [sem_var, Var.lookup_there, Var.lookup_here]

/-- Semantics of the ULLER / NeSyCat computation formula $[x := m(\vec{T})]F$ for a Kleisli model
$m$ (Section 3.2, line 268). -/
@[simp, grind =]
theorem sem_ullerCompute {args : List sig.Dom} {S : sig.Dom}
    (m : sig.FunKleisli args S) (ts : TarskiTermList sig Γ args)
    (F : Term sig (.dom S :: Γ) (.monadic .truv)) (ν : I.Valuation Γ) :
    sem I (Term.ullerCompute m ts F) ν =
      (I.funKleisli m (semTarskiList I ts ν) >>= fun a ↦ sem I F (.cons a ν)) := by
  rw [Term.ullerCompute_def, sem_doSingle, sem_appFunKleisli]

/-- Semantics of the ULLER / NeSyCat computation formula $[x := m(\vec{T})]F$ for a Nesy model
$m$ (Section 3.2, line 268). -/
@[simp, grind =]
theorem sem_ullerComputeNesy {args : List sig.Dom} {S : sig.Dom}
    (m : sig.FunNesy args S) (ts : MonadicTermList sig Γ args)
    (F : Term sig (.dom S :: Γ) (.monadic .truv)) (ν : I.Valuation Γ) :
    sem I (Term.ullerComputeNesy m ts F) ν =
      (I.funNesy m (semMonadicList I ts ν) >>= fun a ↦ sem I F (.cons a ν)) := by
  rw [Term.ullerComputeNesy_def, sem_doSingle, sem_appFunNesy]

lemma semMonadicBindList_toBindList :
    {args : List sig.Dom} → (ts : MonadicTermList sig Γ args) → (ν : I.Valuation Γ) →
    semMonadicBindList I ts.toBindList ν =
      HList.comp TarskiType.dom (fun T ↦ M (I.interpTarskiType T)) (semMonadicList I ts ν)
  | [], .nil, _ => by rw [MonadicTermList.toBindList_nil, semMonadicBindList_nil,
      semMonadicList_nil, HList.comp_nil]
  | _ :: _, .cons _ ts, ν => by
      simp only [MonadicTermList.toBindList_cons, semMonadicBindList_cons, semMonadicList_cons,
        HList.comp_cons, semMonadicBindList_toBindList ts ν]

private lemma semTarskiList_ofVars_comp_append :
    {args : List sig.Dom} → (as : HList I.dom args) → (Δ : List (TarskiType sig.Dom)) →
    (ν' : I.Valuation Δ) →
    (ι : ∀ {S : sig.Dom}, Var (args.map TarskiType.dom) (.dom S) → Var Δ (.dom S)) →
    (∀ {S : sig.Dom} (v : Var (args.map TarskiType.dom) (.dom S)),
      (ι v).lookup ν' = v.lookup (HList.comp TarskiType.dom I.interpTarskiType as)) →
    semTarskiList I (TarskiTermList.ofVars Δ args ι) ν' = as
  | [], .nil, _, _, _, _ => by rw [TarskiTermList.ofVars_nil, semTarskiList_nil]
  | _ :: _, .cons _ as, Δ, ν', ι, h => by
      simp only [TarskiTermList.ofVars_cons, semTarskiList_cons, sem_var]
      have hhead : (ι .here).lookup ν' = _ := h .here
      rw [HList.comp_cons, Var.lookup_here] at hhead
      have htail :
          semTarskiList I (TarskiTermList.ofVars Δ _ (fun v ↦ ι (.there v))) ν' = as :=
        semTarskiList_ofVars_comp_append as Δ ν' (fun v ↦ ι (.there v)) (fun v ↦ by
          simpa only [HList.comp_cons, Var.lookup_there] using h (.there v))
      exact congrArg₂ (HList.cons (F := I.dom)) hhead htail

private lemma semTarskiList_prefixVars (args : List sig.Dom) (as : HList I.dom args)
    (ν : I.Valuation Γ) :
    semTarskiList I (TarskiTermList.prefixVars args Γ)
      ((HList.comp TarskiType.dom I.interpTarskiType as).append ν) = as := by
  rw [TarskiTermList.prefixVars_def]
  exact semTarskiList_ofVars_comp_append I as (args.map TarskiType.dom ++ Γ)
    ((HList.comp TarskiType.dom I.interpTarskiType as).append ν)
    (fun v ↦ v.extendRight Γ) (fun v ↦ Var.lookup_extendRight v _ ν)

/-- Semantics of lifting a Tarski function symbol $f : S_1,\dots,S_n \to T$ to monadic arguments
binds each subterm and re-enters the monad via `pure` (Section 3.2, lines 274–277). -/
@[simp, grind =]
theorem sem_liftFunTarski {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunTarski args out) (ts : MonadicTermList sig Γ args) (ν : I.Valuation Γ) :
    sem I (Term.liftFunTarski f ts) ν =
      bindHList (semMonadicList I ts ν) (fun as ↦ pure (I.funTarski f as)) := by
  rw [Term.liftFunTarski_def, sem_doBlock, semMonadicBindList_toBindList, bindHList_comp]
  congr 1
  funext as
  rw [sem_ret, sem_appFunTarski, semTarskiList_prefixVars]

/-- Semantics of lifting a Kleisli function symbol $f : S_1,\dots,S_n \to \bigcirc T$ to monadic
arguments binds each subterm directly without `pure` (Section 3.2, lines 274–278). -/
@[simp, grind =]
theorem sem_liftFunKleisli {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunKleisli args out) (ts : MonadicTermList sig Γ args) (ν : I.Valuation Γ) :
    sem I (Term.liftFunKleisli f ts) ν =
      bindHList (semMonadicList I ts ν) (fun as ↦ I.funKleisli f as) := by
  rw [Term.liftFunKleisli_def, sem_doBlock, semMonadicBindList_toBindList, bindHList_comp]
  congr 1
  funext as
  rw [sem_appFunKleisli, semTarskiList_prefixVars]

/-- Semantics of lifting a Tarski relation symbol $R : S_1,\dots,S_n \to \tau$ to monadic
arguments binds each subterm and re-enters the monad via `pure` (Section 3.2, lines 274–277). -/
@[simp, grind =]
theorem sem_liftRelTarski {args : List sig.Dom} (R : sig.RelTarski args)
    (ts : MonadicTermList sig Γ args) (ν : I.Valuation Γ) :
    sem I (Term.liftRelTarski R ts) ν =
      bindHList (semMonadicList I ts ν) (fun as ↦ pure (I.relTarski R as)) := by
  rw [Term.liftRelTarski_def, sem_doBlock, semMonadicBindList_toBindList, bindHList_comp]
  congr 1
  funext as
  rw [sem_ret, sem_appRelTarski, semTarskiList_prefixVars]

/-- Semantics of lifting a Kleisli relation symbol $R : S_1,\dots,S_n \to \bigcirc\tau$ to
monadic arguments binds each subterm directly without `pure` (Section 3.2, lines 274–278). -/
@[simp, grind =]
theorem sem_liftRelKleisli {args : List sig.Dom} (R : sig.RelKleisli args)
    (ts : MonadicTermList sig Γ args) (ν : I.Valuation Γ) :
    sem I (Term.liftRelKleisli R ts) ν =
      bindHList (semMonadicList I ts ν) (fun as ↦ I.relKleisli R as) := by
  rw [Term.liftRelKleisli_def, sem_doBlock, semMonadicBindList_toBindList, bindHList_comp]
  congr 1
  funext as
  rw [sem_appRelKleisli, semTarskiList_prefixVars]

end SemanticsEquations

/-! ### 3. Commutativity of Independent Binds (Section 3.2, lines 317–320) -/

section Commutativity

/-- In any commutative monad $\mathcal{M}$ (`CategoryTheory.CommMonad`), the order of independent
binds in a two-binding $\mathbf{do}$-expression is irrelevant (Section 3.2, lines 317–320). -/
theorem sem_doTwo_independent_comm {sig : DomainSignature} {M : Type → Type v} [Monad M]
    [CommMonad M] (I : DomainInterpretation sig M) {Γ : List (TarskiType sig.Dom)}
    {T₁ T₂ U : TarskiType sig.Dom}
    (t₁ : Term sig Γ (.monadic T₁)) (t₂ : Term sig Γ (.monadic T₂))
    (body₁₂ : Term sig (T₁ :: T₂ :: Γ) (.monadic U))
    (body₂₁ : Term sig (T₂ :: T₁ :: Γ) (.monadic U))
    (ν : I.Valuation Γ)
    (hswap : ∀ (a₁ : I.interpTarskiType T₁) (a₂ : I.interpTarskiType T₂),
      sem I body₁₂ (.cons a₁ (.cons a₂ ν)) = sem I body₂₁ (.cons a₂ (.cons a₁ ν))) :
    sem I (Term.doTwo t₁ t₂ body₁₂) ν = sem I (Term.doTwo t₂ t₁ body₂₁) ν := by
  simp only [sem_doTwo]
  rw [CommMonad.bind_comm]
  congr 1
  funext a₂
  congr 1
  funext a₁
  exact hswap a₁ a₂

/-- Any commutative binary connective $c$ stays commutative under its monadic reading
`Term.doBinaryConn` over a `CommMonad` (Section 3.2, lines 317–320). -/
theorem sem_doBinaryConn_comm {sig : DomainSignature} {M : Type → Type v} [Monad M]
    [CommMonad M] (I : DomainInterpretation sig M) {Γ : List (TarskiType sig.Dom)}
    (c₁ c₂ : sig.Conn) (hc₁ : sig.connAri c₁ = 2) (hc₂ : sig.connAri c₂ = 2)
    (hcomm : ∀ b₁ b₂,
      I.conn c₁ (fun i ↦ ![b₁, b₂] (i.cast hc₁)) = I.conn c₂ (fun i ↦ ![b₂, b₁] (i.cast hc₂)))
    (t₁ t₂ : Term sig Γ (.monadic .truv)) (ν : I.Valuation Γ) :
    sem I (Term.doBinaryConn c₁ t₁ t₂ hc₁) ν = sem I (Term.doBinaryConn c₂ t₂ t₁ hc₂) ν := by
  rw [sem_doBinaryConn, sem_doBinaryConn, liftBinaryConn_apply, liftBinaryConn_apply]
  rw [CommMonad.bind_comm]
  congr 1
  funext b₂
  congr 1
  funext b₁
  rw [hcomm b₁ b₂]

end Commutativity

/-! ### 4. Tarskian Invariance and Monad-Morphism Transfer -/

section MonadMorphismTransfer

/-- A `TypeMonadHom` commutes with sequential heterogeneous binding `bindHList`. -/
theorem TypeMonadHom.map_bindHList {α : Type} {F : α → Type}
    {M₁ : Type → Type v₁} {M₂ : Type → Type v₂} [Monad M₁] [Monad M₂]
    (φ : TypeMonadHom M₁ M₂) {R : Type} :
    {ss : List α} → (ms : HList (fun s ↦ M₁ (F s)) ss) → (k : HList F ss → M₁ R) →
      φ.app (bindHList ms k) =
        bindHList (ms.map (fun _ m ↦ φ.app m)) (fun as ↦ φ.app (k as))
  | [], .nil, _ => by rw [bindHList_nil, HList.map_nil, bindHList_nil]
  | _ :: _, .cons m ms, k => by
      simp only [bindHList_cons, HList.map_cons, φ.map_bind]
      congr 1
      funext a
      exact φ.map_bindHList ms (fun as ↦ k (.cons a as))

/-- A `TypeMonadHom` commutes with lifted unary Boolean connectives `liftUnaryConn`. -/
theorem TypeMonadHom.map_liftUnaryConn {M₁ : Type → Type v₁} {M₂ : Type → Type v₂}
    [Monad M₁] [Monad M₂] (φ : TypeMonadHom M₁ M₂) (op : Bool → Bool) (m : M₁ Bool) :
    φ.app (liftUnaryConn op m) = liftUnaryConn op (φ.app m) := by
  simp only [liftUnaryConn_apply, φ.map_bind, φ.map_pure]

/-- A `TypeMonadHom` commutes with lifted binary Boolean connectives `liftBinaryConn`. -/
theorem TypeMonadHom.map_liftBinaryConn {M₁ : Type → Type v₁} {M₂ : Type → Type v₂}
    [Monad M₁] [Monad M₂] (φ : TypeMonadHom M₁ M₂) (op : Bool → Bool → Bool)
    (m₁ m₂ : M₁ Bool) :
    φ.app (liftBinaryConn op m₁ m₂) = liftBinaryConn op (φ.app m₁) (φ.app m₂) := by
  simp only [liftBinaryConn_apply, φ.map_bind, φ.map_pure]

/-- A `TypeMonadHom` commutes with `forallListQuant`. -/
theorem TypeMonadHom.map_forallListQuant {M₁ : Type → Type v₁} {M₂ : Type → Type v₂}
    [Monad M₁] [Monad M₂] (φ : TypeMonadHom M₁ M₂) {D : Type*} :
    ∀ (l : List D) (body : D → M₁ Bool),
      φ.app (forallListQuant l body) = forallListQuant l (fun d ↦ φ.app (body d))
  | [], _ => by
      rw [forallListQuant_nil, forallListQuant_nil, φ.map_pure]
  | d :: ds, body => by
      simp only [forallListQuant_cons, φ.map_bind, φ.map_pure, map_forallListQuant φ ds body]

/-- A `TypeMonadHom` commutes with `existsListQuant`. -/
theorem TypeMonadHom.map_existsListQuant {M₁ : Type → Type v₁} {M₂ : Type → Type v₂}
    [Monad M₁] [Monad M₂] (φ : TypeMonadHom M₁ M₂) {D : Type*} :
    ∀ (l : List D) (body : D → M₁ Bool),
      φ.app (existsListQuant l body) = existsListQuant l (fun d ↦ φ.app (body d))
  | [], _ => by
      rw [existsListQuant_nil, existsListQuant_nil, φ.map_pure]
  | d :: ds, body => by
      simp only [existsListQuant_cons, φ.map_bind, φ.map_pure, map_existsListQuant φ ds body]

/-- A `TypeMonadHom` between commutative monads commutes with `forallFinsetQuant`. -/
theorem TypeMonadHom.map_forallFinsetQuant {M₁ : Type → Type v₁} {M₂ : Type → Type v₂}
    [Monad M₁] [Monad M₂] [CommMonad M₁] [CommMonad M₂] (φ : TypeMonadHom M₁ M₂)
    {D : Type*} (s : Finset D) (body : D → M₁ Bool) :
    φ.app (forallFinsetQuant s body) = forallFinsetQuant s (fun d ↦ φ.app (body d)) := by
  rw [forallFinsetQuant_def, forallFinsetQuant_def]
  rcases s with ⟨m, _⟩
  induction m using Quotient.inductionOn with | _ l => exact φ.map_forallListQuant l body

/-- A `TypeMonadHom` between commutative monads commutes with `existsFinsetQuant`. -/
theorem TypeMonadHom.map_existsFinsetQuant {M₁ : Type → Type v₁} {M₂ : Type → Type v₂}
    [Monad M₁] [Monad M₂] [CommMonad M₁] [CommMonad M₂] (φ : TypeMonadHom M₁ M₂)
    {D : Type*} (s : Finset D) (body : D → M₁ Bool) :
    φ.app (existsFinsetQuant s body) = existsFinsetQuant s (fun d ↦ φ.app (body d)) := by
  rw [existsFinsetQuant_def, existsFinsetQuant_def]
  rcases s with ⟨m, _⟩
  induction m using Quotient.inductionOn with | _ l => exact φ.map_existsListQuant l body

private def TarskiSemProp {sig : DomainSignature} {M₁ : Type → Type v₁} {M₂ : Type → Type v₂}
    [Monad M₁] [Monad M₂] (dom : sig.Dom → Type)
    (conn₁ conn₂ : (c : sig.Conn) → (Fin (sig.connAri c) → Bool) → Bool)
    (funTarski₁ funTarski₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom}, sig.FunTarski args out → HList dom args → dom out)
    (funKleisli₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₁ (dom out))
    (funKleisli₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₂ (dom out))
    (funNesy₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₁ (dom s)) args → M₁ (dom out))
    (funNesy₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₂ (dom s)) args → M₂ (dom out))
    (relTarski₁ relTarski₂ : ∀ {args : List sig.Dom}, sig.RelTarski args → HList dom args → Bool)
    (relKleisli₁ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₁ Bool)
    (relKleisli₂ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₂ Bool)
    (relNesy₁ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₁ (dom s)) args → M₁ Bool)
    (relNesy₂ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₂ (dom s)) args → M₂ Bool)
    (quan₁ : sig.Quan → (S : sig.Dom) → (dom S → M₁ Bool) → M₁ Bool)
    (quan₂ : sig.Quan → (S : sig.Dom) → (dom S → M₂ Bool) → M₂ Bool)
    {Γ : List (TarskiType sig.Dom)} : {ty : ExprType sig.Dom} → Term sig Γ ty → Prop
  | .tarski _, t =>
      let I₁ : DomainInterpretation sig M₁ :=
        ⟨dom, conn₁, funTarski₁, funKleisli₁, funNesy₁, relTarski₁, relKleisli₁, relNesy₁, quan₁⟩
      let I₂ : DomainInterpretation sig M₂ :=
        ⟨dom, conn₂, funTarski₂, funKleisli₂, funNesy₂, relTarski₂, relKleisli₂, relNesy₂, quan₂⟩
      ∀ ν : I₁.Valuation Γ, (sem I₁ t ν).down = (sem I₂ t ν).down
  | .monadic _, _ => True

mutual

private theorem sem_tarski_eq_sameDom {sig : DomainSignature} {M₁ : Type → Type v₁}
    {M₂ : Type → Type v₂} [Monad M₁] [Monad M₂]
    (dom : sig.Dom → Type)
    (conn₁ conn₂ : (c : sig.Conn) → (Fin (sig.connAri c) → Bool) → Bool)
    (funTarski₁ funTarski₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom}, sig.FunTarski args out → HList dom args → dom out)
    (funKleisli₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₁ (dom out))
    (funKleisli₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₂ (dom out))
    (funNesy₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₁ (dom s)) args → M₁ (dom out))
    (funNesy₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₂ (dom s)) args → M₂ (dom out))
    (relTarski₁ relTarski₂ : ∀ {args : List sig.Dom}, sig.RelTarski args → HList dom args → Bool)
    (relKleisli₁ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₁ Bool)
    (relKleisli₂ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₂ Bool)
    (relNesy₁ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₁ (dom s)) args → M₁ Bool)
    (relNesy₂ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₂ (dom s)) args → M₂ Bool)
    (quan₁ : sig.Quan → (S : sig.Dom) → (dom S → M₁ Bool) → M₁ Bool)
    (quan₂ : sig.Quan → (S : sig.Dom) → (dom S → M₂ Bool) → M₂ Bool)
    (hconn : ∀ c bs, conn₁ c bs = conn₂ c bs)
    (hfun : ∀ {args out} f xs, funTarski₁ (args := args) (out := out) f xs = funTarski₂ f xs)
    (hrel : ∀ {args} R xs, relTarski₁ (args := args) R xs = relTarski₂ R xs) :
    ∀ {Γ : List (TarskiType sig.Dom)} {ty : ExprType sig.Dom} (t : Term sig Γ ty),
      TarskiSemProp dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁ funKleisli₂
        funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁ relNesy₂
        quan₁ quan₂ t
  | _, .tarski _, .var _ => fun _ ↦ by rw [sem_var, sem_var]
  | _, .tarski _, .appFunTarski f ts => fun ν ↦ by
      dsimp only [TarskiSemProp]
      rw [sem_appFunTarski, sem_appFunTarski,
        semTarskiList_tarski_eq_sameDom dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
          funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
          relNesy₂ quan₁ quan₂ hconn hfun hrel ts ν]
      exact hfun f _
  | _, .tarski _, .appRelTarski R ts => fun ν ↦ by
      dsimp only [TarskiSemProp]
      rw [sem_appRelTarski, sem_appRelTarski,
        semTarskiList_tarski_eq_sameDom dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
          funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
          relNesy₂ quan₁ quan₂ hconn hfun hrel ts ν]
      exact hrel R _
  | _, .tarski _, .appConn c ts => fun ν ↦ by
      dsimp only [TarskiSemProp]
      rw [sem_appConn, sem_appConn]
      have hsub :
          (fun i ↦ (sem ⟨dom, conn₁, funTarski₁, funKleisli₁, funNesy₁, relTarski₁,
              relKleisli₁, relNesy₁, quan₁⟩ (ts i) ν).down) =
            (fun i ↦ (sem ⟨dom, conn₂, funTarski₂, funKleisli₂, funNesy₂, relTarski₂,
              relKleisli₂, relNesy₂, quan₂⟩ (ts i) ν).down) := by
        funext i
        exact sem_tarski_eq_sameDom dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
          funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂
          relNesy₁ relNesy₂ quan₁ quan₂ hconn hfun hrel (ts i) ν
      dsimp only
      rw [hsub]
      exact hconn c _
  | _, .monadic _, _ => trivial

private theorem semTarskiList_tarski_eq_sameDom {sig : DomainSignature} {M₁ : Type → Type v₁}
    {M₂ : Type → Type v₂} [Monad M₁] [Monad M₂]
    (dom : sig.Dom → Type)
    (conn₁ conn₂ : (c : sig.Conn) → (Fin (sig.connAri c) → Bool) → Bool)
    (funTarski₁ funTarski₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom}, sig.FunTarski args out → HList dom args → dom out)
    (funKleisli₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₁ (dom out))
    (funKleisli₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₂ (dom out))
    (funNesy₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₁ (dom s)) args → M₁ (dom out))
    (funNesy₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₂ (dom s)) args → M₂ (dom out))
    (relTarski₁ relTarski₂ : ∀ {args : List sig.Dom}, sig.RelTarski args → HList dom args → Bool)
    (relKleisli₁ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₁ Bool)
    (relKleisli₂ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₂ Bool)
    (relNesy₁ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₁ (dom s)) args → M₁ Bool)
    (relNesy₂ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₂ (dom s)) args → M₂ Bool)
    (quan₁ : sig.Quan → (S : sig.Dom) → (dom S → M₁ Bool) → M₁ Bool)
    (quan₂ : sig.Quan → (S : sig.Dom) → (dom S → M₂ Bool) → M₂ Bool)
    (hconn : ∀ c bs, conn₁ c bs = conn₂ c bs)
    (hfun : ∀ {args out} f xs, funTarski₁ (args := args) (out := out) f xs = funTarski₂ f xs)
    (hrel : ∀ {args} R xs, relTarski₁ (args := args) R xs = relTarski₂ R xs) :
    ∀ {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom} (ts : TarskiTermList sig Γ args)
      (ν : HList (DomainInterpretation.mk dom conn₁ funTarski₁ funKleisli₁ funNesy₁
        relTarski₁ relKleisli₁ relNesy₁ quan₁).interpTarskiType Γ),
      semTarskiList ⟨dom, conn₁, funTarski₁, funKleisli₁, funNesy₁, relTarski₁, relKleisli₁,
          relNesy₁, quan₁⟩ ts ν =
        semTarskiList ⟨dom, conn₂, funTarski₂, funKleisli₂, funNesy₂, relTarski₂, relKleisli₂,
          relNesy₂, quan₂⟩ ts ν
  | _, [], .nil, _ => by rw [semTarskiList_nil, semTarskiList_nil]
  | _, _ :: _, .cons t ts, ν => by
      rw [semTarskiList_cons, semTarskiList_cons]
      have ht := sem_tarski_eq_sameDom dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
        funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
        relNesy₂ quan₁ quan₂ hconn hfun hrel t ν
      have hts := semTarskiList_tarski_eq_sameDom dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
        funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
        relNesy₂ quan₁ quan₂ hconn hfun hrel ts ν
      exact congrArg₂ (HList.cons (F := dom)) ht hts

end

/-- Tarskian ($\bigcirc$-free) terms and formulas depend only on the base-category components
`(dom, conn, funTarski, relTarski)` of an interpretation, independently of the monad $\mathcal{M}$
(Section 3.2, lines 250–264). -/
theorem sem_tarski_eq {sig : DomainSignature} {M₁ : Type → Type v₁} {M₂ : Type → Type v₂}
    [Monad M₁] [Monad M₂]
    (I₁ : DomainInterpretation sig M₁) (I₂ : DomainInterpretation sig M₂)
    (hdom : I₁.dom = I₂.dom)
    (hconn : ∀ c bs, I₁.conn c bs = I₂.conn c bs)
    (hfunTarski : ∀ {args out} (f : sig.FunTarski args out)
      (xs : HList I₁.dom args) (ys : HList I₂.dom args),
      HEq xs ys → HEq (I₁.funTarski f xs) (I₂.funTarski f ys))
    (hrelTarski : ∀ {args} (R : sig.RelTarski args)
      (xs : HList I₁.dom args) (ys : HList I₂.dom args),
      HEq xs ys → I₁.relTarski R xs = I₂.relTarski R ys)
    {Γ : List (TarskiType sig.Dom)} {T : TarskiType sig.Dom}
    (t : Term sig Γ (.tarski T))
    (ν₁ : I₁.Valuation Γ) (ν₂ : I₂.Valuation Γ) (hν : HEq ν₁ ν₂) :
    HEq (sem I₁ t ν₁).down (sem I₂ t ν₂).down := by
  rcases I₁ with ⟨dom₁, c₁, fT₁, fK₁, fN₁, rT₁, rK₁, rN₁, q₁⟩
  rcases I₂ with ⟨dom₂, c₂, fT₂, fK₂, fN₂, rT₂, rK₂, rN₂, q₂⟩
  dsimp only at hdom
  subst hdom
  cases eq_of_heq hν
  exact heq_of_eq <|
    sem_tarski_eq_sameDom dom₁ c₁ c₂ fT₁ fT₂ fK₁ fK₂ fN₁ fN₂ rT₁ rT₂ rK₁ rK₂ rN₁ rN₂ q₁ q₂
      hconn (fun f xs ↦ eq_of_heq (hfunTarski f xs xs HEq.rfl))
      (fun R xs ↦ hrelTarski R xs xs HEq.rfl) t ν₁

private def MapHomProp {sig : DomainSignature} {M₁ : Type → Type v₁} {M₂ : Type → Type v₂}
    [Monad M₁] [Monad M₂] (φ : TypeMonadHom M₁ M₂)
    (dom : sig.Dom → Type)
    (conn₁ conn₂ : (c : sig.Conn) → (Fin (sig.connAri c) → Bool) → Bool)
    (funTarski₁ funTarski₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom}, sig.FunTarski args out → HList dom args → dom out)
    (funKleisli₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₁ (dom out))
    (funKleisli₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₂ (dom out))
    (funNesy₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₁ (dom s)) args → M₁ (dom out))
    (funNesy₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₂ (dom s)) args → M₂ (dom out))
    (relTarski₁ relTarski₂ : ∀ {args : List sig.Dom}, sig.RelTarski args → HList dom args → Bool)
    (relKleisli₁ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₁ Bool)
    (relKleisli₂ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₂ Bool)
    (relNesy₁ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₁ (dom s)) args → M₁ Bool)
    (relNesy₂ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₂ (dom s)) args → M₂ Bool)
    (quan₁ : sig.Quan → (S : sig.Dom) → (dom S → M₁ Bool) → M₁ Bool)
    (quan₂ : sig.Quan → (S : sig.Dom) → (dom S → M₂ Bool) → M₂ Bool)
    {Γ : List (TarskiType sig.Dom)} : {ty : ExprType sig.Dom} → Term sig Γ ty → Prop
  | .tarski _, t =>
      let I₁ : DomainInterpretation sig M₁ :=
        ⟨dom, conn₁, funTarski₁, funKleisli₁, funNesy₁, relTarski₁, relKleisli₁, relNesy₁, quan₁⟩
      let I₂ : DomainInterpretation sig M₂ :=
        ⟨dom, conn₂, funTarski₂, funKleisli₂, funNesy₂, relTarski₂, relKleisli₂, relNesy₂, quan₂⟩
      ∀ ν : I₁.Valuation Γ, (sem I₁ t ν).down = (sem I₂ t ν).down
  | .monadic _, t =>
      let I₁ : DomainInterpretation sig M₁ :=
        ⟨dom, conn₁, funTarski₁, funKleisli₁, funNesy₁, relTarski₁, relKleisli₁, relNesy₁, quan₁⟩
      let I₂ : DomainInterpretation sig M₂ :=
        ⟨dom, conn₂, funTarski₂, funKleisli₂, funNesy₂, relTarski₂, relKleisli₂, relNesy₂, quan₂⟩
      ∀ ν : I₁.Valuation Γ, φ.app (sem I₁ t ν) = sem I₂ t ν

mutual

private theorem sem_map_monadHom_sameDom {sig : DomainSignature} {M₁ : Type → Type v₁}
    {M₂ : Type → Type v₂} [Monad M₁] [Monad M₂] (φ : TypeMonadHom M₁ M₂)
    (dom : sig.Dom → Type)
    (conn₁ conn₂ : (c : sig.Conn) → (Fin (sig.connAri c) → Bool) → Bool)
    (funTarski₁ funTarski₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom}, sig.FunTarski args out → HList dom args → dom out)
    (funKleisli₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₁ (dom out))
    (funKleisli₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₂ (dom out))
    (funNesy₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₁ (dom s)) args → M₁ (dom out))
    (funNesy₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₂ (dom s)) args → M₂ (dom out))
    (relTarski₁ relTarski₂ : ∀ {args : List sig.Dom}, sig.RelTarski args → HList dom args → Bool)
    (relKleisli₁ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₁ Bool)
    (relKleisli₂ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₂ Bool)
    (relNesy₁ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₁ (dom s)) args → M₁ Bool)
    (relNesy₂ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₂ (dom s)) args → M₂ Bool)
    (quan₁ : sig.Quan → (S : sig.Dom) → (dom S → M₁ Bool) → M₁ Bool)
    (quan₂ : sig.Quan → (S : sig.Dom) → (dom S → M₂ Bool) → M₂ Bool)
    (hconn : ∀ c bs, conn₁ c bs = conn₂ c bs)
    (hfunT : ∀ {args out} f xs, funTarski₁ (args := args) (out := out) f xs = funTarski₂ f xs)
    (hfunK : ∀ {args out} f xs,
      φ.app (funKleisli₁ (args := args) (out := out) f xs) = funKleisli₂ f xs)
    (hfunN : ∀ {args out} f ms,
      φ.app (funNesy₁ (args := args) (out := out) f ms) =
        funNesy₂ f (ms.map (fun _ m ↦ φ.app m)))
    (hrelT : ∀ {args} R xs, relTarski₁ (args := args) R xs = relTarski₂ R xs)
    (hrelK : ∀ {args} R xs, φ.app (relKleisli₁ (args := args) R xs) = relKleisli₂ R xs)
    (hrelN : ∀ {args} R ms,
      φ.app (relNesy₁ (args := args) R ms) = relNesy₂ R (ms.map (fun _ m ↦ φ.app m)))
    (hquan : ∀ Q S f, φ.app (quan₁ Q S f) = quan₂ Q S (fun a ↦ φ.app (f a))) :
    ∀ {Γ : List (TarskiType sig.Dom)} {ty : ExprType sig.Dom} (t : Term sig Γ ty),
      MapHomProp φ dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁ funKleisli₂
        funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁ relNesy₂
        quan₁ quan₂ t
  | _, .tarski _, .var _ => fun _ ↦ by rw [sem_var, sem_var]
  | _, .tarski _, .appFunTarski f ts => fun ν ↦ by
      dsimp only [MapHomProp]
      rw [sem_appFunTarski, sem_appFunTarski,
        semTarskiList_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
          funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
          relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan ts ν]
      exact hfunT f _
  | _, .monadic _, .appFunKleisli f ts => fun ν ↦ by
      dsimp only [MapHomProp]
      rw [sem_appFunKleisli, sem_appFunKleisli, hfunK f,
        semTarskiList_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂
          funKleisli₁ funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂
          relNesy₁ relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan ts ν]
  | _, .monadic _, .appFunNesy f ts => fun ν ↦ by
      dsimp only [MapHomProp]
      rw [sem_appFunNesy, sem_appFunNesy, hfunN f,
        semMonadicList_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂
          funKleisli₁ funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂
          relNesy₁ relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan ts ν]
  | _, .tarski _, .appRelTarski R ts => fun ν ↦ by
      dsimp only [MapHomProp]
      rw [sem_appRelTarski, sem_appRelTarski,
        semTarskiList_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
          funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
          relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan ts ν]
      exact hrelT R _
  | _, .monadic _, .appRelKleisli R ts => fun ν ↦ by
      dsimp only [MapHomProp]
      rw [sem_appRelKleisli, sem_appRelKleisli, hrelK R,
        semTarskiList_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂
          funKleisli₁ funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂
          relNesy₁ relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan ts ν]
  | _, .monadic _, .appRelNesy R ts => fun ν ↦ by
      dsimp only [MapHomProp]
      rw [sem_appRelNesy, sem_appRelNesy, hrelN R,
        semMonadicList_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂
          funKleisli₁ funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂
          relNesy₁ relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan ts ν]
  | _, .tarski _, .appConn c ts => fun ν ↦ by
      dsimp only [MapHomProp]
      rw [sem_appConn, sem_appConn]
      have hsub :
          (fun i ↦ (sem ⟨dom, conn₁, funTarski₁, funKleisli₁, funNesy₁, relTarski₁,
              relKleisli₁, relNesy₁, quan₁⟩ (ts i) ν).down) =
            (fun i ↦ (sem ⟨dom, conn₂, funTarski₂, funKleisli₂, funNesy₂, relTarski₂,
              relKleisli₂, relNesy₂, quan₂⟩ (ts i) ν).down) := by
        funext i
        exact sem_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
          funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
          relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan (ts i) ν
      dsimp only
      rw [hsub]
      exact hconn c _
  | _, .monadic _, .ret t => fun ν ↦ by
      dsimp only [MapHomProp]
      rw [sem_ret, sem_ret, φ.map_pure]
      congr 1
      exact sem_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
        funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
        relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan t ν
  | _, .monadic _, .doBlock ts body => fun ν ↦ by
      dsimp only [MapHomProp]
      rw [sem_doBlock, sem_doBlock, φ.map_bindHList,
        semMonadicBindList_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂
          funKleisli₁ funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂
          relNesy₁ relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan ts ν]
      congr 1
      funext as
      exact sem_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
        funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
        relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan body (as.append ν)
  | _, .monadic _, .quant Q S body => fun ν ↦ by
      dsimp only [MapHomProp]
      rw [sem_quant, sem_quant, hquan]
      congr 1
      funext a
      exact sem_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
        funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
        relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan body (.cons a ν)

private theorem semTarskiList_map_monadHom_sameDom {sig : DomainSignature} {M₁ : Type → Type v₁}
    {M₂ : Type → Type v₂} [Monad M₁] [Monad M₂] (φ : TypeMonadHom M₁ M₂)
    (dom : sig.Dom → Type)
    (conn₁ conn₂ : (c : sig.Conn) → (Fin (sig.connAri c) → Bool) → Bool)
    (funTarski₁ funTarski₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom}, sig.FunTarski args out → HList dom args → dom out)
    (funKleisli₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₁ (dom out))
    (funKleisli₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₂ (dom out))
    (funNesy₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₁ (dom s)) args → M₁ (dom out))
    (funNesy₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₂ (dom s)) args → M₂ (dom out))
    (relTarski₁ relTarski₂ : ∀ {args : List sig.Dom}, sig.RelTarski args → HList dom args → Bool)
    (relKleisli₁ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₁ Bool)
    (relKleisli₂ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₂ Bool)
    (relNesy₁ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₁ (dom s)) args → M₁ Bool)
    (relNesy₂ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₂ (dom s)) args → M₂ Bool)
    (quan₁ : sig.Quan → (S : sig.Dom) → (dom S → M₁ Bool) → M₁ Bool)
    (quan₂ : sig.Quan → (S : sig.Dom) → (dom S → M₂ Bool) → M₂ Bool)
    (hconn : ∀ c bs, conn₁ c bs = conn₂ c bs)
    (hfunT : ∀ {args out} f xs, funTarski₁ (args := args) (out := out) f xs = funTarski₂ f xs)
    (hfunK : ∀ {args out} f xs,
      φ.app (funKleisli₁ (args := args) (out := out) f xs) = funKleisli₂ f xs)
    (hfunN : ∀ {args out} f ms,
      φ.app (funNesy₁ (args := args) (out := out) f ms) =
        funNesy₂ f (ms.map (fun _ m ↦ φ.app m)))
    (hrelT : ∀ {args} R xs, relTarski₁ (args := args) R xs = relTarski₂ R xs)
    (hrelK : ∀ {args} R xs, φ.app (relKleisli₁ (args := args) R xs) = relKleisli₂ R xs)
    (hrelN : ∀ {args} R ms,
      φ.app (relNesy₁ (args := args) R ms) = relNesy₂ R (ms.map (fun _ m ↦ φ.app m)))
    (hquan : ∀ Q S f, φ.app (quan₁ Q S f) = quan₂ Q S (fun a ↦ φ.app (f a))) :
    ∀ {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom} (ts : TarskiTermList sig Γ args)
      (ν : HList (DomainInterpretation.mk dom conn₁ funTarski₁ funKleisli₁ funNesy₁
        relTarski₁ relKleisli₁ relNesy₁ quan₁).interpTarskiType Γ),
      semTarskiList ⟨dom, conn₁, funTarski₁, funKleisli₁, funNesy₁, relTarski₁, relKleisli₁,
          relNesy₁, quan₁⟩ ts ν =
        semTarskiList ⟨dom, conn₂, funTarski₂, funKleisli₂, funNesy₂, relTarski₂, relKleisli₂,
          relNesy₂, quan₂⟩ ts ν
  | _, [], .nil, _ => by rw [semTarskiList_nil, semTarskiList_nil]
  | _, _ :: _, .cons t ts, ν => by
      rw [semTarskiList_cons, semTarskiList_cons]
      have ht := sem_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
        funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
        relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan t ν
      have hts := semTarskiList_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂
        funKleisli₁ funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂
        relNesy₁ relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan ts ν
      exact congrArg₂ (HList.cons (F := dom)) ht hts

private theorem semMonadicList_map_monadHom_sameDom {sig : DomainSignature} {M₁ : Type → Type v₁}
    {M₂ : Type → Type v₂} [Monad M₁] [Monad M₂] (φ : TypeMonadHom M₁ M₂)
    (dom : sig.Dom → Type)
    (conn₁ conn₂ : (c : sig.Conn) → (Fin (sig.connAri c) → Bool) → Bool)
    (funTarski₁ funTarski₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom}, sig.FunTarski args out → HList dom args → dom out)
    (funKleisli₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₁ (dom out))
    (funKleisli₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₂ (dom out))
    (funNesy₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₁ (dom s)) args → M₁ (dom out))
    (funNesy₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₂ (dom s)) args → M₂ (dom out))
    (relTarski₁ relTarski₂ : ∀ {args : List sig.Dom}, sig.RelTarski args → HList dom args → Bool)
    (relKleisli₁ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₁ Bool)
    (relKleisli₂ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₂ Bool)
    (relNesy₁ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₁ (dom s)) args → M₁ Bool)
    (relNesy₂ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₂ (dom s)) args → M₂ Bool)
    (quan₁ : sig.Quan → (S : sig.Dom) → (dom S → M₁ Bool) → M₁ Bool)
    (quan₂ : sig.Quan → (S : sig.Dom) → (dom S → M₂ Bool) → M₂ Bool)
    (hconn : ∀ c bs, conn₁ c bs = conn₂ c bs)
    (hfunT : ∀ {args out} f xs, funTarski₁ (args := args) (out := out) f xs = funTarski₂ f xs)
    (hfunK : ∀ {args out} f xs,
      φ.app (funKleisli₁ (args := args) (out := out) f xs) = funKleisli₂ f xs)
    (hfunN : ∀ {args out} f ms,
      φ.app (funNesy₁ (args := args) (out := out) f ms) =
        funNesy₂ f (ms.map (fun _ m ↦ φ.app m)))
    (hrelT : ∀ {args} R xs, relTarski₁ (args := args) R xs = relTarski₂ R xs)
    (hrelK : ∀ {args} R xs, φ.app (relKleisli₁ (args := args) R xs) = relKleisli₂ R xs)
    (hrelN : ∀ {args} R ms,
      φ.app (relNesy₁ (args := args) R ms) = relNesy₂ R (ms.map (fun _ m ↦ φ.app m)))
    (hquan : ∀ Q S f, φ.app (quan₁ Q S f) = quan₂ Q S (fun a ↦ φ.app (f a))) :
    ∀ {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom} (ts : MonadicTermList sig Γ args)
      (ν : HList (DomainInterpretation.mk dom conn₁ funTarski₁ funKleisli₁ funNesy₁
        relTarski₁ relKleisli₁ relNesy₁ quan₁).interpTarskiType Γ),
      (semMonadicList ⟨dom, conn₁, funTarski₁, funKleisli₁, funNesy₁, relTarski₁, relKleisli₁,
          relNesy₁, quan₁⟩ ts ν).map (fun _ m ↦ φ.app m) =
        semMonadicList ⟨dom, conn₂, funTarski₂, funKleisli₂, funNesy₂, relTarski₂, relKleisli₂,
          relNesy₂, quan₂⟩ ts ν
  | _, [], .nil, _ => by rw [semMonadicList_nil, semMonadicList_nil, HList.map_nil]
  | _, _ :: _, .cons t ts, ν => by
      rw [semMonadicList_cons, semMonadicList_cons, HList.map_cons]
      have ht := sem_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
        funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
        relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan t ν
      have hts := semMonadicList_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂
        funKleisli₁ funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂
        relNesy₁ relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan ts ν
      exact congrArg₂ (HList.cons (F := fun s ↦ M₂ (dom s))) ht hts

private theorem semMonadicBindList_map_monadHom_sameDom {sig : DomainSignature}
    {M₁ : Type → Type v₁} {M₂ : Type → Type v₂} [Monad M₁] [Monad M₂] (φ : TypeMonadHom M₁ M₂)
    (dom : sig.Dom → Type)
    (conn₁ conn₂ : (c : sig.Conn) → (Fin (sig.connAri c) → Bool) → Bool)
    (funTarski₁ funTarski₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom}, sig.FunTarski args out → HList dom args → dom out)
    (funKleisli₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₁ (dom out))
    (funKleisli₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunKleisli args out → HList dom args → M₂ (dom out))
    (funNesy₁ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₁ (dom s)) args → M₁ (dom out))
    (funNesy₂ :
      ∀ {args : List sig.Dom} {out : sig.Dom},
        sig.FunNesy args out → HList (fun s ↦ M₂ (dom s)) args → M₂ (dom out))
    (relTarski₁ relTarski₂ : ∀ {args : List sig.Dom}, sig.RelTarski args → HList dom args → Bool)
    (relKleisli₁ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₁ Bool)
    (relKleisli₂ : ∀ {args : List sig.Dom}, sig.RelKleisli args → HList dom args → M₂ Bool)
    (relNesy₁ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₁ (dom s)) args → M₁ Bool)
    (relNesy₂ :
      ∀ {args : List sig.Dom}, sig.RelNesy args → HList (fun s ↦ M₂ (dom s)) args → M₂ Bool)
    (quan₁ : sig.Quan → (S : sig.Dom) → (dom S → M₁ Bool) → M₁ Bool)
    (quan₂ : sig.Quan → (S : sig.Dom) → (dom S → M₂ Bool) → M₂ Bool)
    (hconn : ∀ c bs, conn₁ c bs = conn₂ c bs)
    (hfunT : ∀ {args out} f xs, funTarski₁ (args := args) (out := out) f xs = funTarski₂ f xs)
    (hfunK : ∀ {args out} f xs,
      φ.app (funKleisli₁ (args := args) (out := out) f xs) = funKleisli₂ f xs)
    (hfunN : ∀ {args out} f ms,
      φ.app (funNesy₁ (args := args) (out := out) f ms) =
        funNesy₂ f (ms.map (fun _ m ↦ φ.app m)))
    (hrelT : ∀ {args} R xs, relTarski₁ (args := args) R xs = relTarski₂ R xs)
    (hrelK : ∀ {args} R xs, φ.app (relKleisli₁ (args := args) R xs) = relKleisli₂ R xs)
    (hrelN : ∀ {args} R ms,
      φ.app (relNesy₁ (args := args) R ms) = relNesy₂ R (ms.map (fun _ m ↦ φ.app m)))
    (hquan : ∀ Q S f, φ.app (quan₁ Q S f) = quan₂ Q S (fun a ↦ φ.app (f a))) :
    ∀ {Γ : List (TarskiType sig.Dom)} {binds : List (TarskiType sig.Dom)}
      (ts : MonadicBindList sig Γ binds)
      (ν : HList (DomainInterpretation.mk dom conn₁ funTarski₁ funKleisli₁ funNesy₁
        relTarski₁ relKleisli₁ relNesy₁ quan₁).interpTarskiType Γ),
      (semMonadicBindList ⟨dom, conn₁, funTarski₁, funKleisli₁, funNesy₁, relTarski₁, relKleisli₁,
          relNesy₁, quan₁⟩ ts ν).map (fun _ m ↦ φ.app m) =
        semMonadicBindList ⟨dom, conn₂, funTarski₂, funKleisli₂, funNesy₂, relTarski₂, relKleisli₂,
          relNesy₂, quan₂⟩ ts ν
  | _, [], .nil, _ => by rw [semMonadicBindList_nil, semMonadicBindList_nil, HList.map_nil]
  | _, _ :: _, .cons t ts, ν => by
      rw [semMonadicBindList_cons, semMonadicBindList_cons, HList.map_cons]
      have ht := sem_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂ funKleisli₁
        funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂ relNesy₁
        relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan t ν
      have hts := semMonadicBindList_map_monadHom_sameDom φ dom conn₁ conn₂ funTarski₁ funTarski₂
        funKleisli₁ funKleisli₂ funNesy₁ funNesy₂ relTarski₁ relTarski₂ relKleisli₁ relKleisli₂
        relNesy₁ relNesy₂ quan₁ quan₂ hconn hfunT hfunK hfunN hrelT hrelK hrelN hquan ts ν
      exact congrArg₂ (HList.cons (F := fun T ↦ M₂ _)) ht hts

end

/-- General monad-morphism transfer theorem for Definition 4 (`sem`): any monad morphism
$\varphi : \mathcal{M}_1 \to \mathcal{M}_2$ (`TypeMonadHom M₁ M₂`) intertwining the domain
interpretations $\mathcal{I}_1$ and $\mathcal{I}_2$ (with common domain sorts
`hdom : I₁.dom = I₂.dom`) commutes with the denotational semantics of every monadic term or
formula $\varphi_{\mathrm{prog}}$ across all $\mathbf{do}$-blocks, Tarskian/Kleisli/Nesy
applications, connectives, and quantifiers (Appendix A, Proposition 7 `\label{prop:pointwise}`,
lines 656–662). -/
theorem sem_map_monadHom {sig : DomainSignature} {M₁ : Type → Type v₁} {M₂ : Type → Type v₂}
    [Monad M₁] [Monad M₂] (φ : TypeMonadHom M₁ M₂)
    (I₁ : DomainInterpretation sig M₁) (I₂ : DomainInterpretation sig M₂)
    (hdom : I₁.dom = I₂.dom)
    (hconn : ∀ c bs, I₁.conn c bs = I₂.conn c bs)
    (hfunT : ∀ {args out} (f : sig.FunTarski args out)
      (xs : HList I₁.dom args) (ys : HList I₂.dom args),
      HEq xs ys → HEq (I₁.funTarski f xs) (I₂.funTarski f ys))
    (hfunK : ∀ {args out} (f : sig.FunKleisli args out)
      (xs : HList I₁.dom args) (ys : HList I₂.dom args),
      HEq xs ys → HEq (φ.app (I₁.funKleisli f xs)) (I₂.funKleisli f ys))
    (hfunN : ∀ {args out} (f : sig.FunNesy args out)
      (ms : HList (fun s ↦ M₁ (I₁.dom s)) args)
      (ns : HList (fun s ↦ M₂ (I₂.dom s)) args),
      HEq (ms.map (fun _ m ↦ φ.app m)) ns → HEq (φ.app (I₁.funNesy f ms)) (I₂.funNesy f ns))
    (hrelT : ∀ {args} (R : sig.RelTarski args)
      (xs : HList I₁.dom args) (ys : HList I₂.dom args),
      HEq xs ys → I₁.relTarski R xs = I₂.relTarski R ys)
    (hrelK : ∀ {args} (R : sig.RelKleisli args)
      (xs : HList I₁.dom args) (ys : HList I₂.dom args),
      HEq xs ys → φ.app (I₁.relKleisli R xs) = I₂.relKleisli R ys)
    (hrelN : ∀ {args} (R : sig.RelNesy args)
      (ms : HList (fun s ↦ M₁ (I₁.dom s)) args)
      (ns : HList (fun s ↦ M₂ (I₂.dom s)) args),
      HEq (ms.map (fun _ m ↦ φ.app m)) ns → φ.app (I₁.relNesy R ms) = I₂.relNesy R ns)
    (hquan : ∀ Q S (f₁ : I₁.dom S → M₁ Bool) (f₂ : I₂.dom S → M₂ Bool),
      (∀ a₁ a₂, HEq a₁ a₂ → φ.app (f₁ a₁) = f₂ a₂) → φ.app (I₁.quan Q S f₁) = I₂.quan Q S f₂)
    {Γ : List (TarskiType sig.Dom)} {U : TarskiType sig.Dom}
    (t : Term sig Γ (.monadic U))
    (ν₁ : I₁.Valuation Γ) (ν₂ : I₂.Valuation Γ) (hν : HEq ν₁ ν₂) :
    HEq (φ.app (sem I₁ t ν₁)) (sem I₂ t ν₂) := by
  rcases I₁ with ⟨dom₁, c₁, fT₁, fK₁, fN₁, rT₁, rK₁, rN₁, q₁⟩
  rcases I₂ with ⟨dom₂, c₂, fT₂, fK₂, fN₂, rT₂, rK₂, rN₂, q₂⟩
  dsimp only at hdom
  subst hdom
  cases eq_of_heq hν
  exact heq_of_eq <|
    sem_map_monadHom_sameDom φ dom₁ c₁ c₂ fT₁ fT₂ fK₁ fK₂ fN₁ fN₂ rT₁ rT₂ rK₁ rK₂ rN₁ rN₂ q₁ q₂
      hconn (fun f xs ↦ eq_of_heq (hfunT f xs xs HEq.rfl))
      (fun f xs ↦ eq_of_heq (hfunK f xs xs HEq.rfl))
      (fun f ms ↦ eq_of_heq (hfunN f ms (ms.map (fun _ m ↦ φ.app m)) HEq.rfl))
      (fun R xs ↦ hrelT R xs xs HEq.rfl) (fun R xs ↦ hrelK R xs xs HEq.rfl)
      (fun R ms ↦ hrelN R ms (ms.map (fun _ m ↦ φ.app m)) HEq.rfl)
      (fun Q S f ↦ hquan Q S f (fun a ↦ φ.app (f a)) (fun a₁ a₂ h ↦ by cases eq_of_heq h; rfl))
      t ν₁

end MonadMorphismTransfer

end Papers.arxiv_2606_19279
