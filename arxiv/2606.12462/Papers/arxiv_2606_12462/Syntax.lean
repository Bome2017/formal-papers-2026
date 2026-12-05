module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Chaitin and of the surprise incompleteness Theorem", arXiv:2606.12462,
   https://arxiv.org/abs/2606.12462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12462.Pairing

/-!
# Guard's Basic Recursive Arithmetic: Syntax, Derivability, Semantics, and Gödel Coding

Defines the quantifier-free formal system `T` of Basic Recursive Arithmetic in the formulation
of Guard (1963) with Shoenfield's notation (`arXiv:2606.12462`, Sections 1 and 5):

- Unary primitive recursive combinators `Fun` (`zero`, `succ`, `left`, `right`, `pair`, `comp`,
  `prec`), closed under composition, pairing, and primitive recursion.
- Terms `Term` with variables `x₀, x₁, ...`, numerals `k_n = s^n(O)`, Cantor pairing, and
  combinator application.
- Quantifier-free open formulas `Formula` (`=`, `¬`, `⊃`, with derived `∧`, `∨`, `≠`).
- Explicit derivation trees `Deriv : Formula → Type` with propositional, equality, Peano,
  combinator, and Cantor-pairing axioms plus modus ponens, substitution, and quantifier-free
  induction, together with `Thm A := Nonempty (Deriv A)`.
- Standard interpretation in `Nat`, soundness `Deriv.sound`, and consistency `T_consistent`.
- Injective Gödel encodings `codeFun`, `codeTerm`, `codeFormula` and bracket abstraction
  `abstract`, `abstract2`, `abstract3`.

## Main definitions

- `Fun`, `Term`, `Formula`, `Deriv`, `Thm`
- `evalFun`, `evalTerm`, `evalForm`
- `codeFun`, `codeTerm`, `codeFormula`
- `abstract`, `abstract2`, `abstract3`

## Main results

- `Deriv.sound`: every derivable formula of `T` holds under every valuation in `Nat`.
- `T_consistent`: `T` does not derive `O = s(O)`.
- `codeFun_injective`, `codeTerm_injective`, `codeFormula_injective`.
-/

public section

namespace Papers.arxiv_2606_12462

/-- Primitive recursive unary combinators `Fun` of Guard's Basic Recursive Arithmetic `T`. -/
public inductive Fun : Type
  | zero : Fun
  | succ : Fun
  | left : Fun
  | right : Fun
  | pair : Fun → Fun → Fun
  | comp : Fun → Fun → Fun
  | prec : Fun → Fun → Fun
  deriving DecidableEq, Repr

/-- Number of nodes in the combinator syntax tree of `f : Fun`. -/
public def astSize : Fun → Nat
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .pair f g => 1 + astSize f + astSize g
  | .comp f g => 1 + astSize f + astSize g
  | .prec f g => 1 + astSize f + astSize g

@[simp] public theorem astSize_zero : astSize .zero = 1 := by rfl
@[simp] public theorem astSize_succ : astSize .succ = 1 := by rfl
@[simp] public theorem astSize_left : astSize .left = 1 := by rfl
@[simp] public theorem astSize_right : astSize .right = 1 := by rfl
@[simp] public theorem astSize_pair (f g : Fun) :
    astSize (.pair f g) = 1 + astSize f + astSize g := by rfl
@[simp] public theorem astSize_comp (f g : Fun) :
    astSize (.comp f g) = 1 + astSize f + astSize g := by rfl
@[simp] public theorem astSize_prec (f g : Fun) :
    astSize (.prec f g) = 1 + astSize f + astSize g := by rfl

/-- Standard denotation of a combinator `f : Fun` as a primitive recursive function `Nat → Nat`. -/
public def evalFun : Fun → Nat → Nat
  | .zero, _ => 0
  | .succ, x => x + 1
  | .left, x => cantorLeft x
  | .right, x => cantorRight x
  | .pair f g, x => cantorPair (evalFun f x) (evalFun g x)
  | .comp f g, x => evalFun f (evalFun g x)
  | .prec f g, x =>
    let a := cantorLeft x
    let n := cantorRight x
    Nat.rec (evalFun f a) (fun m ih ↦ evalFun g (cantorPair a (cantorPair m ih))) n

@[simp] public theorem evalFun_zero (x : Nat) : evalFun .zero x = 0 := by rfl
@[simp] public theorem evalFun_succ (x : Nat) : evalFun .succ x = x + 1 := by rfl
@[simp] public theorem evalFun_left (x : Nat) : evalFun .left x = cantorLeft x := by rfl
@[simp] public theorem evalFun_right (x : Nat) : evalFun .right x = cantorRight x := by rfl
@[simp] public theorem evalFun_pair (f g : Fun) (x : Nat) :
    evalFun (.pair f g) x = cantorPair (evalFun f x) (evalFun g x) := by rfl
@[simp] public theorem evalFun_comp (f g : Fun) (x : Nat) :
    evalFun (.comp f g) x = evalFun f (evalFun g x) := by rfl

private def evalPrecAux (f g : Fun) (a : Nat) : Nat → Nat
  | 0 => evalFun f a
  | n + 1 => evalFun g (cantorPair a (cantorPair n (evalPrecAux f g a n)))

private theorem evalFun_prec_eq (f g : Fun) (x : Nat) :
    evalFun (.prec f g) x = evalPrecAux f g (cantorLeft x) (cantorRight x) := by
  let a := cantorLeft x
  have h : ∀ n : Nat,
      (Nat.rec (motive := fun _ ↦ Nat) (evalFun f a)
        (fun m ih ↦ evalFun g (cantorPair a (cantorPair m ih))) n) = evalPrecAux f g a n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => exact congrArg (fun z ↦ evalFun g (cantorPair a (cantorPair k z))) ih
  exact h (cantorRight x)

/-- Base case of primitive recursion evaluation `evalFun (prec f g) ⟨a, 0⟩ = evalFun f a`. -/
@[simp]
public theorem evalFun_prec_zero (f g : Fun) (a : Nat) :
    evalFun (.prec f g) (cantorPair a 0) = evalFun f a := by
  rw [evalFun_prec_eq, cantorLeft_cantorPair, cantorRight_cantorPair]
  rfl

/-- Step case of primitive recursion evaluation. -/
@[simp]
public theorem evalFun_prec_succ (f g : Fun) (a n : Nat) :
    evalFun (.prec f g) (cantorPair a (n + 1)) =
      evalFun g (cantorPair a (cantorPair n (evalFun (.prec f g) (cantorPair a n)))) := by
  rw [evalFun_prec_eq, evalFun_prec_eq]
  simp only [cantorLeft_cantorPair, cantorRight_cantorPair]
  rfl

/-- Object terms of Guard's Basic Recursive Arithmetic `T`. -/
public inductive Term : Type
  | var : Nat → Term
  | zero : Term
  | succ : Term → Term
  | pair : Term → Term → Term
  | app : Fun → Term → Term
  deriving DecidableEq, Repr

/-- Object numeral `k_n = s^n(O)`. -/
@[expose]
public def numeral : Nat → Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

@[simp] public theorem numeral_zero : numeral 0 = .zero := rfl
@[simp] public theorem numeral_succ (n : Nat) : numeral (n + 1) = .succ (numeral n) := rfl

/-- Single-variable term substitution `t[x_v := s]`. -/
@[expose]
public def Term.subst : Term → Nat → Term → Term
  | .var i, v, s => if i = v then s else .var i
  | .zero, _, _ => .zero
  | .succ t, v, s => .succ (t.subst v s)
  | .pair t₁ t₂, v, s => .pair (t₁.subst v s) (t₂.subst v s)
  | .app f t, v, s => .app f (t.subst v s)

@[simp] public theorem Term.subst_var (v : Nat) (s : Term) (i : Nat) :
    (Term.var i).subst v s = if i = v then s else .var i := rfl
@[simp] public theorem Term.subst_zero (v : Nat) (s : Term) :
    Term.zero.subst v s = .zero := rfl
@[simp] public theorem Term.subst_succ (v : Nat) (s t : Term) :
    (Term.succ t).subst v s = .succ (t.subst v s) := rfl
@[simp] public theorem Term.subst_pair (v : Nat) (s t₁ t₂ : Term) :
    (Term.pair t₁ t₂).subst v s = .pair (t₁.subst v s) (t₂.subst v s) := rfl
@[simp] public theorem Term.subst_app (v : Nat) (s : Term) (f : Fun) (t : Term) :
    (Term.app f t).subst v s = .app f (t.subst v s) := rfl

/-- Numerals are closed under substitution. -/
@[simp]
public theorem Term.subst_numeral (v : Nat) (s : Term) (n : Nat) :
    (numeral n).subst v s = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral_succ, Term.subst_succ, ih]

/-- Substituting a variable for itself leaves a term unchanged. -/
@[simp]
public theorem Term.subst_self (v : Nat) (t : Term) : t.subst v (.var v) = t := by
  induction t with
  | var i =>
    simp only [Term.subst_var]
    split
    · rename_i h; rw [h]
    · rfl
  | zero => rfl
  | succ t ih => simp only [Term.subst_succ, ih]
  | pair t₁ t₂ ih₁ ih₂ => simp only [Term.subst_pair, ih₁, ih₂]
  | app f t ih => simp only [Term.subst_app, ih]

/-- Standard evaluation of a `Term` under variable assignment `ρ : Nat → Nat`. -/
public def evalTerm (ρ : Nat → Nat) : Term → Nat
  | .var i => ρ i
  | .zero => 0
  | .succ t => evalTerm ρ t + 1
  | .pair t₁ t₂ => cantorPair (evalTerm ρ t₁) (evalTerm ρ t₂)
  | .app f t => evalFun f (evalTerm ρ t)

@[simp] public theorem evalTerm_var (ρ : Nat → Nat) (i : Nat) :
    evalTerm ρ (.var i) = ρ i := by rfl
@[simp] public theorem evalTerm_zero (ρ : Nat → Nat) :
    evalTerm ρ .zero = 0 := by rfl
@[simp] public theorem evalTerm_succ (ρ : Nat → Nat) (t : Term) :
    evalTerm ρ (.succ t) = evalTerm ρ t + 1 := by rfl
@[simp] public theorem evalTerm_pair (ρ : Nat → Nat) (t₁ t₂ : Term) :
    evalTerm ρ (.pair t₁ t₂) = cantorPair (evalTerm ρ t₁) (evalTerm ρ t₂) := by rfl
@[simp] public theorem evalTerm_app (ρ : Nat → Nat) (f : Fun) (t : Term) :
    evalTerm ρ (.app f t) = evalFun f (evalTerm ρ t) := by rfl

/-- Numerals evaluate to their natural-number values under every valuation. -/
@[simp]
public theorem evalTerm_numeral (ρ : Nat → Nat) (n : Nat) : evalTerm ρ (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral_succ, evalTerm_succ, ih]

/-- Semantic substitution lemma for terms. -/
public theorem evalTerm_subst (ρ : Nat → Nat) (v : Nat) (s t : Term) :
    evalTerm ρ (t.subst v s) = evalTerm (fun i ↦ if i = v then evalTerm ρ s else ρ i) t := by
  induction t with
  | var i =>
    simp only [Term.subst_var]
    split <;> simp only [evalTerm_var, ↓reduceIte, *]
  | zero => rfl
  | succ t ih => simp only [Term.subst_succ, evalTerm_succ, ih]
  | pair t₁ t₂ ih₁ ih₂ => simp only [Term.subst_pair, evalTerm_pair, ih₁, ih₂]
  | app f t ih => simp only [Term.subst_app, evalTerm_app, ih]

/-- Quantifier-free open formulas of Basic Recursive Arithmetic `T`. -/
public inductive Formula : Type
  | eq : Term → Term → Formula
  | neg : Formula → Formula
  | imp : Formula → Formula → Formula
  deriving DecidableEq, Repr

/-- Canonical falsehood `O = s(O)` of `arXiv:2606.12462`, Section 6. -/
@[expose]
public def falseFormula : Formula := .eq .zero (.succ .zero)

/-- Derived conjunction `A ∧ B := ¬(A ⊃ ¬B)`. -/
@[expose]
public def Formula.conj (A B : Formula) : Formula := .neg (.imp A (.neg B))

/-- Derived disjunction `A ∨ B := ¬A ⊃ B`. -/
@[expose]
public def Formula.disj (A B : Formula) : Formula := .imp (.neg A) B

/-- Derived disequality `t ≠ u := ¬(t = u)`. -/
@[expose]
public def Formula.neq (t u : Term) : Formula := .neg (.eq t u)

/-- Single-variable formula substitution `A[x_v := s]`. -/
@[expose]
public def Formula.subst : Formula → Nat → Term → Formula
  | .eq t₁ t₂, v, s => .eq (t₁.subst v s) (t₂.subst v s)
  | .neg A, v, s => .neg (A.subst v s)
  | .imp A B, v, s => .imp (A.subst v s) (B.subst v s)

@[simp] public theorem Formula.subst_eq (v : Nat) (s t₁ t₂ : Term) :
    (Formula.eq t₁ t₂).subst v s = .eq (t₁.subst v s) (t₂.subst v s) := rfl
@[simp] public theorem Formula.subst_neg (v : Nat) (s : Term) (A : Formula) :
    (Formula.neg A).subst v s = .neg (A.subst v s) := rfl
@[simp] public theorem Formula.subst_imp (v : Nat) (s : Term) (A B : Formula) :
    (Formula.imp A B).subst v s = .imp (A.subst v s) (B.subst v s) := rfl

/-- Standard truth semantics of open formulas under valuation `ρ : Nat → Nat`. -/
public def evalForm (ρ : Nat → Nat) : Formula → Prop
  | .eq t₁ t₂ => evalTerm ρ t₁ = evalTerm ρ t₂
  | .neg A => ¬ evalForm ρ A
  | .imp A B => evalForm ρ A → evalForm ρ B

@[simp] public theorem evalForm_eq (ρ : Nat → Nat) (t₁ t₂ : Term) :
    evalForm ρ (.eq t₁ t₂) ↔ evalTerm ρ t₁ = evalTerm ρ t₂ := Iff.rfl
@[simp] public theorem evalForm_neg (ρ : Nat → Nat) (A : Formula) :
    evalForm ρ (.neg A) ↔ ¬ evalForm ρ A := Iff.rfl
@[simp] public theorem evalForm_imp (ρ : Nat → Nat) (A B : Formula) :
    evalForm ρ (.imp A B) ↔ (evalForm ρ A → evalForm ρ B) := Iff.rfl

/-- Semantic substitution lemma for formulas. -/
public theorem evalForm_subst (ρ : Nat → Nat) (v : Nat) (s : Term) (A : Formula) :
    evalForm ρ (A.subst v s) ↔
      evalForm (fun i ↦ if i = v then evalTerm ρ s else ρ i) A := by
  induction A with
  | eq t₁ t₂ =>
    simp only [Formula.subst_eq, evalForm_eq, evalTerm_subst]
  | neg A ih =>
    simp only [Formula.subst_neg, evalForm_neg, ih]
  | imp A B ihA ihB =>
    simp only [Formula.subst_imp, evalForm_imp, ihA, ihB]

/-- Explicit derivation trees of Guard's Basic Recursive Arithmetic `T` (`arXiv:2606.12462`). -/
public inductive Deriv : Formula → Type
  | axK (A B : Formula) : Deriv (.imp A (.imp B A))
  | axS (A B C : Formula) :
      Deriv (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | axContra (A B : Formula) : Deriv (.imp (.imp (.neg B) (.neg A)) (.imp A B))
  | axRefl (t : Term) : Deriv (.eq t t)
  | axSymm (t u : Term) : Deriv (.imp (.eq t u) (.eq u t))
  | axTrans (t u w : Term) : Deriv (.imp (.eq t u) (.imp (.eq u w) (.eq t w)))
  | axCongSucc (t u : Term) : Deriv (.imp (.eq t u) (.eq (.succ t) (.succ u)))
  | axCongPair (t₁ u₁ t₂ u₂ : Term) :
      Deriv (.imp (.eq t₁ u₁) (.imp (.eq t₂ u₂) (.eq (.pair t₁ t₂) (.pair u₁ u₂))))
  | axCongApp (f : Fun) (t u : Term) : Deriv (.imp (.eq t u) (.eq (.app f t) (.app f u)))
  | axSuccNeZero (t : Term) : Deriv (.neg (.eq (.succ t) .zero))
  | axSuccInj (t u : Term) : Deriv (.imp (.eq (.succ t) (.succ u)) (.eq t u))
  | axZero (t : Term) : Deriv (.eq (.app .zero t) .zero)
  | axSucc (t : Term) : Deriv (.eq (.app .succ t) (.succ t))
  | axComp (f g : Fun) (t : Term) : Deriv (.eq (.app (.comp f g) t) (.app f (.app g t)))
  | axPair (f g : Fun) (t : Term) :
      Deriv (.eq (.app (.pair f g) t) (.pair (.app f t) (.app g t)))
  | axPrecZero (f g : Fun) (t : Term) :
      Deriv (.eq (.app (.prec f g) (.pair t .zero)) (.app f t))
  | axPrecSucc (f g : Fun) (a n : Term) :
      Deriv (.eq (.app (.prec f g) (.pair a (.succ n)))
        (.app g (.pair a (.pair n (.app (.prec f g) (.pair a n))))))
  | axLeftZero : Deriv (.eq (.app .left .zero) .zero)
  | axRightZero : Deriv (.eq (.app .right .zero) .zero)
  | axLeftSuccZero (k : Term) :
      Deriv (.imp (.eq (.app .left k) .zero) (.eq (.app .left (.succ k)) (.succ (.app .right k))))
  | axLeftSuccSucc (k a : Term) :
      Deriv (.imp (.eq (.app .left k) (.succ a)) (.eq (.app .left (.succ k)) a))
  | axRightSuccZero (k : Term) :
      Deriv (.imp (.eq (.app .left k) .zero) (.eq (.app .right (.succ k)) .zero))
  | axRightSuccSucc (k a : Term) :
      Deriv (.imp (.eq (.app .left k) (.succ a))
        (.eq (.app .right (.succ k)) (.succ (.app .right k))))
  | axPairZeroZero : Deriv (.eq (.pair .zero .zero) .zero)
  | axPairSuccZero (a : Term) : Deriv (.eq (.pair (.succ a) .zero) (.succ (.pair .zero a)))
  | axPairSucc (a b : Term) : Deriv (.eq (.pair a (.succ b)) (.succ (.pair (.succ a) b)))
  | axLeftPair (a b : Term) : Deriv (.eq (.app .left (.pair a b)) a)
  | axRightPair (a b : Term) : Deriv (.eq (.app .right (.pair a b)) b)
  | mp {A B : Formula} : Deriv (.imp A B) → Deriv A → Deriv B
  | subst (v : Nat) (t : Term) {A : Formula} : Deriv A → Deriv (A.subst v t)
  | ind (v : Nat) {A : Formula} :
      Deriv (A.subst v .zero) → Deriv (.imp A (A.subst v (.succ (.var v)))) → Deriv A

/-- Provability judgement `Thm(A)` of Basic Recursive Arithmetic `T` (`arXiv:2606.12462`, §6). -/
@[expose]
public def Thm (A : Formula) : Prop := Nonempty (Deriv A)

/-- Soundness of Guard's Basic Recursive Arithmetic `T` with respect to the standard model `Nat`. -/
public theorem Deriv.sound {A : Formula} (d : Deriv A) : ∀ ρ : Nat → Nat, evalForm ρ A := by
  induction d with
  | axK _ _ => intro _ hA _; exact hA
  | axS _ _ _ => intro _ h1 h2 hA; exact h1 hA (h2 hA)
  | axContra _ _ =>
    classical
    intro _ h hA
    exact Classical.byContradiction fun hB ↦ h hB hA
  | axRefl _ => intro _; rfl
  | axSymm _ _ => intro _ h; exact h.symm
  | axTrans _ _ _ => intro _ h1 h2; exact h1.trans h2
  | axCongSucc _ _ => intro _ h; exact congrArg Nat.succ h
  | axCongPair _ _ _ _ => intro _ h1 h2; rw [evalForm_eq] at h1 h2 ⊢; simp only [evalTerm_pair, h1,
    h2]
  | axCongApp f _ _ => intro _ h; exact congrArg (evalFun f) h
  | axSuccNeZero _ => intro _ h; exact Nat.succ_ne_zero _ h
  | axSuccInj _ _ => intro _ h; exact Nat.succ.inj h
  | axZero _ => intro _; rfl
  | axSucc _ => intro _; rfl
  | axComp _ _ _ => intro _; rfl
  | axPair _ _ _ => intro _; rfl
  | axPrecZero f g t =>
    intro ρ
    exact evalFun_prec_zero f g (evalTerm ρ t)
  | axPrecSucc f g a n =>
    intro ρ
    exact evalFun_prec_succ f g (evalTerm ρ a) (evalTerm ρ n)
  | axLeftZero => intro _; exact cantorLeft_zero
  | axRightZero => intro _; exact cantorRight_zero
  | axLeftSuccZero _ => intro _ h; exact cantorLeft_succ_of_eq_zero h
  | axLeftSuccSucc _ _ => intro _ h; exact cantorLeft_succ_of_eq_succ h
  | axRightSuccZero _ => intro _ h; exact cantorRight_succ_of_eq_zero h
  | axRightSuccSucc _ _ => intro _ h; exact cantorRight_succ_of_eq_succ h
  | axPairZeroZero => intro _; exact cantorPair_zero_zero
  | axPairSuccZero _ => intro _; exact cantorPair_succ_zero _
  | axPairSucc _ _ => intro _; exact cantorPair_succ_right _ _
  | axLeftPair _ _ => intro _; exact cantorLeft_cantorPair _ _
  | axRightPair _ _ => intro _; exact cantorRight_cantorPair _ _
  | mp _ _ ih1 ih2 => intro ρ; exact ih1 ρ (ih2 ρ)
  | subst v t _ ih =>
    intro ρ
    exact (evalForm_subst ρ v t _).mpr (ih _)
  | @ind v A' _ _ ih0 ihs =>
    intro ρ
    have hNat : ∀ n : Nat, evalForm (fun i ↦ if i = v then n else ρ i) A' := by
      intro n
      induction n with
      | zero =>
        have h0 := (evalForm_subst ρ v .zero A').mp (ih0 ρ)
        simpa only [evalTerm_zero] using h0
      | succ k ihk =>
        let ρ' : Nat → Nat := fun i ↦ if i = v then k else ρ i
        have hs := ihs ρ' ihk
        have hs' := (evalForm_subst ρ' v (.succ (.var v)) A').mp hs
        have hfun : (fun i ↦ if i = v then evalTerm ρ' (.succ (.var v)) else ρ' i) =
            (fun i ↦ if i = v then k + 1 else ρ i) := by
          funext i
          by_cases hiv : i = v
          · simp only [hiv, ↓reduceIte, evalTerm_succ, evalTerm_var, ρ']
          · simp only [hiv, ↓reduceIte, ρ']
        rw [hfun] at hs'
        exact hs'
    have hfin := hNat (ρ v)
    have heq : (fun i ↦ if i = v then ρ v else ρ i) = ρ := by
      funext i
      by_cases hiv : i = v
      · simp only [hiv, ↓reduceIte]
      · simp only [hiv, ↓reduceIte]
    rw [heq] at hfin
    exact hfin

/-- Consistency of Basic Recursive Arithmetic `T`: `T` does not prove `O = s(O)`. -/
public theorem T_consistent : ¬ Thm falseFormula := by
  rintro ⟨d⟩
  have h := d.sound (fun _ ↦ 0)
  simp only [falseFormula, evalForm_eq, evalTerm_zero, evalTerm_succ] at h
  exact Nat.zero_ne_one h

/-- Gödel encoding of combinators `Fun` into nonzero natural numbers (`≥ 1`). -/
public def codeFun : Fun → Nat
  | .zero => tagCode 0 0
  | .succ => tagCode 1 0
  | .left => tagCode 2 0
  | .right => tagCode 3 0
  | .pair f g => tagCode 4 (cantorPair (codeFun f) (codeFun g))
  | .comp f g => tagCode 5 (cantorPair (codeFun f) (codeFun g))
  | .prec f g => tagCode 6 (cantorPair (codeFun f) (codeFun g))

@[simp] public theorem codeFun_zero : codeFun .zero = tagCode 0 0 := by rfl
@[simp] public theorem codeFun_succ : codeFun .succ = tagCode 1 0 := by rfl
@[simp] public theorem codeFun_left : codeFun .left = tagCode 2 0 := by rfl
@[simp] public theorem codeFun_right : codeFun .right = tagCode 3 0 := by rfl
@[simp] public theorem codeFun_pair (f g : Fun) :
    codeFun (.pair f g) = tagCode 4 (cantorPair (codeFun f) (codeFun g)) := by rfl
@[simp] public theorem codeFun_comp (f g : Fun) :
    codeFun (.comp f g) = tagCode 5 (cantorPair (codeFun f) (codeFun g)) := by rfl
@[simp] public theorem codeFun_prec (f g : Fun) :
    codeFun (.prec f g) = tagCode 6 (cantorPair (codeFun f) (codeFun g)) := by rfl

/-- Every combinator Gödel code is nonzero. -/
public theorem codeFun_ne_zero (f : Fun) : codeFun f ≠ 0 := by
  cases f <;> exact tagCode_ne_zero _ _

/-- Injectivity of `codeFun`. -/
public theorem codeFun_injective : ∀ {f₁ f₂ : Fun}, codeFun f₁ = codeFun f₂ → f₁ = f₂ := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ h; cases f₂ <;> first | rfl | (have ⟨ht, _⟩ := tagCode_inj h; omega)
  | succ =>
    intro f₂ h; cases f₂ <;> first | rfl | (have ⟨ht, _⟩ := tagCode_inj h; omega)
  | left =>
    intro f₂ h; cases f₂ <;> first | rfl | (have ⟨ht, _⟩ := tagCode_inj h; omega)
  | right =>
    intro f₂ h; cases f₂ <;> first | rfl | (have ⟨ht, _⟩ := tagCode_inj h; omega)
  | pair f g ihf ihg =>
    intro f₂ h
    cases f₂ with
    | pair f' g' =>
      obtain ⟨_, hb⟩ := tagCode_inj h
      obtain ⟨hf, hg⟩ := cantorPair_inj hb
      rw [ihf hf, ihg hg]
    | _ => have ⟨ht, _⟩ := tagCode_inj h; omega
  | comp f g ihf ihg =>
    intro f₂ h
    cases f₂ with
    | comp f' g' =>
      obtain ⟨_, hb⟩ := tagCode_inj h
      obtain ⟨hf, hg⟩ := cantorPair_inj hb
      rw [ihf hf, ihg hg]
    | _ => have ⟨ht, _⟩ := tagCode_inj h; omega
  | prec f g ihf ihg =>
    intro f₂ h
    cases f₂ with
    | prec f' g' =>
      obtain ⟨_, hb⟩ := tagCode_inj h
      obtain ⟨hf, hg⟩ := cantorPair_inj hb
      rw [ihf hf, ihg hg]
    | _ => have ⟨ht, _⟩ := tagCode_inj h; omega

/-- Gödel encoding of terms `Term` into nonzero natural numbers (`≥ 1`). -/
public def codeTerm : Term → Nat
  | .zero => tagCode 0 0
  | .var i => tagCode 1 i
  | .succ t => tagCode 2 (codeTerm t)
  | .pair t₁ t₂ => tagCode 3 (cantorPair (codeTerm t₁) (codeTerm t₂))
  | .app f t => tagCode 4 (cantorPair (codeFun f) (codeTerm t))

@[simp] public theorem codeTerm_zero : codeTerm .zero = tagCode 0 0 := by rfl
@[simp] public theorem codeTerm_var (i : Nat) : codeTerm (.var i) = tagCode 1 i := by rfl
@[simp] public theorem codeTerm_succ (t : Term) :
    codeTerm (.succ t) = tagCode 2 (codeTerm t) := by rfl
@[simp] public theorem codeTerm_pair (t₁ t₂ : Term) :
    codeTerm (.pair t₁ t₂) = tagCode 3 (cantorPair (codeTerm t₁) (codeTerm t₂)) := by rfl
@[simp] public theorem codeTerm_app (f : Fun) (t : Term) :
    codeTerm (.app f t) = tagCode 4 (cantorPair (codeFun f) (codeTerm t)) := by rfl

/-- Every term Gödel code is nonzero. -/
public theorem codeTerm_ne_zero (t : Term) : codeTerm t ≠ 0 := by
  cases t <;> exact tagCode_ne_zero _ _

/-- Injectivity of `codeTerm`. -/
public theorem codeTerm_injective : ∀ {t₁ t₂ : Term}, codeTerm t₁ = codeTerm t₂ → t₁ = t₂ := by
  intro t₁
  induction t₁ with
  | zero =>
    intro t₂ h; cases t₂ <;> first | rfl | (have ⟨ht, _⟩ := tagCode_inj h; omega)
  | var i =>
    intro t₂ h
    cases t₂ with
    | var j => obtain ⟨_, hb⟩ := tagCode_inj h; rw [hb]
    | _ => have ⟨ht, _⟩ := tagCode_inj h; omega
  | succ t ih =>
    intro t₂ h
    cases t₂ with
    | succ t' => obtain ⟨_, hb⟩ := tagCode_inj h; rw [ih hb]
    | _ => have ⟨ht, _⟩ := tagCode_inj h; omega
  | pair a b iha ihb =>
    intro t₂ h
    cases t₂ with
    | pair a' b' =>
      obtain ⟨_, hb⟩ := tagCode_inj h
      obtain ⟨ha, hb'⟩ := cantorPair_inj hb
      rw [iha ha, ihb hb']
    | _ => have ⟨ht, _⟩ := tagCode_inj h; omega
  | app f t ih =>
    intro t₂ h
    cases t₂ with
    | app f' t' =>
      obtain ⟨_, hb⟩ := tagCode_inj h
      obtain ⟨hf, ht⟩ := cantorPair_inj hb
      rw [codeFun_injective hf, ih ht]
    | _ => have ⟨ht, _⟩ := tagCode_inj h; omega

/-- Gödel encoding of open formulas `Formula` into nonzero natural numbers (`≥ 1`). -/
public def codeFormula : Formula → Nat
  | .eq t₁ t₂ => tagCode 2 (cantorPair (codeTerm t₁) (codeTerm t₂))
  | .neg A => tagCode 3 (codeFormula A)
  | .imp A B => tagCode 4 (cantorPair (codeFormula A) (codeFormula B))

@[simp] public theorem codeFormula_eq (t₁ t₂ : Term) :
    codeFormula (.eq t₁ t₂) = tagCode 2 (cantorPair (codeTerm t₁) (codeTerm t₂)) := by rfl
@[simp] public theorem codeFormula_neg (A : Formula) :
    codeFormula (.neg A) = tagCode 3 (codeFormula A) := by rfl
@[simp] public theorem codeFormula_imp (A B : Formula) :
    codeFormula (.imp A B) = tagCode 4 (cantorPair (codeFormula A) (codeFormula B)) := by rfl

/-- Every formula Gödel code is nonzero. -/
public theorem codeFormula_ne_zero (A : Formula) : codeFormula A ≠ 0 := by
  cases A <;> exact tagCode_ne_zero _ _

/-- Injectivity of `codeFormula`. -/
public theorem codeFormula_injective :
    ∀ {A₁ A₂ : Formula}, codeFormula A₁ = codeFormula A₂ → A₁ = A₂ := by
  intro A₁
  induction A₁ with
  | eq t₁ t₂ =>
    intro A₂ h
    cases A₂ with
    | eq u₁ u₂ =>
      obtain ⟨_, hb⟩ := tagCode_inj h
      obtain ⟨h1, h2⟩ := cantorPair_inj hb
      rw [codeTerm_injective h1, codeTerm_injective h2]
    | _ => have ⟨ht, _⟩ := tagCode_inj h; omega
  | neg A ih =>
    intro A₂ h
    cases A₂ with
    | neg A' => obtain ⟨_, hb⟩ := tagCode_inj h; rw [ih hb]
    | _ => have ⟨ht, _⟩ := tagCode_inj h; omega
  | imp A B ihA ihB =>
    intro A₂ h
    cases A₂ with
    | imp A' B' =>
      obtain ⟨_, hb⟩ := tagCode_inj h
      obtain ⟨h1, h2⟩ := cantorPair_inj hb
      rw [ihA h1, ihB h2]
    | _ => have ⟨ht, _⟩ := tagCode_inj h; omega

/-- Object identity combinator `x ↦ ⟨left x, right x⟩ = x`. -/
@[expose]
public def idComb : Fun := .pair .left .right

/-- Evaluation of `idComb` is the identity on `Nat`. -/
@[simp]
public theorem evalFun_idComb (x : Nat) : evalFun idComb x = x := by
  simp only [idComb, evalFun_pair, evalFun_left, evalFun_right, cantorPair_cantorLeft_cantorRight]

/-- AST size of `idComb`. -/
@[simp]
public theorem astSize_idComb : astSize idComb = 3 := by
  simp only [idComb, astSize_pair, astSize_left, astSize_right]

/-- Predicate checking that all variables occurring in a term equal `0` (`x₀`). -/
@[expose]
public def Term.onlyVar0 : Term → Bool
  | .var i => i == 0
  | .zero => true
  | .succ t => t.onlyVar0
  | .pair t₁ t₂ => t₁.onlyVar0 && t₂.onlyVar0
  | .app _ t => t.onlyVar0

@[simp] public theorem Term.onlyVar0_var (i : Nat) : (Term.var i).onlyVar0 = (i == 0) := rfl
@[simp] public theorem Term.onlyVar0_zero : Term.zero.onlyVar0 = true := rfl
@[simp] public theorem Term.onlyVar0_succ (t : Term) : (Term.succ t).onlyVar0 = t.onlyVar0 := rfl
@[simp] public theorem Term.onlyVar0_pair (t₁ t₂ : Term) :
    (Term.pair t₁ t₂).onlyVar0 = (t₁.onlyVar0 && t₂.onlyVar0) := rfl
@[simp] public theorem Term.onlyVar0_app (f : Fun) (t : Term) :
    (Term.app f t).onlyVar0 = t.onlyVar0 := rfl

/-- Simultaneous substitution of `x₀ ↦ u₀, x₁ ↦ u₁` in a term. -/
@[expose]
public def Term.subst2 : Term → Term → Term → Term
  | .var 0, u₀, _ => u₀
  | .var 1, _, u₁ => u₁
  | .var i, _, _ => .var i
  | .zero, _, _ => .zero
  | .succ t, u₀, u₁ => .succ (t.subst2 u₀ u₁)
  | .pair t₁ t₂, u₀, u₁ => .pair (t₁.subst2 u₀ u₁) (t₂.subst2 u₀ u₁)
  | .app f t, u₀, u₁ => .app f (t.subst2 u₀ u₁)

@[simp] public theorem Term.subst2_var0 (u₀ u₁ : Term) : (Term.var 0).subst2 u₀ u₁ = u₀ := rfl
@[simp] public theorem Term.subst2_var1 (u₀ u₁ : Term) : (Term.var 1).subst2 u₀ u₁ = u₁ := rfl
@[simp] public theorem Term.subst2_var_ge2 (i : Nat) (u₀ u₁ : Term) :
    (Term.var (i + 2)).subst2 u₀ u₁ = .var (i + 2) := rfl
@[simp] public theorem Term.subst2_zero (u₀ u₁ : Term) : Term.zero.subst2 u₀ u₁ = .zero := rfl
@[simp] public theorem Term.subst2_succ (t u₀ u₁ : Term) :
    (Term.succ t).subst2 u₀ u₁ = .succ (t.subst2 u₀ u₁) := rfl
@[simp] public theorem Term.subst2_pair (t₁ t₂ u₀ u₁ : Term) :
    (Term.pair t₁ t₂).subst2 u₀ u₁ = .pair (t₁.subst2 u₀ u₁) (t₂.subst2 u₀ u₁) := rfl
@[simp] public theorem Term.subst2_app (f : Fun) (t u₀ u₁ : Term) :
    (Term.app f t).subst2 u₀ u₁ = .app f (t.subst2 u₀ u₁) := rfl

/-- Simultaneous substitution of `x₀ ↦ u₀, x₁ ↦ u₁, x₂ ↦ u₂` in a term. -/
@[expose]
public def Term.subst3 : Term → Term → Term → Term → Term
  | .var 0, u₀, _, _ => u₀
  | .var 1, _, u₁, _ => u₁
  | .var 2, _, _, u₂ => u₂
  | .var i, _, _, _ => .var i
  | .zero, _, _, _ => .zero
  | .succ t, u₀, u₁, u₂ => .succ (t.subst3 u₀ u₁ u₂)
  | .pair t₁ t₂, u₀, u₁, u₂ => .pair (t₁.subst3 u₀ u₁ u₂) (t₂.subst3 u₀ u₁ u₂)
  | .app f t, u₀, u₁, u₂ => .app f (t.subst3 u₀ u₁ u₂)

@[simp] public theorem Term.subst3_var0 (u₀ u₁ u₂ : Term) :
    (Term.var 0).subst3 u₀ u₁ u₂ = u₀ := rfl
@[simp] public theorem Term.subst3_var1 (u₀ u₁ u₂ : Term) :
    (Term.var 1).subst3 u₀ u₁ u₂ = u₁ := rfl
@[simp] public theorem Term.subst3_var2 (u₀ u₁ u₂ : Term) :
    (Term.var 2).subst3 u₀ u₁ u₂ = u₂ := rfl
@[simp] public theorem Term.subst3_var_ge3 (i : Nat) (u₀ u₁ u₂ : Term) :
    (Term.var (i + 3)).subst3 u₀ u₁ u₂ = .var (i + 3) := rfl
@[simp] public theorem Term.subst3_zero (u₀ u₁ u₂ : Term) :
    Term.zero.subst3 u₀ u₁ u₂ = .zero := rfl
@[simp] public theorem Term.subst3_succ (t u₀ u₁ u₂ : Term) :
    (Term.succ t).subst3 u₀ u₁ u₂ = .succ (t.subst3 u₀ u₁ u₂) := rfl
@[simp] public theorem Term.subst3_pair (t₁ t₂ u₀ u₁ u₂ : Term) :
    (Term.pair t₁ t₂).subst3 u₀ u₁ u₂ = .pair (t₁.subst3 u₀ u₁ u₂) (t₂.subst3 u₀ u₁ u₂) := rfl
@[simp] public theorem Term.subst3_app (f : Fun) (t u₀ u₁ u₂ : Term) :
    (Term.app f t).subst3 u₀ u₁ u₂ = .app f (t.subst3 u₀ u₁ u₂) := rfl

@[simp] public theorem numeral_onlyVar0_eq (n : Nat) : (numeral n).onlyVar0 = true := by
  induction n with | zero => rfl | succ n ih => exact ih
@[simp] public theorem numeral_subst2_eq (n : Nat) (u₀ u₁ : Term) :
    (numeral n).subst2 u₀ u₁ = numeral n := by
  induction n with | zero => rfl | succ n ih => exact congrArg Term.succ ih
@[simp] public theorem numeral_subst3_eq (n : Nat) (u₀ u₁ u₂ : Term) :
    (numeral n).subst3 u₀ u₁ u₂ = numeral n := by
  induction n with | zero => rfl | succ n ih => exact congrArg Term.succ ih

/-- Bracket abstraction compiling a one-variable `Term` (in `x₀`) into an object combinator
`Fun` (`arXiv:2606.12462`, Section 7.4). -/
@[expose]
public def abstract : Term → Fun
  | .var _ => idComb
  | .zero => .zero
  | .succ t => .comp .succ (abstract t)
  | .pair t₁ t₂ => .pair (abstract t₁) (abstract t₂)
  | .app f t => .comp f (abstract t)

@[simp] public theorem abstract_var (i : Nat) : abstract (.var i) = idComb := rfl
@[simp] public theorem abstract_zero : abstract .zero = .zero := rfl
@[simp] public theorem abstract_succ (t : Term) : abstract (.succ t) = .comp .succ (abstract t) :=
  rfl
@[simp] public theorem abstract_pair (t₁ t₂ : Term) :
    abstract (.pair t₁ t₂) = .pair (abstract t₁) (abstract t₂) := rfl
@[simp] public theorem abstract_app (f : Fun) (t : Term) :
    abstract (.app f t) = .comp f (abstract t) := rfl

/-- Binary bracket abstraction taking `⟨x₀, x₁⟩`. -/
@[expose]
public def abstract2 (t : Term) : Fun :=
  abstract (t.subst2 (.app .left (.var 0)) (.app .right (.var 0)))

/-- Ternary bracket abstraction taking `⟨x₀, ⟨x₁, x₂⟩⟩` (matching the recursion step of `prec`). -/
@[expose]
public def abstract3 (t : Term) : Fun :=
  abstract (t.subst3 (.app .left (.var 0))
    (.app .left (.app .right (.var 0)))
    (.app .right (.app .right (.var 0))))

/-- Evaluation of one-variable bracket abstraction. -/
public theorem evalFun_abstract {t : Term} (ht : t.onlyVar0 = true) (x : Nat) :
    evalFun (abstract t) x = evalTerm (fun _ ↦ x) t := by
  induction t with
  | var i =>
    simp only [abstract, evalFun_idComb, evalTerm_var]
  | zero => rfl
  | succ t ih =>
    simp only [Term.onlyVar0] at ht
    simp only [abstract, evalFun_comp, evalFun_succ, evalTerm_succ, ih ht]
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.onlyVar0, Bool.and_eq_true] at ht
    simp only [abstract, evalFun_pair, evalTerm_pair, ih₁ ht.1, ih₂ ht.2]
  | app f t ih =>
    simp only [Term.onlyVar0] at ht
    simp only [abstract, evalFun_comp, evalTerm_app, ih ht]

end Papers.arxiv_2606_12462
