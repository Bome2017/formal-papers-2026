module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Goedel's Second Incompleteness Theorem in Binary Recursive Arithmetic", arXiv:2606.01898,
   https://arxiv.org/abs/2606.01898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Notation

/-!
# Syntax, Standard Semantics, and Hilbert Calculus of Basic Recursive Arithmetic (BRA)

This module defines Church's Basic Recursive Arithmetic (BRA) in Guard's formulation
(Section 5 of Coquand, `arXiv:2606.01898`):
- Unary (`Fun₁`) and binary (`Fun₂`) primitive recursive function symbols (`s`, `o`, `u`, `v`,
  `C`, `R`).
- Terms (`Term`), formulas (`Formula`), numerals (`numeral`), substitution (`substT`, `substF`),
  and closedness predicates (`ClosedT`, `ClosedF`).
- The standard-model semantics in `ℕ` (`eval₁`, `eval₂`, `evalTerm`, `evalFormula`).
- Guard's 17-constructor Hilbert calculus (`Deriv` and `Provable`), together with standard-model
  soundness (`bra_sound`) and consistency (`bra_consistent`).

## Main definitions

- `Papers.arxiv_2606_01898.Fun₁`, `Papers.arxiv_2606_01898.Fun₂`: unary and binary function
  symbols of BRA.
- `Papers.arxiv_2606_01898.Term`, `Papers.arxiv_2606_01898.Formula`: terms and quantifier-free
  formulas of BRA.
- `Papers.arxiv_2606_01898.Deriv`: explicit Hilbert-style derivation trees (14 axiom schemes
  and 3 inference rules).
- `Papers.arxiv_2606_01898.Provable`: existential provability (`Nonempty (Deriv A)`).

## Main results

- `Papers.arxiv_2606_01898.bra_sound`: every derivable formula holds under every valuation in `ℕ`.
- `Papers.arxiv_2606_01898.bra_consistent`: `O = s O` is not derivable in BRA.
-/

public section

namespace Papers.arxiv_2606_01898

mutual
  /-- Unary function symbols of Church's Basic Recursive Arithmetic (Section 5.1). -/
  inductive Fun₁ : Type where
    /-- Successor combinator `s(t)`. -/
    | s : Fun₁
    /-- Constant-zero combinator `o(t) = O`. -/
    | o : Fun₁
    /-- Identity combinator `u(t) = t`. -/
    | u : Fun₁
    /-- Composition combinator `C(g, f₁, f₂)(t) = g(f₁(t), f₂(t))`. -/
    | C : Fun₂ → Fun₁ → Fun₁ → Fun₁
    deriving DecidableEq

  /-- Binary function symbols of Church's Basic Recursive Arithmetic (Section 5.1). -/
  inductive Fun₂ : Type where
    /-- Second-projection combinator `v(a, b) = b`. -/
    | v : Fun₂
    /-- Church's primitive recursor `R(f, g₁, g₂)`. -/
    | R : Fun₁ → Fun₂ → Fun₂ → Fun₂
    deriving DecidableEq
end

/-- Terms of Basic Recursive Arithmetic (Section 5.1). -/
inductive Term : Type where
  /-- Zero constant `O`. -/
  | O : Term
  /-- Variable `x_k`. -/
  | var : ℕ → Term
  /-- Unary function application `f(t)`. -/
  | ap₁ : Fun₁ → Term → Term
  /-- Binary function application `g(t₁, t₂)`. -/
  | ap₂ : Fun₂ → Term → Term → Term
  deriving DecidableEq

/-- Quantifier-free formulas of Basic Recursive Arithmetic (Section 5.2). -/
inductive Formula : Type where
  /-- Equation `t₁ = t₂`. -/
  | eq : Term → Term → Formula
  /-- Negation `¬ A`. -/
  | neg : Formula → Formula
  /-- Implication `A ⊃ B`. -/
  | imp : Formula → Formula → Formula
  deriving DecidableEq

/-- Canonical numeral `k_n := s^n(O)` representing `n : ℕ` (Section 5.4). -/
@[expose] def numeral : ℕ → Term
  | 0 => .O
  | n + 1 => .ap₁ .s (numeral n)

/-- Canonical falsum formula `O = s(O)` (Section 7). -/
@[expose] def pFalse : Formula :=
  .eq .O (.ap₁ .s .O)

/-- Canonical truth formula `O = O` returned by `thmT` on invalid inputs (Section 5.5). -/
@[expose] def pTrue : Formula :=
  .eq .O .O

/-- Single-variable term substitution `substT a r t` replacing `x_a` by `r` in `t`. -/
@[expose] def substT (a : ℕ) (r : Term) : Term → Term
  | .O => .O
  | .var k => if k = a then r else .var k
  | .ap₁ f t => .ap₁ f (substT a r t)
  | .ap₂ g t₁ t₂ => .ap₂ g (substT a r t₁) (substT a r t₂)

/-- Single-variable formula substitution `substF a r A` replacing `x_a` by `r` in `A`. -/
@[expose] def substF (a : ℕ) (r : Term) : Formula → Formula
  | .eq t₁ t₂ => .eq (substT a r t₁) (substT a r t₂)
  | .neg A => .neg (substF a r A)
  | .imp A B => .imp (substF a r A) (substF a r B)

/-- A term is closed (variable-free) if it contains no variable occurrences. -/
@[expose] def ClosedT : Term → Prop
  | .O => True
  | .var _ => False
  | .ap₁ _ t => ClosedT t
  | .ap₂ _ t₁ t₂ => ClosedT t₁ ∧ ClosedT t₂

/-- A formula is closed (variable-free) if all constituent terms are closed. -/
@[expose] def ClosedF : Formula → Prop
  | .eq t₁ t₂ => ClosedT t₁ ∧ ClosedT t₂
  | .neg A => ClosedF A
  | .imp A B => ClosedF A ∧ ClosedF B

/-- Boolean test checking whether variable `a` occurs in term `t`. -/
@[expose] def occursT (a : ℕ) : Term → Bool
  | .O => false
  | .var k => decide (k = a)
  | .ap₁ _ t => occursT a t
  | .ap₂ _ t₁ t₂ => occursT a t₁ || occursT a t₂

/-- Boolean test checking whether variable `a` occurs in formula `A`. -/
@[expose] def occursF (a : ℕ) : Formula → Bool
  | .eq t₁ t₂ => occursT a t₁ || occursT a t₂
  | .neg A => occursF a A
  | .imp A B => occursF a A || occursF a B

/-- Upper bound strictly exceeding every variable index occurring in term `t`. -/
@[expose] def freshVarT : Term → ℕ
  | .O => 0
  | .var k => k + 1
  | .ap₁ _ t => freshVarT t
  | .ap₂ _ t₁ t₂ => max (freshVarT t₁) (freshVarT t₂)

/-- Upper bound strictly exceeding every variable index occurring in formula `A`. -/
@[expose] def freshVarF : Formula → ℕ
  | .eq t₁ t₂ => max (freshVarT t₁) (freshVarT t₂)
  | .neg A => freshVarF A
  | .imp A B => max (freshVarF A) (freshVarF B)

/-- Zero numeral equals `Term.O`. -/
theorem numeral_zero : numeral 0 = .O := rfl

/-- Successor numeral equals `s(numeral n)`. -/
theorem numeral_succ (n : ℕ) : numeral (n + 1) = .ap₁ .s (numeral n) := rfl

/-- Term substitution on `O`. -/
@[simp] theorem substT_O (a : ℕ) (r : Term) : substT a r .O = .O := rfl

/-- Term substitution on a variable. -/
@[simp] theorem substT_var (a : ℕ) (r : Term) (k : ℕ) :
    substT a r (.var k) = if k = a then r else .var k := rfl

/-- Term substitution on a unary application. -/
@[simp] theorem substT_ap₁ (a : ℕ) (r : Term) (f : Fun₁) (t : Term) :
    substT a r (.ap₁ f t) = .ap₁ f (substT a r t) := rfl

/-- Term substitution on a binary application. -/
@[simp] theorem substT_ap₂ (a : ℕ) (r : Term) (g : Fun₂) (t₁ t₂ : Term) :
    substT a r (.ap₂ g t₁ t₂) = .ap₂ g (substT a r t₁) (substT a r t₂) := rfl

/-- Formula substitution on an equation. -/
@[simp] theorem substF_eq (a : ℕ) (r t₁ t₂ : Term) :
    substF a r (.eq t₁ t₂) = .eq (substT a r t₁) (substT a r t₂) := rfl

/-- Formula substitution on a negation. -/
@[simp] theorem substF_neg (a : ℕ) (r : Term) (A : Formula) :
    substF a r (.neg A) = .neg (substF a r A) := rfl

/-- Formula substitution on an implication. -/
@[simp] theorem substF_imp (a : ℕ) (r : Term) (A B : Formula) :
    substF a r (.imp A B) = .imp (substF a r A) (substF a r B) := rfl

/-- Variable occurrence test on `O`. -/
@[simp] theorem occursT_O (a : ℕ) : occursT a .O = false := rfl

/-- Variable occurrence test on a variable. -/
@[simp] theorem occursT_var (a k : ℕ) : occursT a (.var k) = decide (k = a) := rfl

/-- Variable occurrence test on a unary application. -/
@[simp] theorem occursT_ap₁ (a : ℕ) (f : Fun₁) (t : Term) :
    occursT a (.ap₁ f t) = occursT a t := rfl

/-- Variable occurrence test on a binary application. -/
@[simp] theorem occursT_ap₂ (a : ℕ) (g : Fun₂) (t₁ t₂ : Term) :
    occursT a (.ap₂ g t₁ t₂) = (occursT a t₁ || occursT a t₂) := rfl

/-- Variable occurrence test on an equation. -/
@[simp] theorem occursF_eq (a : ℕ) (t₁ t₂ : Term) :
    occursF a (.eq t₁ t₂) = (occursT a t₁ || occursT a t₂) := rfl

/-- Variable occurrence test on a negation. -/
@[simp] theorem occursF_neg (a : ℕ) (A : Formula) : occursF a (.neg A) = occursF a A := rfl

/-- Variable occurrence test on an implication. -/
@[simp] theorem occursF_imp (a : ℕ) (A B : Formula) :
    occursF a (.imp A B) = (occursF a A || occursF a B) := rfl

/-- Every numeral `k_n` is closed. -/
@[simp] theorem closedT_numeral (n : ℕ) : ClosedT (numeral n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

/-- Substitution leaves any closed term unchanged. -/
theorem substT_of_closedT {t : Term} (ht : ClosedT t) (a : ℕ) (r : Term) :
    substT a r t = t := by
  induction t with
  | O => rfl
  | var _ => cases ht
  | ap₁ f t ih => simp only [substT, ih ht]
  | ap₂ g t₁ t₂ ih₁ ih₂ => simp only [substT, ih₁ ht.1, ih₂ ht.2]

/-- Substitution leaves any closed formula unchanged. -/
theorem substF_of_closedF {A : Formula} (hA : ClosedF A) (a : ℕ) (r : Term) :
    substF a r A = A := by
  induction A with
  | eq t₁ t₂ =>
    simp only [substF, substT_of_closedT hA.1, substT_of_closedT hA.2]
  | neg A ih => simp only [substF, ih hA]
  | imp A B ih₁ ih₂ => simp only [substF, ih₁ hA.1, ih₂ hA.2]

/-- Substitution leaves numerals unchanged. -/
@[simp] theorem substT_numeral (a : ℕ) (r : Term) (n : ℕ) :
    substT a r (numeral n) = numeral n :=
  substT_of_closedT (closedT_numeral n) a r

/-- Substituting `x_a` for `x_a` in a term is the identity. -/
@[simp] theorem substT_self (a : ℕ) (t : Term) : substT a (.var a) t = t := by
  induction t with
  | O => rfl
  | var k =>
    simp only [substT]
    split
    · next h => subst h; rfl
    · rfl
  | ap₁ f t ih => simp only [substT, ih]
  | ap₂ g t₁ t₂ ih₁ ih₂ => simp only [substT, ih₁, ih₂]

/-- Substituting `x_a` for `x_a` in a formula is the identity. -/
@[simp] theorem substF_self (a : ℕ) (A : Formula) : substF a (.var a) A = A := by
  induction A with
  | eq t₁ t₂ => simp only [substF, substT_self]
  | neg A ih => simp only [substF, ih]
  | imp A B ih₁ ih₂ => simp only [substF, ih₁, ih₂]

/-- Substitution of a non-occurring variable in a term is the identity. -/
theorem substT_of_not_occursT {a : ℕ} {t : Term} (h : occursT a t = false) (r : Term) :
    substT a r t = t := by
  induction t with
  | O => rfl
  | var k =>
    simp only [occursT, decide_eq_false_iff_not] at h
    simp only [substT, h, ↓reduceIte]
  | ap₁ f t ih => simp only [substT, ih h]
  | ap₂ g t₁ t₂ ih₁ ih₂ =>
    simp only [occursT, Bool.or_eq_false_iff] at h
    simp only [substT, ih₁ h.1, ih₂ h.2]

/-- Substitution of a non-occurring variable in a formula is the identity. -/
theorem substF_of_not_occursF {a : ℕ} {A : Formula} (h : occursF a A = false) (r : Term) :
    substF a r A = A := by
  induction A with
  | eq t₁ t₂ =>
    simp only [occursF, Bool.or_eq_false_iff] at h
    simp only [substF, substT_of_not_occursT h.1, substT_of_not_occursT h.2]
  | neg A ih => simp only [substF, ih h]
  | imp A B ih₁ ih₂ =>
    simp only [occursF, Bool.or_eq_false_iff] at h
    simp only [substF, ih₁ h.1, ih₂ h.2]

/-- A closed term has no occurring variables. -/
theorem occursT_of_closedT {t : Term} (ht : ClosedT t) (a : ℕ) : occursT a t = false := by
  induction t with
  | O => rfl
  | var _ => cases ht
  | ap₁ _ t ih => exact ih ht
  | ap₂ _ t₁ t₂ ih₁ ih₂ => simp only [occursT, ih₁ ht.1, ih₂ ht.2, Bool.or_self]

/-- Any variable index at least `freshVarT t` does not occur in `t`. -/
theorem occursT_eq_false_of_freshVarT_le {t : Term} {a : ℕ} (ha : freshVarT t ≤ a) :
    occursT a t = false := by
  induction t with
  | O => rfl
  | var k =>
    simp only [freshVarT] at ha
    simp only [occursT, decide_eq_false_iff_not]
    omega
  | ap₁ _ t ih => exact ih ha
  | ap₂ _ t₁ t₂ ih₁ ih₂ =>
    simp only [freshVarT, Nat.max_le] at ha
    simp only [occursT, ih₁ ha.1, ih₂ ha.2, Bool.or_self]

/-- Any variable index at least `freshVarF A` does not occur in `A`. -/
theorem occursF_eq_false_of_freshVarF_le {A : Formula} {a : ℕ} (ha : freshVarF A ≤ a) :
    occursF a A = false := by
  induction A with
  | eq t₁ t₂ =>
    simp only [freshVarF, Nat.max_le] at ha
    simp only [occursF, occursT_eq_false_of_freshVarT_le ha.1,
      occursT_eq_false_of_freshVarT_le ha.2, Bool.or_self]
  | neg A ih => exact ih ha
  | imp A B ih₁ ih₂ =>
    simp only [freshVarF, Nat.max_le] at ha
    simp only [occursF, ih₁ ha.1, ih₂ ha.2, Bool.or_self]

/-- Composition of two substitutions at the same variable `a`. -/
theorem substT_substT_same (a : ℕ) (r₁ r₂ t : Term) :
    substT a r₂ (substT a r₁ t) = substT a (substT a r₂ r₁) t := by
  induction t with
  | O => rfl
  | var k =>
    simp only [substT]
    split
    · rfl
    · next h => simp only [substT, h, ↓reduceIte]
  | ap₁ f t ih => simp only [substT, ih]
  | ap₂ g t₁ t₂ ih₁ ih₂ => simp only [substT, ih₁, ih₂]

/-- Composition of two formula substitutions at the same variable `a`. -/
theorem substF_substF_same (a : ℕ) (r₁ r₂ : Term) (A : Formula) :
    substF a r₂ (substF a r₁ A) = substF a (substT a r₂ r₁) A := by
  induction A with
  | eq t₁ t₂ => simp only [substF, substT_substT_same]
  | neg A ih => simp only [substF, ih]
  | imp A B ih₁ ih₂ => simp only [substF, ih₁, ih₂]

/-- Commuting substitution of distinct variables when neither substituent mentions the other. -/
theorem substT_comm {a b : ℕ} (hab : a ≠ b) {r₁ r₂ : Term}
    (hr₁ : occursT b r₁ = false) (hr₂ : occursT a r₂ = false) (t : Term) :
    substT b r₂ (substT a r₁ t) = substT a r₁ (substT b r₂ t) := by
  induction t with
  | O => rfl
  | var k =>
    by_cases hka : k = a
    · subst hka
      simp only [substT, ↓reduceIte, hab, substT_of_not_occursT hr₁]
    · by_cases hkb : k = b
      · subst hkb
        simp only [substT, hka, ↓reduceIte, substT_of_not_occursT hr₂]
      · simp only [substT, hka, hkb, ↓reduceIte]
  | ap₁ f t ih => simp only [substT, ih]
  | ap₂ g t₁ t₂ ih₁ ih₂ => simp only [substT, ih₁, ih₂]

/-- Commuting formula substitution of distinct variables under disjointness. -/
theorem substF_comm {a b : ℕ} (hab : a ≠ b) {r₁ r₂ : Term}
    (hr₁ : occursT b r₁ = false) (hr₂ : occursT a r₂ = false) (A : Formula) :
    substF b r₂ (substF a r₁ A) = substF a r₁ (substF b r₂ A) := by
  induction A with
  | eq t₁ t₂ => simp only [substF, substT_comm hab hr₁ hr₂]
  | neg A ih => simp only [substF, ih]
  | imp A B ih₁ ih₂ => simp only [substF, ih₁, ih₂]

/-! ### Standard-model semantics in `ℕ` -/

mutual
  /-- Evaluate a unary BRA function symbol on `ℕ`. -/
  @[expose] def eval₁ : Fun₁ → ℕ → ℕ
    | .s, x => x + 1
    | .o, _ => 0
    | .u, x => x
    | .C g f₁ f₂, x => eval₂ g (eval₁ f₁ x) (eval₁ f₂ x)

  /-- Evaluate a binary BRA function symbol on `ℕ`. -/
  @[expose] def eval₂ : Fun₂ → ℕ → ℕ → ℕ
    | .v, _, b => b
    | .R f _ _, x, 0 => eval₁ f x
    | .R f g₁ g₂, x, n + 1 => eval₂ g₁ (eval₂ g₂ x n) (eval₂ (.R f g₁ g₂) x n)
end

/-- Evaluate a BRA term in `ℕ` under variable assignment `ρ : ℕ → ℕ`. -/
@[expose] def evalTerm (ρ : ℕ → ℕ) : Term → ℕ
  | .O => 0
  | .var k => ρ k
  | .ap₁ f t => eval₁ f (evalTerm ρ t)
  | .ap₂ g t₁ t₂ => eval₂ g (evalTerm ρ t₁) (evalTerm ρ t₂)

/-- Evaluate a BRA formula in `ℕ` under variable assignment `ρ : ℕ → ℕ`. -/
@[expose] def evalFormula (ρ : ℕ → ℕ) : Formula → Prop
  | .eq t₁ t₂ => evalTerm ρ t₁ = evalTerm ρ t₂
  | .neg A => ¬ evalFormula ρ A
  | .imp A B => evalFormula ρ A → evalFormula ρ B

/-- Term evaluation on `O`. -/
@[simp] theorem evalTerm_O (ρ : ℕ → ℕ) : evalTerm ρ .O = 0 := rfl

/-- Term evaluation on a variable. -/
@[simp] theorem evalTerm_var (ρ : ℕ → ℕ) (k : ℕ) : evalTerm ρ (.var k) = ρ k := rfl

/-- Term evaluation on a unary application. -/
@[simp] theorem evalTerm_ap₁ (ρ : ℕ → ℕ) (f : Fun₁) (t : Term) :
    evalTerm ρ (.ap₁ f t) = eval₁ f (evalTerm ρ t) := rfl

/-- Term evaluation on a binary application. -/
@[simp] theorem evalTerm_ap₂ (ρ : ℕ → ℕ) (g : Fun₂) (t₁ t₂ : Term) :
    evalTerm ρ (.ap₂ g t₁ t₂) = eval₂ g (evalTerm ρ t₁) (evalTerm ρ t₂) := rfl

/-- Formula evaluation on an equation. -/
@[simp] theorem evalFormula_eq (ρ : ℕ → ℕ) (t₁ t₂ : Term) :
    evalFormula ρ (.eq t₁ t₂) ↔ evalTerm ρ t₁ = evalTerm ρ t₂ := Iff.rfl

/-- Formula evaluation on a negation. -/
@[simp] theorem evalFormula_neg (ρ : ℕ → ℕ) (A : Formula) :
    evalFormula ρ (.neg A) ↔ ¬ evalFormula ρ A := Iff.rfl

/-- Formula evaluation on an implication. -/
@[simp] theorem evalFormula_imp (ρ : ℕ → ℕ) (A B : Formula) :
    evalFormula ρ (.imp A B) ↔ (evalFormula ρ A → evalFormula ρ B) := Iff.rfl

/-- Evaluating a numeral gives its natural number value. -/
@[simp] theorem evalTerm_numeral (ρ : ℕ → ℕ) (n : ℕ) : evalTerm ρ (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, evalTerm, eval₁, ih]

/-- Evaluation of a substituted term updates the variable assignment at `a`. -/
theorem evalTerm_substT (ρ : ℕ → ℕ) (a : ℕ) (r t : Term) :
    evalTerm ρ (substT a r t) = evalTerm (fun k ↦ if k = a then evalTerm ρ r else ρ k) t := by
  induction t with
  | O => rfl
  | var k =>
    simp only [substT]
    split
    · next h => simp only [evalTerm, h, ↓reduceIte]
    · next h => simp only [evalTerm, h, ↓reduceIte]
  | ap₁ f t ih => simp only [substT, evalTerm, ih]
  | ap₂ g t₁ t₂ ih₁ ih₂ => simp only [substT, evalTerm, ih₁, ih₂]

/-- Evaluation of a substituted formula updates the variable assignment at `a`. -/
theorem evalFormula_substF (ρ : ℕ → ℕ) (a : ℕ) (r : Term) (A : Formula) :
    evalFormula ρ (substF a r A) ↔
      evalFormula (fun k ↦ if k = a then evalTerm ρ r else ρ k) A := by
  induction A with
  | eq t₁ t₂ => simp only [substF, evalFormula, evalTerm_substT]
  | neg A ih => simp only [substF, evalFormula, ih]
  | imp A B ih₁ ih₂ => simp only [substF, evalFormula, ih₁, ih₂]

/-- Evaluation of a closed term is independent of the variable assignment. -/
theorem evalTerm_of_closedT {t : Term} (ht : ClosedT t) (ρ₁ ρ₂ : ℕ → ℕ) :
    evalTerm ρ₁ t = evalTerm ρ₂ t := by
  induction t with
  | O => rfl
  | var _ => cases ht
  | ap₁ f t ih => simp only [evalTerm, ih ht]
  | ap₂ g t₁ t₂ ih₁ ih₂ => simp only [evalTerm, ih₁ ht.1, ih₂ ht.2]

/-- Guard's 17-constructor Hilbert calculus for BRA (Definition 7 of Guard 1963; Section 5.3).
    Every constructor corresponds 1:1 to one of the 14 axiom schemes and 3 inference rules. -/
inductive Deriv : Formula → Type where
  /-- Axiom 0: `¬(s(O) = O)`. -/
  | ax_succ_nonzero : Deriv (.neg (.eq (.ap₁ .s .O) .O))
  /-- Axiom 1: `o(t) = O`. -/
  | ax_o (t : Term) : Deriv (.eq (.ap₁ .o t) .O)
  /-- Axiom 2: `u(t) = t`. -/
  | ax_u (t : Term) : Deriv (.eq (.ap₁ .u t) t)
  /-- Axiom 3: `v(a, b) = b`. -/
  | ax_v (a b : Term) : Deriv (.eq (.ap₂ .v a b) b)
  /-- Axiom 4: `x = y ⊃ (x = z ⊃ y = z)`. -/
  | ax_eqTrans (x y z : Term) : Deriv (.imp (.eq x y) (.imp (.eq x z) (.eq y z)))
  /-- Axiom 5: `a = b ⊃ f(a) = f(b)`. -/
  | ax_eqCong₁ (f : Fun₁) (a b : Term) : Deriv (.imp (.eq a b) (.eq (.ap₁ f a) (.ap₁ f b)))
  /-- Axiom 6: `a = b ⊃ g(a, c) = g(b, c)`. -/
  | ax_eqCongL (g : Fun₂) (a b c : Term) :
      Deriv (.imp (.eq a b) (.eq (.ap₂ g a c) (.ap₂ g b c)))
  /-- Axiom 7: `a = b ⊃ g(c, a) = g(c, b)`. -/
  | ax_eqCongR (g : Fun₂) (a b c : Term) :
      Deriv (.imp (.eq a b) (.eq (.ap₂ g c a) (.ap₂ g c b)))
  /-- Axiom 8: `C(g, f₁, f₂)(t) = g(f₁(t), f₂(t))`. -/
  | ax_C (g : Fun₂) (f₁ f₂ : Fun₁) (t : Term) :
      Deriv (.eq (.ap₁ (.C g f₁ f₂) t) (.ap₂ g (.ap₁ f₁ t) (.ap₁ f₂ t)))
  /-- Axiom 9: `R(f, g₁, g₂)(x, O) = f(x)`. -/
  | ax_R_base (f : Fun₁) (g₁ g₂ : Fun₂) (x : Term) :
      Deriv (.eq (.ap₂ (.R f g₁ g₂) x .O) (.ap₁ f x))
  /-- Axiom 10: `R(f, g₁, g₂)(x, s(n)) = g₁(g₂(x, n), R(f, g₁, g₂)(x, n))`. -/
  | ax_R_step (f : Fun₁) (g₁ g₂ : Fun₂) (x n : Term) :
      Deriv (.eq (.ap₂ (.R f g₁ g₂) x (.ap₁ .s n))
        (.ap₂ g₁ (.ap₂ g₂ x n) (.ap₂ (.R f g₁ g₂) x n)))
  /-- Axiom 11: `A ⊃ (B ⊃ A)`. -/
  | axK (A B : Formula) : Deriv (.imp A (.imp B A))
  /-- Axiom 12: `(A ⊃ (B ⊃ C)) ⊃ ((A ⊃ B) ⊃ (A ⊃ C))`. -/
  | axS (A B C : Formula) : Deriv (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  /-- Axiom 13: `(¬A ⊃ ¬B) ⊃ (B ⊃ A)`. -/
  | axNeg (A B : Formula) : Deriv (.imp (.imp (.neg A) (.neg B)) (.imp B A))
  /-- Rule I (modus ponens): from `A ⊃ B` and `A`, infer `B`. -/
  | mp {A B : Formula} : Deriv (.imp A B) → Deriv A → Deriv B
  /-- Rule III (variable instantiation): from `A`, infer `substF a t A`. -/
  | ruleInst (a : ℕ) (t : Term) {A : Formula} : Deriv A → Deriv (substF a t A)
  /-- Rule VI (induction on `x_a`): from `A[O/x_a]` and `A ⊃ A[s(x_a)/x_a]`, infer `A`. -/
  | ruleIndNat (a : ℕ) {A : Formula} :
      Deriv (substF a .O A) → Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) → Deriv A

/-- Propositional provability in BRA: existence of a Hilbert derivation. -/
@[expose] def Provable (A : Formula) : Prop :=
  Nonempty (Deriv A)

/-- Standard-model soundness of BRA: every derivable formula is valid in `ℕ`. -/
theorem bra_sound {A : Formula} (d : Deriv A) : ∀ ρ : ℕ → ℕ, evalFormula ρ A := by
  induction d with
  | ax_succ_nonzero => intro ρ h; simp only [evalFormula, evalTerm, eval₁] at h; omega
  | ax_o t => intro ρ; simp only [evalFormula, evalTerm, eval₁]
  | ax_u t => intro ρ; simp only [evalFormula, evalTerm, eval₁]
  | ax_v a b => intro ρ; simp only [evalFormula, evalTerm, eval₂]
  | ax_eqTrans x y z => intro ρ h₁ h₂; exact h₁.symm.trans h₂
  | ax_eqCong₁ f a b => intro ρ h; exact congrArg (eval₁ f) h
  | ax_eqCongL g a b c => intro ρ h; exact congrArg (fun u ↦ eval₂ g u _) h
  | ax_eqCongR g a b c => intro ρ h; exact congrArg (eval₂ g _) h
  | ax_C g f₁ f₂ t => intro ρ; simp only [evalFormula, evalTerm, eval₁]
  | ax_R_base f g₁ g₂ x => intro ρ; simp only [evalFormula, evalTerm, eval₂]
  | ax_R_step f g₁ g₂ x n => intro ρ; simp only [evalFormula, evalTerm, eval₁, eval₂]
  | axK A B => intro ρ h _; exact h
  | axS A B C => intro ρ h₁ h₂ hA; exact h₁ hA (h₂ hA)
  | axNeg A B =>
    intro ρ h hB
    exact Classical.byContradiction fun hA ↦ h hA hB
  | mp _ _ ih₁ ih₂ => intro ρ; exact ih₁ ρ (ih₂ ρ)
  | ruleInst a t _ ih =>
    intro ρ
    rw [evalFormula_substF]
    exact ih _
  | @ruleIndNat a B _ _ ihBase ihStep =>
    intro ρ
    have hAll : ∀ n : ℕ, evalFormula (fun k ↦ if k = a then n else ρ k) B := by
      intro n
      induction n with
      | zero =>
        have hb := ihBase ρ
        rw [evalFormula_substF] at hb
        exact hb
      | succ n ihn =>
        have hs := ihStep (fun k ↦ if k = a then n else ρ k) ihn
        rw [evalFormula_substF] at hs
        have hfun :
            (fun k ↦ if k = a then evalTerm (fun k ↦ if k = a then n else ρ k)
              (.ap₁ .s (.var a)) else if k = a then n else ρ k) =
            (fun k ↦ if k = a then n + 1 else ρ k) := by
          funext k
          split
          · simp only [evalTerm, eval₁, ↓reduceIte]
          · rfl
        rwa [hfun] at hs
    have hρ : (fun k ↦ if k = a then ρ a else ρ k) = ρ := by
      funext k
      split
      · next h => subst h; rfl
      · rfl
    have hres := hAll (ρ a)
    rwa [hρ] at hres

/-- Consistency of BRA in the standard model: `O = s(O)` is not provable. -/
theorem bra_consistent : ¬ Provable pFalse := by
  rintro ⟨d⟩
  have h := bra_sound d (fun _ ↦ 0)
  simp only [pFalse, evalFormula, evalTerm, eval₁] at h
  omega

end Papers.arxiv_2606_01898
