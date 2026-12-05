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

public import Papers.arxiv_2606_01898.Calculus

/-!
# Basic Combinators and Internal Arithmetic in BRA

This module defines Church's unary/binary function combinators and core arithmetic operations in
BRA, proving both their internal (`Deriv`) defining equations / algebraic laws and their
standard-model (`eval₁`/`eval₂`) specifications:
- Composition and projections: `comp₁`, `const₁`, `fst₁`, `projL`, `snd₁`.
- Church's nested-`R` iteration combinator `iter` (Section 6.3 of `arXiv:2606.01898`).
- Arithmetic: `add`, `pred`, `sub`, `mul`, `zeroIfPos`, `zeroIfZero`, `isZero`, `isPos`,
  `incIfZeroL`, `rsub`, `dist`, `eqb`, `addPos`, `ifZero₁`.
- Key internal arithmetic laws including `succ_ne_zero`, `add_comm`, `add_assoc`, `sub_sub`,
  `rsub_eq_sub`, `add_sub_of_sub_eq_zero`, and `eq_of_dist_eq_zero`.
-/

public section

namespace Papers.arxiv_2606_01898

/-! ### Core combinators and nested-`R` iteration (Section 6.3) -/

/-- Unary composition `comp₁ f₁ f₂ (t) = f₁(f₂(t))`. -/
@[expose] def comp₁ (f₁ f₂ : Fun₁) : Fun₁ :=
  .C (.R f₁ .v .v) f₂ .o

/-- Constant unary function `const₁ k (t) = k_k`. -/
@[expose] def const₁ : ℕ → Fun₁
  | 0 => .o
  | k + 1 => comp₁ .s (const₁ k)

/-- Left-ignoring-right binary lift `fst₁ f (x, y) = f(x)`. -/
@[expose] def fst₁ (f : Fun₁) : Fun₂ :=
  .R f .v .v

/-- First projection `projL(x, y) = x`. -/
@[expose] def projL : Fun₂ :=
  fst₁ .u

/-- Right-ignoring-left binary lift `snd₁ f (x, y) = f(y)` (Section 6.3 nested-`R` step). -/
@[expose] def snd₁ (f : Fun₁) : Fun₂ :=
  .R (comp₁ f .o) (fst₁ (comp₁ f .s)) .v

/-- Iteration combinator `iter f (x, n) = f^n(x)` built via the nested-`R` trick (Section 6.3). -/
@[expose] def iter (f : Fun₁) : Fun₂ :=
  .R .u (snd₁ f) .v

/-- Internal defining equation `comp₁ f₁ f₂ (t) = f₁(f₂(t))`. -/
def comp₁_eq (f₁ f₂ : Fun₁) (t : Term) :
    Deriv (.eq (.ap₁ (comp₁ f₁ f₂) t) (.ap₁ f₁ (.ap₁ f₂ t))) :=
  let h₁ := Deriv.ax_C (.R f₁ .v .v) f₂ .o t
  let h₂ := eqCongR (.R f₁ .v .v) (.ap₁ f₂ t) (.ax_o t)
  let h₃ := Deriv.ax_R_base f₁ .v .v (.ap₁ f₂ t)
  eqTrans (eqTrans h₁ h₂) h₃

/-- Standard-model evaluation of `comp₁`. -/
@[simp] theorem eval₁_comp₁ (f₁ f₂ : Fun₁) (x : ℕ) :
    eval₁ (comp₁ f₁ f₂) x = eval₁ f₁ (eval₁ f₂ x) := by
  simp only [comp₁, eval₁, eval₂]

/-- Internal defining equation `const₁ k (t) = numeral k`. -/
def const₁_eq : (k : ℕ) → (t : Term) → Deriv (.eq (.ap₁ (const₁ k) t) (numeral k))
  | 0, t => .ax_o t
  | k + 1, t => eqTrans (comp₁_eq .s (const₁ k) t) (eqCong₁ .s (const₁_eq k t))

/-- Standard-model evaluation of `const₁`. -/
@[simp] theorem eval₁_const₁ (k x : ℕ) : eval₁ (const₁ k) x = k := by
  induction k with
  | zero => simp only [const₁, eval₁]
  | succ k ih => simp only [const₁, eval₁_comp₁, eval₁, ih]

/-- Internal defining equation `fst₁ f (x, y) = f(x)`, proved by internal induction on `y`. -/
def fst₁_eq (f : Fun₁) (x y : Term) : Deriv (.eq (.ap₂ (fst₁ f) x y) (.ap₁ f x)) :=
  let a := freshVarT x
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  let A : Formula := .eq (.ap₂ (fst₁ f) x (.var a)) (.ap₁ f x)
  let hBase : Deriv (substF a .O A) := by
    simpa [A, fst₁, hsub] using Deriv.ax_R_base f .v .v x
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    have hR : Deriv (.eq (.ap₂ (fst₁ f) x (.ap₁ .s (.var a)))
        (.ap₂ (fst₁ f) x (.var a))) :=
      eqTrans (.ax_R_step f .v .v x (.var a)) (.ax_v (.ap₂ .v x (.var a)) _)
    have hTr : Deriv (.imp (.eq (.ap₂ (fst₁ f) x (.var a)) (.ap₁ f x))
        (.eq (.ap₂ (fst₁ f) x (.ap₁ .s (.var a))) (.ap₁ f x))) :=
      impEqTrans (impLift A hR) (impRefl A)
    simpa [A, hsub] using hTr
  let hAll : Deriv A := .ruleIndNat a hBase hStep
  by simpa [A, hsub] using Deriv.ruleInst a y hAll

/-- Standard-model evaluation of `fst₁`. -/
@[simp] theorem eval₂_fst₁ (f : Fun₁) (x y : ℕ) : eval₂ (fst₁ f) x y = eval₁ f x := by
  induction y with
  | zero => simp only [fst₁, eval₂]
  | succ y ih => simpa only [fst₁, eval₂] using ih

/-- Internal defining equation `projL(x, y) = x`. -/
def projL_eq (x y : Term) : Deriv (.eq (.ap₂ projL x y) x) :=
  eqTrans (fst₁_eq .u x y) (.ax_u x)

/-- Standard-model evaluation of `projL`. -/
@[simp] theorem eval₂_projL (x y : ℕ) : eval₂ projL x y = x := by
  simp only [projL, eval₂_fst₁, eval₁]

/-- Internal equation `snd₁ f (x, y) = f(y)`, proved by internal induction (Section 6.3). -/
def snd₁_eq (f : Fun₁) (x y : Term) : Deriv (.eq (.ap₂ (snd₁ f) x y) (.ap₁ f y)) :=
  let a := freshVarT x
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  let A : Formula := .eq (.ap₂ (snd₁ f) x (.var a)) (.ap₁ f (.var a))
  let hBase : Deriv (substF a .O A) := by
    have h₁ := Deriv.ax_R_base (comp₁ f .o) (fst₁ (comp₁ f .s)) .v x
    have h₂ := comp₁_eq f .o x
    have h₃ := eqCong₁ f (.ax_o x)
    simpa [A, snd₁, hsub] using eqTrans (eqTrans h₁ h₂) h₃
  let hStep : Deriv (substF a (.ap₁ .s (.var a)) A) := by
    have h₁ := Deriv.ax_R_step (comp₁ f .o) (fst₁ (comp₁ f .s)) .v x (.var a)
    have h₂ := fst₁_eq (comp₁ f .s) (.ap₂ .v x (.var a)) (.ap₂ (snd₁ f) x (.var a))
    have h₃ := comp₁_eq f .s (.ap₂ .v x (.var a))
    have h₄ := eqCong₁ f (eqCong₁ .s (.ax_v x (.var a)))
    simpa [A, snd₁, hsub] using
      eqTrans (eqTrans (eqTrans h₁ h₂) h₃) h₄
  let hAll : Deriv A := ruleCasesNat a hBase hStep
  by simpa [A, hsub] using Deriv.ruleInst a y hAll

/-- Standard-model evaluation of `snd₁`. -/
@[simp] theorem eval₂_snd₁ (f : Fun₁) (x y : ℕ) : eval₂ (snd₁ f) x y = eval₁ f y := by
  cases y with
  | zero => simp only [snd₁, eval₂, eval₁_comp₁, eval₁]
  | succ y => simp only [snd₁, eval₂, eval₂_fst₁, eval₁_comp₁, eval₁]

/-- Internal base equation `iter f (x, O) = x`. -/
def iter_zero (f : Fun₁) (x : Term) : Deriv (.eq (.ap₂ (iter f) x .O) x) :=
  eqTrans (.ax_R_base .u (snd₁ f) .v x) (.ax_u x)

/-- Internal step equation `iter f (x, s(n)) = f(iter f (x, n))` (Section 6.3). -/
def iter_succ (f : Fun₁) (x n : Term) :
    Deriv (.eq (.ap₂ (iter f) x (.ap₁ .s n)) (.ap₁ f (.ap₂ (iter f) x n))) :=
  eqTrans (.ax_R_step .u (snd₁ f) .v x n) (snd₁_eq f (.ap₂ .v x n) (.ap₂ (iter f) x n))

/-- Internal inner-step equation `iter f (x, s(n)) = iter f (f(x), n)`. -/
def iter_succ_inner (f : Fun₁) (x n : Term) :
    Deriv (.eq (.ap₂ (iter f) x (.ap₁ .s n)) (.ap₂ (iter f) (.ap₁ f x) n)) :=
  let a := freshVarT x
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  let A : Formula := .eq (.ap₂ (iter f) x (.ap₁ .s (.var a))) (.ap₂ (iter f) (.ap₁ f x) (.var a))
  let hBase : Deriv (substF a .O A) := by
    have h₁ := iter_succ f x .O
    have h₂ := eqCong₁ f (iter_zero f x)
    have h₃ := eqSymm (iter_zero f (.ap₁ f x))
    simpa [A, hsub] using eqTrans (eqTrans h₁ h₂) h₃
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    have hL := impLift A (iter_succ f x (.ap₁ .s (.var a)))
    have hM := impCong₁ f (impRefl A)
    have hR := impLift A (eqSymm (iter_succ f (.ap₁ f x) (.var a)))
    simpa [A, hsub] using impEqTrans (impEqTrans hL hM) hR
  by simpa [A, hsub] using
    Deriv.ruleInst a n (.ruleIndNat a hBase hStep)

/-- Standard-model evaluation of `iter` at `0`. -/
@[simp] theorem eval₂_iter_zero (f : Fun₁) (x : ℕ) : eval₂ (iter f) x 0 = x := by
  simp only [iter, eval₂, eval₁]

/-- Standard-model evaluation of `iter` at `n + 1`. -/
@[simp] theorem eval₂_iter_succ (f : Fun₁) (x n : ℕ) :
    eval₂ (iter f) x (n + 1) = eval₁ f (eval₂ (iter f) x n) := by
  simp only [iter, eval₂, eval₂_snd₁]

/-- Standard-model inner step of `iter`: `iter f x (n + 1) = iter f (f x) n`. -/
theorem eval₂_iter_succ_inner (f : Fun₁) (x n : ℕ) :
    eval₂ (iter f) x (n + 1) = eval₂ (iter f) (eval₁ f x) n := by
  have h := bra_sound (iter_succ_inner f (.var 0) (.var 1)) (fun k ↦ if k = 0 then x else n)
  simpa [eval₁, show (1 : ℕ) ≠ 0 by omega] using h

/-! ### Addition, predecessor, subtraction, multiplication, and conditionals -/

/-- Addition `add(x, y) = x + y`. -/
@[expose] def add : Fun₂ := iter .s

/-- Predecessor `pred(0) = 0`, `pred(s(n)) = n`. -/
@[expose] def pred : Fun₁ := .C (.R .o (fst₁ .u) .v) .o .u

/-- Truncated subtraction (monus) `sub(x, y) = x - y`. -/
@[expose] def sub : Fun₂ := iter pred

/-- Multiplication `mul(x, y) = x * y`. -/
@[expose] def mul : Fun₂ := .R .o add projL

/-- Conditional zeroing: `zeroIfPos(x, O) = x`, `zeroIfPos(x, s(n)) = O`. -/
@[expose] def zeroIfPos : Fun₂ := .R .u (fst₁ .o) .v

/-- Conditional selection: `zeroIfZero(x, O) = O`, `zeroIfZero(x, s(n)) = x`. -/
@[expose] def zeroIfZero : Fun₂ := .R .o projL projL

/-- Zero predicate: `isZero(O) = s(O)`, `isZero(s(n)) = O`. -/
@[expose] def isZero : Fun₁ := .C zeroIfPos (const₁ 1) .u

/-- Positive predicate: `isPos(O) = O`, `isPos(s(n)) = s(O)`. -/
@[expose] def isPos : Fun₁ := .C zeroIfZero (const₁ 1) .u

/-- Increment-if-zero: `incIfZeroL(O, b) = s(b)`, `incIfZeroL(s(c), b) = O`. -/
@[expose] def incIfZeroL : Fun₂ := .R isZero add (fst₁ isZero)

/-- Reversed subtraction `rsub(x, y) = y - x`. -/
@[expose] def rsub : Fun₂ := .R .o incIfZeroL sub

/-- Positive-indicator addition `addPos(a, b) = isPos(a) + b`. -/
@[expose] def addPos : Fun₂ := .R isPos (snd₁ .s) .v

/-- Unary if-zero conditional `ifZero₁ c t e (x) = if c(x) = O then t(x) else e(x)`. -/
@[expose] def ifZero₁ (c t e : Fun₁) : Fun₁ :=
  .C add (.C zeroIfPos t c) (.C zeroIfZero e c)

/-- Internal base equation `add(x, O) = x`. -/
def add_zero (x : Term) : Deriv (.eq (.ap₂ add x .O) x) := iter_zero .s x

/-- Internal step equation `add(x, s(y)) = s(add(x, y))`. -/
def add_succ (x y : Term) : Deriv (.eq (.ap₂ add x (.ap₁ .s y)) (.ap₁ .s (.ap₂ add x y))) :=
  iter_succ .s x y

/-- Standard-model evaluation of `add`. -/
@[simp] theorem eval₂_add (x y : ℕ) : eval₂ add x y = x + y := by
  induction y with
  | zero => simp only [add, eval₂_iter_zero, Nat.add_zero]
  | succ y ih =>
    rw [show eval₂ add x (y + 1) = eval₁ .s (eval₂ add x y) from eval₂_iter_succ .s x y, ih]
    simp only [eval₁]
    omega

/-- Internal law `add(O, y) = y`. -/
def zero_add (y : Term) : Deriv (.eq (.ap₂ add .O y) y) :=
  let A : Formula := .eq (.ap₂ add .O (.var 0)) (.var 0)
  let hBase : Deriv (substF 0 .O A) := add_zero .O
  let hStep : Deriv (.imp A (substF 0 (.ap₁ .s (.var 0)) A)) :=
    impEqTrans (impLift A (add_succ .O (.var 0))) (impCong₁ .s (impRefl A))
  by simpa [A] using
    Deriv.ruleInst 0 y (.ruleIndNat 0 hBase hStep)

/-- Internal law `add(s(x), y) = s(add(x, y))`. -/
def succ_add (x y : Term) : Deriv (.eq (.ap₂ add (.ap₁ .s x) y) (.ap₁ .s (.ap₂ add x y))) :=
  eqTrans (eqSymm (iter_succ_inner .s x y)) (add_succ x y)

/-- Internal commutativity `add(x, y) = add(y, x)`. -/
def add_comm (x y : Term) : Deriv (.eq (.ap₂ add x y) (.ap₂ add y x)) :=
  let a := freshVarT x
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  let A : Formula := .eq (.ap₂ add x (.var a)) (.ap₂ add (.var a) x)
  let hBase : Deriv (substF a .O A) := by
    simpa [A, hsub] using
      eqTrans (add_zero x) (eqSymm (zero_add x))
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    have h₁ := impLift A (add_succ x (.var a))
    have h₂ := impCong₁ .s (impRefl A)
    have h₃ := impLift A (eqSymm (succ_add (.var a) x))
    simpa [A, hsub] using impEqTrans (impEqTrans h₁ h₂) h₃
  by simpa [A, hsub] using
    Deriv.ruleInst a y (.ruleIndNat a hBase hStep)

/-- Internal associativity `add(add(x, y), z) = add(x, add(y, z))`. -/
def add_assoc (x y z : Term) :
    Deriv (.eq (.ap₂ add (.ap₂ add x y) z) (.ap₂ add x (.ap₂ add y z))) :=
  let a := max (freshVarT x) (freshVarT y)
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_max_left _ _)
  have hay : occursT a y = false := occursT_eq_false_of_freshVarT_le (Nat.le_max_right _ _)
  have hsubx (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  have hsuby (r : Term) : substT a r y = y := substT_of_not_occursT hay r
  let A : Formula := .eq (.ap₂ add (.ap₂ add x y) (.var a)) (.ap₂ add x (.ap₂ add y (.var a)))
  let hBase : Deriv (substF a .O A) := by
    simpa [A, hsubx, hsuby] using
      eqTrans (add_zero (.ap₂ add x y)) (eqCongR add x (eqSymm (add_zero y)))
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    have h₁ := impLift A (add_succ (.ap₂ add x y) (.var a))
    have h₂ := impCong₁ .s (impRefl A)
    have h₃ := impLift A (eqSymm (add_succ x (.ap₂ add y (.var a))))
    have h₄ := impLift A (eqCongR add x (eqSymm (add_succ y (.var a))))
    simpa [A, hsubx, hsuby] using
      impEqTrans (impEqTrans (impEqTrans h₁ h₂) h₃) h₄
  by simpa [A, hsubx, hsuby] using
    Deriv.ruleInst a z (.ruleIndNat a hBase hStep)

/-- Internal equation `pred(O) = O`. -/
def pred_zero : Deriv (.eq (.ap₁ pred .O) .O) :=
  let h₁ := Deriv.ax_C (.R .o (fst₁ .u) .v) .o .u .O
  let h₂ := eqCong₂ (.R .o (fst₁ .u) .v) (.ax_o .O) (.ax_u .O)
  let h₃ := eqTrans (.ax_R_base .o (fst₁ .u) .v .O) (.ax_o .O)
  eqTrans (eqTrans h₁ h₂) h₃

/-- Internal equation `pred(s(n)) = n`. -/
def pred_succ (n : Term) : Deriv (.eq (.ap₁ pred (.ap₁ .s n)) n) :=
  let h₁ := Deriv.ax_C (.R .o (fst₁ .u) .v) .o .u (.ap₁ .s n)
  let h₂ := eqCongR (.R .o (fst₁ .u) .v) (.ap₁ .o (.ap₁ .s n)) (.ax_u (.ap₁ .s n))
  let h₃ := Deriv.ax_R_step .o (fst₁ .u) .v (.ap₁ .o (.ap₁ .s n)) n
  let h₄ := fst₁_eq .u (.ap₂ .v (.ap₁ .o (.ap₁ .s n)) n) _
  let h₅ := eqTrans (.ax_u (.ap₂ .v (.ap₁ .o (.ap₁ .s n)) n)) (.ax_v (.ap₁ .o (.ap₁ .s n)) n)
  eqTrans (eqTrans (eqTrans (eqTrans h₁ h₂) h₃) h₄) h₅

/-- Standard-model evaluation of `pred`. -/
@[simp] theorem eval₁_pred (n : ℕ) : eval₁ pred n = n - 1 := by
  cases n with
  | zero => simp only [pred, eval₁, eval₂]
  | succ n => simp only [pred, eval₁, eval₂, eval₂_fst₁]; omega

/-- Internal base equation `sub(x, O) = x`. -/
def sub_zero (x : Term) : Deriv (.eq (.ap₂ sub x .O) x) := iter_zero pred x

/-- Internal step equation `sub(x, s(y)) = pred(sub(x, y))`. -/
def sub_succ (x y : Term) : Deriv (.eq (.ap₂ sub x (.ap₁ .s y)) (.ap₁ pred (.ap₂ sub x y))) :=
  iter_succ pred x y

/-- Standard-model evaluation of `sub`. -/
@[simp] theorem eval₂_sub (x y : ℕ) : eval₂ sub x y = x - y := by
  induction y with
  | zero => simp only [sub, eval₂_iter_zero, Nat.sub_zero]
  | succ y ih =>
    rw [show eval₂ sub x (y + 1) = eval₁ pred (eval₂ sub x y) from eval₂_iter_succ pred x y,
      eval₁_pred, ih]
    omega

/-- Internal law `sub(O, y) = O`. -/
def zero_sub (y : Term) : Deriv (.eq (.ap₂ sub .O y) .O) :=
  let A : Formula := .eq (.ap₂ sub .O (.var 0)) .O
  let hBase : Deriv (substF 0 .O A) := sub_zero .O
  let hStep : Deriv (.imp A (substF 0 (.ap₁ .s (.var 0)) A)) :=
    impEqTrans (impEqTrans (impLift A (sub_succ .O (.var 0))) (impCong₁ pred (impRefl A)))
      (impLift A pred_zero)
  by simpa [A] using
    Deriv.ruleInst 0 y (.ruleIndNat 0 hBase hStep)

/-- Internal law `sub(s(x), s(y)) = sub(x, y)`. -/
def succ_sub_succ (x y : Term) :
    Deriv (.eq (.ap₂ sub (.ap₁ .s x) (.ap₁ .s y)) (.ap₂ sub x y)) :=
  eqTrans (iter_succ_inner pred (.ap₁ .s x) y) (eqCongL sub y (pred_succ x))

/-- Internal law `sub(x, x) = O`. -/
def sub_self (x : Term) : Deriv (.eq (.ap₂ sub x x) .O) :=
  let A : Formula := .eq (.ap₂ sub (.var 0) (.var 0)) .O
  let hBase : Deriv (substF 0 .O A) := sub_zero .O
  let hStep : Deriv (.imp A (substF 0 (.ap₁ .s (.var 0)) A)) :=
    impEqTrans (impLift A (succ_sub_succ (.var 0) (.var 0))) (impRefl A)
  by simpa [A] using
    Deriv.ruleInst 0 x (.ruleIndNat 0 hBase hStep)

/-- Internal law `sub(add(x, y), y) = x`. -/
def sub_add_cancel_right (x y : Term) : Deriv (.eq (.ap₂ sub (.ap₂ add x y) y) x) :=
  let a := freshVarT x
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  let A : Formula := .eq (.ap₂ sub (.ap₂ add x (.var a)) (.var a)) x
  let hBase : Deriv (substF a .O A) := by
    simpa [A, hsub] using
      eqTrans (sub_zero (.ap₂ add x .O)) (add_zero x)
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    have h₁ := eqCongL sub (.ap₁ .s (.var a)) (add_succ x (.var a))
    have h₂ := succ_sub_succ (.ap₂ add x (.var a)) (.var a)
    simpa [A, hsub] using
      impEqTrans (impLift A (eqTrans h₁ h₂)) (impRefl A)
  by simpa [A, hsub] using
    Deriv.ruleInst a y (.ruleIndNat a hBase hStep)

/-- Internal law `sub(add(x, y), x) = y`. -/
def sub_add_cancel_left (x y : Term) : Deriv (.eq (.ap₂ sub (.ap₂ add x y) x) y) :=
  eqTrans (eqCongL sub x (add_comm x y)) (sub_add_cancel_right y x)

/-- Internal law `sub(sub(x, y), z) = sub(x, add(y, z))`. -/
def sub_sub (x y z : Term) :
    Deriv (.eq (.ap₂ sub (.ap₂ sub x y) z) (.ap₂ sub x (.ap₂ add y z))) :=
  let a := max (freshVarT x) (freshVarT y)
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_max_left _ _)
  have hay : occursT a y = false := occursT_eq_false_of_freshVarT_le (Nat.le_max_right _ _)
  have hsubx (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  have hsuby (r : Term) : substT a r y = y := substT_of_not_occursT hay r
  let A : Formula := .eq (.ap₂ sub (.ap₂ sub x y) (.var a)) (.ap₂ sub x (.ap₂ add y (.var a)))
  let hBase : Deriv (substF a .O A) := by
    simpa [A, hsubx, hsuby] using
      eqTrans (sub_zero (.ap₂ sub x y)) (eqCongR sub x (eqSymm (add_zero y)))
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    have h₁ := impLift A (sub_succ (.ap₂ sub x y) (.var a))
    have h₂ := impCong₁ pred (impRefl A)
    have h₃ := impLift A (eqSymm (sub_succ x (.ap₂ add y (.var a))))
    have h₄ := impLift A (eqCongR sub x (eqSymm (add_succ y (.var a))))
    simpa [A, hsubx, hsuby] using
      impEqTrans (impEqTrans (impEqTrans h₁ h₂) h₃) h₄
  by simpa [A, hsubx, hsuby] using
    Deriv.ruleInst a z (.ruleIndNat a hBase hStep)

/-- Internal law `sub(x, add(x, y)) = O`. -/
def sub_add_right_zero (x y : Term) : Deriv (.eq (.ap₂ sub x (.ap₂ add x y)) .O) :=
  eqTrans (eqSymm (sub_sub x x y)) (eqTrans (eqCongL sub y (sub_self x)) (zero_sub y))

/-- Internal law `sub(y, add(x, y)) = O`. -/
def sub_add_left_zero (x y : Term) : Deriv (.eq (.ap₂ sub y (.ap₂ add x y)) .O) :=
  eqTrans (eqCongR sub y (add_comm x y)) (sub_add_right_zero y x)

/-- Internal base equation `mul(x, O) = O`. -/
def mul_zero (x : Term) : Deriv (.eq (.ap₂ mul x .O) .O) :=
  eqTrans (.ax_R_base .o add projL x) (.ax_o x)

/-- Internal step equation `mul(x, s(y)) = add(x, mul(x, y))`. -/
def mul_succ (x y : Term) :
    Deriv (.eq (.ap₂ mul x (.ap₁ .s y)) (.ap₂ add x (.ap₂ mul x y))) :=
  eqTrans (.ax_R_step .o add projL x y) (eqCongL add (.ap₂ mul x y) (projL_eq x y))

/-- Internal law `mul(O, y) = O`. -/
def zero_mul (y : Term) : Deriv (.eq (.ap₂ mul .O y) .O) :=
  let A : Formula := .eq (.ap₂ mul .O (.var 0)) .O
  let hBase : Deriv (substF 0 .O A) := mul_zero .O
  let hStep : Deriv (.imp A (substF 0 (.ap₁ .s (.var 0)) A)) :=
    impEqTrans (impEqTrans (impLift A (mul_succ .O (.var 0))) (impLift A (zero_add _))) (impRefl A)
  by simpa [A] using
    Deriv.ruleInst 0 y (.ruleIndNat 0 hBase hStep)

/-- Internal law `mul(s(O), y) = y`. -/
def one_mul (y : Term) : Deriv (.eq (.ap₂ mul (numeral 1) y) y) :=
  let A : Formula := .eq (.ap₂ mul (numeral 1) (.var 0)) (.var 0)
  let hBase : Deriv (substF 0 .O A) := mul_zero (numeral 1)
  let hStep : Deriv (.imp A (substF 0 (.ap₁ .s (.var 0)) A)) :=
    let h₁ := impLift A (mul_succ (numeral 1) (.var 0))
    let h₂ := impCongR add (numeral 1) (impRefl A)
    let h₃ := impLift A (eqTrans (succ_add .O (.var 0)) (eqCong₁ .s (zero_add (.var 0))))
    impEqTrans (impEqTrans h₁ h₂) h₃
  by simpa [A] using
    Deriv.ruleInst 0 y (.ruleIndNat 0 hBase hStep)

/-- Standard-model evaluation of `mul`. -/
@[simp] theorem eval₂_mul (x y : ℕ) : eval₂ mul x y = x * y := by
  induction y with
  | zero => simp only [mul, eval₂, eval₁, Nat.mul_zero]
  | succ y ih =>
    simp only [mul, eval₂, eval₂_add, eval₂_projL]
    rw [show eval₂ (Fun₂.R Fun₁.o add projL) x y = eval₂ mul x y from rfl, ih, Nat.mul_succ]
    omega

/-- Internal equation `zeroIfPos(x, O) = x`. -/
def zeroIfPos_zero (x : Term) : Deriv (.eq (.ap₂ zeroIfPos x .O) x) :=
  eqTrans (.ax_R_base .u (fst₁ .o) .v x) (.ax_u x)

/-- Internal equation `zeroIfPos(x, s(n)) = O`. -/
def zeroIfPos_succ (x n : Term) : Deriv (.eq (.ap₂ zeroIfPos x (.ap₁ .s n)) .O) :=
  eqTrans (eqTrans (.ax_R_step .u (fst₁ .o) .v x n) (fst₁_eq .o (.ap₂ .v x n) _)) (.ax_o _)

/-- Standard-model evaluation of `zeroIfPos`. -/
@[simp] theorem eval₂_zeroIfPos (x c : ℕ) :
    eval₂ zeroIfPos x c = if c = 0 then x else 0 := by
  cases c with
  | zero => simp only [zeroIfPos, eval₂, eval₁, ↓reduceIte]
  | succ c => simp only [zeroIfPos, eval₂, eval₂_fst₁, eval₁, Nat.succ_ne_zero, ↓reduceIte]

/-- Internal equation `zeroIfZero(x, O) = O`. -/
def zeroIfZero_zero (x : Term) : Deriv (.eq (.ap₂ zeroIfZero x .O) .O) :=
  eqTrans (.ax_R_base .o projL projL x) (.ax_o x)

/-- Internal equation `zeroIfZero(x, s(n)) = x`. -/
def zeroIfZero_succ (x n : Term) : Deriv (.eq (.ap₂ zeroIfZero x (.ap₁ .s n)) x) :=
  eqTrans (eqTrans (.ax_R_step .o projL projL x n) (projL_eq (.ap₂ projL x n) _)) (projL_eq x n)

/-- Standard-model evaluation of `zeroIfZero`. -/
@[simp] theorem eval₂_zeroIfZero (x c : ℕ) :
    eval₂ zeroIfZero x c = if c = 0 then 0 else x := by
  cases c with
  | zero => simp only [zeroIfZero, eval₂, eval₁, ↓reduceIte]
  | succ c => simp only [zeroIfZero, eval₂, eval₂_projL, Nat.succ_ne_zero, ↓reduceIte]

/-- Internal equation `isZero(O) = s(O)`. -/
def isZero_zero : Deriv (.eq (.ap₁ isZero .O) (numeral 1)) :=
  eqTrans (eqTrans (.ax_C zeroIfPos (const₁ 1) .u .O)
    (eqCong₂ zeroIfPos (const₁_eq 1 .O) (.ax_u .O))) (zeroIfPos_zero (numeral 1))

/-- Internal equation `isZero(s(n)) = O`. -/
def isZero_succ (n : Term) : Deriv (.eq (.ap₁ isZero (.ap₁ .s n)) .O) :=
  eqTrans (eqTrans (.ax_C zeroIfPos (const₁ 1) .u (.ap₁ .s n))
    (eqCongR zeroIfPos _ (.ax_u (.ap₁ .s n)))) (zeroIfPos_succ _ n)

/-- Standard-model evaluation of `isZero`. -/
@[simp] theorem eval₁_isZero (n : ℕ) : eval₁ isZero n = if n = 0 then 1 else 0 := by
  cases n <;> simp only [isZero, eval₁, eval₂_zeroIfPos, eval₁_const₁, Nat.succ_ne_zero, ↓reduceIte]

/-- Internal equation `isPos(O) = O`. -/
def isPos_zero : Deriv (.eq (.ap₁ isPos .O) .O) :=
  eqTrans (eqTrans (.ax_C zeroIfZero (const₁ 1) .u .O)
    (eqCongR zeroIfZero _ (.ax_u .O))) (zeroIfZero_zero _)

/-- Internal equation `isPos(s(n)) = s(O)`. -/
def isPos_succ (n : Term) : Deriv (.eq (.ap₁ isPos (.ap₁ .s n)) (numeral 1)) :=
  eqTrans (eqTrans (.ax_C zeroIfZero (const₁ 1) .u (.ap₁ .s n))
    (eqCong₂ zeroIfZero (const₁_eq 1 (.ap₁ .s n)) (.ax_u (.ap₁ .s n))))
    (zeroIfZero_succ (numeral 1) n)

/-- Standard-model evaluation of `isPos`. -/
@[simp] theorem eval₁_isPos (n : ℕ) : eval₁ isPos n = if n = 0 then 0 else 1 := by
  cases n <;> simp only [isPos, eval₁, eval₂_zeroIfZero, eval₁_const₁, Nat.succ_ne_zero, ↓reduceIte]

/-- Internal Peano axiom: `¬(s(t) = O)` for every term `t`. -/
def succ_ne_zero (t : Term) : Deriv (.neg (.eq (.ap₁ .s t) .O)) :=
  let h : Deriv (.imp (.eq (.ap₁ .s t) .O) (.eq (.ap₁ .s .O) .O)) :=
    impEqTrans (impEqTrans (impLift (.eq (.ap₁ .s t) .O) (eqSymm isZero_zero))
      (impEqSymm (impCong₁ isZero (impRefl (.eq (.ap₁ .s t) .O)))))
      (impLift (.eq (.ap₁ .s t) .O) (isZero_succ t))
  .mp (impContrapos h) .ax_succ_nonzero

/-- Internal Peano axiom: `¬(O = s(t))` for every term `t`. -/
def zero_ne_succ (t : Term) : Deriv (.neg (.eq .O (.ap₁ .s t))) :=
  .mp (impContrapos (impEqSymm (impRefl (.eq .O (.ap₁ .s t))))) (succ_ne_zero t)

/-- Internal equation: if `t ≠ O` then `s(pred(t)) = t`. -/
def succ_pred_of_ne_zero (t : Term) :
    Deriv (.imp (.neg (.eq t .O)) (.eq (.ap₁ .s (.ap₁ pred t)) t)) :=
  let A : Formula := .imp (.neg (.eq (.var 0) .O)) (.eq (.ap₁ .s (.ap₁ pred (.var 0))) (.var 0))
  let h0 : Deriv (substF 0 .O A) :=
    .mp (axExFalso (.eq .O .O) (.eq (.ap₁ .s (.ap₁ pred .O)) .O)) (eqRefl .O)
  let hS : Deriv (substF 0 (.ap₁ .s (.var 0)) A) :=
    impLift (.neg (.eq (.ap₁ .s (.var 0)) .O)) (eqCong₁ .s (pred_succ (.var 0)))
  by simpa [A] using
    Deriv.ruleInst 0 t (ruleCasesNat 0 h0 hS)

/-- Internal `ifZero₁` true branch: if `c(x) = O`, then `ifZero₁ c t e (x) = t(x)`. -/
def imp_ifZero₁_zero (c t e : Fun₁) {P : Formula} {x : Term}
    (hc : Deriv (.imp P (.eq (.ap₁ c x) .O))) :
    Deriv (.imp P (.eq (.ap₁ (ifZero₁ c t e) x) (.ap₁ t x))) :=
  let hC := impLift P (.ax_C add (.C zeroIfPos t c) (.C zeroIfZero e c) x)
  let hL := impEqTrans (impLift P (.ax_C zeroIfPos t c x))
    (impEqTrans (impCongR zeroIfPos (.ap₁ t x) hc) (impLift P (zeroIfPos_zero (.ap₁ t x))))
  let hR := impEqTrans (impLift P (.ax_C zeroIfZero e c x))
    (impEqTrans (impCongR zeroIfZero (.ap₁ e x) hc) (impLift P (zeroIfZero_zero (.ap₁ e x))))
  impEqTrans (impEqTrans hC (impCong₂ add hL hR)) (impLift P (add_zero (.ap₁ t x)))

/-- Internal `ifZero₁` false branch: if `c(x) = s(w)`, then `ifZero₁ c t e (x) = e(x)`. -/
def imp_ifZero₁_succ (c t e : Fun₁) {P : Formula} {x w : Term}
    (hc : Deriv (.imp P (.eq (.ap₁ c x) (.ap₁ .s w)))) :
    Deriv (.imp P (.eq (.ap₁ (ifZero₁ c t e) x) (.ap₁ e x))) :=
  let hC := impLift P (.ax_C add (.C zeroIfPos t c) (.C zeroIfZero e c) x)
  let hL := impEqTrans (impLift P (.ax_C zeroIfPos t c x))
    (impEqTrans (impCongR zeroIfPos (.ap₁ t x) hc) (impLift P (zeroIfPos_succ (.ap₁ t x) w)))
  let hR := impEqTrans (impLift P (.ax_C zeroIfZero e c x))
    (impEqTrans (impCongR zeroIfZero (.ap₁ e x) hc) (impLift P (zeroIfZero_succ (.ap₁ e x) w)))
  impEqTrans (impEqTrans hC (impCong₂ add hL hR)) (impLift P (zero_add (.ap₁ e x)))

/-- Standard-model evaluation of `ifZero₁`. -/
@[simp] theorem eval₁_ifZero₁ (c t e : Fun₁) (x : ℕ) :
    eval₁ (ifZero₁ c t e) x = if eval₁ c x = 0 then eval₁ t x else eval₁ e x := by
  simp only [ifZero₁, eval₁, eval₂_add, eval₂_zeroIfPos, eval₂_zeroIfZero]
  split <;> omega

/-! ### Reversed subtraction `rsub`, equality from zero distance, and `addPos` -/

/-- Internal equation `incIfZeroL(O, b) = s(b)`. -/
def incIfZeroL_zero (b : Term) : Deriv (.eq (.ap₂ incIfZeroL .O b) (.ap₁ .s b)) :=
  let A : Formula := .eq (.ap₂ incIfZeroL .O (.var 0)) (.ap₁ .s (.var 0))
  let hBase : Deriv (substF 0 .O A) :=
    eqTrans (.ax_R_base isZero add (fst₁ isZero) .O) isZero_zero
  let hStep : Deriv (.imp A (substF 0 (.ap₁ .s (.var 0)) A)) :=
    let h₁ := impLift A (.ax_R_step isZero add (fst₁ isZero) .O (.var 0))
    let h₂ := impLift A (eqCongL add _ (eqTrans (fst₁_eq isZero .O (.var 0)) isZero_zero))
    let h₃ := impCongR add (numeral 1) (impRefl A)
    let h₄ := impLift A (eqTrans (succ_add .O (.ap₁ .s (.var 0)))
      (eqCong₁ .s (zero_add (.ap₁ .s (.var 0)))))
    impEqTrans (impEqTrans (impEqTrans h₁ h₂) h₃) h₄
  by simpa [A] using
    Deriv.ruleInst 0 b (.ruleIndNat 0 hBase hStep)

/-- Internal equation `incIfZeroL(s(c), b) = O`. -/
def incIfZeroL_succ (c b : Term) : Deriv (.eq (.ap₂ incIfZeroL (.ap₁ .s c) b) .O) :=
  let a := freshVarT c
  have hac : occursT a c = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r c = c := substT_of_not_occursT hac r
  let A : Formula := .eq (.ap₂ incIfZeroL (.ap₁ .s c) (.var a)) .O
  let hBase : Deriv (substF a .O A) := by
    simpa [A, incIfZeroL, hsub] using
      eqTrans (.ax_R_base isZero add (fst₁ isZero) (.ap₁ .s c)) (isZero_succ c)
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    have hR : Deriv (.eq (.ap₂ incIfZeroL (.ap₁ .s c) (.ap₁ .s (.var a)))
        (.ap₂ add (.ap₂ (fst₁ isZero) (.ap₁ .s c) (.var a))
          (.ap₂ incIfZeroL (.ap₁ .s c) (.var a)))) :=
      .ax_R_step isZero add (fst₁ isZero) (.ap₁ .s c) (.var a)
    have h₁ := impLift A hR
    have h₂ := impLift A (eqCongL add (.ap₂ incIfZeroL (.ap₁ .s c) (.var a))
      (eqTrans (fst₁_eq isZero (.ap₁ .s c) (.var a)) (isZero_succ c)))
    have h₃ := impLift A (zero_add (.ap₂ incIfZeroL (.ap₁ .s c) (.var a)))
    simpa [A, hsub] using
      impEqTrans (impEqTrans (impEqTrans h₁ h₂) h₃) (impRefl A)
  by simpa [A, hsub] using
    Deriv.ruleInst a b (.ruleIndNat a hBase hStep)

/-- Standard-model evaluation of `incIfZeroL`. -/
@[simp] theorem eval₂_incIfZeroL (c b : ℕ) :
    eval₂ incIfZeroL c b = if c = 0 then b + 1 else 0 := by
  induction b with
  | zero =>
    cases c <;> simp only [incIfZeroL, eval₂, eval₁_isZero, Nat.succ_ne_zero, ↓reduceIte]
  | succ b ih =>
    cases c with
    | zero =>
      simp only [incIfZeroL, eval₂, eval₂_add, eval₂_fst₁, eval₁_isZero, ↓reduceIte]
      rw [show eval₂ (Fun₂.R isZero add (fst₁ isZero)) 0 b = eval₂ incIfZeroL 0 b from rfl, ih]
      simp only [↓reduceIte]
      omega
    | succ c =>
      simp only [incIfZeroL, eval₂, eval₂_add, eval₂_fst₁, eval₁_isZero, Nat.succ_ne_zero,
        ↓reduceIte]
      rw [show eval₂ (Fun₂.R isZero add (fst₁ isZero)) (c + 1) b =
        eval₂ incIfZeroL (c + 1) b from rfl, ih]
      simp only [Nat.succ_ne_zero, ↓reduceIte]

/-- Internal base equation `rsub(x, O) = O`. -/
def rsub_zero (x : Term) : Deriv (.eq (.ap₂ rsub x .O) .O) :=
  eqTrans (.ax_R_base .o incIfZeroL sub x) (.ax_o x)

/-- Internal step equation `rsub(x, s(y)) = incIfZeroL(sub(x, y), rsub(x, y))`. -/
def rsub_succ (x y : Term) :
    Deriv (.eq (.ap₂ rsub x (.ap₁ .s y)) (.ap₂ incIfZeroL (.ap₂ sub x y) (.ap₂ rsub x y))) :=
  .ax_R_step .o incIfZeroL sub x y

/-- Standard-model evaluation of `rsub`. -/
@[simp] theorem eval₂_rsub (x y : ℕ) : eval₂ rsub x y = y - x := by
  induction y with
  | zero => simp only [rsub, eval₂, eval₁]; omega
  | succ y ih =>
    simp only [rsub, eval₂, eval₂_incIfZeroL, eval₂_sub]
    rw [show eval₂ (Fun₂.R Fun₁.o incIfZeroL sub) x y = eval₂ rsub x y from rfl, ih]
    split <;> omega

/-- Internal complementarity: `sub(x, y) ≠ O ⊃ rsub(x, y) = O`. -/
def rsub_eq_zero_of_sub_ne_zero (x y : Term) :
    Deriv (.imp (.neg (.eq (.ap₂ sub x y) .O)) (.eq (.ap₂ rsub x y) .O)) :=
  let a := freshVarT x
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  let A : Formula := .imp (.neg (.eq (.ap₂ sub x (.var a)) .O)) (.eq (.ap₂ rsub x (.var a)) .O)
  let h0 : Deriv (substF a .O A) := by
    simpa [A, hsub] using
      impLift (.neg (.eq (.ap₂ sub x .O) .O)) (rsub_zero x)
  let hS : Deriv (substF a (.ap₁ .s (.var a)) A) := by
    let P := Formula.neg (.eq (.ap₂ sub x (.ap₁ .s (.var a))) .O)
    let Q := Formula.eq (.ap₂ sub x (.var a)) .O
    -- Case `sub(x, a) = O`: contradicts `P` since `sub(x, s a) = pred(O) = O`.
    have hCase0 : Deriv (.imp P (.imp Q (.eq (.ap₂ rsub x (.ap₁ .s (.var a))) .O))) := by
      have hSub0 : Deriv (.imp Q (.eq (.ap₂ sub x (.ap₁ .s (.var a))) .O)) :=
        impEqTrans (impEqTrans (impLift Q (sub_succ x (.var a)))
          (impCong₁ pred (impRefl Q))) (impLift Q pred_zero)
      have hEF : Deriv (.imp P (.imp (.eq (.ap₂ sub x (.ap₁ .s (.var a))) .O)
          (.eq (.ap₂ rsub x (.ap₁ .s (.var a))) .O))) :=
        axExFalsoNeg (.eq (.ap₂ sub x (.ap₁ .s (.var a))) .O) _
      exact impCompUnder hEF (impLift P hSub0)
    -- Case `sub(x, a) ≠ O`: then `sub(x, a) = s(pred(sub(x, a)))`, so `rsub(x, s a) = O`.
    have hCaseS : Deriv (.imp P (.imp (.neg Q) (.eq (.ap₂ rsub x (.ap₁ .s (.var a))) .O))) := by
      have hPred : Deriv (.imp (.neg Q) (.eq (.ap₂ sub x (.var a))
          (.ap₁ .s (.ap₁ pred (.ap₂ sub x (.var a)))))) :=
        impEqSymm (succ_pred_of_ne_zero (.ap₂ sub x (.var a)))
      have hR : Deriv (.imp (.neg Q) (.eq (.ap₂ rsub x (.ap₁ .s (.var a))) .O)) :=
        impEqTrans (impEqTrans (impLift (.neg Q) (rsub_succ x (.var a)))
          (impCongL incIfZeroL (.ap₂ rsub x (.var a)) hPred))
          (impLift (.neg Q) (incIfZeroL_succ _ _))
      exact impLift P hR
    simpa [A, P, hsub] using impCasesUnder hCase0 hCaseS
  by simpa [A, hsub] using
    Deriv.ruleInst a y (ruleCasesNat a h0 hS)

/-- Key symmetric identity: `⊢ add(x, rsub(x, y)) = add(y, sub(x, y))`. -/
def add_rsub_eq_add_sub (x y : Term) :
    Deriv (.eq (.ap₂ add x (.ap₂ rsub x y)) (.ap₂ add y (.ap₂ sub x y))) :=
  let a := freshVarT x
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  let A : Formula :=
    .eq (.ap₂ add x (.ap₂ rsub x (.var a))) (.ap₂ add (.var a) (.ap₂ sub x (.var a)))
  let hBase : Deriv (substF a .O A) := by
    have hL := eqTrans (eqCongR add x (rsub_zero x)) (add_zero x)
    have hR := eqTrans (zero_add (.ap₂ sub x .O)) (sub_zero x)
    simpa [A, hsub] using eqTrans hL (eqSymm hR)
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    let Q := Formula.eq (.ap₂ sub x (.var a)) .O
    let G := Formula.eq (.ap₂ add x (.ap₂ rsub x (.ap₁ .s (.var a))))
      (.ap₂ add (.ap₁ .s (.var a)) (.ap₂ sub x (.ap₁ .s (.var a))))
    -- Case `sub(x, a) = O`:
    have hPos : Deriv (.imp A (.imp Q G)) := by
      have hSubS : Deriv (.imp Q (.eq (.ap₂ sub x (.ap₁ .s (.var a))) .O)) :=
        impEqTrans (impEqTrans (impLift Q (sub_succ x (.var a))) (impCong₁ pred (impRefl Q)))
          (impLift Q pred_zero)
      have hRsubS : Deriv (.imp Q (.eq (.ap₂ rsub x (.ap₁ .s (.var a)))
          (.ap₁ .s (.ap₂ rsub x (.var a))))) :=
        impEqTrans (impEqTrans (impLift Q (rsub_succ x (.var a)))
          (impCongL incIfZeroL (.ap₂ rsub x (.var a)) (impRefl Q)))
          (impLift Q (incIfZeroL_zero _))
      have hL1 : Deriv (.imp A (.imp Q (.eq (.ap₂ add x (.ap₂ rsub x (.ap₁ .s (.var a))))
          (.ap₁ .s (.ap₂ add x (.ap₂ rsub x (.var a))))))) :=
        impLift A (impEqTrans (impCongR add x hRsubS)
          (impLift Q (add_succ x (.ap₂ rsub x (.var a)))))
      have hL2 : Deriv (.imp A (.imp Q (.eq (.ap₁ .s (.ap₂ add x (.ap₂ rsub x (.var a))))
          (.ap₁ .s (.ap₂ add (.var a) (.ap₂ sub x (.var a))))))) :=
        impSwap (impLift Q (impCong₁ .s (impRefl A)))
      have hL3 : Deriv (.imp A (.imp Q (.eq (.ap₁ .s (.ap₂ add (.var a) (.ap₂ sub x (.var a))))
          (.ap₁ .s (.var a))))) :=
        impLift A (impCong₁ .s (impEqTrans (impCongR add (.var a) (impRefl Q))
          (impLift Q (add_zero (.var a)))))
      have hR1 : Deriv (.imp A (.imp Q (.eq (.ap₁ .s (.var a))
          (.ap₂ add (.ap₁ .s (.var a)) (.ap₂ sub x (.ap₁ .s (.var a))))))) :=
        impLift A (impEqTrans (impLift Q (eqSymm (add_zero (.ap₁ .s (.var a)))))
          (impCongR add (.ap₁ .s (.var a)) (impEqSymm hSubS)))
      exact imp2EqTrans (imp2EqTrans (imp2EqTrans hL1 hL2) hL3) hR1
    -- Case `sub(x, a) ≠ O`:
    have hNeg : Deriv (.imp A (.imp (.neg Q) G)) := by
      have hPred : Deriv (.imp (.neg Q) (.eq (.ap₂ sub x (.var a))
          (.ap₁ .s (.ap₁ pred (.ap₂ sub x (.var a)))))) :=
        impEqSymm (succ_pred_of_ne_zero (.ap₂ sub x (.var a)))
      have hRsub0 : Deriv (.imp (.neg Q) (.eq (.ap₂ rsub x (.var a)) .O)) :=
        rsub_eq_zero_of_sub_ne_zero x (.var a)
      have hRsubS0 : Deriv (.imp (.neg Q) (.eq (.ap₂ rsub x (.ap₁ .s (.var a))) .O)) :=
        impEqTrans (impEqTrans (impLift (.neg Q) (rsub_succ x (.var a)))
          (impCongL incIfZeroL (.ap₂ rsub x (.var a)) hPred))
          (impLift (.neg Q) (incIfZeroL_succ _ _))
      have hL1 : Deriv (.imp A (.imp (.neg Q)
          (.eq (.ap₂ add x (.ap₂ rsub x (.ap₁ .s (.var a)))) x))) :=
        impLift A (impEqTrans (impCongR add x hRsubS0) (impLift (.neg Q) (add_zero x)))
      have hL2 : Deriv (.imp A (.imp (.neg Q)
          (.eq x (.ap₂ add x (.ap₂ rsub x (.var a)))))) :=
        impLift A (impEqTrans (impLift (.neg Q) (eqSymm (add_zero x)))
          (impCongR add x (impEqSymm hRsub0)))
      have hL3 : Deriv (.imp A (.imp (.neg Q)
          (.eq (.ap₂ add x (.ap₂ rsub x (.var a))) (.ap₂ add (.var a) (.ap₂ sub x (.var a)))))) :=
        impSwap (impLift (.neg Q) (impRefl A))
      have hL4 : Deriv (.imp A (.imp (.neg Q)
          (.eq (.ap₂ add (.var a) (.ap₂ sub x (.var a)))
            (.ap₂ add (.ap₁ .s (.var a)) (.ap₁ pred (.ap₂ sub x (.var a))))))) :=
        impLift A (impEqTrans (impCongR add (.var a) hPred)
          (impLift (.neg Q) (eqTrans (add_succ (.var a) _) (eqSymm (succ_add (.var a) _)))))
      have hL5 : Deriv (.imp A (.imp (.neg Q)
          (.eq (.ap₂ add (.ap₁ .s (.var a)) (.ap₁ pred (.ap₂ sub x (.var a))))
            (.ap₂ add (.ap₁ .s (.var a)) (.ap₂ sub x (.ap₁ .s (.var a))))))) :=
        impLift A (impLift (.neg Q) (eqCongR add (.ap₁ .s (.var a))
          (eqSymm (sub_succ x (.var a)))))
      exact imp2EqTrans (imp2EqTrans (imp2EqTrans (imp2EqTrans hL1 hL2) hL3) hL4) hL5
    simpa [A, G, hsub] using impCasesUnder hPos hNeg
  by simpa [A, hsub] using
    Deriv.ruleInst a y (.ruleIndNat a hBase hStep)

/-- Internal identity `rsub(x, y) = sub(y, x)`. -/
def rsub_eq_sub (x y : Term) : Deriv (.eq (.ap₂ rsub x y) (.ap₂ sub y x)) :=
  let Q := Formula.eq (.ap₂ sub x y) .O
  -- Case `sub(x, y) = O`: `x + rsub(x, y) = y`, so `rsub(x, y) = y - x`.
  have hPos : Deriv (.imp Q (.eq (.ap₂ rsub x y) (.ap₂ sub y x))) :=
    let h1 : Deriv (.imp Q (.eq (.ap₂ add x (.ap₂ rsub x y)) y)) :=
      impEqTrans (impLift Q (add_rsub_eq_add_sub x y))
        (impEqTrans (impCongR add y (impRefl Q)) (impLift Q (add_zero y)))
    impEqTrans (impLift Q (eqSymm (sub_add_cancel_left x (.ap₂ rsub x y))))
      (impCongL sub x h1)
  -- Case `sub(x, y) ≠ O`: `rsub(x, y) = O` and `x = y + sub(x, y)`, so `sub(y, x) = O`.
  have hNeg : Deriv (.imp (.neg Q) (.eq (.ap₂ rsub x y) (.ap₂ sub y x))) :=
    let hR0 := rsub_eq_zero_of_sub_ne_zero x y
    let hxEq : Deriv (.imp (.neg Q) (.eq x (.ap₂ add y (.ap₂ sub x y)))) :=
      impEqTrans (impEqTrans (impLift (.neg Q) (eqSymm (add_zero x)))
        (impCongR add x (impEqSymm hR0))) (impLift (.neg Q) (add_rsub_eq_add_sub x y))
    let hSub0 : Deriv (.imp (.neg Q) (.eq (.ap₂ sub y x) .O)) :=
      impEqTrans (impCongR sub y hxEq) (impLift (.neg Q) (sub_add_right_zero y (.ap₂ sub x y)))
    impEqTrans hR0 (impEqSymm hSub0)
  impCases hPos hNeg

/-- Internal law: `⊢ sub(x, y) = O ⊃ add(x, sub(y, x)) = y`. -/
def add_sub_of_sub_eq_zero (x y : Term) :
    Deriv (.imp (.eq (.ap₂ sub x y) .O) (.eq (.ap₂ add x (.ap₂ sub y x)) y)) :=
  let Q := Formula.eq (.ap₂ sub x y) .O
  impEqTrans (impLift Q (eqCongR add x (eqSymm (rsub_eq_sub x y))))
    (impEqTrans (impLift Q (add_rsub_eq_add_sub x y))
      (impEqTrans (impCongR add y (impRefl Q)) (impLift Q (add_zero y))))

/-- Symmetric distance `dist(x, y) = (x - y) + (y - x)` term-level antisymmetry. -/
def eq_of_sub_eq_zero_and_sub_eq_zero (x y : Term) :
    Deriv (.imp (.eq (.ap₂ sub x y) .O) (.imp (.eq (.ap₂ sub y x) .O) (.eq x y))) :=
  let P := Formula.eq (.ap₂ sub x y) .O
  let Q := Formula.eq (.ap₂ sub y x) .O
  let h1 := add_sub_of_sub_eq_zero x y
  let h2 : Deriv (.imp Q (.eq (.ap₂ add x (.ap₂ sub y x)) x)) :=
    impEqTrans (impCongR add x (impRefl Q)) (impLift Q (add_zero x))
  imp2EqTrans (impLift P (impEqSymm h2)) (impSwap (impLift Q h1))

/-- Internal law: `add(a, b) = O ⊃ a = O`. -/
def left_eq_zero_of_add_eq_zero (a b : Term) :
    Deriv (.imp (.eq (.ap₂ add a b) .O) (.eq a .O)) :=
  let k := freshVarT b
  have hkb : occursT k b = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT k r b = b := substT_of_not_occursT hkb r
  let A : Formula := .imp (.eq (.ap₂ add (.var k) b) .O) (.eq (.var k) .O)
  let h0 : Deriv (substF k .O A) := by
    simpa [A, hsub] using
      impLift (.eq (.ap₂ add .O b) .O) (eqRefl .O)
  let hS : Deriv (substF k (.ap₁ .s (.var k)) A) := by
    have hNe : Deriv (.neg (.eq (.ap₂ add (.ap₁ .s (.var k)) b) .O)) :=
      .mp (impContrapos (impEqTrans (impLift (.eq (.ap₂ add (.ap₁ .s (.var k)) b) .O)
        (eqSymm (succ_add (.var k) b))) (impRefl _))) (succ_ne_zero (.ap₂ add (.var k) b))
    simpa [A, hsub] using
      .mp (axExFalsoNeg (.eq (.ap₂ add (.ap₁ .s (.var k)) b) .O)
        (.eq (.ap₁ .s (.var k)) .O)) hNe
  by simpa [A, hsub] using
    Deriv.ruleInst k a (ruleCasesNat k h0 hS)

/-- Internal law: `add(a, b) = O ⊃ b = O`. -/
def right_eq_zero_of_add_eq_zero (a b : Term) :
    Deriv (.imp (.eq (.ap₂ add a b) .O) (.eq b .O)) :=
  impComp (left_eq_zero_of_add_eq_zero b a)
    (impEqTrans (impLift (.eq (.ap₂ add a b) .O) (add_comm b a)) (impRefl _))

/-- Internal law: `add(sub(x, y), sub(y, x)) = O ⊃ x = y`. -/
def eq_of_distTerm_eq_zero (x y : Term) :
    Deriv (.imp (.eq (.ap₂ add (.ap₂ sub x y) (.ap₂ sub y x)) .O) (.eq x y)) :=
  let P := Formula.eq (.ap₂ add (.ap₂ sub x y) (.ap₂ sub y x)) .O
  impMp (impMp (impLift P (eq_of_sub_eq_zero_and_sub_eq_zero x y))
    (left_eq_zero_of_add_eq_zero (.ap₂ sub x y) (.ap₂ sub y x)))
    (right_eq_zero_of_add_eq_zero (.ap₂ sub x y) (.ap₂ sub y x))

/-- Internal transitivity of `≤`: `sub(a, b) = O ⊃ sub(b, c) = O ⊃ sub(a, c) = O`. -/
def sub_eq_zero_trans (a b c : Term) :
    Deriv (.imp (.eq (.ap₂ sub a b) .O) (.imp (.eq (.ap₂ sub b c) .O) (.eq (.ap₂ sub a c) .O))) :=
  let P := Formula.eq (.ap₂ sub a b) .O
  let Q := Formula.eq (.ap₂ sub b c) .O
  let h1 : Deriv (.imp P (.eq (.ap₂ add a (.ap₂ sub b a)) b)) := add_sub_of_sub_eq_zero a b
  let h2 : Deriv (.imp Q (.eq (.ap₂ add b (.ap₂ sub c b)) c)) := add_sub_of_sub_eq_zero b c
  let d := Term.ap₂ add (.ap₂ sub b a) (.ap₂ sub c b)
  let e₁ : Deriv (.imp P (.imp Q (.eq (.ap₂ add a d)
      (.ap₂ add (.ap₂ add a (.ap₂ sub b a)) (.ap₂ sub c b))))) :=
    imp2Lift P Q (eqSymm (add_assoc a (.ap₂ sub b a) (.ap₂ sub c b)))
  let e₂ : Deriv (.imp P (.imp Q (.eq (.ap₂ add (.ap₂ add a (.ap₂ sub b a)) (.ap₂ sub c b))
      (.ap₂ add b (.ap₂ sub c b))))) :=
    impSwap (impLift Q (impCongL add (.ap₂ sub c b) h1))
  let e₃ : Deriv (.imp P (.imp Q (.eq (.ap₂ add b (.ap₂ sub c b)) c))) := impLift P h2
  let s1 : Deriv (.imp P (.imp Q (.eq (.ap₂ add a d) c))) := imp2EqTrans (imp2EqTrans e₁ e₂) e₃
  let hCong : Deriv (.imp P (.imp Q (.eq (.ap₂ sub a c) (.ap₂ sub a (.ap₂ add a d))))) :=
    imp2CongR sub a (imp2EqSymm s1)
  imp2EqTrans hCong (imp2Lift P Q (sub_add_right_zero a d))

/-- Internal monotonicity: `sub(s(a), b) = O ⊃ sub(a, b) = O`. -/
def sub_eq_zero_of_succ_sub_eq_zero (a b : Term) :
    Deriv (.imp (.eq (.ap₂ sub (.ap₁ .s a) b) .O) (.eq (.ap₂ sub a b) .O)) :=
  let h : Deriv (.eq (.ap₂ sub a (.ap₁ .s a)) .O) :=
    eqTrans (eqCongR sub a (eqSymm (eqTrans (add_succ a .O) (eqCong₁ .s (add_zero a)))))
      (sub_add_right_zero a (numeral 1))
  .mp (sub_eq_zero_trans a (.ap₁ .s a) b) h

/-- Internal equation `addPos(a, b) = add(isPos(a), b)`. -/
def addPos_eq (a b : Term) : Deriv (.eq (.ap₂ addPos a b) (.ap₂ add (.ap₁ isPos a) b)) :=
  let k := freshVarT a
  have hka : occursT k a = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT k r a = a := substT_of_not_occursT hka r
  let A : Formula := .eq (.ap₂ addPos a (.var k)) (.ap₂ add (.ap₁ isPos a) (.var k))
  let hBase : Deriv (substF k .O A) := by
    simpa [A, addPos, hsub] using
      eqTrans (.ax_R_base isPos (snd₁ .s) .v a) (eqSymm (add_zero (.ap₁ isPos a)))
  let hStep : Deriv (.imp A (substF k (.ap₁ .s (.var k)) A)) := by
    have hR : Deriv (.eq (.ap₂ addPos a (.ap₁ .s (.var k)))
        (.ap₁ .s (.ap₂ addPos a (.var k)))) :=
      eqTrans (.ax_R_step isPos (snd₁ .s) .v a (.var k)) (snd₁_eq .s (.ap₂ .v a (.var k)) _)
    have h₁ := impLift A hR
    have h₂ := impCong₁ .s (impRefl A)
    have h₃ := impLift A (eqSymm (add_succ (.ap₁ isPos a) (.var k)))
    simpa [A, hsub] using impEqTrans (impEqTrans h₁ h₂) h₃
  by simpa [A, hsub] using
    Deriv.ruleInst k b (.ruleIndNat k hBase hStep)

/-- Standard-model evaluation of `addPos`. -/
@[simp] theorem eval₂_addPos (a b : ℕ) : eval₂ addPos a b = (if a = 0 then 0 else 1) + b := by
  induction b with
  | zero => simp only [addPos, eval₂, eval₁_isPos]; omega
  | succ b ih =>
    simp only [addPos, eval₂, eval₂_snd₁, eval₁]
    rw [show eval₂ (Fun₂.R isPos (snd₁ Fun₁.s) Fun₂.v) a b = eval₂ addPos a b from rfl, ih]
    omega

end Papers.arxiv_2606_01898
