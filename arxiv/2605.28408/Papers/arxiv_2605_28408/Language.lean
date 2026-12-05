module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Kovalyov, "A natural
   axiomatization of Büchi Arithmetic", arXiv:2605.28408, https://arxiv.org/abs/2605.28408v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Arithmetic.EndExtension
public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof
public import PaperLib.ModelTheory.Buchi.Language
public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.Order
public import TauCeti.ModelTheory.Semantics

import Mathlib.Tactic.FinCases

/-!
# Language, $\Delta_0/\Pi_1$ Hierarchy, and Axiomatization $\mathsf{T}_k$ of Büchi Arithmetic

This module formalizes the ordered Büchi language $\mathcal{L}_{\mathsf{BA}} = (0, S, +, V_k, \le)$
from Kovalyov's paper (`arXiv:2605.28408`), the bounded ($\Delta_0$) and universal ($\Pi_1$)
syntactic classes, the definable formulas $P_k(d)$, $x \equiv_k y$, $(x)_d = a$, $x|_d = y$, and
$g_n(\vec{x}) = d$, and the axiomatizations $\mathsf{T}_{k,\mathrm{base}}$, $\mathsf{T}_k$ (with
$\Delta_0$-comprehension), and $\mathsf{T}_{k,\mathrm{ind}}$ (with $\Delta_0$-induction on $P_k$).

## Main declarations

- `L_BA`, `instIsOrderedLBA`, `buchiToLBALHom`, `termZero`, `termSucc`, `termOne`, `termAdd`,
  `termVp`, `numeral`, `termMulNat`, `liftTerm`.
- `mZero`, `mSucc`, `mOne`, `mAdd`, `mVp`, `mLe`, `mLt`, `mNumeral`, `mMulNat`, `natStructure`,
  `buchiToLBALHom_isExpansionOn_nat`, `orderedStructure_nat`.
- `bdAllLt'`, `bdExLt'`, `IsDelta0`, `IsPi1`, `pkFormula`, `mPk`, `modK`, `mModK`, `digitEq`,
  `mDigitEq`, `restrictEq`, `mRestrictEq`, `gGraph`, `mGGraph`, `sumMulK`, `mSumMulK`.
- `addAssocAx`, ..., `v5Ax`, `compAx`, `indAx`, `CompSchema`, `IndSchema`, `T_k_base`, `T_k`,
  `T_k_ind`, `BA_k`, `BA_k_isComplete`, `T_k_subset_Pi1`.

## Source correspondence

- `paper__1_.tex`: Section 1 (Definition of $\mathsf{T}_k$,
  $\Delta_0/\Pi_1$, $P_k$, $\equiv_k$, $(x)_d = a$), Section 2 ($\mathcal{L}_{\mathsf{BA}}$,
  $\mathsf{BA}_k$), and Section 3 ($x|_d = y$, $g_n(\vec{x}) = d$, and $\mathsf{T}_{k,\mathrm{ind}}$
  from the remark on induction).

## Formalization Notes

None in the syntactic definitions and axioms formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

/-! ### 1. Ordered Büchi Language `L_BA`, Terms, and Semantic Operations -/

/-- The ordered language of Büchi arithmetic `(0, S, +, V_k, ≤)`. -/
def L_BA : Language := Language.buchi.sum Language.order

/-- Definitional unfolding of `L_BA`. -/
theorem L_BA_def : L_BA = Language.buchi.sum Language.order := rfl

/-- `L_BA` is an ordered language via the right summand `Language.order`. -/
instance instIsOrderedLBA : L_BA.IsOrdered :=
  inferInstanceAs (Language.IsOrdered (Language.buchi.sum Language.order))

/-- Canonical language embedding from `Language.buchi` into `L_BA`. -/
def buchiToLBALHom : Language.buchi →ᴸ L_BA := Language.LHom.sumInl

/-- Definitional unfolding of `buchiToLBALHom`. -/
theorem buchiToLBALHom_def : buchiToLBALHom = Language.LHom.sumInl := rfl

/-- `buchiToLBALHom` is injective on symbols. -/
theorem buchiToLBALHom_injective : buchiToLBALHom.Injective := Language.LHom.sumInl_injective

section Terms

variable {α β : Type*}

/-- Constant symbol `0` in `L_BA.Term α`. -/
def termZero : L_BA.Term α :=
  Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.zeroFunc) ![]

theorem termZero_def : (termZero : L_BA.Term α) =
    Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.zeroFunc) ![] := rfl

/-- Unary successor symbol `S(t)` in `L_BA.Term α`. -/
def termSucc (t : L_BA.Term α) : L_BA.Term α :=
  Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.succFunc) ![t]

theorem termSucc_def (t : L_BA.Term α) :
    termSucc t = Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.succFunc) ![t] := rfl

/-- Constant term `\underline{1} = S(0)` in `L_BA.Term α`. -/
def termOne : L_BA.Term α := termSucc termZero

theorem termOne_def : (termOne : L_BA.Term α) = termSucc termZero := rfl

/-- Binary addition `t₁ + t₂` in `L_BA.Term α`. -/
def termAdd (t₁ t₂ : L_BA.Term α) : L_BA.Term α :=
  Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.addFunc) ![t₁, t₂]

theorem termAdd_def (t₁ t₂ : L_BA.Term α) :
    termAdd t₁ t₂ = Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.addFunc) ![t₁, t₂] := rfl

/-- Unary power-valuation term `V_k(t)` in `L_BA.Term α`. -/
def termVp (t : L_BA.Term α) : L_BA.Term α :=
  Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.vpFunc) ![t]

theorem termVp_def (t : L_BA.Term α) :
    termVp t = Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.vpFunc) ![t] := rfl

/-- Numeral term `\underline{n} = S^n(0)` in `L_BA.Term α`. -/
def numeral : ℕ → L_BA.Term α
  | 0 => termZero
  | n + 1 => termSucc (numeral n)

@[simp, grind =] theorem numeral_zero : (numeral 0 : L_BA.Term α) = termZero := rfl
@[simp, grind =] theorem numeral_succ (n : ℕ) :
    (numeral (n + 1) : L_BA.Term α) = termSucc (numeral n) := rfl
theorem numeral_one : (numeral 1 : L_BA.Term α) = termOne := rfl

/-- Iterated addition `n * t = t + (t + ... + (t + 0))` in `L_BA.Term α`. -/
def termMulNat : ℕ → L_BA.Term α → L_BA.Term α
  | 0, _ => termZero
  | n + 1, t => termAdd t (termMulNat n t)

@[simp, grind =] theorem termMulNat_zero (t : L_BA.Term α) : termMulNat 0 t = termZero := rfl
@[simp, grind =] theorem termMulNat_succ (n : ℕ) (t : L_BA.Term α) :
    termMulNat (n + 1) t = termAdd t (termMulNat n t) := rfl

/-- Shifts a term in `α ⊕ Fin n` into `α ⊕ Fin (n + 1)` by `Fin.castSucc`. -/
def liftTerm {n : ℕ} (t : L_BA.Term (α ⊕ Fin n)) : L_BA.Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

theorem liftTerm_def {n : ℕ} (t : L_BA.Term (α ⊕ Fin n)) :
    liftTerm t = t.relabel (Sum.map id Fin.castSucc) := rfl

@[simp, grind =] theorem relabel_termZero (g : α → β) :
    (termZero : L_BA.Term α).relabel g = termZero := by
  rw [termZero_def, Term.relabel.eq_def]
  exact congrArg (Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.zeroFunc))
    (Subsingleton.elim _ _)

@[simp, grind =] theorem relabel_termSucc (g : α → β) (t : L_BA.Term α) :
    (termSucc t).relabel g = termSucc (t.relabel g) := by
  rw [termSucc_def, termSucc_def, Term.relabel.eq_def]
  exact congrArg (Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.succFunc))
    (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem relabel_termOne (g : α → β) :
    (termOne : L_BA.Term α).relabel g = termOne := by
  rw [termOne_def, relabel_termSucc, relabel_termZero]; rfl

@[simp, grind =] theorem relabel_termAdd (g : α → β) (t₁ t₂ : L_BA.Term α) :
    (termAdd t₁ t₂).relabel g = termAdd (t₁.relabel g) (t₂.relabel g) := by
  rw [termAdd_def, termAdd_def, Term.relabel.eq_def]
  exact congrArg (Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.addFunc))
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =] theorem relabel_termVp (g : α → β) (t : L_BA.Term α) :
    (termVp t).relabel g = termVp (t.relabel g) := by
  rw [termVp_def, termVp_def, Term.relabel.eq_def]
  exact congrArg (Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.vpFunc))
    (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem relabel_numeral (g : α → β) (n : ℕ) :
    (numeral n : L_BA.Term α).relabel g = numeral n := by
  induction n with | zero => simp | succ _ ih => simp [ih]

@[simp, grind =] theorem relabel_termMulNat (g : α → β) (n : ℕ) (t : L_BA.Term α) :
    (termMulNat n t).relabel g = termMulNat n (t.relabel g) := by
  induction n with | zero => simp | succ _ ih => simp [ih]

@[simp, grind =] theorem subst_termZero (σ : α → L_BA.Term β) :
    (termZero : L_BA.Term α).subst σ = termZero := by
  rw [termZero_def, Term.subst.eq_def]
  exact congrArg (Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.zeroFunc))
    (Subsingleton.elim _ _)

@[simp, grind =] theorem subst_termSucc (σ : α → L_BA.Term β) (t : L_BA.Term α) :
    (termSucc t).subst σ = termSucc (t.subst σ) := by
  rw [termSucc_def, termSucc_def, Term.subst.eq_def]
  exact congrArg (Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.succFunc))
    (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem subst_termOne (σ : α → L_BA.Term β) :
    (termOne : L_BA.Term α).subst σ = termOne := by
  rw [termOne_def, subst_termSucc, subst_termZero]; rfl

@[simp, grind =] theorem subst_termAdd (σ : α → L_BA.Term β) (t₁ t₂ : L_BA.Term α) :
    (termAdd t₁ t₂).subst σ = termAdd (t₁.subst σ) (t₂.subst σ) := by
  rw [termAdd_def, termAdd_def, Term.subst.eq_def]
  exact congrArg (Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.addFunc))
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =] theorem subst_termVp (σ : α → L_BA.Term β) (t : L_BA.Term α) :
    (termVp t).subst σ = termVp (t.subst σ) := by
  rw [termVp_def, termVp_def, Term.subst.eq_def]
  exact congrArg (Term.func (L := L_BA) (Sum.inl FirstOrder.Buchi.vpFunc))
    (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem subst_numeral (σ : α → L_BA.Term β) (n : ℕ) :
    (numeral n : L_BA.Term α).subst σ = numeral n := by
  induction n with | zero => simp | succ _ ih => simp [ih]

@[simp, grind =] theorem subst_termMulNat (σ : α → L_BA.Term β) (n : ℕ) (t : L_BA.Term α) :
    (termMulNat n t).subst σ = termMulNat n (t.subst σ) := by
  induction n with | zero => simp | succ _ ih => simp [ih]

end Terms

section SemanticOps

variable (M : Type*)

section StructureOps

variable [L_BA.Structure M]

/-- Interpretation of `0` in an `L_BA`-structure `M`. -/
def mZero : M := funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.zeroFunc) ![]
theorem mZero_def :
    mZero M = funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.zeroFunc) ![] := rfl

/-- Interpretation of `S` in an `L_BA`-structure `M`. -/
def mSucc (x : M) : M := funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.succFunc) ![x]
theorem mSucc_def (x : M) :
    mSucc M x = funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.succFunc) ![x] := rfl

/-- Interpretation of `\underline{1} = S(0)` in an `L_BA`-structure `M`. -/
def mOne : M := mSucc M (mZero M)
theorem mOne_def : mOne M = mSucc M (mZero M) := rfl

/-- Interpretation of `+` in an `L_BA`-structure `M`. -/
def mAdd (x y : M) : M := funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.addFunc) ![x, y]
theorem mAdd_def (x y : M) :
    mAdd M x y = funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.addFunc) ![x, y] := rfl

/-- Interpretation of `V_k` in an `L_BA`-structure `M`. -/
def mVp (x : M) : M := funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.vpFunc) ![x]
theorem mVp_def (x : M) :
    mVp M x = funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.vpFunc) ![x] := rfl

/-- Interpretation of `≤` in an `L_BA`-structure `M`. -/
def mLe (x y : M) : Prop := RelMap (L := L_BA) (leSymb : L_BA.Relations 2) ![x, y]
theorem mLe_def (x y : M) :
    mLe M x y = RelMap (L := L_BA) (leSymb : L_BA.Relations 2) ![x, y] := rfl

/-- Strict order `x < y` (`x ≤ y ∧ ¬ y ≤ x`) in an `L_BA`-structure `M`. -/
def mLt (x y : M) : Prop := mLe M x y ∧ ¬ mLe M y x
theorem mLt_def (x y : M) : mLt M x y = (mLe M x y ∧ ¬ mLe M y x) := rfl

/-- Interpretation of the numeral `\underline{n}` in an `L_BA`-structure `M`. -/
def mNumeral : ℕ → M
  | 0 => mZero M
  | n + 1 => mSucc M (mNumeral n)

@[simp, grind =] theorem mNumeral_zero : mNumeral M 0 = mZero M := rfl
@[simp, grind =] theorem mNumeral_succ (n : ℕ) :
    mNumeral M (n + 1) = mSucc M (mNumeral M n) := rfl
theorem mNumeral_one : mNumeral M 1 = mOne M := rfl

/-- Interpretation of `n * x` in an `L_BA`-structure `M`. -/
def mMulNat : ℕ → M → M
  | 0, _ => mZero M
  | n + 1, x => mAdd M x (mMulNat n x)

@[simp, grind =] theorem mMulNat_zero (x : M) : mMulNat M 0 x = mZero M := rfl
@[simp, grind =] theorem mMulNat_succ (n : ℕ) (x : M) :
    mMulNat M (n + 1) x = mAdd M x (mMulNat M n x) := rfl

variable {M}

@[simp, grind =] theorem funMap_lba_zero (xs : Fin 0 → M) :
    funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.zeroFunc) xs = mZero M :=
  congrArg (funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.zeroFunc)) (Subsingleton.elim xs ![])

@[simp, grind =] theorem funMap_lba_succ (xs : Fin 1 → M) :
    funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.succFunc) xs = mSucc M (xs 0) :=
  congrArg (funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.succFunc))
    (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem funMap_lba_add (xs : Fin 2 → M) :
    funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.addFunc) xs = mAdd M (xs 0) (xs 1) :=
  congrArg (funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.addFunc))
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =] theorem funMap_lba_vp (xs : Fin 1 → M) :
    funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.vpFunc) xs = mVp M (xs 0) :=
  congrArg (funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.vpFunc))
    (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem realize_termZero {α : Type*} (v : α → M) :
    (termZero : L_BA.Term α).realize v = mZero M :=
  funMap_lba_zero _

@[simp, grind =] theorem realize_termSucc {α : Type*} (v : α → M) (t : L_BA.Term α) :
    (termSucc t).realize v = mSucc M (t.realize v) := by
  rw [termSucc_def, Term.realize.eq_def]
  exact funMap_lba_succ _

@[simp, grind =] theorem realize_termOne {α : Type*} (v : α → M) :
    (termOne : L_BA.Term α).realize v = mOne M := by
  rw [termOne_def, realize_termSucc, realize_termZero, mOne_def]

@[simp, grind =] theorem realize_termAdd {α : Type*} (v : α → M) (t₁ t₂ : L_BA.Term α) :
    (termAdd t₁ t₂).realize v = mAdd M (t₁.realize v) (t₂.realize v) := by
  rw [termAdd_def, Term.realize.eq_def]
  exact funMap_lba_add _

@[simp, grind =] theorem realize_termVp {α : Type*} (v : α → M) (t : L_BA.Term α) :
    (termVp t).realize v = mVp M (t.realize v) := by
  rw [termVp_def, Term.realize.eq_def]
  exact funMap_lba_vp _

@[simp, grind =] theorem realize_numeral {α : Type*} (v : α → M) (n : ℕ) :
    (numeral n : L_BA.Term α).realize v = mNumeral M n := by
  induction n with | zero => simp | succ _ ih => simp [ih]

@[simp, grind =] theorem realize_termMulNat {α : Type*} (v : α → M) (n : ℕ) (t : L_BA.Term α) :
    (termMulNat n t).realize v = mMulNat M n (t.realize v) := by
  induction n with | zero => simp | succ _ ih => simp [ih]

@[simp, grind =] theorem realize_liftTerm {α : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) (x : M) (t : L_BA.Term (α ⊕ Fin n)) :
    (liftTerm t).realize (Sum.elim v (Fin.snoc xs x)) = t.realize (Sum.elim v xs) := by
  rw [liftTerm_def, Term.realize_relabel]
  congr 1; ext (a | i) <;> simp

@[simp, grind =] theorem realize_term_le_mLe {α : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) (t₁ t₂ : L_BA.Term (α ⊕ Fin n)) :
    (t₁.le t₂).Realize v xs ↔ mLe M (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [Term.le, realize_rel₂, mLe_def]

@[simp, grind =] theorem realize_term_lt_mLt {α : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) (t₁ t₂ : L_BA.Term (α ⊕ Fin n)) :
    (t₁.lt t₂).Realize v xs ↔ mLt M (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [Term.lt, realize_inf, realize_not, realize_term_le_mLe, realize_term_le_mLe, mLt_def]

end StructureOps

end SemanticOps

section StandardNatStructure

/-- Standard base-`k` `L_BA`-structure `(ℕ, 0, S, +, Nat.powVal k, ≤)` on `ℕ`. -/
@[instance_reducible]
def natStructure (k : ℕ) : L_BA.Structure ℕ where
  funMap {n} f xs :=
    match f with
    | .inl bf => @funMap Language.buchi ℕ (FirstOrder.Buchi.buchiStructureNat k) n bf xs
    | .inr rf => isEmptyElim rf
  RelMap {n} r xs :=
    match r with
    | .inl br => isEmptyElim br
    | .inr rr => @RelMap Language.order ℕ (Language.orderStructure ℕ) n rr xs

section NatEval

variable (k : ℕ)

@[simp] theorem mZero_nat : @mZero ℕ (natStructure k) = 0 := rfl
@[simp] theorem mSucc_nat (x : ℕ) : @mSucc ℕ (natStructure k) x = x + 1 := rfl
@[simp] theorem mOne_nat : @mOne ℕ (natStructure k) = 1 := rfl
@[simp] theorem mAdd_nat (x y : ℕ) : @mAdd ℕ (natStructure k) x y = x + y := rfl
@[simp] theorem mVp_nat (x : ℕ) : @mVp ℕ (natStructure k) x = Nat.powVal k x := rfl
@[simp] theorem mLe_nat (x y : ℕ) : @mLe ℕ (natStructure k) x y ↔ x ≤ y := Iff.rfl
@[simp] theorem mLt_nat (x y : ℕ) : @mLt ℕ (natStructure k) x y ↔ x < y := by
  rw [mLt_def, mLe_nat, mLe_nat, lt_iff_le_not_ge]

@[simp] theorem mNumeral_nat (n : ℕ) : @mNumeral ℕ (natStructure k) n = n := by
  let _ : L_BA.Structure ℕ := natStructure k
  induction n with
  | zero => exact mZero_nat k
  | succ n ih => rw [mNumeral_succ, ih, mSucc_nat]

@[simp] theorem mMulNat_nat (n x : ℕ) : @mMulNat ℕ (natStructure k) n x = n * x := by
  let _ : L_BA.Structure ℕ := natStructure k
  induction n with
  | zero => exact (mZero_nat k).trans (zero_mul x).symm
  | succ n ih => rw [mMulNat_succ, ih, mAdd_nat]; ring

/-- `buchiToLBALHom` is an expansion from `buchiStructureNat k` to `natStructure k`. -/
theorem buchiToLBALHom_isExpansionOn_nat :
    @LHom.IsExpansionOn Language.buchi L_BA buchiToLBALHom ℕ
      (FirstOrder.Buchi.buchiStructureNat k) (natStructure k) :=
  @LHom.IsExpansionOn.mk Language.buchi L_BA buchiToLBALHom ℕ
    (FirstOrder.Buchi.buchiStructureNat k) (natStructure k)
    (fun _ _ ↦ rfl) (fun r _ ↦ isEmptyElim r)

/-- `natStructure k` gives an `OrderedStructure ℕ` for `L_BA`. -/
theorem orderedStructure_nat : @L_BA.OrderedStructure ℕ _ _ (natStructure k) :=
  @OrderedStructure.mk L_BA ℕ _ _ (natStructure k) fun _ ↦ Iff.rfl

end NatEval

end StandardNatStructure

/-! ### 2. Bounded Quantifiers, $\Delta_0$ and $\Pi_1$ Formulas -/

section BoundedQuantifiers

variable {α : Type*} {n : ℕ}

/-- Strict bounded universal quantifier `∀ x < t, φ` defined inside `IsOrderDelta0`. -/
def bdAllLt' (t : L_BA.Term (α ⊕ Fin n)) (φ : L_BA.BoundedFormula α (n + 1)) :
    L_BA.BoundedFormula α n :=
  BoundedFormula.bdAllLe t
    (((Term.var (Sum.inr (Fin.last n))).lt (liftTerm t)) ⟹ φ)

theorem bdAllLt'_def (t : L_BA.Term (α ⊕ Fin n)) (φ : L_BA.BoundedFormula α (n + 1)) :
    bdAllLt' t φ = BoundedFormula.bdAllLe t
      (((Term.var (Sum.inr (Fin.last n))).lt (liftTerm t)) ⟹ φ) := rfl

/-- Strict bounded existential quantifier `∃ x < t, φ` defined inside `IsOrderDelta0`. -/
def bdExLt' (t : L_BA.Term (α ⊕ Fin n)) (φ : L_BA.BoundedFormula α (n + 1)) :
    L_BA.BoundedFormula α n :=
  BoundedFormula.bdExLe t
    (((Term.var (Sum.inr (Fin.last n))).lt (liftTerm t)) ⊓ φ)

theorem bdExLt'_def (t : L_BA.Term (α ⊕ Fin n)) (φ : L_BA.BoundedFormula α (n + 1)) :
    bdExLt' t φ = BoundedFormula.bdExLe t
      (((Term.var (Sum.inr (Fin.last n))).lt (liftTerm t)) ⊓ φ) := rfl

@[simp, grind =] theorem realize_bdAllLe_mLe {M : Type*} [L_BA.Structure M]
    {t : L_BA.Term (α ⊕ Fin n)} {φ : L_BA.BoundedFormula α (n + 1)}
    {v : α → M} {xs : Fin n → M} :
    (BoundedFormula.bdAllLe t φ).Realize v xs ↔
      ∀ x : M, mLe M x (t.realize (Sum.elim v xs)) → φ.Realize v (Fin.snoc xs x) := by
  let _ : LE M := L_BA.leOfStructure M
  exact BoundedFormula.realize_bdAllLe

@[simp, grind =] theorem realize_bdExLe_mLe {M : Type*} [L_BA.Structure M]
    {t : L_BA.Term (α ⊕ Fin n)} {φ : L_BA.BoundedFormula α (n + 1)}
    {v : α → M} {xs : Fin n → M} :
    (BoundedFormula.bdExLe t φ).Realize v xs ↔
      ∃ x : M, mLe M x (t.realize (Sum.elim v xs)) ∧ φ.Realize v (Fin.snoc xs x) := by
  let _ : LE M := L_BA.leOfStructure M
  exact BoundedFormula.realize_bdExLe

@[simp, grind =] theorem realize_bdAllLt'_mLt {M : Type*} [L_BA.Structure M]
    {t : L_BA.Term (α ⊕ Fin n)} {φ : L_BA.BoundedFormula α (n + 1)}
    {v : α → M} {xs : Fin n → M} :
    (bdAllLt' t φ).Realize v xs ↔
      ∀ x : M, mLt M x (t.realize (Sum.elim v xs)) → φ.Realize v (Fin.snoc xs x) := by
  rw [bdAllLt'_def, realize_bdAllLe_mLe]
  refine ⟨fun h x hx ↦ h x hx.1 (by simpa [realize_term_lt_mLt, realize_liftTerm] using hx),
    fun h x _ hlt ↦ h x ?_⟩
  simpa [realize_term_lt_mLt, realize_liftTerm] using hlt

@[simp, grind =] theorem realize_bdExLt'_mLt {M : Type*} [L_BA.Structure M]
    {t : L_BA.Term (α ⊕ Fin n)} {φ : L_BA.BoundedFormula α (n + 1)}
    {v : α → M} {xs : Fin n → M} :
    (bdExLt' t φ).Realize v xs ↔
      ∃ x : M, mLt M x (t.realize (Sum.elim v xs)) ∧ φ.Realize v (Fin.snoc xs x) := by
  rw [bdExLt'_def, realize_bdExLe_mLe]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, _, hlt⟩
    rw [realize_inf, realize_term_lt_mLt, realize_liftTerm] at hlt
    exact ⟨x, by simpa using hlt.1, hlt.2⟩
  · rintro ⟨x, hlt, hφ⟩
    refine ⟨x, hlt.1, ?_⟩
    rw [realize_inf, realize_term_lt_mLt, realize_liftTerm]
    exact ⟨by simpa using hlt, hφ⟩

end BoundedQuantifiers

section Hierarchy

/-- The set of $\Delta_0$-formulas of `L_BA`: formulas built from atomic formulas and `⊥` using
Boolean connectives and bounded quantifiers `≤ t`. -/
def IsDelta0 {α : Type*} {n : ℕ} (φ : L_BA.BoundedFormula α n) : Prop :=
  φ.IsOrderDelta0

theorem isDelta0_def {α : Type*} {n : ℕ} (φ : L_BA.BoundedFormula α n) :
    IsDelta0 φ = φ.IsOrderDelta0 := rfl

theorem isDelta0_iff {α : Type*} {n : ℕ} (φ : L_BA.BoundedFormula α n) :
    IsDelta0 φ ↔ φ.IsOrderDelta0 := Iff.rfl

section Delta0Closure

variable {α β : Type*} {n m : ℕ}

@[simp] theorem isDelta0_bot : IsDelta0 (⊥ : L_BA.BoundedFormula α n) :=
  BoundedFormula.isOrderDelta0_bot

@[simp] theorem isDelta0_top : IsDelta0 (⊤ : L_BA.BoundedFormula α n) :=
  BoundedFormula.IsOrderDelta0.top

theorem isDelta0_of_isAtomic {φ : L_BA.BoundedFormula α n} (h : φ.IsAtomic) : IsDelta0 φ :=
  h.isOrderDelta0

theorem isDelta0_of_isQF {φ : L_BA.BoundedFormula α n} (h : φ.IsQF) : IsDelta0 φ :=
  h.isOrderDelta0

@[simp] theorem isDelta0_equal (t₁ t₂ : L_BA.Term (α ⊕ Fin n)) : IsDelta0 (t₁ =' t₂) :=
  (IsAtomic.equal t₁ t₂).isOrderDelta0

@[simp] theorem isDelta0_rel {l : ℕ} (R : L_BA.Relations l)
    (ts : Fin l → L_BA.Term (α ⊕ Fin n)) : IsDelta0 (BoundedFormula.rel R ts) :=
  (IsAtomic.rel R ts).isOrderDelta0

@[simp] theorem isDelta0_le (t₁ t₂ : L_BA.Term (α ⊕ Fin n)) : IsDelta0 (t₁.le t₂) :=
  isDelta0_rel leSymb _

theorem isDelta0_imp {φ₁ φ₂ : L_BA.BoundedFormula α n}
    (h₁ : IsDelta0 φ₁) (h₂ : IsDelta0 φ₂) : IsDelta0 (φ₁ ⟹ φ₂) :=
  BoundedFormula.IsOrderDelta0.imp h₁ h₂

theorem isDelta0_not {φ : L_BA.BoundedFormula α n} (h : IsDelta0 φ) : IsDelta0 (∼φ) :=
  BoundedFormula.IsOrderDelta0.not h

theorem isDelta0_inf {φ₁ φ₂ : L_BA.BoundedFormula α n}
    (h₁ : IsDelta0 φ₁) (h₂ : IsDelta0 φ₂) : IsDelta0 (φ₁ ⊓ φ₂) :=
  BoundedFormula.IsOrderDelta0.inf h₁ h₂

theorem isDelta0_sup {φ₁ φ₂ : L_BA.BoundedFormula α n}
    (h₁ : IsDelta0 φ₁) (h₂ : IsDelta0 φ₂) : IsDelta0 (φ₁ ⊔ φ₂) :=
  BoundedFormula.IsOrderDelta0.sup h₁ h₂

theorem isDelta0_iff_connective {φ₁ φ₂ : L_BA.BoundedFormula α n}
    (h₁ : IsDelta0 φ₁) (h₂ : IsDelta0 φ₂) : IsDelta0 (φ₁ ⇔ φ₂) :=
  BoundedFormula.IsOrderDelta0.iff h₁ h₂

@[simp] theorem isDelta0_lt (t₁ t₂ : L_BA.Term (α ⊕ Fin n)) : IsDelta0 (t₁.lt t₂) :=
  isDelta0_inf (isDelta0_le t₁ t₂) (isDelta0_not (isDelta0_le t₂ t₁))

theorem isDelta0_iSup [Finite β] {f : β → L_BA.BoundedFormula α n}
    (hf : ∀ b, IsDelta0 (f b)) : IsDelta0 (BoundedFormula.iSup f) :=
  BoundedFormula.IsOrderDelta0.iSup hf

theorem isDelta0_iInf [Finite β] {f : β → L_BA.BoundedFormula α n}
    (hf : ∀ b, IsDelta0 (f b)) : IsDelta0 (BoundedFormula.iInf f) :=
  BoundedFormula.IsOrderDelta0.iInf hf

theorem isDelta0_bdAllLe (t : L_BA.Term (α ⊕ Fin n)) {φ : L_BA.BoundedFormula α (n + 1)}
    (h : IsDelta0 φ) : IsDelta0 (BoundedFormula.bdAllLe t φ) :=
  BoundedFormula.IsOrderDelta0.bdAllLe t h

theorem isDelta0_bdExLe (t : L_BA.Term (α ⊕ Fin n)) {φ : L_BA.BoundedFormula α (n + 1)}
    (h : IsDelta0 φ) : IsDelta0 (BoundedFormula.bdExLe t φ) :=
  BoundedFormula.IsOrderDelta0.bdExLe t h

theorem isDelta0_bdAllLt' (t : L_BA.Term (α ⊕ Fin n)) {φ : L_BA.BoundedFormula α (n + 1)}
    (h : IsDelta0 φ) : IsDelta0 (bdAllLt' t φ) :=
  isDelta0_bdAllLe t (isDelta0_imp (isDelta0_lt _ _) h)

theorem isDelta0_bdExLt' (t : L_BA.Term (α ⊕ Fin n)) {φ : L_BA.BoundedFormula α (n + 1)}
    (h : IsDelta0 φ) : IsDelta0 (bdExLt' t φ) :=
  isDelta0_bdExLe t (isDelta0_inf (isDelta0_lt _ _) h)

theorem isDelta0_relabel {φ : L_BA.BoundedFormula α n} (h : IsDelta0 φ)
    (g : α → β ⊕ Fin m) : IsDelta0 (φ.relabel g) :=
  BoundedFormula.IsOrderDelta0.relabel h g

private lemma substBound_term_le {k l : ℕ} (t₁ t₂ : L_BA.Term (α ⊕ Fin k))
    (σ : Fin k → L_BA.Term (α ⊕ Fin l)) :
    (t₁.le t₂).substBound σ =
      (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ)).le
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp only [Term.le, Relations.boundedFormula₂, Relations.boundedFormula, substBound]
  refine congrArg (BoundedFormula.rel leSymb) (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)) <;> rfl

private lemma substBound_liftTerm {k l : ℕ} (t : L_BA.Term (α ⊕ Fin k))
    (σ : Fin k → L_BA.Term (α ⊕ Fin l)) :
    (liftTerm t).subst (Sum.elim (Term.var ∘ Sum.inl)
      (Fin.snoc (fun i ↦ liftTerm (σ i)) (&(Fin.last l)))) =
      liftTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  rw [liftTerm_def, liftTerm_def]
  induction t with
  | var x =>
    cases x with
    | inl a => rfl
    | inr i =>
      change (Term.var (Sum.inr i.castSucc) : L_BA.Term (α ⊕ Fin (k + 1))).subst _ =
        (σ i).relabel (Sum.map id Fin.castSucc)
      simp [Term.subst, liftTerm_def]
  | func f ts ih =>
    simp only [Term.relabel, Term.subst]
    exact congrArg (Term.func f) (funext ih)

private lemma substBound_bdAllLe {k l : ℕ} (t : L_BA.Term (α ⊕ Fin k))
    (φ : L_BA.BoundedFormula α (k + 1)) (σ : Fin k → L_BA.Term (α ⊕ Fin l)) :
    (BoundedFormula.bdAllLe t φ).substBound σ =
      BoundedFormula.bdAllLe (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBound (Fin.snoc (fun i ↦ liftTerm (σ i)) (&(Fin.last l)))) := by
  rw [BoundedFormula.bdAllLe_def, BoundedFormula.bdAllLe_def, substBound, substBound]
  congr 2
  rw [substBound_term_le]
  have h1 : (Term.var (Sum.inr (Fin.last k)) : L_BA.Term (α ⊕ Fin (k + 1))).subst
      (Sum.elim (Term.var ∘ Sum.inl)
        (Fin.snoc (fun i ↦ Term.relabel (Sum.map id Fin.castSucc) (σ i))
          (Term.var (Sum.inr (Fin.last l))))) = Term.var (Sum.inr (Fin.last l)) := by
    simp [Term.subst]
  have h2 : (Term.relabel (Sum.map id Fin.castSucc) t).subst (Sum.elim (Term.var ∘ Sum.inl)
      (Fin.snoc (fun i ↦ Term.relabel (Sum.map id Fin.castSucc) (σ i))
        (Term.var (Sum.inr (Fin.last l))))) =
      Term.relabel (Sum.map id Fin.castSucc) (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
    simpa [liftTerm_def] using substBound_liftTerm t σ
  rw [h1, h2]

private lemma substBound_bdExLe {k l : ℕ} (t : L_BA.Term (α ⊕ Fin k))
    (φ : L_BA.BoundedFormula α (k + 1)) (σ : Fin k → L_BA.Term (α ⊕ Fin l)) :
    (BoundedFormula.bdExLe t φ).substBound σ =
      BoundedFormula.bdExLe (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBound (Fin.snoc (fun i ↦ liftTerm (σ i)) (&(Fin.last l)))) := by
  rw [BoundedFormula.bdExLe_def, BoundedFormula.bdExLe_def]
  simp only [BoundedFormula.ex, BoundedFormula.not, substBound]
  congr 4
  change (((&(Fin.last k)).le (liftTerm t)).substBound _) ⊓ (φ.substBound _) = _
  rw [substBound_term_le]
  have h1 : (&(Fin.last k) : L_BA.Term (α ⊕ Fin (k + 1))).subst
      (Sum.elim (Term.var ∘ Sum.inl)
        (Fin.snoc (fun i ↦ Term.relabel (Sum.map id Fin.castSucc) (σ i))
          (Term.var (Sum.inr (Fin.last l))))) = Term.var (Sum.inr (Fin.last l)) := by
    simp [Term.subst]
  have h2 : (liftTerm t).subst (Sum.elim (Term.var ∘ Sum.inl)
      (Fin.snoc (fun i ↦ Term.relabel (Sum.map id Fin.castSucc) (σ i))
        (Term.var (Sum.inr (Fin.last l))))) =
      Term.relabel (Sum.map id Fin.castSucc) (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
    simpa [liftTerm_def] using substBound_liftTerm t σ
  rw [h1, h2]
  rfl

/-- `IsDelta0` is closed under simultaneous bound-variable substitution `substBound`. -/
theorem isDelta0_substBound {φ : L_BA.BoundedFormula α n} (h : IsDelta0 φ)
    (σ : Fin n → L_BA.Term (α ⊕ Fin m)) : IsDelta0 (φ.substBound σ) := by
  rw [isDelta0_def] at h ⊢
  induction h generalizing m with
  | falsum => exact .falsum
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ => exact .of_isAtomic (.equal _ _)
    | rel R ts => exact .of_isAtomic (.rel R _)
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ σ) (ih₂ σ)
  | bdAllLe t _ ih =>
    rw [substBound_bdAllLe]
    exact .bdAllLe _ (ih _)
  | bdExLe t _ ih =>
    rw [substBound_bdExLe]
    exact .bdExLe _ (ih _)

end Delta0Closure

/-- The set of $\Pi_1$-formulas of `L_BA`: formulas of the form `∀ x₁ ... ∀ xₙ θ` where
`θ` is a $\Delta_0$-formula. -/
inductive IsPi1 {α : Type*} : ∀ {n : ℕ}, L_BA.BoundedFormula α n → Prop
  /-- Every $\Delta_0$-formula is $\Pi_1$. -/
  | of_isDelta0 {n : ℕ} {φ : L_BA.BoundedFormula α n} : IsDelta0 φ → IsPi1 φ
  /-- Universal quantification preserves $\Pi_1$-formulas. -/
  | all {n : ℕ} {φ : L_BA.BoundedFormula α (n + 1)} : IsPi1 φ → IsPi1 (∀' φ)

theorem isPi1_def {α : Type*} {n : ℕ} (φ : L_BA.BoundedFormula α n) :
    IsPi1 φ =
      (IsDelta0 φ ∨ ∃ ψ : L_BA.BoundedFormula α (n + 1), IsPi1 ψ ∧ φ = ∀' ψ) := by
  apply propext; constructor
  · intro h; cases h with
    | of_isDelta0 h0 => exact Or.inl h0
    | all hψ => exact Or.inr ⟨_, hψ, rfl⟩
  · rintro (h0 | ⟨ψ, hψ, rfl⟩)
    · exact .of_isDelta0 h0
    · exact .all hψ

theorem isPi1_iff {α : Type*} {n : ℕ} (φ : L_BA.BoundedFormula α n) :
    IsPi1 φ ↔ IsDelta0 φ ∨ ∃ ψ : L_BA.BoundedFormula α (n + 1), IsPi1 ψ ∧ φ = ∀' ψ :=
  (isPi1_def φ).to_iff

/-- Every `IsPi1` formula is also `IsOrderPi1`. -/
theorem IsPi1.isOrderPi1 {α : Type*} {n : ℕ} {φ : L_BA.BoundedFormula α n} (h : IsPi1 φ) :
    φ.IsOrderPi1 := by
  induction h with
  | of_isDelta0 h0 => exact h0.isOrderPi1
  | all _ ih => exact .all ih

/-- Universal closure `φ.alls` of a $\Pi_1$-formula is $\Pi_1$. -/
theorem IsPi1.alls {α : Type*} {n : ℕ} {φ : L_BA.BoundedFormula α n} (h : IsPi1 φ) :
    IsPi1 φ.alls := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih (.all h)

/-- Universal closure `φ.alls` of a $\Delta_0$-formula is $\Pi_1$. -/
theorem IsDelta0.isPi1_alls {α : Type*} {n : ℕ} {φ : L_BA.BoundedFormula α n} (h : IsDelta0 φ) :
    IsPi1 φ.alls :=
  (IsPi1.of_isDelta0 h).alls

end Hierarchy

/-! ### 3. Paper Formulas: $P_k$, $\equiv_k$, $(x)_d = a$, $x|_d = y$, and $g_m(\vec{x}) = d$ -/

section PaperFormulas

variable {α : Type*} {n m : ℕ}

/-- Formula `P_k(t) :↔ (0 < t) ∧ (V_k(t) = t)` expressing that `t` is a power of `k`. -/
def pkFormula (t : L_BA.Term (α ⊕ Fin n)) : L_BA.BoundedFormula α n :=
  (termZero.lt t) ⊓ ((termVp t) =' t)

theorem pkFormula_def (t : L_BA.Term (α ⊕ Fin n)) :
    pkFormula t = ((termZero.lt t) ⊓ ((termVp t) =' t)) := rfl

theorem isDelta0_pkFormula (t : L_BA.Term (α ⊕ Fin n)) : IsDelta0 (pkFormula t) :=
  isDelta0_inf (isDelta0_lt _ _) (isDelta0_equal _ _)

/-- Semantic predicate `P_k(d)` (`0 < d ∧ V_k(d) = d`) in an `L_BA`-structure `M`. -/
def mPk (M : Type*) [L_BA.Structure M] (d : M) : Prop :=
  mLt M (mZero M) d ∧ mVp M d = d

theorem mPk_def (M : Type*) [L_BA.Structure M] (d : M) :
    mPk M d = (mLt M (mZero M) d ∧ mVp M d = d) := rfl

@[simp, grind =] theorem realize_pkFormula {M : Type*} [L_BA.Structure M]
    (v : α → M) (xs : Fin n → M) (t : L_BA.Term (α ⊕ Fin n)) :
    (pkFormula t).Realize v xs ↔ mPk M (t.realize (Sum.elim v xs)) := by
  rw [pkFormula_def, realize_inf, realize_term_lt_mLt, realize_bdEqual, realize_termZero,
    realize_termVp, mPk_def]

theorem mPk_nat (k d : ℕ) :
    @mPk ℕ (natStructure k) d ↔ 0 < d ∧ Nat.powVal k d = d := by
  rw [mPk_def, mLt_nat, mZero_nat, mVp_nat]

theorem mPk_nat_iff_exists_pow {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    @mPk ℕ (natStructure k) d ↔ ∃ j : ℕ, d = k ^ j := by
  rw [mPk_nat]
  refine ⟨fun ⟨hd, hvp⟩ ↦ (Nat.powVal_eq_self_iff hk hd).mp hvp, fun ⟨j, hj⟩ ↦ ?_⟩
  subst hj
  exact ⟨pow_pos (by omega) j, Nat.powVal_pow hk j⟩

/-- Formula `t₁ ≡_k t₂ :↔ ∃ z ≤ t₁ + t₂, (t₁ = t₂ + k z ∨ t₂ = t₁ + k z)`. -/
def modK (k : ℕ) (t₁ t₂ : L_BA.Term (α ⊕ Fin n)) : L_BA.BoundedFormula α n :=
  BoundedFormula.bdExLe (termAdd t₁ t₂)
    (((liftTerm t₁) =' termAdd (liftTerm t₂) (termMulNat k &(Fin.last n))) ⊔
      ((liftTerm t₂) =' termAdd (liftTerm t₁) (termMulNat k &(Fin.last n))))

theorem modK_def (k : ℕ) (t₁ t₂ : L_BA.Term (α ⊕ Fin n)) :
    modK k t₁ t₂ = BoundedFormula.bdExLe (termAdd t₁ t₂)
      (((liftTerm t₁) =' termAdd (liftTerm t₂) (termMulNat k &(Fin.last n))) ⊔
        ((liftTerm t₂) =' termAdd (liftTerm t₁) (termMulNat k &(Fin.last n)))) := rfl

theorem isDelta0_modK (k : ℕ) (t₁ t₂ : L_BA.Term (α ⊕ Fin n)) : IsDelta0 (modK k t₁ t₂) :=
  isDelta0_bdExLe _ (isDelta0_sup (isDelta0_equal _ _) (isDelta0_equal _ _))

/-- Semantic predicate `x ≡_k y` in an `L_BA`-structure `M`. -/
def mModK (k : ℕ) (M : Type*) [L_BA.Structure M] (x y : M) : Prop :=
  ∃ z : M, mLe M z (mAdd M x y) ∧
    (x = mAdd M y (mMulNat M k z) ∨ y = mAdd M x (mMulNat M k z))

theorem mModK_def (k : ℕ) (M : Type*) [L_BA.Structure M] (x y : M) :
    mModK k M x y = (∃ z : M, mLe M z (mAdd M x y) ∧
      (x = mAdd M y (mMulNat M k z) ∨ y = mAdd M x (mMulNat M k z))) := rfl

@[simp, grind =] theorem realize_modK {M : Type*} [L_BA.Structure M] (k : ℕ)
    (v : α → M) (xs : Fin n → M) (t₁ t₂ : L_BA.Term (α ⊕ Fin n)) :
    (modK k t₁ t₂).Realize v xs ↔
      mModK k M (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [modK_def, realize_bdExLe_mLe, realize_termAdd, mModK_def]
  refine exists_congr fun z ↦ and_congr Iff.rfl ?_
  have hz : ((&(Fin.last n) : L_BA.Term (α ⊕ Fin (n + 1))).realize
      (Sum.elim v (Fin.snoc xs z))) = z := by
    simp [Term.realize_var]
  simp only [realize_sup, realize_bdEqual, realize_liftTerm, realize_termAdd,
    realize_termMulNat, hz]

theorem mModK_nat (k x y : ℕ) :
    @mModK k ℕ (natStructure k) x y ↔ x % k = y % k := by
  rw [mModK_def]
  constructor
  · rintro ⟨z, _, (rfl | rfl)⟩ <;>
      simp only [mAdd_nat, mMulNat_nat, Nat.add_mul_mod_self_left]
  · intro h
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.mod_zero] at h; subst h; exact ⟨0, by simp, Or.inl (by simp)⟩
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rcases le_total x y with hxy | hyx
      · have hd : k ∣ y - x := by
          have hdiv := Nat.div_add_mod x k
          have hdiv2 := Nat.div_add_mod y k
          refine ⟨y / k - x / k, ?_⟩
          rw [Nat.mul_sub_left_distrib]; omega
        obtain ⟨q, hq⟩ := hd
        have hqle : q ≤ k * q := Nat.le_mul_of_pos_left q hk1
        exact ⟨q, by simp only [mLe_nat, mAdd_nat]; omega,
          Or.inr (by simp only [mAdd_nat, mMulNat_nat]; omega)⟩
      · have hd : k ∣ x - y := by
          have hdiv := Nat.div_add_mod x k
          have hdiv2 := Nat.div_add_mod y k
          refine ⟨x / k - y / k, ?_⟩
          rw [Nat.mul_sub_left_distrib]; omega
        obtain ⟨q, hq⟩ := hd
        have hqle : q ≤ k * q := Nat.le_mul_of_pos_left q hk1
        exact ⟨q, by simp only [mLe_nat, mAdd_nat]; omega,
          Or.inl (by simp only [mAdd_nat, mMulNat_nat]; omega)⟩

/-- Formula `(t_x)_{t_d} = a` expressing that the base-`k` digit of `t_x` at power `t_d` is `a`. -/
def digitEq (t_x t_d : L_BA.Term (α ⊕ Fin n)) (a : ℕ) : L_BA.BoundedFormula α n :=
  pkFormula t_d ⊓
    bdExLt' t_d
      (BoundedFormula.bdExLe (liftTerm t_x)
        (((liftTerm (liftTerm t_x)) ='
            termAdd (termAdd &(Fin.castSucc (Fin.last n))
              (termMulNat a (liftTerm (liftTerm t_d)))) &(Fin.last (n + 1))) ⊓
          ((&(Fin.last (n + 1)) =' termZero) ⊔
            ((liftTerm (liftTerm t_d)).lt (termVp &(Fin.last (n + 1)))))))

theorem digitEq_def (t_x t_d : L_BA.Term (α ⊕ Fin n)) (a : ℕ) :
    digitEq t_x t_d a =
      (pkFormula t_d ⊓
        bdExLt' t_d
          (BoundedFormula.bdExLe (liftTerm t_x)
            (((liftTerm (liftTerm t_x)) ='
                termAdd (termAdd &(Fin.castSucc (Fin.last n))
                  (termMulNat a (liftTerm (liftTerm t_d)))) &(Fin.last (n + 1))) ⊓
              ((&(Fin.last (n + 1)) =' termZero) ⊔
                ((liftTerm (liftTerm t_d)).lt (termVp &(Fin.last (n + 1)))))))) := rfl

theorem isDelta0_digitEq (t_x t_d : L_BA.Term (α ⊕ Fin n)) (a : ℕ) :
    IsDelta0 (digitEq t_x t_d a) :=
  isDelta0_inf (isDelta0_pkFormula _)
    (isDelta0_bdExLt' _ (isDelta0_bdExLe _ (isDelta0_inf (isDelta0_equal _ _)
      (isDelta0_sup (isDelta0_equal _ _) (isDelta0_lt _ _)))))

/-- Semantic predicate `(x)_d = a` in an `L_BA`-structure `M`. -/
def mDigitEq (M : Type*) [L_BA.Structure M] (x d : M) (a : ℕ) : Prop :=
  mPk M d ∧ ∃ y : M, mLt M y d ∧ ∃ z : M, mLe M z x ∧
    x = mAdd M (mAdd M y (mMulNat M a d)) z ∧ (z = mZero M ∨ mLt M d (mVp M z))

theorem mDigitEq_def (M : Type*) [L_BA.Structure M] (x d : M) (a : ℕ) :
    mDigitEq M x d a =
      (mPk M d ∧ ∃ y : M, mLt M y d ∧ ∃ z : M, mLe M z x ∧
        x = mAdd M (mAdd M y (mMulNat M a d)) z ∧ (z = mZero M ∨ mLt M d (mVp M z))) := rfl

@[simp, grind =] theorem realize_digitEq {M : Type*} [L_BA.Structure M]
    (v : α → M) (xs : Fin n → M) (t_x t_d : L_BA.Term (α ⊕ Fin n)) (a : ℕ) :
    (digitEq t_x t_d a).Realize v xs ↔
      mDigitEq M (t_x.realize (Sum.elim v xs)) (t_d.realize (Sum.elim v xs)) a := by
  rw [digitEq_def, realize_inf, realize_pkFormula, realize_bdExLt'_mLt, mDigitEq_def]
  refine and_congr Iff.rfl (exists_congr fun y ↦ and_congr Iff.rfl ?_)
  rw [realize_bdExLe_mLe, realize_liftTerm]
  refine exists_congr fun z ↦ and_congr Iff.rfl ?_
  have hy : ((&(Fin.castSucc (Fin.last n)) : L_BA.Term (α ⊕ Fin (n + 2))).realize
      (Sum.elim v (Fin.snoc (Fin.snoc xs y) z))) = y := by
    simp [Term.realize_var]
  have hz : ((&(Fin.last (n + 1)) : L_BA.Term (α ⊕ Fin (n + 2))).realize
      (Sum.elim v (Fin.snoc (Fin.snoc xs y) z))) = z := by
    simp [Term.realize_var]
  simp only [realize_inf, realize_sup, realize_bdEqual, realize_term_lt_mLt, realize_liftTerm,
    realize_termAdd, realize_termMulNat, realize_termZero, realize_termVp, hy, hz]

theorem mDigitEq_nat {k : ℕ} (hk : 2 ≤ k) (x d a : ℕ) :
    @mDigitEq ℕ (natStructure k) x d a ↔
      (∃ j : ℕ, d = k ^ j) ∧ ∃ y < d, ∃ z ≤ x,
        x = y + a * d + z ∧ (z = 0 ∨ d < Nat.powVal k z) := by
  rw [mDigitEq_def, mPk_nat_iff_exists_pow hk]
  simp only [mLt_nat, mLe_nat, mAdd_nat, mMulNat_nat, mZero_nat, mVp_nat]

/-- Formula `t_x|_{t_d} = t_y` expressing the restriction of `t_x` to digits below `t_d`. -/
def restrictEq (t_x t_d t_y : L_BA.Term (α ⊕ Fin n)) : L_BA.BoundedFormula α n :=
  pkFormula t_d ⊓ t_y.lt t_d ⊓
    BoundedFormula.bdExLe t_x
      (((liftTerm t_x) =' termAdd (liftTerm t_y) &(Fin.last n)) ⊓
        ((&(Fin.last n) =' termZero) ⊔ (liftTerm t_d).le (termVp &(Fin.last n))))

theorem restrictEq_def (t_x t_d t_y : L_BA.Term (α ⊕ Fin n)) :
    restrictEq t_x t_d t_y =
      (pkFormula t_d ⊓ t_y.lt t_d ⊓
        BoundedFormula.bdExLe t_x
          (((liftTerm t_x) =' termAdd (liftTerm t_y) &(Fin.last n)) ⊓
            ((&(Fin.last n) =' termZero) ⊔ (liftTerm t_d).le (termVp &(Fin.last n))))) := rfl

theorem isDelta0_restrictEq (t_x t_d t_y : L_BA.Term (α ⊕ Fin n)) :
    IsDelta0 (restrictEq t_x t_d t_y) :=
  isDelta0_inf (isDelta0_inf (isDelta0_pkFormula _) (isDelta0_lt _ _))
    (isDelta0_bdExLe _ (isDelta0_inf (isDelta0_equal _ _)
      (isDelta0_sup (isDelta0_equal _ _) (isDelta0_le _ _))))

/-- Semantic predicate `x|_d = y` in an `L_BA`-structure `M`. -/
def mRestrictEq (M : Type*) [L_BA.Structure M] (x d y : M) : Prop :=
  mPk M d ∧ mLt M y d ∧ ∃ z : M, mLe M z x ∧
    x = mAdd M y z ∧ (z = mZero M ∨ mLe M d (mVp M z))

theorem mRestrictEq_def (M : Type*) [L_BA.Structure M] (x d y : M) :
    mRestrictEq M x d y =
      (mPk M d ∧ mLt M y d ∧ ∃ z : M, mLe M z x ∧
        x = mAdd M y z ∧ (z = mZero M ∨ mLe M d (mVp M z))) := rfl

@[simp, grind =] theorem realize_restrictEq {M : Type*} [L_BA.Structure M]
    (v : α → M) (xs : Fin n → M) (t_x t_d t_y : L_BA.Term (α ⊕ Fin n)) :
    (restrictEq t_x t_d t_y).Realize v xs ↔
      mRestrictEq M (t_x.realize (Sum.elim v xs))
        (t_d.realize (Sum.elim v xs)) (t_y.realize (Sum.elim v xs)) := by
  rw [restrictEq_def, realize_inf, realize_inf, realize_pkFormula, realize_term_lt_mLt,
    realize_bdExLe_mLe, mRestrictEq_def, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun z ↦ and_congr Iff.rfl ?_))
  have hz : ((&(Fin.last n) : L_BA.Term (α ⊕ Fin (n + 1))).realize
      (Sum.elim v (Fin.snoc xs z))) = z := by
    simp [Term.realize_var]
  simp only [realize_inf, realize_sup, realize_bdEqual, realize_term_le_mLe, realize_liftTerm,
    realize_termAdd, realize_termZero, realize_termVp, hz]

theorem mRestrictEq_nat {k : ℕ} (hk : 2 ≤ k) (x d y : ℕ) :
    @mRestrictEq ℕ (natStructure k) x d y ↔
      (∃ j : ℕ, d = k ^ j) ∧ y = x % d := by
  rw [mRestrictEq_def, mPk_nat_iff_exists_pow hk]
  simp only [mLt_nat, mLe_nat, mAdd_nat, mZero_nat, mVp_nat]
  constructor
  · rintro ⟨⟨j, rfl⟩, hy, z, _, rfl, rfl | hvp⟩
    · exact ⟨⟨j, rfl⟩, (Nat.mod_eq_of_lt hy).symm⟩
    · have hpow_dvd : k ^ j ∣ z := by
        rcases eq_or_ne z 0 with rfl | hz
        · exact dvd_zero _
        · exact (Nat.pow_dvd_iff_le_powVal hk (Nat.pos_of_ne_zero hz) j).mpr hvp
      obtain ⟨q, rfl⟩ := hpow_dvd
      refine ⟨⟨j, rfl⟩, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  · rintro ⟨⟨j, rfl⟩, rfl⟩
    have hpos : 0 < k ^ j := pow_pos (by omega) j
    refine ⟨⟨j, rfl⟩, Nat.mod_lt x hpos, k ^ j * (x / k ^ j), ?_, ?_, ?_⟩
    · conv_rhs => rw [← Nat.mod_add_div x (k ^ j)]
      exact Nat.le_add_left _ _
    · exact (Nat.mod_add_div x (k ^ j)).symm
    · rcases eq_or_ne (x / k ^ j) 0 with hq | hq
      · left; simp [hq]
      · right; exact (Nat.pow_dvd_iff_le_powVal hk (Nat.mul_pos hpos (Nat.pos_of_ne_zero hq))
          j).mp (dvd_mul_right _ _)

/-- Quantifier-free graph formula `g_m(ts) = d` for the least power of `k` strictly greater than
every coordinate `ts i`. -/
noncomputable def gGraph (k : ℕ) (ts : Fin m → L_BA.Term (α ⊕ Fin n))
    (d : L_BA.Term (α ⊕ Fin n)) : L_BA.BoundedFormula α n :=
  ((BoundedFormula.iInf fun i ↦ ts i =' termZero) ⊓ (d =' termOne)) ⊔
    (pkFormula d ⊓ BoundedFormula.iSup fun i ↦
      (BoundedFormula.iInf fun j ↦ (ts j).le (ts i)) ⊓
        ((ts i).lt d) ⊓ (d.le (termMulNat k (ts i))))

theorem gGraph_def (k : ℕ) (ts : Fin m → L_BA.Term (α ⊕ Fin n)) (d : L_BA.Term (α ⊕ Fin n)) :
    gGraph k ts d =
      (((BoundedFormula.iInf fun i ↦ ts i =' termZero) ⊓ (d =' termOne)) ⊔
        (pkFormula d ⊓ BoundedFormula.iSup fun i ↦
          (BoundedFormula.iInf fun j ↦ (ts j).le (ts i)) ⊓
            ((ts i).lt d) ⊓ (d.le (termMulNat k (ts i))))) := rfl

theorem isDelta0_gGraph (k : ℕ) (ts : Fin m → L_BA.Term (α ⊕ Fin n))
    (d : L_BA.Term (α ⊕ Fin n)) : IsDelta0 (gGraph k ts d) :=
  isDelta0_sup
    (isDelta0_inf (isDelta0_iInf fun _ ↦ isDelta0_equal _ _) (isDelta0_equal _ _))
    (isDelta0_inf (isDelta0_pkFormula _) (isDelta0_iSup fun _ ↦
      isDelta0_inf (isDelta0_inf (isDelta0_iInf fun _ ↦ isDelta0_le _ _) (isDelta0_lt _ _))
        (isDelta0_le _ _)))

/-- Semantic predicate `g_m(xs) = d` in an `L_BA`-structure `M`. -/
def mGGraph (k : ℕ) (M : Type*) [L_BA.Structure M] (xs : Fin m → M) (d : M) : Prop :=
  ((∀ i, xs i = mZero M) ∧ d = mOne M) ∨
    (mPk M d ∧ ∃ i, (∀ j, mLe M (xs j) (xs i)) ∧ mLt M (xs i) d ∧ mLe M d (mMulNat M k (xs i)))

theorem mGGraph_def (k : ℕ) (M : Type*) [L_BA.Structure M] (xs : Fin m → M) (d : M) :
    mGGraph k M xs d =
      (((∀ i, xs i = mZero M) ∧ d = mOne M) ∨
        (mPk M d ∧ ∃ i, (∀ j, mLe M (xs j) (xs i)) ∧
          mLt M (xs i) d ∧ mLe M d (mMulNat M k (xs i)))) := rfl

@[simp, grind =] theorem realize_gGraph {M : Type*} [L_BA.Structure M] (k : ℕ)
    (v : α → M) (ys : Fin n → M) (ts : Fin m → L_BA.Term (α ⊕ Fin n))
    (d : L_BA.Term (α ⊕ Fin n)) :
    (gGraph k ts d).Realize v ys ↔
      mGGraph k M (fun i ↦ (ts i).realize (Sum.elim v ys)) (d.realize (Sum.elim v ys)) := by
  simp only [gGraph_def, realize_sup, realize_inf, realize_iInf, realize_iSup, realize_bdEqual,
    realize_termZero, realize_termOne, realize_pkFormula, realize_term_le_mLe,
    realize_term_lt_mLt, realize_termMulNat, mGGraph_def, and_assoc]

/-- Upper-bound term `1 + ∑_{i < m} k * ts i` bounding `g_m(ts)` in every model of `T_k_base`. -/
def sumMulK (k : ℕ) (ts : Fin m → L_BA.Term (α ⊕ Fin n)) : L_BA.Term (α ⊕ Fin n) :=
  Fin.foldl m (fun acc i ↦ termAdd acc (termMulNat k (ts i))) termOne

theorem sumMulK_def (k : ℕ) (ts : Fin m → L_BA.Term (α ⊕ Fin n)) :
    sumMulK k ts = Fin.foldl m (fun acc i ↦ termAdd acc (termMulNat k (ts i))) termOne := rfl

/-- Semantic fold `1 + ∑_{i < m} k * xs i` in `M`. -/
def mSumMulK (k : ℕ) (M : Type*) [L_BA.Structure M] (xs : Fin m → M) : M :=
  Fin.foldl m (fun acc i ↦ mAdd M acc (mMulNat M k (xs i))) (mOne M)

theorem mSumMulK_def (k : ℕ) (M : Type*) [L_BA.Structure M] (xs : Fin m → M) :
    mSumMulK k M xs = Fin.foldl m (fun acc i ↦ mAdd M acc (mMulNat M k (xs i))) (mOne M) := rfl

@[simp, grind =] theorem realize_sumMulK {M : Type*} [L_BA.Structure M] (k : ℕ)
    (v : α → M) (ys : Fin n → M) (ts : Fin m → L_BA.Term (α ⊕ Fin n)) :
    (sumMulK k ts).realize (Sum.elim v ys) =
      mSumMulK k M (fun i ↦ (ts i).realize (Sum.elim v ys)) := by
  rw [sumMulK_def, mSumMulK_def]
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Fin.foldl_succ_last, realize_termAdd, realize_termMulNat]
    congr 1
    exact ih (fun i ↦ ts i.castSucc)

end PaperFormulas

/-! ### 4. Axioms, Theories (`T_k_base`, `T_k`, `T_k_ind`, `BA_k`), and Soundness on `ℕ` -/

section Axioms

/-- Associativity of `+`: `∀ x y z, (x + y) + z = x + (y + z)`. -/
def addAssocAx : L_BA.Sentence :=
  (termAdd (termAdd (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (1 : Fin 3))))
      (Term.var (.inr (2 : Fin 3))) ='
    termAdd (Term.var (.inr (0 : Fin 3)))
      (termAdd (Term.var (.inr (1 : Fin 3))) (Term.var (.inr (2 : Fin 3))))).alls

/-- Commutativity of `+`: `∀ x y, x + y = y + x`. -/
def addCommAx : L_BA.Sentence :=
  (termAdd (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2))) ='
    termAdd (Term.var (.inr (1 : Fin 2))) (Term.var (.inr (0 : Fin 2)))).alls

/-- Right identity `∀ x, x + 0 = x`. -/
def addZeroAx : L_BA.Sentence :=
  (termAdd (Term.var (.inr (0 : Fin 1))) termZero =' Term.var (.inr (0 : Fin 1))).alls

/-- Right cancellation `∀ x y z, x + z = y + z → x = y`. -/
def addRightCancelAx : L_BA.Sentence :=
  ((termAdd (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (2 : Fin 3))) ='
      termAdd (Term.var (.inr (1 : Fin 3))) (Term.var (.inr (2 : Fin 3)))) ⟹
    (Term.var (.inr (0 : Fin 3)) =' Term.var (.inr (1 : Fin 3)))).alls

/-- Translation invariance `∀ x y z, x ≤ y → x + z ≤ y + z`. -/
def addLeAddRightAx : L_BA.Sentence :=
  (((Term.var (.inr (0 : Fin 3))).le (Term.var (.inr (1 : Fin 3)))) ⟹
    (termAdd (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (2 : Fin 3)))).le
      (termAdd (Term.var (.inr (1 : Fin 3))) (Term.var (.inr (2 : Fin 3))))).alls

/-- Successor definition `∀ x, S(x) = x + \underline{1}`. -/
def succEqAddOneAx : L_BA.Sentence :=
  (termSucc (Term.var (.inr (0 : Fin 1))) ='
    termAdd (Term.var (.inr (0 : Fin 1))) termOne).alls

/-- Positivity of one: `0 < \underline{1}`. -/
def zeroLtOneAx : L_BA.Sentence :=
  (termZero.lt termOne)

/-- Order discreteness `∀ x y, x < y ↔ S(x) ≤ y`. -/
def discreteAx : L_BA.Sentence :=
  ((Term.var (.inr (0 : Fin 2))).lt (Term.var (.inr (1 : Fin 2))) ⇔
    (termSucc (Term.var (.inr (0 : Fin 2)))).le (Term.var (.inr (1 : Fin 2)))).alls

/-- Axiom `(Ord0)`: `∀ x, 0 ≤ x`. -/
def ord0Ax : L_BA.Sentence :=
  (termZero.le (Term.var (.inr (0 : Fin 1)))).alls

/-- Axiom `(Ord1)`: `∀ x y, x ≤ y ↔ ∃ z ≤ y, z + x = y`. -/
noncomputable def ord1Ax : L_BA.Sentence :=
  ((Term.var (.inr (0 : Fin 2))).le (Term.var (.inr (1 : Fin 2))) ⇔
    BoundedFormula.bdExLe (Term.var (.inr (1 : Fin 2)))
      (termAdd (Term.var (.inr (2 : Fin 3))) (Term.var (.inr (0 : Fin 3))) ='
        Term.var (.inr (1 : Fin 3)))).alls

/-- Axiom `(Mod)`: `∀ x, ⋁_{a < k} (x ≡_k \underline{a})`. -/
noncomputable def modAx (k : ℕ) : L_BA.Sentence :=
  (BoundedFormula.iSup fun a : Fin k ↦
    modK k (Term.var (.inr (0 : Fin 1))) (numeral a.1)).alls

/-- Axiom `(V0)` part 1: `V_k(0) = 0`. -/
def v0ZeroAx : L_BA.Sentence := termVp termZero =' termZero

/-- Axiom `(V0)` part 2: `V_k(\underline{1}) = \underline{1}`. -/
def v0OneAx : L_BA.Sentence := termVp termOne =' termOne

/-- Axiom `(V1)` part 1: `∀ x, V_k(k x) = k V_k(x)`. -/
def v1MulAx (k : ℕ) : L_BA.Sentence :=
  (termVp (termMulNat k (Term.var (.inr (0 : Fin 1)))) ='
    termMulNat k (termVp (Term.var (.inr (0 : Fin 1))))).alls

/-- Axiom `(V1)` part 2: `∀ d, P_k(d) → ⋀_{a=1}^{k-1} V_k(a d) = d`. -/
noncomputable def v1PowAx (k : ℕ) : L_BA.Sentence :=
  (pkFormula (Term.var (.inr (0 : Fin 1))) ⟹ BoundedFormula.iInf fun a : Fin (k - 1) ↦
    termVp (termMulNat (a.1 + 1) (Term.var (.inr (0 : Fin 1)))) ='
      Term.var (.inr (0 : Fin 1))).alls

/-- Axiom `(V2)`: `∀ x y, (x > 0 ∧ y > 0 ∧ V_k(x) < V_k(y)) → V_k(x + y) = V_k(x)`. -/
def v2Ax : L_BA.Sentence :=
  ((termZero.lt (Term.var (.inr (0 : Fin 2))) ⊓ termZero.lt (Term.var (.inr (1 : Fin 2))) ⊓
      (termVp (Term.var (.inr (0 : Fin 2)))).lt (termVp (Term.var (.inr (1 : Fin 2))))) ⟹
    (termVp (termAdd (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2)))) ='
      termVp (Term.var (.inr (0 : Fin 2))))).alls

/-- Axiom `(V3)`:
`∀ x, x > 0 → ∃ y ≤ x, ⋁_{a=1}^{k-1} (x = y + a V_k(x) ∧ (V_k(y) > V_k(x) ∨ y = 0))`. -/
noncomputable def v3Ax (k : ℕ) : L_BA.Sentence :=
  (termZero.lt (Term.var (.inr (0 : Fin 1))) ⟹
    BoundedFormula.bdExLe (Term.var (.inr (0 : Fin 1)))
      (BoundedFormula.iSup fun a : Fin (k - 1) ↦
        (Term.var (.inr (0 : Fin 2)) ='
            termAdd (Term.var (.inr (1 : Fin 2)))
              (termMulNat (a.1 + 1) (termVp (Term.var (.inr (0 : Fin 2)))))) ⊓
          ((termVp (Term.var (.inr (0 : Fin 2)))).lt (termVp (Term.var (.inr (1 : Fin 2)))) ⊔
            (Term.var (.inr (1 : Fin 2)) =' termZero)))).alls

/-- Axiom `(V4)`: `∀ x, x > 0 → ∃ d ≤ x, P_k(d) ∧ d ≤ x ∧ x < k d`. -/
def v4Ax (k : ℕ) : L_BA.Sentence :=
  (termZero.lt (Term.var (.inr (0 : Fin 1))) ⟹
    BoundedFormula.bdExLe (Term.var (.inr (0 : Fin 1)))
      (pkFormula (Term.var (.inr (1 : Fin 2))) ⊓
        (Term.var (.inr (1 : Fin 2))).le (Term.var (.inr (0 : Fin 2))) ⊓
        (Term.var (.inr (0 : Fin 2))).lt (termMulNat k (Term.var (.inr (1 : Fin 2)))))).alls

/-- Axiom `(V5)`: `∀ x, V_k(V_k(x)) = V_k(x)`. -/
def v5Ax : L_BA.Sentence :=
  (termVp (termVp (Term.var (.inr (0 : Fin 1)))) =' termVp (Term.var (.inr (0 : Fin 1)))).alls

/-- Comprehension axiom instance `(Comp)` for a $\Delta_0$-formula `φ(y_0, ..., y_{n-1}, d)`. -/
def compAx {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) : L_BA.Sentence :=
  (pkFormula &(Fin.last n) ⟹
    bdExLt' &(Fin.last n)
      (bdAllLt' &(Fin.castSucc (Fin.last n))
        (pkFormula &(Fin.last (n + 2)) ⟹
          ((digitEq &(Fin.castSucc (Fin.last (n + 1))) &(Fin.last (n + 2)) 1 ⊓
              φ.substBound (Fin.snoc (fun i : Fin n ↦
                &(Fin.castSucc (Fin.castSucc (Fin.castSucc i)))) &(Fin.last (n + 2)))) ⊔
            (digitEq &(Fin.castSucc (Fin.last (n + 1))) &(Fin.last (n + 2)) 0 ⊓
              ∼(φ.substBound (Fin.snoc (fun i : Fin n ↦
                &(Fin.castSucc (Fin.castSucc (Fin.castSucc i)))) &(Fin.last (n + 2))))))))).alls

/-- Induction axiom instance `(Ind)` on $P_k$ for a $\Delta_0$-formula `φ(y_0, ..., y_{n-1}, d)`. -/
def indAx (k : ℕ) {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) : L_BA.Sentence :=
  ((φ.substBound (Fin.snoc (fun i : Fin n ↦ &i) termOne) ⊓
      ∀' (pkFormula &(Fin.last n) ⟹
        (φ ⟹ φ.substBound (Fin.snoc (fun i : Fin n ↦ &(Fin.castSucc i))
          (termMulNat k &(Fin.last n)))))) ⟹
    ∀' (pkFormula &(Fin.last n) ⟹ φ)).alls

section AxiomRealize

variable {M : Type*} [L_BA.Structure M]

@[simp] theorem realize_addAssocAx :
    M ⊨ addAssocAx ↔ ∀ x y z : M, mAdd M (mAdd M x y) z = mAdd M x (mAdd M y z) := by
  rw [addAssocAx, Sentence.realize_alls]
  simp only [realize_bdEqual, realize_termAdd, Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h a ↦ h (a 0) (a 1) (a 2)⟩

@[simp] theorem realize_addCommAx :
    M ⊨ addCommAx ↔ ∀ x y : M, mAdd M x y = mAdd M y x := by
  rw [addCommAx, Sentence.realize_alls]
  simp only [realize_bdEqual, realize_termAdd, Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x y ↦ h ![x, y], fun h a ↦ h (a 0) (a 1)⟩

@[simp] theorem realize_addZeroAx :
    M ⊨ addZeroAx ↔ ∀ x : M, mAdd M x (mZero M) = x := by
  rw [addZeroAx, Sentence.realize_alls]
  simp only [realize_bdEqual, realize_termAdd, realize_termZero, Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x ↦ h ![x], fun h a ↦ h (a 0)⟩

@[simp] theorem realize_addRightCancelAx :
    M ⊨ addRightCancelAx ↔ ∀ x y z : M, mAdd M x z = mAdd M y z → x = y := by
  rw [addRightCancelAx, Sentence.realize_alls]
  simp only [realize_imp, realize_bdEqual, realize_termAdd, Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h a ↦ h (a 0) (a 1) (a 2)⟩

@[simp] theorem realize_addLeAddRightAx :
    M ⊨ addLeAddRightAx ↔ ∀ x y z : M, mLe M x y → mLe M (mAdd M x z) (mAdd M y z) := by
  rw [addLeAddRightAx, Sentence.realize_alls]
  simp only [realize_imp, realize_term_le_mLe, realize_termAdd, Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h a ↦ h (a 0) (a 1) (a 2)⟩

@[simp] theorem realize_succEqAddOneAx :
    M ⊨ succEqAddOneAx ↔ ∀ x : M, mSucc M x = mAdd M x (mOne M) := by
  rw [succEqAddOneAx, Sentence.realize_alls]
  simp only [realize_bdEqual, realize_termSucc, realize_termAdd, realize_termOne,
    Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x ↦ h ![x], fun h a ↦ h (a 0)⟩

@[simp] theorem realize_zeroLtOneAx : M ⊨ zeroLtOneAx ↔ mLt M (mZero M) (mOne M) := by
  rw [zeroLtOneAx, Sentence.Realize, Formula.Realize, realize_term_lt_mLt, realize_termZero,
    realize_termOne]

@[simp] theorem realize_discreteAx :
    M ⊨ discreteAx ↔ ∀ x y : M, mLt M x y ↔ mLe M (mSucc M x) y := by
  rw [discreteAx, Sentence.realize_alls]
  simp only [realize_iff, realize_term_lt_mLt, realize_term_le_mLe, realize_termSucc,
    Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x y ↦ h ![x, y], fun h a ↦ h (a 0) (a 1)⟩

@[simp] theorem realize_ord0Ax : M ⊨ ord0Ax ↔ ∀ x : M, mLe M (mZero M) x := by
  rw [ord0Ax, Sentence.realize_alls]
  simp only [realize_term_le_mLe, realize_termZero, Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x ↦ h ![x], fun h a ↦ h (a 0)⟩

@[simp] theorem realize_ord1Ax :
    M ⊨ ord1Ax ↔ ∀ x y : M, mLe M x y ↔ ∃ z : M, mLe M z y ∧ mAdd M z x = y := by
  rw [ord1Ax, Sentence.realize_alls]
  simp only [realize_iff, realize_term_le_mLe, realize_bdExLe_mLe, realize_bdEqual, realize_termAdd,
    Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x y ↦ h ![x, y], fun h a ↦ h (a 0) (a 1)⟩

@[simp] theorem realize_modAx (k : ℕ) :
    M ⊨ modAx k ↔ ∀ x : M, ∃ a : Fin k, mModK k M x (mNumeral M a.1) := by
  rw [modAx, Sentence.realize_alls]
  simp only [realize_iSup, realize_modK, Term.realize_var, Sum.elim_inr, realize_numeral]
  exact ⟨fun h x ↦ h ![x], fun h a ↦ h (a 0)⟩

@[simp] theorem realize_v0ZeroAx : M ⊨ v0ZeroAx ↔ mVp M (mZero M) = mZero M := by
  rw [v0ZeroAx, Sentence.Realize, Formula.Realize, realize_bdEqual, realize_termVp,
    realize_termZero]

@[simp] theorem realize_v0OneAx : M ⊨ v0OneAx ↔ mVp M (mOne M) = mOne M := by
  rw [v0OneAx, Sentence.Realize, Formula.Realize, realize_bdEqual, realize_termVp,
    realize_termOne]

@[simp] theorem realize_v1MulAx (k : ℕ) :
    M ⊨ v1MulAx k ↔ ∀ x : M, mVp M (mMulNat M k x) = mMulNat M k (mVp M x) := by
  rw [v1MulAx, Sentence.realize_alls]
  simp only [realize_bdEqual, realize_termVp, realize_termMulNat, Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x ↦ h ![x], fun h a ↦ h (a 0)⟩

@[simp] theorem realize_v1PowAx (k : ℕ) :
    M ⊨ v1PowAx k ↔
      ∀ d : M, mPk M d → ∀ a : Fin (k - 1), mVp M (mMulNat M (a.1 + 1) d) = d := by
  rw [v1PowAx, Sentence.realize_alls]
  simp only [realize_imp, realize_pkFormula, Term.realize_var, Sum.elim_inr, realize_iInf,
    realize_bdEqual, realize_termVp, realize_termMulNat]
  exact ⟨fun h d ↦ h ![d], fun h a ↦ h (a 0)⟩

@[simp] theorem realize_v2Ax :
    M ⊨ v2Ax ↔ ∀ x y : M, mLt M (mZero M) x ∧ mLt M (mZero M) y ∧
      mLt M (mVp M x) (mVp M y) → mVp M (mAdd M x y) = mVp M x := by
  rw [v2Ax, Sentence.realize_alls]
  simp only [realize_imp, realize_inf, realize_term_lt_mLt, realize_termZero, realize_termVp,
    Term.realize_var, Sum.elim_inr, realize_bdEqual, realize_termAdd, and_assoc]
  exact ⟨fun h x y ↦ h ![x, y], fun h a ↦ h (a 0) (a 1)⟩

@[simp] theorem realize_v3Ax (k : ℕ) :
    M ⊨ v3Ax k ↔ ∀ x : M, mLt M (mZero M) x →
      ∃ y : M, mLe M y x ∧ ∃ a : Fin (k - 1),
        x = mAdd M y (mMulNat M (a.1 + 1) (mVp M x)) ∧
          (mLt M (mVp M x) (mVp M y) ∨ y = mZero M) := by
  rw [v3Ax, Sentence.realize_alls]
  simp only [realize_imp, realize_term_lt_mLt, realize_termZero, Term.realize_var, Sum.elim_inr,
    realize_bdExLe_mLe, realize_iSup, realize_inf, realize_bdEqual, realize_termAdd,
    realize_termMulNat, realize_termVp, realize_sup]
  exact ⟨fun h x ↦ h ![x], fun h a ↦ h (a 0)⟩

@[simp] theorem realize_v4Ax (k : ℕ) :
    M ⊨ v4Ax k ↔ ∀ x : M, mLt M (mZero M) x →
      ∃ d : M, mLe M d x ∧ mPk M d ∧ mLe M d x ∧ mLt M x (mMulNat M k d) := by
  rw [v4Ax, Sentence.realize_alls]
  simp only [realize_imp, realize_term_lt_mLt, realize_termZero, Term.realize_var, Sum.elim_inr,
    realize_bdExLe_mLe, realize_inf, realize_pkFormula, realize_term_le_mLe, realize_termMulNat,
    and_assoc]
  exact ⟨fun h x ↦ h ![x], fun h a ↦ h (a 0)⟩

@[simp] theorem realize_v5Ax : M ⊨ v5Ax ↔ ∀ x : M, mVp M (mVp M x) = mVp M x := by
  rw [v5Ax, Sentence.realize_alls]
  simp only [realize_bdEqual, realize_termVp, Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x ↦ h ![x], fun h a ↦ h (a 0)⟩

theorem realize_compAx {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) :
    M ⊨ compAx φ ↔
      ∀ (ys : Fin n → M) (d : M), mPk M d →
        ∃ x : M, mLt M x d ∧ ∀ d' : M, mLt M d' d → mPk M d' →
          (mDigitEq M x d' 1 ∧ φ.Realize Empty.elim (Fin.snoc ys d')) ∨
          (mDigitEq M x d' 0 ∧ ¬ φ.Realize Empty.elim (Fin.snoc ys d')) := by
  rw [compAx, Sentence.realize_alls]
  simp only [realize_imp, realize_pkFormula, realize_bdExLt'_mLt, realize_bdAllLt'_mLt,
    realize_sup, realize_inf, realize_digitEq, realize_not, realize_substBound,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h ys d hd
    have h' := h (Fin.snoc ys d)
    simp only [Fin.snoc_last] at h'
    obtain ⟨x, hxlt, hxall⟩ := h' hd
    refine ⟨x, hxlt, fun d' hd'lt hd'pk ↦ ?_⟩
    have h1 := hxall d' hd'lt hd'pk
    have hvec : (fun r : Fin (n + 1) ↦ Term.realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ys d) x) d'))
        (@Fin.snoc n (fun _ ↦ L_BA.Term (Empty ⊕ Fin (n + 3)))
          (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc.castSucc))
          (Term.var (Sum.inr (Fin.last (n + 2)))) r)) =
        Fin.snoc ys d' := by
      funext r; refine Fin.lastCases (by simp) (fun i ↦ by simp) r
    simpa only [hvec] using h1
  · intro h a hda
    obtain ⟨x, hxlt, hxall⟩ := h (fun i : Fin n ↦ a i.castSucc) (a (Fin.last n)) hda
    refine ⟨x, hxlt, fun d' hd'lt hd'pk ↦ ?_⟩
    have h1 := hxall d' hd'lt hd'pk
    have hvec : (fun r : Fin (n + 1) ↦ Term.realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc a x) d'))
        (@Fin.snoc n (fun _ ↦ L_BA.Term (Empty ⊕ Fin (n + 3)))
          (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc.castSucc))
          (Term.var (Sum.inr (Fin.last (n + 2)))) r)) =
        Fin.snoc (fun i : Fin n ↦ a i.castSucc) d' := by
      funext r; refine Fin.lastCases (by simp) (fun i ↦ by simp) r
    simpa only [hvec] using h1

theorem realize_indAx (k : ℕ) {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) :
    M ⊨ indAx k φ ↔
      ∀ ys : Fin n → M,
        (φ.Realize Empty.elim (Fin.snoc ys (mOne M)) ∧
          ∀ d : M, mPk M d → φ.Realize Empty.elim (Fin.snoc ys d) →
            φ.Realize Empty.elim (Fin.snoc ys (mMulNat M k d))) →
        ∀ d : M, mPk M d → φ.Realize Empty.elim (Fin.snoc ys d) := by
  rw [indAx, Sentence.realize_alls]
  simp only [realize_imp, realize_inf, realize_substBound, realize_all, realize_pkFormula,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  refine forall_congr' fun ys ↦ ?_
  have h0 : (fun r : Fin (n + 1) ↦ Term.realize (Sum.elim Empty.elim ys)
      (@Fin.snoc n (fun _ ↦ L_BA.Term (Empty ⊕ Fin n))
        (fun i : Fin n ↦ Term.var (Sum.inr i)) termOne r)) =
      Fin.snoc ys (mOne M) := by
    funext r; refine Fin.lastCases (by simp) (fun i ↦ by simp) r
  have hs (d : M) : (fun r : Fin (n + 1) ↦ Term.realize
      (Sum.elim Empty.elim (Fin.snoc ys d))
      (@Fin.snoc n (fun _ ↦ L_BA.Term (Empty ⊕ Fin (n + 1)))
        (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc))
        (termMulNat k (Term.var (Sum.inr (Fin.last n)))) r)) =
      Fin.snoc ys (mMulNat M k d) := by
    funext r; refine Fin.lastCases (by simp) (fun i ↦ by simp) r
  simp only [h0, hs]

end AxiomRealize

/-- The comprehension schema `(Comp)` over all $\Delta_0$-formulas. -/
def CompSchema : L_BA.Theory :=
  {σ | ∃ (n : ℕ) (φ : L_BA.BoundedFormula Empty (n + 1)), IsDelta0 φ ∧ σ = compAx φ}

theorem compSchema_def :
    CompSchema = {σ | ∃ (n : ℕ) (φ : L_BA.BoundedFormula Empty (n + 1)),
      IsDelta0 φ ∧ σ = compAx φ} := rfl

/-- The induction schema on $P_k$ over all $\Delta_0$-formulas. -/
def IndSchema (k : ℕ) : L_BA.Theory :=
  {σ | ∃ (n : ℕ) (φ : L_BA.BoundedFormula Empty (n + 1)), IsDelta0 φ ∧ σ = indAx k φ}

theorem indSchema_def (k : ℕ) :
    IndSchema k = {σ | ∃ (n : ℕ) (φ : L_BA.BoundedFormula Empty (n + 1)),
      IsDelta0 φ ∧ σ = indAx k φ} := rfl

/-- The finite base theory `T_k_base` consisting of `(Add)`, `(Ord0)`, `(Ord1)`, `(Mod)`, and
`(V0)`–`(V5)`. -/
noncomputable def T_k_base (k : ℕ) : L_BA.Theory :=
  L_BA.linearOrderTheory ∪
    {addAssocAx, addCommAx, addZeroAx, addRightCancelAx, addLeAddRightAx,
      succEqAddOneAx, zeroLtOneAx, discreteAx, ord0Ax, ord1Ax, modAx k,
      v0ZeroAx, v0OneAx, v1MulAx k, v1PowAx k, v2Ax, v3Ax k, v4Ax k, v5Ax}

/-- The paper's axiomatization `T_k = T_k_base ∪ CompSchema`. -/
noncomputable def T_k (k : ℕ) : L_BA.Theory := T_k_base k ∪ CompSchema

/-- The alternative induction axiomatization `T_k_ind = T_k_base ∪ IndSchema k`. -/
noncomputable def T_k_ind (k : ℕ) : L_BA.Theory := T_k_base k ∪ IndSchema k

/-- Base-`k` Büchi arithmetic `BA_k := Th(ℕ, 0, S, +, V_k, ≤)`. -/
def BA_k (k : ℕ) : L_BA.Theory := @Language.completeTheory L_BA ℕ (natStructure k)

theorem T_k_base_def (k : ℕ) :
    T_k_base k = L_BA.linearOrderTheory ∪
      {addAssocAx, addCommAx, addZeroAx, addRightCancelAx, addLeAddRightAx,
        succEqAddOneAx, zeroLtOneAx, discreteAx, ord0Ax, ord1Ax, modAx k,
        v0ZeroAx, v0OneAx, v1MulAx k, v1PowAx k, v2Ax, v3Ax k, v4Ax k, v5Ax} := rfl

theorem T_k_def (k : ℕ) : T_k k = T_k_base k ∪ CompSchema := rfl
theorem T_k_ind_def (k : ℕ) : T_k_ind k = T_k_base k ∪ IndSchema k := rfl
theorem BA_k_def (k : ℕ) : BA_k k = @Language.completeTheory L_BA ℕ (natStructure k) := rfl

theorem T_k_base_subset_T_k (k : ℕ) : T_k_base k ⊆ T_k k := Set.subset_union_left
theorem T_k_base_subset_T_k_ind (k : ℕ) : T_k_base k ⊆ T_k_ind k := Set.subset_union_left

theorem mem_T_k_base_iff (k : ℕ) (σ : L_BA.Sentence) :
    σ ∈ T_k_base k ↔ σ ∈ L_BA.linearOrderTheory ∨
      σ ∈ ({addAssocAx, addCommAx, addZeroAx, addRightCancelAx, addLeAddRightAx,
        succEqAddOneAx, zeroLtOneAx, discreteAx, ord0Ax, ord1Ax, modAx k,
        v0ZeroAx, v0OneAx, v1MulAx k, v1PowAx k, v2Ax, v3Ax k, v4Ax k, v5Ax} : L_BA.Theory) :=
  Iff.rfl

theorem mem_T_k_iff (k : ℕ) (σ : L_BA.Sentence) :
    σ ∈ T_k k ↔ σ ∈ T_k_base k ∨ σ ∈ CompSchema := Iff.rfl

theorem mem_T_k_ind_iff (k : ℕ) (σ : L_BA.Sentence) :
    σ ∈ T_k_ind k ↔ σ ∈ T_k_base k ∨ σ ∈ IndSchema k := Iff.rfl

theorem linearOrder_reflexive_mem :
    (leSymb : L_BA.Relations 2).reflexive ∈ L_BA.linearOrderTheory :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem linearOrder_transitive_mem :
    (leSymb : L_BA.Relations 2).transitive ∈ L_BA.linearOrderTheory :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem linearOrder_antisymmetric_mem :
    (leSymb : L_BA.Relations 2).antisymmetric ∈ L_BA.linearOrderTheory :=
  Set.mem_insert_of_mem _ (Set.mem_insert _ _)

theorem linearOrder_total_mem :
    (leSymb : L_BA.Relations 2).total ∈ L_BA.linearOrderTheory :=
  Set.mem_insert _ _

@[simp] theorem mem_BA_k_iff (k : ℕ) (σ : L_BA.Sentence) :
    σ ∈ BA_k k ↔ @Sentence.Realize L_BA ℕ (natStructure k) σ := Iff.rfl

/-- `BA_k k` is a complete theory for every `k`. -/
theorem BA_k_isComplete (k : ℕ) : (BA_k k).IsComplete :=
  @Language.completeTheory.isComplete L_BA ℕ (natStructure k) inferInstance

/-- Every sentence in `T_k k` is syntactically $\Pi_1$. -/
theorem T_k_subset_Pi1 (k : ℕ) : ∀ σ ∈ T_k k, IsPi1 σ := by
  intro σ hσ
  rcases hσ with hbase | hcomp
  · rcases hbase with hlin | hfin
    · simp only [Language.linearOrderTheory, Language.partialOrderTheory,
        Language.preorderTheory, Set.mem_insert_iff, Set.mem_singleton_iff] at hlin
      rcases hlin with rfl | rfl | rfl | rfl
      · exact IsPi1.all (IsPi1.all (IsPi1.of_isDelta0
          (isDelta0_sup (isDelta0_rel leSymb _) (isDelta0_rel leSymb _))))
      · exact IsPi1.all (IsPi1.all (IsPi1.of_isDelta0
          (isDelta0_imp (isDelta0_rel leSymb _) (isDelta0_imp (isDelta0_rel leSymb _)
            (isDelta0_equal _ _)))))
      · exact IsPi1.all (IsPi1.of_isDelta0 (isDelta0_rel leSymb _))
      · exact IsPi1.all (IsPi1.all (IsPi1.all (IsPi1.of_isDelta0
          (isDelta0_imp (isDelta0_rel leSymb _) (isDelta0_imp (isDelta0_rel leSymb _)
            (isDelta0_rel leSymb _))))))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfin
      rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (isDelta0_equal _ _).isPi1_alls
      · exact (isDelta0_equal _ _).isPi1_alls
      · exact (isDelta0_equal _ _).isPi1_alls
      · exact (isDelta0_imp (isDelta0_equal _ _) (isDelta0_equal _ _)).isPi1_alls
      · exact (isDelta0_imp (isDelta0_le _ _) (isDelta0_le _ _)).isPi1_alls
      · exact (isDelta0_equal _ _).isPi1_alls
      · exact IsPi1.of_isDelta0 (isDelta0_lt _ _)
      · exact (isDelta0_iff_connective (isDelta0_lt _ _) (isDelta0_le _ _)).isPi1_alls
      · exact (isDelta0_le _ _).isPi1_alls
      · exact (isDelta0_iff_connective (isDelta0_le _ _)
          (isDelta0_bdExLe _ (isDelta0_equal _ _))).isPi1_alls
      · exact (isDelta0_iSup fun _ ↦ isDelta0_modK _ _ _).isPi1_alls
      · exact IsPi1.of_isDelta0 (isDelta0_equal _ _)
      · exact IsPi1.of_isDelta0 (isDelta0_equal _ _)
      · exact (isDelta0_equal _ _).isPi1_alls
      · exact (isDelta0_imp (isDelta0_pkFormula _)
          (isDelta0_iInf fun _ ↦ isDelta0_equal _ _)).isPi1_alls
      · exact (isDelta0_imp (isDelta0_inf (isDelta0_inf (isDelta0_lt _ _) (isDelta0_lt _ _))
          (isDelta0_lt _ _)) (isDelta0_equal _ _)).isPi1_alls
      · exact (isDelta0_imp (isDelta0_lt _ _) (isDelta0_bdExLe _ (isDelta0_iSup fun _ ↦
          isDelta0_inf (isDelta0_equal _ _) (isDelta0_sup (isDelta0_lt _ _)
            (isDelta0_equal _ _))))).isPi1_alls
      · exact (isDelta0_imp (isDelta0_lt _ _) (isDelta0_bdExLe _
          (isDelta0_inf (isDelta0_inf (isDelta0_pkFormula _) (isDelta0_le _ _))
            (isDelta0_lt _ _)))).isPi1_alls
      · exact (isDelta0_equal _ _).isPi1_alls
  · rcases hcomp with ⟨n, φ, hφ, rfl⟩
    refine IsDelta0.isPi1_alls ?_
    refine isDelta0_imp (isDelta0_pkFormula _) (isDelta0_bdExLt' _ (isDelta0_bdAllLt' _
      (isDelta0_imp (isDelta0_pkFormula _) (isDelta0_sup
        (isDelta0_inf (isDelta0_digitEq _ _ _) (isDelta0_substBound hφ _))
        (isDelta0_inf (isDelta0_digitEq _ _ _) (isDelta0_not (isDelta0_substBound hφ _)))))))

end Axioms

end Papers.arxiv_2605_28408

