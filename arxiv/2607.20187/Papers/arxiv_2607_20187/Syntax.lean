module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jun Suzuki, Charles Grellois, Katsuhiko Sano, "Phase Semantic Cut-elimination for Intuitionistic
Linear Logic with Fixed Points", arXiv:2607.20187 (v1), https://arxiv.org/abs/2607.20187,
EPTCS 449, 2026, pp. 221-238, DOI: 10.4204/EPTCS.449.14. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.EquivFin

/-!
# Syntax, Positivity, and Capture-Avoiding Substitution for `μIMALL`

This module formalizes Subsection 3.1 of Suzuki, Grellois, and Sano (2026):
- Locally nameless raw syntax (`MuRawFormula`) over arbitrary variable type `V` and atom type `A`,
  identifying α-equivalent formulas directly by representing bound variables with de Bruijn indices.
- Free-variable polarity (`IsPosVar`, `IsNegVar`), bound-variable polarity (`polarityBVar`),
  local closure (`lcAt`), and the positivity well-formedness condition (`posWF`) requiring that
  every `μ x. B` and `ν x. B` binds a variable `x` occurring only positively in `B`.
- The subtype `MuIMALLFormula V A` of well-formed `μIMALL` formulas (`ℒ_μ`), equipped with named
  constructors (`var`, `atom`, `one`, `top`, `zero`, `tensor`, `with_`, `oplus`, `lolli`, `mu`,
  `nu`), free variable sets (`freeVars`), capture-avoiding parallel and tuple substitution
  (`psubst`, `substTuple`, `subst`), α-equivalence identities (`mu_alpha_equiv`, `nu_alpha_equiv`),
  and fresh-binder unpacking (`openBody`, `exists_mu_rep_fresh`, `exists_nu_rep_fresh`).

## Main declarations

- `Papers.arxiv_2607_20187.MuRawFormula`: raw locally nameless syntax and well-formedness
  predicate `IsWF`.
- `Papers.arxiv_2607_20187.MuIMALLFormula`: well-formed `μIMALL` formulas (`ℒ_μ`).
- `Papers.arxiv_2607_20187.MuIMALLFormula.freeVars`,
  `Papers.arxiv_2607_20187.MuIMALLFormula.IsPosVar`,
  `Papers.arxiv_2607_20187.MuIMALLFormula.IsNegVar`,
  `Papers.arxiv_2607_20187.MuIMALLFormula.size`.
- `Papers.arxiv_2607_20187.MuIMALLFormula.mu`, `Papers.arxiv_2607_20187.MuIMALLFormula.nu`:
  fixpoint constructors requiring a proof that the bound variable is positive in the body.
- `Papers.arxiv_2607_20187.MuIMALLFormula.mu_alpha_equiv`,
  `Papers.arxiv_2607_20187.MuIMALLFormula.nu_alpha_equiv`: α-equivalence of bound variable
  renaming.
- `Papers.arxiv_2607_20187.MuIMALLFormula.psubst`,
  `Papers.arxiv_2607_20187.MuIMALLFormula.substTuple`,
  `Papers.arxiv_2607_20187.MuIMALLFormula.subst`: capture-avoiding parallel, simultaneous tuple,
  and single substitution, preserving well-formedness and polarity.
- `Papers.arxiv_2607_20187.MuIMALLFormula.listTensor`: right-associated tensor product of a list
  of formulas.

## Source correspondence

Corresponds to `example.tex` (`arXiv:2607.20187v1`),
Subsection 3.1 (`\label{subsec:Syntax}`), Definition 3.1, and the examples in Remark 3.2.
-/

@[expose] public section

namespace Papers.arxiv_2607_20187

/-! ### Raw locally nameless formulas and well-formedness -/

/-- Locally nameless raw syntax for `μIMALL`, where free variables have type `V`, bound variables
are de Bruijn indices `ℕ` (identifying α-equivalent formulas by construction), and atomic formulas
have type `A`. -/
inductive MuRawFormula (V A : Type*) : Type _
  | fvar : V → MuRawFormula V A
  | bvar : ℕ → MuRawFormula V A
  | atom : A → MuRawFormula V A
  | one : MuRawFormula V A
  | top : MuRawFormula V A
  | zero : MuRawFormula V A
  | tensor : MuRawFormula V A → MuRawFormula V A → MuRawFormula V A
  | with_ : MuRawFormula V A → MuRawFormula V A → MuRawFormula V A
  | oplus : MuRawFormula V A → MuRawFormula V A → MuRawFormula V A
  | lolli : MuRawFormula V A → MuRawFormula V A → MuRawFormula V A
  | mu : MuRawFormula V A → MuRawFormula V A
  | nu : MuRawFormula V A → MuRawFormula V A
  deriving DecidableEq

namespace MuRawFormula

section RawOps

variable {V A : Type*}

/-- Syntactic size (complexity) of a raw `μIMALL` formula, invariant under variable opening,
closing, and renaming. -/
def size : MuRawFormula V A → ℕ
  | .fvar _ => 1
  | .bvar _ => 1
  | .atom _ => 1
  | .one => 1
  | .top => 1
  | .zero => 1
  | .tensor B C => 1 + size B + size C
  | .with_ B C => 1 + size B + size C
  | .oplus B C => 1 + size B + size C
  | .lolli B C => 1 + size B + size C
  | .mu B => 1 + size B
  | .nu B => 1 + size B

/-- Replace bound de Bruijn index `k` with `u` (`openBVar k u B`). -/
def openBVar (k : ℕ) (u : MuRawFormula V A) : MuRawFormula V A → MuRawFormula V A
  | .fvar x => .fvar x
  | .bvar i => if i = k then u else .bvar i
  | .atom a => .atom a
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor B C => .tensor (openBVar k u B) (openBVar k u C)
  | .with_ B C => .with_ (openBVar k u B) (openBVar k u C)
  | .oplus B C => .oplus (openBVar k u B) (openBVar k u C)
  | .lolli B C => .lolli (openBVar k u B) (openBVar k u C)
  | .mu B => .mu (openBVar (k + 1) u B)
  | .nu B => .nu (openBVar (k + 1) u B)

/-- Abstract free variable `x` to bound de Bruijn index `k` (`closeVar k x B`). -/
def closeVar [DecidableEq V] (k : ℕ) (x : V) : MuRawFormula V A → MuRawFormula V A
  | .fvar y => if y = x then .bvar k else .fvar y
  | .bvar i => .bvar i
  | .atom a => .atom a
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor B C => .tensor (closeVar k x B) (closeVar k x C)
  | .with_ B C => .with_ (closeVar k x B) (closeVar k x C)
  | .oplus B C => .oplus (closeVar k x B) (closeVar k x C)
  | .lolli B C => .lolli (closeVar k x B) (closeVar k x C)
  | .mu B => .mu (closeVar (k + 1) x B)
  | .nu B => .nu (closeVar (k + 1) x B)

/-- Finite set of free variables occurring in a raw formula. -/
def freeVars [DecidableEq V] : MuRawFormula V A → Finset V
  | .fvar x => {x}
  | .bvar _ => ∅
  | .atom _ => ∅
  | .one => ∅
  | .top => ∅
  | .zero => ∅
  | .tensor B C => freeVars B ∪ freeVars C
  | .with_ B C => freeVars B ∪ freeVars C
  | .oplus B C => freeVars B ∪ freeVars C
  | .lolli B C => freeVars B ∪ freeVars C
  | .mu B => freeVars B
  | .nu B => freeVars B

/-- Parallel substitution of free variables `σ : V → MuRawFormula V A` on raw locally nameless
formulas. -/
def psubst (σ : V → MuRawFormula V A) : MuRawFormula V A → MuRawFormula V A
  | .fvar x => σ x
  | .bvar i => .bvar i
  | .atom a => .atom a
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor B C => .tensor (psubst σ B) (psubst σ C)
  | .with_ B C => .with_ (psubst σ B) (psubst σ C)
  | .oplus B C => .oplus (psubst σ B) (psubst σ C)
  | .lolli B C => .lolli (psubst σ B) (psubst σ C)
  | .mu B => .mu (psubst σ B)
  | .nu B => .nu (psubst σ B)

/-- Bound-variable level bound: all de Bruijn indices in `B` are strictly below `k`. -/
def lcAt (k : ℕ) : MuRawFormula V A → Prop
  | .fvar _ => True
  | .bvar i => i < k
  | .atom _ => True
  | .one => True
  | .top => True
  | .zero => True
  | .tensor B C => lcAt k B ∧ lcAt k C
  | .with_ B C => lcAt k B ∧ lcAt k C
  | .oplus B C => lcAt k B ∧ lcAt k C
  | .lolli B C => lcAt k B ∧ lcAt k C
  | .mu B => lcAt (k + 1) B
  | .nu B => lcAt (k + 1) B

/-- Polarity of free variable `x` in a raw formula: `polarityVar x true B` means all free
occurrences of `x` in `B` are positive; `polarityVar x false B` means all free occurrences of `x`
in `B` are negative. -/
def polarityVar (x : V) (p : Bool) : MuRawFormula V A → Prop
  | .fvar y => p = true ∨ y ≠ x
  | .bvar _ => True
  | .atom _ => True
  | .one => True
  | .top => True
  | .zero => True
  | .tensor B C => polarityVar x p B ∧ polarityVar x p C
  | .with_ B C => polarityVar x p B ∧ polarityVar x p C
  | .oplus B C => polarityVar x p B ∧ polarityVar x p C
  | .lolli B C => polarityVar x (!p) B ∧ polarityVar x p C
  | .mu B => polarityVar x p B
  | .nu B => polarityVar x p B

/-- Polarity of bound de Bruijn index `k` in a raw formula: `polarityBVar k true B` means index
`k` occurs only positively in `B`; `polarityBVar k false B` means only negatively. -/
def polarityBVar (k : ℕ) (p : Bool) : MuRawFormula V A → Prop
  | .fvar _ => True
  | .bvar i => p = true ∨ i ≠ k
  | .atom _ => True
  | .one => True
  | .top => True
  | .zero => True
  | .tensor B C => polarityBVar k p B ∧ polarityBVar k p C
  | .with_ B C => polarityBVar k p B ∧ polarityBVar k p C
  | .oplus B C => polarityBVar k p B ∧ polarityBVar k p C
  | .lolli B C => polarityBVar k (!p) B ∧ polarityBVar k p C
  | .mu B => polarityBVar (k + 1) p B
  | .nu B => polarityBVar (k + 1) p B

/-- Positivity well-formedness: every `μ` and `ν` subformula binds index `0` positively. -/
def posWF : MuRawFormula V A → Prop
  | .fvar _ => True
  | .bvar _ => True
  | .atom _ => True
  | .one => True
  | .top => True
  | .zero => True
  | .tensor B C => posWF B ∧ posWF C
  | .with_ B C => posWF B ∧ posWF C
  | .oplus B C => posWF B ∧ posWF C
  | .lolli B C => posWF B ∧ posWF C
  | .mu B => polarityBVar 0 true B ∧ posWF B
  | .nu B => polarityBVar 0 true B ∧ posWF B

/-- Full well-formedness of a `μIMALL` raw formula: locally closed and positively well-formed. -/
def IsWF (B : MuRawFormula V A) : Prop :=
  lcAt 0 B ∧ posWF B

@[simp, grind =] theorem size_fvar (x : V) : (fvar x : MuRawFormula V A).size = 1 := rfl
@[simp, grind =] theorem size_bvar (i : ℕ) : (bvar i : MuRawFormula V A).size = 1 := rfl
@[simp, grind =] theorem size_atom (a : A) : (atom a : MuRawFormula V A).size = 1 := rfl
@[simp, grind =] theorem size_one : (one : MuRawFormula V A).size = 1 := rfl
@[simp, grind =] theorem size_top : (top : MuRawFormula V A).size = 1 := rfl
@[simp, grind =] theorem size_zero : (zero : MuRawFormula V A).size = 1 := rfl
@[simp, grind =] theorem size_tensor (B C : MuRawFormula V A) :
    (B.tensor C).size = 1 + B.size + C.size := rfl
@[simp, grind =] theorem size_with (B C : MuRawFormula V A) :
    (B.with_ C).size = 1 + B.size + C.size := rfl
@[simp, grind =] theorem size_oplus (B C : MuRawFormula V A) :
    (B.oplus C).size = 1 + B.size + C.size := rfl
@[simp, grind =] theorem size_lolli (B C : MuRawFormula V A) :
    (B.lolli C).size = 1 + B.size + C.size := rfl
@[simp, grind =] theorem size_mu (B : MuRawFormula V A) : B.mu.size = 1 + B.size := rfl
@[simp, grind =] theorem size_nu (B : MuRawFormula V A) : B.nu.size = 1 + B.size := rfl

@[simp, grind =] theorem closeVar_fvar [DecidableEq V] (k : ℕ) (x y : V) :
    (fvar y : MuRawFormula V A).closeVar k x = if y = x then .bvar k else .fvar y := rfl
@[simp, grind =] theorem closeVar_bvar [DecidableEq V] (k i : ℕ) (x : V) :
    (bvar i : MuRawFormula V A).closeVar k x = .bvar i := rfl
@[simp, grind =] theorem closeVar_atom [DecidableEq V] (k : ℕ) (x : V) (a : A) :
    (atom a : MuRawFormula V A).closeVar k x = .atom a := rfl
@[simp, grind =] theorem closeVar_one [DecidableEq V] (k : ℕ) (x : V) :
    (one : MuRawFormula V A).closeVar k x = .one := rfl
@[simp, grind =] theorem closeVar_top [DecidableEq V] (k : ℕ) (x : V) :
    (top : MuRawFormula V A).closeVar k x = .top := rfl
@[simp, grind =] theorem closeVar_zero [DecidableEq V] (k : ℕ) (x : V) :
    (zero : MuRawFormula V A).closeVar k x = .zero := rfl
@[simp, grind =] theorem closeVar_tensor [DecidableEq V] (k : ℕ) (x : V) (B C : MuRawFormula V A) :
    (B.tensor C).closeVar k x = (B.closeVar k x).tensor (C.closeVar k x) := rfl
@[simp, grind =] theorem closeVar_with [DecidableEq V] (k : ℕ) (x : V) (B C : MuRawFormula V A) :
    (B.with_ C).closeVar k x = (B.closeVar k x).with_ (C.closeVar k x) := rfl
@[simp, grind =] theorem closeVar_oplus [DecidableEq V] (k : ℕ) (x : V) (B C : MuRawFormula V A) :
    (B.oplus C).closeVar k x = (B.closeVar k x).oplus (C.closeVar k x) := rfl
@[simp, grind =] theorem closeVar_lolli [DecidableEq V] (k : ℕ) (x : V) (B C : MuRawFormula V A) :
    (B.lolli C).closeVar k x = (B.closeVar k x).lolli (C.closeVar k x) := rfl
@[simp, grind =] theorem closeVar_mu [DecidableEq V] (k : ℕ) (x : V) (B : MuRawFormula V A) :
    B.mu.closeVar k x = (B.closeVar (k + 1) x).mu := rfl
@[simp, grind =] theorem closeVar_nu [DecidableEq V] (k : ℕ) (x : V) (B : MuRawFormula V A) :
    B.nu.closeVar k x = (B.closeVar (k + 1) x).nu := rfl

@[simp, grind =] theorem freeVars_fvar [DecidableEq V] (x : V) :
    (fvar x : MuRawFormula V A).freeVars = {x} := rfl
@[simp, grind =] theorem psubst_fvar (σ : V → MuRawFormula V A) (x : V) :
    (fvar x : MuRawFormula V A).psubst σ = σ x := rfl
@[simp, grind =] theorem psubst_bvar (σ : V → MuRawFormula V A) (i : ℕ) :
    (bvar i : MuRawFormula V A).psubst σ = .bvar i := rfl
@[simp, grind =] theorem psubst_atom_raw (σ : V → MuRawFormula V A) (a : A) :
    (atom a : MuRawFormula V A).psubst σ = .atom a := rfl
@[simp, grind =] theorem psubst_one_raw (σ : V → MuRawFormula V A) :
    (one : MuRawFormula V A).psubst σ = .one := rfl
@[simp, grind =] theorem psubst_top_raw (σ : V → MuRawFormula V A) :
    (top : MuRawFormula V A).psubst σ = .top := rfl
@[simp, grind =] theorem psubst_zero_raw (σ : V → MuRawFormula V A) :
    (zero : MuRawFormula V A).psubst σ = .zero := rfl
@[simp, grind =] theorem psubst_tensor_raw (σ : V → MuRawFormula V A) (B C : MuRawFormula V A) :
    (B.tensor C).psubst σ = (B.psubst σ).tensor (C.psubst σ) := rfl
@[simp, grind =] theorem psubst_with_raw (σ : V → MuRawFormula V A) (B C : MuRawFormula V A) :
    (B.with_ C).psubst σ = (B.psubst σ).with_ (C.psubst σ) := rfl
@[simp, grind =] theorem psubst_oplus_raw (σ : V → MuRawFormula V A) (B C : MuRawFormula V A) :
    (B.oplus C).psubst σ = (B.psubst σ).oplus (C.psubst σ) := rfl
@[simp, grind =] theorem psubst_lolli_raw (σ : V → MuRawFormula V A) (B C : MuRawFormula V A) :
    (B.lolli C).psubst σ = (B.psubst σ).lolli (C.psubst σ) := rfl
@[simp, grind =] theorem psubst_mu_raw (σ : V → MuRawFormula V A) (B : MuRawFormula V A) :
    B.mu.psubst σ = (B.psubst σ).mu := rfl
@[simp, grind =] theorem psubst_nu_raw (σ : V → MuRawFormula V A) (B : MuRawFormula V A) :
    B.nu.psubst σ = (B.psubst σ).nu := rfl

@[simp, grind =] theorem polarityVar_fvar (x y : V) (p : Bool) :
    (fvar y : MuRawFormula V A).polarityVar x p ↔ (p = true ∨ y ≠ x) := Iff.rfl

/-! #### Metatheory of locally nameless operations -/

theorem size_openBVar_fvar (k : ℕ) (x : V) :
    ∀ B : MuRawFormula V A, size (openBVar k (.fvar x) B) = size B
  | .fvar _ => rfl
  | .bvar _ => by simp only [openBVar]; split <;> rfl
  | .atom _ => rfl
  | .one => rfl
  | .top => rfl
  | .zero => rfl
  | .tensor B C => by simp [openBVar, size, size_openBVar_fvar _ _ B, size_openBVar_fvar _ _ C]
  | .with_ B C => by simp [openBVar, size, size_openBVar_fvar _ _ B, size_openBVar_fvar _ _ C]
  | .oplus B C => by simp [openBVar, size, size_openBVar_fvar _ _ B, size_openBVar_fvar _ _ C]
  | .lolli B C => by simp [openBVar, size, size_openBVar_fvar _ _ B, size_openBVar_fvar _ _ C]
  | .mu B => by simp [openBVar, size, size_openBVar_fvar _ _ B]
  | .nu B => by simp [openBVar, size, size_openBVar_fvar _ _ B]

theorem size_closeVar [DecidableEq V] (k : ℕ) (x : V) :
    ∀ B : MuRawFormula V A, size (closeVar k x B) = size B
  | .fvar _ => by simp only [closeVar]; split <;> rfl
  | .bvar _ => rfl
  | .atom _ => rfl
  | .one => rfl
  | .top => rfl
  | .zero => rfl
  | .tensor B C => by simp [closeVar, size, size_closeVar _ _ B, size_closeVar _ _ C]
  | .with_ B C => by simp [closeVar, size, size_closeVar _ _ B, size_closeVar _ _ C]
  | .oplus B C => by simp [closeVar, size, size_closeVar _ _ B, size_closeVar _ _ C]
  | .lolli B C => by simp [closeVar, size, size_closeVar _ _ B, size_closeVar _ _ C]
  | .mu B => by simp [closeVar, size, size_closeVar _ _ B]
  | .nu B => by simp [closeVar, size, size_closeVar _ _ B]

theorem lcAt_mono {k m : ℕ} (hkm : k ≤ m) :
    ∀ {B : MuRawFormula V A}, lcAt k B → lcAt m B
  | .fvar _, _ => trivial
  | .bvar _, h => lt_of_lt_of_le h hkm
  | .atom _, _ => trivial
  | .one, _ => trivial
  | .top, _ => trivial
  | .zero, _ => trivial
  | .tensor _ _, ⟨h₁, h₂⟩ => ⟨lcAt_mono hkm h₁, lcAt_mono hkm h₂⟩
  | .with_ _ _, ⟨h₁, h₂⟩ => ⟨lcAt_mono hkm h₁, lcAt_mono hkm h₂⟩
  | .oplus _ _, ⟨h₁, h₂⟩ => ⟨lcAt_mono hkm h₁, lcAt_mono hkm h₂⟩
  | .lolli _ _, ⟨h₁, h₂⟩ => ⟨lcAt_mono hkm h₁, lcAt_mono hkm h₂⟩
  | .mu _, h => lcAt_mono (Nat.add_le_add_right hkm 1) h
  | .nu _, h => lcAt_mono (Nat.add_le_add_right hkm 1) h

theorem openBVar_eq_self_of_lcAt {u : MuRawFormula V A} :
    ∀ {B : MuRawFormula V A} {k : ℕ}, lcAt k B → openBVar k u B = B
  | .fvar _, _, _ => rfl
  | .bvar _, _, hi => by simp [openBVar, Nat.ne_of_lt hi]
  | .atom _, _, _ => rfl
  | .one, _, _ => rfl
  | .top, _, _ => rfl
  | .zero, _, _ => rfl
  | .tensor _ _, _, ⟨h₁, h₂⟩ => by
    simp [openBVar, openBVar_eq_self_of_lcAt h₁, openBVar_eq_self_of_lcAt h₂]
  | .with_ _ _, _, ⟨h₁, h₂⟩ => by
    simp [openBVar, openBVar_eq_self_of_lcAt h₁, openBVar_eq_self_of_lcAt h₂]
  | .oplus _ _, _, ⟨h₁, h₂⟩ => by
    simp [openBVar, openBVar_eq_self_of_lcAt h₁, openBVar_eq_self_of_lcAt h₂]
  | .lolli _ _, _, ⟨h₁, h₂⟩ => by
    simp [openBVar, openBVar_eq_self_of_lcAt h₁, openBVar_eq_self_of_lcAt h₂]
  | .mu B, k, h => congrArg MuRawFormula.mu (openBVar_eq_self_of_lcAt (B := B) (k := k + 1) h)
  | .nu B, k, h => congrArg MuRawFormula.nu (openBVar_eq_self_of_lcAt (B := B) (k := k + 1) h)

theorem closeVar_eq_self_of_notMem [DecidableEq V] {x : V} :
    ∀ {B : MuRawFormula V A} {k : ℕ}, x ∉ freeVars B → closeVar k x B = B
  | .fvar y, _, hy => by
    have hyx : y ≠ x := Ne.symm (by simpa [freeVars] using hy)
    simp [closeVar, hyx]
  | .bvar _, _, _ => rfl
  | .atom _, _, _ => rfl
  | .one, _, _ => rfl
  | .top, _, _ => rfl
  | .zero, _, _ => rfl
  | .tensor B C, k, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    simp [closeVar, closeVar_eq_self_of_notMem (k := k) h.1,
      closeVar_eq_self_of_notMem (k := k) h.2]
  | .with_ B C, k, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    simp [closeVar, closeVar_eq_self_of_notMem (k := k) h.1,
      closeVar_eq_self_of_notMem (k := k) h.2]
  | .oplus B C, k, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    simp [closeVar, closeVar_eq_self_of_notMem (k := k) h.1,
      closeVar_eq_self_of_notMem (k := k) h.2]
  | .lolli B C, k, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    simp [closeVar, closeVar_eq_self_of_notMem (k := k) h.1,
      closeVar_eq_self_of_notMem (k := k) h.2]
  | .mu B, k, h => congrArg MuRawFormula.mu (closeVar_eq_self_of_notMem (B := B) (k := k + 1) h)
  | .nu B, k, h => congrArg MuRawFormula.nu (closeVar_eq_self_of_notMem (B := B) (k := k + 1) h)

theorem lcAt_closeVar [DecidableEq V] (k : ℕ) (x : V) :
    ∀ {B : MuRawFormula V A}, lcAt k B → lcAt (k + 1) (closeVar k x B)
  | .fvar _, _ => by
    simp only [closeVar]
    split
    · exact Nat.lt_succ_self k
    · trivial
  | .bvar _, hi => Nat.lt_succ_of_lt hi
  | .atom _, _ => trivial
  | .one, _ => trivial
  | .top, _ => trivial
  | .zero, _ => trivial
  | .tensor _ _, ⟨h₁, h₂⟩ => ⟨lcAt_closeVar k x h₁, lcAt_closeVar k x h₂⟩
  | .with_ _ _, ⟨h₁, h₂⟩ => ⟨lcAt_closeVar k x h₁, lcAt_closeVar k x h₂⟩
  | .oplus _ _, ⟨h₁, h₂⟩ => ⟨lcAt_closeVar k x h₁, lcAt_closeVar k x h₂⟩
  | .lolli _ _, ⟨h₁, h₂⟩ => ⟨lcAt_closeVar k x h₁, lcAt_closeVar k x h₂⟩
  | .mu _, h => lcAt_closeVar (k + 1) x h
  | .nu _, h => lcAt_closeVar (k + 1) x h

theorem lcAt_openBVar {u : MuRawFormula V A} (hu : lcAt 0 u) :
    ∀ {B : MuRawFormula V A} {k : ℕ}, lcAt (k + 1) B → lcAt k (openBVar k u B)
  | .fvar _, _, _ => trivial
  | .bvar _, k, hi => by
    simp only [openBVar]
    split
    · exact lcAt_mono (Nat.zero_le k) hu
    · rename_i hne
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne
  | .atom _, _, _ => trivial
  | .one, _, _ => trivial
  | .top, _, _ => trivial
  | .zero, _, _ => trivial
  | .tensor _ _, _, ⟨h₁, h₂⟩ => ⟨lcAt_openBVar hu h₁, lcAt_openBVar hu h₂⟩
  | .with_ _ _, _, ⟨h₁, h₂⟩ => ⟨lcAt_openBVar hu h₁, lcAt_openBVar hu h₂⟩
  | .oplus _ _, _, ⟨h₁, h₂⟩ => ⟨lcAt_openBVar hu h₁, lcAt_openBVar hu h₂⟩
  | .lolli _ _, _, ⟨h₁, h₂⟩ => ⟨lcAt_openBVar hu h₁, lcAt_openBVar hu h₂⟩
  | .mu B, k, h => lcAt_openBVar (B := B) (k := k + 1) hu h
  | .nu B, k, h => lcAt_openBVar (B := B) (k := k + 1) hu h

theorem lcAt_psubst {σ : V → MuRawFormula V A} (hσ : ∀ x, lcAt 0 (σ x)) :
    ∀ {B : MuRawFormula V A} {k : ℕ}, lcAt k B → lcAt k (psubst σ B)
  | .fvar x, k, _ => lcAt_mono (Nat.zero_le k) (hσ x)
  | .bvar _, _, hi => hi
  | .atom _, _, _ => trivial
  | .one, _, _ => trivial
  | .top, _, _ => trivial
  | .zero, _, _ => trivial
  | .tensor _ _, _, ⟨h₁, h₂⟩ => ⟨lcAt_psubst hσ h₁, lcAt_psubst hσ h₂⟩
  | .with_ _ _, _, ⟨h₁, h₂⟩ => ⟨lcAt_psubst hσ h₁, lcAt_psubst hσ h₂⟩
  | .oplus _ _, _, ⟨h₁, h₂⟩ => ⟨lcAt_psubst hσ h₁, lcAt_psubst hσ h₂⟩
  | .lolli _ _, _, ⟨h₁, h₂⟩ => ⟨lcAt_psubst hσ h₁, lcAt_psubst hσ h₂⟩
  | .mu B, k, h => lcAt_psubst (B := B) (k := k + 1) hσ h
  | .nu B, k, h => lcAt_psubst (B := B) (k := k + 1) hσ h

theorem openBVar_closeVar_eq [DecidableEq V] (x : V) :
    ∀ {B : MuRawFormula V A} (k : ℕ), lcAt k B → openBVar k (.fvar x) (closeVar k x B) = B
  | .fvar y, _, _ => by
    simp only [closeVar]
    split
    · rename_i hyx; subst hyx; simp [openBVar]
    · simp [openBVar]
  | .bvar _, _, hi => by simp [closeVar, openBVar, Nat.ne_of_lt hi]
  | .atom _, _, _ => rfl
  | .one, _, _ => rfl
  | .top, _, _ => rfl
  | .zero, _, _ => rfl
  | .tensor _ _, k, ⟨h₁, h₂⟩ => by
    simp [closeVar, openBVar, openBVar_closeVar_eq x k h₁, openBVar_closeVar_eq x k h₂]
  | .with_ _ _, k, ⟨h₁, h₂⟩ => by
    simp [closeVar, openBVar, openBVar_closeVar_eq x k h₁, openBVar_closeVar_eq x k h₂]
  | .oplus _ _, k, ⟨h₁, h₂⟩ => by
    simp [closeVar, openBVar, openBVar_closeVar_eq x k h₁, openBVar_closeVar_eq x k h₂]
  | .lolli _ _, k, ⟨h₁, h₂⟩ => by
    simp [closeVar, openBVar, openBVar_closeVar_eq x k h₁, openBVar_closeVar_eq x k h₂]
  | .mu B, k, h => congrArg MuRawFormula.mu (openBVar_closeVar_eq (B := B) x (k + 1) h)
  | .nu B, k, h => congrArg MuRawFormula.nu (openBVar_closeVar_eq (B := B) x (k + 1) h)

theorem closeVar_openBVar_eq [DecidableEq V] (x : V) :
    ∀ {B : MuRawFormula V A} (k : ℕ), x ∉ freeVars B → closeVar k x (openBVar k (.fvar x) B) = B
  | .fvar y, _, hy => by
    have hyx : y ≠ x := Ne.symm (by simpa [freeVars] using hy)
    simp [openBVar, hyx]
  | .bvar _, _, _ => by
    simp only [openBVar]
    split
    · rename_i hik; subst hik; simp [closeVar]
    · simp [closeVar]
  | .atom _, _, _ => rfl
  | .one, _, _ => rfl
  | .top, _, _ => rfl
  | .zero, _, _ => rfl
  | .tensor B C, k, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    simp [openBVar, closeVar_openBVar_eq x k h.1, closeVar_openBVar_eq x k h.2]
  | .with_ B C, k, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    simp [openBVar, closeVar_openBVar_eq x k h.1, closeVar_openBVar_eq x k h.2]
  | .oplus B C, k, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    simp [openBVar, closeVar_openBVar_eq x k h.1, closeVar_openBVar_eq x k h.2]
  | .lolli B C, k, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    simp [openBVar, closeVar_openBVar_eq x k h.1, closeVar_openBVar_eq x k h.2]
  | .mu B, k, h => congrArg MuRawFormula.mu (closeVar_openBVar_eq (B := B) x (k + 1) h)
  | .nu B, k, h => congrArg MuRawFormula.nu (closeVar_openBVar_eq (B := B) x (k + 1) h)

theorem openBVar_closeVar_eq_psubst [DecidableEq V] (k : ℕ) (x : V) (u : MuRawFormula V A) :
    ∀ {B : MuRawFormula V A}, lcAt k B →
      openBVar k u (closeVar k x B) = psubst (fun y ↦ if y = x then u else .fvar y) B
  | .fvar _, _ => by simp only [closeVar, psubst]; split <;> simp [openBVar]
  | .bvar _, hi => by simp [closeVar, psubst, openBVar, Nat.ne_of_lt hi]
  | .atom _, _ => rfl
  | .one, _ => rfl
  | .top, _ => rfl
  | .zero, _ => rfl
  | .tensor _ _, ⟨h₁, h₂⟩ => by
    simp [closeVar, openBVar, psubst, openBVar_closeVar_eq_psubst k x u h₁,
      openBVar_closeVar_eq_psubst k x u h₂]
  | .with_ _ _, ⟨h₁, h₂⟩ => by
    simp [closeVar, openBVar, psubst, openBVar_closeVar_eq_psubst k x u h₁,
      openBVar_closeVar_eq_psubst k x u h₂]
  | .oplus _ _, ⟨h₁, h₂⟩ => by
    simp [closeVar, openBVar, psubst, openBVar_closeVar_eq_psubst k x u h₁,
      openBVar_closeVar_eq_psubst k x u h₂]
  | .lolli _ _, ⟨h₁, h₂⟩ => by
    simp [closeVar, openBVar, psubst, openBVar_closeVar_eq_psubst k x u h₁,
      openBVar_closeVar_eq_psubst k x u h₂]
  | .mu _, h => by
    simp [closeVar, openBVar, psubst, openBVar_closeVar_eq_psubst (k + 1) x u h]
  | .nu _, h => by
    simp [closeVar, openBVar, psubst, openBVar_closeVar_eq_psubst (k + 1) x u h]

theorem psubst_openBVar (k : ℕ) (u : MuRawFormula V A) (σ : V → MuRawFormula V A)
    (hσ : ∀ y, lcAt 0 (σ y)) :
    ∀ B : MuRawFormula V A, psubst σ (openBVar k u B) = openBVar k (psubst σ u) (psubst σ B)
  | .fvar x => by
    simp [openBVar, psubst, openBVar_eq_self_of_lcAt (lcAt_mono (Nat.zero_le k) (hσ x))]
  | .bvar _ => by simp only [openBVar]; split <;> simp [psubst, openBVar, *]
  | .atom _ => rfl
  | .one => rfl
  | .top => rfl
  | .zero => rfl
  | .tensor B C => by
    simp [openBVar, psubst, psubst_openBVar k u σ hσ B, psubst_openBVar k u σ hσ C]
  | .with_ B C => by
    simp [openBVar, psubst, psubst_openBVar k u σ hσ B, psubst_openBVar k u σ hσ C]
  | .oplus B C => by
    simp [openBVar, psubst, psubst_openBVar k u σ hσ B, psubst_openBVar k u σ hσ C]
  | .lolli B C => by
    simp [openBVar, psubst, psubst_openBVar k u σ hσ B, psubst_openBVar k u σ hσ C]
  | .mu B => by simp [openBVar, psubst, psubst_openBVar (k + 1) u σ hσ B]
  | .nu B => by simp [openBVar, psubst, psubst_openBVar (k + 1) u σ hσ B]

theorem psubst_closeVar [DecidableEq V] (k : ℕ) (x : V) (σ : V → MuRawFormula V A)
    (hxσ : σ x = .fvar x) (hnot : ∀ y, y ≠ x → x ∉ freeVars (σ y)) :
    ∀ B : MuRawFormula V A, psubst σ (closeVar k x B) = closeVar k x (psubst σ B)
  | .fvar y => by
    by_cases hyx : y = x
    · subst hyx; simp [closeVar, psubst, hxσ]
    · simp [closeVar, psubst, hyx, closeVar_eq_self_of_notMem (hnot y hyx)]
  | .bvar _ => rfl
  | .atom _ => rfl
  | .one => rfl
  | .top => rfl
  | .zero => rfl
  | .tensor B C => by
    simp [closeVar, psubst, psubst_closeVar k x σ hxσ hnot B, psubst_closeVar k x σ hxσ hnot C]
  | .with_ B C => by
    simp [closeVar, psubst, psubst_closeVar k x σ hxσ hnot B, psubst_closeVar k x σ hxσ hnot C]
  | .oplus B C => by
    simp [closeVar, psubst, psubst_closeVar k x σ hxσ hnot B, psubst_closeVar k x σ hxσ hnot C]
  | .lolli B C => by
    simp [closeVar, psubst, psubst_closeVar k x σ hxσ hnot B, psubst_closeVar k x σ hxσ hnot C]
  | .mu B => by simp [closeVar, psubst, psubst_closeVar (k + 1) x σ hxσ hnot B]
  | .nu B => by simp [closeVar, psubst, psubst_closeVar (k + 1) x σ hxσ hnot B]

theorem psubst_id : ∀ B : MuRawFormula V A, psubst .fvar B = B
  | .fvar _ => rfl
  | .bvar _ => rfl
  | .atom _ => rfl
  | .one => rfl
  | .top => rfl
  | .zero => rfl
  | .tensor B C => by simp [psubst, psubst_id B, psubst_id C]
  | .with_ B C => by simp [psubst, psubst_id B, psubst_id C]
  | .oplus B C => by simp [psubst, psubst_id B, psubst_id C]
  | .lolli B C => by simp [psubst, psubst_id B, psubst_id C]
  | .mu B => by simp [psubst, psubst_id B]
  | .nu B => by simp [psubst, psubst_id B]

theorem psubst_psubst (σ τ : V → MuRawFormula V A) :
    ∀ B : MuRawFormula V A, psubst τ (psubst σ B) = psubst (fun x ↦ psubst τ (σ x)) B
  | .fvar _ => rfl
  | .bvar _ => rfl
  | .atom _ => rfl
  | .one => rfl
  | .top => rfl
  | .zero => rfl
  | .tensor B C => by simp [psubst, psubst_psubst σ τ B, psubst_psubst σ τ C]
  | .with_ B C => by simp [psubst, psubst_psubst σ τ B, psubst_psubst σ τ C]
  | .oplus B C => by simp [psubst, psubst_psubst σ τ B, psubst_psubst σ τ C]
  | .lolli B C => by simp [psubst, psubst_psubst σ τ B, psubst_psubst σ τ C]
  | .mu B => by simp [psubst, psubst_psubst σ τ B]
  | .nu B => by simp [psubst, psubst_psubst σ τ B]

theorem psubst_congr_on_freeVars [DecidableEq V] {σ τ : V → MuRawFormula V A} :
    ∀ {B : MuRawFormula V A}, (∀ x ∈ freeVars B, σ x = τ x) → psubst σ B = psubst τ B
  | .fvar x, h => h x (by simp [freeVars])
  | .bvar _, _ => rfl
  | .atom _, _ => rfl
  | .one, _ => rfl
  | .top, _ => rfl
  | .zero, _ => rfl
  | .tensor B C, h => by
    have h₁ : psubst σ B = psubst τ B :=
      psubst_congr_on_freeVars fun x hx ↦ h x (by simp [freeVars, hx])
    have h₂ : psubst σ C = psubst τ C :=
      psubst_congr_on_freeVars fun x hx ↦ h x (by simp [freeVars, hx])
    simp [psubst, h₁, h₂]
  | .with_ B C, h => by
    have h₁ : psubst σ B = psubst τ B :=
      psubst_congr_on_freeVars fun x hx ↦ h x (by simp [freeVars, hx])
    have h₂ : psubst σ C = psubst τ C :=
      psubst_congr_on_freeVars fun x hx ↦ h x (by simp [freeVars, hx])
    simp [psubst, h₁, h₂]
  | .oplus B C, h => by
    have h₁ : psubst σ B = psubst τ B :=
      psubst_congr_on_freeVars fun x hx ↦ h x (by simp [freeVars, hx])
    have h₂ : psubst σ C = psubst τ C :=
      psubst_congr_on_freeVars fun x hx ↦ h x (by simp [freeVars, hx])
    simp [psubst, h₁, h₂]
  | .lolli B C, h => by
    have h₁ : psubst σ B = psubst τ B :=
      psubst_congr_on_freeVars fun x hx ↦ h x (by simp [freeVars, hx])
    have h₂ : psubst σ C = psubst τ C :=
      psubst_congr_on_freeVars fun x hx ↦ h x (by simp [freeVars, hx])
    simp [psubst, h₁, h₂]
  | .mu B, h => by
    have h₁ : psubst σ B = psubst τ B := psubst_congr_on_freeVars h
    simp [psubst, h₁]
  | .nu B, h => by
    have h₁ : psubst σ B = psubst τ B := psubst_congr_on_freeVars h
    simp [psubst, h₁]

/-! #### Polarity preservation under opening, closing, and parallel substitution -/

theorem polarityVar_of_notMem_freeVars [DecidableEq V] (x : V) :
    ∀ {B : MuRawFormula V A} (p : Bool), x ∉ freeVars B → polarityVar x p B
  | .fvar y, _, hy => Or.inr (Ne.symm (by simpa [freeVars] using hy))
  | .bvar _, _, _ => trivial
  | .atom _, _, _ => trivial
  | .one, _, _ => trivial
  | .top, _, _ => trivial
  | .zero, _, _ => trivial
  | .tensor B C, p, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    exact ⟨polarityVar_of_notMem_freeVars x p h.1, polarityVar_of_notMem_freeVars x p h.2⟩
  | .with_ B C, p, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    exact ⟨polarityVar_of_notMem_freeVars x p h.1, polarityVar_of_notMem_freeVars x p h.2⟩
  | .oplus B C, p, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    exact ⟨polarityVar_of_notMem_freeVars x p h.1, polarityVar_of_notMem_freeVars x p h.2⟩
  | .lolli B C, p, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    exact ⟨polarityVar_of_notMem_freeVars x (!p) h.1, polarityVar_of_notMem_freeVars x p h.2⟩
  | .mu B, p, h => polarityVar_of_notMem_freeVars (B := B) x p h
  | .nu B, p, h => polarityVar_of_notMem_freeVars (B := B) x p h

theorem polarityBVar_of_lcAt :
    ∀ {B : MuRawFormula V A} {k m : ℕ} (p : Bool), lcAt m B → m ≤ k → polarityBVar k p B
  | .fvar _, _, _, _, _, _ => trivial
  | .bvar _, _, _, _, hi, hmk => Or.inr (Nat.ne_of_lt (lt_of_lt_of_le hi hmk))
  | .atom _, _, _, _, _, _ => trivial
  | .one, _, _, _, _, _ => trivial
  | .top, _, _, _, _, _ => trivial
  | .zero, _, _, _, _, _ => trivial
  | .tensor _ _, _, _, p, ⟨h₁, h₂⟩, hmk =>
    ⟨polarityBVar_of_lcAt p h₁ hmk, polarityBVar_of_lcAt p h₂ hmk⟩
  | .with_ _ _, _, _, p, ⟨h₁, h₂⟩, hmk =>
    ⟨polarityBVar_of_lcAt p h₁ hmk, polarityBVar_of_lcAt p h₂ hmk⟩
  | .oplus _ _, _, _, p, ⟨h₁, h₂⟩, hmk =>
    ⟨polarityBVar_of_lcAt p h₁ hmk, polarityBVar_of_lcAt p h₂ hmk⟩
  | .lolli _ _, _, _, p, ⟨h₁, h₂⟩, hmk =>
    ⟨polarityBVar_of_lcAt (!p) h₁ hmk, polarityBVar_of_lcAt p h₂ hmk⟩
  | .mu B, _, _, p, h, hmk =>
    polarityBVar_of_lcAt (B := B) p h (Nat.add_le_add_right hmk 1)
  | .nu B, _, _, p, h, hmk =>
    polarityBVar_of_lcAt (B := B) p h (Nat.add_le_add_right hmk 1)

theorem polarityBVar_closeVar_eq_iff [DecidableEq V] (x : V) :
    ∀ {B : MuRawFormula V A} (k : ℕ) (p : Bool),
      lcAt k B → (polarityBVar k p (closeVar k x B) ↔ polarityVar x p B)
  | .fvar y, k, p, _ => by
    by_cases hyx : y = x
    · subst hyx; simp [closeVar, polarityBVar, polarityVar]
    · simp [closeVar, hyx, polarityBVar, polarityVar]
  | .bvar i, k, p, hi => by
    simp [closeVar, polarityBVar, polarityVar, Nat.ne_of_lt hi]
  | .atom _, _, _, _ => Iff.rfl
  | .one, _, _, _ => Iff.rfl
  | .top, _, _, _ => Iff.rfl
  | .zero, _, _, _ => Iff.rfl
  | .tensor _ _, k, p, ⟨h₁, h₂⟩ =>
    and_congr (polarityBVar_closeVar_eq_iff x k p h₁) (polarityBVar_closeVar_eq_iff x k p h₂)
  | .with_ _ _, k, p, ⟨h₁, h₂⟩ =>
    and_congr (polarityBVar_closeVar_eq_iff x k p h₁) (polarityBVar_closeVar_eq_iff x k p h₂)
  | .oplus _ _, k, p, ⟨h₁, h₂⟩ =>
    and_congr (polarityBVar_closeVar_eq_iff x k p h₁) (polarityBVar_closeVar_eq_iff x k p h₂)
  | .lolli _ _, k, p, ⟨h₁, h₂⟩ =>
    and_congr (polarityBVar_closeVar_eq_iff x k (!p) h₁) (polarityBVar_closeVar_eq_iff x k p h₂)
  | .mu B, k, p, h => polarityBVar_closeVar_eq_iff (B := B) x (k + 1) p h
  | .nu B, k, p, h => polarityBVar_closeVar_eq_iff (B := B) x (k + 1) p h

theorem polarityBVar_closeVar_ne [DecidableEq V] (x : V) :
    ∀ {B : MuRawFormula V A} {k m : ℕ} (p : Bool),
      m ≠ k → (polarityBVar m p (closeVar k x B) ↔ polarityBVar m p B)
  | .fvar y, k, m, p, hmk => by
    by_cases hyx : y = x
    · subst hyx; simp [closeVar, polarityBVar, hmk.symm]
    · simp [closeVar, hyx, polarityBVar]
  | .bvar _, _, _, _, _ => Iff.rfl
  | .atom _, _, _, _, _ => Iff.rfl
  | .one, _, _, _, _ => Iff.rfl
  | .top, _, _, _, _ => Iff.rfl
  | .zero, _, _, _, _ => Iff.rfl
  | .tensor _ _, _, _, p, hmk =>
    and_congr (polarityBVar_closeVar_ne x p hmk) (polarityBVar_closeVar_ne x p hmk)
  | .with_ _ _, _, _, p, hmk =>
    and_congr (polarityBVar_closeVar_ne x p hmk) (polarityBVar_closeVar_ne x p hmk)
  | .oplus _ _, _, _, p, hmk =>
    and_congr (polarityBVar_closeVar_ne x p hmk) (polarityBVar_closeVar_ne x p hmk)
  | .lolli _ _, _, _, p, hmk =>
    and_congr (polarityBVar_closeVar_ne x (!p) hmk) (polarityBVar_closeVar_ne x p hmk)
  | .mu B, k, m, p, hmk =>
    polarityBVar_closeVar_ne (B := B) x (k := k + 1) (m := m + 1) p (by omega)
  | .nu B, k, m, p, hmk =>
    polarityBVar_closeVar_ne (B := B) x (k := k + 1) (m := m + 1) p (by omega)

theorem polarityVar_openBVar_fvar_eq_iff [DecidableEq V] (x : V) :
    ∀ {B : MuRawFormula V A} (k : ℕ) (p : Bool),
      x ∉ freeVars B → (polarityVar x p (openBVar k (.fvar x) B) ↔ polarityBVar k p B)
  | .fvar y, _, _, hy => by
    have hyx : y ≠ x := Ne.symm (by simpa [freeVars] using hy)
    simp [openBVar, polarityBVar, hyx]
  | .bvar i, k, p, _ => by
    by_cases hik : i = k
    · subst hik; simp [openBVar, polarityBVar]
    · simp [openBVar, hik, polarityVar, polarityBVar]
  | .atom _, _, _, _ => Iff.rfl
  | .one, _, _, _ => Iff.rfl
  | .top, _, _, _ => Iff.rfl
  | .zero, _, _, _ => Iff.rfl
  | .tensor B C, k, p, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    exact and_congr (polarityVar_openBVar_fvar_eq_iff x k p h.1)
      (polarityVar_openBVar_fvar_eq_iff x k p h.2)
  | .with_ B C, k, p, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    exact and_congr (polarityVar_openBVar_fvar_eq_iff x k p h.1)
      (polarityVar_openBVar_fvar_eq_iff x k p h.2)
  | .oplus B C, k, p, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    exact and_congr (polarityVar_openBVar_fvar_eq_iff x k p h.1)
      (polarityVar_openBVar_fvar_eq_iff x k p h.2)
  | .lolli B C, k, p, h => by
    simp only [freeVars, Finset.mem_union, not_or] at h
    exact and_congr (polarityVar_openBVar_fvar_eq_iff x k (!p) h.1)
      (polarityVar_openBVar_fvar_eq_iff x k p h.2)
  | .mu B, k, p, h => polarityVar_openBVar_fvar_eq_iff (B := B) x (k + 1) p h
  | .nu B, k, p, h => polarityVar_openBVar_fvar_eq_iff (B := B) x (k + 1) p h

theorem polarityVar_openBVar_fvar_ne {x y : V} (hxy : x ≠ y) :
    ∀ (B : MuRawFormula V A) (k : ℕ) (p : Bool),
      polarityVar x p (openBVar k (.fvar y) B) ↔ polarityVar x p B
  | .fvar _, _, _ => Iff.rfl
  | .bvar _, _, _ => by simp only [openBVar]; split <;> simp [polarityVar, hxy.symm]
  | .atom _, _, _ => Iff.rfl
  | .one, _, _ => Iff.rfl
  | .top, _, _ => Iff.rfl
  | .zero, _, _ => Iff.rfl
  | .tensor B C, k, p =>
    and_congr (polarityVar_openBVar_fvar_ne hxy B k p) (polarityVar_openBVar_fvar_ne hxy C k p)
  | .with_ B C, k, p =>
    and_congr (polarityVar_openBVar_fvar_ne hxy B k p) (polarityVar_openBVar_fvar_ne hxy C k p)
  | .oplus B C, k, p =>
    and_congr (polarityVar_openBVar_fvar_ne hxy B k p) (polarityVar_openBVar_fvar_ne hxy C k p)
  | .lolli B C, k, p =>
    and_congr (polarityVar_openBVar_fvar_ne hxy B k (!p)) (polarityVar_openBVar_fvar_ne hxy C k p)
  | .mu B, k, p => polarityVar_openBVar_fvar_ne hxy B (k + 1) p
  | .nu B, k, p => polarityVar_openBVar_fvar_ne hxy B (k + 1) p

theorem polarityBVar_openBVar_of_lcAt {u : MuRawFormula V A} (hu : lcAt 0 u) :
    ∀ {B : MuRawFormula V A} {k m : ℕ} (p : Bool),
      polarityBVar m p B → polarityBVar m p (openBVar k u B)
  | .fvar _, _, _, _, _ => trivial
  | .bvar _, _, m, p, hi => by
    simp only [openBVar]
    split
    · exact polarityBVar_of_lcAt p hu (Nat.zero_le m)
    · exact hi
  | .atom _, _, _, _, _ => trivial
  | .one, _, _, _, _ => trivial
  | .top, _, _, _, _ => trivial
  | .zero, _, _, _, _ => trivial
  | .tensor _ _, _, _, p, ⟨h₁, h₂⟩ =>
    ⟨polarityBVar_openBVar_of_lcAt hu p h₁, polarityBVar_openBVar_of_lcAt hu p h₂⟩
  | .with_ _ _, _, _, p, ⟨h₁, h₂⟩ =>
    ⟨polarityBVar_openBVar_of_lcAt hu p h₁, polarityBVar_openBVar_of_lcAt hu p h₂⟩
  | .oplus _ _, _, _, p, ⟨h₁, h₂⟩ =>
    ⟨polarityBVar_openBVar_of_lcAt hu p h₁, polarityBVar_openBVar_of_lcAt hu p h₂⟩
  | .lolli _ _, _, _, p, ⟨h₁, h₂⟩ =>
    ⟨polarityBVar_openBVar_of_lcAt hu (!p) h₁, polarityBVar_openBVar_of_lcAt hu p h₂⟩
  | .mu B, k, m, p, h =>
    polarityBVar_openBVar_of_lcAt (B := B) (k := k + 1) (m := m + 1) hu p h
  | .nu B, k, m, p, h =>
    polarityBVar_openBVar_of_lcAt (B := B) (k := k + 1) (m := m + 1) hu p h

theorem polarityBVar_psubst {σ : V → MuRawFormula V A} (hσ : ∀ x, lcAt 0 (σ x)) :
    ∀ {B : MuRawFormula V A} {k : ℕ} (p : Bool),
      polarityBVar k p B → polarityBVar k p (psubst σ B)
  | .fvar x, k, p, _ => polarityBVar_of_lcAt p (hσ x) (Nat.zero_le k)
  | .bvar _, _, _, hi => hi
  | .atom _, _, _, _ => trivial
  | .one, _, _, _ => trivial
  | .top, _, _, _ => trivial
  | .zero, _, _, _ => trivial
  | .tensor _ _, _, p, ⟨h₁, h₂⟩ => ⟨polarityBVar_psubst hσ p h₁, polarityBVar_psubst hσ p h₂⟩
  | .with_ _ _, _, p, ⟨h₁, h₂⟩ => ⟨polarityBVar_psubst hσ p h₁, polarityBVar_psubst hσ p h₂⟩
  | .oplus _ _, _, p, ⟨h₁, h₂⟩ => ⟨polarityBVar_psubst hσ p h₁, polarityBVar_psubst hσ p h₂⟩
  | .lolli _ _, _, p, ⟨h₁, h₂⟩ => ⟨polarityBVar_psubst hσ (!p) h₁, polarityBVar_psubst hσ p h₂⟩
  | .mu B, k, p, h => polarityBVar_psubst (B := B) (k := k + 1) hσ p h
  | .nu B, k, p, h => polarityBVar_psubst (B := B) (k := k + 1) hσ p h

theorem posWF_closeVar [DecidableEq V] (x : V) :
    ∀ {k : ℕ} {B : MuRawFormula V A}, posWF B → posWF (closeVar k x B)
  | _, .fvar _, _ => by simp only [closeVar]; split <;> trivial
  | _, .bvar _, _ => trivial
  | _, .atom _, _ => trivial
  | _, .one, _ => trivial
  | _, .top, _ => trivial
  | _, .zero, _ => trivial
  | _, .tensor _ _, ⟨h₁, h₂⟩ => ⟨posWF_closeVar x h₁, posWF_closeVar x h₂⟩
  | _, .with_ _ _, ⟨h₁, h₂⟩ => ⟨posWF_closeVar x h₁, posWF_closeVar x h₂⟩
  | _, .oplus _ _, ⟨h₁, h₂⟩ => ⟨posWF_closeVar x h₁, posWF_closeVar x h₂⟩
  | _, .lolli _ _, ⟨h₁, h₂⟩ => ⟨posWF_closeVar x h₁, posWF_closeVar x h₂⟩
  | k, .mu _, ⟨hpos, hwf⟩ =>
    ⟨(polarityBVar_closeVar_ne x true (Nat.zero_ne_add_one k)).mpr hpos, posWF_closeVar x hwf⟩
  | k, .nu _, ⟨hpos, hwf⟩ =>
    ⟨(polarityBVar_closeVar_ne x true (Nat.zero_ne_add_one k)).mpr hpos, posWF_closeVar x hwf⟩

theorem posWF_openBVar {u : MuRawFormula V A} (hu_lc : lcAt 0 u) (hu_wf : posWF u) :
    ∀ {k : ℕ} {B : MuRawFormula V A}, posWF B → posWF (openBVar k u B)
  | _, .fvar _, _ => trivial
  | _, .bvar _, _ => by
    simp only [openBVar]
    split
    · exact hu_wf
    · trivial
  | _, .atom _, _ => trivial
  | _, .one, _ => trivial
  | _, .top, _ => trivial
  | _, .zero, _ => trivial
  | _, .tensor _ _, ⟨h₁, h₂⟩ => ⟨posWF_openBVar hu_lc hu_wf h₁, posWF_openBVar hu_lc hu_wf h₂⟩
  | _, .with_ _ _, ⟨h₁, h₂⟩ => ⟨posWF_openBVar hu_lc hu_wf h₁, posWF_openBVar hu_lc hu_wf h₂⟩
  | _, .oplus _ _, ⟨h₁, h₂⟩ => ⟨posWF_openBVar hu_lc hu_wf h₁, posWF_openBVar hu_lc hu_wf h₂⟩
  | _, .lolli _ _, ⟨h₁, h₂⟩ => ⟨posWF_openBVar hu_lc hu_wf h₁, posWF_openBVar hu_lc hu_wf h₂⟩
  | _, .mu _, ⟨hpos, hwf⟩ =>
    ⟨polarityBVar_openBVar_of_lcAt hu_lc true hpos, posWF_openBVar hu_lc hu_wf hwf⟩
  | _, .nu _, ⟨hpos, hwf⟩ =>
    ⟨polarityBVar_openBVar_of_lcAt hu_lc true hpos, posWF_openBVar hu_lc hu_wf hwf⟩

theorem posWF_psubst {σ : V → MuRawFormula V A} (hσ_lc : ∀ x, lcAt 0 (σ x))
    (hσ_wf : ∀ x, posWF (σ x)) :
    ∀ {B : MuRawFormula V A}, posWF B → posWF (psubst σ B)
  | .fvar x, _ => hσ_wf x
  | .bvar _, _ => trivial
  | .atom _, _ => trivial
  | .one, _ => trivial
  | .top, _ => trivial
  | .zero, _ => trivial
  | .tensor _ _, ⟨h₁, h₂⟩ => ⟨posWF_psubst hσ_lc hσ_wf h₁, posWF_psubst hσ_lc hσ_wf h₂⟩
  | .with_ _ _, ⟨h₁, h₂⟩ => ⟨posWF_psubst hσ_lc hσ_wf h₁, posWF_psubst hσ_lc hσ_wf h₂⟩
  | .oplus _ _, ⟨h₁, h₂⟩ => ⟨posWF_psubst hσ_lc hσ_wf h₁, posWF_psubst hσ_lc hσ_wf h₂⟩
  | .lolli _ _, ⟨h₁, h₂⟩ => ⟨posWF_psubst hσ_lc hσ_wf h₁, posWF_psubst hσ_lc hσ_wf h₂⟩
  | .mu _, ⟨hpos, hwf⟩ => ⟨polarityBVar_psubst hσ_lc true hpos, posWF_psubst hσ_lc hσ_wf hwf⟩
  | .nu _, ⟨hpos, hwf⟩ => ⟨polarityBVar_psubst hσ_lc true hpos, posWF_psubst hσ_lc hσ_wf hwf⟩

theorem isWF_psubst {σ : V → MuRawFormula V A} (hσ : ∀ x, IsWF (σ x))
    {B : MuRawFormula V A} (hB : IsWF B) : IsWF (psubst σ B) :=
  ⟨lcAt_psubst (fun x ↦ (hσ x).1) hB.1, posWF_psubst (fun x ↦ (hσ x).1) (fun x ↦ (hσ x).2) hB.2⟩

theorem polarityVar_psubst_of_fixed [DecidableEq V] {x : V} {σ : V → MuRawFormula V A}
    (hx : σ x = .fvar x) (hnot : ∀ y, y ≠ x → x ∉ freeVars (σ y)) :
    ∀ {B : MuRawFormula V A} (p : Bool), polarityVar x p B → polarityVar x p (psubst σ B)
  | .fvar y, p, h => by
    by_cases hyx : y = x
    · subst hyx; simpa [psubst, hx, polarityVar] using h
    · exact polarityVar_of_notMem_freeVars x p (hnot y hyx)
  | .bvar _, _, _ => trivial
  | .atom _, _, _ => trivial
  | .one, _, _ => trivial
  | .top, _, _ => trivial
  | .zero, _, _ => trivial
  | .tensor _ _, p, ⟨h₁, h₂⟩ =>
    ⟨polarityVar_psubst_of_fixed hx hnot p h₁, polarityVar_psubst_of_fixed hx hnot p h₂⟩
  | .with_ _ _, p, ⟨h₁, h₂⟩ =>
    ⟨polarityVar_psubst_of_fixed hx hnot p h₁, polarityVar_psubst_of_fixed hx hnot p h₂⟩
  | .oplus _ _, p, ⟨h₁, h₂⟩ =>
    ⟨polarityVar_psubst_of_fixed hx hnot p h₁, polarityVar_psubst_of_fixed hx hnot p h₂⟩
  | .lolli _ _, p, ⟨h₁, h₂⟩ =>
    ⟨polarityVar_psubst_of_fixed hx hnot (!p) h₁, polarityVar_psubst_of_fixed hx hnot p h₂⟩
  | .mu B, p, h => polarityVar_psubst_of_fixed (B := B) hx hnot p h
  | .nu B, p, h => polarityVar_psubst_of_fixed (B := B) hx hnot p h

private theorem erase_union_sub [DecidableEq V] {x : V} {s₁ s₂ t₁ t₂ : Finset V}
    (h₁ : s₁ ⊆ t₁.erase x) (h₂ : s₂ ⊆ t₂.erase x) : s₁ ∪ s₂ ⊆ (t₁ ∪ t₂).erase x := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (h₁ hz)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hm⟩
  · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (h₂ hz)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ hm⟩

theorem freeVars_closeVar_subset [DecidableEq V] (k : ℕ) (x : V) :
    ∀ B : MuRawFormula V A, freeVars (closeVar k x B) ⊆ (freeVars B).erase x
  | .fvar y => by
    simp only [closeVar_fvar]
    split
    · simp [freeVars]
    · rename_i hyx
      intro z hz
      rcases Finset.mem_singleton.mp hz with rfl
      simp [hyx]
  | .bvar _ | .atom _ | .one | .top | .zero => by simp [freeVars]
  | .tensor B C =>
    erase_union_sub (freeVars_closeVar_subset k x B) (freeVars_closeVar_subset k x C)
  | .with_ B C =>
    erase_union_sub (freeVars_closeVar_subset k x B) (freeVars_closeVar_subset k x C)
  | .oplus B C =>
    erase_union_sub (freeVars_closeVar_subset k x B) (freeVars_closeVar_subset k x C)
  | .lolli B C =>
    erase_union_sub (freeVars_closeVar_subset k x B) (freeVars_closeVar_subset k x C)
  | .mu B => freeVars_closeVar_subset (k + 1) x B
  | .nu B => freeVars_closeVar_subset (k + 1) x B

private theorem union_open_sub [DecidableEq V] {s₁ s₂ t₁ t₂ u : Finset V}
    (h₁ : s₁ ⊆ t₁ ∪ u) (h₂ : s₂ ⊆ t₂ ∪ u) : s₁ ∪ s₂ ⊆ (t₁ ∪ t₂) ∪ u := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · rcases Finset.mem_union.mp (h₁ hz) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h
  · rcases Finset.mem_union.mp (h₂ hz) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h

theorem freeVars_openBVar_subset [DecidableEq V] (k : ℕ) (u : MuRawFormula V A) :
    ∀ B : MuRawFormula V A, freeVars (openBVar k u B) ⊆ freeVars B ∪ freeVars u
  | .fvar _ | .atom _ | .one | .top | .zero => by simp [openBVar, freeVars]
  | .bvar _ => by simp only [openBVar]; split <;> simp [freeVars]
  | .tensor B C =>
    union_open_sub (freeVars_openBVar_subset k u B) (freeVars_openBVar_subset k u C)
  | .with_ B C =>
    union_open_sub (freeVars_openBVar_subset k u B) (freeVars_openBVar_subset k u C)
  | .oplus B C =>
    union_open_sub (freeVars_openBVar_subset k u B) (freeVars_openBVar_subset k u C)
  | .lolli B C =>
    union_open_sub (freeVars_openBVar_subset k u B) (freeVars_openBVar_subset k u C)
  | .mu B => freeVars_openBVar_subset (k + 1) u B
  | .nu B => freeVars_openBVar_subset (k + 1) u B

end RawOps

end MuRawFormula

/-! ### Well-formed `μIMALL` formulas `ℒ_μ` -/

/-- The type `ℒ_μ` of well-formed `μIMALL` formulas (identified up to α-equivalence) over variable
type `V` and atom type `A`. Every fixpoint subformula `μ x. B` or `ν x. B` satisfies the syntactic
positivity condition that `x` occurs only positively in `B`. -/
@[ext]
structure MuIMALLFormula (V A : Type*) where
  /-- Underlying locally nameless raw formula. -/
  raw : MuRawFormula V A
  /-- Well-formedness: locally closed (`lcAt 0`) and every fixpoint binder is positive (`posWF`). -/
  wf : raw.IsWF

namespace MuIMALLFormula

section Core

variable {V A : Type*}

/-- Syntactic size (complexity) of a `μIMALL` formula. -/
def size (F : MuIMALLFormula V A) : ℕ := F.raw.size

/-- Finite set `FV(F)` of free variables of a `μIMALL` formula. -/
def freeVars [DecidableEq V] (F : MuIMALLFormula V A) : Finset V := F.raw.freeVars

/-- `IsPosVar x F` holds iff every free occurrence of `x` in `F` is positive. -/
def IsPosVar (x : V) (F : MuIMALLFormula V A) : Prop := F.raw.polarityVar x true

/-- `IsNegVar x F` holds iff every free occurrence of `x` in `F` is negative. -/
def IsNegVar (x : V) (F : MuIMALLFormula V A) : Prop := F.raw.polarityVar x false

/-- Variable formula `x ∈ 𝒱`. -/
def var (x : V) : MuIMALLFormula V A := ⟨.fvar x, trivial, trivial⟩

/-- Atomic formula `a ∈ 𝒜`. -/
def atom (a : A) : MuIMALLFormula V A := ⟨.atom a, trivial, trivial⟩

/-- Multiplicative unit `1`. -/
def one : MuIMALLFormula V A := ⟨.one, trivial, trivial⟩

/-- Additive top `⊤`. -/
def top : MuIMALLFormula V A := ⟨.top, trivial, trivial⟩

/-- Additive zero `0`. -/
def zero : MuIMALLFormula V A := ⟨.zero, trivial, trivial⟩

/-- Multiplicative conjunction `F ⊗ G`. -/
def tensor (F G : MuIMALLFormula V A) : MuIMALLFormula V A :=
  ⟨.tensor F.raw G.raw, ⟨F.wf.1, G.wf.1⟩, ⟨F.wf.2, G.wf.2⟩⟩

/-- Additive conjunction `F & G`. -/
def with_ (F G : MuIMALLFormula V A) : MuIMALLFormula V A :=
  ⟨.with_ F.raw G.raw, ⟨F.wf.1, G.wf.1⟩, ⟨F.wf.2, G.wf.2⟩⟩

/-- Additive disjunction `F ⊕ G`. -/
def oplus (F G : MuIMALLFormula V A) : MuIMALLFormula V A :=
  ⟨.oplus F.raw G.raw, ⟨F.wf.1, G.wf.1⟩, ⟨F.wf.2, G.wf.2⟩⟩

/-- Linear implication `F ⊸ G`. -/
def lolli (F G : MuIMALLFormula V A) : MuIMALLFormula V A :=
  ⟨.lolli F.raw G.raw, ⟨F.wf.1, G.wf.1⟩, ⟨F.wf.2, G.wf.2⟩⟩

/-- Least fixpoint formula `μ x. F`, defined whenever `x` is positive in `F`. -/
def mu [DecidableEq V] (x : V) (F : MuIMALLFormula V A) (hpos : F.IsPosVar x) :
    MuIMALLFormula V A :=
  ⟨.mu (F.raw.closeVar 0 x),
    MuRawFormula.lcAt_closeVar 0 x F.wf.1,
    ⟨(MuRawFormula.polarityBVar_closeVar_eq_iff x 0 true F.wf.1).mpr hpos,
      MuRawFormula.posWF_closeVar x F.wf.2⟩⟩

/-- Greatest fixpoint formula `ν x. F`, defined whenever `x` is positive in `F`. -/
def nu [DecidableEq V] (x : V) (F : MuIMALLFormula V A) (hpos : F.IsPosVar x) :
    MuIMALLFormula V A :=
  ⟨.nu (F.raw.closeVar 0 x),
    MuRawFormula.lcAt_closeVar 0 x F.wf.1,
    ⟨(MuRawFormula.polarityBVar_closeVar_eq_iff x 0 true F.wf.1).mpr hpos,
      MuRawFormula.posWF_closeVar x F.wf.2⟩⟩

/-- Capture-avoiding parallel substitution `F[σ]` on well-formed `μIMALL` formulas. -/
def psubst (σ : V → MuIMALLFormula V A) (F : MuIMALLFormula V A) : MuIMALLFormula V A :=
  ⟨F.raw.psubst (fun x ↦ (σ x).raw),
    MuRawFormula.isWF_psubst (fun x ↦ (σ x).wf) F.wf⟩

/-- Single capture-avoiding substitution `F(G / x)`. -/
def subst [DecidableEq V] (F : MuIMALLFormula V A) (x : V) (G : MuIMALLFormula V A) :
    MuIMALLFormula V A :=
  F.psubst (fun y ↦ if y = x then G else var y)

/-- Simultaneous tuple substitution `F(G₁, …, Gₙ / x₁, …, xₙ)` from Definition 3.1, taking a
list of `(variable, formula)` pairs (first match wins, agreeing with the definition for
distinct variables). -/
def substPairs [DecidableEq V] (F : MuIMALLFormula V A)
    (pairs : List (V × MuIMALLFormula V A)) : MuIMALLFormula V A :=
  F.psubst fun y ↦
    match pairs.find? (fun p ↦ p.1 == y) with
    | some (_, G) => G
    | none => var y

/-- Simultaneous substitution of an `n`-tuple of formulas `Gs : Fin n → MuIMALLFormula V A` for
an `n`-tuple of variables `xs : Fin n → V`. -/
def substTuple [DecidableEq V] {n : ℕ} (F : MuIMALLFormula V A)
    (xs : Fin n → V) (Gs : Fin n → MuIMALLFormula V A) : MuIMALLFormula V A :=
  F.substPairs (List.ofFn fun i : Fin n ↦ (xs i, Gs i))

/-- Right-associated tensor product of a list of `μIMALL` formulas, with empty product `1`. -/
def listTensor : List (MuIMALLFormula V A) → MuIMALLFormula V A
  | [] => one
  | F :: l => tensor F (listTensor l)

/-- Unfolding of `listTensor` on `[]`. -/
@[simp, grind =]
theorem listTensor_nil : listTensor ([] : List (MuIMALLFormula V A)) = one := rfl

/-- Unfolding of `listTensor` on `F :: l`. -/
@[simp, grind =]
theorem listTensor_cons (F : MuIMALLFormula V A) (l : List (MuIMALLFormula V A)) :
    listTensor (F :: l) = tensor F (listTensor l) := rfl

/-! #### Basic API lemmas for `MuIMALLFormula` -/

theorem size_def (F : MuIMALLFormula V A) : F.size = F.raw.size := rfl
@[simp, grind =] theorem size_mk (B : MuRawFormula V A) (hwf : B.IsWF) :
    (⟨B, hwf⟩ : MuIMALLFormula V A).size = B.size := rfl

theorem size_pos (F : MuIMALLFormula V A) : 0 < F.size := by
  rcases F with ⟨r, _⟩
  cases r <;> simp [size_mk] <;> omega
@[simp, grind =] theorem raw_var (x : V) : (var x : MuIMALLFormula V A).raw = .fvar x := rfl
@[simp, grind =] theorem raw_atom (a : A) : (atom a : MuIMALLFormula V A).raw = .atom a := rfl
@[simp, grind =] theorem raw_one : (one : MuIMALLFormula V A).raw = .one := rfl
@[simp, grind =] theorem raw_top : (top : MuIMALLFormula V A).raw = .top := rfl
@[simp, grind =] theorem raw_zero : (zero : MuIMALLFormula V A).raw = .zero := rfl
@[simp, grind =] theorem raw_tensor (F G : MuIMALLFormula V A) :
    (F.tensor G).raw = .tensor F.raw G.raw := rfl
@[simp, grind =] theorem raw_with (F G : MuIMALLFormula V A) :
    (F.with_ G).raw = .with_ F.raw G.raw := rfl
@[simp, grind =] theorem raw_oplus (F G : MuIMALLFormula V A) :
    (F.oplus G).raw = .oplus F.raw G.raw := rfl
@[simp, grind =] theorem raw_lolli (F G : MuIMALLFormula V A) :
    (F.lolli G).raw = .lolli F.raw G.raw := rfl
@[simp, grind =] theorem raw_mu [DecidableEq V] (x : V) (F : MuIMALLFormula V A)
    (hpos : F.IsPosVar x) : (mu x F hpos).raw = .mu (F.raw.closeVar 0 x) := rfl
@[simp, grind =] theorem raw_nu [DecidableEq V] (x : V) (F : MuIMALLFormula V A)
    (hpos : F.IsPosVar x) : (nu x F hpos).raw = .nu (F.raw.closeVar 0 x) := rfl

@[simp, grind =] theorem tensor_inj {F₁ G₁ F₂ G₂ : MuIMALLFormula V A} :
    F₁.tensor G₁ = F₂.tensor G₂ ↔ F₁ = F₂ ∧ G₁ = G₂ := by
  constructor
  · intro h
    have hraw := congrArg raw h
    simp only [raw_tensor, MuRawFormula.tensor.injEq] at hraw
    exact ⟨MuIMALLFormula.ext hraw.1, MuIMALLFormula.ext hraw.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp, grind =] theorem lolli_inj {F₁ G₁ F₂ G₂ : MuIMALLFormula V A} :
    F₁.lolli G₁ = F₂.lolli G₂ ↔ F₁ = F₂ ∧ G₁ = G₂ := by
  constructor
  · intro h
    have hraw := congrArg raw h
    simp only [raw_lolli, MuRawFormula.lolli.injEq] at hraw
    exact ⟨MuIMALLFormula.ext hraw.1, MuIMALLFormula.ext hraw.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp, grind =] theorem freeVars_var [DecidableEq V] (x : V) :
    (var x : MuIMALLFormula V A).freeVars = {x} := rfl

theorem not_isNegVar_fvar {z : V} (hwf : (MuRawFormula.fvar z : MuRawFormula V A).IsWF) :
    ¬ (⟨.fvar z, hwf⟩ : MuIMALLFormula V A).IsNegVar z := by
  simp [IsNegVar]

theorem subst_def [DecidableEq V] (F : MuIMALLFormula V A) (x : V) (G : MuIMALLFormula V A) :
    F.subst x G = F.psubst (fun y ↦ if y = x then G else var y) := rfl

@[simp, grind =] theorem psubst_var (σ : V → MuIMALLFormula V A) (x : V) :
    (var x).psubst σ = σ x := rfl
@[simp, grind =] theorem psubst_atom (σ : V → MuIMALLFormula V A) (a : A) :
    (atom a).psubst σ = atom a := rfl
@[simp, grind =] theorem psubst_one (σ : V → MuIMALLFormula V A) :
    (one : MuIMALLFormula V A).psubst σ = one := rfl
@[simp, grind =] theorem psubst_top (σ : V → MuIMALLFormula V A) :
    (top : MuIMALLFormula V A).psubst σ = top := rfl
@[simp, grind =] theorem psubst_zero (σ : V → MuIMALLFormula V A) :
    (zero : MuIMALLFormula V A).psubst σ = zero := rfl
@[simp, grind =] theorem psubst_tensor (σ : V → MuIMALLFormula V A) (F G : MuIMALLFormula V A) :
    (F.tensor G).psubst σ = (F.psubst σ).tensor (G.psubst σ) := rfl
@[simp, grind =] theorem psubst_with (σ : V → MuIMALLFormula V A) (F G : MuIMALLFormula V A) :
    (F.with_ G).psubst σ = (F.psubst σ).with_ (G.psubst σ) := rfl
@[simp, grind =] theorem psubst_oplus (σ : V → MuIMALLFormula V A) (F G : MuIMALLFormula V A) :
    (F.oplus G).psubst σ = (F.psubst σ).oplus (G.psubst σ) := rfl
@[simp, grind =] theorem psubst_lolli (σ : V → MuIMALLFormula V A) (F G : MuIMALLFormula V A) :
    (F.lolli G).psubst σ = (F.psubst σ).lolli (G.psubst σ) := rfl

@[simp, grind =] theorem psubst_id (F : MuIMALLFormula V A) : F.psubst var = F := by
  ext
  exact MuRawFormula.psubst_id F.raw

theorem psubst_psubst (σ τ : V → MuIMALLFormula V A) (F : MuIMALLFormula V A) :
    (F.psubst σ).psubst τ = F.psubst (fun x ↦ (σ x).psubst τ) := by
  ext
  exact MuRawFormula.psubst_psubst _ _ F.raw

theorem psubst_congr [DecidableEq V] {σ τ : V → MuIMALLFormula V A} {F : MuIMALLFormula V A}
    (h : ∀ x ∈ F.freeVars, σ x = τ x) : F.psubst σ = F.psubst τ := by
  ext
  exact MuRawFormula.psubst_congr_on_freeVars fun x hx ↦ congrArg MuIMALLFormula.raw (h x hx)

@[simp, grind =] theorem subst_self_var [DecidableEq V] (F : MuIMALLFormula V A) (x : V) :
    F.subst x (var x) = F := by
  have h : (fun y ↦ if y = x then (var x : MuIMALLFormula V A) else var y) = var := by
    funext y
    split
    · rename_i hyx; subst hyx; rfl
    · rfl
  simp [subst, h]

theorem subst_var_self [DecidableEq V] (x : V) (G : MuIMALLFormula V A) :
    (var x).subst x G = G := by
  simp [subst]

theorem subst_var_ne [DecidableEq V] {x y : V} (h : y ≠ x) (G : MuIMALLFormula V A) :
    (var y).subst x G = var y := by
  simp [subst, h]

theorem subst_of_notMem_freeVars [DecidableEq V] {F : MuIMALLFormula V A} {x : V}
    (hx : x ∉ F.freeVars) (G : MuIMALLFormula V A) : F.subst x G = F := by
  trans F.psubst var
  · refine psubst_congr fun y hy ↦ ?_
    have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
    simp [hyx]
  · exact psubst_id F

theorem isPosVar_of_notMem_freeVars [DecidableEq V] {x : V} {F : MuIMALLFormula V A}
    (hx : x ∉ F.freeVars) : F.IsPosVar x :=
  MuRawFormula.polarityVar_of_notMem_freeVars x true hx

theorem isNegVar_of_notMem_freeVars [DecidableEq V] {x : V} {F : MuIMALLFormula V A}
    (hx : x ∉ F.freeVars) : F.IsNegVar x :=
  MuRawFormula.polarityVar_of_notMem_freeVars x false hx

theorem isPosVar_psubst_of_fixed [DecidableEq V] {x : V} {σ : V → MuIMALLFormula V A}
    (hx : σ x = var x) (hnot : ∀ y, y ≠ x → x ∉ (σ y).freeVars)
    {F : MuIMALLFormula V A} (hpos : F.IsPosVar x) : (F.psubst σ).IsPosVar x :=
  MuRawFormula.polarityVar_psubst_of_fixed (congrArg raw hx) hnot true hpos

/-- Capture-avoiding commutation of parallel substitution with `μ x. F` when `x` is fixed by `σ`
and does not occur freely in any `σ y` (`y ≠ x`). -/
theorem psubst_mu [DecidableEq V] {x : V} {F : MuIMALLFormula V A} (hpos : F.IsPosVar x)
    {σ : V → MuIMALLFormula V A} (hx : σ x = var x)
    (hnot : ∀ y, y ≠ x → x ∉ (σ y).freeVars) :
    (mu x F hpos).psubst σ =
      mu x (F.psubst σ) (isPosVar_psubst_of_fixed hx hnot hpos) := by
  ext
  exact congrArg MuRawFormula.mu
    (MuRawFormula.psubst_closeVar 0 x (fun y ↦ (σ y).raw) (congrArg raw hx) hnot F.raw)

/-- Capture-avoiding commutation of parallel substitution with `ν x. F` when `x` is fixed by `σ`
and does not occur freely in any `σ y` (`y ≠ x`). -/
theorem psubst_nu [DecidableEq V] {x : V} {F : MuIMALLFormula V A} (hpos : F.IsPosVar x)
    {σ : V → MuIMALLFormula V A} (hx : σ x = var x)
    (hnot : ∀ y, y ≠ x → x ∉ (σ y).freeVars) :
    (nu x F hpos).psubst σ =
      nu x (F.psubst σ) (isPosVar_psubst_of_fixed hx hnot hpos) := by
  ext
  exact congrArg MuRawFormula.nu
    (MuRawFormula.psubst_closeVar 0 x (fun y ↦ (σ y).raw) (congrArg raw hx) hnot F.raw)

private theorem raw_subst_eq [DecidableEq V] (F : MuIMALLFormula V A) (x : V)
    (G : MuIMALLFormula V A) :
    (F.subst x G).raw = F.raw.psubst (fun z ↦ if z = x then G.raw else .fvar z) := by
  change F.raw.psubst (fun z ↦ (if z = x then G else var z).raw) = _
  congr 1
  funext z
  split <;> rfl

/-- α-equivalence for `μ`: renaming a bound variable `x` to a fresh variable `y ∉ FV(F)` yields
the exact same `μIMALL` formula. -/
theorem mu_alpha_equiv [DecidableEq V] {x y : V} {F : MuIMALLFormula V A}
    (hpos : F.IsPosVar x) (hy : y ∉ F.freeVars)
    (hpos' : (F.subst x (var y)).IsPosVar y) :
    mu x F hpos = mu y (F.subst x (var y)) hpos' := by
  ext
  change MuRawFormula.mu (F.raw.closeVar 0 x) =
    MuRawFormula.mu ((F.subst x (var y)).raw.closeVar 0 y)
  rw [raw_subst_eq]
  change MuRawFormula.mu (F.raw.closeVar 0 x) =
    MuRawFormula.mu ((F.raw.psubst (fun z ↦ if z = x then .fvar y else .fvar z)).closeVar 0 y)
  congr 1
  rw [← MuRawFormula.openBVar_closeVar_eq_psubst 0 x (.fvar y) F.wf.1]
  have hy' : y ∉ (F.raw.closeVar 0 x).freeVars := fun h ↦
    hy (Finset.mem_of_mem_erase (MuRawFormula.freeVars_closeVar_subset 0 x F.raw h))
  exact (MuRawFormula.closeVar_openBVar_eq y 0 hy').symm

/-- α-equivalence for `ν`: renaming a bound variable `x` to a fresh variable `y ∉ FV(F)` yields
the exact same `μIMALL` formula. -/
theorem nu_alpha_equiv [DecidableEq V] {x y : V} {F : MuIMALLFormula V A}
    (hpos : F.IsPosVar x) (hy : y ∉ F.freeVars)
    (hpos' : (F.subst x (var y)).IsPosVar y) :
    nu x F hpos = nu y (F.subst x (var y)) hpos' := by
  ext
  change MuRawFormula.nu (F.raw.closeVar 0 x) =
    MuRawFormula.nu ((F.subst x (var y)).raw.closeVar 0 y)
  rw [raw_subst_eq]
  change MuRawFormula.nu (F.raw.closeVar 0 x) =
    MuRawFormula.nu ((F.raw.psubst (fun z ↦ if z = x then .fvar y else .fvar z)).closeVar 0 y)
  congr 1
  rw [← MuRawFormula.openBVar_closeVar_eq_psubst 0 x (.fvar y) F.wf.1]
  have hy' : y ∉ (F.raw.closeVar 0 x).freeVars := fun h ↦
    hy (Finset.mem_of_mem_erase (MuRawFormula.freeVars_closeVar_subset 0 x F.raw h))
  exact (MuRawFormula.closeVar_openBVar_eq y 0 hy').symm

/-- Unfold a raw `μ` or `ν` body with a well-formed formula `G`: `openBVar 0 G.raw B` is
well-formed. -/
def openBody (B : MuRawFormula V A) (hlc : B.lcAt 1) (hwf : B.posWF)
    (G : MuIMALLFormula V A) : MuIMALLFormula V A :=
  ⟨MuRawFormula.openBVar 0 G.raw B,
    MuRawFormula.lcAt_openBVar G.wf.1 hlc,
    MuRawFormula.posWF_openBVar G.wf.1 G.wf.2 hwf⟩

/-- Opening a closed body `F.raw.closeVar 0 x` with `G` equals the single substitution
`F.subst x G`. -/
theorem openBody_closeVar [DecidableEq V] (x : V) (F G : MuIMALLFormula V A) :
    openBody (F.raw.closeVar 0 x) (MuRawFormula.lcAt_closeVar 0 x F.wf.1)
      (MuRawFormula.posWF_closeVar x F.wf.2) G = F.subst x G := by
  ext
  rw [raw_subst_eq]
  exact MuRawFormula.openBVar_closeVar_eq_psubst 0 x G.raw F.wf.1

/-- Polarity of any variable `w ≠ y` in `openBody B hlc hwf (var y)` agrees with
`B.polarityVar w`. -/
theorem polarityVar_openBody_var_ne (B : MuRawFormula V A) (hlc : B.lcAt 1) (hwf : B.posWF)
    {w y : V} (hwy : w ≠ y) (p : Bool) :
    (openBody B hlc hwf (var y)).raw.polarityVar w p ↔ B.polarityVar w p :=
  MuRawFormula.polarityVar_openBVar_fvar_ne hwy B 0 p

/-- Every formula whose raw form is `.mu B` can be represented as `mu y F hpos` for any fresh
variable `y ∉ B.freeVars`, with `F = openBody B hwf.1 hwf.2.2 (var y)`. -/
theorem exists_mu_rep_fresh [DecidableEq V] (B : MuRawFormula V A) (hwf : (MuRawFormula.mu B).IsWF)
    (y : V) (hy : y ∉ B.freeVars) :
    ∃ (F : MuIMALLFormula V A) (hpos : F.IsPosVar y),
      F = openBody B hwf.1 hwf.2.2 (var y) ∧
      (⟨.mu B, hwf⟩ : MuIMALLFormula V A) = mu y F hpos ∧
      F.size = B.size ∧
      (∀ G : MuIMALLFormula V A, F.subst y G = openBody B hwf.1 hwf.2.2 G) := by
  let F : MuIMALLFormula V A := openBody B hwf.1 hwf.2.2 (var y)
  have hpos : F.IsPosVar y :=
    (MuRawFormula.polarityVar_openBVar_fvar_eq_iff y 0 true hy).mpr hwf.2.1
  refine ⟨F, hpos, rfl, ?_, MuRawFormula.size_openBVar_fvar 0 y B, ?_⟩
  · ext
    change MuRawFormula.mu B = MuRawFormula.mu (F.raw.closeVar 0 y)
    congr 1
    exact (MuRawFormula.closeVar_openBVar_eq y 0 hy).symm
  · intro G
    ext
    rw [raw_subst_eq]
    change (MuRawFormula.openBVar 0 (.fvar y) B).psubst
        (fun z ↦ if z = y then G.raw else .fvar z) =
      MuRawFormula.openBVar 0 G.raw B
    rw [MuRawFormula.psubst_openBVar 0 (.fvar y) _ (fun z ↦ by
      split
      · exact G.wf.1
      · trivial)]
    simp only [MuRawFormula.psubst, ↓reduceIte]
    have hcongr : B.psubst (fun z ↦ if z = y then G.raw else .fvar z) = B := by
      trans B.psubst .fvar
      · refine MuRawFormula.psubst_congr_on_freeVars fun z hz ↦ ?_
        have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
        simp [hzy]
      · exact MuRawFormula.psubst_id B
    rw [hcongr]

/-- Every formula whose raw form is `.nu B` can be represented as `nu y F hpos` for any fresh
variable `y ∉ B.freeVars`, with `F = openBody B hwf.1 hwf.2.2 (var y)`. -/
theorem exists_nu_rep_fresh [DecidableEq V] (B : MuRawFormula V A) (hwf : (MuRawFormula.nu B).IsWF)
    (y : V) (hy : y ∉ B.freeVars) :
    ∃ (F : MuIMALLFormula V A) (hpos : F.IsPosVar y),
      F = openBody B hwf.1 hwf.2.2 (var y) ∧
      (⟨.nu B, hwf⟩ : MuIMALLFormula V A) = nu y F hpos ∧
      F.size = B.size ∧
      (∀ G : MuIMALLFormula V A, F.subst y G = openBody B hwf.1 hwf.2.2 G) := by
  let F : MuIMALLFormula V A := openBody B hwf.1 hwf.2.2 (var y)
  have hpos : F.IsPosVar y :=
    (MuRawFormula.polarityVar_openBVar_fvar_eq_iff y 0 true hy).mpr hwf.2.1
  refine ⟨F, hpos, rfl, ?_, MuRawFormula.size_openBVar_fvar 0 y B, ?_⟩
  · ext
    change MuRawFormula.nu B = MuRawFormula.nu (F.raw.closeVar 0 y)
    congr 1
    exact (MuRawFormula.closeVar_openBVar_eq y 0 hy).symm
  · intro G
    ext
    rw [raw_subst_eq]
    change (MuRawFormula.openBVar 0 (.fvar y) B).psubst
        (fun z ↦ if z = y then G.raw else .fvar z) =
      MuRawFormula.openBVar 0 G.raw B
    rw [MuRawFormula.psubst_openBVar 0 (.fvar y) _ (fun z ↦ by
      split
      · exact G.wf.1
      · trivial)]
    simp only [MuRawFormula.psubst, ↓reduceIte]
    have hcongr : B.psubst (fun z ↦ if z = y then G.raw else .fvar z) = B := by
      trans B.psubst .fvar
      · refine MuRawFormula.psubst_congr_on_freeVars fun z hz ↦ ?_
        have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
        simp [hzy]
      · exact MuRawFormula.psubst_id B
    rw [hcongr]

/-- Characterization of `substTuple` on a variable `xs i` when `xs` is injective. -/
theorem substTuple_var_of_injective [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hinj : Function.Injective xs) (Gs : Fin n → MuIMALLFormula V A) (i : Fin n) :
    (var (xs i)).substTuple xs Gs = Gs i := by
  simp only [substTuple, substPairs, psubst_var]
  have hmem : (xs i, Gs i) ∈ List.ofFn (fun j : Fin n ↦ (xs j, Gs j)) :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  cases hfind : (List.ofFn (fun j : Fin n ↦ (xs j, Gs j))).find? (fun p ↦ p.1 == xs i) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind (xs i, Gs i) hmem
    simp at hfalse
  | some p =>
    have hpmem : p ∈ List.ofFn (fun j : Fin n ↦ (xs j, Gs j)) := List.mem_of_find?_eq_some hfind
    have hpeq := List.find?_some (p := fun q : V × MuIMALLFormula V A ↦ q.1 == xs i) hfind
    rcases List.mem_ofFn.mp hpmem with ⟨j, rfl⟩
    simp only [beq_iff_eq] at hpeq
    cases hinj hpeq
    rfl

/-- Characterization of `substTuple` on a variable `y` not in the range of `xs`. -/
theorem substTuple_var_of_notMem [DecidableEq V] {n : ℕ} {xs : Fin n → V} {y : V}
    (hy : ∀ i : Fin n, xs i ≠ y) (Gs : Fin n → MuIMALLFormula V A) :
    (var y).substTuple xs Gs = var y := by
  simp only [substTuple, substPairs, psubst_var]
  have hnone :
      (List.ofFn (fun j : Fin n ↦ (xs j, Gs j))).find? (fun p ↦ p.1 == y) = none := by
    rw [List.find?_eq_none]
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨j, rfl⟩
    simp [hy j]
  rw [hnone]

@[simp, grind =] theorem substTuple_atom [DecidableEq V] {n : ℕ} (a : A)
    (xs : Fin n → V) (Gs : Fin n → MuIMALLFormula V A) :
    (atom a).substTuple xs Gs = atom a := rfl
@[simp, grind =] theorem substTuple_one [DecidableEq V] {n : ℕ}
    (xs : Fin n → V) (Gs : Fin n → MuIMALLFormula V A) :
    (one : MuIMALLFormula V A).substTuple xs Gs = one := rfl
@[simp, grind =] theorem substTuple_top [DecidableEq V] {n : ℕ}
    (xs : Fin n → V) (Gs : Fin n → MuIMALLFormula V A) :
    (top : MuIMALLFormula V A).substTuple xs Gs = top := rfl
@[simp, grind =] theorem substTuple_zero [DecidableEq V] {n : ℕ}
    (xs : Fin n → V) (Gs : Fin n → MuIMALLFormula V A) :
    (zero : MuIMALLFormula V A).substTuple xs Gs = zero := rfl
@[simp, grind =] theorem substTuple_tensor [DecidableEq V] {n : ℕ} (F G : MuIMALLFormula V A)
    (xs : Fin n → V) (Gs : Fin n → MuIMALLFormula V A) :
    (F.tensor G).substTuple xs Gs = (F.substTuple xs Gs).tensor (G.substTuple xs Gs) := rfl
@[simp, grind =] theorem substTuple_with [DecidableEq V] {n : ℕ} (F G : MuIMALLFormula V A)
    (xs : Fin n → V) (Gs : Fin n → MuIMALLFormula V A) :
    (F.with_ G).substTuple xs Gs = (F.substTuple xs Gs).with_ (G.substTuple xs Gs) := rfl
@[simp, grind =] theorem substTuple_oplus [DecidableEq V] {n : ℕ} (F G : MuIMALLFormula V A)
    (xs : Fin n → V) (Gs : Fin n → MuIMALLFormula V A) :
    (F.oplus G).substTuple xs Gs = (F.substTuple xs Gs).oplus (G.substTuple xs Gs) := rfl
@[simp, grind =] theorem substTuple_lolli [DecidableEq V] {n : ℕ} (F G : MuIMALLFormula V A)
    (xs : Fin n → V) (Gs : Fin n → MuIMALLFormula V A) :
    (F.lolli G).substTuple xs Gs = (F.substTuple xs Gs).lolli (G.substTuple xs Gs) := rfl

/-- Simultaneous substitution of `xs` for `xs` is the identity. -/
theorem substTuple_id [DecidableEq V] {n : ℕ} (F : MuIMALLFormula V A) (xs : Fin n → V) :
    F.substTuple xs (fun i ↦ var (xs i)) = F := by
  trans F.psubst var
  · refine psubst_congr fun y _ ↦ ?_
    cases hfind : (List.ofFn (fun j : Fin n ↦ (xs j, (var (xs j) : MuIMALLFormula V A)))).find?
        (fun p ↦ p.1 == y) with
    | none => rfl
    | some p =>
      have hpmem := List.mem_of_find?_eq_some hfind
      have hpeq := List.find?_some hfind
      rcases List.mem_ofFn.mp hpmem with ⟨j, rfl⟩
      simp only [beq_iff_eq] at hpeq
      rw [hpeq]
  · exact psubst_id F

/-! #### Benchmark examples from Section 3.1 (Clairambault non-strict positivity and Remark 3.2) -/

/-- Non-strictly positive formula `μ x. ((x ⊸ a) ⊸ a)` from Section 3.1 is well-formed. -/
def nonStrictPosExample (x : ℕ) (a : ℕ) : MuIMALLFormula ℕ ℕ :=
  mu x (((var x).lolli (atom a)).lolli (atom a)) (by
    change MuRawFormula.polarityVar x true (((MuRawFormula.fvar x).lolli (.atom a)).lolli (.atom a))
    simp [MuRawFormula.polarityVar])

/-- Word-type formula `φ₁ = (μ x. ((a ⊗ x) ⊕ 1)) ⊗ (ν y. (b ⊗ y))` from Remark 3.2. -/
def wordTypeExample₁ (a b : ℕ) : MuIMALLFormula ℕ ℕ :=
  (mu 0 (((atom a).tensor (var 0)).oplus one) (by
    change MuRawFormula.polarityVar 0 true (((MuRawFormula.atom a).tensor (.fvar 0)).oplus .one)
    simp [MuRawFormula.polarityVar])).tensor
  (nu 1 ((atom b).tensor (var 1)) (by
    change MuRawFormula.polarityVar 1 true ((MuRawFormula.atom b).tensor (.fvar 1))
    simp [MuRawFormula.polarityVar]))

end Core

end MuIMALLFormula

end Papers.arxiv_2607_20187
