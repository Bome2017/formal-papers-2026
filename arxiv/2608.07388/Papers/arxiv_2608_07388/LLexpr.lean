module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Muñoz-Lahoz,
   "The Banach lattice Lean library", arXiv:2608.07388 (2026-08-20),
   https://arxiv.org/abs/2608.07388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Vanishing Lattice-Linear Expressions and the Archimedean Property (`arxiv-2608.07388`)

Formalization of Sections 3.1 and 3.2 of David Muñoz-Lahoz, *The Banach lattice Lean library*
(`arXiv:2608.07388`, `2026-08-20`, `main.tex` lines 467–865).

## Main declarations

- **Formal lattice-linear expressions**: `VectorLattice.LLexpr`, `VectorLattice.LLexpr.eval`,
  `VectorLattice.LLexpr.Vanishes`, `VectorLattice.LLexpr.Equiv`, `VectorLattice.LLexpr.mapVars`.
- **Convex-hull separation & supremum-of-linear transfer**:
  `VectorLattice.mem_convexHull_of_forall_le_sup`,
  `VectorLattice.linearCombination_le_eval_of_mem_convexHull`,
  `VectorLattice.eval_eq_of_forall_real_eq`.
- **Normal form & vanishing theorem**: `VectorLattice.SupLinExpr`,
  `VectorLattice.LLexpr.NormalForm`, `VectorLattice.LLexpr.IsNormalForm`,
  `VectorLattice.LLexpr.normalize`, `VectorLattice.LLexpr.normalize_eval`,
  `VectorLattice.LLexpr.exists_isNormalForm_equiv`,
  `VectorLattice.LLexpr.vanishes_of_vanishes_real`,
  `VectorLattice.LLexpr.nonneg_of_nonneg_real`, `VectorLattice.LLexpr.le_of_le_real`,
  `VectorLattice.add_eq_sup_add_inf_real_prod`.
- **Vector sublattice closure**: `VectorLattice.VectorSublattice`,
  `VectorLattice.sublatticeClosure`, `VectorLattice.mem_sublatticeClosure_iff_exists_llexpr`.
- **Archimedean property in $\ell$-groups**:
  `VectorLattice.isArchimedeanLatticeGroup_iff_forall_nsmul_le_nonpos`,
  `VectorLattice.isArchimedeanLatticeGroup_real_prod`,
  `VectorLattice.not_archimedean_real_prod` (alongside `isArchimedeanLatticeGroup_iff_archimedean`).

## Source correspondence

- Section 3.1 (`main.tex` L467–540):
  - Formal lattice-linear expressions, evaluation, and vanishing: `VectorLattice.LLexpr`,
    `VectorLattice.LLexpr.eval`, `VectorLattice.LLexpr.Vanishes`.
  - `\label{thm:llexpr_zero}`: `VectorLattice.LLexpr.vanishes_of_vanishes_real` (with inequality
    consequences `VectorLattice.LLexpr.nonneg_of_nonneg_real`,
    `VectorLattice.LLexpr.le_of_le_real`, `VectorLattice.add_eq_sup_add_inf_real_prod`, and
    sublattice-closure description `VectorLattice.mem_sublatticeClosure_iff_exists_llexpr`).
- Section 3.1 (`main.tex` L583–784):
  - `\label{lem:inconvhull}`: `VectorLattice.mem_convexHull_of_forall_le_sup`.
  - `\label{lem:leconvhull}`: `VectorLattice.linearCombination_le_eval_of_mem_convexHull`.
  - `\label{lem:suplin}`: `VectorLattice.eval_eq_of_forall_real_eq`.
  - Equivalence and normal form: `VectorLattice.SupLinExpr`, `VectorLattice.LLexpr.Equiv`,
    `VectorLattice.LLexpr.NormalForm`, `VectorLattice.LLexpr.IsNormalForm`.
  - `\label{thm:normalize}`: `VectorLattice.LLexpr.normalize_eval`,
    `VectorLattice.LLexpr.exists_isNormalForm_equiv`.
- Section 3.2 (`main.tex` L829–865):
  - `\label{def:arch1}`: Mathlib's `Archimedean`.
  - `\label{def:arch2}`: `IsArchimedeanLatticeGroup` and
    `VectorLattice.isArchimedeanLatticeGroup_iff_forall_nsmul_le_nonpos`.
  - Equivalence on linearly ordered abelian groups: `isArchimedeanLatticeGroup_iff_archimedean`.
  - Separation on $\mathbb{R}^2$: `VectorLattice.isArchimedeanLatticeGroup_real_prod`,
    `VectorLattice.not_archimedean_real_prod`.
-/

@[expose] public section

namespace Papers.arxiv_2608_07388

namespace VectorLattice

section LatticeLinearExpressions

/-- A formal lattice-linear expression in `n` variables `t₀, …, t_{n - 1}` over `ℝ`, built
inductively from `0`, variables, addition, real scalar multiplication, binary supremum, and binary
infimum. -/
inductive LLexpr (n : ℕ) : Type
  /-- Formal zero expression `0`. -/
  | zero : LLexpr n
  /-- Formal variable `t_i` for `i : Fin n`. -/
  | var (i : Fin n) : LLexpr n
  /-- Formal sum `Φ₁ + Φ₂`. -/
  | add (Φ₁ Φ₂ : LLexpr n) : LLexpr n
  /-- Formal real scalar multiple `r • Φ`. -/
  | smul (r : ℝ) (Φ : LLexpr n) : LLexpr n
  /-- Formal binary supremum `Φ₁ ⊔ Φ₂`. -/
  | sup (Φ₁ Φ₂ : LLexpr n) : LLexpr n
  /-- Formal binary infimum `Φ₁ ⊓ Φ₂`. -/
  | inf (Φ₁ Φ₂ : LLexpr n) : LLexpr n

namespace LLexpr

/-- Negation `-Φ` as the formal scalar multiple `(-1 : ℝ) • Φ`. -/
def neg {n : ℕ} (Φ : LLexpr n) : LLexpr n := .smul (-1) Φ

/-- Definitional unfolding of `LLexpr.neg`. -/
lemma neg_def {n : ℕ} (Φ : LLexpr n) : Φ.neg = .smul (-1) Φ := rfl

/-- Formal difference `Φ₁ - Φ₂` defined as `Φ₁ + (-1 : ℝ) • Φ₂`. -/
def sub {n : ℕ} (Φ₁ Φ₂ : LLexpr n) : LLexpr n := .add Φ₁ Φ₂.neg

/-- Definitional unfolding of `LLexpr.sub`. -/
lemma sub_def {n : ℕ} (Φ₁ Φ₂ : LLexpr n) : Φ₁.sub Φ₂ = .add Φ₁ (.smul (-1) Φ₂) := rfl

/-- Reindex the formal variables of `Φ : LLexpr m` along `f : Fin m → Fin n`. -/
def mapVars {m n : ℕ} (f : Fin m → Fin n) : LLexpr m → LLexpr n
  | .zero => .zero
  | .var i => .var (f i)
  | .add Φ₁ Φ₂ => .add (mapVars f Φ₁) (mapVars f Φ₂)
  | .smul r Φ => .smul r (mapVars f Φ)
  | .sup Φ₁ Φ₂ => .sup (mapVars f Φ₁) (mapVars f Φ₂)
  | .inf Φ₁ Φ₂ => .inf (mapVars f Φ₁) (mapVars f Φ₂)

/-- Definitional unfolding of `LLexpr.mapVars`. -/
lemma mapVars_def {m n : ℕ} (f : Fin m → Fin n) (Φ : LLexpr m) :
    Φ.mapVars f = match Φ with
      | .zero => .zero
      | .var i => .var (f i)
      | .add Φ₁ Φ₂ => .add (Φ₁.mapVars f) (Φ₂.mapVars f)
      | .smul r Φ₁ => .smul r (Φ₁.mapVars f)
      | .sup Φ₁ Φ₂ => .sup (Φ₁.mapVars f) (Φ₂.mapVars f)
      | .inf Φ₁ Φ₂ => .inf (Φ₁.mapVars f) (Φ₂.mapVars f) := by
  cases Φ <;> rfl

@[simp, grind =] lemma mapVars_zero {m n : ℕ} (f : Fin m → Fin n) :
    (LLexpr.zero : LLexpr m).mapVars f = .zero := rfl

@[simp, grind =] lemma mapVars_var {m n : ℕ} (f : Fin m → Fin n) (i : Fin m) :
    (LLexpr.var i).mapVars f = .var (f i) := rfl

@[simp, grind =] lemma mapVars_add {m n : ℕ} (f : Fin m → Fin n) (Φ₁ Φ₂ : LLexpr m) :
    (LLexpr.add Φ₁ Φ₂).mapVars f = .add (Φ₁.mapVars f) (Φ₂.mapVars f) := rfl

@[simp, grind =] lemma mapVars_smul {m n : ℕ} (f : Fin m → Fin n) (r : ℝ) (Φ : LLexpr m) :
    (LLexpr.smul r Φ).mapVars f = .smul r (Φ.mapVars f) := rfl

@[simp, grind =] lemma mapVars_sup {m n : ℕ} (f : Fin m → Fin n) (Φ₁ Φ₂ : LLexpr m) :
    (LLexpr.sup Φ₁ Φ₂).mapVars f = .sup (Φ₁.mapVars f) (Φ₂.mapVars f) := rfl

@[simp, grind =] lemma mapVars_inf {m n : ℕ} (f : Fin m → Fin n) (Φ₁ Φ₂ : LLexpr m) :
    (LLexpr.inf Φ₁ Φ₂).mapVars f = .inf (Φ₁.mapVars f) (Φ₂.mapVars f) := rfl

/-- Formal sum of a list of lattice-linear expressions. -/
def sumList {n : ℕ} : List (LLexpr n) → LLexpr n
  | [] => .zero
  | Φ :: Φs => .add Φ (sumList Φs)

/-- Definitional unfolding of `LLexpr.sumList`. -/
lemma sumList_def {n : ℕ} (l : List (LLexpr n)) :
    sumList l = match l with
      | [] => .zero
      | Φ :: Φs => .add Φ (sumList Φs) := by
  cases l <;> rfl

@[simp, grind =] lemma sumList_nil {n : ℕ} : sumList ([] : List (LLexpr n)) = .zero := rfl

@[simp, grind =] lemma sumList_cons {n : ℕ} (Φ : LLexpr n) (Φs : List (LLexpr n)) :
    sumList (Φ :: Φs) = .add Φ (sumList Φs) := rfl

/-- Formal linear combination `∑ k, c k • t_k` as an `LLexpr n`. -/
def linComb {n : ℕ} (c : Fin n → ℝ) : LLexpr n :=
  sumList ((List.finRange n).map fun k ↦ .smul (c k) (.var k))

/-- Definitional unfolding of `LLexpr.linComb`. -/
lemma linComb_def {n : ℕ} (c : Fin n → ℝ) :
    linComb c = sumList ((List.finRange n).map fun k ↦ .smul (c k) (.var k)) := rfl

/-- Formal supremum of a nonempty finite family `f : Fin m → LLexpr n` (`0 < m`). -/
def supFin {n : ℕ} : ∀ {m : ℕ}, 0 < m → (Fin m → LLexpr n) → LLexpr n
  | 0, hm, _ => False.elim (Nat.not_lt_zero 0 hm)
  | 1, _, f => f 0
  | k + 2, _, f => .sup (f 0) (supFin (Nat.succ_pos k) (fun i ↦ f i.succ))

section Evaluation

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]

/-- Evaluation of a formal lattice-linear expression `Φ : LLexpr n` at `x : Fin n → X`. -/
def eval (x : Fin n → X) : LLexpr n → X
  | .zero => 0
  | .var i => x i
  | .add Φ₁ Φ₂ => eval x Φ₁ + eval x Φ₂
  | .smul r Φ => r • eval x Φ
  | .sup Φ₁ Φ₂ => eval x Φ₁ ⊔ eval x Φ₂
  | .inf Φ₁ Φ₂ => eval x Φ₁ ⊓ eval x Φ₂

/-- Definitional unfolding of `LLexpr.eval`. -/
lemma eval_def (x : Fin n → X) (Φ : LLexpr n) :
    Φ.eval x = match Φ with
      | .zero => 0
      | .var i => x i
      | .add Φ₁ Φ₂ => Φ₁.eval x + Φ₂.eval x
      | .smul r Φ₁ => r • Φ₁.eval x
      | .sup Φ₁ Φ₂ => Φ₁.eval x ⊔ Φ₂.eval x
      | .inf Φ₁ Φ₂ => Φ₁.eval x ⊓ Φ₂.eval x := by
  cases Φ <;> rfl

@[simp, grind =] lemma eval_zero (x : Fin n → X) : (LLexpr.zero : LLexpr n).eval x = 0 := rfl

@[simp, grind =] lemma eval_var (x : Fin n → X) (i : Fin n) : (LLexpr.var i).eval x = x i := rfl

@[simp, grind =] lemma eval_add (x : Fin n → X) (Φ₁ Φ₂ : LLexpr n) :
    (LLexpr.add Φ₁ Φ₂).eval x = Φ₁.eval x + Φ₂.eval x := rfl

@[simp, grind =] lemma eval_smul (x : Fin n → X) (r : ℝ) (Φ : LLexpr n) :
    (LLexpr.smul r Φ).eval x = r • Φ.eval x := rfl

@[simp, grind =] lemma eval_sup (x : Fin n → X) (Φ₁ Φ₂ : LLexpr n) :
    (LLexpr.sup Φ₁ Φ₂).eval x = Φ₁.eval x ⊔ Φ₂.eval x := rfl

@[simp, grind =] lemma eval_inf (x : Fin n → X) (Φ₁ Φ₂ : LLexpr n) :
    (LLexpr.inf Φ₁ Φ₂).eval x = Φ₁.eval x ⊓ Φ₂.eval x := rfl

@[simp, grind =] lemma eval_neg (x : Fin n → X) (Φ : LLexpr n) :
    Φ.neg.eval x = -Φ.eval x := by
  simp [neg_def]

@[simp, grind =] lemma eval_sub (x : Fin n → X) (Φ₁ Φ₂ : LLexpr n) :
    (Φ₁.sub Φ₂).eval x = Φ₁.eval x - Φ₂.eval x := by
  simp [sub_def, sub_eq_add_neg]

@[simp, grind =] lemma eval_mapVars {m : ℕ} (f : Fin m → Fin n) (x : Fin n → X)
    (Φ : LLexpr m) : (Φ.mapVars f).eval x = Φ.eval (x ∘ f) := by
  induction Φ with
  | zero => rfl
  | var i => rfl
  | add Φ₁ Φ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul r Φ₁ ih => simp [ih]
  | sup Φ₁ Φ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | inf Φ₁ Φ₂ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp, grind =] lemma eval_sumList (x : Fin n → X) (l : List (LLexpr n)) :
    (sumList l).eval x = (l.map fun Φ ↦ Φ.eval x).sum := by
  induction l with
  | nil => simp
  | cons Φ Φs ih => simp [ih]

@[simp, grind =] lemma eval_linComb (x : Fin n → X) (c : Fin n → ℝ) :
    (linComb c).eval x = ∑ k : Fin n, c k • x k := by
  simp [linComb_def, Fin.sum_univ_def, Function.comp_def]

@[simp, grind =] lemma eval_supFin {m : ℕ} (hm : 0 < m) (f : Fin m → LLexpr n)
    (x : Fin n → X) :
    (supFin hm f).eval x =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ (f i).eval x := by
  match m with
  | 0 => exact False.elim (Nat.not_lt_zero 0 hm)
  | 1 =>
    refine le_antisymm (Finset.le_sup' (fun i ↦ (f i).eval x) (Finset.mem_univ 0))
      (Finset.sup'_le _ _ fun i _ ↦ ?_)
    rw [Fin.eq_zero i]
    rfl
  | k + 2 =>
    rw [supFin, eval_sup, eval_supFin (Nat.succ_pos k)]
    refine le_antisymm ?_ ?_
    · exact sup_le (Finset.le_sup' (fun i ↦ (f i).eval x) (Finset.mem_univ 0))
        (Finset.sup'_le _ _ fun i _ ↦
          Finset.le_sup' (fun j ↦ (f j).eval x) (Finset.mem_univ i.succ))
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      cases i using Fin.cases with
      | zero => exact le_sup_left
      | succ j =>
        exact (Finset.le_sup' (fun r : Fin (k + 1) ↦ (f r.succ).eval x)
          (Finset.mem_univ j)).trans le_sup_right

end Evaluation

/-- A lattice-linear expression `Φ : LLexpr n` *vanishes on `X`* if `Φ.eval x = 0` for all
`x : Fin n → X`. -/
def Vanishes {n : ℕ} (Φ : LLexpr n) (X : Type*) [AddCommGroup X] [Lattice X] [Module ℝ X] : Prop :=
  ∀ x : Fin n → X, Φ.eval x = 0

/-- Definitional unfolding of `LLexpr.Vanishes`. -/
lemma vanishes_def {n : ℕ} (Φ : LLexpr n) (X : Type*) [AddCommGroup X] [Lattice X] [Module ℝ X] :
    Φ.Vanishes X = ∀ x : Fin n → X, Φ.eval x = 0 := rfl

@[simp, grind =] theorem vanishes_iff {n : ℕ} (Φ : LLexpr n) (X : Type*) [AddCommGroup X]
    [Lattice X] [Module ℝ X] : Φ.Vanishes X ↔ ∀ x : Fin n → X, Φ.eval x = 0 := Iff.rfl

/-- Two lattice-linear expressions `Φ, Ψ : LLexpr n` are *equivalent* if they evaluate to the same
element at every tuple `x : Fin n → X` in every real vector lattice `X` in universe `u`. -/
def Equiv.{u} {n : ℕ} (Φ Ψ : LLexpr n) : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [PosSMulMono ℝ X] (x : Fin n → X), Φ.eval x = Ψ.eval x

/-- Definitional unfolding of `LLexpr.Equiv`. -/
lemma equiv_def.{u} {n : ℕ} (Φ Ψ : LLexpr n) :
    Φ.Equiv.{u} Ψ = ∀ (X : Type u) [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
      [Module ℝ X] [PosSMulMono ℝ X] (x : Fin n → X), Φ.eval x = Ψ.eval x := rfl

@[simp, grind =] theorem equiv_iff.{u} {n : ℕ} (Φ Ψ : LLexpr n) :
    Φ.Equiv.{u} Ψ ↔ ∀ (X : Type u) [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
      [Module ℝ X] [PosSMulMono ℝ X] (x : Fin n → X), Φ.eval x = Ψ.eval x := Iff.rfl

/-- Reflexivity of `LLexpr.Equiv`. -/
theorem Equiv.refl.{u} {n : ℕ} (Φ : LLexpr n) : Φ.Equiv.{u} Φ := fun _ _ _ _ _ _ _ ↦ rfl

/-- Symmetry of `LLexpr.Equiv`. -/
theorem Equiv.symm.{u} {n : ℕ} {Φ Ψ : LLexpr n} (h : Φ.Equiv.{u} Ψ) : Ψ.Equiv.{u} Φ :=
  fun X _ _ _ _ _ x ↦ (h X x).symm

/-- Transitivity of `LLexpr.Equiv`. -/
theorem Equiv.trans.{u} {n : ℕ} {Φ₁ Φ₂ Φ₃ : LLexpr n}
    (h₁ : Φ₁.Equiv.{u} Φ₂) (h₂ : Φ₂.Equiv.{u} Φ₃) : Φ₁.Equiv.{u} Φ₃ :=
  fun X _ _ _ _ _ x ↦ (h₁ X x).trans (h₂ X x)

end LLexpr

end LatticeLinearExpressions

section ConvexHullAndSupLinear

/-- **Convex-Hull Separation Lemma** (`\label{lem:inconvhull}`): if `p : Fin n → ℝ` satisfies
`∑ j, l j * p j ≤ ⨆ i, ∑ j, l j * a i j` for every linear functional `l : Fin n → ℝ` on a
nonempty finite family `a : Fin m → Fin n → ℝ` (`0 < m`), then `p ∈ convexHull ℝ (Set.range a)`. -/
theorem mem_convexHull_of_forall_le_sup {m n : ℕ} (hm : 0 < m) (a : Fin m → Fin n → ℝ)
    (p : Fin n → ℝ)
    (h : ∀ l : Fin n → ℝ,
      ∑ j, l j * p j ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ ∑ j, l j * a i j) :
    p ∈ convexHull ℝ (Set.range a) := by
  by_contra hp
  have hconv : Convex ℝ (convexHull ℝ (Set.range a)) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ (Set.range a)) :=
    (Set.finite_range a).isClosed_convexHull ℝ
  obtain ⟨f, u, hfa, hfp⟩ := geometric_hahn_banach_closed_point hconv hclosed hp
  let l : Fin n → ℝ := fun j ↦ f (Pi.single j 1)
  have hf_eval : ∀ v : Fin n → ℝ, f v = ∑ j, l j * v j := fun v ↦ by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : (Pi.single j (v j) : Fin n → ℝ) = v j • Pi.single j 1 := by
      ext k
      simp [Pi.single_apply]
    rw [hs, map_smul, smul_eq_mul, mul_comm]
  have hsup_lt :
      (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ ∑ j, l j * a i j) < u := by
    refine (Finset.sup'_lt_iff (H := ⟨⟨0, hm⟩, Finset.mem_univ _⟩)).mpr fun i _ ↦ ?_
    rw [← hf_eval (a i)]
    exact hfa (a i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hp_gt : u < ∑ j, l j * p j := by
    rw [← hf_eval p]
    exact hfp
  exact (hp_gt.trans' hsup_lt).not_ge (h l)

/-- **Convex-Hull Supremum Bound** (`\label{lem:leconvhull}`): if `p` belongs to
`convexHull ℝ (Set.range a)` for a nonempty finite family `a : Fin m → Fin n → ℝ` (`0 < m`), then
in every real vector lattice `X` and for every `x : Fin n → X`,
`∑ j, p j • x j ≤ ⨆ i, ∑ j, a i j • x j`. -/
theorem linearCombination_le_eval_of_mem_convexHull {m n : ℕ} (hm : 0 < m)
    (a : Fin m → Fin n → ℝ) (p : Fin n → ℝ) (hp : p ∈ convexHull ℝ (Set.range a))
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [PosSMulMono ℝ X] (x : Fin n → X) :
    ∑ j, p j • x j ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ ∑ j, a i j • x j := by
  let S : X := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ ∑ j, a i j • x j
  let T : Set (Fin n → ℝ) := {q | ∑ j, q j • x j ≤ S}
  have hsub : Set.range a ⊆ T := by
    rintro _ ⟨i, rfl⟩
    exact Finset.le_sup' (fun i ↦ ∑ j, a i j • x j) (Finset.mem_univ i)
  have hconv : Convex ℝ T := by
    intro q₁ hq₁ q₂ hq₂ c₁ c₂ hc₁ hc₂ hsum
    change ∑ j, (c₁ • q₁ + c₂ • q₂) j • x j ≤ S
    have hlin : ∑ j, (c₁ • q₁ + c₂ • q₂) j • x j =
        c₁ • (∑ j, q₁ j • x j) + c₂ • (∑ j, q₂ j • x j) := by
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        Finset.smul_sum, mul_smul]
    rw [hlin]
    calc c₁ • (∑ j, q₁ j • x j) + c₂ • (∑ j, q₂ j • x j)
        ≤ c₁ • S + c₂ • S := add_le_add
          (smul_le_smul_of_nonneg_left hq₁ hc₁) (smul_le_smul_of_nonneg_left hq₂ hc₂)
      _ = (c₁ + c₂) • S := (add_smul c₁ c₂ S).symm
      _ = S := by rw [hsum, one_smul]
  exact convexHull_min hsub hconv hp

private lemma sup_lin_le_of_forall_real_le {m l n : ℕ} (hm : 0 < m) (hl : 0 < l)
    (a : Fin m → Fin n → ℝ) (b : Fin l → Fin n → ℝ)
    (h : ∀ r : Fin n → ℝ,
      (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ ∑ k, a i k * r k) ≤
        Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun j ↦ ∑ k, b j k * r k)
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [PosSMulMono ℝ X] (x : Fin n → X) :
    (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ ∑ k, a i k • x k) ≤
      Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun j ↦ ∑ k, b j k • x k := by
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  refine linearCombination_le_eval_of_mem_convexHull hl b (a i) ?_ x
  refine mem_convexHull_of_forall_le_sup hl b (a i) fun r ↦ ?_
  have h1 : ∑ k, r k * a i k = ∑ k, a i k * r k := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h2 : ∀ j, ∑ k, r k * b j k = ∑ k, b j k * r k := fun j ↦
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp_rw [h1, h2]
  exact (Finset.le_sup' (fun i' ↦ ∑ k, a i' k * r k) (Finset.mem_univ i)).trans (h r)

/-- **Supremum-of-Linear Transfer Lemma** (`\label{lem:suplin}`): if two finite suprema of real
linear forms agree on all inputs in `ℝⁿ`, then they agree on all inputs in any real vector
lattice `X`. -/
theorem eval_eq_of_forall_real_eq {m l n : ℕ} (hm : 0 < m) (hl : 0 < l)
    (a : Fin m → Fin n → ℝ) (b : Fin l → Fin n → ℝ)
    (h : ∀ r : Fin n → ℝ,
      (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ ∑ k, a i k * r k) =
        Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun j ↦ ∑ k, b j k * r k)
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [PosSMulMono ℝ X] (x : Fin n → X) :
    (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i ↦ ∑ k, a i k • x k) =
      Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun j ↦ ∑ k, b j k • x k :=
  le_antisymm
    (sup_lin_le_of_forall_real_le hm hl a b (fun r ↦ (h r).le) x)
    (sup_lin_le_of_forall_real_le hl hm b a (fun r ↦ (h r).symm.le) x)

end ConvexHullAndSupLinear

section NormalForm

/-- A formal finite supremum of linear combinations `⋁_{i=0}^{m-1} ∑_{k=0}^{n-1} a_{ik} t_k`
in `n` variables with `m > 0`. -/
structure SupLinExpr (n : ℕ) : Type where
  /-- Number of linear forms in the supremum (`0 < m`). -/
  m : ℕ
  /-- Positivity witness ensuring the supremum is nonempty. -/
  hm : 0 < m
  /-- Coefficient matrix of the `m` linear forms in `n` variables. -/
  coeffs : Fin m → Fin n → ℝ

namespace SupLinExpr

/-- Evaluate a `SupLinExpr n` at `x : Fin n → X`. -/
def eval {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Fin n → X) (s : SupLinExpr n) : X :=
  Finset.univ.sup' ⟨⟨0, s.hm⟩, Finset.mem_univ _⟩ fun i ↦ ∑ k, s.coeffs i k • x k

/-- Definitional unfolding of `SupLinExpr.eval`. -/
lemma eval_def {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Fin n → X) (s : SupLinExpr n) :
    s.eval x = Finset.univ.sup' ⟨⟨0, s.hm⟩, Finset.mem_univ _⟩ fun i ↦
      ∑ k, s.coeffs i k • x k := rfl

/-- Realize a `SupLinExpr n` as an explicit `LLexpr n`. -/
def toLLexpr {n : ℕ} (s : SupLinExpr n) : LLexpr n :=
  LLexpr.supFin s.hm fun i ↦ LLexpr.linComb (s.coeffs i)

/-- Definitional unfolding of `SupLinExpr.toLLexpr`. -/
lemma toLLexpr_def {n : ℕ} (s : SupLinExpr n) :
    s.toLLexpr = LLexpr.supFin s.hm fun i ↦ LLexpr.linComb (s.coeffs i) := rfl

@[simp, grind =] lemma eval_toLLexpr {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X]
    [Module ℝ X] (x : Fin n → X) (s : SupLinExpr n) : s.toLLexpr.eval x = s.eval x := by
  simp [toLLexpr_def, eval_def]

/-- The zero linear form represented as a 1-term `SupLinExpr n`. -/
def zero (n : ℕ) : SupLinExpr n where
  m := 1
  hm := Nat.one_pos
  coeffs _ _ := 0

/-- The `i`-th coordinate projection represented as a 1-term `SupLinExpr n`. -/
def var {n : ℕ} (i : Fin n) : SupLinExpr n where
  m := 1
  hm := Nat.one_pos
  coeffs _ k := if k = i then 1 else 0

/-- Pairwise sum of two `SupLinExpr n`s indexed by `Fin (s₁.m * s₂.m)`. -/
def add {n : ℕ} (s₁ s₂ : SupLinExpr n) : SupLinExpr n where
  m := s₁.m * s₂.m
  hm := Nat.mul_pos s₁.hm s₂.hm
  coeffs ij k :=
    s₁.coeffs (finProdFinEquiv.symm ij).1 k + s₂.coeffs (finProdFinEquiv.symm ij).2 k

/-- Disjoint-union supremum of two `SupLinExpr n`s indexed by `Fin (s₁.m + s₂.m)`. -/
def sup {n : ℕ} (s₁ s₂ : SupLinExpr n) : SupLinExpr n where
  m := s₁.m + s₂.m
  hm := Nat.add_pos_left s₁.hm s₂.m
  coeffs ij k := Sum.elim s₁.coeffs s₂.coeffs (finSumFinEquiv.symm ij) k

/-- Nonnegative scalar multiple of a `SupLinExpr n`. -/
def smul {n : ℕ} (r : ℝ) (s : SupLinExpr n) : SupLinExpr n where
  m := s.m
  hm := s.hm
  coeffs i k := r * s.coeffs i k

@[simp, grind =] lemma eval_zero {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Fin n → X) : (zero n).eval x = 0 := by
  rw [eval_def]
  exact Finset.sup'_eq_of_forall _ _ fun i _ ↦ by simp [zero]

@[simp, grind =] lemma eval_var {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Fin n → X) (i : Fin n) : (var i).eval x = x i := by
  rw [eval_def]
  exact Finset.sup'_eq_of_forall _ _ fun _ _ ↦ by simp [var]

/-- Evaluating `s₁.add s₂` yields the sum of the evaluations of `s₁` and `s₂`. -/
lemma eval_add {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] (x : Fin n → X) (s₁ s₂ : SupLinExpr n) :
    (s₁.add s₂).eval x = s₁.eval x + s₂.eval x := by
  rw [eval_def, eval_def, eval_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have h : ∑ k, (s₁.add s₂).coeffs p k • x k =
        (∑ k, s₁.coeffs (finProdFinEquiv.symm p).1 k • x k) +
          (∑ k, s₂.coeffs (finProdFinEquiv.symm p).2 k • x k) := by
      simp [add, add_smul, Finset.sum_add_distrib]
    rw [h]
    exact add_le_add
      (Finset.le_sup' (fun i ↦ ∑ k, s₁.coeffs i k • x k) (Finset.mem_univ _))
      (Finset.le_sup' (fun j ↦ ∑ k, s₂.coeffs j k • x k) (Finset.mem_univ _))
  · refine le_sub_iff_add_le.mp (Finset.sup'_le _ _ fun i _ ↦ ?_)
    refine le_sub_iff_add_le.mpr (le_sub_iff_add_le'.mp (Finset.sup'_le _ _ fun j _ ↦ ?_))
    refine le_sub_iff_add_le'.mpr ?_
    have hp := Finset.le_sup' (fun p ↦ ∑ k, (s₁.add s₂).coeffs p k • x k)
      (Finset.mem_univ (finProdFinEquiv (i, j)))
    have heq : ∑ k, (s₁.add s₂).coeffs (finProdFinEquiv (i, j)) k • x k =
        (∑ k, s₁.coeffs i k • x k) + (∑ k, s₂.coeffs j k • x k) := by
      simp [add, add_smul, Finset.sum_add_distrib]
    exact heq ▸ hp

/-- Evaluating `s₁.sup s₂` yields the supremum of the evaluations of `s₁` and `s₂`. -/
lemma eval_sup {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Fin n → X) (s₁ s₂ : SupLinExpr n) :
    (s₁.sup s₂).eval x = s₁.eval x ⊔ s₂.eval x := by
  rw [eval_def, eval_def, eval_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    cases hp : finSumFinEquiv.symm p with
    | inl i =>
      have heq : ∑ k, (s₁.sup s₂).coeffs p k • x k = ∑ k, s₁.coeffs i k • x k := by
        simp [sup, hp]
      exact heq ▸ (Finset.le_sup' (fun i' ↦ ∑ k, s₁.coeffs i' k • x k) (Finset.mem_univ i)).trans
        le_sup_left
    | inr j =>
      have heq : ∑ k, (s₁.sup s₂).coeffs p k • x k = ∑ k, s₂.coeffs j k • x k := by
        simp [sup, hp]
      exact heq ▸ (Finset.le_sup' (fun j' ↦ ∑ k, s₂.coeffs j' k • x k) (Finset.mem_univ j)).trans
        le_sup_right
  · refine sup_le (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
    · have hl := Finset.le_sup' (fun p ↦ ∑ k, (s₁.sup s₂).coeffs p k • x k)
        (Finset.mem_univ (finSumFinEquiv (Sum.inl i)))
      have heq : ∑ k, (s₁.sup s₂).coeffs (finSumFinEquiv (Sum.inl i)) k • x k =
          ∑ k, s₁.coeffs i k • x k := by
        simp [sup]
      exact heq ▸ hl
    · have hr := Finset.le_sup' (fun p ↦ ∑ k, (s₁.sup s₂).coeffs p k • x k)
        (Finset.mem_univ (finSumFinEquiv (Sum.inr j)))
      have heq : ∑ k, (s₁.sup s₂).coeffs (finSumFinEquiv (Sum.inr j)) k • x k =
          ∑ k, s₂.coeffs j k • x k := by
        simp [sup]
      exact heq ▸ hr

/-- Evaluating `s.smul r` for `0 ≤ r` yields `r • s.eval x`. -/
lemma eval_smul_of_nonneg {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [PosSMulMono ℝ X] {r : ℝ} (hr : 0 ≤ r) (x : Fin n → X) (s : SupLinExpr n) :
    (s.smul r).eval x = r • s.eval x := by
  have hsum : ∀ i, ∑ k, (s.smul r).coeffs i k • x k = r • ∑ k, s.coeffs i k • x k := fun i ↦ by
    simp [smul, Finset.smul_sum, mul_smul]
  rw [eval_def, eval_def]
  simp_rw [hsum]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [zero_smul]
    exact Finset.sup'_const _ _
  · refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun i _ ↦
        smul_le_smul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ ∑ k, s.coeffs j k • x k) (Finset.mem_univ i)) hr
    · have hle : (Finset.univ.sup' ⟨⟨0, s.hm⟩, Finset.mem_univ _⟩
          fun i ↦ ∑ k, s.coeffs i k • x k) ≤
          r⁻¹ • Finset.univ.sup' ⟨⟨0, (s.smul r).hm⟩, Finset.mem_univ _⟩
            fun i ↦ r • ∑ k, s.coeffs i k • x k := by
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        calc ∑ k, s.coeffs i k • x k
            = r⁻¹ • (r • ∑ k, s.coeffs i k • x k) := (inv_smul_smul₀ hr_pos.ne' _).symm
          _ ≤ r⁻¹ • Finset.univ.sup' ⟨⟨0, (s.smul r).hm⟩, Finset.mem_univ _⟩
              fun j ↦ r • ∑ k, s.coeffs j k • x k :=
            smul_le_smul_of_nonneg_left
              (Finset.le_sup' (fun j ↦ r • ∑ k, s.coeffs j k • x k) (Finset.mem_univ i))
              (inv_nonneg.mpr hr)
      calc r • Finset.univ.sup' ⟨⟨0, s.hm⟩, Finset.mem_univ _⟩ (fun i ↦ ∑ k, s.coeffs i k • x k)
          ≤ r • (r⁻¹ • Finset.univ.sup' ⟨⟨0, (s.smul r).hm⟩, Finset.mem_univ _⟩
              fun j ↦ r • ∑ k, s.coeffs j k • x k) :=
            smul_le_smul_of_nonneg_left hle hr
        _ = Finset.univ.sup' ⟨⟨0, (s.smul r).hm⟩, Finset.mem_univ _⟩
              fun j ↦ r • ∑ k, s.coeffs j k • x k :=
            smul_inv_smul₀ hr_pos.ne' _

end SupLinExpr

namespace LLexpr

/-- Normal form for a lattice-linear expression: a difference `pos - neg` of two finite suprema
of linear combinations (`SupLinExpr n`). -/
@[ext]
structure NormalForm (n : ℕ) : Type where
  /-- Positive supremum-of-linear term. -/
  pos : SupLinExpr n
  /-- Negative supremum-of-linear term. -/
  neg : SupLinExpr n

namespace NormalForm

/-- Evaluate a `NormalForm n` at `x : Fin n → X` as `nf.pos.eval x - nf.neg.eval x`. -/
def eval {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Fin n → X) (nf : NormalForm n) : X :=
  nf.pos.eval x - nf.neg.eval x

/-- Definitional unfolding of `LLexpr.NormalForm.eval`. -/
lemma eval_def {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Fin n → X) (nf : NormalForm n) :
    nf.eval x = nf.pos.eval x - nf.neg.eval x := rfl

/-- Realize a `NormalForm n` as an explicit `LLexpr n` of the form `pos - neg`. -/
def toLLexpr {n : ℕ} (nf : NormalForm n) : LLexpr n :=
  nf.pos.toLLexpr.sub nf.neg.toLLexpr

/-- Definitional unfolding of `LLexpr.NormalForm.toLLexpr`. -/
lemma toLLexpr_def {n : ℕ} (nf : NormalForm n) :
    nf.toLLexpr = nf.pos.toLLexpr.sub nf.neg.toLLexpr := rfl

@[simp, grind =] lemma eval_toLLexpr {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X]
    [Module ℝ X] (x : Fin n → X) (nf : NormalForm n) : nf.toLLexpr.eval x = nf.eval x := by
  simp [toLLexpr_def, eval_def]

/-- Normal form for `LLexpr.zero`. -/
def zero (n : ℕ) : NormalForm n := ⟨SupLinExpr.zero n, SupLinExpr.zero n⟩

/-- Normal form for `LLexpr.var i`. -/
def var {n : ℕ} (i : Fin n) : NormalForm n := ⟨SupLinExpr.var i, SupLinExpr.zero n⟩

/-- Normal form sum `(pos₁ - neg₁) + (pos₂ - neg₂) = (pos₁ + pos₂) - (neg₁ + neg₂)`. -/
def add {n : ℕ} (nf₁ nf₂ : NormalForm n) : NormalForm n :=
  ⟨nf₁.pos.add nf₂.pos, nf₁.neg.add nf₂.neg⟩

/-- Normal form negation `-(pos - neg) = neg - pos`. -/
def negate {n : ℕ} (nf : NormalForm n) : NormalForm n := ⟨nf.neg, nf.pos⟩

/-- Normal form scalar multiplication `r • (pos - neg)`. -/
noncomputable def smul {n : ℕ} (r : ℝ) (nf : NormalForm n) : NormalForm n :=
  if 0 ≤ r then ⟨nf.pos.smul r, nf.neg.smul r⟩
  else ⟨nf.neg.smul (-r), nf.pos.smul (-r)⟩

/-- Normal form supremum `(pos₁ - neg₁) ⊔ (pos₂ - neg₂) = ((pos₁ + neg₂) ⊔ (pos₂ + neg₁)) -
(neg₁ + neg₂)`. -/
def sup {n : ℕ} (nf₁ nf₂ : NormalForm n) : NormalForm n :=
  ⟨(nf₁.pos.add nf₂.neg).sup (nf₂.pos.add nf₁.neg), nf₁.neg.add nf₂.neg⟩

/-- Normal form infimum `nf₁ ⊓ nf₂ = -((-nf₁) ⊔ (-nf₂))`. -/
def inf {n : ℕ} (nf₁ nf₂ : NormalForm n) : NormalForm n :=
  (nf₁.negate.sup nf₂.negate).negate

/-- Evaluating `NormalForm.zero n` yields `0`. -/
lemma eval_zero {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Fin n → X) : (zero n).eval x = 0 := by
  simp [eval_def, zero]

/-- Evaluating `NormalForm.var i` yields `x i`. -/
lemma eval_var {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Fin n → X) (i : Fin n) : (var i).eval x = x i := by
  simp [eval_def, var]

/-- Evaluating `nf₁.add nf₂` yields `nf₁.eval x + nf₂.eval x`. -/
lemma eval_add {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] (x : Fin n → X) (nf₁ nf₂ : NormalForm n) :
    (nf₁.add nf₂).eval x = nf₁.eval x + nf₂.eval x := by
  simp only [eval_def, add, SupLinExpr.eval_add]
  abel

/-- Evaluating `nf.negate` yields `-nf.eval x`. -/
lemma eval_negate {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (x : Fin n → X) (nf : NormalForm n) : nf.negate.eval x = -nf.eval x := by
  simp only [eval_def, negate]
  abel

/-- Evaluating `nf.smul r` yields `r • nf.eval x`. -/
lemma eval_smul {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [PosSMulMono ℝ X] (r : ℝ) (x : Fin n → X) (nf : NormalForm n) :
    (nf.smul r).eval x = r • nf.eval x := by
  unfold smul
  split_ifs with hr
  · simp only [eval_def, SupLinExpr.eval_smul_of_nonneg hr]
    rw [smul_sub]
  · have hnr : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hr)
    simp only [eval_def, SupLinExpr.eval_smul_of_nonneg hnr]
    rw [neg_smul, neg_smul, smul_sub]
    abel

/-- Evaluating `nf₁.sup nf₂` yields `nf₁.eval x ⊔ nf₂.eval x`. -/
lemma eval_sup {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] (x : Fin n → X) (nf₁ nf₂ : NormalForm n) :
    (nf₁.sup nf₂).eval x = nf₁.eval x ⊔ nf₂.eval x := by
  simp only [eval_def, sup, SupLinExpr.eval_sup, SupLinExpr.eval_add]
  refine sub_eq_iff_eq_add.mpr ?_
  rw [sup_add]
  congr 1 <;> abel

/-- Evaluating `nf₁.inf nf₂` yields `nf₁.eval x ⊓ nf₂.eval x`. -/
lemma eval_inf {n : ℕ} {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] (x : Fin n → X) (nf₁ nf₂ : NormalForm n) :
    (nf₁.inf nf₂).eval x = nf₁.eval x ⊓ nf₂.eval x := by
  simp only [inf, eval_negate, eval_sup, neg_sup, neg_neg]

end NormalForm

/-- Predicate asserting that `Φ : LLexpr n` is syntactically in normal form `pos - neg`. -/
def IsNormalForm {n : ℕ} (Φ : LLexpr n) : Prop :=
  ∃ nf : NormalForm n, Φ = nf.toLLexpr

/-- Definitional unfolding of `LLexpr.IsNormalForm`. -/
lemma isNormalForm_def {n : ℕ} (Φ : LLexpr n) :
    Φ.IsNormalForm = ∃ nf : NormalForm n, Φ = nf.toLLexpr := rfl

@[simp, grind =] theorem isNormalForm_iff {n : ℕ} (Φ : LLexpr n) :
    Φ.IsNormalForm ↔ ∃ nf : NormalForm n, Φ = nf.toLLexpr := Iff.rfl

/-- Every `nf.toLLexpr` is in normal form. -/
theorem NormalForm.isNormalForm_toLLexpr {n : ℕ} (nf : NormalForm n) :
    nf.toLLexpr.IsNormalForm := ⟨nf, rfl⟩

/-- Compute the canonical `LLexpr.NormalForm n` of any formal expression `Φ : LLexpr n`. -/
noncomputable def normalize {n : ℕ} : LLexpr n → NormalForm n
  | .zero => NormalForm.zero n
  | .var i => NormalForm.var i
  | .add Φ₁ Φ₂ => (normalize Φ₁).add (normalize Φ₂)
  | .smul r Φ => (normalize Φ).smul r
  | .sup Φ₁ Φ₂ => (normalize Φ₁).sup (normalize Φ₂)
  | .inf Φ₁ Φ₂ => (normalize Φ₁).inf (normalize Φ₂)

/-- Definitional unfolding of `LLexpr.normalize`. -/
lemma normalize_def {n : ℕ} (Φ : LLexpr n) :
    Φ.normalize = match Φ with
      | .zero => NormalForm.zero n
      | .var i => NormalForm.var i
      | .add Φ₁ Φ₂ => Φ₁.normalize.add Φ₂.normalize
      | .smul r Φ₁ => Φ₁.normalize.smul r
      | .sup Φ₁ Φ₂ => Φ₁.normalize.sup Φ₂.normalize
      | .inf Φ₁ Φ₂ => Φ₁.normalize.inf Φ₂.normalize := by
  cases Φ <;> rfl

/-- Evaluating `Φ.normalize` equals evaluating `Φ` in every real vector lattice `X`. -/
theorem eval_normalize {n : ℕ} (Φ : LLexpr n) {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] (x : Fin n → X) :
    Φ.normalize.eval x = Φ.eval x := by
  induction Φ with
  | zero => dsimp only [normalize]; simp [NormalForm.eval_zero]
  | var i => dsimp only [normalize]; simp [NormalForm.eval_var]
  | add Φ₁ Φ₂ ih₁ ih₂ => dsimp only [normalize]; simp [NormalForm.eval_add, ih₁, ih₂]
  | smul r Φ₁ ih => dsimp only [normalize]; simp [NormalForm.eval_smul, ih]
  | sup Φ₁ Φ₂ ih₁ ih₂ => dsimp only [normalize]; simp [NormalForm.eval_sup, ih₁, ih₂]
  | inf Φ₁ Φ₂ ih₁ ih₂ => dsimp only [normalize]; simp [NormalForm.eval_inf, ih₁, ih₂]

/-- **Normal Form Theorem** (`\label{thm:normalize}`): every `Φ : LLexpr n` admits a normal form
`nf : LLexpr.NormalForm n` evaluating identically to `Φ` in every real vector lattice `X`. -/
theorem normalize_eval.{u} {n : ℕ} (Φ : LLexpr n) :
    ∃ nf : NormalForm n, ∀ (X : Type u) [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
      [Module ℝ X] [PosSMulMono ℝ X] (x : Fin n → X), Φ.eval x = nf.eval x :=
  ⟨Φ.normalize, fun _ _ _ _ _ _ x ↦ (Φ.eval_normalize x).symm⟩

/-- Every `Φ : LLexpr n` is equivalent to a formal expression `Ψ` satisfying `Ψ.IsNormalForm`. -/
theorem exists_isNormalForm_equiv.{u} {n : ℕ} (Φ : LLexpr n) :
    ∃ Ψ : LLexpr n, Ψ.IsNormalForm ∧ Φ.Equiv.{u} Ψ :=
  ⟨Φ.normalize.toLLexpr, Φ.normalize.isNormalForm_toLLexpr, fun _ _ _ _ _ _ x ↦ by
    rw [NormalForm.eval_toLLexpr, Φ.eval_normalize]⟩

/-- **Vanishing Lattice-Linear Expression Theorem** (`\label{thm:llexpr_zero}`): any lattice-linear
expression `Φ : LLexpr n` that vanishes on `ℝ` vanishes on every real vector lattice `X`. -/
theorem vanishes_of_vanishes_real {n : ℕ} {Φ : LLexpr n} (hΦ : Φ.Vanishes ℝ)
    (X : Type*) [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [PosSMulMono ℝ X] : Φ.Vanishes X := by
  intro x
  let nf := Φ.normalize
  have hreal : ∀ r : Fin n → ℝ, nf.pos.eval r = nf.neg.eval r := fun r ↦ by
    have hr0 : nf.eval r = 0 := (Φ.eval_normalize r).trans (hΦ r)
    exact sub_eq_zero.mp hr0
  have heq : nf.pos.eval x = nf.neg.eval x :=
    eval_eq_of_forall_real_eq nf.pos.hm nf.neg.hm nf.pos.coeffs nf.neg.coeffs
      (fun r ↦ by simpa [SupLinExpr.eval_def] using hreal r) x
  have hnf0 : nf.eval x = 0 := sub_eq_zero.mpr heq
  exact (Φ.eval_normalize x).symm.trans hnf0

/-- Any lattice-linear expression `Φ : LLexpr n` that is nonnegative on `ℝⁿ` is nonnegative at
every `x : Fin n → X` in every real vector lattice `X`. -/
theorem nonneg_of_nonneg_real {n : ℕ} {Φ : LLexpr n}
    (hΦ : ∀ r : Fin n → ℝ, 0 ≤ Φ.eval r)
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [PosSMulMono ℝ X] (x : Fin n → X) : 0 ≤ Φ.eval x := by
  let Ψ : LLexpr n := .inf Φ .zero
  have hΨ : Ψ.Vanishes ℝ := fun r ↦ by
    simp [Ψ, inf_eq_right.mpr (hΦ r)]
  have hX : Ψ.eval x = 0 := vanishes_of_vanishes_real hΨ X x
  exact inf_eq_right.mp (by simpa [Ψ] using hX)

/-- Any inequality `Φ.eval r ≤ Ψ.eval r` valid for all `r : Fin n → ℝ` holds in every real vector
lattice `X`. -/
theorem le_of_le_real {n : ℕ} {Φ Ψ : LLexpr n}
    (h : ∀ r : Fin n → ℝ, Φ.eval r ≤ Ψ.eval r)
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [PosSMulMono ℝ X] (x : Fin n → X) : Φ.eval x ≤ Ψ.eval x := by
  have hdiff : ∀ r : Fin n → ℝ, 0 ≤ (Ψ.sub Φ).eval r := fun r ↦ by
    simpa [LLexpr.eval_sub] using sub_nonneg.mpr (h r)
  have hX : 0 ≤ (Ψ.sub Φ).eval x := nonneg_of_nonneg_real hdiff x
  simpa [LLexpr.eval_sub, sub_nonneg] using hX

end LLexpr

end NormalForm

section VectorSublatticeClosure

/-- A **vector sublattice** of a real vector space equipped with a lattice structure `X`:
an `ℝ`-submodule closed under binary suprema `⊔` and infima `⊓`. -/
structure VectorSublattice (X : Type*) [AddCommGroup X] [Lattice X] [Module ℝ X]
    extends Submodule ℝ X where
  /-- Closure under binary supremum `⊔`. -/
  sup_mem' : ∀ ⦃x y : X⦄, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier
  /-- Closure under binary infimum `⊓`. -/
  inf_mem' : ∀ ⦃x y : X⦄, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier

/-- Underlying `ℝ`-submodule of a `VectorSublattice`. -/
add_decl_doc VectorSublattice.toSubmodule

namespace VectorSublattice

variable {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]

/-- `SetLike` instance viewing a `VectorSublattice X` as a subset of `X`. -/
instance instSetLike : SetLike (VectorSublattice X) X where
  coe L := L.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr; exact SetLike.coe_injective h

/-- Partial order on `VectorSublattice X` by subset inclusion. -/
instance instPartialOrder : PartialOrder (VectorSublattice X) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

/-- Extensionality for `VectorSublattice X`. -/
@[ext] theorem ext {L₁ L₂ : VectorSublattice X} (h : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ :=
  SetLike.ext h

/-- `AddSubgroupClass` instance for `VectorSublattice X`. -/
instance instAddSubgroupClass : AddSubgroupClass (VectorSublattice X) X where
  add_mem {L _ _} hx hy := L.add_mem' hx hy
  zero_mem L := L.zero_mem'
  neg_mem {L _} hx := L.toSubmodule.neg_mem hx

/-- `SMulMemClass` instance for `VectorSublattice X`. -/
instance instSMulMemClass : SMulMemClass (VectorSublattice X) ℝ X where
  smul_mem := fun {L} r _ hx ↦ L.smul_mem' r hx

/-- A `VectorSublattice X` is closed under binary suprema. -/
theorem sup_mem {L : VectorSublattice X} {x y : X} (hx : x ∈ L) (hy : y ∈ L) : x ⊔ y ∈ L :=
  L.sup_mem' hx hy

/-- A `VectorSublattice X` is closed under binary infima. -/
theorem inf_mem {L : VectorSublattice X} {x y : X} (hx : x ∈ L) (hy : y ∈ L) : x ⊓ y ∈ L :=
  L.inf_mem' hx hy

/-- Greatest vector sublattice `⊤` equal to the whole space `X`. -/
instance instTop : Top (VectorSublattice X) where
  top :=
    { toSubmodule := ⊤
      sup_mem' := fun _ _ _ _ ↦ trivial
      inf_mem' := fun _ _ _ _ ↦ trivial }

@[simp] lemma mem_top (x : X) : x ∈ (⊤ : VectorSublattice X) := trivial

/-- Intersection `sInf` of an arbitrary family of vector sublattices. -/
instance instInfSet : InfSet (VectorSublattice X) where
  sInf S :=
    { carrier := ⋂ L ∈ S, (L : Set X)
      zero_mem' := Set.mem_iInter₂.mpr fun L _ ↦ zero_mem L
      add_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun L hL ↦
        add_mem (Set.mem_iInter₂.mp hx L hL) (Set.mem_iInter₂.mp hy L hL)
      smul_mem' := fun r _ hx ↦ Set.mem_iInter₂.mpr fun L hL ↦
        SMulMemClass.smul_mem r (Set.mem_iInter₂.mp hx L hL)
      sup_mem' := fun _ _ hx hy ↦ Set.mem_iInter₂.mpr fun L hL ↦
        L.sup_mem (Set.mem_iInter₂.mp hx L hL) (Set.mem_iInter₂.mp hy L hL)
      inf_mem' := fun _ _ hx hy ↦ Set.mem_iInter₂.mpr fun L hL ↦
        L.inf_mem (Set.mem_iInter₂.mp hx L hL) (Set.mem_iInter₂.mp hy L hL) }

@[simp] lemma mem_sInf {S : Set (VectorSublattice X)} {x : X} :
    x ∈ sInf S ↔ ∀ L ∈ S, x ∈ L := Set.mem_iInter₂

/-- Subset-inclusion characterization of `≤` on `VectorSublattice X`. -/
theorem le_iff {L₁ L₂ : VectorSublattice X} : L₁ ≤ L₂ ↔ ∀ x ∈ L₁, x ∈ L₂ := Iff.rfl

/-- Complete lattice structure on `VectorSublattice X` ordered by inclusion. -/
noncomputable instance instCompleteLattice : CompleteLattice (VectorSublattice X) :=
  { completeLatticeOfInf (VectorSublattice X) fun _ ↦
      ⟨fun L hL _ hx ↦ mem_sInf.mp hx L hL, fun _ hM _ hx ↦ mem_sInf.mpr fun _ hL ↦ hM hL hx⟩ with
    le := (· ≤ ·)
    lt := (· < ·)
    top := instTop.top
    le_top := fun _ _ _ ↦ trivial }

end VectorSublattice

section Closure

variable {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]

/-- The smallest `VectorSublattice X` containing `S : Set X`. -/
noncomputable def sublatticeClosure (S : Set X) : VectorSublattice X :=
  sInf {L : VectorSublattice X | S ⊆ L}

/-- Definitional unfolding of `sublatticeClosure`. -/
lemma sublatticeClosure_def (S : Set X) :
    sublatticeClosure S = sInf {L : VectorSublattice X | S ⊆ L} := rfl

/-- Every element of `S` belongs to `sublatticeClosure S`. -/
theorem subset_sublatticeClosure (S : Set X) : S ⊆ sublatticeClosure S := fun _ hx ↦
  VectorSublattice.mem_sInf.mpr fun _ hL ↦ hL hx

/-- `sublatticeClosure S` is contained in any vector sublattice containing `S`. -/
theorem sublatticeClosure_le {S : Set X} {L : VectorSublattice X} (h : S ⊆ L) :
    sublatticeClosure S ≤ L :=
  fun _ hx ↦ VectorSublattice.mem_sInf.mp hx L h

/-- Every evaluation `Φ.eval x` with `∀ i, x i ∈ S` lies in `sublatticeClosure S`. -/
theorem llexpr_eval_mem_sublatticeClosure {S : Set X} {n : ℕ} (Φ : LLexpr n) {x : Fin n → X}
    (hx : ∀ i, x i ∈ S) : Φ.eval x ∈ sublatticeClosure S := by
  induction Φ with
  | zero => exact zero_mem _
  | var i => exact subset_sublatticeClosure S (hx i)
  | add Φ₁ Φ₂ ih₁ ih₂ => exact add_mem ih₁ ih₂
  | smul r Φ₁ ih => exact SMulMemClass.smul_mem r ih
  | sup Φ₁ Φ₂ ih₁ ih₂ => exact VectorSublattice.sup_mem ih₁ ih₂
  | inf Φ₁ Φ₂ ih₁ ih₂ => exact VectorSublattice.inf_mem ih₁ ih₂

private lemma exists_llexpr_binOp {S : Set X}
    (op : ∀ {n : ℕ}, LLexpr n → LLexpr n → LLexpr n) (f : X → X → X)
    (hop : ∀ {n : ℕ} (Φ₁ Φ₂ : LLexpr n) (x : Fin n → X),
      (op Φ₁ Φ₂).eval x = f (Φ₁.eval x) (Φ₂.eval x))
    {y₁ y₂ : X}
    (hy₁ : ∃ (n : ℕ) (Φ : LLexpr n) (x : Fin n → X), (∀ i, x i ∈ S) ∧ Φ.eval x = y₁)
    (hy₂ : ∃ (n : ℕ) (Φ : LLexpr n) (x : Fin n → X), (∀ i, x i ∈ S) ∧ Φ.eval x = y₂) :
    ∃ (n : ℕ) (Φ : LLexpr n) (x : Fin n → X), (∀ i, x i ∈ S) ∧ Φ.eval x = f y₁ y₂ := by
  obtain ⟨n₁, Φ₁, x₁, hx₁, rfl⟩ := hy₁
  obtain ⟨n₂, Φ₂, x₂, hx₂, rfl⟩ := hy₂
  let x : Fin (n₁ + n₂) → X := Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm
  have hx : ∀ i, x i ∈ S := fun i ↦ by
    cases h : finSumFinEquiv.symm i with
    | inl i₁ => simp only [x, Function.comp_apply, h, Sum.elim_inl]; exact hx₁ i₁
    | inr i₂ => simp only [x, Function.comp_apply, h, Sum.elim_inr]; exact hx₂ i₂
  refine ⟨n₁ + n₂, op (Φ₁.mapVars (Fin.castAdd n₂)) (Φ₂.mapVars (Fin.natAdd n₁)), x, hx, ?_⟩
  have h1 : x ∘ Fin.castAdd n₂ = x₁ := funext fun i ↦ by
    simp [x, finSumFinEquiv_symm_apply_castAdd]
  have h2 : x ∘ Fin.natAdd n₁ = x₂ := funext fun i ↦ by
    simp [x, finSumFinEquiv_symm_apply_natAdd]
  rw [hop, LLexpr.eval_mapVars, LLexpr.eval_mapVars, h1, h2]

/-- **Sublattice-Closure Characterization**: an element `y : X` lies in the vector sublattice
generated by `S : Set X` if and only if `y = Φ.eval x` for some `n : ℕ`, `Φ : LLexpr n`, and
`x : Fin n → X` with `∀ i, x i ∈ S`. -/
theorem mem_sublatticeClosure_iff_exists_llexpr {S : Set X} {y : X} :
    y ∈ sublatticeClosure S ↔
      ∃ (n : ℕ) (Φ : LLexpr n) (x : Fin n → X), (∀ i, x i ∈ S) ∧ Φ.eval x = y := by
  refine ⟨fun hy ↦ ?_, fun ⟨_, Φ, x, hx, hxy⟩ ↦ hxy ▸ llexpr_eval_mem_sublatticeClosure Φ hx⟩
  let T : Set X := {z | ∃ (n : ℕ) (Φ : LLexpr n) (x : Fin n → X), (∀ i, x i ∈ S) ∧ Φ.eval x = z}
  let L : VectorSublattice X :=
    { carrier := T
      zero_mem' := ⟨0, .zero, Fin.elim0, fun i ↦ Fin.elim0 i, rfl⟩
      add_mem' := fun hx hy ↦
        exists_llexpr_binOp LLexpr.add (· + ·) (fun Φ₁ Φ₂ x ↦ LLexpr.eval_add x Φ₁ Φ₂) hx hy
      smul_mem' := by
        rintro r _ ⟨n, Φ, x, hx, rfl⟩
        exact ⟨n, .smul r Φ, x, hx, rfl⟩
      sup_mem' := fun {_ _} hx hy ↦
        exists_llexpr_binOp LLexpr.sup (· ⊔ ·) (fun Φ₁ Φ₂ x ↦ LLexpr.eval_sup x Φ₁ Φ₂) hx hy
      inf_mem' := fun {_ _} hx hy ↦
        exists_llexpr_binOp LLexpr.inf (· ⊓ ·) (fun Φ₁ Φ₂ x ↦ LLexpr.eval_inf x Φ₁ Φ₂) hx hy }
  have hSL : S ⊆ L := fun z hz ↦ ⟨1, .var 0, fun _ ↦ z, fun _ ↦ hz, rfl⟩
  exact VectorSublattice.le_iff.mp (sublatticeClosure_le hSL) y hy

end Closure

end VectorSublatticeClosure

section ArchimedeanProperty

/-- Characterization of `IsArchimedeanLatticeGroup G` matching `\label{def:arch2}`: in an additive
$\ell$-group `G`, `IsArchimedeanLatticeGroup G` holds iff whenever `x, y : G` satisfy `n • y ≤ x`
for all `n : ℕ`, we have `y ≤ 0`. -/
theorem isArchimedeanLatticeGroup_iff_forall_nsmul_le_nonpos {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] :
    IsArchimedeanLatticeGroup G ↔ ∀ x y : G, (∀ n : ℕ, n • y ≤ x) → y ≤ 0 := by
  refine ⟨fun hArch x y hbound ↦ ?_, fun h ↦ ⟨fun x y hx _ hbound ↦ le_antisymm (h y x hbound) hx⟩⟩
  have hx0 : 0 ≤ x := by simpa only [zero_nsmul] using hbound 0
  have hpos : ∀ n : ℕ, n • y⁺ ≤ x := fun n ↦ by
    rw [← nsmul_posPart]
    exact sup_le (hbound n) hx0
  exact posPart_eq_zero.mp (hArch.eq_zero_of_forall_nsmul_le (posPart_nonneg y) hx0 hpos)

/-- Positive benchmark (`main.tex` Section 3.2): `ℝ × ℝ` with the pointwise order is an Archimedean
lattice-ordered group (`IsArchimedeanLatticeGroup (ℝ × ℝ)`), and simultaneously serves as a
concrete non-linearly-ordered real vector lattice witness. -/
theorem isArchimedeanLatticeGroup_real_prod : IsArchimedeanLatticeGroup (ℝ × ℝ) :=
  inferInstance

/-- Concrete verification of `LLexpr.vanishes_of_vanishes_real` on the non-linearly-ordered real
vector lattice `ℝ × ℝ`: the identity `x ⊔ y + x ⊓ y = x + y` transfers from `ℝ` to `ℝ × ℝ`. -/
theorem add_eq_sup_add_inf_real_prod (x y : ℝ × ℝ) : x ⊔ y + x ⊓ y = x + y := by
  let Φ : LLexpr 2 := ((LLexpr.sup (.var 0) (.var 1)).add (.inf (.var 0) (.var 1))).sub
    ((LLexpr.var 0).add (.var 1))
  have hR : Φ.Vanishes ℝ := fun r ↦ by
    simp only [Φ, LLexpr.eval_sub, LLexpr.eval_add, LLexpr.eval_sup, LLexpr.eval_inf,
      LLexpr.eval_var]
    linarith [max_add_min (r 0) (r 1)]
  have hProd := Φ.vanishes_of_vanishes_real hR (ℝ × ℝ) (Fin.cases x fun _ ↦ y)
  simp only [Φ, LLexpr.eval_sub, LLexpr.eval_add, LLexpr.eval_sup, LLexpr.eval_inf,
    LLexpr.eval_var, sub_eq_zero] at hProd
  exact hProd

/-- Separation benchmark (`main.tex` Section 3.2): `ℝ × ℝ` is NOT `Archimedean` in the sense of
Mathlib's `Archimedean` class (`\label{def:arch1}`), demonstrating that `IsArchimedeanLatticeGroup`
is strictly weaker than `Archimedean` outside linearly ordered groups (where
`isArchimedeanLatticeGroup_iff_archimedean` establishes their equivalence). -/
theorem not_archimedean_real_prod : ¬ Archimedean (ℝ × ℝ) := by
  intro h
  have hy : ((0, 0) : ℝ × ℝ) < (1, 0) :=
    lt_of_le_of_ne ⟨zero_le_one, le_rfl⟩ (by simp)
  obtain ⟨n, hn⟩ := @Archimedean.arch (ℝ × ℝ) _ _ h (0, 1) (1, 0) hy
  have hn2 : (1 : ℝ) ≤ (n • ((1, 0) : ℝ × ℝ)).2 := hn.2
  simp at hn2
  linarith

end ArchimedeanProperty

end VectorLattice

end Papers.arxiv_2608_07388
