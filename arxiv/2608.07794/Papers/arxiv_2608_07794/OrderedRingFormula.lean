module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_07794.Hemihedra
public import Papers.arxiv_2608_07794.SetAlgebra
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Formula

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
import TauCeti.ModelTheory.Order

/-!
# Syntactic Ordered-Ring Formulas and Formula-Level Quantifier Elimination

Constructs quantifier-free first-order formulas `Convex.RealQFFormula d` in the language of ordered
rings `FirstOrder.Language.ring.sum FirstOrder.Language.order` with real parameters, syntactic
translation from `Convex.QFAffineFormula d`, syntactic existential quantifier elimination via
`TauCeti.exists_isQF_realize_iff`, and explicit formula-level transformers for scalar
multiplication, Minkowski sums, positive/nonnegative homogenizations, positive geometric joins, and
Carathéodory convex hulls.

## Main declarations

- `Convex.RealQFFormula`: quantifier-free ordered-ring formulas over `Fin d → ℝ`, Boolean
  operations (`bot`, `top`, `not`, `or`, `and`, `biUnion`, `biInter`), and `elimExistsFinite`.
- `Convex.RealQFFormula.smul`, `Convex.RealQFFormula.add`,
  `Convex.RealQFFormula.posHomogenize`, `Convex.RealQFFormula.nonnegHomogenize`,
  `Convex.RealQFFormula.posGeomJoin`, `Convex.RealQFFormula.convexHull`: syntactic ordered-ring
  formula transformers matching Proposition 2.21 (`prop:closure-under-ops`).
- `Convex.QFAffineFormula.toRealQFFormula`, `Convex.QFAffineFormula.realizeSet_toRealQFFormula`:
  choice-free syntactic translation from affine formulas to `RealQFFormula d`.

## Source correspondence

- `rem:BSS` (`arxiv-intro.tex`, lines 440–453): `Convex.RealQFFormula`,
  `Convex.QFAffineFormula.toRealQFFormula`.
- `prop:closure-under-ops` (`arxiv-system-algebra.tex`, lines 1335–1416):
  `Convex.RealQFFormula.elimExistsFinite`, `Convex.RealQFFormula.smul`, `Convex.RealQFFormula.add`,
  `Convex.RealQFFormula.posHomogenize`, `Convex.RealQFFormula.nonnegHomogenize`,
  `Convex.RealQFFormula.posGeomJoin`, `Convex.RealQFFormula.convexHull`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07794
open Set _root_.Convex
open scoped Pointwise

namespace Convex

/-- Scoped ordered-ring first-order structure instance on `ℝ` for `(Language.ring.sum
Language.order)`. -/
scoped instance instCompatibleRingReal : FirstOrder.Ring.CompatibleRing ℝ :=
  FirstOrder.Ring.compatibleRingOfRing ℝ

/-- Scoped order structure instance on `ℝ` for `(Language.ring.sum Language.order)`. -/
scoped instance instOrderStructureReal : FirstOrder.Language.order.Structure ℝ :=
  FirstOrder.Language.orderStructure ℝ

/-- Quantifier-free first-order formulas in the language of ordered rings
`FirstOrder.Language.ring.sum FirstOrder.Language.order` with real parameters in `ℝ` and `d` free
coordinate variables in `Fin d`. -/
@[expose] def RealQFFormula (d : ℕ) : Type :=
  {ψ : (FirstOrder.Language.ring.sum FirstOrder.Language.order).Formula (ℝ ⊕ Fin d) // ψ.IsQF}

namespace RealQFFormula

/-- First-order terms in the language of ordered rings over variable alphabet `α`. -/
abbrev Term (α : Type*) : Type _ :=
  (FirstOrder.Language.ring.sum FirstOrder.Language.order).Term α

/-- First-order formulas in the language of ordered rings over variable alphabet `α`. -/
abbrev Formula (α : Type*) : Type _ :=
  (FirstOrder.Language.ring.sum FirstOrder.Language.order).Formula α

/-- The subset `{x : Fin d → ℝ | φ.1.Realize (Sum.elim id x)}` cut out by `φ : RealQFFormula d`. -/
def realizeSet {d : ℕ} (φ : RealQFFormula d) : Set (Fin d → ℝ) :=
  {x | φ.1.Realize (Sum.elim id x)}

theorem realizeSet_def {d : ℕ} (φ : RealQFFormula d) :
    φ.realizeSet = {x | φ.1.Realize (Sum.elim id x)} := by rfl

@[simp, grind =] theorem mem_realizeSet_iff {d : ℕ} {φ : RealQFFormula d} {x : Fin d → ℝ} :
    x ∈ φ.realizeSet ↔ φ.1.Realize (Sum.elim id x) := by rfl

/-- Every `RealQFFormula d` defines a semialgebraic subset of `Fin d → ℝ`. -/
theorem isSemialgebraic_realizeSet {d : ℕ} (φ : RealQFFormula d) :
    TauCeti.IsSemialgebraic φ.realizeSet :=
  TauCeti.isSemialgebraic_iff_exists_isQF.mpr ⟨φ.1, φ.2, by rfl⟩

/-- Every `RealQFFormula d` defines a coordinate-free semialgebraic set on `Fin d → ℝ`. -/
theorem isSemialgebraicSet_realizeSet {d : ℕ} (φ : RealQFFormula d) :
    IsSemialgebraicSet φ.realizeSet :=
  isSemialgebraicSet_fin_iff.mpr φ.isSemialgebraic_realizeSet

/-- The identically false quantifier-free ordered-ring formula on `Fin d → ℝ`. -/
def bot {d : ℕ} : RealQFFormula d := ⟨⊥, FirstOrder.Language.BoundedFormula.IsQF.falsum⟩

theorem bot_def {d : ℕ} :
    (bot : RealQFFormula d) = ⟨⊥, FirstOrder.Language.BoundedFormula.IsQF.falsum⟩ := by rfl

@[simp] theorem realizeSet_bot {d : ℕ} : (bot : RealQFFormula d).realizeSet = ∅ := by
  rw [realizeSet_def, bot_def]; simp

/-- Negation of a quantifier-free ordered-ring formula. -/
def not {d : ℕ} (φ : RealQFFormula d) : RealQFFormula d := ⟨φ.1.not, φ.2.not⟩

theorem not_def {d : ℕ} (φ : RealQFFormula d) : φ.not = ⟨φ.1.not, φ.2.not⟩ := by rfl

@[simp] theorem realizeSet_not {d : ℕ} (φ : RealQFFormula d) :
    φ.not.realizeSet = φ.realizeSetᶜ := by
  ext x; rw [mem_realizeSet_iff, not_def]; simp

/-- The identically true quantifier-free ordered-ring formula on `Fin d → ℝ`. -/
def top {d : ℕ} : RealQFFormula d := bot.not

theorem top_def {d : ℕ} : (top : RealQFFormula d) = bot.not := by rfl

@[simp] theorem realizeSet_top {d : ℕ} : (top : RealQFFormula d).realizeSet = Set.univ := by
  rw [top_def, realizeSet_not, realizeSet_bot, compl_empty]

/-- Binary disjunction of quantifier-free ordered-ring formulas. -/
def or {d : ℕ} (φ ψ : RealQFFormula d) : RealQFFormula d := ⟨φ.1 ⊔ ψ.1, φ.2.sup ψ.2⟩

theorem or_def {d : ℕ} (φ ψ : RealQFFormula d) : φ.or ψ = ⟨φ.1 ⊔ ψ.1, φ.2.sup ψ.2⟩ := by rfl

@[simp] theorem realizeSet_or {d : ℕ} (φ ψ : RealQFFormula d) :
    (φ.or ψ).realizeSet = φ.realizeSet ∪ ψ.realizeSet := by
  ext x; rw [mem_realizeSet_iff, or_def]; simp

/-- Binary conjunction of quantifier-free ordered-ring formulas. -/
def and {d : ℕ} (φ ψ : RealQFFormula d) : RealQFFormula d := ⟨φ.1 ⊓ ψ.1, φ.2.inf ψ.2⟩

theorem and_def {d : ℕ} (φ ψ : RealQFFormula d) : φ.and ψ = ⟨φ.1 ⊓ ψ.1, φ.2.inf ψ.2⟩ := by rfl

@[simp] theorem realizeSet_and {d : ℕ} (φ ψ : RealQFFormula d) :
    (φ.and ψ).realizeSet = φ.realizeSet ∩ ψ.realizeSet := by
  ext x; rw [mem_realizeSet_iff, and_def]; simp

/-- Finite indexed disjunction of quantifier-free ordered-ring formulas over `s : Finset ι`. -/
noncomputable def biUnion {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RealQFFormula d) :
    RealQFFormula d := s.toList.foldr (fun i acc ↦ (f i).or acc) bot

theorem biUnion_def {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RealQFFormula d) :
    biUnion s f = s.toList.foldr (fun i acc ↦ (f i).or acc) bot := by rfl

@[simp] theorem realizeSet_biUnion {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RealQFFormula d) :
    (biUnion s f).realizeSet = ⋃ i ∈ s, (f i).realizeSet := by
  have hlist (L : List ι) :
      (L.foldr (fun i acc ↦ (f i).or acc) bot).realizeSet = ⋃ i ∈ L, (f i).realizeSet := by
    induction L with | nil => simp | cons i L ih => simp [ih]
  rw [biUnion, hlist]; ext x; simp

/-- Finite indexed conjunction of quantifier-free ordered-ring formulas over `s : Finset ι`. -/
noncomputable def biInter {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RealQFFormula d) :
    RealQFFormula d := s.toList.foldr (fun i acc ↦ (f i).and acc) top

theorem biInter_def {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RealQFFormula d) :
    biInter s f = s.toList.foldr (fun i acc ↦ (f i).and acc) top := by rfl

@[simp] theorem realizeSet_biInter {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RealQFFormula d) :
    (biInter s f).realizeSet = ⋂ i ∈ s, (f i).realizeSet := by
  have hlist (L : List ι) :
      (L.foldr (fun i acc ↦ (f i).and acc) top).realizeSet = ⋂ i ∈ L, (f i).realizeSet := by
    induction L with | nil => simp | cons i L ih => simp [ih]
  rw [biInter, hlist]; ext x; simp

/-! ### Syntactic Ordered-Ring Term Combinators and Formula Quantifier Elimination -/

/-- Constant `0` term in the language of ordered rings. -/
def zeroTerm {α : Type*} : Term α := .func (Sum.inl FirstOrder.Ring.zeroFunc) ![]

/-- Constant `1` term in the language of ordered rings. -/
def oneTerm {α : Type*} : Term α := .func (Sum.inl FirstOrder.Ring.oneFunc) ![]

/-- Addition of two ordered-ring terms. -/
def addTerm {α : Type*} (s t : Term α) : Term α := .func (Sum.inl FirstOrder.Ring.addFunc) ![s, t]

/-- Multiplication of two ordered-ring terms. -/
def mulTerm {α : Type*} (s t : Term α) : Term α := .func (Sum.inl FirstOrder.Ring.mulFunc) ![s, t]

/-- Finite sum `∑ i : Fin n, f i` of ordered-ring terms. -/
def finSumTerm {α : Type*} {n : ℕ} (f : Fin n → Term α) : Term α :=
  (List.finRange n).foldr (fun i acc ↦ addTerm (f i) acc) zeroTerm

@[simp] theorem realize_zeroTerm {α : Type*} (v : α → ℝ) :
    (zeroTerm : Term α).realize v = 0 := by
  simp [zeroTerm, FirstOrder.Language.Term.realize_eq_aeval_toMvPolynomial]

@[simp] theorem realize_oneTerm {α : Type*} (v : α → ℝ) :
    (oneTerm : Term α).realize v = 1 := by
  simp [oneTerm, FirstOrder.Language.Term.realize_eq_aeval_toMvPolynomial]

@[simp] theorem realize_addTerm {α : Type*} (s t : Term α) (v : α → ℝ) :
    (addTerm s t).realize v = s.realize v + t.realize v := by
  simp [addTerm, FirstOrder.Language.Term.realize_eq_aeval_toMvPolynomial]

@[simp] theorem realize_mulTerm {α : Type*} (s t : Term α) (v : α → ℝ) :
    (mulTerm s t).realize v = s.realize v * t.realize v := by
  simp [mulTerm, FirstOrder.Language.Term.realize_eq_aeval_toMvPolynomial]

@[simp] theorem realize_finSumTerm {α : Type*} {n : ℕ} (f : Fin n → Term α) (v : α → ℝ) :
    (finSumTerm f).realize v = ∑ i : Fin n, (f i).realize v := by
  have hfold (L : List (Fin n)) :
      (L.foldr (fun i acc ↦ addTerm (f i) acc) zeroTerm).realize v =
        (L.map fun i ↦ (f i).realize v).sum := by
    induction L with
    | nil => exact realize_zeroTerm v
    | cons i L ih => rw [List.foldr_cons, List.map_cons, List.sum_cons, realize_addTerm, ih]
  rw [finSumTerm, hfold, ← List.sum_ofFn]; congr 1
  apply List.ext_getElem <;> simp

/-- Non-strict inequality formula `s ≤ t` in the language of ordered rings. -/
def leFormula {α : Type*} (s t : Term α) : Formula α := FirstOrder.Language.leSymb.formula₂ s t

/-- Strict inequality formula `s < t` (`¬ (t ≤ s)`) in the language of ordered rings. -/
def ltFormula {α : Type*} (s t : Term α) : Formula α := (leFormula t s).not

@[simp] theorem realize_leFormula {α : Type*} (s t : Term α) (v : α → ℝ) :
    (leFormula s t).Realize v ↔ s.realize v ≤ t.realize v := by
  simp [leFormula]

@[simp] theorem realize_ltFormula {α : Type*} (s t : Term α) (v : α → ℝ) :
    (ltFormula s t).Realize v ↔ s.realize v < t.realize v := by
  simp [ltFormula]

/-- Relabels the coordinate variables of `φ : RealQFFormula m` along `coords : Fin m → (ℝ ⊕ Fin d) ⊕
ι` while preserving all real constant parameters `Sum.inl r`. -/
def pullWitness {d m : ℕ} {ι : Type*} (φ : RealQFFormula m) (coords : Fin m → (ℝ ⊕ Fin d) ⊕ ι) :
    Formula ((ℝ ⊕ Fin d) ⊕ ι) :=
  FirstOrder.Language.Formula.relabel (Sum.elim (Sum.inl ∘ Sum.inl) coords) φ.1

@[simp] theorem realize_pullWitness {d m : ℕ} {ι : Type*} (φ : RealQFFormula m)
    (coords : Fin m → (ℝ ⊕ Fin d) ⊕ ι) (x : Fin d → ℝ) (y : ι → ℝ) :
    (pullWitness φ coords).Realize (Sum.elim (Sum.elim id x) y) ↔
      (fun j ↦ Sum.elim (Sum.elim id x) y (coords j)) ∈ φ.realizeSet := by
  rw [pullWitness, FirstOrder.Language.Formula.realize_relabel, mem_realizeSet_iff]
  refine iff_of_eq (congrArg φ.1.Realize ?_)
  ext (r | j) <;> rfl

/-- Syntactic quantifier elimination (`TauCeti.exists_isQF_realize_iff`): existentially quantifies
all witness variables `ι` in a first-order ordered-ring formula `ψ : Formula ((ℝ ⊕ Fin d) ⊕ ι)` via
`Formula.iExs ι` and eliminates quantifiers to produce an equivalent `RealQFFormula d`. -/
noncomputable def elimExistsFinite {d : ℕ} (ι : Type*) [Finite ι]
    (ψ : Formula ((ℝ ⊕ Fin d) ⊕ ι)) : RealQFFormula d :=
  let h := TauCeti.exists_isQF_realize_iff (ψ.iExs ι)
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

@[simp] theorem realize_elimExistsFinite {d : ℕ} (ι : Type*) [Finite ι]
    (ψ : Formula ((ℝ ⊕ Fin d) ⊕ ι)) (x : Fin d → ℝ) :
    (elimExistsFinite ι ψ).1.Realize (Sum.elim id x) ↔
      ∃ y : ι → ℝ, ψ.Realize (Sum.elim (Sum.elim id x) y) := by
  rw [elimExistsFinite,
    ← (Classical.choose_spec (TauCeti.exists_isQF_realize_iff (ψ.iExs ι))).2 x,
    FirstOrder.Language.Formula.realize_iExs]

theorem mem_realizeSet_elimExistsFinite_iff {d : ℕ} (ι : Type*) [Finite ι]
    (ψ : Formula ((ℝ ⊕ Fin d) ⊕ ι)) (x : Fin d → ℝ) :
    x ∈ (elimExistsFinite ι ψ).realizeSet ↔
      ∃ y : ι → ℝ, ψ.Realize (Sum.elim (Sum.elim id x) y) := by
  rw [mem_realizeSet_iff, realize_elimExistsFinite]

end RealQFFormula

/-! ### Choice-Free Syntactic Translation from `QFAffineFormula` to `RealQFFormula` -/

namespace QFAffineFormula
section SyntacticTranslation

private def affineOrderedRingTerm {d : ℕ} (a : Fin d → ℝ) (c : ℝ) :
    RealQFFormula.Term (ℝ ⊕ Fin d) :=
  RealQFFormula.addTerm
    (RealQFFormula.finSumTerm fun i : Fin d ↦
      RealQFFormula.mulTerm (.var (Sum.inl (a i))) (.var (Sum.inr i)))
    (.var (Sum.inl c))

private lemma realize_affineOrderedRingTerm {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    (affineOrderedRingTerm a c).realize (Sum.elim id x) = ∑ i : Fin d, a i * x i + c := by
  simp [affineOrderedRingTerm]

/-- Direct syntactic translation sending a quantifier-free affine formula `φ : QFAffineFormula d`
to an explicit quantifier-free ordered-ring formula `RealQFFormula d` without nonconstructive
choice. -/
noncomputable def toRealQFFormula {d : ℕ} : QFAffineFormula d → RealQFFormula d
  | .bot => .bot
  | .eqZero a c =>
    ⟨(affineOrderedRingTerm a c).equal RealQFFormula.zeroTerm,
      (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isQF⟩
  | .pos a c =>
    ⟨RealQFFormula.ltFormula RealQFFormula.zeroTerm (affineOrderedRingTerm a c),
      (FirstOrder.Language.BoundedFormula.IsAtomic.rel _ _).isQF.not⟩
  | .not φ => φ.toRealQFFormula.not
  | .or φ₁ φ₂ => φ₁.toRealQFFormula.or φ₂.toRealQFFormula

private lemma realize_toRealQFFormula {d : ℕ} (φ : QFAffineFormula d) (x : Fin d → ℝ) :
    φ.toRealQFFormula.1.Realize (Sum.elim id x) ↔ φ.Realize x := by
  induction φ with
  | bot => simp [toRealQFFormula, RealQFFormula.bot_def]
  | eqZero a c => simp [toRealQFFormula, realize_affineOrderedRingTerm]
  | pos a c => simp [toRealQFFormula, realize_affineOrderedRingTerm]
  | not φ ih => simp [toRealQFFormula, RealQFFormula.not_def, ih]
  | or φ₁ φ₂ ih₁ ih₂ => simp [toRealQFFormula, RealQFFormula.or_def, ih₁, ih₂]

/-- The translated formula `φ.toRealQFFormula` defines the same subset of `Fin d → ℝ` as `φ`. -/
@[simp, grind =] theorem realizeSet_toRealQFFormula {d : ℕ} (φ : QFAffineFormula d) :
    φ.toRealQFFormula.realizeSet = φ.realizeSet := by
  ext x; rw [RealQFFormula.mem_realizeSet_iff, mem_realizeSet_iff]
  exact realize_toRealQFFormula φ x

end SyntacticTranslation
end QFAffineFormula

/-! ### Formula-Level Good-Closure Transformers on `RealQFFormula` -/

namespace RealQFFormula

/-- Syntactic scalar-multiplication transformer constructing `{z | ∃ a, φ(a) ∧ ∀ j, z_j = c * a_j}`
and eliminating `a` via `elimExistsFinite`. -/
noncomputable def smul {d : ℕ} (c : ℝ) (φ : RealQFFormula d) : RealQFFormula d :=
  elimExistsFinite (Fin d)
    (pullWitness φ (fun j ↦ Sum.inr j) ⊓
      FirstOrder.Language.Formula.iInf fun j : Fin d ↦
        FirstOrder.Language.Term.equal (.var (Sum.inl (Sum.inr j)))
          (mulTerm (.var (Sum.inl (Sum.inl c))) (.var (Sum.inr j))))

@[simp] theorem realizeSet_smul {d : ℕ} (c : ℝ) (φ : RealQFFormula d) :
    (φ.smul c).realizeSet = c • φ.realizeSet := by
  ext z; simp only [smul, mem_realizeSet_elimExistsFinite_iff,
    FirstOrder.Language.Formula.realize_inf, realize_pullWitness,
    FirstOrder.Language.Formula.realize_iInf, FirstOrder.Language.Formula.realize_equal,
    realize_mulTerm, FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq,
    Set.mem_smul_set]
  exact ⟨fun ⟨a, ha, hz⟩ ↦ ⟨a, ha, funext fun j ↦ (hz j).symm⟩,
    fun ⟨a, ha, hz⟩ ↦ ⟨a, ha, fun j ↦ (congrFun hz j).symm⟩⟩

/-- Syntactic Minkowski-sum transformer constructing `{z | ∃ a b, φ(a) ∧ ψ(b) ∧ ∀ j, z_j = a_j +
b_j}` and eliminating `(a, b)` via `elimExistsFinite`. -/
noncomputable def add {d : ℕ} (φ ψ : RealQFFormula d) : RealQFFormula d :=
  elimExistsFinite (Fin d ⊕ Fin d)
    (pullWitness φ (fun j ↦ Sum.inr (Sum.inl j)) ⊓
      pullWitness ψ (fun j ↦ Sum.inr (Sum.inr j)) ⊓
      FirstOrder.Language.Formula.iInf fun j : Fin d ↦
        FirstOrder.Language.Term.equal (.var (Sum.inl (Sum.inr j)))
          (addTerm (.var (Sum.inr (Sum.inl j))) (.var (Sum.inr (Sum.inr j)))))

@[simp] theorem realizeSet_add {d : ℕ} (φ ψ : RealQFFormula d) :
    (φ.add ψ).realizeSet = φ.realizeSet + ψ.realizeSet := by
  ext z; simp only [add, mem_realizeSet_elimExistsFinite_iff,
    FirstOrder.Language.Formula.realize_inf, realize_pullWitness,
    FirstOrder.Language.Formula.realize_iInf, FirstOrder.Language.Formula.realize_equal,
    realize_addTerm, FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Set.mem_add]
  exact ⟨fun ⟨y, ⟨ha, hb⟩, hz⟩ ↦ ⟨y ∘ Sum.inl, ha, y ∘ Sum.inr, hb, funext fun j ↦ (hz j).symm⟩,
    fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨Sum.elim a b, ⟨ha, hb⟩, fun j ↦ (congrFun hz j).symm⟩⟩

/-- Syntactic positive-homogenization transformer (`prop:closure-under-ops`) constructing
`{w : Fin (d + 1) → ℝ | 0 < w_d ∧ ∃ a, φ(a) ∧ ∀ j < d, w_j = w_d * a_j}` via `elimExistsFinite`. -/
noncomputable def posHomogenize {d : ℕ} (φ : RealQFFormula d) : RealQFFormula (d + 1) :=
  elimExistsFinite (Fin d)
    (ltFormula zeroTerm (.var (Sum.inl (Sum.inr (Fin.last d)))) ⊓
      pullWitness φ (fun j ↦ Sum.inr j) ⊓
      FirstOrder.Language.Formula.iInf fun j : Fin d ↦
        FirstOrder.Language.Term.equal (.var (Sum.inl (Sum.inr j.castSucc)))
          (mulTerm (.var (Sum.inl (Sum.inr (Fin.last d)))) (.var (Sum.inr j))))

theorem mem_realizeSet_posHomogenize_iff {d : ℕ} (φ : RealQFFormula d) (w : Fin (d + 1) → ℝ) :
    w ∈ φ.posHomogenize.realizeSet ↔
      (w (Fin.last d), Fin.init w) ∈ Convex.posHomogenization φ.realizeSet := by
  simp only [posHomogenize, mem_realizeSet_elimExistsFinite_iff,
    FirstOrder.Language.Formula.realize_inf, realize_ltFormula, realize_zeroTerm,
    FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_pullWitness,
    FirstOrder.Language.Formula.realize_iInf, FirstOrder.Language.Formula.realize_equal,
    realize_mulTerm, mem_posHomogenization_iff]
  refine ⟨fun ⟨a, ⟨ht, ha⟩, hw⟩ ↦ ⟨ht, a, ha, funext fun j ↦ hw j⟩,
    fun ⟨ht, a, ha, hw⟩ ↦ ⟨a, ⟨ht, ha⟩, fun j ↦ congrFun hw j⟩⟩

/-- Syntactic nonnegative-homogenization transformer $A^{\ge 0} = A^+ \cup \{0\}$ on `Fin (d + 1) →
ℝ` (`prop:closure-under-ops`). -/
noncomputable def nonnegHomogenize {d : ℕ} (φ : RealQFFormula d) : RealQFFormula (d + 1) :=
  φ.posHomogenize.or (QFAffineFormula.singleton 0).toRealQFFormula

theorem mem_realizeSet_nonnegHomogenize_iff {d : ℕ} (φ : RealQFFormula d) (w : Fin (d + 1) → ℝ) :
    w ∈ φ.nonnegHomogenize.realizeSet ↔
      (w (Fin.last d), Fin.init w) ∈ Convex.nonnegHomogenization φ.realizeSet := by
  rw [nonnegHomogenize, realizeSet_or, mem_union, mem_realizeSet_posHomogenize_iff,
    QFAffineFormula.realizeSet_toRealQFFormula, QFAffineFormula.realizeSet_singleton,
    mem_singleton_iff, mem_nonnegHomogenization_iff]
  refine or_congr_right ⟨fun hw0 ↦ ?_, fun hp0 ↦ ?_⟩
  · subst hw0; ext <;> simp [Fin.init]
  · rw [Prod.mk.injEq] at hp0
    rw [← Fin.snoc_init_self w, hp0.2, hp0.1]
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp

/-- Syntactic positive geometric join transformer (`prop:closure-under-ops`) eliminating
`((t, u), (s, v)) ∈ A^+ × B^+` with `t + s = 1` and `z = u + v` via `elimExistsFinite`. -/
noncomputable def posGeomJoin {d : ℕ} (φ ψ : RealQFFormula d) : RealQFFormula d :=
  elimExistsFinite (Fin (d + 1) ⊕ Fin (d + 1))
    (pullWitness φ.posHomogenize (fun j ↦ Sum.inr (Sum.inl j)) ⊓
      pullWitness ψ.posHomogenize (fun j ↦ Sum.inr (Sum.inr j)) ⊓
      FirstOrder.Language.Term.equal
        (addTerm (.var (Sum.inr (Sum.inl (Fin.last d)))) (.var (Sum.inr (Sum.inr (Fin.last d)))))
        oneTerm ⊓
      FirstOrder.Language.Formula.iInf fun j : Fin d ↦
        FirstOrder.Language.Term.equal (.var (Sum.inl (Sum.inr j)))
          (addTerm (.var (Sum.inr (Sum.inl j.castSucc))) (.var (Sum.inr (Sum.inr j.castSucc)))))

@[simp] theorem realizeSet_posGeomJoin {d : ℕ} (φ ψ : RealQFFormula d) :
    (φ.posGeomJoin ψ).realizeSet = Convex.posGeomJoin φ.realizeSet ψ.realizeSet := by
  ext z; simp only [posGeomJoin, mem_realizeSet_elimExistsFinite_iff,
    FirstOrder.Language.Formula.realize_inf, realize_pullWitness,
    FirstOrder.Language.Formula.realize_equal, realize_addTerm, realize_oneTerm,
    FirstOrder.Language.Formula.realize_iInf, FirstOrder.Language.Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Convex.mem_posGeomJoin_iff]
  constructor
  · rintro ⟨y, ⟨⟨hw₁, hw₂⟩, hts⟩, hz⟩
    obtain ⟨ht, a, ha, hu⟩ := mem_posHomogenization_iff.mp
      ((mem_realizeSet_posHomogenize_iff φ _).mp hw₁)
    obtain ⟨hs, b, hb, hv⟩ := mem_posHomogenization_iff.mp
      ((mem_realizeSet_posHomogenize_iff ψ _).mp hw₂)
    have hs_eq : y (Sum.inr (Fin.last d)) = 1 - y (Sum.inl (Fin.last d)) := eq_sub_of_add_eq' hts
    refine ⟨y (Sum.inl (Fin.last d)), ht, by linarith, a, ha, b, hb, ?_⟩
    ext j; rw [hz j]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hs_eq]
    have hu_j := congrFun hu j; have hv_j := congrFun hv j
    simpa [Fin.init] using congrArg₂ (· + ·) hu_j.symm hv_j.symm
  · rintro ⟨t, ht0, ht1, a, ha, b, hb, rfl⟩
    let w₁ : Fin (d + 1) → ℝ := Fin.snoc (t • a) t
    let w₂ : Fin (d + 1) → ℝ := Fin.snoc ((1 - t) • b) (1 - t)
    refine ⟨Sum.elim w₁ w₂, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [show (fun j ↦ Sum.elim w₁ w₂ (Sum.inl j)) = w₁ from rfl,
        mem_realizeSet_posHomogenize_iff, mem_posHomogenization_iff]
      simp only [w₁, Fin.snoc_last, Fin.init_snoc]
      exact ⟨ht0, a, ha, rfl⟩
    · rw [show (fun j ↦ Sum.elim w₁ w₂ (Sum.inr j)) = w₂ from rfl,
        mem_realizeSet_posHomogenize_iff, mem_posHomogenization_iff]
      simp only [w₂, Fin.snoc_last, Fin.init_snoc]
      exact ⟨sub_pos.mpr ht1, b, hb, rfl⟩
    · simp [w₁, w₂, add_sub_cancel]
    · intro j; simp [w₁, w₂]

/-- Syntactic Carathéodory convex-hull transformer (`prop:closure-under-ops`) eliminating
`(t_0, u_0), ..., (t_d, u_d) ∈ A^{≥ 0}` with `∑ t_r = 1` and `z = ∑ u_r` via `elimExistsFinite`. -/
noncomputable def convexHull {d : ℕ} (φ : RealQFFormula d) : RealQFFormula d :=
  elimExistsFinite (Fin (d + 1) × Fin (d + 1))
    (FirstOrder.Language.Formula.iInf (fun r : Fin (d + 1) ↦
        pullWitness φ.nonnegHomogenize (fun j ↦ Sum.inr (r, j))) ⊓
      FirstOrder.Language.Term.equal
        (finSumTerm fun r : Fin (d + 1) ↦ .var (Sum.inr (r, Fin.last d))) oneTerm ⊓
      FirstOrder.Language.Formula.iInf fun j : Fin d ↦
        FirstOrder.Language.Term.equal (.var (Sum.inl (Sum.inr j)))
          (finSumTerm fun r : Fin (d + 1) ↦ .var (Sum.inr (r, j.castSucc))))

@[simp] theorem realizeSet_convexHull {d : ℕ} (φ : RealQFFormula d) :
    φ.convexHull.realizeSet = _root_.convexHull ℝ φ.realizeSet := by
  classical
  ext z; simp only [convexHull, mem_realizeSet_elimExistsFinite_iff,
    FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iInf,
    realize_pullWitness, FirstOrder.Language.Formula.realize_equal, realize_finSumTerm,
    realize_oneTerm, FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨y, ⟨hw, htsum⟩, hz⟩
    have hmem (r : Fin (d + 1)) := mem_nonnegHomogenization_iff.mp
      ((mem_realizeSet_nonnegHomogenize_iff φ _).mp (hw r))
    have hex_a₀ : ∃ a₀, a₀ ∈ φ.realizeSet := by
      by_contra hno; push Not at hno
      have ht0 (r : Fin (d + 1)) : y (r, Fin.last d) = 0 := by
        rcases hmem r with hp | hr0
        · obtain ⟨_, a, ha, _⟩ := mem_posHomogenization_iff.mp hp
          exact (hno a ha).elim
        · exact congrArg Prod.fst hr0
      simp [ht0] at htsum
    obtain ⟨a₀, ha₀⟩ := hex_a₀
    have hpt (r : Fin (d + 1)) : ∃ b ∈ φ.realizeSet,
        0 ≤ y (r, Fin.last d) ∧ (fun j : Fin d ↦ y (r, j.castSucc)) = y (r, Fin.last d) • b := by
      rcases hmem r with hp | hr0
      · obtain ⟨ht, a, ha, hu⟩ := mem_posHomogenization_iff.mp hp
        exact ⟨a, ha, ht.le, hu⟩
      · rw [Prod.mk.injEq] at hr0
        refine ⟨a₀, ha₀, hr0.1 ▸ le_rfl, ?_⟩
        ext j; simpa [Fin.init, hr0.1] using congrFun hr0.2 j
    choose b hb ht0 hu using hpt
    refine mem_convexHull_of_exists_fintype (fun r ↦ y (r, Fin.last d)) b ht0 htsum hb ?_
    ext j; rw [hz j, Finset.sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (congrFun (hu r) j).symm
  · intro hz
    obtain ⟨ι, _, p, t, hp, hAff, ht0, ht1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hz
    have hcard : Fintype.card ι ≤ d + 1 :=
      hAff.card_le_finrank_succ.trans
        (Nat.add_le_add_right ((Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le) 1)
    let emb : ι ↪ Fin (d + 1) :=
      (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
    let row (r : Fin (d + 1)) : Fin (d + 1) → ℝ :=
      if h : ∃ i, emb i = r then Fin.snoc (t h.choose • p h.choose) (t h.choose) else 0
    have hrow_emb (i : ι) : row (emb i) = Fin.snoc (t i • p i) (t i) := by
      have hex : ∃ k, emb k = emb i := ⟨i, rfl⟩
      simp only [row, dite_eq_left hex, emb.injective hex.choose_spec]
    refine ⟨fun q ↦ row q.1 q.2, ⟨⟨fun r ↦ ?_, ?_⟩, fun j ↦ ?_⟩⟩
    · rw [show (fun j ↦ row r j) = row r from rfl, mem_realizeSet_nonnegHomogenize_iff]
      by_cases h : ∃ i, emb i = r
      · simp only [row, dite_eq_left h, Fin.snoc_last, Fin.init_snoc,
          mem_nonnegHomogenization_iff, mem_posHomogenization_iff]
        exact Or.inl ⟨ht0 h.choose, p h.choose, hp (mem_range_self _), rfl⟩
      · simp only [row, dite_eq_right h, mem_nonnegHomogenization_iff]
        exact Or.inr (Prod.ext rfl (by ext j; simp [Fin.init]))
    · have hsum_map : ∑ r : Fin (d + 1), row r (Fin.last d) =
          ∑ r ∈ Finset.univ.map emb, row r (Fin.last d) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
        have hno : ¬∃ i, emb i = r :=
          fun ⟨i, hi⟩ ↦ hr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)
        simp [row, hno]
      rw [hsum_map, Finset.sum_map]
      simpa [hrow_emb] using ht1
    · rw [Finset.sum_apply]
      have hsum_map : ∑ r : Fin (d + 1), row r j.castSucc =
          ∑ r ∈ Finset.univ.map emb, row r j.castSucc := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
        have hno : ¬∃ i, emb i = r :=
          fun ⟨i, hi⟩ ↦ hr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)
        simp [row, hno]
      rw [hsum_map, Finset.sum_map]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
      simp [hrow_emb]

end RealQFFormula
end Convex
end Papers.arxiv_2608_07794
