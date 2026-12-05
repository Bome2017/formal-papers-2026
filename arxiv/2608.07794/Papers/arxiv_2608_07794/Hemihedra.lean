module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Semilinear Sets, Fourier–Motzkin Elimination, Homogenizations, and Hemihedra

Quantifier-free semi-linear formulas, explicit Fourier–Motzkin quantifier elimination, intrinsic
semilinear sets, coordinate-free semialgebraic and o-minimal definable sets, positive and
nonnegative homogenizations, and hemihedra in real vector and normed spaces.

## Main declarations
- `Convex.QFAffineFormula`: quantifier-free affine formulas over `Fin d → ℝ`, `Realize`,
  `realizeSet`, derived connectives, `preimageAffine`, `posHomogenize`, `elimExists`,
  `elimExistsMany`, `realize_elimExists`, `realize_elimExistsMany`.
- `Convex.IsSemilinear`: semilinear subset algebra, `isSemilinear_fin_iff_exists_qfAffineFormula`,
  `IsSemilinear.image_linearMap`, `IsSemilinear.prod`, `IsSemilinear.exists_finset_convex`.
- `Convex.IsSemialgebraicSet`, `Convex.IsOMinimalDefinableSet`: coordinate-free semialgebraic and
  o-minimal definable sets with Boolean, affine/linear map, and product closure.
- `Convex.posHomogenization`, `Convex.nonnegHomogenization`: positive/nonnegative homogenizations
  preserving convexity, semilinearity, semialgebraicity, and o-minimal definability.
- `Convex.IsHemihedron`, `Convex.isHemihedron_iff_isBounded_convex_isSemilinear`,
  `Convex.not_isHemihedron_Ici_zero`, `Convex.not_isSemilinear_parabolaArc`.

## Source correspondence
- `def:hemihedra` (`arxiv-intro.tex`, lines 369–379): `Convex.IsHemihedron`,
  `Convex.isHemihedron_iff_isBounded_convex_isSemilinear`.
- `rem:BSS`, `cor:hemihedra` (`arxiv-intro.tex`, lines 440–453, 510–513):
  `Convex.QFAffineFormula`, `Convex.QFAffineFormula.elimExists`,
  `Convex.QFAffineFormula.realize_elimExists`, `Convex.isSemilinear_fin_iff_exists_qfAffineFormula`.
- `prop:closure-under-ops` (`arxiv-system-algebra.tex`, lines 1303–1417):
  `Convex.IsSemilinear.image_linearMap`, `Convex.IsSemialgebraicSet`,
  `Convex.IsOMinimalDefinableSet`, `Convex.posHomogenization`, `Convex.nonnegHomogenization`,
  `Convex.convex_posHomogenization`, `Convex.IsSemilinear.posHomogenization`,
  `Convex.IsSemialgebraicSet.posHomogenization`, `Convex.IsOMinimalDefinableSet.posHomogenization`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2608_07794
open Set MeasureTheory MvPolynomial _root_.Convex
namespace Convex
/-! ### 1. Quantifier-free affine formulas and Fourier–Motzkin elimination -/
/-- Quantifier-free semi-linear formulas on `Fin d → ℝ` built from atomic affine equalities
`∑ i, a i * x i + c = 0` and strict affine inequalities `0 < ∑ i, a i * x i + c`. -/
inductive QFAffineFormula (d : ℕ) : Type
  /-- The identically false formula. -/
  | bot : QFAffineFormula d
  /-- Atomic affine equality `∑ i, a i * x i + c = 0`. -/
  | eqZero (a : Fin d → ℝ) (c : ℝ) : QFAffineFormula d
  /-- Atomic strict affine inequality `0 < ∑ i, a i * x i + c`. -/
  | pos (a : Fin d → ℝ) (c : ℝ) : QFAffineFormula d
  /-- Logical negation of a formula. -/
  | not : QFAffineFormula d → QFAffineFormula d
  /-- Logical disjunction of two formulas. -/
  | or : QFAffineFormula d → QFAffineFormula d → QFAffineFormula d
namespace QFAffineFormula
section Basic
variable {d m : ℕ}

/-- Satisfaction predicate evaluating `φ : QFAffineFormula d` at `x : Fin d → ℝ`. -/
def Realize : QFAffineFormula d → (Fin d → ℝ) → Prop
  | .bot, _ => False
  | .eqZero a c, x => ∑ i, a i * x i + c = 0
  | .pos a c, x => 0 < ∑ i, a i * x i + c
  | .not φ, x => ¬ φ.Realize x
  | .or φ ψ, x => φ.Realize x ∨ ψ.Realize x
@[simp, grind =] theorem realize_bot (x : Fin d → ℝ) :
    (bot : QFAffineFormula d).Realize x ↔ False := Iff.rfl
@[simp, grind =] theorem realize_eqZero (a : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    (eqZero a c).Realize x ↔ ∑ i, a i * x i + c = 0 := Iff.rfl
@[simp, grind =] theorem realize_pos (a : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    (pos a c).Realize x ↔ 0 < ∑ i, a i * x i + c := Iff.rfl
@[simp, grind =] theorem realize_not (φ : QFAffineFormula d) (x : Fin d → ℝ) :
    φ.not.Realize x ↔ ¬ φ.Realize x := Iff.rfl
@[simp, grind =] theorem realize_or (φ ψ : QFAffineFormula d) (x : Fin d → ℝ) :
    (φ.or ψ).Realize x ↔ φ.Realize x ∨ ψ.Realize x := Iff.rfl

/-- The subset `{x : Fin d → ℝ | φ.Realize x}` defined by `φ`. -/
def realizeSet (φ : QFAffineFormula d) : Set (Fin d → ℝ) := {x | φ.Realize x}
theorem realizeSet_def (φ : QFAffineFormula d) : φ.realizeSet = {x | φ.Realize x} := by rfl
@[simp, grind =] theorem mem_realizeSet_iff {φ : QFAffineFormula d} {x : Fin d → ℝ} :
    x ∈ φ.realizeSet ↔ φ.Realize x := Iff.rfl
@[simp] theorem realizeSet_bot : (bot : QFAffineFormula d).realizeSet = ∅ := by rfl
theorem realizeSet_eqZero (a : Fin d → ℝ) (c : ℝ) :
    (eqZero a c).realizeSet = {x | ∑ i, a i * x i + c = 0} := by rfl
theorem realizeSet_pos (a : Fin d → ℝ) (c : ℝ) :
    (pos a c).realizeSet = {x | 0 < ∑ i, a i * x i + c} := by rfl
@[simp] theorem realizeSet_not (φ : QFAffineFormula d) : φ.not.realizeSet = φ.realizeSetᶜ := by rfl
@[simp] theorem realizeSet_or (φ ψ : QFAffineFormula d) :
    (φ.or ψ).realizeSet = φ.realizeSet ∪ ψ.realizeSet := by rfl

/-- The identically true formula. -/
def top : QFAffineFormula d := bot.not
theorem top_def : (top : QFAffineFormula d) = bot.not := by rfl
@[simp, grind =] theorem realize_top (x : Fin d → ℝ) :
    (top : QFAffineFormula d).Realize x ↔ True := by simp [top]
@[simp] theorem realizeSet_top : (top : QFAffineFormula d).realizeSet = Set.univ := by ext x; simp
/-- Conjunction of two quantifier-free affine formulas. -/
def and (φ ψ : QFAffineFormula d) : QFAffineFormula d := (φ.not.or ψ.not).not
theorem and_def (φ ψ : QFAffineFormula d) : φ.and ψ = (φ.not.or ψ.not).not := by rfl
@[simp, grind =] theorem realize_and (φ ψ : QFAffineFormula d) (x : Fin d → ℝ) :
    (φ.and ψ).Realize x ↔ φ.Realize x ∧ ψ.Realize x := by simp [and, not_or]
@[simp] theorem realizeSet_and (φ ψ : QFAffineFormula d) :
    (φ.and ψ).realizeSet = φ.realizeSet ∩ ψ.realizeSet := by ext x; simp
/-- Non-strict affine inequality formula realizing `∑ i, a i * x i + c ≤ 0`. -/
def leZero (a : Fin d → ℝ) (c : ℝ) : QFAffineFormula d := (pos a c).not
theorem leZero_def (a : Fin d → ℝ) (c : ℝ) : leZero a c = (pos a c).not := by rfl
@[simp, grind =] theorem realize_leZero (a : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    (leZero a c).Realize x ↔ ∑ i, a i * x i + c ≤ 0 := by simp [leZero]
theorem realizeSet_leZero (a : Fin d → ℝ) (c : ℝ) :
    (leZero a c).realizeSet = {x | ∑ i, a i * x i + c ≤ 0} := by ext x; simp
/-- Strict negative affine inequality formula realizing `∑ i, a i * x i + c < 0`. -/
noncomputable def ltZero (a : Fin d → ℝ) (c : ℝ) : QFAffineFormula d := pos (-a) (-c)
theorem ltZero_def (a : Fin d → ℝ) (c : ℝ) : ltZero a c = pos (-a) (-c) := by rfl
@[simp, grind =] theorem realize_ltZero (a : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    (ltZero a c).Realize x ↔ ∑ i, a i * x i + c < 0 := by
  simp only [ltZero, realize_pos, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem realizeSet_ltZero (a : Fin d → ℝ) (c : ℝ) :
    (ltZero a c).realizeSet = {x | ∑ i, a i * x i + c < 0} := by ext x; simp

/-- Quantifier-free affine formula cutting out the singleton `{x₀}`. -/
noncomputable def singleton (x₀ : Fin d → ℝ) : QFAffineFormula d :=
  (List.finRange d).foldr (fun i acc ↦ (eqZero (Pi.single i 1) (-x₀ i)).and acc) top
theorem singleton_def (x₀ : Fin d → ℝ) : singleton x₀ =
    (List.finRange d).foldr (fun i acc ↦ (eqZero (Pi.single i 1) (-x₀ i)).and acc) top := by rfl
@[simp, grind =] theorem realize_singleton (x₀ x : Fin d → ℝ) :
    (singleton x₀).Realize x ↔ x = x₀ := by
  have hfold (L : List (Fin d)) :
      (L.foldr (fun i acc ↦ (eqZero (Pi.single i 1) (-x₀ i)).and acc) top).Realize x ↔
        ∀ i ∈ L, x i = x₀ i := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.foldr_cons, realize_and, realize_eqZero, ih, List.forall_mem_cons]
      refine and_congr_left' ?_
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [singleton, hfold]; simp [funext_iff]
@[simp] theorem realizeSet_singleton (x₀ : Fin d → ℝ) : (singleton x₀).realizeSet = {x₀} := by
  ext x; simp

/-- Pullback of a quantifier-free affine formula along `f : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ)`. -/
noncomputable def preimageAffine (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    QFAffineFormula d → QFAffineFormula m
  | .bot => .bot
  | .eqZero a c =>
    .eqZero (fun j ↦ ∑ i, a i * f.linear (Pi.single j 1) i) (∑ i, a i * f 0 i + c)
  | .pos a c =>
    .pos (fun j ↦ ∑ i, a i * f.linear (Pi.single j 1) i) (∑ i, a i * f 0 i + c)
  | .not φ => (φ.preimageAffine f).not
  | .or φ ψ => (φ.preimageAffine f).or (ψ.preimageAffine f)

private lemma sum_preimageAffine_eq (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (a : Fin d → ℝ) (c : ℝ) (y : Fin m → ℝ) :
    ∑ j, (∑ i, a i * f.linear (Pi.single j 1) i) * y j + (∑ i, a i * f 0 i + c) =
      ∑ i, a i * f y i + c := by
  have hy : y = ∑ j : Fin m, y j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hfy : f y = f.linear y + f 0 := by simpa [vadd_eq_add] using f.map_vadd 0 y
  have hlin (i : Fin d) : f.linear y i = ∑ j : Fin m, y j * f.linear (Pi.single j 1) i := by
    conv_lhs => rw [hy]
    simp [map_sum, map_smul]
  have hsum : ∑ j : Fin m, (∑ i : Fin d, a i * f.linear (Pi.single j 1) i) * y j =
      ∑ i : Fin d, a i * ∑ j : Fin m, y j * f.linear (Pi.single j 1) i := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hfy, Pi.add_apply, hlin, mul_add, Finset.sum_add_distrib, hsum]; ring

@[simp, grind =] theorem realize_preimageAffine (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (φ : QFAffineFormula d) (y : Fin m → ℝ) :
    (φ.preimageAffine f).Realize y ↔ φ.Realize (f y) := by
  induction φ <;> simp_all [preimageAffine, sum_preimageAffine_eq]
@[simp] theorem realizeSet_preimageAffine (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (φ : QFAffineFormula d) : (φ.preimageAffine f).realizeSet = f ⁻¹' φ.realizeSet := by ext y; simp

/-- Every quantifier-free affine formula defines a semialgebraic subset of `Fin d → ℝ`. -/
theorem isSemialgebraic_realizeSet (φ : QFAffineFormula d) :
    TauCeti.IsSemialgebraic φ.realizeSet := by
  induction φ with
  | bot => exact TauCeti.isSemialgebraic_empty
  | eqZero a c =>
    convert TauCeti.isSemialgebraic_eval_eq_zero
      (∑ i : Fin d, MvPolynomial.C (a i) * MvPolynomial.X i + MvPolynomial.C c) using 1
    ext x; simp [realizeSet_eqZero]
  | pos a c =>
    convert TauCeti.isSemialgebraic_eval_pos
      (∑ i : Fin d, MvPolynomial.C (a i) * MvPolynomial.X i + MvPolynomial.C c) using 1
    ext x; simp [realizeSet_pos]
  | not _ ih => exact ih.compl
  | or _ _ ih₁ ih₂ => exact ih₁.union ih₂
end Basic

section HomogenizeAndFM
variable {d : ℕ}

private def homogenizeAux : QFAffineFormula d → QFAffineFormula (d + 1)
  | .bot => .bot
  | .eqZero a c => .eqZero (Fin.snoc a c) 0
  | .pos a c => .pos (Fin.snoc a c) 0
  | .not φ => (homogenizeAux φ).not
  | .or φ ψ => (homogenizeAux φ).or (homogenizeAux ψ)
private lemma sum_snoc_eq_mul_inv_smul (a u : Fin d → ℝ) (c t : ℝ) (ht : t ≠ 0) :
    ∑ i : Fin (d + 1), Fin.snoc a c i * Fin.snoc u t i + 0 =
      t * (∑ j : Fin d, a j * (t⁻¹ • u) j + c) := by
  rw [add_zero, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc a j * u j = a j * (t * (t⁻¹ * u j)) := by rw [mul_inv_cancel_left₀ ht]
      _ = t * (a j * (t⁻¹ * u j)) := by ring
  · ring
private lemma realize_homogenizeAux_snoc (φ : QFAffineFormula d) (u : Fin d → ℝ)
    {t : ℝ} (ht : 0 < t) :
    (homogenizeAux φ).Realize (Fin.snoc u t) ↔ φ.Realize (t⁻¹ • u) := by
  induction φ <;> simp_all [homogenizeAux, sum_snoc_eq_mul_inv_smul _ u _ t ht.ne', ht.ne',
    mul_pos_iff_of_pos_left ht]

/-- Positive homogenization of `φ : QFAffineFormula d` in `Fin (d + 1) → ℝ`, replacing each atom
`∑ i, a i * x i + c ⋈ 0` by `∑ i, a i * u i + c * t ⋈ 0` conjoined with `0 < z (Fin.last d)`. -/
noncomputable def posHomogenize (φ : QFAffineFormula d) : QFAffineFormula (d + 1) :=
  (pos (Pi.single (Fin.last d) 1) 0).and (homogenizeAux φ)
@[simp, grind =] theorem realize_posHomogenize (φ : QFAffineFormula d) (z : Fin (d + 1) → ℝ) :
    φ.posHomogenize.Realize z ↔
      0 < z (Fin.last d) ∧ φ.Realize ((z (Fin.last d))⁻¹ • Fin.init z) := by
  have hpos : (pos (Pi.single (Fin.last d) 1) 0).Realize z ↔ 0 < z (Fin.last d) := by
    simp [Pi.single_apply]
  rw [posHomogenize, realize_and, hpos]; refine and_congr_right fun ht ↦ ?_
  conv_lhs => rw [← Fin.snoc_init_self z]
  exact realize_homogenizeAux_snoc φ (Fin.init z) ht
/-- Evaluation of `posHomogenize` at `Fin.snoc u t`. -/
@[grind =] theorem realize_posHomogenize_snoc (φ : QFAffineFormula d) (u : Fin d → ℝ)
    (t : ℝ) : φ.posHomogenize.Realize (Fin.snoc u t) ↔ 0 < t ∧ φ.Realize (t⁻¹ • u) := by simp

private inductive PosAtom (n : ℕ) : Type
  | eqZero (a : Fin n → ℝ) (c : ℝ) : PosAtom n
  | pos (a : Fin n → ℝ) (c : ℝ) : PosAtom n
private def PosAtom.Realize {n : ℕ} : PosAtom n → (Fin n → ℝ) → Prop
  | .eqZero a c, x => ∑ i, a i * x i + c = 0
  | .pos a c, x => 0 < ∑ i, a i * x i + c
private def PosAtom.toFormula {n : ℕ} : PosAtom n → QFAffineFormula n
  | .eqZero a c => .eqZero a c
  | .pos a c => .pos a c
private lemma PosAtom.realize_toFormula {n : ℕ} (at₀ : PosAtom n) (x : Fin n → ℝ) :
    at₀.toFormula.Realize x ↔ at₀.Realize x := by cases at₀ <;> rfl
private def conjToFormula {n : ℕ} (L : List (PosAtom n)) : QFAffineFormula n :=
  L.foldr (fun a acc ↦ a.toFormula.and acc) top
private lemma realize_conjToFormula {n : ℕ} (L : List (PosAtom n)) (x : Fin n → ℝ) :
    (conjToFormula L).Realize x ↔ ∀ a ∈ L, a.Realize x := by
  induction L with
  | nil => simp [conjToFormula]
  | cons a L ih =>
    rw [conjToFormula, List.foldr_cons, realize_and, PosAtom.realize_toFormula,
      List.forall_mem_cons]; exact and_congr_right' ih
private def dnfToFormula {n : ℕ} (D : List (List (PosAtom n))) : QFAffineFormula n :=
  D.foldr (fun L acc ↦ (conjToFormula L).or acc) bot
private lemma realize_dnfToFormula {n : ℕ} (D : List (List (PosAtom n))) (x : Fin n → ℝ) :
    (dnfToFormula D).Realize x ↔ ∃ L ∈ D, ∀ a ∈ L, a.Realize x := by
  induction D with
  | nil => simp [dnfToFormula]
  | cons L D ih =>
    rw [dnfToFormula, List.foldr_cons, realize_or, realize_conjToFormula]
    simp only [List.mem_cons, exists_eq_or_imp]; exact or_congr_right ih
private def dnfAnd {n : ℕ} (D₁ D₂ : List (List (PosAtom n))) : List (List (PosAtom n)) :=
  D₁.flatMap fun L₁ ↦ D₂.map fun L₂ ↦ L₁ ++ L₂
private lemma mem_dnfAnd_realize {n : ℕ} (D₁ D₂ : List (List (PosAtom n))) (x : Fin n → ℝ) :
    (∃ L ∈ dnfAnd D₁ D₂, ∀ a ∈ L, a.Realize x) ↔
      (∃ L₁ ∈ D₁, ∀ a ∈ L₁, a.Realize x) ∧ (∃ L₂ ∈ D₂, ∀ a ∈ L₂, a.Realize x) := by
  simp only [dnfAnd, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨_, ⟨L₁, hL₁, L₂, hL₂, rfl⟩, h⟩ ↦
      ⟨⟨L₁, hL₁, fun a ha ↦ h a (List.mem_append_left _ ha)⟩,
       ⟨L₂, hL₂, fun a ha ↦ h a (List.mem_append_right _ ha)⟩⟩,
    fun ⟨⟨L₁, hL₁, h₁⟩, ⟨L₂, hL₂, h₂⟩⟩ ↦
      ⟨L₁ ++ L₂, ⟨L₁, hL₁, L₂, hL₂, rfl⟩, fun a ha ↦ (List.mem_append.mp ha).elim (h₁ a) (h₂ a)⟩⟩
private noncomputable def toDNFPair {n : ℕ} :
    QFAffineFormula n → List (List (PosAtom n)) × List (List (PosAtom n))
  | .bot => ([], [[]])
  | .eqZero a c => ([[.eqZero a c]], [[.pos a c], [.pos (-a) (-c)]])
  | .pos a c => ([[.pos a c]], [[.eqZero a c], [.pos (-a) (-c)]])
  | .not φ => (toDNFPair φ).swap
  | .or φ ψ => let p₁ := toDNFPair φ; let p₂ := toDNFPair ψ; (p₁.1 ++ p₂.1, dnfAnd p₁.2 p₂.2)
private lemma realize_toDNFPair {n : ℕ} (φ : QFAffineFormula n) (x : Fin n → ℝ) :
    ((∃ L ∈ (toDNFPair φ).1, ∀ a ∈ L, a.Realize x) ↔ φ.Realize x) ∧
      ((∃ L ∈ (toDNFPair φ).2, ∀ a ∈ L, a.Realize x) ↔ ¬ φ.Realize x) := by
  induction φ with
  | bot => simp [toDNFPair]
  | eqZero a c =>
    simp only [toDNFPair, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, forall_eq, PosAtom.Realize, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, realize_eqZero]
    exact ⟨trivial, ⟨fun h _ ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith),
      fun h ↦ (lt_or_gt_of_ne h).elim (fun _ ↦ Or.inr (by linarith)) Or.inl⟩⟩
  | pos a c =>
    simp only [toDNFPair, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, forall_eq, PosAtom.Realize, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, realize_pos, not_lt]
    exact ⟨trivial, ⟨fun h ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith),
      fun h ↦ (lt_or_eq_of_le h).elim (fun _ ↦ Or.inr (by linarith)) Or.inl⟩⟩
  | not _ ih => simpa [toDNFPair] using And.symm ih
  | or _ _ ih₁ ih₂ =>
    simp only [toDNFPair, List.mem_append, realize_or, not_or, mem_dnfAnd_realize]
    exact ⟨⟨fun ⟨L, h, hL⟩ ↦ h.elim (fun h₁ ↦ Or.inl (ih₁.1.mp ⟨L, h₁, hL⟩))
        (fun h₂ ↦ Or.inr (ih₂.1.mp ⟨L, h₂, hL⟩)),
      fun h ↦ h.elim (fun h₁ ↦ let ⟨L, hm, hL⟩ := ih₁.1.mpr h₁; ⟨L, Or.inl hm, hL⟩)
        (fun h₂ ↦ let ⟨L, hm, hL⟩ := ih₂.1.mpr h₂; ⟨L, Or.inr hm, hL⟩)⟩,
      and_congr ih₁.2 ih₂.2⟩

private noncomputable def evalAffine {n : ℕ} (b : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j, b j * x j + c
private lemma evalAffine_snoc (a : Fin (d + 1) → ℝ) (c : ℝ) (x : Fin d → ℝ) (t : ℝ) :
    evalAffine a c (Fin.snoc x t) = a (Fin.last d) * t + evalAffine (Fin.init a) c x := by
  simp only [evalAffine, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]; ring
private noncomputable def substAtom (b : Fin d → ℝ) (c₀ α : ℝ) : PosAtom (d + 1) → PosAtom d
  | .eqZero a c =>
    .eqZero (fun j ↦ a j.castSucc - a (Fin.last d) * α⁻¹ * b j) (c - a (Fin.last d) * α⁻¹ * c₀)
  | .pos a c =>
    .pos (fun j ↦ a j.castSucc - a (Fin.last d) * α⁻¹ * b j) (c - a (Fin.last d) * α⁻¹ * c₀)
private lemma realize_substAtom (b : Fin d → ℝ) (c₀ α : ℝ)
    (at₀ : PosAtom (d + 1)) (x : Fin d → ℝ) :
    (substAtom b c₀ α at₀).Realize x ↔
      at₀.Realize (Fin.snoc x (-α⁻¹ * evalAffine b c₀ x)) := by
  have hlin (a : Fin (d + 1) → ℝ) (c : ℝ) :
      evalAffine (fun j ↦ a j.castSucc - a (Fin.last d) * α⁻¹ * b j)
        (c - a (Fin.last d) * α⁻¹ * c₀) x =
        evalAffine a c (Fin.snoc x (-α⁻¹ * evalAffine b c₀ x)) := by
    have hsum : ∑ j : Fin d, (a j.castSucc - a (Fin.last d) * α⁻¹ * b j) * x j =
        (∑ j : Fin d, a j.castSucc * x j) - a (Fin.last d) * α⁻¹ * ∑ j : Fin d, b j * x j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [evalAffine, hsum, evalAffine_snoc, evalAffine, evalAffine]; dsimp only [Fin.init]; ring
  cases at₀ with
  | eqZero a c =>
    simpa [substAtom, PosAtom.Realize, evalAffine] using iff_of_eq (congrArg (· = 0) (hlin a c))
  | pos a c =>
    simpa [substAtom, PosAtom.Realize, evalAffine] using iff_of_eq (congrArg (0 < ·) (hlin a c))

private noncomputable def findEqPivot : List (PosAtom (d + 1)) → Option ((Fin d → ℝ) × ℝ × ℝ)
  | [] => none
  | .pos _ _ :: rest => findEqPivot rest
  | .eqZero a c :: rest =>
    match SignType.sign (a (Fin.last d)) with
    | .zero => findEqPivot rest
    | .neg | .pos => some (Fin.init a, c, a (Fin.last d))
private lemma findEqPivot_some_spec {L : List (PosAtom (d + 1))}
    {b : Fin d → ℝ} {c₀ α : ℝ} (h : findEqPivot L = some (b, c₀, α)) :
    α ≠ 0 ∧ ∀ (x : Fin d → ℝ) (t : ℝ),
      (∀ at₀ ∈ L, at₀.Realize (Fin.snoc x t)) → t = -α⁻¹ * evalAffine b c₀ x := by
  have hsolve {a : Fin (d + 1) → ℝ} {c : ℝ} (hne : a (Fin.last d) ≠ 0) (x : Fin d → ℝ) (t : ℝ)
      (heq : evalAffine a c (Fin.snoc x t) = 0) :
      t = -(a (Fin.last d))⁻¹ * evalAffine (Fin.init a) c x := by
    rw [evalAffine_snoc] at heq
    exact mul_left_cancel₀ hne (by rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne]; linarith)
  induction L with
  | nil => nomatch h
  | cons at₀ rest ih =>
    cases at₀ with
    | pos _ _ =>
      exact ⟨(ih h).1, fun x t hall ↦ (ih h).2 x t fun _ hat ↦ hall _ (List.mem_cons_of_mem _ hat)⟩
    | eqZero a c =>
      dsimp only [findEqPivot] at h
      cases hs : SignType.sign (a (Fin.last d)) <;> rw [hs] at h
      · exact ⟨(ih h).1,
          fun x t hall ↦ (ih h).2 x t fun _ hat ↦ hall _ (List.mem_cons_of_mem _ hat)⟩
      · injection h with hp; injection hp with hb hcα; injection hcα with hc hαeq
        subst hb hc hαeq; have hne := (sign_eq_neg_one_iff.mp hs).ne
        exact ⟨hne, fun x t hall ↦ hsolve hne x t (hall _ List.mem_cons_self)⟩
      · injection h with hp; injection hp with hb hcα; injection hcα with hc hαeq
        subst hb hc hαeq; have hne := (sign_eq_one_iff.mp hs).ne'
        exact ⟨hne, fun x t hall ↦ hsolve hne x t (hall _ List.mem_cons_self)⟩

private noncomputable def classifyAtoms :
    List (PosAtom (d + 1)) →
      List (PosAtom d) × List ((Fin d → ℝ) × ℝ) × List ((Fin d → ℝ) × ℝ)
  | [] => ([], [], [])
  | .eqZero a c :: rest =>
    let r := classifyAtoms rest; (.eqZero (Fin.init a) c :: r.1, r.2.1, r.2.2)
  | .pos a c :: rest =>
    let r := classifyAtoms rest; let α := a (Fin.last d)
    match SignType.sign α with
    | .zero => (.pos (Fin.init a) c :: r.1, r.2.1, r.2.2)
    | .pos => (r.1, (fun j ↦ -α⁻¹ * a j.castSucc, -α⁻¹ * c) :: r.2.1, r.2.2)
    | .neg => (r.1, r.2.1, (fun j ↦ -α⁻¹ * a j.castSucc, -α⁻¹ * c) :: r.2.2)
private lemma realize_classifyAtoms {L : List (PosAtom (d + 1))}
    (hno : findEqPivot L = none) (x : Fin d → ℝ) (t : ℝ) :
    (∀ at₀ ∈ L, at₀.Realize (Fin.snoc x t)) ↔
      (∀ c₀ ∈ (classifyAtoms L).1, c₀.Realize x) ∧
      (∀ lb ∈ (classifyAtoms L).2.1, evalAffine lb.1 lb.2 x < t) ∧
      (∀ ub ∈ (classifyAtoms L).2.2, t < evalAffine ub.1 ub.2 x) := by
  have hscale (a : Fin (d + 1) → ℝ) (c : ℝ) :
      evalAffine (fun j ↦ -(a (Fin.last d))⁻¹ * a j.castSucc) (-(a (Fin.last d))⁻¹ * c) x =
        -(a (Fin.last d))⁻¹ * evalAffine (Fin.init a) c x := by
    simp only [evalAffine, Fin.init, mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  induction L with
  | nil => simp [classifyAtoms]
  | cons at₀ rest ih =>
    cases at₀ with
    | eqZero a c =>
      dsimp only [findEqPivot] at hno
      cases hs : SignType.sign (a (Fin.last d)) <;> rw [hs] at hno
      · have hhead : (PosAtom.eqZero a c).Realize (Fin.snoc x t) ↔
            (PosAtom.eqZero (Fin.init a) c).Realize x := by
          simpa [PosAtom.Realize, evalAffine, sign_eq_zero_iff.mp hs] using
            congrArg (· = 0) (evalAffine_snoc a c x t)
        simp only [List.forall_mem_cons, classifyAtoms, hhead, ih hno]; tauto
      · nomatch hno
      · nomatch hno
    | pos a c =>
      have ih' := ih hno; dsimp only [classifyAtoms]
      cases hs : SignType.sign (a (Fin.last d))
      · have hhead : (PosAtom.pos a c).Realize (Fin.snoc x t) ↔
            (PosAtom.pos (Fin.init a) c).Realize x := by
          simpa [PosAtom.Realize, evalAffine, sign_eq_zero_iff.mp hs] using
            congrArg (0 < ·) (evalAffine_snoc a c x t)
        simp only [List.forall_mem_cons, hhead, ih']; tauto
      · have hhead : (PosAtom.pos a c).Realize (Fin.snoc x t) ↔
            t < evalAffine (fun j ↦ -(a (Fin.last d))⁻¹ * a j.castSucc)
              (-(a (Fin.last d))⁻¹ * c) x := by
          rw [hscale, show (PosAtom.pos a c).Realize (Fin.snoc x t) ↔
              0 < evalAffine a c (Fin.snoc x t) from Iff.rfl, evalAffine_snoc,
            show -(a (Fin.last d))⁻¹ * evalAffine (Fin.init a) c x =
              evalAffine (Fin.init a) c x / (-a (Fin.last d)) by
              rw [div_neg, div_eq_inv_mul, neg_mul],
            lt_div_iff₀ (neg_pos.mpr (sign_eq_neg_one_iff.mp hs))]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        simp only [List.forall_mem_cons, hhead, ih']; tauto
      · have hhead : (PosAtom.pos a c).Realize (Fin.snoc x t) ↔
            evalAffine (fun j ↦ -(a (Fin.last d))⁻¹ * a j.castSucc)
              (-(a (Fin.last d))⁻¹ * c) x < t := by
          rw [hscale, show (PosAtom.pos a c).Realize (Fin.snoc x t) ↔
              0 < evalAffine a c (Fin.snoc x t) from Iff.rfl, evalAffine_snoc,
            show -(a (Fin.last d))⁻¹ * evalAffine (Fin.init a) c x =
              (-evalAffine (Fin.init a) c x) / a (Fin.last d) by ring,
            div_lt_iff₀ (sign_eq_one_iff.mp hs)]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        simp only [List.forall_mem_cons, hhead, ih']; tauto

private lemma exists_between_lists {α β : Type*} (f : α → ℝ) (g : β → ℝ) (ls : List α)
    (us : List β) :
    (∃ t : ℝ, (∀ a ∈ ls, f a < t) ∧ (∀ b ∈ us, t < g b)) ↔
      ∀ a ∈ ls, ∀ b ∈ us, f a < g b := by
  refine ⟨fun ⟨t, hl, hu⟩ a ha b hb ↦ (hl a ha).trans (hu b hb), fun h ↦ ?_⟩
  classical
  let fs := (ls.map f).toFinset; let gs := (us.map g).toFinset
  have hnotf (hfe : fs = ∅) {a : α} (ha : a ∈ ls) : False :=
    Finset.notMem_empty (f a) (hfe ▸ List.mem_toFinset.mpr (List.mem_map_of_mem ha))
  have hnotg (hge : gs = ∅) {b : β} (hb : b ∈ us) : False :=
    Finset.notMem_empty (g b) (hge ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hb))
  rcases fs.eq_empty_or_nonempty with hfe | hfne <;> rcases gs.eq_empty_or_nonempty with hge | hgne
  · exact ⟨0, fun _ ha ↦ (hnotf hfe ha).elim, fun _ hb ↦ (hnotg hge hb).elim⟩
  · refine ⟨gs.min' hgne - 1, fun _ ha ↦ (hnotf hfe ha).elim, fun b hb ↦ ?_⟩
    linarith [gs.min'_le (g b) (List.mem_toFinset.mpr (List.mem_map_of_mem hb))]
  · refine ⟨fs.max' hfne + 1, fun a ha ↦ ?_, fun _ hb ↦ (hnotg hge hb).elim⟩
    linarith [fs.le_max' (f a) (List.mem_toFinset.mpr (List.mem_map_of_mem ha))]
  · obtain ⟨a₀, ha₀, hfa₀⟩ := List.mem_map.mp (List.mem_toFinset.mp (fs.max'_mem hfne))
    obtain ⟨b₀, hb₀, hgb₀⟩ := List.mem_map.mp (List.mem_toFinset.mp (gs.min'_mem hgne))
    have hlt : fs.max' hfne < gs.min' hgne := hfa₀ ▸ hgb₀ ▸ h a₀ ha₀ b₀ hb₀
    exact ⟨(fs.max' hfne + gs.min' hgne) / 2,
      fun a ha ↦ by linarith [fs.le_max' (f a) (List.mem_toFinset.mpr (List.mem_map_of_mem ha))],
      fun b hb ↦ by linarith [gs.min'_le (g b) (List.mem_toFinset.mpr (List.mem_map_of_mem hb))]⟩

private noncomputable def elimConj (L : List (PosAtom (d + 1))) : List (PosAtom d) :=
  match findEqPivot L with
  | some (b, c₀, α) => L.map (substAtom b c₀ α)
  | none =>
    let r := classifyAtoms L
    r.1 ++ r.2.1.flatMap fun lb ↦ r.2.2.map fun ub ↦ PosAtom.pos (ub.1 - lb.1) (ub.2 - lb.2)
private lemma realize_elimConj (L : List (PosAtom (d + 1))) (x : Fin d → ℝ) :
    (∀ a ∈ elimConj L, a.Realize x) ↔ ∃ t : ℝ, ∀ at₀ ∈ L, at₀.Realize (Fin.snoc x t) := by
  dsimp only [elimConj]
  rcases hpiv : findEqPivot L with _ | ⟨b, c₀, α⟩
  · have hpair (lb ub : (Fin d → ℝ) × ℝ) :
        (PosAtom.pos (ub.1 - lb.1) (ub.2 - lb.2)).Realize x ↔
          evalAffine lb.1 lb.2 x < evalAffine ub.1 ub.2 x := by
      simp only [PosAtom.Realize, evalAffine, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    simp_rw [realize_classifyAtoms hpiv, exists_and_left]
    rw [exists_between_lists (fun lb : (Fin d → ℝ) × ℝ ↦ evalAffine lb.1 lb.2 x)
      (fun ub : (Fin d → ℝ) × ℝ ↦ evalAffine ub.1 ub.2 x)]
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    refine ⟨fun h ↦ ⟨fun c₀ hc₀ ↦ h c₀ (Or.inl hc₀), fun lb hlb ub hub ↦ (hpair lb ub).mp
        (h _ (Or.inr ⟨lb, hlb, ub, hub, rfl⟩))⟩,
      fun ⟨hc, hlu⟩ a ha ↦ ?_⟩
    rcases ha with ha | ⟨lb, hlb, ub, hub, rfl⟩
    · exact hc a ha
    · exact (hpair lb ub).mpr (hlu lb hlb ub hub)
  · obtain ⟨_, hspec⟩ := findEqPivot_some_spec hpiv
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      realize_substAtom]
    exact ⟨fun hall ↦ ⟨-α⁻¹ * evalAffine b c₀ x, hall⟩, fun ⟨t, ht⟩ ↦ hspec x t ht ▸ ht⟩

/-- Explicit Fourier–Motzkin single-variable existential elimination: produces a quantifier-free
affine formula on `Fin d → ℝ` equivalent to `∃ t : ℝ, φ.Realize (Fin.snoc x t)`. -/
noncomputable def elimExists (φ : QFAffineFormula (d + 1)) : QFAffineFormula d :=
  dnfToFormula (((toDNFPair φ).1).map elimConj)
/-- **Fourier–Motzkin quantifier elimination**: `φ.elimExists` realizes `x` if and only if there
exists `t : ℝ` such that `φ` realizes `Fin.snoc x t`. -/
@[simp, grind =] theorem realize_elimExists (φ : QFAffineFormula (d + 1)) (x : Fin d → ℝ) :
    φ.elimExists.Realize x ↔ ∃ t : ℝ, φ.Realize (Fin.snoc x t) := by
  rw [elimExists, realize_dnfToFormula]
  simp only [List.mem_map, exists_exists_and_eq_and, realize_elimConj]
  exact ⟨fun ⟨L, hL, t, ht⟩ ↦ ⟨t, (realize_toDNFPair φ (Fin.snoc x t)).1.mp ⟨L, hL, ht⟩⟩,
    fun ⟨t, ht⟩ ↦ let ⟨L, hL, hall⟩ := (realize_toDNFPair φ (Fin.snoc x t)).1.mpr ht
      ⟨L, hL, t, hall⟩⟩
@[simp] theorem realizeSet_elimExists (φ : QFAffineFormula (d + 1)) :
    φ.elimExists.realizeSet = {x : Fin d → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ φ.realizeSet} := by
  ext x; simp

/-- Iterated Fourier–Motzkin elimination removing the trailing `k` coordinates from a
quantifier-free affine formula on `Fin (d + k) → ℝ`. -/
noncomputable def elimExistsMany : ∀ {k n : ℕ}, QFAffineFormula (n + k) → QFAffineFormula n
  | 0, _, φ => φ
  | _ + 1, _, φ => elimExistsMany φ.elimExists
private lemma append_snoc_eq {k : ℕ} (x : Fin d → ℝ) (y : Fin k → ℝ) (t : ℝ) :
    Fin.append x (Fin.snoc y t) = Fin.snoc (Fin.append x y) t := by
  ext i; refine Fin.addCases (fun a ↦ ?_) (Fin.lastCases ?_ fun c ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd (k + 1) a = (Fin.castAdd k a).castSucc by ext; simp,
      Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right, Fin.snoc_last,
      show Fin.natAdd d (Fin.last k) = Fin.last (d + k) by ext; simp]
    exact (Fin.snoc_last (α := fun _ ↦ ℝ) t (Fin.append x y)).symm
  · rw [Fin.append_right, Fin.snoc_castSucc,
      show Fin.natAdd d c.castSucc = (Fin.natAdd d c).castSucc by ext; simp,
      Fin.snoc_castSucc, Fin.append_right]
/-- Iterated Fourier–Motzkin elimination characterizes existential quantification over `Fin k → ℝ`.
-/
@[simp, grind =] theorem realize_elimExistsMany {k : ℕ} (φ : QFAffineFormula (d + k))
    (x : Fin d → ℝ) :
    φ.elimExistsMany.Realize x ↔ ∃ y : Fin k → ℝ, φ.Realize (Fin.append x y) := by
  induction k with
  | zero =>
    have h0 (y : Fin 0 → ℝ) : Fin.append x y = x := by ext i; exact Fin.append_left ..
    exact ⟨fun hx ↦ ⟨Fin.elim0, (h0 Fin.elim0).symm ▸ hx⟩, fun ⟨y, hy⟩ ↦ h0 y ▸ hy⟩
  | succ k ih =>
    rw [elimExistsMany, ih]; simp only [realize_elimExists]
    exact ⟨fun ⟨y, t, h⟩ ↦ ⟨Fin.snoc y t, (append_snoc_eq x y t).symm ▸ h⟩,
      fun ⟨z, hz⟩ ↦ ⟨Fin.init z, z (Fin.last k), by rwa [← append_snoc_eq, Fin.snoc_init_self]⟩⟩
@[simp] theorem realizeSet_elimExistsMany {k : ℕ} (φ : QFAffineFormula (d + k)) :
    φ.elimExistsMany.realizeSet =
      {x : Fin d → ℝ | ∃ y : Fin k → ℝ, Fin.append x y ∈ φ.realizeSet} := by ext x; simp
end HomogenizeAndFM
end QFAffineFormula

/-! ### 2. Intrinsic semilinear sets on real vector spaces -/

section Semilinear
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A subset `S` of a real vector space `V` is **semilinear** if it belongs to the algebra of sets
generated by closed affine half-spaces `{x : V | l x ≤ c}` (`l : V →ₗ[ℝ] ℝ`, `c : ℝ`). -/
def IsSemilinear (S : Set V) : Prop :=
  S ∈ MeasureTheory.generateSetAlgebra
    (Set.range fun p : (V →ₗ[ℝ] ℝ) × ℝ ↦ {x : V | p.1 x ≤ p.2})

theorem isSemilinear_def (S : Set V) : IsSemilinear S = (S ∈ MeasureTheory.generateSetAlgebra
    (Set.range fun p : (V →ₗ[ℝ] ℝ) × ℝ ↦ {x : V | p.1 x ≤ p.2})) := by rfl
theorem isSemilinear_iff {S : Set V} : IsSemilinear S ↔ S ∈ MeasureTheory.generateSetAlgebra
    (Set.range fun p : (V →ₗ[ℝ] ℝ) × ℝ ↦ {x : V | p.1 x ≤ p.2}) := Iff.rfl
/-- The semilinear subsets of `V` form an algebra of sets. -/
theorem isSetAlgebra_isSemilinear : MeasureTheory.IsSetAlgebra {S : Set V | IsSemilinear S} :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra
@[simp] theorem isSemilinear_empty : IsSemilinear (∅ : Set V) := isSetAlgebra_isSemilinear.empty_mem
@[simp] theorem isSemilinear_univ : IsSemilinear (Set.univ : Set V) :=
  isSetAlgebra_isSemilinear.univ_mem
theorem IsSemilinear.compl {S : Set V} (hS : IsSemilinear S) : IsSemilinear Sᶜ :=
  isSetAlgebra_isSemilinear.compl_mem hS
@[simp] theorem isSemilinear_compl_iff {S : Set V} : IsSemilinear Sᶜ ↔ IsSemilinear S :=
  ⟨fun h ↦ compl_compl S ▸ h.compl, IsSemilinear.compl⟩
theorem IsSemilinear.union {S T : Set V} (hS : IsSemilinear S) (hT : IsSemilinear T) :
    IsSemilinear (S ∪ T) := isSetAlgebra_isSemilinear.union_mem hS hT
theorem IsSemilinear.inter {S T : Set V} (hS : IsSemilinear S) (hT : IsSemilinear T) :
    IsSemilinear (S ∩ T) := isSetAlgebra_isSemilinear.inter_mem hS hT
theorem IsSemilinear.sdiff {S T : Set V} (hS : IsSemilinear S) (hT : IsSemilinear T) :
    IsSemilinear (S \ T) := isSetAlgebra_isSemilinear.sdiff_mem hS hT
theorem IsSemilinear.biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {f : ι → Set V}
    (hf : ∀ i ∈ I, IsSemilinear (f i)) : IsSemilinear (⋃ i ∈ I, f i) := by
  simpa using isSetAlgebra_isSemilinear.biUnion_mem hI.toFinset (by simpa using hf)
theorem IsSemilinear.biInter {ι : Type*} {I : Set ι} (hI : I.Finite) {f : ι → Set V}
    (hf : ∀ i ∈ I, IsSemilinear (f i)) : IsSemilinear (⋂ i ∈ I, f i) := by
  simpa using isSetAlgebra_isSemilinear.biInter_mem hI.toFinset (by simpa using hf)
theorem IsSemilinear.iUnion {ι : Type*} [Finite ι] {f : ι → Set V}
    (hf : ∀ i, IsSemilinear (f i)) : IsSemilinear (⋃ i, f i) := by
  simpa using IsSemilinear.biUnion finite_univ fun i _ ↦ hf i
theorem IsSemilinear.iInter {ι : Type*} [Finite ι] {f : ι → Set V}
    (hf : ∀ i, IsSemilinear (f i)) : IsSemilinear (⋂ i, f i) := by
  simpa using IsSemilinear.biInter finite_univ fun i _ ↦ hf i

/-- Every closed affine half-space `{x : V | l x ≤ c}` is semilinear. -/
theorem isSemilinear_le (l : V →ₗ[ℝ] ℝ) (c : ℝ) : IsSemilinear {x : V | l x ≤ c} :=
  MeasureTheory.self_subset_generateSetAlgebra ⟨(l, c), rfl⟩
/-- Every open affine half-space `{x : V | l x < c}` is semilinear. -/
theorem isSemilinear_lt (l : V →ₗ[ℝ] ℝ) (c : ℝ) : IsSemilinear {x : V | l x < c} := by
  convert (isSemilinear_le (-l) (-c)).compl using 1; ext x; simp [not_le]
/-- Every affine hyperplane `{x : V | l x = c}` is semilinear. -/
theorem isSemilinear_eq (l : V →ₗ[ℝ] ℝ) (c : ℝ) : IsSemilinear {x : V | l x = c} := by
  convert (isSemilinear_le l c).inter (isSemilinear_le (-l) (-c)) using 1
  ext x; simp only [mem_ofPred_eq, mem_inter_iff, LinearMap.neg_apply]
  exact ⟨fun h ↦ ⟨h.le, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ by linarith⟩

/-- The preimage of a semilinear set under any affine map is semilinear. -/
theorem IsSemilinear.preimage_affineMap {S : Set W} (hS : IsSemilinear S) (f : V →ᵃ[ℝ] W) :
    IsSemilinear (f ⁻¹' S) := by
  refine (isSetAlgebra_isSemilinear.preimage f).generateSetAlgebra_subset ?_ hS
  rintro _ ⟨⟨l, c⟩, rfl⟩; change IsSemilinear (f ⁻¹' {y : W | l y ≤ c})
  convert isSemilinear_le (l.comp f.linear) (c - l (f 0)) using 1; ext x
  have hfx : f x = f.linear x + f 0 := by simpa [vadd_eq_add] using f.map_vadd 0 x
  simp only [mem_preimage, mem_ofPred_eq, hfx, map_add, LinearMap.comp_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem IsSemilinear.preimage_linearMap {S : Set W} (hS : IsSemilinear S) (f : V →ₗ[ℝ] W) :
    IsSemilinear (f ⁻¹' S) := hS.preimage_affineMap f.toAffineMap
@[simp] theorem isSemilinear_image_affineEquiv_iff (e : V ≃ᵃ[ℝ] W) {S : Set V} :
    IsSemilinear (e '' S) ↔ IsSemilinear S :=
  ⟨fun h ↦ by simpa [Set.preimage_image_eq _ e.injective] using h.preimage_affineMap e.toAffineMap,
   fun h ↦ by rw [show e '' S = e.symm ⁻¹' S by ext y; simp]; exact
     h.preimage_affineMap e.symm.toAffineMap⟩
@[simp] theorem isSemilinear_image_linearEquiv_iff (e : V ≃ₗ[ℝ] W) {S : Set V} :
    IsSemilinear (e '' S) ↔ IsSemilinear S := isSemilinear_image_affineEquiv_iff e.toAffineEquiv
/-- Cartesian products of semilinear sets are semilinear. -/
theorem IsSemilinear.prod {S : Set V} {T : Set W} (hS : IsSemilinear S) (hT : IsSemilinear T) :
    IsSemilinear (S ×ˢ T) :=
  (hS.preimage_linearMap (LinearMap.fst ℝ V W)).inter
    (hT.preimage_linearMap (LinearMap.snd ℝ V W))

/-- In a finite-dimensional real vector space, every singleton is semilinear. -/
theorem isSemilinear_singleton [FiniteDimensional ℝ V] (x₀ : V) : IsSemilinear ({x₀} : Set V) := by
  let e := (Module.finBasis ℝ V).equivFun
  have hfin : IsSemilinear ({e x₀} : Set (Fin (Module.finrank ℝ V) → ℝ)) := by
    rw [show ({e x₀} : Set _) = ⋂ i, {y | LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i y = e x₀ i}
      by ext y; simp [funext_iff]]
    exact IsSemilinear.iInter fun i ↦
      isSemilinear_eq (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) (e x₀ i)
  convert hfin.preimage_linearMap e.toLinearMap using 1; ext x; simp [e.injective.eq_iff]

/-- Every quantifier-free affine formula defines a semilinear set on `Fin d → ℝ`. -/
theorem QFAffineFormula.isSemilinear_realizeSet {d : ℕ} (φ : QFAffineFormula d) :
    IsSemilinear φ.realizeSet := by
  induction φ with
  | bot => exact isSemilinear_empty
  | eqZero a c =>
    let l : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ i, a i • LinearMap.proj i
    convert isSemilinear_eq l (-c) using 1
    ext x; simp only [QFAffineFormula.realizeSet_eqZero, mem_ofPred_eq, l, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | pos a c =>
    let l : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ i, a i • LinearMap.proj i
    convert isSemilinear_lt (-l) c using 1
    ext x; simp only [QFAffineFormula.realizeSet_pos, mem_ofPred_eq, l, LinearMap.neg_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | not _ ih => exact ih.compl
  | or _ _ ih₁ ih₂ => exact ih₁.union ih₂

/-- A subset of `Fin d → ℝ` is semilinear if and only if it is the realization set of a
quantifier-free affine formula. -/
theorem isSemilinear_fin_iff_exists_qfAffineFormula {d : ℕ} {S : Set (Fin d → ℝ)} :
    IsSemilinear S ↔ ∃ φ : QFAffineFormula d, φ.realizeSet = S := by
  refine ⟨fun hS ↦ ?_, fun ⟨φ, hφ⟩ ↦ hφ ▸ φ.isSemilinear_realizeSet⟩
  have halg : MeasureTheory.IsSetAlgebra
      {T : Set (Fin d → ℝ) | ∃ φ : QFAffineFormula d, φ.realizeSet = T} :=
    ⟨⟨.bot, by simp⟩, fun _ ⟨φ, hφ⟩ ↦ ⟨φ.not, by simp [hφ]⟩,
      fun _ _ ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨φ.or ψ, by simp [hφ, hψ]⟩⟩
  refine halg.generateSetAlgebra_subset ?_ hS; rintro _ ⟨⟨l, c⟩, rfl⟩
  refine ⟨QFAffineFormula.leZero (fun i ↦ l (Pi.single i 1)) (-c), ?_⟩; ext x
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  have hlx : l x = ∑ i : Fin d, l (Pi.single i 1) * x i := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [QFAffineFormula.mem_realizeSet_iff, QFAffineFormula.realize_leZero, mem_ofPred_eq, hlx]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Linear maps between finite-dimensional real vector spaces preserve semilinear sets
(via Fourier–Motzkin elimination). -/
theorem IsSemilinear.image_linearMap [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {S : Set V} (hS : IsSemilinear S) (f : V →ₗ[ℝ] W) : IsSemilinear (f '' S) := by
  let eV := (Module.finBasis ℝ V).equivFun; let eW := (Module.finBasis ℝ W).equivFun
  let f' := eW.toLinearMap.comp (f.comp eV.symm.toLinearMap)
  have hS' : IsSemilinear (eV '' S) := (isSemilinear_image_linearEquiv_iff eV).mpr hS
  let projR : (Fin (Module.finrank ℝ W + Module.finrank ℝ V) → ℝ) →ₗ[ℝ]
      (Fin (Module.finrank ℝ V) → ℝ) :=
    LinearMap.pi fun j ↦ LinearMap.proj (Fin.natAdd (Module.finrank ℝ W) j)
  have hprojR (y : Fin (Module.finrank ℝ W) → ℝ) (x : Fin (Module.finrank ℝ V) → ℝ) :
      projR (Fin.append y x) = x := by ext j; simp [projR]
  let row (i : Fin (Module.finrank ℝ W)) :
      (Fin (Module.finrank ℝ W + Module.finrank ℝ V) → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.castAdd (Module.finrank ℝ V) i) -
      (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (f'.comp projR)
  obtain ⟨ψ, hψ⟩ := isSemilinear_fin_iff_exists_qfAffineFormula.mp
    ((hS'.preimage_linearMap projR).inter (IsSemilinear.iInter fun i ↦ isSemilinear_eq (row i) 0))
  have himg : ψ.elimExistsMany.realizeSet = eW '' (f '' S) := by
    rw [QFAffineFormula.realizeSet_elimExistsMany, hψ]; ext y
    simp only [row, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, hprojR, Fin.append_left, sub_eq_zero, mem_image]
    exact ⟨fun ⟨x, ⟨v, hvS, hxv⟩, hy⟩ ↦
        ⟨f v, ⟨v, hvS, rfl⟩, funext fun i ↦ by simpa [f', ← hxv] using (hy i).symm⟩,
      fun ⟨_, ⟨v, hvS, rfl⟩, hy⟩ ↦ ⟨eV v, ⟨v, hvS, rfl⟩, fun i ↦ by rw [← hy]; simp [f']⟩⟩
  exact (isSemilinear_image_linearEquiv_iff eW).mp (himg ▸ ψ.elimExistsMany.isSemilinear_realizeSet)

/-- Affine maps between finite-dimensional real vector spaces preserve semilinear sets. -/
theorem IsSemilinear.image_affineMap [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {S : Set V} (hS : IsSemilinear S) (f : V →ᵃ[ℝ] W) : IsSemilinear (f '' S) := by
  have heq : f '' S = AffineEquiv.constVAdd ℝ W (f 0) '' (f.linear '' S) := by
    ext w; simp only [mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add]
    refine ⟨fun ⟨v, hv, hw⟩ ↦ ⟨f.linear v, ⟨v, hv, rfl⟩, ?_⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, hw⟩ ↦ ⟨v, hv, ?_⟩⟩ <;>
    · have hfv : f v = f.linear v + f 0 := by simpa [vadd_eq_add] using f.map_vadd 0 v
      rw [← hw, hfv]; exact add_comm _ _
  rw [heq, isSemilinear_image_affineEquiv_iff]; exact hS.image_linearMap f.linear

/-- Every semilinear subset of a finite-dimensional real vector space is a finite union of convex
sets. -/
theorem IsSemilinear.exists_finset_convex [FiniteDimensional ℝ V] {S : Set V}
    (hS : IsSemilinear S) :
    ∃ C : Finset (Set V), (∀ c ∈ C, Convex ℝ c) ∧ S = ⋃ c ∈ C, c := by
  classical
  let e := (Module.finBasis ℝ V).equivFun
  obtain ⟨φ, hφ⟩ := isSemilinear_fin_iff_exists_qfAffineFormula.mp
    ((isSemilinear_image_linearEquiv_iff e).mpr hS)
  let D := (QFAffineFormula.toDNFPair φ).1
  let cell (L : List (QFAffineFormula.PosAtom (Module.finrank ℝ V))) : Set V :=
    {x : V | ∀ at₀ ∈ L, at₀.Realize (e x)}
  refine ⟨D.toFinset.image cell, fun c hc ↦ ?_, ?_⟩
  · obtain ⟨L, -, rfl⟩ := Finset.mem_image.mp hc
    rw [show cell L = ⋂ at₀ ∈ L.toFinset, {x : V | at₀.Realize (e x)} by ext x; simp [cell]]
    refine convex_iInter fun at₀ ↦ convex_iInter fun _ ↦ ?_
    cases at₀ with
    | eqZero a c₀ =>
      convert (convex_singleton (-c₀)).linear_preimage
        ((∑ i, a i • LinearMap.proj i).comp e.toLinearMap) using 1
      ext x; simp only [QFAffineFormula.PosAtom.Realize, mem_ofPred_eq, mem_preimage,
        mem_singleton_iff, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, LinearEquiv.coe_coe, smul_eq_mul]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    | pos a c₀ =>
      convert (convex_Ioi (-c₀)).linear_preimage
        ((∑ i, a i • LinearMap.proj i).comp e.toLinearMap) using 1
      ext x; simp only [QFAffineFormula.PosAtom.Realize, mem_ofPred_eq, mem_preimage, mem_Ioi,
        LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        LinearEquiv.coe_coe, smul_eq_mul]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · ext x
    have hmem : x ∈ S ↔ e x ∈ φ.realizeSet := by rw [hφ, e.injective.mem_set_image]
    rw [hmem, QFAffineFormula.mem_realizeSet_iff, ← (QFAffineFormula.realize_toDNFPair φ (e x)).1]
    simp only [mem_iUnion, Finset.mem_image, List.mem_toFinset]
    exact ⟨fun ⟨L, hL, hx⟩ ↦ ⟨cell L, ⟨L, hL, rfl⟩, hx⟩,
      fun ⟨_, ⟨L, hL, rfl⟩, hx⟩ ↦ ⟨L, hL, hx⟩⟩
end Semilinear

/-! ### 3. Coordinate-free semialgebraic and o-minimal definable sets -/

section CoordinateFreeDefinable
private lemma semialgebraicOMinimalStructure_le (D : Real.OMinimalStructure) :
    Real.semialgebraicOMinimalStructure ≤ D := by
  rw [Real.OMinimalStructure.le_iff]; intro n A hA
  rw [Real.OMinimalStructure.isDefinable_iff,
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff] at hA
  exact TauCeti.IsSemialgebraic.induction
    (fun p ↦ Real.OMinimalStructure.IsDefinable.poly_zero D p)
    (fun p ↦ (Real.OMinimalStructure.IsDefinable.poly_le D p 0).compl.of_eq (by ext x; simp))
    (fun _ _ ih ↦ ih.compl) (fun _ _ _ _ ih₁ ih₂ ↦ ih₁.union ih₂) hA
private lemma isDefinable_iInter_fin (D : Real.OMinimalStructure) {k n : ℕ}
    {F : Fin k → Set (Fin n → ℝ)} (hF : ∀ i : Fin k, D.IsDefinable (F i)) :
    D.IsDefinable (⋂ i : Fin k, F i) := by
  induction k with
  | zero => exact (Real.OMinimalStructure.IsDefinable.univ D n).of_eq (by ext x; simp)
  | succ k ih =>
    exact ((hF 0).inter (ih fun i ↦ hF i.succ)).of_eq (by
      ext x; simpa only [mem_inter_iff, mem_iInter] using (@Fin.forall_fin_succ k (x ∈ F ·)).symm)
private lemma isDefinable_preimage_eval (D : Real.OMinimalStructure) {m n : ℕ}
    {B : Set (Fin n → ℝ)} (hB : D.IsDefinable B) (p : Fin n → MvPolynomial (Fin m) ℝ) :
    D.IsDefinable ((fun x i ↦ MvPolynomial.eval x (p i)) ⁻¹' B) := by
  have hgr : D.IsDefinable (⋂ i : Fin n, {z : Fin (m + n) → ℝ |
      MvPolynomial.eval z (X (Fin.natAdd m i) - MvPolynomial.rename (Fin.castAdd n) (p i)) = 0}) :=
    isDefinable_iInter_fin D fun _ ↦ Real.OMinimalStructure.IsDefinable.poly_zero D _
  refine ((hB.preimage_coord (Fin.natAdd m)).inter hgr).exists_append.of_eq (Set.ext fun x ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, map_sub, eval_X, eval_rename, sub_eq_zero,
    mem_preimage]
  have hl (y : Fin n → ℝ) : Fin.append x y ∘ Fin.castAdd n = x := funext fun _ ↦ Fin.append_left ..
  have hr (y : Fin n → ℝ) : Fin.append x y ∘ Fin.natAdd m = y := funext fun _ ↦ Fin.append_right ..
  refine ⟨fun ⟨y, hyB, hyeq⟩ ↦ ?_, fun hx ↦ ⟨fun i ↦ eval x (p i), by rwa [hr], fun i ↦ ?_⟩⟩
  · rw [hr y] at hyB
    exact (funext fun i ↦ by simpa [hl y, Fin.append_right] using hyeq i) ▸ hyB
  · simp [hl, Fin.append_right]
private lemma isDefinable_image_eval (D : Real.OMinimalStructure) {m n : ℕ}
    {A : Set (Fin m → ℝ)} (hA : D.IsDefinable A) (p : Fin n → MvPolynomial (Fin m) ℝ) :
    D.IsDefinable ((fun x i ↦ MvPolynomial.eval x (p i)) '' A) := by
  have hgr : D.IsDefinable (⋂ i : Fin n, {z : Fin (n + m) → ℝ |
      MvPolynomial.eval z (X (Fin.castAdd m i) - MvPolynomial.rename (Fin.natAdd n) (p i)) = 0}) :=
    isDefinable_iInter_fin D fun _ ↦ Real.OMinimalStructure.IsDefinable.poly_zero D _
  refine ((hA.preimage_coord (Fin.natAdd n)).inter hgr).exists_append.of_eq (Set.ext fun y ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, map_sub, eval_X, eval_rename, sub_eq_zero,
    mem_image]
  have hr (x : Fin m → ℝ) : Fin.append y x ∘ Fin.natAdd n = x := funext fun _ ↦ Fin.append_right ..
  exact ⟨fun ⟨x, hxA, hxeq⟩ ↦ ⟨x, by rwa [hr x] at hxA,
      funext fun i ↦ by simpa [hr x, Fin.append_left] using (hxeq i).symm⟩,
    fun ⟨x, hxA, hy⟩ ↦ ⟨x, by rwa [hr x], fun i ↦ by rw [hr x, Fin.append_left, ← hy]⟩⟩
private noncomputable def affineCoordPolys {m n : ℕ} (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) :
    Fin n → MvPolynomial (Fin m) ℝ :=
  fun i ↦ ∑ j : Fin m, MvPolynomial.C (f.linear (Pi.single j 1) i) * MvPolynomial.X j +
    MvPolynomial.C (f 0 i)
private lemma eval_affineCoordPolys {m n : ℕ} (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) :
    (fun (x : Fin m → ℝ) (i : Fin n) ↦ MvPolynomial.eval x (affineCoordPolys f i)) = f := by
  ext x i
  have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hfx : f x = f.linear x + f 0 := by simpa [vadd_eq_add] using f.map_vadd 0 x
  have hlin : f.linear x i = ∑ j : Fin m, f.linear (Pi.single j 1) i * x j := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp [affineCoordPolys, hfx, hlin]

section DefAndBoolean
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- A subset `S` of a finite-dimensional real vector space `V` is **semialgebraic** if its image
under every linear equivalence `V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ)` is semialgebraic. -/
def IsSemialgebraicSet [FiniteDimensional ℝ V] (S : Set V) : Prop :=
  ∀ e : V ≃ₗ[ℝ] (Fin (Fintype.card (Module.Free.ChooseBasisIndex ℝ V)) → ℝ),
    TauCeti.IsSemialgebraic (e '' S)
/-- A subset `S` of a finite-dimensional real vector space `V` is **definable** in an o-minimal
structure `D : Real.OMinimalStructure` if its image under every linear equivalence
`V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ)` is `D`-definable. -/
def IsOMinimalDefinableSet [FiniteDimensional ℝ V] (D : Real.OMinimalStructure) (S : Set V) :
    Prop :=
  ∀ e : V ≃ₗ[ℝ] (Fin (Fintype.card (Module.Free.ChooseBasisIndex ℝ V)) → ℝ),
    D.IsDefinable (e '' S)
variable [FiniteDimensional ℝ V]
theorem isSemialgebraicSet_def (S : Set V) : IsSemialgebraicSet S =
    ∀ e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ), TauCeti.IsSemialgebraic (e '' S) := by
  rw [IsSemialgebraicSet, ← Module.finrank_eq_card_chooseBasisIndex ℝ V]
theorem isOMinimalDefinableSet_def (D : Real.OMinimalStructure) (S : Set V) :
    IsOMinimalDefinableSet D S =
      ∀ e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ), D.IsDefinable (e '' S) := by
  rw [IsOMinimalDefinableSet, ← Module.finrank_eq_card_chooseBasisIndex ℝ V]
/-- Definability in `Real.semialgebraicOMinimalStructure` coincides with `IsSemialgebraicSet`. -/
@[simp, grind =] theorem isOMinimalDefinableSet_semialgebraicOMinimalStructure_iff {S : Set V} :
    IsOMinimalDefinableSet Real.semialgebraicOMinimalStructure S ↔ IsSemialgebraicSet S := by
  simp [IsOMinimalDefinableSet, IsSemialgebraicSet]
/-- Every semialgebraic subset of `V` is definable in every o-minimal structure `D` on `ℝ`. -/
theorem IsSemialgebraicSet.isOMinimalDefinableSet {S : Set V} (hS : IsSemialgebraicSet S)
    (D : Real.OMinimalStructure) : IsOMinimalDefinableSet D S := fun e ↦
  (Real.OMinimalStructure.le_iff.mp (semialgebraicOMinimalStructure_le D)) _ _ (by simpa using hS e)
/-- Every semilinear subset of `V` is semialgebraic. -/
theorem IsSemilinear.isSemialgebraicSet {S : Set V} (hS : IsSemilinear S) :
    IsSemialgebraicSet S := fun e ↦ by
  obtain ⟨φ, hφ⟩ := isSemilinear_fin_iff_exists_qfAffineFormula.mp
    ((isSemilinear_image_linearEquiv_iff e).mpr hS)
  exact hφ ▸ φ.isSemialgebraic_realizeSet
/-- Every semilinear subset of `V` is definable in any o-minimal structure `D` on `ℝ`. -/
theorem IsSemilinear.isOMinimalDefinableSet {S : Set V} (hS : IsSemilinear S)
    (D : Real.OMinimalStructure) : IsOMinimalDefinableSet D S :=
  hS.isSemialgebraicSet.isOMinimalDefinableSet D

@[simp] theorem isOMinimalDefinableSet_empty (D : Real.OMinimalStructure) :
    IsOMinimalDefinableSet D (∅ : Set V) := isSemilinear_empty.isOMinimalDefinableSet D
@[simp] theorem isSemialgebraicSet_empty : IsSemialgebraicSet (∅ : Set V) :=
  isSemilinear_empty.isSemialgebraicSet
@[simp] theorem isOMinimalDefinableSet_univ (D : Real.OMinimalStructure) :
    IsOMinimalDefinableSet D (Set.univ : Set V) := isSemilinear_univ.isOMinimalDefinableSet D
@[simp] theorem isSemialgebraicSet_univ : IsSemialgebraicSet (Set.univ : Set V) :=
  isSemilinear_univ.isSemialgebraicSet
theorem IsOMinimalDefinableSet.compl {D : Real.OMinimalStructure} {S : Set V}
    (hS : IsOMinimalDefinableSet D S) : IsOMinimalDefinableSet D Sᶜ := fun e ↦ by
  rw [Set.image_compl_eq e.bijective]; exact (hS e).compl
theorem IsSemialgebraicSet.compl {S : Set V} (hS : IsSemialgebraicSet S) :
    IsSemialgebraicSet Sᶜ := fun e ↦ by rw [Set.image_compl_eq e.bijective]; exact (hS e).compl
@[simp] theorem isOMinimalDefinableSet_compl_iff {D : Real.OMinimalStructure} {S : Set V} :
    IsOMinimalDefinableSet D Sᶜ ↔ IsOMinimalDefinableSet D S :=
  ⟨fun h ↦ compl_compl S ▸ h.compl, IsOMinimalDefinableSet.compl⟩
@[simp] theorem isSemialgebraicSet_compl_iff {S : Set V} :
    IsSemialgebraicSet Sᶜ ↔ IsSemialgebraicSet S :=
  ⟨fun h ↦ compl_compl S ▸ h.compl, IsSemialgebraicSet.compl⟩
theorem IsOMinimalDefinableSet.union {D : Real.OMinimalStructure} {S T : Set V}
    (hS : IsOMinimalDefinableSet D S) (hT : IsOMinimalDefinableSet D T) :
    IsOMinimalDefinableSet D (S ∪ T) := fun e ↦ by rw [Set.image_union]; exact (hS e).union (hT e)
theorem IsSemialgebraicSet.union {S T : Set V}
    (hS : IsSemialgebraicSet S) (hT : IsSemialgebraicSet T) :
    IsSemialgebraicSet (S ∪ T) := fun e ↦ by rw [Set.image_union]; exact (hS e).union (hT e)
theorem IsOMinimalDefinableSet.inter {D : Real.OMinimalStructure} {S T : Set V}
    (hS : IsOMinimalDefinableSet D S) (hT : IsOMinimalDefinableSet D T) :
    IsOMinimalDefinableSet D (S ∩ T) := fun e ↦ by
  rw [Set.image_inter e.injective]; exact (hS e).inter (hT e)
theorem IsSemialgebraicSet.inter {S T : Set V}
    (hS : IsSemialgebraicSet S) (hT : IsSemialgebraicSet T) :
    IsSemialgebraicSet (S ∩ T) := fun e ↦ by
  rw [Set.image_inter e.injective]; exact (hS e).inter (hT e)
theorem IsOMinimalDefinableSet.sdiff {D : Real.OMinimalStructure} {S T : Set V}
    (hS : IsOMinimalDefinableSet D S) (hT : IsOMinimalDefinableSet D T) :
    IsOMinimalDefinableSet D (S \ T) := by rw [Set.sdiff_eq]; exact hS.inter hT.compl
theorem IsSemialgebraicSet.sdiff {S T : Set V}
    (hS : IsSemialgebraicSet S) (hT : IsSemialgebraicSet T) :
    IsSemialgebraicSet (S \ T) := by rw [Set.sdiff_eq]; exact hS.inter hT.compl
private lemma isSetAlgebra_isOMinimalDefinableSet (D : Real.OMinimalStructure) :
    MeasureTheory.IsSetAlgebra {S : Set V | IsOMinimalDefinableSet D S} :=
  ⟨isOMinimalDefinableSet_empty D, fun _ ↦ IsOMinimalDefinableSet.compl,
    fun _ _ ↦ IsOMinimalDefinableSet.union⟩
theorem IsOMinimalDefinableSet.biUnion {D : Real.OMinimalStructure} {ι : Type*} {I : Set ι}
    (hI : I.Finite) {f : ι → Set V} (hf : ∀ i ∈ I, IsOMinimalDefinableSet D (f i)) :
    IsOMinimalDefinableSet D (⋃ i ∈ I, f i) := by
  classical
  simpa using (isSetAlgebra_isOMinimalDefinableSet D).biUnion_mem hI.toFinset (by simpa using hf)
theorem IsSemialgebraicSet.biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {f : ι → Set V}
    (hf : ∀ i ∈ I, IsSemialgebraicSet (f i)) : IsSemialgebraicSet (⋃ i ∈ I, f i) := by
  rw [← isOMinimalDefinableSet_semialgebraicOMinimalStructure_iff]
  exact IsOMinimalDefinableSet.biUnion hI fun i hi ↦ by simpa using hf i hi
theorem IsOMinimalDefinableSet.biInter {D : Real.OMinimalStructure} {ι : Type*} {I : Set ι}
    (hI : I.Finite) {f : ι → Set V} (hf : ∀ i ∈ I, IsOMinimalDefinableSet D (f i)) :
    IsOMinimalDefinableSet D (⋂ i ∈ I, f i) := by
  classical
  simpa using (isSetAlgebra_isOMinimalDefinableSet D).biInter_mem hI.toFinset (by simpa using hf)
theorem IsSemialgebraicSet.biInter {ι : Type*} {I : Set ι} (hI : I.Finite) {f : ι → Set V}
    (hf : ∀ i ∈ I, IsSemialgebraicSet (f i)) : IsSemialgebraicSet (⋂ i ∈ I, f i) := by
  rw [← isOMinimalDefinableSet_semialgebraicOMinimalStructure_iff]
  exact IsOMinimalDefinableSet.biInter hI fun i hi ↦ by simpa using hf i hi
theorem IsOMinimalDefinableSet.iUnion {D : Real.OMinimalStructure} {ι : Type*} [Finite ι]
    {f : ι → Set V} (hf : ∀ i, IsOMinimalDefinableSet D (f i)) :
    IsOMinimalDefinableSet D (⋃ i, f i) := by
  simpa using IsOMinimalDefinableSet.biUnion finite_univ fun i _ ↦ hf i
theorem IsSemialgebraicSet.iUnion {ι : Type*} [Finite ι] {f : ι → Set V}
    (hf : ∀ i, IsSemialgebraicSet (f i)) : IsSemialgebraicSet (⋃ i, f i) := by
  simpa using IsSemialgebraicSet.biUnion finite_univ fun i _ ↦ hf i
theorem IsOMinimalDefinableSet.iInter {D : Real.OMinimalStructure} {ι : Type*} [Finite ι]
    {f : ι → Set V} (hf : ∀ i, IsOMinimalDefinableSet D (f i)) :
    IsOMinimalDefinableSet D (⋂ i, f i) := by
  simpa using IsOMinimalDefinableSet.biInter finite_univ fun i _ ↦ hf i
theorem IsSemialgebraicSet.iInter {ι : Type*} [Finite ι] {f : ι → Set V}
    (hf : ∀ i, IsSemialgebraicSet (f i)) : IsSemialgebraicSet (⋂ i, f i) := by
  simpa using IsSemialgebraicSet.biInter finite_univ fun i _ ↦ hf i

/-- Basis independence of `IsOMinimalDefinableSet`. -/
theorem isOMinimalDefinableSet_iff_exists_linearEquiv
    {D : Real.OMinimalStructure} {S : Set V} :
    IsOMinimalDefinableSet D S ↔
      ∃ (n : ℕ) (e : V ≃ₗ[ℝ] (Fin n → ℝ)), D.IsDefinable (e '' S) := by
  rw [isOMinimalDefinableSet_def]
  refine ⟨fun h ↦ ⟨Module.finrank ℝ V, (Module.finBasis ℝ V).equivFun, h _⟩,
    fun ⟨_, e₁, h₁⟩ e₂ ↦ ?_⟩
  let A := (e₁.toLinearMap.comp e₂.symm.toLinearMap).toAffineMap
  rw [show e₂ '' S = A ⁻¹' (e₁ '' S) by ext y; simp [A, e₁.injective.mem_set_image,
    e₂.image_eq_preimage_symm], ← eval_affineCoordPolys A]
  exact isDefinable_preimage_eval D h₁ (affineCoordPolys A)
/-- Basis independence of `IsSemialgebraicSet`. -/
theorem isSemialgebraicSet_iff_exists_linearEquiv {S : Set V} :
    IsSemialgebraicSet S ↔
      ∃ (n : ℕ) (e : V ≃ₗ[ℝ] (Fin n → ℝ)), TauCeti.IsSemialgebraic (e '' S) := by
  rw [← isOMinimalDefinableSet_semialgebraicOMinimalStructure_iff,
    isOMinimalDefinableSet_iff_exists_linearEquiv]; simp
/-- Every singleton in a finite-dimensional real vector space is `D`-definable. -/
theorem isOMinimalDefinableSet_singleton (D : Real.OMinimalStructure) (x₀ : V) :
    IsOMinimalDefinableSet D ({x₀} : Set V) :=
  (isSemilinear_singleton x₀).isOMinimalDefinableSet D
/-- Every singleton in a finite-dimensional real vector space is semialgebraic. -/
theorem isSemialgebraicSet_singleton (x₀ : V) : IsSemialgebraicSet ({x₀} : Set V) :=
  (isSemilinear_singleton x₀).isSemialgebraicSet
end DefAndBoolean

/-- On `Fin d → ℝ`, `IsOMinimalDefinableSet D` coincides with `D.IsDefinable`. -/
@[simp, grind =] theorem isOMinimalDefinableSet_fin_iff {D : Real.OMinimalStructure} {d : ℕ}
    {S : Set (Fin d → ℝ)} : IsOMinimalDefinableSet D S ↔ D.IsDefinable S := by
  rw [isOMinimalDefinableSet_iff_exists_linearEquiv]
  refine ⟨fun ⟨_, e, he⟩ ↦ ?_,
    fun hS ↦ ⟨d, LinearEquiv.refl ℝ _, hS.of_eq (by ext x; simp)⟩⟩
  have h := isDefinable_preimage_eval D he (affineCoordPolys e.toLinearMap.toAffineMap)
  rwa [eval_affineCoordPolys, LinearMap.coe_toAffineMap, LinearEquiv.coe_coe,
    Set.preimage_image_eq _ e.injective] at h
/-- On `Fin d → ℝ`, `IsSemialgebraicSet` coincides with `TauCeti.IsSemialgebraic`. -/
@[simp, grind =] theorem isSemialgebraicSet_fin_iff {d : ℕ} {S : Set (Fin d → ℝ)} :
    IsSemialgebraicSet S ↔ TauCeti.IsSemialgebraic S := by
  rw [← isOMinimalDefinableSet_semialgebraicOMinimalStructure_iff, isOMinimalDefinableSet_fin_iff]
  simp

section Preimage
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
/-- Preimage of a `D`-definable set under an affine map is `D`-definable. -/
theorem IsOMinimalDefinableSet.preimage_affineMap {D : Real.OMinimalStructure} {T : Set W}
    (hT : IsOMinimalDefinableSet D T) (f : V →ᵃ[ℝ] W) :
    IsOMinimalDefinableSet D (f ⁻¹' T) := by
  rw [isOMinimalDefinableSet_def] at hT ⊢
  let eW := (Module.finBasis ℝ W).equivFun; intro eV
  let A := eW.toAffineEquiv.toAffineMap.comp (f.comp eV.symm.toAffineEquiv.toAffineMap)
  rw [show eV '' (f ⁻¹' T) = A ⁻¹' (eW '' T) by
    ext x; simp [A, eW.injective.mem_set_image, eV.image_eq_preimage_symm],
    ← eval_affineCoordPolys A]
  exact isDefinable_preimage_eval D (hT eW) (affineCoordPolys A)
theorem IsSemialgebraicSet.preimage_affineMap {T : Set W} (hT : IsSemialgebraicSet T)
    (f : V →ᵃ[ℝ] W) : IsSemialgebraicSet (f ⁻¹' T) := by
  rw [← isOMinimalDefinableSet_semialgebraicOMinimalStructure_iff] at hT ⊢
  exact hT.preimage_affineMap f
/-- Preimage of a `D`-definable set under a linear map is `D`-definable. -/
theorem IsOMinimalDefinableSet.preimage_linearMap {D : Real.OMinimalStructure} {T : Set W}
    (hT : IsOMinimalDefinableSet D T) (f : V →ₗ[ℝ] W) :
    IsOMinimalDefinableSet D (f ⁻¹' T) := hT.preimage_affineMap f.toAffineMap
/-- Preimage of a semialgebraic set under a linear map is semialgebraic. -/
theorem IsSemialgebraicSet.preimage_linearMap {T : Set W} (hT : IsSemialgebraicSet T)
    (f : V →ₗ[ℝ] W) : IsSemialgebraicSet (f ⁻¹' T) := hT.preimage_affineMap f.toAffineMap

/-- Image of a `D`-definable set under an affine map is `D`-definable. -/
theorem IsOMinimalDefinableSet.image_affineMap {D : Real.OMinimalStructure} {S : Set V}
    (hS : IsOMinimalDefinableSet D S) (f : V →ᵃ[ℝ] W) :
    IsOMinimalDefinableSet D (f '' S) := by
  rw [isOMinimalDefinableSet_def] at hS ⊢
  let eV := (Module.finBasis ℝ V).equivFun; intro eW
  let A := eW.toAffineEquiv.toAffineMap.comp (f.comp eV.symm.toAffineEquiv.toAffineMap)
  rw [show eW '' (f '' S) = A '' (eV '' S) by ext y; simp [A], ← eval_affineCoordPolys A]
  exact isDefinable_image_eval D (hS eV) (affineCoordPolys A)
theorem IsSemialgebraicSet.image_affineMap {S : Set V} (hS : IsSemialgebraicSet S)
    (f : V →ᵃ[ℝ] W) : IsSemialgebraicSet (f '' S) := by
  rw [← isOMinimalDefinableSet_semialgebraicOMinimalStructure_iff] at hS ⊢
  exact hS.image_affineMap f
/-- Image of a `D`-definable set under a linear map is `D`-definable. -/
theorem IsOMinimalDefinableSet.image_linearMap {D : Real.OMinimalStructure} {S : Set V}
    (hS : IsOMinimalDefinableSet D S) (f : V →ₗ[ℝ] W) :
    IsOMinimalDefinableSet D (f '' S) := hS.image_affineMap f.toAffineMap
/-- Image of a semialgebraic set under a linear map is semialgebraic. -/
theorem IsSemialgebraicSet.image_linearMap {S : Set V} (hS : IsSemialgebraicSet S)
    (f : V →ₗ[ℝ] W) : IsSemialgebraicSet (f '' S) := hS.image_affineMap f.toAffineMap
end Preimage

section Prod
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
/-- Cartesian product of `D`-definable sets is `D`-definable. -/
theorem IsOMinimalDefinableSet.prod {D : Real.OMinimalStructure} {S : Set V} {T : Set W}
    (hS : IsOMinimalDefinableSet D S) (hT : IsOMinimalDefinableSet D T) :
    IsOMinimalDefinableSet D (S ×ˢ T) :=
  (hS.preimage_linearMap (LinearMap.fst ℝ V W)).inter
    (hT.preimage_linearMap (LinearMap.snd ℝ V W))
/-- Cartesian product of semialgebraic sets is semialgebraic. -/
theorem IsSemialgebraicSet.prod {S : Set V} {T : Set W}
    (hS : IsSemialgebraicSet S) (hT : IsSemialgebraicSet T) :
    IsSemialgebraicSet (S ×ˢ T) :=
  (hS.preimage_linearMap (LinearMap.fst ℝ V W)).inter
    (hT.preimage_linearMap (LinearMap.snd ℝ V W))
end Prod
end CoordinateFreeDefinable

/-! ### 4. Positive and nonnegative homogenizations -/

section Homogenization
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **positive homogenization** $A^+ = \{(t, u) \in \mathbb{R} \times V \mid t > 0 \wedge
\exists a \in A,\; u = t \cdot a\}$ of a subset `A ⊆ V`. -/
def posHomogenization (A : Set V) : Set (ℝ × V) := {p | 0 < p.1 ∧ ∃ a ∈ A, p.2 = p.1 • a}
theorem posHomogenization_def (A : Set V) :
    posHomogenization A = {p | 0 < p.1 ∧ ∃ a ∈ A, p.2 = p.1 • a} := by rfl
@[simp, grind =] theorem mem_posHomogenization_iff {A : Set V} {p : ℝ × V} :
    p ∈ posHomogenization A ↔ 0 < p.1 ∧ ∃ a ∈ A, p.2 = p.1 • a := Iff.rfl
theorem mem_posHomogenization_iff_inv_smul {A : Set V} {p : ℝ × V} :
    p ∈ posHomogenization A ↔ 0 < p.1 ∧ p.1⁻¹ • p.2 ∈ A := by
  rw [mem_posHomogenization_iff]
  refine and_congr_right fun ht ↦ ⟨?_, fun h ↦ ⟨p.1⁻¹ • p.2, h, (smul_inv_smul₀ ht.ne' p.2).symm⟩⟩
  rintro ⟨a, ha, hp2⟩; rwa [hp2, inv_smul_smul₀ ht.ne']
@[simp] theorem posHomogenization_empty : posHomogenization (∅ : Set V) = ∅ := by ext p; simp

/-- The **nonnegative homogenization**
$A^{\ge 0} = A^+ \cup \{(0, 0)\} \subseteq \mathbb{R} \times V$ of `A ⊆ V`. -/
def nonnegHomogenization (A : Set V) : Set (ℝ × V) := posHomogenization A ∪ {(0, 0)}
theorem nonnegHomogenization_def (A : Set V) :
    nonnegHomogenization A = posHomogenization A ∪ {(0, 0)} := by rfl
@[simp, grind =] theorem mem_nonnegHomogenization_iff {A : Set V} {p : ℝ × V} :
    p ∈ nonnegHomogenization A ↔ p ∈ posHomogenization A ∨ p = (0, 0) := Iff.rfl
/-- The origin `(0, 0)` belongs to `nonnegHomogenization A`. -/
theorem zero_mem_nonnegHomogenization (A : Set V) : (0, 0) ∈ nonnegHomogenization A :=
  Or.inr rfl
theorem fst_nonneg_of_mem_nonnegHomogenization {A : Set V} {p : ℝ × V}
    (hp : p ∈ nonnegHomogenization A) : 0 ≤ p.1 := by
  rcases hp with ⟨ht, -⟩ | rfl; exacts [ht.le, le_rfl]

/-- Positive homogenization preserves convexity. -/
theorem convex_posHomogenization {A : Set V} (hA : Convex ℝ A) :
    Convex ℝ (posHomogenization A) := by
  rintro ⟨t₁, u₁⟩ ⟨ht₁, a₁, ha₁, hu₁⟩ ⟨t₂, u₂⟩ ⟨ht₂, a₂, ha₂, hu₂⟩ α β hα hβ hαβ
  dsimp only at ht₁ hu₁ ht₂ hu₂; subst hu₁ hu₂
  have ht : 0 < α * t₁ + β * t₂ := by
    rcases eq_or_lt_of_le hα with rfl | hαpos
    · simpa [show β = 1 by linarith] using ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos hαpos ht₁) (mul_nonneg hβ ht₂.le)
  refine ⟨ht, (α * t₁ / (α * t₁ + β * t₂)) • a₁ + (β * t₂ / (α * t₁ + β * t₂)) • a₂,
    hA ha₁ ha₂ (div_nonneg (mul_nonneg hα ht₁.le) ht.le)
      (div_nonneg (mul_nonneg hβ ht₂.le) ht.le) (by rw [← add_div, div_self ht.ne']), ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_add, smul_smul,
    mul_div_cancel₀ _ ht.ne']
/-- Nonnegative homogenization preserves convexity. -/
theorem convex_nonnegHomogenization {A : Set V} (hA : Convex ℝ A) :
    Convex ℝ (nonnegHomogenization A) := by
  rintro ⟨t₁, u₁⟩ hp₁ ⟨t₂, u₂⟩ hp₂ α β hα hβ hαβ
  rcases hp₁ with hp₁ | h₀₁ <;> rcases hp₂ with hp₂ | h₀₂
  · exact Or.inl (convex_posHomogenization hA hp₁ hp₂ hα hβ hαβ)
  · cases h₀₂; rcases eq_or_lt_of_le hα with rfl | hαpos
    · simp
    · obtain ⟨ht₁, a₁, ha₁, hu₁⟩ := hp₁; dsimp only at ht₁ hu₁; subst hu₁
      exact Or.inl ⟨by simpa using mul_pos hαpos ht₁, a₁, ha₁, by simp [mul_smul]⟩
  · cases h₀₁; rcases eq_or_lt_of_le hβ with rfl | hβpos
    · simp
    · obtain ⟨ht₂, a₂, ha₂, hu₂⟩ := hp₂; dsimp only at ht₂ hu₂; subst hu₂
      exact Or.inl ⟨by simpa using mul_pos hβpos ht₂, a₂, ha₂, by simp [mul_smul]⟩
  · cases h₀₁; cases h₀₂; simp

/-- Positive homogenization preserves semilinearity over any real vector space. -/
theorem IsSemilinear.posHomogenization {A : Set V} (hA : IsSemilinear A) :
    IsSemilinear (Convex.posHomogenization A) := by
  let U : Set (ℝ × V) := {p | (-LinearMap.fst ℝ ℝ V) p < 0}
  have hU : IsSemilinear U := isSemilinear_lt _ _
  let φ : ℝ × V → V := fun p ↦ p.1⁻¹ • p.2
  rw [show Convex.posHomogenization A = U ∩ φ ⁻¹' A by
    ext p; rw [mem_posHomogenization_iff_inv_smul]; simp [U, φ]]
  have halg : MeasureTheory.IsSetAlgebra {S : Set V | IsSemilinear (U ∩ φ ⁻¹' S)} :=
    { empty_mem := by simp
      compl_mem := fun S hS ↦ by
        change IsSemilinear (U ∩ φ ⁻¹' Sᶜ)
        rw [show U ∩ φ ⁻¹' Sᶜ = U \ (U ∩ φ ⁻¹' S) by ext p; simp]; exact hU.sdiff hS
      union_mem := fun S T hS hT ↦ by
        change IsSemilinear (U ∩ φ ⁻¹' (S ∪ T))
        rw [Set.preimage_union, Set.inter_union_distrib_left]; exact hS.union hT }
  refine halg.generateSetAlgebra_subset ?_ hA; rintro _ ⟨⟨l, c⟩, rfl⟩
  change IsSemilinear (U ∩ φ ⁻¹' {x : V | l x ≤ c})
  rw [show U ∩ φ ⁻¹' {x : V | l x ≤ c} =
      U ∩ {p : ℝ × V | (l.comp (LinearMap.snd ℝ ℝ V) - c • LinearMap.fst ℝ ℝ V) p ≤ 0} by
    ext ⟨t, u⟩
    simp only [U, φ, mem_inter_iff, mem_preimage, mem_ofPred_eq, LinearMap.neg_apply,
      LinearMap.fst_apply, neg_lt_zero, map_smul, smul_eq_mul, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.smul_apply]
    exact and_congr_right fun ht ↦
      (inv_mul_le_iff₀ ht).trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  exact hU.inter (isSemilinear_le _ 0)
/-- Nonnegative homogenization preserves semilinearity in finite dimensions. -/
theorem IsSemilinear.nonnegHomogenization [FiniteDimensional ℝ V] {A : Set V}
    (hA : IsSemilinear A) : IsSemilinear (Convex.nonnegHomogenization A) :=
  hA.posHomogenization.union (isSemilinear_singleton (0, 0))

/-- Positive homogenization preserves o-minimal definability in finite dimensions. -/
theorem IsOMinimalDefinableSet.posHomogenization [FiniteDimensional ℝ V]
    {D : Real.OMinimalStructure} {A : Set V} (hA : IsOMinimalDefinableSet D A) :
    IsOMinimalDefinableSet D (Convex.posHomogenization A) := by
  rw [isOMinimalDefinableSet_def] at hA
  let d := Module.finrank ℝ V; let e := (Module.finBasis ℝ V).equivFun
  let eProd : (ℝ × V) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun p ↦ Fin.snoc (e p.2) p.1, invFun := fun z ↦ (z (Fin.last d), e.symm (Fin.init z))
      left_inv := fun ⟨t, u⟩ ↦ by simp, right_inv := fun z ↦ by simp
      map_add' := fun ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ ↦ by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
      map_smul' := fun r ⟨t, u⟩ ↦ by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp }
  rw [isOMinimalDefinableSet_iff_exists_linearEquiv]; refine ⟨d + 1, eProd, ?_⟩
  let W := {w : Fin (d + 1) → ℝ | 0 < w (Fin.last d)} ∩ {w | w ∘ Fin.castSucc ∈ e '' A}
  have hW : D.IsDefinable W :=
    (Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last d)).inter
      ((hA e).preimage_coord Fin.castSucc)
  let poly : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℝ :=
    Fin.lastCases (X (Fin.last d)) fun j ↦ X (Fin.last d) * X j.castSucc
  refine (isDefinable_image_eval D hW poly).of_eq (Set.ext fun z ↦ ?_)
  simp only [W, poly, mem_image, mem_inter_iff, mem_ofPred_eq, eProd, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, mem_posHomogenization_iff, Prod.exists]
  constructor
  · rintro ⟨w, ⟨hwpos, a, haA, hwa⟩, rfl⟩
    refine ⟨w (Fin.last d), w (Fin.last d) • a, ⟨hwpos, a, haA, rfl⟩, ?_⟩
    ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i; simp [hwa]
  · rintro ⟨t, _, ⟨ht, a, haA, rfl⟩, rfl⟩
    refine ⟨Fin.snoc (e a) t, ⟨by simp [ht], a, haA, by ext j; simp⟩, ?_⟩
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
/-- Positive homogenization preserves semialgebraicity in finite dimensions. -/
theorem IsSemialgebraicSet.posHomogenization [FiniteDimensional ℝ V] {A : Set V}
    (hA : IsSemialgebraicSet A) : IsSemialgebraicSet (Convex.posHomogenization A) := by
  rw [← isOMinimalDefinableSet_semialgebraicOMinimalStructure_iff] at hA ⊢
  exact hA.posHomogenization
/-- Nonnegative homogenization preserves o-minimal definability in finite dimensions. -/
theorem IsOMinimalDefinableSet.nonnegHomogenization [FiniteDimensional ℝ V]
    {D : Real.OMinimalStructure} {A : Set V} (hA : IsOMinimalDefinableSet D A) :
    IsOMinimalDefinableSet D (Convex.nonnegHomogenization A) :=
  hA.posHomogenization.union (isOMinimalDefinableSet_singleton D (0, 0))
/-- Nonnegative homogenization preserves semialgebraicity in finite dimensions. -/
theorem IsSemialgebraicSet.nonnegHomogenization [FiniteDimensional ℝ V] {A : Set V}
    (hA : IsSemialgebraicSet A) : IsSemialgebraicSet (Convex.nonnegHomogenization A) :=
  hA.posHomogenization.union (isSemialgebraicSet_singleton (0, 0))
end Homogenization

/-! ### 5. Hemihedra and equivalence with bounded convex semilinear sets -/

section Hemihedra
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
private lemma convex_intrinsicInterior {C : Set V} (hC : Convex ℝ C) :
    Convex ℝ (intrinsicInterior ℝ C) :=
  convex_iff_openSegment_subset.mpr fun _ hx _ hy ↦
    hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure (intrinsicInterior_subset hy))
/-- A subset `H` of a real normed space `V` is a **hemihedron** if `H` is convex and equals a
finite union of intrinsic interiors (`relint`) of convex polytopes in `V`. -/
def IsHemihedron (H : Set V) : Prop :=
  Convex ℝ H ∧ ∃ Q : Finset (Set V), (∀ q ∈ Q, IsPolytope q) ∧
    H = ⋃ q ∈ Q, intrinsicInterior ℝ q
theorem isHemihedron_def (H : Set V) :
    IsHemihedron H = (Convex ℝ H ∧ ∃ Q : Finset (Set V), (∀ q ∈ Q, IsPolytope q) ∧
      H = ⋃ q ∈ Q, intrinsicInterior ℝ q) := by rfl
@[simp, grind =] theorem isHemihedron_iff {H : Set V} :
    IsHemihedron H ↔ Convex ℝ H ∧ ∃ Q : Finset (Set V), (∀ q ∈ Q, IsPolytope q) ∧
      H = ⋃ q ∈ Q, intrinsicInterior ℝ q := Iff.rfl
/-- Every hemihedron is convex. -/
theorem IsHemihedron.convex {H : Set V} (hH : IsHemihedron H) : Convex ℝ H := hH.1
/-- Every hemihedron is bounded. -/
theorem IsHemihedron.isBounded {H : Set V} (hH : IsHemihedron H) : Bornology.IsBounded H := by
  obtain ⟨-, Q, hQ, rfl⟩ := hH
  exact (Bornology.isBounded_biUnion_finset Q).mpr fun q hq ↦
    (hQ q hq).isBounded.subset intrinsicInterior_subset
/-- The empty subset of `V` is a hemihedron. -/
theorem isHemihedron_empty : IsHemihedron (∅ : Set V) := ⟨convex_empty, ∅, by simp, by simp⟩
/-- Every singleton subset of `V` is a hemihedron. -/
theorem isHemihedron_singleton (x : V) : IsHemihedron ({x} : Set V) :=
  ⟨convex_singleton x, {{x}},
    fun _ hq ↦ Finset.mem_singleton.mp hq ▸ isPolytope_singleton x, by simp⟩
/-- The intrinsic interior of any convex polytope is a hemihedron. -/
theorem isHemihedron_intrinsicInterior_of_isPolytope {P : Set V} (hP : IsPolytope P) :
    IsHemihedron (intrinsicInterior ℝ P) :=
  ⟨convex_intrinsicInterior hP.convex, {P}, fun _ hq ↦ Finset.mem_singleton.mp hq ▸ hP, by simp⟩
/-- In a finite-dimensional real normed space, every convex polytope is a hemihedron (decomposed
into the relative interiors of its nonempty faces). -/
theorem isHemihedron_of_isPolytope [FiniteDimensional ℝ V] {P : Set V} (hP : IsPolytope P) :
    IsHemihedron P := by
  refine ⟨hP.convex, hP.nonemptyFacesFinset, fun F hF ↦
    hP.of_isFace (hP.mem_nonemptyFacesFinset_iff.mp hF).1, ?_⟩
  conv_lhs => rw [eq_biUnion_intrinsicInterior_nonemptyFaces hP]
  ext x; simp
private noncomputable def coordLin {d : ℕ} (e : V ≃ₗ[ℝ] (Fin d → ℝ)) (a : Fin d → ℝ) :
    V →ₗ[ℝ] ℝ := (∑ i, a i • LinearMap.proj i).comp e.toLinearMap
private noncomputable def linAddConstContAffine [FiniteDimensional ℝ V]
    (l : V →ₗ[ℝ] ℝ) (c : ℝ) : V →ᴬ[ℝ] ℝ :=
  { toFun := fun x ↦ l x + c, linear := l
    map_vadd' := fun _ _ ↦ by simp only [vadd_eq_add, map_add]; ring
    cont := l.continuous_of_finiteDimensional.add continuous_const }
private noncomputable def atomConstraints [FiniteDimensional ℝ V]
    {d : ℕ} (e : V ≃ₗ[ℝ] (Fin d → ℝ)) :
    List (QFAffineFormula.PosAtom d) → List ((V →ᴬ[ℝ] ℝ) × Bool)
  | [] => []
  | .eqZero a c :: rest =>
    (linAddConstContAffine (coordLin e a) c, false) ::
      (linAddConstContAffine (-coordLin e a) (-c), false) :: atomConstraints e rest
  | .pos a c :: rest =>
    (linAddConstContAffine (-coordLin e a) (-c), true) :: atomConstraints e rest

private lemma mem_atomConstraints_iff [FiniteDimensional ℝ V] {d : ℕ}
    (e : V ≃ₗ[ℝ] (Fin d → ℝ)) (L : List (QFAffineFormula.PosAtom d)) :
    (∀ x : V, (∀ at₀ ∈ L, at₀.Realize (e x)) ↔
      (∀ p ∈ atomConstraints e L, p.1 x ≤ 0) ∧
      (∀ p ∈ atomConstraints e L, p.2 = true → p.1 x < 0)) ∧
    (∀ p ∈ atomConstraints e L, p.2 = false → ∀ x : V,
      (∀ q ∈ atomConstraints e L, q.1 x ≤ 0) → p.1 x = 0) := by
  induction L with
  | nil => simp [atomConstraints]
  | cons at₀ rest ih =>
    cases at₀ with
    | eqZero a c =>
      have hval (x : V) : linAddConstContAffine (coordLin e a) c x =
          ∑ i, a i * e x i + c := by simp [linAddConstContAffine, coordLin]
      have hvaln (x : V) : linAddConstContAffine (-coordLin e a) (-c) x =
          -(∑ i, a i * e x i + c) := by simp [linAddConstContAffine, coordLin]; ring
      refine ⟨fun x ↦ ?_, fun p hp hpf x hall ↦ ?_⟩
      · rw [List.forall_mem_cons, ih.1 x]
        dsimp only [atomConstraints, QFAffineFormula.PosAtom.Realize]
        simp only [List.forall_mem_cons, Bool.false_eq_true, IsEmpty.forall_iff, true_and,
          hval x, hvaln x]
        exact ⟨fun ⟨h0, hle, hlt⟩ ↦ ⟨⟨by linarith, by linarith, hle⟩, hlt⟩,
          fun ⟨⟨h1, h2, hle⟩, hlt⟩ ↦ ⟨by linarith, hle, hlt⟩⟩
      · dsimp only [atomConstraints] at hp hall
        rw [List.forall_mem_cons, List.forall_mem_cons] at hall
        rcases List.mem_cons.mp hp with rfl | hp'
        · linarith [hval x, hvaln x, hall.1, hall.2.1]
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · linarith [hval x, hvaln x, hall.1, hall.2.1]
          · exact ih.2 p hp'' hpf x hall.2.2
    | pos a c =>
      have hvaln (x : V) : linAddConstContAffine (-coordLin e a) (-c) x =
          -(∑ i, a i * e x i + c) := by simp [linAddConstContAffine, coordLin]; ring
      refine ⟨fun x ↦ ?_, fun p hp hpf x hall ↦ ?_⟩
      · rw [List.forall_mem_cons, ih.1 x]
        dsimp only [atomConstraints, QFAffineFormula.PosAtom.Realize]
        simp only [List.forall_mem_cons, forall_true_left, hvaln x]
        exact ⟨fun ⟨h0, hle, hlt⟩ ↦ ⟨⟨by linarith, hle⟩, by linarith, hlt⟩,
          fun ⟨⟨_, hle⟩, h0, hlt⟩ ↦ ⟨by linarith, hle, hlt⟩⟩
      · dsimp only [atomConstraints] at hp hall; rw [List.forall_mem_cons] at hall
        rcases List.mem_cons.mp hp with rfl | hp'
        · nomatch hpf
        · exact ih.2 p hp' hpf x hall.2

private lemma isPolytope_closure_and_intrinsicInterior_eq [FiniteDimensional ℝ V]
    {d : ℕ} (e : V ≃ₗ[ℝ] (Fin d → ℝ)) (L : List (QFAffineFormula.PosAtom d))
    (hne : {x : V | ∀ at₀ ∈ L, at₀.Realize (e x)}.Nonempty)
    (hb : Bornology.IsBounded {x : V | ∀ at₀ ∈ L, at₀.Realize (e x)}) :
    IsPolytope (closure {x : V | ∀ at₀ ∈ L, at₀.Realize (e x)}) ∧
      intrinsicInterior ℝ (closure {x : V | ∀ at₀ ∈ L, at₀.Realize (e x)}) =
        {x : V | ∀ at₀ ∈ L, at₀.Realize (e x)} := by
  set C : Set V := {x : V | ∀ at₀ ∈ L, at₀.Realize (e x)}
  let gs := atomConstraints e L; let g : Fin gs.length → (V →ᴬ[ℝ] ℝ) := fun k ↦ (gs.get k).1
  let P : Set V := {x : V | ∀ k : Fin gs.length, g k x ≤ 0}
  obtain ⟨hmem, hfalse⟩ := mem_atomConstraints_iff e L
  have hgs_iff {Q : ((V →ᴬ[ℝ] ℝ) × Bool) → Prop} :
      (∀ p ∈ gs, Q p) ↔ ∀ k : Fin gs.length, Q (gs.get k) :=
    ⟨fun h k ↦ h _ (List.get_mem gs k),
      fun h p hp ↦ let ⟨k, hk⟩ := List.mem_iff_get.mp hp; hk ▸ h k⟩
  have hC_iff (x : V) : x ∈ C ↔ (∀ k : Fin gs.length, g k x ≤ 0) ∧
      (∀ k : Fin gs.length, (gs.get k).2 = true → g k x < 0) :=
    (hmem x).trans (and_congr hgs_iff hgs_iff)
  have hCP : C ⊆ P := fun x hx ↦ ((hC_iff x).mp hx).1
  have hPpoly := TauCeti.isConvexPolyhedron_iff.mpr ⟨gs.length, g, (rfl : P = _)⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hcl_eq : closure C = P := by
    refine Subset.antisymm (closure_minimal hCP hPpoly.isClosed) fun x hxP ↦ ?_
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x₀ + t • x) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun t : ℝ ↦ (1 - t) • x₀ + t • x)
        (nhdsWithin 1 (Iio 1)) (nhds x) := by
      simpa [sub_self, zero_smul, one_smul, zero_add] using
        (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))
      self_mem_nhdsWithin] with t ht
    rw [hC_iff]
    have hlin (k : Fin gs.length) :
        g k ((1 - t) • x₀ + t • x) = (1 - t) * g k x₀ + t * g k x := by
      rw [← AffineMap.lineMap_apply_module]
      change (g k).toAffineMap (AffineMap.lineMap x₀ x t) = _
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; rfl
    obtain ⟨hx₀le, hx₀lt⟩ := (hC_iff x₀).mp hx₀
    exact ⟨fun k ↦ hlin k ▸ add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht.2).le (hx₀le k))
        (mul_nonpos_of_nonneg_of_nonpos ht.1.le (hxP k)),
      fun k hk ↦ hlin k ▸ add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) (hx₀lt k hk))
        (mul_nonpos_of_nonneg_of_nonpos ht.1.le (hxP k))⟩
  rw [hcl_eq]
  have hcomp := Metric.isCompact_of_isClosed_isBounded hPpoly.isClosed (hcl_eq ▸ hb.closure)
  refine ⟨(isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨⟨x₀, hCP hx₀⟩, hcomp, hPpoly⟩).2, ?_⟩
  ext x; rw [TauCeti.mem_intrinsicInterior_iff_forall_lt g (rfl : P = _), hC_iff]
  refine and_congr_right fun hxP ↦ forall_congr' fun k ↦ imp_congr_left ?_
  cases hgk : (gs.get k).2
  · exact ⟨fun ⟨p, hpP, hlt⟩ ↦ (hlt.ne (hfalse _ (List.get_mem gs k) hgk p
      (hgs_iff.mpr hpP))).elim, fun h ↦ Bool.noConfusion h⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨x₀, hCP hx₀, ((hC_iff x₀).mp hx₀).2 k hgk⟩⟩

private lemma isSemilinear_intrinsicInterior_of_isPolytope [FiniteDimensional ℝ V]
    {P : Set V} (hP : IsPolytope P) : IsSemilinear (intrinsicInterior ℝ P) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · simp
  obtain ⟨n, g, hPeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hPne, hP⟩).isConvexPolyhedron
  let J : Set (Fin n) := {j | ∃ p ∈ P, g j p < 0}
  rw [show intrinsicInterior ℝ P =
      (⋂ j : Fin n, (g j).toAffineMap ⁻¹' {t : ℝ | LinearMap.id (R := ℝ) (M := ℝ) t ≤ 0}) ∩
      (⋂ j ∈ J, (g j).toAffineMap ⁻¹' {t : ℝ | LinearMap.id (R := ℝ) (M := ℝ) t < 0}) by
    ext x; rw [TauCeti.mem_intrinsicInterior_iff_forall_lt g hPeq]
    simp only [J, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq, LinearMap.id_coe, id_eq]
    exact and_congr_left' (by rw [hPeq]; rfl)]
  exact (IsSemilinear.iInter fun j ↦
      (isSemilinear_le (LinearMap.id (R := ℝ) (M := ℝ)) 0).preimage_affineMap
        (g j).toAffineMap).inter
    (IsSemilinear.biInter (Set.toFinite J) fun j _ ↦
      (isSemilinear_lt (LinearMap.id (R := ℝ) (M := ℝ)) 0).preimage_affineMap (g j).toAffineMap)

/-- In a finite-dimensional real normed space, a subset is bounded and semilinear if and only if
it is a finite union of intrinsic interiors of convex polytopes. -/
theorem isBounded_and_isSemilinear_iff_exists_finset_isPolytope [FiniteDimensional ℝ V]
    {S : Set V} :
    Bornology.IsBounded S ∧ IsSemilinear S ↔
      ∃ Q : Finset (Set V), (∀ q ∈ Q, IsPolytope q) ∧
        S = ⋃ q ∈ Q, intrinsicInterior ℝ q := by
  classical
  refine ⟨fun ⟨hb, hsemi⟩ ↦ ?_, fun ⟨Q, hQ, hSeq⟩ ↦ ?_⟩
  · let e := (Module.finBasis ℝ V).equivFun
    obtain ⟨φ, hφ⟩ := isSemilinear_fin_iff_exists_qfAffineFormula.mp
      ((isSemilinear_image_linearEquiv_iff e).mpr hsemi)
    let D := (QFAffineFormula.toDNFPair φ).1
    let cell (L : List (QFAffineFormula.PosAtom (Module.finrank ℝ V))) : Set V :=
      {x : V | ∀ at₀ ∈ L, at₀.Realize (e x)}
    have hS_union : S = ⋃ L ∈ D.toFinset, cell L := by
      ext x; rw [show (x ∈ S) ↔ e x ∈ φ.realizeSet by rw [hφ, e.injective.mem_set_image],
        QFAffineFormula.mem_realizeSet_iff, ← (QFAffineFormula.realize_toDNFPair φ (e x)).1]
      simp [D, cell]
    let D' := D.toFinset.filter fun L ↦ (cell L).Nonempty
    have hcell_sub {L} (hL : L ∈ D') : cell L ⊆ S := fun x hx ↦ by
      rw [hS_union]; exact mem_iUnion₂.mpr ⟨L, (Finset.mem_filter.mp hL).1, hx⟩
    refine ⟨D'.image fun L ↦ closure (cell L), fun q hq ↦ ?_, ?_⟩
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hq
      exact (isPolytope_closure_and_intrinsicInterior_eq e L
        (Finset.mem_filter.mp hL).2 (hb.subset (hcell_sub hL))).1
    · rw [Finset.set_biUnion_finset_image]; ext x; rw [hS_union]; simp only [mem_iUnion]
      refine ⟨fun ⟨L, hLD, hxL⟩ ↦ ?_, fun ⟨L, hL', hxint⟩ ↦ ?_⟩
      · have hL' : L ∈ D' := Finset.mem_filter.mpr ⟨hLD, ⟨x, hxL⟩⟩
        exact ⟨L, hL', by rwa [(isPolytope_closure_and_intrinsicInterior_eq e L ⟨x, hxL⟩
          (hb.subset (hcell_sub hL'))).2]⟩
      · rw [(isPolytope_closure_and_intrinsicInterior_eq e L (Finset.mem_filter.mp hL').2
          (hb.subset (hcell_sub hL'))).2] at hxint
        exact ⟨L, (Finset.mem_filter.mp hL').1, hxint⟩
  · subst hSeq
    exact ⟨(Bornology.isBounded_biUnion_finset Q).mpr fun q hq ↦
        (hQ q hq).isBounded.subset intrinsicInterior_subset,
      IsSemilinear.biUnion Q.finite_toSet fun q hq ↦
        isSemilinear_intrinsicInterior_of_isPolytope (hQ q hq)⟩
/-- **Characterization of hemihedra**: in a finite-dimensional real normed space, a subset `H` is a
hemihedron if and only if `H` is bounded, convex, and semilinear. -/
theorem isHemihedron_iff_isBounded_convex_isSemilinear [FiniteDimensional ℝ V] {H : Set V} :
    IsHemihedron H ↔ Bornology.IsBounded H ∧ Convex ℝ H ∧ IsSemilinear H := by
  rw [isHemihedron_iff]
  refine ⟨fun ⟨hconv, Q, hQ, hHeq⟩ ↦ ?_, fun ⟨hb, hconv, hsemi⟩ ↦
    ⟨hconv, isBounded_and_isSemilinear_iff_exists_finset_isPolytope.mp ⟨hb, hsemi⟩⟩⟩
  obtain ⟨hb, hsemi⟩ := isBounded_and_isSemilinear_iff_exists_finset_isPolytope.mpr ⟨Q, hQ, hHeq⟩
  exact ⟨hb, hconv, hsemi⟩
/-- In a finite-dimensional real normed space, a subset is bounded and semilinear if and only if
it is a finite union of hemihedra. -/
theorem isBounded_and_isSemilinear_iff_exists_finset_isHemihedron [FiniteDimensional ℝ V]
    {S : Set V} :
    Bornology.IsBounded S ∧ IsSemilinear S ↔
      ∃ H : Finset (Set V), (∀ h ∈ H, IsHemihedron h) ∧ S = ⋃ h ∈ H, h := by
  classical
  rw [isBounded_and_isSemilinear_iff_exists_finset_isPolytope]
  refine ⟨fun ⟨Q, hQ, hSeq⟩ ↦ ⟨Q.image (intrinsicInterior ℝ), ?_, ?_⟩, fun ⟨H, hH, hSeq⟩ ↦ ?_⟩
  · intro h hh; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hh
    exact isHemihedron_intrinsicInterior_of_isPolytope (hQ q hq)
  · simpa [Finset.set_biUnion_finset_image] using hSeq
  · rw [← isBounded_and_isSemilinear_iff_exists_finset_isPolytope, hSeq]
    exact ⟨(Bornology.isBounded_biUnion_finset H).mpr fun h hh ↦ (hH h hh).isBounded,
      IsSemilinear.biUnion H.finite_toSet fun h hh ↦
        (isHemihedron_iff_isBounded_convex_isSemilinear.mp (hH h hh)).2.2⟩
/-- Every hemihedron in a finite-dimensional real normed space is semilinear. -/
theorem IsHemihedron.isSemilinear [FiniteDimensional ℝ V] {H : Set V} (hH : IsHemihedron H) :
    IsSemilinear H := (isHemihedron_iff_isBounded_convex_isSemilinear.mp hH).2.2
/-- Every hemihedron in a finite-dimensional real normed space is semialgebraic. -/
theorem IsHemihedron.isSemialgebraicSet [FiniteDimensional ℝ V] {H : Set V}
    (hH : IsHemihedron H) : IsSemialgebraicSet H := hH.isSemilinear.isSemialgebraicSet
/-- Every hemihedron in a finite-dimensional real normed space is definable in any o-minimal
structure `D` on `ℝ`. -/
theorem IsHemihedron.isOMinimalDefinableSet [FiniteDimensional ℝ V] {H : Set V}
    (hH : IsHemihedron H) (D : Real.OMinimalStructure) : IsOMinimalDefinableSet D H :=
  hH.isSemilinear.isOMinimalDefinableSet D
/-- Linear maps between finite-dimensional real normed spaces preserve hemihedra. -/
theorem IsHemihedron.image_linearMap [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {H : Set V} (hH : IsHemihedron H) (f : V →ₗ[ℝ] W) : IsHemihedron (f '' H) := by
  rw [isHemihedron_iff_isBounded_convex_isSemilinear] at hH ⊢
  exact ⟨f.toContinuousLinearMap.lipschitzWith.isBounded_image hH.1,
    hH.2.1.linear_image f, hH.2.2.image_linearMap f⟩
/-- Negative sharpness witness: the unbounded closed ray `[0, ∞) ⊆ ℝ` is convex and semilinear,
but is not a hemihedron. -/
theorem not_isHemihedron_Ici_zero : ¬ IsHemihedron (Set.Ici (0 : ℝ)) := fun h ↦ by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp h.isBounded
  have hm : max R 0 + 1 ∈ Metric.closedBall (0 : ℝ) R := hR (mem_Ici.mpr (by positivity))
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
  linarith [le_max_left R 0]
/-- Negative sharpness witness: the compact parabola arc
`{(x, y) ∈ ℝ² | y = x² ∧ 0 ≤ x ≤ 1}` is bounded and semialgebraic, but is not semilinear. -/
theorem not_isSemilinear_parabolaArc :
    ¬ IsSemilinear {p : Fin 2 → ℝ | p 1 = (p 0) ^ 2 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1} := by
  intro hsemi; obtain ⟨C, hCconv, hCeq⟩ := hsemi.exists_finset_convex
  let γ : Set.Icc (0 : ℝ) 1 → Fin 2 → ℝ := fun t ↦ ![t.1, t.1 ^ 2]
  have hγ (t : Set.Icc (0 : ℝ) 1) : ∃ c ∈ C, γ t ∈ c := by
    have ht : γ t ∈ {p : Fin 2 → ℝ | p 1 = (p 0) ^ 2 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1} := ⟨rfl, t.2.1, t.2.2⟩
    rw [hCeq] at ht; simpa only [mem_iUnion, exists_prop] using ht
  choose f hfC hfmem using hγ
  have : Infinite (Set.Icc (0 : ℝ) 1) := (Set.Icc_infinite zero_lt_one).to_subtype
  obtain ⟨t₁, t₂, hne, hfeq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun t : Set.Icc (0 : ℝ) 1 ↦ (⟨f t, hfC t⟩ : C))
  have hfeq' : f t₁ = f t₂ := congrArg Subtype.val hfeq
  have hmid : (1 / 2 : ℝ) • γ t₁ + (1 / 2 : ℝ) • γ t₂ ∈ f t₁ :=
    (hCconv (f t₁) (hfC t₁)) (hfmem t₁) (hfeq' ▸ hfmem t₂)
      (by positivity) (by positivity) (by norm_num)
  have hmid_par : (1 / 2 : ℝ) • γ t₁ + (1 / 2 : ℝ) • γ t₂ ∈
      {p : Fin 2 → ℝ | p 1 = (p 0) ^ 2 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1} :=
    hCeq ▸ mem_iUnion₂.mpr ⟨f t₁, hfC t₁, hmid⟩
  have heq_coord : (1 / 2 : ℝ) * t₁.1 ^ 2 + (1 / 2 : ℝ) * t₂.1 ^ 2 =
      ((1 / 2 : ℝ) * t₁.1 + (1 / 2 : ℝ) * t₂.1) ^ 2 := by simpa [γ] using hmid_par.1
  exact hne (Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (t₁.1 - t₂.1) ^ 2 = 0))))
end Hemihedra
end Convex
end Papers.arxiv_2608_07794
