module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.LinearRepresentation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Representations, Schützenberger Minimization, and Rank-1 Factorizations

This module formalizes finite-dimensional real linear representations $(\lambda, \varphi, \gamma)$
using the canonical carrier `TauCeti.LinearRepresentation A (Fin n) ℝ`, non-negativity,
equivalence, reduced/minimal representations, Schützenberger's minimization theorem and uniqueness
up to linear isomorphism, and rank-1 outer-product factorizations from Sections 3 and 4 of Béal,
Jugé, Gilburg, Mairesse, and Perrin, *Sofic measures* (`arXiv:2604.11212v2`).

## Main declarations

* `Papers.arxiv_2604_11212.colVec`: right column-vector action $\varphi(w)\gamma \in \mathbb{R}^n$
  for `rep : TauCeti.LinearRepresentation A (Fin n) ℝ`.
* `Papers.arxiv_2604_11212.IsNonnegRep`, `Papers.arxiv_2604_11212.EquivalentRep`,
  `Papers.arxiv_2604_11212.IsReducedRep`: non-negative representations, equivalence of
  representations, and left/right spanning condition for reduced representations.
* `Papers.arxiv_2604_11212.exists_reduced_equivalent_with_rank`,
  `Papers.arxiv_2604_11212.exists_reduced_equivalent`, and
  `Papers.arxiv_2604_11212.reduced_unique_iso`: Schützenberger minimization (with the rank bound
  $\mathrm{rank}(\varphi'(w)) \le \mathrm{rank}(\varphi(w))$) and uniqueness of reduced equivalent
  representations up to `Matrix.GeneralLinearGroup`.
* `Papers.arxiv_2604_11212.rank_le_one_iff_exists_outer` and
  `Papers.arxiv_2604_11212.matrixWord_rank_le_of_equivalent_reduced`: outer-product
  characterization of matrices of rank $\le 1$ and preservation of $\mathrm{rank}(\varphi(w)) \le r$
  under passage to a reduced equivalent representation.

## Source correspondence

* `soficMeasures.tex`, Sections 3 and 4:
  - Section 3 (`\label{eqLinRep}`, lines 310–319): `TauCeti.LinearRepresentation`,
    `TauCeti.LinearRepresentation.matrixWord`, `TauCeti.LinearRepresentation.eval`, `colVec`.
  - Schützenberger minimization and uniqueness (Section 4, lines 448–458): `IsReducedRep`,
    `exists_reduced_equivalent_with_rank`, `exists_reduced_equivalent`, `reduced_unique_iso`.
  - Proof of Theorem 4.4 (`\label{theoremHolland}`, lines 618–633):
    `matrixWord_rank_le_of_equivalent_reduced`, `rank_le_one_iff_exists_outer`.
-/

@[expose] public section

namespace Papers.arxiv_2604_11212

open Matrix Finset Submodule

section LinearRepAPI

variable {A : Type*} {n : ℕ}

/-- `rep.evalVec (u ++ v)` equals `vecMul (rep.evalVec u) (rep.matrixWord v)`. -/
theorem evalVec_append_vecMul (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (u v : List A) :
    rep.evalVec (u ++ v) = Matrix.vecMul (rep.evalVec u) (rep.matrixWord v) := by
  simp [TauCeti.LinearRepresentation.evalVec_eq_vecMul_matrixWord, Matrix.vecMul_vecMul]

/-- Right column-vector action `φ(w) γ ∈ ℝⁿ` of a linear representation. -/
def colVec (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (w : List A) : Fin n → ℝ :=
  Matrix.mulVec (rep.matrixWord w) rep.final

/-- Definitional expansion of `colVec`. -/
theorem colVec_def (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (w : List A) :
    colVec rep w = Matrix.mulVec (rep.matrixWord w) rep.final := rfl

/-- Evaluation of `colVec` on `[]` returns `rep.final`. -/
@[simp]
theorem colVec_nil (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) :
    colVec rep [] = rep.final := by
  simp [colVec]

/-- `colVec` satisfies `colVec rep (u ++ v) = mulVec (rep.matrixWord u) (colVec rep v)`. -/
theorem colVec_append (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (u v : List A) :
    colVec rep (u ++ v) = Matrix.mulVec (rep.matrixWord u) (colVec rep v) := by
  simp [colVec, Matrix.mulVec_mulVec]

/-- `colVec` satisfies `colVec rep (a :: w) = mulVec (rep.transition a) (colVec rep w)`. -/
theorem colVec_cons (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (a : A) (w : List A) :
    colVec rep (a :: w) = Matrix.mulVec (rep.transition a) (colVec rep w) := by
  simp [colVec, Matrix.mulVec_mulVec]

/-- `rep.eval w` equals `dotProduct rep.init (colVec rep w)`. -/
theorem eval_eq_dotProduct_colVec (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (w : List A) :
    rep.eval w = dotProduct rep.init (colVec rep w) := by
  rw [rep.eval_eq_dotProduct_matrixWord, colVec, Matrix.dotProduct_mulVec]

/-- Factorization `rep.eval (u ++ v) = dotProduct (rep.evalVec u) (colVec rep v)`. -/
theorem eval_append_colVec (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (u v : List A) :
    rep.eval (u ++ v) = dotProduct (rep.evalVec u) (colVec rep v) := by
  rw [rep.eval_eq_dotProduct_matrixWord, colVec, rep.evalVec_eq_vecMul_matrixWord,
    TauCeti.LinearRepresentation.matrixWord_append, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]

/-- Explicit double-sum expansion `∑ i, ∑ j, λ_i * φ(w)_{i,j} * γ_j`. -/
theorem eval_eq_sum (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (w : List A) :
    rep.eval w =
      ∑ i : Fin n, ∑ j : Fin n, rep.init i * rep.matrixWord w i j * rep.final j := by
  simp only [eval_eq_dotProduct_colVec, colVec, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc]

/-- A linear representation is **non-negative** if `init`, `final`, and all `transition a` have
non-negative entries. -/
def IsNonnegRep (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) : Prop :=
  (∀ i, 0 ≤ rep.init i) ∧ (∀ a i j, 0 ≤ rep.transition a i j) ∧ (∀ j, 0 ≤ rep.final j)

/-- Definitional expansion of `IsNonnegRep`. -/
theorem isNonnegRep_iff (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) :
    IsNonnegRep rep ↔
      (∀ i, 0 ≤ rep.init i) ∧ (∀ a i j, 0 ≤ rep.transition a i j) ∧ (∀ j, 0 ≤ rep.final j) :=
  Iff.rfl

/-- Non-negativity of `transition a` extends to `rep.matrixWord w` for all words `w`. -/
theorem IsNonnegRep.matrixWord_nonneg {rep : TauCeti.LinearRepresentation A (Fin n) ℝ}
    (h : IsNonnegRep rep) (w : List A) (i j : Fin n) : 0 ≤ rep.matrixWord w i j := by
  induction w generalizing i j with
  | nil =>
    by_cases hij : i = j <;> simp [hij]
  | cons a w ih =>
    simp only [TauCeti.LinearRepresentation.matrixWord_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (h.2.1 a i k) (ih k j)

/-- A non-negative linear representation defines a non-negative word function. -/
theorem IsNonnegRep.eval_nonneg {rep : TauCeti.LinearRepresentation A (Fin n) ℝ}
    (h : IsNonnegRep rep) (w : List A) : 0 ≤ rep.eval w := by
  rw [eval_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (h.1 i) (h.matrixWord_nonneg w i j)) (h.2.2 j)

/-- Two linear representations are **equivalent** if they define the same word function. -/
def EquivalentRep {n₁ n₂ : ℕ} (rep₁ : TauCeti.LinearRepresentation A (Fin n₁) ℝ)
    (rep₂ : TauCeti.LinearRepresentation A (Fin n₂) ℝ) : Prop :=
  rep₁.eval = rep₂.eval

/-- Symmetry of `EquivalentRep`. -/
theorem EquivalentRep.symm {n₁ n₂ : ℕ} {rep₁ : TauCeti.LinearRepresentation A (Fin n₁) ℝ}
    {rep₂ : TauCeti.LinearRepresentation A (Fin n₂) ℝ} (h : EquivalentRep rep₁ rep₂) :
    EquivalentRep rep₂ rep₁ :=
  Eq.symm h

/-- Transitivity of `EquivalentRep`. -/
theorem EquivalentRep.trans {n₁ n₂ n₃ : ℕ}
    {rep₁ : TauCeti.LinearRepresentation A (Fin n₁) ℝ}
    {rep₂ : TauCeti.LinearRepresentation A (Fin n₂) ℝ}
    {rep₃ : TauCeti.LinearRepresentation A (Fin n₃) ℝ}
    (h₁₂ : EquivalentRep rep₁ rep₂) (h₂₃ : EquivalentRep rep₂ rep₃) :
    EquivalentRep rep₁ rep₃ :=
  Eq.trans h₁₂ h₂₃

/-- A linear representation `rep` of dimension `n` is **reduced** (minimal) if both the row
vectors `λ φ(w)` and the column vectors `φ(w) γ` span `ℝⁿ`. -/
def IsReducedRep (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) : Prop :=
  Submodule.span ℝ (Set.range rep.evalVec) = ⊤ ∧
  Submodule.span ℝ (Set.range (colVec rep)) = ⊤

/-- Conjugating a linear representation by an invertible matrix
`P : GeneralLinearGroup (Fin n) ℝ`. -/
noncomputable def conjGLRep (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) : TauCeti.LinearRepresentation A (Fin n) ℝ where
  init := Matrix.vecMul rep.init P.val
  transition a := P⁻¹.val * rep.transition a * P.val
  final := Matrix.mulVec P⁻¹.val rep.final

/-- Conjugation by `P ∈ GL_n(ℝ)` conjugates `matrixWord` by `P`. -/
theorem conjGLRep_matrixWord (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) (w : List A) :
    (conjGLRep rep P).matrixWord w = P⁻¹.val * rep.matrixWord w * P.val := by
  induction w with
  | nil =>
    simp only [TauCeti.LinearRepresentation.matrixWord_nil, Matrix.mul_one]
    exact P.inv_mul.symm
  | cons a w ih =>
    rw [TauCeti.LinearRepresentation.matrixWord_cons, ih,
      TauCeti.LinearRepresentation.matrixWord_cons]
    change (P⁻¹.val * rep.transition a * P.val) * (P⁻¹.val * rep.matrixWord w * P.val) =
      P⁻¹.val * (rep.transition a * rep.matrixWord w) * P.val
    calc (P⁻¹.val * rep.transition a * P.val) * (P⁻¹.val * rep.matrixWord w * P.val)
      _ = P⁻¹.val * rep.transition a * (P.val * P⁻¹.val) * rep.matrixWord w * P.val := by
        simp only [Matrix.mul_assoc]
      _ = P⁻¹.val * (rep.transition a * rep.matrixWord w) * P.val := by
        rw [P.mul_inv, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- Conjugation by `P ∈ GL_n(ℝ)` preserves the matrix rank of `rep.matrixWord w`. -/
theorem conjGLRep_matrixWord_rank (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) (w : List A) :
    ((conjGLRep rep P).matrixWord w).rank = (rep.matrixWord w).rank := by
  rw [conjGLRep_matrixWord]
  let eL : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toLinearMap := P⁻¹.val.mulVecLin
      invFun := P.val.mulVecLin
      left_inv := fun x ↦ by
        change Matrix.mulVec P.val (Matrix.mulVec P⁻¹.val x) = x
        rw [Matrix.mulVec_mulVec, P.mul_inv, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        change Matrix.mulVec P⁻¹.val (Matrix.mulVec P.val x) = x
        rw [Matrix.mulVec_mulVec, P.inv_mul, Matrix.one_mulVec] }
  let eR : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toLinearMap := P.val.mulVecLin
      invFun := P⁻¹.val.mulVecLin
      left_inv := fun x ↦ by
        change Matrix.mulVec P⁻¹.val (Matrix.mulVec P.val x) = x
        rw [Matrix.mulVec_mulVec, P.inv_mul, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        change Matrix.mulVec P.val (Matrix.mulVec P⁻¹.val x) = x
        rw [Matrix.mulVec_mulVec, P.mul_inv, Matrix.one_mulVec] }
  have hcomp : (P⁻¹.val * rep.matrixWord w * P.val).mulVecLin =
      eL.toLinearMap.comp ((rep.matrixWord w).mulVecLin.comp eR.toLinearMap) := by
    ext x i
    simp [eL, eR, Matrix.mulVecLin_mul, Matrix.mul_assoc]
  rw [Matrix.rank, hcomp, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]
  rfl

/-- Conjugating a linear representation by `P ∈ GL_n(ℝ)` yields an equivalent representation. -/
theorem conjGLRep_equivalent (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (P : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    EquivalentRep (conjGLRep rep P) rep := by
  ext w
  rw [eval_eq_dotProduct_colVec, eval_eq_dotProduct_colVec, colVec, colVec, conjGLRep_matrixWord]
  change dotProduct (Matrix.vecMul rep.init P.val)
      (Matrix.mulVec (P⁻¹.val * rep.matrixWord w * P.val) (Matrix.mulVec P⁻¹.val rep.final)) =
    dotProduct rep.init (Matrix.mulVec (rep.matrixWord w) rep.final)
  calc dotProduct (Matrix.vecMul rep.init P.val)
          (Matrix.mulVec (P⁻¹.val * rep.matrixWord w * P.val) (Matrix.mulVec P⁻¹.val rep.final))
    _ = dotProduct rep.init
          (Matrix.mulVec P.val (Matrix.mulVec (P⁻¹.val * rep.matrixWord w * P.val)
            (Matrix.mulVec P⁻¹.val rep.final))) :=
      (Matrix.dotProduct_mulVec _ _ _).symm
    _ = dotProduct rep.init (Matrix.mulVec (rep.matrixWord w) rep.final) := by
      congr 1
      have h1 : P.val * (P⁻¹.val * rep.matrixWord w * P.val) * P⁻¹.val = rep.matrixWord w := by
        calc P.val * (P⁻¹.val * rep.matrixWord w * P.val) * P⁻¹.val
          _ = (P.val * P⁻¹.val) * rep.matrixWord w * (P.val * P⁻¹.val) := by
            simp only [Matrix.mul_assoc]
          _ = rep.matrixWord w := by
            rw [P.mul_inv, Matrix.one_mul, Matrix.mul_one]
      have h2 : Matrix.mulVec P.val (Matrix.mulVec (P⁻¹.val * rep.matrixWord w * P.val)
          (Matrix.mulVec P⁻¹.val rep.final)) =
          Matrix.mulVec (P.val * (P⁻¹.val * rep.matrixWord w * P.val) * P⁻¹.val) rep.final := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h2, h1]

end LinearRepAPI

section SchutzenbergerMinimization

variable {A : Type*}

/-- Every vector `x : Fin n → ℝ` orthogonal to all `colVec rep w` vanishes when `IsReducedRep rep`.
-/
private lemma eq_zero_of_dotProduct_colVec_eq_zero {n : ℕ}
    {rep : TauCeti.LinearRepresentation A (Fin n) ℝ}
    (hred : IsReducedRep rep) {x : Fin n → ℝ}
    (hx : ∀ w : List A, dotProduct x (colVec rep w) = 0) :
    x = 0 := by
  have hall : ∀ y ∈ Submodule.span ℝ (Set.range (colVec rep)), dotProduct x y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨w, rfl⟩
      exact hx w
    | zero => simp
    | add u v _ _ ihu ihv => simp [dotProduct_add, ihu, ihv]
    | smul c u _ ihu => simp [dotProduct_smul, ihu]
  rw [hred.2] at hall
  ext i
  have hi := hall (Pi.single i 1) Submodule.mem_top
  simpa using hi

/-- **Schützenberger minimization with rank bound**: any `n`-dimensional linear representation
`rep` admits a reduced equivalent representation `rep'` of dimension `n' ≤ n` such that
`rank(rep'.matrixWord w) ≤ rank(rep.matrixWord w)` for every word `w`. -/
theorem exists_reduced_equivalent_with_rank {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) :
    ∃ (n' : ℕ) (_ : n' ≤ n) (rep' : TauCeti.LinearRepresentation A (Fin n') ℝ),
      IsReducedRep rep' ∧ EquivalentRep rep' rep ∧
        ∀ w : List A, (rep'.matrixWord w).rank ≤ (rep.matrixWord w).rank := by
  classical
  let R : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range rep.evalVec)
  have hR_inv : ∀ (a : A) {x : Fin n → ℝ}, x ∈ R → Matrix.vecMul x (rep.transition a) ∈ R := by
    intro a x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨w, rfl⟩
      have heq : Matrix.vecMul (rep.evalVec w) (rep.transition a) = rep.evalVec (w ++ [a]) := by
        rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton]
      rw [heq]
      exact Submodule.subset_span ⟨w ++ [a], rfl⟩
    | zero => simp
    | add u v _ _ ihu ihv =>
      rw [Matrix.add_vecMul]
      exact R.add_mem ihu ihv
    | smul c u _ ihu =>
      rw [Matrix.smul_vecMul]
      exact R.smul_mem c ihu
  let N : Submodule ℝ R :=
    { carrier := {x : R | ∀ w : List A, dotProduct x.1 (colVec rep w) = 0}
      add_mem' := fun hx hy w ↦ by simp [add_dotProduct, hx w, hy w]
      zero_mem' := fun w ↦ by simp
      smul_mem' := fun c _ hx w ↦ by simp [smul_dotProduct, hx w] }
  have hN_inv :
      ∀ (a : A) {x : R}, x ∈ N →
        (⟨Matrix.vecMul x.1 (rep.transition a), hR_inv a x.2⟩ : R) ∈ N := by
    intro a x hx w
    have hdot : dotProduct (Matrix.vecMul x.1 (rep.transition a)) (colVec rep w) =
        dotProduct x.1 (colVec rep (a :: w)) := by
      simp only [colVec, TauCeti.LinearRepresentation.matrixWord_cons, Matrix.dotProduct_mulVec]
      rw [← Matrix.vecMul_vecMul]
    rw [hdot]
    exact hx (a :: w)
  let Q := R ⧸ N
  let bQ : Module.Basis (Fin (Module.finrank ℝ Q)) ℝ Q := Module.finBasis ℝ Q
  let n' := Module.finrank ℝ Q
  have hn'_le : n' ≤ n := by
    have hq_le : Module.finrank ℝ Q ≤ Module.finrank ℝ R := Submodule.finrank_quotient_le N
    have hr_le : Module.finrank ℝ R ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le R
    simp only [Module.finrank_fin_fun] at hr_le
    exact hq_le.trans hr_le
  let stepR (a : A) : R →ₗ[ℝ] R :=
    { toFun := fun x ↦ ⟨Matrix.vecMul x.1 (rep.transition a), hR_inv a x.2⟩
      map_add' := fun x y ↦ Subtype.ext (by
        ext j
        simp [Matrix.vecMul, add_dotProduct])
      map_smul' := fun c x ↦ Subtype.ext (by
        ext j
        simp [Matrix.vecMul, smul_dotProduct]) }
  let stepQ (a : A) : Q →ₗ[ℝ] Q :=
    Submodule.mapQ N N (stepR a) fun x hx ↦ hN_inv a hx
  have hgam_wd : ∀ (q : Q) (x y : R),
      Submodule.Quotient.mk x = q → Submodule.Quotient.mk y = q →
      dotProduct x.1 rep.final = dotProduct y.1 rep.final := by
    intro q x y hx hy
    have hsub : x - y ∈ N := (Submodule.Quotient.eq N).mp (hx.trans hy.symm)
    have h0 := hsub []
    simp only [colVec_nil, Submodule.coe_sub, sub_dotProduct, sub_eq_zero] at h0
    exact h0
  have lam_mem : rep.init ∈ R := by
    rw [← rep.evalVec_nil]
    exact Submodule.subset_span ⟨[], rfl⟩
  let repLift (j : Fin n') : R :=
    Classical.choose (Submodule.Quotient.mk_surjective N (bQ j))
  have hrepLift : ∀ j : Fin n', Submodule.mkQ N (repLift j) = bQ j :=
    fun j ↦ Classical.choose_spec (Submodule.Quotient.mk_surjective N (bQ j))
  let rep' : TauCeti.LinearRepresentation A (Fin n') ℝ :=
    { init := bQ.equivFun (Submodule.mkQ N ⟨rep.init, lam_mem⟩)
      transition := fun a ↦ Matrix.of fun i j ↦ bQ.equivFun (stepQ a (bQ i)) j
      final := fun j ↦ dotProduct (repLift j).1 rep.final }
  have hrep'_row_step : ∀ (a : A) (q : Q),
      Matrix.vecMul (bQ.equivFun q) (rep'.transition a) = bQ.equivFun (stepQ a q) := by
    intro a q
    ext i
    have hq_sum : q = ∑ j : Fin n', bQ.equivFun q j • bQ j := (bQ.sum_equivFun q).symm
    conv_rhs => rw [hq_sum, map_sum, map_sum, Finset.sum_apply]
    simp only [Matrix.vecMul, dotProduct, rep', Matrix.of_apply, bQ.equivFun_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    rfl
  have hrep'_row_word : ∀ (w : List A) (x : R),
      ∃ (hxw : Matrix.vecMul x.1 (rep.matrixWord w) ∈ R),
        Matrix.vecMul (bQ.equivFun (Submodule.mkQ N x)) (rep'.matrixWord w) =
          bQ.equivFun (Submodule.mkQ N ⟨Matrix.vecMul x.1 (rep.matrixWord w), hxw⟩) := by
    intro w
    induction w with
    | nil =>
      intro x
      refine ⟨by simp [x.2], ?_⟩
      simp
    | cons a w ih =>
      intro x
      obtain ⟨hxw, ih_eq⟩ := ih ⟨Matrix.vecMul x.1 (rep.transition a), hR_inv a x.2⟩
      have hvec : Matrix.vecMul x.1 (rep.matrixWord (a :: w)) =
          Matrix.vecMul (Matrix.vecMul x.1 (rep.transition a)) (rep.matrixWord w) := by
        simp [TauCeti.LinearRepresentation.matrixWord_cons, Matrix.vecMul_vecMul]
      refine ⟨hvec ▸ hxw, ?_⟩
      rw [TauCeti.LinearRepresentation.matrixWord_cons, ← Matrix.vecMul_vecMul,
        hrep'_row_step a (Submodule.mkQ N x)]
      have hmk : stepQ a (Submodule.mkQ N x) =
          Submodule.mkQ N ⟨Matrix.vecMul x.1 (rep.transition a), hR_inv a x.2⟩ := rfl
      rw [hmk, ih_eq]
      congr 2
      exact Subtype.ext hvec.symm
  have hrep'_evalVec : ∀ w : List A,
      ∃ (hw : rep.evalVec w ∈ R),
        rep'.evalVec w = bQ.equivFun (Submodule.mkQ N ⟨rep.evalVec w, hw⟩) := by
    intro w
    rw [rep'.evalVec_eq_vecMul_matrixWord, rep.evalVec_eq_vecMul_matrixWord]
    exact hrep'_row_word w ⟨rep.init, lam_mem⟩
  have hgam_dot : ∀ x : R, dotProduct (bQ.equivFun (Submodule.mkQ N x)) rep'.final =
      dotProduct x.1 rep.final := by
    intro x
    have hq_sum : (Submodule.mkQ N x : Q) =
        ∑ j : Fin n', bQ.equivFun (Submodule.mkQ N x) j • bQ j := (bQ.sum_equivFun _).symm
    have hmk_sum : Submodule.mkQ N
        (∑ j : Fin n', bQ.equivFun (Submodule.mkQ N x) j • repLift j) =
        (Submodule.mkQ N x : Q) := by
      rw [map_sum]
      simp only [map_smul, hrepLift]
      exact hq_sum.symm
    have hdot_eq := hgam_wd _ _ _ hmk_sum rfl
    simp only [Submodule.coe_sum, Submodule.coe_smul, sum_dotProduct, smul_dotProduct,
      smul_eq_mul] at hdot_eq
    exact hdot_eq
  have hequiv : EquivalentRep rep' rep := by
    ext w
    rw [rep'.eval_eq_dotProduct_matrixWord, ← rep'.evalVec_eq_vecMul_matrixWord,
      rep.eval_eq_dotProduct_matrixWord, ← rep.evalVec_eq_vecMul_matrixWord]
    obtain ⟨hw, hrow⟩ := hrep'_evalVec w
    rw [hrow, hgam_dot]
  have hred : IsReducedRep rep' := by
    refine ⟨?_, ?_⟩
    · rw [eq_top_iff]
      intro c _
      let q : Q := bQ.equivFun.symm c
      obtain ⟨x, hx_eq⟩ := Submodule.Quotient.mk_surjective N q
      have hc_eq : c = bQ.equivFun (Submodule.mkQ N x) := by
        have hq : Submodule.mkQ N x = q := hx_eq
        rw [hq]
        exact (bQ.equivFun.apply_symm_apply c).symm
      rw [hc_eq]
      have hspan : ∀ (z : Fin n' → ℝ),
          (∃ (x0 : Fin n → ℝ) (hx0 : x0 ∈ R),
            z = bQ.equivFun (Submodule.mkQ N ⟨x0, hx0⟩)) →
          z ∈ Submodule.span ℝ (Set.range rep'.evalVec) := by
        rintro z ⟨x0, hx0, rfl⟩
        induction hx0 using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨w, rfl⟩
          obtain ⟨hw, hrow⟩ := hrep'_evalVec w
          rw [← hrow]
          exact Submodule.subset_span ⟨w, rfl⟩
        | zero =>
          change bQ.equivFun (Submodule.mkQ N (0 : R)) ∈ _
          rw [map_zero, map_zero]
          exact Submodule.zero_mem _
        | add u v hu hv ihu ihv =>
          have hsub_eq : (⟨u + v, R.add_mem hu hv⟩ : R) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
          rw [hsub_eq, map_add, map_add]
          exact Submodule.add_mem _ ihu ihv
        | smul r u hu ihu =>
          have hsub_eq : (⟨r • u, R.smul_mem r hu⟩ : R) = r • ⟨u, hu⟩ := rfl
          rw [hsub_eq, map_smul, map_smul]
          exact Submodule.smul_mem _ r ihu
      exact hspan _ ⟨x.1, x.2, rfl⟩
    · by_contra hne_top
      let S_col := Submodule.span ℝ (Set.range (colVec rep'))
      have hlt_top : S_col < ⊤ := lt_top_iff_ne_top.mpr hne_top
      have hfin_lt : Module.finrank ℝ S_col < n' := by
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt_top
        simpa [Module.finrank_fin_fun] using h1
      let bS := Module.finBasis ℝ S_col
      let L : (Fin n' → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ S_col) → ℝ) :=
        { toFun := fun v k ↦ dotProduct (bS k).1 v
          map_add' := fun u v ↦ funext fun k ↦ dotProduct_add _ u v
          map_smul' := fun r v ↦ funext fun k ↦ dotProduct_smul r _ v }
      have hker_ne : LinearMap.ker L ≠ ⊥ := by
        intro hker_bot
        have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hker_bot
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        simp only [Module.finrank_fin_fun] at hle
        omega
      obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hd_orth_S : ∀ z ∈ S_col, dotProduct z d = 0 := by
        intro z hz
        let zs : S_col := ⟨z, hz⟩
        have hz_sum : zs = ∑ k, bS.equivFun zs k • bS k := (bS.sum_equivFun zs).symm
        have hz_val : z = ∑ k, bS.equivFun zs k • (bS k).1 := by
          have hval : (zs : Fin n' → ℝ) =
              ((∑ k, bS.equivFun zs k • bS k : S_col) : Fin n' → ℝ) :=
            congrArg Subtype.val hz_sum
          simpa only [zs, Submodule.coe_sum, Submodule.coe_smul] using hval
        rw [hz_val, sum_dotProduct]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk0 : dotProduct (bS k).1 d = 0 := congrFun hd_mem k
        simp [smul_dotProduct, hk0]
      have hd_orth : ∀ w : List A, dotProduct (colVec rep' w) d = 0 :=
        fun w ↦ hd_orth_S _ (Submodule.subset_span ⟨w, rfl⟩)
      let y : R := ∑ j : Fin n', d j • repLift j
      have hy_quot : Submodule.mkQ N y = ∑ j : Fin n', d j • bQ j := by
        dsimp only [y]
        rw [map_sum]
        simp only [map_smul, hrepLift]
      have hy_equivFun : bQ.equivFun (Submodule.mkQ N y) = d := by
        rw [hy_quot, map_sum]
        ext k
        simp [Finsupp.single_apply]
      have hy_in_N : y ∈ N := by
        intro w
        obtain ⟨hyw, hrow_y⟩ := hrep'_row_word w y
        rw [hy_equivFun] at hrow_y
        have hpair : dotProduct y.1 (colVec rep w) =
            dotProduct (colVec rep' w) d := by
          calc dotProduct y.1 (colVec rep w)
            _ = dotProduct (Matrix.vecMul y.1 (rep.matrixWord w)) rep.final := by
              simp [colVec, Matrix.dotProduct_mulVec]
            _ = dotProduct (bQ.equivFun (Submodule.mkQ N
                  ⟨Matrix.vecMul y.1 (rep.matrixWord w), hyw⟩)) rep'.final :=
              (hgam_dot ⟨Matrix.vecMul y.1 (rep.matrixWord w), hyw⟩).symm
            _ = dotProduct (Matrix.vecMul d (rep'.matrixWord w)) rep'.final := by
              rw [hrow_y]
            _ = dotProduct d (colVec rep' w) := by
              simp [colVec, Matrix.dotProduct_mulVec]
            _ = dotProduct (colVec rep' w) d := dotProduct_comm d _
        rw [hpair]
        exact hd_orth w
      have hy_mk0 : Submodule.mkQ N y = 0 :=
        (Submodule.Quotient.mk_eq_zero N).mpr hy_in_N
      apply hd_ne
      rw [← hy_equivFun, hy_mk0, map_zero]
  have hrank_le : ∀ w : List A, (rep'.matrixWord w).rank ≤ (rep.matrixWord w).rank := by
    intro w
    let Tw : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (rep.matrixWord w)ᵀ.mulVecLin
    let Tw' : (Fin n' → ℝ) →ₗ[ℝ] (Fin n' → ℝ) := (rep'.matrixWord w)ᵀ.mulVecLin
    have hTw_rk : Module.finrank ℝ (LinearMap.range Tw) = (rep.matrixWord w).rank := by
      rw [← Matrix.rank, Matrix.rank_transpose]
    have hTw'_rk : Module.finrank ℝ (LinearMap.range Tw') = (rep'.matrixWord w).rank := by
      rw [← Matrix.rank, Matrix.rank_transpose]
    have hTw_mem : ∀ x : R, Tw x.1 ∈ R := by
      intro x
      obtain ⟨hxw, _⟩ := hrep'_row_word w x
      simpa [Tw, Matrix.mulVec_transpose] using hxw
    let TwR : R →ₗ[ℝ] R :=
      { toFun := fun x ↦ ⟨Tw x.1, hTw_mem x⟩
        map_add' := fun x y ↦ Subtype.ext (map_add Tw x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul Tw c x.1) }
    let qMap : R →ₗ[ℝ] (Fin n' → ℝ) := bQ.equivFun.toLinearMap.comp (Submodule.mkQ N)
    have hcomm : ∀ x : R, Tw' (qMap x) = qMap (TwR x) := by
      intro x
      obtain ⟨hxw, heq⟩ := hrep'_row_word w x
      have h1 : Tw' (qMap x) =
          Matrix.vecMul (bQ.equivFun (Submodule.mkQ N x)) (rep'.matrixWord w) :=
        Matrix.mulVec_transpose (rep'.matrixWord w) (qMap x)
      have hsub : (TwR x : R) = ⟨Matrix.vecMul x.1 (rep.matrixWord w), hxw⟩ :=
        Subtype.ext (by ext j; simp [TwR, Tw])
      rw [h1, heq, hsub]
      rfl
    have hsurj : Function.Surjective qMap :=
      bQ.equivFun.surjective.comp (Submodule.mkQ_surjective N)
    have hrange_eq : LinearMap.range Tw' = (LinearMap.range TwR).map qMap := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        obtain ⟨x, rfl⟩ := hsurj v
        exact ⟨TwR x, ⟨x, rfl⟩, (hcomm x).symm⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨qMap x, hcomm x⟩
    have hmap_sub : (LinearMap.range TwR).map R.subtype ≤ LinearMap.range Tw := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.1, rfl⟩
    have hrk1 :
        Module.finrank ℝ (LinearMap.range Tw') ≤ Module.finrank ℝ (LinearMap.range TwR) := by
      rw [hrange_eq]
      exact Submodule.finrank_map_le qMap (LinearMap.range TwR)
    have hrk2 :
        Module.finrank ℝ (LinearMap.range TwR) ≤ Module.finrank ℝ (LinearMap.range Tw) := by
      rw [← Submodule.finrank_map_subtype_eq R (LinearMap.range TwR)]
      exact Submodule.finrank_mono hmap_sub
    rw [← hTw'_rk, ← hTw_rk]
    exact hrk1.trans hrk2
  exact ⟨n', hn'_le, rep', hred, hequiv, hrank_le⟩

/-- Every `n`-dimensional linear representation admits an equivalent reduced linear
representation of dimension `n' ≤ n`. -/
theorem exists_reduced_equivalent {n : ℕ} (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) :
    ∃ (n' : ℕ) (_ : n' ≤ n) (rep' : TauCeti.LinearRepresentation A (Fin n') ℝ),
      IsReducedRep rep' ∧ EquivalentRep rep' rep := by
  obtain ⟨n', hn', rep', hred, hequiv, _⟩ := exists_reduced_equivalent_with_rank rep
  exact ⟨n', hn', rep', hred, hequiv⟩

/-- Auxiliary construction of a linear map sending `rep₁.evalVec w` to `rep₂.evalVec w`
whenever `rep₁` is reduced. -/
private noncomputable def rowIntertwiner {n₁ n₂ : ℕ}
    {rep₁ : TauCeti.LinearRepresentation A (Fin n₁) ℝ}
    {rep₂ : TauCeti.LinearRepresentation A (Fin n₂) ℝ}
    (hred₁ : IsReducedRep rep₁) : (Fin n₁ → ℝ) →ₗ[ℝ] (Fin n₂ → ℝ) := by
  classical
  let b₁ : Module.Basis (Fin n₁) ℝ (Fin n₁ → ℝ) := Pi.basisFun ℝ (Fin n₁)
  have hmem : ∀ i : Fin n₁, ∃ c : List A →₀ ℝ,
      Finsupp.linearCombination ℝ rep₁.evalVec c = b₁ i := by
    intro i
    have hi : b₁ i ∈ Submodule.span ℝ (Set.range rep₁.evalVec) := by
      rw [hred₁.1]
      exact Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.mp hi
  choose c hc using hmem
  exact b₁.constr ℝ fun i ↦ Finsupp.linearCombination ℝ rep₂.evalVec (c i)

private lemma rowIntertwiner_evalVec {n₁ n₂ : ℕ}
    {rep₁ : TauCeti.LinearRepresentation A (Fin n₁) ℝ}
    {rep₂ : TauCeti.LinearRepresentation A (Fin n₂) ℝ}
    (hred₁ : IsReducedRep rep₁) (hred₂ : IsReducedRep rep₂)
    (hequiv : EquivalentRep rep₁ rep₂) (u : List A) :
    rowIntertwiner (rep₂ := rep₂) hred₁ (rep₁.evalVec u) = rep₂.evalVec u := by
  classical
  let b₁ : Module.Basis (Fin n₁) ℝ (Fin n₁ → ℝ) := Pi.basisFun ℝ (Fin n₁)
  have hmem : ∀ i : Fin n₁, ∃ c : List A →₀ ℝ,
      Finsupp.linearCombination ℝ rep₁.evalVec c = b₁ i := by
    intro i
    have hi : b₁ i ∈ Submodule.span ℝ (Set.range rep₁.evalVec) := by
      rw [hred₁.1]
      exact Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.mp hi
  let c : Fin n₁ → List A →₀ ℝ := fun i ↦ Classical.choose (hmem i)
  have hc : ∀ i : Fin n₁, Finsupp.linearCombination ℝ rep₁.evalVec (c i) = b₁ i :=
    fun i ↦ Classical.choose_spec (hmem i)
  have hPhi : rowIntertwiner (rep₂ := rep₂) hred₁ =
      b₁.constr ℝ fun i ↦ Finsupp.linearCombination ℝ rep₂.evalVec (c i) := rfl
  have hdot_pair : ∀ (x : List A →₀ ℝ) (v : List A),
      dotProduct (Finsupp.linearCombination ℝ rep₂.evalVec x) (colVec rep₂ v) =
        dotProduct (Finsupp.linearCombination ℝ rep₁.evalVec x) (colVec rep₁ v) := by
    intro x v
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_dotProduct, smul_dotProduct,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [← eval_append_colVec rep₂, ← eval_append_colVec rep₁, hequiv]
  suffices hdiff :
      rowIntertwiner (rep₂ := rep₂) hred₁ (rep₁.evalVec u) - rep₂.evalVec u = 0 from
    sub_eq_zero.mp hdiff
  apply eq_zero_of_dotProduct_colVec_eq_zero hred₂
  intro v
  rw [sub_dotProduct, sub_eq_zero]
  have hu_sum : rep₁.evalVec u = ∑ i : Fin n₁, rep₁.evalVec u i • b₁ i := by
    ext j
    simp [b₁, Pi.basisFun_apply, Pi.single_apply]
  rw [hPhi]
  conv_lhs => rw [hu_sum, map_sum]
  simp only [map_smul, Module.Basis.constr_basis, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hterm : ∀ i : Fin n₁,
      rep₁.evalVec u i *
        dotProduct (Finsupp.linearCombination ℝ rep₂.evalVec (c i)) (colVec rep₂ v) =
      rep₁.evalVec u i * dotProduct (b₁ i) (colVec rep₁ v) := by
    intro i
    rw [hdot_pair (c i) v, hc i]
  simp_rw [hterm]
  have hrhs : dotProduct (rep₂.evalVec u) (colVec rep₂ v) =
      dotProduct (rep₁.evalVec u) (colVec rep₁ v) := by
    rw [← eval_append_colVec rep₂, ← eval_append_colVec rep₁, hequiv]
  rw [hrhs]
  conv_rhs => rw [hu_sum]
  simp [sum_dotProduct, smul_dotProduct, smul_eq_mul]

/-- **Uniqueness of minimal linear representations**: any two reduced equivalent linear
representations have the same dimension `n₁ = n₂` and are conjugate via an invertible matrix
`P ∈ GL_n(ℝ)`. -/
theorem reduced_unique_iso {n₁ n₂ : ℕ}
    {rep₁ : TauCeti.LinearRepresentation A (Fin n₁) ℝ}
    {rep₂ : TauCeti.LinearRepresentation A (Fin n₂) ℝ}
    (hred₁ : IsReducedRep rep₁) (hred₂ : IsReducedRep rep₂) (hequiv : EquivalentRep rep₁ rep₂) :
    ∃ (hn : n₁ = n₂) (P : Matrix.GeneralLinearGroup (Fin n₁) ℝ),
      rep₂ = hn ▸ (conjGLRep rep₁ P) := by
  let Φ := rowIntertwiner (rep₂ := rep₂) hred₁
  let Ψ := rowIntertwiner (rep₂ := rep₁) hred₂
  have hΨΦ : Ψ.comp Φ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hx_mem : x ∈ Submodule.span ℝ (Set.range rep₁.evalVec) := by
      rw [hred₁.1]
      exact Submodule.mem_top
    induction hx_mem using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨u, rfl⟩
      simp [Φ, Ψ, rowIntertwiner_evalVec hred₁ hred₂ hequiv,
        rowIntertwiner_evalVec hred₂ hred₁ hequiv.symm]
    | zero => simp
    | add u v _ _ ihu ihv =>
      simp only [LinearMap.comp_apply, map_add, LinearMap.id_apply] at ihu ihv ⊢
      rw [ihu, ihv]
    | smul c u _ ihu =>
      simp only [LinearMap.comp_apply, map_smul, LinearMap.id_apply] at ihu ⊢
      rw [ihu]
  have hΦΨ : Φ.comp Ψ = LinearMap.id := by
    apply LinearMap.ext
    intro y
    have hy_mem : y ∈ Submodule.span ℝ (Set.range rep₂.evalVec) := by
      rw [hred₂.1]
      exact Submodule.mem_top
    induction hy_mem using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨u, rfl⟩
      simp [Φ, Ψ, rowIntertwiner_evalVec hred₁ hred₂ hequiv,
        rowIntertwiner_evalVec hred₂ hred₁ hequiv.symm]
    | zero => simp
    | add u v _ _ ihu ihv =>
      simp only [LinearMap.comp_apply, map_add, LinearMap.id_apply] at ihu ihv ⊢
      rw [ihu, ihv]
    | smul c u _ ihu =>
      simp only [LinearMap.comp_apply, map_smul, LinearMap.id_apply] at ihu ⊢
      rw [ihu]
  let e : (Fin n₁ → ℝ) ≃ₗ[ℝ] (Fin n₂ → ℝ) :=
    { toLinearMap := Φ
      invFun := Ψ
      left_inv := fun x ↦ LinearMap.congr_fun hΨΦ x
      right_inv := fun y ↦ LinearMap.congr_fun hΦΨ y }
  have hn : n₁ = n₂ := by
    have hfr := e.finrank_eq
    simpa [Module.finrank_fin_fun] using hfr
  subst hn
  let b : Module.Basis (Fin n₁) ℝ (Fin n₁ → ℝ) := Pi.basisFun ℝ (Fin n₁)
  let Pmat : Matrix (Fin n₁) (Fin n₁) ℝ := (LinearMap.toMatrix b b Φ)ᵀ
  let Qmat : Matrix (Fin n₁) (Fin n₁) ℝ := (LinearMap.toMatrix b b Ψ)ᵀ
  have hΦ_vecMul : ∀ x : Fin n₁ → ℝ, Φ x = Matrix.vecMul x Pmat := by
    intro x
    ext j
    have hmul := congrFun (LinearMap.toMatrix_mulVec_repr b b Φ x) j
    simpa [b, Pmat, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using hmul.symm
  have hΨ_vecMul : ∀ x : Fin n₁ → ℝ, Ψ x = Matrix.vecMul x Qmat := by
    intro x
    ext j
    have hmul := congrFun (LinearMap.toMatrix_mulVec_repr b b Ψ x) j
    simpa [b, Qmat, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using hmul.symm
  have hPQ : Pmat * Qmat = 1 := by
    ext i j
    have h1 := congrFun (LinearMap.congr_fun hΨΦ (Pi.single i 1)) j
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [hΦ_vecMul, hΨ_vecMul, Matrix.vecMul_vecMul] at h1
    simpa [Matrix.single_vecMul, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  have hQP : Qmat * Pmat = 1 := by
    ext i j
    have h1 := congrFun (LinearMap.congr_fun hΦΨ (Pi.single i 1)) j
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [hΨ_vecMul, hΦ_vecMul, Matrix.vecMul_vecMul] at h1
    simpa [Matrix.single_vecMul, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  let P : Matrix.GeneralLinearGroup (Fin n₁) ℝ :=
    { val := Pmat
      inv := Qmat
      val_inv := hPQ
      inv_val := hQP }
  have hP_inv : P⁻¹.val = Qmat := rfl
  refine ⟨rfl, P, ?_⟩
  ext a i j
  · have hlam : Φ rep₁.init = rep₂.init := by
      simpa [Φ, TauCeti.LinearRepresentation.evalVec_nil] using
        rowIntertwiner_evalVec hred₁ hred₂ hequiv []
    have hlam' := congrFun hlam a
    rw [hΦ_vecMul] at hlam'
    exact hlam'.symm
  · have hstep : ∀ x : Fin n₁ → ℝ, Matrix.vecMul x (rep₁.transition a * Pmat) =
        Matrix.vecMul x (Pmat * rep₂.transition a) := by
      intro x
      have hx_mem : x ∈ Submodule.span ℝ (Set.range rep₁.evalVec) := by
        rw [hred₁.1]
        exact Submodule.mem_top
      induction hx_mem using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨u, rfl⟩
        have h1 : Matrix.vecMul (rep₁.evalVec u) (rep₁.transition a) =
            rep₁.evalVec (u ++ [a]) := by
          rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton]
        have h2 : Matrix.vecMul (rep₂.evalVec u) (rep₂.transition a) =
            rep₂.evalVec (u ++ [a]) := by
          rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton]
        rw [← Matrix.vecMul_vecMul, h1, ← Matrix.vecMul_vecMul, ← hΦ_vecMul, ← hΦ_vecMul]
        change Φ (rep₁.evalVec (u ++ [a])) =
          Matrix.vecMul (Φ (rep₁.evalVec u)) (rep₂.transition a)
        rw [rowIntertwiner_evalVec hred₁ hred₂ hequiv (u ++ [a]),
          rowIntertwiner_evalVec hred₁ hred₂ hequiv u, h2]
      | zero => simp
      | add u v _ _ ihu ihv =>
        ext s
        have hu := congrFun ihu s
        have hv := congrFun ihv s
        simp only [Matrix.vecMul, add_dotProduct] at hu hv ⊢
        rw [hu, hv]
      | smul c u _ ihu =>
        ext s
        have hu := congrFun ihu s
        simp only [Matrix.vecMul, smul_dotProduct] at hu ⊢
        rw [hu]
    have hmat_eq : rep₁.transition a * Pmat = Pmat * rep₂.transition a := by
      ext r s
      have hrow := congrFun (hstep (Pi.single r 1)) s
      simpa [Matrix.single_vecMul] using hrow
    have hconj : Qmat * rep₁.transition a * Pmat = rep₂.transition a := by
      calc Qmat * rep₁.transition a * Pmat
        _ = Qmat * (rep₁.transition a * Pmat) := Matrix.mul_assoc _ _ _
        _ = Qmat * (Pmat * rep₂.transition a) := congrArg (fun M ↦ Qmat * M) hmat_eq
        _ = (Qmat * Pmat) * rep₂.transition a := (Matrix.mul_assoc _ _ _).symm
        _ = rep₂.transition a := by rw [hQP, Matrix.one_mul]
    have hconj' : (conjGLRep rep₁ P).transition a = rep₂.transition a := by
      change P⁻¹.val * rep₁.transition a * P.val = rep₂.transition a
      rw [hP_inv]
      exact hconj
    exact (congrFun (congrFun hconj' i) j).symm
  · have hgam_all : ∀ x : Fin n₁ → ℝ,
        x ∈ Submodule.span ℝ (Set.range rep₂.evalVec) →
        dotProduct x rep₂.final = dotProduct x (Matrix.mulVec Qmat rep₁.final) := by
      intro x hx_mem
      induction hx_mem using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨u, rfl⟩
        calc dotProduct (rep₂.evalVec u) rep₂.final
          _ = rep₂.eval u := rfl
          _ = rep₁.eval u := congrFun hequiv.symm u
          _ = dotProduct (rep₁.evalVec u) rep₁.final := rfl
          _ = dotProduct (Ψ (rep₂.evalVec u)) rep₁.final := by
            rw [rowIntertwiner_evalVec hred₂ hred₁ hequiv.symm u]
          _ = dotProduct (Matrix.vecMul (rep₂.evalVec u) Qmat) rep₁.final := by
            rw [hΨ_vecMul]
          _ = dotProduct (rep₂.evalVec u) (Matrix.mulVec Qmat rep₁.final) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
      | zero => simp
      | add u v _ _ ihu ihv => simp [add_dotProduct, ihu, ihv]
      | smul c u _ ihu => simp [smul_dotProduct, ihu]
    have hsing : Pi.single a 1 ∈ Submodule.span ℝ (Set.range rep₂.evalVec) := by
      rw [hred₂.1]
      exact Submodule.mem_top
    have hgam := hgam_all (Pi.single a 1) hsing
    have hgam' : rep₂.final a = (Matrix.mulVec P⁻¹.val rep₁.final) a := by
      rw [hP_inv]
      simpa [single_dotProduct] using hgam
    exact hgam'

/-- Passing from a linear representation `rep₁` to an equivalent reduced representation `rep₂`
never increases the matrix rank of `matrixWord`. -/
theorem matrixWord_rank_le_of_equivalent_reduced {n₁ n₂ : ℕ}
    {rep₁ : TauCeti.LinearRepresentation A (Fin n₁) ℝ}
    {rep₂ : TauCeti.LinearRepresentation A (Fin n₂) ℝ}
    (hequiv : EquivalentRep rep₁ rep₂) (hred₂ : IsReducedRep rep₂) (w : List A) :
    (rep₂.matrixWord w).rank ≤ (rep₁.matrixWord w).rank := by
  obtain ⟨n', _, rep', hred', hequiv', hrank'⟩ := exists_reduced_equivalent_with_rank rep₁
  obtain ⟨hn, P, rfl⟩ := reduced_unique_iso hred' hred₂ (hequiv'.trans hequiv)
  subst hn
  rw [conjGLRep_matrixWord_rank]
  exact hrank' w

/-- A real matrix `M` has rank at most `1` if and only if it factors as an outer product
`c ⊗ r` (`Matrix.vecMulVec c r`) of a column vector `c` and a row vector `r`. -/
theorem rank_le_one_iff_exists_outer {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.rank ≤ 1 ↔ ∃ (c : Fin m → ℝ) (r : Fin n → ℝ), M = Matrix.vecMulVec c r := by
  constructor
  · intro hrk
    by_cases h0 : M.rank = 0
    · refine ⟨0, 0, ?_⟩
      have hrange0 : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      ext i j
      have hcol : M.mulVecLin (Pi.single j 1) = 0 := by
        have hm : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℝ (Fin m → ℝ)) :=
          hrange0 ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1)
        exact (Submodule.mem_bot ℝ).mp hm
      have hi := congrFun hcol i
      simpa [Matrix.vecMulVec] using hi
    · have h1 : M.rank = 1 := le_antisymm hrk (Nat.pos_of_ne_zero h0)
      let b := Module.finBasis ℝ (LinearMap.range M.mulVecLin)
      have hb_card : Module.finrank ℝ (LinearMap.range M.mulVecLin) = 1 := by
        rw [← Matrix.rank]
        exact h1
      let idx : Fin (Module.finrank ℝ (LinearMap.range M.mulVecLin)) := ⟨0, by omega⟩
      have : Subsingleton (Fin (Module.finrank ℝ (LinearMap.range M.mulVecLin))) :=
        ⟨fun a b' ↦ Fin.ext (by omega)⟩
      let c : Fin m → ℝ := (b idx).1
      let v : Fin n → LinearMap.range M.mulVecLin :=
        fun j ↦ ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
      let r : Fin n → ℝ := fun j ↦ b.repr (v j) idx
      refine ⟨c, r, ?_⟩
      ext i j
      have hv_repr : v j = r j • b idx := by
        have hsum := (b.sum_repr (v j)).symm
        rw [Fintype.sum_eq_single idx (fun k hk ↦ absurd (Subsingleton.elim k idx) hk)] at hsum
        exact hsum
      have hi := congrFun (congrArg Subtype.val hv_repr) i
      have hvec : (v j).1 i = M i j := by
        simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hvec, hi]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, c, Matrix.vecMulVec,
        Matrix.of_apply, mul_comm]
  · rintro ⟨c, r, rfl⟩
    exact Matrix.rank_vecMulVec_le c r

end SchutzenbergerMinimization

end Papers.arxiv_2604_11212
