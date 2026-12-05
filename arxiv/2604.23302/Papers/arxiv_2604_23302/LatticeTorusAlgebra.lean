module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuofeng Huang, Chengjie Yu, "Weighted
   discrete tori and weighted trigonometric sums", arXiv:2604.23302v1,
   https://arxiv.org/abs/2604.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.LinearAlgebra.Matrix.IntegerLattice
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Lattice, Discrete Torus, Dual Torus, and Multi-Index Algebra

This module develops the multi-index combinatorics, discrete torus
$T_A = \mathbb{Z}^d / A\mathbb{Z}^d$ (built on `Matrix.intLatticeSubgroup` and
`Combinatorics.Grid.intL1Norm`), dual discrete torus
$T_A^* = (A^T)^{-1}\mathbb{Z}^d / \mathbb{Z}^d$, Fourier characters and their orthogonality
relations, and multivariate polynomial uniqueness on shifted natural-number grids, all
formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2604_23302.intAbsTuple`, `Papers.arxiv_2604_23302.tupleFactorial`,
  `Papers.arxiv_2604_23302.tuplePow`, and `Papers.arxiv_2604_23302.simplexTuple`:
  coordinatewise absolute value, multi-index factorial, multi-index monomial power, and
  rational-guarded simplex tuple sets $\mathscr{P}(q, d)$ together with `mem_simplexTuple_iff`
  and `mem_simplexTuple_half_sub_iff`.
- `Papers.arxiv_2604_23302.DiscreteTorus` and `Papers.arxiv_2604_23302.card_discreteTorus`:
  discrete torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$ of cardinality $|\det A|$ (reusing
  `Matrix.intLatticeSubgroup`).
- `Papers.arxiv_2604_23302.stdIntLattice`, `Papers.arxiv_2604_23302.dualLatticeSubgroup`,
  `Papers.arxiv_2604_23302.DualTorus`,
  `Papers.arxiv_2604_23302.discreteTorusTransposeEquivDualTorus`, and
  `Papers.arxiv_2604_23302.card_dualTorus`: the dual lattice $(A^T)^{-1}\mathbb{Z}^d$ and dual
  torus $T_A^* = (A^T)^{-1}\mathbb{Z}^d / \mathbb{Z}^d$ of cardinality $|\det A|$.
- `Papers.arxiv_2604_23302.cosTwoPi`, `Papers.arxiv_2604_23302.torusChar`,
  `Papers.arxiv_2604_23302.torusChar_add_step`, and
  `Papers.arxiv_2604_23302.sum_torusChar_eq_zero_of_ne`: cosine evaluation on $T_A^*$, Fourier
  characters on $T_A$, the discrete Laplacian eigenvalue identity, and character orthogonality.
- `Papers.arxiv_2604_23302.mvPolynomial_eq_of_eval_nat_add_one`: uniqueness of real
  multivariate polynomials agreeing on $(k_1 + 1, \dots, k_d + 1)$ for all $k \in \mathbb{N}^d$.

## Source correspondence

- `weighted-discrete-tori-2026-0425.tex` (`arXiv:2604.23302v1`),
  Section 1 and Section 3 (`\label{cor-q-TA}`, and the polynomial-extension step in the proof of
  `\label{thm-main}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Nat Real

namespace Papers.arxiv_2604_23302

/-! ### Multi-index and simplex combinatorics -/

/-- The coordinatewise absolute value tuple
$\mathrm{abs}(x) = (|x_1|, \dots, |x_d|) \in \mathbb{N}^d$ for $x \in \mathbb{Z}^d$. -/
def intAbsTuple {d : ℕ} (x : Fin d → ℤ) : Fin d → ℕ :=
  fun i ↦ (x i).natAbs

theorem intAbsTuple_def {d : ℕ} (x : Fin d → ℤ) :
    intAbsTuple x = fun i ↦ (x i).natAbs :=
  rfl

@[simp, grind =]
theorem intAbsTuple_apply {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    intAbsTuple x i = (x i).natAbs :=
  rfl

@[simp, grind =]
theorem intAbsTuple_zero {d : ℕ} : intAbsTuple (0 : Fin d → ℤ) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem intAbsTuple_neg {d : ℕ} (x : Fin d → ℤ) : intAbsTuple (-x) = intAbsTuple x := by
  ext i
  simp

theorem sum_intAbsTuple {d : ℕ} (x : Fin d → ℤ) :
    ∑ i : Fin d, intAbsTuple x i = Combinatorics.Grid.intL1Norm x :=
  rfl

/-- The multi-index factorial $y! = \prod_{i=1}^d y_i!$ for $y \in \mathbb{N}^d$. -/
def tupleFactorial {d : ℕ} (y : Fin d → ℕ) : ℕ :=
  ∏ i : Fin d, (y i)!

theorem tupleFactorial_def {d : ℕ} (y : Fin d → ℕ) :
    tupleFactorial y = ∏ i : Fin d, (y i)! :=
  rfl

@[simp, grind =]
theorem tupleFactorial_zero {d : ℕ} : tupleFactorial (0 : Fin d → ℕ) = 1 := by
  simp [tupleFactorial]

/-- Every multi-index factorial is strictly positive. -/
theorem tupleFactorial_pos {d : ℕ} (y : Fin d → ℕ) : 0 < tupleFactorial y :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (y i)

/-- Every multi-index factorial is nonzero. -/
theorem tupleFactorial_ne_zero {d : ℕ} (y : Fin d → ℕ) : tupleFactorial y ≠ 0 :=
  (tupleFactorial_pos y).ne'

/-- The multi-index power $w^y = \prod_{i=1}^d w_i^{y_i}$ for $w \in R^d$ and
$y \in \mathbb{N}^d$. -/
def tuplePow {d : ℕ} {R : Type*} [CommMonoidWithZero R]
    (w : Fin d → R) (y : Fin d → ℕ) : R :=
  ∏ i : Fin d, w i ^ y i

theorem tuplePow_def {d : ℕ} {R : Type*} [CommMonoidWithZero R]
    (w : Fin d → R) (y : Fin d → ℕ) :
    tuplePow w y = ∏ i : Fin d, w i ^ y i :=
  rfl

@[simp, grind =]
theorem tuplePow_zero {d : ℕ} {R : Type*} [CommMonoidWithZero R] (w : Fin d → R) :
    tuplePow w 0 = 1 := by
  simp [tuplePow]

/-- Multi-index powers turn tuple addition into multiplication over a commutative monoid
with zero. -/
theorem tuplePow_add {d : ℕ} {R : Type*} [CommMonoidWithZero R]
    (w : Fin d → R) (y z : Fin d → ℕ) :
    tuplePow w (y + z) = tuplePow w y * tuplePow w z := by
  simp [tuplePow, pow_add, Finset.prod_mul_distrib]

@[simp, grind =]
theorem tuplePow_single {d : ℕ} {R : Type*} [CommMonoidWithZero R]
    (w : Fin d → R) (i : Fin d) (k : ℕ) :
    tuplePow w (Pi.single i k) = w i ^ k := by
  rw [tuplePow, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The finite set $\mathscr{P}(q, d) = \{y \in \mathbb{N}^d \mid \sum_{i=1}^d y_i = q\}$ when
$q \in \mathbb{Z}_{\ge 0}$, and $\emptyset$ otherwise. -/
def simplexTuple (d : ℕ) (q : ℚ) : Finset (Fin d → ℕ) :=
  if q.den = 1 ∧ 0 ≤ q.num then Finset.piAntidiag Finset.univ q.num.toNat else ∅

theorem simplexTuple_def (d : ℕ) (q : ℚ) :
    simplexTuple d q =
      if q.den = 1 ∧ 0 ≤ q.num then Finset.piAntidiag Finset.univ q.num.toNat else ∅ :=
  rfl

@[simp, grind =]
theorem mem_simplexTuple_iff {d : ℕ} {q : ℚ} {y : Fin d → ℕ} :
    y ∈ simplexTuple d q ↔ ((∑ i : Fin d, y i : ℕ) : ℚ) = q := by
  rw [simplexTuple]
  split_ifs with h
  · simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
    have hq : ((q.num.toNat : ℕ) : ℚ) = q := by
      calc
        ((q.num.toNat : ℕ) : ℚ) = ((q.num.toNat : ℤ) : ℚ) := rfl
        _ = (q.num : ℚ) := by rw [Int.toNat_of_nonneg h.2]
        _ = q := Rat.intCast_num_of_den_eq_one h.1
    constructor
    · intro hs
      rw [hs, hq]
    · intro hs
      exact Nat.cast_injective (hs.trans hq.symm)
  · simp only [Finset.notMem_empty, false_iff]
    rintro rfl
    apply h
    change (((∑ i : Fin d, y i : ℕ) : ℤ) : ℚ).den = 1 ∧
      0 ≤ (((∑ i : Fin d, y i : ℕ) : ℤ) : ℚ).num
    rw [Rat.den_intCast, Rat.num_intCast]
    exact ⟨rfl, Int.natCast_nonneg _⟩

@[grind =]
theorem mem_simplexTuple_half_sub_iff {d n : ℕ} {x : Fin d → ℤ} {y : Fin d → ℕ} :
    y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x : ℚ)) / 2) ↔
      Combinatorics.Grid.intL1Norm x + 2 * (∑ i : Fin d, y i) = n := by
  rw [mem_simplexTuple_iff]
  constructor
  · intro h
    have h2 : (2 : ℚ) * ((∑ i : Fin d, y i : ℕ) : ℚ) =
        (n : ℚ) - (Combinatorics.Grid.intL1Norm x : ℚ) := by
      have hm := congrArg (2 * ·) h
      rw [mul_div_cancel₀ _ two_ne_zero] at hm
      exact hm
    push_cast at h2
    have hq : ((Combinatorics.Grid.intL1Norm x + 2 * (∑ i : Fin d, y i) : ℕ) : ℚ) =
        (n : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_injective hq
  · intro h
    have hq : ((Combinatorics.Grid.intL1Norm x + 2 * (∑ i : Fin d, y i) : ℕ) : ℚ) =
        (n : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    have h2 : (2 : ℚ) * ((∑ i : Fin d, y i : ℕ) : ℚ) =
        (n : ℚ) - (Combinatorics.Grid.intL1Norm x : ℚ) := by
      push_cast
      linarith
    rw [← h2, mul_div_cancel_left₀ _ two_ne_zero]

/-! ### Discrete torus -/

/-- The discrete torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$ associated with an integer matrix
$A \in M_d(\mathbb{Z})$. -/
def DiscreteTorus {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) : Type :=
  (Fin d → ℤ) ⧸ Matrix.intLatticeSubgroup A

/-- Additive commutative group structure on the discrete torus
$T_A = \mathbb{Z}^d / A\mathbb{Z}^d$. -/
instance instAddCommGroupDiscreteTorus {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    AddCommGroup (DiscreteTorus A) :=
  QuotientAddGroup.Quotient.addCommGroup (Matrix.intLatticeSubgroup A)

/-- Every element of the discrete torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$ is represented by
an integer vector $a \in \mathbb{Z}^d$. -/
theorem discreteTorus_mk_surjective {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    ∀ x : DiscreteTorus A, ∃ a : Fin d → ℤ, (QuotientAddGroup.mk a : DiscreteTorus A) = x :=
  QuotientAddGroup.mk_surjective

/-- The discrete torus $T_A$ is finite whenever $\det A \neq 0$. -/
@[instance_reducible]
noncomputable def instFintypeDiscreteTorus {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) : Fintype (DiscreteTorus A) :=
  @Fintype.ofFinite (DiscreteTorus A) (Matrix.finite_quotient_intLatticeSubgroup hA)

/-- Typeclass `Fintype` instance on $T_A$ when `Fact (A.det ≠ 0)` is available. -/
noncomputable instance instFintypeDiscreteTorusOfFact {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    [Fact (A.det ≠ 0)] : Fintype (DiscreteTorus A) :=
  instFintypeDiscreteTorus A Fact.out

/-- The cardinality of the discrete torus $T_A = \mathbb{Z}^d / A\mathbb{Z}^d$ equals
$|\det A|$ when $\det A \neq 0$. -/
theorem card_discreteTorus {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    [Fintype (DiscreteTorus A)] :
    Fintype.card (DiscreteTorus A) = A.det.natAbs := by
  rw [← Nat.card_eq_fintype_card, DiscreteTorus,
    Matrix.natCard_quotient_intLatticeSubgroup hA]

/-! ### Dual lattice and dual torus -/

/-- The standard integer lattice $\mathbb{Z}^d \le \mathbb{R}^d$. -/
def stdIntLattice (d : ℕ) : AddSubgroup (Fin d → ℝ) :=
  AddMonoidHom.range
    ({ toFun := fun z i ↦ (z i : ℝ)
       map_zero' := by ext i; simp
       map_add' := fun x y ↦ by ext i; simp } : (Fin d → ℤ) →+ (Fin d → ℝ))

theorem stdIntLattice_def (d : ℕ) :
    stdIntLattice d =
      AddMonoidHom.range
        ({ toFun := fun z i ↦ (z i : ℝ)
           map_zero' := by ext i; simp
           map_add' := fun x y ↦ by ext i; simp } : (Fin d → ℤ) →+ (Fin d → ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_stdIntLattice_iff {d : ℕ} (v : Fin d → ℝ) :
    v ∈ stdIntLattice d ↔ ∃ z : Fin d → ℤ, (fun i ↦ (z i : ℝ)) = v :=
  Iff.rfl

/-- The dual lattice $(A^T)^{-1}\mathbb{Z}^d \le \mathbb{R}^d$ associated with an integer
matrix $A \in M_d(\mathbb{Z})$. -/
noncomputable def dualLatticeSubgroup {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    AddSubgroup (Fin d → ℝ) :=
  AddMonoidHom.range
    ({ toFun := fun u ↦ (Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ (u i : ℝ))
       map_zero' := by
         have hz : (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
         rw [hz, Matrix.mulVec_zero]
       map_add' := fun u v ↦ by
         have huv : (fun i ↦ ((u + v) i : ℝ)) =
             (fun i ↦ (u i : ℝ)) + (fun i ↦ (v i : ℝ)) := by
           ext i; simp
         rw [huv, Matrix.mulVec_add] } : (Fin d → ℤ) →+ (Fin d → ℝ))

theorem dualLatticeSubgroup_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    dualLatticeSubgroup A =
      AddMonoidHom.range
        ({ toFun := fun u ↦ (Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ (u i : ℝ))
           map_zero' := by
             have hz : (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
             rw [hz, Matrix.mulVec_zero]
           map_add' := fun u v ↦ by
             have huv : (fun i ↦ ((u + v) i : ℝ)) =
                 (fun i ↦ (u i : ℝ)) + (fun i ↦ (v i : ℝ)) := by
               ext i; simp
             rw [huv, Matrix.mulVec_add] } : (Fin d → ℤ) →+ (Fin d → ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_dualLatticeSubgroup_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℝ) :
    v ∈ dualLatticeSubgroup A ↔
      ∃ u : Fin d → ℤ, (Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ (u i : ℝ)) = v :=
  Iff.rfl

private lemma isUnit_det_transpose_map_intCast {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) :
    IsUnit (Aᵀ.map (Int.cast : ℤ → ℝ)).det := by
  have hdet : (Aᵀ.map (Int.cast : ℤ → ℝ)).det = ((A.det : ℤ) : ℝ) := by
    rw [← Int.cast_det, Matrix.det_transpose]
  rw [hdet]
  exact Ne.isUnit (Int.cast_ne_zero.mpr hA)

private lemma mulVec_transpose_map_intCast {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (z : Fin d → ℤ) :
    (Aᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (z i : ℝ)) = fun i ↦ ((Aᵀ *ᵥ z) i : ℝ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma mulVec_inv_transpose_map_intCast {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (z : Fin d → ℤ) :
    (Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ ((Aᵀ *ᵥ z) i : ℝ)) = fun i ↦ (z i : ℝ) := by
  rw [← mulVec_transpose_map_intCast, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_transpose_map_intCast A hA), Matrix.one_mulVec]

private lemma mulVec_transpose_map_intCast_inv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (v : Fin d → ℝ) :
    (Aᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ ((Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_transpose_map_intCast A hA), Matrix.one_mulVec]

private lemma dotProduct_inv_transpose_map_mulVec_intCast {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) (m z : Fin d → ℤ) :
    dotProduct ((Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))
        (fun i ↦ ((A *ᵥ z) i : ℝ)) =
      ((dotProduct m z : ℤ) : ℝ) := by
  have hAz : (fun i ↦ ((A *ᵥ z) i : ℝ)) =
      (Aᵀ.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ (fun j ↦ (z j : ℝ)) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [hAz, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    mulVec_transpose_map_intCast_inv A hA]
  simp [dotProduct]

/-- When $\det A \neq 0$, the standard integer lattice $\mathbb{Z}^d$ is contained in the dual
lattice $(A^T)^{-1}\mathbb{Z}^d$. -/
theorem stdIntLattice_le_dualLatticeSubgroup {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) :
    stdIntLattice d ≤ dualLatticeSubgroup A := by
  intro v hv
  rw [mem_stdIntLattice_iff] at hv
  obtain ⟨z, rfl⟩ := hv
  rw [mem_dualLatticeSubgroup_iff]
  exact ⟨Aᵀ *ᵥ z, mulVec_inv_transpose_map_intCast A hA z⟩

/-- The dual discrete torus $T_A^* = (A^T)^{-1}\mathbb{Z}^d / \mathbb{Z}^d$ associated with a
nonsingular integer matrix $A \in M_d(\mathbb{Z})$. -/
noncomputable def DualTorus {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) : Type :=
  (dualLatticeSubgroup A) ⧸
    (AddSubgroup.inclusion (stdIntLattice_le_dualLatticeSubgroup A hA)).range

/-- Additive commutative group structure on the dual discrete torus
$T_A^* = (A^T)^{-1}\mathbb{Z}^d / \mathbb{Z}^d$. -/
noncomputable instance instAddCommGroupDualTorus {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) : AddCommGroup (DualTorus A hA) :=
  QuotientAddGroup.Quotient.addCommGroup
    (AddSubgroup.inclusion (stdIntLattice_le_dualLatticeSubgroup A hA)).range

/-- Every element of the dual discrete torus $T_A^* = (A^T)^{-1}\mathbb{Z}^d / \mathbb{Z}^d$ is
represented by a dual-lattice vector $u \in (A^T)^{-1}\mathbb{Z}^d$. -/
theorem dualTorus_mk_surjective {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) :
    ∀ ξ : DualTorus A hA,
      ∃ u : dualLatticeSubgroup A, (QuotientAddGroup.mk u : DualTorus A hA) = ξ :=
  QuotientAddGroup.mk_surjective

@[simp, grind =]
theorem dualTorus_mk_eq_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (u v : dualLatticeSubgroup A) :
    (QuotientAddGroup.mk u : DualTorus A hA) = QuotientAddGroup.mk v ↔
      ((-u + v : dualLatticeSubgroup A) : Fin d → ℝ) ∈ stdIntLattice d := by
  rw [QuotientAddGroup.eq, AddSubgroup.inclusion_range, AddSubgroup.mem_addSubgroupOf]

/-- Explicit additive group isomorphism between $\mathbb{Z}^d / A^T\mathbb{Z}^d$ and the dual
torus $T_A^* = (A^T)^{-1}\mathbb{Z}^d / \mathbb{Z}^d$. -/
noncomputable def discreteTorusTransposeEquivDualTorus {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) :
    (Fin d → ℤ) ⧸ Matrix.intLatticeSubgroup Aᵀ ≃+ DualTorus A hA := by
  let H := (AddSubgroup.inclusion (stdIntLattice_le_dualLatticeSubgroup A hA)).range
  let f : (Fin d → ℤ) →+ DualTorus A hA :=
    (QuotientAddGroup.mk' H).comp
      ({ toFun := fun u ↦ ⟨(Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ (u i : ℝ)), ⟨u, rfl⟩⟩
         map_zero' := by
           ext i
           simp [Matrix.mulVec, dotProduct]
         map_add' := fun u v ↦ by
           ext i
           simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib] } :
        (Fin d → ℤ) →+ dualLatticeSubgroup A)
  have hunit : IsUnit (Aᵀ.map (Int.cast : ℤ → ℝ)).det := by
    have hdet : (Aᵀ.map (Int.cast : ℤ → ℝ)).det = ((A.det : ℤ) : ℝ) := by
      rw [← Int.cast_det, Matrix.det_transpose]
    rw [hdet]
    exact Ne.isUnit (Int.cast_ne_zero.mpr hA)
  have hmulVec : ∀ z : Fin d → ℤ,
      (Aᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (z i : ℝ)) = fun i ↦ ((Aᵀ *ᵥ z) i : ℝ) := by
    intro z
    ext i
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.map_apply, Int.cast_mul]
  have hsurj : Function.Surjective f := by
    intro ξ
    obtain ⟨v, hv⟩ := dualTorus_mk_surjective A hA ξ
    obtain ⟨u, hu⟩ := v.2
    refine ⟨u, ?_⟩
    have hsub : (⟨(Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ (u i : ℝ)), ⟨u, rfl⟩⟩ :
        dualLatticeSubgroup A) = v := Subtype.ext hu
    change (QuotientAddGroup.mk
      (⟨(Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ (u i : ℝ)), ⟨u, rfl⟩⟩ :
        dualLatticeSubgroup A) : DualTorus A hA) = ξ
    rw [hsub, hv]
  have hker : f.ker = Matrix.intLatticeSubgroup Aᵀ := by
    ext u
    rw [AddMonoidHom.mem_ker, Matrix.mem_intLatticeSubgroup_iff]
    change (QuotientAddGroup.mk
        (⟨(Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ (u i : ℝ)), ⟨u, rfl⟩⟩ :
          dualLatticeSubgroup A) : DualTorus A hA) = 0 ↔
      ∃ z : Fin d → ℤ, Aᵀ *ᵥ z = u
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.inclusion_range, AddSubgroup.mem_addSubgroupOf]
    change ((Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ (u i : ℝ))) ∈ stdIntLattice d ↔
      ∃ z : Fin d → ℤ, Aᵀ *ᵥ z = u
    rw [mem_stdIntLattice_iff]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have hmul := congrArg ((Aᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ ·) hz
      rw [hmulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] at hmul
      ext i
      exact Int.cast_injective (congrFun hmul i)
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      rw [← hmulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)

@[simp, grind =]
theorem discreteTorusTransposeEquivDualTorus_apply_mk {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (u : Fin d → ℤ) :
    discreteTorusTransposeEquivDualTorus A hA (QuotientAddGroup.mk u) =
      QuotientAddGroup.mk
        ⟨(Aᵀ.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ (fun i ↦ (u i : ℝ)), ⟨u, rfl⟩⟩ :=
  rfl

/-- The dual discrete torus $T_A^*$ is finite whenever $\det A \neq 0$. -/
noncomputable instance instFintypeDualTorus {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) : Fintype (DualTorus A hA) :=
  @Fintype.ofEquiv (DualTorus A hA) (DiscreteTorus Aᵀ)
    (instFintypeDiscreteTorus Aᵀ (by simpa using hA))
    (discreteTorusTransposeEquivDualTorus A hA).toEquiv

/-- The cardinality of the dual discrete torus $T_A^* = (A^T)^{-1}\mathbb{Z}^d / \mathbb{Z}^d$
equals $|\det A|$ when $\det A \neq 0$. -/
theorem card_dualTorus {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) :
    Fintype.card (DualTorus A hA) = A.det.natAbs := by
  have hAT : Aᵀ.det ≠ 0 := by simpa using hA
  let instDisc : Fintype (DiscreteTorus Aᵀ) := instFintypeDiscreteTorus Aᵀ hAT
  have hcard : Fintype.card (DualTorus A hA) = Fintype.card (DiscreteTorus Aᵀ) :=
    Fintype.card_congr (discreteTorusTransposeEquivDualTorus A hA).symm.toEquiv
  rw [hcard, card_discreteTorus Aᵀ hAT, Matrix.det_transpose]

/-! ### Cosine coordinates and characters on the discrete torus -/

/-- The coordinatewise cosine vector $\cos(2\pi \xi) = (\cos(2\pi \xi_1), \dots, \cos(2\pi \xi_d))$
for $\xi \in T_A^*$. -/
noncomputable def cosTwoPi {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {hA : A.det ≠ 0}
    (ξ : DualTorus A hA) : Fin d → ℝ :=
  Quotient.liftOn' (ξ : (dualLatticeSubgroup A) ⧸ _)
    (fun u i ↦ Real.cos (2 * π * u.1 i))
    fun u v huv ↦ by
      rw [QuotientAddGroup.leftRel_apply, AddSubgroup.inclusion_range,
        AddSubgroup.mem_addSubgroupOf] at huv
      obtain ⟨z, hz⟩ := (mem_stdIntLattice_iff _).mp huv
      ext i
      have hvi : v.1 i = u.1 i + (z i : ℝ) := by
        have hzi := congrFun hz i
        simp only [AddSubgroup.coe_add, NegMemClass.coe_neg, Pi.add_apply, Pi.neg_apply] at hzi
        linarith
      rw [hvi, mul_add, mul_comm (2 * π) (z i : ℝ), Real.cos_add_int_mul_two_pi]

@[simp, grind =]
theorem cosTwoPi_mk {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {hA : A.det ≠ 0}
    (u : dualLatticeSubgroup A) (i : Fin d) :
    cosTwoPi (hA := hA) (QuotientAddGroup.mk u) i = Real.cos (2 * π * u.1 i) :=
  rfl

theorem cosTwoPi_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {hA : A.det ≠ 0}
    (ξ : DualTorus A hA) :
    cosTwoPi ξ = fun i ↦ cosTwoPi ξ i :=
  rfl

/-- The Fourier character $\chi_\xi : T_A \to \mathbb{C}$ given by
$\chi_\xi([x]) = \exp(2\pi i \langle \xi, x \rangle)$ for $\xi \in T_A^*$ and $[x] \in T_A$. -/
noncomputable def torusChar {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (ξ : DualTorus A hA) : DiscreteTorus A → ℂ :=
  Quotient.liftOn' (ξ : (dualLatticeSubgroup A) ⧸ _)
    (fun u (x : DiscreteTorus A) ↦
      Quotient.liftOn' (x : (Fin d → ℤ) ⧸ Matrix.intLatticeSubgroup A)
        (fun z ↦ Complex.exp (2 * π * Complex.I * ∑ i : Fin d, (u.1 i : ℂ) * (z i : ℂ)))
        fun a b hab ↦ by
          rw [QuotientAddGroup.leftRel_apply, Matrix.mem_intLatticeSubgroup_iff] at hab
          obtain ⟨z, hz⟩ := hab
          obtain ⟨m, hm⟩ := u.2
          have hb : b = a + A *ᵥ z := by
            ext i
            have hzi := congrFun hz i
            simp only [Pi.add_apply, Pi.neg_apply] at hzi
            rw [Pi.add_apply]
            linarith
          have hdot : (∑ i : Fin d, u.1 i * ((A *ᵥ z) i : ℝ)) = ((dotProduct m z : ℤ) : ℝ) := by
            rw [← hm]
            exact dotProduct_inv_transpose_map_mulVec_intCast A hA m z
          have hsum : (∑ i : Fin d, (u.1 i : ℂ) * (b i : ℂ)) =
              (∑ i : Fin d, (u.1 i : ℂ) * (a i : ℂ)) + ((dotProduct m z : ℤ) : ℂ) := by
            have hsumR : (∑ i : Fin d, u.1 i * (b i : ℝ)) =
                (∑ i : Fin d, u.1 i * (a i : ℝ)) + ((dotProduct m z : ℤ) : ℝ) := by
              rw [← hdot, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hb, Pi.add_apply, Int.cast_add, mul_add]
            exact_mod_cast hsumR
          rw [hsum, mul_add, Complex.exp_add,
            mul_comm (2 * π * Complex.I) ((dotProduct m z : ℤ) : ℂ),
            Complex.exp_int_mul_two_pi_mul_I, mul_one])
    fun u v huv ↦ by
      ext x
      obtain ⟨z, hz⟩ := discreteTorus_mk_surjective A x
      rw [← hz]
      change Complex.exp (2 * π * Complex.I * ∑ i : Fin d, (u.1 i : ℂ) * (z i : ℂ)) =
        Complex.exp (2 * π * Complex.I * ∑ i : Fin d, (v.1 i : ℂ) * (z i : ℂ))
      rw [QuotientAddGroup.leftRel_apply, AddSubgroup.inclusion_range,
        AddSubgroup.mem_addSubgroupOf] at huv
      obtain ⟨n, hn⟩ := (mem_stdIntLattice_iff _).mp huv
      have hsum : (∑ i : Fin d, (v.1 i : ℂ) * (z i : ℂ)) =
          (∑ i : Fin d, (u.1 i : ℂ) * (z i : ℂ)) + ((dotProduct n z : ℤ) : ℂ) := by
        have hsumR : (∑ i : Fin d, v.1 i * (z i : ℝ)) =
            (∑ i : Fin d, u.1 i * (z i : ℝ)) + ((dotProduct n z : ℤ) : ℝ) := by
          simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hni := congrFun hn i
          simp only [AddSubgroup.coe_add, NegMemClass.coe_neg, Pi.add_apply, Pi.neg_apply] at hni
          have hvi : v.1 i = u.1 i + (n i : ℝ) := by linarith
          rw [hvi, add_mul]
        exact_mod_cast hsumR
      rw [hsum, mul_add, Complex.exp_add,
        mul_comm (2 * π * Complex.I) ((dotProduct n z : ℤ) : ℂ),
        Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp, grind =]
theorem torusChar_mk_mk {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (u : dualLatticeSubgroup A) (x : Fin d → ℤ) :
    torusChar A hA (QuotientAddGroup.mk u) (QuotientAddGroup.mk x) =
      Complex.exp (2 * π * Complex.I * ∑ i : Fin d, (u.1 i : ℂ) * (x i : ℂ)) :=
  rfl

theorem torusChar_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (ξ : DualTorus A hA) :
    torusChar A hA ξ = fun x ↦ torusChar A hA ξ x :=
  rfl

@[simp, grind =]
theorem torusChar_zero_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (ξ : DualTorus A hA) :
    torusChar A hA ξ 0 = 1 := by
  obtain ⟨u, hu⟩ := dualTorus_mk_surjective A hA ξ
  have h0 : (0 : DiscreteTorus A) = QuotientAddGroup.mk 0 := rfl
  rw [← hu, h0, torusChar_mk_mk]
  simp

/-- Every character $\chi_\xi : T_A \to \mathbb{C}$ turns addition in $T_A$ into multiplication
in $\mathbb{C}$. -/
@[simp, grind =]
theorem torusChar_add_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (ξ : DualTorus A hA) (x y : DiscreteTorus A) :
    torusChar A hA ξ (x + y) = torusChar A hA ξ x * torusChar A hA ξ y := by
  obtain ⟨u, hu⟩ := dualTorus_mk_surjective A hA ξ
  obtain ⟨a, ha⟩ := discreteTorus_mk_surjective A x
  obtain ⟨b, hb⟩ := discreteTorus_mk_surjective A y
  rw [← hu, ← ha, ← hb]
  change torusChar A hA (QuotientAddGroup.mk u) (QuotientAddGroup.mk (a + b)) =
    torusChar A hA (QuotientAddGroup.mk u) (QuotientAddGroup.mk a) *
      torusChar A hA (QuotientAddGroup.mk u) (QuotientAddGroup.mk b)
  simp only [torusChar_mk_mk, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
    Complex.exp_add]

/-- Every character $\chi_\xi : T_A \to \mathbb{C}$ maps negation in $T_A$ to complex
conjugation. -/
@[simp, grind =]
theorem torusChar_neg_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (ξ : DualTorus A hA) (x : DiscreteTorus A) :
    torusChar A hA ξ (-x) = star (torusChar A hA ξ x) := by
  obtain ⟨u, hu⟩ := dualTorus_mk_surjective A hA ξ
  obtain ⟨a, ha⟩ := discreteTorus_mk_surjective A x
  rw [← hu, ← ha]
  change torusChar A hA (QuotientAddGroup.mk u) (QuotientAddGroup.mk (-a)) =
    star (torusChar A hA (QuotientAddGroup.mk u) (QuotientAddGroup.mk a))
  rw [torusChar_mk_mk, torusChar_mk_mk, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_sum, ← Complex.ofReal_intCast]
  ring

/-- Every character $\chi_\xi : T_A \to \mathbb{C}$ satisfies
$\chi_\xi(x - y) = \chi_\xi(x) \overline{\chi_\xi(y)}$. -/
@[grind =]
theorem torusChar_sub_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (ξ : DualTorus A hA) (x y : DiscreteTorus A) :
    torusChar A hA ξ (x - y) = torusChar A hA ξ x * star (torusChar A hA ξ y) := by
  rw [sub_eq_add_neg, torusChar_add_right, torusChar_neg_right]

/-- Every character $\chi_\xi : T_A \to \mathbb{C}$ takes values on the unit circle:
$\chi_\xi(x) \overline{\chi_\xi(x)} = 1$. -/
@[grind =]
theorem torusChar_mul_star_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (ξ : DualTorus A hA) (x : DiscreteTorus A) :
    torusChar A hA ξ x * star (torusChar A hA ξ x) = 1 := by
  rw [← torusChar_sub_right, sub_self, torusChar_zero_right]

private theorem torusChar_sub_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (ξ η : DualTorus A hA) (x : DiscreteTorus A) :
    torusChar A hA (ξ - η) x = torusChar A hA ξ x * star (torusChar A hA η x) := by
  obtain ⟨u, hu⟩ := dualTorus_mk_surjective A hA ξ
  obtain ⟨v, hv⟩ := dualTorus_mk_surjective A hA η
  obtain ⟨a, ha⟩ := discreteTorus_mk_surjective A x
  rw [← hu, ← hv, ← ha]
  change torusChar A hA (QuotientAddGroup.mk (u - v)) (QuotientAddGroup.mk a) =
    torusChar A hA (QuotientAddGroup.mk u) (QuotientAddGroup.mk a) *
      star (torusChar A hA (QuotientAddGroup.mk v) (QuotientAddGroup.mk a))
  rw [torusChar_mk_mk, torusChar_mk_mk, torusChar_mk_mk, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [AddSubgroup.coe_sub, Pi.sub_apply, Complex.ofReal_sub, sub_mul,
    Finset.sum_sub_distrib, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum,
    ← Complex.ofReal_intCast]
  ring

/-- Symmetric lattice-step identity for characters on $T_A$:
$\chi_\xi(x + [e_i]) + \chi_\xi(x - [e_i]) = 2 \cos(2\pi \xi_i) \chi_\xi(x)$. -/
theorem torusChar_add_step {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (ξ : DualTorus A hA) (x : DiscreteTorus A) (i : Fin d) :
    torusChar A hA ξ (x + QuotientAddGroup.mk (Pi.single i 1)) +
      torusChar A hA ξ (x - QuotientAddGroup.mk (Pi.single i 1)) =
      (2 * (cosTwoPi ξ i : ℂ)) * torusChar A hA ξ x := by
  let e : DiscreteTorus A := QuotientAddGroup.mk (Pi.single i 1)
  have h1 : (x + QuotientAddGroup.mk (Pi.single i 1) : DiscreteTorus A) = x + e := rfl
  have h2 : (x - QuotientAddGroup.mk (Pi.single i 1) : DiscreteTorus A) = x - e := rfl
  rw [h1, h2, torusChar_add_right, torusChar_sub_right]
  obtain ⟨u, hu⟩ := dualTorus_mk_surjective A hA ξ
  let ξ' : DualTorus A hA := QuotientAddGroup.mk u
  have hξ' : ξ = ξ' := hu.symm
  rw [hξ']
  have hcos : cosTwoPi ξ' i = Real.cos (2 * π * u.1 i) := cosTwoPi_mk u i
  have hpos : torusChar A hA ξ' e = Complex.exp ((2 * π * u.1 i : ℝ) * Complex.I) := by
    change torusChar A hA (QuotientAddGroup.mk u) (QuotientAddGroup.mk (Pi.single i 1)) = _
    rw [torusChar_mk_mk]
    have hsum : (∑ j : Fin d, (u.1 j : ℂ) * ((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℂ)) =
        (u.1 i : ℂ) := by
      simp [Pi.single_apply]
    rw [hsum]
    push_cast
    ring_nf
  have hneg : star (Complex.exp ((2 * π * u.1 i : ℝ) * Complex.I)) =
      Complex.exp (-((2 * π * u.1 i : ℝ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal, map_ofNat]
  rw [hcos, hpos, hneg, ← mul_add, ← neg_mul, ← Complex.two_cos]
  simp [Complex.ofReal_cos, mul_comm]

private lemma exists_torusChar_ne_one_of_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) {ζ : DualTorus A hA} (hζ : ζ ≠ 0) :
    ∃ x₀ : DiscreteTorus A, torusChar A hA ζ x₀ ≠ 1 := by
  obtain ⟨w, hw⟩ := dualTorus_mk_surjective A hA ζ
  rw [← hw] at hζ ⊢
  by_contra! hAll
  have hw_int : (w : Fin d → ℝ) ∈ stdIntLattice d := by
    have hcoord : ∀ i : Fin d, ∃ k : ℤ, (k : ℝ) = w.1 i := by
      intro i
      have hi := hAll (QuotientAddGroup.mk (Pi.single i 1))
      rw [torusChar_mk_mk] at hi
      have hsum : (∑ j : Fin d, (w.1 j : ℂ) * ((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℂ)) =
          (w.1 i : ℂ) := by
        simp [Pi.single_apply]
      rw [hsum, Complex.exp_eq_one_iff] at hi
      obtain ⟨k, hk⟩ := hi
      have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hwk : (w.1 i : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
      exact ⟨k, Complex.ofReal_injective (by simpa using hwk.symm)⟩
    choose k hk using hcoord
    exact ⟨k, funext hk⟩
  have hzero : (QuotientAddGroup.mk w : DualTorus A hA) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.inclusion_range, AddSubgroup.mem_addSubgroupOf]
    exact hw_int
  exact hζ hzero

/-- Orthogonality of distinct characters on the discrete torus $T_A$: for $\xi \neq \eta$ in
$T_A^*$, $\sum_{x \in T_A} \chi_\xi(x) \overline{\chi_\eta(x)} = 0$. -/
theorem sum_torusChar_eq_zero_of_ne {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    [Fintype (DiscreteTorus A)] {ξ η : DualTorus A hA} (hξη : ξ ≠ η) :
    ∑ x : DiscreteTorus A, torusChar A hA ξ x * star (torusChar A hA η x) = 0 := by
  simp_rw [← torusChar_sub_left A hA ξ η]
  have hsub : ξ - η ≠ 0 := sub_ne_zero.mpr hξη
  obtain ⟨x₀, hx₀⟩ := exists_torusChar_ne_one_of_ne_zero A hA hsub
  refine eq_zero_of_mul_eq_self_left hx₀ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft x₀) _ _ fun x ↦ ?_
  exact (torusChar_add_right A hA (ξ - η) x₀ x).symm

/-! ### Multivariate polynomial uniqueness on shifted natural-number grids -/

/-- Two real multivariate polynomials in $d$ variables that agree at all positive integer points
$(k_1 + 1, \dots, k_d + 1)$ for $k \in \mathbb{N}^d$ are identical. -/
theorem mvPolynomial_eq_of_eval_nat_add_one {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (h : ∀ k : Fin d → ℕ,
      MvPolynomial.eval (fun i ↦ (k i : ℝ) + 1) P =
        MvPolynomial.eval (fun i ↦ (k i : ℝ) + 1) Q) :
    P = Q := by
  rw [← sub_eq_zero]
  let N : ℕ := Finset.univ.sup (fun i : Fin d ↦ (P - Q).degreeOf i) + 1
  let S : Fin d → Finset ℝ := fun _ ↦ (Finset.range N).image (fun k : ℕ ↦ (k : ℝ) + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (P - Q) S ?_ ?_
  · intro i
    have hinj : Function.Injective (fun k : ℕ ↦ (k : ℝ) + 1) :=
      fun a b hab ↦ Nat.cast_injective (add_right_cancel hab)
    have hcard : (S i).card = N := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    rw [hcard]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin d ↦ (P - Q).degreeOf j)
      (Finset.mem_univ i))
  · intro x hx
    have hmem : ∀ i : Fin d, ∃ k : ℕ, k ∈ Finset.range N ∧ (k : ℝ) + 1 = x i :=
      fun i ↦ Finset.mem_image.mp (hx i)
    choose k hk using hmem
    have hxk : x = fun i ↦ (k i : ℝ) + 1 := funext fun i ↦ (hk i).2.symm
    rw [hxk, map_sub, h k, sub_self]

end Papers.arxiv_2604_23302

end
