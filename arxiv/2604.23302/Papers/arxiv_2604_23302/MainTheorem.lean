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
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2604_23302.DiscreteTorus
public import Papers.arxiv_2604_23302.LatticeTorusAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Main Weighted Trigonometric Summation Formula and Applications

This module completes the formalization of Huang and Yu, *Weighted discrete tori and weighted
trigonometric sums* (`arXiv:2604.23302v1`), deriving Theorem 1.1, its
unweighted Grigor'yan--Lin--Yau and unimodular multinomial specializations, and Corollary 1.1
for arbitrary dimensions $d \in \mathbb{N}$ and arbitrary real weights
$w \in \mathbb{R}^d$, all formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2604_23302.latticeBall`, `Papers.arxiv_2604_23302.summable_weightedTrigSum_rhs`:
  finite bounding lattice box and unconditional summability for the right-hand side lattice
  series.
- `Papers.arxiv_2604_23302.weightedTrigSumLHSPoly`,
  `Papers.arxiv_2604_23302.weightedTrigSumRHSPoly`,
  `Papers.arxiv_2604_23302.weightedTrigSumPoly_eq`: multivariate polynomial identity extending
  the positive-weight discrete trace formula on $T_A$ to all real weights.
- `Papers.arxiv_2604_23302.weightedTrigSum_eq_nat`,
  `Papers.arxiv_2604_23302.weightedTrigSum_eq`,
  `Papers.arxiv_2604_23302.weightedTrigSum_eq_finset`: weighted trigonometric summation formula
  (Theorem 1.1).
- `Papers.arxiv_2604_23302.weightedTrigSum_unweighted`,
  `Papers.arxiv_2604_23302.dualTorus_eq_zero_of_det_natAbs_eq_one`,
  `Papers.arxiv_2604_23302.weightedTrigSum_lhs_of_det_natAbs_eq_one`,
  `Papers.arxiv_2604_23302.weightedTrigSum_rhs_of_det_natAbs_eq_one`,
  `Papers.arxiv_2604_23302.multinomial_eq_simplexTuple`: unweighted Grigor'yan--Lin--Yau and
  unimodular ($|\det A| = 1$) multinomial specializations.
- `Papers.arxiv_2604_23302.instFintypeAbsAddTwoEq`,
  `Papers.arxiv_2604_23302.sum_cosTwoPi_pow_eq`: monomial cosine summation identity
  (Corollary 1.1).
- `Papers.arxiv_2604_23302.exampleMatrix`, `Papers.arxiv_2604_23302.example_weightedTrigSum_2d`,
  `Papers.arxiv_2604_23302.example_cosTwoPi_pow_2d`: non-vacuity witness on a non-diagonal 2D
  torus with signed real weights.

## Source correspondence

- `weighted-discrete-tori-2026-0425.tex` (`arXiv:2604.23302v1`),
  Section 1 (Theorem 1.1 `\label{thm-main}`, lines 147--161; remarks, lines 162--164;
  Corollary 1.1 `\label{cor-main}`, lines 165--170) and Section 3 (proof of Theorem 1.1,
  lines 611--622).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Nat Real

namespace Papers.arxiv_2604_23302

/-! ### Finite Support and Unconditional Summability of the Lattice Series -/

section LatticeBall

/-- Finite subset of $A\mathbb{Z}^d$ containing all integer vectors $x \in A\mathbb{Z}^d$ with
$|x| \le n$ (and coordinatewise $|x_i| \le n$), built on `Combinatorics.Grid.intLInfBall`. -/
noncomputable def latticeBall {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ) :
    Finset (Matrix.intLatticeSubgroup A) :=
  (Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) n).preimage
    Subtype.val Subtype.val_injective.injOn

/-- Membership criterion for `latticeBall`. -/
theorem mem_latticeBall_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ)
    (x : Matrix.intLatticeSubgroup A) :
    x ∈ latticeBall A n ↔ ∀ i : Fin d, -(n : ℤ) ≤ x.1 i ∧ x.1 i ≤ (n : ℤ) := by
  simp [latticeBall, Combinatorics.Grid.intLInfBall_def, Finset.mem_Icc]

/-- Any $x \in A\mathbb{Z}^d$ for which $\mathscr{P}((n - |x|)/2, d)$ is nonempty lies in
`latticeBall A n`. -/
theorem mem_latticeBall_of_mem_simplexTuple {d n : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {x : Matrix.intLatticeSubgroup A} {y : Fin d → ℕ}
    (hy : y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2)) :
    x ∈ latticeBall A n := by
  have hsum := (mem_simplexTuple_half_sub_iff (d := d) (n := n) (x := x.1) (y := y)).mp hy
  have hl1 : Combinatorics.Grid.intL1Norm x.1 ≤ n := by omega
  have hlinf : Combinatorics.Grid.intLInfDist 0 x.1 ≤ n := by
    rw [Combinatorics.Grid.intLInfDist_zero_left]
    exact (Combinatorics.Grid.intLInfNorm_le_intL1Norm x.1).trans hl1
  exact Finset.mem_preimage.mpr (Combinatorics.Grid.mem_intLInfBall.mpr hlinf)

/-- Finite support of the right-hand side lattice series for arbitrary real weights
$w \in \mathbb{R}^d$ and $n \in \mathbb{N}$. -/
theorem finite_support_weightedTrigSum_rhs {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℝ) (n : ℕ) :
    (Function.support (fun x : Matrix.intLatticeSubgroup A ↦
      ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
        ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
          tupleFactorial y : ℕ) : ℝ)) *
          tuplePow w (intAbsTuple x.1 + 2 • y))).Finite := by
  refine (latticeBall A n).finite_toSet.subset fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  obtain ⟨y, hy⟩ := Finset.nonempty_of_sum_ne_zero hx
  exact mem_latticeBall_of_mem_simplexTuple hy

/-- Unconditional summability of the right-hand side lattice series for arbitrary real weights
$w \in \mathbb{R}^d$ and $n \in \mathbb{N}$. -/
theorem summable_weightedTrigSum_rhs {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℝ) (n : ℕ) :
    Summable (fun x : Matrix.intLatticeSubgroup A ↦
      ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
        ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
          tupleFactorial y : ℕ) : ℝ)) *
          tuplePow w (intAbsTuple x.1 + 2 • y)) :=
  summable_of_hasFiniteSupport (finite_support_weightedTrigSum_rhs A w n)

/-- Reduction of the infinite lattice sum in the summation formula to the finite sum over
`latticeBall A n`. -/
theorem tsum_weightedTrigSum_rhs_eq_sum_latticeBall {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℝ) (n : ℕ) :
    (∑' x : Matrix.intLatticeSubgroup A,
      ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
        ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
          tupleFactorial y : ℕ) : ℝ)) *
          tuplePow w (intAbsTuple x.1 + 2 • y)) =
      ∑ x ∈ latticeBall A n,
        ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
          ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
            tupleFactorial y : ℕ) : ℝ)) *
            tuplePow w (intAbsTuple x.1 + 2 • y) := by
  refine tsum_eq_sum fun x hx ↦ ?_
  exact Finset.sum_eq_zero fun y hy ↦ absurd (mem_latticeBall_of_mem_simplexTuple hy) hx

end LatticeBall

/-! ### Polynomial Identity and Main Weighted Trigonometric Summation Formula -/

section MainTheorem

private lemma weightedTrigSum_eq_nat_of_pos_dim_pos_weight {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) (w : Fin d → ℝ)
    (hw : ∀ i : Fin d, 0 < w i) (n : ℕ) :
    ∑ ξ : DualTorus A hA, (∑ i : Fin d, w i * cosTwoPi ξ i) ^ n =
      ((A.det.natAbs : ℝ) / 2 ^ n) *
        ∑' x : Matrix.intLatticeSubgroup A,
          ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
              tupleFactorial y : ℕ) : ℝ)) *
              tuplePow w (intAbsTuple x.1 + 2 • y) := by
  classical
  let _ : Fintype (DiscreteTorus A) := instFintypeDiscreteTorus A hA
  have htr := trace_weightedDiscreteTorus d hd A hA w hw n
  let S : ℝ := ∑' x : Matrix.intLatticeSubgroup A,
    ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
      ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
        tupleFactorial y : ℕ) : ℝ)) *
        tuplePow w (intAbsTuple x.1 + 2 • y)
  have hrhs : (∑ u : DiscreteTorus A,
      heatKernel (weightedDiscreteTorus d hd A w hw) n u u * sigmaWeight w) =
      ((A.det.natAbs : ℝ) / sigmaWeight w ^ n) * S := by
    have hconst : ∀ u : DiscreteTorus A,
        heatKernel (weightedDiscreteTorus d hd A w hw) n u u * sigmaWeight w =
          S / sigmaWeight w ^ n := by
      intro u
      rw [heatKernel_weightedDiscreteTorus_diag_nat d hd A w hw n u]
      have hsig : sigmaWeight w ≠ 0 := sigmaWeight_ne_zero hd hw
      change ((1 / sigmaWeight w ^ (n + 1)) * S) * sigmaWeight w = S / sigmaWeight w ^ n
      rw [pow_succ]
      field_simp
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_discreteTorus A hA]
    ring
  have hlhs : (∑ ξ : DualTorus A hA, ((2 / sigmaWeight w) * ∑ i : Fin d, w i * cosTwoPi ξ i) ^ n) =
      (2 ^ n / sigmaWeight w ^ n) *
        ∑ ξ : DualTorus A hA, (∑ i : Fin d, w i * cosTwoPi ξ i) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [mul_pow, div_pow]
  rw [hlhs, hrhs] at htr
  have hsig : sigmaWeight w ≠ 0 := sigmaWeight_ne_zero hd hw
  have hpow : (2 ^ n / sigmaWeight w ^ n : ℝ) ≠ 0 := by positivity
  have hmul := congrArg (fun t : ℝ ↦ (sigmaWeight w ^ n / 2 ^ n) * t) htr
  have hlhs' : (sigmaWeight w ^ n / 2 ^ n) * ((2 ^ n / sigmaWeight w ^ n) *
      ∑ ξ : DualTorus A hA, (∑ i : Fin d, w i * cosTwoPi ξ i) ^ n) =
      ∑ ξ : DualTorus A hA, (∑ i : Fin d, w i * cosTwoPi ξ i) ^ n := by
    field_simp
  have hrhs' : (sigmaWeight w ^ n / 2 ^ n) * (((A.det.natAbs : ℝ) / sigmaWeight w ^ n) * S) =
      ((A.det.natAbs : ℝ) / 2 ^ n) * S := by
    field_simp
  rw [hlhs', hrhs'] at hmul
  exact hmul

/-- Multivariate polynomial over $\mathbb{R}$ representing the trigonometric power sum
$\sum_{\xi \in T_A^*} \left(\sum_{i=1}^d \cos(2\pi \xi_i) X_i\right)^n$. -/
@[expose] noncomputable def weightedTrigSumLHSPoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (n : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ ξ : DualTorus A hA, (∑ i : Fin d, MvPolynomial.C (cosTwoPi ξ i) * MvPolynomial.X i) ^ n

/-- Unfolding equation for `weightedTrigSumLHSPoly`. -/
theorem weightedTrigSumLHSPoly_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (n : ℕ) :
    weightedTrigSumLHSPoly A hA n =
      ∑ ξ : DualTorus A hA,
        (∑ i : Fin d, MvPolynomial.C (cosTwoPi ξ i) * MvPolynomial.X i) ^ n :=
  rfl

/-- Multivariate polynomial over $\mathbb{R}$ representing the lattice multi-index expansion
$\frac{|\det A|}{2^n} \sum_{x \in B_n(A)} \sum_{y \in \mathscr{P}((n-|x|)/2, d)}
\frac{n!}{(\mathrm{abs}(x)+y)!y!} X^{\mathrm{abs}(x)+2y}$. -/
@[expose] noncomputable def weightedTrigSumRHSPoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (n : ℕ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C ((A.det.natAbs : ℝ) / 2 ^ n) *
    ∑ x ∈ latticeBall A n,
      ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
        MvPolynomial.C ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
          tupleFactorial y : ℕ) : ℝ)) *
          tuplePow MvPolynomial.X (intAbsTuple x.1 + 2 • y)

/-- Unfolding equation for `weightedTrigSumRHSPoly`. -/
theorem weightedTrigSumRHSPoly_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ) :
    weightedTrigSumRHSPoly A n =
      MvPolynomial.C ((A.det.natAbs : ℝ) / 2 ^ n) *
        ∑ x ∈ latticeBall A n,
          ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
            MvPolynomial.C ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
              tupleFactorial y : ℕ) : ℝ)) *
              tuplePow MvPolynomial.X (intAbsTuple x.1 + 2 • y) :=
  rfl

private lemma eval_tuplePow_X {d : ℕ} (w : Fin d → ℝ) (e : Fin d → ℕ) :
    MvPolynomial.eval w (tuplePow MvPolynomial.X e) = tuplePow w e := by
  rw [tuplePow_def, tuplePow_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, MvPolynomial.eval_X]

private lemma eval_weightedTrigSumLHSPoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (n : ℕ) (w : Fin d → ℝ) :
    MvPolynomial.eval w (weightedTrigSumLHSPoly A hA n) =
      ∑ ξ : DualTorus A hA, (∑ i : Fin d, w i * cosTwoPi ξ i) ^ n := by
  rw [weightedTrigSumLHSPoly_def, map_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [map_pow, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]

private lemma eval_weightedTrigSumRHSPoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (n : ℕ) (w : Fin d → ℝ) :
    MvPolynomial.eval w (weightedTrigSumRHSPoly A n) =
      ((A.det.natAbs : ℝ) / 2 ^ n) *
        ∑' x : Matrix.intLatticeSubgroup A,
          ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
              tupleFactorial y : ℕ) : ℝ)) *
              tuplePow w (intAbsTuple x.1 + 2 • y) := by
  rw [weightedTrigSumRHSPoly_def, map_mul, MvPolynomial.eval_C,
    tsum_weightedTrigSum_rhs_eq_sum_latticeBall, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, eval_tuplePow_X]

private lemma weightedTrigSumPoly_eq_zero_dim (A : Matrix (Fin 0) (Fin 0) ℤ)
    (hA : A.det ≠ 0) (n : ℕ) :
    weightedTrigSumLHSPoly A hA n = weightedTrigSumRHSPoly A n := by
  have hdet : A.det.natAbs = 1 := by
    rw [Matrix.det_fin_zero]
    decide
  have hcard : Fintype.card (DualTorus A hA) = 1 := by
    rw [card_dualTorus A hA, hdet]
  have huniv_ball : latticeBall A n = {0} := by
    ext x
    simp only [mem_latticeBall_iff, Finset.mem_singleton]
    constructor
    · intro _
      exact Subtype.ext (funext fun i ↦ Fin.elim0 i)
    · rintro rfl i
      exact Fin.elim0 i
  cases n with
  | zero =>
    rw [weightedTrigSumLHSPoly_def, weightedTrigSumRHSPoly_def, huniv_ball]
    have hsimp0 : simplexTuple 0 0 = {0} := by
      ext y
      simp only [mem_simplexTuple_iff, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.cast_zero, Finset.mem_singleton, true_iff]
      exact funext fun i ↦ Fin.elim0 i
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, hcard, one_smul,
      Nat.cast_zero, AddSubgroup.coe_zero, Combinatorics.Grid.intL1Norm_zero, sub_zero, zero_div,
      Finset.sum_singleton, hsimp0, Nat.factorial_zero, Nat.cast_one, intAbsTuple_zero,
      hdet, div_one, MvPolynomial.C_1]
    simp [tuplePow_def, tupleFactorial_def]
  | succ m =>
    rw [weightedTrigSumLHSPoly_def, weightedTrigSumRHSPoly_def, huniv_ball]
    have hzero_lhs : ∑ ξ : DualTorus A hA,
        (∑ i : Fin 0, MvPolynomial.C (cosTwoPi ξ i) * MvPolynomial.X i) ^ (m + 1) = 0 := by
      simp [Finset.univ_eq_empty]
    have hsimp_empty : simplexTuple 0 (((((m + 1 : ℕ) : ℚ) -
        (Combinatorics.Grid.intL1Norm (0 : Matrix.intLatticeSubgroup A).1 : ℚ)) / 2)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hm := (mem_simplexTuple_half_sub_iff (d := 0) (n := m + 1)
        (x := (0 : Matrix.intLatticeSubgroup A).1) (y := y)).mp hy
      simp only [AddSubgroup.coe_zero, Combinatorics.Grid.intL1Norm_zero, Finset.univ_eq_empty,
        Finset.sum_empty, mul_zero, add_zero] at hm
      omega
    rw [hzero_lhs, Finset.sum_singleton, hsimp_empty, Finset.sum_empty, mul_zero]

/-- Identity of multivariate polynomials in $\mathbb{R}[X_1, \dots, X_d]$ equating both sides of
the weighted trigonometric summation formula for all $d \in \mathbb{N}$ and $n \in \mathbb{N}$. -/
theorem weightedTrigSumPoly_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (n : ℕ) :
    weightedTrigSumLHSPoly A hA n = weightedTrigSumRHSPoly A n := by
  cases d with
  | zero => exact weightedTrigSumPoly_eq_zero_dim A hA n
  | succ d' =>
    refine mvPolynomial_eq_of_eval_nat_add_one _ _ fun k ↦ ?_
    rw [eval_weightedTrigSumLHSPoly, eval_weightedTrigSumRHSPoly]
    exact weightedTrigSum_eq_nat_of_pos_dim_pos_weight (Nat.succ_pos d') A hA
      (fun i ↦ (k i : ℝ) + 1) (fun i ↦ by positivity) n

/-- Weighted trigonometric summation formula for all dimensions $d \in \mathbb{N}$, nonsingular
integer matrices $A \in M_d(\mathbb{Z})$, arbitrary weights $w \in \mathbb{R}^d$, and
exponents $n \in \mathbb{N}$. -/
theorem weightedTrigSum_eq_nat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (w : Fin d → ℝ) (n : ℕ) :
    ∑ ξ : DualTorus A hA, (∑ i : Fin d, w i * cosTwoPi ξ i) ^ n =
      ((A.det.natAbs : ℝ) / 2 ^ n) *
        ∑' x : Matrix.intLatticeSubgroup A,
          ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
              tupleFactorial y : ℕ) : ℝ)) *
              tuplePow w (intAbsTuple x.1 + 2 • y) := by
  have heval := congrArg (MvPolynomial.eval w) (weightedTrigSumPoly_eq A hA n)
  rwa [eval_weightedTrigSumLHSPoly, eval_weightedTrigSumRHSPoly] at heval

/-- Weighted trigonometric summation formula for all dimensions $d \in \mathbb{N}$, nonsingular
integer matrices $A \in M_d(\mathbb{Z})$, arbitrary weights $w \in \mathbb{R}^d$, and
integers $n \ge 1$:
$$\sum_{\xi \in T_A^*} \langle w, \cos(2\pi \xi) \rangle^n =
\frac{|\det A|}{2^n} \sum_{x \in A\mathbb{Z}^d}
\sum_{y \in \mathscr{P}(\frac{n-|x|}{2}, d)}
\frac{n!}{(\mathrm{abs}(x)+y)!y!} w^{\mathrm{abs}(x)+2y}.$$ -/
theorem weightedTrigSum_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (w : Fin d → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ ξ : DualTorus A hA, (∑ i : Fin d, w i * cosTwoPi ξ i) ^ n =
      ((A.det.natAbs : ℝ) / 2 ^ n) *
        ∑' x : Matrix.intLatticeSubgroup A,
          ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
              tupleFactorial y : ℕ) : ℝ)) *
              tuplePow w (intAbsTuple x.1 + 2 • y) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m => exact weightedTrigSum_eq_nat A hA w (m + 1)

/-- Finite-sum form of the weighted trigonometric summation formula restricted to
`latticeBall A n`. -/
theorem weightedTrigSum_eq_finset {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (w : Fin d → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ ξ : DualTorus A hA, (∑ i : Fin d, w i * cosTwoPi ξ i) ^ n =
      ((A.det.natAbs : ℝ) / 2 ^ n) *
        ∑ x ∈ latticeBall A n,
          ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
              tupleFactorial y : ℕ) : ℝ)) *
              tuplePow w (intAbsTuple x.1 + 2 • y) := by
  rw [weightedTrigSum_eq A hA w n hn, tsum_weightedTrigSum_rhs_eq_sum_latticeBall]

end MainTheorem

/-! ### Unweighted and Unimodular Multinomial Specializations -/

section Remarks

/-- Specialization to unit weights $w = (1, \dots, 1)$, recovering the unweighted
trigonometric summation formula of Grigor'yan, Lin, and Yau (2022). -/
theorem weightedTrigSum_unweighted {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) :
    ∑ ξ : DualTorus A hA, (∑ i : Fin d, cosTwoPi ξ i) ^ n =
      ((A.det.natAbs : ℝ) / 2 ^ n) *
        ∑' x : Matrix.intLatticeSubgroup A,
          ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
              tupleFactorial y : ℕ) : ℝ)) := by
  have h := weightedTrigSum_eq A hA (fun _ ↦ 1) n hn
  simpa [tuplePow_def] using h

/-- When $|\det A| = 1$, every element of the dual torus $T_A^*$ is zero ($T_A^* = \{0\}$). -/
theorem dualTorus_eq_zero_of_det_natAbs_eq_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (hdet : A.det.natAbs = 1) (ξ : DualTorus A hA) : ξ = 0 := by
  have hcard : Fintype.card (DualTorus A hA) = 1 := by
    rw [card_dualTorus A hA, hdet]
  have hsub : Subsingleton (DualTorus A hA) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  exact hsub.elim ξ 0

/-- Coordinatewise cosine at $0 \in T_A^*$ equals $1$. -/
@[simp, grind =]
theorem cosTwoPi_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) (i : Fin d) :
    cosTwoPi (hA := hA) 0 i = 1 := by
  change cosTwoPi (hA := hA) (QuotientAddGroup.mk (0 : dualLatticeSubgroup A)) i = 1
  rw [cosTwoPi_mk]
  simp

/-- When $|\det A| = 1$, $T_A^* = \{0\}$ and the trigonometric power sum simplifies to
$(w_1 + \cdots + w_d)^n$. -/
theorem weightedTrigSum_lhs_of_det_natAbs_eq_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (hdet : A.det.natAbs = 1) (w : Fin d → ℝ) (n : ℕ) :
    ∑ ξ : DualTorus A hA, (∑ i : Fin d, w i * cosTwoPi ξ i) ^ n = (∑ i : Fin d, w i) ^ n := by
  have huniv : (Finset.univ : Finset (DualTorus A hA)) = {0} := by
    ext ξ
    simp [dualTorus_eq_zero_of_det_natAbs_eq_one A hA hdet ξ]
  rw [huniv, Finset.sum_singleton]
  simp

/-- Multinomial theorem in multi-index simplex form:
$(w_1 + \cdots + w_d)^n = \sum_{m \in \mathscr{P}(n, d)} \frac{n!}{m!} w^m$. -/
theorem multinomial_eq_simplexTuple {d : ℕ} (w : Fin d → ℝ) (n : ℕ) :
    (∑ i : Fin d, w i) ^ n =
      ∑ m ∈ simplexTuple d n, ((n ! : ℝ) / (tupleFactorial m : ℝ)) * tuplePow w m := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin d)) n = simplexTuple d (n : ℚ) := by
    ext m
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      mem_simplexTuple_iff, Nat.cast_inj]
  rw [hpi]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsum_m : ∑ i : Fin d, m i = n := by
    have hq := (mem_simplexTuple_iff (d := d) (q := (n : ℚ)) (y := m)).mp hm
    exact Nat.cast_injective hq
  have hspec : (tupleFactorial m : ℝ) * (Nat.multinomial Finset.univ m : ℝ) = (n ! : ℝ) := by
    have hs := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin d))) (f := m)
    rw [hsum_m, ← tupleFactorial_def] at hs
    exact_mod_cast hs
  have hfac_ne : (tupleFactorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (tupleFactorial_ne_zero m)
  have hcoeff : (Nat.multinomial Finset.univ m : ℝ) = (n ! : ℝ) / (tupleFactorial m : ℝ) := by
    field_simp
    linarith
  rw [hcoeff, ← tuplePow_def]

/-- When $|\det A| = 1$, the lattice multi-index sum reduces to the multinomial expansion
$\sum_{m \in \mathscr{P}(n, d)} \frac{n!}{m!} w^m$. -/
theorem weightedTrigSum_rhs_of_det_natAbs_eq_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (hdet : A.det.natAbs = 1) (w : Fin d → ℝ) (n : ℕ) :
    ((A.det.natAbs : ℝ) / 2 ^ n) *
        ∑' x : Matrix.intLatticeSubgroup A,
          ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
            ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
              tupleFactorial y : ℕ) : ℝ)) *
              tuplePow w (intAbsTuple x.1 + 2 • y) =
      ∑ m ∈ simplexTuple d n, ((n ! : ℝ) / (tupleFactorial m : ℝ)) * tuplePow w m := by
  rw [← weightedTrigSum_eq_nat A hA w n, weightedTrigSum_lhs_of_det_natAbs_eq_one A hA hdet w n,
    multinomial_eq_simplexTuple w n]

end Remarks

/-! ### Monomial Cosine Summation Formula -/

section CorollaryMain

/-- Explicit `Fintype` instance on $\{(x, y) \in A\mathbb{Z}^d \times \mathbb{N}^d \mid
\mathrm{abs}(x) + 2y = m\}$. -/
noncomputable instance instFintypeAbsAddTwoEq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (m : Fin d → ℕ) :
    Fintype {p : Matrix.intLatticeSubgroup A × (Fin d → ℕ) //
      intAbsTuple p.1.1 + 2 • p.2 = m} := by
  classical
  let latticeBox : Finset (Matrix.intLatticeSubgroup A) :=
    (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (-(m i : ℤ)) (m i : ℤ)).preimage
      Subtype.val Subtype.val_injective.injOn
  let natBox : Finset (Fin d → ℕ) := Fintype.piFinset fun i : Fin d ↦ Finset.Iic (m i)
  refine Fintype.subtype
    ((latticeBox ×ˢ natBox).filter fun p ↦ intAbsTuple p.1.1 + 2 • p.2 = m)
    fun p ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product, latticeBox, natBox, Finset.mem_preimage,
    Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_Iic, and_iff_right_iff_imp]
  intro hp
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := congrFun hp i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intAbsTuple_apply] at hi
    omega
  · have hi := congrFun hp i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intAbsTuple_apply] at hi
    omega

private lemma coeff_weightedTrigSumLHSPoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.det ≠ 0) (m : Fin d → ℕ) :
    (weightedTrigSumLHSPoly A hA (∑ i : Fin d, m i)).coeff
        (Finsupp.equivFunOnFinite.symm m) =
      (((∑ i : Fin d, m i)! : ℝ) / (tupleFactorial m : ℝ)) *
        ∑ ξ : DualTorus A hA, tuplePow (cosTwoPi ξ) m := by
  classical
  let α : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm m
  have hα_apply : ∀ i : Fin d, α i = m i := fun i ↦ rfl
  have hα_sum : α.sum (fun _ k ↦ k) = ∑ i : Fin d, m i := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  have hsmul : ∀ ξ : DualTorus A hA,
      (∑ i : Fin d, MvPolynomial.C (cosTwoPi ξ i) * MvPolynomial.X i) =
        ∑ i : Fin d, cosTwoPi ξ i • (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) := by
    intro ξ
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul]
  rw [weightedTrigSumLHSPoly_def, MvPolynomial.coeff_sum]
  have hfac_ne : (tupleFactorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (tupleFactorial_ne_zero m)
  have hmult : (α.multinomial : ℝ) = ((∑ i : Fin d, m i)! : ℝ) / (tupleFactorial m : ℝ) := by
    have hm_eq : α.multinomial = Nat.multinomial Finset.univ m := by
      rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
      exact Nat.multinomial_congr fun i _ ↦ rfl
    have hspec := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin d))) (f := m)
    rw [← hm_eq, ← tupleFactorial_def] at hspec
    have hspecR : (tupleFactorial m : ℝ) * (α.multinomial : ℝ) = ((∑ i : Fin d, m i)! : ℝ) := by
      exact_mod_cast hspec
    field_simp
    linarith
  have hterm : ∀ ξ : DualTorus A hA,
      ((∑ i : Fin d, MvPolynomial.C (cosTwoPi ξ i) * MvPolynomial.X i) ^
          ∑ i : Fin d, m i).coeff α =
        (((∑ i : Fin d, m i)! : ℝ) / (tupleFactorial m : ℝ)) * tuplePow (cosTwoPi ξ) m := by
    intro ξ
    rw [hsmul ξ, MvPolynomial.coeff_linearCombination_X_pow_of_fintype,
      ite_eq_left hα_sum, hmult]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), tuplePow_def]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hα_apply]
  calc
    ∑ ξ : DualTorus A hA,
        ((∑ i : Fin d, MvPolynomial.C (cosTwoPi ξ i) * MvPolynomial.X i) ^
          ∑ i : Fin d, m i).coeff (Finsupp.equivFunOnFinite.symm m) =
        ∑ ξ : DualTorus A hA,
          (((∑ i : Fin d, m i)! : ℝ) / (tupleFactorial m : ℝ)) * tuplePow (cosTwoPi ξ) m :=
      Finset.sum_congr rfl fun ξ _ ↦ hterm ξ
    _ = (((∑ i : Fin d, m i)! : ℝ) / (tupleFactorial m : ℝ)) *
          ∑ ξ : DualTorus A hA, tuplePow (cosTwoPi ξ) m := by
      rw [← Finset.mul_sum]

private lemma tuplePow_X_eq_monomial {d : ℕ} (e : Fin d → ℕ) :
    tuplePow (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℝ) e =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) (1 : ℝ) := by
  rw [tuplePow_def, MvPolynomial.prod_X_pow (R := ℝ) e (Finset.univ : Finset (Fin d))]
  have hind : Finsupp.indicator (Finset.univ : Finset (Fin d)) (fun i _ ↦ e i) =
      Finsupp.equivFunOnFinite.symm e := by
    ext i
    simp
  rw [hind]

private lemma coeff_weightedTrigSumRHSPoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (m : Fin d → ℕ) :
    (weightedTrigSumRHSPoly A (∑ i : Fin d, m i)).coeff
        (Finsupp.equivFunOnFinite.symm m) =
      (((∑ i : Fin d, m i)! : ℝ) / (tupleFactorial m : ℝ)) *
        (((A.det.natAbs : ℝ) / 2 ^ (∑ i : Fin d, m i)) *
          ∑ p : {p : Matrix.intLatticeSubgroup A × (Fin d → ℕ) //
              intAbsTuple p.1.1 + 2 • p.2 = m},
            ((tupleFactorial m : ℝ) / ((tupleFactorial (intAbsTuple p.1.1.1 + p.1.2) *
              tupleFactorial p.1.2 : ℕ) : ℝ))) := by
  classical
  let n : ℕ := ∑ i : Fin d, m i
  let α : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm m
  rw [weightedTrigSumRHSPoly_def, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  have hsum_coeff :
      (∑ x ∈ latticeBall A n,
        (∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
          MvPolynomial.C ((n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
            tupleFactorial y : ℕ) : ℝ)) *
            tuplePow MvPolynomial.X (intAbsTuple x.1 + 2 • y)).coeff α) =
        ∑ x ∈ latticeBall A n,
          ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
            if intAbsTuple x.1 + 2 • y = m then
              (n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
                tupleFactorial y : ℕ) : ℝ)
            else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, tuplePow_X_eq_monomial, MvPolynomial.coeff_monomial]
    have hinj : (Finsupp.equivFunOnFinite.symm (intAbsTuple x.1 + 2 • y) = α) ↔
        intAbsTuple x.1 + 2 • y = m :=
      Finsupp.equivFunOnFinite.symm.injective.eq_iff
    by_cases heq : intAbsTuple x.1 + 2 • y = m
    · rw [ite_eq_left heq, ite_eq_left (hinj.mpr heq), mul_one]
    · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq (hinj.mp h)), mul_zero]
  rw [hsum_coeff]
  let e := Equiv.sigmaEquivProd (Matrix.intLatticeSubgroup A) (Fin d → ℕ)
  let S : Finset (Matrix.intLatticeSubgroup A × (Fin d → ℕ)) :=
    ((latticeBall A n).sigma fun x ↦
      simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2)).map e.toEmbedding
  have hsigma :
      (∑ x ∈ latticeBall A n,
        ∑ y ∈ simplexTuple d (((n : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
          if intAbsTuple x.1 + 2 • y = m then
            (n ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) * tupleFactorial y : ℕ) : ℝ)
          else 0) =
        ∑ p ∈ S.filter (fun p ↦ intAbsTuple p.1.1 + 2 • p.2 = m),
          (n ! : ℝ) / ((tupleFactorial (intAbsTuple p.1.1 + p.2) *
            tupleFactorial p.2 : ℕ) : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_map, Finset.sum_sigma']
    rfl
  rw [hsigma]
  have hequiv :
      (∑ p ∈ S.filter (fun p ↦ intAbsTuple p.1.1 + 2 • p.2 = m),
        (n ! : ℝ) / ((tupleFactorial (intAbsTuple p.1.1 + p.2) * tupleFactorial p.2 : ℕ) : ℝ)) =
        ∑ p : {p : Matrix.intLatticeSubgroup A × (Fin d → ℕ) //
            intAbsTuple p.1.1 + 2 • p.2 = m},
          (n ! : ℝ) / ((tupleFactorial (intAbsTuple p.1.1.1 + p.1.2) *
            tupleFactorial p.1.2 : ℕ) : ℝ) := by
    have hmem : ∀ p : Matrix.intLatticeSubgroup A × (Fin d → ℕ),
        p ∈ S.filter (fun p ↦ intAbsTuple p.1.1 + 2 • p.2 = m) ↔
          intAbsTuple p.1.1 + 2 • p.2 = m := by
      intro p
      simp only [Finset.mem_filter, S, Finset.mem_map, Finset.mem_sigma, Equiv.coe_toEmbedding,
        and_iff_right_iff_imp]
      intro hp
      have hsum_xy : Combinatorics.Grid.intL1Norm p.1.1 + 2 * (∑ i : Fin d, p.2 i) = n := by
        have hcoord : ∑ i : Fin d, (intAbsTuple p.1.1 i + 2 * p.2 i) = n := by
          calc
            ∑ i : Fin d, (intAbsTuple p.1.1 i + 2 * p.2 i) = ∑ i : Fin d, m i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hi := congrFun hp i
              simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
            _ = n := rfl
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_intAbsTuple] at hcoord
        exact hcoord
      have hy : p.2 ∈ simplexTuple d
          (((n : ℚ) - (Combinatorics.Grid.intL1Norm p.1.1 : ℚ)) / 2) :=
        (mem_simplexTuple_half_sub_iff (d := d) (n := n) (x := p.1.1) (y := p.2)).mpr hsum_xy
      exact ⟨⟨p.1, p.2⟩, ⟨mem_latticeBall_of_mem_simplexTuple hy, hy⟩, rfl⟩
    rw [← Finset.sum_coe_sort (S.filter fun p ↦ intAbsTuple p.1.1 + 2 • p.2 = m)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight hmem) _ _ fun _ ↦ rfl
  rw [hequiv]
  have hfac_ne : (tupleFactorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (tupleFactorial_ne_zero m)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [n]
  field_simp

/-- Monomial cosine summation identity on the dual discrete torus $T_A^*$: for every dimension
$d \in \mathbb{N}$, nonsingular integer matrix $A \in M_d(\mathbb{Z})$, and multi-index
$m \in \mathbb{N}^d$,
$$\sum_{\xi \in T_A^*} [\cos(2\pi \xi)]^m = \frac{|\det A|}{2^{|m|}}
\sum_{\substack{x \in A\mathbb{Z}^d,\; y \in \mathbb{N}^d \\ \mathrm{abs}(x) + 2y = m}}
\frac{m!}{(\mathrm{abs}(x)+y)!y!}.$$ -/
theorem sum_cosTwoPi_pow_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (m : Fin d → ℕ) :
    ∑ ξ : DualTorus A hA, tuplePow (cosTwoPi ξ) m =
      ((A.det.natAbs : ℝ) / 2 ^ (∑ i : Fin d, m i)) *
        ∑ p : {p : Matrix.intLatticeSubgroup A × (Fin d → ℕ) //
            intAbsTuple p.1.1 + 2 • p.2 = m},
          ((tupleFactorial m : ℝ) / ((tupleFactorial (intAbsTuple p.1.1.1 + p.1.2) *
            tupleFactorial p.1.2 : ℕ) : ℝ)) := by
  have hpoly := congrArg
    (fun P : MvPolynomial (Fin d) ℝ ↦ P.coeff (Finsupp.equivFunOnFinite.symm m))
    (weightedTrigSumPoly_eq A hA (∑ i : Fin d, m i))
  rw [coeff_weightedTrigSumLHSPoly, coeff_weightedTrigSumRHSPoly] at hpoly
  have hfac_ne : (((∑ i : Fin d, m i)! : ℝ) / (tupleFactorial m : ℝ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (tupleFactorial_ne_zero m))
  exact mul_left_cancel₀ hfac_ne hpoly

end CorollaryMain

/-! ### Non-Vacuity Witness on a Non-Diagonal 2D Weighted Torus with Signed Weights -/

section ExampleWitness

/-- Concrete nonsingular non-diagonal $2 \times 2$ integer matrix $A = \begin{pmatrix} 2 & 1 \\
0 & 3 \end{pmatrix}$ with $|\det A| = 6$. -/
@[expose] def exampleMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 2
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 3

/-- Nonsingularity of `exampleMatrix` ($\det A = 6 \neq 0$). -/
theorem exampleMatrix_det_ne_zero : exampleMatrix.det ≠ 0 := by
  decide

/-- Determinant magnitude $|\det A| = 6$ for `exampleMatrix`. -/
theorem exampleMatrix_det_natAbs : exampleMatrix.det.natAbs = 6 := by
  decide

/-- Signed real weights $w = (1, -2) \in \mathbb{R}^2$ demonstrating the summation formula
outside the positive-weight cone. -/
@[expose] def exampleWeights : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -2

/-- Multi-index $(2, 0) \in \mathbb{N}^2$ for the sample monomial cosine identity. -/
@[expose] def exampleMultiIndex : Fin 2 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0

/-- Instantiation of `weightedTrigSum_eq` on `exampleMatrix`, signed weights `exampleWeights`,
and $n = 2$. -/
theorem example_weightedTrigSum_2d :
    ∑ ξ : DualTorus exampleMatrix exampleMatrix_det_ne_zero,
        (∑ i : Fin 2, exampleWeights i * cosTwoPi ξ i) ^ 2 =
      ((exampleMatrix.det.natAbs : ℝ) / 2 ^ 2) *
        ∑' x : Matrix.intLatticeSubgroup exampleMatrix,
          ∑ y ∈ simplexTuple 2 (((2 : ℚ) - (Combinatorics.Grid.intL1Norm x.1 : ℚ)) / 2),
            ((2 ! : ℝ) / ((tupleFactorial (intAbsTuple x.1 + y) *
              tupleFactorial y : ℕ) : ℝ)) *
              tuplePow exampleWeights (intAbsTuple x.1 + 2 • y) :=
  weightedTrigSum_eq exampleMatrix exampleMatrix_det_ne_zero exampleWeights 2 (by decide)

/-- Instantiation of `sum_cosTwoPi_pow_eq` on `exampleMatrix` and `exampleMultiIndex`. -/
theorem example_cosTwoPi_pow_2d :
    ∑ ξ : DualTorus exampleMatrix exampleMatrix_det_ne_zero,
        tuplePow (cosTwoPi ξ) exampleMultiIndex =
      ((exampleMatrix.det.natAbs : ℝ) / 2 ^ (∑ i : Fin 2, exampleMultiIndex i)) *
        ∑ p : {p : Matrix.intLatticeSubgroup exampleMatrix × (Fin 2 → ℕ) //
            intAbsTuple p.1.1 + 2 • p.2 = exampleMultiIndex},
          ((tupleFactorial exampleMultiIndex : ℝ) /
            ((tupleFactorial (intAbsTuple p.1.1.1 + p.1.2) * tupleFactorial p.1.2 : ℕ) : ℝ)) :=
  sum_cosTwoPi_pow_eq exampleMatrix exampleMatrix_det_ne_zero exampleMultiIndex

end ExampleWitness

end Papers.arxiv_2604_23302

end
