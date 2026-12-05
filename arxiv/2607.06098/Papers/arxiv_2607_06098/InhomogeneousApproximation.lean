module

/-
Source paper attribution (adapted work):
* Title: "Small sums of roots of unity"
* Author: Alexandros Kalogirou
* Source: arXiv:2607.06098 (v1), https://arxiv.org/abs/2607.06098v1
* Copyright © 2026 Alexandros Kalogirou.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
* Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
* Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation
  derived from the source preprint above.
* Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement
  by the original author or licensor.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Inhomogeneous Diophantine Transference and Badly Approximable Planar Pairs

This module formalizes the inhomogeneous Diophantine approximation tools and planar simultaneous
approximation input from Section 2 of Alexandros Kalogirou, *Small sums of roots of unity*
(`arXiv:2607.06098v1`), proved under standard Lean axioms:

- **Vector integer-lattice distance (`distIntVec`)**: the $L^\infty$ distance
  $\|\vec{x}\| = \inf_{\vec{y} \in \mathbb{Z}^n} |\vec{x} - \vec{y}|$ from $\vec{x} \in
  \mathbb{R}^n$ to $\mathbb{Z}^n$, its attainment at coordinatewise nearest integers `round (x i)`,
  and threshold equivalences with `Real.distInt`.
- **Matrix column and row linear forms (`colForm`, `colFormDist`, `rowForm`)**
  and the **Bugeaud–Laurent constant (`bugeaudLaurentConst`)**
  $\kappa = 2^{1 - m - n} ((m + n)!)^2$.
- **Bugeaud–Laurent inhomogeneous Diophantine transference
  (`exists_int_rowForm_distInt_le_of_colFormDist_ge`,
  `exists_int_forall_distInt_rowForm_sub_le_of_colFormDist_ge`)**: uniform solvability of
  $\max_{1 \le i \le n} \|L_i(\vec{x}) - \theta_i\| \le \kappa Y^{-1}$ with $|\vec{x}| \le X$ from
  the homogeneous column lower bound $M(\vec{y}) \ge \kappa X^{-1}$ for $0 \neq \vec{y} \in
  \mathbb{Z}^n$ with $|\vec{y}| \le Y$, proved via Minkowski's second theorem on the unit
  $L^\infty$-cube and $L^1$-cross-polytope together with Jarník's covering-radius inequality.
- **Density of badly approximable pairs in open balls of $\mathbb{R}^2$
  (`exists_mem_ball_badlyApproximablePair_euclidean`,
  `exists_mem_ball_badlyApproximablePair`)**: existence in every open ball of $\mathbb{R}^2$
  of a pair $(t_0, t_1)$ and $c > 0$ such that
  $\max(\|t_0 y\|, \|t_1 y\|) \ge c Y^{-1/2}$ for all $Y > 0$ and $0 \neq y \in \mathbb{Z}$ with
  $|y| \le Y$, proved via rational translates of $(2^{1/3}, 2^{2/3})$, Perron's cubic norm form on
  $\mathbb{Q}(2^{1/3})$, and modular pigeonhole transference.

## Main declarations

- `distIntVec`, `isLeast_distIntVec`, `distIntVec_eq_norm_sub_round`,
  `distIntVec_le_iff`, `le_distIntVec_iff`: vector distance to $\mathbb{Z}^n$ and
  coordinatewise characterizations.
- `colForm`, `colFormDist`, `colFormDist_eq_sup_colForm`, `rowForm`,
  `bugeaudLaurentConst`: matrix column/row linear forms and transference constant.
- `exists_int_rowForm_distInt_le_of_colFormDist_ge`,
  `exists_int_forall_distInt_rowForm_sub_le_of_colFormDist_ge`: Bugeaud–Laurent
  inhomogeneous Diophantine transference.
- `exists_mem_ball_badlyApproximablePair_euclidean`,
  `exists_mem_ball_badlyApproximablePair`: badly approximable pairs in every open ball of
  $\mathbb{R}^2$.

## Source correspondence

- `arXiv:2607.06098v1`, Section 2 (pp. 2–3): `distIntVec`, `colForm`,
  `colFormDist`, `rowForm`, `bugeaudLaurentConst`.
- `arXiv:2607.06098v1`, Section 2, Lemma 1:
  `exists_int_rowForm_distInt_le_of_colFormDist_ge`,
  `exists_int_forall_distInt_rowForm_sub_le_of_colFormDist_ge`.
- `arXiv:2607.06098v1`, Section 2, Proposition 1:
  `exists_mem_ball_badlyApproximablePair_euclidean`,
  `exists_mem_ball_badlyApproximablePair`.
-/

public section

open Module MeasureTheory Set Submodule
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2607_06098

/-! ### Vector Distance to the Integer Lattice -/

/-- The $L^\infty$ distance $\|\vec{x}\| = \inf_{\vec{y} \in \mathbb{Z}^n} |\vec{x} - \vec{y}|$
from a vector $\vec{x} \in \mathbb{R}^n$ to the integer lattice $\mathbb{Z}^n$. -/
noncomputable def distIntVec {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sInf (Set.range fun y : Fin n → ℤ ↦ ‖x - fun i ↦ (y i : ℝ)‖)

/-- Definitional unfolding of `distIntVec`. -/
theorem distIntVec_def {n : ℕ} (x : Fin n → ℝ) :
    distIntVec x = sInf (Set.range fun y : Fin n → ℤ ↦ ‖x - fun i ↦ (y i : ℝ)‖) := by rfl

/-- The set of $L^\infty$ distances from `x : Fin n → ℝ` to integer vectors `y : Fin n → ℤ` is
bounded below. -/
theorem bddBelow_range_norm_sub_intCast {n : ℕ} (x : Fin n → ℝ) :
    BddBelow (Set.range fun y : Fin n → ℤ ↦ ‖x - fun i ↦ (y i : ℝ)‖) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩

private lemma isLeast_range_norm_sub_round {n : ℕ} (x : Fin n → ℝ) :
    IsLeast (Set.range fun y : Fin n → ℤ ↦ ‖x - fun i ↦ (y i : ℝ)‖)
      ‖fun i ↦ x i - (round (x i) : ℝ)‖ := by
  refine ⟨⟨fun i ↦ round (x i), rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  calc ‖x i - (round (x i) : ℝ)‖
      = Real.distInt (x i) := by rw [Real.norm_eq_abs, Real.distInt_def]
    _ ≤ |x i - (y i : ℝ)| := Real.distInt_le_abs_sub_int (x i) (y i)
    _ = ‖(x - fun j ↦ (y j : ℝ)) i‖ := by rw [Pi.sub_apply, Real.norm_eq_abs]
    _ ≤ ‖x - fun j ↦ (y j : ℝ)‖ := norm_le_pi_norm (x - fun j ↦ (y j : ℝ)) i

/-- Coordinatewise `round` attains the infimum defining `distIntVec`. -/
theorem distIntVec_eq_norm_sub_round {n : ℕ} (x : Fin n → ℝ) :
    distIntVec x = ‖fun i ↦ x i - (round (x i) : ℝ)‖ :=
  (isLeast_range_norm_sub_round x).csInf_eq

/-- The infimum defining `distIntVec x` is attained by an integer vector in $\mathbb{Z}^n$. -/
theorem isLeast_distIntVec {n : ℕ} (x : Fin n → ℝ) :
    IsLeast (Set.range fun y : Fin n → ℤ ↦ ‖x - fun i ↦ (y i : ℝ)‖) (distIntVec x) := by
  rw [distIntVec_eq_norm_sub_round]; exact isLeast_range_norm_sub_round x

/-- Nonnegativity of `distIntVec`. -/
theorem distIntVec_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ distIntVec x := by
  rw [distIntVec_eq_norm_sub_round]; exact norm_nonneg _

/-- Every vector `x : Fin n → ℝ` lies within $L^\infty$ distance $1/2$ of $\mathbb{Z}^n$. -/
theorem distIntVec_le_half {n : ℕ} (x : Fin n → ℝ) : distIntVec x ≤ 1 / 2 := by
  rw [distIntVec_eq_norm_sub_round, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i; rw [Real.norm_eq_abs, ← Real.distInt_def]; exact Real.distInt_le_half (x i)

/-- Every coordinate's nearest-integer distance is bounded above by `distIntVec x`. -/
theorem distInt_le_distIntVec {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Real.distInt (x i) ≤ distIntVec x := by
  rw [distIntVec_eq_norm_sub_round, Real.distInt_def, ← Real.norm_eq_abs]
  exact norm_le_pi_norm (fun j ↦ x j - (round (x j) : ℝ)) i

/-- For every integer vector `y : Fin n → ℤ`, `distIntVec x ≤ ‖x - y‖`. -/
theorem distIntVec_le_norm_sub_intCast {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℤ) :
    distIntVec x ≤ ‖x - fun i ↦ (y i : ℝ)‖ :=
  (isLeast_distIntVec x).2 ⟨y, rfl⟩

/-- At the zero vector, `distIntVec` vanishes. -/
@[simp, grind =]
theorem distIntVec_zero {n : ℕ} : distIntVec (0 : Fin n → ℝ) = 0 := by
  rw [distIntVec_eq_norm_sub_round]
  simp only [Pi.zero_apply, round_zero, Int.cast_zero, sub_zero]
  exact norm_zero

/-- Negation symmetry $\|\!-\!\vec{x}\| = \|\vec{x}\|$ of `distIntVec`. -/
@[simp, grind =]
theorem distIntVec_neg {n : ℕ} (x : Fin n → ℝ) : distIntVec (-x) = distIntVec x := by
  refine le_antisymm ?_ ?_
  · rw [distIntVec_eq_norm_sub_round (-x), pi_norm_le_iff_of_nonneg (distIntVec_nonneg x)]
    intro i; rw [Real.norm_eq_abs, ← Real.distInt_def, Pi.neg_apply, Real.distInt_neg]
    exact distInt_le_distIntVec x i
  · rw [distIntVec_eq_norm_sub_round x, pi_norm_le_iff_of_nonneg (distIntVec_nonneg (-x))]
    intro i; rw [Real.norm_eq_abs, ← Real.distInt_def, ← Real.distInt_neg (x i)]
    exact distInt_le_distIntVec (-x) i

/-- Upper threshold characterization of `distIntVec`: for $B \ge 0$, $\|\vec{x}\| \le B$ if
and only if $\|x_i\| \le B$ for every coordinate $i$. -/
theorem distIntVec_le_iff {n : ℕ} {x : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    distIntVec x ≤ B ↔ ∀ i : Fin n, Real.distInt (x i) ≤ B := by
  rw [distIntVec_eq_norm_sub_round, pi_norm_le_iff_of_nonneg hB]
  exact forall_congr' fun i ↦ by rw [Real.norm_eq_abs, Real.distInt_def]

/-- Lower threshold characterization of `distIntVec` in positive dimension $n \ge 1$:
$B \le \|\vec{x}\|$ if and only if $B \le \|x_i\|$ for some coordinate $i$. -/
theorem le_distIntVec_iff {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} {B : ℝ} :
    B ≤ distIntVec x ↔ ∃ i : Fin n, B ≤ Real.distInt (x i) := by
  refine ⟨fun hB ↦ ?_, fun ⟨i, hi⟩ ↦ hi.trans (distInt_le_distIntVec x i)⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ Real.distInt (x i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hle : distIntVec x ≤ Real.distInt (x i₀) :=
    (distIntVec_le_iff (Real.distInt_nonneg (x i₀))).2 fun i ↦ hi₀ i (Finset.mem_univ i)
  exact ⟨i₀, hB.trans hle⟩

/-! ### Column and Row Linear Forms and the Bugeaud–Laurent Transference Theorem -/

/-- The $j$-th column linear form $M_j(\vec{y}) = \sum_{i=1}^n a_{i,j} y_i$ of an $n \times m$ real
matrix $A$. -/
def colForm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, A i j * y i

/-- Definitional unfolding of `colForm`. -/
theorem colForm_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (y : Fin n → ℝ) :
    colForm A j y = ∑ i : Fin n, A i j * y i := by rfl

/-- Evaluation of `colForm` as a finite sum over rows. -/
@[simp, grind =]
theorem colForm_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (y : Fin n → ℝ) :
    colForm A j y = ∑ i : Fin n, A i j * y i := by rfl

private lemma mulVec_transpose_eq_colForm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (j : Fin m) :
    (A.transpose.mulVec y) j = colForm A j y := by
  simp [Matrix.mulVec, dotProduct]

/-- The maximum nearest-integer distance $M(\vec{y}) = \|A^T \vec{y}\|$ of the column linear forms
of an $n \times m$ real matrix $A$ evaluated at $\vec{y} \in \mathbb{R}^n$. -/
noncomputable def colFormDist {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) : ℝ :=
  distIntVec (A.transpose.mulVec y)

/-- Definitional unfolding of `colFormDist`. -/
theorem colFormDist_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) :
    colFormDist A y = distIntVec (A.transpose.mulVec y) := by rfl

/-- For $m \ge 1$, `colFormDist A y` equals $\max_{1 \le j \le m} \|M_j(\vec{y})\|$. -/
theorem colFormDist_eq_sup_colForm {n m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) :
    colFormDist A y =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun j ↦ Real.distInt (colForm A j y) := by
  rw [colFormDist_def]
  have hnonneg : 0 ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      fun j ↦ Real.distInt (colForm A j y) :=
    (Real.distInt_nonneg _).trans
      (Finset.le_sup' (fun j ↦ Real.distInt (colForm A j y)) (Finset.mem_univ ⟨0, hm⟩))
  refine le_antisymm ?_ ?_
  · rw [distIntVec_le_iff hnonneg]
    intro j; rw [mulVec_transpose_eq_colForm]
    exact Finset.le_sup' (fun k ↦ Real.distInt (colForm A k y)) (Finset.mem_univ j)
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [← mulVec_transpose_eq_colForm]; exact distInt_le_distIntVec (A.transpose.mulVec y) j

/-- The $i$-th row linear form $L_i(\vec{x}) = \sum_{j=1}^m a_{i,j} x_j$ of an $n \times m$ real
matrix $A$. -/
def rowForm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (x : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, A i j * x j

/-- Definitional unfolding of `rowForm`. -/
theorem rowForm_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (x : Fin m → ℝ) :
    rowForm A i x = ∑ j : Fin m, A i j * x j := by rfl

/-- Evaluation of `rowForm` as a finite sum over columns. -/
@[simp, grind =]
theorem rowForm_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (x : Fin m → ℝ) :
    rowForm A i x = ∑ j : Fin m, A i j * x j := by rfl

/-- The Bugeaud–Laurent inhomogeneous transference constant
$\kappa(m, n) = 2^{1 - m - n} ((m + n)!)^2$. -/
noncomputable def bugeaudLaurentConst (m n : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 - (m : ℤ) - (n : ℤ)) * (((m + n).factorial : ℝ) ^ 2)

/-- Definitional unfolding of `Matrix.bugeaudLaurentConst`. -/
theorem bugeaudLaurentConst_def (m n : ℕ) :
    bugeaudLaurentConst m n =
      (2 : ℝ) ^ (1 - (m : ℤ) - (n : ℤ)) * (((m + n).factorial : ℝ) ^ 2) := by rfl

/-- Strict positivity of `Matrix.bugeaudLaurentConst m n`. -/
theorem bugeaudLaurentConst_pos (m n : ℕ) : 0 < bugeaudLaurentConst m n := by
  rw [bugeaudLaurentConst_def]
  have hfac : 0 < (m + n).factorial := Nat.factorial_pos (m + n)
  positivity

private lemma two_pow_le_succ_factorial (k : ℕ) : 2 ^ k ≤ (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Nat.factorial_succ]; exact Nat.mul_le_mul (by omega) ih

private lemma half_mul_factorial_le_bugeaudLaurentConst {m n : ℕ} (hmn : 2 ≤ m + n) :
    ((m + n : ℕ) : ℝ) * ((m + n).factorial : ℝ) / 2 ≤ bugeaudLaurentConst m n := by
  set d := m + n
  set k := d - 2
  have hd : d = k + 2 := by omega
  have hnat : d * 2 ^ k ≤ d.factorial := by
    rw [hd, Nat.factorial_succ]
    exact Nat.mul_le_mul_left (k + 2) (two_pow_le_succ_factorial k)
  have hreal : (d : ℝ) * (2 : ℝ) ^ k ≤ (d.factorial : ℝ) := by exact_mod_cast hnat
  have hzpow : (2 : ℝ) ^ (1 - (m : ℤ) - (n : ℤ)) * (2 : ℝ) ^ (k + 1) = 1 := by
    rw [← zpow_natCast (2 : ℝ) (k + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (1 : ℤ) - (m : ℤ) - (n : ℤ) + ((k + 1 : ℕ) : ℤ) = 0 := by omega
    rw [hexp, zpow_zero]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  rw [bugeaudLaurentConst_def, show m + n = d from rfl]
  calc (((d : ℝ) * (d.factorial : ℝ) / 2) * (2 : ℝ) ^ (k + 1))
      = ((d : ℝ) * (2 : ℝ) ^ k) * (d.factorial : ℝ) := by rw [pow_succ']; ring
    _ ≤ (d.factorial : ℝ) * (d.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = ((2 : ℝ) ^ (1 - (m : ℤ) - (n : ℤ)) * (2 : ℝ) ^ (k + 1)) *
          ((d.factorial : ℝ) ^ 2) := by rw [hzpow]; ring
    _ = ((2 : ℝ) ^ (1 - (m : ℤ) - (n : ℤ)) * ((d.factorial : ℝ) ^ 2)) *
          (2 : ℝ) ^ (k + 1) := by ring

/-- For $m + n \ge 2$, the Bugeaud–Laurent constant satisfies $\kappa(m, n) \ge 2$. -/
theorem two_le_bugeaudLaurentConst {m n : ℕ} (hmn : 2 ≤ m + n) :
    2 ≤ bugeaudLaurentConst m n := by
  have hfac : (2 : ℝ) ≤ ((m + n).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hmn
  have hd : (2 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast hmn
  have h1 : (2 : ℝ) ≤ ((m + n : ℕ) : ℝ) * ((m + n).factorial : ℝ) / 2 := by nlinarith
  exact h1.trans (half_mul_factorial_le_bugeaudLaurentConst hmn)

/-- At $(m, n) = (2, 1)$, the Bugeaud–Laurent constant equals $2^{-2} (3!)^2 = 9$. -/
@[simp]
theorem bugeaudLaurentConst_two_one : bugeaudLaurentConst 2 1 = 9 := by
  rw [bugeaudLaurentConst_def]; norm_num [Nat.factorial]

section TransferenceHelpers

private lemma successiveMin_last_mul_dual_zero_cube_le_factorial {d : ℕ} (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.successiveMin L (ConvexBody.euclideanUnitCube d)
        ⟨d - 1, by rw [finrank_euclideanSpace_fin]; omega⟩ *
      ZLattice.successiveMin (ZLattice.dual L) (ConvexBody.euclideanUnitCrosspolytope d)
        ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩ ≤ (d.factorial : ℝ) := by
  set Q := ConvexBody.euclideanUnitCube d
  have h0Q := ConvexBody.zero_mem_interior_euclideanUnitCube d
  have hsymmQ : ∀ x ∈ Q, -x ∈ Q := fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitCube hx
  have hsymmP : ∀ y ∈ Q.polarBody h0Q, -y ∈ Q.polarBody h0Q :=
    fun _ hy ↦ Q.neg_mem_polarBody h0Q hsymmQ hy
  have hM1 := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume hsymmQ
  have hM2 := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
    (ZLattice.dual L) volume hsymmP
  set r := finrank ℝ (EuclideanSpace ℝ (Fin d))
  have hr_eq : r = d := finrank_euclideanSpace_fin
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have h4 : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (4 : ℝ) ^ d := by rw [hr_eq, ← mul_pow]; norm_num
  have hmul : ((∏ i, ZLattice.successiveMin L Q i) *
      (∏ j, ZLattice.successiveMin (ZLattice.dual L) (Q.polarBody h0Q) j)) *
        Q.mahlerVolume h0Q ≤ (4 : ℝ) ^ d := by
    rw [ConvexBody.mahlerVolume_def]
    calc ((∏ i, ZLattice.successiveMin L Q i) *
            (∏ j, ZLattice.successiveMin (ZLattice.dual L) (Q.polarBody h0Q) j)) *
            (volume.real (Q : Set (EuclideanSpace ℝ (Fin d))) *
              volume.real (Q.polarBody h0Q : Set (EuclideanSpace ℝ (Fin d))))
        = ((∏ i, ZLattice.successiveMin L Q i) *
            volume.real (Q : Set (EuclideanSpace ℝ (Fin d)))) *
            ((∏ j, ZLattice.successiveMin (ZLattice.dual L) (Q.polarBody h0Q) j) *
              volume.real (Q.polarBody h0Q : Set (EuclideanSpace ℝ (Fin d)))) := by ring
      _ ≤ ((2 : ℝ) ^ r * ZLattice.covolume L volume) *
            ((2 : ℝ) ^ r * ZLattice.covolume (ZLattice.dual L) volume) :=
          mul_le_mul hM1 hM2
            (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ZLattice.successiveMin_nonneg _ _ _)
              measureReal_nonneg) (by positivity)
      _ = (4 : ℝ) ^ d := by
          rw [ZLattice.covolume_dual]; field_simp [hcov_pos.ne']; rw [sq]; exact h4
  rw [ConvexBody.mahlerVolume_euclideanUnitCube] at hmul
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hprod_le : (∏ i, ZLattice.successiveMin L Q i) *
      (∏ j, ZLattice.successiveMin (ZLattice.dual L) (Q.polarBody h0Q) j) ≤ (d.factorial : ℝ) := by
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ d / (d.factorial : ℝ) := by positivity
    refine le_of_mul_le_mul_right (hmul.trans_eq ?_) h4_pos
    field_simp [hfac_pos.ne']
  set i_last : Fin r := ⟨d - 1, by omega⟩
  set i_zero : Fin r := ⟨0, by omega⟩
  have hrev_idx : i_last.rev = i_zero := by ext; rw [Fin.val_rev]; dsimp [i_last, i_zero]; omega
  let p : Fin r → ℝ := fun s ↦ ZLattice.successiveMin L Q s *
    ZLattice.successiveMin (ZLattice.dual L) (Q.polarBody h0Q) s.rev
  have hp_ge : ∀ s, 1 ≤ p s :=
    fun s ↦ ZLattice.one_le_successiveMin_mul_successiveMin_dual_rev L h0Q hsymmQ s
  have hp_le : p i_last ≤ (d.factorial : ℝ) := by
    calc p i_last ≤ ∏ s, p s := by
          rw [← Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i_last)]
          exact le_mul_of_one_le_right (zero_le_one.trans (hp_ge i_last))
            (Finset.one_le_prod₀ fun s _ ↦ hp_ge s)
      _ = (∏ s, ZLattice.successiveMin L Q s) *
            (∏ j, ZLattice.successiveMin (ZLattice.dual L) (Q.polarBody h0Q) j) := by
          have hrev : (∏ j, ZLattice.successiveMin (ZLattice.dual L) (Q.polarBody h0Q) j) =
              ∏ s : Fin r, ZLattice.successiveMin (ZLattice.dual L) (Q.polarBody h0Q) s.rev :=
            (Equiv.prod_comp Fin.revPerm _).symm
          rw [hrev, Finset.prod_mul_distrib]
      _ ≤ (d.factorial : ℝ) := hprod_le
  simpa only [p, hrev_idx, Q, ConvexBody.polarBody_euclideanUnitCube] using hp_le

private lemma coveringRadius_cube_le_one_of_dual_min_ge {m n : ℕ} (hmn : 2 ≤ m + n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (m + n)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdual : bugeaudLaurentConst m n ≤
      ZLattice.successiveMin (ZLattice.dual L) (ConvexBody.euclideanUnitCrosspolytope (m + n))
        ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩) :
    ZLattice.coveringRadius L (ConvexBody.euclideanUnitCube (m + n)) ≤ 1 := by
  set κ := bugeaudLaurentConst m n
  have hκ_pos : 0 < κ := bugeaudLaurentConst_pos m n
  have h0Q := ConvexBody.zero_mem_interior_euclideanUnitCube (m + n)
  have hsymmQ : ∀ x ∈ ConvexBody.euclideanUnitCube (m + n),
      -x ∈ ConvexBody.euclideanUnitCube (m + n) :=
    fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitCube hx
  set i_last : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + n)))) :=
    ⟨m + n - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
  have hprod := successiveMin_last_mul_dual_zero_cube_le_factorial (by omega : 1 ≤ m + n) L
  have hlast_mul : ZLattice.successiveMin L (ConvexBody.euclideanUnitCube (m + n)) i_last * κ ≤
      ((m + n).factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left hdual (ZLattice.successiveMin_nonneg _ _ _)).trans hprod
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + n))))) = m + n := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  have hsum : ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + n)))),
      ZLattice.successiveMin L (ConvexBody.euclideanUnitCube (m + n)) i ≤
      ((m + n : ℕ) : ℝ) *
        ZLattice.successiveMin L (ConvexBody.euclideanUnitCube (m + n)) i_last := by
    calc ∑ i, ZLattice.successiveMin L (ConvexBody.euclideanUnitCube (m + n)) i
        ≤ ∑ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + n)))),
            ZLattice.successiveMin L (ConvexBody.euclideanUnitCube (m + n)) i_last := by
          refine Finset.sum_le_sum fun i _ ↦ ZLattice.monotone_successiveMin L h0Q ?_
          rw [Fin.le_def]
          have hi : (i : ℕ) < m + n := i.isLt.trans_eq finrank_euclideanSpace_fin
          dsimp [i_last]; omega
      _ = ((m + n : ℕ) : ℝ) *
            ZLattice.successiveMin L (ConvexBody.euclideanUnitCube (m + n)) i_last := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hjarnik := ZLattice.coveringRadius_le_half_sum_successiveMin L h0Q hsymmQ
  have hcov_mul :
      ZLattice.coveringRadius L (ConvexBody.euclideanUnitCube (m + n)) * κ ≤ 1 * κ := by
    calc ZLattice.coveringRadius L (ConvexBody.euclideanUnitCube (m + n)) * κ
        ≤ (((m + n : ℕ) : ℝ) *
            ZLattice.successiveMin L (ConvexBody.euclideanUnitCube (m + n)) i_last / 2) * κ := by
          refine mul_le_mul_of_nonneg_right ?_ hκ_pos.le; linarith
      _ = (((m + n : ℕ) : ℝ) / 2) *
            (ZLattice.successiveMin L (ConvexBody.euclideanUnitCube (m + n)) i_last * κ) := by ring
      _ ≤ (((m + n : ℕ) : ℝ) / 2) * ((m + n).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hlast_mul (by positivity)
      _ = ((m + n : ℕ) : ℝ) * ((m + n).factorial : ℝ) / 2 := by ring
      _ ≤ κ := half_mul_factorial_le_bugeaudLaurentConst hmn
      _ = 1 * κ := (one_mul κ).symm
  exact le_of_mul_le_mul_right hcov_mul hκ_pos

private noncomputable def transferenceInvFun {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (D C : ℝ) (v : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin (m + n)) :=
  WithLp.toLp 2 fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl j => D * v (Fin.castAdd n j)
    | Sum.inr i =>
        (∑ j : Fin m, A i j * (D * v (Fin.castAdd n j))) - C * v (Fin.natAdd m i)

private noncomputable def transferenceFwdFun {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (D C : ℝ) (u : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin (m + n)) :=
  WithLp.toLp 2 fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl j => D⁻¹ * u (Fin.castAdd n j)
    | Sum.inr i =>
        C⁻¹ * ((∑ j : Fin m, A i j * u (Fin.castAdd n j)) - u (Fin.natAdd m i))

private lemma transferenceFwdFun_castAdd {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (D C : ℝ) (u : EuclideanSpace ℝ (Fin (m + n))) (j : Fin m) :
    transferenceFwdFun A D C u (Fin.castAdd n j) = D⁻¹ * u (Fin.castAdd n j) := by
  have hk : finSumFinEquiv.symm (Fin.castAdd n j) = Sum.inl j :=
    finSumFinEquiv.symm_apply_apply (Sum.inl j)
  simp [transferenceFwdFun, hk]

private lemma transferenceFwdFun_natAdd {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (D C : ℝ) (u : EuclideanSpace ℝ (Fin (m + n))) (i : Fin n) :
    transferenceFwdFun A D C u (Fin.natAdd m i) =
      C⁻¹ * ((∑ j : Fin m, A i j * u (Fin.castAdd n j)) - u (Fin.natAdd m i)) := by
  have hk : finSumFinEquiv.symm (Fin.natAdd m i) = Sum.inr i :=
    finSumFinEquiv.symm_apply_apply (Sum.inr i)
  simp [transferenceFwdFun, hk]

private lemma transferenceInvFun_castAdd {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (D C : ℝ) (v : EuclideanSpace ℝ (Fin (m + n))) (j : Fin m) :
    transferenceInvFun A D C v (Fin.castAdd n j) = D * v (Fin.castAdd n j) := by
  have hk : finSumFinEquiv.symm (Fin.castAdd n j) = Sum.inl j :=
    finSumFinEquiv.symm_apply_apply (Sum.inl j)
  simp [transferenceInvFun, hk]

private lemma transferenceInvFun_natAdd {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (D C : ℝ) (v : EuclideanSpace ℝ (Fin (m + n))) (i : Fin n) :
    transferenceInvFun A D C v (Fin.natAdd m i) =
      (∑ j : Fin m, A i j * (D * v (Fin.castAdd n j))) - C * v (Fin.natAdd m i) := by
  have hk : finSumFinEquiv.symm (Fin.natAdd m i) = Sum.inr i :=
    finSumFinEquiv.symm_apply_apply (Sum.inr i)
  simp [transferenceInvFun, hk]

private noncomputable def transferenceInvCle {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {D C : ℝ} (hD : D ≠ 0) (hC : C ≠ 0) :
    EuclideanSpace ℝ (Fin (m + n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := transferenceInvFun A D C
      map_add' := fun v₁ v₂ ↦ by
        ext k; obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective k
        · simp only [finSumFinEquiv_apply_left, transferenceInvFun_castAdd, PiLp.add_apply]; ring
        · simp only [finSumFinEquiv_apply_right, transferenceInvFun_natAdd, PiLp.add_apply,
            mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r v ↦ by
        ext k; obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective k
        · simp only [finSumFinEquiv_apply_left, transferenceInvFun_castAdd, PiLp.smul_apply,
            smul_eq_mul, RingHom.id_apply]; ring
        · simp only [finSumFinEquiv_apply_right, transferenceInvFun_natAdd, PiLp.smul_apply,
            smul_eq_mul, RingHom.id_apply]
          have hsum : ∑ j : Fin m, A i j * (D * (r * v (Fin.castAdd n j))) =
              ∑ j : Fin m, r * (A i j * (D * v (Fin.castAdd n j))) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum, ← Finset.mul_sum]; ring
      invFun := transferenceFwdFun A D C
      left_inv := fun v ↦ by
        ext k; obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective k
        · simp only [finSumFinEquiv_apply_left, transferenceFwdFun_castAdd,
            transferenceInvFun_castAdd, inv_mul_cancel_left₀ hD]
        · simp only [finSumFinEquiv_apply_right, transferenceFwdFun_natAdd,
            transferenceInvFun_castAdd, transferenceInvFun_natAdd, sub_sub_cancel,
            inv_mul_cancel_left₀ hC]
      right_inv := fun u ↦ by
        ext k; obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective k
        · simp only [finSumFinEquiv_apply_left, transferenceInvFun_castAdd,
            transferenceFwdFun_castAdd, mul_inv_cancel_left₀ hD]
        · simp only [finSumFinEquiv_apply_right, transferenceInvFun_natAdd,
            transferenceFwdFun_castAdd, transferenceFwdFun_natAdd, mul_inv_cancel_left₀ hD,
            mul_inv_cancel_left₀ hC, sub_sub_cancel] }

private lemma inner_sum_castAdd_natAdd {m n : ℕ}
    (w v : EuclideanSpace ℝ (Fin (m + n))) :
    ⟪w, v⟫ =
      (∑ j : Fin m, w (Fin.castAdd n j) * v (Fin.castAdd n j)) +
        (∑ i : Fin n, w (Fin.natAdd m i) * v (Fin.natAdd m i)) := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
  exact Fin.sum_univ_add fun k ↦ w k * v k

private lemma castAdd_ne_natAdd {m n : ℕ} (j : Fin m) (i : Fin n) :
    Fin.castAdd n j ≠ Fin.natAdd m i := by
  intro h; have hval := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma mem_dual_transferenceLattice_coords {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {X C : ℝ} (hX : X ≠ 0) (hC : C ≠ 0) {w' : EuclideanSpace ℝ (Fin (m + n))}
    (hw_dual : w' ∈ ZLattice.dual (ZLattice.comap ℝ (ZLattice.stdEuclideanLattice (m + n))
      (transferenceInvCle A hX hC).toLinearMap)) :
    ∃ (y : Fin n → ℤ) (m_vec : Fin m → ℤ),
      (∀ i : Fin n, w' (Fin.natAdd m i) = C * (y i : ℝ)) ∧
      (∀ j : Fin m,
        w' (Fin.castAdd n j) = X * ((m_vec j : ℝ) - colForm A j (fun i ↦ (y i : ℝ)))) := by
  set G := transferenceInvCle A hX hC
  set L := ZLattice.comap ℝ (ZLattice.stdEuclideanLattice (m + n)) G.toLinearMap
  have hsingle_mem (k₀ : Fin (m + n)) (s : ℤ) :
      transferenceFwdFun A X C (WithLp.toLp 2 (Pi.single k₀ (s : ℝ))) ∈ L := by
    rw [ZLattice.mem_comap]
    have hG : G.toLinearMap (transferenceFwdFun A X C (WithLp.toLp 2 (Pi.single k₀ (s : ℝ)))) =
        WithLp.toLp 2 (Pi.single k₀ (s : ℝ)) := G.apply_symm_apply _
    rw [hG, ZLattice.mem_stdEuclideanLattice_iff]
    intro k; by_cases hk : k = k₀ <;> [exact ⟨s, by simp [hk]⟩; exact ⟨0, by simp [hk]⟩]
  have hbasis_inr : ∀ i : Fin n, ∃ yi : ℤ, w' (Fin.natAdd m i) = C * (yi : ℝ) := by
    intro i
    let u₀ : EuclideanSpace ℝ (Fin (m + n)) :=
      WithLp.toLp 2 (Pi.single (Fin.natAdd m i) ((-1 : ℤ) : ℝ))
    let v₀ : EuclideanSpace ℝ (Fin (m + n)) := transferenceFwdFun A X C u₀
    obtain ⟨yi, hyi⟩ := ZLattice.mem_dual.1 hw_dual v₀ (hsingle_mem (Fin.natAdd m i) (-1))
    have hu₀_cast : ∀ j : Fin m, u₀ (Fin.castAdd n j) = 0 := fun j ↦
      Pi.single_eq_of_ne (castAdd_ne_natAdd j i) _
    have hinl : ∀ j : Fin m, v₀ (Fin.castAdd n j) = 0 := fun j ↦ by
      rw [transferenceFwdFun_castAdd, hu₀_cast j, mul_zero]
    have hinr : ∀ i' : Fin n, v₀ (Fin.natAdd m i') = if i' = i then C⁻¹ else 0 := fun i' ↦ by
      rw [transferenceFwdFun_natAdd]
      have hsum0 : (∑ j : Fin m, A i' j * u₀ (Fin.castAdd n j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hu₀_cast j, mul_zero]
      rw [hsum0, zero_sub]
      by_cases hi' : i' = i
      · subst hi'; simp [u₀]
      · have hne : Fin.natAdd m i' ≠ Fin.natAdd m i := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv
          exact hi' (Fin.ext (by omega))
        have hu₀_ne : u₀ (Fin.natAdd m i') = 0 := Pi.single_eq_of_ne hne _
        simp [hi', hu₀_ne]
    have hinner : ⟪w', v₀⟫ = w' (Fin.natAdd m i) * C⁻¹ := by
      rw [inner_sum_castAdd_natAdd]
      have h1 : (∑ j : Fin m, w' (Fin.castAdd n j) * v₀ (Fin.castAdd n j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hinl j, mul_zero]
      rw [h1, zero_add]; simp [hinr]
    refine ⟨yi, ?_⟩
    rw [hinner] at hyi
    calc w' (Fin.natAdd m i) = (w' (Fin.natAdd m i) * C⁻¹) * C := by field_simp [hC]
      _ = C * (yi : ℝ) := by rw [hyi]; ring
  choose y hy using hbasis_inr
  have hbasis_inl : ∀ j : Fin m, ∃ mj : ℤ,
      w' (Fin.castAdd n j) = X * ((mj : ℝ) - colForm A j (fun i ↦ (y i : ℝ))) := by
    intro j
    let u₁ : EuclideanSpace ℝ (Fin (m + n)) :=
      WithLp.toLp 2 (Pi.single (Fin.castAdd n j) ((1 : ℤ) : ℝ))
    let v₁ : EuclideanSpace ℝ (Fin (m + n)) := transferenceFwdFun A X C u₁
    obtain ⟨mj, hmj⟩ := ZLattice.mem_dual.1 hw_dual v₁ (hsingle_mem (Fin.castAdd n j) 1)
    have hu₁_cast : ∀ j' : Fin m, u₁ (Fin.castAdd n j') = if j' = j then 1 else 0 := fun j' ↦ by
      by_cases hj' : j' = j
      · subst hj'; simp [u₁]
      · have hne : Fin.castAdd n j' ≠ Fin.castAdd n j := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [Fin.val_castAdd] at hv; exact hj' (Fin.ext hv)
        have hu₁_ne : u₁ (Fin.castAdd n j') = 0 := Pi.single_eq_of_ne hne _
        simp [hj', hu₁_ne]
    have hu₁_nat : ∀ i : Fin n, u₁ (Fin.natAdd m i) = 0 := fun i ↦
      Pi.single_eq_of_ne (castAdd_ne_natAdd j i).symm _
    have hv₁_inl : ∀ j' : Fin m, v₁ (Fin.castAdd n j') = if j' = j then X⁻¹ else 0 := fun j' ↦ by
      rw [transferenceFwdFun_castAdd, hu₁_cast j']; split_ifs <;> ring
    have hv₁_inr : ∀ i : Fin n, v₁ (Fin.natAdd m i) = C⁻¹ * A i j := fun i ↦ by
      rw [transferenceFwdFun_natAdd, hu₁_nat i, sub_zero]; simp [hu₁_cast]
    have hinner : ⟪w', v₁⟫ =
        w' (Fin.castAdd n j) * X⁻¹ + colForm A j (fun i ↦ (y i : ℝ)) := by
      rw [inner_sum_castAdd_natAdd]
      have hsum_inr : ∑ i : Fin n, w' (Fin.natAdd m i) * v₁ (Fin.natAdd m i) =
          colForm A j (fun i ↦ (y i : ℝ)) := by
        rw [colForm_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hy i, hv₁_inr i]; field_simp [hC]
      rw [hsum_inr]; simp [hv₁_inl]
    refine ⟨mj, ?_⟩
    rw [hinner] at hmj
    have hsub : w' (Fin.castAdd n j) * X⁻¹ =
        (mj : ℝ) - colForm A j (fun i ↦ (y i : ℝ)) := by linarith
    calc w' (Fin.castAdd n j) = (w' (Fin.castAdd n j) * X⁻¹) * X := by field_simp [hX]
      _ = X * ((mj : ℝ) - colForm A j (fun i ↦ (y i : ℝ))) := by rw [hsub]; ring
  choose m_vec hm_vec using hbasis_inl
  exact ⟨y, m_vec, hy, hm_vec⟩

private lemma dual_crosspolytope_min_ge_bugeaudLaurentConst
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (A : Matrix (Fin n) (Fin m) ℝ)
    {X Y : ℝ} (hX : 0 < X) (hY1 : 1 ≤ Y)
    (hM : ∀ y : Fin n → ℤ, y ≠ 0 → ‖fun i ↦ (y i : ℝ)‖ ≤ Y →
      bugeaudLaurentConst m n * X⁻¹ ≤ colFormDist A (fun i ↦ (y i : ℝ))) :
    bugeaudLaurentConst m n ≤
      ZLattice.successiveMin
        (ZLattice.dual
          (ZLattice.comap ℝ (ZLattice.stdEuclideanLattice (m + n))
            (transferenceInvCle A hX.ne'
              (mul_pos (bugeaudLaurentConst_pos m n) (inv_pos.2 (by linarith))).ne').toLinearMap))
        (ConvexBody.euclideanUnitCrosspolytope (m + n))
        ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩ := by
  set κ := bugeaudLaurentConst m n
  have hκ_pos : 0 < κ := bugeaudLaurentConst_pos m n
  have hY : 0 < Y := by linarith
  set C := κ * Y⁻¹
  have hC_pos : 0 < C := mul_pos hκ_pos (inv_pos.2 hY)
  have hκ_le_X : κ ≤ X := by
    let y₀ : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
    have hy₀_ne : y₀ ≠ 0 := fun h ↦ by simpa [y₀] using congrFun h ⟨0, hn⟩
    have hy₀_norm : ‖fun i ↦ (y₀ i : ℝ)‖ ≤ Y := by
      rw [pi_norm_le_iff_of_nonneg hY.le]
      intro i; by_cases hi : i = ⟨0, hn⟩ <;> simp [y₀, hi, hY1, hY.le]
    have h1 : κ * X⁻¹ ≤ 1 / 2 := (hM y₀ hy₀_ne hy₀_norm).trans
      (by rw [colFormDist_def]; exact distIntVec_le_half _)
    have h2 : κ ≤ 1 / 2 * X := (mul_inv_le_iff₀ hX).1 h1
    linarith
  set G := transferenceInvCle A hX.ne' hC_pos.ne'
  set L := ZLattice.comap ℝ (ZLattice.stdEuclideanLattice (m + n)) G.toLinearMap
  have hfin : 0 < finrank ℝ (EuclideanSpace ℝ (Fin (m + n))) := by
    rw [finrank_euclideanSpace_fin]; omega
  have h0C := ConvexBody.zero_mem_interior_euclideanUnitCrosspolytope (m + n)
  set t := ZLattice.successiveMin (ZLattice.dual L)
    (ConvexBody.euclideanUnitCrosspolytope (m + n)) ⟨0, hfin⟩
  have ht_nonneg : 0 ≤ t := ZLattice.successiveMin_nonneg _ _ _
  obtain ⟨w, hw_dual, hw_ne, hw_mem⟩ :=
    (ZLattice.successiveMin_zero_le_iff (ZLattice.dual L) h0C hfin ht_nonneg).1 le_rfl
  obtain ⟨u_body, hu_body, rfl⟩ := Set.mem_smul_set.1 hw_mem
  rw [ConvexBody.coe_euclideanUnitCrosspolytope, Set.mem_ofPred_eq] at hu_body
  have hw_l1_le_t : ∑ k : Fin (m + n), |(t • u_body) k| ≤ t := by
    calc ∑ k : Fin (m + n), |(t • u_body) k|
        = ∑ k : Fin (m + n), t * |u_body k| := Finset.sum_congr rfl fun k _ ↦ by
            rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht_nonneg]
      _ = t * ∑ k : Fin (m + n), |u_body k| := (Finset.mul_sum _ _ _).symm
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hu_body ht_nonneg
      _ = t := mul_one t
  refine le_trans ?_ hw_l1_le_t
  set w' := t • u_body
  obtain ⟨y, m_vec, hy, hm_vec⟩ :=
    mem_dual_transferenceLattice_coords A hX.ne' hC_pos.ne' hw_dual
  rw [Fin.sum_univ_add (fun k ↦ |w' k|)]
  have hinl_nonneg : 0 ≤ ∑ j : Fin m, |w' (Fin.castAdd n j)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hinr_nonneg : 0 ≤ ∑ i : Fin n, |w' (Fin.natAdd m i)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hy0 : y = 0
  · have hex_j : ∃ j : Fin m, w' (Fin.castAdd n j) ≠ 0 := by
      by_contra! hall; apply hw_ne
      ext k; obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective k
      · simp only [finSumFinEquiv_apply_left, PiLp.zero_apply]
        exact hall j
      · simp only [finSumFinEquiv_apply_right, PiLp.zero_apply]
        rw [hy i, hy0, Pi.zero_apply, Int.cast_zero, mul_zero]
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hm_ne : m_vec j₀ ≠ 0 := fun hm0 ↦ hj₀ (by rw [hm_vec j₀, hm0, hy0]; simp)
    have hm_abs : (1 : ℝ) ≤ |(m_vec j₀ : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm_ne
    have hterm : κ ≤ |w' (Fin.castAdd n j₀)| := by
      rw [hm_vec j₀, show colForm A j₀ (fun i ↦ ((y i : ℤ) : ℝ)) = 0 by simp [hy0], sub_zero,
        abs_mul, abs_of_pos hX]
      nlinarith
    linarith [Finset.single_le_sum (f := fun j : Fin m ↦ |w' (Fin.castAdd n j)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)]
  · by_cases hy_norm : ‖fun i ↦ (y i : ℝ)‖ ≤ Y
    · have hcol := hM y hy0 hy_norm
      rw [colFormDist_def, le_distIntVec_iff hm] at hcol
      obtain ⟨j₀, hj₀⟩ := hcol
      rw [mulVec_transpose_eq_colForm] at hj₀
      have hterm : κ ≤ |w' (Fin.castAdd n j₀)| := by
        rw [hm_vec j₀, abs_mul, abs_of_pos hX, abs_sub_comm]
        calc κ = X * (κ * X⁻¹) := by field_simp [hX.ne']
          _ ≤ X * Real.distInt (colForm A j₀ (fun i ↦ (y i : ℝ))) :=
              mul_le_mul_of_nonneg_left hj₀ hX.le
          _ ≤ X * |colForm A j₀ (fun i ↦ (y i : ℝ)) - (m_vec j₀ : ℝ)| :=
              mul_le_mul_of_nonneg_left (Real.distInt_le_abs_sub_int _ _) hX.le
      linarith [Finset.single_le_sum (f := fun j : Fin m ↦ |w' (Fin.castAdd n j)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)]
    · have hex_i : ∃ i : Fin n, Y < |(y i : ℝ)| := by
        by_contra! hall
        exact hy_norm ((pi_norm_le_iff_of_nonneg hY.le).2 fun i ↦ by simpa using hall i)
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hterm : κ ≤ |w' (Fin.natAdd m i₀)| := by
        rw [hy i₀, abs_mul, abs_of_pos hC_pos]
        calc κ = C * Y := by dsimp [C]; field_simp [hY.ne']
          _ ≤ C * |(y i₀ : ℝ)| := mul_le_mul_of_nonneg_left hi₀.le hC_pos.le
      linarith [Finset.single_le_sum (f := fun i : Fin n ↦ |w' (Fin.natAdd m i)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)]

end TransferenceHelpers

/-- **Bugeaud–Laurent Inhomogeneous Diophantine Transference**: let $A$ be an $n \times m$ real
matrix ($n \ge 1$, $m \ge 1$) and $X, Y > 0$. If $M(\vec{y}) \ge \kappa(m, n) X^{-1}$ for every
nonzero $\vec{y} \in \mathbb{Z}^n$ with $|\vec{y}| \le Y$, then for every target vector
$\vec{\theta} \in \mathbb{R}^n$ there exists $\vec{x} \in \mathbb{Z}^m$ with $|\vec{x}| \le X$ such
that $\|\vec{L}(\vec{x}) - \vec{\theta}\| \le \kappa(m, n) Y^{-1}$. -/
theorem exists_int_rowForm_distInt_le_of_colFormDist_ge
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (A : Matrix (Fin n) (Fin m) ℝ)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hM : ∀ y : Fin n → ℤ, y ≠ 0 → ‖fun i ↦ (y i : ℝ)‖ ≤ Y →
      bugeaudLaurentConst m n * X⁻¹ ≤ colFormDist A (fun i ↦ (y i : ℝ)))
    (θ : Fin n → ℝ) :
    ∃ x : Fin m → ℤ, ‖fun j ↦ (x j : ℝ)‖ ≤ X ∧
      distIntVec (fun i ↦ rowForm A i (fun j ↦ (x j : ℝ)) - θ i) ≤
        bugeaudLaurentConst m n * Y⁻¹ := by
  have hmn : 2 ≤ m + n := by omega
  set κ := bugeaudLaurentConst m n
  have hκ_pos : 0 < κ := bugeaudLaurentConst_pos m n
  have hκ_two : 2 ≤ κ := two_le_bugeaudLaurentConst hmn
  rcases lt_or_ge Y 1 with hY_lt | hY_ge
  · refine ⟨0, ?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg hX.le]; intro j; simp [hX.le]
    · have h1 : (1 : ℝ) / 2 ≤ κ * Y⁻¹ := by
        have hY_inv : 1 ≤ Y⁻¹ := (one_le_inv₀ hY).2 hY_lt.le
        nlinarith
      exact (distIntVec_le_half _).trans h1
  · set C := κ * Y⁻¹
    have hC_pos : 0 < C := mul_pos hκ_pos (inv_pos.2 hY)
    set G := transferenceInvCle A hX.ne' hC_pos.ne'
    set L := ZLattice.comap ℝ (ZLattice.stdEuclideanLattice (m + n)) G.toLinearMap
    have hdual := dual_crosspolytope_min_ge_bugeaudLaurentConst hn hm A hX hY_ge hM
    have hcov := coveringRadius_cube_le_one_of_dual_min_ge hmn L hdual
    have h0Q := ConvexBody.zero_mem_interior_euclideanUnitCube (m + n)
    let target : EuclideanSpace ℝ (Fin (m + n)) :=
      WithLp.toLp 2 fun k ↦
        match finSumFinEquiv.symm k with
        | Sum.inl _ => 0
        | Sum.inr i => C⁻¹ * θ i
    have htarget_cast : ∀ j : Fin m, target (Fin.castAdd n j) = 0 := fun j ↦ by
      have hk : finSumFinEquiv.symm (Fin.castAdd n j) = Sum.inl j :=
        finSumFinEquiv.symm_apply_apply (Sum.inl j)
      simp [target, hk]
    have htarget_nat : ∀ i : Fin n, target (Fin.natAdd m i) = C⁻¹ * θ i := fun i ↦ by
      have hk : finSumFinEquiv.symm (Fin.natAdd m i) = Sum.inr i :=
        finSumFinEquiv.symm_apply_apply (Sum.inr i)
      simp [target, hk]
    obtain ⟨v, hvL, hv_mem⟩ := (ZLattice.coveringRadius_le_iff L h0Q zero_le_one).1 hcov target
    rw [one_smul, ConvexBody.coe_euclideanUnitCube, Set.mem_ofPred_eq] at hv_mem
    rw [ZLattice.mem_comap, ZLattice.mem_stdEuclideanLattice_iff] at hvL
    choose uz huz using hvL
    have hv_eq : v = transferenceFwdFun A X C (G.toLinearMap v) := (G.symm_apply_apply v).symm
    let x : Fin m → ℤ := fun j ↦ uz (Fin.castAdd n j)
    let z : Fin n → ℤ := fun i ↦ uz (Fin.natAdd m i)
    refine ⟨x, ?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg hX.le]
      intro j
      have hj := hv_mem (Fin.castAdd n j)
      rw [PiLp.sub_apply, htarget_cast j, hv_eq, transferenceFwdFun_castAdd,
        huz (Fin.castAdd n j), zero_sub, abs_neg, abs_mul, abs_inv, abs_of_pos hX] at hj
      have hj' : |(x j : ℝ)| ≤ X := by linarith [(inv_mul_le_iff₀ hX).1 hj]
      simpa [Real.norm_eq_abs] using hj'
    · rw [distIntVec_le_iff hC_pos.le]
      intro i
      have hi := hv_mem (Fin.natAdd m i)
      rw [PiLp.sub_apply, htarget_nat i, hv_eq, transferenceFwdFun_natAdd,
        huz (Fin.natAdd m i)] at hi
      have hsum_x : (∑ j : Fin m, A i j * (G.toLinearMap v) (Fin.castAdd n j)) =
          rowForm A i (fun j ↦ (x j : ℝ)) := by
        rw [rowForm_def]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [huz (Fin.castAdd n j)]
      rw [hsum_x] at hi
      have hrew : C⁻¹ * θ i - C⁻¹ * (rowForm A i (fun j ↦ (x j : ℝ)) - (z i : ℝ)) =
          -(C⁻¹ * ((rowForm A i (fun j ↦ (x j : ℝ)) - θ i) - (z i : ℝ))) := by ring
      rw [hrew, abs_neg, abs_mul, abs_inv, abs_of_pos hC_pos] at hi
      have hi' : |(rowForm A i (fun j ↦ (x j : ℝ)) - θ i) - (z i : ℝ)| ≤ C := by
        linarith [(inv_mul_le_iff₀ hC_pos).1 hi]
      exact (Real.distInt_le_abs_sub_int _ (z i)).trans hi'

/-- Coordinatewise form of `exists_int_rowForm_distInt_le_of_colFormDist_ge`: for every
target vector $\vec{\theta} \in \mathbb{R}^n$, some $\vec{x} \in \mathbb{Z}^m$ with
$|\vec{x}| \le X$ satisfies $\|L_i(\vec{x}) - \theta_i\| \le \kappa(m, n) Y^{-1}$ for every row
index $i$. -/
theorem exists_int_forall_distInt_rowForm_sub_le_of_colFormDist_ge
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (A : Matrix (Fin n) (Fin m) ℝ)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hM : ∀ y : Fin n → ℤ, y ≠ 0 → ‖fun i ↦ (y i : ℝ)‖ ≤ Y →
      bugeaudLaurentConst m n * X⁻¹ ≤ colFormDist A (fun i ↦ (y i : ℝ)))
    (θ : Fin n → ℝ) :
    ∃ x : Fin m → ℤ, ‖fun j ↦ (x j : ℝ)‖ ≤ X ∧
      ∀ i : Fin n,
        Real.distInt (rowForm A i (fun j ↦ (x j : ℝ)) - θ i) ≤
          bugeaudLaurentConst m n * Y⁻¹ := by
  obtain ⟨x, hxX, hxθ⟩ :=
    exists_int_rowForm_distInt_le_of_colFormDist_ge hn hm A hX hY hM θ
  have hpos : 0 ≤ bugeaudLaurentConst m n * Y⁻¹ :=
    mul_nonneg (bugeaudLaurentConst_pos m n).le (inv_nonneg.2 hY.le)
  exact ⟨x, hxX, (distIntVec_le_iff hpos).1 hxθ⟩

/-! ### Density of Badly Approximable Pairs in Every Open Ball of $\mathbb{R}^2$ -/

section BadlyApproximablePairs

private lemma two_dvd_of_two_dvd_cube {x : ℤ} (h : 2 ∣ x ^ 3) : 2 ∣ x := by
  obtain ⟨k, hk⟩ := h
  set q := x / 2
  rcases Int.emod_two_eq_zero_or_one x with hr0 | hr1
  · exact ⟨q, by omega⟩
  · exfalso
    have hx : x = 2 * q + 1 := by omega
    rw [hx] at hk
    have hexp : (2 * q + 1) ^ 3 = 2 * (4 * q ^ 3 + 6 * q ^ 2 + 3 * q) + 1 := by ring
    omega

private lemma cubic_norm_two_ne_zero_aux :
    ∀ s : ℕ, ∀ {a b c : ℤ}, a.natAbs + b.natAbs + c.natAbs = s →
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c ≠ 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b c hs hne hzero
    have ha2 : 2 ∣ a ^ 3 := ⟨-b ^ 3 - 2 * c ^ 3 + 3 * a * b * c, by linarith⟩
    obtain ⟨a₁, rfl⟩ := two_dvd_of_two_dvd_cube ha2
    have hb2 : 2 ∣ b ^ 3 := ⟨-2 * a₁ ^ 3 - c ^ 3 + 3 * a₁ * b * c, by
      have hexp : (2 * a₁) ^ 3 - 6 * (2 * a₁) * b * c = 8 * a₁ ^ 3 - 12 * a₁ * b * c := by ring
      linarith⟩
    obtain ⟨b₁, rfl⟩ := two_dvd_of_two_dvd_cube hb2
    have hc2 : 2 ∣ c ^ 3 := ⟨-a₁ ^ 3 - 2 * b₁ ^ 3 + 3 * a₁ * b₁ * c, by
      have hexp : (2 * a₁) ^ 3 + 2 * (2 * b₁) ^ 3 - 6 * (2 * a₁) * (2 * b₁) * c =
        8 * a₁ ^ 3 + 16 * b₁ ^ 3 - 24 * a₁ * b₁ * c := by ring
      linarith⟩
    obtain ⟨c₁, rfl⟩ := two_dvd_of_two_dvd_cube hc2
    have hzero₁ : a₁ ^ 3 + 2 * b₁ ^ 3 + 4 * c₁ ^ 3 - 6 * a₁ * b₁ * c₁ = 0 := by
      have hexp : (2 * a₁) ^ 3 + 2 * (2 * b₁) ^ 3 + 4 * (2 * c₁) ^ 3 -
        6 * (2 * a₁) * (2 * b₁) * (2 * c₁) =
        8 * (a₁ ^ 3 + 2 * b₁ ^ 3 + 4 * c₁ ^ 3 - 6 * a₁ * b₁ * c₁) := by ring
      linarith
    have hne₁ : a₁ ≠ 0 ∨ b₁ ≠ 0 ∨ c₁ ≠ 0 := by
      rcases hne with ha | hb | hc
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    have hs_pos : 0 < s := by
      rcases hne with ha | hb | hc <;> [have := Int.natAbs_pos.2 ha;
        have := Int.natAbs_pos.2 hb; have := Int.natAbs_pos.2 hc] <;> omega
    have hs₁ : a₁.natAbs + b₁.natAbs + c₁.natAbs < s := by
      have h1 : (2 * a₁).natAbs = 2 * a₁.natAbs := Int.natAbs_mul 2 a₁
      have h2 : (2 * b₁).natAbs = 2 * b₁.natAbs := Int.natAbs_mul 2 b₁
      have h3 : (2 * c₁).natAbs = 2 * c₁.natAbs := Int.natAbs_mul 2 c₁
      omega
    exact ih _ hs₁ rfl hne₁ hzero₁

private lemma cubic_norm_two_ne_zero {a b c : ℤ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c ≠ 0 :=
  cubic_norm_two_ne_zero_aux (a.natAbs + b.natAbs + c.natAbs) rfl h

private lemma cubeRootTwo_bounds :
    0 < (2 : ℝ) ^ ((1 : ℝ) / 3) ∧
      (2 : ℝ) ^ ((1 : ℝ) / 3) < 2 ∧
      ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  set α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hpos : 0 < α := by positivity
  have hcube : α ^ (3 : ℕ) = 2 := by
    rw [← Real.rpow_natCast α 3, ← Real.rpow_mul two_pos.le]; norm_num
  have hlt : α < 2 := by
    by_contra! hge
    have hsq : 4 ≤ α ^ 2 := by nlinarith
    have h3 : 8 ≤ α ^ 3 := by nlinarith
    linarith
  exact ⟨hpos, hlt, hcube⟩

private lemma one_div_43_mul_sq_le_abs_cubic_form {a b c : ℤ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) {B : ℝ}
    (ha : |(a : ℝ)| ≤ B) (hb : |(b : ℝ)| ≤ B) (hc : |(c : ℝ)| ≤ B) :
    1 / (43 * B ^ 2) ≤
      |(a : ℝ) + (b : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) +
        (c : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2| := by
  obtain ⟨hα_pos, hα_lt, hα_cube⟩ := cubeRootTwo_bounds
  set α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hB_one : 1 ≤ B := by
    rcases hne with ha0 | hb0 | hc0
    · exact (by exact_mod_cast Int.one_le_abs ha0 : (1 : ℝ) ≤ |(a : ℝ)|).trans ha
    · exact (by exact_mod_cast Int.one_le_abs hb0 : (1 : ℝ) ≤ |(b : ℝ)|).trans hb
    · exact (by exact_mod_cast Int.one_le_abs hc0 : (1 : ℝ) ≤ |(c : ℝ)|).trans hc
  set x : ℝ := (a : ℝ)
  set y : ℝ := (b : ℝ) * α
  set z : ℝ := (c : ℝ) * α ^ 2
  set Q : ℝ := (x - (y + z) / 2) ^ 2 + 3 / 4 * (y - z) ^ 2
  have hQ_nonneg : 0 ≤ Q := by positivity
  have hident : (x + y + z) * Q =
      ((a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c : ℤ) : ℝ) := by
    push_cast
    calc (x + y + z) * Q
        = x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z := by dsimp [Q]; ring
      _ = (a : ℝ) ^ 3 + (b : ℝ) ^ 3 * α ^ 3 + (c : ℝ) ^ 3 * (α ^ 3) ^ 2 -
            3 * (a : ℝ) * (b : ℝ) * (c : ℝ) * α ^ 3 := by dsimp [x, y, z]; ring
      _ = (a : ℝ) ^ 3 + 2 * (b : ℝ) ^ 3 + 4 * (c : ℝ) ^ 3 -
            6 * (a : ℝ) * (b : ℝ) * (c : ℝ) := by rw [hα_cube]; ring
  have hnorm_ge : (1 : ℝ) ≤ |(x + y + z) * Q| := by
    rw [hident, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (cubic_norm_two_ne_zero hne)
  rw [abs_mul, abs_of_nonneg hQ_nonneg] at hnorm_ge
  have hy_le : |y| ≤ 2 * B := by
    dsimp [y]; rw [abs_mul, abs_of_pos hα_pos]; nlinarith [abs_nonneg (b : ℝ)]
  have hα2_lt : α ^ 2 < 4 := by nlinarith
  have hz_le : |z| ≤ 4 * B := by
    dsimp [z]; rw [abs_mul, abs_of_pos (sq_pos_of_pos hα_pos)]; nlinarith [abs_nonneg (c : ℝ)]
  have hterm1 : |x - (y + z) / 2| ≤ 4 * B := by
    have h1 : |x - (y + z) / 2| ≤ |x| + (|y| + |z|) / 2 := by
      calc |x - (y + z) / 2| ≤ |x| + |(y + z) / 2| := abs_sub _ _
        _ = |x| + |y + z| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ ≤ |x| + (|y| + |z|) / 2 := by gcongr; exact abs_add_le y z
    linarith
  have hterm2 : |y - z| ≤ 6 * B := (abs_sub y z).trans (by linarith)
  have hQ_le : Q ≤ 43 * B ^ 2 := by
    have hsq1 : (x - (y + z) / 2) ^ 2 ≤ (4 * B) ^ 2 := by
      rw [← sq_abs (x - (y + z) / 2)]; nlinarith [abs_nonneg (x - (y + z) / 2)]
    have hsq2 : (y - z) ^ 2 ≤ (6 * B) ^ 2 := by
      rw [← sq_abs (y - z)]; nlinarith [abs_nonneg (y - z)]
    dsimp [Q]; linarith
  rw [div_le_iff₀ (by positivity : 0 < 43 * B ^ 2)]
  exact hnorm_ge.trans (mul_le_mul_of_nonneg_left hQ_le (abs_nonneg _))

private lemma exists_pigeonhole_mod_nat {n : ℕ} (hn : 1 ≤ n) (p₀ p₁ : ℤ) :
    ∃ z₀ z₁ z₂ : ℤ, (z₁ ≠ 0 ∨ z₂ ≠ 0) ∧
      |(z₁ : ℝ)| ≤ Real.sqrt n ∧ |(z₂ : ℝ)| ≤ Real.sqrt n ∧
      z₀ * (n : ℤ) + z₁ * p₀ + z₂ * p₁ = 0 := by
  have : NeZero n := ⟨by omega⟩
  set M := Nat.sqrt n + 1
  have hlt : n < M * M := Nat.lt_succ_sqrt n
  let f : Fin M × Fin M → ZMod n :=
    fun w ↦ (((w.1 : ℕ) : ℤ) * p₀ + ((w.2 : ℕ) : ℤ) * p₁ : ZMod n)
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin M × Fin M) := by
    simpa [ZMod.card, Fintype.card_prod] using hlt
  obtain ⟨w, w', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  set z₁ : ℤ := ((w.1 : ℕ) : ℤ) - ((w'.1 : ℕ) : ℤ)
  set z₂ : ℤ := ((w.2 : ℕ) : ℤ) - ((w'.2 : ℕ) : ℤ)
  have hz_ne : z₁ ≠ 0 ∨ z₂ ≠ 0 := by
    by_contra! h0; apply hne; ext <;> omega
  have hsqrt_le : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
  have hdiff_bound (a b : Fin M) :
      |((((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) : ℤ) : ℝ)| ≤ Real.sqrt n := by
    have ha : (a : ℕ) ≤ Nat.sqrt n := Nat.lt_succ_iff.1 a.isLt
    have hb : (b : ℕ) ≤ Nat.sqrt n := Nat.lt_succ_iff.1 b.isLt
    have habs_int : |((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)| ≤ (Nat.sqrt n : ℤ) :=
      abs_le.2 ⟨by omega, by omega⟩
    have habs_real : |((((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) : ℤ) : ℝ)| ≤ ((Nat.sqrt n : ℕ) : ℝ) := by
      rw [← Int.cast_abs]; exact_mod_cast habs_int
    exact habs_real.trans hsqrt_le
  have hsub_zmod : (((z₁ * p₀ + z₂ * p₁ : ℤ) : ZMod n)) = 0 := by
    have hdiff : f w - f w' = 0 := sub_eq_zero.2 heq
    simpa [f, z₁, z₂, sub_mul, add_sub_add_comm] using hdiff
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 hsub_zmod
  exact ⟨-k, z₁, z₂, hz_ne, hdiff_bound w.1 w'.1, hdiff_bound w.2 w'.2, by linarith⟩

private lemma abs_round_mul_nat_le (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |(round (t * (n : ℝ)) : ℝ)| ≤ (|t| + 1) * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hhalf : |t * (n : ℝ) - (round (t * (n : ℝ)) : ℝ)| ≤ 1 / 2 := by
    rw [← Real.distInt_def]; exact Real.distInt_le_half _
  have htri : |(round (t * (n : ℝ)) : ℝ)| ≤
      |t * (n : ℝ)| + |t * (n : ℝ) - (round (t * (n : ℝ)) : ℝ)| := by
    calc |(round (t * (n : ℝ)) : ℝ)|
        = |(t * (n : ℝ)) - (t * (n : ℝ) - (round (t * (n : ℝ)) : ℝ))| := by ring_nf
      _ ≤ |t * (n : ℝ)| + |t * (n : ℝ) - (round (t * (n : ℝ)) : ℝ)| := abs_sub _ _
  rw [abs_mul, abs_of_pos hn_pos] at htri
  linarith

private lemma badlyApproximable_rat_translate_cubeRootTwo_nat (r₀ r₁ : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    let α := (2 : ℝ) ^ ((1 : ℝ) / 3)
    let t₀ := (r₀ : ℝ) + α
    let t₁ := (r₁ : ℝ) + α ^ 2
    let d : ℤ := ((r₀.den * r₁.den : ℕ) : ℤ)
    let u₀ : ℤ := r₀.num * (r₁.den : ℤ)
    let u₁ : ℤ := r₁.num * (r₀.den : ℤ)
    let S : ℝ := (d : ℝ) * (|t₀| + |t₁| + 2) + |(u₀ : ℝ)| + |(u₁ : ℝ)|
    1 / (86 * (d : ℝ) * S ^ 2) * (Real.sqrt n)⁻¹ ≤
      max (Real.distInt (t₀ * (n : ℝ))) (Real.distInt (t₁ * (n : ℝ))) := by
  intro α t₀ t₁ d u₀ u₁ S
  have hd_pos_nat : 0 < r₀.den * r₁.den := Nat.mul_pos r₀.pos r₁.pos
  have hd_pos_int : (0 : ℤ) < d := Nat.cast_pos.2 hd_pos_nat
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_int
  have hdr₀ : (d : ℝ) * (r₀ : ℝ) = (u₀ : ℝ) := by
    have hden : (r₀.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀.pos.ne'
    rw [Rat.cast_def]; dsimp [d, u₀]; push_cast; field_simp [hden]
  have hdr₁ : (d : ℝ) * (r₁ : ℝ) = (u₁ : ℝ) := by
    have hden : (r₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₁.pos.ne'
    rw [Rat.cast_def]; dsimp [d, u₁]; push_cast; field_simp [hden]
  have hS_ge_d : (d : ℝ) ≤ S := by
    dsimp [S]
    nlinarith [abs_nonneg t₀, abs_nonneg t₁, abs_nonneg (u₀ : ℝ), abs_nonneg (u₁ : ℝ)]
  have hS_pos : 0 < S := lt_of_lt_of_le hd_pos hS_ge_d
  set c : ℝ := 1 / (86 * (d : ℝ) * S ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set δ := max (Real.distInt (t₀ * (n : ℝ))) (Real.distInt (t₁ * (n : ℝ)))
  set p₀ : ℤ := round (t₀ * (n : ℝ))
  set p₁ : ℤ := round (t₁ * (n : ℝ))
  have hp₀_err : |t₀ * (n : ℝ) - (p₀ : ℝ)| ≤ δ := by rw [← Real.distInt_def]; exact le_max_left _ _
  have hp₁_err : |t₁ * (n : ℝ) - (p₁ : ℝ)| ≤ δ := by rw [← Real.distInt_def]; exact le_max_right _ _
  have hp₀_abs : |(p₀ : ℝ)| ≤ (|t₀| + 1) * (n : ℝ) := abs_round_mul_nat_le t₀ hn
  have hp₁_abs : |(p₁ : ℝ)| ≤ (|t₁| + 1) * (n : ℝ) := abs_round_mul_nat_le t₁ hn
  obtain ⟨z₀, z₁, z₂, hz_ne, hz₁_abs, hz₂_abs, hrel⟩ := exists_pigeonhole_mod_nat hn p₀ p₁
  have hrel_real : (z₀ : ℝ) * (n : ℝ) + (z₁ : ℝ) * (p₀ : ℝ) + (z₂ : ℝ) * (p₁ : ℝ) = 0 := by
    exact_mod_cast hrel
  have hz₀_abs : |(z₀ : ℝ)| ≤ (|t₀| + |t₁| + 2) * Real.sqrt n := by
    refine le_of_mul_le_mul_right ?_ hn_pos
    calc |(z₀ : ℝ)| * (n : ℝ)
        = |(z₀ : ℝ) * (n : ℝ)| := by rw [abs_mul, abs_of_pos hn_pos]
      _ = |-((z₁ : ℝ) * (p₀ : ℝ) + (z₂ : ℝ) * (p₁ : ℝ))| := by congr 1; linarith
      _ ≤ |(z₁ : ℝ)| * |(p₀ : ℝ)| + |(z₂ : ℝ)| * |(p₁ : ℝ)| := by
          rw [abs_neg, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ Real.sqrt n * ((|t₀| + 1) * (n : ℝ)) +
            Real.sqrt n * ((|t₁| + 1) * (n : ℝ)) := by gcongr
      _ = ((|t₀| + |t₁| + 2) * Real.sqrt n) * (n : ℝ) := by ring
  set a : ℤ := d * z₀ + u₀ * z₁ + u₁ * z₂
  set b : ℤ := d * z₁
  set c_int : ℤ := d * z₂
  have habc_ne : a ≠ 0 ∨ b ≠ 0 ∨ c_int ≠ 0 := by
    have hd_ne : d ≠ 0 := by omega
    rcases hz_ne with hz₁ | hz₂
    · exact Or.inr (Or.inl (mul_ne_zero hd_ne hz₁))
    · exact Or.inr (Or.inr (mul_ne_zero hd_ne hz₂))
  set B : ℝ := S * Real.sqrt n
  have ha_le : |(a : ℝ)| ≤ B := by
    dsimp [a, B]; push_cast
    calc |(d : ℝ) * (z₀ : ℝ) + (u₀ : ℝ) * (z₁ : ℝ) + (u₁ : ℝ) * (z₂ : ℝ)|
        ≤ |(d : ℝ) * (z₀ : ℝ) + (u₀ : ℝ) * (z₁ : ℝ)| + |(u₁ : ℝ) * (z₂ : ℝ)| := abs_add_le _ _
      _ ≤ (|(d : ℝ) * (z₀ : ℝ)| + |(u₀ : ℝ) * (z₁ : ℝ)|) + |(u₁ : ℝ) * (z₂ : ℝ)| := by
          gcongr; exact abs_add_le _ _
      _ = (d : ℝ) * |(z₀ : ℝ)| + |(u₀ : ℝ)| * |(z₁ : ℝ)| + |(u₁ : ℝ)| * |(z₂ : ℝ)| := by
          rw [abs_mul, abs_of_pos hd_pos, abs_mul, abs_mul]
      _ ≤ (d : ℝ) * ((|t₀| + |t₁| + 2) * Real.sqrt n) +
            |(u₀ : ℝ)| * Real.sqrt n + |(u₁ : ℝ)| * Real.sqrt n := by gcongr
      _ = S * Real.sqrt n := by dsimp [S]; ring
  have hb_le : |(b : ℝ)| ≤ B := by
    dsimp [b, B]; push_cast; rw [abs_mul, abs_of_pos hd_pos]
    exact mul_le_mul hS_ge_d hz₁_abs (abs_nonneg _) hS_pos.le
  have hc_le : |(c_int : ℝ)| ≤ B := by
    dsimp [c_int, B]; push_cast; rw [abs_mul, abs_of_pos hd_pos]
    exact mul_le_mul hS_ge_d hz₂_abs (abs_nonneg _) hS_pos.le
  have hcubic := one_div_43_mul_sq_le_abs_cubic_form habc_ne ha_le hb_le hc_le
  have hlin_eq : (a : ℝ) + (b : ℝ) * α + (c_int : ℝ) * α ^ 2 =
      (d : ℝ) * ((z₀ : ℝ) + (z₁ : ℝ) * t₀ + (z₂ : ℝ) * t₁) := by
    dsimp [a, b, c_int, t₀, t₁]; push_cast
    calc (d : ℝ) * (z₀ : ℝ) + (u₀ : ℝ) * (z₁ : ℝ) + (u₁ : ℝ) * (z₂ : ℝ) +
            (d : ℝ) * (z₁ : ℝ) * α + (d : ℝ) * (z₂ : ℝ) * α ^ 2
        = (d : ℝ) * (z₀ : ℝ) + ((d : ℝ) * (r₀ : ℝ)) * (z₁ : ℝ) +
            ((d : ℝ) * (r₁ : ℝ)) * (z₂ : ℝ) +
            (d : ℝ) * (z₁ : ℝ) * α + (d : ℝ) * (z₂ : ℝ) * α ^ 2 := by rw [hdr₀, hdr₁]
      _ = (d : ℝ) * ((z₀ : ℝ) + (z₁ : ℝ) * ((r₀ : ℝ) + α) +
            (z₂ : ℝ) * ((r₁ : ℝ) + α ^ 2)) := by ring
  rw [hlin_eq, abs_mul, abs_of_pos hd_pos,
    show B ^ 2 = S ^ 2 * (n : ℝ) by dsimp [B]; rw [mul_pow, Real.sq_sqrt hn_pos.le]] at hcubic
  have hn_lin_upper : (n : ℝ) * |(z₀ : ℝ) + (z₁ : ℝ) * t₀ + (z₂ : ℝ) * t₁| ≤
      2 * Real.sqrt n * δ := by
    have hid : (n : ℝ) * ((z₀ : ℝ) + (z₁ : ℝ) * t₀ + (z₂ : ℝ) * t₁) =
        (z₁ : ℝ) * (t₀ * (n : ℝ) - (p₀ : ℝ)) +
          (z₂ : ℝ) * (t₁ * (n : ℝ) - (p₁ : ℝ)) := by linarith
    calc (n : ℝ) * |(z₀ : ℝ) + (z₁ : ℝ) * t₀ + (z₂ : ℝ) * t₁|
        = |(n : ℝ) * ((z₀ : ℝ) + (z₁ : ℝ) * t₀ + (z₂ : ℝ) * t₁)| := by
          rw [abs_mul, abs_of_pos hn_pos]
      _ = |(z₁ : ℝ) * (t₀ * (n : ℝ) - (p₀ : ℝ)) +
            (z₂ : ℝ) * (t₁ * (n : ℝ) - (p₁ : ℝ))| := by rw [hid]
      _ ≤ |(z₁ : ℝ) * (t₀ * (n : ℝ) - (p₀ : ℝ))| +
            |(z₂ : ℝ) * (t₁ * (n : ℝ) - (p₁ : ℝ))| := abs_add_le _ _
      _ = |(z₁ : ℝ)| * |t₀ * (n : ℝ) - (p₀ : ℝ)| +
            |(z₂ : ℝ)| * |t₁ * (n : ℝ) - (p₁ : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ Real.sqrt n * δ + Real.sqrt n * δ := by
          have hδ0 : 0 ≤ δ := le_trans (Real.distInt_nonneg _) (le_max_left _ _)
          gcongr
      _ = 2 * Real.sqrt n * δ := by ring
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hmul_pos : 0 < 2 * (d : ℝ) * Real.sqrt n := by positivity
  refine le_of_mul_le_mul_right ?_ hmul_pos
  calc (c * (Real.sqrt n)⁻¹) * (2 * (d : ℝ) * Real.sqrt n)
      = (n : ℝ) * (1 / (43 * (S ^ 2 * (n : ℝ)))) := by
        dsimp [c]; field_simp [hsqrt_pos.ne', hd_pos.ne', hS_pos.ne', hn_pos.ne']; ring
    _ ≤ (n : ℝ) * ((d : ℝ) * |(z₀ : ℝ) + (z₁ : ℝ) * t₀ + (z₂ : ℝ) * t₁|) :=
        mul_le_mul_of_nonneg_left hcubic hn_pos.le
    _ = (d : ℝ) * ((n : ℝ) * |(z₀ : ℝ) + (z₁ : ℝ) * t₀ + (z₂ : ℝ) * t₁|) := by ring
    _ ≤ (d : ℝ) * (2 * Real.sqrt n * δ) := mul_le_mul_of_nonneg_left hn_lin_upper hd_pos.le
    _ = δ * (2 * (d : ℝ) * Real.sqrt n) := by ring

private lemma badlyApproximable_rat_translate_cubeRootTwo (r₀ r₁ : ℚ) :
    let α := (2 : ℝ) ^ ((1 : ℝ) / 3)
    let t₀ := (r₀ : ℝ) + α
    let t₁ := (r₁ : ℝ) + α ^ 2
    ∃ c > (0 : ℝ), ∀ (Y : ℝ), 0 < Y → ∀ y : ℤ, y ≠ 0 → |(y : ℝ)| ≤ Y →
      c * Y ^ (-(1 / 2 : ℝ)) ≤ max (Real.distInt (t₀ * y)) (Real.distInt (t₁ * y)) := by
  intro α t₀ t₁
  set d : ℤ := ((r₀.den * r₁.den : ℕ) : ℤ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by dsimp [d]; exact_mod_cast Nat.mul_pos r₀.pos r₁.pos
  set u₀ : ℤ := r₀.num * (r₁.den : ℤ)
  set u₁ : ℤ := r₁.num * (r₀.den : ℤ)
  set S : ℝ := (d : ℝ) * (|t₀| + |t₁| + 2) + |(u₀ : ℝ)| + |(u₁ : ℝ)|
  have hS_pos : 0 < S := by
    dsimp [S]; nlinarith [abs_nonneg t₀, abs_nonneg t₁, abs_nonneg (u₀ : ℝ), abs_nonneg (u₁ : ℝ)]
  set c : ℝ := 1 / (86 * (d : ℝ) * S ^ 2)
  refine ⟨c, by positivity, fun Y hY y hy_ne hyY ↦ ?_⟩
  set n : ℕ := y.natAbs
  have hn : 1 ≤ n := Int.natAbs_pos.2 hy_ne
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_eq_abs : (n : ℝ) = |(y : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hn_le_Y : (n : ℝ) ≤ Y := hn_eq_abs.trans_le hyY
  have hdist_eq (t : ℝ) : Real.distInt (t * (y : ℝ)) = Real.distInt (t * (n : ℝ)) := by
    rcases le_or_gt 0 (y : ℝ) with hy0 | hy0
    · have hy_r : (y : ℝ) = (n : ℝ) := by rw [hn_eq_abs, abs_of_nonneg hy0]
      rw [hy_r]
    · have hy_r : (y : ℝ) = -(n : ℝ) := by rw [hn_eq_abs, abs_of_neg hy0, neg_neg]
      rw [hy_r, mul_neg, Real.distInt_neg]
  rw [hdist_eq t₀, hdist_eq t₁]
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hrpow_le : Y ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt n)⁻¹ := by
    rw [Real.rpow_neg hY.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ hsqrt_pos (Real.sqrt_le_sqrt hn_le_Y)
  exact (mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans
    (badlyApproximable_rat_translate_cubeRootTwo_nat r₀ r₁ hn)

private lemma exists_badlyApproximablePair_abs_sub_lt (c₀ c₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ t₁ : ℝ, |t₀ - c₀| < δ ∧ |t₁ - c₁| < δ ∧
      ∃ c > (0 : ℝ), ∀ (Y : ℝ), 0 < Y → ∀ y : ℤ, y ≠ 0 → |(y : ℝ)| ≤ Y →
        c * Y ^ (-(1 / 2 : ℝ)) ≤ max (Real.distInt (t₀ * y)) (Real.distInt (t₁ * y)) := by
  set α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  obtain ⟨r₀, hr₀_lo, hr₀_hi⟩ := exists_rat_btwn (show c₀ - α - δ < c₀ - α + δ by linarith)
  obtain ⟨r₁, hr₁_lo, hr₁_hi⟩ :=
    exists_rat_btwn (show c₁ - α ^ 2 - δ < c₁ - α ^ 2 + δ by linarith)
  refine ⟨(r₀ : ℝ) + α, (r₁ : ℝ) + α ^ 2,
    abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩,
    badlyApproximable_rat_translate_cubeRootTwo r₀ r₁⟩

/-- **Density of Badly Approximable Pairs in Euclidean Open Balls**: every open ball of
`EuclideanSpace ℝ (Fin 2)` contains a point `t` with a constant `c > 0` such that
`c * Y ^ (-(1 / 2 : ℝ)) ≤ max (distInt (t 0 * y)) (distInt (t 1 * y))` for all `Y > 0` and all
nonzero integers `y` with `|y| ≤ Y`. -/
theorem exists_mem_ball_badlyApproximablePair_euclidean
    (center : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ Metric.ball center r,
      ∃ c > (0 : ℝ), ∀ (Y : ℝ), 0 < Y → ∀ y : ℤ, y ≠ 0 → |(y : ℝ)| ≤ Y →
        c * Y ^ (-(1 / 2 : ℝ)) ≤ max (Real.distInt (t 0 * y)) (Real.distInt (t 1 * y)) := by
  obtain ⟨t₀, t₁, ht₀, ht₁, c, hc_pos, hc⟩ :=
    exists_badlyApproximablePair_abs_sub_lt (center 0) (center 1) (half_pos hr)
  let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t₀, t₁]
  have ht_ball : t ∈ Metric.ball center r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖t - center‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [t, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs]
      have h0 : |t₀ - center 0| ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_nonneg (t₀ - center 0)]
      have h1 : |t₁ - center 1| ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_nonneg (t₁ - center 1)]
      nlinarith
    nlinarith [norm_nonneg (t - center)]
  exact ⟨t, ht_ball, c, hc_pos, hc⟩

/-- **Density of Badly Approximable Pairs in $L^\infty$ Open Balls of $\mathbb{R}^2$**: every open
ball of `Fin 2 → ℝ` contains a point `t` with a constant `c > 0` such that
`c * Y ^ (-(1 / 2 : ℝ)) ≤ max (distInt (t 0 * y)) (distInt (t 1 * y))` for all `Y > 0` and all
nonzero integers `y` with `|y| ≤ Y`. -/
theorem exists_mem_ball_badlyApproximablePair
    (center : Fin 2 → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ Metric.ball center r,
      ∃ c > (0 : ℝ), ∀ (Y : ℝ), 0 < Y → ∀ y : ℤ, y ≠ 0 → |(y : ℝ)| ≤ Y →
        c * Y ^ (-(1 / 2 : ℝ)) ≤ max (Real.distInt (t 0 * y)) (Real.distInt (t 1 * y)) := by
  obtain ⟨t₀, t₁, ht₀, ht₁, c, hc_pos, hc⟩ :=
    exists_badlyApproximablePair_abs_sub_lt (center 0) (center 1) hr
  let t : Fin 2 → ℝ := ![t₀, t₁]
  have ht_ball : t ∈ Metric.ball center r := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr, Fin.forall_fin_two]
    simpa [t, Real.norm_eq_abs] using ⟨ht₀, ht₁⟩
  exact ⟨t, ht_ball, c, hc_pos, hc⟩

end BadlyApproximablePairs

end Papers.arxiv_2607_06098

end
