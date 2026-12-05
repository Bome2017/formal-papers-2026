module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "How far from the edge
   need a population be to survive? A probability model", arXiv:2602.08712,
   https://arxiv.org/abs/2602.08712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Multi-Type Mean Generator, Spectrum, and Critical Rate Asymptotics

This module formalizes the linear-algebraic and spectral analysis of the multi-type branching
process representation of the branching random walk restricted to $I_N = \{-N, \dots, N\}$ (and on
finite homogeneous trees $T_{d, N}$), proved under standard Lean axioms.

By folding sites $x \in I_N$ according to their distance $|x| \in \{0, 1, \dots, N\}$ from the
origin, the mean offspring semigroup $M_N(t) = \exp(t A_N(\lambda))$ is governed by the
$(N + 1) \times (N + 1)$ tridiagonal generator $A_N(\lambda) = -I + \lambda C_N$.

## Main declarations

* `Papers.«arxiv-2602.08712».liggettAdjMatrix`: folded distance-type adjacency matrix $C_N$ on
  `Fin (N + 1)`.
* `Papers.«arxiv-2602.08712».liggettGenerator`: multi-type mean generator $A_N(\lambda)$ on
  `Fin (N + 1)`, satisfying $A_N(\lambda) = -I + \lambda C_N$.
* `Papers.«arxiv-2602.08712».liggettMeanMatrix`: mean offspring matrix semigroup
  $M_N(t) = \exp(t A_N(\lambda))$.
* `Papers.«arxiv-2602.08712».liggettAdjMatrix_mulVec_natAbs`: spatial-folding bridge identifying
  nearest-neighbor sums on $I_N \subset \mathbb{Z}$ with matrix-vector multiplication by $C_N$.
* `Papers.«arxiv-2602.08712».liggettCharpoly`: characteristic polynomial
  $f_N(x) = \det(x I - A_N(\lambda))$, together with its base cases and three-term recurrence
  $f_N(x) = (x + 1) f_{N - 1}(x) - \lambda^2 f_{N - 2}(x)$.
* `Papers.«arxiv-2602.08712».liggettEigenvalue` and
  `Papers.«arxiv-2602.08712».liggettPerronVec`: complete Chebyshev spectrum
  $-1 + 2 \lambda \cos((2k + 1)\pi / (2(N + 1)))$ and strictly positive principal eigenvector
  $j \mapsto \cos(j \pi / (2(N + 1)))$.
* `Papers.«arxiv-2602.08712».liggettCriticalRateAlg`: algebraic critical birth rate
  $\lambda_c(N) = 1 / (2 \cos(\pi / (2(N + 1))))$ for $N \ge 1$, proved to be the least
  $\lambda > 0$ for which $0$ is an eigenvalue of $A_N(\lambda)$, strictly decreasing on
  $[1, \infty)$ with $\lambda_c(1) = \sqrt{2}/2$, $\lambda_c(2) = \sqrt{3}/3$, and
  $\lim_{N \to \infty} \lambda_c(N) = 1/2$.
* `Papers.«arxiv-2602.08712».liggettTreeGenerator`,
  `Papers.«arxiv-2602.08712».liggettTreeCriticalRate`, and
  `Papers.«arxiv-2602.08712».tendsto_liggettTreeCriticalRate_scaling`: radial generator and
  critical birth rate on the finite homogeneous tree $T_{d, N}$, together with the sharp scaling
  limits at $d = 1$ versus $d \ge 2$.

## Source correspondence

* Section 4.3 (`main_15.tex`, lines 117–143): multi-type generator $A_N$, matrix exponential
  $M_N(t) = \exp(A_N t)$, characteristic polynomial recurrence for $f_N(x)$, eigenvalue shift
  $A_N = -I + \lambda C_N$, special values $\lambda_c(1) = \sqrt{2}/2$ and
  $\lambda_c(2) = \sqrt{3}/3$, strict lower bound $\lambda_c(N) > 1/2$, convergence
  $\lambda_c(N) \to 1/2$, and homogeneous-tree critical rate asymptotics.

## Formalization notes

* Line 142 of `main_15.tex` (arXiv:2602.08712v1) cites Liggett's asymptotic formula
  $\lim_{N \to \infty} N^2 (2 \sqrt{d} \lambda_c(N) - 1) = \pi^2 / 2$ and applies it at $d = 1$ in
  line 143 only to conclude $\lambda_c(N) \to 1/2$. For homogeneous trees $T_{d, N}$ of branching
  factor $d \ge 2$, the limit $N^2 (2 \sqrt{d} \lambda_c(d, N) - 1) \to \pi^2 / 2$ holds as stated
  (`tendsto_liggettTreeCriticalRate_scaling`), whereas at $d = 1$ on $I_N = \{-N, \dots, N\}$ one
  has $\lambda_c(N) = (2 \cos(\pi / (2(N + 1))))^{-1}$ and hence
  $\lim_{N \to \infty} N^2 (2 \lambda_c(N) - 1) = \pi^2 / 8$
  (`tendsto_sq_mul_two_liggettCriticalRateAlg_sub_one`), i.e. $\pi^2 / 2$ in diameter units
  $(2N)^2$ (`tendsto_two_mul_sq_mul_two_liggettCriticalRateAlg_sub_one`). Both $\lambda_c(N) > 1/2$
  and $\lim_{N \to \infty} \lambda_c(N) = 1/2$, as well as the main survival threshold result,
  remain unaffected.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_08712

open scoped Matrix

/-! ### 1. Folded Adjacency Matrix, Multi-Type Generator, and Spatial Folding -/

/-- The folded distance-type adjacency matrix $C_N$ on $\{0, 1, \dots, N\}$ counting neighbors in
$I_N = \{-N, \dots, N\}$ by distance from the origin: site $0$ has two neighbors at distance $1$,
each site at distance $1 \le j < N$ has one neighbor at $j - 1$ and one at $j + 1$, and boundary
sites at distance $N \ge 1$ have one neighbor at $N - 1$. -/
def liggettAdjMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j k ↦
    if j.1 = 0 ∧ k.1 = 1 then 2
    else if 1 ≤ j.1 ∧ j.1 + 1 = k.1 then 1
    else if j.1 = k.1 + 1 then 1
    else 0

/-- Definitional unfolding of `liggettAdjMatrix`. -/
theorem liggettAdjMatrix_def (N : ℕ) :
    liggettAdjMatrix N = Matrix.of fun j k ↦
      if j.1 = 0 ∧ k.1 = 1 then 2
      else if 1 ≤ j.1 ∧ j.1 + 1 = k.1 then 1
      else if j.1 = k.1 + 1 then 1
      else 0 := rfl

/-- Diagonal entries of the folded adjacency matrix $C_N$ vanish. -/
@[simp]
theorem liggettAdjMatrix_diag (N : ℕ) (j : Fin (N + 1)) : liggettAdjMatrix N j j = 0 := by
  unfold liggettAdjMatrix; rw [Matrix.of_apply]; split_ifs <;> first | rfl | omega

/-- Subdiagonal entries $C_N(j, k)$ with $j = k + 1$ equal $1$. -/
theorem liggettAdjMatrix_subdiag {N : ℕ} {j k : Fin (N + 1)} (h : j.1 = k.1 + 1) :
    liggettAdjMatrix N j k = 1 := by
  unfold liggettAdjMatrix; rw [Matrix.of_apply]; split_ifs <;> first | rfl | omega

/-- Superdiagonal entries $C_N(j, k)$ with $1 \le j$ and $j + 1 = k$ equal $1$. -/
theorem liggettAdjMatrix_superdiag {N : ℕ} {j k : Fin (N + 1)} (hj : 1 ≤ j.1) (hk : j.1 + 1 = k.1) :
    liggettAdjMatrix N j k = 1 := by
  unfold liggettAdjMatrix; rw [Matrix.of_apply]; split_ifs <;> first | rfl | omega

/-- At the origin $j = 0$, the transition multiplicity to distance $k = 1$ equals $2$. -/
theorem liggettAdjMatrix_zero_one {N : ℕ} {j k : Fin (N + 1)} (hj : j.1 = 0) (hk : k.1 = 1) :
    liggettAdjMatrix N j k = 2 := by
  unfold liggettAdjMatrix; rw [Matrix.of_apply]; split_ifs <;> first | rfl | omega

/-- The multi-type mean generator $A_N(\lambda)$ on `Fin (N + 1)` governing expected population
counts by distance from the origin in $I_N = \{-N, \dots, N\}$. -/
def liggettGenerator (N : ℕ) (lam : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j k ↦
    if j.1 = k.1 then -1
    else if j.1 = k.1 + 1 then lam
    else if 1 ≤ j.1 ∧ j.1 + 1 = k.1 then lam
    else if j.1 = 0 ∧ k.1 = 1 then 2 * lam
    else 0

/-- Definitional unfolding of `liggettGenerator`. -/
theorem liggettGenerator_def (N : ℕ) (lam : ℝ) :
    liggettGenerator N lam = Matrix.of fun j k ↦
      if j.1 = k.1 then -1
      else if j.1 = k.1 + 1 then lam
      else if 1 ≤ j.1 ∧ j.1 + 1 = k.1 then lam
      else if j.1 = 0 ∧ k.1 = 1 then 2 * lam
      else 0 := rfl

/-- Diagonal entries of $A_N(\lambda)$ equal the unit death rate $-1$. -/
@[simp]
theorem liggettGenerator_diag (N : ℕ) (lam : ℝ) (j : Fin (N + 1)) :
    liggettGenerator N lam j j = -1 := by
  unfold liggettGenerator; rw [Matrix.of_apply]; split_ifs <;> first | rfl | omega

/-- Subdiagonal entries $A_N(\lambda)(j, k)$ with $j = k + 1$ equal $\lambda$. -/
theorem liggettGenerator_subdiag {N : ℕ} (lam : ℝ) {j k : Fin (N + 1)} (h : j.1 = k.1 + 1) :
    liggettGenerator N lam j k = lam := by
  unfold liggettGenerator; rw [Matrix.of_apply]; split_ifs <;> first | rfl | omega

/-- Superdiagonal entries $A_N(\lambda)(j, k)$ with $1 \le j$ and $j + 1 = k$ equal $\lambda$. -/
theorem liggettGenerator_superdiag {N : ℕ} (lam : ℝ) {j k : Fin (N + 1)}
    (hj : 1 ≤ j.1) (hk : j.1 + 1 = k.1) : liggettGenerator N lam j k = lam := by
  unfold liggettGenerator; rw [Matrix.of_apply]; split_ifs <;> first | rfl | omega

/-- The origin-to-distance-$1$ entry $A_N(\lambda)(0, 1)$ equals $2 \lambda$. -/
theorem liggettGenerator_zero_one {N : ℕ} (lam : ℝ) {j k : Fin (N + 1)} (hj : j.1 = 0)
    (hk : k.1 = 1) : liggettGenerator N lam j k = 2 * lam := by
  unfold liggettGenerator; rw [Matrix.of_apply]; split_ifs <;> first | rfl | omega

/-- Non-neighbor off-diagonal entries of $A_N(\lambda)$ vanish. -/
theorem liggettGenerator_eq_zero_of_nonadj {N : ℕ} (lam : ℝ) {j k : Fin (N + 1)}
    (hdiag : j.1 ≠ k.1) (hsub : j.1 ≠ k.1 + 1) (hsup : ¬(1 ≤ j.1 ∧ j.1 + 1 = k.1))
    (h01 : ¬(j.1 = 0 ∧ k.1 = 1)) :
    liggettGenerator N lam j k = 0 := by
  unfold liggettGenerator; rw [Matrix.of_apply]; split_ifs <;> tauto

/-- Decomposition of the multi-type generator as $A_N(\lambda) = -I + \lambda C_N$. -/
theorem liggettGenerator_eq_neg_one_add_smul (N : ℕ) (lam : ℝ) :
    liggettGenerator N lam = -1 + lam • liggettAdjMatrix N := by
  ext j k
  simp only [liggettGenerator, liggettAdjMatrix, Matrix.add_apply, Matrix.neg_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.ext_iff]
  split_ifs <;> first | omega | ring

/-- The mean offspring matrix semigroup $M_N(t) = \exp(t A_N(\lambda))$ on `Fin (N + 1)`. -/
def liggettMeanMatrix (N : ℕ) (lam t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  NormedSpace.exp (t • liggettGenerator N lam)

/-- Definitional unfolding of `liggettMeanMatrix`. -/
theorem liggettMeanMatrix_def (N : ℕ) (lam t : ℝ) :
    liggettMeanMatrix N lam t = NormedSpace.exp (t • liggettGenerator N lam) := rfl

/-- At time $t = 0$, the mean offspring matrix $M_N(0)$ is the identity matrix. -/
@[simp]
theorem liggettMeanMatrix_zero (N : ℕ) (lam : ℝ) : liggettMeanMatrix N lam 0 = 1 := by
  simp [liggettMeanMatrix, NormedSpace.exp_zero]

/-- Factorization $M_N(t) = e^{-t} \exp(t \lambda C_N)$ separating unit-rate deaths from neighbor
births. -/
theorem liggettMeanMatrix_eq_exp_neg_smul (N : ℕ) (lam t : ℝ) :
    liggettMeanMatrix N lam t =
      Real.exp (-t) • NormedSpace.exp ((t * lam) • liggettAdjMatrix N) := by
  have hsplit :
      t • liggettGenerator N lam =
        (-t) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) + (t * lam) • liggettAdjMatrix N := by
    rw [liggettGenerator_eq_neg_one_add_smul, smul_add, smul_neg, neg_smul, smul_smul]
  have hcomm :
      Commute ((-t) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
        ((t * lam) • liggettAdjMatrix N) :=
    ((Commute.one_left (liggettAdjMatrix N)).smul_left (-t)).smul_right (t * lam)
  have hdiag :
      (-t) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) = Matrix.diagonal fun _ ↦ -t := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  have hexp_diag :
      NormedSpace.exp ((-t) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) =
        Matrix.diagonal fun _ ↦ Real.exp (-t) := by
    rw [hdiag, Matrix.exp_diagonal]
    congr 1; ext i; rw [Pi.exp_def, Real.exp_eq_exp_ℝ]
  rw [liggettMeanMatrix, hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp_diag,
    ← Matrix.smul_eq_diagonal_mul]

/-- Row $0$ evaluation of `liggettAdjMatrix (n + 1) *ᵥ g`. -/
private lemma liggettAdjMatrix_mulVec_zero_succ (n : ℕ) (g : Fin (n + 2) → ℝ)
    {j0 : Fin (n + 2)} (hj0 : j0.1 = 0) :
    (liggettAdjMatrix (n + 1) *ᵥ g) j0 = 2 * g ⟨1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let k1 : Fin (n + 2) := ⟨1, by omega⟩
  have hsum :
      (∑ k : Fin (n + 2), liggettAdjMatrix (n + 1) j0 k * g k) =
        liggettAdjMatrix (n + 1) j0 k1 * g k1 := by
    refine Finset.sum_eq_single k1 (fun k _ hk ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ _) hk)
    have hk1 : k.1 ≠ 1 := fun hv ↦ hk (Fin.ext hv)
    have hzero : liggettAdjMatrix (n + 1) j0 k = 0 := by
      unfold liggettAdjMatrix; rw [Matrix.of_apply]; split_ifs <;> first | rfl | omega
    exact mul_eq_zero_of_left hzero (g k)
  rw [hsum, liggettAdjMatrix_zero_one hj0 rfl]

/-- Row $m \ge 1$ evaluation of `liggettAdjMatrix N *ᵥ g` on `Fin (N + 1)`. -/
private lemma liggettAdjMatrix_mulVec_pos {N m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ N)
    (g : Fin (N + 1) → ℝ) :
    (liggettAdjMatrix N *ᵥ g) ⟨m, Nat.lt_succ_of_le hm_le⟩ =
      g ⟨m - 1, by omega⟩ +
        if h : m + 1 ≤ N then g ⟨m + 1, Nat.lt_succ_of_le h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  let j0 : Fin (N + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
  have hj0 : j0.1 = m := rfl
  let k_prev : Fin (N + 1) := ⟨m - 1, by omega⟩
  have hk_prev : k_prev.1 = m - 1 := rfl
  by_cases hnext : m + 1 ≤ N
  · let k_next : Fin (N + 1) := ⟨m + 1, Nat.lt_succ_of_le hnext⟩
    have hk_next : k_next.1 = m + 1 := rfl
    have hne : k_prev ≠ k_next := fun heq ↦ by
      have h := congr_arg Fin.val heq; rw [hk_prev, hk_next] at h; omega
    have hsum :
        (∑ k : Fin (N + 1), liggettAdjMatrix N j0 k * g k) =
          liggettAdjMatrix N j0 k_prev * g k_prev +
            liggettAdjMatrix N j0 k_next * g k_next := by
      refine (Finset.sum_subset (s₁ := {k_prev, k_next}) (Finset.subset_univ _)
        fun k _ hk ↦ ?_).symm.trans (Finset.sum_pair hne)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk1 : k.1 ≠ m - 1 := fun hv ↦ hk.1 (Fin.ext hv)
      have hk2 : k.1 ≠ m + 1 := fun hv ↦ hk.2 (Fin.ext hv)
      have hzero : liggettAdjMatrix N j0 k = 0 := by
        unfold liggettAdjMatrix; rw [Matrix.of_apply, hj0]; split_ifs <;> first | rfl | omega
      exact mul_eq_zero_of_left hzero (g k)
    rw [hsum, liggettAdjMatrix_subdiag (by rw [hj0, hk_prev]; omega),
      liggettAdjMatrix_superdiag hm_pos rfl, dite_eq_left_of_eq_true (eq_true hnext)]
    ring
  · have hsum :
        (∑ k : Fin (N + 1), liggettAdjMatrix N j0 k * g k) =
          liggettAdjMatrix N j0 k_prev * g k_prev := by
      refine Finset.sum_eq_single k_prev (fun k _ hk ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ _) hk)
      have hk1 : k.1 ≠ m - 1 := fun hv ↦ hk (Fin.ext hv)
      have hzero : liggettAdjMatrix N j0 k = 0 := by
        unfold liggettAdjMatrix; rw [Matrix.of_apply, hj0]
        have := k.2; split_ifs <;> first | rfl | omega
      exact mul_eq_zero_of_left hzero (g k)
    rw [hsum, liggettAdjMatrix_subdiag (by rw [hj0, hk_prev]; omega),
      dite_eq_right_of_eq_false (eq_false hnext)]
    ring

/-- Spatial-folding bridge lemma: summing any radial test function
$g : \mathrm{Fin}(N + 1) \to \mathbb{R}$ over the nearest neighbors of
$x \in I_N = \{-N, \dots, N\}$ that remain inside $I_N$ coincides with matrix-vector
multiplication by $C_N$ at $|x|$. -/
theorem liggettAdjMatrix_mulVec_natAbs (N : ℕ) (g : Fin (N + 1) → ℝ) {x : ℤ}
    (hx : x.natAbs ≤ N) :
    (if h1 : (x - 1).natAbs ≤ N then g ⟨(x - 1).natAbs, Nat.lt_succ_of_le h1⟩ else 0) +
      (if h2 : (x + 1).natAbs ≤ N then g ⟨(x + 1).natAbs, Nat.lt_succ_of_le h2⟩ else 0) =
      (liggettAdjMatrix N *ᵥ g) ⟨x.natAbs, Nat.lt_succ_of_le hx⟩ := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · set m := x.natAbs
    have hm_pos : 1 ≤ m := by omega
    have h1_abs : (x - 1).natAbs = m + 1 := by omega
    have h2_abs : (x + 1).natAbs = m - 1 := by omega
    have h2_le : (x + 1).natAbs ≤ N := by omega
    have hg2 : g ⟨(x + 1).natAbs, Nat.lt_succ_of_le h2_le⟩ = g ⟨m - 1, by omega⟩ :=
      congr_arg g (Fin.ext h2_abs)
    rw [liggettAdjMatrix_mulVec_pos hm_pos hx g, dite_eq_left_of_eq_true (eq_true h2_le), hg2,
      add_comm]
    congr 1
    by_cases hm1 : m + 1 ≤ N
    · have h1_le : (x - 1).natAbs ≤ N := by omega
      rw [dite_eq_left_of_eq_true (eq_true h1_le), dite_eq_left_of_eq_true (eq_true hm1)]
      exact congr_arg g (Fin.ext h1_abs)
    · have h1_nle : ¬(x - 1).natAbs ≤ N := by omega
      rw [dite_eq_right_of_eq_false (eq_false h1_nle), dite_eq_right_of_eq_false (eq_false hm1)]
  · rcases N with _ | n
    · simp [Matrix.mulVec, dotProduct, liggettAdjMatrix]
    · have h_le : 1 ≤ n + 1 := by omega
      change (if h1 : (1 : ℕ) ≤ n + 1 then g ⟨1, Nat.lt_succ_of_le h1⟩ else 0) +
        (if h2 : (1 : ℕ) ≤ n + 1 then g ⟨1, Nat.lt_succ_of_le h2⟩ else 0) =
        (liggettAdjMatrix (n + 1) *ᵥ g) ⟨0, Nat.lt_succ_of_le hx⟩
      rw [dite_eq_left_of_eq_true (eq_true h_le), liggettAdjMatrix_mulVec_zero_succ n g rfl]; ring
  · set m := x.natAbs
    have hm_pos : 1 ≤ m := by omega
    have h1_abs : (x - 1).natAbs = m - 1 := by omega
    have h2_abs : (x + 1).natAbs = m + 1 := by omega
    have h1_le : (x - 1).natAbs ≤ N := by omega
    have hg1 : g ⟨(x - 1).natAbs, Nat.lt_succ_of_le h1_le⟩ = g ⟨m - 1, by omega⟩ :=
      congr_arg g (Fin.ext h1_abs)
    rw [liggettAdjMatrix_mulVec_pos hm_pos hx g, dite_eq_left_of_eq_true (eq_true h1_le), hg1]
    congr 1
    by_cases hm1 : m + 1 ≤ N
    · have h2_le : (x + 1).natAbs ≤ N := by omega
      rw [dite_eq_left_of_eq_true (eq_true h2_le), dite_eq_left_of_eq_true (eq_true hm1)]
      exact congr_arg g (Fin.ext h2_abs)
    · have h2_nle : ¬(x + 1).natAbs ≤ N := by omega
      rw [dite_eq_right_of_eq_false (eq_false h2_nle), dite_eq_right_of_eq_false (eq_false hm1)]

/-- Indicator / neighbor-count specialization of spatial folding: for any $x \in I_N$ and distance
type $k \in \{0, \dots, N\}$, the number of neighbors $y \in \{x - 1, x + 1\} \cap I_N$ at distance
$|y| = k$ equals $C_N(|x|, k)$. -/
theorem liggettAdjMatrix_apply_eq_neighbor_count (N : ℕ) (k : Fin (N + 1)) {x : ℤ}
    (hx : x.natAbs ≤ N) :
    (if (x - 1).natAbs ≤ N ∧ (x - 1).natAbs = k.1 then (1 : ℝ) else 0) +
      (if (x + 1).natAbs ≤ N ∧ (x + 1).natAbs = k.1 then (1 : ℝ) else 0) =
      liggettAdjMatrix N ⟨x.natAbs, Nat.lt_succ_of_le hx⟩ k := by
  have h := liggettAdjMatrix_mulVec_natAbs N (Pi.single k 1) hx
  rw [show (liggettAdjMatrix N *ᵥ Pi.single k (1 : ℝ)) ⟨x.natAbs, Nat.lt_succ_of_le hx⟩ =
    liggettAdjMatrix N ⟨x.natAbs, Nat.lt_succ_of_le hx⟩ k by simp [Matrix.mulVec_single]] at h
  rw [← h]; congr 1 <;> · split_ifs <;> simp_all [Pi.single_apply, Fin.ext_iff]

/-! ### 2. Homogeneous-Tree & Interval Characteristic Polynomials and Three-Term Recurrence -/

/-- Radial multi-type mean generator on the finite homogeneous tree $T_{d, N}$ of branching factor
$d$ (where the root has $d + 1$ children at distance $1$, and every site at distance
$1 \le j < N$ has $1$ parent at $j - 1$ and $d$ children at $j + 1$). At $d = 1$ this coincides with
`liggettGenerator N lam` on $I_N$. -/
def liggettTreeGenerator (d N : ℕ) (lam : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j k ↦
    if j.1 = k.1 then -1
    else if j.1 = k.1 + 1 then lam
    else if 1 ≤ j.1 ∧ j.1 + 1 = k.1 then (d : ℝ) * lam
    else if j.1 = 0 ∧ k.1 = 1 then ((d + 1 : ℕ) : ℝ) * lam
    else 0

/-- Definitional unfolding of `liggettTreeGenerator`. -/
theorem liggettTreeGenerator_def (d N : ℕ) (lam : ℝ) :
    liggettTreeGenerator d N lam = Matrix.of fun j k ↦
      if j.1 = k.1 then -1
      else if j.1 = k.1 + 1 then lam
      else if 1 ≤ j.1 ∧ j.1 + 1 = k.1 then (d : ℝ) * lam
      else if j.1 = 0 ∧ k.1 = 1 then ((d + 1 : ℕ) : ℝ) * lam
      else 0 := rfl

/-- On the tree $T_{1, N} = I_N$ with branching factor $d = 1$, `liggettTreeGenerator 1 N lam`
equals `liggettGenerator N lam`. -/
@[simp]
theorem liggettTreeGenerator_one (N : ℕ) (lam : ℝ) :
    liggettTreeGenerator 1 N lam = liggettGenerator N lam := by
  ext j k
  simp only [liggettTreeGenerator, liggettGenerator, Matrix.of_apply, Nat.cast_one, one_mul]
  norm_num

/-- Index-independent entry formula for $x I - A_{d, N}(\lambda)$. -/
private def treeShiftedEntry (d : ℕ) (lam x : ℝ) (j k : ℕ) : ℝ :=
  if j = k then x + 1
  else if j = k + 1 then -lam
  else if 1 ≤ j ∧ j + 1 = k then -((d : ℝ) * lam)
  else if j = 0 ∧ k = 1 then -(((d + 1 : ℕ) : ℝ) * lam)
  else 0

private lemma treeShiftedEntry_eq_zero_of_gt (d : ℕ) (lam x : ℝ) {j k : ℕ} (h : k + 1 < j) :
    treeShiftedEntry d lam x j k = 0 := by
  unfold treeShiftedEntry; split_ifs <;> first | rfl | omega

private lemma scalar_sub_liggettTreeGenerator_apply (d N : ℕ) (lam x : ℝ) (j k : Fin (N + 1)) :
    (Matrix.scalar (Fin (N + 1)) x - liggettTreeGenerator d N lam) j k =
      treeShiftedEntry d lam x j.1 k.1 := by
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, liggettTreeGenerator,
    Matrix.of_apply, treeShiftedEntry, Fin.ext_iff]
  split_ifs <;> ring

private lemma det_scalar_sub_liggettTreeGenerator_succ_succ (d n : ℕ) (lam x : ℝ) :
    (Matrix.scalar (Fin (n + 3)) x - liggettTreeGenerator d (n + 2) lam).det =
      (x + 1) * (Matrix.scalar (Fin (n + 2)) x - liggettTreeGenerator d (n + 1) lam).det -
        (d : ℝ) * lam ^ 2 *
          (Matrix.scalar (Fin (n + 1)) x - liggettTreeGenerator d n lam).det := by
  let B (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.scalar (Fin (m + 1)) x - liggettTreeGenerator d m lam
  have hB (m : ℕ) (j k : Fin (m + 1)) : B m j k = treeShiftedEntry d lam x j.1 k.1 :=
    scalar_sub_liggettTreeGenerator_apply d m lam x j k
  change (B (n + 2)).det = (x + 1) * (B (n + 1)).det - (d : ℝ) * lam ^ 2 * (B n).det
  rw [Matrix.det_succ_row (B (n + 2)) (Fin.last (n + 2)), Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  have hsum0 :
      (∑ j : Fin (n + 1),
        (-1 : ℝ) ^ ((Fin.last (n + 2) : ℕ) + (j.castSucc.castSucc : ℕ)) *
          B (n + 2) (Fin.last (n + 2)) j.castSucc.castSucc *
          ((B (n + 2)).submatrix (Fin.last (n + 2)).succAbove
            j.castSucc.castSucc.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : B (n + 2) (Fin.last (n + 2)) j.castSucc.castSucc = 0 := by
      rw [hB, Fin.val_last, Fin.val_castSucc, Fin.val_castSucc]
      exact treeShiftedEntry_eq_zero_of_gt d lam x (Nat.succ_lt_succ j.2)
    rw [hj, mul_zero, zero_mul]
  have hsub₁ :
      (B (n + 2)).submatrix (Fin.last (n + 2)).succAbove (Fin.last (n + 2)).succAbove =
        B (n + 1) := by
    ext r c
    rw [Matrix.submatrix_apply, Fin.succAbove_last, hB, hB, Fin.val_castSucc, Fin.val_castSucc]
  have hlast_entry : B (n + 2) (Fin.last (n + 2)) (Fin.last (n + 2)) = x + 1 := by
    rw [hB]; simp [treeShiftedEntry]
  have hlast_sign : (-1 : ℝ) ^ ((Fin.last (n + 2) : ℕ) + (Fin.last (n + 2) : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
  let p : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  have hp_val : p.1 = n + 1 := by simp [p]
  have hp_entry : B (n + 2) (Fin.last (n + 2)) p = -lam := by
    rw [hB, Fin.val_last, hp_val]; unfold treeShiftedEntry; split_ifs <;> first | rfl | omega
  have hp_sign : (-1 : ℝ) ^ ((Fin.last (n + 2) : ℕ) + (p : ℕ)) = -1 := by
    rw [show (Fin.last (n + 2) : ℕ) + (p : ℕ) = 2 * (n + 1) + 1 by rw [Fin.val_last, hp_val]; omega,
      pow_add, pow_one, pow_mul]; norm_num
  let M' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    (B (n + 2)).submatrix (Fin.last (n + 2)).succAbove p.succAbove
  have hp_last : p.succAbove (Fin.last (n + 1)) = Fin.last (n + 2) := by
    rw [Fin.succAbove_of_le_castSucc _ _ (le_rfl : p ≤ (Fin.last (n + 1)).castSucc), Fin.succ_last]
  have hM'_det : M'.det = -((d : ℝ) * lam) * (B n).det := by
    rw [Matrix.det_succ_column M' (Fin.last (n + 1)), Fin.sum_univ_castSucc]
    have hcol0 :
        (∑ i : Fin (n + 1),
          (-1 : ℝ) ^ ((i.castSucc : ℕ) + (Fin.last (n + 1) : ℕ)) *
            M' i.castSucc (Fin.last (n + 1)) *
            (M'.submatrix i.castSucc.succAbove (Fin.last (n + 1)).succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : M' i.castSucc (Fin.last (n + 1)) = 0 := by
        have hi_lt : i.1 < n + 1 := i.2
        change B (n + 2) ((Fin.last (n + 2)).succAbove i.castSucc) (p.succAbove (Fin.last (n + 1)))
          = 0
        rw [Fin.succAbove_last, hp_last, hB, Fin.val_castSucc, Fin.val_castSucc, Fin.val_last]
        unfold treeShiftedEntry; split_ifs <;> first | rfl | omega
      rw [hi, mul_zero, zero_mul]
    have hM'_last : M' (Fin.last (n + 1)) (Fin.last (n + 1)) = -((d : ℝ) * lam) := by
      change B (n + 2) ((Fin.last (n + 2)).succAbove (Fin.last (n + 1)))
        (p.succAbove (Fin.last (n + 1))) = -((d : ℝ) * lam)
      rw [Fin.succAbove_last, hp_last, hB, Fin.val_castSucc, Fin.val_last, Fin.val_last]
      unfold treeShiftedEntry; split_ifs <;> first | rfl | omega
    have hM'_sign : (-1 : ℝ) ^ ((Fin.last (n + 1) : ℕ) + (Fin.last (n + 1) : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
    have hM'_sub :
        M'.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove = B n := by
      ext r c
      have hc_lt : c.castSucc.castSucc < p := by
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc, hp_val]; exact c.2
      change B (n + 2) ((Fin.last (n + 2)).succAbove ((Fin.last (n + 1)).succAbove r))
        (p.succAbove ((Fin.last (n + 1)).succAbove c)) = B n r c
      rw [Fin.succAbove_last, Fin.succAbove_last,
        Fin.succAbove_of_castSucc_lt p c.castSucc hc_lt, hB, hB]
      simp only [Fin.val_castSucc]
    rw [hcol0, zero_add, hM'_sign, one_mul, hM'_last, hM'_sub]
  change _ + _ * _ * M'.det + _ = _
  rw [hsum0, zero_add, hsub₁, hlast_entry, hlast_sign, hp_entry, hp_sign, hM'_det]; ring

/-- Base case $N = 0$ of the radial characteristic polynomial on $T_{d, 0}$:
$\det(x I - A_{d, 0}(\lambda)) = x + 1$. -/
theorem liggettTreeGenerator_charpoly_zero (d : ℕ) (lam : ℝ) :
    (liggettTreeGenerator d 0 lam).charpoly = Polynomial.X + 1 := by
  apply Polynomial.funext; intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_one, scalar_sub_liggettTreeGenerator_apply]
  simp [treeShiftedEntry]

/-- Base case $N = 1$ of the radial characteristic polynomial on $T_{d, 1}$:
$\det(x I - A_{d, 1}(\lambda)) = (x + 1)^2 - (d + 1) \lambda^2$. -/
theorem liggettTreeGenerator_charpoly_one (d : ℕ) (lam : ℝ) :
    (liggettTreeGenerator d 1 lam).charpoly =
      (Polynomial.X + 1) ^ 2 - Polynomial.C (((d + 1 : ℕ) : ℝ) * lam ^ 2) := by
  apply Polynomial.funext; intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  simp only [scalar_sub_liggettTreeGenerator_apply, Fin.val_zero, Fin.val_one, treeShiftedEntry,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C]
  norm_num; ring

/-- Three-term recurrence for the radial characteristic polynomial on $T_{d, n + 2}$:
$f_{d, n + 2}(x) = (x + 1) f_{d, n + 1}(x) - d \lambda^2 f_{d, n}(x)$. -/
theorem liggettTreeGenerator_charpoly_succ_succ (d n : ℕ) (lam : ℝ) :
    (liggettTreeGenerator d (n + 2) lam).charpoly =
      (Polynomial.X + 1) * (liggettTreeGenerator d (n + 1) lam).charpoly -
        Polynomial.C ((d : ℝ) * lam ^ 2) * (liggettTreeGenerator d n lam).charpoly := by
  apply Polynomial.funext; intro x
  simp only [Matrix.eval_charpoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    det_scalar_sub_liggettTreeGenerator_succ_succ]

/-- The characteristic polynomial $f_N(x) = \det(x I - A_N(\lambda))$ of the multi-type generator
on $I_N = \{-N, \dots, N\}$. -/
def liggettCharpoly (N : ℕ) (lam : ℝ) : Polynomial ℝ := (liggettGenerator N lam).charpoly

/-- Definitional unfolding of `liggettCharpoly`. -/
theorem liggettCharpoly_def (N : ℕ) (lam : ℝ) :
    liggettCharpoly N lam = (liggettGenerator N lam).charpoly := rfl

/-- Evaluating $f_N(x)$ gives the shifted determinant $\det(x I - A_N(\lambda))$. -/
theorem liggettCharpoly_eval (N : ℕ) (lam x : ℝ) :
    (liggettCharpoly N lam).eval x =
      (x • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - liggettGenerator N lam).det := by
  rw [liggettCharpoly, Matrix.eval_charpoly]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

/-- The characteristic polynomial $f_N(x)$ is monic for every $N$ and $\lambda$. -/
theorem liggettCharpoly_monic (N : ℕ) (lam : ℝ) : (liggettCharpoly N lam).Monic :=
  Matrix.charpoly_monic _

/-- The characteristic polynomial $f_N(x)$ has degree $N + 1$. -/
@[simp]
theorem liggettCharpoly_natDegree (N : ℕ) (lam : ℝ) :
    (liggettCharpoly N lam).natDegree = N + 1 := by simp [liggettCharpoly]

/-- Base case $f_0(x) = x + 1$ of the characteristic polynomial. -/
@[simp]
theorem liggettCharpoly_zero (lam : ℝ) : liggettCharpoly 0 lam = Polynomial.X + 1 := by
  rw [liggettCharpoly, ← liggettTreeGenerator_one, liggettTreeGenerator_charpoly_zero]

/-- Base case $f_1(x) = (x + 1)^2 - 2 \lambda^2$ of the characteristic polynomial. -/
theorem liggettCharpoly_one (lam : ℝ) :
    liggettCharpoly 1 lam = (Polynomial.X + 1) ^ 2 - Polynomial.C (2 * lam ^ 2) := by
  rw [liggettCharpoly, ← liggettTreeGenerator_one, liggettTreeGenerator_charpoly_one]; norm_num

/-- Three-term recurrence $f_{n + 2}(x) = (x + 1) f_{n + 1}(x) - \lambda^2 f_n(x)$. -/
theorem liggettCharpoly_succ_succ (n : ℕ) (lam : ℝ) :
    liggettCharpoly (n + 2) lam =
      (Polynomial.X + 1) * liggettCharpoly (n + 1) lam -
        Polynomial.C (lam ^ 2) * liggettCharpoly n lam := by
  simpa [liggettCharpoly, ← liggettTreeGenerator_one] using
    liggettTreeGenerator_charpoly_succ_succ 1 n lam

/-- Subtraction-indexed form $f_N(x) = (x + 1) f_{N - 1}(x) - \lambda^2 f_{N - 2}(x)$ for
$N \ge 2$. -/
theorem liggettCharpoly_rec {N : ℕ} (hN : 2 ≤ N) (lam : ℝ) :
    liggettCharpoly N lam =
      (Polynomial.X + 1) * liggettCharpoly (N - 1) lam -
        Polynomial.C (lam ^ 2) * liggettCharpoly (N - 2) lam := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simpa using liggettCharpoly_succ_succ n lam

/-! ### 3. Chebyshev Closed Form, Complete Spectrum, Positive Eigenvector, and Critical Rate -/

/-- Chebyshev evaluation identity
$f_N(2 \lambda \cos \theta - 1) = 2 \lambda^{N + 1} \cos((N + 1)\theta)$ derived from the
three-term recurrence. -/
theorem liggettCharpoly_eval_two_mul_cos_sub_one (N : ℕ) (lam θ : ℝ) :
    (liggettCharpoly N lam).eval (2 * lam * Real.cos θ - 1) =
      2 * lam ^ (N + 1) * Real.cos ((N + 1 : ℝ) * θ) := by
  induction N using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | n
    · simp
    · rw [liggettCharpoly_one]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
      rw [show ((1 : ℕ) + 1 : ℝ) * θ = 2 * θ by ring, Real.cos_two_mul]; ring
    · rw [liggettCharpoly_succ_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      push_cast
      have htrig :
          Real.cos (((n : ℝ) + 1 + 1 + 1) * θ) =
            2 * Real.cos θ * Real.cos (((n : ℝ) + 1 + 1) * θ) -
              Real.cos (((n : ℝ) + 1) * θ) := by
        rw [show ((n : ℝ) + 1 + 1 + 1) * θ = ((n : ℝ) + 1 + 1) * θ + θ by ring,
          show ((n : ℝ) + 1) * θ = ((n : ℝ) + 1 + 1) * θ - θ by ring,
          Real.cos_add, Real.cos_sub]
        ring
      rw [htrig]; ring

/-- The $k$-th eigenvalue $\mu_k = -1 + 2 \lambda \cos((2k + 1)\pi / (2(N + 1)))$ of the multi-type
generator $A_N(\lambda)$ for $k \in \{0, \dots, N\}$, ordered from largest to smallest when
$\lambda > 0$. -/
def liggettEigenvalue (N : ℕ) (lam : ℝ) (k : Fin (N + 1)) : ℝ :=
  -1 + 2 * lam * Real.cos (((2 * k.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N + 1 : ℝ)))

/-- Definitional unfolding of `liggettEigenvalue`. -/
theorem liggettEigenvalue_def (N : ℕ) (lam : ℝ) (k : Fin (N + 1)) :
    liggettEigenvalue N lam k =
      -1 + 2 * lam * Real.cos (((2 * k.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N + 1 : ℝ))) := rfl

private lemma cos_nat_mul_pi_add_pi_div_two (k : ℕ) :
    Real.cos ((k : ℝ) * Real.pi + Real.pi / 2) = 0 := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]; ring

private lemma sin_nat_mul_pi_add_pi_div_two (k : ℕ) :
    Real.sin ((k : ℝ) * Real.pi + Real.pi / 2) = (-1 : ℝ) ^ k := by
  rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add,
    Real.cos_nat_mul_pi]

/-- Every `liggettEigenvalue N lam k` is a root of `liggettCharpoly N lam`. -/
theorem liggettCharpoly_eval_liggettEigenvalue (N : ℕ) (lam : ℝ) (k : Fin (N + 1)) :
    (liggettCharpoly N lam).eval (liggettEigenvalue N lam k) = 0 := by
  let θ : ℝ := ((2 * k.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N + 1 : ℝ))
  rw [show liggettEigenvalue N lam k = 2 * lam * Real.cos θ - 1 by
    dsimp [liggettEigenvalue, θ]; ring, liggettCharpoly_eval_two_mul_cos_sub_one]
  have hN_ne : (N + 1 : ℝ) ≠ 0 := by positivity
  rw [show (N + 1 : ℝ) * θ = (k.1 : ℝ) * Real.pi + Real.pi / 2 by
    dsimp [θ]; push_cast; field_simp [hN_ne], cos_nat_mul_pi_add_pi_div_two, mul_zero]

/-- For $\lambda > 0$, `k ↦ liggettEigenvalue N lam k` is strictly decreasing on `Fin (N + 1)`. -/
theorem strictAnti_liggettEigenvalue {N : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    StrictAnti (liggettEigenvalue N lam) := by
  intro j k hjk
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 2 * (N + 1 : ℝ) := by positivity
  let θ : Fin (N + 1) → ℝ := fun i ↦ ((2 * i.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (N + 1 : ℝ))
  have hmem : ∀ i : Fin (N + 1), θ i ∈ Set.Icc 0 Real.pi := fun i ↦ by
    refine ⟨by positivity, (div_le_iff₀ hden).mpr ?_⟩
    have hi_nat : 2 * i.1 + 1 ≤ 2 * (N + 1) := by have := i.2; omega
    have hi : ((2 * i.1 + 1 : ℕ) : ℝ) ≤ 2 * (N + 1 : ℝ) := by exact_mod_cast hi_nat
    nlinarith
  have hθ_lt : θ j < θ k :=
    div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by have : j.1 < k.1 := hjk; omega)) hpi) hden
  have hcos_lt := Real.strictAntiOn_cos (hmem j) (hmem k) hθ_lt
  dsimp [liggettEigenvalue, θ] at hcos_lt ⊢; nlinarith

/-- Any monic polynomial over $\mathbb{R}$ of degree $m$ with $m$ pairwise distinct roots $r_k$ has
root set equal to $\{r_0, \dots, r_{m - 1}\}$. -/
private lemma eval_eq_zero_iff_of_monic_of_injective_roots {m : ℕ} {p : Polynomial ℝ}
    (hp_monic : p.Monic) (hp_deg : p.natDegree = m) {r : Fin m → ℝ}
    (hr_inj : Function.Injective r) (hr_root : ∀ k, p.eval (r k) = 0) (x : ℝ) :
    p.eval x = 0 ↔ ∃ k : Fin m, x = r k := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ hr_root k⟩
  by_contra! hne
  let s : Finset ℝ := insert x (Finset.univ.image r)
  have hx_notMem : x ∉ Finset.univ.image r := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k hk ↦ hne k hk.symm
  have hcard_s : s.card = m + 1 := by
    rw [Finset.card_insert_of_notMem hx_notMem, Finset.card_image_of_injective _ hr_inj,
      Finset.card_univ, Fintype.card_fin]
  have hsub : s ⊆ p.roots.toFinset := fun y hy ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_monic.ne_zero, Polynomial.IsRoot.def]
    simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨k, rfl⟩
    · exact hx
    · exact hr_root k
  have hle : s.card ≤ p.natDegree :=
    (Finset.card_le_card hsub).trans <|
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  omega

/-- Complete root characterization of $f_N(x)$ for $\lambda > 0$: its roots are precisely the
$N + 1$ Chebyshev values `liggettEigenvalue N lam k`. -/
theorem liggettCharpoly_eval_eq_zero_iff (N : ℕ) {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) :
    (liggettCharpoly N lam).eval μ = 0 ↔ ∃ k : Fin (N + 1), μ = liggettEigenvalue N lam k :=
  eval_eq_zero_iff_of_monic_of_injective_roots (liggettCharpoly_monic N lam)
    (liggettCharpoly_natDegree N lam) (strictAnti_liggettEigenvalue hlam).injective
    (liggettCharpoly_eval_liggettEigenvalue N lam) μ

private lemma hasEigenvalue_toLin'_iff_charpoly_eval_eq_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (μ : ℝ) : Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔ M.charpoly.eval μ = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', Polynomial.IsRoot.def]

/-- Complete spectrum of `liggettGenerator N lam` for $\lambda > 0$. -/
theorem hasEigenvalue_liggettGenerator_iff (N : ℕ) {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (liggettGenerator N lam)) μ ↔
      ∃ k : Fin (N + 1), μ = liggettEigenvalue N lam k := by
  rw [hasEigenvalue_toLin'_iff_charpoly_eval_eq_zero, ← liggettCharpoly_def,
    liggettCharpoly_eval_eq_zero_iff N hlam]

/-- Eigenvalue shift relation between $A_N(\lambda) = -I + \lambda C_N$ and $C_N$ for $\lambda > 0$:
$\mu$ is an eigenvalue of $A_N(\lambda)$ if and only if $\mu = -1 + \lambda \sigma$ for an
eigenvalue $\sigma$ of $C_N$. -/
theorem hasEigenvalue_liggettGenerator_iff_adjMatrix (N : ℕ) {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (liggettGenerator N lam)) μ ↔
      ∃ σ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (liggettAdjMatrix N)) σ ∧
        μ = -1 + lam * σ := by
  have hne : lam ≠ 0 := hlam.ne'
  constructor
  · intro hμ
    obtain ⟨v, hv_mem, hv_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hμ)
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
      liggettGenerator_eq_neg_one_add_smul, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec] at hv_mem
    refine ⟨(μ + 1) / lam, ?_, by field_simp [hne]; ring⟩
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨v, ?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext i
    have hi := congr_fun hv_mem i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    have hmul : lam * (liggettAdjMatrix N *ᵥ v) i = (μ + 1) * v i := by linarith
    calc
      (liggettAdjMatrix N *ᵥ v) i = (lam * (liggettAdjMatrix N *ᵥ v) i) / lam := by
        field_simp [hne]
      _ = (μ + 1) / lam * v i := by rw [hmul]; ring
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨v, hv_mem, hv_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hσ)
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_mem
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨v, ?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
      liggettGenerator_eq_neg_one_add_smul, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, hv_mem]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Explicit strictly positive principal eigenvector $v_N(j) = \cos(j \pi / (2(N + 1)))$ on
`Fin (N + 1)` associated with the top eigenvalue $\mu_0$ of $A_N(\lambda)$. -/
def liggettPerronVec (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  Real.cos ((j.1 : ℝ) * Real.pi / (2 * (N + 1 : ℝ)))

/-- Definitional unfolding of `liggettPerronVec`. -/
theorem liggettPerronVec_def (N : ℕ) (j : Fin (N + 1)) :
    liggettPerronVec N j = Real.cos ((j.1 : ℝ) * Real.pi / (2 * (N + 1 : ℝ))) := rfl

/-- Every coordinate of `liggettPerronVec N` is strictly positive. -/
theorem liggettPerronVec_pos (N : ℕ) (j : Fin (N + 1)) : 0 < liggettPerronVec N j := by
  apply Real.cos_pos_of_mem_Ioo
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 2 * (N + 1 : ℝ) := by positivity
  refine ⟨by linarith [show 0 ≤ (j.1 : ℝ) * Real.pi / (2 * (N + 1 : ℝ)) by positivity], ?_⟩
  rw [div_lt_div_iff₀ hden two_pos]
  have hj : (j.1 : ℝ) < (N + 1 : ℝ) := by exact_mod_cast j.2
  nlinarith

/-- Every coordinate of `liggettPerronVec N` is bounded above by $1$. -/
theorem liggettPerronVec_le_one (N : ℕ) (j : Fin (N + 1)) : liggettPerronVec N j ≤ 1 :=
  Real.cos_le_one _

/-- At the origin $j = 0$, the normalized Perron eigenvector equals $1$. -/
@[simp]
theorem liggettPerronVec_zero (N : ℕ) : liggettPerronVec N 0 = 1 := by simp [liggettPerronVec]

/-- Explicit eigenvector equation $C_N v_N = 2 \cos(\pi / (2(N + 1))) v_N$ for the folded adjacency
matrix. -/
theorem liggettAdjMatrix_mulVec_perronVec (N : ℕ) :
    liggettAdjMatrix N *ᵥ liggettPerronVec N =
      (2 * Real.cos (Real.pi / (2 * (N + 1 : ℝ)))) • liggettPerronVec N := by
  let θ : ℝ := Real.pi / (2 * (N + 1 : ℝ))
  rcases N with _ | n
  · ext j; fin_cases j
    simp [Matrix.mulVec, dotProduct, liggettAdjMatrix, Real.cos_pi_div_two]
  · ext j; simp only [Pi.smul_apply, smul_eq_mul]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
      rw [liggettAdjMatrix_mulVec_zero_succ n (liggettPerronVec (n + 1)) rfl,
        liggettPerronVec_zero, mul_one]; simp [liggettPerronVec]
    · have hj_le : j.1 ≤ n + 1 := Nat.le_of_lt_succ j.2
      change (liggettAdjMatrix (n + 1) *ᵥ liggettPerronVec (n + 1))
          ⟨j.1, Nat.lt_succ_of_le hj_le⟩ =
        2 * Real.cos θ * liggettPerronVec (n + 1) ⟨j.1, Nat.lt_succ_of_le hj_le⟩
      rw [liggettAdjMatrix_mulVec_pos hj_pos hj_le]
      have hprev :
          liggettPerronVec (n + 1) ⟨j.1 - 1, by omega⟩ = Real.cos (((j.1 : ℝ) - 1) * θ) := by
        simp only [liggettPerronVec, θ, Nat.cast_sub hj_pos, Nat.cast_one]; ring_nf
      have hcur :
          liggettPerronVec (n + 1) ⟨j.1, Nat.lt_succ_of_le hj_le⟩ = Real.cos ((j.1 : ℝ) * θ) := by
        simp only [liggettPerronVec, θ]; ring_nf
      have htrig :
          2 * Real.cos θ * Real.cos ((j.1 : ℝ) * θ) =
            Real.cos (((j.1 : ℝ) - 1) * θ) + Real.cos (((j.1 : ℝ) + 1) * θ) := by
        rw [show ((j.1 : ℝ) - 1) * θ = (j.1 : ℝ) * θ - θ by ring,
          show ((j.1 : ℝ) + 1) * θ = (j.1 : ℝ) * θ + θ by ring, Real.cos_sub, Real.cos_add]; ring
      by_cases hnext : j.1 + 1 ≤ n + 1
      · rw [dite_eq_left_of_eq_true (eq_true hnext), hprev, hcur,
          show liggettPerronVec (n + 1) ⟨j.1 + 1, Nat.lt_succ_of_le hnext⟩ =
            Real.cos (((j.1 : ℝ) + 1) * θ) by
            simp only [liggettPerronVec, θ, Nat.cast_add, Nat.cast_one]; ring_nf]
        exact htrig.symm
      · have hj_eq_top : j.1 = n + 1 := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnext), add_zero, hprev, hcur]
        have htop_zero : Real.cos (((j.1 : ℝ) + 1) * θ) = 0 := by
          have hden_ne : ((n + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
          rw [show ((j.1 : ℝ) + 1) * θ = Real.pi / 2 by
            dsimp [θ]; rw [hj_eq_top]; push_cast; field_simp [hden_ne], Real.cos_pi_div_two]
        linarith [htrig, htop_zero]

/-- Explicit eigenvector equation
$A_N(\lambda) v_N = (-1 + 2 \lambda \cos(\pi / (2(N + 1)))) v_N$ for the multi-type generator. -/
theorem liggettGenerator_mulVec_perronVec (N : ℕ) (lam : ℝ) :
    liggettGenerator N lam *ᵥ liggettPerronVec N =
      (-1 + 2 * lam * Real.cos (Real.pi / (2 * (N + 1 : ℝ)))) • liggettPerronVec N := by
  rw [liggettGenerator_eq_neg_one_add_smul, Matrix.add_mulVec, Matrix.neg_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, liggettAdjMatrix_mulVec_perronVec]
  ext j; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Algebraic critical birth rate $\lambda_c(N) = (2 \cos(\pi / (2(N + 1))))^{-1}$ for $N \ge 1$
(set to $0$ at $N = 0$ where $\cos(\pi / 2) = 0$). -/
def liggettCriticalRateAlg (N : ℕ) : ℝ :=
  if N = 0 then 0 else 1 / (2 * Real.cos (Real.pi / (2 * (N + 1 : ℝ))))

/-- Definitional unfolding of `liggettCriticalRateAlg`. -/
theorem liggettCriticalRateAlg_def (N : ℕ) :
    liggettCriticalRateAlg N =
      if N = 0 then 0 else 1 / (2 * Real.cos (Real.pi / (2 * (N + 1 : ℝ)))) := rfl

/-- At $N = 0$, `liggettCriticalRateAlg 0` takes the guarded value $0$. -/
@[simp]
theorem liggettCriticalRateAlg_zero : liggettCriticalRateAlg 0 = 0 := rfl

/-- Closed-form expression $\lambda_c(N) = 1 / (2 \cos(\pi / (2(N + 1))))$ for $N \ge 1$. -/
theorem liggettCriticalRateAlg_of_pos {N : ℕ} (hN : 1 ≤ N) :
    liggettCriticalRateAlg N = 1 / (2 * Real.cos (Real.pi / (2 * (N + 1 : ℝ)))) := by
  simp [liggettCriticalRateAlg, show N ≠ 0 by omega]

private lemma cos_pi_div_two_mul_succ_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < Real.cos (Real.pi / (2 * (N + 1 : ℝ))) := by
  apply Real.cos_pos_of_mem_Ioo
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 2 * (N + 1 : ℝ) := by positivity
  refine ⟨by linarith [div_pos hpi hden], (div_lt_div_iff₀ hden two_pos).mpr ?_⟩
  have hN_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; nlinarith

/-- For $N \ge 1$, the algebraic critical rate $\lambda_c(N)$ is strictly positive. -/
theorem liggettCriticalRateAlg_pos {N : ℕ} (hN : 1 ≤ N) : 0 < liggettCriticalRateAlg N := by
  rw [liggettCriticalRateAlg_of_pos hN]; have := cos_pi_div_two_mul_succ_pos hN; positivity

/-- Spectral survival threshold for $N \ge 1$ and $\lambda > 0$: the generator $A_N(\lambda)$ admits
a strictly positive eigenvalue if and only if $\lambda > \lambda_c(N)$. -/
theorem exists_pos_eigenvalue_liggettGenerator_iff {N : ℕ} (hN : 1 ≤ N) {lam : ℝ}
    (hlam : 0 < lam) :
    (∃ μ : ℝ, 0 < μ ∧ Module.End.HasEigenvalue (Matrix.toLin' (liggettGenerator N lam)) μ) ↔
      liggettCriticalRateAlg N < lam := by
  have hcos : 0 < Real.cos (Real.pi / (2 * (N + 1 : ℝ))) := cos_pi_div_two_mul_succ_pos hN
  have heig0 :
      liggettEigenvalue N lam 0 = -1 + 2 * lam * Real.cos (Real.pi / (2 * (N + 1 : ℝ))) := by
    simp [liggettEigenvalue]
  rw [liggettCriticalRateAlg_of_pos hN, div_lt_iff₀ (mul_pos two_pos hcos)]
  constructor
  · rintro ⟨μ, hμ_pos, hμ_eig⟩
    obtain ⟨k, rfl⟩ := (hasEigenvalue_liggettGenerator_iff N hlam μ).mp hμ_eig
    have hle := (strictAnti_liggettEigenvalue hlam).antitone (Fin.zero_le k)
    linarith [heig0]
  · intro hlt
    exact ⟨liggettEigenvalue N lam 0, by linarith [heig0],
      (hasEigenvalue_liggettGenerator_iff N hlam _).mpr ⟨0, rfl⟩⟩

/-- Variational characterization of $\lambda_c(N)$ for $N \ge 1$: it is the smallest $\lambda > 0$
such that $0$ is an eigenvalue of $A_N(\lambda)$. -/
theorem isLeast_liggettCriticalRateAlg {N : ℕ} (hN : 1 ≤ N) :
    IsLeast {lam : ℝ | 0 < lam ∧
      Module.End.HasEigenvalue (Matrix.toLin' (liggettGenerator N lam)) 0}
      (liggettCriticalRateAlg N) := by
  have hcos : 0 < Real.cos (Real.pi / (2 * (N + 1 : ℝ))) := cos_pi_div_two_mul_succ_pos hN
  have hpos : 0 < liggettCriticalRateAlg N := liggettCriticalRateAlg_pos hN
  refine ⟨⟨hpos, ?_⟩, ?_⟩
  · rw [hasEigenvalue_liggettGenerator_iff N hpos]
    refine ⟨0, ?_⟩
    rw [liggettEigenvalue_def, Fin.val_zero, liggettCriticalRateAlg_of_pos hN]
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul]; field_simp [hcos.ne']; ring
  · rintro lam ⟨hlam, h0⟩
    obtain ⟨k, hk⟩ := (hasEigenvalue_liggettGenerator_iff N hlam 0).mp h0
    have hle := (strictAnti_liggettEigenvalue hlam).antitone (Fin.zero_le k)
    have heig0 :
        liggettEigenvalue N lam 0 = -1 + 2 * lam * Real.cos (Real.pi / (2 * (N + 1 : ℝ))) := by
      simp [liggettEigenvalue]
    rw [liggettCriticalRateAlg_of_pos hN, div_le_iff₀ (mul_pos two_pos hcos)]; linarith

/-- Explicit critical rate on $I_1 = \{-1, 0, 1\}$: $\lambda_c(1) = \sqrt{2} / 2$. -/
@[simp]
theorem liggettCriticalRateAlg_one :
    liggettCriticalRateAlg 1 = Real.sqrt 2 / 2 := by
  rw [liggettCriticalRateAlg_of_pos le_rfl,
    show Real.pi / (2 * ((1 : ℕ) + 1 : ℝ)) = Real.pi / 4 by norm_num, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]; linarith

/-- Explicit critical rate on $I_2 = \{-2, -1, 0, 1, 2\}$: $\lambda_c(2) = \sqrt{3} / 3$. -/
@[simp]
theorem liggettCriticalRateAlg_two :
    liggettCriticalRateAlg 2 = Real.sqrt 3 / 3 := by
  rw [liggettCriticalRateAlg_of_pos (by omega),
    show Real.pi / (2 * ((2 : ℕ) + 1 : ℝ)) = Real.pi / 6 by norm_num, Real.cos_pi_div_six]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hne]; linarith

/-- For every $N \ge 1$, the critical rate on $I_N$ strictly exceeds the whole-line threshold
$1 / 2$. -/
theorem half_lt_liggettCriticalRateAlg {N : ℕ} (hN : 1 ≤ N) :
    1 / 2 < liggettCriticalRateAlg N := by
  rw [liggettCriticalRateAlg_of_pos hN]
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (N + 1 : ℝ))) := cos_pi_div_two_mul_succ_pos hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hangle_pos : 0 < Real.pi / (2 * (N + 1 : ℝ)) := by positivity
  have hangle_le : Real.pi / (2 * (N + 1 : ℝ)) ≤ Real.pi := by
    have hden : (2 : ℝ) ≤ 2 * (N + 1 : ℝ) := by
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
    exact (div_le_div_of_nonneg_left hpi.le two_pos hden).trans (by linarith)
  have hcos_lt : Real.cos (Real.pi / (2 * (N + 1 : ℝ))) < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hangle_pos.le, hangle_le⟩ hangle_pos
  exact one_div_lt_one_div_of_lt (mul_pos two_pos hcos_pos) (by linarith)

/-- Strict decreasing monotonicity of $N \mapsto \lambda_c(N)$ for $N \ge 1$. -/
theorem strictAntiOn_liggettCriticalRateAlg :
    StrictAntiOn liggettCriticalRateAlg (Set.Ici 1) := by
  intro m hm n hn hmn
  rw [Set.mem_Ici] at hm hn
  rw [liggettCriticalRateAlg_of_pos hm, liggettCriticalRateAlg_of_pos hn]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hangle_lt : Real.pi / (2 * (n + 1 : ℝ)) < Real.pi / (2 * (m + 1 : ℝ)) :=
    div_lt_div_of_pos_left hpi (by positivity)
      (by have : (m : ℝ) < n := Nat.cast_lt.mpr hmn; linarith)
  have hm_mem : Real.pi / (2 * (m + 1 : ℝ)) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    have hden : (2 : ℝ) ≤ 2 * (m + 1 : ℝ) := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith
    exact (div_le_div_of_nonneg_left hpi.le two_pos hden).trans (by linarith)
  have hcos_lt :=
    Real.strictAntiOn_cos ⟨by positivity, hangle_lt.le.trans hm_mem.2⟩ hm_mem hangle_lt
  exact one_div_lt_one_div_of_lt (mul_pos two_pos (cos_pi_div_two_mul_succ_pos hm)) (by linarith)

/-- For every $N \ge 1$, the critical rate satisfies $\lambda_c(N) \le \sqrt{2} / 2$. -/
theorem liggettCriticalRateAlg_le_sqrt_two_div_two {N : ℕ} (hN : 1 ≤ N) :
    liggettCriticalRateAlg N ≤ Real.sqrt 2 / 2 := by
  rw [← liggettCriticalRateAlg_one]
  exact strictAntiOn_liggettCriticalRateAlg.antitoneOn (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hN) hN

private lemma tendsto_const_div_linear_atTop (c a b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun N : ℕ ↦ c / (a * (N : ℝ) + b)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    ((Filter.Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)

/-- Convergence $\lim_{N \to \infty} \lambda_c(N) = 1 / 2$ of the finite-interval critical rate to
the whole-line threshold. -/
theorem tendsto_liggettCriticalRateAlg :
    Filter.Tendsto liggettCriticalRateAlg Filter.atTop (nhds (1 / 2)) := by
  have hangle : Filter.Tendsto (fun N : ℕ ↦ Real.pi / (2 * (N + 1 : ℝ))) Filter.atTop (nhds 0) := by
    rw [show (fun N : ℕ ↦ Real.pi / (2 * (N + 1 : ℝ))) =
      fun N : ℕ ↦ Real.pi / (2 * (N : ℝ) + 2) by ext N; ring]
    exact tendsto_const_div_linear_atTop Real.pi 2 2 two_pos
  have hcos :
      Filter.Tendsto (fun N : ℕ ↦ Real.cos (Real.pi / (2 * (N + 1 : ℝ)))) Filter.atTop
        (nhds 1) := by
    have hc : Filter.Tendsto Real.cos (nhds 0) (nhds 1) := by
      simpa only [Real.cos_zero] using Real.continuous_cos.tendsto 0
    exact hc.comp hangle
  have hmain :
      Filter.Tendsto (fun N : ℕ ↦ (2 * Real.cos (Real.pi / (2 * (N + 1 : ℝ))))⁻¹) Filter.atTop
        (nhds (1 / 2)) := by
    rw [show (1 / 2 : ℝ) = (2 * (1 : ℝ))⁻¹ by norm_num]
    exact ((tendsto_const_nhds (x := (2 : ℝ))).mul hcos).inv₀ (by norm_num)
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [liggettCriticalRateAlg_of_pos hN, one_div]

/-! ### 4. Asymptotic Scaling Limits at $d = 1$ vs Homogeneous Trees $T_{d, N}$ ($d \ge 2$) -/

/-- Small-angle limit $\lim_{\theta \to 0,\, \theta \ne 0} (1 - \cos \theta) / \theta^2 = 1 / 2$. -/
private lemma tendsto_one_sub_cos_div_sq_nhdsNE_zero :
    Filter.Tendsto (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
  have hhalf : Filter.Tendsto (fun x : ℝ ↦ x / 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
        ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_ne_zero (Set.mem_compl_singleton_iff.mp hx) two_ne_zero
  have hsin := Real.tendsto_sin_div_nhdsNE_zero.comp hhalf
  have hprod :
      Filter.Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.sin (x / 2) / (x / 2)) ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hsin.pow 2)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Set.mem_compl_singleton_iff] at hx
  have htrig : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [htrig]; field_simp [hx]

private lemma tendsto_nat_div_nat_add_const (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + c)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun N : ℕ ↦ 1 - c / (1 * (N : ℝ) + c)) Filter.atTop (nhds 1) := by
    simpa using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_linear_atTop c 1 c one_pos)
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (Nat.ceil |c|)] with N hN
  have hgt : |c| < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil |c|) (Nat.cast_lt.mpr hN)
  have hNc : (N : ℝ) + c ≠ 0 := by linarith [neg_abs_le c]
  field_simp [hNc]; ring

/-- Reusable small-angle secant scaling helper: if $0 < \theta_N < \pi / 2$ eventually,
$\theta_N \to 0$, and $N \theta_N \to L$, then $N^2 (1 / \cos \theta_N - 1) \to L^2 / 2$. -/
private lemma tendsto_sq_mul_one_div_cos_sub_one {θ : ℕ → ℝ} {L : ℝ}
    (hθ_pos : ∀ᶠ N in Filter.atTop, 0 < θ N)
    (hθ_lt : ∀ᶠ N in Filter.atTop, θ N < Real.pi / 2)
    (hθ_zero : Filter.Tendsto θ Filter.atTop (nhds 0))
    (hNθ : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * θ N) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * (1 / Real.cos (θ N) - 1))
      Filter.atTop (nhds (L ^ 2 / 2)) := by
  have hθ_ne : Filter.Tendsto θ Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hθ_zero, hθ_pos.mono fun _ h ↦ Set.mem_compl_singleton_iff.mpr h.ne'⟩
  have h2 :
      Filter.Tendsto (fun N : ℕ ↦ (1 - Real.cos (θ N)) / (θ N) ^ 2) Filter.atTop (nhds (1 / 2)) :=
    tendsto_one_sub_cos_div_sq_nhdsNE_zero.comp hθ_ne
  have hc : Filter.Tendsto Real.cos (nhds 0) (nhds 1) := by
    simpa only [Real.cos_zero] using Real.continuous_cos.tendsto 0
  have hcos : Filter.Tendsto (fun N : ℕ ↦ Real.cos (θ N)) Filter.atTop (nhds 1) := hc.comp hθ_zero
  have h3 : Filter.Tendsto (fun N : ℕ ↦ (Real.cos (θ N))⁻¹) Filter.atTop (nhds 1) := by
    rw [← inv_one]; exact hcos.inv₀ one_ne_zero
  have hprod :
      Filter.Tendsto
        (fun N : ℕ ↦ ((N : ℝ) * θ N) ^ 2 * ((1 - Real.cos (θ N)) / (θ N) ^ 2) *
          (Real.cos (θ N))⁻¹)
        Filter.atTop (nhds (L ^ 2 / 2)) := by
    rw [show L ^ 2 / 2 = L ^ 2 * (1 / 2) * 1 by ring]
    exact ((hNθ.pow 2).mul h2).mul h3
  refine hprod.congr' ?_
  filter_upwards [hθ_pos, hθ_lt] with N hpos hlt
  have hcos_pos : 0 < Real.cos (θ N) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
  field_simp [hpos.ne', hcos_pos.ne']

/-- Sharp scaling limit at $d = 1$ on $I_N = \{-N, \dots, N\}$:
$\lim_{N \to \infty} N^2 (2 \lambda_c(N) - 1) = \pi^2 / 8$. -/
theorem tendsto_sq_mul_two_liggettCriticalRateAlg_sub_one :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * (2 * liggettCriticalRateAlg N - 1))
      Filter.atTop (nhds (Real.pi ^ 2 / 8)) := by
  let θ : ℕ → ℝ := fun N ↦ Real.pi / (2 * (N + 1 : ℝ))
  have hθ_zero : Filter.Tendsto θ Filter.atTop (nhds 0) := by
    rw [show θ = fun N : ℕ ↦ Real.pi / (2 * (N : ℝ) + 2) by ext N; dsimp [θ]; ring]
    exact tendsto_const_div_linear_atTop Real.pi 2 2 two_pos
  have hNθ : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * θ N) Filter.atTop (nhds (Real.pi / 2)) := by
    rw [show (fun N : ℕ ↦ (N : ℝ) * θ N) =
      fun N : ℕ ↦ (Real.pi / 2) * ((N : ℝ) / ((N : ℝ) + 1)) by
      ext N; dsimp [θ]; have hne : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]]
    simpa using (tendsto_const_nhds (x := Real.pi / 2)).mul (tendsto_nat_div_nat_add_const 1)
  have hpos : ∀ᶠ N in Filter.atTop, 0 < θ N := by
    filter_upwards with N; dsimp [θ]; have := Real.pi_pos; positivity
  have hlt : ∀ᶠ N in Filter.atTop, θ N < Real.pi / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    dsimp [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    nlinarith [Real.pi_pos]
  have hsec := tendsto_sq_mul_one_div_cos_sub_one hpos hlt hθ_zero hNθ
  rw [show (Real.pi / 2) ^ 2 / 2 = Real.pi ^ 2 / 8 by ring] at hsec
  refine hsec.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [liggettCriticalRateAlg_of_pos hN]
  have hcos_ne : Real.cos (θ N) ≠ 0 := (cos_pi_div_two_mul_succ_pos hN).ne'
  change (N : ℝ) ^ 2 * (1 / Real.cos (θ N) - 1) =
    (N : ℝ) ^ 2 * (2 * (1 / (2 * Real.cos (θ N))) - 1)
  field_simp [hcos_ne]

/-- Diameter-scaled asymptotic limit on $I_N = \{-N, \dots, N\}$: in terms of the interval length
$2 N$, $\lim_{N \to \infty} (2 N)^2 (2 \lambda_c(N) - 1) = \pi^2 / 2$. -/
theorem tendsto_two_mul_sq_mul_two_liggettCriticalRateAlg_sub_one :
    Filter.Tendsto (fun N : ℕ ↦ ((2 * N : ℕ) : ℝ) ^ 2 * (2 * liggettCriticalRateAlg N - 1))
      Filter.atTop (nhds (Real.pi ^ 2 / 2)) := by
  rw [show (fun N : ℕ ↦ ((2 * N : ℕ) : ℝ) ^ 2 * (2 * liggettCriticalRateAlg N - 1)) =
      fun N : ℕ ↦ 4 * ((N : ℝ) ^ 2 * (2 * liggettCriticalRateAlg N - 1)) by ext N; push_cast; ring,
    show Real.pi ^ 2 / 2 = 4 * (Real.pi ^ 2 / 8) by ring]
  exact (tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_sq_mul_two_liggettCriticalRateAlg_sub_one

/-- Disproof of the unscaled $\pi^2 / 2$ constant at $d = 1$: the sequence
$N^2 (2 \lambda_c(N) - 1)$ does not converge to $\pi^2 / 2$. -/
theorem not_tendsto_sq_mul_two_liggettCriticalRateAlg_sub_one_pi_sq_div_two :
    ¬ Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * (2 * liggettCriticalRateAlg N - 1))
        Filter.atTop (nhds (Real.pi ^ 2 / 2)) := fun hbad ↦ by
  have heq := tendsto_nhds_unique tendsto_sq_mul_two_liggettCriticalRateAlg_sub_one hbad
  linarith [sq_pos_of_pos Real.pi_pos]

/-- Sine-form trigonometric evaluation of the radial characteristic polynomial on $T_{d, N}$ for
$d \ge 1$. -/
private lemma liggettTreeGenerator_charpoly_eval_cos_sin_form {d : ℕ} (hd : 1 ≤ d) (N : ℕ)
    (lam θ : ℝ) :
    Real.sin θ *
        (liggettTreeGenerator d N lam).charpoly.eval (2 * Real.sqrt d * lam * Real.cos θ - 1) =
      (Real.sqrt d * lam) ^ (N + 1) / (d : ℝ) *
        ((d : ℝ) * Real.sin (((N + 2 : ℕ) : ℝ) * θ) - Real.sin ((N : ℝ) * θ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hdl : (Real.sqrt d * lam) ^ 2 = (d : ℝ) * lam ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd_pos.le]
  induction N using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | n
    · rw [liggettTreeGenerator_charpoly_zero]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add,
        Nat.cast_zero, zero_mul, Real.sin_zero, sub_zero, pow_one, Nat.cast_ofNat]
      rw [Real.sin_two_mul]; field_simp [hd_ne]; ring
    · rw [liggettTreeGenerator_charpoly_one]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
      have hsin3 :
          Real.sin (((1 + 2 : ℕ) : ℝ) * θ) = Real.sin θ * (4 * Real.cos θ ^ 2 - 1) := by
        rw [show ((1 + 2 : ℕ) : ℝ) * θ = 2 * θ + θ by push_cast; ring,
          Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
        ring
      have hlhs :
          (2 * Real.sqrt d * lam * Real.cos θ - 1 + 1) ^ 2 =
            4 * (d : ℝ) * lam ^ 2 * Real.cos θ ^ 2 := by
        calc (2 * Real.sqrt d * lam * Real.cos θ - 1 + 1) ^ 2
            = 4 * (Real.sqrt d * lam) ^ 2 * Real.cos θ ^ 2 := by ring
          _ = 4 * (d : ℝ) * lam ^ 2 * Real.cos θ ^ 2 := by rw [hdl]; ring
      rw [hsin3, show Real.sin ((1 : ℕ) * θ) = Real.sin θ by simp, hlhs,
        show (1 : ℕ) + 1 = 2 from rfl, hdl]
      push_cast; field_simp [hd_ne]; ring
    · rw [liggettTreeGenerator_charpoly_succ_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
      have hlhs :
          Real.sin θ *
              ((2 * Real.sqrt d * lam * Real.cos θ - 1 + 1) *
                (liggettTreeGenerator d (n + 1) lam).charpoly.eval
                  (2 * Real.sqrt d * lam * Real.cos θ - 1) -
              (d : ℝ) * lam ^ 2 *
                (liggettTreeGenerator d n lam).charpoly.eval
                  (2 * Real.sqrt d * lam * Real.cos θ - 1)) =
            2 * Real.sqrt d * lam * Real.cos θ *
              (Real.sin θ *
                (liggettTreeGenerator d (n + 1) lam).charpoly.eval
                  (2 * Real.sqrt d * lam * Real.cos θ - 1)) -
            (Real.sqrt d * lam) ^ 2 *
              (Real.sin θ *
                (liggettTreeGenerator d n lam).charpoly.eval
                  (2 * Real.sqrt d * lam * Real.cos θ - 1)) := by rw [hdl]; ring
      rw [hlhs, ih (n + 1) (by omega), ih n (by omega)]
      have hsin_rec (k : ℕ) :
          Real.sin (((k + 2 : ℕ) : ℝ) * θ) =
            2 * Real.cos θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ) := by
        rw [show ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
          show (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
          Real.sin_add, Real.sin_sub]
        ring
      rw [hsin_rec (n + 2), hsin_rec n]; field_simp [hd_ne]; ring

/-- Trigonometric closed form for the radial characteristic polynomial on the homogeneous tree
$T_{d, N}$ ($d \ge 1$) evaluated at $x = 2 \sqrt{d} \lambda \cos \theta - 1$. -/
theorem liggettTreeGenerator_charpoly_eval_cos {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (lam θ : ℝ) :
    Real.sin θ *
        (liggettTreeGenerator d N lam).charpoly.eval (2 * Real.sqrt d * lam * Real.cos θ - 1) =
      (Real.sqrt d * lam) ^ (N + 1) / (d : ℝ) *
        (((d : ℝ) * Real.cos (2 * θ) - 1) * Real.sin ((N : ℝ) * θ) +
          (d : ℝ) * Real.sin (2 * θ) * Real.cos ((N : ℝ) * θ)) := by
  rw [liggettTreeGenerator_charpoly_eval_cos_sin_form hd N lam θ]; congr 1
  rw [show ((N + 2 : ℕ) : ℝ) * θ = (N : ℝ) * θ + 2 * θ by push_cast; ring, Real.sin_add]; ring

/-- Critical birth rate on the finite homogeneous tree $T_{d, N}$, defined as the infimum of
$\lambda > 0$ for which $0$ is a root of the radial characteristic polynomial
$f_{d, N}(x) = \det(x I - A_{d, N}(\lambda))$. -/
def liggettTreeCriticalRate (d N : ℕ) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ (liggettTreeGenerator d N lam).charpoly.eval 0 = 0}

/-- Definitional unfolding of `liggettTreeCriticalRate`. -/
theorem liggettTreeCriticalRate_def (d N : ℕ) :
    liggettTreeCriticalRate d N =
      sInf {lam : ℝ | 0 < lam ∧ (liggettTreeGenerator d N lam).charpoly.eval 0 = 0} :=
  rfl

/-- The set of positive critical-root parameters for `liggettTreeGenerator d N` is bounded below
by $0$. -/
theorem liggettTreeCriticalRate_set_bddBelow (d N : ℕ) :
    BddBelow {lam : ℝ | 0 < lam ∧ (liggettTreeGenerator d N lam).charpoly.eval 0 = 0} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- At $d = 1$ and $N \ge 1$, `liggettTreeCriticalRate 1 N` coincides with
`liggettCriticalRateAlg N`. -/
theorem liggettTreeCriticalRate_one {N : ℕ} (hN : 1 ≤ N) :
    liggettTreeCriticalRate 1 N = liggettCriticalRateAlg N := by
  have hset :
      {lam : ℝ | 0 < lam ∧ (liggettTreeGenerator 1 N lam).charpoly.eval 0 = 0} =
        {lam : ℝ | 0 < lam ∧
          Module.End.HasEigenvalue (Matrix.toLin' (liggettGenerator N lam)) 0} := by
    ext lam
    simp only [Set.mem_ofPred_eq, liggettTreeGenerator_one,
      hasEigenvalue_toLin'_iff_charpoly_eval_eq_zero]
  rw [liggettTreeCriticalRate_def, hset]
  exact (isLeast_liggettCriticalRateAlg hN).csInf_eq

/-- Auxiliary angular secular function $H_{d, N}(\theta) = d \sin((N + 2)\theta) - \sin(N\theta)$
governing the roots of $f_{d, N}$. -/
private def treeSecularFun (d N : ℕ) (θ : ℝ) : ℝ :=
  (d : ℝ) * Real.sin (((N + 2 : ℕ) : ℝ) * θ) - Real.sin ((N : ℝ) * θ)

private lemma continuous_treeSecularFun (d N : ℕ) : Continuous (treeSecularFun d N) := by
  unfold treeSecularFun; fun_prop

private lemma exists_root_Ioo_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hsign : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases lt_or_gt_of_ne (mul_ne_zero_iff.mp hsign.ne).1 with hfa_neg | hfa_pos
  · have hfb_pos : 0 < f b := pos_of_mul_neg_right hsign hfa_neg.le
    obtain ⟨x, hx_mem, hx_zero⟩ :=
      intermediate_value_Icc hab.le hf.continuousOn ⟨hfa_neg.le, hfb_pos.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx_mem.2 (by rintro rfl; linarith)⟩, hx_zero⟩
  · have hfb_neg : f b < 0 := neg_of_mul_neg_right hsign hfa_pos.le
    obtain ⟨x, hx_mem, hx_zero⟩ :=
      intermediate_value_Icc' hab.le hf.continuousOn ⟨hfb_neg.le, hfa_pos.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx_mem.2 (by rintro rfl; linarith)⟩, hx_zero⟩

/-- Existence of the principal secular angle $\theta_0 \in (\pi / (2(N + 2)), \pi / (N + 2))$ for
$d \ge 2$ and $N \ge 1$ together with the `IsLeast` characterization of the smallest positive root
$\lambda = (2 \sqrt{d} \cos \theta_0)^{-1}$. -/
private lemma exists_tree_principal_angle {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    ∃ θ₀ : ℝ,
      Real.pi / (2 * ((N + 2 : ℕ) : ℝ)) < θ₀ ∧
      θ₀ < Real.pi / ((N + 2 : ℕ) : ℝ) ∧
      treeSecularFun d N θ₀ = 0 ∧
      IsLeast {lam : ℝ | 0 < lam ∧ (liggettTreeGenerator d N lam).charpoly.eval 0 = 0}
        (1 / (2 * Real.sqrt d * Real.cos θ₀)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd_real : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hN2_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
  let ψ : ℕ → ℝ := fun k ↦ ((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * ((N + 2 : ℕ) : ℝ))
  have hψ_sign : ∀ k : ℕ, 1 ≤ (-1 : ℝ) ^ k * treeSecularFun d N (ψ k) := fun k ↦ by
    have hsin_k : Real.sin (((N + 2 : ℕ) : ℝ) * ψ k) = (-1 : ℝ) ^ k := by
      rw [show ((N + 2 : ℕ) : ℝ) * ψ k = (k : ℝ) * Real.pi + Real.pi / 2 by
        dsimp [ψ]; push_cast; field_simp [hN2_pos.ne'], sin_nat_mul_pi_add_pi_div_two]
    have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hle1 : (-1 : ℝ) ^ k * Real.sin ((N : ℝ) * ψ k) ≤ 1 :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact Real.abs_sin_le_one _
    have hexp :
        (-1 : ℝ) ^ k * treeSecularFun d N (ψ k) =
          (d : ℝ) - (-1 : ℝ) ^ k * Real.sin ((N : ℝ) * ψ k) := by
      unfold treeSecularFun; rw [hsin_k]
      calc (-1 : ℝ) ^ k * ((d : ℝ) * (-1 : ℝ) ^ k - Real.sin ((N : ℝ) * ψ k))
          = (d : ℝ) * ((-1 : ℝ) ^ k) ^ 2 - (-1 : ℝ) ^ k * Real.sin ((N : ℝ) * ψ k) := by ring
        _ = (d : ℝ) - (-1 : ℝ) ^ k * Real.sin ((N : ℝ) * ψ k) := by rw [hsq1, mul_one]
    linarith
  let α : ℝ := Real.pi / ((N + 2 : ℕ) : ℝ)
  have hψ0_pos : 0 < treeSecularFun d N (ψ 0) := by linarith [hψ_sign 0]
  have hα_neg : treeSecularFun d N α < 0 := by
    unfold treeSecularFun
    have h2_pos : 0 < (N : ℝ) * α := by
      have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); positivity
    have h2_lt : (N : ℝ) * α < Real.pi := by
      dsimp [α]; rw [← mul_div_assoc, div_lt_iff₀ hN2_pos]
      have : (N : ℝ) < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < N + 2)
      nlinarith
    rw [mul_div_cancel₀ Real.pi hN2_pos.ne', Real.sin_pi, mul_zero, zero_sub, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi h2_pos h2_lt
  have hψ0_lt_α : ψ 0 < α := by
    dsimp [ψ, α]; rw [div_lt_div_iff₀ (by positivity) hN2_pos]; push_cast; nlinarith
  obtain ⟨θ₀, ⟨hθ₀_lo, hθ₀_hi⟩, hθ₀_root⟩ :=
    exists_root_Ioo_of_mul_neg (continuous_treeSecularFun d N) hψ0_lt_α
      (mul_neg_of_pos_of_neg hψ0_pos hα_neg)
  have hψ_mono : StrictMono ψ := fun a b hab ↦
    div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hpi) (by positivity)
  have hex_rest : ∀ m : Fin N,
      ∃ θ ∈ Set.Ioo (ψ (m.1 + 1)) (ψ (m.1 + 2)), treeSecularFun d N θ = 0 := fun m ↦ by
    have hprod_pos :
        0 < ((-1 : ℝ) ^ (m.1 + 1) * treeSecularFun d N (ψ (m.1 + 1))) *
          ((-1 : ℝ) ^ (m.1 + 2) * treeSecularFun d N (ψ (m.1 + 2))) :=
      mul_pos (by linarith [hψ_sign (m.1 + 1)]) (by linarith [hψ_sign (m.1 + 2)])
    have hpow_neg : (-1 : ℝ) ^ (m.1 + 1) * (-1 : ℝ) ^ (m.1 + 2) = -1 := by
      rw [← pow_add, show (m.1 + 1) + (m.1 + 2) = 2 * (m.1 + 1) + 1 by omega,
        pow_add, pow_one, pow_mul]; norm_num
    have hmul_neg : treeSecularFun d N (ψ (m.1 + 1)) * treeSecularFun d N (ψ (m.1 + 2)) < 0 := by
      rw [show ((-1 : ℝ) ^ (m.1 + 1) * treeSecularFun d N (ψ (m.1 + 1))) *
          ((-1 : ℝ) ^ (m.1 + 2) * treeSecularFun d N (ψ (m.1 + 2))) =
          ((-1 : ℝ) ^ (m.1 + 1) * (-1 : ℝ) ^ (m.1 + 2)) *
            (treeSecularFun d N (ψ (m.1 + 1)) * treeSecularFun d N (ψ (m.1 + 2))) by ring,
        hpow_neg, neg_one_mul] at hprod_pos
      linarith
    exact exists_root_Ioo_of_mul_neg (continuous_treeSecularFun d N) (hψ_mono (by omega)) hmul_neg
  choose θ_rest hθ_rest_mem hθ_rest_root using hex_rest
  let θ_all : Fin (N + 1) → ℝ := Fin.cons θ₀ θ_rest
  have hθ_all_Ioo : ∀ k : Fin (N + 1), θ_all k ∈ Set.Ioo 0 Real.pi := by
    refine Fin.cases ?_ (fun m ↦ ?_)
    · simp only [θ_all, Fin.cons_zero, Set.mem_Ioo]
      have hα_lt_pi : α < Real.pi := by
        dsimp [α]; rw [div_lt_iff₀ hN2_pos]
        have : (1 : ℝ) < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < N + 2)
        nlinarith
      exact ⟨lt_trans (by dsimp [ψ]; positivity) hθ₀_lo, hθ₀_hi.trans hα_lt_pi⟩
    · simp only [θ_all, Fin.cons_succ, Set.mem_Ioo]
      have hlt_pi : ψ (m.1 + 2) < Real.pi := by
        dsimp [ψ]; rw [div_lt_iff₀ (by positivity)]
        have hm : ((2 * (m.1 + 2) + 1 : ℕ) : ℝ) < 2 * ((N + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by have := m.2; omega : 2 * (m.1 + 2) + 1 < 2 * (N + 2))
        nlinarith
      exact ⟨lt_trans (by dsimp [ψ]; positivity) (hθ_rest_mem m).1,
        (hθ_rest_mem m).2.trans hlt_pi⟩
  have hθ_all_root : ∀ k : Fin (N + 1), treeSecularFun d N (θ_all k) = 0 :=
    Fin.cases hθ₀_root hθ_rest_root
  have hα_lt_ψ1 : α < ψ 1 := by
    dsimp [α, ψ]; rw [div_lt_div_iff₀ hN2_pos (by positivity)]; push_cast; nlinarith
  have hθ_all_mono : StrictMono θ_all := fun i j hij ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨mi, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨mj, rfl⟩
      · exact absurd hij (lt_irrefl _)
      · exact (hθ₀_hi.trans hα_lt_ψ1).trans
          ((hψ_mono.monotone (by omega)).trans_lt (hθ_rest_mem mj).1)
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨mj, rfl⟩
      · exact absurd hij (Nat.not_lt_zero _)
      · have hmj : mi.1 < mj.1 := Fin.succ_lt_succ_iff.mp hij
        exact (hθ_rest_mem mi).2.trans
          ((hψ_mono.monotone (by omega)).trans_lt (hθ_rest_mem mj).1)
  have hchar_roots : ∀ {lam : ℝ}, 0 < lam → ∀ x : ℝ,
      (liggettTreeGenerator d N lam).charpoly.eval x = 0 ↔
        ∃ k : Fin (N + 1), x = 2 * Real.sqrt d * lam * Real.cos (θ_all k) - 1 := by
    intro lam hlam x
    let r : Fin (N + 1) → ℝ := fun k ↦ 2 * Real.sqrt d * lam * Real.cos (θ_all k) - 1
    have hr_anti : StrictAnti r := fun i j hij ↦ by
      have hcos_lt := Real.strictAntiOn_cos ⟨(hθ_all_Ioo i).1.le, (hθ_all_Ioo i).2.le⟩
        ⟨(hθ_all_Ioo j).1.le, (hθ_all_Ioo j).2.le⟩ (hθ_all_mono hij)
      have : 0 < 2 * Real.sqrt d * lam := by
        have : (0 : ℝ) < d := by positivity
        positivity
      dsimp [r]; nlinarith
    have hr_root : ∀ k : Fin (N + 1), (liggettTreeGenerator d N lam).charpoly.eval (r k) = 0 :=
      fun k ↦ by
        have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (hθ_all_Ioo k).1 (hθ_all_Ioo k).2
        have htrig :=
          liggettTreeGenerator_charpoly_eval_cos_sin_form (by omega : 1 ≤ d) N lam (θ_all k)
        change Real.sin (θ_all k) * (liggettTreeGenerator d N lam).charpoly.eval (r k) =
          (Real.sqrt d * lam) ^ (N + 1) / (d : ℝ) * treeSecularFun d N (θ_all k) at htrig
        rw [hθ_all_root k, mul_zero] at htrig
        exact (mul_eq_zero.mp htrig).resolve_left hsin_pos.ne'
    exact eval_eq_zero_iff_of_monic_of_injective_roots (Matrix.charpoly_monic _)
      (by simp) hr_anti.injective hr_root x
  have hcos0_pos : 0 < Real.cos θ₀ := by
    apply Real.cos_pos_of_mem_Ioo
    have hα_lt : α < Real.pi / 2 := by
      dsimp [α]; rw [div_lt_div_iff₀ hN2_pos two_pos]
      have : (2 : ℝ) < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < N + 2)
      nlinarith
    exact ⟨by linarith [show 0 < ψ 0 by dsimp [ψ]; positivity], hθ₀_hi.trans hα_lt⟩
  have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  let lam₀ : ℝ := 1 / (2 * Real.sqrt d * Real.cos θ₀)
  have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; positivity
  have hψ0_eq : ψ 0 = Real.pi / (2 * ((N + 2 : ℕ) : ℝ)) := by simp [ψ]
  refine ⟨θ₀, hψ0_eq ▸ hθ₀_lo, hθ₀_hi, hθ₀_root, ⟨⟨hlam₀_pos, ?_⟩, ?_⟩⟩
  · rw [hchar_roots hlam₀_pos 0]
    refine ⟨0, ?_⟩
    simp only [θ_all, Fin.cons_zero, lam₀]; field_simp [hsqrtd_pos.ne', hcos0_pos.ne']; ring
  · rintro lam ⟨hlam, h0⟩
    obtain ⟨k, hk⟩ := (hchar_roots hlam 0).mp h0
    have hcos_le : Real.cos (θ_all k) ≤ Real.cos θ₀ := by
      simpa only [θ_all, Fin.cons_zero] using
        Real.strictAntiOn_cos.antitoneOn ⟨(hθ_all_Ioo 0).1.le, (hθ_all_Ioo 0).2.le⟩
          ⟨(hθ_all_Ioo k).1.le, (hθ_all_Ioo k).2.le⟩ (hθ_all_mono.monotone (Fin.zero_le k))
    have hprod_ge : 1 ≤ lam * (2 * Real.sqrt d * Real.cos θ₀) := by
      have hcoeff_pos : 0 ≤ 2 * Real.sqrt d * lam := by positivity
      nlinarith
    exact (div_le_iff₀ (by positivity)).mpr hprod_ge

/-- For $d \ge 2$ and $N \ge 1$, the set of $\lambda > 0$ for which $0$ is a root of the radial
characteristic polynomial on $T_{d, N}$ is nonempty. -/
theorem liggettTreeCriticalRate_set_nonempty {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    {lam : ℝ | 0 < lam ∧ (liggettTreeGenerator d N lam).charpoly.eval 0 = 0}.Nonempty := by
  obtain ⟨_, -, -, -, hLeast⟩ := exists_tree_principal_angle hd hN; exact ⟨_, hLeast.1⟩

/-- For $d \ge 2$ and $N \ge 1$, `liggettTreeCriticalRate d N` is the least $\lambda > 0$ for which
$0$ is a root of the radial characteristic polynomial on $T_{d, N}$. -/
theorem isLeast_liggettTreeCriticalRate {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    IsLeast {lam : ℝ | 0 < lam ∧ (liggettTreeGenerator d N lam).charpoly.eval 0 = 0}
      (liggettTreeCriticalRate d N) := by
  obtain ⟨_, -, -, -, hLeast⟩ := exists_tree_principal_angle hd hN
  rwa [liggettTreeCriticalRate_def, hLeast.csInf_eq]

/-- For $d \ge 2$ and $N \ge 1$, `liggettTreeCriticalRate d N` is strictly positive. -/
theorem liggettTreeCriticalRate_pos {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    0 < liggettTreeCriticalRate d N :=
  (isLeast_liggettTreeCriticalRate hd hN).1.1

/-- Liggett's asymptotic critical-rate scaling on finite homogeneous trees $T_{d, N}$ of branching
factor $d \ge 2$:
$\lim_{N \to \infty} N^2 (2 \sqrt{d} \lambda_c(d, N) - 1) = \pi^2 / 2$. -/
theorem tendsto_liggettTreeCriticalRate_scaling {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ 2 * (2 * Real.sqrt d * liggettTreeCriticalRate d N - 1))
      Filter.atTop (nhds (Real.pi ^ 2 / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd_real : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  let θ : ℕ → ℝ := fun N ↦ Real.arccos (1 / (2 * Real.sqrt d * liggettTreeCriticalRate d N))
  have hα_lt_half {N : ℕ} (hN : 1 ≤ N) : Real.pi / ((N + 2 : ℕ) : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have : (2 : ℝ) < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < N + 2)
    nlinarith
  have hθ_props : ∀ {N : ℕ}, 1 ≤ N →
      Real.pi / (2 * ((N + 2 : ℕ) : ℝ)) < θ N ∧
      θ N < Real.pi / ((N + 2 : ℕ) : ℝ) ∧
      treeSecularFun d N (θ N) = 0 ∧
      2 * Real.sqrt d * liggettTreeCriticalRate d N = 1 / Real.cos (θ N) := fun {N} hN ↦ by
    obtain ⟨θ₀, hlo, hhi, hsec, hLeast⟩ := exists_tree_principal_angle hd hN
    have hθ₀_pos : 0 ≤ θ₀ := by
      linarith [show 0 < Real.pi / (2 * ((N + 2 : ℕ) : ℝ)) by positivity]
    have hθ₀_le_pi : θ₀ ≤ Real.pi :=
      hhi.le.trans (div_le_self hpi.le (by exact_mod_cast (by omega : 1 ≤ N + 2)))
    have hcos0_pos : 0 < Real.cos θ₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi.trans (hα_lt_half hN)⟩
    have hprod_eq : 2 * Real.sqrt d * liggettTreeCriticalRate d N = 1 / Real.cos θ₀ := by
      rw [liggettTreeCriticalRate_def, hLeast.csInf_eq]; field_simp [hsqrtd_pos.ne', hcos0_pos.ne']
    have hθ_eq : θ N = θ₀ := by
      dsimp [θ]; rw [hprod_eq, one_div_one_div, Real.arccos_cos hθ₀_pos hθ₀_le_pi]
    rw [hθ_eq]; exact ⟨hlo, hhi, hsec, hprod_eq⟩
  let δ : ℕ → ℝ := fun N ↦ Real.pi - ((N + 2 : ℕ) : ℝ) * θ N
  have hδ_bound : ∀ {N : ℕ}, 1 ≤ N → 0 ≤ δ N ∧ δ N ≤ Real.pi ^ 2 / ((N + 2 : ℕ) : ℝ) :=
    fun {N} hN ↦ by
      obtain ⟨hlo, hhi, hsec, -⟩ := hθ_props hN
      have hN2_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      have hδ_pos : 0 < δ N := by dsimp [δ]; linarith [(lt_div_iff₀' hN2_pos).mp hhi]
      have hδ_lt_half_pi : δ N < Real.pi / 2 := by
        dsimp [δ]; linarith [(div_lt_iff₀ (mul_pos two_pos hN2_pos)).mp hlo]
      have hs1 : Real.sin (((N + 2 : ℕ) : ℝ) * θ N) = Real.sin (δ N) := by
        rw [← Real.sin_pi_sub (δ N)]; congr 1; dsimp [δ]; ring
      have hs2 : Real.sin ((N : ℝ) * θ N) = Real.sin (δ N + 2 * θ N) := by
        rw [← Real.sin_pi_sub (δ N + 2 * θ N)]; congr 1; dsimp [δ]; push_cast; ring
      have hsin_eq : (d : ℝ) * Real.sin (δ N) = Real.sin (δ N + 2 * θ N) := by
        unfold treeSecularFun at hsec; rw [hs1, hs2] at hsec; linarith
      have hsinδ_pos : 0 < Real.sin (δ N) :=
        Real.sin_pos_of_pos_of_lt_pi hδ_pos (hδ_lt_half_pi.trans (by linarith))
      have hsin_diff : ((d : ℝ) - 1) * Real.sin (δ N) ≤ 2 * θ N := by
        have hadd := Real.sin_add (δ N) (2 * θ N)
        have hcosδ_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_lt_half_pi⟩
        have hθ_pos : 0 < θ N := lt_trans (by positivity) hlo
        have hterm1 : Real.sin (δ N) * (Real.cos (2 * θ N) - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hsinδ_pos.le (by linarith [Real.cos_le_one (2 * θ N)])
        have hterm2 : Real.cos (δ N) * Real.sin (2 * θ N) ≤ 2 * θ N := by
          rcases le_or_gt (Real.sin (2 * θ N)) 0 with hle | hgt
          · exact (mul_nonpos_of_nonneg_of_nonpos hcosδ_pos.le hle).trans (by linarith)
          · exact (mul_le_of_le_one_left hgt.le (Real.cos_le_one _)).trans
              (Real.sin_le (by linarith))
        linarith
      have hsinδ_le : Real.sin (δ N) ≤ 2 * Real.pi / ((N + 2 : ℕ) : ℝ) :=
        (by nlinarith : Real.sin (δ N) ≤ ((d : ℝ) - 1) * Real.sin (δ N)).trans
          (hsin_diff.trans (by rw [mul_div_assoc]; linarith))
      have hjordan := Real.mul_le_sin hδ_pos.le hδ_lt_half_pi.le
      refine ⟨hδ_pos.le, ?_⟩
      have hmul_pi :=
        mul_le_mul_of_nonneg_left (hjordan.trans hsinδ_le) (div_nonneg hpi.le two_pos.le)
      have hlhs : Real.pi / 2 * (2 / Real.pi * δ N) = δ N := by field_simp [hpi.ne']
      linarith [show Real.pi / 2 * (2 * Real.pi / ((N + 2 : ℕ) : ℝ)) =
        Real.pi ^ 2 / ((N + 2 : ℕ) : ℝ) by ring]
  have h_inv_lin (c : ℝ) :
      Filter.Tendsto (fun N : ℕ ↦ c / ((N + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    rw [show (fun N : ℕ ↦ c / ((N + 2 : ℕ) : ℝ)) = fun N : ℕ ↦ c / (1 * (N : ℝ) + 2) by
      ext N; push_cast; ring]
    exact tendsto_const_div_linear_atTop c 1 2 one_pos
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h_inv_lin (Real.pi ^ 2))
      (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact (hδ_bound hN).1)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact (hδ_bound hN).2)
  have hN2θ :
      Filter.Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ) * θ N) Filter.atTop (nhds Real.pi) := by
    rw [show (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ) * θ N) = fun N : ℕ ↦ Real.pi - δ N by
      ext N; dsimp [δ]; ring]
    simpa using (tendsto_const_nhds (x := Real.pi)).sub hδ_tendsto
  have hNθ : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * θ N) Filter.atTop (nhds Real.pi) := by
    have hprod :
        Filter.Tendsto (fun N : ℕ ↦ (((N + 2 : ℕ) : ℝ) * θ N) * ((N : ℝ) / ((N : ℝ) + 2)))
          Filter.atTop (nhds Real.pi) := by
      simpa using hN2θ.mul (tendsto_nat_div_nat_add_const 2)
    refine hprod.congr' ?_
    filter_upwards with N
    have hN2_ne : (N : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hN2_ne]
  have hθ_zero : Filter.Tendsto θ Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h_inv_lin Real.pi)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN
          exact (lt_trans (by positivity) (hθ_props hN).1).le)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact (hθ_props hN).2.1.le)
  have hpos : ∀ᶠ N in Filter.atTop, 0 < θ N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact lt_trans (by positivity) (hθ_props hN).1
  have hlt : ∀ᶠ N in Filter.atTop, θ N < Real.pi / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hθ_props hN).2.1.trans (hα_lt_half hN)
  refine (tendsto_sq_mul_one_div_cos_sub_one hpos hlt hθ_zero hNθ).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [(hθ_props hN).2.2.2]

end Papers.arxiv_2602_08712
