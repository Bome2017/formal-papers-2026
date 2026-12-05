module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Ferrante, "On the Lyapunov equation
   with the state matrix in companion form", arXiv:2606.16492 (v1),
   https://arxiv.org/abs/2606.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16492.Setup
public import Papers.arxiv_2606_16492.VandermondeEigen
public import PaperLib.Analysis.TotalPositivity.JacobiInverse

/-!
# Totally Positive Solutions of Companion-Form Lyapunov Equations

This module formalizes Section 5 (*Totally positive solutions*) of Augusto Ferrante, *"On the
Lyapunov equation with the state matrix in companion form"* (`arXiv:2606.16492v1`,
`Companion-Lyapunov.tex`):

1. **Pinkus total positivity and strict total positivity** (`IsPinkusTotallyPositive`,
   `IsPinkusStrictlyTotallyPositive`):
   Pinkus's convention calling a matrix *totally positive* when all its minors are nonnegative
   (`Matrix.IsTotallyNonnegRect`, equivalent to `Matrix.IsTotallyNonneg` on square matrices) and
   *strictly totally positive* when all its minors are strictly positive
   (`Matrix.IsTotallyPositive`).
2. **Section 5 $3 \times 3$ counterexample** (`counterexamplePoly`, `counterexampleA`,
   `counterexampleQ`, `counterexampleX`):
   for $a(s) = s^3 + \frac{13}{10} s^2 + \frac{2}{5} s + \frac{3}{100} = (s + \frac{3}{10})
   (s^2 + s + \frac{1}{10})$ (Hurwitz with three distinct negative real roots) and
   $Q = q q^\top$ with $q = [4, 36, 29]^\top$, we verify the exact rational solution $X$ of
   $X A + A^\top X = -Q$, evaluate its upper-left $2 \times 2$ minor ($4355916893 / 28812000 > 0$)
   and upper-right $2 \times 2$ minor ($-51562093 / 72030 < 0$), and conclude that $X$ is not
   totally nonnegative (`not_isTotallyNonneg_counterexampleX`,
   `exists_hurwitz_real_companion_not_isTotallyNonneg`).
3. **Positive-node Vandermonde factorization and total positivity theorem** (`posNodeVandermonde`,
   `posInvFactor`, `lyapunovSolution_rankOne_factorization`, `theorem_two`,
   `theorem_two_strict`):
   when $A$ has distinct negative real eigenvalues $-\lambda_0 > \dots > -\lambda_{n-1}$
   ($0 < \lambda_0 < \dots < \lambda_{n-1}$) and $q = \sum_{j=0}^{n-1} \alpha_j v_j$ has
   nonnegative coordinates $\alpha_j \ge 0$ in the eigenbasis $(v_j)$ of $A^\top$, the unique
   Lyapunov solution factors as $X = P_+ D_0 C_0 D_0 P_+^\top$, where
   $P_+ = D_{\pm} V_+^{-1} D_{\pm}$ is totally positive, $C_0 = ((\lambda_i + \lambda_j)^{-1})$
   is totally positive, and $D_0 = \mathrm{diag}(\alpha_j \prod_{k \neq j} |\lambda_k - \lambda_j|)$
   is diagonal with nonnegative entries. Consequently $X$ is totally nonnegative (Pinkus totally
   positive), and strictly totally positive when $\alpha_j > 0$ for all $j$.

## Main declarations

- `Papers.arxiv_2606_16492.IsPinkusTotallyPositive`,
  `Papers.arxiv_2606_16492.isPinkusTotallyPositive_def`,
  `Papers.arxiv_2606_16492.isPinkusTotallyPositive_iff`,
  `Papers.arxiv_2606_16492.isPinkusTotallyPositive_iff_isTotallyNonneg`,
  `Papers.arxiv_2606_16492.IsPinkusStrictlyTotallyPositive`,
  `Papers.arxiv_2606_16492.isPinkusStrictlyTotallyPositive_def`,
  `Papers.arxiv_2606_16492.isPinkusStrictlyTotallyPositive_iff`,
  `Papers.arxiv_2606_16492.IsPinkusStrictlyTotallyPositive.isPinkusTotallyPositive`.
- `Papers.arxiv_2606_16492.counterexamplePoly`,
  `Papers.arxiv_2606_16492.counterexampleA`,
  `Papers.arxiv_2606_16492.counterexampleQVec`,
  `Papers.arxiv_2606_16492.counterexampleQ`,
  `Papers.arxiv_2606_16492.counterexampleX`,
  `Papers.arxiv_2606_16492.counterexamplePoly_eq_mul`,
  `Papers.arxiv_2606_16492.counterexamplePoly_monic`,
  `Papers.arxiv_2606_16492.counterexamplePoly_natDegree`,
  `Papers.arxiv_2606_16492.counterexamplePoly_hasOnlyRealRoots`,
  `Papers.arxiv_2606_16492.counterexamplePoly_hurwitz`,
  `Papers.arxiv_2606_16492.counterexampleA_isHurwitzStable`,
  `Papers.arxiv_2606_16492.counterexampleA_hasOnlyRealEigenvalues`,
  `Papers.arxiv_2606_16492.counterexampleQ_posSemidef`,
  `Papers.arxiv_2606_16492.counterexampleX_lyapunov`,
  `Papers.arxiv_2606_16492.lyapunovSolution_counterexampleA_counterexampleQ`,
  `Papers.arxiv_2606_16492.counterexampleX_posSemidef`,
  `Papers.arxiv_2606_16492.counterexampleX_upperLeft_minor_eq`,
  `Papers.arxiv_2606_16492.counterexampleX_upperLeft_minor_pos`,
  `Papers.arxiv_2606_16492.counterexampleX_upperRight_minor_eq`,
  `Papers.arxiv_2606_16492.counterexampleX_upperRight_minor_neg`,
  `Papers.arxiv_2606_16492.not_isTotallyNonneg_counterexampleX`,
  `Papers.arxiv_2606_16492.not_isPinkusTotallyPositive_counterexampleX`,
  `Papers.arxiv_2606_16492.exists_hurwitz_real_companion_not_isTotallyNonneg`.
- `Papers.arxiv_2606_16492.posNodeVandermonde`,
  `Papers.arxiv_2606_16492.posNodeVandermonde_def`,
  `Papers.arxiv_2606_16492.posNodeVandermonde_apply`,
  `Papers.arxiv_2606_16492.posInvFactor`,
  `Papers.arxiv_2606_16492.posInvFactor_def`,
  `Papers.arxiv_2606_16492.negNodeVandermonde_eq_posNodeVandermonde_mul_altSign`,
  `Papers.arxiv_2606_16492.isUnit_posNodeVandermonde`,
  `Papers.arxiv_2606_16492.inv_posNodeVandermonde_eq_altSign_mul_inv`,
  `Papers.arxiv_2606_16492.inv_negNodeVandermonde_eq_altSign_mul_inv`,
  `Papers.arxiv_2606_16492.inv_negNodeVandermonde_eq_posInvFactor_mul_altSign`,
  `Papers.arxiv_2606_16492.isTotallyPositive_posInvFactor`,
  `Papers.arxiv_2606_16492.lyapunovSolution_eq_inv_negNodeVandermonde_mul`,
  `Papers.arxiv_2606_16492.lyapunovSolution_rankOne_factorization`,
  `Papers.arxiv_2606_16492.theorem_two`,
  `Papers.arxiv_2606_16492.isPinkusTotallyPositive_of_nonneg_eigen_coords`,
  `Papers.arxiv_2606_16492.theorem_two_strict`,
  `Papers.arxiv_2606_16492.isPinkusStrictlyTotallyPositive_of_pos_eigen_coords`,
  `Papers.arxiv_2606_16492.theorem_two_finTwo_witness`.

## Source correspondence

Corresponds to `Companion-Lyapunov.tex` (`arXiv:2606.16492v1`),
Section 5 (*Totally positive solutions*):
- Definition 5.1 (lines 424–428): `IsPinkusTotallyPositive`,
  `IsPinkusStrictlyTotallyPositive`, and their `_def`, `_iff`, and square-matrix bridge lemmas.
- Section 5 counterexample (lines 433–452): `counterexamplePoly`, `counterexampleA`,
  `counterexampleQVec`, `counterexampleQ`, `counterexampleX`, `counterexamplePoly_hurwitz`,
  `counterexamplePoly_hasOnlyRealRoots`, `counterexampleX_lyapunov`,
  `counterexampleX_upperLeft_minor_eq`, `counterexampleX_upperRight_minor_eq`,
  `not_isTotallyNonneg_counterexampleX`, `exists_hurwitz_real_companion_not_isTotallyNonneg`.
- Equation `\label{2intexX}` and factorization (lines 466–533): `posNodeVandermonde`,
  `posInvFactor`, `isTotallyPositive_posInvFactor`,
  `lyapunovSolution_eq_inv_negNodeVandermonde_mul`, `lyapunovSolution_rankOne_factorization`.
- Theorem 2 (lines 456–462): `theorem_two`, `isPinkusTotallyPositive_of_nonneg_eigen_coords`,
  and the strict refinement `theorem_two_strict`.

## Formalization Notes

- **Section 5 ($3 \times 3$ counterexample, `Companion-Lyapunov.tex`,
  line 452 in `arXiv:2606.16492v1`)**: For the companion matrix $A$ with characteristic polynomial
  $s^3 + \frac{13}{10} s^2 + \frac{2}{5} s + \frac{3}{100}$ and $Q = q q^\top$ with
  $q = [4, 36, 29]^\top$, the text states that the determinant of the $2 \times 2$ upper-left
  corner of the unique Lyapunov solution $X$ is negative. In exact rational arithmetic, the
  $2 \times 2$ upper-left minor of $X$ (rows $\{0, 1\}$, columns $\{0, 1\}$) is positive,
  $\det X[\{0, 1\} \mid \{0, 1\}] = \frac{4355916893}{28812000} > 0$, whereas the $2 \times 2$
  upper-right minor (rows $\{0, 1\}$, columns $\{1, 2\}$, and symmetrically the lower-left minor)
  is negative, $\det X[\{0, 1\} \mid \{1, 2\}] = -\frac{51562093}{72030} < 0$. The conclusion that
  $X$ is not totally nonnegative holds as stated.
-/

@[expose] public section

noncomputable section

open PaperLib Polynomial
open scoped Matrix BigOperators

namespace Papers.arxiv_2606_16492

/-! ### 1. Pinkus Total Positivity and Strict Total Positivity -/

section PinkusTotalPositivity

/-- A real $m \times n$ matrix $P$ is *Pinkus totally positive* if every finite minor of $P$
with strictly increasing row and column indices has nonnegative determinant. -/
def IsPinkusTotallyPositive {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  P.IsTotallyNonnegRect

/-- Definitional expansion of `IsPinkusTotallyPositive`. -/
theorem isPinkusTotallyPositive_def {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) :
    IsPinkusTotallyPositive P = P.IsTotallyNonnegRect := rfl

/-- Minor characterization of `IsPinkusTotallyPositive`. -/
theorem isPinkusTotallyPositive_iff {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) :
    IsPinkusTotallyPositive P ↔
      ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
        StrictMono rows → StrictMono cols → 0 ≤ (P.submatrix rows cols).det := Iff.rfl

/-- On square matrices, `IsPinkusTotallyPositive` coincides with `Matrix.IsTotallyNonneg`. -/
theorem isPinkusTotallyPositive_iff_isTotallyNonneg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    IsPinkusTotallyPositive P ↔ P.IsTotallyNonneg :=
  Matrix.isTotallyNonnegRect_iff_isTotallyNonneg P

/-- A real $m \times n$ matrix $P$ is *Pinkus strictly totally positive* if every finite minor of
$P$ with strictly increasing row and column indices has strictly positive determinant. -/
def IsPinkusStrictlyTotallyPositive {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  P.IsTotallyPositive

/-- Definitional expansion of `IsPinkusStrictlyTotallyPositive`. -/
theorem isPinkusStrictlyTotallyPositive_def {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) :
    IsPinkusStrictlyTotallyPositive P = P.IsTotallyPositive := rfl

/-- Minor characterization of `IsPinkusStrictlyTotallyPositive`. -/
theorem isPinkusStrictlyTotallyPositive_iff {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) :
    IsPinkusStrictlyTotallyPositive P ↔
      ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
        StrictMono rows → StrictMono cols → 0 < (P.submatrix rows cols).det := Iff.rfl

/-- Every Pinkus strictly totally positive matrix is Pinkus totally positive. -/
theorem IsPinkusStrictlyTotallyPositive.isPinkusTotallyPositive {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℝ} (h : IsPinkusStrictlyTotallyPositive P) :
    IsPinkusTotallyPositive P :=
  h.isTotallyNonnegRect

end PinkusTotalPositivity

/-! ### 2. $3 \times 3$ Counterexample to Total Nonnegativity -/

section Counterexample

/-- Characteristic polynomial $s^3 + \frac{13}{10} s^2 + \frac{2}{5} s + \frac{3}{100}$ of the
$3 \times 3$ companion matrix in Ferrante's counterexample to total nonnegativity. -/
def counterexamplePoly : ℝ[X] :=
  Polynomial.X ^ 3 + Polynomial.C (13 / 10) * Polynomial.X ^ 2 +
    Polynomial.C (2 / 5) * Polynomial.X + Polynomial.C (3 / 100)

/-- The $3 \times 3$ companion matrix associated with `counterexamplePoly`. -/
def counterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  companionTop 3 counterexamplePoly

/-- Forcing vector $q = [4, 36, 29]^\top$ in the $3 \times 3$ counterexample. -/
def counterexampleQVec : Fin 3 → ℝ := ![4, 36, 29]

/-- Rank-1 right-hand side matrix $Q = q q^\top$ in the $3 \times 3$ counterexample. -/
def counterexampleQ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec counterexampleQVec counterexampleQVec

/-- Exact rational solution $X$ of $X A + A^\top X = -Q$ for `counterexampleA` and
`counterexampleQ`. -/
def counterexampleX : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun
    | 0, 0 => 981187 / 29400
    | 0, 1 => 216649 / 735
    | 0, 2 => 800 / 3
    | 1, 0 => 216649 / 735
    | 1, 1 => 7667197 / 2940
    | 1, 2 => 692929 / 294
    | 2, 0 => 800 / 3
    | 2, 1 => 692929 / 294
    | 2, 2 => 314060 / 147

/-- Factorization of `counterexamplePoly` into linear and quadratic real factors. -/
theorem counterexamplePoly_eq_mul :
    counterexamplePoly =
      (Polynomial.X + Polynomial.C (3 / 10)) *
        (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 / 10)) := by
  have h1 : Polynomial.C (13 / 10 : ℝ) = Polynomial.C 1 + Polynomial.C (3 / 10) := by
    rw [← map_add]; norm_num
  have h2 : Polynomial.C (2 / 5 : ℝ) = Polynomial.C (1 / 10) + Polynomial.C (3 / 10) := by
    rw [← map_add]; norm_num
  have h3 : Polynomial.C (3 / 100 : ℝ) = Polynomial.C (3 / 10) * Polynomial.C (1 / 10) := by
    rw [← map_mul]; norm_num
  dsimp only [counterexamplePoly]
  rw [h1, h2, h3, map_one]
  ring

private lemma counterexampleQuad_degree_lt :
    (Polynomial.X + Polynomial.C (1 / 10 : ℝ)).degree < (Polynomial.X ^ 2 : ℝ[X]).degree := by
  rw [Polynomial.degree_X_pow]
  calc
    (Polynomial.X + Polynomial.C (1 / 10 : ℝ)).degree
        ≤ max Polynomial.X.degree (Polynomial.C (1 / 10 : ℝ)).degree :=
          Polynomial.degree_add_le _ _
    _ ≤ 1 := max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by norm_num))
    _ < (2 : ℕ) := by norm_num

private lemma counterexampleQuad_monic :
    (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 / 10 : ℝ)).Monic := by
  have h := (Polynomial.monic_X_pow 2).add_of_left counterexampleQuad_degree_lt
  simpa [add_assoc] using h

private lemma counterexampleQuad_natDegree :
    (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 / 10 : ℝ)).natDegree = 2 := by
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt counterexampleQuad_degree_lt,
    Polynomial.natDegree_X_pow]

/-- `counterexamplePoly` is monic. -/
theorem counterexamplePoly_monic : counterexamplePoly.Monic := by
  rw [counterexamplePoly_eq_mul]
  exact (Polynomial.monic_X_add_C (3 / 10)).mul counterexampleQuad_monic

/-- `counterexamplePoly` has degree $3$. -/
theorem counterexamplePoly_natDegree : counterexamplePoly.natDegree = 3 := by
  rw [counterexamplePoly_eq_mul,
    Polynomial.natDegree_mul (Polynomial.monic_X_add_C (3 / 10)).ne_zero
      counterexampleQuad_monic.ne_zero,
    Polynomial.natDegree_X_add_C, counterexampleQuad_natDegree]

private lemma counterexampleQuad_root_props {z : ℂ}
    (hz : z ^ 2 + z + ((1 / 10 : ℝ) : ℂ) = 0) :
    z.im = 0 ∧ z.re < 0 := by
  set w : ℂ := z + (1 / 2 : ℂ)
  have hcast : ((1 / 10 : ℝ) : ℂ) = (1 / 10 : ℂ) := by push_cast; ring
  have hw_sq : w ^ 2 = (3 / 20 : ℂ) := by
    dsimp [w]
    rw [hcast] at hz
    linear_combination hz
  have hre_sq : w.re ^ 2 - w.im ^ 2 = 3 / 20 := by
    have h := congrArg Complex.re hw_sq
    simpa [sq, Complex.mul_re] using h
  have him_mul : w.re * w.im = 0 := by
    have h := congrArg Complex.im hw_sq
    norm_num [sq, Complex.mul_im] at h
    linarith
  have hw_im : w.im = 0 := by
    rcases mul_eq_zero.mp him_mul with hre0 | him
    · rw [hre0] at hre_sq
      nlinarith [sq_nonneg w.im]
    · exact him
  have hw_re_sq : w.re ^ 2 = 3 / 20 := by
    rw [hw_im] at hre_sq
    linarith
  have hw_re_lt : w.re < 1 / 2 := by
    by_contra! hge
    nlinarith
  have hzim : z.im = 0 := by
    have h := congrArg Complex.im (show z = w - (1 / 2 : ℂ) by dsimp [w]; ring)
    simpa [hw_im] using h
  have hzre : z.re < 0 := by
    have h := congrArg Complex.re (show z = w - (1 / 2 : ℂ) by dsimp [w]; ring)
    simp only [Complex.sub_re] at h
    norm_num at h
    linarith
  exact ⟨hzim, hzre⟩

/-- All complex roots of `counterexamplePoly` are real. -/
theorem counterexamplePoly_hasOnlyRealRoots : HasOnlyRealRoots counterexamplePoly := by
  intro z hz
  rw [counterexamplePoly_eq_mul, map_mul, mul_eq_zero] at hz
  rcases hz with hlin | hquad
  · simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hlin
    have hzr : z = -((3 / 10 : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left hlin
    rw [hzr, Complex.neg_im, Complex.ofReal_im, neg_zero]
  · simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hquad
    exact (counterexampleQuad_root_props hquad).1

/-- `counterexamplePoly` is a Hurwitz polynomial. -/
theorem counterexamplePoly_hurwitz : IsHurwitzPoly counterexamplePoly := by
  intro z hz
  rw [counterexamplePoly_eq_mul, map_mul, mul_eq_zero] at hz
  rcases hz with hlin | hquad
  · simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hlin
    have hzr : z = -((3 / 10 : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left hlin
    rw [hzr, Complex.neg_re, Complex.ofReal_re]
    norm_num
  · simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hquad
    exact (counterexampleQuad_root_props hquad).2

/-- `counterexampleA` is Hurwitz stable. -/
theorem counterexampleA_isHurwitzStable : counterexampleA.IsHurwitzStable :=
  (isHurwitzStable_companionTop_iff counterexamplePoly_monic counterexamplePoly_natDegree).mpr
    counterexamplePoly_hurwitz

/-- `counterexampleA` has only real eigenvalues. -/
theorem counterexampleA_hasOnlyRealEigenvalues : HasOnlyRealEigenvalues counterexampleA :=
  (hasOnlyRealEigenvalues_companionTop_iff counterexamplePoly_monic
    counterexamplePoly_natDegree).mpr counterexamplePoly_hasOnlyRealRoots

/-- `counterexampleQ = q qᵀ` is positive semidefinite. -/
theorem counterexampleQ_posSemidef : counterexampleQ.PosSemidef := by
  simpa [counterexampleQ] using Matrix.posSemidef_vecMulVec_self_star counterexampleQVec

private lemma counterexampleA_eq_of :
    counterexampleA =
      Matrix.of fun
        | 0, 0 => 0
        | 0, 1 => 1
        | 0, 2 => 0
        | 1, 0 => 0
        | 1, 1 => 0
        | 1, 2 => 1
        | 2, 0 => -(3 / 100)
        | 2, 1 => -(2 / 5)
        | 2, 2 => -(13 / 10) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [counterexampleA, companionTop_apply, counterexamplePoly, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]

/-- `counterexampleX` solves the Lyapunov equation
$X A + A^\top X = -Q$ for `counterexampleA` and `counterexampleQ`. -/
theorem counterexampleX_lyapunov :
    counterexampleX * counterexampleA + counterexampleAᵀ * counterexampleX = -counterexampleQ := by
  rw [counterexampleA_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [counterexampleX, counterexampleQ, counterexampleQVec, Matrix.mul_apply,
      Fin.sum_univ_three] <;>
    norm_num

/-- The unique Lyapunov solution for `(counterexampleA, counterexampleQ)` is `counterexampleX`. -/
theorem lyapunovSolution_counterexampleA_counterexampleQ :
    lyapunovSolution counterexampleA counterexampleQ = counterexampleX :=
  lyapunovSolution_eq_of_eq counterexampleA_isHurwitzStable counterexampleX_lyapunov

/-- `counterexampleX` is positive semidefinite. -/
theorem counterexampleX_posSemidef : counterexampleX.PosSemidef := by
  rw [← lyapunovSolution_counterexampleA_counterexampleQ]
  exact posSemidef_lyapunovSolution counterexampleA_isHurwitzStable counterexampleQ_posSemidef

/-- Exact value of the $2 \times 2$ upper-left minor of `counterexampleX`. -/
theorem counterexampleX_upperLeft_minor_eq :
    (counterexampleX.submatrix (![0, 1] : Fin 2 → Fin 3) ![0, 1]).det =
      4355916893 / 28812000 := by
  rw [Matrix.det_fin_two]
  simp [counterexampleX]
  norm_num

/-- The $2 \times 2$ upper-left minor of `counterexampleX` is strictly positive. -/
theorem counterexampleX_upperLeft_minor_pos :
    0 < (counterexampleX.submatrix (![0, 1] : Fin 2 → Fin 3) ![0, 1]).det := by
  rw [counterexampleX_upperLeft_minor_eq]
  norm_num

/-- Exact value of the $2 \times 2$ upper-right minor (rows $\{0, 1\}$, columns $\{1, 2\}$) of
`counterexampleX`. -/
theorem counterexampleX_upperRight_minor_eq :
    (counterexampleX.submatrix (![0, 1] : Fin 2 → Fin 3) ![1, 2]).det =
      -51562093 / 72030 := by
  rw [Matrix.det_fin_two]
  simp [counterexampleX]
  norm_num

/-- The $2 \times 2$ upper-right minor of `counterexampleX` is strictly negative. -/
theorem counterexampleX_upperRight_minor_neg :
    (counterexampleX.submatrix (![0, 1] : Fin 2 → Fin 3) ![1, 2]).det < 0 := by
  rw [counterexampleX_upperRight_minor_eq]
  norm_num

/-- `counterexampleX` is not totally nonnegative. -/
theorem not_isTotallyNonneg_counterexampleX : ¬ counterexampleX.IsTotallyNonneg := by
  intro hTN
  have hrows : StrictMono (![0, 1] : Fin 2 → Fin 3) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hcols : StrictMono (![1, 2] : Fin 2 → Fin 3) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  exact not_le_of_gt counterexampleX_upperRight_minor_neg (hTN hrows hcols)

/-- `counterexampleX` is not Pinkus totally positive. -/
theorem not_isPinkusTotallyPositive_counterexampleX :
    ¬ IsPinkusTotallyPositive counterexampleX := by
  rw [isPinkusTotallyPositive_iff_isTotallyNonneg]
  exact not_isTotallyNonneg_counterexampleX

/-- There exist a dimension $n$, a monic real Hurwitz polynomial $a$ of degree $n$ with only
real roots, and positive semidefinite matrices $Q, X$ solving
$X\,\mathrm{companionTop}(n, a) + \mathrm{companionTop}(n, a)^\top X = -Q$ such that $X$ fails
total nonnegativity (and Pinkus total positivity). -/
theorem exists_hurwitz_real_companion_not_isTotallyNonneg :
    ∃ (n : ℕ) (a : ℝ[X]) (Q X : Matrix (Fin n) (Fin n) ℝ),
      a.Monic ∧ a.natDegree = n ∧ IsHurwitzPoly a ∧ HasOnlyRealRoots a ∧
      Q.PosSemidef ∧ X.PosSemidef ∧
      X * companionTop n a + (companionTop n a)ᵀ * X = -Q ∧
      ¬ X.IsTotallyNonneg ∧ ¬ IsPinkusTotallyPositive X :=
  ⟨3, counterexamplePoly, counterexampleQ, counterexampleX,
    counterexamplePoly_monic, counterexamplePoly_natDegree,
    counterexamplePoly_hurwitz, counterexamplePoly_hasOnlyRealRoots,
    counterexampleQ_posSemidef, counterexampleX_posSemidef,
    counterexampleX_lyapunov, not_isTotallyNonneg_counterexampleX,
    not_isPinkusTotallyPositive_counterexampleX⟩

end Counterexample

/-! ### 3. Positive-Node Vandermonde Factorization and Total Positivity -/

section TotallyPositiveSolutions

/-- The $n \times n$ Vandermonde matrix $V_+$ associated with positive nodes $\lambda_i$, having
$(i, j)$-entry $\lambda_i^j$. -/
def posNodeVandermonde {n : ℕ} (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vandermonde lam

/-- Definitional expansion of `posNodeVandermonde`. -/
theorem posNodeVandermonde_def {n : ℕ} (lam : Fin n → ℝ) :
    posNodeVandermonde lam = Matrix.vandermonde lam := rfl

/-- Entrywise evaluation of `posNodeVandermonde`. -/
@[simp, grind =]
theorem posNodeVandermonde_apply {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) :
    posNodeVandermonde lam i j = lam i ^ j.1 := rfl

/-- The alternating-sign conjugated inverse Vandermonde factor
$P_+ := D_{\pm} V_+^{-1} D_{\pm}$. -/
def posInvFactor {n : ℕ} (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.altSignMatrix n ℝ * (posNodeVandermonde lam)⁻¹ * Matrix.altSignMatrix n ℝ

/-- Definitional expansion of `posInvFactor`. -/
theorem posInvFactor_def {n : ℕ} (lam : Fin n → ℝ) :
    posInvFactor lam =
      Matrix.altSignMatrix n ℝ * (posNodeVandermonde lam)⁻¹ * Matrix.altSignMatrix n ℝ := rfl

/-- Relation $V = V_+ D_{\pm}$ between the negated-node and positive-node Vandermonde matrices. -/
theorem negNodeVandermonde_eq_posNodeVandermonde_mul_altSign {n : ℕ} (lam : Fin n → ℝ) :
    negNodeVandermonde lam = posNodeVandermonde lam * Matrix.altSignMatrix n ℝ :=
  negNodeVandermonde_eq_vandermonde_mul_altSign lam

/-- When `lam : Fin n → ℝ` is injective, `posNodeVandermonde lam` is a unit in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_posNodeVandermonde {n : ℕ} {lam : Fin n → ℝ} (hinj : Function.Injective lam) :
    IsUnit (posNodeVandermonde lam) := by
  have heq : posNodeVandermonde lam = negNodeVandermonde lam * Matrix.altSignMatrix n ℝ := by
    rw [negNodeVandermonde_eq_posNodeVandermonde_mul_altSign, Matrix.mul_assoc,
      Matrix.altSignMatrix_mul_self, Matrix.mul_one]
  rw [heq]
  exact (isUnit_negNodeVandermonde hinj).mul (Matrix.isUnit_altSignMatrix n ℝ)

/-- When `lam : Fin n → ℝ` is injective,
$V_+^{-1} = D_{\pm} V^{-1}$. -/
theorem inv_posNodeVandermonde_eq_altSign_mul_inv {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) :
    (posNodeVandermonde lam)⁻¹ = Matrix.altSignMatrix n ℝ * (negNodeVandermonde lam)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc, ← negNodeVandermonde_eq_posNodeVandermonde_mul_altSign,
    inv_negNodeVandermonde hinj, negNodeVandermonde_mul_vandermondeInvFormula hinj]

/-- When `lam : Fin n → ℝ` is injective,
$V^{-1} = D_{\pm} V_+^{-1}$. -/
theorem inv_negNodeVandermonde_eq_altSign_mul_inv {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) :
    (negNodeVandermonde lam)⁻¹ = Matrix.altSignMatrix n ℝ * (posNodeVandermonde lam)⁻¹ := by
  rw [inv_posNodeVandermonde_eq_altSign_mul_inv hinj, ← Matrix.mul_assoc,
    Matrix.altSignMatrix_mul_self, Matrix.one_mul]

/-- When `lam : Fin n → ℝ` is injective,
$V^{-1} = P_+ D_{\pm}$. -/
theorem inv_negNodeVandermonde_eq_posInvFactor_mul_altSign {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) :
    (negNodeVandermonde lam)⁻¹ = posInvFactor lam * Matrix.altSignMatrix n ℝ := by
  rw [posInvFactor_def, Matrix.mul_assoc, Matrix.altSignMatrix_mul_self,
    Matrix.mul_one, inv_negNodeVandermonde_eq_altSign_mul_inv hinj]

/-- For strictly increasing positive nodes `lam : Fin n → ℝ`, `posInvFactor lam` is totally
positive. -/
theorem isTotallyPositive_posInvFactor {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam) :
    (posInvFactor lam).IsTotallyPositive :=
  (Matrix.isTotallyPositive_vandermonde hlam_mono hlam_pos).altSign_inv

private lemma monic_natDegree_hurwitz_prod_X_add_C {n : ℕ} {lam : Fin n → ℝ}
    (hpos : ∀ i, 0 < lam i) :
    let a := ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))
    a.Monic ∧ a.natDegree = n ∧ IsHurwitzPoly a := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic Finset.univ
      (fun i ↦ Polynomial.X + Polynomial.C (lam i)) (fun i _ ↦ Polynomial.monic_X_add_C (lam i))
  · rw [Polynomial.natDegree_prod_of_monic Finset.univ _
      (fun i _ ↦ Polynomial.monic_X_add_C (lam i))]
    simp
  · intro z hz
    rw [map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, _, hi⟩ := hz
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hi
    have hzr : z = -((lam i : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left hi
    rw [hzr, Complex.neg_re, Complex.ofReal_re]
    exact neg_lt_zero.mpr (hpos i)

private lemma inv_negNodeVandermonde_mulVec_weight {n : ℕ} {lam : Fin n → ℝ}
    (hinj : Function.Injective lam) (α : Fin n → ℝ) :
    (negNodeVandermonde lam)⁻¹ *ᵥ (fun j ↦ α j * nodeDiffProd lam j) =
      ∑ j : Fin n, α j • companionEigenvector lam j := by
  rw [inv_negNodeVandermonde hinj]
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vandermondeInvFormula_apply, ← companionEigenvector_apply, Pi.smul_apply, smul_eq_mul]
  calc
    companionEigenvector lam j i / nodeDiffProd lam j * (α j * nodeDiffProd lam j)
        = α j * (companionEigenvector lam j i / nodeDiffProd lam j * nodeDiffProd lam j) := by
          ring
    _ = α j * companionEigenvector lam j i := by
          rw [div_mul_cancel₀ _ (nodeDiffProd_ne_zero hinj j)]

private lemma vecMulVec_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    Matrix.vecMulVec (M *ᵥ w) (M *ᵥ w) = M * Matrix.vecMulVec w w * Mᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma diagonal_cauchy_lyapunov_identity {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (w : Fin n → ℝ) :
    Matrix.diagonal w * Matrix.cauchyMatrix lam lam * Matrix.diagonal (fun k ↦ -lam k) *
        Matrix.diagonal w +
      Matrix.diagonal w * Matrix.diagonal (fun k ↦ -lam k) * Matrix.cauchyMatrix lam lam *
        Matrix.diagonal w =
      -Matrix.vecMulVec w w := by
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.cauchyMatrix_apply]
  have hsum_pos : lam i + lam j ≠ 0 := (add_pos (hlam_pos i) (hlam_pos j)).ne'
  have hcalc :
      w i * (lam i + lam j)⁻¹ * -lam j * w j + w i * -lam i * (lam i + lam j)⁻¹ * w j =
        -(w i * w j) * ((lam i + lam j) * (lam i + lam j)⁻¹) := by
    ring
  rw [hcalc, mul_inv_cancel₀ hsum_pos, mul_one]

/-- Intermediate eigenbasis factorization $X = V^{-1} D_w C_0 D_w V^{-\top}$ for rank-1
right-hand sides $Q = q q^\top$ with $q = \sum_j \alpha_j v_j$ and $w_j = \alpha_j p_j$. -/
theorem lyapunovSolution_eq_inv_negNodeVandermonde_mul {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hinj : Function.Injective lam) {a : ℝ[X]}
    (ha : a = ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))) (α : Fin n → ℝ) :
    let q : Fin n → ℝ := ∑ j : Fin n, α j • companionEigenvector lam j
    let w : Fin n → ℝ := fun j ↦ α j * nodeDiffProd lam j
    lyapunovSolution (companionTop n a) (Matrix.vecMulVec q q) =
      (negNodeVandermonde lam)⁻¹ * Matrix.diagonal w * Matrix.cauchyMatrix lam lam *
        Matrix.diagonal w * ((negNodeVandermonde lam)⁻¹)ᵀ := by
  intro q w
  obtain ⟨ha_monic, ha_deg, ha_hurw⟩ := monic_natDegree_hurwitz_prod_X_add_C hlam_pos
  rw [← ha] at ha_monic ha_deg ha_hurw
  have hA : (companionTop n a).IsHurwitzStable :=
    (isHurwitzStable_companionTop_iff ha_monic ha_deg).mpr ha_hurw
  apply lyapunovSolution_eq_of_eq hA
  let V : Matrix (Fin n) (Fin n) ℝ := negNodeVandermonde lam
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal w
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.cauchyMatrix lam lam
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun k ↦ -lam k)
  have hVV : V * V⁻¹ = 1 := by
    dsimp [V]
    rw [inv_negNodeVandermonde hinj, negNodeVandermonde_mul_vandermondeInvFormula hinj]
  have hVVT : V⁻¹ᵀ * Vᵀ = 1 := by
    rw [← Matrix.transpose_mul, hVV, Matrix.transpose_one]
  have hcomp : Matrix.companion n a = V⁻¹ * D * V :=
    companion_eq_inv_negNodeVandermonde_mul_diagonal hinj ha
  have hA_eq : companionTop n a = Vᵀ * D * V⁻¹ᵀ := by
    rw [companionTop_def, hcomp, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hAT_eq : (companionTop n a)ᵀ = V⁻¹ * D * V := by
    rw [companionTop_def, Matrix.transpose_transpose, hcomp]
  have hWD : W * D = D * W := by
    dsimp [W, D]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    ring
  have hterm1 :
      (V⁻¹ * W * C * W * V⁻¹ᵀ) * companionTop n a = V⁻¹ * (W * C * D * W) * V⁻¹ᵀ := by
    rw [hA_eq]
    have h1 :
        V⁻¹ * W * C * W * V⁻¹ᵀ * (Vᵀ * D * V⁻¹ᵀ) =
          V⁻¹ * (W * (C * ((W * ((V⁻¹ᵀ * Vᵀ) * D)) * V⁻¹ᵀ))) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hVVT, Matrix.one_mul, hWD]
    simp only [Matrix.mul_assoc]
  have hterm2 :
      (companionTop n a)ᵀ * (V⁻¹ * W * C * W * V⁻¹ᵀ) = V⁻¹ * (W * D * C * W) * V⁻¹ᵀ := by
    rw [hAT_eq]
    have h1 :
        (V⁻¹ * D * V) * (V⁻¹ * W * C * W * V⁻¹ᵀ) =
          V⁻¹ * (((D * (V * V⁻¹)) * W) * (C * (W * V⁻¹ᵀ))) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hVV, Matrix.mul_one, ← hWD]
    simp only [Matrix.mul_assoc]
  have hq_eq : V⁻¹ *ᵥ w = q := inv_negNodeVandermonde_mulVec_weight hinj α
  rw [hterm1, hterm2, ← Matrix.add_mul, ← Matrix.mul_add,
    diagonal_cauchy_lyapunov_identity hlam_pos w, Matrix.mul_neg, Matrix.neg_mul,
    ← vecMulVec_mulVec V⁻¹ w, hq_eq]

private lemma abs_nodeDiffProd_eq {n : ℕ} {lam : Fin n → ℝ} (hlam_mono : StrictMono lam)
    (j : Fin n) :
    |nodeDiffProd lam j| = (-1 : ℝ) ^ j.1 * nodeDiffProd lam j := by
  rw [sign_nodeDiffProd hlam_mono j, nodeDiffProd_def, Finset.abs_prod]

/-- Positive-factor representation $X = P_+ D_0 C_0 D_0 P_+^\top$ of the companion Lyapunov
solution for rank-1 right-hand sides $Q = q q^\top$ with $q = \sum_j \alpha_j v_j$, where
$P_+ = D_{\pm} V_+^{-1} D_{\pm}$, $C_0 = ((\lambda_i + \lambda_j)^{-1})$, and
$D_0 = \mathrm{diag}(\alpha_j \prod_{k \neq j} |\lambda_k - \lambda_j|)$. -/
theorem lyapunovSolution_rankOne_factorization {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam) {a : ℝ[X]}
    (ha : a = ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i))) (α : Fin n → ℝ) :
    let q : Fin n → ℝ := ∑ j : Fin n, α j • companionEigenvector lam j
    let d₀ : Fin n → ℝ := fun j ↦ α j * |nodeDiffProd lam j|
    lyapunovSolution (companionTop n a) (Matrix.vecMulVec q q) =
      posInvFactor lam * Matrix.diagonal d₀ * Matrix.cauchyMatrix lam lam *
        Matrix.diagonal d₀ * (posInvFactor lam)ᵀ := by
  intro q d₀
  rw [lyapunovSolution_eq_inv_negNodeVandermonde_mul hlam_pos hlam_mono.injective ha α]
  set w : Fin n → ℝ := fun j ↦ α j * nodeDiffProd lam j
  rw [inv_negNodeVandermonde_eq_posInvFactor_mul_altSign hlam_mono.injective,
    Matrix.transpose_mul, Matrix.transpose_altSignMatrix]
  have hd_left : Matrix.altSignMatrix n ℝ * Matrix.diagonal w = Matrix.diagonal d₀ := by
    rw [Matrix.altSignMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    dsimp [w, d₀]
    rw [abs_nodeDiffProd_eq hlam_mono j]
    ring
  have hd_right : Matrix.diagonal w * Matrix.altSignMatrix n ℝ = Matrix.diagonal d₀ := by
    rw [Matrix.altSignMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    dsimp [w, d₀]
    rw [abs_nodeDiffProd_eq hlam_mono j]
    ring
  have hassoc1 :
      (posInvFactor lam * Matrix.altSignMatrix n ℝ) * Matrix.diagonal w *
          Matrix.cauchyMatrix lam lam * Matrix.diagonal w *
          (Matrix.altSignMatrix n ℝ * (posInvFactor lam)ᵀ) =
        posInvFactor lam * (Matrix.altSignMatrix n ℝ * Matrix.diagonal w) *
          Matrix.cauchyMatrix lam lam * (Matrix.diagonal w * Matrix.altSignMatrix n ℝ) *
          (posInvFactor lam)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc1, hd_left, hd_right]

/-- If $a(X) = \prod_{i=0}^{n-1} (X + \lambda_i)$ with $0 < \lambda_0 < \dots < \lambda_{n-1}$
and $q = \sum_{j=0}^{n-1} \alpha_j v_j$ has nonnegative coordinates $\alpha_j \ge 0$ in the
eigenbasis $(v_j)$ of $A^\top$, then the unique solution $X$ of
$X\,\mathrm{companionTop}(n, a) + \mathrm{companionTop}(n, a)^\top X = -q q^\top$ is totally
nonnegative. -/
theorem theorem_two {n : ℕ} {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_mono : StrictMono lam) {a : ℝ[X]}
    (ha : a = ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i)))
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) {q : Fin n → ℝ}
    (hq : q = ∑ j : Fin n, α j • companionEigenvector lam j)
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X * companionTop n a + (companionTop n a)ᵀ * X = -Matrix.vecMulVec q q) :
    X.IsTotallyNonneg := by
  obtain ⟨ha_monic, ha_deg, ha_hurw⟩ := monic_natDegree_hurwitz_prod_X_add_C hlam_pos
  rw [← ha] at ha_monic ha_deg ha_hurw
  have hA : (companionTop n a).IsHurwitzStable :=
    (isHurwitzStable_companionTop_iff ha_monic ha_deg).mpr ha_hurw
  rw [← lyapunovSolution_eq_of_eq hA hX, hq,
    lyapunovSolution_rankOne_factorization hlam_pos hlam_mono ha α]
  let d₀ : Fin n → ℝ := fun j ↦ α j * |nodeDiffProd lam j|
  have hP_TN : (posInvFactor lam).IsTotallyNonneg :=
    (isTotallyPositive_posInvFactor hlam_pos hlam_mono).isTotallyNonneg
  have hPT_TN : (posInvFactor lam)ᵀ.IsTotallyNonneg := hP_TN.transpose
  have hC_TN : (Matrix.cauchyMatrix lam lam).IsTotallyNonneg :=
    (Matrix.isTotallyPositive_cauchyMatrix_self hlam_mono hlam_pos).isTotallyNonneg
  have hD_TN : (Matrix.diagonal d₀).IsTotallyNonneg :=
    Matrix.IsTotallyNonneg.diagonal fun j ↦ mul_nonneg (hα j) (abs_nonneg _)
  exact (((hP_TN.mul hD_TN).mul hC_TN).mul hD_TN).mul hPT_TN

/-- Pinkus total positivity formulation of `theorem_two`: under the same hypotheses, $X$ is
Pinkus totally positive. -/
theorem isPinkusTotallyPositive_of_nonneg_eigen_coords {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam) {a : ℝ[X]}
    (ha : a = ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i)))
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) {q : Fin n → ℝ}
    (hq : q = ∑ j : Fin n, α j • companionEigenvector lam j)
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X * companionTop n a + (companionTop n a)ᵀ * X = -Matrix.vecMulVec q q) :
    IsPinkusTotallyPositive X :=
  (isPinkusTotallyPositive_iff_isTotallyNonneg X).mpr
    (theorem_two hlam_pos hlam_mono ha hα hq hX)

/-- Strict refinement of `theorem_two`: when every eigenbasis coordinate $\alpha_j$ is strictly
positive, the Lyapunov solution $X$ is strictly totally positive. -/
theorem theorem_two_strict {n : ℕ} {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_mono : StrictMono lam) {a : ℝ[X]}
    (ha : a = ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i)))
    {α : Fin n → ℝ} (hα : ∀ j, 0 < α j) {q : Fin n → ℝ}
    (hq : q = ∑ j : Fin n, α j • companionEigenvector lam j)
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X * companionTop n a + (companionTop n a)ᵀ * X = -Matrix.vecMulVec q q) :
    X.IsTotallyPositive := by
  obtain ⟨ha_monic, ha_deg, ha_hurw⟩ := monic_natDegree_hurwitz_prod_X_add_C hlam_pos
  rw [← ha] at ha_monic ha_deg ha_hurw
  have hA : (companionTop n a).IsHurwitzStable :=
    (isHurwitzStable_companionTop_iff ha_monic ha_deg).mpr ha_hurw
  rw [← lyapunovSolution_eq_of_eq hA hX, hq,
    lyapunovSolution_rankOne_factorization hlam_pos hlam_mono ha α]
  let d₀ : Fin n → ℝ := fun j ↦ α j * |nodeDiffProd lam j|
  have hd₀_pos : ∀ j, 0 < d₀ j := fun j ↦
    mul_pos (hα j) (abs_pos.mpr (nodeDiffProd_ne_zero hlam_mono.injective j))
  have hP_TP : (posInvFactor lam).IsTotallyPositive :=
    isTotallyPositive_posInvFactor hlam_pos hlam_mono
  have hPT_TP : (posInvFactor lam)ᵀ.IsTotallyPositive := hP_TP.transpose
  have hC_TP : (Matrix.cauchyMatrix lam lam).IsTotallyPositive :=
    Matrix.isTotallyPositive_cauchyMatrix_self hlam_mono hlam_pos
  have hDCD_TP :
      (Matrix.diagonal d₀ * Matrix.cauchyMatrix lam lam * Matrix.diagonal d₀).IsTotallyPositive :=
    (Matrix.isTotallyPositive_diagonal_mul_mul_diagonal_iff
      (Matrix.cauchyMatrix lam lam) hd₀_pos hd₀_pos).mpr hC_TP
  have hgroup :
      posInvFactor lam * Matrix.diagonal d₀ * Matrix.cauchyMatrix lam lam *
          Matrix.diagonal d₀ * (posInvFactor lam)ᵀ =
        posInvFactor lam *
          (Matrix.diagonal d₀ * Matrix.cauchyMatrix lam lam * Matrix.diagonal d₀) *
          (posInvFactor lam)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hgroup]
  exact (hP_TP.mul_square hDCD_TP).mul_square hPT_TP

/-- Pinkus strict total positivity formulation of `theorem_two_strict`. -/
theorem isPinkusStrictlyTotallyPositive_of_pos_eigen_coords {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam) {a : ℝ[X]}
    (ha : a = ∏ i : Fin n, (Polynomial.X + Polynomial.C (lam i)))
    {α : Fin n → ℝ} (hα : ∀ j, 0 < α j) {q : Fin n → ℝ}
    (hq : q = ∑ j : Fin n, α j • companionEigenvector lam j)
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X * companionTop n a + (companionTop n a)ᵀ * X = -Matrix.vecMulVec q q) :
    IsPinkusStrictlyTotallyPositive X :=
  theorem_two_strict hlam_pos hlam_mono ha hα hq hX

/-! ### 4. Concrete `Fin 2` Witness for Total Positivity -/

/-- Concrete `Fin 2` witness for `theorem_two` and `theorem_two_strict`: for
$a(X) = (X + 1)(X + 2)$ and $q = v_0 + v_1 = [3, 2]^\top$, the Lyapunov solution
$X = \begin{pmatrix} 43/12 & 9/4 \\ 9/4 & 17/12 \end{pmatrix}$ is strictly totally positive. -/
theorem theorem_two_finTwo_witness :
    let lam : Fin 2 → ℝ := ![1, 2]
    let a : ℝ[X] := ∏ i : Fin 2, (Polynomial.X + Polynomial.C (lam i))
    let q : Fin 2 → ℝ := ![3, 2]
    let X : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 43 / 12 | 0, 1 => 9 / 4 | 1, 0 => 9 / 4 | 1, 1 => 17 / 12
    X * companionTop 2 a + (companionTop 2 a)ᵀ * X = -Matrix.vecMulVec q q ∧
      X.IsTotallyNonneg ∧ X.IsTotallyPositive ∧
      IsPinkusTotallyPositive X ∧ IsPinkusStrictlyTotallyPositive X := by
  intro lam a q X
  have hlam_pos : ∀ i : Fin 2, 0 < lam i := by
    intro i; fin_cases i <;> norm_num [lam]
  have hlam_mono : StrictMono lam := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lam]
  have ha_expand : a = Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2 := by
    dsimp [a]
    rw [Fin.prod_univ_two]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, map_one]
    have h3 : (3 : ℝ) = 2 + 1 := by norm_num
    rw [h3, map_add, map_one]
    ring
  have hX_lyap : X * companionTop 2 a + (companionTop 2 a)ᵀ * X = -Matrix.vecMulVec q q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, q, ha_expand, companionTop_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] <;>
      norm_num
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hq_eq : q = ∑ j : Fin 2, (1 : ℝ) • companionEigenvector lam j := by
    ext i
    rw [Finset.sum_apply, Fin.sum_univ_two]
    fin_cases i <;>
      simp [q, lam, companionEigenvector_apply, elemSymmOmit_def, Matrix.esymmOmit_def,
        Matrix.intEsymm_def, he0, he1, Multiset.esymm, Multiset.powersetCard_one] <;>
      norm_num
  have hTP : X.IsTotallyPositive :=
    theorem_two_strict hlam_pos hlam_mono rfl (fun _ ↦ zero_lt_one) hq_eq hX_lyap
  exact ⟨hX_lyap, hTP.isTotallyNonneg, hTP, hTP.isTotallyNonnegRect, hTP⟩

end TotallyPositiveSolutions

end Papers.arxiv_2606_16492
