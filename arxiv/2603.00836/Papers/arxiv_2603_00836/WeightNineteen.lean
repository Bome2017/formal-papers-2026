module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a conjecture due
   to Kanade related to Nahm sums", arXiv:2603.00836, https://arxiv.org/abs/2603.00836. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00836.ExponentMatrix
public import Papers.arxiv_2603_00836.KanadeConjecture
public import Papers.arxiv_2603_00836.WeightNineteenAppendix
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kanade's Cubic and the Weight-$19$ Identities (`arXiv:2603.00836v3`, Subsec. 3.1 & Sec. 4)

This module formalizes Subsection 3.1 (`Kanade's cubic`) and Section 4 (`\label{sec:further}`,
Theorem `\ref{thm:m19}` and Corollary `\ref{cor:m19second}`) of Cetin Hakimoglu-Brown,
*On a conjecture due to Kanade related to Nahm sums* (`arXiv:2603.00836v3`,
`main.tex`), proved under standard Lean axioms:

* Subsection 3.1 (`\eqref{eq:BK}`, `\eqref{eq:Kanadeexponentsys}`): symmetry and positive
  definiteness of $B_K D_K = \begin{pmatrix} 2 & 3 \\ 3 & 6 \end{pmatrix}$, verification that
  $(j, Q_2^3)$ solves the rank-$2$ exponent system for $(u, a, M, m, d) = (1, 2, 1, 3, 2)$,
  one-variable reduction to Kanade's cubic $-(z_0^3 - 3z_0^2 + 1)$, the three-times identity
  $3\mathrm{L}(j) + \mathrm{L}(Q_2^3) = 4\pi^2/9$, and wedge cancellation;
* Section 4 (`\eqref{eq:alphabeta}`, `\eqref{eq:alphabetaminpoly}`): polynomial expressions in $j$,
  open unit-interval membership, cubics, irreducibility, and minimal polynomials over $\mathbb{Q}$
  for $\alpha$ and $\beta$;
* Theorem 7 (`\label{thm:m19}`, `\eqref{eq:m19identity}`, `\eqref{eq:m19reflected}`,
  `\eqref{eq:B1}`, `\eqref{eq:m19cleanfactor}`): the weight-$19$ identity
  $19\,\mathrm{L}(j) + \mathrm{L}(\alpha) = 2\pi^2$ (via `m19_appendix_identity` and uniquely in
  $(0, 1)$ via `kanadeJ_unique_Ioo`), its reflected form $19\,\mathrm{L}(r) + \mathrm{L}(s) =
  4\pi^2/3$ realizing $B_1 = \frac{1}{5}\begin{pmatrix} 2 & 1 \\ 19 & 2 \end{pmatrix}$, and the
  clean factorization of the one-variable equation;
* Corollary 8 (`\label{cor:m19second}`, `\eqref{eq:m19second}`, `\eqref{eq:m19secondreflected}`,
  `\eqref{eq:B2sys}`, `\eqref{eq:B2}`): the second weight-$19$ identity
  $19\,\mathrm{L}(\beta) + 3\,\mathrm{L}(\alpha) = 13\pi^2/18$, its reflected form
  $19\,\mathrm{L}(r) + 3\,\mathrm{L}(s) = 53\pi^2/18$ realizing $B_2 = \begin{pmatrix} 8 & 3 \\
  19 & 8 \end{pmatrix}$, the identification $1 - \beta = Q_2^3$, and its minimal polynomial
  $r^3 - 6r^2 + 3r + 1$ over $\mathbb{Q}$.

## Main declarations

* `Papers.arxiv_2603_00836.kanadeSymmetricProduct_eq`,
  `Papers.arxiv_2603_00836.kanadeSymmetricProduct_isSymm`,
  `Papers.arxiv_2603_00836.kanadeSymmetricProduct_posDef`
* `Papers.arxiv_2603_00836.kanade_exponent_poly`,
  `Papers.arxiv_2603_00836.kanade_exponent_system`,
  `Papers.arxiv_2603_00836.kanade_exponent_solution`,
  `Papers.arxiv_2603_00836.kanadeQ₂_cube_eq_one_sub_kanadeJ_div_sq`,
  `Papers.arxiv_2603_00836.kanade_three_times_identity`,
  `Papers.arxiv_2603_00836.kanade_wedge_cancellation`
* `Papers.arxiv_2603_00836.kanadeAlpha_eq_radical_poly`,
  `Papers.arxiv_2603_00836.kanadeBeta_eq_poly`,
  `Papers.arxiv_2603_00836.kanadeAlpha_mem_Ioo`,
  `Papers.arxiv_2603_00836.kanadeAlpha_cubic`,
  `Papers.arxiv_2603_00836.kanadeBeta_cubic`,
  `Papers.arxiv_2603_00836.kanadeAlpha_minpoly_irreducible`,
  `Papers.arxiv_2603_00836.kanadeAlpha_minpoly`,
  `Papers.arxiv_2603_00836.kanadeBeta_minpoly_irreducible`,
  `Papers.arxiv_2603_00836.kanadeBeta_minpoly`
* `Papers.arxiv_2603_00836.weight19_identity`,
  `Papers.arxiv_2603_00836.weight19_identity_of_root`,
  `Papers.arxiv_2603_00836.weight19_reflected`,
  `Papers.arxiv_2603_00836.weight19_B1_solution`,
  `Papers.arxiv_2603_00836.weight19_B1_elim`,
  `Papers.arxiv_2603_00836.weight19_clean_factorization`,
  `Papers.arxiv_2603_00836.one_sub_kanadeJ_cubic`
* `Papers.arxiv_2603_00836.weight19_second_identity`,
  `Papers.arxiv_2603_00836.weight19_second_reflected`,
  `Papers.arxiv_2603_00836.weight19_B2_system`,
  `Papers.arxiv_2603_00836.weight19_B2_solution`,
  `Papers.arxiv_2603_00836.one_sub_kanadeBeta_eq_Q2_cube`,
  `Papers.arxiv_2603_00836.one_sub_kanadeBeta_cubic`,
  `Papers.arxiv_2603_00836.one_sub_kanadeBeta_minpoly_irreducible`,
  `Papers.arxiv_2603_00836.one_sub_kanadeBeta_minpoly`
-/

public section

namespace Papers.arxiv_2603_00836

open Matrix Real Polynomial

/-! ### Subsection 3.1: Kanade's Cubic (`\eqref{eq:BK}`, `\eqref{eq:Kanadeexponentsys}`) -/

/-- Explicit evaluation $B_K D_K = \begin{pmatrix} 2 & 3 \\ 3 & 6 \end{pmatrix}$
(`\eqref{eq:BK}`). -/
theorem kanadeSymmetricProduct_eq :
    kanadeExponentMatrixB * kanadeSymmetrizerD = Matrix.of ![![2, 3], ![3, 6]] := by
  rw [kanadeExponentMatrixB_def, kanadeSymmetrizerD_def,
    rankTwoExponentMatrix_mul_symmetrizerDiag_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Symmetry of the product $B_K D_K$ (`\eqref{eq:BK}`). -/
theorem kanadeSymmetricProduct_isSymm :
    (kanadeExponentMatrixB * kanadeSymmetrizerD).IsSymm := by
  rw [kanadeExponentMatrixB_def, kanadeSymmetrizerD_def]
  exact rankTwoExponentMatrix_mul_symmetrizerDiag_isSymm 1 2 1 3 2

/-- Positive definiteness of $B_K D_K = \begin{pmatrix} 2 & 3 \\ 3 & 6 \end{pmatrix}$
(Subsection 3.1). -/
theorem kanadeSymmetricProduct_posDef :
    (kanadeExponentMatrixB * kanadeSymmetrizerD).PosDef := by
  rw [kanadeSymmetricProduct_eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro x hx
    have hdot : star x ⬝ᵥ (Matrix.of ![![(2 : ℝ), 3], ![3, 6]]) *ᵥ x =
        (1 / 2 : ℝ) * (2 * x 0 + 3 * x 1) ^ 2 + (3 / 2 : ℝ) * x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hdot]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, hx1]
      have hne : 2 * x 0 + 3 * x 1 ≠ 0 := by
        rw [hx1, mul_zero, add_zero]
        exact mul_ne_zero (by norm_num) hx0
      have hpos : 0 < (1 / 2 : ℝ) * (2 * x 0 + 3 * x 1) ^ 2 := by positivity
      linarith [sq_nonneg (x 1)]
    · have h1 : 0 < (3 / 2 : ℝ) * x 1 ^ 2 := by positivity
      have h0 : 0 ≤ (1 / 2 : ℝ) * (2 * x 0 + 3 * x 1) ^ 2 := by positivity
      linarith

/-- One-variable polynomial identity for Kanade's parameters $(u, a, m, d) = (1, 2, 3, 2)$
from Lemma `\ref{lem:exponentreduce}`:
$z_0^2 - (1 - z_0) - (1 - z_0)^2 z_0^{(2\cdot 1 + 3 - 2\cdot 2)/1} = -(z_0^3 - 3z_0^2 + 1)$. -/
theorem kanade_exponent_poly (z₀ : ℝ) :
    z₀ ^ 2 - (1 - z₀) - (1 - z₀) ^ 2 * z₀ ^ ((2 * 1 + 3 - 2 * 2) / 1) =
      -(z₀ ^ 3 - 3 * z₀ ^ 2 + 1) := by
  norm_num
  ring

/-- Open unit-interval membership $Q_2^3 \in (0, 1)$ (Subsection 3.1). -/
theorem kanadeQ₂_cube_mem_Ioo : kanadeQ₂ ^ 3 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb := kanadeBeta_mem_Ioo
  rw [kanadeQ₂_cube_eq_one_sub_kanadeB, ← kanadeBeta_eq_kanadeB]
  exact ⟨sub_pos.mpr hb.2, sub_lt_self 1 hb.1⟩

/-- Elimination formula $Q_2^3 = (1 - j) / j^2$ (Subsection 3.1). -/
theorem kanadeQ₂_cube_eq_one_sub_kanadeJ_div_sq :
    kanadeQ₂ ^ 3 = (1 - kanadeJ) / kanadeJ ^ 2 := by
  have hj_cub := kanadeJ_cubic
  have hj0 : kanadeJ ≠ 0 := kanadeJ_mem_Ioo.1.ne'
  rw [kanadeQ₂_cube_eq_one_sub_kanadeB, ← kanadeBeta_eq_kanadeB, kanadeBeta_def]
  field_simp
  linear_combination -hj_cub

/-- The pair $(j, Q_2^3)$ solves the rank-$2$ exponent equations `\eqref{eq:Kanadeexponentsys}`:
$1 - j = j^2 Q_2^3$ and $1 - Q_2^3 = j^3 (Q_2^3)^2$. -/
theorem kanade_exponent_system :
    1 - kanadeJ = kanadeJ ^ 2 * (kanadeQ₂ ^ 3) ∧
      1 - kanadeQ₂ ^ 3 = kanadeJ ^ 3 * (kanadeQ₂ ^ 3) ^ 2 := by
  have hj_cub := kanadeJ_cubic
  have hj0 : kanadeJ ≠ 0 := kanadeJ_mem_Ioo.1.ne'
  rw [kanadeQ₂_cube_eq_one_sub_kanadeJ_div_sq]
  refine ⟨?_, ?_⟩
  · field_simp
  · field_simp
    linear_combination -hj_cub

/-- The pair $(j, Q_2^3)$ solves `IsRankTwoExponentSolution 1 2 1 3 2`
(`\eqref{eq:BK}`, `\eqref{eq:Kanadeexponentsys}`). -/
theorem kanade_exponent_solution :
    IsRankTwoExponentSolution 1 2 1 3 2 kanadeJ (kanadeQ₂ ^ 3) := by
  have hj := kanadeJ_mem_Ioo
  have hq := kanadeQ₂_cube_mem_Ioo
  obtain ⟨heq1, heq2⟩ := kanade_exponent_system
  rw [isRankTwoExponentSolution_iff]
  refine ⟨hj, hq, ?_, ?_⟩
  · rw [div_one, div_one, Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact heq1
  · rw [div_one, div_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    exact heq2

/-- Uniqueness for Kanade's exponent system: any solution $(z_0, z_1) \in (0, 1)^2$ of
`IsRankTwoExponentSolution 1 2 1 3 2` equals $(j, Q_2^3)$ (Subsection 3.1). -/
theorem kanade_exponent_solution_unique {z₀ z₁ : ℝ}
    (hsol : IsRankTwoExponentSolution 1 2 1 3 2 z₀ z₁) :
    z₀ = kanadeJ ∧ z₁ = kanadeQ₂ ^ 3 := by
  have hz₀ := (isRankTwoExponentSolution_iff 1 2 1 3 2 z₀ z₁).mp hsol |>.1
  obtain ⟨hz₁_eq, hpoly⟩ :=
    one_variable_reduction (u := 1) (a := 2) (m := 3) (d := 2) one_ne_zero hsol
  have h1 : ((2 : ℝ) * 1 + 3 - 2 * 2) / 1 = 1 := by norm_num
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h1, Real.rpow_one, h2, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one] at hpoly
  have hpoly_nat :
      z₀ ^ 2 - (1 - z₀) - (1 - z₀) ^ 2 * z₀ ^ ((2 * 1 + 3 - 2 * 2) / 1) = 0 := by
    norm_num
    simpa [pow_one] using hpoly
  rw [kanade_exponent_poly, neg_eq_zero] at hpoly_nat
  have hj : z₀ = kanadeJ := kanadeJ_unique_Ioo hz₀ hpoly_nat
  refine ⟨hj, ?_⟩
  rw [hz₁_eq, hj, Real.rpow_one, h2, Real.rpow_natCast,
    kanadeQ₂_cube_eq_one_sub_kanadeJ_div_sq]

/-- Three-times normalized Kanade identity $3\mathrm{L}(j) + \mathrm{L}(Q_2^3) = 4\pi^2 / 9$
(Subsection 3.1). -/
theorem kanade_three_times_identity :
    3 * rogersDilog kanadeJ + rogersDilog (kanadeQ₂ ^ 3) = 4 * Real.pi ^ 2 / 9 := by
  have h := kanade_conjecture_pow
  rw [kanadeQ₁_eq_kanadeY, kanadeY_eq_kanadeJ] at h
  linarith

/-- Wedge cancellation $3\,j \wedge (1 - j) + Q_2^3 \wedge (1 - Q_2^3) = 0$ in
$\bigwedge^2(\mathbb{R}^\times \otimes_{\mathbb{Z}} \mathbb{Q})$ (Subsection 3.1,
Lemma `\ref{lem:wedge}`). -/
theorem kanade_wedge_cancellation :
    (3 : ℚ) • wedgeQ (Units.mk0 kanadeJ kanadeJ_mem_Ioo.1.ne')
        (Units.mk0 (1 - kanadeJ) (sub_pos.mpr kanadeJ_mem_Ioo.2).ne') +
      (1 : ℚ) • wedgeQ (Units.mk0 (kanadeQ₂ ^ 3) kanadeQ₂_cube_mem_Ioo.1.ne')
        (Units.mk0 (1 - kanadeQ₂ ^ 3) (sub_pos.mpr kanadeQ₂_cube_mem_Ioo.2).ne') = 0 := by
  have hsol : IsRankTwoExponentSolution (1 : ℚ) (2 : ℚ) (1 : ℚ) (3 : ℚ) (2 : ℚ)
      kanadeJ (kanadeQ₂ ^ 3) := by
    simpa only [Rat.cast_one, Rat.cast_ofNat] using kanade_exponent_solution
  exact (wedge_cancellation_real (u := 1) (a := 2) (M := 1) (m := 3) (d := 2)
    one_ne_zero hsol).2.2

/-! ### Section 4: Polynomial Relations (`\eqref{eq:alphabeta}`–`\eqref{eq:alphabetaminpoly}`) -/

/-- Polynomial representation $\alpha = 3 - 7j^2$ (`\eqref{eq:alphabeta}`). -/
theorem kanadeAlpha_eq_radical_poly : kanadeAlpha = 3 - 7 * kanadeJ ^ 2 := by
  rw [kanadeAlpha_def]
  linear_combination (-kanadeJ ^ 2 - 3) * kanadeJ_cubic

/-- Polynomial representation $\beta = -2 + 4j - j^2$ (`\eqref{eq:alphabeta}`). -/
theorem kanadeBeta_eq_poly : kanadeBeta = -2 + 4 * kanadeJ - kanadeJ ^ 2 := by
  have hj0 : kanadeJ ≠ 0 := kanadeJ_mem_Ioo.1.ne'
  rw [kanadeBeta_def, div_eq_iff hj0]
  linear_combination kanadeJ_cubic

/-- Open unit-interval membership $\alpha \in (0, 1)$ (Section 4). -/
theorem kanadeAlpha_mem_Ioo : kanadeAlpha ∈ Set.Ioo (0 : ℝ) 1 :=
  m19_all_args_mem_Ioo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Cubic equation $\alpha^3 + 54\alpha^2 - 57\alpha + 1 = 0$ (`\eqref{eq:alphabetaminpoly}`). -/
theorem kanadeAlpha_cubic :
    kanadeAlpha ^ 3 + 54 * kanadeAlpha ^ 2 - 57 * kanadeAlpha + 1 = 0 := by
  rw [kanadeAlpha_eq_radical_poly]
  linear_combination -343 * (kanadeJ ^ 3 + 3 * kanadeJ ^ 2 - 1) * kanadeJ_cubic

/-- Cubic equation $\beta^3 + 3\beta^2 - 6\beta + 1 = 0$ (`\eqref{eq:alphabetaminpoly}`). -/
theorem kanadeBeta_cubic :
    kanadeBeta ^ 3 + 3 * kanadeBeta ^ 2 - 6 * kanadeBeta + 1 = 0 := by
  rw [kanadeBeta_eq_poly]
  linear_combination (-kanadeJ ^ 3 + 9 * kanadeJ ^ 2 - 24 * kanadeJ + 17) * kanadeJ_cubic

private lemma cubic_tail_natDegree_le {R : Type*} [CommRing R] (a b : R) :
    (C a * X ^ 2 + C b * X + 1 : R[X]).natDegree ≤ 2 := by
  have h1 : (C a * X ^ 2 : R[X]).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by simp [natDegree_X_pow_le])
  have h2 : (C b * X : R[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_X_le])
  have h12 : (C a * X ^ 2 + C b * X : R[X]).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le h1 (h2.trans (by omega)))
  exact (natDegree_add_le _ _).trans (max_le h12 (by simp))

private lemma monic_cubic_poly {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (X ^ 3 + C a * X ^ 2 + C b * X + 1 : R[X]).Monic ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + 1 : R[X]).natDegree = 3 := by
  have hnat_tail : (C a * X ^ 2 + C b * X + 1 : R[X]).natDegree ≤ 2 :=
    cubic_tail_natDegree_le a b
  have hlt : (C a * X ^ 2 + C b * X + 1 : R[X]).degree < ((3 : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat_tail))
  have heq : X ^ 3 + C a * X ^ 2 + C b * X + 1 = X ^ 3 + (C a * X ^ 2 + C b * X + 1 : R[X]) := by
    ring
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact monic_X_pow_add hlt
  · rw [heq]
    have hnat : (C a * X ^ 2 + C b * X + 1 : R[X]).natDegree < (X ^ 3 : R[X]).natDegree := by
      rw [natDegree_X_pow]
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hnat, natDegree_X_pow]

private lemma irreducible_cubic_int_of_no_pm_one {a b : ℤ}
    (h1 : 1 + a + b + 1 ≠ 0) (hm1 : -1 + a - b + 1 ≠ 0) :
    Irreducible (X ^ 3 + C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + 1 : ℚ[X]) := by
  let q : ℤ[X] := X ^ 3 + C a * X ^ 2 + C b * X + 1
  obtain ⟨hq_monic, _⟩ := monic_cubic_poly a b
  let p : ℚ[X] := X ^ 3 + C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + 1
  obtain ⟨_, hp_deg⟩ := monic_cubic_poly (a : ℚ) (b : ℚ)
  have hp_map : p = q.map (algebraMap ℤ ℚ) := by
    simp [p, q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
  intro r hr
  have haeval : Polynomial.aeval r q = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map, ← hp_map]
  obtain ⟨r', rfl, hdvd⟩ := exists_integer_of_is_root_of_monic hq_monic haeval
  have hcoeff0 : q.coeff 0 = 1 := by simp [q]
  rw [hcoeff0] at hdvd
  have hu : IsUnit r' := isUnit_of_dvd_one hdvd
  rw [Int.isUnit_iff] at hu
  have heval_int : Polynomial.eval r' q = 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using haeval
  rcases hu with rfl | rfl
  · apply h1
    have hv : (1 : ℤ) + a + b + 1 = Polynomial.eval 1 q := by
      simp [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
    linarith
  · apply hm1
    have hv : (-1 : ℤ) + a - b + 1 = Polynomial.eval (-1) q := by
      simp [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
      ring
    linarith

/-- Irreducibility of $X^3 + 54 X^2 - 57 X + 1$ over $\mathbb{Q}$
(`\eqref{eq:alphabetaminpoly}`). -/
theorem kanadeAlpha_minpoly_irreducible :
    Irreducible (X ^ 3 + C 54 * X ^ 2 - C 57 * X + 1 : ℚ[X]) := by
  have hirr := irreducible_cubic_int_of_no_pm_one (a := 54) (b := -57) (by norm_num) (by norm_num)
  simpa [sub_eq_add_neg, neg_mul] using hirr

/-- Minimal polynomial of $\alpha$ over $\mathbb{Q}$ (`\eqref{eq:alphabetaminpoly}`):
$\mathrm{minpoly}_{\mathbb{Q}}(\alpha) = X^3 + 54 X^2 - 57 X + 1$. -/
theorem kanadeAlpha_minpoly :
    minpoly ℚ kanadeAlpha = X ^ 3 + C 54 * X ^ 2 - C 57 * X + 1 := by
  let p : ℚ[X] := X ^ 3 + C 54 * X ^ 2 - C 57 * X + 1
  have hmonic : p.Monic := by
    simpa [p, sub_eq_add_neg, neg_mul] using (monic_cubic_poly (54 : ℚ) (-57 : ℚ)).1
  have haeval : Polynomial.aeval kanadeAlpha p = 0 := by
    simpa [p, eq_ratCast] using kanadeAlpha_cubic
  exact (minpoly.eq_of_irreducible_of_monic kanadeAlpha_minpoly_irreducible haeval hmonic).symm

/-- Irreducibility of $X^3 + 3 X^2 - 6 X + 1$ over $\mathbb{Q}$
(`\eqref{eq:alphabetaminpoly}`). -/
theorem kanadeBeta_minpoly_irreducible :
    Irreducible (X ^ 3 + C 3 * X ^ 2 - C 6 * X + 1 : ℚ[X]) := by
  have hirr := irreducible_cubic_int_of_no_pm_one (a := 3) (b := -6) (by norm_num) (by norm_num)
  simpa [sub_eq_add_neg, neg_mul] using hirr

/-- Minimal polynomial of $\beta$ over $\mathbb{Q}$ (`\eqref{eq:alphabetaminpoly}`):
$\mathrm{minpoly}_{\mathbb{Q}}(\beta) = X^3 + 3 X^2 - 6 X + 1$. -/
theorem kanadeBeta_minpoly :
    minpoly ℚ kanadeBeta = X ^ 3 + C 3 * X ^ 2 - C 6 * X + 1 := by
  let p : ℚ[X] := X ^ 3 + C 3 * X ^ 2 - C 6 * X + 1
  have hmonic : p.Monic := by
    simpa [p, sub_eq_add_neg, neg_mul] using (monic_cubic_poly (3 : ℚ) (-6 : ℚ)).1
  have haeval : Polynomial.aeval kanadeBeta p = 0 := by
    simpa [p, eq_ratCast] using kanadeBeta_cubic
  exact (minpoly.eq_of_irreducible_of_monic kanadeBeta_minpoly_irreducible haeval hmonic).symm

/-! ### Theorem 7: The Weight-$19$ Identity -/

/-- **Theorem 7 (The weight-$19$ identity, `\eqref{eq:m19identity}`)**:
$19\,\mathrm{L}(j) + \mathrm{L}(\alpha) = 2\pi^2$. -/
theorem weight19_identity :
    19 * rogersDilog kanadeJ + rogersDilog kanadeAlpha = 2 * Real.pi ^ 2 :=
  m19_appendix_identity

/-- **Theorem 7 (`\label{thm:m19}`, quantified root version)**: for any $j \in (0, 1)$
satisfying $j^3 - 3j^2 + 1 = 0$ and $\alpha = j^2 (1 - j)^3$, one has
$19\,\mathrm{L}(j) + \mathrm{L}(\alpha) = 2\pi^2$. -/
theorem weight19_identity_of_root {j α : ℝ} (hj : j ∈ Set.Ioo (0 : ℝ) 1)
    (hcub : j ^ 3 - 3 * j ^ 2 + 1 = 0) (hα : α = j ^ 2 * (1 - j) ^ 3) :
    19 * rogersDilog j + rogersDilog α = 2 * Real.pi ^ 2 := by
  obtain rfl := kanadeJ_unique_Ioo hj hcub
  rw [hα, ← kanadeAlpha_def]
  exact weight19_identity

/-- Reflected form of Theorem 7 (`\eqref{eq:m19reflected}`):
$19\,\mathrm{L}(1 - j) + \mathrm{L}(1 - \alpha) = \frac{4\pi^2}{3}$. -/
theorem weight19_reflected :
    19 * rogersDilog (1 - kanadeJ) + rogersDilog (1 - kanadeAlpha) = 4 * Real.pi ^ 2 / 3 := by
  have hj := kanadeJ_mem_Ioo
  have ha := kanadeAlpha_mem_Ioo
  rw [rogersDilog_one_sub hj.1.le hj.2.le, rogersDilog_one_sub ha.1.le ha.2.le]
  linarith [weight19_identity]

/-- Clean one-variable polynomial factorization (`\eqref{eq:m19cleanfactor}`):
$r^2 - (1 - r)^5 - (1 - r)^2 r^5 = -(r^2 - r + 1)^2 (r^3 - 3r + 1)$. -/
theorem weight19_clean_factorization (r : ℝ) :
    r ^ 2 - (1 - r) ^ 5 - (1 - r) ^ 2 * r ^ 5 =
      -((r ^ 2 - r + 1) ^ 2 * (r ^ 3 - 3 * r + 1)) := by
  ring

/-- Cubic equation $(1 - j)^3 - 3(1 - j) + 1 = 0$ for $r = 1 - j$ (Section 4). -/
theorem one_sub_kanadeJ_cubic :
    (1 - kanadeJ) ^ 3 - 3 * (1 - kanadeJ) + 1 = 0 := by
  linear_combination -kanadeJ_cubic

private lemma weight19_B1_j_pow_five :
    kanadeJ ^ 5 = (1 - kanadeJ) ^ 2 * (1 - kanadeAlpha) := by
  have hfac := weight19_clean_factorization (1 - kanadeJ)
  rw [one_sub_kanadeJ_cubic, mul_zero, neg_zero] at hfac
  rw [kanadeAlpha_def]
  linear_combination -hfac

/-- The reflected pair $(1 - j, 1 - \alpha)$ solves `IsRankTwoExponentSolution 5 2 1 19 2`
(`\eqref{eq:B1}`). -/
theorem weight19_B1_solution :
    IsRankTwoExponentSolution 5 2 1 19 2 (1 - kanadeJ) (1 - kanadeAlpha) := by
  have hj := kanadeJ_mem_Ioo
  have ha := kanadeAlpha_mem_Ioo
  have hr_mem : 1 - kanadeJ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hj.2, sub_lt_self 1 hj.1⟩
  have hs_mem : 1 - kanadeAlpha ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, sub_lt_self 1 ha.1⟩
  have h1 : (1 - (1 - kanadeJ)) ^ (5 : ℝ) = (1 - kanadeJ) ^ (2 : ℝ) * (1 - kanadeAlpha) := by
    norm_cast
    rw [sub_sub_cancel, weight19_B1_j_pow_five]
  have h2 : (1 - (1 - kanadeAlpha)) ^ (5 : ℝ) =
      (1 - kanadeJ) ^ (19 : ℝ) * (1 - kanadeAlpha) ^ (2 : ℝ) := by
    norm_cast
    have hpow : kanadeAlpha ^ 5 = (1 - kanadeJ) ^ 19 * (1 - kanadeAlpha) ^ 2 := by
      calc
        kanadeAlpha ^ 5 = (kanadeJ ^ 2 * (1 - kanadeJ) ^ 3) ^ 5 := by rw [kanadeAlpha_def]
        _ = (1 - kanadeJ) ^ 15 * (kanadeJ ^ 5) ^ 2 := by ring
        _ = (1 - kanadeJ) ^ 15 * ((1 - kanadeJ) ^ 2 * (1 - kanadeAlpha)) ^ 2 := by
          rw [weight19_B1_j_pow_five]
        _ = (1 - kanadeJ) ^ 19 * (1 - kanadeAlpha) ^ 2 := by ring
    rw [sub_sub_cancel, hpow]
  have rpow_fifth : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ (5 : ℝ) = y → x = y ^ (1 / 5 : ℝ) := by
    intro x y hx _ hxy
    have hp := congrArg (fun t : ℝ ↦ t ^ (1 / 5 : ℝ)) hxy
    rw [← Real.rpow_mul hx] at hp
    norm_num at hp
    exact hp
  rw [isRankTwoExponentSolution_iff]
  refine ⟨hr_mem, hs_mem, ?_, ?_⟩
  · have h1_nn : 0 ≤ 1 - (1 - kanadeJ) := by linarith [hj.1]
    have h1_rhs : 0 ≤ (1 - kanadeJ) ^ (2 : ℝ) * (1 - kanadeAlpha) :=
      mul_nonneg (Real.rpow_nonneg hr_mem.1.le _) hs_mem.1.le
    have h := rpow_fifth h1_nn h1_rhs h1
    rw [Real.mul_rpow (Real.rpow_nonneg hr_mem.1.le _) hs_mem.1.le,
      ← Real.rpow_mul hr_mem.1.le] at h
    rw [show (2 : ℝ) / 5 = 2 * (1 / 5) by norm_num, show (1 : ℝ) / 5 = 1 / 5 by rfl]
    exact h
  · have h2_nn : 0 ≤ 1 - (1 - kanadeAlpha) := by linarith [ha.1]
    have h2_rhs : 0 ≤ (1 - kanadeJ) ^ (19 : ℝ) * (1 - kanadeAlpha) ^ (2 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hr_mem.1.le _) (Real.rpow_nonneg hs_mem.1.le _)
    have h := rpow_fifth h2_nn h2_rhs h2
    rw [Real.mul_rpow (Real.rpow_nonneg hr_mem.1.le _) (Real.rpow_nonneg hs_mem.1.le _),
      ← Real.rpow_mul hr_mem.1.le, ← Real.rpow_mul hs_mem.1.le] at h
    rw [show (19 : ℝ) / 5 = 19 * (1 / 5) by norm_num,
      show (2 : ℝ) / 5 = 2 * (1 / 5) by norm_num]
    exact h

/-- Elimination formulas for $B_1$ (Section 4):
$1 - \alpha = (1 - (1 - j))^5 / (1 - j)^2$ and $1 - \alpha = j^5 / (1 - j)^2$. -/
theorem weight19_B1_elim :
    1 - kanadeAlpha = (1 - (1 - kanadeJ)) ^ 5 / (1 - kanadeJ) ^ 2 ∧
      1 - kanadeAlpha = kanadeJ ^ 5 / (1 - kanadeJ) ^ 2 := by
  have hr0 : 1 - kanadeJ ≠ 0 := (sub_pos.mpr kanadeJ_mem_Ioo.2).ne'
  have heq : 1 - kanadeAlpha = kanadeJ ^ 5 / (1 - kanadeJ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr0), mul_comm]
    exact weight19_B1_j_pow_five.symm
  refine ⟨?_, heq⟩
  simpa [sub_sub_cancel] using heq

/-! ### Corollary 8: The Second Identity -/

/-- **Corollary 8 (Second weight-$19$ identity, `\eqref{eq:m19second}`)**:
$19\,\mathrm{L}(\beta) + 3\,\mathrm{L}(\alpha) = \frac{13\pi^2}{18}$. -/
theorem weight19_second_identity :
    19 * rogersDilog kanadeBeta + 3 * rogersDilog kanadeAlpha = 13 * Real.pi ^ 2 / 18 := by
  linarith [weight19_identity, kanadeJ_kanadeBeta_relation]

/-- Reflected form of Corollary 8 (`\eqref{eq:m19secondreflected}`):
$19\,\mathrm{L}(1 - \beta) + 3\,\mathrm{L}(1 - \alpha) = \frac{53\pi^2}{18}$. -/
theorem weight19_second_reflected :
    19 * rogersDilog (1 - kanadeBeta) + 3 * rogersDilog (1 - kanadeAlpha) =
      53 * Real.pi ^ 2 / 18 := by
  have hb := kanadeBeta_mem_Ioo
  have ha := kanadeAlpha_mem_Ioo
  rw [rogersDilog_one_sub hb.1.le hb.2.le, rogersDilog_one_sub ha.1.le ha.2.le]
  linarith [weight19_second_identity]

/-- Identification $1 - \beta = Q_2^3$ (Section 4). -/
theorem one_sub_kanadeBeta_eq_Q2_cube : 1 - kanadeBeta = kanadeQ₂ ^ 3 := by
  rw [kanadeBeta_eq_kanadeB, kanadeQ₂_cube_eq_one_sub_kanadeB]

/-- Rank-$2$ exponent equations for $B_2 = \begin{pmatrix} 8 & 3 \\ 19 & 8 \end{pmatrix}$
(`\eqref{eq:B2sys}`, `\eqref{eq:B2}`):
$1 - (1 - \beta) = (1 - \beta)^8 (1 - \alpha)^3$ and
$1 - (1 - \alpha) = (1 - \beta)^{19} (1 - \alpha)^8$. -/
theorem weight19_B2_system :
    1 - (1 - kanadeBeta) = (1 - kanadeBeta) ^ 8 * (1 - kanadeAlpha) ^ 3 ∧
      1 - (1 - kanadeAlpha) = (1 - kanadeBeta) ^ 19 * (1 - kanadeAlpha) ^ 8 := by
  have hj0 : kanadeJ ≠ 0 := kanadeJ_mem_Ioo.1.ne'
  have h1mj0 : 1 - kanadeJ ≠ 0 := (sub_pos.mpr kanadeJ_mem_Ioo.2).ne'
  have hr : 1 - kanadeBeta = (1 - kanadeJ) / kanadeJ ^ 2 := by
    rw [one_sub_kanadeBeta_eq_Q2_cube, kanadeQ₂_cube_eq_one_sub_kanadeJ_div_sq]
  have hs : 1 - kanadeAlpha = kanadeJ ^ 5 / (1 - kanadeJ) ^ 2 := weight19_B1_elim.2
  refine ⟨?_, ?_⟩
  · rw [sub_sub_cancel, hr, hs, kanadeBeta_def]
    field_simp
  · rw [sub_sub_cancel, hr, hs, kanadeAlpha_def]
    field_simp

/-- The reflected pair $(1 - \beta, 1 - \alpha)$ solves `IsRankTwoExponentSolution 1 8 3 19 8`
(`\eqref{eq:B2}`). -/
theorem weight19_B2_solution :
    IsRankTwoExponentSolution 1 8 3 19 8 (1 - kanadeBeta) (1 - kanadeAlpha) := by
  have hb := kanadeBeta_mem_Ioo
  have ha := kanadeAlpha_mem_Ioo
  have hr_mem : 1 - kanadeBeta ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hb.2, sub_lt_self 1 hb.1⟩
  have hs_mem : 1 - kanadeAlpha ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, sub_lt_self 1 ha.1⟩
  obtain ⟨heq1, heq2⟩ := weight19_B2_system
  rw [isRankTwoExponentSolution_iff]
  refine ⟨hr_mem, hs_mem, ?_, ?_⟩
  · rw [div_one, div_one, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    exact heq1
  · rw [div_one, div_one, show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num,
      show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    exact heq2

/-- Cubic equation $(1 - \beta)^3 - 6(1 - \beta)^2 + 3(1 - \beta) + 1 = 0$ for $r = 1 - \beta =
Q_2^3$ (Section 4). -/
theorem one_sub_kanadeBeta_cubic :
    (1 - kanadeBeta) ^ 3 - 6 * (1 - kanadeBeta) ^ 2 + 3 * (1 - kanadeBeta) + 1 = 0 := by
  linear_combination -kanadeBeta_cubic

/-- Irreducibility of $X^3 - 6 X^2 + 3 X + 1$ over $\mathbb{Q}$ (Section 4). -/
theorem one_sub_kanadeBeta_minpoly_irreducible :
    Irreducible (X ^ 3 - C 6 * X ^ 2 + C 3 * X + 1 : ℚ[X]) := by
  have hirr := irreducible_cubic_int_of_no_pm_one (a := -6) (b := 3) (by norm_num) (by norm_num)
  simpa [sub_eq_add_neg, neg_mul] using hirr

/-- Minimal polynomial of $1 - \beta = Q_2^3$ over $\mathbb{Q}$ (Section 4):
$\mathrm{minpoly}_{\mathbb{Q}}(1 - \beta) = X^3 - 6 X^2 + 3 X + 1$. -/
theorem one_sub_kanadeBeta_minpoly :
    minpoly ℚ (1 - kanadeBeta) = X ^ 3 - C 6 * X ^ 2 + C 3 * X + 1 := by
  let p : ℚ[X] := X ^ 3 - C 6 * X ^ 2 + C 3 * X + 1
  have hmonic : p.Monic := by
    simpa [p, sub_eq_add_neg, neg_mul] using (monic_cubic_poly (-6 : ℚ) (3 : ℚ)).1
  have haeval : Polynomial.aeval (1 - kanadeBeta) p = 0 := by
    simpa [p, eq_ratCast] using one_sub_kanadeBeta_cubic
  exact (minpoly.eq_of_irreducible_of_monic
    one_sub_kanadeBeta_minpoly_irreducible haeval hmonic).symm

end Papers.arxiv_2603_00836
