module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Le Lan, "On series involving
   $\binom{4k}{k}^{-1}$", arXiv:2609.22304 (v1), https://arxiv.org/abs/2609.22304. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Clausen
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic

import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Preliminary Results for Series Involving $\binom{4k}{k}^{-1}$

This module formalizes the introductory definitions and Section 2 (`Preliminary results`) of
Roman Le Lan, *On series involving $\binom{4k}{k}^{-1}$*, `arXiv:2609.22304v1`, under standard
Lean axioms:

1. **Quadratic polynomial basis**: the three quadratic polynomials
   $P_1 = (3X - 1)(3X - 2)$, $P_2 = X(X + 1)$, and $P_3 = X(4X - 1)$ in $\mathbb{R}[X]$, their
   linear independence, existence and uniqueness of the decomposition of every polynomial of degree
   at most $2$, and the explicit decompositions of $13X^2 - 15X + 2$ and $95X^2 - 84X + 16$.
2. **Beta function binomial and harmonic derivative identities**: reciprocal binomial evaluations
   in terms of Euler's Beta function `ProbabilityTheory.beta`, partial derivatives of $B(x, y)$ in
   terms of `Real.digamma`, the harmonic-binomial partial-derivative identity at positive integers,
   and parametric differentiation under the integral sign for $\int_0^1 t^{a-1}(1-t)^{b-1}\,dt$.
3. **Clausen function $\mathrm{Cl}_2$, character $\chi_{-3}$, Gieseking's L-value $K$, and rational
   logarithmic integral**: the complex series `clausenTwo`, its real specialization to
   `Real.multipleClausen [2]`, its integral representation $-\int_0^\theta \log|2\sin(t/2)|\,dt$,
   the duplication formula $\mathrm{Cl}_2(\pi/3) = \frac{3}{2}\mathrm{Cl}_2(2\pi/3)$, the primitive
   quadratic character `chiNegThree` modulo $3$, the equivalence of the three representations of
   $K = L(2, \chi_{-3})$, and the evaluation of $\int_0^1 \frac{\log(1-t)}{3t^2-6t+4}\,dt$.

## Main declarations

- `Papers.arxiv_2609_22304.quadBasisOne`, `Papers.arxiv_2609_22304.quadBasisTwo`,
  `Papers.arxiv_2609_22304.quadBasisThree`
- `Papers.arxiv_2609_22304.linearIndependent_quadBasis`,
  `Papers.arxiv_2609_22304.exists_quadratic_decomposition`,
  `Papers.arxiv_2609_22304.existsUnique_quadratic_decomposition`
- `Papers.arxiv_2609_22304.one_div_mul_choose_eq_beta`,
  `Papers.arxiv_2609_22304.hasDerivAt_beta_left`,
  `Papers.arxiv_2609_22304.harmonic_sub_div_mul_choose_eq_neg_deriv_beta_left`,
  `Papers.arxiv_2609_22304.deriv_beta_right_eq_integral`
- `Papers.arxiv_2609_22304.clausenTwo`, `Papers.arxiv_2609_22304.hasSum_clausenTwo_ofReal`,
  `Papers.arxiv_2609_22304.summable_clausenTwo_ofReal`,
  `Papers.arxiv_2609_22304.not_summable_clausenTwo_I`
- `Papers.arxiv_2609_22304.chiNegThree`, `Papers.arxiv_2609_22304.giesekingLValue`,
  `Papers.arxiv_2609_22304.giesekingLValue_eq_tsum`,
  `Papers.arxiv_2609_22304.giesekingLValue_eq_multipleClausen`,
  `Papers.arxiv_2609_22304.integral_log_one_sub_div_quadratic`

## Source correspondence

- Section 1, definitions of $K$, $\mathrm{Cl}_2$, and $B(x, y)$ including Equation (1.3)
  (lines 52–71): `clausenTwo`, `hasSum_clausenTwo_ofReal`, `summable_clausenTwo_ofReal`,
  `not_summable_clausenTwo_I`, `chiNegThree`, `giesekingLValue`, `lFunction_chiNegThree_two`,
  `giesekingLValue_eq_tsum`, `giesekingLValue_eq_multipleClausen`,
  `deriv_beta_right_eq_integral`.
- Section 2, Lemma 1 (lines 76–91) and downstream decompositions (lines 159, 211):
  `quadBasisOne`, `quadBasisTwo`, `quadBasisThree`, `linearIndependent_quadBasis`,
  `exists_quadratic_decomposition`, `existsUnique_quadratic_decomposition`,
  `quad_decomp_thirteen`, `quad_decomp_ninety_five`.
- Section 2, Lemma 2, Equation (2.1) (lines 93–110) and binomial-Beta reductions (lines 161–162,
  222–225): `one_div_mul_choose_eq_beta`, `one_div_mul_choose_four_mul_eq_beta`,
  `add_one_div_choose_four_mul_eq_beta`, `four_mul_sub_one_div_choose_four_mul_eq_beta`,
  `hasDerivAt_beta_left`, `hasDerivAt_beta_right`,
  `harmonic_sub_div_mul_choose_eq_neg_deriv_beta_left`,
  `harmonic_sub_div_mul_choose_eq_neg_deriv_beta_right`,
  `beta_mul_harmonic_sub_eq_neg_deriv_beta_right`.
- Section 2, Lemma 3, Equation (2.2) and proof Equations (2.3)–(2.5) (lines 112–151):
  `multipleClausen_two_eq_neg_integral`, `multipleClausen_two_pi_div_three_eq_mul_two_pi_div_three`,
  `integral_log_sin_zero_pi_div_three`, `integral_log_cos_zero_pi_div_three`,
  `integral_log_one_sub_div_quadratic_eq_sub`, `integral_log_one_sub_div_quadratic`.
-/

public section

namespace Papers.arxiv_2609_22304

open Filter MeasureTheory Polynomial Set
open scoped Nat Real Topology

/-! ### Quadratic polynomial basis and decomposition -/

/-- First basis polynomial $P_1(X) = (3X - 1)(3X - 2)$ in $\mathbb{R}[X]$. -/
noncomputable def quadBasisOne : ℝ[X] := (3 * X - 1) * (3 * X - 2)

/-- Second basis polynomial $P_2(X) = X(X + 1)$ in $\mathbb{R}[X]$. -/
noncomputable def quadBasisTwo : ℝ[X] := X * (X + 1)

/-- Third basis polynomial $P_3(X) = X(4X - 1)$ in $\mathbb{R}[X]$. -/
noncomputable def quadBasisThree : ℝ[X] := X * (4 * X - 1)

/-- Explicit polynomial formula for `quadBasisOne`. -/
theorem quadBasisOne_def : quadBasisOne = (3 * X - 1) * (3 * X - 2) := by rfl

/-- Explicit polynomial formula for `quadBasisTwo`. -/
theorem quadBasisTwo_def : quadBasisTwo = X * (X + 1) := by rfl

/-- Explicit polynomial formula for `quadBasisThree`. -/
theorem quadBasisThree_def : quadBasisThree = X * (4 * X - 1) := by rfl

/-- Pointwise evaluation of `quadBasisOne` on $\mathbb{R}$. -/
@[simp, grind =]
theorem eval_quadBasisOne (x : ℝ) : quadBasisOne.eval x = (3 * x - 1) * (3 * x - 2) := by
  simp [quadBasisOne]

/-- Pointwise evaluation of `quadBasisTwo` on $\mathbb{R}$. -/
@[simp, grind =]
theorem eval_quadBasisTwo (x : ℝ) : quadBasisTwo.eval x = x * (x + 1) := by
  simp [quadBasisTwo]

/-- Pointwise evaluation of `quadBasisThree` on $\mathbb{R}$. -/
@[simp, grind =]
theorem eval_quadBasisThree (x : ℝ) : quadBasisThree.eval x = x * (4 * x - 1) := by
  simp [quadBasisThree]

/-- The three quadratic polynomials $(3X - 1)(3X - 2)$, $X(X + 1)$, and $X(4X - 1)$ are
$\mathbb{R}$-linearly independent in $\mathbb{R}[X]$. -/
theorem linearIndependent_quadBasis :
    LinearIndependent ℝ ![quadBasisOne, quadBasisTwo, quadBasisThree] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg; rw [Fin.sum_univ_three] at hg
  have h0 := congrArg (Polynomial.eval 0) hg
  have h1 := congrArg (Polynomial.eval (-1)) hg
  have h2 := congrArg (Polynomial.eval 1) hg
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul, eval_quadBasisOne, eval_quadBasisTwo,
    eval_quadBasisThree, Polynomial.eval_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  have hg0 : g 0 = 0 := h0
  have hg2 : g 2 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  intro i; fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

private lemma coeff_quadBasis_comb (α β γ : ℝ) :
    (C α * quadBasisOne + C β * quadBasisTwo + C γ * quadBasisThree).coeff 0 = 2 * α ∧
    (C α * quadBasisOne + C β * quadBasisTwo + C γ * quadBasisThree).coeff 1 = -9 * α + β - γ ∧
    (C α * quadBasisOne + C β * quadBasisTwo + C γ * quadBasisThree).coeff 2 = 9 * α + β + 4 * γ ∧
    ∀ n : ℕ, 3 ≤ n →
      (C α * quadBasisOne + C β * quadBasisTwo + C γ * quadBasisThree).coeff n = 0 := by
  have hexp : C α * quadBasisOne + C β * quadBasisTwo + C γ * quadBasisThree =
      C (2 * α) + C (-9 * α + β - γ) * X + C (9 * α + β + 4 * γ) * X ^ 2 := by
    rw [quadBasisOne_def, quadBasisTwo_def, quadBasisThree_def]
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]; ring
  rw [hexp]
  refine ⟨?_, ?_, ?_, fun n hn ↦ ?_⟩
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · rcases n with _ | _ | _ | n <;> try omega
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

/-- Unique quadratic decomposition: every polynomial $P \in \mathbb{R}[X]$ of degree at most $2$
admits a unique triple $(\alpha, \beta, \gamma) \in \mathbb{R}^3$ such that
$P = \alpha(3X - 1)(3X - 2) + \beta X(X + 1) + \gamma X(4X - 1)$. -/
theorem existsUnique_quadratic_decomposition {P : ℝ[X]} (hP : P.degree ≤ 2) :
    ∃! t : ℝ × ℝ × ℝ,
      P = C t.1 * quadBasisOne + C t.2.1 * quadBasisTwo + C t.2.2 * quadBasisThree := by
  let c₀ := P.coeff 0; let c₁ := P.coeff 1; let c₂ := P.coeff 2
  refine ⟨(c₀ / 2, ((27 * c₀ + 8 * c₁ + 2 * c₂) / 10, (c₂ - c₁ - 9 * c₀) / 5)), ?_, ?_⟩
  · obtain ⟨hc0, hc1, hc2, hcn⟩ := coeff_quadBasis_comb
      (c₀ / 2) ((27 * c₀ + 8 * c₁ + 2 * c₂) / 10) ((c₂ - c₁ - 9 * c₀) / 5)
    ext n; rcases n with _ | _ | _ | n
    · dsimp only; rw [hc0]; dsimp only [c₀]; ring
    · dsimp only; rw [hc1]; dsimp only [c₀, c₁, c₂]; ring
    · dsimp only; rw [hc2]; dsimp only [c₀, c₁, c₂]; ring
    · dsimp only; rw [hcn (n + 3) (by omega)]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_le_of_lt hP (by exact_mod_cast (show 2 < n + 3 by omega)))
  · rintro ⟨α, β, γ⟩ hEq
    obtain ⟨hc0, hc1, hc2, _⟩ := coeff_quadBasis_comb α β γ
    have e0 : c₀ = 2 * α := by dsimp [c₀]; rw [hEq, hc0]
    have e1 : c₁ = -9 * α + β - γ := by dsimp [c₁]; rw [hEq, hc1]
    have e2 : c₂ = 9 * α + β + 4 * γ := by dsimp [c₂]; rw [hEq, hc2]
    ext <;> dsimp only <;> linarith

/-- Existence of the quadratic basis decomposition: for every polynomial $P \in \mathbb{R}[X]$ of
degree at most $2$, there exists a triple $(\alpha, \beta, \gamma) \in \mathbb{R}^3$ such that
$P = \alpha(3X - 1)(3X - 2) + \beta X(X + 1) + \gamma X(4X - 1)$. -/
theorem exists_quadratic_decomposition {P : ℝ[X]} (hP : P.degree ≤ 2) :
    ∃ t : ℝ × ℝ × ℝ,
      P = C t.1 * quadBasisOne + C t.2.1 * quadBasisTwo + C t.2.2 * quadBasisThree :=
  (existsUnique_quadratic_decomposition hP).exists

/-- `natDegree` form of unique quadratic decomposition for $P \in \mathbb{R}[X]$ with
`P.natDegree ≤ 2`. -/
theorem existsUnique_quadratic_decomposition_of_natDegree_le {P : ℝ[X]} (hP : P.natDegree ≤ 2) :
    ∃! t : ℝ × ℝ × ℝ,
      P = C t.1 * quadBasisOne + C t.2.1 * quadBasisTwo + C t.2.2 * quadBasisThree :=
  existsUnique_quadratic_decomposition (Polynomial.degree_le_of_natDegree_le hP)

/-- `natDegree` form of quadratic decomposition for $P \in \mathbb{R}[X]$ with
`P.natDegree ≤ 2`. -/
theorem exists_quadratic_decomposition_of_natDegree_le {P : ℝ[X]} (hP : P.natDegree ≤ 2) :
    ∃ α β γ : ℝ, P = C α * quadBasisOne + C β * quadBasisTwo + C γ * quadBasisThree := by
  obtain ⟨⟨α, β, γ⟩, h⟩ :=
    exists_quadratic_decomposition (Polynomial.degree_le_of_natDegree_le hP)
  exact ⟨α, β, γ, h⟩

/-- Explicit quadratic basis decomposition
$13X^2 - 15X + 2 = 1 \cdot P_1 - 4 \cdot P_2 + 2 \cdot P_3$. -/
theorem quad_decomp_thirteen :
    (13 : ℝ[X]) * X ^ 2 - 15 * X + 2 =
      1 * quadBasisOne - 4 * quadBasisTwo + 2 * quadBasisThree := by
  rw [quadBasisOne_def, quadBasisTwo_def, quadBasisThree_def]; ring

/-- Explicit quadratic basis decomposition
$95X^2 - 84X + 16 = 8 \cdot P_1 - 5 \cdot P_2 + 7 \cdot P_3$. -/
theorem quad_decomp_ninety_five :
    (95 : ℝ[X]) * X ^ 2 - 84 * X + 16 =
      8 * quadBasisOne - 5 * quadBasisTwo + 7 * quadBasisThree := by
  rw [quadBasisOne_def, quadBasisTwo_def, quadBasisThree_def]; ring

/-! ### Beta function binomial identities and partial derivatives -/

/-- For integers $n, m \ge 1$, the reciprocal binomial product satisfies
$\frac{1}{n \binom{n + m - 1}{n}} = B(n, m)$. -/
theorem one_div_mul_choose_eq_beta {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (1 : ℝ) / ((n : ℝ) * ((n + m - 1).choose n : ℝ)) =
      ProbabilityTheory.beta (n : ℝ) (m : ℝ) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hn; obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsum : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  rw [hsum, ProbabilityTheory.beta,
    show ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 by push_cast; ring,
    show ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 by push_cast; ring,
    show (a : ℝ) + 1 + ((b : ℝ) + 1) = ((a + b + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hchoose : ((a + b + 1).choose (a + 1) : ℝ) * ((a + 1).factorial : ℝ) * (b.factorial : ℝ) =
      ((a + b + 1).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : a + 1 ≤ a + b + 1)
    rw [show a + b + 1 - (a + 1) = b by omega] at h; exact_mod_cast h
  rw [Nat.factorial_succ a, Nat.cast_mul, show ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 by push_cast; ring]
    at hchoose
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  have habf : ((a + b + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 1))
  have hch_ne : ((a + b + 1).choose (a + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [ha1, hch_ne, habf]; linarith

private lemma choose_four_succ_factorial (m : ℕ) :
    ((4 * (m + 1)).choose (m + 1) : ℝ) * ((m + 1).factorial : ℝ) *
      ((3 * (m : ℝ) + 3) * (3 * (m : ℝ) + 2) * (3 * (m : ℝ) + 1) * ((3 * m).factorial : ℝ)) =
      (4 * (m : ℝ) + 4) * ((4 * m + 3).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 4 * (m + 1))
  rw [show 4 * (m + 1) - (m + 1) = (3 * m + 2) + 1 by omega, Nat.factorial_succ,
    show 3 * m + 2 = (3 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
    show 4 * (m + 1) = (4 * m + 3) + 1 by omega, Nat.factorial_succ] at h
  have hR : ((4 * (m + 1)).choose (m + 1) : ℝ) * ((m + 1).factorial : ℝ) *
      (((3 * m + 2 + 1) * ((3 * m + 1 + 1) * ((3 * m + 1) * (3 * m).factorial)) : ℕ) : ℝ) =
      (((4 * m + 3 + 1) * (4 * m + 3).factorial : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hR; linarith

/-- For every integer $k \ge 1$, $\frac{1}{k \binom{4k}{k}} = \frac{3}{4} B(3k, k)$. -/
theorem one_div_mul_choose_four_mul_eq_beta {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * ((4 * k).choose k : ℝ)) =
      (3 / 4 : ℝ) * ProbabilityTheory.beta (3 * (k : ℝ)) (k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hch := choose_four_succ_factorial m
  have hf3 : ((3 * m + 2).factorial : ℝ) =
      (3 * (m : ℝ) + 2) * (3 * (m : ℝ) + 1) * ((3 * m).factorial : ℝ) := by
    rw [show 3 * m + 2 = (3 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hf1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf1] at hch
  rw [ProbabilityTheory.beta,
    show 3 * ((m + 1 : ℕ) : ℝ) = ((3 * m + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
    show ((3 * m + 2 : ℕ) : ℝ) + 1 + ((m : ℝ) + 1) = ((4 * m + 3 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, hf3]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hc_ne : ((4 * (m + 1)).choose (m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hf4_ne : ((4 * m + 3).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hm1, hc_ne, hf4_ne]
  exact mul_right_cancel₀ hm1 (by linear_combination -hch)

/-- For every integer $k \ge 1$,
$\frac{k + 1}{(3k - 1)(3k - 2)\binom{4k}{k}} = \frac{3}{4} B(3k - 2, k + 2)$. -/
theorem add_one_div_choose_four_mul_eq_beta {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) / ((3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) * ((4 * k).choose k : ℝ)) =
      (3 / 4 : ℝ) * ProbabilityTheory.beta (3 * (k : ℝ) - 2) ((k : ℝ) + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hch := choose_four_succ_factorial m
  have hf2 : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [ProbabilityTheory.beta,
    show 3 * ((m + 1 : ℕ) : ℝ) - 2 = ((3 * m : ℕ) : ℝ) + 1 by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) + 2 = ((m + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
    show ((3 * m : ℕ) : ℝ) + 1 + (((m + 2 : ℕ) : ℝ) + 1) = ((4 * m + 3 : ℕ) : ℝ) + 1 by
      push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, hf2,
    show 3 * ((m + 1 : ℕ) : ℝ) - 1 = 3 * (m : ℝ) + 2 by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring,
    show ((3 * m : ℕ) : ℝ) + 1 = 3 * (m : ℝ) + 1 by push_cast; ring]
  have hc_ne : ((4 * (m + 1)).choose (m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hf4_ne : ((4 * m + 3).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [(by positivity : 3 * (m : ℝ) + 2 ≠ 0), (by positivity : 3 * (m : ℝ) + 1 ≠ 0),
    hc_ne, hf4_ne]
  exact mul_right_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0) (by linear_combination -hch)

/-- For every integer $k \ge 1$,
$\frac{4k - 1}{(3k - 1)(3k - 2)\binom{4k}{k}} = \frac{3}{4} B(3k - 2, k + 1)$. -/
theorem four_mul_sub_one_div_choose_four_mul_eq_beta {k : ℕ} (hk : 1 ≤ k) :
    (4 * (k : ℝ) - 1) / ((3 * (k : ℝ) - 1) * (3 * (k : ℝ) - 2) * ((4 * k).choose k : ℝ)) =
      (3 / 4 : ℝ) * ProbabilityTheory.beta (3 * (k : ℝ) - 2) ((k : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hch := choose_four_succ_factorial m
  have hf4 : ((4 * m + 3).factorial : ℝ) = (4 * (m : ℝ) + 3) * ((4 * m + 2).factorial : ℝ) := by
    rw [show 4 * m + 3 = (4 * m + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [hf4] at hch
  rw [ProbabilityTheory.beta,
    show 3 * ((m + 1 : ℕ) : ℝ) - 2 = ((3 * m : ℕ) : ℝ) + 1 by push_cast; ring,
    show ((3 * m : ℕ) : ℝ) + 1 + (((m + 1 : ℕ) : ℝ) + 1) = ((4 * m + 2 : ℕ) : ℝ) + 1 by
      push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show 4 * ((m + 1 : ℕ) : ℝ) - 1 = 4 * (m : ℝ) + 3 by push_cast; ring,
    show 3 * ((m + 1 : ℕ) : ℝ) - 1 = 3 * (m : ℝ) + 2 by push_cast; ring,
    show ((3 * m : ℕ) : ℝ) + 1 = 3 * (m : ℝ) + 1 by push_cast; ring]
  have hc_ne : ((4 * (m + 1)).choose (m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hf4_ne : ((4 * m + 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [(by positivity : 3 * (m : ℝ) + 2 ≠ 0), (by positivity : 3 * (m : ℝ) + 1 ≠ 0),
    hc_ne, hf4_ne]
  exact mul_right_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0) (by linear_combination -hch)

private lemma hasDerivAt_real_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
  have hΓ := Real.differentiableAt_Gamma (s := x) fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdig : Real.digamma x = deriv Real.Gamma x / Real.Gamma x := by
    rw [Real.digamma_def, logDeriv_apply]
  exact (show deriv Real.Gamma x = Real.Gamma x * Real.digamma x by
    rw [hdig]; field_simp [(Real.Gamma_pos_of_pos hx).ne']) ▸ hΓ.hasDerivAt

/-- Partial derivative of the Beta function with respect to its first variable: for $x > 0$ and
$y > 0$, $\frac{\partial}{\partial x} B(x, y) = B(x, y)(\psi(x) - \psi(x + y))$. -/
theorem hasDerivAt_beta_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ ProbabilityTheory.beta u y)
      (ProbabilityTheory.beta x y * (Real.digamma x - Real.digamma (x + y))) x := by
  have hxy : 0 < x + y := add_pos hx hy
  have hGxy : Real.Gamma (x + y) ≠ 0 := (Real.Gamma_pos_of_pos hxy).ne'
  have hd1 : HasDerivAt (fun u : ℝ ↦ Real.Gamma u * Real.Gamma y)
      (Real.Gamma x * Real.digamma x * Real.Gamma y) x :=
    (hasDerivAt_real_Gamma_of_pos hx).mul_const (Real.Gamma y)
  have hd2c := (hasDerivAt_real_Gamma_of_pos hxy).comp x ((hasDerivAt_id' x).add_const y)
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.Gamma (u + y))
      (Real.Gamma (x + y) * Real.digamma (x + y)) x := by
    simpa only [Function.comp_def, mul_one] using hd2c
  have hquot := hd1.div hd2 hGxy
  refine (hquot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [ProbabilityTheory.beta]
  field_simp [hGxy]

/-- Explicit `deriv` formula for $x \mapsto B(x, y)$ at $x > 0$, $y > 0$. -/
theorem deriv_beta_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun u : ℝ ↦ ProbabilityTheory.beta u y) x =
      ProbabilityTheory.beta x y * (Real.digamma x - Real.digamma (x + y)) :=
  (hasDerivAt_beta_left hx hy).deriv

/-- Partial derivative of the Beta function with respect to its second variable: for $x > 0$ and
$y > 0$, $\frac{\partial}{\partial y} B(x, y) = B(x, y)(\psi(y) - \psi(x + y))$. -/
theorem hasDerivAt_beta_right {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun v : ℝ ↦ ProbabilityTheory.beta x v)
      (ProbabilityTheory.beta x y * (Real.digamma y - Real.digamma (x + y))) y := by
  have h := hasDerivAt_beta_left hy hx
  rw [ProbabilityTheory.beta_comm y x, add_comm y x] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ProbabilityTheory.beta_comm x v)

/-- Explicit `deriv` formula for $y \mapsto B(x, y)$ at $x > 0$, $y > 0$. -/
theorem deriv_beta_right {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun v : ℝ ↦ ProbabilityTheory.beta x v) y =
      ProbabilityTheory.beta x y * (Real.digamma y - Real.digamma (x + y)) :=
  (hasDerivAt_beta_right hx hy).deriv

private lemma real_digamma_nat_add_one (n : ℕ) :
    Real.digamma ((n : ℝ) + 1) = (harmonic n : ℝ) - Real.eulerMascheroniConstant := by
  apply Complex.ofReal_injective
  rw [← Complex.digamma_ofReal, show (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 by push_cast; ring,
    Complex.digamma_nat_add_one]
  push_cast; rfl

/-- Harmonic-binomial partial-derivative identity: for all integers $n, m \ge 1$,
$\frac{H_{n + m - 1} - H_{n - 1}}{n \binom{n + m - 1}{n}}
  = -\left.\frac{\partial}{\partial x} B(x, m)\right|_{x = n}$. -/
theorem harmonic_sub_div_mul_choose_eq_neg_deriv_beta_left {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ((harmonic (n + m - 1) : ℝ) - (harmonic (n - 1) : ℝ)) /
        ((n : ℝ) * ((n + m - 1).choose n : ℝ)) =
      -deriv (fun x : ℝ ↦ ProbabilityTheory.beta x (m : ℝ)) (n : ℝ) := by
  rw [deriv_beta_left (by positivity) (by positivity), ← one_div_mul_choose_eq_beta hn hm,
    show (n : ℝ) + (m : ℝ) = ((n + m - 1 : ℕ) : ℝ) + 1 by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n + m)).symm,
    real_digamma_nat_add_one (n + m - 1),
    show Real.digamma (n : ℝ) = Real.digamma (((n - 1 : ℕ) : ℝ) + 1) by
      congr 1; exact_mod_cast (Nat.sub_add_cancel hn).symm,
    real_digamma_nat_add_one (n - 1)]
  ring

/-- Symmetric second-variable form of the harmonic-binomial partial-derivative identity: for all
integers $n, m \ge 1$,
$\frac{H_{n + m - 1} - H_{n - 1}}{n \binom{n + m - 1}{n}}
  = -\left.\frac{\partial}{\partial y} B(m, y)\right|_{y = n}$. -/
theorem harmonic_sub_div_mul_choose_eq_neg_deriv_beta_right {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ((harmonic (n + m - 1) : ℝ) - (harmonic (n - 1) : ℝ)) /
        ((n : ℝ) * ((n + m - 1).choose n : ℝ)) =
      -deriv (fun y : ℝ ↦ ProbabilityTheory.beta (m : ℝ) y) (n : ℝ) := by
  rw [harmonic_sub_div_mul_choose_eq_neg_deriv_beta_left hn hm]
  congr 2; funext y; exact ProbabilityTheory.beta_comm y (m : ℝ)

/-- Beta-product form of the second-variable harmonic partial-derivative identity: for all integers
$n, m \ge 1$,
$B(m, n)(H_{n + m - 1} - H_{n - 1}) = -\left.\frac{\partial}{\partial y} B(m, y)\right|_{y = n}$. -/
theorem beta_mul_harmonic_sub_eq_neg_deriv_beta_right {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ProbabilityTheory.beta (m : ℝ) (n : ℝ) *
        ((harmonic (n + m - 1) : ℝ) - (harmonic (n - 1) : ℝ)) =
      -deriv (fun y : ℝ ↦ ProbabilityTheory.beta (m : ℝ) y) (n : ℝ) := by
  rw [ProbabilityTheory.beta_comm (m : ℝ) (n : ℝ), ← one_div_mul_choose_eq_beta hn hm,
    one_div_mul_eq_div, harmonic_sub_div_mul_choose_eq_neg_deriv_beta_right hn hm]

private lemma intervalIntegrable_and_hasDerivAt_beta_right_integral {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log (1 - t))
        volume 0 1 ∧
      HasDerivAt (fun y : ℝ ↦ ProbabilityTheory.beta a y)
        (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log (1 - t)) b := by
  let s : Set ℝ := Ioo (b / 2) (b + 1)
  have hs : s ∈ 𝓝 b := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  let F : ℝ → ℝ → ℝ := fun y t ↦ t ^ (a - 1) * (1 - t) ^ (y - 1)
  let F' : ℝ → ℝ → ℝ := fun y t ↦ t ^ (a - 1) * (1 - t) ^ (y - 1) * Real.log (1 - t)
  let bound : ℝ → ℝ := fun t ↦ (4 / b) * (t ^ (a - 1) * (1 - t) ^ (b / 4 - 1))
  have hF_meas : ∀ᶠ y in 𝓝 b, AEStronglyMeasurable (F y) (volume.restrict (uIoc 0 1)) :=
    Eventually.of_forall fun y ↦ (by fun_prop : Measurable (F y)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F b) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  have hF'_meas : AEStronglyMeasurable (F' b) (volume.restrict (uIoc 0 1)) :=
    (by fun_prop : Measurable (F' b)).aestronglyMeasurable
  have hbound_int : IntervalIntegrable bound volume 0 1 :=
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha (by positivity : 0 < b / 4)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul (4 / b)
  have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 → ∀ y ∈ s, ‖F' y t‖ ≤ bound t := by
    filter_upwards [hae_ne] with t ht1 ht y hy
    rw [uIoc_of_le zero_le_one] at ht; rcases ht with ⟨ht0, ht_le⟩
    have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht_le ht1)
    have h1t_le : 1 - t ≤ 1 := by linarith
    have hexp : (b / 4) * (-Real.log (1 - t)) ≤ (1 - t) ^ (-(b / 4)) := by
      calc (b / 4) * (-Real.log (1 - t)) ≤ Real.exp ((b / 4) * (-Real.log (1 - t))) :=
            by linarith [Real.add_one_le_exp ((b / 4) * (-Real.log (1 - t)))]
        _ = (1 - t) ^ (-(b / 4)) := by rw [Real.rpow_def_of_pos h1t]; congr 1; ring
    have hlog_le : |Real.log (1 - t)| ≤ (4 / b) * (1 - t) ^ (-(b / 4)) := by
      rw [abs_of_nonpos (Real.log_nonpos h1t.le h1t_le)]
      exact (le_div_iff₀' (by positivity : 0 < b / 4)).mpr hexp |>.trans_eq (by ring)
    have hrpow_le : (1 - t) ^ (y - 1) ≤ (1 - t) ^ (b / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge h1t h1t_le (by linarith [hy.1])
    have hta_pos : 0 < t ^ (a - 1) := Real.rpow_pos_of_pos ht0 _
    have h1ty_pos : 0 < (1 - t) ^ (y - 1) := Real.rpow_pos_of_pos h1t _
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hta_pos, abs_of_pos h1ty_pos]
    calc t ^ (a - 1) * (1 - t) ^ (y - 1) * |Real.log (1 - t)|
        ≤ t ^ (a - 1) * (1 - t) ^ (b / 2 - 1) * ((4 / b) * (1 - t) ^ (-(b / 4))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hta_pos.le) hlog_le (abs_nonneg _)
            (mul_nonneg hta_pos.le (Real.rpow_nonneg h1t.le _))
      _ = (4 / b) * (t ^ (a - 1) * ((1 - t) ^ (b / 2 - 1) * (1 - t) ^ (-(b / 4)))) := by ring
      _ = (4 / b) * (t ^ (a - 1) * (1 - t) ^ (b / 4 - 1)) := by
          rw [← Real.rpow_add h1t]; congr 3; ring
  have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 → ∀ y ∈ s, HasDerivAt (fun u ↦ F u t) (F' y t) y := by
    filter_upwards [hae_ne] with t ht1 ht y _
    rw [uIoc_of_le zero_le_one] at ht
    have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    dsimp only [F, F']
    have hd := (((hasDerivAt_id y).sub_const 1).const_rpow h1t).const_mul (t ^ (a - 1))
    dsimp only [id] at hd; exact hd.congr_deriv (by ring)
  obtain ⟨hint, hderiv⟩ :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound hbound_int h_diff
  have hev : (fun y : ℝ ↦ ∫ t in (0 : ℝ)..1, F y t) =ᶠ[𝓝 b]
      fun y : ℝ ↦ ProbabilityTheory.beta a y := by
    filter_upwards [hs] with y hy
    have hy_pos : 0 < y := by linarith [hy.1]
    exact TauCeti.integral_rpow_mul_one_sub_rpow ha hy_pos
  exact ⟨hint, hderiv.congr_of_eventuallyEq hev.symm⟩

/-- Interval integrability of the logarithmic Beta kernel
$t^{a - 1} (1 - t)^{b - 1} \log(1 - t)$ on $[0, 1]$ for $a > 0$ and $b > 0$. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log (1 - t))
      volume 0 1 :=
  (intervalIntegrable_and_hasDerivAt_beta_right_integral ha hb).1

/-- Parametric integral derivative of Euler's Beta integral with respect to its second variable:
for $a > 0$ and $b > 0$,
`HasDerivAt (fun y ↦ B(a, y)) (∫ t in 0..1, t^(a-1) (1-t)^(b-1) log(1-t)) b`. -/
theorem hasDerivAt_beta_right_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun y : ℝ ↦ ProbabilityTheory.beta a y)
      (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log (1 - t)) b :=
  (intervalIntegrable_and_hasDerivAt_beta_right_integral ha hb).2

/-- Differentiating Euler's Beta integral under the integral sign with respect to its second
variable: for $a > 0$ and $b > 0$,
$\frac{\partial}{\partial y} B(a, y)\big|_{y = b}
  = \int_0^1 t^{a - 1} (1 - t)^{b - 1} \log(1 - t)\,dt$. -/
theorem deriv_beta_right_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun y : ℝ ↦ ProbabilityTheory.beta a y) b =
      ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log (1 - t) :=
  (hasDerivAt_beta_right_eq_integral ha hb).deriv

/-! ### Clausen function $\mathrm{Cl}_2$, Dirichlet character $\chi_{-3}$, and constant $K$ -/

/-- The Clausen function $\mathrm{Cl}_2(z) = \sum_{k=1}^\infty \frac{\sin(k z)}{k^2}$ on
$\mathbb{C}$. -/
noncomputable def clausenTwo (z : ℂ) : ℂ :=
  ∑' k : ℕ, Complex.sin (((k + 1 : ℕ) : ℂ) * z) / ((k + 1 : ℕ) : ℂ) ^ 2

/-- Series definition of `clausenTwo`. -/
theorem clausenTwo_def (z : ℂ) :
    clausenTwo z = ∑' k : ℕ, Complex.sin (((k + 1 : ℕ) : ℂ) * z) / ((k + 1 : ℕ) : ℂ) ^ 2 := by rfl

/-- Unshifted `ℕ`-indexed series form $\mathrm{Cl}_2(z) = \sum_{k=0}^\infty \sin(kz) / k^2$, using
the vanishing of the $k = 0$ term. -/
theorem clausenTwo_eq_tsum_nat (z : ℂ) :
    clausenTwo z = ∑' k : ℕ, Complex.sin ((k : ℂ) * z) / (k : ℂ) ^ 2 := by
  rw [clausenTwo_def]
  exact Function.Injective.tsum_eq (f := fun k : ℕ ↦ Complex.sin ((k : ℂ) * z) / (k : ℂ) ^ 2)
    Nat.succ_injective fun k hk ↦ by
      rcases k with _ | k
      · exact False.elim (hk (by simp))
      · exact ⟨k, rfl⟩

/-- On real arguments, `clausenTwo` coincides with `Real.multipleClausen [2]`. -/
@[simp, grind =]
theorem clausenTwo_ofReal (θ : ℝ) :
    clausenTwo (θ : ℂ) = (Real.multipleClausen [2] θ : ℂ) := by
  rw [clausenTwo_def, Real.multipleClausen_singleton (by decide : 2 ≤ 2) θ,
    ite_eq_left (by decide : Even 2), Complex.ofReal_tsum]
  exact tsum_congr fun _ ↦ by push_cast; rfl

/-- On real arguments $\theta \in \mathbb{R}$, the defining trigonometric series
$\sum_{k=1}^\infty \sin(k\theta)/k^2$ converges in $\mathbb{C}$ to
`Real.multipleClausen [2] θ`. -/
theorem hasSum_clausenTwo_ofReal (θ : ℝ) :
    HasSum (fun k : ℕ ↦ Complex.sin (((k + 1 : ℕ) : ℂ) * (θ : ℂ)) / ((k + 1 : ℕ) : ℂ) ^ 2)
      (Real.multipleClausen [2] θ : ℂ) := by
  have h2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).comp_injective
      (add_left_injective 1) |>.congr fun k ↦ by simp
  have hs : Summable (fun k : ℕ ↦ Real.sin ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ 2)) := by
    refine Summable.of_norm_bounded h2 fun k ↦ ?_
    have hk1 : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk1]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hk1.le
  have hreal : HasSum (fun k : ℕ ↦ Real.sin ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ 2))
      (Real.multipleClausen [2] θ) := by
    rw [Real.multipleClausen_singleton (by decide : 2 ≤ 2) θ, ite_eq_left (by decide : Even 2)]
    exact hs.hasSum
  exact (Complex.hasSum_ofReal.mpr hreal).congr_fun fun _ ↦ by push_cast; rfl

/-- Summability of the Clausen trigonometric series $\sum_{k=1}^\infty \sin(k\theta)/k^2$ in
$\mathbb{C}$ for real $\theta \in \mathbb{R}$. -/
theorem summable_clausenTwo_ofReal (θ : ℝ) :
    Summable (fun k : ℕ ↦ Complex.sin (((k + 1 : ℕ) : ℂ) * (θ : ℂ)) / ((k + 1 : ℕ) : ℂ) ^ 2) :=
  (hasSum_clausenTwo_ofReal θ).summable

/-- At $z = i \in \mathbb{C}$, the trigonometric series $\sum_{k=1}^\infty \sin(kz)/k^2$ is not
summable because $|\sin(ki)| = \sinh k$ grows exponentially. -/
theorem not_summable_clausenTwo_I :
    ¬ Summable
      (fun k : ℕ ↦ Complex.sin (((k + 1 : ℕ) : ℂ) * Complex.I) / ((k + 1 : ℕ) : ℂ) ^ 2) := by
  intro hs
  have ht : Tendsto
      (fun k : ℕ ↦ ‖Complex.sin (((k + 1 : ℕ) : ℂ) * Complex.I) / ((k + 1 : ℕ) : ℂ) ^ 2‖)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_atTop_zero
  have hlt : ∀ᶠ k : ℕ in atTop,
      ‖Complex.sin (((k + 1 : ℕ) : ℂ) * Complex.I) / ((k + 1 : ℕ) : ℂ) ^ 2‖ < 1 :=
    (tendsto_order.mp ht).2 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
  let k : ℕ := max N 12
  have hk12 : 12 ≤ k := le_max_right N 12
  let x : ℝ := ((k + 1 : ℕ) : ℝ)
  have hx13 : (13 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (by omega : 13 ≤ k + 1)
  have hx0 : 0 ≤ x := by linarith
  have hexp_ge : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have h4 := Real.sum_le_exp_of_nonneg hx0 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    linarith
  have hexp_neg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsinh_ge : x ^ 2 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    nlinarith
  have hnorm_eq :
      ‖Complex.sin (((k + 1 : ℕ) : ℂ) * Complex.I) / ((k + 1 : ℕ) : ℂ) ^ 2‖ =
        Real.sinh x / x ^ 2 := by
    have hcast : ((k + 1 : ℕ) : ℂ) = (x : ℂ) := by dsimp [x]
    rw [hcast, Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_div, norm_mul, Complex.norm_I,
      mul_one, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith : 0 ≤ Real.sinh x), Real.norm_of_nonneg hx0]
  have hge1 : 1 ≤ ‖Complex.sin (((k + 1 : ℕ) : ℂ) * Complex.I) / ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
    rw [hnorm_eq, one_le_div (by positivity)]
    exact hsinh_ge
  linarith [hN k (le_max_left N 12)]

private lemma clog_one_sub_exp_I_mul {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (2 * π)) :
    Complex.log (1 - Complex.exp (Complex.I * t)) =
      (Real.log (2 * Real.sin (t / 2)) : ℂ) + ((t / 2 - π / 2 : ℝ) : ℂ) * Complex.I := by
  have hsin_pos : 0 < 2 * Real.sin (t / 2) := mul_pos two_pos
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos]))
  let w : ℂ := (Real.log (2 * Real.sin (t / 2)) : ℂ) + ((t / 2 - π / 2 : ℝ) : ℂ) * Complex.I
  have hw_exp : Complex.exp w = 1 - Complex.exp (Complex.I * t) := by
    dsimp only [w]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hsin_pos]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Complex.sub_re, Complex.one_re, mul_comm Complex.I (t : ℂ),
        Complex.exp_ofReal_mul_I_re, show t / 2 - π / 2 = -(π / 2 - t / 2) by ring, Real.cos_neg,
        Real.cos_pi_div_two_sub]
      have hcos := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at hcos
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Complex.sub_im, Complex.one_im, zero_sub,
        mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_im,
        show t / 2 - π / 2 = -(π / 2 - t / 2) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
      have hsin := Real.sin_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at hsin; linarith
  have hw_im : w.im = t / 2 - π / 2 := by dsimp [w]; simp
  rw [← hw_exp, Complex.log_exp (by rw [hw_im]; linarith [ht.1, Real.pi_pos])
    (by rw [hw_im]; linarith [ht.2, Real.pi_pos])]

/-- Integral representation of the real Clausen function $\mathrm{Cl}_2$: for every
$\theta \in \mathbb{R}$,
$\mathrm{Cl}_2(\theta) = -\int_0^\theta \log |2 \sin(t / 2)|\,dt$. -/
theorem multipleClausen_two_eq_neg_integral (θ : ℝ) :
    Real.multipleClausen [2] θ = -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin (t / 2)| := by
  have hIcc : ∀ σ ∈ Icc (0 : ℝ) (2 * π), Real.multipleClausen [2] σ = Real.logSine 2 0 σ := by
    intro σ hσ
    have hcirc : MultipleZeta.multiplePolylog [2] (Complex.exp (Complex.I * σ)) -
        (MultipleZeta.multipleZeta [2] : ℂ) =
        ∫ t in (0 : ℝ)..σ, Complex.I * -Complex.log (1 - Complex.exp (Complex.I * t)) := by
      simpa using MultipleZeta.multiplePolylog_two_exp_I_mul_sub_zeta 0 hσ
    have hae : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc 0 σ →
        Complex.I * -Complex.log (1 - Complex.exp (Complex.I * t)) =
          ((t / 2 - π / 2 : ℝ) : ℂ) +
            Complex.I * ((-Real.log |2 * Real.sin (t / 2)| : ℝ) : ℂ) := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 2 * π := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht2 ht; rw [uIoc_of_le hσ.1] at ht
      have ht_oo : t ∈ Ioo (0 : ℝ) (2 * π) := ⟨ht.1, lt_of_le_of_ne (ht.2.trans hσ.2) ht2⟩
      have hpos : 0 < 2 * Real.sin (t / 2) := mul_pos two_pos
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht_oo.1]) (by linarith [ht_oo.2, Real.pi_pos]))
      rw [clog_one_sub_exp_I_mul ht_oo, abs_of_pos hpos]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hint_re : IntervalIntegrable (fun t : ℝ ↦ ((t / 2 - π / 2 : ℝ) : ℂ)) volume 0 σ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 σ
    have hint_im : IntervalIntegrable
        (fun t : ℝ ↦ Complex.I * ((-Real.log |2 * Real.sin (t / 2)| : ℝ) : ℂ)) volume 0 σ := by
      have hr : IntervalIntegrable (fun t : ℝ ↦ -Real.log |2 * Real.sin (t / 2)|) volume 0 σ :=
        ((Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 σ).const_mul
          (-1)).congr fun _ _ ↦ by simp
      have hc : IntervalIntegrable
          (fun t : ℝ ↦ ((-Real.log |2 * Real.sin (t / 2)| : ℝ) : ℂ)) volume 0 σ :=
        ⟨Complex.ofRealCLM.integrable_comp hr.1, Complex.ofRealCLM.integrable_comp hr.2⟩
      exact hc.const_mul Complex.I
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add hint_re hint_im,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal] at hcirc
    have him := congrArg Complex.im hcirc
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.add_im, Complex.I_mul_im,
      Complex.ofReal_re, zero_add] at him
    rw [Real.multipleClausen_of_even (by simp), him, Real.logSine_def,
      ← intervalIntegral.integral_neg]; simp
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let m : ℤ := ⌊θ / (2 * π)⌋; let σ : ℝ := θ - 2 * m * π
  have hσ0 : 0 ≤ σ := by dsimp [σ]; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * π)))]
  have hσ2 : σ ≤ 2 * π := by
    dsimp [σ]; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * π)))]
  have hθ_eq : θ = 2 * m * π + σ := by dsimp [σ]; ring
  have hper_cl : Real.multipleClausen [2] (2 * m * π + σ) = Real.multipleClausen [2] σ := by
    have hstep : ∀ k : ℤ, Real.multipleClausen [2] (σ + k * (2 * π)) =
        Real.multipleClausen [2] σ := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [show σ + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * π) =
            (σ + ((k : ℤ) : ℝ) * (2 * π)) + 2 * π by push_cast; ring,
          Real.multipleClausen_add_two_pi, ih]
      | pred k ih =>
        have h := Real.multipleClausen_add_two_pi [2] (σ + (((-k : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
        rw [show σ + (((-k : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π =
            σ + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring] at h
        have ih' : Real.multipleClausen [2] (σ + ((-k : ℤ) : ℝ) * (2 * π)) =
            Real.multipleClausen [2] σ := ih
        simpa [Int.cast_sub, Int.cast_neg] using h.symm.trans ih'
    simpa [show 2 * (m : ℝ) * π + σ = σ + (m : ℝ) * (2 * π) by ring] using hstep m
  have hper_ls : Real.logSine 2 0 (2 * m * π + σ) = Real.logSine 2 0 σ := by
    rw [Real.logSine_two_pi_mul_add (by decide : 0 < 2) m σ,
      Real.logSine_zero_two_pi_mul 2 m, Real.logSine_two_pi]; simp
  have hls_eq : Real.logSine 2 0 θ = -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin (t / 2)| := by
    simp [Real.logSine_def]
  rw [← hls_eq, hθ_eq, hper_cl, hper_ls, hIcc σ ⟨hσ0, hσ2⟩]

/-- On $[0, 2\pi]$, the absolute value in the integral representation of $\mathrm{Cl}_2$ may be
dropped: $\mathrm{Cl}_2(\theta) = -\int_0^\theta \log(2 \sin(t / 2))\,dt$. -/
theorem multipleClausen_two_eq_neg_integral_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * π)) :
    Real.multipleClausen [2] θ = -∫ t in (0 : ℝ)..θ, Real.log (2 * Real.sin (t / 2)) := by
  have h := Real.logSine_eq_of_mem_Icc 2 0 hθ
  simp only [Nat.reduceSub, pow_zero, pow_one, one_mul] at h
  rw [multipleClausen_two_eq_neg_integral, ← h, Real.logSine_def]; simp

/-- Complex-coerced integral representation of `clausenTwo` on real arguments. -/
theorem clausenTwo_ofReal_eq_neg_integral (θ : ℝ) :
    clausenTwo (θ : ℂ) = ((-∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin (t / 2)| : ℝ) : ℂ) := by
  rw [clausenTwo_ofReal, multipleClausen_two_eq_neg_integral]

/-- Duplication formula for $\mathrm{Cl}_2$: for every $\theta \in \mathbb{R}$,
$\mathrm{Cl}_2(2\theta) = 2\,\mathrm{Cl}_2(\theta) - 2\,\mathrm{Cl}_2(\pi - \theta)$. -/
theorem multipleClausen_two_two_mul (θ : ℝ) :
    Real.multipleClausen [2] (2 * θ) =
      2 * Real.multipleClausen [2] θ - 2 * Real.multipleClausen [2] (π - θ) := by
  have hsum_cl : ∀ x : ℝ,
      HasSum (fun k : ℕ ↦ Real.sin ((k + 1 : ℝ) * x) / ((k + 1 : ℝ) ^ 2))
        (Real.multipleClausen [2] x) := fun x ↦ by
    have h2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) :=
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).comp_injective
        (add_left_injective 1) |>.congr fun k ↦ by simp
    have hs : Summable (fun k : ℕ ↦ Real.sin ((k + 1 : ℝ) * x) / ((k + 1 : ℝ) ^ 2)) := by
      refine Summable.of_norm_bounded h2 fun k ↦ ?_
      have hk1 : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hk1]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hk1.le
    rw [Real.multipleClausen_singleton (by decide : 2 ≤ 2) x, ite_eq_left (by decide : Even 2)]
    exact hs.hasSum
  let d : ℕ → ℝ := fun k ↦ Real.sin ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ 2) -
    Real.sin ((k + 1 : ℝ) * (π - θ)) / ((k + 1 : ℝ) ^ 2)
  have hd_sum := (hsum_cl θ).sub (hsum_cl (π - θ))
  have hd_even : HasSum (fun m : ℕ ↦ d (2 * m)) 0 := by
    refine hasSum_zero.congr_fun fun m ↦ ?_
    dsimp only [d]
    have hsin : Real.sin (((2 * m : ℕ) + 1 : ℝ) * (π - θ)) =
        Real.sin (((2 * m : ℕ) + 1 : ℝ) * θ) := by
      rw [show ((2 * m : ℕ) + 1 : ℝ) * (π - θ) =
          (π - ((2 * m : ℕ) + 1 : ℝ) * θ) + (m : ℤ) * (2 * π) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
    rw [hsin, sub_self]
  have hd_odd : HasSum (fun m : ℕ ↦ d (2 * m + 1))
      ((1 / 2 : ℝ) * Real.multipleClausen [2] (2 * θ)) := by
    refine ((hsum_cl (2 * θ)).mul_left (1 / 2 : ℝ)).congr_fun fun m ↦ ?_
    dsimp only [d]
    have hsin : Real.sin (((2 * m + 1 : ℕ) + 1 : ℝ) * (π - θ)) =
        -Real.sin (((2 * m + 1 : ℕ) + 1 : ℝ) * θ) := by
      rw [show ((2 * m + 1 : ℕ) + 1 : ℝ) * (π - θ) =
          (-(((2 * m + 1 : ℕ) + 1 : ℝ) * θ)) + ((m + 1 : ℕ) : ℤ) * (2 * π) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    rw [hsin, show ((2 * m + 1 : ℕ) + 1 : ℝ) * θ = ((m : ℝ) + 1) * (2 * θ) by push_cast; ring,
      show ((2 * m + 1 : ℕ) + 1 : ℝ) = 2 * ((m : ℝ) + 1) by push_cast; ring]
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  linarith [hd_sum.unique (hd_even.even_add_odd hd_odd)]

/-- Duplication relation at $\pi / 3$:
$\mathrm{Cl}_2(\pi / 3) = \frac{3}{2}\,\mathrm{Cl}_2(2\pi / 3)$. -/
theorem multipleClausen_two_pi_div_three_eq_mul_two_pi_div_three :
    Real.multipleClausen [2] (π / 3) = (3 / 2 : ℝ) * Real.multipleClausen [2] (2 * π / 3) := by
  have h := multipleClausen_two_two_mul (π / 3)
  rw [show 2 * (π / 3) = 2 * π / 3 by ring, show π - π / 3 = 2 * π / 3 by ring] at h; linarith

/-- The primitive real quadratic Dirichlet character $\chi_{-3}$ modulo $3$, taking complex
values $0, 1, -1$ on residue classes $0, 1, 2 \pmod{3}$. -/
noncomputable def chiNegThree : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

/-- Explicit definition of `chiNegThree` from `quadraticChar (ZMod 3)`. -/
theorem chiNegThree_def :
    chiNegThree = (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ) := by rfl

private lemma quadraticChar_zmod_three_two : quadraticChar (ZMod 3) 2 = -1 := by decide

/-- Explicit values of `chiNegThree` on natural numbers according to residue modulo $3$. -/
theorem chiNegThree_natCast (n : ℕ) :
    chiNegThree (n : ZMod 3) =
      if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0 := by
  have hmod : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3]
    push_cast; simp [show (3 : ZMod 3) = 0 from ZMod.natCast_self 3]
  rw [hmod, chiNegThree_def, MulChar.ringHomComp_apply, Int.coe_castRingHom]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases h : n % 3
  · simp
  · simp
  · change ((quadraticChar (ZMod 3) 2 : ℤ) : ℂ) = if 2 = 1 then 1 else if 2 = 2 then -1 else 0
    rw [quadraticChar_zmod_three_two]; norm_num

/-- The Dirichlet character `chiNegThree` is primitive of conductor $3$. -/
theorem isPrimitive_chiNegThree : chiNegThree.IsPrimitive := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [DirichletCharacter.IsPrimitive, ← DirichletCharacter.changeLevel_self chiNegThree]
  exact DirichletCharacter.conductor_changeLevel_quadraticChar (by norm_num) (by decide) dvd_rfl

/-- Gieseking's L-value $K = \mathrm{Re}\,L(2, \chi_{-3})$. -/
noncomputable def giesekingLValue : ℝ := (DirichletCharacter.LFunction chiNegThree 2).re

/-- Explicit definition of `giesekingLValue` as the real part of $L(2, \chi_{-3})$. -/
theorem giesekingLValue_def :
    giesekingLValue = (DirichletCharacter.LFunction chiNegThree 2).re := by rfl

private noncomputable def chiThreeTerm (n : ℕ) : ℝ :=
  if n % 3 = 1 then 1 / (n : ℝ) ^ 2 else if n % 3 = 2 then -(1 / (n : ℝ) ^ 2) else 0

private lemma summable_chiThreeTerm : Summable chiThreeTerm := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) fun n ↦ ?_
  dsimp only [chiThreeTerm]; split_ifs <;> simp

private def natProdFinThreeEquiv : ℕ × Fin 3 ≃ ℕ where
  toFun p := 3 * p.1 + p.2.1
  invFun n := (n / 3, ⟨n % 3, Nat.mod_lt n (by decide)⟩)
  left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ by ext <;> dsimp only <;> omega
  right_inv n := by dsimp only; omega

private lemma hasSum_chiThreeTerm_grouped :
    HasSum (fun q : ℕ ↦ 1 / (3 * (q : ℝ) + 1) ^ 2 - 1 / (3 * (q : ℝ) + 2) ^ 2)
      (∑' n : ℕ, chiThreeTerm n) := by
  have hsum_prod : Summable (fun p : ℕ × Fin 3 ↦ chiThreeTerm (natProdFinThreeEquiv p)) :=
    natProdFinThreeEquiv.summable_iff.mpr summable_chiThreeTerm
  rw [← natProdFinThreeEquiv.tsum_eq]
  have hfib : HasSum (fun q : ℕ ↦ ∑ r : Fin 3, chiThreeTerm (natProdFinThreeEquiv (q, r)))
      (∑' p : ℕ × Fin 3, chiThreeTerm (natProdFinThreeEquiv p)) :=
    hsum_prod.hasSum.prod_fiberwise fun _ ↦ hasSum_fintype _
  refine hfib.congr_fun fun q ↦ ?_
  rw [Fin.sum_univ_three]
  dsimp only [natProdFinThreeEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
    chiThreeTerm]
  rw [show (3 * q + 0) % 3 = 0 by omega, show (3 * q + 1) % 3 = 1 by omega,
    show (3 * q + 2) % 3 = 2 by omega]
  simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add]; push_cast; ring

private lemma lSeries_chiNegThree_two_eq_tsum_chiThreeTerm :
    LSeries (chiNegThree ·) 2 = ((∑' n : ℕ, chiThreeTerm n : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [chiThreeTerm]
  · rw [LSeries.term_of_ne_zero hn, chiNegThree_natCast,
      show (n : ℂ) ^ (2 : ℂ) = (n : ℂ) ^ (2 : ℕ) from Complex.cpow_natCast (n : ℂ) 2]
    dsimp only [chiThreeTerm]; split_ifs <;> push_cast <;> ring

/-- The Dirichlet L-function $L(2, \chi_{-3})$ is real and equals `giesekingLValue`. -/
theorem lFunction_chiNegThree_two :
    DirichletCharacter.LFunction chiNegThree 2 = (giesekingLValue : ℂ) := by
  have hLS : DirichletCharacter.LFunction chiNegThree 2 =
      ((∑' n : ℕ, chiThreeTerm n : ℝ) : ℂ) := by
    rw [DirichletCharacter.LFunction_eq_LSeries chiNegThree (by norm_num : 1 < (2 : ℂ).re),
      lSeries_chiNegThree_two_eq_tsum_chiThreeTerm]
  rw [giesekingLValue_def, hLS, Complex.ofReal_re]

/-- The Dirichlet L-series $\sum_{n=1}^\infty \chi_{-3}(n) / n^2$ equals `giesekingLValue`. -/
theorem lSeries_chiNegThree_two :
    LSeries (chiNegThree ·) 2 = (giesekingLValue : ℂ) := by
  rw [← DirichletCharacter.LFunction_eq_LSeries chiNegThree (by norm_num : 1 < (2 : ℂ).re),
    lFunction_chiNegThree_two]

/-- Convergent paired series representation of $K$:
$\sum_{n=0}^\infty \left(\frac{1}{(3n + 1)^2} - \frac{1}{(3n + 2)^2}\right) = K$. -/
theorem hasSum_giesekingLValue :
    HasSum (fun n : ℕ ↦ 1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2)
      giesekingLValue := by
  have h := congrArg Complex.re lSeries_chiNegThree_two
  rw [lSeries_chiNegThree_two_eq_tsum_chiThreeTerm, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h ▸ hasSum_chiThreeTerm_grouped

/-- `tsum` form of the paired series representation of $K$:
$K = \sum_{n=0}^\infty \left(\frac{1}{(3n + 1)^2} - \frac{1}{(3n + 2)^2}\right)$. -/
theorem giesekingLValue_eq_tsum :
    giesekingLValue =
      ∑' n : ℕ, (1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2) :=
  hasSum_giesekingLValue.tsum_eq.symm

/-- Value of $\mathrm{Cl}_2(2\pi / 3)$ in terms of $K$:
$\mathrm{Cl}_2(2\pi / 3) = \frac{\sqrt{3}}{2} K$. -/
theorem multipleClausen_two_two_pi_div_three :
    Real.multipleClausen [2] (2 * π / 3) = (√3 / 2) * giesekingLValue := by
  have hre : ∑' n : ℕ, chiThreeTerm n = giesekingLValue := by
    have h := congrArg Complex.re lSeries_chiNegThree_two
    rwa [lSeries_chiNegThree_two_eq_tsum_chiThreeTerm, Complex.ofReal_re, Complex.ofReal_re] at h
  rw [← hre, Real.multipleClausen_singleton (by decide : 2 ≤ 2) (2 * π / 3),
    ite_eq_left (by decide : Even 2)]
  have hshift : (∑' k : ℕ, Real.sin ((k + 1 : ℝ) * (2 * π / 3)) / ((k + 1 : ℝ) ^ 2)) =
      ∑' n : ℕ, Real.sin ((n : ℝ) * (2 * π / 3)) / ((n : ℝ) ^ 2) := by
    have hf : (fun k : ℕ ↦ Real.sin ((k + 1 : ℝ) * (2 * π / 3)) / ((k + 1 : ℝ) ^ 2)) =
        fun k : ℕ ↦ Real.sin (((k + 1 : ℕ) : ℝ) * (2 * π / 3)) / (((k + 1 : ℕ) : ℝ) ^ 2) := by
      funext k; push_cast; rfl
    rw [hf]
    exact Function.Injective.tsum_eq
      (f := fun n : ℕ ↦ Real.sin ((n : ℝ) * (2 * π / 3)) / ((n : ℝ) ^ 2))
      Nat.succ_injective fun n hn ↦ by
        rcases n with _ | n
        · exact False.elim (hn (by simp))
        · exact ⟨n, rfl⟩
  rw [hshift, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
  have hmod : (n : ℝ) * (2 * π / 3) =
      ((n % 3 : ℕ) : ℝ) * (2 * π / 3) + (((n / 3 : ℕ) : ℤ) : ℝ) * (2 * π) := by
    have hn : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + ((n % 3 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n 3).symm
    rw [Int.cast_natCast, hn]; ring
  rw [hmod, Real.sin_add_int_mul_two_pi]; dsimp only [chiThreeTerm]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases h : n % 3
  · simp
  · rw [Nat.cast_one, show (1 : ℝ) * (2 * π / 3) = π - π / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]; simp only [↓reduceIte]; ring
  · rw [Nat.cast_ofNat, show (2 : ℝ) * (2 * π / 3) = π / 3 + π by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]; simp only [Nat.reduceEqDiff, ↓reduceIte]; ring

/-- Evaluation of $\mathrm{Cl}_2(\pi / 3)$ in terms of $K$:
$\mathrm{Cl}_2(\pi / 3) = \frac{3\sqrt{3}}{4} K$. -/
theorem multipleClausen_two_pi_div_three :
    Real.multipleClausen [2] (π / 3) = (3 * √3 / 4) * giesekingLValue := by
  rw [multipleClausen_two_pi_div_three_eq_mul_two_pi_div_three,
    multipleClausen_two_two_pi_div_three]; ring

/-- Expression for Gieseking's L-value $K$ in terms of $\mathrm{Cl}_2(\pi / 3)$:
$K = \frac{4\sqrt{3}}{9}\,\mathrm{Cl}_2(\pi / 3)$. -/
theorem giesekingLValue_eq_multipleClausen :
    giesekingLValue = (4 * √3 / 9) * Real.multipleClausen [2] (π / 3) := by
  rw [multipleClausen_two_pi_div_three]; ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

/-- Complex-coerced identity $K = \frac{4\sqrt{3}}{9}\,\mathrm{Cl}_2(\pi / 3)$ using
`clausenTwo`. -/
theorem ofReal_giesekingLValue_eq_clausenTwo :
    (giesekingLValue : ℂ) = (4 * (√3 : ℂ) / 9) * clausenTwo (π / 3 : ℂ) := by
  rw [show (π / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; rfl, clausenTwo_ofReal,
    giesekingLValue_eq_multipleClausen]; push_cast; ring

/-! ### Evaluation of the rational logarithmic integral -/

private lemma intervalIntegrable_log_abs_two_sin (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log |2 * Real.sin θ|) volume a b := by
  have h := (Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 (2 * a) (2 * b))
    |>.comp_mul_left (c := 2) (by simp) (by simp)
  rw [mul_div_cancel_left₀ a two_ne_zero, mul_div_cancel_left₀ b two_ne_zero] at h
  exact h.congr fun θ _ ↦ by simp [mul_div_cancel_left₀ θ two_ne_zero]

private lemma intervalIntegrable_log_sin_zero_pi_div_three :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (Real.sin θ)) volume 0 (π / 3) := by
  have h2 := (intervalIntegrable_log_abs_two_sin 0 (π / 3)).sub
    (intervalIntegrable_const (c := Real.log 2))
  rw [intervalIntegrable_iff] at h2 ⊢
  refine h2.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with θ hθ
  rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 3)] at hθ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  rw [abs_of_pos (mul_pos two_pos hsin), Real.log_mul two_ne_zero hsin.ne']; ring

/-- Log-sine integral on $[0, \pi / 3]$:
$\int_0^{\pi / 3} \log(\sin \theta)\,d\theta
  = -\frac{1}{2}\,\mathrm{Cl}_2(2\pi / 3) - \frac{\pi}{3}\log 2$. -/
theorem integral_log_sin_zero_pi_div_three :
    ∫ θ in (0 : ℝ)..(π / 3), Real.log (Real.sin θ) =
      -(1 / 2 : ℝ) * Real.multipleClausen [2] (2 * π / 3) - (π / 3) * Real.log 2 := by
  have hcongr : ∫ θ in (0 : ℝ)..(π / 3), Real.log (Real.sin θ) =
      ∫ θ in (0 : ℝ)..(π / 3), (Real.log |2 * Real.sin θ| - Real.log 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with θ hθ
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ π / 3)] at hθ
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    rw [abs_of_pos (mul_pos two_pos hsin), Real.log_mul two_ne_zero hsin.ne']; ring
  rw [hcongr, intervalIntegral.integral_sub (intervalIntegrable_log_abs_two_sin 0 (π / 3))
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.log |2 * Real.sin (u / 2)|) (a := (0 : ℝ)) (b := π / 3) two_ne_zero
  simp only [mul_zero, show 2 * (π / 3) = 2 * π / 3 by ring, smul_eq_mul] at hmul
  have hmul' : ∫ x in (0 : ℝ)..(π / 3), Real.log |2 * Real.sin x| =
      2⁻¹ * ∫ x in (0 : ℝ)..(2 * π / 3), Real.log |2 * Real.sin (x / 2)| :=
    (intervalIntegral.integral_congr fun x _ ↦
      congrArg (fun y ↦ Real.log |2 * Real.sin y|) (by ring)).trans hmul
  rw [hmul', multipleClausen_two_eq_neg_integral (2 * π / 3)]; ring

private lemma intervalIntegrable_log_cos_zero_pi_div_three :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (Real.cos θ)) volume 0 (π / 3) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 3)]
  exact ContinuousOn.log Real.continuous_cos.continuousOn fun θ hθ ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'

/-- Log-cosine integral on $[0, \pi / 3]$:
$\int_0^{\pi / 3} \log(\cos \theta)\,d\theta
  = \frac{1}{2}\,\mathrm{Cl}_2(\pi / 3) - \frac{\pi}{3}\log 2$. -/
theorem integral_log_cos_zero_pi_div_three :
    ∫ θ in (0 : ℝ)..(π / 3), Real.log (Real.cos θ) =
      (1 / 2 : ℝ) * Real.multipleClausen [2] (π / 3) - (π / 3) * Real.log 2 := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ Real.log (Real.sin u))
    (π / 2) (a := (0 : ℝ)) (b := π / 3)
  rw [show π / 2 - π / 3 = π / 6 by ring, sub_zero] at hsub
  have hcos_eq : ∫ θ in (0 : ℝ)..(π / 3), Real.log (Real.cos θ) =
      ∫ u in (π / 6)..(π / 2), Real.log (Real.sin u) := by
    rw [← hsub]; exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.sin_pi_div_two_sub]
  rw [hcos_eq]
  have hcongr : ∫ u in (π / 6)..(π / 2), Real.log (Real.sin u) =
      ∫ u in (π / 6)..(π / 2), (Real.log |2 * Real.sin u| - Real.log 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [uIoc_of_le (by linarith [Real.pi_pos] : π / 6 ≤ π / 2)] at hu
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [hu.1, Real.pi_pos]) (by linarith [hu.2, Real.pi_pos])
    rw [abs_of_pos (mul_pos two_pos hsin), Real.log_mul two_ne_zero hsin.ne']; ring
  rw [hcongr, intervalIntegral.integral_sub (intervalIntegrable_log_abs_two_sin (π / 6) (π / 2))
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun v : ℝ ↦ Real.log |2 * Real.sin (v / 2)|) (a := π / 6) (b := π / 2) two_ne_zero
  simp only [show 2 * (π / 6) = π / 3 by ring, show 2 * (π / 2) = π by ring, smul_eq_mul] at hmul
  have hmul' : ∫ x in (π / 6)..(π / 2), Real.log |2 * Real.sin x| =
      2⁻¹ * ∫ x in (π / 3)..π, Real.log |2 * Real.sin (x / 2)| :=
    (intervalIntegral.integral_congr fun x _ ↦
      congrArg (fun y ↦ Real.log |2 * Real.sin y|) (by ring)).trans hmul
  have hi1 : IntervalIntegrable (fun v : ℝ ↦ Real.log |2 * Real.sin (v / 2)|)
      volume 0 (π / 3) := by
    simpa using Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 (π / 3)
  have hi2 : IntervalIntegrable (fun v : ℝ ↦ Real.log |2 * Real.sin (v / 2)|)
      volume (π / 3) π := by
    simpa using Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 (π / 3) π
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hpi0 : ∫ v in (0 : ℝ)..π, Real.log |2 * Real.sin (v / 2)| = 0 := by
    have h := Real.logSine_two_pi; rw [Real.logSine_def] at h
    simpa only [Nat.reduceSub, pow_zero, pow_one, one_mul, neg_eq_zero] using h
  have hpi3 := multipleClausen_two_eq_neg_integral (π / 3)
  rw [hmul', show ∫ x in (π / 3)..π, Real.log |2 * Real.sin (x / 2)| =
      Real.multipleClausen [2] (π / 3) by linarith]; ring

private lemma tan_div_sqrt_three_cov :
    IntegrableOn (fun x : ℝ ↦ Real.log x / (3 * x ^ 2 + 1)) (Ioo 0 1) volume ∧
      ∫ x in (0 : ℝ)..1, Real.log x / (3 * x ^ 2 + 1) =
        -(π * √3 / 18) * Real.log 3 +
          (√3 / 3) * ((∫ θ in (0 : ℝ)..(π / 3), Real.log (Real.sin θ)) -
            ∫ θ in (0 : ℝ)..(π / 3), Real.log (Real.cos θ)) := by
  let ψ : ℝ → ℝ := fun θ ↦ Real.tan θ / √3
  let g : ℝ → ℝ := fun x ↦ Real.log x / (3 * x ^ 2 + 1)
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hψ_deriv : ∀ θ ∈ Ioo (0 : ℝ) (π / 3),
      HasDerivWithinAt ψ (1 / (√3 * Real.cos θ ^ 2)) (Ioo 0 (π / 3)) θ := fun θ hθ ↦ by
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    exact (((Real.hasDerivAt_tan hcos.ne').div_const √3).congr_deriv
      (by field_simp [hs3.ne', hcos.ne'])).hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioo (0 : ℝ) (π / 3)) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦
    Real.strictMonoOn_tan.injOn
      ⟨by linarith [hθ₁.1, Real.pi_pos], by linarith [hθ₁.2, Real.pi_pos]⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2, Real.pi_pos]⟩
      ((div_left_inj₀ hs3.ne').mp heq)
  have hψ_img : ψ '' Ioo (0 : ℝ) (π / 3) = Ioo (0 : ℝ) 1 := by
    ext x; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have ht0 : 0 < Real.tan θ := Real.tan_zero ▸ Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
      have ht1 : Real.tan θ < √3 := Real.tan_pi_div_three ▸ Real.strictMonoOn_tan
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
      exact ⟨div_pos ht0 hs3, (div_lt_one hs3).mpr ht1⟩
    · intro hx
      have hpi3 : Real.arctan √3 = π / 3 := Real.tan_pi_div_three ▸
        Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      refine ⟨Real.arctan (√3 * x), ⟨Real.arctan_pos.mpr (mul_pos hs3 hx.1),
        hpi3 ▸ Real.arctan_strictMono (by nlinarith [hx.2])⟩, ?_⟩
      dsimp only [ψ]; rw [Real.tan_arctan, mul_div_cancel_left₀ x hs3.ne']
  have hpt : EqOn (fun θ : ℝ ↦ |1 / (√3 * Real.cos θ ^ 2)| • g (ψ θ))
      (fun θ : ℝ ↦ (√3 / 3) *
        (Real.log (Real.sin θ) - Real.log (Real.cos θ) - (1 / 2 : ℝ) * Real.log 3))
      (Ioo (0 : ℝ) (π / 3)) := by
    intro θ hθ
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have htan_sq : 3 * (Real.tan θ / √3) ^ 2 + 1 = 1 / Real.cos θ ^ 2 := by
      rw [div_pow, hsq3, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.tan_eq_sin_div_cos,
        div_pow]; field_simp [hcos.ne']; linarith [Real.sin_sq_add_cos_sq θ]
    have hlog : Real.log (Real.tan θ / √3) =
        Real.log (Real.sin θ) - Real.log (Real.cos θ) - (1 / 2 : ℝ) * Real.log 3 := by
      rw [Real.tan_eq_sin_div_cos, Real.log_div (div_pos hsin hcos).ne' hs3.ne',
        Real.log_div hsin.ne' hcos.ne', Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    dsimp only [g, ψ]; rw [smul_eq_mul, abs_of_pos (by positivity), htan_sq, hlog]
    field_simp [hs3.ne', hcos.ne']; ring_nf; rw [hsq3]; ring
  have hpull_int : IntegrableOn
      (fun θ : ℝ ↦ (√3 / 3) *
        (Real.log (Real.sin θ) - Real.log (Real.cos θ) - (1 / 2 : ℝ) * Real.log 3))
      (Ioo (0 : ℝ) (π / 3)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity : (0 : ℝ) ≤ π / 3)]
    exact ((intervalIntegrable_log_sin_zero_pi_div_three.sub
      intervalIntegrable_log_cos_zero_pi_div_three).sub intervalIntegrable_const).const_mul _
  have hg_int : IntegrableOn g (Ioo 0 1) volume := by
    rw [← hψ_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hψ_deriv hψ_inj]
    exact hpull_int.congr_fun hpt.symm measurableSet_Ioo
  refine ⟨hg_int, ?_⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj g
  rw [hψ_img, setIntegral_congr_fun measurableSet_Ioo hpt] at hcov
  have hdiff_int := intervalIntegrable_log_sin_zero_pi_div_three.sub
    intervalIntegrable_log_cos_zero_pi_div_three
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hcov,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 3),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hdiff_int intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_log_sin_zero_pi_div_three
      intervalIntegrable_log_cos_zero_pi_div_three,
    intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Interval integrability of $\frac{\log(1 - t)}{3t^2 - 6t + 4}$ on $[0, 1]$. -/
theorem intervalIntegrable_log_one_sub_div_quadratic :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t) / (3 * t ^ 2 - 6 * t + 4)) volume 0 1 := by
  have hx : IntervalIntegrable (fun x : ℝ ↦ Real.log x / (3 * x ^ 2 + 1)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr tan_div_sqrt_three_cov.1
  have hsub := hx.comp_sub_left 1; rw [sub_zero, sub_self] at hsub
  exact hsub.symm.congr fun t _ ↦ by congr 1; ring

/-- Trigonometric-integral decomposition of $\int_0^1 \frac{\log(1 - t)}{3t^2 - 6t + 4}\,dt$ into
$\int_0^{\pi / 3} \log(\sin\theta)\,d\theta$ and $\int_0^{\pi / 3} \log(\cos\theta)\,d\theta$. -/
theorem integral_log_one_sub_div_quadratic_eq_sub :
    ∫ t in (0 : ℝ)..1, Real.log (1 - t) / (3 * t ^ 2 - 6 * t + 4) =
      -(π * √3 / 18) * Real.log 3 +
        (√3 / 3) * ((∫ θ in (0 : ℝ)..(π / 3), Real.log (Real.sin θ)) -
          ∫ θ in (0 : ℝ)..(π / 3), Real.log (Real.cos θ)) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ Real.log x / (3 * x ^ 2 + 1)) 1 (a := (0 : ℝ)) (b := 1)
  rw [sub_self, sub_zero] at hsub
  have heq : ∫ t in (0 : ℝ)..1, Real.log (1 - t) / (3 * t ^ 2 - 6 * t + 4) =
      ∫ x in (0 : ℝ)..1, Real.log x / (3 * x ^ 2 + 1) := by
    rw [← hsub]; exact intervalIntegral.integral_congr fun t _ ↦ by congr 1; ring
  rw [heq, tan_div_sqrt_three_cov.2]

/-- Closed-form evaluation of the rational logarithmic integral:
$\int_0^1 \frac{\log(1 - t)}{3t^2 - 6t + 4}\,dt
  = -\frac{\pi\sqrt{3}}{18}\log 3 - \frac{5}{8} K$. -/
theorem integral_log_one_sub_div_quadratic :
    ∫ t in (0 : ℝ)..1, Real.log (1 - t) / (3 * t ^ 2 - 6 * t + 4) =
      -(π * √3 / 18) * Real.log 3 - (5 / 8 : ℝ) * giesekingLValue := by
  rw [integral_log_one_sub_div_quadratic_eq_sub, integral_log_sin_zero_pi_div_three,
    integral_log_cos_zero_pi_div_three, multipleClausen_two_two_pi_div_three,
    multipleClausen_two_pi_div_three]
  ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

end Papers.arxiv_2609_22304
