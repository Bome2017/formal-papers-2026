module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola, Oscar Peralta,
   "Least Variability in a Polynomial-Square Class of Rational Kernels", arXiv:2608.29143,
   https://arxiv.org/abs/2608.29143. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.NodalDerivative
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Gauss--Laguerre Quadrature and the Monic Laguerre Jacobi Matrix

This module formalizes the ordered Laguerre zeros, monic Laguerre polynomials, Gauss--Laguerre
quadrature (with exactness on polynomials of degree at most `2 * n - 1`, the derivative-squared
Christoffel weight formula, positivity of weights, and the degree-`2 * n` Gaussian remainder),
the monic Laguerre three-term recurrence, the symmetric tridiagonal Jacobi matrix and its
bidiagonal Cholesky factorization `J_n = B_n * B_nᵀ`, its characteristic polynomial
`det (t I_n - J_n) = π_n(t)`, and the nonasymptotic Rayleigh-quotient eigenvalue bound
`0 < x_{j,n} < 4 * n`, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_29143.laguerreNode`, `Papers.arxiv_2608_29143.monicLaguerre`,
  `Papers.arxiv_2608_29143.monicLaguerre_eq_nodal`,
  `Papers.arxiv_2608_29143.integral_monicLaguerre_sq`: ordered positive zeros and monic
  Laguerre polynomials `π_n(t) = (-1)^n n! L_n(t)` with squared `L²(e^{-t} dt)` norm `(n!)^2`.
* `Papers.arxiv_2608_29143.gaussLaguerreWeight`,
  `Papers.arxiv_2608_29143.gaussLaguerre_exact`,
  `Papers.arxiv_2608_29143.gaussLaguerreWeight_eq`,
  `Papers.arxiv_2608_29143.gaussLaguerreWeight_pos`,
  `Papers.arxiv_2608_29143.derivative_laguerre_at_node_ne_zero`,
  `Papers.arxiv_2608_29143.gaussLaguerre_remainder`: Gauss--Laguerre quadrature formula,
  closed-form weights, positivity, and degree-`2 * n` remainder.
* `Papers.arxiv_2608_29143.monicLaguerre_add_two`,
  `Papers.arxiv_2608_29143.laguerreJacobiMatrix`,
  `Papers.arxiv_2608_29143.laguerreBidiagMatrix`,
  `Papers.arxiv_2608_29143.laguerreJacobiMatrix_eq_bidiag_mul_transpose`,
  `Papers.arxiv_2608_29143.laguerreJacobiMatrix_posDef`,
  `Papers.arxiv_2608_29143.det_scalar_sub_laguerreJacobiMatrix`,
  `Papers.arxiv_2608_29143.charpoly_laguerreJacobiMatrix`,
  `Papers.arxiv_2608_29143.eigenvalues_laguerreJacobiMatrix_mem_roots`,
  `Papers.arxiv_2608_29143.laguerreNode_lt_four_mul`: monic three-term recurrence, symmetric
  tridiagonal Jacobi matrix, bidiagonal factorization, characteristic polynomial, and nonasymptotic
  spectrum bound `0 < x_{j,n} < 4 * n`.

## Source correspondence

* `main-square-class_CME.tex`:
  -  and :
    `laguerreNode`, `monicLaguerre`, `monicLaguerre_eq_nodal`, `integral_monicLaguerre_sq`.
  - : `gaussLaguerreWeight`, `gaussLaguerre_exact`,
    `gaussLaguerreWeight_eq`, `gaussLaguerreWeight_pos`, `gaussLaguerre_remainder`.
  -  and :
    `monicLaguerre_add_two`, `laguerreJacobiMatrix`, `laguerreBidiagMatrix`,
    `laguerreJacobiMatrix_eq_bidiag_mul_transpose`, `laguerreJacobiMatrix_posDef`,
    `det_scalar_sub_laguerreJacobiMatrix`, `charpoly_laguerreJacobiMatrix`,
    `eigenvalues_laguerreJacobiMatrix_mem_roots`.
  - Section 8 eigenvalue bound `0 < x_{j,n} < 4n`: `laguerreNode_pos`, `laguerreNode_lt_four_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory Polynomial
open scoped Nat Matrix

namespace Papers.arxiv_2608_29143

/-! ### Section 1: Ordered Laguerre Zeros and Monic Laguerre Polynomials -/

/-- The `r`-th smallest positive zero `x_{r+1,n}` of the classical Laguerre polynomial
`L_n = Polynomial.genLaguerre ℝ 0 n`, indexed in increasing order by `r : Fin n`. -/
noncomputable def laguerreNode (n : ℕ) (r : Fin n) : ℝ :=
  Polynomial.genLaguerreZero 0 n r

/-- Definitional expansion of `laguerreNode`. -/
@[simp]
theorem laguerreNode_def (n : ℕ) (r : Fin n) :
    laguerreNode n r = Polynomial.genLaguerreZero 0 n r :=
  rfl

/-- Every Laguerre quadrature node `laguerreNode n r` is strictly positive. -/
theorem laguerreNode_pos (n : ℕ) (r : Fin n) : 0 < laguerreNode n r :=
  Polynomial.genLaguerreZero_pos (by norm_num) n r

/-- `laguerreNode n` is strictly increasing on `Fin n`. -/
theorem strictMono_laguerreNode (n : ℕ) : StrictMono (laguerreNode n) :=
  Polynomial.strictMono_genLaguerreZero (by norm_num) n

/-- `laguerreNode n` is injective on `Fin n`. -/
theorem injective_laguerreNode (n : ℕ) : Function.Injective (laguerreNode n) :=
  (strictMono_laguerreNode n).injective

/-- The classical Laguerre polynomial `L_n` vanishes at every `laguerreNode n r`. -/
theorem eval_laguerre_laguerreNode (n : ℕ) (r : Fin n) :
    (Polynomial.genLaguerre ℝ 0 n).eval (laguerreNode n r) = 0 :=
  Polynomial.eval_genLaguerreZero (by norm_num) n r

/-- A real number `x` is a root of `L_n` if and only if `x = laguerreNode n r` for some
`r : Fin n`. -/
theorem mem_roots_laguerre_iff (n : ℕ) {x : ℝ} :
    x ∈ (Polynomial.genLaguerre ℝ 0 n).roots ↔ ∃ r : Fin n, laguerreNode n r = x :=
  Polynomial.mem_roots_genLaguerre_iff_exists_genLaguerreZero (by norm_num) n

/-- The `n`-th monic Laguerre polynomial `π_n(t) = (-1)^n n! L_n(t)`. -/
noncomputable def monicLaguerre (n : ℕ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ n * (n ! : ℝ)) * Polynomial.genLaguerre ℝ 0 n

/-- Definitional expansion of `monicLaguerre`. -/
theorem monicLaguerre_def (n : ℕ) :
    monicLaguerre n = Polynomial.C ((-1 : ℝ) ^ n * (n ! : ℝ)) * Polynomial.genLaguerre ℝ 0 n :=
  rfl

/-- The degree-`0` monic Laguerre polynomial is `1`. -/
@[simp]
theorem monicLaguerre_zero : monicLaguerre 0 = 1 := by
  simp [monicLaguerre_def]

/-- The degree-`1` monic Laguerre polynomial is `X - 1`. -/
theorem monicLaguerre_one : monicLaguerre 1 = Polynomial.X - 1 := by
  rw [monicLaguerre_def, Polynomial.genLaguerre_one]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, zero_add, map_neg, map_one]
  ring

private lemma neg_one_pow_mul_factorial_ne_zero (n : ℕ) :
    (-1 : ℝ) ^ n * (n ! : ℝ) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- The natural degree of `monicLaguerre n` is `n`. -/
@[simp]
theorem natDegree_monicLaguerre (n : ℕ) : (monicLaguerre n).natDegree = n := by
  rw [monicLaguerre_def, Polynomial.natDegree_C_mul (neg_one_pow_mul_factorial_ne_zero n),
    Polynomial.natDegree_genLaguerre]

/-- `monicLaguerre n` is monic for every `n : ℕ`. -/
theorem monicLaguerre_monic (n : ℕ) : (monicLaguerre n).Monic := by
  rw [Polynomial.Monic, monicLaguerre_def, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_genLaguerre]
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    ((-1 : ℝ) ^ n * (n ! : ℝ)) * ((-1 : ℝ) ^ n / (n ! : ℝ))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((n ! : ℝ) / (n ! : ℝ)) := by ring
    _ = 1 := by rw [hsq, div_self hnf, mul_one]

/-- `monicLaguerre n` vanishes at every `laguerreNode n r`. -/
theorem eval_monicLaguerre_node (n : ℕ) (r : Fin n) :
    (monicLaguerre n).eval (laguerreNode n r) = 0 := by
  rw [monicLaguerre_def, Polynomial.eval_mul, eval_laguerre_laguerreNode, mul_zero]

/-- `monicLaguerre n` coincides with the nodal product `∏ r : Fin n, (X - C (laguerreNode n r))`. -/
theorem monicLaguerre_eq_nodal (n : ℕ) :
    monicLaguerre n = Lagrange.nodal Finset.univ (laguerreNode n) := by
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ
    (injective_laguerreNode n).injOn ?_ ?_ ?_ ?_
  · rw [Polynomial.degree_eq_natDegree (monicLaguerre_monic n).ne_zero, natDegree_monicLaguerre,
      Finset.card_fin]
  · rw [Polynomial.degree_eq_natDegree (monicLaguerre_monic n).ne_zero, natDegree_monicLaguerre,
      Lagrange.degree_nodal, Finset.card_fin]
  · rw [(monicLaguerre_monic n).leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
  · intro r _
    rw [eval_monicLaguerre_node, Lagrange.eval_nodal_at_node (Finset.mem_univ r)]

/-- Squared `L²((0, ∞), e^{-t} dt)` norm of `monicLaguerre n`:
`∫ t in Set.Ioi 0, (monicLaguerre n).eval t ^ 2 * Real.exp (-t) = (n ! : ℝ) ^ 2`. -/
theorem integral_monicLaguerre_sq (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), (monicLaguerre n).eval t ^ 2 * Real.exp (-t) = (n ! : ℝ) ^ 2 := by
  have hort := Polynomial.integral_genLaguerre_mul (by norm_num : (-1 : ℝ) < 0) n n
  rw [ite_eq_left rfl, zero_add, Real.Gamma_nat_eq_factorial] at hort
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have heq : (fun t : ℝ ↦ (monicLaguerre n).eval t ^ 2 * Real.exp (-t)) =
      fun t : ℝ ↦ (n ! : ℝ) ^ 2 * ((Polynomial.genLaguerre ℝ 0 n).eval t *
        (Polynomial.genLaguerre ℝ 0 n).eval t * (t ^ (0 : ℝ) * Real.exp (-t))) := by
    ext t
    rw [monicLaguerre_def, Polynomial.eval_mul, Polynomial.eval_C, mul_pow, mul_pow, hsq, one_mul,
      Real.rpow_zero, one_mul]
    ring
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [heq, integral_const_mul, hort]
  field_simp [hnf]

/-! ### Section 2: Gauss--Laguerre Quadrature -/

private lemma integrableOn_poly_mul_exp_neg (p : ℝ[X]) :
    IntegrableOn (fun t : ℝ ↦ p.eval t * Real.exp (-t)) (Set.Ioi 0) := by
  simpa using Polynomial.integrableOn_poly_mul_laguerreWeight (by norm_num : (-1 : ℝ) < 0) p

private lemma integral_poly_mul_genLaguerre_zero_eq_zero {n : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < n) :
    ∫ t in Set.Ioi (0 : ℝ), q.eval t * (Polynomial.genLaguerre ℝ 0 n).eval t * Real.exp (-t) =
      0 := by
  simpa using Polynomial.integral_poly_mul_genLaguerre_eq_zero (by norm_num : (-1 : ℝ) < 0) hq

/-- The `r`-th Gauss--Laguerre quadrature weight `w_{r,n}`, defined as the exponential integral of
the `r`-th Lagrange basis polynomial at the Laguerre nodes. -/
noncomputable def gaussLaguerreWeight (n : ℕ) (r : Fin n) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (Lagrange.basis Finset.univ (laguerreNode n) r).eval t * Real.exp (-t)

/-- Definitional expansion of `gaussLaguerreWeight`. -/
theorem gaussLaguerreWeight_def (n : ℕ) (r : Fin n) :
    gaussLaguerreWeight n r =
      ∫ t in Set.Ioi (0 : ℝ),
        (Lagrange.basis Finset.univ (laguerreNode n) r).eval t * Real.exp (-t) :=
  rfl

/-- **Gauss--Laguerre quadrature exactness**: for `1 ≤ n` and every real polynomial `p` of degree
at most `2 * n - 1`,
`∫ t in Set.Ioi 0, p.eval t * Real.exp (-t) = ∑ r : Fin n, gaussLaguerreWeight n r *
p.eval (laguerreNode n r)`. -/
theorem gaussLaguerre_exact {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * n - 1) :
    ∫ t in Set.Ioi (0 : ℝ), p.eval t * Real.exp (-t) =
      ∑ r : Fin n, gaussLaguerreWeight n r * p.eval (laguerreNode n r) := by
  set L := Polynomial.genLaguerre ℝ 0 n
  have hLne : L ≠ 0 := Polynomial.genLaguerre_ne_zero ℝ 0 n
  set q := p / L
  set rem := p % L
  have hp_eq : p = L * q + rem := (EuclideanDomain.div_add_mod p L).symm
  have hrem_deg : rem.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    refine (Polynomial.degree_mod_lt p hLne).trans_eq ?_
    rw [Polynomial.degree_eq_natDegree hLne, Polynomial.natDegree_genLaguerre]
  have hrem_interp : rem = ∑ r : Fin n, Polynomial.C (p.eval (laguerreNode n r)) *
      Lagrange.basis Finset.univ (laguerreNode n) r := by
    rw [Lagrange.eq_interpolate (injective_laguerreNode n).injOn hrem_deg,
      Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.eval_mod_eq_self_of_root (eval_laguerre_laguerreNode n r)]
  have hq_int :
      ∫ t in Set.Ioi (0 : ℝ), q.eval t * L.eval t * Real.exp (-t) = 0 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hLq_deg : L.degree ≤ p.degree :=
        not_lt.mp (mt (Polynomial.div_eq_zero_iff hLne).mpr hq0)
      have hdeg_add := Polynomial.degree_add_div hLne hLq_deg
      have hL_deg : L.degree = (n : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hLne, Polynomial.natDegree_genLaguerre]
      have hq_deg : q.degree = (q.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hq0
      have hp_ne : p ≠ 0 := fun hp0 ↦ by simp [hp0, q] at hq0
      have hp_deg : p.degree = (p.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hp_ne
      rw [hL_deg, hq_deg, hp_deg, ← Nat.cast_add, Nat.cast_inj] at hdeg_add
      have hq_lt : q.natDegree < n := by omega
      exact integral_poly_mul_genLaguerre_zero_eq_zero hq_lt
  have hrem_int : ∫ t in Set.Ioi (0 : ℝ), rem.eval t * Real.exp (-t) =
      ∑ r : Fin n, gaussLaguerreWeight n r * p.eval (laguerreNode n r) := by
    have hfun : (fun t : ℝ ↦ rem.eval t * Real.exp (-t)) =
        fun t : ℝ ↦ ∑ r : Fin n, p.eval (laguerreNode n r) *
          ((Lagrange.basis Finset.univ (laguerreNode n) r).eval t * Real.exp (-t)) := by
      ext t
      conv_lhs => rw [hrem_interp]
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
    have hint_r : ∀ r ∈ (Finset.univ : Finset (Fin n)), IntegrableOn (fun t : ℝ ↦
        p.eval (laguerreNode n r) *
          ((Lagrange.basis Finset.univ (laguerreNode n) r).eval t * Real.exp (-t))) (Set.Ioi 0) :=
      fun r _ ↦ (integrableOn_poly_mul_exp_neg _).const_mul _
    rw [hfun, integral_finsetSum _ hint_r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, gaussLaguerreWeight_def, mul_comm]
  have hsplit : (fun t : ℝ ↦ p.eval t * Real.exp (-t)) =
      fun t : ℝ ↦ (q.eval t * L.eval t * Real.exp (-t)) + (rem.eval t * Real.exp (-t)) := by
    ext t
    conv_lhs => rw [hp_eq]
    rw [Polynomial.eval_add, Polynomial.eval_mul]
    ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ q.eval t * L.eval t * Real.exp (-t)) (Set.Ioi 0) :=
    (integrableOn_poly_mul_exp_neg (q * L)).congr_fun
      (fun t _ ↦ by simp [Polynomial.eval_mul]) measurableSet_Ioi
  have hint2 : IntegrableOn (fun t : ℝ ↦ rem.eval t * Real.exp (-t)) (Set.Ioi 0) :=
    integrableOn_poly_mul_exp_neg rem
  rw [hsplit, integral_add hint1 hint2, hq_int, zero_add, hrem_int]

private lemma eval_derivative_nodal_laguerreNode (n : ℕ) (r : Fin n) :
    (Lagrange.nodal Finset.univ (laguerreNode n)).derivative.eval (laguerreNode n r) =
      ((-1 : ℝ) ^ n * (n ! : ℝ)) *
        (Polynomial.genLaguerre ℝ 0 n).derivative.eval (laguerreNode n r) := by
  rw [← monicLaguerre_eq_nodal, monicLaguerre_def, Polynomial.derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C]

/-- The derivative of `L_n` does not vanish at any Laguerre node `laguerreNode n r`. -/
theorem derivative_laguerre_at_node_ne_zero {n : ℕ} (r : Fin n) :
    (Polynomial.genLaguerre ℝ 0 n).derivative.eval (laguerreNode n r) ≠ 0 := by
  have hne : (Lagrange.nodal Finset.univ (laguerreNode n)).derivative.eval (laguerreNode n r) ≠ 0 :=
    Lagrange.eval_derivative_nodal_ne_zero (injective_laguerreNode n).injOn (Finset.mem_univ r)
  rw [eval_derivative_nodal_laguerreNode] at hne
  exact right_ne_zero_of_mul hne

/-- Closed-form derivative representation of the Gauss--Laguerre weights: for `1 ≤ n` and
`r : Fin n`, `w_{r,n} = 1 / (x_{r,n} * L_n'(x_{r,n}) ^ 2)`. -/
theorem gaussLaguerreWeight_eq {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    gaussLaguerreWeight n r =
      1 / (laguerreNode n r *
        ((Polynomial.genLaguerre ℝ 0 n).derivative.eval (laguerreNode n r)) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set x := laguerreNode (m + 1) r
  set Lcurr := Polynomial.genLaguerre ℝ 0 (m + 1)
  set Lprev := Polynomial.genLaguerre ℝ 0 m
  set hr := Lagrange.basis Finset.univ (laguerreNode (m + 1)) r
  have hinj : Set.InjOn (laguerreNode (m + 1)) (Finset.univ : Finset (Fin (m + 1))) :=
    (injective_laguerreNode (m + 1)).injOn
  have hmem : r ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ r
  have hder_ne : Lcurr.derivative.eval x ≠ 0 := derivative_laguerre_at_node_ne_zero r
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  set α : ℝ := -1 / (((m : ℝ) + 1) * Lcurr.derivative.eval x)
  have hα_ne : α ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero hm1_ne hder_ne)
  have hhr_deg : hr.degree = (m : WithBot ℕ) := by
    rw [Lagrange.degree_basis hinj hmem, Finset.card_fin, Nat.add_sub_cancel]
  have hLprev_ne : Lprev ≠ 0 := Polynomial.genLaguerre_ne_zero ℝ 0 m
  have hαL_deg : (Polynomial.C α * Lprev).degree = (m : WithBot ℕ) := by
    rw [Polynomial.degree_C_mul hα_ne, Polynomial.degree_eq_natDegree hLprev_ne,
      Polynomial.natDegree_genLaguerre]
  have hhr_lc : hr.leadingCoeff = (Polynomial.C α * Lprev).leadingCoeff := by
    rw [Lagrange.leadingCoeff_basis hinj hmem,
      ← Lagrange.eval_derivative_nodal_eq_prod hmem, eval_derivative_nodal_laguerreNode,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_genLaguerre]
    have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp only [α]
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h2 : ((m : ℝ) + 1) / ((m : ℝ) + 1) = 1 := div_self hm1_ne
    have h3 : (m ! : ℝ) / (m ! : ℝ) = 1 := div_self hfac_ne
    have h4 : Lcurr.derivative.eval x / Lcurr.derivative.eval x = 1 := div_self hder_ne
    calc
      ((-1 : ℝ) ^ m * -1 * (((m : ℝ) + 1) * (m ! : ℝ)) * Lcurr.derivative.eval x) *
          (-1 / (((m : ℝ) + 1) * Lcurr.derivative.eval x) * ((-1 : ℝ) ^ m / (m ! : ℝ)))
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (((m : ℝ) + 1) / ((m : ℝ) + 1)) *
              ((m ! : ℝ) / (m ! : ℝ)) * (Lcurr.derivative.eval x / Lcurr.derivative.eval x) := by
            rw [div_eq_mul_inv, mul_inv]
            ring
      _ = 1 := by rw [h1, h2, h3, h4, mul_one, mul_one, mul_one]
  have hdiff_deg : (hr - Polynomial.C α * Lprev).degree < (m : WithBot ℕ) := by
    rw [← hhr_deg]
    exact Polynomial.degree_sub_lt_left (hhr_deg.trans hαL_deg.symm)
      (Lagrange.basis_ne_zero hinj hmem) hhr_lc
  have hdiff_int : ∫ t in Set.Ioi (0 : ℝ),
      (hr - Polynomial.C α * Lprev).eval t * Lprev.eval t * Real.exp (-t) = 0 := by
    by_cases h0 : hr - Polynomial.C α * Lprev = 0
    · simp [h0]
    · have hnat : (hr - Polynomial.C α * Lprev).natDegree < m := by
        rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hdiff_deg
        exact hdiff_deg
      exact integral_poly_mul_genLaguerre_zero_eq_zero hnat
  have hLprev_int : ∫ t in Set.Ioi (0 : ℝ),
      (Polynomial.C α * Lprev).eval t * Lprev.eval t * Real.exp (-t) = α := by
    have hort := Polynomial.integral_genLaguerre_mul (by norm_num : (-1 : ℝ) < 0) m m
    rw [ite_eq_left rfl, zero_add, Real.Gamma_nat_eq_factorial,
      div_self (Nat.cast_ne_zero.mpr m.factorial_ne_zero)] at hort
    have heq : (fun t : ℝ ↦ (Polynomial.C α * Lprev).eval t * Lprev.eval t * Real.exp (-t)) =
        fun t : ℝ ↦ α * (Lprev.eval t * Lprev.eval t * (t ^ (0 : ℝ) * Real.exp (-t))) := by
      ext t
      rw [Polynomial.eval_mul, Polynomial.eval_C, Real.rpow_zero, one_mul]
      ring
    rw [heq, integral_const_mul, hort, mul_one]
  have hint_lhs : ∫ t in Set.Ioi (0 : ℝ), (hr * Lprev).eval t * Real.exp (-t) = α := by
    have hsplit : (fun t : ℝ ↦ (hr * Lprev).eval t * Real.exp (-t)) =
        fun t : ℝ ↦ ((hr - Polynomial.C α * Lprev).eval t * Lprev.eval t * Real.exp (-t)) +
          ((Polynomial.C α * Lprev).eval t * Lprev.eval t * Real.exp (-t)) := by
      ext t
      rw [Polynomial.eval_mul, Polynomial.eval_sub]
      ring
    have hi1 : IntegrableOn (fun t : ℝ ↦
        (hr - Polynomial.C α * Lprev).eval t * Lprev.eval t * Real.exp (-t)) (Set.Ioi 0) :=
      (integrableOn_poly_mul_exp_neg ((hr - Polynomial.C α * Lprev) * Lprev)).congr_fun
        (fun t _ ↦ by simp [Polynomial.eval_mul]) measurableSet_Ioi
    have hi2 : IntegrableOn (fun t : ℝ ↦
        (Polynomial.C α * Lprev).eval t * Lprev.eval t * Real.exp (-t)) (Set.Ioi 0) :=
      (integrableOn_poly_mul_exp_neg (Polynomial.C α * Lprev * Lprev)).congr_fun
        (fun t _ ↦ by simp [Polynomial.eval_mul]) measurableSet_Ioi
    rw [hsplit, integral_add hi1 hi2, hdiff_int, zero_add, hLprev_int]
  have hdeg_prod : (hr * Lprev).natDegree ≤ 2 * (m + 1) - 1 := by
    have hhr_nat : hr.natDegree = m := by
      rw [Lagrange.natDegree_basis hinj hmem, Finset.card_fin, Nat.add_sub_cancel]
    calc
      (hr * Lprev).natDegree ≤ hr.natDegree + Lprev.natDegree := Polynomial.natDegree_mul_le
      _ = m + m := by rw [hhr_nat, Polynomial.natDegree_genLaguerre]
      _ ≤ 2 * (m + 1) - 1 := by omega
  have hquad := gaussLaguerre_exact (Nat.succ_pos m) hdeg_prod
  have hsum_collapse : ∑ j : Fin (m + 1),
      gaussLaguerreWeight (m + 1) j * (hr * Lprev).eval (laguerreNode (m + 1) j) =
      gaussLaguerreWeight (m + 1) r * Lprev.eval x := by
    rw [Finset.sum_eq_single r]
    · rw [Polynomial.eval_mul, Lagrange.eval_basis_self hinj hmem, one_mul]
    · intro j _ hjr
      rw [Polynomial.eval_mul, Lagrange.eval_basis_of_ne hjr.symm (Finset.mem_univ j),
        zero_mul, mul_zero]
    · intro hnot; exact absurd hmem hnot
  have hprod_eq : gaussLaguerreWeight (m + 1) r * Lprev.eval x = α := by
    rw [← hsum_collapse, ← hquad, hint_lhs]
  have hlad := congrArg (Polynomial.eval x) (Polynomial.X_mul_derivative_genLaguerre_succ ℝ 0 m)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C,
    add_zero] at hlad
  have hx_root : (Polynomial.genLaguerre ℝ 0 (m + 1)).eval x = 0 :=
    eval_laguerre_laguerreNode (m + 1) r
  rw [hx_root, mul_zero, zero_sub] at hlad
  have hx_pos : 0 < x := laguerreNode_pos (m + 1) r
  have hLprev_ne0 : Lprev.eval x ≠ 0 := by
    intro h0
    change x * Lcurr.derivative.eval x = -(((m : ℝ) + 1) * Lprev.eval x) at hlad
    rw [h0, mul_zero, neg_zero] at hlad
    exact mul_ne_zero hx_pos.ne' hder_ne hlad
  have hLprev_eq : Lprev.eval x = -(x * Lcurr.derivative.eval x) / ((m : ℝ) + 1) := by
    change x * Lcurr.derivative.eval x = -(((m : ℝ) + 1) * Lprev.eval x) at hlad
    refine (div_eq_of_eq_mul hm1_ne ?_).symm
    linear_combination -hlad
  rw [hLprev_eq] at hprod_eq
  dsimp only [α] at hprod_eq
  refine eq_div_of_mul_eq (mul_ne_zero hx_pos.ne' (pow_ne_zero 2 hder_ne)) ?_
  have hmul := congrArg (· * (-(((m : ℝ) + 1) * Lcurr.derivative.eval x))) hprod_eq
  have hm1_div : ((m : ℝ) + 1) / ((m : ℝ) + 1) = 1 := div_self hm1_ne
  have hden_div : (((m : ℝ) + 1) * Lcurr.derivative.eval x) /
      (((m : ℝ) + 1) * Lcurr.derivative.eval x) = 1 :=
    div_self (mul_ne_zero hm1_ne hder_ne)
  calc
    gaussLaguerreWeight (m + 1) r * (x * Lcurr.derivative.eval x ^ 2)
        = (gaussLaguerreWeight (m + 1) r * (x * Lcurr.derivative.eval x ^ 2)) *
            (((m : ℝ) + 1) / ((m : ℝ) + 1)) := by rw [hm1_div, mul_one]
    _ = (gaussLaguerreWeight (m + 1) r * (-(x * Lcurr.derivative.eval x) / ((m : ℝ) + 1))) *
            (-(((m : ℝ) + 1) * Lcurr.derivative.eval x)) := by ring
    _ = (-1 / (((m : ℝ) + 1) * Lcurr.derivative.eval x)) *
            (-(((m : ℝ) + 1) * Lcurr.derivative.eval x)) := hmul
    _ = (((m : ℝ) + 1) * Lcurr.derivative.eval x) /
          (((m : ℝ) + 1) * Lcurr.derivative.eval x) := by ring
    _ = 1 := hden_div

/-- Every Gauss--Laguerre quadrature weight is strictly positive for `1 ≤ n`. -/
theorem gaussLaguerreWeight_pos {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    0 < gaussLaguerreWeight n r := by
  rw [gaussLaguerreWeight_eq hn r]
  exact div_pos one_pos
    (mul_pos (laguerreNode_pos n r) (sq_pos_of_ne_zero (derivative_laguerre_at_node_ne_zero r)))

/-- **Gauss--Laguerre quadrature degree-`2 * n` remainder**: for `1 ≤ n` and every real polynomial
`p` of degree at most `2 * n`,
`∫ t in Set.Ioi 0, p.eval t * Real.exp (-t) =
(∑ r : Fin n, gaussLaguerreWeight n r * p.eval (laguerreNode n r)) +
(n ! : ℝ) ^ 2 * p.coeff (2 * n)`. -/
theorem gaussLaguerre_remainder {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * n) :
    ∫ t in Set.Ioi (0 : ℝ), p.eval t * Real.exp (-t) =
      (∑ r : Fin n, gaussLaguerreWeight n r * p.eval (laguerreNode n r)) +
        (n ! : ℝ) ^ 2 * p.coeff (2 * n) := by
  set c := p.coeff (2 * n)
  set piSq := monicLaguerre n ^ 2
  set q := p - Polynomial.C c * piSq
  have hpiSq_monic : piSq.Monic := (monicLaguerre_monic n).pow 2
  have hpiSq_deg : piSq.natDegree = 2 * n := by
    rw [(monicLaguerre_monic n).natDegree_pow, natDegree_monicLaguerre]
  have hpiSq_coeff : piSq.coeff (2 * n) = 1 := by
    rw [← hpiSq_deg]
    exact hpiSq_monic.leadingCoeff
  have hq_le : q.natDegree ≤ 2 * n :=
    (Polynomial.natDegree_sub_le_of_le hp
      ((Polynomial.natDegree_C_mul_le c piSq).trans hpiSq_deg.le)).trans_eq (max_self _)
  have hq_coeff : q.coeff (2 * n) = 0 := by
    simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hpiSq_coeff, mul_one, sub_self, c]
  have hq_ne_2n : q.natDegree ≠ 2 * n := by
    intro hdeg
    have hlc : q.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, hdeg, hq_coeff]
    have hq0 : q = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
    rw [hq0, Polynomial.natDegree_zero] at hdeg
    omega
  have hq_deg : q.natDegree ≤ 2 * n - 1 := by omega
  have hquad := gaussLaguerre_exact hn hq_deg
  have hsum_eq : ∑ r : Fin n, gaussLaguerreWeight n r * q.eval (laguerreNode n r) =
      ∑ r : Fin n, gaussLaguerreWeight n r * p.eval (laguerreNode n r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [q, piSq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, eval_monicLaguerre_node, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero]
  have hsplit : (fun t : ℝ ↦ p.eval t * Real.exp (-t)) =
      fun t : ℝ ↦ (q.eval t * Real.exp (-t)) +
        c * ((monicLaguerre n).eval t ^ 2 * Real.exp (-t)) := by
    ext t
    simp only [q, piSq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow]
    ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ q.eval t * Real.exp (-t)) (Set.Ioi 0) :=
    integrableOn_poly_mul_exp_neg q
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ c * ((monicLaguerre n).eval t ^ 2 * Real.exp (-t))) (Set.Ioi 0) :=
    ((integrableOn_poly_mul_exp_neg piSq).congr_fun
      (fun t _ ↦ by simp [piSq, Polynomial.eval_pow]) measurableSet_Ioi).const_mul c
  rw [hsplit, integral_add hint1 hint2, hquad, hsum_eq, integral_const_mul,
    integral_monicLaguerre_sq n, mul_comm c]

/-! ### Section 3: Monic Three-Term Recurrence and Laguerre Jacobi Matrix -/

/-- Monic Laguerre three-term recurrence:
`π_{n+2}(X) = (X - C (2 * n + 3)) * π_{n+1}(X) - C ((n + 1) ^ 2) * π_n(X)`. -/
theorem monicLaguerre_add_two (n : ℕ) :
    monicLaguerre (n + 2) =
      (Polynomial.X - Polynomial.C (2 * (n : ℝ) + 3)) * monicLaguerre (n + 1) -
        Polynomial.C (((n : ℝ) + 1) ^ 2) * monicLaguerre n := by
  have hrec := congrArg (Polynomial.C ((-1 : ℝ) ^ (n + 2) * ((n + 1)! : ℝ)) * ·)
    (Polynomial.genLaguerre_mul_add_two ℝ 0 n)
  simp only [add_zero] at hrec
  have h1 : Polynomial.C ((-1 : ℝ) ^ (n + 2) * ((n + 1)! : ℝ)) * Polynomial.C ((n : ℝ) + 2) =
      Polynomial.C ((-1 : ℝ) ^ (n + 2) * ((n + 2)! : ℝ)) := by
    rw [← Polynomial.C_mul, Nat.factorial_succ (n + 1)]
    congr 1
    push_cast
    ring
  have h2 : Polynomial.C ((-1 : ℝ) ^ (n + 2) * ((n + 1)! : ℝ)) *
      (Polynomial.C (2 * (n : ℝ) + 3) - Polynomial.X) =
      (Polynomial.X - Polynomial.C (2 * (n : ℝ) + 3)) *
        Polynomial.C ((-1 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ)) := by
    rw [pow_succ]
    simp only [map_neg, map_mul, map_pow, map_one]
    ring
  have h3 : Polynomial.C ((-1 : ℝ) ^ (n + 2) * ((n + 1)! : ℝ)) * Polynomial.C ((n : ℝ) + 1) =
      Polynomial.C (((n : ℝ) + 1) ^ 2) * Polynomial.C ((-1 : ℝ) ^ n * (n ! : ℝ)) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, pow_succ, pow_succ, Nat.factorial_succ]
    congr 1
    push_cast
    ring
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, h1, h2, h3, mul_assoc, mul_assoc] at hrec
  simpa only [monicLaguerre_def] using hrec

/-- Symmetric tridiagonal `n × n` Jacobi matrix `J_n` associated with the monic Laguerre
polynomials: diagonal entries `2 * i + 1` and sub/super-diagonal entries `i + 1` (0-indexed). -/
def laguerreJacobiMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i = j then 2 * (i : ℝ) + 1
    else if (i : ℕ) + 1 = j then (i : ℝ) + 1
    else if (j : ℕ) + 1 = i then (j : ℝ) + 1
    else 0

/-- Definitional expansion of `laguerreJacobiMatrix`. -/
theorem laguerreJacobiMatrix_def (n : ℕ) :
    laguerreJacobiMatrix n = Matrix.of fun i j : Fin n ↦
      if i = j then 2 * (i : ℝ) + 1
      else if (i : ℕ) + 1 = j then (i : ℝ) + 1
      else if (j : ℕ) + 1 = i then (j : ℝ) + 1
      else 0 :=
  rfl

/-- Entrywise evaluation of `laguerreJacobiMatrix`. -/
@[simp]
theorem laguerreJacobiMatrix_apply (n : ℕ) (i j : Fin n) :
    laguerreJacobiMatrix n i j =
      if i = j then 2 * (i : ℝ) + 1
      else if (i : ℕ) + 1 = j then (i : ℝ) + 1
      else if (j : ℕ) + 1 = i then (j : ℝ) + 1
      else 0 :=
  rfl

/-- `laguerreJacobiMatrix n` is real symmetric (Hermitian). -/
theorem laguerreJacobiMatrix_isHermitian (n : ℕ) :
    (laguerreJacobiMatrix n).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, laguerreJacobiMatrix_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · have hne : i ≠ j := fun h ↦ hlt.ne (congrArg Fin.val h)
    have h2 : (j : ℕ) + 1 ≠ i := by omega
    simp only [ite_eq_right hne, ite_eq_right hne.symm, ite_eq_right h2]
  · have hij : i = j := Fin.ext heq
    subst hij
    simp
  · have hne : i ≠ j := fun h ↦ hgt.ne' (congrArg Fin.val h)
    have h1 : (i : ℕ) + 1 ≠ j := by omega
    simp only [ite_eq_right hne, ite_eq_right hne.symm, ite_eq_right h1]

/-- Lower bidiagonal `n × n` Cholesky factor `B_n` of `laguerreJacobiMatrix n`, with diagonal
entries `√(i + 1)` and subdiagonal entries `√(j + 1)` for `j + 1 = i`. -/
noncomputable def laguerreBidiagMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i = j then Real.sqrt ((i : ℝ) + 1)
    else if (j : ℕ) + 1 = i then Real.sqrt ((j : ℝ) + 1)
    else 0

/-- Definitional expansion of `laguerreBidiagMatrix`. -/
theorem laguerreBidiagMatrix_def (n : ℕ) :
    laguerreBidiagMatrix n = Matrix.of fun i j : Fin n ↦
      if i = j then Real.sqrt ((i : ℝ) + 1)
      else if (j : ℕ) + 1 = i then Real.sqrt ((j : ℝ) + 1)
      else 0 :=
  rfl

/-- Entrywise evaluation of `laguerreBidiagMatrix`. -/
@[simp]
theorem laguerreBidiagMatrix_apply (n : ℕ) (i j : Fin n) :
    laguerreBidiagMatrix n i j =
      if i = j then Real.sqrt ((i : ℝ) + 1)
      else if (j : ℕ) + 1 = i then Real.sqrt ((j : ℝ) + 1)
      else 0 :=
  rfl

private lemma laguerreBidiagMatrix_eq_zero_of_ne {n : ℕ} {i j : Fin n}
    (h1 : i ≠ j) (h2 : (j : ℕ) + 1 ≠ i) :
    laguerreBidiagMatrix n i j = 0 := by
  simp [h1, h2]

/-- Cholesky factorization `J_n = B_n * B_nᵀ` of the Laguerre Jacobi matrix. -/
theorem laguerreJacobiMatrix_eq_bidiag_mul_transpose (n : ℕ) :
    laguerreJacobiMatrix n = laguerreBidiagMatrix n * (laguerreBidiagMatrix n)ᵀ := by
  ext i k
  have hi := i.is_lt
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  have hsum : ∑ j : Fin n, laguerreBidiagMatrix n i j * laguerreBidiagMatrix n k j =
      if hi0 : (i : ℕ) = 0 then
        laguerreBidiagMatrix n i i * laguerreBidiagMatrix n k i
      else
        laguerreBidiagMatrix n i i * laguerreBidiagMatrix n k i +
          laguerreBidiagMatrix n i ⟨(i : ℕ) - 1, by omega⟩ *
            laguerreBidiagMatrix n k ⟨(i : ℕ) - 1, by omega⟩ := by
    split_ifs with hi0
    · refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
      have hji' : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
      have hne : (j : ℕ) + 1 ≠ i := by omega
      rw [laguerreBidiagMatrix_eq_zero_of_ne hji.symm hne, zero_mul]
    · set i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hii' : i ≠ i' := by simp [i', Fin.ext_iff]; omega
      refine Finset.sum_eq_add i i' hii' (fun j _ hj ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ i) h) (fun h ↦ absurd (Finset.mem_univ i') h)
      have hne : (j : ℕ) + 1 ≠ i := fun heq ↦ hj.2 (Fin.ext (by simp [i']; omega))
      rw [laguerreBidiagMatrix_eq_zero_of_ne hj.1.symm hne, zero_mul]
  rw [hsum]
  by_cases hik : i = k
  · subst hik
    rw [laguerreJacobiMatrix_apply, ite_eq_left rfl]
    split_ifs with hi0
    · simp only [laguerreBidiagMatrix_apply, ↓reduceIte]
      rw [Real.mul_self_sqrt (by positivity), hi0]
      norm_num
    · set i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hii' : i ≠ i' := by simp [i', Fin.ext_iff]; omega
      have hsucc : (i' : ℕ) + 1 = i := by simp only [i']; omega
      simp only [laguerreBidiagMatrix_apply, ↓reduceIte, ite_eq_right hii', ite_eq_left hsucc]
      rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
      have hcast : (i' : ℝ) + 1 = (i : ℝ) := by exact_mod_cast hsucc
      rw [hcast]
      ring
  · rw [laguerreJacobiMatrix_apply, ite_eq_right hik]
    by_cases h1 : (i : ℕ) + 1 = k
    · rw [ite_eq_left h1]
      split_ifs with hi0
      · simp only [laguerreBidiagMatrix_apply, ↓reduceIte, ite_eq_right (Ne.symm hik),
          ite_eq_left h1]
        rw [Real.mul_self_sqrt]
        positivity
      · set i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
        have hki' : k ≠ i' := by simp [i', Fin.ext_iff]; omega
        have hsucc' : (i' : ℕ) + 1 ≠ k := by simp only [i']; omega
        rw [laguerreBidiagMatrix_eq_zero_of_ne hki' hsucc', mul_zero, add_zero]
        simp only [laguerreBidiagMatrix_apply, ↓reduceIte, ite_eq_right (Ne.symm hik),
          ite_eq_left h1]
        rw [Real.mul_self_sqrt]
        positivity
    · rw [ite_eq_right h1]
      by_cases h2 : (k : ℕ) + 1 = i
      · rw [ite_eq_left h2]
        have hi0 : (i : ℕ) ≠ 0 := by omega
        rw [dite_eq_right hi0]
        set i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
        have hki' : k = i' := Fin.ext (by simp only [i']; omega)
        rw [laguerreBidiagMatrix_eq_zero_of_ne (Ne.symm hik) h1, mul_zero, zero_add, ← hki']
        simp only [laguerreBidiagMatrix_apply, ite_eq_right hik, ite_eq_left h2, ↓reduceIte]
        rw [Real.mul_self_sqrt]
        positivity
      · rw [ite_eq_right h2]
        split_ifs with hi0
        · rw [laguerreBidiagMatrix_eq_zero_of_ne (Ne.symm hik) h1, mul_zero]
        · set i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
          have hki' : k ≠ i' := fun heq ↦ h2 (by rw [heq]; simp only [i']; omega)
          have hsucc' : (i' : ℕ) + 1 ≠ k := by simp only [i']; omega
          rw [laguerreBidiagMatrix_eq_zero_of_ne (Ne.symm hik) h1,
            laguerreBidiagMatrix_eq_zero_of_ne hki' hsucc', mul_zero, mul_zero, add_zero]

private lemma vecMul_laguerreBidiagMatrix_injective (n : ℕ) :
    Function.Injective (laguerreBidiagMatrix n).vecMul := by
  have hker : ∀ v : Fin n → ℝ, (laguerreBidiagMatrix n).vecMul v = 0 → v = 0 := by
    intro v hv
    have hdown : ∀ d : ℕ, ∀ j : Fin n, n - (j : ℕ) ≤ d → v j = 0 := by
      intro d
      induction d with
      | zero =>
        intro j hj
        omega
      | succ d ih =>
        intro j hj
        have hvj : ((laguerreBidiagMatrix n).vecMul v) j = 0 := congrFun hv j
        rw [Matrix.vecMul, dotProduct] at hvj
        have hsingle : ∑ i : Fin n, v i * laguerreBidiagMatrix n i j =
            v j * laguerreBidiagMatrix n j j := by
          refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
          by_cases hsucc : (j : ℕ) + 1 = i
          · rw [ih i (by omega), zero_mul]
          · rw [laguerreBidiagMatrix_eq_zero_of_ne hij hsucc, mul_zero]
        rw [hsingle, laguerreBidiagMatrix_apply, ite_eq_left rfl] at hvj
        exact (mul_eq_zero.mp hvj).resolve_right (Real.sqrt_pos.mpr (by positivity)).ne'
    ext j
    exact hdown n j (Nat.sub_le n j)
  intro u v huv
  rw [← sub_eq_zero]
  refine hker (u - v) ?_
  dsimp only at huv
  rw [Matrix.sub_vecMul, huv, sub_self]

/-- `laguerreJacobiMatrix n` is positive definite for every `n : ℕ`. -/
theorem laguerreJacobiMatrix_posDef (n : ℕ) :
    (laguerreJacobiMatrix n).PosDef := by
  rw [laguerreJacobiMatrix_eq_bidiag_mul_transpose]
  have hct : (laguerreBidiagMatrix n)ᵀ = (laguerreBidiagMatrix n)ᴴ :=
    (Matrix.conjTranspose_eq_transpose_of_trivial (laguerreBidiagMatrix n)).symm
  rw [hct]
  exact Matrix.PosDef.mul_conjTranspose_self (laguerreBidiagMatrix n)
    (vecMul_laguerreBidiagMatrix_injective n)

/-- `laguerreJacobiMatrix n` is positive semidefinite for every `n : ℕ`. -/
theorem laguerreJacobiMatrix_posSemidef (n : ℕ) :
    (laguerreJacobiMatrix n).PosSemidef :=
  (laguerreJacobiMatrix_posDef n).posSemidef

private lemma submatrix_scalar_sub_laguerreJacobiMatrix_last (n : ℕ) (t : ℝ) :
    (Matrix.scalar (Fin (n + 1)) t - laguerreJacobiMatrix (n + 1)).submatrix
      (Fin.last n).succAbove (Fin.last n).succAbove =
      Matrix.scalar (Fin n) t - laguerreJacobiMatrix n := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.submatrix_apply, Matrix.scalar_apply]
  · have hcast : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
    simp [Matrix.submatrix_apply, Matrix.scalar_apply, hij, hcast]

private lemma submatrix_scalar_sub_laguerreJacobiMatrix_step (n : ℕ) (t : ℝ) :
    ((Matrix.scalar (Fin (n + 2)) t - laguerreJacobiMatrix (n + 2)).submatrix
      (Fin.last (n + 1)).succAbove ((Fin.last n).castSucc).succAbove).submatrix
      (Fin.last n).succAbove (Fin.last n).succAbove =
      Matrix.scalar (Fin n) t - laguerreJacobiMatrix n := by
  ext i j
  have hi_eq : (Fin.last (n + 1)).succAbove ((Fin.last n).succAbove i) = i.castSucc.castSucc := by
    rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply]
  have hj_eq : ((Fin.last n).castSucc).succAbove ((Fin.last n).succAbove j) =
      j.castSucc.castSucc := by
    rw [Fin.succAbove_last_apply,
      Fin.succAbove_castSucc_of_lt (Fin.last n) j.castSucc (Fin.castSucc_lt_last j)]
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hi_eq, hj_eq]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      laguerreJacobiMatrix_apply, ↓reduceIte, Fin.val_castSucc]
  · have hcast : i.castSucc.castSucc ≠ j.castSucc.castSucc :=
      fun h ↦ hij (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ hcast, laguerreJacobiMatrix_apply, ite_eq_right hij,
      ite_eq_right hcast, Fin.val_castSucc]

/-- Determinant identity for `t I_n - J_n`:
`det (Matrix.scalar (Fin n) t - laguerreJacobiMatrix n) = (monicLaguerre n).eval t`. -/
theorem det_scalar_sub_laguerreJacobiMatrix (n : ℕ) (t : ℝ) :
    (Matrix.scalar (Fin n) t - laguerreJacobiMatrix n).det = (monicLaguerre n).eval t := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [Matrix.det_fin_one, monicLaguerre_one]
    simp
  | more n ih0 ih1 =>
    set M := Matrix.scalar (Fin (n + 2)) t - laguerreJacobiMatrix (n + 2)
    set iLast : Fin (n + 2) := Fin.last (n + 1)
    set iPrev : Fin (n + 2) := (Fin.last n).castSucc
    have hne_last_prev : iLast ≠ iPrev := by simp [iLast, iPrev, Fin.ext_iff]
    rw [Matrix.det_succ_row M iLast]
    have hrow_sum : ∑ j : Fin (n + 2),
        (-1 : ℝ) ^ ((iLast : ℕ) + (j : ℕ)) * M iLast j *
          (M.submatrix iLast.succAbove j.succAbove).det =
        (-1 : ℝ) ^ ((iLast : ℕ) + (iLast : ℕ)) * M iLast iLast *
          (M.submatrix iLast.succAbove iLast.succAbove).det +
        (-1 : ℝ) ^ ((iLast : ℕ) + (iPrev : ℕ)) * M iLast iPrev *
          (M.submatrix iLast.succAbove iPrev.succAbove).det := by
      refine Finset.sum_eq_add iLast iPrev hne_last_prev (fun j _ hj ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ iLast) h) (fun h ↦ absurd (Finset.mem_univ iPrev) h)
      have hMj : M iLast j = 0 := by
        have h1 : ¬ (iLast : ℕ) + 1 = j := by simp [iLast]; omega
        have h2 : ¬ (j : ℕ) + 1 = iLast := by
          intro heq
          exact hj.2 (Fin.ext (by simp [iLast, iPrev] at heq ⊢; omega))
        simp [M, Matrix.scalar_apply, Ne.symm hj.1, h1, h2]
      rw [hMj, mul_zero, zero_mul]
    set B := M.submatrix iLast.succAbove iPrev.succAbove
    have hdetB : B.det = -((n : ℝ) + 1) * (monicLaguerre n).eval t := by
      rw [Matrix.det_succ_column B (Fin.last n)]
      have hcol_sum : ∑ r : Fin (n + 1),
          (-1 : ℝ) ^ ((r : ℕ) + (Fin.last n : ℕ)) * B r (Fin.last n) *
            (B.submatrix r.succAbove (Fin.last n).succAbove).det =
          (-1 : ℝ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) * B (Fin.last n) (Fin.last n) *
            (B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove).det := by
        refine Finset.sum_eq_single (Fin.last n) (fun r _ hr ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ (Fin.last n)) h)
        have hBr : B r (Fin.last n) = 0 := by
          simp only [B, M, Matrix.submatrix_apply, iLast, iPrev, Fin.succAbove_last_apply,
            Fin.succAbove_castSucc_self, Fin.succ_last]
          have hne1 : r.castSucc ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]; omega
          have hrn : (r : ℕ) ≠ n := fun h ↦ hr (Fin.ext h)
          have hn2 : ¬ n + 1 + 1 = (r : ℕ) := by omega
          simp [Matrix.scalar_apply, hne1, hrn, hn2]
        rw [hBr, mul_zero, zero_mul]
      have hBlast : B (Fin.last n) (Fin.last n) = -((n : ℝ) + 1) := by
        simp only [B, M, Matrix.submatrix_apply, iLast, iPrev, Fin.succAbove_last_apply,
          Fin.succAbove_castSucc_self, Fin.succ_last]
        have hne1 : (Fin.last n).castSucc ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
        simp [Matrix.scalar_apply, hne1]
      have hBminor : (B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove).det =
          (monicLaguerre n).eval t := by
        rw [show B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
          Matrix.scalar (Fin n) t - laguerreJacobiMatrix n from
          submatrix_scalar_sub_laguerreJacobiMatrix_step n t, ih0]
      have hsignB : (-1 : ℝ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hcol_sum, hsignB, one_mul, hBlast, hBminor]
    have hMlast : M iLast iLast = t - (2 * (n : ℝ) + 3) := by
      simp only [M, iLast, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        laguerreJacobiMatrix_apply, ↓reduceIte, Fin.val_last]
      push_cast
      ring
    have hMprev : M iLast iPrev = -((n : ℝ) + 1) := by
      simp only [M, iLast, iPrev, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply_ne _ hne_last_prev, laguerreJacobiMatrix_apply,
        ite_eq_right hne_last_prev]
      have h1 : ¬ (Fin.last (n + 1) : ℕ) + 1 = ((Fin.last n).castSucc : ℕ) := by simp; omega
      have h2 : ((Fin.last n).castSucc : ℕ) + 1 = (Fin.last (n + 1) : ℕ) := by simp
      rw [ite_eq_right h1, ite_eq_left h2]
      simp
    have hMminor : (M.submatrix iLast.succAbove iLast.succAbove).det =
        (monicLaguerre (n + 1)).eval t := by
      rw [show M.submatrix iLast.succAbove iLast.succAbove =
        Matrix.scalar (Fin (n + 1)) t - laguerreJacobiMatrix (n + 1) from
        submatrix_scalar_sub_laguerreJacobiMatrix_last (n + 1) t, ih1]
    have hsign1 : (-1 : ℝ) ^ ((iLast : ℕ) + (iLast : ℕ)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsign2 : (-1 : ℝ) ^ ((iLast : ℕ) + (iPrev : ℕ)) = -1 := by
      simp only [iLast, iPrev, Fin.val_last, Fin.val_castSucc]
      rw [show (n + 1) + n = 2 * n + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hrow_sum, hsign1, one_mul, hsign2, hMlast, hMminor, hMprev, hdetB, monicLaguerre_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    ring

/-- The characteristic polynomial of `laguerreJacobiMatrix n` equals `monicLaguerre n`. -/
theorem charpoly_laguerreJacobiMatrix (n : ℕ) :
    (laguerreJacobiMatrix n).charpoly = monicLaguerre n := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Matrix.eval_charpoly, det_scalar_sub_laguerreJacobiMatrix]

private lemma map_eigenvalues_eq_roots_genLaguerre (n : ℕ) :
    Multiset.map (laguerreJacobiMatrix_isHermitian n).eigenvalues Finset.univ.val =
      (Polynomial.genLaguerre ℝ 0 n).roots := by
  have h := (laguerreJacobiMatrix_isHermitian n).roots_charpoly_eq_eigenvalues
  rw [charpoly_laguerreJacobiMatrix, monicLaguerre_def,
    Polynomial.roots_C_mul _ (neg_one_pow_mul_factorial_ne_zero n)] at h
  simpa using h.symm

/-- Every eigenvalue of `laguerreJacobiMatrix n` is a root of
`L_n = Polynomial.genLaguerre ℝ 0 n`. -/
theorem eigenvalues_laguerreJacobiMatrix_mem_roots (n : ℕ) (i : Fin n) :
    (laguerreJacobiMatrix_isHermitian n).eigenvalues i ∈
      (Polynomial.genLaguerre ℝ 0 n).roots := by
  rw [← map_eigenvalues_eq_roots_genLaguerre]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)

/-- Every eigenvalue of `laguerreJacobiMatrix n` is strictly positive. -/
theorem eigenvalues_laguerreJacobiMatrix_pos (n : ℕ) (i : Fin n) :
    0 < (laguerreJacobiMatrix_isHermitian n).eigenvalues i :=
  (laguerreJacobiMatrix_posDef n).eigenvalues_pos i

/-- The eigenvalue map `(laguerreJacobiMatrix_isHermitian n).eigenvalues` is injective on
`Fin n`. -/
theorem injective_eigenvalues_laguerreJacobiMatrix (n : ℕ) :
    Function.Injective (laguerreJacobiMatrix_isHermitian n).eigenvalues := by
  have hnodup : (Multiset.map (laguerreJacobiMatrix_isHermitian n).eigenvalues
      Finset.univ.val).Nodup := by
    rw [map_eigenvalues_eq_roots_genLaguerre]
    exact Polynomial.nodup_roots_genLaguerre (by norm_num) n
  intro i j hij
  exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup
    i (Finset.mem_univ i) j (Finset.mem_univ j) hij

/-- The ordered eigenvalues `(laguerreJacobiMatrix_isHermitian n).eigenvalues₀` are strictly
decreasing on `Fin (Fintype.card (Fin n))`. -/
theorem strictAnti_eigenvalues₀_laguerreJacobiMatrix (n : ℕ) :
    StrictAnti (laguerreJacobiMatrix_isHermitian n).eigenvalues₀ := by
  have hnodup : (Multiset.map (laguerreJacobiMatrix_isHermitian n).eigenvalues₀
      Finset.univ.val).Nodup := by
    have h := (laguerreJacobiMatrix_isHermitian n).roots_charpoly_eq_eigenvalues₀
    rw [charpoly_laguerreJacobiMatrix, monicLaguerre_def,
      Polynomial.roots_C_mul _ (neg_one_pow_mul_factorial_ne_zero n)] at h
    have heq : Multiset.map (laguerreJacobiMatrix_isHermitian n).eigenvalues₀
        Finset.univ.val = (Polynomial.genLaguerre ℝ 0 n).roots := by
      simpa using h.symm
    rw [heq]
    exact Polynomial.nodup_roots_genLaguerre (by norm_num) n
  have hinj : Function.Injective (laguerreJacobiMatrix_isHermitian n).eigenvalues₀ := by
    intro i j hij
    exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup
      i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  exact (laguerreJacobiMatrix_isHermitian n).eigenvalues₀_antitone.strictAnti_of_injective hinj

/-- Every Laguerre node `laguerreNode n r` is an eigenvalue of `laguerreJacobiMatrix n`. -/
theorem laguerreNode_mem_range_eigenvalues (n : ℕ) (r : Fin n) :
    ∃ i : Fin n, (laguerreJacobiMatrix_isHermitian n).eigenvalues i = laguerreNode n r := by
  have hmem : laguerreNode n r ∈ (Polynomial.genLaguerre ℝ 0 n).roots :=
    (mem_roots_laguerre_iff n).mpr ⟨r, rfl⟩
  rw [← map_eigenvalues_eq_roots_genLaguerre, Multiset.mem_map] at hmem
  rcases hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

private lemma sum_nat_succ_mul_add_sq_lt {n : ℕ} (hn : 1 ≤ n) {w : ℕ → ℝ}
    (hwn : w n = 0) (hw_norm : ∑ j ∈ Finset.range n, w j ^ 2 = 1) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (w j + w (j + 1)) ^ 2 < 4 * (n : ℝ) := by
  set S₁ := ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (w j + w (j + 1)) ^ 2
  set S₂ := ∑ j ∈ Finset.range n, (n : ℝ) * (w j + w (j + 1)) ^ 2
  have h1 : S₁ ≤ S₂ := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    exact mul_le_mul_of_nonneg_right hj_lt (sq_nonneg _)
  have hshift : ∑ j ∈ Finset.range n, w (j + 1) ^ 2 = 1 - w 0 ^ 2 := by
    have hsplit1 : ∑ j ∈ Finset.range (n + 1), w j ^ 2 =
        (∑ j ∈ Finset.range n, w (j + 1) ^ 2) + w 0 ^ 2 :=
      Finset.sum_range_succ' (fun j ↦ w j ^ 2) n
    have hsplit2 : ∑ j ∈ Finset.range (n + 1), w j ^ 2 =
        (∑ j ∈ Finset.range n, w j ^ 2) + w n ^ 2 :=
      Finset.sum_range_succ (fun j ↦ w j ^ 2) n
    rw [hsplit2, hw_norm, hwn, zero_pow two_ne_zero, add_zero] at hsplit1
    linarith
  have h2 : S₂ ≤ 4 * (n : ℝ) - 2 * (n : ℝ) * w 0 ^ 2 := by
    have hsq_sum : ∑ j ∈ Finset.range n, (w j + w (j + 1)) ^ 2 ≤ 4 - 2 * w 0 ^ 2 := by
      have hterm : ∑ j ∈ Finset.range n, (w j + w (j + 1)) ^ 2 ≤
          ∑ j ∈ Finset.range n, (2 * w j ^ 2 + 2 * w (j + 1) ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        linarith [sq_nonneg (w j - w (j + 1))]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw_norm, hshift] at hterm
      linarith
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      S₂ = (n : ℝ) * ∑ j ∈ Finset.range n, (w j + w (j + 1)) ^ 2 :=
        (Finset.mul_sum (Finset.range n) (fun j ↦ (w j + w (j + 1)) ^ 2) (n : ℝ)).symm
      _ ≤ (n : ℝ) * (4 - 2 * w 0 ^ 2) := mul_le_mul_of_nonneg_left hsq_sum hn_nonneg
      _ = 4 * (n : ℝ) - 2 * (n : ℝ) * w 0 ^ 2 := by ring
  have h3 : 4 * (n : ℝ) - 2 * (n : ℝ) * w 0 ^ 2 ≤ 4 * (n : ℝ) :=
    sub_le_self _ (by positivity)
  refine lt_of_le_of_ne (h1.trans (h2.trans h3)) fun heq ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw0 : w 0 = 0 := by
    have h2n : 2 * (n : ℝ) * w 0 ^ 2 = 0 := by linarith
    have hsq0 : w 0 ^ 2 = 0 := (mul_eq_zero.mp h2n).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp hsq0
  have hS12 : S₂ - S₁ = 0 := by linarith
  have hdiff_sum : ∑ j ∈ Finset.range n, ((n : ℝ) - ((j : ℝ) + 1)) * (w j + w (j + 1)) ^ 2 = 0 := by
    have hcongr : ∑ j ∈ Finset.range n, ((n : ℝ) - ((j : ℝ) + 1)) * (w j + w (j + 1)) ^ 2 =
        S₂ - S₁ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hcongr, hS12]
  have hdiff_nonneg : ∀ j ∈ Finset.range n,
      0 ≤ ((n : ℝ) - ((j : ℝ) + 1)) * (w j + w (j + 1)) ^ 2 := by
    intro j hj
    have hj_lt : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    exact mul_nonneg (sub_nonneg.mpr hj_lt) (sq_nonneg _)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum
  have hall_zero : ∀ j : ℕ, j < n → w j = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact hw0
    | succ j ih =>
      intro hj_succ
      have hj_mem : j ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hprod0 := hterm_zero j hj_mem
      have hne0 : (n : ℝ) - ((j : ℝ) + 1) ≠ 0 := by
        have hlt : ((j : ℝ) + 1) < (n : ℝ) := by exact_mod_cast hj_succ
        linarith
      have hsq0 : (w j + w (j + 1)) ^ 2 = 0 := (mul_eq_zero.mp hprod0).resolve_left hne0
      have hsum0 : w j + w (j + 1) = 0 := sq_eq_zero_iff.mp hsq0
      rw [ih (by omega), zero_add] at hsum0
      exact hsum0
  have hnorm0 : ∑ j ∈ Finset.range n, w j ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hall_zero j (Finset.mem_range.mp hj), zero_pow two_ne_zero]
  linarith

/-- Nonasymptotic upper bound on Laguerre zeros: for `1 ≤ n` and `r : Fin n`,
`laguerreNode n r < 4 * n` (proved via the Rayleigh quotient `x * ‖v‖^2 = ‖B_nᵀ v‖^2`). -/
theorem laguerreNode_lt_four_mul {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    laguerreNode n r < 4 * (n : ℝ) := by
  set hJ := laguerreJacobiMatrix_isHermitian n
  obtain ⟨i, hi⟩ := laguerreNode_mem_range_eigenvalues n r
  rw [← hi]
  set u : EuclideanSpace ℝ (Fin n) := hJ.eigenvectorBasis i
  set v : Fin n → ℝ := ⇑u
  have hv_norm : ∑ k : Fin n, v k ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq u, hJ.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hv_dot : dotProduct v v = 1 := by
    rw [dotProduct]
    simpa only [sq] using hv_norm
  have heig_mul : laguerreJacobiMatrix n *ᵥ v = (hJ.eigenvalues i) • v :=
    hJ.mulVec_eigenvectorBasis i
  set B := laguerreBidiagMatrix n
  have hrayleigh : hJ.eigenvalues i = ∑ j : Fin n, ((Bᵀ *ᵥ v) j) ^ 2 := by
    have h1 : dotProduct v (laguerreJacobiMatrix n *ᵥ v) = hJ.eigenvalues i := by
      rw [heig_mul, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    have h2 : dotProduct v (laguerreJacobiMatrix n *ᵥ v) =
        dotProduct (Bᵀ *ᵥ v) (Bᵀ *ᵥ v) := by
      rw [laguerreJacobiMatrix_eq_bidiag_mul_transpose, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [← h1, h2, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ (sq ((Bᵀ *ᵥ v) j)).symm
  set w : ℕ → ℝ := fun k ↦ if hk : k < n then v ⟨k, hk⟩ else 0
  have hBtv_sq : ∀ j : Fin n, ((Bᵀ *ᵥ v) j) ^ 2 = ((j : ℝ) + 1) * (w j + w (j + 1)) ^ 2 := by
    intro j
    have hrow : (Bᵀ *ᵥ v) j = ∑ k : Fin n, B k j * v k := rfl
    rw [hrow]
    by_cases hj : (j : ℕ) + 1 < n
    · set j₁ : Fin n := ⟨(j : ℕ) + 1, hj⟩
      have hjj₁ : j ≠ j₁ := by simp [j₁, Fin.ext_iff]
      have hsum : ∑ k : Fin n, B k j * v k = B j j * v j + B j₁ j * v j₁ := by
        refine Finset.sum_eq_add j j₁ hjj₁ (fun k _ hk ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ j) h) (fun h ↦ absurd (Finset.mem_univ j₁) h)
        have hsucc : (j : ℕ) + 1 ≠ k := fun heq ↦ hk.2 (Fin.ext (by simp [j₁]; omega))
        dsimp only [B]
        rw [laguerreBidiagMatrix_eq_zero_of_ne hk.1 hsucc, zero_mul]
      have hBjj : B j j = Real.sqrt ((j : ℝ) + 1) := by
        simp [B, laguerreBidiagMatrix_apply]
      have hBj₁j : B j₁ j = Real.sqrt ((j : ℝ) + 1) := by
        simp [B, laguerreBidiagMatrix_apply, ite_eq_right (Ne.symm hjj₁), j₁]
      have hwj : w j = v j := dite_eq_left j.is_lt
      have hwj₁ : w (j + 1) = v j₁ := dite_eq_left hj
      rw [hsum, hBjj, hBj₁j, hwj, hwj₁, ← mul_add, mul_pow, Real.sq_sqrt (by positivity)]
    · have hsum : ∑ k : Fin n, B k j * v k = B j j * v j := by
        refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
        have hsucc : (j : ℕ) + 1 ≠ k := fun heq ↦ hj (heq ▸ k.is_lt)
        dsimp only [B]
        rw [laguerreBidiagMatrix_eq_zero_of_ne hkj hsucc, zero_mul]
      have hBjj : B j j = Real.sqrt ((j : ℝ) + 1) := by
        simp [B, laguerreBidiagMatrix_apply]
      have hwj : w j = v j := dite_eq_left j.is_lt
      have hwj₁ : w (j + 1) = 0 := dite_eq_right hj
      rw [hsum, hBjj, hwj, hwj₁, add_zero, mul_pow, Real.sq_sqrt (by positivity)]
  have hwn : w n = 0 := dite_eq_right (lt_irrefl n)
  have hw_norm : ∑ j ∈ Finset.range n, w j ^ 2 = 1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ w j ^ 2)]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hv_norm
    dsimp only [w]
    rw [dite_eq_left j.is_lt]
  have hsum_range : ∑ j : Fin n, ((Bᵀ *ᵥ v) j) ^ 2 =
      ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (w j + w (j + 1)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ((j : ℝ) + 1) * (w j + w (j + 1)) ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ hBtv_sq j
  rw [hrayleigh, hsum_range]
  exact sum_nat_succ_mul_add_sq_lt hn hwn hw_norm

/-- Non-vacuity benchmark at `n = 1`: `laguerreNode 1 0 = 1`, `gaussLaguerreWeight 1 0 = 1`,
and `(laguerreJacobiMatrix 1).charpoly = Polynomial.X - 1`. -/
theorem gaussLaguerre_witness_one :
    laguerreNode 1 0 = 1 ∧
      gaussLaguerreWeight 1 0 = 1 ∧
      (laguerreJacobiMatrix 1).charpoly = Polynomial.X - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : laguerreNode 1 0 = Polynomial.genLaguerreSmallestZero 0 1 := rfl
    rw [h, Polynomial.genLaguerreSmallestZero_one (by norm_num), zero_add]
  · have h := gaussLaguerre_exact (p := 1) le_rfl (by simp)
    simp only [Polynomial.eval_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, mul_one] at h
    rw [← h]
    simpa using integral_monicLaguerre_sq 0
  · rw [charpoly_laguerreJacobiMatrix, monicLaguerre_one]

end Papers.arxiv_2608_29143

end
