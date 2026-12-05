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

public import Papers.arxiv_2608_29143.GaussLaguerre
public import Papers.arxiv_2608_29143.Variational

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Quadrature Adjacency Criterion and Deleted-Pair Moments

Formalization under standard Lean axioms of the deleted-pair quadratic form, the
Gauss--Laguerre adjacent-node criterion, and the exact moments,
relative variance, and squared coefficient of variation of deleted-pair Laguerre quotients from
Battagliola and Peralta, *Least Variability in a
Polynomial-Square Class of Rational Kernels* (`arXiv:2608.29143`).

## Main declarations

* `Papers.arxiv_2608_29143.quadPairPoly`, `Papers.arxiv_2608_29143.shiftedQuadForm`,
  `Papers.arxiv_2608_29143.deletedPairPoly`: deleted-pair monic quadratic `R_{j,k}^{(n)}`,
  shifted quadratic form `q_{j,k}^{(n)}(b)`, and quotient polynomial
  `a_{j,k}^{(n)} = L_n / R_{j,k}^{(n)}` with exact degree `n - 2` and node evaluations.
* `Papers.arxiv_2608_29143.shiftedQuadForm_nonneg_of_succ_sub_two`,
  `Papers.arxiv_2608_29143.shiftedQuadForm_nonneg_of_succ_sub_one`,
  `Papers.arxiv_2608_29143.not_shiftedQuadForm_nonneg_of_lt_add_one`,
  `Papers.arxiv_2608_29143.adjacent_node_criterion_sub_two`,
  `Papers.arxiv_2608_29143.adjacent_node_criterion_sub_one`,
  `Papers.arxiv_2608_29143.adjacent_node_nullspace_sub_two`,
  `Papers.arxiv_2608_29143.adjacent_node_nullspace_sub_one`: Gauss--Laguerre adjacent-node
  nonnegativity criterion on `P_{n-2}` and `P_{n-1}` and 1-dimensional nullspace
  characterization.
* `Papers.arxiv_2608_29143.momentFunctional_zero_deletedPairPoly`,
  `Papers.arxiv_2608_29143.momentFunctional_one_deletedPairPoly`,
  `Papers.arxiv_2608_29143.momentFunctional_two_deletedPairPoly`,
  `Papers.arxiv_2608_29143.centerRate_deletedPairPoly`,
  `Papers.arxiv_2608_29143.momentFunctional_two_div_one_deletedPairPoly`,
  `Papers.arxiv_2608_29143.rhoObj_deletedPairPoly`,
  `Papers.arxiv_2608_29143.scvObj_deletedPairPoly`: exact moments `Q_0, Q_1, Q_2`, moment
  ratios, relative variance `ρ(a_n) = (y - x)^2 / (x + y)^2`, and squared coefficient of
  variation `V(a_n) = (y - x)^2 / (4 x y)` for deleting two Laguerre zeros.

## Source correspondence

* `main-square-class_CME.tex` (`arXiv:2608.29143`):
  - Section 5: `quadPairPoly`, `shiftedQuadForm`, `deletedPairPoly`,
    `adjacent_node_criterion_sub_two`, `adjacent_node_criterion_sub_one`,
    `adjacent_node_nullspace_sub_two`, `adjacent_node_nullspace_sub_one`.
  - Section 6:
    `momentFunctional_zero_deletedPairPoly`, `momentFunctional_one_deletedPairPoly`,
    `momentFunctional_two_deletedPairPoly`, `centerRate_deletedPairPoly`,
    `momentFunctional_two_div_one_deletedPairPoly`, `rhoObj_deletedPairPoly`,
    `scvObj_deletedPairPoly`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_2608_29143

/-! ### Section 1: Deleted-Pair Quadratic, Shifted Form, and Quotient Polynomial -/

/-- Monic quadratic polynomial `R_{j,k}^{(n)}(t) = (t - x_{j,n})(t - x_{k,n})` formed from two
Laguerre nodes `laguerreNode n j` and `laguerreNode n k`. -/
noncomputable def quadPairPoly (n : ℕ) (j k : Fin n) : ℝ[X] :=
  (Polynomial.X - Polynomial.C (laguerreNode n j)) *
    (Polynomial.X - Polynomial.C (laguerreNode n k))

/-- Definitional expansion of `quadPairPoly`. -/
theorem quadPairPoly_def (n : ℕ) (j k : Fin n) :
    quadPairPoly n j k =
      (Polynomial.X - Polynomial.C (laguerreNode n j)) *
        (Polynomial.X - Polynomial.C (laguerreNode n k)) :=
  rfl

/-- Symmetry of `quadPairPoly` in the two node indices. -/
theorem quadPairPoly_comm (n : ℕ) (j k : Fin n) :
    quadPairPoly n j k = quadPairPoly n k j := by
  rw [quadPairPoly_def, quadPairPoly_def, mul_comm]

/-- `quadPairPoly n j k` is monic. -/
theorem quadPairPoly_monic (n : ℕ) (j k : Fin n) : (quadPairPoly n j k).Monic :=
  (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)

/-- `quadPairPoly n j k` is nonzero. -/
theorem quadPairPoly_ne_zero (n : ℕ) (j k : Fin n) : quadPairPoly n j k ≠ 0 :=
  (quadPairPoly_monic n j k).ne_zero

/-- The natural degree of `quadPairPoly n j k` is `2`. -/
@[simp]
theorem natDegree_quadPairPoly (n : ℕ) (j k : Fin n) : (quadPairPoly n j k).natDegree = 2 := by
  rw [quadPairPoly_def, (Polynomial.monic_X_sub_C _).natDegree_mul' (Polynomial.X_sub_C_ne_zero _),
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]

/-- The leading coefficient of `quadPairPoly n j k` is `1`. -/
@[simp]
theorem leadingCoeff_quadPairPoly (n : ℕ) (j k : Fin n) : (quadPairPoly n j k).leadingCoeff = 1 :=
  (quadPairPoly_monic n j k).leadingCoeff

/-- Pointwise evaluation of `quadPairPoly n j k`. -/
@[simp]
theorem eval_quadPairPoly (n : ℕ) (j k : Fin n) (t : ℝ) :
    (quadPairPoly n j k).eval t = (t - laguerreNode n j) * (t - laguerreNode n k) := by
  simp [quadPairPoly_def]

/-- `quadPairPoly n j k` vanishes at the first node `laguerreNode n j`. -/
theorem eval_quadPairPoly_left (n : ℕ) (j k : Fin n) :
    (quadPairPoly n j k).eval (laguerreNode n j) = 0 := by
  simp

/-- `quadPairPoly n j k` vanishes at the second node `laguerreNode n k`. -/
theorem eval_quadPairPoly_right (n : ℕ) (j k : Fin n) :
    (quadPairPoly n j k).eval (laguerreNode n k) = 0 := by
  simp

private lemma genLaguerre_eq_quadPairPoly_mul_nodal {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    Polynomial.genLaguerre ℝ 0 n =
      quadPairPoly n j k *
        (Polynomial.C (((-1 : ℝ) ^ n * (n ! : ℝ))⁻¹) *
          Lagrange.nodal ((Finset.univ.erase j).erase k) (laguerreNode n)) := by
  set c : ℝ := (-1 : ℝ) ^ n * (n ! : ℝ)
  have hc : c ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hnodal : Lagrange.nodal Finset.univ (laguerreNode n) =
      quadPairPoly n j k * Lagrange.nodal ((Finset.univ.erase j).erase k) (laguerreNode n) := by
    rw [Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ j),
      Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
      quadPairPoly_def, mul_assoc]
  have hmonic : Polynomial.C c * Polynomial.genLaguerre ℝ 0 n =
      quadPairPoly n j k * Lagrange.nodal ((Finset.univ.erase j).erase k) (laguerreNode n) := by
    rw [← monicLaguerre_def, monicLaguerre_eq_nodal, hnodal]
  have hmul := congrArg (Polynomial.C c⁻¹ * ·) hmonic
  rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul] at hmul
  rw [hmul]
  ring

/-- For distinct indices `j ≠ k`, `quadPairPoly n j k` divides `Polynomial.genLaguerre ℝ 0 n`. -/
theorem quadPairPoly_dvd_laguerre {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    quadPairPoly n j k ∣ Polynomial.genLaguerre ℝ 0 n :=
  ⟨_, genLaguerre_eq_quadPairPoly_mul_nodal hjk⟩

/-- Shifted quadratic form `q_{j,k}^{(n)}(b) = ∫_0^∞ R_{j,k}^{(n)}(t) b(t)^2 e^{-t} dt`. -/
noncomputable def shiftedQuadForm (n : ℕ) (j k : Fin n) (b : ℝ[X]) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (quadPairPoly n j k).eval t * (b.eval t) ^ 2 * Real.exp (-t)

/-- Definitional expansion of `shiftedQuadForm`. -/
theorem shiftedQuadForm_def (n : ℕ) (j k : Fin n) (b : ℝ[X]) :
    shiftedQuadForm n j k b =
      ∫ t in Set.Ioi (0 : ℝ), (quadPairPoly n j k).eval t * (b.eval t) ^ 2 * Real.exp (-t) :=
  rfl

/-- Symmetry of `shiftedQuadForm` in the two node indices. -/
theorem shiftedQuadForm_comm (n : ℕ) (j k : Fin n) (b : ℝ[X]) :
    shiftedQuadForm n j k b = shiftedQuadForm n k j b := by
  simp_rw [shiftedQuadForm_def, quadPairPoly_comm n j k]

/-- Integrability of the integrand of `shiftedQuadForm n j k b` on `(0, ∞)`. -/
theorem integrableOn_shiftedQuadForm (n : ℕ) (j k : Fin n) (b : ℝ[X]) :
    IntegrableOn (fun t : ℝ ↦ (quadPairPoly n j k).eval t * (b.eval t) ^ 2 * Real.exp (-t))
      (Set.Ioi 0) := by
  have h := Polynomial.integrableOn_poly_mul_laguerreWeight (by norm_num : (-1 : ℝ) < 0)
    (quadPairPoly n j k * b ^ 2)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Real.rpow_zero, one_mul, mul_assoc]

/-- Deleted-pair Laguerre quotient polynomial
`a_{j,k}^{(n)}(t) = L_n(t) / ((t - x_{j,n})(t - x_{k,n}))`. -/
noncomputable def deletedPairPoly (n : ℕ) (j k : Fin n) : ℝ[X] :=
  Polynomial.genLaguerre ℝ 0 n / quadPairPoly n j k

/-- Definitional expansion of `deletedPairPoly`. -/
theorem deletedPairPoly_def (n : ℕ) (j k : Fin n) :
    deletedPairPoly n j k = Polynomial.genLaguerre ℝ 0 n / quadPairPoly n j k :=
  rfl

/-- Symmetry of `deletedPairPoly` in the two node indices. -/
theorem deletedPairPoly_comm (n : ℕ) (j k : Fin n) :
    deletedPairPoly n j k = deletedPairPoly n k j := by
  rw [deletedPairPoly_def, deletedPairPoly_def, quadPairPoly_comm n j k]

/-- Nodal product representation of `deletedPairPoly n j k` for `j ≠ k`. -/
theorem deletedPairPoly_eq_C_mul_nodal {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    deletedPairPoly n j k =
      Polynomial.C (((-1 : ℝ) ^ n * (n ! : ℝ))⁻¹) *
        Lagrange.nodal ((Finset.univ.erase j).erase k) (laguerreNode n) := by
  rw [deletedPairPoly_def, genLaguerre_eq_quadPairPoly_mul_nodal hjk]
  exact mul_left_cancel₀ (quadPairPoly_ne_zero n j k)
    (EuclideanDomain.mul_div_cancel' (quadPairPoly_ne_zero n j k) (dvd_mul_right _ _))

/-- Factorization `R_{j,k}^{(n)} * a_{j,k}^{(n)} = L_n` for distinct nodes `j ≠ k`. -/
theorem quadPairPoly_mul_deletedPairPoly {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    quadPairPoly n j k * deletedPairPoly n j k = Polynomial.genLaguerre ℝ 0 n := by
  rw [deletedPairPoly_def]
  exact EuclideanDomain.mul_div_cancel' (quadPairPoly_ne_zero n j k) (quadPairPoly_dvd_laguerre hjk)

/-- `deletedPairPoly n j k` is nonzero whenever `j ≠ k`. -/
theorem deletedPairPoly_ne_zero {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    deletedPairPoly n j k ≠ 0 := by
  rw [deletedPairPoly_eq_C_mul_nodal hjk]
  have hc : ((-1 : ℝ) ^ n * (n ! : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) Lagrange.nodal_monic.ne_zero

/-- For `2 ≤ n` and `j ≠ k`, `deletedPairPoly n j k` has exact natural degree `n - 2`. -/
theorem natDegree_deletedPairPoly {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j ≠ k) :
    (deletedPairPoly n j k).natDegree = n - 2 := by
  rw [deletedPairPoly_eq_C_mul_nodal hjk]
  have hc : ((-1 : ℝ) ^ n * (n ! : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
  rw [Polynomial.natDegree_C_mul hc, Lagrange.natDegree_nodal,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  omega

/-- `deletedPairPoly n j k` vanishes at every Laguerre node `r ∉ {j, k}`. -/
theorem eval_deletedPairPoly_of_ne {n : ℕ} {j k r : Fin n} (hjk : j ≠ k) (hrj : r ≠ j)
    (hrk : r ≠ k) :
    (deletedPairPoly n j k).eval (laguerreNode n r) = 0 := by
  rw [deletedPairPoly_eq_C_mul_nodal hjk, Polynomial.eval_mul,
    Lagrange.eval_nodal_at_node
      (Finset.mem_erase.mpr ⟨hrk, Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩⟩),
    mul_zero]

/-- Removable-singularity evaluation of `deletedPairPoly n j k` at the left node `laguerreNode n j`:
`a_{j,k}^{(n)}(x_{j,n}) = L_n'(x_{j,n}) / (x_{j,n} - x_{k,n})`. -/
theorem eval_deletedPairPoly_left {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (deletedPairPoly n j k).eval (laguerreNode n j) =
      (Polynomial.genLaguerre ℝ 0 n).derivative.eval (laguerreNode n j) /
        (laguerreNode n j - laguerreNode n k) := by
  have hprod := congrArg Polynomial.derivative (quadPairPoly_mul_deletedPairPoly hjk)
  rw [Polynomial.derivative_mul] at hprod
  have heval := congrArg (Polynomial.eval (laguerreNode n j)) hprod
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, eval_quadPairPoly_left,
    zero_mul, add_zero] at heval
  have hRderiv : (quadPairPoly n j k).derivative.eval (laguerreNode n j) =
      laguerreNode n j - laguerreNode n k := by
    rw [quadPairPoly_def, Polynomial.derivative_mul]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul, mul_one, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
  rw [hRderiv] at heval
  have hne : laguerreNode n j - laguerreNode n k ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ hjk (injective_laguerreNode n heq))
  exact (eq_div_iff hne).mpr (by linear_combination heval)

/-- Removable-singularity evaluation of `deletedPairPoly n j k` at the right node
`laguerreNode n k`: `a_{j,k}^{(n)}(x_{k,n}) = L_n'(x_{k,n}) / (x_{k,n} - x_{j,n})`. -/
theorem eval_deletedPairPoly_right {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (deletedPairPoly n j k).eval (laguerreNode n k) =
      (Polynomial.genLaguerre ℝ 0 n).derivative.eval (laguerreNode n k) /
        (laguerreNode n k - laguerreNode n j) := by
  rw [deletedPairPoly_comm]
  exact eval_deletedPairPoly_left hjk.symm

/-- Nonvanishing of `deletedPairPoly n j k` at the left deleted node `laguerreNode n j`. -/
theorem eval_deletedPairPoly_left_ne_zero {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (deletedPairPoly n j k).eval (laguerreNode n j) ≠ 0 := by
  rw [eval_deletedPairPoly_left hjk]
  exact div_ne_zero (derivative_laguerre_at_node_ne_zero j)
    (sub_ne_zero.mpr fun heq ↦ hjk (injective_laguerreNode n heq))

/-- Nonvanishing of `deletedPairPoly n j k` at the right deleted node `laguerreNode n k`. -/
theorem eval_deletedPairPoly_right_ne_zero {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (deletedPairPoly n j k).eval (laguerreNode n k) ≠ 0 := by
  rw [deletedPairPoly_comm]
  exact eval_deletedPairPoly_left_ne_zero hjk.symm

/-! ### Section 2: Gauss--Laguerre Quadrature and the Adjacent-Node Criterion -/

private lemma coeff_quadPairPoly_mul_sq_two_mul {n : ℕ} (hn : 1 ≤ n) (j k : Fin n)
    {b : ℝ[X]} (hb : b.natDegree ≤ n - 1) :
    (quadPairPoly n j k * b ^ 2).coeff (2 * n) = (b.coeff (n - 1)) ^ 2 := by
  by_cases hb0 : b = 0
  · subst hb0
    simp
  · rcases lt_or_eq_of_le hb with hlt | heq
    · have hp_deg : (quadPairPoly n j k * b ^ 2).natDegree < 2 * n := by
        calc
          (quadPairPoly n j k * b ^ 2).natDegree
              ≤ (quadPairPoly n j k).natDegree + (b ^ 2).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 2 + 2 * b.natDegree := by
            rw [natDegree_quadPairPoly]
            exact Nat.add_le_add_left Polynomial.natDegree_pow_le 2
          _ < 2 * n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hp_deg,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_pow two_ne_zero]
    · have hb2_ne : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
      have hdeg_eq : (quadPairPoly n j k * b ^ 2).natDegree = 2 * n := by
        rw [(quadPairPoly_monic n j k).natDegree_mul' hb2_ne, natDegree_quadPairPoly, sq,
          Polynomial.natDegree_mul hb0 hb0, heq]
        omega
      rw [← hdeg_eq, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
        leadingCoeff_quadPairPoly, one_mul, sq, Polynomial.leadingCoeff_mul, ← sq,
        Polynomial.leadingCoeff, heq]

/-- Degree-`2 * n` Gauss--Laguerre quadrature identity for `shiftedQuadForm` on `P_{n-1}`. -/
theorem shiftedQuadForm_eq_sum_add {n : ℕ} (hn : 1 ≤ n) (j k : Fin n)
    {b : ℝ[X]} (hb : b.natDegree ≤ n - 1) :
    shiftedQuadForm n j k b =
      (∑ r : Fin n, gaussLaguerreWeight n r *
        ((quadPairPoly n j k).eval (laguerreNode n r) * (b.eval (laguerreNode n r)) ^ 2)) +
        (n ! : ℝ) ^ 2 * (b.coeff (n - 1)) ^ 2 := by
  have hp_deg : (quadPairPoly n j k * b ^ 2).natDegree ≤ 2 * n := by
    calc
      (quadPairPoly n j k * b ^ 2).natDegree
          ≤ (quadPairPoly n j k).natDegree + (b ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 2 + 2 * b.natDegree := by
        rw [natDegree_quadPairPoly]
        exact Nat.add_le_add_left Polynomial.natDegree_pow_le 2
      _ ≤ 2 * n := by omega
  have hquad := gaussLaguerre_remainder hn hp_deg
  have hint_eq : shiftedQuadForm n j k b =
      ∫ t in Set.Ioi (0 : ℝ), (quadPairPoly n j k * b ^ 2).eval t * Real.exp (-t) := by
    rw [shiftedQuadForm_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow]
  rw [hint_eq, hquad, coeff_quadPairPoly_mul_sq_two_mul hn j k hb]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow]

/-- Exact Gauss--Laguerre quadrature identity for `shiftedQuadForm` on `P_{n-2}`. -/
theorem shiftedQuadForm_eq_sum {n : ℕ} (hn : 2 ≤ n) (j k : Fin n)
    {b : ℝ[X]} (hb : b.natDegree ≤ n - 2) :
    shiftedQuadForm n j k b =
      ∑ r : Fin n, gaussLaguerreWeight n r *
        ((quadPairPoly n j k).eval (laguerreNode n r) * (b.eval (laguerreNode n r)) ^ 2) := by
  have hlt : b.natDegree < n - 1 := by omega
  rw [shiftedQuadForm_eq_sum_add (by omega) j k (hb.trans (by omega)),
    Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_pow two_ne_zero, mul_zero, add_zero]

/-- For an adjacent pair `(k : ℕ) = (j : ℕ) + 1`, `quadPairPoly n j k` is nonnegative at every
Laguerre node `laguerreNode n r`. -/
theorem quadPairPoly_eval_node_nonneg_of_succ {n : ℕ} {j k : Fin n}
    (hjk : (k : ℕ) = (j : ℕ) + 1) (r : Fin n) :
    0 ≤ (quadPairPoly n j k).eval (laguerreNode n r) := by
  rw [eval_quadPairPoly]
  rcases le_or_gt (r : ℕ) (j : ℕ) with hrj | hjr
  · have hrk : (r : ℕ) ≤ (k : ℕ) := by omega
    have h1 : laguerreNode n r - laguerreNode n j ≤ 0 :=
      sub_nonpos.mpr ((strictMono_laguerreNode n).monotone hrj)
    have h2 : laguerreNode n r - laguerreNode n k ≤ 0 :=
      sub_nonpos.mpr ((strictMono_laguerreNode n).monotone hrk)
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have hkr : (k : ℕ) ≤ (r : ℕ) := by omega
    have h1 : 0 ≤ laguerreNode n r - laguerreNode n j :=
      sub_nonneg.mpr ((strictMono_laguerreNode n).monotone (by omega : (j : ℕ) ≤ (r : ℕ)))
    have h2 : 0 ≤ laguerreNode n r - laguerreNode n k :=
      sub_nonneg.mpr ((strictMono_laguerreNode n).monotone hkr)
    exact mul_nonneg h1 h2

/-- For an adjacent pair `(k : ℕ) = (j : ℕ) + 1`, `quadPairPoly n j k` is strictly positive at
every Laguerre node `laguerreNode n r` with `r ≠ j` and `r ≠ k`. -/
theorem quadPairPoly_eval_node_pos_of_succ {n : ℕ} {j k r : Fin n}
    (hjk : (k : ℕ) = (j : ℕ) + 1) (hrj : r ≠ j) (hrk : r ≠ k) :
    0 < (quadPairPoly n j k).eval (laguerreNode n r) := by
  rw [eval_quadPairPoly]
  have hrj_nat : (r : ℕ) ≠ (j : ℕ) := fun h ↦ hrj (Fin.ext h)
  have hrk_nat : (r : ℕ) ≠ (k : ℕ) := fun h ↦ hrk (Fin.ext h)
  rcases lt_or_gt_of_ne hrj_nat with hlt | hgt
  · have hrk_lt : r < k := Fin.mk_lt_mk.mpr (by omega)
    have h1 : laguerreNode n r - laguerreNode n j < 0 :=
      sub_neg.mpr (strictMono_laguerreNode n hlt)
    have h2 : laguerreNode n r - laguerreNode n k < 0 :=
      sub_neg.mpr (strictMono_laguerreNode n hrk_lt)
    exact mul_pos_of_neg_of_neg h1 h2
  · have hkr_lt : k < r := Fin.mk_lt_mk.mpr (by omega)
    have h1 : 0 < laguerreNode n r - laguerreNode n j :=
      sub_pos.mpr (strictMono_laguerreNode n hgt)
    have h2 : 0 < laguerreNode n r - laguerreNode n k :=
      sub_pos.mpr (strictMono_laguerreNode n hkr_lt)
    exact mul_pos h1 h2

/-- If `j < r < k`, then `quadPairPoly n j k` is strictly negative at `laguerreNode n r`. -/
theorem quadPairPoly_eval_node_neg_of_between {n : ℕ} {j r k : Fin n}
    (hjr : j < r) (hrk : r < k) :
    (quadPairPoly n j k).eval (laguerreNode n r) < 0 := by
  rw [eval_quadPairPoly]
  have h1 : 0 < laguerreNode n r - laguerreNode n j :=
    sub_pos.mpr (strictMono_laguerreNode n hjr)
  have h2 : laguerreNode n r - laguerreNode n k < 0 :=
    sub_neg.mpr (strictMono_laguerreNode n hrk)
  exact mul_neg_of_pos_of_neg h1 h2

/-- Adjacent-node nonnegativity on `P_{n-1}`: if `(k : ℕ) = (j : ℕ) + 1`, then
`0 ≤ shiftedQuadForm n j k b` for every `b : ℝ[X]` with `b.natDegree ≤ n - 1`. -/
theorem shiftedQuadForm_nonneg_of_succ_sub_one {n : ℕ} (hn : 2 ≤ n) {j k : Fin n}
    (hjk : (k : ℕ) = (j : ℕ) + 1) {b : ℝ[X]} (hb : b.natDegree ≤ n - 1) :
    0 ≤ shiftedQuadForm n j k b := by
  rw [shiftedQuadForm_eq_sum_add (by omega) j k hb]
  refine add_nonneg (Finset.sum_nonneg fun r _ ↦ ?_) (by positivity)
  exact mul_nonneg (gaussLaguerreWeight_pos (by omega) r).le
    (mul_nonneg (quadPairPoly_eval_node_nonneg_of_succ hjk r) (sq_nonneg _))

/-- Adjacent-node nonnegativity on `P_{n-2}`: if `(k : ℕ) = (j : ℕ) + 1`, then
`0 ≤ shiftedQuadForm n j k b` for every `b : ℝ[X]` with `b.natDegree ≤ n - 2`. -/
theorem shiftedQuadForm_nonneg_of_succ_sub_two {n : ℕ} (hn : 2 ≤ n) {j k : Fin n}
    (hjk : (k : ℕ) = (j : ℕ) + 1) {b : ℝ[X]} (hb : b.natDegree ≤ n - 2) :
    0 ≤ shiftedQuadForm n j k b :=
  shiftedQuadForm_nonneg_of_succ_sub_one hn hjk (hb.trans (by omega))

/-- Non-adjacent converse on `P_{n-2}`: if `(j : ℕ) + 1 < (k : ℕ)`, then `shiftedQuadForm n j k`
fails to be nonnegative on `P_{n-2}` (witnessed by `deletedPairPoly n j ⟨j + 1, _⟩`). -/
theorem not_shiftedQuadForm_nonneg_of_lt_add_one {n : ℕ} (hn : 2 ≤ n) {j k : Fin n}
    (hlt : (j : ℕ) + 1 < (k : ℕ)) :
    ¬ (∀ b : ℝ[X], b.natDegree ≤ n - 2 → 0 ≤ shiftedQuadForm n j k b) := by
  intro hnonneg
  set r : Fin n := ⟨(j : ℕ) + 1, by omega⟩
  have hjr_lt : j < r := Fin.mk_lt_mk.mpr (Nat.lt_succ_self (j : ℕ))
  have hrk_lt : r < k := Fin.mk_lt_mk.mpr hlt
  have hjr : j ≠ r := hjr_lt.ne
  set b := deletedPairPoly n j r
  have hb_deg : b.natDegree ≤ n - 2 := (natDegree_deletedPairPoly hn hjr).le
  have hb_nonneg : 0 ≤ shiftedQuadForm n j k b := hnonneg b hb_deg
  have hsum : shiftedQuadForm n j k b =
      gaussLaguerreWeight n r *
        ((quadPairPoly n j k).eval (laguerreNode n r) * (b.eval (laguerreNode n r)) ^ 2) := by
    rw [shiftedQuadForm_eq_sum hn j k hb_deg]
    refine Finset.sum_eq_single r (fun s _ hsr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ r) h)
    by_cases hsj : s = j
    · subst hsj
      rw [eval_quadPairPoly_left, zero_mul, mul_zero]
    · rw [eval_deletedPairPoly_of_ne hjr hsj hsr, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hw_pos : 0 < gaussLaguerreWeight n r := gaussLaguerreWeight_pos (by omega) r
  have hR_neg : (quadPairPoly n j k).eval (laguerreNode n r) < 0 :=
    quadPairPoly_eval_node_neg_of_between hjr_lt hrk_lt
  have hb_sq_pos : 0 < (b.eval (laguerreNode n r)) ^ 2 :=
    sq_pos_of_ne_zero (eval_deletedPairPoly_right_ne_zero hjr)
  have hneg : shiftedQuadForm n j k b < 0 := by
    rw [hsum]
    exact mul_neg_of_pos_of_neg hw_pos (mul_neg_of_neg_of_pos hR_neg hb_sq_pos)
  linarith

/-- **Adjacent-node criterion on `P_{n-2}`**: for `2 ≤ n` and `j < k` in `Fin n`,
`shiftedQuadForm n j k` is nonnegative on `P_{n-2}` if and only if `(k : ℕ) = (j : ℕ) + 1`. -/
theorem adjacent_node_criterion_sub_two {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j < k) :
    (∀ b : ℝ[X], b.natDegree ≤ n - 2 → 0 ≤ shiftedQuadForm n j k b) ↔
      (k : ℕ) = (j : ℕ) + 1 := by
  constructor
  · intro hnonneg
    by_contra hne
    have hlt : (j : ℕ) + 1 < (k : ℕ) :=
      lt_of_le_of_ne (Nat.succ_le_of_lt hjk) (Ne.symm hne)
    exact not_shiftedQuadForm_nonneg_of_lt_add_one hn hlt hnonneg
  · intro hadj b hb
    exact shiftedQuadForm_nonneg_of_succ_sub_two hn hadj hb

/-- **Adjacent-node criterion on `P_{n-1}`**: for `2 ≤ n` and `j < k` in `Fin n`,
`shiftedQuadForm n j k` is nonnegative on `P_{n-1}` if and only if `(k : ℕ) = (j : ℕ) + 1`. -/
theorem adjacent_node_criterion_sub_one {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j < k) :
    (∀ b : ℝ[X], b.natDegree ≤ n - 1 → 0 ≤ shiftedQuadForm n j k b) ↔
      (k : ℕ) = (j : ℕ) + 1 := by
  constructor
  · intro hnonneg
    exact (adjacent_node_criterion_sub_two hn hjk).mp fun b hb ↦ hnonneg b (hb.trans (by omega))
  · intro hadj b hb
    exact shiftedQuadForm_nonneg_of_succ_sub_one hn hadj hb

/-- Every scalar multiple of `deletedPairPoly n j k` lies in the nullspace of
`shiftedQuadForm n j k`. -/
theorem shiftedQuadForm_C_mul_deletedPairPoly {n : ℕ} (hn : 2 ≤ n) {j k : Fin n}
    (hjk : j ≠ k) (C : ℝ) :
    shiftedQuadForm n j k (Polynomial.C C * deletedPairPoly n j k) = 0 := by
  have hb_deg : (Polynomial.C C * deletedPairPoly n j k).natDegree ≤ n - 2 :=
    (Polynomial.natDegree_C_mul_le C _).trans (natDegree_deletedPairPoly hn hjk).le
  rw [shiftedQuadForm_eq_sum hn j k hb_deg]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hrj : r = j
  · subst hrj
    rw [eval_quadPairPoly_left, zero_mul, mul_zero]
  · by_cases hrk : r = k
    · subst hrk
      rw [eval_quadPairPoly_right, zero_mul, mul_zero]
    · rw [Polynomial.eval_mul, eval_deletedPairPoly_of_ne hjk hrj hrk, mul_zero,
        zero_pow two_ne_zero, mul_zero, mul_zero]

/-- **Nullspace characterization on `P_{n-2}`**: in the adjacent case `(k : ℕ) = (j : ℕ) + 1`,
a polynomial `b ∈ P_{n-2}` satisfies `shiftedQuadForm n j k b = 0` if and only if
`b = Polynomial.C C * deletedPairPoly n j k` for some `C : ℝ`. -/
theorem adjacent_node_nullspace_sub_two {n : ℕ} (hn : 2 ≤ n) {j k : Fin n}
    (hjk : (k : ℕ) = (j : ℕ) + 1) {b : ℝ[X]} (hb : b.natDegree ≤ n - 2) :
    shiftedQuadForm n j k b = 0 ↔ ∃ C : ℝ, b = Polynomial.C C * deletedPairPoly n j k := by
  have hjk_ne : j ≠ k := fun h ↦ by omega
  constructor
  · intro hzero
    by_cases hb0 : b = 0
    · refine ⟨0, ?_⟩
      simp [hb0]
    rw [shiftedQuadForm_eq_sum hn j k hb] at hzero
    have hterm_nn : ∀ r ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ gaussLaguerreWeight n r *
          ((quadPairPoly n j k).eval (laguerreNode n r) * (b.eval (laguerreNode n r)) ^ 2) :=
      fun r _ ↦ mul_nonneg (gaussLaguerreWeight_pos (by omega) r).le
        (mul_nonneg (quadPairPoly_eval_node_nonneg_of_succ hjk r) (sq_nonneg _))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero
    set s : Finset (Fin n) := (Finset.univ.erase j).erase k
    have hs_card : s.card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk_ne.symm, Finset.mem_univ k⟩),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      omega
    have hb_roots : ∀ r ∈ s, b.eval (laguerreNode n r) = 0 := by
      intro r hr
      have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
      have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hr_eq := hterm_zero r (Finset.mem_univ r)
      have hw_ne : gaussLaguerreWeight n r ≠ 0 := (gaussLaguerreWeight_pos (by omega) r).ne'
      have hR_ne : (quadPairPoly n j k).eval (laguerreNode n r) ≠ 0 :=
        (quadPairPoly_eval_node_pos_of_succ hjk hrj hrk).ne'
      have hsq0 : (b.eval (laguerreNode n r)) ^ 2 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hr_eq).resolve_left hw_ne)).resolve_left hR_ne
      exact sq_eq_zero_iff.mp hsq0
    rcases lt_or_eq_of_le hb with hlt | heq
    · have hdeg_lt : b.degree < s.card := by
        rw [hs_card]
        exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
      have hb_zero : b = 0 := by
        rw [Lagrange.eq_interpolate (injective_laguerreNode n).injOn hdeg_lt,
          Lagrange.interpolate_apply]
        exact Finset.sum_eq_zero fun r hr ↦ by rw [hb_roots r hr, Polynomial.C_0, zero_mul]
      exact absurd hb_zero hb0
    · have hlc_ne : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
      have hb_eq_nodal : b = Polynomial.C b.leadingCoeff * Lagrange.nodal s (laguerreNode n) := by
        refine Polynomial.eq_of_degree_le_of_eval_index_eq s
          (injective_laguerreNode n).injOn ?_ ?_ ?_ ?_
        · rw [hs_card]
          exact Polynomial.degree_le_of_natDegree_le hb
        · rw [Polynomial.degree_eq_natDegree hb0, heq, ← hs_card,
            Polynomial.degree_C_mul hlc_ne, Lagrange.degree_nodal]
        · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            Lagrange.nodal_monic.leadingCoeff, mul_one]
        · intro r hr
          rw [hb_roots r hr, Polynomial.eval_mul, Lagrange.eval_nodal_at_node hr, mul_zero]
      set c : ℝ := (-1 : ℝ) ^ n * (n ! : ℝ)
      have hc : c ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      refine ⟨b.leadingCoeff * c, ?_⟩
      rw [deletedPairPoly_eq_C_mul_nodal hjk_ne, ← mul_assoc, ← Polynomial.C_mul,
        mul_assoc b.leadingCoeff c c⁻¹, mul_inv_cancel₀ hc, mul_one, ← hb_eq_nodal]
  · rintro ⟨C, rfl⟩
    exact shiftedQuadForm_C_mul_deletedPairPoly hn hjk_ne C

/-- **Nullspace characterization on `P_{n-1}`**: in the adjacent case `(k : ℕ) = (j : ℕ) + 1`,
a polynomial `b ∈ P_{n-1}` satisfies `shiftedQuadForm n j k b = 0` if and only if
`b = Polynomial.C C * deletedPairPoly n j k` for some `C : ℝ`. -/
theorem adjacent_node_nullspace_sub_one {n : ℕ} (hn : 2 ≤ n) {j k : Fin n}
    (hjk : (k : ℕ) = (j : ℕ) + 1) {b : ℝ[X]} (hb : b.natDegree ≤ n - 1) :
    shiftedQuadForm n j k b = 0 ↔ ∃ C : ℝ, b = Polynomial.C C * deletedPairPoly n j k := by
  have hjk_ne : j ≠ k := fun h ↦ by omega
  constructor
  · intro hzero
    have hquad := hzero
    rw [shiftedQuadForm_eq_sum_add (by omega) j k hb] at hquad
    have hsum_nn : 0 ≤ ∑ r : Fin n, gaussLaguerreWeight n r *
        ((quadPairPoly n j k).eval (laguerreNode n r) * (b.eval (laguerreNode n r)) ^ 2) :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (gaussLaguerreWeight_pos (by omega) r).le
        (mul_nonneg (quadPairPoly_eval_node_nonneg_of_succ hjk r) (sq_nonneg _))
    have hrem_nn : 0 ≤ (n ! : ℝ) ^ 2 * (b.coeff (n - 1)) ^ 2 := by positivity
    have hrem_zero : (n ! : ℝ) ^ 2 * (b.coeff (n - 1)) ^ 2 = 0 := by linarith
    have hfac_ne : (n ! : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    have hcoeff_zero : b.coeff (n - 1) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hrem_zero).resolve_left hfac_ne)
    have hb2 : b.natDegree ≤ n - 2 := by
      by_cases hb0 : b = 0
      · subst hb0
        simp
      · have hne_deg : b.natDegree ≠ n - 1 := by
          intro heq
          have hlc : b.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hcoeff_zero]
          exact Polynomial.leadingCoeff_ne_zero.mpr hb0 hlc
        omega
    exact (adjacent_node_nullspace_sub_two hn hjk hb2).mp hzero
  · rintro ⟨C, rfl⟩
    exact shiftedQuadForm_C_mul_deletedPairPoly hn hjk_ne C

/-! ### Section 3: Exact Moments and Objective of Deleted-Pair Quotients -/

private lemma gaussLaguerreWeight_mul_eval_deletedPairPoly_left_sq {n : ℕ} (hn : 2 ≤ n)
    {j k : Fin n} (hjk : j ≠ k) :
    gaussLaguerreWeight n j * ((deletedPairPoly n j k).eval (laguerreNode n j)) ^ 2 =
      1 / (laguerreNode n j * (laguerreNode n k - laguerreNode n j) ^ 2) := by
  rw [gaussLaguerreWeight_eq (by omega) j, eval_deletedPairPoly_left hjk]
  have hx_ne : laguerreNode n j ≠ 0 := (laguerreNode_pos n j).ne'
  have hd_ne : (Polynomial.genLaguerre ℝ 0 n).derivative.eval (laguerreNode n j) ≠ 0 :=
    derivative_laguerre_at_node_ne_zero j
  have hsub_ne : laguerreNode n k - laguerreNode n j ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ hjk (injective_laguerreNode n heq.symm))
  have hsub_ne' : laguerreNode n j - laguerreNode n k ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ hjk (injective_laguerreNode n heq))
  field_simp
  ring

private lemma momentFunctional_deletedPairPoly_of_le_two {n : ℕ} (hn : 2 ≤ n) {j k : Fin n}
    (hjk : j < k) {m : ℕ} (hm : m ≤ 2) :
    momentFunctional m (deletedPairPoly n j k) =
      (laguerreNode n j) ^ m /
          (laguerreNode n j * (laguerreNode n k - laguerreNode n j) ^ 2) +
        (laguerreNode n k) ^ m /
          (laguerreNode n k * (laguerreNode n k - laguerreNode n j) ^ 2) := by
  set a := deletedPairPoly n j k
  have hjk_ne : j ≠ k := hjk.ne
  have hp_deg : (Polynomial.X ^ m * a ^ 2).natDegree ≤ 2 * n - 1 := by
    calc
      (Polynomial.X ^ m * a ^ 2).natDegree
          ≤ (Polynomial.X ^ m : ℝ[X]).natDegree + (a ^ 2).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ m + 2 * a.natDegree := by
        rw [Polynomial.natDegree_X_pow]
        exact Nat.add_le_add_left Polynomial.natDegree_pow_le m
      _ ≤ 2 * n - 1 := by
        rw [natDegree_deletedPairPoly hn hjk_ne]
        omega
  have hint_eq : momentFunctional m a =
      ∫ t in Set.Ioi (0 : ℝ), (Polynomial.X ^ m * a ^ 2).eval t * Real.exp (-t) := by
    rw [momentFunctional_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [hint_eq, gaussLaguerre_exact (by omega) hp_deg]
  have hsum : ∑ r : Fin n, gaussLaguerreWeight n r *
      (Polynomial.X ^ m * a ^ 2).eval (laguerreNode n r) =
      gaussLaguerreWeight n j * ((laguerreNode n j) ^ m * (a.eval (laguerreNode n j)) ^ 2) +
        gaussLaguerreWeight n k * ((laguerreNode n k) ^ m * (a.eval (laguerreNode n k)) ^ 2) := by
    rw [Finset.sum_eq_add j k hjk_ne]
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    · intro r _ hr
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      rw [eval_deletedPairPoly_of_ne hjk_ne hr.1 hr.2, zero_pow two_ne_zero, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [hsum]
  have hwj := gaussLaguerreWeight_mul_eval_deletedPairPoly_left_sq hn hjk_ne
  have hwk : gaussLaguerreWeight n k * (a.eval (laguerreNode n k)) ^ 2 =
      1 / (laguerreNode n k * (laguerreNode n k - laguerreNode n j) ^ 2) := by
    have hcomm := gaussLaguerreWeight_mul_eval_deletedPairPoly_left_sq hn hjk_ne.symm
    rw [← deletedPairPoly_comm n j k] at hcomm
    convert hcomm using 2
    ring
  calc
    gaussLaguerreWeight n j * ((laguerreNode n j) ^ m * (a.eval (laguerreNode n j)) ^ 2) +
        gaussLaguerreWeight n k * ((laguerreNode n k) ^ m * (a.eval (laguerreNode n k)) ^ 2)
      = (laguerreNode n j) ^ m * (gaussLaguerreWeight n j * (a.eval (laguerreNode n j)) ^ 2) +
          (laguerreNode n k) ^ m * (gaussLaguerreWeight n k * (a.eval (laguerreNode n k)) ^ 2) := by
        ring
    _ = (laguerreNode n j) ^ m *
          (1 / (laguerreNode n j * (laguerreNode n k - laguerreNode n j) ^ 2)) +
          (laguerreNode n k) ^ m *
          (1 / (laguerreNode n k * (laguerreNode n k - laguerreNode n j) ^ 2)) := by
        rw [hwj, hwk]
    _ = (laguerreNode n j) ^ m /
          (laguerreNode n j * (laguerreNode n k - laguerreNode n j) ^ 2) +
          (laguerreNode n k) ^ m /
          (laguerreNode n k * (laguerreNode n k - laguerreNode n j) ^ 2) := by
        ring

/-- Zeroth moment `Q_0(a_n) = (x + y) / (x * y * (y - x)^2)` for deleting two Laguerre zeros
`x < y`. -/
theorem momentFunctional_zero_deletedPairPoly {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j < k) :
    momentFunctional 0 (deletedPairPoly n j k) =
      (laguerreNode n j + laguerreNode n k) /
        (laguerreNode n j * laguerreNode n k * (laguerreNode n k - laguerreNode n j) ^ 2) := by
  rw [momentFunctional_deletedPairPoly_of_le_two hn hjk (by decide)]
  have hx_ne : laguerreNode n j ≠ 0 := (laguerreNode_pos n j).ne'
  have hy_ne : laguerreNode n k ≠ 0 := (laguerreNode_pos n k).ne'
  have hsub_ne : laguerreNode n k - laguerreNode n j ≠ 0 :=
    sub_ne_zero.mpr (strictMono_laguerreNode n hjk).ne'
  simp only [pow_zero]
  field_simp
  ring

/-- First moment `Q_1(a_n) = 2 / (y - x)^2` for deleting two Laguerre zeros `x < y`. -/
theorem momentFunctional_one_deletedPairPoly {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j < k) :
    momentFunctional 1 (deletedPairPoly n j k) =
      2 / (laguerreNode n k - laguerreNode n j) ^ 2 := by
  rw [momentFunctional_deletedPairPoly_of_le_two hn hjk (by decide)]
  have hx_ne : laguerreNode n j ≠ 0 := (laguerreNode_pos n j).ne'
  have hy_ne : laguerreNode n k ≠ 0 := (laguerreNode_pos n k).ne'
  have hsub_ne : laguerreNode n k - laguerreNode n j ≠ 0 :=
    sub_ne_zero.mpr (strictMono_laguerreNode n hjk).ne'
  simp only [pow_one]
  field_simp
  ring

/-- Second moment `Q_2(a_n) = (x + y) / (y - x)^2` for deleting two Laguerre zeros `x < y`. -/
theorem momentFunctional_two_deletedPairPoly {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j < k) :
    momentFunctional 2 (deletedPairPoly n j k) =
      (laguerreNode n j + laguerreNode n k) / (laguerreNode n k - laguerreNode n j) ^ 2 := by
  rw [momentFunctional_deletedPairPoly_of_le_two hn hjk le_rfl]
  have hx_ne : laguerreNode n j ≠ 0 := (laguerreNode_pos n j).ne'
  have hy_ne : laguerreNode n k ≠ 0 := (laguerreNode_pos n k).ne'
  have hsub_ne : laguerreNode n k - laguerreNode n j ≠ 0 :=
    sub_ne_zero.mpr (strictMono_laguerreNode n hjk).ne'
  field_simp

/-- Centering rate `Q_1(a_n) / Q_0(a_n) = 2 * x * y / (x + y)` for deleting two Laguerre zeros
`x < y`. -/
theorem centerRate_deletedPairPoly {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j < k) :
    centerRate (deletedPairPoly n j k) =
      2 * laguerreNode n j * laguerreNode n k / (laguerreNode n j + laguerreNode n k) := by
  rw [centerRate_def, momentFunctional_one_deletedPairPoly hn hjk,
    momentFunctional_zero_deletedPairPoly hn hjk]
  have hx_ne : laguerreNode n j ≠ 0 := (laguerreNode_pos n j).ne'
  have hy_ne : laguerreNode n k ≠ 0 := (laguerreNode_pos n k).ne'
  have hsum_ne : laguerreNode n j + laguerreNode n k ≠ 0 :=
    (add_pos (laguerreNode_pos n j) (laguerreNode_pos n k)).ne'
  have hsub_ne : laguerreNode n k - laguerreNode n j ≠ 0 :=
    sub_ne_zero.mpr (strictMono_laguerreNode n hjk).ne'
  field_simp

/-- Ratio `Q_2(a_n) / Q_1(a_n) = (x + y) / 2` for deleting two Laguerre zeros `x < y`. -/
theorem momentFunctional_two_div_one_deletedPairPoly {n : ℕ} (hn : 2 ≤ n) {j k : Fin n}
    (hjk : j < k) :
    momentFunctional 2 (deletedPairPoly n j k) / momentFunctional 1 (deletedPairPoly n j k) =
      (laguerreNode n j + laguerreNode n k) / 2 := by
  rw [momentFunctional_two_deletedPairPoly hn hjk, momentFunctional_one_deletedPairPoly hn hjk]
  have hsub_ne : laguerreNode n k - laguerreNode n j ≠ 0 :=
    sub_ne_zero.mpr (strictMono_laguerreNode n hjk).ne'
  field_simp

/-- Squared coefficient of variation `V(a_n) = (y - x)^2 / (4 * x * y)` for deleting two
Laguerre zeros `x < y`. -/
theorem scvObj_deletedPairPoly {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j < k) :
    scvObj (deletedPairPoly n j k) =
      (laguerreNode n k - laguerreNode n j) ^ 2 / (4 * laguerreNode n j * laguerreNode n k) := by
  rw [scvObj_def, momentFunctional_zero_deletedPairPoly hn hjk,
    momentFunctional_one_deletedPairPoly hn hjk, momentFunctional_two_deletedPairPoly hn hjk]
  have hx_ne : laguerreNode n j ≠ 0 := (laguerreNode_pos n j).ne'
  have hy_ne : laguerreNode n k ≠ 0 := (laguerreNode_pos n k).ne'
  have hsub_ne : laguerreNode n k - laguerreNode n j ≠ 0 :=
    sub_ne_zero.mpr (strictMono_laguerreNode n hjk).ne'
  field_simp
  ring

/-- Relative variance objective `ρ(a_n) = (y - x)^2 / (x + y)^2` for deleting two Laguerre zeros
`x < y`. -/
theorem rhoObj_deletedPairPoly {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j < k) :
    rhoObj (deletedPairPoly n j k) =
      (laguerreNode n k - laguerreNode n j) ^ 2 /
        (laguerreNode n j + laguerreNode n k) ^ 2 := by
  rw [rhoObj_eq_scvObj_div (deletedPairPoly_ne_zero hjk.ne), scvObj_deletedPairPoly hn hjk]
  have hx : 0 < laguerreNode n j := laguerreNode_pos n j
  have hy : 0 < laguerreNode n k := laguerreNode_pos n k
  have hx_ne : laguerreNode n j ≠ 0 := hx.ne'
  have hy_ne : laguerreNode n k ≠ 0 := hy.ne'
  have hsum_ne : laguerreNode n j + laguerreNode n k ≠ 0 := (add_pos hx hy).ne'
  have hden_ne : 1 + (laguerreNode n k - laguerreNode n j) ^ 2 /
      (4 * laguerreNode n j * laguerreNode n k) ≠ 0 := by positivity
  field_simp
  ring

/-- Non-vacuity witness at `n = 2`: deleting the two adjacent zeros `2 - √2` and `2 + √2` of
`L_2` yields a constant quotient polynomial with `centerRate = 1` and `scvObj = 1`. -/
theorem deletedPairPoly_witness_two :
    let j : Fin 2 := ⟨0, by decide⟩
    let k : Fin 2 := ⟨1, by decide⟩
    (k : ℕ) = (j : ℕ) + 1 ∧
      centerRate (deletedPairPoly 2 j k) = 1 ∧
      scvObj (deletedPairPoly 2 j k) = 1 := by
  intro j k
  have hadj : (k : ℕ) = (j : ℕ) + 1 := rfl
  have hjk : j < k := Fin.mk_lt_mk.mpr (by decide)
  have hjk_ne : j ≠ k := hjk.ne
  have hdeg : (deletedPairPoly 2 j k).natDegree = 0 :=
    natDegree_deletedPairPoly le_rfl hjk_ne
  set c := (deletedPairPoly 2 j k).coeff 0
  have hc_eq : deletedPairPoly 2 j k = Polynomial.C c :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, Polynomial.C_0] at hc_eq
    exact deletedPairPoly_ne_zero hjk_ne hc_eq
  refine ⟨hadj, ?_, ?_⟩
  · rw [hc_eq]
    exact centerRate_C_const hc_ne
  · rw [hc_eq]
    exact scvObj_C_const hc_ne

end Papers.arxiv_2608_29143
