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

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Papers.arxiv_2608_29143.Variational

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Laguerre Reduction, Damping-Rate Stationarity, and One-Mode Rigidity

Formalization under standard Lean axioms of the Laguerre expansion, two-mode Laguerre
reduction, exponential damping-rate dilation invariance, joint minimization, damping-rate
scale stationarity, one-mode Laguerre rigidity, and Laguerre zero-deletion factorization from
Battagliola and Peralta, *Least Variability in a Polynomial-Square Class of Rational Kernels*
(`arXiv:2608.29143`).

## Main declarations

* `Papers.arxiv_2608_29143.laguerreInner`,
  `Papers.arxiv_2608_29143.laguerreInner_self_pos`,
  `Papers.arxiv_2608_29143.laguerreInner_genLaguerre`,
  `Papers.arxiv_2608_29143.poly_eq_sum_genLaguerre`,
  `Papers.arxiv_2608_29143.laguerre_reduction`,
  `Papers.arxiv_2608_29143.laguerre_reduction_unique`: exponential-weight inner product
  `⟨p, q⟩ = ∫_0^∞ p(t) q(t) e^{-t} dt`, full classical Laguerre expansion, and unique two-mode
  decomposition in `P_{m+2} ∩ P_m^⊥`.
* `Papers.arxiv_2608_29143.dampedJointQuotient`,
  `Papers.arxiv_2608_29143.dilatePoly`,
  `Papers.arxiv_2608_29143.dampedJointQuotient_eq_one`,
  `Papers.arxiv_2608_29143.closedOptRho_eq_sInf_dampedJointQuotient`,
  `Papers.arxiv_2608_29143.isMin_dampedJointQuotient_of_closedOptimizer`,
  `Papers.arxiv_2608_29143.scale_stationarity_of_optimizer`,
  `Papers.arxiv_2608_29143.scale_stationarity_inner_of_optimizer`: damping-rate functional
  `J_{β,μ}(a)`, dilation scaling `J_{β,μ}(a) = J_{1,βμ}(a(·/β))`, joint minimization over
  `(β, μ, a)`, and damping-rate stationarity `∫_0^∞ t R_*(t) a_*(t)^2 e^{-t} dt = 0`.
* `Papers.arxiv_2608_29143.one_mode_laguerre_rigidity`,
  `Papers.arxiv_2608_29143.one_mode_laguerre_rigidity_disjoint`,
  `Papers.arxiv_2608_29143.one_mode_laguerre_rigidity_natDegree`,
  `Papers.arxiv_2608_29143.one_mode_laguerre_rigidity_of_optimizer`,
  `Papers.arxiv_2608_29143.exists_rigid_closedOptimizer`: one-mode Laguerre rigidity forcing
  `deg(a_*) ∈ {m - 1, m}` and reducing `R_* a_*` to a nonzero scalar multiple of `L_{m+1}`
  (when `deg(a_*) = m - 1`) or `L_{m+2}` (when `deg(a_*) = m`).
* `Papers.arxiv_2608_29143.lossLeftRoot`,
  `Papers.arxiv_2608_29143.lossRightRoot`,
  `Papers.arxiv_2608_29143.lossPoly_eq_X_sub_mul`,
  `Papers.arxiv_2608_29143.laguerre_deletion_of_rigidity`,
  `Papers.arxiv_2608_29143.laguerre_deletion_of_optimizer`,
  `Papers.arxiv_2608_29143.optCenter_eq_lossRoots`,
  `Papers.arxiv_2608_29143.rhoObj_eq_lossRoots`,
  `Papers.arxiv_2608_29143.scvObj_eq_lossRoots`: positive simple roots `0 < x < y` of `R_*`,
  Laguerre zero-deletion representation `a_*(t) = c L_n(t) / ((t - x)(t - y))`, and root
  formulas for `μ_*`, `ρ_*`, and `V(a_*)`.

## Source correspondence

Corresponds to Section 4 (, lines 912--1130) of
`main-square-class_CME.tex` (`arXiv:2608.29143`):
* `\eqref{lag:eq:q-expansion}` and  (`\eqref{lag:eq:two-modes}`):
  `laguerreInner`, `poly_eq_sum_genLaguerre`, `laguerre_reduction`, `laguerre_reduction_unique`.
*  and : `dampedJointQuotient`,
  `dilatePoly`, `dilatePolyEquiv`, `dampedJointQuotient_eq_one`,
  `closedOptRho_eq_sInf_dampedJointQuotient`, `isMin_dampedJointQuotient_of_closedOptimizer`.
* `\eqref{rig:eq:scale-stationarity}` and `\eqref{rig:eq:scale-inner-product}`:
  `scale_stationarity_of_optimizer`, `scale_stationarity_inner_of_optimizer`.
*  and :
  `laguerreInner_X_mul_genLaguerre_succ`, `one_mode_laguerre_rigidity`,
  `one_mode_laguerre_rigidity_disjoint`, `one_mode_laguerre_rigidity_of_optimizer`.
* `\eqref{rig:eq:R-roots}`, , and `\eqref{rig:eq:scv-roots}`:
  `lossLeftRoot`, `lossRightRoot`, `lossPoly_eq_X_sub_mul`, `laguerre_deletion_of_rigidity`,
  `laguerre_deletion_of_optimizer`, `optCenter_eq_lossRoots`, `rhoObj_eq_lossRoots`,
  `scvObj_eq_lossRoots`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2608_29143

/-! ### Section 1: Weighted Inner Product, Laguerre Expansion, and Laguerre Reduction -/

/-- Weighted inner product `⟨p, q⟩ = ∫_0^∞ p(t) q(t) e^{-t} dt` on `ℝ[X]`. -/
def laguerreInner (p q : ℝ[X]) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), p.eval t * q.eval t * Real.exp (-t)

theorem laguerreInner_def (p q : ℝ[X]) :
    laguerreInner p q = ∫ t in Set.Ioi (0 : ℝ), p.eval t * q.eval t * Real.exp (-t) :=
  rfl

/-- Symmetry `⟨p, q⟩ = ⟨q, p⟩` of the Laguerre inner product. -/
theorem laguerreInner_comm (p q : ℝ[X]) : laguerreInner p q = laguerreInner q p := by
  rw [laguerreInner_def, laguerreInner_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-b * t)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-x)) (Set.Ioi 0) := by
    have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (a := (n : ℝ) + 1) (r := 1) (by positivity) one_pos
    refine h.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [one_mul, add_sub_cancel_right, Real.rpow_natCast]
  have h2 : IntegrableOn (fun t : ℝ ↦ (b * t) ^ n * Real.exp (-(b * t))) (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ x ^ n * Real.exp (-x)) 0 hb, mul_zero]
    exact h1
  refine IntegrableOn.congr_fun (h2.const_mul (b ^ n)⁻¹) (fun t _ ↦ ?_) measurableSet_Ioi
  rw [mul_pow, neg_mul]
  have hb_ne : b ^ n ≠ 0 := (pow_pos hb n).ne'
  field_simp

private lemma integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-b * t) =
      (n ! : ℝ) * b ^ (-(n : ℤ) - 1) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n : ℝ)) (b := b)
    one_pos hn hb
  have heq : ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-b * t) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (n : ℝ) * Real.exp (-b * t ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (_ : 0 < t) ↦ ?_
    rw [Real.rpow_one, Real.rpow_natCast]
  rw [heq, h]
  have harg1 : (-((n : ℝ) + 1) / 1) = -((n + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  have harg2 : (((n : ℝ) + 1) / 1) = ((n : ℝ) + 1) := by ring
  have hzpow : b ^ (-(n : ℤ) - 1) = (b ^ (n + 1))⁻¹ := by
    rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [harg1, harg2, Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le, Real.rpow_natCast, hzpow]
  ring

private def polyExpLaplace (p : ℝ[X]) (beta : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (k ! : ℝ) * beta ^ (-(k : ℤ) - 1)

private lemma integrableOn_poly_mul_exp_neg_mul (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ p.eval t * Real.exp (-b * t)) (Set.Ioi 0) := by
  have heq : (fun t : ℝ ↦ p.eval t * Real.exp (-b * t)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * (t ^ k * Real.exp (-b * t)) := by
    ext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [heq]
  exact integrable_finsetSum (Finset.range (p.natDegree + 1)) fun k _ ↦
    (integrableOn_pow_mul_exp_neg_mul_Ioi k hb).const_mul (p.coeff k)

private lemma integral_poly_mul_exp_neg_mul (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), p.eval t * Real.exp (-b * t) = polyExpLaplace p b := by
  have heq : (fun t : ℝ ↦ p.eval t * Real.exp (-b * t)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * (t ^ k * Real.exp (-b * t)) := by
    ext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [heq, integral_finsetSum (Finset.range (p.natDegree + 1)) fun k _ ↦
    (integrableOn_pow_mul_exp_neg_mul_Ioi k hb).const_mul (p.coeff k), polyExpLaplace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi k hb, mul_assoc]

private lemma integrableOn_poly_mul_exp_neg (p q : ℝ[X]) :
    IntegrableOn (fun t : ℝ ↦ p.eval t * q.eval t * Real.exp (-t)) (Set.Ioi 0) := by
  have heq : (fun t : ℝ ↦ p.eval t * q.eval t * Real.exp (-t)) =
      fun t : ℝ ↦ (p * q).eval t * Real.exp (-1 * t) := by
    ext t
    simp only [Polynomial.eval_mul, neg_one_mul]
  rw [heq]
  exact integrableOn_poly_mul_exp_neg_mul (p * q) one_pos

@[simp]
theorem laguerreInner_zero_left (q : ℝ[X]) : laguerreInner 0 q = 0 := by
  rw [laguerreInner_def]
  simp

@[simp]
theorem laguerreInner_zero_right (p : ℝ[X]) : laguerreInner p 0 = 0 := by
  rw [laguerreInner_def]
  simp

theorem laguerreInner_add_left (p₁ p₂ q : ℝ[X]) :
    laguerreInner (p₁ + p₂) q = laguerreInner p₁ q + laguerreInner p₂ q := by
  rw [laguerreInner_def, laguerreInner_def, laguerreInner_def,
    ← integral_add (integrableOn_poly_mul_exp_neg p₁ q) (integrableOn_poly_mul_exp_neg p₂ q)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Polynomial.eval_add]
  ring

theorem laguerreInner_add_right (p q₁ q₂ : ℝ[X]) :
    laguerreInner p (q₁ + q₂) = laguerreInner p q₁ + laguerreInner p q₂ := by
  rw [laguerreInner_comm p (q₁ + q₂), laguerreInner_add_left, laguerreInner_comm q₁ p,
    laguerreInner_comm q₂ p]

theorem laguerreInner_sub_left (p₁ p₂ q : ℝ[X]) :
    laguerreInner (p₁ - p₂) q = laguerreInner p₁ q - laguerreInner p₂ q := by
  rw [laguerreInner_def, laguerreInner_def, laguerreInner_def,
    ← integral_sub (integrableOn_poly_mul_exp_neg p₁ q) (integrableOn_poly_mul_exp_neg p₂ q)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Polynomial.eval_sub]
  ring

theorem laguerreInner_sub_right (p q₁ q₂ : ℝ[X]) :
    laguerreInner p (q₁ - q₂) = laguerreInner p q₁ - laguerreInner p q₂ := by
  rw [laguerreInner_comm p (q₁ - q₂), laguerreInner_sub_left, laguerreInner_comm q₁ p,
    laguerreInner_comm q₂ p]

theorem laguerreInner_smul_left (c : ℝ) (p q : ℝ[X]) :
    laguerreInner (c • p) q = c * laguerreInner p q := by
  rw [laguerreInner_def, laguerreInner_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Polynomial.eval_smul, smul_eq_mul]
  ring

theorem laguerreInner_C_mul_left (c : ℝ) (p q : ℝ[X]) :
    laguerreInner (Polynomial.C c * p) q = c * laguerreInner p q := by
  rw [← Polynomial.smul_eq_C_mul, laguerreInner_smul_left]

theorem laguerreInner_smul_right (c : ℝ) (p q : ℝ[X]) :
    laguerreInner p (c • q) = c * laguerreInner p q := by
  rw [laguerreInner_comm, laguerreInner_smul_left, laguerreInner_comm]

theorem laguerreInner_C_mul_right (c : ℝ) (p q : ℝ[X]) :
    laguerreInner p (Polynomial.C c * q) = c * laguerreInner p q := by
  rw [← Polynomial.smul_eq_C_mul, laguerreInner_smul_right]

theorem laguerreInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) :
    laguerreInner (∑ i ∈ s, f i) q = ∑ i ∈ s, laguerreInner (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, laguerreInner_add_left, ih]

theorem laguerreInner_sum_right {ι : Type*} (p : ℝ[X]) (s : Finset ι) (f : ι → ℝ[X]) :
    laguerreInner p (∑ i ∈ s, f i) = ∑ i ∈ s, laguerreInner p (f i) := by
  rw [laguerreInner_comm, laguerreInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ laguerreInner_comm _ _

/-- Self-inner product `⟨p, p⟩ = Q_0(p)` equals the zeroth moment functional. -/
theorem laguerreInner_self_eq_momentFunctional (p : ℝ[X]) :
    laguerreInner p p = momentFunctional 0 p := by
  rw [laguerreInner_def, momentFunctional_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [pow_zero, one_mul, sq]
  ring

/-- Nonnegativity `0 ≤ ⟨p, p⟩` of the Laguerre inner product. -/
theorem laguerreInner_self_nonneg (p : ℝ[X]) : 0 ≤ laguerreInner p p := by
  rw [laguerreInner_self_eq_momentFunctional]
  exact momentFunctional_nonneg 0 p

/-- Strict positivity `0 < ⟨p, p⟩` for every nonzero polynomial `p : ℝ[X]`. -/
theorem laguerreInner_self_pos {p : ℝ[X]} (hp : p ≠ 0) : 0 < laguerreInner p p := by
  rw [laguerreInner_self_eq_momentFunctional]
  exact momentFunctional_pos hp 0

/-- Positive-definiteness equivalence `⟨p, p⟩ = 0 ↔ p = 0`. -/
theorem laguerreInner_self_eq_zero_iff (p : ℝ[X]) : laguerreInner p p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    by_contra hp_ne
    exact (laguerreInner_self_pos hp_ne).ne' hp
  · rintro rfl
    exact laguerreInner_zero_left 0

/-- Orthonormality `⟨L_j, L_k⟩ = δ_{jk}` of the classical Laguerre polynomials `L_n = L_n^{(0)}`. -/
theorem laguerreInner_genLaguerre (j k : ℕ) :
    laguerreInner (Polynomial.genLaguerre ℝ 0 j) (Polynomial.genLaguerre ℝ 0 k) =
      if j = k then 1 else 0 := by
  have h := Polynomial.integral_genLaguerre_mul (by norm_num : (-1 : ℝ) < 0) j k
  have heq : laguerreInner (Polynomial.genLaguerre ℝ 0 j) (Polynomial.genLaguerre ℝ 0 k) =
      ∫ x in Set.Ioi (0 : ℝ),
        (Polynomial.genLaguerre ℝ 0 j).eval x * (Polynomial.genLaguerre ℝ 0 k).eval x *
          (x ^ (0 : ℝ) * Real.exp (-x)) := by
    rw [laguerreInner_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.rpow_zero, one_mul]
  rw [heq, h]
  split_ifs with hjk
  · subst hjk
    have hG : Real.Gamma (0 + (j : ℝ) + 1) = (j ! : ℝ) := by
      rw [show (0 : ℝ) + (j : ℝ) + 1 = (j : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
    rw [hG, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  · rfl

/-- Any polynomial `p` of degree strictly less than `n` satisfies `⟨p, L_n⟩ = 0`. -/
theorem laguerreInner_poly_genLaguerre_eq_zero {p : ℝ[X]} {n : ℕ} (hp : p.natDegree < n) :
    laguerreInner p (Polynomial.genLaguerre ℝ 0 n) = 0 := by
  have h := Polynomial.integral_poly_mul_genLaguerre_eq_zero (by norm_num : (-1 : ℝ) < 0) hp
  rw [laguerreInner_def]
  refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans h
  rw [Real.rpow_zero, one_mul]

/-- Any polynomial `p` of degree strictly less than `n` satisfies `⟨L_n, p⟩ = 0`. -/
theorem laguerreInner_genLaguerre_poly_eq_zero {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < n) :
    laguerreInner (Polynomial.genLaguerre ℝ 0 n) p = 0 := by
  rw [laguerreInner_comm]
  exact laguerreInner_poly_genLaguerre_eq_zero hp

private lemma natDegree_sub_leading_le {p q : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n + 1)
    (hq_deg : q.natDegree = n + 1) (hq_ne : q ≠ 0) :
    (p - Polynomial.C (p.coeff (n + 1) / q.leadingCoeff) * q).natDegree ≤ n := by
  set r := p - Polynomial.C (p.coeff (n + 1) / q.leadingCoeff) * q
  rcases eq_or_ne r 0 with hr0 | hrne
  · simp [hr0]
  have hle : r.natDegree ≤ n + 1 :=
    (Polynomial.natDegree_sub_le_of_le hp
      ((Polynomial.natDegree_C_mul_le _ q).trans hq_deg.le)).trans_eq (max_self (n + 1))
  have hcoeff : r.coeff (n + 1) = 0 := by
    simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hqlc : q.coeff (n + 1) = q.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hq_deg]
    rw [hqlc, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hq_ne), sub_self]
  refine Nat.le_of_lt_succ (lt_of_le_of_ne hle fun heq ↦ ?_)
  exact Polynomial.leadingCoeff_ne_zero.mpr hrne
    (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff)

/-- Full classical Laguerre expansion: every polynomial `q` of degree at most `N` expands as
`q = ∑_{k=0}^N ⟨q, L_k⟩ L_k`. -/
theorem poly_eq_sum_genLaguerre {N : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ N) :
    q = ∑ k ∈ Finset.range (N + 1),
      Polynomial.C (laguerreInner q (Polynomial.genLaguerre ℝ 0 k)) *
        Polynomial.genLaguerre ℝ 0 k := by
  induction N generalizing q with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Polynomial.genLaguerre_zero]
    have hq_eq : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero hq
    have hinner : laguerreInner q 1 = q.coeff 0 := by
      nth_rw 1 [hq_eq]
      rw [← mul_one (Polynomial.C (q.coeff 0)), laguerreInner_C_mul_left]
      have h1 : laguerreInner (1 : ℝ[X]) (1 : ℝ[X]) = 1 := by
        simpa using laguerreInner_genLaguerre 0 0
      rw [h1, mul_one]
    rw [hinner, mul_one]
    exact hq_eq
  | succ N ih =>
    let L : ℝ[X] := Polynomial.genLaguerre ℝ 0 (N + 1)
    have hL_deg : L.natDegree = N + 1 := Polynomial.natDegree_genLaguerre ℝ 0 (N + 1)
    have hL_ne : L ≠ 0 := Polynomial.genLaguerre_ne_zero ℝ 0 (N + 1)
    set c : ℝ := q.coeff (N + 1) / L.leadingCoeff
    set r : ℝ[X] := q - Polynomial.C c * L
    have hr_deg : r.natDegree ≤ N := natDegree_sub_leading_le hq hL_deg hL_ne
    have hq_eq : q = r + Polynomial.C c * L := by
      simp only [r, sub_add_cancel]
    have hc_eq : laguerreInner q L = c := by
      nth_rw 1 [hq_eq]
      rw [laguerreInner_add_left, laguerreInner_C_mul_left,
        laguerreInner_poly_genLaguerre_eq_zero (Nat.lt_succ_of_le hr_deg), zero_add]
      have hLL : laguerreInner L L = 1 := by
        simp [L, laguerreInner_genLaguerre]
      rw [hLL, mul_one]
    have hr_sum := ih hr_deg
    have hcoeff_congr : ∀ k ∈ Finset.range (N + 1),
        Polynomial.C (laguerreInner r (Polynomial.genLaguerre ℝ 0 k)) *
          Polynomial.genLaguerre ℝ 0 k =
        Polynomial.C (laguerreInner q (Polynomial.genLaguerre ℝ 0 k)) *
          Polynomial.genLaguerre ℝ 0 k := by
      intro k hk
      have hk_ne : N + 1 ≠ k := by
        have := Finset.mem_range.mp hk
        omega
      have hLk : laguerreInner L (Polynomial.genLaguerre ℝ 0 k) = 0 := by
        simp [L, laguerreInner_genLaguerre, hk_ne]
      have hir : laguerreInner r (Polynomial.genLaguerre ℝ 0 k) =
          laguerreInner q (Polynomial.genLaguerre ℝ 0 k) := by
        rw [hq_eq, laguerreInner_add_left, laguerreInner_C_mul_left, hLk, mul_zero, add_zero]
      rw [hir]
    rw [Finset.sum_congr rfl hcoeff_congr] at hr_sum
    rw [Finset.sum_range_succ, ← hr_sum, hc_eq]
    exact hq_eq

/-- Uniqueness of expansion coefficients in the classical Laguerre basis. -/
theorem laguerre_expansion_coeff_eq {N : ℕ} (c : ℕ → ℝ) {j : ℕ} (hj : j ≤ N) :
    laguerreInner
      (∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.genLaguerre ℝ 0 k)
      (Polynomial.genLaguerre ℝ 0 j) = c j := by
  rw [laguerreInner_sum_left]
  simp_rw [laguerreInner_C_mul_left, laguerreInner_genLaguerre, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range (N + 1)) j fun k ↦ c k]
  exact ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Membership in `laguerreOrthogonalSubspace m` expressed via `laguerreInner`. -/
theorem mem_laguerreOrthogonalSubspace_iff_laguerreInner (m : ℕ) (q : ℝ[X]) :
    q ∈ laguerreOrthogonalSubspace m ↔
      q.natDegree ≤ m + 2 ∧ ∀ b : ℝ[X], b.natDegree ≤ m → laguerreInner q b = 0 :=
  mem_laguerreOrthogonalSubspace_iff m q

/-- **Laguerre reduction**: any polynomial `q ∈ P_{m+2} ∩ P_m^⊥` reduces to
`⟨q, L_{m+1}⟩ L_{m+1} + ⟨q, L_{m+2}⟩ L_{m+2}`. -/
theorem laguerre_reduction {m : ℕ} {q : ℝ[X]} (hq : q ∈ laguerreOrthogonalSubspace m) :
    q = Polynomial.C (laguerreInner q (Polynomial.genLaguerre ℝ 0 (m + 1))) *
          Polynomial.genLaguerre ℝ 0 (m + 1) +
        Polynomial.C (laguerreInner q (Polynomial.genLaguerre ℝ 0 (m + 2))) *
          Polynomial.genLaguerre ℝ 0 (m + 2) := by
  rw [mem_laguerreOrthogonalSubspace_iff_laguerreInner] at hq
  have hexp := poly_eq_sum_genLaguerre hq.1
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hexp
  have hzero : ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (laguerreInner q (Polynomial.genLaguerre ℝ 0 k)) *
        Polynomial.genLaguerre ℝ 0 k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : (Polynomial.genLaguerre ℝ 0 k).natDegree ≤ m := by
      rw [Polynomial.natDegree_genLaguerre]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hq.2 (Polynomial.genLaguerre ℝ 0 k) hk_le, map_zero, zero_mul]
  rw [hzero, zero_add] at hexp
  exact hexp

/-- Unique two-mode Laguerre representation in `P_{m+2} ∩ P_m^⊥`. -/
theorem laguerre_reduction_unique {m : ℕ} {q : ℝ[X]} (hq : q ∈ laguerreOrthogonalSubspace m) :
    ∃! c : ℝ × ℝ,
      q = Polynomial.C c.1 * Polynomial.genLaguerre ℝ 0 (m + 1) +
          Polynomial.C c.2 * Polynomial.genLaguerre ℝ 0 (m + 2) := by
  refine ⟨(laguerreInner q (Polynomial.genLaguerre ℝ 0 (m + 1)),
    laguerreInner q (Polynomial.genLaguerre ℝ 0 (m + 2))), laguerre_reduction hq, ?_⟩
  rintro ⟨c₁, c₂⟩ hq_eq
  ext
  · dsimp only
    nth_rw 1 [hq_eq]
    rw [laguerreInner_add_left, laguerreInner_C_mul_left, laguerreInner_C_mul_left,
      laguerreInner_genLaguerre, laguerreInner_genLaguerre]
    simp
  · dsimp only
    nth_rw 1 [hq_eq]
    rw [laguerreInner_add_left, laguerreInner_C_mul_left, laguerreInner_C_mul_left,
      laguerreInner_genLaguerre, laguerreInner_genLaguerre]
    simp

/-- Two-mode Laguerre expansion of `R_* a_*` for any global optimizer `a_*` of `ρ`
on `P_m \ {0}`. -/
theorem laguerre_reduction_of_optimizer {m : ℕ} {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    lossPoly a_star * a_star =
      Polynomial.C (laguerreInner (lossPoly a_star * a_star)
        (Polynomial.genLaguerre ℝ 0 (m + 1))) * Polynomial.genLaguerre ℝ 0 (m + 1) +
      Polynomial.C (laguerreInner (lossPoly a_star * a_star)
        (Polynomial.genLaguerre ℝ 0 (m + 2))) * Polynomial.genLaguerre ℝ 0 (m + 2) :=
  laguerre_reduction (lossPoly_mul_mem_laguerreOrthogonalSubspace ha hadeg hmin)

/-- Unique two-mode Laguerre representation of `R_* a_*` for any global optimizer `a_*` of `ρ`
on `P_m \ {0}`. -/
theorem laguerre_reduction_unique_of_optimizer {m : ℕ} {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    ∃! c : ℝ × ℝ,
      lossPoly a_star * a_star =
        Polynomial.C c.1 * Polynomial.genLaguerre ℝ 0 (m + 1) +
        Polynomial.C c.2 * Polynomial.genLaguerre ℝ 0 (m + 2) :=
  laguerre_reduction_unique (lossPoly_mul_mem_laguerreOrthogonalSubspace ha hadeg hmin)

/-! ### Section 2: Damping-Rate Functional, Dilation Lemma, and Scale Stationarity -/

/-- Damping-rate joint variational functional
`J_{β,μ}(a) = (∫_0^∞ (t - μ)^2 a(t)^2 e^{-βt} dt) / (μ^2 ∫_0^∞ a(t)^2 e^{-βt} dt)`. -/
def dampedJointQuotient (beta mu : ℝ) (a : ℝ[X]) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), (t - mu) ^ 2 * (a.eval t) ^ 2 * Real.exp (-beta * t)) /
    (mu ^ 2 * ∫ t in Set.Ioi (0 : ℝ), (a.eval t) ^ 2 * Real.exp (-beta * t))

theorem dampedJointQuotient_def (beta mu : ℝ) (a : ℝ[X]) :
    dampedJointQuotient beta mu a =
      (∫ t in Set.Ioi (0 : ℝ), (t - mu) ^ 2 * (a.eval t) ^ 2 * Real.exp (-beta * t)) /
        (mu ^ 2 * ∫ t in Set.Ioi (0 : ℝ), (a.eval t) ^ 2 * Real.exp (-beta * t)) :=
  rfl

/-- At unit damping rate `β = 1`, `J_{1,μ}(a)` coincides with `jointQuotient a μ`. -/
theorem dampedJointQuotient_one_eq (mu : ℝ) (a : ℝ[X]) :
    dampedJointQuotient 1 mu a = jointQuotient a mu := by
  rw [dampedJointQuotient_def, jointQuotient_def]
  simp_rw [neg_one_mul]

/-- Dilation operator `a ↦ a(· / β)` on real polynomials. -/
def dilatePoly (beta : ℝ) (a : ℝ[X]) : ℝ[X] :=
  a.comp (Polynomial.C beta⁻¹ * Polynomial.X)

theorem dilatePoly_def (beta : ℝ) (a : ℝ[X]) :
    dilatePoly beta a = a.comp (Polynomial.C beta⁻¹ * Polynomial.X) :=
  rfl

@[simp]
theorem eval_dilatePoly (beta : ℝ) (a : ℝ[X]) (x : ℝ) :
    (dilatePoly beta a).eval x = a.eval (x / beta) := by
  rw [dilatePoly_def, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, inv_mul_eq_div]

theorem dilatePoly_one (a : ℝ[X]) : dilatePoly 1 a = a := by
  rw [dilatePoly_def, inv_one, map_one, one_mul, Polynomial.comp_X]

/-- Left inverse relation `(dilatePoly β a)(β t) = a(t)` for `β ≠ 0`. -/
theorem dilatePoly_inv_dilatePoly {beta : ℝ} (hbeta : beta ≠ 0) (a : ℝ[X]) :
    (dilatePoly beta a).comp (Polynomial.C beta * Polynomial.X) = a := by
  rw [dilatePoly_def, Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hbeta, map_one, one_mul,
    Polynomial.comp_X]

/-- Right inverse relation `dilatePoly β (p(β ·)) = p` for `β ≠ 0`. -/
theorem dilatePoly_dilatePoly_inv {beta : ℝ} (hbeta : beta ≠ 0) (p : ℝ[X]) :
    dilatePoly beta (p.comp (Polynomial.C beta * Polynomial.X)) = p := by
  rw [dilatePoly_def, Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hbeta, map_one, one_mul,
    Polynomial.comp_X]

/-- Dilation by `β ≠ 0` preserves polynomial degree. -/
theorem natDegree_dilatePoly {beta : ℝ} (hbeta : beta ≠ 0) (a : ℝ[X]) :
    (dilatePoly beta a).natDegree = a.natDegree := by
  rw [dilatePoly_def, Polynomial.natDegree_comp,
    Polynomial.natDegree_C_mul_X _ (inv_ne_zero hbeta), mul_one]

/-- Dilation by `β ≠ 0` preserves nonzeroness. -/
theorem dilatePoly_ne_zero {beta : ℝ} (hbeta : beta ≠ 0) {a : ℝ[X]} (ha : a ≠ 0) :
    dilatePoly beta a ≠ 0 := by
  intro hzero
  apply ha
  have h := congrArg (fun p : ℝ[X] ↦ p.comp (Polynomial.C beta * Polynomial.X)) hzero
  simpa [dilatePoly_inv_dilatePoly hbeta a] using h

/-- Explicit bijection `a ↦ a(· / β)` of `P_m = {a : ℝ[X] // a.natDegree ≤ m}` with inverse
`p ↦ p(β ·)` for `β ≠ 0`. -/
def dilatePolyEquiv {beta : ℝ} (hbeta : beta ≠ 0) (m : ℕ) :
    {a : ℝ[X] // a.natDegree ≤ m} ≃ {a : ℝ[X] // a.natDegree ≤ m} where
  toFun a := ⟨dilatePoly beta a.1, (natDegree_dilatePoly hbeta a.1).trans_le a.2⟩
  invFun p := ⟨p.1.comp (Polynomial.C beta * Polynomial.X), by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X beta hbeta, mul_one]
    exact p.2⟩
  left_inv a := Subtype.ext (dilatePoly_inv_dilatePoly hbeta a.1)
  right_inv p := Subtype.ext (dilatePoly_dilatePoly_inv hbeta p.1)

/-- **Dilation lemma**: `J_{β,μ}(a) = J_{1,βμ}(a(· / β))` for `β > 0`. -/
theorem dampedJointQuotient_eq_one {beta : ℝ} (hbeta : 0 < beta) (mu : ℝ) (a : ℝ[X]) :
    dampedJointQuotient beta mu a =
      dampedJointQuotient 1 (beta * mu) (dilatePoly beta a) := by
  rw [dampedJointQuotient_def, dampedJointQuotient_def]
  have hbeta_ne : beta ≠ 0 := hbeta.ne'
  have hnum_cov := integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ (x - beta * mu) ^ 2 * ((dilatePoly beta a).eval x) ^ 2 * Real.exp (-1 * x))
    0 hbeta
  rw [mul_zero, smul_eq_mul] at hnum_cov
  have hnum_eq :
      ∫ x in Set.Ioi (0 : ℝ),
        (x - beta * mu) ^ 2 * ((dilatePoly beta a).eval x) ^ 2 * Real.exp (-1 * x) =
      beta ^ 3 * ∫ t in Set.Ioi (0 : ℝ), (t - mu) ^ 2 * (a.eval t) ^ 2 * Real.exp (-beta * t) := by
    have h1 :
        ∫ x in Set.Ioi (0 : ℝ),
          (x - beta * mu) ^ 2 * ((dilatePoly beta a).eval x) ^ 2 * Real.exp (-1 * x) =
        beta * ∫ t in Set.Ioi (0 : ℝ),
          (beta * t - beta * mu) ^ 2 * ((dilatePoly beta a).eval (beta * t)) ^ 2 *
            Real.exp (-1 * (beta * t)) := by
      rw [hnum_cov, ← mul_assoc, mul_inv_cancel₀ hbeta_ne, one_mul]
    rw [h1]
    have hcongr :
        ∫ t in Set.Ioi (0 : ℝ),
          (beta * t - beta * mu) ^ 2 * ((dilatePoly beta a).eval (beta * t)) ^ 2 *
            Real.exp (-1 * (beta * t)) =
        ∫ t in Set.Ioi (0 : ℝ),
          beta ^ 2 * ((t - mu) ^ 2 * (a.eval t) ^ 2 * Real.exp (-beta * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [eval_dilatePoly, mul_div_cancel_left₀ t hbeta_ne, neg_one_mul, ← neg_mul]
      ring
    rw [hcongr, integral_const_mul]
    ring
  have hden_cov := integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ ((dilatePoly beta a).eval x) ^ 2 * Real.exp (-1 * x)) 0 hbeta
  rw [mul_zero, smul_eq_mul] at hden_cov
  have hden_eq :
      ∫ x in Set.Ioi (0 : ℝ), ((dilatePoly beta a).eval x) ^ 2 * Real.exp (-1 * x) =
      beta * ∫ t in Set.Ioi (0 : ℝ), (a.eval t) ^ 2 * Real.exp (-beta * t) := by
    have h1 :
        ∫ x in Set.Ioi (0 : ℝ), ((dilatePoly beta a).eval x) ^ 2 * Real.exp (-1 * x) =
        beta * ∫ t in Set.Ioi (0 : ℝ),
          ((dilatePoly beta a).eval (beta * t)) ^ 2 * Real.exp (-1 * (beta * t)) := by
      rw [hden_cov, ← mul_assoc, mul_inv_cancel₀ hbeta_ne, one_mul]
    rw [h1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [eval_dilatePoly, mul_div_cancel_left₀ t hbeta_ne, neg_one_mul, ← neg_mul]
  rw [hnum_eq, hden_eq]
  have hden_mul :
      (beta * mu) ^ 2 *
        (beta * ∫ t in Set.Ioi (0 : ℝ), (a.eval t) ^ 2 * Real.exp (-beta * t)) =
      beta ^ 3 * (mu ^ 2 * ∫ t in Set.Ioi (0 : ℝ), (a.eval t) ^ 2 * Real.exp (-beta * t)) := by
    ring
  rw [hden_mul, mul_div_mul_left _ _ (pow_pos hbeta 3).ne']

/-- Joint variational characterization:
`closedOptRho m = inf_{β > 0, μ > 0, 0 ≠ a ∈ P_m} J_{β,μ}(a)`. -/
theorem closedOptRho_eq_sInf_dampedJointQuotient (m : ℕ) :
    closedOptRho m =
      sInf { r : ℝ | ∃ beta > 0, ∃ mu > 0, ∃ a : ℝ[X],
        a ≠ 0 ∧ a.natDegree ≤ m ∧ r = dampedJointQuotient beta mu a } := by
  let S : Set ℝ := { r : ℝ | ∃ beta > 0, ∃ mu > 0, ∃ a : ℝ[X],
    a ≠ 0 ∧ a.natDegree ≤ m ∧ r = dampedJointQuotient beta mu a }
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨beta, hbeta, mu, hmu, a, ha, _, rfl⟩
    rw [dampedJointQuotient_eq_one hbeta, dampedJointQuotient_one_eq]
    exact (rhoObj_pos (dilatePoly_ne_zero hbeta.ne' ha)).le.trans
      (rhoObj_le_jointQuotient (dilatePoly_ne_zero hbeta.ne' ha) (mul_pos hbeta hmu))
  have hS_ne : S.Nonempty :=
    ⟨dampedJointQuotient 1 (optCenter 1) 1, 1, one_pos, optCenter 1, optCenter_pos one_ne_zero,
      1, one_ne_zero, by simp, rfl⟩
  have hA_ne : { r : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree ≤ m ∧ r = rhoObj a }.Nonempty :=
    ⟨rhoObj 1, 1, one_ne_zero, by simp, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro r ⟨beta, hbeta, mu, hmu, a, ha, hadeg, rfl⟩
    rw [dampedJointQuotient_eq_one hbeta, dampedJointQuotient_one_eq]
    exact (closedOptRho_le (dilatePoly_ne_zero hbeta.ne' ha)
      ((natDegree_dilatePoly hbeta.ne' a).trans_le hadeg)).trans
      (rhoObj_le_jointQuotient (dilatePoly_ne_zero hbeta.ne' ha) (mul_pos hbeta hmu))
  · rw [closedOptRho_def]
    refine le_csInf hA_ne ?_
    rintro r ⟨a, ha, hadeg, rfl⟩
    refine csInf_le hS_bdd ⟨1, one_pos, optCenter a, optCenter_pos ha, a, ha, hadeg, ?_⟩
    rw [dampedJointQuotient_one_eq, jointQuotient_optCenter_eq ha]

/-- Global joint optimality of `(1, μ_*, a_*)` for `J_{β,μ}(a)` over
`(0, ∞) × (0, ∞) × (P_m \ {0})`. -/
theorem isMin_dampedJointQuotient_of_closedOptimizer {m : ℕ} {a_star : ℝ[X]}
    (ha_star : a_star ≠ 0) (hadeg_star : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    ∀ beta > 0, ∀ mu > 0, ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m →
      dampedJointQuotient 1 (optCenter a_star) a_star ≤ dampedJointQuotient beta mu a := by
  intro beta hbeta mu hmu a ha hadeg
  rw [dampedJointQuotient_one_eq, dampedJointQuotient_eq_one hbeta, dampedJointQuotient_one_eq]
  exact joint_min_of_closedOptimizer ha_star hadeg_star hmin (dilatePoly beta a)
    (dilatePoly_ne_zero hbeta.ne' ha) ((natDegree_dilatePoly hbeta.ne' a).trans_le hadeg)
    (beta * mu) (mul_pos hbeta hmu)

private lemma hasDerivAt_polyExpLaplace (p : ℝ[X]) :
    HasDerivAt (polyExpLaplace p)
      (- ∫ t in Set.Ioi (0 : ℝ), t * p.eval t * Real.exp (-t)) 1 := by
  have hterm : ∀ k ∈ Finset.range (p.natDegree + 1),
      HasDerivAt (fun beta : ℝ ↦ p.coeff k * (k ! : ℝ) * beta ^ (-(k : ℤ) - 1))
        (-(p.coeff k * ((k + 1)! : ℝ))) 1 := by
    intro k _
    have hk := (hasDerivAt_zpow (-(k : ℤ) - 1) (1 : ℝ) (Or.inl one_ne_zero)).const_mul
      (p.coeff k * (k ! : ℝ))
    refine hk.congr_deriv ?_
    rw [one_zpow, mul_one, Nat.factorial_succ]
    push_cast
    ring
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), t * p.eval t * Real.exp (-t) =
      ∑ r ∈ Finset.range (p.natDegree + 2), (Polynomial.X * p).coeff r * (r ! : ℝ) := by
    have heq : ∫ t in Set.Ioi (0 : ℝ), t * p.eval t * Real.exp (-t) =
        ∫ t in Set.Ioi (0 : ℝ), (Polynomial.X * p).eval t * Real.exp (-1 * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_X, neg_one_mul]
    rw [heq, integral_poly_mul_exp_neg_mul (Polynomial.X * p) one_pos, polyExpLaplace]
    simp_rw [one_zpow, mul_one]
    have hdeg_le : (Polynomial.X * p).natDegree + 1 ≤ p.natDegree + 2 := by
      have h := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := p)
      rw [Polynomial.natDegree_X, add_comm] at h
      omega
    refine Finset.sum_subset (Finset.range_mono hdeg_le) ?_
    intro r _ hr
    rw [Finset.mem_range, not_lt] at hr
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr, zero_mul]
  have hshift :
      ∑ r ∈ Finset.range (p.natDegree + 2), (Polynomial.X * p).coeff r * (r ! : ℝ) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ((k + 1)! : ℝ) := by
    rw [Finset.sum_range_succ', Polynomial.coeff_X_mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_X_mul]
  rw [Finset.sum_neg_distrib, ← hshift, ← hint_eq]

/-- Damping-rate scale stationarity: for any global optimizer `a_*` of `ρ` on `P_m \ {0}`,
`∫_0^∞ t R_*(t) a_*(t)^2 e^{-t} dt = 0`. -/
theorem scale_stationarity_of_optimizer {m : ℕ} {a_star : ℝ[X]} (ha_star : a_star ≠ 0)
    (hadeg_star : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    ∫ t in Set.Ioi (0 : ℝ), t * (lossPoly a_star).eval t * (a_star.eval t) ^ 2 * Real.exp (-t) =
      0 := by
  set mu_star : ℝ := optCenter a_star
  have hmu_star : 0 < mu_star := optCenter_pos ha_star
  let p₁ : ℝ[X] := (Polynomial.X - Polynomial.C mu_star) ^ 2 * a_star ^ 2
  let p₂ : ℝ[X] := a_star ^ 2
  have hp₁_eval : ∀ t : ℝ, p₁.eval t = (t - mu_star) ^ 2 * (a_star.eval t) ^ 2 := by
    intro t
    simp only [p₁, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hp₂_eval : ∀ t : ℝ, p₂.eval t = (a_star.eval t) ^ 2 := by
    intro t
    simp only [p₂, Polynomial.eval_pow]
  have heq_quot : ∀ beta : ℝ, 0 < beta →
      dampedJointQuotient beta mu_star a_star =
        polyExpLaplace p₁ beta / (mu_star ^ 2 * polyExpLaplace p₂ beta) := by
    intro beta hbeta
    rw [dampedJointQuotient_def, ← integral_poly_mul_exp_neg_mul p₁ hbeta,
      ← integral_poly_mul_exp_neg_mul p₂ hbeta]
    simp_rw [hp₁_eval, hp₂_eval]
  have hev : (fun beta : ℝ ↦ dampedJointQuotient beta mu_star a_star) =ᶠ[𝓝 (1 : ℝ)]
      fun beta : ℝ ↦ polyExpLaplace p₁ beta / (mu_star ^ 2 * polyExpLaplace p₂ beta) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with beta hbeta
    exact heq_quot beta hbeta
  have hD_val : polyExpLaplace p₂ 1 = momentFunctional 0 a_star := by
    rw [← integral_poly_mul_exp_neg_mul p₂ one_pos, momentFunctional_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hp₂_eval, pow_zero, one_mul, neg_one_mul, mul_comm]
  have hD_ne : mu_star ^ 2 * polyExpLaplace p₂ 1 ≠ 0 := by
    rw [hD_val]
    exact mul_ne_zero (sq_pos_of_pos hmu_star).ne' (momentFunctional_pos ha_star 0).ne'
  have hN_deriv := hasDerivAt_polyExpLaplace p₁
  have hD_deriv := (hasDerivAt_polyExpLaplace p₂).const_mul (mu_star ^ 2)
  have hquot_deriv := (hN_deriv.div hD_deriv hD_ne).congr_of_eventuallyEq hev
  have hloc : IsLocalMin (fun beta : ℝ ↦ dampedJointQuotient beta mu_star a_star) 1 := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with beta hbeta
    exact isMin_dampedJointQuotient_of_closedOptimizer ha_star hadeg_star hmin
      beta hbeta mu_star hmu_star a_star ha_star hadeg_star
  have hderiv_zero := hloc.hasDerivAt_eq_zero hquot_deriv
  set D : ℝ := mu_star ^ 2 * polyExpLaplace p₂ 1
  set N : ℝ := polyExpLaplace p₁ 1
  set N' : ℝ := - ∫ t in Set.Ioi (0 : ℝ), t * p₁.eval t * Real.exp (-t)
  set D' : ℝ := mu_star ^ 2 * (- ∫ t in Set.Ioi (0 : ℝ), t * p₂.eval t * Real.exp (-t))
  change (N' * D - N * D') / D ^ 2 = 0 at hderiv_zero
  have hnum_zero : N' * D - N * D' = 0 := by
    have hmul := congrArg (· * D ^ 2) hderiv_zero
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hD_ne), zero_mul] at hmul
    exact hmul
  have hN_eq : N = rhoObj a_star * D := by
    have h1 : N / D = rhoObj a_star := by
      rw [← heq_quot 1 one_pos, dampedJointQuotient_one_eq, jointQuotient_optCenter_eq ha_star]
    exact (div_eq_iff hD_ne).mp h1
  have hfactor : D * (N' - rhoObj a_star * D') = 0 := by
    linear_combination hnum_zero + D' * hN_eq
  have hdiff_zero : N' - rhoObj a_star * D' = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hD_ne
  have hint₁ : IntegrableOn (fun t : ℝ ↦ t * p₁.eval t * Real.exp (-t)) (Set.Ioi 0) := by
    have heq : (fun t : ℝ ↦ t * p₁.eval t * Real.exp (-t)) =
        fun t : ℝ ↦ (Polynomial.X * p₁).eval t * Real.exp (-1 * t) := by
      ext t
      simp only [Polynomial.eval_mul, Polynomial.eval_X, neg_one_mul]
    rw [heq]
    exact integrableOn_poly_mul_exp_neg_mul (Polynomial.X * p₁) one_pos
  have hint₂ : IntegrableOn (fun t : ℝ ↦ t * p₂.eval t * Real.exp (-t)) (Set.Ioi 0) := by
    have heq : (fun t : ℝ ↦ t * p₂.eval t * Real.exp (-t)) =
        fun t : ℝ ↦ (Polynomial.X * p₂).eval t * Real.exp (-1 * t) := by
      ext t
      simp only [Polynomial.eval_mul, Polynomial.eval_X, neg_one_mul]
    rw [heq]
    exact integrableOn_poly_mul_exp_neg_mul (Polynomial.X * p₂) one_pos
  have heta_eq : rhoObj a_star * mu_star ^ 2 = optEta a_star := (optEta_def a_star).symm
  have hcomb :
      (∫ t in Set.Ioi (0 : ℝ), t * p₁.eval t * Real.exp (-t)) -
        optEta a_star * ∫ t in Set.Ioi (0 : ℝ), t * p₂.eval t * Real.exp (-t) = 0 := by
    dsimp only [N', D'] at hdiff_zero
    rw [← mul_assoc, heta_eq, mul_neg, sub_neg_eq_add, neg_add_eq_zero] at hdiff_zero
    exact sub_eq_zero.mpr hdiff_zero
  have hint_sub :
      ∫ t in Set.Ioi (0 : ℝ),
        t * (lossPoly a_star).eval t * (a_star.eval t) ^ 2 * Real.exp (-t) =
      (∫ t in Set.Ioi (0 : ℝ), t * p₁.eval t * Real.exp (-t)) -
        optEta a_star * ∫ t in Set.Ioi (0 : ℝ), t * p₂.eval t * Real.exp (-t) := by
    calc
      ∫ t in Set.Ioi (0 : ℝ),
          t * (lossPoly a_star).eval t * (a_star.eval t) ^ 2 * Real.exp (-t)
        = ∫ t in Set.Ioi (0 : ℝ),
            (t * p₁.eval t * Real.exp (-t) -
              optEta a_star * (t * p₂.eval t * Real.exp (-t))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [hp₁_eval, hp₂_eval, lossPoly_def]
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          change t * ((t - mu_star) ^ 2 - optEta a_star) * (a_star.eval t) ^ 2 *
              Real.exp (-t) =
            t * ((t - mu_star) ^ 2 * (a_star.eval t) ^ 2) * Real.exp (-t) -
              optEta a_star * (t * (a_star.eval t) ^ 2 * Real.exp (-t))
          ring
      _ = (∫ t in Set.Ioi (0 : ℝ), t * p₁.eval t * Real.exp (-t)) -
            ∫ t in Set.Ioi (0 : ℝ), optEta a_star * (t * p₂.eval t * Real.exp (-t)) :=
          integral_sub hint₁ (hint₂.const_mul (optEta a_star))
      _ = (∫ t in Set.Ioi (0 : ℝ), t * p₁.eval t * Real.exp (-t)) -
            optEta a_star * ∫ t in Set.Ioi (0 : ℝ), t * p₂.eval t * Real.exp (-t) := by
          rw [integral_const_mul]
  exact hint_sub.trans hcomb

/-- Inner-product form of damping-rate scale stationarity: `⟨R_* a_*, t a_*⟩ = 0` for any global
optimizer `a_*` of `ρ` on `P_m \ {0}`. -/
theorem scale_stationarity_inner_of_optimizer {m : ℕ} {a_star : ℝ[X]} (ha_star : a_star ≠ 0)
    (hadeg_star : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    laguerreInner (lossPoly a_star * a_star) (Polynomial.X * a_star) = 0 := by
  rw [laguerreInner_def]
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans
    (scale_stationarity_of_optimizer ha_star hadeg_star hmin)
  simp only [Polynomial.eval_mul, Polynomial.eval_X]
  ring

/-! ### Section 3: One-Mode Laguerre Rigidity -/

/-- Exact inner product `⟨t a, L_{m+1}⟩ = lc(a) / lc(L_{m+1})` for `a ≠ 0` of exact degree `m`. -/
theorem laguerreInner_X_mul_genLaguerre_succ {m : ℕ} {a : ℝ[X]} (ha : a ≠ 0)
    (hadeg : a.natDegree = m) :
    laguerreInner (Polynomial.X * a) (Polynomial.genLaguerre ℝ 0 (m + 1)) =
      a.leadingCoeff / (Polynomial.genLaguerre ℝ 0 (m + 1)).leadingCoeff := by
  let L : ℝ[X] := Polynomial.genLaguerre ℝ 0 (m + 1)
  have hL_deg : L.natDegree = m + 1 := Polynomial.natDegree_genLaguerre ℝ 0 (m + 1)
  have hL_ne : L ≠ 0 := Polynomial.genLaguerre_ne_zero ℝ 0 (m + 1)
  have hXa_deg : (Polynomial.X * a).natDegree = m + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero ha, Polynomial.natDegree_X, hadeg,
      add_comm]
  have hXa_coeff : (Polynomial.X * a).coeff (m + 1) = a.leadingCoeff := by
    rw [Polynomial.coeff_X_mul, Polynomial.leadingCoeff, hadeg]
  set c : ℝ := a.leadingCoeff / L.leadingCoeff
  set r : ℝ[X] := Polynomial.X * a - Polynomial.C c * L
  have hr_deg : r.natDegree ≤ m := by
    have hsub := natDegree_sub_leading_le hXa_deg.le hL_deg hL_ne
    simpa [r, c, hXa_coeff] using hsub
  have hXa_eq : Polynomial.X * a = Polynomial.C c * L + r := by
    simp only [r, add_sub_cancel]
  nth_rw 1 [hXa_eq]
  rw [laguerreInner_add_left, laguerreInner_C_mul_left,
    laguerreInner_poly_genLaguerre_eq_zero (Nat.lt_succ_of_le hr_deg), add_zero]
  have hLL : laguerreInner L L = 1 := by
    simp [L, laguerreInner_genLaguerre]
  rw [hLL, mul_one]

/-- Nonvanishing `⟨t a, L_{m+1}⟩ ≠ 0` for `a ≠ 0` of exact degree `m`. -/
theorem laguerreInner_X_mul_genLaguerre_succ_ne_zero {m : ℕ} {a : ℝ[X]} (ha : a ≠ 0)
    (hadeg : a.natDegree = m) :
    laguerreInner (Polynomial.X * a) (Polynomial.genLaguerre ℝ 0 (m + 1)) ≠ 0 := by
  rw [laguerreInner_X_mul_genLaguerre_succ ha hadeg]
  exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
    (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.genLaguerre_ne_zero ℝ 0 (m + 1)))

/-- **One-mode Laguerre rigidity**: for `1 ≤ m` and `0 ≠ a_* ∈ P_m` satisfying coefficient Euler
orthogonality `⟨R_* a_*, b⟩ = 0` (`b ∈ P_m`) and scale stationarity `⟨R_* a_*, t a_*⟩ = 0`,
either `deg(a_*) = m - 1` and `R_* a_* = c L_{m+1}`, or `deg(a_*) = m` and `R_* a_* = c L_{m+2}`,
for some `c ≠ 0`. -/
theorem one_mode_laguerre_rigidity {m : ℕ} (hm : 1 ≤ m) {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (heuler : ∀ b : ℝ[X], b.natDegree ≤ m → laguerreInner (lossPoly a_star * a_star) b = 0)
    (hscale : laguerreInner (lossPoly a_star * a_star) (Polynomial.X * a_star) = 0) :
    (a_star.natDegree = m - 1 ∧ ∃ c : ℝ, c ≠ 0 ∧
      lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 1)) ∨
    (a_star.natDegree = m ∧ ∃ c : ℝ, c ≠ 0 ∧
      lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 2)) := by
  set q_star : ℝ[X] := lossPoly a_star * a_star
  have hR_ne : lossPoly a_star ≠ 0 := (lossPoly_monic a_star).ne_zero
  have hq_ne : q_star ≠ 0 := mul_ne_zero hR_ne ha
  have hq_deg : q_star.natDegree = a_star.natDegree + 2 := by
    rw [Polynomial.natDegree_mul hR_ne ha, natDegree_lossPoly, add_comm]
  have hq_not_le : ¬ q_star.natDegree ≤ m := by
    intro hle
    have hzero : laguerreInner q_star q_star = 0 := heuler q_star hle
    exact (laguerreInner_self_pos hq_ne).ne' hzero
  have hdeg_cases : a_star.natDegree = m - 1 ∨ a_star.natDegree = m := by
    omega
  have hq_mem : q_star ∈ laguerreOrthogonalSubspace m := by
    rw [mem_laguerreOrthogonalSubspace_iff_laguerreInner]
    exact ⟨by omega, heuler⟩
  have hred := laguerre_reduction hq_mem
  set c₁ : ℝ := laguerreInner q_star (Polynomial.genLaguerre ℝ 0 (m + 1))
  set c₂ : ℝ := laguerreInner q_star (Polynomial.genLaguerre ℝ 0 (m + 2))
  rcases hdeg_cases with hdeg | hdeg
  · left
    refine ⟨hdeg, c₁, ?_, ?_⟩
    · have hq_deg' : q_star.natDegree = m + 1 := by omega
      have hc₂ : c₂ = 0 :=
        laguerreInner_poly_genLaguerre_eq_zero (by omega : q_star.natDegree < m + 2)
      have hq_eq : q_star = Polynomial.C c₁ * Polynomial.genLaguerre ℝ 0 (m + 1) := by
        rw [hred]
        rw [hc₂, map_zero, zero_mul, add_zero]
      intro hc₁
      apply hq_ne
      rw [hq_eq, hc₁, map_zero, zero_mul]
    · have hq_deg' : q_star.natDegree = m + 1 := by omega
      have hc₂ : c₂ = 0 :=
        laguerreInner_poly_genLaguerre_eq_zero (by omega : q_star.natDegree < m + 2)
      rw [hred]
      rw [hc₂, map_zero, zero_mul, add_zero]
  · right
    have hc₁ : c₁ = 0 := by
      have hXa_deg : (Polynomial.X * a_star).natDegree = m + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero ha, Polynomial.natDegree_X, hdeg,
          add_comm]
      have hL2_orth :
          laguerreInner (Polynomial.genLaguerre ℝ 0 (m + 2)) (Polynomial.X * a_star) = 0 :=
        laguerreInner_genLaguerre_poly_eq_zero
          (by omega : (Polynomial.X * a_star).natDegree < m + 2)
      have hscale' : c₁ * laguerreInner (Polynomial.genLaguerre ℝ 0 (m + 1))
          (Polynomial.X * a_star) = 0 := by
        have h := hscale
        nth_rw 1 [hred] at h
        change laguerreInner
          (Polynomial.C c₁ * Polynomial.genLaguerre ℝ 0 (m + 1) +
            Polynomial.C c₂ * Polynomial.genLaguerre ℝ 0 (m + 2))
          (Polynomial.X * a_star) = 0 at h
        rw [laguerreInner_add_left, laguerreInner_C_mul_left, laguerreInner_C_mul_left,
          hL2_orth, mul_zero, add_zero] at h
        exact h
      have hL1_ne :
          laguerreInner (Polynomial.genLaguerre ℝ 0 (m + 1)) (Polynomial.X * a_star) ≠ 0 := by
        rw [laguerreInner_comm]
        exact laguerreInner_X_mul_genLaguerre_succ_ne_zero ha hdeg
      exact (mul_eq_zero.mp hscale').resolve_right hL1_ne
    have hq_eq : q_star = Polynomial.C c₂ * Polynomial.genLaguerre ℝ 0 (m + 2) := by
      rw [hred]
      rw [hc₁, map_zero, zero_mul, zero_add]
    refine ⟨hdeg, c₂, ?_, hq_eq⟩
    intro hc₂
    apply hq_ne
    rw [hq_eq, hc₂, map_zero, zero_mul]

/-- Mutual exclusivity of the two branches in `one_mode_laguerre_rigidity` for `1 ≤ m`. -/
theorem one_mode_laguerre_rigidity_disjoint {m : ℕ} (hm : 1 ≤ m) (a_star : ℝ[X]) :
    ¬ ((a_star.natDegree = m - 1 ∧ ∃ c : ℝ, c ≠ 0 ∧
        lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 1)) ∧
      (a_star.natDegree = m ∧ ∃ c : ℝ, c ≠ 0 ∧
        lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 2))) := by
  rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  omega

/-- Degree dichotomy `deg(a_*) ∈ {m - 1, m}` under the rigidity hypotheses for `1 ≤ m`. -/
theorem one_mode_laguerre_rigidity_natDegree {m : ℕ} (hm : 1 ≤ m) {a_star : ℝ[X]}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m)
    (heuler : ∀ b : ℝ[X], b.natDegree ≤ m → laguerreInner (lossPoly a_star * a_star) b = 0)
    (hscale : laguerreInner (lossPoly a_star * a_star) (Polynomial.X * a_star) = 0) :
    a_star.natDegree = m - 1 ∨ a_star.natDegree = m :=
  (one_mode_laguerre_rigidity hm ha hadeg heuler hscale).imp And.left And.left

/-- **One-mode Laguerre rigidity for global optimizers**: for `1 ≤ m`, every global minimizer
`a_*` of `ρ` on `P_m \ {0}` satisfies either `deg(a_*) = m - 1` and `R_* a_* = c L_{m+1}`, or
`deg(a_*) = m` and `R_* a_* = c L_{m+2}`, for some `c ≠ 0`. -/
theorem one_mode_laguerre_rigidity_of_optimizer {m : ℕ} (hm : 1 ≤ m) {a_star : ℝ[X]}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    (a_star.natDegree = m - 1 ∧ ∃ c : ℝ, c ≠ 0 ∧
      lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 1)) ∨
    (a_star.natDegree = m ∧ ∃ c : ℝ, c ≠ 0 ∧
      lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 2)) := by
  refine one_mode_laguerre_rigidity hm ha hadeg (fun b hb ↦ ?_)
    (scale_stationarity_inner_of_optimizer ha hadeg hmin)
  rw [laguerreInner_def]
  exact lossPoly_mul_orthogonal_of_optimizer ha hadeg hmin b hb

/-- Existence of a global minimizer `a_*` of `ρ` on `P_m \ {0}` satisfying one-mode Laguerre
rigidity for every `1 ≤ m`. -/
theorem exists_rigid_closedOptimizer {m : ℕ} (hm : 1 ≤ m) :
    ∃ a_star : ℝ[X], a_star ≠ 0 ∧ a_star.natDegree ≤ m ∧
      (∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) ∧
      ((a_star.natDegree = m - 1 ∧ ∃ c : ℝ, c ≠ 0 ∧
        lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 1)) ∨
       (a_star.natDegree = m ∧ ∃ c : ℝ, c ≠ 0 ∧
        lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 (m + 2))) := by
  obtain ⟨a_star, ha, hadeg, hmin⟩ := exists_closedOptimizer m
  exact ⟨a_star, ha, hadeg, hmin, one_mode_laguerre_rigidity_of_optimizer hm ha hadeg hmin⟩

/-! ### Section 4: Roots of `R_*`, Laguerre Zero Deletion, and Root Identities -/

/-- Smaller root `x = μ(a) (1 - √ρ(a))` of the quadratic loss polynomial `R_a`. -/
def lossLeftRoot (a : ℝ[X]) : ℝ :=
  optCenter a * (1 - Real.sqrt (rhoObj a))

theorem lossLeftRoot_def (a : ℝ[X]) :
    lossLeftRoot a = optCenter a * (1 - Real.sqrt (rhoObj a)) :=
  rfl

/-- Larger root `y = μ(a) (1 + √ρ(a))` of the quadratic loss polynomial `R_a`. -/
def lossRightRoot (a : ℝ[X]) : ℝ :=
  optCenter a * (1 + Real.sqrt (rhoObj a))

theorem lossRightRoot_def (a : ℝ[X]) :
    lossRightRoot a = optCenter a * (1 + Real.sqrt (rhoObj a)) :=
  rfl

/-- Strict positivity `0 < x` of the smaller root of `R_{a_*}` for `a_* ≠ 0`. -/
theorem lossLeftRoot_pos {a_star : ℝ[X]} (ha : a_star ≠ 0) :
    0 < lossLeftRoot a_star := by
  rw [lossLeftRoot_def]
  have hsqrt : Real.sqrt (rhoObj a_star) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact rhoObj_lt_one ha
  exact mul_pos (optCenter_pos ha) (sub_pos.mpr hsqrt)

/-- Strict ordering `x < y` of the two roots of `R_{a_*}` for `a_* ≠ 0`. -/
theorem lossLeftRoot_lt_lossRightRoot {a_star : ℝ[X]} (ha : a_star ≠ 0) :
    lossLeftRoot a_star < lossRightRoot a_star := by
  rw [lossLeftRoot_def, lossRightRoot_def]
  have hsqrt : 0 < Real.sqrt (rhoObj a_star) := Real.sqrt_pos.mpr (rhoObj_pos ha)
  exact mul_lt_mul_of_pos_left (by linarith) (optCenter_pos ha)

/-- Strict positivity `0 < y` of the larger root of `R_{a_*}` for `a_* ≠ 0`. -/
theorem lossRightRoot_pos {a_star : ℝ[X]} (ha : a_star ≠ 0) :
    0 < lossRightRoot a_star :=
  (lossLeftRoot_pos ha).trans (lossLeftRoot_lt_lossRightRoot ha)

/-- Linear factorization `R_{a_*}(t) = (t - x)(t - y)` of the quadratic loss polynomial. -/
theorem lossPoly_eq_X_sub_mul {a_star : ℝ[X]} (ha : a_star ≠ 0) :
    lossPoly a_star =
      (Polynomial.X - Polynomial.C (lossLeftRoot a_star)) *
        (Polynomial.X - Polynomial.C (lossRightRoot a_star)) := by
  rw [lossPoly_def, optEta_def, lossLeftRoot_def, lossRightRoot_def]
  have hsq : Real.sqrt (rhoObj a_star) ^ 2 = rhoObj a_star :=
    Real.sq_sqrt (rhoObj_pos ha).le
  set mu : ℝ := optCenter a_star
  set s : ℝ := Real.sqrt (rhoObj a_star)
  have hpoly :
      (Polynomial.X - Polynomial.C (mu * (1 - s))) *
        (Polynomial.X - Polynomial.C (mu * (1 + s))) =
      (Polynomial.X - Polynomial.C mu) ^ 2 - Polynomial.C (s ^ 2 * mu ^ 2) := by
    simp only [map_mul, map_sub, map_add, map_one, map_pow]
    ring
  rw [hpoly, hsq]

@[simp]
theorem eval_lossPoly_lossLeftRoot {a_star : ℝ[X]} (ha : a_star ≠ 0) :
    (lossPoly a_star).eval (lossLeftRoot a_star) = 0 := by
  rw [lossPoly_eq_X_sub_mul ha]
  simp

@[simp]
theorem eval_lossPoly_lossRightRoot {a_star : ℝ[X]} (ha : a_star ≠ 0) :
    (lossPoly a_star).eval (lossRightRoot a_star) = 0 := by
  rw [lossPoly_eq_X_sub_mul ha]
  simp

/-- **Laguerre zero deletion**: under the rigidity hypotheses for `1 ≤ m`, setting `n = m + 1`
if `deg(a_*) = m - 1` and `n = m + 2` otherwise, there exists `c ≠ 0` such that
`R_* a_* = c L_n`, the roots `x < y` of `R_*` are roots of `L_n`, and
`a_*(t) = c L_n(t) / ((t - x)(t - y))`. -/
theorem laguerre_deletion_of_rigidity {m : ℕ} (hm : 1 ≤ m) {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (heuler : ∀ b : ℝ[X], b.natDegree ≤ m → laguerreInner (lossPoly a_star * a_star) b = 0)
    (hscale : laguerreInner (lossPoly a_star * a_star) (Polynomial.X * a_star) = 0) :
    let n := if a_star.natDegree = m - 1 then m + 1 else m + 2
    ∃ c : ℝ, c ≠ 0 ∧
      lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 n ∧
      ((Polynomial.genLaguerre ℝ 0 n).eval (lossLeftRoot a_star) = 0 ∧
        (Polynomial.genLaguerre ℝ 0 n).eval (lossRightRoot a_star) = 0) ∧
      ((Polynomial.X - Polynomial.C (lossLeftRoot a_star)) *
          (Polynomial.X - Polynomial.C (lossRightRoot a_star)) * a_star =
        Polynomial.C c * Polynomial.genLaguerre ℝ 0 n ∧
       a_star = (Polynomial.C c * Polynomial.genLaguerre ℝ 0 n) /
         ((Polynomial.X - Polynomial.C (lossLeftRoot a_star)) *
           (Polynomial.X - Polynomial.C (lossRightRoot a_star)))) := by
  intro n
  have hrig := one_mode_laguerre_rigidity hm ha hadeg heuler hscale
  have hex : ∃ c : ℝ, c ≠ 0 ∧
      lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 n := by
    rcases hrig with ⟨hdeg, c, hc, hprod⟩ | ⟨hdeg, c, hc, hprod⟩
    · have hn : n = m + 1 := ite_eq_left hdeg
      rw [hn]
      exact ⟨c, hc, hprod⟩
    · have hne : a_star.natDegree ≠ m - 1 := by omega
      have hn : n = m + 2 := ite_eq_right hne
      rw [hn]
      exact ⟨c, hc, hprod⟩
  obtain ⟨c, hc, hprod⟩ := hex
  have hx_root : (Polynomial.genLaguerre ℝ 0 n).eval (lossLeftRoot a_star) = 0 := by
    have hev := congrArg (Polynomial.eval (lossLeftRoot a_star)) hprod
    simp only [Polynomial.eval_mul, eval_lossPoly_lossLeftRoot ha, zero_mul,
      Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hc
  have hy_root : (Polynomial.genLaguerre ℝ 0 n).eval (lossRightRoot a_star) = 0 := by
    have hev := congrArg (Polynomial.eval (lossRightRoot a_star)) hprod
    simp only [Polynomial.eval_mul, eval_lossPoly_lossRightRoot ha, zero_mul,
      Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hc
  have hfac :
      (Polynomial.X - Polynomial.C (lossLeftRoot a_star)) *
        (Polynomial.X - Polynomial.C (lossRightRoot a_star)) * a_star =
      Polynomial.C c * Polynomial.genLaguerre ℝ 0 n := by
    rw [← lossPoly_eq_X_sub_mul ha]
    exact hprod
  have hR_ne :
      (Polynomial.X - Polynomial.C (lossLeftRoot a_star)) *
        (Polynomial.X - Polynomial.C (lossRightRoot a_star)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hdiv :
      a_star = (Polynomial.C c * Polynomial.genLaguerre ℝ 0 n) /
        ((Polynomial.X - Polynomial.C (lossLeftRoot a_star)) *
          (Polynomial.X - Polynomial.C (lossRightRoot a_star))) := by
    rw [← hfac, mul_div_cancel_left₀ a_star hR_ne]
  exact ⟨c, hc, hprod, ⟨hx_root, hy_root⟩, ⟨hfac, hdiv⟩⟩

/-- **Laguerre zero deletion for global optimizers**: for `1 ≤ m` and any global minimizer
`a_*` of `ρ` on `P_m \ {0}`, setting `n = m + 1` if `deg(a_*) = m - 1` and `n = m + 2`
otherwise, there exists `c ≠ 0` such that `R_* a_* = c L_n`, the roots `x < y` of `R_*` are
roots of `L_n`, and `a_*(t) = c L_n(t) / ((t - x)(t - y))`. -/
theorem laguerre_deletion_of_optimizer {m : ℕ} (hm : 1 ≤ m) {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    let n := if a_star.natDegree = m - 1 then m + 1 else m + 2
    ∃ c : ℝ, c ≠ 0 ∧
      lossPoly a_star * a_star = Polynomial.C c * Polynomial.genLaguerre ℝ 0 n ∧
      ((Polynomial.genLaguerre ℝ 0 n).eval (lossLeftRoot a_star) = 0 ∧
        (Polynomial.genLaguerre ℝ 0 n).eval (lossRightRoot a_star) = 0) ∧
      ((Polynomial.X - Polynomial.C (lossLeftRoot a_star)) *
          (Polynomial.X - Polynomial.C (lossRightRoot a_star)) * a_star =
        Polynomial.C c * Polynomial.genLaguerre ℝ 0 n ∧
       a_star = (Polynomial.C c * Polynomial.genLaguerre ℝ 0 n) /
         ((Polynomial.X - Polynomial.C (lossLeftRoot a_star)) *
           (Polynomial.X - Polynomial.C (lossRightRoot a_star)))) := by
  refine laguerre_deletion_of_rigidity hm ha hadeg (fun b hb ↦ ?_)
    (scale_stationarity_inner_of_optimizer ha hadeg hmin)
  rw [laguerreInner_def]
  exact lossPoly_mul_orthogonal_of_optimizer ha hadeg hmin b hb

/-- Midpoint relation `μ(a_*) = (x + y) / 2` in terms of the roots `x, y` of `R_{a_*}`. -/
theorem optCenter_eq_lossRoots (a_star : ℝ[X]) :
    optCenter a_star = (lossLeftRoot a_star + lossRightRoot a_star) / 2 := by
  rw [lossLeftRoot_def, lossRightRoot_def]
  ring

/-- Relative variance identity `ρ(a_*) = ((y - x) / (x + y))^2` in terms of the roots `x, y` of
`R_{a_*}`. -/
theorem rhoObj_eq_lossRoots {a_star : ℝ[X]} (ha : a_star ≠ 0) :
    rhoObj a_star =
      ((lossRightRoot a_star - lossLeftRoot a_star) /
        (lossLeftRoot a_star + lossRightRoot a_star)) ^ 2 := by
  rw [lossLeftRoot_def, lossRightRoot_def]
  have hmu_ne : optCenter a_star ≠ 0 := (optCenter_pos ha).ne'
  have hrat :
      (optCenter a_star * (1 + Real.sqrt (rhoObj a_star)) -
        optCenter a_star * (1 - Real.sqrt (rhoObj a_star))) /
      (optCenter a_star * (1 - Real.sqrt (rhoObj a_star)) +
        optCenter a_star * (1 + Real.sqrt (rhoObj a_star))) =
      Real.sqrt (rhoObj a_star) := by
    field_simp
    ring
  rw [hrat, Real.sq_sqrt (rhoObj_pos ha).le]

/-- Squared coefficient of variation formula `V(a_*) = (y - x)^2 / (4 x y)` in terms of the
roots `x, y` of `R_{a_*}`. -/
theorem scvObj_eq_lossRoots {a_star : ℝ[X]} (ha : a_star ≠ 0) :
    scvObj a_star =
      (lossRightRoot a_star - lossLeftRoot a_star) ^ 2 /
        (4 * lossLeftRoot a_star * lossRightRoot a_star) := by
  rw [scvObj_eq_rhoObj_div ha, rhoObj_eq_lossRoots ha]
  set x : ℝ := lossLeftRoot a_star
  set y : ℝ := lossRightRoot a_star
  have hx_pos : 0 < x := lossLeftRoot_pos ha
  have hy_pos : 0 < y := lossRightRoot_pos ha
  have hxy_ne : x + y ≠ 0 := (add_pos hx_pos hy_pos).ne'
  have hden : 1 - ((y - x) / (x + y)) ^ 2 = (4 * x * y) / (x + y) ^ 2 := by
    field_simp
    ring
  rw [hden, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hxy_ne)]

end Papers.arxiv_2608_29143
